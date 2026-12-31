import GradedSynthesis.Closures.DynamicModel.DynGenSim

/-!
# Counts of the compiled circuit of the general dynamic model

* `tofCount_allocG`, `tcount_allocG`: the compiled circuit has the same Toffoli and non-Clifford
  counts (the added gates are `X` and `CNOT`).
* `elem_allocG`, `noToffoli_allocG`: it is elementary (resp. Toffoli-free) when the program is.
* `opCount_allocG`: at most `3 opCount + 2 |L| + 3 n` operations: a discard or a reset costs a
  measurement and an `X`, and the swaps at the end of a branch at most `3 n` `CNOT` gates.
* `compile_channel`, `compile_approximates_iff`: the data channel of `PaperCircuitGen.compile` is
  the output channel of the program.
* `compile_width`: the width is the peak width; `compile_gateCount_le`: at most
  `4 gateCount + 5 n` operations; `compile_spec` collects these facts.
-/

open Matrix
open scoped Kronecker

namespace Graded

namespace GenModel

open DynCircGen Lower

section Counts

variable {n m : ℕ}

/-- The output of a well-formed branch is compiled to the swaps. -/
lemma allocG_stop_eq {L : Finset ℕ} (σ : Wr L → DynCirc.Pos n m) {out : Fin n → ℕ}
    (hmem : ∀ i, out i ∈ L) :
    allocG m L σ (DynCircGen.stop out) =
      Circ.ofList (swapsG (fun i => (⟨out i, hmem i⟩ : Wr L)) σ (List.finRange n)) := by
  simp only [allocG, dif_pos hmem]

/-- Compilation adds no Toffoli gate. -/
theorem tofCount_allocG (c : DynCircGen n) : ∀ (L : Finset ℕ) (σ : Wr L → DynCirc.Pos n m),
    WFG L c → peakG L c ≤ n + m → (allocG m L σ c).tofCount = c.tofCount := by
  induction c with
  | stop out =>
    intro L σ hwf _
    rw [allocG_stop_eq σ hwf.2]
    exact ofList_tofCount _ fun g hg => (swapsG_props _ _ σ g hg).2.1
  | prep w c ih =>
    intro L σ hwf hpk
    obtain ⟨q, -, e1⟩ := allocG_prep_eq σ hwf.1 hpk
    rw [e1, ih _ _ hwf.2 (le_trans (le_max_right _ _) hpk)]
    rfl
  | gate g c ih =>
    intro L σ hwf hpk
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : allocG m L σ (DynCircGen.gate g c) = .gate (g'.map σ) (allocG m L σ c) := by
      simp only [allocG, hg]
    rw [e1, Circ.tofCount, ih L σ hwf.2 (le_trans (le_max_right _ _) hpk), Gate.tof_map,
      DynCircGen.tofCount, ← map_val_of_gateLiveG hg, Gate.tof_map]
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L σ hwf hpk
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : allocG m L σ (DynCircGen.meas w c₀ c₁) =
        .meas (σ u) (allocG m L σ c₀) (allocG m L σ c₁) := by
      simp only [allocG, hu]
    rw [e1, Circ.tofCount,
      ih₀ L σ hwf.2.1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpk),
      ih₁ L σ hwf.2.2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpk)]
    rfl
  | reset w c ih =>
    intro L σ hwf hpk
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : allocG m L σ (DynCircGen.reset w c) = .meas (σ u) (allocG m L σ c)
        (.gate (.x (σ u)) (allocG m L σ c)) := by
      simp only [allocG, hu]
    rw [e1, Circ.tofCount, Circ.tofCount, ih L σ hwf.2 (le_trans (le_max_right _ _) hpk)]
    simp [Gate.tof, DynCircGen.tofCount]
  | discard w c ih =>
    intro L σ hwf hpk
    have e1 : allocG m L σ (DynCircGen.discard w c) = .meas (σ ⟨w, hwf.1⟩)
        (allocG m (L.erase w) (ersG σ w) c)
        (.gate (.x (σ ⟨w, hwf.1⟩)) (allocG m (L.erase w) (ersG σ w) c)) := by
      simp only [allocG, liveG_of_mem hwf.1]
    rw [e1, Circ.tofCount, Circ.tofCount, ih _ _ hwf.2 (le_trans (le_max_right _ _) hpk)]
    simp [Gate.tof, DynCircGen.tofCount]

/-- Compilation adds no non-Clifford gate. -/
theorem tcount_allocG (c : DynCircGen n) : ∀ (L : Finset ℕ) (σ : Wr L → DynCirc.Pos n m),
    WFG L c → peakG L c ≤ n + m → (allocG m L σ c).tcount = c.tcount := by
  induction c with
  | stop out =>
    intro L σ hwf _
    rw [allocG_stop_eq σ hwf.2]
    exact ofList_tcount _ fun g hg => (swapsG_props _ _ σ g hg).2.2.1
  | prep w c ih =>
    intro L σ hwf hpk
    obtain ⟨q, -, e1⟩ := allocG_prep_eq σ hwf.1 hpk
    rw [e1, ih _ _ hwf.2 (le_trans (le_max_right _ _) hpk)]
    rfl
  | gate g c ih =>
    intro L σ hwf hpk
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : allocG m L σ (DynCircGen.gate g c) = .gate (g'.map σ) (allocG m L σ c) := by
      simp only [allocG, hg]
    rw [e1, Circ.tcount, ih L σ hwf.2 (le_trans (le_max_right _ _) hpk), Gate.cost_map,
      DynCircGen.tcount, ← map_val_of_gateLiveG hg, Gate.cost_map]
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L σ hwf hpk
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : allocG m L σ (DynCircGen.meas w c₀ c₁) =
        .meas (σ u) (allocG m L σ c₀) (allocG m L σ c₁) := by
      simp only [allocG, hu]
    rw [e1, Circ.tcount,
      ih₀ L σ hwf.2.1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpk),
      ih₁ L σ hwf.2.2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpk)]
    rfl
  | reset w c ih =>
    intro L σ hwf hpk
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : allocG m L σ (DynCircGen.reset w c) = .meas (σ u) (allocG m L σ c)
        (.gate (.x (σ u)) (allocG m L σ c)) := by
      simp only [allocG, hu]
    rw [e1, Circ.tcount, Circ.tcount, ih L σ hwf.2 (le_trans (le_max_right _ _) hpk)]
    simp [Gate.cost, DynCircGen.tcount]
  | discard w c ih =>
    intro L σ hwf hpk
    have e1 : allocG m L σ (DynCircGen.discard w c) = .meas (σ ⟨w, hwf.1⟩)
        (allocG m (L.erase w) (ersG σ w) c)
        (.gate (.x (σ ⟨w, hwf.1⟩)) (allocG m (L.erase w) (ersG σ w) c)) := by
      simp only [allocG, liveG_of_mem hwf.1]
    rw [e1, Circ.tcount, Circ.tcount, ih _ _ hwf.2 (le_trans (le_max_right _ _) hpk)]
    simp [Gate.cost, DynCircGen.tcount]

/-- The compiled circuit of a Toffoli-free program is Toffoli-free. -/
theorem noToffoli_allocG (c : DynCircGen n) : ∀ (L : Finset ℕ) (σ : Wr L → DynCirc.Pos n m),
    WFG L c → peakG L c ≤ n + m → c.NoToffoli → (allocG m L σ c).NoToffoli := by
  induction c with
  | stop out =>
    intro L σ hwf _ _
    rw [allocG_stop_eq σ hwf.2]
    exact ofList_noToffoli _ fun g hg => (swapsG_props _ _ σ g hg).2.2.2
  | prep w c ih =>
    intro L σ hwf hpk hnt
    obtain ⟨q, -, e1⟩ := allocG_prep_eq σ hwf.1 hpk
    rw [e1]
    exact ih _ _ hwf.2 (le_trans (le_max_right _ _) hpk) hnt
  | gate g c ih =>
    intro L σ hwf hpk hnt
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : allocG m L σ (DynCircGen.gate g c) = .gate (g'.map σ) (allocG m L σ c) := by
      simp only [allocG, hg]
    rw [e1]
    have hg' : (g'.map σ).isToffoli = false := by
      rw [isToffoli_map_gen, ← isToffoli_map_gen Subtype.val g', map_val_of_gateLiveG hg]
      exact hnt.1
    exact ⟨hg', ih L σ hwf.2 (le_trans (le_max_right _ _) hpk) hnt.2⟩
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L σ hwf hpk hnt
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : allocG m L σ (DynCircGen.meas w c₀ c₁) =
        .meas (σ u) (allocG m L σ c₀) (allocG m L σ c₁) := by
      simp only [allocG, hu]
    rw [e1]
    exact ⟨ih₀ L σ hwf.2.1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpk) hnt.1,
      ih₁ L σ hwf.2.2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpk) hnt.2⟩
  | reset w c ih =>
    intro L σ hwf hpk hnt
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : allocG m L σ (DynCircGen.reset w c) = .meas (σ u) (allocG m L σ c)
        (.gate (.x (σ u)) (allocG m L σ c)) := by
      simp only [allocG, hu]
    have h1 := ih L σ hwf.2 (le_trans (le_max_right _ _) hpk) hnt
    rw [e1]
    exact ⟨h1, rfl, h1⟩
  | discard w c ih =>
    intro L σ hwf hpk hnt
    have e1 : allocG m L σ (DynCircGen.discard w c) = .meas (σ ⟨w, hwf.1⟩)
        (allocG m (L.erase w) (ersG σ w) c)
        (.gate (.x (σ ⟨w, hwf.1⟩)) (allocG m (L.erase w) (ersG σ w) c)) := by
      simp only [allocG, liveG_of_mem hwf.1]
    have h1 := ih (L.erase w) (ersG σ w) hwf.2 (le_trans (le_max_right _ _) hpk) hnt
    rw [e1]
    exact ⟨h1, rfl, h1⟩

/-- The compiled circuit of an elementary program is elementary. -/
theorem elem_allocG (c : DynCircGen n) : ∀ (L : Finset ℕ) (σ : Wr L → DynCirc.Pos n m),
    Function.Injective σ → WFG L c → peakG L c ≤ n + m → c.Elem → (allocG m L σ c).Elem := by
  induction c with
  | stop out =>
    intro L σ _ hwf _ _
    rw [allocG_stop_eq σ hwf.2]
    exact ofList_elem _ fun g hg => (swapsG_props _ _ σ g hg).1
  | prep w c ih =>
    intro L σ hσ hwf hpk he
    obtain ⟨q, hq, e1⟩ := allocG_prep_eq σ hwf.1 hpk
    rw [e1]
    exact ih _ _ (insG_injective hσ hq) hwf.2 (le_trans (le_max_right _ _) hpk) he
  | gate g c ih =>
    intro L σ hσ hwf hpk he
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : allocG m L σ (DynCircGen.gate g c) = .gate (g'.map σ) (allocG m L σ c) := by
      simp only [allocG, hg]
    rw [e1]
    have hg' : g'.Elem := by
      have h1 : (g'.map Subtype.val).Elem := by rw [map_val_of_gateLiveG hg]; exact he.1
      cases g' with
      | cnot c t => exact fun e => h1 (by rw [e])
      | toffoli a b t =>
        exact ⟨fun e => h1.1 (by rw [e]), fun e => h1.2.1 (by rw [e]),
          fun e => h1.2.2 (by rw [e])⟩
      | _ => exact h1
    exact ⟨hg'.map hσ, ih L σ hσ hwf.2 (le_trans (le_max_right _ _) hpk) he.2⟩
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L σ hσ hwf hpk he
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : allocG m L σ (DynCircGen.meas w c₀ c₁) =
        .meas (σ u) (allocG m L σ c₀) (allocG m L σ c₁) := by
      simp only [allocG, hu]
    rw [e1]
    exact ⟨ih₀ L σ hσ hwf.2.1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpk) he.1,
      ih₁ L σ hσ hwf.2.2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpk) he.2⟩
  | reset w c ih =>
    intro L σ hσ hwf hpk he
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : allocG m L σ (DynCircGen.reset w c) = .meas (σ u) (allocG m L σ c)
        (.gate (.x (σ u)) (allocG m L σ c)) := by
      simp only [allocG, hu]
    have h1 := ih L σ hσ hwf.2 (le_trans (le_max_right _ _) hpk) he
    rw [e1]
    exact ⟨h1, trivial, h1⟩
  | discard w c ih =>
    intro L σ hσ hwf hpk he
    have e1 : allocG m L σ (DynCircGen.discard w c) = .meas (σ ⟨w, hwf.1⟩)
        (allocG m (L.erase w) (ersG σ w) c)
        (.gate (.x (σ ⟨w, hwf.1⟩)) (allocG m (L.erase w) (ersG σ w) c)) := by
      simp only [allocG, liveG_of_mem hwf.1]
    have h1 := ih _ _ (ersG_injective hσ w) hwf.2 (le_trans (le_max_right _ _) hpk) he
    rw [e1]
    exact ⟨h1, trivial, h1⟩

/-- Compilation at most triples the operations, plus two for every live qubit (each can still
be discarded, at the cost of a measurement and an `X`) and `3 n` for the final swaps. -/
theorem opCount_allocG (c : DynCircGen n) : ∀ (L : Finset ℕ) (σ : Wr L → DynCirc.Pos n m),
    WFG L c → peakG L c ≤ n + m →
      (allocG m L σ c).opCount ≤ 3 * c.opCount + 2 * L.card + 3 * n := by
  induction c with
  | stop out =>
    intro L σ hwf _
    rw [allocG_stop_eq σ hwf.2, ofList_opCount]
    have h := swapsG_length (fun i => (⟨out i, hwf.2 i⟩ : Wr L)) (List.finRange n) σ
    rw [List.length_finRange] at h
    omega
  | prep w c ih =>
    intro L σ hwf hpk
    obtain ⟨q, -, e1⟩ := allocG_prep_eq σ hwf.1 hpk
    have h1 := ih (insert w L) (insG σ w q) hwf.2 (le_trans (le_max_right _ _) hpk)
    rw [Finset.card_insert_of_notMem hwf.1] at h1
    rw [e1, opCount]
    omega
  | gate g c ih =>
    intro L σ hwf hpk
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : allocG m L σ (DynCircGen.gate g c) = .gate (g'.map σ) (allocG m L σ c) := by
      simp only [allocG, hg]
    have h1 := ih L σ hwf.2 (le_trans (le_max_right _ _) hpk)
    rw [e1, Circ.opCount, opCount]
    omega
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L σ hwf hpk
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : allocG m L σ (DynCircGen.meas w c₀ c₁) =
        .meas (σ u) (allocG m L σ c₀) (allocG m L σ c₁) := by
      simp only [allocG, hu]
    have h0 := ih₀ L σ hwf.2.1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpk)
    have h1 := ih₁ L σ hwf.2.2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpk)
    rw [e1, Circ.opCount, opCount]
    omega
  | reset w c ih =>
    intro L σ hwf hpk
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : allocG m L σ (DynCircGen.reset w c) = .meas (σ u) (allocG m L σ c)
        (.gate (.x (σ u)) (allocG m L σ c)) := by
      simp only [allocG, hu]
    have h1 := ih L σ hwf.2 (le_trans (le_max_right _ _) hpk)
    rw [e1, Circ.opCount, Circ.opCount, opCount]
    omega
  | discard w c ih =>
    intro L σ hwf hpk
    have e1 : allocG m L σ (DynCircGen.discard w c) = .meas (σ ⟨w, hwf.1⟩)
        (allocG m (L.erase w) (ersG σ w) c)
        (.gate (.x (σ ⟨w, hwf.1⟩)) (allocG m (L.erase w) (ersG σ w) c)) := by
      simp only [allocG, liveG_of_mem hwf.1]
    have h1 := ih _ (ersG σ w) hwf.2 (le_trans (le_max_right _ _) hpk)
    have h2 := Finset.card_erase_add_one hwf.1
    rw [e1, Circ.opCount, Circ.opCount, opCount]
    omega

end Counts

/-! ### Compilation of a circuit of the general dynamic model -/

section Paper

variable {N : ℕ}

lemma peak_ge_n (p : PaperCircuitGen N) : p.n ≤ p.peakWidth := by
  have h := card_le_peakG (Finset.range p.n) p.prog
  rw [Finset.card_range] at h
  exact h

lemma peak_le_n_add (p : PaperCircuitGen N) :
    peakG (Finset.range p.n) p.prog ≤ p.n + (p.peakWidth - p.n) := by
  have h := peak_ge_n p
  unfold PaperCircuitGen.peakWidth at h ⊢
  omega

/-- The input embedding of the compiled circuit. -/
lemma compile_inEmb (p : PaperCircuitGen N) :
    p.compile.inEmb = embG (initG p.n (p.peakWidth - p.n)) * p.inEmb := by
  rw [AdaptiveCircuit.inEmb, cleanEmb, dataEmb, embG, PaperCircuitGen.inEmb, bemb_mul_bemb,
    bemb_mul_bemb]
  congr 1
  funext j t
  simp only [Function.comp_apply]
  rcases t with (i | e) | q
  · have hi : (Sum.inl (Sum.inl i) : DynCirc.Pos p.n (p.peakWidth - p.n)) =
        initG p.n (p.peakWidth - p.n) ⟨i.1, Finset.mem_range.2 i.2⟩ := rfl
    rw [hi, zeroExt_apply_image initG_injective]
    rfl
  · exact e.elim
  · rw [zeroExt_apply_of_not_mem]
    · rfl
    · rintro ⟨a, ha⟩
      exact Sum.inl_ne_inr ha

/-- **The data channel of the compiled circuit is the output channel of the program.** -/
theorem compile_channel (p : PaperCircuitGen N) (hp : p.WF) (k : ℕ)
    (X : Matrix (Fin N × Fin k) (Fin N × Fin k) ℂ) :
    ∑ i, ∑ v, conjRef k (p.compile.branch i v) X = (p.kraus.map fun K => conjRef k K X).sum := by
  set m := p.peakWidth - p.n
  set F : Op (DynCirc.Pos p.n m) → Matrix (Bits (Fin p.n) × Fin k) (Bits (Fin p.n) × Fin k) ℂ :=
    fun R => ∑ v : Bits (Empty ⊕ Fin m),
      conjRef k (outRow p.n v * R * embG (initG p.n m)) (conjRef k p.inEmb X) with hF
  calc ∑ i, ∑ v, conjRef k (p.compile.branch i v) X
      = ∑ i : Fin p.compile.circ.recs.length, F (p.compile.circ.recs[(i : ℕ)]) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
        rw [branch_eq_outRow, compile_inEmb, ← conjRef_mul, List.get_eq_getElem]
        congr 1
        simp only [Matrix.mul_assoc]
        rfl
    _ = (p.compile.circ.recs.map F).sum := Fin.sum_univ_fun_getElem _ _
    _ = ((krausG (Finset.range p.n) p.prog).map fun K =>
          conjRef k K (conjRef k p.inEmb X)).sum :=
        allocG_channel p.prog (Finset.range p.n) _ initG_injective hp (peak_le_n_add p) k _
    _ = (p.kraus.map fun K => conjRef k K X).sum := by
        rw [PaperCircuitGen.kraus, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun K _ => (conjRef_mul k K p.inEmb X).symm)

/-- **`Approximates` transfers** between a program and its compiled circuit. -/
theorem compile_approximates_iff (p : PaperCircuitGen N) (hp : p.WF)
    (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    p.compile.Approximates U ε ↔ p.Approximates U ε := by
  constructor
  · intro h k X hX
    have h1 := h k X hX
    change TraceNormLE (∑ i, ∑ v, conjRef k (p.compile.branch i v) X -
      conjRef k (p.compile.ideal U) X) ε at h1
    rw [compile_channel p hp k X] at h1
    exact h1
  · intro h k X hX
    change TraceNormLE (∑ i, ∑ v, conjRef k (p.compile.branch i v) X -
      conjRef k (p.compile.ideal U) X) ε
    rw [compile_channel p hp k X]
    exact h k X hX

/-- The compiled circuit of an elementary program is elementary. -/
theorem compile_elem (p : PaperCircuitGen N) (hp : p.WF) (he : p.Elem) : p.compile.circ.Elem :=
  elem_allocG p.prog _ _ initG_injective hp (peak_le_n_add p) he

/-- The compiled circuit of a Toffoli-free program is Toffoli-free. -/
theorem compile_noToffoli (p : PaperCircuitGen N) (hp : p.WF) (hnt : p.NoToffoli) :
    p.compile.circ.NoToffoli :=
  noToffoli_allocG p.prog _ _ hp (peak_le_n_add p) hnt

/-- The compiled circuit has the same Toffoli count. -/
theorem compile_tofCount (p : PaperCircuitGen N) (hp : p.WF) :
    p.compile.tofCount = p.tofCount :=
  tofCount_allocG p.prog _ _ hp (peak_le_n_add p)

/-- The compiled circuit has the same non-Clifford count. -/
theorem compile_tcount (p : PaperCircuitGen N) (hp : p.WF) :
    p.compile.circ.tcount = p.tcount :=
  tcount_allocG p.prog _ _ hp (peak_le_n_add p)

/-- The width of the compiled circuit is the peak width. -/
theorem compile_width (p : PaperCircuitGen N) : p.compile.width = p.peakWidth := by
  have h := peak_ge_n p
  simp only [AdaptiveCircuit.width, Fintype.card_sum, Fintype.card_fin, Fintype.card_empty,
    add_zero]
  omega

/-- The compiled circuit has at most `4 gateCount + 5 n` operations. -/
theorem compile_gateCount_le (p : PaperCircuitGen N) (hp : p.WF) :
    p.compile.gateCount ≤ 4 * p.gateCount + 5 * p.n := by
  have h1 := opCount_allocG p.prog (Finset.range p.n) (initG p.n (p.peakWidth - p.n)) hp
    (peak_le_n_add p)
  have h2 := peakG_le p.prog (Finset.range p.n)
  rw [Finset.card_range] at h1 h2
  have e : p.compile.gateCount = (p.n - Nat.clog 2 N) + (p.peakWidth - p.n) +
      (allocG (p.peakWidth - p.n) (Finset.range p.n) (initG p.n (p.peakWidth - p.n))
        p.prog).opCount := by
    simp only [AdaptiveCircuit.gateCount, Fintype.card_fin, Fintype.card_empty, add_zero]
  rw [e, PaperCircuitGen.gateCount]
  have h3 : p.peakWidth ≤ p.n + p.prog.opCount := h2
  omega

/-- **The compilation of the general dynamic model**: same data channel, same Toffoli and
non-Clifford counts, elementary and Toffoli-free programs stay so, width equal to the peak width,
and at most `4 gateCount + 5 n` operations. -/
theorem compile_spec (p : PaperCircuitGen N) (hp : p.WF) :
    (p.Elem → p.compile.circ.Elem) ∧ (p.NoToffoli → p.compile.circ.NoToffoli) ∧
      (∀ (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ), p.compile.Approximates U ε ↔ p.Approximates U ε) ∧
      p.compile.tofCount = p.tofCount ∧ p.compile.circ.tcount = p.tcount ∧
      p.compile.width = p.peakWidth ∧ p.compile.gateCount ≤ 4 * p.gateCount + 5 * p.n :=
  ⟨compile_elem p hp, compile_noToffoli p hp, compile_approximates_iff p hp,
    compile_tofCount p hp, compile_tcount p hp, compile_width p, compile_gateCount_le p hp⟩

end Paper

end GenModel

end Graded
