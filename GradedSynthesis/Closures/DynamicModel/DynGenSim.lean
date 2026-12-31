import GradedSynthesis.Closures.DynamicModel.DynGen

/-!
# The general dynamic model compiles exactly to adaptive circuits

The compiled circuit `PaperCircuitGen.compile` (see `DynamicModel/DynGen.lean`) places the live qubits
on positions through an injective placement `σ`. The live qubits are embedded into the positions
by `embG σ = bemb (zeroExt σ)`: the free positions hold zero. Each instruction of the program,
compiled on the positions, acts on the embedded live qubits as the instruction itself
(`op_embG`, `proj_embG`, `embG_prep`, `proj_embG_discard`, `xproj_embG_discard`); at the end of a
branch the `CNOT`-swaps move the output qubits to the data positions (`swapsG_embG`, `finG_out`),
and reading the data positions while refining the temporaries is reading the output qubits while
refining the other live qubits (`sum_outRow_embG`). Hence the refined channel of the compiled
circuit is the Kraus channel of the program (`allocG_channel`, `compile_channel`).
-/

open Matrix
open scoped Kronecker

namespace Graded

namespace GenModel

open DynCircGen Lower

/-! ### Live qubits and gates -/

section Basic

variable {n m : ℕ}

lemma val_of_liveG {L : Finset ℕ} {w : ℕ} {u : Wr L} (h : liveG L w = some u) : u.1 = w := by
  unfold liveG at h
  split_ifs at h with hw
  simp only [Option.some.injEq] at h
  subst h; rfl

lemma liveG_of_mem {L : Finset ℕ} {w : ℕ} (hw : w ∈ L) : liveG L w = some ⟨w, hw⟩ := by
  simp only [liveG, dif_pos hw]

lemma map_val_of_gateLiveG {L : Finset ℕ} {g : Gate ℕ} {g' : Gate (Wr L)}
    (h : gateLiveG L g = some g') : g'.map Subtype.val = g := by
  cases g with
  | cnot c t =>
    obtain ⟨a, ha, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h2
    simp only [Gate.map, val_of_liveG ha, val_of_liveG hb]
  | cz c t =>
    obtain ⟨a, ha, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h2
    simp only [Gate.map, val_of_liveG ha, val_of_liveG hb]
  | toffoli c₁ c₂ t =>
    obtain ⟨a, ha, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, h3⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h3
    simp only [Gate.map, val_of_liveG ha, val_of_liveG hb, val_of_liveG hd]
  | h i =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Gate.map, val_of_liveG ha]
  | x i =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Gate.map, val_of_liveG ha]
  | z i =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Gate.map, val_of_liveG ha]
  | s i =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Gate.map, val_of_liveG ha]
  | sdg i =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Gate.map, val_of_liveG ha]
  | t i =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Gate.map, val_of_liveG ha]
  | tdg i =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Gate.map, val_of_liveG ha]

lemma isToffoli_map_gen {ι κ : Type*} (f : ι → κ) (g : Gate ι) :
    (g.map f).isToffoli = g.isToffoli := by
  cases g <;> rfl

private lemma elem_of_map_gen {ι κ : Type*} {f : ι → κ} {g : Gate ι} (h : (g.map f).Elem) :
    g.Elem := by
  cases g with
  | cnot c t => exact fun e => h (by rw [e])
  | toffoli a b t =>
    exact ⟨fun e => h.1 (by rw [e]), fun e => h.2.1 (by rw [e]), fun e => h.2.2 (by rw [e])⟩
  | _ => exact h

/-- The peak is at least the current number of live qubits. -/
lemma card_le_peakG (L : Finset ℕ) (c : DynCircGen n) : L.card ≤ peakG L c := by
  cases c <;> simp only [peakG, le_refl, le_max_left]

/-- Every live qubit is live from the start or was prepared. -/
lemma peakG_le (c : DynCircGen n) : ∀ L : Finset ℕ, peakG L c ≤ L.card + c.opCount := by
  induction c with
  | stop out => intro L; simp [peakG, opCount]
  | prep w c ih =>
    intro L
    have h1 := ih (insert w L)
    have h2 := Finset.card_insert_le w L
    simp only [peakG, opCount]
    omega
  | gate g c ih => intro L; have := ih L; simp only [peakG, opCount]; omega
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L; have := ih₀ L; have := ih₁ L; simp only [peakG, opCount]; omega
  | reset w c ih => intro L; have := ih L; simp only [peakG, opCount]; omega
  | discard w c ih =>
    intro L
    have h1 := ih (L.erase w)
    have h2 : (L.erase w).card ≤ L.card := Finset.card_erase_le
    simp only [peakG, opCount]
    omega

/-- At most one Toffoli per operation. -/
lemma tofCount_le_opCount (c : DynCircGen n) : c.tofCount ≤ c.opCount := by
  induction c with
  | stop out => simp [DynCircGen.tofCount, opCount]
  | prep w c ih => simp only [DynCircGen.tofCount, opCount]; omega
  | gate g c ih =>
    have := Gate.tof_le_one g
    simp only [DynCircGen.tofCount, opCount]; omega
  | meas w c₀ c₁ ih₀ ih₁ => simp only [DynCircGen.tofCount, opCount]; omega
  | reset w c ih => simp only [DynCircGen.tofCount, opCount]; omega
  | discard w c ih => simp only [DynCircGen.tofCount, opCount]; omega

/-- At most one non-Clifford gate per operation. -/
lemma tcount_le_opCount (c : DynCircGen n) : c.tcount ≤ c.opCount := by
  induction c with
  | stop out => simp [DynCircGen.tcount, opCount]
  | prep w c ih => simp only [DynCircGen.tcount, opCount]; omega
  | gate g c ih =>
    have : g.cost ≤ 1 := by cases g <;> simp [Gate.cost]
    simp only [DynCircGen.tcount, opCount]; omega
  | meas w c₀ c₁ ih₀ ih₁ => simp only [DynCircGen.tcount, opCount]; omega
  | reset w c ih => simp only [DynCircGen.tcount, opCount]; omega
  | discard w c ih => simp only [DynCircGen.tcount, opCount]; omega

lemma dat_injective : Function.Injective (dat (n := n) (m := m)) := by
  intro i j h
  exact Sum.inl.inj (Sum.inl.inj h)

lemma insG_injective {L : Finset ℕ} {σ : Wr L → DynCirc.Pos n m} (hσ : Function.Injective σ)
    {w : ℕ} {q : DynCirc.Pos n m} (hq : ∀ l, σ l ≠ q) : Function.Injective (insG σ w q) := by
  intro a b h
  unfold insG at h
  split_ifs at h with ha hb hb
  · exact Subtype.ext (ha.trans hb.symm)
  · exact absurd h.symm (hq _)
  · exact absurd h (hq _)
  · have h' := congrArg Subtype.val (hσ h)
    exact Subtype.ext h'

lemma ersG_injective {L : Finset ℕ} {σ : Wr L → DynCirc.Pos n m} (hσ : Function.Injective σ)
    (w : ℕ) : Function.Injective (ersG σ w) := by
  intro a b h
  have h' := congrArg Subtype.val (hσ h)
  exact Subtype.ext h'

lemma initG_injective : Function.Injective (initG n m) := by
  intro a b h
  have h1 := dat_injective h
  exact Subtype.ext (congrArg Fin.val h1)

lemma mem_allPos (q : DynCirc.Pos n m) : q ∈ allPos n m := by
  rcases q with (i | e) | j
  · exact List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  · exact e.elim
  · exact List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)

/-- There is a free position while fewer than `n + m` qubits are live. -/
lemma freeG_spec {L : Finset ℕ} (σ : Wr L → DynCirc.Pos n m) (h : L.card < n + m) :
    ∃ q, freeG m L σ = some q ∧ ∀ l, σ l ≠ q := by
  cases hf : freeG m L σ with
  | none =>
    exfalso
    rw [freeG, List.find?_eq_none] at hf
    have hsurj : Function.Surjective σ := by
      intro q
      have h1 := hf q (mem_allPos q)
      simp only [decide_eq_true_eq, not_forall, not_not] at h1
      exact h1
    have h2 := Fintype.card_le_of_surjective σ hsurj
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty, add_zero,
      Fintype.card_coe] at h2
    omega
  | some q =>
    refine ⟨q, rfl, ?_⟩
    have h1 := List.find?_some hf
    simpa using h1

end Basic

/-! ### The embedding of the live qubits into the positions -/

section Sim

variable {n m : ℕ}

/-- The embedding of the live qubits into the positions: the free positions hold zero. -/
noncomputable def embG {L : Finset ℕ} (σ : Wr L → DynCirc.Pos n m) :
    Matrix (Bits (DynCirc.Pos n m)) (Bits (Wr L)) ℂ :=
  bemb (zeroExt σ)

/-- A gate on the positions acts on the embedded live qubits as the gate on the live qubits. -/
lemma op_embG {L : Finset ℕ} {σ : Wr L → DynCirc.Pos n m} (hσ : Function.Injective σ)
    (g : Gate (Wr L)) : (g.map σ).op * embG σ = embG σ * g.op := by
  rw [Gate.op_map hσ, embG, liftOp_mul_bemb_zeroExt hσ]

/-- A measurement projector on the positions acts as the projector on the live qubits. -/
lemma proj_embG {L : Finset ℕ} {σ : Wr L → DynCirc.Pos n m} (hσ : Function.Injective σ)
    (u : Wr L) (b : Bool) : Circ.proj (σ u) b * embG σ = embG σ * Circ.proj u b := by
  rw [← Circ.proj_map hσ, embG, liftOp_mul_bemb_zeroExt hσ]

/-- A preparation on a free position is the identity on the positions. -/
lemma embG_prep {L : Finset ℕ} {σ : Wr L → DynCirc.Pos n m} (hσ : Function.Injective σ)
    {w : ℕ} (hw : w ∉ L) {q : DynCirc.Pos n m} (hq : ∀ l, σ l ≠ q) :
    embG σ = embG (insG σ w q) * bemb (prepBitsG L w) := by
  have hσ' := insG_injective (w := w) hσ hq
  rw [embG, embG, bemb_mul_bemb]
  congr 1
  funext z p
  rw [Function.comp_apply]
  by_cases h1 : ∃ l, σ l = p
  · obtain ⟨l, rfl⟩ := h1
    have hl : (l : ℕ) ≠ w := fun e => hw (e ▸ l.2)
    have h3 : insG σ w q ⟨l, Finset.mem_insert_of_mem l.2⟩ = σ l := by
      simp only [insG, dif_neg hl]
    rw [zeroExt_apply_image hσ, ← h3, zeroExt_apply_image hσ']
    simp only [prepBitsG, dif_neg hl]
  · by_cases h2 : p = q
    · rw [h2] at h1 ⊢
      have h3 : insG σ w q ⟨w, Finset.mem_insert_self w L⟩ = q := by
        simp [insG]
      have h4 := zeroExt_apply_image hσ' (prepBitsG L w z) ⟨w, Finset.mem_insert_self w L⟩
      rw [h3] at h4
      rw [zeroExt_apply_of_not_mem _ _ h1, h4]
      simp [prepBitsG]
    · rw [zeroExt_apply_of_not_mem _ _ h1, zeroExt_apply_of_not_mem]
      rintro ⟨l, hl⟩
      unfold insG at hl
      split_ifs at hl with h
      · exact h2 hl.symm
      · exact h1 ⟨_, hl⟩

/-- The basis value on the live qubits after discarding `w`. -/
def restrG (L : Finset ℕ) (w : ℕ) (z : Bits (Wr L)) : Bits (Wr (L.erase w)) :=
  fun l => z ⟨l, Finset.mem_of_mem_erase l.2⟩

/-- Resetting the position of `w` to zero gives the embedding after discarding `w`. -/
lemma update_zeroExt_erase {L : Finset ℕ} {σ : Wr L → DynCirc.Pos n m}
    (hσ : Function.Injective σ) {w : ℕ} (hw : w ∈ L) (z : Bits (Wr L)) :
    Function.update (zeroExt σ z) (σ ⟨w, hw⟩) false = zeroExt (ersG σ w) (restrG L w z) := by
  have hσ' := ersG_injective hσ w
  funext p
  by_cases hp : p = σ ⟨w, hw⟩
  · rw [hp, Function.update_self, zeroExt_apply_of_not_mem]
    rintro ⟨l, hl⟩
    have := congrArg Subtype.val (hσ hl)
    exact (Finset.mem_erase.1 l.2).1 this
  · rw [Function.update_of_ne hp]
    by_cases h1 : ∃ l, σ l = p
    · obtain ⟨l, rfl⟩ := h1
      have hl : (l : ℕ) ≠ w := fun e => hp (congrArg σ (Subtype.ext e))
      have h3 : ersG σ w ⟨l, Finset.mem_erase.2 ⟨hl, l.2⟩⟩ = σ l := rfl
      rw [zeroExt_apply_image hσ, ← h3, zeroExt_apply_image hσ']
      rfl
    · rw [zeroExt_apply_of_not_mem _ _ h1, zeroExt_apply_of_not_mem]
      rintro ⟨l, hl⟩
      exact h1 ⟨_, hl⟩

private lemma mono_eq_of_gen {α β : Type*} [DecidableEq α] {φ φ' : β → α} {θ θ' : β → ℂ}
    (h : ∀ b, θ b = θ' b) (h' : ∀ b, θ b ≠ 0 → φ b = φ' b) : mono φ θ = mono φ' θ' := by
  ext a b
  simp only [mono_apply]
  by_cases hθ : θ b = 0
  · rw [← h b, hθ]; simp
  · rw [h' b hθ, h b]

/-- `⟨b|_w` restricts to the live qubits after discarding `w`, with amplitude `[z_w = b]`. -/
lemma discBitsG_bembH {L : Finset ℕ} {w : ℕ} (hw : w ∈ L) (b : Bool) :
    (bemb (discBitsG L w b))ᴴ =
      mono (restrG L w) fun z => if z ⟨w, hw⟩ = b then 1 else 0 := by
  ext z' z
  rw [conjTranspose_apply, bemb_apply, mono_apply]
  have key : z = discBitsG L w b z' ↔ z' = restrG L w z ∧ z ⟨w, hw⟩ = b := by
    constructor
    · rintro rfl
      refine ⟨?_, by simp [discBitsG]⟩
      funext l
      simp only [restrG, discBitsG, dif_neg (Finset.mem_erase.1 l.2).1]
    · rintro ⟨rfl, hb⟩
      funext l
      simp only [discBitsG, restrG]
      split_ifs with h
      · rw [← hb]; congr 1; exact Subtype.ext h
      · rfl
  by_cases h1 : z = discBitsG L w b z'
  · obtain ⟨h2, h3⟩ := key.1 h1
    rw [if_pos h1, if_pos h2, if_pos h3, star_one]
  · rw [if_neg h1, star_zero]
    by_cases h2 : z' = restrG L w z
    · rw [if_pos h2, if_neg (fun h3 => h1 (key.2 ⟨h2, h3⟩))]
    · rw [if_neg h2]

/-- A discard, outcome zero: the measurement projector on the position of `w`. -/
lemma proj_embG_discard {L : Finset ℕ} {σ : Wr L → DynCirc.Pos n m}
    (hσ : Function.Injective σ) {w : ℕ} (hw : w ∈ L) :
    Circ.proj (σ ⟨w, hw⟩) false * embG σ =
      embG (ersG σ w) * (bemb (discBitsG L w false))ᴴ := by
  rw [discBitsG_bembH hw, Circ.proj, embG, embG, bemb, bemb, mono_mul_mono, mono_mul_mono]
  apply mono_eq_of_gen
  · intro z
    simp only [one_mul, mul_one]
    rw [zeroExt_apply_image hσ]
  · intro z hz
    simp only [mul_one] at hz
    rw [zeroExt_apply_image hσ] at hz
    have hz' : z ⟨w, hw⟩ = false := by
      by_contra h; exact hz (if_neg h)
    simp only [Function.comp_apply, id]
    rw [← update_zeroExt_erase hσ hw z]
    symm
    apply Function.update_eq_self_iff.2
    exact ((zeroExt_apply_image hσ z ⟨w, hw⟩).trans hz').symm

/-- A discard, outcome one: the measurement projector followed by `X`. -/
lemma xproj_embG_discard {L : Finset ℕ} {σ : Wr L → DynCirc.Pos n m}
    (hσ : Function.Injective σ) {w : ℕ} (hw : w ∈ L) :
    (Gate.x (σ ⟨w, hw⟩)).op * Circ.proj (σ ⟨w, hw⟩) true * embG σ =
      embG (ersG σ w) * (bemb (discBitsG L w true))ᴴ := by
  rw [discBitsG_bembH hw, Gate.op_eq_mono _ rfl, Circ.proj, embG, embG, bemb, bemb,
    mono_mul_mono, mono_mul_mono, mono_mul_mono]
  apply mono_eq_of_gen
  · intro z
    simp only [Gate.ph, one_mul, mul_one]
    rw [zeroExt_apply_image hσ]
  · intro z hz
    simp only [Gate.ph, one_mul, mul_one] at hz
    rw [zeroExt_apply_image hσ] at hz
    have hz' : z ⟨w, hw⟩ = true := by
      by_contra h; exact hz (if_neg h)
    simp only [Function.comp_apply, id, Gate.fn, xFun]
    rw [← update_zeroExt_erase hσ hw z]
    congr 1
    rw [zeroExt_apply_image hσ, hz']
    rfl

end Sim

/-! ### The swaps onto the data positions -/

section Swaps

variable {n m : ℕ}

/-- The product of the matrices of a list of gates, the first gate acting first. -/
noncomputable def opsProd {ι : Type*} [Fintype ι] [DecidableEq ι] : List (Gate ι) → Op ι
  | [] => 1
  | g :: gs => opsProd gs * g.op

lemma recs_ofList_gen {ι : Type*} [Fintype ι] [DecidableEq ι] (gs : List (Gate ι)) :
    (Circ.ofList gs).recs = [opsProd gs] := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [Circ.ofList, Circ.recs, ih, opsProd, List.map_cons, List.map_nil]

lemma opsProd_append {ι : Type*} [Fintype ι] [DecidableEq ι] (l₁ l₂ : List (Gate ι)) :
    opsProd (l₁ ++ l₂) = opsProd l₂ * opsProd l₁ := by
  induction l₁ with
  | nil => simp [opsProd]
  | cons g l ih => simp only [List.cons_append, opsProd, ih, Matrix.mul_assoc]

lemma op_cnot_gen {ι : Type*} [Fintype ι] [DecidableEq ι] (c t : ι) :
    (Gate.cnot c t).op = bemb (cnotFun c t) := by
  rw [Gate.op_eq_mono _ rfl]
  rfl

/-- Three `CNOT` gates exchange two wires. -/
lemma cnot3 {ι : Type*} [DecidableEq ι] {p q : ι} (hpq : p ≠ q) (x : Bits ι) :
    cnotFun p q (cnotFun q p (cnotFun p q x)) = fun r => x (Equiv.swap p q r) := by
  funext r
  have hqp : q ≠ p := Ne.symm hpq
  simp only [cnotFun, if_neg hpq, if_neg hqp]
  rcases Bool.eq_false_or_eq_true (x p) with hp | hp <;>
  rcases Bool.eq_false_or_eq_true (x q) with hq | hq <;>
  by_cases hrp : r = p <;> by_cases hrq : r = q <;>
  simp_all [Equiv.swap_apply_def]

lemma zeroExt_swap {L : Finset ℕ} {σ : Wr L → DynCirc.Pos n m} (hσ : Function.Injective σ)
    (p q : DynCirc.Pos n m) (z : Bits (Wr L)) :
    (fun r => zeroExt σ z (Equiv.swap p q r)) = zeroExt (fun l => Equiv.swap p q (σ l)) z := by
  have hσ' : Function.Injective (fun l => Equiv.swap p q (σ l)) :=
    (Equiv.injective _).comp hσ
  funext r
  by_cases h : ∃ l, σ l = Equiv.swap p q r
  · obtain ⟨l, hl⟩ := h
    have h2 : (fun l => Equiv.swap p q (σ l)) l = r := by
      simp only [hl, Equiv.swap_apply_self]
    rw [← hl, zeroExt_apply_image hσ, ← h2, zeroExt_apply_image hσ']
  · rw [zeroExt_apply_of_not_mem _ _ h, zeroExt_apply_of_not_mem]
    rintro ⟨l, hl⟩
    apply h
    refine ⟨l, ?_⟩
    have hl' : Equiv.swap p q (σ l) = r := hl
    rw [← hl', Equiv.swap_apply_self]

/-- The three `CNOT` gates act on the embedded live qubits as the exchange of the positions. -/
lemma opsProd_swap3_embG {L : Finset ℕ} {σ : Wr L → DynCirc.Pos n m}
    (hσ : Function.Injective σ) {p q : DynCirc.Pos n m} (hpq : p ≠ q) :
    opsProd (swap3 p q) * embG σ = embG (fun l => Equiv.swap p q (σ l)) := by
  simp only [swap3, opsProd, op_cnot_gen, Matrix.one_mul, embG, bemb_mul_bemb]
  congr 1
  funext z
  simp only [Function.comp_apply]
  rw [cnot3 hpq, zeroExt_swap hσ]

/-- **The swaps act as the change of placement.** -/
lemma swapsG_embG {L : Finset ℕ} (o : Fin n → Wr L) (is : List (Fin n)) :
    ∀ σ : Wr L → DynCirc.Pos n m, Function.Injective σ →
      opsProd (swapsG o σ is) * embG σ = embG (finG o σ is) ∧
        Function.Injective (finG o σ is) := by
  induction is with
  | nil => intro σ hσ; exact ⟨by simp [swapsG, finG, opsProd], hσ⟩
  | cons i is ih =>
    intro σ hσ
    by_cases h : σ (o i) = dat i
    · simp only [swapsG, finG, if_pos h]
      exact ih σ hσ
    · simp only [swapsG, finG, if_neg h]
      have hσ' : Function.Injective (fun l => Equiv.swap (σ (o i)) (dat i) (σ l)) :=
        (Equiv.injective _).comp hσ
      obtain ⟨h1, h2⟩ := ih _ hσ'
      refine ⟨?_, h2⟩
      rw [opsProd_append, Matrix.mul_assoc, opsProd_swap3_embG hσ h, h1]

/-- **After the swaps, the output qubit `o j` is on the data position `j`.** -/
lemma finG_out {L : Finset ℕ} (o : Fin n → Wr L) (ho : Function.Injective o)
    (is : List (Fin n)) : ∀ σ : Wr L → DynCirc.Pos n m, Function.Injective σ → is.Nodup →
      (∀ j, j ∉ is → σ (o j) = dat j) → ∀ j, finG o σ is (o j) = dat j := by
  induction is with
  | nil => intro σ _ _ h j; exact h j (by simp)
  | cons i is ih =>
    intro σ hσ hnd hdone
    rw [List.nodup_cons] at hnd
    by_cases h : σ (o i) = dat i
    · simp only [finG, if_pos h]
      refine ih σ hσ hnd.2 fun j hj => ?_
      by_cases hji : j = i
      · rw [hji]; exact h
      · exact hdone j (by simp [hji, hj])
    · simp only [finG, if_neg h]
      refine ih _ ((Equiv.injective _).comp hσ) hnd.2 fun j hj => ?_
      by_cases hji : j = i
      · rw [hji]
        exact Equiv.swap_apply_left _ _
      · have hj' := hdone j (by simp [hji, hj])
        show Equiv.swap (σ (o i)) (dat i) (σ (o j)) = dat j
        rw [hj']
        apply Equiv.swap_apply_of_ne_of_ne
        · intro e
          apply hji
          apply ho
          apply hσ
          rw [hj', e]
        · intro e
          exact hji (dat_injective e)

lemma swapsG_props {L : Finset ℕ} (o : Fin n → Wr L) (is : List (Fin n)) :
    ∀ σ : Wr L → DynCirc.Pos n m, ∀ g ∈ swapsG o σ is,
      g.Elem ∧ g.tof = 0 ∧ g.cost = 0 ∧ g.isToffoli = false := by
  induction is with
  | nil => intro σ g hg; simp [swapsG] at hg
  | cons i is ih =>
    intro σ g hg
    by_cases h : σ (o i) = dat i
    · simp only [swapsG, if_pos h] at hg
      exact ih σ g hg
    · simp only [swapsG, if_neg h, List.mem_append] at hg
      rcases hg with hg | hg
      · simp only [swap3, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact ⟨h, rfl, rfl, rfl⟩
        · exact ⟨Ne.symm h, rfl, rfl, rfl⟩
        · exact ⟨h, rfl, rfl, rfl⟩
      · exact ih _ g hg

lemma swapsG_length {L : Finset ℕ} (o : Fin n → Wr L) (is : List (Fin n)) :
    ∀ σ : Wr L → DynCirc.Pos n m, (swapsG o σ is).length ≤ 3 * is.length := by
  induction is with
  | nil => intro σ; simp [swapsG]
  | cons i is ih =>
    intro σ
    by_cases h : σ (o i) = dat i
    · simp only [swapsG, if_pos h, List.length_cons]
      have := ih σ
      omega
    · simp only [swapsG, if_neg h, List.length_append, swap3, List.length_cons,
        List.length_nil]
      have := ih (fun l => Equiv.swap (σ (o i)) (dat i) (σ l))
      omega

lemma ofList_tofCount {ι : Type*} [DecidableEq ι] (gs : List (Gate ι))
    (h : ∀ g ∈ gs, g.tof = 0) : (Circ.ofList gs).tofCount = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [Circ.ofList, Circ.tofCount, h g (by simp), zero_add]
    exact ih fun g' hg' => h g' (by simp [hg'])

lemma ofList_tcount {ι : Type*} (gs : List (Gate ι))
    (h : ∀ g ∈ gs, g.cost = 0) : (Circ.ofList gs).tcount = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [Circ.ofList, Circ.tcount, h g (by simp), zero_add]
    exact ih fun g' hg' => h g' (by simp [hg'])

lemma ofList_opCount {ι : Type*} [DecidableEq ι] (gs : List (Gate ι)) :
    (Circ.ofList gs).opCount = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [Circ.ofList, Circ.opCount, ih, List.length_cons]; omega

lemma ofList_elem {ι : Type*} [DecidableEq ι] (gs : List (Gate ι))
    (h : ∀ g ∈ gs, g.Elem) : (Circ.ofList gs).Elem := by
  induction gs with
  | nil => trivial
  | cons g gs ih => exact ⟨h g (by simp), ih fun g' hg' => h g' (by simp [hg'])⟩

lemma ofList_noToffoli {ι : Type*} (gs : List (Gate ι))
    (h : ∀ g ∈ gs, g.isToffoli = false) : (Circ.ofList gs).NoToffoli := by
  induction gs with
  | nil => trivial
  | cons g gs ih => exact ⟨h g (by simp), ih fun g' hg' => h g' (by simp [hg'])⟩

end Swaps

/-! ### The final read-out -/

section Stop

variable {n m : ℕ} {L : Finset ℕ} {out : Fin n → ℕ}

private lemma bembH_mul_apply_gen {α β γ : Type*} [Fintype α] [DecidableEq α] (f : β → α)
    (M : Matrix α γ ℂ) (b : β) (c : γ) : ((bemb f)ᴴ * M) b c = M (f b) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f b)]
  · simp [conjTranspose_apply, bemb_apply]
  · intro a _ ha
    simp [conjTranspose_apply, bemb_apply, ha]
  · simp

/-- A value of the non-output live qubits, extended by zero to all live qubits. -/
def liftR (u : Bits (Wr (restG L out))) : Bits (Wr L) :=
  fun l => if h : l.1 ∈ restG L out then u ⟨l.1, h⟩ else false

/-- The value of the non-output live qubits. -/
def restOf (z : Bits (Wr L)) : Bits (Wr (restG L out)) :=
  fun r => z ⟨r.1, (Finset.mem_filter.1 r.2).1⟩

/-- The value of the temporaries holding the non-output live qubits at the value `u`. -/
noncomputable def eG (τ : Wr L → DynCirc.Pos n m) (u : Bits (Wr (restG L out))) :
    Bits (Empty ⊕ Fin m) :=
  Sum.elim (fun e => e.elim) fun q => zeroExt τ (liftR u) (.inr q)

variable {hmem : ∀ i, out i ∈ L} {τ : Wr L → DynCirc.Pos n m}

lemma not_out_of_temp (_hτ : Function.Injective τ)
    (hd : ∀ i, τ ⟨out i, hmem i⟩ = dat i) {l : Wr L} {q : Fin m} (hl : τ l = .inr q) :
    l.1 ∈ restG L out := by
  refine Finset.mem_filter.2 ⟨l.2, fun i e => ?_⟩
  have h1 : (⟨out i, hmem i⟩ : Wr L) = l := Subtype.ext e
  have h2 := hd i
  rw [h1, hl] at h2
  exact Sum.inr_ne_inl h2

lemma temp_of_rest (hτ : Function.Injective τ)
    (hd : ∀ i, τ ⟨out i, hmem i⟩ = dat i) (r : Wr (restG L out)) :
    ∃ q, τ ⟨r.1, (Finset.mem_filter.1 r.2).1⟩ = .inr q := by
  rcases h : τ ⟨r.1, (Finset.mem_filter.1 r.2).1⟩ with (i | e) | q
  · exfalso
    have h1 : τ ⟨out i, hmem i⟩ = τ ⟨r.1, (Finset.mem_filter.1 r.2).1⟩ := by
      rw [hd i, h]; rfl
    have h2 := congrArg Subtype.val (hτ h1)
    exact (Finset.mem_filter.1 r.2).2 i h2
  · exact e.elim
  · exact ⟨q, rfl⟩

lemma temp_value (hτ : Function.Injective τ)
    (hd : ∀ i, τ ⟨out i, hmem i⟩ = dat i) (z : Bits (Wr L)) (q : Fin m) :
    zeroExt τ z (.inr q) = zeroExt τ (liftR (restOf (out := out) z)) (.inr q) := by
  by_cases h : ∃ l, τ l = .inr q
  · obtain ⟨l, hl⟩ := h
    have hr := not_out_of_temp (hmem := hmem) hτ hd hl
    rw [← hl, zeroExt_apply_image hτ, zeroExt_apply_image hτ]
    simp only [liftR, dif_pos hr, restOf]
  · rw [zeroExt_apply_of_not_mem _ _ h, zeroExt_apply_of_not_mem _ _ h]

lemma eG_inr (hτ : Function.Injective τ) (u : Bits (Wr (restG L out)))
    (r : Wr (restG L out)) {q : Fin m} (hq : τ ⟨r.1, (Finset.mem_filter.1 r.2).1⟩ = .inr q) :
    eG τ u (.inr q) = u r := by
  simp only [eG, Sum.elim_inr]
  rw [← hq, zeroExt_apply_image hτ]
  simp only [liftR, dif_pos r.2]

lemma eG_injective (hτ : Function.Injective τ) (hd : ∀ i, τ ⟨out i, hmem i⟩ = dat i) :
    Function.Injective (eG (out := out) τ) := by
  intro u u' h
  funext r
  obtain ⟨q, hq⟩ := temp_of_rest (hmem := hmem) hτ hd r
  have h1 := congrFun h (.inr q)
  rwa [eG_inr hτ u r hq, eG_inr hτ u' r hq] at h1

lemma join_eq_iff (hτ : Function.Injective τ) (hd : ∀ i, τ ⟨out i, hmem i⟩ = dat i)
    (x : Bits (Fin n)) (v : Bits (Empty ⊕ Fin m)) (z : Bits (Wr L)) :
    (Sum.elim (Sum.elim x (v ∘ Sum.inl)) (v ∘ Sum.inr) : Bits (DynCirc.Pos n m)) =
        zeroExt τ z ↔
      (∀ i, z ⟨out i, hmem i⟩ = x i) ∧ v = eG τ (restOf (out := out) z) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have h1 := congrFun h (dat i)
      have h2 : zeroExt τ z (dat i) = z ⟨out i, hmem i⟩ := by
        rw [← hd i, zeroExt_apply_image hτ]
      rw [h2] at h1
      exact h1.symm
    · funext t
      rcases t with e | q
      · exact e.elim
      · have h1 := congrFun h (.inr q)
        simp only [Sum.elim_inr, Function.comp_apply] at h1
        rw [h1, temp_value (hmem := hmem) hτ hd z q]
        rfl
  · rintro ⟨h1, h2⟩
    funext t
    rcases t with (i | e) | q
    · show x i = zeroExt τ z (dat i)
      rw [← hd i, zeroExt_apply_image hτ]
      exact (h1 i).symm
    · exact e.elim
    · show v (.inr q) = zeroExt τ z (.inr q)
      rw [h2, temp_value (hmem := hmem) hτ hd z q]
      rfl

lemma outRow_embG_apply (v : Bits (Empty ⊕ Fin m)) (x : Bits (Fin n)) (z : Bits (Wr L)) :
    (outRow n v * embG τ) x z =
      if (Sum.elim (Sum.elim x (v ∘ Sum.inl)) (v ∘ Sum.inr) : Bits (DynCirc.Pos n m)) =
        zeroExt τ z then 1 else 0 := by
  rw [outRow, embG, bembH_mul_apply_gen, bemb_apply]

/-- Reading the data positions at the value `eG τ u` of the temporaries is the read-out of the
program at the value `u` of the non-output live qubits. -/
lemma outRow_eG (hτ : Function.Injective τ) (hd : ∀ i, τ ⟨out i, hmem i⟩ = dat i)
    (u : Bits (Wr (restG L out))) : outRow n (eG τ u) * embG τ = outG L out u := by
  ext x z
  rw [outRow_embG_apply, outG, Matrix.of_apply]
  have key : (Sum.elim (Sum.elim x (eG τ u ∘ Sum.inl)) (eG τ u ∘ Sum.inr) :
        Bits (DynCirc.Pos n m)) = zeroExt τ z ↔
      (∀ i (h : out i ∈ L), z ⟨out i, h⟩ = x i) ∧
        (∀ r : Wr (restG L out), z ⟨r.1, (Finset.mem_filter.1 r.2).1⟩ = u r) := by
    rw [join_eq_iff (hmem := hmem) hτ hd]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i _ => h1 i, fun r => ?_⟩
      have h3 := eG_injective (hmem := hmem) hτ hd h2
      rw [h3]
      rfl
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => h1 i (hmem i), ?_⟩
      have h3 : u = restOf (out := out) z := funext fun r => (h2 r).symm
      rw [h3]
  by_cases hc : (Sum.elim (Sum.elim x (eG τ u ∘ Sum.inl)) (eG τ u ∘ Sum.inr) :
      Bits (DynCirc.Pos n m)) = zeroExt τ z
  · rw [if_pos hc, if_pos (key.1 hc)]
  · rw [if_neg hc, if_neg (fun h => hc (key.2 h))]

lemma outRow_embG_zero (hτ : Function.Injective τ) (hd : ∀ i, τ ⟨out i, hmem i⟩ = dat i)
    (v : Bits (Empty ⊕ Fin m)) (hv : v ∉ Set.range (eG (out := out) τ)) :
    outRow n v * embG τ = 0 := by
  ext x z
  rw [outRow_embG_apply, Matrix.zero_apply, if_neg]
  intro h
  exact hv ⟨restOf (out := out) z, ((join_eq_iff (hmem := hmem) hτ hd x v z).1 h).2.symm⟩

/-- **The final read-out**: refining all temporaries is refining the non-output live qubits. -/
lemma sum_outRow_embG (hτ : Function.Injective τ) (hd : ∀ i, τ ⟨out i, hmem i⟩ = dat i)
    (k : ℕ) (Y : Matrix (Bits (Wr L) × Fin k) (Bits (Wr L) × Fin k) ℂ) :
    ∑ v : Bits (Empty ⊕ Fin m), conjRef k (outRow n v * embG τ) Y =
      ∑ u : Bits (Wr (restG L out)), conjRef k (outG L out u) Y := by
  symm
  refine Fintype.sum_of_injective (eG τ) (eG_injective (hmem := hmem) hτ hd) _ _ ?_ ?_
  · intro v hv
    rw [outRow_embG_zero (hmem := hmem) hτ hd v hv, conjRef_zero]
  · intro u
    rw [outRow_eG (hmem := hmem) hτ hd u]

end Stop

/-! ### The compiled circuit simulates the program -/

section Sim2

variable {n m : ℕ}

/-- One step of the compiled circuit, moved to the input of the continuation. -/
lemma map_stepG {L L' : Finset ℕ} {σ : Wr L → DynCirc.Pos n m} {σ' : Wr L' → DynCirc.Pos n m}
    (l : List (Op (DynCirc.Pos n m))) {G : Op (DynCirc.Pos n m)}
    {K : Matrix (Bits (Wr L')) (Bits (Wr L)) ℂ} (hG : G * embG σ = embG σ' * K) (k : ℕ)
    (Y : Matrix (Bits (Wr L) × Fin k) (Bits (Wr L) × Fin k) ℂ) :
    ((l.map fun R => R * G).map fun R =>
        ∑ v : Bits (Empty ⊕ Fin m), conjRef k (outRow n v * R * embG σ) Y) =
      l.map fun R => ∑ v : Bits (Empty ⊕ Fin m),
        conjRef k (outRow n v * R * embG σ') (conjRef k K Y) := by
  rw [List.map_map]
  refine List.map_congr_left fun R _ => Finset.sum_congr rfl fun v _ => ?_
  rw [← conjRef_mul]
  congr 1
  simp only [Matrix.mul_assoc, hG]

/-- One step of the program, moved to the input of the continuation. -/
lemma kraus_stepG {β γ : Type*} [Fintype β] [Fintype γ]
    (l : List (Matrix (Bits (Fin n)) β ℂ)) (K : Matrix β γ ℂ) (k : ℕ)
    (Y : Matrix (γ × Fin k) (γ × Fin k) ℂ) :
    ((l.map fun K' => K' * K).map fun K' => conjRef k K' Y) =
      l.map fun K' => conjRef k K' (conjRef k K Y) := by
  rw [List.map_map]
  exact List.map_congr_left fun K' _ => conjRef_mul k K' K Y

private lemma map_mul_map_mul_gen {α : Type*} [Fintype α] (l : List (Matrix α α ℂ))
    (A B : Matrix α α ℂ) :
    ((l.map fun R => R * A).map fun R => R * B) = l.map fun R => R * (A * B) := by
  rw [List.map_map]
  exact List.map_congr_left fun R _ => Matrix.mul_assoc R A B

/-- A preparation is compiled on a free position. -/
lemma allocG_prep_eq {L : Finset ℕ} (σ : Wr L → DynCirc.Pos n m) {w : ℕ} {c : DynCircGen n}
    (hw : w ∉ L) (hpk : peakG L (DynCircGen.prep w c) ≤ n + m) :
    ∃ q, (∀ l, σ l ≠ q) ∧
      allocG m L σ (DynCircGen.prep w c) = allocG m (insert w L) (insG σ w q) c := by
  have hcard : L.card < n + m := by
    have h1 := card_le_peakG (insert w L) c
    rw [Finset.card_insert_of_notMem hw] at h1
    have h2 : peakG (insert w L) c ≤ n + m := le_trans (le_max_right _ _) hpk
    omega
  obtain ⟨q, hq, hqf⟩ := freeG_spec σ hcard
  exact ⟨q, hqf, by simp only [allocG, hq]⟩

/-- **The compiled circuit has the channel of the program.** For a program respecting the live
discipline, starting from the live qubits `L` with an injective placement `σ` and at most `n + m`
live qubits at any time, the refined channel of the compiled circuit on the embedded live qubits
is the Kraus channel of the program. -/
theorem allocG_channel (c : DynCircGen n) : ∀ (L : Finset ℕ) (σ : Wr L → DynCirc.Pos n m),
    Function.Injective σ → WFG L c → peakG L c ≤ n + m →
    ∀ (k : ℕ) (Y : Matrix (Bits (Wr L) × Fin k) (Bits (Wr L) × Fin k) ℂ),
      ((allocG m L σ c).recs.map fun R =>
          ∑ v : Bits (Empty ⊕ Fin m), conjRef k (outRow n v * R * embG σ) Y).sum =
        ((krausG L c).map fun K => conjRef k K Y).sum := by
  induction c with
  | stop out =>
    intro L σ hσ hwf _ k Y
    obtain ⟨hinj, hmem⟩ := hwf
    have hoinj : Function.Injective (fun i => (⟨out i, hmem i⟩ : Wr L)) :=
      fun i j h => hinj (congrArg Subtype.val h)
    have e1 : allocG m L σ (DynCircGen.stop out) =
        Circ.ofList (swapsG (fun i => (⟨out i, hmem i⟩ : Wr L)) σ (List.finRange n)) := by
      simp only [allocG, dif_pos hmem]
    obtain ⟨hS, hτ⟩ := swapsG_embG (fun i => (⟨out i, hmem i⟩ : Wr L)) (List.finRange n) σ hσ
    have hfin := finG_out _ hoinj (List.finRange n) σ hσ (List.nodup_finRange n)
      (fun j hj => absurd (List.mem_finRange j) hj)
    rw [e1, recs_ofList_gen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    simp only [Matrix.mul_assoc, hS]
    rw [sum_outRow_embG (hmem := hmem) hτ hfin, krausG, List.map_map]
    exact (Finset.sum_map_toList _ _).symm
  | prep w c ih =>
    intro L σ hσ hwf hpk k Y
    obtain ⟨hw, hwf'⟩ := hwf
    have hpk' : peakG (insert w L) c ≤ n + m := le_trans (le_max_right _ _) hpk
    obtain ⟨q, hqf, e1⟩ := allocG_prep_eq σ hw hpk
    have hσ' := insG_injective (w := w) hσ hqf
    rw [e1, krausG, kraus_stepG, ← ih (insert w L) (insG σ w q) hσ' hwf' hpk' k]
    congr 1
    refine List.map_congr_left fun R _ => Finset.sum_congr rfl fun v _ => ?_
    rw [embG_prep hσ hw hqf, ← Matrix.mul_assoc, conjRef_mul]
  | gate g c ih =>
    intro L σ hσ hwf hpk k Y
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hwf.1
    have hpk' : peakG L c ≤ n + m := le_trans (le_max_right _ _) hpk
    have e1 : allocG m L σ (DynCircGen.gate g c) = .gate (g'.map σ) (allocG m L σ c) := by
      simp only [allocG, hg]
    have e2 : krausG L (DynCircGen.gate g c) =
        (krausG L c).map fun K : Matrix (Bits (Fin n)) (Bits (Wr L)) ℂ => K * g'.op := by
      simp only [krausG, hg]
    rw [e1, e2, Circ.recs, map_stepG _ (op_embG hσ g') k Y, ih L σ hσ hwf.2 hpk' k, kraus_stepG]
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L σ hσ hwf hpk k Y
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have hpk₀ : peakG L c₀ ≤ n + m :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpk
    have hpk₁ : peakG L c₁ ≤ n + m :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpk
    have e1 : allocG m L σ (DynCircGen.meas w c₀ c₁) =
        .meas (σ u) (allocG m L σ c₀) (allocG m L σ c₁) := by
      simp only [allocG, hu]
    have e2 : krausG L (DynCircGen.meas w c₀ c₁) =
        (krausG L c₀).map (fun K : Matrix (Bits (Fin n)) (Bits (Wr L)) ℂ =>
            K * Circ.proj u false) ++
          (krausG L c₁).map (fun K : Matrix (Bits (Fin n)) (Bits (Wr L)) ℂ =>
            K * Circ.proj u true) := by
      simp only [krausG, hu]
    rw [e1, e2, Circ.recs, List.map_append, List.sum_append, List.map_append, List.sum_append,
      map_stepG _ (proj_embG hσ u false) k Y, map_stepG _ (proj_embG hσ u true) k Y,
      ih₀ L σ hσ hwf.2.1 hpk₀ k, ih₁ L σ hσ hwf.2.2 hpk₁ k, kraus_stepG, kraus_stepG]
  | reset w c ih =>
    intro L σ hσ hwf hpk k Y
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have hpk' : peakG L c ≤ n + m := le_trans (le_max_right _ _) hpk
    have e1 : allocG m L σ (DynCircGen.reset w c) = .meas (σ u) (allocG m L σ c)
        (.gate (.x (σ u)) (allocG m L σ c)) := by
      simp only [allocG, hu]
    have e2 : krausG L (DynCircGen.reset w c) =
        (krausG L c).map (fun K : Matrix (Bits (Fin n)) (Bits (Wr L)) ℂ =>
            K * Circ.proj u false) ++
          (krausG L c).map (fun K : Matrix (Bits (Fin n)) (Bits (Wr L)) ℂ =>
            K * ((Gate.x u).op * Circ.proj u true)) := by
      simp only [krausG, hu]
    have hX : (Gate.x (σ u)).op * Circ.proj (σ u) true * embG σ =
        embG σ * ((Gate.x u).op * Circ.proj u true) := by
      rw [Matrix.mul_assoc, proj_embG hσ u true, ← Matrix.mul_assoc,
        show (Gate.x (σ u)).op = ((Gate.x u).map σ).op from rfl,
        op_embG hσ, Matrix.mul_assoc]
    rw [e1, e2, Circ.recs, Circ.recs, map_mul_map_mul_gen, List.map_append, List.sum_append,
      List.map_append, List.sum_append, map_stepG _ (proj_embG hσ u false) k Y,
      map_stepG _ hX k Y, ih L σ hσ hwf.2 hpk' k, ih L σ hσ hwf.2 hpk' k, kraus_stepG,
      kraus_stepG]
  | discard w c ih =>
    intro L σ hσ hwf hpk k Y
    obtain ⟨hw, hwf'⟩ := hwf
    have hpk' : peakG (L.erase w) c ≤ n + m := le_trans (le_max_right _ _) hpk
    have hσ' := ersG_injective hσ w
    have e1 : allocG m L σ (DynCircGen.discard w c) = .meas (σ ⟨w, hw⟩)
        (allocG m (L.erase w) (ersG σ w) c)
        (.gate (.x (σ ⟨w, hw⟩)) (allocG m (L.erase w) (ersG σ w) c)) := by
      simp only [allocG, liveG_of_mem hw]
    rw [e1, krausG, Circ.recs, Circ.recs, map_mul_map_mul_gen, List.map_append, List.sum_append,
      List.map_append, List.sum_append, map_stepG _ (proj_embG_discard hσ hw) k Y,
      map_stepG _ (xproj_embG_discard hσ hw) k Y, ih (L.erase w) _ hσ' hwf' hpk' k,
      ih (L.erase w) _ hσ' hwf' hpk' k, kraus_stepG, kraus_stepG]

end Sim2

end GenModel

end Graded
