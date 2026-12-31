import GradedSynthesis.Closures.DynamicModel.LiveClifford
import GradedSynthesis.Closures.Elementary.CliffordTElem

/-!
# Circuits on fixed qubits as circuits with preparations and discards

The circuits constructed for the upper bounds of Theorem 2.1 act on a fixed set of qubits. The
lower bounds of Section 10 hold for circuits that prepare, measure, reset and discard qubits and
return an ordered list of output qubits (`PaperCircuitGen24`). Here a circuit of the first kind is
written as one of the second kind: number the data qubits `0, …, n - 1` and the `m` work qubits
`n, …, n + m - 1`, prepare the work qubits in `|0⟩`, run the circuit, return the data qubits and
discard the rest.

* `load`, `prepAll`: the program of a circuit on live qubits, and the preparation of a list of
  qubits, with their counts and Kraus operators.
* `CliffordT`: the programs of one-qubit Clifford, `CNOT`, `T` and `T†` gates.
* `liveCircuit`: the resulting circuit. `liveCircuit_sum`: both circuits have the same Kraus
  operators.
* `exists_live`: a circuit of the upper bounds gives a circuit of the general model with the same
  error, Toffoli count, `T` count, gate count and number of qubits.
-/

open Matrix

namespace Graded.Paper.FixedQubits

open Lower GenModel DynCircGen

variable {n : ℕ} {S : Finset ℕ}

/-! ### Programs of Clifford and `T` gates -/

/-- A one-qubit Clifford gate, a `T` or `T†` gate, or a `CNOT` gate on two distinct qubits. -/
def GateCliffordT {ι : Type*} : GenModel.Gate24 ι → Prop
  | .base g => g.ElemCT
  | .cliff1 _ _ _ => True

/-- Every gate of the program is a one-qubit Clifford, `CNOT`, `T` or `T†` gate. -/
def CliffordT : DynCircGen24 n → Prop
  | .stop _ => True
  | .prep _ c => CliffordT c
  | .gate g c => GateCliffordT g ∧ CliffordT c
  | .meas _ c₀ c₁ => CliffordT c₀ ∧ CliffordT c₁
  | .reset _ c => CliffordT c
  | .discard _ c => CliffordT c

lemma CliffordT.noToffoli {c : DynCircGen24 n} (h : CliffordT c) : c.NoToffoli := by
  induction c with
  | stop out => trivial
  | prep w c ih => exact ih h
  | gate g c ih =>
    refine ⟨?_, ih h.2⟩
    cases g with
    | base g => exact Gate.ElemCT.isToffoli_false h.1
    | cliff1 w V hV => rfl
  | meas w c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩
  | reset w c ih => exact ih h
  | discard w c ih => exact ih h

/-! ### A circuit on live qubits as a program -/

/-- The program that runs the circuit `c` on the live qubits `S` and then returns the qubits
`out`. -/
def load (out : Fin n → ℕ) : Circ (Wr S) → DynCircGen24 n
  | .stop => .stop out
  | .gate g c => .gate (.base (g.map Subtype.val)) (load out c)
  | .meas u c₀ c₁ => .meas u.1 (load out c₀) (load out c₁)

lemma liveG_val (u : Wr S) : liveG S u.1 = some u := dif_pos u.2

lemma gateLive24_val (g : Gate (Wr S)) :
    DynCircGen24.gateLive24 S (.base (g.map Subtype.val)) = some (.base g) := by
  cases g <;> simp [DynCircGen24.gateLive24, gateLiveG, Gate.map, liveG_val]

lemma load_wf {out : Fin n → ℕ} (h : Function.Injective out) (hS : ∀ i, out i ∈ S)
    (c : Circ (Wr S)) : DynCircGen24.WF S (load out c) := by
  induction c with
  | stop => exact ⟨h, hS⟩
  | gate g c ih => exact ⟨by rw [gateLive24_val]; rfl, ih⟩
  | meas u c₀ c₁ ih₀ ih₁ => exact ⟨by rw [liveG_val]; rfl, ih₀, ih₁⟩

lemma load_elem (out : Fin n → ℕ) {c : Circ (Wr S)} (h : c.Elem) : (load out c).Elem := by
  induction c with
  | stop => trivial
  | gate g c ih => exact ⟨Gate.Elem.map h.1 Subtype.val_injective, ih h.2⟩
  | meas u c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩

lemma load_noToffoli (out : Fin n → ℕ) {c : Circ (Wr S)} (h : c.NoToffoli) :
    (load out c).NoToffoli := by
  induction c with
  | stop => trivial
  | gate g c ih => exact ⟨(isToffoli_map_gen _ g).trans h.1, ih h.2⟩
  | meas u c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩

lemma load_cliffordT {ι : Type*} (out : Fin n → ℕ) (f : ι → Wr S) (hf : Function.Injective f)
    {c : Circ ι} (h : c.ElemCT) : CliffordT (load out (c.map f)) := by
  induction c with
  | stop => trivial
  | gate g c ih =>
    refine ⟨?_, ih h.2⟩
    have h1 := h.1
    cases g with
    | cnot c t => exact fun h2 => h1 (hf (Subtype.ext h2))
    | cz _ _ => exact h1
    | toffoli _ _ _ => exact h1
    | _ => trivial
  | meas u c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩

lemma noToffoli_map {ι κ : Type*} (f : ι → κ) {c : Circ ι} (h : c.NoToffoli) :
    (c.map f).NoToffoli := by
  induction c with
  | stop => trivial
  | gate g c ih => exact ⟨(isToffoli_map_gen _ g).trans h.1, ih h.2⟩
  | meas u c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩

lemma load_tofCount (out : Fin n → ℕ) (c : Circ (Wr S)) :
    (load out c).tofCount = c.tofCount := by
  induction c with
  | stop => rfl
  | gate g c ih => exact congrArg₂ (· + ·) (Gate.tof_map _ g) ih
  | meas u c₀ c₁ ih₀ ih₁ => exact congrArg₂ max ih₀ ih₁

lemma load_tcount (out : Fin n → ℕ) (c : Circ (Wr S)) : (load out c).tcount = c.tcount := by
  induction c with
  | stop => rfl
  | gate g c ih => exact congrArg₂ (· + ·) (Gate.cost_map _ g) ih
  | meas u c₀ c₁ ih₀ ih₁ => exact congrArg₂ max ih₀ ih₁

lemma load_opCount (out : Fin n → ℕ) (c : Circ (Wr S)) : (load out c).opCount = c.opCount := by
  induction c with
  | stop => rfl
  | gate g c ih => exact congrArg (1 + ·) ih
  | meas u c₀ c₁ ih₀ ih₁ => exact congrArg (1 + ·) (congrArg₂ max ih₀ ih₁)

lemma load_peak (out : Fin n → ℕ) (c : Circ (Wr S)) :
    DynCircGen24.peakG S (load out c) = S.card := by
  induction c with
  | stop => rfl
  | gate g c ih => simp [load, DynCircGen24.peakG, ih]
  | meas u c₀ c₁ ih₀ ih₁ => simp [load, DynCircGen24.peakG, ih₀, ih₁]

/-- The Kraus operators of `load out c`: one for each record of `c` and each value of the
discarded qubits. -/
lemma load_sum {M : Type*} [AddCommMonoid M] (out : Fin n → ℕ) (c : Circ (Wr S))
    (F : Matrix (Bits (Fin n)) (Bits (Wr S)) ℂ → M) :
    ((DynCircGen24.kraus S (load out c)).map F).sum =
      (c.recs.map fun R => ∑ u, F (outG S out u * R)).sum := by
  induction c generalizing F with
  | stop =>
    simp [load, DynCircGen24.kraus, Circ.recs, List.map_map, Finset.sum_map_toList]
  | gate g c ih =>
    simp only [load, DynCircGen24.kraus, gateLive24_val, Circ.recs, List.map_map]
    refine (ih fun K => F (K * g.op)).trans ?_
    simp only [Matrix.mul_assoc, Function.comp_def]
  | meas u c₀ c₁ ih₀ ih₁ =>
    simp only [load, DynCircGen24.kraus, liveG_val, Circ.recs, List.map_map, List.map_append,
      List.sum_append]
    refine (congrArg₂ (· + ·) (ih₀ fun K => F (K * Circ.proj u false))
      (ih₁ fun K => F (K * Circ.proj u true))).trans ?_
    simp only [Matrix.mul_assoc, Function.comp_def]

/-! ### Preparation of a list of qubits -/

/-- Prepare the qubits `ws` in `|0⟩`, then continue with `c`. -/
def prepAll (ws : List ℕ) (c : DynCircGen24 n) : DynCircGen24 n := ws.foldr .prep c

/-- The value `z` on the qubits `L` and zero on the other qubits of `S`. -/
def fill (L S : Finset ℕ) (z : Bits (Wr L)) : Bits (Wr S) :=
  fun v => if h : v.1 ∈ L then z ⟨v.1, h⟩ else false

lemma prepAll_elem (ws : List ℕ) {c : DynCircGen24 n} (h : c.Elem) : (prepAll ws c).Elem := by
  induction ws with
  | nil => exact h
  | cons w ws ih => exact ih

lemma prepAll_noToffoli (ws : List ℕ) {c : DynCircGen24 n} (h : c.NoToffoli) :
    (prepAll ws c).NoToffoli := by
  induction ws with
  | nil => exact h
  | cons w ws ih => exact ih

lemma prepAll_cliffordT (ws : List ℕ) {c : DynCircGen24 n} (h : CliffordT c) :
    CliffordT (prepAll ws c) := by
  induction ws with
  | nil => exact h
  | cons w ws ih => exact ih

lemma prepAll_tofCount (ws : List ℕ) (c : DynCircGen24 n) :
    (prepAll ws c).tofCount = c.tofCount := by
  induction ws with
  | nil => rfl
  | cons w ws ih => exact ih

lemma prepAll_tcount (ws : List ℕ) (c : DynCircGen24 n) : (prepAll ws c).tcount = c.tcount := by
  induction ws with
  | nil => rfl
  | cons w ws ih => exact ih

lemma prepAll_opCount (ws : List ℕ) (c : DynCircGen24 n) :
    (prepAll ws c).opCount = ws.length + c.opCount := by
  induction ws with
  | nil => simp [prepAll]
  | cons w ws ih =>
    change 1 + (prepAll ws c).opCount = _
    rw [ih, List.length_cons]
    ring

/-- Preparing the qubits `ws` turns the live set `L` into `S = L ∪ ws`: the program stays well
formed, the number of live qubits never exceeds that of the rest, and the Kraus operators are
those of the rest on inputs extended by zeros. -/
lemma prepAll_spec {c : DynCircGen24 n} (hc : DynCircGen24.WF S c) (ws : List ℕ) :
    ∀ L : Finset ℕ, ws.Nodup → (∀ w ∈ ws, w ∉ L) → (∀ v, v ∈ S ↔ v ∈ L ∨ v ∈ ws) →
      DynCircGen24.WF L (prepAll ws c) ∧
      (S.card ≤ DynCircGen24.peakG S c →
        DynCircGen24.peakG L (prepAll ws c) = DynCircGen24.peakG S c) ∧
      DynCircGen24.kraus L (prepAll ws c) =
        (DynCircGen24.kraus S c).map (· * bemb (fill L S)) := by
  induction ws with
  | nil =>
    intro L _ _ hS
    obtain rfl : S = L := Finset.ext fun v => by simp [hS]
    refine ⟨hc, fun _ => rfl, ?_⟩
    have h1 : (bemb (fill S S) : Matrix _ _ ℂ) = 1 := by
      rw [← mono_id_one, bemb]
      congr 1
      funext z v
      exact dif_pos v.2
    simp [h1, prepAll]
  | cons w ws ih =>
    intro L hn hd hS
    have hn' := List.nodup_cons.1 hn
    have hw : w ∉ L := hd w List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := ih (insert w L) hn'.2 (fun v hv hv' => by
        rcases Finset.mem_insert.1 hv' with rfl | h
        · exact hn'.1 hv
        · exact hd v (List.mem_cons_of_mem _ hv) h) fun v => by
      rw [hS, Finset.mem_insert, List.mem_cons]
      tauto
    refine ⟨⟨hw, h1⟩, fun hp => ?_, ?_⟩
    · change max L.card (DynCircGen24.peakG (insert w L) (prepAll ws c)) = _
      rw [h2 hp]
      exact max_eq_right ((Finset.card_le_card fun v hv => (hS v).2 (Or.inl hv)).trans hp)
    · change (DynCircGen24.kraus (insert w L) (prepAll ws c)).map (· * bemb (prepBitsG L w)) = _
      rw [h3, List.map_map]
      refine List.map_congr_left fun K _ => ?_
      change K * bemb (fill (insert w L) S) * bemb (prepBitsG L w) = _
      rw [Matrix.mul_assoc, bemb_mul_bemb]
      congr 2
      funext z v
      simp only [Function.comp_apply, fill, prepBitsG, Finset.mem_insert]
      by_cases hv : v.1 = w
      · simp [hv, hw]
      · simp [hv]

/-! ### The embedding of a circuit on fixed qubits -/

variable {N : ℕ} (a : AdaptiveCircuit N)

/-- The number of work qubits. -/
def workCard : ℕ := Fintype.card (a.A ⊕ a.T)

/-- The numbering of the qubits: the data qubits come first, in order. -/
noncomputable def number :
    ((Fin a.n ⊕ a.A) ⊕ a.T) ≃ Wr (Finset.range (a.n + workCard a)) :=
  (Equiv.sumAssoc _ _ _).trans <|
    (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin (a.A ⊕ a.T))).trans <|
      finSumFinEquiv.trans
        { toFun := fun i => ⟨i, Finset.mem_range.2 i.2⟩
          invFun := fun w => ⟨w.1, Finset.mem_range.1 w.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

lemma number_data (i : Fin a.n) : (number a (.inl (.inl i))).1 = i := rfl

/-- The program that prepares the work qubits, runs the circuit and returns the data qubits. -/
noncomputable def liveProg : DynCircGen24 a.n :=
  prepAll (List.range' a.n (workCard a)) (load (fun i => i.1) (a.circ.map (number a)))

/-- The circuit of the general model with the program `liveProg a`. -/
noncomputable def liveCircuit : PaperCircuitGen24 N where
  n := a.n
  prog := liveProg a
  dim_le := a.dim_le

/-- A work qubit among the discarded qubits. -/
noncomputable def restQubit (t : a.A ⊕ a.T) :
    Wr (restG (Finset.range (a.n + workCard a)) fun i : Fin a.n => i.1) :=
  ⟨(number a (Sum.elim (fun x => .inl (.inr x)) .inr t)).1, Finset.mem_filter.2
    ⟨(number a _).2, fun i h => by
      have h1 : number a (.inl (.inl i)) = number a (Sum.elim (fun x => .inl (.inr x)) .inr t) :=
        Subtype.ext h
      cases t <;> simp at h1⟩⟩

lemma restQubit_bijective : Function.Bijective (restQubit a) := by
  constructor
  · intro s t h
    have h0 : (number a (Sum.elim (fun x => .inl (.inr x)) .inr s)).1 =
        (number a (Sum.elim (fun x => .inl (.inr x)) .inr t)).1 := congrArg (fun r => r.1) h
    have h1 := (number a).injective (Subtype.ext h0)
    revert h1
    cases s <;> cases t <;> simp
  · rintro ⟨w, hw⟩
    obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
    obtain ⟨q, hq⟩ := (number a).surjective ⟨w, hw1⟩
    have hq' : (number a q).1 = w := congrArg Subtype.val hq
    rcases q with (i | x) | t
    · exact absurd hq' (hw2 i)
    · exact ⟨.inl x, Subtype.ext hq'⟩
    · exact ⟨.inr t, Subtype.ext hq'⟩

/-- Reading the output `x` and the value `u` of the discarded qubits means reading one basis state
of all the qubits. -/
lemma outG_eq (u : Bits (Wr (restG (Finset.range (a.n + workCard a)) fun i : Fin a.n => i.1)))
    (x : Bits (Fin a.n)) (z : Bits (Wr (Finset.range (a.n + workCard a)))) :
    outG (Finset.range (a.n + workCard a)) (fun i : Fin a.n => i.1) u x z =
      if z = a.joinBits x (u ∘ restQubit a) ∘ (number a).symm then 1 else 0 := by
  rw [outG, Matrix.of_apply]
  refine if_congr ⟨fun h => ?_, ?_⟩ rfl rfl
  · funext w
    obtain ⟨q, rfl⟩ := (number a).surjective w
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases q with (i | t) | t
    · exact h.1 i (number a (.inl (.inl i))).2
    · exact h.2 (restQubit a (.inl t))
    · exact h.2 (restQubit a (.inr t))
  · rintro rfl
    refine ⟨fun i h => ?_, fun r => ?_⟩
    · have h1 : (⟨i.1, h⟩ : Wr (Finset.range (a.n + workCard a))) = number a (.inl (.inl i)) := rfl
      rw [h1, Function.comp_apply, Equiv.symm_apply_apply]
      rfl
    · obtain ⟨t, rfl⟩ := (restQubit_bijective a).2 r
      rw [Function.comp_apply]
      cases t with
      | inl t => exact congrArg _ ((number a).symm_apply_apply (.inl (.inr t)))
      | inr t => exact congrArg _ ((number a).symm_apply_apply (.inr t))

/-- One Kraus operator of the general circuit is the corresponding branch of the circuit on fixed
qubits. -/
lemma kraus_eq (R : Op ((Fin a.n ⊕ a.A) ⊕ a.T))
    (u : Bits (Wr (restG (Finset.range (a.n + workCard a)) fun i : Fin a.n => i.1))) :
    outG (Finset.range (a.n + workCard a)) (fun i : Fin a.n => i.1) u * liftOp (number a) R *
        bemb (fill (Finset.range a.n) (Finset.range (a.n + workCard a))) *
        bemb (fun (j : Fin N) (w : Wr (Finset.range a.n)) => Nat.testBit j w.1) =
      Matrix.of fun x j => (R * a.inEmb) (a.joinBits x (u ∘ restQubit a)) j := by
  ext x j
  have h1 : AgreeOff (number a) (a.joinBits x (u ∘ restQubit a) ∘ (number a).symm)
      (fill (Finset.range a.n) (Finset.range (a.n + workCard a))
        fun w => Nat.testBit j w.1) := fun k hk => absurd ((number a).surjective k) hk
  have h2 : (fill (Finset.range a.n) (Finset.range (a.n + workCard a))
      (fun w => Nat.testBit j w.1)) ∘ number a =
      Sum.elim (Sum.elim (binEnc a.n j) fun _ => false) fun _ => false := by
    funext q
    rcases q with (i | t) | t
    · exact dif_pos (Finset.mem_range.2 i.2)
    · exact dif_neg fun h => (Finset.mem_filter.1 (restQubit a (.inl t)).2).2
        ⟨_, Finset.mem_range.1 h⟩ rfl
    · exact dif_neg fun h => (Finset.mem_filter.1 (restQubit a (.inr t)).2).2
        ⟨_, Finset.mem_range.1 h⟩ rfl
  rw [Graded.mul_bemb_apply, Graded.mul_bemb_apply, Matrix.mul_apply]
  simp only [outG_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine (liftOp_apply (number a).injective R _ _).trans ((if_pos h1).trans ?_)
  rw [Matrix.of_apply, AdaptiveCircuit.inEmb, cleanEmb, dataEmb, bemb_mul_bemb,
    Graded.mul_bemb_apply]
  refine congrArg₂ R ?_ h2
  funext q
  simp

/-- The circuit is well formed, all its qubits are live after the preparations, and its Kraus
operators are those of the loaded circuit on inputs extended by zeros. -/
lemma liveCircuit_spec :
    (liveCircuit a).WF ∧ (liveCircuit a).peakWidth = a.n + workCard a ∧
    DynCircGen24.kraus (Finset.range a.n) (liveProg a) =
      (DynCircGen24.kraus (Finset.range (a.n + workCard a))
        (load (fun i : Fin a.n => i.1) (a.circ.map (number a)))).map
        (· * bemb (fill (Finset.range a.n) (Finset.range (a.n + workCard a)))) := by
  have hwf := load_wf (S := Finset.range (a.n + workCard a)) (out := fun i : Fin a.n => i.1)
    Fin.val_injective (fun i => Finset.mem_range.2 (i.2.trans_le (Nat.le_add_right _ _)))
    (a.circ.map (number a))
  obtain ⟨h1, h2, h3⟩ := prepAll_spec hwf (List.range' a.n (workCard a)) (Finset.range a.n)
    List.nodup_range' (fun w hw => by
      rw [List.mem_range'_1] at hw
      rw [Finset.mem_range]
      omega) (fun v => by
      rw [List.mem_range'_1, Finset.mem_range, Finset.mem_range]
      omega)
  rw [load_peak] at h2
  exact ⟨h1, (h2 le_rfl).trans (Finset.card_range _), h3⟩

/-- The two circuits have the same Kraus operators. -/
theorem liveCircuit_sum {M : Type*} [AddCommMonoid M]
    (F : Matrix (Bits (Fin a.n)) (Fin N) ℂ → M) :
    ((liveCircuit a).kraus.map F).sum = ∑ i, ∑ v, F (a.branch i v) := by
  let J : Matrix (Bits (Wr (Finset.range a.n))) (Fin N) ℂ :=
    bemb fun (j : Fin N) (w : Wr (Finset.range a.n)) => Nat.testBit j w.1
  let E : Matrix (Bits (Wr (Finset.range (a.n + workCard a)))) (Bits (Wr (Finset.range a.n))) ℂ :=
    bemb (fill (Finset.range a.n) (Finset.range (a.n + workCard a)))
  calc ((liveCircuit a).kraus.map F).sum
      = ((DynCircGen24.kraus (Finset.range (a.n + workCard a))
          (load (fun i : Fin a.n => i.1) (a.circ.map (number a)))).map
            fun K => F (K * E * J)).sum := by
        change (((DynCircGen24.kraus (Finset.range a.n) (liveProg a)).map (· * J)).map F).sum = _
        rw [(liveCircuit_spec a).2.2, List.map_map, List.map_map]
        rfl
    _ = (a.circ.recs.map fun R => ∑ u, F (outG (Finset.range (a.n + workCard a))
          (fun i : Fin a.n => i.1) u * liftOp (number a) R * E * J)).sum := by
        rw [load_sum, Circ.recs_map (number a).injective, List.map_map]
        rfl
    _ = (a.circ.recs.map fun R => ∑ v, F (Matrix.of fun x j =>
          (R * a.inEmb) (a.joinBits x v) j)).sum := by
        refine congrArg List.sum (List.map_congr_left fun R _ => ?_)
        refine Fintype.sum_equiv ((Equiv.ofBijective _ (restQubit_bijective a)).arrowCongr
          (Equiv.refl Bool)).symm _ _ fun u => ?_
        exact congrArg F (kraus_eq a R u)
    _ = ∑ i, ∑ v, F (a.branch i v) := (Fin.sum_univ_fun_getElem _ _).symm

/-- If the circuit on fixed qubits approximates `U` to within `ε`, so does `liveCircuit a`. -/
theorem liveCircuit_approximates {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}
    (h : a.Approximates U ε) : (liveCircuit a).Approximates U ε := by
  intro k X hX
  change TraceNormLE (((liveCircuit a).kraus.map fun K : Matrix (Bits (Fin a.n)) (Fin N) ℂ =>
    conjRef k K X).sum - conjRef k (a.ideal U) X) ε
  rw [liveCircuit_sum a fun K => conjRef k K X]
  exact h k X hX

lemma liveCircuit_gateCount : (liveCircuit a).gateCount = a.gateCount := by
  change (a.n - Nat.clog 2 N) + (liveProg a).opCount = _
  rw [liveProg, prepAll_opCount, load_opCount, Circ.opCount_map, List.length_range', workCard,
    Fintype.card_sum, AdaptiveCircuit.gateCount]
  ring

/-- **A circuit of the upper bounds as a circuit of the general model.** Every circuit on fixed
qubits that approximates `U` to within `ε` gives a circuit with preparations and discards that
approximates `U` to within `ε`, uses the same gates and has the same Toffoli count, `T` count,
gate count and number of qubits. -/
theorem exists_live {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ} (w : GradedWitness N U ε) :
    ∃ p : PaperCircuitGen24 N, p = liveCircuit w.toAdaptive ∧ p.WF ∧ p.Approximates U ε ∧
      (w.circ.Elem → p.Elem) ∧ (w.circ.NoToffoli → p.NoToffoli) ∧
      (w.circ.ElemCT → CliffordT p.prog) ∧
      p.tofCount = w.tofCount ∧ p.tcount = w.tcount ∧
      p.gateCount = w.gateCount ∧ p.peakWidth = w.width := by
  have hs := liveCircuit_spec w.toAdaptive
  refine ⟨liveCircuit w.toAdaptive, rfl, hs.1,
    liveCircuit_approximates _ (toAdaptive_approximates w), fun h => ?_, fun h => ?_, fun h => ?_,
    ?_, ?_, ?_, ?_⟩
  · exact prepAll_elem _ (load_elem _ (Circ.Elem.map h (number w.toAdaptive).injective))
  · exact prepAll_noToffoli _ (load_noToffoli _ (noToffoli_map _ h))
  · exact prepAll_cliffordT _ (load_cliffordT _ _ (number w.toAdaptive).injective h)
  · exact (prepAll_tofCount _ _).trans ((load_tofCount _ _).trans (Circ.tofCount_map _ _))
  · exact (prepAll_tcount _ _).trans ((load_tcount _ _).trans (Circ.tcount_map _ _))
  · exact (liveCircuit_gateCount _).trans (toAdaptive_gateCount w)
  · rw [hs.2.1, workCard, GradedWitness.width]
    simp only [Fintype.card_sum, Fintype.card_fin]
    ring

end Graded.Paper.FixedQubits
