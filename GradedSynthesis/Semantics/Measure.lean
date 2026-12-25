import GradedSynthesis.Semantics.RegGates

/-!
# Measuring and resetting a register

`measRegReset m r k` measures the wires `r 0, r 1, …` in order in the computational basis,
resets each measured wire to `0` (an `X` gate after outcome `1`), and continues with `k o` for
the outcome string `o`. Its records are those of the continuations, composed with the collapse
operator `collapse r o`: project the register onto `o`, then reset it to `0`.
-/

open Matrix

namespace Graded

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- Two monomial matrices agree when their phases agree and their maps agree wherever the
phase is nonzero. -/
lemma mono_congr {α β : Type*} [DecidableEq α] {φ φ' : β → α} {θ θ' : β → ℂ}
    (hθ : ∀ b, θ b = θ' b) (hφ : ∀ b, θ b ≠ 0 → φ b = φ' b) : mono φ θ = mono φ' θ' := by
  ext a b
  simp only [mono_apply]
  by_cases h0 : θ b = 0
  · rw [h0, ← hθ b, h0]; simp
  · rw [hφ b h0, hθ b]

lemma regSet_eq_iff {r : Fin m → ι} (hr : Function.Injective r) (y : Bits (Fin m))
    (z z' : Bits ι) :
    z' = regSet r y z ↔ z' ∘ r = y ∧ ∀ v, (¬∃ i, r i = v) → z' v = z v := by
  unfold regSet
  rw [eq_extend_iff hr]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩

/-- Projection onto the outcome `o` of a register, followed by reset to `0`. -/
noncomputable def collapse (r : Fin m → ι) (o : Bits (Fin m)) : Op ι :=
  mono (regSet r bzero) fun z => if z ∘ r = o then 1 else 0

/-- Outcome strings in decision-tree order. -/
def allBits : (m : ℕ) → List (Bits (Fin m))
  | 0 => [fun i => i.elim0]
  | m + 1 => (allBits m).map (Fin.cons false) ++ (allBits m).map (Fin.cons true)

lemma length_allBits (m : ℕ) : (allBits m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [allBits, ih, pow_succ]; ring

namespace Circ

/-- Measure-and-reset a register, with classical feed-forward of the outcome. -/
def measRegReset : (m : ℕ) → (Fin m → ι) → (Bits (Fin m) → Circ ι) → Circ ι
  | 0, _, k => k fun i => i.elim0
  | m + 1, r, k =>
    Circ.meas (r 0)
      (measRegReset m (fun i => r i.succ) fun o => k (Fin.cons false o))
      (Circ.gate (Gate.x (r 0)) (measRegReset m (fun i => r i.succ) fun o => k (Fin.cons true o)))

lemma tcount_measRegReset (m : ℕ) (r : Fin m → ι) (k : Bits (Fin m) → Circ ι) (B : ℕ)
    (hk : ∀ o, (k o).tcount ≤ B) : (measRegReset m r k).tcount ≤ B := by
  induction m generalizing B with
  | zero => exact hk _
  | succ m ih =>
    simp only [measRegReset, tcount, Gate.cost, zero_add]
    exact max_le (ih _ _ B fun o => hk _) (ih _ _ B fun o => hk _)

end Circ

lemma collapse_zero_dim (r : Fin 0 → ι) (o : Bits (Fin 0)) : collapse r o = 1 := by
  have hreg : ∀ z : Bits ι, regSet r bzero z = z := by
    intro z; funext v
    exact regSet_apply_of_not_mem _ _ _ (by rintro ⟨i, _⟩; exact i.elim0)
  have hcond : ∀ z : Bits ι, z ∘ r = o := fun z => funext fun i => i.elim0
  unfold collapse
  rw [← mono_id_one]
  apply mono_congr
  · intro z; simp [hcond z]
  · intro z _; exact hreg z

lemma collapse_cons_false {r : Fin (m + 1) → ι} (hr : Function.Injective r)
    (o : Bits (Fin m)) :
    collapse (fun i => r i.succ) o * Circ.proj (r 0) false = collapse r (Fin.cons false o) := by
  unfold collapse Circ.proj
  rw [mono_mul_mono]
  apply mono_congr
  · intro z
    simp only [id]
    by_cases h0 : z (r 0) = false
    · rw [if_pos h0, mul_one]
      congr 1
      apply propext
      constructor
      · intro h; funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using h0
        · simpa using congrFun h j
      · intro h; funext j; simpa using congrFun h j.succ
    · rw [if_neg h0, mul_zero, if_neg]
      intro h; apply h0; simpa using congrFun h 0
  · intro z hz
    have h0 : z (r 0) = false := by
      by_contra h; simp [h] at hz
    simp only [Function.comp_apply, id]
    funext v
    by_cases hv : ∃ i, r i = v
    · obtain ⟨i, rfl⟩ := hv
      rw [regSet_apply_image hr]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [regSet_apply_of_not_mem]
        · exact h0
        · rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j (hr hj)
      · exact regSet_apply_image (hr.comp (Fin.succ_injective _)) bzero z j
    · rw [regSet_apply_of_not_mem _ _ _ hv, regSet_apply_of_not_mem]
      rintro ⟨j, hj⟩; exact hv ⟨j.succ, hj⟩

lemma collapse_cons_true {r : Fin (m + 1) → ι} (hr : Function.Injective r)
    (o : Bits (Fin m)) :
    collapse (fun i => r i.succ) o * (Gate.x (r 0)).op * Circ.proj (r 0) true =
      collapse r (Fin.cons true o) := by
  rw [Gate.op_eq_mono _ rfl]
  unfold collapse Circ.proj
  rw [mono_mul_mono, mono_mul_mono]
  have hne : ∀ j : Fin m, r j.succ ≠ r 0 := fun j h => Fin.succ_ne_zero j (hr h)
  apply mono_congr
  · intro z
    simp only [id, Function.comp_apply, Gate.fn, Gate.ph, mul_one]
    by_cases h0 : z (r 0) = true
    · rw [if_pos h0, mul_one]
      congr 1
      apply propext
      constructor
      · intro h; funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using h0
        · have := congrFun h j
          simp only [Function.comp_apply, xFun, Function.update_of_ne (hne j)] at this
          simpa using this
      · intro h; funext j
        simp only [Function.comp_apply, xFun, Function.update_of_ne (hne j)]
        simpa using congrFun h j.succ
    · rw [if_neg h0, mul_zero, if_neg]
      intro h; apply h0; simpa using congrFun h 0
  · intro z hz
    have h0 : z (r 0) = true := by
      by_contra h; simp [h] at hz
    simp only [Function.comp_apply, id, Gate.fn]
    funext v
    by_cases hv : ∃ i, r i = v
    · obtain ⟨i, rfl⟩ := hv
      rw [regSet_apply_image hr]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [regSet_apply_of_not_mem]
        · simp [xFun, h0, bzero]
        · rintro ⟨j, hj⟩; exact hne j hj
      · exact regSet_apply_image (hr.comp (Fin.succ_injective _)) bzero _ j
    · rw [regSet_apply_of_not_mem _ _ _ hv, regSet_apply_of_not_mem]
      · simp only [xFun]
        rw [Function.update_of_ne]
        rintro rfl; exact hv ⟨0, rfl⟩
      · rintro ⟨j, hj⟩; exact hv ⟨j.succ, hj⟩

variable {K K' : Type*} [Fintype K']

/-- Records of a measure-and-reset step: the continuation for outcome `o` acts on
`collapse r o * E`. -/
lemma RecordsAre.measRegReset {r : Fin m → ι} (hr : Function.Injective r)
    {k : Bits (Fin m) → Circ ι} {E : Matrix (Bits ι) K ℂ} {E' : Matrix (Bits ι) K' ℂ}
    {V : Matrix K' K ℂ} {γ : Bits (Fin m) → List ℝ}
    (h : ∀ o, RecordsAre (k o) (collapse r o * E) E' V (γ o)) :
    RecordsAre (Circ.measRegReset m r k) E E' V ((allBits m).flatMap γ) := by
  induction m generalizing E with
  | zero =>
    simp only [Circ.measRegReset, allBits, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have := h (fun i => i.elim0)
    rwa [collapse_zero_dim, Matrix.one_mul] at this
  | succ m ih =>
    simp only [Circ.measRegReset, allBits, List.flatMap_append, List.flatMap_map]
    have hr' : Function.Injective (fun i : Fin m => r i.succ) :=
      hr.comp (Fin.succ_injective _)
    apply RecordsAre.meas
    · apply ih hr'
      intro o
      have := h (Fin.cons false o)
      rwa [← collapse_cons_false hr o, Matrix.mul_assoc] at this
    · rw [RecordsAre.gate_iff]
      apply ih hr'
      intro o
      have := h (Fin.cons true o)
      rwa [← collapse_cons_true hr o, Matrix.mul_assoc, Matrix.mul_assoc] at this

end Graded
