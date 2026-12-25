import GradedSynthesis.Semantics.Measure

/-!
# Bell measurement and teleportation

* `Circ.bellMeasure a b k`: CNOTs `a → b`, Hadamards on `a`, measure-and-reset `a` (outcome `v`)
  and `b` (outcome `u`), then `k u v`. Its record operator for `(u, v)` is `bellOp a b u v`:
  `|z⟩ ↦ [z_b ⊕ z_a = u] 2^{-m/2} (-1)^{v·z_a} |z with a, b reset⟩`.
* `bellOp_prep`: after Bell pairs are prepared on `(r, o)` (Hadamards on `r`, CNOTs `r → o`), the
  Bell measurement of `(a, r)` moves the register `a` onto `o` with the byproduct `X^u Z^v`, and
  amplitude `2^{-m}`.
-/

open Matrix

namespace Graded

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

namespace Circ

/-- Bell measurement of the registers `a, b` with reset and feed-forward. The continuation
receives `u` (the outcome on `b`) and `v` (the outcome on `a`). -/
def bellMeasure (a b : Fin m → ι) (k : Bits (Fin m) → Bits (Fin m) → Circ ι) : Circ ι :=
  (ofList (cxReg a b ++ hReg a)).seq (measRegReset m a fun v => measRegReset m b fun u => k u v)

end Circ

/-- The record operator of a Bell measurement. -/
noncomputable def bellOp (a b : Fin m → ι) (u v : Bits (Fin m)) : Op ι :=
  mono (fun z => regSet b bzero (regSet a bzero z)) fun z =>
    if bxor (z ∘ b) (z ∘ a) = u then invSqrt2 ^ m * sgn (zdot v (z ∘ a)) else 0

/-- The projector onto `r = o = 0`. -/
noncomputable def zeroProj (r o : Fin m → ι) : Op ι :=
  mono id fun z => if z ∘ r = bzero ∧ z ∘ o = bzero then 1 else 0

/-- Move register `a` onto the (zero) register `o`, with byproduct `X^u Z^v`. -/
noncomputable def moveXZ (a o : Fin m → ι) (u v : Bits (Fin m)) : Op ι :=
  mono (fun z => regSet o (bxor (z ∘ a) u) (regSet a bzero z)) fun z => sgn (zdot v (z ∘ a))

section

variable {a b : Fin m → ι} (ha : Function.Injective a) (hb : Function.Injective b)
  (hab : ∀ i j, a i ≠ b j)
include ha hb hab

lemma collapse_mul_collapse (u v : Bits (Fin m)) :
    collapse b u * collapse a v =
      mono (fun z => regSet b bzero (regSet a bzero z))
        fun z => if z ∘ a = v ∧ z ∘ b = u then 1 else 0 := by
  unfold collapse
  rw [mono_mul_mono]
  apply mono_congr
  · intro z
    rw [regSet_comp_of_disjoint (fun i j => hab i j)]
    by_cases h1 : z ∘ a = v <;> by_cases h2 : z ∘ b = u <;> simp [h1, h2]
  · intro _ _; rfl

/-- The record operator of a Bell measurement. -/
lemma bell_record (u v : Bits (Fin m)) :
    collapse b u * collapse a v * Circ.listOp (Circ.cxReg a b ++ Circ.hReg a) =
      bellOp a b u v := by
  rw [collapse_mul_collapse ha hb hab, Circ.listOp_append, Circ.listOp_cxReg hb hab]
  ext z' z
  rw [mono_mul_apply]
  simp_rw [mul_mono_apply, mul_one]
  set w := regSet b (bxor (z ∘ b) (z ∘ a)) z with hw
  have hwa : w ∘ a = z ∘ a := regSet_comp_of_disjoint (fun i j => (hab j i).symm) _ _
  have hwb : w ∘ b = bxor (z ∘ b) (z ∘ a) := regSet_comp hb _ _
  set y₀ := regSet a v w with hy₀
  rw [Finset.sum_eq_single y₀]
  · simp only [bellOp, mono_apply]
    have hy₀a : y₀ ∘ a = v := regSet_comp ha _ _
    have hy₀b : y₀ ∘ b = w ∘ b := regSet_comp_of_disjoint hab _ _
    rw [Circ.listOp_hReg ha, if_pos (fun v' hv' => regSet_apply_of_not_mem _ _ _ hv'), hy₀a,
      hwa]
    have hφ : regSet b bzero (regSet a bzero y₀) = regSet b bzero (regSet a bzero z) := by
      rw [hy₀, regSet_regSet, hw, regSet_comm ha hb hab, regSet_regSet]
    rw [hφ, hy₀b, hwb]
    by_cases h1 : z' = regSet b bzero (regSet a bzero z)
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : bxor (z ∘ b) (z ∘ a) = u
      · rw [if_pos ⟨rfl, h2⟩, if_pos h2, one_mul]
      · rw [if_neg (fun h => h2 h.2), if_neg h2, zero_mul]
    · rw [if_neg h1, if_neg h1]
  · intro y _ hy
    by_cases hy2 : y ∘ a = v
    · have hy1 : ¬ ∀ v', (¬∃ i, a i = v') → y v' = w v' := fun hy1 =>
        hy (by rw [hy₀, regSet_eq_iff ha]; exact ⟨hy2, hy1⟩)
      rw [Circ.listOp_hReg ha, if_neg hy1]; simp
    · have : ¬ (y ∘ a = v ∧ y ∘ b = u) := fun h => hy2 h.1
      simp [this]
  · simp

end

/-- Bell-pair preparation followed by the Bell measurement moves the register `a` onto `o`. -/
lemma bellOp_prep {a r o : Fin m → ι} (ha : Function.Injective a) (hr : Function.Injective r)
    (ho : Function.Injective o) (har : ∀ i j, a i ≠ r j) (hao : ∀ i j, a i ≠ o j)
    (hro : ∀ i j, r i ≠ o j) (u v : Bits (Fin m)) :
    bellOp a r u v * Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) * zeroProj r o =
      ((invSqrt2 ^ m) ^ 2) • (moveXZ a o u v * zeroProj r o) := by
  rw [Circ.listOp_append, Circ.listOp_cxReg ho hro]
  ext z' z
  simp only [zeroProj, mul_mono_apply, Matrix.smul_apply, smul_eq_mul, id]
  by_cases hz : z ∘ r = bzero ∧ z ∘ o = bzero
  · rw [if_pos hz, mul_one, mul_one, ← Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [mul_mono_apply, mul_one]
    set t := bxor (z ∘ a) u with ht
    set y₀ := regSet r t z with hy₀
    have hy₀r : y₀ ∘ r = t := regSet_comp hr _ _
    have hy₀o : y₀ ∘ o = bzero := by
      rw [hy₀, regSet_comp_of_disjoint hro]; exact hz.2
    have hy₀a : y₀ ∘ a = z ∘ a := regSet_comp_of_disjoint (fun i j => (har j i).symm) _ _
    rw [Finset.sum_eq_single y₀]
    · set w₀ := regSet o (bxor (y₀ ∘ o) (y₀ ∘ r)) y₀ with hw₀
      have hw₀r : w₀ ∘ r = t := by
        rw [hw₀, regSet_comp_of_disjoint (fun i j => (hro j i).symm), hy₀r]
      have hw₀a : w₀ ∘ a = z ∘ a := by
        rw [hw₀, regSet_comp_of_disjoint (fun i j => (hao j i).symm), hy₀a]
      have hcond : bxor (w₀ ∘ r) (w₀ ∘ a) = u := by
        rw [hw₀r, hw₀a, ht, bxor_comm (z ∘ a) u, bxor_assoc, bxor_self, bxor_zero_right]
      have hφ : regSet r bzero (regSet a bzero w₀) = regSet o t (regSet a bzero z) := by
        have hz0 : regSet r bzero z = z := by
          rw [← hz.1]; exact regSet_self hr z
        rw [hw₀, hy₀o, hy₀r, bxor_zero_left, hy₀,
          regSet_comm ha ho hao, regSet_comm hr ho hro, regSet_comm ha hr har, regSet_regSet,
          regSet_comm hr ha (fun i j => (har j i).symm), hz0]
      simp only [bellOp, moveXZ, mono_apply]
      rw [hφ, if_pos hcond, hw₀a, Circ.listOp_hReg hr,
        if_pos (fun v' hv' => regSet_apply_of_not_mem _ _ _ hv'), hz.1, zdot_zero_right, sgn_zero]
      by_cases h1 : z' = regSet o t (regSet a bzero z)
      · rw [if_pos h1, if_pos h1]; ring
      · rw [if_neg h1, if_neg h1]; ring
    · intro y _ hy
      rw [Circ.listOp_hReg hr]
      by_cases hy1 : ∀ v', (¬∃ i, r i = v') → y v' = z v'
      · rw [if_pos hy1]
        have hyr : y ∘ r ≠ t := fun h => hy (by rw [hy₀, regSet_eq_iff hr]; exact ⟨h, hy1⟩)
        set w := regSet o (bxor (y ∘ o) (y ∘ r)) y with hw
        have hwr : w ∘ r = y ∘ r := by
          rw [hw, regSet_comp_of_disjoint (fun i j => (hro j i).symm)]
        have hwa : w ∘ a = z ∘ a := by
          rw [hw, regSet_comp_of_disjoint (fun i j => (hao j i).symm)]
          funext i
          exact hy1 (a i) (by rintro ⟨j, hj⟩; exact har i j hj.symm)
        have hcond : ¬ bxor (w ∘ r) (w ∘ a) = u := by
          intro h
          apply hyr
          rw [hwr, hwa] at h
          rw [ht, ← h, bxor_comm (y ∘ r) (z ∘ a), bxor_cancel_left]
        simp only [bellOp, mono_apply]
        rw [if_neg hcond]
        simp
      · rw [if_neg hy1]; simp
    · simp
  · rw [if_neg hz]; simp

/-! ### Teleportation through a Choi resource -/

/-- A monomial operator that does not touch the register `o` commutes with operators on `o`. -/
lemma mono_comm_liftOp {o : Fin m → ι} (ho : Function.Injective o) (φ : Bits ι → Bits ι)
    (θ : Bits ι → ℂ) (hφo : ∀ y, φ y ∘ o = y ∘ o)
    (hφ : ∀ y t, φ (regSet o t y) = regSet o t (φ y)) (hθ : ∀ y t, θ (regSet o t y) = θ y)
    (U : Op (Fin m)) :
    mono φ θ * liftOp o U = liftOp o U * mono φ θ := by
  ext z' z
  rw [mul_mono_apply, mono_mul_apply]
  -- the left sum runs over `y = z` off `o`
  simp only [liftOp_apply ho]
  rw [Finset.sum_eq_single (regSet o (z' ∘ o) z)]
  · have hy := hφ z (z' ∘ o)
    have hAg : AgreeOff o (regSet o (z' ∘ o) z) z :=
      fun k hk => regSet_apply_of_not_mem _ _ _ hk
    rw [if_pos hAg, hθ, regSet_comp ho]
    by_cases h1 : z' = φ (regSet o (z' ∘ o) z)
    · rw [if_pos h1]
      have h2 : AgreeOff o z' (φ z) := by
        intro k hk
        rw [h1, hy, regSet_apply_of_not_mem _ _ _ hk]
      rw [if_pos h2, hφo]
      ring
    · rw [if_neg h1]
      have h2 : ¬ AgreeOff o z' (φ z) := by
        intro hA
        apply h1
        rw [hy, regSet_eq_iff ho]
        exact ⟨rfl, hA⟩
      rw [if_neg h2]; ring
  · intro y _ hy
    by_cases hA : AgreeOff o y z
    · have hy' : y = regSet o (y ∘ o) z := (regSet_eq_iff ho _ _ _).2 ⟨rfl, hA⟩
      rw [if_pos hA]
      have : ¬ z' = φ y := by
        intro h
        apply hy
        rw [hy', h, hφo]
      rw [if_neg this]
    · rw [if_neg hA, mul_zero]; split_ifs <;> simp
  · simp

/-- Move the register `o` onto the zero register `a`: CNOTs `o → a`, then `a → o`. -/
def Circ.moveReg (o a : Fin m → ι) : List (Gate ι) := Circ.cxReg o a ++ Circ.cxReg a o

/-- Teleportation of register `a` through a resource on `(r, o)`, with correction `corr u v`
(classical feed-forward) and a final move of the output back onto `a`. -/
def Circ.teleport (a r o : Fin m → ι) (corr : Bits (Fin m) → Bits (Fin m) → List (Gate ι)) :
    Circ ι :=
  Circ.bellMeasure a r fun u v => Circ.ofList (corr u v ++ Circ.moveReg o a)

/-- The weights of a teleportation: `2^{2m}` records, each with amplitude `2^{-m}`. -/
noncomputable def teleWeights (m : ℕ) : List ℝ :=
  (allBits m).flatMap fun _ => (allBits m).flatMap fun _ => [(1 / 2 : ℝ) ^ m]

lemma teleWeights_weights (m : ℕ) : Weights (teleWeights m) 1 := by
  have h1 : ∀ (l : List (Bits (Fin m))) (f : Bits (Fin m) → List ℝ) (w : ℝ),
      (∀ x, Weights (f x) w) → Weights (l.flatMap f) (l.length * w) := by
    intro l f w hf
    induction l with
    | nil => exact ⟨by simp, by simp⟩
    | cons x l ih =>
      rw [List.flatMap_cons, List.length_cons]
      have := (hf x).append ih
      rw [show ((l.length + 1 : ℕ) : ℝ) * w = w + l.length * w by push_cast; ring]
      exact this
  have hin : ∀ _x : Bits (Fin m), Weights ((allBits m).flatMap fun _ => [(1 / 2 : ℝ) ^ m])
      ((2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m) ^ 2) := by
    intro _
    have := h1 (allBits m) (fun _ => [(1 / 2 : ℝ) ^ m]) (((1 / 2 : ℝ) ^ m) ^ 2)
      (fun _ => Weights.single (by positivity))
    rwa [length_allBits, Nat.cast_pow, Nat.cast_ofNat] at this
  have := h1 (allBits m) _ _ hin
  rw [length_allBits, Nat.cast_pow, Nat.cast_ofNat] at this
  unfold teleWeights
  convert this using 1
  rw [← mul_assoc, ← mul_pow, ← pow_mul, show m * 2 = 2 * m by ring, pow_mul, ← mul_pow]
  norm_num

lemma invSqrt2_pow_sq (m : ℕ) : (invSqrt2 ^ m) ^ 2 = (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) := by
  rw [← pow_mul, mul_comm, pow_mul, sq, invSqrt2_mul_self]; push_cast; ring

/-- **Teleportation.** Let `E` have `r = o = 0`, let the resource on `(r, o)` be prepared by Bell
pairs followed by `U` on `o`, and let the correction for outcome `(u, v)` undo the byproduct
on the state reached after the measurement. Then every record maps the input to
`2^{-m}` times the same output `M_back * U_o * M * E`. -/
theorem RecordsAre.teleport {a r o : Fin m → ι} (ha : Function.Injective a)
    (hr : Function.Injective r) (ho : Function.Injective o) (har : ∀ i j, a i ≠ r j)
    (hao : ∀ i j, a i ≠ o j) (hro : ∀ i j, r i ≠ o j)
    {corr : Bits (Fin m) → Bits (Fin m) → List (Gate ι)} {K : Type*} [Fintype K]
    [DecidableEq K] {E : Matrix (Bits ι) K ℂ} (U : Op (Fin m)) (hE : zeroProj r o * E = E)
    (hcorr : ∀ u v, Circ.listOp (corr u v) * liftOp o U * moveXZ a o u v * E =
      liftOp o U * moveXZ a o bzero bzero * E) :
    RecordsAre (Circ.teleport a r o corr)
      (liftOp o U * Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) * E)
      (Circ.listOp (Circ.moveReg o a) * liftOp o U * moveXZ a o bzero bzero * E) 1
      (teleWeights m) := by
  unfold Circ.teleport Circ.bellMeasure teleWeights
  apply RecordsAre.ofList_seq
  apply RecordsAre.measRegReset ha
  intro v
  apply RecordsAre.measRegReset hr
  intro u
  rw [RecordsAre.ofList_iff]
  have hcomm : bellOp a r u v * liftOp o U = liftOp o U * bellOp a r u v := by
    apply mono_comm_liftOp ho
    · intro y
      rw [regSet_comp_of_disjoint (fun i j => hro i j), regSet_comp_of_disjoint hao]
    · intro y t
      rw [regSet_comm ha ho hao, regSet_comm hr ho hro]
    · intro y t
      rw [regSet_comp_of_disjoint (fun i j => (hro j i).symm),
        regSet_comp_of_disjoint (fun i j => (hao j i).symm)]
  have hbell : ∀ X : Matrix (Bits ι) K ℂ, collapse r u * (collapse a v *
      (Circ.listOp (Circ.cxReg a r ++ Circ.hReg a) * X)) = bellOp a r u v * X := by
    intro X
    rw [← bell_record ha hr har u v]; simp only [Matrix.mul_assoc]
  have hcomm' : ∀ X : Matrix (Bits ι) K ℂ,
      bellOp a r u v * (liftOp o U * X) = liftOp o U * (bellOp a r u v * X) := by
    intro X; rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  have hprep : bellOp a r u v * (Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) * E) =
      (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) • (moveXZ a o u v * E) := by
    have h := congrArg (· * E) (bellOp_prep ha hr ho har hao hro u v)
    simp only [Matrix.mul_assoc, Matrix.smul_mul, hE] at h
    rw [h, invSqrt2_pow_sq]
  have hcorr' : Circ.listOp (corr u v) * (liftOp o U * (moveXZ a o u v * E)) =
      liftOp o U * (moveXZ a o bzero bzero * E) := by
    have h := hcorr u v
    simp only [Matrix.mul_assoc] at h
    exact h
  rw [Circ.listOp_append, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [hbell, hcomm', hprep, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, hcorr']

end Graded
