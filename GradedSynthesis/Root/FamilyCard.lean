import GradedSynthesis.Count.Final

/-!
# Proposition 7.6 for every finite number of labels

Proposition 7.6 is stated for every finite `m ≥ 1`. The interface field
`FixedAccuracyCompiler.family` and `Root.sampFamily_of_counts` index the family by a label of `L`
bits, so `m = 2^L`. Here the family of `m` targets is padded to `2^L` labels with
`L = ⌈log₂ m⌉` (`padWidth m`, so `2^L ≤ 2m`; the proof of Proposition 7.6 in Section 7.5 pads to
`L_ext^2 < 4m` labels, `L_ext` a power of two with `√m ≤ L_ext < 2√m`): the label of index `i`
is its binary value (`padLabel`, injective), and every unused label carries the program of
index `0` (`padIdx`), one given program repeated at unused labels as in that proof. The cost
`C₀ d √(2^L)` is then at most `2 C₀ d √m`.

* `FixedAccuracyCompiler.family_card`: for any interface `F` and data register `D` with
  `F.q₀ ≤ |D|` (dimension `d = 2^|D| ≥ 2^F.q₀`, the range of the field `family`), forward and
  actual-adjoint selection of the programs of any `m ≥ 1` contraction targets, cost `2 C₀ d √m`.
* `Root.sampFamily_card`: from `TowerCounts`, for some `q₀` and `C₀` and every `D` with
  `q₀ ≤ |D|` and the schedule properties `(Sq |D|).OK`, the same for the programs of arbitrary
  samples with admissible words, for every choice `τ` of the clip thresholds (from
  `Root.sampFamily_of_counts`), cost `C₀ d √m`, and `Count.sampFamily_card` with the tower counts.

The proof of `Count.graded_uniform` does not depend on this file.

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded

namespace Root

/-- The label width for `m` labels, `⌈log₂ m⌉`. -/
def padWidth (m : ℕ) : ℕ := Nat.clog 2 m

lemma le_two_pow_padWidth (m : ℕ) : m ≤ 2 ^ padWidth m := Nat.le_pow_clog one_lt_two m

/-- For `1 ≤ m`, the padded label count is at most `2m`. -/
lemma two_pow_padWidth_le {m : ℕ} (hm : 1 ≤ m) : 2 ^ padWidth m ≤ 2 * m := by
  unfold padWidth
  rcases hm.eq_or_lt with rfl | h1
  · simp
  · have h := Nat.pow_pred_clog_lt_self one_lt_two h1
    have hp := Nat.clog_pos one_lt_two h1
    obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 m = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hp).symm⟩
    rw [hk] at h ⊢
    simp only [Nat.pred_succ] at h
    rw [pow_succ]
    omega

/-- The label of index `i`: its binary value on `⌈log₂ m⌉` bits. -/
def padLabel (m : ℕ) (i : Fin m) : Bits (Fin (padWidth m)) :=
  (Prog.addrEqv (padWidth m)).symm ⟨i, lt_of_lt_of_le i.isLt (le_two_pow_padWidth m)⟩

lemma padLabel_injective (m : ℕ) : Function.Injective (padLabel m) := by
  intro i j h
  have := congrArg (fun x => ((Prog.addrEqv (padWidth m) x : Fin _) : ℕ)) h
  simp only [padLabel, Equiv.apply_symm_apply] at this
  exact Fin.ext this

/-- The index selected at a padded label: the label's value if it is below `m`, else `0`. -/
def padIdx {m : ℕ} (hm : 1 ≤ m) (x : Bits (Fin (padWidth m))) : Fin m :=
  if h : ((Prog.addrEqv (padWidth m) x : Fin (2 ^ padWidth m)) : ℕ) < m then
    ⟨_, h⟩ else ⟨0, hm⟩

/-- The selector is preserved: the label of index `i` selects index `i`. -/
@[simp] lemma padIdx_padLabel {m : ℕ} (hm : 1 ≤ m) (i : Fin m) : padIdx hm (padLabel m i) = i := by
  simp [padIdx, padLabel]

lemma sqrt_two_pow_padWidth_le {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt (2 ^ padWidth m) ≤ 2 * Real.sqrt m := by
  have h1 : ((2 ^ padWidth m : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast two_pow_padWidth_le hm
  push_cast at h1
  calc Real.sqrt (2 ^ padWidth m) ≤ Real.sqrt (2 * m) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt 2 * Real.sqrt m := Real.sqrt_mul (by norm_num) _
    _ ≤ 2 * Real.sqrt m := by
        gcongr
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num

end Root

open Root in
/-- **Proposition 7.6 for every finite `m ≥ 1`**, forward and actual-adjoint modes, for
any interface `F` and data register `D` with `F.q₀ ≤ Fintype.card D` (`hq`; dimension
`d = 2^|D| ≥ 2^F.q₀`): the programs of any `m` contraction targets, padded to `2^⌈log₂ m⌉` labels (the
label `padLabel m i` selects target `i`, `padIdx_padLabel`; every other label selects one of the
given targets), are selected coherently with worst-record non-Clifford count and total width at
most `2 C₀ d √m`. -/
theorem FixedAccuracyCompiler.family_card (F : FixedAccuracyCompiler) (D : Type) [Fintype D]
    [DecidableEq D] (hq : F.q₀ ≤ Fintype.card D) (m : ℕ) (hm : 1 ≤ m)
    (tgt : Fin m → Matrix (Bits D) (Bits D) ℂ) (htgt : ∀ i, ‖tgt i‖ ≤ 1) :
    ∃ (t : ℕ) (cf ca : Circ ((Fin (padWidth m) ⊕ (D ⊕ Fin (F.work (Fintype.card D)))) ⊕ Fin t)),
      Implements cf (cleanEmb (Fin (padWidth m) ⊕ (D ⊕ Fin (F.work (Fintype.card D)))) (Fin t))
        (selectOp fun x => F.prog D (tgt (padIdx hm x))) ∧
      Implements ca (cleanEmb (Fin (padWidth m) ⊕ (D ⊕ Fin (F.work (Fintype.card D)))) (Fin t))
        (selectOp fun x => F.prog D (tgt (padIdx hm x)))ᴴ ∧
      (cf.tcount : ℝ) ≤ 2 * F.C₀ * (2 ^ Fintype.card D * Real.sqrt m) ∧
      (ca.tcount : ℝ) ≤ 2 * F.C₀ * (2 ^ Fintype.card D * Real.sqrt m) ∧
      (Fintype.card ((Fin (padWidth m) ⊕ (D ⊕ Fin (F.work (Fintype.card D)))) ⊕ Fin t) : ℝ) ≤
        2 * F.C₀ * (2 ^ Fintype.card D * Real.sqrt m) := by
  have hC0 : 0 ≤ F.C₀ := by
    have h := F.work_le 0
    have h0 : (0 : ℝ) ≤ F.work 0 := Nat.cast_nonneg _
    rw [pow_zero, mul_one] at h
    exact h0.trans h
  obtain ⟨t, cf, ca, h1, h2, h3, h4, h5⟩ :=
    F.family D hq (padWidth m) (fun x => tgt (padIdx hm x)) (fun x => htgt _)
  have hb : F.C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ padWidth m)) ≤
      2 * F.C₀ * (2 ^ Fintype.card D * Real.sqrt m) := by
    have hs := sqrt_two_pow_padWidth_le hm
    calc F.C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ padWidth m))
        ≤ F.C₀ * (2 ^ Fintype.card D * (2 * Real.sqrt m)) := by gcongr
      _ = 2 * F.C₀ * (2 ^ Fintype.card D * Real.sqrt m) := by ring
  exact ⟨t, cf, ca, h1, h2, h3.trans hb, h4.trans hb, h5.trans hb⟩

namespace Root

open Prog Sec4 Sec4.Sched

/-- **Proposition 7.6 for every finite `m ≥ 1`, for arbitrary samples, from the tower bounds.**
For some `q₀` and `C₀`, every data register `D` with `q₀ ≤ Fintype.card D` (dimension
`d = 2^|D| ≥ 2^q₀`) and the schedule properties `hS : (Sq (Fintype.card D)).OK`, every choice `τ`
of the clip thresholds and any `m ≥ 1` contraction targets, admissible word choices and samples, the selected program unitaries of
the padded family (label `padLabel m i` selects index `i`) are implemented, forward and actual
adjoint, with worst-record non-Clifford count and total width `O(d √m)`. -/
theorem sampFamily_card (hC : TowerCounts) :
    ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
      ∀ (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m)
        (tgt : Fin m → Matrix (Bits D) (Bits D) ℂ), (∀ i, ‖tgt i‖ ≤ 1) →
      ∀ θ : Fin m → (Sq (Fintype.card D)).WC,
        (∀ i, (Sq (Fintype.card D)).WordsOK (σC hS τ) (θ i) cC) →
      ∀ ω : Fin m → Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L,
      ∃ (t : ℕ) (cf ca : Circ ((Fin (padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕
          Fin t)),
        Implements cf (cleanEmb (Fin (padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun x => sampProg D hS τ (θ (padIdx hm x)) (tgt (padIdx hm x))
            (ω (padIdx hm x))) ∧
        Implements ca (cleanEmb (Fin (padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun x => sampProg D hS τ (θ (padIdx hm x)) (tgt (padIdx hm x))
            (ω (padIdx hm x)))ᴴ ∧
        (cf.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) ∧
        (ca.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) ∧
        (Fintype.card ((Fin (padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t) : ℝ) ≤
          C₀ * (2 ^ Fintype.card D * Real.sqrt m) := by
  -- the statement of `sampFamily_of_counts` also has a description-size constant `C₁` and two
  -- description clauses; they are not used here
  obtain ⟨q₀, C₀, _C₁, h⟩ := sampFamily_of_counts hC
  refine ⟨q₀, 2 * max C₀ 0, fun D _ _ hq hS τ m hm tgt htgt θ hθ ω => ?_⟩
  obtain ⟨t, cf, ca, h1, h2, h3, h4, h5, -, -⟩ :=
    h D hq hS τ (padWidth m) (fun x => tgt (padIdx hm x)) (fun x => htgt _)
      (fun x => θ (padIdx hm x)) (fun x => hθ _) (fun x => ω (padIdx hm x))
  have hb : C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ padWidth m)) ≤
      2 * max C₀ 0 * (2 ^ Fintype.card D * Real.sqrt m) := by
    have hs := sqrt_two_pow_padWidth_le hm
    have hd : (0 : ℝ) ≤ 2 ^ Fintype.card D * Real.sqrt (2 ^ padWidth m) := by positivity
    have hM : (0 : ℝ) ≤ max C₀ 0 := le_max_right _ _
    calc C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ padWidth m))
        ≤ max C₀ 0 * (2 ^ Fintype.card D * Real.sqrt (2 ^ padWidth m)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hd
      _ ≤ max C₀ 0 * (2 ^ Fintype.card D * (2 * Real.sqrt m)) := by gcongr
      _ = 2 * max C₀ 0 * (2 ^ Fintype.card D * Real.sqrt m) := by ring
  exact ⟨t, cf, ca, h1, h2, h3.trans hb, h4.trans hb, h5.trans hb⟩

end Root

namespace Count

open Prog Sec4 Sec4.Sched

/-- `Root.sampFamily_card` with the tower counts (`towerCounts`): Proposition 7.6 for every finite
`m ≥ 1`, forward and actual adjoint, for the programs of arbitrary samples with admissible
words. -/
theorem sampFamily_card :
    ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
      ∀ (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m)
        (tgt : Fin m → Matrix (Bits D) (Bits D) ℂ), (∀ i, ‖tgt i‖ ≤ 1) →
      ∀ θ : Fin m → (Sq (Fintype.card D)).WC,
        (∀ i, (Sq (Fintype.card D)).WordsOK (σC hS τ) (θ i) cC) →
      ∀ ω : Fin m → Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L,
      ∃ (t : ℕ) (cf ca : Circ ((Fin (Root.padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕
          Fin t)),
        Implements cf
          (cleanEmb (Fin (Root.padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun x => sampProg D hS τ (θ (Root.padIdx hm x))
            (tgt (Root.padIdx hm x)) (ω (Root.padIdx hm x))) ∧
        Implements ca
          (cleanEmb (Fin (Root.padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun x => sampProg D hS τ (θ (Root.padIdx hm x))
            (tgt (Root.padIdx hm x)) (ω (Root.padIdx hm x)))ᴴ ∧
        (cf.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) ∧
        (ca.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) ∧
        (Fintype.card ((Fin (Root.padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕
          Fin t) : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) :=
  Root.sampFamily_card towerCounts

end Count

end Graded
