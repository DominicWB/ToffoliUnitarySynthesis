import GradedSynthesis.Closures.InputPrecision.RecordedArithmetic
import GradedSynthesis.Sec2.Node

/-!
# The recorded calculation of the four-scale map

For the clean block at a subdivision (Section 8, Eq. (241)) we evaluate the four-scale
map `𝒢` of Eq. (69) from the numerators of its argument over a common denominator `2^e`:

* `cubicC`: the cubic polynomial `P(Y) = (I + iY)(I - Y²/2)` of Eq. (59) (denominator
  `2^{3e+1}`);
* `prodC`: the ordered product over the colours, one factor at a time (denominator
  `2^{t(3e+1)}` after `t` colours); every partial product is a contraction;
* `gradedC`: `-i` times the `01` block of the product, Eq. (61);
* `fourScaleC`: the linear combination of the four scales (four more fractional bits).

`fourScaleC_spec` gives the exact value `𝒢(B)`, the bound `‖𝒢(B)‖ ≤ 1`, and the bound
`s(3e + 1) + 2m + 9` on the number of bits of every binary number formed, including the sign, where the dimension of the dilation is at
most `2^{m-1}`.
-/

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded.Paper.BlockPrecision

local notation "ℤ[i]" => GaussianInt

open Sec2

/-! ### The cubic polynomial -/

section Cubic

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **The recorded calculation of `P(Y) = (I + iY)(I - Y²/2)`.** -/
def cubicC (e : ℕ) (Y : GMat n n) : Calc (GMat n n) := do
  let P₁ ← combC e ![((2 ^ e : ℤ) : ℤ[i]), ⟨0, 1⟩] ![1, Y]
  let Y₂ ← mulC e e Y Y
  let P₂ ← combC (2 * e + 1) ![((2 ^ (2 * e + 1) : ℤ) : ℤ[i]), ((-1 : ℤ) : ℤ[i])] ![1, Y₂]
  mulC e (2 * e + 1) P₁ P₂

private lemma abs_one_entry (i j : n) :
    |((1 : GMat n n) i j).re| ≤ 1 ∧ |((1 : GMat n n) i j).im| ≤ 1 := by
  by_cases h : i = j
  · subst h; rw [Matrix.one_apply_eq]; exact ⟨by simp, by simp⟩
  · rw [Matrix.one_apply_ne h]; exact ⟨by simp, by simp⟩

lemma cubicC_val (e : ℕ) (Y : GMat n n) : val (3 * e + 1) (cubicC e Y).out = Pp (val e Y) := by
  have h1 : val e (combC e ![((2 ^ e : ℤ) : ℤ[i]), ⟨0, 1⟩] ![1, Y]).out =
      1 + Complex.I • val e Y := by
    rw [combC_out, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [val_add, val_smul e ⟨0, 1⟩]
    have : ((2 ^ e : ℤ) : ℤ[i]) = (2 : ℤ[i]) ^ e := by push_cast; rfl
    rw [this, val_pow_one]
    congr 2
    rw [GaussianInt.toComplex_def]; simp
  have h2 : val (2 * e + 1) (combC (2 * e + 1)
      ![((2 ^ (2 * e + 1) : ℤ) : ℤ[i]), ((-1 : ℤ) : ℤ[i])] ![1, (mulC e e Y Y).out]).out =
      1 - (1 / 2 : ℂ) • (val e Y * val e Y) := by
    rw [combC_out, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have : ((2 ^ (2 * e + 1) : ℤ) : ℤ[i]) = (2 : ℤ[i]) ^ (2 * e + 1) := by push_cast; rfl
    rw [val_add, this, val_pow_one, val_smul, mulC_out, val_shift, show 2 * e = e + e by ring,
      val_mul, map_intCast, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    push_cast; norm_num
  change val (3 * e + 1) (mulC e (2 * e + 1) _ _).out = _
  rw [mulC_out, show 3 * e + 1 = e + (2 * e + 1) by ring, val_mul, h1, h2, Pp]

/-- For numerators of magnitude at most `2^e` the calculation uses at most `3e + 2m + 4` fractional
bits and numerators of magnitude at most `2^{3e + 2m + 4}`. -/
lemma cubicC_fits {e m : ℕ} {Y : GMat n n} (hY : Bd (2 ^ e) Y) (hm : 2 * Fintype.card n ≤ 2 ^ m)
    (hm1 : 1 ≤ m) : (cubicC e Y).Fits (3 * e + 2 * m + 4) := by
  have h2 : ∀ {a b : ℕ}, a ≤ b → (2 : ℤ) ^ a ≤ 2 ^ b := fun h => pow_le_pow_right₀ (by norm_num) h
  have hp : ∀ a : ℕ, (0 : ℤ) ≤ 2 ^ a := fun a => by positivity
  have hmZ : ((2 * Fintype.card n : ℕ) : ℤ) ≤ 2 ^ m := by exact_mod_cast hm
  obtain ⟨f1, b1⟩ := combC_fits (e := e) (b := e + 2)
    (c := ![((2 ^ e : ℤ) : ℤ[i]), ⟨0, 1⟩]) (M := ![1, Y]) (K := 2 ^ e) (hp e) (by
      intro r i j
      have ho := abs_one_entry i j
      have hy := hY i j
      have he0 := hp e
      fin_cases r
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
          abs_zero, zero_mul, abs_of_nonneg he0]
        exact ⟨mul_le_of_le_one_right he0 ho.1, he0, mul_le_of_le_one_right he0 ho.2, he0⟩
      · change |(0 : ℤ)| * |(Y i j).re| ≤ _ ∧ |(1 : ℤ)| * |(Y i j).im| ≤ _ ∧
          |(0 : ℤ)| * |(Y i j).im| ≤ _ ∧ |(1 : ℤ)| * |(Y i j).re| ≤ _
        simp only [abs_zero, zero_mul, abs_one, one_mul]
        exact ⟨he0, hy.2, he0, hy.1⟩) (by omega) (by rw [pow_add]; push_cast; nlinarith [hp e])
  obtain ⟨f2, b2⟩ := mulC_fits (e := e) (f := e) (b := m + 2 * e) (hp e) (hp e) hY hY
    (by omega) (by
      rw [← pow_add, pow_add 2 m, two_mul e]
      exact mul_le_mul_of_nonneg_right hmZ (hp _))
  obtain ⟨f3, b3⟩ := combC_fits (e := 2 * e + 1) (b := 2 * e + m + 2)
    (c := ![((2 ^ (2 * e + 1) : ℤ) : ℤ[i]), ((-1 : ℤ) : ℤ[i])]) (M := ![1, (mulC e e Y Y).out])
    (K := 2 ^ (2 * e + m)) (hp _) (by
      intro r i j
      have ho := abs_one_entry i j
      have hy := b2 i j
      have he0 := hp (2 * e + 1)
      have he1 := h2 (show 2 * e + 1 ≤ 2 * e + m by omega)
      have he2 := hp (2 * e + m)
      rw [show m + 2 * e = 2 * e + m by ring] at hy
      fin_cases r
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
          abs_zero, zero_mul, abs_of_nonneg he0]
        exact ⟨(mul_le_of_le_one_right he0 ho.1).trans he1, he2,
          (mul_le_of_le_one_right he0 ho.2).trans he1, he2⟩
      · change |((-1 : ℤ) : ℤ[i]).re| * |((mulC e e Y Y).out i j).re| ≤ _ ∧
          |((-1 : ℤ) : ℤ[i]).im| * |((mulC e e Y Y).out i j).im| ≤ _ ∧
          |((-1 : ℤ) : ℤ[i]).re| * |((mulC e e Y Y).out i j).im| ≤ _ ∧
          |((-1 : ℤ) : ℤ[i]).im| * |((mulC e e Y Y).out i j).re| ≤ _
        simp only [Zsqrtd.re_intCast, Zsqrtd.im_intCast, abs_zero, zero_mul, abs_neg, abs_one,
          one_mul]
        exact ⟨hy.1, he2, hy.2, he2⟩) (by omega) (by
      rw [pow_add 2 (2 * e + m)]; push_cast; nlinarith [hp (2 * e + m)])
  obtain ⟨f4, _⟩ := mulC_fits (e := e) (f := 2 * e + 1) (b := 3 * e + 2 * m + 4) (hp _) (hp _)
    b1 b3 (by omega) (by
      calc ((2 * Fintype.card n : ℕ) : ℤ) * (2 ^ (e + 2) * 2 ^ (2 * e + m + 2))
          ≤ 2 ^ m * (2 ^ (e + 2) * 2 ^ (2 * e + m + 2)) := by gcongr
        _ = 2 ^ (3 * e + 2 * m + 4) := by rw [← pow_add, ← pow_add]; congr 1; ring)
  exact (f1.mono (by omega)).bind ((f2.mono (by omega)).bind ((f3.mono (by omega)).bind f4))

/-! ### The ordered product over the colours -/

/-- **The recorded ordered product** `P(Y_{t₁}) P(Y_{t₂}) ⋯` over a list of colours: the factors are
multiplied one at a time, starting from the last one. -/
def prodC {τ : Type} (e : ℕ) (Y : τ → GMat n n) : List τ → Calc (GMat n n)
  | [] => emit 0 1
  | t :: ts => do
      let Q ← prodC e Y ts
      let Yt ← emit e (Y t)
      let P ← cubicC e Yt
      mulC (3 * e + 1) (ts.length * (3 * e + 1)) P Q

/-- **The value, the contraction property of every partial product, and the bits.** After `t`
colours the denominator is `2^{t(3e+1)}`. -/
theorem prodC_spec {τ : Type} {e m : ℕ} {Y : τ → GMat n n} (hn : ∀ t, ‖val e (Y t)‖ ≤ 1)
    (hH : ∀ t, (val e (Y t))ᴴ = val e (Y t)) (hm : 2 * Fintype.card n ≤ 2 ^ m) (hm1 : 1 ≤ m) :
    ∀ ts : List τ,
      val (ts.length * (3 * e + 1)) (prodC e Y ts).out =
          (ts.map fun t => Pp (val e (Y t))).prod ∧
        ‖val (ts.length * (3 * e + 1)) (prodC e Y ts).out‖ ≤ 1 ∧
        (prodC e Y ts).Fits (ts.length * (3 * e + 1) + 2 * m + 4)
  | [] => by
    have h1 : val (([] : List τ).length * (3 * e + 1)) (prodC e Y []).out = 1 := by
      rw [List.length_nil, zero_mul]
      exact val_zero_one
    refine ⟨by rw [h1]; simp, by rw [h1]; exact opNorm_one_le, ?_⟩
    refine emit_fits (by omega) ((bd_of_norm (e := 0) ?_).mono
      (pow_le_pow_right₀ (by norm_num) (by omega)))
    rw [val_zero_one]; exact opNorm_one_le
  | t :: ts => by
    obtain ⟨hv, hq, hf⟩ := prodC_spec hn hH hm hm1 ts
    have hY : Bd (2 ^ e) (Y t) := bd_of_norm (hn t)
    have hPv := cubicC_val e (Y t)
    have hPn : ‖val (3 * e + 1) (cubicC e (Y t)).out‖ ≤ 1 := by
      rw [hPv]
      exact norm_Pp_le_one (hH t) (by nlinarith [hn t, norm_nonneg (val e (Y t))])
    have elen : (t :: ts).length * (3 * e + 1) = (3 * e + 1) + ts.length * (3 * e + 1) := by
      rw [List.length_cons]; ring
    have hv' : val ((t :: ts).length * (3 * e + 1)) (prodC e Y (t :: ts)).out =
        Pp (val e (Y t)) * val (ts.length * (3 * e + 1)) (prodC e Y ts).out := by
      rw [elen]
      change val _ (mulC (3 * e + 1) (ts.length * (3 * e + 1)) (cubicC e (Y t)).out (prodC e Y ts).out).out = _
      rw [mulC_out, val_mul, hPv]
    refine ⟨by rw [hv', hv, List.map_cons, List.prod_cons], ?_, ?_⟩
    · rw [hv']
      calc _ ≤ ‖Pp (val e (Y t))‖ * ‖val (ts.length * (3 * e + 1)) (prodC e Y ts).out‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * 1 := by
            rw [hPv] at hPn
            exact mul_le_mul hPn hq (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [elen]
      have hmZ : ((2 * Fintype.card n : ℕ) : ℤ) ≤ 2 ^ m := by exact_mod_cast hm
      refine (hf.mono (by omega)).bind ((emit_fits (by omega) (hY.mono
        (pow_le_pow_right₀ (by norm_num) (by omega)))).bind
        (((cubicC_fits hY hm hm1).mono (by omega)).bind ?_))
      refine (mulC_fits (by positivity) (by positivity) (bd_of_norm hPn) (bd_of_norm hq)
        (by omega) ?_).1
      calc ((2 * Fintype.card n : ℕ) : ℤ) * (2 ^ (3 * e + 1) * 2 ^ (ts.length * (3 * e + 1)))
          ≤ 2 ^ m * (2 ^ (3 * e + 1) * 2 ^ (ts.length * (3 * e + 1))) := by gcongr
        _ = 2 ^ (m + (3 * e + 1 + ts.length * (3 * e + 1))) := by rw [← pow_add, ← pow_add]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

end Cubic

/-! ### The graded map and the four scales -/

section Scales

variable {β : Type} [Fintype β] [DecidableEq β] {h : ℕ}

/-- The numerators of the part of colour `t` of the Hermitian dilation of `B`. -/
def dilNum (γ : β → Col h) (B : GMat β β) (t : Col h) : GMat (β ⊕ β) (β ⊕ β) :=
  Matrix.of fun x y => if cxor (gcol γ x) (gcol γ y) = t then Matrix.fromBlocks 0 B Bᴴ 0 x y else 0

lemma val_dilNum (e : ℕ) (γ : β → Col h) (B : GMat β β) (t : Col h) :
    val e (dilNum γ B t) = cpart (gcol γ) t (Hd (val e B)) := by
  ext x y
  rw [cpart_apply]
  simp only [val, Matrix.smul_apply, Matrix.map_apply, dilNum, Matrix.of_apply]
  split_ifs with hxy
  · rcases x with x | x <;> rcases y with y | y
    · simp [Hd]
    · simp [Hd]
    · simp [Hd]
    · simp [Hd]
  · simp

/-- **The recorded graded map** `-i [∏ P(H(B)_t)]₀₁` of Eq. (61). -/
def gradedC (e : ℕ) (γ : β → Col h) (B : GMat β β) : Calc (GMat β β) := do
  let Q ← prodC e (dilNum γ B) (colList h)
  emit (2 ^ h * (3 * e + 1)) ((⟨0, -1⟩ : ℤ[i]) • Q.toBlocks₁₂)

lemma colList_length (h : ℕ) : (colList h).length = 2 ^ h := by
  have := congrArg List.length (colList_cval h)
  simpa using this

theorem gradedC_spec {e m : ℕ} (γ : β → Col h) {B : GMat β β}
    (hB : ∀ t, ‖cpart γ t (val e B)‖ ≤ 1) (hm : 4 * Fintype.card β ≤ 2 ^ m) (hm1 : 1 ≤ m) :
    val (2 ^ h * (3 * e + 1)) (gradedC e γ B).out = Fmap γ (val e B) ∧
      Bd (2 ^ (2 ^ h * (3 * e + 1))) (gradedC e γ B).out ∧
      (gradedC e γ B).Fits (2 ^ h * (3 * e + 1) + 2 * m + 4) := by
  have hd : ∀ t, val e (dilNum γ B t) = Hd (cpart γ t (val e B)) := fun t => by
    rw [val_dilNum, cpart_gcol_Hd]
  obtain ⟨hv, _, hf⟩ := prodC_spec (e := e) (m := m) (Y := dilNum γ B)
    (fun t => by rw [hd]; exact (norm_Hd_le _).trans (hB t))
    (fun t => by rw [hd]; exact Hd_conjTranspose _)
    (by rw [Fintype.card_sum]; omega) hm1 (colList h)
  rw [colList_length] at hv hf
  have hval : val (2 ^ h * (3 * e + 1)) (gradedC e γ B).out = Fmap γ (val e B) := by
    change val _ ((⟨0, -1⟩ : ℤ[i]) • (prodC e (dilNum γ B) (colList h)).out.toBlocks₁₂) = _
    rw [val_smul, Fmap, oProd]
    have h1 : val (2 ^ h * (3 * e + 1)) (prodC e (dilNum γ B) (colList h)).out.toBlocks₁₂ =
        blk01 (val (2 ^ h * (3 * e + 1)) (prodC e (dilNum γ B) (colList h)).out) := rfl
    rw [h1, hv]
    simp only [val_dilNum]
    congr 1
    rw [GaussianInt.toComplex_def]; simp
  have hbd : Bd (2 ^ (2 ^ h * (3 * e + 1))) (gradedC e γ B).out := by
    refine bd_of_norm ?_
    rw [hval]
    exact norm_Fmap_le_one γ _ hB
  exact ⟨hval, hbd, hf.bind (emit_fits (by omega) (hbd.mono
    (pow_le_pow_right₀ (by norm_num) (by omega))))⟩

/-- **The recorded four-scale map** of Eq. (69): the scales `1, 2, 1+i, 1-i`, the graded map at
each of them, and the combination `(12 F₁ - F₂ - F_{1+i} - F_{1-i})/16`. -/
def fourScaleC (e : ℕ) (γ : β → Col h) (B : GMat β β) : Calc (GMat β β) := do
  let B₁ ← combC e ![(⟨1, 0⟩ : ℤ[i])] ![B]
  let F₁ ← gradedC e γ B₁
  let B₂ ← combC e ![(⟨2, 0⟩ : ℤ[i])] ![B]
  let F₂ ← gradedC e γ B₂
  let B₃ ← combC e ![(⟨1, 1⟩ : ℤ[i])] ![B]
  let F₃ ← gradedC e γ B₃
  let B₄ ← combC e ![(⟨1, -1⟩ : ℤ[i])] ![B]
  let F₄ ← gradedC e γ B₄
  combC (2 ^ h * (3 * e + 1) + 4)
    ![((12 : ℤ) : ℤ[i]), ((-1 : ℤ) : ℤ[i]), ((-1 : ℤ) : ℤ[i]), ((-1 : ℤ) : ℤ[i])] ![F₁, F₂, F₃, F₄]

/-- One scale: the scaled argument and its graded map. -/
private lemma scale_step {e m : ℕ} (γ : β → Col h) {B : GMat β β} (hB0 : Bd (2 ^ e) B)
    (hB : ∀ t, ‖cpart γ t (val e B)‖ ≤ 1 / 2) (hm : 4 * Fintype.card β ≤ 2 ^ m) (hm1 : 1 ≤ m)
    (c : ℤ[i]) (hr : |c.re| ≤ 2) (hi : |c.im| ≤ 2) (hc : ‖GaussianInt.toComplex c‖ ≤ 2) :
    (combC e ![c] ![B]).Fits (e + 2) ∧
      val (2 ^ h * (3 * e + 1)) (gradedC e γ (combC e ![c] ![B]).out).out =
        Fmap γ (GaussianInt.toComplex c • val e B) ∧
      Bd (2 ^ (2 ^ h * (3 * e + 1))) (gradedC e γ (combC e ![c] ![B]).out).out ∧
      (gradedC e γ (combC e ![c] ![B]).out).Fits (2 ^ h * (3 * e + 1) + 2 * m + 4) ∧
      ‖Fmap γ (GaussianInt.toComplex c • val e B)‖ ≤ 1 := by
  have h0 : (0 : ℤ) ≤ 2 ^ e := by positivity
  have hv : val e (combC e ![c] ![B]).out = GaussianInt.toComplex c • val e B := by
    rw [combC_out, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]
    exact val_smul e c B
  have hn : ∀ t, ‖cpart γ t (GaussianInt.toComplex c • val e B)‖ ≤ 1 := by
    intro t
    rw [cpart_smul, norm_smul]
    calc _ ≤ 2 * (1 / 2 : ℝ) := mul_le_mul hc (hB t) (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hf := (combC_fits (e := e) (b := e + 2) (c := ![c]) (M := ![B]) (K := 2 * 2 ^ e)
    (by positivity) (by
      intro r i j
      fin_cases r
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact ⟨mul_le_mul hr (hB0 i j).1 (abs_nonneg _) (by norm_num),
        mul_le_mul hi (hB0 i j).2 (abs_nonneg _) (by norm_num),
        mul_le_mul hr (hB0 i j).2 (abs_nonneg _) (by norm_num),
        mul_le_mul hi (hB0 i j).1 (abs_nonneg _) (by norm_num)⟩) (by omega)
      (by rw [pow_add]; push_cast; nlinarith)).1
  obtain ⟨g1, g2, g3⟩ := gradedC_spec (m := m) γ (B := (combC e ![c] ![B]).out)
    (by rw [hv]; exact hn) hm hm1
  rw [hv] at g1
  exact ⟨hf, g1, g2, g3, norm_Fmap_le_one γ _ hn⟩

/-- **The recorded four-scale map**: its value is `𝒢(B)`, a contraction, over the denominator
`2^{s(3e+1)+4}` with `s = 2^h` colours, and every binary number formed has at most
`s(3e+1) + 2m + 9` bits, including the sign. -/
theorem fourScaleC_spec {e m : ℕ} (γ : β → Col h) {B : GMat β β} (hB0 : Bd (2 ^ e) B)
    (hB : ∀ t, ‖cpart γ t (val e B)‖ ≤ 1 / 2) (hm : 4 * Fintype.card β ≤ 2 ^ m) (hm1 : 1 ≤ m) :
    val (2 ^ h * (3 * e + 1) + 4) (fourScaleC e γ B).out = Gmap γ (val e B) ∧
      ‖Gmap γ (val e B)‖ ≤ 1 ∧
      (fourScaleC e γ B).Fits (2 ^ h * (3 * e + 1) + 2 * m + 7) := by
  have hs : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  set E := 2 ^ h * (3 * e + 1) with hE
  have heE : e ≤ E := by nlinarith
  obtain ⟨p1, v1, b1, f1, n1⟩ := scale_step (m := m) γ hB0 hB hm hm1 ⟨1, 0⟩ (by norm_num)
    (by norm_num) (by rw [GaussianInt.toComplex_def]; norm_num)
  obtain ⟨p2, v2, b2, f2, n2⟩ := scale_step (m := m) γ hB0 hB hm hm1 ⟨2, 0⟩ (by norm_num)
    (by norm_num) (by rw [GaussianInt.toComplex_def]; norm_num)
  have hI : ∀ s : ℝ, |s| = 1 → ‖(1 : ℂ) + (s : ℂ) * Complex.I‖ ≤ 2 := by
    intro s hs
    calc _ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 2 := by rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, hs]; norm_num
  obtain ⟨p3, v3, b3, f3, n3⟩ := scale_step (m := m) γ hB0 hB hm hm1 ⟨1, 1⟩ (by norm_num)
    (by norm_num) (by
      rw [GaussianInt.toComplex_def]
      have := hI 1 (by norm_num)
      push_cast at this ⊢; exact this)
  obtain ⟨p4, v4, b4, f4, n4⟩ := scale_step (m := m) γ hB0 hB hm hm1 ⟨1, -1⟩ (by norm_num)
    (by norm_num) (by
      rw [GaussianInt.toComplex_def]
      have := hI (-1) (by norm_num)
      push_cast at this ⊢; exact this)
  have c1 : GaussianInt.toComplex ⟨1, 0⟩ = 1 := by rw [GaussianInt.toComplex_def]; simp
  have c2 : GaussianInt.toComplex ⟨2, 0⟩ = 2 := by rw [GaussianInt.toComplex_def]; simp
  have c3 : GaussianInt.toComplex ⟨1, 1⟩ = 1 + Complex.I := by
    rw [GaussianInt.toComplex_def]; simp
  have c4 : GaussianInt.toComplex ⟨1, -1⟩ = 1 - Complex.I := by
    rw [GaussianInt.toComplex_def]; simp [sub_eq_add_neg]
  rw [c1, one_smul] at v1 n1
  rw [c2] at v2 n2
  rw [c3] at v3 n3
  rw [c4] at v4 n4
  set F₁ := (gradedC e γ (combC e ![(⟨1, 0⟩ : ℤ[i])] ![B]).out).out
  set F₂ := (gradedC e γ (combC e ![(⟨2, 0⟩ : ℤ[i])] ![B]).out).out
  set F₃ := (gradedC e γ (combC e ![(⟨1, 1⟩ : ℤ[i])] ![B]).out).out
  set F₄ := (gradedC e γ (combC e ![(⟨1, -1⟩ : ℤ[i])] ![B]).out).out
  refine ⟨?_, ?_, ?_⟩
  · change val (E + 4) (combC (E + 4) _ ![F₁, F₂, F₃, F₄]).out = _
    rw [combC_out, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [val_shift, val_add, val_add, val_add, val_smul, val_smul, val_smul, val_smul, v1, v2, v3,
      v4, Gmap]
    simp only [map_intCast]
    push_cast
    rw [show ((2 : ℂ) ^ 4)⁻¹ = 1 / 16 by norm_num]
    simp only [neg_smul, one_smul, sub_eq_add_neg]
  · unfold Gmap
    rw [norm_smul]
    have h12 : ‖(12 : ℂ) • Fmap γ (val e B)‖ ≤ 12 := by
      rw [norm_smul]
      calc _ ≤ ‖(12 : ℂ)‖ * 1 := mul_le_mul_of_nonneg_left n1 (norm_nonneg _)
        _ = 12 := by norm_num
    have ht := norm_sub_le ((12 : ℂ) • Fmap γ (val e B) - Fmap γ ((2 : ℂ) • val e B) -
      Fmap γ ((1 + Complex.I) • val e B)) (Fmap γ ((1 - Complex.I) • val e B))
    have ht2 := norm_sub_le ((12 : ℂ) • Fmap γ (val e B) - Fmap γ ((2 : ℂ) • val e B))
      (Fmap γ ((1 + Complex.I) • val e B))
    have ht3 := norm_sub_le ((12 : ℂ) • Fmap γ (val e B)) (Fmap γ ((2 : ℂ) • val e B))
    have h16 : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by norm_num
    rw [h16]
    linarith
  · refine (p1.mono (by omega)).bind ((f1.mono (by omega)).bind ((p2.mono (by omega)).bind
      ((f2.mono (by omega)).bind ((p3.mono (by omega)).bind ((f3.mono (by omega)).bind
      ((p4.mono (by omega)).bind ((f4.mono (by omega)).bind ?_)))))))
    have h0 : (0 : ℤ) ≤ 2 ^ E := by positivity
    refine ((combC_fits (e := E + 4) (b := E + 7) (K := 2 ^ (E + 4)) (by positivity) ?_
      (by omega) ?_).1).mono (by omega)
    · intro r i j
      have hbig : (12 : ℤ) * 2 ^ E ≤ 2 ^ (E + 4) := by rw [pow_add]; nlinarith
      have hsm : (2 : ℤ) ^ E ≤ 2 ^ (E + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hz : (0 : ℤ) ≤ 2 ^ (E + 4) := by positivity
      have key : ∀ (a : ℤ) (F : GMat β β), Bd (2 ^ E) F → |a| ≤ 12 →
          |((a : ℤ) : ℤ[i]).re| * |(F i j).re| ≤ 2 ^ (E + 4) ∧
          |((a : ℤ) : ℤ[i]).im| * |(F i j).im| ≤ 2 ^ (E + 4) ∧
          |((a : ℤ) : ℤ[i]).re| * |(F i j).im| ≤ 2 ^ (E + 4) ∧
          |((a : ℤ) : ℤ[i]).im| * |(F i j).re| ≤ 2 ^ (E + 4) := by
        intro a F hF ha
        rw [Zsqrtd.re_intCast, Zsqrtd.im_intCast, abs_zero, zero_mul, zero_mul]
        exact ⟨(mul_le_mul ha (hF i j).1 (abs_nonneg _) (by norm_num)).trans hbig, hz,
          (mul_le_mul ha (hF i j).2 (abs_nonneg _) (by norm_num)).trans hbig, hz⟩
      fin_cases r
      · exact key 12 F₁ b1 (by norm_num)
      · exact key (-1) F₂ b2 (by norm_num)
      · exact key (-1) F₃ b3 (by norm_num)
      · exact key (-1) F₄ b4 (by norm_num)
    · rw [pow_add 2 E 4, pow_add 2 E 7]; push_cast; nlinarith

end Scales

end Graded.Paper.BlockPrecision
