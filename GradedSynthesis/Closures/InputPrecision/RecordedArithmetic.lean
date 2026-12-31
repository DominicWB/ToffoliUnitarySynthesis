import GradedSynthesis.Algo.Dyadic
import GradedSynthesis.Walsh.Word
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Matrix arithmetic in which every intermediate number is recorded

Section 8.2 bounds the number of bits used per real and imaginary part *throughout* the
calculation of the targets, Eq. (239), and of the clean blocks, Eq. (240).
To make this precise we write the calculation so that it returns, together with its value, the
set of all the binary numbers it forms.

* `Word`: a signed integer numerator and a number of fractional bits; `Word.bits` counts the
  sign and the larger of the length of the numerator and the number of fractional bits.
* `Calc α`: a value and the set of the binary numbers formed in calculating it. Sequencing two
  calculations takes the union of the two sets, so nothing that was formed is forgotten.
* `GMat ι κ`: the numerators of a complex dyadic matrix over one common denominator `2^e`; the
  matrix itself is `val e M`.
* `emit`, `mulC`, `combC`, `walshC`: writing out a matrix, a product, a linear combination with
  Gaussian integer coefficients, and an **unnormalised** Walsh–Hadamard transform. For each entry
  of a sum the record contains the sum over **every** subset of its terms. It therefore contains
  each single term and all partial sums, in whatever order the terms are added.

The lemmas `*_fits` bound the recorded numbers and the lemmas `*_val` give the exact values.
-/

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded.Paper.BlockPrecision

local notation "ℤ[i]" => GaussianInt

/-! ### Binary numbers and recorded calculations -/

/-- A signed binary number: the numerator `num` and the number `exp` of fractional bits. -/
@[ext] structure Word where
  num : ℤ
  exp : ℕ

/-- The real number `num / 2^exp`. -/
noncomputable def Word.value (w : Word) : ℝ := (w.num : ℝ) / 2 ^ w.exp

/-- The number of bits of a signed binary number: one sign bit and the larger of the length of the
numerator and the number of fractional bits. -/
def Word.bits (w : Word) : ℕ := max (Nat.size w.num.natAbs) w.exp + 1

/-- A calculation: its value and the set of all the binary numbers formed on the way. -/
structure Calc (α : Type) where
  out : α
  log : Set Word

instance : Monad Calc where
  pure a := ⟨a, ∅⟩
  bind c f := ⟨(f c.out).out, c.log ∪ (f c.out).log⟩

namespace Calc

variable {α β : Type}

@[simp] lemma pure_out (a : α) : (pure a : Calc α).out = a := rfl
@[simp] lemma pure_log (a : α) : (pure a : Calc α).log = ∅ := rfl
@[simp] lemma bind_out (c : Calc α) (f : α → Calc β) : (c >>= f).out = (f c.out).out := rfl
@[simp] lemma bind_log (c : Calc α) (f : α → Calc β) :
    (c >>= f).log = c.log ∪ (f c.out).log := rfl

/-- A family of calculations, one for each index. -/
def pi {ι : Type} (f : ι → Calc α) : Calc (ι → α) := ⟨fun i => (f i).out, ⋃ i, (f i).log⟩

@[simp] lemma pi_out {ι : Type} (f : ι → Calc α) (i : ι) : (pi f).out i = (f i).out := rfl

/-- Every recorded number has at most `b` fractional bits and a numerator of magnitude at most
`2^b`. -/
def Fits (b : ℕ) (c : Calc α) : Prop := ∀ w ∈ c.log, w.exp ≤ b ∧ |w.num| ≤ 2 ^ b

lemma fits_pure (b : ℕ) (a : α) : (pure a : Calc α).Fits b := fun _ h => absurd h (by simp)

lemma Fits.bind {b : ℕ} {c : Calc α} {f : α → Calc β} (hc : c.Fits b) (hf : (f c.out).Fits b) :
    (c >>= f).Fits b := fun w hw => by
  rcases hw with hw | hw
  · exact hc w hw
  · exact hf w hw

lemma Fits.mono {b b' : ℕ} {c : Calc α} (hc : c.Fits b) (h : b ≤ b') : c.Fits b' := fun w hw =>
  ⟨(hc w hw).1.trans h, (hc w hw).2.trans (pow_le_pow_right₀ (by norm_num) h)⟩

lemma fits_pi {ι : Type} {b : ℕ} {f : ι → Calc α} (h : ∀ i, (f i).Fits b) : (pi f).Fits b := by
  intro w hw
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
  exact h i w hi

/-- In terms of the number of bits, including the sign. -/
lemma Fits.bits_le {b : ℕ} {c : Calc α} (hc : c.Fits b) {w : Word} (hw : w ∈ c.log) :
    w.bits ≤ b + 2 := by
  obtain ⟨h1, h2⟩ := hc w hw
  have h3 : w.num.natAbs < 2 ^ (b + 1) := by
    have : (w.num.natAbs : ℤ) ≤ 2 ^ b := by rw [Int.natCast_natAbs]; exact h2
    have h4 : w.num.natAbs ≤ 2 ^ b := by exact_mod_cast this
    exact h4.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have h5 := Nat.size_le.2 h3
  unfold Word.bits
  omega

end Calc

/-! ### Complex dyadic matrices over a common denominator -/

/-- The numerators of a complex dyadic matrix. -/
abbrev GMat (ι κ : Type) : Type := Matrix ι κ ℤ[i]

variable {ι κ μ : Type}

/-- The matrix with numerators `M` over the common denominator `2^e`. -/
noncomputable def val (e : ℕ) (M : GMat ι κ) : Matrix ι κ ℂ :=
  ((2 : ℂ) ^ e)⁻¹ • M.map GaussianInt.toComplex

lemma val_apply (e : ℕ) (M : GMat ι κ) (i : ι) (j : κ) :
    val e M i j = ((M i j).re + (M i j).im * Complex.I) / 2 ^ e := by
  rw [val, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, GaussianInt.toComplex_def]
  ring

/-- **Integer multiples of `2^{-e}`**: the entries of `val e M` have real and imaginary parts
`re/2^e` and `im/2^e`. -/
lemma val_re_im (e : ℕ) (M : GMat ι κ) (i : ι) (j : κ) :
    (val e M i j).re = (M i j).re / 2 ^ e ∧ (val e M i j).im = (M i j).im / 2 ^ e := by
  have h : ((2 : ℂ) ^ e)⁻¹ = (((2 : ℝ) ^ e)⁻¹ : ℝ) := by push_cast; rfl
  rw [val, Matrix.smul_apply, Matrix.map_apply, h, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  constructor <;> ring

lemma val_mul [Fintype κ] (e f : ℕ) (A : GMat ι κ) (B : GMat κ μ) :
    val (e + f) (A * B) = val e A * val f B := by
  unfold val
  rw [Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add, mul_inv]

lemma val_conj (e : ℕ) (A : GMat ι κ) : val e Aᴴ = (val e A)ᴴ := by
  ext i j
  simp only [val, Matrix.smul_apply, Matrix.map_apply, Matrix.conjTranspose_apply, smul_eq_mul,
    GaussianInt.toComplex_star, star_mul', RCLike.star_def, map_inv₀, map_pow, Complex.conj_ofNat]

lemma val_shift (e k : ℕ) (A : GMat ι κ) : val (e + k) A = ((2 : ℂ) ^ k)⁻¹ • val e A := by
  unfold val
  rw [smul_smul, pow_add, mul_inv, mul_comm]

lemma val_smul (e : ℕ) (c : ℤ[i]) (A : GMat ι κ) :
    val e (c • A) = GaussianInt.toComplex c • val e A := by
  ext i j
  simp only [val, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
  ring

lemma val_add (e : ℕ) (A B : GMat ι κ) : val e (A + B) = val e A + val e B := by
  ext i j
  simp only [val, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.add_apply, map_add]
  ring

lemma val_zero_one [DecidableEq ι] : val 0 (1 : GMat ι ι) = 1 := by
  rw [val, Matrix.map_one _ (map_zero _) (map_one _)]
  simp

/-- `2^e` over the denominator `2^e` is one. -/
lemma val_pow_one [DecidableEq ι] (e : ℕ) : val e (((2 : ℤ[i]) ^ e) • (1 : GMat ι ι)) = 1 := by
  rw [val_smul, map_pow, map_ofNat, val, Matrix.map_one _ (map_zero _) (map_one _), smul_smul,
    mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

/-- All real and imaginary parts of the numerators have magnitude at most `K`. -/
def Bd (K : ℤ) (M : GMat ι κ) : Prop := ∀ i j, |(M i j).re| ≤ K ∧ |(M i j).im| ≤ K

lemma Bd.mono {K K' : ℤ} {M : GMat ι κ} (h : Bd K M) (hK : K ≤ K') : Bd K' M := fun i j =>
  ⟨(h i j).1.trans hK, (h i j).2.trans hK⟩

lemma Bd.conj {K : ℤ} {M : GMat ι κ} (h : Bd K M) : Bd K Mᴴ := fun i j => by
  rw [Matrix.conjTranspose_apply]
  exact ⟨(h j i).1, by rw [show (star (M j i)).im = -(M j i).im from rfl, abs_neg]; exact (h j i).2⟩

/-- A matrix whose entries have magnitude at most one has numerators of magnitude at most
`2^e`. -/
lemma bd_of_entry {e : ℕ} {M : GMat ι κ} (h : ∀ i j, ‖val e M i j‖ ≤ 1) : Bd (2 ^ e) M := by
  intro i j
  have h2 : (0 : ℝ) < 2 ^ e := by positivity
  have hr := (Complex.abs_re_le_norm _).trans (h i j)
  have hi := (Complex.abs_im_le_norm _).trans (h i j)
  rw [(val_re_im e M i j).1, abs_div, abs_of_pos h2, div_le_one h2] at hr
  rw [(val_re_im e M i j).2, abs_div, abs_of_pos h2, div_le_one h2] at hi
  exact ⟨by exact_mod_cast hr, by exact_mod_cast hi⟩

/-- The same for a contraction. -/
lemma bd_of_norm [Fintype ι] [DecidableEq ι] {e : ℕ} {M : GMat ι ι} (h : ‖val e M‖ ≤ 1) :
    Bd (2 ^ e) M := bd_of_entry fun i j => (Algo.norm_entry_le _ i j).trans h

/-! ### The recorded operations -/

/-- The real and imaginary parts of a matrix over the denominator `2^e`. -/
def entryWords (e : ℕ) (M : GMat ι κ) : Set Word :=
  {w | ∃ i j, w = ⟨(M i j).re, e⟩ ∨ w = ⟨(M i j).im, e⟩}

/-- The sums over all subsets of a family of numbers over the denominator `2^e`: every single
term, every partial sum in every order, and the total. -/
def sumWords {τ : Type} (e : ℕ) (f : τ → ℤ) : Set Word := {w | ∃ s : Finset τ, w = ⟨∑ t ∈ s, f t, e⟩}

/-- Write out a matrix (used after changes of sign, selections of entries and shifts). -/
def emit (e : ℕ) (M : GMat ι κ) : Calc (GMat ι κ) := ⟨M, entryWords e M⟩

/-- The terms of the real part of an entry of a product. -/
def reTerms (A : GMat ι κ) (B : GMat κ μ) (i : ι) (k : μ) (t : κ × Bool) : ℤ :=
  if t.2 then (A i t.1).re * (B t.1 k).re else -((A i t.1).im * (B t.1 k).im)

/-- The terms of the imaginary part of an entry of a product. -/
def imTerms (A : GMat ι κ) (B : GMat κ μ) (i : ι) (k : μ) (t : κ × Bool) : ℤ :=
  if t.2 then (A i t.1).re * (B t.1 k).im else (A i t.1).im * (B t.1 k).re

/-- **The product of two matrices** over the denominators `2^e` and `2^f`. -/
def mulC [Fintype κ] (e f : ℕ) (A : GMat ι κ) (B : GMat κ μ) : Calc (GMat ι μ) :=
  ⟨A * B, ⋃ (i : ι) (k : μ), sumWords (e + f) (reTerms A B i k) ∪ sumWords (e + f) (imTerms A B i k)⟩

/-- The terms of the real part of an entry of a linear combination. -/
def reComb {n : ℕ} (c : Fin n → ℤ[i]) (M : Fin n → GMat ι κ) (i : ι) (j : κ) (t : Fin n × Bool) : ℤ :=
  if t.2 then (c t.1).re * (M t.1 i j).re else -((c t.1).im * (M t.1 i j).im)

/-- The terms of the imaginary part of an entry of a linear combination. -/
def imComb {n : ℕ} (c : Fin n → ℤ[i]) (M : Fin n → GMat ι κ) (i : ι) (j : κ) (t : Fin n × Bool) : ℤ :=
  if t.2 then (c t.1).re * (M t.1 i j).im else (c t.1).im * (M t.1 i j).re

/-- **A linear combination** with Gaussian integer coefficients over the denominator `2^e`. -/
def combC {n : ℕ} (e : ℕ) (c : Fin n → ℤ[i]) (M : Fin n → GMat ι κ) : Calc (GMat ι κ) :=
  ⟨∑ r, c r • M r, ⋃ (i : ι) (j : κ), sumWords e (reComb c M i j) ∪ sumWords e (imComb c M i j)⟩

/-- The signs `(-1)^{x·y}` of the unnormalised Walsh–Hadamard transform on an index identified
with `q`-bit strings. -/
def wsgn {q : ℕ} (enc : ι ≃ Bits (Fin q)) (x y : ι) : ℤ :=
  if zdot (enc x) (enc y) = 0 then 1 else -1

/-- **An unnormalised Walsh–Hadamard transform** of the rows: only signs and additions. -/
def walshC {q : ℕ} [Fintype ι] (e : ℕ) (enc : ι ≃ Bits (Fin q)) (A : GMat ι κ) :
    Calc (GMat ι κ) :=
  ⟨(Matrix.of fun x y => ((wsgn enc x y : ℤ) : ℤ[i])) * A,
    ⋃ (i : ι) (k : κ), sumWords e (fun j => wsgn enc i j * (A j k).re) ∪
      sumWords e (fun j => wsgn enc i j * (A j k).im)⟩

/-! ### Bounds for the recorded numbers -/

lemma abs_subset_sum_le {τ : Type} [Fintype τ] {f : τ → ℤ} {K : ℤ} (hK : 0 ≤ K)
    (hf : ∀ t, |f t| ≤ K) (s : Finset τ) : |∑ t ∈ s, f t| ≤ Fintype.card τ * K := by
  calc |∑ t ∈ s, f t| ≤ ∑ t ∈ s, |f t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ s, K := Finset.sum_le_sum fun t _ => hf t
    _ = s.card * K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Fintype.card τ * K := by
        have : (s.card : ℤ) ≤ Fintype.card τ := by exact_mod_cast Finset.card_le_univ s
        exact mul_le_mul_of_nonneg_right this hK

lemma emit_fits {e b : ℕ} {M : GMat ι κ} (he : e ≤ b) (h : Bd (2 ^ b) M) : (emit e M).Fits b := by
  rintro w ⟨i, j, rfl | rfl⟩
  · exact ⟨he, (h i j).1⟩
  · exact ⟨he, (h i j).2⟩

@[simp] lemma emit_out (e : ℕ) (M : GMat ι κ) : (emit e M).out = M := rfl

/-- The output of a calculation whose entries are full sums is bounded with its record. -/
private lemma bd_of_total {τ : Type} [Fintype τ] {M : GMat ι κ} {fr fi : ι → κ → τ → ℤ} {K L : ℤ}
    (hK : 0 ≤ K) (hr : ∀ i j t, |fr i j t| ≤ K) (hi : ∀ i j t, |fi i j t| ≤ K)
    (er : ∀ i j, (M i j).re = ∑ t, fr i j t) (ei : ∀ i j, (M i j).im = ∑ t, fi i j t)
    (hL : Fintype.card τ * K ≤ L) : Bd L M := fun i j =>
  ⟨by rw [er]; exact (abs_subset_sum_le hK (hr i j) _).trans hL,
    by rw [ei]; exact (abs_subset_sum_le hK (hi i j) _).trans hL⟩

private lemma sums_fit {τ : Type} [Fintype τ] {e b : ℕ} {f : τ → ℤ} {K : ℤ} (hK : 0 ≤ K)
    (he : e ≤ b) (hf : ∀ t, |f t| ≤ K) (hL : Fintype.card τ * K ≤ 2 ^ b) :
    ∀ w ∈ sumWords e f, w.exp ≤ b ∧ |w.num| ≤ 2 ^ b := by
  rintro w ⟨s, rfl⟩
  exact ⟨he, (abs_subset_sum_le hK hf s).trans hL⟩

lemma re_sum_gauss {τ : Type} (s : Finset τ) (f : τ → ℤ[i]) :
    (∑ t ∈ s, f t).re = ∑ t ∈ s, (f t).re := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

lemma im_sum_gauss {τ : Type} (s : Finset τ) (f : τ → ℤ[i]) :
    (∑ t ∈ s, f t).im = ∑ t ∈ s, (f t).im := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.im_add, ih]

section Mul

variable [Fintype κ]

lemma mulC_re (A : GMat ι κ) (B : GMat κ μ) (i : ι) (k : μ) :
    ((A * B) i k).re = ∑ t, reTerms A B i k t := by
  rw [Matrix.mul_apply, re_sum_gauss, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, Zsqrtd.re_mul]
  simp only [reTerms, if_true, Bool.false_eq_true, if_false]
  ring

lemma mulC_im (A : GMat ι κ) (B : GMat κ μ) (i : ι) (k : μ) :
    ((A * B) i k).im = ∑ t, imTerms A B i k t := by
  rw [Matrix.mul_apply, im_sum_gauss, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, Zsqrtd.im_mul]
  simp only [imTerms, if_true, Bool.false_eq_true, if_false]

/-- **All partial sums in a product**: with entries at most `K` and `L`, every number formed is at
most `2 n K L`. -/
lemma mulC_fits {e f b : ℕ} {A : GMat ι κ} {B : GMat κ μ} {K L : ℤ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hA : Bd K A) (hB : Bd L B) (he : e + f ≤ b)
    (hb : ((2 * Fintype.card κ : ℕ) : ℤ) * (K * L) ≤ 2 ^ b) :
    (mulC e f A B).Fits b ∧ Bd (2 ^ b) (mulC e f A B).out := by
  have hKL : 0 ≤ K * L := mul_nonneg hK hL
  have hm : ∀ {x y : ℤ}, |x| ≤ K → |y| ≤ L → |x * y| ≤ K * L := fun hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hK
  have hr : ∀ i k t, |reTerms A B i k t| ≤ K * L := by
    intro i k t
    unfold reTerms
    split_ifs
    · exact hm (hA _ _).1 (hB _ _).1
    · rw [abs_neg]; exact hm (hA _ _).2 (hB _ _).2
  have hi : ∀ i k t, |imTerms A B i k t| ≤ K * L := by
    intro i k t
    unfold imTerms
    split_ifs
    · exact hm (hA _ _).1 (hB _ _).2
    · exact hm (hA _ _).2 (hB _ _).1
  have hc : (Fintype.card (κ × Bool) : ℤ) * (K * L) ≤ 2 ^ b := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm (Fintype.card κ)]; exact hb
  refine ⟨?_, bd_of_total hKL hr hi (mulC_re A B) (mulC_im A B) hc⟩
  intro w hw
  obtain ⟨i, hw⟩ := Set.mem_iUnion.1 hw
  obtain ⟨k, hw | hw⟩ := Set.mem_iUnion.1 hw
  · exact sums_fit hKL he (hr i k) hc w hw
  · exact sums_fit hKL he (hi i k) hc w hw

@[simp] lemma mulC_out (e f : ℕ) (A : GMat ι κ) (B : GMat κ μ) : (mulC e f A B).out = A * B := rfl

end Mul

section Comb

variable {n : ℕ}

lemma combC_re (c : Fin n → ℤ[i]) (M : Fin n → GMat ι κ) (i : ι) (j : κ) :
    ((∑ r, c r • M r) i j).re = ∑ t, reComb c M i j t := by
  rw [Matrix.sum_apply, re_sum_gauss, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul, Zsqrtd.re_mul]
  simp only [reComb, if_true, Bool.false_eq_true, if_false]
  ring

lemma combC_im (c : Fin n → ℤ[i]) (M : Fin n → GMat ι κ) (i : ι) (j : κ) :
    ((∑ r, c r • M r) i j).im = ∑ t, imComb c M i j t := by
  rw [Matrix.sum_apply, im_sum_gauss, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul, Zsqrtd.im_mul]
  simp only [imComb, if_true, Bool.false_eq_true, if_false]

/-- **All partial sums in a linear combination** whose products are at most `K`. -/
lemma combC_fits {e b : ℕ} {c : Fin n → ℤ[i]} {M : Fin n → GMat ι κ} {K : ℤ} (hK : 0 ≤ K)
    (h : ∀ r i j, |(c r).re| * |(M r i j).re| ≤ K ∧ |(c r).im| * |(M r i j).im| ≤ K ∧
      |(c r).re| * |(M r i j).im| ≤ K ∧ |(c r).im| * |(M r i j).re| ≤ K)
    (he : e ≤ b) (hb : ((2 * n : ℕ) : ℤ) * K ≤ 2 ^ b) :
    (combC e c M).Fits b ∧ Bd (2 ^ b) (combC e c M).out := by
  have hr : ∀ i j t, |reComb c M i j t| ≤ K := by
    intro i j t
    unfold reComb
    split_ifs
    · rw [abs_mul]; exact (h _ _ _).1
    · rw [abs_neg, abs_mul]; exact (h _ _ _).2.1
  have hi : ∀ i j t, |imComb c M i j t| ≤ K := by
    intro i j t
    unfold imComb
    split_ifs
    · rw [abs_mul]; exact (h _ _ _).2.2.1
    · rw [abs_mul]; exact (h _ _ _).2.2.2
  have hc : (Fintype.card (Fin n × Bool) : ℤ) * K ≤ 2 ^ b := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, mul_comm n]; exact hb
  refine ⟨?_, bd_of_total hK hr hi (combC_re c M) (combC_im c M) hc⟩
  intro w hw
  obtain ⟨i, hw⟩ := Set.mem_iUnion.1 hw
  obtain ⟨k, hw | hw⟩ := Set.mem_iUnion.1 hw
  · exact sums_fit hK he (hr i k) hc w hw
  · exact sums_fit hK he (hi i k) hc w hw

@[simp] lemma combC_out (e : ℕ) (c : Fin n → ℤ[i]) (M : Fin n → GMat ι κ) :
    (combC e c M).out = ∑ r, c r • M r := rfl

end Comb

section Walsh

variable {q : ℕ} [Fintype ι]

lemma abs_wsgn (enc : ι ≃ Bits (Fin q)) (x y : ι) : |wsgn enc x y| = 1 := by
  unfold wsgn; split_ifs <;> simp

/-- **All partial sums in an unnormalised transform**: each adds at most `q` bits to the
numerators and none to the denominator. -/
lemma walshC_fits {e b : ℕ} (enc : ι ≃ Bits (Fin q)) {A : GMat ι κ} {k : ℕ}
    (hA : Bd (2 ^ k) A) (he : e ≤ b) (hb : q + k ≤ b) :
    (walshC e enc A).Fits b ∧ Bd (2 ^ (q + k)) (walshC e enc A).out := by
  have hcard : (Fintype.card ι : ℤ) = 2 ^ q := by
    rw [Fintype.card_congr enc]; simp
  have hK : (0 : ℤ) ≤ 2 ^ k := by positivity
  have hr : ∀ i j t, |wsgn enc i t * (A t j).re| ≤ 2 ^ k := fun i j t => by
    rw [abs_mul, abs_wsgn, one_mul]; exact (hA _ _).1
  have hi : ∀ i j t, |wsgn enc i t * (A t j).im| ≤ 2 ^ k := fun i j t => by
    rw [abs_mul, abs_wsgn, one_mul]; exact (hA _ _).2
  have hc : (Fintype.card ι : ℤ) * 2 ^ k ≤ 2 ^ (q + k) := by rw [hcard, pow_add]
  have hc' : (Fintype.card ι : ℤ) * 2 ^ k ≤ 2 ^ b :=
    hc.trans (pow_le_pow_right₀ (by norm_num) hb)
  refine ⟨?_, bd_of_total hK hr hi ?_ ?_ hc⟩
  · intro w hw
    obtain ⟨i, hw⟩ := Set.mem_iUnion.1 hw
    obtain ⟨j, hw | hw⟩ := Set.mem_iUnion.1 hw
    · exact sums_fit hK he (hr i j) hc' w hw
    · exact sums_fit hK he (hi i j) hc' w hw
  · intro i j
    change (((Matrix.of fun x y => ((wsgn enc x y : ℤ) : ℤ[i])) * A) i j).re = _
    rw [Matrix.mul_apply, re_sum_gauss]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.of_apply, Zsqrtd.re_smul]
  · intro i j
    change (((Matrix.of fun x y => ((wsgn enc x y : ℤ) : ℤ[i])) * A) i j).im = _
    rw [Matrix.mul_apply, im_sum_gauss]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.of_apply, Zsqrtd.im_smul]

end Walsh

end Graded.Paper.BlockPrecision
