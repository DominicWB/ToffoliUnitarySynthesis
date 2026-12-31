import GradedSynthesis.Closures.BitMachine.Language.BitWhile
import GradedSynthesis.Closures.BitMachine.Language.Codecs
import GradedSynthesis.Closures.BitMachine.Language.BitLib
import GradedSynthesis.Closures.BitMachine.Language.DyadicMach
import GradedSynthesis.Closures.BitMachine.Compiler.PolyWalsh

/-!
# Certified `BitWhile` binary-field irreducibility search and dyadic Walsh evaluator

Provides deterministic, register-framed `BitWhile.DetProg` implementations with proved `DetSpec`
correctness and explicit polynomial bit-cost bounds for the binary-field and Walsh basis
subroutines of the classical compiler:

* `progTrialDivIrred` and `progFindIrredMask`: enumerates monic degree-`q` binary polynomials
  `m ∈ [2^q, 2^(q+1))` and tests irreducibility by trial division over `d ∈ [2, 2^(q/2 + 1))`
  using `BitLib.progPolyModMask`, returning `CompilerMath.minIrredMask q` for every `q ≥ 1` in
  `O(2^(3*q/2) * (q + 2)^4)` bit operations.
* `valOfWalshSeed` (`valOfWalshSeed_inj`): structured 3-level bit-array codec matching
  `Walsh.seedLayout`.
* `progKfPolyEval`, `progEvalSignVec`, `progDiagMat`, `progSignMulLeft`, `progWalshMulLeft`
  (exact `q`-stage row fast Walsh–Hadamard transform), `progIntMatToDyadicMat`, and
  `progEvalPolyWalsh`: evaluates the `8*t + 1` sign layers in `𝔽₂[X] / (minIrredMask q)` and
  composes with `8*t` integer Walsh–Hadamard layers to output the exact `DyadicMat (2^q)`
  representing `CompilerMath.polyWalshWord q hq t ω` (denominator exponent `4 * t * q`, integer
  entries bounded in absolute value by `2 ^ (4 * t * q)`) in `O((2^q)^3 * (t + 2)^3 * (q + 2)^3)`
  bit operations.
* `progUnpackFlatSeed` and `progEvalPolyWalshFlat`: flat-bitstring (`valOfBits ω`) wrapper.
-/

open Matrix Polynomial
open Graded.BitWhile
open scoped BigOperators Graded.BitWhile

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded.CompileV3

/-! ### Section 1: Pure mathematical helpers (trial division, Horner, FWHT, `polyWalshDyadicMat`) -/

lemma toBool_valOfBool (b : Bool) : (valOfBool b).toBool = b := by
  cases b <;> rfl

lemma toBool_valOfNat (n : ℕ) : (valOfNat n).toBool = decide (n ≠ 0) := by
  simp [valOfNat]

lemma bitLen_valOfBool_eq (b : Bool) :
    (valOfBool b).bitLen = if b then 3 else 2 := by
  cases b
  · simp [valOfBool]
  · simp [valOfBool, nat_size_one]

/-- Trial-division irreducibility predicate on `[2, limD)`. -/
def noDivisor (m limD : ℕ) : Bool :=
  (List.range (limD - 2)).all (fun i => decide (CompilerMath.polyModMask m (i + 2) ≠ 0))

lemma noDivisor_eq_true_iff (m limD : ℕ) :
    noDivisor m limD = true ↔ ∀ d, 2 ≤ d → d < limD → CompilerMath.polyModMask m d ≠ 0 := by
  unfold noDivisor
  rw [List.all_eq_true]
  simp only [List.mem_range, decide_eq_true_eq]
  constructor
  · intro h d hd1 hd2
    have hi := h (d - 2) (by omega)
    rwa [show d - 2 + 2 = d by omega] at hi
  · intro h i hi
    exact h (i + 2) (by omega) (by omega)

lemma noDivisor_eq_false_iff (m limD : ℕ) :
    noDivisor m limD = false ↔ ∃ d, 2 ≤ d ∧ d < limD ∧ CompilerMath.polyModMask m d = 0 := by
  rw [Bool.eq_false_iff, ne_eq, noDivisor_eq_true_iff]
  push_neg
  rfl

lemma isIrredMask_eq_noDivisor {q m : ℕ} (hq : 1 ≤ q) (hlo : 2 ^ q ≤ m) (hhi : m < 2 ^ (q + 1)) :
    CompilerMath.isIrredMask q m = noDivisor m (2 ^ (q / 2 + 1)) := by
  unfold CompilerMath.isIrredMask noDivisor
  have hq0 : q ≠ 0 := by omega
  simp [hq0, hlo, hhi]

lemma minIrredMask_bounds {q : ℕ} (hq : 1 ≤ q) :
    2 ^ q ≤ CompilerMath.minIrredMask q ∧ CompilerMath.minIrredMask q < 2 ^ (q + 1) := by
  have hq0 : q ≠ 0 := by omega
  have hspec := (CompilerMath.isIrredMask_eq_true_iff q (CompilerMath.minIrredMask q)).1
    (CompilerMath.isIrredMask_minIrredMask hq0)
  exact (CompilerMath.polyOfMask_monic_and_natDegree_iff q (CompilerMath.minIrredMask q)).1
    ⟨hspec.1, hspec.2.1⟩

lemma minIrredMask_size {q : ℕ} (hq : 1 ≤ q) :
    (CompilerMath.minIrredMask q).size = q + 1 := by
  obtain ⟨hlo, hhi⟩ := minIrredMask_bounds hq
  apply le_antisymm
  · exact Nat.size_le.mpr hhi
  · by_contra hlt
    have hle : (CompilerMath.minIrredMask q).size ≤ q := by omega
    have := Nat.size_le.mp hle
    omega

lemma polyMulMask_lt_two_pow_size (a b : ℕ) :
    CompilerMath.polyMulMask a b < 2 ^ (a.size + b.size) := by
  by_cases hp : CompilerMath.polyMulMask a b = 0
  · rw [hp]; positivity
  · have hpm := CompilerMath.polyOfMask_mul a b
    have hp0 : CompilerMath.polyOfMask (CompilerMath.polyMulMask a b) ≠ 0 := by
      rwa [ne_eq, CompilerMath.polyOfMask_eq_zero_iff]
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [CompilerMath.polyOfMask_zero, zero_mul] at hpm
      exact hp0 hpm
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [CompilerMath.polyOfMask_zero, mul_zero] at hpm
      exact hp0 hpm
    have haP : CompilerMath.polyOfMask a ≠ 0 := by
      rwa [ne_eq, CompilerMath.polyOfMask_eq_zero_iff]
    have hbP : CompilerMath.polyOfMask b ≠ 0 := by
      rwa [ne_eq, CompilerMath.polyOfMask_eq_zero_iff]
    have hdeg : Nat.log 2 (CompilerMath.polyMulMask a b) = Nat.log 2 a + Nat.log 2 b := by
      rw [← CompilerMath.polyOfMask_natDegree hp, hpm, Polynomial.natDegree_mul haP hbP,
        CompilerMath.polyOfMask_natDegree ha0, CompilerMath.polyOfMask_natDegree hb0]
    have has : 1 ≤ a.size := nat_size_pos (Nat.pos_of_ne_zero ha0)
    have hbs : 1 ≤ b.size := nat_size_pos (Nat.pos_of_ne_zero hb0)
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (CompilerMath.polyMulMask a b)
    rw [hdeg, nat_log_two_eq_size_sub_one a, nat_log_two_eq_size_sub_one b] at hlt
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma polyModMask_lt_self_of_pos {a m : ℕ} (hm : 0 < m) :
    CompilerMath.polyModMask a m < m := by
  have hm0 : m ≠ 0 := by omega
  have h1 := CompilerMath.polyModMask_lt a m hm0
  have h2 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm0
  omega

/-- Bitmask correspondence between `finBitsEquiv q` and `CompilerMath.bitsOfMask q`. -/
lemma finBitsEquiv_apply_eq_bitsOfMask (q : ℕ) (i : Fin (2 ^ q)) :
    finBitsEquiv q i = CompilerMath.bitsOfMask q i.val := rfl

lemma maskOfBits_finBitsEquiv (q : ℕ) (i : Fin (2 ^ q)) :
    CompilerMath.maskOfBits (finBitsEquiv q i) = i.val := by
  rw [finBitsEquiv_apply_eq_bitsOfMask]
  exact CompilerMath.maskOfBits_bitsOfMask i.isLt

/-- Horner evaluation of `∑_{j < k} a j * x^j` in `𝔽₂[X] / (irred)` on bitmasks. -/
def kfHornerAux (irred x : ℕ) (a : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
      let prod := CompilerMath.polyMulMask acc x
      let rem := CompilerMath.polyModMask prod irred
      let acc' := CompilerMath.polyXorMask rem (a k)
      kfHornerAux irred x a k acc'

private lemma mk_polyOfMask_mod_irred {q : ℕ} (hq : q ≠ 0) (p : ℕ) :
    AdjoinRoot.mk (CompilerMath.irredPoly q)
      (CompilerMath.polyOfMask (CompilerMath.polyModMask p (CompilerMath.minIrredMask q))) =
    AdjoinRoot.mk (CompilerMath.irredPoly q) (CompilerMath.polyOfMask p) := by
  rw [CompilerMath.polyOfMask_modByMonic p (CompilerMath.minIrredMask q)
    (CompilerMath.minIrredMask_ne_zero hq), AdjoinRoot.mk_eq_mk]
  have hdiv := Polynomial.modByMonic_add_div (CompilerMath.polyOfMask p) (CompilerMath.irredPoly q)
  refine ⟨-(CompilerMath.polyOfMask p /ₘ CompilerMath.irredPoly q), ?_⟩
  linear_combination hdiv

lemma kfHornerAux_spec {q : ℕ} (hq : q ≠ 0) (x : ℕ) (a : ℕ → ℕ) :
    ∀ (k acc : ℕ), acc < 2 ^ q → (∀ j < k, a j < 2 ^ q) →
      kfHornerAux (CompilerMath.minIrredMask q) x a k acc < 2 ^ q ∧
      AdjoinRoot.mk (CompilerMath.irredPoly q)
        (CompilerMath.polyOfMask (kfHornerAux (CompilerMath.minIrredMask q) x a k acc)) =
      AdjoinRoot.mk (CompilerMath.irredPoly q) (CompilerMath.polyOfMask acc) *
        (AdjoinRoot.mk (CompilerMath.irredPoly q) (CompilerMath.polyOfMask x)) ^ k +
      ∑ j : Fin k, AdjoinRoot.mk (CompilerMath.irredPoly q) (CompilerMath.polyOfMask (a j.val)) *
        (AdjoinRoot.mk (CompilerMath.irredPoly q) (CompilerMath.polyOfMask x)) ^ j.val
  | 0, acc, hacc, _ => by
      simp [kfHornerAux, hacc]
  | k + 1, acc, hacc, ha => by
      set irred := CompilerMath.minIrredMask q
      set prod := CompilerMath.polyMulMask acc x
      set rem := CompilerMath.polyModMask prod irred
      set acc' := CompilerMath.polyXorMask rem (a k)
      have hrem_lt : rem < 2 ^ q := by
        simpa [rem, irred, CompilerMath.log_two_minIrredMask hq] using
          CompilerMath.polyModMask_lt prod irred (CompilerMath.minIrredMask_ne_zero hq)
      have hacc'_lt : acc' < 2 ^ q :=
        CompilerMath.xor_lt_two_pow hrem_lt (ha k (Nat.lt_succ_self k))
      obtain ⟨hlt, hmk⟩ := kfHornerAux_spec hq x a k acc' hacc'_lt
        (fun j hj => ha j (Nat.lt_trans hj (Nat.lt_succ_self k)))
      refine ⟨hlt, ?_⟩
      change AdjoinRoot.mk (CompilerMath.irredPoly q)
        (CompilerMath.polyOfMask (kfHornerAux irred x a k acc')) = _
      rw [hmk]
      have hacc'_mk : AdjoinRoot.mk (CompilerMath.irredPoly q) (CompilerMath.polyOfMask acc') =
          AdjoinRoot.mk (CompilerMath.irredPoly q) (CompilerMath.polyOfMask acc) *
            AdjoinRoot.mk (CompilerMath.irredPoly q) (CompilerMath.polyOfMask x) +
          AdjoinRoot.mk (CompilerMath.irredPoly q) (CompilerMath.polyOfMask (a k)) := by
        rw [show acc' = CompilerMath.polyXorMask rem (a k) from rfl,
          CompilerMath.polyOfMask_xor, map_add,
          show rem = CompilerMath.polyModMask prod (CompilerMath.minIrredMask q) from rfl,
          mk_polyOfMask_mod_irred hq prod,
          show prod = CompilerMath.polyMulMask acc x from rfl,
          CompilerMath.polyOfMask_mul, map_mul]
      rw [hacc'_mk, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring

lemma kfHornerAux_eq_kfPolyEvalMask {q : ℕ} (hq : q ≠ 0) {m : ℕ}
    (c : Fin m → ℕ) (hc : ∀ j : Fin m, c j < 2 ^ q) {x : ℕ} (hx : x < 2 ^ q) :
    kfHornerAux (CompilerMath.minIrredMask q) x (fun j => if h : j < m then c ⟨j, h⟩ else 0) m 0 =
      CompilerMath.kfPolyEvalMask q m c x := by
  haveI : Fact (Irreducible (CompilerMath.irredPoly q)) := ⟨CompilerMath.irredPoly_irreducible hq⟩
  letI : Fintype (CompilerMath.KF q hq) := CompilerMath.kfFintype hq
  letI : DecidableEq (CompilerMath.KF q hq) := CompilerMath.kfDecidableEq hq
  set a : ℕ → ℕ := fun j => if h : j < m then c ⟨j, h⟩ else 0
  have ha : ∀ j < m, a j < 2 ^ q := fun j hj => by simp only [a, dif_pos hj]; exact hc ⟨j, hj⟩
  have h0lt : (0 : ℕ) < 2 ^ q := by positivity
  obtain ⟨hHlt, hHmk⟩ := kfHornerAux_spec hq x a m 0 h0lt ha
  set H := kfHornerAux (CompilerMath.minIrredMask q) x a m 0
  set E := CompilerMath.kfPolyEvalMask q m c x
  have hElt : E < 2 ^ q := CompilerMath.kfPolyEvalMask_lt hq m c x
  have hphiH : CompilerMath.kfPhi q hq (CompilerMath.bitsOfMask q H) =
      ∑ j : Fin m, AdjoinRoot.mk (CompilerMath.irredPoly q) (CompilerMath.polyOfMask (c j)) *
        (AdjoinRoot.mk (CompilerMath.irredPoly q) (CompilerMath.polyOfMask x)) ^ (j : ℕ) := by
    rw [CompilerMath.kfPhi_bitsOfMask_eq_mk hq hHlt, hHmk, CompilerMath.polyOfMask_zero, map_zero,
      zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [a, j.isLt]
  have hphiE : CompilerMath.kfPhi q hq (CompilerMath.bitsOfMask q E) =
      ∑ j : Fin m, AdjoinRoot.mk (CompilerMath.irredPoly q) (CompilerMath.polyOfMask (c j)) *
        (AdjoinRoot.mk (CompilerMath.irredPoly q) (CompilerMath.polyOfMask x)) ^ (j : ℕ) := by
    have h1 := CompilerMath.kfPhi_polyEvalMask hq m
      (fun j => CompilerMath.bitsOfMask q (c j)) (CompilerMath.bitsOfMask q x)
    have hcm : (fun j => CompilerMath.maskOfBits (CompilerMath.bitsOfMask q (c j))) = c := by
      funext j; exact CompilerMath.maskOfBits_bitsOfMask (hc j)
    rw [hcm, CompilerMath.maskOfBits_bitsOfMask hx] at h1
    rw [h1]
    unfold Walsh.polyEval
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [CompilerMath.kfPhi_bitsOfMask_eq_mk hq (hc j), CompilerMath.kfPhi_bitsOfMask_eq_mk hq hx]
  have hbits : CompilerMath.bitsOfMask q H = CompilerMath.bitsOfMask q E :=
    (CompilerMath.kfPhi q hq).injective (hphiH.trans hphiE.symm)
  calc H = CompilerMath.maskOfBits (CompilerMath.bitsOfMask q H) :=
        (CompilerMath.maskOfBits_bitsOfMask hHlt).symm
    _ = CompilerMath.maskOfBits (CompilerMath.bitsOfMask q E) := by rw [hbits]
    _ = E := CompilerMath.maskOfBits_bitsOfMask hElt

/-! ### Row fast Walsh–Hadamard transform (FWHT) and exact matrix identities -/

lemma add_two_pow_lt_of_bit_zero {q s i : ℕ} (hs : s < q) (hi : i < 2 ^ q)
    (hb : (i / 2 ^ s) % 2 = 0) : i + 2 ^ s < 2 ^ q := by
  have hpow : 2 ^ q = 2 ^ (q - s) * 2 ^ s := by
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt hs)]
  have hqdiv : i / 2 ^ s < 2 ^ (q - s) := by
    rw [hpow] at hi
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have heven : 2 ^ (q - s) = 2 * 2 ^ (q - s - 1) := by
    conv_lhs => rw [show q - s = (q - s - 1) + 1 by omega, pow_succ']
  have hqsucc : i / 2 ^ s + 1 < 2 ^ (q - s) := by omega
  have hmod : i % 2 ^ s < 2 ^ s := Nat.mod_lt i (by positivity)
  have hdecomp : i = (i / 2 ^ s) * 2 ^ s + i % 2 ^ s := by
    have := Nat.div_add_mod i (2 ^ s); linarith
  have hbound : (i / 2 ^ s + 2) * 2 ^ s ≤ 2 ^ (q - s) * 2 ^ s :=
    Nat.mul_le_mul_right _ (by omega)
  rw [hpow]
  nlinarith

lemma two_pow_le_of_bit_one {s i : ℕ} (hb : (i / 2 ^ s) % 2 ≠ 0) : 2 ^ s ≤ i := by
  have hpos : 0 < i / 2 ^ s := Nat.pos_of_ne_zero fun h => hb (by simp [h])
  have h1 : 1 * 2 ^ s ≤ (i / 2 ^ s) * 2 ^ s := Nat.mul_le_mul_right _ hpos
  have h2 : (i / 2 ^ s) * 2 ^ s ≤ i := Nat.div_mul_le_self i (2 ^ s)
  omega

lemma testBit_add_two_pow_of_bit_zero {s i k : ℕ} (hb : (i / 2 ^ s) % 2 = 0) :
    (i + 2 ^ s).testBit k = if k = s then true else i.testBit k := by
  have hpow : 0 < 2 ^ s := by positivity
  by_cases hks : k = s
  · subst hks
    rw [if_pos rfl, Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right i hpow, decide_eq_true_eq]
    omega
  · rw [if_neg hks]
    rcases lt_or_gt_of_ne hks with hlt | hgt
    · have hdvd : 2 ^ (k + 1) ∣ 2 ^ s := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨m, hm⟩ := hdvd
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hm,
        show 2 ^ (k + 1) * m = 2 ^ k * (2 * m) by rw [pow_succ]; ring,
        Nat.add_mul_div_left _ _ (by positivity)]
      simp [Nat.add_mul_mod_self_left]
    · have h2s : 2 ^ k = 2 ^ (k - s) * 2 ^ s := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hgt)]
      have hdiv_eq : (i + 2 ^ s) / 2 ^ k = i / 2 ^ k := by
        rw [h2s, mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_div_right i hpow]
        have hks2 : 2 ^ (k - s) = 2 * 2 ^ (k - s - 1) := by
          conv_lhs => rw [show k - s = (k - s - 1) + 1 by omega, pow_succ']
        rw [hks2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1
        omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]

lemma testBit_sub_two_pow_of_bit_one {s i k : ℕ} (hb : (i / 2 ^ s) % 2 ≠ 0) :
    (i - 2 ^ s).testBit k = if k = s then false else i.testBit k := by
  have hle : 2 ^ s ≤ i := two_pow_le_of_bit_one hb
  set j := i - 2 ^ s
  have hij : j + 2 ^ s = i := Nat.sub_add_cancel hle
  have hjb : (j / 2 ^ s) % 2 = 0 := by
    have h1 : i / 2 ^ s = j / 2 ^ s + 1 := by
      rw [← hij, Nat.add_div_right j (by positivity)]
    omega
  have htb := testBit_add_two_pow_of_bit_zero (k := k) hjb
  rw [hij] at htb
  by_cases hks : k = s
  · subst hks
    rw [if_pos rfl, Nat.testBit_eq_decide_div_mod_eq]
    simp [hjb]
  · rw [if_neg hks] at htb ⊢
    exact htb.symm

/-- Single butterfly stage `s < q` of the left Walsh–Hadamard transform on a `2^q × 2^q` integer
matrix. -/
def fwhtStageFin (q s : ℕ) (hs : s < q) (M : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℤ) :
    Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℤ :=
  Matrix.of fun i j =>
    if hb : (i.val / 2 ^ s) % 2 = 0 then
      M i j + M ⟨i.val + 2 ^ s, add_two_pow_lt_of_bit_zero hs i.isLt hb⟩ j
    else
      M ⟨i.val - 2 ^ s, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ j - M i j

/-- Composition of the first `k ≤ q` butterfly stages of the left Walsh–Hadamard transform. -/
def fwhtStagesFin (q : ℕ) : (k : ℕ) → k ≤ q →
    Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℤ → Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℤ
  | 0, _, M => M
  | k + 1, hk, M => fwhtStageFin q k (Nat.lt_of_succ_le hk) (fwhtStagesFin q k (Nat.le_of_succ_le hk) M)

lemma intMatMaxBits_fwhtStageFin_le (q s : ℕ) (hs : s < q)
    (M : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℤ) :
    intMatMaxBits (fwhtStageFin q s hs M) ≤ intMatMaxBits M + 1 := by
  refine Finset.sup_le fun p _ => ?_
  dsimp only [fwhtStageFin, Matrix.of_apply]
  split_ifs with hb
  · have h1 := int_natAbs_add_size_le (M p.1 p.2)
      (M ⟨p.1.val + 2 ^ s, add_two_pow_lt_of_bit_zero hs p.1.isLt hb⟩ p.2)
    have h2 := natAbs_size_le_intMatMaxBits M p.1 p.2
    have h3 := natAbs_size_le_intMatMaxBits M
      ⟨p.1.val + 2 ^ s, add_two_pow_lt_of_bit_zero hs p.1.isLt hb⟩ p.2
    omega
  · have h1 := int_natAbs_sub_size_le
      (M ⟨p.1.val - 2 ^ s, lt_of_le_of_lt (Nat.sub_le _ _) p.1.isLt⟩ p.2) (M p.1 p.2)
    have h2 := natAbs_size_le_intMatMaxBits M
      ⟨p.1.val - 2 ^ s, lt_of_le_of_lt (Nat.sub_le _ _) p.1.isLt⟩ p.2
    have h3 := natAbs_size_le_intMatMaxBits M p.1 p.2
    omega

lemma intMatMaxBits_fwhtStagesFin_le (q : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ q) (M : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℤ),
      intMatMaxBits (fwhtStagesFin q k hk M) ≤ intMatMaxBits M + k
  | 0, _, _ => by simp [fwhtStagesFin]
  | k + 1, hk, M => by
      have h1 := intMatMaxBits_fwhtStageFin_le q k (Nat.lt_of_succ_le hk)
        (fwhtStagesFin q k (Nat.le_of_succ_le hk) M)
      have h2 := intMatMaxBits_fwhtStagesFin_le q k (Nat.le_of_succ_le hk) M
      exact le_trans h1 (by omega)

/-- Integer Walsh–Hadamard matrix indexed by `Fin (2 ^ q)`. -/
def walshWIntFin (q : ℕ) : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℤ :=
  Matrix.of fun i j => CompilerMath.walshWInt q (finBitsEquiv q i) (finBitsEquiv q j)

private lemma zmod2_sgn_mul (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℤ) else -1) =
      (if a = 0 then (1 : ℤ) else -1) * (if b = 0 then (1 : ℤ) else -1) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fwhtStagesFin_apply (q : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ q) (M : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℤ) (i j : Fin (2 ^ q)),
      fwhtStagesFin q k hk M i j =
        ∑ z : Fin (2 ^ q),
          if (∀ b : Fin q, k ≤ b.val → (finBitsEquiv q z) b = (finBitsEquiv q i) b) then
            (if (∑ b : Fin q, if b.val < k then
                bv ((finBitsEquiv q i) b) * bv ((finBitsEquiv q z) b) else 0) = 0 then
              (1 : ℤ) else -1) * M z j
          else 0
  | 0, _, M, i, j => by
      simp only [fwhtStagesFin, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, one_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro z _ hzi
        rw [if_neg]
        intro hall
        apply hzi
        apply (finBitsEquiv q).injective
        funext b
        exact hall b (Nat.zero_le _)
      · intro hi; exact absurd (Finset.mem_univ i) hi
  | k + 1, hk, M, i, j => by
      have hklt : k < q := Nat.lt_of_succ_le hk
      have hk0 : k ≤ q := Nat.le_of_succ_le hk
      set kf : Fin q := ⟨k, hklt⟩
      set A := fwhtStagesFin q k hk0 M
      have hA := fwhtStagesFin_apply q k hk0 M
      have hphase : ∀ (x z : Fin (2 ^ q)),
          (∑ b : Fin q, if b.val < k + 1 then
              bv ((finBitsEquiv q x) b) * bv ((finBitsEquiv q z) b) else 0) =
          (∑ b : Fin q, if b.val < k then
              bv ((finBitsEquiv q x) b) * bv ((finBitsEquiv q z) b) else 0) +
            bv ((finBitsEquiv q x) kf) * bv ((finBitsEquiv q z) kf) := by
        intro x z
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kf)]
        have hkf : (if kf.val < k + 1 then
            bv ((finBitsEquiv q x) kf) * bv ((finBitsEquiv q z) kf) else 0) =
            bv ((finBitsEquiv q x) kf) * bv ((finBitsEquiv q z) kf) := by simp [kf]
        rw [hkf, add_comm]
        congr 1
        rw [← Finset.add_sum_erase (Finset.univ) (fun b : Fin q => if b.val < k then
            bv ((finBitsEquiv q x) b) * bv ((finBitsEquiv q z) b) else 0) (Finset.mem_univ kf)]
        have hkf0 : (if kf.val < k then
            bv ((finBitsEquiv q x) kf) * bv ((finBitsEquiv q z) kf) else 0) = 0 := by simp [kf]
        rw [hkf0, zero_add]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hne : b.val ≠ k := fun heq => (Finset.mem_erase.1 hb).1 (Fin.ext heq)
        have hiff : b.val < k + 1 ↔ b.val < k := by omega
        simp [hiff]
      change fwhtStageFin q k hklt A i j = _
      unfold fwhtStageFin
      rw [Matrix.of_apply]
      by_cases hb : (i.val / 2 ^ k) % 2 = 0
      · rw [dif_pos hb]
        set i' : Fin (2 ^ q) := ⟨i.val + 2 ^ k, add_two_pow_lt_of_bit_zero hklt i.isLt hb⟩
        have hib : (finBitsEquiv q i) kf = false := by
          simp [finBitsEquiv, Graded.binEnc, kf, Nat.testBit_eq_decide_div_mod_eq, hb]
        have hi'b : ∀ b : Fin q, (finBitsEquiv q i') b =
            if b = kf then true else (finBitsEquiv q i) b := by
          intro b
          have h := testBit_add_two_pow_of_bit_zero (k := b.val) hb
          change (i.val + 2 ^ k).testBit b.val = if b = kf then true else i.val.testBit b.val
          by_cases hbk : b.val = k
          · have hbf : b = kf := Fin.ext hbk
            rw [if_pos hbf, h, if_pos hbk]
          · have hbf : b ≠ kf := fun heq => hbk (congrArg Fin.val heq)
            rw [if_neg hbf, h, if_neg hbk]
        dsimp only [A]
        rw [hA i j, hA i' j, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hall : ∀ b : Fin q, k + 1 ≤ b.val → (finBitsEquiv q z) b = (finBitsEquiv q i) b
        · rw [if_pos hall]
          have hph := hphase i z
          rw [hib] at hph
          have hbv0 : bv false = 0 := rfl
          rw [hbv0, zero_mul, add_zero] at hph
          have hph' : (∑ b : Fin q, if b.val < k then
              bv ((finBitsEquiv q i') b) * bv ((finBitsEquiv q z) b) else 0) =
              ∑ b : Fin q, if b.val < k then
                bv ((finBitsEquiv q i) b) * bv ((finBitsEquiv q z) b) else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hbk : b.val < k
            · have hne : b ≠ kf := fun heq => by
                have hv := congrArg Fin.val heq; simp only [kf] at hv; omega
              rw [if_pos hbk, if_pos hbk, hi'b b, if_neg hne]
            · simp [hbk]
          cases hzk : (finBitsEquiv q z) kf
          · have h1 : ∀ b : Fin q, k ≤ b.val → (finBitsEquiv q z) b = (finBitsEquiv q i) b := by
              intro b hkb
              by_cases hbk : b.val = k
              · have : b = kf := Fin.ext hbk; rw [this, hzk, hib]
              · exact hall b (by omega)
            have h2 : ¬ ∀ b : Fin q, k ≤ b.val → (finBitsEquiv q z) b = (finBitsEquiv q i') b := by
              intro h
              have := h kf le_rfl
              rw [hzk, hi'b kf, if_pos rfl] at this
              cases this
            rw [if_pos h1, if_neg h2, add_zero, hph]
          · have h1 : ¬ ∀ b : Fin q, k ≤ b.val → (finBitsEquiv q z) b = (finBitsEquiv q i) b := by
              intro h
              have := h kf le_rfl
              rw [hzk, hib] at this
              cases this
            have h2 : ∀ b : Fin q, k ≤ b.val → (finBitsEquiv q z) b = (finBitsEquiv q i') b := by
              intro b hkb
              by_cases hbk : b.val = k
              · have : b = kf := Fin.ext hbk; rw [this, hzk, hi'b kf, if_pos rfl]
              · have hne : b ≠ kf := fun heq => hbk (congrArg Fin.val heq)
                rw [hi'b b, if_neg hne]; exact hall b (by omega)
            rw [if_neg h1, if_pos h2, zero_add, hph', hph]
        · rw [if_neg hall]
          have h1 : ¬ ∀ b : Fin q, k ≤ b.val → (finBitsEquiv q z) b = (finBitsEquiv q i) b :=
            fun h => hall fun b hkb => h b (by omega)
          have h2 : ¬ ∀ b : Fin q, k ≤ b.val → (finBitsEquiv q z) b = (finBitsEquiv q i') b := by
            intro h
            apply hall
            intro b hkb
            have hne : b ≠ kf := fun heq => by
              have hv := congrArg Fin.val heq; simp only [kf] at hv; omega
            have := h b (by omega)
            rwa [hi'b b, if_neg hne] at this
          rw [if_neg h1, if_neg h2, add_zero]
      · rw [dif_neg hb]
        set i' : Fin (2 ^ q) := ⟨i.val - 2 ^ k, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        have hib : (finBitsEquiv q i) kf = true := by
          change i.val.testBit k = true
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
          omega
        have hi'b : ∀ b : Fin q, (finBitsEquiv q i') b =
            if b = kf then false else (finBitsEquiv q i) b := by
          intro b
          have h := testBit_sub_two_pow_of_bit_one (k := b.val) hb
          change (i.val - 2 ^ k).testBit b.val = if b = kf then false else i.val.testBit b.val
          by_cases hbk : b.val = k
          · have hbf : b = kf := Fin.ext hbk
            rw [if_pos hbf, h, if_pos hbk]
          · have hbf : b ≠ kf := fun heq => hbk (congrArg Fin.val heq)
            rw [if_neg hbf, h, if_neg hbk]
        dsimp only [A]
        rw [hA i' j, hA i j, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hall : ∀ b : Fin q, k + 1 ≤ b.val → (finBitsEquiv q z) b = (finBitsEquiv q i) b
        · rw [if_pos hall]
          have hph := hphase i z
          have hph' : (∑ b : Fin q, if b.val < k then
              bv ((finBitsEquiv q i') b) * bv ((finBitsEquiv q z) b) else 0) =
              ∑ b : Fin q, if b.val < k then
                bv ((finBitsEquiv q i) b) * bv ((finBitsEquiv q z) b) else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hbk : b.val < k
            · have hne : b ≠ kf := fun heq => by
                have hv := congrArg Fin.val heq; simp only [kf] at hv; omega
              rw [if_pos hbk, if_pos hbk, hi'b b, if_neg hne]
            · simp [hbk]
          cases hzk : (finBitsEquiv q z) kf
          · have h1 : ∀ b : Fin q, k ≤ b.val → (finBitsEquiv q z) b = (finBitsEquiv q i') b := by
              intro b hkb
              by_cases hbk : b.val = k
              · have : b = kf := Fin.ext hbk; rw [this, hzk, hi'b kf, if_pos rfl]
              · have hne : b ≠ kf := fun heq => hbk (congrArg Fin.val heq)
                rw [hi'b b, if_neg hne]; exact hall b (by omega)
            have h2 : ¬ ∀ b : Fin q, k ≤ b.val → (finBitsEquiv q z) b = (finBitsEquiv q i) b := by
              intro h
              have := h kf le_rfl
              rw [hzk, hib] at this
              cases this
            have hbv0 : bv false = 0 := rfl
            rw [if_pos h1, if_neg h2, sub_zero, hph', hph, hzk, hbv0, mul_zero, add_zero]
          · have h1 : ¬ ∀ b : Fin q, k ≤ b.val → (finBitsEquiv q z) b = (finBitsEquiv q i') b := by
              intro h
              have := h kf le_rfl
              rw [hzk, hi'b kf, if_pos rfl] at this
              cases this
            have h2 : ∀ b : Fin q, k ≤ b.val → (finBitsEquiv q z) b = (finBitsEquiv q i) b := by
              intro b hkb
              by_cases hbk : b.val = k
              · have : b = kf := Fin.ext hbk; rw [this, hzk, hib]
              · exact hall b (by omega)
            have hbv1 : bv true = 1 := rfl
            rw [if_neg h1, if_pos h2, zero_sub, hph, hib, hzk, hbv1, one_mul, zmod2_sgn_mul]
            have h10 : (if (1 : ZMod 2) = 0 then (1 : ℤ) else -1) = -1 := by decide
            rw [h10]
            ring
        · rw [if_neg hall]
          have h1 : ¬ ∀ b : Fin q, k ≤ b.val → (finBitsEquiv q z) b = (finBitsEquiv q i') b := by
            intro h
            apply hall
            intro b hkb
            have hne : b ≠ kf := fun heq => by
              have hv := congrArg Fin.val heq; simp only [kf] at hv; omega
            have := h b (by omega)
            rwa [hi'b b, if_neg hne] at this
          have h2 : ¬ ∀ b : Fin q, k ≤ b.val → (finBitsEquiv q z) b = (finBitsEquiv q i) b :=
            fun h => hall fun b hkb => h b (by omega)
          rw [if_neg h1, if_neg h2, sub_self]

theorem fwhtStagesFin_full (q : ℕ) (M : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℤ) :
    fwhtStagesFin q q le_rfl M = walshWIntFin q * M := by
  ext i j
  rw [fwhtStagesFin_apply q q le_rfl M i j, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hvac : ∀ b : Fin q, q ≤ b.val → (finBitsEquiv q z) b = (finBitsEquiv q i) b :=
    fun b hb => absurd b.isLt (not_lt.mpr hb)
  rw [if_pos hvac]
  have hsum : (∑ b : Fin q, if b.val < q then
      bv ((finBitsEquiv q i) b) * bv ((finBitsEquiv q z) b) else 0) =
      zdot (finBitsEquiv q i) (finBitsEquiv q z) := by
    unfold zdot
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [if_pos b.isLt]
  rw [hsum]
  rfl

/-- Diagonal sign vector of one layer indexed by `Fin (2 ^ q)`. -/
def polySignVec (q : ℕ) {m : ℕ} (c : Fin m → ℕ) : Fin (2 ^ q) → ℤ :=
  fun i => if (CompilerMath.kfPolyEvalMask q m c i.val).testBit 0 then -1 else 1

lemma polySignVec_pm_one (q : ℕ) {m : ℕ} (c : Fin m → ℕ) (i : Fin (2 ^ q)) :
    polySignVec q c i = 1 ∨ polySignVec q c i = -1 := by
  unfold polySignVec
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Left multiplication of an integer matrix by a diagonal vector `s`. -/
def diagMulMat {N : ℕ} (s : Fin N → ℤ) (M : Matrix (Fin N) (Fin N) ℤ) :
    Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j => s i * M i j

lemma intMatMaxBits_diag_pm_one {N : ℕ} (s : Fin N → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    intMatMaxBits (Matrix.diagonal s) ≤ 1 := by
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq]
    rcases hs i with h1 | h1 <;> rw [h1] <;> decide
  · rw [Matrix.diagonal_apply_ne _ h]
    decide

lemma intMatMaxBits_diagMulMat_pm_one {N : ℕ} (s : Fin N → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (M : Matrix (Fin N) (Fin N) ℤ) :
    intMatMaxBits (diagMulMat s M) ≤ intMatMaxBits M := by
  refine Finset.sup_le fun p _ => ?_
  dsimp only [diagMulMat, Matrix.of_apply]
  have habs : (s p.1 * M p.1 p.2).natAbs = (M p.1 p.2).natAbs := by
    rcases hs p.1 with h1 | h1 <;> simp [h1]
  rw [habs]
  exact natAbs_size_le_intMatMaxBits M p.1 p.2

/-- Integer word matrix `CompilerMath.polyWordWInt` reindexed onto `Fin (2 ^ q)`. -/
def polyWordWIntFin (q : ℕ) {m : ℕ} (N : ℕ) (a : Fin (N + 1) → Fin m → Bits (Fin q)) :
    Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℤ :=
  Matrix.of fun i j =>
    CompilerMath.polyWordWInt q N a (finBitsEquiv q i) (finBitsEquiv q j)

lemma polyWordWIntFin_zero (q : ℕ) {m : ℕ} (a : Fin 1 → Fin m → Bits (Fin q)) :
    polyWordWIntFin q 0 a =
      Matrix.diagonal (polySignVec q (fun j => CompilerMath.maskOfBits (a 0 j))) := by
  ext i j
  simp only [polyWordWIntFin, Matrix.of_apply, CompilerMath.polyWordWInt,
    CompilerMath.polySignIntMat, polySignVec]
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, maskOfBits_finBitsEquiv]
    rfl
  · have h' : finBitsEquiv q i ≠ finBitsEquiv q j := fun heq => h ((finBitsEquiv q).injective heq)
    rw [Matrix.diagonal_apply_ne _ h', Matrix.diagonal_apply_ne _ h]

lemma polyWordWIntFin_succ (q : ℕ) {m : ℕ} (N : ℕ)
    (a : Fin (N + 2) → Fin m → Bits (Fin q)) :
    polyWordWIntFin q (N + 1) a =
      diagMulMat (polySignVec q (fun j => CompilerMath.maskOfBits (a (Fin.last (N + 1)) j)))
        (walshWIntFin q * polyWordWIntFin q N (Fin.init a)) := by
  ext i j
  simp only [polyWordWIntFin, diagMulMat, Matrix.of_apply, CompilerMath.polyWordWInt]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (finBitsEquiv q i)]
  · simp only [CompilerMath.polySignIntMat, polySignVec]
    rw [Matrix.diagonal_apply_eq, maskOfBits_finBitsEquiv, Matrix.mul_apply]
    have hsum : (∑ x : Bits (Fin q),
        CompilerMath.walshWInt q (finBitsEquiv q i) x *
          CompilerMath.polyWordWInt q N (Fin.init a) x (finBitsEquiv q j)) =
      ∑ k : Fin (2 ^ q),
        walshWIntFin q i k * polyWordWIntFin q N (Fin.init a) k j := by
      symm
      exact Fintype.sum_equiv (finBitsEquiv q) _ _ (fun _ => rfl)
    rw [hsum]
    rfl
  · intro x _ hx
    simp only [CompilerMath.polySignIntMat]
    rw [Matrix.diagonal_apply_ne _ hx.symm, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ _) hi

lemma intMatMaxBits_polyWordWIntFin_le (q : ℕ) {m : ℕ} :
    ∀ (N : ℕ) (a : Fin (N + 1) → Fin m → Bits (Fin q)),
      intMatMaxBits (polyWordWIntFin q N a) ≤ 1 + N * q
  | 0, a => by
      rw [polyWordWIntFin_zero]
      simpa using intMatMaxBits_diag_pm_one _ (polySignVec_pm_one q _)
  | N + 1, a => by
      rw [polyWordWIntFin_succ, ← fwhtStagesFin_full]
      have h1 := intMatMaxBits_diagMulMat_pm_one
        (polySignVec q (fun j => CompilerMath.maskOfBits (a (Fin.last (N + 1)) j)))
        (polySignVec_pm_one q _)
        (fwhtStagesFin q q le_rfl (polyWordWIntFin q N (Fin.init a)))
      have h2 := intMatMaxBits_fwhtStagesFin_le q q le_rfl (polyWordWIntFin q N (Fin.init a))
      have h3 := intMatMaxBits_polyWordWIntFin_le q N (Fin.init a)
      have hmul : (N + 1) * q = N * q + q := by ring
      omega

/-- Integer matrix `CompilerMath.polyWalshIntMat` reindexed onto `Fin (2 ^ q)`. -/
def polyWalshIntMatFin (q t : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) :
    Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℤ :=
  polyWordWIntFin q (8 * t) (fun ℓ j b => ω (Walsh.seedIdx ℓ j b))

/-- Exact `DyadicMat (2 ^ q)` representing `CompilerMath.polyWalshWord q hq t ω`, with
denominator exponent `4 * t * q` and zero imaginary part. -/
def polyWalshDyadicMat (q t : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) :
    DyadicMat (2 ^ q) :=
  fun i j => ⟨polyWalshIntMatFin q t ω i j, 0, 4 * t * q⟩

theorem polyWalshDyadicMat_toOpFin {q : ℕ} (hq : q ≠ 0) (t : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) :
    (polyWalshDyadicMat q t ω).toOpFin q = CompilerMath.polyWalshWord q hq t ω := by
  ext x y
  rw [CompilerMath.polyWalshWord_eq_smul_intMat hq t ω]
  simp only [DyadicMat.toOpFin, DyadicMat.toMat, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.of_apply, polyWalshDyadicMat, DyadicC.toComplex, polyWalshIntMatFin, polyWordWIntFin,
    CompilerMath.polyWalshIntMat, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Equiv.apply_symm_apply]
  push_cast
  ring

theorem polyWalshDyadicMat_abs_le {q : ℕ} (hq : q ≠ 0) (t : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) (i j : Fin (2 ^ q)) :
    |(polyWalshDyadicMat q t ω i j).re| ≤ (2 : ℤ) ^ (4 * t * q) :=
  CompilerMath.polyWalshIntMat_abs_le hq t ω (finBitsEquiv q i) (finBitsEquiv q j)

theorem polyWalshDyadicMat_e (q t : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) (i j : Fin (2 ^ q)) :
    (polyWalshDyadicMat q t ω i j).e = 4 * t * q := rfl

theorem polyWalshDyadicMat_im (q t : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) (i j : Fin (2 ^ q)) :
    (polyWalshDyadicMat q t ω i j).im = 0 := rfl

theorem polyWalshDyadicMat_maxBitLen_le {q : ℕ} (hq : q ≠ 0) (t : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) :
    (polyWalshDyadicMat q t ω).maxBitLen ≤ 4 * t * q + 2 := by
  unfold DyadicMat.maxBitLen
  refine Finset.sup_le fun p _ => ?_
  unfold DyadicC.coordBitLen
  have habs := polyWalshDyadicMat_abs_le hq t ω p.1 p.2
  have hna : (polyWalshDyadicMat q t ω p.1 p.2).re.natAbs ≤ 2 ^ (4 * t * q) := by
    have : ((polyWalshDyadicMat q t ω p.1 p.2).re.natAbs : ℤ) ≤ (2 : ℤ) ^ (4 * t * q) := by
      rw [← Int.abs_eq_natAbs]; exact habs
    exact_mod_cast this
  have hre : (polyWalshDyadicMat q t ω p.1 p.2).re.natAbs.size ≤ 4 * t * q + 1 := by
    refine le_trans (nat_size_mono hna) ?_
    rw [nat_size_two_pow]
  have him : (polyWalshDyadicMat q t ω p.1 p.2).im = 0 := rfl
  have he : (polyWalshDyadicMat q t ω p.1 p.2).e = 4 * t * q := rfl
  rw [him, he]
  simp only [Int.natAbs_zero, Nat.size_zero, zero_add]
  omega

/-! ### Section 3: Trial-division irreducibility test and `progFindIrredMask` -/

/-- Trial-division irreducibility check testing whether no `d ∈ [2, limD)` divides `m` in `𝔽₂[X]`.
Uses 17 scratch registers `[base, base + 17)`. -/
def progTrialDivIrred (mReg limDReg dst base : ℕ) : DetProg :=
  let rM := base
  let rLim := base + 1
  let rD := base + 2
  let rOk := base + 3
  let rRem := base + 4
  let sub := base + 5
  .assign rM (.var mReg) ;;
  .assign rLim (.var limDReg) ;;
  .assign rD (.const 2) ;;
  .assign rOk (.const 1) ;;
  .while (.mul (.var rOk) (eLt (.var rD) (.var rLim))) (
    progPolyModMask rM rD rRem sub ;;
    .ite (.eq (.var rRem) (.const 0))
      (.assign rOk (.const 0))
      (.assign rD (.add (.var rD) (.const 1)))
  ) ;;
  .assign dst (.var rOk)

lemma progTrialDivIrred_mods (mReg limDReg dst base : ℕ) :
    ∀ r ∈ (progTrialDivIrred mReg limDReg dst base).mods, r = dst ∨ InBlock r base 17 := by
  intro r hr
  simp only [progTrialDivIrred, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | (hmod | (rfl | rfl)) | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progPolyModMask_mods base (base + 2) (base + 4) (base + 5) r hmod with rfl | ⟨h1, h2⟩ <;>
      exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Bit-cost upper bound for `progTrialDivIrred`. -/
def costTrialDivIrred (m limD : ℕ) : ℕ :=
  800 * (limD + 1) * (max m.size limD.size + 4) ^ 3

theorem progTrialDivIrred_spec (mReg limDReg dst base m limD : ℕ)
    (hlimReg : OutBlock limDReg base 17) :
    DetSpec (progTrialDivIrred mReg limDReg dst base)
      (fun env => env mReg = valOfNat m ∧ env limDReg = valOfNat limD)
      (fun _ env' => env' dst = valOfBool (noDivisor m limD))
      (fun _ => costTrialDivIrred m limD) := by
  unfold progTrialDivIrred
  set rM := base
  set rLim := base + 1
  set rD := base + 2
  set rOk := base + 3
  set rRem := base + 4
  set sub := base + 5
  set S := max m.size limD.size + 4
  have hS4 : 4 ≤ S := by omega
  have hlim_ne : limDReg ≠ rM := outBlock_ne_inBlock hlimReg ⟨by omega, by omega⟩
  set cond : Expr := .mul (.var rOk) (eLt (.var rD) (.var rLim))
  set Inv : (ℕ → Val) → Prop := fun env =>
    ∃ (d : ℕ) (ok : Bool),
      2 ≤ d ∧ d ≤ max 2 limD ∧
      env rM = valOfNat m ∧ env rLim = valOfNat limD ∧
      env rD = valOfNat d ∧ env rOk = valOfBool ok ∧
      (ok = true → ∀ j, 2 ≤ j → j < d → CompilerMath.polyModMask m j ≠ 0) ∧
      (ok = false → ∃ j, 2 ≤ j ∧ j < limD ∧ CompilerMath.polyModMask m j = 0)
  set V : (ℕ → Val) → ℕ := fun env =>
    if env rOk = valOfBool true then
      match natOfVal (env rD) with
      | some d => limD - d
      | none => 0
    else 0
  have hGuardEval : ∀ env d ok, d ≤ max 2 limD →
      env rLim = valOfNat limD → env rD = valOfNat d → env rOk = valOfBool ok →
      (evalExpr env cond).1 = .int (if ok && decide (d < limD) then 1 else 0) ∧
      (evalExpr env cond).2 ≤ 20 * S := by
    intro env d ok hd hLim hD hOk
    have h1s : (1 : ℕ).size = 1 := nat_size_one
    have hds : d.size ≤ max 2 limD.size := by
      have h1 := nat_size_mono hd
      rcases le_total 2 limD with h2 | h2
      · rw [max_eq_right h2] at h1; exact le_trans h1 (le_max_right _ _)
      · rw [max_eq_left h2] at h1; rw [nat_size_two] at h1; exact le_trans h1 (le_max_left _ _)
    have hd1s : (d + 1).size ≤ S := by
      have := nat_size_succ_le d; omega
    have hok_bl : (valOfBool ok).bitLen ≤ 3 := bitLen_valOfBool_le ok
    have hlt_iff : ((d : ℤ) + 1 ≤ (limD : ℤ)) ↔ d < limD := by omega
    simp only [cond, eLt, evalExpr, hOk, hD, hLim, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
      Int.natAbs_one, int_natAbs_natCast_add_one, h1s]
    constructor
    · cases ok
      · simp [valOfBool]; split_ifs <;> rfl
      · simp only [valOfBool, ↓reduceIte, Bool.true_and]
        by_cases hlt : d < limD
        · rw [if_pos (hlt_iff.2 hlt), decide_eq_true hlt]; simp
        · rw [if_neg (fun h => hlt (hlt_iff.1 h)), decide_eq_false hlt]; simp
    · cases ok
      · simp only [valOfBool, Bool.false_eq_true, ↓reduceIte, Val.bitLen_int, Int.natAbs_zero,
          Nat.size_zero, zero_add]
        split_ifs <;> simp [h1s] <;> omega
      · simp only [valOfBool, ↓reduceIte, Val.bitLen_int, Int.natAbs_one, h1s]
        split_ifs <;> simp [h1s] <;> omega
  have hBody : DetSpec
      (progPolyModMask rM rD rRem sub ;;
        .ite (.eq (.var rRem) (.const 0))
          (.assign rOk (.const 0))
          (.assign rD (.add (.var rD) (.const 1))))
      (fun env => Inv env ∧ (evalExpr env cond).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => 750 * S ^ 3) := by
    intro env ⟨⟨d, ok, hd2, hdmax, hM, hLim, hD, hOk, hT, hF⟩, hct⟩
    obtain ⟨hge, _⟩ := hGuardEval env d ok hdmax hLim hD hOk
    rw [hge] at hct
    have hokT : ok = true := by
      cases ok
      · simp at hct
      · rfl
    subst hokT
    have hdlt : d < limD := by
      by_contra hnl
      simp [hnl] at hct
    have hModSpec := progPolyModMask_spec rM rD rRem sub m d (Or.inl (by omega))
    have hds : d.size ≤ limD.size := nat_size_mono (le_of_lt hdlt)
    have hModCost : costPolyModMask m d ≤ 700 * S ^ 3 := by
      unfold costPolyModMask
      have h1 : m.size + 1 ≤ S := by omega
      have h2 : d.size + 4 ≤ S := by omega
      have h3 : m.size ≤ S := by omega
      have h4 : (d.size + 4) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left h2 2
      have h5 : S ^ 2 ≤ S ^ 3 := by
        calc S ^ 2 = S ^ 2 * 1 := (mul_one _).symm
          _ ≤ S ^ 2 * S := Nat.mul_le_mul_left _ (by omega)
          _ = S ^ 3 := by ring
      have h6 : (m.size + 1) * (m.size + (d.size + 4) ^ 2) ≤ S * (S + S ^ 2) :=
        Nat.mul_le_mul h1 (Nat.add_le_add h3 h4)
      have h7 : S * (S + S ^ 2) = S ^ 2 + S ^ 3 := by ring
      nlinarith
    have hRemLt : CompilerMath.polyModMask m d < d := polyModMask_lt_self_of_pos (by omega)
    have hRemS : (CompilerMath.polyModMask m d).size ≤ S :=
      le_trans (nat_size_mono (le_of_lt hRemLt)) (by omega)
    set r := CompilerMath.polyModMask m d
    have hStep1 : DetSpec (progPolyModMask rM rD rRem sub)
        (fun e => e rM = valOfNat m ∧ e rLim = valOfNat limD ∧
          e rD = valOfNat d ∧ e rOk = valOfBool true)
        (fun _ e' => e' rM = valOfNat m ∧ e' rLim = valOfNat limD ∧
          e' rD = valOfNat d ∧ e' rOk = valOfBool true ∧ e' rRem = valOfNat r)
        (fun _ => 700 * S ^ 3) := by
      refine detSpec_weaken (B' := fun _ => 700 * S ^ 3) hModSpec
        (fun e hP => ⟨hP.1, hP.2.2.1⟩) ?_ (fun _ _ => hModCost)
      intro e e' ⟨heM, heLim, heD, heOk⟩ hp hfr
      have hno : ∀ x, x < sub → x ≠ rRem → x ∉ (progPolyModMask rM rD rRem sub).mods := by
        intro x hx1 hx2 hm
        rcases progPolyModMask_mods rM rD rRem sub x hm with rfl | ⟨ha, _⟩ <;> omega
      exact ⟨by rw [hfr rM (hno _ (by omega) (by omega))]; exact heM,
        by rw [hfr rLim (hno _ (by omega) (by omega))]; exact heLim,
        by rw [hfr rD (hno _ (by omega) (by omega))]; exact heD,
        by rw [hfr rOk (hno _ (by omega) (by omega))]; exact heOk, hp⟩
    have hEqEval : ∀ e, e rRem = valOfNat r →
        (evalExpr e (.eq (.var rRem) (.const 0))).1 = .int (if r = 0 then 1 else 0) ∧
        (evalExpr e (.eq (.var rRem) (.const 0))).2 ≤ 4 * S := by
      intro e hR
      simp only [evalExpr, hR, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_zero,
        Nat.size_zero, zero_add]
      constructor
      · by_cases hr0 : r = 0
        · rw [hr0]; simp
        · have hne : Val.int (r : ℤ) ≠ Val.int 0 := fun h => hr0 (Int.ofNat.inj (Val.int.inj h))
          rw [if_neg hne, if_neg hr0]
      · omega
    have hStep2 : DetSpec
        (.ite (.eq (.var rRem) (.const 0))
          (.assign rOk (.const 0))
          (.assign rD (.add (.var rD) (.const 1))))
        (fun e => e rM = valOfNat m ∧ e rLim = valOfNat limD ∧
          e rD = valOfNat d ∧ e rOk = valOfBool true ∧ e rRem = valOfNat r)
        (fun _ e' => Inv e' ∧ V e' < V env)
        (fun _ => 4 * S + max 2 (4 * S)) := by
      refine detSpec_ite_const (Bg := 4 * S) (fun e hP => (hEqEval e hP.2.2.2.2).2) ?_ ?_
      · refine detSpec_weaken (detSpec_assign_const rOk (.const 0) _ (fun _ => valOfBool false) 2
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨heM, heLim, heD, _, heR⟩, hrt⟩ he' _
        obtain ⟨heq, _⟩ := hEqEval e heR
        rw [heq] at hrt
        have hr0 : r = 0 := by by_contra hne; simp [hne] at hrt
        refine ⟨⟨d, false, hd2, hdmax,
          by rw [he', envSet_ne _ (by omega)]; exact heM,
          by rw [he', envSet_ne _ (by omega)]; exact heLim,
          by rw [he', envSet_ne _ (by omega)]; exact heD,
          by rw [he', envSet_self],
          fun h => Bool.noConfusion h, fun _ => ⟨d, hd2, hdlt, hr0⟩⟩, ?_⟩
        simp only [V, he', envSet_self, hOk, hD, natOfVal_valOfNat, ↓reduceIte]
        have hfb : valOfBool false ≠ valOfBool true := fun h => by cases valOfBool_inj h
        rw [if_neg hfb]; omega
      · refine detSpec_weaken (detSpec_assign_const rD (.add (.var rD) (.const 1)) _
          (fun _ => valOfNat (d + 1)) (4 * S)
          (fun e hP => by simp [evalExpr, hP.1.2.2.1, valOfNat])
          (fun e hP => by
            have h1s : (1 : ℕ).size = 1 := nat_size_one
            simp only [evalExpr, hP.1.2.2.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
              Int.natAbs_one, h1s]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨heM, heLim, heD, heOk, heR⟩, hrf⟩ he' _
        obtain ⟨heq, _⟩ := hEqEval e heR
        rw [heq] at hrf
        have hr0 : r ≠ 0 := by intro h; simp [h] at hrf
        refine ⟨⟨d + 1, true, by omega, by omega,
          by rw [he', envSet_ne _ (by omega)]; exact heM,
          by rw [he', envSet_ne _ (by omega)]; exact heLim,
          by rw [he', envSet_self],
          by rw [he', envSet_ne _ (by omega)]; exact heOk,
          fun _ j hj1 hj2 => by
            by_cases hjd : j = d
            · subst hjd; exact hr0
            · exact hT rfl j hj1 (by omega),
          fun h => by cases h⟩, ?_⟩
        simp only [V, he', envSet_ne _ (by omega : rOk ≠ rD), heOk, envSet_self, hOk, hD,
          natOfVal_valOfNat, ↓reduceIte]
        omega
    have hSeq := detSpec_seq_const hStep1 hStep2
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    exact detSpec_weaken (B' := fun _ => 750 * S ^ 3) hSeq (fun _ h => h) (fun _ _ _ hp _ => hp)
      (fun _ _ => by
        rw [max_eq_right (by omega : 2 ≤ 4 * S)]
        have hS3 : S ≤ S ^ 3 := Nat.le_self_pow (by decide) S
        nlinarith) env ⟨hM, hLim, hD, hOk⟩
  have hWhile := detSpec_while_const cond _ Inv V limD (750 * S ^ 3) (20 * S)
    (fun env ⟨d, ok, _, _, _, _, hD, hOk, _, _⟩ => by
      simp only [V, hOk, hD, natOfVal_valOfNat]
      split_ifs <;> omega)
    hBody
    (fun env ⟨d, ok, _, hdmax, _, hLim, hD, hOk, _, _⟩ _ => (hGuardEval env d ok hdmax hLim hD hOk).2)
    (fun env ⟨d, ok, _, hdmax, _, hLim, hD, hOk, _, _⟩ _ => (hGuardEval env d ok hdmax hLim hD hOk).2)
  have hI1 : DetSpec (.assign rM (.var mReg))
      (fun env => env mReg = valOfNat m ∧ env limDReg = valOfNat limD)
      (fun env env' => env' = envSet env rM (valOfNat m)) (fun _ => S) :=
    detSpec_assign_const rM _ _ (fun _ => valOfNat m) S
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1, valOfNat]; omega)
  have hI2 : DetSpec (.assign rLim (.var limDReg))
      (fun env => env rM = valOfNat m ∧ env limDReg = valOfNat limD)
      (fun env env' => env' = envSet env rLim (valOfNat limD)) (fun _ => S) :=
    detSpec_assign_const rLim _ _ (fun _ => valOfNat limD) S
      (fun env h => by simp [evalExpr, h.2]) (fun env h => by simp [evalExpr, h.2, valOfNat]; omega)
  have hI3 : DetSpec (.assign rD (.const 2))
      (fun env => env rM = valOfNat m ∧ env rLim = valOfNat limD)
      (fun env env' => env' = envSet env rD (valOfNat 2)) (fun _ => 4) :=
    detSpec_assign_const rD _ _ (fun _ => valOfNat 2) 4
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_two])
  have hI4 : DetSpec (.assign rOk (.const 1))
      (fun env => env rM = valOfNat m ∧ env rLim = valOfNat limD ∧ env rD = valOfNat 2)
      (fun env env' => env' = envSet env rOk (valOfBool true)) (fun _ => 4) :=
    detSpec_assign_const rOk _ _ (fun _ => valOfBool true) 4
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one])
  have hFin : DetSpec (.assign dst (.var rOk))
      (fun env => Inv env ∧ (evalExpr env cond).1.toBool = false)
      (fun _ env' => env' dst = valOfBool (noDivisor m limD)) (fun _ => 4) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOk) _
      (fun _ => valOfBool (noDivisor m limD)) 4 ?_ ?_)
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
    · intro env ⟨⟨d, ok, _, hdmax, _, hLim, hD, hOk, hT, hF⟩, hcf⟩
      obtain ⟨hge, _⟩ := hGuardEval env d ok hdmax hLim hD hOk
      rw [hge] at hcf
      have heq : ok = noDivisor m limD := by
        cases ok
        · symm; exact (noDivisor_eq_false_iff m limD).2 (hF rfl)
        · have hge_lim : limD ≤ d := by
            by_contra hlt
            have : d < limD := by omega
            simp [this] at hcf
          symm
          exact (noDivisor_eq_true_iff m limD).2 (fun j hj1 hj2 => hT rfl j hj1 (by omega))
      simp [evalExpr, hOk, heq]
    · intro env ⟨⟨_, ok, _, _, _, _, _, hOk, _, _⟩, _⟩
      have := bitLen_valOfBool_le ok
      simp [evalExpr, hOk]; omega
  have hWFin := detSpec_seq_const hWhile hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h4W := detSpec_seq_const hI4 hWFin
    (fun env env₁ ⟨h1, h2, h3⟩ he₁ _ => ⟨2, true, le_rfl, le_max_left _ _,
      by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_ne _ (by omega)]; exact h2,
      by rw [he₁, envSet_ne _ (by omega)]; exact h3,
      by rw [he₁, envSet_self],
      fun _ j hj1 hj2 => by omega, fun h => by cases h⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h34 := detSpec_seq_const hI3 h4W
    (fun env env₁ ⟨h1, h2⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_ne _ (by omega)]; exact h2, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hI2 h34
    (fun env env₁ ⟨h1, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h23
    (fun env env₁ ⟨_, hB⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ hlim_ne]; exact hB⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costTrialDivIrred
  have hS3 : S ≤ S ^ 3 := Nat.le_self_pow (by decide) S
  have hS_lim : limD * (20 * S + 750 * S ^ 3) ≤ limD * (770 * S ^ 3) :=
    Nat.mul_le_mul_left limD (by nlinarith)
  have hSp : (max m.size limD.size + 4) ^ 3 = S ^ 3 := rfl
  rw [hSp]
  nlinarith

/-- Deterministic trial-division irreducible polynomial finder computing
`CompilerMath.minIrredMask q` for every `q ≥ 1`. Uses 22 scratch registers `[base, base + 22)`. -/
def progFindIrredMask (qReg dst base : ℕ) : DetProg :=
  let rQ := base
  let rM := base + 1
  let rHalf := base + 2
  let rLimD := base + 3
  let rFound := base + 4
  let sub := base + 5
  .assign rQ (.var qReg) ;;
  .assign rM (.shiftL (.const 1) (.var rQ)) ;;
  .assign rHalf (.add (.div (.var rQ) (.const 2)) (.const 1)) ;;
  .assign rLimD (.shiftL (.const 1) (.var rHalf)) ;;
  .assign rFound (.const 0) ;;
  .while (eNot (.var rFound)) (
    progTrialDivIrred rM rLimD rFound sub ;;
    .ite (.var rFound)
      .skip
      (.assign rM (.add (.var rM) (.const 1)))
  ) ;;
  .assign dst (.var rM)

lemma progFindIrredMask_mods (qReg dst base : ℕ) :
    ∀ r ∈ (progFindIrredMask qReg dst base).mods, r = dst ∨ InBlock r base 22 := by
  intro r hr
  simp only [progFindIrredMask, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.notMem_empty, or_false, false_or] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | (htd | rfl) | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progTrialDivIrred_mods (base + 1) (base + 3) (base + 4) (base + 5) r htd with
      rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Bit-cost upper bound `C * 2^(3*q/2) * (q + 2)^4` for `progFindIrredMask`. -/
def costFindIrredMask (q : ℕ) : ℕ :=
  66000 * 2 ^ (3 * q / 2) * (q + 2) ^ 4

theorem progFindIrredMask_spec (qReg dst base q : ℕ) (hq : 1 ≤ q) :
    DetSpec (progFindIrredMask qReg dst base)
      (fun env => env qReg = valOfNat q)
      (fun _ env' => env' dst = valOfNat (CompilerMath.minIrredMask q))
      (fun _ => costFindIrredMask q) := by
  unfold progFindIrredMask
  set rQ := base
  set rM := base + 1
  set rHalf := base + 2
  set rLimD := base + 3
  set rFound := base + 4
  set sub := base + 5
  set target := CompilerMath.minIrredMask q
  set limD := 2 ^ (q / 2 + 1)
  have hq0 : q ≠ 0 := by omega
  obtain ⟨ht_lo, ht_hi⟩ := minIrredMask_bounds hq
  have hqs : q.size ≤ q := nat_size_le_self q
  have hlim_size : limD.size = q / 2 + 2 := nat_size_two_pow (q / 2 + 1)
  have hStepBound : ∀ m, m ≤ target →
      costTrialDivIrred m limD ≤ 64800 * 2 ^ (q / 2) * (q + 2) ^ 3 := by
    intro m hm
    unfold costTrialDivIrred
    have hms : m.size ≤ q + 1 := Nat.size_le.mpr (lt_of_le_of_lt hm ht_hi)
    have hmax : max m.size limD.size + 4 ≤ 3 * (q + 2) := by omega
    have hpow3 : (max m.size limD.size + 4) ^ 3 ≤ 27 * (q + 2) ^ 3 := by
      have := Nat.pow_le_pow_left hmax 3
      calc (max m.size limD.size + 4) ^ 3 ≤ (3 * (q + 2)) ^ 3 := this
        _ = 27 * (q + 2) ^ 3 := by ring
    have hlim_le : limD + 1 ≤ 3 * 2 ^ (q / 2) := by
      have h1 : 1 ≤ 2 ^ (q / 2) := Nat.one_le_two_pow
      have h2 : limD = 2 * 2 ^ (q / 2) := by simp only [limD, pow_succ']
      omega
    have hmul := Nat.mul_le_mul hlim_le hpow3
    calc 800 * (limD + 1) * (max m.size limD.size + 4) ^ 3
        = 800 * ((limD + 1) * (max m.size limD.size + 4) ^ 3) := by ring
      _ ≤ 800 * (3 * 2 ^ (q / 2) * (27 * (q + 2) ^ 3)) := Nat.mul_le_mul_left 800 hmul
      _ = 64800 * 2 ^ (q / 2) * (q + 2) ^ 3 := by ring
  set Inv : (ℕ → Val) → Prop := fun env =>
    ∃ (m : ℕ) (found : Bool),
      2 ^ q ≤ m ∧ m ≤ target ∧
      env rM = valOfNat m ∧ env rLimD = valOfNat limD ∧ env rFound = valOfBool found ∧
      (found = true → m = target)
  set V : (ℕ → Val) → ℕ := fun env =>
    if env rFound = valOfBool true then 0
    else
      match natOfVal (env rM) with
      | some m => target - m + 1
      | none => 0
  have hGuardEval : ∀ env found, env rFound = valOfBool found →
      (evalExpr env (eNot (.var rFound))).1 = .int (if found then 0 else 1) ∧
      (evalExpr env (eNot (.var rFound))).2 ≤ 12 := by
    intro env found hF
    cases found
    · simp [eNot, evalExpr, hF, valOfBool]
    · have hne : Val.int 1 ≠ Val.int 0 := by decide
      simp [eNot, evalExpr, hF, valOfBool, hne, nat_size_one]
  set stepB : ℕ := 65000 * 2 ^ (q / 2) * (q + 2) ^ 3
  have hBody : DetSpec
      (progTrialDivIrred rM rLimD rFound sub ;;
        .ite (.var rFound) .skip (.assign rM (.add (.var rM) (.const 1))))
      (fun env => Inv env ∧ (evalExpr env (eNot (.var rFound))).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => stepB) := by
    intro env ⟨⟨m, found, hm_lo, hm_hi, hM, hLim, hF, hFeq⟩, hct⟩
    obtain ⟨hge, _⟩ := hGuardEval env found hF
    rw [hge] at hct
    have hfoundF : found = false := by
      cases found
      · rfl
      · simp at hct
    subst hfoundF
    have hmlt : m < 2 ^ (q + 1) := lt_of_le_of_lt hm_hi ht_hi
    have hms : m.size ≤ q + 1 := Nat.size_le.mpr hmlt
    have hTdSpec := progTrialDivIrred_spec rM rLimD rFound sub m limD (Or.inl (by omega))
    set res := noDivisor m limD
    have hStep1 : DetSpec (progTrialDivIrred rM rLimD rFound sub)
        (fun e => e rM = valOfNat m ∧ e rLimD = valOfNat limD)
        (fun _ e' => e' rM = valOfNat m ∧ e' rLimD = valOfNat limD ∧ e' rFound = valOfBool res)
        (fun _ => 64800 * 2 ^ (q / 2) * (q + 2) ^ 3) := by
      refine detSpec_weaken (B' := fun _ => 64800 * 2 ^ (q / 2) * (q + 2) ^ 3) hTdSpec
        (fun _ h => h) ?_ (fun _ _ => hStepBound m hm_hi)
      intro e e' ⟨heM, heLim⟩ hp hfr
      have hno : ∀ x, x < sub → x ≠ rFound → x ∉ (progTrialDivIrred rM rLimD rFound sub).mods := by
        intro x hx1 hx2 hm
        rcases progTrialDivIrred_mods rM rLimD rFound sub x hm with rfl | ⟨h1, _⟩ <;> omega
      exact ⟨by rw [hfr rM (hno _ (by omega) (by omega))]; exact heM,
        by rw [hfr rLimD (hno _ (by omega) (by omega))]; exact heLim, hp⟩
    have hres_eq : res = CompilerMath.isIrredMask q m :=
      (isIrredMask_eq_noDivisor hq hm_lo hmlt).symm
    have hStep2 : DetSpec (.ite (.var rFound) .skip (.assign rM (.add (.var rM) (.const 1))))
        (fun e => e rM = valOfNat m ∧ e rLimD = valOfNat limD ∧ e rFound = valOfBool res)
        (fun _ e' => Inv e' ∧ V e' < V env)
        (fun _ => 4 + max 1 (2 * q + 12)) := by
      refine detSpec_ite_const (Bg := 4)
        (fun e hP => by
          have := bitLen_valOfBool_le res
          simp only [evalExpr, hP.2.2]; omega) ?_ ?_
      · refine detSpec_weaken (detSpec_skip _) (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨heM, heLim, heF⟩, hrt⟩ he' _
        have hresT : res = true := by
          simp only [evalExpr, heF, toBool_valOfBool] at hrt; exact hrt
        have hmt : m = target := by
          by_contra hne
          have hlt : m < target := by omega
          have hmin := CompilerMath.minIrredMask_minimal hq0 hlt
          rw [← hres_eq, hresT] at hmin
          cases hmin
        rw [he']
        refine ⟨⟨m, true, hm_lo, hm_hi, heM, heLim, by rwa [hresT] at heF, fun _ => hmt⟩, ?_⟩
        simp only [V, heF, hresT, ↓reduceIte, hF, hM, natOfVal_valOfNat]
        have hfb : valOfBool false ≠ valOfBool true := fun h => by cases valOfBool_inj h
        rw [if_neg hfb]; omega
      · refine detSpec_weaken (detSpec_assign_const rM (.add (.var rM) (.const 1)) _
          (fun _ => valOfNat (m + 1)) (2 * q + 12)
          (fun e hP => by simp [evalExpr, hP.1.1, valOfNat])
          (fun e hP => by
            have h1s : (1 : ℕ).size = 1 := nat_size_one
            simp only [evalExpr, hP.1.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
              Int.natAbs_one, h1s]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨heM, heLim, heF⟩, hrf⟩ he' _
        have hresF : res = false := by
          simp only [evalExpr, heF, toBool_valOfBool] at hrf; exact hrf
        have hmne : m ≠ target := by
          intro heq
          have hirr := CompilerMath.isIrredMask_minIrredMask hq0
          dsimp only [target] at heq
          rw [← heq, ← hres_eq, hresF] at hirr
          cases hirr
        have hm1 : m + 1 ≤ target := by omega
        refine ⟨⟨m + 1, false, by omega, hm1,
          by rw [he', envSet_self],
          by rw [he', envSet_ne _ (by omega)]; exact heLim,
          by rw [he', envSet_ne _ (by omega), heF, hresF],
          fun h => Bool.noConfusion h⟩, ?_⟩
        have hfb : valOfBool false ≠ valOfBool true := fun h => by cases valOfBool_inj h
        simp only [V, he', envSet_ne _ (by omega : rFound ≠ rM), heF, hresF, hfb, ↓reduceIte,
          envSet_self, hF, hM, natOfVal_valOfNat]
        omega
    have hSeq := detSpec_seq_const hStep1 hStep2
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    exact detSpec_weaken (B' := fun _ => stepB) hSeq (fun _ h => h) (fun _ _ _ hp _ => hp)
      (fun _ _ => by
        dsimp only [stepB]
        rw [max_eq_right (by omega : 1 ≤ 2 * q + 12)]
        have h2p : 1 ≤ 2 ^ (q / 2) := Nat.one_le_two_pow
        have hq3 : (q + 2) ≤ (q + 2) ^ 3 := Nat.le_self_pow (by decide) (q + 2)
        have hq1 : 27 ≤ (q + 2) ^ 3 := by
          have : 3 ≤ q + 2 := by omega
          exact le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_left this 3)
        have h2pq : (q + 2) ^ 3 ≤ 2 ^ (q / 2) * (q + 2) ^ 3 :=
          Nat.le_mul_of_pos_left _ (by positivity)
        nlinarith) env ⟨hM, hLim⟩
  have hWhile := detSpec_while_const (eNot (.var rFound)) _ Inv V (2 ^ q) stepB 12
    (fun env ⟨m, found, hm_lo, _, hM, _, hF, _⟩ => by
      simp only [V, hF, hM, natOfVal_valOfNat]
      cases found
      · have hfb : valOfBool false ≠ valOfBool true := fun h => by cases valOfBool_inj h
        rw [if_neg hfb]
        rw [pow_succ, mul_two] at ht_hi
        omega
      · simp)
    hBody
    (fun env ⟨_, found, _, _, _, _, hF, _⟩ _ => (hGuardEval env found hF).2)
    (fun env ⟨_, found, _, _, _, _, hF, _⟩ _ => (hGuardEval env found hF).2)
  have hI1 : DetSpec (.assign rQ (.var qReg))
      (fun env => env qReg = valOfNat q)
      (fun env env' => env' = envSet env rQ (valOfNat q)) (fun _ => q + 2) :=
    detSpec_assign_const rQ _ _ (fun _ => valOfNat q) (q + 2)
      (fun env h => by simp [evalExpr, h]) (fun env h => by simp [evalExpr, h, valOfNat]; omega)
  have hI2 : DetSpec (.assign rM (.shiftL (.const 1) (.var rQ)))
      (fun env => env rQ = valOfNat q)
      (fun env env' => env' = envSet env rM (valOfNat (2 ^ q))) (fun _ => 2 * q + 10) :=
    detSpec_assign_const rM _ _ (fun _ => valOfNat (2 ^ q)) (2 * q + 10)
      (fun env h => by
        obtain ⟨hv, _⟩ := evalExpr_shiftL_int env (.const 1) (.var rQ) 1 q rfl h
        simpa [valOfInt, valOfNat] using hv)
      (fun env h => by
        obtain ⟨_, hc⟩ := evalExpr_shiftL_int env (.const 1) (.var rQ) 1 q rfl h
        rw [hc]
        simp only [evalExpr, h, valOfInt, valOfNat, Val.bitLen_int, Int.natAbs_one,
          Int.natAbs_natCast, nat_size_one]
        omega)
  have hI3 : DetSpec (.assign rHalf (.add (.div (.var rQ) (.const 2)) (.const 1)))
      (fun env => env rQ = valOfNat q ∧ env rM = valOfNat (2 ^ q))
      (fun env env' => env' = envSet env rHalf (valOfNat (q / 2 + 1))) (fun _ => 20 * (q + 2)) :=
    detSpec_assign_const rHalf _ _ (fun _ => valOfNat (q / 2 + 1)) (20 * (q + 2))
      (fun env h => by
        obtain ⟨hdv, _⟩ := evalExpr_div_nat env (.var rQ) (.const 2) q 2 h.1 rfl
        obtain ⟨hav, _⟩ := evalExpr_add_nat env (.div (.var rQ) (.const 2)) (.const 1) (q / 2) 1 hdv rfl
        exact hav)
      (fun env h => by
        obtain ⟨hdv, hdc⟩ := evalExpr_div_nat env (.var rQ) (.const 2) q 2 h.1 rfl
        obtain ⟨_, hac⟩ := evalExpr_add_nat env (.div (.var rQ) (.const 2)) (.const 1) (q / 2) 1 hdv rfl
        have hqs2 : (q / 2).size ≤ q := le_trans (nat_size_mono (Nat.div_le_self q 2)) hqs
        have h2na : (2 : ℤ).natAbs = 2 := by decide
        rw [hac, hdc]
        simp only [evalExpr, h.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one,
          h2na, nat_size_one, nat_size_two]
        omega)
  have hI4 : DetSpec (.assign rLimD (.shiftL (.const 1) (.var rHalf)))
      (fun env => env rM = valOfNat (2 ^ q) ∧ env rHalf = valOfNat (q / 2 + 1))
      (fun env env' => env' = envSet env rLimD (valOfNat limD)) (fun _ => 2 * q + 12) :=
    detSpec_assign_const rLimD _ _ (fun _ => valOfNat limD) (2 * q + 12)
      (fun env h => by
        obtain ⟨hv, _⟩ := evalExpr_shiftL_int env (.const 1) (.var rHalf) 1 (q / 2 + 1) rfl h.2
        simpa [limD, valOfInt, valOfNat] using hv)
      (fun env h => by
        obtain ⟨_, hc⟩ := evalExpr_shiftL_int env (.const 1) (.var rHalf) 1 (q / 2 + 1) rfl h.2
        have hhs : (q / 2 + 1).size ≤ q + 1 := nat_size_le_self _ |>.trans (by omega)
        rw [hc]
        simp only [evalExpr, h.2, valOfInt, valOfNat, Val.bitLen_int, Int.natAbs_one,
          Int.natAbs_natCast, nat_size_one]
        omega)
  have hI5 : DetSpec (.assign rFound (.const 0))
      (fun env => env rM = valOfNat (2 ^ q) ∧ env rLimD = valOfNat limD)
      (fun env env' => env' = envSet env rFound (valOfBool false)) (fun _ => 2) :=
    detSpec_assign_const rFound _ _ (fun _ => valOfBool false) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hFin : DetSpec (.assign dst (.var rM))
      (fun env => Inv env ∧ (evalExpr env (eNot (.var rFound))).1.toBool = false)
      (fun _ env' => env' dst = valOfNat target) (fun _ => q + 4) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rM) _ (fun _ => valOfNat target) (q + 4)
      ?_ ?_) (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
    · intro env ⟨⟨m, found, _, _, hM, _, hF, hFeq⟩, hcf⟩
      obtain ⟨hge, _⟩ := hGuardEval env found hF
      rw [hge] at hcf
      have hfoundT : found = true := by
        cases found
        · simp at hcf
        · rfl
      rw [hFeq hfoundT] at hM
      simpa [evalExpr] using hM
    · intro env ⟨⟨m, _, _, hm_hi, hM, _, _, _⟩, _⟩
      have hms : m.size ≤ q + 1 := Nat.size_le.mpr (lt_of_le_of_lt hm_hi ht_hi)
      simp [evalExpr, hM, valOfNat]; omega
  have hWFin := detSpec_seq_const hWhile hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h5W := detSpec_seq_const hI5 hWFin
    (fun env env₁ ⟨h1, h2⟩ he₁ _ => ⟨2 ^ q, false, le_rfl, ht_lo,
      by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_ne _ (by omega)]; exact h2,
      by rw [he₁, envSet_self], fun h => by cases h⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h45 := detSpec_seq_const hI4 h5W
    (fun env env₁ ⟨h1, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h34 := detSpec_seq_const hI3 h45
    (fun env env₁ ⟨_, h2⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h2,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hI2 h34
    (fun env env₁ h1 he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h23
    (fun _ _ _ he₁ _ => by rw [he₁, envSet_self])
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costFindIrredMask
  have hexp : 2 ^ q * 2 ^ (q / 2) = 2 ^ (3 * q / 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow_ge : 1 ≤ 2 ^ (3 * q / 2) := Nat.one_le_two_pow
  have hpow_q : 2 ^ q ≤ 2 ^ (3 * q / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq3_le_q4 : (q + 2) ^ 3 ≤ (q + 2) ^ 4 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have hq1_le_q4 : q + 2 ≤ (q + 2) ^ 4 := Nat.le_self_pow (by decide) (q + 2)
  have h27 : 27 ≤ (q + 2) ^ 3 := by
    have : 3 ≤ q + 2 := by omega
    exact le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_left this 3)
  have hloop : 2 ^ q * (12 + stepB) = 12 * 2 ^ q + 65000 * 2 ^ (3 * q / 2) * (q + 2) ^ 3 := by
    dsimp only [stepB]
    calc 2 ^ q * (12 + 65000 * 2 ^ (q / 2) * (q + 2) ^ 3)
        = 12 * 2 ^ q + 65000 * (2 ^ q * 2 ^ (q / 2)) * (q + 2) ^ 3 := by ring
      _ = 12 * 2 ^ q + 65000 * 2 ^ (3 * q / 2) * (q + 2) ^ 3 := by rw [hexp]
  have hmain : 65000 * 2 ^ (3 * q / 2) * (q + 2) ^ 3 ≤ 65000 * 2 ^ (3 * q / 2) * (q + 2) ^ 4 :=
    Nat.mul_le_mul_left _ hq3_le_q4
  have hrem1 : 12 * 2 ^ q ≤ 12 * 2 ^ (3 * q / 2) * (q + 2) ^ 4 := by
    calc 12 * 2 ^ q ≤ 12 * 2 ^ (3 * q / 2) := Nat.mul_le_mul_left 12 hpow_q
      _ = 12 * 2 ^ (3 * q / 2) * 1 := (mul_one _).symm
      _ ≤ 12 * 2 ^ (3 * q / 2) * (q + 2) ^ 4 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  have hrem2 : 50 * (q + 2) ≤ 50 * 2 ^ (3 * q / 2) * (q + 2) ^ 4 := by
    calc 50 * (q + 2) ≤ 50 * (q + 2) ^ 4 := Nat.mul_le_mul_left 50 hq1_le_q4
      _ = 50 * 1 * (q + 2) ^ 4 := by ring
      _ ≤ 50 * 2 ^ (3 * q / 2) * (q + 2) ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 50 hpow_ge)
  have h100 : 100 ≤ 100 * 2 ^ (3 * q / 2) * (q + 2) ^ 4 := by nlinarith
  nlinarith

/-- Standalone top-level wrapper for `progFindIrredMask` (input in register `0`, output in `1`). -/
def progFindIrredMaskTop : DetProg := progFindIrredMask 0 1 2

theorem progFindIrredMask_runs {q : ℕ} (hq : 1 ≤ q) :
    Runs progFindIrredMaskTop (valOfNat q) (valOfNat (CompilerMath.minIrredMask q))
      (costFindIrredMask q) :=
  detSpec_to_runs (progFindIrredMask_spec 0 1 2 q hq) rfl (fun _ hp _ => hp) le_rfl

/-! ### Section 4: Structured Walsh seed codec (`valOfWalshSeed`) and layer bit-packing -/

/-- Structured 3-level bit-array codec for a Walsh basis seed `ω`:
`(8 * t + 1)` layers, each containing `(2 * t)` coefficient bit-arrays of length `q` (`valOfBits`),
matching `Walsh.seedLayout`. -/
def valOfWalshSeed (q t : ℕ) (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) : Val :=
  valOfFinVec (fun ℓ : Fin (8 * t + 1) =>
    valOfFinVec (fun j : Fin (2 * t) =>
      valOfBits (fun b : Fin q => ω (Walsh.seedIdx ℓ j b))) id) id

theorem valOfWalshSeed_inj {q t : ℕ} : Function.Injective (valOfWalshSeed q t) := by
  intro ω₁ ω₂ h
  unfold valOfWalshSeed valOfFinVec valOfList at h
  injection h with hL
  rw [List.map_ofFn, List.map_ofFn] at hL
  have h1 := List.ofFn_injective hL
  funext idx
  set p := (Walsh.seedLayout (8 * t) (2 * t) q).symm idx
  have hp : Walsh.seedIdx p.1 p.2.1 p.2.2 = idx := by
    unfold Walsh.seedIdx
    exact (Walsh.seedLayout (8 * t) (2 * t) q).apply_symm_apply idx
  rw [← hp]
  have hℓ := congrFun h1 p.1
  dsimp only [Function.comp_def, id_eq] at hℓ
  injection hℓ with hJ
  rw [List.map_ofFn, List.map_ofFn] at hJ
  have hj := congrFun (List.ofFn_injective hJ) p.2.1
  exact congrFun (valOfBits_inj hj) p.2.2

lemma bitLen_valOfWalshLayer_le (q m : ℕ) (c : Fin m → Bits (Fin q)) :
    (valOfFinVec (fun j : Fin m => valOfBits (c j)) id).bitLen ≤ 1 + m * (4 * q + 2) := by
  have h := bitLen_valOfFinVec_le (enc := fun j : Fin m => valOfBits (c j)) (f := id)
    (B := 1 + 4 * q) (fun j => bitLen_valOfBits_le (c j))
  have heq : 1 + (1 + 4 * q) = 4 * q + 2 := by omega
  rwa [heq] at h

lemma bitLen_valOfWalshSeed_le (q t : ℕ) (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) :
    (valOfWalshSeed q t ω).bitLen ≤ 80 * (t + 1) ^ 2 * (q + 1) := by
  unfold valOfWalshSeed
  have h := bitLen_valOfFinVec_le
    (enc := fun ℓ : Fin (8 * t + 1) =>
      valOfFinVec (fun j : Fin (2 * t) =>
        valOfBits (fun b : Fin q => ω (Walsh.seedIdx ℓ j b))) id)
    (f := id) (B := 1 + (2 * t) * (4 * q + 2))
    (fun ℓ => bitLen_valOfWalshLayer_le q (2 * t) _)
  have hbound : 1 + (8 * t + 1) * (1 + (1 + 2 * t * (4 * q + 2))) ≤ 80 * (t + 1) ^ 2 * (q + 1) := by
    nlinarith
  exact le_trans h hbound

/-- Pack a `q`-bit array `valOfBits b` into `valOfNat (CompilerMath.maskOfBits b)`.
Uses 6 scratch registers `[base, base + 6)`. -/
def progPackBits (bitsReg qReg dst base : ℕ) : DetProg :=
  let rBits := base
  let rQ := base + 1
  let rK := base + 2
  let rAcc := base + 3
  let rPow := base + 4
  let rBit := base + 5
  .assign rBits (.var bitsReg) ;;
  .assign rQ (.var qReg) ;;
  .assign rAcc (.const 0) ;;
  .assign rPow (.const 1) ;;
  progFor rK rQ (
    .assign rBit (.get (.var rBits) (.var rK)) ;;
    .ite (.var rBit)
      (.assign rAcc (.add (.var rAcc) (.var rPow)))
      .skip ;;
    .assign rPow (.add (.var rPow) (.var rPow))
  ) ;;
  .assign dst (.var rAcc)

lemma progPackBits_mods (bitsReg qReg dst base : ℕ) :
    ∀ r ∈ (progPackBits bitsReg qReg dst base).mods, r = dst ∨ InBlock r base 6 := by
  intro r hr
  simp only [progPackBits, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.notMem_empty, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | (rfl | rfl | rfl | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progPackBits`. -/
def costPackBits (q : ℕ) : ℕ :=
  100 * (q + 2) ^ 2

private def partialMask {q : ℕ} (b : Bits (Fin q)) (k : ℕ) (hk : k ≤ q) : ℕ :=
  ∑ j : Fin k, if b ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ then 2 ^ j.val else 0

private lemma partialMask_lt {q : ℕ} (b : Bits (Fin q)) :
    ∀ (k : ℕ) (hk : k ≤ q), partialMask b k hk < 2 ^ k
  | 0, _ => by simp [partialMask]
  | k + 1, hk => by
      unfold partialMask
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hlo : (∑ j : Fin k, if b ⟨j.val, lt_of_lt_of_le (Nat.lt_succ_of_lt j.isLt) hk⟩ then
          2 ^ j.val else 0) < 2 ^ k := partialMask_lt b k (Nat.le_of_succ_le hk)
      have hhi : (if b ⟨k, hk⟩ then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> simp
      rw [pow_succ, mul_two]
      omega

private lemma partialMask_succ {q : ℕ} (b : Bits (Fin q)) {k : ℕ} (hk : k < q) :
    partialMask b (k + 1) hk =
      partialMask b k (le_of_lt hk) + if b ⟨k, hk⟩ then 2 ^ k else 0 := by
  unfold partialMask
  rw [Fin.sum_univ_castSucc]
  rfl

theorem progPackBits_spec (bitsReg qReg dst base q : ℕ) (b : Bits (Fin q))
    (hqReg : OutBlock qReg base 6) :
    DetSpec (progPackBits bitsReg qReg dst base)
      (fun env => env bitsReg = valOfBits b ∧ env qReg = valOfNat q)
      (fun _ env' => env' dst = valOfNat (CompilerMath.maskOfBits b))
      (fun _ => costPackBits q) := by
  unfold progPackBits
  set rBits := base
  set rQ := base + 1
  set rK := base + 2
  set rAcc := base + 3
  set rPow := base + 4
  set rBit := base + 5
  have hq_ne : qReg ≠ rBits := outBlock_ne_inBlock hqReg ⟨by omega, by omega⟩
  have hbl : (valOfBits b).bitLen ≤ 1 + 4 * q := bitLen_valOfBits_le b
  have hqs : q.size ≤ q := nat_size_le_self q
  set Inv : ℕ → (ℕ → Val) → Prop := fun k env =>
    ∃ hk : k ≤ q, env rBits = valOfBits b ∧
      env rAcc = valOfNat (partialMask b k hk) ∧ env rPow = valOfNat (2 ^ k)
  set body : DetProg :=
    .assign rBit (.get (.var rBits) (.var rK)) ;;
    .ite (.var rBit) (.assign rAcc (.add (.var rAcc) (.var rPow))) .skip ;;
    .assign rPow (.add (.var rPow) (.var rPow))
  have hFor := detSpec_for rK rQ q body Inv (25 * q + 60) (by omega)
    (by simp [body, Stmt.mods]; omega) (by simp [body, Stmt.mods]; omega)
    (fun k env v ⟨hk, h1, h2, h3⟩ => ⟨hk,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3⟩)
    (fun k hk => by
      have hks : k.size ≤ q := le_trans (nat_size_le_self k) (le_of_lt hk)
      have hpm_lt : partialMask b k (le_of_lt hk) < 2 ^ k := partialMask_lt b k (le_of_lt hk)
      have hpm_s : (partialMask b k (le_of_lt hk)).size ≤ q :=
        le_trans (Nat.size_le.mpr hpm_lt) (le_of_lt hk)
      have hpow_s : (2 ^ k).size = k + 1 := nat_size_two_pow k
      have hG1 : DetSpec (.assign rBit (.get (.var rBits) (.var rK)))
          (fun e => Inv k e ∧ e rK = valOfNat k ∧ e rQ = valOfNat q)
          (fun _ e' => Inv k e' ∧ e' rBit = valOfBool (b ⟨k, hk⟩))
          (fun _ => 10 * q + 10) := by
        refine detSpec_weaken (detSpec_assign_const rBit _ _
          (fun _ => valOfBool (b ⟨k, hk⟩)) (10 * q + 10)
          (fun e ⟨⟨_, hB, _, _⟩, hK, _⟩ =>
            (evalExpr_get_valOfFinVec valOfBool b e (.var rBits) (.var rK) hk hB hK).1)
          (fun e ⟨⟨_, hB, _, _⟩, hK, _⟩ => by
            have hc := (evalExpr_get_valOfFinVec valOfBool b e (.var rBits) (.var rK) hk hB hK).2
            have hbl' : (valOfFinVec valOfBool b).bitLen ≤ 1 + 4 * q := hbl
            rw [hc]; simp only [evalExpr, hB, hK, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hk', hB, hA, hP⟩, _, _⟩ he' _
        exact ⟨⟨hk', by rw [he', envSet_ne _ (by omega)]; exact hB,
          by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hP⟩, by rw [he', envSet_self]⟩
      have hG2 : DetSpec (.ite (.var rBit) (.assign rAcc (.add (.var rAcc) (.var rPow))) .skip)
          (fun e => Inv k e ∧ e rBit = valOfBool (b ⟨k, hk⟩))
          (fun _ e' => e' rBits = valOfBits b ∧
            e' rAcc = valOfNat (partialMask b (k + 1) hk) ∧ e' rPow = valOfNat (2 ^ k))
          (fun _ => 4 + max (4 * q + 12) 1) := by
        refine detSpec_ite_const (Bg := 4)
          (fun e hP => by
            have := bitLen_valOfBool_le (b ⟨k, hk⟩)
            simp only [evalExpr, hP.2]; omega) ?_ ?_
        · refine detSpec_weaken (detSpec_assign_const rAcc (.add (.var rAcc) (.var rPow)) _
            (fun _ => valOfNat (partialMask b k (le_of_lt hk) + 2 ^ k)) (4 * q + 12)
            (fun e ⟨⟨⟨_, _, hA, hP⟩, _⟩, _⟩ => (evalExpr_add_nat e (.var rAcc) (.var rPow) _ _ hA hP).1)
            (fun e ⟨⟨⟨_, _, hA, hP⟩, _⟩, _⟩ => by
              have hc := (evalExpr_add_nat e (.var rAcc) (.var rPow) _ _ hA hP).2
              rw [hc]; simp only [evalExpr, hA, hP, bitLen_valOfNat, hpow_s]; omega))
            (fun _ h => h) ?_ (fun _ _ => le_rfl)
          intro e e' ⟨⟨⟨_, hB, _, hP⟩, hBit⟩, hbt⟩ he' _
          have hbk : b ⟨k, hk⟩ = true := by
            simp only [evalExpr, hBit, toBool_valOfBool] at hbt; exact hbt
          refine ⟨by rw [he', envSet_ne _ (by omega)]; exact hB, ?_,
            by rw [he', envSet_ne _ (by omega)]; exact hP⟩
          rw [he', envSet_self, partialMask_succ b hk, if_pos hbk]
        · refine detSpec_weaken (detSpec_skip _) (fun _ h => h) ?_ (fun _ _ => le_rfl)
          intro e e' ⟨⟨⟨_, hB, hA, hP⟩, hBit⟩, hbf⟩ he' _
          have hbk : b ⟨k, hk⟩ = false := by
            simp only [evalExpr, hBit, toBool_valOfBool] at hbf; exact hbf
          rw [he']
          refine ⟨hB, ?_, hP⟩
          rw [partialMask_succ b hk, hbk]; simpa using hA
      have hG3 : DetSpec (.assign rPow (.add (.var rPow) (.var rPow)))
          (fun e => e rBits = valOfBits b ∧
            e rAcc = valOfNat (partialMask b (k + 1) hk) ∧ e rPow = valOfNat (2 ^ k))
          (fun _ e' => Inv (k + 1) e')
          (fun _ => 4 * q + 12) := by
        refine detSpec_weaken (detSpec_assign_const rPow (.add (.var rPow) (.var rPow)) _
          (fun _ => valOfNat (2 ^ (k + 1))) (4 * q + 12)
          (fun e ⟨_, _, hP⟩ => by
            simp only [evalExpr, hP, valOfNat]
            congr 1; rw [pow_succ, mul_two]; push_cast; ring)
          (fun e ⟨_, _, hP⟩ => by
            simp only [evalExpr, hP, valOfNat, Val.bitLen_int, Int.natAbs_natCast, hpow_s]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨hB, hA, _⟩ he' _
        exact ⟨hk, by rw [he', envSet_ne _ (by omega)]; exact hB,
          by rw [he', envSet_ne _ (by omega)]; exact hA, by rw [he', envSet_self]⟩
      have h23 := detSpec_seq_const hG2 hG3
        (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h123 := detSpec_seq_const hG1 h23
        (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_weaken (B' := fun _ => 25 * q + 60) h123 (fun _ h => h)
        (fun _ _ _ hp _ => hp) (fun _ _ => by rw [max_eq_left (by omega : 1 ≤ 4 * q + 12)]; omega))
  have hI1 : DetSpec (.assign rBits (.var bitsReg))
      (fun env => env bitsReg = valOfBits b ∧ env qReg = valOfNat q)
      (fun env env' => env' = envSet env rBits (valOfBits b)) (fun _ => 4 * q + 2) :=
    detSpec_assign_const rBits _ _ (fun _ => valOfBits b) (4 * q + 2)
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1]; omega)
  have hI2 : DetSpec (.assign rQ (.var qReg))
      (fun env => env rBits = valOfBits b ∧ env qReg = valOfNat q)
      (fun env env' => env' = envSet env rQ (valOfNat q)) (fun _ => q + 2) :=
    detSpec_assign_const rQ _ _ (fun _ => valOfNat q) (q + 2)
      (fun env h => by simp [evalExpr, h.2]) (fun env h => by simp [evalExpr, h.2, valOfNat]; omega)
  have hI3 : DetSpec (.assign rAcc (.const 0))
      (fun env => env rBits = valOfBits b ∧ env rQ = valOfNat q)
      (fun env env' => env' = envSet env rAcc (valOfNat 0)) (fun _ => 2) :=
    detSpec_assign_const rAcc _ _ (fun _ => valOfNat 0) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hI4 : DetSpec (.assign rPow (.const 1))
      (fun env => env rBits = valOfBits b ∧ env rQ = valOfNat q ∧ env rAcc = valOfNat 0)
      (fun env env' => env' = envSet env rPow (valOfNat 1)) (fun _ => 4) :=
    detSpec_assign_const rPow _ _ (fun _ => valOfNat 1) 4
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one])
  have hFin : DetSpec (.assign dst (.var rAcc))
      (fun env => Inv q env ∧ env rK = valOfNat q ∧ env rQ = valOfNat q)
      (fun _ env' => env' dst = valOfNat (CompilerMath.maskOfBits b)) (fun _ => q + 4) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rAcc) _
      (fun _ => valOfNat (CompilerMath.maskOfBits b)) (q + 4)
      (fun env ⟨⟨_, _, hA, _⟩, _, _⟩ => by
        have heq : partialMask b q le_rfl = CompilerMath.maskOfBits b := rfl
        rw [heq] at hA; simpa [evalExpr] using hA)
      (fun env ⟨⟨_, _, hA, _⟩, _, _⟩ => by
        have hlt := partialMask_lt b q le_rfl
        have hs : (partialMask b q le_rfl).size ≤ q := Nat.size_le.mpr hlt
        simp [evalExpr, hA, valOfNat]; omega))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hForFin := detSpec_seq_const hFor hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h4F := detSpec_seq_const hI4 hForFin
    (fun env env₁ ⟨h1, h2, h3⟩ he₁ _ =>
      ⟨⟨Nat.zero_le q, by rw [he₁, envSet_ne _ (by omega)]; exact h1,
        by rw [he₁, envSet_ne _ (by omega)]; exact h3,
        by rw [he₁, envSet_self]; rfl⟩, by rw [he₁, envSet_ne _ (by omega)]; exact h2⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h34 := detSpec_seq_const hI3 h4F
    (fun env env₁ ⟨h1, h2⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_ne _ (by omega)]; exact h2, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hI2 h34
    (fun env env₁ ⟨h1, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h23
    (fun env env₁ ⟨_, hQ⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ hq_ne]; exact hQ⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costPackBits
  nlinarith

/-- Pack a layer of `m` `q`-bit arrays into an `m`-element array of integer masks `< 2^q`.
Uses 13 scratch registers `[base, base + 13)`. -/
def progPackLayerCoeffs (layerReg mReg qReg dst base : ℕ) : DetProg :=
  let rLayer := base
  let rM := base + 1
  let rQ := base + 2
  let rJ := base + 3
  let rBits := base + 4
  let rMask := base + 5
  let rOut := base + 6
  let sub := base + 7
  .assign rLayer (.var layerReg) ;;
  .assign rM (.var mReg) ;;
  .assign rQ (.var qReg) ;;
  .assign rOut .emptyArr ;;
  progFor rJ rM (
    .assign rBits (.get (.var rLayer) (.var rJ)) ;;
    progPackBits rBits rQ rMask sub ;;
    .assign rOut (.push (.var rOut) (.var rMask))
  ) ;;
  .assign dst (.var rOut)

lemma progPackLayerCoeffs_mods (layerReg mReg qReg dst base : ℕ) :
    ∀ r ∈ (progPackLayerCoeffs layerReg mReg qReg dst base).mods, r = dst ∨ InBlock r base 13 := by
  intro r hr
  simp only [progPackLayerCoeffs, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
    at hr
  rcases hr with rfl | rfl | rfl | rfl | (rfl | rfl | hpb | rfl) | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progPackBits_mods (base + 4) (base + 2) (base + 5) (base + 7) r hpb with
      rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Bit-cost upper bound for `progPackLayerCoeffs`. -/
def costPackLayerCoeffs (m q : ℕ) : ℕ :=
  200 * (m + 1) * ((m + 1) * (q + 2) + (q + 2) ^ 2)

theorem progPackLayerCoeffs_spec (layerReg mReg qReg dst base m q : ℕ)
    (c : Fin m → Bits (Fin q))
    (hmReg : OutBlock mReg base 13) (hqReg : OutBlock qReg base 13) :
    DetSpec (progPackLayerCoeffs layerReg mReg qReg dst base)
      (fun env => env layerReg = valOfFinVec (fun j : Fin m => valOfBits (c j)) id ∧
        env mReg = valOfNat m ∧ env qReg = valOfNat q)
      (fun _ env' => env' dst = valOfFinVec valOfNat (fun j : Fin m => CompilerMath.maskOfBits (c j)))
      (fun _ => costPackLayerCoeffs m q) := by
  unfold progPackLayerCoeffs
  set rLayer := base
  set rM := base + 1
  set rQ := base + 2
  set rJ := base + 3
  set rBits := base + 4
  set rMask := base + 5
  set rOut := base + 6
  set sub := base + 7
  have hm_ne : mReg ≠ rLayer := outBlock_ne_inBlock hmReg ⟨by omega, by omega⟩
  have hq_ne1 : qReg ≠ rLayer := outBlock_ne_inBlock hqReg ⟨by omega, by omega⟩
  have hq_ne2 : qReg ≠ rM := outBlock_ne_inBlock hqReg ⟨by omega, by omega⟩
  set layerVal := valOfFinVec (fun j : Fin m => valOfBits (c j)) id
  set masks : Fin m → ℕ := fun j => CompilerMath.maskOfBits (c j)
  set maskF : Fin m → Val := fun j => valOfNat (masks j)
  have hL_bl : layerVal.bitLen ≤ 1 + m * (4 * q + 2) := bitLen_valOfWalshLayer_le q m c
  have hmask_bl : ∀ j : Fin m, (maskF j).bitLen ≤ q + 2 := fun j => by
    have hlt := CompilerMath.maskOfBits_lt (c j)
    have hs : (masks j).size ≤ q := Nat.size_le.mpr hlt
    simp only [maskF, bitLen_valOfNat]; omega
  have hms : m.size ≤ m := nat_size_le_self m
  have hqs : q.size ≤ q := nat_size_le_self q
  set Inv : ℕ → (ℕ → Val) → Prop := fun k env =>
    ∃ hk : k ≤ m, env rLayer = layerVal ∧ env rQ = valOfNat q ∧ env rOut = partialRow maskF k hk
  set body : DetProg :=
    .assign rBits (.get (.var rLayer) (.var rJ)) ;;
    progPackBits rBits rQ rMask sub ;;
    .assign rOut (.push (.var rOut) (.var rMask))
  set B_body : ℕ := 16 * m * (q + 2) + 100 * (q + 2) ^ 2 + 20 * m + 40 * q + 60
  have hFor := detSpec_for rJ rM m body Inv B_body (by omega)
    (by
      simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
      rintro (h | h | h)
      · omega
      · rcases progPackBits_mods rBits rQ rMask sub rJ h with h1 | ⟨h1, _⟩ <;> omega
      · omega)
    (by
      simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
      rintro (h | h | h)
      · omega
      · rcases progPackBits_mods rBits rQ rMask sub rM h with h1 | ⟨h1, _⟩ <;> omega
      · omega)
    (fun k env v ⟨hk, h1, h2, h3⟩ => ⟨hk,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3⟩)
    (fun k hk => by
      have hks : k.size ≤ m := le_trans (nat_size_le_self k) (le_of_lt hk)
      have hpr_bl : (partialRow maskF k (le_of_lt hk)).bitLen ≤ 1 + m * (q + 3) := by
        have h1 := bitLen_partialRow_le maskF k (le_of_lt hk) hmask_bl
        have h2 : k * (1 + (q + 2)) ≤ m * (q + 3) :=
          Nat.mul_le_mul (le_of_lt hk) (by omega)
        omega
      have hG1 : DetSpec (.assign rBits (.get (.var rLayer) (.var rJ)))
          (fun e => Inv k e ∧ e rJ = valOfNat k ∧ e rM = valOfNat m)
          (fun _ e' => Inv k e' ∧ e' rBits = valOfBits (c ⟨k, hk⟩))
          (fun _ => 8 * m * (q + 2) + 2 * m + 10) := by
        refine detSpec_weaken (detSpec_assign_const rBits _ _
          (fun _ => valOfBits (c ⟨k, hk⟩)) (8 * m * (q + 2) + 2 * m + 10)
          (fun e ⟨⟨_, hL, _, _⟩, hJ, _⟩ =>
            (evalExpr_get_valOfFinVec (fun j : Fin m => valOfBits (c j)) id e
              (.var rLayer) (.var rJ) hk hL hJ).1)
          (fun e ⟨⟨_, hL, _, _⟩, hJ, _⟩ => by
            have hc := (evalExpr_get_valOfFinVec (fun j : Fin m => valOfBits (c j)) id e
              (.var rLayer) (.var rJ) hk hL hJ).2
            rw [hc]; simp only [evalExpr, hL, hJ, bitLen_valOfNat]; nlinarith))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hk', hL, hQ, hO⟩, _, _⟩ he' _
        exact ⟨⟨hk', by rw [he', envSet_ne _ (by omega)]; exact hL,
          by rw [he', envSet_ne _ (by omega)]; exact hQ,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩, by rw [he', envSet_self]⟩
      have hG2 : DetSpec (progPackBits rBits rQ rMask sub)
          (fun e => Inv k e ∧ e rBits = valOfBits (c ⟨k, hk⟩))
          (fun _ e' => Inv k e' ∧ e' rMask = maskF ⟨k, hk⟩)
          (fun _ => costPackBits q) := by
        refine detSpec_weaken (progPackBits_spec rBits rQ rMask sub q (c ⟨k, hk⟩) (Or.inl (by omega)))
          (fun e ⟨⟨_, _, hQ, _⟩, hB⟩ => ⟨hB, hQ⟩) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hk', hL, hQ, hO⟩, _⟩ hp hfr
        have hno : ∀ x, x < sub → x ≠ rMask → x ∉ (progPackBits rBits rQ rMask sub).mods := by
          intro x hx1 hx2 hm
          rcases progPackBits_mods rBits rQ rMask sub x hm with rfl | ⟨h1, _⟩ <;> omega
        exact ⟨⟨hk', by rw [hfr rLayer (hno _ (by omega) (by omega))]; exact hL,
          by rw [hfr rQ (hno _ (by omega) (by omega))]; exact hQ,
          by rw [hfr rOut (hno _ (by omega) (by omega))]; exact hO⟩, hp⟩
      have hG3 : DetSpec (.assign rOut (.push (.var rOut) (.var rMask)))
          (fun e => Inv k e ∧ e rMask = maskF ⟨k, hk⟩)
          (fun _ e' => Inv (k + 1) e')
          (fun _ => 2 * m * (q + 3) + 2 * q + 10) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _
          (fun _ => partialRow maskF (k + 1) hk) (2 * m * (q + 3) + 2 * q + 10)
          (fun e ⟨⟨_, _, _, hO⟩, hMk⟩ =>
            (evalExpr_push_partialRow maskF hk e (.var rOut) (.var rMask) hO hMk).1)
          (fun e ⟨⟨_, _, _, hO⟩, hMk⟩ => by
            have hc := (evalExpr_push_partialRow maskF hk e (.var rOut) (.var rMask) hO hMk).2
            have hmbl := hmask_bl ⟨k, hk⟩
            rw [hc]; simp only [evalExpr, hO, hMk]; nlinarith))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, hL, hQ, _⟩, _⟩ he' _
        exact ⟨hk, by rw [he', envSet_ne _ (by omega)]; exact hL,
          by rw [he', envSet_ne _ (by omega)]; exact hQ, by rw [he', envSet_self]⟩
      have h23 := detSpec_seq_const hG2 hG3
        (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h123 := detSpec_seq_const hG1 h23
        (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_weaken (B' := fun _ => B_body) h123 (fun _ h => h) (fun _ _ _ hp _ => hp)
        (fun _ _ => by dsimp only [B_body, costPackBits]; nlinarith))
  have hI1 : DetSpec (.assign rLayer (.var layerReg))
      (fun env => env layerReg = layerVal ∧ env mReg = valOfNat m ∧ env qReg = valOfNat q)
      (fun env env' => env' = envSet env rLayer layerVal) (fun _ => 4 * m * (q + 1) + 2) :=
    detSpec_assign_const rLayer _ _ (fun _ => layerVal) (4 * m * (q + 1) + 2)
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1]; nlinarith)
  have hI2 : DetSpec (.assign rM (.var mReg))
      (fun env => env rLayer = layerVal ∧ env mReg = valOfNat m ∧ env qReg = valOfNat q)
      (fun env env' => env' = envSet env rM (valOfNat m)) (fun _ => m + 2) :=
    detSpec_assign_const rM _ _ (fun _ => valOfNat m) (m + 2)
      (fun env h => by simp [evalExpr, h.2.1]) (fun env h => by simp [evalExpr, h.2.1, valOfNat]; omega)
  have hI3 : DetSpec (.assign rQ (.var qReg))
      (fun env => env rLayer = layerVal ∧ env rM = valOfNat m ∧ env qReg = valOfNat q)
      (fun env env' => env' = envSet env rQ (valOfNat q)) (fun _ => q + 2) :=
    detSpec_assign_const rQ _ _ (fun _ => valOfNat q) (q + 2)
      (fun env h => by simp [evalExpr, h.2.2]) (fun env h => by simp [evalExpr, h.2.2, valOfNat]; omega)
  have hI4 : DetSpec (.assign rOut .emptyArr)
      (fun env => env rLayer = layerVal ∧ env rM = valOfNat m ∧ env rQ = valOfNat q)
      (fun env env' => env' = envSet env rOut (.arr [])) (fun _ => 1) :=
    detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun env => Inv m env ∧ env rJ = valOfNat m ∧ env rM = valOfNat m)
      (fun _ env' => env' dst = valOfFinVec valOfNat masks) (fun _ => 1 + m * (q + 3)) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _
      (fun _ => valOfFinVec valOfNat masks) (1 + m * (q + 3))
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        change env rOut = partialRow (valOfNat ∘ masks) m le_rfl at hO
        rw [partialRow_valOfFinVec valOfNat masks] at hO; simpa [evalExpr] using hO)
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        have hbl := bitLen_partialRow_le maskF m le_rfl hmask_bl
        have heq : 1 + (q + 2) = q + 3 := by omega
        rw [heq] at hbl
        simp only [evalExpr, hO]; omega))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hForFin := detSpec_seq_const hFor hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h4F := detSpec_seq_const hI4 hForFin
    (fun env env₁ ⟨h1, h2, h3⟩ he₁ _ =>
      ⟨⟨Nat.zero_le m, by rw [he₁, envSet_ne _ (by omega)]; exact h1,
        by rw [he₁, envSet_ne _ (by omega)]; exact h3, by rw [he₁, envSet_self]; rfl⟩,
        by rw [he₁, envSet_ne _ (by omega)]; exact h2⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h34 := detSpec_seq_const hI3 h4F
    (fun env env₁ ⟨h1, h2, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_ne _ (by omega)]; exact h2, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hI2 h34
    (fun env env₁ ⟨h1, _, h3⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_self], by rw [he₁, envSet_ne _ hq_ne2]; exact h3⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h23
    (fun env env₁ ⟨_, h2, h3⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ hm_ne]; exact h2,
      by rw [he₁, envSet_ne _ hq_ne1]; exact h3⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costPackLayerCoeffs
  dsimp only [B_body]
  nlinarith

/-! ### Section 5: Field polynomial evaluation (`progKfPolyEval`) and sign-layer vector (`progEvalSignVec`) -/

/-- Horner evaluator computing `CompilerMath.kfPolyEvalMask q m c x` in `𝔽₂[X] / (minIrredMask q)`.
Uses 20 scratch registers `[base, base + 20)`. -/
def progKfPolyEval (coeffsReg mReg xReg irredReg dst base : ℕ) : DetProg :=
  let rCoeffs := base
  let rK := base + 1
  let rX := base + 2
  let rIrred := base + 3
  let rAcc := base + 4
  let rProd := base + 5
  let rRem := base + 6
  let rCoeff := base + 7
  let sub := base + 8
  .assign rCoeffs (.var coeffsReg) ;;
  .assign rK (.var mReg) ;;
  .assign rX (.var xReg) ;;
  .assign rIrred (.var irredReg) ;;
  .assign rAcc (.const 0) ;;
  .while (.var rK) (
    .assign rK (.sub (.var rK) (.const 1)) ;;
    progPolyMulMask rAcc rX rProd sub ;;
    progPolyModMask rProd rIrred rRem sub ;;
    .assign rCoeff (.get (.var rCoeffs) (.var rK)) ;;
    progXorNat rRem rCoeff rAcc sub
  ) ;;
  .assign dst (.var rAcc)

lemma progKfPolyEval_mods (coeffsReg mReg xReg irredReg dst base : ℕ) :
    ∀ r ∈ (progKfPolyEval coeffsReg mReg xReg irredReg dst base).mods,
      r = dst ∨ InBlock r base 20 := by
  intro r hr
  simp only [progKfPolyEval, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | (rfl | hm | hmd | rfl | hx) | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progPolyMulMask_mods (base + 4) (base + 2) (base + 5) (base + 8) r hm with
      rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progPolyModMask_mods (base + 5) (base + 3) (base + 6) (base + 8) r hmd with
      rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progXorNat_mods (base + 6) (base + 7) (base + 4) (base + 8) r hx with
      rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Bit-cost upper bound for `progKfPolyEval`. -/
def costKfPolyEval (q m : ℕ) : ℕ :=
  9000 * (m + 1) * (q + 2) ^ 3 + 20 * (m + 1) ^ 2 * (q + 2)

theorem progKfPolyEval_spec (coeffsReg mReg xReg irredReg dst base q m : ℕ)
    (hq : 1 ≤ q) (c : Fin m → ℕ) (hc : ∀ j : Fin m, c j < 2 ^ q) {x : ℕ} (hx : x < 2 ^ q)
    (hmReg : OutBlock mReg base 20) (hxReg : OutBlock xReg base 20)
    (hirredReg : OutBlock irredReg base 20) :
    DetSpec (progKfPolyEval coeffsReg mReg xReg irredReg dst base)
      (fun env => env coeffsReg = valOfFinVec valOfNat c ∧ env mReg = valOfNat m ∧
        env xReg = valOfNat x ∧ env irredReg = valOfNat (CompilerMath.minIrredMask q))
      (fun _ env' => env' dst = valOfNat (CompilerMath.kfPolyEvalMask q m c x))
      (fun _ => costKfPolyEval q m) := by
  unfold progKfPolyEval
  set rCoeffs := base
  set rK := base + 1
  set rX := base + 2
  set rIrred := base + 3
  set rAcc := base + 4
  set rProd := base + 5
  set rRem := base + 6
  set rCoeff := base + 7
  set sub := base + 8
  set irred := CompilerMath.minIrredMask q
  set a : ℕ → ℕ := fun j => if h : j < m then c ⟨j, h⟩ else 0
  have hq0 : q ≠ 0 := by omega
  have hIrredS : irred.size = q + 1 := minIrredMask_size hq
  have hxs : x.size ≤ q := Nat.size_le.mpr hx
  have hms : m.size ≤ m := nat_size_le_self m
  have hcoeffs_bl : (valOfFinVec valOfNat c).bitLen ≤ 1 + m * (q + 3) := by
    have h := bitLen_valOfFinVec_le (enc := valOfNat) (f := c) (B := q + 2)
      (fun j => by
        have hs : (c j).size ≤ q := Nat.size_le.mpr (hc j)
        simp [bitLen_valOfNat]; omega)
    simpa [show 1 + (q + 2) = q + 3 by omega] using h
  set Inv : (ℕ → Val) → Prop := fun env =>
    ∃ k acc : ℕ, k ≤ m ∧ acc < 2 ^ q ∧
      env rCoeffs = valOfFinVec valOfNat c ∧ env rK = valOfNat k ∧
      env rX = valOfNat x ∧ env rIrred = valOfNat irred ∧ env rAcc = valOfNat acc ∧
      kfHornerAux irred x a k acc = CompilerMath.kfPolyEvalMask q m c x
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env rK) with
    | some k => k
    | none => 0
  set B_step : ℕ := 8500 * (q + 2) ^ 3 + 12 * (m + 1) * (q + 2)
  have hBody : DetSpec
      (.assign rK (.sub (.var rK) (.const 1)) ;;
        progPolyMulMask rAcc rX rProd sub ;;
        progPolyModMask rProd rIrred rRem sub ;;
        .assign rCoeff (.get (.var rCoeffs) (.var rK)) ;;
        progXorNat rRem rCoeff rAcc sub)
      (fun env => Inv env ∧ (evalExpr env (.var rK)).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => B_step) := by
    intro env ⟨⟨k, acc, hkm, hacc_lt, hC, hK, hX, hIr, hAcc, hH⟩, hkt⟩
    have hkpos : 0 < k := by
      simp only [evalExpr, hK, toBool_valOfNat, decide_eq_true_eq] at hkt
      omega
    set k' := k - 1
    have hkeq : k = k' + 1 := by omega
    have hk'lt : k' < m := by omega
    have hks : k.size ≤ m := le_trans (nat_size_le_self k) hkm
    have hk's : k'.size ≤ m := le_trans (nat_size_le_self k') (le_of_lt hk'lt)
    have hacc_s : acc.size ≤ q := Nat.size_le.mpr hacc_lt
    set prod := CompilerMath.polyMulMask acc x
    have hprod_lt : prod < 2 ^ (acc.size + x.size) := polyMulMask_lt_two_pow_size acc x
    have hprod_s : prod.size ≤ 2 * q := le_trans (Nat.size_le.mpr hprod_lt) (by omega)
    set rem := CompilerMath.polyModMask prod irred
    have hrem_lt : rem < 2 ^ q := by
      simpa [rem, irred, CompilerMath.log_two_minIrredMask hq0] using
        CompilerMath.polyModMask_lt prod irred (CompilerMath.minIrredMask_ne_zero hq0)
    have hrem_s : rem.size ≤ q := Nat.size_le.mpr hrem_lt
    set cf := c ⟨k', hk'lt⟩
    have hcf_lt : cf < 2 ^ q := hc ⟨k', hk'lt⟩
    have hcf_s : cf.size ≤ q := Nat.size_le.mpr hcf_lt
    set acc' := CompilerMath.polyXorMask rem cf
    have hacc'_lt : acc' < 2 ^ q := CompilerMath.xor_lt_two_pow hrem_lt hcf_lt
    have hS1 : DetSpec (.assign rK (.sub (.var rK) (.const 1)))
        (fun e => e rCoeffs = valOfFinVec valOfNat c ∧ e rK = valOfNat k ∧
          e rX = valOfNat x ∧ e rIrred = valOfNat irred ∧ e rAcc = valOfNat acc)
        (fun _ e' => e' rCoeffs = valOfFinVec valOfNat c ∧ e' rK = valOfNat k' ∧
          e' rX = valOfNat x ∧ e' rIrred = valOfNat irred ∧ e' rAcc = valOfNat acc)
        (fun _ => 2 * m + 12) := by
      refine detSpec_weaken (detSpec_assign_const rK _ _ (fun _ => valOfNat k') (2 * m + 12)
        (fun e hP => (evalExpr_sub_nat e (.var rK) (.const 1) k 1 hkpos hP.2.1 rfl).1)
        (fun e hP => by
          have hc := (evalExpr_sub_nat e (.var rK) (.const 1) k 1 hkpos hP.2.1 rfl).2
          rw [hc]; simp only [evalExpr, hP.2.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
            Int.natAbs_one, nat_size_one]; omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨h1, _, h3, h4, h5⟩ he' _
      exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1, by rw [he', envSet_self],
        by rw [he', envSet_ne _ (by omega)]; exact h3,
        by rw [he', envSet_ne _ (by omega)]; exact h4,
        by rw [he', envSet_ne _ (by omega)]; exact h5⟩
    have hMulCost : costPolyMulMask acc x ≤ 1200 * (q + 2) ^ 3 := by
      unfold costPolyMulMask
      have h1 : acc.size + 1 ≤ q + 2 := by omega
      have h2 : acc.size + x.size + 4 ≤ 2 * (q + 2) := by omega
      have h3 : (acc.size + x.size + 4) ^ 2 ≤ 4 * (q + 2) ^ 2 := by
        calc (acc.size + x.size + 4) ^ 2 ≤ (2 * (q + 2)) ^ 2 := Nat.pow_le_pow_left h2 2
          _ = 4 * (q + 2) ^ 2 := by ring
      have h4 := Nat.mul_le_mul h1 h3
      calc 300 * (acc.size + 1) * (acc.size + x.size + 4) ^ 2
          = 300 * ((acc.size + 1) * (acc.size + x.size + 4) ^ 2) := by ring
        _ ≤ 300 * ((q + 2) * (4 * (q + 2) ^ 2)) := Nat.mul_le_mul_left 300 h4
        _ = 1200 * (q + 2) ^ 3 := by ring
    have hS2 : DetSpec (progPolyMulMask rAcc rX rProd sub)
        (fun e => e rCoeffs = valOfFinVec valOfNat c ∧ e rK = valOfNat k' ∧
          e rX = valOfNat x ∧ e rIrred = valOfNat irred ∧ e rAcc = valOfNat acc)
        (fun _ e' => e' rCoeffs = valOfFinVec valOfNat c ∧ e' rK = valOfNat k' ∧
          e' rX = valOfNat x ∧ e' rIrred = valOfNat irred ∧ e' rProd = valOfNat prod)
        (fun _ => 1200 * (q + 2) ^ 3) := by
      refine detSpec_weaken (B' := fun _ => 1200 * (q + 2) ^ 3)
        (progPolyMulMask_spec rAcc rX rProd sub acc x (Or.inl (by omega)))
        (fun e hP => ⟨hP.2.2.2.2, hP.2.2.1⟩) ?_ (fun _ _ => hMulCost)
      intro e e' ⟨h1, h2, h3, h4, _⟩ hp hfr
      have hno : ∀ r, r < sub → r ≠ rProd → r ∉ (progPolyMulMask rAcc rX rProd sub).mods := by
        intro r hr1 hr2 hm
        rcases progPolyMulMask_mods rAcc rX rProd sub r hm with rfl | ⟨ha, _⟩ <;> omega
      exact ⟨by rw [hfr rCoeffs (hno _ (by omega) (by omega))]; exact h1,
        by rw [hfr rK (hno _ (by omega) (by omega))]; exact h2,
        by rw [hfr rX (hno _ (by omega) (by omega))]; exact h3,
        by rw [hfr rIrred (hno _ (by omega) (by omega))]; exact h4, hp⟩
    have hModCost : costPolyModMask prod irred ≤ 6500 * (q + 2) ^ 3 := by
      unfold costPolyModMask
      have h1 : prod.size + 1 ≤ 2 * (q + 2) := by omega
      have h2 : irred.size + 4 ≤ 3 * (q + 2) := by omega
      have h3 : (irred.size + 4) ^ 2 ≤ 9 * (q + 2) ^ 2 := by
        calc (irred.size + 4) ^ 2 ≤ (3 * (q + 2)) ^ 2 := Nat.pow_le_pow_left h2 2
          _ = 9 * (q + 2) ^ 2 := by ring
      have h4 : prod.size + (irred.size + 4) ^ 2 ≤ 10 * (q + 2) ^ 2 := by
        have : prod.size ≤ (q + 2) ^ 2 := by nlinarith
        omega
      have h5 := Nat.mul_le_mul h1 h4
      have h6 : 9 * (q + 2) ^ 2 ≤ 9 * (q + 2) ^ 3 :=
        Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by omega) (by decide))
      calc 300 * (prod.size + 1) * (prod.size + (irred.size + 4) ^ 2) + 50 * (irred.size + 4) ^ 2
          = 300 * ((prod.size + 1) * (prod.size + (irred.size + 4) ^ 2)) + 50 * (irred.size + 4) ^ 2 := by ring
        _ ≤ 300 * (2 * (q + 2) * (10 * (q + 2) ^ 2)) + 50 * (9 * (q + 2) ^ 3) :=
            Nat.add_le_add (Nat.mul_le_mul_left 300 h5) (Nat.mul_le_mul_left 50 (le_trans h3 h6))
        _ = 6450 * (q + 2) ^ 3 := by ring
        _ ≤ 6500 * (q + 2) ^ 3 := Nat.mul_le_mul_right _ (by decide)
    have hS3 : DetSpec (progPolyModMask rProd rIrred rRem sub)
        (fun e => e rCoeffs = valOfFinVec valOfNat c ∧ e rK = valOfNat k' ∧
          e rX = valOfNat x ∧ e rIrred = valOfNat irred ∧ e rProd = valOfNat prod)
        (fun _ e' => e' rCoeffs = valOfFinVec valOfNat c ∧ e' rK = valOfNat k' ∧
          e' rX = valOfNat x ∧ e' rIrred = valOfNat irred ∧ e' rRem = valOfNat rem)
        (fun _ => 6500 * (q + 2) ^ 3) := by
      refine detSpec_weaken (B' := fun _ => 6500 * (q + 2) ^ 3)
        (progPolyModMask_spec rProd rIrred rRem sub prod irred (Or.inl (by omega)))
        (fun e hP => ⟨hP.2.2.2.2, hP.2.2.2.1⟩) ?_ (fun _ _ => hModCost)
      intro e e' ⟨h1, h2, h3, h4, _⟩ hp hfr
      have hno : ∀ r, r < sub → r ≠ rRem → r ∉ (progPolyModMask rProd rIrred rRem sub).mods := by
        intro r hr1 hr2 hm
        rcases progPolyModMask_mods rProd rIrred rRem sub r hm with rfl | ⟨ha, _⟩ <;> omega
      exact ⟨by rw [hfr rCoeffs (hno _ (by omega) (by omega))]; exact h1,
        by rw [hfr rK (hno _ (by omega) (by omega))]; exact h2,
        by rw [hfr rX (hno _ (by omega) (by omega))]; exact h3,
        by rw [hfr rIrred (hno _ (by omega) (by omega))]; exact h4, hp⟩
    have hS4 : DetSpec (.assign rCoeff (.get (.var rCoeffs) (.var rK)))
        (fun e => e rCoeffs = valOfFinVec valOfNat c ∧ e rK = valOfNat k' ∧
          e rX = valOfNat x ∧ e rIrred = valOfNat irred ∧ e rRem = valOfNat rem)
        (fun _ e' => e' rCoeffs = valOfFinVec valOfNat c ∧ e' rK = valOfNat k' ∧
          e' rX = valOfNat x ∧ e' rIrred = valOfNat irred ∧ e' rRem = valOfNat rem ∧
          e' rCoeff = valOfNat cf)
        (fun _ => 2 * m * (q + 3) + 2 * m + 10) := by
      refine detSpec_weaken (detSpec_assign_const rCoeff _ _ (fun _ => valOfNat cf)
        (2 * m * (q + 3) + 2 * m + 10)
        (fun e hP => (evalExpr_get_valOfFinVec valOfNat c e (.var rCoeffs) (.var rK) hk'lt hP.1 hP.2.1).1)
        (fun e hP => by
          have hc := (evalExpr_get_valOfFinVec valOfNat c e (.var rCoeffs) (.var rK) hk'lt hP.1 hP.2.1).2
          have hassoc : 2 * m * (q + 3) = 2 * (m * (q + 3)) := Nat.mul_assoc 2 m (q + 3)
          rw [hc]; simp only [evalExpr, hP.1, hP.2.1, bitLen_valOfNat]; omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨h1, h2, h3, h4, h5⟩ he' _
      exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
        by rw [he', envSet_ne _ (by omega)]; exact h2,
        by rw [he', envSet_ne _ (by omega)]; exact h3,
        by rw [he', envSet_ne _ (by omega)]; exact h4,
        by rw [he', envSet_ne _ (by omega)]; exact h5, by rw [he', envSet_self]⟩
    have hXorCost : costXorNat rem cf ≤ 240 * (q + 2) ^ 3 := by
      unfold costXorNat
      have h1 : rem.size + cf.size + 4 ≤ 2 * (q + 2) := by omega
      have h2 : (rem.size + cf.size + 4) ^ 2 ≤ 4 * (q + 2) ^ 2 := by
        calc (rem.size + cf.size + 4) ^ 2 ≤ (2 * (q + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 4 * (q + 2) ^ 2 := by ring
      have h3 : (q + 2) ^ 2 ≤ (q + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith
    have hS5 : DetSpec (progXorNat rRem rCoeff rAcc sub)
        (fun e => e rCoeffs = valOfFinVec valOfNat c ∧ e rK = valOfNat k' ∧
          e rX = valOfNat x ∧ e rIrred = valOfNat irred ∧ e rRem = valOfNat rem ∧
          e rCoeff = valOfNat cf)
        (fun _ e' => Inv e' ∧ V e' < V env)
        (fun _ => 240 * (q + 2) ^ 3) := by
      refine detSpec_weaken (B' := fun _ => 240 * (q + 2) ^ 3)
        (progXorNat_spec rRem rCoeff rAcc sub rem cf (Or.inl (by omega)))
        (fun e hP => ⟨hP.2.2.2.2.1, hP.2.2.2.2.2⟩) ?_ (fun _ _ => hXorCost)
      intro e e' ⟨h1, h2, h3, h4, _, _⟩ hp hfr
      have hno : ∀ r, r < sub → r ≠ rAcc → r ∉ (progXorNat rRem rCoeff rAcc sub).mods := by
        intro r hr1 hr2 hm
        rcases progXorNat_mods rRem rCoeff rAcc sub r hm with rfl | ⟨ha, _⟩ <;> omega
      have hH' : kfHornerAux irred x a k' acc' = CompilerMath.kfPolyEvalMask q m c x := by
        rw [hkeq] at hH
        simpa [kfHornerAux, a, dif_pos hk'lt, prod, rem, cf, acc'] using hH
      refine ⟨⟨k', acc', by omega, hacc'_lt,
        by rw [hfr rCoeffs (hno _ (by omega) (by omega))]; exact h1,
        by rw [hfr rK (hno _ (by omega) (by omega))]; exact h2,
        by rw [hfr rX (hno _ (by omega) (by omega))]; exact h3,
        by rw [hfr rIrred (hno _ (by omega) (by omega))]; exact h4,
        hp, hH'⟩, ?_⟩
      simp only [V, hfr rK (hno _ (by omega) (by omega)), h2, hK, natOfVal_valOfNat]
      omega
    have h45 := detSpec_seq_const hS4 hS5
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    have h345 := detSpec_seq_const hS3 h45
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    have h2345 := detSpec_seq_const hS2 h345
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    have h12345 := detSpec_seq_const hS1 h2345
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    exact detSpec_weaken (B' := fun _ => B_step) h12345 (fun _ h => h) (fun _ _ _ hp _ => hp)
      (fun _ _ => by
        dsimp only [B_step]
        have hlin : (2 * m + 12) + (2 * m * (q + 3) + 2 * m + 10) + 4 ≤ 12 * (m + 1) * (q + 2) := by
          nlinarith only [hq]
        omega) env ⟨hC, hK, hX, hIr, hAcc⟩
  have hWhile := detSpec_while_const (.var rK) _ Inv V m B_step (m + 2)
    (fun env ⟨k, _, hkm, _, _, hK, _, _, _, _⟩ => by simp [V, hK, hkm])
    hBody
    (fun env ⟨k, _, hkm, _, _, hK, _, _, _, _⟩ _ => by
      have := le_trans (nat_size_le_self k) hkm
      simp [evalExpr, hK, valOfNat]; omega)
    (fun env ⟨k, _, hkm, _, _, hK, _, _, _, _⟩ _ => by
      have := le_trans (nat_size_le_self k) hkm
      simp [evalExpr, hK, valOfNat]; omega)
  have hI1 : DetSpec (.assign rCoeffs (.var coeffsReg))
      (fun env => env coeffsReg = valOfFinVec valOfNat c ∧ env mReg = valOfNat m ∧
        env xReg = valOfNat x ∧ env irredReg = valOfNat irred)
      (fun env env' => env' = envSet env rCoeffs (valOfFinVec valOfNat c)) (fun _ => 1 + m * (q + 3)) :=
    detSpec_assign_const rCoeffs _ _ (fun _ => valOfFinVec valOfNat c) (1 + m * (q + 3))
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1]; omega)
  have hI2 : DetSpec (.assign rK (.var mReg))
      (fun env => env rCoeffs = valOfFinVec valOfNat c ∧ env mReg = valOfNat m ∧
        env xReg = valOfNat x ∧ env irredReg = valOfNat irred)
      (fun env env' => env' = envSet env rK (valOfNat m)) (fun _ => m + 2) :=
    detSpec_assign_const rK _ _ (fun _ => valOfNat m) (m + 2)
      (fun env h => by simp [evalExpr, h.2.1]) (fun env h => by simp [evalExpr, h.2.1, valOfNat]; omega)
  have hI3 : DetSpec (.assign rX (.var xReg))
      (fun env => env rCoeffs = valOfFinVec valOfNat c ∧ env rK = valOfNat m ∧
        env xReg = valOfNat x ∧ env irredReg = valOfNat irred)
      (fun env env' => env' = envSet env rX (valOfNat x)) (fun _ => q + 2) :=
    detSpec_assign_const rX _ _ (fun _ => valOfNat x) (q + 2)
      (fun env h => by simp [evalExpr, h.2.2.1]) (fun env h => by simp [evalExpr, h.2.2.1, valOfNat]; omega)
  have hI4 : DetSpec (.assign rIrred (.var irredReg))
      (fun env => env rCoeffs = valOfFinVec valOfNat c ∧ env rK = valOfNat m ∧
        env rX = valOfNat x ∧ env irredReg = valOfNat irred)
      (fun env env' => env' = envSet env rIrred (valOfNat irred)) (fun _ => q + 4) :=
    detSpec_assign_const rIrred _ _ (fun _ => valOfNat irred) (q + 4)
      (fun env h => by simp [evalExpr, h.2.2.2])
      (fun env h => by simp only [evalExpr, h.2.2.2, bitLen_valOfNat, hIrredS]; omega)
  have hI5 : DetSpec (.assign rAcc (.const 0))
      (fun env => env rCoeffs = valOfFinVec valOfNat c ∧ env rK = valOfNat m ∧
        env rX = valOfNat x ∧ env rIrred = valOfNat irred)
      (fun env env' => env' = envSet env rAcc (valOfNat 0)) (fun _ => 2) :=
    detSpec_assign_const rAcc _ _ (fun _ => valOfNat 0) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hFin : DetSpec (.assign dst (.var rAcc))
      (fun env => Inv env ∧ (evalExpr env (.var rK)).1.toBool = false)
      (fun _ env' => env' dst = valOfNat (CompilerMath.kfPolyEvalMask q m c x)) (fun _ => q + 2) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rAcc) _
      (fun _ => valOfNat (CompilerMath.kfPolyEvalMask q m c x)) (q + 2)
      (fun env ⟨⟨k, acc, _, _, _, hK, _, _, hAcc, hH⟩, hkf⟩ => by
        have hk0 : k = 0 := by
          simp only [evalExpr, hK, toBool_valOfNat, decide_eq_false_iff_not, not_not] at hkf
          exact hkf
        subst hk0
        simp only [kfHornerAux] at hH
        rw [hH] at hAcc
        simpa [evalExpr] using hAcc)
      (fun env ⟨⟨_, acc, _, hacc_lt, _, _, _, _, hAcc, _⟩, _⟩ => by
        have := Nat.size_le.mpr hacc_lt
        simp [evalExpr, hAcc, valOfNat]; omega))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hWFin := detSpec_seq_const hWhile hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h5W := detSpec_seq_const hI5 hWFin
    (fun env env₁ ⟨h1, h2, h3, h4⟩ he₁ _ => ⟨m, 0, le_rfl, by positivity,
      by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_ne _ (by omega)]; exact h2,
      by rw [he₁, envSet_ne _ (by omega)]; exact h3,
      by rw [he₁, envSet_ne _ (by omega)]; exact h4,
      by rw [he₁, envSet_self], kfHornerAux_eq_kfPolyEvalMask hq0 c hc hx⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h45 := detSpec_seq_const hI4 h5W
    (fun env env₁ ⟨h1, h2, h3, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_ne _ (by omega)]; exact h2,
      by rw [he₁, envSet_ne _ (by omega)]; exact h3, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h34 := detSpec_seq_const hI3 h45
    (fun env env₁ ⟨h1, h2, _, h4⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_ne _ (by omega)]; exact h2, by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hirredReg ⟨by omega, by omega⟩)]; exact h4⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hI2 h34
    (fun env env₁ ⟨h1, _, h3, h4⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hxReg ⟨by omega, by omega⟩)]; exact h3,
      by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hirredReg ⟨by omega, by omega⟩)]; exact h4⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h23
    (fun env env₁ ⟨_, h2, h3, h4⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hmReg ⟨by omega, by omega⟩)]; exact h2,
      by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hxReg ⟨by omega, by omega⟩)]; exact h3,
      by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hirredReg ⟨by omega, by omega⟩)]; exact h4⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costKfPolyEval
  dsimp only [B_step]
  have hq3 : (q + 2) ≤ (q + 2) ^ 3 := Nat.le_self_pow (by decide) (q + 2)
  nlinarith

/-- Evaluate the `2^q`-entry sign vector `polySignVec q c` for one layer.
Uses 29 scratch registers `[base, base + 29)`. -/
def progEvalSignVec (coeffsReg mReg qReg irredReg dst base : ℕ) : DetProg :=
  let rCoeffs := base
  let rM := base + 1
  let rQ := base + 2
  let rIrred := base + 3
  let rN := base + 4
  let rX := base + 5
  let rVal := base + 6
  let rSg := base + 7
  let rOut := base + 8
  let sub := base + 9
  .assign rCoeffs (.var coeffsReg) ;;
  .assign rM (.var mReg) ;;
  .assign rQ (.var qReg) ;;
  .assign rIrred (.var irredReg) ;;
  .assign rN (.shiftL (.const 1) (.var rQ)) ;;
  .assign rOut .emptyArr ;;
  progFor rX rN (
    progKfPolyEval rCoeffs rM rX rIrred rVal sub ;;
    .ite (.mod (.var rVal) (.const 2))
      (.assign rSg (.const (-1)))
      (.assign rSg (.const 1)) ;;
    .assign rOut (.push (.var rOut) (.var rSg))
  ) ;;
  .assign dst (.var rOut)

lemma progEvalSignVec_mods (coeffsReg mReg qReg irredReg dst base : ℕ) :
    ∀ r ∈ (progEvalSignVec coeffsReg mReg qReg irredReg dst base).mods,
      r = dst ∨ InBlock r base 29 := by
  intro r hr
  simp only [progEvalSignVec, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | (rfl | hpe | (rfl | rfl) | rfl) | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progKfPolyEval_mods base (base + 1) (base + 5) (base + 3) (base + 6) (base + 9) r hpe
      with rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Bit-cost upper bound for `progEvalSignVec`. -/
def costEvalSignVec (q m : ℕ) : ℕ :=
  2 ^ q * (costKfPolyEval q m + 20 * 2 ^ q + 100 * (q + 2)) +
    100 * (m + 1) * (q + 2) + 100 * (q + 2)

theorem progEvalSignVec_spec (coeffsReg mReg qReg irredReg dst base q m : ℕ)
    (hq : 1 ≤ q) (c : Fin m → ℕ) (hc : ∀ j : Fin m, c j < 2 ^ q)
    (hmReg : OutBlock mReg base 29) (hqReg : OutBlock qReg base 29)
    (hirredReg : OutBlock irredReg base 29) :
    DetSpec (progEvalSignVec coeffsReg mReg qReg irredReg dst base)
      (fun env => env coeffsReg = valOfFinVec valOfNat c ∧ env mReg = valOfNat m ∧
        env qReg = valOfNat q ∧ env irredReg = valOfNat (CompilerMath.minIrredMask q))
      (fun _ env' => env' dst = valOfFinVec valOfInt (polySignVec q c))
      (fun _ => costEvalSignVec q m) := by
  unfold progEvalSignVec
  set rCoeffs := base
  set rM := base + 1
  set rQ := base + 2
  set rIrred := base + 3
  set rN := base + 4
  set rX := base + 5
  set rVal := base + 6
  set rSg := base + 7
  set rOut := base + 8
  set sub := base + 9
  set N := 2 ^ q
  set irred := CompilerMath.minIrredMask q
  have hq0 : q ≠ 0 := by omega
  have hIrredS : irred.size = q + 1 := minIrredMask_size hq
  have hNs : N.size = q + 1 := nat_size_two_pow q
  have hqs : q.size ≤ q := nat_size_le_self q
  have hms : m.size ≤ m := nat_size_le_self m
  have hcoeffs_bl : (valOfFinVec valOfNat c).bitLen ≤ 1 + m * (q + 3) := by
    have h := bitLen_valOfFinVec_le (enc := valOfNat) (f := c) (B := q + 2)
      (fun j => by
        have hs : (c j).size ≤ q := Nat.size_le.mpr (hc j)
        simp [bitLen_valOfNat]; omega)
    simpa [show 1 + (q + 2) = q + 3 by omega] using h
  set sgF : Fin N → Val := fun i => valOfInt (polySignVec q c i)
  have hsg_bl : ∀ i : Fin N, (sgF i).bitLen ≤ 3 := fun i => by
    rcases polySignVec_pm_one q c i with h | h <;> simp [sgF, h, nat_size_one]
  set Inv : ℕ → (ℕ → Val) → Prop := fun k env =>
    ∃ hk : k ≤ N, env rCoeffs = valOfFinVec valOfNat c ∧ env rM = valOfNat m ∧
      env rIrred = valOfNat irred ∧ env rOut = partialRow sgF k hk
  set body : DetProg :=
    progKfPolyEval rCoeffs rM rX rIrred rVal sub ;;
    .ite (.mod (.var rVal) (.const 2)) (.assign rSg (.const (-1))) (.assign rSg (.const 1)) ;;
    .assign rOut (.push (.var rOut) (.var rSg))
  set B_body : ℕ := costKfPolyEval q m + 10 * N + 20 * (q + 2)
  have hFor := detSpec_for rX rN N body Inv B_body (by omega)
    (by
      simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
      rintro (h | (h | h) | h)
      · rcases progKfPolyEval_mods rCoeffs rM rX rIrred rVal sub rX h with h1 | ⟨h1, _⟩ <;> omega
      · omega
      · omega
      · omega)
    (by
      simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
      rintro (h | (h | h) | h)
      · rcases progKfPolyEval_mods rCoeffs rM rX rIrred rVal sub rN h with h1 | ⟨h1, _⟩ <;> omega
      · omega
      · omega
      · omega)
    (fun k env v ⟨hk, h1, h2, h3, h4⟩ => ⟨hk,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3,
      by rw [envSet_ne _ (by omega)]; exact h4⟩)
    (fun k hk => by
      set v := CompilerMath.kfPolyEvalMask q m c k
      have hv_lt : v < 2 ^ q := CompilerMath.kfPolyEvalMask_lt hq0 m c k
      have hv_s : v.size ≤ q := Nat.size_le.mpr hv_lt
      have hpr_bl : (partialRow sgF k (le_of_lt hk)).bitLen ≤ 1 + 4 * N := by
        have h1 := bitLen_partialRow_le sgF k (le_of_lt hk) hsg_bl
        have h2 : k * (1 + 3) ≤ 4 * N := by omega
        omega
      have hS1 : DetSpec (progKfPolyEval rCoeffs rM rX rIrred rVal sub)
          (fun e => Inv k e ∧ e rX = valOfNat k ∧ e rN = valOfNat N)
          (fun _ e' => Inv k e' ∧ e' rVal = valOfNat v)
          (fun _ => costKfPolyEval q m) := by
        refine detSpec_weaken (progKfPolyEval_spec rCoeffs rM rX rIrred rVal sub q m hq c hc hk
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
          (fun e ⟨⟨_, hC, hM, hIr, _⟩, hX, _⟩ => ⟨hC, hM, hX, hIr⟩) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hk', hC, hM, hIr, hO⟩, _, _⟩ hp hfr
        have hno : ∀ r, r < sub → r ≠ rVal →
            r ∉ (progKfPolyEval rCoeffs rM rX rIrred rVal sub).mods := by
          intro r hr1 hr2 hm
          rcases progKfPolyEval_mods rCoeffs rM rX rIrred rVal sub r hm with rfl | ⟨ha, _⟩ <;> omega
        exact ⟨⟨hk', by rw [hfr rCoeffs (hno _ (by omega) (by omega))]; exact hC,
          by rw [hfr rM (hno _ (by omega) (by omega))]; exact hM,
          by rw [hfr rIrred (hno _ (by omega) (by omega))]; exact hIr,
          by rw [hfr rOut (hno _ (by omega) (by omega))]; exact hO⟩, hp⟩
      have hModEval : ∀ e, e rVal = valOfNat v →
          (evalExpr e (.mod (.var rVal) (.const 2))).1 = valOfNat (v % 2) ∧
          (evalExpr e (.mod (.var rVal) (.const 2))).2 ≤ 5 * q + 15 := by
        intro e hV
        have h2na : (2 : ℤ).natAbs = 2 := by decide
        simp only [evalExpr, hV, valOfNat, Val.bitLen_int, Int.natAbs_natCast, h2na, nat_size_two]
        exact ⟨by congr 1, by omega⟩
      have hS2 : DetSpec
          (.ite (.mod (.var rVal) (.const 2)) (.assign rSg (.const (-1))) (.assign rSg (.const 1)))
          (fun e => Inv k e ∧ e rVal = valOfNat v)
          (fun _ e' => Inv k e' ∧ e' rSg = sgF ⟨k, hk⟩)
          (fun _ => (5 * q + 15) + max 4 4) := by
        refine detSpec_ite_const (Bg := 5 * q + 15) (fun e hP => (hModEval e hP.2).2) ?_ ?_
        · refine detSpec_weaken (detSpec_assign_const rSg (.const (-1)) _ (fun _ => valOfInt (-1)) 4
            (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, Int.natAbs_neg, Int.natAbs_one, nat_size_one]))
            (fun _ h => h) ?_ (fun _ _ => le_rfl)
          intro e e' ⟨⟨⟨hk', hC, hM, hIr, hO⟩, hV⟩, hmt⟩ he' _
          obtain ⟨hme, _⟩ := hModEval e hV
          rw [hme] at hmt
          have hodd : v % 2 = 1 := by simp [toBool_valOfNat] at hmt; omega
          have htb : v.testBit 0 = true := by rw [Nat.testBit_zero]; simp [hodd]
          refine ⟨⟨hk', by rw [he', envSet_ne _ (by omega)]; exact hC,
            by rw [he', envSet_ne _ (by omega)]; exact hM,
            by rw [he', envSet_ne _ (by omega)]; exact hIr,
            by rw [he', envSet_ne _ (by omega)]; exact hO⟩, ?_⟩
          rw [he', envSet_self]
          have hodd' : CompilerMath.kfPolyEvalMask q m c k % 2 = 1 := hodd
          simp [sgF, polySignVec, hodd']
        · refine detSpec_weaken (detSpec_assign_const rSg (.const 1) _ (fun _ => valOfInt 1) 4
            (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, Int.natAbs_one, nat_size_one]))
            (fun _ h => h) ?_ (fun _ _ => le_rfl)
          intro e e' ⟨⟨⟨hk', hC, hM, hIr, hO⟩, hV⟩, hmf⟩ he' _
          obtain ⟨hme, _⟩ := hModEval e hV
          rw [hme] at hmf
          have hev : v % 2 = 0 := by simp [toBool_valOfNat] at hmf; exact hmf
          refine ⟨⟨hk', by rw [he', envSet_ne _ (by omega)]; exact hC,
            by rw [he', envSet_ne _ (by omega)]; exact hM,
            by rw [he', envSet_ne _ (by omega)]; exact hIr,
            by rw [he', envSet_ne _ (by omega)]; exact hO⟩, ?_⟩
          rw [he', envSet_self]
          have hev' : CompilerMath.kfPolyEvalMask q m c k % 2 = 0 := hev
          simp [sgF, polySignVec, hev']
      have hS3 : DetSpec (.assign rOut (.push (.var rOut) (.var rSg)))
          (fun e => Inv k e ∧ e rSg = sgF ⟨k, hk⟩)
          (fun _ e' => Inv (k + 1) e')
          (fun _ => 8 * N + 10) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _
          (fun _ => partialRow sgF (k + 1) hk) (8 * N + 10)
          (fun e ⟨⟨_, _, _, _, hO⟩, hSg⟩ =>
            (evalExpr_push_partialRow sgF hk e (.var rOut) (.var rSg) hO hSg).1)
          (fun e ⟨⟨_, _, _, _, hO⟩, hSg⟩ => by
            have hc := (evalExpr_push_partialRow sgF hk e (.var rOut) (.var rSg) hO hSg).2
            have hsbl := hsg_bl ⟨k, hk⟩
            rw [hc]; simp only [evalExpr, hO, hSg]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, hC, hM, hIr, _⟩, _⟩ he' _
        exact ⟨hk, by rw [he', envSet_ne _ (by omega)]; exact hC,
          by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact hIr, by rw [he', envSet_self]⟩
      have h23 := detSpec_seq_const hS2 hS3
        (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h123 := detSpec_seq_const hS1 h23
        (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_weaken (B' := fun _ => B_body) h123 (fun _ h => h) (fun _ _ _ hp _ => hp)
        (fun _ _ => by dsimp only [B_body]; omega))
  have hI1 : DetSpec (.assign rCoeffs (.var coeffsReg))
      (fun env => env coeffsReg = valOfFinVec valOfNat c ∧ env mReg = valOfNat m ∧
        env qReg = valOfNat q ∧ env irredReg = valOfNat irred)
      (fun env env' => env' = envSet env rCoeffs (valOfFinVec valOfNat c)) (fun _ => 1 + m * (q + 3)) :=
    detSpec_assign_const rCoeffs _ _ (fun _ => valOfFinVec valOfNat c) (1 + m * (q + 3))
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1]; omega)
  have hI2 : DetSpec (.assign rM (.var mReg))
      (fun env => env rCoeffs = valOfFinVec valOfNat c ∧ env mReg = valOfNat m ∧
        env qReg = valOfNat q ∧ env irredReg = valOfNat irred)
      (fun env env' => env' = envSet env rM (valOfNat m)) (fun _ => m + 2) :=
    detSpec_assign_const rM _ _ (fun _ => valOfNat m) (m + 2)
      (fun env h => by simp [evalExpr, h.2.1]) (fun env h => by simp [evalExpr, h.2.1, valOfNat]; omega)
  have hI3 : DetSpec (.assign rQ (.var qReg))
      (fun env => env rCoeffs = valOfFinVec valOfNat c ∧ env rM = valOfNat m ∧
        env qReg = valOfNat q ∧ env irredReg = valOfNat irred)
      (fun env env' => env' = envSet env rQ (valOfNat q)) (fun _ => q + 2) :=
    detSpec_assign_const rQ _ _ (fun _ => valOfNat q) (q + 2)
      (fun env h => by simp [evalExpr, h.2.2.1]) (fun env h => by simp [evalExpr, h.2.2.1, valOfNat]; omega)
  have hI4 : DetSpec (.assign rIrred (.var irredReg))
      (fun env => env rCoeffs = valOfFinVec valOfNat c ∧ env rM = valOfNat m ∧
        env rQ = valOfNat q ∧ env irredReg = valOfNat irred)
      (fun env env' => env' = envSet env rIrred (valOfNat irred)) (fun _ => q + 4) :=
    detSpec_assign_const rIrred _ _ (fun _ => valOfNat irred) (q + 4)
      (fun env h => by simp [evalExpr, h.2.2.2])
      (fun env h => by simp [evalExpr, h.2.2.2, valOfNat, hIrredS])
  have hI5 : DetSpec (.assign rN (.shiftL (.const 1) (.var rQ)))
      (fun env => env rCoeffs = valOfFinVec valOfNat c ∧ env rM = valOfNat m ∧
        env rQ = valOfNat q ∧ env rIrred = valOfNat irred)
      (fun env env' => env' = envSet env rN (valOfNat N)) (fun _ => 2 * q + 10) :=
    detSpec_assign_const rN _ _ (fun _ => valOfNat N) (2 * q + 10)
      (fun env h => by
        obtain ⟨hv, _⟩ := evalExpr_shiftL_int env (.const 1) (.var rQ) 1 q rfl h.2.2.1
        simpa [N, valOfInt, valOfNat] using hv)
      (fun env h => by
        obtain ⟨_, hc⟩ := evalExpr_shiftL_int env (.const 1) (.var rQ) 1 q rfl h.2.2.1
        rw [hc]
        simp only [evalExpr, h.2.2.1, valOfInt, valOfNat, Val.bitLen_int, Int.natAbs_one,
          Int.natAbs_natCast, nat_size_one]; omega)
  have hI6 : DetSpec (.assign rOut .emptyArr)
      (fun env => env rCoeffs = valOfFinVec valOfNat c ∧ env rM = valOfNat m ∧
        env rIrred = valOfNat irred ∧ env rN = valOfNat N)
      (fun env env' => env' = envSet env rOut (.arr [])) (fun _ => 1) :=
    detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun env => Inv N env ∧ env rX = valOfNat N ∧ env rN = valOfNat N)
      (fun _ env' => env' dst = valOfFinVec valOfInt (polySignVec q c)) (fun _ => 4 * N + 1) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _
      (fun _ => valOfFinVec valOfInt (polySignVec q c)) (4 * N + 1)
      (fun env ⟨⟨_, _, _, _, hO⟩, _, _⟩ => by
        change env rOut = partialRow (valOfInt ∘ polySignVec q c) N le_rfl at hO
        rw [partialRow_valOfFinVec valOfInt (polySignVec q c)] at hO
        simpa [evalExpr] using hO)
      (fun env ⟨⟨_, _, _, _, hO⟩, _, _⟩ => by
        have hbl := bitLen_partialRow_le sgF N le_rfl hsg_bl
        simp only [evalExpr, hO]; omega))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hForFin := detSpec_seq_const hFor hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h6F := detSpec_seq_const hI6 hForFin
    (fun env env₁ ⟨h1, h2, h3, h4⟩ he₁ _ =>
      ⟨⟨Nat.zero_le N, by rw [he₁, envSet_ne _ (by omega)]; exact h1,
        by rw [he₁, envSet_ne _ (by omega)]; exact h2,
        by rw [he₁, envSet_ne _ (by omega)]; exact h3, by rw [he₁, envSet_self]; rfl⟩,
        by rw [he₁, envSet_ne _ (by omega)]; exact h4⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h56 := detSpec_seq_const hI5 h6F
    (fun env env₁ ⟨h1, h2, _, h4⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_ne _ (by omega)]; exact h2,
      by rw [he₁, envSet_ne _ (by omega)]; exact h4, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h45 := detSpec_seq_const hI4 h56
    (fun env env₁ ⟨h1, h2, h3, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_ne _ (by omega)]; exact h2,
      by rw [he₁, envSet_ne _ (by omega)]; exact h3, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h34 := detSpec_seq_const hI3 h45
    (fun env env₁ ⟨h1, h2, _, h4⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_ne _ (by omega)]; exact h2, by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hirredReg ⟨by omega, by omega⟩)]; exact h4⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hI2 h34
    (fun env env₁ ⟨h1, _, h3, h4⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hqReg ⟨by omega, by omega⟩)]; exact h3,
      by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hirredReg ⟨by omega, by omega⟩)]; exact h4⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h23
    (fun env env₁ ⟨_, h2, h3, h4⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hmReg ⟨by omega, by omega⟩)]; exact h2,
      by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hqReg ⟨by omega, by omega⟩)]; exact h3,
      by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hirredReg ⟨by omega, by omega⟩)]; exact h4⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costEvalSignVec
  dsimp only [B_body]
  rw [hNs]
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  change _ ≤ N * (costKfPolyEval q m + 20 * N + 100 * (q + 2)) + 100 * (m + 1) * (q + 2) + 100 * (q + 2)
  nlinarith

/-! ### Section 6: Diagonal sign matrix construction and left sign-layer multiplication -/

/-- Build the `N × N` diagonal integer matrix `Matrix.diagonal s` from an `N`-element sign array.
Uses 7 scratch registers `[base, base + 7)`. -/
def progDiagMat (signsReg dst base : ℕ) : DetProg :=
  let rSigns := base
  let rN := base + 1
  let rI := base + 2
  let rJ := base + 3
  let rSg := base + 4
  let rRow := base + 5
  let rOut := base + 6
  .assign rSigns (.var signsReg) ;;
  .assign rN (.len (.var rSigns)) ;;
  .assign rOut .emptyArr ;;
  progFor rI rN (
    .assign rSg (.get (.var rSigns) (.var rI)) ;;
    .assign rRow .emptyArr ;;
    progFor rJ rN (
      .ite (.eq (.var rI) (.var rJ))
        (.assign rRow (.push (.var rRow) (.var rSg)))
        (.assign rRow (.push (.var rRow) (.const 0)))
    ) ;;
    .assign rOut (.push (.var rOut) (.var rRow))
  ) ;;
  .assign dst (.var rOut)

lemma progDiagMat_mods (signsReg dst base : ℕ) :
    ∀ r ∈ (progDiagMat signsReg dst base).mods, r = dst ∨ InBlock r base 7 := by
  intro r hr
  simp only [progDiagMat, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | (rfl | rfl | rfl | (rfl | (rfl | rfl)) | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progDiagMat`. -/
def costDiagMat (N : ℕ) : ℕ :=
  80 * (N + 1) ^ 3 * (N.size + 4)

theorem progDiagMat_spec (signsReg dst base N : ℕ) (s : Fin N → ℤ)
    (hs : ∀ i : Fin N, s i = 1 ∨ s i = -1) :
    DetSpec (progDiagMat signsReg dst base)
      (fun env => env signsReg = valOfFinVec valOfInt s)
      (fun _ env' => env' dst = valOfIntMat (Matrix.diagonal s))
      (fun _ => costDiagMat N) := by
  unfold progDiagMat
  set rSigns := base
  set rN := base + 1
  set rI := base + 2
  set rJ := base + 3
  set rSg := base + 4
  set rRow := base + 5
  set rOut := base + 6
  set D := Matrix.diagonal s
  have hSb : ∀ i : Fin N, (s i).natAbs.size ≤ 1 := fun i => by
    rcases hs i with h | h <;> rw [h] <;> decide
  have hDb : ∀ i j : Fin N, (D i j).natAbs.size ≤ 1 := fun i j => by
    have h1 : intMatMaxBits D ≤ 1 := intMatMaxBits_diag_pm_one s hs
    have h2 : (D i j).natAbs.size ≤ intMatMaxBits D := natAbs_size_le_intMatMaxBits D i j
    exact le_trans h2 h1
  set R := 1 + 4 * N
  set M_sz := 1 + 2 * N + 4 * N * N
  have hSigns_bl : (valOfFinVec valOfInt s).bitLen ≤ R := by
    have := bitLen_valOfIntRow_le s hSb; omega
  have hRowD_bl : ∀ i : Fin N, (valOfFinVec valOfInt (D i)).bitLen ≤ R := fun i => by
    have := bitLen_valOfIntRow_le (D i) (hDb i); omega
  have hMatD_bl : (valOfIntMat D).bitLen ≤ M_sz := by
    have := bitLen_valOfIntMat_le D hDb
    have heq : 1 + 2 * N + N * N * (1 + 3) = M_sz := by dsimp only [M_sz]; ring
    omega
  set rowF : Fin N → Val := fun i => valOfFinVec valOfInt (D i)
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ N, env rSigns = valOfFinVec valOfInt s ∧ env rOut = partialRow rowF i hi
  set bodyJ : DetProg :=
    .ite (.eq (.var rI) (.var rJ))
      (.assign rRow (.push (.var rRow) (.var rSg)))
      (.assign rRow (.push (.var rRow) (.const 0)))
  set bodyI : DetProg :=
    .assign rSg (.get (.var rSigns) (.var rI)) ;;
    .assign rRow .emptyArr ;;
    progFor rJ rN bodyJ ;;
    .assign rOut (.push (.var rOut) (.var rRow))
  set B_in : ℕ := 2 * R + 4 * N.size + 20
  set B_forJ : ℕ := 1 + 2 + (N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10))) + (5 * N.size + 17))
  set B_outer : ℕ := 1 + (2 * R + 2 * N.size + 6) + (1 + 1 + (1 + B_forJ + (2 * M_sz + 2 * R)))
  have hForI := detSpec_for rI rN N bodyI OuterInv B_outer (by omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (fun i env v ⟨hi, h1, h2⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact h1, by rw [envSet_ne _ (by omega)]; exact h2⟩)
    (fun i hi => by
      set iF : Fin N := ⟨i, hi⟩
      set colF : Fin N → Val := fun j => valOfInt (D iF j)
      have his : i.size ≤ N.size := nat_size_mono (le_of_lt hi)
      have hsg_bl : (valOfInt (s iF)).bitLen ≤ 3 := by
        have := hSb iF; simp [bitLen_valOfInt]; omega
      have hcol_bl : ∀ j : Fin N, (colF j).bitLen ≤ 3 := fun j => by
        have := hDb iF j; simp [colF, bitLen_valOfInt]; omega
      have hG1 : DetSpec (.assign rSg (.get (.var rSigns) (.var rI)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rN = valOfNat N)
          (fun _ e' => OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rN = valOfNat N ∧
            e' rSg = valOfInt (s iF))
          (fun _ => 2 * R + 2 * N.size + 6) := by
        refine detSpec_weaken (detSpec_assign_const rSg _ _ (fun _ => valOfInt (s iF))
          (2 * R + 2 * N.size + 6)
          (fun e ⟨⟨_, hS, _⟩, hI, _⟩ =>
            (evalExpr_get_valOfFinVec valOfInt s e (.var rSigns) (.var rI) hi hS hI).1)
          (fun e ⟨⟨_, hS, _⟩, hI, _⟩ => by
            have hc := (evalExpr_get_valOfFinVec valOfInt s e (.var rSigns) (.var rI) hi hS hI).2
            rw [hc]; simp only [evalExpr, hS, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hS, hO⟩, hI, hN⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hS,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hN, by rw [he', envSet_self]⟩
      have hG2 : DetSpec (.assign rRow .emptyArr)
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rN = valOfNat N ∧
            e rSg = valOfInt (s iF))
          (fun _ e' => (OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rSg = valOfInt (s iF) ∧
            e' rRow = partialRow colF 0 (Nat.zero_le N)) ∧ e' rN = valOfNat N)
          (fun _ => 1) := by
        refine detSpec_weaken (detSpec_assign_const rRow .emptyArr _ (fun _ => .arr []) 1
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hS, hO⟩, hI, hN, hSg⟩ he' _
        exact ⟨⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hS,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hSg,
          by rw [he', envSet_self]; rfl⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hN⟩
      set InnerInv : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ N, OuterInv i e ∧ e rI = valOfNat i ∧ e rSg = valOfInt (s iF) ∧
          e rRow = partialRow colF j hj
      have hForJ := detSpec_for rJ rN N bodyJ InnerInv B_in (by omega)
        (by simp [bodyJ, Stmt.mods]; omega) (by simp [bodyJ, Stmt.mods]; omega)
        (fun j e v ⟨hj, ⟨hi', hS, hO⟩, hI, hSg, hR⟩ => ⟨hj,
          ⟨hi', by rw [envSet_ne _ (by omega)]; exact hS,
            by rw [envSet_ne _ (by omega)]; exact hO⟩,
          by rw [envSet_ne _ (by omega)]; exact hI,
          by rw [envSet_ne _ (by omega)]; exact hSg,
          by rw [envSet_ne _ (by omega)]; exact hR⟩)
        (fun j hj => by
          have hjs : j.size ≤ N.size := nat_size_mono (le_of_lt hj)
          have hpr_bl : (partialRow colF j (le_of_lt hj)).bitLen ≤ R := by
            have h1 := bitLen_partialRow_le colF j (le_of_lt hj) hcol_bl
            have h2 : j * (1 + 3) ≤ 4 * N := by omega
            omega
          have hEqEval : ∀ e, e rI = valOfNat i → e rJ = valOfNat j →
              (evalExpr e (.eq (.var rI) (.var rJ))).1 = .int (if i = j then 1 else 0) ∧
              (evalExpr e (.eq (.var rI) (.var rJ))).2 ≤ 4 * N.size + 10 := by
            intro e hI hJ
            simp only [evalExpr, hI, hJ, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
            constructor
            · by_cases hij : i = j
              · subst hij; simp
              · have hne : Val.int (i : ℤ) ≠ Val.int (j : ℤ) :=
                  fun h => hij (Int.ofNat.inj (Val.int.inj h))
                rw [if_neg hne, if_neg hij]
            · omega
          refine detSpec_weaken (B' := fun _ => B_in)
            (detSpec_ite_const (Bg := 4 * N.size + 10)
              (fun e ⟨⟨_, _, hI, _, _⟩, hJ, _⟩ => (hEqEval e hI hJ).2) ?_ ?_)
            (fun _ h => h) (fun _ _ _ hp _ => hp)
            (fun _ _ => by dsimp only [B_in]; rw [max_eq_left (by omega : 2 * R + 6 ≤ 2 * R + 8)]; omega)
          · refine detSpec_weaken (detSpec_assign_const rRow _ _
              (fun _ => partialRow colF (j + 1) hj) (2 * R + 8)
              (fun e ⟨⟨⟨_, _, hI, hSg, hR⟩, hJ, _⟩, hct⟩ => by
                obtain ⟨heq, _⟩ := hEqEval e hI hJ
                rw [heq] at hct
                have hij : i = j := by by_contra hne; simp [hne] at hct
                have hcol : valOfInt (s iF) = colF ⟨j, hj⟩ := by
                  have hfeq : iF = ⟨j, hj⟩ := Fin.ext hij
                  simp [colF, D, hfeq]
                exact (evalExpr_push_partialRow colF hj e (.var rRow) (.var rSg) hR
                  (by simpa [evalExpr, hcol] using hSg)).1)
              (fun e ⟨⟨⟨_, _, hI, hSg, hR⟩, hJ, _⟩, hct⟩ => by
                obtain ⟨heq, _⟩ := hEqEval e hI hJ
                rw [heq] at hct
                have hij : i = j := by by_contra hne; simp [hne] at hct
                have hcol : valOfInt (s iF) = colF ⟨j, hj⟩ := by
                  have hfeq : iF = ⟨j, hj⟩ := Fin.ext hij
                  simp [colF, D, hfeq]
                have hc := (evalExpr_push_partialRow colF hj e (.var rRow) (.var rSg) hR
                  (by simpa [evalExpr, hcol] using hSg)).2
                rw [hc]; simp only [evalExpr, hR, hSg, ← hcol]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨⟨_, ⟨hi', hS, hO⟩, hI, hSg, _⟩, _, _⟩, _⟩ he' _
            exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hS,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hI,
              by rw [he', envSet_ne _ (by omega)]; exact hSg, by rw [he', envSet_self]⟩
          · refine detSpec_weaken (detSpec_assign_const rRow _ _
              (fun _ => partialRow colF (j + 1) hj) (2 * R + 6)
              (fun e ⟨⟨⟨_, _, hI, _, hR⟩, hJ, _⟩, hcf⟩ => by
                obtain ⟨heq, _⟩ := hEqEval e hI hJ
                rw [heq] at hcf
                have hij : i ≠ j := by intro heq'; simp [heq'] at hcf
                have hcol : valOfInt 0 = colF ⟨j, hj⟩ := by
                  have hfne : iF ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
                  simp [colF, D, Matrix.diagonal_apply_ne _ hfne]
                exact (evalExpr_push_partialRow colF hj e (.var rRow) (.const 0) hR hcol).1)
              (fun e ⟨⟨⟨_, _, hI, _, hR⟩, hJ, _⟩, hcf⟩ => by
                obtain ⟨heq, _⟩ := hEqEval e hI hJ
                rw [heq] at hcf
                have hij : i ≠ j := by intro heq'; simp [heq'] at hcf
                have hcol : valOfInt 0 = colF ⟨j, hj⟩ := by
                  have hfne : iF ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
                  simp [colF, D, Matrix.diagonal_apply_ne _ hfne]
                have hc := (evalExpr_push_partialRow colF hj e (.var rRow) (.const 0) hR hcol).2
                rw [hc]; simp only [evalExpr, hR, ← hcol, bitLen_valOfInt, Int.natAbs_zero,
                  Nat.size_zero]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨⟨_, ⟨hi', hS, hO⟩, hI, hSg, _⟩, _, _⟩, _⟩ he' _
            exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hS,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hI,
              by rw [he', envSet_ne _ (by omega)]; exact hSg, by rw [he', envSet_self]⟩)
      have hG4 : DetSpec (.assign rOut (.push (.var rOut) (.var rRow)))
          (fun e => InnerInv N e ∧ e rJ = valOfNat N ∧ e rN = valOfNat N)
          (fun _ e' => OuterInv (i + 1) e')
          (fun _ => 2 * M_sz + 2 * R) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _
          (fun _ => partialRow rowF (i + 1) hi) (2 * M_sz + 2 * R)
          (fun e ⟨⟨_, ⟨_, _, hO⟩, _, _, hR⟩, _, _⟩ => by
            have hrf : partialRow colF N le_rfl = rowF iF :=
              partialRow_valOfFinVec valOfInt (D iF)
            rw [hrf] at hR
            exact (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rRow) hO hR).1)
          (fun e ⟨⟨_, ⟨_, _, hO⟩, _, _, hR⟩, _, _⟩ => by
            have hrf : partialRow colF N le_rfl = rowF iF :=
              partialRow_valOfFinVec valOfInt (D iF)
            rw [hrf] at hR
            have hc := (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rRow) hO hR).2
            have hpo : (partialRow rowF i (le_of_lt hi)).bitLen ≤ M_sz := by
              have h1 := bitLen_partialRow_le rowF i (le_of_lt hi) hRowD_bl
              have h2 : i * (1 + R) ≤ N * (1 + R) := Nat.mul_le_mul_right _ (le_of_lt hi)
              have h3 : 1 + N * (1 + R) = M_sz := by dsimp only [R, M_sz]; ring
              omega
            have hrb : (rowF ⟨i, hi⟩).bitLen ≤ R := hRowD_bl ⟨i, hi⟩
            rw [hc]; simp only [evalExpr, hO, hR]; dsimp only [iF]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, ⟨_, hS, _⟩, _, _, _⟩, _, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact hS, by rw [he', envSet_self]⟩
      have h34 := detSpec_seq_const hForJ hG4
        (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h234 := detSpec_seq_const hG2 h34
        (fun _ _ _ ⟨⟨h1, h2, h3, h4⟩, h5⟩ _ => ⟨⟨Nat.zero_le N, h1, h2, h3, h4⟩, h5⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const hG1 h234
        (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
  have hI1 : DetSpec (.assign rSigns (.var signsReg))
      (fun env => env signsReg = valOfFinVec valOfInt s)
      (fun env env' => env' = envSet env rSigns (valOfFinVec valOfInt s)) (fun _ => R) :=
    detSpec_assign_const rSigns _ _ (fun _ => valOfFinVec valOfInt s) R
      (fun env h => by simp [evalExpr, h]) (fun env h => by simp [evalExpr, h]; omega)
  have hI2 : DetSpec (.assign rN (.len (.var rSigns)))
      (fun env => env rSigns = valOfFinVec valOfInt s)
      (fun env env' => env' = envSet env rN (valOfNat N)) (fun _ => 2 * R) :=
    detSpec_assign_const rN _ _ (fun _ => valOfNat N) (2 * R)
      (fun env h => (evalExpr_len_valOfFinVec valOfInt s env (.var rSigns) h).1)
      (fun env h => by
        have hc := (evalExpr_len_valOfFinVec valOfInt s env (.var rSigns) h).2
        rw [hc]; simp only [evalExpr, h]; omega)
  have hI3 : DetSpec (.assign rOut .emptyArr)
      (fun env => env rSigns = valOfFinVec valOfInt s ∧ env rN = valOfNat N)
      (fun env env' => env' = envSet env rOut (.arr [])) (fun _ => 1) :=
    detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun env => OuterInv N env ∧ env rI = valOfNat N ∧ env rN = valOfNat N)
      (fun _ env' => env' dst = valOfIntMat D) (fun _ => M_sz) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfIntMat D) M_sz
      (fun env ⟨⟨_, _, hO⟩, _, _⟩ => by
        have hfull : partialRow rowF N le_rfl = valOfIntMat D :=
          partialRow_valOfFinVec (fun i : Fin N => valOfFinVec valOfInt (D i)) id
        rw [hfull] at hO; simpa [evalExpr] using hO)
      (fun env ⟨⟨_, _, hO⟩, _, _⟩ => by
        have hfull : partialRow rowF N le_rfl = valOfIntMat D :=
          partialRow_valOfFinVec (fun i : Fin N => valOfFinVec valOfInt (D i)) id
        rw [hfull] at hO; simp only [evalExpr, hO]; exact hMatD_bl))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hForFin := detSpec_seq_const hForI hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h3F := detSpec_seq_const hI3 hForFin
    (fun env env₁ ⟨h1, h2⟩ he₁ _ =>
      ⟨⟨Nat.zero_le N, by rw [he₁, envSet_ne _ (by omega)]; exact h1, by rw [he₁, envSet_self]; rfl⟩,
        by rw [he₁, envSet_ne _ (by omega)]; exact h2⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hI2 h3F
    (fun env env₁ h1 he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h23
    (fun _ _ _ he₁ _ => by rw [he₁, envSet_self])
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costDiagMat
  set S := N.size + 4
  set U1 := (N + 1) * S
  set U2 := (N + 1) ^ 2 * S
  set U3 := (N + 1) ^ 3 * S
  have hS4 : 4 ≤ S := by dsimp only [S]; omega
  have hN1_sq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by decide) (N + 1)
  have hN1_cu : (N + 1) ^ 2 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hU12 : U1 ≤ U2 := Nat.mul_le_mul_right S hN1_sq
  have hU23 : U2 ≤ U3 := Nat.mul_le_mul_right S hN1_cu
  have hS_U1 : S ≤ U1 := Nat.le_mul_of_pos_left S (by omega)
  have hS_U2 : S ≤ U2 := le_trans hS_U1 hU12
  have hS_U3 : S ≤ U3 := le_trans hS_U2 hU23
  have hR_le : R ≤ U1 := by
    have h1 : 1 + 4 * N ≤ 4 * (N + 1) := by omega
    have h2 : (N + 1) * 4 ≤ (N + 1) * S := Nat.mul_le_mul_left (N + 1) hS4
    dsimp only [R, U1]; omega
  have hR_U2 : R ≤ U2 := le_trans hR_le hU12
  have hR_U3 : R ≤ U3 := le_trans hR_U2 hU23
  have hM_le : M_sz ≤ U2 := by
    have h1 : 1 + 2 * N + 4 * N * N ≤ 4 * (N + 1) ^ 2 := by nlinarith
    have h2 : (N + 1) ^ 2 * 4 ≤ (N + 1) ^ 2 * S := Nat.mul_le_mul_left _ hS4
    dsimp only [M_sz, U2]; omega
  have hM_U3 : M_sz ≤ U3 := le_trans hM_le hU23
  have hIn_le : B_in ≤ 10 * U1 := by
    have h1 : 2 * N.size + 16 ≤ 4 * S := by dsimp only [S]; omega
    have h2 : 4 * S ≤ 4 * U1 := Nat.mul_le_mul_left 4 hS_U1
    dsimp only [B_in]; omega
  have hForJ_le : B_forJ ≤ 22 * U2 := by
    dsimp only [B_forJ]
    have h1 : 7 * N.size + 28 ≤ 7 * S := by dsimp only [S]; omega
    have h2 : 7 * S ≤ 7 * U1 := Nat.mul_le_mul_left 7 hS_U1
    have hin : (5 * N.size + 17) + (1 + B_in + (2 * N.size + 10)) ≤ 17 * U1 := by omega
    have hmul : N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10))) ≤ (N + 1) * (17 * U1) :=
      Nat.mul_le_mul (Nat.le_succ N) hin
    have hr : (N + 1) * (17 * U1) = 17 * U2 := by dsimp only [U1, U2]; ring
    have htail : 5 * N.size + 20 ≤ 5 * S := by dsimp only [S]; omega
    have htail2 : 5 * S ≤ 5 * U2 := Nat.mul_le_mul_left 5 hS_U2
    omega
  have hOuter_le : B_outer ≤ 32 * U2 := by
    dsimp only [B_outer]
    have h1 : 2 * N.size + 9 ≤ 3 * S := by dsimp only [S]; omega
    have h2 : 3 * S ≤ 3 * U2 := Nat.mul_le_mul_left 3 hS_U2
    omega
  have hForI_in : (5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10)) ≤ 39 * U2 := by
    have h1 : 7 * N.size + 28 ≤ 7 * S := by dsimp only [S]; omega
    have h2 : 7 * S ≤ 7 * U2 := Nat.mul_le_mul_left 7 hS_U2
    omega
  have hForI_mul : N * ((5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10))) ≤
      (N + 1) * (39 * U2) := Nat.mul_le_mul (Nat.le_succ N) hForI_in
  have hForI_r : (N + 1) * (39 * U2) = 39 * U3 := by dsimp only [U2, U3]; ring
  have htail : 5 * N.size + 25 ≤ 7 * S := by dsimp only [S]; omega
  have htail3 : 7 * S ≤ 7 * U3 := Nat.mul_le_mul_left 7 hS_U3
  have hGoal : 80 * (N + 1) ^ 3 * (N.size + 4) = 80 * U3 := by dsimp only [U3, S]; ring
  rw [hGoal]
  omega

/-- Left-multiply an `N × N` integer matrix by a diagonal sign vector `s : Fin N → {-1, 1}`.
Uses 9 scratch registers `[base, base + 9)`. -/
def progSignMulLeft (signsReg matReg dst base : ℕ) : DetProg :=
  let rSigns := base
  let rM := base + 1
  let rN := base + 2
  let rI := base + 3
  let rJ := base + 4
  let rSg := base + 5
  let rRow := base + 6
  let rNewRow := base + 7
  let rOut := base + 8
  .assign rSigns (.var signsReg) ;;
  .assign rM (.var matReg) ;;
  .assign rN (.len (.var rSigns)) ;;
  .assign rOut .emptyArr ;;
  progFor rI rN (
    .assign rSg (.get (.var rSigns) (.var rI)) ;;
    .assign rRow (.get (.var rM) (.var rI)) ;;
    .ite (.eq (.var rSg) (.const 1))
      (.assign rNewRow (.var rRow))
      (
        .assign rNewRow .emptyArr ;;
        progFor rJ rN (
          .assign rNewRow (.push (.var rNewRow) (eNeg (.get (.var rRow) (.var rJ))))
        )
      ) ;;
    .assign rOut (.push (.var rOut) (.var rNewRow))
  ) ;;
  .assign dst (.var rOut)

lemma progSignMulLeft_mods (signsReg matReg dst base : ℕ) :
    ∀ r ∈ (progSignMulLeft signsReg matReg dst base).mods, r = dst ∨ InBlock r base 9 := by
  intro r hr
  simp only [progSignMulLeft, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl |
      (rfl | rfl | rfl | (rfl | (rfl | rfl | rfl)) | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progSignMulLeft`. -/
def costSignMulLeft (N b : ℕ) : ℕ :=
  80 * (N + 1) ^ 3 * (b + N.size + 6)

theorem progSignMulLeft_spec (signsReg matReg dst base N b : ℕ)
    (s : Fin N → ℤ) (hs : ∀ i : Fin N, s i = 1 ∨ s i = -1)
    (M : Matrix (Fin N) (Fin N) ℤ) (hb : intMatMaxBits M ≤ b)
    (hmatReg : OutBlock matReg base 9) :
    DetSpec (progSignMulLeft signsReg matReg dst base)
      (fun env => env signsReg = valOfFinVec valOfInt s ∧ env matReg = valOfIntMat M)
      (fun _ env' => env' dst = valOfIntMat (diagMulMat s M))
      (fun _ => costSignMulLeft N b) := by
  unfold progSignMulLeft
  set rSigns := base
  set rM := base + 1
  set rN := base + 2
  set rI := base + 3
  set rJ := base + 4
  set rSg := base + 5
  set rRow := base + 6
  set rNewRow := base + 7
  set rOut := base + 8
  have hm_ne : matReg ≠ rSigns := outBlock_ne_inBlock hmatReg ⟨by omega, by omega⟩
  set C := diagMulMat s M
  have hMb : ∀ i j, (M i j).natAbs.size ≤ b :=
    fun i j => le_trans (natAbs_size_le_intMatMaxBits M i j) hb
  have hCb : ∀ i j, (C i j).natAbs.size ≤ b := fun i j =>
    le_trans (natAbs_size_le_intMatMaxBits C i j)
      (le_trans (intMatMaxBits_diagMulMat_pm_one s hs M) hb)
  have hSb : ∀ i : Fin N, (s i).natAbs.size ≤ 1 := fun i => by
    rcases hs i with h | h <;> rw [h] <;> decide
  set R := 1 + N * (b + 3)
  set Rs := 1 + 4 * N
  set M_sz := 1 + 2 * N + N * N * (b + 3)
  have hSigns_bl : (valOfFinVec valOfInt s).bitLen ≤ Rs := by
    have := bitLen_valOfIntRow_le s hSb; omega
  have hRowM_bl : ∀ i : Fin N, (valOfFinVec valOfInt (M i)).bitLen ≤ R :=
    fun i => bitLen_valOfIntRow_le (M i) (hMb i)
  have hRowC_bl : ∀ i : Fin N, (valOfFinVec valOfInt (C i)).bitLen ≤ R :=
    fun i => bitLen_valOfIntRow_le (C i) (hCb i)
  have hMatM_bl : (valOfIntMat M).bitLen ≤ M_sz := bitLen_valOfIntMat_le M hMb
  have hMatC_bl : (valOfIntMat C).bitLen ≤ M_sz := bitLen_valOfIntMat_le C hCb
  set rowF : Fin N → Val := fun i => valOfFinVec valOfInt (C i)
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ N, env rSigns = valOfFinVec valOfInt s ∧ env rM = valOfIntMat M ∧
      env rOut = partialRow rowF i hi
  set bodyJ : DetProg := .assign rNewRow (.push (.var rNewRow) (eNeg (.get (.var rRow) (.var rJ))))
  set negBranch : DetProg := .assign rNewRow .emptyArr ;; progFor rJ rN bodyJ
  set bodyI : DetProg :=
    .assign rSg (.get (.var rSigns) (.var rI)) ;;
    .assign rRow (.get (.var rM) (.var rI)) ;;
    .ite (.eq (.var rSg) (.const 1)) (.assign rNewRow (.var rRow)) negBranch ;;
    .assign rOut (.push (.var rOut) (.var rNewRow))
  set B_in : ℕ := 4 * R + 2 * N.size + 2 * b + 16
  set B_forJ : ℕ := 1 + 2 + (N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10))) + (5 * N.size + 17))
  set B_ite : ℕ := 12 + max R (1 + 1 + B_forJ)
  set B_outer : ℕ := 1 + (2 * Rs + 2 * N.size + 6) + (1 + (2 * M_sz + 2 * N.size + 6) +
    (1 + B_ite + (2 * M_sz + 2 * R)))
  have hForI := detSpec_for rI rN N bodyI OuterInv B_outer (by omega)
    (by simp [bodyI, negBranch, bodyJ, progFor_mods, Stmt.mods]; omega)
    (by simp [bodyI, negBranch, bodyJ, progFor_mods, Stmt.mods]; omega)
    (fun i env v ⟨hi, h1, h2, h3⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3⟩)
    (fun i hi => by
      set iF : Fin N := ⟨i, hi⟩
      set colF : Fin N → Val := fun j => valOfInt (C iF j)
      have his : i.size ≤ N.size := nat_size_mono (le_of_lt hi)
      have hcol_bl : ∀ j : Fin N, (colF j).bitLen ≤ b + 2 := fun j => by
        have := hCb iF j; simp [colF, bitLen_valOfInt]; omega
      have hG1 : DetSpec (.assign rSg (.get (.var rSigns) (.var rI)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rN = valOfNat N)
          (fun _ e' => OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rN = valOfNat N ∧
            e' rSg = valOfInt (s iF))
          (fun _ => 2 * Rs + 2 * N.size + 6) := by
        refine detSpec_weaken (detSpec_assign_const rSg _ _ (fun _ => valOfInt (s iF))
          (2 * Rs + 2 * N.size + 6)
          (fun e ⟨⟨_, hS, _, _⟩, hI, _⟩ =>
            (evalExpr_get_valOfFinVec valOfInt s e (.var rSigns) (.var rI) hi hS hI).1)
          (fun e ⟨⟨_, hS, _, _⟩, hI, _⟩ => by
            have hc := (evalExpr_get_valOfFinVec valOfInt s e (.var rSigns) (.var rI) hi hS hI).2
            rw [hc]; simp only [evalExpr, hS, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hS, hM, hO⟩, hI, hN⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hS,
          by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hN, by rw [he', envSet_self]⟩
      have hG2 : DetSpec (.assign rRow (.get (.var rM) (.var rI)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rN = valOfNat N ∧
            e rSg = valOfInt (s iF))
          (fun _ e' => OuterInv i e' ∧ e' rN = valOfNat N ∧
            e' rSg = valOfInt (s iF) ∧ e' rRow = valOfFinVec valOfInt (M iF))
          (fun _ => 2 * M_sz + 2 * N.size + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRow _ _ (fun _ => valOfFinVec valOfInt (M iF))
          (2 * M_sz + 2 * N.size + 6)
          (fun e ⟨⟨_, _, hM, _⟩, hI, _, _⟩ =>
            (evalExpr_get_valOfIntMat M e (.var rM) (.var rI) hi hM hI).1)
          (fun e ⟨⟨_, _, hM, _⟩, hI, _, _⟩ => by
            have hc := (evalExpr_get_valOfIntMat M e (.var rM) (.var rI) hi hM hI).2
            rw [hc]; simp only [evalExpr, hM, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hS, hM, hO⟩, _, hN, hSg⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hS,
          by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hN,
          by rw [he', envSet_ne _ (by omega)]; exact hSg, by rw [he', envSet_self]⟩
      have hEqEval : ∀ e, e rSg = valOfInt (s iF) →
          (evalExpr e (.eq (.var rSg) (.const 1))).1 = .int (if s iF = 1 then 1 else 0) ∧
          (evalExpr e (.eq (.var rSg) (.const 1))).2 ≤ 12 := by
        intro e hSg
        have hsgb := hSb iF
        simp only [evalExpr, hSg, valOfInt, Val.bitLen_int, Int.natAbs_one, nat_size_one]
        constructor
        · by_cases h1 : s iF = 1
          · rw [h1]; simp
          · have hne : Val.int (s iF) ≠ Val.int 1 := fun h => h1 (Val.int.inj h)
            rw [if_neg hne, if_neg h1]
        · omega
      have hG3 : DetSpec (.ite (.eq (.var rSg) (.const 1)) (.assign rNewRow (.var rRow)) negBranch)
          (fun e => OuterInv i e ∧ e rN = valOfNat N ∧
            e rSg = valOfInt (s iF) ∧ e rRow = valOfFinVec valOfInt (M iF))
          (fun _ e' => OuterInv i e' ∧ e' rNewRow = rowF iF)
          (fun _ => B_ite) := by
        refine detSpec_ite_const (Bg := 12) (fun e hP => (hEqEval e hP.2.2.1).2) ?_ ?_
        · refine detSpec_weaken (detSpec_assign_const rNewRow (.var rRow) _
            (fun _ => rowF iF) R
            (fun e ⟨⟨_, _, hSg, hR⟩, hct⟩ => by
              obtain ⟨heq, _⟩ := hEqEval e hSg
              rw [heq] at hct
              have hs1 : s iF = 1 := by by_contra hne; simp [hne] at hct
              have hrow_eq : M iF = C iF := by
                funext j; simp [C, diagMulMat, hs1]
              simpa [evalExpr, rowF, hrow_eq] using hR)
            (fun e ⟨⟨_, _, _, hR⟩, _⟩ => by
              have := hRowM_bl iF; simp only [evalExpr, hR]; exact this))
            (fun _ h => h) ?_ (fun _ _ => le_rfl)
          intro e e' ⟨⟨⟨hi', hS, hM, hO⟩, _, _, _⟩, _⟩ he' _
          exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hS,
            by rw [he', envSet_ne _ (by omega)]; exact hM,
            by rw [he', envSet_ne _ (by omega)]; exact hO⟩, by rw [he', envSet_self]⟩
        · have hNegInit : DetSpec (.assign rNewRow .emptyArr)
              (fun e => (OuterInv i e ∧ e rN = valOfNat N ∧
                e rSg = valOfInt (s iF) ∧ e rRow = valOfFinVec valOfInt (M iF)) ∧
                (evalExpr e (.eq (.var rSg) (.const 1))).1.toBool = false)
              (fun _ e' => (∃ hj : 0 ≤ N, OuterInv i e' ∧ e' rRow = valOfFinVec valOfInt (M iF) ∧
                s iF = -1 ∧ e' rNewRow = partialRow colF 0 hj) ∧ e' rN = valOfNat N)
              (fun _ => 1) := by
            refine detSpec_weaken (detSpec_assign_const rNewRow .emptyArr _ (fun _ => .arr []) 1
              (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨⟨hi', hS, hM, hO⟩, hN, hSg, hR⟩, hcf⟩ he' _
            obtain ⟨heq, _⟩ := hEqEval e hSg
            rw [heq] at hcf
            have hsne : s iF ≠ 1 := by intro h; simp [h] at hcf
            have hsm1 : s iF = -1 := by rcases hs iF with h | h; exact absurd h hsne; exact h
            exact ⟨⟨Nat.zero_le N,
              ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hS,
                by rw [he', envSet_ne _ (by omega)]; exact hM,
                by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hR,
              hsm1, by rw [he', envSet_self]; rfl⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hN⟩
          set NegInv : ℕ → (ℕ → Val) → Prop := fun j e =>
            ∃ hj : j ≤ N, OuterInv i e ∧ e rRow = valOfFinVec valOfInt (M iF) ∧
              s iF = -1 ∧ e rNewRow = partialRow colF j hj
          have hForJ := detSpec_for rJ rN N bodyJ NegInv B_in (by omega)
            (by simp [bodyJ, Stmt.mods]; omega) (by simp [bodyJ, Stmt.mods]; omega)
            (fun j e v ⟨hj, ⟨hi', hS, hM, hO⟩, hR, hsm, hNR⟩ => ⟨hj,
              ⟨hi', by rw [envSet_ne _ (by omega)]; exact hS,
                by rw [envSet_ne _ (by omega)]; exact hM,
                by rw [envSet_ne _ (by omega)]; exact hO⟩,
              by rw [envSet_ne _ (by omega)]; exact hR, hsm,
              by rw [envSet_ne _ (by omega)]; exact hNR⟩)
            (fun j hj => by
              have hjs : j.size ≤ N.size := nat_size_mono (le_of_lt hj)
              have hpr_bl : (partialRow colF j (le_of_lt hj)).bitLen ≤ R := by
                have h1 := bitLen_partialRow_le colF j (le_of_lt hj) hcol_bl
                have h2 : j * (1 + (b + 2)) ≤ N * (b + 3) :=
                  Nat.mul_le_mul (le_of_lt hj) (by omega)
                omega
              refine detSpec_weaken (detSpec_assign_const rNewRow _ _
                (fun _ => partialRow colF (j + 1) hj) B_in
                (fun e ⟨⟨_, _, hR, hsm, hNR⟩, hJ, _⟩ => by
                  obtain ⟨hv1, _⟩ := evalExpr_get_valOfFinVec valOfInt (M iF) e (.var rRow) (.var rJ) hj hR hJ
                  obtain ⟨hv2, _⟩ := evalExpr_neg_int e (.get (.var rRow) (.var rJ)) (M iF ⟨j, hj⟩) hv1
                  have hcol_eq : valOfInt (-M iF ⟨j, hj⟩) = colF ⟨j, hj⟩ := by
                    simp [colF, C, diagMulMat, hsm]
                  rw [hcol_eq] at hv2
                  exact (evalExpr_push_partialRow colF hj e (.var rNewRow) _ hNR hv2).1)
                (fun e ⟨⟨_, _, hR, hsm, hNR⟩, hJ, _⟩ => by
                  obtain ⟨hv1, hc1⟩ := evalExpr_get_valOfFinVec valOfInt (M iF) e (.var rRow) (.var rJ) hj hR hJ
                  obtain ⟨hv2, hc2⟩ := evalExpr_neg_int e (.get (.var rRow) (.var rJ)) (M iF ⟨j, hj⟩) hv1
                  have hcol_eq : valOfInt (-M iF ⟨j, hj⟩) = colF ⟨j, hj⟩ := by
                    simp [colF, C, diagMulMat, hsm]
                  rw [hcol_eq] at hv2
                  have hc3 := (evalExpr_push_partialRow colF hj e (.var rNewRow) _ hNR hv2).2
                  have hrm := hRowM_bl iF
                  have hmb := hMb iF ⟨j, hj⟩
                  have hcb := hcol_bl ⟨j, hj⟩
                  rw [hc3, hc2, hc1]
                  simp only [evalExpr, hR, hJ, hNR, bitLen_valOfNat, bitLen_valOfInt]
                  dsimp only [B_in]; omega))
                (fun _ h => h) ?_ (fun _ _ => le_rfl)
              intro e e' ⟨⟨_, ⟨hi', hS, hM, hO⟩, hR, hsm, _⟩, _, _⟩ he' _
              exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hS,
                by rw [he', envSet_ne _ (by omega)]; exact hM,
                by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
                by rw [he', envSet_ne _ (by omega)]; exact hR, hsm, by rw [he', envSet_self]⟩)
          exact detSpec_seq_const hNegInit hForJ (fun _ _ _ hp _ => hp)
            (fun _ _ _ _ _ ⟨⟨_, hOut, _, _, hNR⟩, _, _⟩ _ _ => by
              have hrf : partialRow colF N le_rfl = rowF iF :=
                partialRow_valOfFinVec valOfInt (C iF)
              rw [hrf] at hNR
              exact ⟨hOut, hNR⟩)
      have hG4 : DetSpec (.assign rOut (.push (.var rOut) (.var rNewRow)))
          (fun e => OuterInv i e ∧ e rNewRow = rowF iF)
          (fun _ e' => OuterInv (i + 1) e')
          (fun _ => 2 * M_sz + 2 * R) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _
          (fun _ => partialRow rowF (i + 1) hi) (2 * M_sz + 2 * R)
          (fun e ⟨⟨_, _, _, hO⟩, hNR⟩ =>
            (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rNewRow) hO hNR).1)
          (fun e ⟨⟨_, _, _, hO⟩, hNR⟩ => by
            have hc := (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rNewRow) hO hNR).2
            have hpo : (partialRow rowF i (le_of_lt hi)).bitLen ≤ M_sz := by
              have h1 := bitLen_partialRow_le rowF i (le_of_lt hi) hRowC_bl
              have h2 : i * (1 + R) ≤ N * (1 + R) := Nat.mul_le_mul_right _ (le_of_lt hi)
              have h3 : 1 + N * (1 + R) = M_sz := by dsimp only [R, M_sz]; ring
              omega
            have hrb : (rowF ⟨i, hi⟩).bitLen ≤ R := hRowC_bl ⟨i, hi⟩
            rw [hc]; simp only [evalExpr, hO, hNR]; dsimp only [iF]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, hS, hM, _⟩, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact hS,
          by rw [he', envSet_ne _ (by omega)]; exact hM, by rw [he', envSet_self]⟩
      have h34 := detSpec_seq_const hG3 hG4
        (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h234 := detSpec_seq_const hG2 h34
        (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const hG1 h234
        (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
  have hI1 : DetSpec (.assign rSigns (.var signsReg))
      (fun env => env signsReg = valOfFinVec valOfInt s ∧ env matReg = valOfIntMat M)
      (fun env env' => env' = envSet env rSigns (valOfFinVec valOfInt s)) (fun _ => Rs) :=
    detSpec_assign_const rSigns _ _ (fun _ => valOfFinVec valOfInt s) Rs
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1]; omega)
  have hI2 : DetSpec (.assign rM (.var matReg))
      (fun env => env rSigns = valOfFinVec valOfInt s ∧ env matReg = valOfIntMat M)
      (fun env env' => env' = envSet env rM (valOfIntMat M)) (fun _ => M_sz) :=
    detSpec_assign_const rM _ _ (fun _ => valOfIntMat M) M_sz
      (fun env h => by simp [evalExpr, h.2]) (fun env h => by simp [evalExpr, h.2]; exact hMatM_bl)
  have hI3 : DetSpec (.assign rN (.len (.var rSigns)))
      (fun env => env rSigns = valOfFinVec valOfInt s ∧ env rM = valOfIntMat M)
      (fun env env' => env' = envSet env rN (valOfNat N)) (fun _ => 2 * Rs) :=
    detSpec_assign_const rN _ _ (fun _ => valOfNat N) (2 * Rs)
      (fun env h => (evalExpr_len_valOfFinVec valOfInt s env (.var rSigns) h.1).1)
      (fun env h => by
        have hc := (evalExpr_len_valOfFinVec valOfInt s env (.var rSigns) h.1).2
        rw [hc]; simp only [evalExpr, h.1]; omega)
  have hI4 : DetSpec (.assign rOut .emptyArr)
      (fun env => env rSigns = valOfFinVec valOfInt s ∧ env rM = valOfIntMat M ∧ env rN = valOfNat N)
      (fun env env' => env' = envSet env rOut (.arr [])) (fun _ => 1) :=
    detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun env => OuterInv N env ∧ env rI = valOfNat N ∧ env rN = valOfNat N)
      (fun _ env' => env' dst = valOfIntMat C) (fun _ => M_sz) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfIntMat C) M_sz
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        have hfull : partialRow rowF N le_rfl = valOfIntMat C :=
          partialRow_valOfFinVec (fun i : Fin N => valOfFinVec valOfInt (C i)) id
        rw [hfull] at hO; simpa [evalExpr] using hO)
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        have hfull : partialRow rowF N le_rfl = valOfIntMat C :=
          partialRow_valOfFinVec (fun i : Fin N => valOfFinVec valOfInt (C i)) id
        rw [hfull] at hO; simp only [evalExpr, hO]; exact hMatC_bl))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hForFin := detSpec_seq_const hForI hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h4F := detSpec_seq_const hI4 hForFin
    (fun env env₁ ⟨h1, h2, h3⟩ he₁ _ =>
      ⟨⟨Nat.zero_le N, by rw [he₁, envSet_ne _ (by omega)]; exact h1,
        by rw [he₁, envSet_ne _ (by omega)]; exact h2, by rw [he₁, envSet_self]; rfl⟩,
        by rw [he₁, envSet_ne _ (by omega)]; exact h3⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h34 := detSpec_seq_const hI3 h4F
    (fun env env₁ ⟨h1, h2⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_ne _ (by omega)]; exact h2, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hI2 h34
    (fun env env₁ ⟨h1, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h23
    (fun env env₁ ⟨_, h2⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ hm_ne]; exact h2⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costSignMulLeft
  set S := b + N.size + 6
  set U1 := (N + 1) * S
  set U2 := (N + 1) ^ 2 * S
  set U3 := (N + 1) ^ 3 * S
  have hS6 : 6 ≤ S := by dsimp only [S]; omega
  have hN1_sq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by decide) (N + 1)
  have hN1_cu : (N + 1) ^ 2 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hU12 : U1 ≤ U2 := Nat.mul_le_mul_right S hN1_sq
  have hU23 : U2 ≤ U3 := Nat.mul_le_mul_right S hN1_cu
  have hS_U1 : S ≤ U1 := Nat.le_mul_of_pos_left S (by omega)
  have hS_U2 : S ≤ U2 := le_trans hS_U1 hU12
  have hS_U3 : S ≤ U3 := le_trans hS_U2 hU23
  have hRs_le : Rs ≤ U1 := by
    have h1 : 1 + 4 * N ≤ 4 * (N + 1) := by omega
    have h2 : (N + 1) * 4 ≤ (N + 1) * S := Nat.mul_le_mul_left (N + 1) (by omega)
    dsimp only [Rs, U1]; omega
  have hR_le : R ≤ U1 := by
    have h1 : 1 + N * (b + 3) ≤ (N + 1) * (b + 3) := by
      have : (N + 1) * (b + 3) = N * (b + 3) + (b + 3) := by ring
      omega
    have h2 : (N + 1) * (b + 3) ≤ (N + 1) * S := Nat.mul_le_mul_left (N + 1) (by dsimp only [S]; omega)
    dsimp only [R, U1]; omega
  have hMsz_le : M_sz ≤ U2 := by
    have h1 : M_sz ≤ (N + 1) ^ 2 * (b + 3) := by
      have : (N + 1) ^ 2 * (b + 3) = N * N * (b + 3) + 2 * N * (b + 3) + (b + 3) := by ring
      have : 2 * N ≤ 2 * N * (b + 3) := Nat.le_mul_of_pos_right _ (by omega)
      dsimp only [M_sz]; omega
    exact le_trans h1 (Nat.mul_le_mul_left _ (by dsimp only [S]; omega))
  have hR_U2 : R ≤ U2 := le_trans hR_le hU12
  have hRs_U2 : Rs ≤ U2 := le_trans hRs_le hU12
  have hRs_U3 : Rs ≤ U3 := le_trans hRs_U2 hU23
  have hMsz_U3 : M_sz ≤ U3 := le_trans hMsz_le hU23
  have hBin_le : B_in ≤ 7 * U1 := by
    have h1 : 2 * N.size + 2 * b + 16 ≤ 3 * S := by dsimp only [S]; omega
    have h2 : 3 * S ≤ 3 * U1 := Nat.mul_le_mul_left 3 hS_U1
    dsimp only [B_in]; omega
  have hForJ_le : B_forJ ≤ 19 * U2 := by
    dsimp only [B_forJ]
    have h1 : 7 * N.size + 28 ≤ 7 * S := by dsimp only [S]; omega
    have h2 : 7 * S ≤ 7 * U1 := Nat.mul_le_mul_left 7 hS_U1
    have hin : (5 * N.size + 17) + (1 + B_in + (2 * N.size + 10)) ≤ 14 * U1 := by omega
    have hmul : N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10))) ≤ (N + 1) * (14 * U1) :=
      Nat.mul_le_mul (Nat.le_succ N) hin
    have hr : (N + 1) * (14 * U1) = 14 * U2 := by dsimp only [U1, U2]; ring
    have htail : 5 * N.size + 20 ≤ 5 * S := by dsimp only [S]; omega
    have htail2 : 5 * S ≤ 5 * U2 := Nat.mul_le_mul_left 5 hS_U2
    omega
  have hBite_le : B_ite ≤ 22 * U2 := by
    dsimp only [B_ite]
    have h1 : 2 ≤ U2 := by omega
    have hmax : max R (1 + 1 + B_forJ) ≤ 20 * U2 := max_le (by omega) (by omega)
    have h12 : 12 ≤ 2 * U2 := by omega
    omega
  have hBouter_le : B_outer ≤ 34 * U2 := by
    dsimp only [B_outer]
    have h1 : 4 * N.size + 15 ≤ 4 * S := by dsimp only [S]; omega
    have h2 : 4 * S ≤ 4 * U2 := Nat.mul_le_mul_left 4 hS_U2
    omega
  have hForI_in : (5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10)) ≤ 41 * U2 := by
    have h1 : 7 * N.size + 28 ≤ 7 * S := by dsimp only [S]; omega
    have h2 : 7 * S ≤ 7 * U2 := Nat.mul_le_mul_left 7 hS_U2
    omega
  have hForI_mul : N * ((5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10))) ≤
      (N + 1) * (41 * U2) := Nat.mul_le_mul (Nat.le_succ N) hForI_in
  have hForI_r : (N + 1) * (41 * U2) = 41 * U3 := by dsimp only [U2, U3]; ring
  have htail : 5 * N.size + 26 ≤ 5 * S := by dsimp only [S]; omega
  have htail3 : 5 * S ≤ 5 * U3 := Nat.mul_le_mul_left 5 hS_U3
  have hGoal : 80 * (N + 1) ^ 3 * (b + N.size + 6) = 80 * U3 := by dsimp only [U3, S]; ring
  rw [hGoal]
  omega

/-! ### Section 7: Fast row Walsh–Hadamard transform (`progFwhtStage`, `progWalshMulLeft`) -/

/-- Entrywise row addition (`isSub = false`) or subtraction (`isSub = true`) of two length-`N`
integer arrays. Uses 2 scratch registers `[base, base + 2)`. -/
def progIntRowBinOp (isSub : Bool) (aReg bReg nReg dst base : ℕ) : DetProg :=
  let rJ := base
  let rOut := base + 1
  let op := if isSub then Expr.sub else Expr.add
  .assign rOut .emptyArr ;;
  progFor rJ nReg (
    .assign rOut (.push (.var rOut) (op (.get (.var aReg) (.var rJ)) (.get (.var bReg) (.var rJ))))
  ) ;;
  .assign dst (.var rOut)

lemma progIntRowBinOp_mods (isSub : Bool) (aReg bReg nReg dst base : ℕ) :
    ∀ r ∈ (progIntRowBinOp isSub aReg bReg nReg dst base).mods, r = dst ∨ InBlock r base 2 := by
  intro r hr
  simp only [progIntRowBinOp, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | (rfl | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progIntRowBinOp`. -/
def costIntRowBinOp (N b : ℕ) : ℕ :=
  40 * (N + 1) ^ 2 * (b + N.size + 6)

theorem progIntRowBinOp_spec (isSub : Bool) (aReg bReg nReg dst base N b : ℕ)
    (rowA rowB : Fin N → ℤ)
    (hA : ∀ j : Fin N, (rowA j).natAbs.size ≤ b)
    (hB : ∀ j : Fin N, (rowB j).natAbs.size ≤ b)
    (haReg : OutBlock aReg base 2) (hbReg : OutBlock bReg base 2) (hnReg : OutBlock nReg base 2) :
    DetSpec (progIntRowBinOp isSub aReg bReg nReg dst base)
      (fun env => env aReg = valOfFinVec valOfInt rowA ∧
        env bReg = valOfFinVec valOfInt rowB ∧ env nReg = valOfNat N)
      (fun _ env' => env' dst = valOfFinVec valOfInt
        (fun j => if isSub then rowA j - rowB j else rowA j + rowB j))
      (fun _ => costIntRowBinOp N b) := by
  unfold progIntRowBinOp
  set rJ := base
  set rOut := base + 1
  set op := if isSub then Expr.sub else Expr.add
  set res : Fin N → ℤ := fun j => if isSub then rowA j - rowB j else rowA j + rowB j
  set resF : Fin N → Val := fun j => valOfInt (res j)
  have hResB : ∀ j : Fin N, (res j).natAbs.size ≤ b + 1 := fun j => by
    dsimp only [res]
    cases isSub
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := int_natAbs_add_size_le (rowA j) (rowB j); have := hA j; have := hB j; omega
    · simp only [↓reduceIte]
      have := int_natAbs_sub_size_le (rowA j) (rowB j); have := hA j; have := hB j; omega
  set R := 1 + N * (b + 4)
  have hA_bl : (valOfFinVec valOfInt rowA).bitLen ≤ R := by
    have := bitLen_valOfIntRow_le rowA hA
    have : N * (b + 3) ≤ N * (b + 4) := Nat.mul_le_mul_left N (by omega)
    omega
  have hB_bl : (valOfFinVec valOfInt rowB).bitLen ≤ R := by
    have := bitLen_valOfIntRow_le rowB hB
    have : N * (b + 3) ≤ N * (b + 4) := Nat.mul_le_mul_left N (by omega)
    omega
  have hRes_bl : ∀ j : Fin N, (resF j).bitLen ≤ b + 3 := fun j => by
    have := hResB j; simp [resF, bitLen_valOfInt]; omega
  have ha_neJ : aReg ≠ rJ := outBlock_ne_inBlock haReg ⟨by omega, by omega⟩
  have ha_neO : aReg ≠ rOut := outBlock_ne_inBlock haReg ⟨by omega, by omega⟩
  have hb_neJ : bReg ≠ rJ := outBlock_ne_inBlock hbReg ⟨by omega, by omega⟩
  have hb_neO : bReg ≠ rOut := outBlock_ne_inBlock hbReg ⟨by omega, by omega⟩
  have hn_neJ : nReg ≠ rJ := outBlock_ne_inBlock hnReg ⟨by omega, by omega⟩
  have hn_neO : nReg ≠ rOut := outBlock_ne_inBlock hnReg ⟨by omega, by omega⟩
  set Inv : ℕ → (ℕ → Val) → Prop := fun j env =>
    ∃ hj : j ≤ N, env aReg = valOfFinVec valOfInt rowA ∧
      env bReg = valOfFinVec valOfInt rowB ∧ env rOut = partialRow resF j hj
  set body : DetProg :=
    .assign rOut (.push (.var rOut) (op (.get (.var aReg) (.var rJ)) (.get (.var bReg) (.var rJ))))
  set B_body : ℕ := 6 * R + 4 * N.size + 3 * b + 20
  have hFor := detSpec_for rJ nReg N body Inv B_body hn_neJ.symm
    (by simp [body, Stmt.mods]; omega)
    (by simp [body, Stmt.mods]; exact hn_neO)
    (fun j env v ⟨hj, h1, h2, h3⟩ => ⟨hj,
      by rw [envSet_ne _ ha_neJ]; exact h1,
      by rw [envSet_ne _ hb_neJ]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3⟩)
    (fun j hj => by
      have hjs : j.size ≤ N.size := nat_size_mono (le_of_lt hj)
      have hpr_bl : (partialRow resF j (le_of_lt hj)).bitLen ≤ R := by
        have h1 := bitLen_partialRow_le resF j (le_of_lt hj) hRes_bl
        have h2 : j * (1 + (b + 3)) ≤ N * (b + 4) := Nat.mul_le_mul (le_of_lt hj) (by omega)
        omega
      have hOpEval : ∀ e, e aReg = valOfFinVec valOfInt rowA →
          e bReg = valOfFinVec valOfInt rowB → e rJ = valOfNat j →
          (evalExpr e (op (.get (.var aReg) (.var rJ)) (.get (.var bReg) (.var rJ)))).1 =
            resF ⟨j, hj⟩ ∧
          (evalExpr e (op (.get (.var aReg) (.var rJ)) (.get (.var bReg) (.var rJ)))).2 ≤
            4 * R + 4 * N.size + 2 * b + 16 := by
        intro e heA heB heJ
        obtain ⟨hv1, hc1⟩ := evalExpr_get_valOfFinVec valOfInt rowA e (.var aReg) (.var rJ) hj heA heJ
        obtain ⟨hv2, hc2⟩ := evalExpr_get_valOfFinVec valOfInt rowB e (.var bReg) (.var rJ) hj heB heJ
        have hAj := hA ⟨j, hj⟩
        have hBj := hB ⟨j, hj⟩
        cases isSub
        · obtain ⟨hv3, hc3⟩ := evalExpr_add_int e _ _ (rowA ⟨j, hj⟩) (rowB ⟨j, hj⟩) hv1 hv2
          refine ⟨by simpa [op, resF, res] using hv3, ?_⟩
          change (evalExpr e (.add _ _)).2 ≤ _
          rw [hc3, hc1, hc2]; simp only [evalExpr, heA, heB, heJ, bitLen_valOfNat, bitLen_valOfInt]
          omega
        · obtain ⟨hv3, hc3⟩ := evalExpr_sub_int e _ _ (rowA ⟨j, hj⟩) (rowB ⟨j, hj⟩) hv1 hv2
          refine ⟨by simpa [op, resF, res] using hv3, ?_⟩
          change (evalExpr e (.sub _ _)).2 ≤ _
          rw [hc3, hc1, hc2]; simp only [evalExpr, heA, heB, heJ, bitLen_valOfNat, bitLen_valOfInt]
          omega
      refine detSpec_weaken (detSpec_assign_const rOut _ _ (fun _ => partialRow resF (j + 1) hj) B_body
        (fun e ⟨⟨_, heA, heB, heO⟩, heJ, _⟩ =>
          (evalExpr_push_partialRow resF hj e (.var rOut) _ heO (hOpEval e heA heB heJ).1).1)
        (fun e ⟨⟨_, heA, heB, heO⟩, heJ, _⟩ => by
          obtain ⟨hvOp, hcOp⟩ := hOpEval e heA heB heJ
          have hc := (evalExpr_push_partialRow resF hj e (.var rOut) _ heO hvOp).2
          have hrb := hRes_bl ⟨j, hj⟩
          rw [hc]; simp only [evalExpr, heO]; dsimp only [B_body]; omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨⟨_, heA, heB, _⟩, _, _⟩ he' _
      exact ⟨hj, by rw [he', envSet_ne _ ha_neO]; exact heA,
        by rw [he', envSet_ne _ hb_neO]; exact heB, by rw [he', envSet_self]⟩)
  have hInit : DetSpec (.assign rOut .emptyArr)
      (fun env => env aReg = valOfFinVec valOfInt rowA ∧
        env bReg = valOfFinVec valOfInt rowB ∧ env nReg = valOfNat N)
      (fun env env' => env' = envSet env rOut (.arr [])) (fun _ => 1) :=
    detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun env => Inv N env ∧ env rJ = valOfNat N ∧ env nReg = valOfNat N)
      (fun _ env' => env' dst = valOfFinVec valOfInt res) (fun _ => R) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _
      (fun _ => valOfFinVec valOfInt res) R
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        change env rOut = partialRow (valOfInt ∘ res) N le_rfl at hO
        rw [partialRow_valOfFinVec valOfInt res] at hO; simpa [evalExpr] using hO)
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        have h1 := bitLen_partialRow_le resF N le_rfl hRes_bl
        have heq : 1 + (b + 3) = b + 4 := by omega
        rw [heq] at h1
        simp only [evalExpr, hO]; dsimp only [R]; omega))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hForFin := detSpec_seq_const hFor hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hInit hForFin
    (fun env env₁ ⟨h1, h2, h3⟩ he₁ _ =>
      ⟨⟨Nat.zero_le N, by rw [he₁, envSet_ne _ ha_neO]; exact h1,
        by rw [he₁, envSet_ne _ hb_neO]; exact h2, by rw [he₁, envSet_self]; rfl⟩,
        by rw [he₁, envSet_ne _ hn_neO]; exact h3⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costIntRowBinOp
  set S := b + N.size + 6
  set U1 := (N + 1) * S
  set U2 := (N + 1) ^ 2 * S
  have hN1_sq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by decide) (N + 1)
  have hU12 : U1 ≤ U2 := Nat.mul_le_mul_right S hN1_sq
  have hS_U1 : S ≤ U1 := Nat.le_mul_of_pos_left S (by omega)
  have hS_U2 : S ≤ U2 := le_trans hS_U1 hU12
  have hR_le : R ≤ U1 := by
    have h1 : 1 + N * (b + 4) ≤ (N + 1) * (b + 4) := by
      have : (N + 1) * (b + 4) = N * (b + 4) + (b + 4) := by ring
      omega
    have h2 : (N + 1) * (b + 4) ≤ (N + 1) * S := Nat.mul_le_mul_left (N + 1) (by dsimp only [S]; omega)
    dsimp only [R, U1]; omega
  have hR_U2 : R ≤ U2 := le_trans hR_le hU12
  have hBbody_le : B_body ≤ 10 * U1 := by
    have h1 : 4 * N.size + 3 * b + 20 ≤ 4 * S := by dsimp only [S]; omega
    have h2 : 4 * S ≤ 4 * U1 := Nat.mul_le_mul_left 4 hS_U1
    dsimp only [B_body]; omega
  have hFor_in : (5 * N.size + 17) + (1 + B_body + (2 * N.size + 10)) ≤ 17 * U1 := by
    have h1 : 7 * N.size + 28 ≤ 7 * S := by dsimp only [S]; omega
    have h2 : 7 * S ≤ 7 * U1 := Nat.mul_le_mul_left 7 hS_U1
    omega
  have hFor_mul : N * ((5 * N.size + 17) + (1 + B_body + (2 * N.size + 10))) ≤
      (N + 1) * (17 * U1) := Nat.mul_le_mul (Nat.le_succ N) hFor_in
  have hFor_r : (N + 1) * (17 * U1) = 17 * U2 := by dsimp only [U1, U2]; ring
  have htail : 5 * N.size + 23 ≤ 5 * S := by dsimp only [S]; omega
  have htail2 : 5 * S ≤ 5 * U2 := Nat.mul_le_mul_left 5 hS_U2
  have hGoal : 40 * (N + 1) ^ 2 * (b + N.size + 6) = 40 * U2 := by dsimp only [U2, S]; ring
  rw [hGoal]
  omega

private lemma evalExpr_mod_nat (env : ℕ → Val) (e₁ e₂ : Expr) (a b : ℕ)
    (h₁ : (evalExpr env e₁).1 = valOfNat a) (h₂ : (evalExpr env e₂).1 = valOfNat b) :
    (evalExpr env (.mod e₁ e₂)).1 = valOfNat (a % b) ∧
    (evalExpr env (.mod e₁ e₂)).2 = (evalExpr env e₁).2 + (evalExpr env e₂).2 +
      (valOfNat a).bitLen * (valOfNat b).bitLen := by
  simp only [evalExpr, h₁, h₂, valOfNat]
  exact ⟨congrArg Val.int (Int.natCast_emod a b).symm, trivial⟩

/-- Single butterfly stage `s < q` of the left Walsh–Hadamard transform on a `2^q × 2^q` integer
matrix. Uses 12 scratch registers `[base, base + 12)`. -/
def progFwhtStage (matReg nReg stepReg dst base : ℕ) : DetProg :=
  let rM := base
  let rN := base + 1
  let rStep := base + 2
  let rI := base + 3
  let rBit := base + 4
  let rRowA := base + 5
  let rRowB := base + 6
  let rNewRow := base + 7
  let rOut := base + 8
  let rIdx := base + 9
  let sub := base + 10
  .assign rM (.var matReg) ;;
  .assign rN (.var nReg) ;;
  .assign rStep (.var stepReg) ;;
  .assign rOut .emptyArr ;;
  progFor rI rN (
    .assign rBit (.mod (.div (.var rI) (.var rStep)) (.const 2)) ;;
    .ite (.eq (.var rBit) (.const 0)) (
      .assign rIdx (.add (.var rI) (.var rStep)) ;;
      .assign rRowA (.get (.var rM) (.var rI)) ;;
      .assign rRowB (.get (.var rM) (.var rIdx)) ;;
      progIntRowBinOp false rRowA rRowB rN rNewRow sub
    ) (
      .assign rIdx (.sub (.var rI) (.var rStep)) ;;
      .assign rRowA (.get (.var rM) (.var rIdx)) ;;
      .assign rRowB (.get (.var rM) (.var rI)) ;;
      progIntRowBinOp true rRowA rRowB rN rNewRow sub
    ) ;;
    .assign rOut (.push (.var rOut) (.var rNewRow))
  ) ;;
  .assign dst (.var rOut)

lemma progFwhtStage_mods (matReg nReg stepReg dst base : ℕ) :
    ∀ r ∈ (progFwhtStage matReg nReg stepReg dst base).mods, r = dst ∨ InBlock r base 12 := by
  intro r hr
  simp only [progFwhtStage, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl |
      (rfl | rfl | ((rfl | rfl | rfl | h1) | (rfl | rfl | rfl | h2)) | rfl) | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntRowBinOp_mods false (base + 5) (base + 6) (base + 1) (base + 7) (base + 10) r h1
      with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntRowBinOp_mods true (base + 5) (base + 6) (base + 1) (base + 7) (base + 10) r h2
      with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Bit-cost upper bound for `progFwhtStage`. -/
def costFwhtStage (q b : ℕ) : ℕ :=
  120 * (2 ^ q + 1) ^ 3 * (b + q + 8)

theorem progFwhtStage_spec (matReg nReg stepReg dst base q s b : ℕ)
    (hs : s < q) (M : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℤ) (hb : intMatMaxBits M ≤ b)
    (hnReg : OutBlock nReg base 12) (hstepReg : OutBlock stepReg base 12) :
    DetSpec (progFwhtStage matReg nReg stepReg dst base)
      (fun env => env matReg = valOfIntMat M ∧ env nReg = valOfNat (2 ^ q) ∧
        env stepReg = valOfNat (2 ^ s))
      (fun _ env' => env' dst = valOfIntMat (fwhtStageFin q s hs M))
      (fun _ => costFwhtStage q b) := by
  unfold progFwhtStage
  set rM := base
  set rN := base + 1
  set rStep := base + 2
  set rI := base + 3
  set rBit := base + 4
  set rRowA := base + 5
  set rRowB := base + 6
  set rNewRow := base + 7
  set rOut := base + 8
  set rIdx := base + 9
  set sub := base + 10
  let N := 2 ^ q
  let st := 2 ^ s
  let C := fwhtStageFin q s hs M
  have hNs : N.size = q + 1 := nat_size_two_pow q
  have hSts : st.size = s + 1 := nat_size_two_pow s
  have hMb : ∀ i j, (M i j).natAbs.size ≤ b :=
    fun i j => le_trans (natAbs_size_le_intMatMaxBits M i j) hb
  have hCb : ∀ i j, (C i j).natAbs.size ≤ b + 1 := fun i j =>
    le_trans (natAbs_size_le_intMatMaxBits C i j)
      (le_trans (intMatMaxBits_fwhtStageFin_le q s hs M) (by omega))
  set R := 1 + N * (b + 4)
  set M_sz := 1 + 2 * N + N * N * (b + 4)
  have hRowM_bl : ∀ i : Fin N, (valOfFinVec valOfInt (M i)).bitLen ≤ R := fun i => by
    have := bitLen_valOfIntRow_le (M i) (hMb i)
    have : 2 ^ q * (b + 3) ≤ 2 ^ q * (b + 4) := Nat.mul_le_mul_left (2 ^ q) (by omega)
    dsimp only [R, N]; omega
  have hRowC_bl : ∀ i : Fin N, (valOfFinVec valOfInt (C i)).bitLen ≤ R := fun i =>
    bitLen_valOfIntRow_le (C i) (hCb i)
  have hMatM_bl : (valOfIntMat M).bitLen ≤ M_sz := by
    have := bitLen_valOfIntMat_le M hMb
    have : 2 ^ q * 2 ^ q * (b + 3) ≤ 2 ^ q * 2 ^ q * (b + 4) :=
      Nat.mul_le_mul_left (2 ^ q * 2 ^ q) (by omega)
    dsimp only [M_sz, N]; omega
  have hMatC_bl : (valOfIntMat C).bitLen ≤ M_sz := bitLen_valOfIntMat_le C hCb
  set rowF : Fin N → Val := fun i => valOfFinVec valOfInt (C i)
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ N, env rM = valOfIntMat M ∧ env rStep = valOfNat st ∧ env rOut = partialRow rowF i hi
  set brTrue : DetProg :=
    .assign rIdx (.add (.var rI) (.var rStep)) ;;
    .assign rRowA (.get (.var rM) (.var rI)) ;;
    .assign rRowB (.get (.var rM) (.var rIdx)) ;;
    progIntRowBinOp false rRowA rRowB rN rNewRow sub
  set brFalse : DetProg :=
    .assign rIdx (.sub (.var rI) (.var rStep)) ;;
    .assign rRowA (.get (.var rM) (.var rIdx)) ;;
    .assign rRowB (.get (.var rM) (.var rI)) ;;
    progIntRowBinOp true rRowA rRowB rN rNewRow sub
  set bodyI : DetProg :=
    .assign rBit (.mod (.div (.var rI) (.var rStep)) (.const 2)) ;;
    .ite (.eq (.var rBit) (.const 0)) brTrue brFalse ;;
    .assign rOut (.push (.var rOut) (.var rNewRow))
  set B_br : ℕ := 1 + (4 * q + 16) + (1 + (2 * M_sz + 2 * q + 8) +
    (1 + (2 * M_sz + 2 * q + 8) + costIntRowBinOp N b))
  set B_outer : ℕ := 1 + (10 * (q + 4) ^ 2) + (1 + (12 + B_br) + (2 * M_sz + 2 * R))
  have hForI := detSpec_for rI rN N bodyI OuterInv B_outer (by omega)
    (by
      simp only [bodyI, brTrue, brFalse, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
      rintro (h | ((h | h | h | h) | (h | h | h | h)) | h)
      · omega
      · omega
      · omega
      · omega
      · rcases progIntRowBinOp_mods false rRowA rRowB rN rNewRow sub rI h with h1 | ⟨h1, _⟩ <;> omega
      · omega
      · omega
      · omega
      · rcases progIntRowBinOp_mods true rRowA rRowB rN rNewRow sub rI h with h1 | ⟨h1, _⟩ <;> omega
      · omega)
    (by
      simp only [bodyI, brTrue, brFalse, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
      rintro (h | ((h | h | h | h) | (h | h | h | h)) | h)
      · omega
      · omega
      · omega
      · omega
      · rcases progIntRowBinOp_mods false rRowA rRowB rN rNewRow sub rN h with h1 | ⟨h1, _⟩ <;> omega
      · omega
      · omega
      · omega
      · rcases progIntRowBinOp_mods true rRowA rRowB rN rNewRow sub rN h with h1 | ⟨h1, _⟩ <;> omega
      · omega)
    (fun i env v ⟨hi, h1, h2, h3⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3⟩)
    (fun i hi => by
      set iF : Fin N := ⟨i, hi⟩
      set bit := (i / st) % 2
      have his : i.size ≤ q := Nat.size_le.mpr hi
      have hdiv_s : (i / st).size ≤ q := le_trans (nat_size_mono (Nat.div_le_self i st)) his
      have hbit_lt : bit < 2 := Nat.mod_lt _ (by decide)
      have hbit_s : bit.size ≤ 1 := Nat.size_le.mpr (by omega)
      have hG1 : DetSpec (.assign rBit (.mod (.div (.var rI) (.var rStep)) (.const 2)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rN = valOfNat N)
          (fun _ e' => OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rN = valOfNat N ∧
            e' rBit = valOfNat bit)
          (fun _ => 10 * (q + 4) ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rBit _ _ (fun _ => valOfNat bit) (10 * (q + 4) ^ 2)
          (fun e ⟨⟨_, _, hSt, _⟩, hI, _⟩ => by
            obtain ⟨hv1, _⟩ := evalExpr_div_nat e (.var rI) (.var rStep) i st hI hSt
            exact (evalExpr_mod_nat e _ (.const 2) (i / st) 2 hv1 rfl).1)
          (fun e ⟨⟨_, _, hSt, _⟩, hI, _⟩ => by
            obtain ⟨hv1, hc1⟩ := evalExpr_div_nat e (.var rI) (.var rStep) i st hI hSt
            obtain ⟨_, hc2⟩ := evalExpr_mod_nat e _ (.const 2) (i / st) 2 hv1 rfl
            have h2na : (2 : ℤ).natAbs = 2 := by decide
            rw [hc2, hc1]
            simp only [evalExpr, hI, hSt, bitLen_valOfNat, Val.bitLen_int, h2na, nat_size_two, hSts]
            nlinarith))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hM, hSt, hO⟩, hI, hN⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact hSt,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hN, by rw [he', envSet_self]⟩
      have hEqEval : ∀ e, e rBit = valOfNat bit →
          (evalExpr e (.eq (.var rBit) (.const 0))).1 = .int (if bit = 0 then 1 else 0) ∧
          (evalExpr e (.eq (.var rBit) (.const 0))).2 ≤ 12 := by
        intro e hB
        simp only [evalExpr, hB, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_zero,
          Nat.size_zero, zero_add]
        constructor
        · by_cases hb0 : bit = 0
          · rw [hb0]; simp
          · have hne : Val.int (bit : ℤ) ≠ Val.int 0 :=
              fun h => hb0 (Int.ofNat.inj (Val.int.inj h))
            rw [if_neg hne, if_neg hb0]
        · omega
      have hG2 : DetSpec (.ite (.eq (.var rBit) (.const 0)) brTrue brFalse)
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rN = valOfNat N ∧
            e rBit = valOfNat bit)
          (fun _ e' => OuterInv i e' ∧ e' rNewRow = rowF iF)
          (fun _ => 12 + B_br) := by
        refine detSpec_weaken (B' := fun _ => 12 + B_br)
          (detSpec_ite_const (Bg := 12) (fun e hP => (hEqEval e hP.2.2.2).2) ?_ ?_)
          (fun _ h => h) (fun _ _ _ hp _ => hp)
          (fun _ _ => by rw [max_self])
        · -- bit = 0 branch: M[i] + M[i + 2^s]
          intro e ⟨⟨⟨hi', hM, hSt, hO⟩, hI, hN, hB⟩, hct⟩
          obtain ⟨heq, _⟩ := hEqEval e hB
          rw [heq] at hct
          have hb0 : bit = 0 := by by_contra hne; simp [hne] at hct
          have hi2 : i + st < N := add_two_pow_lt_of_bit_zero hs hi hb0
          set jF : Fin N := ⟨i + st, hi2⟩
          have hjs : (i + st).size ≤ q := Nat.size_le.mpr hi2
          have hT1 : DetSpec (.assign rIdx (.add (.var rI) (.var rStep)))
              (fun f => OuterInv i f ∧ f rI = valOfNat i ∧ f rN = valOfNat N)
              (fun _ f' => OuterInv i f' ∧ f' rI = valOfNat i ∧ f' rN = valOfNat N ∧
                f' rIdx = valOfNat (i + st))
              (fun _ => 4 * q + 16) := by
            refine detSpec_weaken (detSpec_assign_const rIdx _ _ (fun _ => valOfNat (i + st)) (4 * q + 16)
              (fun f ⟨⟨_, _, hS, _⟩, hfI, _⟩ => (evalExpr_add_nat f (.var rI) (.var rStep) i st hfI hS).1)
              (fun f ⟨⟨_, _, hS, _⟩, hfI, _⟩ => by
                have hc := (evalExpr_add_nat f (.var rI) (.var rStep) i st hfI hS).2
                rw [hc]; simp only [evalExpr, hfI, hS, bitLen_valOfNat, hSts]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro f f' ⟨⟨hi'', hfM, hfS, hfO⟩, hfI, hfN⟩ hf' _
            exact ⟨⟨hi'', by rw [hf', envSet_ne _ (by omega)]; exact hfM,
              by rw [hf', envSet_ne _ (by omega)]; exact hfS,
              by rw [hf', envSet_ne _ (by omega)]; exact hfO⟩,
              by rw [hf', envSet_ne _ (by omega)]; exact hfI,
              by rw [hf', envSet_ne _ (by omega)]; exact hfN, by rw [hf', envSet_self]⟩
          have hT2 : DetSpec (.assign rRowA (.get (.var rM) (.var rI)))
              (fun f => OuterInv i f ∧ f rI = valOfNat i ∧ f rN = valOfNat N ∧
                f rIdx = valOfNat (i + st))
              (fun _ f' => OuterInv i f' ∧ f' rN = valOfNat N ∧ f' rIdx = valOfNat (i + st) ∧
                f' rRowA = valOfFinVec valOfInt (M iF))
              (fun _ => 2 * M_sz + 2 * q + 8) := by
            refine detSpec_weaken (detSpec_assign_const rRowA _ _ (fun _ => valOfFinVec valOfInt (M iF))
              (2 * M_sz + 2 * q + 8)
              (fun f ⟨⟨_, hfM, _, _⟩, hfI, _, _⟩ =>
                (evalExpr_get_valOfIntMat M f (.var rM) (.var rI) hi hfM hfI).1)
              (fun f ⟨⟨_, hfM, _, _⟩, hfI, _, _⟩ => by
                have hc := (evalExpr_get_valOfIntMat M f (.var rM) (.var rI) hi hfM hfI).2
                rw [hc]; simp only [evalExpr, hfM, hfI, bitLen_valOfNat]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro f f' ⟨⟨hi'', hfM, hfS, hfO⟩, _, hfN, hfIdx⟩ hf' _
            exact ⟨⟨hi'', by rw [hf', envSet_ne _ (by omega)]; exact hfM,
              by rw [hf', envSet_ne _ (by omega)]; exact hfS,
              by rw [hf', envSet_ne _ (by omega)]; exact hfO⟩,
              by rw [hf', envSet_ne _ (by omega)]; exact hfN,
              by rw [hf', envSet_ne _ (by omega)]; exact hfIdx, by rw [hf', envSet_self]⟩
          have hT3 : DetSpec (.assign rRowB (.get (.var rM) (.var rIdx)))
              (fun f => OuterInv i f ∧ f rN = valOfNat N ∧ f rIdx = valOfNat (i + st) ∧
                f rRowA = valOfFinVec valOfInt (M iF))
              (fun _ f' => OuterInv i f' ∧ f' rN = valOfNat N ∧
                f' rRowA = valOfFinVec valOfInt (M iF) ∧ f' rRowB = valOfFinVec valOfInt (M jF))
              (fun _ => 2 * M_sz + 2 * q + 8) := by
            refine detSpec_weaken (detSpec_assign_const rRowB _ _ (fun _ => valOfFinVec valOfInt (M jF))
              (2 * M_sz + 2 * q + 8)
              (fun f ⟨⟨_, hfM, _, _⟩, _, hfIdx, _⟩ =>
                (evalExpr_get_valOfIntMat M f (.var rM) (.var rIdx) hi2 hfM hfIdx).1)
              (fun f ⟨⟨_, hfM, _, _⟩, _, hfIdx, _⟩ => by
                have hc := (evalExpr_get_valOfIntMat M f (.var rM) (.var rIdx) hi2 hfM hfIdx).2
                rw [hc]; simp only [evalExpr, hfM, hfIdx, bitLen_valOfNat]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro f f' ⟨⟨hi'', hfM, hfS, hfO⟩, hfN, _, hfRA⟩ hf' _
            exact ⟨⟨hi'', by rw [hf', envSet_ne _ (by omega)]; exact hfM,
              by rw [hf', envSet_ne _ (by omega)]; exact hfS,
              by rw [hf', envSet_ne _ (by omega)]; exact hfO⟩,
              by rw [hf', envSet_ne _ (by omega)]; exact hfN,
              by rw [hf', envSet_ne _ (by omega)]; exact hfRA, by rw [hf', envSet_self]⟩
          have hT4 : DetSpec (progIntRowBinOp false rRowA rRowB rN rNewRow sub)
              (fun f => OuterInv i f ∧ f rN = valOfNat N ∧
                f rRowA = valOfFinVec valOfInt (M iF) ∧ f rRowB = valOfFinVec valOfInt (M jF))
              (fun _ f' => OuterInv i f' ∧ f' rNewRow = rowF iF)
              (fun _ => costIntRowBinOp N b) := by
            refine detSpec_weaken (progIntRowBinOp_spec false rRowA rRowB rN rNewRow sub N b
              (M iF) (M jF) (hMb iF) (hMb jF) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
              (fun f ⟨_, hfN, hfRA, hfRB⟩ => ⟨hfRA, hfRB, hfN⟩) ?_ (fun _ _ => le_rfl)
            intro f f' ⟨⟨hi'', hfM, hfS, hfO⟩, _, _, _⟩ hp hfr
            have hno : ∀ r, r < sub → r ≠ rNewRow →
                r ∉ (progIntRowBinOp false rRowA rRowB rN rNewRow sub).mods := by
              intro r hr1 hr2 hm
              rcases progIntRowBinOp_mods false rRowA rRowB rN rNewRow sub r hm with rfl | ⟨ha, _⟩ <;> omega
            have hrow_eq : (fun j : Fin N => M iF j + M jF j) = C iF := by
              funext j
              have hne1 : i / 2 ^ s % 2 ≠ 1 := by dsimp only [bit, st] at hb0; omega
              simp [C, fwhtStageFin, iF, jF, st, hne1]
            exact ⟨⟨hi'', by rw [hfr rM (hno _ (by omega) (by omega))]; exact hfM,
              by rw [hfr rStep (hno _ (by omega) (by omega))]; exact hfS,
              by rw [hfr rOut (hno _ (by omega) (by omega))]; exact hfO⟩,
              by simpa [rowF, hrow_eq] using hp⟩
          have h34 := detSpec_seq_const hT3 hT4
            (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
          have h234 := detSpec_seq_const hT2 h34
            (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
          have h1234 := detSpec_seq_const hT1 h234
            (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
          exact h1234 e ⟨⟨hi', hM, hSt, hO⟩, hI, hN⟩
        · -- bit ≠ 0 branch: M[i - 2^s] - M[i]
          intro e ⟨⟨⟨hi', hM, hSt, hO⟩, hI, hN, hB⟩, hcf⟩
          obtain ⟨heq, _⟩ := hEqEval e hB
          rw [heq] at hcf
          have hb1 : bit ≠ 0 := by intro h; simp [h] at hcf
          have hst_le : st ≤ i := two_pow_le_of_bit_one hb1
          have hi2 : i - st < N := lt_of_le_of_lt (Nat.sub_le _ _) hi
          set jF : Fin N := ⟨i - st, hi2⟩
          have hjs : (i - st).size ≤ q := Nat.size_le.mpr hi2
          have hF1 : DetSpec (.assign rIdx (.sub (.var rI) (.var rStep)))
              (fun f => OuterInv i f ∧ f rI = valOfNat i ∧ f rN = valOfNat N)
              (fun _ f' => OuterInv i f' ∧ f' rI = valOfNat i ∧ f' rN = valOfNat N ∧
                f' rIdx = valOfNat (i - st))
              (fun _ => 4 * q + 16) := by
            refine detSpec_weaken (detSpec_assign_const rIdx _ _ (fun _ => valOfNat (i - st)) (4 * q + 16)
              (fun f ⟨⟨_, _, hS, _⟩, hfI, _⟩ => (evalExpr_sub_nat f (.var rI) (.var rStep) i st hst_le hfI hS).1)
              (fun f ⟨⟨_, _, hS, _⟩, hfI, _⟩ => by
                have hc := (evalExpr_sub_nat f (.var rI) (.var rStep) i st hst_le hfI hS).2
                rw [hc]; simp only [evalExpr, hfI, hS, bitLen_valOfNat, hSts]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro f f' ⟨⟨hi'', hfM, hfS, hfO⟩, hfI, hfN⟩ hf' _
            exact ⟨⟨hi'', by rw [hf', envSet_ne _ (by omega)]; exact hfM,
              by rw [hf', envSet_ne _ (by omega)]; exact hfS,
              by rw [hf', envSet_ne _ (by omega)]; exact hfO⟩,
              by rw [hf', envSet_ne _ (by omega)]; exact hfI,
              by rw [hf', envSet_ne _ (by omega)]; exact hfN, by rw [hf', envSet_self]⟩
          have hF2 : DetSpec (.assign rRowA (.get (.var rM) (.var rIdx)))
              (fun f => OuterInv i f ∧ f rI = valOfNat i ∧ f rN = valOfNat N ∧
                f rIdx = valOfNat (i - st))
              (fun _ f' => OuterInv i f' ∧ f' rI = valOfNat i ∧ f' rN = valOfNat N ∧
                f' rRowA = valOfFinVec valOfInt (M jF))
              (fun _ => 2 * M_sz + 2 * q + 8) := by
            refine detSpec_weaken (detSpec_assign_const rRowA _ _ (fun _ => valOfFinVec valOfInt (M jF))
              (2 * M_sz + 2 * q + 8)
              (fun f ⟨⟨_, hfM, _, _⟩, _, _, hfIdx⟩ =>
                (evalExpr_get_valOfIntMat M f (.var rM) (.var rIdx) hi2 hfM hfIdx).1)
              (fun f ⟨⟨_, hfM, _, _⟩, _, _, hfIdx⟩ => by
                have hc := (evalExpr_get_valOfIntMat M f (.var rM) (.var rIdx) hi2 hfM hfIdx).2
                rw [hc]; simp only [evalExpr, hfM, hfIdx, bitLen_valOfNat]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro f f' ⟨⟨hi'', hfM, hfS, hfO⟩, hfI, hfN, _⟩ hf' _
            exact ⟨⟨hi'', by rw [hf', envSet_ne _ (by omega)]; exact hfM,
              by rw [hf', envSet_ne _ (by omega)]; exact hfS,
              by rw [hf', envSet_ne _ (by omega)]; exact hfO⟩,
              by rw [hf', envSet_ne _ (by omega)]; exact hfI,
              by rw [hf', envSet_ne _ (by omega)]; exact hfN, by rw [hf', envSet_self]⟩
          have hF3 : DetSpec (.assign rRowB (.get (.var rM) (.var rI)))
              (fun f => OuterInv i f ∧ f rI = valOfNat i ∧ f rN = valOfNat N ∧
                f rRowA = valOfFinVec valOfInt (M jF))
              (fun _ f' => OuterInv i f' ∧ f' rN = valOfNat N ∧
                f' rRowA = valOfFinVec valOfInt (M jF) ∧ f' rRowB = valOfFinVec valOfInt (M iF))
              (fun _ => 2 * M_sz + 2 * q + 8) := by
            refine detSpec_weaken (detSpec_assign_const rRowB _ _ (fun _ => valOfFinVec valOfInt (M iF))
              (2 * M_sz + 2 * q + 8)
              (fun f ⟨⟨_, hfM, _, _⟩, hfI, _, _⟩ =>
                (evalExpr_get_valOfIntMat M f (.var rM) (.var rI) hi hfM hfI).1)
              (fun f ⟨⟨_, hfM, _, _⟩, hfI, _, _⟩ => by
                have hc := (evalExpr_get_valOfIntMat M f (.var rM) (.var rI) hi hfM hfI).2
                rw [hc]; simp only [evalExpr, hfM, hfI, bitLen_valOfNat]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro f f' ⟨⟨hi'', hfM, hfS, hfO⟩, _, hfN, hfRA⟩ hf' _
            exact ⟨⟨hi'', by rw [hf', envSet_ne _ (by omega)]; exact hfM,
              by rw [hf', envSet_ne _ (by omega)]; exact hfS,
              by rw [hf', envSet_ne _ (by omega)]; exact hfO⟩,
              by rw [hf', envSet_ne _ (by omega)]; exact hfN,
              by rw [hf', envSet_ne _ (by omega)]; exact hfRA, by rw [hf', envSet_self]⟩
          have hF4 : DetSpec (progIntRowBinOp true rRowA rRowB rN rNewRow sub)
              (fun f => OuterInv i f ∧ f rN = valOfNat N ∧
                f rRowA = valOfFinVec valOfInt (M jF) ∧ f rRowB = valOfFinVec valOfInt (M iF))
              (fun _ f' => OuterInv i f' ∧ f' rNewRow = rowF iF)
              (fun _ => costIntRowBinOp N b) := by
            refine detSpec_weaken (progIntRowBinOp_spec true rRowA rRowB rN rNewRow sub N b
              (M jF) (M iF) (hMb jF) (hMb iF) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
              (fun f ⟨_, hfN, hfRA, hfRB⟩ => ⟨hfRA, hfRB, hfN⟩) ?_ (fun _ _ => le_rfl)
            intro f f' ⟨⟨hi'', hfM, hfS, hfO⟩, _, _, _⟩ hp hfr
            have hno : ∀ r, r < sub → r ≠ rNewRow →
                r ∉ (progIntRowBinOp true rRowA rRowB rN rNewRow sub).mods := by
              intro r hr1 hr2 hm
              rcases progIntRowBinOp_mods true rRowA rRowB rN rNewRow sub r hm with rfl | ⟨ha, _⟩ <;> omega
            have hrow_eq : (fun j : Fin N => M jF j - M iF j) = C iF := by
              funext j
              have heq1 : i / 2 ^ s % 2 = 1 := by dsimp only [bit, st] at hb1; omega
              simp [C, fwhtStageFin, iF, jF, st, heq1]
            exact ⟨⟨hi'', by rw [hfr rM (hno _ (by omega) (by omega))]; exact hfM,
              by rw [hfr rStep (hno _ (by omega) (by omega))]; exact hfS,
              by rw [hfr rOut (hno _ (by omega) (by omega))]; exact hfO⟩,
              by simpa [rowF, hrow_eq] using hp⟩
          have h34 := detSpec_seq_const hF3 hF4
            (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
          have h234 := detSpec_seq_const hF2 h34
            (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
          have h1234 := detSpec_seq_const hF1 h234
            (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
          exact h1234 e ⟨⟨hi', hM, hSt, hO⟩, hI, hN⟩
      have hG3 : DetSpec (.assign rOut (.push (.var rOut) (.var rNewRow)))
          (fun e => OuterInv i e ∧ e rNewRow = rowF iF)
          (fun _ e' => OuterInv (i + 1) e')
          (fun _ => 2 * M_sz + 2 * R) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _
          (fun _ => partialRow rowF (i + 1) hi) (2 * M_sz + 2 * R)
          (fun e ⟨⟨_, _, _, hO⟩, hNR⟩ =>
            (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rNewRow) hO hNR).1)
          (fun e ⟨⟨_, _, _, hO⟩, hNR⟩ => by
            have hc := (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rNewRow) hO hNR).2
            have hpo : (partialRow rowF i (le_of_lt hi)).bitLen ≤ M_sz := by
              have h1 := bitLen_partialRow_le rowF i (le_of_lt hi) hRowC_bl
              have h2 : i * (1 + R) ≤ N * (1 + R) := Nat.mul_le_mul_right _ (le_of_lt hi)
              have h3 : 1 + N * (1 + R) = M_sz := by dsimp only [R, M_sz]; ring
              omega
            have hrb : (rowF ⟨i, hi⟩).bitLen ≤ R := hRowC_bl ⟨i, hi⟩
            rw [hc]; simp only [evalExpr, hO, hNR]; dsimp only [iF]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, hM, hSt, _⟩, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact hSt, by rw [he', envSet_self]⟩
      have h23 := detSpec_seq_const hG2 hG3
        (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const hG1 h23
        (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
  have hI1 : DetSpec (.assign rM (.var matReg))
      (fun env => env matReg = valOfIntMat M ∧ env nReg = valOfNat N ∧ env stepReg = valOfNat st)
      (fun env env' => env' = envSet env rM (valOfIntMat M)) (fun _ => M_sz) :=
    detSpec_assign_const rM _ _ (fun _ => valOfIntMat M) M_sz
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1]; exact hMatM_bl)
  have hI2 : DetSpec (.assign rN (.var nReg))
      (fun env => env rM = valOfIntMat M ∧ env nReg = valOfNat N ∧ env stepReg = valOfNat st)
      (fun env env' => env' = envSet env rN (valOfNat N)) (fun _ => q + 4) :=
    detSpec_assign_const rN _ _ (fun _ => valOfNat N) (q + 4)
      (fun env h => by simp [evalExpr, h.2.1])
      (fun env h => by simp only [evalExpr, h.2.1, bitLen_valOfNat, hNs]; omega)
  have hI3 : DetSpec (.assign rStep (.var stepReg))
      (fun env => env rM = valOfIntMat M ∧ env rN = valOfNat N ∧ env stepReg = valOfNat st)
      (fun env env' => env' = envSet env rStep (valOfNat st)) (fun _ => q + 4) :=
    detSpec_assign_const rStep _ _ (fun _ => valOfNat st) (q + 4)
      (fun env h => by simp [evalExpr, h.2.2])
      (fun env h => by simp only [evalExpr, h.2.2, bitLen_valOfNat, hSts]; omega)
  have hI4 : DetSpec (.assign rOut .emptyArr)
      (fun env => env rM = valOfIntMat M ∧ env rN = valOfNat N ∧ env rStep = valOfNat st)
      (fun env env' => env' = envSet env rOut (.arr [])) (fun _ => 1) :=
    detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun env => OuterInv N env ∧ env rI = valOfNat N ∧ env rN = valOfNat N)
      (fun _ env' => env' dst = valOfIntMat C) (fun _ => M_sz) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfIntMat C) M_sz
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        have hfull : partialRow rowF N le_rfl = valOfIntMat C :=
          partialRow_valOfFinVec (fun i : Fin N => valOfFinVec valOfInt (C i)) id
        rw [hfull] at hO; simpa [evalExpr] using hO)
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        have hfull : partialRow rowF N le_rfl = valOfIntMat C :=
          partialRow_valOfFinVec (fun i : Fin N => valOfFinVec valOfInt (C i)) id
        rw [hfull] at hO; simp only [evalExpr, hO]; exact hMatC_bl))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hForFin := detSpec_seq_const hForI hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h4F := detSpec_seq_const hI4 hForFin
    (fun env env₁ ⟨h1, h2, h3⟩ he₁ _ =>
      ⟨⟨Nat.zero_le N, by rw [he₁, envSet_ne _ (by omega)]; exact h1,
        by rw [he₁, envSet_ne _ (by omega)]; exact h3, by rw [he₁, envSet_self]; rfl⟩,
        by rw [he₁, envSet_ne _ (by omega)]; exact h2⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h34 := detSpec_seq_const hI3 h4F
    (fun env env₁ ⟨h1, h2, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_ne _ (by omega)]; exact h2, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hI2 h34
    (fun env env₁ ⟨h1, _, h3⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hstepReg ⟨by omega, by omega⟩)]; exact h3⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h23
    (fun env env₁ ⟨_, h2, h3⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hnReg ⟨by omega, by omega⟩)]; exact h2,
      by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hstepReg ⟨by omega, by omega⟩)]; exact h3⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costFwhtStage
  set S := b + q + 8
  set N1 := N + 1
  set U1 := N1 * S
  set U2 := N1 ^ 2 * S
  set U3 := N1 ^ 3 * S
  have hN1_sq : N1 ≤ N1 ^ 2 := Nat.le_self_pow (by decide) N1
  have hN1_cu : N1 ^ 2 ≤ N1 ^ 3 := Nat.pow_le_pow_right (by dsimp only [N1]; omega) (by decide)
  have hU12 : U1 ≤ U2 := Nat.mul_le_mul_right S hN1_sq
  have hU23 : U2 ≤ U3 := Nat.mul_le_mul_right S hN1_cu
  have hS_U2 : S ≤ U2 := Nat.le_mul_of_pos_left S (by dsimp only [N1]; positivity)
  have hS_U3 : S ≤ U3 := le_trans hS_U2 hU23
  have hR_le : R ≤ U1 := by
    have h1 : 1 + N * (b + 4) ≤ N1 * (b + 4) := by
      have : N1 * (b + 4) = N * (b + 4) + (b + 4) := by dsimp only [N1]; ring
      omega
    have h2 : N1 * (b + 4) ≤ N1 * S := Nat.mul_le_mul_left N1 (by dsimp only [S]; omega)
    dsimp only [R, U1]; omega
  have hR_U2 : R ≤ U2 := le_trans hR_le hU12
  have hMsz_le : M_sz ≤ U2 := by
    have h1 : M_sz ≤ N1 ^ 2 * (b + 4) := by
      have : N1 ^ 2 * (b + 4) = N * N * (b + 4) + 2 * N * (b + 4) + (b + 4) := by dsimp only [N1]; ring
      have : 2 * N ≤ 2 * N * (b + 4) := Nat.le_mul_of_pos_right _ (by omega)
      dsimp only [M_sz]; omega
    exact le_trans h1 (Nat.mul_le_mul_left _ (by dsimp only [S]; omega))
  have hMsz_U3 : M_sz ≤ U3 := le_trans hMsz_le hU23
  have hBinOp_le : costIntRowBinOp N b ≤ 40 * U2 := by
    unfold costIntRowBinOp
    rw [hNs]
    change 40 * N1 ^ 2 * (b + (q + 1) + 6) ≤ 40 * U2
    have h1 : b + (q + 1) + 6 ≤ S := by dsimp only [S]; omega
    calc 40 * N1 ^ 2 * (b + (q + 1) + 6) ≤ 40 * N1 ^ 2 * S :=
          Nat.mul_le_mul_left (40 * N1 ^ 2) h1
      _ = 40 * U2 := by dsimp only [U2]; ring
  have hBbr_le : B_br ≤ 52 * U2 := by
    dsimp only [B_br]
    have h1 : 8 * q + 35 ≤ 8 * S := by dsimp only [S]; omega
    have h2 : 8 * S ≤ 8 * U2 := Nat.mul_le_mul_left 8 hS_U2
    omega
  have hqN : q < N := Nat.lt_two_pow_self
  have hq4_sq : (q + 4) ^ 2 ≤ 2 * U2 := by
    have h1 : q + 4 ≤ 2 * N1 := by dsimp only [N1]; omega
    have h2 : q + 4 ≤ S := by dsimp only [S]; omega
    have h3 : (q + 4) * (q + 4) ≤ (2 * N1) * S := Nat.mul_le_mul h1 h2
    have h4 : (2 * N1) * S ≤ (2 * N1 ^ 2) * S :=
      Nat.mul_le_mul_right S (Nat.mul_le_mul_left 2 hN1_sq)
    have h5 : (q + 4) ^ 2 = (q + 4) * (q + 4) := by ring
    have h6 : (2 * N1 ^ 2) * S = 2 * U2 := by dsimp only [U2]; ring
    omega
  have hBouter_le : B_outer ≤ 78 * U2 := by
    dsimp only [B_outer]
    have h14 : 14 ≤ 2 * U2 := by
      have : 8 ≤ S := by dsimp only [S]; omega
      omega
    omega
  rw [hNs]
  have hFor_in : (5 * (q + 1) + 17) + (1 + B_outer + (2 * (q + 1) + 10)) ≤ 85 * U2 := by
    have h1 : 7 * q + 35 ≤ 7 * S := by dsimp only [S]; omega
    have h2 : 7 * S ≤ 7 * U2 := Nat.mul_le_mul_left 7 hS_U2
    omega
  have hFor_mul : N * ((5 * (q + 1) + 17) + (1 + B_outer + (2 * (q + 1) + 10))) ≤
      N1 * (85 * U2) := Nat.mul_le_mul (Nat.le_succ N) hFor_in
  have hFor_r : N1 * (85 * U2) = 85 * U3 := by dsimp only [U2, U3]; ring
  have htail : 7 * q + 39 ≤ 7 * S := by dsimp only [S]; omega
  have htail3 : 7 * S ≤ 7 * U3 := Nat.mul_le_mul_left 7 hS_U3
  have hGoal : 120 * (2 ^ q + 1) ^ 3 * (b + q + 8) = 120 * U3 := by dsimp only [U3, N1, S]; ring
  rw [hGoal]
  omega

/-- Left-multiply a `2^q × 2^q` integer matrix by `walshWIntFin q` via the exact `q`-stage row
fast Walsh–Hadamard transform. Uses 17 scratch registers `[base, base + 17)`. -/
def progWalshMulLeft (qReg matReg dst base : ℕ) : DetProg :=
  let rQ := base
  let rCur := base + 1
  let rN := base + 2
  let rS := base + 3
  let rStep := base + 4
  let sub := base + 5
  .assign rQ (.var qReg) ;;
  .assign rCur (.var matReg) ;;
  .assign rN (.shiftL (.const 1) (.var rQ)) ;;
  .assign rStep (.const 1) ;;
  progFor rS rQ (
    progFwhtStage rCur rN rStep rCur sub ;;
    .assign rStep (.add (.var rStep) (.var rStep))
  ) ;;
  .assign dst (.var rCur)

lemma progWalshMulLeft_mods (qReg matReg dst base : ℕ) :
    ∀ r ∈ (progWalshMulLeft qReg matReg dst base).mods, r = dst ∨ InBlock r base 17 := by
  intro r hr
  simp only [progWalshMulLeft, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | (rfl | hf | rfl) | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progFwhtStage_mods (base + 1) (base + 2) (base + 4) (base + 1) (base + 5) r hf with
      rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Bit-cost upper bound for `progWalshMulLeft`. -/
def costWalshMulLeft (q b : ℕ) : ℕ :=
  160 * (q + 1) * (2 ^ q + 1) ^ 3 * (b + 2 * q + 10)

theorem progWalshMulLeft_spec (qReg matReg dst base q b : ℕ)
    (M : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℤ) (hb : intMatMaxBits M ≤ b)
    (hmatReg : OutBlock matReg base 17) :
    DetSpec (progWalshMulLeft qReg matReg dst base)
      (fun env => env qReg = valOfNat q ∧ env matReg = valOfIntMat M)
      (fun _ env' => env' dst = valOfIntMat (walshWIntFin q * M))
      (fun _ => costWalshMulLeft q b) := by
  unfold progWalshMulLeft
  set rQ := base
  set rCur := base + 1
  set rN := base + 2
  set rS := base + 3
  set rStep := base + 4
  set sub := base + 5
  let N := 2 ^ q
  have hm_ne : matReg ≠ rQ := outBlock_ne_inBlock hmatReg ⟨by omega, by omega⟩
  have hqs : q.size ≤ q := nat_size_le_self q
  have hMb : ∀ i j, (M i j).natAbs.size ≤ b :=
    fun i j => le_trans (natAbs_size_le_intMatMaxBits M i j) hb
  set M_sz := 1 + 2 * N + N * N * (b + q + 3)
  have hMatM_bl : (valOfIntMat M).bitLen ≤ M_sz := by
    have := bitLen_valOfIntMat_le M hMb
    have : 2 ^ q * 2 ^ q * (b + 3) ≤ 2 ^ q * 2 ^ q * (b + q + 3) :=
      Nat.mul_le_mul_left (2 ^ q * 2 ^ q) (by omega)
    dsimp only [M_sz, N]; omega
  set Inv : ℕ → (ℕ → Val) → Prop := fun s env =>
    ∃ hs : s ≤ q, env rCur = valOfIntMat (fwhtStagesFin q s hs M) ∧
      env rN = valOfNat N ∧ env rStep = valOfNat (2 ^ s)
  set body : DetProg :=
    progFwhtStage rCur rN rStep rCur sub ;;
    .assign rStep (.add (.var rStep) (.var rStep))
  set B_body : ℕ := 1 + costFwhtStage q (b + q) + (4 * q + 12)
  have hFor := detSpec_for rS rQ q body Inv B_body (by omega)
    (by
      simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
      rintro (h | h)
      · rcases progFwhtStage_mods rCur rN rStep rCur sub rS h with h1 | ⟨h1, _⟩ <;> omega
      · omega)
    (by
      simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
      rintro (h | h)
      · rcases progFwhtStage_mods rCur rN rStep rCur sub rQ h with h1 | ⟨h1, _⟩ <;> omega
      · omega)
    (fun s env v ⟨hs, h1, h2, h3⟩ => ⟨hs,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3⟩)
    (fun s hs => by
      have hcur_bits : intMatMaxBits (fwhtStagesFin q s (le_of_lt hs) M) ≤ b + q :=
        le_trans (intMatMaxBits_fwhtStagesFin_le q s (le_of_lt hs) M) (by omega)
      have hS1 : DetSpec (progFwhtStage rCur rN rStep rCur sub)
          (fun e => Inv s e ∧ e rS = valOfNat s ∧ e rQ = valOfNat q)
          (fun _ e' => e' rCur = valOfIntMat (fwhtStagesFin q (s + 1) hs M) ∧
            e' rN = valOfNat N ∧ e' rStep = valOfNat (2 ^ s))
          (fun _ => costFwhtStage q (b + q)) := by
        refine detSpec_weaken (progFwhtStage_spec rCur rN rStep rCur sub q s (b + q) hs
          (fwhtStagesFin q s (le_of_lt hs) M) hcur_bits (Or.inl (by omega)) (Or.inl (by omega)))
          (fun e ⟨⟨_, hC, hN, hSt⟩, _, _⟩ => ⟨hC, hN, hSt⟩) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, _, hN, hSt⟩, _, _⟩ hp hfr
        have hno : ∀ r, r < sub → r ≠ rCur →
            r ∉ (progFwhtStage rCur rN rStep rCur sub).mods := by
          intro r hr1 hr2 hm
          rcases progFwhtStage_mods rCur rN rStep rCur sub r hm with rfl | ⟨ha, _⟩ <;> omega
        exact ⟨hp, by rw [hfr rN (hno _ (by omega) (by omega))]; exact hN,
          by rw [hfr rStep (hno _ (by omega) (by omega))]; exact hSt⟩
      have hS2 : DetSpec (.assign rStep (.add (.var rStep) (.var rStep)))
          (fun e => e rCur = valOfIntMat (fwhtStagesFin q (s + 1) hs M) ∧
            e rN = valOfNat N ∧ e rStep = valOfNat (2 ^ s))
          (fun _ e' => Inv (s + 1) e')
          (fun _ => 4 * q + 12) := by
        refine detSpec_weaken (detSpec_assign_const rStep _ _ (fun _ => valOfNat (2 ^ (s + 1))) (4 * q + 12)
          (fun e ⟨_, _, hSt⟩ => by
            simp only [evalExpr, hSt, valOfNat]; congr 1
            rw [pow_succ, mul_two]; push_cast; ring)
          (fun e ⟨_, _, hSt⟩ => by
            have h2s : (2 ^ s).size = s + 1 := nat_size_two_pow s
            simp only [evalExpr, hSt, valOfNat, Val.bitLen_int, Int.natAbs_natCast, h2s]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨hC, hN, _⟩ he' _
        exact ⟨hs, by rw [he', envSet_ne _ (by omega)]; exact hC,
          by rw [he', envSet_ne _ (by omega)]; exact hN, by rw [he', envSet_self]⟩
      exact detSpec_seq_const hS1 hS2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
  have hI1 : DetSpec (.assign rQ (.var qReg))
      (fun env => env qReg = valOfNat q ∧ env matReg = valOfIntMat M)
      (fun env env' => env' = envSet env rQ (valOfNat q)) (fun _ => q + 2) :=
    detSpec_assign_const rQ _ _ (fun _ => valOfNat q) (q + 2)
      (fun env h => by simp [evalExpr, h.1])
      (fun env h => by simp only [evalExpr, h.1, bitLen_valOfNat]; omega)
  have hI2 : DetSpec (.assign rCur (.var matReg))
      (fun env => env rQ = valOfNat q ∧ env matReg = valOfIntMat M)
      (fun env env' => env' = envSet env rCur (valOfIntMat M)) (fun _ => M_sz) :=
    detSpec_assign_const rCur _ _ (fun _ => valOfIntMat M) M_sz
      (fun env h => by simp [evalExpr, h.2]) (fun env h => by simp [evalExpr, h.2]; exact hMatM_bl)
  have hI3 : DetSpec (.assign rN (.shiftL (.const 1) (.var rQ)))
      (fun env => env rQ = valOfNat q ∧ env rCur = valOfIntMat M)
      (fun env env' => env' = envSet env rN (valOfNat N)) (fun _ => 2 * q + 10) :=
    detSpec_assign_const rN _ _ (fun _ => valOfNat N) (2 * q + 10)
      (fun env h => by
        obtain ⟨hv, _⟩ := evalExpr_shiftL_int env (.const 1) (.var rQ) 1 q rfl h.1
        simpa [N, valOfInt, valOfNat] using hv)
      (fun env h => by
        obtain ⟨_, hc⟩ := evalExpr_shiftL_int env (.const 1) (.var rQ) 1 q rfl h.1
        rw [hc]; simp only [evalExpr, h.1, valOfInt, valOfNat, Val.bitLen_int, Int.natAbs_one,
          Int.natAbs_natCast, nat_size_one]; omega)
  have hI4 : DetSpec (.assign rStep (.const 1))
      (fun env => env rQ = valOfNat q ∧ env rCur = valOfIntMat M ∧ env rN = valOfNat N)
      (fun env env' => env' = envSet env rStep (valOfNat 1)) (fun _ => 4) :=
    detSpec_assign_const rStep _ _ (fun _ => valOfNat 1) 4
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one])
  have hFin : DetSpec (.assign dst (.var rCur))
      (fun env => Inv q env ∧ env rS = valOfNat q ∧ env rQ = valOfNat q)
      (fun _ env' => env' dst = valOfIntMat (walshWIntFin q * M)) (fun _ => M_sz) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rCur) _
      (fun _ => valOfIntMat (walshWIntFin q * M)) M_sz
      (fun env ⟨⟨_, hC, _, _⟩, _, _⟩ => by
        rw [fwhtStagesFin_full] at hC; simpa [evalExpr] using hC)
      (fun env ⟨⟨_, hC, _, _⟩, _, _⟩ => by
        have hbits : intMatMaxBits (fwhtStagesFin q q le_rfl M) ≤ b + q :=
          le_trans (intMatMaxBits_fwhtStagesFin_le q q le_rfl M) (by omega)
        have hbl := bitLen_valOfIntMat_le (fwhtStagesFin q q le_rfl M)
          (fun i j => le_trans (natAbs_size_le_intMatMaxBits _ i j) hbits)
        simp only [evalExpr, hC]; exact hbl))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hForFin := detSpec_seq_const hFor hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h4F := detSpec_seq_const hI4 hForFin
    (fun env env₁ ⟨h1, h2, h3⟩ he₁ _ =>
      ⟨⟨Nat.zero_le q, by rw [he₁, envSet_ne _ (by omega)]; exact h2,
        by rw [he₁, envSet_ne _ (by omega)]; exact h3, by rw [he₁, envSet_self]; rfl⟩,
        by rw [he₁, envSet_ne _ (by omega)]; exact h1⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h34 := detSpec_seq_const hI3 h4F
    (fun env env₁ ⟨h1, h2⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_ne _ (by omega)]; exact h2, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hI2 h34
    (fun env env₁ ⟨h1, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h23
    (fun env env₁ ⟨_, h2⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ hm_ne]; exact h2⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costWalshMulLeft
  set S := b + 2 * q + 10
  set N1 := N + 1
  set U3 := N1 ^ 3 * S
  set Uq := (q + 1) * U3
  have hN1_cu : N1 ^ 2 ≤ N1 ^ 3 := Nat.pow_le_pow_right (by dsimp only [N1]; omega) (by decide)
  have hS_U3 : S ≤ U3 := Nat.le_mul_of_pos_left S (by dsimp only [N1]; positivity)
  have hU3_Uq : U3 ≤ Uq := Nat.le_mul_of_pos_left U3 (Nat.succ_pos q)
  have hS_Uq : S ≤ Uq := le_trans hS_U3 hU3_Uq
  have hMsz_le : M_sz ≤ N1 ^ 2 * S := by
    have h1 : M_sz ≤ N1 ^ 2 * (b + q + 3) := by
      have : N1 ^ 2 * (b + q + 3) = N * N * (b + q + 3) + 2 * N * (b + q + 3) + (b + q + 3) := by
        dsimp only [N1]; ring
      have : 2 * N ≤ 2 * N * (b + q + 3) := Nat.le_mul_of_pos_right _ (by omega)
      dsimp only [M_sz]; omega
    exact le_trans h1 (Nat.mul_le_mul_left _ (by dsimp only [S]; omega))
  have hMsz_Uq : M_sz ≤ Uq :=
    le_trans (le_trans hMsz_le (Nat.mul_le_mul_right S hN1_cu)) hU3_Uq
  have hFwht_le : costFwhtStage q (b + q) ≤ 120 * U3 := by
    unfold costFwhtStage
    change 120 * N1 ^ 3 * (b + q + q + 8) ≤ 120 * U3
    calc 120 * N1 ^ 3 * (b + q + q + 8) ≤ 120 * N1 ^ 3 * S :=
          Nat.mul_le_mul_left (120 * N1 ^ 3) (by dsimp only [S]; omega)
      _ = 120 * U3 := by dsimp only [U3]; ring
  have hBbody_le : B_body ≤ 122 * U3 := by
    dsimp only [B_body]
    have h1 : 4 * q + 13 ≤ 2 * S := by dsimp only [S]; omega
    have h2 : 2 * S ≤ 2 * U3 := Nat.mul_le_mul_left 2 hS_U3
    omega
  have hFor_in : (5 * q.size + 17) + (1 + B_body + (2 * q.size + 10)) ≤ 126 * U3 := by
    have h1 : 7 * q.size + 28 ≤ 4 * S := by dsimp only [S]; omega
    have h2 : 4 * S ≤ 4 * U3 := Nat.mul_le_mul_left 4 hS_U3
    omega
  have hFor_mul : q * ((5 * q.size + 17) + (1 + B_body + (2 * q.size + 10))) ≤
      (q + 1) * (126 * U3) := Nat.mul_le_mul (Nat.le_succ q) hFor_in
  have hFor_r : (q + 1) * (126 * U3) = 126 * Uq := by dsimp only [Uq]; ring
  have htail : 3 * q + 5 * q.size + 41 ≤ 5 * S := by dsimp only [S]; omega
  have htail_q : 5 * S ≤ 5 * Uq := Nat.mul_le_mul_left 5 hS_Uq
  have hGoal : 160 * (q + 1) * (2 ^ q + 1) ^ 3 * (b + 2 * q + 10) = 160 * Uq := by
    dsimp only [Uq, U3, N1, S]; ring
  rw [hGoal]
  omega

/-! ### Section 8: Integer-to-dyadic matrix conversion and `progEvalPolyWalsh` -/

/-- Convert an `N × N` integer matrix `M` and exponent `E` into the `DyadicMat N` with entries
`⟨M i j, 0, E⟩`. Uses 8 scratch registers `[base, base + 8)`. -/
def progIntMatToDyadicMat (matReg expReg dst base : ℕ) : DetProg :=
  let rM := base
  let rE := base + 1
  let rN := base + 2
  let rI := base + 3
  let rJ := base + 4
  let rRow := base + 5
  let rDRow := base + 6
  let rOut := base + 7
  .assign rM (.var matReg) ;;
  .assign rE (.var expReg) ;;
  .assign rN (.len (.var rM)) ;;
  .assign rOut .emptyArr ;;
  progFor rI rN (
    .assign rRow (.get (.var rM) (.var rI)) ;;
    .assign rDRow .emptyArr ;;
    progFor rJ rN (
      .assign rDRow (.push (.var rDRow)
        (eTriple (.get (.var rRow) (.var rJ)) (.const 0) (.var rE)))
    ) ;;
    .assign rOut (.push (.var rOut) (.var rDRow))
  ) ;;
  .assign dst (.var rOut)

lemma progIntMatToDyadicMat_mods (matReg expReg dst base : ℕ) :
    ∀ r ∈ (progIntMatToDyadicMat matReg expReg dst base).mods, r = dst ∨ InBlock r base 8 := by
  intro r hr
  simp only [progIntMatToDyadicMat, progFor_mods, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | (rfl | rfl | rfl | (rfl | rfl) | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progIntMatToDyadicMat`. -/
def costIntMatToDyadicMat (N b E : ℕ) : ℕ :=
  100 * (N + 1) ^ 3 * (b + E.size + N.size + 14)

theorem progIntMatToDyadicMat_spec (matReg expReg dst base N b E : ℕ)
    (M : Matrix (Fin N) (Fin N) ℤ) (hb : intMatMaxBits M ≤ b)
    (hexpReg : OutBlock expReg base 8) :
    DetSpec (progIntMatToDyadicMat matReg expReg dst base)
      (fun env => env matReg = valOfIntMat M ∧ env expReg = valOfNat E)
      (fun _ env' => env' dst = valOfDyadicMat (fun i j : Fin N => ⟨M i j, 0, E⟩))
      (fun _ => costIntMatToDyadicMat N b E) := by
  unfold progIntMatToDyadicMat
  set rM := base
  set rE := base + 1
  set rN := base + 2
  set rI := base + 3
  set rJ := base + 4
  set rRow := base + 5
  set rDRow := base + 6
  set rOut := base + 7
  have he_ne : expReg ≠ rM := outBlock_ne_inBlock hexpReg ⟨by omega, by omega⟩
  set DM : DyadicMat N := fun i j => ⟨M i j, 0, E⟩
  have hMb : ∀ i j, (M i j).natAbs.size ≤ b :=
    fun i j => le_trans (natAbs_size_le_intMatMaxBits M i j) hb
  set W := b + E.size + 11
  set RM := 1 + N * (b + 3)
  set RD := 1 + N * W
  set M_sz := 1 + 2 * N + N * N * (b + 3)
  set D_sz := 1 + 2 * N + N * N * W
  have hRowM_bl : ∀ i : Fin N, (valOfFinVec valOfInt (M i)).bitLen ≤ RM :=
    fun i => bitLen_valOfIntRow_le (M i) (hMb i)
  have hMatM_bl : (valOfIntMat M).bitLen ≤ M_sz := bitLen_valOfIntMat_le M hMb
  have hDC_bl : ∀ i j : Fin N, (valOfDyadicC (DM i j)).bitLen ≤ b + E.size + 10 := fun i j => by
    have := hMb i j
    simp only [DM, bitLen_valOfDyadicC, Int.natAbs_zero, Nat.size_zero]; omega
  have hRowD_bl : ∀ i : Fin N, (valOfFinVec valOfDyadicC (DM i)).bitLen ≤ RD := fun i => by
    have := bitLen_valOfFinVec_le (enc := valOfDyadicC) (f := DM i) (B := b + E.size + 10) (hDC_bl i)
    simpa [RD, W, show 1 + (b + E.size + 10) = b + E.size + 11 by omega] using this
  have hMatD_bl : (valOfDyadicMat DM).bitLen ≤ D_sz := by
    have hall := bitLen_valOfFinVec_le (enc := fun i : Fin N => valOfFinVec valOfDyadicC (DM i))
      (f := id) (B := RD) hRowD_bl
    have heq : 1 + N * (1 + RD) = D_sz := by dsimp only [RD, D_sz]; ring
    exact le_trans hall heq.le
  set rowF : Fin N → Val := fun i => valOfFinVec valOfDyadicC (DM i)
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ N, env rM = valOfIntMat M ∧ env rE = valOfNat E ∧ env rOut = partialRow rowF i hi
  set bodyJ : DetProg :=
    .assign rDRow (.push (.var rDRow) (eTriple (.get (.var rRow) (.var rJ)) (.const 0) (.var rE)))
  set bodyI : DetProg :=
    .assign rRow (.get (.var rM) (.var rI)) ;;
    .assign rDRow .emptyArr ;;
    progFor rJ rN bodyJ ;;
    .assign rOut (.push (.var rOut) (.var rDRow))
  set B_in : ℕ := 2 * RD + 2 * RM + 2 * N.size + 6 * W + 20
  set B_forJ : ℕ := 1 + 2 + (N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10))) + (5 * N.size + 17))
  set B_outer : ℕ := 1 + (2 * M_sz + 2 * N.size + 6) + (1 + 1 + (1 + B_forJ + (2 * D_sz + 2 * RD)))
  have hForI := detSpec_for rI rN N bodyI OuterInv B_outer (by omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (fun i env v ⟨hi, h1, h2, h3⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3⟩)
    (fun i hi => by
      set iF : Fin N := ⟨i, hi⟩
      set colF : Fin N → Val := fun j => valOfDyadicC (DM iF j)
      have his : i.size ≤ N.size := nat_size_mono (le_of_lt hi)
      have hG1 : DetSpec (.assign rRow (.get (.var rM) (.var rI)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rN = valOfNat N)
          (fun _ e' => OuterInv i e' ∧ e' rN = valOfNat N ∧ e' rRow = valOfFinVec valOfInt (M iF))
          (fun _ => 2 * M_sz + 2 * N.size + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRow _ _ (fun _ => valOfFinVec valOfInt (M iF))
          (2 * M_sz + 2 * N.size + 6)
          (fun e ⟨⟨_, hM, _, _⟩, hI, _⟩ =>
            (evalExpr_get_valOfIntMat M e (.var rM) (.var rI) hi hM hI).1)
          (fun e ⟨⟨_, hM, _, _⟩, hI, _⟩ => by
            have hc := (evalExpr_get_valOfIntMat M e (.var rM) (.var rI) hi hM hI).2
            rw [hc]; simp only [evalExpr, hM, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hM, hE, hO⟩, _, hN⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact hE,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hN, by rw [he', envSet_self]⟩
      have hG2 : DetSpec (.assign rDRow .emptyArr)
          (fun e => OuterInv i e ∧ e rN = valOfNat N ∧ e rRow = valOfFinVec valOfInt (M iF))
          (fun _ e' => (∃ hj : 0 ≤ N, OuterInv i e' ∧ e' rRow = valOfFinVec valOfInt (M iF) ∧
            e' rDRow = partialRow colF 0 hj) ∧ e' rN = valOfNat N)
          (fun _ => 1) := by
        refine detSpec_weaken (detSpec_assign_const rDRow .emptyArr _ (fun _ => .arr []) 1
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hM, hE, hO⟩, hN, hR⟩ he' _
        exact ⟨⟨Nat.zero_le N,
          ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hM,
            by rw [he', envSet_ne _ (by omega)]; exact hE,
            by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hR, by rw [he', envSet_self]; rfl⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hN⟩
      set InnerInv : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ N, OuterInv i e ∧ e rRow = valOfFinVec valOfInt (M iF) ∧
          e rDRow = partialRow colF j hj
      have hForJ := detSpec_for rJ rN N bodyJ InnerInv B_in (by omega)
        (by simp [bodyJ, Stmt.mods]; omega) (by simp [bodyJ, Stmt.mods]; omega)
        (fun j e v ⟨hj, ⟨hi', hM, hE, hO⟩, hR, hDR⟩ => ⟨hj,
          ⟨hi', by rw [envSet_ne _ (by omega)]; exact hM,
            by rw [envSet_ne _ (by omega)]; exact hE,
            by rw [envSet_ne _ (by omega)]; exact hO⟩,
          by rw [envSet_ne _ (by omega)]; exact hR,
          by rw [envSet_ne _ (by omega)]; exact hDR⟩)
        (fun j hj => by
          have hjs : j.size ≤ N.size := nat_size_mono (le_of_lt hj)
          have hpr_bl : (partialRow colF j (le_of_lt hj)).bitLen ≤ RD := by
            have h1 := bitLen_partialRow_le colF j (le_of_lt hj) (hDC_bl iF)
            have h2 : j * (1 + (b + E.size + 10)) ≤ N * W := Nat.mul_le_mul (le_of_lt hj) (by omega)
            omega
          refine detSpec_weaken (detSpec_assign_const rDRow _ _
            (fun _ => partialRow colF (j + 1) hj) B_in
            (fun e ⟨⟨_, ⟨_, _, hE, _⟩, hR, hDR⟩, hJ, _⟩ => by
              obtain ⟨hv1, _⟩ := evalExpr_get_valOfFinVec valOfInt (M iF) e (.var rRow) (.var rJ) hj hR hJ
              obtain ⟨hv2, _⟩ := evalExpr_eTriple e (.get (.var rRow) (.var rJ)) (.const 0) (.var rE)
                (valOfInt (M iF ⟨j, hj⟩)) (valOfInt 0) (valOfNat E) hv1 rfl hE
              exact (evalExpr_push_partialRow colF hj e (.var rDRow) _ hDR hv2).1)
            (fun e ⟨⟨_, ⟨_, _, hE, _⟩, hR, hDR⟩, hJ, _⟩ => by
              obtain ⟨hv1, hc1⟩ := evalExpr_get_valOfFinVec valOfInt (M iF) e (.var rRow) (.var rJ) hj hR hJ
              obtain ⟨hv2, hc2⟩ := evalExpr_eTriple e (.get (.var rRow) (.var rJ)) (.const 0) (.var rE)
                (valOfInt (M iF ⟨j, hj⟩)) (valOfInt 0) (valOfNat E) hv1 rfl hE
              have hc3 := (evalExpr_push_partialRow colF hj e (.var rDRow) _ hDR hv2).2
              have hrm := hRowM_bl iF
              have hmb := hMb iF ⟨j, hj⟩
              have hdcb : (colF ⟨j, hj⟩).bitLen ≤ b + E.size + 10 := hDC_bl iF ⟨j, hj⟩
              rw [hc3, hc2, hc1]
              simp only [evalExpr, hR, hJ, hE, hDR, bitLen_valOfNat, bitLen_valOfInt,
                Int.natAbs_zero, Nat.size_zero]
              dsimp only [B_in, W]; omega))
            (fun _ h => h) ?_ (fun _ _ => le_rfl)
          intro e e' ⟨⟨_, ⟨hi', hM, hE, hO⟩, hR, _⟩, _, _⟩ he' _
          exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hM,
            by rw [he', envSet_ne _ (by omega)]; exact hE,
            by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
            by rw [he', envSet_ne _ (by omega)]; exact hR, by rw [he', envSet_self]⟩)
      have hG4 : DetSpec (.assign rOut (.push (.var rOut) (.var rDRow)))
          (fun e => InnerInv N e ∧ e rJ = valOfNat N ∧ e rN = valOfNat N)
          (fun _ e' => OuterInv (i + 1) e')
          (fun _ => 2 * D_sz + 2 * RD) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _
          (fun _ => partialRow rowF (i + 1) hi) (2 * D_sz + 2 * RD)
          (fun e ⟨⟨_, ⟨_, _, _, hO⟩, _, hDR⟩, _, _⟩ => by
            have hrf : partialRow colF N le_rfl = rowF iF :=
              partialRow_valOfFinVec valOfDyadicC (DM iF)
            rw [hrf] at hDR
            exact (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rDRow) hO hDR).1)
          (fun e ⟨⟨_, ⟨_, _, _, hO⟩, _, hDR⟩, _, _⟩ => by
            have hrf : partialRow colF N le_rfl = rowF iF :=
              partialRow_valOfFinVec valOfDyadicC (DM iF)
            rw [hrf] at hDR
            have hc := (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rDRow) hO hDR).2
            have hpo : (partialRow rowF i (le_of_lt hi)).bitLen ≤ D_sz := by
              have h1 := bitLen_partialRow_le rowF i (le_of_lt hi) hRowD_bl
              have h2 : i * (1 + RD) ≤ N * (1 + RD) := Nat.mul_le_mul_right _ (le_of_lt hi)
              have h3 : 1 + N * (1 + RD) = D_sz := by dsimp only [RD, D_sz]; ring
              omega
            have hrb : (rowF ⟨i, hi⟩).bitLen ≤ RD := hRowD_bl ⟨i, hi⟩
            rw [hc]; simp only [evalExpr, hO, hDR]; dsimp only [iF]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, ⟨_, hM, hE, _⟩, _, _⟩, _, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact hE, by rw [he', envSet_self]⟩
      have h34 := detSpec_seq_const hForJ hG4
        (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h234 := detSpec_seq_const hG2 h34
        (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const hG1 h234
        (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
  have hI1 : DetSpec (.assign rM (.var matReg))
      (fun env => env matReg = valOfIntMat M ∧ env expReg = valOfNat E)
      (fun env env' => env' = envSet env rM (valOfIntMat M)) (fun _ => M_sz) :=
    detSpec_assign_const rM _ _ (fun _ => valOfIntMat M) M_sz
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1]; exact hMatM_bl)
  have hI2 : DetSpec (.assign rE (.var expReg))
      (fun env => env rM = valOfIntMat M ∧ env expReg = valOfNat E)
      (fun env env' => env' = envSet env rE (valOfNat E)) (fun _ => E.size + 2) :=
    detSpec_assign_const rE _ _ (fun _ => valOfNat E) (E.size + 2)
      (fun env h => by simp [evalExpr, h.2])
      (fun env h => by simp only [evalExpr, h.2, bitLen_valOfNat]; omega)
  have hI3 : DetSpec (.assign rN (.len (.var rM)))
      (fun env => env rM = valOfIntMat M ∧ env rE = valOfNat E)
      (fun env env' => env' = envSet env rN (valOfNat N)) (fun _ => 2 * M_sz) :=
    detSpec_assign_const rN _ _ (fun _ => valOfNat N) (2 * M_sz)
      (fun env h => (evalExpr_len_valOfIntMat M env (.var rM) h.1).1)
      (fun env h => by
        have hc := (evalExpr_len_valOfIntMat M env (.var rM) h.1).2
        rw [hc]; simp only [evalExpr, h.1]; omega)
  have hI4 : DetSpec (.assign rOut .emptyArr)
      (fun env => env rM = valOfIntMat M ∧ env rE = valOfNat E ∧ env rN = valOfNat N)
      (fun env env' => env' = envSet env rOut (.arr [])) (fun _ => 1) :=
    detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun env => OuterInv N env ∧ env rI = valOfNat N ∧ env rN = valOfNat N)
      (fun _ env' => env' dst = valOfDyadicMat DM) (fun _ => D_sz) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfDyadicMat DM) D_sz
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        have hfull : partialRow rowF N le_rfl = valOfDyadicMat DM :=
          partialRow_valOfFinVec (fun i : Fin N => valOfFinVec valOfDyadicC (DM i)) id
        rw [hfull] at hO; simpa [evalExpr] using hO)
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        have hfull : partialRow rowF N le_rfl = valOfDyadicMat DM :=
          partialRow_valOfFinVec (fun i : Fin N => valOfFinVec valOfDyadicC (DM i)) id
        rw [hfull] at hO; simp only [evalExpr, hO]; exact hMatD_bl))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hForFin := detSpec_seq_const hForI hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h4F := detSpec_seq_const hI4 hForFin
    (fun env env₁ ⟨h1, h2, h3⟩ he₁ _ =>
      ⟨⟨Nat.zero_le N, by rw [he₁, envSet_ne _ (by omega)]; exact h1,
        by rw [he₁, envSet_ne _ (by omega)]; exact h2, by rw [he₁, envSet_self]; rfl⟩,
        by rw [he₁, envSet_ne _ (by omega)]; exact h3⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h34 := detSpec_seq_const hI3 h4F
    (fun env env₁ ⟨h1, h2⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_ne _ (by omega)]; exact h2, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hI2 h34
    (fun env env₁ ⟨h1, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h23
    (fun env env₁ ⟨_, h2⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ he_ne]; exact h2⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costIntMatToDyadicMat
  set S := b + E.size + N.size + 14
  set N1 := N + 1
  set U1 := N1 * S
  set U2 := N1 ^ 2 * S
  set U3 := N1 ^ 3 * S
  have hN1_sq : N1 ≤ N1 ^ 2 := Nat.le_self_pow (by decide) N1
  have hN1_cu : N1 ^ 2 ≤ N1 ^ 3 := Nat.pow_le_pow_right (by dsimp only [N1]; omega) (by decide)
  have hU12 : U1 ≤ U2 := Nat.mul_le_mul_right S hN1_sq
  have hU23 : U2 ≤ U3 := Nat.mul_le_mul_right S hN1_cu
  have hS_U1 : S ≤ U1 := Nat.le_mul_of_pos_left S (by dsimp only [N1]; omega)
  have hS_U2 : S ≤ U2 := le_trans hS_U1 hU12
  have hS_U3 : S ≤ U3 := le_trans hS_U2 hU23
  have hRM_le : RM ≤ U1 := by
    have h1 : 1 + N * (b + 3) ≤ N1 * (b + 3) := by
      have : N1 * (b + 3) = N * (b + 3) + (b + 3) := by dsimp only [N1]; ring
      omega
    have h2 : N1 * (b + 3) ≤ N1 * S := Nat.mul_le_mul_left N1 (by dsimp only [S]; omega)
    dsimp only [RM, U1]; omega
  have hW_pos : 1 ≤ W := by dsimp only [W]; omega
  have hW_le : W ≤ S := by dsimp only [W, S]; omega
  have hRD_le : RD ≤ U1 := by
    have h1 : 1 + N * W ≤ N1 * W := by
      have : N1 * W = N * W + W := by dsimp only [N1]; ring
      omega
    have h2 : N1 * W ≤ N1 * S := Nat.mul_le_mul_left N1 hW_le
    dsimp only [RD, U1]; omega
  have hRD_U2 : RD ≤ U2 := le_trans hRD_le hU12
  have hMsz_le : M_sz ≤ U2 := by
    have h1 : M_sz ≤ N1 ^ 2 * (b + 3) := by
      have : N1 ^ 2 * (b + 3) = N * N * (b + 3) + 2 * N * (b + 3) + (b + 3) := by dsimp only [N1]; ring
      have : 2 * N ≤ 2 * N * (b + 3) := Nat.le_mul_of_pos_right _ (by omega)
      dsimp only [M_sz]; omega
    exact le_trans h1 (Nat.mul_le_mul_left _ (by dsimp only [S]; omega))
  have hDsz_le : D_sz ≤ U2 := by
    have h1 : D_sz ≤ N1 ^ 2 * W := by
      have : N1 ^ 2 * W = N * N * W + 2 * N * W + W := by dsimp only [N1]; ring
      have : 2 * N ≤ 2 * N * W := Nat.le_mul_of_pos_right _ hW_pos
      dsimp only [D_sz]; omega
    exact le_trans h1 (Nat.mul_le_mul_left _ hW_le)
  have hMsz_U3 : M_sz ≤ U3 := le_trans hMsz_le hU23
  have hDsz_U3 : D_sz ≤ U3 := le_trans hDsz_le hU23
  have hBin_le : B_in ≤ 12 * U1 := by
    have h1 : 2 * N.size + 6 * W + 20 ≤ 8 * S := by dsimp only [W, S]; omega
    have h2 : 8 * S ≤ 8 * U1 := Nat.mul_le_mul_left 8 hS_U1
    dsimp only [B_in]; omega
  have hForJ_le : B_forJ ≤ 24 * U2 := by
    dsimp only [B_forJ]
    have h1 : 7 * N.size + 28 ≤ 7 * S := by dsimp only [S]; omega
    have h2 : 7 * S ≤ 7 * U1 := Nat.mul_le_mul_left 7 hS_U1
    have hin : (5 * N.size + 17) + (1 + B_in + (2 * N.size + 10)) ≤ 19 * U1 := by omega
    have hmul : N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10))) ≤
        N1 * (19 * U1) := Nat.mul_le_mul (Nat.le_succ N) hin
    have hr : N1 * (19 * U1) = 19 * U2 := by dsimp only [U1, U2]; ring
    have htail : 5 * N.size + 20 ≤ 5 * S := by dsimp only [S]; omega
    have htail2 : 5 * S ≤ 5 * U2 := Nat.mul_le_mul_left 5 hS_U2
    omega
  have hBouter_le : B_outer ≤ 32 * U2 := by
    dsimp only [B_outer]
    have h1 : 2 * N.size + 10 ≤ 2 * S := by dsimp only [S]; omega
    have h2 : 2 * S ≤ 2 * U2 := Nat.mul_le_mul_left 2 hS_U2
    omega
  have hForI_in : (5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10)) ≤ 39 * U2 := by
    have h1 : 7 * N.size + 28 ≤ 7 * S := by dsimp only [S]; omega
    have h2 : 7 * S ≤ 7 * U2 := Nat.mul_le_mul_left 7 hS_U2
    omega
  have hForI_mul : N * ((5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10))) ≤
      N1 * (39 * U2) := Nat.mul_le_mul (Nat.le_succ N) hForI_in
  have hForI_r : N1 * (39 * U2) = 39 * U3 := by dsimp only [U2, U3]; ring
  have htail : E.size + 5 * N.size + 28 ≤ 6 * S := by dsimp only [S]; omega
  have htail3 : 6 * S ≤ 6 * U3 := Nat.mul_le_mul_left 6 hS_U3
  have hGoal : 100 * (N + 1) ^ 3 * (b + E.size + N.size + 14) = 100 * U3 := by
    dsimp only [U3, N1, S]; ring
  rw [hGoal]
  omega

/-- Certified `BitWhile` dyadic Walsh basis evaluator taking `(q, irredMask, t, seed)`
(`irredMask = CompilerMath.minIrredMask q`, `seed = valOfWalshSeed q t ω`) and outputting the
exact `DyadicMat (2^q)` representing `CompilerMath.polyWalshWord q hq t ω`.
Uses 43 scratch registers `[base, base + 43)`. -/
def progEvalPolyWalsh (qReg irredReg tReg seedReg dst base : ℕ) : DetProg :=
  let rQ := base
  let rIrred := base + 1
  let rT := base + 2
  let rSeed := base + 3
  let rM := base + 4
  let rLayers := base + 5
  let rL := base + 6
  let rLayerBits := base + 7
  let rCoeffs := base + 8
  let rSigns := base + 9
  let rMat := base + 10
  let rExp := base + 11
  let rL1 := base + 12
  let sub := base + 13
  .assign rQ (.var qReg) ;;
  .assign rIrred (.var irredReg) ;;
  .assign rT (.var tReg) ;;
  .assign rSeed (.var seedReg) ;;
  .assign rM (.mul (.const 2) (.var rT)) ;;
  .assign rLayers (.mul (.const 8) (.var rT)) ;;
  .assign rLayerBits (.get (.var rSeed) (.const 0)) ;;
  progPackLayerCoeffs rLayerBits rM rQ rCoeffs sub ;;
  progEvalSignVec rCoeffs rM rQ rIrred rSigns sub ;;
  progDiagMat rSigns rMat sub ;;
  progFor rL rLayers (
    .assign rL1 (.add (.var rL) (.const 1)) ;;
    .assign rLayerBits (.get (.var rSeed) (.var rL1)) ;;
    progPackLayerCoeffs rLayerBits rM rQ rCoeffs sub ;;
    progEvalSignVec rCoeffs rM rQ rIrred rSigns sub ;;
    progWalshMulLeft rQ rMat rMat sub ;;
    progSignMulLeft rSigns rMat rMat sub
  ) ;;
  .assign rExp (.mul (.mul (.const 4) (.var rT)) (.var rQ)) ;;
  progIntMatToDyadicMat rMat rExp dst sub

lemma progEvalPolyWalsh_mods (qReg irredReg tReg seedReg dst base : ℕ) :
    ∀ r ∈ (progEvalPolyWalsh qReg irredReg tReg seedReg dst base).mods,
      r = dst ∨ InBlock r base 43 := by
  intro r hr
  simp only [progEvalPolyWalsh, progFor_mods, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hpl0 | hev0 | hdg |
      (rfl | rfl | rfl | hpl | hev | hwm | hsm) | rfl | hd
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progPackLayerCoeffs_mods (base + 7) (base + 4) base (base + 8) (base + 13) r hpl0 with
      rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progEvalSignVec_mods (base + 8) (base + 4) base (base + 1) (base + 9) (base + 13) r hev0
      with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progDiagMat_mods (base + 9) (base + 10) (base + 13) r hdg with
      rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progPackLayerCoeffs_mods (base + 7) (base + 4) base (base + 8) (base + 13) r hpl with
      rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progEvalSignVec_mods (base + 8) (base + 4) base (base + 1) (base + 9) (base + 13) r hev
      with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progWalshMulLeft_mods base (base + 10) (base + 10) (base + 13) r hwm with
      rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progSignMulLeft_mods (base + 9) (base + 10) (base + 10) (base + 13) r hsm with
      rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntMatToDyadicMat_mods (base + 10) (base + 11) dst (base + 13) r hd with
      rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound `C * (2^q)^3 * (t + 2)^3 * (q + 2)^3` for `progEvalPolyWalsh`. -/
def costEvalPolyWalsh (q t : ℕ) : ℕ :=
  600000 * (2 ^ q) ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3

private def seedPrefix (q t : ℕ) (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q)))
    (k : ℕ) (hk : k ≤ 8 * t) : Fin (k + 1) → Fin (2 * t) → Bits (Fin q) :=
  fun ℓ j b => ω (Walsh.seedIdx ⟨ℓ.val, by omega⟩ j b)

private lemma seedPrefix_init (q t : ℕ) (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q)))
    {k : ℕ} (hk : k < 8 * t) :
    Fin.init (seedPrefix q t ω (k + 1) hk) = seedPrefix q t ω k (le_of_lt hk) := by
  funext ℓ j b
  rfl

private lemma seedPrefix_full (q t : ℕ) (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) :
    seedPrefix q t ω (8 * t) le_rfl = fun ℓ j b => ω (Walsh.seedIdx ℓ j b) := by
  funext ℓ j b
  rfl

private lemma epw_packBd (q t : ℕ) :
    costPackLayerCoeffs (2 * t) q ≤ 1800 * (t + 2) ^ 2 * (q + 2) ^ 2 := by
  unfold costPackLayerCoeffs
  have h1 : 2 * t + 1 ≤ 2 * (t + 2) := by omega
  have hq : q + 2 ≤ (q + 2) ^ 2 := Nat.le_self_pow (by decide) (q + 2)
  have h2a : (2 * t + 1) * (q + 2) ≤ 2 * (t + 2) * (q + 2) ^ 2 := Nat.mul_le_mul h1 hq
  have h2b : (q + 2) ^ 2 ≤ (t + 2) * (q + 2) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : (2 * t + 1) * (q + 2) + (q + 2) ^ 2 ≤ 3 * (t + 2) * (q + 2) ^ 2 := by
    have hr : 3 * (t + 2) * (q + 2) ^ 2 = 2 * (t + 2) * (q + 2) ^ 2 + (t + 2) * (q + 2) ^ 2 := by ring
    omega
  calc 200 * (2 * t + 1) * ((2 * t + 1) * (q + 2) + (q + 2) ^ 2)
      ≤ 200 * (2 * (t + 2)) * (3 * (t + 2) * (q + 2) ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 200 h1) h2
    _ = 1200 * ((t + 2) ^ 2 * (q + 2) ^ 2) := by ring
    _ ≤ 1800 * ((t + 2) ^ 2 * (q + 2) ^ 2) := Nat.mul_le_mul_right _ (by omega)
    _ = 1800 * (t + 2) ^ 2 * (q + 2) ^ 2 := by ring

private lemma epw_evalSignBd (q t : ℕ) (hq : 1 ≤ q) :
    costEvalSignVec q (2 * t) ≤ 30000 * (2 ^ q) ^ 2 * (t + 2) ^ 2 * (q + 2) ^ 3 := by
  unfold costEvalSignVec costKfPolyEval
  let N := 2 ^ q
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hNsq1 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN1
  have h2 : 2 * t + 1 ≤ 2 * (t + 2) := by omega
  have ht12 : t + 2 ≤ (t + 2) ^ 2 := Nat.le_self_pow (by decide) (t + 2)
  have ht1 : 1 ≤ (t + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hq13 : q + 2 ≤ (q + 2) ^ 3 := Nat.le_self_pow (by decide) (q + 2)
  have hq1 : 1 ≤ (q + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h2sq : (2 * t + 1) ^ 2 ≤ 4 * (t + 2) ^ 2 := by
    calc (2 * t + 1) ^ 2 ≤ (2 * (t + 2)) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = 4 * (t + 2) ^ 2 := by ring
  set K0 := (t + 2) ^ 2 * (q + 2) ^ 3
  set K1 := N * K0
  set K2 := N ^ 2 * K0
  have hK1 : 9000 * (2 * t + 1) * (q + 2) ^ 3 ≤ 18000 * K0 := by
    have ha : 2 * t + 1 ≤ 2 * (t + 2) ^ 2 := by omega
    calc 9000 * (2 * t + 1) * (q + 2) ^ 3
        ≤ 9000 * (2 * (t + 2) ^ 2) * (q + 2) ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9000 ha)
      _ = 18000 * K0 := by dsimp only [K0]; ring
  have hK2 : 20 * (2 * t + 1) ^ 2 * (q + 2) ≤ 80 * K0 := by
    calc 20 * (2 * t + 1) ^ 2 * (q + 2)
        ≤ 20 * (4 * (t + 2) ^ 2) * (q + 2) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 20 h2sq) hq13
      _ = 80 * K0 := by dsimp only [K0]; ring
  have hIn : (9000 * (2 * t + 1) * (q + 2) ^ 3 + 20 * (2 * t + 1) ^ 2 * (q + 2)) +
      20 * N + 100 * (q + 2) ≤ 18200 * K1 := by
    have hA : K0 ≤ K1 := Nat.le_mul_of_pos_left K0 (by omega)
    have hB : N ≤ K1 := Nat.le_mul_of_pos_right N (Nat.mul_pos ht1 hq1)
    have hC : q + 2 ≤ K1 := by
      calc q + 2 = 1 * (1 * (q + 2)) := by ring
        _ ≤ N * ((t + 2) ^ 2 * (q + 2) ^ 3) :=
          Nat.mul_le_mul hN1 (Nat.mul_le_mul ht1 hq13)
    omega
  have hMul : N * ((9000 * (2 * t + 1) * (q + 2) ^ 3 + 20 * (2 * t + 1) ^ 2 * (q + 2)) +
      20 * N + 100 * (q + 2)) ≤ 18200 * K2 := by
    calc N * _ ≤ N * (18200 * K1) := Nat.mul_le_mul_left N hIn
      _ = 18200 * K2 := by dsimp only [K1, K2]; ring
  have hTail1 : 100 * (2 * t + 1) * (q + 2) ≤ 200 * K2 := by
    have ha : 2 * t + 1 ≤ 2 * (t + 2) ^ 2 := by omega
    calc 100 * (2 * t + 1) * (q + 2)
        = 100 * (1 * ((2 * t + 1) * (q + 2))) := by ring
      _ ≤ 100 * (N ^ 2 * ((2 * (t + 2) ^ 2) * (q + 2) ^ 3)) :=
        Nat.mul_le_mul_left 100 (Nat.mul_le_mul hNsq1 (Nat.mul_le_mul ha hq13))
      _ = 200 * K2 := by dsimp only [K2, K0]; ring
  have hTail2 : q + 2 ≤ K2 := by
    calc q + 2 = 1 * (1 * (q + 2)) := by ring
      _ ≤ N ^ 2 * ((t + 2) ^ 2 * (q + 2) ^ 3) :=
        Nat.mul_le_mul hNsq1 (Nat.mul_le_mul ht1 hq13)
  have hGoal : 30000 * N ^ 2 * (t + 2) ^ 2 * (q + 2) ^ 3 = 30000 * K2 := by
    dsimp only [K2, K0]; ring
  change N * ((9000 * (2 * t + 1) * (q + 2) ^ 3 + 20 * (2 * t + 1) ^ 2 * (q + 2)) +
      20 * N + 100 * (q + 2)) + 100 * (2 * t + 1) * (q + 2) + 100 * (q + 2) ≤
      30000 * N ^ 2 * (t + 2) ^ 2 * (q + 2) ^ 3
  rw [hGoal]
  omega

private lemma epw_diagBd (q : ℕ) (hq : 1 ≤ q) :
    costDiagMat (2 ^ q) ≤ 2000 * (2 ^ q) ^ 3 * (q + 2) := by
  unfold costDiagMat
  rw [nat_size_two_pow]
  have hN2 : 2 ≤ 2 ^ q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  have hN1_cube : (2 ^ q + 1) ^ 3 ≤ 8 * (2 ^ q) ^ 3 := by
    calc (2 ^ q + 1) ^ 3 ≤ (2 * 2 ^ q) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (2 ^ q) ^ 3 := by ring
  have hq5 : q + 1 + 4 ≤ 3 * (q + 2) := by omega
  have hmul := Nat.mul_le_mul hN1_cube hq5
  calc 80 * (2 ^ q + 1) ^ 3 * (q + 1 + 4)
      = 80 * ((2 ^ q + 1) ^ 3 * (q + 1 + 4)) := by ring
    _ ≤ 80 * ((8 * (2 ^ q) ^ 3) * (3 * (q + 2))) := Nat.mul_le_mul_left 80 hmul
    _ = 1920 * ((2 ^ q) ^ 3 * (q + 2)) := by ring
    _ ≤ 2000 * ((2 ^ q) ^ 3 * (q + 2)) := Nat.mul_le_mul_right _ (by omega)
    _ = 2000 * (2 ^ q) ^ 3 * (q + 2) := by ring

private lemma epw_walshBd (q t : ℕ) (hq : 1 ≤ q) :
    costWalshMulLeft q (1 + 8 * t * q) ≤ 25000 * (2 ^ q) ^ 3 * (t + 2) * (q + 2) ^ 2 := by
  unfold costWalshMulLeft
  have hN2 : 2 ≤ 2 ^ q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  have hN1_cube : (2 ^ q + 1) ^ 3 ≤ 8 * (2 ^ q) ^ 3 := by
    calc (2 ^ q + 1) ^ 3 ≤ (2 * 2 ^ q) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (2 ^ q) ^ 3 := by ring
  have h1 : (q + 1) ≤ (q + 2) := by omega
  have h2 : 1 + 8 * t * q + 2 * q + 10 ≤ 12 * (t + 2) * (q + 2) := by nlinarith only []
  have h3 : (q + 1) * (2 ^ q + 1) ^ 3 ≤ (q + 2) * (8 * (2 ^ q) ^ 3) := Nat.mul_le_mul h1 hN1_cube
  have h4 := Nat.mul_le_mul h3 h2
  calc 160 * (q + 1) * (2 ^ q + 1) ^ 3 * (1 + 8 * t * q + 2 * q + 10)
      = 160 * (((q + 1) * (2 ^ q + 1) ^ 3) * (1 + 8 * t * q + 2 * q + 10)) := by ring
    _ ≤ 160 * (((q + 2) * (8 * (2 ^ q) ^ 3)) * (12 * (t + 2) * (q + 2))) := Nat.mul_le_mul_left 160 h4
    _ = 15360 * ((2 ^ q) ^ 3 * (t + 2) * (q + 2) ^ 2) := by ring
    _ ≤ 25000 * ((2 ^ q) ^ 3 * (t + 2) * (q + 2) ^ 2) := Nat.mul_le_mul_right _ (by omega)
    _ = 25000 * (2 ^ q) ^ 3 * (t + 2) * (q + 2) ^ 2 := by ring

private lemma epw_signMulBd (q t : ℕ) (hq : 1 ≤ q) :
    costSignMulLeft (2 ^ q) (1 + 8 * t * q) ≤ 10000 * (2 ^ q) ^ 3 * (t + 2) * (q + 2) := by
  unfold costSignMulLeft
  rw [nat_size_two_pow]
  have hN2 : 2 ≤ 2 ^ q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  have hN1_cube : (2 ^ q + 1) ^ 3 ≤ 8 * (2 ^ q) ^ 3 := by
    calc (2 ^ q + 1) ^ 3 ≤ (2 * 2 ^ q) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (2 ^ q) ^ 3 := by ring
  have h1 : 1 + 8 * t * q + (q + 1) + 6 ≤ 12 * (t + 2) * (q + 2) := by nlinarith only []
  have h2 := Nat.mul_le_mul hN1_cube h1
  calc 80 * (2 ^ q + 1) ^ 3 * (1 + 8 * t * q + (q + 1) + 6)
      = 80 * ((2 ^ q + 1) ^ 3 * (1 + 8 * t * q + (q + 1) + 6)) := by ring
    _ ≤ 80 * ((8 * (2 ^ q) ^ 3) * (12 * (t + 2) * (q + 2))) := Nat.mul_le_mul_left 80 h2
    _ = 7680 * ((2 ^ q) ^ 3 * (t + 2) * (q + 2)) := by ring
    _ ≤ 10000 * ((2 ^ q) ^ 3 * (t + 2) * (q + 2)) := Nat.mul_le_mul_right _ (by omega)
    _ = 10000 * (2 ^ q) ^ 3 * (t + 2) * (q + 2) := by ring

private def evalPolyWalshInv (base q t : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) (k : ℕ) (env : ℕ → Val) : Prop :=
  ∃ hk : k ≤ 8 * t,
    env base = valOfNat q ∧ env (base + 1) = valOfNat (CompilerMath.minIrredMask q) ∧
    env (base + 2) = valOfNat t ∧ env (base + 3) = valOfWalshSeed q t ω ∧
    env (base + 4) = valOfNat (2 * t) ∧
    env (base + 10) = valOfIntMat (polyWordWIntFin q k (seedPrefix q t ω k hk))

private def evalPolyWalshLoopBody (base : ℕ) : DetProg :=
  .assign (base + 12) (.add (.var (base + 6)) (.const 1)) ;;
  .assign (base + 7) (.get (.var (base + 3)) (.var (base + 12))) ;;
  progPackLayerCoeffs (base + 7) (base + 4) base (base + 8) (base + 13) ;;
  progEvalSignVec (base + 8) (base + 4) base (base + 1) (base + 9) (base + 13) ;;
  progWalshMulLeft base (base + 10) (base + 10) (base + 13) ;;
  progSignMulLeft (base + 9) (base + 10) (base + 10) (base + 13)

private lemma progEvalPolyWalsh_loop_spec (base q t : ℕ) (hq : 1 ≤ q)
    (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) :
    DetSpec (progFor (base + 6) (base + 5) (evalPolyWalshLoopBody base))
      (fun env => evalPolyWalshInv base q t ω 0 env ∧ env (base + 5) = valOfNat (8 * t))
      (fun _ env' => evalPolyWalshInv base q t ω (8 * t) env' ∧
        env' (base + 6) = valOfNat (8 * t) ∧ env' (base + 5) = valOfNat (8 * t))
      (fun _ => 1 + 2 + ((8 * t) * ((5 * (8 * t).size + 17) +
        (1 + 70000 * (2 ^ q) ^ 3 * (t + 2) ^ 2 * (q + 2) ^ 3 + (2 * (8 * t).size + 10))) +
        (5 * (8 * t).size + 17))) := by
  set rQ := base
  set rIrred := base + 1
  set rT := base + 2
  set rSeed := base + 3
  set rM := base + 4
  set rLayers := base + 5
  set rL := base + 6
  set rLayerBits := base + 7
  set rCoeffs := base + 8
  set rSigns := base + 9
  set rMat := base + 10
  set rL1 := base + 12
  set sub := base + 13
  let N := 2 ^ q
  let irred := CompilerMath.minIrredMask q
  let m := 2 * t
  let L := 8 * t
  have hN2 : 2 ≤ N := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  have hSeed_bl : (valOfWalshSeed q t ω).bitLen ≤ 80 * (t + 1) ^ 2 * (q + 1) :=
    bitLen_valOfWalshSeed_le q t ω
  set seedLayerVal : Fin (L + 1) → Val := fun ℓ =>
    valOfFinVec (fun j : Fin m => valOfBits (fun b : Fin q => ω (Walsh.seedIdx ℓ j b))) id
  set seedMasks : Fin (L + 1) → Fin m → ℕ := fun ℓ j =>
    CompilerMath.maskOfBits (fun b : Fin q => ω (Walsh.seedIdx ℓ j b))
  have hMaskLt : ∀ (ℓ : Fin (L + 1)) (j : Fin m), seedMasks ℓ j < N :=
    fun ℓ j => CompilerMath.maskOfBits_lt _
  set B_loop : ℕ := 70000 * N ^ 3 * (t + 2) ^ 2 * (q + 2) ^ 3
  exact detSpec_for rL rLayers L (evalPolyWalshLoopBody base) (evalPolyWalshInv base q t ω) B_loop (by omega)
    (by
      simp only [evalPolyWalshLoopBody, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
      rintro (h | h | h | h | h | h)
      · omega
      · omega
      · rcases progPackLayerCoeffs_mods rLayerBits rM rQ rCoeffs sub rL h with h1 | ⟨h1, _⟩ <;> omega
      · rcases progEvalSignVec_mods rCoeffs rM rQ rIrred rSigns sub rL h with h1 | ⟨h1, _⟩ <;> omega
      · rcases progWalshMulLeft_mods rQ rMat rMat sub rL h with h1 | ⟨h1, _⟩ <;> omega
      · rcases progSignMulLeft_mods rSigns rMat rMat sub rL h with h1 | ⟨h1, _⟩ <;> omega)
    (by
      simp only [evalPolyWalshLoopBody, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
      rintro (h | h | h | h | h | h)
      · omega
      · omega
      · rcases progPackLayerCoeffs_mods rLayerBits rM rQ rCoeffs sub rLayers h with h1 | ⟨h1, _⟩ <;> omega
      · rcases progEvalSignVec_mods rCoeffs rM rQ rIrred rSigns sub rLayers h with h1 | ⟨h1, _⟩ <;> omega
      · rcases progWalshMulLeft_mods rQ rMat rMat sub rLayers h with h1 | ⟨h1, _⟩ <;> omega
      · rcases progSignMulLeft_mods rSigns rMat rMat sub rLayers h with h1 | ⟨h1, _⟩ <;> omega)
    (fun k env v ⟨hk, h1, h2, h3, h4, h5, h6⟩ => ⟨hk,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3,
      by rw [envSet_ne _ (by omega)]; exact h4,
      by rw [envSet_ne _ (by omega)]; exact h5,
      by rw [envSet_ne _ (by omega)]; exact h6⟩)
    (fun k hk => by
      set ℓF : Fin (L + 1) := ⟨k + 1, by omega⟩
      have hks : k.size ≤ L := le_trans (nat_size_le_self k) (le_of_lt hk)
      have hk1s : (k + 1).size ≤ L + 1 := le_trans (nat_size_le_self (k + 1)) (by omega)
      have hL1 : DetSpec (.assign rL1 (.add (.var rL) (.const 1)))
          (fun e => evalPolyWalshInv base q t ω k e ∧ e rL = valOfNat k ∧ e rLayers = valOfNat L)
          (fun _ e' => evalPolyWalshInv base q t ω k e' ∧ e' rL1 = valOfNat (k + 1))
          (fun _ => 2 * L + 12) := by
        refine detSpec_weaken (detSpec_assign_const rL1 _ _ (fun _ => valOfNat (k + 1)) (2 * L + 12)
          (fun e ⟨_, hL, _⟩ => (evalExpr_add_nat e (.var rL) (.const 1) k 1 hL rfl).1)
          (fun e ⟨_, hL, _⟩ => by
            have hc := (evalExpr_add_nat e (.var rL) (.const 1) k 1 hL rfl).2
            rw [hc]; simp only [evalExpr, hL, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
              Int.natAbs_one, nat_size_one]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hk', h1, h2, h3, h4, h5, h6⟩, _, _⟩ he' _
        exact ⟨⟨hk', by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact h3,
          by rw [he', envSet_ne _ (by omega)]; exact h4,
          by rw [he', envSet_ne _ (by omega)]; exact h5,
          by rw [he', envSet_ne _ (by omega)]; exact h6⟩, by rw [he', envSet_self]⟩
      have hL2 : DetSpec (.assign rLayerBits (.get (.var rSeed) (.var rL1)))
          (fun e => evalPolyWalshInv base q t ω k e ∧ e rL1 = valOfNat (k + 1))
          (fun _ e' => evalPolyWalshInv base q t ω k e' ∧ e' rLayerBits = seedLayerVal ℓF)
          (fun _ => 160 * (t + 1) ^ 2 * (q + 1) + 2 * L + 10) := by
        refine detSpec_weaken (detSpec_assign_const rLayerBits _ _ (fun _ => seedLayerVal ℓF)
          (160 * (t + 1) ^ 2 * (q + 1) + 2 * L + 10)
          (fun e ⟨⟨_, _, _, _, hS, _, _⟩, h1⟩ =>
            (evalExpr_get_valOfFinVec seedLayerVal id e (.var rSeed) (.var rL1) ℓF.isLt hS h1).1)
          (fun e ⟨⟨_, _, _, _, hS, _, _⟩, h1⟩ => by
            change e rSeed = valOfWalshSeed q t ω at hS
            have hc := (evalExpr_get_valOfFinVec seedLayerVal id e (.var rSeed) (.var rL1) ℓF.isLt hS h1).2
            have hSbl1 : (valOfWalshSeed q t ω).bitLen ≤ 80 * ((t + 1) ^ 2 * (q + 1)) := by
              simpa [Nat.mul_assoc] using hSeed_bl
            have hSbl2 : (valOfFinVec seedLayerVal id).bitLen ≤ 80 * ((t + 1) ^ 2 * (q + 1)) := hSbl1
            have h160 : 160 * (t + 1) ^ 2 * (q + 1) = 160 * ((t + 1) ^ 2 * (q + 1)) := by ring
            rw [hc, h160]; simp only [evalExpr, hS, h1, bitLen_valOfNat]; dsimp only [ℓF]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hk', h1, h2, h3, h4, h5, h6⟩, _⟩ he' _
        exact ⟨⟨hk', by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact h3,
          by rw [he', envSet_ne _ (by omega)]; exact h4,
          by rw [he', envSet_ne _ (by omega)]; exact h5,
          by rw [he', envSet_ne _ (by omega)]; exact h6⟩, by rw [he', envSet_self]⟩
      have hL3 : DetSpec (progPackLayerCoeffs rLayerBits rM rQ rCoeffs sub)
          (fun e => evalPolyWalshInv base q t ω k e ∧ e rLayerBits = seedLayerVal ℓF)
          (fun _ e' => evalPolyWalshInv base q t ω k e' ∧ e' rCoeffs = valOfFinVec valOfNat (seedMasks ℓF))
          (fun _ => 1800 * (t + 2) ^ 2 * (q + 2) ^ 2) := by
        refine detSpec_weaken (B' := fun _ => 1800 * (t + 2) ^ 2 * (q + 2) ^ 2)
          (progPackLayerCoeffs_spec rLayerBits rM rQ rCoeffs sub m q
            (fun j b => ω (Walsh.seedIdx ℓF j b)) (Or.inl (by omega)) (Or.inl (by omega)))
          (fun e ⟨⟨_, hQ, _, _, _, hM, _⟩, hLB⟩ => ⟨hLB, hM, hQ⟩) ?_ (fun _ _ => epw_packBd q t)
        intro e e' ⟨⟨hk', h1, h2, h3, h4, h5, h6⟩, _⟩ hp hfr
        have hno : ∀ r, r < sub → r ≠ rCoeffs →
            r ∉ (progPackLayerCoeffs rLayerBits rM rQ rCoeffs sub).mods := by
          intro r hr1 hr2 hm
          rcases progPackLayerCoeffs_mods rLayerBits rM rQ rCoeffs sub r hm with rfl | ⟨ha, _⟩ <;> omega
        exact ⟨⟨hk', by rw [hfr rQ (hno _ (by omega) (by omega))]; exact h1,
          by rw [hfr rIrred (hno _ (by omega) (by omega))]; exact h2,
          by rw [hfr rT (hno _ (by omega) (by omega))]; exact h3,
          by rw [hfr rSeed (hno _ (by omega) (by omega))]; exact h4,
          by rw [hfr rM (hno _ (by omega) (by omega))]; exact h5,
          by rw [hfr rMat (hno _ (by omega) (by omega))]; exact h6⟩, hp⟩
      have hL4 : DetSpec (progEvalSignVec rCoeffs rM rQ rIrred rSigns sub)
          (fun e => evalPolyWalshInv base q t ω k e ∧ e rCoeffs = valOfFinVec valOfNat (seedMasks ℓF))
          (fun _ e' => evalPolyWalshInv base q t ω k e' ∧ e' rSigns = valOfFinVec valOfInt (polySignVec q (seedMasks ℓF)))
          (fun _ => 30000 * N ^ 2 * (t + 2) ^ 2 * (q + 2) ^ 3) := by
        refine detSpec_weaken (B' := fun _ => 30000 * N ^ 2 * (t + 2) ^ 2 * (q + 2) ^ 3)
          (progEvalSignVec_spec rCoeffs rM rQ rIrred rSigns sub q m hq (seedMasks ℓF) (hMaskLt ℓF)
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
          (fun e ⟨⟨_, hQ, hIr, _, _, hM, _⟩, hC⟩ => ⟨hC, hM, hQ, hIr⟩) ?_ (fun _ _ => epw_evalSignBd q t hq)
        intro e e' ⟨⟨hk', h1, h2, h3, h4, h5, h6⟩, _⟩ hp hfr
        have hno : ∀ r, r < sub → r ≠ rSigns →
            r ∉ (progEvalSignVec rCoeffs rM rQ rIrred rSigns sub).mods := by
          intro r hr1 hr2 hm
          rcases progEvalSignVec_mods rCoeffs rM rQ rIrred rSigns sub r hm with rfl | ⟨ha, _⟩ <;> omega
        exact ⟨⟨hk', by rw [hfr rQ (hno _ (by omega) (by omega))]; exact h1,
          by rw [hfr rIrred (hno _ (by omega) (by omega))]; exact h2,
          by rw [hfr rT (hno _ (by omega) (by omega))]; exact h3,
          by rw [hfr rSeed (hno _ (by omega) (by omega))]; exact h4,
          by rw [hfr rM (hno _ (by omega) (by omega))]; exact h5,
          by rw [hfr rMat (hno _ (by omega) (by omega))]; exact h6⟩, hp⟩
      have hMatBits : intMatMaxBits (polyWordWIntFin q k (seedPrefix q t ω k (le_of_lt hk))) ≤
          1 + L * q := by
        have h1 := intMatMaxBits_polyWordWIntFin_le q k (seedPrefix q t ω k (le_of_lt hk))
        have h2 : k * q ≤ L * q := Nat.mul_le_mul_right q (le_of_lt hk)
        omega
      have hL5 : DetSpec (progWalshMulLeft rQ rMat rMat sub)
          (fun e => evalPolyWalshInv base q t ω k e ∧ e rSigns = valOfFinVec valOfInt (polySignVec q (seedMasks ℓF)))
          (fun _ e' => e' rQ = valOfNat q ∧ e' rIrred = valOfNat irred ∧ e' rT = valOfNat t ∧
            e' rSeed = valOfWalshSeed q t ω ∧ e' rM = valOfNat m ∧
            e' rSigns = valOfFinVec valOfInt (polySignVec q (seedMasks ℓF)) ∧
            e' rMat = valOfIntMat (walshWIntFin q * polyWordWIntFin q k (seedPrefix q t ω k (le_of_lt hk))))
          (fun _ => 25000 * N ^ 3 * (t + 2) * (q + 2) ^ 2) := by
        refine detSpec_weaken (B' := fun _ => 25000 * N ^ 3 * (t + 2) * (q + 2) ^ 2)
          (progWalshMulLeft_spec rQ rMat rMat sub q (1 + L * q)
            (polyWordWIntFin q k (seedPrefix q t ω k (le_of_lt hk))) hMatBits (Or.inl (by omega)))
          (fun e ⟨⟨_, hQ, _, _, _, _, hMat⟩, _⟩ => ⟨hQ, hMat⟩) ?_ (fun _ _ => epw_walshBd q t hq)
        intro e e' ⟨⟨_, h1, h2, h3, h4, h5, _⟩, hSg⟩ hp hfr
        have hno : ∀ r, r < sub → r ≠ rMat →
            r ∉ (progWalshMulLeft rQ rMat rMat sub).mods := by
          intro r hr1 hr2 hm
          rcases progWalshMulLeft_mods rQ rMat rMat sub r hm with rfl | ⟨ha, _⟩ <;> omega
        exact ⟨by rw [hfr rQ (hno _ (by omega) (by omega))]; exact h1,
          by rw [hfr rIrred (hno _ (by omega) (by omega))]; exact h2,
          by rw [hfr rT (hno _ (by omega) (by omega))]; exact h3,
          by rw [hfr rSeed (hno _ (by omega) (by omega))]; exact h4,
          by rw [hfr rM (hno _ (by omega) (by omega))]; exact h5,
          by rw [hfr rSigns (hno _ (by omega) (by omega))]; exact hSg, hp⟩
      have hWBits : intMatMaxBits (walshWIntFin q * polyWordWIntFin q k (seedPrefix q t ω k (le_of_lt hk))) ≤
          1 + L * q := by
        rw [← fwhtStagesFin_full]
        have h1 := intMatMaxBits_fwhtStagesFin_le q q le_rfl (polyWordWIntFin q k (seedPrefix q t ω k (le_of_lt hk)))
        have h2 := intMatMaxBits_polyWordWIntFin_le q k (seedPrefix q t ω k (le_of_lt hk))
        have h3 : (k + 1) * q ≤ L * q := Nat.mul_le_mul_right q hk
        have h4 : k * q + q = (k + 1) * q := by ring
        omega
      have hL6 : DetSpec (progSignMulLeft rSigns rMat rMat sub)
          (fun e => e rQ = valOfNat q ∧ e rIrred = valOfNat irred ∧ e rT = valOfNat t ∧
            e rSeed = valOfWalshSeed q t ω ∧ e rM = valOfNat m ∧
            e rSigns = valOfFinVec valOfInt (polySignVec q (seedMasks ℓF)) ∧
            e rMat = valOfIntMat (walshWIntFin q * polyWordWIntFin q k (seedPrefix q t ω k (le_of_lt hk))))
          (fun _ e' => evalPolyWalshInv base q t ω (k + 1) e')
          (fun _ => 10000 * N ^ 3 * (t + 2) * (q + 2)) := by
        refine detSpec_weaken (B' := fun _ => 10000 * N ^ 3 * (t + 2) * (q + 2))
          (progSignMulLeft_spec rSigns rMat rMat sub N (1 + L * q)
            (polySignVec q (seedMasks ℓF)) (polySignVec_pm_one q _)
            (walshWIntFin q * polyWordWIntFin q k (seedPrefix q t ω k (le_of_lt hk))) hWBits
            (Or.inl (by omega)))
          (fun e hP => ⟨hP.2.2.2.2.2.1, hP.2.2.2.2.2.2⟩) ?_ (fun _ _ => epw_signMulBd q t hq)
        intro e e' ⟨h1, h2, h3, h4, h5, _, _⟩ hp hfr
        have hno : ∀ r, r < sub → r ≠ rMat →
            r ∉ (progSignMulLeft rSigns rMat rMat sub).mods := by
          intro r hr1 hr2 hm
          rcases progSignMulLeft_mods rSigns rMat rMat sub r hm with rfl | ⟨ha, _⟩ <;> omega
        have hnext : diagMulMat (polySignVec q (seedMasks ℓF))
              (walshWIntFin q * polyWordWIntFin q k (seedPrefix q t ω k (le_of_lt hk))) =
            polyWordWIntFin q (k + 1) (seedPrefix q t ω (k + 1) hk) := by
          rw [polyWordWIntFin_succ, seedPrefix_init q t ω hk]
          rfl
        rw [hnext] at hp
        exact ⟨hk, by rw [hfr rQ (hno _ (by omega) (by omega))]; exact h1,
          by rw [hfr rIrred (hno _ (by omega) (by omega))]; exact h2,
          by rw [hfr rT (hno _ (by omega) (by omega))]; exact h3,
          by rw [hfr rSeed (hno _ (by omega) (by omega))]; exact h4,
          by rw [hfr rM (hno _ (by omega) (by omega))]; exact h5, hp⟩
      have h56 := detSpec_seq_const hL5 hL6 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h456 := detSpec_seq_const hL4 h56 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h3456 := detSpec_seq_const hL3 h456 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h23456 := detSpec_seq_const hL2 h3456 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h123456 := detSpec_seq_const hL1 h23456 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_weaken (B' := fun _ => B_loop) h123456 (fun _ h => h) (fun _ _ _ hp _ => hp)
        (fun _ _ => by
          dsimp only [B_loop, L]
          set QK := N ^ 3 * (t + 2) ^ 2 * (q + 2) ^ 3
          have hN23 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
          have hq13 : q + 2 ≤ (q + 2) ^ 3 := Nat.le_self_pow (by decide) (q + 2)
          have hq23 : (q + 2) ^ 2 ≤ (q + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
          have ht12 : t + 2 ≤ (t + 2) ^ 2 := Nat.le_self_pow (by decide) (t + 2)
          have hA : 30000 * N ^ 2 * (t + 2) ^ 2 * (q + 2) ^ 3 ≤ 30000 * QK := by
            dsimp only [QK]
            calc 30000 * N ^ 2 * (t + 2) ^ 2 * (q + 2) ^ 3
                = 30000 * (N ^ 2 * ((t + 2) ^ 2 * (q + 2) ^ 3)) := by ring
              _ ≤ 30000 * (N ^ 3 * ((t + 2) ^ 2 * (q + 2) ^ 3)) :=
                Nat.mul_le_mul_left 30000 (Nat.mul_le_mul_right _ hN23)
              _ = 30000 * (N ^ 3 * (t + 2) ^ 2 * (q + 2) ^ 3) := by ring
          have hB : 25000 * N ^ 3 * (t + 2) * (q + 2) ^ 2 ≤ 25000 * QK := by
            dsimp only [QK]
            have h := Nat.mul_le_mul ht12 hq23
            calc 25000 * N ^ 3 * (t + 2) * (q + 2) ^ 2
                = (25000 * N ^ 3) * ((t + 2) * (q + 2) ^ 2) := by ring
              _ ≤ (25000 * N ^ 3) * ((t + 2) ^ 2 * (q + 2) ^ 3) := Nat.mul_le_mul_left _ h
              _ = 25000 * (N ^ 3 * (t + 2) ^ 2 * (q + 2) ^ 3) := by ring
          have hC : 10000 * N ^ 3 * (t + 2) * (q + 2) ≤ 10000 * QK := by
            dsimp only [QK]
            have h := Nat.mul_le_mul ht12 hq13
            calc 10000 * N ^ 3 * (t + 2) * (q + 2)
                = (10000 * N ^ 3) * ((t + 2) * (q + 2)) := by ring
              _ ≤ (10000 * N ^ 3) * ((t + 2) ^ 2 * (q + 2) ^ 3) := Nat.mul_le_mul_left _ h
              _ = 10000 * (N ^ 3 * (t + 2) ^ 2 * (q + 2) ^ 3) := by ring
          have hD : 1800 * (t + 2) ^ 2 * (q + 2) ^ 2 ≤ 1800 * QK := by
            dsimp only [QK]
            have h1 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ (by omega)
            have h2 := Nat.mul_le_mul h1 hq23
            calc 1800 * (t + 2) ^ 2 * (q + 2) ^ 2
                = 1800 * (t + 2) ^ 2 * (1 * (q + 2) ^ 2) := by ring
              _ ≤ 1800 * (t + 2) ^ 2 * (N ^ 3 * (q + 2) ^ 3) := Nat.mul_le_mul_left _ h2
              _ = 1800 * (N ^ 3 * (t + 2) ^ 2 * (q + 2) ^ 3) := by ring
          have hE : 160 * (t + 1) ^ 2 * (q + 1) + 4 * (8 * t) + 28 ≤ 500 * QK := by
            have h1 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ (by omega)
            have h2 : (t + 1) ^ 2 ≤ (t + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            have h3 : (q + 1) ≤ (q + 2) ^ 3 := le_trans (by omega) hq13
            have h4 : 160 * (t + 1) ^ 2 * (q + 1) ≤ 160 * QK := by
              dsimp only [QK]
              calc 160 * (t + 1) ^ 2 * (q + 1) = 160 * (1 * ((t + 1) ^ 2 * (q + 1))) := by ring
                _ ≤ 160 * (N ^ 3 * ((t + 2) ^ 2 * (q + 2) ^ 3)) :=
                  Nat.mul_le_mul_left 160 (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3))
                _ = 160 * (N ^ 3 * (t + 2) ^ 2 * (q + 2) ^ 3) := by ring
            have h5 : 1 ≤ QK := Nat.one_le_of_lt (by dsimp only [QK, N]; positivity)
            have h6 : t ≤ QK := by
              dsimp only [QK]
              have hq1 : 1 ≤ (q + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
              have ht1 : t ≤ (t + 2) ^ 2 := le_trans (by omega) ht12
              calc t = 1 * t * 1 := by ring
                _ ≤ N ^ 3 * (t + 2) ^ 2 * (q + 2) ^ 3 :=
                  Nat.mul_le_mul (Nat.mul_le_mul h1 ht1) hq1
            omega
          have hGoal : 70000 * N ^ 3 * (t + 2) ^ 2 * (q + 2) ^ 3 = 70000 * QK := by
            dsimp only [QK]; ring
          rw [hGoal]
          omega))

theorem progEvalPolyWalsh_spec (qReg irredReg tReg seedReg dst base q t : ℕ)
    (hq : 1 ≤ q) (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q)))
    (hirredReg : OutBlock irredReg base 43)
    (htReg : OutBlock tReg base 43)
    (hseedReg : OutBlock seedReg base 43) :
    DetSpec (progEvalPolyWalsh qReg irredReg tReg seedReg dst base)
      (fun env => env qReg = valOfNat q ∧
        env irredReg = valOfNat (CompilerMath.minIrredMask q) ∧
        env tReg = valOfNat t ∧ env seedReg = valOfWalshSeed q t ω)
      (fun _ env' => env' dst = valOfDyadicMat (polyWalshDyadicMat q t ω))
      (fun _ => costEvalPolyWalsh q t) := by
  unfold progEvalPolyWalsh
  set rQ := base
  set rIrred := base + 1
  set rT := base + 2
  set rSeed := base + 3
  set rM := base + 4
  set rLayers := base + 5
  set rL := base + 6
  set rLayerBits := base + 7
  set rCoeffs := base + 8
  set rSigns := base + 9
  set rMat := base + 10
  set rExp := base + 11
  set rL1 := base + 12
  set sub := base + 13
  let N := 2 ^ q
  let irred := CompilerMath.minIrredMask q
  let m := 2 * t
  let L := 8 * t
  have hN2 : 2 ≤ N := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  have hN1_cube : (N + 1) ^ 3 ≤ 8 * N ^ 3 := by
    calc (N + 1) ^ 3 ≤ (2 * N) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * N ^ 3 := by ring
  have hNs : N.size = q + 1 := nat_size_two_pow q
  have hIrredS : irred.size = q + 1 := minIrredMask_size hq
  have hqs : q.size ≤ q := nat_size_le_self q
  have hts : t.size ≤ t := nat_size_le_self t
  have hLs : L.size ≤ L := nat_size_le_self L
  have hSeed_bl : (valOfWalshSeed q t ω).bitLen ≤ 80 * (t + 1) ^ 2 * (q + 1) :=
    bitLen_valOfWalshSeed_le q t ω
  set seedLayerVal : Fin (L + 1) → Val := fun ℓ =>
    valOfFinVec (fun j : Fin m => valOfBits (fun b : Fin q => ω (Walsh.seedIdx ℓ j b))) id
  set seedMasks : Fin (L + 1) → Fin m → ℕ := fun ℓ j =>
    CompilerMath.maskOfBits (fun b : Fin q => ω (Walsh.seedIdx ℓ j b))
  have hMaskLt : ∀ (ℓ : Fin (L + 1)) (j : Fin m), seedMasks ℓ j < N :=
    fun ℓ j => CompilerMath.maskOfBits_lt _
  have hPackBd : costPackLayerCoeffs m q ≤ 1800 * (t + 2) ^ 2 * (q + 2) ^ 2 := epw_packBd q t
  have hEvalSignBd : costEvalSignVec q m ≤ 30000 * N ^ 2 * (t + 2) ^ 2 * (q + 2) ^ 3 :=
    epw_evalSignBd q t hq
  have hDiagBd : costDiagMat N ≤ 2000 * N ^ 3 * (q + 2) := epw_diagBd q hq
  let Inv := evalPolyWalshInv base q t ω
  set B_loop : ℕ := 70000 * N ^ 3 * (t + 2) ^ 2 * (q + 2) ^ 3
  have hForL := progEvalPolyWalsh_loop_spec base q t hq ω
  -- Setup and Layer 0
  have hInit1 : DetSpec (.assign rQ (.var qReg))
      (fun env => env qReg = valOfNat q ∧ env irredReg = valOfNat irred ∧
        env tReg = valOfNat t ∧ env seedReg = valOfWalshSeed q t ω)
      (fun env env' => env' = envSet env rQ (valOfNat q)) (fun _ => q + 2) :=
    detSpec_assign_const rQ _ _ (fun _ => valOfNat q) (q + 2)
      (fun env h => by simp [evalExpr, h.1])
      (fun env h => by simp only [evalExpr, h.1, bitLen_valOfNat]; omega)
  have hInit2 : DetSpec (.assign rIrred (.var irredReg))
      (fun env => env rQ = valOfNat q ∧ env irredReg = valOfNat irred ∧
        env tReg = valOfNat t ∧ env seedReg = valOfWalshSeed q t ω)
      (fun env env' => env' = envSet env rIrred (valOfNat irred)) (fun _ => q + 4) :=
    detSpec_assign_const rIrred _ _ (fun _ => valOfNat irred) (q + 4)
      (fun env h => by simp [evalExpr, h.2.1])
      (fun env h => by simp only [evalExpr, h.2.1, bitLen_valOfNat, hIrredS]; omega)
  have hInit3 : DetSpec (.assign rT (.var tReg))
      (fun env => env rQ = valOfNat q ∧ env rIrred = valOfNat irred ∧
        env tReg = valOfNat t ∧ env seedReg = valOfWalshSeed q t ω)
      (fun env env' => env' = envSet env rT (valOfNat t)) (fun _ => t + 2) :=
    detSpec_assign_const rT _ _ (fun _ => valOfNat t) (t + 2)
      (fun env h => by simp [evalExpr, h.2.2.1])
      (fun env h => by simp only [evalExpr, h.2.2.1, bitLen_valOfNat]; omega)
  have hInit4 : DetSpec (.assign rSeed (.var seedReg))
      (fun env => env rQ = valOfNat q ∧ env rIrred = valOfNat irred ∧
        env rT = valOfNat t ∧ env seedReg = valOfWalshSeed q t ω)
      (fun env env' => env' = envSet env rSeed (valOfWalshSeed q t ω))
      (fun _ => 80 * (t + 1) ^ 2 * (q + 1)) :=
    detSpec_assign_const rSeed _ _ (fun _ => valOfWalshSeed q t ω) (80 * (t + 1) ^ 2 * (q + 1))
      (fun env h => by simp [evalExpr, h.2.2.2])
      (fun env h => by simp [evalExpr, h.2.2.2]; exact hSeed_bl)
  have hInit5 : DetSpec (.assign rM (.mul (.const 2) (.var rT)))
      (fun env => env rQ = valOfNat q ∧ env rIrred = valOfNat irred ∧
        env rT = valOfNat t ∧ env rSeed = valOfWalshSeed q t ω)
      (fun env env' => env' = envSet env rM (valOfNat m)) (fun _ => 10 * (t + 2)) :=
    detSpec_assign_const rM _ _ (fun _ => valOfNat m) (10 * (t + 2))
      (fun env h => (evalExpr_mul_nat env (.const 2) (.var rT) 2 t rfl h.2.2.1).1)
      (fun env h => by
        have hc := (evalExpr_mul_nat env (.const 2) (.var rT) 2 t rfl h.2.2.1).2
        have h2na : (2 : ℤ).natAbs = 2 := by decide
        rw [hc]; simp only [evalExpr, h.2.2.1, bitLen_valOfNat, Val.bitLen_int,
          Int.natAbs_natCast, h2na, nat_size_two]; omega)
  have hInit6 : DetSpec (.assign rLayers (.mul (.const 8) (.var rT)))
      (fun env => env rQ = valOfNat q ∧ env rIrred = valOfNat irred ∧
        env rT = valOfNat t ∧ env rSeed = valOfWalshSeed q t ω ∧ env rM = valOfNat m)
      (fun env env' => env' = envSet env rLayers (valOfNat L)) (fun _ => 12 * (t + 2)) :=
    detSpec_assign_const rLayers _ _ (fun _ => valOfNat L) (12 * (t + 2))
      (fun env h => (evalExpr_mul_nat env (.const 8) (.var rT) 8 t rfl h.2.2.1).1)
      (fun env h => by
        have hc := (evalExpr_mul_nat env (.const 8) (.var rT) 8 t rfl h.2.2.1).2
        have h8s : (8 : ℕ).size = 4 := by decide
        have h8na : (8 : ℤ).natAbs = 8 := by decide
        rw [hc]; simp only [evalExpr, h.2.2.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
          h8na, h8s]; omega)
  -- Layer 0 pipeline
  set ℓ0 : Fin (L + 1) := ⟨0, Nat.zero_lt_succ L⟩
  have hZ1 : DetSpec (.assign rLayerBits (.get (.var rSeed) (.const 0)))
      (fun e => e rQ = valOfNat q ∧ e rIrred = valOfNat irred ∧ e rT = valOfNat t ∧
        e rSeed = valOfWalshSeed q t ω ∧ e rM = valOfNat m ∧ e rLayers = valOfNat L)
      (fun _ e' => e' rQ = valOfNat q ∧ e' rIrred = valOfNat irred ∧ e' rT = valOfNat t ∧
        e' rSeed = valOfWalshSeed q t ω ∧ e' rM = valOfNat m ∧ e' rLayers = valOfNat L ∧
        e' rLayerBits = seedLayerVal ℓ0)
      (fun _ => 160 * (t + 1) ^ 2 * (q + 1) + 10) := by
    refine detSpec_weaken (detSpec_assign_const rLayerBits _ _ (fun _ => seedLayerVal ℓ0)
      (160 * (t + 1) ^ 2 * (q + 1) + 10)
      (fun e hP => (evalExpr_get_valOfFinVec seedLayerVal id e (.var rSeed) (.const 0)
        ℓ0.isLt hP.2.2.2.1 rfl).1)
      (fun e hP => by
        have hc := (evalExpr_get_valOfFinVec seedLayerVal id e (.var rSeed) (.const 0)
          ℓ0.isLt hP.2.2.2.1 rfl).2
        have hSbl1 : (valOfWalshSeed q t ω).bitLen ≤ 80 * ((t + 1) ^ 2 * (q + 1)) := by
          simpa [Nat.mul_assoc] using hSeed_bl
        have hSbl2 : (valOfFinVec seedLayerVal id).bitLen ≤ 80 * ((t + 1) ^ 2 * (q + 1)) := hSbl1
        have h160 : 160 * (t + 1) ^ 2 * (q + 1) = 160 * ((t + 1) ^ 2 * (q + 1)) := by ring
        rw [hc, h160]; dsimp only [ℓ0]
        simp only [evalExpr, hP.2.2.2.1, bitLen_valOfNat, Int.natAbs_zero, Nat.size_zero]
        omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, h5, h6⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5,
      by rw [he', envSet_ne _ (by omega)]; exact h6, by rw [he', envSet_self]⟩
  have hZ2 : DetSpec (progPackLayerCoeffs rLayerBits rM rQ rCoeffs sub)
      (fun e => e rQ = valOfNat q ∧ e rIrred = valOfNat irred ∧ e rT = valOfNat t ∧
        e rSeed = valOfWalshSeed q t ω ∧ e rM = valOfNat m ∧ e rLayers = valOfNat L ∧
        e rLayerBits = seedLayerVal ℓ0)
      (fun _ e' => e' rQ = valOfNat q ∧ e' rIrred = valOfNat irred ∧ e' rT = valOfNat t ∧
        e' rSeed = valOfWalshSeed q t ω ∧ e' rM = valOfNat m ∧ e' rLayers = valOfNat L ∧
        e' rCoeffs = valOfFinVec valOfNat (seedMasks ℓ0))
      (fun _ => 1800 * (t + 2) ^ 2 * (q + 2) ^ 2) := by
    refine detSpec_weaken (B' := fun _ => 1800 * (t + 2) ^ 2 * (q + 2) ^ 2)
      (progPackLayerCoeffs_spec rLayerBits rM rQ rCoeffs sub m q
        (fun j b => ω (Walsh.seedIdx ℓ0 j b)) (Or.inl (by omega)) (Or.inl (by omega)))
      (fun e hP => ⟨hP.2.2.2.2.2.2, hP.2.2.2.2.1, hP.1⟩) ?_ (fun _ _ => hPackBd)
    intro e e' ⟨h1, h2, h3, h4, h5, h6, _⟩ hp hfr
    have hno : ∀ r, r < sub → r ≠ rCoeffs →
        r ∉ (progPackLayerCoeffs rLayerBits rM rQ rCoeffs sub).mods := by
      intro r hr1 hr2 hm
      rcases progPackLayerCoeffs_mods rLayerBits rM rQ rCoeffs sub r hm with rfl | ⟨ha, _⟩ <;> omega
    exact ⟨by rw [hfr rQ (hno _ (by omega) (by omega))]; exact h1,
      by rw [hfr rIrred (hno _ (by omega) (by omega))]; exact h2,
      by rw [hfr rT (hno _ (by omega) (by omega))]; exact h3,
      by rw [hfr rSeed (hno _ (by omega) (by omega))]; exact h4,
      by rw [hfr rM (hno _ (by omega) (by omega))]; exact h5,
      by rw [hfr rLayers (hno _ (by omega) (by omega))]; exact h6, hp⟩
  have hZ3 : DetSpec (progEvalSignVec rCoeffs rM rQ rIrred rSigns sub)
      (fun e => e rQ = valOfNat q ∧ e rIrred = valOfNat irred ∧ e rT = valOfNat t ∧
        e rSeed = valOfWalshSeed q t ω ∧ e rM = valOfNat m ∧ e rLayers = valOfNat L ∧
        e rCoeffs = valOfFinVec valOfNat (seedMasks ℓ0))
      (fun _ e' => e' rQ = valOfNat q ∧ e' rIrred = valOfNat irred ∧ e' rT = valOfNat t ∧
        e' rSeed = valOfWalshSeed q t ω ∧ e' rM = valOfNat m ∧ e' rLayers = valOfNat L ∧
        e' rSigns = valOfFinVec valOfInt (polySignVec q (seedMasks ℓ0)))
      (fun _ => 30000 * N ^ 2 * (t + 2) ^ 2 * (q + 2) ^ 3) := by
    refine detSpec_weaken (B' := fun _ => 30000 * N ^ 2 * (t + 2) ^ 2 * (q + 2) ^ 3)
      (progEvalSignVec_spec rCoeffs rM rQ rIrred rSigns sub q m hq (seedMasks ℓ0) (hMaskLt ℓ0)
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      (fun e hP => ⟨hP.2.2.2.2.2.2, hP.2.2.2.2.1, hP.1, hP.2.1⟩) ?_ (fun _ _ => hEvalSignBd)
    intro e e' ⟨h1, h2, h3, h4, h5, h6, _⟩ hp hfr
    have hno : ∀ r, r < sub → r ≠ rSigns →
        r ∉ (progEvalSignVec rCoeffs rM rQ rIrred rSigns sub).mods := by
      intro r hr1 hr2 hm
      rcases progEvalSignVec_mods rCoeffs rM rQ rIrred rSigns sub r hm with rfl | ⟨ha, _⟩ <;> omega
    exact ⟨by rw [hfr rQ (hno _ (by omega) (by omega))]; exact h1,
      by rw [hfr rIrred (hno _ (by omega) (by omega))]; exact h2,
      by rw [hfr rT (hno _ (by omega) (by omega))]; exact h3,
      by rw [hfr rSeed (hno _ (by omega) (by omega))]; exact h4,
      by rw [hfr rM (hno _ (by omega) (by omega))]; exact h5,
      by rw [hfr rLayers (hno _ (by omega) (by omega))]; exact h6, hp⟩
  have hZ4 : DetSpec (progDiagMat rSigns rMat sub)
      (fun e => e rQ = valOfNat q ∧ e rIrred = valOfNat irred ∧ e rT = valOfNat t ∧
        e rSeed = valOfWalshSeed q t ω ∧ e rM = valOfNat m ∧ e rLayers = valOfNat L ∧
        e rSigns = valOfFinVec valOfInt (polySignVec q (seedMasks ℓ0)))
      (fun _ e' => Inv 0 e' ∧ e' rLayers = valOfNat L)
      (fun _ => 2000 * N ^ 3 * (q + 2)) := by
    refine detSpec_weaken (B' := fun _ => 2000 * N ^ 3 * (q + 2))
      (progDiagMat_spec rSigns rMat sub N (polySignVec q (seedMasks ℓ0)) (polySignVec_pm_one q _))
      (fun e hP => hP.2.2.2.2.2.2) ?_ (fun _ _ => hDiagBd)
    intro e e' ⟨h1, h2, h3, h4, h5, h6, _⟩ hp hfr
    have hno : ∀ r, r < sub → r ≠ rMat → r ∉ (progDiagMat rSigns rMat sub).mods := by
      intro r hr1 hr2 hm
      rcases progDiagMat_mods rSigns rMat sub r hm with rfl | ⟨ha, _⟩ <;> omega
    have hmat0 : Matrix.diagonal (polySignVec q (seedMasks ℓ0)) =
        polyWordWIntFin q 0 (seedPrefix q t ω 0 (Nat.zero_le L)) := by
      rw [polyWordWIntFin_zero]; rfl
    rw [hmat0] at hp
    exact ⟨⟨Nat.zero_le L,
      by rw [hfr rQ (hno _ (by omega) (by omega))]; exact h1,
      by rw [hfr rIrred (hno _ (by omega) (by omega))]; exact h2,
      by rw [hfr rT (hno _ (by omega) (by omega))]; exact h3,
      by rw [hfr rSeed (hno _ (by omega) (by omega))]; exact h4,
      by rw [hfr rM (hno _ (by omega) (by omega))]; exact h5, hp⟩,
      by rw [hfr rLayers (hno _ (by omega) (by omega))]; exact h6⟩
  -- Final exponent computation and DyadicMat conversion
  have hExpStep : DetSpec (.assign rExp (.mul (.mul (.const 4) (.var rT)) (.var rQ)))
      (fun e => Inv L e ∧ e rL = valOfNat L ∧ e rLayers = valOfNat L)
      (fun _ e' => e' rMat = valOfIntMat (polyWalshIntMatFin q t ω) ∧
        e' rExp = valOfNat (4 * t * q))
      (fun _ => 20 * (t + 2) * (q + 2)) := by
    refine detSpec_weaken (detSpec_assign_const rExp _ _ (fun _ => valOfNat (4 * t * q))
      (20 * (t + 2) * (q + 2))
      (fun e ⟨⟨_, hQ, _, hT, _, _, _⟩, _, _⟩ => by
        obtain ⟨hv1, _⟩ := evalExpr_mul_nat e (.const 4) (.var rT) 4 t rfl hT
        exact (evalExpr_mul_nat e _ (.var rQ) (4 * t) q hv1 hQ).1)
      (fun e ⟨⟨_, hQ, _, hT, _, _, _⟩, _, _⟩ => by
        change e rQ = valOfNat q at hQ
        change e rT = valOfNat t at hT
        obtain ⟨hv1, hc1⟩ := evalExpr_mul_nat e (.const 4) (.var rT) 4 t rfl hT
        obtain ⟨_, hc2⟩ := evalExpr_mul_nat e _ (.var rQ) (4 * t) q hv1 hQ
        have h4s : (4 : ℕ).size = 3 := by decide
        have h4na : (4 : ℤ).natAbs = 4 := by decide
        have h4ts : (4 * t).size ≤ 4 * t := nat_size_le_self (4 * t)
        rw [hc2, hc1]; simp only [evalExpr, hQ, hT, bitLen_valOfNat, Val.bitLen_int,
          Int.natAbs_natCast, h4na, h4s]; nlinarith only [hqs, hts, h4ts]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨⟨_, _, _, _, _, _, hMat⟩, _, _⟩ he' _
    have hfull : polyWordWIntFin q L (seedPrefix q t ω L le_rfl) = polyWalshIntMatFin q t ω := by
      unfold polyWalshIntMatFin; rw [seedPrefix_full]
    rw [hfull] at hMat
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hMat, by rw [he', envSet_self]⟩
  have hFinBits : intMatMaxBits (polyWalshIntMatFin q t ω) ≤ 1 + L * q :=
    intMatMaxBits_polyWordWIntFin_le q L _
  have hConvCost : costIntMatToDyadicMat N (1 + L * q) (4 * t * q) ≤
      20000 * N ^ 3 * (t + 2) * (q + 2) := by
    unfold costIntMatToDyadicMat
    rw [hNs]
    dsimp only [L]
    have h4tqs : (4 * t * q).size ≤ 4 * t * q := nat_size_le_self (4 * t * q)
    have h1 : 1 + 8 * t * q + (4 * t * q).size + (q + 1) + 14 ≤ 16 * (t + 2) * (q + 2) := by
      nlinarith only [h4tqs]
    have h2 := Nat.mul_le_mul hN1_cube h1
    calc 100 * (N + 1) ^ 3 * (1 + 8 * t * q + (4 * t * q).size + (q + 1) + 14)
        = 100 * ((N + 1) ^ 3 * (1 + 8 * t * q + (4 * t * q).size + (q + 1) + 14)) := by ring
      _ ≤ 100 * ((8 * N ^ 3) * (16 * (t + 2) * (q + 2))) := Nat.mul_le_mul_left 100 h2
      _ = 12800 * (N ^ 3 * (t + 2) * (q + 2)) := by ring
      _ ≤ 20000 * (N ^ 3 * (t + 2) * (q + 2)) := Nat.mul_le_mul_right _ (by omega)
      _ = 20000 * N ^ 3 * (t + 2) * (q + 2) := by ring
  have hConv : DetSpec (progIntMatToDyadicMat rMat rExp dst sub)
      (fun e => e rMat = valOfIntMat (polyWalshIntMatFin q t ω) ∧ e rExp = valOfNat (4 * t * q))
      (fun _ e' => e' dst = valOfDyadicMat (polyWalshDyadicMat q t ω))
      (fun _ => 20000 * N ^ 3 * (t + 2) * (q + 2)) :=
    detSpec_weaken (B' := fun _ => 20000 * N ^ 3 * (t + 2) * (q + 2))
      (progIntMatToDyadicMat_spec rMat rExp dst sub N (1 + L * q) (4 * t * q)
        (polyWalshIntMatFin q t ω) hFinBits (Or.inl (by omega)))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => hConvCost)
  -- Assemble the full sequence
  have hTail := detSpec_seq_const hExpStep hConv
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hLoopTail := detSpec_seq_const hForL hTail
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hZ4L := detSpec_seq_const hZ4 hLoopTail
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hZ34 := detSpec_seq_const hZ3 hZ4L
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hZ23 := detSpec_seq_const hZ2 hZ34
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hZ12 := detSpec_seq_const hZ1 hZ23
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h6Z := detSpec_seq_const hInit6 hZ12
    (fun env env₁ ⟨h1, h2, h3, h4, h5⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
       by rw [he₁, envSet_ne _ (by omega)]; exact h2,
       by rw [he₁, envSet_ne _ (by omega)]; exact h3,
       by rw [he₁, envSet_ne _ (by omega)]; exact h4,
       by rw [he₁, envSet_ne _ (by omega)]; exact h5, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h56 := detSpec_seq_const hInit5 h6Z
    (fun env env₁ ⟨h1, h2, h3, h4⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
       by rw [he₁, envSet_ne _ (by omega)]; exact h2,
       by rw [he₁, envSet_ne _ (by omega)]; exact h3,
       by rw [he₁, envSet_ne _ (by omega)]; exact h4, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h45 := detSpec_seq_const hInit4 h56
    (fun env env₁ ⟨h1, h2, h3, _⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
       by rw [he₁, envSet_ne _ (by omega)]; exact h2,
       by rw [he₁, envSet_ne _ (by omega)]; exact h3, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h34 := detSpec_seq_const hInit3 h45
    (fun env env₁ ⟨h1, h2, _, h4⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
       by rw [he₁, envSet_ne _ (by omega)]; exact h2, by rw [he₁, envSet_self],
       by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hseedReg ⟨by omega, by omega⟩)]; exact h4⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hInit2 h34
    (fun env env₁ ⟨h1, _, h3, h4⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1, by rw [he₁, envSet_self],
       by rw [he₁, envSet_ne _ (outBlock_ne_inBlock htReg ⟨by omega, by omega⟩)]; exact h3,
       by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hseedReg ⟨by omega, by omega⟩)]; exact h4⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hInit1 h23
    (fun env env₁ ⟨_, h2, h3, h4⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_self],
       by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hirredReg ⟨by omega, by omega⟩)]; exact h2,
       by rw [he₁, envSet_ne _ (outBlock_ne_inBlock htReg ⟨by omega, by omega⟩)]; exact h3,
       by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hseedReg ⟨by omega, by omega⟩)]; exact h4⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costEvalPolyWalsh
  set P := N ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3
  have hN1 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hN23 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have ht13 : t + 2 ≤ (t + 2) ^ 3 := Nat.le_self_pow (by decide) (t + 2)
  have ht23 : (t + 2) ^ 2 ≤ (t + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hq13 : q + 2 ≤ (q + 2) ^ 3 := Nat.le_self_pow (by decide) (q + 2)
  have hq23 : (q + 2) ^ 2 ≤ (q + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hP1 : 1 ≤ P := Nat.one_le_of_lt (by dsimp only [P, N]; positivity)
  have hForL_bd : L * ((5 * L.size + 17) + (1 + B_loop + (2 * L.size + 10))) + (5 * L.size + 17) ≤
      561000 * P := by
    have hL_le : L ≤ 8 * (t + 2) := by dsimp only [L]; omega
    have hLB : L * B_loop ≤ 560000 * P := by
      dsimp only [B_loop, P]
      calc L * (70000 * N ^ 3 * (t + 2) ^ 2 * (q + 2) ^ 3)
          ≤ (8 * (t + 2)) * (70000 * N ^ 3 * (t + 2) ^ 2 * (q + 2) ^ 3) :=
            Nat.mul_le_mul_right _ hL_le
        _ = 560000 * (N ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3) := by ring
    have hLsz : 7 * L.size + 28 ≤ 100 * (t + 2) := by dsimp only [L] at hLs ⊢; omega
    have hLover : L * (7 * L.size + 28) + (5 * L.size + 17) ≤ 1000 * P := by
      have h1 : L * (7 * L.size + 28) ≤ 800 * (t + 2) ^ 2 := by
        calc L * (7 * L.size + 28) ≤ (8 * (t + 2)) * (100 * (t + 2)) := Nat.mul_le_mul hL_le hLsz
          _ = 800 * (t + 2) ^ 2 := by ring
      have h2 : 5 * L.size + 17 ≤ 100 * (t + 2) := by omega
      have h3 : (t + 2) ^ 2 ≤ P := by
        dsimp only [P]
        have hq3_1 : 1 ≤ (q + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
        calc (t + 2) ^ 2 = 1 * (t + 2) ^ 2 * 1 := by ring
          _ ≤ N ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3 :=
            Nat.mul_le_mul (Nat.mul_le_mul hN1 ht23) hq3_1
      have h4 : (t + 2) ≤ P := le_trans (Nat.le_self_pow (by decide) (t + 2)) h3
      omega
    have hsplit : L * ((5 * L.size + 17) + (1 + B_loop + (2 * L.size + 10))) + (5 * L.size + 17) =
        L * B_loop + (L * (7 * L.size + 28) + (5 * L.size + 17)) := by ring
    omega
  have hOther :
      (q + 2) + (q + 4) + (t + 2) + 80 * (t + 1) ^ 2 * (q + 1) + 10 * (t + 2) + 12 * (t + 2) +
      (160 * (t + 1) ^ 2 * (q + 1) + 10) + 1800 * (t + 2) ^ 2 * (q + 2) ^ 2 +
      30000 * N ^ 2 * (t + 2) ^ 2 * (q + 2) ^ 3 + 2000 * N ^ 3 * (q + 2) +
      20 * (t + 2) * (q + 2) + 20000 * N ^ 3 * (t + 2) * (q + 2) + 200 ≤ 39000 * P := by
    have hT2 : N ^ 3 * (t + 2) * (q + 2) ≤ P := by
      dsimp only [P]
      calc N ^ 3 * (t + 2) * (q + 2) = N ^ 3 * ((t + 2) * (q + 2)) := by ring
        _ ≤ N ^ 3 * ((t + 2) ^ 3 * (q + 2) ^ 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ht13 hq13)
        _ = N ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3 := by ring
    have hT3 : 2000 * N ^ 3 * (q + 2) ≤ 2000 * P := by
      have : 1 ≤ t + 2 := by omega
      calc 2000 * N ^ 3 * (q + 2) = 2000 * (N ^ 3 * 1 * (q + 2)) := by ring
        _ ≤ 2000 * (N ^ 3 * (t + 2) * (q + 2)) :=
          Nat.mul_le_mul_left 2000 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this))
        _ ≤ 2000 * P := Nat.mul_le_mul_left 2000 hT2
    have hT4_base : (t + 2) ^ 2 * (q + 2) ^ 2 ≤ P := by
      dsimp only [P]
      calc (t + 2) ^ 2 * (q + 2) ^ 2 = 1 * ((t + 2) ^ 2 * (q + 2) ^ 2) := by ring
        _ ≤ N ^ 3 * ((t + 2) ^ 3 * (q + 2) ^ 3) := Nat.mul_le_mul hN1 (Nat.mul_le_mul ht23 hq23)
        _ = N ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3 := by ring
    have hT4 : 1800 * (t + 2) ^ 2 * (q + 2) ^ 2 ≤ 1800 * P := by
      calc 1800 * (t + 2) ^ 2 * (q + 2) ^ 2 = 1800 * ((t + 2) ^ 2 * (q + 2) ^ 2) := by ring
        _ ≤ 1800 * P := Nat.mul_le_mul_left 1800 hT4_base
    have hT5_base : (t + 1) ^ 2 * (q + 1) ≤ P := by
      have h1 : (t + 1) ^ 2 ≤ (t + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : q + 1 ≤ (q + 2) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by decide) (q + 2))
      exact le_trans (Nat.mul_le_mul h1 h2) hT4_base
    have hT5a : 80 * (t + 1) ^ 2 * (q + 1) ≤ 80 * P := by
      calc 80 * (t + 1) ^ 2 * (q + 1) = 80 * ((t + 1) ^ 2 * (q + 1)) := by ring
        _ ≤ 80 * P := Nat.mul_le_mul_left 80 hT5_base
    have hT5b : 160 * (t + 1) ^ 2 * (q + 1) ≤ 160 * P := by
      calc 160 * (t + 1) ^ 2 * (q + 1) = 160 * ((t + 1) ^ 2 * (q + 1)) := by ring
        _ ≤ 160 * P := Nat.mul_le_mul_left 160 hT5_base
    have hT6_base : (t + 2) * (q + 2) ≤ P := by
      have h1 : t + 2 ≤ (t + 2) ^ 2 := Nat.le_self_pow (by decide) (t + 2)
      have h2 : q + 2 ≤ (q + 2) ^ 2 := Nat.le_self_pow (by decide) (q + 2)
      exact le_trans (Nat.mul_le_mul h1 h2) hT4_base
    have hT6 : 20 * (t + 2) * (q + 2) ≤ 20 * P := by
      calc 20 * (t + 2) * (q + 2) = 20 * ((t + 2) * (q + 2)) := by ring
        _ ≤ 20 * P := Nat.mul_le_mul_left 20 hT6_base
    have hT7 : t + 2 ≤ P := le_trans (Nat.le_mul_of_pos_right (t + 2) (by omega)) hT6_base
    have hT8 : q + 2 ≤ P := le_trans (Nat.le_mul_of_pos_left (q + 2) (by omega)) hT6_base
    have hN2_le : 2 * N ^ 2 ≤ N ^ 3 := by
      calc 2 * N ^ 2 ≤ N * N ^ 2 := Nat.mul_le_mul_right (N ^ 2) hN2
        _ = N ^ 3 := by ring
    have hT1 : 30000 * N ^ 2 * (t + 2) ^ 2 * (q + 2) ^ 3 ≤ 15000 * P := by
      dsimp only [P]
      calc 30000 * N ^ 2 * (t + 2) ^ 2 * (q + 2) ^ 3
          = 15000 * ((2 * N ^ 2) * ((t + 2) ^ 2 * (q + 2) ^ 3)) := by ring
        _ ≤ 15000 * (N ^ 3 * ((t + 2) ^ 3 * (q + 2) ^ 3)) :=
          Nat.mul_le_mul_left 15000 (Nat.mul_le_mul hN2_le (Nat.mul_le_mul_right _ ht23))
        _ = 15000 * (N ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3) := by ring
    have hT2_bd : 20000 * N ^ 3 * (t + 2) * (q + 2) ≤ 5000 * P := by
      dsimp only [P]
      have h4 : 4 ≤ (t + 2) ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ (t + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h1 : 4 * (t + 2) ≤ (t + 2) ^ 3 := by
        calc 4 * (t + 2) ≤ (t + 2) ^ 2 * (t + 2) := Nat.mul_le_mul_right (t + 2) h4
          _ = (t + 2) ^ 3 := by ring
      have h2 : (4 * (t + 2)) * (q + 2) ≤ (t + 2) ^ 3 * (q + 2) ^ 3 := Nat.mul_le_mul h1 hq13
      calc 20000 * N ^ 3 * (t + 2) * (q + 2)
          = 5000 * (N ^ 3 * ((4 * (t + 2)) * (q + 2))) := by ring
        _ ≤ 5000 * (N ^ 3 * ((t + 2) ^ 3 * (q + 2) ^ 3)) :=
          Nat.mul_le_mul_left 5000 (Nat.mul_le_mul_left _ h2)
        _ = 5000 * (N ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3) := by ring
    linarith only [hT1, hT2_bd, hT3, hT4, hT5a, hT5b, hT6, hT7, hT8, hP1]
  have hPeq : 600000 * N ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3 = 600000 * P := by dsimp only [P]; ring
  rw [hPeq]
  dsimp only [L, B_loop, N] at hForL_bd
  dsimp only [N] at hOther ⊢
  linarith only [hForL_bd, hOther]

/-- Canonical injective input encoding for `progEvalPolyWalshTop`:
`((q, irredMask), (t, valOfWalshSeed q t ω))`. -/
def evalPolyWalshInputVal (q irred t : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) : Val :=
  valOfPair (valOfPair (valOfNat q) (valOfNat irred))
    (valOfPair (valOfNat t) (valOfWalshSeed q t ω))

theorem evalPolyWalshInputVal_inj {q irred t : ℕ} :
    Function.Injective (evalPolyWalshInputVal q irred t) := by
  intro ω₁ ω₂ h
  obtain ⟨_, h2⟩ := valOfPair_inj' h
  obtain ⟨_, hseed⟩ := valOfPair_inj' h2
  exact valOfWalshSeed_inj hseed

/-- Standalone top-level wrapper for `progEvalPolyWalsh` (input `evalPolyWalshInputVal` in
register `0`, output `valOfDyadicMat` in register `1`). -/
def progEvalPolyWalshTop : DetProg :=
  .assign 2 (.get (.get (.var 0) (.const 0)) (.const 0)) ;;
  .assign 3 (.get (.get (.var 0) (.const 0)) (.const 1)) ;;
  .assign 4 (.get (.get (.var 0) (.const 1)) (.const 0)) ;;
  .assign 5 (.get (.get (.var 0) (.const 1)) (.const 1)) ;;
  progEvalPolyWalsh 2 3 4 5 1 6

/-- Top-level bit-cost upper bound for `progEvalPolyWalshTop`. -/
def costEvalPolyWalshTop (q t : ℕ) : ℕ :=
  602000 * (2 ^ q) ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3

theorem progEvalPolyWalsh_runs {q : ℕ} (hq : 1 ≤ q) (t : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) :
    Runs progEvalPolyWalshTop
      (evalPolyWalshInputVal q (CompilerMath.minIrredMask q) t ω)
      (valOfDyadicMat (polyWalshDyadicMat q t ω))
      (costEvalPolyWalshTop q t) := by
  unfold progEvalPolyWalshTop
  set irred := CompilerMath.minIrredMask q
  set p1 := valOfPair (valOfNat q) (valOfNat irred)
  set p2 := valOfPair (valOfNat t) (valOfWalshSeed q t ω)
  set inp := valOfPair p1 p2
  have hIrredS : irred.size = q + 1 := minIrredMask_size hq
  have hqs : q.size ≤ q := nat_size_le_self q
  have hts : t.size ≤ t := nat_size_le_self t
  have hSeed_bl : (valOfWalshSeed q t ω).bitLen ≤ 80 * (t + 1) ^ 2 * (q + 1) :=
    bitLen_valOfWalshSeed_le q t ω
  have hp1_bl : p1.bitLen ≤ 2 * q + 10 := by
    simp only [p1, bitLen_valOfPair, bitLen_valOfNat, hIrredS]; omega
  have hp2_bl : p2.bitLen ≤ 80 * (t + 1) ^ 2 * (q + 1) + t + 6 := by
    simp only [p2, bitLen_valOfPair, bitLen_valOfNat]; omega
  have hinp_bl : inp.bitLen ≤ 80 * (t + 1) ^ 2 * (q + 1) + t + 2 * q + 20 := by
    simp only [inp, bitLen_valOfPair]; omega
  set B_get : ℕ := 400 * (t + 2) ^ 2 * (q + 2)
  have hGetPair : ∀ (env : ℕ → Val) (r : ℕ) (a b : Val), env r = valOfPair a b →
      (evalExpr env (.get (.var r) (.const 0))).1 = a ∧
      (evalExpr env (.get (.var r) (.const 0))).2 = 2 * (valOfPair a b).bitLen + 4 ∧
      (evalExpr env (.get (.var r) (.const 1))).1 = b ∧
      (evalExpr env (.get (.var r) (.const 1))).2 = 2 * (valOfPair a b).bitLen + 6 := by
    intro env r a b h
    have h0 : (evalExpr env (.const 0)).1 = valOfNat 0 := rfl
    have h1 : (evalExpr env (.const 1)).1 = valOfNat 1 := rfl
    obtain ⟨hv0, hc0⟩ := evalExpr_get_arr env (.var r) (.const 0) [a, b] 0 h h0
    obtain ⟨hv1, hc1⟩ := evalExpr_get_arr env (.var r) (.const 1) [a, b] 1 h h1
    have h1a : (1 : ℤ).natAbs = 1 := rfl
    refine ⟨hv0, ?_, hv1, ?_⟩
    · rw [hc0]; simp only [evalExpr, h, valOfPair, bitLen_valOfNat, Val.bitLen_int,
        Int.natAbs_zero, Nat.size_zero]; omega
    · rw [hc1]; simp only [evalExpr, h, valOfPair, bitLen_valOfNat, Val.bitLen_int,
        h1a, nat_size_one]; omega
  have hU1 : DetSpec (.assign 2 (.get (.get (.var 0) (.const 0)) (.const 0)))
      (fun env => env 0 = inp) (fun env env' => env' = envSet env 2 (valOfNat q)) (fun _ => B_get) :=
    detSpec_assign_const 2 _ _ (fun _ => valOfNat q) B_get
      (fun env h => by simp [evalExpr, h, inp, p1, valOfPair])
      (fun env h => by
        obtain ⟨hv1, hc1, _, _⟩ := hGetPair env 0 p1 p2 h
        have h0 : (evalExpr env (.const 0)).1 = valOfNat 0 := rfl
        obtain ⟨_, hc2⟩ := evalExpr_get_arr env (.get (.var 0) (.const 0)) (.const 0)
          [valOfNat q, valOfNat irred] 0 hv1 h0
        have hp1e : (Val.arr [valOfNat q, valOfNat irred]).bitLen = p1.bitLen := rfl
        rw [hc2, hc1, hp1e]; simp only [evalExpr, bitLen_valOfNat, Int.natAbs_zero, Nat.size_zero]
        change 2 * inp.bitLen + 4 + 2 + p1.bitLen + 2 ≤ B_get
        dsimp only [B_get]; nlinarith)
  have hU2 : DetSpec (.assign 3 (.get (.get (.var 0) (.const 0)) (.const 1)))
      (fun env => env 0 = inp ∧ env 2 = valOfNat q)
      (fun env env' => env' = envSet env 3 (valOfNat irred)) (fun _ => B_get) :=
    detSpec_assign_const 3 _ _ (fun _ => valOfNat irred) B_get
      (fun env h => by simp [evalExpr, h.1, inp, p1, valOfPair])
      (fun env h => by
        obtain ⟨hv1, hc1, _, _⟩ := hGetPair env 0 p1 p2 h.1
        have h1 : (evalExpr env (.const 1)).1 = valOfNat 1 := rfl
        obtain ⟨_, hc2⟩ := evalExpr_get_arr env (.get (.var 0) (.const 0)) (.const 1)
          [valOfNat q, valOfNat irred] 1 hv1 h1
        have hp1e : (Val.arr [valOfNat q, valOfNat irred]).bitLen = p1.bitLen := rfl
        rw [hc2, hc1, hp1e]; simp only [evalExpr, bitLen_valOfNat, Int.natAbs_one, nat_size_one]
        change 2 * inp.bitLen + 4 + 3 + p1.bitLen + 3 ≤ B_get
        dsimp only [B_get]; nlinarith)
  have hU3 : DetSpec (.assign 4 (.get (.get (.var 0) (.const 1)) (.const 0)))
      (fun env => env 0 = inp ∧ env 2 = valOfNat q ∧ env 3 = valOfNat irred)
      (fun env env' => env' = envSet env 4 (valOfNat t)) (fun _ => B_get) :=
    detSpec_assign_const 4 _ _ (fun _ => valOfNat t) B_get
      (fun env h => by simp [evalExpr, h.1, inp, p2, valOfPair])
      (fun env h => by
        obtain ⟨_, _, hv1, hc1⟩ := hGetPair env 0 p1 p2 h.1
        have h0 : (evalExpr env (.const 0)).1 = valOfNat 0 := rfl
        obtain ⟨_, hc2⟩ := evalExpr_get_arr env (.get (.var 0) (.const 1)) (.const 0)
          [valOfNat t, valOfWalshSeed q t ω] 0 hv1 h0
        have hp2e : (Val.arr [valOfNat t, valOfWalshSeed q t ω]).bitLen = p2.bitLen := rfl
        rw [hc2, hc1, hp2e]; simp only [evalExpr, bitLen_valOfNat, Int.natAbs_zero, Nat.size_zero]
        change 2 * inp.bitLen + 6 + 2 + p2.bitLen + 2 ≤ B_get
        dsimp only [B_get]; nlinarith)
  have hU4 : DetSpec (.assign 5 (.get (.get (.var 0) (.const 1)) (.const 1)))
      (fun env => env 0 = inp ∧ env 2 = valOfNat q ∧ env 3 = valOfNat irred ∧ env 4 = valOfNat t)
      (fun env env' => env' = envSet env 5 (valOfWalshSeed q t ω)) (fun _ => B_get) :=
    detSpec_assign_const 5 _ _ (fun _ => valOfWalshSeed q t ω) B_get
      (fun env h => by simp [evalExpr, h.1, inp, p2, valOfPair])
      (fun env h => by
        obtain ⟨_, _, hv1, hc1⟩ := hGetPair env 0 p1 p2 h.1
        have h1 : (evalExpr env (.const 1)).1 = valOfNat 1 := rfl
        obtain ⟨_, hc2⟩ := evalExpr_get_arr env (.get (.var 0) (.const 1)) (.const 1)
          [valOfNat t, valOfWalshSeed q t ω] 1 hv1 h1
        have hp2e : (Val.arr [valOfNat t, valOfWalshSeed q t ω]).bitLen = p2.bitLen := rfl
        rw [hc2, hc1, hp2e]; simp only [evalExpr, bitLen_valOfNat, Int.natAbs_one, nat_size_one]
        change 2 * inp.bitLen + 6 + 3 + p2.bitLen + 3 ≤ B_get
        dsimp only [B_get]; nlinarith)
  have hMain := progEvalPolyWalsh_spec 2 3 4 5 1 6 q t hq ω
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have h4M := detSpec_seq_const hU4 hMain
    (fun env env₁ ⟨_, h2, h3, h4⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h2,
       by rw [he₁, envSet_ne _ (by omega)]; exact h3,
       by rw [he₁, envSet_ne _ (by omega)]; exact h4, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h34 := detSpec_seq_const hU3 h4M
    (fun env env₁ ⟨h0, h2, h3⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h0,
       by rw [he₁, envSet_ne _ (by omega)]; exact h2,
       by rw [he₁, envSet_ne _ (by omega)]; exact h3, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hU2 h34
    (fun env env₁ ⟨h0, h2⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h0,
       by rw [he₁, envSet_ne _ (by omega)]; exact h2, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hU1 h23
    (fun env env₁ h0 he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h0, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_to_runs hAll rfl (fun _ hp _ => hp) ?_
  unfold costEvalPolyWalshTop costEvalPolyWalsh
  dsimp only [B_get]
  have hN1 : 1 ≤ (2 ^ q) ^ 3 := Nat.one_le_pow _ _ Nat.one_le_two_pow
  have ht23 : (t + 2) ^ 2 ≤ (t + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hq13 : q + 2 ≤ (q + 2) ^ 3 := Nat.le_self_pow (by decide) (q + 2)
  set P := (2 ^ q) ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3
  have hbd : (t + 2) ^ 2 * (q + 2) ≤ P := by
    dsimp only [P]
    calc (t + 2) ^ 2 * (q + 2) = 1 * ((t + 2) ^ 2 * (q + 2)) := by ring
      _ ≤ (2 ^ q) ^ 3 * ((t + 2) ^ 3 * (q + 2) ^ 3) :=
        Nat.mul_le_mul hN1 (Nat.mul_le_mul ht23 hq13)
      _ = (2 ^ q) ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3 := by ring
  have h1 : 1 ≤ P := Nat.one_le_of_lt (by dsimp only [P]; positivity)
  have hBget : B_get ≤ 400 * P := by
    dsimp only [B_get]
    calc 400 * (t + 2) ^ 2 * (q + 2) = 400 * ((t + 2) ^ 2 * (q + 2)) := by ring
      _ ≤ 400 * P := Nat.mul_le_mul_left 400 hbd
  have hC1 : 600000 * (2 ^ q) ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3 = 600000 * P := by
    dsimp only [P]; ring
  have hC2 : 602000 * (2 ^ q) ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3 = 602000 * P := by
    dsimp only [P]; ring
  rw [hC1, hC2]
  omega

/-! ### Section 9: Flat bitstring seed unpacker (`progUnpackFlatSeed`, `progEvalPolyWalshFlat`) -/

/-- Unpack a flat seed bit-array `valOfBits ω` (`ω : Bits (Fin (Walsh.seedLen (8*t) (2*t) q))`)
into the structured 3-level seed `valOfWalshSeed q t ω`.
Uses 13 scratch registers `[base, base + 13)`. -/
def progUnpackFlatSeed (flatReg qReg tReg dst base : ℕ) : DetProg :=
  let rFlat := base
  let rQ := base + 1
  let rT := base + 2
  let rL1 := base + 3
  let rM := base + 4
  let rPos := base + 5
  let rL := base + 6
  let rJ := base + 7
  let rB := base + 8
  let rBits := base + 9
  let rLayer := base + 10
  let rOut := base + 11
  let rBit := base + 12
  .assign rFlat (.var flatReg) ;;
  .assign rQ (.var qReg) ;;
  .assign rT (.var tReg) ;;
  .assign rL1 (.add (.mul (.const 8) (.var rT)) (.const 1)) ;;
  .assign rM (.mul (.const 2) (.var rT)) ;;
  .assign rPos (.const 0) ;;
  .assign rOut .emptyArr ;;
  progFor rL rL1 (
    .assign rLayer .emptyArr ;;
    progFor rJ rM (
      .assign rBits .emptyArr ;;
      progFor rB rQ (
        .assign rBit (.get (.var rFlat) (.var rPos)) ;;
        .assign rBits (.push (.var rBits) (.var rBit)) ;;
        .assign rPos (.add (.var rPos) (.const 1))
      ) ;;
      .assign rLayer (.push (.var rLayer) (.var rBits))
    ) ;;
    .assign rOut (.push (.var rOut) (.var rLayer))
  ) ;;
  .assign dst (.var rOut)

lemma progUnpackFlatSeed_mods (flatReg qReg tReg dst base : ℕ) :
    ∀ r ∈ (progUnpackFlatSeed flatReg qReg tReg dst base).mods, r = dst ∨ InBlock r base 13 := by
  intro r hr
  simp only [progUnpackFlatSeed, progFor_mods, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      (rfl | rfl | (rfl | rfl | (rfl | rfl | rfl | rfl) | rfl) | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progUnpackFlatSeed`. -/
def costUnpackFlatSeed (q t : ℕ) : ℕ :=
  6000 * (t + 2) ^ 4 * (q + 2) ^ 2

theorem progUnpackFlatSeed_spec (flatReg qReg tReg dst base q t : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q)))
    (hqReg : OutBlock qReg base 13) (htReg : OutBlock tReg base 13) :
    DetSpec (progUnpackFlatSeed flatReg qReg tReg dst base)
      (fun env => env flatReg = valOfBits ω ∧ env qReg = valOfNat q ∧ env tReg = valOfNat t)
      (fun _ env' => env' dst = valOfWalshSeed q t ω)
      (fun _ => costUnpackFlatSeed q t) := by
  unfold progUnpackFlatSeed
  set rFlat := base
  set rQ := base + 1
  set rT := base + 2
  set rL1 := base + 3
  set rM := base + 4
  set rPos := base + 5
  set rL := base + 6
  set rJ := base + 7
  set rB := base + 8
  set rBits := base + 9
  set rLayer := base + 10
  set rOut := base + 11
  set rBit := base + 12
  let L1 := 8 * t + 1
  let m := 2 * t
  let total := Walsh.seedLen (8 * t) (2 * t) q
  have htotal_eq : total = L1 * (m * q) := rfl
  have hFlat_bl : (valOfBits ω).bitLen ≤ 1 + 4 * total := bitLen_valOfBits_le ω
  have hSeed_bl : (valOfWalshSeed q t ω).bitLen ≤ 80 * (t + 1) ^ 2 * (q + 1) :=
    bitLen_valOfWalshSeed_le q t ω
  have htotal_le : total ≤ 18 * (t + 1) ^ 2 * (q + 1) := by
    rw [htotal_eq]; dsimp only [L1, m]; nlinarith
  have hFlat_bd : (valOfBits ω).bitLen ≤ 80 * (t + 1) ^ 2 * (q + 1) := by
    have hX1 : 1 ≤ (t + 1) ^ 2 * (q + 1) := Nat.one_le_of_lt (by positivity)
    linarith
  have hqs : q.size ≤ q := nat_size_le_self q
  have hts : t.size ≤ t := nat_size_le_self t
  have hms : m.size ≤ m := nat_size_le_self m
  have hL1s : L1.size ≤ L1 := nat_size_le_self L1
  have htot_s : total.size ≤ total := nat_size_le_self total
  set layerF : Fin L1 → Val := fun ℓ =>
    valOfFinVec (fun j : Fin m => valOfBits (fun b : Fin q => ω (Walsh.seedIdx ℓ j b))) id
  have hLayer_bl : ∀ ℓ : Fin L1, (layerF ℓ).bitLen ≤ 1 + m * (4 * q + 2) :=
    fun ℓ => bitLen_valOfWalshLayer_le q m _
  set F_bl : ℕ := 80 * (t + 1) ^ 2 * (q + 1)
  set B_b : ℕ := 3 * F_bl + 12 * q + 40
  set B_forB : ℕ := 1 + 2 + (q * ((5 * q.size + 17) + (1 + B_b + (2 * q.size + 10))) + (5 * q.size + 17))
  set B_j : ℕ := 1 + 1 + (1 + B_forB + (2 * (1 + m * (4 * q + 2)) + 2 * (1 + 4 * q)))
  set B_forJ : ℕ := 1 + 2 + (m * ((5 * m.size + 17) + (1 + B_j + (2 * m.size + 10))) + (5 * m.size + 17))
  set B_l : ℕ := 1 + 1 + (1 + B_forJ + (2 * F_bl + 2 * (1 + m * (4 * q + 2))))
  set bodyB : DetProg :=
    .assign rBit (.get (.var rFlat) (.var rPos)) ;;
    .assign rBits (.push (.var rBits) (.var rBit)) ;;
    .assign rPos (.add (.var rPos) (.const 1))
  set bodyJ : DetProg :=
    .assign rBits .emptyArr ;;
    progFor rB rQ bodyB ;;
    .assign rLayer (.push (.var rLayer) (.var rBits))
  set bodyL : DetProg :=
    .assign rLayer .emptyArr ;;
    progFor rJ rM bodyJ ;;
    .assign rOut (.push (.var rOut) (.var rLayer))
  set OutInv : ℕ → (ℕ → Val) → Prop := fun ℓ env =>
    ∃ hℓ : ℓ ≤ L1,
      env rFlat = valOfBits ω ∧ env rQ = valOfNat q ∧ env rM = valOfNat m ∧
      env rPos = valOfNat (ℓ * (m * q)) ∧ env rOut = partialRow layerF ℓ hℓ
  have hForL := detSpec_for rL rL1 L1 bodyL OutInv B_l (by omega)
    (by simp [bodyL, bodyJ, bodyB, progFor_mods, Stmt.mods]; omega)
    (by simp [bodyL, bodyJ, bodyB, progFor_mods, Stmt.mods]; omega)
    (fun ℓ env v ⟨hℓ, h1, h2, h3, h4, h5⟩ => ⟨hℓ,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3,
      by rw [envSet_ne _ (by omega)]; exact h4,
      by rw [envSet_ne _ (by omega)]; exact h5⟩)
    (fun ℓ hℓ => by
      set ℓF : Fin L1 := ⟨ℓ, hℓ⟩
      set coeffF : Fin m → Val := fun j => valOfBits (fun b : Fin q => ω (Walsh.seedIdx ℓF j b))
      have hcoeff_bl : ∀ j : Fin m, (coeffF j).bitLen ≤ 1 + 4 * q :=
        fun j => bitLen_valOfBits_le _
      set MidInv : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ m,
          e rFlat = valOfBits ω ∧ e rQ = valOfNat q ∧
          e rPos = valOfNat (ℓ * (m * q) + j * q) ∧
          e rOut = partialRow layerF ℓ (le_of_lt hℓ) ∧
          e rLayer = partialRow coeffF j hj
      have hForJ := detSpec_for rJ rM m bodyJ MidInv B_j (by omega)
        (by simp [bodyJ, bodyB, progFor_mods, Stmt.mods]; omega)
        (by simp [bodyJ, bodyB, progFor_mods, Stmt.mods]; omega)
        (fun j e v ⟨hj, h1, h2, h3, h4, h5⟩ => ⟨hj,
          by rw [envSet_ne _ (by omega)]; exact h1,
          by rw [envSet_ne _ (by omega)]; exact h2,
          by rw [envSet_ne _ (by omega)]; exact h3,
          by rw [envSet_ne _ (by omega)]; exact h4,
          by rw [envSet_ne _ (by omega)]; exact h5⟩)
        (fun j hj => by
          set jF : Fin m := ⟨j, hj⟩
          set bitF : Fin q → Val := fun b => valOfBool (ω (Walsh.seedIdx ℓF jF b))
          have hbit_bl : ∀ b : Fin q, (bitF b).bitLen ≤ 3 := fun b => bitLen_valOfBool_le _
          set InInv : ℕ → (ℕ → Val) → Prop := fun b e =>
            ∃ hb : b ≤ q,
              e rFlat = valOfBits ω ∧
              e rPos = valOfNat (ℓ * (m * q) + j * q + b) ∧
              e rOut = partialRow layerF ℓ (le_of_lt hℓ) ∧
              e rLayer = partialRow coeffF j (le_of_lt hj) ∧
              e rBits = partialRow bitF b hb
          have hForB := detSpec_for rB rQ q bodyB InInv B_b (by omega)
            (by simp [bodyB, Stmt.mods]; omega) (by simp [bodyB, Stmt.mods]; omega)
            (fun b e v ⟨hb, h1, h2, h3, h4, h5⟩ => ⟨hb,
              by rw [envSet_ne _ (by omega)]; exact h1,
              by rw [envSet_ne _ (by omega)]; exact h2,
              by rw [envSet_ne _ (by omega)]; exact h3,
              by rw [envSet_ne _ (by omega)]; exact h4,
              by rw [envSet_ne _ (by omega)]; exact h5⟩)
            (fun b hb => by
              set bF : Fin q := ⟨b, hb⟩
              set pos := ℓ * (m * q) + j * q + b
              have hidx_eq : (Walsh.seedIdx ℓF jF bF : ℕ) = pos := by
                simpa [pos, ℓF, jF, bF, m] using Walsh.seedIdx_val ℓF jF bF
              have hpos_lt : pos < total := by
                rw [← hidx_eq]; exact (Walsh.seedIdx ℓF jF bF).isLt
              have hpos_s : pos.size ≤ total := le_trans (nat_size_le_self pos) (le_of_lt hpos_lt)
              have hpr_bl : (partialRow bitF b (le_of_lt hb)).bitLen ≤ 1 + 4 * q := by
                have h1 := bitLen_partialRow_le bitF b (le_of_lt hb) hbit_bl
                have h2 : b * (1 + 3) ≤ 4 * q := by omega
                omega
              have hB1 : DetSpec (.assign rBit (.get (.var rFlat) (.var rPos)))
                  (fun e => InInv b e ∧ e rB = valOfNat b ∧ e rQ = valOfNat q)
                  (fun _ e' => InInv b e' ∧ e' rBit = bitF bF)
                  (fun _ => 2 * F_bl + 2 * total + 10) := by
                refine detSpec_weaken (detSpec_assign_const rBit _ _ (fun _ => bitF bF)
                  (2 * F_bl + 2 * total + 10)
                  (fun e ⟨⟨_, hFl, hP, _, _, _⟩, _, _⟩ => by
                    have h1 := (evalExpr_get_valOfFinVec valOfBool ω e (.var rFlat) (.var rPos)
                      hpos_lt hFl hP).1
                    have hfin : (⟨pos, hpos_lt⟩ : Fin total) = Walsh.seedIdx ℓF jF bF :=
                      Fin.ext hidx_eq.symm
                    simpa [bitF, hfin] using h1)
                  (fun e ⟨⟨_, hFl, hP, _, _, _⟩, _, _⟩ => by
                    have hc := (evalExpr_get_valOfFinVec valOfBool ω e (.var rFlat) (.var rPos)
                      hpos_lt hFl hP).2
                    have hFl_bl : (valOfFinVec valOfBool ω).bitLen ≤ F_bl := hFlat_bd
                    have hFlat_F : (valOfBits ω).bitLen ≤ F_bl := hFlat_bd
                    dsimp only [pos] at hpos_s
                    rw [hc]; simp only [evalExpr, hFl, hP, bitLen_valOfNat]; dsimp only [pos]; omega))
                  (fun _ h => h) ?_ (fun _ _ => le_rfl)
                intro e e' ⟨⟨hb', h1, h2, h3, h4, h5⟩, _, _⟩ he' _
                exact ⟨⟨hb', by rw [he', envSet_ne _ (by omega)]; exact h1,
                  by rw [he', envSet_ne _ (by omega)]; exact h2,
                  by rw [he', envSet_ne _ (by omega)]; exact h3,
                  by rw [he', envSet_ne _ (by omega)]; exact h4,
                  by rw [he', envSet_ne _ (by omega)]; exact h5⟩, by rw [he', envSet_self]⟩
              have hB2 : DetSpec (.assign rBits (.push (.var rBits) (.var rBit)))
                  (fun e => InInv b e ∧ e rBit = bitF bF)
                  (fun _ e' => e' rFlat = valOfBits ω ∧ e' rPos = valOfNat pos ∧
                    e' rOut = partialRow layerF ℓ (le_of_lt hℓ) ∧
                    e' rLayer = partialRow coeffF j (le_of_lt hj) ∧
                    e' rBits = partialRow bitF (b + 1) hb)
                  (fun _ => 8 * q + 12) := by
                refine detSpec_weaken (detSpec_assign_const rBits _ _
                  (fun _ => partialRow bitF (b + 1) hb) (8 * q + 12)
                  (fun e ⟨⟨_, _, _, _, _, hBs⟩, hBt⟩ =>
                    (evalExpr_push_partialRow bitF hb e (.var rBits) (.var rBit) hBs hBt).1)
                  (fun e ⟨⟨_, _, _, _, _, hBs⟩, hBt⟩ => by
                    have hc := (evalExpr_push_partialRow bitF hb e (.var rBits) (.var rBit) hBs hBt).2
                    have hbb : (bitF ⟨b, hb⟩).bitLen ≤ 3 := hbit_bl ⟨b, hb⟩
                    rw [hc]; simp only [evalExpr, hBs, hBt]; dsimp only [bF]; omega))
                  (fun _ h => h) ?_ (fun _ _ => le_rfl)
                intro e e' ⟨⟨_, h1, h2, h3, h4, _⟩, _⟩ he' _
                exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
                  by rw [he', envSet_ne _ (by omega)]; exact h2,
                  by rw [he', envSet_ne _ (by omega)]; exact h3,
                  by rw [he', envSet_ne _ (by omega)]; exact h4, by rw [he', envSet_self]⟩
              have hB3 : DetSpec (.assign rPos (.add (.var rPos) (.const 1)))
                  (fun e => e rFlat = valOfBits ω ∧ e rPos = valOfNat pos ∧
                    e rOut = partialRow layerF ℓ (le_of_lt hℓ) ∧
                    e rLayer = partialRow coeffF j (le_of_lt hj) ∧
                    e rBits = partialRow bitF (b + 1) hb)
                  (fun _ e' => InInv (b + 1) e')
                  (fun _ => 2 * total + 12) := by
                refine detSpec_weaken (detSpec_assign_const rPos _ _ (fun _ => valOfNat (pos + 1))
                  (2 * total + 12)
                  (fun e hP => (evalExpr_add_nat e (.var rPos) (.const 1) pos 1 hP.2.1 rfl).1)
                  (fun e hP => by
                    have hc := (evalExpr_add_nat e (.var rPos) (.const 1) pos 1 hP.2.1 rfl).2
                    rw [hc]; simp only [evalExpr, hP.2.1, valOfNat, Val.bitLen_int,
                      Int.natAbs_natCast, Int.natAbs_one, nat_size_one]; omega))
                  (fun _ h => h) ?_ (fun _ _ => le_rfl)
                intro e e' ⟨h1, _, h3, h4, h5⟩ he' _
                exact ⟨hb, by rw [he', envSet_ne _ (by omega)]; exact h1,
                  by rw [he', envSet_self]; simp only [pos, Nat.add_assoc],
                  by rw [he', envSet_ne _ (by omega)]; exact h3,
                  by rw [he', envSet_ne _ (by omega)]; exact h4,
                  by rw [he', envSet_ne _ (by omega)]; exact h5⟩
              have h23 := detSpec_seq_const hB2 hB3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
              have h123 := detSpec_seq_const hB1 h23 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
              exact detSpec_weaken (B' := fun _ => B_b) h123 (fun _ h => h) (fun _ _ _ hp _ => hp)
                (fun _ _ => by
                  have h4tot : 4 * total ≤ F_bl := by dsimp only [F_bl]; linarith
                  dsimp only [B_b]; omega))
          have hJ1 : DetSpec (.assign rBits .emptyArr)
              (fun e => MidInv j e ∧ e rJ = valOfNat j ∧ e rM = valOfNat m)
              (fun _ e' => InInv 0 e' ∧ e' rQ = valOfNat q) (fun _ => 1) := by
            refine detSpec_weaken (detSpec_assign_const rBits .emptyArr _ (fun _ => .arr []) 1
              (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨_, h1, h2, h3, h4, h5⟩, _, _⟩ he' _
            exact ⟨⟨Nat.zero_le q, by rw [he', envSet_ne _ (by omega)]; exact h1,
              by rw [he', envSet_ne _ (by omega)]; simpa using h3,
              by rw [he', envSet_ne _ (by omega)]; exact h4,
              by rw [he', envSet_ne _ (by omega)]; exact h5, by rw [he', envSet_self]; rfl⟩,
              by rw [he', envSet_ne _ (by omega)]; exact h2⟩
          have hJ3 : DetSpec (.assign rLayer (.push (.var rLayer) (.var rBits)))
              (fun e => InInv q e ∧ e rB = valOfNat q ∧ e rQ = valOfNat q)
              (fun _ e' => MidInv (j + 1) e')
              (fun _ => 2 * (1 + m * (4 * q + 2)) + 2 * (1 + 4 * q)) := by
            refine detSpec_weaken (detSpec_assign_const rLayer _ _
              (fun _ => partialRow coeffF (j + 1) hj)
              (2 * (1 + m * (4 * q + 2)) + 2 * (1 + 4 * q))
              (fun e ⟨⟨_, _, _, _, hLa, hBs⟩, _, _⟩ => by
                have hcf : partialRow bitF q le_rfl = coeffF jF :=
                  partialRow_valOfFinVec valOfBool _
                rw [hcf] at hBs
                exact (evalExpr_push_partialRow coeffF hj e (.var rLayer) (.var rBits) hLa hBs).1)
              (fun e ⟨⟨_, _, _, _, hLa, hBs⟩, _, _⟩ => by
                have hcf : partialRow bitF q le_rfl = coeffF jF :=
                  partialRow_valOfFinVec valOfBool _
                rw [hcf] at hBs
                have hc := (evalExpr_push_partialRow coeffF hj e (.var rLayer) (.var rBits) hLa hBs).2
                have hpl : (partialRow coeffF j (le_of_lt hj)).bitLen ≤ 1 + m * (4 * q + 2) := by
                  have h1 := bitLen_partialRow_le coeffF j (le_of_lt hj) hcoeff_bl
                  have h2 : j * (1 + (1 + 4 * q)) ≤ m * (4 * q + 2) :=
                    Nat.mul_le_mul (le_of_lt hj) (by omega)
                  omega
                have hcb : (coeffF ⟨j, hj⟩).bitLen ≤ 1 + 4 * q := hcoeff_bl ⟨j, hj⟩
                rw [hc]; simp only [evalExpr, hLa, hBs]; dsimp only [jF]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨_, h1, h2, h3, _, _⟩, _, hQ⟩ he' _
            have hpos_eq : ℓ * (m * q) + j * q + q = ℓ * (m * q) + (j + 1) * q := by ring
            rw [hpos_eq] at h2
            exact ⟨hj, by rw [he', envSet_ne _ (by omega)]; exact h1,
              by rw [he', envSet_ne _ (by omega)]; exact hQ,
              by rw [he', envSet_ne _ (by omega)]; exact h2,
              by rw [he', envSet_ne _ (by omega)]; exact h3, by rw [he', envSet_self]⟩
          have h23 := detSpec_seq_const hForB hJ3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
          exact detSpec_seq_const hJ1 h23 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
      have hL1 : DetSpec (.assign rLayer .emptyArr)
          (fun e => OutInv ℓ e ∧ e rL = valOfNat ℓ ∧ e rL1 = valOfNat L1)
          (fun _ e' => MidInv 0 e' ∧ e' rM = valOfNat m) (fun _ => 1) := by
        refine detSpec_weaken (detSpec_assign_const rLayer .emptyArr _ (fun _ => .arr []) 1
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, h1, h2, h3, h4, h5⟩, _, _⟩ he' _
        exact ⟨⟨Nat.zero_le m, by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; simpa using h4,
          by rw [he', envSet_ne _ (by omega)]; exact h5, by rw [he', envSet_self]; rfl⟩,
          by rw [he', envSet_ne _ (by omega)]; exact h3⟩
      have hL3 : DetSpec (.assign rOut (.push (.var rOut) (.var rLayer)))
          (fun e => MidInv m e ∧ e rJ = valOfNat m ∧ e rM = valOfNat m)
          (fun _ e' => OutInv (ℓ + 1) e')
          (fun _ => 2 * F_bl + 2 * (1 + m * (4 * q + 2))) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _
          (fun _ => partialRow layerF (ℓ + 1) hℓ) (2 * F_bl + 2 * (1 + m * (4 * q + 2)))
          (fun e ⟨⟨_, _, _, _, hO, hLa⟩, _, _⟩ => by
            have hlf : partialRow coeffF m le_rfl = layerF ℓF :=
              partialRow_valOfFinVec (fun j : Fin m => valOfBits (fun b : Fin q => ω (Walsh.seedIdx ℓF j b))) id
            rw [hlf] at hLa
            exact (evalExpr_push_partialRow layerF hℓ e (.var rOut) (.var rLayer) hO hLa).1)
          (fun e ⟨⟨_, _, _, _, hO, hLa⟩, _, _⟩ => by
            have hlf : partialRow coeffF m le_rfl = layerF ℓF :=
              partialRow_valOfFinVec (fun j : Fin m => valOfBits (fun b : Fin q => ω (Walsh.seedIdx ℓF j b))) id
            rw [hlf] at hLa
            have hc := (evalExpr_push_partialRow layerF hℓ e (.var rOut) (.var rLayer) hO hLa).2
            have hpo : (partialRow layerF ℓ (le_of_lt hℓ)).bitLen ≤ F_bl := by
              have h1 := bitLen_partialRow_le layerF ℓ (le_of_lt hℓ) hLayer_bl
              have h2 : ℓ * (1 + (1 + m * (4 * q + 2))) ≤ L1 * (2 + m * (4 * q + 2)) :=
                Nat.mul_le_mul (le_of_lt hℓ) (by omega)
              have h3 : 1 + L1 * (2 + m * (4 * q + 2)) ≤ F_bl := by
                dsimp only [L1, m, F_bl]; nlinarith
              omega
            have hlb : (layerF ⟨ℓ, hℓ⟩).bitLen ≤ 1 + m * (4 * q + 2) := hLayer_bl ⟨ℓ, hℓ⟩
            rw [hc]; simp only [evalExpr, hO, hLa]; dsimp only [ℓF]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, h1, h2, h3, _, _⟩, _, hM⟩ he' _
        have hpos_eq : ℓ * (m * q) + m * q = (ℓ + 1) * (m * q) := by ring
        rw [hpos_eq] at h3
        exact ⟨hℓ, by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact h3, by rw [he', envSet_self]⟩
      have h23 := detSpec_seq_const hForJ hL3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const hL1 h23 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
  -- Setup and final assign
  have hI1 : DetSpec (.assign rFlat (.var flatReg))
      (fun env => env flatReg = valOfBits ω ∧ env qReg = valOfNat q ∧ env tReg = valOfNat t)
      (fun env env' => env' = envSet env rFlat (valOfBits ω)) (fun _ => F_bl) :=
    detSpec_assign_const rFlat _ _ (fun _ => valOfBits ω) F_bl
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1]; exact hFlat_bd)
  have hI2 : DetSpec (.assign rQ (.var qReg))
      (fun env => env rFlat = valOfBits ω ∧ env qReg = valOfNat q ∧ env tReg = valOfNat t)
      (fun env env' => env' = envSet env rQ (valOfNat q)) (fun _ => q + 2) :=
    detSpec_assign_const rQ _ _ (fun _ => valOfNat q) (q + 2)
      (fun env h => by simp [evalExpr, h.2.1])
      (fun env h => by simp only [evalExpr, h.2.1, bitLen_valOfNat]; omega)
  have hI3 : DetSpec (.assign rT (.var tReg))
      (fun env => env rFlat = valOfBits ω ∧ env rQ = valOfNat q ∧ env tReg = valOfNat t)
      (fun env env' => env' = envSet env rT (valOfNat t)) (fun _ => t + 2) :=
    detSpec_assign_const rT _ _ (fun _ => valOfNat t) (t + 2)
      (fun env h => by simp [evalExpr, h.2.2])
      (fun env h => by simp only [evalExpr, h.2.2, bitLen_valOfNat]; omega)
  have hI4 : DetSpec (.assign rL1 (.add (.mul (.const 8) (.var rT)) (.const 1)))
      (fun env => env rFlat = valOfBits ω ∧ env rQ = valOfNat q ∧ env rT = valOfNat t)
      (fun env env' => env' = envSet env rL1 (valOfNat L1)) (fun _ => 24 * (t + 2)) :=
    detSpec_assign_const rL1 _ _ (fun _ => valOfNat L1) (24 * (t + 2))
      (fun env h => by
        obtain ⟨hv1, _⟩ := evalExpr_mul_nat env (.const 8) (.var rT) 8 t rfl h.2.2
        exact (evalExpr_add_nat env _ (.const 1) (8 * t) 1 hv1 rfl).1)
      (fun env h => by
        obtain ⟨hv1, hc1⟩ := evalExpr_mul_nat env (.const 8) (.var rT) 8 t rfl h.2.2
        obtain ⟨_, hc2⟩ := evalExpr_add_nat env _ (.const 1) (8 * t) 1 hv1 rfl
        have h8s : (8 : ℕ).size = 4 := by decide
        have h8na : (8 : ℤ).natAbs = 8 := by decide
        have h8ts : (8 * t).size ≤ 8 * t := nat_size_le_self (8 * t)
        rw [hc2, hc1]; simp only [evalExpr, h.2.2, bitLen_valOfNat, Val.bitLen_int,
          Int.natAbs_natCast, Int.natAbs_one, nat_size_one, h8na, h8s]; omega)
  have hI5 : DetSpec (.assign rM (.mul (.const 2) (.var rT)))
      (fun env => env rFlat = valOfBits ω ∧ env rQ = valOfNat q ∧ env rT = valOfNat t ∧
        env rL1 = valOfNat L1)
      (fun env env' => env' = envSet env rM (valOfNat m)) (fun _ => 10 * (t + 2)) :=
    detSpec_assign_const rM _ _ (fun _ => valOfNat m) (10 * (t + 2))
      (fun env h => (evalExpr_mul_nat env (.const 2) (.var rT) 2 t rfl h.2.2.1).1)
      (fun env h => by
        have hc := (evalExpr_mul_nat env (.const 2) (.var rT) 2 t rfl h.2.2.1).2
        have h2na : (2 : ℤ).natAbs = 2 := by decide
        rw [hc]; simp only [evalExpr, h.2.2.1, bitLen_valOfNat, Val.bitLen_int,
          Int.natAbs_natCast, h2na, nat_size_two]; omega)
  have hI6 : DetSpec (.assign rPos (.const 0))
      (fun env => env rFlat = valOfBits ω ∧ env rQ = valOfNat q ∧ env rL1 = valOfNat L1 ∧
        env rM = valOfNat m)
      (fun env env' => env' = envSet env rPos (valOfNat 0)) (fun _ => 2) :=
    detSpec_assign_const rPos _ _ (fun _ => valOfNat 0) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hI7 : DetSpec (.assign rOut .emptyArr)
      (fun env => env rFlat = valOfBits ω ∧ env rQ = valOfNat q ∧ env rL1 = valOfNat L1 ∧
        env rM = valOfNat m ∧ env rPos = valOfNat 0)
      (fun env env' => env' = envSet env rOut (.arr [])) (fun _ => 1) :=
    detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun env => OutInv L1 env ∧ env rL = valOfNat L1 ∧ env rL1 = valOfNat L1)
      (fun _ env' => env' dst = valOfWalshSeed q t ω) (fun _ => F_bl) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfWalshSeed q t ω) F_bl
      (fun env ⟨⟨_, _, _, _, _, hO⟩, _, _⟩ => by
        have hfull : partialRow layerF L1 le_rfl = valOfWalshSeed q t ω :=
          partialRow_valOfFinVec layerF id
        rw [hfull] at hO; simpa [evalExpr] using hO)
      (fun env ⟨⟨_, _, _, _, _, hO⟩, _, _⟩ => by
        have hfull : partialRow layerF L1 le_rfl = valOfWalshSeed q t ω :=
          partialRow_valOfFinVec layerF id
        rw [hfull] at hO; simp only [evalExpr, hO]; exact hSeed_bl))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hForFin := detSpec_seq_const hForL hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h7F := detSpec_seq_const hI7 hForFin
    (fun env env₁ ⟨h1, h2, h3, h4, h5⟩ he₁ _ =>
      ⟨⟨Nat.zero_le L1, by rw [he₁, envSet_ne _ (by omega)]; exact h1,
        by rw [he₁, envSet_ne _ (by omega)]; exact h2,
        by rw [he₁, envSet_ne _ (by omega)]; exact h4,
        by rw [he₁, envSet_ne _ (by omega)]; simpa using h5, by rw [he₁, envSet_self]; rfl⟩,
        by rw [he₁, envSet_ne _ (by omega)]; exact h3⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h67 := detSpec_seq_const hI6 h7F
    (fun env env₁ ⟨h1, h2, h3, h4⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
       by rw [he₁, envSet_ne _ (by omega)]; exact h2,
       by rw [he₁, envSet_ne _ (by omega)]; exact h3,
       by rw [he₁, envSet_ne _ (by omega)]; exact h4, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h56 := detSpec_seq_const hI5 h67
    (fun env env₁ ⟨h1, h2, _, h4⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
       by rw [he₁, envSet_ne _ (by omega)]; exact h2,
       by rw [he₁, envSet_ne _ (by omega)]; exact h4, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h45 := detSpec_seq_const hI4 h56
    (fun env env₁ ⟨h1, h2, h3⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
       by rw [he₁, envSet_ne _ (by omega)]; exact h2,
       by rw [he₁, envSet_ne _ (by omega)]; exact h3, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h34 := detSpec_seq_const hI3 h45
    (fun env env₁ ⟨h1, h2, _⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
       by rw [he₁, envSet_ne _ (by omega)]; exact h2, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hI2 h34
    (fun env env₁ ⟨h1, _, h3⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1, by rw [he₁, envSet_self],
       by rw [he₁, envSet_ne _ (outBlock_ne_inBlock htReg ⟨by omega, by omega⟩)]; exact h3⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h23
    (fun env env₁ ⟨_, h2, h3⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_self],
       by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hqReg ⟨by omega, by omega⟩)]; exact h2,
       by rw [he₁, envSet_ne _ (outBlock_ne_inBlock htReg ⟨by omega, by omega⟩)]; exact h3⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costUnpackFlatSeed
  set T := t + 2
  set Q := q + 2
  set U1 := T ^ 2 * Q
  set U2 := T ^ 2 * Q ^ 2
  set U3 := T ^ 3 * Q ^ 2
  set U4 := T ^ 4 * Q ^ 2
  have hT2 : 2 ≤ T := by dsimp only [T]; omega
  have hQ2 : 2 ≤ Q := by dsimp only [Q]; omega
  have hT12 : T ≤ T ^ 2 := Nat.le_self_pow (by decide) T
  have hT23 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hT34 : T ^ 3 ≤ T ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hQ12 : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) Q
  have hTsq4 : 4 ≤ T ^ 2 := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ T ^ 2 := Nat.pow_le_pow_left hT2 2
  have hQsq4 : 4 ≤ Q ^ 2 := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ Q ^ 2 := Nat.pow_le_pow_left hQ2 2
  have hU1_U2 : U1 ≤ U2 := Nat.mul_le_mul_left (T ^ 2) hQ12
  have hU2_U3 : U2 ≤ U3 := Nat.mul_le_mul_right (Q ^ 2) hT23
  have hU3_U4 : U3 ≤ U4 := Nat.mul_le_mul_right (Q ^ 2) hT34
  have hU3_1 : 1 ≤ U3 := Nat.one_le_of_lt (by dsimp only [U3, T, Q]; positivity)
  have h4Q_U1 : 4 * Q ≤ U1 := Nat.mul_le_mul_right Q hTsq4
  have h4Q_U2 : 4 * Q ≤ U2 := le_trans h4Q_U1 hU1_U2
  have hQ_U4 : Q ≤ U4 := le_trans (by omega : Q ≤ 4 * Q) (le_trans h4Q_U2 (le_trans hU2_U3 hU3_U4))
  have h4T_U2 : 4 * T ≤ U2 := by
    have h1 : 4 * T ≤ T * Q ^ 2 := by
      calc 4 * T = T * 4 := by ring
        _ ≤ T * Q ^ 2 := Nat.mul_le_mul_left T hQsq4
    exact le_trans h1 (Nat.mul_le_mul_right (Q ^ 2) hT12)
  have h4TQ_U2 : 4 * (T * Q) ≤ U2 := by
    have h1 : 2 * T ≤ T ^ 2 := by
      calc 2 * T ≤ T * T := Nat.mul_le_mul_right T hT2
        _ = T ^ 2 := by ring
    have h2 : 2 * Q ≤ Q ^ 2 := by
      calc 2 * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ2
        _ = Q ^ 2 := by ring
    calc 4 * (T * Q) = (2 * T) * (2 * Q) := by ring
      _ ≤ U2 := Nat.mul_le_mul h1 h2
  have h4U1_U3 : 4 * U1 ≤ U3 := by
    have h1 : 2 * T ^ 2 ≤ T ^ 3 := by
      calc 2 * T ^ 2 ≤ T * T ^ 2 := Nat.mul_le_mul_right _ hT2
        _ = T ^ 3 := by ring
    have h2 : 2 * Q ≤ Q ^ 2 := by
      calc 2 * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ2
        _ = Q ^ 2 := by ring
    calc 4 * U1 = (2 * T ^ 2) * (2 * Q) := by dsimp only [U1]; ring
      _ ≤ U3 := Nat.mul_le_mul h1 h2
  have h8U1_U4 : 8 * U1 ≤ U4 := by
    calc 8 * U1 = 2 * (4 * U1) := by ring
      _ ≤ T * U3 := Nat.mul_le_mul hT2 h4U1_U3
      _ = U4 := by dsimp only [U3, U4]; ring
  have h8TQ_U3 : 8 * (T * Q) ≤ U3 := by
    have h1 : 4 * T ≤ T ^ 3 := by
      calc 4 * T ≤ T ^ 2 * T := Nat.mul_le_mul_right T hTsq4
        _ = T ^ 3 := by ring
    have h2 : 2 * Q ≤ Q ^ 2 := by
      calc 2 * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ2
        _ = Q ^ 2 := by ring
    calc 8 * (T * Q) = (4 * T) * (2 * Q) := by ring
      _ ≤ U3 := Nat.mul_le_mul h1 h2
  have h16T_U3 : 16 * T ≤ U3 := by
    calc 16 * T = (4 * T) * 4 := by ring
      _ ≤ (T ^ 2 * T) * Q ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_right T hTsq4) hQsq4
      _ = U3 := by dsimp only [U3]; ring
  have h32T_U4 : 32 * T ≤ U4 := by
    calc 32 * T = 2 * (16 * T) := by ring
      _ ≤ T * U3 := Nat.mul_le_mul hT2 h16T_U3
      _ = U4 := by dsimp only [U3, U4]; ring
  have hF_le : F_bl ≤ 80 * U1 := by
    have h1 : (t + 1) ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left (by dsimp only [T]; omega) 2
    have h2 : q + 1 ≤ Q := by dsimp only [Q]; omega
    have h3 : (t + 1) ^ 2 * (q + 1) ≤ U1 := Nat.mul_le_mul h1 h2
    dsimp only [F_bl]
    calc 80 * (t + 1) ^ 2 * (q + 1) = 80 * ((t + 1) ^ 2 * (q + 1)) := by ring
      _ ≤ 80 * U1 := Nat.mul_le_mul_left 80 h3
  have hBb_le : B_b ≤ 248 * U1 := by
    have h1 : 12 * q + 40 ≤ 32 * Q := by dsimp only [Q]; omega
    dsimp only [B_b]; omega
  have hForB_le : B_forB ≤ 260 * U2 := by
    dsimp only [B_forB]
    have hq_le : q ≤ Q := by dsimp only [Q]; omega
    have h1 : (5 * q.size + 17) + (1 + B_b + (2 * q.size + 10)) ≤ 254 * U1 := by
      have ha : 7 * q.size + 28 ≤ 24 * Q := by dsimp only [Q]; omega
      omega
    have hmul : q * ((5 * q.size + 17) + (1 + B_b + (2 * q.size + 10))) ≤ Q * (254 * U1) :=
      Nat.mul_le_mul hq_le h1
    have htail : 3 + (5 * q.size + 17) ≤ 16 * Q := by dsimp only [Q]; omega
    have hr : Q * (254 * U1) = 254 * U2 := by dsimp only [U1, U2]; ring
    omega
  have hBj_le : B_j ≤ 270 * U2 := by
    dsimp only [B_j, m]
    have ha : 4 * q + 2 ≤ 4 * Q := by dsimp only [Q]; omega
    have hb : 2 * t * (4 * q + 2) ≤ (2 * T) * (4 * Q) := Nat.mul_le_mul (by dsimp only [T]; omega) ha
    have hc : (2 * T) * (4 * Q) = 8 * (T * Q) := by ring
    have hd : 8 * q + 7 ≤ 12 * Q := by dsimp only [Q]; omega
    omega
  have hForJ_le : B_forJ ≤ 580 * U3 := by
    dsimp only [B_forJ]
    have hm_le : m ≤ 2 * T := by dsimp only [m, T]; omega
    have h1 : (5 * m.size + 17) + (1 + B_j + (2 * m.size + 10)) ≤ 280 * U2 := by
      have ha : 7 * m.size + 28 ≤ 28 * T := by dsimp only [m, T] at hms ⊢; omega
      omega
    have hmul : m * ((5 * m.size + 17) + (1 + B_j + (2 * m.size + 10))) ≤ (2 * T) * (280 * U2) :=
      Nat.mul_le_mul hm_le h1
    have htail : 3 + (5 * m.size + 17) ≤ 20 * T := by dsimp only [m, T] at hms ⊢; omega
    have hr : (2 * T) * (280 * U2) = 560 * U3 := by dsimp only [U2, U3]; ring
    omega
  have hBl_tight : B_l ≤ 630 * U3 := by
    dsimp only [B_l, m]
    have ha : 4 * q + 2 ≤ 4 * Q := by dsimp only [Q]; omega
    have hb : 2 * t * (4 * q + 2) ≤ (2 * T) * (4 * Q) := Nat.mul_le_mul (by dsimp only [T]; omega) ha
    have hc : (2 * T) * (4 * Q) = 8 * (T * Q) := by ring
    omega
  have hL1_le : L1 ≤ 8 * T := by dsimp only [L1, T]; omega
  have hL_in_tight : (5 * L1.size + 17) + (1 + B_l + (2 * L1.size + 10)) ≤ 640 * U3 := by
    have ha : 7 * L1.size + 28 ≤ 70 * T := by dsimp only [L1, T] at hL1s ⊢; omega
    omega
  have hL_mul : L1 * ((5 * L1.size + 17) + (1 + B_l + (2 * L1.size + 10))) ≤
      (8 * T) * (640 * U3) := Nat.mul_le_mul hL1_le hL_in_tight
  have hL_r : (8 * T) * (640 * U3) = 5120 * U4 := by dsimp only [U3, U4]; ring
  have hMisc : 2 * F_bl + Q + T + 24 * T + 10 * T + (5 * L1.size + 17) + 40 ≤ 40 * U4 := by
    have hL1_b : 5 * L1.size + 17 ≤ 49 * T := by dsimp only [L1, T] at hL1s ⊢; omega
    have h1 : Q + T + 24 * T + 10 * T + (5 * L1.size + 17) + 40 ≤ Q + 104 * T := by
      have hT2' : 2 ≤ T := hT2; omega
    linarith only [hF_le, h8U1_U4, h32T_U4, hQ_U4, h1]
  have hGoal : 6000 * (t + 2) ^ 4 * (q + 2) ^ 2 = 6000 * U4 := by dsimp only [U4, T, Q]; ring
  rw [hGoal]
  linarith only [hL_mul, hL_r, hMisc]

/-- Flat-bitstring (`valOfBits ω`) wrapper around `progEvalPolyWalsh`: unpacks `valOfBits ω` into
`valOfWalshSeed q t ω` and evaluates the exact `DyadicMat (2^q)` representing
`CompilerMath.polyWalshWord q hq t ω`. Uses 48 scratch registers `[base, base + 48)`. -/
def progEvalPolyWalshFlat (qReg irredReg tReg flatReg dst base : ℕ) : DetProg :=
  let rQ := base
  let rIrred := base + 1
  let rT := base + 2
  let rFlat := base + 3
  let rSeed := base + 4
  let sub := base + 5
  .assign rQ (.var qReg) ;;
  .assign rIrred (.var irredReg) ;;
  .assign rT (.var tReg) ;;
  .assign rFlat (.var flatReg) ;;
  progUnpackFlatSeed rFlat rQ rT rSeed sub ;;
  progEvalPolyWalsh rQ rIrred rT rSeed dst sub

lemma progEvalPolyWalshFlat_mods (qReg irredReg tReg flatReg dst base : ℕ) :
    ∀ r ∈ (progEvalPolyWalshFlat qReg irredReg tReg flatReg dst base).mods,
      r = dst ∨ InBlock r base 48 := by
  intro r hr
  simp only [progEvalPolyWalshFlat, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | hu | he
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progUnpackFlatSeed_mods (base + 3) base (base + 2) (base + 4) (base + 5) r hu with
      rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progEvalPolyWalsh_mods base (base + 1) (base + 2) (base + 4) dst (base + 5) r he with
      rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progEvalPolyWalshFlat`. -/
def costEvalPolyWalshFlat (q t : ℕ) : ℕ :=
  costEvalPolyWalsh q t + 6500 * (t + 2) ^ 4 * (q + 2) ^ 2

theorem progEvalPolyWalshFlat_spec (qReg irredReg tReg flatReg dst base q t : ℕ)
    (hq : 1 ≤ q) (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q)))
    (hirredReg : OutBlock irredReg base 48)
    (htReg : OutBlock tReg base 48)
    (hflatReg : OutBlock flatReg base 48) :
    DetSpec (progEvalPolyWalshFlat qReg irredReg tReg flatReg dst base)
      (fun env => env qReg = valOfNat q ∧
        env irredReg = valOfNat (CompilerMath.minIrredMask q) ∧
        env tReg = valOfNat t ∧ env flatReg = valOfBits ω)
      (fun _ env' => env' dst = valOfDyadicMat (polyWalshDyadicMat q t ω))
      (fun _ => costEvalPolyWalshFlat q t) := by
  unfold progEvalPolyWalshFlat
  set rQ := base
  set rIrred := base + 1
  set rT := base + 2
  set rFlat := base + 3
  set rSeed := base + 4
  set sub := base + 5
  set irred := CompilerMath.minIrredMask q
  have hIrredS : irred.size = q + 1 := minIrredMask_size hq
  have hqs : q.size ≤ q := nat_size_le_self q
  have hts : t.size ≤ t := nat_size_le_self t
  have hFlat_bl : (valOfBits ω).bitLen ≤ 80 * (t + 1) ^ 2 * (q + 1) := by
    have h1 := bitLen_valOfBits_le ω
    have h2 : Walsh.seedLen (8 * t) (2 * t) q = (8 * t + 1) * (2 * t * q) := rfl
    nlinarith
  have hI1 : DetSpec (.assign rQ (.var qReg))
      (fun env => env qReg = valOfNat q ∧ env irredReg = valOfNat irred ∧
        env tReg = valOfNat t ∧ env flatReg = valOfBits ω)
      (fun env env' => env' = envSet env rQ (valOfNat q)) (fun _ => q + 2) :=
    detSpec_assign_const rQ _ _ (fun _ => valOfNat q) (q + 2)
      (fun env h => by simp [evalExpr, h.1])
      (fun env h => by simp only [evalExpr, h.1, bitLen_valOfNat]; omega)
  have hI2 : DetSpec (.assign rIrred (.var irredReg))
      (fun env => env rQ = valOfNat q ∧ env irredReg = valOfNat irred ∧
        env tReg = valOfNat t ∧ env flatReg = valOfBits ω)
      (fun env env' => env' = envSet env rIrred (valOfNat irred)) (fun _ => q + 4) :=
    detSpec_assign_const rIrred _ _ (fun _ => valOfNat irred) (q + 4)
      (fun env h => by simp [evalExpr, h.2.1])
      (fun env h => by simp only [evalExpr, h.2.1, bitLen_valOfNat, hIrredS]; omega)
  have hI3 : DetSpec (.assign rT (.var tReg))
      (fun env => env rQ = valOfNat q ∧ env rIrred = valOfNat irred ∧
        env tReg = valOfNat t ∧ env flatReg = valOfBits ω)
      (fun env env' => env' = envSet env rT (valOfNat t)) (fun _ => t + 2) :=
    detSpec_assign_const rT _ _ (fun _ => valOfNat t) (t + 2)
      (fun env h => by simp [evalExpr, h.2.2.1])
      (fun env h => by simp only [evalExpr, h.2.2.1, bitLen_valOfNat]; omega)
  have hI4 : DetSpec (.assign rFlat (.var flatReg))
      (fun env => env rQ = valOfNat q ∧ env rIrred = valOfNat irred ∧
        env rT = valOfNat t ∧ env flatReg = valOfBits ω)
      (fun env env' => env' = envSet env rFlat (valOfBits ω))
      (fun _ => 80 * (t + 1) ^ 2 * (q + 1)) :=
    detSpec_assign_const rFlat _ _ (fun _ => valOfBits ω) (80 * (t + 1) ^ 2 * (q + 1))
      (fun env h => by simp [evalExpr, h.2.2.2])
      (fun env h => by simp [evalExpr, h.2.2.2]; exact hFlat_bl)
  have hU : DetSpec (progUnpackFlatSeed rFlat rQ rT rSeed sub)
      (fun e => e rQ = valOfNat q ∧ e rIrred = valOfNat irred ∧
        e rT = valOfNat t ∧ e rFlat = valOfBits ω)
      (fun _ e' => e' rQ = valOfNat q ∧ e' rIrred = valOfNat irred ∧
        e' rT = valOfNat t ∧ e' rSeed = valOfWalshSeed q t ω)
      (fun _ => costUnpackFlatSeed q t) := by
    refine detSpec_weaken (progUnpackFlatSeed_spec rFlat rQ rT rSeed sub q t ω
      (Or.inl (by omega)) (Or.inl (by omega)))
      (fun e hP => ⟨hP.2.2.2, hP.1, hP.2.2.1⟩) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, _⟩ hp hfr
    have hno : ∀ r, r < sub → r ≠ rSeed →
        r ∉ (progUnpackFlatSeed rFlat rQ rT rSeed sub).mods := by
      intro r hr1 hr2 hm
      rcases progUnpackFlatSeed_mods rFlat rQ rT rSeed sub r hm with rfl | ⟨ha, _⟩ <;> omega
    exact ⟨by rw [hfr rQ (hno _ (by omega) (by omega))]; exact h1,
      by rw [hfr rIrred (hno _ (by omega) (by omega))]; exact h2,
      by rw [hfr rT (hno _ (by omega) (by omega))]; exact h3, hp⟩
  have hE := progEvalPolyWalsh_spec rQ rIrred rT rSeed dst sub q t hq ω
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have hUE := detSpec_seq_const hU hE (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h4U := detSpec_seq_const hI4 hUE
    (fun env env₁ ⟨h1, h2, h3, _⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
       by rw [he₁, envSet_ne _ (by omega)]; exact h2,
       by rw [he₁, envSet_ne _ (by omega)]; exact h3, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h34 := detSpec_seq_const hI3 h4U
    (fun env env₁ ⟨h1, h2, _, h4⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
       by rw [he₁, envSet_ne _ (by omega)]; exact h2, by rw [he₁, envSet_self],
       by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hflatReg ⟨by omega, by omega⟩)]; exact h4⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hI2 h34
    (fun env env₁ ⟨h1, _, h3, h4⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1, by rw [he₁, envSet_self],
       by rw [he₁, envSet_ne _ (outBlock_ne_inBlock htReg ⟨by omega, by omega⟩)]; exact h3,
       by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hflatReg ⟨by omega, by omega⟩)]; exact h4⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h23
    (fun env env₁ ⟨_, h2, h3, h4⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_self],
       by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hirredReg ⟨by omega, by omega⟩)]; exact h2,
       by rw [he₁, envSet_ne _ (outBlock_ne_inBlock htReg ⟨by omega, by omega⟩)]; exact h3,
       by rw [he₁, envSet_ne _ (outBlock_ne_inBlock hflatReg ⟨by omega, by omega⟩)]; exact h4⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costEvalPolyWalshFlat costUnpackFlatSeed
  set U := (t + 2) ^ 4 * (q + 2) ^ 2
  have hmisc : (q + 2) + (q + 4) + (t + 2) + 80 * (t + 1) ^ 2 * (q + 1) + 20 ≤ 500 * U := by
    have h1 : (t + 1) ^ 2 ≤ (t + 2) ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) (by decide))
    have h2 : q + 1 ≤ (q + 2) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by decide) (q + 2))
    have h3 : 80 * (t + 1) ^ 2 * (q + 1) ≤ 80 * U := by
      calc 80 * (t + 1) ^ 2 * (q + 1) = 80 * ((t + 1) ^ 2 * (q + 1)) := by ring
        _ ≤ 80 * U := Nat.mul_le_mul_left 80 (Nat.mul_le_mul h1 h2)
    have h4 : t + 2 ≤ U := by
      have ht4 : t + 2 ≤ (t + 2) ^ 4 := Nat.le_self_pow (by decide) (t + 2)
      have hq1 : 1 ≤ (q + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
      calc t + 2 = (t + 2) * 1 := by ring
        _ ≤ U := Nat.mul_le_mul ht4 hq1
    have h5 : q + 2 ≤ U := by
      have ht1 : 1 ≤ (t + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
      have hq2 : q + 2 ≤ (q + 2) ^ 2 := Nat.le_self_pow (by decide) (q + 2)
      calc q + 2 = 1 * (q + 2) := by ring
        _ ≤ U := Nat.mul_le_mul ht1 hq2
    have h6 : 1 ≤ U := Nat.one_le_of_lt (by dsimp only [U]; positivity)
    omega
  have hC1 : 6000 * (t + 2) ^ 4 * (q + 2) ^ 2 = 6000 * U := by dsimp only [U]; ring
  have hC2 : 6500 * (t + 2) ^ 4 * (q + 2) ^ 2 = 6500 * U := by dsimp only [U]; ring
  rw [hC1, hC2]
  omega

lemma costEvalPolyWalshFlat_le_of_t_le {q t : ℕ} (ht : t + 2 ≤ (2 ^ q) ^ 3) :
    costEvalPolyWalshFlat q t ≤ 606500 * (2 ^ q) ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3 := by
  unfold costEvalPolyWalshFlat costEvalPolyWalsh
  have hq23 : (q + 2) ^ 2 ≤ (q + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hmul : (t + 2) ^ 4 * (q + 2) ^ 2 ≤ (2 ^ q) ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3 := by
    calc (t + 2) ^ 4 * (q + 2) ^ 2
        = ((t + 2) * (t + 2) ^ 3) * (q + 2) ^ 2 := by ring
      _ ≤ ((2 ^ q) ^ 3 * (t + 2) ^ 3) * (q + 2) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) hq23
      _ = (2 ^ q) ^ 3 * (t + 2) ^ 3 * (q + 2) ^ 3 := by ring
  linarith

end Graded.CompileV3
