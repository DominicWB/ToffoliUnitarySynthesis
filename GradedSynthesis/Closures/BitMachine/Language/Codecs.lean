import GradedSynthesis.Closures.BitMachine.Language.BitWhile
import GradedSynthesis.Endpoint

/-!
# Concrete injective `Val` codecs and complex dyadic matrices

Provides concrete, injective encodings into `BitWhile.Val` with exact `Val.bitLen` bounds:

* `polyBd k n := (n + 2) ^ k`: uniform polynomial resource bound;
* `valOfNat`, `valOfInt`, `valOfBool`, `valOfPair`, `pairVal`, `valOfTriple`, `valOfList`,
  `valOfFinVec`, `valOfBits`, `valOfBitList`, together with decoders and proved injectivity
  theorems (`valOfNat_inj`, `valOfInt_inj`, `valOfBool_inj`, `valOfPair_inj`, `pairVal_inj`,
  `valOfList_inj`, `valOfFinVec_inj`, `valOfBits_inj`);
* `DyadicC` and `DyadicMat N`: exact complex dyadic numbers `(re + im * I) / 2^e` and `N × N`
  dyadic matrices with canonical coordinate bit length `DyadicC.coordBitLen`, `DyadicMat.maxBitLen`,
  proximity predicate `DyadicMat.Near`, binary-indexed operator embedding `DyadicMat.toOpFin`,
  and injective codecs `valOfDyadicC` (`valOfDyadicC_inj`) and `valOfDyadicMat`
  (`valOfDyadicMat_inj`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.BitWhile

/-! ### Polynomial resource bound helper -/

/-- Canonical polynomial bound `(n + 2) ^ k`. -/
def polyBd (k n : ℕ) : ℕ := (n + 2) ^ k

lemma polyBd_pos (k n : ℕ) : 0 < polyBd k n := by
  unfold polyBd; positivity

lemma polyBd_mono_right {k m n : ℕ} (h : m ≤ n) : polyBd k m ≤ polyBd k n :=
  Nat.pow_le_pow_left (Nat.add_le_add_right h 2) k

lemma polyBd_mono_left {k₁ k₂ n : ℕ} (h : k₁ ≤ k₂) : polyBd k₁ n ≤ polyBd k₂ n :=
  Nat.pow_le_pow_right (by omega) h

lemma polyBd_mul_le (k₁ k₂ n : ℕ) : polyBd k₁ n * polyBd k₂ n ≤ polyBd (k₁ + k₂) n := by
  simp [polyBd, pow_add]

lemma polyBd_add_le (k₁ k₂ n : ℕ) :
    polyBd k₁ n + polyBd k₂ n ≤ polyBd (max k₁ k₂ + 1) n := by
  have h1 : polyBd k₁ n ≤ polyBd (max k₁ k₂) n := polyBd_mono_left (le_max_left _ _)
  have h2 : polyBd k₂ n ≤ polyBd (max k₁ k₂) n := polyBd_mono_left (le_max_right _ _)
  have h3 : 2 * polyBd (max k₁ k₂) n ≤ polyBd (max k₁ k₂ + 1) n := by
    unfold polyBd
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-! ### Primitive `Val` codecs, decoders, injectivity, and `bitLen` bounds -/

/-- Encode a natural number as a nonnegative `Val.int`. -/
def valOfNat (n : ℕ) : Val := .int (n : ℤ)

/-- Decode a nonnegative `Val.int` to a natural number. -/
def natOfVal : Val → Option ℕ
  | .int z => if 0 ≤ z then some z.toNat else none
  | _ => none

@[simp] lemma natOfVal_valOfNat (n : ℕ) : natOfVal (valOfNat n) = some n := by
  simp [natOfVal, valOfNat]

theorem valOfNat_inj : Function.Injective valOfNat := by
  intro a b h
  have h' := congrArg natOfVal h
  simpa using h'

@[simp] lemma bitLen_valOfNat (n : ℕ) : (valOfNat n).bitLen = n.size + 2 := by
  simp [valOfNat]

/-- Encode an integer as a `Val.int`. -/
def valOfInt (z : ℤ) : Val := .int z

/-- Decode a `Val.int` to an integer. -/
def intOfVal : Val → Option ℤ
  | .int z => some z
  | _ => none

@[simp] lemma intOfVal_valOfInt (z : ℤ) : intOfVal (valOfInt z) = some z := rfl

theorem valOfInt_inj : Function.Injective valOfInt := by
  intro a b h
  injection h

@[simp] lemma bitLen_valOfInt (z : ℤ) : (valOfInt z).bitLen = z.natAbs.size + 2 := rfl

/-- Encode a boolean as `0` (`false`) or `1` (`true`). -/
def valOfBool (b : Bool) : Val := .int (if b then 1 else 0)

/-- Decode `0`/`1` back to a boolean. -/
def boolOfVal : Val → Option Bool
  | .int 0 => some false
  | .int 1 => some true
  | _ => none

@[simp] lemma boolOfVal_valOfBool (b : Bool) : boolOfVal (valOfBool b) = some b := by
  cases b <;> rfl

theorem valOfBool_inj : Function.Injective valOfBool := by
  intro a b h
  have h' := congrArg boolOfVal h
  simpa using h'

lemma bitLen_valOfBool_le (b : Bool) : (valOfBool b).bitLen ≤ 3 := by
  cases b
  · simp [valOfBool]
  · change (1 : ℕ).size + 2 ≤ 3
    have : (1 : ℕ).size = 1 := by decide
    omega

/-- Encode an ordered pair of values as a 2-element array. -/
def valOfPair (a b : Val) : Val := .arr [a, b]

/-- Decode a 2-element array into a pair of values. -/
def pairOfVal : Val → Option (Val × Val)
  | .arr [a, b] => some (a, b)
  | _ => none

@[simp] lemma pairOfVal_valOfPair (a b : Val) : pairOfVal (valOfPair a b) = some (a, b) := rfl

theorem valOfPair_inj : Function.Injective (fun p : Val × Val => valOfPair p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h' := congrArg pairOfVal h
  simpa using h'

lemma valOfPair_inj' {a₁ b₁ a₂ b₂ : Val} (h : valOfPair a₁ b₁ = valOfPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hp : (a₁, b₁) = (a₂, b₂) := valOfPair_inj h
  exact Prod.mk.inj hp

@[simp] lemma bitLen_valOfPair (a b : Val) :
    (valOfPair a b).bitLen = a.bitLen + b.bitLen + 3 := by
  simp only [valOfPair, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- Canonical encoding of a pair of natural numbers `(M, h)` (used e.g. by Lemma 6.2). -/
def pairVal (M h : ℕ) : Val := valOfPair (valOfNat M) (valOfNat h)

theorem pairVal_inj : Function.Injective (fun p : ℕ × ℕ => pairVal p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  obtain ⟨ha, hb⟩ := valOfPair_inj' h
  exact Prod.ext (valOfNat_inj ha) (valOfNat_inj hb)

/-- Encode an ordered triple of values as a 3-element array. -/
def valOfTriple (a b c : Val) : Val := .arr [a, b, c]

/-- Decode a 3-element array into a triple of values. -/
def tripleOfVal : Val → Option (Val × Val × Val)
  | .arr [a, b, c] => some (a, b, c)
  | _ => none

@[simp] lemma tripleOfVal_valOfTriple (a b c : Val) :
    tripleOfVal (valOfTriple a b c) = some (a, b, c) := rfl

theorem valOfTriple_inj :
    Function.Injective (fun p : Val × Val × Val => valOfTriple p.1 p.2.1 p.2.2) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  have h' := congrArg tripleOfVal h
  simpa using h'

@[simp] lemma bitLen_valOfTriple (a b c : Val) :
    (valOfTriple a b c).bitLen = a.bitLen + b.bitLen + c.bitLen + 4 := by
  simp only [valOfTriple, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- Encode a list of items using an element encoder `enc`. -/
def valOfList {α : Type*} (enc : α → Val) (xs : List α) : Val :=
  .arr (xs.map enc)

/-- Decode a list of items using an element decoder `dec`. -/
def listOfVal {α : Type*} (dec : Val → Option α) : Val → Option (List α)
  | .arr xs => xs.mapM dec
  | _ => none

lemma listOfVal_valOfList {α : Type*} {enc : α → Val} {dec : Val → Option α}
    (h : ∀ a, dec (enc a) = some a) (xs : List α) :
    listOfVal dec (valOfList enc xs) = some xs := by
  unfold listOfVal valOfList
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons, h x, ih]

theorem valOfList_inj {α : Type*} {enc : α → Val} (henc : Function.Injective enc) :
    Function.Injective (valOfList enc) := by
  intro xs ys h
  unfold valOfList at h
  injection h with hmap
  exact List.map_injective_iff.mpr henc hmap

lemma bitLen_valOfList {α : Type*} (enc : α → Val) (xs : List α) :
    (valOfList enc xs).bitLen = 1 + (xs.map fun x => 1 + (enc x).bitLen).sum := by
  simp [valOfList, Val.bitLen_arr, List.map_map, Function.comp_def]

lemma bitLen_valOfList_le {α : Type*} {enc : α → Val} {xs : List α} {B : ℕ}
    (hB : ∀ x ∈ xs, (enc x).bitLen ≤ B) :
    (valOfList enc xs).bitLen ≤ 1 + xs.length * (1 + B) := by
  rw [bitLen_valOfList]
  have hsum : (xs.map fun x => 1 + (enc x).bitLen).sum ≤ xs.length * (1 + B) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      have hx := hB x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
      omega
  omega

/-- Encode a fixed-length vector `Fin n → α` as an `n`-element `Val.arr`. -/
def valOfFinVec {α : Type*} {n : ℕ} (enc : α → Val) (f : Fin n → α) : Val :=
  valOfList enc (List.ofFn f)

theorem valOfFinVec_inj {α : Type*} {n : ℕ} {enc : α → Val} (henc : Function.Injective enc) :
    Function.Injective (valOfFinVec (n := n) enc) := by
  intro f g h
  exact List.ofFn_injective (valOfList_inj henc h)

lemma bitLen_valOfFinVec_le {α : Type*} {n : ℕ} {enc : α → Val} {f : Fin n → α} {B : ℕ}
    (hB : ∀ i : Fin n, (enc (f i)).bitLen ≤ B) :
    (valOfFinVec enc f).bitLen ≤ 1 + n * (1 + B) := by
  have h := bitLen_valOfList_le (enc := enc) (xs := List.ofFn f) (B := B) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hB i)
  simpa [valOfFinVec] using h

/-- Encode a bitstring `Bits (Fin m)` as an `m`-element array of `0`/`1` integers. -/
def valOfBits {m : ℕ} (b : Graded.Bits (Fin m)) : Val :=
  valOfFinVec valOfBool b

theorem valOfBits_inj {m : ℕ} : Function.Injective (valOfBits (m := m)) :=
  valOfFinVec_inj valOfBool_inj

lemma bitLen_valOfBits_le {m : ℕ} (b : Graded.Bits (Fin m)) :
    (valOfBits b).bitLen ≤ 1 + 4 * m := by
  unfold valOfBits
  have h := bitLen_valOfFinVec_le (enc := valOfBool) (f := b) (B := 3)
    (fun i => bitLen_valOfBool_le (b i))
  omega

/-- Encode a variable-length bit list as an array of `0`/`1` integers. -/
def valOfBitList (bs : List Bool) : Val :=
  valOfList valOfBool bs

theorem valOfBitList_inj : Function.Injective valOfBitList :=
  valOfList_inj valOfBool_inj

lemma bitLen_valOfBitList_le (bs : List Bool) :
    (valOfBitList bs).bitLen ≤ 1 + 4 * bs.length := by
  unfold valOfBitList
  have h := bitLen_valOfList_le (enc := valOfBool) (xs := bs) (B := 3)
    (fun b _ => bitLen_valOfBool_le b)
  omega

/-! ### Complex dyadic numbers and dyadic matrices -/

/-- Exact complex dyadic entry `(re + im * I) / 2^e`. -/
structure DyadicC where
  re : ℤ
  im : ℤ
  e : ℕ
  deriving DecidableEq, Repr

namespace DyadicC

/-- Semantic complex number represented by a `DyadicC`. -/
noncomputable def toComplex (x : DyadicC) : ℂ :=
  ((x.re : ℂ) + (x.im : ℂ) * Complex.I) / (2 : ℂ) ^ x.e

/-- Canonical maximum numerator/denominator bit length of a complex dyadic coordinate. -/
def coordBitLen (x : DyadicC) : ℕ :=
  max (x.re.natAbs.size + 1) (max (x.im.natAbs.size + 1) (x.e + 1))

lemma one_le_coordBitLen (x : DyadicC) : 1 ≤ x.coordBitLen := by
  unfold coordBitLen
  exact le_trans (Nat.le_add_left 1 _) (le_max_left _ _)

end DyadicC

/-- Encode a `DyadicC` as the 3-element array `[re, im, e]`. -/
def valOfDyadicC (x : DyadicC) : Val :=
  valOfTriple (valOfInt x.re) (valOfInt x.im) (valOfNat x.e)

/-- Decode a 3-element array `[re, im, e]` into a `DyadicC`. -/
def dyadicCOfVal : Val → Option DyadicC
  | .arr [.int re, .int im, .int e] =>
      if 0 ≤ e then some ⟨re, im, e.toNat⟩ else none
  | _ => none

@[simp] lemma dyadicCOfVal_valOfDyadicC (x : DyadicC) :
    dyadicCOfVal (valOfDyadicC x) = some x := by
  cases x with
  | mk re im e =>
    simp [dyadicCOfVal, valOfDyadicC, valOfTriple, valOfInt, valOfNat]

theorem valOfDyadicC_inj : Function.Injective valOfDyadicC := by
  intro x y h
  have h' := congrArg dyadicCOfVal h
  simpa using h'

lemma bitLen_valOfDyadicC (x : DyadicC) :
    (valOfDyadicC x).bitLen = x.re.natAbs.size + x.im.natAbs.size + x.e.size + 10 := by
  simp only [valOfDyadicC, bitLen_valOfTriple, bitLen_valOfInt, bitLen_valOfNat]
  omega

lemma bitLen_valOfDyadicC_le (x : DyadicC) :
    (valOfDyadicC x).bitLen ≤ 3 * x.coordBitLen + 7 := by
  rw [bitLen_valOfDyadicC]
  have hre : x.re.natAbs.size + 1 ≤ x.coordBitLen := le_max_left _ _
  have him : x.im.natAbs.size + 1 ≤ x.coordBitLen :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have he : x.e + 1 ≤ x.coordBitLen :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hes : x.e.size ≤ x.e := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

/-- Complex dyadic `N × N` matrix. -/
abbrev DyadicMat (N : ℕ) := Fin N → Fin N → DyadicC

/-- Binary decoding of `q` bits into `< 2 ^ q` (exact inverse of `Graded.binEnc`). -/
def binDec (q : ℕ) (b : Graded.Bits (Fin q)) : ℕ :=
  ∑ j : Fin q, if b j then 2 ^ j.val else 0

lemma binDec_lt (q : ℕ) (b : Graded.Bits (Fin q)) : binDec q b < 2 ^ q := by
  induction q with
  | zero => simp [binDec]
  | succ q ih =>
    unfold binDec
    rw [Fin.sum_univ_castSucc]
    have hlo : (∑ j : Fin q, if b j.castSucc then 2 ^ (j.castSucc : ℕ) else 0) < 2 ^ q := by
      simpa [binDec] using ih (fun j => b j.castSucc)
    have hhi : (if b (Fin.last q) then 2 ^ (Fin.last q : ℕ) else 0) ≤ 2 ^ q := by
      split_ifs <;> simp
    rw [pow_succ, mul_two]
    omega

lemma binEnc_binDec (q : ℕ) (b : Graded.Bits (Fin q)) :
    Graded.binEnc q (binDec q b) = b := by
  induction q with
  | zero =>
    funext j; exact Fin.elim0 j
  | succ q ih =>
    funext j
    have hsplit : binDec (q + 1) b =
        binDec q (fun k => b k.castSucc) + if b (Fin.last q) then 2 ^ q else 0 := by
      unfold binDec
      rw [Fin.sum_univ_castSucc]
      simp
    have hlo : binDec q (fun k => b k.castSucc) < 2 ^ q := binDec_lt q _
    unfold Graded.binEnc
    rw [hsplit]
    cases j using Fin.lastCases with
    | last =>
      simp only [Fin.val_last]
      by_cases hb : b (Fin.last q)
      · rw [if_pos hb, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (binDec q (fun k => b k.castSucc) + 2 ^ q) / 2 ^ q = 1 := by
          rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlo]
        simp [hb, hdiv]
      · rw [if_neg hb, add_zero, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlo]
        simp [hb]
    | cast k =>
      have hbit := congrFun (ih (fun i => b i.castSucc)) k
      simp only [Graded.binEnc, Fin.val_castSucc] at hbit ⊢
      by_cases hb : b (Fin.last q)
      · rw [if_pos hb]
        have hpow : 2 ^ q = 2 ^ k.val * 2 ^ (q - k.val) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt k.isLt)]
        have h2 : 2 ∣ 2 ^ (q - k.val) := dvd_pow_self 2 (by omega)
        obtain ⟨m, hm⟩ := h2
        have hmul : 2 ^ q = 2 ^ k.val * (2 * m) := by rw [hpow, hm]
        rw [Nat.testBit_eq_decide_div_mod_eq, hmul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
        rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
        simpa [Nat.add_mul_mod_self_left] using hbit
      · simpa [hb] using hbit

lemma binDec_binEnc (q : ℕ) (i : Fin (2 ^ q)) :
    binDec q (Graded.binEnc q i.val) = i.val := by
  obtain ⟨m, hm⟩ := i
  induction q generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have : m = 0 := by omega
    subst this
    simp [binDec]
  | succ q ih =>
    have hq : m % 2 ^ q < 2 ^ q := Nat.mod_lt m (by positivity)
    have hsplit : binDec (q + 1) (Graded.binEnc (q + 1) m) =
        binDec q (fun k => Graded.binEnc (q + 1) m k.castSucc) +
        if Graded.binEnc (q + 1) m (Fin.last q) then 2 ^ q else 0 := by
      unfold binDec
      rw [Fin.sum_univ_castSucc]
      simp
    rw [hsplit]
    have hlo_eq : (fun k : Fin q => Graded.binEnc (q + 1) m k.castSucc) =
        Graded.binEnc q (m % 2 ^ q) := by
      funext k
      simp only [Graded.binEnc, Fin.val_castSucc, Nat.testBit_mod_two_pow]
      simp [k.isLt]
    rw [hlo_eq, ih (m % 2 ^ q) hq]
    have hdiv_lt : m / 2 ^ q < 2 := by
      rw [pow_succ, mul_two] at hm
      exact Nat.div_lt_of_lt_mul (by omega)
    have hdiv_eq : m = m % 2 ^ q + (m / 2 ^ q) * 2 ^ q := by
      have := Nat.mod_add_div m (2 ^ q)
      linarith
    have hlast : Graded.binEnc (q + 1) m (Fin.last q) = decide (m / 2 ^ q = 1) := by
      simp only [Graded.binEnc, Fin.val_last, Nat.testBit_eq_decide_div_mod_eq]
      have hmod : (m / 2 ^ q) % 2 = m / 2 ^ q := Nat.mod_eq_of_lt hdiv_lt
      rw [hmod]
    rw [hlast]
    set d := m / 2 ^ q
    rcases Nat.lt_succ_iff_lt_or_eq.mp hdiv_lt with hlt | h1
    · have hz : d = 0 := Nat.lt_one_iff.mp hlt
      rw [hz, zero_mul, add_zero] at hdiv_eq
      simp only [hz, OfNat.zero_ne_ofNat, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact hdiv_eq.symm
    · rw [h1, one_mul] at hdiv_eq
      simp only [h1, decide_true, ↓reduceIte]
      exact hdiv_eq.symm

/-- Canonical equivalence `Fin (2 ^ q) ≃ Bits (Fin q)` induced by `Graded.binEnc`. -/
def finBitsEquiv (q : ℕ) : Fin (2 ^ q) ≃ Graded.Bits (Fin q) where
  toFun i := Graded.binEnc q i.val
  invFun b := ⟨binDec q b, binDec_lt q b⟩
  left_inv i := Fin.ext (binDec_binEnc q i)
  right_inv b := binEnc_binDec q b

namespace DyadicMat

/-- Semantic complex matrix of a `DyadicMat`. -/
noncomputable def toMat {N : ℕ} (M : DyadicMat N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => (M i j).toComplex

/-- Canonical maximum numerator/denominator bit length across all entries of `M`. -/
def maxBitLen {N : ℕ} (M : DyadicMat N) : ℕ :=
  Finset.univ.sup fun p : Fin N × Fin N => (M p.1 p.2).coordBitLen

lemma coordBitLen_le_maxBitLen {N : ℕ} (M : DyadicMat N) (i j : Fin N) :
    (M i j).coordBitLen ≤ M.maxBitLen :=
  Finset.le_sup (f := fun p : Fin N × Fin N => (M p.1 p.2).coordBitLen) (Finset.mem_univ (i, j))

/-- Proximity predicate from Theorem 2.2: `‖M - U‖ ≤ 2^{-(p + 6)}`. -/
def Near {N : ℕ} (M : DyadicMat N) (p : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ‖M.toMat - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6)

/-- Operator on `q` qubits obtained by binary-reindexing a `2^q × 2^q` dyadic matrix. -/
noncomputable def toOpFin (q : ℕ) (M : DyadicMat (2 ^ q)) : Graded.Op (Fin q) :=
  Matrix.reindex (finBitsEquiv q) (finBitsEquiv q) M.toMat

lemma norm_toOpFin (q : ℕ) (M : DyadicMat (2 ^ q)) :
    ‖M.toOpFin q‖ = ‖M.toMat‖ := by
  unfold toOpFin
  apply le_antisymm
  · refine Graded.l2_opNorm_le_of_sum (norm_nonneg M.toMat) fun v => ?_
    set e := finBitsEquiv q
    have h1 : ∀ i : Graded.Bits (Fin q),
        ((Matrix.reindex e e M.toMat) *ᵥ v) i = (M.toMat *ᵥ (v ∘ e)) (e.symm i) := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Function.comp_apply]
      exact Fintype.sum_equiv e.symm _ _ fun b => by simp
    simp_rw [h1]
    rw [Fintype.sum_equiv e.symm (fun i => ‖(M.toMat *ᵥ (v ∘ e)) (e.symm i)‖ ^ 2)
      (fun j => ‖(M.toMat *ᵥ (v ∘ e)) j‖ ^ 2) (fun _ => rfl)]
    have h2 := Graded.sum_norm_sq_mulVec_le M.toMat (v ∘ e)
    refine le_trans h2 ?_
    rw [Fintype.sum_equiv e (fun j => ‖(v ∘ e) j‖ ^ 2) (fun b => ‖v b‖ ^ 2) (fun _ => rfl)]
  · refine Graded.l2_opNorm_le_of_sum (norm_nonneg (Matrix.reindex (finBitsEquiv q) (finBitsEquiv q) M.toMat))
      fun v => ?_
    set e := finBitsEquiv q
    have h1 : ∀ i : Fin (2 ^ q),
        (M.toMat *ᵥ v) i = ((Matrix.reindex e e M.toMat) *ᵥ (v ∘ e.symm)) (e i) := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Function.comp_apply, Equiv.symm_apply_apply]
      exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm
    simp_rw [h1]
    rw [Fintype.sum_equiv e (fun i => ‖((Matrix.reindex e e M.toMat) *ᵥ (v ∘ e.symm)) (e i)‖ ^ 2)
      (fun b => ‖((Matrix.reindex e e M.toMat) *ᵥ (v ∘ e.symm)) b‖ ^ 2) (fun _ => rfl)]
    have h2 := Graded.sum_norm_sq_mulVec_le (Matrix.reindex e e M.toMat) (v ∘ e.symm)
    refine le_trans h2 ?_
    rw [Fintype.sum_equiv e.symm (fun b => ‖(v ∘ e.symm) b‖ ^ 2) (fun j => ‖v j‖ ^ 2)
      (fun _ => rfl)]

end DyadicMat

/-- Encode a complex dyadic `N × N` matrix as an `N`-element array of `N`-element row arrays of
`DyadicC` triples. -/
def valOfDyadicMat {N : ℕ} (M : DyadicMat N) : Val :=
  valOfFinVec (fun i : Fin N => valOfFinVec valOfDyadicC (M i)) id

theorem valOfDyadicMat_inj {N : ℕ} : Function.Injective (valOfDyadicMat (N := N)) := by
  intro M₁ M₂ h
  unfold valOfDyadicMat valOfFinVec valOfList at h
  injection h with hrows
  have hfn : (fun i : Fin N => Val.arr (List.ofFn (valOfDyadicC ∘ M₁ i))) =
      (fun i : Fin N => Val.arr (List.ofFn (valOfDyadicC ∘ M₂ i))) := by
    apply List.ofFn_injective
    simpa [List.map_ofFn] using hrows
  funext i j
  have hi := congrFun hfn i
  injection hi with hlist
  exact valOfDyadicC_inj (congrFun (List.ofFn_injective hlist) j)

lemma bitLen_valOfDyadicMat_le {N : ℕ} (M : DyadicMat N) :
    (valOfDyadicMat M).bitLen ≤ 1 + 2 * N + N * N * (3 * M.maxBitLen + 8) := by
  have hrow : ∀ i : Fin N,
      (valOfFinVec valOfDyadicC (M i)).bitLen ≤ 1 + N * (3 * M.maxBitLen + 8) := by
    intro i
    have h := bitLen_valOfFinVec_le (enc := valOfDyadicC) (f := M i) (B := 3 * M.maxBitLen + 7)
      (fun j => le_trans (bitLen_valOfDyadicC_le (M i j))
        (by have := M.coordBitLen_le_maxBitLen i j; omega))
    have h1 : 1 + (3 * M.maxBitLen + 7) = 3 * M.maxBitLen + 8 := by omega
    rwa [h1] at h
  have hall := bitLen_valOfFinVec_le
    (enc := fun i : Fin N => valOfFinVec valOfDyadicC (M i))
    (f := id) (B := 1 + N * (3 * M.maxBitLen + 8)) (fun i => hrow i)
  have heq : 1 + N * (1 + (1 + N * (3 * M.maxBitLen + 8))) =
      1 + 2 * N + N * N * (3 * M.maxBitLen + 8) := by ring
  exact le_trans hall heq.le

end Graded.BitWhile
