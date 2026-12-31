import GradedSynthesis.Field.Reduce
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Irreducibility by trial division and the least irreducible binary polynomial

The binary field of the basis words (Appendix A) is built from a monic irreducible binary
polynomial of degree `q`, found deterministically: the masks `2^q ≤ m < 2^(q+1)` (the monic
binary polynomials of degree `q`) are scanned in increasing order, and each is tested for
irreducibility by trial division by all binary polynomials of degree `1, …, q/2`.

* `irrTest q m`: no mask `d` with `2 ≤ d < 2^(q/2+1)` leaves remainder `0` (`pmodM m d ≠ 0`);
  **`irrTest_iff`**: for `q ≥ 1` and `2^q ≤ m < 2^(q+1)`, `irrTest q m = true` iff `ofMask m` is
  irreducible (through `Polynomial.Monic.irreducible_iff_lt_natDegree_lt`).
* `exists_monic_irreducible`: for `q ≠ 0` there is a monic irreducible binary polynomial of
  degree `q`, the minimal polynomial of a primitive element of `GaloisField 2 q`.
* `irrMask q`: the first mask of the scan passing the test (`List.find?` over the candidates);
  `irrPoly q = ofMask (irrMask q)` is monic of degree `q` (`irrPoly_monic`, `irrPoly_natDegree`),
  irreducible for `q ≠ 0` (`irrPoly_irreducible`) and the least irreducible mask of degree `q`
  (`irrMask_le_of_irrTest`, `irrMask_le`, `not_irreducible_of_lt_irrMask`).
* The counted search: `allC`, `findC` (counted scans of a list stopping at the first failure,
  respectively success), `divTestC` (one counted trial division), `irrTestC` (the counted test,
  including its loop bound and the counted list of divisors) and `irrC` (the counted scan of the
  candidates). **`irrC_val`**: `(irrC q).val = irrMask q`; **`irrC_cost_le`**:
  `(irrC q).cost ≤ 2^(2q+2) · 64 (q+3)³`, from the sharper `irrC_cost_le'` with
  `2^q · 2^(q/2+1)` trial divisions.
-/

open Polynomial

namespace Graded

namespace Field

open Exec

/-! ### Irreducibility by trial division -/

/-- **The trial-division test**: `true` iff no mask `d` with `2 ≤ d < 2^(q/2+1)`, i.e. no binary
polynomial of degree `1, …, q/2`, divides `ofMask m`. -/
def irrTest (q m : ℕ) : Bool :=
  (List.range' 2 (2 ^ (q / 2 + 1) - 2)).all fun d => pmodM m d != 0

/-- The divisor bound `2^(k+1)` is at least `2`. -/
lemma two_le_two_pow_succ (k : ℕ) : 2 ≤ 2 ^ (k + 1) := by
  rw [pow_succ]
  have := Nat.one_le_two_pow (n := k)
  omega

/-- The test passes iff no divisor mask `2 ≤ d < 2^(q/2+1)` leaves remainder `0`. -/
theorem irrTest_eq_true_iff {q m : ℕ} :
    irrTest q m = true ↔ ∀ d, 2 ≤ d → d < 2 ^ (q / 2 + 1) → pmodM m d ≠ 0 := by
  have h2 := two_le_two_pow_succ (q / 2)
  simp only [irrTest, List.all_eq_true, List.mem_range'_1, bne_iff_ne, ne_eq]
  constructor
  · intro h d hd1 hd2
    exact h d ⟨hd1, by omega⟩
  · rintro h d ⟨hd1, hd2⟩
    exact h d hd1 (by omega)

/-- **Trial division decides irreducibility**: for `q ≥ 1` and a mask `m` of degree `q`, the test
passes iff `ofMask m` is irreducible. A monic polynomial of degree `q` is irreducible iff it has no
monic divisor of degree `1, …, q/2`, and these divisors are the masks `2 ≤ d < 2^(q/2+1)`. -/
theorem irrTest_iff {q m : ℕ} (hq : 1 ≤ q) (hm : 2 ^ q ≤ m) (hm' : m < 2 ^ (q + 1)) :
    irrTest q m = true ↔ Irreducible (ofMask m) := by
  have hm0 : m ≠ 0 := by
    have := Nat.one_le_two_pow (n := q)
    omega
  have hmon := monic_ofMask hm0
  have hdeg := natDegree_ofMask_of_mem hm hm'
  have hne1 : ofMask m ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hdeg
    omega
  rw [hmon.irreducible_iff_lt_natDegree_lt hne1, irrTest_eq_true_iff, hdeg]
  constructor
  · intro h g hg hgdeg hdvd
    rw [Finset.mem_Ioc] at hgdeg
    obtain ⟨h1, h2⟩ := toMask_mem_of_natDegree hg.ne_zero
    have hd2 : 2 ≤ toMask g :=
      le_trans (by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hgdeg.1) h1
    have hd3 : toMask g < 2 ^ (q / 2 + 1) :=
      lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    apply h _ hd2 hd3
    rw [pmodM_eq_zero_iff (by omega), ofMask_toMask]
    exact hdvd
  · intro h d hd1 hd2 hpm
    have hd0 : d ≠ 0 := by omega
    rw [pmodM_eq_zero_iff hd0] at hpm
    refine h (ofMask d) (monic_ofMask hd0) ?_ hpm
    rw [Finset.mem_Ioc, natDegree_ofMask]
    have h3 : 1 < d.size := Nat.lt_size.2 (by simpa using hd1)
    have h4 : d.size ≤ q / 2 + 1 := Nat.size_le.2 hd2
    omega

/-! ### Existence -/

/-- **A monic irreducible binary polynomial of every degree `q ≥ 1`**: the minimal polynomial of
a primitive element of the field `GaloisField 2 q` with `2^q` elements. -/
theorem exists_monic_irreducible {q : ℕ} (hq : q ≠ 0) :
    ∃ p : (ZMod 2)[X], p.Monic ∧ Irreducible p ∧ p.natDegree = q := by
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 q)
  refine ⟨minpoly (ZMod 2) pb.gen, minpoly.monic pb.isIntegral_gen,
    minpoly.irreducible pb.isIntegral_gen, ?_⟩
  rw [pb.natDegree_minpoly, ← pb.finrank, GaloisField.finrank 2 hq]

/-- For `q ≠ 0` some mask of degree `q` passes the trial-division test. -/
theorem exists_irrTest {q : ℕ} (hq : q ≠ 0) :
    ∃ m, 2 ^ q ≤ m ∧ m < 2 ^ (q + 1) ∧ irrTest q m = true := by
  obtain ⟨p, hmon, hirr, hdeg⟩ := exists_monic_irreducible hq
  obtain ⟨h1, h2⟩ := toMask_mem_of_natDegree hmon.ne_zero
  rw [hdeg] at h1 h2
  exact ⟨toMask p, h1, h2, (irrTest_iff (by omega) h1 h2).2 (by rwa [ofMask_toMask])⟩

/-! ### The search -/

/-- **The least irreducible mask of degree `q`**: the first of the candidates
`2^q, 2^q + 1, …, 2^(q+1) - 1` that passes the trial-division test. The default `2^q` is never
used: for `q ≠ 0` some candidate passes (`exists_irrTest`), and for `q = 0` the only candidate
`1` passes the empty test. -/
def irrMask (q : ℕ) : ℕ :=
  ((List.range' (2 ^ q) (2 ^ q)).find? (irrTest q)).getD (2 ^ q)

/-- The candidates are the masks of degree `q`. -/
lemma mem_candidates {q m : ℕ} : m ∈ List.range' (2 ^ q) (2 ^ q) ↔ 2 ^ q ≤ m ∧ m < 2 ^ (q + 1) := by
  rw [List.mem_range'_1, pow_succ, mul_two]

/-- The scan stops at `irrMask q` once some candidate passes the test. -/
lemma find?_candidates {q m : ℕ} (hm : 2 ^ q ≤ m) (hm' : m < 2 ^ (q + 1))
    (ht : irrTest q m = true) :
    (List.range' (2 ^ q) (2 ^ q)).find? (irrTest q) = some (irrMask q) := by
  cases h : (List.range' (2 ^ q) (2 ^ q)).find? (irrTest q) with
  | none =>
    rw [List.find?_range'_eq_none] at h
    have := h m hm (by rw [pow_succ] at hm'; omega)
    simp [ht] at this
  | some m' => simp [irrMask, h]

theorem two_pow_le_irrMask (q : ℕ) : 2 ^ q ≤ irrMask q := by
  unfold irrMask
  cases h : (List.range' (2 ^ q) (2 ^ q)).find? (irrTest q) with
  | none => simp
  | some m =>
    rw [List.find?_range'_eq_some] at h
    simpa using (mem_candidates.1 h.2.1).1

theorem irrMask_lt (q : ℕ) : irrMask q < 2 ^ (q + 1) := by
  unfold irrMask
  cases h : (List.range' (2 ^ q) (2 ^ q)).find? (irrTest q) with
  | none =>
    simp only [Option.getD_none]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  | some m =>
    rw [List.find?_range'_eq_some] at h
    simpa using (mem_candidates.1 h.2.1).2

theorem irrMask_ne_zero (q : ℕ) : irrMask q ≠ 0 := by
  have := two_pow_le_irrMask q
  have := Nat.one_le_two_pow (n := q)
  omega

/-- For `q ≠ 0` the mask found passes the trial-division test. -/
theorem irrTest_irrMask {q : ℕ} (hq : q ≠ 0) : irrTest q (irrMask q) = true := by
  obtain ⟨m, hm, hm', ht⟩ := exists_irrTest hq
  have hs := find?_candidates hm hm' ht
  rw [List.find?_range'_eq_some] at hs
  exact hs.1

/-- **The scan characterisation**: `irrMask q` is at most every mask of degree `q` that passes
the test. -/
theorem irrMask_le_of_irrTest {q m : ℕ} (hm : 2 ^ q ≤ m) (hm' : m < 2 ^ (q + 1))
    (ht : irrTest q m = true) : irrMask q ≤ m := by
  have hs := find?_candidates hm hm' ht
  rw [List.find?_range'_eq_some] at hs
  by_contra hcon
  have := hs.2.2 m hm (by omega)
  simp [ht] at this

/-- **The binary polynomial of the field**: `ofMask (irrMask q)`. -/
noncomputable def irrPoly (q : ℕ) : (ZMod 2)[X] := ofMask (irrMask q)

theorem irrPoly_monic (q : ℕ) : (irrPoly q).Monic :=
  monic_ofMask (irrMask_ne_zero q)

theorem irrPoly_ne_zero (q : ℕ) : irrPoly q ≠ 0 :=
  (irrPoly_monic q).ne_zero

/-- **`irrPoly q` has degree `q`** (for every `q`; `irrPoly 0 = 1`). -/
theorem irrPoly_natDegree (q : ℕ) : (irrPoly q).natDegree = q :=
  natDegree_ofMask_of_mem (two_pow_le_irrMask q) (irrMask_lt q)

/-- **`irrPoly q` is irreducible** for `q ≠ 0`. -/
theorem irrPoly_irreducible {q : ℕ} (hq : q ≠ 0) : Irreducible (irrPoly q) :=
  (irrTest_iff (by omega) (two_pow_le_irrMask q) (irrMask_lt q)).1 (irrTest_irrMask hq)

@[simp] theorem toMask_irrPoly (q : ℕ) : toMask (irrPoly q) = irrMask q :=
  toMask_ofMask _

/-- **`irrMask q` is the least irreducible mask of degree `q`.** -/
theorem irrMask_le {q m : ℕ} (hq : q ≠ 0) (hm : 2 ^ q ≤ m) (hm' : m < 2 ^ (q + 1))
    (hirr : Irreducible (ofMask m)) : irrMask q ≤ m :=
  irrMask_le_of_irrTest hm hm' ((irrTest_iff (by omega) hm hm').2 hirr)

/-- The masks of degree `q` below `irrMask q` give reducible polynomials. -/
theorem not_irreducible_of_lt_irrMask {q m : ℕ} (hq : q ≠ 0) (hm : 2 ^ q ≤ m)
    (hm' : m < irrMask q) : ¬Irreducible (ofMask m) := fun hirr =>
  absurd (irrMask_le hq hm (hm'.trans (irrMask_lt q)) hirr) (not_le.2 hm')

/-- **Minimality over polynomials**: every monic irreducible binary polynomial of degree `q ≠ 0`
has mask at least `irrMask q`. -/
theorem irrMask_le_toMask {q : ℕ} (hq : q ≠ 0) {p : (ZMod 2)[X]} (hp : p.Monic)
    (hirr : Irreducible p) (hdeg : p.natDegree = q) : irrMask q ≤ toMask p := by
  obtain ⟨h1, h2⟩ := toMask_mem_of_natDegree hp.ne_zero
  rw [hdeg] at h1 h2
  exact irrMask_le hq h1 h2 (by rwa [ofMask_toMask])

/-! ### Counted scans -/

/-- **A counted scan stopping at the first failure**: the tests `t a` in the order of the list. -/
def allC {α : Type} (t : α → Cnt Bool) : List α → Cnt Bool
  | [] => pure true
  | a :: l => t a >>= fun b => if b then allC t l else pure false

/-- **A counted scan stopping at the first success**: the first element passing its test. -/
def findC {α : Type} (t : α → Cnt Bool) : List α → Cnt (Option α)
  | [] => pure none
  | a :: l => t a >>= fun b => if b then pure (some a) else findC t l

theorem allC_val {α : Type} {t : α → Cnt Bool} {p : α → Bool} (h : ∀ a, (t a).val = p a) :
    ∀ l : List α, (allC t l).val = l.all p
  | [] => rfl
  | a :: l => by
    simp only [allC, val_bind, h, List.all_cons]
    cases p a
    · rfl
    · simpa using allC_val h l

theorem findC_val {α : Type} {t : α → Cnt Bool} {p : α → Bool} (h : ∀ a, (t a).val = p a) :
    ∀ l : List α, (findC t l).val = l.find? p
  | [] => rfl
  | a :: l => by
    simp only [findC, val_bind, h, List.find?_cons]
    cases p a
    · simpa using findC_val h l
    · rfl

/-- A counted scan costs at most the length of the list times a bound on each test. -/
theorem allC_cost_le {α : Type} {t : α → Cnt Bool} {B : ℕ} :
    ∀ l : List α, (∀ a ∈ l, (t a).cost ≤ B) → (allC t l).cost ≤ l.length * B
  | [], _ => by simp [allC]
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have ih := allC_cost_le l fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [allC, cost_bind, List.length_cons]
    split_ifs
    · nlinarith
    · simp only [cost_pure]
      nlinarith

/-- A counted search costs at most the length of the list times a bound on each test. -/
theorem findC_cost_le {α : Type} {t : α → Cnt Bool} {B : ℕ} :
    ∀ l : List α, (∀ a ∈ l, (t a).cost ≤ B) → (findC t l).cost ≤ l.length * B
  | [], _ => by simp [findC]
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have ih := findC_cost_le l fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [findC, cost_bind, List.length_cons]
    split_ifs
    · simp only [cost_pure]
      nlinarith
    · nlinarith

/-! ### The counted search -/

/-- **One counted trial division**: the counted remainder of `m` modulo `d` and its zero test. -/
def divTestC (m d : ℕ) : Cnt Bool := do
  let r ← pmodC m d
  tick (cN r 0)
  pure (r != 0)

/-- **The counted trial-division test**: the loop bound `2^(q/2+1)` (a halving and a shift) and
the number `2^(q/2+1) - 2` of divisors (a subtraction), the counted list of the divisor masks
`2, …, 2^(q/2+1) - 1`, and the counted trial divisions, stopping at the first divisor found. -/
def irrTestC (q m : ℕ) : Cnt Bool := do
  tick (cN q 2)
  tick (cN (2 ^ (q / 2 + 1)) (q / 2 + 1))
  tick (cN (2 ^ (q / 2 + 1)) 2)
  let ds ← rangeC 2 (2 ^ (q / 2 + 1) - 2)
  allC (divTestC m) ds

/-- **The counted search for the least irreducible mask**: the first candidate `2^q` (a shift),
the counted list of the candidates `2^q, …, 2^(q+1) - 1`, and the counted tests in increasing
order, stopping at the first success. -/
def irrC (q : ℕ) : Cnt ℕ := do
  tick (cN (2 ^ q) q)
  let ms ← rangeC (2 ^ q) (2 ^ q)
  let r ← findC (irrTestC q) ms
  pure (r.getD (2 ^ q))

@[simp] theorem divTestC_val (m d : ℕ) : (divTestC m d).val = (pmodM m d != 0) := by
  simp [divTestC]

@[simp] theorem irrTestC_val (q m : ℕ) : (irrTestC q m).val = irrTest q m := by
  simp only [irrTestC, val_bind, rangeC_val]
  exact allC_val (divTestC_val m) _

/-- **The counted search finds the least irreducible mask.** -/
theorem irrC_val (q : ℕ) : (irrC q).val = irrMask q := by
  simp only [irrC, val_bind, val_pure, rangeC_val]
  rw [findC_val (irrTestC_val q)]
  rfl

/-- One counted trial division of numbers below `2^Z` costs at most `3 Z + 1` operations. -/
theorem divTestC_cost_le {m d Z : ℕ} (hm : m < 2 ^ Z) (hd : d < 2 ^ Z) :
    (divTestC m d).cost ≤ (3 * Z + 1) * cB Z := by
  have h1 := pmodC_cost_le hm hd
  have h2 : cN (pmodM m d) 0 ≤ cB Z := cN_le_cB (pmodM_lt_two_pow hm hd) (by positivity)
  simp only [divTestC, cost_bind, cost_tick, cost_pure, pmodC_val]
  nlinarith

/-- **The cost of the counted test** of a mask below `2^(q+2)`: with `E = 2^(q/2+1) - 2`
divisors, at most `3 + E (3q + 8)` operations on numbers below `2^(q+2)`. -/
theorem irrTestC_cost_le {q m : ℕ} (hm : m < 2 ^ (q + 2)) :
    (irrTestC q m).cost ≤ (3 + (2 ^ (q / 2 + 1) - 2) * (3 * q + 8)) * cB (q + 2) := by
  have hD : 2 ^ (q / 2 + 1) < 2 ^ (q + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hD2 := two_le_two_pow_succ (q / 2)
  have hq : q < 2 ^ (q + 2) :=
    Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have h2 : 2 < 2 ^ (q + 2) := by
    have := Nat.one_le_two_pow (n := q)
    rw [pow_add]
    omega
  have c1 : cN q 2 ≤ cB (q + 2) := cN_le_cB hq h2
  have c2 : cN (2 ^ (q / 2 + 1)) (q / 2 + 1) ≤ cB (q + 2) :=
    cN_le_cB hD (Nat.lt_two_pow_self.trans hD)
  have c3 : cN (2 ^ (q / 2 + 1)) 2 ≤ cB (q + 2) := cN_le_cB hD h2
  have c4 := rangeC_cost_le (u := 2) (m := 2 ^ (q / 2 + 1) - 2) (Z := q + 2) (by omega)
  have c5 := allC_cost_le (t := divTestC m) (B := (3 * (q + 2) + 1) * cB (q + 2))
    (List.range' 2 (2 ^ (q / 2 + 1) - 2)) fun d hd => by
      rw [List.mem_range'_1] at hd
      exact divTestC_cost_le hm (by omega)
  rw [List.length_range'] at c5
  simp only [irrTestC, cost_bind, cost_tick, rangeC_val]
  nlinarith

/-- **The cost of the counted search** (sharp form): at most `2^q · 2^(q/2+1) · 64 (q + 3)³` bit
operations, for `2^q` candidates with fewer than `2^(q/2+1)` trial divisions each. -/
theorem irrC_cost_le' (q : ℕ) :
    (irrC q).cost ≤ 2 ^ q * 2 ^ (q / 2 + 1) * 64 * (q + 3) ^ 3 := by
  set P := 2 ^ q with hP
  set E := 2 ^ (q / 2 + 1) - 2 with hE
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hD2 := two_le_two_pow_succ (q / 2)
  have hDE : 2 ^ (q / 2 + 1) = E + 2 := by omega
  have hPP : 2 ^ (q + 1) = P + P := by rw [pow_succ, hP]; ring
  have hlt1 : P < 2 ^ (q + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlt2 : 2 ^ (q + 1) < 2 ^ (q + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hqlt : q < 2 ^ (q + 2) :=
    Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have c1 : cN P q ≤ cB (q + 2) := cN_le_cB hlt1 hqlt
  have c2 := rangeC_cost_le (u := P) (m := P) (Z := q + 2) (by omega)
  have c3 := findC_cost_le (t := irrTestC q) (B := (3 + E * (3 * q + 8)) * cB (q + 2))
    (List.range' P P) fun m hm => by
      rw [hP, mem_candidates] at hm
      exact irrTestC_cost_le (by omega)
  rw [List.length_range'] at c3
  have hc : cB (q + 2) ≤ 16 * (q + 3) ^ 2 := by
    unfold cB
    nlinarith
  have key : (1 + P + P * (3 + E * (3 * q + 8))) ≤ P * (E + 2) * (4 * (q + 3)) := by
    nlinarith [Nat.zero_le E, Nat.zero_le q, Nat.zero_le (P * E), Nat.zero_le (P * E * q)]
  simp only [irrC, cost_bind, cost_tick, cost_pure, rangeC_val]
  rw [hDE]
  calc cN P q + ((rangeC P P).cost + ((findC (irrTestC q) (List.range' P P)).cost + 0))
      ≤ (1 + P + P * (3 + E * (3 * q + 8))) * cB (q + 2) := by nlinarith
    _ ≤ (P * (E + 2) * (4 * (q + 3))) * (16 * (q + 3) ^ 2) := Nat.mul_le_mul key hc
    _ = P * (E + 2) * 64 * (q + 3) ^ 3 := by ring

/-- **The cost of the counted search**: at most `2^(2q+2) · 64 (q + 3)³` bit operations. -/
theorem irrC_cost_le (q : ℕ) : (irrC q).cost ≤ 2 ^ (2 * q + 2) * 64 * (q + 3) ^ 3 := by
  refine (irrC_cost_le' q).trans ?_
  have h : 2 ^ q * 2 ^ (q / 2 + 1) ≤ 2 ^ (2 * q + 2) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  gcongr

end Field

end Graded
