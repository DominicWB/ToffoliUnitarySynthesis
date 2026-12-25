import GradedSynthesis.Micro.Bits
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The abstract microleaf decoder

The program body is a sequence of per-Pauli blocks `[s] ++ (B remainder bits, LSB first) ++
1^q ++ [0]` followed by zero padding. The decoder is a finite-state scan with

* a mode `μ` (`0`: sign, `1 + b`: remainder bit `b`, `B + 1`: unary part),
* the current Pauli index `p` (incremented at every `0` ending a unary part),
* the current sign `sg`,
* a lookup state `L`: either `found (oP, oS)` or `rem r` (number of unit terms still to skip).

Every `1` read in a weight mode `μ ≥ 1` stands for `2^(μ-1)` unit terms of the current Pauli.
`consume n p s` skips `n` unit terms, or reports `(p, s)` if the target unit term is among them.
After the whole body, `L` is the lookup of the target in the list of all unit terms
(`frun_body`), and sums over all targets are computed by `sum_lk`.
-/

namespace Graded

namespace Micro

/-- Lookup state. -/
inductive LSt
  | found (oP : ℕ) (oS : Bool)
  | rem (r : ℕ)
  deriving DecidableEq

/-- Skip `n` unit terms of payload `(p, s)`, or report it. -/
def consume (n p : ℕ) (s : Bool) : LSt → LSt
  | .found oP oS => .found oP oS
  | .rem r => if r < n then .found p s else .rem (r - n)

@[simp] lemma consume_found (n p : ℕ) (s : Bool) (oP : ℕ) (oS : Bool) :
    consume n p s (.found oP oS) = .found oP oS := rfl

lemma consume_zero (p : ℕ) (s : Bool) (L : LSt) : consume 0 p s L = L := by
  cases L <;> simp [consume]

lemma consume_add (n₁ n₂ p : ℕ) (s : Bool) (L : LSt) :
    consume n₂ p s (consume n₁ p s L) = consume (n₁ + n₂) p s L := by
  cases L with
  | found oP oS => rfl
  | rem r =>
    simp only [consume]
    by_cases h1 : r < n₁
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      simp only [consume]
      by_cases h2 : r - n₁ < n₂
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega), Nat.sub_sub]

/-- The abstract decoder state. -/
structure FS where
  μ : ℕ
  p : ℕ
  sg : Bool
  L : LSt

/-- One step of the decoder (`B` remainder bits, `nP` Pauli indices). -/
def fstep (B nP : ℕ) (st : FS) (x : Bool) : FS where
  μ := if st.μ = B + 1 ∧ x = false then 0 else if st.μ ≤ B then st.μ + 1 else st.μ
  p := if st.μ = B + 1 ∧ x = false then (st.p + 1) % nP else st.p
  sg := if st.μ = 0 then x else st.sg
  L := if x = true ∧ st.μ ≠ 0 then consume (2 ^ (st.μ - 1)) st.p st.sg st.L else st.L

/-- Run the decoder over a list of bits. -/
def frun (B nP : ℕ) (st : FS) (xs : List Bool) : FS := xs.foldl (fstep B nP) st

lemma frun_nil (B nP : ℕ) (st : FS) : frun B nP st [] = st := rfl

lemma frun_cons (B nP : ℕ) (st : FS) (x : Bool) (xs : List Bool) :
    frun B nP st (x :: xs) = frun B nP (fstep B nP st x) xs := rfl

lemma frun_append (B nP : ℕ) (st : FS) (xs ys : List Bool) :
    frun B nP st (xs ++ ys) = frun B nP (frun B nP st xs) ys := by
  simp [frun, List.foldl_append]

/-- The bits of a Pauli block: sign, `B` remainder bits (LSB first), unary quotient, `0`. -/
def blk (B : ℕ) (s : Bool) (r q : ℕ) : List Bool :=
  s :: ((List.range B).map r.testBit ++ (List.replicate q true ++ [false]))

lemma length_blk (B : ℕ) (s : Bool) (r q : ℕ) : (blk B s r q).length = B + 2 + q := by
  simp [blk]; omega

lemma frun_sign (B nP p : ℕ) (sg s : Bool) (L : LSt) :
    fstep B nP ⟨0, p, sg, L⟩ s = ⟨1, p, s, L⟩ := by
  simp [fstep]

lemma frun_rbits (B nP p : ℕ) (s : Bool) (L : LSt) (r : ℕ) :
    ∀ m, m ≤ B → frun B nP ⟨1, p, s, L⟩ ((List.range m).map r.testBit) =
      ⟨m + 1, p, s, consume (r % 2 ^ m) p s L⟩ := by
  intro m
  induction m with
  | zero => intro _; simp [frun_nil, consume_zero, Nat.mod_one]
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.map_append, frun_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, frun_cons, frun_nil, fstep]
    have h1 : ¬ (m + 1 = B + 1 ∧ r.testBit m = false) := by omega
    have h2 : m + 1 ≤ B := by omega
    have h3 : m + 1 ≠ 0 := by omega
    simp only [h1, if_false, h2, if_true, h3, Nat.add_sub_cancel]
    congr 1
    have hmod : r % 2 ^ (m + 1) = r % 2 ^ m + 2 ^ m * (r.testBit m).toNat := by
      rw [Nat.mod_pow_succ]
      congr 2
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (r / 2 ^ m) with h | h <;> simp [h]
    cases hb : r.testBit m
    · simp [hmod, hb]
    · simp [hmod, hb, h3, consume_add]

lemma frun_unary (B nP p : ℕ) (s : Bool) (L : LSt) :
    ∀ q, frun B nP ⟨B + 1, p, s, L⟩ (List.replicate q true) =
      ⟨B + 1, p, s, consume (q * 2 ^ B) p s L⟩ := by
  intro q
  induction q with
  | zero => simp [frun_nil, consume_zero]
  | succ q ih =>
    rw [List.replicate_succ', frun_append, ih]
    simp only [frun_cons, frun_nil, fstep]
    simp [consume_add, add_mul, Nat.add_comm]

lemma frun_blk (B nP p : ℕ) (sg s : Bool) (L : LSt) (r q : ℕ) (hr : r < 2 ^ B) :
    frun B nP ⟨0, p, sg, L⟩ (blk B s r q) =
      ⟨0, (p + 1) % nP, s, consume (r + q * 2 ^ B) p s L⟩ := by
  unfold blk
  rw [frun_cons, frun_sign, frun_append, frun_rbits B nP p s L r B le_rfl, frun_append,
    frun_unary]
  simp only [frun_cons, frun_nil, fstep]
  simp [consume_add, Nat.mod_eq_of_lt hr]

/-- Zero padding does not change the lookup state. -/
lemma frun_zeros_L (B nP : ℕ) (st : FS) (t : ℕ) :
    (frun B nP st (List.replicate t false)).L = st.L := by
  induction t generalizing st with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, frun_cons, ih]
    simp [fstep]

/-- The list of all blocks. -/
def blocks (B : ℕ) (s : ℕ → Bool) (r q : ℕ → ℕ) (m : ℕ) : List Bool :=
  (List.range m).flatMap fun p => blk B (s p) (r p) (q p)

/-- The lookup of target `r₀` in an item list `(count, Pauli index, sign)`. -/
def lk (items : List (ℕ × ℕ × Bool)) (L : LSt) : LSt :=
  items.foldl (fun L it => consume it.1 it.2.1 it.2.2 L) L

lemma lk_found (items : List (ℕ × ℕ × Bool)) (oP : ℕ) (oS : Bool) :
    lk items (.found oP oS) = .found oP oS := by
  induction items with
  | nil => rfl
  | cons it items ih => simp only [lk, List.foldl_cons, consume_found] at ih ⊢; exact ih

/-- The items of the first `m` Paulis. -/
def items (B : ℕ) (s : ℕ → Bool) (r q : ℕ → ℕ) (m : ℕ) : List (ℕ × ℕ × Bool) :=
  (List.range m).map fun p => (r p + q p * 2 ^ B, p, s p)

lemma frun_blocks (B nP : ℕ) (s : ℕ → Bool) (r q : ℕ → ℕ) (hr : ∀ p, r p < 2 ^ B)
    (L : LSt) : ∀ m, m ≤ nP → ∃ sg,
      frun B nP ⟨0, 0, false, L⟩ (blocks B s r q m) =
        ⟨0, m % nP, sg, lk (items B s r q m) L⟩ := by
  intro m
  induction m with
  | zero => intro _; exact ⟨false, by simp [blocks, items, frun_nil, lk]⟩
  | succ m ih =>
    intro hm
    obtain ⟨sg, h⟩ := ih (by omega)
    refine ⟨s m, ?_⟩
    have hm' : m % nP = m := Nat.mod_eq_of_lt (by omega)
    rw [blocks, List.range_succ, List.flatMap_append, ← blocks, frun_append, h,
      List.flatMap_singleton, hm', frun_blk B nP m sg (s m) _ (r m) (q m) (hr m)]
    simp only [items, List.range_succ, List.map_append, List.map_cons, List.map_nil, lk,
      List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The lookup through a list of items, unfolded once. -/
lemma lk_cons_rem (n p : ℕ) (s : Bool) (rest : List (ℕ × ℕ × Bool)) (r : ℕ) :
    lk ((n, p, s) :: rest) (.rem r) = if r < n then .found p s else lk rest (.rem (r - n)) := by
  simp only [lk, List.foldl_cons, consume]
  split_ifs
  · exact lk_found rest p s
  · rfl

/-- Total number of unit terms. -/
def itemTotal (items : List (ℕ × ℕ × Bool)) : ℕ := (items.map Prod.fst).sum

/-- **Sum over targets.** For `f` vanishing on `rem`, summing `f (lookup r)` over all targets
`r < N` (with `N` at least the total count) gives `∑ count • f (payload)`. -/
theorem sum_lk {M : Type*} [AddCommMonoid M] (f : LSt → M) (hf : ∀ r, f (.rem r) = 0) :
    ∀ (its : List (ℕ × ℕ × Bool)) (N : ℕ), itemTotal its ≤ N →
      ∑ r ∈ Finset.range N, f (lk its (.rem r)) =
        (its.map fun it => it.1 • f (.found it.2.1 it.2.2)).sum := by
  intro its
  induction its with
  | nil =>
    intro N _
    simp [lk, hf]
  | cons it rest ih =>
    intro N hN
    obtain ⟨n, p, s⟩ := it
    simp only [itemTotal, List.map_cons, List.sum_cons] at hN
    have hsplit : N = n + (N - n) := by omega
    rw [hsplit, Finset.sum_range_add]
    simp only [lk_cons_rem]
    have h1 : ∑ x ∈ Finset.range n, f (if x < n then LSt.found p s else lk rest (.rem (x - n))) =
        n • f (.found p s) := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [if_pos (Finset.mem_range.1 hx)])]
      simp
    have h2 : ∑ x ∈ Finset.range (N - n),
        f (if n + x < n then LSt.found p s else lk rest (.rem (n + x - n))) =
        ∑ x ∈ Finset.range (N - n), f (lk rest (.rem x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
    rw [h1, h2, ih (N - n) (by simp only [itemTotal]; omega)]
    simp

end Micro

end Graded
