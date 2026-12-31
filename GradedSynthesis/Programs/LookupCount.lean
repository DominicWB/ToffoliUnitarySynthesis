import GradedSynthesis.Programs.Lookup
import GradedSynthesis.LeafCall.Table

/-!
# The lookup lemma: temporary wires and the `O(√(MK) + K)` cost

The lookup gadget `Circ.lookup f` of `Programs/Lookup.lean` acts on a table with `M = 2^(ah+al)`
rows (the padded table) of `K` bits, split as `M/μ = 2^ah` high and `μ = 2^al` low address values.
This file states the resource clauses of the lookup lemma of the construction with a cubic
amplification step (cf. the leaf lookup of Section 7.1):

* `LookupW.card_isTemp`: the temporary wires (the indicators `eh`, `el` and the registers `reg`)
  number exactly `2^ah + 2^al + 2^al K`;
* `Circ.cost_lookup_le`, `LookupW.card_isTemp_le`: for `K ≥ 1`, both the non-Clifford count and
  the temporary-wire count are `O(M/μ + μK)`, with explicit constants, for every dyadic `μ ≤ M`;
* `Circ.exists_pad_lookup_le`: for `K ≥ 1`, an `M`-row table and a dyadic `μ = 2^al ≤ M`, padded to
  `2^(Nat.clog 2 M)` rows, at most `6 (M/μ + μK)` non-Clifford gates and `4 (M/μ + μK)` temporary
  wires;
* `Circ.exists_split_lookup_le`, `Circ.exists_split_lookup_le_sqrt`: for `K ≥ 1`, a suitable
  split (one for every table) makes both `O(√(MK) + K)`, with explicit constants, first for the
  padded `M = 2^n`, then for any `M` padded to `2^(Nat.clog 2 M)`.

All statements here are proved; the helpers `tempEquiv`, `card_isTemp_fine` and
`cost_lookup_fine` are private.

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

namespace Graded

namespace LookupW

variable {ah al K : ℕ}

/-- The temporary wires of the lookup gadget of the lookup lemma: the high
indicators `eh`, the low indicators `el` and the loaded registers `reg`; the address wires `xh`,
`xl` and the output wires `out` are not temporaries. No premise. -/
def IsTemp : LookupW ah al K → Prop
  | eh _ => True
  | el _ => True
  | reg _ _ => True
  | xh _ => False
  | xl _ => False
  | out _ => False

/-- `IsTemp` is decidable (the lookup lemma), by cases on the wire constructor; it
makes the subtype of temporary wires a `Fintype`. No premise. -/
instance : DecidablePred (IsTemp : LookupW ah al K → Prop) := fun w => by
  cases w <;> unfold IsTemp <;> infer_instance

/-- The temporaries `IsTemp` are exactly the wires that `LookupW.Clean` requires to be zero
(the lookup lemma: the lookup is clean on its temporary wires). For every state
`z : Bits (LookupW ah al K)`; no other premise. -/
lemma clean_iff (z : Bits (LookupW ah al K)) : Clean z ↔ ∀ w, IsTemp w → z w = false := by
  constructor
  · rintro ⟨h1, h2, h3⟩ w hw
    cases w with
    | eh a => exact h1 a
    | el b => exact h2 b
    | reg b k => exact h3 b k
    | xh _ => exact hw.elim
    | xl _ => exact hw.elim
    | out _ => exact hw.elim
  · intro h
    exact ⟨fun a => h (eh a) trivial, fun b => h (el b) trivial, fun b k => h (reg b k) trivial⟩

/-- The temporary wires of the lookup gadget are in bijection with
`Bits (Fin ah) ⊕ Bits (Fin al) ⊕ (Bits (Fin al) × Fin K)` (high indicators, low indicators,
registers); a helper for the lookup lemma. No premise. -/
private def tempEquiv :
    {w : LookupW ah al K // IsTemp w} ≃
      Bits (Fin ah) ⊕ Bits (Fin al) ⊕ (Bits (Fin al) × Fin K) where
  toFun w := match w with
    | ⟨eh a, _⟩ => Sum.inl a
    | ⟨el b, _⟩ => Sum.inr (Sum.inl b)
    | ⟨reg b k, _⟩ => Sum.inr (Sum.inr (b, k))
    | ⟨xh _, hw⟩ => hw.elim
    | ⟨xl _, hw⟩ => hw.elim
    | ⟨out _, hw⟩ => hw.elim
  invFun x := match x with
    | Sum.inl a => ⟨eh a, trivial⟩
    | Sum.inr (Sum.inl b) => ⟨el b, trivial⟩
    | Sum.inr (Sum.inr (b, k)) => ⟨reg b k, trivial⟩
  left_inv w := by
    obtain ⟨w, hw⟩ := w
    cases w <;> first | rfl | exact hw.elim
  right_inv x := by
    rcases x with a | b | ⟨b, k⟩ <;> rfl

/-- **The lookup lemma, temporary wires, exactly.** For all `ah al K : ℕ` (a padded
table of `M = 2^(ah+al)` rows of `K` bits with `μ = 2^al` low address values), the temporary
wires of the lookup gadget number `M/μ + μ + μK = 2^ah + 2^al + 2^al K`. No premise. -/
theorem card_isTemp :
    Fintype.card {w : LookupW ah al K // IsTemp w} = 2 ^ ah + 2 ^ al + 2 ^ al * K := by
  rw [Fintype.card_congr (tempEquiv (ah := ah) (al := al) (K := K))]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  ring

/-- **The lookup lemma, temporary wires are `O(M/μ + μK)`.** For all `ah al K : ℕ`
with `1 ≤ K` (the lemma's `K ≥ 1`), with `M = 2^(ah+al)` (the padded table) and any dyadic
`μ = 2^al ≤ M`, the temporary wires number at most `2 (M/μ + μK) = 2 (2^ah + 2^al K)`. -/
theorem card_isTemp_le (hK : 1 ≤ K) :
    Fintype.card {w : LookupW ah al K // IsTemp w} ≤ 2 * (2 ^ ah + 2 ^ al * K) := by
  rw [card_isTemp]
  have : 2 ^ al ≤ 2 ^ al * K := Nat.le_mul_of_pos_right _ hK
  ring_nf; ring_nf at this; omega

/-- Helper for the lookup lemma: for `1 ≤ K`, the temporary wires number at most
`2^ah + 2 · 2^al K`. -/
private lemma card_isTemp_fine (hK : 1 ≤ K) :
    Fintype.card {w : LookupW ah al K // IsTemp w} ≤ 2 ^ ah + 2 * (2 ^ al * K) := by
  rw [card_isTemp]
  have : 2 ^ al ≤ 2 ^ al * K := Nat.le_mul_of_pos_right _ hK
  ring_nf; ring_nf at this; omega

end LookupW

namespace Circ

open LookupW

/-- **The lookup lemma, non-Clifford gates are `O(M/μ + μK)`.** For all
`ah al K : ℕ` with `1 ≤ K` (the lemma's `K ≥ 1`), with `M = 2^(ah+al)` (the padded table) and any
dyadic `μ = 2^al ≤ M`, and for every table `f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)`, the
lookup uses at most `3 (M/μ + μK) = 3 (2^ah + 2^al K)` non-Clifford gates, the same bound for
every table. -/
theorem cost_lookup_le {ah al K : ℕ} (hK : 1 ≤ K)
    (f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) :
    ((lookup f).map Gate.cost).sum ≤ 3 * (2 ^ ah + 2 ^ al * K) := by
  rw [cost_lookup]
  have h1 : 1 ≤ 2 ^ ah := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ al := Nat.one_le_two_pow
  have : 2 ^ al ≤ 2 ^ al * K := Nat.le_mul_of_pos_right _ hK
  ring_nf; ring_nf at this h1 h2; omega

/-- Helper for the lookup lemma: for `1 ≤ K` and every table `f`, the lookup uses at
most `2 · 2^ah + 3 · 2^al K` non-Clifford gates. -/
private lemma cost_lookup_fine {ah al K : ℕ} (hK : 1 ≤ K)
    (f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) :
    ((lookup f).map Gate.cost).sum ≤ 2 * 2 ^ ah + 3 * (2 ^ al * K) := by
  rw [cost_lookup]
  have h1 : 1 ≤ 2 ^ ah := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ al := Nat.one_le_two_pow
  have : 2 ^ al ≤ 2 ^ al * K := Nat.le_mul_of_pos_right _ hK
  ring_nf; ring_nf at this h1 h2; omega

/-- **The lookup lemma, "in particular `O(√(MK) + K)`", padded table.** For all
`n K : ℕ` with `1 ≤ K` (the lemma's `K ≥ 1`), a padded table of `M = 2^n` rows of `K` bits has a
split `ah + al = n` (low part `μ = 2^al`) such that, for every table
`f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)`, the lookup uses at most
`10 √(2^n K) + 6K + 4` non-Clifford gates, and its temporary wires number at most
`6 √(2^n K) + 4K + 2`. -/
theorem exists_split_lookup_le (n K : ℕ) (hK : 1 ≤ K) :
    ∃ ah al : ℕ, ah + al = n ∧
      (∀ f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K),
        (((lookup f).map Gate.cost).sum : ℝ) ≤ 10 * Real.sqrt (2 ^ n * K) + 6 * K + 4) ∧
      ((Fintype.card {w : LookupW ah al K // IsTemp w} : ℕ) : ℝ) ≤
        6 * Real.sqrt (2 ^ n * K) + 4 * K + 2 := by
  obtain ⟨ah, al, h, h1, h2, -⟩ := LeafCall.exists_splitI n K
  refine ⟨ah, al, h, fun f => ?_, ?_⟩
  · have hc := cost_lookup_fine (ah := ah) (al := al) hK f
    have hc' : (((lookup f).map Gate.cost).sum : ℝ) ≤
        2 * (2 : ℝ) ^ ah + 3 * ((2 : ℝ) ^ al * K) := by
      exact_mod_cast hc
    linarith
  · have hc := card_isTemp_fine (ah := ah) (al := al) hK
    have hc' : ((Fintype.card {w : LookupW ah al K // IsTemp w} : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ah + 2 * ((2 : ℝ) ^ al * K) := by
      exact_mod_cast hc
    linarith

/-- **The lookup lemma, "in particular the cost is `O(√(MK) + K)`".** For all
`M K : ℕ` with `1 ≤ K` (the lemma's `K ≥ 1`; no premise on `M`), padding
`M` to `2^(ah+al)` with `ah + al = Nat.clog 2 M` (so `M ≤ 2^(ah+al)`, and every `M`-row table
extends to a table `f` on the padded addresses), there is such a split such that, for every
padded table `f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)`, the lookup uses at most
`15 (√(MK) + K)` non-Clifford gates, and its temporary wires number at most `15 (√(MK) + K)`. -/
theorem exists_split_lookup_le_sqrt (M K : ℕ) (hK : 1 ≤ K) :
    ∃ ah al : ℕ, ah + al = Nat.clog 2 M ∧ M ≤ 2 ^ (ah + al) ∧
      (∀ f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K),
        (((lookup f).map Gate.cost).sum : ℝ) ≤ 15 * (Real.sqrt (M * K) + K)) ∧
      ((Fintype.card {w : LookupW ah al K // IsTemp w} : ℕ) : ℝ) ≤
        15 * (Real.sqrt (M * K) + K) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hMK0 : 0 ≤ Real.sqrt ((M : ℝ) * K) := Real.sqrt_nonneg _
  rcases Nat.lt_or_ge M 2 with hM | hM
  · -- `M ≤ 1`: no address bits
    have hc : Nat.clog 2 M = 0 := Nat.clog_of_right_le_one (by omega) 2
    refine ⟨0, 0, by rw [hc], by simp; omega, fun f => ?_, ?_⟩
    · have := cost_lookup_le (ah := 0) (al := 0) hK f
      have h' : (((lookup f).map Gate.cost).sum : ℝ) ≤ 3 * (1 + K) := by
        simp only [pow_zero, one_mul] at this
        exact_mod_cast this
      linarith
    · rw [card_isTemp]
      simp only [pow_zero, one_mul]
      push_cast
      linarith
  · obtain ⟨ah, al, h, hcost, htemp⟩ := exists_split_lookup_le (Nat.clog 2 M) K hK
    have hpad : M ≤ 2 ^ (ah + al) := by rw [h]; exact Nat.le_pow_clog (by norm_num) M
    have hlt : 2 ^ Nat.clog 2 M < 2 * M := LeafCall.pow_clog_lt_two_mul (by omega)
    have hlt' : (2 : ℝ) ^ Nat.clog 2 M ≤ 2 * M := by exact_mod_cast hlt.le
    have hsq : Real.sqrt ((2 : ℝ) ^ Nat.clog 2 M * K) ≤ 3 / 2 * Real.sqrt ((M : ℝ) * K) := by
      have e : 3 / 2 * Real.sqrt ((M : ℝ) * K) = Real.sqrt (9 / 4 * ((M : ℝ) * K)) := by
        have h94 : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
          rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num)
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9 / 4), h94]
      rw [e]
      apply Real.sqrt_le_sqrt
      have hK0 : (0 : ℝ) ≤ K := by linarith
      have hM0 : (0 : ℝ) ≤ M := by positivity
      nlinarith
    refine ⟨ah, al, h, hpad, fun f => ?_, ?_⟩
    · have := hcost f
      linarith
    · linarith

/-- **The lookup lemma, `O(M/μ + μK)` for an `M`-row table.** For all `M K al : ℕ`
with `1 ≤ K` (the lemma's `K ≥ 1`) and `2^al ≤ M` (a dyadic `μ = 2^al` with the lemma's
`1 ≤ μ ≤ M`, a condition on the original `M`), padding `M` to `2^(ah+al)` with
`ah + al = Nat.clog 2 M` (so `M ≤ 2^(ah+al)`, and every `M`-row table extends to a table `f` on
the padded addresses), for every padded table `f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)`
the lookup uses at most `6 (M/μ + μK)` non-Clifford gates, and its temporary wires number at
most `4 (M/μ + μK)` (real division `M/μ`). No other premise. -/
theorem exists_pad_lookup_le (M K al : ℕ) (hK : 1 ≤ K) (hμ : 2 ^ al ≤ M) :
    ∃ ah : ℕ, ah + al = Nat.clog 2 M ∧ M ≤ 2 ^ (ah + al) ∧
      (∀ f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K),
        (((lookup f).map Gate.cost).sum : ℝ) ≤ 6 * ((M : ℝ) / 2 ^ al + 2 ^ al * K)) ∧
      ((Fintype.card {w : LookupW ah al K // IsTemp w} : ℕ) : ℝ) ≤
        4 * ((M : ℝ) / 2 ^ al + 2 ^ al * K) := by
  have hM1 : 1 ≤ M := le_trans Nat.one_le_two_pow hμ
  have hpad : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M
  have hal : al ≤ Nat.clog 2 M :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (le_trans hμ hpad)
  have hlt : 2 ^ Nat.clog 2 M < 2 * M := LeafCall.pow_clog_lt_two_mul hM1
  refine ⟨Nat.clog 2 M - al, Nat.sub_add_cancel hal, by rw [Nat.sub_add_cancel hal]; exact hpad,
    fun f => ?_, ?_⟩
  all_goals
    have hprod : (2 : ℝ) ^ (Nat.clog 2 M - al) * 2 ^ al ≤ 2 * M := by
      rw [← pow_add, Nat.sub_add_cancel hal]; exact_mod_cast hlt.le
    have hμ0 : (0 : ℝ) < 2 ^ al := by positivity
    have hah : (2 : ℝ) ^ (Nat.clog 2 M - al) ≤ 2 * ((M : ℝ) / 2 ^ al) := by
      rw [mul_div_assoc', le_div_iff₀ hμ0]; exact hprod
    have hK0 : (0 : ℝ) ≤ 2 ^ al * K := by positivity
    have hMμ : (0 : ℝ) ≤ (M : ℝ) / 2 ^ al := by positivity
  · have hc := cost_lookup_fine (ah := Nat.clog 2 M - al) (al := al) hK f
    have hc' : (((lookup f).map Gate.cost).sum : ℝ) ≤
        2 * (2 : ℝ) ^ (Nat.clog 2 M - al) + 3 * ((2 : ℝ) ^ al * K) := by
      exact_mod_cast hc
    linarith
  · have hc := card_isTemp_fine (ah := Nat.clog 2 M - al) (al := al) (K := K) hK
    have hc' : ((Fintype.card {w : LookupW (Nat.clog 2 M - al) al K // IsTemp w} : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (Nat.clog 2 M - al) + 2 * ((2 : ℝ) ^ al * K) := by
      exact_mod_cast hc
    linarith

end Circ

end Graded
