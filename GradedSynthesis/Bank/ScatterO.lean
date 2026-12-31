import GradedSynthesis.Phys.CallRoute
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The O-form of the routing bound (the counts of Lemma 6.2)

`exists_router` and `Router.cost_route` give the routing scatter with exact counts for every `k`
with `30 R h ≤ 4^k` and `h ≤ 2^k`. This file states the lemma's O-form: for every fixed
`0 < δ < 1` there is a constant `C` such that for all `R ≥ 1` and `h ≤ R^{1-δ}` some routing data
satisfy Hall's condition for every set of at most `h` bank positions (`HallTo`) and have, for
every word length `q`,

* `cost_route ≤ C q R` Toffoli gates (forward circuit, and the reversed circuit, its inverse:
  `Router.cost_route_reverse`, `Router.route_reverse_apply`);
* at most `C R` switch settings and link enables (`SwI k ⊕ Fin R × Fin 3`, the indices of
  `RtW.sw` and `RtW.en`);
* at most `C R` temporary wires (`RtW.mid`, `RtW.sw`, `RtW.en`) and at most `C (q+1) R` wires in
  all (`RtW R h q k`, bank and sources included).

The route: `k = 0` if `h = 0`; for `h ≥ 1`, `k = ⌈log₄ (30 R h)⌉` (`Nat.clog`), so
`4^k < 120 R h ≤ 120 R^{2-δ}`, hence
`2^k ≤ 11 R^{1-δ/2}` and `k ≤ (20 + 4/δ) R^{δ/2}` (`Real.log_le_rpow_div`), and
`(k+1) 2^k ≤ 11 (21 + 4/δ) R`. This theorem is part (b) of the routing lemma of the
construction with a cubic amplification step (docs/CUBIC_CONSTRUCTION.md), whose proof takes the
same `k` and chain of bounds; part (a) is `exists_router` with the exact counts `cost_route`,
`cost_route_reverse` and `card_RtW`.
No threshold on `R` is needed. This file is not used by the endpoint
`Count.graded_uniform`, whose coded levels use the explicit form (`Count/Spec.lean`).
-/

namespace Graded

namespace Bank

open Circ

namespace Router

variable {R h q : ℕ} (rt : Router R h)

/-- The reversed routing circuit has the same Toffoli count `q (2 k 2^k + 3R)`. -/
theorem cost_route_reverse :
    ((rt.route : List (Gate (RtW R h q rt.k))).reverse.map Gate.cost).sum =
      q * (2 * (rt.k * 2 ^ rt.k) + 3 * R) := by
  rw [List.map_reverse, List.sum_reverse, cost_route]

/-- The reversed routing circuit inverts the routing circuit on every basis state. -/
theorem route_reverse_apply (z : Bits (RtW R h q rt.k)) :
    listFn (rt.route : List (Gate (RtW R h q rt.k))).reverse
      (listFn (rt.route : List (Gate (RtW R h q rt.k))) z) = z :=
  listFn_reverse_apply _ z

end Router

/-- The analytic core: for `0 < δ < 1` and `R ≥ 1`, `4^k ≤ 120 R h` and `h ≤ R^{1-δ}` give
`(k+1) 2^k ≤ 11 (21 + 4/δ) R`. -/
lemma succ_mul_two_pow_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (R h k : ℕ) (hR : 1 ≤ R)
    (hh : (h : ℝ) ≤ (R : ℝ) ^ (1 - δ)) (hk : 4 ^ k ≤ 120 * R * h) :
    ((k + 1) * 2 ^ k : ℝ) ≤ 11 * (21 + 4 / δ) * R := by
  have hr1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : (0 : ℝ) < R := by linarith
  set a := (R : ℝ) ^ (δ / 2) with ha_def
  set b := (R : ℝ) ^ (1 - δ / 2) with hb_def
  have hab : a * b = R := by
    rw [ha_def, hb_def, ← Real.rpow_add hr0]
    norm_num
  have hbb : b * b = R * (R : ℝ) ^ (1 - δ) := by
    rw [hb_def, ← Real.rpow_add hr0,
      show (1 - δ / 2) + (1 - δ / 2) = 1 + (1 - δ) by ring, Real.rpow_add hr0, Real.rpow_one]
  have ha1 : 1 ≤ a := Real.one_le_rpow hr1 (by linarith)
  have hb1 : 1 ≤ b := Real.one_le_rpow hr1 (by linarith)
  have hbr : b ≤ R := by
    calc b ≤ (R : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
      _ = R := Real.rpow_one _
  have h4 : ((2 : ℝ) ^ k) ^ 2 ≤ 120 * (b * b) := by
    have : ((4 ^ k : ℕ) : ℝ) ≤ ((120 * R * h : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at this
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
    rw [hbb]
    calc (4 : ℝ) ^ k ≤ 120 * R * h := this
      _ ≤ 120 * R * (R : ℝ) ^ (1 - δ) := by gcongr
      _ = 120 * (R * (R : ℝ) ^ (1 - δ)) := by ring
  have h2 : (2 : ℝ) ^ k ≤ 11 * b := by
    have hp : (0 : ℝ) ≤ 2 ^ k := by positivity
    nlinarith
  have hlog : (k : ℝ) * Real.log 2 ≤ 10 + 2 * a / δ := by
    rw [← Real.log_pow]
    have h11 : (2 : ℝ) ^ k ≤ 11 * R := h2.trans (by linarith)
    calc Real.log (2 ^ k) ≤ Real.log (11 * R) := Real.log_le_log (by positivity) h11
      _ = Real.log 11 + Real.log R := Real.log_mul (by norm_num) hr0.ne'
      _ ≤ 10 + a / (δ / 2) := by
        gcongr
        · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 11 by norm_num)
          linarith
        · exact Real.log_le_rpow_div hr0.le (by linarith)
      _ = 10 + 2 * a / δ := by field_simp
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hk1 : (k : ℝ) + 1 ≤ (21 + 4 / δ) * a := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hm : (k : ℝ) * (1 / 2) ≤ k * Real.log 2 := mul_le_mul_of_nonneg_left hl2.le hk0
    have e2 : 2 * (10 + 2 * a / δ) = 20 + 4 * a / δ := by ring
    have : (k : ℝ) ≤ 20 + 4 * a / δ := by linarith
    have e : (21 + 4 / δ) * a = 21 * a + 4 * a / δ := by ring
    rw [e]
    linarith
  calc ((k + 1) * 2 ^ k : ℝ) ≤ ((21 + 4 / δ) * a) * (11 * b) := by
        gcongr
    _ = 11 * (21 + 4 / δ) * (a * b) := by ring
    _ = 11 * (21 + 4 / δ) * R := by rw [hab]

/-- The wires of the routing gadget, by role. -/
def rtWEquiv (R h q k : ℕ) :
    RtW R h q k ≃ (Fin R × Fin q) ⊕ (Fin h × Fin q) ⊕ (Fin k → Bool) ⊕ SwI k ⊕ (Fin R × Fin 3) where
  toFun
    | .bank r b => .inl (r, b)
    | .src j b => .inr (.inl (j, b))
    | .mid p => .inr (.inr (.inl p))
    | .sw s => .inr (.inr (.inr (.inl s)))
    | .en r l => .inr (.inr (.inr (.inr (r, l))))
  invFun
    | .inl (r, b) => .bank r b
    | .inr (.inl (j, b)) => .src j b
    | .inr (.inr (.inl p)) => .mid p
    | .inr (.inr (.inr (.inl s))) => .sw s
    | .inr (.inr (.inr (.inr (r, l)))) => .en r l
  left_inv w := by cases w <;> rfl
  right_inv w := by rcases w with ⟨_, _⟩ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ <;> rfl

/-- The routing gadget has `R q + h q + 2^k + k 2^k + 3R` wires. -/
lemma card_RtW (R h q k : ℕ) :
    Fintype.card (RtW R h q k) = R * q + h * q + 2 ^ k + k * 2 ^ k + 3 * R := by
  rw [Fintype.card_congr (rtWEquiv R h q k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, card_SwI]
  ring

/-- **The routing bound, O-form** (the counts of Lemma 6.2): for fixed `0 < δ < 1` there is `C` such
that for all `R ≥ 1` and `h ≤ R^{1-δ}` some routing data `rt : Router R h` satisfy Hall's condition
up to `h`, so they serve every list of `h` distinct bank positions (`Router.asg_of_hall`; the
scatter then acts as `|x,a,z⟩ ↦ |x,a,z ⊕ S_xᵀ a⟩`: `Router.actsAs_route`,
`Router.routeFn_bank_of_set`), and use, for every word length `q`, at most `C q R` Toffoli gates, at
most `C R` switch settings and link enables, at most `C R` temporary wires and at most `C (q+1) R`
wires in all. -/
theorem exists_router_scatter {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℕ, ∀ R h : ℕ, 1 ≤ R → (h : ℝ) ≤ (R : ℝ) ^ (1 - δ) →
      ∃ rt : Router R h, HallTo h rt.nbr ∧
        (∀ q, ((rt.route (q := q)).map Gate.cost).sum ≤ C * (q * R)) ∧
        Fintype.card (SwI rt.k ⊕ Fin R × Fin 3) ≤ C * R ∧
        Fintype.card ((Fin rt.k → Bool) ⊕ SwI rt.k ⊕ Fin R × Fin 3) ≤ C * R ∧
        (∀ q, Fintype.card (RtW R h q rt.k) ≤ C * ((q + 1) * R)) := by
  set A := ⌈11 * (21 + 4 / δ)⌉₊ with hA_def
  have hA : 11 * (21 + 4 / δ) ≤ (A : ℝ) := Nat.le_ceil _
  have hA1 : 1 ≤ A := by
    have : (1 : ℝ) ≤ A := le_trans (by have := div_pos (by norm_num : (0:ℝ) < 4) hδ0; linarith) hA
    exact_mod_cast this
  refine ⟨2 * A + 5, fun R h hR hh => ?_⟩
  have hr1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hhR : h ≤ R := by
    have : (h : ℝ) ≤ R := hh.trans <| by
      calc (R : ℝ) ^ (1 - δ) ≤ (R : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
        _ = R := Real.rpow_one _
    exact_mod_cast this
  -- the routing data and the size bound `(k+1) 2^k ≤ A R`
  obtain ⟨rt, hall, hkey⟩ : ∃ rt : Router R h,
      HallTo h rt.nbr ∧ (rt.k + 1) * 2 ^ rt.k ≤ A * R := by
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · subst h0
      obtain ⟨rt, hrt, hn⟩ := exists_router R 0 0 (by simp) (by simp)
      refine ⟨rt, hn, ?_⟩
      rw [hrt]
      simpa using Nat.mul_le_mul hA1 hR
    · set k := Nat.clog 4 (30 * R * h) with hk_def
      have hk : 30 * R * h ≤ 4 ^ k := Nat.le_pow_clog (by norm_num) _
      have h4 : (4 : ℕ) ^ k = 2 ^ k * 2 ^ k := by
        rw [← mul_pow]
        norm_num
      have hh2 : h ≤ 2 ^ k := by
        have : h * h ≤ 2 ^ k * 2 ^ k := by
          rw [← h4]
          calc h * h ≤ 30 * R * h := Nat.mul_le_mul_right _ (by omega)
            _ ≤ 4 ^ k := hk
        exact Nat.mul_self_le_mul_self_iff.mp this
      have hlt : 4 ^ k.pred < 30 * R * h :=
        Nat.pow_pred_clog_lt_self (by norm_num) (by nlinarith)
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this] at hk
        nlinarith
      have h120 : 4 ^ k ≤ 120 * R * h := by
        have : 4 ^ k = 4 * 4 ^ k.pred := by
          conv_lhs => rw [← Nat.succ_pred_eq_of_pos hk1]
          rw [pow_succ']
        have e : 120 * R * h = 4 * (30 * R * h) := by ring
        rw [this, e]
        omega
      obtain ⟨rt, hrt, hn⟩ := exists_router R h k hk hh2
      refine ⟨rt, hn, ?_⟩
      rw [hrt]
      have hreal := succ_mul_two_pow_le hδ0 hδ1 R h k hR hh h120
      have : (((k + 1) * 2 ^ k : ℕ) : ℝ) ≤ ((A * R : ℕ) : ℝ) := by
        push_cast
        calc ((k : ℝ) + 1) * 2 ^ k ≤ 11 * (21 + 4 / δ) * R := hreal
          _ ≤ A * R := by gcongr
      exact_mod_cast this
  have hX : rt.k * 2 ^ rt.k + 2 ^ rt.k ≤ A * R := by
    rw [← Nat.succ_mul]
    exact hkey
  have hAR : A * R ≤ (2 * A + 5) * R := Nat.mul_le_mul_right _ (by omega)
  refine ⟨rt, hall, fun q => ?_, ?_, ?_, fun q => ?_⟩
  · rw [Router.cost_route]
    have : 2 * (rt.k * 2 ^ rt.k) + 3 * R ≤ (2 * A + 5) * R := by
      have e : (2 * A + 5) * R = 2 * (A * R) + 5 * R := by ring
      generalize 2 ^ rt.k = Y at hX ⊢
      omega
    calc q * (2 * (rt.k * 2 ^ rt.k) + 3 * R) ≤ q * ((2 * A + 5) * R) := Nat.mul_le_mul_left _ this
      _ = (2 * A + 5) * (q * R) := by ring
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_SwI]
    have e : (2 * A + 5) * R = 2 * (A * R) + 5 * R := by ring
    generalize 2 ^ rt.k = Y at hX ⊢
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool, card_SwI]
    have e : (2 * A + 5) * R = 2 * (A * R) + 5 * R := by ring
    generalize 2 ^ rt.k = Y at hX ⊢
    omega
  · rw [card_RtW]
    have : h * q ≤ R * q := Nat.mul_le_mul_right _ hhR
    have e : (2 * A + 5) * ((q + 1) * R) = 2 * (A * (q * R)) + 2 * (A * R) + 5 * (R * q) + 5 * R := by
      ring
    generalize 2 ^ rt.k = Y at hX ⊢
    omega

end Bank

end Graded
