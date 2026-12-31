import GradedSynthesis.Level.WSched
import GradedSynthesis.Bank.ScatterO
import GradedSynthesis.Bank.Graph
import GradedSynthesis.BankD.Mod
import GradedSynthesis.BankD.Search
import GradedSynthesis.BankD.Rate

/-!
# Banks and routers of one packed call (Lemma 6.2 and Appendix C.2)

A packed call selects one of `G = 2^g` groups, each needing `h` phases at once. Its public data
(`LevelData g h`) is a bank of `G` edge-disjoint induced matchings of `h` edges on `R` positions
per side (`Bank.IsBank`) and routing data (`Bank.Router R h`) that has passed the bank's tests
(`Bank.BatchW.Tests`).

* `elemData g h`: the elementary bank of Appendix C.2 (packing with disjoint bins, Eq. (C20)):
  `2^{⌈g/2⌉}` bins of `h` positions on each side, group `x` owning one pair of bins and
  joining corresponding positions (`isBank_elemBank`), so `R = 2^{⌈g/2⌉} h`, `R² ≤ 2 G h²`; the
  router of residues (`BankD.modRouter`), with `k 2^k ≤ 120 R h`.
* `SharpConsts`, `sc`: the constants of Lemma 6.2 for `θ = 1/1000` (Appendix C.2): above a
  threshold `Q₀`, every `G, h` with `ln (G/h) ≥ θ ln (G h)` has a bank with
  `Q ≤ R ≤ (1 + A Q^{-γ}) Q`, `Q = √(G h)`, and routing data with `k 2^k ≤ C R` (the router of its
  bins).
* `SharpHyp g h`: the hypotheses of Lemma 6.2; `levData g h` uses the bank of Lemma 6.2 when they
  hold and the elementary bank otherwise (`levData_cases`).
* `theta_cond`: an integer sufficient condition `1001 e ≤ 999 g`, `h ≤ 2^e` for the hypothesis
  `ln (G/h) ≥ θ ln (G h)`.
* `sharp_side`: `R ≤ (1 + A Q^{-γ}) Q` and `Q ≥ 2^u` give `u R² ≤ (u + c) Q²` with
  `c = 2c₁ + c₁²`, `c₁ = 2A/γ`.
-/

namespace Graded.Level.Pub

open Bank

/-- **The public data of one packed call** selecting one of `2^g` groups of `h` phases: a bank on
`R` positions per side (Lemma 6.2) and routing data that has passed the bank's tests. -/
structure LevelData (g h : ℕ) where
  /-- The number of positions on each side of the bank. -/
  R : ℕ
  /-- Group `x` places its phase `t` at the edge `m x t`. -/
  m : Fin (2 ^ g) → Fin h → Fin R × Fin R
  hm : IsBank m
  /-- The routing data of Lemma 6.2. -/
  rt : Router R h
  hrt : BatchW.Tests m rt

/-! ### The elementary bank -/

/-- `⌈g/2⌉`: the elementary bank has `2^{⌈g/2⌉}` bins on each side. -/
def binE (g : ℕ) : ℕ := (g + 1) / 2

lemma two_pow_le_bins (g : ℕ) : 2 ^ g ≤ 2 ^ binE g * 2 ^ binE g := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by unfold binE; omega)

lemma bins_sq_le (g : ℕ) : 2 ^ binE g * 2 ^ binE g ≤ 2 * 2 ^ g := by
  rw [← pow_add, ← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (by unfold binE; omega)

/-- The pair of bins of group `x`. -/
def binOf (g : ℕ) (x : Fin (2 ^ g)) : Fin (2 ^ binE g) × Fin (2 ^ binE g) :=
  finProdFinEquiv.symm (Fin.castLE (two_pow_le_bins g) x)

lemma binOf_injective (g : ℕ) : Function.Injective (binOf g) := by
  intro x y hxy
  exact Fin.castLE_injective _ (finProdFinEquiv.symm.injective hxy)

/-- **The elementary bank** (Eq. (C20)): group `x` joins position `t` of its left bin to
position `t` of its right bin. -/
def elemBank (g h : ℕ) : Fin (2 ^ g) → Fin h → Fin (2 ^ binE g * h) × Fin (2 ^ binE g * h) :=
  fun x t => (finProdFinEquiv ((binOf g x).1, t), finProdFinEquiv ((binOf g x).2, t))

/-- The elementary bank consists of edge-disjoint induced matchings: no other group uses the pair
of bins of a group, and a cross pair joins different positions within the bins. -/
theorem isBank_elemBank (g h : ℕ) : IsBank (elemBank g h) where
  left_inj x := fun t t' e => by
    have := finProdFinEquiv.injective e
    simp only [Prod.mk.injEq] at this
    exact this.2
  right_inj x := fun t t' e => by
    have := finProdFinEquiv.injective e
    simp only [Prod.mk.injEq] at this
    exact this.2
  disjoint x k x' k' e := by
    simp only [elemBank, Prod.mk.injEq] at e
    have a1 := finProdFinEquiv.injective e.1
    have a2 := finProdFinEquiv.injective e.2
    simp only [Prod.mk.injEq] at a1 a2
    exact binOf_injective g (Prod.ext a1.1 a2.1)
  induced x k k' x' k'' hne e := by
    simp only [elemBank, Prod.mk.injEq] at e
    have a1 := finProdFinEquiv.injective e.1
    have a2 := finProdFinEquiv.injective e.2
    simp only [Prod.mk.injEq] at a1 a2
    exact hne (a1.2.symm.trans a2.2)

/-- **Routing data for `R ≥ h` positions**, serving every set of at most `h` positions
(`HallTo`), with `k = ⌈log₄ (30 R h)⌉`, so that `k 2^k ≤ 120 R h`. -/
lemma exists_router_le (R h : ℕ) (hR : h ≤ R) :
    ∃ rt : Router R h, HallTo h rt.nbr ∧ rt.k * 2 ^ rt.k ≤ 120 * R * h := by
  set k := Nat.clog 4 (30 * R * h) with hkdef
  have hk : 30 * R * h ≤ 4 ^ k := Nat.le_pow_clog (by norm_num) _
  have h4 : (4 : ℕ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have hh : h ≤ 2 ^ k := by
    have : h * h ≤ 2 ^ k * 2 ^ k := by
      rw [← h4]
      calc h * h ≤ 30 * R * h := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 4 ^ k := hk
    exact Nat.mul_self_le_mul_self_iff.mp this
  obtain ⟨rt, hrt, hn⟩ := exists_router R h k hk hh
  refine ⟨rt, hn, ?_⟩
  rw [hrt]
  have hk2 : k * 2 ^ k ≤ 4 ^ k := by
    rw [h4]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [h0]
    simp
  · have h1 : 1 < 30 * R * h := by
      by_contra hc
      have : k = 0 := Nat.clog_of_right_le_one (not_lt.mp hc) 4
      omega
    have hlt : 4 ^ k.pred < 30 * R * h := Nat.pow_pred_clog_lt_self (by norm_num) h1
    have e : 4 ^ k = 4 * 4 ^ k.pred := by
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos hpos]
      rw [pow_succ']
    have e2 : 120 * R * h = 4 * (30 * R * h) := by ring
    omega

lemma le_bins_mul (g h : ℕ) : h ≤ 2 ^ binE g * h := Nat.le_mul_of_pos_left _ (by positivity)

/-- The tiles of a group of the elementary bank have distinct residues modulo `h` on both sides:
tile `t` sits at position `t` of its bins. -/
lemma elemBank_mod (g h : ℕ) (x : Fin (2 ^ g)) :
    Function.Injective (fun t => ((elemBank g h x t).1 : ℕ) % h) ∧
      Function.Injective (fun t => ((elemBank g h x t).2 : ℕ) % h) := by
  have key : ∀ (a : Fin (2 ^ binE g)) (t : Fin h), ((finProdFinEquiv (a, t) : Fin _) : ℕ) % h = t := by
    intro a t
    rw [finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.2]
  refine ⟨fun t t' e => ?_, fun t t' e => ?_⟩
  · simp only [elemBank, key] at e
    exact Fin.ext e
  · simp only [elemBank, key] at e
    exact Fin.ext e

/-- **The elementary data**: the elementary bank with the router of residues (every tile is routed
through the intermediate position of its index `t`). -/
def elemData (g h : ℕ) : LevelData g h where
  R := 2 ^ binE g * h
  m := elemBank g h
  hm := isBank_elemBank g h
  rt := BankD.modRouter (2 ^ binE g * h) h
  hrt := BankD.tests_modRouter _ (elemBank_mod g h)

lemma elemData_R (g h : ℕ) : (elemData g h).R = 2 ^ binE g * h := rfl

lemma elemData_rt (g h : ℕ) :
    (elemData g h).rt.k * 2 ^ (elemData g h).rt.k ≤ 120 * (elemData g h).R * h :=
  BankD.modRouter_cost _ h (le_bins_mul g h)

/-- `R² ≤ 2 G h²` for the elementary bank. -/
lemma elemData_R_sq (g h : ℕ) : (elemData g h).R ^ 2 ≤ 2 * h * (2 ^ g * h) := by
  rw [elemData_R]
  have := bins_sq_le g
  calc (2 ^ binE g * h) ^ 2 = 2 ^ binE g * 2 ^ binE g * (h * h) := by ring
    _ ≤ 2 * 2 ^ g * (h * h) := Nat.mul_le_mul_right _ this
    _ = 2 * h * (2 ^ g * h) := by ring

/-! ### The bank of Lemma 6.2 -/

/-- `θ = 1/1000` (Appendix C.2). -/
noncomputable def θp : ℝ := 1 / 1000

/-- **The constants of Lemma 6.2 for `θ = 1/1000`.** Above the threshold `Q₀`, for every `G = 2^g`
and `h ≥ 1` with `ln (G/h) ≥ θ ln (G h)`, the deterministic search `BankD.searchBank q G h` returns
a bank of size `Q ≤ R ≤ (1 + A Q^{-γ}) Q`, `Q = √(G h)`, with `h ≤ R`; its router has
`k 2^k ≤ C R` (`C = 1`, `BankD.binRouter_cost`). -/
structure SharpConsts where
  q : ℕ
  Q₀ : ℝ
  γ : ℝ
  A : ℝ
  C : ℕ
  hγ : 0 < γ
  hA : 0 < A
  hC : C = 1
  found : ∀ g h : ℕ, 0 < h → Q₀ ≤ Real.sqrt ((2 : ℝ) ^ g * h) →
    θp * Real.log ((2 : ℝ) ^ g * h) ≤ Real.log ((2 : ℝ) ^ g / h) →
    ∃ x, BankD.searchBank q (2 ^ g) h = some x ∧ Real.sqrt ((2 : ℝ) ^ g * h) ≤ x.1 ∧
      (x.1 : ℝ) ≤ (1 + A * Real.sqrt ((2 : ℝ) ^ g * h) ^ (-γ)) * Real.sqrt ((2 : ℝ) ^ g * h) ∧
      h ≤ x.1

/-- `ln (G/h) ≥ θ ln (G h)` gives `h ≤ Q^{1-θ}` with `Q = √(G h)`. -/
lemma le_rpow_of_theta {M h : ℝ} (hM : 0 < M) (hh : 0 < h)
    (hθ : θp * Real.log (M * h) ≤ Real.log (M / h)) :
    h ≤ Real.sqrt (M * h) ^ (1 - θp) := by
  have hQ : 0 < Real.sqrt (M * h) := Real.sqrt_pos.2 (by positivity)
  rw [Real.log_mul hM.ne' hh.ne', Real.log_div hM.ne' hh.ne'] at hθ
  rw [Real.rpow_def_of_pos hQ, Real.log_sqrt (by positivity), Real.log_mul hM.ne' hh.ne']
  calc h = Real.exp (Real.log h) := (Real.exp_log hh).symm
    _ ≤ Real.exp ((Real.log M + Real.log h) / 2 * (1 - θp)) := by
        apply Real.exp_le_exp.2
        unfold θp at hθ ⊢
        nlinarith

theorem sharpConsts_nonempty : Nonempty SharpConsts := by
  obtain ⟨q, Q₀, γ, A, _hq, hγ, hA, H⟩ :=
    BankD.params_sharp_log θp (by norm_num [θp]) (by norm_num [θp])
  -- raise the threshold so that `A Q^{-γ} ≤ 1`
  refine ⟨⟨q, max Q₀ (max 1 (A ^ (1 / γ))), γ, A, 1, hγ, hA, rfl, fun g h hh hQ hθ => ?_⟩⟩
  have hM : 0 < 2 ^ g := by positivity
  have hcast : ((2 ^ g : ℕ) : ℝ) = (2 : ℝ) ^ g := by push_cast; ring
  set Q := Real.sqrt ((2 : ℝ) ^ g * h) with hQdef
  have hQ1 : 1 ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ
  have hQA : A ^ (1 / γ) ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQ
  obtain ⟨d, R, T, hd1, hdD, hT0, hTq, -, hR1, hR2, -, hH1, hH2⟩ :=
    H (2 ^ g) h hM hh (by rw [hcast]; exact le_trans (le_max_left _ _) hQ) (by rw [hcast]; exact hθ)
  rw [hcast, ← hQdef] at hR1 hR2
  have hQpos : 0 < Q := by linarith
  -- `A Q^{-γ} ≤ 1`
  have hAQ : A * Q ^ (-γ) ≤ 1 := by
    have h1 : A ≤ Q ^ γ := by
      calc A = (A ^ (1 / γ)) ^ γ := by
            rw [← Real.rpow_mul hA.le, one_div, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
        _ ≤ Q ^ γ := Real.rpow_le_rpow (by positivity) hQA hγ.le
    rw [Real.rpow_neg hQpos.le]
    rw [mul_inv_le_iff₀ (by positivity)]
    linarith
  -- the parameters lie in the searched ranges
  have hcs1 : BankD.ceilSqrt (2 ^ g * h) ≤ R := by
    apply BankD.ceilSqrt_le_of
    have h2 : Real.sqrt (((2 ^ g * h : ℕ) : ℝ)) = Q := by rw [hQdef]; push_cast; ring_nf
    rw [h2]
    exact hR1
  have hcs2 : R ≤ 2 * BankD.ceilSqrt (2 ^ g * h) := by
    have h1 := BankD.le_ceilSqrt (2 ^ g * h)
    have h2 : Real.sqrt (((2 ^ g * h : ℕ) : ℝ)) = Q := by rw [hQdef]; push_cast; ring_nf
    rw [h2] at h1
    have h3 : (R : ℝ) ≤ 2 * Q := by nlinarith
    have : (R : ℝ) ≤ 2 * (BankD.ceilSqrt (2 ^ g * h) : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨x, hx, hxR⟩ := BankD.searchBank_le hh hd1 hdD hT0 hTq hcs1 hcs2 hH1 hH2
  have hxlo := (BankD.searchBank_spec hx).2.2.1
  have hQx : Q ≤ x.1 := by
    have h1 := BankD.le_ceilSqrt (2 ^ g * h)
    have h2 : Real.sqrt (((2 ^ g * h : ℕ) : ℝ)) = Q := by rw [hQdef]; push_cast; ring_nf
    rw [h2] at h1
    exact h1.trans (by exact_mod_cast hxlo)
  refine ⟨x, hx, hQx, le_trans (by exact_mod_cast hxR) hR2, ?_⟩
  -- `h ≤ Q^{1-θ} ≤ Q ≤ R`
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hθQ := le_rpow_of_theta (by positivity : (0 : ℝ) < 2 ^ g) hhr hθ
  have hQθ : Q ^ (1 - θp) ≤ Q := by
    calc Q ^ (1 - θp) ≤ Q ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num [θp])
      _ = Q := Real.rpow_one Q
  exact_mod_cast hθQ.trans (hQθ.trans hQx)

/-- The constants of Lemma 6.2 for `θ = 1/1000`, fixed once and for all. -/
noncomputable def sc : SharpConsts := Classical.choice sharpConsts_nonempty

/-- **The hypotheses of Lemma 6.2** for `2^g` groups of `h` phases: `Q = √(2^g h) ≥ Q₀` and
`ln (2^g/h) ≥ θ ln (2^g h)`, i.e. `h ≤ Q^{1-θ}`. -/
def SharpHyp (g h : ℕ) : Prop :=
  0 < h ∧ sc.Q₀ ≤ Real.sqrt ((2 : ℝ) ^ g * h) ∧
    θp * Real.log ((2 : ℝ) ^ g * h) ≤ Real.log ((2 : ℝ) ^ g / h)

/-- The bank found by the deterministic search under the hypotheses of Lemma 6.2. -/
noncomputable def sharpBank {g h : ℕ} (hs : SharpHyp g h) : Σ R, Fin (2 ^ g) → Fin h → Fin R × Fin R :=
  (BankD.searchBank sc.q (2 ^ g) h).get (by
    obtain ⟨x, hx, -⟩ := sc.found g h hs.1 hs.2.1 hs.2.2
    rw [hx]; rfl)

lemma sharpBank_eq {g h : ℕ} (hs : SharpHyp g h) :
    BankD.searchBank sc.q (2 ^ g) h = some (sharpBank hs) := by
  unfold sharpBank
  exact (Option.some_get _).symm

/-- **The data of Lemma 6.2** under its hypotheses: the bank found by the deterministic search
(`BankD.searchBank`) and the router of its bins (`BankD.binRouter`). -/
noncomputable def sharpData {g h : ℕ} (hs : SharpHyp g h) : LevelData g h where
  R := (sharpBank hs).1
  m := (sharpBank hs).2
  hm := (BankD.searchBank_spec (sharpBank_eq hs)).1
  rt := BankD.binRouter _ h (BankD.h_le_binsOf (BankD.searchBank_spec (sharpBank_eq hs)).1
    (BankD.searchBank_spec (sharpBank_eq hs)).2.1 (by positivity))
  hrt := BankD.tests_binRouter _ (BankD.searchBank_spec (sharpBank_eq hs)).1
    (BankD.searchBank_spec (sharpBank_eq hs)).2.1

lemma sharpData_spec {g h : ℕ} (hs : SharpHyp g h) :
    Real.sqrt ((2 : ℝ) ^ g * h) ≤ (sharpData hs).R ∧
      ((sharpData hs).R : ℝ) ≤
        (1 + sc.A * Real.sqrt ((2 : ℝ) ^ g * h) ^ (-sc.γ)) * Real.sqrt ((2 : ℝ) ^ g * h) ∧
      h ≤ (sharpData hs).R ∧ (sharpData hs).rt.k * 2 ^ (sharpData hs).rt.k ≤ sc.C * (sharpData hs).R := by
  obtain ⟨x, hx, h1, h2, h3⟩ := sc.found g h hs.1 hs.2.1 hs.2.2
  have e : sharpBank hs = x := Option.some_injective _ ((sharpBank_eq hs).symm.trans hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Real.sqrt _ ≤ ((sharpBank hs).1 : ℝ); rw [e]; exact h1
  · show ((sharpBank hs).1 : ℝ) ≤ _; rw [e]; exact h2
  · show h ≤ (sharpBank hs).1; rw [e]; exact h3
  · rw [sc.hC, one_mul]
    exact BankD.binRouter_cost _ h _

open Classical in
/-- **The data of a packed call**: the bank of Lemma 6.2 when its hypotheses hold, the elementary
bank otherwise (Appendix C.2). -/
noncomputable def levData (g h : ℕ) : LevelData g h :=
  if hs : SharpHyp g h then sharpData hs else elemData g h

/-- The two cases of `levData`. -/
lemma levData_cases (g h : ℕ) :
    (SharpHyp g h ∧ Real.sqrt ((2 : ℝ) ^ g * h) ≤ (levData g h).R ∧
      ((levData g h).R : ℝ) ≤
        (1 + sc.A * Real.sqrt ((2 : ℝ) ^ g * h) ^ (-sc.γ)) * Real.sqrt ((2 : ℝ) ^ g * h) ∧
      h ≤ (levData g h).R ∧ (levData g h).rt.k * 2 ^ (levData g h).rt.k ≤ sc.C * (levData g h).R) ∨
    (¬ SharpHyp g h ∧ (levData g h).R = 2 ^ binE g * h ∧
      (levData g h).rt.k * 2 ^ (levData g h).rt.k ≤ 120 * (levData g h).R * h) := by
  by_cases hs : SharpHyp g h
  · left
    have e : levData g h = sharpData hs := dif_pos hs
    rw [e]
    exact ⟨hs, sharpData_spec hs⟩
  · right
    have e : levData g h = elemData g h := dif_neg hs
    rw [e]
    exact ⟨hs, elemData_R g h, elemData_rt g h⟩

/-- Every bank has at least `h` positions on each side. -/
lemma le_levData_R (g h : ℕ) : h ≤ (levData g h).R := by
  rcases levData_cases g h with ⟨-, -, -, h1, -⟩ | ⟨-, h1, -⟩
  · exact h1
  · rw [h1]; exact le_bins_mul g h

/-! ### Real-analytic estimates for the bank of Lemma 6.2 -/

/-- **An integer sufficient condition for `ln (G/h) ≥ θ ln (G h)`**: `h ≤ 2^e` and
`1001 e ≤ 999 g`. -/
lemma theta_cond {g e h : ℕ} (hh : 0 < h) (he : h ≤ 2 ^ e) (hge : 1001 * e ≤ 999 * g) :
    θp * Real.log ((2 : ℝ) ^ g * h) ≤ Real.log ((2 : ℝ) ^ g / h) := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlh : Real.log h ≤ e * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log hhr (by exact_mod_cast he)
  have hlh0 : 0 ≤ Real.log h := Real.log_nonneg (by exact_mod_cast hh)
  rw [Real.log_mul (by positivity) hhr.ne', Real.log_div (by positivity) hhr.ne', Real.log_pow]
  have hge' : (1001 : ℝ) * e ≤ 999 * g := by exact_mod_cast hge
  have hm := mul_le_mul_of_nonneg_right hge' hl2.le
  unfold θp
  nlinarith

/-- **The side of the bank of Lemma 6.2 in terms of the split**: if `Q ≥ 2^u` and
`R ≤ (1 + A Q^{-γ}) Q`, then `u R² ≤ (u + c) Q²` with `c = 2c₁ + c₁²`, `c₁ = 2A/γ`. -/
lemma sharp_side {u : ℕ} (hu : 1 ≤ u) {A γ Q R : ℝ} (hA : 0 < A) (hγ : 0 < γ)
    (hQu : (2 : ℝ) ^ u ≤ Q) (hR0 : 0 ≤ R) (hR : R ≤ (1 + A * Q ^ (-γ)) * Q) :
    (u : ℝ) * R ^ 2 ≤ (u + (2 * (2 * A / γ) + (2 * A / γ) ^ 2)) * Q ^ 2 := by
  have hur : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQu
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogQ : (u : ℝ) / 2 ≤ Real.log Q := by
    have h1 : Real.log ((2 : ℝ) ^ u) ≤ Real.log Q := Real.log_le_log (by positivity) hQu
    rw [Real.log_pow] at h1
    nlinarith
  set c₁ := 2 * A / γ with hc₁
  have hc₁pos : 0 < c₁ := by positivity
  -- `A Q^{-γ} ≤ c₁ / u`
  have hx : 0 < γ * Real.log Q := by
    have : 0 < Real.log Q := lt_of_lt_of_le (by positivity) hlogQ
    positivity
  have hrp : Q ^ (-γ) = Real.exp (-(γ * Real.log Q)) := by
    rw [Real.rpow_def_of_pos hQpos]
    ring_nf
  have hexp : Real.exp (-(γ * Real.log Q)) * (γ * Real.log Q) ≤ 1 := by
    have h1 := Real.add_one_le_exp (γ * Real.log Q)
    have h2 : Real.exp (-(γ * Real.log Q)) * Real.exp (γ * Real.log Q) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos (-(γ * Real.log Q))
    nlinarith
  have hAQ : A * Q ^ (-γ) ≤ c₁ / u := by
    rw [hrp, hc₁, le_div_iff₀ (by positivity)]
    have h4 : γ * ((u : ℝ) / 2) ≤ γ * Real.log Q := mul_le_mul_of_nonneg_left hlogQ hγ.le
    have h5 : Real.exp (-(γ * Real.log Q)) * (γ * ((u : ℝ) / 2)) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le) hexp
    have e : 2 * A / γ = A * (2 / γ) := by ring
    rw [e]
    have e2 : A * Real.exp (-(γ * Real.log Q)) * u =
        A * (2 / γ) * (Real.exp (-(γ * Real.log Q)) * (γ * ((u : ℝ) / 2))) := by
      field_simp
    rw [e2]
    have hA2 : 0 ≤ A * (2 / γ) := by positivity
    calc A * (2 / γ) * (Real.exp (-(γ * Real.log Q)) * (γ * ((u : ℝ) / 2)))
        ≤ A * (2 / γ) * 1 := mul_le_mul_of_nonneg_left h5 hA2
      _ = A * (2 / γ) := mul_one _
  have hR' : R ≤ (1 + c₁ / u) * Q := by
    calc R ≤ (1 + A * Q ^ (-γ)) * Q := hR
      _ ≤ (1 + c₁ / u) * Q := by gcongr
  have hR2 : R ^ 2 ≤ (1 + c₁ / u) ^ 2 * Q ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hR0 hR' 2
  have hupos : (0 : ℝ) < u := by linarith
  have key : (u : ℝ) * (1 + c₁ / u) ^ 2 ≤ u + (2 * c₁ + c₁ ^ 2) := by
    have e : (u : ℝ) * (1 + c₁ / u) ^ 2 = u + 2 * c₁ + c₁ ^ 2 / u := by field_simp; ring
    rw [e]
    have : c₁ ^ 2 / u ≤ c₁ ^ 2 := div_le_self (by positivity) hur
    linarith
  calc (u : ℝ) * R ^ 2 ≤ u * ((1 + c₁ / u) ^ 2 * Q ^ 2) := mul_le_mul_of_nonneg_left hR2 hupos.le
    _ = (u * (1 + c₁ / u) ^ 2) * Q ^ 2 := by ring
    _ ≤ (u + (2 * c₁ + c₁ ^ 2)) * Q ^ 2 := mul_le_mul_of_nonneg_right key (by positivity)

end Graded.Level.Pub
