import GradedSynthesis.Level.WBank

/-!
# The banks and routers of every level of the schedule (Section 7.3, Lemma 7.2)

For `l ≥ 4095` and a depth `j < k`, one call selects one of `G_j = 2^{g_j}` groups of
`h_j = (q_j² + 2q_j) H_{j+1}` phases (Eq. (188)). Its public data is `lev l j = levData g_j h_j`:
the bank of Lemma 6.2 (with `θ = 1/1000`) when that lemma's hypotheses hold, and the elementary
bank otherwise; `RR l j = R_j` is the bank side. The root (`levRoot l`) has a single group of
`3 H_0` phases and uses the elementary bank, so `R_root = 3 H_0` (`RRroot_eq`).

* `two_pow_le_Gh`: `D_j² ≤ G_j h_j`, so `Q_j = √(G_j h_j) ≥ D_j`.
* `hv_le`: `h_j ≤ 2^{e_j + f_{j+1} + 2}`.
* `sharpHyp_of_large`: the hypotheses of Lemma 6.2 hold once `u_j ≥ U₀` (an absolute threshold):
  `ln (G_j/h_j) ≥ θ ln (G_j h_j)` by the integer gap `Depth.group_gap_clog` of Eqs. (C16)–(C17).
  Thus only bounded `u_j` can require the elementary bank, and then `h_j ≤ hmax` (`hv_le_hmax`),
  an absolute constant (failure is possible only for bounded `u_j`, Appendix C.2).
* `RR_sq_le`: **the bank side estimate** `u_j R_j² ≤ (u_j + C_side) G_j h_j` at every depth
  `j < k`, i.e. `R_j² ≤ (1 + C_side/u_j) G_j h_j`; this is the factor `1 + O(2^{-γ' u_j})` of
  Eq. (197) in the weaker form `1 + O(1/u_j)`, which suffices because the `u_j` grow
  geometrically.
* `rt_le`: the routing data have `k 2^k ≤ C_rt R_j` (`O(R)` switches and settings).
* `hv_le_RR`: `h_j ≤ R_j`.
* `rtRoot_le`, `RRroot_eq`: the same for the root.
-/

namespace Graded.Level.Pub

open Depth Bank

variable {l : ℕ}

/-- **The public data of a call at depth `j < k`**: the bank of `G_j = 2^{g_j}` groups of `h_j`
phases and its routing data (Lemma 7.2). -/
noncomputable def lev (l j : ℕ) : LevelData (ge l j) (hv l j) := levData (ge l j) (hv l j)

/-- The bank side `R_j` at depth `j < k`. -/
noncomputable def RR (l j : ℕ) : ℕ := (lev l j).R

/-- **The public data of the root**: one group (`q = 1`) of `3 H_0` phases, elementary bank. -/
noncomputable def levRoot (l : ℕ) : LevelData 0 (hroot l) := elemData 0 (hroot l)

/-- The bank side of the root. -/
noncomputable def RRroot (l : ℕ) : ℕ := (levRoot l).R

lemma RRroot_eq (l : ℕ) : RRroot l = hroot l := by
  simp [RRroot, levRoot, elemData_R, binE]

lemma hv_le_RR (l j : ℕ) : hv l j ≤ RR l j := le_levData_R _ _

lemma RR_pos (l j : ℕ) : 0 < RR l j := lt_of_lt_of_le (hv_pos l j) (hv_le_RR l j)

/-- `u_j ≤ u_{j+1}` and hence `f_j ≤ f_{j+1}` for `j < k`. -/
lemma fc_le_succ (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) : fc l j ≤ fc l (j + 1) :=
  ff_mono (by have := (ratios hl).lo j hj; omega)

/-- `D_j² ≤ G_j h_j`. -/
lemma two_pow_le_Gh (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) :
    2 ^ (2 * uu l j) ≤ 2 ^ ge l j * hv l j := by
  have h1 := le_HH l (j + 1)
  have h2 := ge_add_ee hl hj.le
  have h3 := fc_add_ae hl hj.le
  have h4 := fc_le_succ hl hj
  rw [hv_eq]
  calc 2 ^ (2 * uu l j) ≤ 2 ^ (ge l j + (fc l (j + 1) + ee l j)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ ge l j * (2 ^ fc l (j + 1) * (qq l j * qq l j)) := by
        rw [qq_mul_qq, pow_add, pow_add]
    _ ≤ 2 ^ ge l j * (HH l (j + 1) * (qq l j * qq l j + (qq l j + qq l j))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 (Nat.le_add_right _ _))

/-- `h_j ≤ 2^{e_j + f_{j+1} + 2}`. -/
lemma hv_le (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) :
    hv l j ≤ 2 ^ (ee l j + fc l (j + 1) + 2) := by
  have h1 := HH_le l (j + 1)
  have hq := two_le_qq hl hj.le
  have h2 : qq l j + qq l j ≤ qq l j * qq l j := by nlinarith
  rw [hv_eq]
  calc HH l (j + 1) * (qq l j * qq l j + (qq l j + qq l j))
      ≤ (2 * 2 ^ fc l (j + 1)) * (2 * (qq l j * qq l j)) := Nat.mul_le_mul h1 (by omega)
    _ = 2 ^ (ee l j + fc l (j + 1) + 2) := by
        rw [qq_mul_qq, pow_add, pow_add]
        ring

/-! ### Large splits satisfy the hypotheses of Lemma 6.2 -/

/-- The threshold on `u_j` above which Lemma 6.2 applies (`sharpHyp_of_large`). -/
noncomputable def U₀ : ℕ := max 65536 ⌈sc.Q₀⌉₊

/-- **The hypotheses of Lemma 6.2 hold for every split with `u_j ≥ U₀`**: `Q_j ≥ D_j ≥ Q₀`, and
`ln (G_j/h_j) ≥ θ ln (G_j h_j)` by the gap of Eqs. (C16)–(C17) (`Depth.group_gap_clog`). -/
theorem sharpHyp_of_large (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) (hu : U₀ ≤ uu l j) :
    SharpHyp (ge l j) (hv l j) := by
  have hU1 : 65536 ≤ uu l j := le_trans (le_max_left _ _) hu
  have hU2 : ⌈sc.Q₀⌉₊ ≤ uu l j := le_trans (le_max_right _ _) hu
  refine ⟨hv_pos l j, ?_, ?_⟩
  · have h1 : ((2 ^ (2 * uu l j) : ℕ) : ℝ) ≤ ((2 ^ ge l j * hv l j : ℕ) : ℝ) := by
      exact_mod_cast two_pow_le_Gh hl hj
    push_cast at h1
    have h2 : Real.sqrt ((2 : ℝ) ^ (2 * uu l j)) = (2 : ℝ) ^ uu l j := by
      rw [pow_mul', Real.sqrt_sq (by positivity)]
    have h3 : (2 : ℝ) ^ uu l j ≤ Real.sqrt ((2 : ℝ) ^ ge l j * hv l j) := by
      rw [← h2]
      exact Real.sqrt_le_sqrt h1
    have h4 : sc.Q₀ ≤ (uu l j : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hU2)
    have h5 : (uu l j : ℝ) ≤ (2 : ℝ) ^ uu l j := by
      exact_mod_cast (Nat.lt_two_pow_self (n := uu l j)).le
    linarith
  · have hgap := group_gap_clog hU1 ((ratios hl).hi j hj)
    have hge : 1001 * (ee l j + fc l (j + 1) + 2) ≤ 999 * ge l j := by
      have := hgap.2
      unfold ge ae ee ce fc
      omega
    exact theta_cond (hv_pos l j) (hv_le hl hj) hge

lemma small_of_not_sharp (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l)
    (hs : ¬ SharpHyp (ge l j) (hv l j)) : uu l j < U₀ := by
  by_contra h
  exact hs (sharpHyp_of_large hl hj (not_lt.mp h))

/-- The bound on `h_j` for splits below the threshold. -/
noncomputable def hmax : ℕ := 4 * 2 ^ (5 * U₀)

/-- **Below the threshold, `h_j` is bounded by an absolute constant**: `f_{j+1} ≤ u_{j+1} ≤ 3 u_j`
and `e_j ≤ 2 u_j`. -/
lemma hv_le_hmax (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) (hu : uu l j < U₀) : hv l j ≤ hmax := by
  have h1 := hv_le hl hj
  have h2 := ee_le_ae hl hj.le
  have h3 := fc_le hl (j := j + 1) (by omega)
  have h4 := (ratios hl).hi j hj
  have h5 : ae l j ≤ 2 * uu l j := by unfold ae; omega
  have h6 : ee l j + fc l (j + 1) + 2 ≤ 5 * U₀ + 2 := by omega
  calc hv l j ≤ 2 ^ (ee l j + fc l (j + 1) + 2) := h1
    _ ≤ 2 ^ (5 * U₀ + 2) := Nat.pow_le_pow_right (by norm_num) h6
    _ = hmax := by unfold hmax; rw [pow_add]; ring

/-! ### The bank side and the routing data -/

/-- The constant of the bank side estimate: `2c₁ + c₁²` with `c₁ = 2A/γ` from Lemma 6.2, plus
`2 U₀ hmax` for the elementary banks. -/
noncomputable def Cside : ℕ :=
  ⌈2 * (2 * sc.A / sc.γ) + (2 * sc.A / sc.γ) ^ 2⌉₊ + 2 * U₀ * hmax

/-- **The bank side estimate** (Eq. (197)): `u_j R_j² ≤ (u_j + C_side) G_j h_j` for every depth
`j < k`, i.e. `R_j² ≤ (1 + C_side/u_j) G_j h_j`. -/
theorem RR_sq_le (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) :
    uu l j * RR l j ^ 2 ≤ (uu l j + Cside) * (2 ^ ge l j * hv l j) := by
  have hu36 := u_ge hl hj.le
  unfold RR lev
  rcases levData_cases (ge l j) (hv l j) with ⟨-, hR1, hR2, -, -⟩ | ⟨hs, hR, -⟩
  · -- the bank of Lemma 6.2
    set R := (levData (ge l j) (hv l j)).R
    have h1 : ((2 ^ (2 * uu l j) : ℕ) : ℝ) ≤ ((2 ^ ge l j * hv l j : ℕ) : ℝ) := by
      exact_mod_cast two_pow_le_Gh hl hj
    push_cast at h1
    have hQu : (2 : ℝ) ^ uu l j ≤ Real.sqrt ((2 : ℝ) ^ ge l j * hv l j) := by
      have h2 : Real.sqrt ((2 : ℝ) ^ (2 * uu l j)) = (2 : ℝ) ^ uu l j := by
        rw [pow_mul', Real.sqrt_sq (by positivity)]
      rw [← h2]
      exact Real.sqrt_le_sqrt h1
    have key := sharp_side (u := uu l j) (by omega) sc.hA sc.hγ hQu (Nat.cast_nonneg R) hR2
    rw [Real.sq_sqrt (by positivity)] at key
    set c := 2 * (2 * sc.A / sc.γ) + (2 * sc.A / sc.γ) ^ 2
    have hc : c ≤ (Cside : ℝ) := by
      unfold Cside
      push_cast
      have := Nat.le_ceil c
      have : (0 : ℝ) ≤ 2 * U₀ * hmax := by positivity
      linarith
    have hfin : ((uu l j * R ^ 2 : ℕ) : ℝ) ≤ (((uu l j + Cside) * (2 ^ ge l j * hv l j) : ℕ) : ℝ) := by
      push_cast
      calc (uu l j : ℝ) * (R : ℝ) ^ 2 ≤ (uu l j + c) * ((2 : ℝ) ^ ge l j * hv l j) := key
        _ ≤ (uu l j + Cside) * ((2 : ℝ) ^ ge l j * hv l j) := by gcongr
    exact_mod_cast hfin
  · -- the elementary bank
    have hu := small_of_not_sharp hl hj hs
    have hh := hv_le_hmax hl hj hu
    rw [hR]
    have hb := bins_sq_le (ge l j)
    set h := hv l j
    set G := 2 ^ ge l j
    set B := 2 ^ binE (ge l j)
    have e1 : (B * h) ^ 2 = B * B * (h * h) := by ring
    have h1 : uu l j * (B * h) ^ 2 ≤ uu l j * (2 * h) * (G * h) := by
      rw [e1]
      calc uu l j * (B * B * (h * h)) ≤ uu l j * (2 * G * (h * h)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
        _ = uu l j * (2 * h) * (G * h) := by ring
    have h2 : uu l j * (2 * h) ≤ 2 * U₀ * hmax := by
      calc uu l j * (2 * h) = 2 * (uu l j * h) := by ring
        _ ≤ 2 * (U₀ * hmax) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hu.le hh)
        _ = 2 * U₀ * hmax := by ring
    have h3 : 2 * U₀ * hmax ≤ uu l j + Cside := by unfold Cside; omega
    calc uu l j * (B * h) ^ 2 ≤ uu l j * (2 * h) * (G * h) := h1
      _ ≤ (uu l j + Cside) * (G * h) := Nat.mul_le_mul_right _ (h2.trans h3)

/-- The constant of the routing estimate. -/
noncomputable def Crt : ℕ := sc.C + 120 * hmax

/-- **The routing data of every level** have `k 2^k ≤ C_rt R_j`: `O(R_j)` switches, settings and
temporary positions (Lemma 6.2). -/
theorem rt_le (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) :
    (lev l j).rt.k * 2 ^ (lev l j).rt.k ≤ Crt * RR l j := by
  unfold RR lev
  rcases levData_cases (ge l j) (hv l j) with ⟨-, -, -, -, h1⟩ | ⟨hs, -, h1⟩
  · calc _ ≤ sc.C * (levData (ge l j) (hv l j)).R := h1
      _ ≤ Crt * (levData (ge l j) (hv l j)).R :=
          Nat.mul_le_mul_right _ (by unfold Crt; omega)
  · have hh := hv_le_hmax hl hj (small_of_not_sharp hl hj hs)
    calc _ ≤ 120 * (levData (ge l j) (hv l j)).R * hv l j := h1
      _ ≤ 120 * (levData (ge l j) (hv l j)).R * hmax := Nat.mul_le_mul_left _ hh
      _ = 120 * hmax * (levData (ge l j) (hv l j)).R := by ring
      _ ≤ Crt * (levData (ge l j) (hv l j)).R :=
          Nat.mul_le_mul_right _ (by unfold Crt; omega)

/-! ### The root -/

/-- `s_0 ≤ 2^{77}`, since `u_0 < 108`. -/
lemma fc_zero_le (hl : 4095 ≤ l) : fc l 0 ≤ 77 := by
  have := (uu_zero hl).2
  unfold fc ff
  omega

lemma hroot_le (hl : 4095 ≤ l) : hroot l ≤ 3 * 2 ^ 77 := by
  rw [hroot_eq hl]
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (fc_zero_le hl)
  omega

/-- The routing data of the root have `k 2^k ≤ 360 · 2^{77} R_root`. -/
theorem rtRoot_le (hl : 4095 ≤ l) :
    (levRoot l).rt.k * 2 ^ (levRoot l).rt.k ≤ 360 * 2 ^ 77 * RRroot l := by
  have h1 := elemData_rt 0 (hroot l)
  have h2 := hroot_le hl
  unfold RRroot levRoot
  calc _ ≤ 120 * (elemData 0 (hroot l)).R * hroot l := h1
    _ ≤ 120 * (elemData 0 (hroot l)).R * (3 * 2 ^ 77) := Nat.mul_le_mul_left _ h2
    _ = 360 * 2 ^ 77 * (elemData 0 (hroot l)).R := by ring

end Graded.Level.Pub
