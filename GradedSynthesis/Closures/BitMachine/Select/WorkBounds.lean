import GradedSynthesis.Sec4.DepthBounds

/-!
# Schedule resource bounds of Section 7.4

All schedule sums for `l ≥ 4095` (`k := kk l`, `u := uu l`, `f j := ff (uu l j)`,
`s j := 2 ^ f j`, `E j := ∏ i ∈ Finset.range j, 3 * s i`,
`B j := (E j : ℝ) * 2 ^ zexp l j * Real.sqrt (s j)`):

* `sum_B_le`: work tail in Section 7.4, `∑ j ≤ k, B l j ≤ C_B * 2 ^ l`;
* `E_succ_poly_le`: invocation count and polynomial leaf/slot cost,
  `(E l (k + 1) : ℝ) * (l + 1) ^ 15 ≤ C_E * 2 ^ l`;
* `indVol_le`, `indRecGen_le`, `sum_ind_le`, `indVol_times_log_le`: indicator volume in Section 7.4,
  `indRec l (k + 1) ≤ 16 * (l + 1) ^ 4 * 2 ^ (2 * LL l)` and
  `(l + 1) ^ 4 * (l + 3) * 2 ^ (2 * LL l) ≤ C_I * 2 ^ l`;
* `routing_cnot_sum_le`, `routing_M_sum_le`: routing-setting CNOT sum `≤ C_M * 2 ^ l`;
* `readBits_sum_le`: combined read-bit bound `≤ C_R * 2 ^ l`.
-/

namespace Graded

namespace Prop21

open Finset Depth

/-! ### Schedule definitions and elementary identities -/

/-- Cumulative invocation count `E_j = ∏_{i < j} (3 s_i)` reaching depth `j`. -/
def E (l j : ℕ) : ℕ := ∏ i ∈ range j, (3 * 2 ^ ff (uu l i))

/-- Per-level work term `B_j = E_j · z_j · √s_j` in Section 7.4. -/
noncomputable def B (l j : ℕ) : ℝ :=
  (E l j : ℝ) * (2 : ℝ) ^ zexp l j * Real.sqrt ((2 : ℝ) ^ ff (uu l j))

/-- Indicator-volume recurrence in height form (`H = 1` is depth `k`, `H = k + 1` is root depth `0`):
`indRec l 1 = 2`, and `indRec l (H + 1) = 2 + 6 * 2^(2 * uu l (kk l - H)) * indRec l H` for `H ≥ 1`. -/
def indRec (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | H + 2 => 2 + 6 * 2 ^ (2 * uu l (kk l - (H + 1))) * indRec l (H + 1)

/-- Per-level routing-setting CNOT term `E_{j+1} · M_j · √(M_j · 4 (2 u_j^2)^2 s_{j+1})`. -/
noncomputable def routingTerm (l j : ℕ) : ℝ :=
  (E l (j + 1) : ℝ) * (2 : ℝ) ^ (2 * uu l j - ff (uu l j)) *
    Real.sqrt ((2 : ℝ) ^ (2 * uu l j - ff (uu l j)) *
      (4 * (2 * ((uu l j : ℝ) ^ 2)) ^ 2 * (2 : ℝ) ^ ff (uu l (j + 1))))

lemma E_zero (l : ℕ) : E l 0 = 1 := by simp [E]

lemma E_succ (l j : ℕ) : E l (j + 1) = E l j * (3 * 2 ^ ff (uu l j)) := by
  simp [E, prod_range_succ]

lemma E_eq (l j : ℕ) : E l j = 3 ^ j * 2 ^ (∑ i ∈ range j, ff (uu l i)) := by
  induction j with
  | zero => simp [E]
  | succ j ih =>
    rw [E_succ, ih, pow_succ, sum_range_succ, pow_add]
    ring

lemma E_pos (l j : ℕ) : 0 < E l j := by
  rw [E_eq]; positivity

lemma B_pos (l j : ℕ) : 0 < B l j := by
  unfold B
  have hE : (0 : ℝ) < E l j := by exact_mod_cast E_pos l j
  have hs : 0 < Real.sqrt ((2 : ℝ) ^ ff (uu l j)) := Real.sqrt_pos.2 (by positivity)
  positivity

lemma indRec_succ (l : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    indRec l (H + 1) = 2 + 6 * 2 ^ (2 * uu l (kk l - H)) * indRec l H := by
  obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
  rfl

lemma sum_uu_lt {l : ℕ} (j : ℕ) (hj : j ≤ kk l) : ∑ i ∈ range j, uu l i = pre l j := by
  induction j with
  | zero => simp [pre_zero]
  | succ j ih =>
    rw [sum_range_succ, ih (by omega)]
    have hmono := pre_mono l (Nat.le_succ j)
    have hu : uu l j = pre l (j + 1) - pre l j := by unfold uu; rw [if_pos (by omega)]
    simp only [Nat.succ_eq_add_one] at hmono
    omega

lemma sum_uu_kk {l : ℕ} (hl : 4095 ≤ l) : ∑ i ∈ range (kk l), uu l i = LL l := by
  rw [sum_uu_lt (kk l) le_rfl, pre_kk hl]

lemma uu_le_l {l : ℕ} (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) : uu l j ≤ l := by
  have h1 : uu l j ≤ ∑ i ∈ range (kk l + 1), uu l i :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
  have h2 := sum_uu hl
  omega

lemma kk_le_log (l : ℕ) : kk l ≤ Nat.log 2 (l + 1) :=
  Nat.le_log_of_pow_le (by norm_num) (two_pow_kk_le l)

/-- Growth helper: `315 * (⌊log₂(l + 1)⌋ + 1) ≤ l` for every `l ≥ 4095`. -/
lemma log_mul_le {l : ℕ} (hl : 4095 ≤ l) : 315 * (Nat.log 2 (l + 1) + 1) ≤ l := by
  set m := Nat.log 2 (l + 1) with hm
  have hm1 : 2 ^ m ≤ l + 1 := Nat.pow_log_le_self 2 (by omega)
  have hm12 : 12 ≤ m := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have key : ∀ i : ℕ, 4096 * (i + 1) ≤ 2 ^ (12 + i) := by
    intro i
    induction i with
    | zero => norm_num
    | succ i ih =>
      calc 4096 * (i + 1 + 1) ≤ 2 * (4096 * (i + 1)) := by omega
        _ ≤ 2 * 2 ^ (12 + i) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (12 + (i + 1)) := by rw [← Nat.add_assoc, pow_succ]; ring
  have h3 := key (m - 12)
  rw [show 12 + (m - 12) = m by omega] at h3
  omega

/-- Generic linear-vs-exponential bound: for every `A m : ℕ`, `A * (m + 1) ≤ 2 ^ m + A * (A + 4)`. -/
lemma linear_le_two_pow_add (A m : ℕ) : A * (m + 1) ≤ 2 ^ m + A * (A + 4) := by
  rcases Nat.lt_or_ge m (A + 3) with h | h
  · exact (Nat.mul_le_mul_left A (by omega : m + 1 ≤ A + 4)).trans (Nat.le_add_left _ _)
  · have hbase : ∀ a : ℕ, a * (a + 4) ≤ 2 ^ (a + 3) := by
      intro a
      induction a with
      | zero => norm_num
      | succ a ih =>
        rcases Nat.lt_or_ge a 2 with ha | ha
        · rcases Nat.eq_zero_or_pos a with rfl | hpos
          · norm_num
          · have ha1 : a = 1 := by omega
            subst ha1; norm_num
        · have hstep : (a + 1) * (a + 1 + 4) ≤ 2 * (a * (a + 4)) := by nlinarith
          calc (a + 1) * (a + 1 + 4) ≤ 2 * (a * (a + 4)) := hstep
            _ ≤ 2 * 2 ^ (a + 3) := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (a + 1 + 3) := by rw [show a + 1 + 3 = (a + 3) + 1 by omega, pow_succ]; ring
    have htail : ∀ i : ℕ, A * (A + 4 + i) ≤ 2 ^ (A + 3 + i) := by
      intro i
      induction i with
      | zero => simpa using hbase A
      | succ i ih =>
        have hstep : A * (A + 4 + (i + 1)) ≤ 2 * (A * (A + 4 + i)) := by nlinarith
        calc A * (A + 4 + (i + 1)) ≤ 2 * (A * (A + 4 + i)) := hstep
          _ ≤ 2 * 2 ^ (A + 3 + i) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (A + 3 + (i + 1)) := by
            rw [show A + 3 + (i + 1) = (A + 3 + i) + 1 by omega, pow_succ]; ring
    have h1 := htail (m - (A + 3))
    rw [show A + 4 + (m - (A + 3)) = m + 1 by omega,
        show A + 3 + (m - (A + 3)) = m by omega] at h1
    omega

/-! ### 1. Work tail in Section 7.4: `∑_{j ≤ k} B_j ≤ C_B * 2^l` -/

lemma B_succ_mul {l : ℕ} (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) :
    B l (j + 1) * (2 : ℝ) ^ uu l j =
      B l j * (3 * Real.sqrt ((2 : ℝ) ^ (ff (uu l j) + ff (uu l (j + 1))))) := by
  unfold B
  rw [E_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
      zexp_succ hl hj.le, pow_add (2 : ℝ) (uu l j) (zexp l (j + 1)),
      pow_add (2 : ℝ) (ff (uu l j)) (ff (uu l (j + 1))),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ff (uu l j))]
  have hsq : Real.sqrt ((2 : ℝ) ^ ff (uu l j)) * Real.sqrt ((2 : ℝ) ^ ff (uu l j)) =
      (2 : ℝ) ^ ff (uu l j) := Real.mul_self_sqrt (by positivity)
  calc (E l j : ℝ) * (3 * (2 : ℝ) ^ ff (uu l j)) * (2 : ℝ) ^ zexp l (j + 1) *
          Real.sqrt ((2 : ℝ) ^ ff (uu l (j + 1))) * (2 : ℝ) ^ uu l j
      = (E l j : ℝ) * ((2 : ℝ) ^ uu l j * (2 : ℝ) ^ zexp l (j + 1)) *
          ((2 : ℝ) ^ ff (uu l j) * (3 * Real.sqrt ((2 : ℝ) ^ ff (uu l (j + 1))))) := by ring
    _ = (E l j : ℝ) * ((2 : ℝ) ^ uu l j * (2 : ℝ) ^ zexp l (j + 1)) *
          ((Real.sqrt ((2 : ℝ) ^ ff (uu l j)) * Real.sqrt ((2 : ℝ) ^ ff (uu l j))) *
            (3 * Real.sqrt ((2 : ℝ) ^ ff (uu l (j + 1))))) := by rw [hsq]
    _ = (E l j : ℝ) * ((2 : ℝ) ^ uu l j * (2 : ℝ) ^ zexp l (j + 1)) *
          Real.sqrt ((2 : ℝ) ^ ff (uu l j)) *
          (3 * (Real.sqrt ((2 : ℝ) ^ ff (uu l j)) *
            Real.sqrt ((2 : ℝ) ^ ff (uu l (j + 1))))) := by ring

lemma B_succ_le_half {l : ℕ} (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) (hu : 1708 ≤ uu l j) :
    B l (j + 1) ≤ B l j / 2 := by
  have hwt := work_tail_int hu ((ratios hl).hi j hj)
  have hwtR : 36 * (2 : ℝ) ^ (ff (uu l j) + ff (uu l (j + 1))) ≤ (2 : ℝ) ^ (2 * uu l j) := by
    exact_mod_cast hwt
  have hsq : (2 * (3 * Real.sqrt ((2 : ℝ) ^ (ff (uu l j) + ff (uu l (j + 1)))))) ^ 2 ≤
      ((2 : ℝ) ^ uu l j) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (uu l j) 2]
    linarith
  have hle : 2 * (3 * Real.sqrt ((2 : ℝ) ^ (ff (uu l j) + ff (uu l (j + 1))))) ≤
      (2 : ℝ) ^ uu l j :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  have hmul := B_succ_mul hl hj
  have hBpos := B_pos l j
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ uu l j := by positivity
  have h1 : (2 * B l (j + 1)) * (2 : ℝ) ^ uu l j ≤ B l j * (2 : ℝ) ^ uu l j := by
    calc (2 * B l (j + 1)) * (2 : ℝ) ^ uu l j
        = 2 * (B l (j + 1) * (2 : ℝ) ^ uu l j) := by ring
      _ = B l j * (2 * (3 * Real.sqrt ((2 : ℝ) ^ (ff (uu l j) + ff (uu l (j + 1)))))) := by
          rw [hmul]; ring
      _ ≤ B l j * (2 : ℝ) ^ uu l j := mul_le_mul_of_nonneg_left hle hBpos.le
  nlinarith

lemma B_succ_le_const {l : ℕ} (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) :
    B l (j + 1) ≤ 1536 * B l j := by
  have hg := gap ((ratios hl).hi j hj)
  have hexp : ff (uu l j) + ff (uu l (j + 1)) ≤ 2 * uu l j + 18 := by omega
  have hpow : (2 : ℝ) ^ (ff (uu l j) + ff (uu l (j + 1))) ≤ (512 * (2 : ℝ) ^ uu l j) ^ 2 := by
    calc (2 : ℝ) ^ (ff (uu l j) + ff (uu l (j + 1)))
        ≤ (2 : ℝ) ^ (2 * uu l j + 18) := pow_le_pow_right₀ (by norm_num) hexp
      _ = (2 : ℝ) ^ (2 * uu l j) * (2 : ℝ) ^ 18 := pow_add _ _ _
      _ = (512 * (2 : ℝ) ^ uu l j) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm (uu l j) 2]; norm_num; ring
  have hsq : Real.sqrt ((2 : ℝ) ^ (ff (uu l j) + ff (uu l (j + 1)))) ≤ 512 * (2 : ℝ) ^ uu l j :=
    (Real.sqrt_le_iff).2 ⟨by positivity, hpow⟩
  have hmul := B_succ_mul hl hj
  have hBpos := B_pos l j
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ uu l j := by positivity
  have h1 : B l (j + 1) * (2 : ℝ) ^ uu l j ≤ (1536 * B l j) * (2 : ℝ) ^ uu l j := by
    calc B l (j + 1) * (2 : ℝ) ^ uu l j
        = B l j * (3 * Real.sqrt ((2 : ℝ) ^ (ff (uu l j) + ff (uu l (j + 1))))) := hmul
      _ ≤ B l j * (3 * (512 * (2 : ℝ) ^ uu l j)) := by gcongr
      _ = (1536 * B l j) * (2 : ℝ) ^ uu l j := by ring
  exact le_of_mul_le_mul_right h1 h2pos

lemma uu_ge_1708_of_ge_seven {l : ℕ} (hl : 4095 ≤ l) {j : ℕ} (h7 : 7 ≤ j) (hj : j ≤ kk l) :
    1708 ≤ uu l j := by
  have hgeom := (ratios hl).geom j hj
  have hpow : ∀ i : ℕ, 1708 * 10 ^ (7 + i) ≤ 36 * 19 ^ (7 + i) := by
    intro i
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [show 7 + (i + 1) = (7 + i) + 1 by omega, pow_succ, pow_succ]
      calc 1708 * (10 ^ (7 + i) * 10) = 10 * (1708 * 10 ^ (7 + i)) := by ring
        _ ≤ 10 * (36 * 19 ^ (7 + i)) := Nat.mul_le_mul_left 10 ih
        _ ≤ 19 * (36 * 19 ^ (7 + i)) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 36 * (19 ^ (7 + i) * 19) := by ring
  have h1 := hpow (j - 7)
  rw [show 7 + (j - 7) = j by omega] at h1
  have h2 : 1708 * 10 ^ j ≤ uu l j * 10 ^ j := h1.trans hgeom
  exact Nat.le_of_mul_le_mul_right h2 (by positivity)

lemma B_zero_le {l : ℕ} (hl : 4095 ≤ l) : B l 0 ≤ (2 : ℝ) ^ 39 * (2 : ℝ) ^ l := by
  have hf : ff (uu l 0) ≤ 78 := by
    have := rr_zero (ratios hl).hi_zero
    omega
  have hsq : Real.sqrt ((2 : ℝ) ^ ff (uu l 0)) ≤ (2 : ℝ) ^ 39 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc (2 : ℝ) ^ ff (uu l 0) ≤ (2 : ℝ) ^ 78 := pow_le_pow_right₀ (by norm_num) hf
      _ = ((2 : ℝ) ^ 39) ^ 2 := by rw [← pow_mul]
  unfold B
  rw [E_zero, Nat.cast_one, one_mul, zexp_zero]
  calc (2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ ff (uu l 0))
      ≤ (2 : ℝ) ^ l * (2 : ℝ) ^ 39 := by gcongr
    _ = (2 : ℝ) ^ 39 * (2 : ℝ) ^ l := by ring

lemma B_le_geom {l : ℕ} (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) :
    B l j ≤ (3072 : ℝ) ^ min j 7 * (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ 39 * (2 : ℝ) ^ l := by
  induction j with
  | zero =>
    simp only [Nat.zero_min, pow_zero, one_mul]
    exact B_zero_le hl
  | succ j ih =>
    have hih := ih (by omega)
    rcases Nat.lt_or_ge j 7 with h7 | h7
    · have hmin : min (j + 1) 7 = min j 7 + 1 := by omega
      have hstep := B_succ_le_const hl (by omega : j < kk l)
      calc B l (j + 1) ≤ 1536 * B l j := hstep
        _ ≤ 1536 * ((3072 : ℝ) ^ min j 7 * (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ 39 * (2 : ℝ) ^ l) := by
            gcongr
        _ = (3072 : ℝ) ^ (min j 7 + 1) * (1 / 2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ 39 * (2 : ℝ) ^ l := by
            rw [pow_succ, pow_succ]; ring
        _ = (3072 : ℝ) ^ min (j + 1) 7 * (1 / 2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ 39 * (2 : ℝ) ^ l := by
            rw [hmin]
    · have hmin : min (j + 1) 7 = min j 7 := by omega
      have hstep := B_succ_le_half hl (by omega : j < kk l)
        (uu_ge_1708_of_ge_seven hl h7 (by omega))
      calc B l (j + 1) ≤ B l j / 2 := hstep
        _ ≤ ((3072 : ℝ) ^ min j 7 * (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ 39 * (2 : ℝ) ^ l) / 2 := by
            gcongr
        _ = (3072 : ℝ) ^ min (j + 1) 7 * (1 / 2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ 39 * (2 : ℝ) ^ l := by
            rw [hmin, pow_succ]; ring

/-- **Work tail in Section 7.4:** `∑_{j=0}^{k} B_j ≤ C_B * 2^l` uniformly for all `l ≥ 4095`. -/
theorem sum_B_le :
    ∃ C_B : ℝ, 1 ≤ C_B ∧ ∀ (l : ℕ) (_hl : 4095 ≤ l),
      ∑ j ∈ range (kk l + 1), B l j ≤ C_B * (2 : ℝ) ^ l := by
  refine ⟨2 * (3072 : ℝ) ^ 7 * (2 : ℝ) ^ 39, by norm_num, fun l hl => ?_⟩
  have hg : ∑ j ∈ range (kk l + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (kk l + 1) := by positivity
    linarith
  calc ∑ j ∈ range (kk l + 1), B l j
      ≤ ∑ j ∈ range (kk l + 1),
          ((3072 : ℝ) ^ 7 * (2 : ℝ) ^ 39 * (2 : ℝ) ^ l) * (1 / 2 : ℝ) ^ j := by
        refine sum_le_sum fun j hj => ?_
        have h1 := B_le_geom (j := j) hl (by rw [mem_range] at hj; omega)
        have h2 : (3072 : ℝ) ^ min j 7 ≤ (3072 : ℝ) ^ 7 :=
          pow_le_pow_right₀ (by norm_num) (Nat.min_le_right j 7)
        calc B l j ≤ (3072 : ℝ) ^ min j 7 * (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ 39 * (2 : ℝ) ^ l := h1
          _ ≤ (3072 : ℝ) ^ 7 * (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ 39 * (2 : ℝ) ^ l := by gcongr
          _ = ((3072 : ℝ) ^ 7 * (2 : ℝ) ^ 39 * (2 : ℝ) ^ l) * (1 / 2 : ℝ) ^ j := by ring
    _ = ((3072 : ℝ) ^ 7 * (2 : ℝ) ^ 39 * (2 : ℝ) ^ l) *
          ∑ j ∈ range (kk l + 1), (1 / 2 : ℝ) ^ j := by rw [← mul_sum]
    _ ≤ ((3072 : ℝ) ^ 7 * (2 : ℝ) ^ 39 * (2 : ℝ) ^ l) * 2 := by gcongr
    _ = 2 * (3072 : ℝ) ^ 7 * (2 : ℝ) ^ 39 * (2 : ℝ) ^ l := by ring

/-! ### 2. Invocation count and polynomial slot/leaf cost -/

lemma E_succ_poly_le_three {l : ℕ} (hl : 4095 ≤ l) :
    (E l (kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 15 ≤ 3 * (2 : ℝ) ^ l := by
  suffices hnat : E l (kk l + 1) * (l + 1) ^ 15 ≤ 3 * 2 ^ l by
    exact_mod_cast hnat
  set m := Nat.log 2 (l + 1) with hm
  have hml : 315 * (m + 1) ≤ l := log_mul_le hl
  have hexp : 9 * l + 125 + 363 * (m + 1) ≤ 14 * l := by linarith
  have hlt : l + 1 ≤ 2 ^ (m + 1) := (Nat.lt_pow_succ_log_self (by norm_num) (l + 1)).le
  set n := l + 1 with hn
  have h3k : 3 ^ (kk l + 1) ≤ 3 * n ^ 2 := by
    rw [pow_succ']
    refine Nat.mul_le_mul_left 3 ?_
    calc 3 ^ kk l ≤ (2 ^ 2) ^ kk l := Nat.pow_le_pow_left (by norm_num) _
      _ = (2 ^ kk l) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ n ^ 2 := Nat.pow_le_pow_left (two_pow_kk_le l) 2
  have hsumf : 14 * ∑ j ∈ range (kk l + 1), ff (uu l j) ≤ 9 * l + 125 * (kk l + 1) := by
    have h1 : ∑ j ∈ range (kk l + 1), (14 * ff (uu l j)) ≤
        ∑ j ∈ range (kk l + 1), (9 * uu l j + 125) :=
      sum_le_sum fun j _ => ff_lt (uu l j)
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul] at h1
    have h2 := sum_uu hl
    omega
  have h2k : 2 ^ (125 * (kk l + 1)) ≤ 2 ^ 125 * n ^ 125 := by
    calc 2 ^ (125 * (kk l + 1)) = (2 ^ (kk l + 1)) ^ 125 := by rw [mul_comm, pow_mul]
      _ = (2 * 2 ^ kk l) ^ 125 := by rw [pow_succ' 2 (kk l)]
      _ ≤ (2 * n) ^ 125 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (two_pow_kk_le l)) 125
      _ = 2 ^ 125 * n ^ 125 := mul_pow 2 n 125
  set S := ∑ j ∈ range (kk l + 1), ff (uu l j) with hS
  have hE1 : E l (kk l + 1) * n ^ 15 ≤ 3 * n ^ 17 * 2 ^ S := by
    rw [E_eq]
    calc 3 ^ (kk l + 1) * 2 ^ S * n ^ 15
        ≤ 3 * n ^ 2 * 2 ^ S * n ^ 15 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3k)
      _ = 3 * n ^ 17 * 2 ^ S := by
          rw [mul_right_comm (3 * n ^ 2) (2 ^ S) (n ^ 15), mul_assoc 3 (n ^ 2) (n ^ 15),
              ← pow_add]
  have hpow14 : (E l (kk l + 1) * n ^ 15) ^ 14 ≤ (3 * 2 ^ l) ^ 14 := by
    calc (E l (kk l + 1) * n ^ 15) ^ 14
        ≤ (3 * n ^ 17 * 2 ^ S) ^ 14 := Nat.pow_le_pow_left hE1 14
      _ = 3 ^ 14 * n ^ 238 * 2 ^ (14 * S) := by
          rw [mul_pow, mul_pow, ← pow_mul n 17 14, ← pow_mul 2 S 14, mul_comm S 14]
      _ ≤ 3 ^ 14 * n ^ 238 * 2 ^ (9 * l + 125 * (kk l + 1)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hsumf)
      _ = 3 ^ 14 * 2 ^ (9 * l) * (n ^ 238 * 2 ^ (125 * (kk l + 1))) := by
          rw [pow_add 2 (9 * l), mul_assoc (3 ^ 14), mul_left_comm (n ^ 238) (2 ^ (9 * l)),
              ← mul_assoc (3 ^ 14)]
      _ ≤ 3 ^ 14 * 2 ^ (9 * l) * (n ^ 238 * (2 ^ 125 * n ^ 125)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2k)
      _ = 3 ^ 14 * 2 ^ (9 * l) * (2 ^ 125 * n ^ 363) := by
          rw [mul_left_comm (n ^ 238) (2 ^ 125), ← pow_add n 238 125]
      _ ≤ 3 ^ 14 * 2 ^ (9 * l) * (2 ^ 125 * (2 ^ (m + 1)) ^ 363) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt 363))
      _ = 3 ^ 14 * 2 ^ (9 * l + 125 + 363 * (m + 1)) := by
          rw [← pow_mul 2 (m + 1) 363, mul_comm (m + 1) 363, ← pow_add 2 125,
              mul_assoc (3 ^ 14), ← pow_add 2 (9 * l), ← Nat.add_assoc]
      _ ≤ 3 ^ 14 * 2 ^ (14 * l) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hexp)
      _ = (3 * 2 ^ l) ^ 14 := by rw [mul_pow, ← pow_mul 2 l 14, mul_comm l 14]
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by norm_num : 14 ≠ 0)).1 hpow14

/-- **Invocation count & leaf cost:** `E_{k+1} * (l + 1)^15 ≤ C_E * 2^l` uniformly for `l ≥ 4095`. -/
theorem E_succ_poly_le :
    ∃ C_E : ℝ, 1 ≤ C_E ∧ ∀ (l : ℕ) (_hl : 4095 ≤ l),
      (E l (kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 15 ≤ C_E * (2 : ℝ) ^ l :=
  ⟨3, by norm_num, fun _ hl => E_succ_poly_le_three hl⟩

/-! ### 3. Indicator volume in Section 7.4 and log-margin bound -/

lemma indRec_bound_aux {l : ℕ} (hl : 4095 ≤ l) :
    ∀ H, 1 ≤ H → H ≤ kk l + 1 →
      indRec l H + 1 ≤ 3 * 6 ^ (H - 1) * 2 ^ (2 * (LL l - pre l (kk l + 1 - H))) := by
  intro H
  induction H with
  | zero => intro hH; omega
  | succ H ih =>
    intro hH1 hHk
    rcases Nat.eq_or_lt_of_le (show 1 ≤ H + 1 by omega) with h0 | hpos
    · have : H = 0 := by omega
      subst this
      simp [indRec, pre_kk hl]
    · have hH : 1 ≤ H := by omega
      have hih := ih hH (by omega)
      have hlt : kk l - H < kk l := by omega
      have hpre1 : pre l (kk l - H) ≤ pre l (kk l - H + 1) := pre_mono l (Nat.le_succ _)
      have hpre2 : pre l (kk l - H + 1) ≤ LL l := by
        rw [← pre_kk hl]; exact pre_mono l (by omega)
      have hu : uu l (kk l - H) = pre l (kk l - H + 1) - pre l (kk l - H) := by
        unfold uu; rw [if_pos hlt]
      have hexp : uu l (kk l - H) + (LL l - pre l (kk l + 1 - H)) =
          LL l - pre l (kk l + 1 - (H + 1)) := by
        have e1 : kk l + 1 - H = kk l - H + 1 := by omega
        have e2 : kk l + 1 - (H + 1) = kk l - H := by omega
        rw [e1, e2, hu]
        omega
      have hM : 3 ≤ 6 * 2 ^ (2 * uu l (kk l - H)) := by
        have : 1 ≤ 2 ^ (2 * uu l (kk l - H)) := Nat.one_le_two_pow
        omega
      rw [indRec_succ l hH]
      calc 2 + 6 * 2 ^ (2 * uu l (kk l - H)) * indRec l H + 1
          = 6 * 2 ^ (2 * uu l (kk l - H)) * indRec l H + 3 := by omega
        _ ≤ 6 * 2 ^ (2 * uu l (kk l - H)) * indRec l H + 6 * 2 ^ (2 * uu l (kk l - H)) :=
            Nat.add_le_add_left hM _
        _ = 6 * 2 ^ (2 * uu l (kk l - H)) * (indRec l H + 1) := by ring
        _ ≤ 6 * 2 ^ (2 * uu l (kk l - H)) *
              (3 * 6 ^ (H - 1) * 2 ^ (2 * (LL l - pre l (kk l + 1 - H)))) :=
            Nat.mul_le_mul_left _ hih
        _ = 3 * (6 * 6 ^ (H - 1)) *
              (2 ^ (2 * uu l (kk l - H)) * 2 ^ (2 * (LL l - pre l (kk l + 1 - H)))) := by ring
        _ = 3 * 6 ^ H * 2 ^ (2 * (LL l - pre l (kk l + 1 - (H + 1)))) := by
            rw [← pow_succ' 6 (H - 1), show (H - 1) + 1 = H by omega, ← pow_add, ← Nat.mul_add,
                hexp]
        _ = 3 * 6 ^ (H + 1 - 1) * 2 ^ (2 * (LL l - pre l (kk l + 1 - (H + 1)))) := by
            simp only [Nat.add_sub_cancel]

/-- For `l ≥ 4095`, **indicator volume in Section 7.4:** `indRec l (kk l + 1) ≤ 16 * (l + 1)^4 * 2^(2 * LL l)`. -/
theorem indVol_le {l : ℕ} (hl : 4095 ≤ l) :
    (indRec l (kk l + 1) : ℝ) ≤ 16 * ((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * LL l) := by
  suffices hnat : indRec l (kk l + 1) ≤ 16 * (l + 1) ^ 4 * 2 ^ (2 * LL l) by
    exact_mod_cast hnat
  have h1 := indRec_bound_aux hl (kk l + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel, Nat.sub_self, pre_zero, Nat.sub_zero] at h1
  have h6 : 6 ^ kk l ≤ (l + 1) ^ 3 := by
    calc 6 ^ kk l ≤ (2 ^ 3) ^ kk l := Nat.pow_le_pow_left (by norm_num) _
      _ = (2 ^ kk l) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (l + 1) ^ 3 := Nat.pow_le_pow_left (two_pow_kk_le l) 3
  have h3 : 3 * (l + 1) ^ 3 ≤ 16 * (l + 1) ^ 4 := by
    have : 1 ≤ l + 1 := by omega
    calc 3 * (l + 1) ^ 3 ≤ 16 * (l + 1) ^ 3 := by omega
      _ = 16 * (l + 1) ^ 3 * 1 := (Nat.mul_one _).symm
      _ ≤ 16 * (l + 1) ^ 3 * (l + 1) := Nat.mul_le_mul_left _ this
      _ = 16 * (l + 1) ^ 4 := by ring
  calc indRec l (kk l + 1)
      ≤ 3 * 6 ^ kk l * 2 ^ (2 * LL l) := by omega
    _ ≤ 3 * (l + 1) ^ 3 * 2 ^ (2 * LL l) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h6)
    _ ≤ 16 * (l + 1) ^ 4 * 2 ^ (2 * LL l) := Nat.mul_le_mul_right _ h3

/-- This result holds under the hypotheses of `Graded.Prop21.indRecGen_le`. Generalized real-valued indicator recurrence bound: any sequence `A` with `A 1 ≤ c0` and
`A (H + 1) ≤ c0 + c1 * 2^(2 * u_{k - H}) * A H` (with `0 ≤ c0`, `2 ≤ c1`) satisfies
`A (k + 1) ≤ 2 * c0 * c1 ^ k * 2^(2 * LL l)`. -/
theorem indRecGen_le {l : ℕ} (hl : 4095 ≤ l) {A : ℕ → ℝ} {c0 c1 : ℝ}
    (hc0 : 0 ≤ c0) (hc1 : 2 ≤ c1) (hbase : A 1 ≤ c0)
    (hstep : ∀ H, 1 ≤ H → H ≤ kk l → A (H + 1) ≤ c0 + c1 * (2 : ℝ) ^ (2 * uu l (kk l - H)) * A H) :
    A (kk l + 1) ≤ 2 * c0 * c1 ^ kk l * (2 : ℝ) ^ (2 * LL l) := by
  have haux : ∀ H, 1 ≤ H → H ≤ kk l + 1 →
      A H + c0 ≤ 2 * c0 * c1 ^ (H - 1) * (2 : ℝ) ^ (2 * (LL l - pre l (kk l + 1 - H))) := by
    intro H
    induction H with
    | zero => intro hH; omega
    | succ H ih =>
      intro hH1 hHk
      rcases Nat.eq_or_lt_of_le hH1 with h0 | hpos
      · have : H = 0 := by omega
        subst this
        simp only [Nat.zero_add, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, pre_kk hl,
            Nat.mul_zero]
        linarith
      · have hH : 1 ≤ H := by omega
        have hih := ih hH (by omega)
        have hlt : kk l - H < kk l := by omega
        have hpre1 : pre l (kk l - H) ≤ pre l (kk l - H + 1) := pre_mono l (Nat.le_succ _)
        have hpre2 : pre l (kk l - H + 1) ≤ LL l := by
          rw [← pre_kk hl]; exact pre_mono l (by omega)
        have hu : uu l (kk l - H) = pre l (kk l - H + 1) - pre l (kk l - H) := by
          unfold uu; rw [if_pos hlt]
        have hexp : uu l (kk l - H) + (LL l - pre l (kk l + 1 - H)) =
            LL l - pre l (kk l + 1 - (H + 1)) := by
          have e1 : kk l + 1 - H = kk l - H + 1 := by omega
          have e2 : kk l + 1 - (H + 1) = kk l - H := by omega
          rw [e1, e2, hu]; omega
        have hM : 2 ≤ c1 * (2 : ℝ) ^ (2 * uu l (kk l - H)) := by
          have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * uu l (kk l - H)) := one_le_pow₀ (by norm_num)
          nlinarith
        have hs := hstep H hH (by omega)
        calc A (H + 1) + c0
            ≤ 2 * c0 + c1 * (2 : ℝ) ^ (2 * uu l (kk l - H)) * A H := by linarith
          _ ≤ c1 * (2 : ℝ) ^ (2 * uu l (kk l - H)) * c0 +
                c1 * (2 : ℝ) ^ (2 * uu l (kk l - H)) * A H := by nlinarith
          _ = c1 * (2 : ℝ) ^ (2 * uu l (kk l - H)) * (A H + c0) := by ring
          _ ≤ c1 * (2 : ℝ) ^ (2 * uu l (kk l - H)) *
                (2 * c0 * c1 ^ (H - 1) * (2 : ℝ) ^ (2 * (LL l - pre l (kk l + 1 - H)))) := by
              have : 0 ≤ c1 * (2 : ℝ) ^ (2 * uu l (kk l - H)) := by positivity
              exact mul_le_mul_of_nonneg_left hih this
          _ = 2 * c0 * (c1 * c1 ^ (H - 1)) *
                ((2 : ℝ) ^ (2 * uu l (kk l - H)) *
                  (2 : ℝ) ^ (2 * (LL l - pre l (kk l + 1 - H)))) := by ring
          _ = 2 * c0 * c1 ^ (H + 1 - 1) *
                (2 : ℝ) ^ (2 * (LL l - pre l (kk l + 1 - (H + 1)))) := by
              rw [← pow_succ' c1 (H - 1), show H - 1 + 1 = H by omega, Nat.add_sub_cancel,
                  ← pow_add, ← Nat.mul_add, hexp]
  have h1 := haux (kk l + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel, Nat.sub_self, pre_zero, Nat.sub_zero] at h1
  linarith

lemma prod_two_pow_eq (f : ℕ → ℕ) (n : ℕ) :
    ∏ i ∈ range n, (2 : ℝ) ^ f i = (2 : ℝ) ^ ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, sum_range_succ, pow_add, ih]

/-- For `l ≥ 4095`, explicit sum form of the indicator estimate: `∑_{j ≤ k} E_j · 2^j · ∏_{i < j} M_i ≤ 2 (l + 1)^3 · 2^{2 LL}`. -/
theorem sum_ind_le {l : ℕ} (hl : 4095 ≤ l) :
    ∑ j ∈ range (kk l + 1),
        (E l j : ℝ) * (2 : ℝ) ^ j * (∏ i ∈ range j, (2 : ℝ) ^ (2 * uu l i - ff (uu l i))) ≤
      2 * ((l : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (2 * LL l) := by
  have hterm : ∀ j ∈ range (kk l + 1),
      (E l j : ℝ) * (2 : ℝ) ^ j * (∏ i ∈ range j, (2 : ℝ) ^ (2 * uu l i - ff (uu l i))) ≤
        (6 : ℝ) ^ j * (2 : ℝ) ^ (2 * LL l) := by
    intro j hj
    have hjk : j ≤ kk l := by rw [mem_range] at hj; omega
    have hprod : ∏ i ∈ range j, (2 : ℝ) ^ (2 * uu l i - ff (uu l i)) =
        (2 : ℝ) ^ (∑ i ∈ range j, (2 * uu l i - ff (uu l i))) :=
      prod_two_pow_eq (fun i => 2 * uu l i - ff (uu l i)) j
    have hsum : (∑ i ∈ range j, ff (uu l i)) + (∑ i ∈ range j, (2 * uu l i - ff (uu l i))) =
        2 * ∑ i ∈ range j, uu l i := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hik : i ≤ kk l := by rw [mem_range] at hi; omega
      have hf := ff_le ((ratios hl).le i hik)
      omega
    have hpre : ∑ i ∈ range j, uu l i ≤ LL l := by
      rw [sum_uu_lt j hjk, ← pre_kk hl]
      exact pre_mono l hjk
    rw [E_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, hprod]
    calc (3 : ℝ) ^ j * (2 : ℝ) ^ (∑ i ∈ range j, ff (uu l i)) * (2 : ℝ) ^ j *
            (2 : ℝ) ^ (∑ i ∈ range j, (2 * uu l i - ff (uu l i)))
        = ((3 : ℝ) * 2) ^ j *
            ((2 : ℝ) ^ (∑ i ∈ range j, ff (uu l i)) *
              (2 : ℝ) ^ (∑ i ∈ range j, (2 * uu l i - ff (uu l i)))) := by rw [mul_pow]; ring
      _ = (6 : ℝ) ^ j * (2 : ℝ) ^ (2 * ∑ i ∈ range j, uu l i) := by
          rw [show (3 : ℝ) * 2 = 6 by norm_num, ← pow_add, hsum]
      _ ≤ (6 : ℝ) ^ j * (2 : ℝ) ^ (2 * LL l) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hgeom : ∑ j ∈ range (kk l + 1), (6 : ℝ) ^ j ≤ 2 * (6 : ℝ) ^ kk l := by
    rw [geom_sum_eq (by norm_num)]
    have h0 : (1 : ℝ) ≤ (6 : ℝ) ^ kk l := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith
  have h6 : (6 : ℝ) ^ kk l ≤ ((l : ℝ) + 1) ^ 3 := by
    have hnat : 6 ^ kk l ≤ (l + 1) ^ 3 := by
      calc 6 ^ kk l ≤ (2 ^ 3) ^ kk l := Nat.pow_le_pow_left (by norm_num) _
        _ = (2 ^ kk l) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (l + 1) ^ 3 := Nat.pow_le_pow_left (two_pow_kk_le l) 3
    exact_mod_cast hnat
  calc ∑ j ∈ range (kk l + 1),
          (E l j : ℝ) * (2 : ℝ) ^ j * (∏ i ∈ range j, (2 : ℝ) ^ (2 * uu l i - ff (uu l i)))
      ≤ ∑ j ∈ range (kk l + 1), (6 : ℝ) ^ j * (2 : ℝ) ^ (2 * LL l) := sum_le_sum hterm
    _ = (∑ j ∈ range (kk l + 1), (6 : ℝ) ^ j) * (2 : ℝ) ^ (2 * LL l) := (sum_mul _ _ _).symm
    _ ≤ (2 * (6 : ℝ) ^ kk l) * (2 : ℝ) ^ (2 * LL l) := by gcongr
    _ ≤ (2 * ((l : ℝ) + 1) ^ 3) * (2 : ℝ) ^ (2 * LL l) := by gcongr
    _ = 2 * ((l : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (2 * LL l) := by ring

/-- This result holds under the hypotheses of `Graded.Prop21.indVol_times_log_le_one`. Exact headroom lemma with constant `1`: `(l + 1)^4 * (l + 3) * 2^(2 * LL l) ≤ 2^l`. -/
lemma indVol_times_log_le_one {l : ℕ} (hl : 4095 ≤ l) :
    ((l : ℝ) + 1) ^ 4 * ((l : ℝ) + 3) * (2 : ℝ) ^ (2 * LL l) ≤ (2 : ℝ) ^ l := by
  suffices hnat : (l + 1) ^ 4 * (l + 3) * 2 ^ (2 * LL l) ≤ 2 ^ l by
    exact_mod_cast hnat
  set m := Nat.log 2 (l + 1) with hm
  have hml : 315 * (m + 1) ≤ l := log_mul_le hl
  have hlt : l + 1 ≤ 2 ^ (m + 1) := (Nat.lt_pow_succ_log_self (by norm_num) (l + 1)).le
  have hm12 : 12 ≤ m := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hLL := LL_le l
  have hexp : 2 * LL l + 1 + 5 * (m + 1) ≤ l := by omega
  calc (l + 1) ^ 4 * (l + 3) * 2 ^ (2 * LL l)
      ≤ (l + 1) ^ 4 * (2 * (l + 1)) * 2 ^ (2 * LL l) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * (l + 1) ^ 5 * 2 ^ (2 * LL l) := by ring
    _ ≤ 2 * (2 ^ (m + 1)) ^ 5 * 2 ^ (2 * LL l) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hlt 5))
    _ = 2 ^ (2 * LL l + 1 + 5 * (m + 1)) := by
        rw [← pow_mul, mul_comm (m + 1) 5, pow_add, pow_add, pow_one]; ring
    _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hexp

/-- This result holds under the hypotheses of `Graded.Prop21.indVol_times_log_le`. **Indicator volume × log factor:** `∃ C_I ≥ 1, (l+1)^4 (l+3) 2^{2 LL} ≤ C_I · 2^l`. -/
theorem indVol_times_log_le :
    ∃ C_I : ℝ, 1 ≤ C_I ∧ ∀ (l : ℕ) (_hl : 4095 ≤ l),
      ((l : ℝ) + 1) ^ 4 * ((l : ℝ) + 3) * (2 : ℝ) ^ (2 * LL l) ≤ C_I * (2 : ℝ) ^ l :=
  ⟨1, le_rfl, fun _ hl => by simpa using indVol_times_log_le_one hl⟩

/-- This result holds under the hypotheses of `Graded.Prop21.poly_two_pow_LL_le`. Generic polynomial × `2^(2 * LL l)` bound for any fixed degree `p : ℕ`. -/
theorem poly_two_pow_LL_le (p : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) (_hl : 4095 ≤ l),
      ((l : ℝ) + 1) ^ p * (2 : ℝ) ^ (2 * LL l) ≤ C * (2 : ℝ) ^ l := by
  set K := p * (50 * p + 4) + 1 with hK
  refine ⟨(2 : ℝ) ^ K, one_le_pow₀ (by norm_num), fun l hl => ?_⟩
  suffices hnat : (l + 1) ^ p * 2 ^ (2 * LL l) ≤ 2 ^ K * 2 ^ l by
    exact_mod_cast hnat
  set m := Nat.log 2 (l + 1) with hm
  have hm1 : 2 ^ m ≤ l + 1 := Nat.pow_log_le_self 2 (by omega)
  have hlt : l + 1 ≤ 2 ^ (m + 1) := (Nat.lt_pow_succ_log_self (by norm_num) (l + 1)).le
  have hlin := linear_le_two_pow_add (50 * p) m
  have hlin' : 50 * (p * (m + 1)) ≤ 2 ^ m + 50 * (p * (50 * p + 4)) := by
    have e1 : (50 * p) * (m + 1) = 50 * (p * (m + 1)) := by ring
    have e2 : (50 * p) * (50 * p + 4) = 50 * (p * (50 * p + 4)) := by ring
    omega
  have hLL := LL_le l
  have hexp : p * (m + 1) + 2 * LL l ≤ K + l := by omega
  calc (l + 1) ^ p * 2 ^ (2 * LL l)
      ≤ (2 ^ (m + 1)) ^ p * 2 ^ (2 * LL l) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlt p)
    _ = 2 ^ (p * (m + 1) + 2 * LL l) := by rw [← pow_mul, mul_comm (m + 1) p, ← pow_add]
    _ ≤ 2 ^ (K + l) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = 2 ^ K * 2 ^ l := pow_add 2 K l

/-! ### 4. Routing-setting CNOT sum & read bits -/

lemma routingTerm_nonneg (l j : ℕ) : 0 ≤ routingTerm l j := by
  unfold routingTerm; positivity

lemma routingTerm_sq (l j : ℕ) :
    routingTerm l j ^ 2 =
      16 * (uu l j : ℝ) ^ 4 * (9 : ℝ) ^ (j + 1) *
        (2 : ℝ) ^ (2 * (∑ i ∈ range (j + 1), ff (uu l i)) +
          3 * (2 * uu l j - ff (uu l j)) + ff (uu l (j + 1))) := by
  unfold routingTerm
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), E_eq, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, mul_pow, ← pow_mul (3 : ℝ),
      show (3 : ℝ) ^ ((j + 1) * 2) = (9 : ℝ) ^ (j + 1) by
        rw [mul_comm, pow_mul]; norm_num,
      ← pow_mul (2 : ℝ), mul_comm _ 2, ← pow_mul (2 : ℝ), mul_comm _ 2,
      pow_add, pow_add, show 3 * (2 * uu l j - ff (uu l j)) =
        2 * (2 * uu l j - ff (uu l j)) + (2 * uu l j - ff (uu l j)) by omega,
      pow_add]
  ring

lemma routing_lin_comb_le {l : ℕ} (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) :
    4 * (18 * pre l j + 75 * uu l j + 9 * uu l (j + 1)) ≤ 111 * l + 12540 := by
  have hLL := LL_le l
  rcases Nat.lt_or_ge (j + 1) (kk l) with hlt | hge
  · have hp1 : pre l j + uu l j = pre l (j + 1) := by
      rw [← sum_uu_lt (j + 1) (by omega), sum_range_succ, sum_uu_lt j hj.le]
    have hp2 : pre l (j + 1) + uu l (j + 1) = pre l (j + 2) := by
      rw [← sum_uu_lt (j + 2) (by omega), sum_range_succ, sum_uu_lt (j + 1) (by omega)]
    have hple : pre l (j + 2) ≤ LL l := by rw [← pre_kk hl]; exact pre_mono l (by omega)
    have hlo := (ratios hl).lo j hj
    omega
  · have hjeq : j = kk l - 1 := by omega
    have hjsucc : j + 1 = kk l := by omega
    have hp1 : pre l j + uu l j = LL l := by
      rw [← pre_kk hl, ← sum_uu_lt (kk l) le_rfl, ← hjsucc, sum_range_succ, sum_uu_lt j hj.le]
    have hpred := (uu_pred_kk hl).2
    rw [← hjeq] at hpred
    have huk : uu l (j + 1) = l - LL l - bexp l := by
      rw [hjsucc]; unfold uu; rw [if_neg (lt_irrefl _)]
    have hbl := bexp_lt hl
    omega

lemma routing_1560_le (m : ℕ) : 1560 * (m + 1) ≤ 2 ^ m + 23400 := by
  rcases Nat.lt_or_ge m 15 with h | h
  · exact (show 1560 * (m + 1) ≤ 23400 by omega).trans (Nat.le_add_left _ _)
  · have htail : ∀ i : ℕ, 1560 * (16 + i) ≤ 2 ^ (15 + i) := by
      intro i
      induction i with
      | zero => norm_num
      | succ i ih =>
        calc 1560 * (16 + (i + 1)) ≤ 2 * (1560 * (16 + i)) := by omega
          _ ≤ 2 * 2 ^ (15 + i) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (15 + (i + 1)) := by
            rw [show 15 + (i + 1) = (15 + i) + 1 by omega, pow_succ]; ring
    have h1 := htail (m - 15)
    rw [show 16 + (m - 15) = m + 1 by omega, show 15 + (m - 15) = m by omega] at h1
    omega

lemma kk_mul_routingTerm_le {l : ℕ} (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) :
    (kk l : ℝ) * routingTerm l j ≤ (2 : ℝ) ^ 326 * (2 : ℝ) ^ l := by
  set m := Nat.log 2 (l + 1) with hm
  have hm1 : 2 ^ m ≤ l + 1 := Nat.pow_log_le_self 2 (by omega)
  have hlt : l + 1 ≤ 2 ^ (m + 1) := (Nat.lt_pow_succ_log_self (by norm_num) (l + 1)).le
  have hkm : kk l ≤ m := kk_le_log l
  set X := 2 * (∑ i ∈ range (j + 1), ff (uu l i)) +
      3 * (2 * uu l j - ff (uu l j)) + ff (uu l (j + 1)) with hX
  have hf_le : ff (uu l j) ≤ uu l j := ff_le ((ratios hl).le j hj.le)
  have hXeq : X + ff (uu l j) =
      2 * (∑ i ∈ range j, ff (uu l i)) + 6 * uu l j + ff (uu l (j + 1)) := by
    rw [hX, sum_range_succ]
    omega
  have h14X : 14 * X ≤ 18 * pre l j + 75 * uu l j + 9 * uu l (j + 1) + 250 * j + 13 := by
    have hsumf : 14 * ∑ i ∈ range j, ff (uu l i) ≤ 9 * pre l j + 125 * j := by
      have h1 : ∑ i ∈ range j, (14 * ff (uu l i)) ≤ ∑ i ∈ range j, (9 * uu l i + 125) :=
        sum_le_sum fun i _ => ff_lt (uu l i)
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul,
          sum_uu_lt j hj.le] at h1
      omega
    have hfj := le_ff (uu l j)
    have hfj1 := ff_lt (uu l (j + 1))
    omega
  have hlin := routing_lin_comb_le hl hj
  have h1560 := routing_1560_le m
  have hexp56 : 56 * (8 + 10 * (m + 1) + X) ≤ 112 * (l + 326) := by omega
  have hpref_nat : 16 * uu l j ^ 4 * 9 ^ (j + 1) * kk l ^ 2 ≤ 2 ^ (8 + 10 * (m + 1)) := by
    have hu : uu l j ≤ 2 ^ (m + 1) := (uu_le_l hl hj.le).trans (by omega)
    have hk2 : kk l ≤ 2 ^ (m + 1) := by
      have : kk l < 2 ^ kk l := Nat.lt_two_pow_self
      have := two_pow_kk_le l
      omega
    have h9 : 9 ^ (j + 1) ≤ 2 ^ (4 + 4 * (m + 1)) := by
      rw [pow_succ']
      calc 9 * 9 ^ j ≤ 16 * (2 ^ 4) ^ j :=
            Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) j)
        _ = 2 ^ 4 * (2 ^ j) ^ 4 := by rw [← pow_mul, mul_comm 4 j, pow_mul]; norm_num
        _ ≤ 2 ^ 4 * (2 ^ kk l) ^ 4 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hj.le) 4)
        _ ≤ 2 ^ 4 * (2 ^ (m + 1)) ^ 4 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((two_pow_kk_le l).trans hlt) 4)
        _ = 2 ^ (4 + 4 * (m + 1)) := by rw [← pow_mul, mul_comm (m + 1) 4, ← pow_add]
    calc 16 * uu l j ^ 4 * 9 ^ (j + 1) * kk l ^ 2
        ≤ 2 ^ 4 * (2 ^ (m + 1)) ^ 4 * 2 ^ (4 + 4 * (m + 1)) * (2 ^ (m + 1)) ^ 2 := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num)
            (Nat.pow_le_pow_left hu 4)) h9) (Nat.pow_le_pow_left hk2 2)
      _ = 2 ^ (8 + 10 * (m + 1)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
          exact congrArg (2 ^ ·) (by omega)
  have hprefR : (kk l : ℝ) ^ 2 * (16 * (uu l j : ℝ) ^ 4 * (9 : ℝ) ^ (j + 1)) ≤
      (2 : ℝ) ^ (8 + 10 * (m + 1)) := by
    have hcast : (16 * (uu l j : ℝ) ^ 4 * (9 : ℝ) ^ (j + 1) * (kk l : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (8 + 10 * (m + 1)) := by exact_mod_cast hpref_nat
    linarith
  have hsq : ((kk l : ℝ) * routingTerm l j) ^ 2 ≤ (2 : ℝ) ^ (8 + 10 * (m + 1) + X) := by
    rw [mul_pow, routingTerm_sq, pow_add (2 : ℝ) (8 + 10 * (m + 1)) X]
    calc (kk l : ℝ) ^ 2 * (16 * (uu l j : ℝ) ^ 4 * (9 : ℝ) ^ (j + 1) * (2 : ℝ) ^ X)
        = ((kk l : ℝ) ^ 2 * (16 * (uu l j : ℝ) ^ 4 * (9 : ℝ) ^ (j + 1))) * (2 : ℝ) ^ X := by ring
      _ ≤ (2 : ℝ) ^ (8 + 10 * (m + 1)) * (2 : ℝ) ^ X := by gcongr
  have hpow112 : ((kk l : ℝ) * routingTerm l j) ^ 112 ≤ ((2 : ℝ) ^ 326 * (2 : ℝ) ^ l) ^ 112 := by
    calc ((kk l : ℝ) * routingTerm l j) ^ 112
        = (((kk l : ℝ) * routingTerm l j) ^ 2) ^ 56 := by rw [← pow_mul]
      _ ≤ ((2 : ℝ) ^ (8 + 10 * (m + 1) + X)) ^ 56 := pow_le_pow_left₀ (by positivity) hsq 56
      _ = (2 : ℝ) ^ (56 * (8 + 10 * (m + 1) + X)) := by rw [← pow_mul, mul_comm _ 56]
      _ ≤ (2 : ℝ) ^ (112 * (l + 326)) := pow_le_pow_right₀ (by norm_num) hexp56
      _ = ((2 : ℝ) ^ 326 * (2 : ℝ) ^ l) ^ 112 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]
          exact congrArg ((2 : ℝ) ^ ·) (by ring)
  have hnn : 0 ≤ (kk l : ℝ) * routingTerm l j :=
    mul_nonneg (Nat.cast_nonneg _) (routingTerm_nonneg l j)
  exact (pow_le_pow_iff_left₀ hnn (by positivity) (by norm_num : 112 ≠ 0)).1 hpow112

/-- This result holds under the hypotheses of `Graded.Prop21.routing_cnot_sum_le`. **Routing-setting CNOT sum:** directly bounded by `C_M * 2 ^ l`. -/
theorem routing_cnot_sum_le :
    ∃ C_M : ℝ, 1 ≤ C_M ∧ ∀ (l : ℕ) (_hl : 4095 ≤ l),
      ∑ j ∈ range (kk l),
        (E l (j + 1) : ℝ) * (2 : ℝ) ^ (2 * uu l j - ff (uu l j)) *
          Real.sqrt ((2 : ℝ) ^ (2 * uu l j - ff (uu l j)) *
            (4 * (2 * ((uu l j : ℝ) ^ 2)) ^ 2 * (2 : ℝ) ^ ff (uu l (j + 1)))) ≤
        C_M * (2 : ℝ) ^ l := by
  refine ⟨(2 : ℝ) ^ 326, one_le_pow₀ (by norm_num), fun l hl => ?_⟩
  have hkpos : (0 : ℝ) < kk l := by
    have := one_le_kk hl
    exact_mod_cast (by omega : 0 < kk l)
  have hmul : (kk l : ℝ) * ∑ j ∈ range (kk l), routingTerm l j ≤
      (kk l : ℝ) * ((2 : ℝ) ^ 326 * (2 : ℝ) ^ l) := by
    rw [mul_sum]
    calc ∑ j ∈ range (kk l), (kk l : ℝ) * routingTerm l j
        ≤ ∑ _j ∈ range (kk l), ((2 : ℝ) ^ 326 * (2 : ℝ) ^ l) :=
          sum_le_sum fun j hj => kk_mul_routingTerm_le hl (mem_range.1 hj)
      _ = (kk l : ℝ) * ((2 : ℝ) ^ 326 * (2 : ℝ) ^ l) := by
          rw [sum_const, card_range, nsmul_eq_mul]
  exact le_of_mul_le_mul_left hmul hkpos

/-- This result holds under the hypotheses of `Graded.Prop21.routing_M_sum_le`. Simpler `∑_{j < k} E_{j+1} * M_j ≤ C_M * 2^l` corollary of `routing_cnot_sum_le`. -/
theorem routing_M_sum_le :
    ∃ C_M : ℝ, 1 ≤ C_M ∧ ∀ (l : ℕ) (_hl : 4095 ≤ l),
      ∑ j ∈ range (kk l), (E l (j + 1) : ℝ) * (2 : ℝ) ^ (2 * uu l j - ff (uu l j)) ≤
        C_M * (2 : ℝ) ^ l := by
  obtain ⟨C_M, hC, hsum⟩ := routing_cnot_sum_le
  refine ⟨C_M, hC, fun l hl => (sum_le_sum fun j hj => ?_).trans (hsum l hl)⟩
  have hu : (1 : ℝ) ≤ (uu l j : ℝ) := by
    have := (ratios hl).le j (mem_range.1 hj).le
    exact_mod_cast (by omega : 1 ≤ uu l j)
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * uu l j - ff (uu l j)) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ff (uu l (j + 1)) := one_le_pow₀ (by norm_num)
  have h2u : (1 : ℝ) ≤ 2 * (uu l j : ℝ) ^ 2 := by nlinarith
  have h3 : (1 : ℝ) ≤ 4 * (2 * ((uu l j : ℝ) ^ 2)) ^ 2 := by
    have : (1 : ℝ) ≤ (2 * (uu l j : ℝ) ^ 2) ^ 2 := one_le_pow₀ h2u
    linarith
  have hsq : 1 ≤ Real.sqrt ((2 : ℝ) ^ (2 * uu l j - ff (uu l j)) *
      (4 * (2 * ((uu l j : ℝ) ^ 2)) ^ 2 * (2 : ℝ) ^ ff (uu l (j + 1)))) := by
    rw [Real.one_le_sqrt]
    have h23 : 1 ≤ 4 * (2 * ((uu l j : ℝ) ^ 2)) ^ 2 * (2 : ℝ) ^ ff (uu l (j + 1)) :=
      one_le_mul_of_one_le_of_one_le h3 h2
    exact one_le_mul_of_one_le_of_one_le h1 h23
  have hpref : 0 ≤ (E l (j + 1) : ℝ) * (2 : ℝ) ^ (2 * uu l j - ff (uu l j)) := by positivity
  calc (E l (j + 1) : ℝ) * (2 : ℝ) ^ (2 * uu l j - ff (uu l j))
      = (E l (j + 1) : ℝ) * (2 : ℝ) ^ (2 * uu l j - ff (uu l j)) * 1 := (mul_one _).symm
    _ ≤ (E l (j + 1) : ℝ) * (2 : ℝ) ^ (2 * uu l j - ff (uu l j)) *
          Real.sqrt ((2 : ℝ) ^ (2 * uu l j - ff (uu l j)) *
            (4 * (2 * ((uu l j : ℝ) ^ 2)) ^ 2 * (2 : ℝ) ^ ff (uu l (j + 1)))) :=
        mul_le_mul_of_nonneg_left hsq hpref

/-- This result holds under the hypotheses of `Graded.Prop21.readBits_sum_le`. **Combined read-bits sum:** any nonnegative linear combination of the work sum,
routing-setting CNOT sum, and leaf/slot invocation cost is `≤ C_R * 2 ^ l`. -/
theorem readBits_sum_le (c1 c2 c3 : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) :
    ∃ C_R : ℝ, 1 ≤ C_R ∧ ∀ (l : ℕ) (_hl : 4095 ≤ l),
      c1 * (∑ j ∈ range (kk l + 1), B l j) +
        c2 * (∑ j ∈ range (kk l), routingTerm l j) +
        c3 * ((E l (kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 15) ≤ C_R * (2 : ℝ) ^ l := by
  obtain ⟨C_B, hCB, hB⟩ := sum_B_le
  obtain ⟨C_M, hCM, hM⟩ := routing_cnot_sum_le
  obtain ⟨C_E, hCE, hE⟩ := E_succ_poly_le
  refine ⟨max 1 (c1 * C_B + c2 * C_M + c3 * C_E), le_max_left _ _, fun l hl => ?_⟩
  have h1 := hB l hl
  have h2 : ∑ j ∈ range (kk l), routingTerm l j ≤ C_M * (2 : ℝ) ^ l := hM l hl
  have h3 := hE l hl
  have hd : (0 : ℝ) ≤ (2 : ℝ) ^ l := by positivity
  calc c1 * (∑ j ∈ range (kk l + 1), B l j) +
          c2 * (∑ j ∈ range (kk l), routingTerm l j) +
          c3 * ((E l (kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 15)
      ≤ c1 * (C_B * (2 : ℝ) ^ l) + c2 * (C_M * (2 : ℝ) ^ l) + c3 * (C_E * (2 : ℝ) ^ l) := by
        gcongr
    _ = (c1 * C_B + c2 * C_M + c3 * C_E) * (2 : ℝ) ^ l := by ring
    _ ≤ max 1 (c1 * C_B + c2 * C_M + c3 * C_E) * (2 : ℝ) ^ l :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hd

end Prop21

end Graded
