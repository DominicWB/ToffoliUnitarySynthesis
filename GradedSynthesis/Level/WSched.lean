import GradedSynthesis.Sec4.DepthBounds
import GradedSynthesis.Supply.PackedLayout
import GradedSynthesis.Round.Seeds

/-!
# Public data of the levels: exponents and counts (Sections 5.3 and 7)

Depth notation: the root has depth `0`, the last internal level has depth `k = kk l`, and the leaf
calls have depth `k + 1`. For `d = 2^l` with `l ≥ 4095` (`n = l + 1`) and `j ≤ k` put
`u_j = uu l j` (so `D_j = 2^{u_j}`) and `f_j = fc l j = ff u_j` (so `s_j = 2^{f_j}` colours,
Eq. (126)). The leaf dimension is `b = 2^{bexp l}` and a leaf string has `K = KL l = 21 b²` bits.

* `ae l j = a_j = 2 u_j − f_j`: each colour has `M_j = D_j²/s_j = 2^{a_j}` alternatives.
* `ce l j = ⌈log₂ u_j²⌉` and `qq l j = q_j = 2^{ce l j}`, the least power of two at least `u_j²`;
  `ee l j = e_j = 2 ce l j`, so `q_j² = 2^{e_j}`, and `ge l j = g_j = a_j − e_j`: the `M_j`
  alternatives form `G_j = M_j/q_j² = 2^{g_j}` groups of `q_j²` (Eq. (187)).
* `HH l j = H_j`: the number of identical triples of phase occurrences exposed by one program at
  depth `j`, `H_j = s_j` for `j < k` and `H_k = 2 s_k` (Section 7.1).
* `hv l j = h_j = (q_j² + 2 q_j) H_{j+1}` for `j < k` (Eq. (188)), and `hroot l = 3 H_0` for the
  root, which has a single group with `q = 1`.
* `alo l`, `ahi l`: the address split `a_k = ahi + alo` of the lookup at the last internal level,
  with `μ = 2^{alo}` a power of two nearest to `√(M_k/K)` on a logarithmic scale;
  `wk l = w_k = max (M_k/μ, μ K)` (Eq. (186)).
* `EE l j = E_j`: `E_0 = 1`, `E_{j+1} = 3 s_j E_j`, the invocations at depth `j` (Section 7.4).
* `II l j = I_j = Σ_{i<j} (a_i + 1)`: the internal label bits of an invocation at depth `j`, one
  cell label of `a_i` bits and one direction bit per level above it.

Main facts: `ee_le_ae`, `G_mul_qq_sq` and `qq_sq_dvd` (`G_j q_j² = M_j`), `sGq`
(`s_j G_j q_j² = D_j²`), `KL_le_M` (`K ≤ M_k`), `alo_spec`, `alo_add_ahi` and `wk_sq_le`
(`w_k² ≤ 2 M_k K`, Eq. (186)), `EE_eq`, `EE_two_pow_II` (`E_j 2^{I_j} = 6^j ∏_{i<j} D_i²`).
-/

namespace Graded.Level.Pub

open Finset Depth

variable {l : ℕ}

/-! ### Exponents -/

/-- The colour exponent `f_j = log₂ s_j` at depth `j`. -/
def fc (l j : ℕ) : ℕ := ff (uu l j)

/-- `a_j = 2 u_j − f_j`: each colour at depth `j` has `M_j = D_j²/s_j = 2^{a_j}` alternatives. -/
def ae (l j : ℕ) : ℕ := 2 * uu l j - fc l j

/-- `⌈log₂ u_j²⌉`, the exponent of the square side `q_j`. -/
def ce (l j : ℕ) : ℕ := Nat.clog 2 (uu l j ^ 2)

/-- The square side `q_j`: the least power of two at least `u_j²`. -/
def qq (l j : ℕ) : ℕ := 2 ^ ce l j

/-- `e_j = 2 ⌈log₂ u_j²⌉`, so that `q_j² = 2^{e_j}`. -/
def ee (l j : ℕ) : ℕ := 2 * ce l j

/-- `g_j = a_j − e_j`: the alternatives form `G_j = M_j / q_j² = 2^{g_j}` groups (Eq. (187)). -/
def ge (l j : ℕ) : ℕ := ae l j - ee l j

/-- `H_j`: the number of identical triples of phase occurrences exposed by one program at depth
`j`; `H_j = s_j` for `j < k` and `H_k = 2 s_k` (two lookups per leaf call). -/
def HH (l j : ℕ) : ℕ := if j < kk l then 2 ^ fc l j else 2 * 2 ^ fc l j

/-- `h_j = (q_j² + 2 q_j) H_{j+1}` (Eq. (188)): the phases needed by the selected group of one call
at depth `j < k`. -/
def hv (l j : ℕ) : ℕ := Supply.nEv (qq l j) (HH l (j + 1))

/-- The root has one group with `q = 1`, hence `h = 3 H_0` phases. -/
def hroot (l : ℕ) : ℕ := Supply.nEv 1 (HH l 0)

lemma u_ge (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) : 36 ≤ uu l j := (ratios hl).le j hj

lemma fc_le (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) : fc l j ≤ uu l j := ff_le (u_ge hl hj)

/-- `s_j M_j = D_j²`, as exponents. -/
lemma fc_add_ae (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) : fc l j + ae l j = 2 * uu l j := by
  have := fc_le hl hj
  unfold ae
  omega

lemma uu_le_ae (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) : uu l j ≤ ae l j := by
  have := fc_le hl hj
  unfold ae
  omega

/-- `q_j² ≤ M_j`, as exponents: `q_j²` divides `M_j`. -/
lemma ee_le_ae (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) : ee l j ≤ ae l j := by
  have := entry_bits_clog (u_ge hl hj)
  unfold ae ee ce fc
  omega

lemma ge_add_ee (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) : ge l j + ee l j = ae l j := by
  have := ee_le_ae hl hj
  unfold ge
  omega

lemma qq_mul_qq (l j : ℕ) : qq l j * qq l j = 2 ^ ee l j := by
  unfold qq ee
  rw [← pow_add, two_mul]

/-- `G_j q_j² = M_j`. -/
lemma G_mul_qq_sq (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) :
    2 ^ ge l j * qq l j ^ 2 = 2 ^ ae l j := by
  rw [sq, qq_mul_qq, ← pow_add, ge_add_ee hl hj]

/-- `q_j²` divides `M_j`. -/
lemma qq_sq_dvd (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) : qq l j ^ 2 ∣ 2 ^ ae l j :=
  ⟨2 ^ ge l j, by rw [← G_mul_qq_sq hl hj, Nat.mul_comm]⟩

lemma sq_le_qq (l j : ℕ) : uu l j ^ 2 ≤ qq l j := Nat.le_pow_clog (by norm_num) _

/-- `q_j` is the least power of two at least `u_j²`. -/
lemma qq_least (l j m : ℕ) (h : uu l j ^ 2 ≤ 2 ^ m) : qq l j ≤ 2 ^ m :=
  Nat.pow_le_pow_right (by norm_num) (Nat.clog_le_of_le_pow h)

lemma qq_pos (l j : ℕ) : 0 < qq l j := by unfold qq; positivity

lemma two_le_qq (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) : 2 ≤ qq l j := by
  have h1 := sq_le_qq l j
  have h2 := u_ge hl hj
  nlinarith

/-- `s_j G_j q_j² = D_j²`. -/
lemma sGq (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) :
    2 ^ fc l j * 2 ^ ge l j * 2 ^ ee l j = 2 ^ (2 * uu l j) := by
  rw [← pow_add, ← pow_add]
  have h1 := fc_add_ae hl hj
  have h2 := ge_add_ee hl hj
  congr 1
  omega

/-! ### Triples and events -/

lemma HH_of_lt {j : ℕ} (hj : j < kk l) : HH l j = 2 ^ fc l j := if_pos hj

lemma HH_kk (l : ℕ) : HH l (kk l) = 2 * 2 ^ fc l (kk l) := if_neg (lt_irrefl _)

lemma le_HH (l j : ℕ) : 2 ^ fc l j ≤ HH l j := by
  unfold HH
  split_ifs <;> omega

lemma HH_le (l j : ℕ) : HH l j ≤ 2 * 2 ^ fc l j := by
  unfold HH
  split_ifs <;> omega

lemma HH_pos (l j : ℕ) : 0 < HH l j := lt_of_lt_of_le (by positivity) (le_HH l j)

lemma hv_eq (l j : ℕ) : hv l j = HH l (j + 1) * (qq l j * qq l j + (qq l j + qq l j)) := rfl

lemma hv_pos (l j : ℕ) : 0 < hv l j := by
  rw [hv_eq]
  have := HH_pos l (j + 1)
  have := qq_pos l j
  positivity

/-- `q_j G_j h_j s_j = (q_j + 2) D_j² H_{j+1}`, i.e. `G_j h_j s_j = (1 + 2/q_j) D_j² H_{j+1}`. -/
lemma qq_G_hv (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) :
    qq l j * (2 ^ ge l j * hv l j) * 2 ^ fc l j =
      (qq l j + 2) * 2 ^ (2 * uu l j) * HH l (j + 1) := by
  rw [← sGq hl hj, ← qq_mul_qq, hv_eq]
  ring

/-- The root has `3 s_0` phases. -/
lemma hroot_eq (hl : 4095 ≤ l) : hroot l = 3 * 2 ^ fc l 0 := by
  have hk := one_le_kk hl
  unfold hroot
  rw [HH_of_lt (by omega : 0 < kk l)]
  simp only [Supply.nEv]
  ring

/-! ### The lookup at the last internal level (Eq. (186)) -/

/-- `log₂ μ`: `μ = 2^{alo}` is a power of two nearest to `√(M_k/K)` on a logarithmic scale
(`alo_spec`: `μ² K ≤ 2 M_k < 4 μ² K`). -/
def alo (l : ℕ) : ℕ := Nat.log 2 (2 ^ (ae l (kk l) + 1) / Round.KL l) / 2

/-- The high address bits of the lookup: `a_k = ahi + alo`, `M_k/μ = 2^{ahi}`. -/
def ahi (l : ℕ) : ℕ := ae l (kk l) - alo l

/-- **The lookup width** `w_k = max (M_k/μ, μ K)` at the last internal level (Eq. (186)). -/
def wk (l : ℕ) : ℕ := max (2 ^ ahi l) (2 ^ alo l * Round.KL l)

lemma uu_kk (l : ℕ) : uu l (kk l) = l - LL l - bexp l := by
  unfold uu
  rw [if_neg (lt_irrefl _)]

/-- `K ≤ M_k` (Section 7.1). -/
lemma KL_le_M (hl : 4095 ≤ l) : Round.KL l ≤ 2 ^ ae l (kk l) := by
  have h1 := uu_le_ae hl (le_refl (kk l))
  have h2 := uu_kk l
  have h3 := bexp_small hl
  have h4 := LL_le l
  have h5 : 2 * bexp l + 5 ≤ ae l (kk l) := by omega
  calc Round.KL l = 21 * (2 ^ bexp l) ^ 2 := rfl
    _ ≤ 2 ^ 5 * 2 ^ (2 * bexp l) := by rw [← pow_mul, mul_comm (bexp l)]; omega
    _ = 2 ^ (2 * bexp l + 5) := by rw [← pow_add, add_comm]
    _ ≤ 2 ^ ae l (kk l) := Nat.pow_le_pow_right (by norm_num) h5

lemma KL_pos (l : ℕ) : 0 < Round.KL l := by unfold Round.KL; positivity

/-- **The choice of `μ`**: `μ² K ≤ 2 M_k < 4 μ² K`, so `μ` is within a factor `√2` of
`√(M_k/K)`. -/
lemma alo_spec (hl : 4095 ≤ l) :
    2 ^ (2 * alo l) * Round.KL l ≤ 2 ^ (ae l (kk l) + 1) ∧
      2 ^ (ae l (kk l) + 1) < 4 * 2 ^ (2 * alo l) * Round.KL l := by
  have hK := KL_pos l
  have hKM := KL_le_M hl
  set A := ae l (kk l)
  set K := Round.KL l
  set N := 2 ^ (A + 1) / K with hN
  have hN2 : 2 ≤ N := by
    rw [hN, Nat.le_div_iff_mul_le hK]
    rw [pow_succ]
    omega
  have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h2 : N < 2 ^ (Nat.log 2 N).succ := Nat.lt_pow_succ_log_self (by norm_num) N
  have h3 : N * K ≤ 2 ^ (A + 1) := Nat.div_mul_le_self _ _
  have h4 : 2 ^ (A + 1) < N * K + K := Nat.lt_div_mul_add hK
  have ha : alo l = Nat.log 2 N / 2 := rfl
  have e1 : 2 * alo l ≤ Nat.log 2 N := by omega
  have e2 : (Nat.log 2 N).succ ≤ 2 * alo l + 2 := by omega
  have p1 : 2 ^ (2 * alo l) ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by norm_num) e1
  have p2 : 2 ^ (Nat.log 2 N).succ ≤ 2 ^ (2 * alo l + 2) := Nat.pow_le_pow_right (by norm_num) e2
  have p3 : 2 ^ (2 * alo l + 2) = 4 * 2 ^ (2 * alo l) := by rw [pow_add]; ring
  constructor
  · calc 2 ^ (2 * alo l) * K ≤ N * K := Nat.mul_le_mul_right _ (p1.trans h1)
      _ ≤ 2 ^ (A + 1) := h3
  · calc 2 ^ (A + 1) < (N + 1) * K := by rw [add_mul, one_mul]; exact h4
      _ ≤ 2 ^ (Nat.log 2 N).succ * K := Nat.mul_le_mul_right _ h2
      _ ≤ 2 ^ (2 * alo l + 2) * K := Nat.mul_le_mul_right _ p2
      _ = 4 * 2 ^ (2 * alo l) * K := by rw [p3]

lemma alo_le (hl : 4095 ≤ l) : alo l ≤ ae l (kk l) := by
  have h := (alo_spec hl).1
  have hK := KL_pos l
  have h2 : 2 ^ (2 * alo l) ≤ 2 ^ (ae l (kk l) + 1) :=
    le_trans (Nat.le_mul_of_pos_right _ hK) h
  have h3 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h2
  omega

/-- The address split of the lookup: `a_k = alo + ahi`. -/
lemma alo_add_ahi (hl : 4095 ≤ l) : alo l + ahi l = ae l (kk l) := by
  have := alo_le hl
  unfold ahi
  omega

/-- **Eq. (186)**: `w_k² ≤ 2 M_k K`. -/
theorem wk_sq_le (hl : 4095 ≤ l) : wk l ^ 2 ≤ 2 * 2 ^ ae l (kk l) * Round.KL l := by
  obtain ⟨h1, h2⟩ := alo_spec hl
  have hsplit := alo_add_ahi hl
  have hK := KL_pos l
  set A := ae l (kk l)
  set K := Round.KL l
  set X := 2 ^ alo l with hX
  set Y := 2 ^ ahi l with hY
  have hXY : X * Y = 2 ^ A := by rw [hX, hY, ← pow_add, hsplit]
  have hX2 : 2 ^ (2 * alo l) = X * X := by rw [hX, ← pow_add, two_mul]
  have hA1 : 2 ^ (A + 1) = 2 * 2 ^ A := by rw [pow_succ]; ring
  rw [hX2, hA1] at h1 h2
  have hXpos : 0 < X := by positivity
  have hYsq : Y ^ 2 ≤ 2 * 2 ^ A * K := by
    have key : Y * Y * (4 * (X * X)) < 2 * 2 ^ A * K * (4 * (X * X)) := by
      have e : Y * Y * (4 * (X * X)) = 2 * 2 ^ A * (2 * 2 ^ A) := by rw [← hXY]; ring
      rw [e]
      calc 2 * 2 ^ A * (2 * 2 ^ A) < 2 * 2 ^ A * (4 * (X * X) * K) :=
            Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = 2 * 2 ^ A * K * (4 * (X * X)) := by ring
    have := Nat.lt_of_mul_lt_mul_right key
    rw [sq]
    exact this.le
  have hXsq : (X * K) ^ 2 ≤ 2 * 2 ^ A * K := by
    calc (X * K) ^ 2 = X * X * K * K := by ring
      _ ≤ 2 * 2 ^ A * K := Nat.mul_le_mul_right _ h1
  unfold wk
  rcases le_total Y (X * K) with h | h
  · rw [max_eq_right h]; exact hXsq
  · rw [max_eq_left h]; exact hYsq

lemma wk_pos (l : ℕ) : 0 < wk l := lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-! ### Invocations and labels (Section 7.4) -/

/-- `E_j`, the number of invocations at depth `j` in one run: `E_0 = 1`, `E_{j+1} = 3 s_j E_j`. -/
def EE (l : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => 3 * 2 ^ fc l j * EE l j

@[simp] lemma EE_zero (l : ℕ) : EE l 0 = 1 := rfl

lemma EE_succ (l j : ℕ) : EE l (j + 1) = 3 * 2 ^ fc l j * EE l j := rfl

lemma EE_pos (l j : ℕ) : 0 < EE l j := by
  induction j with
  | zero => simp
  | succ j ih => rw [EE_succ]; positivity

lemma EE_le_succ (l j : ℕ) : EE l j ≤ EE l (j + 1) := by
  rw [EE_succ]
  have : 1 ≤ 3 * 2 ^ fc l j := by have := Nat.one_le_two_pow (n := fc l j); omega
  exact Nat.le_mul_of_pos_left _ (by omega)

lemma EE_mono (l : ℕ) {i j : ℕ} (h : i ≤ j) : EE l i ≤ EE l j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (EE_le_succ l j)

/-- `E_j = 3^j ∏_{i<j} s_i`. -/
lemma EE_eq (l j : ℕ) : EE l j = 3 ^ j * 2 ^ (∑ i ∈ range j, fc l i) := by
  induction j with
  | zero => simp
  | succ j ih => rw [EE_succ, ih, sum_range_succ, pow_succ, pow_add]; ring

/-- `I_j = Σ_{i<j} (a_i + 1)`: the internal label bits of an invocation at depth `j` (a cell label
of `a_i` bits and a direction bit per level above it). -/
def II (l j : ℕ) : ℕ := ∑ i ∈ range j, (ae l i + 1)

@[simp] lemma II_zero (l : ℕ) : II l 0 = 0 := by simp [II]

lemma II_succ (l j : ℕ) : II l (j + 1) = II l j + ae l j + 1 := by
  unfold II
  rw [sum_range_succ]
  ring

/-- `E_j 2^{I_j} = 6^j ∏_{i<j} D_i²` for `j ≤ k + 1`: each factor `s_i` in `E_j` cancels the
denominator of `M_i = D_i²/s_i`. -/
theorem EE_two_pow_II (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l + 1) :
    EE l j * 2 ^ II l j = 6 ^ j * 4 ^ (∑ i ∈ range j, uu l i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := fc_add_ae hl (j := j) (by omega)
    have e4 : (4 : ℕ) ^ uu l j = 2 ^ fc l j * 2 ^ ae l j := by
      rw [← pow_add, h2, pow_mul]
      norm_num
    calc EE l (j + 1) * 2 ^ II l (j + 1)
        = 6 * (2 ^ fc l j * 2 ^ ae l j) * (EE l j * 2 ^ II l j) := by
          rw [EE_succ, II_succ, pow_succ, pow_add]; ring
      _ = 6 ^ (j + 1) * 4 ^ (∑ i ∈ range (j + 1), uu l i) := by
          rw [h1, ← e4, sum_range_succ, pow_add 4, pow_succ 6]; ring

end Graded.Level.Pub
