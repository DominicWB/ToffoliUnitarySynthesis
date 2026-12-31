import GradedSynthesis.Level.WWork

/-!
# Indicators, time slots, decoders and routers (Eqs. (209)–(211) and Section 7.4)

For `l ≥ 4095` (`d = 2^l`, `n = l + 1`, `L = ⌊(49/100) l⌋`):

* **Indicators (Eq. (210))**: an invocation at depth `j` retains `I_j = Σ_{i<j} (a_i + 1)` label
  bits, so it forms at most `2^{I_j}` indicators. `EE_two_pow_II_le`: `E_j 2^{I_j} ≤ n³ 4^L` for
  `j ≤ k`, since `E_j 2^{I_j} = 6^j (d/z_j)²` and `z_j ≥ z_k = d/2^L`. `sum_labels_le`:
  `Σ_{1 ≤ j ≤ k} E_j 2^{I_j} ≤ n⁴ 4^L`; `sum_labels_le_rpow`: `≤ n⁴ d^{98/100}`;
  `two_pow_II_le`, `two_pow_II_le_rpow`: `max_j 2^{I_j} ≤ n⁴ d^{98/100}`; `sum_labels_le_d`:
  `≤ d`.
* **Time slots**: `EE_last_pow_le`: `E_{k+1}^{14} ≤ (2n)^{148} (d/b)^9`, and
  `EE_last_le_rpow`: `E_{k+1} ≤ (2n)^{11} (d/b)^{9/14}`. `sum_slots_poly_le`: for every fixed
  `c'` there is `C` with `(Σ_{j ≤ k} E_j s_j) n^{c'} ≤ C d`: polynomial local work per colour slot
  is `O(d)` in total.
* **Decoders and routers (Section 7.4)**: `sum_decoders_le`:
  `Σ_{j<k} E_{j+1} (G_j + q_j² + k_j 2^{k_j}) ≤ C_W5 d`, `C_W5 = 2 + C_rt C_W2`, where `k_j` is the
  number of routing levels of `rt_j`; `rtRoot_le_d`: the root router is `O(d)`.
-/

namespace Graded.Level.Pub

open Finset Depth

variable {l : ℕ}

/-! ### Indicators (Eq. (210)) -/

/-- `Σ_{i<j} u_i ≤ L` for `j ≤ k`: the splits above the last internal level. -/
lemma sum_uu_le_LL (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) : ∑ i ∈ range j, uu l i ≤ LL l := by
  have hs := sum_uu_range hl j (by omega)
  have h2 : pre l j ≤ LL l := by rw [← pre_kk hl]; exact pre_mono l hj
  have hz : zexp l j = l - pre l j := by unfold zexp; rw [if_pos hj]
  have h3 := LL_le l
  omega

/-- `6^j ≤ n³` for `j ≤ k`. -/
lemma six_pow_le (l : ℕ) {j : ℕ} (hj : j ≤ kk l) : 6 ^ j ≤ (l + 1) ^ 3 := by
  calc 6 ^ j ≤ 8 ^ j := Nat.pow_le_pow_left (by norm_num) j
    _ = (2 ^ j) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ (2 ^ kk l) ^ 3 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hj) 3
    _ ≤ (l + 1) ^ 3 := Nat.pow_le_pow_left (two_pow_kk_le l) 3

/-- `E_j 2^{I_j} ≤ n³ 4^L` for `j ≤ k`. -/
theorem EE_two_pow_II_le (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) :
    EE l j * 2 ^ II l j ≤ (l + 1) ^ 3 * 4 ^ LL l := by
  rw [EE_two_pow_II hl (by omega)]
  exact Nat.mul_le_mul (six_pow_le l hj)
    (Nat.pow_le_pow_right (by norm_num) (sum_uu_le_LL hl hj))

/-- `k ≤ n`. -/
lemma kk_le (l : ℕ) : kk l ≤ l + 1 := by
  have h1 := two_pow_kk_le l
  have h2 : kk l < 2 ^ kk l := Nat.lt_two_pow_self
  omega

/-- **Eq. (210)**: the indicators of all intervals, `Σ_{1 ≤ j ≤ k} E_j 2^{I_j} ≤ n⁴ 4^L`. -/
theorem sum_labels_le (hl : 4095 ≤ l) :
    ∑ j ∈ Icc 1 (kk l), EE l j * 2 ^ II l j ≤ (l + 1) ^ 4 * 4 ^ LL l := by
  have h := sum_le_card_nsmul (Icc 1 (kk l)) (fun j => EE l j * 2 ^ II l j)
    ((l + 1) ^ 3 * 4 ^ LL l) fun j hj => EE_two_pow_II_le hl (mem_Icc.1 hj).2
  rw [Nat.card_Icc, smul_eq_mul] at h
  have hk := kk_le l
  calc ∑ j ∈ Icc 1 (kk l), EE l j * 2 ^ II l j ≤ (kk l + 1 - 1) * ((l + 1) ^ 3 * 4 ^ LL l) := h
    _ ≤ (l + 1) * ((l + 1) ^ 3 * 4 ^ LL l) := Nat.mul_le_mul_right _ (by omega)
    _ = (l + 1) ^ 4 * 4 ^ LL l := by ring

/-- **Eq. (210), with `d^{98/100}`**: `Σ_{1 ≤ j ≤ k} E_j 2^{I_j} ≤ n⁴ d^{98/100}`. -/
theorem sum_labels_le_rpow (hl : 4095 ≤ l) :
    ((∑ j ∈ Icc 1 (kk l), EE l j * 2 ^ II l j : ℕ) : ℝ) ≤
      ((l : ℝ) + 1) ^ 4 * ((2 : ℝ) ^ l) ^ ((98 : ℝ) / 100) := by
  have h : ((∑ j ∈ Icc 1 (kk l), EE l j * 2 ^ II l j : ℕ) : ℝ) ≤
      (((l + 1) ^ 4 * 4 ^ LL l : ℕ) : ℝ) := by exact_mod_cast sum_labels_le hl
  push_cast at h
  calc _ ≤ ((l : ℝ) + 1) ^ 4 * (4 : ℝ) ^ LL l := by push_cast; exact h
    _ ≤ ((l : ℝ) + 1) ^ 4 * ((2 : ℝ) ^ l) ^ ((98 : ℝ) / 100) := by
        gcongr
        exact four_pow_LL_le_rpow l

/-- **The largest indicator set**: `2^{I_j} ≤ n⁴ 4^L` for `j ≤ k`. -/
theorem two_pow_II_le (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) :
    2 ^ II l j ≤ (l + 1) ^ 4 * 4 ^ LL l := by
  have h := EE_two_pow_II_le hl hj
  have h1 := EE_pos l j
  calc 2 ^ II l j ≤ EE l j * 2 ^ II l j := Nat.le_mul_of_pos_left _ h1
    _ ≤ (l + 1) ^ 3 * 4 ^ LL l := h
    _ ≤ (l + 1) ^ 4 * 4 ^ LL l :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))

/-- `max_j 2^{I_j} ≤ n⁴ d^{98/100}`. -/
theorem two_pow_II_le_rpow (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) :
    ((2 ^ II l j : ℕ) : ℝ) ≤ ((l : ℝ) + 1) ^ 4 * ((2 : ℝ) ^ l) ^ ((98 : ℝ) / 100) := by
  have h : ((2 ^ II l j : ℕ) : ℝ) ≤ (((l + 1) ^ 4 * 4 ^ LL l : ℕ) : ℝ) := by
    exact_mod_cast two_pow_II_le hl hj
  push_cast at h ⊢
  calc (2 : ℝ) ^ II l j ≤ ((l : ℝ) + 1) ^ 4 * (4 : ℝ) ^ LL l := h
    _ ≤ ((l : ℝ) + 1) ^ 4 * ((2 : ℝ) ^ l) ^ ((98 : ℝ) / 100) := by
        gcongr
        exact four_pow_LL_le_rpow l

/-- **Eq. (210), corollary**: `Σ_{1 ≤ j ≤ k} E_j 2^{I_j} ≤ d`. -/
theorem sum_labels_le_d (hl : 4095 ≤ l) : ∑ j ∈ Icc 1 (kk l), EE l j * 2 ^ II l j ≤ 2 ^ l :=
  (sum_labels_le hl).trans (pow_four_mul_le hl)

/-! ### Time slots -/

/-- **The number of time slots**: `E_{k+1}^{14} ≤ (2n)^{148} (d/b)^9`, since
`14 log₂ s_j ≤ 9 u_j + 125` and `Σ_{j ≤ k} u_j = log₂ (d/b)`. -/
theorem EE_last_pow_le (hl : 4095 ≤ l) :
    EE l (kk l + 1) ^ 14 ≤ (2 * (l + 1)) ^ 148 * 2 ^ (9 * (l - bexp l)) := by
  rw [EE_eq]
  set F := ∑ i ∈ range (kk l + 1), fc l i with hFdef
  have hF : 14 * F ≤ 9 * (l - bexp l) + 125 * (kk l + 1) := by
    have h1 : ∑ i ∈ range (kk l + 1), 14 * fc l i ≤ ∑ i ∈ range (kk l + 1), (9 * uu l i + 125) :=
      sum_le_sum fun i _ => by unfold fc; exact ff_lt (uu l i)
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul] at h1
    have h2 := sum_uu hl
    omega
  have h3 : (3 : ℕ) ^ 14 ≤ 2 ^ 23 := by norm_num
  have hA : 3 ^ ((kk l + 1) * 14) ≤ 2 ^ (23 * (kk l + 1)) := by
    rw [show (kk l + 1) * 14 = 14 * (kk l + 1) by ring, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left h3 _
  have hB : 2 ^ (F * 14) ≤ 2 ^ (125 * (kk l + 1) + 9 * (l - bexp l)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hC : 2 ^ (kk l + 1) ≤ 2 * (l + 1) := by
    rw [pow_succ]
    have := two_pow_kk_le l
    omega
  calc (3 ^ (kk l + 1) * 2 ^ F) ^ 14 = 3 ^ ((kk l + 1) * 14) * 2 ^ (F * 14) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 2 ^ (23 * (kk l + 1)) * 2 ^ (125 * (kk l + 1) + 9 * (l - bexp l)) := Nat.mul_le_mul hA hB
    _ = (2 ^ (kk l + 1)) ^ 148 * 2 ^ (9 * (l - bexp l)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring
    _ ≤ (2 * (l + 1)) ^ 148 * 2 ^ (9 * (l - bexp l)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hC _)

/-- **The number of time slots, `E_{k+1} = (d/b)^{9/14} poly(n)`**:
`E_{k+1} ≤ (2n)^{11} (d/b)^{9/14}`. -/
theorem EE_last_le_rpow (hl : 4095 ≤ l) :
    (EE l (kk l + 1) : ℝ) ≤ (2 * ((l : ℝ) + 1)) ^ 11 * ((2 : ℝ) ^ (l - bexp l)) ^ ((9 : ℝ) / 14) := by
  have h : ((EE l (kk l + 1) ^ 14 : ℕ) : ℝ) ≤
      (((2 * (l + 1)) ^ 148 * 2 ^ (9 * (l - bexp l)) : ℕ) : ℝ) := by
    exact_mod_cast EE_last_pow_le hl
  push_cast at h
  set D := (2 : ℝ) ^ (l - bexp l) with hD
  have hD0 : 0 ≤ D := by positivity
  have hn : (1 : ℝ) ≤ 2 * ((l : ℝ) + 1) := by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith
  have hpow : (D ^ ((9 : ℝ) / 14)) ^ 14 = D ^ 9 := by
    rw [← Real.rpow_natCast (D ^ ((9 : ℝ) / 14)), ← Real.rpow_mul hD0]
    norm_num
  have h2 : (2 : ℝ) ^ (9 * (l - bexp l)) = D ^ 9 := by rw [hD, ← pow_mul, mul_comm]
  apply le_of_pow_le_pow_left₀ (by norm_num : (14 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, hpow, ← pow_mul]
  calc (EE l (kk l + 1) : ℝ) ^ 14 ≤ (2 * ((l : ℝ) + 1)) ^ 148 * 2 ^ (9 * (l - bexp l)) := h
    _ = (2 * ((l : ℝ) + 1)) ^ 148 * D ^ 9 := by rw [h2]
    _ ≤ (2 * ((l : ℝ) + 1)) ^ (11 * 14) * D ^ 9 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by norm_num)) (by positivity)

/-- `E_j s_j ≤ E_{k+1}` for `j ≤ k`. -/
lemma EE_mul_s_le (l : ℕ) {j : ℕ} (hj : j ≤ kk l) : EE l j * 2 ^ fc l j ≤ EE l (kk l + 1) := by
  calc EE l j * 2 ^ fc l j ≤ EE l (j + 1) := by
        rw [EE_succ]
        calc EE l j * 2 ^ fc l j ≤ 3 * (EE l j * 2 ^ fc l j) := Nat.le_mul_of_pos_left _ (by norm_num)
          _ = 3 * 2 ^ fc l j * EE l j := by ring
    _ ≤ EE l (kk l + 1) := EE_mono l (by omega)

/-- **Polynomial local terms are `O(d)`**: for every fixed `c'` there is `C` with
`(Σ_{j ≤ k} E_j s_j) n^{c'} ≤ C d` for all `l ≥ 4095`. -/
theorem sum_slots_poly_le (c' : ℕ) :
    ∃ C : ℕ, ∀ l, 4095 ≤ l → (∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j) * (l + 1) ^ c' ≤
      C * 2 ^ l := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 ^ 148 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = 14 * c' + 162 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = 2 ^ (p + 1) * Nat.factorial p := ⟨_, rfl⟩
  refine ⟨A * B, fun l hl => ?_⟩
  have hS : ∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j ≤ (l + 1) * EE l (kk l + 1) := by
    have h := sum_le_card_nsmul (range (kk l + 1)) (fun j => EE l j * 2 ^ fc l j) (EE l (kk l + 1))
      fun j hj => EE_mul_s_le l (by have := mem_range.1 hj; omega)
    rw [card_range, smul_eq_mul] at h
    have h1 : kk l + 1 ≤ l + 1 := by
      have h2 := two_pow_kk_le l
      have h3 : kk l < 2 ^ kk l := Nat.lt_two_pow_self
      omega
    exact h.trans (Nat.mul_le_mul_right _ h1)
  have hE := EE_last_pow_le hl
  have hpoly : (l + 1) ^ p ≤ B * 2 ^ l := by rw [hB]; exact poly_le_two_pow p l
  -- `(n^{c'+1} E_{k+1})^{14} ≤ 2^{148} n^p 2^{9l} ≤ C (2^l)^{14}`
  set n := l + 1 with hn
  set E := EE l (kk l + 1) with hEdef
  have hb : 9 * (l - bexp l) ≤ 9 * l := by omega
  have e1 : (n ^ (c' + 1) * E) ^ 14 = n ^ (14 * c' + 14) * E ^ 14 := by
    rw [mul_pow, ← pow_mul]
    ring_nf
  have e2 : (2 * n) ^ 148 = A * n ^ 148 := by rw [mul_pow, hA]
  have e3 : n ^ (14 * c' + 14) * n ^ 148 = n ^ p := by rw [← pow_add, hp]
  have e4 : (2 : ℕ) ^ l * 2 ^ (9 * l) ≤ (2 ^ l) ^ 14 := by
    rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have key : (n ^ (c' + 1) * E) ^ 14 ≤ (A * B) * (2 ^ l) ^ 14 := by
    calc (n ^ (c' + 1) * E) ^ 14 = n ^ (14 * c' + 14) * E ^ 14 := e1
      _ ≤ n ^ (14 * c' + 14) * ((2 * n) ^ 148 * 2 ^ (9 * l)) :=
          Nat.mul_le_mul_left _ (hE.trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by norm_num) hb)))
      _ = A * (n ^ (14 * c' + 14) * n ^ 148) * 2 ^ (9 * l) := by rw [e2]; ring
      _ = A * n ^ p * 2 ^ (9 * l) := by rw [e3]
      _ ≤ A * (B * 2 ^ l) * 2 ^ (9 * l) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpoly)
      _ = (A * B) * (2 ^ l * 2 ^ (9 * l)) := by ring
      _ ≤ (A * B) * (2 ^ l) ^ 14 := Nat.mul_le_mul_left _ e4
  have hfin := le_mul_of_pow_le (by norm_num) key
  calc (∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j) * n ^ c' ≤ (n * E) * n ^ c' :=
        Nat.mul_le_mul_right _ hS
    _ = n ^ (c' + 1) * E := by ring
    _ ≤ _ := hfin

/-! ### Decoders and routers -/

/-- The constant of the decoder and router sum. -/
noncomputable def CW5 : ℕ := 2 + Crt * CW2

/-- **Decoders and routers**: the group decoders (`G_j = 2^{g_j}` indicators), entry decoders
(`q_j²` indicators) and routing networks (`k_j 2^{k_j}` switches) of all calls at depths `j < k`
have total size `Σ_{j<k} E_{j+1} (G_j + q_j² + k_j 2^{k_j}) ≤ C_W5 d`. -/
theorem sum_decoders_le (hl : 4095 ≤ l) :
    ∑ j ∈ range (kk l), EE l (j + 1) *
        (2 ^ ge l j + qq l j ^ 2 + (lev l j).rt.k * 2 ^ (lev l j).rt.k) ≤ CW5 * 2 ^ l := by
  have hterm : ∀ j ∈ range (kk l), EE l (j + 1) *
      (2 ^ ge l j + qq l j ^ 2 + (lev l j).rt.k * 2 ^ (lev l j).rt.k) ≤
        2 * ((l + 1) ^ 3 * 4 ^ LL l) + Crt * (EE l (j + 1) * ww l j) := by
    intro j hj
    have hj' := mem_range.1 hj
    have h1 := ee_le_ae hl hj'.le
    have h2 : ge l j ≤ ae l j := by unfold ge; omega
    have h3 : ae l j ≤ II l (j + 1) := by rw [II_succ]; omega
    have hg : 2 ^ ge l j ≤ 2 ^ II l (j + 1) := Nat.pow_le_pow_right (by norm_num) (h2.trans h3)
    have hq : qq l j ^ 2 ≤ 2 ^ II l (j + 1) := by
      rw [sq, qq_mul_qq]
      exact Nat.pow_le_pow_right (by norm_num) (h1.trans h3)
    have hI := EE_two_pow_II_le hl (j := j + 1) (by omega)
    have hr := rt_le hl hj'
    have hR := RR_le_ww hj'
    calc EE l (j + 1) * (2 ^ ge l j + qq l j ^ 2 + (lev l j).rt.k * 2 ^ (lev l j).rt.k)
        ≤ EE l (j + 1) * (2 ^ II l (j + 1) + 2 ^ II l (j + 1) + Crt * ww l j) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hg hq)
            (hr.trans (Nat.mul_le_mul_left _ hR)))
      _ = 2 * (EE l (j + 1) * 2 ^ II l (j + 1)) + Crt * (EE l (j + 1) * ww l j) := by ring
      _ ≤ 2 * ((l + 1) ^ 3 * 4 ^ LL l) + Crt * (EE l (j + 1) * ww l j) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hI) _
  have hW : ∑ j ∈ range (kk l), EE l (j + 1) * ww l j ≤ CW2 * 2 ^ l :=
    le_trans (sum_le_sum_of_subset (range_subset_range.2 (Nat.le_succ _))) (sum_EE_ww_le hl)
  have hk := kk_le l
  have h4 := pow_four_mul_le hl
  calc _ ≤ ∑ j ∈ range (kk l), (2 * ((l + 1) ^ 3 * 4 ^ LL l) + Crt * (EE l (j + 1) * ww l j)) :=
        sum_le_sum hterm
    _ = kk l * (2 * ((l + 1) ^ 3 * 4 ^ LL l)) + Crt * ∑ j ∈ range (kk l), EE l (j + 1) * ww l j := by
        rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_sum]
    _ ≤ (l + 1) * (2 * ((l + 1) ^ 3 * 4 ^ LL l)) + Crt * (CW2 * 2 ^ l) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hk) (Nat.mul_le_mul_left _ hW)
    _ = 2 * ((l + 1) ^ 4 * 4 ^ LL l) + Crt * (CW2 * 2 ^ l) := by ring
    _ ≤ 2 * 2 ^ l + Crt * (CW2 * 2 ^ l) := Nat.add_le_add_right (Nat.mul_le_mul_left _ h4) _
    _ = CW5 * 2 ^ l := by unfold CW5; ring

/-- `R_root ≤ w_root`. -/
lemma RRroot_le_wroot (l : ℕ) : RRroot l ≤ wroot l := by
  unfold wroot
  exact Nat.le_mul_of_pos_right _ (ww_pos l 0)

/-- **The root router is `O(d)`**: `k 2^k ≤ 360 · 2^{77} C_root d` for the root's routing data. -/
theorem rtRoot_le_d (hl : 4095 ≤ l) :
    (levRoot l).rt.k * 2 ^ (levRoot l).rt.k ≤ 360 * 2 ^ 77 * CWroot * 2 ^ l := by
  calc (levRoot l).rt.k * 2 ^ (levRoot l).rt.k ≤ 360 * 2 ^ 77 * RRroot l := rtRoot_le hl
    _ ≤ 360 * 2 ^ 77 * wroot l := Nat.mul_le_mul_left _ (RRroot_le_wroot l)
    _ ≤ 360 * 2 ^ 77 * (CWroot * 2 ^ l) := Nat.mul_le_mul_left _ (wroot_le hl)
    _ = 360 * 2 ^ 77 * CWroot * 2 ^ l := by ring

end Graded.Level.Pub
