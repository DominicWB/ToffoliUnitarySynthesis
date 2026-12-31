import GradedSynthesis.Sec4.Scales

/-!
# Integer estimates for the group size and the work tail (Sections 7.3 and 7.4)

Integer reductions used in the resource bounds of Sections 7.3 and 7.4, for a split of `u` bits
followed by a split of `v` bits with `100 v ≤ 209 u` (`Depth.gap`), the colour exponent `ff u`,
and the `a = ⌈log₂ u²⌉` bits of the packed parent's index:

* `Depth.entry_bits_clog`: the entry bits fit, `ff u + 2a ≤ 2u` for `u ≥ 36`;
* `Depth.group_gap_clog`: for `u ≥ 2^16` the group exponent `g = 2u - ff u - 2a` is at least `u`
  and the next level's exponent `2a + ff v + 2` is at most `999/1001` of `g`, an integer
  sufficient condition for the exponent `1/1000` of the group size condition;
* `Depth.work_tail_int`: past the cutoff after Eq. (214), `36 · 2^{ff u + ff v} ≤ 2^{2u}`, so
  squaring the desired ratio removes the radical.

The general forms take any `t` with `2^t ≤ u` and `a ≤ 2(t + 1)`; the `clog` forms take
`t = ⌊log₂ u⌋`.

For Eqs. (202)–(204): `Depth.prod_extra_le`, the extra factors `1 + 2/q_j` with
`q_j ≥ u_j²` have product at most `2` along the schedule (`Depth.Ratios`), since
`Σ_j 2/u_j² ≤ 1/324` (`Depth.sum_two_div_sq_le`); on the schedule of the layout `l` with
`q_j = 2^{⌈log₂ u_j²⌉}` (`Depth.prod_extra_schedule`).
-/

namespace Graded

namespace Depth

lemma log_small_for_entry (t : ℕ) (ht : 5 ≤ t) : 4 * (t + 1) ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih => rw [pow_succ]; omega

lemma log_small_for_bank (t : ℕ) (ht : 16 ≤ t) : 2000 * (t + 1) ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih => rw [pow_succ]; omega

/-- The entry bits fit: `ff u + 2a ≤ 2u`. -/
lemma entry_bits_fit {u a t : ℕ} (hu : 36 ≤ u) (ht : 5 ≤ t) (ht' : 2 ^ t ≤ u)
    (ha : a ≤ 2 * (t + 1)) : ff u + 2 * a ≤ 2 * u := by
  have h₁ := log_small_for_entry t ht
  have h₂ := ff_le hu
  omega

/-- An integer sufficient condition for the exponent `1/1000`. -/
lemma group_gap_int {u v a t : ℕ} (hu : 65536 ≤ u) (ht : 16 ≤ t)
    (ht' : 2 ^ t ≤ u) (ha : a ≤ 2 * (t + 1)) (hv : 100 * v ≤ 209 * u) :
    u ≤ 2 * u - ff u - 2 * a ∧
    1001 * (2 * a + ff v + 2) ≤ 999 * (2 * u - ff u - 2 * a) := by
  have h₁ := log_small_for_bank t ht
  have h₂ := gap hv
  have h₃ := ff_lt u
  omega

/-- Past the cutoff after Eq. (214), squaring the desired ratio removes the radical. -/
lemma work_tail_int {u v : ℕ} (hu : 1708 ≤ u) (hv : 100 * v ≤ 209 * u) :
    36 * 2 ^ (ff u + ff v) ≤ (2 : ℕ) ^ (2 * u) := by
  have hg := gap hv
  have h : 6 + (ff u + ff v) ≤ 2 * u := by omega
  calc
    36 * 2 ^ (ff u + ff v) ≤ 2 ^ 6 * 2 ^ (ff u + ff v) :=
      Nat.mul_le_mul_right _ (by norm_num)
    _ = 2 ^ (6 + (ff u + ff v)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (2 * u) := Nat.pow_le_pow_right (by norm_num) h

/-- `⌈log₂ u²⌉ ≤ 2 (⌊log₂ u⌋ + 1)`. -/
lemma clog_sq_le (u : ℕ) : Nat.clog 2 (u ^ 2) ≤ 2 * (Nat.log 2 u + 1) := by
  apply Nat.clog_le_of_le_pow
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) u
  calc u ^ 2 ≤ (2 ^ (Nat.log 2 u).succ) ^ 2 := Nat.pow_le_pow_left h.le 2
    _ = 2 ^ (2 * (Nat.log 2 u + 1)) := by rw [← pow_mul, mul_comm]

/-- **The entry bits fit** with `a = ⌈log₂ u²⌉`: `ff u + 2a ≤ 2u` for `u ≥ 36`. -/
theorem entry_bits_clog {u : ℕ} (hu : 36 ≤ u) : ff u + 2 * Nat.clog 2 (u ^ 2) ≤ 2 * u := by
  have hu0 : u ≠ 0 := by omega
  refine entry_bits_fit hu (Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega))
    (Nat.pow_log_le_self 2 hu0) (clog_sq_le u)

/-- **The group gap** with `a = ⌈log₂ u²⌉`: for `u ≥ 2^16` and `100 v ≤ 209 u`, the group
exponent `g = 2u - ff u - 2a` satisfies `u ≤ g` and `1001 (2a + ff v + 2) ≤ 999 g`. -/
theorem group_gap_clog {u v : ℕ} (hu : 65536 ≤ u) (hv : 100 * v ≤ 209 * u) :
    u ≤ 2 * u - ff u - 2 * Nat.clog 2 (u ^ 2) ∧
    1001 * (2 * Nat.clog 2 (u ^ 2) + ff v + 2) ≤
      999 * (2 * u - ff u - 2 * Nat.clog 2 (u ^ 2)) := by
  have hu0 : u ≠ 0 := by omega
  exact group_gap_int hu (Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega))
    (Nat.pow_log_le_self 2 hu0) (clog_sq_le u) hv

/-! ### The extra factors of Eq. (202) -/

/-- `2/u_j² ≤ 2^{-j}/648` along the schedule. -/
lemma two_div_sq_le {k : ℕ} {u : ℕ → ℕ} (h : Ratios k u) :
    ∀ j ≤ k, (2 : ℝ) / (u j : ℝ) ^ 2 ≤ 1 / 648 * (1 / 2) ^ j := by
  intro j hj
  induction j with
  | zero =>
    have h0 : (36 : ℝ) ≤ u 0 := by exact_mod_cast h.lo_zero
    rw [pow_zero, mul_one, div_le_iff₀ (by positivity)]
    nlinarith
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 : (19 : ℝ) * u j ≤ 10 * u (j + 1) := by exact_mod_cast h.lo j (by omega)
    have h3 : (36 : ℝ) ≤ u j := by exact_mod_cast h.le j (by omega)
    have hsq : 2 * (u j : ℝ) ^ 2 ≤ (u (j + 1) : ℝ) ^ 2 := by nlinarith
    calc (2 : ℝ) / (u (j + 1) : ℝ) ^ 2 ≤ 2 / (2 * (u j : ℝ) ^ 2) := by
          gcongr
      _ = 1 / 2 * (2 / (u j : ℝ) ^ 2) := by ring
      _ ≤ 1 / 2 * (1 / 648 * (1 / 2) ^ j) := by gcongr
      _ = 1 / 648 * (1 / 2) ^ (j + 1) := by ring

/-- `Σ_{j<k} 2/u_j² ≤ 1/324` along the schedule. -/
lemma sum_two_div_sq_le {k : ℕ} {u : ℕ → ℕ} (h : Ratios k u) :
    ∑ j ∈ Finset.range k, (2 : ℝ) / (u j : ℝ) ^ 2 ≤ 1 / 324 := by
  have hg : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
    have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    linarith
  calc ∑ j ∈ Finset.range k, (2 : ℝ) / (u j : ℝ) ^ 2
      ≤ ∑ j ∈ Finset.range k, 1 / 648 * (1 / 2 : ℝ) ^ j :=
        Finset.sum_le_sum fun j hj => two_div_sq_le h j (Finset.mem_range.1 hj).le
    _ = 1 / 648 * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ 1 / 648 * 2 := by gcongr
    _ = 1 / 324 := by norm_num

/-- **The extra factors of Eq. (202) have a bounded product**: for `q_j ≥ u_j²` along the
schedule, `∏_{j<k} (1 + 2/q_j) ≤ 2`. -/
theorem prod_extra_le {k : ℕ} {u q : ℕ → ℕ} (h : Ratios k u) (hq : ∀ j < k, u j ^ 2 ≤ q j) :
    ∏ j ∈ Finset.range k, (1 + (2 : ℝ) / (q j : ℝ)) ≤ 2 := by
  have hpos : ∀ j < k, (0 : ℝ) < (u j : ℝ) ^ 2 := fun j hj => by
    have : (36 : ℝ) ≤ u j := by exact_mod_cast h.le j hj.le
    positivity
  calc ∏ j ∈ Finset.range k, (1 + (2 : ℝ) / (q j : ℝ))
      ≤ ∏ j ∈ Finset.range k, Real.exp ((2 : ℝ) / (u j : ℝ) ^ 2) := by
        refine Finset.prod_le_prod (fun j _ => by positivity) fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        have hqj : (u j : ℝ) ^ 2 ≤ q j := by exact_mod_cast hq j hj'
        have h1 : (2 : ℝ) / (q j : ℝ) ≤ 2 / (u j : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (hpos j hj') hqj
        have h2 := Real.add_one_le_exp ((2 : ℝ) / (u j : ℝ) ^ 2)
        linarith
    _ = Real.exp (∑ j ∈ Finset.range k, (2 : ℝ) / (u j : ℝ) ^ 2) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 / 324) := Real.exp_le_exp.2 (sum_two_div_sq_le h)
    _ ≤ 2 := by
        have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 324)
          (by rw [abs_of_pos (by norm_num)]; norm_num)
        have h2 := (abs_le.1 h1).2
        nlinarith

/-- **The extra factors on the schedule**: with `q_j = 2^{⌈log₂ u_j²⌉}` (Eq. (195)), the least
power of two at least `u_j²`, `∏_{j<k} (1 + 2/q_j) ≤ 2`. -/
theorem prod_extra_schedule {l : ℕ} (hl : 4095 ≤ l) :
    ∏ j ∈ Finset.range (kk l), (1 + (2 : ℝ) / ((2 ^ Nat.clog 2 (uu l j ^ 2) : ℕ) : ℝ)) ≤ 2 :=
  prod_extra_le (ratios hl) fun j _ => Nat.le_pow_clog (by norm_num) _

end Depth

end Graded
