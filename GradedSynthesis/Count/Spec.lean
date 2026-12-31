import GradedSynthesis.Count.Start
import GradedSynthesis.Tower.Base

/-!
# The tower counts: the bank specification of one coded level

For a coded graded node level with `h` colour bits and `j` intra-group bits (`e = h + j`,
`M = 2^{h+2j} = D²/s` alternatives) over a child with `Tc` triples of constant width `wc`
(compare the tile displays, the bank condition and the area factor of the tower counts):

* the parity code has `q = e` (`(1 + 2/q)` area loss, `Σ_j 1/e_j` bounded);
* the tile size is `qt = ⌈wc/e⌉`, so every event is cut into at most `e × e` tiles
  (`(1 + 1/e)²` area loss);
* groups of `e²` alternatives, `M' = ⌈M/e²⌉ = nGrp M e` groups;
* the bank of the bank lemma (`bank_exists`, margin `1/200`) for `M'` alternatives with `h'` tiles,
  whose conditions hold by the gap `2e − h − f' ≥ e/20 − 82` (`f'` the child's colour exponent).

**`exists_levelSpec`** collects what the tower counts use: the exact lower bound
`M Tc wc² ≤ (R qt)²` (`R² ≥ M' h'` because the bank's edges are distinct), the upper bound
`(R qt)² ≤ exp(K_γ/e) M Tc wc²`, and the sizes `qt h' ≤ 6e³ Tc wc`, `h' ≤ 3e⁴ Tc`, `⌈log₂ R⌉ ≤ 3e`,
`ng ≤ scC (R + h' (3e)³)`, `M' e² ≤ 2M`. The routing data of the scatter (the routing lemma at one
bank) use `2^k` intermediate positions with `k = ⌈log₄ (30 R h')⌉`; the bank condition gives
`R ≥ 120 (3e+5)² h'`, hence `2^k (k+1) ≤ R` and `ng ≤ 8R`.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Filter

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Count

open Bank Call Tower Node

/-! ### Elementary facts -/

/-- A bank with `M` alternatives of `h` tiles in an `R × R` graph has `M h ≤ R²`. -/
lemma isBank_card_le {R M h : ℕ} {m : Fin M → Fin h → Fin R × Fin R} (hm : Bank.IsBank m) :
    M * h ≤ R * R := by
  have hinj : Function.Injective (fun p : Fin M × Fin h => m p.1 p.2) := by
    rintro ⟨x, k⟩ ⟨x', k'⟩ hxk
    simp only at hxk
    have hx := hm.disjoint x k x' k' hxk
    subst hx
    have hk := hm.left_inj x (congrArg Prod.fst hxk)
    rw [hk]
  have := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_prod] using this

lemma card_tileIdx (Tc wc q qt : ℕ) :
    Fintype.card (Bank.TileIdx (encWT Tc wc q) qt) = Tc * (q * q + (q + q)) * nblk wc qt ^ 2 := by
  unfold Bank.TileIdx
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  simp only [encWT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

lemma one_le_nblk {w q : ℕ} (hw : 1 ≤ w) (hq : 0 < q) : 1 ≤ nblk w q := by
  unfold nblk
  rw [Nat.le_div_iff_mul_le hq]
  omega

lemma log_two_lo : (0.69 : ℝ) < Real.log 2 := Sec4.log_two_bounds.1
lemma log_two_hi : Real.log 2 < (0.7 : ℝ) := Sec4.log_two_bounds.2

/-- `x ≤ 2^k` from a logarithmic bound. -/
lemma le_two_pow_of_log {x : ℝ} {k : ℕ} (hx : 0 < x) (h : Real.log x ≤ k * Real.log 2) :
    x ≤ 2 ^ k := by
  rw [← Real.log_le_log_iff hx (by positivity), Real.log_pow]
  exact h

/-- `x ≤ 2^k`, logarithmic form with a real exponent bound. -/
lemma log_le_of_le_two_pow {x : ℝ} {k : ℕ} (hx : 0 < x) (h : x ≤ 2 ^ k) :
    Real.log x ≤ k * Real.log 2 := by
  have := Real.log_le_log hx h
  rwa [Real.log_pow] at this

lemma one_add_le_exp (x : ℝ) : 1 + x ≤ Real.exp x := by
  have := Real.add_one_le_exp x; linarith

/-! ### Real arithmetic of one bank level -/

lemma log_six_le : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 := Real.exp_one_gt_d9
  rw [h2]; nlinarith

/-- **The bank conditions** of one level, from logarithmic bounds on the number `m` of groups
and the number `t` of tiles (`A = log₂ M`, `F = f'`). -/
lemma bank_conds {E A F lm lt : ℝ} (hE : 10 ^ 9 ≤ E) (hlog : Real.log E ≤ E / 10 ^ 6)
    (hU : bankU₀ ≤ E / 10) (hA1 : 6 / 5 * E ≤ A) (hA2 : A + F ≤ 17 / 5 * E + 41)
    (hA3 : E / 20 - 82 ≤ A - F) (hF : 0 ≤ F)
    (hlm1 : A * Real.log 2 - 2 * Real.log E ≤ lm)
    (hlm2 : lm ≤ Real.log 2 + A * Real.log 2 - 2 * Real.log E)
    (hlt1 : 0 ≤ lt) (hlt2 : lt ≤ Real.log 6 + 4 * Real.log E + F * Real.log 2) :
    bankU₀ ≤ (lm + lt) / 2 ∧ 1 / 100 * ((lm + lt) / 2) ≤ lm - lt ∧
      2 / 5 * E ≤ (lm + lt) / 2 ∧ lm + lt ≤ 5 / 2 * E + 40 := by
  have hl2 := log_two_lo
  have hl2' := log_two_hi
  have h6 := log_six_le
  have hlE : 0 ≤ Real.log E := Real.log_nonneg (by linarith)
  have hA0 : 0 ≤ A := by linarith
  have p1 : 0.69 * A ≤ A * Real.log 2 := by nlinarith
  have p2 : A * Real.log 2 ≤ 0.7 * A := by nlinarith
  have p3 : 0.69 * F ≤ F * Real.log 2 := by nlinarith
  have p4 : F * Real.log 2 ≤ 0.7 * F := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩


/-- **The bank conditions with the margin of the description**: the hypotheses of `bank_conds`, and
the second conjunct is the bank condition with the constant of the description,
`ln(M'/h') ≥ (1/100) ln(M'h')` (`lm = ln M'`, `lt = ln h'`), twice the margin of `bank_conds`
(`(1/100) ln(M'h')/2`), which `exists_levelSpec` uses. -/
lemma bank_conds_sharp {E A F lm lt : ℝ} (hE : 10 ^ 9 ≤ E) (hlog : Real.log E ≤ E / 10 ^ 6)
    (hU : bankU₀ ≤ E / 10) (hA1 : 6 / 5 * E ≤ A) (hA2 : A + F ≤ 17 / 5 * E + 41)
    (hA3 : E / 20 - 82 ≤ A - F) (hF : 0 ≤ F)
    (hlm1 : A * Real.log 2 - 2 * Real.log E ≤ lm)
    (hlm2 : lm ≤ Real.log 2 + A * Real.log 2 - 2 * Real.log E)
    (hlt1 : 0 ≤ lt) (hlt2 : lt ≤ Real.log 6 + 4 * Real.log E + F * Real.log 2) :
    bankU₀ ≤ (lm + lt) / 2 ∧ 1 / 100 * (lm + lt) ≤ lm - lt ∧
      2 / 5 * E ≤ (lm + lt) / 2 ∧ lm + lt ≤ 5 / 2 * E + 40 := by
  have hl2 := log_two_lo
  have hl2' := log_two_hi
  have h6 := log_six_le
  have hlE : 0 ≤ Real.log E := Real.log_nonneg (by linarith)
  have hA0 : 0 ≤ A := by linarith
  have p1 : 0.69 * A ≤ A * Real.log 2 := by nlinarith
  have p2 : A * Real.log 2 ≤ 0.7 * A := by nlinarith
  have p3 : 0.69 * F ≤ F * Real.log 2 := by nlinarith
  have p4 : F * Real.log 2 ≤ 0.7 * F := by nlinarith
  have p5 : 0.69 * (A - F) ≤ (A - F) * Real.log 2 := by nlinarith
  have p6 : (A + F) * Real.log 2 ≤ 0.7 * (A + F) := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
/-- **The area loss factor of one level**: `(1 + 5C_b/(2E))² (1 + 1/E)(1 + 2/E)(1 + 1/E)² ≤
exp(K_γ/E)`. -/
lemma loss_le_exp {E : ℝ} (hE : 0 < E) :
    (1 + 5 / 2 * bankCb / E) ^ 2 * ((1 + 1 / E) * (1 + 2 / E) * (1 + 1 / E) ^ 2) ≤
      Real.exp (Kγ / E) := by
  have e1 : Real.exp (Kγ / E) = Real.exp (5 / 2 * bankCb / E) ^ 2 *
      (Real.exp (1 / E) * Real.exp (2 / E) * Real.exp (1 / E) ^ 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    congr 1; unfold Kγ; push_cast; ring
  rw [e1]
  have hCb := bankCb_pos
  have a1 := one_add_le_exp (5 / 2 * bankCb / E)
  have a2 := one_add_le_exp (1 / E)
  have a3 := one_add_le_exp (2 / E)
  have p1 : (0 : ℝ) ≤ 1 + 5 / 2 * bankCb / E := by positivity
  have p2 : (0 : ℝ) ≤ 1 + 1 / E := by positivity
  have p3 : (0 : ℝ) ≤ 1 + 2 / E := by positivity
  gcongr

/-! ### The bank specification -/

set_option maxHeartbeats 4000000 in
/-- **The bank specification of a coded level** with its numeric properties. -/
theorem exists_levelSpec {Tc wc h j f' : ℕ} (hBig : BigE (h + j))
    (hTc1 : 1 ≤ Tc) (hTc : Tc ≤ 2 * 2 ^ f') (hwc : 1 ≤ wc)
    (hf : 5 * h ≤ 4 * (h + j)) (hff : 20 * (h + f') ≤ 39 * (h + j) + 1640)
    (hf' : 5 * f' ≤ 7 * (h + j) + 205) :
    ∃ S : SpecW Tc wc, S.M = Fintype.card (AltG h j) ∧ S.q = h + j ∧
      ((2 : ℝ) ^ (h + 2 * j) * Tc * wc ^ 2) ≤ ((S.R * S.qt : ℕ) : ℝ) ^ 2 ∧
      ((S.R * S.qt : ℕ) : ℝ) ^ 2 ≤
        Real.exp (Kγ / (h + j : ℕ)) * ((2 : ℝ) ^ (h + 2 * j) * Tc * wc ^ 2) ∧
      ((S.qt * S.h : ℕ) : ℝ) ≤ 6 * ((h + j : ℕ) : ℝ) ^ 3 * Tc * wc ∧
      (S.h : ℝ) ≤ 3 * ((h + j : ℕ) : ℝ) ^ 4 * Tc ∧
      Nat.clog 2 S.R ≤ 3 * (h + j) ∧
      (S.ng : ℝ) ≤ scC * (S.R + S.h * (3 * ((h + j : ℕ) : ℝ)) ^ 3) ∧
      ((nGrp S.M S.q : ℕ) : ℝ) * ((h + j : ℕ) : ℝ) ^ 2 ≤ 2 * 2 ^ (h + 2 * j) := by
  obtain ⟨hE9, hlogE, hU, hKγ⟩ := hBig
  obtain ⟨e, hedef⟩ : ∃ e, e = h + j := ⟨_, rfl⟩
  rw [← hedef] at hE9 hlogE hU hKγ hf hff hf' ⊢
  have hepos : 0 < e := lt_of_lt_of_le (by norm_num) hE9
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = (e : ℝ) := ⟨_, rfl⟩
  rw [← hEdef] at hlogE hU hKγ ⊢
  have hE9' : (10 : ℝ) ^ 9 ≤ E := by rw [hEdef]; exact_mod_cast hE9
  have hE0 : 0 < E := by linarith
  -- real forms of the exponents (`A = h + 2j = log₂ M`)
  have hAr : ((h + 2 * j : ℕ) : ℝ) = 2 * E - h := by
    rw [hEdef, hedef]; push_cast; ring
  have hhr : (5 : ℝ) * h ≤ 4 * E := by
    have : ((5 * h : ℕ) : ℝ) ≤ ((4 * e : ℕ) : ℝ) := by exact_mod_cast hf
    push_cast at this; rw [hEdef]; linarith
  have hffr : 20 * ((h : ℝ) + f') ≤ 39 * E + 1640 := by
    have : ((20 * (h + f') : ℕ) : ℝ) ≤ ((39 * e + 1640 : ℕ) : ℝ) := by exact_mod_cast hff
    push_cast at this; rw [hEdef]; linarith
  have hf'r : 5 * (f' : ℝ) ≤ 7 * E + 205 := by
    have : ((5 * f' : ℕ) : ℝ) ≤ ((7 * e + 205 : ℕ) : ℝ) := by exact_mod_cast hf'
    push_cast at this; rw [hEdef]; linarith
  have hA1 : 6 / 5 * E ≤ ((h + 2 * j : ℕ) : ℝ) := by rw [hAr]; linarith
  have hA2 : ((h + 2 * j : ℕ) : ℝ) + f' ≤ 17 / 5 * E + 41 := by
    rw [hAr]; have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    linarith
  have hA3 : E / 20 - 82 ≤ ((h + 2 * j : ℕ) : ℝ) - f' := by rw [hAr]; linarith
  have hF0 : (0 : ℝ) ≤ f' := Nat.cast_nonneg _
  clear hhr hffr hf'r hAr
  -- the alternatives
  obtain ⟨M, hMdef⟩ : ∃ M, M = Fintype.card (AltG h j) := ⟨_, rfl⟩
  rw [← hMdef]
  have hM2 : M = 2 ^ (h + 2 * j) := by rw [hMdef, card_AltG]
  have hMr : ((M : ℕ) : ℝ) = (2 : ℝ) ^ (h + 2 * j) := by rw [hM2]; push_cast; ring
  have hM3 : E ^ 3 ≤ (2 : ℝ) ^ (h + 2 * j) := by
    apply le_two_pow_of_log (by positivity)
    rw [Real.log_pow]
    have hl2 := log_two_lo
    have p : 0.69 * ((h + 2 * j : ℕ) : ℝ) ≤ ((h + 2 * j : ℕ) : ℝ) * Real.log 2 := by
      have hA0 : (0 : ℝ) ≤ ((h + 2 * j : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3]
    linarith
  have hE2M : E ^ 2 ≤ (2 : ℝ) ^ (h + 2 * j) := le_trans (by nlinarith) hM3
  -- the tiles
  obtain ⟨qt, hqtdef⟩ : ∃ qt, qt = nblk wc e := ⟨_, rfl⟩
  have hqt1 : 1 ≤ qt := by rw [hqtdef]; exact one_le_nblk hwc hepos
  have hwq : wc ≤ e * qt := by rw [hqtdef]; exact le_mul_nblk hepos
  have hqw : e * qt ≤ wc + e - 1 := by rw [hqtdef]; exact mul_nblk_le wc e
  have hqtw : qt ≤ wc := by
    have h2 : wc + e ≤ e * wc + 1 := by nlinarith
    have : e * qt ≤ e * wc := by omega
    exact Nat.le_of_mul_le_mul_left this hepos
  obtain ⟨nt, hntdef⟩ : ∃ nt, nt = nblk wc qt := ⟨_, rfl⟩
  have hnt : nt ≤ e := by rw [hntdef]; exact nblk_le_of_le hqt1 (by rw [mul_comm]; exact hwq)
  have hnt1 : 1 ≤ nt := by rw [hntdef]; exact one_le_nblk hwc hqt1
  have hwnt : wc ≤ qt * nt := by rw [hntdef]; exact le_mul_nblk hqt1
  have hntw : qt * nt ≤ wc + qt - 1 := by rw [hntdef]; exact mul_nblk_le wc qt
  obtain ⟨H', hH'def⟩ : ∃ H', H' = Fintype.card (Bank.TileIdx (encWT Tc wc e) qt) := ⟨_, rfl⟩
  have hH' : H' = Tc * (e * e + (e + e)) * nt ^ 2 := by
    rw [hH'def, hntdef]; exact card_tileIdx Tc wc e qt
  have hH'pos : 0 < H' := by
    rw [hH']; have : 0 < e * e + (e + e) := by positivity
    positivity
  -- the groups
  obtain ⟨M', hM'def⟩ : ∃ M', M' = nGrp M e := ⟨_, rfl⟩
  have hM'1 : M ≤ e * e * M' := by rw [hM'def]; exact le_mul_nblk (Nat.mul_pos hepos hepos)
  have hM'2 : e * e * M' ≤ M + e * e - 1 := by rw [hM'def]; exact mul_nblk_le M (e * e)
  have hM'pos : 0 < M' := by
    rcases Nat.eq_zero_or_pos M' with h0 | h0
    · rw [h0] at hM'1; have : 0 < M := by rw [hM2]; positivity
      omega
    · exact h0
  -- real sizes
  have hm'lo : (2 : ℝ) ^ (h + 2 * j) / E ^ 2 ≤ (M' : ℝ) := by
    rw [div_le_iff₀ (by positivity), ← hMr]
    have : ((M : ℕ) : ℝ) ≤ ((e * e * M' : ℕ) : ℝ) := by exact_mod_cast hM'1
    push_cast at this; rw [hEdef]; nlinarith
  have hm'hi : (M' : ℝ) * E ^ 2 ≤ 2 * (2 : ℝ) ^ (h + 2 * j) := by
    have h1 : ((e * e * M' : ℕ) : ℝ) ≤ ((M + e * e : ℕ) : ℝ) := by exact_mod_cast (by omega)
    push_cast at h1; rw [hMr] at h1
    have h2 : (e : ℝ) * e = E ^ 2 := by rw [hEdef]; ring
    rw [h2] at h1
    linarith
  have hTcr : (Tc : ℝ) ≤ 2 * 2 ^ f' := by exact_mod_cast hTc
  have hTc0 : (1 : ℝ) ≤ Tc := by exact_mod_cast hTc1
  have hH'r : (H' : ℝ) = Tc * (E * E + (E + E)) * (nt : ℝ) ^ 2 := by
    rw [hH', hEdef]; push_cast; ring
  have hntr : (nt : ℝ) ≤ E := by rw [hEdef]; exact_mod_cast hnt
  have hnt0 : (1 : ℝ) ≤ nt := by exact_mod_cast hnt1
  have hh'lo : (1 : ℝ) ≤ H' := by exact_mod_cast hH'pos
  have hh'hi : (H' : ℝ) ≤ 3 * E ^ 4 * Tc := by
    rw [hH'r]
    have h1 : E * E + (E + E) ≤ 3 * E ^ 2 := by nlinarith
    have h2 : (nt : ℝ) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by linarith) hntr 2
    have h3 : (Tc : ℝ) * (E * E + (E + E)) ≤ Tc * (3 * E ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h4 : (Tc : ℝ) * (E * E + (E + E)) * (nt : ℝ) ^ 2 ≤ Tc * (3 * E ^ 2) * E ^ 2 :=
      mul_le_mul h3 h2 (by positivity) (by positivity)
    linarith [show (Tc : ℝ) * (3 * E ^ 2) * E ^ 2 = 3 * E ^ 4 * Tc by ring]
  have hh'hi2 : (H' : ℝ) ≤ 6 * E ^ 4 * 2 ^ f' := by
    have : 3 * E ^ 4 * (Tc : ℝ) ≤ 3 * E ^ 4 * (2 * 2 ^ f') :=
      mul_le_mul_of_nonneg_left hTcr (by positivity)
    linarith
  -- logarithms
  have hm'0 : (0 : ℝ) < M' := by exact_mod_cast hM'pos
  have hh'0 : (0 : ℝ) < H' := by linarith
  have hE20 : (0 : ℝ) < E ^ 2 := by positivity
  have hP0 : (0 : ℝ) < (2 : ℝ) ^ (h + 2 * j) := by positivity
  have eA : Real.log ((2 : ℝ) ^ (h + 2 * j)) = ((h + 2 * j : ℕ) : ℝ) * Real.log 2 :=
    Real.log_pow _ _
  have eE : Real.log (E ^ 2) = 2 * Real.log E := by
    rw [Real.log_pow]; norm_num
  have hlm1 : ((h + 2 * j : ℕ) : ℝ) * Real.log 2 - 2 * Real.log E ≤ Real.log M' := by
    have h1 := Real.log_le_log (div_pos hP0 hE20) hm'lo
    have e1 : Real.log ((2 : ℝ) ^ (h + 2 * j) / E ^ 2) =
        Real.log ((2 : ℝ) ^ (h + 2 * j)) - Real.log (E ^ 2) :=
      Real.log_div hP0.ne' hE20.ne'
    rw [e1, eA, eE] at h1
    exact h1
  have hlm2 : Real.log M' ≤ Real.log 2 + ((h + 2 * j : ℕ) : ℝ) * Real.log 2 -
      2 * Real.log E := by
    have h1 : (M' : ℝ) ≤ 2 * (2 : ℝ) ^ (h + 2 * j) / E ^ 2 := by
      rw [le_div_iff₀ hE20]; exact hm'hi
    have h2 := Real.log_le_log hm'0 h1
    have e1 : Real.log (2 * (2 : ℝ) ^ (h + 2 * j) / E ^ 2) =
        Real.log 2 + Real.log ((2 : ℝ) ^ (h + 2 * j)) - Real.log (E ^ 2) := by
      rw [Real.log_div (by positivity) hE20.ne', Real.log_mul (by norm_num) hP0.ne']
    rw [e1, eA, eE] at h2
    exact h2
  have hlt1 : 0 ≤ Real.log H' := Real.log_nonneg hh'lo
  have hlt2 : Real.log H' ≤ Real.log 6 + 4 * Real.log E + f' * Real.log 2 := by
    have h1 := Real.log_le_log hh'0 hh'hi2
    have e1 : Real.log (6 * E ^ 4 * (2 : ℝ) ^ f') =
        Real.log 6 + 4 * Real.log E + f' * Real.log 2 := by
      have a1 : (0 : ℝ) < E ^ 4 := by positivity
      have a2 : (0 : ℝ) < (2 : ℝ) ^ f' := by positivity
      have a3 : (0 : ℝ) < 6 * E ^ 4 := by positivity
      rw [Real.log_mul a3.ne' a2.ne', Real.log_mul (by norm_num) a1.ne', Real.log_pow,
        Real.log_pow]
      push_cast; ring
    rw [e1] at h1
    exact h1
  obtain ⟨hb1, hb2, hΛlo, hΛhi⟩ :=
    bank_conds hE9' hlogE hU hA1 hA2 hA3 hF0 hlm1 hlm2 hlt1 hlt2
  have hlogmul : Real.log ((M' : ℝ) * H') = Real.log M' + Real.log H' :=
    Real.log_mul hm'0.ne' hh'0.ne'
  have hlogdiv : Real.log ((M' : ℝ) / H') = Real.log M' - Real.log H' :=
    Real.log_div hm'0.ne' hh'0.ne'
  rw [← hlogmul] at hb1 hb2 hΛlo hΛhi
  rw [← hlogdiv] at hb2
  -- the bank
  obtain ⟨R, hR, m, hm⟩ := bank_exists M' H' hM'pos hH'pos hb1 hb2
  have hR1 : 1 ≤ R := by
    have x0 : Fin M' := ⟨0, hM'pos⟩
    have k0 : Fin H' := ⟨0, hH'pos⟩
    exact Nat.one_le_iff_ne_zero.2 fun h0 => by
      have := (m x0 k0).1.isLt; omega
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log ((M' : ℝ) * H') / 2 := ⟨_, rfl⟩
  rw [← hΛ] at hR hΛlo
  have hΛ0 : 0 < Λ := by linarith
  have hCb := bankCb_pos
  have hc1 : 1 + bankCb / Λ ≤ 1 + 5 / 2 * bankCb / E := by
    have : bankCb / Λ ≤ 5 / 2 * bankCb / E := by
      rw [div_le_div_iff₀ hΛ0 hE0]
      have := mul_le_mul_of_nonneg_left (show E ≤ 5 / 2 * Λ by linarith) hCb.le
      linarith
    linarith
  have hc2 : 1 + bankCb / Λ ≤ 2 := by
    have : bankCb / Λ ≤ 1 := by
      rw [div_le_one hΛ0]
      unfold Kγ at hKγ; linarith
    linarith
  have hRs : (R : ℝ) ≤ 2 * Real.sqrt ((M' : ℝ) * H') :=
    hR.trans (mul_le_mul_of_nonneg_right hc2 (Real.sqrt_nonneg _))
  have hR0 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hlogR : Real.log R ≤ Real.log 2 + Real.log ((M' : ℝ) * H') / 2 := by
    have h1 := Real.log_le_log (by linarith) hRs
    have a1 : (0 : ℝ) < (M' : ℝ) * H' := mul_pos hm'0 hh'0
    have a2 : (0 : ℝ) < Real.sqrt ((M' : ℝ) * H') := Real.sqrt_pos.2 a1
    have e1 : Real.log (2 * Real.sqrt ((M' : ℝ) * H')) =
        Real.log 2 + Real.log ((M' : ℝ) * H') / 2 := by
      rw [Real.log_mul (by norm_num) a2.ne', Real.log_sqrt a1.le]
    rw [e1] at h1
    exact h1
  have hlogR3 : Real.log R ≤ 3 * E := by have := log_two_hi; linarith
  have hR3e : R ≤ 2 ^ (3 * e) := by
    have h1 : (R : ℝ) ≤ (2 : ℝ) ^ (3 * e) := by
      apply le_two_pow_of_log (by linarith)
      have e1 : ((3 * e : ℕ) : ℝ) = 3 * E := by rw [hEdef]; push_cast; ring
      rw [e1]
      have := log_two_lo
      nlinarith
    exact_mod_cast h1
  -- the routing data (the routing lemma at one bank): `R ≥ 120 (3e+5)² h'`
  have hRH : (120 * (3 * E + 5) ^ 2 * H' : ℝ) ≤ R := by
    have hMH : ((M' * H' : ℕ) : ℝ) ≤ ((R * R : ℕ) : ℝ) := by exact_mod_cast isBank_card_le hm
    push_cast at hMH
    have hRp : (0 : ℝ) < R := by linarith
    have hl1 : Real.log ((M' : ℝ) * H') ≤ Real.log ((R : ℝ) * R) :=
      Real.log_le_log (mul_pos hm'0 hh'0) hMH
    have eR : Real.log ((R : ℝ) * R) = Real.log R + Real.log R := Real.log_mul hRp.ne' hRp.ne'
    rw [eR] at hl1
    have key : E / 500 + Real.log H' ≤ Real.log R := by
      have h2 : 1 / 100 * (2 / 5 * E) ≤ Real.log ((M' : ℝ) / H') := by
        have := mul_le_mul_of_nonneg_left hΛlo (show (0 : ℝ) ≤ 1 / 100 by norm_num)
        rw [hΛ] at this
        linarith
      rw [hlogdiv] at h2
      rw [hlogmul] at hl1
      linarith
    have hQ0 : (0 : ℝ) < 120 * (3 * E + 5) ^ 2 * H' := by positivity
    have e2 : Real.log (120 * (3 * E + 5) ^ 2 * H') =
        Real.log 120 + 2 * Real.log (3 * E + 5) + Real.log H' := by
      have a1 : (120 : ℝ) * (3 * E + 5) ^ 2 ≠ 0 := by positivity
      have a2 : ((3 * E + 5) ^ 2 : ℝ) ≠ 0 := by positivity
      rw [Real.log_mul a1 hh'0.ne', Real.log_mul (by norm_num) a2, Real.log_pow]
      push_cast
      ring
    have e3 : Real.log (3 * E + 5) ≤ Real.log 4 + Real.log E := by
      rw [← Real.log_mul (by norm_num) hE0.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    have e4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have e5 : Real.log 120 ≤ 7 * Real.log 2 := by
      have : Real.log 120 ≤ Real.log (2 ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have hl2 := log_two_hi
    have hfin : Real.log (120 * (3 * E + 5) ^ 2 * H') ≤ Real.log R := by
      rw [e2]
      linarith
    exact (Real.log_le_log_iff hQ0 hRp).1 hfin
  have hRHn : 120 * (3 * e + 5) ^ 2 * H' ≤ R := by
    have : ((120 * (3 * e + 5) ^ 2 * H' : ℕ) : ℝ) ≤ (R : ℝ) := by
      push_cast; rw [← hEdef]; exact hRH
    exact_mod_cast this
  obtain ⟨P, hP⟩ : ∃ P, P = R * H' := ⟨_, rfl⟩
  obtain ⟨k, hkdef⟩ : ∃ k, k = Nat.clog 4 (30 * P) := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact Nat.mul_pos (by omega) hH'pos
  have hn1 : 1 < 30 * P := by omega
  have hk1 : 30 * P ≤ 4 ^ k := by rw [hkdef]; exact Nat.le_pow_clog (by norm_num) _
  have hk0 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pow_zero] at hk1; omega
    · exact h0
  have hk2 : 4 ^ k < 120 * P := by
    have h1 := Nat.pow_pred_clog_lt_self (b := 4) (by norm_num) hn1
    rw [← hkdef, Nat.pred_eq_sub_one] at h1
    have e1 : 4 ^ k = 4 * 4 ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  have hHR : H' ≤ R := by
    have h0 : 0 < 120 * (3 * e + 5) ^ 2 := by positivity
    have : H' ≤ 120 * (3 * e + 5) ^ 2 * H' := Nat.le_mul_of_pos_left H' h0
    omega
  have hHk : H' ≤ 2 ^ k := by
    have h1 : H' * H' ≤ 2 ^ k * 2 ^ k := by
      have e1 : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; norm_num
      have h2 : H' * H' ≤ P := by rw [hP]; exact Nat.mul_le_mul_right H' hHR
      rw [e1]
      omega
    exact Nat.mul_self_le_mul_self_iff.1 h1
  have hkR : 2 ^ k * (k + 1) ≤ R := by
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = (3 * e + 5) ^ 2 := ⟨_, rfl⟩
    have hQ0 : 0 < Q := by rw [hQ]; positivity
    -- `(2^k (3e+5))² < R²`
    have h1 : (2 ^ k * (3 * e + 5)) * (2 ^ k * (3 * e + 5)) < R * R := by
      have e1 : (2 ^ k * (3 * e + 5)) * (2 ^ k * (3 * e + 5)) = 4 ^ k * Q := by
        rw [hQ, show (4 : ℕ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
        ring
      rw [e1]
      have h2 : 4 ^ k * Q < 120 * P * Q := Nat.mul_lt_mul_of_pos_right hk2 hQ0
      have h3 : 120 * P * Q = R * (120 * Q * H') := by rw [hP]; ring
      have h4 : R * (120 * Q * H') ≤ R * R := Nat.mul_le_mul_left R (by rw [hQ]; exact hRHn)
      calc 4 ^ k * Q < 120 * P * Q := h2
        _ = R * (120 * Q * H') := h3
        _ ≤ R * R := h4
    have h5 : 2 ^ k * (3 * e + 5) < R := Nat.mul_self_lt_mul_self_iff.1 h1
    -- `k + 1 ≤ 3e + 5`
    have h6 : k < 3 * e + 4 := by
      have hR2 : R * R ≤ 4 ^ (3 * e) := by
        have : R * R ≤ 2 ^ (3 * e) * 2 ^ (3 * e) := Nat.mul_le_mul hR3e hR3e
        rw [← mul_pow] at this
        simpa using this
      have h7 : 4 ^ k < 4 ^ (3 * e + 4) := by
        have h8 : P ≤ R * R := by rw [hP]; exact Nat.mul_le_mul_left R hHR
        have h9 : 4 ^ (3 * e + 4) = 256 * 4 ^ (3 * e) := by rw [pow_add]; ring
        omega
      exact (pow_lt_pow_iff_right₀ (by norm_num : 1 < (4 : ℕ))).1 h7
    calc 2 ^ k * (k + 1) ≤ 2 ^ k * (3 * e + 5) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ R := h5.le
  have hk1' : 30 * R * H' ≤ 4 ^ k := by
    have : 30 * R * H' = 30 * P := by rw [hP]; ring
    rw [this]; exact hk1
  obtain ⟨rt, hrtk, hhall⟩ := Bank.exists_router R H' k hk1' hHk
  have hng : Bank.BatchW.ancN rt.k R ≤ 8 * R := by
    rw [hrtk]; exact Bank.ancN_le k R hkR
  -- the spec
  subst hM'def
  refine ⟨SpecW.ofRoute Tc wc e qt M R H' hepos hqt1
      ((finCongr hH'def).trans (Fintype.equivFin _).symm) m hm rt
      (Bank.BatchW.tests_of_hall m rt hm hhall) (by rw [hrtk]; exact hk1'), rfl, rfl, ?_, ?_, ?_,
      ?_, ?_,
      ?_, ?_⟩
  · -- the exact lower bound
    show ((2 : ℝ) ^ (h + 2 * j) * Tc * wc ^ 2) ≤ ((R * qt : ℕ) : ℝ) ^ 2
    have h1 := isBank_card_le hm
    have h2 : M * Tc * wc ^ 2 ≤ (R * qt) ^ 2 := by
      have e1 : (R * qt) ^ 2 = (R * R) * (qt * qt) := by ring
      rw [e1]
      calc M * Tc * wc ^ 2 ≤ (e * e * nGrp M e) * Tc * (qt * nt) ^ 2 := by gcongr
        _ ≤ nGrp M e * (Tc * (e * e + (e + e)) * nt ^ 2) * (qt * qt) := by
            have : e * e ≤ e * e + (e + e) := Nat.le_add_right _ _
            have e2 : e * e * nGrp M e * Tc * (qt * nt) ^ 2 =
                nGrp M e * (Tc * (e * e) * nt ^ 2) * (qt * qt) := by ring
            rw [e2]; gcongr
        _ = (nGrp M e * H') * (qt * qt) := by rw [hH']
        _ ≤ (R * R) * (qt * qt) := by gcongr
    have := (show ((M * Tc * wc ^ 2 : ℕ) : ℝ) ≤ (((R * qt) ^ 2 : ℕ) : ℝ) by exact_mod_cast h2)
    push_cast at this ⊢; rw [hMr] at this; linarith
  · -- the upper bound
    show ((R * qt : ℕ) : ℝ) ^ 2 ≤ Real.exp (Kγ / E) * ((2 : ℝ) ^ (h + 2 * j) * Tc * wc ^ 2)
    have hR' : (R : ℝ) ≤ (1 + 5 / 2 * bankCb / E) * Real.sqrt ((nGrp M e : ℝ) * H') :=
      hR.trans (mul_le_mul_of_nonneg_right hc1 (Real.sqrt_nonneg _))
    have hR2 : (R : ℝ) ^ 2 ≤ (1 + 5 / 2 * bankCb / E) ^ 2 * ((nGrp M e : ℝ) * H') := by
      have h0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have := pow_le_pow_left₀ h0 hR' 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at this; exact this
    have hntq : (qt : ℝ) * nt ≤ wc * (1 + 1 / E) := by
      have h1 : ((qt * nt : ℕ) : ℝ) + 1 ≤ wc + qt := by exact_mod_cast (by omega)
      have h2 : E * qt ≤ wc + E - 1 := by
        have : ((e * qt : ℕ) : ℝ) + 1 ≤ ((wc + e : ℕ) : ℝ) := by exact_mod_cast (by omega)
        push_cast at this; rw [hEdef]; linarith
      have h3 : (qt : ℝ) - 1 ≤ wc / E := by
        rw [le_div_iff₀ hE0]; nlinarith
      have : (wc : ℝ) * (1 + 1 / E) = wc + wc / E := by ring
      push_cast at h1
      rw [this]; linarith
    have hm'E : (nGrp M e : ℝ) * E ^ 2 ≤ (2 : ℝ) ^ (h + 2 * j) * (1 + 1 / E) := by
      have hee1 : 1 ≤ e * e := Nat.mul_pos hepos hepos
      have h1 : ((e * e * nGrp M e : ℕ) : ℝ) + 1 ≤ ((M + e * e : ℕ) : ℝ) := by
        exact_mod_cast (by omega)
      push_cast at h1
      rw [hMr] at h1
      have h2 : (e : ℝ) * e = E ^ 2 := by rw [hEdef]; ring
      rw [h2] at h1
      have h3 : E ^ 2 ≤ (2 : ℝ) ^ (h + 2 * j) / E := by
        rw [le_div_iff₀ hE0]; nlinarith
      have e4 : (2 : ℝ) ^ (h + 2 * j) * (1 + 1 / E) =
          (2 : ℝ) ^ (h + 2 * j) + (2 : ℝ) ^ (h + 2 * j) / E := by ring
      rw [e4]; nlinarith
    have harea : ((nGrp M e : ℝ) * H') * (qt : ℝ) ^ 2 ≤
        (1 + 1 / E) * (1 + 2 / E) * (1 + 1 / E) ^ 2 * ((2 : ℝ) ^ (h + 2 * j) * Tc * wc ^ 2) := by
      rw [hH'r]
      have hq2 : ((qt : ℝ) * nt) ^ 2 ≤ ((wc : ℝ) * (1 + 1 / E)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hntq 2
      have e1 : (nGrp M e : ℝ) * (Tc * (E * E + (E + E)) * (nt : ℝ) ^ 2) * (qt : ℝ) ^ 2 =
          ((nGrp M e : ℝ) * E ^ 2) * (1 + 2 / E) * Tc * ((qt : ℝ) * nt) ^ 2 := by
        field_simp; ring
      rw [e1]
      calc ((nGrp M e : ℝ) * E ^ 2) * (1 + 2 / E) * Tc * ((qt : ℝ) * nt) ^ 2
          ≤ ((2 : ℝ) ^ (h + 2 * j) * (1 + 1 / E)) * (1 + 2 / E) * Tc *
            ((wc : ℝ) * (1 + 1 / E)) ^ 2 := by gcongr
        _ = (1 + 1 / E) * (1 + 2 / E) * (1 + 1 / E) ^ 2 *
            ((2 : ℝ) ^ (h + 2 * j) * Tc * wc ^ 2) := by ring
    have hexp := loss_le_exp hE0
    calc ((R * qt : ℕ) : ℝ) ^ 2 = (R : ℝ) ^ 2 * (qt : ℝ) ^ 2 := by push_cast; ring
      _ ≤ (1 + 5 / 2 * bankCb / E) ^ 2 * ((nGrp M e : ℝ) * H') * (qt : ℝ) ^ 2 := by gcongr
      _ = (1 + 5 / 2 * bankCb / E) ^ 2 * (((nGrp M e : ℝ) * H') * (qt : ℝ) ^ 2) := by ring
      _ ≤ (1 + 5 / 2 * bankCb / E) ^ 2 * ((1 + 1 / E) * (1 + 2 / E) * (1 + 1 / E) ^ 2 *
            ((2 : ℝ) ^ (h + 2 * j) * Tc * wc ^ 2)) := by gcongr
      _ = ((1 + 5 / 2 * bankCb / E) ^ 2 * ((1 + 1 / E) * (1 + 2 / E) * (1 + 1 / E) ^ 2)) *
            ((2 : ℝ) ^ (h + 2 * j) * Tc * wc ^ 2) := by ring
      _ ≤ Real.exp (Kγ / E) * ((2 : ℝ) ^ (h + 2 * j) * Tc * wc ^ 2) := by gcongr
  · -- `qt h' ≤ 6 e³ Tc wc`
    show ((qt * H' : ℕ) : ℝ) ≤ 6 * E ^ 3 * Tc * wc
    have h1 : ((qt * nt : ℕ) : ℝ) ≤ 2 * wc := by
      have : qt * nt ≤ 2 * wc := by omega
      exact_mod_cast this
    push_cast at h1 ⊢
    rw [hH'r]
    have h3 : E * E + (E + E) ≤ 3 * E ^ 2 := by nlinarith
    calc (qt : ℝ) * (Tc * (E * E + (E + E)) * (nt : ℝ) ^ 2)
        = Tc * (E * E + (E + E)) * nt * (qt * nt) := by ring
      _ ≤ Tc * (3 * E ^ 2) * E * (2 * wc) := by gcongr
      _ = 6 * E ^ 3 * Tc * wc := by ring
  · -- `h' ≤ 3 e⁴ Tc`
    exact hh'hi
  · -- `⌈log₂ R⌉ ≤ 3e`
    exact Nat.clog_le_of_le_pow hR3e
  · -- `ng ≤ scC (R + h' (3e)³)`
    show (Bank.BatchW.ancN rt.k R : ℝ) ≤ scC * (R + H' * (3 * E) ^ 3)
    have h1 : (Bank.BatchW.ancN rt.k R : ℝ) ≤ 8 * R := by exact_mod_cast hng
    have h2 : (0 : ℝ) ≤ H' * (3 * E) ^ 3 := by positivity
    unfold scC
    linarith
  · -- `M' e² ≤ 2 M`
    exact hm'hi

end Count

end Graded
