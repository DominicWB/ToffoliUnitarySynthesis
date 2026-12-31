import GradedSynthesis.Gen.GenX
import GradedSynthesis.Gen.GenXSum
import GradedSynthesis.Level.AsymW
import GradedSynthesis.Algo.Poly

/-!
# Crude bounds of the public data of the emitted description (Theorem 2.2)

The cost of the classical generator of the description of the returned circuit (Theorem 2.2,
`Gen.GX.genX`) is bounded by explicit expressions in the plan quantities of `plan l` at the
layout `l = Algo.X.lN N` (`4095 ≤ l`), in the label widths and in a bit length `Z` of the numbers
handled. This file bounds all these plan quantities crudely by powers of `d = 2^l`, with one
absolute constant `C₀` at least the constants `C_root` of the widths (Lemma 7.3) and `C_rt'` of
the routers (Section 7.3), and relates `d` and the label width to the input sizes `N` and `p`:

* the widths, banks, events, groups, square sides and triples of the supplies (`wid_le`, `Rb_le`,
  `nEv_le`, `M_le`, `q_le`, `Hn_le`), the read widths, routers and routing ancillas (`kr_le`,
  `rt_le`, `ancN_le`): at most `O(d)` or `O(d²)`;
* the label sizes `Lin`, `gI`, `kI`, `ah`, `al` (at most `2l`), `2^{Lin} ≤ d²`, `2^{gI} ≤ d`,
  `2^{kI} ≤ d²`, `2^{hcL} ≤ 2^9 d`, `2^{jcL} ≤ d`, the top height, the grid and leaf exponents and
  the leaf strings `K ≤ 21 d²`;
* the numbers handled by the annotation (`cellN_le`, `bankN_le`, `sizeN_le`) and the number of
  nodes of a description (`nodes_le`);
* the numbers of invocations `E_j ≤ d` (`EE_le`) and `E_{k+1} ≤ 3 · 2^9 d²` (`EE_leaf_le`);
* the sizes of the problem: `d ≤ 2^{4096} N` (`two_pow_lN_le`), `2^{kOf p} ≤ p + 2`
  (`two_pow_kOf_le`) and `kOf p ≤ p + 1` (`kOf_le`).
-/

open Finset

namespace Graded

namespace Gen

namespace Crude

open Graded.Level Graded.Level.Pub Graded.Round Graded.Depth

/-! ### The constant -/

/-- The constants of the widths (`w ≤ C_root d`, Lemma 7.3) and of the routers
(`k 2^k ≤ C_rt' R_b`, Section 7.3) are bounded by one absolute constant. -/
theorem exists_C₀ : ∃ C : ℕ, CWroot ≤ C ∧ Crt' ≤ C ∧ 1 ≤ C :=
  ⟨CWroot + Crt' + 1, Nat.le_add_right_of_le (Nat.le_add_right _ _),
    Nat.le_add_right_of_le (Nat.le_add_left _ _), Nat.le_add_left _ _⟩

/-- **The constant of the crude bounds**: an absolute constant `C₀ ≥ max (C_root, C_rt', 1)`,
chosen through `exists_C₀` (so that it is never unfolded to the constants of Lemma 6.2). -/
noncomputable def C₀ : ℕ := Classical.choose exists_C₀

lemma CWroot_le_C₀ : CWroot ≤ C₀ := (Classical.choose_spec exists_C₀).1

lemma Crt_le_C₀ : Crt' ≤ C₀ := (Classical.choose_spec exists_C₀).2.1

lemma one_le_C₀ : 1 ≤ C₀ := (Classical.choose_spec exists_C₀).2.2

/-! ### Polynomials in `n = l + 1` against `d = 2^l` -/

section Poly

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- `70 n² ≤ d`. -/
lemma sq_le_d : 70 * (l + 1) ^ 2 ≤ 2 ^ l := by
  have h1 := Algo.pow5_le hl
  have h2 : 70 ≤ (l + 1) ^ 3 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 5 ≤ l + 1 by omega) 3)
  calc 70 * (l + 1) ^ 2 ≤ (l + 1) ^ 3 * (l + 1) ^ 2 := Nat.mul_le_mul_right _ h2
    _ = (l + 1) ^ 5 := by ring
    _ ≤ 2 ^ l := h1

/-- `68 n³ ≤ d`. -/
lemma cube_le_d : 68 * (l + 1) ^ 3 ≤ 2 ^ l := by
  have h1 := Algo.pow5_le hl
  have h2 : 68 ≤ (l + 1) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 9 ≤ l + 1 by omega) 2)
  calc 68 * (l + 1) ^ 3 ≤ (l + 1) ^ 2 * (l + 1) ^ 3 := Nat.mul_le_mul_right _ h2
    _ = (l + 1) ^ 5 := by ring
    _ ≤ 2 ^ l := h1

/-- `3l + 17 ≤ d`. -/
lemma lin_le_d : 3 * l + 17 ≤ 2 ^ l := by
  have := Algo.lin_le hl
  omega

/-- `20000 n^{11} ≤ d³`. -/
lemma pow11_le_d : 20000 * (l + 1) ^ 11 ≤ (2 ^ l) ^ 3 := by
  have h1 := Algo.pow5_le hl
  have h2 : 20000 ≤ (l + 1) ^ 4 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 12 ≤ l + 1 by omega) 4)
  calc 20000 * (l + 1) ^ 11 ≤ (l + 1) ^ 4 * (l + 1) ^ 11 := Nat.mul_le_mul_right _ h2
    _ = ((l + 1) ^ 5) ^ 3 := by ring
    _ ≤ (2 ^ l) ^ 3 := Nat.pow_le_pow_left h1 3

omit hl in
/-- `d ≤ d²`. -/
lemma d_le_sq : 2 ^ l ≤ (2 ^ l) ^ 2 := Nat.le_self_pow (by norm_num) _

end Poly

/-! ### The plan quantities -/

section Plan

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- **The widths up to the root are `O(d)`**: `wid h ≤ C₀ d` (Lemma 7.3). -/
theorem wid_le {h : ℕ} (hh : h ≤ kk l + 1) : (plan l).wid h ≤ C₀ * 2 ^ l :=
  (plan_wid_le_d hl hh).trans (Nat.mul_le_mul_right _ CWroot_le_C₀)

omit hl in
/-- `1 ≤ C₀ d`. -/
lemma one_le_C₀d : 1 ≤ C₀ * 2 ^ l := Nat.mul_pos one_le_C₀ (Nat.two_pow_pos l)

/-- **The bank sides are `O(d)`**: `R_b ≤ wid (h + 1) ≤ C₀ d`. -/
theorem Rb_le {h : ℕ} (hh : h ≤ kk l) : ((plan l).sp h).Rb ≤ C₀ * 2 ^ l :=
  (Rb_le_wid_succ (plan l) h).trans (wid_le hl (by omega))

/-- **The events of the supplies are `O(d)`**: `nEv q H ≤ R_b ≤ C₀ d`. -/
theorem nEv_le {h : ℕ} (hh : h ≤ kk l) :
    Supply.nEv ((plan l).sp h).q (Hn l h) ≤ C₀ * 2 ^ l :=
  (nEv_le_Rb (plan l) h).trans (Rb_le hl hh)

/-- At and above the top height the supply has one group. -/
lemma M_of_ge {h : ℕ} (hh : kk l ≤ h) : ((plan l).sp h).M = 1 := by
  rw [plan_eq hl]
  show (planSp l h).M = 1
  rw [planSp_of_le hh]
  rfl

/-- **The groups of every supply are at most `d`**: `M ≤ 2^{I_j} ≤ d` below the top height. -/
theorem M_le (h : ℕ) : ((plan l).sp h).M ≤ 2 ^ l := by
  rcases Nat.lt_or_ge h (kk l) with hh | hh
  · have h1 := M_le_II hl (j := kk l - h) (by omega)
    rw [Nat.sub_sub_self hh.le] at h1
    have h2 := two_pow_II_le_d hl (j := kk l - h) (by omega)
    have h3 : 2 ^ II l (kk l - h) ≤ (l + 1) * 2 ^ II l (kk l - h) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  · rw [M_of_ge hl hh]
    exact Nat.one_le_two_pow

/-- `a_j ≤ 2l`. -/
lemma ae_le (j : ℕ) : ae l j ≤ 2 * l := by
  have := uu_le_l hl j
  unfold ae
  omega

/-- **The inner labels have at most `2l` bits** at every height. -/
theorem Lin_le (h : ℕ) : (plan l).Lin h ≤ 2 * l := by
  rcases h with _ | h
  · rw [plan_Lin_zero hl]; exact ae_le hl _
  · rcases Nat.lt_or_ge h (kk l) with hh | hh
    · rw [plan_Lin_succ hl hh]; exact ae_le hl _
    · show (plan l).gI h + (plan l).kI h ≤ 2 * l
      rw [plan_gI hl, plan_kI hl, planG_of_le hh, planK_of_le hh]
      omega

/-- The group bits of the inner labels: `gI ≤ 2l`. -/
theorem gI_le (h : ℕ) : (plan l).gI h ≤ 2 * l := by
  have := Lin_le hl (h + 1)
  have e : (plan l).Lin (h + 1) = (plan l).gI h + (plan l).kI h := rfl
  omega

/-- The entry bits of the inner labels: `kI ≤ 2l`. -/
theorem kI_le (h : ℕ) : (plan l).kI h ≤ 2 * l := by
  have := Lin_le hl (h + 1)
  have e : (plan l).Lin (h + 1) = (plan l).gI h + (plan l).kI h := rfl
  omega

/-- **The values of an inner label**: `2^{Lin h} ≤ d²`. -/
theorem two_pow_Lin_le (h : ℕ) : 2 ^ (plan l).Lin h ≤ (2 ^ l) ^ 2 := by
  rw [← pow_mul, mul_comm]
  exact Nat.pow_le_pow_right (by norm_num) (Lin_le hl h)

/-- The entries of a square: `q² ≤ d²`. -/
theorem q_mul_q_le (h : ℕ) : ((plan l).sp h).q * ((plan l).sp h).q ≤ (2 ^ l) ^ 2 := by
  rw [← two_pow_kI (plan l) h, ← pow_mul, mul_comm]
  exact Nat.pow_le_pow_right (by norm_num) (kI_le hl h)

/-- **The square sides**: `q ≤ d²`. -/
theorem q_le (h : ℕ) : ((plan l).sp h).q ≤ (2 ^ l) ^ 2 := by
  have h1 := one_le_q (plan l) h
  have h2 : ((plan l).sp h).q ≤ ((plan l).sp h).q * ((plan l).sp h).q :=
    Nat.le_mul_of_pos_left _ h1
  exact h2.trans (q_mul_q_le hl h)

/-- The values of the group bits: `2^{gI} = M ≤ d`. -/
theorem two_pow_gI_le (h : ℕ) : 2 ^ (plan l).gI h ≤ 2 ^ l := by
  rw [two_pow_gI]; exact M_le hl h

/-- The values of the entry bits: `2^{kI} = q² ≤ d²`. -/
theorem two_pow_kI_le (h : ℕ) : 2 ^ (plan l).kI h ≤ (2 ^ l) ^ 2 := by
  rw [two_pow_kI]; exact q_mul_q_le hl h

/-- **The colours of a node**: `2^{hcL} ≤ 2^9 d`. -/
theorem two_pow_hcL_le (h : ℕ) : 2 ^ hcL l h ≤ 2 ^ 9 * 2 ^ l := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by have := hcL_le hl h; omega)

/-- The intra-group cells: `2^{jcL} ≤ d`. -/
theorem two_pow_jcL_le (h : ℕ) : 2 ^ jcL l h ≤ 2 ^ l :=
  Nat.pow_le_pow_right (by norm_num) (jcL_le hl h)

omit hl in
/-- At most two phase states per call. -/
theorem nbOf_le (h : ℕ) : nbOf h ≤ 2 := by
  rcases h with _ | h <;> simp [nbOf]

/-- **The triples of a node**: `H ≤ 2^{10} d`. -/
theorem Hn_le (h : ℕ) : Hn l h ≤ 2 ^ 10 * 2 ^ l := by
  have h1 := nbOf_le h
  have h2 := two_pow_hcL_le hl h
  unfold Hn
  calc nbOf h * 2 ^ hcL l h ≤ 2 * (2 ^ 9 * 2 ^ l) := Nat.mul_le_mul h1 h2
    _ = 2 ^ 10 * 2 ^ l := by ring

/-- The high leaf address bits: `ah ≤ 2l`. -/
theorem ah_le : (plan l).ah ≤ 2 * l := by
  have := Lin_le hl 0
  have e : (plan l).Lin 0 = (plan l).ah + (plan l).al := rfl
  omega

/-- The low leaf address bits: `al ≤ 2l`. -/
theorem al_le : (plan l).al ≤ 2 * l := by
  have := Lin_le hl 0
  have e : (plan l).Lin 0 = (plan l).ah + (plan l).al := rfl
  omega

/-- The top height: `top + 1 ≤ l`. -/
theorem top_le : (plan l).top + 1 ≤ l := by
  rw [plan_top hl]; exact Algo.kk_le hl

/-- The grid exponent: `gridExp ≤ 2l + 16`. -/
theorem gridExp_le : gridExp l ≤ 2 * l + 16 := Algo.gridExp_le hl

/-- The leaf exponent: `bexp ≤ l`. -/
theorem bexp_le : bexp l ≤ l := bexp_le_l hl

/-- **The leaf strings**: `K = 21 b² ≤ 21 d²`. -/
theorem KL_le : KL l ≤ 21 * (2 ^ l) ^ 2 := by
  unfold KL
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by norm_num) (bexp_le_l hl)) 2)

/-- **The read widths**: `kr ≤ 3 C₀ d`. -/
theorem kr_le {h : ℕ} (hh : h ≤ kk l + 1) : (plan l).kr h ≤ 3 * (C₀ * 2 ^ l) :=
  (Level.kr_le (plan l) h).trans (Nat.mul_le_mul_left 3 (wid_le hl hh))

/-- **The routers**: `k 2^k ≤ C₀ · C₀ d` (Section 7.3). -/
theorem rt_le {h : ℕ} (hh : h ≤ kk l) :
    ((plan l).sp h).rt.k * 2 ^ ((plan l).sp h).rt.k ≤ C₀ * (C₀ * 2 ^ l) :=
  (rt_le_plan hl hh).trans (Nat.mul_le_mul Crt_le_C₀ (Rb_le hl hh))

omit hl in
lemma ancN_aux {N k2 R W c : ℕ} (h1 : N ≤ 1 + 3 * k2 + 6 * R) (h2 : k2 ≤ c * W) (h3 : R ≤ W)
    (h4 : 1 ≤ W) : N ≤ (3 * c + 7) * W := by
  have e : (3 * c + 7) * W = 3 * (c * W) + 7 * W := by ring
  omega

/-- **The routing ancillas**: `N_a ≤ (3 C₀ + 7) C₀ d`. -/
theorem ancN_le {h : ℕ} (hh : h ≤ kk l) :
    Bank.BatchW.ancN ((plan l).sp h).rt.k ((plan l).sp h).Rb ≤ (3 * C₀ + 7) * (C₀ * 2 ^ l) :=
  ancN_aux (Level.ancN_le _ _) (rt_le hl hh) (Rb_le hl hh) one_le_C₀d

end Plan

/-! ### The numbers of invocations -/

section Sched

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- **The invocations at depth `j ≤ k`**: `E_j ≤ d`. -/
theorem EE_le {j : ℕ} (hj : j ≤ kk l) : EE l j ≤ 2 ^ l := by
  have h1 := EE_two_pow_II_le hl hj
  have h2 := pow_four_mul_le hl
  have h3 : EE l j ≤ EE l j * 2 ^ II l j := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h4 : (l + 1) ^ 3 * 4 ^ LL l ≤ (l + 1) ^ 4 * 4 ^ LL l :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  omega

/-- **The leaf-level calls**: `E_{k+1} ≤ 3 · 2^9 d²`. -/
theorem EE_leaf_le : EE l (kk l + 1) ≤ 3 * 2 ^ 9 * (2 ^ l) ^ 2 := by
  rw [EE_succ]
  have h1 := EE_le hl (le_refl (kk l))
  have hf : fc l (kk l) ≤ l + 9 := by
    have := hcL_le hl 0
    rwa [hcL_eq_fc, Nat.sub_zero] at this
  have h2 : 2 ^ fc l (kk l) ≤ 2 ^ 9 * 2 ^ l := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 3 * 2 ^ fc l (kk l) * EE l (kk l) ≤ 3 * (2 ^ 9 * 2 ^ l) * 2 ^ l :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h1
    _ = 3 * 2 ^ 9 * (2 ^ l) ^ 2 := by ring

/-- The heights: `k + 2 ≤ d`. -/
theorem kk_add_two_le : kk l + 2 ≤ 2 ^ l := by
  have := Algo.kk_le hl
  have := Algo.lt_D hl
  omega

end Sched

/-! ### The numbers handled by the annotation -/

/-- The nodes of a description of height `h`: at most `(h + 1) dim_h²`. -/
lemma nodes_le_aux (l : ℕ) : ∀ h, Dsc.nodes l h ≤ (h + 1) * ((shp l).dim h) ^ 2
  | 0 => by
    have : 1 ≤ (shp l).dim 0 := Sec5.dim_pos _ _
    show 1 ≤ (0 + 1) * ((shp l).dim 0) ^ 2
    nlinarith
  | h + 1 => by
    have ih := nodes_le_aux l h
    have hd : 1 ≤ (shp l).R h * (shp l).dim h := Sec5.dim_pos _ (h + 1)
    show 1 + (shp l).R h * (shp l).R h * Dsc.nodes l h ≤
      (h + 1 + 1) * ((shp l).R h * (shp l).dim h) ^ 2
    calc 1 + (shp l).R h * (shp l).R h * Dsc.nodes l h
        ≤ 1 + (shp l).R h * (shp l).R h * ((h + 1) * ((shp l).dim h) ^ 2) := by gcongr
      _ = 1 + (h + 1) * ((shp l).R h * (shp l).dim h) ^ 2 := by ring
      _ ≤ ((shp l).R h * (shp l).dim h) ^ 2 + (h + 1) * ((shp l).R h * (shp l).dim h) ^ 2 := by
          gcongr; nlinarith
      _ = (h + 1 + 1) * ((shp l).R h * (shp l).dim h) ^ 2 := by ring

section Ann

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- **The numbers handled by a counted child**: `cellN ≤ 4 d²`. -/
theorem cellN_le {h : ℕ} (hh : h ≤ kk l + 1) : Dsc.cellN (plan l) h ≤ 4 * (2 ^ l) ^ 2 := by
  have h0 : hcL l h + jcL l h ≤ l := by rw [hc_add_jc hl h]; exact uu_le_l hl _
  have h1 : 2 ^ (hcL l h + jcL l h + 1) ≤ 2 ^ (l + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have e1 : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [pow_succ]; ring
  have h2 := top_le hl
  have h3 := two_pow_Lin_le hl h
  have h4 := Algo.kk_le hl
  have h5 := lin_le_d hl
  have h6 := d_le_sq (l := l)
  unfold Dsc.cellN
  omega

/-- **The numbers handled by the bank matrices of a supply**: `bankN ≤ 5 C₀ d + 2^{12} d²`. -/
theorem bankN_le {h : ℕ} (hh : h ≤ kk l) :
    Dsc.bankN (plan l) h ≤ 5 * (C₀ * 2 ^ l) + 2 ^ 12 * (2 ^ l) ^ 2 := by
  have h1 : ((plan l).sp h).Rb * (plan l).wid h ≤ C₀ * 2 ^ l := wid_le hl (h := h + 1) (by omega)
  have h2 := M_le hl h
  have h3 := nEv_le hl hh
  have h4 := Rb_le hl hh
  have h5 := wid_le hl (h := h) (by omega)
  have h6 := q_mul_q_le hl h
  have h7 := q_le hl h
  have h8 := Hn_le hl h
  have h9 := two_pow_Lin_le hl (h + 1)
  have h10 := two_pow_hcL_le hl h
  have h11 : h ≤ 2 ^ l := by have := Algo.kk_le hl; have := lin_le_d hl; omega
  have h12 := d_le_sq (l := l)
  unfold Dsc.bankN
  omega

/-- **The size condition of the annotation**: `sizeN ≤ 6 C₀ d + 2^{13} d²` at every height
`h ≤ k + 1`. -/
theorem sizeN_le {h : ℕ} (hh : h ≤ kk l + 1) :
    Dsc.sizeN (plan l) h ≤ 6 * (C₀ * 2 ^ l) + 2 ^ 13 * (2 ^ l) ^ 2 := by
  rcases h with _ | h
  · have h1 := cellN_le hl (h := 0) (by omega)
    have h2 := wid_le hl (h := 0) (by omega)
    have h3 : 2 ^ (plan l).al * KL l ≤ (plan l).wid 0 := by
      rw [plan_al hl, plan_wid_zero hl]; exact le_max_right _ _
    have h4 := KL_le hl
    show Dsc.cellN (plan l) 0 + 2 * (plan l).wid 0 + 2 ^ (plan l).al * KL l + KL l ≤ _
    omega
  · have h1 := cellN_le hl (h := h + 1) hh
    have h2 := wid_le hl (h := h + 1) hh
    have h3 := bankN_le hl (h := h) (by omega)
    show Dsc.cellN (plan l) (h + 1) + (plan l).wid (h + 1) + Dsc.bankN (plan l) h ≤ _
    omega

/-- **The nodes of a description** of height `h ≤ k + 1`: at most `d³`. -/
theorem nodes_le {h : ℕ} (hh : h ≤ kk l + 1) : Dsc.nodes l h ≤ (2 ^ l) ^ 3 := by
  have h1 := nodes_le_aux l h
  have h2 := Algo.dim_le hl hh
  have h3 := Algo.kk_le hl
  have h4 := Algo.lt_D hl
  calc Dsc.nodes l h ≤ (h + 1) * ((shp l).dim h) ^ 2 := h1
    _ ≤ 2 ^ l * (2 ^ l) ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h2 2)
    _ = (2 ^ l) ^ 3 := by ring

end Ann

/-! ### The sizes of the problem -/

/-- The layout at `N` is `q(N)`. -/
lemma lN_eq (N : ℕ) : Algo.X.lN N = Upper.qOf N := Fintype.card_fin _

/-- The layout at `N` is at least `4095`. -/
lemma le_lN (N : ℕ) : 4095 ≤ Algo.X.lN N := Algo.hlN N

/-- `N ≤ d`. -/
lemma le_two_pow_lN (N : ℕ) : N ≤ 2 ^ Algo.X.lN N := by
  rw [lN_eq]; exact Upper.le_two_pow_qOf N

/-- `2^{max a (clog₂ N)} ≤ 2^K N` for `a < K` and `N ≥ 1`. -/
lemma two_pow_max_clog_le {a K N : ℕ} (haK : a < K) (hN : 1 ≤ N) :
    2 ^ max a (Nat.clog 2 N) ≤ 2 ^ K * N := by
  rcases Nat.lt_or_ge a (Nat.clog 2 N) with h | h
  · rw [max_eq_right h.le]
    have hN2 : 1 < N := by
      by_contra hc
      have e : N = 1 := by omega
      rw [e, Nat.clog_one_right] at h
      omega
    have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hN2
    have h2 : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hc : Nat.clog 2 N = (Nat.clog 2 N).pred + 1 :=
      (Nat.succ_pred_eq_of_pos (by omega)).symm
    rw [hc, pow_succ]
    calc 2 ^ (Nat.clog 2 N).pred * 2 ≤ N * 2 ^ 1 := Nat.mul_le_mul_right _ h1.le
      _ ≤ N * 2 ^ K := Nat.mul_le_mul_left _ h2
      _ = 2 ^ K * N := Nat.mul_comm _ _
  · rw [max_eq_left h]
    calc 2 ^ a ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) haK.le
      _ ≤ 2 ^ K * N := Nat.le_mul_of_pos_right _ hN

/-- **The dimension against the input size**: `d ≤ 2^{4096} N` for `N ≥ 1`. -/
theorem two_pow_lN_le {N : ℕ} (hN : 1 ≤ N) : 2 ^ Algo.X.lN N ≤ 2 ^ 4096 * N := by
  rw [lN_eq]
  unfold Upper.qOf
  exact two_pow_max_clog_le (by norm_num) hN

/-- **The dimension against the input size**: `d ≤ 2^{4096} (N + 1)`. -/
theorem two_pow_lN_le_succ (N : ℕ) : 2 ^ Algo.X.lN N ≤ 2 ^ 4096 * (N + 1) := by
  have h1 : Algo.X.lN N ≤ Algo.X.lN (N + 1) := by
    rw [lN_eq, lN_eq]
    unfold Upper.qOf
    exact max_le_max le_rfl (Nat.clog_mono_right 2 (Nat.le_succ N))
  exact (Nat.pow_le_pow_right (by norm_num) h1).trans (two_pow_lN_le (by omega))

/-- **The label width against the precision**: `2^{kOf p} ≤ p + 2`. -/
theorem two_pow_kOf_le (p : ℕ) : 2 ^ Upper.kOf p ≤ p + 2 := by
  have h := Upper.two_pow_kOf_lt p
  rw [pow_succ] at h
  omega

/-- `2^{kOf p + 1} ≤ 2p + 5`. -/
theorem two_pow_kOf_succ_le (p : ℕ) : 2 ^ (Upper.kOf p + 1) ≤ 2 * p + 5 := by
  have h := Upper.two_pow_kOf_lt p
  omega

/-- `p + 3 ≤ 2^{kOf p + 1}`. -/
theorem le_two_pow_kOf_succ (p : ℕ) : p + 3 ≤ 2 ^ (Upper.kOf p + 1) := Upper.le_two_pow_kOf p

/-- **The label width is linear**: `kOf p ≤ p + 1`. -/
theorem kOf_le (p : ℕ) : Upper.kOf p ≤ p + 1 := by
  have h1 := two_pow_kOf_le p
  have h2 : Upper.kOf p < 2 ^ Upper.kOf p := Nat.lt_two_pow_self
  omega

end Crude

end Gen

end Graded
