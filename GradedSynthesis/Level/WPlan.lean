import GradedSynthesis.Level.Psi
import GradedSynthesis.Level.WLabel

/-!
# The public data of the recursion for the schedule

For `d = 2^l` with `l ≥ 4095` (`k = kk l`) this file fixes the public data `plan l : Plan l` of
the recursion for the schedule of Section 5.3 and identifies its inner labels, widths, banks and
routers with the level data of Sections 7.1 and 7.3 (`lev`, `levRoot`, `ww`, `wroot`). A node at
height `h + 1 ≤ k + 1` sits at depth `k - h`; the root has height `k + 1` and depth `0`.

* `plan_Hn`: the node at height `h + 1` has `H_{k-h}` triples, `Hn l h = HH l (k - h)`.
* `supOfData`: a packed supply from the public data `LevelData` of a level: the group bits read
  as one of `2^g` groups, the entry bits as an entry of a square of side `q` with `q² = 2^e`.
* `plan l` (`plan_eq`: it is `planSched l hl` for `l ≥ 4095`): the leaf address split
  `a_k = ahi + alo` of Eq. (187) (`plan_ah`, `plan_al`); top height `k` (`plan_top`); below the
  top height the inner label of the invocation at height `h + 1` is the compact address within
  its caller at depth `j = k - h - 1`: `g_j` group bits and `e_j` entry bits, `M = 2^{g_j}`
  groups, squares of side `q_j`, and the bank and router of `lev l j` (`plan_M`, `plan_q`,
  `plan_Rb`, `plan_rtk`); the root supply has no inner label, one group, `q = 1`, and the
  elementary bank `levRoot l` of the `3 H_0` root phases (`plan_M_top`, `plan_q_top`,
  `plan_Rb_top`, `plan_rtk_top`).
* `plan_Lin_zero`, `plan_Lin_succ`, `plan_Lin`, `plan_Lin_top`: the inner labels have `a_k`,
  `a_{k-h-1}` and `0` bits.
* `plan_wid_zero`, `plan_wid`, `plan_wid_top`: the widths are `w_k`, `w_{k-h}` (Eq. (191)) and
  `w_root`.
* The estimates in height form: `plan_bits_le` (`3 H w² ≤ C_W1 z²`) and
  `plan_three_s_w_sq_le`; `plan_wid_zero_sq_le` (Eq. (187)); `plan_wid_top_le` and
  `plan_wid_le_d` (`w ≤ C_root d`); `plan_sum_wid_le`, `plan_sum_EE_wid_le` and
  `plan_sum_occ_le` (Eq. (208)); `plan_rt_le`, `plan_rt_top_le` and `plan_rt_top_le_d`
  (routers); `plan_sum_decoders_le` (decoders and routers of all calls).
-/

namespace Graded.Level.Pub

open Finset Depth Round Supply Bank

/-! ### Triples in depth form -/

/-- **The triples of a node in depth form**: the node at height `h + 1 ≤ k + 1` sits at depth
`k - h` and has `H_{k-h}` triples. -/
lemma plan_Hn {l h : ℕ} (hh : h ≤ kk l) : Hn l h = HH l (kk l - h) := by
  rcases h with _ | h
  · simp only [Hn, nbOf, HH, Nat.sub_zero, lt_irrefl, if_false, hcL, cbS, fc]
  · have h1 : kk l - (h + 1) < kk l := by omega
    simp only [Hn, nbOf, HH, if_pos h1, hcL, cbS, fc, one_mul]

/-- The triples of a node at height `h + 1`, for `j + h = k`, are `H_j`. -/
lemma plan_Hn' {l h j : ℕ} (hj : j + h = kk l) : Hn l h = HH l j := by
  rw [plan_Hn (by omega), show kk l - h = j by omega]

/-- The root has `H_0` triples. -/
lemma plan_Hn_top (l : ℕ) : Hn l (kk l) = HH l 0 := by
  rw [plan_Hn le_rfl, Nat.sub_self]

/-! ### Packed supplies from level data -/

/-- **A packed supply from the public data of a level**: the `g` group bits read as one of
`M = 2^{g'}` groups (`g = g'`), the `e` entry bits as an entry of a square of side `q`
(`q² = 2^e`), and the bank and routing data `d` for the `nEv q H` events. -/
noncomputable def supOfData {g e q H g' : ℕ} (hg : g = g') (hq : q * q = 2 ^ e)
    (d : LevelData g' (nEv q H)) : SupPub g e H where
  M := 2 ^ g'
  q := q
  Rb := d.R
  encG := (Prog.addrEqv g).trans (finCongr (by rw [hg]))
  enc := (Prog.addrEqv e).trans ((finCongr hq.symm).trans finProdFinEquiv.symm)
  m' := d.m
  hm := d.hm
  rt := d.rt
  hrt := d.hrt

/-! ### The plan of the schedule -/

/-- The group bits of the inner label of the invocation at height `h + 1`: `g_{k-h-1}` below the
top height `k`, none at and above it. -/
def planG (l h : ℕ) : ℕ := if h < kk l then ge l (kk l - h - 1) else 0

/-- The entry bits of the inner label of the invocation at height `h + 1`: `e_{k-h-1}` below
the top height `k`, none at and above it. -/
def planK (l h : ℕ) : ℕ := if h < kk l then ee l (kk l - h - 1) else 0

lemma planG_of_lt {l h : ℕ} (hh : h < kk l) : planG l h = ge l (kk l - h - 1) := if_pos hh

lemma planK_of_lt {l h : ℕ} (hh : h < kk l) : planK l h = ee l (kk l - h - 1) := if_pos hh

lemma planG_of_le {l h : ℕ} (hh : kk l ≤ h) : planG l h = 0 := if_neg (not_lt.2 hh)

lemma planK_of_le {l h : ℕ} (hh : kk l ≤ h) : planK l h = 0 := if_neg (not_lt.2 hh)

/-- **The supply of the invocation at height `h + 1`**. Below the top height its inner label is
the compact address within its caller at depth `j = k - h - 1`: `G_j = 2^{g_j}` groups, squares
of side `q_j`, and the bank and routing data of Lemma 6.2 (or the elementary bank) for the
`(q_j² + 2 q_j) H_{j+1}` events (`levData`). At and above the top height: one group, `q = 1`,
and the elementary bank for the `3 H` events. -/
noncomputable def planSp (l h : ℕ) : SupPub (planG l h) (planK l h) (Hn l h) :=
  if hh : h < kk l then
    supOfData (g' := ge l (kk l - h - 1)) (q := qq l (kk l - h - 1)) (planG_of_lt hh)
      (by rw [planK_of_lt hh, qq_mul_qq])
      (levData (ge l (kk l - h - 1)) (nEv (qq l (kk l - h - 1)) (Hn l h)))
  else
    supOfData (g' := 0) (q := 1) (planG_of_le (not_lt.1 hh))
      (by rw [planK_of_le (not_lt.1 hh), pow_zero, one_mul]) (elemData 0 (nEv 1 (Hn l h)))

lemma planSp_of_lt {l h : ℕ} (hh : h < kk l) :
    planSp l h = supOfData (g' := ge l (kk l - h - 1)) (q := qq l (kk l - h - 1)) (planG_of_lt hh)
      (by rw [planK_of_lt hh, qq_mul_qq])
      (levData (ge l (kk l - h - 1)) (nEv (qq l (kk l - h - 1)) (Hn l h))) :=
  dif_pos hh

lemma planSp_of_le {l h : ℕ} (hh : kk l ≤ h) :
    planSp l h = supOfData (g' := 0) (q := 1) (planG_of_le hh)
      (by rw [planK_of_le hh, pow_zero, one_mul]) (elemData 0 (nEv 1 (Hn l h))) :=
  dif_neg (not_lt.2 hh)

/-- The leaf address split has the size `a_k` of the compact address of a node at height `1`. -/
lemma plan_leaf_card {l : ℕ} (hl : 4095 ≤ l) : ahi l + alo l = hcL l 0 + 2 * jcL l 0 := by
  have h1 := alo_add_ahi hl
  have h2 := fc_le hl (le_refl (kk l))
  have e1 : hcL l 0 = fc l (kk l) := by simp only [hcL, cbS, fc, Nat.sub_zero]
  have e2 : jcL l 0 = uu l (kk l) - fc l (kk l) := by simp only [jcL, fc, Nat.sub_zero]
  have e3 : ae l (kk l) = 2 * uu l (kk l) - fc l (kk l) := rfl
  rw [e1, e2]
  omega

/-- The inner label of the invocation at height `h + 1 ≤ k` has the size `a_{k-h-1}` of the
compact address of a node at height `h + 2`. -/
lemma plan_node_card {l : ℕ} (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l) :
    planG l h + planK l h = hcL l (h + 1) + 2 * jcL l (h + 1) := by
  have h1 := ge_add_ee hl (j := kk l - h - 1) (by omega)
  have h2 := fc_le hl (j := kk l - h - 1) (by omega)
  have e0 : kk l - (h + 1) = kk l - h - 1 := by omega
  have e1 : hcL l (h + 1) = fc l (kk l - h - 1) := by simp only [hcL, cbS, fc, e0]
  have e2 : jcL l (h + 1) = uu l (kk l - h - 1) - fc l (kk l - h - 1) := by
    simp only [jcL, fc, e0]
  have e3 : ae l (kk l - h - 1) = 2 * uu l (kk l - h - 1) - fc l (kk l - h - 1) := rfl
  rw [planG_of_lt hh, planK_of_lt hh, e1, e2]
  omega

/-- **The public data of the recursion for the schedule** (`l ≥ 4095`): the leaf address split
`a_k = ahi + alo` of Eq. (187), top height `k`, the inner label of the invocation at height
`h + 1 ≤ k` read as the compact address of its caller (group and entry bits `g_{k-h-1}`,
`e_{k-h-1}`, placed on the address wires by `eAd`), and the supplies `planSp`. -/
noncomputable def planSched (l : ℕ) (hl : 4095 ≤ l) : Plan l where
  ah := ahi l
  al := alo l
  eL := (finCongr (plan_leaf_card hl)).trans (eAd _ _)
  top := kk l
  gI := planG l
  kI := planK l
  eA _ hh := (finCongr (plan_node_card hl hh)).trans (eAd _ _)
  sp := planSp l

/-- A plan for `l < 4095`, where the schedule is not used: top height `0`, the whole compact
address as the high leaf address, supplies with one group, `q = 1` and the elementary bank. -/
noncomputable def planSmall (l : ℕ) : Plan l where
  ah := hcL l 0 + 2 * jcL l 0
  al := 0
  eL := (finCongr (Nat.add_zero _)).trans (eAd _ _)
  top := 0
  gI := fun _ => 0
  kI := fun _ => 0
  eA h hh := absurd hh (Nat.not_lt_zero h)
  sp h := supOfData (g' := 0) (q := 1) rfl rfl (elemData 0 (nEv 1 (Hn l h)))

/-- **The public data of the recursion for the layout at `l`**: `planSched` for `l ≥ 4095`. -/
noncomputable def plan (l : ℕ) : Plan l := if hl : 4095 ≤ l then planSched l hl else planSmall l

lemma plan_eq {l : ℕ} (hl : 4095 ≤ l) : plan l = planSched l hl := dif_pos hl

/-! ### Transport of the level data -/

/-- The events of the supply at height `h + 1 ≤ k` are those of the level data at depth
`j = k - h - 1`: `nEv q_j H_{j+1} = h_j`. -/
lemma plan_nEv_eq_hv {l h j : ℕ} (hj : j + h + 1 = kk l) : nEv (qq l j) (Hn l h) = hv l j := by
  rw [plan_Hn' (j := j + 1) (by omega)]
  rfl

/-- The events of the root supply: `nEv 1 H_0 = 3 H_0`. -/
lemma plan_nEv_top (l : ℕ) : nEv 1 (Hn l (kk l)) = hroot l := by
  rw [plan_Hn_top]
  rfl

lemma planSp_Rb_of_lt {l h : ℕ} (hh : h < kk l) : (planSp l h).Rb = RR l (kk l - h - 1) := by
  rw [planSp_of_lt hh]
  show (levData (ge l (kk l - h - 1)) (nEv (qq l (kk l - h - 1)) (Hn l h))).R =
    (levData (ge l (kk l - h - 1)) (hv l (kk l - h - 1))).R
  rw [plan_nEv_eq_hv (by omega)]

lemma planSp_rtk_of_lt {l h : ℕ} (hh : h < kk l) :
    (planSp l h).rt.k = (lev l (kk l - h - 1)).rt.k := by
  rw [planSp_of_lt hh]
  show (levData (ge l (kk l - h - 1)) (nEv (qq l (kk l - h - 1)) (Hn l h))).rt.k =
    (levData (ge l (kk l - h - 1)) (hv l (kk l - h - 1))).rt.k
  rw [plan_nEv_eq_hv (by omega)]

lemma planSp_q_of_lt {l h : ℕ} (hh : h < kk l) : (planSp l h).q = qq l (kk l - h - 1) := by
  rw [planSp_of_lt hh]
  rfl

lemma planSp_M_of_lt {l h : ℕ} (hh : h < kk l) : (planSp l h).M = 2 ^ ge l (kk l - h - 1) := by
  rw [planSp_of_lt hh]
  rfl

lemma planSp_Rb_top (l : ℕ) : (planSp l (kk l)).Rb = RRroot l := by
  rw [planSp_of_le le_rfl]
  show (elemData 0 (nEv 1 (Hn l (kk l)))).R = (elemData 0 (hroot l)).R
  rw [plan_nEv_top]

lemma planSp_rtk_top (l : ℕ) : (planSp l (kk l)).rt.k = (levRoot l).rt.k := by
  rw [planSp_of_le le_rfl]
  show (elemData 0 (nEv 1 (Hn l (kk l)))).rt.k = (elemData 0 (hroot l)).rt.k
  rw [plan_nEv_top]

lemma planSp_q_top (l : ℕ) : (planSp l (kk l)).q = 1 := by
  rw [planSp_of_le le_rfl]
  rfl

lemma planSp_M_top (l : ℕ) : (planSp l (kk l)).M = 1 := by
  rw [planSp_of_le le_rfl]
  rfl

/-- The widths of a plan do not decrease with the height. -/
lemma plan_wid_mono {l : ℕ} (P : Plan l) {a b : ℕ} (hab : a ≤ b) : P.wid a ≤ P.wid b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact ih.trans (Nat.le_mul_of_pos_left _ (P.Rb_pos b))

/-! ### The identities of the plan -/

section Identities

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

lemma plan_top : (plan l).top = kk l := by rw [plan_eq hl]; rfl

lemma plan_ah : (plan l).ah = ahi l := by rw [plan_eq hl]; rfl

lemma plan_al : (plan l).al = alo l := by rw [plan_eq hl]; rfl

lemma plan_gI (h : ℕ) : (plan l).gI h = planG l h := by rw [plan_eq hl]; rfl

lemma plan_kI (h : ℕ) : (plan l).kI h = planK l h := by rw [plan_eq hl]; rfl

lemma plan_gI_of_lt {h : ℕ} (hh : h < kk l) : (plan l).gI h = ge l (kk l - h - 1) := by
  rw [plan_gI hl, planG_of_lt hh]

lemma plan_kI_of_lt {h : ℕ} (hh : h < kk l) : (plan l).kI h = ee l (kk l - h - 1) := by
  rw [plan_kI hl, planK_of_lt hh]

lemma plan_gI_top : (plan l).gI (kk l) = 0 := by rw [plan_gI hl, planG_of_le le_rfl]

lemma plan_kI_top : (plan l).kI (kk l) = 0 := by rw [plan_kI hl, planK_of_le le_rfl]

/-- The leaf calls' inner label has `a_k` bits. -/
lemma plan_Lin_zero : (plan l).Lin 0 = ae l (kk l) := by
  have h1 := alo_add_ahi hl
  rw [plan_eq hl]
  show ahi l + alo l = ae l (kk l)
  omega

/-- The inner label of the invocation at height `h + 1 ≤ k` has `a_{k-h-1}` bits. -/
lemma plan_Lin_succ {h : ℕ} (hh : h < kk l) : (plan l).Lin (h + 1) = ae l (kk l - h - 1) := by
  rw [plan_eq hl]
  show planG l h + planK l h = ae l (kk l - h - 1)
  rw [planG_of_lt hh, planK_of_lt hh]
  exact ge_add_ee hl (by omega)

/-- The root invocation has no inner label. -/
lemma plan_Lin_top : (plan l).Lin (kk l + 1) = 0 := by
  rw [plan_eq hl]
  show planG l (kk l) + planK l (kk l) = 0
  rw [planG_of_le le_rfl, planK_of_le le_rfl]

/-- The inner label of a call at height `h ≤ k` has `a_{k-h}` bits. -/
lemma plan_Lin {h : ℕ} (hh : h ≤ kk l) : (plan l).Lin h = ae l (kk l - h) := by
  rcases h with _ | h
  · rw [plan_Lin_zero hl, Nat.sub_zero]
  · rw [plan_Lin_succ hl (by omega), Nat.sub_sub]

/-- The bank side of the supply at height `h + 1 ≤ k` is `R_{k-h-1}`. -/
lemma plan_Rb {h : ℕ} (hh : h < kk l) : ((plan l).sp h).Rb = RR l (kk l - h - 1) := by
  rw [plan_eq hl]
  exact planSp_Rb_of_lt hh

/-- The routing levels of the supply at height `h + 1 ≤ k` are those of `lev l (k - h - 1)`. -/
lemma plan_rtk {h : ℕ} (hh : h < kk l) :
    ((plan l).sp h).rt.k = (lev l (kk l - h - 1)).rt.k := by
  rw [plan_eq hl]
  exact planSp_rtk_of_lt hh

/-- The square side of the supply at height `h + 1 ≤ k` is `q_{k-h-1}`. -/
lemma plan_q {h : ℕ} (hh : h < kk l) : ((plan l).sp h).q = qq l (kk l - h - 1) := by
  rw [plan_eq hl]
  exact planSp_q_of_lt hh

/-- The supply at height `h + 1 ≤ k` has `G_{k-h-1}` groups. -/
lemma plan_M {h : ℕ} (hh : h < kk l) : ((plan l).sp h).M = 2 ^ ge l (kk l - h - 1) := by
  rw [plan_eq hl]
  exact planSp_M_of_lt hh

/-- The bank side of the root supply is `R_root`. -/
lemma plan_Rb_top : ((plan l).sp (kk l)).Rb = RRroot l := by
  rw [plan_eq hl]
  exact planSp_Rb_top l

/-- The routing levels of the root supply are those of `levRoot l`. -/
lemma plan_rtk_top : ((plan l).sp (kk l)).rt.k = (levRoot l).rt.k := by
  rw [plan_eq hl]
  exact planSp_rtk_top l

lemma plan_q_top : ((plan l).sp (kk l)).q = 1 := by
  rw [plan_eq hl]
  exact planSp_q_top l

lemma plan_M_top : ((plan l).sp (kk l)).M = 1 := by
  rw [plan_eq hl]
  exact planSp_M_top l

/-- `plan_Rb` with the caller depth `j` (`j + h + 1 = k`). -/
lemma plan_Rb' {h j : ℕ} (hj : j + h + 1 = kk l) : ((plan l).sp h).Rb = RR l j := by
  rw [plan_Rb hl (by omega), show kk l - h - 1 = j by omega]

/-- `plan_rtk` with the caller depth `j` (`j + h + 1 = k`). -/
lemma plan_rtk' {h j : ℕ} (hj : j + h + 1 = kk l) : ((plan l).sp h).rt.k = (lev l j).rt.k := by
  rw [plan_rtk hl (by omega), show kk l - h - 1 = j by omega]

/-- `plan_q` with the caller depth `j` (`j + h + 1 = k`). -/
lemma plan_q' {h j : ℕ} (hj : j + h + 1 = kk l) : ((plan l).sp h).q = qq l j := by
  rw [plan_q hl (by omega), show kk l - h - 1 = j by omega]

/-- `plan_M` with the caller depth `j` (`j + h + 1 = k`). -/
lemma plan_M' {h j : ℕ} (hj : j + h + 1 = kk l) : ((plan l).sp h).M = 2 ^ ge l j := by
  rw [plan_M hl (by omega), show kk l - h - 1 = j by omega]

omit hl in
lemma plan_wid_succ (h : ℕ) : (plan l).wid (h + 1) = ((plan l).sp h).Rb * (plan l).wid h := rfl

/-- The leaf width is the lookup width `w_k` of Eq. (187). -/
lemma plan_wid_zero : (plan l).wid 0 = wk l := by
  rw [plan_eq hl]
  rfl

/-- **The widths of the plan are those of the schedule** (Eq. (191)): `wid h = w_{k-h}` for
`h ≤ k`. -/
lemma plan_wid : ∀ {h : ℕ}, h ≤ kk l → (plan l).wid h = ww l (kk l - h)
  | 0, _ => by rw [plan_wid_zero hl, Nat.sub_zero, ww_kk]
  | h + 1, hh => by
    rw [plan_wid_succ, plan_wid (h := h) (by omega), plan_Rb hl (by omega),
      ww_succ (j := kk l - (h + 1)) (by omega), show kk l - (h + 1) + 1 = kk l - h by omega,
      Nat.sub_sub]

/-- `plan_wid` with the depth `j` (`j + h = k`). -/
lemma plan_wid' {h j : ℕ} (hj : j + h = kk l) : (plan l).wid h = ww l j := by
  rw [plan_wid hl (by omega), show kk l - h = j by omega]

/-- The root width `w_root = R_root w_0`. -/
lemma plan_wid_top : (plan l).wid (kk l + 1) = wroot l := by
  rw [plan_wid_succ, plan_wid hl le_rfl, Nat.sub_self, plan_Rb_top hl]
  rfl

end Identities

/-! ### The estimates in height form -/

section Estimates

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- The coefficients exposed by one program at height `h + 1 ≤ k + 1` to its parent are
`A^bits_{k-h} = 3 H_{k-h} w_{k-h}²`. -/
lemma plan_PP {h : ℕ} (hh : h ≤ kk l) : 3 * Hn l h * (plan l).wid h ^ 2 = PP l (kk l - h) := by
  rw [plan_Hn hh, plan_wid hl hh]
  rfl

/-- **The bit estimate in height form** (Lemma 7.3): `3 H w² ≤ C_W1 z²` at every height
`h ≤ k`, with `z = 2^{zexp}` at depth `k - h`. -/
theorem plan_bits_le {h : ℕ} (hh : h ≤ kk l) :
    3 * Hn l h * (plan l).wid h ^ 2 ≤ CW1 * (2 ^ zexp l (kk l - h)) ^ 2 := by
  rw [plan_PP hl hh]
  exact PP_le hl (Nat.sub_le _ _)

/-- **The bit estimate in the form used in Section 7.4**: `3 s w² ≤ C_W1 z²` at every height
`h ≤ k`, with `s = 2^{hcL l h}` colours. -/
theorem plan_three_s_w_sq_le {h : ℕ} (hh : h ≤ kk l) :
    3 * 2 ^ hcL l h * (plan l).wid h ^ 2 ≤ CW1 * (2 ^ zexp l (kk l - h)) ^ 2 := by
  rw [plan_wid hl hh]
  exact three_s_w_sq_le hl (Nat.sub_le _ _)

/-- **The lookup width (Eq. (187))**: `w_k² ≤ 2 M_k K`. -/
theorem plan_wid_zero_sq_le : (plan l).wid 0 ^ 2 ≤ 2 * 2 ^ ae l (kk l) * KL l := by
  rw [plan_wid_zero hl]
  exact wk_sq_le hl

/-- **The root width is `O(d)`**: `w_root ≤ 3 · 2^{77} C_W1 d`. -/
theorem plan_wid_top_le : (plan l).wid (kk l + 1) ≤ CWroot * 2 ^ l := by
  rw [plan_wid_top hl]
  exact wroot_le hl

/-- Every width up to the root is `O(d)`. -/
theorem plan_wid_le_d {h : ℕ} (hh : h ≤ kk l + 1) : (plan l).wid h ≤ CWroot * 2 ^ l :=
  (plan_wid_mono (plan l) hh).trans (plan_wid_top_le hl)

/-- `Σ_{h ≤ k} wid h ≤ C_W2 d`. -/
theorem plan_sum_wid_le : ∑ h ∈ range (kk l + 1), (plan l).wid h ≤ CW2 * 2 ^ l := by
  calc ∑ h ∈ range (kk l + 1), (plan l).wid h
      = ∑ h ∈ range (kk l + 1), (fun j => ww l j) (kk l + 1 - 1 - h) := by
        refine sum_congr rfl fun h hh => ?_
        have hh' := mem_range.1 hh
        exact plan_wid' hl (by omega)
    _ = ∑ j ∈ range (kk l + 1), ww l j := sum_range_reflect (fun j => ww l j) (kk l + 1)
    _ ≤ CW2 * 2 ^ l := sum_ww_le hl

/-- **Eq. (208) in height form**: the phase widths consumed by all calls below the root,
`Σ_{h ≤ k} E_{k-h+1} wid h ≤ C_W2 d`. -/
theorem plan_sum_EE_wid_le :
    ∑ h ∈ range (kk l + 1), EE l (kk l - h + 1) * (plan l).wid h ≤ CW2 * 2 ^ l := by
  calc ∑ h ∈ range (kk l + 1), EE l (kk l - h + 1) * (plan l).wid h
      = ∑ h ∈ range (kk l + 1), (fun j => EE l (j + 1) * ww l j) (kk l + 1 - 1 - h) := by
        refine sum_congr rfl fun h hh => ?_
        have hh' := mem_range.1 hh
        show _ = EE l (kk l + 1 - 1 - h + 1) * ww l (kk l + 1 - 1 - h)
        rw [plan_wid' hl (j := kk l + 1 - 1 - h) (by omega),
          show kk l + 1 - 1 - h = kk l - h by omega]
    _ = ∑ j ∈ range (kk l + 1), EE l (j + 1) * ww l j :=
        sum_range_reflect (fun j => EE l (j + 1) * ww l j) (kk l + 1)
    _ ≤ CW2 * 2 ^ l := sum_EE_ww_le hl

/-- **All phase occurrences in height form**: the `3 H E` occurrences of width `wid h` at the
heights `h ≤ k` have total width at most `2 C_W2 d`. -/
theorem plan_sum_occ_le :
    ∑ h ∈ range (kk l + 1), 3 * Hn l h * EE l (kk l - h) * (plan l).wid h ≤
      2 * CW2 * 2 ^ l := by
  calc ∑ h ∈ range (kk l + 1), 3 * Hn l h * EE l (kk l - h) * (plan l).wid h
      = ∑ h ∈ range (kk l + 1),
          (fun j => 3 * HH l j * EE l j * ww l j) (kk l + 1 - 1 - h) := by
        refine sum_congr rfl fun h hh => ?_
        have hh' := mem_range.1 hh
        show _ = 3 * HH l (kk l + 1 - 1 - h) * EE l (kk l + 1 - 1 - h) * ww l (kk l + 1 - 1 - h)
        rw [plan_wid' hl (j := kk l + 1 - 1 - h) (by omega),
          plan_Hn' (j := kk l + 1 - 1 - h) (by omega), show kk l + 1 - 1 - h = kk l - h by omega]
    _ = ∑ j ∈ range (kk l + 1), 3 * HH l j * EE l j * ww l j :=
        sum_range_reflect (fun j => 3 * HH l j * EE l j * ww l j) (kk l + 1)
    _ ≤ 2 * CW2 * 2 ^ l := sum_occ_le hl

/-- **The routers below the root** have `k 2^k ≤ C_rt R_b` (`O(R_b)` switches and settings). -/
theorem plan_rt_le {h : ℕ} (hh : h < kk l) :
    ((plan l).sp h).rt.k * 2 ^ ((plan l).sp h).rt.k ≤ Crt * ((plan l).sp h).Rb := by
  rw [plan_rtk hl hh, plan_Rb hl hh]
  exact rt_le hl (by omega)

/-- **The root router** has `k 2^k ≤ 360 · 2^{77} R_b`. -/
theorem plan_rt_top_le :
    ((plan l).sp (kk l)).rt.k * 2 ^ ((plan l).sp (kk l)).rt.k ≤
      360 * 2 ^ 77 * ((plan l).sp (kk l)).Rb := by
  rw [plan_rtk_top hl, plan_Rb_top hl]
  exact rtRoot_le hl

/-- **The root router is `O(d)`**. -/
theorem plan_rt_top_le_d :
    ((plan l).sp (kk l)).rt.k * 2 ^ ((plan l).sp (kk l)).rt.k ≤
      360 * 2 ^ 77 * CWroot * 2 ^ l := by
  rw [plan_rtk_top hl]
  exact rtRoot_le_d hl

/-- **Decoders and routers in height form**: the group decoders (`M` indicators), entry decoders
(`q²` indicators) and routing networks (`k 2^k` switches) of the supplies below the top height,
each used by the `E_{k-h}` invocations at height `h + 1`, have total size at most `C_W5 d`. -/
theorem plan_sum_decoders_le :
    ∑ h ∈ range (kk l), EE l (kk l - h) *
        (((plan l).sp h).M + ((plan l).sp h).q ^ 2 +
          ((plan l).sp h).rt.k * 2 ^ ((plan l).sp h).rt.k) ≤ CW5 * 2 ^ l := by
  calc ∑ h ∈ range (kk l), EE l (kk l - h) *
        (((plan l).sp h).M + ((plan l).sp h).q ^ 2 +
          ((plan l).sp h).rt.k * 2 ^ ((plan l).sp h).rt.k)
      = ∑ h ∈ range (kk l), (fun j => EE l (j + 1) *
          (2 ^ ge l j + qq l j ^ 2 + (lev l j).rt.k * 2 ^ (lev l j).rt.k)) (kk l - 1 - h) := by
        refine sum_congr rfl fun h hh => ?_
        have hh' := mem_range.1 hh
        have hj : (kk l - 1 - h) + h + 1 = kk l := by omega
        show _ = EE l (kk l - 1 - h + 1) * (2 ^ ge l (kk l - 1 - h) + qq l (kk l - 1 - h) ^ 2 +
          (lev l (kk l - 1 - h)).rt.k * 2 ^ (lev l (kk l - 1 - h)).rt.k)
        rw [plan_rtk' hl hj, plan_q' hl hj, plan_M' hl hj,
          show kk l - 1 - h + 1 = kk l - h by omega]
    _ = ∑ j ∈ range (kk l), EE l (j + 1) *
          (2 ^ ge l j + qq l j ^ 2 + (lev l j).rt.k * 2 ^ (lev l j).rt.k) :=
        sum_range_reflect (fun j => EE l (j + 1) *
          (2 ^ ge l j + qq l j ^ 2 + (lev l j).rt.k * 2 ^ (lev l j).rt.k)) (kk l)
    _ ≤ CW5 * 2 ^ l := sum_decoders_le hl

end Estimates

end Graded.Level.Pub
