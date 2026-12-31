import GradedSynthesis.Bank.Routed
import GradedSynthesis.Bank.Fallback
import GradedSynthesis.Sec4.DepthBounds
import GradedSynthesis.Lookup.SelLeaf
import GradedSynthesis.Supply.PackedLayout

/-!
# Schedule banks, single-witness `BankBundle`, and `ScheduleBanks` (Section 7.2–7.3)

* Schedule exponents at depth `j < kk l`: `aExp`, `qSz`, `gExp`, `Mgrp`, `nTrDepth`, `Htr`, `hEv`,
  with the doubled terminal triple count `H_k = 2 s_k` and `hEv l j ≤ 2^{2 a_j + f_{j+1} + 2}`
  matching `Depth.group_gap_clog`.
* Single-witness `BankBundle M h` packaging `(Rb, Rb_pos, h_le_Rb, m, hm, rt, hrt)` so every depth
  has ONE chosen witness and downstream modules never fight dependent-width transports.
* Single chosen leaf split `(alK hl, ahK hl, wLeaf hl)` from `Round.lookup_split` (Section 7.1) with
  `6 s_k w_k² ≤ 252 z_k²`.
* Abstract `ScheduleBanks` interface shared across modules (instantiated by `defaultScheduleBanks`
  in `AreaBound` and by deterministic packed banks).
* Default bank choice `defaultBank` using `Bank.exists_routed_bank (1/1000)` above an enlarged
  absolute cutoff `U0` (where `A (2^{u/2})^{-γ} ≤ 1/u² ≤ 2/q_j`) and `Bank.fallback_bank` below
  `U0`.
-/

namespace Graded.Prop21

/-! ### Schedule exponents at depth `j` -/

/-- Entry-index bits `a_j = ⌈log₂(u_j²)⌉` at depth `j`. -/
def aExp (l j : ℕ) : ℕ := Nat.clog 2 (Depth.uu l j ^ 2)

/-- Entry grid side `q_j = 2^{a_j}` at depth `j`. -/
def qSz (l j : ℕ) : ℕ := 2 ^ aExp l j

/-- Group-index bits `g_j = 2 u_j - f_j - 2 a_j` at depth `j`. -/
def gExp (l j : ℕ) : ℕ := 2 * Depth.uu l j - Depth.ff (Depth.uu l j) - 2 * aExp l j

/-- Number of alternative groups `M_j = 2^{g_j}` at depth `j`. -/
def Mgrp (l j : ℕ) : ℕ := 2 ^ gExp l j

/-- Number of pending-state triples at depth `j`: `2 s_k` at the last internal level `j = k`
(load and erase per colour) and `s_j` at every higher depth `j < k`. -/
def nTrDepth (l j : ℕ) : ℕ :=
  if j = Depth.kk l then 2 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l))
  else 2 ^ Depth.ff (Depth.uu l j)

/-- Number of child triples packed at depth `j < k`: `H_{j+1} = 2 s_k` when `j + 1 = k`, and
`s_{j+1}` otherwise. -/
def Htr (l j : ℕ) : ℕ :=
  if j + 1 = Depth.kk l then 2 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l))
  else 2 ^ Depth.ff (Depth.uu l (j + 1))

/-- Number of stored-matrix events packed at depth `j < k`: `h_j = H_{j+1} (q_j² + 2 q_j)`. -/
def hEv (l j : ℕ) : ℕ := Htr l j * (qSz l j * qSz l j + (qSz l j + qSz l j))

lemma qSz_pos (l j : ℕ) : 0 < qSz l j := by
  unfold qSz; positivity

lemma uu_sq_le_qSz (l j : ℕ) : Depth.uu l j ^ 2 ≤ qSz l j :=
  Nat.le_pow_clog (by norm_num) _

lemma qSz_lt_two_mul_uu_sq {l j : ℕ} (hl : 4095 ≤ l) (hj : j ≤ Depth.kk l) :
    qSz l j < 2 * Depth.uu l j ^ 2 := by
  have hu : 36 ≤ Depth.uu l j := (Depth.ratios hl).le j hj
  have h1 : 1 < Depth.uu l j ^ 2 := by nlinarith
  have hpos : 0 < aExp l j := Nat.clog_pos (by norm_num) h1
  have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
  obtain ⟨m, hm⟩ : ∃ m, aExp l j = m + 1 := ⟨aExp l j - 1, by omega⟩
  unfold qSz
  rw [hm, pow_succ']
  have hm' : Nat.clog 2 (Depth.uu l j ^ 2) - 1 = m := by
    change aExp l j - 1 = m; omega
  rw [Nat.pred_eq_sub_one, hm'] at hlt
  omega

lemma one_div_uu_sq_le_two_div_qSz {l j : ℕ} (hl : 4095 ≤ l) (hj : j ≤ Depth.kk l) :
    1 / (Depth.uu l j : ℝ) ^ 2 ≤ 2 / (qSz l j : ℝ) := by
  have hu : 36 ≤ Depth.uu l j := (Depth.ratios hl).le j hj
  have hq : (qSz l j : ℝ) ≤ 2 * (Depth.uu l j : ℝ) ^ 2 := by
    exact_mod_cast (qSz_lt_two_mul_uu_sq hl hj).le
  have hq0 : (0 : ℝ) < qSz l j := by exact_mod_cast qSz_pos l j
  have hu0 : (0 : ℝ) < (Depth.uu l j : ℝ) ^ 2 := by
    have : (0 : ℝ) < Depth.uu l j := by exact_mod_cast (show 0 < Depth.uu l j by omega)
    positivity
  rw [div_le_div_iff₀ hu0 hq0]
  linarith

lemma Mgrp_pos (l j : ℕ) : 0 < Mgrp l j := by
  unfold Mgrp; positivity

lemma gExp_add_entry {l j : ℕ} (hl : 4095 ≤ l) (hj : j ≤ Depth.kk l) :
    gExp l j + 2 * aExp l j = 2 * Depth.uu l j - Depth.ff (Depth.uu l j) := by
  have hu : 36 ≤ Depth.uu l j := (Depth.ratios hl).le j hj
  have hfit := Depth.entry_bits_clog hu
  unfold gExp aExp
  omega

lemma gExp_add_entry_eq_hc_jc {l j : ℕ} (hl : 4095 ≤ l) (hj : j ≤ Depth.kk l) :
    gExp l j + 2 * aExp l j =
      Round.hcL l (Depth.kk l - j) + 2 * Round.jcL l (Depth.kk l - j) := by
  rw [gExp_add_entry hl hj]
  have hf : Depth.ff (Depth.uu l j) ≤ Depth.uu l j := Depth.ff_le ((Depth.ratios hl).le j hj)
  simp only [Round.hcL, Round.cbS, Round.jcL, Nat.sub_sub_self hj]
  omega

lemma gExp_add_ff_add_two_aExp {l j : ℕ} (hl : 4095 ≤ l) (hj : j ≤ Depth.kk l) :
    gExp l j + Depth.ff (Depth.uu l j) + 2 * aExp l j = 2 * Depth.uu l j := by
  have h1 := gExp_add_entry hl hj
  have h2 := Depth.ff_le ((Depth.ratios hl).le j hj)
  omega

lemma nTrDepth_pos (l j : ℕ) : 0 < nTrDepth l j := by
  unfold nTrDepth; split_ifs <;> positivity

lemma nTrDepth_kk (l : ℕ) :
    nTrDepth l (Depth.kk l) = 2 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l)) := by
  simp [nTrDepth]

lemma nTrDepth_of_lt {l j : ℕ} (hj : j < Depth.kk l) :
    nTrDepth l j = 2 ^ Depth.ff (Depth.uu l j) := by
  simp [nTrDepth, hj.ne]

lemma Htr_eq_nTrDepth_succ (l j : ℕ) : Htr l j = nTrDepth l (j + 1) := rfl

lemma Htr_pos (l j : ℕ) : 0 < Htr l j := nTrDepth_pos l (j + 1)

lemma Htr_le_two_pow (l j : ℕ) : Htr l j ≤ 2 * 2 ^ Depth.ff (Depth.uu l (j + 1)) := by
  unfold Htr
  split_ifs with h
  · rw [h]
  · exact Nat.le_mul_of_pos_left _ (by norm_num)

lemma hEv_eq_nEv (l j : ℕ) : hEv l j = Supply.nEv (qSz l j) (Htr l j) := rfl

lemma hEv_pos (l j : ℕ) : 0 < hEv l j := by
  have h1 := Htr_pos l j
  have h2 := qSz_pos l j
  unfold hEv
  positivity

/-- `h_j ≤ 2^{2 a_j + f_{j+1} + 2}`, matching `Depth.group_gap_clog` verbatim. -/
theorem hEv_le_pow {l j : ℕ} (hl : 4095 ≤ l) (hj : j ≤ Depth.kk l) :
    hEv l j ≤ 2 ^ (2 * aExp l j + Depth.ff (Depth.uu l (j + 1)) + 2) := by
  have hu : 36 ≤ Depth.uu l j := (Depth.ratios hl).le j hj
  have hq2 : 2 ≤ qSz l j := by
    have := uu_sq_le_qSz l j
    nlinarith
  have hquad : qSz l j * qSz l j + (qSz l j + qSz l j) ≤ 2 * (qSz l j * qSz l j) := by
    have : 2 * qSz l j ≤ qSz l j * qSz l j := Nat.mul_le_mul_right _ hq2
    omega
  have hqsq : qSz l j * qSz l j = 2 ^ (2 * aExp l j) := by
    unfold qSz
    rw [← pow_add, ← two_mul]
  calc hEv l j
      = Htr l j * (qSz l j * qSz l j + (qSz l j + qSz l j)) := rfl
    _ ≤ (2 * 2 ^ Depth.ff (Depth.uu l (j + 1))) * (2 * (qSz l j * qSz l j)) :=
        Nat.mul_le_mul (Htr_le_two_pow l j) hquad
    _ = (2 * 2 ^ Depth.ff (Depth.uu l (j + 1))) * (2 * 2 ^ (2 * aExp l j)) := by rw [hqsq]
    _ = 2 ^ (2 * aExp l j + Depth.ff (Depth.uu l (j + 1)) + 2) := by
        rw [pow_add, pow_add]; norm_num; ring

/-! ### Single-witness `BankBundle` -/

/-- One chosen bank and passing router for `M` groups and `h` events. -/
structure BankBundle (M h : ℕ) where
  Rb : ℕ
  Rb_pos : 0 < Rb
  h_le_Rb : h ≤ Rb
  m : Fin M → Fin h → Fin Rb × Fin Rb
  hm : Bank.IsBank m
  rt : Bank.Router Rb h
  hrt : Bank.BatchW.Tests m rt

/-- Build a `BankBundle` from `IsBank` and `BatchW.Tests` when `0 < M` and `0 < h`. -/
def BankBundle.ofBank {M h Rb : ℕ} (hM : 0 < M) (hh : 0 < h)
    (m : Fin M → Fin h → Fin Rb × Fin Rb) (hm : Bank.IsBank m)
    (rt : Bank.Router Rb h) (hrt : Bank.BatchW.Tests m rt) : BankBundle M h where
  Rb := Rb
  h_le_Rb := by
    have hcard := Fintype.card_le_of_injective _ (hm.left_inj ⟨0, hM⟩)
    simpa using hcard
  Rb_pos := by
    have hcard := Fintype.card_le_of_injective _ (hm.left_inj ⟨0, hM⟩)
    simp only [Fintype.card_fin] at hcard
    omega
  m := m
  hm := hm
  rt := rt
  hrt := hrt

/-! ### Terminal leaf split (`Round.lookup_split`, Section 7.1) -/

/-- Single chosen split witness at the last internal level `k` (Section 7.1). -/
noncomputable def leafSplit {l : ℕ} (hl : 4095 ≤ l) :
    { a : ℕ // a ≤ Round.MkExp l ∧
      2 ^ Round.MkExp l ≤ 2 * Round.KL l * 4 ^ a ∧
      (∀ a' < a, 2 * Round.KL l * 4 ^ a' < 2 ^ Round.MkExp l) ∧
      (2 ^ (Round.MkExp l - a)) ^ 2 ≤ 2 * 2 ^ Round.MkExp l * Round.KL l ∧
      (2 ^ a * Round.KL l) ^ 2 ≤ 2 * 2 ^ Round.MkExp l * Round.KL l } :=
  Classical.indefiniteDescription _
    (Round.lookup_split (Round.MkExp l) (Round.KL l) (Round.one_le_KL l) (Round.KL_le_Mk hl))

/-- Low-address bit count `a_low` at depth `k`. -/
noncomputable def alK {l : ℕ} (hl : 4095 ≤ l) : ℕ := (leafSplit hl).1

/-- High-address bit count `a_high = MkExp l - alK hl` at depth `k`. -/
noncomputable def ahK {l : ℕ} (hl : 4095 ≤ l) : ℕ := Round.MkExp l - alK hl

/-- Common lookup width `w_k = wd (ahK hl) (alK hl) (KL l)` at depth `k`. -/
noncomputable abbrev wLeaf {l : ℕ} (hl : 4095 ≤ l) : ℕ :=
  LeafCall.wd (ahK hl) (alK hl) (Round.KL l)

lemma alK_le_Mk {l : ℕ} (hl : 4095 ≤ l) : alK hl ≤ Round.MkExp l := (leafSplit hl).2.1

lemma ahK_add_alK {l : ℕ} (hl : 4095 ≤ l) : ahK hl + alK hl = Round.MkExp l :=
  Nat.sub_add_cancel (alK_le_Mk hl)

lemma wLeaf_pos {l : ℕ} (hl : 4095 ≤ l) : 0 < wLeaf hl :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

lemma wLeaf_sq_le {l : ℕ} (hl : 4095 ≤ l) :
    (wLeaf hl) ^ 2 ≤ 2 * 2 ^ Round.MkExp l * Round.KL l := by
  unfold wLeaf LeafCall.wd
  rcases le_total (2 ^ ahK hl) (2 ^ alK hl * Round.KL l) with h | h
  · rw [max_eq_right h]; exact (leafSplit hl).2.2.2.2.2
  · rw [max_eq_left h]; exact (leafSplit hl).2.2.2.2.1

lemma leaf_area_nat {l : ℕ} (hl : 4095 ≤ l) :
    6 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l)) * (wLeaf hl) ^ 2 ≤
      252 * (2 ^ Depth.zexp l (Depth.kk l)) ^ 2 := by
  have hf : Depth.ff (Depth.uu l (Depth.kk l)) + Round.MkExp l = 2 * Depth.uu l (Depth.kk l) := by
    have := Depth.ff_le (Round.uu_kk_ge hl)
    unfold Round.MkExp
    omega
  have hz : Depth.zexp l (Depth.kk l) = Depth.uu l (Depth.kk l) + Depth.bexp l := by
    rw [Depth.zexp_succ hl le_rfl, Depth.zexp_leaf]
  calc 6 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l)) * (wLeaf hl) ^ 2
      ≤ 6 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l)) * (2 * 2 ^ Round.MkExp l * Round.KL l) :=
        Nat.mul_le_mul_left _ (wLeaf_sq_le hl)
    _ = 12 * (2 ^ Depth.ff (Depth.uu l (Depth.kk l)) * 2 ^ Round.MkExp l) * Round.KL l := by ring
    _ = 12 * 2 ^ (2 * Depth.uu l (Depth.kk l)) * Round.KL l := by rw [← pow_add, hf]
    _ = 252 * (2 ^ Depth.uu l (Depth.kk l) * 2 ^ Depth.bexp l) ^ 2 := by
        rw [show (2 : ℕ) ^ (2 * Depth.uu l (Depth.kk l)) = (2 ^ Depth.uu l (Depth.kk l)) ^ 2 by
          rw [← pow_mul, mul_comm]]
        unfold Round.KL
        ring
    _ = 252 * (2 ^ Depth.zexp l (Depth.kk l)) ^ 2 := by rw [hz, pow_add]

theorem leaf_area_real {l : ℕ} (hl : 4095 ≤ l) :
    6 * ((2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l))) * (wLeaf hl : ℝ) ^ 2 ≤
      252 * ((2 : ℝ) ^ Depth.zexp l (Depth.kk l)) ^ 2 := by
  have h : ((6 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l)) * (wLeaf hl) ^ 2 : ℕ) : ℝ) ≤
      ((252 * (2 ^ Depth.zexp l (Depth.kk l)) ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.2 (leaf_area_nat hl)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-! ### Widths, coefficient area, and the shared `ScheduleBanks` interface -/

/-- A schedule of chosen `BankBundle` witnesses across all layouts `l ≥ 4095` and internal depths
`j < kk l`. -/
abbrev BankFamily : Type :=
  ∀ {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l), BankBundle (Mgrp l j) (hEv l j)

/-- Auxiliary width recursion indexed by `m = kk l - j` from the last internal level upwards. -/
noncomputable def wDepthAux (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) : ℕ → ℕ
  | 0 => wLeaf hl
  | m + 1 =>
    if hm : m < Depth.kk l then
      (bank hl (Depth.kk l - (m + 1)) (by omega)).Rb * wDepthAux bank hl m
    else
      wLeaf hl

/-- Pending-state width `w_j` at depth `j ≤ kk l`. -/
noncomputable def wDepth (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) : ℕ :=
  wDepthAux bank hl (Depth.kk l - j)

lemma wDepth_kk (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) :
    wDepth bank hl (Depth.kk l) = wLeaf hl := by
  simp [wDepth, wDepthAux]

lemma wDepth_step (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) {j : ℕ} (hj : j < Depth.kk l) :
    wDepth bank hl j = (bank hl j hj).Rb * wDepth bank hl (j + 1) := by
  have h1 : Depth.kk l - j = (Depth.kk l - (j + 1)) + 1 := by omega
  have h2 : Depth.kk l - (j + 1) < Depth.kk l := by omega
  have h3 : Depth.kk l - ((Depth.kk l - (j + 1)) + 1) = j := by omega
  have hRb : ∀ (j' : ℕ) (hj' : j' < Depth.kk l), j' = j →
      (bank hl j' hj').Rb = (bank hl j hj).Rb := by
    rintro j' hj' rfl; rfl
  unfold wDepth
  rw [h1]
  simp only [wDepthAux, dif_pos h2]
  rw [hRb _ _ h3]

lemma wDepth_pos (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) :
    0 < wDepth bank hl j := by
  unfold wDepth
  generalize Depth.kk l - j = m
  induction m with
  | zero => exact wLeaf_pos hl
  | succ m ih =>
    simp only [wDepthAux]
    split_ifs with hm
    · exact Nat.mul_pos (bank hl _ _).Rb_pos ih
    · exact wLeaf_pos hl

/-- Height-indexed triple count at height `1 ≤ H ≤ kk l + 1` (depth `kk l + 1 - H`). -/
def nTrH {l : ℕ} (_hl : 4095 ≤ l) (H : ℕ) : ℕ :=
  nTrDepth l (Depth.kk l + 1 - H)

lemma nTrH_one {l : ℕ} (hl : 4095 ≤ l) :
    nTrH hl 1 = 2 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l)) := by
  simp [nTrH, nTrDepth_kk]

lemma nTrH_succ {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l) :
    nTrH hl (H + 1) = 2 ^ Depth.ff (Depth.uu l (Depth.kk l - H)) := by
  have hsub : Depth.kk l + 1 - (H + 1) = Depth.kk l - H := by omega
  have hlt : Depth.kk l - H < Depth.kk l := by omega
  simp [nTrH, hsub, nTrDepth_of_lt hlt]

lemma nTrH_eq_Htr {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l) :
    nTrH hl H = Htr l (Depth.kk l - H) := by
  have hsub : Depth.kk l - H + 1 = Depth.kk l + 1 - H := by omega
  rw [Htr_eq_nTrDepth_succ, hsub]
  rfl

lemma nTrH_pos {l : ℕ} (hl : 4095 ≤ l) (H : ℕ) : 0 < nTrH hl H :=
  nTrDepth_pos l _

/-- Height-indexed pending-state width at height `1 ≤ H ≤ kk l + 1` (depth `kk l + 1 - H`). -/
noncomputable def wLevH (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) (H : ℕ) : ℕ :=
  wDepth bank hl (Depth.kk l + 1 - H)

lemma wLevH_one (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) :
    wLevH bank hl 1 = wLeaf hl := by
  simp [wLevH, wDepth_kk]

lemma wLevH_succ (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) {H : ℕ}
    (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l) :
    wLevH bank hl (H + 1) =
      (bank hl (Depth.kk l - H) (by omega)).Rb * wLevH bank hl H := by
  have h1 : Depth.kk l + 1 - (H + 1) = Depth.kk l - H := by omega
  have h2 : Depth.kk l - H + 1 = Depth.kk l + 1 - H := by omega
  unfold wLevH
  rw [h1, wDepth_step bank hl (by omega), h2]

lemma wLevH_pos (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) (H : ℕ) :
    0 < wLevH bank hl H :=
  wDepth_pos bank hl _

/-- Total coefficient area `3 * nTrDepth l j * w_j²` at depth `j`. -/
noncomputable def areaBits (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) : ℝ :=
  3 * (nTrDepth l j : ℝ) * (wDepth bank hl j : ℝ) ^ 2

lemma areaBits_nonneg (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) :
    0 ≤ areaBits bank hl j := by
  unfold areaBits; positivity

lemma areaBits_kk_le (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) :
    areaBits bank hl (Depth.kk l) ≤ 252 * ((2 : ℝ) ^ Depth.zexp l (Depth.kk l)) ^ 2 := by
  unfold areaBits
  rw [nTrDepth_kk, wDepth_kk]
  have h := leaf_area_real hl
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  linarith

/-- Shared interface bundling a schedule of routed banks with uniform ancilla, bank-size,
and Lemma 7.3 coefficient-area constants. -/
structure ScheduleBanks where
  bank : BankFamily
  C_anc : ℕ
  C_anc_pos : 0 < C_anc
  anc_le : ∀ {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l),
    Bank.BatchW.ancN (bank hl j hj).rt.k (bank hl j hj).Rb ≤ C_anc * (bank hl j hj).Rb
  C_rb : ℝ
  one_le_C_rb : 1 ≤ C_rb
  Rb_le : ∀ {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l),
    ((bank hl j hj).Rb : ℝ) ≤ C_rb * Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ))
  C_A : ℝ
  one_le_C_A : 1 ≤ C_A
  area_le : ∀ {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j ≤ Depth.kk l),
    areaBits bank hl j ≤ C_A * ((2 : ℝ) ^ Depth.zexp l j) ^ 2

/-! ### Default bank choice via `exists_routed_bank (1/1000)` and `fallback_bank` -/

private structure RoutedParams where
  Q0 : ℝ
  γ : ℝ
  A : ℝ
  C : ℕ
  hγ : 0 < γ
  hA : 0 < A
  exists_bank : ∀ M h : ℕ, 0 < M → 0 < h →
    Q0 ≤ Real.sqrt ((M : ℝ) * h) →
    (h : ℝ) ≤ Real.sqrt ((M : ℝ) * h) ^ (1 - (1 / 1000 : ℝ)) →
    ∃ (R : ℕ) (m : Fin M → Fin h → Fin R × Fin R) (rt : Bank.Router R h),
      Real.sqrt ((M : ℝ) * h) ≤ R ∧
      (R : ℝ) ≤ (1 + A * Real.sqrt ((M : ℝ) * h) ^ (-γ)) * Real.sqrt ((M : ℝ) * h) ∧
      Bank.IsBank m ∧ Bank.BatchW.Tests m rt ∧ Bank.BatchW.ancN rt.k R ≤ C * R

private lemma nonempty_routedParams : Nonempty RoutedParams := by
  obtain ⟨Q0, γ, A, C, hγ, hA, h⟩ :=
    Bank.exists_routed_bank (1 / 1000 : ℝ) (by norm_num) (by norm_num)
  exact ⟨⟨Q0, γ, A, C, hγ, hA, h⟩⟩

private noncomputable def RP : RoutedParams := Classical.choice nonempty_routedParams

/-- Enlarged absolute cutoff `U0` so that for every `u ≥ U0`:
`65536 ≤ u`, `RP.Q0 ≤ 2^{u/2}`, and `RP.A (2^{u/2})^{-γ} ≤ 1 / u²`. -/
noncomputable def U0 : ℕ :=
  max 65536
    (max (2 * Nat.ceil RP.Q0) (Nat.ceil (6 * RP.A / (RP.γ * Real.log 2 / 4) ^ 3) + 2))

lemma U0_ge_65536 : 65536 ≤ U0 := le_max_left _ _

lemma Q0_le_pow_half {u : ℕ} (hu : U0 ≤ u) : RP.Q0 ≤ (2 : ℝ) ^ (u / 2) := by
  have h1 : 2 * Nat.ceil RP.Q0 ≤ u :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hu
  have h2 : Nat.ceil RP.Q0 ≤ u / 2 := by omega
  have h3 : u / 2 ≤ 2 ^ (u / 2) := Nat.lt_two_pow_self.le
  calc RP.Q0 ≤ (Nat.ceil RP.Q0 : ℝ) := Nat.le_ceil _
    _ ≤ ((u / 2 : ℕ) : ℝ) := by exact_mod_cast h2
    _ ≤ ((2 ^ (u / 2) : ℕ) : ℝ) := by exact_mod_cast h3
    _ = (2 : ℝ) ^ (u / 2) := by push_cast; rfl

lemma A_mul_rpow_le_inv_sq {u : ℕ} (hu : U0 ≤ u) :
    RP.A * ((2 : ℝ) ^ (u / 2)) ^ (-RP.γ) ≤ 1 / (u : ℝ) ^ 2 := by
  set c : ℝ := RP.γ * Real.log 2 / 4 with hc_def
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ : 0 < RP.γ := RP.hγ
  have hc : 0 < c := by rw [hc_def]; positivity
  have hu_ceil : Nat.ceil (6 * RP.A / c ^ 3) + 2 ≤ u :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hu
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hu_real : 6 * RP.A / c ^ 3 ≤ (u : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (6 * RP.A / c ^ 3) ≤ u by omega))
  have h1 : 6 * RP.A ≤ (u : ℝ) * c ^ 3 := (div_le_iff₀ (by positivity)).1 hu_real
  have h2 : 6 * RP.A * (u : ℝ) ^ 2 ≤ (u : ℝ) * c ^ 3 * (u : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have hA_le : RP.A * (u : ℝ) ^ 2 ≤ (c * (u : ℝ)) ^ 3 / 6 := by
    linarith [show (c * (u : ℝ)) ^ 3 = (u : ℝ) * c ^ 3 * (u : ℝ) ^ 2 by ring]
  have hexp1 : (c * (u : ℝ)) ^ 3 / 6 ≤ Real.exp (c * (u : ℝ)) := by
    have h := Real.pow_div_factorial_le_exp (c * (u : ℝ)) (by positivity) 3
    norm_num [Nat.factorial] at h
    exact h
  have h4 : (u : ℝ) ≤ 4 * ((u / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show u ≤ 4 * (u / 2) by omega)
  have hcu : c * (u : ℝ) ≤ Real.log ((2 : ℝ) ^ (u / 2)) * RP.γ := by
    rw [Real.log_pow, hc_def]
    have hprod : 0 ≤ RP.γ * Real.log 2 := by positivity
    calc RP.γ * Real.log 2 / 4 * (u : ℝ)
        = (RP.γ * Real.log 2) * ((u : ℝ) / 4) := by ring
      _ ≤ (RP.γ * Real.log 2) * ((u / 2 : ℕ) : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hprod; linarith
      _ = ((u / 2 : ℕ) : ℝ) * Real.log 2 * RP.γ := by ring
  have hexp2 : Real.exp (c * (u : ℝ)) ≤ ((2 : ℝ) ^ (u / 2)) ^ RP.γ := by
    rw [Real.rpow_def_of_pos (by positivity)]
    exact Real.exp_le_exp.2 hcu
  have hmain : RP.A * (u : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (u / 2)) ^ RP.γ :=
    hA_le.trans (hexp1.trans hexp2)
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma pow_half_le_Q {l j : ℕ} (hl : 4095 ≤ l) (hj : j < Depth.kk l)
    (hu : 65536 ≤ Depth.uu l j) :
    (2 : ℝ) ^ (Depth.uu l j / 2) ≤ Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ)) := by
  have hv := (Depth.ratios hl).hi j hj
  have hgap := (Depth.group_gap_clog hu hv).1
  have hle : 2 * (Depth.uu l j / 2) ≤ gExp l j := by
    unfold gExp aExp; omega
  have h1 : 1 ≤ (hEv l j : ℝ) := by exact_mod_cast hEv_pos l j
  have hsq : ((2 : ℝ) ^ (Depth.uu l j / 2)) ^ 2 ≤ (Mgrp l j : ℝ) * (hEv l j : ℝ) := by
    calc ((2 : ℝ) ^ (Depth.uu l j / 2)) ^ 2
        = (2 : ℝ) ^ (2 * (Depth.uu l j / 2)) := by rw [← pow_mul, mul_comm]
      _ ≤ (2 : ℝ) ^ gExp l j := pow_le_pow_right₀ (by norm_num) hle
      _ = (Mgrp l j : ℝ) := by unfold Mgrp; push_cast; rfl
      _ ≤ (Mgrp l j : ℝ) * (hEv l j : ℝ) := le_mul_of_one_le_right (by positivity) h1
  exact Real.le_sqrt_of_sq_le hsq

lemma hEv_le_Q_rpow {l j : ℕ} (hl : 4095 ≤ l) (hj : j < Depth.kk l)
    (hu : 65536 ≤ Depth.uu l j) :
    (hEv l j : ℝ) ≤ Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ)) ^ (1 - (1 / 1000 : ℝ)) := by
  have hv := (Depth.ratios hl).hi j hj
  have hgap := (Depth.group_gap_clog hu hv).2
  have hnat : (hEv l j) ^ 1001 ≤ (Mgrp l j) ^ 999 := by
    calc (hEv l j) ^ 1001
        ≤ (2 ^ (2 * aExp l j + Depth.ff (Depth.uu l (j + 1)) + 2)) ^ 1001 :=
          Nat.pow_le_pow_left (hEv_le_pow hl hj.le) 1001
      _ = 2 ^ (1001 * (2 * aExp l j + Depth.ff (Depth.uu l (j + 1)) + 2)) := by
          rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (999 * gExp l j) := by
          apply Nat.pow_le_pow_right (by norm_num)
          unfold gExp aExp
          exact hgap
      _ = (Mgrp l j) ^ 999 := by unfold Mgrp; rw [← pow_mul, mul_comm]
  have hreal : (hEv l j : ℝ) ^ 1001 ≤ (Mgrp l j : ℝ) ^ 999 := by exact_mod_cast hnat
  have hpow2000 : (hEv l j : ℝ) ^ 2000 ≤
      (Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ)) ^ (1 - (1 / 1000 : ℝ))) ^ 2000 := by
    have hrhs : (Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ)) ^ (1 - (1 / 1000 : ℝ))) ^ 2000 =
        ((Mgrp l j : ℝ) * (hEv l j : ℝ)) ^ 999 := by
      rw [← Real.rpow_natCast _ 2000, ← Real.rpow_mul (Real.sqrt_nonneg _),
        show (1 - (1 / 1000 : ℝ)) * (2000 : ℕ) = (1998 : ℕ) by norm_num,
        Real.rpow_natCast, show (1998 : ℕ) = 2 * 999 by norm_num, pow_mul,
        Real.sq_sqrt (by positivity)]
    rw [hrhs, mul_pow, show (2000 : ℕ) = 1001 + 999 by norm_num, pow_add]
    exact mul_le_mul_of_nonneg_right hreal (pow_nonneg (Nat.cast_nonneg _) 999)
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _)
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (by decide : (2000 : ℕ) ≠ 0)).1 hpow2000

private noncomputable def routedBundle {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : U0 ≤ Depth.uu l j) :
    { b : BankBundle (Mgrp l j) (hEv l j) //
      (b.Rb : ℝ) ≤ (1 + 2 / (qSz l j : ℝ)) * Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ)) ∧
      Bank.BatchW.ancN b.rt.k b.Rb ≤ RP.C * b.Rb } := by
  have hu6 : 65536 ≤ Depth.uu l j := U0_ge_65536.trans hu
  have hpowQ := pow_half_le_Q hl hj hu6
  have hQ0 : RP.Q0 ≤ Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ)) :=
    (Q0_le_pow_half hu).trans hpowQ
  have hhQ := hEv_le_Q_rpow hl hj hu6
  have hex : ∃ b : BankBundle (Mgrp l j) (hEv l j),
      (b.Rb : ℝ) ≤ (1 + 2 / (qSz l j : ℝ)) * Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ)) ∧
      Bank.BatchW.ancN b.rt.k b.Rb ≤ RP.C * b.Rb := by
    obtain ⟨R, m, rt, -, hR, hm, hrt, hanc⟩ :=
      RP.exists_bank (Mgrp l j) (hEv l j) (Mgrp_pos l j) (hEv_pos l j) hQ0 hhQ
    refine ⟨BankBundle.ofBank (Mgrp_pos l j) (hEv_pos l j) m hm rt hrt, ?_, hanc⟩
    have hrpow : Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ)) ^ (-RP.γ) ≤
        ((2 : ℝ) ^ (Depth.uu l j / 2)) ^ (-RP.γ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hpowQ (by linarith [RP.hγ])
    have hcoeff : RP.A * Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ)) ^ (-RP.γ) ≤
        2 / (qSz l j : ℝ) := by
      calc RP.A * Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ)) ^ (-RP.γ)
          ≤ RP.A * ((2 : ℝ) ^ (Depth.uu l j / 2)) ^ (-RP.γ) :=
            mul_le_mul_of_nonneg_left hrpow RP.hA.le
        _ ≤ 1 / (Depth.uu l j : ℝ) ^ 2 := A_mul_rpow_le_inv_sq hu
        _ ≤ 2 / (qSz l j : ℝ) := one_div_uu_sq_le_two_div_qSz hl hj.le
    exact hR.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  exact Classical.indefiniteDescription _ hex

private def fallbackS (l j : ℕ) : ℕ := 2 ^ ((gExp l j + 1) / 2)

private lemma Mgrp_le_fallbackS_sq (l j : ℕ) : Mgrp l j ≤ fallbackS l j * fallbackS l j := by
  unfold Mgrp fallbackS
  rw [← pow_add, ← two_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

private def fallbackBundle (l j : ℕ) : BankBundle (Mgrp l j) (hEv l j) :=
  BankBundle.ofBank (Mgrp_pos l j) (hEv_pos l j)
    (Bank.binBank (Mgrp l j) (hEv l j) (fallbackS l j) (Mgrp_le_fallbackS_sq l j))
    (Bank.binBank_isBank _ _ _ _)
    (Bank.binRouter (fallbackS l j * hEv l j) (hEv l j) (hEv_pos l j))
    (Bank.binRouter_tests _ _ _ _ _)

/-- Default bank choice at every layout `l ≥ 4095` and depth `j < kk l`:
routed bank above `U0`, explicit fallback bank below `U0`. -/
noncomputable def defaultBank : BankFamily := fun {l} hl j hj =>
  if hu : U0 ≤ Depth.uu l j then (routedBundle hl j hj hu).1 else fallbackBundle l j

/-- Fallback bank-size factor `F0 = 2^{3 U0 + 2}` for depths with `u_j < U0`. -/
noncomputable def F0 : ℝ := (2 : ℝ) ^ (3 * U0 + 2)

/-- Fallback ancilla constant `C_fb = 20 U0 + 20` for depths with `u_j < U0`. -/
noncomputable def C_fb : ℕ := 20 * U0 + 20

/-- Uniform ancilla constant for `defaultBank`. -/
noncomputable def C_anc_default : ℕ := max (max RP.C C_fb) 1

/-- Uniform bank-size constant for `defaultBank`. -/
noncomputable def C_rb_default : ℝ := max 3 F0

lemma one_le_F0 : 1 ≤ F0 := one_le_pow₀ (by norm_num)

lemma C_anc_default_pos : 0 < C_anc_default := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)

lemma one_le_C_rb_default : 1 ≤ C_rb_default := le_trans (by norm_num) (le_max_left _ _)

private lemma hEv_le_of_uu_lt {l j : ℕ} (hl : 4095 ≤ l) (hj : j < Depth.kk l)
    (hu : Depth.uu l j < U0) : hEv l j ≤ 2 ^ (5 * U0 + 2) := by
  have h1 := hEv_le_pow hl hj.le
  have ha : 2 * aExp l j ≤ 2 * Depth.uu l j := by
    have := Depth.entry_bits_clog ((Depth.ratios hl).le j hj.le)
    unfold aExp; omega
  have hv1 := (Depth.ratios hl).hi j hj
  have hv2 : Depth.ff (Depth.uu l (j + 1)) ≤ Depth.uu l (j + 1) :=
    Depth.ff_le ((Depth.ratios hl).le (j + 1) hj)
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma defaultBank_routed_Rb {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : U0 ≤ Depth.uu l j) :
    ((defaultBank hl j hj).Rb : ℝ) ≤
      (1 + 2 / (qSz l j : ℝ)) * Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ)) := by
  simp only [defaultBank, dif_pos hu]
  exact (routedBundle hl j hj hu).2.1

lemma defaultBank_fallback_Rb {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : Depth.uu l j < U0) :
    ((defaultBank hl j hj).Rb : ℝ) ≤ F0 * Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ)) := by
  simp only [defaultBank, dif_neg (not_le.2 hu), fallbackBundle, BankBundle.ofBank]
  have hs_sq : fallbackS l j * fallbackS l j ≤ 2 * Mgrp l j := by
    unfold fallbackS Mgrp
    rw [← pow_add, ← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hh : hEv l j ≤ 2 ^ (5 * U0 + 2) := hEv_le_of_uu_lt hl hj hu
  have h2h : 2 * hEv l j ≤ (2 ^ (3 * U0 + 2)) ^ 2 := by
    calc 2 * hEv l j ≤ 2 * 2 ^ (5 * U0 + 2) := Nat.mul_le_mul_left 2 hh
      _ = 2 ^ (5 * U0 + 3) := by
          rw [show 5 * U0 + 3 = (5 * U0 + 2) + 1 by omega]
          exact (pow_succ' 2 (5 * U0 + 2)).symm
      _ ≤ 2 ^ (2 * (3 * U0 + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ (3 * U0 + 2)) ^ 2 := by rw [← pow_mul, mul_comm]
  have hsq_nat : (fallbackS l j * hEv l j) ^ 2 ≤ (2 ^ (3 * U0 + 2)) ^ 2 * (Mgrp l j * hEv l j) := by
    calc (fallbackS l j * hEv l j) ^ 2
        = (fallbackS l j * fallbackS l j) * (hEv l j * hEv l j) := by ring
      _ ≤ (2 * Mgrp l j) * (hEv l j * hEv l j) := Nat.mul_le_mul_right _ hs_sq
      _ = (2 * hEv l j) * (Mgrp l j * hEv l j) := by ring
      _ ≤ (2 ^ (3 * U0 + 2)) ^ 2 * (Mgrp l j * hEv l j) := Nat.mul_le_mul_right _ h2h
  have hsq_real : ((fallbackS l j * hEv l j : ℕ) : ℝ) ^ 2 ≤
      (F0 * Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Nat.cast_mul]
    unfold F0
    have h : (((fallbackS l j * hEv l j) ^ 2 : ℕ) : ℝ) ≤
        (((2 ^ (3 * U0 + 2)) ^ 2 * (Mgrp l j * hEv l j) : ℕ) : ℝ) :=
      Nat.cast_le.2 hsq_nat
    push_cast at h
    exact h
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _)
    (mul_nonneg (zero_le_one.trans one_le_F0) (Real.sqrt_nonneg _)) two_ne_zero).1 hsq_real

theorem defaultBank_Rb_le {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l) :
    ((defaultBank hl j hj).Rb : ℝ) ≤
      C_rb_default * Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ)) := by
  by_cases hu : U0 ≤ Depth.uu l j
  · refine (defaultBank_routed_Rb hl j hj hu).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have hq1 : (1 : ℝ) ≤ qSz l j := by exact_mod_cast qSz_pos l j
    have hdiv : (2 : ℝ) / (qSz l j : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h3 : (3 : ℝ) ≤ C_rb_default := le_max_left _ _
    linarith
  · exact (defaultBank_fallback_Rb hl j hj (lt_of_not_ge hu)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

theorem defaultBank_anc_le {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l) :
    Bank.BatchW.ancN (defaultBank hl j hj).rt.k (defaultBank hl j hj).Rb ≤
      C_anc_default * (defaultBank hl j hj).Rb := by
  by_cases hu : U0 ≤ Depth.uu l j
  · have hdef : defaultBank hl j hj = (routedBundle hl j hj hu).1 := by
      simp only [defaultBank, dif_pos hu]
    rw [hdef]
    unfold C_anc_default
    exact (routedBundle hl j hj hu).2.2.trans
      (Nat.mul_le_mul_right _ (le_trans (le_max_left _ _) (le_max_left _ _)))
  · have hlt : Depth.uu l j < U0 := lt_of_not_ge hu
    have hdef : defaultBank hl j hj = fallbackBundle l j := by
      simp only [defaultBank, dif_neg hu]
    rw [hdef]
    simp only [fallbackBundle, BankBundle.ofBank]
    have hfb := (Bank.fallback_bank (Mgrp l j) (hEv l j) (fallbackS l j)
      (Mgrp_le_fallbackS_sq l j) (hEv_pos l j)).2.2.2
    have hh : hEv l j ≤ 2 ^ (5 * U0 + 2) := hEv_le_of_uu_lt hl hj hlt
    have hk : (Bank.binRouter (fallbackS l j * hEv l j) (hEv l j) (hEv_pos l j)).k ≤ 5 * U0 + 3 := by
      show Nat.log 2 (hEv l j) + 1 ≤ 5 * U0 + 3
      have hlog : Nat.log 2 (hEv l j) ≤ 5 * U0 + 2 := by
        calc Nat.log 2 (hEv l j) ≤ Nat.log 2 (2 ^ (5 * U0 + 2)) := Nat.log_mono_right hh
          _ = 5 * U0 + 2 := Nat.log_pow (by norm_num) _
      omega
    have hRb_ge : hEv l j ≤ fallbackS l j * hEv l j :=
      Nat.le_mul_of_pos_left _ (by unfold fallbackS; positivity)
    set R := fallbackS l j * hEv l j
    have hstep : 2 * hEv l j + 2 * ((Bank.binRouter R (hEv l j) (hEv_pos l j)).k * (2 * hEv l j) +
        3 * R) ≤ C_fb * R := by
      have hm1 : (Bank.binRouter R (hEv l j) (hEv_pos l j)).k * (2 * hEv l j) ≤
          (5 * U0 + 3) * (2 * R) :=
        Nat.mul_le_mul hk (Nat.mul_le_mul_left 2 hRb_ge)
      unfold C_fb
      nlinarith
    unfold C_anc_default
    exact (hfb.trans hstep).trans
      (Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) (le_max_left _ _)))

end Graded.Prop21
