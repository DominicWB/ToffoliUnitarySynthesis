import GradedSynthesis.Gen.InvLayNum

/-!
# A crude bound of the sizes of an invocation (Theorem 2.2)

For the layout `l ≥ 4095` (`d = 2^l`) and an invocation at height `h + 1 ≤ k + 1` with label
widths `Lr`, `Lc`, `Li`, every number used by the offsets and the rank functions of its wires
(`IWN.sz` of its sizes `IWN.of (plan l) h Lr Lc Li (ScX …)`, `Gen/InvLay.lean`) is at most
`2^18 C_root² 2^{7 l} 2^{Lr + Lc + Li}`, with `C_root` the constant of the widths (Lemma 7.3):

* `wdB l = C_root d`, the bound of the widths up to the root; `pl_w`, `pl_Rbw`, `pl_Rb`, `pl_Hw`,
  `pl_HnEw`, `pl_MR5`, `pl_nA`, `pl_CWD`, `pl_rS`, `pl_Sw`, `pl_Lin`, `pl_TsPc`, `pl_hc`: the
  numbers of the plan at a height `h ≤ k` against `wdB l` and `d`;
* `card_ScN_le`: the registers of an invocation besides the scratch of its child calls
  (Section 8) are at most `2^7 (wdB l)² 2^{Lr + Lc + Lch}`;
* `card_ScX_bnd`: the scratch of a call at height `h ≤ k + 1` with `L` internal label bits is at
  most `(h + 1) 2^16 (wdB l)² d³ 2^{Lr + Lc + L + labGro l h}`, with `labGro l h ≤ l + 1`;
* **`iwn_sz_le`**: `sz ≤ 2^18 C_root² 2^{7 l} 2^{Lr + Lc + Li}`; **`iwn_sz_lt`**: `sz < 2^Z` for
  `Z ≥ zIW l (Lr + Lc + Li) = 2 size(C_root) + 7 l + Lr + Lc + Li + 19`, linear in
  `l + Lr + Lc + Li`;
* **`scCardC_cost_le'`**, **`iwnC_cost_le'`**: the costs of the counted scratch wires and of the
  counted sizes of `Gen/InvLayNum.lean` for every `Z ≥ Zpl` with `Z ≥ zIW l (Lr + Lc + Li + l + 1)`.
-/

namespace Graded

namespace Gen

namespace IL

open Exec Graded.Level Graded.Level.Pub Graded.Round Graded.Prog Graded.Supply Graded.Bank

/-! ### The numbers of the plan -/

/-- **The width bound** `C_root d` at the layout `l` (Lemma 7.3). -/
noncomputable def wdB (l : ℕ) : ℕ := CWroot * 2 ^ l

section Plan

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- The constant of the widths is positive. -/
lemma one_le_CWroot : 1 ≤ CWroot := by
  have h1 := one_le_wid (plan l) 0
  have h2 := plan_wid_le_d hl (h := 0) (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos CWroot with h | h
  · rw [h, zero_mul] at h2; omega
  · exact h

/-- `d ≤ wdB l`. -/
lemma two_pow_le_wdB : 2 ^ l ≤ wdB l := Nat.le_mul_of_pos_left _ (one_le_CWroot hl)

/-- `1 ≤ wdB l`. -/
lemma one_le_wdB : 1 ≤ wdB l := Nat.one_le_two_pow.trans (two_pow_le_wdB hl)

/-- `70 n³ ≤ d` (`n = l + 1`). -/
lemma cube_le_pow2 : 70 * (l + 1) ^ 3 ≤ 2 ^ l := by
  have h1 := Algo.pow5_le hl
  have h2 : 70 ≤ (l + 1) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 9 ≤ l + 1 by omega) 2)
  calc 70 * (l + 1) ^ 3 ≤ (l + 1) ^ 2 * (l + 1) ^ 3 := Nat.mul_le_mul_right _ h2
    _ = (l + 1) ^ 5 := by ring
    _ ≤ 2 ^ l := h1

/-- `20087 n^{11} ≤ 2^{15} d³`. -/
lemma pow11_le_pow2 : 20087 * (l + 1) ^ 11 ≤ 2 ^ 15 * (2 ^ l) ^ 3 := by
  have h1 := Algo.pow5_le hl
  have h2 : (l + 1) ^ 11 ≤ ((l + 1) ^ 5) ^ 3 := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : ((l + 1) ^ 5) ^ 3 ≤ (2 ^ l) ^ 3 := Nat.pow_le_pow_left h1 3
  have h5 : (20087 : ℕ) ≤ 2 ^ 15 := by norm_num
  exact Nat.mul_le_mul h5 (h2.trans h3)

/-- **The widths up to the root are at most `wdB l = C_root d`** (Lemma 7.3). -/
lemma wid_le_wdB {h : ℕ} (hh : h ≤ Depth.kk l + 1) : (plan l).wid h ≤ wdB l :=
  plan_wid_le_d hl hh

variable {h : ℕ} (hh : h ≤ Depth.kk l)
include hh

/-- The width of the child phase states. -/
lemma pl_w : (PlN.of (plan l) h).w ≤ wdB l := wid_le_wdB hl (by omega)

/-- The width of the phase state of the invocation, `R_b w`. -/
lemma pl_Rbw : (PlN.of (plan l) h).Rb * (PlN.of (plan l) h).w ≤ wdB l :=
  wid_le_wdB hl (h := h + 1) (by omega)

/-- The bank side. -/
lemma pl_Rb : (PlN.of (plan l) h).Rb ≤ wdB l :=
  (Rb_le_wid_succ (plan l) h).trans (wid_le_wdB hl (by omega))

/-- The triples times the width, `H w ≤ w'`. -/
lemma pl_Hw : (PlN.of (plan l) h).H * (PlN.of (plan l) h).w ≤ wdB l :=
  (Hn_mul_wid_le (plan l) h).trans (wid_le_wdB hl (by omega))

/-- The events of the bank times the width, `H (q² + 2q) w ≤ w'`. -/
lemma pl_HnEw :
    (PlN.of (plan l) h).H * (PlN.of (plan l) h).nE * (PlN.of (plan l) h).w ≤ wdB l :=
  (nEv_mul_wid_le (plan l) h).trans (wid_le_wdB hl (by omega))

omit hl hh in
/-- The group indicators and the entry registers of the supply: `M + 3q² + 2q ≤ 6 · 2^{g + k}`.
-/
lemma pl_MR5 : (PlN.of (plan l) h).M + (PlN.of (plan l) h).nR5 ≤
    6 * 2 ^ ((PlN.of (plan l) h).g + (PlN.of (plan l) h).k) := by
  have e1 := two_pow_gI (plan l) h
  have e2 := two_pow_kI (plan l) h
  have hq := one_le_q (plan l) h
  have hq2 : ((plan l).sp h).q ≤ ((plan l).sp h).q * ((plan l).sp h).q :=
    Nat.le_mul_of_pos_left _ hq
  have p1 : 2 ^ (plan l).gI h ≤ 2 ^ ((plan l).gI h + (plan l).kI h) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have p2 : 2 ^ (plan l).kI h ≤ 2 ^ ((plan l).gI h + (plan l).kI h) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  show ((plan l).sp h).M + (((plan l).sp h).q * ((plan l).sp h).q + (((plan l).sp h).q +
    (((plan l).sp h).q + (((plan l).sp h).q * ((plan l).sp h).q +
      ((plan l).sp h).q * ((plan l).sp h).q)))) ≤ 6 * 2 ^ ((plan l).gI h + (plan l).kI h)
  linarith

/-- **The routing ancillas** (Section 7.3): `N_a ≤ 10 W + 32 W²`, `W = wdB l`. -/
lemma pl_nA : (PlN.of (plan l) h).nA ≤ 10 * wdB l + 32 * wdB l ^ 2 := by
  have h1 := two_pow_rtk_le hl h
  have hR := pl_Rb hl hh
  have hW1 := one_le_wdB hl
  show BatchW.ancN ((plan l).sp h).rt.k ((plan l).sp h).Rb ≤ _
  have hR' : ((plan l).sp h).Rb ≤ wdB l := hR
  have hk : ((plan l).sp h).rt.k < 2 ^ ((plan l).sp h).rt.k := Nat.lt_two_pow_self
  have h2 : 2 ^ ((plan l).sp h).rt.k ≤ 4 * wdB l := by omega
  have h3 : ((plan l).sp h).rt.k * 2 ^ ((plan l).sp h).rt.k ≤ (4 * wdB l) * (4 * wdB l) :=
    Nat.mul_le_mul (by omega) h2
  unfold BatchW.ancN
  nlinarith

/-- The child work and data wires: `O(n²) ≤ d`. -/
lemma pl_CWD : (PlN.of (plan l) h).nCW + (PlN.of (plan l) h).nCD ≤ 2 ^ l := by
  have h1 := card_CXh_le hl (h := h) (by omega)
  have e : Fintype.card (CXh l h) = Fintype.card (CWt l h) + Fintype.card (CDt l h) :=
    Fintype.card_sum
  show Rk.card (CWt l h) + Rk.card (CDt l h) ≤ _
  rw [Rk.card_eq_fintypeCard, Rk.card_eq_fintypeCard]
  have h2 := cube_le_pow2 hl
  have h3 : (l + 1) ^ 2 ≤ (l + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

/-- The seed bits of the basis words (Lemma 5.2): at most `d`. -/
lemma pl_rS : (PlN.of (plan l) h).nrS ≤ 2 ^ l := by
  have h1 := rS_le_cube hl h hh
  have h2 := cube_le_pow2 hl
  exact h1.trans (by omega)

/-- The scratch of the basis words (Lemma 5.2): at most `d`. -/
lemma pl_Sw : (PlN.of (plan l) h).nSw ≤ 2 ^ l := by
  have h1 := card_SwT_le hl hh
  have h2 := cube_le_pow2 hl
  have h3 : (l + 1) ^ 2 ≤ (l + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  show Rk.card (SwT l h) ≤ _
  rw [Rk.card_eq_fintypeCard]
  omega

/-- The inner label of the invocation: `g + k + 1 ≤ l + 1` (`labGro_le`). -/
lemma pl_Lin : (PlN.of (plan l) h).g + (PlN.of (plan l) h).k + 1 ≤ l + 1 := by
  have h1 := labGro_le hl (h := h + 1) (by omega)
  have e := labGro_succ l h
  have hd : dLab (plan l) h = (PlN.of (plan l) h).g + (PlN.of (plan l) h).k + 1 := rfl
  omega

/-- The timestamp ancillas and the shared registers of the colour slots: at most `3d`. -/
lemma pl_TsPc : (PlN.of (plan l) h).nTs + (PlN.of (plan l) h).nPc ≤ 3 * 2 ^ l := by
  have h1 := pl_CWD hl hh
  have h2 := cube_le_pow2 hl
  have h3 := hcL_le hl h
  have h4 := jcL_le hl h
  have h5 : l + 1 ≤ (l + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  show (hcL l h + (3 + ((hcL l h + jcL l h) + Rk.card (CWt l h))) + 2) +
    (2 + (29 + ((1 + 2 * hcL l h) + (1 + (3 + ((hcL l h + jcL l h) + Rk.card (CWt l h))))))) ≤ _
  have h6 : Rk.card (CWt l h) ≤ 2 ^ l := le_trans (Nat.le_add_right _ _) h1
  omega

omit hh in
/-- The colours of a node: `2^{hcL} ≤ 2^9 d`. -/
lemma pl_hc : 2 ^ (PlN.of (plan l) h).hc ≤ 2 ^ 9 * 2 ^ l := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by have := hcL_le hl h; show hcL l h ≤ _; omega)

end Plan


section Scratch

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- **The registers of an invocation at height `h + 1` besides the child scratch** (Section 8):
at most `2^7 W² 2^{Lr + Lc + Lch}`, `W = C_root d`. -/
lemma card_ScN_le {h : ℕ} (hh : h ≤ Depth.kk l) (Lr Lc L : ℕ) (Scc : Type) [Rk Scc] :
    Rk.card (ScN (plan l) h Lr Lc L Scc) ≤
      128 * wdB l ^ 2 * (2 ^ Lr * 2 ^ Lc * 2 ^ Lch (plan l) h L) + Rk.card Scc := by
  rw [← nScN_eq, nScN_ofN]
  simp only [IWN.of]
  have e1 : Lch (plan l) h L = L + ((PlN.of (plan l) h).g + (PlN.of (plan l) h).k) + 1 := rfl
  rw [e1]
  have hW1 := one_le_wdB hl
  have hD := two_pow_le_wdB hl
  have hkr : (PlN.of (plan l) h).w + (PlN.of (plan l) h).w + 1 ≤ 3 * wdB l := by
    have := pl_w hl hh; omega
  have hrS : (PlN.of (plan l) h).nrS ≤ wdB l := (pl_rS hl hh).trans hD
  have hSw : (PlN.of (plan l) h).nSw ≤ wdB l := (pl_Sw hl hh).trans hD
  have hTP : (PlN.of (plan l) h).nTs + (PlN.of (plan l) h).nPc ≤ 3 * wdB l := by
    have := pl_TsPc hl hh; omega
  have a1 := pl_MR5 (l := l) (h := h)
  have a2 := pl_Hw hl hh
  have a3 := pl_HnEw hl hh
  have a4 := pl_Rbw hl hh
  have a5 := pl_nA hl hh
  have a6 : 2 ^ ((PlN.of (plan l) h).g + (PlN.of (plan l) h).k) ≤
      2 ^ (L + ((PlN.of (plan l) h).g + (PlN.of (plan l) h).k) + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have eY : (PlN.of (plan l) h).nY = 6 * ((PlN.of (plan l) h).H * (PlN.of (plan l) h).w) +
      2 * ((PlN.of (plan l) h).H * (PlN.of (plan l) h).nE * (PlN.of (plan l) h).w) := by
    simp only [PlN.nY]; ring
  have eS : (PlN.of (plan l) h).nSup = (PlN.of (plan l) h).M + (((PlN.of (plan l) h).nR5 +
      (PlN.of (plan l) h).nY) + ((PlN.of (plan l) h).nEw + ((PlN.of (plan l) h).nEw +
        (PlN.of (plan l) h).nB))) := rfl
  have eEw : (PlN.of (plan l) h).nEw =
      (PlN.of (plan l) h).H * (PlN.of (plan l) h).nE * (PlN.of (plan l) h).w := rfl
  have eB : (PlN.of (plan l) h).nB = (PlN.of (plan l) h).Rb * (PlN.of (plan l) h).w +
      ((PlN.of (plan l) h).Rb * (PlN.of (plan l) h).w + (PlN.of (plan l) h).nA) := rfl
  have hE1 : 1 ≤ 2 ^ (L + ((PlN.of (plan l) h).g + (PlN.of (plan l) h).k) + 1) :=
    Nat.one_le_two_pow
  have hA : 1 ≤ 2 ^ Lr := Nat.one_le_two_pow
  have hB : 1 ≤ 2 ^ Lc := Nat.one_le_two_pow
  have f3 : (PlN.of (plan l) h).nSup ≤
      6 * 2 ^ (L + ((PlN.of (plan l) h).g + (PlN.of (plan l) h).k) + 1) + 22 * wdB l +
        32 * wdB l ^ 2 := by
    rw [eS, eY, eEw, eB]
    linarith
  generalize 2 ^ (L + ((PlN.of (plan l) h).g + (PlN.of (plan l) h).k) + 1) = E at *
  generalize 2 ^ Lr = A at *
  generalize 2 ^ Lc = B at *
  generalize wdB l = W at *
  have fE : E ≤ A * B * E := Nat.le_mul_of_pos_left E (Nat.mul_pos hA hB)
  have fRE : A * E ≤ A * B * E := Nat.mul_le_mul_right E (Nat.le_mul_of_pos_right A hB)
  have fC : B ≤ A * B * E :=
    (Nat.le_mul_of_pos_left B hA).trans (Nat.le_mul_of_pos_right _ hE1)
  have f1 : B * ((PlN.of (plan l) h).w + (PlN.of (plan l) h).w + 1) ≤ A * B * E * (3 * W) :=
    Nat.mul_le_mul fC hkr
  have f2 : B * (PlN.of (plan l) h).nrS ≤ A * B * E * W := Nat.mul_le_mul fC hrS
  have hX1 : 1 ≤ A * B * E := le_trans hE1 fE
  have hWW : W ≤ W ^ 2 := Nat.le_self_pow (by norm_num) W
  have hW2 : 1 ≤ W ^ 2 := Nat.one_le_pow _ _ (by omega)
  have y1 : A * B * E ≤ W ^ 2 * (A * B * E) := Nat.le_mul_of_pos_left _ hW2
  have y2 : W * (A * B * E) ≤ W ^ 2 * (A * B * E) := Nat.mul_le_mul_right _ hWW
  have y3 : W ^ 2 ≤ W ^ 2 * (A * B * E) := Nat.le_mul_of_pos_right _ hX1
  have y4 : W ≤ W ^ 2 * (A * B * E) := hWW.trans y3
  have y5 : 1 ≤ W ^ 2 * (A * B * E) := hW2.trans y3
  nlinarith

end Scratch

section ScratchRec

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- **The scratch of a call at height `h ≤ k + 1`** (Section 8): at most
`(h + 1) 2^16 W² d³ 2^{Lr + Lc + L + labGro l h}`, `W = C_root d`, `d = 2^l`. -/
theorem card_ScX_bnd (Lr Lc : ℕ) : ∀ h, h ≤ Depth.kk l + 1 → ∀ L,
    Rk.card (ScX (plan l) h Lr Lc L) ≤
      (h + 1) * (2 ^ 16 * wdB l ^ 2 * (2 ^ l) ^ 3) * (2 ^ Lr * 2 ^ Lc * 2 ^ (L + labGro l h))
  | 0, _, L => by
    rw [card_ScX_zero_eq]
    have hK := KL_le hl
    have htL := tL_le hl
    have hp := pow11_le_pow2 hl
    have h10 : (l + 1) ^ 10 ≤ (l + 1) ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hw0 := wid_le_wdB hl (h := 0) (by omega)
    have hal : 2 ^ (plan l).al ≤ (plan l).wid 0 := by
      show 2 ^ (plan l).al ≤ LeafCall.wd (plan l).ah (plan l).al (KL l)
      unfold LeafCall.wd
      exact (Nat.le_mul_of_pos_right _ (KL_pos l)).trans (le_max_right _ _)
    have hW1 := one_le_wdB hl
    have hD1 : 1 ≤ (2 ^ l) ^ 3 := Nat.one_le_pow _ _ (Nat.two_pow_pos l)
    have hW2 : 1 ≤ wdB l ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hWW : wdB l ≤ wdB l ^ 2 := Nat.le_self_pow (by norm_num) _
    have hX1 : 1 ≤ 2 ^ Lr * 2 ^ Lc * 2 ^ (L + labGro l 0) :=
      Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    generalize 2 ^ Lr * 2 ^ Lc * 2 ^ (L + labGro l 0) = X at hX1 ⊢
    generalize (2 ^ l) ^ 3 = D3 at hp hD1 ⊢
    generalize wdB l = W at hw0 hW1 hW2 hWW ⊢
    have y1 : W ^ 2 ≤ W ^ 2 * D3 := Nat.le_mul_of_pos_right _ hD1
    have y2 : D3 ≤ W ^ 2 * D3 := Nat.le_mul_of_pos_left _ hW2
    have y3 : W ^ 2 * D3 ≤ W ^ 2 * D3 * X := Nat.le_mul_of_pos_right _ hX1
    nlinarith
  | h + 1, hh, L => by
    have ih := card_ScX_bnd Lr Lc h (by omega) (Lch (plan l) h L)
    have hloc := card_ScN_le hl (h := h) (by omega) Lr Lc L
      (ScX (plan l) h Lr Lc (Lch (plan l) h L))
    have e : Rk.card (ScX (plan l) (h + 1) Lr Lc L) =
        Rk.card (ScN (plan l) h Lr Lc L (ScX (plan l) h Lr Lc (Lch (plan l) h L))) := rfl
    rw [e]
    have eg : Lch (plan l) h L + labGro l h = L + labGro l (h + 1) := by
      rw [labGro_succ]
      show L + (plan l).Lin (h + 1) + 1 + labGro l h = L + (labGro l h + ((plan l).Lin (h + 1) + 1))
      ring
    rw [eg] at ih
    have hp : 2 ^ Lch (plan l) h L ≤ 2 ^ (L + labGro l (h + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hQ : 2 ^ Lr * 2 ^ Lc * 2 ^ Lch (plan l) h L ≤
        2 ^ Lr * 2 ^ Lc * 2 ^ (L + labGro l (h + 1)) := Nat.mul_le_mul_left _ hp
    have hK : 128 * wdB l ^ 2 ≤ 2 ^ 16 * wdB l ^ 2 * (2 ^ l) ^ 3 := by
      have hD1 : 1 ≤ (2 ^ l) ^ 3 := Nat.one_le_pow _ _ (Nat.two_pow_pos l)
      calc 128 * wdB l ^ 2 ≤ 2 ^ 16 * wdB l ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ 2 ^ 16 * wdB l ^ 2 * (2 ^ l) ^ 3 := Nat.le_mul_of_pos_right _ hD1
    have t1 := Nat.mul_le_mul hK hQ
    calc _ ≤ _ := hloc
      _ ≤ 2 ^ 16 * wdB l ^ 2 * (2 ^ l) ^ 3 * (2 ^ Lr * 2 ^ Lc * 2 ^ (L + labGro l (h + 1))) +
          (h + 1) * (2 ^ 16 * wdB l ^ 2 * (2 ^ l) ^ 3) *
            (2 ^ Lr * 2 ^ Lc * 2 ^ (L + labGro l (h + 1))) := Nat.add_le_add t1 ih
      _ = (h + 1 + 1) * (2 ^ 16 * wdB l ^ 2 * (2 ^ l) ^ 3) *
            (2 ^ Lr * 2 ^ Lc * 2 ^ (L + labGro l (h + 1))) := by ring

end ScratchRec

section Size

variable {l : ℕ} (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l) (Lr Lc Li : ℕ)
include hl hh

local notation "𝒫" => PlN.of (plan l) h
local notation "𝒩" => IWN.of (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li))

/-- **A crude bound of the sizes of an invocation** at height `h + 1 ≤ k + 1` (Theorem 2.2):
every number used by its offsets and rank functions is at most
`2^18 C_root² 2^{7 l} 2^{Lr + Lc + Li}` (`l ≥ 4095`). -/
theorem iwn_sz_le : (𝒩).sz ≤ 2 ^ 18 * CWroot ^ 2 * 2 ^ (7 * l) * 2 ^ (Lr + Lc + Li) := by
  have eS : (𝒩).sz = (IWO.ofN 𝒩).card + (2 ^ Li + (2 ^ (𝒫).hc + ((𝒫).H + ((𝒫).Rb +
      ((𝒫).nb + (3 * ((𝒫).w + (𝒫).w) + ((𝒫).nE * ((𝒫).w + (𝒫).w) +
        ((𝒫).H * (𝒫).nE + 8)))))))) := rfl
  have eC : (IWO.ofN 𝒩).card = (IWO.ofN 𝒩).sc + (IWO.ofN 𝒩).nScN := by
    have h1 := le_sc (𝒩)
    have h2 : (IWO.ofN 𝒩).nScN = (IWO.ofN 𝒩).card - (IWO.ofN 𝒩).sc := rfl
    omega
  have eSc : (IWO.ofN 𝒩).sc = Lr + (Lc + Li) + 2 ^ Lr + 2 ^ Lc + 2 ^ Lr * 2 ^ Li +
      2 ^ Lc * ((𝒫).Rb * (𝒫).w + (𝒫).Rb * (𝒫).w + 1) +
      ((𝒫).Rb * (𝒫).w + (𝒫).Rb * (𝒫).w + 1) + 1 + ((𝒫).g + (𝒫).k) + 2 + 5 +
      ((𝒫).hc + 1) + ((𝒫).nWN + 1) + (((𝒫).hc + (𝒫).jc) + (𝒫).nCD) +
      ((𝒫).Rb * (𝒫).w + (𝒫).Rb * (𝒫).w) := rfl
  have eScr : (IWO.ofN 𝒩).nScN = Rk.card (ScX (plan l) (h + 1) Lr Lc Li) :=
    nScN_eq (plan l) h Lr Lc Li _
  have hScr := card_ScX_bnd hl Lr Lc (h + 1) (by omega) Li
  rw [eS, eC, eSc, eScr]
  have eT : 2 ^ 18 * CWroot ^ 2 * 2 ^ (7 * l) * 2 ^ (Lr + Lc + Li) =
      2 ^ 18 * (wdB l ^ 2 * (2 ^ l) ^ 5 * (2 ^ Lr * 2 ^ Lc * 2 ^ Li)) := by
    unfold wdB
    rw [pow_add, pow_add, show 7 * l = l * 7 by ring, pow_mul]
    ring
  rw [eT]
  have hW1 := one_le_wdB hl
  have hD := two_pow_le_wdB hl
  have hw := pl_w hl hh
  have hRbw := pl_Rbw hl hh
  have hRb := pl_Rb hl hh
  have hHw := pl_Hw hl hh
  have hHnEw := pl_HnEw hl hh
  have hCWD := pl_CWD hl hh
  have hLin := pl_Lin hl hh
  have hhc := pl_hc (l := l) (h := h) hl
  have hc : (𝒫).hc ≤ l + 9 := hcL_le hl h
  have hj : (𝒫).jc ≤ l := jcL_le hl h
  have hnb : (𝒫).nb ≤ 2 := by
    show nbOf h ≤ 2
    rcases h with _ | h <;> simp [nbOf]
  have hw1 : 1 ≤ (𝒫).w := one_le_wid (plan l) h
  have hH1 : 1 ≤ (𝒫).H := Plan.one_le_Hn l h
  have hH : (𝒫).H ≤ wdB l := le_trans (Nat.le_mul_of_pos_right _ hw1) hHw
  have hHnE : (𝒫).H * (𝒫).nE ≤ wdB l := le_trans (Nat.le_mul_of_pos_right _ hw1) hHnEw
  have hnEw : (𝒫).nE * (𝒫).w ≤ wdB l := by
    have : (𝒫).nE * (𝒫).w ≤ (𝒫).H * (𝒫).nE * (𝒫).w := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hH1
    exact this.trans hHnEw
  have ew : (𝒫).nE * ((𝒫).w + (𝒫).w) = 2 * ((𝒫).nE * (𝒫).w) := by ring
  have hl1 : l + 10 ≤ 2 ^ l := by
    have := cube_le_pow2 hl
    have : l + 1 ≤ (l + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  have hWN : (𝒫).nWN ≤ 3 * 2 ^ l := by
    show 3 + (((𝒫).hc + (𝒫).jc) + (𝒫).nCW) ≤ _
    omega
  have hG := labGro_le hl (h := h + 1) (by omega)
  have hP : 2 ^ (Li + labGro l (h + 1)) ≤ 2 ^ Li * (2 * 2 ^ l) := by
    calc 2 ^ (Li + labGro l (h + 1)) ≤ 2 ^ (Li + (l + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ Li * (2 * 2 ^ l) := by rw [pow_add, pow_succ]; ring
  have hk2 : h + 1 + 1 ≤ 2 ^ l := by have := Algo.kk_le hl; omega
  have s1 := Nat.mul_le_mul (Nat.mul_le_mul_right (2 ^ 16 * wdB l ^ 2 * (2 ^ l) ^ 3) hk2)
    (Nat.mul_le_mul_left (2 ^ Lr * 2 ^ Lc) hP)
  have s2 : 2 ^ l * (2 ^ 16 * wdB l ^ 2 * (2 ^ l) ^ 3) *
      (2 ^ Lr * 2 ^ Lc * (2 ^ Li * (2 * 2 ^ l))) =
        2 ^ 17 * (wdB l ^ 2 * (2 ^ l) ^ 5 * (2 ^ Lr * 2 ^ Lc * 2 ^ Li)) := by ring
  have hLr : Lr < 2 ^ Lr := Nat.lt_two_pow_self
  have hLc : Lc < 2 ^ Lc := Nat.lt_two_pow_self
  have hLi : Li < 2 ^ Li := Nat.lt_two_pow_self
  have hA : 1 ≤ 2 ^ Lr := Nat.one_le_two_pow
  have hB : 1 ≤ 2 ^ Lc := Nat.one_le_two_pow
  have hC : 1 ≤ 2 ^ Li := Nat.one_le_two_pow
  have hD1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  generalize Rk.card (ScX (plan l) (h + 1) Lr Lc Li) = S at hScr ⊢
  generalize 2 ^ Lr = A at *
  generalize 2 ^ Lc = B at *
  generalize 2 ^ Li = C at *
  generalize 2 ^ (Li + labGro l (h + 1)) = G at *
  generalize 2 ^ (𝒫).hc = Hc at *
  generalize 2 ^ l = D at *
  generalize wdB l = W at *
  have x1 : A ≤ A * B * C := (Nat.le_mul_of_pos_right A hB).trans (Nat.le_mul_of_pos_right _ hC)
  have x2 : B ≤ A * B * C := (Nat.le_mul_of_pos_left B hA).trans (Nat.le_mul_of_pos_right _ hC)
  have x3 : C ≤ A * B * C := Nat.le_mul_of_pos_left C (Nat.mul_pos hA hB)
  have x4 : A * C ≤ A * B * C := Nat.mul_le_mul_right C (Nat.le_mul_of_pos_right A hB)
  have x5 : B * ((𝒫).Rb * (𝒫).w + (𝒫).Rb * (𝒫).w + 1) ≤ A * B * C * (3 * W) :=
    Nat.mul_le_mul x2 (by omega)
  have hX1 : 1 ≤ A * B * C := hA.trans x1
  have hWW : W ≤ W ^ 2 := Nat.le_self_pow (by norm_num) W
  have hW2 : 1 ≤ W ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hD5 : 1 ≤ D ^ 5 := Nat.one_le_pow _ _ (by omega)
  have t0 : 1 ≤ W ^ 2 * D ^ 5 := Nat.mul_le_mul hW2 hD5
  have t1 : A * B * C ≤ W ^ 2 * D ^ 5 * (A * B * C) := Nat.le_mul_of_pos_left _ t0
  have t2 : W * (A * B * C) ≤ W ^ 2 * D ^ 5 * (A * B * C) :=
    Nat.mul_le_mul_right _ (hWW.trans (Nat.le_mul_of_pos_right _ hD5))
  have t3 : W ≤ W ^ 2 * D ^ 5 * (A * B * C) :=
    (hWW.trans (Nat.le_mul_of_pos_right _ hD5)).trans (Nat.le_mul_of_pos_right _ hX1)
  have t4 : 1 ≤ W ^ 2 * D ^ 5 * (A * B * C) := hW1.trans t3
  linarith

end Size

/-! ### A bit length for the sizes -/

/-- **The bit length of the sizes of an invocation** with `L` external and internal label bits:
`zIW l L = 2 size(C_root) + 7 l + L + 19`, linear in `l + L`. -/
noncomputable def zIW (l L : ℕ) : ℕ := 2 * Nat.size CWroot + 7 * l + L + 19

section Bits

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- **The sizes of an invocation lie below `2^Z`** for `Z ≥ zIW l (Lr + Lc + Li)` (`h ≤ k`). -/
theorem iwn_sz_lt {h : ℕ} (hh : h ≤ Depth.kk l) (Lr Lc Li : ℕ) {Z : ℕ}
    (hZ : zIW l (Lr + Lc + Li) ≤ Z) :
    (IWN.of (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li))).sz < 2 ^ Z := by
  have h1 := iwn_sz_le hl hh Lr Lc Li
  have h2 : CWroot < 2 ^ Nat.size CWroot := Nat.lt_size_self _
  have h3 : CWroot ^ 2 < (2 ^ Nat.size CWroot) ^ 2 := Nat.pow_lt_pow_left h2 (by norm_num)
  have h4 : 2 ^ 18 * CWroot ^ 2 * 2 ^ (7 * l) * 2 ^ (Lr + Lc + Li) <
      2 ^ 18 * (2 ^ Nat.size CWroot) ^ 2 * 2 ^ (7 * l) * 2 ^ (Lr + Lc + Li) := by
    have := mul_lt_mul_of_pos_left h3 (show 0 < 2 ^ 18 by positivity)
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right this (by positivity)) (by positivity)
  have e : 2 ^ 18 * (2 ^ Nat.size CWroot) ^ 2 * 2 ^ (7 * l) * 2 ^ (Lr + Lc + Li) =
      2 ^ (2 * Nat.size CWroot + 7 * l + (Lr + Lc + Li) + 18) := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    ring_nf
  have h5 : 2 ^ (2 * Nat.size CWroot + 7 * l + (Lr + Lc + Li) + 18) < 2 ^ Z :=
    Nat.pow_lt_pow_right (by norm_num) (by unfold zIW at hZ; omega)
  omega

/-- The sizes of the invocations at the heights `h' ≤ k` with at most `Li + l + 1` internal label
bits lie below `2^Z` for `Z ≥ zIW l (Lr + Lc + Li + l + 1)`. -/
lemma iwn_sz_lt_lab (Lr Lc Li : ℕ) {Z : ℕ} (hZ : zIW l (Lr + Lc + Li + l + 1) ≤ Z)
    (h' Li' : ℕ) (hh' : h' ≤ Depth.kk l) (hL' : Li' ≤ Li + l + 1) :
    (IWN.of (plan l) h' Lr Lc Li' (ScX (plan l) h' Lr Lc (Lch (plan l) h' Li'))).sz < 2 ^ Z :=
  iwn_sz_lt hl hh' Lr Lc Li' (by unfold zIW at hZ ⊢; omega)

variable {Z : ℕ} (hZ : Plan.Zpl Level.Pub.sc.q Level.Pub.sharpK l ≤ Z)
include hZ

/-- **The cost of the scratch wires of a call at height `h ≤ k + 1`** for an explicit bit length:
at most `h (7 cAt l Z + (110 h + 150) U l Z) + cAt l Z + 30 U l Z` when `Z ≥ Zpl` and
`Z ≥ zIW l (Lr + Lc + Li + l + 1)`. -/
theorem scCardC_cost_le' {h : ℕ} (hh : h ≤ Depth.kk l + 1) (Lr Lc Li : ℕ)
    (hX : zIW l (Lr + Lc + Li + l + 1) ≤ Z) :
    (scCardC (Plan.planSetupC l).val (gridExp l) l h Lr Lc Li).cost ≤
      h * (7 * Plan.cAt l Z + (110 * h + 150) * Plan.U l Z) +
        (Plan.cAt l Z + 30 * Plan.U l Z) :=
  scCardC_cost_le hl hZ Lr Lc h (Li + l + 1) hh
    (fun h' Li' hh' hL' => iwn_sz_lt_lab hl Lr Lc Li hX h' Li' (by omega) hL') h Li le_rfl
    (by have := labGro_le hl hh; omega)

/-- **The cost of the sizes of an invocation at height `h + 1 ≤ k + 1`** for an explicit bit
length: at most `(h + 1) (7 cAt l Z + (110 h + 150) U l Z) + cAt l Z + 30 U l Z` when `Z ≥ Zpl`
and `Z ≥ zIW l (Lr + Lc + Li + l + 1)`. -/
theorem iwnC_cost_le' {h : ℕ} (hh : h ≤ Depth.kk l) (Lr Lc Li : ℕ)
    (hX : zIW l (Lr + Lc + Li + l + 1) ≤ Z) :
    (iwnC (Plan.planSetupC l).val (gridExp l) l h Lr Lc Li).cost ≤
      (h + 1) * (7 * Plan.cAt l Z + (110 * h + 150) * Plan.U l Z) +
        (Plan.cAt l Z + 30 * Plan.U l Z) :=
  iwnC_cost_le hl hZ h Lr Lc Li (Li + l + 1) hh
    (by have := labGro_le hl (h := h + 1) (by omega); omega)
    (fun h' Li' hh' hL' => iwn_sz_lt_lab hl Lr Lc Li hX h' Li' (hh'.trans hh) hL')

end Bits

end IL

end Gen

end Graded
