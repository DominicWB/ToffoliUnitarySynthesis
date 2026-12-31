import GradedSynthesis.Level.AsymW

/-!
# The operations of the root call: the decomposition (Section 7.6)

The operation bound of the root call (`On_unroll`) splits into

* the **local operations**, `O((1 + 2^{L_r} + 2^{L_c}) d)` as for the Toffoli gates and the wires;
* the **reads of the routing settings** (`2 N_a M` CNOT gates per supply): with `N_a = O(w')`
  routing ancillas and `M ≤ 2^{I_j}` groups, `n Σ ≤ C d²` (`anSum`, `n_anSum_le`);
* the **table reads** of the corrections and of the seeds (`rdSum`): each read with `a` inputs
  and `b` outputs is uniformly bounded by the block form `RB a b = ⌈a / r⌉ 3b` of the Gray-code
  linear maps (Eq. (227)), with `a = 2^{L_r} 2^{L_i}` indicators and `b = 2^{L_c} K` outputs.
  The products `a b` summed with their multiplicities satisfy `n Σ a b ≤ C 2^{L_r} 2^{L_c} d²`
  (`abSum`, `n_abSum_le`, Eqs. (208)–(209)), and the outputs `Σ b ≤ C 2^{L_c} d` (`bSum`,
  `bSum_le`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

open Prog Round Depth Pub Supply Bank

/-- **The block form of a Gray-code linear map** with `a` inputs and `b` outputs (Eq. (227)):
`⌈a / r⌉ · 3b`, `r = max 1 ⌊log₂ b⌋`. -/
def RB (a b : ℕ) : ℕ := (a + Gray.blockLen b - 1) / Gray.blockLen b * (3 * b)

lemma corrLen_eq (Lr Lc Li n : ℕ) :
    Lf.corrLen Lr Lc Li n = 4 * RB (2 ^ Lr * 2 ^ Li) (2 ^ Lc * n) + 2 * (2 ^ Lc * n) + n := by
  unfold Lf.corrLen RB
  generalize (2 ^ Lr * 2 ^ Li + Gray.blockLen (2 ^ Lc * n) - 1) / Gray.blockLen (2 ^ Lc * n) = A
  generalize 2 ^ Lc * n = B
  ring

lemma wordO_eq {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) :
    wordO P h Lr Lc Li = 4 * RB (2 ^ Lr * 2 ^ Lch P h Li) (2 ^ Lc * rS l h) +
      2 * (2 ^ Lc * rS l h) + 2 + 1366 * (l + 1) ^ 4 := by
  unfold wordO RB
  generalize (2 ^ Lr * 2 ^ Lch P h Li + Gray.blockLen (2 ^ Lc * rS l h) - 1) /
    Gray.blockLen (2 ^ Lc * rS l h) = A
  generalize 2 ^ Lc * rS l h = B
  ring

section Defs

variable (l Lr Lc : ℕ)

/-- The internal label of a call at depth `j` from the root. -/
noncomputable abbrev lab (j : ℕ) : ℕ := unL (dLab (plan l)) (kk l) 0 j

/-- **The table reads** of all calls of the root call: the corrections of the supply of every
invocation, the seed loads of its two words, and the corrections of the two lookups of every
leaf-level call, in the block forms of their linear maps. -/
noncomputable def rdSum : ℕ :=
  ∑ j ∈ range (kk l + 1), EE l j *
      (4 * RB (2 ^ Lr * 2 ^ lab l j) (2 ^ Lc * (plan l).kr (kk l - j + 1)) +
        8 * RB (2 ^ Lr * 2 ^ lab l (j + 1)) (2 ^ Lc * rS l (kk l - j))) +
    EE l (kk l + 1) * (8 * RB (2 ^ Lr * 2 ^ lab l (kk l + 1)) (2 ^ Lc * (plan l).kr 0))

/-- The products `a b` of the table reads. -/
noncomputable def abSum : ℕ :=
  ∑ j ∈ range (kk l + 1), EE l j *
      (4 * ((2 ^ Lr * 2 ^ lab l j) * (2 ^ Lc * (plan l).kr (kk l - j + 1))) +
        8 * ((2 ^ Lr * 2 ^ lab l (j + 1)) * (2 ^ Lc * rS l (kk l - j)))) +
    EE l (kk l + 1) * (8 * ((2 ^ Lr * 2 ^ lab l (kk l + 1)) * (2 ^ Lc * (plan l).kr 0)))

/-- The outputs `b` of the table reads. -/
noncomputable def bSum : ℕ :=
  ∑ j ∈ range (kk l + 1), EE l j *
      (4 * (2 ^ Lc * (plan l).kr (kk l - j + 1)) + 8 * (2 ^ Lc * rS l (kk l - j))) +
    EE l (kk l + 1) * (8 * (2 ^ Lc * (plan l).kr 0))

/-- **The reads of the routing settings** of all supplies. -/
noncomputable def anSum : ℕ :=
  ∑ j ∈ range (kk l + 1), EE l j * (2 * (BatchW.ancN ((plan l).sp (kk l - j)).rt.k
    ((plan l).sp (kk l - j)).Rb * ((plan l).sp (kk l - j)).M))

end Defs

/-- **The routing ancillas of a supply** with `k 2^k ≤ C_r R_b`: `N_a ≤ (3 C_r + 7) w'`. -/
lemma ancN_le_wid {l : ℕ} (P : Plan l) (h : ℕ) {Cr : ℕ}
    (hCr : (P.sp h).rt.k * 2 ^ (P.sp h).rt.k ≤ Cr * (P.sp h).Rb) :
    BatchW.ancN (P.sp h).rt.k (P.sp h).Rb ≤ (3 * Cr + 7) * P.wid (h + 1) := by
  have h1 := ancN_le (P.sp h).rt.k (P.sp h).Rb
  have h3 := Rb_le_wid_succ P h
  have h5 : Cr * (P.sp h).Rb ≤ Cr * P.wid (h + 1) := Nat.mul_le_mul_left _ h3
  have h6 := one_le_wid P (h + 1)
  have e : (3 * Cr + 7) * P.wid (h + 1) = 3 * (Cr * P.wid (h + 1)) + 7 * P.wid (h + 1) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  omega

variable {l : ℕ} (hl : 4095 ≤ l) (Lr Lc : ℕ)
include hl

/-- **The polynomial operations of an invocation**: the enable, the wrapper and the reversal
gates (`46`), the words besides their seed reads, and the `s` time slots, at most
`9054 (1 + 2^{L_c}) s n⁴`. -/
lemma polyO_le {j : ℕ} (hj : j ≤ kk l) :
    46 + 2 * (2 * (2 ^ Lc * rS l (kk l - j)) + 2 + 1366 * (l + 1) ^ 4) +
      2 ^ hcL l (kk l - j) * slotO l (kk l - j) ≤
      9054 * ((1 + 2 ^ Lc) * 2 ^ fc l j * (l + 1) ^ 4) := by
  rw [hcL_depth hj]
  have hr := rS_le_cube hl (kk l - j) (Nat.sub_le _ _)
  have hs := slotO_le hl (h := kk l - j) (by omega)
  have hS : 1 ≤ 2 ^ fc l j := Nat.one_le_two_pow
  have hN : 1 ≤ (l + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hn3 : (l + 1) ^ 3 ≤ (l + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hn2 : (l + 1) ^ 2 ≤ (l + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hXB : 2 ^ Lc * (l + 1) ^ 4 ≤ (1 + 2 ^ Lc) * 2 ^ fc l j * (l + 1) ^ 4 := by
    calc 2 ^ Lc * (l + 1) ^ 4 = 2 ^ Lc * 1 * (l + 1) ^ 4 := by ring
      _ ≤ (1 + 2 ^ Lc) * 2 ^ fc l j * (l + 1) ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_left _ 1) hS)
  have hNB : (l + 1) ^ 4 ≤ (1 + 2 ^ Lc) * 2 ^ fc l j * (l + 1) ^ 4 := by
    calc (l + 1) ^ 4 = 1 * 1 * (l + 1) ^ 4 := by ring
      _ ≤ (1 + 2 ^ Lc) * 2 ^ fc l j * (l + 1) ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_right 1 _) hS)
  have hSB : 2 ^ fc l j * (l + 1) ^ 4 ≤ (1 + 2 ^ Lc) * 2 ^ fc l j * (l + 1) ^ 4 := by
    calc 2 ^ fc l j * (l + 1) ^ 4 = 1 * 2 ^ fc l j * (l + 1) ^ 4 := by ring
      _ ≤ (1 + 2 ^ Lc) * 2 ^ fc l j * (l + 1) ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right 1 _))
  have h1 : 2 ^ Lc * rS l (kk l - j) ≤ 68 * ((1 + 2 ^ Lc) * 2 ^ fc l j * (l + 1) ^ 4) := by
    calc 2 ^ Lc * rS l (kk l - j) ≤ 2 ^ Lc * (68 * (l + 1) ^ 4) :=
          Nat.mul_le_mul_left _ (hr.trans (Nat.mul_le_mul_left _ hn3))
      _ = 68 * (2 ^ Lc * (l + 1) ^ 4) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hXB
  have h2 : 2 ^ fc l j * slotO l (kk l - j) ≤
      6000 * ((1 + 2 ^ Lc) * 2 ^ fc l j * (l + 1) ^ 4) := by
    calc 2 ^ fc l j * slotO l (kk l - j) ≤ 2 ^ fc l j * (6000 * (l + 1) ^ 4) :=
          Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_left _ hn2))
      _ = 6000 * (2 ^ fc l j * (l + 1) ^ 4) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hSB
  have h3 : 1 ≤ (1 + 2 ^ Lc) * 2 ^ fc l j * (l + 1) ^ 4 := hN.trans hNB
  have h4 : 1366 * (l + 1) ^ 4 ≤ 1366 * ((1 + 2 ^ Lc) * 2 ^ fc l j * (l + 1) ^ 4) :=
    Nat.mul_le_mul_left _ hNB
  clear hr hs hn3 hn2 hXB hNB hSB hN hS
  linarith

/-- **The local operations of an invocation at depth `j ≤ k`**, besides the reads of the routing
settings and the table reads. -/
lemma AO_le {j : ℕ} (hj : j ≤ kk l) {Cr : ℕ}
    (hCr : (plan l).wid (kk l - j) * (((plan l).sp (kk l - j)).rt.k *
      2 ^ ((plan l).sp (kk l - j)).rt.k) ≤ Cr * (plan l).wid (kk l - j + 1)) :
    AO (plan l) Lr Lc (kk l - j) (lab l j) ≤
      8 * (2 + 2 ^ Lr) * 2 ^ II l j +
      16 * (((plan l).sp (kk l - j)).M + ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q) +
      (60 + 24 * Cr + 6 * 2 ^ Lc) * (plan l).wid (kk l - j + 1) +
      9054 * ((1 + 2 ^ Lc) * 2 ^ fc l j * (l + 1) ^ 4) +
      2 * (BatchW.ancN ((plan l).sp (kk l - j)).rt.k ((plan l).sp (kk l - j)).Rb *
        ((plan l).sp (kk l - j)).M) +
      (4 * RB (2 ^ Lr * 2 ^ lab l j) (2 ^ Lc * (plan l).kr (kk l - j + 1)) +
        8 * RB (2 ^ Lr * 2 ^ lab l (j + 1)) (2 ^ Lc * rS l (kk l - j))) := by
  have hL := locO_le (plan l) (kk l - j) Lr Lc (lab l j)
  have hW := wordO_eq (plan l) (kk l - j) Lr Lc (lab l j)
  have hC := corrLen_eq Lr Lc (lab l j) ((plan l).kr (kk l - j + 1))
  have hLch : Lch (plan l) (kk l - j) (lab l j) = 1 + II l j := Lch_unL hl hj
  have hlab1 : Lch (plan l) (kk l - j) (lab l j) = lab l (j + 1) := rfl
  have h2 : 2 ^ Lch (plan l) (kk l - j) (lab l j) = 2 * 2 ^ II l j := by
    rw [hLch, pow_add, pow_one]
  rw [h2, hC] at hL
  rw [hlab1] at hW
  have hkr := kr_le (plan l) (kk l - j + 1)
  have hYkr : 2 ^ Lc * (plan l).kr (kk l - j + 1) ≤ 3 * (2 ^ Lc * (plan l).wid (kk l - j + 1)) := by
    calc 2 ^ Lc * (plan l).kr (kk l - j + 1) ≤ 2 ^ Lc * (3 * (plan l).wid (kk l - j + 1)) :=
          Nat.mul_le_mul_left _ hkr
      _ = _ := by ring
  have hP := polyO_le hl Lc hj
  unfold AO
  rw [hW]
  clear h2 hLch hlab1 hC
  have e1 : 2 * ((2 + 2 ^ Lr) * (2 * 2 ^ II l j)) = 4 * (2 + 2 ^ Lr) * 2 ^ II l j := by ring
  have e2 : 8 * (2 + 2 ^ Lr) * 2 ^ II l j = 2 * (4 * (2 + 2 ^ Lr) * 2 ^ II l j) := by ring
  have e3 : (60 + 24 * Cr + 6 * 2 ^ Lc) * (plan l).wid (kk l - j + 1) =
      60 * (plan l).wid (kk l - j + 1) + 24 * (Cr * (plan l).wid (kk l - j + 1)) +
        6 * (2 ^ Lc * (plan l).wid (kk l - j + 1)) := by ring
  rw [e2, e3]
  omega

/-- **The local operations of a leaf-level call**, besides its table reads. -/
lemma leafOn_le :
    leafOn (plan l) Lr Lc (lab l (kk l + 1)) ≤
      (42 + 12 * 2 ^ Lc) * (plan l).wid 0 + 180000 * (l + 1) ^ 11 +
        8 * RB (2 ^ Lr * 2 ^ lab l (kk l + 1)) (2 ^ Lc * (plan l).kr 0) := by
  have hC := corrLen_eq Lr Lc (lab l (kk l + 1)) ((plan l).kr 0)
  have hk := kr_le (plan l) 0
  have hK := leafKn_le hl
  have hYk : 2 ^ Lc * (plan l).kr 0 ≤ 3 * (2 ^ Lc * (plan l).wid 0) := by
    calc 2 ^ Lc * (plan l).kr 0 ≤ 2 ^ Lc * (3 * (plan l).wid 0) := Nat.mul_le_mul_left _ hk
      _ = _ := by ring
  have e : (42 + 12 * 2 ^ Lc) * (plan l).wid 0 =
      42 * (plan l).wid 0 + 12 * (2 ^ Lc * (plan l).wid 0) := by ring
  unfold leafOn
  rw [hC, e]
  omega

end Level

end Graded
