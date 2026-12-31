import GradedSynthesis.Gen.PrgLeafFeed

/-!
# Closed bounds of the description of a leaf-level call (Theorem 2.2)

Simple closed upper bounds of the bounds `leafSize`, `leafA`, `leafN`, `leafWork` and of the
operand condition `LfZ` of the description `leafCR` of a leaf-level call (`Gen/PrgLeafCost.lean`,
`Gen/PrgLeafFeed.lean`, Section 7.1), in the shape of the local terms of the unrolled recursion
(`CallRec.unrolled_le`): a factor `Q` times `2^{Li}`, where `Q` is a product of `2^{Lr}`,
`2^{Lc}` and of crude polynomial factors in the table width `w = wd ah al K`, the string length
`K`, the exponents `bexp`, `m`, the operand size `Z` and the cost `cd` of the leaf data. Every
bound assumes `0 < K` (at the plan `K = KL l`, `Level.Pub.KL_pos`).

* the parts: `prepLen_le_wd`, `prepBound_le_poly`, `decBound_le_poly`, `callCost_le_poly`,
  `ruleCost_le_poly`, `callN_le_poly`, `ruleN_le_poly`, `ruleSize_le_poly`;
* **`leafSize_le_poly`**: `leafSize ≤ 2000 2^{Lr} 2^{Lc} (w + 1)² (K + 1) (bexp + m + 1) (Z + 1)
  · 2^{Li}`;
* **`leafA_le_poly`**: `leafA ≤ 200000 (B + 1) 2^{Lr} 2^{Lc} (w + 1)² (K + 1) (bexp + m + 1)
  (cB Z + cd + 1) · 2^{Li}`;
* **`leafN_le_poly`**: `leafN ≤ 21100 2^{Lr} 2^{Lc} (w + 1) (K + 1) (bexp + m + 1) · 2^{Li}`;
* **`leafWork_le_poly`**: `leafWork wc ≤ wc · 1200 (w + 1) (K + 1) (bexp + m + 1) +
  2 cbound (40 2^{Lr} 2^{Lc} (w + 1)² (Z + 1) · 2^{Li}) + 9`, with `cbound_le_pow`:
  `cbound n ≤ 2^{16} (n + 1)^7`;
* **`lfZ_of_lt`**: the operand condition `LfZ` follows from `lfZX < 2^Z`, where
  `lfZX = 1000 · 2^{Lr + Lc + Li} (w + 1)² (K + 1) (bexp + m + B + 1)`; `lfZX_mono`: `lfZX` is
  monotone in `Li`, so that one `Z` serves every label below a bound.
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

open Exec

namespace PrgLeaf

open _root_.Graded.LeafCall (wd)
open _root_.Graded.Micro.SLP (stepLen)

/-- A power of two is a successor. -/
lemma exists_two_pow_eq (L : ℕ) : ∃ x, 2 ^ L = x + 1 :=
  ⟨2 ^ L - 1, by have := Nat.two_pow_pos L; omega⟩

/-! ### The table width -/

section Width

variable {K ah al : ℕ}

/-- The high address width is below the table width. -/
lemma ah_le_wd : ah ≤ wd ah al K :=
  (Nat.lt_two_pow_self.trans_le (XorLk.two_pow_le_wd ah al K)).le

/-- The number of low addresses is at most the table width (for `0 < K`). -/
lemma two_pow_al_le_wd (hK : 0 < K) : 2 ^ al ≤ wd ah al K :=
  (Nat.le_mul_of_pos_right _ hK).trans (XorLk.two_pow_mul_le_wd ah al K)

/-- The low address width is below the table width (for `0 < K`). -/
lemma al_le_wd (hK : 0 < K) : al ≤ wd ah al K :=
  (Nat.lt_two_pow_self.trans_le (two_pow_al_le_wd hK)).le

/-- **The length of the classical part of a lookup**: at most `5 w`. -/
lemma prepLen_le_wd (hK : 0 < K) : XorLk.prepLen ah al K ≤ 5 * wd ah al K := by
  have h1 := XorLk.two_pow_le_wd ah al K
  have h2 := XorLk.two_pow_mul_le_wd ah al K
  have h3 : 2 ^ al ≤ 2 ^ al * K := Nat.le_mul_of_pos_right _ hK
  unfold XorLk.prepLen
  rw [pow_succ, pow_succ]
  omega

/-- **The cost bound of the classical part of a lookup**: at most `64 w² (cB Z + ce + 1)`. -/
lemma prepBound_le_poly (hK : 0 < K) (Z ce : ℕ) :
    XorLk.prepBound ah al K Z ce ≤ 64 * wd ah al K ^ 2 * (cB Z + ce + 1) := by
  have h1 := XorLk.two_pow_le_wd ah al K
  have h2 := XorLk.two_pow_mul_le_wd ah al K
  have h3 := two_pow_al_le_wd (ah := ah) (al := al) hK
  have h4 : ah + 1 ≤ wd ah al K := Nat.lt_two_pow_self.trans_le h1
  have h5 : al + 1 ≤ wd ah al K := Nat.lt_two_pow_self.trans_le h3
  unfold XorLk.prepBound
  rw [pow_succ, pow_succ]
  have e : 2 ^ al * (K * (6 * cB Z + 3 * ce + 4) + 1) =
      2 ^ al * K * (6 * cB Z + 3 * ce + 4) + 2 ^ al := by ring
  rw [e]
  generalize wd ah al K = w at *
  generalize cB Z = c
  calc _ ≤ w * 2 * ((c + ce) + (c + ce) + w * (8 * c + 8)) +
        w * 2 * ((c + ce) + (c + ce) + w * (8 * c + 8)) +
        (w * 2 * (3 * c + 3) + (w * (6 * c + 3 * ce + 4) + w)) + (2 * (w * 2) + w * 2) := by
        gcongr
    _ ≤ 64 * w ^ 2 * (c + ce + 1) := by
        obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
        ring_nf
        omega

end Width

/-! ### The parts of the bounds -/

/-- **The cost bound of the decoder of the interpreter**: at most
`1000 (B + 1) (K + 1) (bexp + m + 1) (cB Z + cw + 1)`. -/
lemma decBound_le_poly (B bexp m K Z cw : ℕ) :
    Micro.decBound B bexp m K Z cw ≤
      1000 * (B + 1) * (K + 1) * (bexp + m + 1) * (cB Z + cw + 1) := by
  unfold Micro.decBound
  rw [_root_.Graded.Micro.nD_eq bexp m K, stepLen, Prog.k2]
  generalize cB Z = c
  ring_nf
  omega

section Parts

variable {K ah al : ℕ}

/-- **The cost bound of the selected leaf call**: at most
`30000 (B + 1) (w + 1)² (K + 1) (bexp + m + 1) (cB Z + cs + 1)`. -/
lemma callCost_le_poly (hK : 0 < K) (B bexp m L Z cs : ℕ) :
    callCost B bexp m K L ah al Z cs ≤
      30000 * (B + 1) * (wd ah al K + 1) ^ 2 * (K + 1) * (bexp + m + 1) * (cB Z + cs + 1) := by
  have hPB := prepBound_le_poly (ah := ah) (al := al) hK Z (6 * cB Z + cs)
  have hDB := decBound_le_poly B bexp m K Z (3 * cB Z + cs)
  have hPL := prepLen_le_wd (ah := ah) (al := al) hK
  have hah : ah * cB Z ≤ wd ah al K * cB Z := Nat.mul_le_mul_right _ ah_le_wd
  have hal : al * cB Z ≤ wd ah al K * cB Z := Nat.mul_le_mul_right _ (al_le_wd hK)
  unfold callCost
  rw [show (XorLk.regOff L ah al K).ww = wd ah al K + wd ah al K from rfl,
    _root_.Graded.Micro.nD_eq bexp m K]
  generalize XorLk.prepBound ah al K Z (6 * cB Z + cs) = PB at *
  generalize Micro.decBound B bexp m K Z (3 * cB Z + cs) = DB at *
  generalize XorLk.prepLen ah al K = PL at *
  generalize wd ah al K = w at *
  generalize cB Z = c at *
  ring_nf at hPB hDB hPL hah hal ⊢
  omega

/-- **The evaluation count of the selected leaf call**: at most
`21000 (w + 1) (K + 1) (bexp + m + 1)`. -/
lemma callN_le_poly (hK : 0 < K) (bexp m L : ℕ) :
    callN bexp m K L ah al ≤ 21000 * (wd ah al K + 1) * (K + 1) * (bexp + m + 1) := by
  have h1 := XorLk.two_pow_le_wd ah al K
  have h2 := XorLk.two_pow_mul_le_wd ah al K
  have h3 := two_pow_al_le_wd (ah := ah) (al := al) hK
  unfold callN
  rw [show (XorLk.regOff L ah al K).ww = wd ah al K + wd ah al K from rfl,
    _root_.Graded.Micro.nD_eq bexp m K, Prog.k2, pow_succ, pow_succ]
  generalize wd ah al K = w at *
  generalize 2 ^ al * K = AK at *
  generalize 2 ^ ah = A at *
  generalize 2 ^ al = A' at *
  ring_nf
  omega

end Parts

/-- **The cost bound of a rule**: for `ah, al ≤ w`, at most
`100 2^{Lr} 2^{Lc} (w + 1)² (cB Z + cs + cd + 1) · 2^{Li}`. -/
lemma ruleCost_le_poly {ah al w : ℕ} (hah : ah ≤ w) (hal : al ≤ w) (Z Lr Lc Li cs cd : ℕ) :
    ruleCost Z Lr Lc Li ah al w cs cd ≤
      100 * 2 ^ Lr * 2 ^ Lc * (w + 1) ^ 2 * (cB Z + cs + cd + 1) * 2 ^ Li := by
  have hah' : ah * cB Z ≤ w * cB Z := Nat.mul_le_mul_right _ hah
  have hal' : al * cB Z ≤ w * cB Z := Nat.mul_le_mul_right _ hal
  unfold ruleCost
  obtain ⟨x, hx⟩ := exists_two_pow_eq Lr
  obtain ⟨y, hy⟩ := exists_two_pow_eq Lc
  obtain ⟨z, hz⟩ := exists_two_pow_eq Li
  rw [hx, hy, hz]
  generalize cB Z = c at *
  ring_nf at hah' hal' ⊢
  omega

/-- **The evaluation count of a rule**: at most `8 2^{Lr} 2^{Lc} (w + 1) · 2^{Li}`. -/
lemma ruleN_le_poly (Lr Lc Li w : ℕ) :
    ruleN Lr Lc Li w ≤ 8 * 2 ^ Lr * 2 ^ Lc * (w + 1) * 2 ^ Li := by
  unfold ruleN
  obtain ⟨x, hx⟩ := exists_two_pow_eq Lr
  obtain ⟨y, hy⟩ := exists_two_pow_eq Lc
  obtain ⟨z, hz⟩ := exists_two_pow_eq Li
  rw [hx, hy, hz]
  ring_nf
  omega

/-- **The size bound of a rule**: at most `40 2^{Lr} 2^{Lc} (w + 1)² (Z + 1) · 2^{Li}`. -/
lemma ruleSize_le_poly (Lr Lc Li w Z : ℕ) :
    ruleSize Lr Lc Li w Z ≤ 40 * 2 ^ Lr * 2 ^ Lc * (w + 1) ^ 2 * (Z + 1) * 2 ^ Li := by
  obtain ⟨x, hx⟩ := exists_two_pow_eq Lr
  obtain ⟨y, hy⟩ := exists_two_pow_eq Lc
  obtain ⟨z, hz⟩ := exists_two_pow_eq Li
  have hr : Lr ≤ x := by have : Lr < 2 ^ Lr := Nat.lt_two_pow_self; omega
  have hc : Lc ≤ y := by have : Lc < 2 ^ Lc := Nat.lt_two_pow_self; omega
  have hi : Li ≤ z := by have : Li < 2 ^ Li := Nat.lt_two_pow_self; omega
  unfold ruleSize
  rw [hx, hy, hz]
  ring_nf
  omega

/-- **The cost bound of the corrections of a rule of size `n`**: at most `2^{16} (n + 1)^7`. -/
lemma cbound_le_pow (n : ℕ) : CRule.cbound n ≤ 2 ^ 16 * (n + 1) ^ 7 := by
  unfold CRule.cbound CRule.eLoad cB
  ring_nf
  omega

/-! ### The leaf forms -/

section Leaf

variable {B bexp m K Lr Lc Li ah al : ℕ}

/-- The product of the three powers of two of the labels is positive. -/
lemma two_pow_prod_pos : 0 < 2 ^ Lr * 2 ^ Lc * 2 ^ Li := by positivity

/-- The label widths are below three times the product of their powers of two. -/
lemma labels_le_prod : Lr + Lc + Li ≤ 3 * (2 ^ Lr * 2 ^ Lc * 2 ^ Li) := by
  have h1 : Lr < 2 ^ Lr := Nat.lt_two_pow_self
  have h2 : Lc < 2 ^ Lc := Nat.lt_two_pow_self
  have h3 : Li < 2 ^ Li := Nat.lt_two_pow_self
  have p1 := Nat.two_pow_pos Lr
  have p2 := Nat.two_pow_pos Lc
  have p3 := Nat.two_pow_pos Li
  have e1 : 2 ^ Lr ≤ 2 ^ Lr * 2 ^ Lc * 2 ^ Li := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos p2 p3)
  have e2 : 2 ^ Lc ≤ 2 ^ Lr * 2 ^ Lc * 2 ^ Li := by
    rw [mul_comm (2 ^ Lr), mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos p1 p3)
  have e3 : 2 ^ Li ≤ 2 ^ Lr * 2 ^ Lc * 2 ^ Li :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos p1 p2)
  omega

/-- **The size of the description of a leaf-level call** (`leafSize`): at most
`2000 2^{Lr} 2^{Lc} (w + 1)² (K + 1) (bexp + m + 1) (Z + 1) · 2^{Li}`. -/
theorem leafSize_le_poly (hK : 0 < K) (Z : ℕ) :
    leafSize bexp m K Lr Lc Li ah al Z ≤
      2000 * 2 ^ Lr * 2 ^ Lc * (wd ah al K + 1) ^ 2 * (K + 1) * (bexp + m + 1) * (Z + 1) *
        2 ^ Li := by
  have h1 : ruleSize Lr Lc Li (wd ah al K) Z ≤
      40 * (2 ^ Lr * 2 ^ Lc * 2 ^ Li) * (wd ah al K + 1) ^ 2 * (Z + 1) :=
    (ruleSize_le_poly Lr Lc Li (wd ah al K) Z).trans (le_of_eq (by ring))
  have h2 := prepLen_le_wd (ah := ah) (al := al) hK
  have hw : wd ah al K + 1 ≤ (wd ah al K + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hP := two_pow_prod_pos (Lr := Lr) (Lc := Lc) (Li := Li)
  rw [show 2000 * 2 ^ Lr * 2 ^ Lc * (wd ah al K + 1) ^ 2 * (K + 1) * (bexp + m + 1) * (Z + 1) *
      2 ^ Li = 2000 * (2 ^ Lr * 2 ^ Lc * 2 ^ Li) * (wd ah al K + 1) ^ 2 * (K + 1) *
        (bexp + m + 1) * (Z + 1) by ring]
  unfold leafSize
  rw [_root_.Graded.Micro.nD_eq bexp m K]
  generalize ruleSize Lr Lc Li (wd ah al K) Z = RS at *
  generalize XorLk.prepLen ah al K = PL at *
  generalize 2 ^ Lr * 2 ^ Lc * 2 ^ Li = P at *
  generalize (wd ah al K + 1) ^ 2 = W at *
  generalize wd ah al K = w at *
  obtain ⟨p, rfl⟩ : ∃ p, P = p + 1 := ⟨P - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, W = v + 1 := ⟨W - 1, by omega⟩
  ring_nf at h1 ⊢
  omega

/-- **The evaluation count of the description of a leaf-level call** (`leafN`): at most
`21100 2^{Lr} 2^{Lc} (w + 1) (K + 1) (bexp + m + 1) · 2^{Li}`. -/
theorem leafN_le_poly (hK : 0 < K) :
    leafN bexp m K Lr Lc Li ah al ≤
      21100 * 2 ^ Lr * 2 ^ Lc * (wd ah al K + 1) * (K + 1) * (bexp + m + 1) * 2 ^ Li := by
  have h1 := callN_le_poly (ah := ah) (al := al) hK bexp m (Lr + Lc + Li)
  have h2 := ruleN_le_poly Lr Lc Li (wd ah al K)
  unfold leafN
  obtain ⟨x, hx⟩ := exists_two_pow_eq Lr
  obtain ⟨y, hy⟩ := exists_two_pow_eq Lc
  obtain ⟨z, hz⟩ := exists_two_pow_eq Li
  rw [hx, hy, hz] at h2 ⊢
  generalize callN bexp m K (Lr + Lc + Li) ah al = N1 at *
  generalize ruleN Lr Lc Li (wd ah al K) = N2 at *
  generalize wd ah al K = w at *
  ring_nf at h1 h2 ⊢
  omega

/-- **The fixed part of the cost of the description of a leaf-level call** (`leafA`): at most
`200000 (B + 1) 2^{Lr} 2^{Lc} (w + 1)² (K + 1) (bexp + m + 1) (cB Z + cd + 1) · 2^{Li}`. -/
theorem leafA_le_poly (hK : 0 < K) (Z cd : ℕ) :
    leafA B bexp m K Lr Lc Li ah al Z cd ≤
      200000 * (B + 1) * 2 ^ Lr * 2 ^ Lc * (wd ah al K + 1) ^ 2 * (K + 1) * (bexp + m + 1) *
        (cB Z + cd + 1) * 2 ^ Li := by
  have hP := two_pow_prod_pos (Lr := Lr) (Lc := Lc) (Li := Li)
  have hw : wd ah al K + 1 ≤ (wd ah al K + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hah := ah_le_wd (ah := ah) (al := al) (K := K)
  have hal := al_le_wd (ah := ah) (al := al) hK
  have hL := labels_le_prod (Lr := Lr) (Lc := Lc) (Li := Li)
  have h1 := callCost_le_poly (ah := ah) (al := al) hK B bexp m (Lr + Lc + Li) Z 0
  have h2 : ruleCost Z Lr Lc Li ah al (wd ah al K) 0 cd ≤
      100 * (2 ^ Lr * 2 ^ Lc * 2 ^ Li) * (wd ah al K + 1) ^ 2 * (cB Z + cd + 1) :=
    (ruleCost_le_poly hah hal Z Lr Lc Li 0 cd).trans (le_of_eq (by ring))
  have h3 : leafN bexp m K Lr Lc Li ah al * cB Z ≤
      21100 * (2 ^ Lr * 2 ^ Lc * 2 ^ Li) * (wd ah al K + 1) ^ 2 * (K + 1) * (bexp + m + 1) *
        cB Z := by
    refine Nat.mul_le_mul_right _ ((leafN_le_poly hK).trans ?_)
    calc 21100 * 2 ^ Lr * 2 ^ Lc * (wd ah al K + 1) * (K + 1) * (bexp + m + 1) * 2 ^ Li
        = 21100 * (2 ^ Lr * 2 ^ Lc * 2 ^ Li) * (wd ah al K + 1) * (K + 1) * (bexp + m + 1) := by
          ring
      _ ≤ _ := by gcongr
  have h4 : (Lr + Lc + Li + 2 * ah + 2 * al + 64) * cB Z ≤
      (3 * (2 ^ Lr * 2 ^ Lc * 2 ^ Li) + 4 * (wd ah al K + 1) ^ 2 + 64) * cB Z :=
    Nat.mul_le_mul_right _ (by omega)
  rw [show 200000 * (B + 1) * 2 ^ Lr * 2 ^ Lc * (wd ah al K + 1) ^ 2 * (K + 1) * (bexp + m + 1) *
      (cB Z + cd + 1) * 2 ^ Li = 200000 * (B + 1) * (2 ^ Lr * 2 ^ Lc * 2 ^ Li) *
        (wd ah al K + 1) ^ 2 * (K + 1) * (bexp + m + 1) * (cB Z + cd + 1) by ring]
  unfold leafA
  generalize callCost B bexp m K (Lr + Lc + Li) ah al Z 0 = CC at *
  generalize ruleCost Z Lr Lc Li ah al (wd ah al K) 0 cd = RC at *
  generalize leafN bexp m K Lr Lc Li ah al = LN at *
  generalize Lr + Lc + Li + 2 * ah + 2 * al + 64 = S at *
  generalize 2 ^ Lr * 2 ^ Lc * 2 ^ Li = P at *
  generalize (wd ah al K + 1) ^ 2 = W at *
  generalize bexp + m = e at *
  generalize cB Z = c at *
  obtain ⟨p, rfl⟩ : ∃ p, P = p + 1 := ⟨P - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, W = v + 1 := ⟨W - 1, by omega⟩
  ring_nf at h1 h2 h3 h4 ⊢
  omega

/-- **The work of the controller on the description of a leaf-level call** (`leafWork`): at
most `wc · 1200 (w + 1) (K + 1) (bexp + m + 1)` plus twice the cost bound of the corrections of
a rule of size `40 2^{Lr} 2^{Lc} (w + 1)² (Z + 1) · 2^{Li}` (`cbound_le_pow`) plus `9`. -/
theorem leafWork_le_poly (hK : 0 < K) (wc Z : ℕ) :
    leafWork wc bexp m K Lr Lc Li ah al Z ≤
      wc * (1200 * (wd ah al K + 1) * (K + 1) * (bexp + m + 1)) +
        2 * CRule.cbound (40 * 2 ^ Lr * 2 ^ Lc * (wd ah al K + 1) ^ 2 * (Z + 1) * 2 ^ Li) + 9 := by
  have h1 := cbound_mono (ruleSize_le_poly Lr Lc Li (wd ah al K) Z)
  have h2 : 4 * (XorLk.prepLen ah al K + K) +
      3 * (20 * _root_.Graded.Micro.nD bexp m K + 2 * m + 200 * bexp + 200) +
      6 * (wd ah al K + wd ah al K) ≤ 1200 * (wd ah al K + 1) * (K + 1) * (bexp + m + 1) := by
    have h3 := prepLen_le_wd (ah := ah) (al := al) hK
    rw [_root_.Graded.Micro.nD_eq bexp m K]
    generalize XorLk.prepLen ah al K = PL at *
    generalize wd ah al K = w at *
    ring_nf
    omega
  have h5 := Nat.mul_le_mul_left wc h2
  unfold leafWork
  omega

end Leaf

/-! ### The operand bound -/

/-- **The closed operand bound of a leaf-level call**:
`1000 · 2^{Lr + Lc + Li} (w + 1)² (K + 1) (bexp + m + B + 1)`. -/
def lfZX (B bexp m K Lr Lc Li ah al : ℕ) : ℕ :=
  1000 * 2 ^ (Lr + Lc + Li) * (wd ah al K + 1) ^ 2 * (K + 1) * (bexp + m + B + 1)

section Operand

variable {B bexp m K Lr Lc Li ah al : ℕ}

/-- The closed operand bound is monotone in the inner label width. -/
lemma lfZX_mono {Li' : ℕ} (h : Li ≤ Li') :
    lfZX B bexp m K Lr Lc Li ah al ≤ lfZX B bexp m K Lr Lc Li' ah al := by
  have h2 : 2 ^ (Lr + Lc + Li) ≤ 2 ^ (Lr + Lc + Li') :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold lfZX
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ h2)))

/-- The closed operand bound with the product of the powers of two of the labels. -/
lemma lfZX_eq : lfZX B bexp m K Lr Lc Li ah al = 1000 * (2 ^ Lr * 2 ^ Lc * 2 ^ Li) *
    (wd ah al K + 1) ^ 2 * (K + 1) * (bexp + m + B + 1) := by
  unfold lfZX
  rw [pow_add, pow_add]

/-- A sum of operands dominated by the closed operand bound: the operands of the lookups. -/
lemma lkZ_le (hK : 0 < K) :
    Lr + Lc + Li + ah + al + K + 4 * wd ah al K + 2 ^ al + 2 ^ ah + 4 ≤
      lfZX B bexp m K Lr Lc Li ah al := by
  have hah := ah_le_wd (ah := ah) (al := al) (K := K)
  have hal := al_le_wd (ah := ah) (al := al) hK
  have h2ah := XorLk.two_pow_le_wd ah al K
  have h2al := two_pow_al_le_wd (ah := ah) (al := al) hK
  have hL := labels_le_prod (Lr := Lr) (Lc := Lc) (Li := Li)
  have hP := two_pow_prod_pos (Lr := Lr) (Lc := Lc) (Li := Li)
  rw [lfZX_eq]
  generalize 2 ^ Lr * 2 ^ Lc * 2 ^ Li = P at *
  generalize 2 ^ al = A' at *
  generalize 2 ^ ah = A at *
  generalize wd ah al K = w at *
  obtain ⟨p, rfl⟩ : ∃ p, P = p + 1 := ⟨P - 1, by omega⟩
  ring_nf at hL ⊢
  omega

/-- A sum of operands dominated by the closed operand bound: the operands of the interpreter. -/
lemma decZ_le :
    K + 4 * m + 5 + stepLen (Prog.k2 bexp) m * K + K + B + 4 * bexp + 8 +
        (K + m + _root_.Graded.Micro.nD bexp m K + 8 * bexp + 8 * m + B + 40) ≤
      lfZX B bexp m K Lr Lc Li ah al := by
  have hP := two_pow_prod_pos (Lr := Lr) (Lc := Lc) (Li := Li)
  rw [lfZX_eq, _root_.Graded.Micro.nD_eq bexp m K, stepLen, Prog.k2]
  generalize 2 ^ Lr * 2 ^ Lc * 2 ^ Li = P at *
  obtain ⟨p, rfl⟩ : ∃ p, P = p + 1 := ⟨P - 1, by omega⟩
  ring_nf
  omega

/-- A sum of operands dominated by the closed operand bound: six times the wires of the selected
leaf call. -/
lemma wiresZ_le (hK : 0 < K) :
    6 * Rk.card (_root_.Graded.Level.Lf.LfW bexp m K Lr Lc Li ah al) + 6 * K + 2 ≤
      lfZX B bexp m K Lr Lc Li ah al := by
  have hah := ah_le_wd (ah := ah) (al := al) (K := K)
  have hal := al_le_wd (ah := ah) (al := al) hK
  have h2al := two_pow_al_le_wd (ah := ah) (al := al) hK
  have hL := labels_le_prod (Lr := Lr) (Lc := Lc) (Li := Li)
  have hP := two_pow_prod_pos (Lr := Lr) (Lc := Lc) (Li := Li)
  have p1 := Nat.two_pow_pos Lr
  have p2 := Nat.two_pow_pos Lc
  have p3 := Nat.two_pow_pos Li
  have e1 : 2 ^ Lr * 2 ^ Li ≤ 2 ^ Lr * 2 ^ Lc * 2 ^ Li := by
    rw [mul_right_comm]; exact Nat.le_mul_of_pos_right _ p2
  have e2 : 2 ^ Lr ≤ 2 ^ Lr * 2 ^ Lc * 2 ^ Li := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos p2 p3)
  have e3 : 2 ^ Lc ≤ 2 ^ Lr * 2 ^ Lc * 2 ^ Li := by
    rw [mul_comm (2 ^ Lr), mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos p1 p3)
  have e4 : 2 ^ Lc * (wd ah al K + wd ah al K + 1) ≤
      2 ^ Lr * 2 ^ Lc * 2 ^ Li * (wd ah al K + wd ah al K + 1) := Nat.mul_le_mul_right _ e3
  have hnF : _root_.Graded.Micro.nF bexp = 2 * bexp := _root_.Graded.Micro.length_flagGates bexp
  rw [card_LfW bexp m K Lr Lc Li ah al, card_RoX K Lr Lc Li ah al,
    _root_.Graded.Micro.tL_eq (bexp := bexp) (m := m) (K := K), hnF,
    _root_.Graded.Micro.nD_eq bexp m K, lfZX_eq]
  generalize 2 ^ Lr * 2 ^ Lc * 2 ^ Li = P at *
  generalize 2 ^ Lr * 2 ^ Li = XZ at *
  generalize 2 ^ Lr = X at *
  generalize 2 ^ Lc = Y at *
  generalize 2 ^ al = A' at *
  generalize wd ah al K = w at *
  obtain ⟨p, rfl⟩ : ∃ p, P = p + 1 := ⟨P - 1, by omega⟩
  ring_nf at hL e1 e2 e3 e4 ⊢
  omega

/-- The product of the low and high address counts is dominated by the closed operand bound. -/
lemma two_pow_addr_le (hK : 0 < K) : 2 ^ (ah + al) ≤ lfZX B bexp m K Lr Lc Li ah al := by
  have h2ah := XorLk.two_pow_le_wd ah al K
  have h2al := two_pow_al_le_wd (ah := ah) (al := al) hK
  have hP := two_pow_prod_pos (Lr := Lr) (Lc := Lc) (Li := Li)
  calc 2 ^ (ah + al) = 2 ^ ah * 2 ^ al := pow_add _ _ _
    _ ≤ wd ah al K * wd ah al K := Nat.mul_le_mul h2ah h2al
    _ ≤ lfZX B bexp m K Lr Lc Li ah al := by
      rw [lfZX_eq]
      generalize 2 ^ Lr * 2 ^ Lc * 2 ^ Li = P at *
      generalize wd ah al K = w
      obtain ⟨p, rfl⟩ : ∃ p, P = p + 1 := ⟨P - 1, by omega⟩
      ring_nf
      omega

/-- **The operand condition of a leaf-level call from one closed bound**: `LfZ` holds as soon as
`lfZX < 2^Z` (for `0 < K`), e.g. for `Z = Nat.size (lfZX …)`. -/
theorem lfZ_of_lt (hK : 0 < K) {Z : ℕ} (h : lfZX B bexp m K Lr Lc Li ah al < 2 ^ Z) :
    LfZ B bexp m K Lr Lc Li ah al Z := by
  have hZ : ah + al < Z := lt_of_two_pow_lt ((two_pow_addr_le hK).trans_lt h)
  have h1 := (wiresZ_le (B := B) hK).trans_lt h
  have h2 := (lkZ_le (B := B) (Lr := Lr) (Lc := Lc) (Li := Li) hK).trans_lt h
  have h3 := (decZ_le (B := B) (Lr := Lr) (Lc := Lc) (Li := Li) (ah := ah) (al := al)).trans_lt h
  unfold LfZ XorLk.LkZ Micro.LeafZ Micro.DecZ
  refine ⟨h1, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, hZ⟩

end Operand

end PrgLeaf

end Gen

end Graded
