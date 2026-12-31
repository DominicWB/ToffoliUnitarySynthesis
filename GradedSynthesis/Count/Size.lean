import GradedSynthesis.Count.Step

/-!
# The tower counts for descriptions: the description size of the tower

With a split caller label of `lz` undecoded and `lw` decoded wires, the description size of one
invocation of a tower level is at most `A · 2^lz · 2^lw` (`MulLe`): corrections and loads that
read the whole label are described per label value. This file computes `A` level by level
(`towerAffS`, `tower_scost_le`) and compares it with the coefficient `b` of the non-Clifford cost
(`towerAffS_le`): along the tower both grow by the factor `12 |cs| 2^{|PSG|}`, and the remaining
per-level terms are polynomials in the parameters of the level, which are bounded by the cost
coefficients of the level (`towerX`, monotone along the tower). Hence
`A ≤ 1000 (X + 1)³ · b` with `X` and `b` the cost coefficients of the top level.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Count

open Node Call Prog LeafCall Tower

/-- A bound `A · 2^lz · 2^lw`. -/
def MulLe (g : ℕ → ℕ → ℝ) (A : ℝ) : Prop := ∀ lz lw, g lz lw ≤ A * (2 ^ lz * 2 ^ lw)

/-- The polynomial of the comparison. -/
noncomputable def Φs (X : ℝ) : ℝ := 1000 * (X + 1) ^ 3

lemma Φs_mono {X Y : ℝ} (hX : 0 ≤ X) (h : X ≤ Y) : Φs X ≤ Φs Y := by
  unfold Φs
  have : (X + 1) ^ 3 ≤ (Y + 1) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  linarith

lemma Φs_nonneg {X : ℝ} (hX : 0 ≤ X) : 0 ≤ Φs X := by unfold Φs; positivity

lemma one_le_uv (lz lw : ℕ) : (1 : ℝ) ≤ 2 ^ lz * 2 ^ lw :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))

lemma u_le_uv (lz lw : ℕ) : (2 : ℝ) ^ lz ≤ 2 ^ lz * 2 ^ lw :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

lemma v_le_uv (lz lw : ℕ) : (2 : ℝ) ^ lw ≤ 2 ^ lz * 2 ^ lw :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

/-- `Σ x³ ≤ (Σ x)³` for nonnegative `x`. -/
lemma sum_cube_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i ∈ s, x i ^ 3 ≤ (∑ i ∈ s, x i) ^ 3 := by
  have hS : ∀ i ∈ s, x i ≤ ∑ k ∈ s, x k := fun i hi =>
    Finset.single_le_sum (fun k _ => hx k) hi
  calc ∑ i ∈ s, x i ^ 3 ≤ ∑ i ∈ s, x i * (∑ k ∈ s, x k) ^ 2 :=
        Finset.sum_le_sum fun i hi => by
          have h1 := hS i hi
          have h0 := hx i
          have h2 : x i ^ 2 ≤ (∑ k ∈ s, x k) ^ 2 := pow_le_pow_left₀ h0 h1 2
          nlinarith
    _ = (∑ i ∈ s, x i) ^ 3 := by rw [← Finset.sum_mul]; ring

/-- `n x ≤ (n x)³`-type bound for a natural factor: `n y³ ≤ (n y)³` for `y ≥ 0`. -/
lemma nat_mul_cube_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : (n : ℝ) * y ^ 3 ≤ ((n : ℝ) * y) ^ 3 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
    have h3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ h1 (by norm_num)
    have : ((n : ℝ) * y) ^ 3 = (n : ℝ) ^ 3 * y ^ 3 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-! ### The graded node's description size -/

section Node

variable (h j : ℕ) (CW CD : Type) [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- The constant part of one time slot (description size). -/
noncomputable def sstepK : ℝ :=
  3 * (scLam h j + (4 * Fintype.card (WN h j CW) + 13)) + 21 +
    2 * (19 * (h + 1) + 46 + 10 * 2 ^ (h + 1 + 3) + 8 * Fintype.card (WN h j CW))

lemma sstepK_nonneg : 0 ≤ sstepK h j CW := by unfold sstepK scLam; positivity

lemma sstepK_le : sstepK h j CW ≤ 10 * stepK h j CW := by
  unfold sstepK stepK scLam tcLam
  have h1 : (0 : ℝ) ≤ 2 ^ (h + 1 + 3) := by positivity
  have h2 : (0 : ℝ) ≤ Fintype.card (WN h j CW) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  linarith

lemma stepK_nonneg : 0 ≤ stepK h j CW := by unfold stepK tcLam; positivity

lemma wstepK_nonneg : 0 ≤ wstepK h j CW := by unfold wstepK wcLam; positivity

lemma gnodeScost_eq (n : ℕ) (Evc : Type) [Fintype Evc] (wc : Evc → ℕ) (sC : ℝ) (nb lz lw : ℕ) :
    gnodeScost h j CW CD n Evc wc sC nb lz lw =
      3 * n * sC + n * sstepK h j CW + 36 * n * (∑ e, (wc e : ℝ)) + 22 * libK h j CD nb +
        72 * 2 ^ lw + 28 * 2 ^ lz + (32 * libK h j CD nb + 8) * (2 ^ lz * 2 ^ lw) +
        4 * libK h j CD nb * 2 ^ lz := by
  unfold gnodeScost scStepG scWordG sstepK libK
  rw [show (2 : ℝ) ^ (lw + 2) = 4 * 2 ^ lw by rw [pow_add]; norm_num; ring]
  push_cast
  ring

/-- The constant of a graded node's description size. -/
noncomputable def nodeSK (n : ℕ) (Evc : Type) [Fintype Evc] (wc : Evc → ℕ) (nb : ℕ) : ℝ :=
  n * sstepK h j CW + 36 * n * (∑ e, (wc e : ℝ)) + 60 * libK h j CD nb + 200

lemma gnodeScost_le (n : ℕ) (Evc : Type) [Fintype Evc] (wc : Evc → ℕ) {sC A : ℝ} (hsC : sC ≤ A)
    (nb lz lw : ℕ) :
    gnodeScost h j CW CD n Evc wc sC nb lz lw ≤
      3 * n * A + nodeSK h j CW CD n Evc wc nb * (2 ^ lz * 2 ^ lw) := by
  rw [gnodeScost_eq]
  unfold nodeSK
  have hU := one_le_uv lz lw
  have hu := u_le_uv lz lw
  have hv := v_le_uv lz lw
  have hL := libK_nonneg h j CD nb
  have hS := sstepK_nonneg h j CW
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hsum : (0 : ℝ) ≤ ∑ e, (wc e : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  nlinarith [mul_nonneg hn (sub_nonneg.2 hsC), mul_nonneg (mul_nonneg hn hS) (sub_nonneg.2 hU),
    mul_nonneg (mul_nonneg hn hsum) (sub_nonneg.2 hU), mul_nonneg hL (sub_nonneg.2 hU),
    mul_nonneg hL (sub_nonneg.2 hu)]

end Node

/-! ### The large leaf -/

section Leaf

variable (bexp m K h j : ℕ) (cs : List (Fin h → Bool)) (nb ah al : ℕ)

/-- The coefficient of a fed call's description size. -/
noncomputable def leafSL : ℝ :=
  2 * (2 * 2 ^ ah + 2 * 2 ^ al + 1) + 4 * (wd ah al K : ℝ) +
    (2 * (2 ^ al * K) + 22 * ((Micro.ipL bexp m K).length : ℝ)) +
    12 * (wd ah al K : ℝ) + 320 * (2 * (wd ah al K : ℝ) + 1) ^ 3

lemma leafSL_nonneg : 0 ≤ leafSL bexp m K ah al := by unfold leafSL; positivity

lemma sCL_le (lz lw : ℕ) :
    (sCL bexp m K ah al lz lw : ℝ) ≤ leafSL bexp m K ah al * (2 ^ lz * 2 ^ lw) := by
  unfold sCL leafSL
  have hU := one_le_uv lz lw
  have hu := u_le_uv lz lw
  have hv := v_le_uv lz lw
  have h4 : ((2 : ℝ) ^ lz + 1) * (2 ^ lw + 1) ≤ 4 * (2 ^ lz * 2 ^ lw) := by nlinarith
  set w := wd ah al K with hwd
  set L := (Micro.ipL bexp m K).length with hLd
  push_cast
  have e1 : ((w : ℝ) + w + 1) = 2 * w + 1 := by ring
  rw [e1, pow_succ 2 ah, pow_succ 2 al]
  have hw : (0 : ℝ) ≤ (2 * (w : ℝ) + 1) ^ 3 := by positivity
  have hP : (0 : ℝ) ≤ 2 * (2 * 2 ^ ah + 2 * 2 ^ al + 1) + 4 * (w : ℝ) +
      (2 * (2 ^ al * K) + 22 * (L : ℝ)) + 12 * (w : ℝ) := by
    positivity
  nlinarith [mul_nonneg hP (sub_nonneg.2 hU), mul_le_mul_of_nonneg_left h4 hw]

/-- The coefficient of the large leaf's description size. -/
noncomputable def leafAffS : ℝ :=
  3 * cs.length * leafSL bexp m K ah al +
    nodeSK h j (Prog.LW m) (Fin bexp) cs.length (Fin 2) (fun _ => wd ah al K) nb + 8

lemma leafScost_le : MulLe (leafScost bexp m K h j cs nb ah al) (leafAffS bexp m K h j cs nb ah al) := by
  intro lz lw
  unfold leafScost leafAffS
  have h1 := gnodeScost_le h j (Prog.LW m) (Fin bexp) cs.length (Fin 2) (fun _ => wd ah al K)
    (sCL_le bexp m K ah al lz lw) nb lz lw
  have hu := u_le_uv lz lw
  have hv := v_le_uv lz lw
  nlinarith

end Leaf

/-! ### A coded graded node level -/

section Coded

variable (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT)

/-- The constant of a coded call's own description size. -/
noncomputable def codedSE : ℝ :=
  26 + 2 * (nGrp S.M S.q : ℝ) + ∑ e, (4 * C.width e : ℝ) +
    (S.q * S.q + 2 * S.q) * ∑ t, (4 * (hT.tw t : ℝ)) +
    2 * (2 * (S.h * S.qt) + S.ng * nGrp S.M S.q + 2 * (S.qt * (2 * S.h + 3 * S.ng))) +
    6 * (S.R * S.qt) + 64 * (2 * (S.R * S.qt) + 1) ^ 3 +
    (S.q * S.q + 2 * S.q) * ∑ t, (6 + 18 * (hT.tw t : ℝ) + 64 * (2 * hT.tw t + 1) ^ 3)

lemma codedSextra_le (P lz lw : ℕ) :
    codedSextra C hT S lz (lw + 2) P ≤ codedSE C hT S * (2 ^ P * (2 ^ lz * 2 ^ lw)) := by
  have hU1 := one_le_uv lz lw
  have hp1 : (1 : ℝ) ≤ 2 ^ P := one_le_pow₀ (by norm_num)
  have hPp : (P : ℝ) ≤ 2 ^ P := by exact_mod_cast (Nat.lt_two_pow_self).le
  set U := (2 : ℝ) ^ P * (2 ^ lz * 2 ^ lw) with hUdef
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le hp1 hU1
  have hpU : (2 : ℝ) ^ P ≤ U := le_mul_of_one_le_right (by positivity) hU1
  have huU : (2 : ℝ) ^ lz ≤ U := (u_le_uv lz lw).trans (le_mul_of_one_le_left (by positivity) hp1)
  have hvpU : (2 : ℝ) ^ lw * 2 ^ P ≤ U := by
    rw [hUdef]
    have := u_le_uv lz lw
    have h1 : (1 : ℝ) ≤ 2 ^ lz := one_le_pow₀ (by norm_num)
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) lw, pow_pos (by norm_num : (0 : ℝ) < 2) P]
  have hst : ∀ t, Parity.stepSz lz (lw + 2 + P) P (hT.tw t) ≤
      (6 + 18 * (hT.tw t : ℝ) + 64 * (2 * hT.tw t + 1) ^ 3) * U := by
    intro t
    unfold Parity.stepSz
    rw [show (2 : ℝ) ^ (lw + 2 + P) = 4 * (2 ^ lw * 2 ^ P) by rw [pow_add, pow_add]; ring]
    have hw : (0 : ℝ) ≤ hT.tw t := Nat.cast_nonneg _
    have hc : (0 : ℝ) ≤ (2 * hT.tw t + 1) ^ 3 := by positivity
    have e1 : 16 * (2 * (hT.tw t : ℝ) + 1) ^ 3 * 2 ^ lz * (4 * (2 ^ lw * 2 ^ P)) =
        64 * (2 * (hT.tw t : ℝ) + 1) ^ 3 * U := by rw [hUdef]; ring
    rw [e1]
    nlinarith [mul_nonneg hw (sub_nonneg.2 hU)]
  have hsum : ∑ t, Parity.stepSz lz (lw + 2 + P) P (hT.tw t) ≤
      (∑ t, (6 + 18 * (hT.tw t : ℝ) + 64 * (2 * hT.tw t + 1) ^ 3)) * U := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t _ => hst t
  have hQ : (0 : ℝ) ≤ S.q * S.q + 2 * S.q := by positivity
  have hsum' := mul_le_mul_of_nonneg_left hsum hQ
  unfold codedSextra codedSE
  rw [show (2 : ℝ) ^ (lw + 2) = 4 * 2 ^ lw by rw [pow_add]; norm_num; ring]
  have e2 : 16 * (2 * ((S.R : ℝ) * S.qt) + 1) ^ 3 * 2 ^ lz * (4 * 2 ^ lw * 2 ^ P) =
      64 * (2 * ((S.R : ℝ) * S.qt) + 1) ^ 3 * U := by rw [hUdef]; ring
  rw [e2]
  have hA : (0 : ℝ) ≤ ∑ e, (4 * C.width e : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hB : (0 : ℝ) ≤ (S.q * S.q + 2 * S.q) * ∑ t, (4 * (hT.tw t : ℝ)) :=
    mul_nonneg hQ (Finset.sum_nonneg fun _ _ => by positivity)
  have hC : (0 : ℝ) ≤ 2 * (2 * (S.h * S.qt) + S.ng * nGrp S.M S.q +
      2 * (S.qt * (2 * S.h + 3 * S.ng))) := by positivity
  have hD : (0 : ℝ) ≤ 6 * (S.R * S.qt) := by positivity
  have hG : (0 : ℝ) ≤ (nGrp S.M S.q : ℝ) := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ (S.q * S.q + 2 * S.q) *
      ∑ t, (6 + 18 * (hT.tw t : ℝ) + 64 * (2 * hT.tw t + 1) ^ 3) :=
    mul_nonneg hQ (Finset.sum_nonneg fun _ _ => by positivity)
  have hvp : (2 : ℝ) ^ lw * 2 ^ P = 2 ^ lw * 2 ^ P := rfl
  nlinarith [mul_nonneg hA (sub_nonneg.2 hU), mul_nonneg hB (sub_nonneg.2 hU),
    mul_nonneg hC (sub_nonneg.2 hU), mul_nonneg hD (sub_nonneg.2 hU),
    mul_nonneg hG (sub_nonneg.2 hpU), mul_assoc (2 : ℝ) (2 ^ lw) (2 ^ P)]

lemma codedScost_le {A : ℝ} (hA : MulLe C.scost A) (P lz lw : ℕ) :
    codedScost C hT S lz (lw + 2) P ≤ (4 * A + codedSE C hT S) * 2 ^ P * (2 ^ lz * 2 ^ lw) := by
  unfold codedScost
  have h1 := hA lz (lw + 2 + P)
  have h2 := codedSextra_le C hT S P lz lw
  have e1 : (2 : ℝ) ^ (lw + 2 + P) = 4 * 2 ^ P * 2 ^ lw := by rw [pow_add, pow_add]; ring
  rw [e1] at h1
  have e2 : A * (2 ^ lz * (4 * 2 ^ P * 2 ^ lw)) = 4 * A * 2 ^ P * (2 ^ lz * 2 ^ lw) := by ring
  have e3 : codedSE C hT S * (2 ^ P * (2 ^ lz * 2 ^ lw)) =
      codedSE C hT S * 2 ^ P * (2 ^ lz * 2 ^ lw) := by ring
  have e4 : (4 * A + codedSE C hT S) * 2 ^ P * (2 ^ lz * 2 ^ lw) =
      4 * A * 2 ^ P * (2 ^ lz * 2 ^ lw) + codedSE C hT S * 2 ^ P * (2 ^ lz * 2 ^ lw) := by ring
  rw [e2] at h1
  rw [e3] at h2
  rw [e4]
  linarith

variable (h j : ℕ) (hM : S.M = Fintype.card (AltG h j)) (nb : ℕ)

/-- **The description-size coefficient of a coded graded node level.** -/
noncomputable def nodeAffS (A : ℝ) : ℝ :=
  3 * (Sec2.colList h).reverse.length * ((4 * A + codedSE C hT S) * 2 ^ Fintype.card (PSG h j)) +
    nodeSK h j C.W C.Dw (Sec2.colList h).reverse.length Unit (fun _ => S.R * S.qt) nb

lemma nodeScost_le {A : ℝ} (hA : MulLe C.scost A) :
    MulLe (gnodeLevelCoded C hT S h j hM nb).scost (nodeAffS C hT S h j nb A) := by
  intro lz lw
  show gnodeScost h j C.W C.Dw (Sec2.colList h).reverse.length Unit (fun _ => S.R * S.qt)
    (codedScost C hT S lz (lw + 2) (Fintype.card (PSG h j))) nb lz lw ≤ _
  refine (gnodeScost_le h j C.W C.Dw _ Unit _ (codedScost_le C hT S hA _ lz lw) nb lz lw).trans
    (le_of_eq ?_)
  unfold nodeAffS
  ring

end Coded

/-! ### The parameters of a level are bounded by its cost coefficients -/

section Compare

variable (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT) (h j nb : ℕ)

/-- The cost coefficients of one coded call over a child with coefficients `f` (non-Clifford)
and `g` (width). -/
noncomputable def codedY (f g : Aff) (P : ℕ) : ℝ :=
  (codedAffT C hT S f P).a + (codedAffT C hT S f P).c + (codedAffW C hT S g P).c

/-- The parameter volume of a coded node level. -/
noncomputable def nodeX (f g : Aff) : ℝ :=
  (nodeAffT C hT S h j nb f).a + (nodeAffT C hT S h j nb f).c + (nodeAffW C hT S h j nb g).c

lemma nodeX_eq (f g : Aff) : nodeX C hT S h j nb f g =
    3 * ((Sec2.colList h).reverse.length : ℝ) * codedY C hT S f g (Fintype.card (PSG h j)) +
      ((Sec2.colList h).reverse.length : ℝ) * stepK h j C.W +
      12 * ((Sec2.colList h).reverse.length : ℝ) * ((S.R * S.qt : ℕ) : ℝ) +
      ((Sec2.colList h).reverse.length : ℝ) * wstepK h j C.W + 23 + 12 * libK h j C.Dw nb := by
  unfold nodeX codedY nodeAffT nodeAffW
  ring

lemma one_le_ncol (h : ℕ) : (1 : ℝ) ≤ ((Sec2.colList h).reverse.length : ℝ) := by
  have : 1 ≤ (Sec2.colList h).reverse.length := by
    rw [show (Sec2.colList h).reverse = csOf h from rfl, length_csOf]; exact Nat.one_le_two_pow
  exact_mod_cast this

lemma codedY_ge (f g : Aff) (hfa : 0 ≤ f.a) (hfc : 0 ≤ f.c) (hgc : 0 ≤ g.c) (P : ℕ) :
    f.a + f.c + g.c + 4 * ((S.R : ℝ) * S.qt) +
      2 * ((S.q * S.q + 2 * S.q : ℝ) * ∑ t, (2 * (hT.tw t : ℝ) + 1)) +
      8 * ((S.qt : ℝ) * S.ng) + 12 * ((S.q * S.q + 2 * S.q : ℝ) * ∑ t, (hT.tw t : ℝ)) +
      ∑ e, (4 * C.width e : ℝ) + 2 * ((S.h : ℝ) * S.qt) + S.ng + nGrp S.M S.q ≤
      codedY C hT S f g P := by
  unfold codedY codedAffT codedAffW
  have h1 : (0 : ℝ) ≤ (S.h : ℝ) * Nat.clog 2 S.R := by positivity
  have h2 : (0 : ℝ) ≤ 2 ^ P := by positivity
  have h3 : (0 : ℝ) ≤ P := by positivity
  have h4 : (0 : ℝ) ≤ ∑ t, (hT.tw t : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ (S.q * S.q + 2 * S.q : ℝ) * ∑ t, (hT.tw t : ℝ) := by positivity
  have h6 : (0 : ℝ) ≤ (S.R : ℝ) * S.qt := by positivity
  nlinarith

lemma codedY_le_nodeX (f g : Aff) (hfa : 0 ≤ f.a) (hfc : 0 ≤ f.c) (hgc : 0 ≤ g.c) :
    codedY C hT S f g (Fintype.card (PSG h j)) ≤ nodeX C hT S h j nb f g := by
  rw [nodeX_eq]
  have hn := one_le_ncol h
  have hY : 0 ≤ codedY C hT S f g (Fintype.card (PSG h j)) := by
    have := codedY_ge C hT S f g hfa hfc hgc (Fintype.card (PSG h j))
    have : (0 : ℝ) ≤ f.a + f.c + g.c + 4 * ((S.R : ℝ) * S.qt) +
      2 * ((S.q * S.q + 2 * S.q : ℝ) * ∑ t, (2 * (hT.tw t : ℝ) + 1)) +
      8 * ((S.qt : ℝ) * S.ng) + 12 * ((S.q * S.q + 2 * S.q : ℝ) * ∑ t, (hT.tw t : ℝ)) +
      ∑ e, (4 * C.width e : ℝ) + 2 * ((S.h : ℝ) * S.qt) + S.ng + nGrp S.M S.q := by positivity
    linarith
  have := stepK_nonneg h j C.W
  have := wstepK_nonneg h j C.W
  have := libK_nonneg h j C.Dw nb
  have h0 : (0 : ℝ) ≤ ((Sec2.colList h).reverse.length : ℝ) * stepK h j C.W := by positivity
  have h0' : (0 : ℝ) ≤ ((Sec2.colList h).reverse.length : ℝ) * wstepK h j C.W := by positivity
  have h0'' : (0 : ℝ) ≤ 12 * ((Sec2.colList h).reverse.length : ℝ) * ((S.R * S.qt : ℕ) : ℝ) := by
    positivity
  nlinarith

/-- The parameter volume grows along the tower. -/
lemma nodeX_mono (f g : Aff) (hfa : 0 ≤ f.a) (hfc : 0 ≤ f.c) (hgc : 0 ≤ g.c) :
    f.a + f.c + g.c ≤ nodeX C hT S h j nb f g := by
  have h1 := codedY_ge C hT S f g hfa hfc hgc (Fintype.card (PSG h j))
  have h2 := codedY_le_nodeX C hT S h j nb f g hfa hfc hgc
  have : (0 : ℝ) ≤ 4 * ((S.R : ℝ) * S.qt) +
      2 * ((S.q * S.q + 2 * S.q : ℝ) * ∑ t, (2 * (hT.tw t : ℝ) + 1)) +
      8 * ((S.qt : ℝ) * S.ng) + 12 * ((S.q * S.q + 2 * S.q : ℝ) * ∑ t, (hT.tw t : ℝ)) +
      ∑ e, (4 * C.width e : ℝ) + 2 * ((S.h : ℝ) * S.qt) + S.ng + nGrp S.M S.q := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- **The own description size of a coded call is bounded by the parameter volume.** -/
lemma codedSE_le (f g : Aff) (hfa : 0 ≤ f.a) (hfc : 0 ≤ f.c) (hgc : 0 ≤ g.c) :
    codedSE C hT S ≤ 8 * Φs (nodeX C hT S h j nb f g) := by
  set X := nodeX C hT S h j nb f g with hX
  have hY := codedY_ge C hT S f g hfa hfc hgc (Fintype.card (PSG h j))
  have hYX := codedY_le_nodeX C hT S h j nb f g hfa hfc hgc
  rw [← hX] at hYX
  set Q : ℝ := S.q * S.q + 2 * S.q with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hRq : (0 : ℝ) ≤ (S.R : ℝ) * S.qt := by positivity
  have hqn : (0 : ℝ) ≤ (S.qt : ℝ) * S.ng := by positivity
  have hhq : (0 : ℝ) ≤ (S.h : ℝ) * S.qt := by positivity
  have hng : (0 : ℝ) ≤ S.ng := Nat.cast_nonneg _
  have hgr : (0 : ℝ) ≤ nGrp S.M S.q := Nat.cast_nonneg _
  have hW : (0 : ℝ) ≤ ∑ e, (4 * C.width e : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hs1 : (0 : ℝ) ≤ ∑ t, (hT.tw t : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hQs : 0 ≤ Q * ∑ t, (hT.tw t : ℝ) := mul_nonneg hQ0 hs1
  have ha20 : 0 ≤ Q * ∑ t, (2 * (hT.tw t : ℝ) + 1) :=
    mul_nonneg hQ0 (Finset.sum_nonneg fun _ _ => by positivity)
  have hfg : 0 ≤ f.a + f.c + g.c := by linarith
  have hX0 : 0 ≤ X := by linarith
  -- individual parameters
  have p1 : (S.R : ℝ) * S.qt ≤ X := by linarith
  have p2 : Q * ∑ t, (2 * (hT.tw t : ℝ) + 1) ≤ X := by linarith
  have p3 : (S.qt : ℝ) * S.ng ≤ X := by linarith
  have p4 : Q * ∑ t, (hT.tw t : ℝ) ≤ X := by linarith
  have p5 : ∑ e, (4 * C.width e : ℝ) ≤ X := by linarith
  have p6 : (S.h : ℝ) * S.qt ≤ X := by linarith
  have p7 : (S.ng : ℝ) ≤ X := by linarith
  have p8 : (nGrp S.M S.q : ℝ) ≤ X := by linarith
  have p78 : (S.ng : ℝ) * nGrp S.M S.q ≤ X * X := mul_le_mul p7 p8 hgr hX0
  -- the cubic terms
  have c1 : (2 * ((S.R : ℝ) * S.qt) + 1) ^ 3 ≤ (2 * X + 1) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hsum4 : ∑ t, (4 * (hT.tw t : ℝ)) = 4 * ∑ t, (hT.tw t : ℝ) := by rw [Finset.mul_sum]
  have hpt : ∀ t, (6 + 18 * (hT.tw t : ℝ) + 64 * (2 * hT.tw t + 1) ^ 3) ≤
      9 * (2 * (hT.tw t : ℝ) + 1) + 64 * (2 * hT.tw t + 1) ^ 3 := fun t => by
    have : (0 : ℝ) ≤ hT.tw t := Nat.cast_nonneg _
    linarith
  have hsum6 : ∑ t, (6 + 18 * (hT.tw t : ℝ) + 64 * (2 * hT.tw t + 1) ^ 3) ≤
      9 * ∑ t, (2 * (hT.tw t : ℝ) + 1) + 64 * ∑ t, (2 * (hT.tw t : ℝ) + 1) ^ 3 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => hpt t
  have hcube : Q * ∑ t, (2 * (hT.tw t : ℝ) + 1) ^ 3 ≤ (Q * ∑ t, (2 * (hT.tw t : ℝ) + 1)) ^ 3 := by
    have e1 : Q = ((S.q * S.q + 2 * S.q : ℕ) : ℝ) := by rw [hQ]; push_cast; ring
    have h1 := sum_cube_le Finset.univ (fun t => 2 * (hT.tw t : ℝ) + 1) (fun t => by positivity)
    have h2 := nat_mul_cube_le (S.q * S.q + 2 * S.q) (y := ∑ t, (2 * (hT.tw t : ℝ) + 1))
      (Finset.sum_nonneg fun t _ => by positivity)
    rw [← e1] at h2
    calc Q * ∑ t, (2 * (hT.tw t : ℝ) + 1) ^ 3 ≤ Q * (∑ t, (2 * (hT.tw t : ℝ) + 1)) ^ 3 :=
          mul_le_mul_of_nonneg_left h1 hQ0
      _ ≤ (Q * ∑ t, (2 * (hT.tw t : ℝ) + 1)) ^ 3 := h2
  have c2 : (Q * ∑ t, (2 * (hT.tw t : ℝ) + 1)) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ ha20 p2 3
  have hlast : Q * ∑ t, (6 + 18 * (hT.tw t : ℝ) + 64 * (2 * hT.tw t + 1) ^ 3) ≤
      9 * (Q * ∑ t, (2 * (hT.tw t : ℝ) + 1)) + 64 * X ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left hsum6 hQ0
    have e2 : Q * (9 * ∑ t, (2 * (hT.tw t : ℝ) + 1) + 64 * ∑ t, (2 * (hT.tw t : ℝ) + 1) ^ 3) =
        9 * (Q * ∑ t, (2 * (hT.tw t : ℝ) + 1)) + 64 * (Q * ∑ t, (2 * (hT.tw t : ℝ) + 1) ^ 3) := by
      ring
    rw [e2] at h1
    linarith
  unfold codedSE Φs
  rw [← hQ, hsum4]
  have hX3 : (2 * X + 1) ^ 3 ≤ 8 * (X + 1) ^ 3 := by nlinarith [sq_nonneg X]
  have hXX : 0 ≤ X * X := mul_nonneg hX0 hX0
  have hX2 : 0 ≤ X ^ 2 := pow_nonneg hX0 2
  have hX3' : 0 ≤ X ^ 3 := pow_nonneg hX0 3
  have e3 : Q * (4 * ∑ t, (hT.tw t : ℝ)) = 4 * (Q * ∑ t, (hT.tw t : ℝ)) := by ring
  rw [e3]
  have e5 : (8 : ℝ) * (1000 * (X + 1) ^ 3) = 8000 * (X + 1) ^ 3 := by ring
  rw [e5]
  have hfin : 2 * (2 * ((S.h : ℝ) * S.qt) + (S.ng : ℝ) * nGrp S.M S.q +
      2 * ((S.qt : ℝ) * (2 * S.h + 3 * S.ng))) ≤ 12 * X + 2 * (X * X) + 12 * X := by
    have : 2 * (2 * ((S.h : ℝ) * S.qt) + (S.ng : ℝ) * nGrp S.M S.q +
        2 * ((S.qt : ℝ) * (2 * S.h + 3 * S.ng))) =
        12 * ((S.h : ℝ) * S.qt) + 2 * ((S.ng : ℝ) * nGrp S.M S.q) + 12 * ((S.qt : ℝ) * S.ng) := by
      ring
    rw [this]
    linarith only [p6, p78, p3]
  have hcub : 64 * (2 * ((S.R : ℝ) * S.qt) + 1) ^ 3 ≤ 512 * (X + 1) ^ 3 := by
    linarith only [c1, hX3]
  have hfinal : 26 + 2 * X + X + 4 * X + (12 * X + 2 * (X * X) + 12 * X) + 6 * X +
      512 * (X + 1) ^ 3 + (9 * X + 64 * X ^ 3) ≤ 8000 * (X + 1) ^ 3 := by
    linarith only [hX0, hX2, hX3', hXX]
  linarith only [p8, p5, p4, hfin, p1, hcub, hlast, p2, hfinal]

/-- **The node constant of a coded level is bounded by the parameter volume.** -/
lemma nodeSK_le (f g : Aff) (hfa : 0 ≤ f.a) (hfc : 0 ≤ f.c) (hgc : 0 ≤ g.c) :
    nodeSK h j C.W C.Dw (Sec2.colList h).reverse.length Unit (fun _ => S.R * S.qt) nb ≤
      36 * Φs (nodeX C hT S h j nb f g) := by
  have hYX := codedY_le_nodeX C hT S h j nb f g hfa hfc hgc
  have hY := codedY_ge C hT S f g hfa hfc hgc (Fintype.card (PSG h j))
  have hXe := nodeX_eq C hT S h j nb f g
  set X := nodeX C hT S h j nb f g with hX
  have hn := one_le_ncol h
  have hs := stepK_nonneg h j C.W
  have hws := wstepK_nonneg h j C.W
  have hL := libK_nonneg h j C.Dw nb
  have hss := sstepK_le h j C.W
  have hY0 : 0 ≤ codedY C hT S f g (Fintype.card (PSG h j)) := by
    have : (0 : ℝ) ≤ f.a + f.c + g.c + 4 * ((S.R : ℝ) * S.qt) +
      2 * ((S.q * S.q + 2 * S.q : ℝ) * ∑ t, (2 * (hT.tw t : ℝ) + 1)) +
      8 * ((S.qt : ℝ) * S.ng) + 12 * ((S.q * S.q + 2 * S.q : ℝ) * ∑ t, (hT.tw t : ℝ)) +
      ∑ e, (4 * C.width e : ℝ) + 2 * ((S.h : ℝ) * S.qt) + S.ng + nGrp S.M S.q := by
      have : 0 ≤ f.a + f.c + g.c := by linarith
      positivity
    linarith
  set n : ℝ := ((Sec2.colList h).reverse.length : ℝ) with hnd
  have hRq : (0 : ℝ) ≤ ((S.R * S.qt : ℕ) : ℝ) := Nat.cast_nonneg _
  have k1 : n * sstepK h j C.W ≤ 10 * (n * stepK h j C.W) := by
    have := mul_le_mul_of_nonneg_left hss (by linarith : (0 : ℝ) ≤ n)
    linarith only [this]
  have k2 : (0 : ℝ) ≤ 3 * n * codedY C hT S f g (Fintype.card (PSG h j)) := by positivity
  have k3 : (0 : ℝ) ≤ n * wstepK h j C.W := by positivity
  have k4 : (0 : ℝ) ≤ n * ((S.R * S.qt : ℕ) : ℝ) := by positivity
  have hX0 : 0 ≤ X := by rw [hXe]; positivity
  unfold nodeSK Φs
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [← hnd]
  have hX1 : 0 ≤ (X + 1) ^ 3 - 1 := by
    have : (1 : ℝ) ≤ (X + 1) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  have hX2 : X ≤ (X + 1) ^ 3 := by nlinarith [sq_nonneg X]
  linarith only [k1, hXe, k2, k3, k4, hL, hX1, hX2, hs, hn]

end Compare

section LeafCompare

variable (bexp m K h j : ℕ) (cs : List (Fin h → Bool)) (nb ah al : ℕ)

/-- The parameter volume of the large leaf. -/
noncomputable def leafX : ℝ :=
  (leafAffT bexp m K h j cs nb ah al).a + (leafAffT bexp m K h j cs nb ah al).c +
    (leafAffW bexp m K h j cs nb ah al).c

set_option maxHeartbeats 1000000 in
lemma leafAffS_le (hn : 1 ≤ cs.length) :
    leafAffS bexp m K h j cs nb ah al ≤ 38 * Φs (leafX bexp m K h j cs nb ah al) := by
  set X := leafX bexp m K h j cs nb ah al with hX
  set n : ℝ := (cs.length : ℝ) with hnd
  have hn1 : (1 : ℝ) ≤ n := by rw [hnd]; exact_mod_cast hn
  set w : ℝ := (wd ah al K : ℝ) with hwd
  have hw0 : 0 ≤ w := Nat.cast_nonneg _
  have hL := libK_nonneg h j (Fin bexp) nb
  have hs := stepK_nonneg h j (Prog.LW m)
  have hws := wstepK_nonneg h j (Prog.LW m)
  have hss := sstepK_le h j (Prog.LW m)
  have hah : (0 : ℝ) ≤ 2 ^ ah := by positivity
  have hal : (0 : ℝ) ≤ 2 ^ al := by positivity
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hip : (0 : ℝ) ≤ ((Micro.ipL bexp m K).length : ℝ) := Nat.cast_nonneg _
  have hwc : (0 : ℝ) ≤ (wCL bexp m K ah al : ℝ) := Nat.cast_nonneg _
  have hXe : X = (36 * n * (2 * w + 1) + 4 * libK h j (Fin bexp) nb + 18) +
      (3 * n * leafBase bexp m K ah al + n * stepK h j (Prog.LW m) + 24 * n * w +
        6 * libK h j (Fin bexp) nb) +
      (3 * n * (wCL bexp m K ah al : ℝ) + n * wstepK h j (Prog.LW m) +
        (7 + 2 * libK h j (Fin bexp) nb)) := by
    rw [hX]; unfold leafX leafAffT leafAffW; rfl
  have hB : 0 ≤ leafBase bexp m K ah al := by unfold leafBase; positivity
  have hX0 : 0 ≤ X := by rw [hXe]; positivity
  -- the cube
  have hnw : n * (2 * w + 1) ≤ X := by
    rw [hXe]
    have h1 : (0 : ℝ) ≤ 3 * n * leafBase bexp m K ah al + n * stepK h j (Prog.LW m) + 24 * n * w +
        6 * libK h j (Fin bexp) nb := by positivity
    have h2 : (0 : ℝ) ≤ 3 * n * (wCL bexp m K ah al : ℝ) + n * wstepK h j (Prog.LW m) +
        (7 + 2 * libK h j (Fin bexp) nb) := by positivity
    have h3 : (0 : ℝ) ≤ n * (2 * w + 1) := by positivity
    linarith only [h1, h2, h3, hL]
  have hcube : n * (2 * w + 1) ^ 3 ≤ X ^ 3 := by
    have h1 := nat_mul_cube_le cs.length (show (0 : ℝ) ≤ 2 * w + 1 by positivity)
    rw [← hnd] at h1
    exact h1.trans (pow_le_pow_left₀ (by positivity) hnw 3)
  have hbase : n * (12 * 2 ^ ah + 12 * 2 ^ al + 6 * (2 ^ al * K) + 66 * ((Micro.ipL bexp m K).length : ℝ))
      ≤ 4 * (3 * n * leafBase bexp m K ah al) := by
    unfold leafBase
    have : (0 : ℝ) ≤ n * (2 ^ al * K) := by positivity
    have : (0 : ℝ) ≤ n * 2 ^ ah := by positivity
    have : (0 : ℝ) ≤ n * 2 ^ al := by positivity
    have : (0 : ℝ) ≤ n * ((Micro.ipL bexp m K).length : ℝ) := by positivity
    nlinarith
  have hX2 : X ≤ (X + 1) ^ 3 := by nlinarith [sq_nonneg X]
  have hX3 : X ^ 3 ≤ (X + 1) ^ 3 := pow_le_pow_left₀ hX0 (by linarith) 3
  have hX1 : 1 ≤ (X + 1) ^ 3 := one_le_pow₀ (by linarith)
  unfold leafAffS leafSL nodeSK Φs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← hnd, ← hwd]
  have k1 : n * sstepK h j (Prog.LW m) ≤ 10 * (n * stepK h j (Prog.LW m)) := by
    have := mul_le_mul_of_nonneg_left hss (by linarith : (0 : ℝ) ≤ n)
    linarith only [this]
  have k2 : 0 ≤ n * w := by positivity
  have k3 : 0 ≤ 3 * n * (wCL bexp m K ah al : ℝ) + n * wstepK h j (Prog.LW m) := by positivity
  have k4 : 0 ≤ n * (2 * w + 1) := by positivity
  have k5 : 0 ≤ n * stepK h j (Prog.LW m) := by positivity
  have k6 : 0 ≤ n * leafBase bexp m K ah al := by positivity
  have hXp : 3 * n * leafBase bexp m K ah al + n * stepK h j (Prog.LW m) + 24 * (n * w) +
      12 * libK h j (Fin bexp) nb + 36 * n ≤ X := by
    rw [hXe]; linarith only [k2, k3, hL]
  have hX3' : 0 ≤ X ^ 3 := pow_nonneg hX0 3
  have hcub : 960 * (n * (2 * w + 1) ^ 3) ≤ 960 * X ^ 3 := by linarith
  have e1 : 3 * n * (2 * (2 * 2 ^ ah + 2 * 2 ^ al + 1) + 4 * w +
      (2 * (2 ^ al * (K : ℝ)) + 22 * ((Micro.ipL bexp m K).length : ℝ)) + 12 * w +
      320 * (2 * w + 1) ^ 3) =
      n * (12 * 2 ^ ah + 12 * 2 ^ al + 6 * (2 ^ al * K) + 66 * ((Micro.ipL bexp m K).length : ℝ)) +
        6 * n + 48 * (n * w) + 960 * (n * (2 * w + 1) ^ 3) := by ring
  rw [e1]
  have hfinal : 30 * X + 960 * X ^ 3 + 208 ≤ 38 * (1000 * (X + 1) ^ 3) := by
    linarith only [hX0, pow_nonneg hX0 2, hX3']
  linarith only [hbase, hXp, k1, hcub, hfinal, k2, k5, k6, hL, hn1, hX0]

end LeafCompare

/-! ### The tower -/

section TowerS

variable (bexp m nb : ℕ) {K : ℕ} {hc jc : ℕ → ℕ}

/-- **The description-size coefficient of a tower level.** -/
noncomputable def towerAffS : {H T w : ℕ} → TD K hc jc H T w → ℝ
  | _, _, _, .leaf ah al _ => leafAffS bexp m K (hc 0) (jc 0) (csOf (hc 0)) nb ah al
  | _, _, _, .node (H := H) D S _ =>
    nodeAffS (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
      (S.toCoded (towerTriple bexp m nb D)) (hc H) (jc H) nb (towerAffS D)

/-- **The tower's description size is at most `A · 2^lz · 2^lw`.** -/
theorem tower_scost_le : ∀ {H T w : ℕ} (D : TD K hc jc H T w),
    MulLe (tower bexp m nb D).scost (towerAffS bexp m nb D)
  | _, _, _, .leaf ah al _ =>
    leafScost_le bexp m K (hc 0) (jc 0) (csOf (hc 0)) nb ah al
  | _, _, _, .node (H := H) D S hM =>
    nodeScost_le (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
      (S.toCoded (towerTriple bexp m nb D)) (hc H) (jc H) hM nb (tower_scost_le D)

/-- The parameter volume of a tower level: the cost coefficients `a`, `c` of its non-Clifford
count and `c` of its width. -/
noncomputable def towerX {H T w : ℕ} (D : TD K hc jc H T w) : ℝ :=
  (towerAffT bexp m nb D).a + (towerAffT bexp m nb D).c + (towerAffW bexp m nb D).c


/-- Nonnegativity of the cost coefficients along the tower. -/
lemma towerAff_nonneg : ∀ {H T w : ℕ} (D : TD K hc jc H T w),
    0 ≤ (towerAffT bexp m nb D).a ∧ 0 ≤ (towerAffT bexp m nb D).c ∧
      0 ≤ (towerAffW bexp m nb D).c
  | _, _, _, .leaf ah al _ => by
    have hL := libK_nonneg (hc 0) (jc 0) (Fin bexp) nb
    have hs := stepK_nonneg (hc 0) (jc 0) (Prog.LW m)
    have hws := wstepK_nonneg (hc 0) (jc 0) (Prog.LW m)
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ (leafAffT bexp m K (hc 0) (jc 0) (csOf (hc 0)) nb ah al).a
      unfold leafAffT; positivity
    · show 0 ≤ (leafAffT bexp m K (hc 0) (jc 0) (csOf (hc 0)) nb ah al).c
      unfold leafAffT leafBase; positivity
    · show 0 ≤ (leafAffW bexp m K (hc 0) (jc 0) (csOf (hc 0)) nb ah al).c
      unfold leafAffW; positivity
  | _, _, _, .node (H := H) D S hM => by
    obtain ⟨ha, hcT, hcW⟩ := towerAff_nonneg D
    have hL := libK_nonneg (hc H) (jc H) (DW bexp hc jc H) nb
    have hs := stepK_nonneg (hc H) (jc H) (WW m hc jc H)
    have hws := wstepK_nonneg (hc H) (jc H) (WW m hc jc H)
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ (nodeAffT (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
        (S.toCoded (towerTriple bexp m nb D)) (hc H) (jc H) nb (towerAffT bexp m nb D)).a
      unfold nodeAffT codedAffT; positivity
    · show 0 ≤ (nodeAffT (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
        (S.toCoded (towerTriple bexp m nb D)) (hc H) (jc H) nb (towerAffT bexp m nb D)).c
      unfold nodeAffT codedAffT; positivity
    · show 0 ≤ (nodeAffW (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
        (S.toCoded (towerTriple bexp m nb D)) (hc H) (jc H) nb (towerAffW bexp m nb D)).c
      unfold nodeAffW codedAffW; positivity

lemma towerX_nonneg {H T w : ℕ} (D : TD K hc jc H T w) : 0 ≤ towerX bexp m nb D := by
  obtain ⟨h1, h2, h3⟩ := towerAff_nonneg bexp m nb D
  unfold towerX; linarith

/-- **The description-size coefficient of the tower is at most `Φs(X) · b`**, with `X` the
parameter volume and `b` the indicator coefficient of the non-Clifford count of the level. -/
theorem towerAffS_le : ∀ {H T w : ℕ} (D : TD K hc jc H T w),
    towerAffS bexp m nb D ≤ Φs (towerX bexp m nb D) * (towerAffT bexp m nb D).b
  | _, _, _, .leaf ah al _ => by
    have h1 := leafAffS_le bexp m K (hc 0) (jc 0) (csOf (hc 0)) nb ah al
      (by rw [length_csOf]; exact Nat.one_le_two_pow)
    show leafAffS bexp m K (hc 0) (jc 0) (csOf (hc 0)) nb ah al ≤
      Φs (leafX bexp m K (hc 0) (jc 0) (csOf (hc 0)) nb ah al) * 38
    linarith
  | _, _, _, .node (H := H) D S hM => by
    have ih := towerAffS_le D
    obtain ⟨ha, hcT, hcW⟩ := towerAff_nonneg bexp m nb D
    have hb := towerAffT_b_nonneg bexp m nb D
    have hX0 := towerX_nonneg bexp m nb D
    set C := tower bexp m nb D
    set hT := (towerTriple bexp m nb D).toTriple
    set S' := S.toCoded (towerTriple bexp m nb D)
    have hmono := nodeX_mono C hT S' (hc H) (jc H) nb _ _ ha hcT hcW
    have hE := codedSE_le C hT S' (hc H) (jc H) nb _ _ ha hcT hcW
    have hN := nodeSK_le C hT S' (hc H) (jc H) nb _ _ ha hcT hcW
    set X := nodeX C hT S' (hc H) (jc H) nb (towerAffT bexp m nb D) (towerAffW bexp m nb D)
    have hΦ : Φs (towerX bexp m nb D) ≤ Φs X := Φs_mono hX0 hmono
    have hΦ0 : 0 ≤ Φs X := Φs_nonneg (hX0.trans hmono)
    show nodeAffS C hT S' (hc H) (jc H) nb (towerAffS bexp m nb D) ≤
      Φs X * (3 * ((csOf (hc H)).length : ℝ) *
        ((4 * (towerAffT bexp m nb D).b + 8) * 2 ^ Fintype.card (PSG (hc H) (jc H))) + 36)
    unfold nodeAffS
    have hn : (0 : ℝ) ≤ ((Sec2.colList (hc H)).reverse.length : ℝ) := Nat.cast_nonneg _
    have hP : (0 : ℝ) ≤ 2 ^ Fintype.card (PSG (hc H) (jc H)) := by positivity
    have h1 : towerAffS bexp m nb D ≤ Φs X * (towerAffT bexp m nb D).b :=
      ih.trans (mul_le_mul_of_nonneg_right hΦ hb)
    have h2 : 4 * towerAffS bexp m nb D + codedSE C hT S' ≤
        Φs X * (4 * (towerAffT bexp m nb D).b + 8) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hP
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤
      3 * ((Sec2.colList (hc H)).reverse.length : ℝ))
    have e1 : Φs X * (3 * ((csOf (hc H)).length : ℝ) *
        ((4 * (towerAffT bexp m nb D).b + 8) * 2 ^ Fintype.card (PSG (hc H) (jc H))) + 36) =
        3 * ((Sec2.colList (hc H)).reverse.length : ℝ) *
          (Φs X * (4 * (towerAffT bexp m nb D).b + 8) * 2 ^ Fintype.card (PSG (hc H) (jc H))) +
        36 * Φs X := by
      show _ = 3 * ((csOf (hc H)).length : ℝ) * _ + _
      ring
    rw [e1]
    have e2 : 3 * ((Sec2.colList (hc H)).reverse.length : ℝ) *
        ((4 * towerAffS bexp m nb D + codedSE C hT S') * 2 ^ Fintype.card (PSG (hc H) (jc H))) =
        3 * ((Sec2.colList (hc H)).reverse.length : ℝ) *
        ((4 * towerAffS bexp m nb D + codedSE C hT S') * 2 ^ Fintype.card (PSG (hc H) (jc H))) :=
      rfl
    linarith

end TowerS

end Count

end Graded
