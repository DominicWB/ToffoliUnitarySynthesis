import GradedSynthesis.Root.FamilyG
import GradedSynthesis.Tower.Ident
import GradedSynthesis.Prog.Compiler

/-!
# Proposition 7.6 for the concrete programs, from the tower bounds
`TowerBound q C`: a tower of the schedule `Sq q` whose one invocation with a split label of
`lz + lw` wires costs at most `C · 2^q (2^lz + 2^lw)` non-Clifford gates and temporaries (its
microleaf programs have length `K = KOf bexp (k2 bexp + 10) = O(b²)`, Eq. (135) of the paper),
and whose top level has at most `C` events, of total area at most `C · 4^q` (Section 7: Eq. (198),
Section 7.4, Eqs. (208) and (209) with split labels). `TowerCounts`: such towers exist for all large
`q`, with one constant.

**`sampFamily_of_counts`** (Proposition 7.6, for arbitrary samples), with the corollaries
`concFamily_of_counts : TowerCounts → ConcFamily` (the samples chosen by existence) and
`selFamily_of_counts` (the samples of any selector, e.g. those accepted by the sampler). For a family
`tgt` of contractions indexed by `L` label bits, the label is split into rows (decoded part) and
columns (undecoded part, `⌊L/2⌋` bits). The top level of the tower consumes, at the label value
`x`, the program `progOf` of a good realised sample of `cX'_x` (`Tower/Ident.lean`: its logical
unitary is the program unitary `progU`, hence the concrete program `concProg D (tgt x)`). The
root resources are prepared by Bell pairs and one grid per root event (`Root/FamilyG.lean`). The
forward and actual-adjoint modes use the same construction (`execOp … adj true`); their
temporaries are padded to a common count. Cost `O(d √m)` (`d = 2^q`, `m = 2^L`).

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix Filter
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Root

open Prog Tower Sec4 Sec4.Sched Node FamilyBuild

/-- The tower descriptions of the programs on `q` data qubits. -/
abbrev TDq (q T w : ℕ) : Type :=
  TD (KOf (Sq q).bexp (Prog.k2 (Sq q).bexp + 10)) (Sq q).hc (jcS (Sq q)) (Sq q).L T w

/-- The level of a tower description of the programs on `q` data qubits. -/
noncomputable abbrev towq {q T w : ℕ} (D : TDq q T w) : LevelImpl :=
  tower (Sq q).bexp ((Sq q).gexp cC) (nbW (Sq q).n) D

/-- **The bounds of a tower** for the programs on `q` data qubits (constant `C`): one
invocation with a split label of `lz + lw` wires costs `O(d (2^lz + 2^lw))` non-Clifford gates
and temporaries and has a description of size `O(d⁴ 2^{lz+lw})`, and the top level has `O(1)`
events of total area `O(d²)` (`d = 2^q`). -/
def TowerBound (q : ℕ) (C : ℝ) : Prop :=
  ∃ (T w : ℕ) (D : TDq q T w),
    (∀ lz lw, (towq D).tcost lz lw ≤ C * 2 ^ q * (2 ^ lz + 2 ^ lw)) ∧
    (∀ lz lw, (towq D).wcost lz lw ≤ C * 2 ^ q * (2 ^ lz + 2 ^ lw)) ∧
    ((T * 3 : ℕ) : ℝ) ≤ C ∧ ((T * 3 : ℕ) : ℝ) * (w : ℝ) ^ 2 ≤ C * 4 ^ q ∧
    (∀ lz lw, (towq D).scost lz lw ≤ C * (2 ^ q) ^ 4 * (2 ^ lz * 2 ^ lw))

/-- **Section 7 for the tower**: bounded towers exist for all large `q`, with one constant. -/
def TowerCounts : Prop := ∃ (q₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q, q₀ ≤ q → (Sq q).OK → TowerBound q C

/-! ### The label split -/

/-- The label wires as columns (undecoded part) and rows (decoded part). -/
def eLab (L : ℕ) : Fin (L / 2) ⊕ Fin ((L + 1) / 2) ≃ Fin L :=
  (Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (split L)))

/-! ### Padding of temporaries -/

lemma implements_pad {P : Type} [Fintype P] [DecidableEq P] {t t' : ℕ} (h : t ≤ t')
    {c : Circ (P ⊕ Fin t)} {V : Op P} (hc : Implements c (cleanEmb P (Fin t)) V) :
    Implements (c.map (Sum.map id (Fin.castLE h))) (cleanEmb P (Fin t')) V := by
  have hw : WireCompat (Sum.map id (Fin.castLE h) : P ⊕ Fin t → P ⊕ Fin t') Sum.inl Sum.inl id :=
    { inj_f := Sum.map_injective.2 ⟨Function.injective_id, Fin.castLE_injective h⟩
      inj_i₁ := Sum.inl_injective
      inj_i₂ := Sum.inl_injective
      inj_h := Function.injective_id
      comm := fun _ => rfl
      temp := by
        intro a ha
        rcases a with p | i
        · exact absurd ⟨p, rfl⟩ ha
        · rintro ⟨q, hq⟩; cases hq }
  rw [cleanEmb_eq] at hc ⊢
  have := Implements.map hw hc
  rwa [liftOp_id] at this

/-! ### Arithmetic of the bounds -/

lemma sum_one_add_width {Ev : Type} [Fintype Ev] (wd : Ev → ℕ) (T w : ℕ) (C : ℝ) (q : ℕ)
    (hcard : Fintype.card Ev = T * 3) (hw : ∀ e, wd e = w) (hT : ((T * 3 : ℕ) : ℝ) ≤ C)
    (hA : ((T * 3 : ℕ) : ℝ) * (w : ℝ) ^ 2 ≤ C * 4 ^ q) :
    (∑ e, ((1 + wd e : ℕ) : ℝ)) ≤ C + C * 2 ^ q := by
  have e1 : (∑ e, ((1 + wd e : ℕ) : ℝ)) = ((T * 3 : ℕ) : ℝ) * (1 + w) := by
    simp only [hw, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    push_cast; ring
  rw [e1]
  set N : ℝ := ((T * 3 : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hC0 : 0 ≤ C := hN0.trans hT
  -- `N w ≤ C 2^q` from `(N w)² ≤ N · N w² ≤ C · C 4^q`
  have hsq : (N * w) ^ 2 ≤ (C * 2 ^ q) ^ 2 := by
    have h1 : (N * w) ^ 2 = N * (N * w ^ 2) := by ring
    have h2 : (C * 2 ^ q) ^ 2 = C * (C * 4 ^ q) := by
      rw [show (4 : ℝ) ^ q = (2 ^ q) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring
    rw [h1, h2]
    exact mul_le_mul hT hA (by positivity) hC0
  have hNw : N * w ≤ C * 2 ^ q :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  nlinarith

/-! ### Description sizes of the root grids -/

lemma length_czReg_le {ι : Type*} {m m' : ℕ} (F : Matrix (Fin m) (Fin m') (ZMod 2))
    (a : Fin m → ι) (b : Fin m' → ι) : (Circ.czReg F a b).length ≤ m * m' := by
  unfold Circ.czReg
  rw [List.length_flatMap]
  have h := List.sum_le_card_nsmul ((List.finRange m).map fun i =>
    (((List.finRange m').filter fun j => F i j = 1).map fun j => Gate.cz (a i) (b j)).length) m' (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (List.length_finRange).le)
  simpa using h

lemma length_grid_le {L₁ L₂ w : ℕ}
    (F : Bits (Fin L₁) → Bits (Fin L₂) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    (Circ.grid F).length ≤
      2 * (2 * 2 ^ L₁ + 2 * 2 ^ L₂ + (2 ^ L₁ * w + 2 ^ L₂ * w)) + 2 ^ L₁ * 2 ^ L₂ * (w * w) := by
  have hcop : (Circ.gridCopies L₁ L₂ w).length = 2 ^ L₁ * w + 2 ^ L₂ * w := by
    simp [Circ.gridCopies, List.length_flatMap, length_allBits, List.sum_replicate]
  have hmid : (Circ.gridMid F).length ≤ 2 ^ L₁ * 2 ^ L₂ * (w * w) := by
    unfold Circ.gridMid
    rw [List.length_flatMap]
    have h := List.sum_le_card_nsmul ((allBits L₁).map fun i =>
      ((allBits L₂).flatMap fun j => Circ.czReg (F i j) (GridW.ba i) (GridW.bb j)).length)
      (2 ^ L₂ * (w * w)) (by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨i, -, rfl⟩ := hx
        rw [List.length_flatMap]
        have h2 := List.sum_le_card_nsmul ((allBits L₂).map fun j =>
          (Circ.czReg (F i j) (GridW.ba i) (GridW.bb j)).length) (w * w) (by
            intro y hy
            simp only [List.mem_map] at hy
            obtain ⟨j, -, rfl⟩ := hy
            exact length_czReg_le _ _ _)
        simpa [length_allBits] using h2)
    simpa [length_allBits, mul_assoc] using h
  have hfwd : (Circ.gridFwd L₁ L₂ w).length ≤ 2 * 2 ^ L₁ + 2 * 2 ^ L₂ + (2 ^ L₁ * w + 2 ^ L₂ * w) := by
    simp only [Circ.gridFwd, List.length_append, List.length_map, Circ.length_decoder, hcop]
    have a1 : 2 ^ (L₁ + 1) - 1 ≤ 2 * 2 ^ L₁ := by rw [pow_succ]; omega
    have a2 : 2 ^ (L₂ + 1) - 1 ≤ 2 * 2 ^ L₂ := by rw [pow_succ]; omega
    omega
  simp only [Circ.grid, List.length_append, List.length_reverse]
  omega

/-- The description size of the root preparation (Bell pairs and grids). -/
noncomputable def prepSz {Ev : Type} [Fintype Ev] (L : ℕ) (w : Ev → ℕ) : ℝ :=
  ∑ e, (4 * w e : ℝ) + ∑ e, (8 * 2 ^ L * (1 + (w e : ℝ)) ^ 2)

lemma length_prep_le {D : Type} [Fintype D] [DecidableEq D] {L wk : ℕ} {T : Type} [Fintype T]
    [DecidableEq T] {Ev : Type} [Fintype Ev] [DecidableEq Ev] {w : Ev → ℕ}
    (lay : ResLayoutG T Ev w) (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    ((FamilyG.prep (D := D) (wk := wk) lay F).length : ℝ) ≤ prepSz L w := by
  unfold FamilyG.prep FamilyG.gridGates prepSz
  rw [List.length_append, List.length_map, ResLayoutG.length_bellGates, List.length_flatMap,
    Finset.sum_map_toList]
  push_cast
  have hsplit := split L
  have h2L : (2 : ℝ) ^ ((L + 1) / 2) * 2 ^ (L / 2) = 2 ^ L := by
    rw [← pow_add, show (L + 1) / 2 + L / 2 = L by omega]
  have hL1 : (2 : ℝ) ^ ((L + 1) / 2) ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
  have hL2 : (2 : ℝ) ^ (L / 2) ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
  have hg : ∀ e, (((Circ.grid fun r c => F (FamilyBuild.joinLab r c) e).map
      (Gate.map (FamilyG.gmap D L wk lay e))).length : ℝ) ≤ 8 * 2 ^ L * (1 + (w e : ℝ)) ^ 2 := by
    intro e
    rw [List.length_map]
    have h1 := length_grid_le (L₁ := (L + 1) / 2) (L₂ := L / 2) (w := w e)
      (fun r c => F (FamilyBuild.joinLab r c) e)
    have h1' : ((Circ.grid fun r c => F (FamilyBuild.joinLab r c) e).length : ℝ) ≤
        2 * (2 * 2 ^ ((L + 1) / 2) + 2 * 2 ^ (L / 2) +
          (2 ^ ((L + 1) / 2) * (w e : ℝ) + 2 ^ (L / 2) * w e)) +
          2 ^ ((L + 1) / 2) * 2 ^ (L / 2) * ((w e : ℝ) * w e) := by exact_mod_cast h1
    rw [h2L] at h1'
    have hw : (0 : ℝ) ≤ w e := Nat.cast_nonneg _
    have hp : (0 : ℝ) ≤ 2 ^ L := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hL1 hw, mul_le_mul_of_nonneg_left hL2 hw,
      mul_nonneg hp (mul_nonneg hw hw)]
  have := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hg e
  linarith

/-! ### One mode of the family circuit -/

lemma eLab_comp (L : ℕ) (x : Bits (Fin L)) : (x ∘ eLab L) ∘ (eLab L).symm = x := by
  funext i; simp

/-- **One mode of the family circuit**: root grids and the top level's consumption circuit, for
the programs `P x` at the label values `x` (`adj = false`: forward, `true`: actual adjoint). -/
theorem family_mode (D : Type) [Fintype D] [DecidableEq D] (hS : (Sq (Fintype.card D)).OK)
    {T w : ℕ} (Dt : TDq (Fintype.card D) T w) (L : ℕ) (P : Bits (Fin L) → (towq Dt).Prog)
    (adj : Bool) :
    ∃ (t : ℕ) (c : Circ ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t)),
      Implements c (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
        (selOpG fun x => liftOp (wE hS) (execOp ((towq Dt).sem (P x)) adj true)) ∧
      (c.tcount : ℝ) ≤ (∑ e, ((2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) * (1 + (towq Dt).width e) :
          ℕ) : ℝ)) + (towq Dt).tcost (L / 2) ((L + 1) / 2) ∧
      (t : ℝ) ≤ (towq Dt).wcost (L / 2) ((L + 1) / 2) + ∑ e, (4 * (towq Dt).width e : ℝ) +
        ∑ e, ((L + 2 * (towq Dt).width e + (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) *
          (1 + (towq Dt).width e) : ℕ) : ℝ) ∧
      Nonempty (Describes c (prepSz L (towq Dt).width + (towq Dt).scost (L / 2) ((L + 1) / 2))) := by
  have hL : LCons (Fin (L / 2) ⊕ Fin ((L + 1) / 2)) ((towq Dt).W ⊕ (towq Dt).Dw) (towq Dt).Ev
      (towq Dt).width (fun y => (towq Dt).coeff (P (y ∘ (eLab L).symm)))
      (fun y => execOp ((towq Dt).sem (P (y ∘ (eLab L).symm))) adj true)
      ((towq Dt).tcost (Fintype.card (Fin (L / 2))) (Fintype.card (Fin ((L + 1) / 2))))
      ((towq Dt).wcost (Fintype.card (Fin (L / 2))) (Fintype.card (Fin ((L + 1) / 2))))
      ((towq Dt).scost (Fintype.card (Fin (L / 2))) (Fintype.card (Fin ((L + 1) / 2)))) :=
    (towq Dt).consume (Fin (L / 2)) (Fin ((L + 1) / 2))
      (fun y => (P (y ∘ (eLab L).symm), adj, true))
  have h2 := (hL.relabel (eLab L)).mapX (wE hS) (wE hS).injective
  obtain ⟨T', _, _, lay, c, hc, htc, hwc, hd⟩ := h2
  simp only [eLab_comp] at hc
  simp only [Fintype.card_fin] at htc hwc hd
  refine ⟨Fintype.card (T' ⊕ FamilyG.GT L (towq Dt).width), FamilyG.famCirc lay _ c,
    FamilyG.famCirc_implements lay _ hc, ?_, ?_, ?_⟩
  · have h1 := FamilyG.tcount_famCirc (D := D) (wk := concWork (Fintype.card D)) lay
      (fun x => (towq Dt).coeff (P x)) c
    have h1' : ((FamilyG.famCirc lay (fun x => (towq Dt).coeff (P x)) c).tcount : ℝ) ≤
        ((∑ e, 2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) * (1 + (towq Dt).width e) : ℕ) : ℝ) +
          (c.tcount : ℝ) := by exact_mod_cast h1
    push_cast at h1' ⊢
    linarith
  · have h1 := FamilyG.card_GT (L := L) (w := (towq Dt).width)
    have h1' : (Fintype.card (FamilyG.GT L (towq Dt).width) : ℝ) ≤
        ((∑ e, (L + 2 * (towq Dt).width e + (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) *
          (1 + (towq Dt).width e)) : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Fintype.card_sum]
    push_cast at h1' hwc ⊢
    linarith
  · unfold FamilyG.famCirc
    exact ⟨(((Describes.ofList _).seq (hd.map _)).map _).mono (by
      have := length_prep_le (D := D) (wk := concWork (Fintype.card D)) lay
        (fun x => (towq Dt).coeff (P x))
      linarith)⟩

/-! ### The final bounds -/

lemma sq_le_four_two_pow : ∀ L : ℕ, L ^ 2 ≤ 4 * 2 ^ L
  | 0 => by norm_num
  | L + 1 => by
    have ih := sq_le_four_two_pow L
    have h2 : L < 2 ^ L := Nat.lt_two_pow_self
    have e1 : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
    have e2 : 4 * 2 ^ (L + 1) = 4 * 2 ^ L + 4 * 2 ^ L := by ring
    rw [e1, e2]
    omega

lemma L_le_two_sqrt (L : ℕ) : (L : ℝ) ≤ 2 * Real.sqrt (2 ^ L) := by
  have h : ((L : ℝ)) ^ 2 ≤ (2 * Real.sqrt (2 ^ L)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact_mod_cast sq_le_four_two_pow L
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) two_ne_zero).1 h

lemma one_le_sqrt_two_pow (L : ℕ) : 1 ≤ Real.sqrt ((2 : ℝ) ^ L) := by
  rw [Real.one_le_sqrt]; exact one_le_pow₀ (by norm_num)

/-- Bound bookkeeping for one mode. -/
lemma mode_bounds {C Cw d s X tc tw sum1 sumw grid gt : ℝ} (hC0 : 0 ≤ C) (hCw0 : 0 ≤ Cw)
    (hd1 : 1 ≤ d) (hs1 : 1 ≤ s) (hX0 : 0 ≤ X) (hX : X ≤ 3 * s)
    (hsum : sum1 ≤ C + C * d) (hsumw : sumw ≤ C + C * d) (hsum0 : 0 ≤ sum1)
    (hgrid : grid ≤ 2 * X * sum1) (htc : tc ≤ C * d * X)
    (hgt : gt ≤ C * (2 * s) + 2 * sumw + X * sum1) (htw : tw ≤ C * d * X + 4 * sumw + gt) :
    grid + tc ≤ (100 * C + Cw + 100) * (d * s) ∧ tw ≤ 25 * C * (d * s) := by
  have hds : d ≤ d * s := le_mul_of_one_le_right (by linarith) hs1
  have hss : s ≤ d * s := le_mul_of_one_le_left (by linarith) hd1
  have hCd : C * d ≤ C * (d * s) := mul_le_mul_of_nonneg_left hds hC0
  have hCs : C * s ≤ C * (d * s) := mul_le_mul_of_nonneg_left hss hC0
  have hC1 : C ≤ C * (d * s) := le_mul_of_one_le_right hC0 (by nlinarith)
  have hXsum : X * sum1 ≤ 3 * s * (C + C * d) := mul_le_mul hX hsum hsum0 (by positivity)
  have hXs : 3 * s * (C + C * d) = 3 * (C * s) + 3 * (C * (d * s)) := by ring
  have hCdX : C * d * X ≤ C * d * (3 * s) := mul_le_mul_of_nonneg_left hX (by positivity)
  have hCdX' : C * d * (3 * s) = 3 * (C * (d * s)) := by ring
  have hCds0 : 0 ≤ C * (d * s) := by positivity
  have hds0 : 0 ≤ d * s := by positivity
  constructor
  · have hCw' : 0 ≤ Cw * (d * s) := by positivity
    have e : (100 * C + Cw + 100) * (d * s) = 100 * (C * (d * s)) + Cw * (d * s) + 100 * (d * s) := by
      ring
    rw [e]
    linarith
  · have e : 25 * C * (d * s) = 25 * (C * (d * s)) := by ring
    rw [e]
    linarith

/-- The description size of one mode of the family circuit, from the tower bounds. -/
lemma desc_bound {Ev : Type} [Fintype Ev] (w : Ev → ℕ) {C d sc : ℝ} (L : ℕ) (hC0 : 0 ≤ C)
    (hd1 : 1 ≤ d) (hsum : (∑ e, ((1 + w e : ℕ) : ℝ)) ≤ C + C * d)
    (hsc : sc ≤ C * d ^ 4 * 2 ^ L) :
    prepSz L w + sc ≤ (9 * C + 32 * C ^ 2) * d ^ 4 * 2 ^ L := by
  have hL1 : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  have hS0 : ∀ e ∈ (Finset.univ : Finset Ev), ((1 : ℝ) + w e) ≤ ∑ e', ((1 : ℝ) + w e') :=
    fun e he => Finset.single_le_sum (f := fun e' => (1 : ℝ) + w e') (fun e' _ => by positivity) he
  have hsq : (∑ e, ((1 : ℝ) + w e) ^ 2) ≤ (∑ e, ((1 : ℝ) + w e)) ^ 2 := by
    calc (∑ e, ((1 : ℝ) + w e) ^ 2) ≤ ∑ e, ((1 : ℝ) + w e) * ∑ e', ((1 : ℝ) + w e') :=
          Finset.sum_le_sum fun e he => by
            have h0 : (0 : ℝ) ≤ 1 + w e := by positivity
            have h1 := hS0 e he
            have : ((1 : ℝ) + w e) ^ 2 = (1 + w e) * (1 + w e) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left h1 h0
      _ = (∑ e, ((1 : ℝ) + w e)) ^ 2 := by rw [← Finset.sum_mul]; ring
  have hsum' : (∑ e, ((1 : ℝ) + w e)) ≤ C + C * d := by
    have := hsum; push_cast at this; exact this
  have hs0 : (0 : ℝ) ≤ ∑ e, ((1 : ℝ) + w e) := Finset.sum_nonneg fun _ _ => by positivity
  have hsq2 : (∑ e, ((1 : ℝ) + w e)) ^ 2 ≤ (C + C * d) ^ 2 := pow_le_pow_left₀ hs0 hsum' 2
  have hw0 : (∑ e, (w e : ℝ)) ≤ ∑ e, ((1 : ℝ) + w e) :=
    Finset.sum_le_sum fun e _ => by linarith
  have hw4 : (∑ e, (4 * w e : ℝ)) ≤ 4 * (C + C * d) := by
    rw [← Finset.mul_sum]; linarith only [hw0, hsum']
  have hp : prepSz L w ≤ 4 * (C + C * d) + 8 * 2 ^ L * (C + C * d) ^ 2 := by
    unfold prepSz
    have e : ∑ e, (8 * 2 ^ L * (1 + (w e : ℝ)) ^ 2) = 8 * 2 ^ L * ∑ e, (1 + (w e : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
    rw [e]
    have : 8 * 2 ^ L * (∑ e, ((1 : ℝ) + w e) ^ 2) ≤ 8 * 2 ^ L * (C + C * d) ^ 2 :=
      mul_le_mul_of_nonneg_left (hsq.trans hsq2) (by positivity)
    linarith only [this, hw4]
  have hCd : C + C * d ≤ 2 * C * d := by
    have := mul_le_mul_of_nonneg_left hd1 hC0
    linarith only [this]
  have hd2 : d ^ 2 ≤ d ^ 4 := pow_le_pow_right₀ hd1 (by norm_num)
  have hd14 : d ≤ d ^ 4 := by
    have := pow_le_pow_right₀ hd1 (show 1 ≤ 4 by norm_num); simpa using this
  have hCd0 : 0 ≤ C + C * d := by positivity
  have hCd2 : (C + C * d) ^ 2 ≤ 4 * C ^ 2 * d ^ 2 := by
    have := pow_le_pow_left₀ hCd0 hCd 2
    have e : (2 * C * d) ^ 2 = 4 * C ^ 2 * d ^ 2 := by ring
    linarith only [this, e]
  have k1 : 4 * (C + C * d) ≤ 8 * C * d ^ 4 * 2 ^ L := by
    have h1 : 8 * C * d ≤ 8 * C * d ^ 4 := by
      have := mul_le_mul_of_nonneg_left hd14 (by positivity : (0 : ℝ) ≤ 8 * C)
      linarith only [this]
    have h3 : 8 * C * d ^ 4 ≤ 8 * C * d ^ 4 * 2 ^ L :=
      le_mul_of_one_le_right (by positivity) hL1
    linarith only [hCd, h1, h3]
  have k2 : 8 * 2 ^ L * (C + C * d) ^ 2 ≤ 32 * C ^ 2 * d ^ 4 * 2 ^ L := by
    have h1 : 8 * 2 ^ L * (C + C * d) ^ 2 ≤ 8 * 2 ^ L * (4 * C ^ 2 * d ^ 2) :=
      mul_le_mul_of_nonneg_left hCd2 (by positivity)
    have h2 : C ^ 2 * d ^ 2 ≤ C ^ 2 * d ^ 4 := mul_le_mul_of_nonneg_left hd2 (by positivity)
    have h3 : 2 ^ L * (C ^ 2 * d ^ 2) ≤ 2 ^ L * (C ^ 2 * d ^ 4) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have e1 : 8 * 2 ^ L * (4 * C ^ 2 * d ^ 2) = 32 * (2 ^ L * (C ^ 2 * d ^ 2)) := by ring
    have e2 : 32 * C ^ 2 * d ^ 4 * 2 ^ L = 32 * (2 ^ L * (C ^ 2 * d ^ 4)) := by ring
    linarith only [h1, h3, e1, e2]
  have e3 : (9 * C + 32 * C ^ 2) * d ^ 4 * 2 ^ L =
      8 * C * d ^ 4 * 2 ^ L + 32 * C ^ 2 * d ^ 4 * 2 ^ L + C * d ^ 4 * 2 ^ L := by ring
  linarith only [hp, k1, k2, hsc, e3]

/-- **Proposition 7.6 for arbitrary samples, from the tower bounds.** For every family of targets,
every assignment `θ` of admissible word choices (`WordsOK`) and **every** assignment `ω` of
samples of the program sampler's tree to the label values, the selected program unitaries
`sampProg D hS τ (θ x) (tgt x) (ω x)` are implemented, forward and actual adjoint, with the counts
of Proposition 7.6, for every choice `τ` of the clip thresholds. No property of the samples is used:
the leaf intervals fit for every sample of an admissible root target. -/
theorem sampFamily_of_counts (hC : TowerCounts) :
    ∃ (q₀ : ℕ) (C₀ C₁ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
      ∀ (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ) (L : ℕ)
        (tgt : Bits (Fin L) → Matrix (Bits D) (Bits D) ℂ), (∀ x, ‖tgt x‖ ≤ 1) →
      ∀ θ : Bits (Fin L) → (Sq (Fintype.card D)).WC,
        (∀ x, (Sq (Fintype.card D)).WordsOK (σC hS τ) (θ x) cC) →
      ∀ ω : Bits (Fin L) → Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L,
      ∃ (t : ℕ) (cf ca : Circ ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t)),
        Implements cf (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun x => sampProg D hS τ (θ x) (tgt x) (ω x)) ∧
        Implements ca (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun x => sampProg D hS τ (θ x) (tgt x) (ω x))ᴴ ∧
        (cf.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        (ca.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        (Fintype.card ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t) : ℝ) ≤
          C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        Nonempty (Describes cf (C₁ * (2 ^ Fintype.card D) ^ 4 * 2 ^ L)) ∧
        Nonempty (Describes ca (C₁ * (2 ^ Fintype.card D) ^ 4 * 2 ^ L)) := by
  obtain ⟨q₀, C, hC0, hq₀⟩ := hC
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hypW_eventually eStart_ge kStart_ge kStart_spec)
  obtain ⟨Cw, hCw0, hCw⟩ := concWork_le
  refine ⟨max q₀ n₁, 100 * C + Cw + 100, 9 * C + 32 * C ^ 2,
    fun D _ _ hq hS τ L tgt htgt θ hθ ω => ?_⟩
  have hP := fun x => (hn₁ (Fintype.card D + 1) (by omega)).2 (σC hS τ) (θ x) (hθ x)
  obtain ⟨T, w, Dt, htc, hwc, hT, hA, hsc⟩ := hq₀ (Fintype.card D) (by omega) hS
  have hX1 : ∀ x, ‖Xt hS (tgt x)‖ ≤ 1 := fun x => by rw [norm_Xt]; exact htgt x
  -- every leaf of every sample fits its interval
  have hc : 0 < cC := cAmp_pos kStart
  have hcs : cC ≤ 1 / 10 ^ 5 := cAmp_small kStart_ge
  have ht : (Sq (Fintype.card D)).tt cC 0 ≤ 1 / 16 := by
    rw [Sched.tt_zero (S := Sq (Fintype.card D)) hc, show K₁ = 108 from rfl]
    have h1 : (Sq (Fintype.card D)).rr 0 * cC ≤ 1 / 600 :=
      rr0_mul_le hc kStart_spec (Fintype.card D + 1)
    have h0 : 0 ≤ (Sq (Fintype.card D)).rr 0 * cC :=
      mul_nonneg (Sched.rr_pos (S := Sq (Fintype.card D)) 0).le hc.le
    have h2 : ((Sq (Fintype.card D)).rr 0 * cC) ^ 2 ≤ (1 / 600) ^ 2 := pow_le_pow_left₀ h0 h1 2
    nlinarith
  have hμ := μ_le_two hS hc ht (Sq (Fintype.card D)).L le_rfl
  have hM : ∀ x, MassOK (m := Prog.k2 (Sq (Fintype.card D)).bexp + 10)
      (enc0S (Sq (Fintype.card D))) ((Sq (Fintype.card D)).dataW (σC hS τ) (θ x) cC)
      (Sq (Fintype.card D)).L (((cC : ℝ) : ℂ) • Xt hS (tgt x)) (ω x) := fun x =>
    massK_of_adm hS hc hcs hμ (hP x) _ le_rfl _ _ ((hP x).root_adm _ (hX1 x))
  -- the programs of the family
  obtain ⟨P, hPdef⟩ : ∃ P : Bits (Fin L) → (towq Dt).Prog,
      P = fun x => progOf hS τ (θ x) cC (Prog.k2 (Sq (Fintype.card D)).bexp + 10) Dt
        (((cC : ℝ) : ℂ) • Xt hS (tgt x)) (ω x) := ⟨_, rfl⟩
  have hsem : ∀ x, liftOp (wE hS) ((towq Dt).sem (P x)) =
      sampProg D hS τ (θ x) (tgt x) (ω x) := by
    intro x
    rw [hPdef]
    show liftOp (wE hS) ((towq Dt).sem (progOf hS τ (θ x) cC _ Dt _ (ω x))) = _
    rw [tower_sem_progOf hS τ (θ x) cC _ Dt _ _ (hM x)]
    rfl
  have hsel : ∀ adj : Bool, (selOpG fun x : Bits (Fin L) =>
      liftOp (wE hS) (execOp ((towq Dt).sem (P x)) adj true)) =
      selOpG fun x => execOp (sampProg D hS τ (θ x) (tgt x) (ω x)) adj true := by
    intro adj
    congr 1
    funext x
    rw [← execOp_liftOp (wE hS).injective, hsem]
  obtain ⟨tf, cf, hf, htf, hwf, ⟨hdf⟩⟩ := family_mode D hS Dt L P false
  obtain ⟨ta, ca, ha, hta, hwa, ⟨hda⟩⟩ := family_mode D hS Dt L P true
  rw [hsel] at hf ha
  -- the common bounds
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 ^ Fintype.card D := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (2 ^ L) := ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = 2 ^ ((L + 1) / 2) + 2 ^ (L / 2) := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by rw [hd]; exact one_le_pow₀ (by norm_num)
  have hs1 : 1 ≤ s := by rw [hs]; exact one_le_sqrt_two_pow L
  have hX : X ≤ 3 * s := by rw [hXd, hs]; exact two_pow_half_le L
  have hX0 : 0 ≤ X := by rw [hXd]; positivity
  have hcard : Fintype.card (towq Dt).Ev = T * 3 := (towerTriple _ _ _ Dt).card_Ev
  have hwid : ∀ e, (towq Dt).width e = w := (towerTriple _ _ _ Dt).width_eq
  have hsum := sum_one_add_width (towq Dt).width T w C (Fintype.card D) hcard hwid hT hA
  rw [← hd] at hsum
  have hsum0 : (0 : ℝ) ≤ ∑ e, ((1 + (towq Dt).width e : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hsumw : (∑ e, (((towq Dt).width e : ℕ) : ℝ)) ≤ C + C * d := by
    refine le_trans (Finset.sum_le_sum fun e _ => ?_) hsum
    push_cast; linarith
  have hgrid : (∑ e, ((2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) * (1 + (towq Dt).width e) : ℕ) : ℝ))
      ≤ 2 * X * ∑ e, ((1 + (towq Dt).width e : ℕ) : ℝ) := by
    rw [hXd, Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro e _
    push_cast; ring
  have hGT : (∑ e, ((L + 2 * (towq Dt).width e + (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) *
      (1 + (towq Dt).width e) : ℕ) : ℝ)) ≤
      C * (2 * s) + 2 * (∑ e, (((towq Dt).width e : ℕ) : ℝ)) +
        X * ∑ e, ((1 + (towq Dt).width e : ℕ) : ℝ) := by
    have e1 : (∑ e, ((L + 2 * (towq Dt).width e + (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) *
        (1 + (towq Dt).width e) : ℕ) : ℝ)) =
        ∑ _e : (towq Dt).Ev, (L : ℝ) + 2 * (∑ e, (((towq Dt).width e : ℕ) : ℝ)) +
          X * ∑ e, ((1 + (towq Dt).width e : ℕ) : ℝ) := by
      rw [hXd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      push_cast; ring
    rw [e1]
    have hL := L_le_two_sqrt L
    rw [← hs] at hL
    have hsL : ∑ _e : (towq Dt).Ev, (L : ℝ) = ((T * 3 : ℕ) : ℝ) * L := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    have h1 : ((T * 3 : ℕ) : ℝ) * L ≤ C * (2 * s) := mul_le_mul hT hL (Nat.cast_nonneg _) hC0
    linarith
  have h4w : (∑ e, (4 * (towq Dt).width e : ℝ)) = 4 * ∑ e, (((towq Dt).width e : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
  have htc' : (towq Dt).tcost (L / 2) ((L + 1) / 2) ≤ C * d * X := by
    have := htc (L / 2) ((L + 1) / 2)
    rw [← hd, show (2 : ℝ) ^ (L / 2) + 2 ^ ((L + 1) / 2) = X by rw [hXd]; ring] at this
    exact this
  have hwc' : (towq Dt).wcost (L / 2) ((L + 1) / 2) ≤ C * d * X := by
    have := hwc (L / 2) ((L + 1) / 2)
    rw [← hd, show (2 : ℝ) ^ (L / 2) + 2 ^ ((L + 1) / 2) = X by rw [hXd]; ring] at this
    exact this
  have hbf := mode_bounds (tw := (tf : ℝ)) hC0 hCw0.le hd1 hs1 hX0 hX hsum hsumw hsum0 hgrid htc' hGT
    (by rw [h4w] at hwf; linarith)
  have hba := mode_bounds (tw := (ta : ℝ)) hC0 hCw0.le hd1 hs1 hX0 hX hsum hsumw hsum0 hgrid htc' hGT
    (by rw [h4w] at hwa; linarith)
  have hwk : (concWork (Fintype.card D) : ℝ) ≤ Cw * d := by rw [hd]; exact hCw (Fintype.card D)
  have hqd : (Fintype.card D : ℝ) ≤ d := by
    rw [hd]; exact_mod_cast (Nat.lt_two_pow_self).le
  have hds : d ≤ d * s := le_mul_of_one_le_right (by linarith) hs1
  have hL := L_le_two_sqrt L
  rw [← hs] at hL
  -- the description sizes
  have hdesc : prepSz L (towq Dt).width + (towq Dt).scost (L / 2) ((L + 1) / 2) ≤
      (9 * C + 32 * C ^ 2) * (2 ^ Fintype.card D) ^ 4 * 2 ^ L := by
    have h2L : (2 : ℝ) ^ (L / 2) * 2 ^ ((L + 1) / 2) = 2 ^ L := by
      rw [← pow_add, show L / 2 + (L + 1) / 2 = L by omega]
    have hsc' := hsc (L / 2) ((L + 1) / 2)
    rw [h2L, ← hd] at hsc'
    have := desc_bound (towq Dt).width L hC0 hd1 hsum hsc'
    rw [hd] at this
    exact this
  have hgoal : (2 : ℝ) ^ Fintype.card D * Real.sqrt (2 ^ L) = d * s := by rw [hd, hs]
  rw [hgoal]
  refine ⟨tf + ta, cf.map (Sum.map id (Fin.castLE (Nat.le_add_right tf ta))),
    ca.map (Sum.map id (Fin.castLE (Nat.le_add_left ta tf))), ?_, ?_, ?_, ?_, ?_,
    ⟨(hdf.map _).mono hdesc⟩, ⟨(hda.map _).mono hdesc⟩⟩
  · have h := implements_pad (Nat.le_add_right tf ta) hf
    have e : (selOpG fun x : Bits (Fin L) => execOp (sampProg D hS τ (θ x) (tgt x) (ω x)) false true) =
        selectOp fun x => sampProg D hS τ (θ x) (tgt x) (ω x) := by
      rw [selectOp_eq_selOpG]
      rfl
    rwa [e] at h
  · have h := implements_pad (Nat.le_add_left ta tf) ha
    have e : (selOpG fun x : Bits (Fin L) => execOp (sampProg D hS τ (θ x) (tgt x) (ω x)) true true) =
        (selectOp fun x => sampProg D hS τ (θ x) (tgt x) (ω x))ᴴ := by
      rw [selectOp_eq_selOpG, selOpG_conjTranspose]
      rfl
    rwa [e] at h
  · rw [Circ.tcount_map]
    linarith [hbf.1]
  · rw [Circ.tcount_map]
    linarith [hba.1]
  · simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    have hf' := hbf.2
    have ha' := hba.2
    have hL' : (L : ℝ) ≤ 2 * (d * s) := by nlinarith
    have hq' : (Fintype.card D : ℝ) ≤ d * s := hqd.trans hds
    have hw' : (concWork (Fintype.card D) : ℝ) ≤ Cw * (d * s) := by
      have : Cw * d ≤ Cw * (d * s) := mul_le_mul_of_nonneg_left hds hCw0.le
      linarith
    have hCds : 0 ≤ C * (d * s) := by positivity
    have e : (100 * C + Cw + 100) * (d * s) =
        100 * (C * (d * s)) + Cw * (d * s) + 100 * (d * s) := by ring
    have e2 : 25 * C * (d * s) = 25 * (C * (d * s)) := by ring
    rw [e]
    rw [e2] at hf' ha'
    linarith

/-- **Proposition 7.6 for the concrete programs, from the tower bounds.** -/
theorem concFamily_of_counts (hC : TowerCounts) : ConcFamily := by
  obtain ⟨q₀, C₀, _, h⟩ := sampFamily_of_counts hC
  obtain ⟨n₀, hn₀⟩ := compiled_block eStart_ge kStart_ge kStart_spec
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (sched_OK eStart eStart_ge)
  obtain ⟨q₂, hq₂⟩ := wordsOK_wc0_Sq
  refine ⟨max (max q₀ q₂) (max n₀ n₁), C₀, fun D _ _ hq L tgt htgt => ?_⟩
  have hS : (Sq (Fintype.card D)).OK := (hn₁ (Fintype.card D + 1) (by omega)).1
  -- good realised samples
  have hX1 : ∀ x, ‖Xt hS (tgt x)‖ ≤ 1 := fun x => by rw [norm_Xt]; exact htgt x
  have hex : ∀ x, ∃ ω, GoodSamp (Sq (Fintype.card D)) (σC hS thr0) (Xt hS (tgt x)) ω := fun x =>
    hn₀ (Fintype.card D + 1) (by omega) (σC hS thr0) _ (hX1 x)
  have e : (fun x => concProg D (tgt x)) =
      fun x => sampProg D hS thr0 ((Sq (Fintype.card D)).wc0 (σC hS thr0)) (tgt x) (hex x).choose :=
    funext fun x => concProg_eq_sampProg hS (tgt x) (hex x)
  rw [e]
  obtain ⟨t, cf, ca, h1, h2, h3, h4, h5, -, -⟩ := h D (by omega) hS thr0 L tgt htgt
    (fun _ => (Sq (Fintype.card D)).wc0 (σC hS thr0))
    (fun _ => hq₂ (Fintype.card D) (by omega) (σC hS thr0)) fun x => (hex x).choose
  exact ⟨t, cf, ca, h1, h2, h3, h4, h5⟩

/-- **Proposition 7.6 for the programs of any selector passing the root test, from the tower
bounds.** Only the admissibility of the selected word choices is used, not the root test. -/
theorem selFamily_of_counts (hC : TowerCounts) (sel : Selector) {q₁ : ℕ} (hsel : sel.Passes q₁) :
    SelFamily sel := by
  obtain ⟨q₀, C₀, _, h⟩ := sampFamily_of_counts hC
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (sched_OK eStart eStart_ge)
  refine ⟨max (max q₀ q₁) n₁, C₀, fun D _ _ hq L tgt htgt => ?_⟩
  have hS : (Sq (Fintype.card D)).OK := (hn₁ (Fintype.card D + 1) (by omega)).1
  have e : (fun x => selProg sel D (tgt x)) =
      fun x => sampProg D hS (sel.thr (Fintype.card D)) (sel.wc D hS (tgt x)) (tgt x)
        (sel.samp D hS (tgt x)) :=
    funext fun x => selProg_eq sel hS (tgt x)
  rw [e]
  obtain ⟨t, cf, ca, h1, h2, h3, h4, h5, -, -⟩ := h D (by omega) hS (sel.thr (Fintype.card D)) L
    tgt htgt (fun x => sel.wc D hS (tgt x))
    (fun x => (hsel D (by omega) hS (tgt x) (htgt x)).1) fun x => sel.samp D hS (tgt x)
  exact ⟨t, cf, ca, h1, h2, h3, h4, h5⟩

end Root

end Graded

namespace Graded

namespace Root

/-- **The endpoint from the tower bounds**: Section 7's counts for the tower imply the graded
uniform synthesis theorem (with the counted circuit as witness). -/
theorem graded_uniform_of_counts (h : TowerCounts) : GradedUniformStatement :=
  Prog.graded_uniform_of_family (concFamily_of_counts h)

/-- **The endpoint for a selector**: with Section 7's counts, the programs of any selector
whose samples pass the root test form an instance of the interface of Proposition 3.1, from which
`graded_uniform_of_compiler` builds the counted circuit. -/
theorem graded_uniform_of_selector (h : TowerCounts) (sel : Prog.Selector) {q₁ : ℕ}
    (hsel : sel.Passes q₁) : GradedUniformStatement :=
  Prog.graded_uniform_of_selFamily sel hsel (selFamily_of_counts h sel hsel)

end Root

end Graded
