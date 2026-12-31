import GradedSynthesis.Root.Assemble
import GradedSynthesis.Count.Routes
import GradedSynthesis.Tower.TowerD

/-!
# Proposition 7.6 with explicit family circuits

`Root.sampFamily_of_counts` states that family circuits exist. Here they are explicit functions
of a tower description `Dt` and of the consumption data of its top level (`Tower.towerCons`), so
that the circuits of a compiler run are built from the routing graphs of `Dt`:

* `topDatum`: the top level's consumption datum at the family's label, relabelled and placed on
  the data and work wires; `famModeC`: one mode of the family circuit (root grids and the top
  level's consumption circuit, `FamilyG.famCirc`); `famCirc_spec`, `famModeC_spec`: its
  properties (the statement of `family_mode`);
* `family_of_modes`: the bounds of Proposition 7.6 for the two modes padded to common temporaries,
  from the tower bounds `TowerBoundD` (the arithmetic of `sampFamily_of_counts`);
* `famP`: the programs of the family; `famCF`, `famCA`: the explicit forward and
  actual-adjoint family circuits; **`sampFamilyC`**: Proposition 7.6 for them, for every tower
  description satisfying the tower bounds and every consumption data of its top level.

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

section Modes

variable {D : Type} [Fintype D] [DecidableEq D] (hS : (Sq (Fintype.card D)).OK) {T w : ℕ}
  (Dt : TDq (Fintype.card D) T w) (L : ℕ) (P : Bits (Fin L) → (towq Dt).Prog) (adj : Bool)

/-- **The top level's consumption datum** for the programs `P x` at the label values `x`,
relabelled to the label wires `Fin L` and placed on the data and work wires. -/
noncomputable def topDatum (cons : ConsFam (towq Dt)) :
    LConsD (Fin L) (D ⊕ Fin (concWork (Fintype.card D))) (towq Dt).Ev (towq Dt).width
      (fun x => (towq Dt).coeff (P x))
      (fun x => liftOp (wE hS) (execOp ((towq Dt).sem (P x)) adj true))
      ((towq Dt).tcost (L / 2) ((L + 1) / 2)) ((towq Dt).wcost (L / 2) ((L + 1) / 2))
      ((towq Dt).scost (L / 2) ((L + 1) / 2)) :=
  ((((cons (Fin (L / 2)) (Fin ((L + 1) / 2))
      (fun y => (P (y ∘ (eLab L).symm), adj, true))).relabel (eLab L)).mapX (wE hS)
      (wE hS).injective).congrF (by funext x; simp only [eLab_comp])).congrM
      (fun x => by simp only [eLab_comp]) |>.weaken (by simp) (by simp) (by simp)

/-- **One mode of the family circuit, explicit**: the root grids (Bell pairs and one grid per
root event) and the top level's consumption circuit. -/
noncomputable def famModeC (cons : ConsFam (towq Dt)) :
    Circ ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕
      Fin (Fintype.card ((topDatum hS Dt L P adj cons).T ⊕ FamilyG.GT L (towq Dt).width))) :=
  FamilyG.famCirc (topDatum hS Dt L P adj cons).lay (fun x => (towq Dt).coeff (P x))
    (topDatum hS Dt L P adj cons).c

/-- **One mode of the family circuit for any top-level datum** (the statement of
`family_mode`). -/
theorem famCirc_spec
    (d' : LConsD (Fin L) (D ⊕ Fin (concWork (Fintype.card D))) (towq Dt).Ev (towq Dt).width
      (fun x => (towq Dt).coeff (P x))
      (fun x => liftOp (wE hS) (execOp ((towq Dt).sem (P x)) adj true))
      ((towq Dt).tcost (L / 2) ((L + 1) / 2)) ((towq Dt).wcost (L / 2) ((L + 1) / 2))
      ((towq Dt).scost (L / 2) ((L + 1) / 2))) :
    Implements (FamilyG.famCirc d'.lay (fun x => (towq Dt).coeff (P x)) d'.c)
        (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D))))
          (Fin (Fintype.card (d'.T ⊕ FamilyG.GT L (towq Dt).width))))
        (selOpG fun x => liftOp (wE hS) (execOp ((towq Dt).sem (P x)) adj true)) ∧
      ((FamilyG.famCirc d'.lay (fun x => (towq Dt).coeff (P x)) d'.c).tcount : ℝ) ≤
        (∑ e, ((2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) * (1 + (towq Dt).width e) :
          ℕ) : ℝ)) + (towq Dt).tcost (L / 2) ((L + 1) / 2) ∧
      ((Fintype.card (d'.T ⊕ FamilyG.GT L (towq Dt).width) : ℕ) : ℝ) ≤
        (towq Dt).wcost (L / 2) ((L + 1) / 2) + ∑ e, (4 * (towq Dt).width e : ℝ) +
        ∑ e, ((L + 2 * (towq Dt).width e + (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) *
          (1 + (towq Dt).width e) : ℕ) : ℝ) ∧
      Nonempty (Describes (FamilyG.famCirc d'.lay (fun x => (towq Dt).coeff (P x)) d'.c)
        (prepSz L (towq Dt).width + (towq Dt).scost (L / 2) ((L + 1) / 2))) := by
  obtain ⟨T', _, _, lay, c, hc, htc, hwc, hd⟩ := d'
  refine ⟨FamilyG.famCirc_implements lay _ hc, ?_, ?_, ?_⟩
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

/-- **One mode of the family circuit** (explicit, from the top level's consumption data). -/
theorem famModeC_spec (cons : ConsFam (towq Dt)) :
    Implements (famModeC hS Dt L P adj cons)
        (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D))))
          (Fin (Fintype.card ((topDatum hS Dt L P adj cons).T ⊕ FamilyG.GT L (towq Dt).width))))
        (selOpG fun x => liftOp (wE hS) (execOp ((towq Dt).sem (P x)) adj true)) ∧
      ((famModeC hS Dt L P adj cons).tcount : ℝ) ≤
        (∑ e, ((2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) * (1 + (towq Dt).width e) :
          ℕ) : ℝ)) + (towq Dt).tcost (L / 2) ((L + 1) / 2) ∧
      ((Fintype.card ((topDatum hS Dt L P adj cons).T ⊕ FamilyG.GT L (towq Dt).width) : ℕ) : ℝ) ≤
        (towq Dt).wcost (L / 2) ((L + 1) / 2) + ∑ e, (4 * (towq Dt).width e : ℝ) +
        ∑ e, ((L + 2 * (towq Dt).width e + (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) *
          (1 + (towq Dt).width e) : ℕ) : ℝ) ∧
      Nonempty (Describes (famModeC hS Dt L P adj cons)
        (prepSz L (towq Dt).width + (towq Dt).scost (L / 2) ((L + 1) / 2))) :=
  famCirc_spec hS Dt L P adj (topDatum hS Dt L P adj cons)

/-- **The description of one mode of the family circuit** (explicit): the root
grids as a gate list, then the description of the top level's consumption circuit. -/
noncomputable def famDescC
    (d' : LConsD (Fin L) (D ⊕ Fin (concWork (Fintype.card D))) (towq Dt).Ev (towq Dt).width
      (fun x => (towq Dt).coeff (P x))
      (fun x => liftOp (wE hS) (execOp ((towq Dt).sem (P x)) adj true))
      ((towq Dt).tcost (L / 2) ((L + 1) / 2)) ((towq Dt).wcost (L / 2) ((L + 1) / 2))
      ((towq Dt).scost (L / 2) ((L + 1) / 2))) :
    Describes (FamilyG.famCirc d'.lay (fun x => (towq Dt).coeff (P x)) d'.c)
      (prepSz L (towq Dt).width + (towq Dt).scost (L / 2) ((L + 1) / 2)) := by
  unfold FamilyG.famCirc
  exact (((Describes.ofList _).seq (d'.hd.map _)).map _).mono (by
    have := length_prep_le (D := D) (wk := concWork (Fintype.card D)) d'.lay
      (fun x => (towq Dt).coeff (P x))
    linarith)

/-- The description of one mode for the top level's consumption data. -/
noncomputable def famModeDesc (cons : ConsFam (towq Dt)) :
    Describes (famModeC hS Dt L P adj cons)
      (prepSz L (towq Dt).width + (towq Dt).scost (L / 2) ((L + 1) / 2)) :=
  famDescC hS Dt L P adj (topDatum hS Dt L P adj cons)

end Modes

/-- **The description bound, additional to Proposition 7.6**, for a tower description with the
bounds `TowerBoundD` (the description part of `family_of_modes`). -/
lemma family_desc_le {D : Type} [Fintype D] {T w : ℕ} (Dt : TDq (Fintype.card D) T w) {C : ℝ}
    (hC0 : 0 ≤ C) (hDt : TowerBoundD (Fintype.card D) C Dt) (L : ℕ) :
    prepSz L (towq Dt).width + (towq Dt).scost (L / 2) ((L + 1) / 2) ≤
      (9 * C + 32 * C ^ 2) * (2 ^ Fintype.card D) ^ 4 * 2 ^ L := by
  obtain ⟨-, -, hT, hA, hsc⟩ := hDt
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 ^ Fintype.card D := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by rw [hd]; exact one_le_pow₀ (by norm_num)
  have hcard : Fintype.card (towq Dt).Ev = T * 3 := (towerTriple _ _ _ Dt).card_Ev
  have hwid : ∀ e, (towq Dt).width e = w := (towerTriple _ _ _ Dt).width_eq
  have hsum := sum_one_add_width (towq Dt).width T w C (Fintype.card D) hcard hwid hT hA
  rw [← hd] at hsum
  have h2L : (2 : ℝ) ^ (L / 2) * 2 ^ ((L + 1) / 2) = 2 ^ L := by
    rw [← pow_add, show L / 2 + (L + 1) / 2 = L by omega]
  have hsc' := hsc (L / 2) ((L + 1) / 2)
  rw [h2L, ← hd] at hsc'
  have := desc_bound (towq Dt).width L hC0 hd1 hsum hsc'
  rw [hd] at this
  exact this

/-! ### The bounds of Proposition 7.6 for two modes -/

set_option maxHeartbeats 1000000 in
/-- **The bounds of Proposition 7.6** for two mode circuits of a tower with the bounds
`TowerBoundD`, padded to common temporaries (the arithmetic of `sampFamily_of_counts`). -/
theorem family_of_modes {D : Type} [Fintype D] [DecidableEq D] (hS : (Sq (Fintype.card D)).OK)
    {T w : ℕ} (Dt : TDq (Fintype.card D) T w) {C Cw : ℝ} (hC0 : 0 ≤ C) (hCw0 : 0 < Cw)
    (hCw : ∀ q, (concWork q : ℝ) ≤ Cw * 2 ^ q) (hDt : TowerBoundD (Fintype.card D) C Dt)
    (L : ℕ) (P : Bits (Fin L) → (towq Dt).Prog)
    (V : Bits (Fin L) → Op (D ⊕ Fin (concWork (Fintype.card D))))
    (hsel : ∀ adj : Bool, (selOpG fun x : Bits (Fin L) =>
      liftOp (wE hS) (execOp ((towq Dt).sem (P x)) adj true)) =
      selOpG fun x => execOp (V x) adj true)
    {tf ta : ℕ} (cf : Circ ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin tf))
    (ca : Circ ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin ta))
    (hf : Implements cf (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin tf))
      (selOpG fun x => liftOp (wE hS) (execOp ((towq Dt).sem (P x)) false true)))
    (htf : (cf.tcount : ℝ) ≤ (∑ e, ((2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) *
      (1 + (towq Dt).width e) : ℕ) : ℝ)) + (towq Dt).tcost (L / 2) ((L + 1) / 2))
    (hwf : (tf : ℝ) ≤ (towq Dt).wcost (L / 2) ((L + 1) / 2) + ∑ e, (4 * (towq Dt).width e : ℝ) +
      ∑ e, ((L + 2 * (towq Dt).width e + (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) *
        (1 + (towq Dt).width e) : ℕ) : ℝ))
    (hdf : Describes cf (prepSz L (towq Dt).width + (towq Dt).scost (L / 2) ((L + 1) / 2)))
    (ha : Implements ca (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin ta))
      (selOpG fun x => liftOp (wE hS) (execOp ((towq Dt).sem (P x)) true true)))
    (hta : (ca.tcount : ℝ) ≤ (∑ e, ((2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) *
      (1 + (towq Dt).width e) : ℕ) : ℝ)) + (towq Dt).tcost (L / 2) ((L + 1) / 2))
    (hwa : (ta : ℝ) ≤ (towq Dt).wcost (L / 2) ((L + 1) / 2) + ∑ e, (4 * (towq Dt).width e : ℝ) +
      ∑ e, ((L + 2 * (towq Dt).width e + (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) *
        (1 + (towq Dt).width e) : ℕ) : ℝ))
    (hda : Describes ca (prepSz L (towq Dt).width + (towq Dt).scost (L / 2) ((L + 1) / 2))) :
    Implements (cf.map (Sum.map id (Fin.castLE (Nat.le_add_right tf ta))))
        (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin (tf + ta)))
        (selectOp V) ∧
      Implements (ca.map (Sum.map id (Fin.castLE (Nat.le_add_left ta tf))))
        (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin (tf + ta)))
        (selectOp V)ᴴ ∧
      ((cf.map (Sum.map id (Fin.castLE (Nat.le_add_right tf ta)))).tcount : ℝ) ≤
        (100 * C + Cw + 100) * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
      ((ca.map (Sum.map id (Fin.castLE (Nat.le_add_left ta tf)))).tcount : ℝ) ≤
        (100 * C + Cw + 100) * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
      (Fintype.card ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin (tf + ta)) : ℝ) ≤
        (100 * C + Cw + 100) * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
      Nonempty (Describes (cf.map (Sum.map id (Fin.castLE (Nat.le_add_right tf ta))))
        ((9 * C + 32 * C ^ 2) * (2 ^ Fintype.card D) ^ 4 * 2 ^ L)) ∧
      Nonempty (Describes (ca.map (Sum.map id (Fin.castLE (Nat.le_add_left ta tf))))
        ((9 * C + 32 * C ^ 2) * (2 ^ Fintype.card D) ^ 4 * 2 ^ L)) := by
  obtain ⟨htc, hwc, hT, hA, hsc⟩ := hDt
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨(hdf.map _).mono hdesc⟩, ⟨(hda.map _).mono hdesc⟩⟩
  · have h := implements_pad (Nat.le_add_right tf ta) hf
    have e : (selOpG fun x : Bits (Fin L) => execOp (V x) false true) =
        selectOp fun x => V x := by
      rw [selectOp_eq_selOpG]
      rfl
    rwa [e] at h
  · have h := implements_pad (Nat.le_add_left ta tf) ha
    have e : (selOpG fun x : Bits (Fin L) => execOp (V x) true true) =
        (selectOp fun x => V x)ᴴ := by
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

/-! ### The explicit family circuits -/

section Family

variable {D : Type} [Fintype D] [DecidableEq D] (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ)
  {T w : ℕ} (Dt : TDq (Fintype.card D) T w) {L : ℕ}
  (tgt : Bits (Fin L) → Matrix (Bits D) (Bits D) ℂ) (θ : Bits (Fin L) → (Sq (Fintype.card D)).WC)
  (ω : Bits (Fin L) → Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L)
  (cons : ConsFam (towq Dt))

/-- **The programs of the family**: at the label value `x`, the tower program of the sample
`ω x` of the target `c X'_x` with the words `θ x` (`Tower/Ident.lean`). -/
noncomputable def famP : Bits (Fin L) → (towq Dt).Prog := fun x =>
  progOf hS τ (θ x) cC (Prog.k2 (Sq (Fintype.card D)).bexp + 10) Dt
    (((cC : ℝ) : ℂ) • Xt hS (tgt x)) (ω x)

/-- The temporaries of one mode. -/
noncomputable def famTF (adj : Bool) : ℕ :=
  Fintype.card ((topDatum hS Dt L (famP hS τ Dt tgt θ ω) adj cons).T ⊕
    FamilyG.GT L (towq Dt).width)

/-- **The forward family circuit, explicit.** -/
noncomputable def famCF :
    Circ ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕
      Fin (famTF hS τ Dt tgt θ ω cons false + famTF hS τ Dt tgt θ ω cons true)) :=
  (famModeC hS Dt L (famP hS τ Dt tgt θ ω) false cons).map
    (Sum.map id (Fin.castLE (Nat.le_add_right _ _)))

/-- **The actual-adjoint family circuit, explicit.** -/
noncomputable def famCA :
    Circ ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕
      Fin (famTF hS τ Dt tgt θ ω cons false + famTF hS τ Dt tgt θ ω cons true)) :=
  (famModeC hS Dt L (famP hS τ Dt tgt θ ω) true cons).map
    (Sum.map id (Fin.castLE (Nat.le_add_left _ _)))

/-- **The description of the forward family circuit** (explicit). -/
noncomputable def famDescF :
    Describes (famCF hS τ Dt tgt θ ω cons)
      (prepSz L (towq Dt).width + (towq Dt).scost (L / 2) ((L + 1) / 2)) :=
  (famModeDesc hS Dt L (famP hS τ Dt tgt θ ω) false cons).map _

/-- **The description of the actual-adjoint family circuit** (explicit). -/
noncomputable def famDescA :
    Describes (famCA hS τ Dt tgt θ ω cons)
      (prepSz L (towq Dt).width + (towq Dt).scost (L / 2) ((L + 1) / 2)) :=
  (famModeDesc hS Dt L (famP hS τ Dt tgt θ ω) true cons).map _

end Family

set_option maxHeartbeats 1000000 in
/-- **Proposition 7.6 with explicit family circuits.** For every tower description `Dt` with the
tower bounds `TowerBoundD` (constant `C`) and every consumption data `cons` of its top level, the
explicit circuits `famCF`, `famCA` implement the selected program unitaries
`sampProg D hS τ (θ x) (tgt x) (ω x)`, forward and actual adjoint, with the counts of
Proposition 7.6 (constants `100 C + Cw + 100` and `9 C + 32 C²`). -/
theorem sampFamilyC : ∃ (q₀ : ℕ) (Cw : ℝ), 0 < Cw ∧ ∀ (C : ℝ), 0 ≤ C →
    ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
    ∀ (hS : (Sq (Fintype.card D)).OK) {T w : ℕ} (Dt : TDq (Fintype.card D) T w),
      TowerBoundD (Fintype.card D) C Dt → ∀ (cons : ConsFam (towq Dt)) (τ : ℕ → ℝ) (L : ℕ)
      (tgt : Bits (Fin L) → Matrix (Bits D) (Bits D) ℂ), (∀ x, ‖tgt x‖ ≤ 1) →
      ∀ θ : Bits (Fin L) → (Sq (Fintype.card D)).WC,
        (∀ x, (Sq (Fintype.card D)).WordsOK (σC hS τ) (θ x) cC) →
      ∀ ω : Bits (Fin L) → Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L,
        Implements (famCF hS τ Dt tgt θ ω cons)
          (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) _)
          (selectOp fun x => sampProg D hS τ (θ x) (tgt x) (ω x)) ∧
        Implements (famCA hS τ Dt tgt θ ω cons)
          (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) _)
          (selectOp fun x => sampProg D hS τ (θ x) (tgt x) (ω x))ᴴ ∧
        ((famCF hS τ Dt tgt θ ω cons).tcount : ℝ) ≤
          (100 * C + Cw + 100) * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        ((famCA hS τ Dt tgt θ ω cons).tcount : ℝ) ≤
          (100 * C + Cw + 100) * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        (Fintype.card ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕
          Fin (famTF hS τ Dt tgt θ ω cons false + famTF hS τ Dt tgt θ ω cons true)) : ℝ) ≤
          (100 * C + Cw + 100) * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        Nonempty (Describes (famCF hS τ Dt tgt θ ω cons)
          ((9 * C + 32 * C ^ 2) * (2 ^ Fintype.card D) ^ 4 * 2 ^ L)) ∧
        Nonempty (Describes (famCA hS τ Dt tgt θ ω cons)
          ((9 * C + 32 * C ^ 2) * (2 ^ Fintype.card D) ^ 4 * 2 ^ L)) := by
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hypW_eventually eStart_ge kStart_ge kStart_spec)
  obtain ⟨Cw, hCw0, hCw⟩ := concWork_le
  refine ⟨n₁, Cw, hCw0, fun C hC0 D _ _ hq hS T w Dt hDt cons τ L tgt htgt θ hθ ω => ?_⟩
  have hP := fun x => (hn₁ (Fintype.card D + 1) (by omega)).2 (σC hS τ) (θ x) (hθ x)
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
  have hPdef : famP hS τ Dt tgt θ ω = fun x => progOf hS τ (θ x) cC
      (Prog.k2 (Sq (Fintype.card D)).bexp + 10) Dt (((cC : ℝ) : ℂ) • Xt hS (tgt x)) (ω x) := rfl
  have hsem : ∀ x, liftOp (wE hS) ((towq Dt).sem (famP hS τ Dt tgt θ ω x)) =
      sampProg D hS τ (θ x) (tgt x) (ω x) := by
    intro x
    rw [hPdef]
    show liftOp (wE hS) ((towq Dt).sem (progOf hS τ (θ x) cC _ Dt _ (ω x))) = _
    rw [tower_sem_progOf hS τ (θ x) cC _ Dt _ _ (hM x)]
    rfl
  have hsel : ∀ adj : Bool, (selOpG fun x : Bits (Fin L) =>
      liftOp (wE hS) (execOp ((towq Dt).sem (famP hS τ Dt tgt θ ω x)) adj true)) =
      selOpG fun x => execOp (sampProg D hS τ (θ x) (tgt x) (ω x)) adj true := by
    intro adj
    congr 1
    funext x
    rw [← execOp_liftOp (wE hS).injective, hsem]
  obtain ⟨hf, htf, hwf, ⟨hdf⟩⟩ := famModeC_spec hS Dt L (famP hS τ Dt tgt θ ω) false cons
  obtain ⟨ha, hta, hwa, ⟨hda⟩⟩ := famModeC_spec hS Dt L (famP hS τ Dt tgt θ ω) true cons
  exact family_of_modes hS Dt hC0 hCw0 hCw hDt L (famP hS τ Dt tgt θ ω)
    (fun x => sampProg D hS τ (θ x) (tgt x) (ω x)) hsel _ _ hf htf hwf hdf ha hta hwa hda

end Root

end Graded
