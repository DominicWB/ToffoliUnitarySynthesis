import GradedSynthesis.Root.FamilyCard

/-!
# Proposition 7.6 in all its modes: a direction and an enable chosen by the label

Proposition 7.6 states its bound, with one number of temporary wires for all modes, when
the program at each label is applied forward, as its actual adjoint or not at all, as chosen by
the label, among them the coherently enabled mode, whose enable occupies one further label wire.
Its template is invoked with a program, a direction and an enable chosen by the label value `x`
(Lemma 7.1: the program, its adjoint or the identity), and the proof of Proposition 7.6 applies
Lemma 7.1 with the program index included in the preserved label.

Here the mode is a function `md : Bits (Fin L) → Bool × Bool` of the label: at the label value `x`
the selected operation is `execOp U (md x).1 (md x).2` (`Phys/LevelImpl.lean`): the program
unitary `U`, its actual adjoint `Uᴴ` (direction `true`), or the identity (enable `false`). The
constant modes `(false, true)` and `(true, true)` are the forward and actual-adjoint modes of
`Root.sampFamily_of_counts`; an enable read from one label wire is the coherently enabled mode
(`sampFamily_enabled_of_counts`). One temporary count serves every mode.

The theorems below other than `family_mode_md` (whose premises are in its docstring) hold for
some `q₀` and `C₀`, chosen first, for every data register `D` (finite, decidable equality) with
`q₀ ≤ |D|` (`d = 2^|D|`), every label width `L` (or every `m ≥ 1`) and contraction targets
(`‖tgt x‖ ≤ 1`); the sampled forms also take the schedule properties `hS : (Sq |D|).OK`, any clip
thresholds `τ`, admissible word choices (`WordsOK (σC hS τ) (θ x) cC`) and arbitrary samples
`ω`, and `selFamily_modes_of_counts` takes a selector `sel` with `sel.Passes q₁` before `q₀`. The
`Root` theorems assume `TowerCounts`; their `Count` instances use `Count.towerCounts` (no
hypothesis `TowerCounts`). Each gives one temporary count `t` before the mode (or the direction)
is chosen.

* `family_mode_md`: `Root.family_mode` with a label-dependent direction and enable.
* `sampFamily_modes_of_counts`, `concFamily_modes_of_counts`, `selFamily_modes_of_counts`:
  `m = 2^L` labels, for arbitrary samples with admissible words, for the concrete programs and
  for the programs of a selector with `sel.Passes`, from `TowerCounts`, cost `C₀ d √(2^L)`.
* `sampFamily_enabled_of_counts`, `concFamily_enabled_of_counts`: the coherently enabled mode, the
  enable on label wire `0` and a direction chosen by the remaining `L` label wires.
* `sampFamily_modes_card`, `concFamily_modes_card` and their `Count` instances: every finite
  `m ≥ 1`, padded to `2^⌈log₂ m⌉` labels as in `Root/FamilyCard.lean`, cost `C₀ d √m`.
* `sampFamily_enabled_card`, `concFamily_enabled_card` and their `Count` instances: the
  coherently enabled mode for every finite `m ≥ 1`, a dedicated enable wire `0` beside the
  `⌈log₂ m⌉` padded label wires, cost `C₀ d √m`.

`Root.family_mode`, `Root.sampFamily_of_counts`, `Prog.ConcFamily`, `Root.concFamily_of_counts` and
`FixedAccuracyCompiler` use the two-mode form of the interface of Proposition 3.1. The proof of
`Count.graded_uniform` does not depend on this file.

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Root

open Prog Tower Sec4 Sec4.Sched Node FamilyBuild

/-- **One mode-selected family circuit** (helper for Proposition 7.6, in all modes):
`Root.family_mode` with the constant direction `adj` replaced by a label-dependent direction and
enable `md x = (adj, en)`. Premises: a data register `D` (finite, decidable equality) with the
schedule properties `hS : (Sq |D|).OK`, a tower description `Dt : TDq |D| T w`, a label width `L`,
programs `P x` of the tower at the label values `x`, and the mode
`md : Bits (Fin L) → Bool × Bool`. Conclusion: a circuit with `t` temporaries implementing the
selection of `liftOp (wE hS) (execOp ((towq Dt).sem (P x)) (md x).1 (md x).2)` on the clean
embedding, with the same non-Clifford and temporary bounds as `Root.family_mode` (they do not
depend on the mode). -/
theorem family_mode_md (D : Type) [Fintype D] [DecidableEq D] (hS : (Sq (Fintype.card D)).OK)
    {T w : ℕ} (Dt : TDq (Fintype.card D) T w) (L : ℕ) (P : Bits (Fin L) → (towq Dt).Prog)
    (md : Bits (Fin L) → Bool × Bool) :
    ∃ (t : ℕ) (c : Circ ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t)),
      Implements c (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
        (selOpG fun x => liftOp (wE hS) (execOp ((towq Dt).sem (P x)) (md x).1 (md x).2)) ∧
      (c.tcount : ℝ) ≤ (∑ e, ((2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) * (1 + (towq Dt).width e) :
          ℕ) : ℝ)) + (towq Dt).tcost (L / 2) ((L + 1) / 2) ∧
      (t : ℝ) ≤ (towq Dt).wcost (L / 2) ((L + 1) / 2) + ∑ e, (4 * (towq Dt).width e : ℝ) +
        ∑ e, ((L + 2 * (towq Dt).width e + (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) *
          (1 + (towq Dt).width e) : ℕ) : ℝ) := by
  have hL : LCons (Fin (L / 2) ⊕ Fin ((L + 1) / 2)) ((towq Dt).W ⊕ (towq Dt).Dw) (towq Dt).Ev
      (towq Dt).width (fun y => (towq Dt).coeff (P (y ∘ (eLab L).symm)))
      (fun y => execOp ((towq Dt).sem (P (y ∘ (eLab L).symm))) (md (y ∘ (eLab L).symm)).1
        (md (y ∘ (eLab L).symm)).2)
      ((towq Dt).tcost (Fintype.card (Fin (L / 2))) (Fintype.card (Fin ((L + 1) / 2))))
      ((towq Dt).wcost (Fintype.card (Fin (L / 2))) (Fintype.card (Fin ((L + 1) / 2))))
      ((towq Dt).scost (Fintype.card (Fin (L / 2))) (Fintype.card (Fin ((L + 1) / 2)))) :=
    (towq Dt).consume (Fin (L / 2)) (Fin ((L + 1) / 2))
      (fun y => (P (y ∘ (eLab L).symm), (md (y ∘ (eLab L).symm)).1, (md (y ∘ (eLab L).symm)).2))
  have h2 := (hL.relabel (eLab L)).mapX (wE hS) (wE hS).injective
  -- the consumer also carries a description of its circuit (`hd`), not used here
  obtain ⟨T', _, _, lay, c, hc, htc, hwc, -⟩ := h2
  simp only [eLab_comp] at hc
  simp only [Fintype.card_fin] at htc hwc
  refine ⟨Fintype.card (T' ⊕ FamilyG.GT L (towq Dt).width), FamilyG.famCirc lay _ c,
    FamilyG.famCirc_implements lay _ hc, ?_, ?_⟩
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

/-- **Proposition 7.6 in all modes, for arbitrary samples, from the tower bounds**
(`TowerCounts`): a direction and an enable chosen by the label (Lemma 7.1 and Proposition 7.6:
the program, its actual adjoint or the identity, as chosen by the label, as in Eq. (40)). For
some `q₀` and `C₀`, every data register `D` (finite, decidable equality) with `q₀ ≤ |D|` and the
schedule properties `hS : (Sq |D|).OK`, every choice `τ` of the clip thresholds, every label
width `L`, every family `tgt` of contractions (`‖tgt x‖ ≤ 1`), every assignment `θ` of admissible
word choices (`WordsOK (σC hS τ) (θ x) cC`) and every assignment `ω` of samples of the program
sampler's tree, there is one temporary count `t` such that for **every** mode
`md : Bits (Fin L) → Bool × Bool` the selection of
`execOp (sampProg D hS τ (θ x) (tgt x) (ω x)) (md x).1 (md x).2` (the program, its actual
adjoint, or the identity, by label) is implemented on the clean embedding with
worst-record non-Clifford count and total width at most `C₀ d √(2^L)` (`d = 2^|D|`). The modes
`md ≡ (false, true)` and `md ≡ (true, true)` are the two modes of `sampFamily_of_counts`. -/
theorem sampFamily_modes_of_counts (hC : TowerCounts) :
    ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
      ∀ (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ) (L : ℕ)
        (tgt : Bits (Fin L) → Matrix (Bits D) (Bits D) ℂ), (∀ x, ‖tgt x‖ ≤ 1) →
      ∀ θ : Bits (Fin L) → (Sq (Fintype.card D)).WC,
        (∀ x, (Sq (Fintype.card D)).WordsOK (σC hS τ) (θ x) cC) →
      ∀ ω : Bits (Fin L) → Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L,
      ∃ t : ℕ, ∀ md : Bits (Fin L) → Bool × Bool,
      ∃ c : Circ ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t),
        Implements c (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun x => execOp (sampProg D hS τ (θ x) (tgt x) (ω x)) (md x).1 (md x).2) ∧
        (c.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        (Fintype.card ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t) : ℝ) ≤
          C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) := by
  obtain ⟨q₀, C, hC0, hq₀⟩ := hC
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 (hypW_eventually eStart_ge kStart_ge kStart_spec)
  obtain ⟨Cw, hCw0, hCw⟩ := concWork_le
  refine ⟨max q₀ n₁, 100 * C + Cw + 100, fun D _ _ hq hS τ L tgt htgt θ hθ ω => ?_⟩
  have hP := fun x => (hn₁ (Fintype.card D + 1) (by omega)).2 (σC hS τ) (θ x) (hθ x)
  -- the `TowerBound` also bounds the description sizes (`-`), not used here
  obtain ⟨T, w, Dt, htc, hwc, hT, hA, -⟩ := hq₀ (Fintype.card D) (by omega) hS
  have hX1 : ∀ x, ‖Xt hS (tgt x)‖ ≤ 1 := fun x => by rw [norm_Xt]; exact htgt x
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
  have hsel : ∀ md : Bits (Fin L) → Bool × Bool, (selOpG fun x : Bits (Fin L) =>
      liftOp (wE hS) (execOp ((towq Dt).sem (P x)) (md x).1 (md x).2)) =
      selectOp fun x => execOp (sampProg D hS τ (θ x) (tgt x) (ω x)) (md x).1 (md x).2 := by
    intro md
    rw [selectOp_eq_selOpG]
    congr 1
    funext x
    rw [← execOp_liftOp (wE hS).injective, hsem]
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
  -- one temporary bound for every mode
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (towq Dt).wcost (L / 2) ((L + 1) / 2) +
      ∑ e, (4 * (towq Dt).width e : ℝ) +
      ∑ e, ((L + 2 * (towq Dt).width e + (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) *
        (1 + (towq Dt).width e) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hbB := mode_bounds (tw := B) hC0 hCw0.le hd1 hs1 hX0 hX hsum hsumw hsum0 hgrid htc' hGT
    (by rw [hB, h4w]; linarith)
  have hwk : (concWork (Fintype.card D) : ℝ) ≤ Cw * d := by rw [hd]; exact hCw (Fintype.card D)
  have hqd : (Fintype.card D : ℝ) ≤ d := by
    rw [hd]; exact_mod_cast (Nat.lt_two_pow_self).le
  have hds : d ≤ d * s := le_mul_of_one_le_right (by linarith) hs1
  have hL := L_le_two_sqrt L
  rw [← hs] at hL
  have hgoal : (2 : ℝ) ^ Fintype.card D * Real.sqrt (2 ^ L) = d * s := by rw [hd, hs]
  rw [hgoal]
  refine ⟨⌊B⌋₊, fun md => ?_⟩
  obtain ⟨tm, c, hcm, htcm, hwcm⟩ := family_mode_md D hS Dt L P md
  rw [← hB] at hwcm
  have htm : tm ≤ ⌊B⌋₊ := Nat.le_floor hwcm
  have hB0 : 0 ≤ B := (Nat.cast_nonneg _).trans hwcm
  refine ⟨c.map (Sum.map id (Fin.castLE htm)), ?_, ?_, ?_⟩
  · have h := implements_pad htm hcm
    rwa [hsel] at h
  · rw [Circ.tcount_map]
    linarith [hbB.1]
  · simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    have hf' := hbB.2
    have hfl : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le hB0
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
    rw [e2] at hf'
    linarith

/-- **Proposition 7.6 in all modes for the concrete programs, from the tower bounds**
(`TowerCounts`): a direction and an enable chosen by the label (Lemma 7.1 and Proposition 7.6).
For some `q₀` and `C₀`, every data register `D` (finite, decidable equality) with `q₀ ≤ |D|`,
every label width `L` and every family `tgt` of contractions (`‖tgt x‖ ≤ 1`), there is one
temporary count `t` such that for **every** mode `md : Bits (Fin L) → Bool × Bool` the selection
of `execOp (concProg D (tgt x)) (md x).1 (md x).2` is implemented on the clean embedding with
worst-record non-Clifford count and total width at most `C₀ d √(2^L)` (`d = 2^|D|`). The modes
`md ≡ (false, true)` and `md ≡ (true, true)` are the two modes of `ConcFamily`. -/
theorem concFamily_modes_of_counts (hC : TowerCounts) :
    ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
      ∀ (L : ℕ) (tgt : Bits (Fin L) → Matrix (Bits D) (Bits D) ℂ), (∀ x, ‖tgt x‖ ≤ 1) →
      ∃ t : ℕ, ∀ md : Bits (Fin L) → Bool × Bool,
      ∃ c : Circ ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t),
        Implements c (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun x => execOp (concProg D (tgt x)) (md x).1 (md x).2) ∧
        (c.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        (Fintype.card ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t) : ℝ) ≤
          C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) := by
  obtain ⟨q₀, C₀, h⟩ := sampFamily_modes_of_counts hC
  obtain ⟨n₀, hn₀⟩ := compiled_block eStart_ge kStart_ge kStart_spec
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 (sched_OK eStart eStart_ge)
  obtain ⟨q₂, hq₂⟩ := wordsOK_wc0_Sq
  refine ⟨max (max q₀ q₂) (max n₀ n₁), C₀, fun D _ _ hq L tgt htgt => ?_⟩
  have hS : (Sq (Fintype.card D)).OK := (hn₁ (Fintype.card D + 1) (by omega)).1
  have hX1 : ∀ x, ‖Xt hS (tgt x)‖ ≤ 1 := fun x => by rw [norm_Xt]; exact htgt x
  have hex : ∀ x, ∃ ω, GoodSamp (Sq (Fintype.card D)) (σC hS thr0) (Xt hS (tgt x)) ω := fun x =>
    hn₀ (Fintype.card D + 1) (by omega) (σC hS thr0) _ (hX1 x)
  obtain ⟨t, ht⟩ := h D (by omega) hS thr0 L tgt htgt
    (fun _ => (Sq (Fintype.card D)).wc0 (σC hS thr0))
    (fun _ => hq₂ (Fintype.card D) (by omega) (σC hS thr0)) fun x => (hex x).choose
  refine ⟨t, fun md => ?_⟩
  have e : (fun x => execOp (concProg D (tgt x)) (md x).1 (md x).2) =
      fun x => execOp (sampProg D hS thr0 ((Sq (Fintype.card D)).wc0 (σC hS thr0)) (tgt x)
        (hex x).choose) (md x).1 (md x).2 :=
    funext fun x => by rw [concProg_eq_sampProg hS (tgt x) (hex x)]
  rw [e]
  exact ht md

/-- **Proposition 7.6 in all modes for the programs of a selector, from the tower
bounds** (`TowerCounts`): a direction and an enable chosen by the label (Lemma 7.1 and
Proposition 7.6).
Premises: the tower bounds `hC`, a selector `sel` and `hsel : sel.Passes q₁`.
For some `q₀` and `C₀`, every data register `D` (finite, decidable equality) with `q₀ ≤ |D|`,
every label width `L` and every family `tgt` of contractions (`‖tgt x‖ ≤ 1`), there is one
temporary count `t` such that for **every** mode `md : Bits (Fin L) → Bool × Bool` the selection
of `execOp (selProg sel D (tgt x)) (md x).1 (md x).2` is implemented on the clean embedding with
worst-record non-Clifford count and total width at most `C₀ d √(2^L)` (`d = 2^|D|`). The modes
`md ≡ (false, true)` and `md ≡ (true, true)` are the two modes of `SelFamily sel`. -/
theorem selFamily_modes_of_counts (hC : TowerCounts) (sel : Selector) {q₁ : ℕ}
    (hsel : sel.Passes q₁) :
    ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
      ∀ (L : ℕ) (tgt : Bits (Fin L) → Matrix (Bits D) (Bits D) ℂ), (∀ x, ‖tgt x‖ ≤ 1) →
      ∃ t : ℕ, ∀ md : Bits (Fin L) → Bool × Bool,
      ∃ c : Circ ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t),
        Implements c (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun x => execOp (selProg sel D (tgt x)) (md x).1 (md x).2) ∧
        (c.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        (Fintype.card ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t) : ℝ) ≤
          C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) := by
  obtain ⟨q₀, C₀, h⟩ := sampFamily_modes_of_counts hC
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 (sched_OK eStart eStart_ge)
  refine ⟨max (max q₀ q₁) n₁, C₀, fun D _ _ hq L tgt htgt => ?_⟩
  have hS : (Sq (Fintype.card D)).OK := (hn₁ (Fintype.card D + 1) (by omega)).1
  obtain ⟨t, ht⟩ := h D (by omega) hS (sel.thr (Fintype.card D)) L tgt htgt
    (fun x => sel.wc D hS (tgt x)) (fun x => (hsel D (by omega) hS (tgt x) (htgt x)).1)
    fun x => sel.samp D hS (tgt x)
  refine ⟨t, fun md => ?_⟩
  have e : (fun x => execOp (selProg sel D (tgt x)) (md x).1 (md x).2) =
      fun x => execOp (sampProg D hS (sel.thr (Fintype.card D)) (sel.wc D hS (tgt x)) (tgt x)
        (sel.samp D hS (tgt x))) (md x).1 (md x).2 :=
    funext fun x => by rw [selProg_eq sel hS (tgt x)]
  rw [e]
  exact ht md

/-- Rescaling of a cost bound (helper for the enabled and padded forms of Proposition 7.6)
for real `C₀`, `d`, `a`, `b` with `0 ≤ d`, `0 ≤ a` and `a ≤ 2 b`,
`C₀ (d a) ≤ 2 max(C₀, 0) (d b)`. -/
private lemma mul_le_two_max_mul {C₀ d a b : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (hab : a ≤ 2 * b) :
    C₀ * (d * a) ≤ 2 * max C₀ 0 * (d * b) := by
  have hM : (0 : ℝ) ≤ max C₀ 0 := le_max_right _ _
  calc C₀ * (d * a) ≤ max C₀ 0 * (d * a) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hd ha)
    _ ≤ max C₀ 0 * (d * (2 * b)) := by gcongr
    _ = 2 * max C₀ 0 * (d * b) := by ring

/-- One more label wire at most doubles the square-root cost (helper for the coherently enabled
mode of Proposition 7.6): for every `L : ℕ`, `√(2^(L+1)) ≤ 2 √(2^L)`. -/
private lemma sqrt_two_pow_succ_le (L : ℕ) :
    Real.sqrt ((2 : ℝ) ^ (L + 1)) ≤ 2 * Real.sqrt (2 ^ L) := by
  rw [pow_succ, Real.sqrt_mul (by positivity)]
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h0 : 0 ≤ Real.sqrt ((2 : ℝ) ^ L) := Real.sqrt_nonneg _
  nlinarith

/-- **The coherently enabled mode of Proposition 7.6 for arbitrary samples, from the
tower bounds** (`TowerCounts`). For some `q₀` and `C₀`, every data register `D` (finite,
decidable equality) with `q₀ ≤ |D|` and the schedule properties `hS : (Sq |D|).OK`, every choice
`τ` of the clip thresholds, every label width `L`, every family `tgt` of `2^L` contractions
(`‖tgt x‖ ≤ 1`), every assignment `θ` of admissible word choices (`WordsOK (σC hS τ) (θ x) cC`)
and every assignment `ω` of samples, there is one temporary count `t` such that for **every**
direction `dir : Bits (Fin L) → Bool` the operation on `L + 1` label wires that applies, at the
label value `y`, `execOp (sampProg D hS τ (θ x) (tgt x) (ω x)) (dir x) (y 0)` with `x = Fin.tail y`
(the selected program or its actual adjoint when the enable wire `y 0` is set, the identity when
it is clear) is implemented on the clean embedding with worst-record non-Clifford count and total
width at most `C₀ d √(2^L)` (`d = 2^|D|`, `2^L` programs). -/
theorem sampFamily_enabled_of_counts (hC : TowerCounts) :
    ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
      ∀ (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ) (L : ℕ)
        (tgt : Bits (Fin L) → Matrix (Bits D) (Bits D) ℂ), (∀ x, ‖tgt x‖ ≤ 1) →
      ∀ θ : Bits (Fin L) → (Sq (Fintype.card D)).WC,
        (∀ x, (Sq (Fintype.card D)).WordsOK (σC hS τ) (θ x) cC) →
      ∀ ω : Bits (Fin L) → Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L,
      ∃ t : ℕ, ∀ dir : Bits (Fin L) → Bool,
      ∃ c : Circ ((Fin (L + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t),
        Implements c (cleanEmb (Fin (L + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun y : Bits (Fin (L + 1)) =>
            execOp (sampProg D hS τ (θ (Fin.tail y)) (tgt (Fin.tail y)) (ω (Fin.tail y)))
              (dir (Fin.tail y)) (y 0)) ∧
        (c.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        (Fintype.card ((Fin (L + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t) : ℝ) ≤
          C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) := by
  obtain ⟨q₀, C₀, h⟩ := sampFamily_modes_of_counts hC
  refine ⟨q₀, 2 * max C₀ 0, fun D _ _ hq hS τ L tgt htgt θ hθ ω => ?_⟩
  obtain ⟨t, ht⟩ := h D hq hS τ (L + 1) (fun y => tgt (Fin.tail y)) (fun _ => htgt _)
    (fun y => θ (Fin.tail y)) (fun _ => hθ _) (fun y => ω (Fin.tail y))
  refine ⟨t, fun dir => ?_⟩
  obtain ⟨c, h1, h2, h3⟩ := ht fun y => (dir (Fin.tail y), y 0)
  have hb := mul_le_two_max_mul (C₀ := C₀) (d := 2 ^ Fintype.card D) (by positivity)
    (Real.sqrt_nonneg _) (sqrt_two_pow_succ_le L)
  exact ⟨c, h1, h2.trans hb, h3.trans hb⟩

/-- **The coherently enabled mode of Proposition 7.6 for the concrete programs, from
the tower bounds** (`TowerCounts`). For some `q₀` and `C₀`, every data register `D` (finite,
decidable equality) with `q₀ ≤ |D|`, every label width `L` and every family `tgt` of `2^L`
contractions (`‖tgt x‖ ≤ 1`), there is one temporary count `t` such that for **every** direction
`dir : Bits (Fin L) → Bool` the operation on `L + 1` label wires that applies, at the label value
`y`, `execOp (concProg D (tgt x)) (dir x) (y 0)` with `x = Fin.tail y` (enable wire `y 0`) is
implemented on the clean embedding with worst-record non-Clifford count and total width at most
`C₀ d √(2^L)` (`d = 2^|D|`, `2^L` programs). -/
theorem concFamily_enabled_of_counts (hC : TowerCounts) :
    ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
      ∀ (L : ℕ) (tgt : Bits (Fin L) → Matrix (Bits D) (Bits D) ℂ), (∀ x, ‖tgt x‖ ≤ 1) →
      ∃ t : ℕ, ∀ dir : Bits (Fin L) → Bool,
      ∃ c : Circ ((Fin (L + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t),
        Implements c (cleanEmb (Fin (L + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun y : Bits (Fin (L + 1)) =>
            execOp (concProg D (tgt (Fin.tail y))) (dir (Fin.tail y)) (y 0)) ∧
        (c.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        (Fintype.card ((Fin (L + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t) : ℝ) ≤
          C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) := by
  obtain ⟨q₀, C₀, h⟩ := concFamily_modes_of_counts hC
  refine ⟨q₀, 2 * max C₀ 0, fun D _ _ hq L tgt htgt => ?_⟩
  obtain ⟨t, ht⟩ := h D hq (L + 1) (fun y => tgt (Fin.tail y)) (fun _ => htgt _)
  refine ⟨t, fun dir => ?_⟩
  obtain ⟨c, h1, h2, h3⟩ := ht fun y => (dir (Fin.tail y), y 0)
  have hb := mul_le_two_max_mul (C₀ := C₀) (d := 2 ^ Fintype.card D) (by positivity)
    (Real.sqrt_nonneg _) (sqrt_two_pow_succ_le L)
  exact ⟨c, h1, h2.trans hb, h3.trans hb⟩

/-- **Proposition 7.6 in all modes for every finite `m ≥ 1`, for arbitrary samples, from
the tower bounds** (`TowerCounts`). For some `q₀` and `C₀`, every data register `D` (finite,
decidable equality) with `q₀ ≤ |D|` and the schedule properties `hS : (Sq |D|).OK`, every choice
`τ` of the clip thresholds, every `m ≥ 1` (`hm`), any `m` contraction targets `tgt i`
(`‖tgt i‖ ≤ 1`), admissible word choices `θ i` (`WordsOK (σC hS τ) (θ i) cC`) and samples `ω i`,
padded to `2^⌈log₂ m⌉` labels as in `Root.sampFamily_card` (label `padLabel m i` selects index
`i`, `padIdx_padLabel`; every other label selects one of the given indices), there is one
temporary count `t` such that for **every** mode `md : Bits (Fin (padWidth m)) → Bool × Bool` of
the padded labels the selection of `execOp (sampProg D hS τ (θ i) (tgt i) (ω i)) (md x).1 (md x).2`
with `i = padIdx hm x` is implemented on the clean embedding with worst-record non-Clifford count
and total width at most `C₀ d √m` (`d = 2^|D|`). -/
theorem sampFamily_modes_card (hC : TowerCounts) :
    ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
      ∀ (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m)
        (tgt : Fin m → Matrix (Bits D) (Bits D) ℂ), (∀ i, ‖tgt i‖ ≤ 1) →
      ∀ θ : Fin m → (Sq (Fintype.card D)).WC,
        (∀ i, (Sq (Fintype.card D)).WordsOK (σC hS τ) (θ i) cC) →
      ∀ ω : Fin m → Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L,
      ∃ t : ℕ, ∀ md : Bits (Fin (padWidth m)) → Bool × Bool,
      ∃ c : Circ ((Fin (padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t),
        Implements c (cleanEmb (Fin (padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun x => execOp (sampProg D hS τ (θ (padIdx hm x)) (tgt (padIdx hm x))
            (ω (padIdx hm x))) (md x).1 (md x).2) ∧
        (c.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) ∧
        (Fintype.card ((Fin (padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t) : ℝ) ≤
          C₀ * (2 ^ Fintype.card D * Real.sqrt m) := by
  obtain ⟨q₀, C₀, h⟩ := sampFamily_modes_of_counts hC
  refine ⟨q₀, 2 * max C₀ 0, fun D _ _ hq hS τ m hm tgt htgt θ hθ ω => ?_⟩
  obtain ⟨t, ht⟩ := h D hq hS τ (padWidth m) (fun x => tgt (padIdx hm x)) (fun _ => htgt _)
    (fun x => θ (padIdx hm x)) (fun _ => hθ _) (fun x => ω (padIdx hm x))
  refine ⟨t, fun md => ?_⟩
  obtain ⟨c, h1, h2, h3⟩ := ht md
  have hb := mul_le_two_max_mul (C₀ := C₀) (d := 2 ^ Fintype.card D) (by positivity)
    (Real.sqrt_nonneg _) (sqrt_two_pow_padWidth_le hm)
  exact ⟨c, h1, h2.trans hb, h3.trans hb⟩

/-- **Proposition 7.6 in all modes for every finite `m ≥ 1`, for the concrete
programs, from the tower bounds** (`TowerCounts`). For some `q₀` and `C₀`, every data register
`D` (finite, decidable equality) with `q₀ ≤ |D|`, every `m ≥ 1` (`hm`) and any `m` contraction
targets `tgt i` (`‖tgt i‖ ≤ 1`), padded to `2^⌈log₂ m⌉` labels (label `padLabel m i` selects
index `i`, `padIdx_padLabel`; every other label selects one of the given indices), there is one
temporary count `t` such that for **every** mode `md : Bits (Fin (padWidth m)) → Bool × Bool` of
the padded labels the selection of `execOp (concProg D (tgt (padIdx hm x))) (md x).1 (md x).2` is
implemented on the clean embedding with worst-record non-Clifford count and total width at most
`C₀ d √m` (`d = 2^|D|`). -/
theorem concFamily_modes_card (hC : TowerCounts) :
    ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
      ∀ (m : ℕ) (hm : 1 ≤ m) (tgt : Fin m → Matrix (Bits D) (Bits D) ℂ), (∀ i, ‖tgt i‖ ≤ 1) →
      ∃ t : ℕ, ∀ md : Bits (Fin (padWidth m)) → Bool × Bool,
      ∃ c : Circ ((Fin (padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t),
        Implements c (cleanEmb (Fin (padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun x => execOp (concProg D (tgt (padIdx hm x))) (md x).1 (md x).2) ∧
        (c.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) ∧
        (Fintype.card ((Fin (padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t) : ℝ) ≤
          C₀ * (2 ^ Fintype.card D * Real.sqrt m) := by
  obtain ⟨q₀, C₀, h⟩ := concFamily_modes_of_counts hC
  refine ⟨q₀, 2 * max C₀ 0, fun D _ _ hq m hm tgt htgt => ?_⟩
  obtain ⟨t, ht⟩ := h D hq (padWidth m) (fun x => tgt (padIdx hm x)) (fun _ => htgt _)
  refine ⟨t, fun md => ?_⟩
  obtain ⟨c, h1, h2, h3⟩ := ht md
  have hb := mul_le_two_max_mul (C₀ := C₀) (d := 2 ^ Fintype.card D) (by positivity)
    (Real.sqrt_nonneg _) (sqrt_two_pow_padWidth_le hm)
  exact ⟨c, h1, h2.trans hb, h3.trans hb⟩

/-- **The coherently enabled mode of Proposition 7.6 for every finite `m ≥ 1`, for
arbitrary samples, from the tower bounds** (`TowerCounts`). For some `q₀` and `C₀`, every data
register `D` (finite, decidable equality) with `q₀ ≤ |D|` and the schedule properties
`hS : (Sq |D|).OK`, every choice `τ` of the clip thresholds, every `m ≥ 1` (`hm`), any `m`
contraction targets `tgt i` (`‖tgt i‖ ≤ 1`), admissible word choices `θ i`
(`WordsOK (σC hS τ) (θ i) cC`) and samples `ω i`, padded to `2^⌈log₂ m⌉` labels as in
`Root.sampFamily_card` (label `padLabel m i` selects index `i`, `padIdx_padLabel`; every other
label selects one of the given indices), there is one temporary count `t` such that for **every**
direction `dir : Bits (Fin (padWidth m)) → Bool` of the padded labels the operation on
`padWidth m + 1` label wires that applies, at the label value `y`,
`execOp (sampProg D hS τ (θ i) (tgt i) (ω i)) (dir x) (y 0)` with `x = Fin.tail y` and
`i = padIdx hm x` (the selected program or its actual adjoint when the enable wire `y 0` is set,
the identity when it is clear) is implemented on the clean embedding with worst-record
non-Clifford count and total width at most `C₀ d √m` (`d = 2^|D|`). -/
theorem sampFamily_enabled_card (hC : TowerCounts) :
    ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
      ∀ (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m)
        (tgt : Fin m → Matrix (Bits D) (Bits D) ℂ), (∀ i, ‖tgt i‖ ≤ 1) →
      ∀ θ : Fin m → (Sq (Fintype.card D)).WC,
        (∀ i, (Sq (Fintype.card D)).WordsOK (σC hS τ) (θ i) cC) →
      ∀ ω : Fin m → Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L,
      ∃ t : ℕ, ∀ dir : Bits (Fin (padWidth m)) → Bool,
      ∃ c : Circ ((Fin (padWidth m + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t),
        Implements c
          (cleanEmb (Fin (padWidth m + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun y : Bits (Fin (padWidth m + 1)) =>
            execOp (sampProg D hS τ (θ (padIdx hm (Fin.tail y))) (tgt (padIdx hm (Fin.tail y)))
              (ω (padIdx hm (Fin.tail y)))) (dir (Fin.tail y)) (y 0)) ∧
        (c.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) ∧
        (Fintype.card ((Fin (padWidth m + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕
          Fin t) : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) := by
  obtain ⟨q₀, C₀, h⟩ := sampFamily_enabled_of_counts hC
  refine ⟨q₀, 2 * max C₀ 0, fun D _ _ hq hS τ m hm tgt htgt θ hθ ω => ?_⟩
  obtain ⟨t, ht⟩ := h D hq hS τ (padWidth m) (fun x => tgt (padIdx hm x)) (fun _ => htgt _)
    (fun x => θ (padIdx hm x)) (fun _ => hθ _) (fun x => ω (padIdx hm x))
  refine ⟨t, fun dir => ?_⟩
  obtain ⟨c, h1, h2, h3⟩ := ht dir
  have hb := mul_le_two_max_mul (C₀ := C₀) (d := 2 ^ Fintype.card D) (by positivity)
    (Real.sqrt_nonneg _) (sqrt_two_pow_padWidth_le hm)
  exact ⟨c, h1, h2.trans hb, h3.trans hb⟩

/-- **The coherently enabled mode of Proposition 7.6 for every finite `m ≥ 1`, for the
concrete programs, from the tower bounds** (`TowerCounts`). For some `q₀` and `C₀`, every data
register `D` (finite, decidable equality) with `q₀ ≤ |D|`, every `m ≥ 1` (`hm`) and any `m`
contraction targets `tgt i` (`‖tgt i‖ ≤ 1`), padded to `2^⌈log₂ m⌉` labels (label `padLabel m i`
selects index `i`, `padIdx_padLabel`; every other label selects one of the given indices), there
is one temporary count `t` such that for **every** direction `dir : Bits (Fin (padWidth m)) → Bool`
of the padded labels the operation on `padWidth m + 1` label wires that applies, at the label
value `y`, `execOp (concProg D (tgt (padIdx hm x))) (dir x) (y 0)` with `x = Fin.tail y` (the
selected program or its actual adjoint when the enable wire `y 0` is set, the identity when it
is clear) is implemented on the clean embedding with worst-record non-Clifford count and total
width at most `C₀ d √m` (`d = 2^|D|`). -/
theorem concFamily_enabled_card (hC : TowerCounts) :
    ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
      ∀ (m : ℕ) (hm : 1 ≤ m) (tgt : Fin m → Matrix (Bits D) (Bits D) ℂ), (∀ i, ‖tgt i‖ ≤ 1) →
      ∃ t : ℕ, ∀ dir : Bits (Fin (padWidth m)) → Bool,
      ∃ c : Circ ((Fin (padWidth m + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t),
        Implements c
          (cleanEmb (Fin (padWidth m + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun y : Bits (Fin (padWidth m + 1)) =>
            execOp (concProg D (tgt (padIdx hm (Fin.tail y)))) (dir (Fin.tail y)) (y 0)) ∧
        (c.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) ∧
        (Fintype.card ((Fin (padWidth m + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕
          Fin t) : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) := by
  obtain ⟨q₀, C₀, h⟩ := concFamily_enabled_of_counts hC
  refine ⟨q₀, 2 * max C₀ 0, fun D _ _ hq m hm tgt htgt => ?_⟩
  obtain ⟨t, ht⟩ := h D hq (padWidth m) (fun x => tgt (padIdx hm x)) (fun _ => htgt _)
  refine ⟨t, fun dir => ?_⟩
  obtain ⟨c, h1, h2, h3⟩ := ht dir
  have hb := mul_le_two_max_mul (C₀ := C₀) (d := 2 ^ Fintype.card D) (by positivity)
    (Real.sqrt_nonneg _) (sqrt_two_pow_padWidth_le hm)
  exact ⟨c, h1, h2.trans hb, h3.trans hb⟩

end Root

namespace Count

open Prog Sec4 Sec4.Sched

/-- **Proposition 7.6 in all modes for every finite `m ≥ 1`, for arbitrary samples**
(`Root.sampFamily_modes_card` with the tower counts `towerCounts`; no hypothesis `TowerCounts`).
For some `q₀` and `C₀`, every data register `D` (finite, decidable equality) with `q₀ ≤ |D|` and
the schedule properties `hS : (Sq |D|).OK`, every choice `τ` of the clip thresholds, every
`m ≥ 1` (`hm`), any `m` contraction targets `tgt i` (`‖tgt i‖ ≤ 1`), admissible word choices
`θ i` (`WordsOK (σC hS τ) (θ i) cC`) and samples `ω i`, padded to `2^⌈log₂ m⌉` labels (label
`padLabel m i` selects index `i`, `padIdx_padLabel`; every other label selects one of the given
indices), there is one temporary count `t` such that for **every** mode
`md : Bits (Fin (padWidth m)) → Bool × Bool` of the padded labels the selection of
`execOp (sampProg D hS τ (θ i) (tgt i) (ω i)) (md x).1 (md x).2` with `i = padIdx hm x` (the
program, its actual adjoint, or the identity, by label) is implemented on the clean embedding
with worst-record non-Clifford count and total width at most `C₀ d √m` (`d = 2^|D|`). -/
theorem sampFamily_modes_card :
    ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
      ∀ (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m)
        (tgt : Fin m → Matrix (Bits D) (Bits D) ℂ), (∀ i, ‖tgt i‖ ≤ 1) →
      ∀ θ : Fin m → (Sq (Fintype.card D)).WC,
        (∀ i, (Sq (Fintype.card D)).WordsOK (σC hS τ) (θ i) cC) →
      ∀ ω : Fin m → Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L,
      ∃ t : ℕ, ∀ md : Bits (Fin (Root.padWidth m)) → Bool × Bool,
      ∃ c : Circ ((Fin (Root.padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t),
        Implements c
          (cleanEmb (Fin (Root.padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun x => execOp (sampProg D hS τ (θ (Root.padIdx hm x))
            (tgt (Root.padIdx hm x)) (ω (Root.padIdx hm x))) (md x).1 (md x).2) ∧
        (c.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) ∧
        (Fintype.card ((Fin (Root.padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕
          Fin t) : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) :=
  Root.sampFamily_modes_card towerCounts

/-- **Proposition 7.6 in all modes for every finite `m ≥ 1`, for the concrete
programs** (`Root.concFamily_modes_card` with the tower counts `towerCounts`; no hypothesis
`TowerCounts`). For some `q₀` and `C₀`, every data register `D` (finite, decidable equality) with
`q₀ ≤ |D|`, every `m ≥ 1` (`hm`) and any `m` contraction targets `tgt i` (`‖tgt i‖ ≤ 1`), padded
to `2^⌈log₂ m⌉` labels (label `padLabel m i` selects index `i`, `padIdx_padLabel`; every other
label selects one of the given indices), there is one temporary count `t` such that for **every**
mode `md : Bits (Fin (padWidth m)) → Bool × Bool` of the padded labels the selection of
`execOp (concProg D (tgt (padIdx hm x))) (md x).1 (md x).2` (the program, its actual adjoint, or
the identity, by label) is implemented on the clean embedding with worst-record non-Clifford count
and total width at most `C₀ d √m` (`d = 2^|D|`). -/
theorem concFamily_modes_card :
    ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
      ∀ (m : ℕ) (hm : 1 ≤ m) (tgt : Fin m → Matrix (Bits D) (Bits D) ℂ), (∀ i, ‖tgt i‖ ≤ 1) →
      ∃ t : ℕ, ∀ md : Bits (Fin (Root.padWidth m)) → Bool × Bool,
      ∃ c : Circ ((Fin (Root.padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t),
        Implements c
          (cleanEmb (Fin (Root.padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun x => execOp (concProg D (tgt (Root.padIdx hm x))) (md x).1 (md x).2) ∧
        (c.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) ∧
        (Fintype.card ((Fin (Root.padWidth m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕
          Fin t) : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) :=
  Root.concFamily_modes_card towerCounts

/-- **The coherently enabled mode of Proposition 7.6 for every finite `m ≥ 1`, for
arbitrary samples** (`Root.sampFamily_enabled_card` with the tower counts `towerCounts`; no
hypothesis `TowerCounts`). For some `q₀` and `C₀`, every data register `D` (finite, decidable
equality) with `q₀ ≤ |D|` and the schedule properties `hS : (Sq |D|).OK`, every choice `τ` of the
clip thresholds, every `m ≥ 1` (`hm`), any `m` contraction targets `tgt i` (`‖tgt i‖ ≤ 1`),
admissible word choices `θ i` (`WordsOK (σC hS τ) (θ i) cC`) and samples `ω i`, padded to
`2^⌈log₂ m⌉` labels (label `padLabel m i` selects index `i`, `padIdx_padLabel`; every other label
selects one of the given indices), there is one temporary count `t` such that for **every**
direction `dir : Bits (Fin (padWidth m)) → Bool` of the padded labels the operation on
`padWidth m + 1` label wires that applies, at the label value `y`,
`execOp (sampProg D hS τ (θ i) (tgt i) (ω i)) (dir x) (y 0)` with `x = Fin.tail y` and
`i = padIdx hm x` (the selected program or its actual adjoint when the enable wire `y 0` is set,
the identity when it is clear) is implemented on the clean embedding with worst-record
non-Clifford count and total width at most `C₀ d √m` (`d = 2^|D|`). -/
theorem sampFamily_enabled_card :
    ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
      ∀ (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m)
        (tgt : Fin m → Matrix (Bits D) (Bits D) ℂ), (∀ i, ‖tgt i‖ ≤ 1) →
      ∀ θ : Fin m → (Sq (Fintype.card D)).WC,
        (∀ i, (Sq (Fintype.card D)).WordsOK (σC hS τ) (θ i) cC) →
      ∀ ω : Fin m → Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L,
      ∃ t : ℕ, ∀ dir : Bits (Fin (Root.padWidth m)) → Bool,
      ∃ c : Circ ((Fin (Root.padWidth m + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t),
        Implements c
          (cleanEmb (Fin (Root.padWidth m + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun y : Bits (Fin (Root.padWidth m + 1)) =>
            execOp (sampProg D hS τ (θ (Root.padIdx hm (Fin.tail y)))
              (tgt (Root.padIdx hm (Fin.tail y))) (ω (Root.padIdx hm (Fin.tail y))))
              (dir (Fin.tail y)) (y 0)) ∧
        (c.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) ∧
        (Fintype.card ((Fin (Root.padWidth m + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕
          Fin t) : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) :=
  Root.sampFamily_enabled_card towerCounts

/-- **The coherently enabled mode of Proposition 7.6 for every finite `m ≥ 1`, for the
concrete programs** (`Root.concFamily_enabled_card` with the tower counts `towerCounts`; no
hypothesis `TowerCounts`). For some `q₀` and `C₀`, every data register `D` (finite, decidable
equality) with `q₀ ≤ |D|`, every `m ≥ 1` (`hm`) and any `m` contraction targets `tgt i`
(`‖tgt i‖ ≤ 1`), padded to `2^⌈log₂ m⌉` labels (label `padLabel m i` selects index `i`,
`padIdx_padLabel`; every other label selects one of the given indices), there is one temporary
count `t` such that for **every** direction `dir : Bits (Fin (padWidth m)) → Bool` of the padded
labels the operation on `padWidth m + 1` label wires that applies, at the label value `y`,
`execOp (concProg D (tgt (padIdx hm x))) (dir x) (y 0)` with `x = Fin.tail y` (the selected
program or its actual adjoint when the enable wire `y 0` is set, the identity when it is clear)
is implemented on the clean embedding with worst-record non-Clifford count and total width at
most `C₀ d √m` (`d = 2^|D|`). -/
theorem concFamily_enabled_card :
    ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
      ∀ (m : ℕ) (hm : 1 ≤ m) (tgt : Fin m → Matrix (Bits D) (Bits D) ℂ), (∀ i, ‖tgt i‖ ≤ 1) →
      ∃ t : ℕ, ∀ dir : Bits (Fin (Root.padWidth m)) → Bool,
      ∃ c : Circ ((Fin (Root.padWidth m + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t),
        Implements c
          (cleanEmb (Fin (Root.padWidth m + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
          (selectOp fun y : Bits (Fin (Root.padWidth m + 1)) =>
            execOp (concProg D (tgt (Root.padIdx hm (Fin.tail y)))) (dir (Fin.tail y)) (y 0)) ∧
        (c.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) ∧
        (Fintype.card ((Fin (Root.padWidth m + 1) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕
          Fin t) : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt m) :=
  Root.concFamily_enabled_card towerCounts

end Count

end Graded
