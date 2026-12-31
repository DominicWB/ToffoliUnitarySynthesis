import GradedSynthesis.Algo.SimX
import GradedSynthesis.Algo.Restart

/-!
# A program and its exact block for one target (Proposition 3.1(iii), first sentence)

The first sentence of Proposition 3.1(iii): *a program and its exact clean block for a complex
dyadic target can be found in an expected number of bit operations polynomial in `d` and the
input bit length*. The procedure is one stage of the executed compiler (`Algo/SimX.lean`: the
executed basis search, local re-rounding until the executed root test passes, the generated
description with its explicit actual block), restarted with fresh coins until it returns
(`Rnd.lvTrunc`, `Algo/Restart.lean`).

For explicit operations `O`, `G` (`XSearch`, `XStage`) over the seed family of Lemma 5.2
(Section 5.1) and a target `A` of the invariant of `G` represented by `X`:

* `oneX G m X r`: **the single-target procedure**, truncated after `r` trials, each trial one
  executed stage with cap `m` on its search loops;
* `oneX_outs`: every returned pair is a description `x` with `‖B − A‖ ≤ c/4` for its decoded
  block `B` (Eq. (42)), together with the canonical explicit block of `x`: **the exact block**;
* `oneX_fail`: with `(nodes + 1) 2^{−m} ≤ 1/2`, the procedure fails within `r` trials with
  probability at most `2^{−r}`;
* `oneX_ecost`: its expected cost is at most twice the expected cost of one stage plus two, for
  every `r`, and the expected cost of one stage is that of the stage with the executed charges
  (`ecost_stageX`), bounded by `stage_ecost`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

open Rnd Round Sec5 Depth

section One

variable {l : ℕ} {hl : 4095 ≤ l} {F : SeedFamily l} {O : XSearch hl F} (G : XStage O)

/-- **The single-target procedure** truncated after `r` trials: restarts of one executed stage
with cap `m`, from the explicit target `X`. -/
def oneX (m : ℕ) (X : O.T (kk l + 1)) (r : ℕ) : Rnd (Option (FDesc F (kk l + 1) × G.BX)) :=
  Rnd.lvTrunc 0 (stageX G m X) (fun _ => 0) r

/-- The executed stage fails exactly as the stage with the executed charges. -/
lemma prob_stageX_none (m : ℕ) {X : O.T (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : O.rep _ X A) (hA : ‖A‖ ≤ 2⁻¹ ^ 10) :
    prob (stageX G m X) (fun o => o = none) =
      prob (stage hl F (tcO O) (acO G) m A) (fun o => o = none) := by
  rw [← sim_stage G m hX hA, prob_map]
  congr 1
  funext o
  cases o <;> simp

/-- **The expected cost of the executed stage** is that of the stage with the executed charges. -/
lemma ecost_stageX (m : ℕ) {X : O.T (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : O.rep _ X A) (hA : ‖A‖ ≤ 2⁻¹ ^ 10) :
    ecost (stageX G m X) = ecost (stage hl F (tcO O) (acO G) m A) := by
  rw [← sim_stage G m hX hA, ecost_map']

/-- **Every returned pair is a program within `c/4` of the target and its exact block.** -/
theorem oneX_outs (m : ℕ) {X : O.T (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : O.rep _ X A) (hA : ‖A‖ ≤ 2⁻¹ ^ 10) {r : ℕ} {p : FDesc F (kk l + 1) × G.BX}
    (hp : Outs (oneX G m X r) (some p)) :
    ‖decBlock hl p.1 - A‖ ≤ 2⁻¹ ^ 10 / 4 ∧ p.2 = G.canonB p.1 := by
  have h1 := outs_lvTrunc _ _ _ _ hp
  refine ⟨?_, outs_stageX G m hX hA h1⟩
  have h2 : Outs (stage hl F (tcO O) (acO G) m A) (some p.1) := by
    rw [← sim_stage G m hX hA]
    exact outs_map_of h1
  exact outs_stage hl F _ _ m h2

/-- **The single-target procedure fails within `r` trials with probability at most `2^{−r}`**
when one stage fails with probability at most `1/2`. -/
theorem oneX_fail_of (m : ℕ) {X : O.T (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : O.rep _ X A) (hA : ‖A‖ ≤ 2⁻¹ ^ 10)
    (h1 : prob (stage hl F (tcO O) (acO G) m A) (fun o => o = none) ≤ 1 / 2) (r : ℕ) :
    prob (oneX G m X r) (fun o => o = none) ≤ (1 / 2) ^ r := by
  refine prob_lvTrunc_none _ _ _ ?_ r
  rw [prob_stageX_none G m hX hA]
  exact h1

/-- **The expected cost of the single-target procedure**, for every number of trials, is at
most twice the expected cost of one stage with the executed charges plus two. -/
theorem oneX_ecost_of (m : ℕ) {X : O.T (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : O.rep _ X A) (hA : ‖A‖ ≤ 2⁻¹ ^ 10)
    (h1 : prob (stage hl F (tcO O) (acO G) m A) (fun o => o = none) ≤ 1 / 2) (r : ℕ) :
    ecost (oneX G m X r) ≤ 2 * (ecost (stage hl F (tcO O) (acO G) m A) + 1) := by
  have h := ecost_lvTrunc_le 0 (stageX G m X) (fun _ => 0)
    (by rw [prob_stageX_none G m hX hA]; exact h1) (E := 0) (fun _ _ => le_rfl) r
  rw [ecost_stageX G m hX hA] at h
  unfold oneX
  push_cast at h
  linarith

end One

section Walsh

variable {l : ℕ} {hl : 4095 ≤ l} {O : XSearch hl (walshFam l)} (G : XStage O)

/-- **One stage below a target of the invariant fails with probability at most `1/2`** when
`(nodes + 1) 2^{−m} ≤ 1/2`. -/
lemma stage_fail_half {E m : ℕ} {A : Mat (shp l) (kk l + 1)} (hA : Inv E A)
    (hm : ((nodes l (kk l + 1) + 1 : ℕ) : ℝ) * (1 / 2) ^ m ≤ 1 / 2) :
    prob (stage hl (walshFam l) (tcO O) (acO G) m A) (fun o => o = none) ≤ 1 / 2 :=
  (stage_fail' hl _ _ m hA).trans hm

/-- **The single-target procedure fails within `r` trials with probability at most `2^{−r}`.** -/
theorem oneX_fail {E m : ℕ} {X : O.T (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : O.rep _ X A) (hA : Inv E A)
    (hm : ((nodes l (kk l + 1) + 1 : ℕ) : ℝ) * (1 / 2) ^ m ≤ 1 / 2) (r : ℕ) :
    prob (oneX G m X r) (fun o => o = none) ≤ (1 / 2) ^ r :=
  oneX_fail_of G m hX hA.1 (stage_fail_half G hA hm) r

/-- **The expected cost of the single-target procedure** is at most
`2 (searchB + 2 (leaves · |LQ| · τ + B) + 1)` for every number of trials, when the executed
draws below admissible targets cost at most `Tb h` and the executed attempts at most `B`. -/
theorem oneX_ecost {E m : ℕ} {X : O.T (kk l + 1)}
    {A : Mat (shp l) (kk l + 1)} (hX : O.rep _ X A) (hA : Inv E A)
    (hm : ((nodes l (kk l + 1) + 1 : ℕ) : ℝ) * (1 / 2) ^ m ≤ 1 / 2)
    (Tb : ℕ → ℝ) (hTb0 : ∀ h, 0 ≤ Tb h)
    (htc : ∀ h A sd, Adm E (h + 1) A → (tcO O h A sd : ℝ) ≤ Tb h)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hac : ∀ S, Fixed (alS l) (aS l) (kk l + 1) (basesT hl _ S) A → ∀ ω,
      (acO G S A ω : ℝ) ≤ Bb) (r : ℕ) :
    ecost (oneX G m X r) ≤ 2 * (searchB l (walshFam l).r Tb (kk l + 1) +
      2 * ((leaves l (kk l + 1) * Fintype.card (LQ (shp l)) : ℕ) * (tauL l E : ℝ) + Bb) + 1) := by
  have hP : SeedProb (walshFam l) hl := walshFam_eq hl ▸ seedProb_walsh hl
  have hst := stage_ecost hl _ (tcO O) (acO G) m hP (Adm E)
    (fun h A hA => ⟨hA.2.1, hA.2.2.1⟩) (adm_child hl E) Tb hTb0
    (fun h A sd hA => htc h A sd hA) (tauL l E) Bb A (adm_root hA)
    (fun S _ => dyl_root hl hA S) hBb0 (fun S hF ω => hac S hF ω)
  have h := oneX_ecost_of G m hX hA.1 (stage_fail_half G hA hm) r
  linarith

end Walsh

end Algo

end Graded
