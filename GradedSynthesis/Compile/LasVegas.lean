import GradedSynthesis.Compile.Theorem
import GradedSynthesis.Exec.Restart
import GradedSynthesis.Exec.Serial
import GradedSynthesis.Exec.Lazy
import GradedSynthesis.Tower.LevelCost

/-!
# Theorem 2.2 as a Las Vegas compiler with its classical cost

From the promised dyadic input `M` (entries of `eM` fractional bits and width `wM`, within
`ρ_D(ε₀)` of a unitary) to a returned, certified circuit description, with the costs listed
below charged:

* **one run** (`runGLaw` with `m = mRun ε₀ N = mStar (P) (nLev (runD N))` attempts per stage
  and per coded level) fails with probability at most `1/2` (`fail_le_half`);
* **`runTotal`**, the bit cost of one run, failed or not: the stages (exact arithmetic, trials,
  word proposals and leaves, `runCost`), the routing checks of every draw (`checkCount`), the
  random bits of every drawn graph and their writing (`drawBitsCount`), the switch-settings
  tables of the accepted graphs (`towerSum SpecW.setBits`), and the writing of the output
  (`outBits`: the serialisation of the pruned emitted description, if the run returns);
* the Las Vegas compiler performs the public setup once (cost `Cset`) and then fresh independent
  runs until one returns (`restartCost`, failed runs charged).

**`las_vegas`**: for every cap `n` on the number of runs, the compiler fails to return within
`n` runs with probability at most `2^{-n}` (so it returns almost surely); its expected total bit
cost is at most `Cset + 2 (B_stage + 70/61 · CchkG N⁷ + 70/61 · Φ + Φ + B_out)` with
`Φ = cG N · levelPoly (cG N)` and `B_out` polynomial in `N`; and on every returned run the
output decodes to the circuit `runCircOut` of that run, which implements `Vrun` exactly with
`T ≤ CrunTG ε₀ N`, full-output error `ε₀` for every admissible unitary, and has a
serialisation of at most `B_out` bits. The same bound on the number of wires is a conjunct of
`one_run_graphs`.

**Cost scope.** This theorem treats the public setup and stage costs as parameters and uses an eager table of basis words. The on-demand stages and their polynomial bound are in `Compile/LazyOneRun.lean`. The cost of public setup and all arithmetic for emission are not included in the polynomial stage bound.
-/

open Matrix Filter
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Compile

open Prog Root Count Sec4 Sec4.Sched Sec5 Exact Tower Bank Layout Exec

/-! ### Nonnegativity of the stage costs -/

lemma chainCost_nonneg {Tr : Type} {c : Tr → ℝ} (hc : ∀ x, 0 ≤ c x) :
    ∀ (t : ℕ) (π : Chain Tr t), 0 ≤ chainCost c t π
  | 0, _ => le_rfl
  | t + 1, π => add_nonneg (chainCost_nonneg hc t π.1) (hc π.2)

lemma nodeCost_nonneg {Tr : Type} {H : ℕ} {a : ℝ} {c : Tr → ℝ} (ha : 0 ≤ a) (hc : ∀ x, 0 ≤ c x)
    (x : Pil Tr H × Tr) : 0 ≤ nodeCost H a c x := by
  unfold nodeCost
  have := chainCost_nonneg hc x.1.1 x.1.2
  have h1 : 0 ≤ a * (((x.1.1 : ℕ) : ℝ) + 1) := by positivity
  linarith [hc x.2]

lemma sampCost_nonneg {sh : Shape} {cw : ℕ → ℝ} (hcw : ∀ k, 0 ≤ cw k) :
    ∀ (k : ℕ) (ω : Samp sh k), 0 ≤ Sec5.cost cw k ω
  | 0, _ => hcw 0
  | k + 1, ω => nodeCost_nonneg (hcw (k + 1))
      (fun τ => Finset.sum_nonneg fun c _ => sampCost_nonneg hcw k (τ c)) ω

lemma stageCost_nonneg {X Ω : Type} [Fintype Ω] {nxt : X → Ω → X} {cost : X → Ω → ℝ}
    (hc : ∀ x ω, 0 ≤ cost x ω) : ∀ (x : X) (P : ℕ) (h : Att Ω P), 0 ≤ stageCost nxt cost x P h
  | _, 0, _ => le_rfl
  | x, P + 1, h => add_nonneg (hc x h.1) (stageCost_nonneg hc _ P h.2)

lemma drawSum_nonneg {K : ℕ} {hc jc : ℕ → ℕ} (f : ∀ {Tc wc : ℕ}, SpecW Tc wc → ℕ) (n : ℕ) :
    ∀ {H T w : ℕ} (D : TD K hc jc H T w) (d : Draws n D), 0 ≤ drawSum f n D d
  | _, _, _, .leaf _ _ _, _ => le_rfl
  | _, _, _, .node D S _, d =>
    add_nonneg (drawSum_nonneg f n D d.1)
      (retryCost_nonneg _ (fun _ => Nat.cast_nonneg _) _ n d.2)

lemma checkCount_nonneg {K : ℕ} {hc jc : ℕ → ℕ} (n : ℕ) :
    ∀ {H T w : ℕ} (D : TD K hc jc H T w) (d : Draws n D), 0 ≤ checkCount n D d
  | _, _, _, .leaf _ _ _, _ => le_rfl
  | _, _, _, .node D S _, d =>
    add_nonneg (checkCount_nonneg n D d.1)
      (retryCost_nonneg _ (fun _ => Nat.cast_nonneg _) _ n d.2)

/-! ### One run, costed -/

/-- **The attempts per stage and per coded level**: `⌈log₂ (2 (P + 1 + r))⌉` for the `P + 1`
stages and the `r = nLev (runD N)` coded levels of a run. -/
noncomputable def mRun (ε₀ : ℝ) (N : ℕ) : ℕ := mStar (PofG kStart ε₀) (nLev (runD N))

/-- **The serialisation of an emitted description**: pruned, with wire fields of
`size (card ι)` bits. -/
def outLen {ι : Type} [Fintype ι] [DecidableEq ι] (D : Desc ι) : ℕ :=
  descBits (Nat.size (Fintype.card ι)) (pruneD D)

/-- **The serialisation is polynomial** in the size and the number of wires. -/
lemma outLen_le {ι : Type} [Fintype ι] [DecidableEq ι] (D : Desc ι) {S Bm : ℕ}
    (hS : D.size ≤ S) (hB : Fintype.card ι ≤ Bm) :
    outLen D ≤ 3 * (9 + 3 * Bm + 2 * S) * S + 2 := by
  unfold outLen
  have hb := descBits_pruneD_le (Nat.size (Fintype.card ι)) S D hS
  have hBn : Nat.size (Fintype.card ι) ≤ Bm := (Nat.size_le.2 Nat.lt_two_pow_self).trans hB
  have hsz : Nat.size S ≤ S := Nat.size_le.2 Nat.lt_two_pow_self
  exact hb.trans (by gcongr)

/-- The bound of the stage cost of a run (`compiler_stages`, `one_run_graphs`). -/
noncomputable def stageB (ε₀ : ℝ) (N eM wM : ℕ) : ℝ :=
  (PofG kStart ε₀ + 1 : ℕ) * (8 * (Fintype.card (Fin (qRun N)) + 1 : ℕ) *
    (((Fintype.card (Fin (qRun N)) + 1 : ℕ) : ℝ) + 1) * 4 ^ (Fintype.card (Fin (qRun N)) + 1) *
    BitsMax (Sq (Fintype.card (Fin (qRun N)))) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM))

/-- The polynomial bound of the per-level costs of the coded levels of a run. -/
noncomputable def levelB (N : ℕ) : ℝ := cG * N * levelPoly (cG * N)

/-- **The bound of the output**: `3 (9 + 3 B + 2 S) S + 2` bits for `S = ⌊CrunDG N⁴⌋` symbols and
wire fields of `B = ⌊CrunTG N⌋` bits. -/
noncomputable def outB (ε₀ : ℝ) (N : ℕ) : ℝ :=
  3 * (9 + 3 * ⌊CrunTG ε₀ * N⌋₊ + 2 * ⌊CrunDG ε₀ * N ^ 4⌋₊ : ℕ) * ⌊CrunDG ε₀ * N ^ 4⌋₊ + 2

section Run

variable (ε₀ : ℝ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (τ : ℕ → ℝ)
  (wt : (Sq (Fintype.card (Fin (qRun N)))).WordTests cC)
  (K : Finset (Sq (Fintype.card (Fin (qRun N)))).Key)
  (accM : Mat (Sq (Fintype.card (Fin (qRun N)))).shape (Sq (Fintype.card (Fin (qRun N)))).L →
    Prop) [DecidablePred accM] (m : ℕ)

open Classical in
/-- **The bits written by a run**: the serialisation of its emitted description if it returns. -/
noncomputable def outBits (p : Draws m (runD N) × RunOut ε₀ (N := N) K m) : ℝ :=
  match routeOf m (runD N) p.1 with
  | some ρ => if RunFails ε₀ M τ wt K accM m p.2 then 0
      else (outLen (emitOut ε₀ M τ wt K accM m p ρ) : ℝ)
  | none => 0

/-- **The bit cost of one run** (failed or not): the stages, the checks of every draw, the
random bits of every draw, the settings tables of the accepted graphs and the output. -/
noncomputable def runTotal (eM wM : ℕ) (p : Draws m (runD N) × RunOut ε₀ (N := N) K m) : ℝ :=
  runCost ε₀ M τ wt K accM m eM wM p.2 + checkCount m (runD N) p.1 +
    drawBitsCount m (runD N) p.1 + (towerSum (fun S => S.setBits) (runD N) : ℝ) +
    outBits ε₀ M τ wt K accM m p

lemma outBits_nonneg (p : Draws m (runD N) × RunOut ε₀ (N := N) K m) :
    0 ≤ outBits ε₀ M τ wt K accM m p := by
  unfold outBits
  split
  · split_ifs
    · exact le_rfl
    · exact Nat.cast_nonneg _
  · exact le_rfl

lemma runTotal_nonneg (eM wM : ℕ) (p : Draws m (runD N) × RunOut ε₀ (N := N) K m) :
    0 ≤ runTotal ε₀ M τ wt K accM m eM wM p := by
  have h1 : 0 ≤ runCost ε₀ M τ wt K accM m eM wM p.2 := by
    unfold runCost
    apply stageCost_nonneg
    intro X x
    apply retryCost_nonneg
    intro y
    apply sampCost_nonneg
    intro k
    exact Nat.cast_nonneg _
  unfold runTotal
  have h2 := checkCount_nonneg m (runD N) p.1
  have h3 := drawSum_nonneg (fun S => S.drawBits) m (runD N) p.1
  have h4 : (0 : ℝ) ≤ (towerSum (fun S => S.setBits) (runD N) : ℝ) := Nat.cast_nonneg _
  have h5 := outBits_nonneg ε₀ M τ wt K accM m p
  unfold drawBitsCount
  linarith

end Run

/-! ### The width of a run and the per-level costs -/

lemma runWidth_le {N : ℕ} (hN : 2 ≤ N) : (towq (runD N)).wcost 0 0 ≤ cG * N := by
  have hspec := runD_spec N (RouteChoice.own (runD N))
  rw [TD.reroute_own] at hspec
  have hWb : (towq (runD N)).wcost 0 0 ≤ CtG * 2 ^ Fintype.card (Fin (qRun N)) * (2 ^ 0 + 2 ^ 0) :=
    hspec.2.1 0 0
  obtain ⟨hNk, hlt, -⟩ := Params.clog_facts hN
  have h2q : 2 ^ qRun N ≤ 2 * N + 2 ^ Qrun := by
    have hg : 0 < 2 ^ Qrun := pow_pos (by norm_num) _
    rcases le_total (Nat.clog 2 N) Qrun with h | h
    · rw [qRun, max_eq_right h]; omega
    · rw [qRun, max_eq_left h]; omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h2q' : (2 : ℝ) ^ Fintype.card (Fin (qRun N)) ≤ (2 + 2 ^ Qrun) * N := by
    rw [Fintype.card_fin]
    have h1 : ((2 ^ qRun N : ℕ) : ℝ) ≤ ((2 * N + 2 ^ Qrun : ℕ) : ℝ) := by exact_mod_cast h2q
    push_cast at h1
    have h2 : (2 : ℝ) ^ Qrun ≤ 2 ^ Qrun * N := le_mul_of_one_le_right (by positivity) hN1
    linarith
  have hCt := CtG_nonneg
  unfold cG
  have : CtG * 2 ^ Fintype.card (Fin (qRun N)) * (2 ^ 0 + 2 ^ 0) ≤
      CtG * ((2 + 2 ^ Qrun) * N) * 2 := by
    simp only [pow_zero]
    have := mul_le_mul_of_nonneg_left h2q' hCt
    nlinarith
  nlinarith

/-- **The per-level costs of a run are polynomial in `N`.** -/
lemma towerSum_runD_le (f : ∀ {Tc wc : ℕ}, SpecW Tc wc → ℕ)
    (hf : ∀ {Tc wc : ℕ} (S : SpecW Tc wc) {W : ℝ},
      (S.h + BatchW.ancN S.rt.k S.R + nGrp S.M S.q : ℝ) ≤ W → (f S : ℝ) ≤ levelPoly W)
    {N : ℕ} (hN : 2 ≤ N) : (towerSum f (runD N) : ℝ) ≤ levelB N := by
  have hb : (towerSum f (runD N) : ℝ) ≤ (towq (runD N)).wcost 0 0 *
      levelPoly ((towq (runD N)).wcost 0 0) := towerSum_le _ _ _ f hf (runD N) 0 0
  have hW0 : 0 ≤ (towq (runD N)).wcost 0 0 := tower_wcost_nonneg _ _ _ (runD N) 0 0
  have hW := runWidth_le hN
  refine hb.trans ?_
  unfold levelB
  exact mul_le_mul hW (levelPoly_mono hW0 hW) (levelPoly_nonneg hW0) (by
    have := cG_nonneg; positivity)

/-! ### The Las Vegas compiler -/

open Classical in
/-- **Theorem 2.2 as a Las Vegas compiler with its classical cost**. See the
module documentation for the open cost terms. -/
theorem las_vegas {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) {N : ℕ} (hN : 2 ≤ N)
    {eM wM : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (hMd : MatRE eM wM M)
    (hM : ∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ rhoD ε₀) (τ : ℕ → ℝ)
    (wt : (Sq (Fintype.card (Fin (qRun N)))).WordTests cC)
    (K : Finset (Sq (Fintype.card (Fin (qRun N)))).Key)
    (accM : Mat (Sq (Fintype.card (Fin (qRun N)))).shape (Sq (Fintype.card (Fin (qRun N)))).L →
      Prop) [DecidablePred accM] (hT : GapTest (7 * cC / 40) (cC / 4) accM) (Cset : ℝ)
    (n : ℕ) :
    -- one run fails with probability at most `1/2`
    (runGLaw ε₀ M τ wt K accM (mRun ε₀ N)).P
        {p | RunGFails ε₀ M τ wt K accM (mRun ε₀ N) p} ≤ 1 / 2 ∧
    -- almost-sure return: no return within `n` runs with probability at most `2^{-n}`
    (attLaw (runGLaw ε₀ M τ wt K accM (mRun ε₀ N)) n).P
        {x | allFail (fun p => ¬ RunGFails ε₀ M τ wt K accM (mRun ε₀ N) p) n x} ≤ (1 / 2) ^ n ∧
    -- the expected total bit cost: the setup once, every run charged, failed ones included
    (attLaw (runGLaw ε₀ M τ wt K accM (mRun ε₀ N)) n).E
        (restartCost Cset (runTotal ε₀ M τ wt K accM (mRun ε₀ N) eM wM)
          (fun p => ¬ RunGFails ε₀ M τ wt K accM (mRun ε₀ N) p) n) ≤
      Cset + 2 * (stageB ε₀ N eM wM + 70 / 61 * (CchkG * N ^ 7) + 70 / 61 * levelB N +
        levelB N + outB ε₀ N) ∧
    -- every returned run: the output decodes to the certified circuit of that run
    ∀ (p : Draws (mRun ε₀ N) (runD N) × RunOut ε₀ (N := N) K (mRun ε₀ N))
      (ρ : RouteChoice (runD N)), routeOf (mRun ε₀ N) (runD N) p.1 = some ρ →
      ¬ RunFails ε₀ M τ wt K accM (mRun ε₀ N) p.2 →
      (pruneD (emitOut ε₀ M τ wt K accM (mRun ε₀ N) p ρ)).circ =
          runCircOut ε₀ M τ wt K accM (mRun ε₀ N) p ρ ∧
      Implements (runCircOut ε₀ M τ wt K accM (mRun ε₀ N) p ρ) (cleanEmb _ _) (Vrun (hSrun N) τ
          (runθ (hSrun N) τ wt K accM (mRun ε₀ N) (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2)
          (runω (hSrun N) τ wt K accM (mRun ε₀ N) (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2)
          (X0 ε₀ (qRun N) M) ε₀) ∧
      ((runCircOut ε₀ M τ wt K accM (mRun ε₀ N) p ρ).tcount : ℝ) ≤ CrunTG ε₀ * N ∧
      (outLen (emitOut ε₀ M τ wt K accM (mRun ε₀ N) p ρ) : ℝ) ≤ outB ε₀ N ∧
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ rhoD ε₀ →
        DiamondLE (Vrun (hSrun N) τ
            (runθ (hSrun N) τ wt K accM (mRun ε₀ N) (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2)
            (runω (hSrun N) τ wt K accM (mRun ε₀ N) (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2)
            (X0 ε₀ (qRun N) M) ε₀ *
            dataEmb N (qRun N) (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))))
          (dataEmb N (qRun N) (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))) *
            U) ε₀ := by
  set m := mRun ε₀ N with hm
  obtain ⟨h1, h2, h3, -, h5⟩ := one_run_graphs hε0 hε hN M hMd hM τ wt K accM hT m
  have hfail : (runGLaw ε₀ M τ wt K accM m).P {p | RunGFails ε₀ M τ wt K accM m p} ≤ 1 / 2 :=
    h1.trans (fail_le_half _ _)
  have hfail' : (runGLaw ε₀ M τ wt K accM m).P
      {p | ¬ ¬ RunGFails ε₀ M τ wt K accM m p} ≤ 1 / 2 := by
    simpa only [not_not] using hfail
  -- the output of a returned run
  have hout : ∀ p, outBits ε₀ M τ wt K accM m p ≤ outB ε₀ N := by
    intro p
    unfold outBits
    split
    · rename_i ρ hr
      split_ifs with hf
      · unfold outB; positivity
      · obtain ⟨-, -, -, hW, -, hS, -⟩ := h5 p ρ hr hf
        have hb' := outLen_le (emitOut ε₀ M τ wt K accM m p ρ) (Nat.le_floor hS)
          (Nat.le_floor hW)
        unfold outB
        exact_mod_cast hb'
    · unfold outB; positivity
  have hE : (runGLaw ε₀ M τ wt K accM m).E (runTotal ε₀ M τ wt K accM m eM wM) ≤
      stageB ε₀ N eM wM + 70 / 61 * (CchkG * N ^ 7) + 70 / 61 * levelB N + levelB N +
        outB ε₀ N := by
    have hck := run_checks ε₀ hN M τ wt K accM m
    have hdr : (runGLaw ε₀ M τ wt K accM m).E (fun p => drawBitsCount m (runD N) p.1) ≤
        70 / 61 * levelB N := by
      have e : (runGLaw ε₀ M τ wt K accM m).E (fun p => drawBitsCount m (runD N) p.1) =
          (drawLaw m (runD N)).E (drawBitsCount m (runD N)) := FinLaw.E_prod_fst _ _ _
      rw [e]
      refine (E_drawBitsCount m (runD N)).trans ?_
      have := towerSum_runD_le (fun S => S.drawBits) (fun S _ hW => drawBits_le_poly S hW) hN
      linarith
    have hset := towerSum_runD_le (fun S => S.setBits) (fun S _ hW => setBits_le_poly S hW) hN
    have hob : (runGLaw ε₀ M τ wt K accM m).E (outBits ε₀ M τ wt K accM m) ≤ outB ε₀ N :=
      (FinLaw.E_mono _ fun p _ => hout p).trans (le_of_eq (FinLaw.E_const _ _))
    unfold runTotal
    rw [FinLaw.E_add', FinLaw.E_add', FinLaw.E_add', FinLaw.E_add', FinLaw.E_const]
    unfold stageB
    linarith
  refine ⟨hfail, P_noReturn_le _ _ hfail' n, ?_, ?_⟩
  · refine (E_restartCost_le _ Cset _ (runTotal_nonneg ε₀ M τ wt K accM m eM wM) _ hfail' n).trans ?_
    linarith
  · intro p ρ hr hf
    obtain ⟨-, hImp, hTc, -, hC, -, hD⟩ := h5 p ρ hr hf
    refine ⟨by rw [pruneD_circ, hC], hImp, hTc, ?_, hD⟩
    have := hout p
    unfold outBits at this
    rw [hr] at this
    simpa [hf] using this

end Compile

end Graded
