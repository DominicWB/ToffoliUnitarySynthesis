import GradedSynthesis.Compile.Cost

/-!
# Theorem 2.2: certified sizes of the root targets that the compiler visits

Sections 8.2 and 8.3 (bit lengths of the targets and residuals, Eqs. (249) and (250)). The compiler
works on root targets `A_q = c X_q` over `ℛ = ℤ[ζ, 1/2]`: the input `A₀` and the residuals
`A_{q+1} = 2 A_q − 2 B_q` of the accepted actual blocks `B_q`. The bit costs of
`Exact.expected_bits` and `Compile.compiler_stages` are stated for root targets of given sizes
`(eR, wR)`; this file supplies these sizes for the targets that the compiler actually visits.

* `stageStates_grow`: if a transition maps the states of size `w` to states of size `w + δ`, the
  states visited by `P` stages have size at most `w₀ + δ P`.
* **`stage_sizes`**: if the first root target has exponent `E ≥ Eb L` and width `w`, with
  `w ≥ Wb L + (E − Eb L)` (the sizes of the actual blocks at the root, `Exact.blocks_exact`),
  then on **every** outcome of the stages each visited root target `c Y` is a contraction times
  `c` with exponent `E` and width at most `w + 2P`: the accepted block has the public sizes of
  the root, the difference `c Y − B` adds a bit and the factor `2` another.
* **`compiler_stages_exact`**: `compiler_stages` with the cost model at the root sizes
  `(E, w + 2P)`, together with these sizes for every visited target, and for every visited
  target and every attempt the public sizes `TE, TW` of all targets of its tree
  (`Exact.targets_exact`) and the sizes of its actual block (`Exact.blocks_exact`). So the
  operand sizes on which the bit profile is computed are those of the compiler's own residuals.

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Finset Filter
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded

/-- **Growth of the sizes along dependent stages.** If the states of size `w` go to states of
size `w + δ`, every state visited by `P` stages started at size `w` has size at most `w + δ P`. -/
theorem stageStates_grow {X Ω : Type} (nxt : X → Ω → X) (S : ℕ → X → Prop) (δ : ℕ)
    (hmono : ∀ w w' x, w ≤ w' → S w x → S w' x)
    (hstep : ∀ w x, S w x → ∀ ω, S (w + δ) (nxt x ω)) :
    ∀ (P w : ℕ) (x : X), S w x → ∀ h : Att Ω P, ∀ y ∈ stageStates nxt x P h,
      S (w + δ * P) y
  | 0, _, _, _, _, y, hy => by simp [stageStates] at hy
  | P + 1, w, x, hx, h, y, hy => by
    simp only [stageStates, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hmono w _ y (by omega) hx
    · have := stageStates_grow nxt S δ hmono hstep P (w + δ) (nxt x h.1) (hstep w x hx h.1)
        h.2 y hy
      have e : w + δ + δ * P = w + δ * (P + 1) := by ring
      rwa [e] at this

namespace Compile

open Sec4 Sec4.Sched Sec5 Exact

variable {e₀ k n : ℕ}

/-- `c • ((2/c) • M) = 2 • M` for the residual. -/
lemma smul_two_div {c : ℝ} (hc : c ≠ 0) {ι : Type*} (M : Matrix ι ι ℂ) :
    ((c : ℝ) : ℂ) • ((((2 / c : ℝ)) : ℂ) • M) = ((((2 : ℝ) ^ 1 / 2 ^ 0 : ℝ)) : ℂ) • M := by
  rw [smul_smul]
  congr 1
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  push_cast
  field_simp

/-- **The sizes of the root targets visited by the compiler** (Section 8.2). For all
large `n`: if the first root target `c X₀` has exponent `E ≥ Eb L` and width
`w ≥ Wb L + (E − Eb L)`, then on every outcome of `P` stages every visited target `Y` is a
contraction whose root target `c Y` has exponent `E` and width at most `w + 2P`. -/
theorem stage_sizes (he : 179 ≤ e₀) (hk : 12 ≤ k)
    (hck : 600 * ((e₀ : ℝ) + 41) * cAmp k ≤ 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (σf : (sched e₀ n).SigmaF)
      (wt : (sched e₀ n).WordTests (cAmp k)) (K : Finset (sched e₀ n).Key)
      (accM : Mat (sched e₀ n).shape (sched e₀ n).L → Prop) [DecidablePred accM],
      GapTest (7 * cAmp k / 40) (cAmp k / 4) accM → ∀ (m P E w : ℕ),
      Eb (sched e₀ n) (cAmp k) (sched e₀ n).L ≤ E →
      Wb (sched e₀ n) (cAmp k) (sched e₀ n).L + (E - Eb (sched e₀ n) (cAmp k) (sched e₀ n).L) ≤ w →
      ∀ X₀ : Mat (sched e₀ n).shape (sched e₀ n).L, ‖X₀‖ ≤ 1 →
        MatRE E w (((cAmp k : ℝ) : ℂ) • X₀) →
      ∀ h, ∀ Y ∈ stageStates (nextTgt accM σf wt K m) X₀ P h,
        ‖Y‖ ≤ 1 ∧ MatRE E (w + 2 * P) (((cAmp k : ℝ) : ℂ) • Y) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((hypW_eventually he hk hck).and (sched_OK e₀ he))
  obtain ⟨n₁, hn₁⟩ := root_words he hk hck
  refine ⟨max n₀ n₁, fun n hn => ?_⟩
  obtain ⟨⟨h0, hW⟩, hS, -⟩ := hn₀ n (le_of_max_le_left hn)
  have hRW := hn₁ n (le_of_max_le_right hn)
  have hc : 0 < cAmp k := cAmp_pos k
  have hc1 : cAmp k ≤ 1 := (cAmp_small hk).trans (by norm_num)
  set S := sched e₀ n with hSdef
  set c := cAmp k with hcdef
  intro σf wt K accM _ hT m P E w hE hw X₀ hX₀ hA₀
  -- the sizes of an accepted block
  have hB : ∀ Y : Mat S.shape S.L, ‖Y‖ ≤ 1 → ∀ x : S.Tab K × Samp S.shape S.L,
      MatRE (Eb S c S.L) (Wb S c S.L) (accBlk σf wt K Y x) := by
    intro Y hY x
    have hθ := S.wordsOK_tab wt σf K x.1 (h0 σf)
    have hadm : (S.par c).Adm S.L (((c : ℝ) : ℂ) • Y) := (hW σf _ hθ).root_adm Y hY
    exact (blocks_exact hS hc hc1 hθ).1 S.L le_rfl _ hadm x.2
  -- soundness: the next target is a contraction
  have hsound : ∀ Y : Mat S.shape S.L, ‖Y‖ ≤ 1 → ∀ x, accR accM σf wt K Y x →
      ‖accBlk σf wt K Y x - ((c : ℝ) : ℂ) • Y‖ ≤ c / 4 :=
    fun Y hY x hx => (hRW σf wt K Y hY accM hT).1 x.1 x.2 hx
  -- the invariant
  let Sz : ℕ → Mat S.shape S.L → Prop := fun v Y =>
    ‖Y‖ ≤ 1 ∧ Wb S c S.L + (E - Eb S c S.L) ≤ v ∧ MatRE E v (((c : ℝ) : ℂ) • Y)
  have hmono : ∀ v v' Y, v ≤ v' → Sz v Y → Sz v' Y := by
    intro v v' Y hvv hY
    exact ⟨hY.1, hY.2.1.trans hvv, hY.2.2.mono hvv⟩
  have hstep : ∀ v Y, Sz v Y → ∀ a, Sz (v + 2) (nextTgt accM σf wt K m Y a) := by
    intro v Y hY a
    obtain ⟨hY1, hv, hYs⟩ := hY
    unfold nextTgt
    split
    · rename_i p hp
      have hacc := firstAcc_acc _ m a p hp
      have hb := hsound Y hY1 p.2 hacc
      refine ⟨?_, by omega, ?_⟩
      · have h2 : ‖((2 / c : ℝ) : ℂ)‖ = 2 / c := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [norm_smul, h2, norm_sub_rev]
        calc 2 / c * ‖accBlk σf wt K Y p.2 - ((c : ℝ) : ℂ) • Y‖ ≤ 2 / c * (c / 4) := by
              gcongr
          _ = 1 / 2 := by field_simp; ring
          _ ≤ 1 := by norm_num
      · have hBl := (hB Y hY1 p.2).lift_le hE
        have hd := (hYs.sub hBl).smul_dyadic 1 0
        rw [smul_two_div hc.ne']
        have hmax : max v (Wb S c S.L + (E - Eb S c S.L)) + 1 + 1 = v + 2 := by omega
        rw [← hmax]
        simpa using hd
    · refine ⟨by simp, by omega, ?_⟩
      rw [smul_zero]
      exact MatRE.zero
  have hX₀' : Sz w X₀ := ⟨hX₀, hw, hA₀⟩
  intro h Y hY
  have := stageStates_grow (nextTgt accM σf wt K m) Sz 2 hmono hstep P w X₀ hX₀' h Y hY
  exact ⟨this.1, this.2.2⟩

/-- **The `P` programs of the circuit with certified operand sizes** (Sections 8.2 and 8.3).
For all large `n`, every gap root test, every first target `X₀` whose root target `c X₀` has
exponent `E ≥ Eb L` and width `w ≥ Wb L + (E − Eb L)`, every number `P` of programs and every
cap `m`:

* the expected bit cost of the `P` stages, with the cost model at the root sizes `(E, w + 2P)`,
  is at most `P · 8n (n + 1) 4^n BitsMax (E, w + 2P)`, and the compiler fails to return with
  probability at most `P 2^{−m}` (`compiler_stages`);
* on **every** outcome, every visited target `Y` is a contraction whose root target `c Y` has
  exponent `E` and width at most `w + 2P` (`stage_sizes`), so for every attempt `(T, ω)` on it
  every target of the tree has the public sizes `TE, TW` of these root sizes
  (`Exact.targets_exact`), the actual block has the sizes `(Eb L, Wb L)`
  (`Exact.blocks_exact`), and an accepted block passes `‖B − cY‖ ≤ c/4`. -/
theorem compiler_stages_exact (he : 179 ≤ e₀) (hk : 12 ≤ k)
    (hck : 600 * ((e₀ : ℝ) + 41) * cAmp k ≤ 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (σf : (sched e₀ n).SigmaF)
      (wt : (sched e₀ n).WordTests (cAmp k)) (K : Finset (sched e₀ n).Key)
      (accM : Mat (sched e₀ n).shape (sched e₀ n).L → Prop) [DecidablePred accM],
      GapTest (7 * cAmp k / 40) (cAmp k / 4) accM → ∀ (P m E w : ℕ),
      Eb (sched e₀ n) (cAmp k) (sched e₀ n).L ≤ E →
      Wb (sched e₀ n) (cAmp k) (sched e₀ n).L + (E - Eb (sched e₀ n) (cAmp k) (sched e₀ n).L) ≤ w →
      ∀ X₀ : Mat (sched e₀ n).shape (sched e₀ n).L, ‖X₀‖ ≤ 1 →
        MatRE E w (((cAmp k : ℝ) : ℂ) • X₀) →
        (stageLaw (fun X => attLaw ((sched e₀ n).rootLaw wt σf K (((cAmp k : ℝ) : ℂ) • X)) m)
            (nextTgt accM σf wt K m) X₀ P).E
          (stageCost (nextTgt accM σf wt K m)
            (fun X => retryCost (fun x => cost (fun h => (bitProfile (sched e₀ n) (cAmp k) E
              (w + 2 * P) h : ℝ)) (sched e₀ n).L x.2) (accR accM σf wt K X) m) X₀ P) ≤
          P * (8 * n * ((n : ℝ) + 1) * 4 ^ n * BitsMax (sched e₀ n) (cAmp k) E (w + 2 * P)) ∧
        (stageLaw (fun X => attLaw ((sched e₀ n).rootLaw wt σf K (((cAmp k : ℝ) : ℂ) • X)) m)
            (nextTgt accM σf wt K m) X₀ P).P
          {h | stageFail (nextTgt accM σf wt K m) (fun X => allFail (accR accM σf wt K X) m) X₀ P h}
          ≤ P * (1 / 2) ^ m ∧
        ∀ h, ∀ Y ∈ stageStates (nextTgt accM σf wt K m) X₀ P h,
          ‖Y‖ ≤ 1 ∧ MatRE E (w + 2 * P) (((cAmp k : ℝ) : ℂ) • Y) ∧
          (∀ x : (sched e₀ n).Tab K × Samp (sched e₀ n).shape (sched e₀ n).L,
            TgtOK ((sched e₀ n).dataW σf ((sched e₀ n).tabWC wt σf K x.1) (cAmp k))
              (TE (sched e₀ n) (cAmp k) E) (TW (sched e₀ n) (cAmp k) E (w + 2 * P))
              (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • Y) x.2 ∧
            MatRE (Eb (sched e₀ n) (cAmp k) (sched e₀ n).L) (Wb (sched e₀ n) (cAmp k) (sched e₀ n).L)
              (accBlk σf wt K Y x)) ∧
          ∀ a : Att ((sched e₀ n).Tab K × Samp (sched e₀ n).shape (sched e₀ n).L) m,
          ∀ p, firstAcc (accR accM σf wt K Y) m a = some p →
            ‖accBlk σf wt K Y p.2 - ((cAmp k : ℝ) : ℂ) • Y‖ ≤ cAmp k / 4 := by
  obtain ⟨n₁, hn₁⟩ := compiler_stages he hk hck
  obtain ⟨n₂, hn₂⟩ := stage_sizes he hk hck
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.1
    ((hypW_eventually he hk hck).and (sched_OK e₀ he))
  refine ⟨max (max n₁ n₂) n₃,
    fun n hn σf wt K accM _ hT P m E w hE hw X₀ hX₀ hA₀ => ?_⟩
  obtain ⟨⟨h0, hW⟩, hS, -⟩ := hn₃ n (le_of_max_le_right hn)
  have hc : 0 < cAmp k := cAmp_pos k
  have hc1 : cAmp k ≤ 1 := (cAmp_small hk).trans (by norm_num)
  obtain ⟨h1, h2, h3⟩ := hn₁ n (le_of_max_le_left (le_of_max_le_left hn)) E (w + 2 * P) σf wt K
    accM hT P m X₀ hX₀
  have hsz := hn₂ n (le_of_max_le_right (le_of_max_le_left hn)) σf wt K accM hT m P E w hE hw X₀
    hX₀ hA₀
  refine ⟨h1, h2, fun h Y hY => ?_⟩
  obtain ⟨hY1, hYs⟩ := hsz h Y hY
  refine ⟨hY1, hYs, fun x => ?_, (h3 h Y hY).2⟩
  have hθ := (sched e₀ n).wordsOK_tab wt σf K x.1 (h0 σf)
  have hadm : ((sched e₀ n).par (cAmp k)).Adm (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • Y) :=
    (hW σf _ hθ).root_adm Y hY1
  exact ⟨(targets_exact hS hc hc1 hθ E (w + 2 * P)).1 _ hadm hYs x.2,
    (blocks_exact hS hc hc1 hθ).1 _ le_rfl _ hadm x.2⟩

end Compile

end Graded
