import GradedSynthesis.Algo.StageX
import GradedSynthesis.Algo.CompileK

/-!
# The executed compiler of Theorem 2.2 (Section 8)

The compiler of Theorem 2.2 on explicit data: from the common exponent `E ≥ eB l (kk l + 1)` of
the root targets and the numerators `X₀` of the initial target at `E`, it runs the `P =
2^{kOf p + 1}` executed stages `stagesX (stageOps …)` (`Algo/StageX.lean`): executed basis
searches, leaf draws, actual blocks, root tests and residuals, every counted operation charged.

* `compileXR N p E hE X₀ pc m`: the executed compiler with the public charge `pc` and the cap
  `m` on every loop.
* **`compileXR_eq`**: it **is** the compiler `compileG` of `Algo/CompileK.lean` with the charges
  of the executed computations at the canonical data (`tcO`, `acO`, `rcO`), whenever `X₀`
  represents the initial target `trX N p M` at `E` and that target satisfies `Inv E`. Hence
  `compileXR_fail` (under the hypotheses of the cited declarations, failure probability at most `P (nodes + 1) 2^{−m}`), `compileXR_sound` (every
  returned family of programs gives the selection circuit `selX N p o` with `SoundAt`) and the
  expected-cost bound `compileXR_ecost` in terms of bounds on the three charges.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Algo

namespace X

open Exec Sec5 Round Depth Prog Upper

/-- The layout of the interface at dimension `N`. -/
abbrev lN (N : ℕ) : ℕ := Fintype.card (Fin (qOf N))

/-- **The executed compiler** at the common exponent `E` with the numerators `X₀` of the initial
target, the public charge `pc` and the cap `m`. -/
noncomputable def compileXR (N p E : ℕ) (hE : eB (lN N) (kk (lN N) + 1) ≤ E)
    (X₀ : TX (lN N) (kk (lN N) + 1)) (pc m : ℕ) : Rnd (Option (Out N)) :=
  Rnd.tick pc (Rnd.bind (stagesX (stageOps (hl := hlN N) hE) m (2 ^ (kOf p + 1)) X₀)
    fun o => Rnd.ret (o.map fun xs => fun j => xs.getD j (dfltD (walshFam _) _)))

/-- **The executed compiler is the compiler with the executed charges**: when `X₀` represents the
initial target at `E` and the initial target satisfies the invariant `Inv E`. -/
theorem compileXR_eq {N p E : ℕ} (hE : eB (lN N) (kk (lN N) + 1) ≤ E) (M : InMat N)
    {X₀ : TX (lN N) (kk (lN N) + 1)}
    (hX₀ : (searchOps (hlN N) E).rep (kk (lN N) + 1) X₀ (trX N p M))
    (hQ : Inv E (trX N p M)) (pc m : ℕ) :
    compileXR N p E hE X₀ pc m =
      compileG pc (tcO (searchOps (hlN N) E)) (acO (stageOps (hl := hlN N) hE))
        (rcO (stageOps (hl := hlN N) hE)) p (trX N p M) m := by
  unfold compileXR compileG
  rw [sim_stages (stageOps (hl := hlN N) hE) m _ X₀ _ hX₀ hQ]

/-- **Failure of one executed run** with cap `m`. -/
theorem compileXR_fail {N p E : ℕ} (hE : eB (lN N) (kk (lN N) + 1) ≤ E) (M : InMat N)
    {X₀ : TX (lN N) (kk (lN N) + 1)}
    (hX₀ : (searchOps (hlN N) E).rep (kk (lN N) + 1) X₀ (trX N p M))
    (hQ : Inv E (trX N p M)) (pc m : ℕ) :
    Rnd.prob (compileXR N p E hE X₀ pc m) (fun o => o = none) ≤
      ((2 ^ (kOf p + 1) : ℕ) : ℝ) * ((nodes (lN N) (kk (lN N) + 1) + 1 : ℕ) * (1 / 2) ^ m) := by
  rw [compileXR_eq hE M hX₀ hQ]
  exact compileG_fail pc _ _ _ p (trX N p M) hE hQ m

/-- **Soundness of every output of the executed compiler.** -/
theorem compileXR_sound {N p E : ℕ} (hE : eB (lN N) (kk (lN N) + 1) ≤ E) (M : InMat N)
    (hN : 2 ≤ N) (hp : 1 ≤ p) {U₀ : Matrix (Fin N) (Fin N) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ) (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6))
    {X₀ : TX (lN N) (kk (lN N) + 1)}
    (hX₀ : (searchOps (hlN N) E).rep (kk (lN N) + 1) X₀ (trX N p M))
    (hQ : Inv E (trX N p M)) (pc m : ℕ) (o : Out N)
    (ho : Rnd.Outs (compileXR N p E hE X₀ pc m) (some o)) :
    SoundAt Level.KX (Kup (Level.KX.toScheme Level.selectFor_KX)) p M.val U₀ o
      (Fintype.card (Level.RtSel.TWRt (lN N) (kOf p + 1))) (selX N p o) := by
  rw [compileXR_eq hE M hX₀ hQ] at ho
  exact compileG_sound M hN hp hU₀ hM pc _ _ _ m o ho

/-- **The expected cost of one executed run**, from bounds `Tb` on the executed node tests, `Bb`
on the executed attempts and `Brc` on the executed residual updates at the canonical data. -/
theorem compileXR_ecost {N p E : ℕ} (hE : eB (lN N) (kk (lN N) + 1) ≤ E) (M : InMat N)
    {X₀ : TX (lN N) (kk (lN N) + 1)}
    (hX₀ : (searchOps (hlN N) E).rep (kk (lN N) + 1) X₀ (trX N p M))
    (hQ : Inv E (trX N p M)) (pc : ℕ)
    (Tb : ℕ → ℝ) (hTb0 : ∀ h, 0 ≤ Tb h)
    (htc : ∀ h A sd, Adm E (h + 1) A → ((tcO (searchOps (hlN N) E)) h A sd : ℝ) ≤ Tb h)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hac : ∀ A, Inv E A → ∀ S, Fixed (alS (lN N)) (aS (lN N)) (kk (lN N) + 1)
      (basesT (hlN N) _ S) A → ∀ ω, ((acO (stageOps (hl := hlN N) hE)) S A ω : ℝ) ≤ Bb)
    {Brc : ℝ} (hBrc : 0 ≤ Brc)
    (hrc : ∀ A x, Inv E A → ((rcO (stageOps (hl := hlN N) hE)) A x : ℝ) ≤ Brc) (m : ℕ) :
    Rnd.ecost (compileXR N p E hE X₀ pc m) ≤
      (pc : ℝ) + ((2 ^ (kOf p + 1) : ℕ) : ℝ) *
        ((searchB (lN N) (walshFam (lN N)).r Tb (kk (lN N) + 1) +
          2 * ((leaves (lN N) (kk (lN N) + 1) * Fintype.card (LQ (shp (lN N))) : ℕ) *
              (tauL (lN N) E : ℝ) + Bb)) + Brc) := by
  rw [compileXR_eq hE M hX₀ hQ]
  exact compileG_ecostG pc _ _ _ p (trX N p M) hE hQ Tb hTb0 htc hBb0 hac hBrc hrc m

end X

end Algo

end Graded
