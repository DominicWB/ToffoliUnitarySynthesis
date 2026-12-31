import GradedSynthesis.Algo.CompileXR
import GradedSynthesis.Algo.XInit
import GradedSynthesis.Algo.Final

/-!
# The setup and the capped trial of the implemented compiler (Theorem 2.2)

* **`setupXC N p M`**: the counted setup of one input: the layout `q(N)`, the common exponent
  `E_r` of the root targets (`ErC`) and the numerators of the initial target at `E_r`
  (`initXC`), on the indices of the root height. `setupXC_rep`: they represent the initial target
  `trX N p M` (Eq. (262)); `inv_trX`: under the promise the initial target satisfies the invariant
  `Inv E_r`.
* **`capX N p = kOf p + 3 q(N) + 3`**: the cap on every loop of one trial (computed by `capXC`).
  For a dyadic `M` within `2^{−p−6}` of some unitary, `trialX_fail` bounds the failure
  probability by `1/2` for one capped run with `P = 2^{kOf p + 1}` stages.
* `trialX N p M` runs `compileXR` from the setup. With that input promise, `N ≥ 2`
  and `p ≥ 1`, `trialX_sound` gives `SoundAt` for each successful output.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Algo

namespace X

open Exec Sec5 Round Depth Prog Upper

/-- **The counted setup of one input**: the numerators of the initial target at the common
exponent `E_r`, on the indices of the root height. -/
def setupXC (N p : ℕ) (M : InMat N) : Cnt (TX (lN N) (kk (lN N) + 1)) := do
  let q ← qOfC N
  let E ← ErC q p M.size
  let X ← initXC N p M E
  pure (castD (rkcard_Ix (shp (lN N)) (kk (lN N) + 1)).symm X)

lemma setupXC_val (N p : ℕ) (M : InMat N) :
    (setupXC N p M).val = castD (rkcard_Ix (shp (lN N)) (kk (lN N) + 1)).symm
      (initXC N p M (Er (lN N) p M.size)).val := by
  have hq : qOf N = lN N := (Fintype.card_fin _).symm
  simp only [setupXC, val_bind, val_pure, qOfC_val, ErC_val, hq]

/-- **The setup represents the initial target** at the common exponent. -/
theorem setupXC_rep (N p : ℕ) (M : InMat N) :
    (searchOps (hlN N) (Er (lN N) p M.size)).rep (kk (lN N) + 1) (setupXC N p M).val
      (trX N p M) := by
  rw [setupXC_val]
  show RepI (Et (lN N) (Er (lN N) p M.size) (kk (lN N) + 1)) (kk (lN N) + 1) _ (trX N p M)
  rw [Et_root]
  exact (initXC_rep_Er N p M).repI

/-- Under the promise the initial target satisfies the invariant of the root targets. -/
theorem inv_trX {N p : ℕ} (M : InMat N) {U₀ : Matrix (Fin N) (Fin N) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ) (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) :
    Inv (Er (lN N) p M.size) (trX N p M) :=
  inv_initX M (le_max_left _ _) hU₀ hM

/-- **The cap of one trial.** -/
def capX (N p : ℕ) : ℕ := kOf p + 3 * qOf N + 3

/-- The counted cap. -/
def capXC (N p : ℕ) : Cnt ℕ := do
  let k ← kOfC p
  let q ← qOfC N
  let q3 ← Gen.mulC 3 q
  let s ← addN k q3
  addN s 3

@[simp] lemma capXC_val (N p : ℕ) : (capXC N p).val = capX N p := by
  simp [capXC, capX, Gen.mulC_val, addN_val]

/-- **One capped trial** of the executed compiler. -/
noncomputable def trialX (N p : ℕ) (M : InMat N) : Rnd (Option (Out N)) :=
  compileXR N p (Er (lN N) p M.size) (le_max_right _ _) (setupXC N p M).val 0 (capX N p)

/-- If `M.val` is within `2^{−p−6}` of a unitary, one capped trial fails with
probability at most `1/2`. -/
theorem trialX_fail {N p : ℕ} (M : InMat N) {U₀ : Matrix (Fin N) (Fin N) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ) (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) :
    Rnd.prob (trialX N p M) (fun o => o = none) ≤ 1 / 2 := by
  have h := compileXR_fail (le_max_right _ _) M (setupXC_rep N p M) (inv_trX M hU₀ hM) 0
    (capX N p)
  refine h.trans ?_
  have hn : nodes (lN N) (kk (lN N) + 1) ≤ (2 ^ lN N) ^ 3 := nodes_le3 (hlN N)
  generalize nodes (lN N) (kk (lN N) + 1) = n at hn ⊢
  have hq : lN N = qOf N := Fintype.card_fin _
  rw [hq] at hn
  have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((2 : ℝ) ^ qOf N) ^ 3 := by
    have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ qOf N) ^ 3 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have h2 : (n : ℝ) ≤ ((2 : ℝ) ^ qOf N) ^ 3 := by exact_mod_cast hn
    push_cast
    linarith
  have e : ((2 ^ (kOf p + 1) : ℕ) : ℝ) * (2 * ((2 : ℝ) ^ qOf N) ^ 3 * (1 / 2) ^ capX N p) =
      1 / 2 := by
    unfold capX
    push_cast
    rw [← pow_mul, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, inv_pow]
    rw [show kOf p + 3 * qOf N + 3 = (kOf p + 1) + (qOf N * 3) + 2 by ring, pow_add, pow_add]
    field_simp
    ring
  calc ((2 ^ (kOf p + 1) : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (1 / 2) ^ capX N p)
      ≤ ((2 ^ (kOf p + 1) : ℕ) : ℝ) * (2 * ((2 : ℝ) ^ qOf N) ^ 3 * (1 / 2) ^ capX N p) := by
        gcongr
    _ = 1 / 2 := e

/-- For `N ≥ 2`, `p ≥ 1` and `M.val` within `2^{−p−6}` of a unitary `U₀`, every
successful output gives a sound selection circuit for `U₀`. -/
theorem trialX_sound {N p : ℕ} (M : InMat N) (hN : 2 ≤ N) (hp : 1 ≤ p)
    {U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) (o : Out N)
    (ho : Rnd.Outs (trialX N p M) (some o)) :
    SoundAt Level.KX (Kup (Level.KX.toScheme Level.selectFor_KX)) p M.val U₀ o
      (Fintype.card (Level.RtSel.TWRt (lN N) (kOf p + 1))) (selX N p o) :=
  compileXR_sound (le_max_right _ _) M hN hp hU₀ hM (setupXC_rep N p M) (inv_trX M hU₀ hM) 0
    (capX N p) o ho

end X

end Algo

end Graded
