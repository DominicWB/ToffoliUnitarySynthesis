import GradedSynthesis.Gen.GenXInv
import GradedSynthesis.Gen.PlanProv
import GradedSynthesis.Gen.CrudeZ
import GradedSynthesis.Gen.PrgLeafPoly
import GradedSynthesis.Algo.PolyNP

/-!
# The emitted description with the public data: parameters and size conditions (Theorem 2.2)

The emitted description `GX.genX` reads the public data of the plan through counted families.
Here they are the readers of the public data computed once (`Plan.planSetupC`):

* `pubX N`, `RX N`, `plIX N`: the public data at the layout `l = lN N` and its readers for the
  annotation (`Dsc.PlanR`) and for the invocations (`InvG.IPl`); `RX_OK`, `plIX_OK`: they compute
  the plan; `plIX_cost`: their evaluations cost at most `cAt l Z` (`InvG.IPl.Cost`);
* `ZF N p = 4 ZX l L + Zpl`: the bit length of the analysis, with `L = k + 1`; **`lt_ZF`**: every
  number below `XB l L ^ 4` is below `2^{ZF}`, and every crude size of `Gen/CrudeZ.lean` is;
  `ZF_poly`: `ZF` is polynomial in `N + p`.
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

open Exec Graded.Level Graded.Level.Pub Graded.Depth Graded.Upper Graded.Round

namespace GX

/-- **The public data of the plan** at the layout of `N`, computed once. -/
noncomputable def pubX (N : ℕ) : Plan.PubData := (Plan.planSetupC (Algo.X.lN N)).val

/-- The readers of the public data for the annotation. -/
noncomputable def RX (N : ℕ) : Dsc.PlanR := Plan.planR (pubX N)

/-- The readers of the public data for the invocations. -/
noncomputable def plIX (N : ℕ) : ℕ → InvG.IPl := Plan.planI (pubX N)

theorem RX_OK (N : ℕ) : (RX N).OK (plan (Algo.X.lN N)) := Plan.planR_OK (Algo.hlN N)

theorem plIX_OK (N : ℕ) (h : ℕ) (hT : h ≤ (plan (Algo.X.lN N)).top) :
    (plIX N h).OK (plan (Algo.X.lN N)) h hT :=
  Plan.planI_OK (Algo.hlN N) h hT

/-- **The bit length of the analysis**: `4 ZX l L + Zpl` at `l = lN N`, `L = k + 1`. -/
noncomputable def ZF (N p : ℕ) : ℕ :=
  4 * Crude.ZX (Algo.X.lN N) (kOf p + 1) + Plan.Zpl sc.q sharpK (Algo.X.lN N)

lemma Zpl_le_ZF (N p : ℕ) : Plan.Zpl sc.q sharpK (Algo.X.lN N) ≤ ZF N p := by
  unfold ZF; omega

lemma ZX_le_ZF (N p : ℕ) : Crude.ZX (Algo.X.lN N) (kOf p + 1) ≤ ZF N p := by
  unfold ZF; omega

/-- A crude size below `2^{ZX}` is below `2^{ZF}`. -/
lemma lt_ZF_of_ZX {N p x : ℕ} (h : 2 ^ 10 * x < 2 ^ Crude.ZX (Algo.X.lN N) (kOf p + 1)) :
    x < 2 ^ ZF N p := by
  have h1 : 2 ^ Crude.ZX (Algo.X.lN N) (kOf p + 1) ≤ 2 ^ ZF N p :=
    Nat.pow_le_pow_right (by norm_num) (ZX_le_ZF N p)
  have h2 : x ≤ 2 ^ 10 * x := Nat.le_mul_of_pos_left _ (by norm_num)
  omega

/-- **Every number below `XB^4` is below `2^{ZF}`.** -/
lemma lt_ZF {N p x : ℕ} (h : x ≤ Crude.XB (Algo.X.lN N) (kOf p + 1) ^ 4) : x < 2 ^ ZF N p := by
  have h1 := Crude.XB_lt_ZX (Algo.X.lN N) (kOf p + 1)
  have h2 : Crude.XB (Algo.X.lN N) (kOf p + 1) < 2 ^ Crude.ZX (Algo.X.lN N) (kOf p + 1) := by
    have : Crude.XB (Algo.X.lN N) (kOf p + 1) ≤ 2 ^ 10 * Crude.XB (Algo.X.lN N) (kOf p + 1) :=
      Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have h3 : Crude.XB (Algo.X.lN N) (kOf p + 1) ^ 4 < (2 ^ Crude.ZX (Algo.X.lN N) (kOf p + 1)) ^ 4 :=
    Nat.pow_lt_pow_left h2 (by norm_num)
  have h4 : (2 ^ Crude.ZX (Algo.X.lN N) (kOf p + 1)) ^ 4 ≤ 2 ^ ZF N p := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by unfold ZF; omega)
  omega

/-- The linear sizes are below `ZF`: `6 l + L + 25 ≤ ZF`. -/
lemma lin_le_ZF (N p : ℕ) : 6 * Algo.X.lN N + (kOf p + 1) + 25 ≤ ZF N p :=
  (Crude.le_ZX _ _).trans (ZX_le_ZF N p)

/-- **The bit length is polynomial** in `N + p`. -/
theorem ZF_poly : Algo.PolyNP ZF := by
  have hl := Algo.PolyNP.lN
  have hk := Algo.PolyNP.kOf
  refine Algo.PolyNP.mono (g := fun N p =>
    4 * ((2 * Crude.C₀ + 31) * (Algo.X.lN N + (kOf p + 1) + 1)) +
      (28 * (sc.q * Algo.X.lN N) + 560 * sc.q + 7100 * Algo.X.lN N + 142000 + sharpK +
        8 * (Algo.X.lN N * Algo.X.lN N) + 64 * Algo.X.lN N + 128)) ?_ ?_
  · have a1 := Algo.PolyNP.smul 4 (Algo.PolyNP.smul (2 * Crude.C₀ + 31)
      (Algo.PolyNP.add (Algo.PolyNP.add hl hk) (Algo.PolyNP.const 1)))
    have a2 := Algo.PolyNP.add (Algo.PolyNP.add (Algo.PolyNP.add (Algo.PolyNP.add
      (Algo.PolyNP.add (Algo.PolyNP.add (Algo.PolyNP.smul 28 (Algo.PolyNP.smul sc.q hl))
        (Algo.PolyNP.const (560 * sc.q))) (Algo.PolyNP.smul 7100 hl))
        (Algo.PolyNP.const 142000)) (Algo.PolyNP.const sharpK))
      (Algo.PolyNP.smul 8 (Algo.PolyNP.mul hl hl))) (Algo.PolyNP.add (Algo.PolyNP.smul 64 hl)
        (Algo.PolyNP.const 128))
    refine Algo.PolyNP.mono (Algo.PolyNP.add a1 a2) fun N p _ _ => le_of_eq ?_
    ring
  · intro N p _ _
    have := Crude.ZX_le (Algo.X.lN N) (kOf p + 1)
    unfold ZF Plan.Zpl Plan.Zp
    omega

end GX

end Gen

end Graded
