import GradedSynthesis.Algo.CostXFinal
import GradedSynthesis.Algo.CostXSetup
import GradedSynthesis.Algo.LvGen
import GradedSynthesis.Gen.PrgLegalSize

/-!
# Theorem 2.2 for an implemented procedure

The statement of Theorem 2.2 for **one implemented Las Vegas procedure** `alg` that returns
explicit descriptions `Gen.Prg Gen.LRule ℕ` of adaptive circuits (gate blocks and consumptions of
phase states with correction rules, run by the controller `Prg.exec`):

* `ImplSpec alg wc`: there are constants `C`, `Cw` and an exponent `k` such that for all
  `N ≥ 2`, `p ≥ 1` and every dyadic input `M` within `2^{−p−6}` of a unitary `U₀`:
  1. for every number `r` of trials, the expected bit cost of the truncation after `r` trials,
     setup, failed trials and the emission of the description included, is at most
     `C (N + p + |M| + 2)^k`; it returns nothing with probability at most `2^{−r}`; and the
     truncations form one procedure;
  2. every returned description has size at most `C (N + p + |M| + 2)^k`, and on **every**
     record the controller costs at most `C (N + p + |M| + 2)^k`, using `wc N p` for ordinary
     emissions and the counted rule for corrections with no further dispatch charge.
  3. the description expands to the amplified selection circuit `cAmp (selX N p xs)` of some
     programs `xs`, with its wires numbered by their ranks, and that circuit is sound at
     `selX N p xs` (`SoundAt`): full-output error at most `2^{−p}` for every unitary within
     `2^{−p−6}` of `M` and the three simultaneous bounds of Eqs. (5)–(7) at `ℓ = p` with the
     constant `Cw`.
* **`implSpec_of_gen`**: under the hypotheses of `implSpec_of_gen`, the restarts `Rnd.lvGen S (trialX N p M) (gen N p M)` of the capped
  executed compiler `trialX` (Algo/TrialX.lean) with a setup charge `S` and an emission generator
  `gen` satisfy `ImplSpec` as soon as the setup charge, the generator's cost, the size of its
  output and the controller's cost on it are polynomially bounded and its output expands to the
  amplified selection circuit of the trial's output.
* `ImplSpecNP alg wc` uses the same input hypotheses as `ImplSpec`. The size of every
  returned description and the controller cost on every record are bounded by
  `C (N + p + 2)^k` independently of bit length. Only the expected compilation cost
  may depend on `|M|` (the last sentence of
  Theorem 2.2). `ImplSpecNP.implSpec`: it implies `ImplSpec`. **`implSpecNP_of_gen`**: the
  restarts satisfy `ImplSpecNP` when, in addition, the size of the generator's output and the
  controller's cost on it are bounded polynomially in `N + p` alone.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Algo

namespace X

open Exec Round Depth Prog Upper Gen

/-- The wires of the amplified selection circuit at the dimension `N` and the precision `p`. -/
abbrev GWX (N p : ℕ) : Type :=
  Amp.GW (Fin (qOf N)) (wN Level.KX N) (kOf p)
    (Fintype.card (Level.RtSel.TWRt (lN N) (kOf p + 1)))

/-- **An implemented procedure**: for every input and number of trials, a randomised computation
with fair coins and charged bit operations returning an explicit description or nothing. -/
abbrev ImplAlg : Type := ∀ N : ℕ, ℕ → InMat N → ℕ → Rnd (Option (Prg LRule ℕ))

/-- Theorem 2.2 for `alg` with ordinary emission rate `wc N p`. A feed computes
corrections with its counted rule and dispatches them at rate zero. -/
def ImplSpec (alg : ImplAlg) (wc : ℕ → ℕ → ℕ) : Prop :=
  ∃ (C Cw : ℝ) (k : ℕ), 0 < C ∧ 0 < Cw ∧
    ∀ (N p : ℕ) (M : InMat N), 2 ≤ N → 1 ≤ p →
    ∀ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
      (∀ r : ℕ, Rnd.ecost (alg N p M r) ≤ C * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k) ∧
      (∀ r : ℕ, Rnd.prob (alg N p M r) (fun o => o = none) ≤ (1 / 2) ^ r) ∧
      (∃ K : Rnd (Option (Prg LRule ℕ)), ∀ r : ℕ,
        alg N p M (r + 1) = Rnd.bind (alg N p M r) (Rnd.lvCont K)) ∧
      ∀ (r : ℕ) (d : Prg LRule ℕ), Rnd.Outs (alg N p M r) (some d) →
        (Prg.size LRule.sem d : ℝ) ≤ C * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k ∧
        (∀ ω : List Bool,
          ((Prg.exec LRule.sem (wc N p) d ω).cost : ℝ) ≤ C * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k) ∧
        ∃ xs : Out N, Prg.circ LRule.sem d =
            (Amp.cAmp (selX N p xs)).map (fun v : GWX N p => (Rk.rk v : ℕ)) ∧
          SoundAt Level.KX Cw p M.val U₀ xs
            (Fintype.card (Level.RtSel.TWRt (lN N) (kOf p + 1))) (selX N p xs)

/-- For `N ≥ 2`, `p ≥ 1` and dyadic `M` within `2^{−p−6}` of some unitary, the
`ImplSpec` guarantees hold with returned size and controller cost at most `C (N + p + 2)^k`
for every trial count and every record. These bounds are independent of the input
bit length. Expected construction cost may depend on `M.size`. Each returned circuit
is sound for every compatible unitary. -/
def ImplSpecNP (alg : ImplAlg) (wc : ℕ → ℕ → ℕ) : Prop :=
  ∃ (C Cw : ℝ) (k : ℕ), 0 < C ∧ 0 < Cw ∧
    ∀ (N p : ℕ) (M : InMat N), 2 ≤ N → 1 ≤ p →
    ∀ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
      (∀ r : ℕ, Rnd.ecost (alg N p M r) ≤ C * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k) ∧
      (∀ r : ℕ, Rnd.prob (alg N p M r) (fun o => o = none) ≤ (1 / 2) ^ r) ∧
      (∃ K : Rnd (Option (Prg LRule ℕ)), ∀ r : ℕ,
        alg N p M (r + 1) = Rnd.bind (alg N p M r) (Rnd.lvCont K)) ∧
      ∀ (r : ℕ) (d : Prg LRule ℕ), Rnd.Outs (alg N p M r) (some d) →
        (Prg.size LRule.sem d : ℝ) ≤ C * ((N + p + 2 : ℕ) : ℝ) ^ k ∧
        (∀ ω : List Bool,
          ((Prg.exec LRule.sem (wc N p) d ω).cost : ℝ) ≤ C * ((N + p + 2 : ℕ) : ℝ) ^ k) ∧
        ∃ xs : Out N, Prg.circ LRule.sem d =
            (Amp.cAmp (selX N p xs)).map (fun v : GWX N p => (Rk.rk v : ℕ)) ∧
          SoundAt Level.KX Cw p M.val U₀ xs
            (Fintype.card (Level.RtSel.TWRt (lN N) (kOf p + 1))) (selX N p xs)

/-- **The bounds in `N` and `p` alone imply the bounds of `ImplSpec`**, since
`N + p + 2 ≤ N + p + |M| + 2`. -/
theorem ImplSpecNP.implSpec {alg : ImplAlg} {wc : ℕ → ℕ → ℕ} (h : ImplSpecNP alg wc) :
    ImplSpec alg wc := by
  obtain ⟨C, Cw, k, hC, hCw, H⟩ := h
  refine ⟨C, Cw, k, hC, hCw, fun N p M hN hp U₀ hU₀ hM => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := H N p M hN hp U₀ hU₀ hM
  refine ⟨h1, h2, h3, fun r d hd => ?_⟩
  obtain ⟨hs, he, hx⟩ := h4 r d hd
  have hle : ((N + p + 2 : ℕ) : ℝ) ≤ ((N + p + M.size + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N + p + 2 ≤ N + p + M.size + 2)
  have hmono : C * ((N + p + 2 : ℕ) : ℝ) ^ k ≤ C * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hle k) hC.le
  exact ⟨hs.trans hmono, fun ω => (he ω).trans hmono, hx⟩

/-- For `X ≥ 1` and nonnegative coefficients, two polynomial bounds combine into one. -/
lemma poly_add {C₁ C₂ X : ℝ} {k₁ k₂ : ℕ} (hX : 1 ≤ X) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) :
    C₁ * X ^ k₁ + C₂ * X ^ k₂ ≤ (C₁ + C₂) * X ^ (k₁ + k₂) := by
  have e1 : X ^ k₁ ≤ X ^ (k₁ + k₂) := pow_le_pow_right₀ hX (by omega)
  have e2 : X ^ k₂ ≤ X ^ (k₁ + k₂) := pow_le_pow_right₀ hX (by omega)
  nlinarith [mul_le_mul_of_nonneg_left e1 h1, mul_le_mul_of_nonneg_left e2 h2]

lemma poly_mono {C X : ℝ} {k k' : ℕ} (hX : 1 ≤ X) (hC : 0 ≤ C) (hk : k ≤ k') :
    C * X ^ k ≤ C * X ^ k' :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX hk) hC

/-- Under the hypotheses of `implSpec_of_gen`, **Theorem 2.2 for the restarts of the capped executed compiler with an emission
generator**, from polynomial bounds on the setup charge, on the generator and on its output, and
from the expansion of its output. -/
theorem implSpec_of_gen (S : ∀ N : ℕ, ℕ → InMat N → ℕ)
    (gen : ∀ N : ℕ, ℕ → InMat N → Out N → Cnt (Prg LRule ℕ)) (wc : ℕ → ℕ → ℕ)
    (C₁ : ℝ) (k₁ : ℕ) (hC₁ : 0 ≤ C₁)
    (hS : ∀ N p (M : InMat N), 2 ≤ N → 1 ≤ p →
      (S N p M : ℝ) ≤ C₁ * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k₁)
    (hgen : ∀ N p (M : InMat N), 2 ≤ N → 1 ≤ p →
      ∀ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
      ∀ o : Out N, Rnd.Outs (trialX N p M) (some o) →
        ((gen N p M o).cost : ℝ) ≤ C₁ * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k₁ ∧
        (Prg.size LRule.sem (gen N p M o).val : ℝ) ≤ C₁ * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k₁ ∧
        (∀ ω : List Bool, ((Prg.exec LRule.sem (wc N p) (gen N p M o).val ω).cost : ℝ) ≤
          C₁ * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k₁) ∧
        Prg.circ LRule.sem (gen N p M o).val =
          (Amp.cAmp (selX N p o)).map (fun v : GWX N p => (Rk.rk v : ℕ))) :
    ImplSpec (fun N p M r => Rnd.lvGen (S N p M) (trialX N p M) (gen N p M) r) wc := by
  set Cs : ℝ := 300 * ((cN : ℕ) : ℝ) ^ 350 with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨2 * Cs + 4 * C₁ + 4, Kup (Level.KX.toScheme Level.selectFor_KX), 420 + k₁ + k₁,
    by positivity, Kup_pos _, ?_⟩
  intro N p M hN hp U₀ hU₀ hM
  set X : ℝ := ((N + p + M.size + 2 : ℕ) : ℝ) with hXdef
  have hX1 : (1 : ℝ) ≤ X := by rw [hXdef]; exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
  have htrial := trialX_fail M hU₀ hM
  -- a uniform bound on the generator's cost along the outputs of a trial
  obtain ⟨Eg, hEg, hEgR⟩ : ∃ Eg : ℕ, (∀ o, Rnd.Outs (trialX N p M) (some o) →
      (gen N p M o).cost ≤ Eg) ∧ (Eg : ℝ) ≤ C₁ * X ^ k₁ + 1 := by
    refine ⟨⌊C₁ * X ^ k₁⌋₊, fun o ho => ?_, ?_⟩
    · exact Nat.le_floor ((hgen N p M hN hp U₀ hU₀ hM o ho).1)
    · have := Nat.floor_le (show 0 ≤ C₁ * X ^ k₁ by positivity)
      linarith
  obtain ⟨hfail, hcost, houts⟩ := Rnd.lvGen_spec (S N p M) (trialX N p M) (gen N p M) htrial hEg
  have hT : Rnd.ecost (trialX N p M) ≤ Cs * X ^ 420 := by
    rw [hCs, hXdef]; exact trialX_ecost_poly M (by omega) hp hU₀ hM
  have hS' : (S N p M : ℝ) ≤ C₁ * X ^ k₁ := by rw [hXdef]; exact hS N p M hN hp
  refine ⟨fun r => ?_, hfail, ⟨_, fun r => Rnd.lvGen_succ _ _ _ r⟩, fun r d hd => ?_⟩
  · -- the expected cost
    have h1 := hcost r
    have hXk : X ^ k₁ ≤ X ^ (420 + k₁ + k₁) := pow_le_pow_right₀ hX1 (by omega)
    have hX4 : X ^ 420 ≤ X ^ (420 + k₁ + k₁) := pow_le_pow_right₀ hX1 (by omega)
    have hX0 : 1 ≤ X ^ (420 + k₁ + k₁) := one_le_pow₀ hX1
    have hcs : Cs * X ^ 420 ≤ Cs * X ^ (420 + k₁ + k₁) := mul_le_mul_of_nonneg_left hX4 hCs0
    have hc1 : C₁ * X ^ k₁ ≤ C₁ * X ^ (420 + k₁ + k₁) := mul_le_mul_of_nonneg_left hXk hC₁
    calc Rnd.ecost (Rnd.lvGen (S N p M) (trialX N p M) (gen N p M) r)
        ≤ S N p M + 2 * (Rnd.ecost (trialX N p M) + Eg + 1) := h1
      _ ≤ C₁ * X ^ k₁ + 2 * (Cs * X ^ 420 + (C₁ * X ^ k₁ + 1) + 1) := by linarith
      _ ≤ (2 * Cs + 4 * C₁ + 4) * X ^ (420 + k₁ + k₁) := by nlinarith
  · -- the returned descriptions
    obtain ⟨o, ho, rfl⟩ := houts r d hd
    obtain ⟨-, hsz, hex, hcirc⟩ := hgen N p M hN hp U₀ hU₀ hM o ho
    have hXk : X ^ k₁ ≤ X ^ (420 + k₁ + k₁) := pow_le_pow_right₀ hX1 (by omega)
    have hc1 : C₁ * X ^ k₁ ≤ C₁ * X ^ (420 + k₁ + k₁) := mul_le_mul_of_nonneg_left hXk hC₁
    have hX0 : 0 ≤ X ^ (420 + k₁ + k₁) := by positivity
    have hmono : C₁ * X ^ (420 + k₁ + k₁) ≤ (2 * Cs + 4 * C₁ + 4) * X ^ (420 + k₁ + k₁) := by
      nlinarith
    refine ⟨hsz.trans (hc1.trans hmono), fun ω => (hex ω).trans (hc1.trans hmono), o, hcirc, ?_⟩
    exact trialX_sound M hN hp hU₀ hM o ho

/-- Under the hypotheses of `implSpecNP_of_gen`, **Theorem 2.2 for the restarts of the capped executed compiler, with description and
execution bounds in `N` and `p` alone**: as `implSpec_of_gen`, from bounds on the size of the
generator's output and on the controller's cost on it that are polynomial in `N + p` independently of input bit length. -/
theorem implSpecNP_of_gen (S : ∀ N : ℕ, ℕ → InMat N → ℕ)
    (gen : ∀ N : ℕ, ℕ → InMat N → Out N → Cnt (Prg LRule ℕ)) (wc : ℕ → ℕ → ℕ)
    (C₁ : ℝ) (k₁ : ℕ) (hC₁ : 0 ≤ C₁)
    (hS : ∀ N p (M : InMat N), 2 ≤ N → 1 ≤ p →
      (S N p M : ℝ) ≤ C₁ * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k₁)
    (hgen : ∀ N p (M : InMat N), 2 ≤ N → 1 ≤ p →
      ∀ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
      ∀ o : Out N, Rnd.Outs (trialX N p M) (some o) →
        ((gen N p M o).cost : ℝ) ≤ C₁ * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k₁ ∧
        (Prg.size LRule.sem (gen N p M o).val : ℝ) ≤ C₁ * ((N + p + 2 : ℕ) : ℝ) ^ k₁ ∧
        (∀ ω : List Bool, ((Prg.exec LRule.sem (wc N p) (gen N p M o).val ω).cost : ℝ) ≤
          C₁ * ((N + p + 2 : ℕ) : ℝ) ^ k₁) ∧
        Prg.circ LRule.sem (gen N p M o).val =
          (Amp.cAmp (selX N p o)).map (fun v : GWX N p => (Rk.rk v : ℕ))) :
    ImplSpecNP (fun N p M r => Rnd.lvGen (S N p M) (trialX N p M) (gen N p M) r) wc := by
  set Cs : ℝ := 300 * ((cN : ℕ) : ℝ) ^ 350 with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨2 * Cs + 4 * C₁ + 4, Kup (Level.KX.toScheme Level.selectFor_KX), 420 + k₁ + k₁,
    by positivity, Kup_pos _, ?_⟩
  intro N p M hN hp U₀ hU₀ hM
  set X : ℝ := ((N + p + M.size + 2 : ℕ) : ℝ) with hXdef
  have hX1 : (1 : ℝ) ≤ X := by rw [hXdef]; exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
  set Y : ℝ := ((N + p + 2 : ℕ) : ℝ) with hYdef
  have hY1 : (1 : ℝ) ≤ Y := by rw [hYdef]; exact_mod_cast (by omega : 1 ≤ N + p + 2)
  have htrial := trialX_fail M hU₀ hM
  -- a uniform bound on the generator's cost along the outputs of a trial
  obtain ⟨Eg, hEg, hEgR⟩ : ∃ Eg : ℕ, (∀ o, Rnd.Outs (trialX N p M) (some o) →
      (gen N p M o).cost ≤ Eg) ∧ (Eg : ℝ) ≤ C₁ * X ^ k₁ + 1 := by
    refine ⟨⌊C₁ * X ^ k₁⌋₊, fun o ho => ?_, ?_⟩
    · exact Nat.le_floor ((hgen N p M hN hp U₀ hU₀ hM o ho).1)
    · have := Nat.floor_le (show 0 ≤ C₁ * X ^ k₁ by positivity)
      linarith
  obtain ⟨hfail, hcost, houts⟩ := Rnd.lvGen_spec (S N p M) (trialX N p M) (gen N p M) htrial hEg
  have hT : Rnd.ecost (trialX N p M) ≤ Cs * X ^ 420 := by
    rw [hCs, hXdef]; exact trialX_ecost_poly M (by omega) hp hU₀ hM
  have hS' : (S N p M : ℝ) ≤ C₁ * X ^ k₁ := by rw [hXdef]; exact hS N p M hN hp
  refine ⟨fun r => ?_, hfail, ⟨_, fun r => Rnd.lvGen_succ _ _ _ r⟩, fun r d hd => ?_⟩
  · -- the expected cost
    have h1 := hcost r
    have hXk : X ^ k₁ ≤ X ^ (420 + k₁ + k₁) := pow_le_pow_right₀ hX1 (by omega)
    have hX4 : X ^ 420 ≤ X ^ (420 + k₁ + k₁) := pow_le_pow_right₀ hX1 (by omega)
    have hX0 : 1 ≤ X ^ (420 + k₁ + k₁) := one_le_pow₀ hX1
    have hcs : Cs * X ^ 420 ≤ Cs * X ^ (420 + k₁ + k₁) := mul_le_mul_of_nonneg_left hX4 hCs0
    have hc1 : C₁ * X ^ k₁ ≤ C₁ * X ^ (420 + k₁ + k₁) := mul_le_mul_of_nonneg_left hXk hC₁
    calc Rnd.ecost (Rnd.lvGen (S N p M) (trialX N p M) (gen N p M) r)
        ≤ S N p M + 2 * (Rnd.ecost (trialX N p M) + Eg + 1) := h1
      _ ≤ C₁ * X ^ k₁ + 2 * (Cs * X ^ 420 + (C₁ * X ^ k₁ + 1) + 1) := by linarith
      _ ≤ (2 * Cs + 4 * C₁ + 4) * X ^ (420 + k₁ + k₁) := by nlinarith
  · -- the returned descriptions, with bounds in `N + p` alone
    obtain ⟨o, ho, rfl⟩ := houts r d hd
    obtain ⟨-, hsz, hex, hcirc⟩ := hgen N p M hN hp U₀ hU₀ hM o ho
    have hYk : Y ^ k₁ ≤ Y ^ (420 + k₁ + k₁) := pow_le_pow_right₀ hY1 (by omega)
    have hc1 : C₁ * Y ^ k₁ ≤ C₁ * Y ^ (420 + k₁ + k₁) := mul_le_mul_of_nonneg_left hYk hC₁
    have hY0 : 0 ≤ Y ^ (420 + k₁ + k₁) := by positivity
    have hmono : C₁ * Y ^ (420 + k₁ + k₁) ≤ (2 * Cs + 4 * C₁ + 4) * Y ^ (420 + k₁ + k₁) := by
      nlinarith
    refine ⟨hsz.trans (hc1.trans hmono), fun ω => (hex ω).trans (hc1.trans hmono), o, hcirc, ?_⟩
    exact trialX_sound M hN hp hU₀ hM o ho

end X

end Algo

end Graded
