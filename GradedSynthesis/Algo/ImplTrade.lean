import GradedSynthesis.Gen.BatchPoly

/-!
# Proposition E.1 for the implemented compiler at every precision

Proposition E.1 bounds the width of the returned circuit at every precision by selecting the
`P = 2^{k+1}` programs in batches of `2^b = min(P, d²)` programs. The implemented trade-off
compiler runs the trials of the compiler of Theorem 2.2 (the same setup of the residual chain, the
same search, the same coins, at the precision `p`). A successful trial supplies all `P`
programs once for reuse across batches. A failed stage skips any remaining stages and
returns no description.
Only the emitted description changes: it describes the amplified word around the batched
selection `batX N p xs` of the returned programs, whose batches are the selection circuits of
the compiler at the group precision `pG N p` (label width `b`).

* **`ImplTradeSpec alg wc t sel num`**: the statement of Proposition E.1 for one implemented Las
  Vegas procedure `alg` with the selection circuits `sel N p xs` on `t N p` temporaries and the
  numbering `num N p` of the wires of their amplified words: the numbering is injective for all `N,p`. There are
  constants `C`, `Cw` and an exponent `k` such that for all `N ≥ 2`, `p ≥ 1` and every dyadic input `M`
  within `2^{−p−6}` of a unitary `U₀`, the truncation after `r` trials has expected bit cost at
  most `C (N + p + |M| + 2)^k` (setup, failed trials and the emission included), returns nothing
  with probability at most `2^{−r}`, the truncations form one procedure, and every returned
  description has size and controller cost on every record at most `C (N + p + 2)^k` and expands
  to the amplified word of `sel N p xs` numbered by `num N p` for some programs `xs`, which
  satisfies `TradeAt` at that very selection circuit with its `t N p` temporaries: the bounds of
  Appendix E, Eqs. (E15)–(E17) with the constant `Cw` and full-output error at most `2^{−p}` for every unitary
  within `2^{−p−6}` of `M`. The ordinary specification `ImplSpecNP` is unchanged.
* `batchParC`: the batch parameters `(b, J, t, nl)` computed by the setup; `setupT`: the public
  setup of the compiler, the size records at the group precision and the batch parameters;
  `genFT`, **`implT rkI`**: the trade-off compiler.
* `implTradeSpec_of_gen`: the restarts of the capped executed compiler with an emission generator
  satisfy `ImplTradeSpec` for the batched circuit when the setup charge and the generator are
  polynomially bounded and the generator's output expands to the amplified word of the batched
  selection of the trial's output (`tradeAt_batX_of_soundAt`).
* **`implT_spec`**: the implemented trade-off compiler `implT rkIX` satisfies `ImplTradeSpec` with
  the batched selection `batX`, its temporaries `tBat`, the numbering `numBat` and the controller
  charge `wcT`, under the input hypotheses of `ImplTradeSpec` above.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Algo

namespace X

open Exec Round Depth Prog Upper Gen Level.Pub

/-! ### The specification -/

/-- **Proposition E.1 for an implemented procedure** `alg` with the selection circuits `sel` on
`t` temporaries and the numbering `num` of the wires of their amplified words, its controller
charging `wc N p` for ordinary emissions. Corrections use the counted rule followed by `emit 0`. -/
def ImplTradeSpec (alg : ImplAlg) (wc : ℕ → ℕ → ℕ) (t : ℕ → ℕ → ℕ)
    (sel : ∀ N p : ℕ, Out N → Circ (SelW Level.KX N p ⊕ Fin (t N p)))
    (num : ∀ N p : ℕ, Amp.GW (Fin (qOf N)) (wN Level.KX N) (kOf p) (t N p) → ℕ) : Prop :=
  (∀ N p, Function.Injective (num N p)) ∧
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
        ∃ xs : Out N, Prg.circ LRule.sem d = (Amp.cAmp (sel N p xs)).map (num N p) ∧
          TradeAt Level.KX Cw p M.val U₀ xs (t N p) (sel N p xs)

/-- **Proposition E.1 for the restarts of the capped executed compiler with an emission
generator of the batched circuit**, from polynomial bounds on the setup charge, on the generator
and on its output, and from the expansion of its output. -/
theorem implTradeSpec_of_gen (S : ∀ N : ℕ, ℕ → InMat N → ℕ)
    (gen : ∀ N : ℕ, ℕ → InMat N → Out N → Cnt (Prg LRule ℕ)) (wc : ℕ → ℕ → ℕ)
    (C₁ : ℝ) (k₁ : ℕ) (hC₁ : 0 ≤ C₁)
    (hS : ∀ N p (M : InMat N), 2 ≤ N → 1 ≤ p →
      (S N p M : ℝ) ≤ C₁ * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k₁)
    (hgen : ∀ N p (M : InMat N), 2 ≤ N → 1 ≤ p → ∀ o : Out N,
        ((gen N p M o).cost : ℝ) ≤ C₁ * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k₁ ∧
        (Prg.size LRule.sem (gen N p M o).val : ℝ) ≤ C₁ * ((N + p + 2 : ℕ) : ℝ) ^ k₁ ∧
        (∀ ω : List Bool, ((Prg.exec LRule.sem (wc N p) (gen N p M o).val ω).cost : ℝ) ≤
          C₁ * ((N + p + 2 : ℕ) : ℝ) ^ k₁) ∧
        Prg.circ LRule.sem (gen N p M o).val =
          (Amp.cAmp (batX N p o)).map (Gen.BatchD.numBat N p)) :
    ImplTradeSpec (fun N p M r => Rnd.lvGen (S N p M) (trialX N p M) (gen N p M) r) wc tBat
      batX Gen.BatchD.numBat := by
  set Cs : ℝ := 300 * ((cN : ℕ) : ℝ) ^ 350 with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨Gen.BatchD.numBat_injective, 2 * Cs + 4 * C₁ + 4,
    Kup (Level.KX.toScheme Level.selectFor_KX), 420 + k₁ + k₁, by positivity, Kup_pos _, ?_⟩
  intro N p M hN hp U₀ hU₀ hM
  set X : ℝ := ((N + p + M.size + 2 : ℕ) : ℝ) with hXdef
  have hX1 : (1 : ℝ) ≤ X := by rw [hXdef]; exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
  set Y : ℝ := ((N + p + 2 : ℕ) : ℝ) with hYdef
  have hY1 : (1 : ℝ) ≤ Y := by rw [hYdef]; exact_mod_cast (by omega : 1 ≤ N + p + 2)
  have htrial := trialX_fail M hU₀ hM
  -- a uniform bound on the generator's cost along the outputs of a trial
  obtain ⟨Eg, hEg, hEgR⟩ : ∃ Eg : ℕ, (∀ o, Rnd.Outs (trialX N p M) (some o) →
      (gen N p M o).cost ≤ Eg) ∧ (Eg : ℝ) ≤ C₁ * X ^ k₁ + 1 := by
    refine ⟨⌊C₁ * X ^ k₁⌋₊, fun o _ => ?_, ?_⟩
    · exact Nat.le_floor ((hgen N p M hN hp o).1)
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
  · -- the returned descriptions: bounds in `N + p` alone, the batched circuit
    obtain ⟨o, ho, rfl⟩ := houts r d hd
    obtain ⟨-, hsz, hex, hcirc⟩ := hgen N p M hN hp o
    have hYk : Y ^ k₁ ≤ Y ^ (420 + k₁ + k₁) := pow_le_pow_right₀ hY1 (by omega)
    have hc1 : C₁ * Y ^ k₁ ≤ C₁ * Y ^ (420 + k₁ + k₁) := mul_le_mul_of_nonneg_left hYk hC₁
    have hY0 : 0 ≤ Y ^ (420 + k₁ + k₁) := by positivity
    have hmono : C₁ * Y ^ (420 + k₁ + k₁) ≤ (2 * Cs + 4 * C₁ + 4) * Y ^ (420 + k₁ + k₁) := by
      nlinarith
    refine ⟨hsz.trans (hc1.trans hmono), fun ω => (hex ω).trans (hc1.trans hmono), o, hcirc, ?_⟩
    exact tradeAt_batX_of_soundAt hN hp (trialX_sound M hN hp hU₀ hM o ho)

/-! ### The implemented trade-off compiler -/

/-- **The batch parameters** `(b, J, t, nl)` computed from `k = kOf p`, `q = qOf N`, the width
`w` of the work register and the number `t₀` of temporaries of a batch: the batch width
`b = min(k + 1, 2 q)`, the depth `J = k + 1 − b`, the temporaries `t = 2 J + t₀` and the number
`nl = 2 + b + q + w + t₀` of the wires of a batch. -/
def batchParC (k q w t₀ : ℕ) : Cnt (ℕ × ℕ × ℕ × ℕ) := do
  let k₁ ← addN k 1
  let q₂ ← addN q q
  let c ← ltC k₁ q₂
  let b ← if c then pure k₁ else pure q₂
  let J ← subC k₁ b
  let J₂ ← addN J J
  let t ← addN J₂ t₀
  let x ← addN q w
  let y ← addN b x
  let z ← addN 2 y
  let nl ← addN z t₀
  pure (b, J, t, nl)

/-- The batch parameters computed from `k`, `q`, `w`, `t₀`. -/
lemma batchParC_val' (k q w t₀ : ℕ) :
    (batchParC k q w t₀).val = (min (k + 1) (q + q), k + 1 - min (k + 1) (q + q),
      2 * (k + 1 - min (k + 1) (q + q)) + t₀, 2 + min (k + 1) (q + q) + (q + w) + t₀) := by
  by_cases h : k + 1 < q + q
  · have hm : min (k + 1) (q + q) = k + 1 := by omega
    rw [hm]
    simp only [batchParC, val_bind, addN_val, ltC_val, subC_val, h, decide_true, if_true,
      val_pure, Prod.mk.injEq, true_and]
    omega
  · have hm : min (k + 1) (q + q) = q + q := by omega
    rw [hm]
    simp only [batchParC, val_bind, addN_val, ltC_val, subC_val, h, decide_false,
      Bool.false_eq_true, if_false, val_pure, Prod.mk.injEq, true_and]
    omega

/-- **The setup computes the batch parameters.** -/
lemma batchParC_val (N p : ℕ) :
    (batchParC (kOf p) (qOf N) (wN Level.KX N) (t0X N (Batch.bOf N p))).val =
      (Batch.bOf N p, jOf N p, tBat N p, Gen.BatchD.nlX N p) := by
  have hm : min (kOf p + 1) (qOf N + qOf N) = Batch.bOf N p := by
    unfold Batch.bOf
    congr 1
    omega
  rw [batchParC_val', hm, tBat_eq]
  rfl

/-- Computing the batch parameters takes ten charged operations on numbers below `2^Z`. -/
lemma batchParC_cost_le {Z k q w t₀ : ℕ} (hZ : 2 * k + 4 * q + w + 4 * t₀ + 8 < 2 ^ Z) :
    (batchParC k q w t₀).cost ≤ 10 * cB Z := by
  have lt : ∀ x, x ≤ 2 * k + 4 * q + w + 4 * t₀ + 8 → x < 2 ^ Z := fun x hx => by omega
  have hb : ∀ b, b ≤ k + 1 → b ≤ q + q → Exec.cN (k + 1) b ≤ cB Z ∧
      Exec.cN (k + 1 - b) (k + 1 - b) ≤ cB Z ∧
      Exec.cN (k + 1 - b + (k + 1 - b)) t₀ ≤ cB Z ∧ Exec.cN b (q + w) ≤ cB Z ∧
      Exec.cN 2 (b + (q + w)) ≤ cB Z ∧ Exec.cN (2 + (b + (q + w))) t₀ ≤ cB Z := fun b h1 h2 =>
    ⟨cN_le_cB (lt _ (by omega)) (lt _ (by omega)), cN_le_cB (lt _ (by omega)) (lt _ (by omega)),
      cN_le_cB (lt _ (by omega)) (lt _ (by omega)), cN_le_cB (lt _ (by omega)) (lt _ (by omega)),
      cN_le_cB (lt _ (by omega)) (lt _ (by omega)), cN_le_cB (lt _ (by omega)) (lt _ (by omega))⟩
  have c1 := cN_le_cB (lt k (by omega)) (lt 1 (by omega))
  have c2 := cN_le_cB (lt q (by omega)) (lt q (by omega))
  have c3 := cN_le_cB (lt (k + 1) (by omega)) (lt (q + q) (by omega))
  have c4 := cN_le_cB (lt q (by omega)) (lt w (by omega))
  by_cases h : k + 1 < q + q
  · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hb (k + 1) le_rfl (by omega)
    simp only [batchParC, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, subC_cost,
      subC_val, h, decide_true, if_true, cost_pure, val_pure]
    omega
  · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hb (q + q) (by omega) le_rfl
    simp only [batchParC, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, subC_cost,
      subC_val, h, decide_false, Bool.false_eq_true, if_false, cost_pure, val_pure]
    omega

/-- **The public setup charge of the trade-off compiler**: the setup of the compiler at the
precision `p` (initial target and scale, cap, plan, leaf parameters, size records), the size
records at the group precision `pG N p` (the label width of the batches) and the batch
parameters. -/
noncomputable def setupT (N p : ℕ) (M : InMat N) : ℕ :=
  setupX N p M + (sizesXC N (Gen.BatchD.pG N p)).cost +
    (batchParC (kOf p) (qOf N) (wN Level.KX N) (t0X N (Batch.bOf N p))).cost

/-- The setup charge of the trade-off compiler is polynomial in `N + p + |M|`. -/
theorem setupT_poly : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ N p (M : InMat N), 2 ≤ N → 1 ≤ p →
    (setupT N p M : ℝ) ≤ C * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k := by
  obtain ⟨C₀, k₀, hC₀, h₀⟩ := setupX_poly
  have hP : PolyNP fun N p => (sizesXC N (Gen.BatchD.pG N p)).cost +
      10 * cB (Gen.BatchD.ZT N p) :=
    PolyNP.add (Gen.BatchD.PolyNP.comp_pG sizesX_poly)
      (PolyNP.smul 10 (PolyNP.cB Gen.BatchD.poly_ZT))
  obtain ⟨C₁, k₁, hC₁, h₁⟩ := hP.real
  refine ⟨C₀ + C₁, k₀ + k₁, by positivity, fun N p M hN hp => ?_⟩
  set X : ℝ := ((N + p + M.size + 2 : ℕ) : ℝ) with hX
  have hX1 : (1 : ℝ) ≤ X := by rw [hX]; exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
  have hbp : (batchParC (kOf p) (qOf N) (wN Level.KX N) (t0X N (Batch.bOf N p))).cost ≤
      10 * cB (Gen.BatchD.ZT N p) := by
    obtain ⟨-, -, -, h4⟩ := Gen.BatchD.ZT_facts N p
    have ht := tBat_eq N p
    apply batchParC_cost_le
    have h5 := Gen.BatchD.ZT_facts N p
    obtain ⟨-, h6, h7, -⟩ := h5
    unfold Gen.BatchD.nlX at h6 h7
    omega
  have a1 := h₀ N p M hN hp
  have a2 := h₁ N p M.size hN hp
  have e1 : X ^ k₀ ≤ X ^ (k₀ + k₁) := pow_le_pow_right₀ hX1 (by omega)
  have e2 : X ^ k₁ ≤ X ^ (k₀ + k₁) := pow_le_pow_right₀ hX1 (by omega)
  have hS : (setupT N p M : ℝ) ≤ (setupX N p M : ℝ) +
      (((sizesXC N (Gen.BatchD.pG N p)).cost + 10 * cB (Gen.BatchD.ZT N p) : ℕ) : ℝ) := by
    unfold setupT
    push_cast
    have : ((batchParC (kOf p) (qOf N) (wN Level.KX N) (t0X N (Batch.bOf N p))).cost : ℝ) ≤
        ((10 * cB (Gen.BatchD.ZT N p) : ℕ) : ℝ) := by exact_mod_cast hbp
    push_cast at this
    linarith
  rw [← hX] at a1 a2
  nlinarith [mul_le_mul_of_nonneg_left e1 hC₀, mul_le_mul_of_nonneg_left e2 hC₁]

/-- **The emission of the description of the batched circuit** from the returned programs,
with the readers of the public data and the rank families `rkI N`. -/
noncomputable def genFT (rkI : ℕ → ℕ → ℕ → ℕ → ℕ → Gen.InvG.IRk) (N p : ℕ) (_M : InMat N)
    (o : Out N) : Cnt (Prg LRule ℕ) :=
  Gen.BatchD.genT (Gen.GX.RX N) (rkI N) (Gen.GX.plIX N) N p o

/-- **The implemented trade-off compiler**: the public setup, then the trials of the compiler
with restarts, then the emission of the description of the batched circuit, with at most `r`
trials. -/
noncomputable def implT (rkI : ℕ → ℕ → ℕ → ℕ → ℕ → Gen.InvG.IRk) : ImplAlg :=
  fun N p M r => Rnd.lvGen (setupT N p M) (trialX N p M) (genFT rkI N p M) r

/-- **Proposition E.1 for the implemented trade-off compiler**, from counted rank families with
the hypotheses `InvHyp` at every precision and polynomial per-label bounds. -/
theorem implT_spec_of (rkI : ℕ → ℕ → ℕ → ℕ → ℕ → Gen.InvG.IRk)
    {cR cr QAi Qni QSi : ℕ → ℕ → ℕ}
    (hInv : ∀ N p, 2 ≤ N → 1 ≤ p →
      Gen.GX.InvHyp N p (rkI N) (cR N p) (cr N p) (QAi N p) (Qni N p) (QSi N p))
    (hA : PolyNP QAi) (hn : PolyNP Qni) (hS : PolyNP QSi) (hr : PolyNP cr) :
    ImplTradeSpec (implT rkI) Gen.BatchD.wcT tBat batX Gen.BatchD.numBat := by
  obtain ⟨C₀', k₀, hC₀, h₀⟩ := setupT_poly
  obtain ⟨Ce, ke, hCe, he⟩ := (Gen.BatchD.ECT_poly hA hn hS hr).real
  obtain ⟨Cs, ks, hCs, hs⟩ := (Gen.BatchD.EST_poly hS).real
  obtain ⟨Cw, kw, hCw, hw⟩ := (Gen.BatchD.EWT_poly hS Gen.BatchD.poly_wcT).real
  set C₁ : ℝ := C₀' + Ce + Cs + Cw with hC₁
  set k₁ : ℕ := k₀ + ke + ks + kw with hk₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have up : ∀ {C : ℝ} {k : ℕ} {X : ℝ}, 1 ≤ X → 0 ≤ C → C ≤ C₁ → k ≤ k₁ →
      C * X ^ k ≤ C₁ * X ^ k₁ := fun hX hC hCC hk =>
    mul_le_mul hCC (pow_le_pow_right₀ hX hk) (by positivity) hC₁0
  refine implTradeSpec_of_gen setupT (genFT rkI) Gen.BatchD.wcT C₁ k₁ hC₁0
    (fun N p M hN hp => ?_) (fun N p M hN hp o => ?_)
  · have hX1 : (1 : ℝ) ≤ ((N + p + M.size + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
    exact (h₀ N p M hN hp).trans (up hX1 hC₀ (by rw [hC₁]; linarith) (by omega))
  · have hX1 : (1 : ℝ) ≤ ((N + p + M.size + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
    have hY1 : (1 : ℝ) ≤ ((N + p + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N + p + 2)
    have H := hInv N (Gen.BatchD.pG N p) hN (Gen.BatchD.one_le_pG N p)
    refine ⟨?_, ?_, fun ω => ?_, ?_⟩
    · have h1 : ((genFT rkI N p M o).cost : ℝ) ≤
          (Gen.BatchD.ECT N p (QAi N (Gen.BatchD.pG N p)) (Qni N (Gen.BatchD.pG N p))
            (QSi N (Gen.BatchD.pG N p)) (cr N (Gen.BatchD.pG N p)) : ℝ) := by
        exact_mod_cast Gen.BatchD.genT_cost_X N p o H
      exact h1.trans ((he N p M.size hN hp).trans
        (up hX1 hCe (by rw [hC₁]; linarith) (by omega)))
    · have h1 : (Prg.size LRule.sem (genFT rkI N p M o).val : ℝ) ≤
          (Gen.BatchD.EST N p (QSi N (Gen.BatchD.pG N p)) : ℝ) := by
        exact_mod_cast Gen.BatchD.genT_size_X N p o H
      have h2 := hs N p 0 hN hp
      simp only [Nat.add_zero] at h2
      exact h1.trans (h2.trans (up hY1 hCs (by rw [hC₁]; linarith) (by omega)))
    · have h3 : ((Prg.exec LRule.sem (Gen.BatchD.wcT N p) (genFT rkI N p M o).val ω).cost :
          ℝ) ≤ (Gen.BatchD.EWT (Gen.BatchD.wcT N p) N p (QSi N (Gen.BatchD.pG N p)) : ℝ) := by
        exact_mod_cast Gen.BatchD.genT_exec_X (Gen.BatchD.wcT N p) N p o H ω
      have h4 := hw N p 0 hN hp
      simp only [Nat.add_zero] at h4
      exact h3.trans (h4.trans (up hY1 hCw (by rw [hC₁]; linarith) (by omega)))
    · exact Gen.BatchD.genT_val N p o (Gen.GX.RX_OK N) H.ok (Gen.GX.plIX_OK N)

/-- **Proposition E.1 for the implemented compiler at every precision**: the implemented
trade-off compiler `implT rkIX` with the controller charge `wcT` satisfies `ImplTradeSpec` with
the batched selection circuits `batX`, their temporaries `tBat` and the injective numbering
`numBat`. -/
theorem implT_spec : ImplTradeSpec (implT rkIX) Gen.BatchD.wcT tBat batX Gen.BatchD.numBat :=
  implT_spec_of rkIX invHyp_X poly_QAiX poly_QniX poly_QSiX poly_crX

end X

end Algo

end Graded
