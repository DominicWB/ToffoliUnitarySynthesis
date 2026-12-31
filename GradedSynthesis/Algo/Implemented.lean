import GradedSynthesis.Gen.GenXFinD
import GradedSynthesis.Gen.GridC
import GradedSynthesis.Gen.InvSzC
import GradedSynthesis.Gen.RootSzC
import GradedSynthesis.Algo.ImplSpec

/-!
# The implemented compiler of Theorem 2.2

The implemented compiler is one uniform procedure on the input `N, p, M` and fair bits:

1. **the public setup** (`setupX`, charged once): the initial target and its scale (`setupXC`),
   the cap of the search loops (`capXC`), the public data of the plan (`Plan.planSetupC`), the
   leaf parameters `(bexp l, gridExp l, KL l)` (`Plan.leafParC`) and the size records of the
   calls of the emitted description (`sizesXC`: the root's `Root.SelN.of` and the invocations'
   `InvG.ISz.of` at every height and inner label width, `sizesXC_val`);
2. **trials** (`trialX`): the executed compiler with the cap, returning the program
   descriptions of all stages or nothing;
3. **restarts** with fresh coins after a failed trial (`Rnd.lvGen`);
4. **the emission** of the returned circuit's description (`genF`: `Gen.GX.genX` with the
   readers of the public data and the counted rank families), whose expansion is the amplified
   selection circuit of the returned programs.

`implX rkI` is this procedure for counted rank families `rkI` of the invocations; the controller
charges `wcX N p = 4 (ZF + 1)` for ordinary emissions on wire indices of `ZF` bits.
A feed uses the counted correction rule followed by `emit 0`.
**`implX_spec_of`** states that `implX rkI` satisfies `ImplSpec` of Theorem 2.2
when the rank families compute the ranks with polynomial per-call costs and the per-label bounds
of the invocations' descriptions are polynomial (`InvHyp`). **`implX_specNP_of`**: under the same
hypotheses it satisfies `ImplSpecNP`: the size of every returned description and the cost of the
controller on every record are bounded polynomially in `N + p` alone, since the bounds `ESX` and
`EWX` of the emitted description depend on `N` and `p` only.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Algo

namespace X

open Exec Round Depth Prog Upper Gen Level.Pub

/-- **The grid exponent computed by the setup** (`Gen.Plan.leafParC`). -/
def gEX (N : ℕ) : ℕ := (Gen.Plan.leafParC (lN N)).val.2.1

lemma gEX_eq (N : ℕ) : gEX N = gridExp (lN N) := by
  simp only [gEX, Gen.Plan.leafParC_val]

/-- **The size records of the calls**, computed by the setup from the public data: the root's
(`Gen.Root.selNC`) and those of the invocations at every height `h + 1 ≤ k + 1` and every inner
label width `Li ≤ l + 1` (`Gen.IL.iszC`). -/
noncomputable def sizesXC (N p : ℕ) : Cnt (Gen.Root.SelN × List (List Gen.InvG.ISz)) := do
  let S ← Gen.Root.selNC (Gen.GX.pubX N) (gEX N) (lN N) (kOf p)
  let T ← mapC (fun h => mapC (fun Li => Gen.IL.iszC (Gen.GX.pubX N) (gEX N) (lN N) h
    (Gen.GX.LrX p) (Gen.GX.LcX p) Li) (List.range (lN N + 2))) (List.range (kk (lN N) + 1))
  pure (S, T)

/-- **The setup computes the size records of the emitted description**: the root's record
`SelX N p` and the records `ISz.of` of the invocations. -/
theorem sizesXC_val (N p : ℕ) :
    (sizesXC N p).val = (Gen.GX.SelX N p, (List.range (kk (lN N) + 1)).map fun h =>
      (List.range (lN N + 2)).map fun Li => Gen.InvG.ISz.of (plan (lN N)) h (Gen.GX.LrX p)
        (Gen.GX.LcX p) Li (Level.ScX (plan (lN N)) h (Gen.GX.LrX p) (Gen.GX.LcX p)
          (Level.Lch (plan (lN N)) h Li))) := by
  have hl : 4095 ≤ lN N := hlN N
  simp only [sizesXC, val_bind, val_pure, mapC_val, gEX_eq, Gen.GX.pubX,
    Gen.IL.iszC_val hl, Gen.Root.selNC_val hl]
  refine Prod.ext ?_ rfl
  show Gen.Root.SelN.of (lN N) (kOf p) = Gen.Root.SelN.of (qOf N) (kOf p)
  simp only [lN, Fintype.card_fin]

/-- The size bound of the counted size record of one invocation. -/
noncomputable def iszB (N p : ℕ) : ℕ :=
  (kk (lN N) + 1) * (7 * Gen.Plan.cAt (lN N) (Gen.GX.ZF N p) +
      (110 * kk (lN N) + 150) * Gen.Plan.U (lN N) (Gen.GX.ZF N p)) +
    (3 * Gen.Plan.cAt (lN N) (Gen.GX.ZF N p) + 60 * Gen.Plan.U (lN N) (Gen.GX.ZF N p))

/-- The charge bound of the size records. -/
noncomputable def sizesXB (N p : ℕ) : ℕ :=
  ((lN N + 1) * (7 * Gen.Plan.cAt (lN N) (Gen.GX.ZF N p) +
      (110 * lN N + 150) * Gen.Plan.U (lN N) (Gen.GX.ZF N p)) +
    (3 * Gen.Plan.cAt (lN N) (Gen.GX.ZF N p) + 60 * Gen.Plan.U (lN N) (Gen.GX.ZF N p))) +
  (kk (lN N) + 1) * ((lN N + 2) * (iszB N p + 1) + 1)

lemma size_CWroot_le : Nat.size CWroot ≤ Gen.Crude.C₀ :=
  (Nat.size_le.2 Nat.lt_two_pow_self).trans Gen.Crude.CWroot_le_C₀

/-- **The charge of the size records.** -/
theorem sizesXC_cost_le (N p : ℕ) : (sizesXC N p).cost ≤ sizesXB N p := by
  have hl : 4095 ≤ lN N := hlN N
  have hs := size_CWroot_le
  have hL : Gen.GX.LrX p + Gen.GX.LcX p = kOf p + 1 := by
    unfold Gen.GX.LrX Gen.GX.LcX; omega
  simp only [sizesXC, cost_bind, cost_pure, gEX_eq]
  have h1 : (Gen.Root.selNC (Gen.GX.pubX N) (gridExp (lN N)) (lN N) (kOf p)).cost ≤
      (lN N + 1) * (7 * Gen.Plan.cAt (lN N) (Gen.GX.ZF N p) +
        (110 * lN N + 150) * Gen.Plan.U (lN N) (Gen.GX.ZF N p)) +
      (3 * Gen.Plan.cAt (lN N) (Gen.GX.ZF N p) + 60 * Gen.Plan.U (lN N) (Gen.GX.ZF N p)) :=
    Gen.Root.selNC_cost_le (Z := Gen.GX.ZF N p) hl (kOf p)
      ⟨Gen.GX.Zpl_le_ZF N p, by unfold Gen.IL.zIW Gen.GX.ZF Gen.Crude.ZX; omega⟩
  have hI : ∀ h ∈ List.range (kk (lN N) + 1), ∀ Li ∈ List.range (lN N + 2),
      (Gen.IL.iszC (Gen.GX.pubX N) (gridExp (lN N)) (lN N) h (Gen.GX.LrX p) (Gen.GX.LcX p)
        Li).cost ≤ iszB N p := by
    intro h hh Li hLi
    rw [List.mem_range] at hh hLi
    have H := Gen.IL.iszC_cost_le hl (Gen.GX.Zpl_le_ZF N p) (h := h) (by omega)
      (Gen.GX.LrX p) (Gen.GX.LcX p) Li
      (by unfold Gen.IL.zIW Gen.GX.ZF Gen.Crude.ZX; omega)
    refine H.trans ?_
    unfold iszB
    have a1 : 110 * h + 150 ≤ 110 * kk (lN N) + 150 := by omega
    have a2 : (110 * h + 150) * Gen.Plan.U (lN N) (Gen.GX.ZF N p) ≤
        (110 * kk (lN N) + 150) * Gen.Plan.U (lN N) (Gen.GX.ZF N p) :=
      Nat.mul_le_mul_right _ a1
    have a3 : (h + 1) * (7 * Gen.Plan.cAt (lN N) (Gen.GX.ZF N p) +
        (110 * h + 150) * Gen.Plan.U (lN N) (Gen.GX.ZF N p)) ≤
        (kk (lN N) + 1) * (7 * Gen.Plan.cAt (lN N) (Gen.GX.ZF N p) +
        (110 * kk (lN N) + 150) * Gen.Plan.U (lN N) (Gen.GX.ZF N p)) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact Nat.add_le_add_right a3 _
  have h2 : (mapC (fun h => mapC (fun Li => Gen.IL.iszC (Gen.GX.pubX N) (gridExp (lN N)) (lN N)
      h (Gen.GX.LrX p) (Gen.GX.LcX p) Li) (List.range (lN N + 2)))
        (List.range (kk (lN N) + 1))).cost ≤
      (kk (lN N) + 1) * ((lN N + 2) * (iszB N p + 1) + 1) := by
    have := mapC_cost_le _ (List.range (kk (lN N) + 1)) (B := (lN N + 2) * (iszB N p + 1))
      (fun h hh => (mapC_cost_le _ (List.range (lN N + 2)) (B := iszB N p)
        (fun Li hLi => hI h hh Li hLi)).trans (le_of_eq (by rw [List.length_range])))
    rwa [List.length_range] at this
  unfold sizesXB
  omega

/-- The charge of the size records is polynomial. -/
lemma sizesX_poly : PolyNP fun N p => (sizesXC N p).cost := by
  refine PolyNP.mono (g := sizesXB) ?_ fun N p _ _ => sizesXC_cost_le N p
  have := Gen.GX.poly_l
  have := Gen.GX.poly_kk
  have := Gen.GX.poly_Z
  have := Gen.GX.poly_cBZ
  have := Gen.GX.poly_cAt
  unfold sizesXB iszB Gen.Plan.U
  poly

/-- **The public setup charge**: the initial target and its scale, the cap of the search loops,
the public data of the plan, the leaf parameters and the size records of the calls, each computed
once. -/
noncomputable def setupX (N p : ℕ) (M : InMat N) : ℕ :=
  (setupXC N p M).cost + (capXC N p).cost +
    ((Gen.Plan.planSetupC (lN N)).cost + (Gen.Plan.leafParC (lN N)).cost + (sizesXC N p).cost)

/-- The charge of the leaf parameters is polynomial. -/
lemma leafPar_poly : PolyNP fun N _ => (Gen.Plan.leafParC (lN N)).cost := by
  have a1 : PolyNP fun N _ => cB (16 * (lN N + 16)) :=
    PolyNP.cB (PolyNP.smul 16 (PolyNP.add PolyNP.lN (PolyNP.const 16)))
  have a2 : PolyNP fun N _ => cB (6 * lN N + 64 + 2) :=
    PolyNP.cB (PolyNP.add (PolyNP.add (PolyNP.smul 6 PolyNP.lN) (PolyNP.const 64))
      (PolyNP.const 2))
  refine PolyNP.mono (g := fun N _ => 21 * ((((lN N + 1) ^ 5 + 16 * (lN N + 16)) *
      cB (16 * (lN N + 16)))) + 80 * ((6 * lN N + 64 + 2) * ((6 * lN N + 64 + 2) *
      cB (6 * lN N + 64 + 2)))) ?_ fun N _ _ _ => ?_
  · have := Gen.GX.poly_l
    poly
  · have h := Gen.Plan.leafParC_cost_le (hlN N) (le_refl (16 * (lN N + 16)))
    unfold Gen.Plan.U Algo.X.vS Algo.X.wS Algo.X.cS Algo.X.zS at h
    exact h

/-- **The emission of the description of the returned circuit** from the returned programs,
with the readers of the public data and the rank families `rkI N`. -/
noncomputable def genF (rkI : ℕ → ℕ → ℕ → ℕ → ℕ → Gen.InvG.IRk) (N p : ℕ) (_M : InMat N)
    (o : Out N) : Cnt (Prg LRule ℕ) :=
  Gen.GX.genX (Gen.GX.RX N) (rkI N) (Gen.GX.plIX N) N p o

/-- Each ordinary emission costs four words of `ZF` bits. The counted rule computes
feed corrections and `emit 0` dispatches them at zero additional charge. -/
noncomputable def wcX (N p : ℕ) : ℕ := 4 * (Gen.GX.ZF N p + 1)

/-- **The implemented compiler**: the public setup, then trials with restarts, then the
emission of the description, with at most `r` trials. -/
noncomputable def implX (rkI : ℕ → ℕ → ℕ → ℕ → ℕ → Gen.InvG.IRk) : ImplAlg :=
  fun N p M r => Rnd.lvGen (setupX N p M) (trialX N p M) (genF rkI N p M) r

/-- The setup charge is polynomial in `N + p + |M|`. -/
theorem setupX_poly : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ N p (M : InMat N), 2 ≤ N → 1 ≤ p →
    (setupX N p M : ℝ) ≤ C * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k := by
  have hP0 : PolyNP fun N _ => (Gen.Plan.planSetupC (lN N)).cost := by
    refine PolyNP.mono (PolyNP.mul (PolyNP.const ((2 ^ 20 * (sc.q + sharpK + 2)) ^
      Gen.Plan.kP sc.q)) (PolyNP.pow PolyNP.two_pow_lN (Gen.Plan.kP sc.q))) fun N _ _ _ => ?_
    exact Gen.Plan.planSetupC_cost_le (hlN N)
  have hP : PolyNP fun N p =>
      (Gen.Plan.planSetupC (lN N)).cost + (Gen.Plan.leafParC (lN N)).cost + (sizesXC N p).cost :=
    PolyNP.add (PolyNP.add hP0 leafPar_poly) sizesX_poly
  obtain ⟨C₂, k₂, hC₂, h₂⟩ := hP.real
  refine ⟨(cN : ℝ) ^ 160 + (cN : ℝ) ^ 100 + C₂, 192 + 120 + k₂,
    add_nonneg (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _))
      hC₂, fun N p M hN hp => ?_⟩
  set X : ℝ := ((N + p + M.size + 2 : ℕ) : ℝ) with hX
  have hX1 : (1 : ℝ) ≤ X := by rw [hX]; exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
  have a1 : ((setupXC N p M).cost : ℝ) ≤ (cN : ℝ) ^ 160 * X ^ 192 := by
    have h := setupXC_cost_le_poly N p M (by omega)
    have h2 : ((setupXC N p M).cost : ℝ) ≤ ((cN ^ 160 * (N + p + M.size + 2) ^ 192 : ℕ) : ℝ) :=
      Nat.cast_le.2 h
    rw [hX]
    refine h2.trans (le_of_eq ?_)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have a2 : ((capXC N p).cost : ℝ) ≤ (cN : ℝ) ^ 100 * X ^ 120 := by
    have h := capXC_cost_le_poly N p (by omega)
    have h' : ((capXC N p).cost : ℝ) ≤ (cN : ℝ) ^ 100 * ((N + p + 2 : ℕ) : ℝ) ^ 120 := by
      have h2 : ((capXC N p).cost : ℝ) ≤ ((cN ^ 100 * (N + p + 2) ^ 120 : ℕ) : ℝ) := Nat.cast_le.2 h
      refine h2.trans (le_of_eq ?_)
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    refine h'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 120)
      (pow_nonneg (Nat.cast_nonneg _) _))
    rw [hX]; exact_mod_cast (by omega : N + p + 2 ≤ N + p + M.size + 2)
  have a3 := h₂ N p M.size hN hp
  have e1 : X ^ 192 ≤ X ^ (192 + 120 + k₂) :=
    pow_le_pow_right₀ hX1 (Nat.le_add_right_of_le (Nat.le_add_right 192 120))
  have e2 : X ^ 120 ≤ X ^ (192 + 120 + k₂) :=
    pow_le_pow_right₀ hX1 (Nat.le_add_right_of_le (Nat.le_add_left 120 192))
  have e3 : X ^ k₂ ≤ X ^ (192 + 120 + k₂) := pow_le_pow_right₀ hX1 (Nat.le_add_left k₂ _)
  have c1 : (0 : ℝ) ≤ (cN : ℝ) ^ 160 := pow_nonneg (Nat.cast_nonneg _) _
  have c2 : (0 : ℝ) ≤ (cN : ℝ) ^ 100 := pow_nonneg (Nat.cast_nonneg _) _
  have hS : (setupX N p M : ℝ) = ((setupXC N p M).cost : ℝ) + ((capXC N p).cost : ℝ) +
      (((Gen.Plan.planSetupC (lN N)).cost + (Gen.Plan.leafParC (lN N)).cost +
        (sizesXC N p).cost : ℕ) : ℝ) := by
    unfold setupX; push_cast; ring
  rw [hS]
  nlinarith [mul_le_mul_of_nonneg_left e1 c1, mul_le_mul_of_nonneg_left e2 c2,
    mul_le_mul_of_nonneg_left e3 hC₂]

/-- The charge per ordinary emission excluding feed corrections is polynomial. -/
lemma wcX_poly : PolyNP wcX := by
  unfold wcX
  exact PolyNP.smul 4 (PolyNP.add Gen.GX.ZF_poly (PolyNP.const 1))

/-- **Theorem 2.2 for the implemented compiler**, from counted rank families computing the
ranks of the invocations with polynomial per-call costs and polynomial per-label bounds of the
invocations' descriptions. -/
theorem implX_spec_of (rkI : ℕ → ℕ → ℕ → ℕ → ℕ → Gen.InvG.IRk)
    {cR cr QAi Qni QSi : ℕ → ℕ → ℕ}
    (hInv : ∀ N p, 2 ≤ N → 1 ≤ p →
      Gen.GX.InvHyp N p (rkI N) (cR N p) (cr N p) (QAi N p) (Qni N p) (QSi N p))
    (hA : PolyNP QAi) (hn : PolyNP Qni) (hS : PolyNP QSi) (hr : PolyNP cr) :
    ImplSpec (implX rkI) wcX := by
  obtain ⟨C₀', k₀, hC₀, h₀⟩ := setupX_poly
  obtain ⟨Ce, ke, hCe, he⟩ := (Gen.GX.ECX_poly hA hn hS hr).real
  obtain ⟨Cs, ks, hCs, hs⟩ := (Gen.GX.ESX_poly hS).real
  obtain ⟨Cw, kw, hCw, hw⟩ := (Gen.GX.EWX_poly hS wcX_poly).real
  set C₁ : ℝ := C₀' + Ce + Cs + Cw with hC₁
  set k₁ : ℕ := k₀ + ke + ks + kw with hk₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have up : ∀ {C : ℝ} {k : ℕ} {X : ℝ}, 1 ≤ X → 0 ≤ C → C ≤ C₁ → k ≤ k₁ →
      C * X ^ k ≤ C₁ * X ^ k₁ := fun hX hC hCC hk =>
    mul_le_mul hCC (pow_le_pow_right₀ hX hk) (by positivity) hC₁0
  refine implSpec_of_gen setupX (genF rkI) wcX C₁ k₁ hC₁0 (fun N p M hN hp => ?_)
    (fun N p M hN hp U₀ hU₀ hM o ho => ?_)
  · have hX1 : (1 : ℝ) ≤ ((N + p + M.size + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
    exact (h₀ N p M hN hp).trans (up hX1 hC₀ (by rw [hC₁]; linarith) (by omega))
  · have hX1 : (1 : ℝ) ≤ ((N + p + M.size + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
    have H := hInv N p hN hp
    refine ⟨?_, ?_, fun ω => ?_, ?_⟩
    · have h1 : ((genF rkI N p M o).cost : ℝ) ≤
          (Gen.GX.ECX N p (QAi N p) (Qni N p) (QSi N p) (cr N p) : ℝ) := by
        exact_mod_cast Gen.GX.genX_cost_le N p o H
      exact h1.trans ((he N p M.size hN hp).trans
        (up hX1 hCe (by rw [hC₁]; linarith) (by omega)))
    · have h1 : (Prg.size LRule.sem (genF rkI N p M o).val : ℝ) ≤
          (Gen.GX.ESX N p (QSi N p) : ℝ) := by
        exact_mod_cast Gen.GX.genX_size_le N p o H
      exact h1.trans ((hs N p M.size hN hp).trans
        (up hX1 hCs (by rw [hC₁]; linarith) (by omega)))
    · have h1 := Prg.exec_cost_le LRule.sem (wcX N p) (genF rkI N p M o).val ω
      have h2 := Gen.GX.genX_work_le (wcX N p) N p o H
      have h3 : ((Prg.exec LRule.sem (wcX N p) (genF rkI N p M o).val ω).cost : ℝ) ≤
          (Gen.GX.EWX (wcX N p) N p (QSi N p) : ℝ) := by
        exact_mod_cast h1.trans h2
      exact h3.trans ((hw N p M.size hN hp).trans
        (up hX1 hCw (by rw [hC₁]; linarith) (by omega)))
    · exact Gen.GX.genX_val N p o (Gen.GX.RX_OK N) H.ok (Gen.GX.plIX_OK N)

/-- **Theorem 2.2 for the implemented compiler, with description and execution bounds in `N` and
`p` alone**: under the hypotheses of `implX_spec_of`, the size of every returned description and
the cost of the controller on every record of outcomes are at most `C (N + p + 2)^k`, for every
input; the expected compilation cost is polynomial in `N + p + |M|`. -/
theorem implX_specNP_of (rkI : ℕ → ℕ → ℕ → ℕ → ℕ → Gen.InvG.IRk)
    {cR cr QAi Qni QSi : ℕ → ℕ → ℕ}
    (hInv : ∀ N p, 2 ≤ N → 1 ≤ p →
      Gen.GX.InvHyp N p (rkI N) (cR N p) (cr N p) (QAi N p) (Qni N p) (QSi N p))
    (hA : PolyNP QAi) (hn : PolyNP Qni) (hS : PolyNP QSi) (hr : PolyNP cr) :
    ImplSpecNP (implX rkI) wcX := by
  obtain ⟨C₀', k₀, hC₀, h₀⟩ := setupX_poly
  obtain ⟨Ce, ke, hCe, he⟩ := (Gen.GX.ECX_poly hA hn hS hr).real
  obtain ⟨Cs, ks, hCs, hs⟩ := (Gen.GX.ESX_poly hS).real
  obtain ⟨Cw, kw, hCw, hw⟩ := (Gen.GX.EWX_poly hS wcX_poly).real
  set C₁ : ℝ := C₀' + Ce + Cs + Cw with hC₁
  set k₁ : ℕ := k₀ + ke + ks + kw with hk₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have up : ∀ {C : ℝ} {k : ℕ} {X : ℝ}, 1 ≤ X → 0 ≤ C → C ≤ C₁ → k ≤ k₁ →
      C * X ^ k ≤ C₁ * X ^ k₁ := fun hX hC hCC hk =>
    mul_le_mul hCC (pow_le_pow_right₀ hX hk) (by positivity) hC₁0
  refine implSpecNP_of_gen setupX (genF rkI) wcX C₁ k₁ hC₁0 (fun N p M hN hp => ?_)
    (fun N p M hN hp U₀ hU₀ hM o ho => ?_)
  · have hX1 : (1 : ℝ) ≤ ((N + p + M.size + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
    exact (h₀ N p M hN hp).trans (up hX1 hC₀ (by rw [hC₁]; linarith) (by omega))
  · have hX1 : (1 : ℝ) ≤ ((N + p + M.size + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
    have hY1 : (1 : ℝ) ≤ ((N + p + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N + p + 2)
    have H := hInv N p hN hp
    refine ⟨?_, ?_, fun ω => ?_, ?_⟩
    · have h1 : ((genF rkI N p M o).cost : ℝ) ≤
          (Gen.GX.ECX N p (QAi N p) (Qni N p) (QSi N p) (cr N p) : ℝ) := by
        exact_mod_cast Gen.GX.genX_cost_le N p o H
      exact h1.trans ((he N p M.size hN hp).trans
        (up hX1 hCe (by rw [hC₁]; linarith) (by omega)))
    · have h1 : (Prg.size LRule.sem (genF rkI N p M o).val : ℝ) ≤
          (Gen.GX.ESX N p (QSi N p) : ℝ) := by
        exact_mod_cast Gen.GX.genX_size_le N p o H
      have h2 := hs N p 0 hN hp
      simp only [Nat.add_zero] at h2
      exact h1.trans (h2.trans (up hY1 hCs (by rw [hC₁]; linarith) (by omega)))
    · have h1 := Prg.exec_cost_le LRule.sem (wcX N p) (genF rkI N p M o).val ω
      have h2 := Gen.GX.genX_work_le (wcX N p) N p o H
      have h3 : ((Prg.exec LRule.sem (wcX N p) (genF rkI N p M o).val ω).cost : ℝ) ≤
          (Gen.GX.EWX (wcX N p) N p (QSi N p) : ℝ) := by
        exact_mod_cast h1.trans h2
      have h4 := hw N p 0 hN hp
      simp only [Nat.add_zero] at h4
      exact h3.trans (h4.trans (up hY1 hCw (by rw [hC₁]; linarith) (by omega)))
    · exact Gen.GX.genX_val N p o (Gen.GX.RX_OK N) H.ok (Gen.GX.plIX_OK N)

end X

end Algo

end Graded
