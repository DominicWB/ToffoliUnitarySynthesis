import GradedSynthesis.Closures.BitMachine.Compiler.UniformCompiler
import GradedSynthesis.Closures.OnlineBridge.Causal
import GradedSynthesis.Closures.HighPrecisionMachine.Tail

/-!
# Proposition E.1 on a finite bit machine

Proposition E.1 bounds the width at high precision by
`O(min (N √p) (N ^ 2) + log (2 + p))`, with `O(N √p + p)` Toffoli gates and
`O(N ^ 2 p / log (2 + N) + p)` elementary operations. It also states that the expected compilation
time and the classical computation for every measurement record are polynomial. We prove all of
these for one algorithm on the bit machine of Theorem 2.2 (`propositionE1_machine`): the algorithm
halts with probability one, its expected bit cost is polynomial in `N`, `p` and the maximum bit
length of the input, and one deterministic evaluator computes the corrections for every measurement
record in a time polynomial in `N` and `p`.

As in Theorem 2.2, the algorithm first finds the programs for the successive corrections. It then
writes a circuit that selects them in groups of at most `d ^ 2`, where `d` is the padded dimension
(`genTail`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace Graded.Paper.HighPrecisionMachine

open Batch CompileV3 BitWhile

open private implements_and_diamond_eAmpGW t12_stage1_spec progIdx_lt_two_pow eTriple_eval from
  GradedSynthesis.Closures.BitMachine.Compiler.CompilerBounds

section Semantics

variable (CS : CompiledSelect)

/-- The circuit written by `genTail`, as an output of the compiler. -/
noncomputable def tailOut {N : ℕ} (x : TailArg) (hN : N ≤ 2 ^ x.q) : CompilerOutput N :=
  ⟨x.q, ampA_sz (Round.concWork x.q) x.k, ampT_sz (Round.concWork x.q) x.k (ampArg CS x).t, hN,
    (wrapAmpDesc (ampArg CS x).D_sel).map (eAmpGW x.q (Round.concWork x.q) x.k (ampArg CS x).t)⟩

/-- The description of the amplified circuit expands to the amplified circuit. -/
lemma wrapAmpDesc_map_circ {q w k t : ℕ} {D : CircuitDesc (AmpSW (Fin q) w k t)}
    (h : D.NoCrossDep) : ((wrapAmpDesc D).map (eAmpGW q w k t)).circ =
      (Amp.cAmp D.circ).map (eAmpGW q w k t) :=
  (CircuitDesc.circ_map (eAmpGW q w k t).injective _).trans (by rw [wrapAmpDesc_circ h])

/-- The programs meet the accuracy of Proposition 3.1 for the target `A₀` at every stage. -/
def Accurate (x : TailArg) (A₀ : DyadicMat (2 ^ x.q)) : Prop :=
  ∀ i : Fin (2 ^ (x.k + 1)),
    ‖Precision.progBlock (finUnitC (x.xs i)) -
      Precision.resid (A₀.toOpFin x.q)
        (fun j => if hj : j < 2 ^ (x.k + 1) then
          Precision.progBlock (finUnitC (x.xs ⟨j, hj⟩)) else 0) i.1‖ ≤ Precision.cRad / 4

/-- **The circuit is correct and satisfies the bounds of Proposition E.1** whenever the programs
are accurate, for every unitary within `2 ^ (-(p + 6))` of the input. -/
theorem tailOut_spec {N p : ℕ} (hN : 2 ≤ N) (hp : 1 ≤ p) (M : DyadicMat N) (x : TailArg)
    (hq : x.q = Upper.qOf N) (hk : x.k = Upper.kOf p) (A₀ : DyadicMat (2 ^ x.q))
    (hA₀ : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
      ‖A₀.toOpFin x.q - ((2 * Precision.sAmp : ℝ) : ℂ) • Upper.padUnit x.q U‖ ≤
        2 * Precision.sAmp * (4 * (2⁻¹ : ℝ) ^ (p + 6)))
    (hx : Accurate x A₀) (hNq : N ≤ 2 ^ x.q) :
    let d := tailOut CS x hNq
    ∃ (V : Op (Fin d.n ⊕ Fin d.A_sz))
      (hi : Implements d.desc.circ (cleanEmb (Fin d.n ⊕ Fin d.A_sz) (Fin d.T_sz)) V),
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
        ∃ hd : DiamondLE (V * dataEmb N d.n (Fin d.A_sz))
            (dataEmb N d.n (Fin d.A_sz) * U) ((1 / 2 : ℝ) ^ p),
          let w : GradedWitness N U ((1 / 2 : ℝ) ^ p) :=
            ⟨d.n, Fin d.A_sz, Fin d.T_sz, d.desc.circ, V, d.dim_le, hi, hd⟩
          w.circ.Elem ∧
          (w.tofCount : ℝ) ≤ Upper.Kup (schemeOf CS) * (N * Real.sqrt p + p) ∧
          (w.width : ℝ) ≤ Upper.Kup (schemeOf CS) *
            (min (N * Real.sqrt p) ((N : ℝ) ^ 2) + Real.logb 2 (2 + p)) ∧
          (w.gateCount : ℝ) ≤ Upper.Kup (schemeOf CS) *
            ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N) + p) := by
  intro d
  have hsel := selD_spec CS x.hq (grp_le x.q x.k) x.list
  have hC : ((wrapAmpDesc (ampArg CS x).D_sel).map
      (eAmpGW x.q (Round.concWork x.q) x.k (ampArg CS x).t)).circ =
      (Amp.cAmp (ampArg CS x).D_sel.circ).map
        (eAmpGW x.q (Round.concWork x.q) x.k (ampArg CS x).t) :=
    wrapAmpDesc_map_circ (selD_noCrossDep CS x.hq x.list)
  have hP : p + 3 ≤ 2 ^ (x.k + 1) := by rw [hk]; exact Upper.le_two_pow_kOf p
  have hS : Implements (ampArg CS x).D_sel.circ
      (cleanEmb (Fin 2 ⊕ (Fin (x.k + 1) ⊕ (Fin x.q ⊕ Fin (Round.concWork x.q))))
        (Fin (ampArg CS x).t))
      (modeSelect fun y => finUnitC (x.xs ⟨Block.progIdx y, progIdx_lt_two_pow y⟩)) := by
    have e : (fun y : Bits (Fin (x.k + 1)) =>
        finUnitC (x.xs ⟨Block.progIdx y, progIdx_lt_two_pow y⟩)) =
        fun y => finUnitC (x.list (Block.progIdx y)) := by
      funext y
      rw [TailArg.list_of_lt _ (progIdx_lt_two_pow y)]
    rw [e]
    exact hsel.2
  obtain ⟨hi, hall⟩ := implements_and_diamond_eAmpGW hNq hP A₀ hA₀ x.xs hx
    (ampArg CS x).D_sel _ hC hS
  refine ⟨_, hi, fun U hU hNear => ⟨hall U hU hNear, ?_⟩⟩
  intro w
  have hel : w.circ.Elem := by
    change ((wrapAmpDesc (ampArg CS x).D_sel).map
      (eAmpGW x.q (Round.concWork x.q) x.k (ampArg CS x).t)).circ.Elem
    rw [hC]
    exact (Amp.elem_cAmp hsel.1).map (eAmpGW _ _ _ _).injective
  refine ⟨hel, trade_bounds_selD CS x.hq hN hp hq hk (b' := grp x.q x.k)
    (by rw [hq, hk]; exact grp_succ N p) x.list w ?_ ?_ ?_⟩
  · change ((wrapAmpDesc (ampArg CS x).D_sel).map
      (eAmpGW x.q (Round.concWork x.q) x.k (ampArg CS x).t)).circ.tofCount = _
    rw [hC, Circ.tofCount_map]
    rfl
  · change ((wrapAmpDesc (ampArg CS x).D_sel).map
      (eAmpGW x.q (Round.concWork x.q) x.k (ampArg CS x).t)).circ.opCount = _
    rw [hC, Circ.opCount_map]
    rfl
  · rw [GradedWitness.width, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    dsimp only [w, d, tailOut, ampA_sz, ampT_sz, ampArg]
    omega

end Semantics

section Sizes

/-- The parameters of Proposition E.1, measured by `N + p`. -/
def npCtx : GenCtx where
  X := {x : ℕ × ℕ // 2 ≤ x.1 ∧ 1 ≤ x.2}
  size x := x.1.1 + x.1.2
  input _ := .int 0
  ge x := by have := x.2; omega
  small := ⟨1, fun x => by simp [polyBd, Val.bitLen_int]⟩

private lemma small_N : Small npCtx fun x => x.1.1 :=
  Small.mono Small.size fun x => by dsimp only [npCtx]; omega

private lemma small_p : Small npCtx fun x => x.1.2 :=
  Small.mono Small.size fun x => by dsimp only [npCtx]; omega

private lemma small_d : Small npCtx fun x => 2 ^ Upper.qOf x.1.1 :=
  Small.of_le_mul (2 ^ 4095) small_N fun x => Upper.two_pow_qOf_le (by have := x.2.1; omega)

private lemma small_P : Small npCtx fun x => 2 ^ (Upper.kOf x.1.2 + 1) :=
  Small.of_le_mul 8 small_p fun x => Upper.two_pow_kOf_le x.2.2

/-- A polynomial bound in `N + p` is one in `N + p` and the bit length of the input. -/
private lemma small_t12 {f : ℕ → ℕ → ℕ} (h : Small npCtx fun x => f x.1.1 x.1.2) :
    Small t12Ctx fun x => f x.N x.p := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun x => (hk ⟨(x.N, x.p), x.hN, x.hp⟩).trans
    (polyBd_mono_right (Nat.le_add_right (x.N + x.p) _))⟩

/-- A bound on the length of the encoding of `2 ^ (k + 1)` programs on `q` qubits. -/
def xsBound (q k : ℕ) : ℕ := 1 + 2 ^ (k + 1) * (1 + (90 + 5 * q) * (2 ^ q) ^ 2)

/-- The encoding of the programs has at most `xsBound` bits. -/
lemma bitLen_xsV_le (x : TailArg) : x.xsV.bitLen ≤ xsBound x.q x.k :=
  bitLen_valOfFinVec_le fun i => bitLen_valOfFDesc_root_le x.hq (x.xs i)

private lemma small_xs : Small npCtx fun x => xsBound (Upper.qOf x.1.1) (Upper.kOf x.1.2) :=
  Small.add (Small.const 1) (Small.mul small_P (Small.add (Small.const 1)
    (Small.mul (Small.add (Small.const 90) (Small.mul (Small.const 5)
      (Small.mono small_d fun _ => Nat.lt_two_pow_self.le))) (Small.pow_const small_d 2))))

/-- The size of the input of the last step, the length of the circuit it writes and the cost of
computing the corrections for one measurement record are polynomial in `N` and `p`. -/
private lemma tail_sizes (CS : CompiledSelect) :
    ∃ (S : ℕ → ℕ → ℕ) (k : ℕ), Small npCtx (fun x => S x.1.1 x.1.2) ∧
      ∀ (N p : ℕ), 2 ≤ N → 1 ≤ p → ∀ x : TailArg, x.q = Upper.qOf N → x.k = Upper.kOf p →
        tailCtx.size x ≤ S N p ∧ ∀ hN : N ≤ 2 ^ x.q,
          (outputVal (tailOut CS x hN)).bitLen ≤ polyBd k (N + p) ∧
          (tailOut CS x hN).desc.numSites ≤ polyBd k (N + p) ∧
          ∀ fr : FullRecord (tailOut CS x hN).desc,
            Runs evalFullRecordProg (fullReqVal (outputVal (tailOut CS x hN)) fr)
              (gateListsVal fr.allActions) (polyBd k (N + p)) := by
  obtain ⟨kp, hkp⟩ := genPublicLevelData.small
  obtain ⟨ko, hko⟩ := (genTail CS).small
  let S : ℕ → ℕ → ℕ := fun N p => 2 ^ Upper.qOf N + 2 ^ (Upper.kOf p + 1) +
    polyBd kp (2 ^ Upper.qOf N) + xsBound (Upper.qOf N) (Upper.kOf p)
  have hS : Small npCtx fun x => S x.1.1 x.1.2 :=
    Small.add (Small.add (Small.add small_d small_P) (Small.polyBd small_d kp)) small_xs
  obtain ⟨k, hk⟩ := Small.add (Small.polyBd hS ko) (Small.polyBd (Small.polyBd hS ko) k_eval)
  refine ⟨S, k, hS, fun N p hN hp x hq hk' => ?_⟩
  have hs : tailCtx.size x ≤ S N p := by
    have h1 : x.pubV.bitLen ≤ polyBd kp (2 ^ x.q) := hkp ⟨x.q, x.hq⟩
    have h2 := bitLen_xsV_le x
    rw [hq] at h1
    rw [hq, hk'] at h2
    dsimp only [tailCtx, S]
    rw [hq, hk']
    exact Nat.add_le_add (Nat.add_le_add_left h1 _) h2
  refine ⟨hs, fun hNq => ?_⟩
  have hsum := hk ⟨(N, p), hN, hp⟩
  have ho : (outputVal (tailOut CS x hNq)).bitLen ≤ polyBd ko (S N p) :=
    (hko x).trans (polyBd_mono_right hs)
  have ho' : (outputVal (tailOut CS x hNq)).bitLen ≤ polyBd k (N + p) :=
    ho.trans ((Nat.le_add_right _ _).trans hsum)
  exact ⟨ho', (numSites_le_bitLen_descValOf _ _).trans
    ((bitLen_descVal_le_outputVal _).trans ho'), fun fr => (evalFullRecordProg_spec _ fr).mono
      ((polyBd_mono_right ho).trans ((Nat.le_add_left _ _).trans hsum))⟩

end Sizes

section Machine

/-- **The classical algorithm of Proposition E.1.** It computes the target and the public data,
finds the programs for the successive corrections, and writes the circuit that selects them in
groups of at most `d ^ 2`. -/
noncomputable def progE1 (SP : CompiledSingleProg) (CS : CompiledSelect) : RandomProg :=
  Stmt.lift progStage1Def ;;
  callRandProg (progResidualLoop SP) 13 8 16 ;;
  Stmt.lift (.assign 13 (.push (eTriple (.var 3) (.var 4) (.var 7)) (.var 8)) ;;
    callProg (genTail CS).prog 13 1 16)

/-- The last deterministic step: collect the input of `genTail` and run it. -/
private lemma tail_run (CS : CompiledSelect) (x : TailArg) {N : ℕ} (hN : N ≤ 2 ^ x.q) :
    DetSpec (.assign 13 (.push (eTriple (.var 3) (.var 4) (.var 7)) (.var 8)) ;;
        callProg (genTail CS).prog 13 1 16)
      (fun e => e 3 = valOfNat x.q ∧ e 4 = valOfNat x.k ∧ e 7 = x.pubV ∧ e 8 = x.xsV)
      (fun _ e => e 1 = outputVal (tailOut CS x hN))
      (fun _ => 1 + (16 * (tailCtx.input x).bitLen + 40) +
        (2 + (tailCtx.input x).bitLen + polyBd (genTail CS).k (tailCtx.size x) +
          (outputVal (tailOut CS x hN)).bitLen)) := by
  have h1 := detSpec_assign_const 13 (.push (eTriple (.var 3) (.var 4) (.var 7)) (.var 8))
    (fun e => e 3 = valOfNat x.q ∧ e 4 = valOfNat x.k ∧ e 7 = x.pubV ∧ e 8 = x.xsV)
    (fun _ => tailCtx.input x) (16 * (tailCtx.input x).bitLen + 40)
    (fun e ⟨h3, h4, h7, h8⟩ => by
      have ht := (eTriple_eval e (.var 3) (.var 4) (.var 7)).1
      simp only [evalExpr, h3, h4, h7, valOfTriple] at ht
      simp only [evalExpr, ht, h8, tailCtx]
      rfl)
    (fun e ⟨h3, h4, h7, h8⟩ => by
      have hv := (eTriple_eval e (.var 3) (.var 4) (.var 7)).1
      have hc := (eTriple_eval e (.var 3) (.var 4) (.var 7)).2
      simp only [evalExpr, h3, h4, h7] at hv hc
      change (evalExpr e (eTriple (.var 3) (.var 4) (.var 7))).2 + (evalExpr e (.var 8)).2 +
        (evalExpr e (eTriple (.var 3) (.var 4) (.var 7))).1.bitLen +
        (evalExpr e (.var 8)).1.bitLen ≤ _
      rw [hv]
      simp only [evalExpr, h8, tailCtx, bitLen_valOfTriple, Val.bitLen_arr, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil] at hc ⊢
      omega)
  exact detSpec_seq_const h1 (callProg_spec ((genTail CS).spec x) 13 1 16)
    (fun _ _ _ h _ => by rw [h, envSet_self]) (fun _ _ _ _ _ h _ _ => h.1)

/-- **Proposition E.1 on the bit machine, from the two compilers of Theorem 2.2**: the compiler for
one program and the compiler for the selection. -/
theorem propositionE1_of_compilers (SP : CompiledSingleProg) (CS : CompiledSelect) :
    ∃ k : ℕ, ∀ (N p : ℕ) (M : DyadicMat N), 2 ≤ N → 1 ≤ p →
      (∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U₀) →
      let inp := compileInputVal N p M
      termProb (progE1 SP CS) inp = 1 ∧
      expectedCost (progE1 SP CS) inp ≤ (polyBd k (N + p + M.maxBitLen) : ENNReal) ∧
      ∀ y : Val, 0 < haltProb (progE1 SP CS) inp y →
        ∃ d : CompilerOutput N,
          y = outputVal d ∧
          y.bitLen ≤ polyBd k (N + p) ∧
          d.desc.numSites ≤ polyBd k (N + p) ∧
          (∀ fr : FullRecord d.desc,
            Runs evalFullRecordProg (fullReqVal y fr) (gateListsVal fr.allActions)
              (polyBd k (N + p))) ∧
          ∃ (V : Op (Fin d.n ⊕ Fin d.A_sz))
            (hi : Implements d.desc.circ (cleanEmb (Fin d.n ⊕ Fin d.A_sz) (Fin d.T_sz)) V),
            ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
              ∃ hd : DiamondLE (V * dataEmb N d.n (Fin d.A_sz))
                  (dataEmb N d.n (Fin d.A_sz) * U) ((1 / 2 : ℝ) ^ p),
                let w : GradedWitness N U ((1 / 2 : ℝ) ^ p) :=
                  ⟨d.n, Fin d.A_sz, Fin d.T_sz, d.desc.circ, V, d.dim_le, hi, hd⟩
                w.circ.Elem ∧
                (w.tofCount : ℝ) ≤ Upper.Kup (schemeOf CS) * (N * Real.sqrt p + p) ∧
                (w.width : ℝ) ≤ Upper.Kup (schemeOf CS) *
                  (min (N * Real.sqrt p) ((N : ℝ) ^ 2) + Real.logb 2 (2 + p)) ∧
                (w.gateCount : ℝ) ≤ Upper.Kup (schemeOf CS) *
                  ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N) + p) := by
  obtain ⟨S, ks, hS, hSz⟩ := tail_sizes CS
  obtain ⟨kb, hkb⟩ := genSetupBundle.small
  obtain ⟨kl, hkl⟩ := progResidualLoop_spec SP
  obtain ⟨ki, hki⟩ := tailCtx.small
  -- the cost of the three steps, as functions of the input
  let B₁ : T12Arg → ℕ := fun x =>
    (2 + polyBd 4 (t12Ctx.size x) + polyBd genSetupBundle.k (t12Ctx.size x) +
      polyBd kb (t12Ctx.size x)) + 5 * (2 * polyBd kb (t12Ctx.size x) + 12) +
      (10 * polyBd kb (t12Ctx.size x) + 30) + 20
  let B₂ : T12Arg → ℕ := fun x =>
    3 * max 2 (stmtMaxReg (progResidualLoop SP)) + 4 +
      (3 * polyBd kb (t12Ctx.size x) + 6) + xsBound (Upper.qOf x.N) (Upper.kOf x.p) +
      polyBd kl (2 ^ Upper.qOf x.N + 2 ^ (Upper.kOf x.p + 1) + (x.M.maxBitLen + 2 * x.p + 32))
  let B₃ : T12Arg → ℕ := fun x => 1 + (16 * polyBd ki (S x.N x.p) + 40) +
    (2 + polyBd ki (S x.N x.p) + polyBd (genTail CS).k (S x.N x.p) + polyBd ks (x.N + x.p))
  have hsz (j : ℕ) : Small t12Ctx fun x => polyBd j (t12Ctx.size x) := Small.polyBd Small.size j
  have hB : Small t12Ctx fun x => 1 + B₁ x + (1 + B₂ x + B₃ x) := by
    have hS' := small_t12 (f := S) hS
    have hx := small_t12 (f := fun N p => xsBound (Upper.qOf N) (Upper.kOf p)) small_xs
    have h1 : Small t12Ctx B₁ := by
      refine Small.add (Small.add (Small.add (Small.add (Small.add (Small.add (Small.const 2)
        (hsz 4)) (hsz _)) (hsz kb)) (Small.mul (Small.const 5) (Small.add
          (Small.mul (Small.const 2) (hsz kb)) (Small.const 12)))) (Small.add
            (Small.mul (Small.const 10) (hsz kb)) (Small.const 30))) (Small.const 20)
    have h2 : Small t12Ctx B₂ := by
      refine Small.add (Small.add (Small.add (Small.const _) (Small.add
        (Small.mul (Small.const 3) (hsz kb)) (Small.const 6))) hx) (Small.polyBd
          (Small.add (Small.add small_twoPow_qOf_t12 small_twoPow_kOf_succ_t12) (Small.add
            (Small.add small_maxBitLen_t12 (Small.mul (Small.const 2) small_p_t12))
              (Small.const 32))) kl)
    have h3 : Small t12Ctx B₃ := by
      refine Small.add (Small.add (Small.const 1) (Small.add (Small.mul (Small.const 16)
        (Small.polyBd hS' ki)) (Small.const 40))) (Small.add (Small.add (Small.add (Small.const 2)
          (Small.polyBd hS' ki)) (Small.polyBd hS' _)) (Small.polyBd
            (Small.add small_N_t12 small_p_t12) ks))
    exact Small.add (Small.add (Small.const 1) h1) (Small.add (Small.add (Small.const 1) h2) h3)
  obtain ⟨kc, hkc⟩ := hB
  refine ⟨max ks kc, fun N p M hN hp ⟨U₀, hU₀, hNear₀⟩ => ?_⟩
  intro inp
  have hks : polyBd ks (N + p) ≤ polyBd (max ks kc) (N + p) := polyBd_mono_left (le_max_left _ _)
  let a : T12Arg := ⟨N, p, M, hN, hp⟩
  have hq : 4095 ≤ Upper.qOf N := le_max_left _ _
  have hNq : N ≤ 2 ^ Upper.qOf N := Upper.le_two_pow_qOf N
  -- first step
  have hL1 := lvSpec_of_det (t12_stage1_spec (M := M) hN hp hkb)
  -- second step
  obtain ⟨hterm, hcost, hpost⟩ := hkl (Upper.qOf N) hq (2 ^ (Upper.kOf p + 1)) (initTargetD N p M)
    (initTargetD_bounds hU₀ hNear₀).1
  let Q : Val → Prop := fun y => ∃ xs : Fin (2 ^ (Upper.kOf p + 1)) → FD (Upper.qOf N),
    y = valOfFinVec (valOfFDesc (Depth.kk (Upper.qOf N) + 1)) xs ∧
      Accurate ⟨Upper.qOf N, hq, Upper.kOf p, xs⟩ (initTargetD N p M)
  have hL2 := callRandProg_spec (Q := Q) (B_out := xsBound (Upper.qOf N) (Upper.kOf p))
    hterm hcost (fun y hy => by
      obtain ⟨xs, rfl, hxs⟩ := hpost y hy
      exact ⟨⟨xs, rfl, hxs⟩, bitLen_xsV_le ⟨Upper.qOf N, hq, Upper.kOf p, xs⟩⟩)
    13 8 16 (by omega)
  have hT : (valOfTriple (valOfNat (Upper.qOf N)) (valOfNat (2 ^ (Upper.kOf p + 1)))
      (valOfDyadicMat (initTargetD N p M))).bitLen ≤ 3 * polyBd kb (N + p + M.maxBitLen) + 6 := by
    have h := hkb a
    simp only [Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    simp only [bitLen_valOfTriple]
    dsimp only [t12Ctx, a] at h
    omega
  have hL2' : LVSpec (callRandProg (progResidualLoop SP) 13 8 16)
      (fun e => e 3 = valOfNat (Upper.qOf N) ∧ e 4 = valOfNat (Upper.kOf p) ∧
        e 5 = valOfNat (2 ^ (Upper.kOf p + 1)) ∧ e 6 = valOfDyadicMat (initTargetD N p M) ∧
        e 7 = pubVal (mkPublicLevelData hq) ∧ e 13 = valOfTriple (valOfNat (Upper.qOf N))
          (valOfNat (2 ^ (Upper.kOf p + 1))) (valOfDyadicMat (initTargetD N p M)))
      (fun _ e => e 3 = valOfNat (Upper.qOf N) ∧ e 4 = valOfNat (Upper.kOf p) ∧
        e 7 = pubVal (mkPublicLevelData hq) ∧ Q (e 8))
      (fun _ => (B₂ a : ENNReal)) := by
    refine lvSpec_weaken hL2 (fun _ h => h.2.2.2.2.2)
      (fun e e' ⟨h3, h4, _, _, h7, _⟩ ⟨hQ, _, hfr⟩ _ =>
        ⟨(hfr 3 (by omega) (by omega)).trans h3, (hfr 4 (by omega) (by omega)).trans h4,
          (hfr 7 (by omega) (by omega)).trans h7, hQ⟩) (fun _ _ => ?_)
    have h : 3 * max 2 (stmtMaxReg (progResidualLoop SP)) + 4 +
        (valOfTriple (valOfNat (Upper.qOf N)) (valOfNat (2 ^ (Upper.kOf p + 1)))
          (valOfDyadicMat (initTargetD N p M))).bitLen + xsBound (Upper.qOf N) (Upper.kOf p) +
        polyBd kl (2 ^ Upper.qOf N + 2 ^ (Upper.kOf p + 1) + (initTargetD N p M).maxBitLen) ≤
        B₂ a :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hT _) _)
        (polyBd_mono_right (Nat.add_le_add_left (initTargetD_maxBitLen_le N p M) _))
    exact_mod_cast h
  -- third step
  have hL3 : LVSpec (Stmt.lift (.assign 13 (.push (eTriple (.var 3) (.var 4) (.var 7)) (.var 8)) ;;
        callProg (genTail CS).prog 13 1 16))
      (fun e => e 3 = valOfNat (Upper.qOf N) ∧ e 4 = valOfNat (Upper.kOf p) ∧
        e 7 = pubVal (mkPublicLevelData hq) ∧ Q (e 8))
      (fun _ e => ∃ xs : Fin (2 ^ (Upper.kOf p + 1)) → FD (Upper.qOf N),
        e 1 = outputVal (tailOut CS ⟨Upper.qOf N, hq, Upper.kOf p, xs⟩ hNq) ∧
          Accurate ⟨Upper.qOf N, hq, Upper.kOf p, xs⟩ (initTargetD N p M))
      (fun _ => (B₃ a : ENNReal)) := by
    refine lvSpec_of_det (B := fun _ => B₃ a) ?_
    rintro e ⟨h3, h4, h7, xs, h8, hxs⟩
    let x : TailArg := ⟨Upper.qOf N, hq, Upper.kOf p, xs⟩
    obtain ⟨hs, ho⟩ := hSz N p hN hp x rfl rfl
    have hi : (tailCtx.input x).bitLen ≤ polyBd ki (S N p) := (hki x).trans (polyBd_mono_right hs)
    have hr : polyBd (genTail CS).k (tailCtx.size x) ≤ polyBd (genTail CS).k (S N p) :=
      polyBd_mono_right hs
    obtain ⟨n, hd, hout, hfr, hc⟩ := tail_run CS x hNq e ⟨h3, h4, h7, h8⟩
    refine ⟨n, hd, ⟨xs, hout, hxs⟩, hfr, hc.trans ?_⟩
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _) _)
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hi _) hr) (ho hNq).1)
  have hAll := lvSpec_seq_const hL1
    (lvSpec_seq_const hL2' hL3 (fun _ _ _ h _ => h) (fun _ _ _ _ _ h _ _ => h)
      (fun _ _ _ _ _ => le_rfl))
    (fun _ _ _ h _ => h) (fun _ _ _ _ _ h _ _ => h) (fun _ _ _ _ _ => le_rfl)
  have hTot : 1 + B₁ a + (1 + B₂ a + B₃ a) ≤ polyBd (max ks kc) (N + p + M.maxBitLen) :=
    (hkc a).trans (polyBd_mono_left (le_max_right _ _))
  obtain ⟨h1, h2, h3⟩ := lvSpec_to_endpoint (inp := inp)
    (B₀ := (polyBd (max ks kc) (N + p + M.maxBitLen) : ENNReal))
    hAll rfl (by exact_mod_cast hTot)
  refine ⟨h1, h2, fun y hy => ?_⟩
  obtain ⟨e, ⟨xs, he, hxs⟩, _, rfl⟩ := h3 y hy
  obtain ⟨_, ho⟩ := hSz N p hN hp ⟨Upper.qOf N, hq, Upper.kOf p, xs⟩ rfl rfl
  obtain ⟨o1, o2, o3⟩ := ho hNq
  refine ⟨tailOut CS ⟨Upper.qOf N, hq, Upper.kOf p, xs⟩ hNq, he, ?_, o2.trans hks, fun fr => ?_,
    tailOut_spec CS hN hp M ⟨Upper.qOf N, hq, Upper.kOf p, xs⟩ rfl rfl (initTargetD N p M)
      (fun U hU h => (initTargetD_bounds hU h).2) hxs hNq⟩
  · rw [he]
    exact o1.trans hks
  · rw [he]
    exact (o3 fr).mono hks

/-- **Proposition E.1 on the bit machine.** There are one algorithm `a` with random bits, one
deterministic evaluator `e`, an exponent `k` and a constant `C` such that for all `N ≥ 2` and
`p ≥ 1` and every dyadic matrix `M` within `2 ^ (-(p + 6))` of a unitary:

* `a` halts with probability one, and its expected bit cost is at most
  `(N + p + M.maxBitLen + 2) ^ k`, where `M.maxBitLen` is the maximum bit length of the input
  numerators and denominators;
* every circuit that `a` returns has a description of at most `(N + p + 2) ^ k` bits, and `e`
  computes the gates for every measurement record at a cost of at most `(N + p + 2) ^ k`. This also
  holds when the results arrive one after the other: the gates up to a given step depend only on the
  results up to that step, and running `e` at every step costs at most `(N + p + 2) ^ (2 * k)`;
* this one circuit consists of elementary gates and has a channel within diamond distance
  `2 ^ (-p)` of every unitary `U` within `2 ^ (-(p + 6))` of `M`. It uses at most
  `C (N √p + p)` Toffoli gates, `C (min (N √p) (N ^ 2) + log (2 + p))` qubits and
  `C (N ^ 2 p / log (2 + N) + p)` elementary operations. -/
theorem propositionE1_machine :
    ∃ (a : RandomProg) (e : DetProg) (k : ℕ) (C : ℝ), 0 < C ∧
      ∀ (N p : ℕ) (M : DyadicMat N), 2 ≤ N → 1 ≤ p →
        (∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U₀) →
        let inp := compileInputVal N p M
        termProb a inp = 1 ∧
        expectedCost a inp ≤ (polyBd k (N + p + M.maxBitLen) : ENNReal) ∧
        ∀ y : Val, 0 < haltProb a inp y →
          ∃ d : CompilerOutput N,
            y = outputVal d ∧
            y.bitLen ≤ polyBd k (N + p) ∧
            d.desc.numSites ≤ polyBd k (N + p) ∧
            (∀ fr : FullRecord d.desc,
              Runs e (fullReqVal y fr) (gateListsVal fr.allActions) (polyBd k (N + p))) ∧
            (∀ fr : FullRecord d.desc,
              (∀ i : Fin d.desc.numSites,
                let q := Bridge.padded fr (i.val + 1)
                Runs e (fullReqVal y q) (gateListsVal q.allActions) (polyBd k (N + p)) ∧
                q.allActions.take (i.val + 1) = fr.allActions.take (i.val + 1)) ∧
              (∑ _i : Fin d.desc.numSites, polyBd k (N + p)) ≤ (polyBd k (N + p)) ^ 2) ∧
            ∃ (V : Op (Fin d.n ⊕ Fin d.A_sz))
              (hi : Implements d.desc.circ (cleanEmb (Fin d.n ⊕ Fin d.A_sz) (Fin d.T_sz)) V),
              ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
                ∃ hd : DiamondLE (V * dataEmb N d.n (Fin d.A_sz))
                    (dataEmb N d.n (Fin d.A_sz) * U) ((1 / 2 : ℝ) ^ p),
                  let w : GradedWitness N U ((1 / 2 : ℝ) ^ p) :=
                    ⟨d.n, Fin d.A_sz, Fin d.T_sz, d.desc.circ, V, d.dim_le, hi, hd⟩
                  w.circ.Elem ∧
                  (w.tofCount : ℝ) ≤ C * (N * Real.sqrt p + p) ∧
                  (w.width : ℝ) ≤
                    C * (min (N * Real.sqrt p) ((N : ℝ) ^ 2) + Real.logb 2 (2 + p)) ∧
                  (w.gateCount : ℝ) ≤
                    C * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N) + p) := by
  obtain ⟨k, H⟩ := propositionE1_of_compilers compiledSingleProg_proved compiledSelect_proved
  refine ⟨progE1 compiledSingleProg_proved compiledSelect_proved, evalFullRecordProg, k,
    Upper.Kup (schemeOf compiledSelect_proved), Upper.Kup_pos _, fun N p M hN hp h => ?_⟩
  obtain ⟨ht, hc, hy⟩ := H N p M hN hp h
  refine ⟨ht, hc, fun y hy' => ?_⟩
  obtain ⟨d, he, hl, hs, hr, hsem⟩ := hy y hy'
  exact ⟨d, he, hl, hs, hr, Bridge.replay hs hr, hsem⟩

end Machine

end Graded.Paper.HighPrecisionMachine
