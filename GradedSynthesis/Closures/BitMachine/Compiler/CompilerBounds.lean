import GradedSynthesis.Closures.BitMachine.Language.BitWhile
import GradedSynthesis.Closures.BitMachine.Language.Codecs
import GradedSynthesis.Closures.BitMachine.Language.BitLib
import GradedSynthesis.Closures.BitMachine.Language.DyadicMach
import GradedSynthesis.Closures.BitMachine.BankDet.DistGraphMath
import GradedSynthesis.Closures.BitMachine.BankDet.BinRouteCirc
import GradedSynthesis.Closures.BitMachine.BankDet.BenesMach
import GradedSynthesis.Closures.BitMachine.BankDet.BankConstruction
import GradedSynthesis.Closures.BitMachine.Compiler.PolyWalsh
import GradedSynthesis.Closures.BitMachine.Compiler.BlockAndSine
import GradedSynthesis.Closures.BitMachine.Compiler.FieldMach
import GradedSynthesis.Closures.BitMachine.Compiler.CircuitDesc
import GradedSynthesis.Closures.BitMachine.Compiler.PolyWalshSel
import GradedSynthesis.Closures.BitMachine.Compiler.CanonLayout
import GradedSynthesis.Closures.BitMachine.Compiler.EmitKit
import GradedSynthesis.Closures.BitMachine.Compiler.CompiledSelectIface
import GradedSynthesis.Precision.Scale
import GradedSynthesis.Precision.Circuit
import GradedSynthesis.Precision.Upper
import GradedSynthesis.Endpoint.Statements
import GradedSynthesis.Endpoint.Counts

/-!
# Theorem 2.2 Las Vegas Classical Compiler and Expected Bit Cost

Assembles the end-to-end Las Vegas classical compiler for Theorem 2.2 (Sections 8–9) from:
* a single-program Las Vegas compiler `CompiledSingleProg` (`CompileV3.Prop21CompileStatement`
  augmented with an explicit polynomial output bit-length bound), and
* a deterministic selection-circuit emitter `CompiledSelect` (`CompiledSelectIface`).

Main exports (`namespace Graded.CompileV3`):
* `theorem12InputVal` (`compileInputVal`, `theorem12InputVal_inj`): injective `BitWhile.Val`
  input encoding `(N, p, M)`.
* `CompiledSingleProg`: single-program Las Vegas compiler interface.
* `Theorem12LasVegasStatement`: Theorem 2.2 Las Vegas classical compilation and full-record
  adaptive correction evaluation statement.
* `progCompileTheorem12 (SP : CompiledSingleProg) (CS : CompiledSelect) : BitWhile.RandomProg`:
  ONE finite Las Vegas `BitWhile` program quantified before `(N, p, M)`.
* `theorem12_of_compilers`: proves `Theorem12LasVegasStatement` from `(SP, CS)`.
* `theorem12_log_input_of_compilers`: polynomial `poly(N, p)` expected bit-cost corollary on the promised domain when
  `M.maxBitLen ≤ K * (Nat.clog 2 N + p)`.
-/

open Matrix Finset
open Graded.BitWhile
open scoped BigOperators Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded.CompileV3

/-! ## Section 1: Input Codec, Single-Program Interface, and Theorem 2.2 Statement -/

section Interfaces

/-- Injective `BitWhile.Val` encoding of the Theorem 2.2 compiler input `(N, p, M)`. -/
def theorem12InputVal (N p : ℕ) (M : DyadicMat N) : Val :=
  valOfTriple (valOfNat N) (valOfNat p) (valOfDyadicMat M)

/-- Alias for `theorem12InputVal` matching the specification naming convention. -/
abbrev compileInputVal (N p : ℕ) (M : DyadicMat N) : Val :=
  theorem12InputVal N p M

theorem theorem12InputVal_inj {N₁ N₂ p₁ p₂ : ℕ} {M₁ : DyadicMat N₁} {M₂ : DyadicMat N₂}
    (h : theorem12InputVal N₁ p₁ M₁ = theorem12InputVal N₂ p₂ M₂) :
    ∃ hN : N₁ = N₂, p₁ = p₂ ∧ HEq M₁ M₂ := by
  have ht := @valOfTriple_inj
    (valOfNat N₁, valOfNat p₁, valOfDyadicMat M₁)
    (valOfNat N₂, valOfNat p₂, valOfDyadicMat M₂) h
  have hN : N₁ = N₂ := valOfNat_inj (congrArg Prod.fst ht)
  have hp : p₁ = p₂ := valOfNat_inj (congrArg (fun x => x.2.1) ht)
  subst hN
  have hM : M₁ = M₂ := valOfDyadicMat_inj (congrArg (fun x => x.2.2) ht)
  exact ⟨rfl, hp, heq_of_eq hM⟩

lemma bitLen_theorem12InputVal_le (N p : ℕ) (M : DyadicMat N) :
    (theorem12InputVal N p M).bitLen ≤
      N + p + 9 + (1 + 2 * N + N * N * (3 * M.maxBitLen + 8)) := by
  have hN : N.size ≤ N := Nat.size_le.mpr Nat.lt_two_pow_self
  have hp : p.size ≤ p := Nat.size_le.mpr Nat.lt_two_pow_self
  have hM := bitLen_valOfDyadicMat_le M
  simp only [theorem12InputVal, bitLen_valOfTriple, bitLen_valOfNat]
  omega

/-- For `q ≥ 4095` and dyadic `A` with `‖A‖ ≤ 2⁻¹⁰`, the single-program interface specifies one finite
`BitWhile.RandomProg` halting with probability `1` in expected polynomial bit time, returning
`(x, B)` whose exact dyadic block `B` matches `Precision.progBlock (finUnitC x)`, approximates
`A` within `2⁻¹⁰ / 4`, and obeys the uniform polynomial output bit-length bound
`B.maxBitLen ≤ C_b * (2 ^ q + 1) ^ 2` independent of `A.maxBitLen`. -/
structure CompiledSingleProg where
  prog : BitWhile.RandomProg
  k_sp : ℕ
  C_b : ℕ
  spec : ∀ (q : ℕ) (hq : 4095 ≤ q) (A : DyadicMat (2 ^ q)),
    ‖A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 →
    let inp := progInputVal q A
    BitWhile.termProb prog inp = 1 ∧
    BitWhile.expectedCost prog inp ≤ (polyBd k_sp (2 ^ q + A.maxBitLen) : ENNReal) ∧
    ∀ y : Val, 0 < BitWhile.haltProb prog inp y →
      ∃ (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) (B : DyadicMat (2 ^ q)),
        y = progOutputVal x B ∧
        B.toOpFin q = Precision.progBlock (finUnitC x) ∧
        ‖B.toMat - A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 ∧
        B.maxBitLen ≤ C_b * (2 ^ q + 1) ^ 2

theorem CompiledSingleProg.prop21CompileStatement (SP : CompiledSingleProg) :
    Prop21CompileStatement := by
  refine ⟨SP.prog, SP.k_sp, fun q hq A hA => ?_⟩
  obtain ⟨ht, hc, hpos⟩ := SP.spec q hq A hA
  refine ⟨ht, hc, fun y hy => ?_⟩
  obtain ⟨x, B, hy', hblk, herr, _⟩ := hpos y hy
  exact ⟨x, B, hy', hblk, herr⟩

/-- Theorem 2.2 for `N ≥ 2`, `p ≥ 1` and dyadic `M` within `2^{-p-6}` of a unitary. The output claims concern each positive-probability return.
- ONE finite Las Vegas program `a : RandomProg` and ONE finite deterministic full-record
  correction controller `e : DetProg`, quantified BEFORE all `(N, p, M)`.
- Fixed output circuit `d.desc.circ` and logical unitary `V` quantified BEFORE `∀ U`, so ONE
  returned circuit satisfies `SimBounds C p` and full-output diamond error `≤ 2^{-p}` for
  EVERY unitary `U` within `2^{-p-6}` of `M`.
- Compact description bit length `y.bitLen ≤ poly(N, p)`, site count `d.desc.numSites ≤ poly(N, p)`,
  and full-record correction synthesis `Runs e (fullReqVal y fr) (gateListsVal fr.allActions)
  (polyBd k (N + p))` for EVERY syntactically valid measurement history `fr`.
- Exact halting probability `= 1` and exact expected bit cost `≤ poly(N, p, M.maxBitLen)`. -/
def Theorem12LasVegasStatement : Prop :=
  ∃ (a : BitWhile.RandomProg) (e : BitWhile.DetProg) (k : ℕ) (C : ℝ),
    0 < C ∧
    ∀ (N p : ℕ) (M : DyadicMat N),
      2 ≤ N → 1 ≤ p →
      (∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U₀) →
      let inp := compileInputVal N p M
      BitWhile.termProb a inp = 1 ∧
      BitWhile.expectedCost a inp ≤ (polyBd k (N + p + M.maxBitLen) : ENNReal) ∧
      ∀ y : BitWhile.Val, 0 < BitWhile.haltProb a inp y →
        ∃ d : CompilerOutput N,
          y = outputVal d ∧
          y.bitLen ≤ polyBd k (N + p) ∧
          d.desc.numSites ≤ polyBd k (N + p) ∧
          (∀ fr : FullRecord d.desc,
            BitWhile.Runs e (fullReqVal y fr) (gateListsVal fr.allActions) (polyBd k (N + p))) ∧
          ∃ (V : Op (Fin d.n ⊕ Fin d.A_sz))
            (hi : Implements d.desc.circ (cleanEmb (Fin d.n ⊕ Fin d.A_sz) (Fin d.T_sz)) V),
            ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
              ∃ hd : DiamondLE (V * dataEmb N d.n (Fin d.A_sz))
                  (dataEmb N d.n (Fin d.A_sz) * U) ((1 / 2 : ℝ) ^ p),
                SimBounds C p ⟨d.n, Fin d.A_sz, Fin d.T_sz, d.desc.circ, V, d.dim_le, hi, hd⟩

end Interfaces

/-! ## Section 3: Bounded-Register Subprogram Calls (`callRunsProg`, `callRandProg`) and `lvSpec_for` -/

section SubprogramCalls

/-- Strict upper bound on all register indices referenced by an expression. -/
def exprMaxReg : Expr → ℕ
  | .const _ => 0
  | .emptyArr => 0
  | .var r => r + 1
  | .add e₁ e₂ => max (exprMaxReg e₁) (exprMaxReg e₂)
  | .sub e₁ e₂ => max (exprMaxReg e₁) (exprMaxReg e₂)
  | .mul e₁ e₂ => max (exprMaxReg e₁) (exprMaxReg e₂)
  | .div e₁ e₂ => max (exprMaxReg e₁) (exprMaxReg e₂)
  | .mod e₁ e₂ => max (exprMaxReg e₁) (exprMaxReg e₂)
  | .shiftL e₁ e₂ => max (exprMaxReg e₁) (exprMaxReg e₂)
  | .shiftR e₁ e₂ => max (exprMaxReg e₁) (exprMaxReg e₂)
  | .eq e₁ e₂ => max (exprMaxReg e₁) (exprMaxReg e₂)
  | .le e₁ e₂ => max (exprMaxReg e₁) (exprMaxReg e₂)
  | .get a i => max (exprMaxReg a) (exprMaxReg i)
  | .set a i v => max (exprMaxReg a) (max (exprMaxReg i) (exprMaxReg v))
  | .push a v => max (exprMaxReg a) (exprMaxReg v)
  | .len a => exprMaxReg a

/-- Strict upper bound on all register indices read or written by a statement. -/
def stmtMaxReg {rb : Bool} : Stmt rb → ℕ
  | .skip => 0
  | .assign dst e => max (dst + 1) (exprMaxReg e)
  | .seq s₁ s₂ => max (stmtMaxReg s₁) (stmtMaxReg s₂)
  | .ite cond t f => max (exprMaxReg cond) (max (stmtMaxReg t) (stmtMaxReg f))
  | .while cond body => max (exprMaxReg cond) (stmtMaxReg body)
  | .coin dst _ => dst + 1

/-- Clear registers `off + 0, ..., off + (n - 1)` to `.int 0`. -/
def clearRegs (off : ℕ) : ℕ → DetProg
  | 0 => .skip
  | n + 1 => .assign (off + n) (.const 0) ;; clearRegs off n

lemma clearRegs_mods (off n : ℕ) :
    ∀ r ∈ (clearRegs off n).mods, off ≤ r ∧ r < off + n := by
  induction n with
  | zero => intro r hr; simp [clearRegs, Stmt.mods] at hr
  | succ n ih =>
      intro r hr
      simp only [clearRegs, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
      rcases hr with rfl | hr
      · omega
      · have := ih r hr; omega

lemma clearRegs_spec (off n : ℕ) :
    DetSpec (clearRegs off n)
      (fun _ => True)
      (fun env env' =>
        (∀ k < n, env' (off + k) = .int 0) ∧
        (∀ r, r < off ∨ off + n ≤ r → env' r = env r))
      (fun _ => 3 * n + 1) := by
  induction n with
  | zero =>
      refine detSpec_weaken (detSpec_skip (fun _ => True)) (fun _ _ => trivial)
        (fun _ _ _ hp _ => ⟨fun _ hk => by omega, fun _ _ => by rw [hp]⟩) (fun _ _ => by omega)
  | succ n ih =>
      have h1 : DetSpec (.assign (off + n) (.const 0)) (fun _ => True)
          (fun env env₁ => env₁ = envSet env (off + n) (.int 0)) (fun _ => 2) :=
        detSpec_assign_const (off + n) (.const 0) (fun _ => True) (fun _ => .int 0) 2
          (fun _ _ => rfl) (fun _ _ => le_rfl)
      refine detSpec_weaken (detSpec_seq_const h1 ih (fun _ _ _ _ _ => trivial) ?_)
        (fun _ _ => trivial) (fun _ _ _ hp _ => hp) (fun _ _ => by omega)
      intro env env₁ env₂ _ he₁ ⟨hzero, hfr⟩ _ _
      refine ⟨fun k hk => ?_, fun r hr => ?_⟩
      · by_cases hlt : k < n
        · exact hzero k hlt
        · have heq : k = n := by omega
          rw [heq, hfr (off + n) (Or.inr le_rfl), he₁, envSet_self]
      · rw [hfr r (by omega), he₁, envSet_ne _ (by omega)]

/-- Splice a finite block `[off, off + M)` from `inner` into `base`, leaving all registers
outside `[off, off + M)` equal to `base`. -/
def envSpliceB (off M : ℕ) (base inner : ℕ → Val) (r : ℕ) : Val :=
  if off ≤ r ∧ r < off + M then inner (r - off) else base r

lemma envSpliceB_inner (off M : ℕ) (base inner : ℕ → Val) {k : ℕ} (hk : k < M) :
    envSpliceB off M base inner (k + off) = inner k := by
  simp only [envSpliceB]
  rw [if_pos (by omega), Nat.add_sub_cancel]

lemma envSpliceB_outer (off M : ℕ) (base inner : ℕ → Val) {r : ℕ}
    (hr : r < off ∨ off + M ≤ r) : envSpliceB off M base inner r = base r := by
  simp only [envSpliceB]
  rw [if_neg (by omega)]

lemma envSpliceB_envSet (off M : ℕ) (base inner : ℕ → Val) {dst : ℕ} (hdst : dst < M) (v : Val) :
    envSpliceB off M base (envSet inner dst v) =
      envSet (envSpliceB off M base inner) (dst + off) v := by
  funext r
  simp only [envSpliceB, envSet]
  by_cases h : off ≤ r ∧ r < off + M
  · rw [if_pos h]
    by_cases heq : r = dst + off
    · subst heq
      rw [if_pos (by omega), if_pos rfl]
    · rw [if_neg (by omega), if_neg heq, if_pos h]
  · rw [if_neg h, if_neg (by omega), if_neg h]

lemma envSpliceB_initEnv (off M : ℕ) (env : ℕ → Val) (inp : Val) (hM : 2 ≤ M)
    (hoff : env off = inp) (hzero : ∀ k, 1 ≤ k → k < M → env (off + k) = .int 0) :
    envSpliceB off M env (initEnv inp) = env := by
  funext r
  simp only [envSpliceB]
  split_ifs with h
  · by_cases h0 : r = off
    · subst h0; simp [initEnv, hoff]
    · have hk1 : 1 ≤ r - off := by omega
      have hkM : r - off < M := by omega
      have hne : r - off ≠ 0 := by omega
      simp only [initEnv, hne, ↓reduceIte]
      have hz := hzero (r - off) hk1 hkM
      rw [show off + (r - off) = r by omega] at hz
      exact hz.symm
  · rfl

lemma evalExpr_shift_spliceB (off M : ℕ) (base inner : ℕ → Val) (e : Expr)
    (he : exprMaxReg e ≤ M) :
    evalExpr (envSpliceB off M base inner) (e.shift off) = evalExpr inner e := by
  induction e with
  | const _ => rfl
  | emptyArr => rfl
  | var r =>
      simp only [exprMaxReg] at he
      simp [Expr.shift, evalExpr, envSpliceB_inner off M base inner (k := r) (by omega)]
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [exprMaxReg, max_le_iff] at he
      simp only [Expr.shift, evalExpr, ih₁ he.1, ih₂ he.2]
  | sub e₁ e₂ ih₁ ih₂ =>
      simp only [exprMaxReg, max_le_iff] at he
      simp only [Expr.shift, evalExpr, ih₁ he.1, ih₂ he.2]
  | mul e₁ e₂ ih₁ ih₂ =>
      simp only [exprMaxReg, max_le_iff] at he
      simp only [Expr.shift, evalExpr, ih₁ he.1, ih₂ he.2]
  | div e₁ e₂ ih₁ ih₂ =>
      simp only [exprMaxReg, max_le_iff] at he
      simp only [Expr.shift, evalExpr, ih₁ he.1, ih₂ he.2]
  | mod e₁ e₂ ih₁ ih₂ =>
      simp only [exprMaxReg, max_le_iff] at he
      simp only [Expr.shift, evalExpr, ih₁ he.1, ih₂ he.2]
  | shiftL e₁ e₂ ih₁ ih₂ =>
      simp only [exprMaxReg, max_le_iff] at he
      simp only [Expr.shift, evalExpr, ih₁ he.1, ih₂ he.2]
  | shiftR e₁ e₂ ih₁ ih₂ =>
      simp only [exprMaxReg, max_le_iff] at he
      simp only [Expr.shift, evalExpr, ih₁ he.1, ih₂ he.2]
  | eq e₁ e₂ ih₁ ih₂ =>
      simp only [exprMaxReg, max_le_iff] at he
      simp only [Expr.shift, evalExpr, ih₁ he.1, ih₂ he.2]
  | le e₁ e₂ ih₁ ih₂ =>
      simp only [exprMaxReg, max_le_iff] at he
      simp only [Expr.shift, evalExpr, ih₁ he.1, ih₂ he.2]
  | get a i iha ihi =>
      simp only [exprMaxReg, max_le_iff] at he
      simp only [Expr.shift, evalExpr, iha he.1, ihi he.2]
  | set a i v iha ihi ihv =>
      simp only [exprMaxReg, max_le_iff] at he
      simp only [Expr.shift, evalExpr, iha he.1, ihi he.2.1, ihv he.2.2]
  | push a v iha ihv =>
      simp only [exprMaxReg, max_le_iff] at he
      simp only [Expr.shift, evalExpr, iha he.1, ihv he.2]
  | len a iha =>
      simp only [exprMaxReg] at he
      simp only [Expr.shift, evalExpr, iha he]

private def cfgLiftDetB (off M : ℕ) (base : ℕ → Val) (c : Cfg false) : Cfg false :=
  ⟨envSpliceB off M base c.env, c.todo.map (Stmt.shift off), c.cost⟩

private lemma stepDet_maxReg {M : ℕ} {c : Cfg false}
    (hc : ∀ s ∈ c.todo, stmtMaxReg s ≤ M) :
    ∀ s ∈ (stepDet c).todo, stmtMaxReg s ≤ M := by
  cases c with
  | mk env todo cost =>
    cases todo with
    | nil => intro s hs; simp [stepDet] at hs
    | cons s rest =>
      have hsM : stmtMaxReg s ≤ M := hc s List.mem_cons_self
      have hrest : ∀ s' ∈ rest, stmtMaxReg s' ≤ M := fun s' h => hc s' (List.mem_cons_of_mem _ h)
      cases s with
      | skip => exact hrest
      | assign dst e => exact hrest
      | seq s₁ s₂ =>
          simp only [stmtMaxReg, max_le_iff] at hsM
          intro s' hs'
          simp only [stepDet, List.mem_cons] at hs'
          rcases hs' with rfl | rfl | hr
          · exact hsM.1
          · exact hsM.2
          · exact hrest s' hr
      | ite cond t f =>
          simp only [stmtMaxReg, max_le_iff] at hsM
          intro s' hs'
          simp only [stepDet, List.mem_cons] at hs'
          rcases hs' with rfl | hr
          · split_ifs
            · exact hsM.2.1
            · exact hsM.2.2
          · exact hrest s' hr
      | «while» cond body =>
          simp only [stmtMaxReg, max_le_iff] at hsM
          intro s' hs'
          simp only [stepDet] at hs'
          split_ifs at hs'
          · simp only [List.mem_cons] at hs'
            rcases hs' with rfl | rfl | hr
            · exact hsM.2
            · simp only [stmtMaxReg, max_le_iff]; exact hsM
            · exact hrest s' hr
          · exact hrest s' hs'
      | coin _ h => nomatch h

private lemma stepDet_cfgLiftDetB (off M : ℕ) (base : ℕ → Val) (c : Cfg false)
    (hc : ∀ s ∈ c.todo, stmtMaxReg s ≤ M) :
    stepDet (cfgLiftDetB off M base c) = cfgLiftDetB off M base (stepDet c) := by
  cases c with
  | mk env todo cost =>
    cases todo with
    | nil => rfl
    | cons s rest =>
      have hsM : stmtMaxReg s ≤ M := hc s List.mem_cons_self
      cases s with
      | skip => rfl
      | assign dst e =>
          simp only [stmtMaxReg, max_le_iff] at hsM
          simp only [cfgLiftDetB, List.map_cons, Stmt.shift, stepDet,
            evalExpr_shift_spliceB off M base env e hsM.2]
          rw [envSpliceB_envSet off M base env (by omega)]
      | seq s₁ s₂ => rfl
      | ite cond t f =>
          simp only [stmtMaxReg, max_le_iff] at hsM
          simp only [cfgLiftDetB, List.map_cons, Stmt.shift, stepDet,
            evalExpr_shift_spliceB off M base env cond hsM.1]
          split_ifs <;> rfl
      | «while» cond body =>
          simp only [stmtMaxReg, max_le_iff] at hsM
          simp only [cfgLiftDetB, List.map_cons, Stmt.shift, stepDet,
            evalExpr_shift_spliceB off M base env cond hsM.1]
          split_ifs <;> rfl
      | coin _ h => nomatch h

private lemma stepDet_iter_cfgLiftDetB (off M : ℕ) (base : ℕ → Val) (n : ℕ) (c : Cfg false)
    (hc : ∀ s ∈ c.todo, stmtMaxReg s ≤ M) :
    stepDet^[n] (cfgLiftDetB off M base c) = cfgLiftDetB off M base (stepDet^[n] c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        stepDet_cfgLiftDetB off M base c hc, ih (stepDet c) (stepDet_maxReg hc)]

/-- Call any deterministic `BitWhile.Runs` program `p` (even if `p` assumes clean `initEnv`
zeros above reg `0`) by clearing `[off, off + max 2 (stmtMaxReg p))` before running `p.shift off`. -/
def callRunsProg (p : DetProg) (argReg dstReg off : ℕ) : DetProg :=
  clearRegs off (max 2 (stmtMaxReg p)) ;;
  .assign off (.var argReg) ;;
  p.shift off ;;
  .assign dstReg (.var (off + 1))

lemma mem_mods_callRunsProg {p : DetProg} {argReg dstReg off r : ℕ}
    (hr : r ∈ (callRunsProg p argReg dstReg off).mods) :
    r = dstReg ∨ off ≤ r := by
  simp only [callRunsProg, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with hc | rfl | hp | rfl
  · exact Or.inr (clearRegs_mods off _ r hc).1
  · exact Or.inr le_rfl
  · exact Or.inr (mem_mods_shift hp)
  · exact Or.inl rfl

theorem callRunsProg_spec {p : DetProg} {inp out : Val} {B : ℕ}
    (hp : BitWhile.Runs p inp out B) (argReg dstReg off : ℕ) (harg : argReg < off) :
    DetSpec (callRunsProg p argReg dstReg off)
      (fun env => env argReg = inp)
      (fun env env' => env' dstReg = out ∧ ∀ r < off, r ≠ dstReg → env' r = env r)
      (fun _ => 3 * max 2 (stmtMaxReg p) + 4 + inp.bitLen + B + out.bitLen) := by
  set M := max 2 (stmtMaxReg p) with hMdef
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMp : stmtMaxReg p ≤ M := le_max_right _ _
  have hRunShift : DetSpec (p.shift off)
      (fun env => env off = inp ∧ ∀ k, 1 ≤ k → k < M → env (off + k) = .int 0)
      (fun env env' => env' (off + 1) = out ∧ ∀ r < off, env' r = env r)
      (fun _ => B) := by
    intro env ⟨hoff, hzero⟩
    obtain ⟨n, hd, hout, hcost⟩ := hp
    have hinit : (⟨env, [p.shift off], 0⟩ : Cfg false) = cfgLiftDetB off M env (initCfg p inp) := by
      simp [cfgLiftDetB, initCfg, envSpliceB_initEnv off M env inp hM2 hoff hzero]
    have hmax : ∀ s ∈ (initCfg p inp).todo, stmtMaxReg s ≤ M := by
      intro s hs; simp only [initCfg, List.mem_singleton] at hs; subst hs; exact hMp
    refine ⟨n, ?_, ?_, ?_, ?_⟩
    · rw [hinit, stepDet_iter_cfgLiftDetB off M env n (initCfg p inp) hmax]
      change (stepDet^[n] (initCfg p inp)).todo.map (Stmt.shift off) = []
      rw [hd]; rfl
    · rw [hinit, stepDet_iter_cfgLiftDetB off M env n (initCfg p inp) hmax]
      refine ⟨?_, ?_⟩
      · change envSpliceB off M env (stepDet^[n] (initCfg p inp)).env (off + 1) = out
        rw [show off + 1 = 1 + off by omega, envSpliceB_inner off M env _ (by omega)]
        exact hout
      · intro r hr
        change envSpliceB off M env (stepDet^[n] (initCfg p inp)).env r = env r
        exact envSpliceB_outer off M env _ (Or.inl hr)
    · intro r hr
      have hfr := (stepDet_iter_frame n ⟨env, [p.shift off], 0⟩).2 r
      simp only [listMods_singleton] at hfr
      exact hfr hr
    · rw [hinit, stepDet_iter_cfgLiftDetB off M env n (initCfg p inp) hmax]
      exact hcost
  have h1 := clearRegs_spec off M
  have h2 : DetSpec (.assign off (.var argReg))
      (fun env => env argReg = inp ∧ ∀ k < M, env (off + k) = .int 0)
      (fun env env₁ => env₁ = envSet env off inp)
      (fun _ => inp.bitLen) :=
    detSpec_assign_const off (.var argReg) _ (fun _ => inp) inp.bitLen
      (fun env h => by simp [evalExpr, h.1])
      (fun env h => by simp [evalExpr, h.1])
  have h4 : DetSpec (.assign dstReg (.var (off + 1)))
      (fun env => env (off + 1) = out)
      (fun env env' => env' = envSet env dstReg out)
      (fun _ => out.bitLen) :=
    detSpec_assign_const dstReg (.var (off + 1)) _ (fun _ => out) out.bitLen
      (fun env h => by simp [evalExpr, h])
      (fun env h => by simp [evalExpr, h])
  have h34 : DetSpec (p.shift off ;; .assign dstReg (.var (off + 1)))
      (fun env => env off = inp ∧ ∀ k, 1 ≤ k → k < M → env (off + k) = .int 0)
      (fun env env' => env' dstReg = out ∧ ∀ r < off, r ≠ dstReg → env' r = env r)
      (fun _ => 1 + B + out.bitLen) :=
    detSpec_seq_const hRunShift h4 (fun _ _ _ hp _ => hp.1)
      (fun env env₁ env₂ _ ⟨_, hfr⟩ h4eq _ _ =>
        ⟨by rw [h4eq, envSet_self], fun r hr hne => by rw [h4eq, envSet_ne _ hne, hfr r hr]⟩)
  have h234 : DetSpec (.assign off (.var argReg) ;; p.shift off ;; .assign dstReg (.var (off + 1)))
      (fun env => env argReg = inp ∧ ∀ k < M, env (off + k) = .int 0)
      (fun env env' => env' dstReg = out ∧ ∀ r < off, r ≠ dstReg → env' r = env r)
      (fun _ => 1 + inp.bitLen + (1 + B + out.bitLen)) :=
    detSpec_seq_const h2 h34
      (fun env env₁ ⟨_, hz⟩ h2eq _ =>
        ⟨by rw [h2eq, envSet_self], fun k hk1 hkM => by
          rw [h2eq, envSet_ne _ (by omega)]; exact hz k hkM⟩)
      (fun env env₁ env₂ _ h2eq ⟨hout, hfr⟩ _ _ =>
        ⟨hout, fun r hr hne => by rw [hfr r hr hne, h2eq, envSet_ne _ (by omega)]⟩)
  have hAll : DetSpec (callRunsProg p argReg dstReg off)
      (fun env => env argReg = inp)
      (fun env env' => env' dstReg = out ∧ ∀ r < off, r ≠ dstReg → env' r = env r)
      (fun _ => 1 + (3 * M + 1) + (1 + inp.bitLen + (1 + B + out.bitLen))) :=
    detSpec_seq_const
      (detSpec_weaken (Pre' := fun env => env argReg = inp) h1
        (fun _ _ => trivial) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
      h234
      (fun env env₁ hargEq ⟨hz, hfr⟩ _ =>
        ⟨by rw [hfr argReg (Or.inl harg), hargEq], hz⟩)
      (fun env env₁ env₂ _ ⟨_, hfr1⟩ ⟨hout, hfr2⟩ _ _ =>
        ⟨hout, fun r hr hne => by rw [hfr2 r hr hne, hfr1 r (Or.inl hr)]⟩)
  exact detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => by omega)

/-- Wrap any `BitWhile.Runs`-certified deterministic program `p` inside `Gen`. -/
def Gen.ofRunsProg {Γ : GenCtx} {arg out : Γ.X → Val} (p : DetProg) (B : Γ.X → ℕ)
    (gArg : Gen Γ arg) (hB : Small Γ B)
    (hRuns : ∀ x, BitWhile.Runs p (arg x) (out x) (B x)) : Gen Γ out :=
  Gen.ofSmallSpec (callProg gArg.prog 0 2 4 ;; callRunsProg p 2 1 4) (by
    rcases gArg.spec_exists with ⟨ka, hka⟩
    have hOutSmall : Small Γ (fun x => (out x).bitLen) :=
      Small.mono (Small.add gArg.small (Small.of_le_mul 2 hB (fun _ => le_rfl)))
        (fun x => (hRuns x).bitLen_out_le_tight)
    let B₁ : Γ.X → ℕ := fun x =>
      2 + (Γ.input x).bitLen + polyBd ka (Γ.size x) + (arg x).bitLen
    let B₂ : Γ.X → ℕ := fun x =>
      3 * max 2 (stmtMaxReg p) + 4 + (arg x).bitLen + B x + (out x).bitLen
    have hB₁ : Small Γ B₁ :=
      Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨ka, fun _ => le_rfl⟩) gArg.small
    have hB₂ : Small Γ B₂ :=
      Small.add (Small.add (Small.add (Small.const (3 * max 2 (stmtMaxReg p) + 4)) gArg.small) hB)
        hOutSmall
    refine ⟨fun x => 1 + B₁ x + B₂ x, Small.add (Small.add (Small.const 1) hB₁) hB₂, fun x => ?_⟩
    exact detSpec_seq_const (callProg_spec (hka x) 0 2 4)
      (callRunsProg_spec (hRuns x) 2 1 4 (by omega))
      (fun _ _ _ hp _ => hp.1)
      (fun _ _ _ _ _ hp₂ _ _ => hp₂.1))

/-! ### Bounded-register shift and call rule for `RandomProg` -/

private def cfgLiftRandB (off M : ℕ) (base : ℕ → Val) (c : Cfg true) : Cfg true :=
  ⟨envSpliceB off M base c.env, c.todo.map (Stmt.shift off), c.cost⟩

private lemma stepRand_maxReg {M : ℕ} {c d : Cfg true}
    (hc : ∀ s ∈ c.todo, stmtMaxReg s ≤ M) (hd : (stepRand c).inSupp d) :
    ∀ s ∈ d.todo, stmtMaxReg s ≤ M := by
  cases c with
  | mk env todo cost =>
    cases todo with
    | nil =>
        rw [stepRand_done (c := ⟨env, [], cost⟩) rfl, FDist.inSupp_dirac] at hd; subst hd
        intro s hs; simp at hs
    | cons s rest =>
      have hsM : stmtMaxReg s ≤ M := hc s List.mem_cons_self
      have hrest : ∀ s' ∈ rest, stmtMaxReg s' ≤ M := fun s' h => hc s' (List.mem_cons_of_mem _ h)
      cases s with
      | skip =>
          simp only [stepRand, FDist.inSupp_dirac] at hd; subst hd; exact hrest
      | assign dst e =>
          simp only [stepRand, FDist.inSupp_dirac] at hd; subst hd; exact hrest
      | seq s₁ s₂ =>
          simp only [stmtMaxReg, max_le_iff] at hsM
          simp only [stepRand, FDist.inSupp_dirac] at hd; subst hd
          intro s' hs'
          simp only [List.mem_cons] at hs'
          rcases hs' with rfl | rfl | hr
          · exact hsM.1
          · exact hsM.2
          · exact hrest s' hr
      | ite cond t f =>
          simp only [stmtMaxReg, max_le_iff] at hsM
          simp only [stepRand, FDist.inSupp_dirac] at hd; subst hd
          intro s' hs'
          simp only [List.mem_cons] at hs'
          rcases hs' with rfl | hr
          · split_ifs
            · exact hsM.2.1
            · exact hsM.2.2
          · exact hrest s' hr
      | «while» cond body =>
          simp only [stmtMaxReg, max_le_iff] at hsM
          simp only [stepRand] at hd
          split_ifs at hd <;> rw [FDist.inSupp_dirac] at hd <;> subst hd
          · intro s' hs'
            simp only [List.mem_cons] at hs'
            rcases hs' with rfl | rfl | hr
            · exact hsM.2
            · simp only [stmtMaxReg, max_le_iff]; exact hsM
            · exact hrest s' hr
          · exact hrest
      | coin dst _ =>
          simp only [stepRand, FDist.inSupp_coin] at hd
          rcases hd with rfl | rfl <;> exact hrest

private lemma stepRand_E_enn_cfgLiftRandB (off M : ℕ) (base : ℕ → Val) (c : Cfg true)
    (hc : ∀ s ∈ c.todo, stmtMaxReg s ≤ M) (f : Cfg true → ENNReal) :
    (stepRand (cfgLiftRandB off M base c)).E_enn f =
      (stepRand c).E_enn (fun d => f (cfgLiftRandB off M base d)) := by
  cases c with
  | mk env todo cost =>
    cases todo with
    | nil => simp [cfgLiftRandB, stepRand, FDist.E_enn_dirac]
    | cons s rest =>
      have hsM : stmtMaxReg s ≤ M := hc s List.mem_cons_self
      cases s with
      | skip =>
          simp [cfgLiftRandB, Stmt.shift, stepRand, FDist.E_enn_dirac]
      | assign dst e =>
          simp only [stmtMaxReg, max_le_iff] at hsM
          simp only [cfgLiftRandB, List.map_cons, Stmt.shift, stepRand,
            evalExpr_shift_spliceB off M base env e hsM.2, FDist.E_enn_dirac]
          rw [envSpliceB_envSet off M base env (by omega)]
      | seq s₁ s₂ =>
          simp [cfgLiftRandB, Stmt.shift, stepRand, FDist.E_enn_dirac]
      | ite cond t f' =>
          simp only [stmtMaxReg, max_le_iff] at hsM
          simp only [cfgLiftRandB, List.map_cons, Stmt.shift, stepRand,
            evalExpr_shift_spliceB off M base env cond hsM.1, FDist.E_enn_dirac]
          split_ifs <;> rfl
      | «while» cond body =>
          simp only [stmtMaxReg, max_le_iff] at hsM
          simp only [cfgLiftRandB, List.map_cons, Stmt.shift, stepRand,
            evalExpr_shift_spliceB off M base env cond hsM.1]
          split_ifs <;> simp [FDist.E_enn_dirac, Stmt.shift]
      | coin dst _ =>
          simp only [stmtMaxReg] at hsM
          simp only [cfgLiftRandB, List.map_cons, Stmt.shift, stepRand, FDist.E_enn_coin]
          rw [envSpliceB_envSet off M base env (by omega),
              envSpliceB_envSet off M base env (by omega)]

private lemma runCfg_E_enn_cfgLiftRandB (off M : ℕ) (base : ℕ → Val) (n : ℕ) (c : Cfg true)
    (hc : ∀ s ∈ c.todo, stmtMaxReg s ≤ M) (f : Cfg true → ENNReal) :
    (runCfg n (cfgLiftRandB off M base c)).E_enn f =
      (runCfg n c).E_enn (fun d => f (cfgLiftRandB off M base d)) := by
  induction n generalizing c with
  | zero => simp [runCfg, FDist.E_enn_dirac]
  | succ n ih =>
      rw [runCfg_E_enn_succ_left, runCfg_E_enn_succ_left, stepRand_E_enn_cfgLiftRandB off M base c hc]
      refine (stepRand c).E_enn_congr fun d hd => ?_
      exact ih d (stepRand_maxReg hc hd)

private lemma haltE_cfgLiftRandB (off M : ℕ) (base : ℕ → Val) (c : Cfg true)
    (hc : ∀ s ∈ c.todo, stmtMaxReg s ≤ M) (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE (cfgLiftRandB off M base c) f =
      haltE c (fun env k => f (envSpliceB off M base env) k) := by
  unfold haltE haltE_le
  refine iSup_congr fun n => ?_
  rw [runCfg_E_enn_cfgLiftRandB off M base n c hc]
  refine (runCfg n c).E_enn_congr fun d _ => ?_
  have hdone : (cfgLiftRandB off M base d).done ↔ d.done := by
    simp [cfgLiftRandB, Cfg.done]
  by_cases hd : d.done
  · rw [if_pos (hdone.mpr hd), if_pos hd]; rfl
  · rw [if_neg (mt hdone.mp hd), if_neg hd]

/-- Call any Las Vegas `RandomProg` `p` specified via `(termProb, expectedCost, haltProb)`
by clearing `[off, off + max 2 (stmtMaxReg p))` before running `p.shift off`. -/
def callRandProg (p : RandomProg) (argReg dstReg off : ℕ) : RandomProg :=
  (clearRegs off (max 2 (stmtMaxReg p))).lift ;;
  .assign off (.var argReg) ;;
  p.shift off ;;
  .assign dstReg (.var (off + 1))

lemma mem_mods_callRandProg {p : RandomProg} {argReg dstReg off r : ℕ}
    (hr : r ∈ (callRandProg p argReg dstReg off).mods) :
    r = dstReg ∨ off ≤ r := by
  simp only [callRandProg, Stmt.mods, Stmt.mods_lift, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with hc | rfl | hp | rfl
  · exact Or.inr (clearRegs_mods off _ r hc).1
  · exact Or.inr le_rfl
  · exact Or.inr (mem_mods_shift hp)
  · exact Or.inl rfl

theorem callRandProg_spec {p : RandomProg} {inp : Val} {B : ENNReal}
    {Q : Val → Prop} {B_out : ℕ}
    (hterm : termProb p inp = 1)
    (hcost : expectedCost p inp ≤ B)
    (hpost : ∀ y, 0 < haltProb p inp y → Q y ∧ y.bitLen ≤ B_out)
    (argReg dstReg off : ℕ) (harg : argReg < off) :
    LVSpec (callRandProg p argReg dstReg off)
      (fun env => env argReg = inp)
      (fun env env' => Q (env' dstReg) ∧ (env' dstReg).bitLen ≤ B_out ∧
        ∀ r < off, r ≠ dstReg → env' r = env r)
      (fun _ => (3 * max 2 (stmtMaxReg p) + 4 + inp.bitLen + B_out : ENNReal) + B) := by
  set M := max 2 (stmtMaxReg p) with hMdef
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMp : stmtMaxReg p ≤ M := le_max_right _ _
  have hShift : LVSpec (p.shift off)
      (fun env => env off = inp ∧ ∀ k, 1 ≤ k → k < M → env (off + k) = .int 0)
      (fun env env' => Q (env' (off + 1)) ∧ (env' (off + 1)).bitLen ≤ B_out ∧
        ∀ r < off, env' r = env r)
      (fun _ => B) := by
    intro env ⟨hoff, hzero⟩
    have hinit : (⟨env, [p.shift off], 0⟩ : Cfg true) = cfgLiftRandB off M env (initCfg p inp) := by
      simp [cfgLiftRandB, initCfg, envSpliceB_initEnv off M env inp hM2 hoff hzero]
    have hmax : ∀ s ∈ (initCfg p inp).todo, stmtMaxReg s ≤ M := by
      intro s hs; simp only [initCfg, List.mem_singleton] at hs; subst hs; exact hMp
    have htp : termProb_env (p.shift off) env = 1 := by
      unfold termProb_env
      rw [hinit, haltE_cfgLiftRandB off M env (initCfg p inp) hmax]
      change termProb_env p (initEnv inp) = 1
      rwa [← termProb_eq_termProb_env]
    refine ⟨htp, ?_, ?_⟩
    · intro env' hreach
      refine ⟨?_, reachHalted_frame hreach⟩
      rw [reachHalted_iff_haltE_pos, hinit, haltE_cfgLiftRandB off M env (initCfg p inp) hmax] at hreach
      change 0 < haltE ⟨initEnv inp, [p], 0⟩
        (fun env₁ _ => by classical exact if envSpliceB off M env env₁ = env' then 1 else 0) at hreach
      rw [haltE_pos_iff_reach] at hreach
      obtain ⟨n, c, hc, hd, hpos⟩ := hreach
      have henvEq : envSpliceB off M env c.env = env' := by
        by_contra hne
        simp [hne] at hpos
      have hhalt : 0 < haltProb p inp (c.env 1) :=
        (haltProb_pos_iff p inp (c.env 1)).mpr ⟨c.env, ⟨n, c, hc, hd, rfl⟩, rfl⟩
      have hQ := hpost (c.env 1) hhalt
      have hout1 : env' (off + 1) = c.env 1 := by
        rw [← henvEq, show off + 1 = 1 + off by omega, envSpliceB_inner off M env c.env (k := 1) (by omega)]
      refine ⟨by rw [hout1]; exact hQ.1, by rw [hout1]; exact hQ.2, fun r hr => ?_⟩
      rw [← henvEq]
      exact envSpliceB_outer off M env c.env (Or.inl hr)
    · rw [expectedCost_env_eq_haltE (p.shift off) env htp, hinit,
        haltE_cfgLiftRandB off M env (initCfg p inp) hmax]
      have htp0 : termProb_env p (initEnv inp) = 1 := by
        rwa [← termProb_eq_termProb_env]
      change haltE ⟨initEnv inp, [p], 0⟩ (fun _ k => (k : ENNReal)) ≤ B
      rw [← expectedCost_env_eq_haltE p (initEnv inp) htp0]
      exact hcost
  have h1 : LVSpec (clearRegs off M).lift (fun _ => True)
      (fun env env' =>
        (∀ k < M, env' (off + k) = .int 0) ∧
        (∀ r, r < off ∨ off + M ≤ r → env' r = env r))
      (fun _ => ((3 * M + 1 : ℕ) : ENNReal)) :=
    lvSpec_of_det (clearRegs_spec off M)
  have h2 : LVSpec (.assign off (.var argReg))
      (fun env => env argReg = inp ∧ ∀ k < M, env (off + k) = .int 0)
      (fun env env₁ => env₁ = envSet env off inp)
      (fun _ => (inp.bitLen : ENNReal)) :=
    lvSpec_of_det (detSpec_assign_const off (.var argReg) _ (fun _ => inp) inp.bitLen
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1]))
  have h4 : LVSpec (.assign dstReg (.var (off + 1)))
      (fun env => Q (env (off + 1)) ∧ (env (off + 1)).bitLen ≤ B_out)
      (fun env env' => env' = envSet env dstReg (env (off + 1)))
      (fun _ => (B_out : ENNReal)) :=
    lvSpec_of_det (detSpec_assign_const dstReg (.var (off + 1)) _ (fun env => env (off + 1)) B_out
      (fun _ _ => rfl) (fun env h => by simp [evalExpr]; exact h.2))
  have h34 : LVSpec (p.shift off ;; .assign dstReg (.var (off + 1)))
      (fun env => env off = inp ∧ ∀ k, 1 ≤ k → k < M → env (off + k) = .int 0)
      (fun env env' => Q (env' dstReg) ∧ (env' dstReg).bitLen ≤ B_out ∧
        ∀ r < off, r ≠ dstReg → env' r = env r)
      (fun _ => 1 + B + (B_out : ENNReal)) :=
    lvSpec_seq_const hShift h4
      (fun _ _ _ hp _ => ⟨hp.1, hp.2.1⟩)
      (fun env env₁ env₂ _ ⟨hQ, hbl, hfr⟩ h4eq _ _ =>
        ⟨by rw [h4eq, envSet_self]; exact hQ,
         by rw [h4eq, envSet_self]; exact hbl,
         fun r hr hne => by rw [h4eq, envSet_ne _ hne, hfr r hr]⟩)
      (fun _ _ _ _ _ => le_rfl)
  have h234 : LVSpec (.assign off (.var argReg) ;; p.shift off ;; .assign dstReg (.var (off + 1)))
      (fun env => env argReg = inp ∧ ∀ k < M, env (off + k) = .int 0)
      (fun env env' => Q (env' dstReg) ∧ (env' dstReg).bitLen ≤ B_out ∧
        ∀ r < off, r ≠ dstReg → env' r = env r)
      (fun _ => 1 + (inp.bitLen : ENNReal) + (1 + B + (B_out : ENNReal))) :=
    lvSpec_seq_const h2 h34
      (fun env env₁ ⟨_, hz⟩ h2eq _ =>
        ⟨by rw [h2eq, envSet_self], fun k hk1 hkM => by
          rw [h2eq, envSet_ne _ (by omega)]; exact hz k hkM⟩)
      (fun env env₁ env₂ _ h2eq ⟨hQ, hbl, hfr⟩ _ _ =>
        ⟨hQ, hbl, fun r hr hne => by rw [hfr r hr hne, h2eq, envSet_ne _ (by omega)]⟩)
      (fun _ _ _ _ _ => le_rfl)
  have hAll : LVSpec (callRandProg p argReg dstReg off)
      (fun env => env argReg = inp)
      (fun env env' => Q (env' dstReg) ∧ (env' dstReg).bitLen ≤ B_out ∧
        ∀ r < off, r ≠ dstReg → env' r = env r)
      (fun _ => 1 + ((3 * M + 1 : ℕ) : ENNReal) +
        (1 + (inp.bitLen : ENNReal) + (1 + B + (B_out : ENNReal)))) :=
    lvSpec_seq_const
      (lvSpec_weaken (Pre' := fun env => env argReg = inp) h1
        (fun _ _ => trivial) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
      h234
      (fun env env₁ hargEq ⟨hz, hfr⟩ _ =>
        ⟨by rw [hfr argReg (Or.inl harg), hargEq], hz⟩)
      (fun env env₁ env₂ _ ⟨_, hfr1⟩ ⟨hQ, hbl, hfr2⟩ _ _ =>
        ⟨hQ, hbl, fun r hr hne => by rw [hfr2 r hr hne, hfr1 r (Or.inl hr)]⟩)
      (fun _ _ _ _ _ => le_rfl)
  refine lvSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) fun _ _ => ?_
  exact le_of_eq (by push_cast; ring)

/-! ### Counted Las Vegas `for` loop (`progForR`, `lvSpec_for`) -/

/-- Counted Las Vegas `for` loop running `body` for `i = 0, ..., n - 1`. -/
def progForR (iReg nReg : ℕ) (body : RandomProg) : RandomProg :=
  .assign iReg (.const 0) ;;
  .while (.le (.add (.var iReg) (.const 1)) (.var nReg))
    (body ;; .assign iReg (.add (.var iReg) (.const 1)))

lemma progForR_mods (iReg nReg : ℕ) (body : RandomProg) :
    (progForR iReg nReg body).mods = {iReg} ∪ body.mods := by
  simp [progForR, Stmt.mods, Finset.union_comm, Finset.union_left_comm]

private lemma lvSpec_while_counted (cond : Expr) (step : RandomProg) (n : ℕ)
    (Inv : ℕ → (ℕ → Val) → Prop) (C_g : ℕ) (B_step : ENNReal)
    (hCondTrue : ∀ i < n, ∀ env, Inv i env →
      (evalExpr env cond).1.toBool = true ∧ (evalExpr env cond).2 ≤ C_g)
    (hCondFalse : ∀ env, Inv n env →
      (evalExpr env cond).1.toBool = false ∧ (evalExpr env cond).2 ≤ C_g)
    (hStep : ∀ i < n, LVSpec step (Inv i) (fun _ env' => Inv (i + 1) env') (fun _ => B_step)) :
    ∀ m ≤ n, LVSpec (.while cond step) (Inv (n - m)) (fun _ env' => Inv n env')
      (fun _ => (C_g : ENNReal) + (m : ENNReal) * ((C_g : ENNReal) + B_step)) := by
  intro m
  induction m with
  | zero =>
      intro _ env hI
      simp only [Nat.sub_zero] at hI
      obtain ⟨hcf, hcg⟩ := hCondFalse env hI
      set L : RandomProg := .while cond step
      have hhalt : ∀ f : (ℕ → Val) → ℕ → ENNReal,
          haltE ⟨env, [L], 0⟩ f = f env (evalExpr env cond).2 := by
        intro f
        rw [haltE_step]
        simp only [L, stepRand, hcf, Bool.false_eq_true, ↓reduceIte, FDist.E_enn_dirac, zero_add]
        exact haltE_done (c := ⟨env, [], (evalExpr env cond).2⟩) rfl f
      have htp : termProb_env L env = 1 := by unfold termProb_env; rw [hhalt]
      refine ⟨htp, ?_, ?_⟩
      · intro env' hreach
        refine ⟨?_, reachHalted_frame hreach⟩
        rw [reachHalted_iff_haltE_pos, hhalt] at hreach
        have heq : env = env' := by by_contra hne; simp [hne] at hreach
        subst heq; exact hI
      · rw [expectedCost_env_eq_haltE L env htp, hhalt]
        simpa using (Nat.cast_le (α := ENNReal)).mpr hcg
  | succ m ih =>
      intro hm env hI
      have hlt : n - (m + 1) < n := by omega
      have hsucc : n - (m + 1) + 1 = n - m := by omega
      obtain ⟨hct, hcg⟩ := hCondTrue (n - (m + 1)) hlt env hI
      obtain ⟨htS, hpS, hcS⟩ := hStep (n - (m + 1)) hlt env hI
      have hIH := ih (by omega)
      set L : RandomProg := .while cond step
      have hUnroll : ∀ f : (ℕ → Val) → ℕ → ENNReal,
          haltE ⟨env, [L], 0⟩ f =
            haltE ⟨env, [step], 0⟩ (fun env₁ k₁ =>
              haltE ⟨env₁, [L], 0⟩ (fun env₂ k₂ => f env₂ (k₂ + (k₁ + (evalExpr env cond).2)))) := by
        intro f
        rw [haltE_step]
        simp only [L, stepRand, hct, ↓reduceIte, FDist.E_enn_dirac, zero_add]
        have hcfg1 : (⟨env, [step, L], (evalExpr env cond).2⟩ : Cfg true) =
            ((⟨env, [step], 0⟩ : Cfg true).addCost (evalExpr env cond).2).pushTodo [L] := by
          simp [Cfg.addCost, Cfg.pushTodo]
        rw [hcfg1, haltE_pushTodo, haltE_addCost]
        refine congrArg (haltE ⟨env, [step], 0⟩) ?_
        funext env₁ k₁
        have hcfg2 : (⟨env₁, [L], k₁ + (evalExpr env cond).2⟩ : Cfg true) =
            (⟨env₁, [L], 0⟩ : Cfg true).addCost (k₁ + (evalExpr env cond).2) := by
          simp [Cfg.addCost]
        rw [hcfg2, haltE_addCost]
      have htp : termProb_env L env = 1 := by
        unfold termProb_env
        rw [hUnroll]
        calc haltE ⟨env, [step], 0⟩ (fun env₁ _ => haltE ⟨env₁, [L], 0⟩ (fun _ _ => 1))
            = haltE ⟨env, [step], 0⟩ (fun _ _ => 1) := by
              refine haltE_congr_reach fun env₁ hr₁ _ => ?_
              have hI₁ : Inv (n - m) env₁ := hsucc ▸ (hpS env₁ hr₁).1
              exact (hIH env₁ hI₁).1
          _ = 1 := htS
      refine ⟨htp, ?_, ?_⟩
      · intro env₂ hreach
        refine ⟨?_, reachHalted_frame hreach⟩
        rw [reachHalted_iff_haltE_pos, hUnroll, haltE_pos_iff_reach] at hreach
        obtain ⟨n₁, c₁, hc₁, hd₁, hpos₂⟩ := hreach
        have hI₁ : Inv (n - m) c₁.env := hsucc ▸ (hpS c₁.env ⟨n₁, c₁, hc₁, hd₁, rfl⟩).1
        have hr₂ : ReachHalted L c₁.env env₂ := (reachHalted_iff_haltE_pos L c₁.env env₂).mpr hpos₂
        exact ((hIH c₁.env hI₁).2.1 env₂ hr₂).1
      · rw [expectedCost_env_eq_haltE L env htp, hUnroll]
        set B_rem : ENNReal := (C_g : ENNReal) + (m : ENNReal) * ((C_g : ENNReal) + B_step)
        have hinner : haltE ⟨env, [step], 0⟩ (fun env₁ k₁ =>
              haltE ⟨env₁, [L], 0⟩ (fun _ k₂ => ((k₂ + (k₁ + (evalExpr env cond).2) : ℕ) : ENNReal))) ≤
            haltE ⟨env, [step], 0⟩ (fun _ k₁ =>
              B_rem + ((k₁ : ENNReal) + ((evalExpr env cond).2 : ENNReal))) := by
          refine haltE_mono_reach fun env₁ hr₁ k₁ => ?_
          have hI₁ : Inv (n - m) env₁ := hsucc ▸ (hpS env₁ hr₁).1
          obtain ⟨htL, _, hcL⟩ := hIH env₁ hI₁
          have hcast : ∀ k₂ : ℕ, ((k₂ + (k₁ + (evalExpr env cond).2) : ℕ) : ENNReal) =
              (k₂ : ENNReal) + ((k₁ : ENNReal) + ((evalExpr env cond).2 : ENNReal)) := by
            intro k₂; push_cast; rfl
          simp_rw [hcast]
          rw [haltE_add]
          have hconst : haltE ⟨env₁, [L], 0⟩
              (fun _ _ => (k₁ : ENNReal) + ((evalExpr env cond).2 : ENNReal)) =
              (k₁ : ENNReal) + ((evalExpr env cond).2 : ENNReal) := by
            have h1 := haltE_const_mul ⟨env₁, [L], 0⟩
              ((k₁ : ENNReal) + ((evalExpr env cond).2 : ENNReal)) (fun _ _ => 1)
            have htL' : haltE ⟨env₁, [L], 0⟩ (fun _ _ => 1) = 1 := htL
            simpa [htL'] using h1
          rw [hconst, ← expectedCost_env_eq_haltE L env₁ htL]
          exact add_le_add hcL le_rfl
        have hconstG : haltE ⟨env, [step], 0⟩ (fun _ _ => ((evalExpr env cond).2 : ENNReal)) =
            ((evalExpr env cond).2 : ENNReal) := by
          have h1 := haltE_const_mul ⟨env, [step], 0⟩ ((evalExpr env cond).2 : ENNReal) (fun _ _ => 1)
          have htS' : haltE ⟨env, [step], 0⟩ (fun _ _ => 1) = 1 := htS
          simpa [htS'] using h1
        have hconstR : haltE ⟨env, [step], 0⟩ (fun _ _ => B_rem) = B_rem := by
          have h1 := haltE_const_mul ⟨env, [step], 0⟩ B_rem (fun _ _ => 1)
          have htS' : haltE ⟨env, [step], 0⟩ (fun _ _ => 1) = 1 := htS
          simpa [htS'] using h1
        calc haltE ⟨env, [step], 0⟩ (fun env₁ k₁ =>
                haltE ⟨env₁, [L], 0⟩ (fun _ k₂ => ((k₂ + (k₁ + (evalExpr env cond).2) : ℕ) : ENNReal)))
            ≤ haltE ⟨env, [step], 0⟩ (fun _ k₁ =>
                B_rem + ((k₁ : ENNReal) + ((evalExpr env cond).2 : ENNReal))) := hinner
          _ = B_rem + (expectedCost_env step env + ((evalExpr env cond).2 : ENNReal)) := by
              rw [haltE_add (f := fun _ _ => B_rem),
                haltE_add (f := fun _ k₁ => (k₁ : ENNReal)),
                hconstR, hconstG, ← expectedCost_env_eq_haltE step env htS]
          _ ≤ B_rem + (B_step + (C_g : ENNReal)) :=
              add_le_add le_rfl (add_le_add hcS (Nat.cast_le.mpr hcg))
          _ = (C_g : ENNReal) + ((m + 1 : ℕ) : ENNReal) * ((C_g : ENNReal) + B_step) := by
              dsimp only [B_rem]
              push_cast
              ring

/-- Counted Las Vegas `for` loop Hoare + expected-cost specification. -/
theorem lvSpec_for (iReg nReg n : ℕ) (body : RandomProg)
    (Inv : ℕ → (ℕ → Val) → Prop) (B_body : ENNReal)
    (hne : iReg ≠ nReg) (hi_notin : iReg ∉ body.mods) (hn_notin : nReg ∉ body.mods)
    (hInv_i : ∀ i env v, Inv i env → Inv i (envSet env iReg v))
    (hBody : ∀ i < n, LVSpec body
      (fun env => Inv i env ∧ env iReg = valOfNat i ∧ env nReg = valOfNat n)
      (fun _ env' => Inv (i + 1) env') (fun _ => B_body)) :
    LVSpec (progForR iReg nReg body)
      (fun env => Inv 0 env ∧ env nReg = valOfNat n)
      (fun _ env' => Inv n env' ∧ env' iReg = valOfNat n ∧ env' nReg = valOfNat n)
      (fun _ => (5 * n.size + 20 : ENNReal) +
        (n : ENNReal) * ((7 * n.size + 28 : ENNReal) + B_body)) := by
  set C_g := 5 * n.size + 17
  set C_inc := 2 * n.size + 10
  have h1sz : (1 : ℕ).size = 1 := by decide
  have hCond : ∀ i ≤ n, ∀ env, env iReg = valOfNat i → env nReg = valOfNat n →
      (evalExpr env (.le (.add (.var iReg) (.const 1)) (.var nReg))).1 =
        (if i + 1 ≤ n then .int 1 else .int 0) ∧
      (evalExpr env (.le (.add (.var iReg) (.const 1)) (.var nReg))).2 ≤ C_g := by
    intro i hi env hiE hnE
    have hisz : i.size ≤ n.size := Nat.size_le.mpr (lt_of_le_of_lt hi (Nat.size_le.mp le_rfl))
    have hi1sz : (i + 1).size ≤ n.size + 1 := by
      have h1 : i + 1 < 2 ^ (n.size + 1) := by
        have := Nat.size_le.mp (le_rfl : n.size ≤ n.size)
        rw [pow_succ, mul_two]; omega
      exact Nat.size_le.mpr h1
    simp only [evalExpr, hiE, hnE, valOfNat, Int.natAbs_one, h1sz]
    have hiff : ((i : ℤ) + 1 ≤ (n : ℤ)) ↔ i + 1 ≤ n := by omega
    refine ⟨by by_cases h : i + 1 ≤ n <;> simp [h, hiff], ?_⟩
    simp only [Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one, h1sz,
      show ((i : ℤ) + 1).natAbs = i + 1 by omega, C_g]
    omega
  have hStep' : ∀ i < n, LVSpec (body ;; .assign iReg (.add (.var iReg) (.const 1)))
      (fun env => Inv i env ∧ env iReg = valOfNat i ∧ env nReg = valOfNat n)
      (fun _ env' => Inv (i + 1) env' ∧ env' iReg = valOfNat (i + 1) ∧ env' nReg = valOfNat n)
      (fun _ => 1 + B_body + (C_inc : ENNReal)) := by
    intro i hi
    have hisz : i.size ≤ n.size := Nat.size_le.mpr (lt_of_lt_of_le hi (le_of_lt (Nat.size_le.mp le_rfl)))
    have hInc : LVSpec (.assign iReg (.add (.var iReg) (.const 1)))
        (fun env => Inv (i + 1) env ∧ env iReg = valOfNat i ∧ env nReg = valOfNat n)
        (fun env env' => Inv (i + 1) env' ∧ env' iReg = valOfNat (i + 1) ∧ env' nReg = valOfNat n)
        (fun _ => (C_inc : ENNReal)) :=
      lvSpec_of_det (detSpec_weaken
        (detSpec_assign_const iReg (.add (.var iReg) (.const 1))
          (fun env => Inv (i + 1) env ∧ env iReg = valOfNat i ∧ env nReg = valOfNat n)
          (fun _ => valOfNat (i + 1)) C_inc
          (fun env ⟨_, hiE, _⟩ => by simp [evalExpr, hiE, valOfNat])
          (fun env ⟨_, hiE, _⟩ => by
            simp only [evalExpr, hiE, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one,
              h1sz, C_inc]
            omega))
        (fun _ h => h)
        (fun env env' ⟨hI1, _, hnE⟩ heq _ => by
          rw [heq]
          exact ⟨hInv_i (i + 1) env _ hI1, envSet_self _ _ _, by rw [envSet_ne _ hne.symm, hnE]⟩)
        (fun _ _ => le_rfl))
    exact lvSpec_seq_const (hBody i hi) hInc
      (fun env env₁ ⟨_, hiE, hnE⟩ hI1 hfr =>
        ⟨hI1, by rw [hfr iReg hi_notin, hiE], by rw [hfr nReg hn_notin, hnE]⟩)
      (fun _ _ _ _ _ hp _ _ => hp)
      (fun _ _ _ _ _ => le_rfl)
  have hWhile := lvSpec_while_counted (.le (.add (.var iReg) (.const 1)) (.var nReg))
    (body ;; .assign iReg (.add (.var iReg) (.const 1))) n
    (fun i env => Inv i env ∧ env iReg = valOfNat i ∧ env nReg = valOfNat n)
    C_g (1 + B_body + (C_inc : ENNReal))
    (fun i hi env ⟨_, hiE, hnE⟩ => by
      obtain ⟨hv, hc⟩ := hCond i (le_of_lt hi) env hiE hnE
      rw [hv, if_pos (by omega)]; exact ⟨rfl, hc⟩)
    (fun env ⟨_, hiE, hnE⟩ => by
      obtain ⟨hv, hc⟩ := hCond n le_rfl env hiE hnE
      rw [hv, if_neg (by omega)]; exact ⟨rfl, hc⟩)
    hStep' n le_rfl
  rw [Nat.sub_self] at hWhile
  have hInit : LVSpec (.assign iReg (.const 0))
      (fun env => Inv 0 env ∧ env nReg = valOfNat n)
      (fun _ env₁ => Inv 0 env₁ ∧ env₁ iReg = valOfNat 0 ∧ env₁ nReg = valOfNat n)
      (fun _ => (2 : ENNReal)) :=
    lvSpec_of_det (detSpec_weaken
      (detSpec_assign_const iReg (.const 0)
        (fun env => Inv 0 env ∧ env nReg = valOfNat n) (fun _ => valOfNat 0) 2
        (fun _ _ => rfl) (fun _ _ => le_rfl))
      (fun _ h => h)
      (fun env env₁ ⟨hI0, hnE⟩ heq _ => by
        rw [heq]
        exact ⟨hInv_i 0 env _ hI0, envSet_self _ _ _, by rw [envSet_ne _ hne.symm, hnE]⟩)
      (fun _ _ => le_rfl))
  have hAll := lvSpec_seq_const hInit hWhile
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp) (fun _ _ _ _ _ => le_rfl)
  refine lvSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) fun _ _ => ?_
  have h1 : (1 : ENNReal) + 2 + (C_g : ENNReal) = 5 * (n.size : ENNReal) + 20 := by
    dsimp only [C_g]; push_cast; ring
  have h2 : (C_g : ENNReal) + (1 + B_body + (C_inc : ENNReal)) =
      (7 * (n.size : ENNReal) + 28) + B_body := by
    dsimp only [C_g, C_inc]; push_cast; ring
  rw [← add_assoc, h1, h2]

end SubprogramCalls

/-! ## Section 4: Deterministic Public-Setup Generator (`mkPublicLevelData`, `genPublicLevelData`) -/

section PublicSetup

/-- Context carrying a qubit count `q ≥ 4095` with size `2 ^ q`. -/
def qCtx : GenCtx where
  X := { q : ℕ // 4095 ≤ q }
  size x := 2 ^ x.1
  input x := valOfNat x.1
  ge x := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  small := ⟨1, fun x => by
    have hq : x.1 < 2 ^ x.1 := Nat.lt_two_pow_self
    have hsz : x.1.size ≤ x.1 := Nat.size_le.mpr hq
    simp only [bitLen_valOfNat, polyBd, pow_one]
    omega⟩

lemma small_q_in_qCtx : Small qCtx (fun x => x.1) :=
  Small.mono Small.size (fun x => le_of_lt Nat.lt_two_pow_self)

lemma small_kk_succ_in_qCtx : Small qCtx (fun x => Depth.kk x.1 + 1) :=
  Small.mono (Small.add small_q_in_qCtx (Small.const 1)) (fun x => kk_succ_le x.1)

lemma small_kk_in_qCtx : Small qCtx (fun x => Depth.kk x.1) :=
  Small.mono small_kk_succ_in_qCtx (fun _ => Nat.le_succ _)

-- Schedule generators over any context `Γ` given a generator `gq` for `q x` with `Small Γ q`.
section ScheduleGens

variable {Γ : GenCtx} {q : Γ.X → ℕ}

def genLL (gq : Gen Γ (fun x => valOfNat (q x))) :
    Gen Γ (fun x => valOfNat (Depth.LL (q x))) :=
  Gen.divNat (Gen.mulNat (Gen.constNat 49) gq) (Gen.constNat 100)

def genKK (gq : Gen Γ (fun x => valOfNat (q x))) :
    Gen Γ (fun x => valOfNat (Depth.kk (q x))) :=
  Gen.log2 (Gen.addNat (Gen.constNat 1) (Gen.divNat (genLL gq) (Gen.constNat 36)))

def genBexp (gq : Gen Γ (fun x => valOfNat (q x))) :
    Gen Γ (fun x => valOfNat (Depth.bexp (q x))) :=
  Gen.clog2 (Gen.natPow (Gen.addNat gq (Gen.constNat 1)) (Gen.constNat 5) (Small.const 5))

def genPre (gq : Gen Γ (fun x => valOfNat (q x))) {j : Γ.X → ℕ}
    (gj : Gen Γ (fun x => valOfNat (j x))) (hj : Small Γ j)
    (hkk : Small Γ (fun x => Depth.kk (q x))) :
    Gen Γ (fun x => valOfNat (Depth.pre (q x) (j x))) :=
  Gen.divNat
    (Gen.mulNat (genLL gq) (Gen.subNat (Gen.natPow (Gen.constNat 2) gj hj) (Gen.constNat 1)))
    (Gen.subNat (Gen.natPow (Gen.constNat 2) (genKK gq) hkk) (Gen.constNat 1))

def genUu (gq : Gen Γ (fun x => valOfNat (q x))) {j : Γ.X → ℕ}
    (gj : Gen Γ (fun x => valOfNat (j x))) (hj : Small Γ j)
    (hkk : Small Γ (fun x => Depth.kk (q x))) :
    Gen Γ (fun x => valOfNat (Depth.uu (q x) (j x))) :=
  Gen.congr
    (Gen.ite (Gen.ltNat gj (genKK gq))
      (Gen.subNat (genPre gq (Gen.addNat gj (Gen.constNat 1)) (Small.add hj (Small.const 1)) hkk)
        (genPre gq gj hj hkk))
      (Gen.subNat (Gen.subNat gq (genLL gq)) (genBexp gq)))
    (fun x => by simp only [Depth.uu, decide_eq_true_eq]; split_ifs <;> rfl)

def genFf {u : Γ.X → ℕ} (gu : Gen Γ (fun x => valOfNat (u x))) :
    Gen Γ (fun x => valOfNat (Depth.ff (u x))) :=
  Gen.addNat (Gen.constNat 8)
    (Gen.divNat (Gen.addNat (Gen.mulNat (Gen.constNat 9) gu) (Gen.constNat 13)) (Gen.constNat 14))

def genZexp (gq : Gen Γ (fun x => valOfNat (q x))) {j : Γ.X → ℕ}
    (gj : Gen Γ (fun x => valOfNat (j x))) (hj : Small Γ j)
    (hkk : Small Γ (fun x => Depth.kk (q x))) :
    Gen Γ (fun x => valOfNat (Depth.zexp (q x) (j x))) :=
  Gen.congr
    (Gen.ite (Gen.leNat gj (genKK gq))
      (Gen.subNat gq (genPre gq gj hj hkk))
      (genBexp gq))
    (fun x => by simp only [Depth.zexp, decide_eq_true_eq]; split_ifs <;> rfl)

def genUB (gq : Gen Γ (fun x => valOfNat (q x))) {h : Γ.X → ℕ}
    (gh : Gen Γ (fun x => valOfNat (h x)))
    (hkk : Small Γ (fun x => Depth.kk (q x))) :
    Gen Γ (fun x => valOfNat (Round.uB (q x) (h x))) :=
  genUu gq (Gen.subNat (genKK gq) gh)
    (Small.mono hkk (fun _ => Nat.sub_le _ _)) hkk

def genBB (gq : Gen Γ (fun x => valOfNat (q x))) {h : Γ.X → ℕ}
    (gh : Gen Γ (fun x => valOfNat (h x)))
    (hkk : Small Γ (fun x => Depth.kk (q x))) :
    Gen Γ (fun x => valOfNat (Round.bB (q x) (h x))) :=
  genZexp gq (Gen.subNat (Gen.addNat (genKK gq) (Gen.constNat 1)) gh)
    (Small.mono (Small.add hkk (Small.const 1)) (fun _ => Nat.sub_le _ _)) hkk

def genAExp (gq : Gen Γ (fun x => valOfNat (q x))) {j : Γ.X → ℕ}
    (gj : Gen Γ (fun x => valOfNat (j x))) (hj : Small Γ j)
    (hkk : Small Γ (fun x => Depth.kk (q x))) :
    Gen Γ (fun x => valOfNat (Prop21.aExp (q x) (j x))) :=
  Gen.clog2 (Gen.natPow (genUu gq gj hj hkk) (Gen.constNat 2) (Small.const 2))

def genQSz (gq : Gen Γ (fun x => valOfNat (q x))) {j : Γ.X → ℕ}
    (gj : Gen Γ (fun x => valOfNat (j x))) (hj : Small Γ j)
    (hkk : Small Γ (fun x => Depth.kk (q x)))
    (ha : Small Γ (fun x => Prop21.aExp (q x) (j x))) :
    Gen Γ (fun x => valOfNat (Prop21.qSz (q x) (j x))) :=
  Gen.natPow (Gen.constNat 2) (genAExp gq gj hj hkk) ha

def genGExp (gq : Gen Γ (fun x => valOfNat (q x))) {j : Γ.X → ℕ}
    (gj : Gen Γ (fun x => valOfNat (j x))) (hj : Small Γ j)
    (hkk : Small Γ (fun x => Depth.kk (q x))) :
    Gen Γ (fun x => valOfNat (Prop21.gExp (q x) (j x))) :=
  let gu := genUu gq gj hj hkk
  Gen.subNat (Gen.subNat (Gen.mulNat (Gen.constNat 2) gu) (genFf gu))
    (Gen.mulNat (Gen.constNat 2) (genAExp gq gj hj hkk))

def genMgrp (gq : Gen Γ (fun x => valOfNat (q x))) {j : Γ.X → ℕ}
    (gj : Gen Γ (fun x => valOfNat (j x))) (hj : Small Γ j)
    (hkk : Small Γ (fun x => Depth.kk (q x)))
    (hg : Small Γ (fun x => Prop21.gExp (q x) (j x))) :
    Gen Γ (fun x => valOfNat (Prop21.Mgrp (q x) (j x))) :=
  Gen.natPow (Gen.constNat 2) (genGExp gq gj hj hkk) hg

def genHtr (gq : Gen Γ (fun x => valOfNat (q x))) {j : Γ.X → ℕ}
    (gj : Gen Γ (fun x => valOfNat (j x))) (hj : Small Γ j)
    (hkk : Small Γ (fun x => Depth.kk (q x)))
    (hf : Small Γ (fun x => Depth.ff (Depth.uu (q x) (j x + 1))))
    (hfk : Small Γ (fun x => Depth.ff (Depth.uu (q x) (Depth.kk (q x))))) :
    Gen Γ (fun x => valOfNat (Prop21.Htr (q x) (j x))) :=
  Gen.congr
    (Gen.ite (Gen.eqVal (Gen.addNat gj (Gen.constNat 1)) (genKK gq))
      (Gen.mulNat (Gen.constNat 2)
        (Gen.natPow (Gen.constNat 2) (genFf (genUu gq (genKK gq) hkk hkk)) hfk))
      (Gen.natPow (Gen.constNat 2)
        (genFf (genUu gq (Gen.addNat gj (Gen.constNat 1)) (Small.add hj (Small.const 1)) hkk)) hf))
    (fun x => by
      unfold Prop21.Htr
      have hiff : (valOfNat (j x + 1) = valOfNat (Depth.kk (q x))) ↔ j x + 1 = Depth.kk (q x) :=
        ⟨fun h => valOfNat_inj h, congrArg valOfNat⟩
      by_cases h : j x + 1 = Depth.kk (q x)
      · simp [h]
      · simp [h, mt hiff.1 h])

def genHEv (gq : Gen Γ (fun x => valOfNat (q x))) {j : Γ.X → ℕ}
    (gj : Gen Γ (fun x => valOfNat (j x))) (hj : Small Γ j)
    (hkk : Small Γ (fun x => Depth.kk (q x)))
    (ha : Small Γ (fun x => Prop21.aExp (q x) (j x)))
    (hf : Small Γ (fun x => Depth.ff (Depth.uu (q x) (j x + 1))))
    (hfk : Small Γ (fun x => Depth.ff (Depth.uu (q x) (Depth.kk (q x))))) :
    Gen Γ (fun x => valOfNat (Prop21.hEv (q x) (j x))) :=
  let gqSz := genQSz gq gj hj hkk ha
  Gen.mulNat (genHtr gq gj hj hkk hf hfk)
    (Gen.addNat (Gen.mulNat gqSz gqSz) (Gen.addNat gqSz gqSz))

private lemma uu_le_q_aux {q : ℕ} (hq : 4095 ≤ q) (j : ℕ) : Depth.uu q j ≤ q := by
  unfold Depth.uu
  split_ifs with hlt
  · have h1 : Depth.pre q (j + 1) ≤ Depth.LL q := by
      rw [← Depth.pre_kk hq]
      exact Depth.pre_mono q (by omega)
    have h2 := Depth.LL_le q
    omega
  · omega

private lemma lamSqDenExpC_le {q : ℕ} (hq : 4095 ≤ q) (i : ℕ) :
    lamSqDenExpC (Depth.uu q) i ≤ 20 + 2 * i * (q + 16) := by
  induction i with
  | zero => simp [lamSqDenExpC]
  | succ i ih =>
      simp only [lamSqDenExpC]
      have hff : Depth.ff (Depth.uu q i) ≤ q + 16 := by
        have := Depth.ff_lt (Depth.uu q i)
        have := uu_le_q_aux hq i
        omega
      have hstep : 2 * Depth.ff (Depth.uu q i) - Depth.uu q i - 4 ≤ 2 * (q + 16) := by omega
      have hmul : 2 * (i + 1) * (q + 16) = 2 * i * (q + 16) + 2 * (q + 16) := by ring
      omega

private lemma ww4Card_le {q : ℕ} (hq : 4095 ≤ q) (i : ℕ) :
    ww4Card (gridExpC q) (Round.hcL q) (Round.jcL q) i ≤
      gridExpC q + 1 + i * (2 * q + 10) := by
  induction i with
  | zero => simp [ww4Card]
  | succ i ih =>
      have hhc : Round.hcL q i + Round.jcL q i = Depth.uu q (Depth.kk q - i) :=
        Round.hc_add_jc hq i
      have hu := uu_le_q_aux hq (Depth.kk q - i)
      simp only [ww4Card]
      have hmul : (i + 1) * (2 * q + 10) = i * (2 * q + 10) + (2 * q + 10) := by ring
      omega

/-- Computable `concWorkC` generator over any context `Γ` with `4095 ≤ q x` and `Small Γ q`. -/
def genConcWorkC (gq : Gen Γ (fun x => valOfNat (q x)))
    (hq4095 : ∀ x, 4095 ≤ q x) (hqSmall : Small Γ q) :
    Gen Γ (fun x => valOfNat (concWorkC (q x))) :=
  let hkkS : Small Γ (fun x => Depth.kk (q x)) :=
    Small.mono hqSmall (fun x => by have := kk_succ_le (q x); omega)
  let hkk1S : Small Γ (fun x => Depth.kk (q x) + 1) := Small.add hkkS (Small.const 1)
  let sLam : Γ.X → ℕ → Val := fun x i => valOfNat (lamSqDenExpC (Depth.uu (q x)) i)
  let hLamSmall : ∃ k, ∀ x i, i ≤ Depth.kk (q x) + 1 → (sLam x i).bitLen ≤ polyBd k (Γ.size x) := by
    rcases Small.add (Small.const 22)
      (Small.mul (Small.of_le_mul 2 hkk1S (fun _ => le_rfl)) (Small.add hqSmall (Small.const 16)))
      with ⟨k, hk⟩
    refine ⟨k, fun x i hi => ?_⟩
    have h1 := lamSqDenExpC_le (hq4095 x) i
    have h2 : (lamSqDenExpC (Depth.uu (q x)) i).size ≤ lamSqDenExpC (Depth.uu (q x)) i :=
      Nat.size_le.mpr Nat.lt_two_pow_self
    have h3 : 2 * i * (q x + 16) ≤ 2 * (Depth.kk (q x) + 1) * (q x + 16) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hi)
    have h4 : 22 + 2 * (Depth.kk (q x) + 1) * (q x + 16) ≤ polyBd k (Γ.size x) := hk x
    simp only [sLam, bitLen_valOfNat]; omega
  let lamCtx := Gen.scanStepCtx Γ (fun x => Depth.kk (q x) + 1) sLam hkk1S hLamSmall
  let hkkL : Small lamCtx (fun z => Depth.kk (q z.x)) := by
    rcases hkkS with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
  let hiL : Small lamCtx (fun z => z.i) := by
    rcases hkk1S with ⟨k, hk⟩; exact ⟨k, fun z => le_trans (le_of_lt z.hi) (hk z.x)⟩
  let guL := genUu (Gen.liftScan gq) Gen.scanIdx hiL hkkL
  let gAccL : Gen lamCtx (fun z => valOfNat (lamSqDenExpC (Depth.uu (q z.x)) z.i)) := Gen.scanState
  let stepLam : Gen lamCtx (fun z => sLam z.x (z.i + 1)) :=
    Gen.addNat gAccL
      (Gen.subNat (Gen.subNat (Gen.mulNat (Gen.constNat 2) (genFf guL)) guL) (Gen.constNat 4))
  let gLam := Gen.scan (fun x => Depth.kk (q x) + 1) sLam
    (Gen.addNat (genKK gq) (Gen.constNat 1)) hkk1S (Gen.constNat 20) hLamSmall stepLam
  let gGrid : Gen Γ (fun x => valOfNat (gridExpC (q x))) :=
    Gen.divNat
      (Gen.addNat (Gen.addNat (Gen.addNat gLam (Gen.constNat 12)) (genBexp gq)) (Gen.constNat 1))
      (Gen.constNat 2)
  let sWW : Γ.X → ℕ → Val := fun x i =>
    valOfNat (ww4Card (gridExpC (q x)) (Round.hcL (q x)) (Round.jcL (q x)) i)
  let hGridS : Small Γ (fun x => gridExpC (q x)) := by
    refine Small.mono (Small.add (Small.const 76)
      (Small.add (Small.of_le_mul 49 hkk1S (fun _ => le_rfl)) hqSmall)) fun x => ?_
    rw [gridExpC_eq (q x)]
    have := Round.gridExp_le (hq4095 x)
    omega
  let hWWSmall : ∃ k, ∀ x i, i ≤ Depth.kk (q x) + 1 → (sWW x i).bitLen ≤ polyBd k (Γ.size x) := by
    rcases Small.add (Small.add hGridS (Small.const 3))
      (Small.mul hkk1S (Small.add (Small.of_le_mul 2 hqSmall (fun _ => le_rfl)) (Small.const 10)))
      with ⟨k, hk⟩
    refine ⟨k, fun x i hi => ?_⟩
    have h1 := ww4Card_le (hq4095 x) i
    have h2 : (ww4Card (gridExpC (q x)) (Round.hcL (q x)) (Round.jcL (q x)) i).size ≤
        ww4Card (gridExpC (q x)) (Round.hcL (q x)) (Round.jcL (q x)) i :=
      Nat.size_le.mpr Nat.lt_two_pow_self
    have h3 : i * (2 * q x + 10) ≤ (Depth.kk (q x) + 1) * (2 * q x + 10) :=
      Nat.mul_le_mul_right _ hi
    have h4 : gridExpC (q x) + 3 + (Depth.kk (q x) + 1) * (2 * q x + 10) ≤ polyBd k (Γ.size x) :=
      hk x
    simp only [sWW, bitLen_valOfNat]; omega
  let wwCtx := Gen.scanStepCtx Γ (fun x => Depth.kk (q x) + 1) sWW hkk1S hWWSmall
  let hkkW : Small wwCtx (fun z => Depth.kk (q z.x)) := by
    rcases hkkS with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
  let guB : Gen wwCtx (fun z => valOfNat (Round.uB (q z.x) z.i)) :=
    genUB (Gen.liftScan gq) Gen.scanIdx hkkW
  let ghc : Gen wwCtx (fun z => valOfNat (Round.hcL (q z.x) z.i)) := genFf guB
  let gjc : Gen wwCtx (fun z => valOfNat (Round.jcL (q z.x) z.i)) := Gen.subNat guB ghc
  let gAccW : Gen wwCtx (fun z => valOfNat
      (ww4Card (gridExpC (q z.x)) (Round.hcL (q z.x)) (Round.jcL (q z.x)) z.i)) := Gen.scanState
  let stepWW : Gen wwCtx (fun z => sWW z.x (z.i + 1)) :=
    Gen.congr
      (Gen.addNat (Gen.constNat 4)
        (Gen.addNat (Gen.constNat 1)
          (Gen.addNat (Gen.addNat ghc (Gen.constNat 1))
            (Gen.addNat (Gen.addNat (Gen.constNat 2)
              (Gen.addNat (Gen.constNat 1) (Gen.addNat (Gen.addNat ghc gjc) gAccW)))
              (Gen.constNat 1)))))
      (fun _ => rfl)
  Gen.congr
    (Gen.scan (fun x => Depth.kk (q x) + 1) sWW
      (Gen.addNat (genKK gq) (Gen.constNat 1)) hkk1S
      (Gen.addNat gGrid (Gen.constNat 1)) hWWSmall stepWW)
    (fun x => by simp [sWW, concWorkC, hq4095 x])

end ScheduleGens

private lemma detDistBank_spec_at {q : ℕ} (hq : 4095 ≤ q) (j : ℕ) (hj : j < Depth.kk q)
    (hu : U0_det ≤ Depth.uu q j) :
    let M := Prop21.Mgrp q j
    let h := Prop21.hEv q j
    let Q := Real.sqrt ((M : ℝ) * h)
    let C := BankDet.baseC thetaDet
    let R := BankDet.chooseR qγ_det M h
    let a := BankDet.chooseA C R
    let k := BankDet.chooseK (BankDet.xiNum thetaDet) (BankDet.xiDen thetaDet) R
    Q ≤ (R : ℝ) ∧
    (R : ℝ) ≤ (1 + (K_det : ℝ) * Q ^ (-γ_det)) * Q ∧
    h ≤ 2 ^ k ∧
    (k + 1) * 2 ^ k ≤ (8 + 4 * BankDet.xiDen thetaDet / BankDet.xiNum thetaDet) * R ∧
    M ≤ (BankDet.allBlocks C a R (2 ^ k) h).length ∧
    Bank.IsBank (BankDet.distBank thetaDet M h) ∧
    (∀ x : Fin M, Function.Injective fun e => ((BankDet.distBank thetaDet M h x e).1 : ℕ) % 2 ^ k) ∧
    (∀ x : Fin M, Function.Injective fun e => ((BankDet.distBank thetaDet M h x e).2 : ℕ) % 2 ^ k) := by
  have hu6 : 65536 ≤ Depth.uu q j := U0_det_ge_65536.trans hu
  have hpowQ := Prop21.pow_half_le_Q hq hj hu6
  have hKQ : (K_det : ℝ) ≤ Real.sqrt ((Prop21.Mgrp q j : ℝ) * (Prop21.hEv q j : ℝ)) :=
    (K_det_le_pow_half hu).trans hpowQ
  have hhQ : (Prop21.hEv q j : ℝ) ≤
      Real.sqrt ((Prop21.Mgrp q j : ℝ) * (Prop21.hEv q j : ℝ)) ^ (1 - (thetaDet : ℝ)) := by
    have h := Prop21.hEv_le_Q_rpow hq hj hu6
    have hth : (thetaDet : ℝ) = (1 / 1000 : ℝ) := by unfold thetaDet; norm_num
    rwa [hth]
  exact distBank_spec_explicit thetaDet thetaDet_pos thetaDet_lt_one
    (Prop21.Mgrp q j) (Prop21.hEv q j) (Prop21.Mgrp_pos q j) (Prop21.hEv_pos q j) hKQ hhQ

/-- Canonical constructive `PublicLevelData q` for `4095 ≤ q`, using
`CompilerMath.minIrredMask` at every height and `BankDet.mkDetPackedBank` on
`BankDet.distBank (1 / 1000 : ℚ)` at every depth with `U0_det ≤ Depth.uu q j`. -/
def mkPublicLevelData {q : ℕ} (hq : 4095 ≤ q) : PublicLevelData q where
  irredMasks h _ := CompilerMath.minIrredMask (Round.uB q h + Round.bB q h)
  banks j hj :=
    if hu : U0_det ≤ Depth.uu q j then
      some (BankDet.mkDetPackedBank (detDistBank_spec_at hq j hj hu).2.2.1
        (BankDet.distBank thetaDet (Prop21.Mgrp q j) (Prop21.hEv q j)))
    else none

theorem mkPublicLevelData_valid {q : ℕ} (hq : 4095 ≤ q) :
    (mkPublicLevelData hq).Valid hq := by
  refine ⟨fun _ _ => rfl, fun j hj hu => ?_⟩
  have hsp := detDistBank_spec_at hq j hj hu
  set b := BankDet.mkDetPackedBank hsp.2.2.1
    (BankDet.distBank thetaDet (Prop21.Mgrp q j) (Prop21.hEv q j))
  refine ⟨b, hsp.2.2.1, by simp [mkPublicLevelData, hu, b], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (detScheduleBanks_Rb_of_ge hq j hj hu).symm
  · exact (detScheduleBanks_rt_k_of_ge hq j hj hu).symm
  · intro a e
    exact ⟨(detScheduleBanks_m_fst_val_of_ge hq j hj hu a e).symm,
      (detScheduleBanks_m_snd_val_of_ge hq j hj hu a e).symm⟩
  · intro a
    let fL : Fin (Prop21.hEv q j) → Fin (2 ^ b.k) :=
      fun e => ⟨(b.m a e).1.1 % 2 ^ b.k, Nat.mod_lt _ (Nat.two_pow_pos b.k)⟩
    have hfL : Function.Injective fL := fun e₁ e₂ h =>
      hsp.2.2.2.2.2.2.1 a (congrArg Fin.val h)
    refine ⟨BankDet.permToBits b.k (BankDet.extPermNat hsp.2.2.1 fL (Prop21.hEv q j)), ?_, ?_⟩
    · intro e
      exact BankDet.permToBits_extPermNat hsp.2.2.1 fL hfL e
    · intro u
      exact BankDet.runSw_benesSw b.k (BankDet.extPermNat hsp.2.2.1 fL (Prop21.hEv q j)) u
  · intro a
    let fR : Fin (Prop21.hEv q j) → Fin (2 ^ b.k) :=
      fun e => ⟨(b.m a e).2.1 % 2 ^ b.k, Nat.mod_lt _ (Nat.two_pow_pos b.k)⟩
    have hfR : Function.Injective fR := fun e₁ e₂ h =>
      hsp.2.2.2.2.2.2.2 a (congrArg Fin.val h)
    refine ⟨BankDet.permToBits b.k (BankDet.extPermNat hsp.2.2.1 fR (Prop21.hEv q j)), ?_, ?_⟩
    · intro e
      exact BankDet.permToBits_extPermNat hsp.2.2.1 fR hfR e
    · intro u
      exact BankDet.runSw_benesSw b.k (BankDet.extPermNat hsp.2.2.1 fR (Prop21.hEv q j)) u
  · intro _ _; rfl
  · intro _ _; rfl

private lemma uu_le_q {q : ℕ} (hq : 4095 ≤ q) (j : ℕ) : Depth.uu q j ≤ q := by
  unfold Depth.uu
  split_ifs with hlt
  · have h1 : Depth.pre q (j + 1) ≤ Depth.LL q := by
      rw [← Depth.pre_kk hq]
      exact Depth.pre_mono q (by omega)
    have h2 := Depth.LL_le q
    omega
  · omega

private lemma mgrp_mul_hEv_le {q j : ℕ} (hq : 4095 ≤ q) (hj : j < Depth.kk q) :
    Prop21.Mgrp q j * Prop21.hEv q j ≤ 4 * (2 ^ q) ^ 3 := by
  have hg : Prop21.gExp q j + 2 * Prop21.aExp q j =
      2 * Depth.uu q j - Depth.ff (Depth.uu q j) := Prop21.gExp_add_entry hq (le_of_lt hj)
  have hh := Prop21.hEv_le_pow hq (le_of_lt hj)
  have hu1 : Depth.uu q j ≤ q := uu_le_q hq j
  have hu2 : Depth.uu q (j + 1) ≤ q := uu_le_q hq (j + 1)
  have hff2 : Depth.ff (Depth.uu q (j + 1)) ≤ Depth.uu q (j + 1) :=
    Depth.ff_le ((Depth.ratios hq).le (j + 1) hj)
  have hexp : Prop21.gExp q j + (2 * Prop21.aExp q j + Depth.ff (Depth.uu q (j + 1)) + 2) ≤
      3 * q + 2 := by omega
  calc Prop21.Mgrp q j * Prop21.hEv q j
      ≤ 2 ^ Prop21.gExp q j * 2 ^ (2 * Prop21.aExp q j + Depth.ff (Depth.uu q (j + 1)) + 2) :=
        Nat.mul_le_mul_left _ hh
    _ = 2 ^ (Prop21.gExp q j + (2 * Prop21.aExp q j + Depth.ff (Depth.uu q (j + 1)) + 2)) :=
        (pow_add _ _ _).symm
    _ ≤ 2 ^ (3 * q + 2) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = 4 * (2 ^ q) ^ 3 := by rw [pow_add, ← pow_mul, mul_comm q 3]; ring

/-- Deterministic polynomial-time `BitWhile` generator for `pubVal (mkPublicLevelData hq)`. -/
def genPublicLevelData : Gen qCtx (fun x => pubVal (mkPublicLevelData x.2)) := by
  -- Part 1: irreducible polynomial masks for `h < kk q + 1`.
  let irredArg := Gen.finArgCtx qCtx (fun x => Depth.kk x.1 + 1) small_kk_succ_in_qCtx
  have hkkI : Small irredArg (fun z => Depth.kk z.x.1) := by
    rcases small_kk_in_qCtx with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
  let gDimI : Gen irredArg (fun z => valOfNat (Round.uB z.x.1 z.i + Round.bB z.x.1 z.i)) :=
    Gen.addNat (genUB (Gen.liftFin Gen.id) Gen.finIdx hkkI)
      (genBB (Gen.liftFin Gen.id) Gen.finIdx hkkI)
  have hIrredCostSmall : Small irredArg
      (fun z => costFindIrredMask (Round.uB z.x.1 z.i + Round.bB z.x.1 z.i)) := by
    have hqS : Small irredArg (fun z => z.x.1) := by
      rcases small_q_in_qCtx with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
    refine Small.mono (Small.of_le_mul 66000
      (Small.mul (Small.pow_const Small.size 2)
        (Small.pow_const (Small.add hqS (Small.const 2)) 4)) (fun _ => le_rfl)) fun z => ?_
    have hdim : Round.uB z.x.1 z.i + Round.bB z.x.1 z.i ≤ z.x.1 := uB_add_bB_le_l z.x.2 z.hi
    unfold costFindIrredMask
    have h1 : 2 ^ (3 * (Round.uB z.x.1 z.i + Round.bB z.x.1 z.i) / 2) ≤ (2 ^ z.x.1) ^ 2 := by
      rw [← pow_mul, mul_comm z.x.1 2]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (Round.uB z.x.1 z.i + Round.bB z.x.1 z.i + 2) ^ 4 ≤ (z.x.1 + 2) ^ 4 :=
      Nat.pow_le_pow_left (by omega) 4
    calc 66000 * 2 ^ (3 * (Round.uB z.x.1 z.i + Round.bB z.x.1 z.i) / 2) *
          (Round.uB z.x.1 z.i + Round.bB z.x.1 z.i + 2) ^ 4
        = 66000 * (2 ^ (3 * (Round.uB z.x.1 z.i + Round.bB z.x.1 z.i) / 2) *
            (Round.uB z.x.1 z.i + Round.bB z.x.1 z.i + 2) ^ 4) := by ring
      _ ≤ 66000 * ((2 ^ z.x.1) ^ 2 * (z.x.1 + 2) ^ 4) :=
          Nat.mul_le_mul_left 66000 (Nat.mul_le_mul h1 h2)
  let gIrredElem : Gen irredArg (fun z => valOfNat ((mkPublicLevelData z.x.2).irredMasks z.i z.hi)) :=
    Gen.ofRunsProg progFindIrredMaskTop
      (fun z => costFindIrredMask (Round.uB z.x.1 z.i + Round.bB z.x.1 z.i))
      gDimI hIrredCostSmall (fun z => by
        have hpos : 1 ≤ Round.uB z.x.1 z.i + Round.bB z.x.1 z.i := by
          have := Round.qW_ne_zero z.x.2 z.hi; omega
        exact progFindIrredMask_runs hpos)
  let gIrredVec : Gen qCtx
      (fun x => valOfFinVec (fun h : Fin (Depth.kk x.1 + 1) =>
        valOfNat ((mkPublicLevelData x.2).irredMasks h.1 h.2)) _root_.id) :=
    Gen.congr
      (Gen.tabulate (Γ := qCtx) (fun x => Depth.kk x.1 + 1)
        (fun x h => valOfNat ((mkPublicLevelData x.2).irredMasks h.1 h.2))
        (Gen.addNat (genKK Gen.id) (Gen.constNat 1)) small_kk_succ_in_qCtx gIrredElem)
      (fun x => by simp only [valOfFinVec, valOfList, List.map_ofFn]; rfl)
  -- Part 2: packed banks selected by the cutoff for `j < kk q`.
  let bankArg := Gen.finArgCtx qCtx (fun x => Depth.kk x.1) small_kk_in_qCtx
  have hkkB : Small bankArg (fun z => Depth.kk z.x.1) := by
    rcases small_kk_in_qCtx with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
  have hjB : Small bankArg (fun z => z.i) := by
    rcases small_kk_in_qCtx with ⟨k, hk⟩; exact ⟨k, fun z => le_trans (le_of_lt z.hi) (hk z.x)⟩
  let gUuB : Gen bankArg (fun z => valOfNat (Depth.uu z.x.1 z.i)) :=
    genUu (Gen.liftFin Gen.id) Gen.finIdx hjB hkkB
  let bankGeCtx := Gen.subCtx bankArg (fun z => decide (U0_det ≤ Depth.uu z.x.1 z.i) = true)
  have hqB : Small bankGeCtx (fun z => z.1.x.1) := by
    rcases small_q_in_qCtx with ⟨k, hk⟩; exact ⟨k, fun z => hk z.1.x⟩
  have hkkBG : Small bankGeCtx (fun z => Depth.kk z.1.x.1) := by
    rcases small_kk_in_qCtx with ⟨k, hk⟩; exact ⟨k, fun z => hk z.1.x⟩
  have hjBG : Small bankGeCtx (fun z => z.1.i) := by
    rcases hjB with ⟨k, hk⟩; exact ⟨k, fun z => hk z.1⟩
  have haBG : Small bankGeCtx (fun z => Prop21.aExp z.1.x.1 z.1.i) :=
    Small.mono (Small.of_le_mul 2 hqB (fun _ => le_rfl)) fun z => by
      have hfit := Depth.entry_bits_clog ((Depth.ratios z.1.x.2).le z.1.i (le_of_lt z.1.hi))
      have hu := uu_le_q z.1.x.2 z.1.i
      unfold Prop21.aExp; omega
  have hgBG : Small bankGeCtx (fun z => Prop21.gExp z.1.x.1 z.1.i) :=
    Small.mono (Small.of_le_mul 2 hqB (fun _ => le_rfl)) fun z => by
      have hu := uu_le_q z.1.x.2 z.1.i
      unfold Prop21.gExp; omega
  have hfBG : Small bankGeCtx (fun z => Depth.ff (Depth.uu z.1.x.1 (z.1.i + 1))) :=
    Small.mono hqB fun z => by
      have h1 := Depth.ff_le ((Depth.ratios z.1.x.2).le (z.1.i + 1) z.1.hi)
      exact h1.trans (uu_le_q z.1.x.2 (z.1.i + 1))
  have hfkBG : Small bankGeCtx (fun z => Depth.ff (Depth.uu z.1.x.1 (Depth.kk z.1.x.1))) :=
    Small.mono hqB fun z => by
      have h1 := Depth.ff_le ((Depth.ratios z.1.x.2).le (Depth.kk z.1.x.1) le_rfl)
      exact h1.trans (uu_le_q z.1.x.2 (Depth.kk z.1.x.1))
  let gPairBG : Gen bankGeCtx (fun z => pairVal (Prop21.Mgrp z.1.x.1 z.1.i) (Prop21.hEv z.1.x.1 z.1.i)) :=
    Gen.pair
      (genMgrp (Gen.liftSub (Gen.liftFin Gen.id)) (Gen.liftSub Gen.finIdx) hjBG hkkBG hgBG)
      (genHEv (Gen.liftSub (Gen.liftFin Gen.id)) (Gen.liftSub Gen.finIdx) hjBG hkkBG haBG hfBG hfkBG)
  have hBankCostSmall : Small bankGeCtx
      (fun z => polyBd (BankDet.bankCompileExp thetaDet)
        (Prop21.Mgrp z.1.x.1 z.1.i * Prop21.hEv z.1.x.1 z.1.i)) := by
    refine Small.mono
      (Small.polyBd (Small.of_le_mul 4 (Small.pow_const Small.size 3) (fun _ => le_rfl))
        (BankDet.bankCompileExp thetaDet))
      fun z => polyBd_mono_right (mgrp_mul_hEv_le z.1.x.2 z.1.hi)
  let gBankCore : Gen bankGeCtx (fun z =>
      BankDet.bankVal (BankDet.mkDetPackedBank
        (detDistBank_spec_at z.1.x.2 z.1.i z.1.hi (of_decide_eq_true z.2)).2.2.1
        (BankDet.distBank thetaDet (Prop21.Mgrp z.1.x.1 z.1.i) (Prop21.hEv z.1.x.1 z.1.i)))) :=
    Gen.ofRunsProg (BankDet.progBuildPackedBank thetaDet)
      (fun z => polyBd (BankDet.bankCompileExp thetaDet)
        (Prop21.Mgrp z.1.x.1 z.1.i * Prop21.hEv z.1.x.1 z.1.i))
      gPairBG hBankCostSmall (fun z => by
        have hu : U0_det ≤ Depth.uu z.1.x.1 z.1.i := of_decide_eq_true z.2
        have hsp := detDistBank_spec_at z.1.x.2 z.1.i z.1.hi hu
        have hR2 : 2 ≤ BankDet.chooseR (BankDet.gammaDen thetaDet)
            (Prop21.Mgrp z.1.x.1 z.1.i) (Prop21.hEv z.1.x.1 z.1.i) := by
          have hK4 : (4 : ℝ) ≤ (K_det : ℝ) := by
            have : 4 ≤ K_det := le_trans (le_max_left 4 _) (le_max_left _ _)
            exact_mod_cast this
          have hu6 : 65536 ≤ Depth.uu z.1.x.1 z.1.i := U0_det_ge_65536.trans hu
          have hQR : Real.sqrt ((Prop21.Mgrp z.1.x.1 z.1.i : ℝ) * (Prop21.hEv z.1.x.1 z.1.i : ℝ)) ≤
              (BankDet.chooseR (BankDet.gammaDen thetaDet)
                (Prop21.Mgrp z.1.x.1 z.1.i) (Prop21.hEv z.1.x.1 z.1.i) : ℝ) := hsp.1
          have hKQ := (K_det_le_pow_half hu).trans (Prop21.pow_half_le_Q z.1.x.2 z.1.hi hu6)
          have h2R : (2 : ℝ) ≤ (BankDet.chooseR (BankDet.gammaDen thetaDet)
              (Prop21.Mgrp z.1.x.1 z.1.i) (Prop21.hEv z.1.x.1 z.1.i) : ℝ) := by linarith
          exact_mod_cast h2R
        exact BankDet.progBuildPackedBank_runs thetaDet thetaDet_pos thetaDet_lt_one
          (Prop21.Mgrp_pos _ _) (Prop21.hEv_pos _ _) hR2 hsp.2.2.1 hsp.2.2.2.2.1)
  let gBankRun : Gen bankGeCtx (fun z => optBankVal ((mkPublicLevelData z.1.x.2).banks z.1.i z.1.hi)) :=
    Gen.congr (Gen.pair (Gen.constNat 1) gBankCore)
      (fun z => by
        have hu : U0_det ≤ Depth.uu z.1.x.1 z.1.i := of_decide_eq_true z.2
        simp [mkPublicLevelData, hu, optBankVal])
  let gBankElem : Gen bankArg (fun z => optBankVal ((mkPublicLevelData z.x.2).banks z.i z.hi)) :=
    Gen.iteDep (Gen.leNat (Gen.constNat U0_det) gUuB) gBankRun
      (Gen.congr (Gen.constNat 0) (fun z => by
        have hnot : ¬ U0_det ≤ Depth.uu z.1.x.1 z.1.i := of_decide_eq_false z.2
        simp [mkPublicLevelData, hnot, optBankVal]))
  let gBankVec : Gen qCtx
      (fun x => valOfFinVec (fun j : Fin (Depth.kk x.1) =>
        optBankVal ((mkPublicLevelData x.2).banks j.1 j.2)) _root_.id) :=
    Gen.congr
      (Gen.tabulate (Γ := qCtx) (fun x => Depth.kk x.1)
        (fun x j => optBankVal ((mkPublicLevelData x.2).banks j.1 j.2))
        (genKK Gen.id) small_kk_in_qCtx gBankElem)
      (fun x => by simp only [valOfFinVec, valOfList, List.map_ofFn]; rfl)
  exact Gen.pair gIrredVec gBankVec

end PublicSetup

/-! ## Section 5: Initial Dyadic Target `A₀` and Its Deterministic Generator -/

section InitTarget

/-- Exact dyadic `0`. -/
def dyadicZero : DyadicC := ⟨0, 0, 0⟩

/-- Exact dyadic `1`. -/
def dyadicOne : DyadicC := ⟨1, 0, 0⟩

@[simp] lemma dyadicZero_toComplex : dyadicZero.toComplex = 0 := by
  simp [dyadicZero, DyadicC.toComplex]

@[simp] lemma dyadicOne_toComplex : dyadicOne.toComplex = 1 := by
  simp [dyadicOne, DyadicC.toComplex]

lemma dyadicZero_coordBitLen : dyadicZero.coordBitLen = 1 := by
  decide

lemma dyadicOne_coordBitLen : dyadicOne.coordBitLen = 2 := by
  decide

/-- Exact dyadic representation of `1 - 2^{-(p + 6)}`. -/
def oneMinusRho (p : ℕ) : DyadicC :=
  ⟨(2 : ℤ) ^ (p + 6) - 1, 0, p + 6⟩

lemma oneMinusRho_toComplex (p : ℕ) :
    (oneMinusRho p).toComplex = ((1 - (2⁻¹ : ℝ) ^ (p + 6) : ℝ) : ℂ) := by
  unfold oneMinusRho DyadicC.toComplex
  have h2 : (2 : ℂ) ^ (p + 6) ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  rw [inv_pow]
  field_simp [h2]
  ring

lemma oneMinusRho_coordBitLen_le (p : ℕ) : (oneMinusRho p).coordBitLen ≤ p + 8 := by
  unfold oneMinusRho DyadicC.coordBitLen
  have hpos : (1 : ℤ) ≤ (2 : ℤ) ^ (p + 6) := by
    have : 1 ≤ 2 ^ (p + 6) := Nat.one_le_two_pow
    exact_mod_cast this
  have hna : ((2 : ℤ) ^ (p + 6) - 1).natAbs = 2 ^ (p + 6) - 1 := by
    have h1 : (((2 : ℤ) ^ (p + 6) - 1).natAbs : ℤ) = (2 : ℤ) ^ (p + 6) - 1 :=
      Int.natAbs_of_nonneg (by omega)
    have h2 : ((2 ^ (p + 6) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (p + 6) - 1 := by
      have : 1 ≤ 2 ^ (p + 6) := Nat.one_le_two_pow
      rw [Int.ofNat_sub this]; push_cast; rfl
    omega
  have hsz : (2 ^ (p + 6) - 1).size ≤ p + 6 := Nat.size_le.mpr (by
    have : 1 ≤ 2 ^ (p + 6) := Nat.one_le_two_pow; omega)
  simp only [hna, Int.natAbs_zero, Nat.size_zero, max_le_iff]
  omega

/-- Exact dyadic approximation `c̃` of `2 sin(π / 6434)` from `CompilerMath`. -/
def twoSinD (p : ℕ) : DyadicC :=
  ⟨CompilerMath.twoSinNum p, 0, CompilerMath.twoSinExp p⟩

lemma twoSinD_toComplex (p : ℕ) :
    (twoSinD p).toComplex =
      (((CompilerMath.twoSinNum p : ℝ) / (2 : ℝ) ^ (CompilerMath.twoSinExp p) : ℝ) : ℂ) := by
  unfold twoSinD DyadicC.toComplex
  push_cast
  ring

lemma twoSinD_coordBitLen_le (p : ℕ) : (twoSinD p).coordBitLen ≤ p + 22 := by
  unfold twoSinD DyadicC.coordBitLen
  have hlt := CompilerMath.twoSinNum_natAbs_lt p
  have hsz : (CompilerMath.twoSinNum p).natAbs.size ≤ CompilerMath.twoSinExp p :=
    Nat.size_le.mpr hlt
  have hexp : CompilerMath.twoSinExp p = p + 20 := rfl
  simp only [Int.natAbs_zero, Nat.size_zero, max_le_iff]
  omega

/-- Combined dyadic initial scale `α₀(p) = c̃(p) · (1 - 2^{-(p + 6)})`. -/
def alpha0 (p : ℕ) : DyadicC :=
  mulD (twoSinD p) (oneMinusRho p)

lemma alpha0_toComplex (p : ℕ) :
    (alpha0 p).toComplex =
      ((((CompilerMath.twoSinNum p : ℝ) / (2 : ℝ) ^ (CompilerMath.twoSinExp p)) *
        (1 - (2⁻¹ : ℝ) ^ (p + 6)) : ℝ) : ℂ) := by
  rw [alpha0, mulD_toComplex, twoSinD_toComplex, oneMinusRho_toComplex]
  push_cast
  rfl

lemma alpha0_coordBitLen_le (p : ℕ) : (alpha0 p).coordBitLen ≤ 2 * p + 30 := by
  have h1 := mulD_coordBitLen_le (twoSinD p) (oneMinusRho p)
  have h2 := twoSinD_coordBitLen_le p
  have h3 := oneMinusRho_coordBitLen_le p
  dsimp only [alpha0]; omega

/-- Identity-padded `2^q × 2^q` dyadic matrix extending an `N × N` dyadic matrix `M`. -/
def padDyadic (N q : ℕ) (M : DyadicMat N) : DyadicMat (2 ^ q) :=
  fun i j =>
    if hi : i.1 < N then
      if hj : j.1 < N then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else dyadicZero
    else if i.1 = j.1 then dyadicOne else dyadicZero

lemma padDyadic_coordBitLen_le (N q : ℕ) (M : DyadicMat N) (i j : Fin (2 ^ q)) :
    (padDyadic N q M i j).coordBitLen ≤ max M.maxBitLen 2 := by
  unfold padDyadic
  split_ifs with hi hj heq
  · exact le_trans (M.coordBitLen_le_maxBitLen _ _) (le_max_left _ _)
  · rw [dyadicZero_coordBitLen]; exact le_trans (by decide) (le_max_right _ _)
  · rw [dyadicOne_coordBitLen]; exact le_max_right _ _
  · rw [dyadicZero_coordBitLen]; exact le_trans (by decide) (le_max_right _ _)

lemma padDyadic_maxBitLen_le (N q : ℕ) (M : DyadicMat N) :
    (padDyadic N q M).maxBitLen ≤ max M.maxBitLen 2 := by
  unfold DyadicMat.maxBitLen
  exact Finset.sup_le fun p _ => padDyadic_coordBitLen_le N q M p.1 p.2

/-- Binary-indexed `padDyadic N q M` equals `Upper.padUnit q M.toMat`. -/
theorem padDyadic_toOpFin_eq_padUnit {N q : ℕ} (hNq : N ≤ 2 ^ q) (M : DyadicMat N) :
    (padDyadic N q M).toOpFin q = Upper.padUnit q M.toMat := by
  ext a b
  set i := (finBitsEquiv q).symm a
  set j := (finBitsEquiv q).symm b
  have ha : binEnc q i.1 = a := (finBitsEquiv q).apply_symm_apply a
  have hb : binEnc q j.1 = b := (finBitsEquiv q).apply_symm_apply b
  have hEqBin : ∀ {m : ℕ} (hm : m < 2 ^ q) (k : Fin (2 ^ q)),
      (binEnc q k.1 = binEnc q m) ↔ k.1 = m := fun {m} hm k => by
    constructor
    · intro h
      have h' : finBitsEquiv q k = finBitsEquiv q ⟨m, hm⟩ := h
      exact congrArg Fin.val ((finBitsEquiv q).injective h')
    · intro h; rw [h]
  have hIsoMul : ∀ (A : Matrix (Fin N) (Fin N) ℂ),
      (Upper.padIso N q * A * (Upper.padIso N q)ᴴ) a b =
        if hi : i.1 < N then
          if hj : j.1 < N then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else 0 := by
    intro A
    have hL : ∀ c : Fin N, (Upper.padIso N q * A) a c =
        if hi : i.1 < N then A ⟨i.1, hi⟩ c else 0 := by
      intro c
      rw [Matrix.mul_apply]
      by_cases hi : i.1 < N
      · rw [dif_pos hi, Finset.sum_eq_single ⟨i.1, hi⟩]
        · simp [Upper.padIso, bemb_apply, ha]
        · intro r _ hr
          have hne : a ≠ binEnc q r.1 := by
            intro h
            rw [← ha, hEqBin (lt_of_lt_of_le r.2 hNq) i] at h
            exact hr (Fin.ext h.symm)
          simp [Upper.padIso, bemb_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hi]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : a ≠ binEnc q r.1 := by
          intro h
          rw [← ha, hEqBin (lt_of_lt_of_le r.2 hNq) i] at h
          omega
        simp [Upper.padIso, bemb_apply, hne]
    rw [Matrix.mul_apply]
    by_cases hj : j.1 < N
    · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
      · rw [hL]
        simp only [Upper.padIso, conjTranspose_apply, bemb_apply, hb, if_true, star_one, mul_one]
        split_ifs <;> rfl
      · intro c _ hc
        have hne : b ≠ binEnc q c.1 := by
          intro h
          rw [← hb, hEqBin (lt_of_lt_of_le c.2 hNq) j] at h
          exact hc (Fin.ext h.symm)
        simp [Upper.padIso, conjTranspose_apply, bemb_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzero : ∑ c : Fin N, (Upper.padIso N q * A) a c * (Upper.padIso N q)ᴴ c b = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        have hne : b ≠ binEnc q c.1 := by
          intro h
          rw [← hb, hEqBin (lt_of_lt_of_le c.2 hNq) j] at h
          omega
        simp [Upper.padIso, conjTranspose_apply, bemb_apply, hne]
      rw [hzero]
      split_ifs <;> rfl
  have hProj : (Upper.padIso N q * (Upper.padIso N q)ᴴ) a b =
      if i.1 < N ∧ i.1 = j.1 then 1 else 0 := by
    have h1 := hIsoMul (1 : Matrix (Fin N) (Fin N) ℂ)
    rw [Matrix.mul_one] at h1
    rw [h1]
    by_cases hi : i.1 < N
    · by_cases hj : j.1 < N
      · simp only [hi, hj, ↓reduceDIte, Matrix.one_apply, Fin.ext_iff, true_and]
      · have hne : i.1 ≠ j.1 := by omega
        simp [hi, hj, hne]
    · simp [hi]
  have hab : (a = b) ↔ i.1 = j.1 := by
    constructor
    · intro h; exact congrArg Fin.val (congrArg (finBitsEquiv q).symm h)
    · intro h; rw [← ha, ← hb, h]
  change (padDyadic N q M i j).toComplex =
    (Upper.padIso N q * M.toMat * (Upper.padIso N q)ᴴ) a b +
      ((1 : Op (Fin q)) a b - (Upper.padIso N q * (Upper.padIso N q)ᴴ) a b)
  rw [hIsoMul M.toMat, hProj, Matrix.one_apply]
  unfold padDyadic
  by_cases hi : i.1 < N
  · by_cases hj : j.1 < N
    · by_cases hij : i.1 = j.1
      · have hab' : a = b := hab.mpr hij
        simp [hi, hj, hij, hab', DyadicMat.toMat]
      · have hab' : a ≠ b := mt hab.mp hij
        simp [hi, hj, hij, hab', DyadicMat.toMat]
    · have hne : i.1 ≠ j.1 := by omega
      have hab' : a ≠ b := mt hab.mp hne
      simp [hi, hj, hne, hab']
  · by_cases hij : i.1 = j.1
    · have hab' : a = b := hab.mpr hij
      have hnj : ¬ j.1 < N := by omega
      simp [hi, hnj, hij, hab']
    · have hab' : a ≠ b := mt hab.mp hij
      simp [hi, hij, hab']

/-- Exact dyadic initial target `A₀ = α₀(p) · padDyadic N (qOf N) M` (Eq. (262)). -/
def initTargetD (N p : ℕ) (M : DyadicMat N) : DyadicMat (2 ^ Upper.qOf N) :=
  fun i j => mulD (alpha0 p) (padDyadic N (Upper.qOf N) M i j)

lemma initTargetD_toOpFin (N p : ℕ) (M : DyadicMat N) :
    (initTargetD N p M).toOpFin (Upper.qOf N) =
      (alpha0 p).toComplex • Upper.padUnit (Upper.qOf N) M.toMat := by
  rw [← padDyadic_toOpFin_eq_padUnit (Upper.le_two_pow_qOf N) M]
  ext a b
  simp [initTargetD, DyadicMat.toOpFin, DyadicMat.toMat, mulD_toComplex]

lemma initTargetD_maxBitLen_le (N p : ℕ) (M : DyadicMat N) :
    (initTargetD N p M).maxBitLen ≤ M.maxBitLen + 2 * p + 32 := by
  show (Finset.univ.sup fun rc : Fin (2 ^ Upper.qOf N) × Fin (2 ^ Upper.qOf N) =>
      (initTargetD N p M rc.1 rc.2).coordBitLen) ≤ M.maxBitLen + 2 * p + 32
  refine Finset.sup_le fun rc _ => ?_
  have h1 := mulD_coordBitLen_le (alpha0 p) (padDyadic N (Upper.qOf N) M rc.1 rc.2)
  have h2 := alpha0_coordBitLen_le p
  have h3 := padDyadic_coordBitLen_le N (Upper.qOf N) M rc.1 rc.2
  dsimp only [initTargetD]
  omega

/-- Analytic bounds on `initTargetD N p M`: norm at most `Precision.cRad` and distance at most
`2s · 4ρ` from `2s · padUnit (qOf N) U` for every unitary `U` within `2^{-(p+6)}` of `M`. -/
theorem initTargetD_bounds {N p : ℕ} {M : DyadicMat N}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hNear : M.Near p U) :
    ‖(initTargetD N p M).toMat‖ ≤ Precision.cRad ∧
    ‖(initTargetD N p M).toOpFin (Upper.qOf N) -
      ((2 * Precision.sAmp : ℝ) : ℂ) • Upper.padUnit (Upper.qOf N) U‖ ≤
      2 * Precision.sAmp * (4 * (2⁻¹ : ℝ) ^ (p + 6)) := by
  set q := Upper.qOf N
  have hNq : N ≤ 2 ^ q := Upper.le_two_pow_qOf N
  have hUbu := Upper.padUnit_mem_unitaryGroup (k := q) hNq hU
  have hUb1 : (Upper.padUnit q U)ᴴ * Upper.padUnit q U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hUbu
    rwa [star_eq_conjTranspose] at this
  have hρ' : (1 / 2 : ℝ) ^ (p + 6) = (2⁻¹ : ℝ) ^ (p + 6) := by norm_num
  have hρ0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (p + 6) := by positivity
  have hρ1 : (2⁻¹ : ℝ) ^ (p + 6) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hclose : ‖Upper.padUnit q M.toMat - Upper.padUnit q U‖ ≤ (2⁻¹ : ℝ) ^ (p + 6) :=
    (Upper.norm_padUnit_sub_le hNq M.toMat U).trans (hρ' ▸ hNear)
  have henc := CompilerMath.twoSin_enclosure p
  have hinit := Precision.init_target hUb1 hρ0 hρ1 Precision.sAmp_pos henc.1 henc.2 hclose
  rw [initTargetD_toOpFin, alpha0_toComplex]
  refine ⟨?_, hinit.2⟩
  rw [← DyadicMat.norm_toOpFin q (initTargetD N p M), initTargetD_toOpFin, alpha0_toComplex]
  exact hinit.1.trans Precision.amp_choice.2

/-- Input context for Theorem 2.2 deterministic preprocessing (`(N, p, M)` with `2 ≤ N, 1 ≤ p`). -/
structure T12Arg where
  N : ℕ
  p : ℕ
  M : DyadicMat N
  hN : 2 ≤ N
  hp : 1 ≤ p

/-- Generation context `t12Ctx` with input `theorem12InputVal N p M` and size `N + p + M.maxBitLen`. -/
def t12Ctx : GenCtx where
  X := T12Arg
  size x := x.N + x.p + x.M.maxBitLen
  input x := theorem12InputVal x.N x.p x.M
  ge x := by have := x.hN; omega
  small := by
    refine ⟨4, fun x => ?_⟩
    have h1 := bitLen_theorem12InputVal_le x.N x.p x.M
    set S := x.N + x.p + x.M.maxBitLen
    have hN : x.N ≤ S := by omega
    have hp : x.p ≤ S := by omega
    have hM : x.M.maxBitLen ≤ S := by omega
    have hS2 : 2 ≤ S := by have := x.hN; omega
    have h2 : S ^ 2 ≤ (S + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : x.N * x.N * (3 * x.M.maxBitLen + 8) ≤ S * S * (3 * S + 8) := by
      have hnn : x.N * x.N ≤ S * S := Nat.mul_le_mul hN hN
      exact Nat.mul_le_mul hnn (by omega)
    unfold polyBd
    nlinarith [sq_nonneg S, mul_self_nonneg (S + 2)]

lemma small_N_t12 : Small t12Ctx (fun x => x.N) :=
  Small.mono Small.size (fun x => by dsimp [t12Ctx]; omega)

lemma small_p_t12 : Small t12Ctx (fun x => x.p) :=
  Small.mono Small.size (fun x => by dsimp [t12Ctx]; omega)

lemma small_maxBitLen_t12 : Small t12Ctx (fun x => x.M.maxBitLen) :=
  Small.mono Small.size (fun x => by dsimp [t12Ctx]; omega)

private lemma clog2_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  by_cases hn : n ≤ 1
  · interval_cases n <;> simp
  · by_contra hlt
    have h1 : 2 ^ (Nat.clog 2 n).pred < n := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    rw [Nat.pred_eq_sub_one] at h1
    have h2 : 2 ^ n ≤ 2 ^ (Nat.clog 2 n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : n < 2 ^ n := Nat.lt_two_pow_self
    omega

lemma small_qOf_t12 : Small t12Ctx (fun x => Upper.qOf x.N) := by
  refine Small.mono (Small.add (Small.const 4095) small_N_t12) fun x => ?_
  unfold Upper.qOf
  have hcl : Nat.clog 2 x.N ≤ x.N := clog2_le_self x.N
  omega

lemma small_twoPow_qOf_t12 : Small t12Ctx (fun x => 2 ^ Upper.qOf x.N) :=
  Small.of_le_mul (2 ^ 4095) small_N_t12 (fun x => Upper.two_pow_qOf_le (by have := x.hN; omega))

lemma small_kOf_t12 : Small t12Ctx (fun x => Upper.kOf x.p) := by
  refine Small.mono (Small.add small_p_t12 (Small.const 3)) fun x => ?_
  unfold Upper.kOf
  have hcl : Nat.clog 2 (x.p + 3) ≤ x.p + 3 := clog2_le_self (x.p + 3)
  omega

lemma small_twoPow_kOf_succ_t12 : Small t12Ctx (fun x => 2 ^ (Upper.kOf x.p + 1)) :=
  Small.of_le_mul 8 small_p_t12 (fun x => Upper.two_pow_kOf_le x.hp)

/-- Access `N` from `t12Ctx`. -/
def genT12N : Gen t12Ctx (fun x => valOfNat x.N) :=
  Gen.congr
    (Gen.getArrD (Γ := t12Ctx)
      (xs := fun x => [valOfNat x.N, valOfNat x.p, valOfDyadicMat x.M]) Gen.id (Gen.constNat 0))
    (fun _ => rfl)

/-- Access `p` from `t12Ctx`. -/
def genT12P : Gen t12Ctx (fun x => valOfNat x.p) :=
  Gen.congr
    (Gen.getArrD (Γ := t12Ctx)
      (xs := fun x => [valOfNat x.N, valOfNat x.p, valOfDyadicMat x.M]) Gen.id (Gen.constNat 1))
    (fun _ => rfl)

/-- Access `valOfDyadicMat M` from `t12Ctx`. -/
def genT12M : Gen t12Ctx (fun x => valOfDyadicMat x.M) :=
  Gen.congr
    (Gen.getArrD (Γ := t12Ctx)
      (xs := fun x => [valOfNat x.N, valOfNat x.p, valOfDyadicMat x.M]) Gen.id (Gen.constNat 2))
    (fun _ => rfl)

/-- Compute `Upper.qOf N = max 4095 (Nat.clog 2 N)`. -/
def genQOf : Gen t12Ctx (fun x => valOfNat (Upper.qOf x.N)) :=
  let gcl := Gen.clog2 genT12N
  Gen.congr (Gen.ite (Gen.leNat (Gen.constNat 4095) gcl) gcl (Gen.constNat 4095))
    (fun x => by
      simp only [Upper.qOf, decide_eq_true_eq]
      split_ifs with h
      · rw [max_eq_right h]
      · rw [max_eq_left (by omega)])

/-- Compute `Upper.kOf p = Nat.clog 2 (p + 3) - 1`. -/
def genKOf : Gen t12Ctx (fun x => valOfNat (Upper.kOf x.p)) :=
  Gen.subNat (Gen.clog2 (Gen.addNat genT12P (Gen.constNat 3))) (Gen.constNat 1)

/-- Compute `2 ^ (Upper.kOf p + 1)`. -/
def genPCount : Gen t12Ctx (fun x => valOfNat (2 ^ (Upper.kOf x.p + 1))) :=
  Gen.natPow (Gen.constNat 2) (Gen.addNat genKOf (Gen.constNat 1))
    (Small.add small_kOf_t12 (Small.const 1))

/-- Generic `Gen` wrapper for complex dyadic multiplication `DyadicMach.progMulD`. -/
def genMulD {Γ : GenCtx} {x y : Γ.X → DyadicC}
    (gx : Gen Γ (fun a => valOfDyadicC (x a)))
    (gy : Gen Γ (fun a => valOfDyadicC (y a)))
    (hbx : Small Γ (fun a => (x a).coordBitLen))
    (hby : Small Γ (fun a => (y a).coordBitLen)) :
    Gen Γ (fun a => valOfDyadicC (mulD (x a) (y a))) :=
  Gen.ofSmallSpec (callProg gx.prog 0 2 5 ;; callProg gy.prog 0 3 5 ;; progMulD 2 3 1 5) (by
    rcases gx.spec_exists with ⟨kx, hkx⟩
    rcases gy.spec_exists with ⟨ky, hky⟩
    let B₁ : Γ.X → ℕ := fun a =>
      2 + (Γ.input a).bitLen + polyBd kx (Γ.size a) + (valOfDyadicC (x a)).bitLen
    let B₂ : Γ.X → ℕ := fun a =>
      2 + (Γ.input a).bitLen + polyBd ky (Γ.size a) + (valOfDyadicC (y a)).bitLen
    let B₃ : Γ.X → ℕ := fun a => costMulD (max (x a).coordBitLen (y a).coordBitLen)
    have hB₁ : Small Γ B₁ :=
      Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨kx, fun _ => le_rfl⟩) gx.small
    have hB₂ : Small Γ B₂ :=
      Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨ky, fun _ => le_rfl⟩) gy.small
    have hB₃ : Small Γ B₃ :=
      Small.of_le_mul 60
        (Small.pow_const (Small.add (Small.max_of hbx hby) (Small.const 4)) 2)
        (fun _ => le_rfl)
    refine ⟨fun a => 1 + B₁ a + (1 + B₂ a + B₃ a),
      Small.add (Small.add (Small.const 1) hB₁) (Small.add (Small.add (Small.const 1) hB₂) hB₃),
      fun a => ?_⟩
    have h1 := callProg_frame (hkx a) 0 2 5 (fun env => env 0 = Γ.input a)
      (fun env env' hfr h0 => by rw [hfr 0 (by omega) (by omega)]; exact h0)
    have h2 := callProg_frame (hky a) 0 3 5 (fun env => env 2 = valOfDyadicC (x a))
      (fun env env' hfr h2 => by rw [hfr 2 (by omega) (by omega)]; exact h2)
    have h3 := progMulD_spec 2 3 1 5 (x a) (y a) (Or.inl (by omega))
    have h23 : DetSpec (callProg gy.prog 0 3 5 ;; progMulD 2 3 1 5)
        (fun env => env 0 = Γ.input a ∧ env 2 = valOfDyadicC (x a))
        (fun _ env' => env' 1 = valOfDyadicC (mulD (x a) (y a)))
        (fun _ => 1 + B₂ a + B₃ a) :=
      detSpec_seq_const h2 h3
        (fun _ _ _ hp _ => ⟨hp.2, hp.1⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    exact detSpec_seq_const
      (detSpec_weaken h1 (fun _ h => ⟨h, h⟩) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
      h23 (fun _ _ _ hp _ => ⟨hp.2, hp.1⟩) (fun _ _ _ _ _ hp₂ _ _ => hp₂))

/-- Compute `valOfDyadicC (alpha0 x.p)` once per `(N, p, M)`. -/
def genAlpha0 : Gen t12Ctx (fun x => valOfDyadicC (alpha0 x.p)) :=
  have hSinCost : Small t12Ctx (fun x => costApproxTwoSin x.p) :=
    Small.of_le_mul 80000000000
      (Small.pow_const (Small.add small_p_t12 (Small.const 2)) 6) (fun _ => le_rfl)
  let gTwoSin : Gen t12Ctx (fun x => valOfDyadicC (twoSinD x.p)) :=
    Gen.ofRunsProg progApproxTwoSinTop (fun x => costApproxTwoSin x.p) genT12P hSinCost
      (fun x => progApproxTwoSin_runs x.p)
  let gExp : Gen t12Ctx (fun x => valOfNat (x.p + 6)) :=
    Gen.addNat genT12P (Gen.constNat 6)
  let gOneMinusRho : Gen t12Ctx (fun x => valOfDyadicC (oneMinusRho x.p)) :=
    Gen.congr
      (Gen.triple
        (Gen.subNat (Gen.shiftLNat (Gen.constNat 1) gExp (Small.add small_p_t12 (Small.const 6)))
          (Gen.constNat 1))
        (Gen.constInt 0) gExp)
      (fun x => by
        simp only [oneMinusRho, valOfDyadicC, valOfNat, valOfInt, one_mul]
        have h1 : 1 ≤ 2 ^ (x.p + 6) := Nat.one_le_two_pow
        have hcast : ((2 ^ (x.p + 6) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (x.p + 6) - 1 := by
          rw [Int.ofNat_sub h1]; push_cast; rfl
        rw [hcast])
  genMulD gTwoSin gOneMinusRho
    (Small.mono (Small.add small_p_t12 (Small.const 22)) (fun x => twoSinD_coordBitLen_le x.p))
    (Small.mono (Small.add small_p_t12 (Small.const 8)) (fun x => oneMinusRho_coordBitLen_le x.p))

/-- Deterministic polynomial-time generator for `valOfDyadicMat (initTargetD x.N x.p x.M)`. -/
def genInitTarget : Gen t12Ctx (fun x => valOfDyadicMat (initTargetD x.N x.p x.M)) :=
  let bCtx := Gen.bindCtx t12Ctx genAlpha0.small
  have h2qB : Small bCtx (fun x => 2 ^ Upper.qOf x.N) := small_twoPow_qOf_t12
  let g2qB : Gen bCtx (fun x => valOfNat (2 ^ Upper.qOf x.N)) :=
    Gen.liftBind (Gen.natPow (Gen.constNat 2) genQOf small_qOf_t12)
  let rowCtx := Gen.finArgCtx bCtx (fun x => 2 ^ Upper.qOf x.N) h2qB
  have h2qR : Small rowCtx (fun r => 2 ^ Upper.qOf r.x.N) := by
    rcases small_twoPow_qOf_t12 with ⟨k, hk⟩; exact ⟨k, fun r => hk r.x⟩
  let cellCtx := Gen.finArgCtx rowCtx (fun r => 2 ^ Upper.qOf r.x.N) h2qR
  let gN_c : Gen cellCtx (fun z => valOfNat z.x.x.N) :=
    Gen.liftFin (Gen.liftFin (Gen.liftBind genT12N))
  let gM_c : Gen cellCtx (fun z => valOfDyadicMat z.x.x.M) :=
    Gen.liftFin (Gen.liftFin (Gen.liftBind genT12M))
  let gA0_c : Gen cellCtx (fun z => valOfDyadicC (alpha0 z.x.x.p)) :=
    Gen.liftFin (Gen.liftFin (Gen.bindVal (hf₁ := genAlpha0.small)))
  let gI_c : Gen cellCtx (fun z => valOfNat z.x.i) := Gen.liftFin Gen.finIdx
  let gJ_c : Gen cellCtx (fun z => valOfNat z.i) := Gen.finIdx
  let gZero_c : Gen cellCtx (fun _ => valOfDyadicC dyadicZero) :=
    Gen.congr (Gen.triple (Gen.constInt 0) (Gen.constInt 0) (Gen.constNat 0)) (fun _ => rfl)
  let gOne_c : Gen cellCtx (fun _ => valOfDyadicC dyadicOne) :=
    Gen.congr (Gen.triple (Gen.constInt 1) (Gen.constInt 0) (Gen.constNat 0)) (fun _ => rfl)
  let gPad_c : Gen cellCtx (fun z =>
      valOfDyadicC (padDyadic z.x.x.N (Upper.qOf z.x.x.N) z.x.x.M ⟨z.x.i, z.x.hi⟩ ⟨z.i, z.hi⟩)) :=
    Gen.iteDep (Gen.ltNat gI_c gN_c)
      (Gen.iteDep (Gen.ltNat (Gen.liftSub gJ_c) (Gen.liftSub gN_c))
        (Gen.congr
          (Gen.getFinVec
            (Gen.getFinVec (Gen.liftSub (Gen.liftSub gM_c))
              (Gen.liftSub (Gen.liftSub gI_c))
              (fun z => of_decide_eq_true z.1.2))
            (Gen.liftSub (Gen.liftSub gJ_c))
            (fun z => of_decide_eq_true z.2))
          (fun z => by
            have hi : z.1.1.x.i < z.1.1.x.x.N := of_decide_eq_true z.1.2
            have hj : z.1.1.i < z.1.1.x.x.N := of_decide_eq_true z.2
            simp [padDyadic, hi, hj]))
        (Gen.congr (Gen.liftSub (Gen.liftSub gZero_c)) (fun z => by
          have hi : z.1.1.x.i < z.1.1.x.x.N := of_decide_eq_true z.1.2
          have hnj : ¬ z.1.1.i < z.1.1.x.x.N := of_decide_eq_false z.2
          simp [padDyadic, hi, hnj])))
      (Gen.congr
        (Gen.ite (Gen.eqVal (Gen.liftSub gI_c) (Gen.liftSub gJ_c))
          (Gen.liftSub gOne_c) (Gen.liftSub gZero_c))
        (fun z => by
          have hni : ¬ z.1.x.i < z.1.x.x.N := of_decide_eq_false z.2
          have hiff : (valOfNat z.1.x.i = valOfNat z.1.i) ↔ z.1.x.i = z.1.i :=
            ⟨fun h => valOfNat_inj h, congrArg valOfNat⟩
          simp only [padDyadic, hni, ↓reduceDIte]
          by_cases h : z.1.x.i = z.1.i
          · simp [h]
          · simp [h, mt hiff.1 h]))
  have hbAlpha : Small cellCtx (fun z => (alpha0 z.x.x.p).coordBitLen) := by
    rcases Small.add (Small.of_le_mul 2 small_p_t12 (fun _ => le_rfl)) (Small.const 30) with ⟨k, hk⟩
    exact ⟨k, fun z => le_trans (alpha0_coordBitLen_le z.x.x.p) (hk z.x.x)⟩
  have hbPad : Small cellCtx (fun z =>
      (padDyadic z.x.x.N (Upper.qOf z.x.x.N) z.x.x.M ⟨z.x.i, z.x.hi⟩ ⟨z.i, z.hi⟩).coordBitLen) := by
    rcases Small.max_of small_maxBitLen_t12 (Small.const 2) with ⟨k, hk⟩
    exact ⟨k, fun z => le_trans (padDyadic_coordBitLen_le _ _ _ _ _) (hk z.x.x)⟩
  let gCell : Gen cellCtx (fun z =>
      valOfDyadicC (initTargetD z.x.x.N z.x.x.p z.x.x.M ⟨z.x.i, z.x.hi⟩ ⟨z.i, z.hi⟩)) :=
    genMulD gA0_c gPad_c hbAlpha hbPad
  let gRow : Gen rowCtx (fun r =>
      valOfFinVec valOfDyadicC (initTargetD r.x.N r.x.p r.x.M ⟨r.i, r.hi⟩)) :=
    Gen.congr
      (Gen.tabulate (Γ := rowCtx) (fun r => 2 ^ Upper.qOf r.x.N)
        (fun r j => valOfDyadicC (initTargetD r.x.N r.x.p r.x.M ⟨r.i, r.hi⟩ j))
        (Gen.liftFin g2qB) h2qR gCell)
      (fun r => by simp only [valOfFinVec, valOfList, List.map_ofFn]; rfl)
  let gMat : Gen bCtx (fun x => valOfDyadicMat (initTargetD x.N x.p x.M)) :=
    Gen.congr
      (Gen.tabulate (Γ := bCtx) (fun x => 2 ^ Upper.qOf x.N)
        (fun x i => valOfFinVec valOfDyadicC (initTargetD x.N x.p x.M i))
        g2qB h2qB gRow)
      (fun x => by simp only [valOfDyadicMat, valOfFinVec, valOfList, List.map_ofFn]; rfl)
  Gen.bind genAlpha0 gMat

/-- Deterministic generator for `(qOf N, kOf p, 2^(kOf p + 1), initTargetD N p M, pubVal (mkPublicLevelData hq))`. -/
def genSetupBundle : Gen t12Ctx (fun x =>
    Val.arr [
      valOfNat (Upper.qOf x.N),
      valOfNat (Upper.kOf x.p),
      valOfNat (2 ^ (Upper.kOf x.p + 1)),
      valOfDyadicMat (initTargetD x.N x.p x.M),
      pubVal (mkPublicLevelData (le_max_left 4095 (Nat.clog 2 x.N)))
    ]) :=
  let gPub : Gen t12Ctx (fun x =>
      pubVal (mkPublicLevelData (le_max_left 4095 (Nat.clog 2 x.N)))) :=
    Gen.precomp (Γ₁ := t12Ctx) (Γ₂ := qCtx)
      (h := fun x => ⟨Upper.qOf x.N, le_max_left 4095 (Nat.clog 2 x.N)⟩)
      genQOf small_twoPow_qOf_t12 genPublicLevelData
  Gen.arr5 genQOf genKOf genPCount genInitTarget gPub

end InitTarget

/-! ## Section 6: Sequential `P`-Stage Residual Loop and Label Reordering -/

section ResidualLoop

/-- Generalized uniform `maxBitLen` bound when every entry exponent is at most `E` and
`‖M.toMat‖ ≤ K`. -/
theorem dyadicMat_maxBitLen_le_of_exp_norm {N : ℕ} (M : DyadicMat N) (E K : ℕ)
    (hE : ∀ i j, (M i j).e ≤ E) (hN : ‖M.toMat‖ ≤ (K : ℝ)) :
    M.maxBitLen ≤ E + K.size + 1 := by
  let M' := matAlignToD M E
  have hE' : ∀ i j, (M' i j).e = E := fun i j => alignD_e (M i j) (hE i j)
  have hN' : ‖M'.toMat‖ ≤ (K : ℝ) := by rw [matAlignToD_toMat]; exact hN
  unfold DyadicMat.maxBitLen
  refine Finset.sup_le fun p _ => ?_
  obtain ⟨hre', him'⟩ := dyadicMat_abs_le_of_norm M' E K hE' hN' p.1 p.2
  have hM'def : M' p.1 p.2 =
      ⟨(M p.1 p.2).re * (2 : ℤ) ^ (E - (M p.1 p.2).e),
       (M p.1 p.2).im * (2 : ℤ) ^ (E - (M p.1 p.2).e), E⟩ := by
    simp [M', matAlignToD, alignD, hE p.1 p.2]
  have hpow_pos : 0 < 2 ^ (E - (M p.1 p.2).e) := Nat.two_pow_pos _
  have hpow_eq : K * 2 ^ E = (K * 2 ^ (M p.1 p.2).e) * 2 ^ (E - (M p.1 p.2).e) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (hE p.1 p.2)]
  have hre : (M p.1 p.2).re.natAbs ≤ K * 2 ^ E := by
    rw [hM'def] at hre'
    have hmul : (M p.1 p.2).re.natAbs * 2 ^ (E - (M p.1 p.2).e) ≤
        (K * 2 ^ (M p.1 p.2).e) * 2 ^ (E - (M p.1 p.2).e) := by
      rw [← hpow_eq]; simpa [Int.natAbs_mul, Int.natAbs_pow] using hre'
    have h1 := Nat.le_of_mul_le_mul_right hmul hpow_pos
    exact h1.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by norm_num) (hE p.1 p.2)))
  have him : (M p.1 p.2).im.natAbs ≤ K * 2 ^ E := by
    rw [hM'def] at him'
    have hmul : (M p.1 p.2).im.natAbs * 2 ^ (E - (M p.1 p.2).e) ≤
        (K * 2 ^ (M p.1 p.2).e) * 2 ^ (E - (M p.1 p.2).e) := by
      rw [← hpow_eq]; simpa [Int.natAbs_mul, Int.natAbs_pow] using him'
    have h1 := Nat.le_of_mul_le_mul_right hmul hpow_pos
    exact h1.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by norm_num) (hE p.1 p.2)))
  have hsize : ∀ m : ℕ, m ≤ K * 2 ^ E → m.size ≤ E + K.size := fun m hm => by
    apply Nat.size_le.mpr
    have hK : K < 2 ^ K.size := Nat.size_le.mp le_rfl
    calc m ≤ K * 2 ^ E := hm
      _ < 2 ^ K.size * 2 ^ E := Nat.mul_lt_mul_of_pos_right hK (by positivity)
      _ = 2 ^ (E + K.size) := by rw [← pow_add, add_comm]
  unfold DyadicC.coordBitLen
  have h1 := hsize _ hre
  have h2 := hsize _ him
  have h3 := hE p.1 p.2
  omega

/-- Entrywise multiplication by `2` preserving every dyadic exponent `e`. -/
def matScaleTwoD {N : ℕ} (A : DyadicMat N) : DyadicMat N :=
  fun i j => scalePow2D (A i j) 1

lemma matScaleTwoD_e {N : ℕ} (A : DyadicMat N) (i j : Fin N) :
    (matScaleTwoD A i j).e = (A i j).e := by
  simp [matScaleTwoD, scalePow2D]

lemma matScaleTwoD_toMat {N : ℕ} (A : DyadicMat N) :
    (matScaleTwoD A).toMat = (2 : ℂ) • A.toMat := by
  ext i j
  simp [matScaleTwoD, DyadicMat.toMat, scalePow2D_toComplex, mul_comm]

/-- Exact dyadic residual update `A_{j+1} = 2 · (A_j - B_j)` preserving the exponent ceiling. -/
def residStepD {N : ℕ} (A B : DyadicMat N) : DyadicMat N :=
  matScaleTwoD (matSubD A B)

lemma residStepD_e {N : ℕ} (A B : DyadicMat N) (i j : Fin N) :
    (residStepD A B i j).e = max (A i j).e (B i j).e := by
  rw [residStepD, matScaleTwoD_e, matSubD, subD_e]

lemma residStepD_toMat {N : ℕ} (A B : DyadicMat N) :
    (residStepD A B).toMat = (2 : ℂ) • (A.toMat - B.toMat) := by
  rw [residStepD, matScaleTwoD_toMat, matSubD_toMat]

lemma residStepD_toOpFin {q : ℕ} (A B : DyadicMat (2 ^ q)) :
    (residStepD A B).toOpFin q = (2 : ℂ) • (A.toOpFin q - B.toOpFin q) := by
  ext a b
  simp [DyadicMat.toOpFin, residStepD_toMat]

/-- Argument structure for the residual update step `(A, B)`. -/
structure ResidPairArg where
  N : ℕ
  A : DyadicMat N
  B : DyadicMat N

/-- Context for deterministic dyadic residual update `(A, B) ↦ 2 · (A - B)`. -/
def residPairCtx : GenCtx where
  X := ResidPairArg
  size z := z.N + max z.A.maxBitLen z.B.maxBitLen + 2
  input z := valOfPair (valOfDyadicMat z.A) (valOfDyadicMat z.B)
  ge _ := by omega
  small := by
    refine ⟨4, fun z => ?_⟩
    set b := max z.A.maxBitLen z.B.maxBitLen
    set S := z.N + b + 2
    have hA := bitLen_valOfDyadicMat_le z.A
    have hB := bitLen_valOfDyadicMat_le z.B
    have hAb : z.A.maxBitLen ≤ b := le_max_left _ _
    have hBb : z.B.maxBitLen ≤ b := le_max_right _ _
    have hN : z.N ≤ S := by omega
    have hb : b ≤ S := by omega
    have hnn : z.N * z.N ≤ S * S := Nat.mul_le_mul hN hN
    have hmulA : z.N * z.N * (3 * z.A.maxBitLen + 8) ≤ S * S * (3 * S + 8) :=
      Nat.mul_le_mul hnn (by omega)
    have hmulB : z.N * z.N * (3 * z.B.maxBitLen + 8) ≤ S * S * (3 * S + 8) :=
      Nat.mul_le_mul hnn (by omega)
    rw [bitLen_valOfPair]
    unfold polyBd
    nlinarith [sq_nonneg S, mul_self_nonneg (S + 2)]

/-- Generator for entrywise multiplication of a `DyadicC` by `2` preserving exponent `e`. -/
private def genScaleTwoD {Γ : GenCtx} {x : Γ.X → DyadicC}
    (gx : Gen Γ (fun a => valOfDyadicC (x a))) :
    Gen Γ (fun a => valOfDyadicC (scalePow2D (x a) 1)) :=
  Gen.unaryOp
    (fun e => eTriple (.shiftL (.get e (.const 0)) (.const 1))
                      (.shiftL (.get e (.const 1)) (.const 1))
                      (.get e (.const 2)))
    (fun a => valOfDyadicC (scalePow2D (x a) 1))
    (fun a => 40 * (valOfDyadicC (x a)).bitLen + 80)
    gx
    (fun a env h2 => by
      obtain ⟨h0v, _⟩ := evalExpr_get_valOfDyadicC_0 env (.var 2) (x a) h2
      obtain ⟨h1v, _⟩ := evalExpr_get_valOfDyadicC_1 env (.var 2) (x a) h2
      obtain ⟨h2v, _⟩ := evalExpr_get_valOfDyadicC_2 env (.var 2) (x a) h2
      obtain ⟨hs0v, _⟩ := evalExpr_shiftL_int env (.get (.var 2) (.const 0)) (.const 1) (x a).re 1 h0v rfl
      obtain ⟨hs1v, _⟩ := evalExpr_shiftL_int env (.get (.var 2) (.const 1)) (.const 1) (x a).im 1 h1v rfl
      exact (evalExpr_eTriple env _ _ _ _ _ _ hs0v hs1v h2v).1)
    (fun a env h2 => by
      obtain ⟨h0v, h0c⟩ := evalExpr_get_valOfDyadicC_0 env (.var 2) (x a) h2
      obtain ⟨h1v, h1c⟩ := evalExpr_get_valOfDyadicC_1 env (.var 2) (x a) h2
      obtain ⟨h2v, h2c⟩ := evalExpr_get_valOfDyadicC_2 env (.var 2) (x a) h2
      obtain ⟨hs0v, hs0c⟩ := evalExpr_shiftL_int env (.get (.var 2) (.const 0)) (.const 1) (x a).re 1 h0v rfl
      obtain ⟨hs1v, hs1c⟩ := evalExpr_shiftL_int env (.get (.var 2) (.const 1)) (.const 1) (x a).im 1 h1v rfl
      rw [(evalExpr_eTriple env _ _ _ _ _ _ hs0v hs1v h2v).2, hs0c, hs1c, h0c, h1c, h2c]
      have hre := int_natAbs_mul_two_pow_size_le (x a).re 1
      have him := int_natAbs_mul_two_pow_size_le (x a).im 1
      have hbl := bitLen_valOfDyadicC (x a)
      have h1s : (1 : ℕ).size = 1 := nat_size_one
      simp only [evalExpr, h2, bitLen_valOfInt, bitLen_valOfNat, Val.bitLen_int,
        Int.natAbs_one, h1s] at hbl ⊢
      omega)
    (Small.add (Small.of_le_mul 40 gx.small (fun _ => le_rfl)) (Small.const 80))

/-- Deterministic polynomial-time generator for `valOfDyadicMat (residStepD z.A z.B)`. -/
def genResidStep : Gen residPairCtx (fun z => valOfDyadicMat (residStepD z.A z.B)) :=
  let gSub : Gen residPairCtx (fun z => valOfDyadicMat (matSubD z.A z.B)) :=
    Gen.ofSmallSpec
      (.assign 2 (.get (.var 0) (.const 0)) ;;
       .assign 3 (.get (.var 0) (.const 1)) ;;
       progMatSubD 2 3 1 5) (by
      let Bsub : residPairCtx.X → ℕ := fun z =>
        costMatBinOpD z.N (max z.A.maxBitLen z.B.maxBitLen)
      have hBsub : Small residPairCtx Bsub := by
        refine Small.mono
          (Small.of_le_mul 600
            (Small.mul (Small.pow_const Small.size 4) (Small.add Small.size (Small.const 4)))
            (fun _ => le_rfl)) fun z => ?_
        unfold Bsub costMatBinOpD
        dsimp only [residPairCtx]
        have h1 : (z.N + 1) ^ 4 ≤ (z.N + max z.A.maxBitLen z.B.maxBitLen + 2) ^ 4 :=
          Nat.pow_le_pow_left (by omega) 4
        have h2 : max z.A.maxBitLen z.B.maxBitLen + 4 ≤
            (z.N + max z.A.maxBitLen z.B.maxBitLen + 2) + 4 := by omega
        calc 600 * (z.N + 1) ^ 4 * (max z.A.maxBitLen z.B.maxBitLen + 4)
            = 600 * ((z.N + 1) ^ 4 * (max z.A.maxBitLen z.B.maxBitLen + 4)) := by ring
          _ ≤ 600 * ((z.N + max z.A.maxBitLen z.B.maxBitLen + 2) ^ 4 *
              ((z.N + max z.A.maxBitLen z.B.maxBitLen + 2) + 4)) :=
              Nat.mul_le_mul_left 600 (Nat.mul_le_mul h1 h2)
      let Bin : residPairCtx.X → ℕ := fun z => 2 * (residPairCtx.input z).bitLen + 10
      have hBin : Small residPairCtx Bin :=
        Small.add (Small.of_le_mul 2 residPairCtx.small (fun _ => le_rfl)) (Small.const 10)
      refine ⟨fun z => 1 + Bin z + (1 + Bin z + Bsub z),
        Small.add (Small.add (Small.const 1) hBin)
          (Small.add (Small.add (Small.const 1) hBin) hBsub),
        fun z => ?_⟩
      have h1 : DetSpec (.assign 2 (.get (.var 0) (.const 0)))
          (fun env => env 0 = valOfPair (valOfDyadicMat z.A) (valOfDyadicMat z.B))
          (fun env env' => env' = envSet env 2 (valOfDyadicMat z.A))
          (fun _ => Bin z) :=
        detSpec_assign_const 2 (.get (.var 0) (.const 0)) _ (fun _ => valOfDyadicMat z.A) (Bin z)
          (fun env h0 => by simp [evalExpr, h0, valOfPair])
          (fun env h0 => by
            simp only [evalExpr, h0, valOfPair, List.getD, List.getElem?_cons_zero, Option.getD_some,
              Val.bitLen_int, Int.natAbs_zero, Nat.size_zero, Int.toNat_zero, Bin, residPairCtx,
              Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            omega)
      have h2 : DetSpec (.assign 3 (.get (.var 0) (.const 1)))
          (fun env => env 0 = valOfPair (valOfDyadicMat z.A) (valOfDyadicMat z.B) ∧
            env 2 = valOfDyadicMat z.A)
          (fun env env' => env' = envSet env 3 (valOfDyadicMat z.B))
          (fun _ => Bin z) :=
        detSpec_assign_const 3 (.get (.var 0) (.const 1)) _ (fun _ => valOfDyadicMat z.B) (Bin z)
          (fun env h0 => by simp [evalExpr, h0.1, valOfPair])
          (fun env h0 => by
            have h1s : (1 : ℕ).size = 1 := nat_size_one
            simp only [evalExpr, h0.1, valOfPair, List.getD, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.getD_some, Val.bitLen_int, Int.natAbs_one, h1s,
              Int.toNat_one, Bin, residPairCtx, Val.bitLen_arr, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil]
            omega)
      have h3 := progMatSubD_spec 2 3 1 5 z.N z.A z.B (Or.inl (by omega))
      have h23 : DetSpec (.assign 3 (.get (.var 0) (.const 1)) ;; progMatSubD 2 3 1 5)
          (fun env => env 0 = valOfPair (valOfDyadicMat z.A) (valOfDyadicMat z.B) ∧
            env 2 = valOfDyadicMat z.A)
          (fun _ env' => env' 1 = valOfDyadicMat (matSubD z.A z.B))
          (fun _ => 1 + Bin z + Bsub z) :=
        detSpec_seq_const h2 h3
          (fun env env₁ ⟨_, h2eq⟩ hset _ =>
            ⟨by rw [hset, envSet_ne _ (by omega)]; exact h2eq, by rw [hset, envSet_self]⟩)
          (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const h1 h23
        (fun env env₁ h0 hset _ =>
          ⟨by rw [hset, envSet_ne _ (by omega)]; exact h0, by rw [hset, envSet_self]⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂))
  let bCtx := Gen.bindCtx residPairCtx gSub.small
  have hNB : Small bCtx (fun z => z.N) :=
    Small.mono Small.size (fun z => by dsimp [bCtx, Gen.bindCtx, residPairCtx]; omega)
  let gSubB : Gen bCtx (fun z => valOfDyadicMat (matSubD z.A z.B)) :=
    Gen.bindVal (hf₁ := gSub.small)
  let gNB : Gen bCtx (fun z => valOfNat z.N) :=
    Gen.congr
      (Gen.lenArr (Γ := bCtx)
        (xs := fun z : bCtx.X => (List.ofFn (id : Fin z.N → Fin z.N)).map
          (fun i => valOfFinVec valOfDyadicC (matSubD z.A z.B i))) gSubB)
      (fun z => by simp)
  let rowCtx := Gen.finArgCtx bCtx (fun z => z.N) hNB
  have hNR : Small rowCtx (fun r => r.x.N) := by
    rcases hNB with ⟨k, hk⟩; exact ⟨k, fun r => hk r.x⟩
  let cellCtx := Gen.finArgCtx rowCtx (fun r => r.x.N) hNR
  let gSub_c : Gen cellCtx (fun w => valOfDyadicMat (matSubD w.x.x.A w.x.x.B)) :=
    Gen.liftFin (Gen.liftFin gSubB)
  let gRow_c : Gen cellCtx (fun w =>
      valOfFinVec valOfDyadicC (matSubD w.x.x.A w.x.x.B ⟨w.x.i, w.x.hi⟩)) :=
    Gen.getFinVec gSub_c (Gen.liftFin Gen.finIdx) (fun w => w.x.hi)
  let gEntry_c : Gen cellCtx (fun w =>
      valOfDyadicC (matSubD w.x.x.A w.x.x.B ⟨w.x.i, w.x.hi⟩ ⟨w.i, w.hi⟩)) :=
    Gen.getFinVec gRow_c Gen.finIdx (fun w => w.hi)
  let gCell : Gen cellCtx (fun w =>
      valOfDyadicC (residStepD w.x.x.A w.x.x.B ⟨w.x.i, w.x.hi⟩ ⟨w.i, w.hi⟩)) :=
    genScaleTwoD gEntry_c
  let gRow : Gen rowCtx (fun r =>
      valOfFinVec valOfDyadicC (residStepD r.x.A r.x.B ⟨r.i, r.hi⟩)) :=
    Gen.congr
      (Gen.tabulate (Γ := rowCtx) (fun r => r.x.N)
        (fun r j => valOfDyadicC (residStepD r.x.A r.x.B ⟨r.i, r.hi⟩ j))
        (Gen.liftFin gNB) hNR gCell)
      (fun r => by simp only [valOfFinVec, valOfList, List.map_ofFn]; rfl)
  let gMat : Gen bCtx (fun z => valOfDyadicMat (residStepD z.A z.B)) :=
    Gen.congr
      (Gen.tabulate (Γ := bCtx) (fun z => z.N)
        (fun z i => valOfFinVec valOfDyadicC (residStepD z.A z.B i))
        gNB hNB gRow)
      (fun z => by simp only [valOfDyadicMat, valOfFinVec, valOfList, List.map_ofFn]; rfl)
  Gen.bind gSub gMat

/-- Standalone deterministic program computing `valOfDyadicMat (residStepD A B)` from
`valOfPair (valOfDyadicMat A) (valOfDyadicMat B)` at register `0` into register `1`. -/
def progResidStep : DetProg := genResidStep.prog

theorem progResidStep_spec {N : ℕ} (A B : DyadicMat N) :
    DetSpec progResidStep
      (fun env => env 0 = valOfPair (valOfDyadicMat A) (valOfDyadicMat B))
      (fun _ env' => env' 1 = valOfDyadicMat (residStepD A B))
      (fun _ => polyBd genResidStep.k (N + max A.maxBitLen B.maxBitLen + 2)) :=
  genResidStep.spec ⟨N, A, B⟩

/-- Congruence lemma for `Precision.resid`: depends only on blocks at indices `< j`. -/
lemma resid_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ : Matrix ι ι ℂ) (B₁ B₂ : ℕ → Matrix ι ι ℂ) :
    ∀ j, (∀ i < j, B₁ i = B₂ i) → Precision.resid A₀ B₁ j = Precision.resid A₀ B₂ j
  | 0, _ => rfl
  | j + 1, h => by
      simp only [Precision.resid]
      rw [resid_congr A₀ B₁ B₂ j (fun i hi => h i (by omega)), h j (by omega)]

/-- Appending one element to `valOfFinVec` corresponds to `Fin.snoc`. -/
lemma valOfFinVec_snoc {α : Type*} {n : ℕ} (enc : α → Val) (xs : Fin n → α) (x : α) :
    Val.arr ((List.ofFn xs).map enc ++ [enc x]) =
      valOfFinVec enc (Fin.snoc (α := fun _ => α) xs x) := by
  unfold valOfFinVec valOfList
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.length_map, List.length_ofFn] at hi₂
    rw [List.getElem_map, List.getElem_ofFn]
    by_cases hlt : i < n
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_ofFn]
      have hcast : (⟨i, hi₂⟩ : Fin (n + 1)) = (⟨i, hlt⟩ : Fin n).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    · have heq : i = n := by omega
      have hlast : (⟨i, hi₂⟩ : Fin (n + 1)) = Fin.last n := Fin.ext heq
      rw [hlast, Fin.snoc_last, List.getElem_append_right (by simp; omega)]
      simp [heq]

/-- Sequential `P`-stage Las Vegas residual-chain loop:
given `[q, P, A₀]` in register `0`, runs `SP.prog` sequentially `P` times, updating
`A_{j+1} = 2 · (A_j - B_j)` via `progResidStep` and collecting `[x_0, ..., x_{P-1}]` in reg `1`. -/
def progResidualLoop (SP : CompiledSingleProg) : RandomProg :=
  .assign 2 (.get (.var 0) (.const 0)) ;;
  .assign 3 (.get (.var 0) (.const 1)) ;;
  .assign 4 (.get (.var 0) (.const 2)) ;;
  .assign 5 .emptyArr ;;
  progForR 6 3 (
    .assign 7 (ePair (.var 2) (.var 4)) ;;
    callRandProg SP.prog 7 8 12 ;;
    .assign 9 (.get (.var 8) (.const 0)) ;;
    .assign 10 (.get (.var 8) (.const 1)) ;;
    .assign 5 (.push (.var 5) (.var 9)) ;;
    .assign 7 (ePair (.var 4) (.var 10)) ;;
    Stmt.lift (callProg progResidStep 7 4 12)
  ) ;;
  .assign 1 (.var 5)

/-- Uniform upper bound on the bit length of any `FDesc` at root height `kk q + 1`. -/
lemma bitLen_valOfFDesc_root_le {q : ℕ} (hq : 4095 ≤ q)
    (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    (valOfFDesc (Depth.kk q + 1) x).bitLen ≤ (90 + 5 * q) * (2 ^ q) ^ 2 := by
  have h1 := bitLen_valOfFDesc_le hq (Depth.kk q + 1) le_rfl x
  rw [bB_root q] at h1
  have hkk := kk_succ_le q
  exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))

/-- Pure linear combination helper with opaque natural arguments so `omega` needs no unfolding. -/
private lemma residLoop_combine_le
    (B_q B_P L_A L_B L_x L_xs L_out B_res B_sp M_sp P Psz c5 E1 U : ℕ)
    (h1c : 1 ≤ c5) (hUc : U ≤ c5) (hPsz : Psz ≤ U) (hPU : P ≤ U)
    (hBq : B_q ≤ 2 * c5) (hBP : B_P ≤ 2 * c5) (hLA : L_A ≤ 12 * c5) (hLB : L_B ≤ 12 * c5)
    (hLx : L_x ≤ 95 * c5) (hLxs : L_xs ≤ 97 * c5) (hLout : L_out ≤ 120 * c5)
    (h2000 : 2000 * c5 ≤ E1) (h3M : 3 * M_sp ≤ E1) (hRes : B_res ≤ E1) (hSP : B_sp ≤ E1)
    (h1U : 1 ≤ U) (h6 : 6 ≤ U ^ 2) :
    let B_step :=
      (3 * B_q + 2 * L_A + 4) +
      (3 * M_sp + 4 + (B_q + L_A + 3) + L_out) +
      (2 * L_out + 10) +
      (2 * L_out + 10) +
      (2 * L_xs + 2 * L_x) +
      (3 * L_A + 2 * L_B + 4) +
      (2 + (L_A + L_B + 3) + B_res + L_A) + 20
    let B_get := 2 * (B_q + B_P + L_A + 4) + 12
    1 + B_get + (1 + B_get + (1 + B_get + (1 + 1 +
      (1 + ((5 * Psz + 20) + P * ((7 * Psz + 28) + (B_step + B_sp))) + L_xs)))) ≤
    U ^ 2 * (U * E1) := by
  intro B_step B_get
  have hBget : B_get ≤ 60 * c5 := by dsimp only [B_get]; omega
  have hBstep : B_step ≤ 3 * M_sp + 2000 * c5 + B_res := by dsimp only [B_step]; omega
  have hBody : (7 * Psz + 28) + (B_step + B_sp) ≤ 5 * E1 := by omega
  have hLoop : P * ((7 * Psz + 28) + (B_step + B_sp)) ≤ 5 * (U * E1) := by
    calc P * ((7 * Psz + 28) + (B_step + B_sp)) ≤ U * (5 * E1) := Nat.mul_le_mul hPU hBody
      _ = 5 * (U * E1) := by ring
  have hE1_le : E1 ≤ U * E1 := Nat.le_mul_of_pos_left E1 h1U
  have hRest : 1 + B_get + (1 + B_get + (1 + B_get + (1 + 1 + (1 + (5 * Psz + 20) + L_xs)))) ≤
      U * E1 := by omega
  have hTot : 1 + B_get + (1 + B_get + (1 + B_get + (1 + 1 +
      (1 + ((5 * Psz + 20) + P * ((7 * Psz + 28) + (B_step + B_sp))) + L_xs)))) ≤
      6 * (U * E1) := by omega
  exact le_trans hTot (Nat.mul_le_mul_right _ h6)

/-- Pure arithmetic polynomial upper bound for the total expected cost of `progResidualLoop`. -/
private lemma residLoop_cost_poly_le (q P N A0mb matMax C_b kSP kR M_sp : ℕ)
    (hN2 : 2 ≤ N) (hqN : q ≤ N) (hmatMax : matMax ≤ A0mb) :
    let cB := C_b + 1
    let S := N + P + A0mb
    let E_unif := max matMax (C_b * (N + 1) ^ 2)
    let B_A := max A0mb (E_unif + 2)
    let B_B := C_b * (N + 1) ^ 2
    let L_A := 1 + 2 * N + N * N * (3 * B_A + 8)
    let L_B := 1 + 2 * N + N * N * (3 * B_B + 8)
    let L_x := (90 + 5 * q) * N ^ 2
    let L_xs := 1 + P * (1 + L_x)
    let L_out := L_x + L_B + 3
    let B_q := q + 2
    let B_P := P + 2
    let B_res := polyBd kR (N + max B_A B_B + 2)
    let B_step_nat :=
      (3 * B_q + 2 * L_A + 4) +
      (3 * M_sp + 4 + (B_q + L_A + 3) + L_out) +
      (2 * L_out + 10) +
      (2 * L_out + 10) +
      (2 * L_xs + 2 * L_x) +
      (3 * L_A + 2 * L_B + 4) +
      (2 + (L_A + L_B + 3) + B_res + L_A) + 20
    let B_get := 2 * (B_q + B_P + L_A + 4) + 12
    1 + B_get + (1 + B_get + (1 + B_get + (1 + 1 +
      (1 + ((5 * P.size + 20) + P * ((7 * P.size + 28) + (B_step_nat + polyBd kSP (N + B_A)))) +
        L_xs)))) ≤
    polyBd ((cB + 3) * (kSP + kR + 1) + M_sp + 15) S := by
  intro cB S E_unif B_A B_B L_A L_B L_x L_xs L_out B_q B_P B_res B_step_nat B_get
  set U := S + 2
  have hU4 : 4 ≤ U := by dsimp only [U, S]; omega
  have hU1 : 1 ≤ U := by omega
  have hN_U : N ≤ U := by dsimp only [U, S]; omega
  have hP_U : P ≤ U := by dsimp only [U, S]; omega
  have hP_sz : P.size ≤ U := le_trans (nat_size_le_self P) hP_U
  have hq_U : q ≤ U := le_trans hqN hN_U
  have hN1_U : N + 1 ≤ U := by dsimp only [U, S]; omega
  have hcB1 : 1 ≤ cB := by dsimp only [cB]; omega
  have hcB_U : cB ≤ U ^ cB := nat_le_polyBd_self cB S
  have hMsp_U : M_sp ≤ U ^ M_sp := nat_le_polyBd_self M_sp S
  have hcB_succ_U : cB + 1 ≤ U ^ cB := by
    have h4 : ∀ m : ℕ, m + 2 ≤ 4 ^ (m + 1) := fun m => by
      induction m with
      | zero => decide
      | succ r ihr => rw [pow_succ]; omega
    exact le_trans (h4 C_b) (Nat.pow_le_pow_left hU4 (C_b + 1))
  have hB_B_le : B_B ≤ cB * U ^ 2 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hN1_U 2)
  have hB_A_le : B_A ≤ cB * U ^ 2 + U + 2 := by
    have h1 : A0mb ≤ U := by dsimp only [U, S]; omega
    dsimp only [B_A, E_unif]; omega
  have hU_sq : U + 2 ≤ U ^ 2 := by nlinarith
  have hU_23 : 2 * U ^ 2 ≤ U ^ 3 := by rw [pow_succ]; nlinarith
  have hB_A_U3 : B_A ≤ cB * U ^ 3 := by
    have h1 : cB * U ^ 2 + U ^ 2 ≤ cB * (2 * U ^ 2) := by
      have : U ^ 2 ≤ cB * U ^ 2 := Nat.le_mul_of_pos_left _ hcB1
      linarith
    have h2 : cB * (2 * U ^ 2) ≤ cB * U ^ 3 := Nat.mul_le_mul_left cB hU_23
    omega
  have hU1_3 : 1 ≤ U ^ 3 := Nat.one_le_pow 3 U hU1
  have hU1_4 : 1 ≤ U ^ 4 := Nat.one_le_pow 4 U hU1
  have hU1_5 : 1 ≤ U ^ 5 := Nat.one_le_pow 5 U hU1
  have hU_3 : U ≤ U ^ 3 := Nat.le_self_pow (by decide) U
  have hU_5 : U ≤ U ^ 5 := Nat.le_self_pow (by decide) U
  have hU2_3 : U ^ 2 ≤ U ^ 3 := Nat.pow_le_pow_right hU1 (by decide)
  have hU3_5 : U ^ 3 ≤ U ^ 5 := Nat.pow_le_pow_right hU1 (by decide)
  have hU4_5 : U ^ 4 ≤ U ^ 5 := Nat.pow_le_pow_right hU1 (by decide)
  have hcB_U3 : U ^ 3 ≤ cB * U ^ 3 := Nat.le_mul_of_pos_left _ hcB1
  have hcB_U5 : U ^ 5 ≤ cB * U ^ 5 := Nat.le_mul_of_pos_left _ hcB1
  set c3 := cB * U ^ 3
  set c5 := cB * U ^ 5
  have hNN : N * N ≤ U ^ 2 := by rw [sq]; exact Nat.mul_le_mul hN_U hN_U
  have hL_A_le : L_A ≤ 12 * c5 := by
    have h1 : 3 * B_A + 8 ≤ 11 * c3 := by omega
    have h2 : N * N * (3 * B_A + 8) ≤ U ^ 2 * (11 * c3) := Nat.mul_le_mul hNN h1
    have h3 : U ^ 2 * (11 * c3) = 11 * c5 := by dsimp only [c3, c5]; ring
    dsimp only [L_A]; omega
  have hL_B_le : L_B ≤ 12 * c5 := by
    have hBB3 : B_B ≤ c3 := le_trans hB_B_le (Nat.mul_le_mul_left cB hU2_3)
    have h1 : 3 * B_B + 8 ≤ 11 * c3 := by omega
    have h2 : N * N * (3 * B_B + 8) ≤ U ^ 2 * (11 * c3) := Nat.mul_le_mul hNN h1
    have h3 : U ^ 2 * (11 * c3) = 11 * c5 := by dsimp only [c3, c5]; ring
    dsimp only [L_B]; omega
  have hL_x_le : L_x ≤ 95 * U ^ 3 := by
    have h1 : 90 + 5 * q ≤ 95 * U := by omega
    have h2 : (90 + 5 * q) * N ^ 2 ≤ (95 * U) * U ^ 2 :=
      Nat.mul_le_mul h1 (Nat.pow_le_pow_left hN_U 2)
    have h3 : 95 * U * U ^ 2 = 95 * U ^ 3 := by ring
    dsimp only [L_x]; omega
  have hL_xs_le : L_xs ≤ 97 * U ^ 4 := by
    have h1 : 1 + L_x ≤ 96 * U ^ 3 := by omega
    have h2 : P * (1 + L_x) ≤ U * (96 * U ^ 3) := Nat.mul_le_mul hP_U h1
    have h3 : U * (96 * U ^ 3) = 96 * U ^ 4 := by ring
    dsimp only [L_xs]; omega
  have hL_out_le : L_out ≤ 120 * c5 := by
    dsimp only [L_out]; omega
  have hSP_nat : polyBd kSP (N + B_A) ≤ U ^ ((cB + 3) * kSP) := by
    have harg : N + B_A + 2 ≤ U ^ (cB + 3) := by
      have h1 : N + B_A + 2 ≤ (cB + 1) * U ^ 3 := by
        have : (cB + 1) * U ^ 3 = c3 + U ^ 3 := by dsimp only [c3]; ring
        omega
      calc N + B_A + 2 ≤ (cB + 1) * U ^ 3 := h1
        _ ≤ U ^ cB * U ^ 3 := Nat.mul_le_mul_right _ hcB_succ_U
        _ = U ^ (cB + 3) := (pow_add U cB 3).symm
    calc polyBd kSP (N + B_A) = (N + B_A + 2) ^ kSP := rfl
      _ ≤ (U ^ (cB + 3)) ^ kSP := Nat.pow_le_pow_left harg kSP
      _ = U ^ ((cB + 3) * kSP) := (pow_mul U (cB + 3) kSP).symm
  have hRes_nat : B_res ≤ U ^ ((cB + 3) * kR) := by
    have hBB3 : B_B ≤ c3 := le_trans hB_B_le (Nat.mul_le_mul_left cB hU2_3)
    have hmax : max B_A B_B ≤ c3 := max_le hB_A_U3 hBB3
    have harg : N + max B_A B_B + 2 + 2 ≤ U ^ (cB + 3) := by
      have h1 : N + max B_A B_B + 4 ≤ (cB + 1) * U ^ 3 := by
        have : (cB + 1) * U ^ 3 = c3 + U ^ 3 := by dsimp only [c3]; ring
        omega
      calc N + max B_A B_B + 2 + 2 = N + max B_A B_B + 4 := by omega
        _ ≤ (cB + 1) * U ^ 3 := h1
        _ ≤ U ^ cB * U ^ 3 := Nat.mul_le_mul_right _ hcB_succ_U
        _ = U ^ (cB + 3) := (pow_add U cB 3).symm
    calc B_res = (N + max B_A B_B + 2 + 2) ^ kR := rfl
      _ ≤ (U ^ (cB + 3)) ^ kR := Nat.pow_le_pow_left harg kR
      _ = U ^ ((cB + 3) * kR) := (pow_mul U (cB + 3) kR).symm
  set E_top : ℕ := (cB + 3) * (kSP + kR + 1) + M_sp + 12
  have hE_sp : (cB + 3) * kSP ≤ E_top :=
    calc (cB + 3) * kSP ≤ (cB + 3) * (kSP + kR + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ E_top := by dsimp only [E_top]; omega
  have hE_r : (cB + 3) * kR ≤ E_top :=
    calc (cB + 3) * kR ≤ (cB + 3) * (kSP + kR + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ E_top := by dsimp only [E_top]; omega
  have hE_cB : cB + 11 ≤ E_top := by
    have : cB + 3 ≤ (cB + 3) * (kSP + kR + 1) := Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [E_top]; omega
  have hE_Msp : M_sp + 1 ≤ E_top := by dsimp only [E_top]; omega
  have h2000 : 2000 ≤ U ^ 6 := le_trans (by decide : 2000 ≤ 4 ^ 6) (Nat.pow_le_pow_left hU4 6)
  have h2000_cB : 2000 * c5 ≤ U ^ E_top := by
    calc 2000 * c5 = 2000 * cB * U ^ 5 := by dsimp only [c5]; ring
      _ ≤ U ^ 6 * U ^ cB * U ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h2000 hcB_U)
      _ = U ^ (cB + 11) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ U ^ E_top := Nat.pow_le_pow_right hU1 hE_cB
  have h3Msp : 3 * M_sp ≤ U ^ E_top := by
    calc 3 * M_sp ≤ U * U ^ M_sp := Nat.mul_le_mul (by omega) hMsp_U
      _ = U ^ (M_sp + 1) := (pow_succ' U M_sp).symm
      _ ≤ U ^ E_top := Nat.pow_le_pow_right hU1 hE_Msp
  have hU5_c5 : U ^ 5 ≤ c5 := hcB_U5
  have hU1_c5 : 1 ≤ c5 := le_trans hU1_5 hU5_c5
  have hU_c5 : U ≤ c5 := le_trans hU_5 hU5_c5
  have hBq_c5 : B_q ≤ 2 * c5 := by dsimp only [B_q]; omega
  have hBP_c5 : B_P ≤ 2 * c5 := by dsimp only [B_P]; omega
  have hLx_c5 : L_x ≤ 95 * c5 := le_trans hL_x_le (Nat.mul_le_mul_left 95 (le_trans hU3_5 hU5_c5))
  have hLxs_c5 : L_xs ≤ 97 * c5 := le_trans hL_xs_le (Nat.mul_le_mul_left 97 (le_trans hU4_5 hU5_c5))
  have hRes_E : B_res ≤ U ^ E_top := hRes_nat.trans (Nat.pow_le_pow_right hU1 hE_r)
  have hSP_E : polyBd kSP (N + B_A) ≤ U ^ E_top := hSP_nat.trans (Nat.pow_le_pow_right hU1 hE_sp)
  have h6 : 6 ≤ U ^ 2 := le_trans (by decide : 6 ≤ 4 ^ 2) (Nat.pow_le_pow_left hU4 2)
  have hcomb := residLoop_combine_le B_q B_P L_A L_B L_x L_xs L_out B_res (polyBd kSP (N + B_A))
    M_sp P P.size c5 (U ^ E_top) U hU1_c5 hU_c5 hP_sz hP_U hBq_c5 hBP_c5 hL_A_le hL_B_le
    hLx_c5 hLxs_c5 hL_out_le h2000_cB h3Msp hRes_E hSP_E hU1 h6
  calc 1 + B_get + (1 + B_get + (1 + B_get + (1 + 1 +
        (1 + ((5 * P.size + 20) + P * ((7 * P.size + 28) + (B_step_nat + polyBd kSP (N + B_A)))) +
          L_xs))))
      ≤ U ^ 2 * (U * U ^ E_top) := hcomb
    _ = U ^ (E_top + 3) := by rw [← pow_succ', ← pow_add]; congr 1; omega
    _ = polyBd ((cB + 3) * (kSP + kR + 1) + M_sp + 15) S := by unfold polyBd; rfl

/-- For `q ≥ 4095` and dyadic `‖A₀‖ ≤ 2⁻¹⁰`, `progResidualLoop SP` halts with probability `1` in
expected polynomial bit cost at most `polyBd k_loop (2^q + P + A₀.maxBitLen)` and outputs a certified
vector `xs : Fin P → FDesc` meeting Proposition 3.1's `c / 4` accuracy at every stage `j < P`. -/
theorem progResidualLoop_spec (SP : CompiledSingleProg) :
    ∃ k_loop : ℕ,
      ∀ (q : ℕ) (hq : 4095 ≤ q) (P : ℕ) (A₀ : DyadicMat (2 ^ q)),
        ‖A₀.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 →
        let inp := valOfTriple (valOfNat q) (valOfNat P) (valOfDyadicMat A₀)
        BitWhile.termProb (progResidualLoop SP) inp = 1 ∧
        BitWhile.expectedCost (progResidualLoop SP) inp ≤
          (polyBd k_loop (2 ^ q + P + A₀.maxBitLen) : ENNReal) ∧
        ∀ y : Val, 0 < BitWhile.haltProb (progResidualLoop SP) inp y →
          ∃ xs : Fin P → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1),
            y = valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs ∧
            ∀ i : Fin P,
              ‖Precision.progBlock (finUnitC (xs i)) -
                Precision.resid (A₀.toOpFin q)
                  (fun j => if hj : j < P then Precision.progBlock (finUnitC (xs ⟨j, hj⟩)) else 0)
                  i.1‖ ≤ Precision.cRad / 4 := by
  set M_sp := max 2 (stmtMaxReg SP.prog)
  set cB := SP.C_b + 1
  set kSP := SP.k_sp
  set kR := genResidStep.k
  -- Choose a uniform polynomial exponent `k_loop` independent of `(q, P, A₀)`.
  let k_loop : ℕ := (cB + 3) * (kSP + kR + 1) + M_sp + 15
  refine ⟨k_loop, fun q hq P A₀ hA₀ => ?_⟩
  let N := 2 ^ q
  set S := N + P + A₀.maxBitLen
  set E_unif := max (matMaxExp A₀) (SP.C_b * (N + 1) ^ 2)
  set B_A := max A₀.maxBitLen (E_unif + 2)
  set B_B := SP.C_b * (N + 1) ^ 2
  set L_A := 1 + 2 * N + N * N * (3 * B_A + 8)
  set L_B := 1 + 2 * N + N * N * (3 * B_B + 8)
  set L_x := (90 + 5 * q) * N ^ 2
  set L_xs := 1 + P * (1 + L_x)
  set L_out := L_x + L_B + 3
  set B_q := q + 2
  set B_P := P + 2
  have hN_ge : 2 ≤ N := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hq_le_N : q ≤ N := le_of_lt Nat.lt_two_pow_self
  have hq_bl : (valOfNat q).bitLen ≤ B_q := by
    have : q.size ≤ q := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [bitLen_valOfNat, B_q]; omega
  have hP_bl : (valOfNat P).bitLen ≤ B_P := by
    have : P.size ≤ P := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [bitLen_valOfNat, B_P]; omega
  have hA_bl : ∀ A : DyadicMat N, A.maxBitLen ≤ B_A → (valOfDyadicMat A).bitLen ≤ L_A := by
    intro A hA
    have h1 := bitLen_valOfDyadicMat_le A
    have h2 : N * N * (3 * A.maxBitLen + 8) ≤ N * N * (3 * B_A + 8) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [L_A]; omega
  have hB_bl : ∀ B : DyadicMat N, B.maxBitLen ≤ B_B → (valOfDyadicMat B).bitLen ≤ L_B := by
    intro B hB
    have h1 := bitLen_valOfDyadicMat_le B
    have h2 : N * N * (3 * B.maxBitLen + 8) ≤ N * N * (3 * B_B + 8) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [L_B]; omega
  have hXs_bl : ∀ {j : ℕ} (hj : j ≤ P)
      (xs : Fin j → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)),
      (valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs).bitLen ≤ L_xs := by
    intro j hj xs
    have h1 := bitLen_valOfFinVec_le (enc := valOfFDesc (Depth.kk q + 1)) (f := xs) (B := L_x)
      (fun i => bitLen_valOfFDesc_root_le hq (xs i))
    have h2 : j * (1 + L_x) ≤ P * (1 + L_x) := Nat.mul_le_mul_right _ hj
    dsimp only [L_xs]; omega
  -- Define the loop invariant at stage `j ≤ P`.
  let Inv : ℕ → (ℕ → Val) → Prop := fun j env =>
    ∃ (hj : j ≤ P)
      (xs : Fin j → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
      (A : DyadicMat N),
      env 2 = valOfNat q ∧
      env 3 = valOfNat P ∧
      env 4 = valOfDyadicMat A ∧
      env 5 = valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs ∧
      A.toOpFin q = Precision.resid (A₀.toOpFin q)
        (fun m => if hm : m < j then Precision.progBlock (finUnitC (xs ⟨m, hm⟩)) else 0) j ∧
      ‖A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 ∧
      (∀ r c, (A r c).e ≤ E_unif) ∧
      A.maxBitLen ≤ B_A ∧
      (∀ i : Fin j, ‖Precision.progBlock (finUnitC (xs i)) -
        Precision.resid (A₀.toOpFin q)
          (fun m => if hm : m < j then Precision.progBlock (finUnitC (xs ⟨m, hm⟩)) else 0) i.1‖ ≤
        Precision.cRad / 4)
  set B_sp : ENNReal := (polyBd kSP (N + B_A) : ENNReal)
  set B_res : ℕ := polyBd kR (N + max B_A B_B + 2)
  set B_step_nat : ℕ :=
    (3 * B_q + 2 * L_A + 4) +
    (3 * M_sp + 4 + (B_q + L_A + 3) + L_out) +
    (2 * L_out + 10) +
    (2 * L_out + 10) +
    (2 * L_xs + 2 * L_x) +
    (3 * L_A + 2 * L_B + 4) +
    (2 + (L_A + L_B + 3) + B_res + L_A) + 20
  set B_body : ENNReal := (B_step_nat : ENNReal) + B_sp
  set body : RandomProg :=
    .assign 7 (ePair (.var 2) (.var 4)) ;;
    callRandProg SP.prog 7 8 12 ;;
    .assign 9 (.get (.var 8) (.const 0)) ;;
    .assign 10 (.get (.var 8) (.const 1)) ;;
    .assign 5 (.push (.var 5) (.var 9)) ;;
    .assign 7 (ePair (.var 4) (.var 10)) ;;
    Stmt.lift (callProg progResidStep 7 4 12)
  have h6_notin : 6 ∉ body.mods := by
    simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton, not_or]
    refine ⟨by omega, fun h => ?_, by omega, by omega, by omega, by omega, fun h => ?_⟩
    · rcases mem_mods_callRandProg h with h1 | h1 <;> omega
    · rw [Stmt.mods_lift] at h
      rcases mem_mods_callProg h with h1 | h1 <;> omega
  have h3_notin : 3 ∉ body.mods := by
    simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton, not_or]
    refine ⟨by omega, fun h => ?_, by omega, by omega, by omega, by omega, fun h => ?_⟩
    · rcases mem_mods_callRandProg h with h1 | h1 <;> omega
    · rw [Stmt.mods_lift] at h
      rcases mem_mods_callProg h with h1 | h1 <;> omega
  have hBodySpec : ∀ j < P, LVSpec body
      (fun env => Inv j env ∧ env 6 = valOfNat j ∧ env 3 = valOfNat P)
      (fun _ env' => Inv (j + 1) env')
      (fun _ => B_body) := by
    intro j hj
    intro env ⟨⟨_, xs, A, h2, h3, h4, h5, hAop, hAnorm, hAexp, hAbl, hAcc⟩, _, _⟩
    have hA_len : (valOfDyadicMat A).bitLen ≤ L_A := hA_bl A hAbl
    have hXs_len : (valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs).bitLen ≤ L_xs :=
      hXs_bl (le_of_lt hj) xs
    -- Step 1: reg 7 := progInputVal q A
    have s1 : LVSpec (.assign 7 (ePair (.var 2) (.var 4)))
        (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat P ∧ e 4 = valOfDyadicMat A ∧
          e 5 = valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs)
        (fun e e' => e' = envSet e 7 (progInputVal q A))
        (fun _ => ((3 * B_q + 2 * L_A + 4 : ℕ) : ENNReal)) :=
      lvSpec_of_det (detSpec_assign_const 7 (ePair (.var 2) (.var 4)) _
        (fun _ => progInputVal q A) (3 * B_q + 2 * L_A + 4)
        (fun e ⟨he2, _, he4, _⟩ => by simp [ePair, evalExpr, he2, he4, progInputVal, valOfPair])
        (fun e ⟨he2, _, he4, _⟩ => by
          simp only [ePair, evalExpr, he2, he4, Val.bitLen_arr, List.map_nil, List.sum_nil,
            List.nil_append, List.map_cons, List.sum_cons, add_zero]
          omega))
    -- Step 2: callRandProg SP.prog 7 8 12
    obtain ⟨hSP_term, hSP_cost, hSP_post⟩ := SP.spec q hq A hAnorm
    have hSP_cost' : BitWhile.expectedCost SP.prog (progInputVal q A) ≤ B_sp :=
      hSP_cost.trans ((Nat.cast_le (α := ENNReal)).mpr
        (polyBd_mono_right (Nat.add_le_add_left hAbl N)))
    let Q_sp : Val → Prop := fun y =>
      ∃ (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) (B : DyadicMat N),
        y = progOutputVal x B ∧
        B.toOpFin q = Precision.progBlock (finUnitC x) ∧
        ‖B.toMat - A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 ∧
        B.maxBitLen ≤ B_B
    have hSP_post' : ∀ y : Val, 0 < BitWhile.haltProb SP.prog (progInputVal q A) y →
        Q_sp y ∧ y.bitLen ≤ L_out := by
      intro y hy
      obtain ⟨x, B, hyEq, hblk, herr, hBmb⟩ := hSP_post y hy
      refine ⟨⟨x, B, hyEq, hblk, herr, hBmb⟩, ?_⟩
      rw [hyEq, progOutputVal, bitLen_valOfPair]
      have hx_l : (valOfFDesc (Depth.kk q + 1) x).bitLen ≤ L_x := bitLen_valOfFDesc_root_le hq x
      have hB_l := hB_bl B hBmb
      dsimp only [L_out]; omega
    have s2 : LVSpec (callRandProg SP.prog 7 8 12)
        (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat P ∧ e 4 = valOfDyadicMat A ∧
          e 5 = valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs ∧ e 7 = progInputVal q A)
        (fun _ e' => e' 2 = valOfNat q ∧ e' 3 = valOfNat P ∧ e' 4 = valOfDyadicMat A ∧
          e' 5 = valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs ∧ Q_sp (e' 8))
        (fun _ => ((3 * M_sp + 4 + (B_q + L_A + 3) + L_out : ℕ) : ENNReal) + B_sp) := by
      have hraw := callRandProg_spec hSP_term hSP_cost' hSP_post' 7 8 12 (by omega)
      refine lvSpec_weaken hraw (fun _ h => h.2.2.2.2)
        (fun e e' ⟨he2, he3, he4, he5, _⟩ ⟨hQ, _, hfr⟩ _ =>
          ⟨by rw [hfr 2 (by omega) (by omega), he2],
           by rw [hfr 3 (by omega) (by omega), he3],
           by rw [hfr 4 (by omega) (by omega), he4],
           by rw [hfr 5 (by omega) (by omega), he5], hQ⟩)
        (fun _ _ => by
          have hinp : (progInputVal q A).bitLen ≤ B_q + L_A + 3 := by
            rw [progInputVal, bitLen_valOfPair]; omega
          have h1 : 3 * max 2 (stmtMaxReg SP.prog) + 4 + (progInputVal q A).bitLen + L_out ≤
              3 * M_sp + 4 + (B_q + L_A + 3) + L_out := by dsimp only [M_sp]; omega
          have h2 : (3 * max 2 (stmtMaxReg SP.prog) + 4 + (progInputVal q A).bitLen + L_out : ENNReal) ≤
              ((3 * M_sp + 4 + (B_q + L_A + 3) + L_out : ℕ) : ENNReal) := by
            exact_mod_cast h1
          exact add_le_add h2 le_rfl)
    -- Remaining deterministic tail from `Q_sp (e 8)` to `Inv (j + 1) e'`
    set tail : RandomProg :=
      .assign 9 (.get (.var 8) (.const 0)) ;;
      .assign 10 (.get (.var 8) (.const 1)) ;;
      .assign 5 (.push (.var 5) (.var 9)) ;;
      .assign 7 (ePair (.var 4) (.var 10)) ;;
      Stmt.lift (callProg progResidStep 7 4 12)
    have hTail : LVSpec tail
        (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat P ∧ e 4 = valOfDyadicMat A ∧
          e 5 = valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs ∧ Q_sp (e 8))
        (fun _ e' => Inv (j + 1) e')
        (fun _ => (((2 * L_out + 10) + (2 * L_out + 10) + (2 * L_xs + 2 * L_x) +
          (3 * L_A + 2 * L_B + 4) + (2 + (L_A + L_B + 3) + B_res + L_A) + 4 : ℕ) : ENNReal)) := by
      intro e₁ ⟨he2, he3, he4, he5, x, B, h8eq, hBblk, hBerr, hBmb⟩
      have hx_len : (valOfFDesc (Depth.kk q + 1) x).bitLen ≤ L_x := bitLen_valOfFDesc_root_le hq x
      have hB_len : (valOfDyadicMat B).bitLen ≤ L_B := hB_bl B hBmb
      have h8_len : (progOutputVal x B).bitLen ≤ L_out := by
        rw [progOutputVal, bitLen_valOfPair]; omega
      set A' : DyadicMat N := residStepD A B
      have hA'_norm : ‖A'.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 := by
        rw [residStepD_toMat, norm_smul, norm_sub_rev]
        have h2c : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2c]; linarith
      have hA'_exp : ∀ r c, (A' r c).e ≤ E_unif := fun r c => by
        rw [residStepD_e]
        have hBe : (B r c).e ≤ E_unif := by
          have h1 := dyadicC_e_le (B r c)
          have h2 := B.coordBitLen_le_maxBitLen r c
          dsimp only [E_unif, B_B] at hBmb ⊢; omega
        exact max_le (hAexp r c) hBe
      have hA'_mb : A'.maxBitLen ≤ B_A := by
        have h1 : ‖A'.toMat‖ ≤ ((1 : ℕ) : ℝ) := by
          have : (2⁻¹ : ℝ) ^ 10 ≤ 1 := by norm_num
          simpa using hA'_norm.trans this
        have h2 := dyadicMat_maxBitLen_le_of_exp_norm A' E_unif 1 hA'_exp h1
        have h1s : (1 : ℕ).size = 1 := nat_size_one
        dsimp only [B_A]; omega
      have hA'_len : (valOfDyadicMat A').bitLen ≤ L_A := hA_bl A' hA'_mb
      let xs' : Fin (j + 1) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1) :=
        Fin.snoc (α := fun _ => Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) xs x
      have hxs'_lt : ∀ (m : ℕ) (hm : m < j), xs' ⟨m, by omega⟩ = xs ⟨m, hm⟩ := fun m hm => by
        have hcast : (⟨m, by omega⟩ : Fin (j + 1)) = (⟨m, hm⟩ : Fin j).castSucc := rfl
        rw [hcast]
        exact Fin.snoc_castSucc (α := fun _ => Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) x xs ⟨m, hm⟩
      have hxs'_last : xs' ⟨j, Nat.lt_succ_self j⟩ = x := by
        have hlast : (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)) = Fin.last j := rfl
        rw [hlast]
        exact Fin.snoc_last (α := fun _ => Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) x xs
      have hA'_op : A'.toOpFin q = Precision.resid (A₀.toOpFin q)
          (fun m => if hm : m < j + 1 then Precision.progBlock (finUnitC (xs' ⟨m, hm⟩)) else 0)
          (j + 1) := by
        rw [Precision.resid, ← resid_congr (A₀.toOpFin q)
          (fun m => if hm : m < j then Precision.progBlock (finUnitC (xs ⟨m, hm⟩)) else 0)
          (fun m => if hm : m < j + 1 then Precision.progBlock (finUnitC (xs' ⟨m, hm⟩)) else 0)
          j (fun m hm => by
            have hm1 : m < j + 1 := by omega
            simp only [hm, hm1, ↓reduceDIte, hxs'_lt m hm])]
        rw [← hAop, dif_pos (Nat.lt_succ_self j), hxs'_last, ← hBblk]
        exact residStepD_toOpFin A B
      have hAcc' : ∀ i : Fin (j + 1), ‖Precision.progBlock (finUnitC (xs' i)) -
          Precision.resid (A₀.toOpFin q)
            (fun m => if hm : m < j + 1 then Precision.progBlock (finUnitC (xs' ⟨m, hm⟩)) else 0)
            i.1‖ ≤ Precision.cRad / 4 := by
        intro i
        by_cases hi : i.1 < j
        · have hcongr := resid_congr (A₀.toOpFin q)
            (fun m => if hm : m < j then Precision.progBlock (finUnitC (xs ⟨m, hm⟩)) else 0)
            (fun m => if hm : m < j + 1 then Precision.progBlock (finUnitC (xs' ⟨m, hm⟩)) else 0)
            i.1 (fun m hm => by simp [show m < j by omega, show m < j + 1 by omega,
              hxs'_lt m (by omega)])
          rw [← hcongr, show xs' i = xs ⟨i.1, hi⟩ from hxs'_lt i.1 hi]
          exact hAcc ⟨i.1, hi⟩
        · have hij : i.1 = j := by omega
          have hi_eq : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext hij
          rw [hi_eq, hxs'_last]
          have hcongr := resid_congr (A₀.toOpFin q)
            (fun m => if hm : m < j then Precision.progBlock (finUnitC (xs ⟨m, hm⟩)) else 0)
            (fun m => if hm : m < j + 1 then Precision.progBlock (finUnitC (xs' ⟨m, hm⟩)) else 0)
            j (fun m hm => by simp [hm, show m < j + 1 by omega, hxs'_lt m hm])
          rw [← hcongr, ← hAop, ← hBblk]
          have hsub : B.toOpFin q - A.toOpFin q = (matSubD B A).toOpFin q := by
            ext a b; simp [DyadicMat.toOpFin, matSubD_toMat]
          rw [hsub, DyadicMat.norm_toOpFin, matSubD_toMat]
          exact hBerr
      -- Compose deterministic assignments + `progResidStep`
      have t1 : DetSpec (.assign 9 (.get (.var 8) (.const 0)))
          (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat P ∧ e 4 = valOfDyadicMat A ∧
            e 5 = valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs ∧ e 8 = progOutputVal x B)
          (fun e e' => e' = envSet e 9 (valOfFDesc (Depth.kk q + 1) x))
          (fun _ => 2 * L_out + 10) :=
        detSpec_assign_const 9 _ _ (fun _ => valOfFDesc (Depth.kk q + 1) x) (2 * L_out + 10)
          (fun e h => by simp [evalExpr, h.2.2.2.2, progOutputVal, valOfPair])
          (fun e h => by
            have hbl := bitLen_valOfPair (valOfFDesc (Depth.kk q + 1) x) (valOfDyadicMat B)
            simp only [evalExpr, h.2.2.2.2, progOutputVal, valOfPair, List.getD,
              List.getElem?_cons_zero, Option.getD_some, Val.bitLen_int, Int.natAbs_zero,
              Nat.size_zero, Int.toNat_zero, Val.bitLen_arr, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil]
            omega)
      have t2 : DetSpec (.assign 10 (.get (.var 8) (.const 1)))
          (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat P ∧ e 4 = valOfDyadicMat A ∧
            e 5 = valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs ∧ e 8 = progOutputVal x B ∧
            e 9 = valOfFDesc (Depth.kk q + 1) x)
          (fun e e' => e' = envSet e 10 (valOfDyadicMat B))
          (fun _ => 2 * L_out + 10) :=
        detSpec_assign_const 10 _ _ (fun _ => valOfDyadicMat B) (2 * L_out + 10)
          (fun e h => by simp [evalExpr, h.2.2.2.2.1, progOutputVal, valOfPair])
          (fun e h => by
            have h1s : (1 : ℕ).size = 1 := nat_size_one
            simp only [evalExpr, h.2.2.2.2.1, progOutputVal, valOfPair, List.getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Val.bitLen_int,
              Int.natAbs_one, h1s, Int.toNat_one, Val.bitLen_arr, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil]
            omega)
      have t3 : DetSpec (.assign 5 (.push (.var 5) (.var 9)))
          (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat P ∧ e 4 = valOfDyadicMat A ∧
            e 5 = valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs ∧
            e 9 = valOfFDesc (Depth.kk q + 1) x ∧ e 10 = valOfDyadicMat B)
          (fun e e' => e' = envSet e 5 (valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs'))
          (fun _ => 2 * L_xs + 2 * L_x) :=
        detSpec_assign_const 5 _ _ (fun _ => valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs')
          (2 * L_xs + 2 * L_x)
          (fun e ⟨_, _, _, h5e, h9e, _⟩ => by
            simp only [evalExpr, h5e, h9e]
            exact valOfFinVec_snoc (valOfFDesc (Depth.kk q + 1)) xs x)
          (fun e ⟨_, _, _, h5e, h9e, _⟩ => by
            change (evalExpr e (.push (.var 5) (.var 9))).2 ≤ 2 * L_xs + 2 * L_x
            simp only [evalExpr, h5e, h9e]
            have hbl5 : (Val.arr ((List.ofFn xs).map (valOfFDesc (Depth.kk q + 1)))).bitLen ≤ L_xs := hXs_len
            change (Val.arr ((List.ofFn xs).map (valOfFDesc (Depth.kk q + 1)))).bitLen +
              (valOfFDesc (Depth.kk q + 1) x).bitLen +
              (Val.arr ((List.ofFn xs).map (valOfFDesc (Depth.kk q + 1)))).bitLen +
              (valOfFDesc (Depth.kk q + 1) x).bitLen ≤ 2 * L_xs + 2 * L_x
            omega)
      have t4 : DetSpec (.assign 7 (ePair (.var 4) (.var 10)))
          (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat P ∧ e 4 = valOfDyadicMat A ∧
            e 5 = valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs' ∧ e 10 = valOfDyadicMat B)
          (fun e e' => e' = envSet e 7 (valOfPair (valOfDyadicMat A) (valOfDyadicMat B)))
          (fun _ => 3 * L_A + 2 * L_B + 4) :=
        detSpec_assign_const 7 _ _ (fun _ => valOfPair (valOfDyadicMat A) (valOfDyadicMat B))
          (3 * L_A + 2 * L_B + 4)
          (fun e ⟨_, _, h4e, _, h10e⟩ => by simp [ePair, evalExpr, h4e, h10e, valOfPair])
          (fun e ⟨_, _, h4e, _, h10e⟩ => by
            simp only [ePair, evalExpr, h4e, h10e, Val.bitLen_arr, List.map_nil, List.sum_nil,
              List.nil_append, List.map_cons, List.sum_cons, add_zero]
            omega)
      have t5 : DetSpec (callProg progResidStep 7 4 12)
          (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat P ∧
            e 5 = valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs' ∧
            e 7 = valOfPair (valOfDyadicMat A) (valOfDyadicMat B))
          (fun _ e' => Inv (j + 1) e')
          (fun _ => 2 + (L_A + L_B + 3) + B_res + L_A) := by
        refine detSpec_weaken (callProg_spec (progResidStep_spec A B) 7 4 12)
          (fun _ h => h.2.2.2)
          (fun e e' ⟨h2e, h3e, h5e, _⟩ ⟨h4', hfr⟩ _ =>
            ⟨hj, xs', A',
             by rw [hfr 2 (by omega) (by omega), h2e],
             by rw [hfr 3 (by omega) (by omega), h3e],
             h4',
             by rw [hfr 5 (by omega) (by omega), h5e],
             hA'_op, hA'_norm, hA'_exp, hA'_mb, hAcc'⟩)
          (fun _ _ => by
            have hinp : (valOfPair (valOfDyadicMat A) (valOfDyadicMat B)).bitLen ≤ L_A + L_B + 3 := by
              rw [bitLen_valOfPair]; omega
            have hcost : polyBd genResidStep.k (N + max A.maxBitLen B.maxBitLen + 2) ≤ B_res :=
              polyBd_mono_right (by have := max_le_max hAbl hBmb; omega)
            have hA'l : (valOfDyadicMat (residStepD A B)).bitLen ≤ L_A := hA'_len
            omega)
      have t45 := detSpec_seq_const t4 t5
        (fun e e' ⟨h2e, h3e, _, h5e, _⟩ hset _ =>
          ⟨by rw [hset, envSet_ne _ (by omega), h2e],
           by rw [hset, envSet_ne _ (by omega), h3e],
           by rw [hset, envSet_ne _ (by omega), h5e],
           by rw [hset, envSet_self]⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have t345 := detSpec_seq_const t3 t45
        (fun e e' ⟨h2e, h3e, h4e, _, _, h10e⟩ hset _ =>
          ⟨by rw [hset, envSet_ne _ (by omega), h2e],
           by rw [hset, envSet_ne _ (by omega), h3e],
           by rw [hset, envSet_ne _ (by omega), h4e],
           by rw [hset, envSet_self],
           by rw [hset, envSet_ne _ (by omega), h10e]⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have t2345 := detSpec_seq_const t2 t345
        (fun e e' ⟨h2e, h3e, h4e, h5e, _, h9e⟩ hset _ =>
          ⟨by rw [hset, envSet_ne _ (by omega), h2e],
           by rw [hset, envSet_ne _ (by omega), h3e],
           by rw [hset, envSet_ne _ (by omega), h4e],
           by rw [hset, envSet_ne _ (by omega), h5e],
           by rw [hset, envSet_ne _ (by omega), h9e],
           by rw [hset, envSet_self]⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have t12345 := detSpec_seq_const t1 t2345
        (fun e e' ⟨h2e, h3e, h4e, h5e, h8e⟩ hset _ =>
          ⟨by rw [hset, envSet_ne _ (by omega), h2e],
           by rw [hset, envSet_ne _ (by omega), h3e],
           by rw [hset, envSet_ne _ (by omega), h4e],
           by rw [hset, envSet_ne _ (by omega), h5e],
           by rw [hset, envSet_ne _ (by omega), h8e],
           by rw [hset, envSet_self]⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have hDet : DetSpec
          (.assign 9 (.get (.var 8) (.const 0)) ;;
           .assign 10 (.get (.var 8) (.const 1)) ;;
           .assign 5 (.push (.var 5) (.var 9)) ;;
           .assign 7 (ePair (.var 4) (.var 10)) ;;
           callProg progResidStep 7 4 12)
          (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat P ∧ e 4 = valOfDyadicMat A ∧
            e 5 = valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs ∧ e 8 = progOutputVal x B)
          (fun _ e' => Inv (j + 1) e')
          (fun _ => (2 * L_out + 10) + (2 * L_out + 10) + (2 * L_xs + 2 * L_x) +
            (3 * L_A + 2 * L_B + 4) + (2 + (L_A + L_B + 3) + B_res + L_A) + 4) :=
        detSpec_weaken t12345 (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => by omega)
      exact lvSpec_of_det hDet e₁ ⟨he2, he3, he4, he5, h8eq⟩
    -- Sequence s1, s2, hTail
    have s2T := lvSpec_seq_const s2 hTail
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂) (fun _ _ _ _ _ => le_rfl)
    have s12T := lvSpec_seq_const s1 s2T
      (fun e e' ⟨he2, he3, he4, he5⟩ hset _ =>
        ⟨by rw [hset, envSet_ne _ (by omega), he2],
         by rw [hset, envSet_ne _ (by omega), he3],
         by rw [hset, envSet_ne _ (by omega), he4],
         by rw [hset, envSet_ne _ (by omega), he5],
         by rw [hset, envSet_self]⟩)
      (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      (fun _ _ _ _ _ => le_rfl)
    refine lvSpec_weaken (B' := fun _ => B_body) s12T (fun _ h => h) (fun _ _ _ hp _ => hp)
      (fun _ _ => ?_) env ⟨h2, h3, h4, h5⟩
    have hEq : (1 : ENNReal) + ↑(3 * B_q + 2 * L_A + 4) +
        (1 + (↑(3 * M_sp + 4 + (B_q + L_A + 3) + L_out) + B_sp) +
          ↑((2 * L_out + 10) + (2 * L_out + 10) + (2 * L_xs + 2 * L_x) +
            (3 * L_A + 2 * L_B + 4) + (2 + (L_A + L_B + 3) + B_res + L_A) + 4)) ≤
        (B_step_nat : ENNReal) + B_sp := by
      have hnat : 1 + (3 * B_q + 2 * L_A + 4) +
          (1 + (3 * M_sp + 4 + (B_q + L_A + 3) + L_out) +
            ((2 * L_out + 10) + (2 * L_out + 10) + (2 * L_xs + 2 * L_x) +
              (3 * L_A + 2 * L_B + 4) + (2 + (L_A + L_B + 3) + B_res + L_A) + 4)) ≤ B_step_nat := by
        dsimp only [B_step_nat]; omega
      have hrear : (1 : ENNReal) + ↑(3 * B_q + 2 * L_A + 4) +
          (1 + (↑(3 * M_sp + 4 + (B_q + L_A + 3) + L_out) + B_sp) +
            ↑((2 * L_out + 10) + (2 * L_out + 10) + (2 * L_xs + 2 * L_x) +
              (3 * L_A + 2 * L_B + 4) + (2 + (L_A + L_B + 3) + B_res + L_A) + 4)) =
          ↑(1 + (3 * B_q + 2 * L_A + 4) +
            (1 + (3 * M_sp + 4 + (B_q + L_A + 3) + L_out) +
              ((2 * L_out + 10) + (2 * L_out + 10) + (2 * L_xs + 2 * L_x) +
                (3 * L_A + 2 * L_B + 4) + (2 + (L_A + L_B + 3) + B_res + L_A) + 4))) + B_sp := by
        push_cast; ring
      rw [hrear]
      exact add_le_add ((Nat.cast_le (α := ENNReal)).mpr hnat) le_rfl
    exact hEq
  -- Apply `lvSpec_for` to the loop.
  have hFor := lvSpec_for 6 3 P body Inv B_body (by omega) h6_notin h3_notin
    (fun j e v ⟨hj, xs, A, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
      ⟨hj, xs, A,
       by rw [envSet_ne _ (by omega), h2],
       by rw [envSet_ne _ (by omega), h3],
       by rw [envSet_ne _ (by omega), h4],
       by rw [envSet_ne _ (by omega), h5], h6, h7, h8, h9, h10⟩)
    hBodySpec
  -- Setup assignments and final copy `reg 1 := reg 5`.
  set inp := valOfTriple (valOfNat q) (valOfNat P) (valOfDyadicMat A₀)
  have hA₀_len : (valOfDyadicMat A₀).bitLen ≤ L_A := hA_bl A₀ (le_max_left _ _)
  have hinp_len : inp.bitLen ≤ B_q + B_P + L_A + 4 := by
    simp only [inp, bitLen_valOfTriple]; omega
  set B_get : ℕ := 2 * (B_q + B_P + L_A + 4) + 12
  have hInit1 : LVSpec (.assign 2 (.get (.var 0) (.const 0)))
      (fun e => e 0 = inp) (fun e e' => e' = envSet e 2 (valOfNat q)) (fun _ => (B_get : ENNReal)) :=
    lvSpec_of_det (detSpec_assign_const 2 _ _ (fun _ => valOfNat q) B_get
      (fun e h0 => by simp [evalExpr, h0, inp, valOfTriple])
      (fun e h0 => by
        simp only [evalExpr, h0, inp, valOfTriple, List.getD, List.getElem?_cons_zero,
          Option.getD_some, Val.bitLen_int, Int.natAbs_zero, Nat.size_zero, Int.toNat_zero,
          Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, B_get]
        omega))
  have hInit2 : LVSpec (.assign 3 (.get (.var 0) (.const 1)))
      (fun e => e 0 = inp ∧ e 2 = valOfNat q)
      (fun e e' => e' = envSet e 3 (valOfNat P)) (fun _ => (B_get : ENNReal)) :=
    lvSpec_of_det (detSpec_assign_const 3 _ _ (fun _ => valOfNat P) B_get
      (fun e h0 => by simp [evalExpr, h0.1, inp, valOfTriple])
      (fun e h0 => by
        have h1s : (1 : ℕ).size = 1 := nat_size_one
        simp only [evalExpr, h0.1, inp, valOfTriple, List.getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some, Val.bitLen_int, Int.natAbs_one, h1s,
          Int.toNat_one, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, B_get]
        omega))
  have hInit3 : LVSpec (.assign 4 (.get (.var 0) (.const 2)))
      (fun e => e 0 = inp ∧ e 2 = valOfNat q ∧ e 3 = valOfNat P)
      (fun e e' => e' = envSet e 4 (valOfDyadicMat A₀)) (fun _ => (B_get : ENNReal)) :=
    lvSpec_of_det (detSpec_assign_const 4 _ _ (fun _ => valOfDyadicMat A₀) B_get
      (fun e h0 => by simp [evalExpr, h0.1, inp, valOfTriple])
      (fun e h0 => by
        have h2s : (2 : ℕ).size = 2 := nat_size_two
        simp only [evalExpr, h0.1, inp, valOfTriple, List.getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some, Val.bitLen_int, show (2 : ℤ).natAbs = 2 from rfl,
          h2s, show (2 : ℤ).toNat = 2 from rfl, Val.bitLen_arr, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, B_get]
        omega))
  have hInit4 : LVSpec (.assign 5 .emptyArr)
      (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat P ∧ e 4 = valOfDyadicMat A₀)
      (fun _ e' => Inv 0 e' ∧ e' 3 = valOfNat P) (fun _ => ((1 : ℕ) : ENNReal)) := by
    have hd : DetSpec (.assign 5 .emptyArr)
        (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat P ∧ e 4 = valOfDyadicMat A₀)
        (fun _ e' => Inv 0 e' ∧ e' 3 = valOfNat P) (fun _ => 1) :=
      detSpec_weaken
        (detSpec_assign_const 5 .emptyArr
          (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat P ∧ e 4 = valOfDyadicMat A₀)
          (fun _ => .arr []) 1 (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
        (fun _ h => h)
        (fun e e' ⟨h2, h3, h4⟩ hset _ =>
          ⟨⟨Nat.zero_le P, Fin.elim0, A₀,
            by rw [hset, envSet_ne _ (by omega), h2],
            by rw [hset, envSet_ne _ (by omega), h3],
            by rw [hset, envSet_ne _ (by omega), h4],
            by rw [hset, envSet_self]; rfl,
            rfl, hA₀, fun r c => le_trans (entry_e_le_matMaxExp A₀ r c) (le_max_left _ _),
            le_max_left _ _, fun i => i.elim0⟩,
           by rw [hset, envSet_ne _ (by omega), h3]⟩)
        (fun _ _ => le_rfl)
    exact lvSpec_of_det hd
  let PostOut : Val → Prop := fun y =>
    ∃ xs : Fin P → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1),
      y = valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs ∧
      ∀ i : Fin P,
        ‖Precision.progBlock (finUnitC (xs i)) -
          Precision.resid (A₀.toOpFin q)
            (fun j => if hj : j < P then Precision.progBlock (finUnitC (xs ⟨j, hj⟩)) else 0)
            i.1‖ ≤ Precision.cRad / 4
  have hFin : LVSpec (.assign 1 (.var 5))
      (fun e => Inv P e ∧ e 6 = valOfNat P ∧ e 3 = valOfNat P)
      (fun _ e' => PostOut (e' 1)) (fun _ => (L_xs : ENNReal)) :=
    lvSpec_of_det (detSpec_weaken
      (detSpec_assign_const 1 (.var 5)
        (fun e => Inv P e ∧ e 6 = valOfNat P ∧ e 3 = valOfNat P)
        (fun e => e 5) L_xs
        (fun _ _ => rfl)
        (fun e ⟨⟨_, xs, _, _, _, _, h5, _, _, _, _, _⟩, _, _⟩ => by
          dsimp only [evalExpr]; rw [h5]; exact hXs_bl le_rfl xs))
      (fun _ h => h)
      (fun e e' ⟨⟨_, xs, _, _, _, _, h5, _, _, _, _, hAcc⟩, _, _⟩ hset _ => by
        rw [hset, envSet_self, h5]
        exact ⟨xs, rfl, hAcc⟩)
      (fun _ _ => le_rfl))
  have c5 := lvSpec_seq_const hFor hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    (fun _ _ _ _ _ => le_rfl)
  have c4 := lvSpec_seq_const hInit4 c5 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    (fun _ _ _ _ _ => le_rfl)
  have c3 := lvSpec_seq_const hInit3 c4
    (fun e e' ⟨_, h2, h3⟩ hset _ =>
      ⟨by rw [hset, envSet_ne _ (by omega), h2],
       by rw [hset, envSet_ne _ (by omega), h3],
       by rw [hset, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂) (fun _ _ _ _ _ => le_rfl)
  have c2 := lvSpec_seq_const hInit2 c3
    (fun e e' ⟨h0, h2⟩ hset _ =>
      ⟨by rw [hset, envSet_ne _ (by omega), h0],
       by rw [hset, envSet_ne _ (by omega), h2],
       by rw [hset, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂) (fun _ _ _ _ _ => le_rfl)
  have c1 := lvSpec_seq_const hInit1 c2
    (fun e e' h0 hset _ =>
      ⟨by rw [hset, envSet_ne _ (by omega), h0], by rw [hset, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂) (fun _ _ _ _ _ => le_rfl)
  -- Bound the total expected cost by `polyBd k_loop S`.
  have hCostPoly :
      (1 : ENNReal) + ↑B_get + (1 + ↑B_get + (1 + ↑B_get + (1 + ↑(1 : ℕ) +
        (1 + ((5 * (P.size : ENNReal) + 20) +
          (P : ENNReal) * ((7 * (P.size : ENNReal) + 28) + B_body)) + ↑L_xs)))) ≤
      (polyBd k_loop S : ENNReal) := by
    have hEqCast :
        (1 : ENNReal) + ↑B_get + (1 + ↑B_get + (1 + ↑B_get + (1 + ↑(1 : ℕ) +
          (1 + ((5 * (P.size : ENNReal) + 20) +
            (P : ENNReal) * ((7 * (P.size : ENNReal) + 28) + B_body)) + ↑L_xs)))) =
        ((1 + B_get + (1 + B_get + (1 + B_get + (1 + 1 +
          (1 + ((5 * P.size + 20) + P * ((7 * P.size + 28) + (B_step_nat + polyBd kSP (N + B_A)))) +
            L_xs)))) : ℕ) : ENNReal) := by
      dsimp only [B_body, B_sp]
      push_cast; ring
    rw [hEqCast]
    exact (Nat.cast_le (α := ENNReal)).mpr
      (residLoop_cost_poly_le q P N A₀.maxBitLen (matMaxExp A₀) SP.C_b kSP kR M_sp
        hN_ge hq_le_N (matMaxExp_le_maxBitLen A₀))
  obtain ⟨hterm, hcost, hpost⟩ := lvSpec_to_endpoint
    (lvSpec_weaken c1 (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => hCostPoly)) rfl le_rfl
  exact ⟨hterm, hcost, fun y hy => by
    obtain ⟨env', hp, _, h1⟩ := hpost y hy
    rwa [← h1]⟩

/-! ### Bit-reversal label reordering (`revBitsStep`, `progIdxOfFin`, `genReorderArr`) -/

/-- Reverses the lowest `n` bits of `x` via Horner step `acc ↦ 2 * acc + x.testBit i`. -/
def revBitsStep (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 * revBitsStep x i + if x.testBit i then 1 else 0

lemma revBitsStep_lt (x : ℕ) : ∀ n, revBitsStep x n < 2 ^ n
  | 0 => by simp [revBitsStep]
  | n + 1 => by
      have ih := revBitsStep_lt x n
      simp only [revBitsStep, pow_succ]
      split_ifs <;> omega

lemma revBitsStep_testBit (x : ℕ) :
    ∀ n m, m < n → (revBitsStep x n).testBit m = x.testBit (n - 1 - m)
  | 0, _, hm => by omega
  | n + 1, 0, _ => by
      simp only [revBitsStep, Nat.sub_zero, Nat.add_sub_cancel]
      cases h : x.testBit n <;> simp [Nat.testBit_zero]
  | n + 1, m + 1, hm => by
      simp only [revBitsStep]
      have hdiv : (2 * revBitsStep x n + if x.testBit n then 1 else 0) / 2 = revBitsStep x n := by
        split_ifs <;> omega
      rw [Nat.testBit_succ, hdiv, revBitsStep_testBit x n m (by omega)]
      congr 1; omega

/-- Index in `[0, 2^(k+1))` of the program selected by `Prop21.bitsEquivFin (k + 1) idx`. -/
def progIdxOfFin (k idx : ℕ) : ℕ :=
  2 * revBitsStep idx k + if idx.testBit k then 0 else 1

lemma progIdxOfFin_lt (k idx : ℕ) : progIdxOfFin k idx < 2 ^ (k + 1) := by
  have h := revBitsStep_lt idx k
  unfold progIdxOfFin
  rw [pow_succ]
  split_ifs <;> omega

/-- Exact bridge between `Block.progIdx` (LSB-first `bitsVal`) and `Prop21.bitsEquivFin`
(MSB-first `testBit`). -/
theorem progIdx_bitsEquivFin_eq (k : ℕ) (idx : Fin (2 ^ (k + 1))) :
    Block.progIdx (Prop21.bitsEquivFin (k + 1) idx) = progIdxOfFin k idx.1 := by
  unfold Block.progIdx progIdxOfFin
  have h0 : Prop21.bitsEquivFin (k + 1) idx 0 = idx.1.testBit k := by
    simpa using bitsEquivFin_apply (k + 1) idx 0
  have hbits : Precision.bitsVal (fun i : Fin k => Prop21.bitsEquivFin (k + 1) idx i.succ) =
      revBitsStep idx.1 k := by
    apply Nat.eq_of_testBit_eq
    intro m
    by_cases hm : m < k
    · have h1 := Block.testBit_bitsVal
        (fun i : Fin k => Prop21.bitsEquivFin (k + 1) idx i.succ) ⟨m, hm⟩
      rw [h1, bitsEquivFin_apply, revBitsStep_testBit idx.1 k m hm]
      congr 1; simp; omega
    · have hlt1 : Precision.bitsVal (fun i : Fin k => Prop21.bitsEquivFin (k + 1) idx i.succ) < 2 ^ m :=
        lt_of_lt_of_le (Precision.bitsVal_lt _) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hlt2 : revBitsStep idx.1 k < 2 ^ m :=
        lt_of_lt_of_le (revBitsStep_lt idx.1 k) (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
  rw [h0, hbits]

/-- Context for reordering a `2^(k+1)`-element array along `progIdxOfFin k`. -/
def reorderCtx : GenCtx where
  X := Σ (k : ℕ), (Fin (2 ^ (k + 1)) → Val)
  size z := 2 ^ (z.1 + 1) + (valOfFinVec _root_.id z.2).bitLen
  input z := valOfPair (valOfNat z.1) (valOfFinVec _root_.id z.2)
  ge z := by
    have : 2 ≤ 2 ^ (z.1 + 1) := le_trans (by norm_num : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  small := by
    refine ⟨2, fun z => ?_⟩
    have hk : z.1 < 2 ^ (z.1 + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hks : z.1.size ≤ z.1 := Nat.size_le.mpr Nat.lt_two_pow_self
    rw [bitLen_valOfPair, bitLen_valOfNat]
    unfold polyBd
    nlinarith

/-- Computable `BitWhile` generator reordering an array of length `2^(k+1)` along `progIdxOfFin k`. -/
def genReorderArr : Gen reorderCtx
    (fun z => valOfFinVec _root_.id
      (fun idx : Fin (2 ^ (z.1 + 1)) => z.2 ⟨progIdxOfFin z.1 idx.1, progIdxOfFin_lt z.1 idx.1⟩)) :=
  have hkS : Small reorderCtx (fun z => z.1) :=
    Small.mono Small.size (fun z => by
      have : z.1 < 2 ^ (z.1 + 1) :=
        lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (by omega))
      dsimp [reorderCtx]; omega)
  have hPS : Small reorderCtx (fun z => 2 ^ (z.1 + 1)) :=
    Small.mono Small.size (fun z => by dsimp [reorderCtx]; omega)
  let gK : Gen reorderCtx (fun z => valOfNat z.1) := Gen.fst Gen.id
  let gArr : Gen reorderCtx (fun z => valOfFinVec _root_.id z.2) := Gen.snd Gen.id
  let gP : Gen reorderCtx (fun z => valOfNat (2 ^ (z.1 + 1))) :=
    Gen.natPow (Gen.constNat 2) (Gen.addNat gK (Gen.constNat 1)) (Small.add hkS (Small.const 1))
  let idxCtx := Gen.finArgCtx reorderCtx (fun z => 2 ^ (z.1 + 1)) hPS
  have hkI : Small idxCtx (fun w => w.x.1) := by
    rcases hkS with ⟨k, hk⟩; exact ⟨k, fun w => hk w.x⟩
  let sRev : idxCtx.X → ℕ → Val := fun w i => valOfNat (revBitsStep w.i i)
  have hRevSmall : ∃ k, ∀ w i, i ≤ w.x.1 → (sRev w i).bitLen ≤ polyBd k (idxCtx.size w) := by
    rcases Small.add hkI (Small.const 2) with ⟨k, hk⟩
    refine ⟨k, fun w i hi => ?_⟩
    have hlt := revBitsStep_lt w.i i
    have hsz : (revBitsStep w.i i).size ≤ i := Nat.size_le.mpr hlt
    have h4 : w.x.1 + 2 ≤ polyBd k (idxCtx.size w) := hk w
    simp only [sRev, bitLen_valOfNat]; omega
  let stepRev : Gen (Gen.scanStepCtx idxCtx (fun w => w.x.1) sRev hkI hRevSmall)
      (fun u => sRev u.x (u.i + 1)) :=
    Gen.congr
      (Gen.addNat (Gen.mulNat (Gen.constNat 2) Gen.scanState)
        (Gen.congr (Gen.testBitNat (Gen.liftScan Gen.finIdx) Gen.scanIdx)
          (fun u => by cases u.x.i.testBit u.i <;> rfl)))
      (fun u => rfl)
  let gRev : Gen idxCtx (fun w => valOfNat (revBitsStep w.i w.x.1)) :=
    Gen.scan (Γ := idxCtx) (fun w : idxCtx.X => w.x.1) sRev (Gen.liftFin gK) hkI
      (Gen.constNat 0) hRevSmall stepRev
  let gTopBit : Gen idxCtx (fun w => valOfNat (if w.i.testBit w.x.1 then 0 else 1)) :=
    Gen.congr (Gen.boolNot (Gen.testBitNat Gen.finIdx (Gen.liftFin gK)))
      (fun w => by cases w.i.testBit w.x.1 <;> rfl)
  let gTarget : Gen idxCtx (fun w => valOfNat (progIdxOfFin w.x.1 w.i)) :=
    Gen.addNat (Gen.mulNat (Gen.constNat 2) gRev) gTopBit
  let gElem : Gen idxCtx (fun w => w.x.2 ⟨progIdxOfFin w.x.1 w.i, progIdxOfFin_lt w.x.1 w.i⟩) :=
    Gen.getFinVec (Γ := idxCtx) (α := fun _ => Val) (n := fun w : idxCtx.X => 2 ^ (w.x.1 + 1))
      (enc := fun _ => _root_.id) (f := fun w : idxCtx.X => w.x.2)
      (Gen.liftFin gArr) gTarget (fun w : idxCtx.X => progIdxOfFin_lt w.x.1 w.i)
  Gen.tabulate (Γ := reorderCtx) (fun z => 2 ^ (z.1 + 1))
    (fun z idx => z.2 ⟨progIdxOfFin z.1 idx.1, progIdxOfFin_lt z.1 idx.1⟩)
    gP hPS gElem

end ResidualLoop

/-! ## Section 7: Amplification Wrapper Emitter (`progRemapDesc`, `genCoinsPrep`, `genReflGadget`, `genWrapAmpDesc`) -/

section WrapAmpEmit

/-- Total persistent ancilla count `ampA_sz w k = w + k + 5` matching `Block.PB`. -/
def ampA_sz (w k : ℕ) : ℕ := w + k + 5

/-- Total temporary ancilla count `ampT_sz w k t = t + (k + 4) + (w + k + 4)` matching `Amp.TG`. -/
def ampT_sz (w k t : ℕ) : ℕ := t + (k + 4) + (w + k + 4)

/-- Canonical flattening of the persistent ancilla register `(Fin w ⊕ (Coins.Pers k ⊕ (Fin 2 ⊕ Fin 1)))`. -/
def eAmpA (w k : ℕ) :
    (Fin w ⊕ (Coins.Pers k ⊕ (Fin 2 ⊕ Fin 1))) ≃ Fin (ampA_sz w k) where
  toFun
    | .inl j => ⟨j.1, by unfold ampA_sz; omega⟩
    | .inr (.inl (.inl i)) => ⟨w + i.1, by unfold ampA_sz; omega⟩
    | .inr (.inl (.inr c)) => ⟨w + k + c.1, by unfold ampA_sz; omega⟩
    | .inr (.inr (.inl m)) => ⟨w + k + 2 + m.1, by unfold ampA_sz; omega⟩
    | .inr (.inr (.inr _)) => ⟨w + k + 4, by unfold ampA_sz; omega⟩
  invFun x :=
    if h1 : x.1 < w then .inl ⟨x.1, h1⟩
    else if h2 : x.1 < w + k then .inr (.inl (.inl ⟨x.1 - w, by omega⟩))
    else if h3 : x.1 < w + k + 2 then .inr (.inl (.inr ⟨x.1 - (w + k), by omega⟩))
    else if h4 : x.1 < w + k + 4 then .inr (.inr (.inl ⟨x.1 - (w + k + 2), by omega⟩))
    else .inr (.inr (.inr 0))
  left_inv u := by
    rcases u with j | ((i | c) | (m | f))
    · simp [j.2]
    · have hi := i.2; simp only [show ¬ w + i.1 < w by omega, show w + i.1 < w + k by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    · have hc := c.2
      simp only [show ¬ w + k + c.1 < w by omega, show ¬ w + k + c.1 < w + k by omega,
        show w + k + c.1 < w + k + 2 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    · have hm := m.2
      simp only [show ¬ w + k + 2 + m.1 < w by omega, show ¬ w + k + 2 + m.1 < w + k by omega,
        show ¬ w + k + 2 + m.1 < w + k + 2 by omega, show w + k + 2 + m.1 < w + k + 4 by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    · fin_cases f
      simp only [show ¬ w + k + 4 < w by omega, show ¬ w + k + 4 < w + k by omega,
        show ¬ w + k + 4 < w + k + 2 by omega, show ¬ w + k + 4 < w + k + 4 by omega, ↓reduceDIte]
      rfl
  right_inv x := by
    have hx : x.1 < w + k + 5 := x.2
    by_cases h1 : x.1 < w
    · simp [h1]
    · by_cases h2 : x.1 < w + k
      · simp [h1, h2]; ext; simp; omega
      · by_cases h3 : x.1 < w + k + 2
        · simp [h1, h2, h3]; ext; simp; omega
        · by_cases h4 : x.1 < w + k + 4
          · simp [h1, h2, h3, h4]; ext; simp; omega
          · simp [h1, h2, h3, h4]; ext; simp; omega

/-- Canonical flattening of the temporary register `Amp.TG (Fin q) w k t`. -/
def eAmpT (q w k t : ℕ) :
    Amp.TG (Fin q) w k t ≃ Fin (ampT_sz w k t) where
  toFun
    | .inl s => ⟨s.1, by unfold ampT_sz; omega⟩
    | .inr (.inl (.inl i)) => ⟨t + i.1, by unfold ampT_sz; omega⟩
    | .inr (.inl (.inr c)) => ⟨t + k + c.1, by unfold ampT_sz; omega⟩
    | .inr (.inr r) => ⟨t + k + 4 + r.1, by
        have hr : r.1 < w + k + 4 := by simpa [Amp.length_restW] using r.2
        unfold ampT_sz; omega⟩
  invFun x :=
    if h1 : x.1 < t then .inl ⟨x.1, h1⟩
    else if h2 : x.1 < t + k then .inr (.inl (.inl ⟨x.1 - t, by omega⟩))
    else if h3 : x.1 < t + k + 4 then .inr (.inl (.inr ⟨x.1 - (t + k), by omega⟩))
    else .inr (.inr ⟨x.1 - (t + k + 4), by
      have hx : x.1 < t + (k + 4) + (w + k + 4) := x.2
      rw [Amp.length_restW]; omega⟩)
  left_inv u := by
    rcases u with s | ((i | c) | r)
    · simp [s.2]
    · have hi := i.2
      simp only [show ¬ t + i.1 < t by omega, show t + i.1 < t + k by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    · have hc := c.2
      simp only [show ¬ t + k + c.1 < t by omega, show ¬ t + k + c.1 < t + k by omega,
        show t + k + c.1 < t + k + 4 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    · simp only [show ¬ t + k + 4 + r.1 < t by omega, show ¬ t + k + 4 + r.1 < t + k by omega,
        show ¬ t + k + 4 + r.1 < t + k + 4 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  right_inv x := by
    have hx : x.1 < t + (k + 4) + (w + k + 4) := x.2
    by_cases h1 : x.1 < t
    · simp [h1]
    · by_cases h2 : x.1 < t + k
      · simp [h1, h2]; ext; simp; omega
      · by_cases h3 : x.1 < t + k + 4
        · simp [h1, h2, h3]; ext; simp; omega
        · simp [h1, h2, h3]; ext; simp; omega

/-- Canonical persistent-wire bijection `Block.PB (Fin q) w k ≃ Fin q ⊕ Fin (ampA_sz w k)`. -/
def eAmpPB (q w k : ℕ) : Block.PB (Fin q) w k ≃ Fin q ⊕ Fin (ampA_sz w k) :=
  Equiv.sumCongr (Equiv.refl (Fin q)) (eAmpA w k)

/-- Canonical global-wire bijection `Amp.GW (Fin q) w k t ≃ OutputWire q (ampA_sz w k) (ampT_sz w k t)`. -/
def eAmpGW (q w k t : ℕ) :
    Amp.GW (Fin q) w k t ≃ OutputWire q (ampA_sz w k) (ampT_sz w k t) :=
  Equiv.sumCongr (eAmpPB q w k) (eAmpT q w k t)

/-- Linear wire index of an amplification wire in the flattened `OutputWire` layout. -/
def outWireIdx (q w k t : ℕ) (u : Amp.GW (Fin q) w k t) : ℕ :=
  (wireIdx (eAmpGW q w k t u)).1

lemma outWireIdx_inj (q w k t : ℕ) : Function.Injective (outWireIdx q w k t) :=
  wireIdx_val_inj.comp (eAmpGW q w k t).injective

lemma outWireIdx_lt (q w k t : ℕ) (u : Amp.GW (Fin q) w k t) :
    outWireIdx q w k t u < q + ampA_sz w k + ampT_sz w k t :=
  (wireIdx (eAmpGW q w k t u)).2

@[simp] lemma outWireIdx_dW (q w k t : ℕ) (d : Fin q) :
    outWireIdx q w k t (.inl (Block.dW d)) = d.1 := rfl

@[simp] lemma outWireIdx_wW (q w k t : ℕ) (j : Fin w) :
    outWireIdx q w k t (.inl (Block.wW j)) = q + j.1 := rfl

@[simp] lemma outWireIdx_pW_ix (q w k t : ℕ) (i : Fin k) :
    outWireIdx q w k t (.inl (Block.pW (.inl i))) = q + w + i.1 := by
  show q + (w + i.1) = q + w + i.1; omega

@[simp] lemma outWireIdx_pW_c (q w k t : ℕ) (c : Fin 2) :
    outWireIdx q w k t (.inl (Block.pW (.inr c))) = q + w + k + c.1 := by
  show q + (w + k + c.1) = q + w + k + c.1; omega

@[simp] lemma outWireIdx_mW (q w k t : ℕ) (m : Fin 2) :
    outWireIdx q w k t (.inl (Block.mW m)) = q + w + k + 2 + m.1 := by
  show q + (w + k + 2 + m.1) = q + w + k + 2 + m.1; omega

@[simp] lemma outWireIdx_fW (q w k t : ℕ) :
    outWireIdx q w k t (.inl Block.fW) = q + w + k + 4 := by
  show q + (w + k + 4) = q + w + k + 4; omega

@[simp] lemma outWireIdx_tSel (q w k t : ℕ) (s : Fin t) :
    outWireIdx q w k t (.inr (.inl s)) = q + w + k + 5 + s.1 := by
  show q + (w + k + 5) + s.1 = q + w + k + 5 + s.1; omega

@[simp] lemma outWireIdx_sk (q w k t : ℕ) (i : Fin k) :
    outWireIdx q w k t (.inr (.inr (.inl (.inl i)))) = q + w + k + 5 + t + i.1 := by
  show q + (w + k + 5) + (t + i.1) = q + w + k + 5 + t + i.1; omega

@[simp] lemma outWireIdx_tmp4 (q w k t : ℕ) (c : Fin 4) :
    outWireIdx q w k t (.inr (.inr (.inl (.inr c)))) = q + w + k + 5 + t + k + c.1 := by
  show q + (w + k + 5) + (t + k + c.1) = q + w + k + 5 + t + k + c.1; omega

@[simp] lemma outWireIdx_reflAnc (q w k t : ℕ)
    (r : Fin (Amp.restW (D := Fin q) (w := w) (k := k)).length) :
    outWireIdx q w k t (.inr (.inr (.inr r))) = q + w + k + 5 + t + k + 4 + r.1 := by
  show q + (w + k + 5) + (t + k + 4 + r.1) = q + w + k + 5 + t + k + 4 + r.1; omega

/-- Pure integer formula mapping `selWireIdx q (k + 1) t u` to
`outWireIdx q (Round.concWork q) k t (Amp.fSel u)`, independent of `t`. -/
def remapSelWire (q w k x : ℕ) : ℕ :=
  if x < 2 then q + w + k + 2 + x
  else if x = 2 then q + w + k
  else if x < 3 + k then q + w + (x - 3)
  else if x < 3 + k + q + w then x - (3 + k)
  else x + 2

lemma remapSelWire_selWireIdx_eq (q k t : ℕ) (u : AmpSW (Fin q) (Round.concWork q) k t) :
    remapSelWire q (concWorkC q) k (selWireIdx q (k + 1) t u) =
      outWireIdx q (Round.concWork q) k t (Amp.fSel u) := by
  have hcw : concWorkC q = Round.concWork q := concWorkC_eq q
  rcases u with ((m | (l | (d | j))) | s)
  · have hm : m.1 < 2 := m.2
    simp only [selWireIdx, Amp.fSel, Sum.elim_inl, Block.hSel, outWireIdx_mW, remapSelWire, hm,
      ↓reduceIte, hcw]
  · rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨i, rfl⟩
    · simp [selWireIdx, Amp.fSel, Block.hSel, Block.labW_zero, remapSelWire, hcw]
    · have hi : i.1 < k := i.2
      simp only [selWireIdx, Amp.fSel, Sum.elim_inl, Block.hSel, Block.labW_succ, outWireIdx_pW_ix,
        remapSelWire, Fin.val_succ, hcw]
      split_ifs <;> omega
  · have hd : d.1 < q := d.2
    simp only [selWireIdx, Amp.fSel, Sum.elim_inl, Block.hSel, outWireIdx_dW, remapSelWire, hcw]
    split_ifs <;> omega
  · have hj : j.1 < Round.concWork q := j.2
    simp only [selWireIdx, Amp.fSel, Sum.elim_inl, Block.hSel, outWireIdx_wW, remapSelWire, hcw]
    split_ifs <;> omega
  · simp only [selWireIdx, Amp.fSel, Sum.elim_inr, outWireIdx_tSel, remapSelWire, hcw]
    split_ifs <;> omega

/-- Extract the underlying natural number from `Val.int` (default `0`). -/
def valNat : Val → ℕ
  | .int z => z.toNat
  | _ => 0

@[simp] lemma valNat_valOfNat (n : ℕ) : valNat (valOfNat n) = n := rfl

lemma valOfNat_valNat_of_exists {v : Val} (h : ∃ n : ℕ, v = valOfNat n) :
    valOfNat (valNat v) = v := by
  rcases h with ⟨n, rfl⟩; rfl

/-! ### Leaf `CircuitDesc` wire-remapping generators -/

section LeafRemap

/-- Computable `BitWhile` generator for `remapSelWire (q z) (w z) (k z) (x z)`. -/
def genRemapWire {Γ : GenCtx} {q w k x : Γ.X → ℕ}
    (gq : Gen Γ (fun z => valOfNat (q z)))
    (gw : Gen Γ (fun z => valOfNat (w z)))
    (gk : Gen Γ (fun z => valOfNat (k z)))
    (gx : Gen Γ (fun z => valOfNat (x z))) :
    Gen Γ (fun z => valOfNat (remapSelWire (q z) (w z) (k z) (x z))) :=
  let gQW := Gen.addNat gq gw
  let gQWK := Gen.addNat gQW gk
  let g3K := Gen.addNat (Gen.constNat 3) gk
  let gLim := Gen.addNat g3K gQW
  let b1 := Gen.addNat (Gen.addNat gQWK (Gen.constNat 2)) gx
  let b2 := gQWK
  let b3 := Gen.addNat gQW (Gen.subNat gx (Gen.constNat 3))
  let b4 := Gen.subNat gx g3K
  let b5 := Gen.addNat gx (Gen.constNat 2)
  Gen.congr
    (Gen.ite (Gen.ltNat gx (Gen.constNat 2)) b1
      (Gen.ite (Gen.eqVal gx (Gen.constNat 2)) b2
        (Gen.ite (Gen.ltNat gx g3K) b3
          (Gen.ite (Gen.ltNat gx gLim) b4 b5))))
    (fun z => by
      have heq2 : (valOfNat (x z) = valOfNat 2) ↔ x z = 2 :=
        ⟨fun h => valOfNat_inj h, congrArg valOfNat⟩
      unfold remapSelWire
      by_cases h1 : x z < 2
      · simp [h1]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : x z = 2
        · simp [h2]
        · have h2' : ¬ (valOfNat (x z) = valOfNat 2) := fun h => h2 (heq2.mp h)
          simp only [h2, h2', decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : x z < 3 + k z
          · simp [h3]
          · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h4 : x z < 3 + k z + q z + w z
            · have h4' : x z < 3 + k z + (q z + w z) := by omega
              simp [h4, h4']
            · have h4' : ¬ (x z < 3 + k z + (q z + w z)) := by omega
              simp [h4, h4'])

/-- Map `remapSelWire` over every element of an array of `valOfNat` wire indices. -/
def genRemapWireArr {Γ : GenCtx} {q w k : Γ.X → ℕ} {ns : Γ.X → List ℕ}
    (gq : Gen Γ (fun z => valOfNat (q z)))
    (gw : Gen Γ (fun z => valOfNat (w z)))
    (gk : Gen Γ (fun z => valOfNat (k z)))
    (gArr : Gen Γ (fun z => Val.arr ((ns z).map valOfNat))) :
    Gen Γ (fun z => Val.arr ((ns z).map (fun n => valOfNat (remapSelWire (q z) (w z) (k z) n)))) :=
  let eCtx := Gen.elemArgCtx Γ (fun z => (ns z).map valOfNat) gArr.small
  let gElemNat : Gen eCtx (fun u => valOfNat (valNat u.v)) :=
    Gen.congr (Gen.elemVal (hxs := gArr.small)) (fun u => by
      obtain ⟨n, _, hn⟩ := List.mem_map.mp u.hv
      rw [← hn]; rfl)
  Gen.congr
    (Gen.mapArr (f := fun z v => valOfNat (remapSelWire (q z) (w z) (k z) (valNat v))) gArr
      (genRemapWire (Gen.liftElem gq) (Gen.liftElem gw) (Gen.liftElem gk) gElemNat))
    (fun z => by
      simp only [List.map_map, Function.comp_def, valNat_valOfNat])

/-- Pure value-level remapping of a `gateValOf` value along `remapSelWire`. -/
def remapGateVal (q w k : ℕ) : Val → Val
  | .arr [tag, a] => .arr [tag, valOfNat (remapSelWire q w k (valNat a))]
  | .arr [tag, a, b] =>
      .arr [tag, valOfNat (remapSelWire q w k (valNat a)),
        valOfNat (remapSelWire q w k (valNat b))]
  | .arr [tag, a, b, c] =>
      .arr [tag, valOfNat (remapSelWire q w k (valNat a)),
        valOfNat (remapSelWire q w k (valNat b)),
        valOfNat (remapSelWire q w k (valNat c))]
  | v => v

lemma remapGateVal_gateValOf {ι : Type*} {w₁ w₂ : ι → ℕ} {q w k : ℕ}
    (hMap : ∀ u, remapSelWire q w k (w₁ u) = w₂ u) (g : Gate ι) :
    remapGateVal q w k (gateValOf w₁ g) = gateValOf w₂ g := by
  cases g <;> simp [gateValOf, remapGateVal, hMap]

private def valAsList : Val → List Val
  | .arr xs => xs
  | _ => []

@[simp] private lemma valAsList_arr (xs : List Val) : valAsList (.arr xs) = xs := rfl

/-- Computable `BitWhile` generator for `remapGateVal` on any valid `gateValOf` value. -/
def genRemapGateVal {Γ : GenCtx} {ι : Γ.X → Type*} {w₁ : ∀ z, ι z → ℕ}
    {q w k : Γ.X → ℕ} {v : Γ.X → Val}
    (hv : ∀ z, ∃ g : Gate (ι z), gateValOf (w₁ z) g = v z)
    (gq : Gen Γ (fun z => valOfNat (q z)))
    (gw : Gen Γ (fun z => valOfNat (w z)))
    (gk : Gen Γ (fun z => valOfNat (k z)))
    (gv : Gen Γ v) :
    Gen Γ (fun z => remapGateVal (q z) (w z) (k z) (v z)) :=
  let gArr : Gen Γ (fun z => Val.arr (valAsList (v z))) :=
    Gen.congr gv (fun z => by obtain ⟨g, hg⟩ := hv z; rw [← hg]; cases g <;> rfl)
  let gLen := Gen.lenArr gArr
  let gTag := Gen.getArrD gArr (Gen.constNat 0)
  let gAt (idx : ℕ) : Gen Γ (fun z => valOfNat (valNat ((valAsList (v z)).getD idx (.int 0)))) :=
    Gen.congr (Gen.getArrD gArr (Gen.constNat idx)) (fun z => by
      obtain ⟨g, hg⟩ := hv z
      rw [← hg]
      cases g <;> cases idx with
      | zero => rfl
      | succ i =>
          cases i with
          | zero => rfl
          | succ j =>
              cases j with
              | zero => rfl
              | succ r =>
                  cases r with
                  | zero => rfl
                  | succ _ => rfl)
  let gA := genRemapWire gq gw gk (gAt 1)
  let gB := genRemapWire gq gw gk (gAt 2)
  let gC := genRemapWire gq gw gk (gAt 3)
  Gen.congr
    (Gen.ite (Gen.eqVal gLen (Gen.constNat 2)) (Gen.arr2 gTag gA)
      (Gen.ite (Gen.eqVal gLen (Gen.constNat 3)) (Gen.arr3 gTag gA gB)
        (Gen.arr4 gTag gA gB gC)))
    (fun z => by
      obtain ⟨g, hg⟩ := hv z
      rw [← hg]
      have h32 : ¬ (valOfNat 3 = valOfNat 2) := fun h => by have := valOfNat_inj h; omega
      have h42 : ¬ (valOfNat 4 = valOfNat 2) := fun h => by have := valOfNat_inj h; omega
      have h43 : ¬ (valOfNat 4 = valOfNat 3) := fun h => by have := valOfNat_inj h; omega
      cases g <;>
        simp [gateValOf, valAsList, remapGateVal, h32, h42, h43])

/-- Map `remapGateVal` over a `gateListValOf` array. -/
def genRemapGateList {Γ : GenCtx} {ι : Γ.X → Type*} {w₁ w₂ : ∀ z, ι z → ℕ}
    {q w k : Γ.X → ℕ} {gs : ∀ z, List (Gate (ι z))}
    (hMap : ∀ z u, remapSelWire (q z) (w z) (k z) (w₁ z u) = w₂ z u)
    (gq : Gen Γ (fun z => valOfNat (q z)))
    (gw : Gen Γ (fun z => valOfNat (w z)))
    (gk : Gen Γ (fun z => valOfNat (k z)))
    (ggs : Gen Γ (fun z => gateListValOf (w₁ z) (gs z))) :
    Gen Γ (fun z => gateListValOf (w₂ z) (gs z)) :=
  let eCtx := Gen.elemArgCtx Γ (fun z => (gs z).map (gateValOf (w₁ z))) ggs.small
  Gen.congr
    (Gen.mapArr ggs
      (genRemapGateVal (Γ := eCtx) (ι := fun u => ι u.x) (w₁ := fun u => w₁ u.x)
        (fun u => by obtain ⟨g, _, hg⟩ := List.mem_map.mp u.hv; exact ⟨g, hg⟩)
        (Gen.liftElem gq) (Gen.liftElem gw) (Gen.liftElem gk)
        (Gen.elemVal (hxs := ggs.small))))
    (fun z => by
      simp only [gateListValOf, valOfList, List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro g _
      exact remapGateVal_gateValOf (hMap z) g)

/-- Map wire remapping over a `valOfList (cgateValOf w₁ rIdx) cs` array. -/
def genRemapCGateList {Γ : GenCtx} {ι R : Γ.X → Type*} {w₁ w₂ : ∀ z, ι z → ℕ}
    {rIdx : ∀ z, R z → ℕ} {q w k : Γ.X → ℕ} {cs : ∀ z, List (CGate (ι z) (R z))}
    (hMap : ∀ z u, remapSelWire (q z) (w z) (k z) (w₁ z u) = w₂ z u)
    (gq : Gen Γ (fun z => valOfNat (q z)))
    (gw : Gen Γ (fun z => valOfNat (w z)))
    (gk : Gen Γ (fun z => valOfNat (k z)))
    (gcs : Gen Γ (fun z => valOfList (cgateValOf (w₁ z) (rIdx z)) (cs z))) :
    Gen Γ (fun z => valOfList (cgateValOf (w₂ z) (rIdx z)) (cs z)) :=
  let eCtx := Gen.elemArgCtx Γ (fun z => (cs z).map (cgateValOf (w₁ z) (rIdx z))) gcs.small
  let gPair : Gen eCtx (fun u => valOfPair
      ((valAsList u.v).getD 0 (.int 0)) ((valAsList u.v).getD 1 (.int 0))) :=
    Gen.congr (Gen.elemVal (hxs := gcs.small)) (fun u => by
      obtain ⟨⟨f, g⟩, _, hfg⟩ := List.mem_map.mp u.hv
      rw [← hfg]; rfl)
  let gForm := Gen.fst gPair
  let gGate := genRemapGateVal (Γ := eCtx) (ι := fun u => ι u.x) (w₁ := fun u => w₁ u.x)
    (fun u => by
      obtain ⟨⟨f, g⟩, _, hfg⟩ := List.mem_map.mp u.hv
      exact ⟨g, by rw [← hfg]; rfl⟩)
    (Gen.liftElem gq) (Gen.liftElem gw) (Gen.liftElem gk) (Gen.snd gPair)
  Gen.congr
    (Gen.mapArr
      (f := fun z v => valOfPair ((valAsList v).getD 0 (.int 0))
        (remapGateVal (q z) (w z) (k z) ((valAsList v).getD 1 (.int 0))))
      gcs (Gen.pair gForm gGate))
    (fun z => by
      simp only [valOfList, List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      rintro ⟨f, g⟩ _
      simp only [cgateValOf, valAsList, valOfPair, List.getD_cons_zero, List.getD_cons_succ,
        remapGateVal_gateValOf (hMap z) g])

/-- Arguments for remapping one non-`seq` leaf `CircuitDesc` node along `Amp.fSel`. -/
structure RemapLeafArg where
  q : ℕ
  k : ℕ
  t : ℕ
  D : CircuitDesc (AmpSW (Fin q) (Round.concWork q) k t)
  hLeaf : match D with | .seq _ _ => False | _ => True

/-- Generator context for remapping a single leaf `CircuitDesc` node along `Amp.fSel`. -/
def remapLeafCtx : GenCtx where
  X := RemapLeafArg
  size a := a.q + concWorkC a.q + a.k +
    (descValOf (selWireIdx a.q (a.k + 1) a.t) a.D).bitLen
  input a := Val.arr [
    valOfNat a.q,
    valOfNat (concWorkC a.q),
    valOfNat a.k,
    descValOf (selWireIdx a.q (a.k + 1) a.t) a.D
  ]
  ge a := by
    have h4 := bitLen_descValOf_pos (selWireIdx a.q (a.k + 1) a.t) a.D
    omega
  small := by
    refine ⟨2, fun a => ?_⟩
    have h4 := bitLen_descValOf_pos (selWireIdx a.q (a.k + 1) a.t) a.D
    have hq : a.q.size ≤ a.q := Nat.size_le.mpr Nat.lt_two_pow_self
    have hw : (concWorkC a.q).size ≤ concWorkC a.q := Nat.size_le.mpr Nat.lt_two_pow_self
    have hk : a.k.size ≤ a.k := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bitLen_valOfNat, add_zero]
    unfold polyBd
    nlinarith

private lemma descValOf_isArr {ι : Type*} (w : ι → ℕ) (D : CircuitDesc ι) :
    Val.arr (valAsList (descValOf w D)) = descValOf w D := by
  cases D <;> rfl

private lemma feedRuleValOf_isArr {ι : Type*} (w : ι → ℕ) {m : ℕ} (r : FeedRule ι m) :
    Val.arr (valAsList (feedRuleValOf w r)) = feedRuleValOf w r := by
  cases r <;> rfl

private lemma valOfFinVec_wire_eq_map {ι : Type*} {n : ℕ} (w : ι → ℕ) (f : Fin n → ι) :
    valOfFinVec (fun i : Fin n => valOfNat (w (f i))) _root_.id =
      Val.arr ((List.ofFn (fun i : Fin n => w (f i))).map valOfNat) := by
  simp [valOfFinVec, valOfList, List.map_ofFn, Function.comp_def]

private lemma form_val_congr {ι : Type} (w : ι → ℕ)
    {p₁ p₂ : Σ m : ℕ, List (CGate ι (Fin m))} (h : p₁ = p₂) :
    valOfList (cgateValOf w Fin.val) p₁.2 = valOfList (cgateValOf w Fin.val) p₂.2 := by
  cases h; rfl

private lemma tele_val_congr {ι : Type} (w : ι → ℕ)
    {p₁ p₂ : Σ m : ℕ, List (CGate ι (Fin m ⊕ Fin m))} (h : p₁ = p₂) :
    valOfList (cgateValOf w (sumFinIdx p₁.1)) p₁.2 =
      valOfList (cgateValOf w (sumFinIdx p₂.1)) p₂.2 := by
  cases h; rfl

private def leafInArr : Gen remapLeafCtx (fun a => Val.arr [
    valOfNat a.q, valOfNat (concWorkC a.q), valOfNat a.k,
    descValOf (selWireIdx a.q (a.k + 1) a.t) a.D]) :=
  Gen.congr Gen.id (fun _ => rfl)

private def leafQ : Gen remapLeafCtx (fun a => valOfNat a.q) :=
  Gen.congr (Gen.getArrD leafInArr (Gen.constNat 0)) (fun _ => rfl)

private def leafW : Gen remapLeafCtx (fun a => valOfNat (concWorkC a.q)) :=
  Gen.congr (Gen.getArrD leafInArr (Gen.constNat 1)) (fun _ => rfl)

private def leafK : Gen remapLeafCtx (fun a => valOfNat a.k) :=
  Gen.congr (Gen.getArrD leafInArr (Gen.constNat 2)) (fun _ => rfl)

private def leafD : Gen remapLeafCtx (fun a =>
    Val.arr (valAsList (descValOf (selWireIdx a.q (a.k + 1) a.t) a.D))) :=
  Gen.congr (Gen.getArrD leafInArr (Gen.constNat 3)) (fun a => by simp [descValOf_isArr])

private def leafTag : Gen remapLeafCtx (fun a =>
    (valAsList (descValOf (selWireIdx a.q (a.k + 1) a.t) a.D)).getD 0 (.int 0)) :=
  Gen.getArrD leafD (Gen.constNat 0)

private def leafIsGatesPred (a : remapLeafCtx.X) : Bool :=
  decide ((valAsList (descValOf (selWireIdx a.q (a.k + 1) a.t) a.D)).getD 0 (.int 0) = .int 0)

private abbrev leafGatesCtx : GenCtx := Gen.subCtx remapLeafCtx (fun a => leafIsGatesPred a = true)
private abbrev leafNonGatesCtx : GenCtx := Gen.subCtx remapLeafCtx (fun a => leafIsGatesPred a = false)

private def leafIsFeedPred (a : leafNonGatesCtx.X) : Bool :=
  decide ((valAsList (descValOf (selWireIdx a.1.q (a.1.k + 1) a.1.t) a.1.D)).getD 0 (.int 0) = .int 1)

private abbrev leafFeedCtx : GenCtx := Gen.subCtx leafNonGatesCtx (fun a => leafIsFeedPred a = true)
private abbrev leafTeleCtx : GenCtx := Gen.subCtx leafNonGatesCtx (fun a => leafIsFeedPred a = false)

private def leafIsFormPred (a : leafFeedCtx.X) : Bool :=
  decide ((valAsList ((valAsList (descValOf (selWireIdx a.1.1.q (a.1.1.k + 1) a.1.1.t) a.1.1.D)).getD 4 (.int 0))).getD 0 (.int 0) = .int 0)

private abbrev leafFormCtx : GenCtx := Gen.subCtx leafFeedCtx (fun a => leafIsFormPred a = true)
private abbrev leafExtCtx : GenCtx := Gen.subCtx leafFeedCtx (fun a => leafIsFormPred a = false)

private def leafD_ng : Gen leafNonGatesCtx (fun a =>
    Val.arr (valAsList (descValOf (selWireIdx a.1.q (a.1.k + 1) a.1.t) a.1.D))) := Gen.liftSub leafD
private def leafQ_ng : Gen leafNonGatesCtx (fun a => valOfNat a.1.q) := Gen.liftSub leafQ
private def leafW_ng : Gen leafNonGatesCtx (fun a => valOfNat (concWorkC a.1.q)) := Gen.liftSub leafW
private def leafK_ng : Gen leafNonGatesCtx (fun a => valOfNat a.1.k) := Gen.liftSub leafK

private def leafDF : Gen leafFeedCtx (fun a =>
    Val.arr (valAsList (descValOf (selWireIdx a.1.1.q (a.1.1.k + 1) a.1.1.t) a.1.1.D))) :=
  Gen.liftSub leafD_ng
private def leafQF : Gen leafFeedCtx (fun a => valOfNat a.1.1.q) := Gen.liftSub leafQ_ng
private def leafWF : Gen leafFeedCtx (fun a => valOfNat (concWorkC a.1.1.q)) := Gen.liftSub leafW_ng
private def leafKF : Gen leafFeedCtx (fun a => valOfNat a.1.1.k) := Gen.liftSub leafK_ng

private lemma leafFeedExists (a : leafFeedCtx.X) :
    ∃ (m : ℕ) (r o : Fin m → AmpSW (Fin a.1.1.q) (Round.concWork a.1.1.q) a.1.1.k a.1.1.t)
      (rule : FeedRule (AmpSW (Fin a.1.1.q) (Round.concWork a.1.1.q) a.1.1.k a.1.1.t) m),
      a.1.1.D = .feed m r o rule := by
  have h := of_decide_eq_true a.2
  cases hD : a.1.1.D with
  | feed m r o rule => exact ⟨m, r, o, rule, rfl⟩
  | gates _ => rw [hD] at h; simp [descValOf, valAsList] at h
  | tele _ _ _ _ _ => rw [hD] at h; simp [descValOf, valAsList] at h
  | seq _ _ => exact False.elim (by simpa [hD] using a.1.1.hLeaf)

private def leafFeedRuleRaw : Gen leafFeedCtx (fun a =>
    Val.arr (valAsList ((valAsList (descValOf (selWireIdx a.1.1.q (a.1.1.k + 1) a.1.1.t) a.1.1.D)).getD 4 (.int 0)))) :=
  Gen.congr (Gen.getArrD leafDF (Gen.constNat 4)) (fun a => by
    rcases leafFeedExists a with ⟨m, r, o, rule, hD⟩
    simp only [hD, descValOf, valAsList_arr, List.getD_cons_succ, List.getD_cons_zero,
      feedRuleValOf_isArr])

private noncomputable def genRemapLeafGates : Gen leafGatesCtx (fun a =>
    descValOf (outWireIdx a.1.q (Round.concWork a.1.q) a.1.k a.1.t ∘ Amp.fSel) a.1.D) := by
  let getGates : ∀ a : leafGatesCtx.X,
      List (Gate (AmpSW (Fin a.1.q) (Round.concWork a.1.q) a.1.k a.1.t)) :=
    fun a => match a.1.D with | .gates l => l | _ => []
  have hGatesEq : ∀ a : leafGatesCtx.X, a.1.D = .gates (getGates a) := fun a => by
    have h := of_decide_eq_true a.2
    cases hD : a.1.D with
    | gates l => simp [getGates, hD]
    | feed _ _ _ _ => rw [hD] at h; simp [descValOf, valAsList] at h
    | tele _ _ _ _ _ => rw [hD] at h; simp [descValOf, valAsList] at h
    | seq _ _ => exact False.elim (by simpa [hD] using a.1.hLeaf)
  let gGatesList : Gen leafGatesCtx (fun a =>
      gateListValOf (selWireIdx a.1.q (a.1.k + 1) a.1.t) (getGates a)) :=
    Gen.congr (Gen.getArrD (Gen.liftSub leafD) (Gen.constNat 1)) (fun a => by
      have h := hGatesEq a; rw [h]; rfl)
  exact Gen.congr
    (Gen.arr2 (Gen.constInt 0)
      (genRemapGateList
        (hMap := fun a u => remapSelWire_selWireIdx_eq a.1.q a.1.k a.1.t u)
        (Gen.liftSub leafQ) (Gen.liftSub leafW) (Gen.liftSub leafK) gGatesList))
    (fun a => by rw [hGatesEq a]; rfl)

private noncomputable def leafFeedRuleOutVal (a : RemapLeafArg) : Val :=
  match a.D with
  | .feed _ _ _ rule =>
      feedRuleValOf (outWireIdx a.q (Round.concWork a.q) a.k a.t ∘ Amp.fSel) rule
  | _ => .int 0

private noncomputable def genRemapFeedForm : Gen leafFormCtx (fun a =>
    leafFeedRuleOutVal a.1.1.1) := by
  let getForm : ∀ a : leafFormCtx.X, Σ m : ℕ,
      List (CGate (AmpSW (Fin a.1.1.1.q) (Round.concWork a.1.1.1.q) a.1.1.1.k a.1.1.1.t) (Fin m)) :=
    fun a => match a.1.1.1.D with | .feed m _ _ (.form cs _) => ⟨m, cs⟩ | _ => ⟨0, []⟩
  let getFormDep : leafFormCtx.X → Option ℕ := fun a =>
    match a.1.1.1.D with | .feed _ _ _ (.form _ dep) => dep | _ => none
  have hFormEq : ∀ a : leafFormCtx.X,
      ∃ (m : ℕ) (r o : Fin m → AmpSW (Fin a.1.1.1.q) (Round.concWork a.1.1.1.q) a.1.1.1.k a.1.1.1.t)
        (cs : List (CGate (AmpSW (Fin a.1.1.1.q) (Round.concWork a.1.1.1.q) a.1.1.1.k a.1.1.1.t)
          (Fin m))) (dep : Option ℕ),
        a.1.1.1.D = .feed m r o (.form cs dep) := fun a => by
    rcases leafFeedExists a.1 with ⟨m, r, o, rule, hD⟩
    cases rule with
    | form cs dep => exact ⟨m, r, o, cs, dep, hD⟩
    | extCorr _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        have h := of_decide_eq_true a.2
        simp [hD, descValOf, feedRuleValOf, valAsList] at h
  let gRuleF : Gen leafFormCtx (fun a =>
      Val.arr (valAsList ((valAsList (descValOf (selWireIdx a.1.1.1.q (a.1.1.1.k + 1) a.1.1.1.t) a.1.1.1.D)).getD 4 (.int 0)))) :=
    Gen.liftSub leafFeedRuleRaw
  let gFormCs : Gen leafFormCtx (fun a =>
      valOfList (cgateValOf (selWireIdx a.1.1.1.q (a.1.1.1.k + 1) a.1.1.1.t) Fin.val)
        (getForm a).2) :=
    Gen.congr (Gen.getArrD gRuleF (Gen.constNat 1)) (fun a => by
      rcases hFormEq a with ⟨m, r, o, cs, dep, hD⟩
      have hgf : getForm a = ⟨m, cs⟩ := by simp [getForm, hD]
      simp only [hD, descValOf, feedRuleValOf, valAsList_arr, List.getD_cons_succ,
        List.getD_cons_zero]
      exact (form_val_congr _ hgf).symm)
  let gFormDep : Gen leafFormCtx (fun a => optNatVal (getFormDep a)) :=
    Gen.congr (Gen.getArrD gRuleF (Gen.constNat 2)) (fun a => by
      rcases hFormEq a with ⟨m, r, o, cs, dep, hD⟩
      simp only [getFormDep, hD, descValOf, feedRuleValOf, valAsList_arr, List.getD_cons_succ,
        List.getD_cons_zero])
  exact Gen.congr
    (Gen.arr3 (Gen.constInt 0)
      (genRemapCGateList (R := fun a => Fin (getForm a).1) (rIdx := fun _ => Fin.val)
        (cs := fun a => (getForm a).2)
        (hMap := fun a u => remapSelWire_selWireIdx_eq a.1.1.1.q a.1.1.1.k a.1.1.1.t u)
        (Gen.liftSub leafQF) (Gen.liftSub leafWF) (Gen.liftSub leafKF) gFormCs)
      gFormDep)
    (fun a => by
      rcases hFormEq a with ⟨m, r, o, cs, dep, hD⟩
      have hgf : getForm a = ⟨m, cs⟩ := by simp [getForm, hD]
      have hgd : getFormDep a = dep := by simp [getFormDep, hD]
      simp only [leafFeedRuleOutVal, hD, hgd, feedRuleValOf, valOfInt]
      have hc := form_val_congr (outWireIdx a.1.1.1.q (Round.concWork a.1.1.1.q) a.1.1.1.k a.1.1.1.t ∘ Amp.fSel) hgf
      exact congrArg (fun v => Val.arr [Val.int 0, v, optNatVal dep]) hc)

private noncomputable def genRemapFeedExt : Gen leafExtCtx (fun a =>
    leafFeedRuleOutVal a.1.1.1) := by
  have hExtExists : ∀ a : leafExtCtx.X,
      ∃ (m : ℕ) (r o : Fin m → AmpSW (Fin a.1.1.1.q) (Round.concWork a.1.1.1.q) a.1.1.1.k a.1.1.1.t)
        (Lr Lc Lin : ℕ)
        (g : Bits (Fin Lr) × Bits (Fin Lin) → AmpSW (Fin a.1.1.1.q) (Round.concWork a.1.1.1.q) a.1.1.1.k a.1.1.1.t)
        (lab : Fin (Lr + Lc + Lin) → AmpSW (Fin a.1.1.1.q) (Round.concWork a.1.1.1.q) a.1.1.1.k a.1.1.1.t)
        (ec : Bits (Fin Lc) → AmpSW (Fin a.1.1.1.q) (Round.concWork a.1.1.1.q) a.1.1.1.k a.1.1.1.t)
        (W : Bits (Fin Lc) × Fin (m + 1) → AmpSW (Fin a.1.1.1.q) (Round.concWork a.1.1.1.q) a.1.1.1.k a.1.1.1.t)
        (acc : AmpSW (Fin a.1.1.1.q) (Round.concWork a.1.1.1.q) a.1.1.1.k a.1.1.1.t)
        (c : Fin m → AmpSW (Fin a.1.1.1.q) (Round.concWork a.1.1.1.q) a.1.1.1.k a.1.1.1.t)
        (c₀ : AmpSW (Fin a.1.1.1.q) (Round.concWork a.1.1.1.q) a.1.1.1.k a.1.1.1.t)
        (o' : Fin m → AmpSW (Fin a.1.1.1.q) (Round.concWork a.1.1.1.q) a.1.1.1.k a.1.1.1.t)
        (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
        (dep : Option ℕ),
        a.1.1.1.D = .feed m r o (.extCorr Lr Lc Lin g lab ec W acc c c₀ o' Q dep) := fun a => by
    rcases leafFeedExists a.1 with ⟨m, r, o, rule, hD⟩
    cases rule with
    | form _ _ =>
        have h := of_decide_eq_false a.2
        simp [hD, descValOf, feedRuleValOf, valAsList] at h
    | extCorr Lr Lc Lin g lab ec W acc c c₀ o' Q dep =>
        exact ⟨m, r, o, Lr, Lc, Lin, g, lab, ec, W, acc, c, c₀, o', Q, dep, hD⟩
  let gRuleE : Gen leafExtCtx (fun a =>
      Val.arr (valAsList ((valAsList (descValOf (selWireIdx a.1.1.1.q (a.1.1.1.k + 1) a.1.1.1.t) a.1.1.1.D)).getD 4 (.int 0)))) :=
    Gen.liftSub leafFeedRuleRaw
  let gQE : Gen leafExtCtx (fun a => valOfNat a.1.1.1.q) := Gen.liftSub leafQF
  let gWE : Gen leafExtCtx (fun a => valOfNat (concWorkC a.1.1.1.q)) := Gen.liftSub leafWF
  let gKE : Gen leafExtCtx (fun a => valOfNat a.1.1.1.k) := Gen.liftSub leafKF
  let extWireList (idx : ℕ) (a : leafExtCtx.X) : List ℕ :=
    match a.1.1.1.D with
    | .feed m _ _ (.extCorr Lr Lc Lin g lab ec W _ c _ o' _ _) =>
        match idx with
        | 5 => List.ofFn (fun i => selWireIdx a.1.1.1.q (a.1.1.1.k + 1) a.1.1.1.t (g (Prop21.eIn Lr Lin i)))
        | 6 => List.ofFn (fun i => selWireIdx a.1.1.1.q (a.1.1.1.k + 1) a.1.1.1.t (lab i))
        | 7 => List.ofFn (fun i => selWireIdx a.1.1.1.q (a.1.1.1.k + 1) a.1.1.1.t (ec (Prop21.bitsEquivFin Lc i)))
        | 8 => List.ofFn (fun i => selWireIdx a.1.1.1.q (a.1.1.1.k + 1) a.1.1.1.t (W (Prop21.eOut Lc (m + 1) i)))
        | 10 => List.ofFn (fun i => selWireIdx a.1.1.1.q (a.1.1.1.k + 1) a.1.1.1.t (c i))
        | 12 => List.ofFn (fun i => selWireIdx a.1.1.1.q (a.1.1.1.k + 1) a.1.1.1.t (o' i))
        | _ => []
    | _ => []
  let extWireNat (idx : ℕ) (a : leafExtCtx.X) : ℕ :=
    match a.1.1.1.D with
    | .feed _ _ _ (.extCorr _ _ _ _ _ _ _ acc _ c₀ _ _ _) =>
        if idx = 9 then selWireIdx a.1.1.1.q (a.1.1.1.k + 1) a.1.1.1.t acc
        else selWireIdx a.1.1.1.q (a.1.1.1.k + 1) a.1.1.1.t c₀
    | _ => 0
  let mkExtWireArr (idx : ℕ) (hIdx : idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 10 ∨ idx = 12) :
      Gen leafExtCtx (fun a => Val.arr ((extWireList idx a).map (fun n =>
        valOfNat (remapSelWire a.1.1.1.q (concWorkC a.1.1.1.q) a.1.1.1.k n)))) :=
    genRemapWireArr gQE gWE gKE (Gen.congr (Gen.getArrD gRuleE (Gen.constNat idx)) (fun a => by
      rcases hExtExists a with ⟨m, r, o, Lr, Lc, Lin, g, lab, ec, W, acc, c, c₀, o', Q, dep, hD⟩
      rcases hIdx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [extWireList, hD, descValOf, feedRuleValOf, valAsList_arr,
          List.getD_cons_succ, List.getD_cons_zero, valOfFinVec_wire_eq_map]))
  let mkExtWireNat (idx : ℕ) (hIdx : idx = 9 ∨ idx = 11) :
      Gen leafExtCtx (fun a => valOfNat (remapSelWire a.1.1.1.q (concWorkC a.1.1.1.q) a.1.1.1.k (extWireNat idx a))) :=
    genRemapWire gQE gWE gKE (Gen.congr (Gen.getArrD gRuleE (Gen.constNat idx)) (fun a => by
      rcases hExtExists a with ⟨m, r, o, Lr, Lc, Lin, g, lab, ec, W, acc, c, c₀, o', Q, dep, hD⟩
      rcases hIdx with rfl | rfl <;>
        simp only [extWireNat, hD, descValOf, feedRuleValOf, valAsList_arr,
          List.getD_cons_succ, List.getD_cons_zero, ↓reduceIte, show (11 : ℕ) ≠ 9 by decide]))
  let gExtPart1 := Gen.arr5 (Gen.constInt 1)
    (Gen.getArrD gRuleE (Gen.constNat 1))
    (Gen.getArrD gRuleE (Gen.constNat 2))
    (Gen.getArrD gRuleE (Gen.constNat 3))
    (Gen.getArrD gRuleE (Gen.constNat 4))
  let gExtPart2 := Gen.arr5
    (mkExtWireArr 5 (Or.inl rfl))
    (mkExtWireArr 6 (Or.inr (Or.inl rfl)))
    (mkExtWireArr 7 (Or.inr (Or.inr (Or.inl rfl))))
    (mkExtWireArr 8 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (mkExtWireNat 9 (Or.inl rfl))
  let gExtPart3 := Gen.arr4
    (mkExtWireArr 10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (mkExtWireNat 11 (Or.inr rfl))
    (mkExtWireArr 12 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    (Gen.getArrD gRuleE (Gen.constNat 13))
  exact Gen.congr (Gen.appendArr (Gen.appendArr gExtPart1 gExtPart2) gExtPart3) (fun a => by
    rcases hExtExists a with ⟨m, r, o, Lr, Lc, Lin, g, lab, ec, W, acc, c, c₀, o', Q, dep, hD⟩
    simp only [leafFeedRuleOutVal, hD, descValOf, feedRuleValOf, valAsList_arr, extWireList, extWireNat,
      List.getD_cons_succ, List.getD_cons_zero, ↓reduceIte, show (11 : ℕ) ≠ 9 by decide,
      List.append_assoc, List.cons_append, List.nil_append, valOfFinVec_wire_eq_map,
      List.map_ofFn, Function.comp_def, remapSelWire_selWireIdx_eq, valOfInt])

private noncomputable def genRemapLeafFeed : Gen leafFeedCtx (fun a =>
    descValOf (outWireIdx a.1.1.q (Round.concWork a.1.1.q) a.1.1.k a.1.1.t ∘ Amp.fSel) a.1.1.D) := by
  let getFeedM : leafFeedCtx.X → ℕ := fun a =>
    match a.1.1.D with | .feed m _ _ _ => m | _ => 0
  let getFeedR : leafFeedCtx.X → List ℕ := fun a =>
    match a.1.1.D with
    | .feed _ r _ _ => List.ofFn (fun i => selWireIdx a.1.1.q (a.1.1.k + 1) a.1.1.t (r i))
    | _ => []
  let getFeedO : leafFeedCtx.X → List ℕ := fun a =>
    match a.1.1.D with
    | .feed _ _ o _ => List.ofFn (fun i => selWireIdx a.1.1.q (a.1.1.k + 1) a.1.1.t (o i))
    | _ => []
  let gFeedM : Gen leafFeedCtx (fun a => valOfNat (getFeedM a)) :=
    Gen.congr (Gen.getArrD leafDF (Gen.constNat 1)) (fun a => by
      rcases leafFeedExists a with ⟨m, r, o, rule, hD⟩
      simp only [getFeedM, hD, descValOf, valAsList_arr, List.getD_cons_succ,
        List.getD_cons_zero])
  let gFeedRArr : Gen leafFeedCtx (fun a => Val.arr ((getFeedR a).map valOfNat)) :=
    Gen.congr (Gen.getArrD leafDF (Gen.constNat 2)) (fun a => by
      rcases leafFeedExists a with ⟨m, r, o, rule, hD⟩
      simp only [getFeedR, hD, descValOf, valAsList_arr, List.getD_cons_succ, List.getD_cons_zero,
        valOfFinVec_wire_eq_map])
  let gFeedOArr : Gen leafFeedCtx (fun a => Val.arr ((getFeedO a).map valOfNat)) :=
    Gen.congr (Gen.getArrD leafDF (Gen.constNat 3)) (fun a => by
      rcases leafFeedExists a with ⟨m, r, o, rule, hD⟩
      simp only [getFeedO, hD, descValOf, valAsList_arr, List.getD_cons_succ, List.getD_cons_zero,
        valOfFinVec_wire_eq_map])
  let gIsForm : Gen leafFeedCtx (fun a => valOfBool (leafIsFormPred a)) :=
    Gen.eqVal (Gen.getArrD leafFeedRuleRaw (Gen.constNat 0)) (Gen.constInt 0)
  let gFeedRuleOut : Gen leafFeedCtx (fun a => leafFeedRuleOutVal a.1.1) :=
    Gen.iteDep gIsForm genRemapFeedForm genRemapFeedExt
  exact Gen.congr
    (Gen.arr5 (Gen.constInt 1) gFeedM
      (genRemapWireArr leafQF leafWF leafKF gFeedRArr)
      (genRemapWireArr leafQF leafWF leafKF gFeedOArr)
      gFeedRuleOut)
    (fun a => by
      rcases leafFeedExists a with ⟨m, r, o, rule, hD⟩
      simp only [leafFeedRuleOutVal, hD, getFeedM, getFeedR, getFeedO, descValOf,
        valOfFinVec_wire_eq_map, List.map_ofFn, Function.comp_def, remapSelWire_selWireIdx_eq,
        valOfInt])

private noncomputable def genRemapLeafTele : Gen leafTeleCtx (fun a =>
    descValOf (outWireIdx a.1.1.q (Round.concWork a.1.1.q) a.1.1.k a.1.1.t ∘ Amp.fSel) a.1.1.D) := by
  let getTele : ∀ a : leafTeleCtx.X, Σ m : ℕ,
      List (CGate (AmpSW (Fin a.1.1.q) (Round.concWork a.1.1.q) a.1.1.k a.1.1.t) (Fin m ⊕ Fin m)) :=
    fun a => match a.1.1.D with | .tele m _ _ _ cs => ⟨m, cs⟩ | _ => ⟨0, []⟩
  let getTeleA : leafTeleCtx.X → List ℕ := fun a =>
    match a.1.1.D with
    | .tele _ aw _ _ _ => List.ofFn (fun i => selWireIdx a.1.1.q (a.1.1.k + 1) a.1.1.t (aw i))
    | _ => []
  let getTeleR : leafTeleCtx.X → List ℕ := fun a =>
    match a.1.1.D with
    | .tele _ _ rw _ _ => List.ofFn (fun i => selWireIdx a.1.1.q (a.1.1.k + 1) a.1.1.t (rw i))
    | _ => []
  let getTeleO : leafTeleCtx.X → List ℕ := fun a =>
    match a.1.1.D with
    | .tele _ _ _ ow _ => List.ofFn (fun i => selWireIdx a.1.1.q (a.1.1.k + 1) a.1.1.t (ow i))
    | _ => []
  have hTeleEq : ∀ a : leafTeleCtx.X,
      ∃ (m : ℕ) (aw rw ow : Fin m → AmpSW (Fin a.1.1.q) (Round.concWork a.1.1.q) a.1.1.k a.1.1.t)
        (cs : List (CGate (AmpSW (Fin a.1.1.q) (Round.concWork a.1.1.q) a.1.1.k a.1.1.t)
          (Fin m ⊕ Fin m))),
        a.1.1.D = .tele m aw rw ow cs := fun a => by
    have h0 := of_decide_eq_false a.1.2
    have h1 := of_decide_eq_false a.2
    cases hD : a.1.1.D with
    | gates _ => rw [hD] at h0; simp [descValOf, valAsList] at h0
    | feed _ _ _ _ => rw [hD] at h1; simp [descValOf, valAsList] at h1
    | tele m aw rw ow cs => exact ⟨m, aw, rw, ow, cs, rfl⟩
    | seq _ _ => exact False.elim (by simpa [hD] using a.1.1.hLeaf)
  let gDT : Gen leafTeleCtx (fun a =>
      Val.arr (valAsList (descValOf (selWireIdx a.1.1.q (a.1.1.k + 1) a.1.1.t) a.1.1.D))) :=
    Gen.liftSub leafD_ng
  let gQT : Gen leafTeleCtx (fun a => valOfNat a.1.1.q) := Gen.liftSub leafQ_ng
  let gWT : Gen leafTeleCtx (fun a => valOfNat (concWorkC a.1.1.q)) := Gen.liftSub leafW_ng
  let gKT : Gen leafTeleCtx (fun a => valOfNat a.1.1.k) := Gen.liftSub leafK_ng
  let gTeleM : Gen leafTeleCtx (fun a => valOfNat (getTele a).1) :=
    Gen.congr (Gen.getArrD gDT (Gen.constNat 1)) (fun a => by
      rcases hTeleEq a with ⟨m, aw, rw, ow, cs, hD⟩
      simp only [getTele, hD, descValOf, valAsList_arr, List.getD_cons_succ, List.getD_cons_zero])
  let gTeleAArr : Gen leafTeleCtx (fun a => Val.arr ((getTeleA a).map valOfNat)) :=
    Gen.congr (Gen.getArrD gDT (Gen.constNat 2)) (fun a => by
      rcases hTeleEq a with ⟨m, aw, rw, ow, cs, hD⟩
      simp only [getTeleA, hD, descValOf, valAsList_arr, List.getD_cons_succ, List.getD_cons_zero,
        valOfFinVec_wire_eq_map])
  let gTeleRArr : Gen leafTeleCtx (fun a => Val.arr ((getTeleR a).map valOfNat)) :=
    Gen.congr (Gen.getArrD gDT (Gen.constNat 3)) (fun a => by
      rcases hTeleEq a with ⟨m, aw, rw, ow, cs, hD⟩
      simp only [getTeleR, hD, descValOf, valAsList_arr, List.getD_cons_succ, List.getD_cons_zero,
        valOfFinVec_wire_eq_map])
  let gTeleOArr : Gen leafTeleCtx (fun a => Val.arr ((getTeleO a).map valOfNat)) :=
    Gen.congr (Gen.getArrD gDT (Gen.constNat 4)) (fun a => by
      rcases hTeleEq a with ⟨m, aw, rw, ow, cs, hD⟩
      simp only [getTeleO, hD, descValOf, valAsList_arr, List.getD_cons_succ, List.getD_cons_zero,
        valOfFinVec_wire_eq_map])
  let gTeleCs : Gen leafTeleCtx (fun a =>
      valOfList (cgateValOf (selWireIdx a.1.1.q (a.1.1.k + 1) a.1.1.t) (sumFinIdx (getTele a).1))
        (getTele a).2) :=
    Gen.congr (Gen.getArrD gDT (Gen.constNat 5)) (fun a => by
      rcases hTeleEq a with ⟨m, aw, rw, ow, cs, hD⟩
      have hgt : getTele a = ⟨m, cs⟩ := by simp [getTele, hD]
      simp only [hD, descValOf, valAsList_arr, List.getD_cons_succ, List.getD_cons_zero]
      exact (tele_val_congr _ hgt).symm)
  exact Gen.congr
    (Gen.pushArr
      (Gen.arr5 (Gen.constInt 2) gTeleM
        (genRemapWireArr gQT gWT gKT gTeleAArr)
        (genRemapWireArr gQT gWT gKT gTeleRArr)
        (genRemapWireArr gQT gWT gKT gTeleOArr))
      (genRemapCGateList (R := fun a => Fin (getTele a).1 ⊕ Fin (getTele a).1)
        (rIdx := fun a => sumFinIdx (getTele a).1) (cs := fun a => (getTele a).2)
        (hMap := fun a u => remapSelWire_selWireIdx_eq a.1.1.q a.1.1.k a.1.1.t u)
        gQT gWT gKT gTeleCs))
    (fun a => by
      rcases hTeleEq a with ⟨m, aw, rw, ow, cs, hD⟩
      have hgt : getTele a = ⟨m, cs⟩ := by simp [getTele, hD]
      simp only [hD, getTeleA, getTeleR, getTeleO, descValOf, valOfFinVec_wire_eq_map,
        List.map_ofFn, Function.comp_def, remapSelWire_selWireIdx_eq,
        List.cons_append, List.nil_append, valOfInt]
      generalize getTele a = p at hgt
      subst hgt
      rfl)

/-- Deterministic polynomial-time generator remapping any non-`seq` leaf `CircuitDesc` node
from `selWireIdx q (k + 1) t` to `outWireIdx q (Round.concWork q) k t ∘ Amp.fSel`. -/
noncomputable def genRemapLeaf : Gen remapLeafCtx
    (fun a => descValOf (outWireIdx a.q (Round.concWork a.q) a.k a.t ∘ Amp.fSel) a.D) :=
  let gIsGates : Gen remapLeafCtx (fun a => valOfBool (leafIsGatesPred a)) :=
    Gen.eqVal leafTag (Gen.constInt 0)
  let gIsFeed : Gen leafNonGatesCtx (fun a => valOfBool (leafIsFeedPred a)) :=
    Gen.eqVal (Gen.liftSub leafTag) (Gen.constInt 1)
  Gen.iteDep gIsGates genRemapLeafGates (Gen.iteDep gIsFeed genRemapLeafFeed genRemapLeafTele)

end LeafRemap

/-! ### Iterative 2-stack `CircuitDesc` tree remapper (`progRemapDesc`) -/

section TreeRemap

private inductive RemapItem (ι : Type*) where
  | eval (D : CircuitDesc ι)
  | combine

private def remapItemVal {ι : Type*} (w : ι → ℕ) : RemapItem ι → Val
  | .eval D => .arr [.int 0, descValOf w D]
  | .combine => .arr [.int 1]

private def applyWork {ι : Type*} :
    List (RemapItem ι) → List (CircuitDesc ι) → List (CircuitDesc ι)
  | [], rs => rs
  | .eval D :: ws, rs => applyWork ws (D :: rs)
  | .combine :: ws, D₂ :: D₁ :: rs => applyWork ws (.seq D₁ D₂ :: rs)
  | .combine :: ws, rs => applyWork ws rs

private def WorkWF {ι : Type*} : List (RemapItem ι) → ℕ → Prop
  | [], n => n = 1
  | .eval _ :: ws, n => WorkWF ws (n + 1)
  | .combine :: ws, n => 2 ≤ n ∧ WorkWF ws (n - 1)

private def evalMass {ι : Type*} (ws : List (RemapItem ι)) : ℕ :=
  (ws.map fun | .eval D => D.treeSize | .combine => 0).sum

private def combCnt {ι : Type*} (ws : List (RemapItem ι)) : ℕ :=
  (ws.map fun | .eval _ => 0 | .combine => 1).sum

private def resMass {ι : Type*} (rs : List (CircuitDesc ι)) : ℕ :=
  (rs.map CircuitDesc.treeSize).sum

private def workBits {ι : Type*} (w : ι → ℕ) (ws : List (RemapItem ι)) : ℕ :=
  (ws.map fun | .eval D => (descValOf w D).bitLen | .combine => 0).sum

private def resBits {ι : Type*} (w : ι → ℕ) (rs : List (CircuitDesc ι)) : ℕ :=
  (rs.map fun D => (descValOf w D).bitLen).sum

private def treeSizeVal : Val → ℕ
  | .arr [.int 3, v₁, v₂] => 1 + treeSizeVal v₁ + treeSizeVal v₂
  | _ => 1
termination_by v => v.bitLen
decreasing_by
  all_goals
    simp only [Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private lemma treeSizeVal_descValOf {ι : Type*} (w : ι → ℕ) (D : CircuitDesc ι) :
    treeSizeVal (descValOf w D) = D.treeSize := by
  induction D with
  | gates _ => simp [descValOf, treeSizeVal, CircuitDesc.treeSize]
  | feed _ _ _ _ => simp [descValOf, treeSizeVal, CircuitDesc.treeSize]
  | tele _ _ _ _ _ => simp [descValOf, treeSizeVal, CircuitDesc.treeSize]
  | seq D₁ D₂ ih₁ ih₂ =>
      simp only [descValOf, CircuitDesc.treeSize]
      rw [treeSizeVal, ih₁, ih₂]

private def itemVarVal : Val → ℕ
  | .arr [.int 0, d] => 2 * treeSizeVal d
  | _ => 1

private lemma itemVarVal_remapItemVal {ι : Type*} (w : ι → ℕ) (it : RemapItem ι) :
    itemVarVal (remapItemVal w it) = match it with | .eval D => 2 * D.treeSize | .combine => 1 := by
  cases it with
  | eval D => simp [remapItemVal, itemVarVal, treeSizeVal_descValOf]
  | combine => rfl

private lemma list_sum_itemVarVal {ι : Type*} (w : ι → ℕ) (ws : List (RemapItem ι)) :
    ((ws.map (remapItemVal w)).map itemVarVal).sum = 2 * evalMass ws + combCnt ws := by
  induction ws with
  | nil => simp [evalMass, combCnt]
  | cons it rest ih =>
      cases it <;>
        simp only [List.map_cons, List.sum_cons, itemVarVal_remapItemVal, evalMass, combCnt] at ih ⊢ <;>
        omega

private lemma length_le_evalMass_add_combCnt {ι : Type*} (ws : List (RemapItem ι)) :
    ws.length ≤ evalMass ws + combCnt ws := by
  induction ws with
  | nil => simp [evalMass, combCnt]
  | cons it rest ih =>
      cases it with
      | eval D =>
          have h1 : 1 ≤ D.treeSize := by cases D <;> simp [CircuitDesc.treeSize] <;> omega
          simp only [List.length_cons, evalMass, combCnt, List.map_cons, List.sum_cons] at ih ⊢
          omega
      | combine =>
          simp only [List.length_cons, evalMass, combCnt, List.map_cons, List.sum_cons] at ih ⊢
          omega

private lemma length_le_resMass {ι : Type*} (rs : List (CircuitDesc ι)) :
    rs.length ≤ resMass rs := by
  induction rs with
  | nil => simp [resMass]
  | cons D rest ih =>
      have h1 : 1 ≤ D.treeSize := by cases D <;> simp [CircuitDesc.treeSize] <;> omega
      simp only [List.length_cons, resMass, List.map_cons, List.sum_cons] at ih ⊢
      omega

private lemma workStk_sum_bitLen_le {ι : Type*} (w : ι → ℕ) (ws : List (RemapItem ι)) :
    ((ws.map (remapItemVal w)).map fun x => 1 + x.bitLen).sum ≤
      7 * ws.length + workBits w ws := by
  induction ws with
  | nil => simp [workBits]
  | cons it rest ih =>
      cases it with
      | eval D =>
          have h0b : (Val.int 0).bitLen = 2 := by decide
          simp only [List.map_cons, List.sum_cons, List.length_cons, remapItemVal,
            Val.bitLen_arr, List.map_nil, List.sum_nil, h0b, workBits] at ih ⊢
          omega
      | combine =>
          have h1b : (Val.int 1).bitLen = 3 := by decide
          simp only [List.map_cons, List.sum_cons, List.length_cons, remapItemVal,
            Val.bitLen_arr, List.map_nil, List.sum_nil, h1b, workBits] at ih ⊢
          omega

private lemma resStk_sum_bitLen_le {ι : Type*} (w₁ w₂ : ι → ℕ) {B_w : ℕ}
    (hw : ∀ v, (valOfNat (w₂ v)).bitLen ≤ B_w) (rs : List (CircuitDesc ι)) :
    ((rs.map (descValOf w₂)).map fun x => 1 + x.bitLen).sum ≤
      rs.length + (B_w + 1) * resBits w₁ rs := by
  induction rs with
  | nil => simp [resBits]
  | cons D rest ih =>
      have hre := bitLen_descValOf_reencode_le w₁ w₂ hw D
      simp only [List.map_cons, List.sum_cons, List.length_cons, resBits] at ih ⊢
      nlinarith

private lemma resBits_scale {ι : Type*} (w₁ w₂ : ι → ℕ) {B_w : ℕ}
    (hw : ∀ v, (valOfNat (w₂ v)).bitLen ≤ B_w) (rs : List (CircuitDesc ι)) :
    resBits w₂ rs ≤ (B_w + 1) * resBits w₁ rs := by
  induction rs with
  | nil => simp [resBits]
  | cons D rest ih =>
      have hre := bitLen_descValOf_reencode_le w₁ w₂ hw D
      simp only [resBits, List.map_cons, List.sum_cons] at ih ⊢
      nlinarith

/-- ONE finite deterministic 2-stack `BitWhile` program remapping ANY `CircuitDesc` tree
from `selWireIdx q (k + 1) t` to `outWireIdx q (Round.concWork q) k t ∘ Amp.fSel`.
Input reg `0`: `[q, concWorkC q, k, descValOf (selWireIdx q (k + 1) t) D]`.
Output reg `1`: `descValOf (outWireIdx q (Round.concWork q) k t ∘ Amp.fSel) D`. -/
noncomputable def progRemapDesc : DetProg :=
  .seq
    (seqL [
      .assign 2 (.get (.var 0) (.const 0)),
      .assign 3 (.get (.var 0) (.const 1)),
      .assign 4 (.get (.var 0) (.const 2)),
      .assign 11 (.get (.var 0) (.const 3)),
      .assign 5 (.push .emptyArr (ePair (.const 0) (.var 11))),
      .assign 6 (.const 1),
      .assign 7 .emptyArr,
      .assign 8 (.const 0)
    ])
    (.seq
      (.while (.le (.const 1) (.var 6)) (seqL [
        popStkProg 5 6 9,
        .assign 10 (.get (.var 9) (.const 0)),
        .ite (.eq (.var 10) (.const 1)) (seqL [
          popStkProg 7 8 14,
          popStkProg 7 8 13,
          .assign 15 (eTriple (.const 3) (.var 13) (.var 14)),
          pushStkProg 7 8 15
        ]) (.seq
          (.seq (.assign 11 (.get (.var 9) (.const 1))) (.assign 12 (.get (.var 11) (.const 0))))
          (.ite (.eq (.var 12) (.const 3)) (seqL [
            .assign 15 (.push .emptyArr (.const 1)),
            pushStkProg 5 6 15,
            .assign 14 (ePair (.const 0) (.get (.var 11) (.const 2))),
            pushStkProg 5 6 14,
            .assign 13 (ePair (.const 0) (.get (.var 11) (.const 1))),
            pushStkProg 5 6 13
          ]) (seqL [
            .assign 15 (.push (eTriple (.var 2) (.var 3) (.var 4)) (.var 11)),
            callProg genRemapLeaf.prog 15 15 20,
            pushStkProg 7 8 15
          ])))
      ]))
      (.assign 1 (.get (.var 7) (.const 0))))

private lemma ePair_eval (env : ℕ → Val) (e₁ e₂ : Expr) :
    (evalExpr env (ePair e₁ e₂)).1 = valOfPair (evalExpr env e₁).1 (evalExpr env e₂).1 ∧
    (evalExpr env (ePair e₁ e₂)).2 =
      1 + (evalExpr env e₁).2 + 1 + (evalExpr env e₁).1.bitLen +
        (evalExpr env e₂).2 + (1 + (1 + (evalExpr env e₁).1.bitLen)) + (evalExpr env e₂).1.bitLen := by
  simp [ePair, evalExpr, valOfPair, Val.bitLen_arr]

private lemma eTriple_eval (env : ℕ → Val) (e₁ e₂ e₃ : Expr) :
    (evalExpr env (eTriple e₁ e₂ e₃)).1 =
      valOfTriple (evalExpr env e₁).1 (evalExpr env e₂).1 (evalExpr env e₃).1 ∧
    (evalExpr env (eTriple e₁ e₂ e₃)).2 ≤
      (evalExpr env e₁).2 + (evalExpr env e₂).2 + (evalExpr env e₃).2 +
        3 * (evalExpr env e₁).1.bitLen + 2 * (evalExpr env e₂).1.bitLen +
        (evalExpr env e₃).1.bitLen + 10 := by
  cases h1 : evalExpr env e₁ with
  | mk v₁ c₁ =>
    cases h2 : evalExpr env e₂ with
    | mk v₂ c₂ =>
      cases h3 : evalExpr env e₃ with
      | mk v₃ c₃ =>
        simp only [eTriple, evalExpr, h1, h2, h3, valOfTriple, Val.bitLen_arr,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.nil_append,
          List.cons_append, List.singleton_append, List.map_append, List.sum_append]
        exact ⟨trivial, by omega⟩

private lemma list_ne_nil_snoc {α : Type*} {xs : List α} (h : xs ≠ []) :
    ∃ (init : List α) (last : α), xs = init ++ [last] :=
  ⟨xs.dropLast, xs.getLast h, (List.dropLast_append_getLast h).symm⟩

private lemma list_take_append_two {α : Type*} {xs : List α} (h : 2 ≤ xs.length) :
    ∃ (rest : List α) (a b : α), xs = rest ++ [a, b] := by
  have hne : xs ≠ [] := by intro h0; simp [h0] at h
  obtain ⟨pre, b, rfl⟩ := list_ne_nil_snoc hne
  have hpre : pre ≠ [] := by intro h0; simp [h0] at h
  obtain ⟨rest, a, rfl⟩ := list_ne_nil_snoc hpre
  exact ⟨rest, a, b, by simp⟩

/-- Polynomial specification for `progRemapDesc`: uniformly over all `(q, k, t, D₀)`,
runs in time `polyBd k_remap (q + concWorkC q + k + t + (descValOf w₁ D₀).bitLen)` and
outputs `descValOf (outWireIdx q (Round.concWork q) k t ∘ Amp.fSel) D₀`. -/
private def IsLeafDesc {ι : Type*} : CircuitDesc ι → Prop
  | .seq _ _ => False
  | _ => True

private lemma not_seq_leaf_props {ι : Type*} (w₁ : ι → ℕ) (D : CircuitDesc ι)
    (hSeq : ¬ ∃ D₁ D₂, D = .seq D₁ D₂) :
    IsLeafDesc D ∧
    D.treeSize = 1 ∧
    (valAsList (descValOf w₁ D)).getD 0 (.int 0) ≠ .int 3 ∧
    ((valAsList (descValOf w₁ D)).getD 0 (.int 0)).bitLen ≤ 4 := by
  cases D with
  | gates _ => exact ⟨trivial, rfl, by simp [descValOf, valAsList], by simp [descValOf, valAsList]⟩
  | feed _ _ _ _ => exact ⟨trivial, rfl, by simp [descValOf, valAsList], by simp [descValOf, valAsList]⟩
  | tele _ _ _ _ _ => exact ⟨trivial, rfl, by simp [descValOf, valAsList], by simp [descValOf, valAsList]; decide⟩
  | seq D₁ D₂ => exact False.elim (hSeq ⟨D₁, D₂, rfl⟩)

private lemma remap_cost_bound {S B_d B_w kL : ℕ} (hS4 : 4 ≤ S) (hBdS : B_d ≤ S)
    (hBw : B_w ≤ 6 * (S + 2)) :
    let SrMax := (B_w + 5) * B_d + 2
    let B_body := 50 * SrMax + 60 * B_d + 20 * S + polyBd kL S + 700
    1 + (16 * S + 220) +
      (1 + (2 * B_d * ((2 * B_d + 12) + B_body) + 12) + (2 * SrMax + 10)) ≤
      polyBd (kL + 8) S := by
  intro SrMax B_body
  set U := S + 2
  have hU6 : 6 ≤ U := by dsimp only [U]; omega
  have hU1 : 1 ≤ U := by omega
  have hBdU : B_d ≤ U := by dsimp only [U]; omega
  have hSU : S ≤ U := by dsimp only [U]; omega
  have hU1_2 : 1 ≤ U ^ 2 := Nat.one_le_pow 2 U hU1
  have hU_2 : U ≤ U ^ 2 := Nat.le_self_pow (by decide) U
  have hU2_3 : U ^ 2 ≤ U ^ 3 := Nat.pow_le_pow_right hU1 (by decide)
  have hU1_3 : 1 ≤ U ^ 3 := Nat.one_le_pow 3 U hU1
  have hU_3 : U ≤ U ^ 3 := Nat.le_self_pow (by decide) U
  have h36 : 36 ≤ U ^ 2 := le_trans (by decide : 36 ≤ 6 ^ 2) (Nat.pow_le_pow_left hU6 2)
  have hSrU : SrMax ≤ 8 * U ^ 2 := by
    have h1 : (B_w + 5) * B_d ≤ (7 * U) * U := Nat.mul_le_mul (by omega) hBdU
    have h2 : 7 * U * U = 7 * U ^ 2 := by ring
    dsimp only [SrMax]; omega
  have hL1 : 1 ≤ U ^ kL := Nat.one_le_pow kL U hU1
  have hLeaf_eq : polyBd kL S = U ^ kL := rfl
  have hBodyU : B_body ≤ 600 * U ^ 2 + U ^ kL := by
    dsimp only [B_body]; rw [hLeaf_eq]; omega
  have hIn : (2 * B_d + 12) + B_body ≤ 605 * U ^ 2 + U ^ kL := calc
    (2 * B_d + 12) + B_body ≤ 5 * U ^ 2 + (600 * U ^ 2 + U ^ kL) :=
      Nat.add_le_add (by omega) hBodyU
    _ = 605 * U ^ 2 + U ^ kL := by ring
  have hLoopU : 2 * B_d * ((2 * B_d + 12) + B_body) ≤ 1210 * U ^ 3 + 2 * U * U ^ kL := by
    calc 2 * B_d * ((2 * B_d + 12) + B_body)
        ≤ 2 * U * (605 * U ^ 2 + U ^ kL) := Nat.mul_le_mul (by omega) hIn
      _ = 1210 * U ^ 3 + 2 * U * U ^ kL := by ring
  have hTotU : 1 + (16 * S + 220) +
      (1 + (2 * B_d * ((2 * B_d + 12) + B_body) + 12) + (2 * SrMax + 10)) ≤
      1500 * U ^ 3 * U ^ kL + 2 * U * U ^ kL := by
    have h1 : 1210 * U ^ 3 ≤ 1210 * U ^ 3 * U ^ kL := Nat.le_mul_of_pos_right _ hL1
    have h2 : 16 * S + 220 + 1 + 1 + 12 + 2 * SrMax + 10 ≤ 290 * U ^ 3 * U ^ kL := by
      have ha : 16 * S + 220 + 1 + 1 + 12 + 2 * SrMax + 10 ≤ 290 * U ^ 3 := by omega
      exact le_trans ha (Nat.le_mul_of_pos_right _ hL1)
    have h1500 : 1210 * U ^ 3 * U ^ kL + 290 * U ^ 3 * U ^ kL = 1500 * U ^ 3 * U ^ kL := by ring
    omega
  have h1502 : 1502 ≤ U ^ 5 := le_trans (by decide : 1502 ≤ 6 ^ 5) (Nat.pow_le_pow_left hU6 5)
  calc 1 + (16 * S + 220) +
        (1 + (2 * B_d * ((2 * B_d + 12) + B_body) + 12) + (2 * SrMax + 10))
      ≤ 1500 * U ^ 3 * U ^ kL + 2 * U * U ^ kL := hTotU
    _ ≤ 1500 * U ^ 3 * U ^ kL + 2 * U ^ 3 * U ^ kL := by
        have : 2 * U ≤ 2 * U ^ 3 := by omega
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _
    _ = 1502 * U ^ 3 * U ^ kL := by ring
    _ ≤ U ^ 5 * U ^ 3 * U ^ kL :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1502)
    _ = U ^ (kL + 8) := by rw [← pow_add, ← pow_add]; congr 1; omega
    _ = polyBd (kL + 8) S := rfl

theorem progRemapDesc_spec :
    ∃ k_remap : ℕ,
      ∀ (q k t : ℕ) (D₀ : CircuitDesc (AmpSW (Fin q) (Round.concWork q) k t)),
        let w₁ := selWireIdx q (k + 1) t
        let w₂ := outWireIdx q (Round.concWork q) k t ∘ Amp.fSel
        let inp := Val.arr [valOfNat q, valOfNat (concWorkC q), valOfNat k, descValOf w₁ D₀]
        BitWhile.Runs progRemapDesc inp (descValOf w₂ D₀)
          (polyBd k_remap (q + concWorkC q + k + t + (descValOf w₁ D₀).bitLen)) := by
  let kL := genRemapLeaf.k
  refine ⟨kL + 8, fun q k t D₀ => ?_⟩
  set w := concWorkC q
  have hcw : w = Round.concWork q := concWorkC_eq q
  set w₁ : AmpSW (Fin q) (Round.concWork q) k t → ℕ := selWireIdx q (k + 1) t
  set w₂ : AmpSW (Fin q) (Round.concWork q) k t → ℕ :=
    outWireIdx q (Round.concWork q) k t ∘ Amp.fSel
  set B_d : ℕ := (descValOf w₁ D₀).bitLen
  set S : ℕ := q + w + k + t + B_d
  set U : ℕ := S + 2
  have hBd4 : 4 ≤ B_d := bitLen_descValOf_pos w₁ D₀
  have hTreeBd : D₀.treeSize ≤ B_d := treeSize_le_bitLen_descValOf w₁ D₀
  have hS4 : 4 ≤ S := by dsimp only [S]; omega
  have hU6 : 6 ≤ U := by dsimp only [U]; omega
  have hU1 : 1 ≤ U := by omega
  have hqB : (valOfNat q).bitLen ≤ q + 2 := by
    have : q.size ≤ q := Nat.size_le.mpr Nat.lt_two_pow_self
    simp [bitLen_valOfNat]; omega
  have hwB : (valOfNat w).bitLen ≤ w + 2 := by
    have : w.size ≤ w := Nat.size_le.mpr Nat.lt_two_pow_self
    simp [bitLen_valOfNat]; omega
  have hkB : (valOfNat k).bitLen ≤ k + 2 := by
    have : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
    simp [bitLen_valOfNat]; omega
  set B_w : ℕ := 3 * S + 16
  have hw₂B : ∀ u : AmpSW (Fin q) (Round.concWork q) k t, (valOfNat (w₂ u)).bitLen ≤ B_w := by
    intro u
    have hlt : outWireIdx q (Round.concWork q) k t (Amp.fSel u) <
        q + ampA_sz (Round.concWork q) k + ampT_sz (Round.concWork q) k t :=
      outWireIdx_lt q (Round.concWork q) k t (Amp.fSel u)
    have hsz : (outWireIdx q (Round.concWork q) k t (Amp.fSel u)).size ≤
        outWireIdx q (Round.concWork q) k t (Amp.fSel u) :=
      Nat.size_le.mpr Nat.lt_two_pow_self
    have hbl : (valOfNat (w₂ u)).bitLen =
        (outWireIdx q (Round.concWork q) k t (Amp.fSel u)).size + 2 := bitLen_valOfNat _
    have hlt' : outWireIdx q (Round.concWork q) k t (Amp.fSel u) <
        q + (Round.concWork q + k + 5) + (t + (k + 4) + (Round.concWork q + k + 4)) := hlt
    have hBw' : B_w = 3 * (q + w + k + t + B_d) + 16 := rfl
    have hcw' : Round.concWork q = w := hcw.symm
    rw [hbl, hBw']
    omega
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h0b : (Val.int 0).bitLen = 2 := by decide
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have h2c : ((2 : ℤ).natAbs.size + 2) = 4 := by decide
  have h2b : (Val.int 2).bitLen = 4 := by decide
  have h3c : ((3 : ℤ).natAbs.size + 2) = 4 := by decide
  have h3b : (Val.int 3).bitLen = 4 := by decide
  set SwMax : ℕ := 12 * B_d + 2
  set SrMax : ℕ := (B_w + 5) * B_d + 2
  set B_leaf_cost : ℕ := polyBd kL S
  have hSr_ge_Sw : SwMax ≤ SrMax :=
    Nat.add_le_add_right (Nat.mul_le_mul_right B_d (show 12 ≤ 3 * S + 16 + 5 by omega)) 2
  have hSr1 : (B_w + 1) * B_d ≤ SrMax :=
    le_trans (Nat.mul_le_mul_right B_d (show B_w + 1 ≤ B_w + 5 by omega)) (by dsimp only [SrMax]; omega)
  -- Loop invariant
  set Inv : (ℕ → Val) → Prop := fun env =>
    env 2 = valOfNat q ∧ env 3 = valOfNat w ∧ env 4 = valOfNat k ∧
    ∃ (wLive : List (RemapItem (AmpSW (Fin q) (Round.concWork q) k t)))
      (rLive : List (CircuitDesc (AmpSW (Fin q) (Round.concWork q) k t))),
      applyWork wLive.reverse rLive.reverse = [D₀] ∧
      WorkWF wLive.reverse rLive.length ∧
      evalMass wLive + combCnt wLive + resMass rLive = D₀.treeSize ∧
      workBits w₁ wLive + resBits w₁ rLive + 8 * combCnt wLive = B_d ∧
      StackInv (env 5) wLive.length (wLive.map (remapItemVal w₁)) B_d ∧
      env 6 = .int wLive.length ∧
      StackInv (env 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
      env 8 = .int rLive.length
  set V : (ℕ → Val) → ℕ := fun env =>
    match env 5, env 6 with
    | .arr xs, .int sp => ((xs.take sp.toNat).map itemVarVal).sum
    | _, _ => 0
  have hV_eq : ∀ (env : ℕ → Val) (wLive : List (RemapItem (AmpSW (Fin q) (Round.concWork q) k t))),
      StackInv (env 5) wLive.length (wLive.map (remapItemVal w₁)) B_d →
      env 6 = .int wLive.length →
      V env = 2 * evalMass wLive + combCnt wLive := by
    intro env wLive ⟨xs, h5, _, _, htake, _⟩ h6
    simp only [V, h5, h6, Int.toNat_natCast, htake, list_sum_itemVarVal]
  have hV_le : ∀ env, Inv env → V env ≤ 2 * B_d := by
    intro env ⟨_, _, _, wLive, rLive, _, _, hmass, _, hS5, h6, _, _⟩
    rw [hV_eq env wLive hS5 h6]; omega
  have hSw_le : ∀ (stk : Val) (wLive : List (RemapItem (AmpSW (Fin q) (Round.concWork q) k t))),
      wLive.length ≤ B_d → workBits w₁ wLive ≤ B_d →
      StackInv stk wLive.length (wLive.map (remapItemVal w₁)) B_d → stk.bitLen ≤ SwMax := by
    intro stk wLive hlen hwb hS
    have h1 := hS.bitLen_le
    have h2 := workStk_sum_bitLen_le w₁ wLive
    dsimp only [SwMax]; omega
  have hSr_le : ∀ (stk : Val) (rLive : List (CircuitDesc (AmpSW (Fin q) (Round.concWork q) k t))),
      rLive.length ≤ B_d → resBits w₁ rLive ≤ B_d →
      StackInv stk rLive.length (rLive.map (descValOf w₂)) B_d → stk.bitLen ≤ SrMax := by
    intro stk rLive hlen hrb hS
    have h1 := hS.bitLen_le
    have h2 := resStk_sum_bitLen_le w₁ w₂ hw₂B rLive
    have h3 : (B_w + 1) * resBits w₁ rLive ≤ (B_w + 1) * B_d := Nat.mul_le_mul_left _ hrb
    have h4 : (B_w + 5) * B_d = (B_w + 1) * B_d + 4 * B_d := by ring
    dsimp only [SrMax]; omega
  have hCond : ∀ env sp, env 6 = .int sp →
      (evalExpr env (.le (.const 1) (.var 6))).1.toBool = decide (1 ≤ sp) ∧
      (evalExpr env (.le (.const 1) (.var 6))).2 ≤ 2 * (sp + 2) + 8 := by
    intro env sp h6
    have hsp := bitLen_int_nat_le (n := sp) (M := sp) le_rfl
    simp only [evalExpr, h6, h1c, h1b]
    constructor
    · split_ifs with h
      · have : 1 ≤ sp := by omega
        simp [this]
      · have : ¬ (1 ≤ sp) := by omega
        simp [this]
    · omega
  -- Loop body specification (uniform bound `B_body`)
  set B_body : ℕ := 50 * SrMax + 60 * B_d + 20 * S + B_leaf_cost + 700
  have hBody : DetSpecC
      (seqL [
        popStkProg 5 6 9,
        .assign 10 (.get (.var 9) (.const 0)),
        .ite (.eq (.var 10) (.const 1)) (seqL [
          popStkProg 7 8 14,
          popStkProg 7 8 13,
          .assign 15 (eTriple (.const 3) (.var 13) (.var 14)),
          pushStkProg 7 8 15
        ]) (.seq
          (.seq (.assign 11 (.get (.var 9) (.const 1))) (.assign 12 (.get (.var 11) (.const 0))))
          (.ite (.eq (.var 12) (.const 3)) (seqL [
            .assign 15 (.push .emptyArr (.const 1)),
            pushStkProg 5 6 15,
            .assign 14 (ePair (.const 0) (.get (.var 11) (.const 2))),
            pushStkProg 5 6 14,
            .assign 13 (ePair (.const 0) (.get (.var 11) (.const 1))),
            pushStkProg 5 6 13
          ]) (seqL [
            .assign 15 (.push (eTriple (.var 2) (.var 3) (.var 4)) (.var 11)),
            callProg genRemapLeaf.prog 15 15 20,
            pushStkProg 7 8 15
          ])))
      ])
      (fun env => Inv env ∧ (evalExpr env (.le (.const 1) (.var 6))).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      B_body := by
    intro env ⟨hInv, hct⟩
    rcases hInv with ⟨h2, h3, h4, wLive, rLive, happ, hwf, hmass, hbits, hS5, h6, hS7, h8⟩
    have hwLen_pos : 1 ≤ wLive.length := by
      have hc := (hCond env wLive.length h6).1
      rw [hct] at hc; exact of_decide_eq_true hc.symm
    have hwNe : wLive ≠ [] := by intro h0; simp [h0] at hwLen_pos
    obtain ⟨wRest, topIt, rfl⟩ := list_ne_nil_snoc hwNe
    have hwLen_le : (wRest ++ [topIt]).length ≤ B_d :=
      le_trans (length_le_evalMass_add_combCnt _) (by omega)
    have hrLen_le : rLive.length ≤ B_d := le_trans (length_le_resMass rLive) (by omega)
    have hV0 : V env = 2 * evalMass (wRest ++ [topIt]) + combCnt (wRest ++ [topIt]) :=
      hV_eq env (wRest ++ [topIt]) hS5 h6
    -- Step 1: pop top work item from stack `(5, 6)` into reg `9`
    have hPopW := popStkProg_spec (rStk := 5) (rSp := 6) (rDst := 9)
      (by omega) (by omega) (by omega)
      (wRest.map (remapItemVal w₁)) (remapItemVal w₁ topIt) B_d SwMax
      (fun stk hS => hSw_le stk (wRest ++ [topIt]) hwLen_le (by omega) (by
        simpa [List.map_append] using hS))
    have hPopW_run : DetSpecC (popStkProg 5 6 9)
        (fun e => e = env)
        (fun _ e₁ =>
          e₁ 2 = valOfNat q ∧ e₁ 3 = valOfNat w ∧ e₁ 4 = valOfNat k ∧
          StackInv (e₁ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
          e₁ 6 = .int wRest.length ∧
          StackInv (e₁ 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
          e₁ 8 = .int rLive.length ∧
          e₁ 9 = remapItemVal w₁ topIt)
        (5 * SwMax + 6 * (B_d + 3) + 30) := by
      refine detSpecC_weaken hPopW (fun e he => by
        subst he
        refine ⟨by simpa [List.length_map, List.map_append] using hS5, by simpa using h6⟩)
        (fun e e₁ he ⟨hS5', h6', h9'⟩ hfr => by
          subst he
          have hnm : ∀ r, r ∉ ({5, 6, 9} : Finset ℕ) → e₁ r = e r := fun r hr =>
            hfr r (fun hm => hr (popStkProg_mods 5 6 9 hm))
          refine ⟨by rw [hnm 2 (by decide), h2], by rw [hnm 3 (by decide), h3],
            by rw [hnm 4 (by decide), h4], by simpa [List.length_map] using hS5',
            by simpa [List.length_map] using h6', by rw [hnm 7 (by decide)]; exact hS7,
            by rw [hnm 8 (by decide), h8], h9'⟩)
        (by simp at hwLen_le ⊢; omega)
    -- Step 2: read tag into reg `10`
    have hTopB : (remapItemVal w₁ topIt).bitLen ≤ B_d + 6 := by
      cases topIt with
      | eval D =>
          have hsub : (descValOf w₁ D).bitLen ≤ B_d := by
            simp only [workBits, List.map_append, List.sum_append, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil] at hbits; omega
          simp only [remapItemVal, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, h0b]; omega
      | combine =>
          simp only [remapItemVal, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, h1b]; omega
    -- Run pop + tag + branch via cases on `topIt`
    let sComb : DetProg := seqL [
      popStkProg 7 8 14,
      popStkProg 7 8 13,
      .assign 15 (eTriple (.const 3) (.var 13) (.var 14)),
      pushStkProg 7 8 15
    ]
    let sEval : DetProg := .seq
      (.seq (.assign 11 (.get (.var 9) (.const 1))) (.assign 12 (.get (.var 11) (.const 0))))
      (.ite (.eq (.var 12) (.const 3)) (seqL [
        .assign 15 (.push .emptyArr (.const 1)),
        pushStkProg 5 6 15,
        .assign 14 (ePair (.const 0) (.get (.var 11) (.const 2))),
        pushStkProg 5 6 14,
        .assign 13 (ePair (.const 0) (.get (.var 11) (.const 1))),
        pushStkProg 5 6 13
      ]) (seqL [
        .assign 15 (.push (eTriple (.var 2) (.var 3) (.var 4)) (.var 11)),
        callProg genRemapLeaf.prog 15 15 20,
        pushStkProg 7 8 15
      ]))
    have hAfterPop : DetSpecC
        (.seq (.assign 10 (.get (.var 9) (.const 0)))
          (.ite (.eq (.var 10) (.const 1)) sComb sEval))
        (fun e₁ =>
          e₁ 2 = valOfNat q ∧ e₁ 3 = valOfNat w ∧ e₁ 4 = valOfNat k ∧
          StackInv (e₁ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
          e₁ 6 = .int wRest.length ∧
          StackInv (e₁ 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
          e₁ 8 = .int rLive.length ∧
          e₁ 9 = remapItemVal w₁ topIt)
        (fun _ env' => Inv env' ∧ V env' < V env)
        (40 * SrMax + 50 * B_d + 20 * S + B_leaf_cost + 600) := by
      cases topIt with
      | combine =>
          -- WorkWF guarantees `2 ≤ rLive.length`, so `rLive = rRest ++ [D₁, D₂]`
          have hwf' : 2 ≤ rLive.length ∧ WorkWF wRest.reverse (rLive.length - 1) := by
            simpa [List.reverse_append, WorkWF] using hwf
          obtain ⟨rRest, D₁, D₂, rfl⟩ := list_take_append_two hwf'.1
          have happ' : applyWork wRest.reverse (.seq D₁ D₂ :: rRest.reverse) = [D₀] := by
            simpa [List.reverse_append, applyWork] using happ
          have hD₁b : (descValOf w₁ D₁).bitLen ≤ B_d := by
            simp only [resBits, List.map_append, List.sum_append, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil] at hbits; omega
          have hD₂b : (descValOf w₁ D₂).bitLen ≤ B_d := by
            simp only [resBits, List.map_append, List.sum_append, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil] at hbits; omega
          have hD₁w2 : (descValOf w₂ D₁).bitLen ≤ (B_w + 1) * B_d :=
            le_trans (bitLen_descValOf_reencode_le w₁ w₂ hw₂B D₁) (Nat.mul_le_mul_left _ hD₁b)
          have hD₂w2 : (descValOf w₂ D₂).bitLen ≤ (B_w + 1) * B_d :=
            le_trans (bitLen_descValOf_reencode_le w₁ w₂ hw₂B D₂) (Nat.mul_le_mul_left _ hD₂b)
          have hSeq_w2 : (descValOf w₂ (.seq D₁ D₂)).bitLen ≤ (B_w + 1) * B_d := by
            have hs : (descValOf w₁ (.seq D₁ D₂)).bitLen ≤ B_d := by
              have h1 : (descValOf w₁ (.seq D₁ D₂)).bitLen =
                  8 + (descValOf w₁ D₁).bitLen + (descValOf w₁ D₂).bitLen :=
                bitLen_descValOf_seq w₁ D₁ D₂
              simp only [combCnt, resBits, List.map_append, List.sum_append, List.map_cons,
                List.map_nil, List.sum_cons, List.sum_nil] at hbits
              omega
            exact le_trans (bitLen_descValOf_reencode_le w₁ w₂ hw₂B (.seq D₁ D₂))
              (Nat.mul_le_mul_left _ hs)
          -- Step 2a: reg 10 := 1
          have hTag : DetSpecC (.assign 10 (.get (.var 9) (.const 0)))
              (fun e₁ =>
                e₁ 2 = valOfNat q ∧ e₁ 3 = valOfNat w ∧ e₁ 4 = valOfNat k ∧
                StackInv (e₁ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                e₁ 6 = .int wRest.length ∧
                StackInv (e₁ 7) (rRest ++ [D₁, D₂]).length ((rRest ++ [D₁, D₂]).map (descValOf w₂)) B_d ∧
                e₁ 8 = .int (rRest ++ [D₁, D₂]).length ∧
                e₁ 9 = remapItemVal w₁ .combine)
              (fun _ e₂ =>
                e₂ 2 = valOfNat q ∧ e₂ 3 = valOfNat w ∧ e₂ 4 = valOfNat k ∧
                StackInv (e₂ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                e₂ 6 = .int wRest.length ∧
                StackInv (e₂ 7) (rRest ++ [D₁, D₂]).length ((rRest ++ [D₁, D₂]).map (descValOf w₂)) B_d ∧
                e₂ 8 = .int (rRest ++ [D₁, D₂]).length ∧
                e₂ 10 = .int 1)
              (2 * B_d + 20) := by
            refine detSpecC_weaken (detSpecC_assign 10 (.get (.var 9) (.const 0)) _ (2 * B_d + 20)
              (fun e ⟨_, _, _, _, _, _, _, h9⟩ => by
                simp only [evalExpr, h9, remapItemVal, h0c, h0b, Val.bitLen_arr,
                  List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1b]; omega))
              (fun _ h => h)
              (fun e e₂ ⟨h2', h3', h4', hS5', h6', hS7', h8', h9'⟩ heq _ => by
                subst heq
                refine ⟨by simp [envSet_ne, h2'], by simp [envSet_ne, h3'],
                  by simp [envSet_ne, h4'], by simpa [envSet_ne] using hS5',
                  by simp [envSet_ne, h6'], by simpa [envSet_ne] using hS7',
                  by simp [envSet_ne, h8'], by simp [envSet_self, evalExpr, h9', remapItemVal]⟩)
              le_rfl
          -- Combine true branch: pop D₂ into 14, pop D₁ into 13, build [3, R₁, R₂] into 15, push to rStk
          have hPop2 := popStkProg_spec (rStk := 7) (rSp := 8) (rDst := 14)
            (by omega) (by omega) (by omega)
            ((rRest ++ [D₁]).map (descValOf w₂)) (descValOf w₂ D₂) B_d SrMax
            (fun stk hS => hSr_le stk (rRest ++ [D₁, D₂]) hrLen_le (by omega) (by
              simpa [List.map_append, List.append_assoc] using hS))
          have hPop1 := popStkProg_spec (rStk := 7) (rSp := 8) (rDst := 13)
            (by omega) (by omega) (by omega)
            (rRest.map (descValOf w₂)) (descValOf w₂ D₁) B_d SrMax
            (fun stk hS => hSr_le stk (rRest ++ [D₁]) (by simp at hrLen_le ⊢; omega) (by
              simp only [resBits, List.map_append, List.sum_append, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil] at hbits ⊢; omega) (by
              simpa [List.map_append] using hS))
          have hPushSeq := pushStkProg_spec (rStk := 7) (rSp := 8) (rVal := 15)
            (by omega) (by omega) (by omega)
            (rRest.map (descValOf w₂)) (descValOf w₂ (.seq D₁ D₂)) B_d SrMax
            (fun stk hS => hSr_le stk rRest (by simp at hrLen_le ⊢; omega) (by
              simp only [resBits, List.map_append, List.sum_append, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil] at hbits ⊢; omega) (by
              simpa [List.length_map] using hS))
          have hCombSeq : DetSpecC
              (seqL [popStkProg 7 8 14, popStkProg 7 8 13,
                .assign 15 (eTriple (.const 3) (.var 13) (.var 14)), pushStkProg 7 8 15])
              (fun e =>
                e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                StackInv (e 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                e 6 = .int wRest.length ∧
                StackInv (e 7) (rRest ++ [D₁, D₂]).length ((rRest ++ [D₁, D₂]).map (descValOf w₂)) B_d ∧
                e 8 = .int (rRest ++ [D₁, D₂]).length)
              (fun _ env' => Inv env' ∧ V env' < V env)
              (30 * SrMax + 25 * B_d + 200) := by
            have hs1 : DetSpecC (popStkProg 7 8 14)
                (fun e =>
                  e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                  StackInv (e 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                  e 6 = .int wRest.length ∧
                  StackInv (e 7) (rRest ++ [D₁, D₂]).length ((rRest ++ [D₁, D₂]).map (descValOf w₂)) B_d ∧
                  e 8 = .int (rRest ++ [D₁, D₂]).length)
                (fun _ e₁ =>
                  e₁ 2 = valOfNat q ∧ e₁ 3 = valOfNat w ∧ e₁ 4 = valOfNat k ∧
                  StackInv (e₁ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                  e₁ 6 = .int wRest.length ∧
                  StackInv (e₁ 7) (rRest ++ [D₁]).length ((rRest ++ [D₁]).map (descValOf w₂)) B_d ∧
                  e₁ 8 = .int (rRest ++ [D₁]).length ∧
                  e₁ 14 = descValOf w₂ D₂)
                (5 * SrMax + 6 * (B_d + 3) + 30) :=
              detSpecC_weaken hPop2
                (fun e ⟨_, _, _, _, _, hS7', h8'⟩ => by
                  refine ⟨?_, ?_⟩
                  · simpa [List.length_map, List.map_append, List.append_assoc, List.length_append] using hS7'
                  · simpa [List.length_map, List.length_append, add_assoc] using h8')
                (fun e e₁ ⟨h2', h3', h4', hS5', h6', _, _⟩ ⟨hS7', h8', h14'⟩ hfr => by
                  have hnm : ∀ r, r ∉ ({7, 8, 14} : Finset ℕ) → e₁ r = e r := fun r hr =>
                    hfr r (fun hm => hr (popStkProg_mods 7 8 14 hm))
                  refine ⟨by rw [hnm 2 (by decide), h2'], by rw [hnm 3 (by decide), h3'],
                    by rw [hnm 4 (by decide), h4'], by rw [hnm 5 (by decide)]; exact hS5',
                    by rw [hnm 6 (by decide), h6'],
                    by simpa [List.length_map] using hS7',
                    by simpa [List.length_map] using h8', h14'⟩)
                (by simp at hrLen_le ⊢; omega)
            have hs2 : DetSpecC (popStkProg 7 8 13)
                (fun e₁ =>
                  e₁ 2 = valOfNat q ∧ e₁ 3 = valOfNat w ∧ e₁ 4 = valOfNat k ∧
                  StackInv (e₁ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                  e₁ 6 = .int wRest.length ∧
                  StackInv (e₁ 7) (rRest ++ [D₁]).length ((rRest ++ [D₁]).map (descValOf w₂)) B_d ∧
                  e₁ 8 = .int (rRest ++ [D₁]).length ∧
                  e₁ 14 = descValOf w₂ D₂)
                (fun _ e₂ =>
                  e₂ 2 = valOfNat q ∧ e₂ 3 = valOfNat w ∧ e₂ 4 = valOfNat k ∧
                  StackInv (e₂ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                  e₂ 6 = .int wRest.length ∧
                  StackInv (e₂ 7) rRest.length (rRest.map (descValOf w₂)) B_d ∧
                  e₂ 8 = .int rRest.length ∧
                  e₂ 13 = descValOf w₂ D₁ ∧ e₂ 14 = descValOf w₂ D₂)
                (5 * SrMax + 6 * (B_d + 3) + 30) :=
              detSpecC_weaken hPop1
                (fun e ⟨_, _, _, _, _, hS7', h8', _⟩ => by
                  refine ⟨by simpa [List.length_map, List.map_append] using hS7',
                    by simpa [List.length_map] using h8'⟩)
                (fun e e₂ ⟨h2', h3', h4', hS5', h6', _, _, h14'⟩ ⟨hS7', h8', h13'⟩ hfr => by
                  have hnm : ∀ r, r ∉ ({7, 8, 13} : Finset ℕ) → e₂ r = e r := fun r hr =>
                    hfr r (fun hm => hr (popStkProg_mods 7 8 13 hm))
                  refine ⟨by rw [hnm 2 (by decide), h2'], by rw [hnm 3 (by decide), h3'],
                    by rw [hnm 4 (by decide), h4'], by rw [hnm 5 (by decide)]; exact hS5',
                    by rw [hnm 6 (by decide), h6'],
                    by simpa [List.length_map] using hS7',
                    by simpa [List.length_map] using h8', h13',
                    by rw [hnm 14 (by decide), h14']⟩)
                (by simp at hrLen_le ⊢; omega)
            have hs3 : DetSpecC (.assign 15 (eTriple (.const 3) (.var 13) (.var 14)))
                (fun e₂ =>
                  e₂ 2 = valOfNat q ∧ e₂ 3 = valOfNat w ∧ e₂ 4 = valOfNat k ∧
                  StackInv (e₂ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                  e₂ 6 = .int wRest.length ∧
                  StackInv (e₂ 7) rRest.length (rRest.map (descValOf w₂)) B_d ∧
                  e₂ 8 = .int rRest.length ∧
                  e₂ 13 = descValOf w₂ D₁ ∧ e₂ 14 = descValOf w₂ D₂)
                (fun _ e₃ =>
                  e₃ 2 = valOfNat q ∧ e₃ 3 = valOfNat w ∧ e₃ 4 = valOfNat k ∧
                  StackInv (e₃ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                  e₃ 6 = .int wRest.length ∧
                  StackInv (e₃ 7) rRest.length (rRest.map (descValOf w₂)) B_d ∧
                  e₃ 8 = .int rRest.length ∧
                  e₃ 15 = descValOf w₂ (.seq D₁ D₂))
                (6 * SrMax + 30) :=
              detSpecC_weaken (detSpecC_assign 15 (eTriple (.const 3) (.var 13) (.var 14)) _
                (6 * SrMax + 30) (fun e ⟨_, _, _, _, _, _, _, h13, h14⟩ => by
                  have ht := (eTriple_eval e (.const 3) (.var 13) (.var 14)).2
                  simp only [evalExpr, h13, h14, h3c, h3b] at ht
                  omega))
                (fun _ h => h)
                (fun e e₃ ⟨h2', h3', h4', hS5', h6', hS7', h8', h13', h14'⟩ heq _ => by
                  subst heq
                  have hv := (eTriple_eval e (.const 3) (.var 13) (.var 14)).1
                  simp only [evalExpr, h13', h14', valOfTriple] at hv
                  refine ⟨by simp [envSet_ne, h2'], by simp [envSet_ne, h3'],
                    by simp [envSet_ne, h4'], by simpa [envSet_ne] using hS5',
                    by simp [envSet_ne, h6'], by simpa [envSet_ne] using hS7',
                    by simp [envSet_ne, h8'], by simp [envSet_self, hv, descValOf]⟩)
                le_rfl
            have hs4 : DetSpecC (pushStkProg 7 8 15)
                (fun e₃ =>
                  e₃ 2 = valOfNat q ∧ e₃ 3 = valOfNat w ∧ e₃ 4 = valOfNat k ∧
                  StackInv (e₃ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                  e₃ 6 = .int wRest.length ∧
                  StackInv (e₃ 7) rRest.length (rRest.map (descValOf w₂)) B_d ∧
                  e₃ 8 = .int rRest.length ∧
                  e₃ 15 = descValOf w₂ (.seq D₁ D₂))
                (fun _ env' => Inv env' ∧ V env' < V env)
                (10 * SrMax + 6 * (B_d + 2) + 30) :=
              detSpecC_weaken hPushSeq
                (fun e ⟨_, _, _, _, _, hS7', h8', h15'⟩ =>
                  ⟨by simpa [List.length_map] using hS7', by simpa [List.length_map] using h8', h15'⟩)
                (fun e env' ⟨h2', h3', h4', hS5', h6', _, _, _⟩ ⟨hS7', h8'⟩ hfr => by
                  have hnm : ∀ r, r ∉ ({7, 8} : Finset ℕ) → env' r = e r := fun r hr =>
                    hfr r (fun hm => hr (pushStkProg_mods 7 8 15 hm))
                  have hmax : max B_d (rRest.length + 1) = B_d :=
                    max_eq_left (by simp at hrLen_le; omega)
                  have hS5'' : StackInv (env' 5) wRest.length (wRest.map (remapItemVal w₁)) B_d := by
                    rw [hnm 5 (by decide)]; exact hS5'
                  have h6'' : env' 6 = .int wRest.length := by rw [hnm 6 (by decide), h6']
                  refine ⟨⟨by rw [hnm 2 (by decide), h2'], by rw [hnm 3 (by decide), h3'],
                    by rw [hnm 4 (by decide), h4'], wRest, rRest ++ [.seq D₁ D₂],
                    by simpa [List.reverse_append] using happ',
                    by simpa [List.length_append] using hwf'.2,
                    ?_, ?_, hS5'', h6'',
                    by simpa [List.length_map, List.map_append, hmax] using hS7',
                    by simpa [List.length_map, List.length_append] using h8'⟩, ?_⟩
                  · simp only [evalMass, combCnt, resMass, List.map_append, List.sum_append,
                      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                      CircuitDesc.treeSize] at hmass ⊢; omega
                  · have hsb := bitLen_descValOf_seq w₁ D₁ D₂
                    simp only [workBits, resBits, combCnt, List.map_append, List.sum_append,
                      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hbits ⊢
                    omega
                  · rw [hV_eq env' wRest hS5'' h6'', hV0]
                    simp only [evalMass, combCnt, List.map_append, List.sum_append,
                      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
                    omega)
                    (by simp at hrLen_le ⊢; omega)
            exact detSpecC_weaken
              (detSpecC_seq hs1 (detSpecC_seq hs2 (detSpecC_seq hs3 hs4
                (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
                (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
                (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
              (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
          have hIte : DetSpecC
              (.ite (.eq (.var 10) (.const 1)) sComb sEval)
              (fun e₂ =>
                e₂ 2 = valOfNat q ∧ e₂ 3 = valOfNat w ∧ e₂ 4 = valOfNat k ∧
                StackInv (e₂ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                e₂ 6 = .int wRest.length ∧
                StackInv (e₂ 7) (rRest ++ [D₁, D₂]).length ((rRest ++ [D₁, D₂]).map (descValOf w₂)) B_d ∧
                e₂ 8 = .int (rRest ++ [D₁, D₂]).length ∧
                e₂ 10 = .int 1)
              (fun _ env' => Inv env' ∧ V env' < V env)
              (30 * SrMax + 25 * B_d + 220) :=
            detSpecC_weaken (detSpecC_ite (Cg := 15) (Bt := 30 * SrMax + 25 * B_d + 200) (Bf := 1)
              (fun e hh => by obtain ⟨_, _, _, _, _, _, _, h10⟩ := hh; simp [evalExpr, h10, h1c, h1b])
              (detSpecC_weaken hCombSeq (fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1,
                h.1.2.2.2.2.1, h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1⟩)
                (fun _ _ _ hp _ => hp) le_rfl)
              (fun e hh => by obtain ⟨⟨_, _, _, _, _, _, _, h10⟩, hf⟩ := hh; simp [evalExpr, h10] at hf))
              (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
          exact detSpecC_weaken (detSpecC_seq hTag hIte
            (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
            (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
      | eval D =>
          -- Step 2a: reg 10 := 0
          have hDb : (descValOf w₁ D).bitLen ≤ B_d := by
            simp only [workBits, List.map_append, List.sum_append, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil] at hbits; omega
          have hTag : DetSpecC (.assign 10 (.get (.var 9) (.const 0)))
              (fun e₁ =>
                e₁ 2 = valOfNat q ∧ e₁ 3 = valOfNat w ∧ e₁ 4 = valOfNat k ∧
                StackInv (e₁ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                e₁ 6 = .int wRest.length ∧
                StackInv (e₁ 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                e₁ 8 = .int rLive.length ∧
                e₁ 9 = remapItemVal w₁ (.eval D))
              (fun _ e₂ =>
                e₂ 2 = valOfNat q ∧ e₂ 3 = valOfNat w ∧ e₂ 4 = valOfNat k ∧
                StackInv (e₂ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                e₂ 6 = .int wRest.length ∧
                StackInv (e₂ 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                e₂ 8 = .int rLive.length ∧
                e₂ 9 = remapItemVal w₁ (.eval D) ∧ e₂ 10 = .int 0)
              (2 * B_d + 20) :=
            detSpecC_weaken (detSpecC_assign 10 (.get (.var 9) (.const 0)) _ (2 * B_d + 20)
              (fun e ⟨_, _, _, _, _, _, _, h9⟩ => by
                simp only [evalExpr, h9, remapItemVal, h0c, h0b, Val.bitLen_arr,
                  List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega))
              (fun _ h => h)
              (fun e e₂ ⟨h2', h3', h4', hS5', h6', hS7', h8', h9'⟩ heq _ => by
                subst heq
                refine ⟨by simp [envSet_ne, h2'], by simp [envSet_ne, h3'],
                  by simp [envSet_ne, h4'], by simpa [envSet_ne] using hS5',
                  by simp [envSet_ne, h6'], by simpa [envSet_ne] using hS7',
                  by simp [envSet_ne, h8'], by simp [envSet_ne, h9'],
                  by simp [envSet_self, evalExpr, h9', remapItemVal]⟩)
              le_rfl
          -- Step 2b: reg 11 := descValOf w₁ D, reg 12 := tag(D)
          have hReadD : DetSpecC
              (.seq (.assign 11 (.get (.var 9) (.const 1))) (.assign 12 (.get (.var 11) (.const 0))))
              (fun e₂ =>
                e₂ 2 = valOfNat q ∧ e₂ 3 = valOfNat w ∧ e₂ 4 = valOfNat k ∧
                StackInv (e₂ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                e₂ 6 = .int wRest.length ∧
                StackInv (e₂ 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                e₂ 8 = .int rLive.length ∧
                e₂ 9 = remapItemVal w₁ (.eval D))
              (fun _ e₃ =>
                e₃ 2 = valOfNat q ∧ e₃ 3 = valOfNat w ∧ e₃ 4 = valOfNat k ∧
                StackInv (e₃ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                e₃ 6 = .int wRest.length ∧
                StackInv (e₃ 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                e₃ 8 = .int rLive.length ∧
                e₃ 11 = descValOf w₁ D ∧
                e₃ 12 = (valAsList (descValOf w₁ D)).getD 0 (.int 0))
              (4 * B_d + 30) := by
            have ha1 : DetSpecC (.assign 11 (.get (.var 9) (.const 1)))
                (fun e₂ =>
                  e₂ 2 = valOfNat q ∧ e₂ 3 = valOfNat w ∧ e₂ 4 = valOfNat k ∧
                  StackInv (e₂ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                  e₂ 6 = .int wRest.length ∧
                  StackInv (e₂ 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                  e₂ 8 = .int rLive.length ∧
                  e₂ 9 = remapItemVal w₁ (.eval D))
                (fun _ e =>
                  e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                  StackInv (e 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                  e 6 = .int wRest.length ∧
                  StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                  e 8 = .int rLive.length ∧
                  e 11 = descValOf w₁ D) (2 * B_d + 20) :=
              detSpecC_weaken (detSpecC_assign 11 (.get (.var 9) (.const 1)) _ (2 * B_d + 20)
                (fun e ⟨_, _, _, _, _, _, _, h9⟩ => by
                  simp only [evalExpr, h9, remapItemVal, h0b, h1c, h1b, Val.bitLen_arr,
                    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega))
                (fun _ h => h)
                (fun e e' ⟨h2', h3', h4', hS5', h6', hS7', h8', h9'⟩ heq _ => by
                  subst heq
                  refine ⟨by simp [envSet_ne, h2'], by simp [envSet_ne, h3'],
                    by simp [envSet_ne, h4'], by simpa [envSet_ne] using hS5',
                    by simp [envSet_ne, h6'], by simpa [envSet_ne] using hS7',
                    by simp [envSet_ne, h8'], by simp [envSet_self, evalExpr, h9', remapItemVal]⟩)
                le_rfl
            have ha2 : DetSpecC (.assign 12 (.get (.var 11) (.const 0)))
                (fun e =>
                  e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                  StackInv (e 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                  e 6 = .int wRest.length ∧
                  StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                  e 8 = .int rLive.length ∧
                  e 11 = descValOf w₁ D)
                (fun _ e₃ =>
                  e₃ 2 = valOfNat q ∧ e₃ 3 = valOfNat w ∧ e₃ 4 = valOfNat k ∧
                  StackInv (e₃ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                  e₃ 6 = .int wRest.length ∧
                  StackInv (e₃ 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                  e₃ 8 = .int rLive.length ∧
                  e₃ 11 = descValOf w₁ D ∧
                  e₃ 12 = (valAsList (descValOf w₁ D)).getD 0 (.int 0))
                (2 * B_d + 8) :=
              detSpecC_weaken (detSpecC_assign 12 (.get (.var 11) (.const 0)) _ (2 * B_d + 8)
                (fun e ⟨_, _, _, _, _, _, _, h11⟩ => by
                  have ha := descValOf_isArr w₁ D
                  rw [← ha] at h11
                  have hbl : (Val.arr (valAsList (descValOf w₁ D))).bitLen = (descValOf w₁ D).bitLen :=
                    congrArg Val.bitLen ha
                  simp only [evalExpr, h11, h0c, h0b, hbl]; omega))
                (fun _ h => h)
                (fun e e' ⟨h2', h3', h4', hS5', h6', hS7', h8', h11'⟩ heq _ => by
                  subst heq
                  have ha := descValOf_isArr w₁ D
                  refine ⟨by simp [envSet_ne, h2'], by simp [envSet_ne, h3'],
                    by simp [envSet_ne, h4'], by simpa [envSet_ne] using hS5',
                    by simp [envSet_ne, h6'], by simpa [envSet_ne] using hS7',
                    by simp [envSet_ne, h8'], by simp [envSet_ne, h11'], by
                      rw [envSet_self]; rw [← ha] at h11'; simp [evalExpr, h11']⟩)
                le_rfl
            exact detSpecC_weaken (detSpecC_seq ha1 ha2 (fun _ _ _ hp _ => hp)
              (fun _ _ _ _ _ hp _ _ => hp)) (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
          -- Inner branch: `.seq D₁ D₂` vs leaf
          have hInner : DetSpecC
              (.ite (.eq (.var 12) (.const 3)) (seqL [
                .assign 15 (.push .emptyArr (.const 1)),
                pushStkProg 5 6 15,
                .assign 14 (ePair (.const 0) (.get (.var 11) (.const 2))),
                pushStkProg 5 6 14,
                .assign 13 (ePair (.const 0) (.get (.var 11) (.const 1))),
                pushStkProg 5 6 13
              ]) (seqL [
                .assign 15 (.push (eTriple (.var 2) (.var 3) (.var 4)) (.var 11)),
                callProg genRemapLeaf.prog 15 15 20,
                pushStkProg 7 8 15
              ]))
              (fun e₃ =>
                e₃ 2 = valOfNat q ∧ e₃ 3 = valOfNat w ∧ e₃ 4 = valOfNat k ∧
                StackInv (e₃ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                e₃ 6 = .int wRest.length ∧
                StackInv (e₃ 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                e₃ 8 = .int rLive.length ∧
                e₃ 11 = descValOf w₁ D ∧
                e₃ 12 = (valAsList (descValOf w₁ D)).getD 0 (.int 0))
              (fun _ env' => Inv env' ∧ V env' < V env)
              (30 * SrMax + 40 * B_d + 20 * S + B_leaf_cost + 400) := by
            by_cases hSeq : ∃ D₁ D₂, D = .seq D₁ D₂
            · rcases hSeq with ⟨D₁, D₂, rfl⟩
              have hT₁ : 1 ≤ D₁.treeSize := by cases D₁ <;> simp [CircuitDesc.treeSize] <;> omega
              have hT₂ : 1 ≤ D₂.treeSize := by cases D₂ <;> simp [CircuitDesc.treeSize] <;> omega
              have hwLen3 : wRest.length + 3 ≤ B_d := by
                have h1 := length_le_evalMass_add_combCnt wRest
                simp only [evalMass, combCnt, List.map_append, List.sum_append, List.map_cons,
                  List.map_nil, List.sum_cons, List.sum_nil, CircuitDesc.treeSize] at hmass h1
                omega
              have hSeqB := bitLen_descValOf_seq w₁ D₁ D₂
              have hPushC := pushStkProg_spec (rStk := 5) (rSp := 6) (rVal := 15)
                (by omega) (by omega) (by omega)
                (wRest.map (remapItemVal w₁)) (remapItemVal w₁ RemapItem.combine) B_d SwMax
                (fun stk hS => hSw_le stk wRest (by omega) (by
                  simp only [workBits, List.map_append, List.sum_append, List.map_cons,
                    List.map_nil, List.sum_cons, List.sum_nil] at hbits ⊢; omega)
                  (by simpa [List.length_map] using hS))
              have hPushD₂ := pushStkProg_spec (rStk := 5) (rSp := 6) (rVal := 14)
                (by omega) (by omega) (by omega)
                ((wRest ++ [RemapItem.combine]).map (remapItemVal w₁)) (remapItemVal w₁ (RemapItem.eval D₂)) B_d SwMax
                (fun stk hS => hSw_le stk (wRest ++ [RemapItem.combine]) (by simp; omega) (by
                  simp only [workBits, List.map_append, List.sum_append, List.map_cons,
                    List.map_nil, List.sum_cons, List.sum_nil] at hbits ⊢; omega)
                  (by simpa [List.length_map] using hS))
              have hPushD₁ := pushStkProg_spec (rStk := 5) (rSp := 6) (rVal := 13)
                (by omega) (by omega) (by omega)
                ((wRest ++ [RemapItem.combine, RemapItem.eval D₂]).map (remapItemVal w₁))
                (remapItemVal w₁ (RemapItem.eval D₁)) B_d SwMax
                (fun stk hS => hSw_le stk (wRest ++ [RemapItem.combine, RemapItem.eval D₂]) (by simp; omega) (by
                  simp only [workBits, List.map_append, List.sum_append, List.map_cons,
                    List.map_nil, List.sum_cons, List.sum_nil] at hbits ⊢; omega)
                  (by simpa [List.length_map] using hS))
              have haC : DetSpecC (.assign 15 (.push .emptyArr (.const 1)))
                  (fun e =>
                    e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                    StackInv (e 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                    e 6 = .int wRest.length ∧
                    StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                    e 8 = .int rLive.length ∧
                    e 11 = descValOf w₁ (.seq D₁ D₂))
                  (fun _ e =>
                    e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                    StackInv (e 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                    e 6 = .int wRest.length ∧
                    StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                    e 8 = .int rLive.length ∧
                    e 11 = descValOf w₁ (.seq D₁ D₂) ∧ e 15 = remapItemVal w₁ RemapItem.combine)
                  20 :=
                detSpecC_weaken (detSpecC_assign 15 (.push .emptyArr (.const 1)) _ 20
                  (fun _ _ => by simp [evalExpr, h1c, h1b]))
                  (fun _ h => h)
                  (fun e e' ⟨h2', h3', h4', hS5', h6', hS7', h8', h11'⟩ heq _ => by
                    subst heq
                    refine ⟨by simp [envSet_ne, h2'], by simp [envSet_ne, h3'],
                      by simp [envSet_ne, h4'], by simpa [envSet_ne] using hS5',
                      by simp [envSet_ne, h6'], by simpa [envSet_ne] using hS7',
                      by simp [envSet_ne, h8'], by simp [envSet_ne, h11'],
                      by simp [envSet_self, evalExpr, remapItemVal]⟩)
                  le_rfl
              have hpC : DetSpecC (pushStkProg 5 6 15)
                  (fun e =>
                    e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                    StackInv (e 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                    e 6 = .int wRest.length ∧
                    StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                    e 8 = .int rLive.length ∧
                    e 11 = descValOf w₁ (.seq D₁ D₂) ∧ e 15 = remapItemVal w₁ RemapItem.combine)
                  (fun _ e =>
                    e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                    StackInv (e 5) (wRest ++ [RemapItem.combine]).length ((wRest ++ [RemapItem.combine]).map (remapItemVal w₁)) B_d ∧
                    e 6 = .int (wRest ++ [RemapItem.combine]).length ∧
                    StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                    e 8 = .int rLive.length ∧
                    e 11 = descValOf w₁ (.seq D₁ D₂))
                  (6 * SwMax + 6 * (B_d + 2) + 60) :=
                detSpecC_weaken hPushC
                  (fun e ⟨_, _, _, hS5', h6', _, _, _, h15'⟩ =>
                    ⟨by simpa [List.length_map] using hS5', by simpa [List.length_map] using h6', h15'⟩)
                  (fun e e' ⟨h2', h3', h4', _, _, hS7', h8', h11', _⟩ ⟨hS5', h6'⟩ hfr => by
                    have hnm : ∀ r, r ∉ ({5, 6} : Finset ℕ) → e' r = e r := fun r hr =>
                      hfr r (fun hm => hr (pushStkProg_mods 5 6 15 hm))
                    have hmax : max B_d (wRest.length + 1) = B_d := max_eq_left (by omega)
                    refine ⟨by rw [hnm 2 (by decide), h2'], by rw [hnm 3 (by decide), h3'],
                      by rw [hnm 4 (by decide), h4'],
                      by simpa [List.length_map, List.map_append, hmax] using hS5',
                      by simpa [List.length_map, List.length_append] using h6',
                      by rw [hnm 7 (by decide)]; exact hS7',
                      by rw [hnm 8 (by decide), h8'],
                      by rw [hnm 11 (by decide), h11']⟩)
                  (by
                    have hc : (remapItemVal w₁ RemapItem.combine).bitLen = 5 := by
                      simp [remapItemVal, Val.bitLen_arr, h1b]
                    simp [hc]; omega)
              have ha2 : DetSpecC (.assign 14 (ePair (.const 0) (.get (.var 11) (.const 2))))
                  (fun e =>
                    e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                    StackInv (e 5) (wRest ++ [RemapItem.combine]).length ((wRest ++ [RemapItem.combine]).map (remapItemVal w₁)) B_d ∧
                    e 6 = .int (wRest ++ [RemapItem.combine]).length ∧
                    StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                    e 8 = .int rLive.length ∧
                    e 11 = descValOf w₁ (.seq D₁ D₂))
                  (fun _ e =>
                    e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                    StackInv (e 5) (wRest ++ [RemapItem.combine]).length ((wRest ++ [RemapItem.combine]).map (remapItemVal w₁)) B_d ∧
                    e 6 = .int (wRest ++ [RemapItem.combine]).length ∧
                    StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                    e 8 = .int rLive.length ∧
                    e 11 = descValOf w₁ (.seq D₁ D₂) ∧ e 14 = remapItemVal w₁ (RemapItem.eval D₂))
                  (4 * B_d + 30) :=
                detSpecC_weaken (detSpecC_assign 14 (ePair (.const 0) (.get (.var 11) (.const 2))) _
                  (4 * B_d + 30) (fun e ⟨_, _, _, _, _, _, _, h11⟩ => by
                    rw [(ePair_eval e (.const 0) (.get (.var 11) (.const 2))).2]
                    have h2t : (2 : ℤ).toNat = 2 := rfl
                    simp only [evalExpr, h11, descValOf, h0c, h0b, h2c, h2b, h2t,
                      List.getD_cons_succ, List.getD_cons_zero]
                    have hbl : (Val.arr [.int 3, descValOf w₁ D₁, descValOf w₁ D₂]).bitLen =
                        (descValOf w₁ (.seq D₁ D₂)).bitLen := rfl
                    rw [hbl]; omega))
                  (fun _ h => h)
                  (fun e e' ⟨h2', h3', h4', hS5', h6', hS7', h8', h11'⟩ heq _ => by
                    subst heq
                    have hv := (ePair_eval e (.const 0) (.get (.var 11) (.const 2))).1
                    simp only [evalExpr, h11', descValOf, valOfPair, List.getD_cons_succ,
                      List.getD_cons_zero] at hv
                    refine ⟨by simp [envSet_ne, h2'], by simp [envSet_ne, h3'],
                      by simp [envSet_ne, h4'], by simpa [envSet_ne] using hS5',
                      by simp [envSet_ne, h6'], by simpa [envSet_ne] using hS7',
                      by simp [envSet_ne, h8'], by simp [envSet_ne, h11'],
                      by simp [envSet_self, hv, remapItemVal]⟩)
                  le_rfl
              have hp2 : DetSpecC (pushStkProg 5 6 14)
                  (fun e =>
                    e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                    StackInv (e 5) (wRest ++ [RemapItem.combine]).length ((wRest ++ [RemapItem.combine]).map (remapItemVal w₁)) B_d ∧
                    e 6 = .int (wRest ++ [RemapItem.combine]).length ∧
                    StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                    e 8 = .int rLive.length ∧
                    e 11 = descValOf w₁ (.seq D₁ D₂) ∧ e 14 = remapItemVal w₁ (RemapItem.eval D₂))
                  (fun _ e =>
                    e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                    StackInv (e 5) (wRest ++ [RemapItem.combine, RemapItem.eval D₂]).length
                      ((wRest ++ [RemapItem.combine, RemapItem.eval D₂]).map (remapItemVal w₁)) B_d ∧
                    e 6 = .int (wRest ++ [RemapItem.combine, RemapItem.eval D₂]).length ∧
                    StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                    e 8 = .int rLive.length ∧
                    e 11 = descValOf w₁ (.seq D₁ D₂))
                  (6 * SwMax + 4 * (B_d + 6) + 6 * (B_d + 2) + 30) :=
                detSpecC_weaken hPushD₂
                  (fun e ⟨_, _, _, hS5', h6', _, _, _, h14'⟩ =>
                    ⟨by simpa [List.length_map] using hS5', by simpa [List.length_map] using h6', h14'⟩)
                  (fun e e' ⟨h2', h3', h4', _, _, hS7', h8', h11', _⟩ ⟨hS5', h6'⟩ hfr => by
                    have hnm : ∀ r, r ∉ ({5, 6} : Finset ℕ) → e' r = e r := fun r hr =>
                      hfr r (fun hm => hr (pushStkProg_mods 5 6 14 hm))
                    have hmax : max B_d (wRest.length + 2) = B_d :=
                      max_eq_left (by simp at hwLen_le; omega)
                    have hS5'' : StackInv (e' 5) (wRest ++ [RemapItem.combine, RemapItem.eval D₂]).length
                        ((wRest ++ [RemapItem.combine, RemapItem.eval D₂]).map (remapItemVal w₁)) B_d := by
                      simpa [List.length_map, List.length_append, List.map_append,
                        List.append_assoc, hmax, add_assoc] using hS5'
                    refine ⟨by rw [hnm 2 (by decide), h2'], by rw [hnm 3 (by decide), h3'],
                      by rw [hnm 4 (by decide), h4'],
                      hS5'',
                      by simpa [List.length_map, List.length_append, add_assoc] using h6',
                      by rw [hnm 7 (by decide)]; exact hS7',
                      by rw [hnm 8 (by decide), h8'],
                      by rw [hnm 11 (by decide), h11']⟩)
                  (by
                    have hD2b : (remapItemVal w₁ (RemapItem.eval D₂)).bitLen ≤ B_d + 6 := by
                      simp only [remapItemVal, Val.bitLen_arr, List.map_cons, List.map_nil,
                        List.sum_cons, List.sum_nil, h0b]; omega
                    simp; omega)
              have ha1 : DetSpecC (.assign 13 (ePair (.const 0) (.get (.var 11) (.const 1))))
                  (fun e =>
                    e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                    StackInv (e 5) (wRest ++ [RemapItem.combine, RemapItem.eval D₂]).length
                      ((wRest ++ [RemapItem.combine, RemapItem.eval D₂]).map (remapItemVal w₁)) B_d ∧
                    e 6 = .int (wRest ++ [RemapItem.combine, RemapItem.eval D₂]).length ∧
                    StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                    e 8 = .int rLive.length ∧
                    e 11 = descValOf w₁ (.seq D₁ D₂))
                  (fun _ e =>
                    e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                    StackInv (e 5) (wRest ++ [RemapItem.combine, RemapItem.eval D₂]).length
                      ((wRest ++ [RemapItem.combine, RemapItem.eval D₂]).map (remapItemVal w₁)) B_d ∧
                    e 6 = .int (wRest ++ [RemapItem.combine, RemapItem.eval D₂]).length ∧
                    StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                    e 8 = .int rLive.length ∧
                    e 13 = remapItemVal w₁ (RemapItem.eval D₁))
                  (4 * B_d + 30) :=
                detSpecC_weaken (detSpecC_assign 13 (ePair (.const 0) (.get (.var 11) (.const 1))) _
                  (4 * B_d + 30) (fun e ⟨_, _, _, _, _, _, _, h11⟩ => by
                    rw [(ePair_eval e (.const 0) (.get (.var 11) (.const 1))).2]
                    have h1t : (1 : ℤ).toNat = 1 := rfl
                    simp only [evalExpr, h11, descValOf, h0c, h0b, h1c, h1b, h1t,
                      List.getD_cons_succ, List.getD_cons_zero]
                    have hbl : (Val.arr [.int 3, descValOf w₁ D₁, descValOf w₁ D₂]).bitLen =
                        (descValOf w₁ (.seq D₁ D₂)).bitLen := rfl
                    rw [hbl]; omega))
                  (fun _ h => h)
                  (fun e e' ⟨h2', h3', h4', hS5', h6', hS7', h8', h11'⟩ heq _ => by
                    subst heq
                    have hv := (ePair_eval e (.const 0) (.get (.var 11) (.const 1))).1
                    simp only [evalExpr, h11', descValOf, valOfPair, List.getD_cons_succ,
                      List.getD_cons_zero] at hv
                    refine ⟨by simp [envSet_ne, h2'], by simp [envSet_ne, h3'],
                      by simp [envSet_ne, h4'], by simpa [envSet_ne] using hS5',
                      by simp [envSet_ne, h6'], by simpa [envSet_ne] using hS7',
                      by simp [envSet_ne, h8'], by simp [envSet_self, hv, remapItemVal]⟩)
                  le_rfl
              have hp1 : DetSpecC (pushStkProg 5 6 13)
                  (fun e =>
                    e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                    StackInv (e 5) (wRest ++ [RemapItem.combine, RemapItem.eval D₂]).length
                      ((wRest ++ [RemapItem.combine, RemapItem.eval D₂]).map (remapItemVal w₁)) B_d ∧
                    e 6 = .int (wRest ++ [RemapItem.combine, RemapItem.eval D₂]).length ∧
                    StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                    e 8 = .int rLive.length ∧
                    e 13 = remapItemVal w₁ (RemapItem.eval D₁))
                  (fun _ env' => Inv env' ∧ V env' < V env)
                  (6 * SwMax + 4 * (B_d + 6) + 6 * (B_d + 2) + 30) :=
                detSpecC_weaken hPushD₁
                  (fun e ⟨_, _, _, hS5', h6', _, _, h13'⟩ =>
                    ⟨by simpa [List.length_map] using hS5', by simpa [List.length_map] using h6', h13'⟩)
                  (fun e env' ⟨h2', h3', h4', _, _, hS7', h8', _⟩ ⟨hS5', h6'⟩ hfr => by
                    have hnm : ∀ r, r ∉ ({5, 6} : Finset ℕ) → env' r = e r := fun r hr =>
                      hfr r (fun hm => hr (pushStkProg_mods 5 6 13 hm))
                    have hmax : max B_d (wRest.length + 3) = B_d :=
                      max_eq_left (by simp at hwLen_le; omega)
                    have hS5'' : StackInv (env' 5) (wRest ++ [RemapItem.combine, RemapItem.eval D₂, RemapItem.eval D₁]).length
                        ((wRest ++ [RemapItem.combine, RemapItem.eval D₂, RemapItem.eval D₁]).map (remapItemVal w₁)) B_d := by
                      simpa [List.length_map, List.length_append, List.map_append,
                        List.append_assoc, hmax, add_assoc] using hS5'
                    have h6'' : env' 6 = .int (wRest ++ [RemapItem.combine, RemapItem.eval D₂, RemapItem.eval D₁]).length := by
                      simpa [List.length_map, List.length_append, add_assoc] using h6'
                    refine ⟨⟨by rw [hnm 2 (by decide), h2'], by rw [hnm 3 (by decide), h3'],
                      by rw [hnm 4 (by decide), h4'], wRest ++ [RemapItem.combine, RemapItem.eval D₂, RemapItem.eval D₁], rLive,
                      by simpa [List.reverse_append, applyWork] using happ,
                      by
                        have hwf' : WorkWF wRest.reverse (rLive.length + 1) := by
                          simpa [List.reverse_append, WorkWF] using hwf
                        simpa [List.reverse_append, WorkWF] using hwf',
                      ?_, ?_, hS5'', h6'',
                      by rw [hnm 7 (by decide)]; exact hS7',
                      by rw [hnm 8 (by decide), h8']⟩, ?_⟩
                    · simp only [evalMass, combCnt, List.map_append, List.sum_append,
                        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                        CircuitDesc.treeSize] at hmass ⊢; omega
                    · simp only [workBits, combCnt, List.map_append, List.sum_append,
                        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hbits ⊢
                      omega
                    · rw [hV_eq env' (wRest ++ [RemapItem.combine, RemapItem.eval D₂, RemapItem.eval D₁]) hS5'' h6'', hV0]
                      simp only [evalMass, combCnt, List.map_append, List.sum_append,
                        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                        CircuitDesc.treeSize]
                      omega)
                  (by
                    have hD1b : (remapItemVal w₁ (RemapItem.eval D₁)).bitLen ≤ B_d + 6 := by
                      simp only [remapItemVal, Val.bitLen_arr, List.map_cons, List.map_nil,
                        List.sum_cons, List.sum_nil, h0b]; omega
                    simp; omega)
              have hSplitAll :=
                detSpecC_seq haC (detSpecC_seq hpC (detSpecC_seq ha2 (detSpecC_seq hp2
                  (detSpecC_seq ha1 hp1
                    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
                  (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
                  (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
                  (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
                  (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
              exact detSpecC_weaken (detSpecC_ite (Cg := 20)
                (Bt := 1 + 20 + (1 + (6 * SwMax + 6 * (B_d + 2) + 60) +
                  (1 + (4 * B_d + 30) + (1 + (6 * SwMax + 4 * (B_d + 6) + 6 * (B_d + 2) + 30) +
                    (1 + (4 * B_d + 30) + (6 * SwMax + 4 * (B_d + 6) + 6 * (B_d + 2) + 30))))))
                (Bf := 1)
                (fun e hh => by
                  obtain ⟨_, _, _, _, _, _, _, _, h12⟩ := hh
                  have h3s : (3 : ℕ).size = 2 := by decide
                  simp [evalExpr, h12, descValOf, valAsList, h3c, h3b, h3s])
                (detSpecC_weaken hSplitAll
                  (fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1,
                    h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2.1⟩)
                  (fun _ _ _ hp _ => hp) le_rfl)
                (fun e hh => by
                  obtain ⟨⟨_, _, _, _, _, _, _, _, h12⟩, hf⟩ := hh
                  simp [evalExpr, h12, descValOf, valAsList] at hf))
                (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
            · obtain ⟨hLeaf, hTleaf, hTagNe3, hTagB⟩ := not_seq_leaf_props w₁ D hSeq
              let leafArg : RemapLeafArg := ⟨q, k, t, D, by cases D <;> exact hLeaf⟩
              have hSizeLeaf : remapLeafCtx.size leafArg ≤ S := by
                change q + w + k + (descValOf w₁ D).bitLen ≤ q + w + k + t + B_d; omega
              have hLeafSpec := genRemapLeaf.spec leafArg
              have hLeafInpB : (remapLeafCtx.input leafArg).bitLen ≤ q + w + k + B_d + 12 := by
                change (Val.arr [valOfNat q, valOfNat w, valOfNat k, descValOf w₁ D]).bitLen ≤
                  q + w + k + B_d + 12
                simp only [Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
                  List.sum_nil, add_zero]
                omega
              have hLeafOutB : (descValOf w₂ leafArg.D).bitLen ≤ (B_w + 1) * B_d :=
                le_trans (bitLen_descValOf_reencode_le w₁ w₂ hw₂B leafArg.D)
                  (Nat.mul_le_mul_left _ hDb)
              have hLeafCost : polyBd kL (remapLeafCtx.size leafArg) ≤ B_leaf_cost :=
                polyBd_mono_right hSizeLeaf
              have hLeafBuild : DetSpecC
                  (.assign 15 (.push (eTriple (.var 2) (.var 3) (.var 4)) (.var 11)))
                  (fun e =>
                    e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                    StackInv (e 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                    e 6 = .int wRest.length ∧
                    StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                    e 8 = .int rLive.length ∧
                    e 11 = descValOf w₁ leafArg.D)
                  (fun _ e =>
                    e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                    StackInv (e 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                    e 6 = .int wRest.length ∧
                    StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                    e 8 = .int rLive.length ∧
                    e 15 = remapLeafCtx.input leafArg)
                  (6 * S + 40) :=
                detSpecC_weaken (detSpecC_assign 15
                  (.push (eTriple (.var 2) (.var 3) (.var 4)) (.var 11)) _ (6 * S + 40)
                  (fun e ⟨h2', h3', h4', _, _, _, _, h11'⟩ => by
                    have htv := (eTriple_eval e (.var 2) (.var 3) (.var 4)).1
                    have htc := (eTriple_eval e (.var 2) (.var 3) (.var 4)).2
                    have htb : (valOfTriple (valOfNat q) (valOfNat w) (valOfNat k)).bitLen ≤
                        q + w + k + 10 := by
                      simp only [bitLen_valOfTriple]; omega
                    simp only [evalExpr, h2', h3', h4'] at htv htc
                    change (evalExpr e (eTriple (.var 2) (.var 3) (.var 4))).2 +
                      (evalExpr e (.var 11)).2 +
                      (evalExpr e (eTriple (.var 2) (.var 3) (.var 4))).1.bitLen +
                      (evalExpr e (.var 11)).1.bitLen ≤ 6 * S + 40
                    rw [htv]; simp only [evalExpr, h11']
                    change (evalExpr e (eTriple (.var 2) (.var 3) (.var 4))).2 +
                      (descValOf w₁ D).bitLen +
                      (valOfTriple (valOfNat q) (valOfNat w) (valOfNat k)).bitLen +
                      (descValOf w₁ D).bitLen ≤ 6 * (q + w + k + t + B_d) + 40
                    omega))
                  (fun _ h => h)
                  (fun e e' ⟨h2', h3', h4', hS5', h6', hS7', h8', h11'⟩ heq _ => by
                    subst heq
                    have ht := (eTriple_eval e (.var 2) (.var 3) (.var 4)).1
                    simp only [evalExpr, h2', h3', h4', valOfTriple] at ht
                    refine ⟨by simp [envSet_ne, h2'], by simp [envSet_ne, h3'],
                      by simp [envSet_ne, h4'], by simpa [envSet_ne] using hS5',
                      by simp [envSet_ne, h6'], by simpa [envSet_ne] using hS7',
                      by simp [envSet_ne, h8'], by
                        rw [envSet_self]; simp only [evalExpr, ht, h11']; rfl⟩)
                  le_rfl
              have hLeafCall : DetSpecC (callProg genRemapLeaf.prog 15 15 20)
                  (fun e =>
                    e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                    StackInv (e 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                    e 6 = .int wRest.length ∧
                    StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                    e 8 = .int rLive.length ∧
                    e 15 = remapLeafCtx.input leafArg)
                  (fun _ e =>
                    e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                    StackInv (e 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                    e 6 = .int wRest.length ∧
                    StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                    e 8 = .int rLive.length ∧
                    e 15 = descValOf w₂ leafArg.D)
                  (2 + (q + w + k + B_d + 12) + B_leaf_cost + SrMax) :=
                detSpecC_weaken
                  (callProg_frame hLeafSpec 15 15 20
                    (fun e =>
                      e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                      StackInv (e 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                      e 6 = .int wRest.length ∧
                      StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                      e 8 = .int rLive.length)
                    (fun e e' hfr ⟨h2', h3', h4', hS5', h6', hS7', h8'⟩ =>
                      ⟨by rw [hfr 2 (by omega) (by omega), h2'],
                       by rw [hfr 3 (by omega) (by omega), h3'],
                       by rw [hfr 4 (by omega) (by omega), h4'],
                       by rw [hfr 5 (by omega) (by omega)]; exact hS5',
                       by rw [hfr 6 (by omega) (by omega), h6'],
                       by rw [hfr 7 (by omega) (by omega)]; exact hS7',
                       by rw [hfr 8 (by omega) (by omega), h8']⟩))
                  (fun _ h => ⟨h.2.2.2.2.2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
                    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
                  (fun _ _ _ ⟨h15, h2', h3', h4', hS5', h6', hS7', h8'⟩ _ =>
                    ⟨h2', h3', h4', hS5', h6', hS7', h8', h15⟩)
                  (by
                    have hLC : polyBd genRemapLeaf.k (remapLeafCtx.size leafArg) ≤ B_leaf_cost := hLeafCost
                    have hLO : (descValOf (outWireIdx leafArg.q (Round.concWork leafArg.q) leafArg.k leafArg.t ∘ Amp.fSel) leafArg.D).bitLen ≤ SrMax :=
                      le_trans hLeafOutB hSr1
                    omega)
              have hPushR := pushStkProg_spec (rStk := 7) (rSp := 8) (rVal := 15)
                (by omega) (by omega) (by omega)
                (rLive.map (descValOf w₂)) (descValOf w₂ leafArg.D) B_d SrMax
                (fun stk hS => hSr_le stk rLive hrLen_le (by omega)
                  (by simpa [List.length_map] using hS))
              have hLeafPush : DetSpecC (pushStkProg 7 8 15)
                  (fun e =>
                    e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
                    StackInv (e 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                    e 6 = .int wRest.length ∧
                    StackInv (e 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                    e 8 = .int rLive.length ∧
                    e 15 = descValOf w₂ leafArg.D)
                  (fun _ env' => Inv env' ∧ V env' < V env)
                  (10 * SrMax + 6 * (B_d + 2) + 30) :=
                detSpecC_weaken hPushR
                  (fun e ⟨_, _, _, _, _, hS7', h8', h15'⟩ =>
                    ⟨by simpa [List.length_map] using hS7', by simpa [List.length_map] using h8', h15'⟩)
                  (fun e env' ⟨h2', h3', h4', hS5', h6', _, _, _⟩ ⟨hS7', h8'⟩ hfr => by
                    have hnm : ∀ r, r ∉ ({7, 8} : Finset ℕ) → env' r = e r := fun r hr =>
                      hfr r (fun hm => hr (pushStkProg_mods 7 8 15 hm))
                    have hTleaf' : leafArg.D.treeSize = 1 := hTleaf
                    have hrLen1 : rLive.length + 1 ≤ B_d := by
                      have h1 := length_le_resMass rLive
                      simp only [evalMass, List.map_append, List.sum_append, List.map_cons,
                        List.map_nil, List.sum_cons, List.sum_nil, hTleaf'] at hmass
                      omega
                    have hmax : max B_d (rLive.length + 1) = B_d := max_eq_left hrLen1
                    have hS5'' : StackInv (env' 5) wRest.length (wRest.map (remapItemVal w₁)) B_d := by
                      rw [hnm 5 (by decide)]; exact hS5'
                    have h6'' : env' 6 = .int wRest.length := by rw [hnm 6 (by decide), h6']
                    refine ⟨⟨by rw [hnm 2 (by decide), h2'], by rw [hnm 3 (by decide), h3'],
                      by rw [hnm 4 (by decide), h4'], wRest, rLive ++ [leafArg.D],
                      by simpa [List.reverse_append, applyWork] using happ,
                      by simpa [List.reverse_append, WorkWF, List.length_append] using hwf,
                      ?_, ?_, hS5'', h6'',
                      by simpa [List.length_map, List.map_append, hmax] using hS7',
                      by simpa [List.length_map, List.length_append] using h8'⟩, ?_⟩
                    · simp only [evalMass, combCnt, resMass, List.map_append, List.sum_append,
                        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hTleaf] at hmass ⊢
                      omega
                    · simp only [workBits, resBits, combCnt, List.map_append, List.sum_append,
                        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hbits ⊢
                      dsimp only [leafArg]
                      omega
                    · rw [hV_eq env' wRest hS5'' h6'', hV0]
                      simp only [evalMass, combCnt, List.map_append, List.sum_append,
                        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hTleaf]
                      omega)
                  (by
                    have hLO : (descValOf w₂ leafArg.D).bitLen ≤ SrMax := le_trans hLeafOutB hSr1
                    have hrLen1 : rLive.length + 1 ≤ B_d := by
                      have h1 := length_le_resMass rLive
                      simp only [evalMass, List.map_append, List.sum_append, List.map_cons,
                        List.map_nil, List.sum_cons, List.sum_nil, hTleaf] at hmass
                      omega
                    have hmax : max B_d (rLive.length + 1) = B_d := max_eq_left hrLen1
                    simp only [List.length_map, hmax]; omega)
              have hLeafAll :=
                detSpecC_seq hLeafBuild (detSpecC_seq hLeafCall hLeafPush
                  (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
                  (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
              exact detSpecC_weaken (detSpecC_ite (Cg := 20)
                (Bt := 1)
                (Bf := 1 + (6 * S + 40) +
                  (1 + (2 + (q + w + k + B_d + 12) + B_leaf_cost + SrMax) +
                    (10 * SrMax + 6 * (B_d + 2) + 30)))
                (fun e hh => by
                  obtain ⟨_, _, _, _, _, _, _, _, h12⟩ := hh
                  simp only [evalExpr, h12, h3c, h3b]; omega)
                (fun e hh => by
                  obtain ⟨⟨_, _, _, _, _, _, _, _, h12⟩, ht⟩ := hh
                  simp only [evalExpr, h12, hTagNe3, ↓reduceIte] at ht; simp at ht)
                (detSpecC_weaken hLeafAll
                  (fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1,
                    h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2.1⟩)
                  (fun _ _ _ hp _ => hp) le_rfl))
                (fun _ h => h) (fun _ _ _ hp _ => hp) (by dsimp only [S]; omega)
          have hEvalSeq := detSpecC_seq hReadD hInner
            (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
          have hIte : DetSpecC (.ite (.eq (.var 10) (.const 1)) sComb sEval)
              (fun e₂ =>
                e₂ 2 = valOfNat q ∧ e₂ 3 = valOfNat w ∧ e₂ 4 = valOfNat k ∧
                StackInv (e₂ 5) wRest.length (wRest.map (remapItemVal w₁)) B_d ∧
                e₂ 6 = .int wRest.length ∧
                StackInv (e₂ 7) rLive.length (rLive.map (descValOf w₂)) B_d ∧
                e₂ 8 = .int rLive.length ∧
                e₂ 9 = remapItemVal w₁ (.eval D) ∧ e₂ 10 = .int 0)
              (fun _ env' => Inv env' ∧ V env' < V env)
              (30 * SrMax + 44 * B_d + 20 * S + B_leaf_cost + 500) :=
            detSpecC_weaken (detSpecC_ite (Cg := 15) (Bt := 1)
              (Bf := 1 + (4 * B_d + 30) + (30 * SrMax + 40 * B_d + 20 * S + B_leaf_cost + 400))
              (fun e hh => by obtain ⟨_, _, _, _, _, _, _, _, h10⟩ := hh; simp [evalExpr, h10, h0b, h1c, h1b])
              (fun e hh => by obtain ⟨⟨_, _, _, _, _, _, _, _, h10⟩, ht⟩ := hh; simp [evalExpr, h10] at ht)
              (detSpecC_weaken hEvalSeq
                (fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1,
                  h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2.1⟩)
                (fun _ _ _ hp _ => hp) le_rfl))
              (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
          exact detSpecC_weaken (detSpecC_seq hTag hIte
            (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
            (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
    have hWholeBody := detSpecC_seq hPopW_run hAfterPop
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
    obtain ⟨steps, hdone, hpost, hfr, hcost⟩ := hWholeBody env rfl
    exact ⟨steps, hdone, hpost, hfr, le_trans hcost (by dsimp only [B_body]; omega)⟩
  -- While loop spec
  have hWhile : DetSpecC (.while (.le (.const 1) (.var 6)) _) Inv
      (fun _ env' => Inv env' ∧ (evalExpr env' (.le (.const 1) (.var 6))).1.toBool = false)
      (2 * B_d * ((2 * B_d + 12) + B_body) + 12) :=
    detSpecC_while _ _ Inv V (2 * B_d) B_body (2 * B_d + 12) 12 hV_le hBody
      (fun env ⟨_, _, _, wLive, _, _, _, hmass, _, _, h6, _, _⟩ _ => by
        have hwLen : wLive.length ≤ B_d :=
          le_trans (length_le_evalMass_add_combCnt _) (by omega)
        have h := (hCond env wLive.length h6).2
        omega)
      (fun env ⟨_, _, _, wLive, _, _, _, _, _, _, h6, _, _⟩ hcf => by
        have hw0 : wLive.length = 0 := by
          have hc := (hCond env wLive.length h6).1
          rw [hcf] at hc
          have hnot : ¬ (1 ≤ wLive.length) := of_decide_eq_false hc.symm
          omega
        have h := (hCond env wLive.length h6).2
        omega)
  -- Setup + while + final read of reg 7[0] into reg 1
  set inp := Val.arr [valOfNat q, valOfNat w, valOfNat k, descValOf w₁ D₀]
  have hInpB : inp.bitLen ≤ S + 12 := by
    simp only [inp, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    dsimp only [S]; omega
  have hSetup : DetSpecC
      (seqL [
        .assign 2 (.get (.var 0) (.const 0)),
        .assign 3 (.get (.var 0) (.const 1)),
        .assign 4 (.get (.var 0) (.const 2)),
        .assign 11 (.get (.var 0) (.const 3)),
        .assign 5 (.push .emptyArr (ePair (.const 0) (.var 11))),
        .assign 6 (.const 1),
        .assign 7 .emptyArr,
        .assign 8 (.const 0)
      ])
      (fun env => env 0 = inp)
      (fun _ env' => Inv env')
      (16 * S + 220) := by
    have hInpArrB : (Val.arr [valOfNat q, valOfNat w, valOfNat k, descValOf w₁ D₀]).bitLen ≤ S + 12 :=
      hInpB
    have s1 : DetSpecC (.assign 2 (.get (.var 0) (.const 0))) (fun e => e 0 = inp)
        (fun _ e => e 0 = inp ∧ e 2 = valOfNat q) (2 * S + 30) :=
      detSpecC_weaken (detSpecC_assign 2 (.get (.var 0) (.const 0)) _ (2 * S + 30)
        (fun e h0 => by simp only [evalExpr, h0, inp, h0c, h0b]; omega))
        (fun _ h => h) (fun e e' h0 heq _ => by
          subst heq; exact ⟨by simp [envSet_ne, h0], by simp [envSet_self, evalExpr, h0, inp]⟩) le_rfl
    have s2 : DetSpecC (.assign 3 (.get (.var 0) (.const 1))) (fun e => e 0 = inp ∧ e 2 = valOfNat q)
        (fun _ e => e 0 = inp ∧ e 2 = valOfNat q ∧ e 3 = valOfNat w) (2 * S + 30) :=
      detSpecC_weaken (detSpecC_assign 3 (.get (.var 0) (.const 1)) _ (2 * S + 30)
        (fun e ⟨h0, _⟩ => by simp only [evalExpr, h0, inp, h1c, h1b]; omega))
        (fun _ h => h) (fun e e' ⟨h0, h2⟩ heq _ => by
          subst heq
          exact ⟨by simp [envSet_ne, h0], by simp [envSet_ne, h2],
            by simp [envSet_self, evalExpr, h0, inp]⟩) le_rfl
    have s3 : DetSpecC (.assign 4 (.get (.var 0) (.const 2)))
        (fun e => e 0 = inp ∧ e 2 = valOfNat q ∧ e 3 = valOfNat w)
        (fun _ e => e 0 = inp ∧ e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k) (2 * S + 40) :=
      detSpecC_weaken (detSpecC_assign 4 (.get (.var 0) (.const 2)) _ (2 * S + 40)
        (fun e ⟨h0, _, _⟩ => by
          have h2t : (2 : ℤ).toNat = 2 := rfl
          simp only [evalExpr, h0, inp, h2c, h2b, h2t, List.getD_cons_succ, List.getD_cons_zero]
          dsimp only [S] at hInpArrB ⊢; omega))
        (fun _ h => h) (fun e e' ⟨h0, h2, h3⟩ heq _ => by
          subst heq
          exact ⟨by simp [envSet_ne, h0], by simp [envSet_ne, h2], by simp [envSet_ne, h3],
            by simp [envSet_self, evalExpr, h0, inp]⟩) le_rfl
    have s4 : DetSpecC (.assign 11 (.get (.var 0) (.const 3)))
        (fun e => e 0 = inp ∧ e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k)
        (fun _ e => e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧ e 11 = descValOf w₁ D₀)
        (2 * S + 40) :=
      detSpecC_weaken (detSpecC_assign 11 (.get (.var 0) (.const 3)) _ (2 * S + 40)
        (fun e ⟨h0, _, _, _⟩ => by
          have h3t : (3 : ℤ).toNat = 3 := rfl
          simp only [evalExpr, h0, inp, h3c, h3b, h3t, List.getD_cons_succ, List.getD_cons_zero]
          dsimp only [S] at hInpArrB ⊢; omega))
        (fun _ h => h) (fun e e' ⟨h0, h2, h3, h4⟩ heq _ => by
          subst heq
          exact ⟨by simp [envSet_ne, h2], by simp [envSet_ne, h3], by simp [envSet_ne, h4],
            by simp [envSet_self, evalExpr, h0, inp]⟩) le_rfl
    have s5 : DetSpecC (.assign 5 (.push .emptyArr (ePair (.const 0) (.var 11))))
        (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧ e 11 = descValOf w₁ D₀)
        (fun _ e => e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
          e 5 = .arr [remapItemVal w₁ (.eval D₀)]) (4 * S + 30) :=
      detSpecC_weaken (detSpecC_assign 5 (.push .emptyArr (ePair (.const 0) (.var 11))) _ (4 * S + 30)
        (fun e ⟨_, _, _, h11⟩ => by
          have hp := ePair_eval e (.const 0) (.var 11)
          simp only [evalExpr, hp.1, h11, h0c, h0b, Val.bitLen_arr, valOfPair,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hp ⊢
          dsimp only [S]; omega))
        (fun _ h => h) (fun e e' ⟨h2, h3, h4, h11⟩ heq _ => by
          subst heq
          have hp := (ePair_eval e (.const 0) (.var 11)).1
          simp only [evalExpr, h11, valOfPair] at hp
          exact ⟨by simp [envSet_ne, h2], by simp [envSet_ne, h3], by simp [envSet_ne, h4],
            by simp [envSet_self, evalExpr, hp, remapItemVal]⟩) le_rfl
    have s6 : DetSpecC (.assign 6 (.const 1))
        (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
          e 5 = .arr [remapItemVal w₁ (.eval D₀)])
        (fun _ e => e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
          e 5 = .arr [remapItemVal w₁ (.eval D₀)] ∧ e 6 = .int 1) 10 :=
      detSpecC_weaken (detSpecC_assign 6 (.const 1) _ 10 (fun _ _ => by simp [evalExpr, h1c]))
        (fun _ h => h) (fun e e' ⟨h2, h3, h4, h5⟩ heq _ => by
          subst heq
          exact ⟨by simp [envSet_ne, h2], by simp [envSet_ne, h3], by simp [envSet_ne, h4],
            by simp [envSet_ne, h5], by simp [envSet_self, evalExpr]⟩) le_rfl
    have s7 : DetSpecC (.assign 7 .emptyArr)
        (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
          e 5 = .arr [remapItemVal w₁ (.eval D₀)] ∧ e 6 = .int 1)
        (fun _ e => e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
          e 5 = .arr [remapItemVal w₁ (.eval D₀)] ∧ e 6 = .int 1 ∧ e 7 = .arr []) 10 :=
      detSpecC_weaken (detSpecC_assign 7 .emptyArr _ 10 (fun _ _ => by simp [evalExpr]))
        (fun _ h => h) (fun e e' ⟨h2, h3, h4, h5, h6⟩ heq _ => by
          subst heq
          exact ⟨by simp [envSet_ne, h2], by simp [envSet_ne, h3], by simp [envSet_ne, h4],
            by simp [envSet_ne, h5], by simp [envSet_ne, h6], by simp [envSet_self, evalExpr]⟩) le_rfl
    have s8 : DetSpecC (.assign 8 (.const 0))
        (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat w ∧ e 4 = valOfNat k ∧
          e 5 = .arr [remapItemVal w₁ (.eval D₀)] ∧ e 6 = .int 1 ∧ e 7 = .arr [])
        (fun _ e => Inv e) 10 :=
      detSpecC_weaken (detSpecC_assign 8 (.const 0) _ 10 (fun _ _ => by simp [evalExpr, h0c]))
        (fun _ h => h) (fun e e' ⟨h2, h3, h4, h5, h6, h7⟩ heq _ => by
          subst heq
          refine ⟨by simp [envSet_ne, h2], by simp [envSet_ne, h3], by simp [envSet_ne, h4],
            [.eval D₀], [], rfl, rfl,
            by simp [evalMass, combCnt, resMass],
            by simp [workBits, resBits, combCnt, B_d],
            ⟨[remapItemVal w₁ (.eval D₀)], by simp [envSet_ne, h5], by simp, by simp; omega, by simp,
              fun j hj1 hj2 => by simp at hj1 hj2; omega⟩,
            by simp [envSet_ne, h6],
            ⟨[], by simp [envSet_ne, h7], by simp, by simp, by simp,
              fun j _ hj2 => by simp at hj2⟩,
            by simp [envSet_self, evalExpr]⟩) le_rfl
    exact detSpecC_weaken
      (detSpecC_seq s1 (detSpecC_seq s2 (detSpecC_seq s3 (detSpecC_seq s4 (detSpecC_seq s5
        (detSpecC_seq s6 (detSpecC_seq s7 s8
          (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
          (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
          (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
          (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
          (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
          (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
          (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
  have hFinal : DetSpecC (.assign 1 (.get (.var 7) (.const 0)))
      (fun env => Inv env ∧ (evalExpr env (.le (.const 1) (.var 6))).1.toBool = false)
      (fun _ env' => env' 1 = descValOf w₂ D₀)
      (2 * SrMax + 10) :=
    detSpecC_weaken (detSpecC_assign 1 (.get (.var 7) (.const 0)) _ (2 * SrMax + 10)
      (fun env ⟨⟨_, _, _, _, rLive, _, _, hmass, hbits, _, _, hS7, _⟩, _⟩ => by
        have hrb := hSr_le (env 7) rLive (le_trans (length_le_resMass rLive) (by omega))
          (by omega) hS7
        rcases hS7 with ⟨xs, h7, _, _, _, _⟩
        rw [h7] at hrb
        simp only [evalExpr, h7, h0c, h0b]; omega))
      (fun _ h => h)
      (fun env env' ⟨⟨_, _, _, wLive, rLive, happ, hwf, _, _, _, h6, hS7, _⟩, hcf⟩ heq _ => by
        have hw0 : wLive = [] := by
          have hc := (hCond env wLive.length h6).1
          rw [hcf] at hc
          have hnot : ¬ (1 ≤ wLive.length) := of_decide_eq_false hc.symm
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hw0
        have hr1 : rLive = [D₀] := by
          have hrev : rLive.reverse = [D₀] := by simpa [applyWork] using happ
          have := congrArg List.reverse hrev
          simpa using this
        subst hr1
        rcases hS7 with ⟨xs, h7, h1le, _, htake, _⟩
        have hxs0 : xs.getD 0 (.int 0) = descValOf w₂ D₀ := by
          cases xs with
          | nil => simp at h1le
          | cons y ys =>
              simp only [List.length_singleton, List.take_succ_cons, List.take_zero, List.map_cons,
                List.map_nil, List.cons.injEq, and_true] at htake
              simp [htake]
        subst heq
        rw [envSet_self]
        simpa [evalExpr, h7, List.getD] using hxs0)
      le_rfl
  have hAll := detSpecC_seq hSetup (detSpecC_seq hWhile hFinal
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp))
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
  -- Bound total deterministic cost by `polyBd (kL + 8) S`.
  have hCostLe : 1 + (16 * S + 220) +
      (1 + (2 * B_d * ((2 * B_d + 12) + B_body) + 12) + (2 * SrMax + 10)) ≤
      polyBd (kL + 8) S :=
    remap_cost_bound hS4 (by dsimp only [S]; omega) (by dsimp only [B_w]; omega)
  exact detSpec_to_runs (detSpecC_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) hCostLe)
    rfl (fun _ hp _ => hp) le_rfl

end TreeRemap

/-! ### Two-coin preparation, reflection gadget, and full `wrapAmpDesc` emitter -/

section FullWrapAmp

/-- Arguments for wrapping a compiled selection `CircuitDesc` into `wrapAmpDesc` on `OutputWire`. -/
structure WrapAmpArg where
  q : ℕ
  hq : 4095 ≤ q
  k : ℕ
  t : ℕ
  D_sel : CircuitDesc (AmpSW (Fin q) (Round.concWork q) k t)

/-- Generator context for `genWrapAmpDesc`. -/
def wrapAmpCtx : GenCtx where
  X := WrapAmpArg
  size x := x.q + concWorkC x.q + 2 ^ x.k + x.t +
    (descValOf (selWireIdx x.q (x.k + 1) x.t) x.D_sel).bitLen
  input x := Val.arr [
    valOfNat x.q,
    valOfNat x.k,
    valOfNat x.t,
    descValOf (selWireIdx x.q (x.k + 1) x.t) x.D_sel
  ]
  ge x := by
    have h4 := bitLen_descValOf_pos (selWireIdx x.q (x.k + 1) x.t) x.D_sel
    have h2k : 1 ≤ 2 ^ x.k := Nat.one_le_two_pow
    omega
  small := by
    refine ⟨2, fun x => ?_⟩
    have h4 := bitLen_descValOf_pos (selWireIdx x.q (x.k + 1) x.t) x.D_sel
    have h2k : 1 ≤ 2 ^ x.k := Nat.one_le_two_pow
    have hq : x.q.size ≤ x.q := Nat.size_le.mpr Nat.lt_two_pow_self
    have hk : x.k.size ≤ x.k := Nat.size_le.mpr Nat.lt_two_pow_self
    have hk2 : x.k < 2 ^ x.k := Nat.lt_two_pow_self
    have ht : x.t.size ≤ x.t := Nat.size_le.mpr Nat.lt_two_pow_self
    have key : ∀ a b : ℕ, 5 ≤ b → a ≤ b + 20 → a ≤ polyBd 2 b := fun a b hb hab => by
      unfold polyBd; nlinarith
    apply key
    · omega
    · simp only [Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        bitLen_valOfNat, add_zero]
      omega

private lemma small_q_wa : Small wrapAmpCtx (fun x => x.q) :=
  Small.mono Small.size (fun x => by have : 1 ≤ 2 ^ x.k := Nat.one_le_two_pow; dsimp [wrapAmpCtx]; omega)

private lemma small_w_wa : Small wrapAmpCtx (fun x => concWorkC x.q) :=
  Small.mono Small.size (fun x => by have : 1 ≤ 2 ^ x.k := Nat.one_le_two_pow; dsimp [wrapAmpCtx]; omega)

private lemma small_twoPowK_wa : Small wrapAmpCtx (fun x => 2 ^ x.k) :=
  Small.mono Small.size (fun x => by have : 1 ≤ 2 ^ x.k := Nat.one_le_two_pow; dsimp [wrapAmpCtx]; omega)

private lemma small_k_wa : Small wrapAmpCtx (fun x => x.k) :=
  Small.mono small_twoPowK_wa (fun x => le_of_lt Nat.lt_two_pow_self)

private lemma small_t_wa : Small wrapAmpCtx (fun x => x.t) :=
  Small.mono Small.size (fun x => by have : 1 ≤ 2 ^ x.k := Nat.one_le_two_pow; dsimp [wrapAmpCtx]; omega)

private def gWA_in : Gen wrapAmpCtx (fun x => Val.arr [
    valOfNat x.q, valOfNat x.k, valOfNat x.t,
    descValOf (selWireIdx x.q (x.k + 1) x.t) x.D_sel]) :=
  Gen.congr Gen.id (fun _ => rfl)

private def gWA_q : Gen wrapAmpCtx (fun x => valOfNat x.q) :=
  Gen.congr (Gen.getArrD gWA_in (Gen.constNat 0)) (fun _ => rfl)

private def gWA_k : Gen wrapAmpCtx (fun x => valOfNat x.k) :=
  Gen.congr (Gen.getArrD gWA_in (Gen.constNat 1)) (fun _ => rfl)

private def gWA_t : Gen wrapAmpCtx (fun x => valOfNat x.t) :=
  Gen.congr (Gen.getArrD gWA_in (Gen.constNat 2)) (fun _ => rfl)

private def gWA_Dsel : Gen wrapAmpCtx (fun x =>
    descValOf (selWireIdx x.q (x.k + 1) x.t) x.D_sel) :=
  Gen.congr (Gen.getArrD gWA_in (Gen.constNat 3)) (fun _ => rfl)

private noncomputable def gWA_w : Gen wrapAmpCtx (fun x => valOfNat (Round.concWork x.q)) :=
  Gen.congr (genConcWorkC gWA_q (fun x => x.hq) small_q_wa)
    (fun x => by rw [concWorkC_eq])

/-- Uniform enable wire `idx < k ↦ Coins.sk idx`, `idx = k ↦ Coins.eT`. -/
private def enableW (k : ℕ) (idx : Fin (k + 1)) : Coins.CW k :=
  if h : idx.1 < k then Coins.sk ⟨idx.1, h⟩ else Coins.eT

private lemma enableW_lt {k : ℕ} {i : ℕ} (hi : i < k) :
    enableW k ⟨i, Nat.lt_succ_of_lt hi⟩ = Coins.sk ⟨i, hi⟩ := by
  simp [enableW, hi]

private lemma enableW_last (k : ℕ) : enableW k ⟨k, Nat.lt_succ_self k⟩ = Coins.eT := by
  simp [enableW]

@[simp] private lemma outWireIdx_fPrep_enableW (q w k t : ℕ) (idx : Fin (k + 1)) :
    outWireIdx q w k t (Amp.fPrep (enableW k idx)) = q + w + k + 5 + t + idx.1 := by
  unfold enableW
  split_ifs with h
  · simp [Amp.fPrep, Coins.sk]
  · have heq : idx.1 = k := by omega
    simp [Amp.fPrep, Coins.eT, heq]

@[simp] private lemma outWireIdx_fPrep_ix (q w k t : ℕ) (i : Fin k) :
    outWireIdx q w k t (Amp.fPrep (Coins.ix i)) = q + w + i.1 := by
  simp [Amp.fPrep, Coins.ix]

@[simp] private lemma outWireIdx_fPrep_z0 (q w k t : ℕ) :
    outWireIdx q w k t (Amp.fPrep Coins.z0) = q + w + k := by
  simp [Amp.fPrep, Coins.z0]

@[simp] private lemma outWireIdx_fPrep_z1 (q w k t : ℕ) :
    outWireIdx q w k t (Amp.fPrep Coins.z1) = q + w + k + 1 := by
  simp [Amp.fPrep, Coins.z1]

@[simp] private lemma outWireIdx_fPrep_eT (q w k t : ℕ) :
    outWireIdx q w k t (Amp.fPrep Coins.eT) = q + w + k + 5 + t + k := by
  simp [Amp.fPrep, Coins.eT]

@[simp] private lemma outWireIdx_fPrep_t0 (q w k t : ℕ) :
    outWireIdx q w k t (Amp.fPrep Coins.t0) = q + w + k + 5 + t + k + 1 := by
  simp [Amp.fPrep, Coins.t0]

@[simp] private lemma outWireIdx_fPrep_b0 (q w k t : ℕ) :
    outWireIdx q w k t (Amp.fPrep Coins.b0) = q + w + k + 5 + t + k + 2 := by
  simp [Amp.fPrep, Coins.b0]

@[simp] private lemma outWireIdx_fPrep_b1 (q w k t : ℕ) :
    outWireIdx q w k t (Amp.fPrep Coins.b1) = q + w + k + 5 + t + k + 3 := by
  simp [Amp.fPrep, Coins.b1]

/-- Deterministic polynomial-time generator for `gateListValOf (outWireIdx ...) ((Coins.prep k).map (Gate.map Amp.fPrep))`. -/
noncomputable def genCoinsPrep : Gen wrapAmpCtx (fun x =>
    gateListValOf (outWireIdx x.q (Round.concWork x.q) x.k x.t)
      ((Coins.prep x.k).map (Gate.map Amp.fPrep))) := by
  let enc (x : wrapAmpCtx.X) : Coins.CW x.k → ℕ :=
    outWireIdx x.q (Round.concWork x.q) x.k x.t ∘ Amp.fPrep
  let mkLeaf {Γ : GenCtx} {toX : Γ.X → wrapAmpCtx.X} {en : ∀ z, Coins.CW (toX z).k}
      (gq : Gen Γ (fun z => valOfNat (toX z).q))
      (gw : Gen Γ (fun z => valOfNat (Round.concWork (toX z).q)))
      (gk : Gen Γ (fun z => valOfNat (toX z).k))
      (gt : Gen Γ (fun z => valOfNat (toX z).t))
      (gEn : Gen Γ (fun z => valOfNat (enc (toX z) (en z)))) :
      Gen Γ (fun z => gateListValOf (enc (toX z)) (Coins.leaf (en z))) :=
    let gQW := Gen.addNat gq gw
    let gZ0 : Gen Γ (fun z => valOfNat (enc (toX z) Coins.z0)) :=
      Gen.congr (Gen.addNat gQW gk) (fun z => by simp [enc])
    let gZ1 : Gen Γ (fun z => valOfNat (enc (toX z) Coins.z1)) :=
      Gen.congr (Gen.addNat gZ0 (Gen.constNat 1)) (fun z => by simp [enc])
    let gET : Gen Γ (fun z => valOfNat (enc (toX z) Coins.eT)) :=
      Gen.congr (Gen.addNat (Gen.addNat (Gen.addNat gZ0 (Gen.constNat 5)) gt) gk)
        (fun z => by simp [enc])
    let gB0 : Gen Γ (fun z => valOfNat (enc (toX z) Coins.b0)) :=
      Gen.congr (Gen.addNat gET (Gen.constNat 2)) (fun z => by simp [enc])
    let gB1 : Gen Γ (fun z => valOfNat (enc (toX z) Coins.b1)) :=
      Gen.congr (Gen.addNat gET (Gen.constNat 3)) (fun z => by simp [enc])
    let gSw0 : Gen Γ (fun z => gateListValOf (enc (toX z)) (Coins.cswap (en z) Coins.z0 Coins.b0)) :=
      Gen.congr (Gen.arr3 (Gen.gateCnot gB0 gZ0) (Gen.gateTof gEn gZ0 gB0) (Gen.gateCnot gB0 gZ0))
        (fun _ => rfl)
    let gSw1 : Gen Γ (fun z => gateListValOf (enc (toX z)) (Coins.cswap (en z) Coins.z1 Coins.b1)) :=
      Gen.congr (Gen.arr3 (Gen.gateCnot gB1 gZ1) (Gen.gateTof gEn gZ1 gB1) (Gen.gateCnot gB1 gZ1))
        (fun _ => rfl)
    let gSws : Gen Γ (fun z => gateListValOf (enc (toX z)) (Coins.cswaps (en z))) :=
      Gen.congr (Gen.appendArr gSw0 gSw1) (fun _ => by simp [Coins.cswaps, gateListValOf, valOfList])
    let gH : Gen Γ (fun z => gateListValOf (enc (toX z)) (Circ.hLayer [Coins.b0, Coins.b1])) :=
      Gen.congr (Gen.arr2 (Gen.gateH gB0) (Gen.gateH gB1)) (fun _ => rfl)
    Gen.congr (Gen.appendArr (Gen.appendArr gSws gH) gSws) (fun _ => by
      simp [Coins.leaf, gateListValOf, valOfList])
  let mkZflip {Γ : GenCtx} {toX : Γ.X → wrapAmpCtx.X}
      {en : ∀ z, Coins.CW (toX z).k} {idx : ∀ z, Fin (toX z).k}
      (gq : Gen Γ (fun z => valOfNat (toX z).q))
      (gw : Gen Γ (fun z => valOfNat (Round.concWork (toX z).q)))
      (gk : Gen Γ (fun z => valOfNat (toX z).k))
      (gt : Gen Γ (fun z => valOfNat (toX z).t))
      (gEn : Gen Γ (fun z => valOfNat (enc (toX z) (en z))))
      (gIx : Gen Γ (fun z => valOfNat (enc (toX z) (Coins.ix (idx z))))) :
      Gen Γ (fun z => gateListValOf (enc (toX z)) (Coins.zflip (en z) (idx z))) :=
    let gQW := Gen.addNat gq gw
    let gZ0 : Gen Γ (fun z => valOfNat (enc (toX z) Coins.z0)) :=
      Gen.congr (Gen.addNat gQW gk) (fun z => by simp [enc])
    let gZ1 : Gen Γ (fun z => valOfNat (enc (toX z) Coins.z1)) :=
      Gen.congr (Gen.addNat gZ0 (Gen.constNat 1)) (fun z => by simp [enc])
    let gET : Gen Γ (fun z => valOfNat (enc (toX z) Coins.eT)) :=
      Gen.congr (Gen.addNat (Gen.addNat (Gen.addNat gZ0 (Gen.constNat 5)) gt) gk)
        (fun z => by simp [enc])
    let gT0 : Gen Γ (fun z => valOfNat (enc (toX z) Coins.t0)) :=
      Gen.congr (Gen.addNat gET (Gen.constNat 1)) (fun z => by simp [enc])
    let gZT : Gen Γ (fun z => gateListValOf (enc (toX z)) Coins.zeroTest) :=
      Gen.congr (Gen.arr5 (Gen.gateX gZ0) (Gen.gateX gZ1) (Gen.gateTof gZ0 gZ1 gT0)
        (Gen.gateX gZ0) (Gen.gateX gZ1)) (fun _ => rfl)
    let gMid : Gen Γ (fun z => gateListValOf (enc (toX z))
        [Gate.toffoli (en z) Coins.t0 (Coins.ix (idx z))]) :=
      Gen.congr (Gen.arr1 (Gen.gateTof gEn gT0 gIx)) (fun _ => rfl)
    Gen.congr (Gen.appendArr (Gen.appendArr gZT gMid) gZT) (fun _ => by
      simp [Coins.zflip, gateListValOf, valOfList])
  let sTree : wrapAmpCtx.X → ℕ → Val := fun x h =>
    if hh : h ≤ x.k then
      valOfFinVec (fun idx : Fin (x.k + 1) =>
        gateListValOf (enc x) (Coins.tree h hh (enableW x.k idx))) _root_.id
    else .int 0
  have hTreeSmall : ∃ kB, ∀ x h, h ≤ x.k → (sTree x h).bitLen ≤ polyBd kB (wrapAmpCtx.size x) := by
    refine ⟨8, fun x h hh => ?_⟩
    set S := wrapAmpCtx.size x
    set U := S + 2
    have hS4 : 4 ≤ S := by
      have h4 := bitLen_descValOf_pos (selWireIdx x.q (x.k + 1) x.t) x.D_sel
      have h2k1 : 1 ≤ 2 ^ x.k := Nat.one_le_two_pow
      dsimp only [S, wrapAmpCtx]; omega
    have hU6 : 6 ≤ U := by dsimp only [U]; omega
    have hcw := concWorkC_eq x.q
    have hBw : ∀ u : Coins.CW x.k, (valOfNat (enc x u)).bitLen ≤ 3 * S + 18 := fun u => by
      have hlt : enc x u < x.q + ampA_sz (Round.concWork x.q) x.k +
          ampT_sz (Round.concWork x.q) x.k x.t :=
        outWireIdx_lt x.q (Round.concWork x.q) x.k x.t (Amp.fPrep u)
      have hsz : (enc x u).size ≤ enc x u := Nat.size_le.mpr Nat.lt_two_pow_self
      have hk2 : x.k < 2 ^ x.k := Nat.lt_two_pow_self
      have h2k1 : 1 ≤ 2 ^ x.k := Nat.one_le_two_pow
      simp only [bitLen_valOfNat, ampA_sz, ampT_sz, ← hcw] at hlt ⊢
      dsimp only [S, wrapAmpCtx]; omega
    have hEntry : ∀ idx : Fin (x.k + 1),
        (gateListValOf (enc x) (Coins.tree h hh (enableW x.k idx))).bitLen ≤
          1 + 38 * 2 ^ x.k * (12 + 3 * (3 * S + 18)) := fun idx => by
      have hlen : (Coins.tree h hh (enableW x.k idx)).length ≤ 38 * 2 ^ x.k := by
        have h1 := Coins.length_tree h hh (enableW x.k idx)
        have h2 : 2 ^ h ≤ 2 ^ x.k := Nat.pow_le_pow_right (by norm_num) hh
        omega
      exact le_trans (bitLen_gateListValOf_le hBw _)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) 1)
    have hvec := bitLen_valOfFinVec_le
      (enc := fun idx : Fin (x.k + 1) =>
        gateListValOf (enc x) (Coins.tree h hh (enableW x.k idx)))
      (f := _root_.id) (B := 1 + 38 * 2 ^ x.k * (12 + 3 * (3 * S + 18))) hEntry
    have h2k : 2 ^ x.k ≤ S := by dsimp only [S, wrapAmpCtx]; omega
    have hk1 : x.k + 1 ≤ S := by have : x.k < 2 ^ x.k := Nat.lt_two_pow_self; omega
    simp only [sTree, dif_pos hh]
    have h1 : 38 * 2 ^ x.k * (12 + 3 * (3 * S + 18)) ≤ 38 * U * (9 * U + 66) :=
      Nat.mul_le_mul (by dsimp only [U]; omega) (by dsimp only [U]; omega)
    have h2 : 1 + (x.k + 1) * (1 + (1 + 38 * 2 ^ x.k * (12 + 3 * (3 * S + 18)))) ≤
        1 + U * (2 + 38 * U * (9 * U + 66)) :=
      Nat.add_le_add_left (Nat.mul_le_mul (by dsimp only [U]; omega) (by omega)) 1
    have h3 : 1 + U * (2 + 38 * U * (9 * U + 66)) ≤ 3000 * U ^ 3 := by nlinarith
    have h3000 : 3000 ≤ U ^ 5 := le_trans (by decide : 3000 ≤ 6 ^ 5) (Nat.pow_le_pow_left hU6 5)
    have h4 : 3000 * U ^ 3 ≤ U ^ 8 :=
      calc 3000 * U ^ 3 ≤ U ^ 5 * U ^ 3 := Nat.mul_le_mul_right _ h3000
        _ = U ^ 8 := by rw [← pow_add]
    exact le_trans hvec (le_trans h2 (le_trans h3 h4))
  have hk1S : Small wrapAmpCtx (fun x => x.k + 1) := Small.add small_k_wa (Small.const 1)
  let initCtx := Gen.finArgCtx wrapAmpCtx (fun x => x.k + 1) hk1S
  let gEnInit : Gen initCtx (fun z => valOfNat (enc z.x (enableW z.x.k ⟨z.i, z.hi⟩))) :=
    Gen.congr
      (Gen.addNat
        (Gen.addNat (Gen.addNat (Gen.addNat (Gen.addNat
          (Gen.liftFin gWA_q) (Gen.liftFin gWA_w)) (Gen.liftFin gWA_k)) (Gen.constNat 5))
          (Gen.liftFin gWA_t))
        Gen.finIdx)
      (fun z => by simp [enc])
  let gInit : Gen wrapAmpCtx (fun x => sTree x 0) :=
    Gen.congr
      (Gen.tabulate (Γ := wrapAmpCtx) (fun x => x.k + 1)
        (fun x idx => gateListValOf (enc x) (Coins.leaf (enableW x.k idx)))
        (Gen.addNat gWA_k (Gen.constNat 1)) hk1S
        (mkLeaf (toX := fun z : initCtx.X => z.x)
          (Gen.liftFin gWA_q) (Gen.liftFin gWA_w) (Gen.liftFin gWA_k) (Gen.liftFin gWA_t) gEnInit))
      (fun x => by
        simp only [sTree, Nat.zero_le, ↓reduceDIte, valOfFinVec, valOfList, List.map_ofFn,
          Coins.tree]; rfl)
  let stCtx := Gen.scanStepCtx wrapAmpCtx (fun x => x.k) sTree small_k_wa hTreeSmall
  have hk1St : Small stCtx (fun z => z.x.k + 1) := by
    rcases hk1S with ⟨c, hc⟩; exact ⟨c, fun z => hc z.x⟩
  let cellCtx := Gen.finArgCtx stCtx (fun z => z.x.k + 1) hk1St
  let gStateVec : Gen stCtx (fun z => valOfFinVec
      (fun idx : Fin (z.x.k + 1) =>
        gateListValOf (enc z.x) (Coins.tree z.i (le_of_lt z.hi) (enableW z.x.k idx))) _root_.id) :=
    Gen.congr Gen.scanState (fun z => by simp [sTree, le_of_lt z.hi])
  let gTIdx : Gen cellCtx (fun u => gateListValOf (enc u.x.x)
      (Coins.tree u.x.i (le_of_lt u.x.hi) (enableW u.x.x.k ⟨u.i, u.hi⟩))) :=
    Gen.getFinVec (Γ := cellCtx) (α := fun u => Fin (u.x.x.k + 1)) (n := fun u => u.x.x.k + 1)
      (enc := fun u idx => gateListValOf (enc u.x.x) (Coins.tree u.x.i (le_of_lt u.x.hi) (enableW u.x.x.k idx)))
      (f := fun _ => _root_.id) (Gen.liftFin gStateVec) Gen.finIdx (fun u => u.hi)
  let gTH : Gen cellCtx (fun u => gateListValOf (enc u.x.x)
      (Coins.tree u.x.i (le_of_lt u.x.hi) (Coins.sk ⟨u.x.i, u.x.hi⟩))) :=
    Gen.congr
      (Gen.getFinVec (Γ := cellCtx) (α := fun u => Fin (u.x.x.k + 1)) (n := fun u => u.x.x.k + 1)
        (enc := fun u idx => gateListValOf (enc u.x.x) (Coins.tree u.x.i (le_of_lt u.x.hi) (enableW u.x.x.k idx)))
        (f := fun _ => _root_.id) (Gen.liftFin gStateVec) (Gen.liftFin Gen.scanIdx)
        (fun u => Nat.lt_succ_of_lt u.x.hi))
      (fun u => by dsimp only [id]; rw [enableW_lt u.x.hi])
  let gQ_c : Gen cellCtx (fun u => valOfNat u.x.x.q) := Gen.liftFin (Gen.liftScan gWA_q)
  let gW_c : Gen cellCtx (fun u => valOfNat (Round.concWork u.x.x.q)) :=
    Gen.liftFin (Gen.liftScan gWA_w)
  let gK_c : Gen cellCtx (fun u => valOfNat u.x.x.k) := Gen.liftFin (Gen.liftScan gWA_k)
  let gT_c : Gen cellCtx (fun u => valOfNat u.x.x.t) := Gen.liftFin (Gen.liftScan gWA_t)
  let gH_c : Gen cellCtx (fun u => valOfNat u.x.i) :=
    Gen.liftFin (Γ := stCtx) (n := fun z => z.x.k + 1) (hn := hk1St)
      (Gen.scanIdx (Γ := wrapAmpCtx) (n := fun x => x.k) (s := sTree)
        (hn := small_k_wa) (hs := hTreeSmall))
  let gEnCell : Gen cellCtx (fun u => valOfNat (enc u.x.x (enableW u.x.x.k ⟨u.i, u.hi⟩))) :=
    Gen.congr
      (Gen.addNat (Gen.addNat (Gen.addNat (Gen.addNat (Gen.addNat gQ_c gW_c) gK_c)
        (Gen.constNat 5)) gT_c) Gen.finIdx)
      (fun u => by simp [enc])
  let gIxH : Gen cellCtx (fun u => valOfNat (enc u.x.x (Coins.ix ⟨u.x.i, u.x.hi⟩))) :=
    Gen.congr (Gen.addNat (Gen.addNat gQ_c gW_c) gH_c) (fun u => by simp [enc])
  let gSkH : Gen cellCtx (fun u => valOfNat (enc u.x.x (Coins.sk ⟨u.x.i, u.x.hi⟩))) :=
    Gen.congr
      (Gen.addNat (Gen.addNat (Gen.addNat (Gen.addNat (Gen.addNat gQ_c gW_c) gK_c)
        (Gen.constNat 5)) gT_c) gH_c)
      (fun u => by simp [enc, Amp.fPrep, Coins.sk])
  let gZf : Gen cellCtx (fun u => gateListValOf (enc u.x.x)
      (Coins.zflip (enableW u.x.x.k ⟨u.i, u.hi⟩) ⟨u.x.i, u.x.hi⟩)) :=
    mkZflip (toX := fun u : cellCtx.X => u.x.x) gQ_c gW_c gK_c gT_c gEnCell gIxH
  let gEnab : Gen cellCtx (fun u => gateListValOf (enc u.x.x)
      [Coins.enab (enableW u.x.x.k ⟨u.i, u.hi⟩) ⟨u.x.i, u.x.hi⟩]) :=
    Gen.congr (Gen.arr1 (Gen.gateTof gEnCell gIxH gSkH)) (fun _ => rfl)
  let gCell : Gen cellCtx (fun u => gateListValOf (enc u.x.x)
      (Coins.tree (u.x.i + 1) u.x.hi (enableW u.x.x.k ⟨u.i, u.hi⟩))) :=
    Gen.congr
      (Gen.appendArr
        (Gen.appendArr
          (Gen.appendArr (Gen.appendArr (Gen.appendArr gTIdx gZf) gEnab) gTH)
          gEnab)
        gZf)
      (fun u => by simp [Coins.tree, gateListValOf, valOfList])
  let gStep : Gen stCtx (fun z => sTree z.x (z.i + 1)) :=
    Gen.congr
      (Gen.tabulate (Γ := stCtx) (fun z => z.x.k + 1)
        (fun z idx => gateListValOf (enc z.x) (Coins.tree (z.i + 1) z.hi (enableW z.x.k idx)))
        (Gen.addNat (Gen.liftScan gWA_k) (Gen.constNat 1)) hk1St gCell)
      (fun z => by
        simp only [sTree, Nat.succ_le_of_lt z.hi, ↓reduceDIte, valOfFinVec, valOfList,
          List.map_ofFn, Function.comp_def, id_eq])
  let gScan : Gen wrapAmpCtx (fun x => valOfFinVec
      (fun idx : Fin (x.k + 1) =>
        gateListValOf (enc x) (Coins.tree x.k le_rfl (enableW x.k idx))) _root_.id) :=
    Gen.congr (Gen.scan (Γ := wrapAmpCtx) (fun x => x.k) sTree gWA_k small_k_wa gInit hTreeSmall gStep)
      (fun x => by simp [sTree])
  let gTreeTop : Gen wrapAmpCtx (fun x => gateListValOf (enc x) (Coins.tree x.k le_rfl Coins.eT)) :=
    Gen.congr
      (Gen.getFinVec (Γ := wrapAmpCtx) (α := fun x => Fin (x.k + 1)) (n := fun x => x.k + 1)
        (enc := fun x idx => gateListValOf (enc x) (Coins.tree x.k le_rfl (enableW x.k idx)))
        (f := fun _ => _root_.id) gScan gWA_k (fun x => Nat.lt_succ_self x.k))
      (fun x => by dsimp only [_root_.id]; rw [enableW_last])
  let gET : Gen wrapAmpCtx (fun x => valOfNat (enc x Coins.eT)) :=
    Gen.congr (Gen.addNat (Gen.addNat (Gen.addNat (Gen.addNat
      (Gen.addNat gWA_q gWA_w) gWA_k) (Gen.constNat 5)) gWA_t) gWA_k)
      (fun x => by simp [enc])
  let gB0 : Gen wrapAmpCtx (fun x => valOfNat (enc x Coins.b0)) :=
    Gen.congr (Gen.addNat gET (Gen.constNat 2)) (fun x => by simp [enc])
  let gB1 : Gen wrapAmpCtx (fun x => valOfNat (enc x Coins.b1)) :=
    Gen.congr (Gen.addNat gET (Gen.constNat 3)) (fun x => by simp [enc])
  let gPre : Gen wrapAmpCtx (fun x => gateListValOf (enc x) ([Gate.x Coins.eT] ++ Coins.bellPrep)) :=
    Gen.congr (Gen.arr3 (Gen.gateX gET) (Gen.gateH gB0) (Gen.gateCnot gB0 gB1)) (fun _ => rfl)
  let gPost : Gen wrapAmpCtx (fun x => gateListValOf (enc x)
      (Coins.bellPrep.reverse ++ [Gate.x Coins.eT])) :=
    Gen.congr (Gen.arr3 (Gen.gateCnot gB0 gB1) (Gen.gateH gB0) (Gen.gateX gET)) (fun _ => rfl)
  exact Gen.congr (Gen.appendArr (Gen.appendArr gPre gTreeTop) gPost) (fun x => by
    rw [gateListValOf_map]
    simp only [Coins.prep, gateListValOf, valOfList, List.map_append, List.append_assoc, enc])

private lemma outWireIdx_restW (q w k t : ℕ) (r : ℕ) (hr : r < w + k + 4) :
    outWireIdx q w k t (.inl ((Amp.restW (D := Fin q) (w := w) (k := k))[r]'(by
      rw [Amp.length_restW]; exact hr))) = q + r := by
  have h1 : r < w ∨ (w ≤ r ∧ r < w + k) ∨ r = w + k ∨ r = w + k + 1 ∨
      r = w + k + 2 ∨ r = w + k + 3 := by omega
  unfold Amp.restW
  rcases h1 with hlt | ⟨hge, hlt⟩ | rfl | rfl | rfl | rfl
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp [outWireIdx_wW]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp [outWireIdx_pW_ix] <;> omega
  · rw [List.getElem_append_right (by simp)]
    simp only [List.length_append, List.length_map, List.length_finRange, Nat.sub_self,
      List.getElem_cons_zero, outWireIdx_pW_c, Fin.val_zero, add_zero]
    omega
  · rw [List.getElem_append_right (by simp)]
    have hsub : w + k + 1 - (w + k) = 1 := by omega
    simp only [List.length_append, List.length_map, List.length_finRange, hsub,
      List.getElem_cons_succ, List.getElem_cons_zero, outWireIdx_pW_c, Fin.val_one]
    omega
  · rw [List.getElem_append_right (by simp)]
    have hsub : w + k + 2 - (w + k) = 2 := by omega
    simp only [List.length_append, List.length_map, List.length_finRange, hsub,
      List.getElem_cons_succ, List.getElem_cons_zero, outWireIdx_mW, Fin.val_zero, add_zero]
    omega
  · rw [List.getElem_append_right (by simp)]
    have hsub : w + k + 3 - (w + k) = 3 := by omega
    simp only [List.length_append, List.length_map, List.length_finRange, hsub,
      List.getElem_cons_succ, List.getElem_cons_zero, outWireIdx_mW, Fin.val_one]
    omega

private lemma ofFn_getElem_map_of_eq {α β : Type*} (l : List α) (f : α → β) (n : ℕ)
    (hn : l.length = n) :
    List.ofFn (fun i : Fin n => f (l[i.1]'(by omega))) = l.map f := by
  apply List.ext_getElem
  · simp [hn]
  · intro j h1 h2
    simp

private lemma andChain_eq_ofFn {ι : Type*} (prev : ι) (ws as : List ι) (h : ws.length = as.length) :
    Circ.andChain prev ws as =
      List.ofFn (fun r : Fin ws.length =>
        Gate.toffoli
          (if hr : r.1 = 0 then prev else as[r.1 - 1]'(by omega))
          (ws[r.1]'r.2) (as[r.1]'(by omega))) := by
  induction ws generalizing prev as with
  | nil => cases as <;> simp [Circ.andChain]
  | cons w ws ih =>
      cases as with
      | nil => simp at h
      | cons a as =>
          have h' : ws.length = as.length := by simpa using h
          rw [Circ.andChain, ih a as h']
          apply List.ext_getElem
          · simp
          · intro j h1 h2
            rcases j with _ | _ | n
            · simp
            · simp
            · simp

/-- Deterministic polynomial-time generator for `gateListValOf (outWireIdx ...) ((ReflGadget.gadget ...).map (Gate.map Amp.fRefl))`. -/
noncomputable def genReflGadget : Gen wrapAmpCtx (fun x =>
    gateListValOf (outWireIdx x.q (Round.concWork x.q) x.k x.t)
      ((ReflGadget.gadget Block.fW Amp.restW Amp.restW_ne_nil).map (Gate.map Amp.fRefl))) := by
  let enc (x : wrapAmpCtx.X) := outWireIdx x.q (Round.concWork x.q) x.k x.t ∘ Amp.fRefl
  let lenR (x : wrapAmpCtx.X) : ℕ := Round.concWork x.q + x.k + 4
  have hLenSmall : Small wrapAmpCtx lenR :=
    Small.mono (Small.add (Small.add small_w_wa small_k_wa) (Small.const 4))
      (fun x => by simp only [lenR, concWorkC_eq]; omega)
  let gLenR : Gen wrapAmpCtx (fun x => valOfNat (lenR x)) :=
    Gen.addNat (Gen.addNat gWA_w gWA_k) (Gen.constNat 4)
  let gFW : Gen wrapAmpCtx (fun x => valOfNat (enc x (.inl Block.fW))) :=
    Gen.congr (Gen.addNat (Gen.addNat (Gen.addNat gWA_q gWA_w) gWA_k) (Gen.constNat 4))
      (fun x => by simp [enc, Amp.fRefl])
  let gAncBase : Gen wrapAmpCtx (fun x =>
      valOfNat (x.q + Round.concWork x.q + x.k + 5 + x.t + x.k + 4)) :=
    Gen.addNat (Gen.addNat (Gen.addNat (Gen.addNat (Gen.addNat (Gen.addNat
      gWA_q gWA_w) gWA_k) (Gen.constNat 5)) gWA_t) gWA_k) (Gen.constNat 4)
  let rCtx := Gen.finArgCtx wrapAmpCtx lenR hLenSmall
  let gRestWire : Gen rCtx (fun z => valOfNat (enc z.x (.inl
      ((Amp.restW (D := Fin z.x.q) (w := Round.concWork z.x.q) (k := z.x.k))[z.i]'(by
        rw [Amp.length_restW]; exact z.hi))))) :=
    Gen.congr (Gen.addNat (Gen.liftFin gWA_q) Gen.finIdx) (fun z => by
      simp only [enc, Function.comp_apply, Amp.fRefl, Sum.elim_inl]
      rw [outWireIdx_restW _ _ _ _ z.i z.hi])
  let gXRest : Gen wrapAmpCtx (fun x => gateListValOf (enc x)
      ((Amp.restW (D := Fin x.q) (w := Round.concWork x.q) (k := x.k)).map (Gate.x ∘ Sum.inl))) :=
    Gen.congr
      (Gen.tabulate (Γ := wrapAmpCtx) lenR
        (fun x r => gateValOf (enc x) (Gate.x (.inl
          ((Amp.restW (D := Fin x.q) (w := Round.concWork x.q) (k := x.k))[r.1]'(by
            rw [Amp.length_restW]; exact r.2)))))
        gLenR hLenSmall (Gen.gateX gRestWire))
      (fun x => by
        simp only [gateListValOf, valOfFinVec, valOfList, List.map_id, List.map_map]
        congr 1
        exact ofFn_getElem_map_of_eq (Amp.restW (D := Fin x.q) (w := Round.concWork x.q) (k := x.k))
          (fun u => gateValOf (enc x) (Gate.x (Sum.inl u))) (lenR x)
          (by simp [Amp.length_restW, lenR]))
  let gPrev : Gen rCtx (fun z => valOfNat (enc z.x
      (if hr : z.i = 0 then .inl Block.fW
       else .inr ⟨z.i - 1, by rw [Amp.length_restW]; have := z.hi; dsimp only [lenR] at this; omega⟩))) :=
    Gen.congr
      (Gen.ite (Gen.eqVal Gen.finIdx (Gen.constNat 0))
        (Gen.liftFin gFW)
        (Gen.subNat (Gen.addNat (Gen.liftFin gAncBase) Gen.finIdx) (Gen.constNat 1)))
      (fun z => by
        have heq0 : (valOfNat z.i = valOfNat 0) ↔ z.i = 0 :=
          ⟨fun h => valOfNat_inj h, congrArg valOfNat⟩
        by_cases h0 : z.i = 0
        · simp [h0]
        · have h0' : ¬ (valOfNat z.i = valOfNat 0) := fun h => h0 (heq0.mp h)
          simp only [h0, h0', decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
            enc, Function.comp_apply, Amp.fRefl, Sum.elim_inr, outWireIdx_reflAnc]
          congr 1; omega)
  let gAnc : Gen rCtx (fun z => valOfNat (enc z.x
      (.inr ⟨z.i, by rw [Amp.length_restW]; exact z.hi⟩))) :=
    Gen.congr (Gen.addNat (Gen.liftFin gAncBase) Gen.finIdx) (fun z => by
      simp [enc, Amp.fRefl])
  let gChain : Gen wrapAmpCtx (fun x => gateListValOf (enc x)
      (Circ.andChain (.inl Block.fW)
        ((Amp.restW (D := Fin x.q) (w := Round.concWork x.q) (k := x.k)).map Sum.inl)
        ((List.finRange (Amp.restW (D := Fin x.q) (w := Round.concWork x.q) (k := x.k)).length).map Sum.inr))) :=
    Gen.congr
      (Gen.tabulate (Γ := wrapAmpCtx) lenR
        (fun x r => gateValOf (enc x) (Gate.toffoli
          (if hr : r.1 = 0 then .inl Block.fW
           else .inr ⟨r.1 - 1, by rw [Amp.length_restW]; have := r.2; dsimp only [lenR] at this; omega⟩)
          (.inl ((Amp.restW (D := Fin x.q) (w := Round.concWork x.q) (k := x.k))[r.1]'(by
            rw [Amp.length_restW]; exact r.2)))
          (.inr ⟨r.1, by rw [Amp.length_restW]; exact r.2⟩)))
        gLenR hLenSmall (Gen.gateTof gPrev gRestWire gAnc))
      (fun x => by
        rw [andChain_eq_ofFn _ _ _ (by simp)]
        simp only [gateListValOf, valOfFinVec, valOfList, List.map_id, List.map_ofFn]
        congr 1
        apply List.ext_getElem
        · simp [Amp.length_restW, lenR]
        · intro j hj₁ hj₂
          simp only [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
          rfl)
  let gFwd : Gen wrapAmpCtx (fun x => gateListValOf (enc x)
      (ReflGadget.fwd Block.fW (Amp.restW (D := Fin x.q) (w := Round.concWork x.q) (k := x.k)))) :=
    Gen.congr (Gen.appendArr (Gen.appendArr (Gen.arr1 (Gen.gateX gFW)) gXRest) gChain) (fun x => by
      simp only [ReflGadget.fwd, gateListValOf, valOfList, List.map_cons, List.map_append,
        List.map_map, List.cons_append, List.nil_append, List.append_assoc])
  let gLastAnc : Gen wrapAmpCtx (fun x => valOfNat (enc x
      (ReflGadget.lastAnc (Amp.restW (D := Fin x.q) (w := Round.concWork x.q) (k := x.k))
        Amp.restW_ne_nil))) :=
    Gen.congr (Gen.addNat gAncBase (Gen.subNat gLenR (Gen.constNat 1))) (fun x => by
      simp only [enc, Function.comp_apply, Amp.fRefl, ReflGadget.lastAnc, Sum.elim_inr,
        outWireIdx_reflAnc, Amp.length_restW, lenR])
  let gZ : Gen wrapAmpCtx (fun x => gateListValOf (enc x)
      [Gate.z (ReflGadget.lastAnc (Amp.restW (D := Fin x.q) (w := Round.concWork x.q) (k := x.k))
        Amp.restW_ne_nil)]) :=
    Gen.congr (Gen.arr1 (Gen.gateZ gLastAnc)) (fun _ => rfl)
  exact Gen.congr (Gen.appendArr (Gen.appendArr gFwd gZ) (Gen.reverseArr gFwd)) (fun x => by
    rw [gateListValOf_map]
    simp only [ReflGadget.gadget, gateListValOf, valOfList, List.map_append, List.map_reverse]
    rfl)

/-- Deterministic polynomial-time generator for the complete `outputVal` of the wrapped
amplification circuit: `[q, ampA_sz (concWork q) k, ampT_sz (concWork q) k t,
descVal ((wrapAmpDesc D_sel).map (eAmpGW q (concWork q) k t))]`. -/
noncomputable def genWrapAmpDesc : Gen wrapAmpCtx (fun x =>
    Val.arr [
      valOfNat x.q,
      valOfNat (ampA_sz (Round.concWork x.q) x.k),
      valOfNat (ampT_sz (Round.concWork x.q) x.k x.t),
      descVal ((wrapAmpDesc x.D_sel).map (eAmpGW x.q (Round.concWork x.q) x.k x.t))
    ]) := by
  let enc (x : wrapAmpCtx.X) := outWireIdx x.q (Round.concWork x.q) x.k x.t
  let gGates {gs : ∀ x : wrapAmpCtx.X, List (Gate (Amp.GW (Fin x.q) (Round.concWork x.q) x.k x.t))}
      (g : Gen wrapAmpCtx (fun x => gateListValOf (enc x) (gs x))) :
      Gen wrapAmpCtx (fun x => descValOf (enc x) (.gates (gs x))) :=
    Gen.congr (Gen.arr2 (Gen.constInt 0) g) (fun _ => rfl)
  let gSeq {D₁ D₂ : ∀ x : wrapAmpCtx.X, CircuitDesc (Amp.GW (Fin x.q) (Round.concWork x.q) x.k x.t)}
      (g₁ : Gen wrapAmpCtx (fun x => descValOf (enc x) (D₁ x)))
      (g₂ : Gen wrapAmpCtx (fun x => descValOf (enc x) (D₂ x))) :
      Gen wrapAmpCtx (fun x => descValOf (enc x) (.seq (D₁ x) (D₂ x))) :=
    Gen.congr (Gen.arr3 (Gen.constInt 3) g₁ g₂) (fun _ => rfl)
  let kRemap := Classical.choose progRemapDesc_spec
  have hRemapSpec := Classical.choose_spec progRemapDesc_spec
  let gRemapInp : Gen wrapAmpCtx (fun x => Val.arr [
      valOfNat x.q, valOfNat (concWorkC x.q), valOfNat x.k,
      descValOf (selWireIdx x.q (x.k + 1) x.t) x.D_sel]) :=
    Gen.arr4 gWA_q (Gen.congr gWA_w (fun x => by rw [concWorkC_eq])) gWA_k gWA_Dsel
  have hRemapCostSmall : Small wrapAmpCtx (fun x =>
      polyBd kRemap (x.q + concWorkC x.q + x.k + x.t +
        (descValOf (selWireIdx x.q (x.k + 1) x.t) x.D_sel).bitLen)) :=
    Small.mono (Small.polyBd Small.size kRemap) (fun x => by
      have hk2 : x.k < 2 ^ x.k := Nat.lt_two_pow_self
      exact polyBd_mono_right (by dsimp [wrapAmpCtx]; omega))
  let gSelMapped : Gen wrapAmpCtx (fun x => descValOf (enc x) (x.D_sel.map Amp.fSel)) :=
    Gen.congr
      (Gen.ofRunsProg progRemapDesc
        (fun x => polyBd kRemap (x.q + concWorkC x.q + x.k + x.t +
          (descValOf (selWireIdx x.q (x.k + 1) x.t) x.D_sel).bitLen))
        gRemapInp hRemapCostSmall (fun x => hRemapSpec x.q x.k x.t x.D_sel))
      (fun x => (descValOf_map (enc x) Amp.fSel x.D_sel).symm)
  let gC0 : Gen wrapAmpCtx (fun x => valOfNat (enc x (.inl Amp.c0))) :=
    Gen.congr (Gen.addNat (Gen.addNat gWA_q gWA_w) gWA_k) (fun x => by simp [enc, Amp.c0])
  let gC1 : Gen wrapAmpCtx (fun x => valOfNat (enc x (.inl Amp.c1))) :=
    Gen.congr (Gen.addNat gC0 (Gen.constNat 1)) (fun x => by simp [enc, Amp.c1])
  let gM0 : Gen wrapAmpCtx (fun x => valOfNat (enc x (.inl Amp.m0))) :=
    Gen.congr (Gen.addNat gC0 (Gen.constNat 2)) (fun x => by simp [enc, Amp.m0])
  let gM1 : Gen wrapAmpCtx (fun x => valOfNat (enc x (.inl Amp.m1))) :=
    Gen.congr (Gen.addNat gC0 (Gen.constNat 3)) (fun x => by simp [enc, Amp.m1])
  let gFW : Gen wrapAmpCtx (fun x => valOfNat (enc x (.inl Block.fW))) :=
    Gen.congr (Gen.addNat gC0 (Gen.constNat 4)) (fun x => by simp [enc])
  let gOrDesc : Gen wrapAmpCtx (fun x => descValOf (enc x) (persDesc (t := x.t) Amp.orG)) :=
    gGates (Gen.congr
      (Gen.pushArr (Gen.arr5 (Gen.gateX gC0) (Gen.gateX gC1) (Gen.gateTof gC0 gC1 gM0)
        (Gen.gateX gM0) (Gen.gateX gC0)) (Gen.gateX gC1))
      (fun _ => rfl))
  let gFlagDesc : Gen wrapAmpCtx (fun x => descValOf (enc x) (persDesc (t := x.t) Amp.flagG)) :=
    gGates (Gen.congr
      (Gen.arr5 (Gen.gateX gC0) (Gen.gateX gC1) (Gen.gateTof gC0 gC1 gFW)
        (Gen.gateX gC0) (Gen.gateX gC1))
      (fun _ => rfl))
  let gSwapDesc : Gen wrapAmpCtx (fun x => descValOf (enc x) (persDesc (t := x.t) Amp.swapG)) :=
    gGates (Gen.congr
      (Gen.arr3 (Gen.gateCnot gM0 gM1) (Gen.gateCnot gM1 gM0) (Gen.gateCnot gM0 gM1))
      (fun _ => rfl))
  let gNegDesc : Gen wrapAmpCtx (fun x => descValOf (enc x) (cNegDesc (t := x.t))) :=
    gGates (Gen.congr
      (Gen.arr4 (Gen.gateX gFW) (Gen.gateZ gFW) (Gen.gateX gFW) (Gen.gateZ gFW))
      (fun _ => rfl))
  let gPrepList := genCoinsPrep
  let gPrepDesc : Gen wrapAmpCtx (fun x => descValOf (enc x) (cPrepDesc (t := x.t))) :=
    gGates gPrepList
  let gPrepADesc : Gen wrapAmpCtx (fun x => descValOf (enc x) (cPrepADesc (t := x.t))) :=
    gGates (Gen.congr (Gen.reverseArr gPrepList) (fun x => by
      simp [gateListValOf, valOfList, List.map_reverse, enc]))
  let gReflDesc : Gen wrapAmpCtx (fun x => descValOf (enc x) (cReflDesc (t := x.t))) :=
    gGates genReflGadget
  let gSDesc : Gen wrapAmpCtx (fun x => descValOf (enc x) (cSDesc x.D_sel)) :=
    gSeq gOrDesc (gSeq gSelMapped (gSeq gOrDesc gFlagDesc))
  let gSADesc : Gen wrapAmpCtx (fun x => descValOf (enc x) (cSADesc x.D_sel)) :=
    gSeq gFlagDesc (gSeq gOrDesc (gSeq gSwapDesc (gSeq gSelMapped (gSeq gSwapDesc gOrDesc))))
  let gVDesc : Gen wrapAmpCtx (fun x => descValOf (enc x) (cVDesc x.D_sel)) :=
    gSeq gPrepDesc (gSeq gSDesc gPrepADesc)
  let gVADesc : Gen wrapAmpCtx (fun x => descValOf (enc x) (cVADesc x.D_sel)) :=
    gSeq gPrepDesc (gSeq gSADesc gPrepADesc)
  let gBodyDesc : Gen wrapAmpCtx (fun x => descValOf (enc x) (bodyDesc x.D_sel)) :=
    gSeq gReflDesc (gSeq gVADesc (gSeq gReflDesc (gSeq gVDesc gNegDesc)))
  let bCtx := Gen.bindCtx wrapAmpCtx gBodyDesc.small
  let sLoop : bCtx.X → ℕ → Val := fun x i => descValOf (enc x) ((bodyDesc x.D_sel).loop i)
  have hLoopSmall : ∃ kL, ∀ x i, i ≤ 1608 → (sLoop x i).bitLen ≤ polyBd kL (bCtx.size x) := by
    rcases Small.add (Small.const 6)
      (Small.of_le_mul 1608 (Small.add (Small.const 8) gBodyDesc.small) (fun _ => le_rfl))
      with ⟨kL, hkL⟩
    refine ⟨kL, fun x i hi => ?_⟩
    have h1 := bitLen_descValOf_loop (enc x) (bodyDesc x.D_sel) i
    have h2 : i * (8 + (descValOf (enc x) (bodyDesc x.D_sel)).bitLen) ≤
        1608 * (8 + (descValOf (enc x) (bodyDesc x.D_sel)).bitLen) :=
      Nat.mul_le_mul_right _ hi
    have h3 : 6 + 1608 * (8 + (descValOf (enc x) (bodyDesc x.D_sel)).bitLen) ≤
        polyBd kL (wrapAmpCtx.size x) := hkL x
    dsimp only [sLoop, bCtx, Gen.bindCtx]; omega
  let gLoopInit : Gen bCtx (fun x => sLoop x 0) :=
    Gen.congr (Gen.arr2 (Gen.constInt 0) Gen.emptyArr) (fun _ => rfl)
  let gLoopStep : Gen (Gen.scanStepCtx bCtx (fun _ => 1608) sLoop (Small.const 1608) hLoopSmall)
      (fun z => sLoop z.x (z.i + 1)) :=
    Gen.congr
      (Gen.arr3 (Gen.constInt 3)
        (Gen.liftScan (Gen.bindVal (hf₁ := gBodyDesc.small)))
        Gen.scanState)
      (fun _ => rfl)
  let gLoop1608 : Gen wrapAmpCtx (fun x => descValOf (enc x) ((bodyDesc x.D_sel).loop 1608)) :=
    Gen.bind gBodyDesc
      (Gen.scan (Γ := bCtx) (fun _ => 1608) sLoop (Gen.constNat 1608) (Small.const 1608)
        gLoopInit hLoopSmall gLoopStep)
  let gWrapDesc : Gen wrapAmpCtx (fun x =>
      descVal ((wrapAmpDesc x.D_sel).map (eAmpGW x.q (Round.concWork x.q) x.k x.t))) :=
    Gen.congr (gSeq gVDesc gLoop1608) (fun x => by
      simp only [descVal, descValOf_map]; rfl)
  let gAsz : Gen wrapAmpCtx (fun x => valOfNat (ampA_sz (Round.concWork x.q) x.k)) :=
    Gen.addNat (Gen.addNat gWA_w gWA_k) (Gen.constNat 5)
  let gTsz : Gen wrapAmpCtx (fun x => valOfNat (ampT_sz (Round.concWork x.q) x.k x.t)) :=
    Gen.addNat (Gen.addNat gWA_t (Gen.addNat gWA_k (Gen.constNat 4)))
      (Gen.addNat (Gen.addNat gWA_w gWA_k) (Gen.constNat 4))
  exact Gen.arr4 gWA_q gAsz gTsz gWrapDesc

end FullWrapAmp

end WrapAmpEmit

/-! ## Section 8: End-to-End Las Vegas Compiler and Theorem 2.2 Proof -/

section MainCompiler

open scoped Kronecker

private lemma diamondLE_mul_left {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq m] [DecidableEq n] [DecidableEq l]
    {A B : Matrix m n ℂ} {ε : ℝ} (h : DiamondLE A B ε)
    {W : Matrix l m ℂ} (hW : ‖W‖ ≤ 1) :
    DiamondLE (W * A) (W * B) ε := by
  intro r X hX Z hZ
  set W' := W ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ) with hW'
  have hW'n : ‖W'‖ ≤ 1 := (l2_opNorm_kronecker_one_le W r).trans hW
  have hZ' : ‖W'ᴴ * Z * W'‖ ≤ 1 := calc
    ‖W'ᴴ * Z * W'‖ ≤ ‖W'ᴴ‖ * ‖Z‖ * ‖W'‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * 1 * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
    _ = 1 := by ring
  have h1 : (W * A) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ) = W' * (A ⊗ₖ 1) := by
    rw [hW', Precision.kronecker_one_mul]
  have h2 : (W * B) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ) = W' * (B ⊗ₖ 1) := by
    rw [hW', Precision.kronecker_one_mul]
  have hfac : (W' * (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))) * X *
        (W' * (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)))ᴴ -
      (W' * (B ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))) * X *
        (W' * (B ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)))ᴴ =
      W' * ((A ⊗ₖ 1) * X * (A ⊗ₖ 1)ᴴ - (B ⊗ₖ 1) * X * (B ⊗ₖ 1)ᴴ) * W'ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have htr : (Z * ((W' * (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))) * X *
        (W' * (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)))ᴴ -
      (W' * (B ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))) * X *
        (W' * (B ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)))ᴴ)).trace =
      ((W'ᴴ * Z * W') * ((A ⊗ₖ 1) * X * (A ⊗ₖ 1)ᴴ - (B ⊗ₖ 1) * X * (B ⊗ₖ 1)ᴴ)).trace := by
    rw [hfac, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, htr]
  exact h r X hX (W'ᴴ * Z * W') hZ'

private lemma wc_eAmpGW (q w k t : ℕ) :
    WireCompat (eAmpGW q w k t)
      (Sum.inl : Block.PB (Fin q) w k → Amp.GW (Fin q) w k t)
      (Sum.inl : (Fin q ⊕ Fin (ampA_sz w k)) → OutputWire q (ampA_sz w k) (ampT_sz w k t))
      (eAmpPB q w k) where
  inj_f := (eAmpGW q w k t).injective
  inj_i₁ := Sum.inl_injective
  inj_i₂ := Sum.inl_injective
  inj_h := (eAmpPB q w k).injective
  comm _ := rfl
  temp a ha := by
    rcases a with p | s
    · exact False.elim (ha ⟨p, rfl⟩)
    · rintro ⟨q', hq'⟩; simp [eAmpGW] at hq'

private lemma liftOp_equiv_eq {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (e : P ≃ Q) (V : Op P) :
    liftOp e V =
      bemb (Equiv.arrowCongr e (Equiv.refl Bool)) * V *
        (bemb (Equiv.arrowCongr e (Equiv.refl Bool)))ᴴ := by
  let f : Bits P ≃ Bits Q := Equiv.arrowCongr e (Equiv.refl Bool)
  have hf_symm : ∀ y : Bits Q, f.symm y = y ∘ e := fun _ => rfl
  have hct : (bemb f)ᴴ = bemb f.symm := by
    show (mono f (fun _ => 1))ᴴ = mono f.symm (fun _ => 1)
    rw [conjTranspose_mono_equiv]
    simp
  ext z z'
  rw [hct, mul_bemb_apply, bemb, equiv_mono_mul_apply, one_mul, hf_symm, hf_symm,
    liftOp_apply e.injective]
  have hag : AgreeOff e z z' := fun q hq => False.elim (hq ⟨e.symm q, e.apply_symm_apply q⟩)
  rw [if_pos hag]

private lemma bemb_eAmpPB_mul_dataEmb (N q w k : ℕ) :
    bemb (Equiv.arrowCongr (eAmpPB q w k) (Equiv.refl Bool)) *
      dataEmb N q (Fin w ⊕ (Coins.Pers k ⊕ (Fin 2 ⊕ Fin 1))) =
    dataEmb N q (Fin (ampA_sz w k)) := by
  unfold dataEmb
  rw [bemb_mul_bemb]
  congr 1
  funext i u
  rcases u with d | a
  · rfl
  · simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.refl_apply, eAmpPB,
      Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, Sum.map_inr, Sum.elim_inr]

private lemma progIdx_lt_two_pow {k : ℕ} (y : Bits (Fin (k + 1))) :
    Block.progIdx y < 2 ^ (k + 1) := by
  unfold Block.progIdx
  have h := Precision.bitsVal_lt (fun i : Fin k => y i.succ)
  rw [pow_succ]
  split_ifs <;> omega

private lemma diamond_lift_eAmpPB {N q w k : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    {O : Op (Block.PB (Fin q) w k)} {ε : ℝ}
    (hd : DiamondLE
      (O * dataEmb N q (Fin w ⊕ (Coins.Pers k ⊕ (Fin 2 ⊕ Fin 1))))
      (dataEmb N q (Fin w ⊕ (Coins.Pers k ⊕ (Fin 2 ⊕ Fin 1))) * U) ε) :
    DiamondLE
      (liftOp (eAmpPB q w k) O * dataEmb N q (Fin (ampA_sz w k)))
      (dataEmb N q (Fin (ampA_sz w k)) * U) ε := by
  let fPB : Bits (Block.PB (Fin q) w k) ≃ Bits (Fin q ⊕ Fin (ampA_sz w k)) :=
    Equiv.arrowCongr (eAmpPB q w k) (Equiv.refl Bool)
  have hfPB_norm : ‖bemb fPB‖ ≤ 1 := norm_bemb_le_one fPB.injective
  have hdia4 := diamondLE_mul_left hd hfPB_norm
  have hL : bemb fPB * (O * dataEmb N q (Fin w ⊕ (Coins.Pers k ⊕ (Fin 2 ⊕ Fin 1)))) =
      liftOp (eAmpPB q w k) O * dataEmb N q (Fin (ampA_sz w k)) := by
    have hfIso : (bemb fPB)ᴴ * bemb fPB = 1 := conjTranspose_bemb_mul_bemb fPB.injective
    rw [liftOp_equiv_eq (eAmpPB q w k), ← bemb_eAmpPB_mul_dataEmb N q w k]
    calc bemb fPB * (O * dataEmb N q (Fin w ⊕ (Coins.Pers k ⊕ (Fin 2 ⊕ Fin 1))))
        = bemb fPB * O *
          (((bemb fPB)ᴴ * bemb fPB) * dataEmb N q (Fin w ⊕ (Coins.Pers k ⊕ (Fin 2 ⊕ Fin 1)))) := by
          rw [hfIso, Matrix.one_mul, Matrix.mul_assoc]
      _ = bemb fPB * O * (bemb fPB)ᴴ *
          (bemb fPB * dataEmb N q (Fin w ⊕ (Coins.Pers k ⊕ (Fin 2 ⊕ Fin 1)))) := by
          simp only [Matrix.mul_assoc]
  have hR : bemb fPB * (dataEmb N q (Fin w ⊕ (Coins.Pers k ⊕ (Fin 2 ⊕ Fin 1))) * U) =
      dataEmb N q (Fin (ampA_sz w k)) * U := by
    rw [← Matrix.mul_assoc, bemb_eAmpPB_mul_dataEmb]
  rw [hL, hR] at hdia4
  exact hdia4

private lemma diamond_unflattened_eAmpGW {N p q w k t : ℕ}
    (hNq : N ≤ 2 ^ q) (hP : p + 3 ≤ 2 ^ (k + 1))
    (A₀ : DyadicMat (2 ^ q))
    (W_idx : Fin (2 ^ (k + 1)) → Op (Fin q ⊕ Fin w))
    (hAcc : ∀ i : Fin (2 ^ (k + 1)),
      ‖Precision.progBlock (W_idx i) -
        Precision.resid (A₀.toOpFin q)
          (fun j => if hj : j < 2 ^ (k + 1) then
            Precision.progBlock (W_idx ⟨j, hj⟩) else 0)
          i.1‖ ≤ Precision.cRad / 4)
    (D_sel : CircuitDesc (AmpSW (Fin q) w k t))
    (hImp : Implements D_sel.circ
      (cleanEmb (Fin 2 ⊕ (Fin (k + 1) ⊕ (Fin q ⊕ Fin w))) (Fin t))
      (modeSelect fun y => W_idx ⟨Block.progIdx y, progIdx_lt_two_pow y⟩))
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hinit : ‖A₀.toOpFin q - ((2 * Precision.sAmp : ℝ) : ℂ) • Upper.padUnit q U‖ ≤
      2 * Precision.sAmp * (4 * (2⁻¹ : ℝ) ^ (p + 6))) :
    let W : Bits (Fin (k + 1)) → Op (Fin q ⊕ Fin w) :=
      fun y => W_idx ⟨Block.progIdx y, progIdx_lt_two_pow y⟩
    DiamondLE
      (OddAmp.oddAmp 1608 (Amp.Vop W) (Block.Jt Block.tz) *
        dataEmb N q (Fin w ⊕ (Coins.Pers k ⊕ (Fin 2 ⊕ Fin 1))))
      (dataEmb N q (Fin w ⊕ (Coins.Pers k ⊕ (Fin 2 ⊕ Fin 1))) * U) ((1 / 2 : ℝ) ^ p) := by
  intro W
  have hV := Amp.implements_cV (t := t) hImp
  have hVu : Amp.Vop W ∈ Matrix.unitaryGroup _ ℂ := hV.mem_unitaryGroup (cleanEmb_isometry _ _)
  have hV1 : (Amp.Vop W)ᴴ * Amp.Vop W = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hVu
    rwa [star_eq_conjTranspose] at this
  have hV2 : Amp.Vop W * (Amp.Vop W)ᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).1 hVu
    rwa [star_eq_conjTranspose] at this
  set J := Block.Jt (D := Fin q) (w := w) (Block.tz (k := k))
  have hJ : Jᴴ * J = 1 := conjTranspose_bemb_mul_bemb Upper.jt_tz_injective
  let Wp : ℕ → Op (Fin q ⊕ Fin w) := fun j =>
    if hj : j < 2 ^ (k + 1) then W_idx ⟨j, hj⟩ else 0
  have hW_eq : W = fun y => Wp (Block.progIdx y) := by
    funext y; simp [W, Wp, progIdx_lt_two_pow y]
  have hblk : Jᴴ * Amp.Vop W * J =
      ∑ j ∈ Finset.range (2 ^ (k + 1)), ((2⁻¹ : ℂ) ^ (j + 1)) •
        (if hj : j < 2 ^ (k + 1) then Precision.progBlock (W_idx ⟨j, hj⟩) else 0) := by
    rw [hW_eq]
    have hcb := Block.clean_block (D := Fin q) (w := w) (k := k) Wp
    refine hcb.trans (Finset.sum_congr rfl fun j hj => ?_)
    have hlt : j < 2 ^ (k + 1) := Finset.mem_range.mp hj
    simp [Wp, hlt]
  have hUbu := Upper.padUnit_mem_unitaryGroup (k := q) hNq hU
  have hUb1 : (Upper.padUnit q U)ᴴ * Upper.padUnit q U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hUbu
    rwa [star_eq_conjTranspose] at this
  have hUb2 : Upper.padUnit q U * (Upper.padUnit q U)ᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).1 hUbu
    rwa [star_eq_conjTranspose] at this
  have hdia := Precision.precision_diamond hV1 hV2 hJ hUb1 hUb2 hP hinit
    (fun j hj => by simpa [hj] using hAcc ⟨j, hj⟩) hblk
  have hPn : ‖Upper.padIso N q‖ ≤ 1 := norm_bemb_le_one (Upper.binEnc_inj hNq)
  have hdia2 := Precision.DiamondLE.mul_right hdia hPn
  rw [Upper.dataEmb_eq]
  have e1 : OddAmp.oddAmp 1608 (Amp.Vop W) J * J * Upper.padIso N q =
      OddAmp.oddAmp 1608 (Amp.Vop W) J * (J * Upper.padIso N q) := by rw [Matrix.mul_assoc]
  have e2 : J * Upper.padUnit q U * Upper.padIso N q = J * Upper.padIso N q * U := by
    rw [Matrix.mul_assoc, Upper.padUnit_mul_padIso hNq, ← Matrix.mul_assoc]
  rw [e1, e2] at hdia2
  exact hdia2.mono (by
    have h12 : (1 / 2 : ℝ) ^ p = (2⁻¹ : ℝ) ^ p := by norm_num
    rw [h12]
    have : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ p := pow_nonneg (by norm_num) p
    linarith)

/-- Circuit implementation and universal diamond-norm guarantee for any flattened
amplification descriptor `D_out` whose circuit equals `(Amp.cAmp D_sel.circ).map (eAmpGW q w k t)`. -/
private lemma implements_and_diamond_eAmpGW {N p q k t : ℕ} {M : DyadicMat N}
    (hNq : N ≤ 2 ^ q) (hP : p + 3 ≤ 2 ^ (k + 1))
    (A₀ : DyadicMat (2 ^ q))
    (hInit : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
      ‖A₀.toOpFin q - ((2 * Precision.sAmp : ℝ) : ℂ) • Upper.padUnit q U‖ ≤
        2 * Precision.sAmp * (4 * (2⁻¹ : ℝ) ^ (p + 6)))
    (xs_raw : Fin (2 ^ (k + 1)) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (hAcc : ∀ i : Fin (2 ^ (k + 1)),
      ‖Precision.progBlock (finUnitC (xs_raw i)) -
        Precision.resid (A₀.toOpFin q)
          (fun j => if hj : j < 2 ^ (k + 1) then
            Precision.progBlock (finUnitC (xs_raw ⟨j, hj⟩)) else 0)
          i.1‖ ≤ Precision.cRad / 4)
    (D_sel : CircuitDesc (AmpSW (Fin q) (Round.concWork q) k t))
    (D_out : CircuitDesc (OutputWire q (ampA_sz (Round.concWork q) k) (ampT_sz (Round.concWork q) k t)))
    (hCircEq : D_out.circ = (Amp.cAmp D_sel.circ).map (eAmpGW q (Round.concWork q) k t))
    (hImp : Implements D_sel.circ
      (cleanEmb (Fin 2 ⊕ (Fin (k + 1) ⊕ (Fin q ⊕ Fin (Round.concWork q)))) (Fin t))
      (modeSelect fun y => finUnitC (xs_raw ⟨Block.progIdx y, progIdx_lt_two_pow y⟩))) :
    let w := Round.concWork q
    let d : CompilerOutput N :=
      ⟨q, ampA_sz w k, ampT_sz w k t, hNq, D_out⟩
    let W : Bits (Fin (k + 1)) → Op (Fin q ⊕ Fin w) :=
      fun y => finUnitC (xs_raw ⟨Block.progIdx y, progIdx_lt_two_pow y⟩)
    let V : Op (Fin d.n ⊕ Fin d.A_sz) :=
      liftOp (eAmpPB q w k) (OddAmp.oddAmp 1608 (Amp.Vop W) (Block.Jt Block.tz))
    Implements d.desc.circ (cleanEmb (Fin d.n ⊕ Fin d.A_sz) (Fin d.T_sz)) V ∧
    ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
      DiamondLE (V * dataEmb N d.n (Fin d.A_sz)) (dataEmb N d.n (Fin d.A_sz) * U)
        ((1 / 2 : ℝ) ^ p) := by
  intro w d W V
  have hAmpImp : Implements (Amp.cAmp D_sel.circ) (Amp.EG (Fin q) w k t)
      (OddAmp.oddAmp 1608 (Amp.Vop W) (Block.Jt Block.tz)) :=
    Amp.implements_cAmp hImp
  have hi : Implements d.desc.circ (cleanEmb (Fin d.n ⊕ Fin d.A_sz) (Fin d.T_sz)) V := by
    change Implements D_out.circ _ _
    rw [hCircEq, cleanEmb_eq]
    have h0 := hAmpImp
    rw [Amp.EG, cleanEmb_eq] at h0
    exact h0.map (wc_eAmpGW q w k t)
  exact ⟨hi, fun U hU hNear =>
    diamond_lift_eAmpPB (diamond_unflattened_eAmpGW hNq hP A₀ (fun i => finUnitC (xs_raw i))
      hAcc D_sel hImp hU (hInit U hU hNear))⟩

/-- Universal resource constant for Theorem 2.2 from `CompiledSelect`. -/
noncomputable def K_theorem12 (CS : CompiledSelect) : ℝ :=
  10 ^ 7 * (Upper.aConst ^ 2 * CS.C_sel)

lemma K_theorem12_pos (CS : CompiledSelect) : 0 < K_theorem12 CS := by
  have h1 := CS.one_le_C_sel
  have h2 := Upper.one_le_aConst
  unfold K_theorem12
  have ha2 : (0 : ℝ) < Upper.aConst ^ 2 := by nlinarith
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 7 := by norm_num
  exact mul_pos h10 (mul_pos ha2 (by linarith))

private lemma simBounds_arith_of_sel {C_sel aC : ℝ} (hC1 : 1 ≤ C_sel) (ha1 : 1 ≤ aC)
    {N p q w k t tof_s op_s tof_w op_w wid_w prep_w : ℕ}
    (hN : 2 ≤ N) (hp : 1 ≤ p) (hNq : N ≤ 2 ^ q) (hq1 : 1 ≤ q)
    (hdN : (2 : ℝ) ^ q ≤ aC * N)
    (hPp : (2 : ℝ) ^ (k + 1) ≤ 8 * p)
    (hpP : (p : ℝ) + 3 ≤ (2 : ℝ) ^ (k + 1))
    (htof : (tof_s : ℝ) ≤ C_sel * ((2 : ℝ) ^ q * Real.sqrt (2 ^ (k + 1))))
    (hwR : (2 : ℝ) + ((k : ℝ) + 1 + ((q : ℝ) + (w : ℝ))) + (t : ℝ) ≤
      C_sel * ((2 : ℝ) ^ q * Real.sqrt (2 ^ (k + 1))))
    (hopsR : (t : ℝ) + (op_s : ℝ) ≤ C_sel * (((2 : ℝ) ^ q) ^ 2 * 2 ^ (k + 1) /
      Real.logb 2 (2 + 2 ^ q * 2 ^ (k + 1))))
    (htcR : (tof_w : ℝ) = 3217 * (2 * ((Circ.ofList (Coins.prep k)).tofCount : ℝ) +
      (tof_s : ℝ) + 3) + 3216 * (2 * ((w : ℝ) + k + 4)))
    (hocR : (op_w : ℝ) = 3217 * (2 * ((Coins.prep k).length : ℝ) +
      (op_s : ℝ)) + 1608 * (8 * ((w : ℝ) + k + 4) + 50) + 17)
    (hwidthR : (wid_w : ℝ) = (q : ℝ) + ((w : ℝ) + (k + 2 + 3)) +
      ((t : ℝ) + (k + 4 + ((w : ℝ) + k + 4))))
    (hprepR : (prep_w : ℝ) ≤ wid_w) :
    let K := 10 ^ 7 * (aC ^ 2 * C_sel)
    (tof_w : ℝ) ≤ K * (N * Real.sqrt p + p) ∧
    (wid_w : ℝ) ≤ K * (N * Real.sqrt p) ∧
    ((prep_w + op_w : ℕ) : ℝ) ≤ K * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N * p) + p) := by
  intro K
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hNd : (N : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast hNq
  have hd1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
  have hP1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hsP1 : 1 ≤ Real.sqrt ((2 : ℝ) ^ (k + 1)) := Real.one_le_sqrt.2 hP1
  have hsPp : Real.sqrt ((2 : ℝ) ^ (k + 1)) ≤ 3 * Real.sqrt p := by
    have e : (3 : ℝ) * Real.sqrt p = Real.sqrt (9 * p) := by
      rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [e]; exact Real.sqrt_le_sqrt (by linarith)
  have hX1 : 1 ≤ C_sel * ((2 : ℝ) ^ q * Real.sqrt (2 ^ (k + 1))) := calc
    (1 : ℝ) = 1 * 1 := (one_mul 1).symm
    _ ≤ C_sel * ((2 : ℝ) ^ q * Real.sqrt (2 ^ (k + 1))) :=
        mul_le_mul hC1 (one_le_mul_of_one_le_of_one_le hd1 hsP1) (by linarith) (by linarith)
  have hXN : C_sel * ((2 : ℝ) ^ q * Real.sqrt (2 ^ (k + 1))) ≤
      3 * (aC * C_sel) * (N * Real.sqrt p) := by
    have haN0 : 0 ≤ aC * (N : ℝ) := mul_nonneg (by linarith) (by linarith)
    have h1 : (2 : ℝ) ^ q * Real.sqrt (2 ^ (k + 1)) ≤ (aC * N) * (3 * Real.sqrt p) :=
      mul_le_mul hdN hsPp (Real.sqrt_nonneg _) haN0
    calc C_sel * ((2 : ℝ) ^ q * Real.sqrt (2 ^ (k + 1)))
        ≤ C_sel * ((aC * N) * (3 * Real.sqrt p)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 3 * (aC * C_sel) * (N * Real.sqrt p) := by ring
  have hNp1 : (1 : ℝ) ≤ (N : ℝ) * (p : ℝ) := one_le_mul_of_one_le_of_one_le hN1 hp1
  have hLpos : 0 < Real.logb 2 (2 + N * p) := Real.logb_pos (by norm_num) (by linarith)
  have hYM : C_sel * (((2 : ℝ) ^ q) ^ 2 * 2 ^ (k + 1) /
      Real.logb 2 (2 + 2 ^ q * 2 ^ (k + 1))) ≤
      8 * (aC ^ 2 * C_sel) * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N * p)) := by
    have hNp_le : (N : ℝ) * (p : ℝ) ≤ (2 : ℝ) ^ q * (2 : ℝ) ^ (k + 1) :=
      mul_le_mul hNd (by linarith) (by linarith) (by linarith)
    have hLL : Real.logb 2 (2 + N * p) ≤ Real.logb 2 (2 + 2 ^ q * 2 ^ (k + 1)) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    have haN2_0 : 0 ≤ (aC * (N : ℝ)) ^ 2 := sq_nonneg _
    have hnum : ((2 : ℝ) ^ q) ^ 2 * 2 ^ (k + 1) ≤ (aC * N) ^ 2 * (8 * p) :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) hdN 2) hPp (by linarith) haN2_0
    have h2 : ((2 : ℝ) ^ q) ^ 2 * 2 ^ (k + 1) / Real.logb 2 (2 + 2 ^ q * 2 ^ (k + 1)) ≤
        (aC * N) ^ 2 * (8 * p) / Real.logb 2 (2 + N * p) :=
      div_le_div₀ (mul_nonneg haN2_0 (by linarith)) hnum hLpos hLL
    calc C_sel * (((2 : ℝ) ^ q) ^ 2 * 2 ^ (k + 1) / Real.logb 2 (2 + 2 ^ q * 2 ^ (k + 1)))
        ≤ C_sel * ((aC * N) ^ 2 * (8 * p) / Real.logb 2 (2 + N * p)) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = 8 * (aC ^ 2 * C_sel) * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N * p)) := by ring
  have hZ := Upper.sqrt_le_div_logb hN1 hp1
  have hT1 := Coins.tofCount_prep (k := k)
  have hO1 := Coins.opCount_prep (k := k)
  rw [Circ.opCount_ofList] at hO1
  have hT1R : ((Circ.ofList (Coins.prep k)).tofCount : ℝ) + 8 = 12 * (2 : ℝ) ^ k := by
    exact_mod_cast hT1
  have hO1R : ((Coins.prep k).length : ℝ) + 18 = 38 * (2 : ℝ) ^ k := by exact_mod_cast hO1
  have hPk : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hM0 : 0 ≤ (N : ℝ) ^ 2 * p / Real.logb 2 (2 + N * p) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hLpos.le
  have hns : 0 ≤ (N : ℝ) * Real.sqrt p := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hu1 : 1 ≤ aC * C_sel := one_le_mul_of_one_le_of_one_le ha1 hC1
  have haa : aC ≤ aC ^ 2 :=
    calc aC = aC * 1 := (mul_one _).symm
      _ ≤ aC * aC := mul_le_mul_of_nonneg_left ha1 (by linarith)
      _ = aC ^ 2 := (sq _).symm
  have huv : aC * C_sel ≤ aC ^ 2 * C_sel := mul_le_mul_of_nonneg_right haa (by linarith)
  have hW0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hP1' := mul_nonneg (sub_nonneg.2 huv) hns
  have hP2 := mul_nonneg (sub_nonneg.2 (le_trans hu1 huv)) (by linarith : (0 : ℝ) ≤ p)
  have hP3 := mul_nonneg (by linarith : (0 : ℝ) ≤ aC * C_sel) (sub_nonneg.2 hZ)
  have hP4 := mul_nonneg (sub_nonneg.2 huv) hM0
  have hP5 := mul_nonneg (by linarith : (0 : ℝ) ≤ aC * C_sel) hns
  have hP6 := mul_nonneg (by linarith : (0 : ℝ) ≤ aC ^ 2 * C_sel) hM0
  have hgR : ((prep_w + op_w : ℕ) : ℝ) = (prep_w : ℝ) + (op_w : ℝ) := by push_cast; ring
  generalize C_sel * ((2 : ℝ) ^ q * Real.sqrt (2 ^ (k + 1))) = X at hX1 hXN htof hwR
  generalize C_sel * (((2 : ℝ) ^ q) ^ 2 * 2 ^ (k + 1) /
    Real.logb 2 (2 + 2 ^ q * 2 ^ (k + 1))) = Y at hYM hopsR
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [K]; rw [htcR]; linarith
  · dsimp only [K]; rw [hwidthR]; linarith
  · dsimp only [K]; rw [hgR, hocR]; linarith

/-- Simultaneous resource bounds `SimBounds (K_theorem12 CS) p` directly from `CS.spec`'s
three selector (43)–(44) counts, mirroring `Upper.simBounds_of_costs`. -/
private theorem simBounds_of_sel_counts (CS : CompiledSelect) {N p q w k t : ℕ}
    (hN : 2 ≤ N) (hp : 1 ≤ p) (hNq : N ≤ 2 ^ q) (hq1 : 1 ≤ q)
    (hdN : (2 : ℝ) ^ q ≤ Upper.aConst * N)
    (hPp : (2 : ℝ) ^ (k + 1) ≤ 8 * p)
    (hpP : (p : ℝ) + 3 ≤ (2 : ℝ) ^ (k + 1))
    (D_sel : CircuitDesc (AmpSW (Fin q) w k t))
    (D_out : CircuitDesc (OutputWire q (ampA_sz w k) (ampT_sz w k t)))
    (hCircEq : D_out.circ = (Amp.cAmp D_sel.circ).map (eAmpGW q w k t))
    (hElem : D_sel.circ.Elem)
    (htof : (D_sel.circ.tofCount : ℝ) ≤
      CS.C_sel * (2 ^ q * Real.sqrt (2 ^ (k + 1))))
    (hwid : (Fintype.card ((Fin 2 ⊕ (Fin (k + 1) ⊕ (Fin q ⊕ Fin w))) ⊕ Fin t) : ℝ) ≤
      CS.C_sel * (2 ^ q * Real.sqrt (2 ^ (k + 1))))
    (hops : ((t + D_sel.circ.opCount : ℕ) : ℝ) ≤
      CS.C_sel * (((2 : ℝ) ^ q) ^ 2 * 2 ^ (k + 1) /
        Real.logb 2 (2 + 2 ^ q * 2 ^ (k + 1))))
    {U : Matrix (Fin N) (Fin N) ℂ}
    (V : Op (Fin q ⊕ Fin (ampA_sz w k)))
    (hi : Implements D_out.circ
      (cleanEmb (Fin q ⊕ Fin (ampA_sz w k)) (Fin (ampT_sz w k t))) V)
    (hd : DiamondLE
      (V * dataEmb N q (Fin (ampA_sz w k)))
      (dataEmb N q (Fin (ampA_sz w k)) * U)
      ((1 / 2 : ℝ) ^ p)) :
    SimBounds (K_theorem12 CS) p
      ⟨q, Fin (ampA_sz w k), Fin (ampT_sz w k t), D_out.circ, V, hNq, hi, hd⟩ := by
  let wit : GradedWitness N U ((1 / 2 : ℝ) ^ p) :=
    ⟨q, Fin (ampA_sz w k), Fin (ampT_sz w k t), D_out.circ, V, hNq, hi, hd⟩
  have hel : wit.circ.Elem := by
    change D_out.circ.Elem
    rw [hCircEq]; exact (Amp.elem_cAmp hElem).map (eAmpGW q w k t).injective
  have htc : wit.tofCount = (Amp.cAmp D_sel.circ).tofCount := by
    show D_out.circ.tofCount = _; rw [hCircEq, Circ.tofCount_map]
  have hoc : wit.circ.opCount = (Amp.cAmp D_sel.circ).opCount := by
    show D_out.circ.opCount = _; rw [hCircEq, Circ.opCount_map]
  have hwidth : wit.width = q + (w + (k + 2 + 3)) + (t + (k + 4 + (w + k + 4))) := by
    rw [GradedWitness.width, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    dsimp only [wit, ampA_sz, ampT_sz]
    omega
  have hprep : wit.prepCount ≤ wit.width := wit.prepCount_le_width
  simp only [Fintype.card_sum, Fintype.card_fin] at hwid
  rw [Amp.tofCount_cAmp] at htc
  rw [Amp.opCount_cAmp] at hoc
  have hwR : (2 : ℝ) + ((k : ℝ) + 1 + ((q : ℝ) + (w : ℝ))) + (t : ℝ) ≤
      CS.C_sel * ((2 : ℝ) ^ q * Real.sqrt (2 ^ (k + 1))) := by
    have := hwid; push_cast at this; linarith
  have hopsR : (t : ℝ) + (D_sel.circ.opCount : ℝ) ≤ CS.C_sel * (((2 : ℝ) ^ q) ^ 2 * 2 ^ (k + 1) /
      Real.logb 2 (2 + 2 ^ q * 2 ^ (k + 1))) := by
    have := hops; push_cast at this; linarith
  have htcR : (wit.tofCount : ℝ) = 3217 * (2 * ((Circ.ofList (Coins.prep k)).tofCount : ℝ) +
      (D_sel.circ.tofCount : ℝ) + 3) + 3216 * (2 * ((w : ℝ) + k + 4)) := by
    rw [htc]; push_cast; ring
  have hocR : (wit.circ.opCount : ℝ) = 3217 * (2 * ((Coins.prep k).length : ℝ) +
      (D_sel.circ.opCount : ℝ)) + 1608 * (8 * ((w : ℝ) + k + 4) + 50) + 17 := by
    rw [hoc]; push_cast; ring
  have hwidthR : (wit.width : ℝ) = (q : ℝ) + ((w : ℝ) + (k + 2 + 3)) +
      ((t : ℝ) + (k + 4 + ((w : ℝ) + k + 4))) := by
    rw [hwidth]; push_cast; ring
  have hprepR : (wit.prepCount : ℝ) ≤ wit.width := by exact_mod_cast hprep
  obtain ⟨hb1, hb2, hb3⟩ := simBounds_arith_of_sel CS.one_le_C_sel Upper.one_le_aConst
    hN hp hNq hq1 hdN hPp hpP htof hwR hopsR htcR hocR hwidthR hprepR
  exact ⟨hel, hb1, hb2, by simpa [GradedWitness.gateCount, wit, K_theorem12] using hb3⟩

/-- Deterministic Stage 1 of `progCompileTheorem12`: compute setup bundle, unpack `(q, k, P, A₀, pub)`,
and pack `[q, P, A₀]` in register `13` for the residual loop. -/
def progStage1Def : DetProg :=
  callProg genSetupBundle.prog 0 2 16 ;;
  .assign 3 (.get (.var 2) (.const 0)) ;;
  .assign 4 (.get (.var 2) (.const 1)) ;;
  .assign 5 (.get (.var 2) (.const 2)) ;;
  .assign 6 (.get (.var 2) (.const 3)) ;;
  .assign 7 (.get (.var 2) (.const 4)) ;;
  .assign 13 (eTriple (.var 3) (.var 5) (.var 6))

/-- Deterministic Stages 3–5 of `progCompileTheorem12`: reorder `xs` along `progIdxOfFin`,
run `CS.emit`, and wrap into `outputVal d` via `genWrapAmpDesc`. -/
noncomputable def progStage35Def (CS : CompiledSelect) : DetProg :=
  .assign 13 (ePair (.var 4) (.var 8)) ;;
  callProg genReorderArr.prog 13 9 16 ;;
  .assign 13 (ePair (ePair (.var 3) (.add (.var 4) (.const 1))) (ePair (.var 9) (.var 7))) ;;
  callRunsProg CS.emit 13 10 16 ;;
  .assign 11 (.get (.var 10) (.const 0)) ;;
  .assign 12 (.get (.var 10) (.const 1)) ;;
  .assign 13 (.push (eTriple (.var 3) (.var 4) (.var 11)) (.var 12)) ;;
  callProg genWrapAmpDesc.prog 13 1 16

/-- ONE finite Las Vegas `BitWhile.RandomProg` implementing the full Theorem 2.2 classical
compiler from `(SP, CS)`, quantified before all `(N, p, M)`:
1. Deterministic setup bundle `(q, k, P, A₀, pub)` via `genSetupBundle`.
2. Sequential `P`-stage Las Vegas residual chain via `progResidualLoop SP`.
3. Bit-reversal label reordering `progIdxOfFin` via `genReorderArr`.
4. Deterministic selection circuit emission via `CS.emit`.
5. Amplification wrapper `wrapAmpDesc` and wire flattening onto `OutputWire` via `genWrapAmpDesc`. -/
noncomputable def progCompileTheorem12 (SP : CompiledSingleProg) (CS : CompiledSelect) :
    BitWhile.RandomProg :=
  Stmt.lift progStage1Def ;;
  callRandProg (progResidualLoop SP) 13 8 16 ;;
  Stmt.lift (progStage35Def CS)

private lemma t12_polyBd_comp_le (a b s : ℕ) : polyBd a (polyBd b s) ≤ polyBd (a * (b + 2)) s := by
  unfold polyBd
  have h1 : (s + 2) ^ b + 2 ≤ (s + 2) ^ (b + 2) := by
    have h3 : 1 ≤ (s + 2) ^ b := Nat.one_le_pow b (s + 2) (by omega)
    have h4 : 4 ≤ (s + 2) ^ 2 := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left (by omega) 2)
    have h5 : 4 * (s + 2) ^ b ≤ (s + 2) ^ 2 * (s + 2) ^ b := Nat.mul_le_mul_right _ h4
    have h6 : (s + 2) ^ 2 * (s + 2) ^ b = (s + 2) ^ (b + 2) := by
      rw [← pow_add, add_comm 2 b]
    omega
  calc ((s + 2) ^ b + 2) ^ a ≤ ((s + 2) ^ (b + 2)) ^ a := Nat.pow_le_pow_left h1 a
    _ = (s + 2) ^ ((b + 2) * a) := (pow_mul (s + 2) (b + 2) a).symm
    _ = (s + 2) ^ (a * (b + 2)) := by rw [mul_comm]

private lemma polyBd_mul_arg_le (a c s : ℕ) :
    polyBd a (c * s + c) ≤ polyBd (a * (c + 3)) s := by
  unfold polyBd
  have hU2 : 2 ≤ s + 2 := by omega
  have hcU : c + 2 ≤ (s + 2) ^ (c + 2) := by
    have h2 : ∀ m : ℕ, m + 2 ≤ 2 ^ (m + 2) := fun m => by
      induction m with
      | zero => decide
      | succ r ih => rw [pow_succ]; omega
    exact le_trans (h2 c) (Nat.pow_le_pow_left hU2 (c + 2))
  have harg : c * s + c + 2 ≤ (s + 2) ^ (c + 3) := by
    have h1 : c * s + c + 2 ≤ (c + 2) * (s + 2) := by nlinarith
    calc c * s + c + 2 ≤ (c + 2) * (s + 2) := h1
      _ ≤ (s + 2) ^ (c + 2) * (s + 2) := Nat.mul_le_mul_right _ hcU
      _ = (s + 2) ^ (c + 3) := (pow_succ (s + 2) (c + 2)).symm
  calc (c * s + c + 2) ^ a ≤ ((s + 2) ^ (c + 3)) ^ a := Nat.pow_le_pow_left harg a
    _ = (s + 2) ^ ((c + 3) * a) := (pow_mul (s + 2) (c + 3) a).symm
    _ = (s + 2) ^ (a * (c + 3)) := by rw [mul_comm]

private lemma polyBd_pow_le (a e s : ℕ) :
    polyBd a ((s + 2) ^ e) ≤ polyBd (a * (e + 2)) s :=
  t12_polyBd_comp_le a e s

private lemma two_pow_qOf_le_pow_4096 {N p : ℕ} (hN : 2 ≤ N) :
    2 ^ Upper.qOf N ≤ (N + p + 2) ^ 4096 := by
  have h2q : 2 ^ Upper.qOf N ≤ 2 ^ 4095 * N := Upper.two_pow_qOf_le (by omega)
  have h2_4095 : 2 ^ 4095 ≤ (N + p + 2) ^ 4095 := Nat.pow_le_pow_left (by omega) 4095
  calc 2 ^ Upper.qOf N ≤ 2 ^ 4095 * N := h2q
    _ ≤ (N + p + 2) ^ 4095 * (N + p + 2) := Nat.mul_le_mul h2_4095 (by omega)
    _ = (N + p + 2) ^ 4096 := (pow_succ (N + p + 2) 4095).symm

private lemma bitLen_theorem12InputVal_poly (N p : ℕ) (M : DyadicMat N) :
    (compileInputVal N p M).bitLen ≤ polyBd 4 (N + p + M.maxBitLen) := by
  set S := N + p + M.maxBitLen
  have h1 := bitLen_theorem12InputVal_le N p M
  have hNp : N + p ≤ S := by omega
  have hN' : N ≤ S := by omega
  have hM' : M.maxBitLen ≤ S := by omega
  have hnn : N * N ≤ S * S := Nat.mul_le_mul hN' hN'
  have hmul : N * N * (3 * M.maxBitLen + 8) ≤ S * S * (3 * S + 8) :=
    Nat.mul_le_mul hnn (by omega)
  change (theorem12InputVal N p M).bitLen ≤ polyBd 4 S
  unfold polyBd; nlinarith [sq_nonneg S, mul_self_nonneg (S + 2)]

private lemma mul_pow_4096_le_4097 {a b : ℕ} (h : a ≤ b) : a * b ^ 4096 ≤ b ^ 4097 := calc
  a * b ^ 4096 ≤ b * b ^ 4096 := Nat.mul_le_mul_right (b ^ 4096) h
  _ = b ^ 4097 := (pow_succ' b 4096).symm

private lemma t12_stage1_spec {N p kSetupOut : ℕ} {M : DyadicMat N}
    (hN : 2 ≤ N) (hp : 1 ≤ p)
    (hSetupOut : ∀ x : t12Ctx.X,
      (Val.arr [valOfNat (Upper.qOf x.N), valOfNat (Upper.kOf x.p),
        valOfNat (2 ^ (Upper.kOf x.p + 1)), valOfDyadicMat (initTargetD x.N x.p x.M),
        pubVal (mkPublicLevelData (le_max_left 4095 (Nat.clog 2 x.N)))]).bitLen ≤
        polyBd kSetupOut (t12Ctx.size x)) :
    let q := Upper.qOf N
    let hq : 4095 ≤ q := le_max_left _ _
    let k := Upper.kOf p
    let P := 2 ^ (k + 1)
    let A₀ := initTargetD N p M
    let pub := mkPublicLevelData hq
    let S_tot := N + p + M.maxBitLen
    let B_b := polyBd kSetupOut S_tot
    let B_s1 :=
      (2 + polyBd 4 S_tot + polyBd genSetupBundle.k S_tot + B_b) +
      5 * (2 * B_b + 12) + (10 * B_b + 30) + 20
    DetSpec progStage1Def
      (fun e => e 0 = compileInputVal N p M)
      (fun _ e =>
        e 3 = valOfNat q ∧ e 4 = valOfNat k ∧ e 5 = valOfNat P ∧
        e 6 = valOfDyadicMat A₀ ∧ e 7 = pubVal pub ∧
        e 13 = valOfTriple (valOfNat q) (valOfNat P) (valOfDyadicMat A₀))
      (fun _ => B_s1) := by
  intro q hq k P A₀ pub S_tot B_b B_s1
  let t12Arg : T12Arg := ⟨N, p, M, hN, hp⟩
  set bundleVal : Val := Val.arr [
    valOfNat q, valOfNat k, valOfNat P, valOfDyadicMat A₀, pubVal pub]
  have hBundle_bl : bundleVal.bitLen ≤ B_b := hSetupOut t12Arg
  have hq_bl : (valOfNat q).bitLen ≤ bundleVal.bitLen := by
    simp only [bundleVal, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]; omega
  have hP_bl : (valOfNat P).bitLen ≤ bundleVal.bitLen := by
    simp only [bundleVal, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]; omega
  have hA0_bl : (valOfDyadicMat A₀).bitLen ≤ bundleVal.bitLen := by
    simp only [bundleVal, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]; omega
  have hIn_bl : (compileInputVal N p M).bitLen ≤ polyBd 4 S_tot :=
    bitLen_theorem12InputVal_poly N p M
  have h1 : DetSpec (callProg genSetupBundle.prog 0 2 16)
      (fun e => e 0 = compileInputVal N p M)
      (fun _ e => e 2 = bundleVal)
      (fun _ => 2 + polyBd 4 S_tot + polyBd genSetupBundle.k S_tot + B_b) :=
    detSpec_weaken (callProg_spec (genSetupBundle.spec t12Arg) 0 2 16)
      (fun _ h => h) (fun _ _ _ hp _ => hp.1)
      (fun _ _ => by
        change 2 + (compileInputVal N p M).bitLen + polyBd genSetupBundle.k S_tot + bundleVal.bitLen ≤
          2 + polyBd 4 S_tot + polyBd genSetupBundle.k S_tot + B_b
        omega)
  have hGet : ∀ (dst idx : ℕ) (v : Val),
      (idx = 0 ∧ v = valOfNat q) ∨ (idx = 1 ∧ v = valOfNat k) ∨
      (idx = 2 ∧ v = valOfNat P) ∨ (idx = 3 ∧ v = valOfDyadicMat A₀) ∨
      (idx = 4 ∧ v = pubVal pub) →
      DetSpec (.assign dst (.get (.var 2) (.const idx)))
        (fun e => e 2 = bundleVal)
        (fun e e' => e' = envSet e dst v)
        (fun _ => 2 * B_b + 12) := fun dst idx v hIdx =>
    detSpec_assign_const dst (.get (.var 2) (.const idx)) _ (fun _ => v) (2 * B_b + 12)
      (fun e h2 => by
        rcases hIdx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [evalExpr, h2, bundleVal])
      (fun e h2 => by
        have hsz : idx.size ≤ 3 := by
          rcases hIdx with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
        have hbl : (Val.arr [valOfNat q, valOfNat k, valOfNat P, valOfDyadicMat A₀, pubVal pub]).bitLen =
            bundleVal.bitLen := rfl
        rcases hIdx with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          (simp only [evalExpr, h2, bundleVal, Val.bitLen_int, Int.natAbs_natCast,
            Int.toNat_natCast, hbl]
           change _ ≤ 2 * B_b + 12; omega))
  have g3 := hGet 3 0 (valOfNat q) (Or.inl ⟨rfl, rfl⟩)
  have g4 := hGet 4 1 (valOfNat k) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have g5 := hGet 5 2 (valOfNat P) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have g6 := hGet 6 3 (valOfDyadicMat A₀) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have g7 := hGet 7 4 (pubVal pub) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have g13 : DetSpec (.assign 13 (eTriple (.var 3) (.var 5) (.var 6)))
      (fun e => e 3 = valOfNat q ∧ e 4 = valOfNat k ∧ e 5 = valOfNat P ∧
        e 6 = valOfDyadicMat A₀ ∧ e 7 = pubVal pub)
      (fun _ e' => e' 3 = valOfNat q ∧ e' 4 = valOfNat k ∧ e' 5 = valOfNat P ∧
        e' 6 = valOfDyadicMat A₀ ∧ e' 7 = pubVal pub ∧
        e' 13 = valOfTriple (valOfNat q) (valOfNat P) (valOfDyadicMat A₀))
      (fun _ => 10 * B_b + 30) :=
    detSpec_weaken
      (detSpec_assign_const 13 (eTriple (.var 3) (.var 5) (.var 6)) _
        (fun _ => valOfTriple (valOfNat q) (valOfNat P) (valOfDyadicMat A₀))
        (10 * B_b + 30)
        (fun e ⟨h3, _, h5, h6, _⟩ => by
          have hv := (eTriple_eval e (.var 3) (.var 5) (.var 6)).1
          simpa [evalExpr, h3, h5, h6] using hv)
        (fun e ⟨h3, _, h5, h6, _⟩ => by
          have hc := (eTriple_eval e (.var 3) (.var 5) (.var 6)).2
          simp only [evalExpr, h3, h5, h6] at hc
          omega))
      (fun _ h => h)
      (fun e e' ⟨h3, h4, h5, h6, h7⟩ heq _ => by
        subst heq
        exact ⟨by simp [envSet_ne, h3], by simp [envSet_ne, h4], by simp [envSet_ne, h5],
          by simp [envSet_ne, h6], by simp [envSet_ne, h7], by simp [envSet_self]⟩)
      (fun _ _ => le_rfl)
  have c7 := detSpec_seq_const
    (detSpec_weaken g7
      (fun e (h : e 2 = bundleVal ∧ e 3 = valOfNat q ∧ e 4 = valOfNat k ∧
        e 5 = valOfNat P ∧ e 6 = valOfDyadicMat A₀) => h.1)
      (fun e e' h heq _ => by
        subst heq
        exact ⟨by simp [envSet_ne, h.2.1], by simp [envSet_ne, h.2.2.1],
          by simp [envSet_ne, h.2.2.2.1], by simp [envSet_ne, h.2.2.2.2], by simp [envSet_self]⟩)
      (fun _ _ => le_rfl))
    g13 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
  have c6 := detSpec_seq_const
    (detSpec_weaken g6
      (fun e (h : e 2 = bundleVal ∧ e 3 = valOfNat q ∧ e 4 = valOfNat k ∧ e 5 = valOfNat P) => h.1)
      (fun e e' h heq _ => by
        subst heq
        exact ⟨by simp [envSet_ne, h.1], by simp [envSet_ne, h.2.1],
          by simp [envSet_ne, h.2.2.1], by simp [envSet_ne, h.2.2.2], by simp [envSet_self]⟩)
      (fun _ _ => le_rfl))
    c7 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
  have c5 := detSpec_seq_const
    (detSpec_weaken g5
      (fun e (h : e 2 = bundleVal ∧ e 3 = valOfNat q ∧ e 4 = valOfNat k) => h.1)
      (fun e e' h heq _ => by
        subst heq
        exact ⟨by simp [envSet_ne, h.1], by simp [envSet_ne, h.2.1],
          by simp [envSet_ne, h.2.2], by simp [envSet_self]⟩)
      (fun _ _ => le_rfl))
    c6 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
  have c4 := detSpec_seq_const
    (detSpec_weaken g4
      (fun e (h : e 2 = bundleVal ∧ e 3 = valOfNat q) => h.1)
      (fun e e' h heq _ => by
        subst heq
        exact ⟨by simp [envSet_ne, h.1], by simp [envSet_ne, h.2], by simp [envSet_self]⟩)
      (fun _ _ => le_rfl))
    c5 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
  have c3 := detSpec_seq_const
    (detSpec_weaken g3 (fun _ h => h) (fun e e' h heq _ => by
      subst heq; exact ⟨by simp [envSet_ne, h], by simp [envSet_self]⟩)
      (fun _ _ => le_rfl))
    c4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
  exact detSpec_weaken (detSpec_seq_const h1 c3 (fun _ _ _ hp _ => hp)
    (fun _ _ _ _ _ hp _ _ => hp)) (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => by
    dsimp only [B_s1]; omega)

private lemma t12_stage35_spec (CS : CompiledSelect) {N p : ℕ} {M : DyadicMat N}
    (hN : 2 ≤ N) (hp : 1 ≤ p)
    {kPubOut kReordOut kWAOut k_xs k_sel_in k_sel_cost k_wa_sz k_y k_all : ℕ}
    (hPub_bl : (pubVal (mkPublicLevelData (le_max_left 4095 (Nat.clog 2 N)))).bitLen ≤
      polyBd (kPubOut * 4098) (N + p))
    (hReordOut : ∀ x : reorderCtx.X,
      (valOfFinVec _root_.id fun idx : Fin (2 ^ (x.1 + 1)) =>
        x.2 ⟨progIdxOfFin x.1 idx.1, progIdxOfFin_lt x.1 idx.1⟩).bitLen ≤
      polyBd kReordOut (reorderCtx.size x))
    (hWAOut : ∀ x : wrapAmpCtx.X,
      (Val.arr [valOfNat x.q, valOfNat (ampA_sz (Round.concWork x.q) x.k),
        valOfNat (ampT_sz (Round.concWork x.q) x.k x.t),
        descVal ((wrapAmpDesc x.D_sel).map (eAmpGW x.q (Round.concWork x.q) x.k x.t))]).bitLen ≤
      polyBd kWAOut (wrapAmpCtx.size x))
    (hXs_poly : ∀ xs : Fin (2 ^ (Upper.kOf p + 1)) →
      Round.FDesc (polyWalshFamC (Upper.qOf N)) (Depth.kk (Upper.qOf N) + 1),
      (valOfFinVec (valOfFDesc (Depth.kk (Upper.qOf N) + 1)) xs).bitLen ≤ polyBd k_xs (N + p))
    (hk_xs_ge : 10 ≤ k_xs)
    (hk_sel_in : max (kPubOut * 4098) k_xs + 1 ≤ k_sel_in)
    (hk_sel_cost : CS.k_emit * 4099 ≤ k_sel_cost)
    (hk_wa_sz : max k_sel_in k_sel_cost + (⌈CS.C_sel⌉₊ + 1) + 4152 ≤ k_wa_sz)
    (hk_y : kWAOut * (k_wa_sz + 2) ≤ k_y)
    (hk_all_y : k_y ≤ k_all)
    (hk_all_eval : k_eval * (k_y + 2) ≤ k_all) :
    let q := Upper.qOf N
    let hq : 4095 ≤ q := le_max_left _ _
    let k := Upper.kOf p
    let P := 2 ^ (k + 1)
    let A₀ := initTargetD N p M
    let pub := mkPublicLevelData hq
    let S_np := N + p
    let M_sel := max 2 (stmtMaxReg CS.emit)
    let L_xs_max := polyBd k_xs S_np
    let L_sel_in := polyBd k_sel_in S_np
    let B_sel_cost := polyBd k_sel_cost S_np
    let L_sel_out := L_sel_in + 2 * B_sel_cost
    let B_wa_sz := polyBd k_wa_sz S_np
    let L_y_max := polyBd k_y S_np
    let B_s35 :=
      (6 * L_xs_max + 20) +
      (2 + (L_xs_max + 2 * S_np + 20) + polyBd genReorderArr.k (P + L_xs_max) +
        polyBd kReordOut (P + L_xs_max)) +
      (16 * L_sel_in + 60) +
      (3 * M_sel + 4 + L_sel_in + B_sel_cost + L_sel_out) +
      2 * (2 * L_sel_out + 12) +
      (16 * B_wa_sz + 40) +
      (2 + (B_wa_sz + 20) + polyBd genWrapAmpDesc.k B_wa_sz + L_y_max) + 60
    DetSpec (progStage35Def CS)
      (fun e => e 3 = valOfNat q ∧ e 4 = valOfNat k ∧ e 7 = pubVal pub ∧
        ∃ xs : Fin P → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1),
          e 8 = valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs ∧
          ∀ i : Fin P,
            ‖Precision.progBlock (finUnitC (xs i)) -
              Precision.resid (A₀.toOpFin q)
                (fun j => if hj : j < P then Precision.progBlock (finUnitC (xs ⟨j, hj⟩)) else 0)
                i.1‖ ≤ Precision.cRad / 4)
      (fun _ e' =>
        ∃ d : CompilerOutput N,
          e' 1 = outputVal d ∧
          (e' 1).bitLen ≤ polyBd k_all S_np ∧
          d.desc.numSites ≤ polyBd k_all S_np ∧
          (∀ fr : FullRecord d.desc,
            BitWhile.Runs evalFullRecordProg (fullReqVal (e' 1) fr) (gateListsVal fr.allActions)
              (polyBd k_all S_np)) ∧
          ∃ (V : Op (Fin d.n ⊕ Fin d.A_sz))
            (hi : Implements d.desc.circ (cleanEmb (Fin d.n ⊕ Fin d.A_sz) (Fin d.T_sz)) V),
            ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
              ∃ hd : DiamondLE (V * dataEmb N d.n (Fin d.A_sz))
                  (dataEmb N d.n (Fin d.A_sz) * U) ((1 / 2 : ℝ) ^ p),
                SimBounds (K_theorem12 CS) p
                  ⟨d.n, Fin d.A_sz, Fin d.T_sz, d.desc.circ, V, d.dim_le, hi, hd⟩)
      (fun _ => B_s35) := by
  intro q hq k P A₀ pub S_np M_sel L_xs_max L_sel_in B_sel_cost L_sel_out B_wa_sz L_y_max B_s35
  intro e₀ ⟨he3, he4, he7, xs_raw, he8, hAcc⟩
  have hNq : N ≤ 2 ^ q := Upper.le_two_pow_qOf N
  have hP_le : P ≤ 8 * p := Upper.two_pow_kOf_le hp
  have hq_le : q ≤ 4095 + N := by
    have := clog2_le_self N; dsimp only [q, Upper.qOf]; omega
  have hk_le : k ≤ p + 3 := by
    have := clog2_le_self (p + 3); dsimp only [k, Upper.kOf]; omega
  have h2q_pow_np : 2 ^ q ≤ (S_np + 2) ^ 4096 := two_pow_qOf_le_pow_4096 hN
  have hP_pow_np : P ≤ (S_np + 2) ^ 3 := by
    have h8 : 8 ≤ (S_np + 2) ^ 2 := le_trans (by decide : 8 ≤ 5 ^ 2) (Nat.pow_le_pow_left (by dsimp only [S_np]; omega) 2)
    calc P ≤ 8 * p := hP_le
      _ ≤ (S_np + 2) ^ 2 * (S_np + 2) := Nat.mul_le_mul h8 (by dsimp only [S_np]; omega)
      _ = (S_np + 2) ^ 3 := (pow_succ (S_np + 2) 2).symm
  let C_nat : ℕ := ⌈CS.C_sel⌉₊ + 1
  let xs_vals : Fin P → Val := fun i => valOfFDesc (Depth.kk q + 1) (xs_raw i)
  have he8' : e₀ 8 = valOfFinVec _root_.id xs_vals := by
    rw [he8]; simp [valOfFinVec, valOfList, Function.comp_def, xs_vals]
  have hxs_len : (valOfFinVec _root_.id xs_vals).bitLen ≤ L_xs_max := by
    have : valOfFinVec _root_.id xs_vals = valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs_raw := by
      simp [valOfFinVec, valOfList, Function.comp_def, xs_vals]
    rw [this]; exact hXs_poly xs_raw
  let rArg : reorderCtx.X := ⟨k, xs_vals⟩
  have hrSz : reorderCtx.size rArg ≤ P + L_xs_max := by
    dsimp only [reorderCtx, rArg]; omega
  let xs_sel : Bits (Fin (k + 1)) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1) :=
    fun y => xs_raw ⟨Block.progIdx y, progIdx_lt_two_pow y⟩
  have hReordOut_eq :
      valOfFinVec _root_.id (fun idx : Fin P => xs_vals ⟨progIdxOfFin k idx.1, progIdxOfFin_lt k idx.1⟩) =
      valOfFinVec (valOfFDesc (Depth.kk q + 1)) (xs_sel ∘ Prop21.bitsEquivFin (k + 1)) := by
    simp only [valOfFinVec, valOfList, List.map_id, List.map_ofFn]
    congr 1; apply List.ext_getElem
    · simp [P]
    · intro i hi₁ hi₂
      simp only [List.getElem_ofFn, Function.comp_apply, id_eq, xs_vals, xs_sel]
      exact congrArg (valOfFDesc (Depth.kk q + 1))
        (congrArg xs_raw (Fin.ext (progIdx_bitsEquivFin_eq k ⟨i, by simpa [P] using hi₁⟩).symm))
  obtain ⟨t, D_sel, hNoCross, hSelRuns, hSelElem, hSelImp, hSelTof, hSelWid, hSelOps⟩ :=
    CS.spec q hq (k + 1) xs_sel pub (mkPublicLevelData_valid hq)
      (fun j hj hu => by simp [pub, mkPublicLevelData, not_le.2 hu])
  have hSelIn_bl : (selInputVal q (k + 1) xs_sel pub).bitLen ≤ L_sel_in := by
    have hq_b : (valOfNat q).bitLen ≤ q + 2 := by
      have := nat_size_le_self q; simp [bitLen_valOfNat]; omega
    have hk1_b : (valOfNat (k + 1)).bitLen ≤ k + 3 := by
      have := nat_size_le_self (k + 1); simp [bitLen_valOfNat]; omega
    have hre_b : (valOfFinVec (valOfFDesc (Depth.kk q + 1)) (xs_sel ∘ Prop21.bitsEquivFin (k + 1))).bitLen ≤
        L_xs_max := hXs_poly (xs_sel ∘ Prop21.bitsEquivFin (k + 1))
    have hsel_eq : (selInputVal q (k + 1) xs_sel pub).bitLen =
        (valOfNat q).bitLen + (valOfNat (k + 1)).bitLen + 3 +
        ((valOfFinVec (valOfFDesc (Depth.kk q + 1)) (xs_sel ∘ Prop21.bitsEquivFin (k + 1))).bitLen +
          (pubVal pub).bitLen + 3) + 3 := by
      simp [selInputVal, bitLen_valOfPair]
    have hPub_bl' : (pubVal pub).bitLen ≤ polyBd (kPubOut * 4098) S_np := hPub_bl
    have hsum : (selInputVal q (k + 1) xs_sel pub).bitLen ≤
        (q + k + 14) + polyBd (kPubOut * 4098) S_np + L_xs_max := by
      omega
    have h1 : q + k + 14 ≤ 4200 + S_np := by dsimp only [S_np]; omega
    have h2 : 4200 + S_np ≤ polyBd 10 S_np := by
      have hU5 : 5 ≤ S_np + 2 := by dsimp only [S_np]; omega
      have h4200 : 4200 ≤ (S_np + 2) ^ 6 := le_trans (by decide : 4200 ≤ 5 ^ 6) (Nat.pow_le_pow_left hU5 6)
      have hS1 : S_np ≤ (S_np + 2) ^ 6 := le_trans (by omega) (Nat.le_self_pow (by decide) (S_np + 2))
      have h2p : 2 * (S_np + 2) ^ 6 ≤ (S_np + 2) ^ 10 := by
        have : 2 ≤ (S_np + 2) ^ 4 := le_trans (by decide : 2 ≤ 5 ^ 4) (Nat.pow_le_pow_left hU5 4)
        calc 2 * (S_np + 2) ^ 6 ≤ (S_np + 2) ^ 4 * (S_np + 2) ^ 6 := Nat.mul_le_mul_right _ this
          _ = (S_np + 2) ^ 10 := (pow_add _ 4 6).symm
      unfold polyBd; omega
    have h3 : polyBd 10 S_np + polyBd (kPubOut * 4098) S_np + polyBd k_xs S_np ≤ L_sel_in := by
      set E := max (kPubOut * 4098) k_xs
      have ha : polyBd 10 S_np ≤ polyBd E S_np := polyBd_mono_left (by dsimp only [E]; omega)
      have hb : polyBd (kPubOut * 4098) S_np ≤ polyBd E S_np := polyBd_mono_left (le_max_left _ _)
      have hc : polyBd k_xs S_np ≤ polyBd E S_np := polyBd_mono_left (le_max_right _ _)
      have h3E : 3 * (S_np + 2) ^ E ≤ (S_np + 2) ^ (E + 1) := by
        rw [pow_succ']; exact Nat.mul_le_mul_right _ (by dsimp only [S_np]; omega)
      calc polyBd 10 S_np + polyBd (kPubOut * 4098) S_np + polyBd k_xs S_np
          ≤ 3 * (S_np + 2) ^ E := by unfold polyBd at ha hb hc ⊢; omega
        _ ≤ (S_np + 2) ^ (E + 1) := h3E
        _ ≤ (S_np + 2) ^ k_sel_in := Nat.pow_le_pow_right (by omega) hk_sel_in
        _ = L_sel_in := rfl
    exact le_trans hsum (le_trans (by omega) h3)
  have hSelCost_le : polyBd CS.k_emit (2 ^ q + 2 ^ (k + 1)) ≤ B_sel_cost := by
    have harg : 2 ^ q + 2 ^ (k + 1) ≤ (S_np + 2) ^ 4097 := by
      have hP2 : 2 ^ (k + 1) ≤ (S_np + 2) ^ 4096 :=
        le_trans hP_pow_np (Nat.pow_le_pow_right (by omega) (by decide))
      have h2 : 2 * (S_np + 2) ^ 4096 ≤ (S_np + 2) ^ 4097 :=
        mul_pow_4096_le_4097 (by dsimp only [S_np]; omega)
      omega
    exact le_trans (le_trans (polyBd_mono_right harg) (polyBd_pow_le CS.k_emit 4097 S_np))
      (polyBd_mono_left hk_sel_cost)
  have hSelOut_bl : (valOfPair (valOfNat t) (descValOf (selWireIdx q (k + 1) t) D_sel)).bitLen ≤
      L_sel_out :=
    le_trans hSelRuns.bitLen_out_le_tight (by dsimp only [L_sel_out]; omega)
  have hDsel_bl : (descValOf (selWireIdx q (k + 1) t) D_sel).bitLen ≤ L_sel_out := by
    rw [bitLen_valOfPair] at hSelOut_bl; omega
  have hP1_r : (1 : ℝ) ≤ (P : ℝ) := by
    have : 1 ≤ P := Nat.one_le_two_pow; exact_mod_cast this
  have hsqrt_r : Real.sqrt (P : ℝ) ≤ (P : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by
      calc (P : ℝ) = (P : ℝ) * 1 := (mul_one _).symm
        _ ≤ (P : ℝ) * (P : ℝ) := mul_le_mul_of_nonneg_left hP1_r (by linarith)
        _ = (P : ℝ) ^ 2 := (sq _).symm⟩
  have hC_le : CS.C_sel ≤ (C_nat : ℝ) := by
    have := Nat.le_ceil CS.C_sel; dsimp only [C_nat]; push_cast; linarith
  have hSelWid_nat : Fintype.card ((Fin 2 ⊕ (Fin (k + 1) ⊕
      (Fin q ⊕ Fin (Round.concWork q)))) ⊕ Fin t) ≤ C_nat * (2 ^ q * P) := by
    have h1 : (Fintype.card ((Fin 2 ⊕ (Fin (k + 1) ⊕
        (Fin q ⊕ Fin (Round.concWork q)))) ⊕ Fin t) : ℝ) ≤
        (C_nat : ℝ) * ((2 : ℝ) ^ q * (P : ℝ)) := calc
      _ ≤ CS.C_sel * ((2 : ℝ) ^ q * Real.sqrt (2 ^ (k + 1))) := hSelWid
      _ ≤ (C_nat : ℝ) * ((2 : ℝ) ^ q * (P : ℝ)) := by
          have h2q0 : (0 : ℝ) ≤ (2 : ℝ) ^ q := pow_nonneg (by norm_num) q
          have hC0 : 0 ≤ (C_nat : ℝ) := Nat.cast_nonneg C_nat
          have hsq0 : 0 ≤ (2 : ℝ) ^ q * Real.sqrt (2 ^ (k + 1)) :=
            mul_nonneg h2q0 (Real.sqrt_nonneg _)
          exact mul_le_mul hC_le (mul_le_mul_of_nonneg_left (by simpa [P] using hsqrt_r) h2q0)
            hsq0 hC0
    exact_mod_cast h1
  have ht_le : t ≤ C_nat * (2 ^ q * P) := by
    have h1 : t ≤ Fintype.card ((Fin 2 ⊕ (Fin (k + 1) ⊕
        (Fin q ⊕ Fin (Round.concWork q)))) ⊕ Fin t) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    exact le_trans h1 hSelWid_nat
  have hcw_le : concWorkC q ≤ C_nat * (2 ^ q * P) := by
    rw [concWorkC_eq]
    have h1 : Round.concWork q ≤ Fintype.card ((Fin 2 ⊕ (Fin (k + 1) ⊕
        (Fin q ⊕ Fin (Round.concWork q)))) ⊕ Fin t) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    exact le_trans h1 hSelWid_nat
  let waArg : WrapAmpArg := ⟨q, hq, k, t, D_sel⟩
  have hwaSz_le : wrapAmpCtx.size waArg ≤ B_wa_sz := by
    set U := S_np + 2
    have hU5 : 5 ≤ U := by dsimp only [U, S_np]; omega
    have hU1 : 1 ≤ U := by omega
    have h2q_u : 2 ^ q ≤ U ^ 4096 := h2q_pow_np
    have hP_u : P ≤ U ^ 3 := hP_pow_np
    have hCn_u : C_nat ≤ U ^ C_nat := nat_le_polyBd_self C_nat S_np
    have ht_u : t ≤ U ^ (C_nat + 4099) := calc
      t ≤ C_nat * (2 ^ q * P) := ht_le
      _ ≤ U ^ C_nat * (U ^ 4096 * U ^ 3) := Nat.mul_le_mul hCn_u (Nat.mul_le_mul h2q_u hP_u)
      _ = U ^ (C_nat + 4099) := by rw [← pow_add, ← pow_add]
    have hw_u : concWorkC q ≤ U ^ (C_nat + 4099) := calc
      concWorkC q ≤ C_nat * (2 ^ q * P) := hcw_le
      _ ≤ U ^ C_nat * (U ^ 4096 * U ^ 3) := Nat.mul_le_mul hCn_u (Nat.mul_le_mul h2q_u hP_u)
      _ = U ^ (C_nat + 4099) := by rw [← pow_add, ← pow_add]
    have hq_u' : q ≤ U ^ 4096 := le_trans (le_of_lt Nat.lt_two_pow_self) h2q_u
    have h2k_u : 2 ^ k ≤ U ^ 3 := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hP_u
    set E := max k_sel_in k_sel_cost + C_nat + 4150
    have hE1 : C_nat + 4099 ≤ E := by dsimp only [E]; omega
    have hE2 : 4096 ≤ E := by omega
    have hE3 : k_sel_in ≤ E := by dsimp only [E]; omega
    have hE4 : k_sel_cost ≤ E := by dsimp only [E]; omega
    have hsum : q + concWorkC q + 2 ^ k + t +
        (descValOf (selWireIdx q (k + 1) t) D_sel).bitLen ≤ 7 * U ^ E := by
      have a1 : q ≤ U ^ E := le_trans hq_u' (Nat.pow_le_pow_right hU1 hE2)
      have a2 : concWorkC q ≤ U ^ E := le_trans hw_u (Nat.pow_le_pow_right hU1 hE1)
      have a3 : 2 ^ k ≤ U ^ E := le_trans h2k_u (Nat.pow_le_pow_right hU1 (by omega))
      have a4 : t ≤ U ^ E := le_trans ht_u (Nat.pow_le_pow_right hU1 hE1)
      have a5 : L_sel_in ≤ U ^ E := Nat.pow_le_pow_right hU1 hE3
      have a6 : B_sel_cost ≤ U ^ E := Nat.pow_le_pow_right hU1 hE4
      omega
    have h7 : 7 ≤ U ^ 2 := le_trans (by decide : 7 ≤ 5 ^ 2) (Nat.pow_le_pow_left hU5 2)
    calc wrapAmpCtx.size waArg
        = q + concWorkC q + 2 ^ k + t + (descValOf (selWireIdx q (k + 1) t) D_sel).bitLen := rfl
      _ ≤ 7 * U ^ E := hsum
      _ ≤ U ^ 2 * U ^ E := Nat.mul_le_mul_right _ h7
      _ = U ^ (E + 2) := by rw [← pow_add, add_comm]
      _ ≤ U ^ k_wa_sz := Nat.pow_le_pow_right hU1 (by dsimp only [E, C_nat]; omega)
      _ = B_wa_sz := rfl
  let d : CompilerOutput N :=
    ⟨q, ampA_sz (Round.concWork q) k, ampT_sz (Round.concWork q) k t, hNq,
      (wrapAmpDesc D_sel).map (eAmpGW q (Round.concWork q) k t)⟩
  have hOut_bl_y : (outputVal d).bitLen ≤ L_y_max := by
    have h1 : (outputVal d).bitLen ≤ polyBd kWAOut (wrapAmpCtx.size waArg) := hWAOut waArg
    exact le_trans (le_trans (le_trans h1 (polyBd_mono_right hwaSz_le))
      (t12_polyBd_comp_le kWAOut k_wa_sz S_np)) (polyBd_mono_left hk_y)
  have hPost_d :
      ∃ d' : CompilerOutput N,
        outputVal d = outputVal d' ∧
        (outputVal d).bitLen ≤ polyBd k_all S_np ∧
        d'.desc.numSites ≤ polyBd k_all S_np ∧
        (∀ fr : FullRecord d'.desc,
          BitWhile.Runs evalFullRecordProg (fullReqVal (outputVal d) fr) (gateListsVal fr.allActions)
            (polyBd k_all S_np)) ∧
        ∃ (V : Op (Fin d'.n ⊕ Fin d'.A_sz))
          (hi : Implements d'.desc.circ (cleanEmb (Fin d'.n ⊕ Fin d'.A_sz) (Fin d'.T_sz)) V),
          ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
            ∃ hd : DiamondLE (V * dataEmb N d'.n (Fin d'.A_sz))
                (dataEmb N d'.n (Fin d'.A_sz) * U) ((1 / 2 : ℝ) ^ p),
              SimBounds (K_theorem12 CS) p
                ⟨d'.n, Fin d'.A_sz, Fin d'.T_sz, d'.desc.circ, V, d'.dim_le, hi, hd⟩ := by
    have hy_all : (outputVal d).bitLen ≤ polyBd k_all S_np :=
      le_trans hOut_bl_y (polyBd_mono_left hk_all_y)
    have hsites : d.desc.numSites ≤ polyBd k_all S_np :=
      le_trans (numSites_le_bitLen_descValOf _ d.desc)
        (le_trans (bitLen_descVal_le_outputVal d) hy_all)
    have heval : ∀ fr : FullRecord d.desc,
        BitWhile.Runs evalFullRecordProg (fullReqVal (outputVal d) fr)
          (gateListsVal fr.allActions) (polyBd k_all S_np) := fun fr =>
      (evalFullRecordProg_spec d fr).mono (le_trans (polyBd_mono_right hOut_bl_y)
        (le_trans (t12_polyBd_comp_le k_eval k_y S_np) (polyBd_mono_left hk_all_eval)))
    have hCircEq_d : ((wrapAmpDesc D_sel).map (eAmpGW q (Round.concWork q) k t)).circ =
        (Amp.cAmp D_sel.circ).map (eAmpGW q (Round.concWork q) k t) :=
      (CircuitDesc.circ_map (eAmpGW q (Round.concWork q) k t).injective _).trans
        (by rw [wrapAmpDesc_circ hNoCross])
    obtain ⟨hi, hall⟩ := implements_and_diamond_eAmpGW hNq (Upper.le_two_pow_kOf p) A₀
      (fun U hU hNear => (initTargetD_bounds hU hNear).2) xs_raw hAcc D_sel
      ((wrapAmpDesc D_sel).map (eAmpGW q (Round.concWork q) k t)) hCircEq_d hSelImp
    refine ⟨d, rfl, hy_all, hsites, heval, _, hi, fun U hU hNear => ?_⟩
    exact ⟨hall U hU hNear, simBounds_of_sel_counts CS hN hp hNq (by dsimp only [q, Upper.qOf]; omega)
      (Upper.two_pow_qOf_le_aConst (by omega))
      (by exact_mod_cast Upper.two_pow_kOf_le hp)
      (by exact_mod_cast Upper.le_two_pow_kOf p)
      D_sel ((wrapAmpDesc D_sel).map (eAmpGW q (Round.concWork q) k t)) hCircEq_d
      hSelElem hSelTof hSelWid hSelOps _ hi (hall U hU hNear)⟩
  have hq_b_np : (valOfNat q).bitLen ≤ B_wa_sz := by
    have h1 : (valOfNat q).bitLen ≤ q + 2 := by
      have := nat_size_le_self q; simp [bitLen_valOfNat]; omega
    have h3 : 4 ≤ (descValOf (selWireIdx q (k + 1) t) D_sel).bitLen := bitLen_descValOf_pos _ _
    have h4 : q + 2 ≤ wrapAmpCtx.size waArg := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; dsimp only [wrapAmpCtx, waArg]; omega
    omega
  have hk_b_np : (valOfNat k).bitLen ≤ B_wa_sz := by
    have h1 : (valOfNat k).bitLen ≤ k + 2 := by
      have := nat_size_le_self k; simp [bitLen_valOfNat]; omega
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    have h3 : 4 ≤ (descValOf (selWireIdx q (k + 1) t) D_sel).bitLen := bitLen_descValOf_pos _ _
    have h4 : k + 2 ≤ wrapAmpCtx.size waArg := by dsimp only [wrapAmpCtx, waArg]; omega
    omega
  have ht_b_np : (valOfNat t).bitLen ≤ B_wa_sz := by
    have h1 : (valOfNat t).bitLen ≤ t + 2 := by
      have := nat_size_le_self t; simp [bitLen_valOfNat]; omega
    have h3 : 4 ≤ (descValOf (selWireIdx q (k + 1) t) D_sel).bitLen := bitLen_descValOf_pos _ _
    have h4 : t + 2 ≤ wrapAmpCtx.size waArg := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; dsimp only [wrapAmpCtx, waArg]; omega
    omega
  have hDsel_b_wa : (descValOf (selWireIdx q (k + 1) t) D_sel).bitLen ≤ B_wa_sz := by
    have : (descValOf (selWireIdx q (k + 1) t) D_sel).bitLen ≤ wrapAmpCtx.size waArg := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; dsimp only [wrapAmpCtx, waArg]; omega
    omega
  have hk_b_xs : (valOfNat k).bitLen ≤ L_xs_max := by
    have h1 : (valOfNat k).bitLen ≤ k + 2 := by
      have := nat_size_le_self k; simp [bitLen_valOfNat]; omega
    have h2 : k + 2 ≤ S_np + 5 := by dsimp only [S_np]; omega
    have h3 : S_np + 5 ≤ (S_np + 2) ^ 2 := by
      have : 5 ≤ S_np + 2 := by dsimp only [S_np]; omega
      calc S_np + 5 ≤ 2 * (S_np + 2) := by omega
        _ ≤ (S_np + 2) * (S_np + 2) := Nat.mul_le_mul_right _ (by omega)
        _ = (S_np + 2) ^ 2 := (sq _).symm
    have h4 : (S_np + 2) ^ 2 ≤ L_xs_max :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have p1 : DetSpec (.assign 13 (ePair (.var 4) (.var 8)))
      (fun e => e 3 = valOfNat q ∧ e 4 = valOfNat k ∧ e 7 = pubVal pub ∧
        e 8 = valOfFinVec _root_.id xs_vals)
      (fun _ e => e 3 = valOfNat q ∧ e 4 = valOfNat k ∧ e 7 = pubVal pub ∧
        e 13 = reorderCtx.input rArg)
      (fun _ => 6 * L_xs_max + 20) :=
    detSpec_weaken (detSpec_assign_const 13 (ePair (.var 4) (.var 8)) _
      (fun _ => reorderCtx.input rArg) (6 * L_xs_max + 20)
      (fun e ⟨_, h4, _, h8⟩ => by
        have hv := (ePair_eval e (.var 4) (.var 8)).1
        simpa [evalExpr, h4, h8, reorderCtx, rArg] using hv)
      (fun e ⟨_, h4, _, h8⟩ => by
        have hc := (ePair_eval e (.var 4) (.var 8)).2
        simp only [evalExpr, h4, h8] at hc; omega))
      (fun _ h => h)
      (fun e e' ⟨h3, h4, h7, _⟩ heq _ => by
        subst heq
        exact ⟨by simp [envSet_ne, h3], by simp [envSet_ne, h4], by simp [envSet_ne, h7],
          by simp [envSet_self]⟩)
      (fun _ _ => le_rfl)
  have p2 : DetSpec (callProg genReorderArr.prog 13 9 16)
      (fun e => e 3 = valOfNat q ∧ e 4 = valOfNat k ∧ e 7 = pubVal pub ∧
        e 13 = reorderCtx.input rArg)
      (fun _ e => e 3 = valOfNat q ∧ e 4 = valOfNat k ∧ e 7 = pubVal pub ∧
        e 9 = valOfFinVec (valOfFDesc (Depth.kk q + 1)) (xs_sel ∘ Prop21.bitsEquivFin (k + 1)))
      (fun _ => 2 + (L_xs_max + 2 * S_np + 20) +
        polyBd genReorderArr.k (P + L_xs_max) + polyBd kReordOut (P + L_xs_max)) :=
    detSpec_weaken
      (callProg_frame (genReorderArr.spec rArg) 13 9 16
        (fun e => e 3 = valOfNat q ∧ e 4 = valOfNat k ∧ e 7 = pubVal pub)
        (fun e e' hfr ⟨h3, h4, h7⟩ =>
          ⟨by rw [hfr 3 (by omega) (by omega), h3],
           by rw [hfr 4 (by omega) (by omega), h4],
           by rw [hfr 7 (by omega) (by omega), h7]⟩))
      (fun _ ⟨h3, h4, h7, h13⟩ => ⟨h13, h3, h4, h7⟩)
      (fun _ _ _ ⟨h9, h3, h4, h7⟩ _ => ⟨h3, h4, h7, hReordOut_eq ▸ h9⟩)
      (fun _ _ => by
        have hin : (reorderCtx.input rArg).bitLen ≤ L_xs_max + 2 * S_np + 20 := by
          have hk_s : (valOfNat k).bitLen ≤ k + 2 := by
            have := nat_size_le_self k; simp [bitLen_valOfNat]; omega
          simp only [reorderCtx, rArg, bitLen_valOfPair]; dsimp only [S_np]; omega
        have hc1 : polyBd genReorderArr.k (reorderCtx.size rArg) ≤
            polyBd genReorderArr.k (P + L_xs_max) := polyBd_mono_right hrSz
        have hc2 : (valOfFinVec _root_.id (fun idx : Fin (2 ^ (rArg.1 + 1)) =>
            rArg.2 ⟨progIdxOfFin rArg.1 idx.1, progIdxOfFin_lt rArg.1 idx.1⟩)).bitLen ≤
            polyBd kReordOut (P + L_xs_max) :=
          le_trans (hReordOut rArg) (polyBd_mono_right hrSz)
        omega)
  have p3 : DetSpec
      (.assign 13 (ePair (ePair (.var 3) (.add (.var 4) (.const 1))) (ePair (.var 9) (.var 7))))
      (fun e => e 3 = valOfNat q ∧ e 4 = valOfNat k ∧ e 7 = pubVal pub ∧
        e 9 = valOfFinVec (valOfFDesc (Depth.kk q + 1)) (xs_sel ∘ Prop21.bitsEquivFin (k + 1)))
      (fun _ e => e 3 = valOfNat q ∧ e 4 = valOfNat k ∧
        e 13 = selInputVal q (k + 1) xs_sel pub)
      (fun _ => 16 * L_sel_in + 60) :=
    detSpec_weaken (detSpec_assign_const 13
      (ePair (ePair (.var 3) (.add (.var 4) (.const 1))) (ePair (.var 9) (.var 7))) _
      (fun _ => selInputVal q (k + 1) xs_sel pub) (16 * L_sel_in + 60)
      (fun e ⟨h3, h4, h7, h9⟩ => by
        have h1 := (ePair_eval e (.var 3) (.add (.var 4) (.const 1))).1
        have h2 := (ePair_eval e (.var 9) (.var 7)).1
        have h3p := (ePair_eval e (ePair (.var 3) (.add (.var 4) (.const 1)))
          (ePair (.var 9) (.var 7))).1
        rw [h3p, h1, h2]
        simp only [evalExpr, h3, h4, h7, h9, selInputVal, valOfNat, Int.natCast_add, Nat.cast_one])
      (fun e ⟨h3, h4, h7, h9⟩ => by
        have h1 := ePair_eval e (.var 3) (.add (.var 4) (.const 1))
        have h2 := ePair_eval e (.var 9) (.var 7)
        have h3p := ePair_eval e (ePair (.var 3) (.add (.var 4) (.const 1)))
          (ePair (.var 9) (.var 7))
        have h1s : (1 : ℕ).size = 1 := nat_size_one
        have hadd_v : (evalExpr e (.add (.var 4) (.const 1))).1 = valOfNat (k + 1) := by
          simp [evalExpr, h4, valOfNat]
        have hadd_c : (evalExpr e (.add (.var 4) (.const 1))).2 ≤
            (valOfNat k).bitLen + (valOfNat (k + 1)).bitLen + 10 := by
          simp only [evalExpr, h4, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
            Int.natAbs_one, h1s]
          have : k.size ≤ (k + 1).size := Nat.size_le_size (by omega)
          omega
        have hq_sel : (valOfNat q).bitLen ≤ L_sel_in := by
          simp only [selInputVal, bitLen_valOfPair] at hSelIn_bl; omega
        have hk1_sel : (valOfNat (k + 1)).bitLen ≤ L_sel_in := by
          simp only [selInputVal, bitLen_valOfPair] at hSelIn_bl; omega
        have hk_sel : (valOfNat k).bitLen ≤ L_sel_in := by
          have : k.size ≤ (k + 1).size := Nat.size_le_size (by omega)
          simp only [bitLen_valOfNat] at hk1_sel ⊢; omega
        have hxs_sel : (valOfFinVec (valOfFDesc (Depth.kk q + 1))
            (xs_sel ∘ Prop21.bitsEquivFin (k + 1))).bitLen ≤ L_sel_in := by
          simp only [selInputVal, bitLen_valOfPair] at hSelIn_bl; omega
        have hpub_sel : (pubVal pub).bitLen ≤ L_sel_in := by
          simp only [selInputVal, bitLen_valOfPair] at hSelIn_bl; omega
        have h3v : (evalExpr e (.var 3)).1 = valOfNat q := by simp [evalExpr, h3]
        have h3c0 : (evalExpr e (.var 3)).2 = (valOfNat q).bitLen := by simp [evalExpr, h3]
        have h7v : (evalExpr e (.var 7)).1 = pubVal pub := by simp [evalExpr, h7]
        have h7c0 : (evalExpr e (.var 7)).2 = (pubVal pub).bitLen := by simp [evalExpr, h7]
        have h9v : (evalExpr e (.var 9)).1 =
            valOfFinVec (valOfFDesc (Depth.kk q + 1)) (xs_sel ∘ Prop21.bitsEquivFin (k + 1)) := by
          simp [evalExpr, h9]
        have h9c0 : (evalExpr e (.var 9)).2 =
            (valOfFinVec (valOfFDesc (Depth.kk q + 1)) (xs_sel ∘ Prop21.bitsEquivFin (k + 1))).bitLen := by
          simp [evalExpr, h9]
        have h1v := h1.1; have h1c := h1.2
        have h2v := h2.1; have h2c := h2.2
        have h3c := h3p.2
        rw [h3v, hadd_v] at h1v h1c
        rw [h3c0] at h1c
        rw [h9v, h7v] at h2v h2c
        rw [h9c0, h7c0] at h2c
        rw [h1v, h2v, h1c, h2c] at h3c
        have hp1_bl : (valOfPair (valOfNat q) (valOfNat (k + 1))).bitLen ≤ L_sel_in := by
          simp only [selInputVal, bitLen_valOfPair] at hSelIn_bl ⊢; omega
        have hp2_bl : (valOfPair (valOfFinVec (valOfFDesc (Depth.kk q + 1))
            (xs_sel ∘ Prop21.bitsEquivFin (k + 1))) (pubVal pub)).bitLen ≤ L_sel_in := by
          simp only [selInputVal, bitLen_valOfPair] at hSelIn_bl ⊢; omega
        omega))
      (fun _ h => h)
      (fun e e' ⟨h3, h4, _, _⟩ heq _ => by
        subst heq
        exact ⟨by simp [envSet_ne, h3], by simp [envSet_ne, h4], by simp [envSet_self]⟩)
      (fun _ _ => le_rfl)
  have p4 : DetSpec (callRunsProg CS.emit 13 10 16)
      (fun e => e 3 = valOfNat q ∧ e 4 = valOfNat k ∧
        e 13 = selInputVal q (k + 1) xs_sel pub)
      (fun _ e => e 3 = valOfNat q ∧ e 4 = valOfNat k ∧
        e 10 = valOfPair (valOfNat t) (descValOf (selWireIdx q (k + 1) t) D_sel))
      (fun _ => 3 * M_sel + 4 + L_sel_in + B_sel_cost + L_sel_out) :=
    detSpec_weaken (callRunsProg_spec hSelRuns 13 10 16 (by omega))
      (fun _ h => h.2.2)
      (fun e e' ⟨h3, h4, _⟩ ⟨h10, hfr⟩ _ =>
        ⟨by rw [hfr 3 (by omega) (by omega), h3],
         by rw [hfr 4 (by omega) (by omega), h4], h10⟩)
      (fun _ _ => by dsimp only [M_sel]; omega)
  have p5 : DetSpec (.assign 11 (.get (.var 10) (.const 0)))
      (fun e => e 3 = valOfNat q ∧ e 4 = valOfNat k ∧
        e 10 = valOfPair (valOfNat t) (descValOf (selWireIdx q (k + 1) t) D_sel))
      (fun _ e => e 3 = valOfNat q ∧ e 4 = valOfNat k ∧
        e 10 = valOfPair (valOfNat t) (descValOf (selWireIdx q (k + 1) t) D_sel) ∧
        e 11 = valOfNat t)
      (fun _ => 2 * L_sel_out + 12) :=
    detSpec_weaken (detSpec_assign_const 11 (.get (.var 10) (.const 0)) _
      (fun _ => valOfNat t) (2 * L_sel_out + 12)
      (fun e ⟨_, _, h10⟩ => by simp [evalExpr, h10, valOfPair])
      (fun e ⟨_, _, h10⟩ => by
        have hpbl : (Val.arr [valOfNat t, descValOf (selWireIdx q (k + 1) t) D_sel]).bitLen =
            (valOfPair (valOfNat t) (descValOf (selWireIdx q (k + 1) t) D_sel)).bitLen := rfl
        simp only [evalExpr, h10, valOfPair, hpbl, Val.bitLen_int, Int.natAbs_zero, Nat.size_zero,
          Int.toNat_zero]
        change _ ≤ 2 * L_sel_out + 12; omega))
      (fun _ h => h)
      (fun e e' ⟨h3, h4, h10⟩ heq _ => by
        subst heq
        exact ⟨by simp [envSet_ne, h3], by simp [envSet_ne, h4], by simp [envSet_ne, h10],
          by simp [envSet_self]⟩)
      (fun _ _ => le_rfl)
  have p6 : DetSpec (.assign 12 (.get (.var 10) (.const 1)))
      (fun e => e 3 = valOfNat q ∧ e 4 = valOfNat k ∧
        e 10 = valOfPair (valOfNat t) (descValOf (selWireIdx q (k + 1) t) D_sel) ∧
        e 11 = valOfNat t)
      (fun _ e => e 3 = valOfNat q ∧ e 4 = valOfNat k ∧ e 11 = valOfNat t ∧
        e 12 = descValOf (selWireIdx q (k + 1) t) D_sel)
      (fun _ => 2 * L_sel_out + 12) :=
    detSpec_weaken (detSpec_assign_const 12 (.get (.var 10) (.const 1)) _
      (fun _ => descValOf (selWireIdx q (k + 1) t) D_sel) (2 * L_sel_out + 12)
      (fun e ⟨_, _, h10, _⟩ => by simp [evalExpr, h10, valOfPair])
      (fun e ⟨_, _, h10, _⟩ => by
        have h1s : (1 : ℕ).size = 1 := nat_size_one
        have hpbl : (Val.arr [valOfNat t, descValOf (selWireIdx q (k + 1) t) D_sel]).bitLen =
            (valOfPair (valOfNat t) (descValOf (selWireIdx q (k + 1) t) D_sel)).bitLen := rfl
        simp only [evalExpr, h10, valOfPair, hpbl, Val.bitLen_int, Int.natAbs_one, h1s,
          Int.toNat_one]
        change _ ≤ 2 * L_sel_out + 12; omega))
      (fun _ h => h)
      (fun e e' ⟨h3, h4, _, h11⟩ heq _ => by
        subst heq
        exact ⟨by simp [envSet_ne, h3], by simp [envSet_ne, h4], by simp [envSet_ne, h11],
          by simp [envSet_self]⟩)
      (fun _ _ => le_rfl)
  have p7 : DetSpec (.assign 13 (.push (eTriple (.var 3) (.var 4) (.var 11)) (.var 12)))
      (fun e => e 3 = valOfNat q ∧ e 4 = valOfNat k ∧ e 11 = valOfNat t ∧
        e 12 = descValOf (selWireIdx q (k + 1) t) D_sel)
      (fun _ e => e 13 = wrapAmpCtx.input waArg)
      (fun _ => 16 * B_wa_sz + 40) :=
    detSpec_weaken (detSpec_assign_const 13
      (.push (eTriple (.var 3) (.var 4) (.var 11)) (.var 12)) _
      (fun _ => wrapAmpCtx.input waArg) (16 * B_wa_sz + 40)
      (fun e ⟨h3, h4, h11, h12⟩ => by
        have ht := (eTriple_eval e (.var 3) (.var 4) (.var 11)).1
        simp only [evalExpr, h3, h4, h11, valOfTriple] at ht
        simp only [evalExpr, ht, h12, wrapAmpCtx, waArg]; rfl)
      (fun e ⟨h3, h4, h11, h12⟩ => by
        have htv := (eTriple_eval e (.var 3) (.var 4) (.var 11)).1
        have htc := (eTriple_eval e (.var 3) (.var 4) (.var 11)).2
        simp only [evalExpr, h3, h4, h11] at htv htc
        have htb : (valOfTriple (valOfNat q) (valOfNat k) (valOfNat t)).bitLen ≤
            3 * B_wa_sz + 4 := by
          simp only [bitLen_valOfTriple]; omega
        change (evalExpr e (eTriple (.var 3) (.var 4) (.var 11))).2 +
          (evalExpr e (.var 12)).2 +
          (evalExpr e (eTriple (.var 3) (.var 4) (.var 11))).1.bitLen +
          (evalExpr e (.var 12)).1.bitLen ≤ 16 * B_wa_sz + 40
        rw [htv]; simp only [evalExpr, h12]; omega))
      (fun _ h => h)
      (fun _ _ _ heq _ => by subst heq; simp [envSet_self])
      (fun _ _ => le_rfl)
  have p8 : DetSpec (callProg genWrapAmpDesc.prog 13 1 16)
      (fun e => e 13 = wrapAmpCtx.input waArg)
      (fun _ e =>
        ∃ d' : CompilerOutput N,
          e 1 = outputVal d' ∧
          (e 1).bitLen ≤ polyBd k_all S_np ∧
          d'.desc.numSites ≤ polyBd k_all S_np ∧
          (∀ fr : FullRecord d'.desc,
            BitWhile.Runs evalFullRecordProg (fullReqVal (e 1) fr) (gateListsVal fr.allActions)
              (polyBd k_all S_np)) ∧
          ∃ (V : Op (Fin d'.n ⊕ Fin d'.A_sz))
            (hi : Implements d'.desc.circ (cleanEmb (Fin d'.n ⊕ Fin d'.A_sz) (Fin d'.T_sz)) V),
            ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
              ∃ hd : DiamondLE (V * dataEmb N d'.n (Fin d'.A_sz))
                  (dataEmb N d'.n (Fin d'.A_sz) * U) ((1 / 2 : ℝ) ^ p),
                SimBounds (K_theorem12 CS) p
                  ⟨d'.n, Fin d'.A_sz, Fin d'.T_sz, d'.desc.circ, V, d'.dim_le, hi, hd⟩)
      (fun _ => 2 + (B_wa_sz + 20) + polyBd genWrapAmpDesc.k B_wa_sz + L_y_max) :=
    detSpec_weaken (callProg_spec (genWrapAmpDesc.spec waArg) 13 1 16)
      (fun _ h => h)
      (fun _ _ _ ⟨h1, _⟩ _ => by rw [h1]; exact hPost_d)
      (fun _ _ => by
        have hin : (wrapAmpCtx.input waArg).bitLen ≤ B_wa_sz + 20 := by
          have hq' : (valOfNat q).bitLen ≤ q + 2 := by
            have := nat_size_le_self q; simp [bitLen_valOfNat]; omega
          have hk' : (valOfNat k).bitLen ≤ k + 2 := by
            have := nat_size_le_self k; simp [bitLen_valOfNat]; omega
          have ht' : (valOfNat t).bitLen ≤ t + 2 := by
            have := nat_size_le_self t; simp [bitLen_valOfNat]; omega
          have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
          have hsz_eq : wrapAmpCtx.size waArg = q + concWorkC q + 2 ^ k + t +
              (descValOf (selWireIdx q (k + 1) t) D_sel).bitLen := rfl
          simp only [wrapAmpCtx, waArg, Val.bitLen_arr, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          omega
        have hc1 : polyBd genWrapAmpDesc.k (wrapAmpCtx.size waArg) ≤
            polyBd genWrapAmpDesc.k B_wa_sz := polyBd_mono_right hwaSz_le
        have hOut_bl_y' : (Val.arr [valOfNat waArg.q,
            valOfNat (ampA_sz (Round.concWork waArg.q) waArg.k),
            valOfNat (ampT_sz (Round.concWork waArg.q) waArg.k waArg.t),
            descVal ((wrapAmpDesc waArg.D_sel).map
              (eAmpGW waArg.q (Round.concWork waArg.q) waArg.k waArg.t))]).bitLen ≤ L_y_max :=
          hOut_bl_y
        omega)
  have q78 := detSpec_seq_const p7 p8 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
  have q68 := detSpec_seq_const p6 q78 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
  have q58 := detSpec_seq_const p5 q68 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
  have q48 := detSpec_seq_const p4 q58 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
  have q38 := detSpec_seq_const p3 q48 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
  have q28 := detSpec_seq_const p2 q38 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
  have q18 := detSpec_seq_const p1 q28 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp)
  exact detSpec_weaken (B' := fun _ => B_s35) q18 (fun _ h => h) (fun _ _ _ hp _ => hp)
    (fun _ _ => by dsimp only [B_s35]; omega) e₀ ⟨he3, he4, he7, he8'⟩

private lemma t12_total_cost_bound
    {S_np S_tot P B_loop_in kSetup kSetupOut kLoop kReord kReordOut kWA kWAOut M_loop M_sel
      k_xs k_sel_in k_sel_cost k_wa_sz k_y k_eval_np k_s1 k_s2 k_s3 k_s4 k_s5 k_all : ℕ}
    (hSnp3 : 3 ≤ S_np) (hSnp_le : S_np ≤ S_tot)
    (hP_pow : P ≤ (S_np + 2) ^ 3) (hLoop_in_le : B_loop_in ≤ (S_tot + 2) ^ 4097)
    (hk_xs : 3 ≤ k_xs)
    (hk_sel_in : k_xs + 1 ≤ k_sel_in)
    (hk_s1 : max kSetup kSetupOut + 20 ≤ k_s1)
    (hk_s2 : kLoop * 4099 ≤ k_s2)
    (hk_s3 : max kReord kReordOut * (k_sel_in + 2) + 20 ≤ k_s3)
    (hk_s4 : max k_sel_in k_sel_cost + M_sel + 20 ≤ k_s4)
    (hk_s5 : max kWA kWAOut * (k_wa_sz + 2) + k_wa_sz + 20 ≤ k_s5)
    (hk_all : max (max (max k_s1 k_s2) (max k_s3 (max k_s4 k_s5)))
      (max (max k_y k_eval_np) (M_loop + M_sel + 60)) + 200 ≤ k_all) :
    let B_b := polyBd kSetupOut S_tot
    let B_s1 :=
      (2 + polyBd 4 S_tot + polyBd kSetup S_tot + B_b) +
      5 * (2 * B_b + 12) + (10 * B_b + 30) + 20
    let L_xs_max := polyBd k_xs S_np
    let B_s2_nat := 3 * M_loop + 4 + (3 * B_b + 6) + L_xs_max
    let L_sel_in := polyBd k_sel_in S_np
    let B_sel_cost := polyBd k_sel_cost S_np
    let L_sel_out := L_sel_in + 2 * B_sel_cost
    let B_wa_sz := polyBd k_wa_sz S_np
    let L_y_max := polyBd k_y S_np
    let B_s35 :=
      (6 * L_xs_max + 20) +
      (2 + (L_xs_max + 2 * S_np + 20) + polyBd kReord (P + L_xs_max) +
        polyBd kReordOut (P + L_xs_max)) +
      (16 * L_sel_in + 60) +
      (3 * M_sel + 4 + L_sel_in + B_sel_cost + L_sel_out) +
      2 * (2 * L_sel_out + 12) +
      (16 * B_wa_sz + 40) +
      (2 + (B_wa_sz + 20) + polyBd kWA B_wa_sz + L_y_max) + 60
    1 + B_s1 + (1 + (B_s2_nat + polyBd kLoop B_loop_in) + B_s35) ≤ polyBd k_all S_tot := by
  intro B_b B_s1 L_xs_max B_s2_nat L_sel_in B_sel_cost L_sel_out B_wa_sz L_y_max B_s35
  set E0 := max (max (max k_s1 k_s2) (max k_s3 (max k_s4 k_s5)))
    (max (max k_y k_eval_np) (M_loop + M_sel + 60))
  have hE_s1 : k_s1 ≤ E0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hE_s2 : k_s2 ≤ E0 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hE_s3 : k_s3 ≤ E0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hE_s4 : k_s4 ≤ E0 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_left _ _)
  have hE_s5 : k_s5 ≤ E0 :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_left _ _)
  have hE_y : k_y ≤ E0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hE_m : M_loop + M_sel + 60 ≤ E0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hE_all : E0 + 200 ≤ k_all := hk_all
  have hE_setup : kSetup ≤ E0 := le_trans (le_trans (le_max_left _ _) (by omega : max kSetup kSetupOut ≤ k_s1)) hE_s1
  have hE_setupOut : kSetupOut ≤ E0 := le_trans (le_trans (le_max_right _ _) (by omega : max kSetup kSetupOut ≤ k_s1)) hE_s1
  have hE_sel_in : k_sel_in ≤ E0 := le_trans (le_trans (le_max_left _ _) (by omega : max k_sel_in k_sel_cost ≤ k_s4)) hE_s4
  have hE_sel_cost : k_sel_cost ≤ E0 := le_trans (le_trans (le_max_right _ _) (by omega : max k_sel_in k_sel_cost ≤ k_s4)) hE_s4
  have hE_wa_sz : k_wa_sz ≤ E0 := by omega
  set U := S_tot + 2
  have hU5 : 5 ≤ U := by dsimp only [U]; omega
  have hU1 : 1 ≤ U := by omega
  have hpb : ∀ m ≤ E0, polyBd m S_tot ≤ U ^ E0 := fun m hm => Nat.pow_le_pow_right hU1 hm
  have hpb_np : ∀ m ≤ E0, polyBd m S_np ≤ U ^ E0 := fun m hm =>
    le_trans (polyBd_mono_right hSnp_le) (hpb m hm)
  have h1_E0 : 1 ≤ U ^ E0 := Nat.one_le_pow E0 U hU1
  have hS1_E : B_s1 ≤ 30 * U ^ E0 := by
    have a1 : polyBd 4 S_tot ≤ U ^ E0 := hpb 4 (by omega)
    have a2 : polyBd kSetup S_tot ≤ U ^ E0 := hpb kSetup hE_setup
    have a3 : B_b ≤ U ^ E0 := hpb kSetupOut hE_setupOut
    have a4 : 100 ≤ 2 * U ^ E0 := by
      have : 100 ≤ U ^ 4 := le_trans (by decide : 100 ≤ 5 ^ 4) (Nat.pow_le_pow_left hU5 4)
      have : U ^ 4 ≤ U ^ E0 := Nat.pow_le_pow_right hU1 (by omega)
      omega
    dsimp only [B_s1]; omega
  have hS2_E : B_s2_nat + polyBd kLoop B_loop_in ≤ 10 * U ^ E0 := by
    have a1 : polyBd kLoop B_loop_in ≤ U ^ E0 :=
      le_trans (le_trans (polyBd_mono_right hLoop_in_le) (polyBd_pow_le kLoop 4097 S_tot))
        (hpb (kLoop * 4099) (le_trans hk_s2 hE_s2))
    have a2 : B_b ≤ U ^ E0 := hpb kSetupOut hE_setupOut
    have a3 : L_xs_max ≤ U ^ E0 := hpb_np k_xs (by omega)
    have a4 : 3 * M_loop + 10 ≤ 4 * U ^ E0 := by
      have hM : M_loop ≤ U ^ M_loop := nat_le_polyBd_self M_loop S_tot
      have hME : U ^ M_loop ≤ U ^ E0 := Nat.pow_le_pow_right hU1 (by omega)
      have h10 : 10 ≤ U ^ E0 := le_trans (le_trans (by decide : 10 ≤ 5 ^ 2)
        (Nat.pow_le_pow_left hU5 2)) (Nat.pow_le_pow_right hU1 (by omega))
      omega
    dsimp only [B_s2_nat]; omega
  have hS35_E : B_s35 ≤ 80 * U ^ E0 := by
    have hP_lx : P + L_xs_max ≤ L_sel_in := by
      have h3 : (S_np + 2) ^ 3 ≤ L_xs_max := Nat.pow_le_pow_right (by omega) hk_xs
      have h4 : 2 * L_xs_max ≤ L_sel_in := by
        have : 2 * (S_np + 2) ^ k_xs ≤ (S_np + 2) ^ (k_xs + 1) := by
          rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
        exact le_trans this (Nat.pow_le_pow_right (by omega) hk_sel_in)
      omega
    have a1 : L_xs_max ≤ U ^ E0 := hpb_np k_xs (by omega)
    have a2 : polyBd kReord (P + L_xs_max) ≤ U ^ E0 :=
      le_trans (le_trans (polyBd_mono_right hP_lx) (t12_polyBd_comp_le kReord k_sel_in S_np))
        (hpb_np (kReord * (k_sel_in + 2)) (by
          have : kReord * (k_sel_in + 2) ≤ max kReord kReordOut * (k_sel_in + 2) :=
            Nat.mul_le_mul_right _ (le_max_left _ _)
          omega))
    have a3 : polyBd kReordOut (P + L_xs_max) ≤ U ^ E0 :=
      le_trans (le_trans (polyBd_mono_right hP_lx) (t12_polyBd_comp_le kReordOut k_sel_in S_np))
        (hpb_np (kReordOut * (k_sel_in + 2)) (by
          have : kReordOut * (k_sel_in + 2) ≤ max kReord kReordOut * (k_sel_in + 2) :=
            Nat.mul_le_mul_right _ (le_max_right _ _)
          omega))
    have a4 : L_sel_in ≤ U ^ E0 := hpb_np k_sel_in hE_sel_in
    have a5 : B_sel_cost ≤ U ^ E0 := hpb_np k_sel_cost hE_sel_cost
    have a6 : B_wa_sz ≤ U ^ E0 := hpb_np k_wa_sz hE_wa_sz
    have a7 : polyBd kWA B_wa_sz ≤ U ^ E0 :=
      le_trans (t12_polyBd_comp_le kWA k_wa_sz S_np)
        (hpb_np (kWA * (k_wa_sz + 2)) (by
          have : kWA * (k_wa_sz + 2) ≤ max kWA kWAOut * (k_wa_sz + 2) :=
            Nat.mul_le_mul_right _ (le_max_left _ _)
          omega))
    have a8 : L_y_max ≤ U ^ E0 := hpb_np k_y hE_y
    have a9 : M_sel ≤ U ^ E0 :=
      le_trans (nat_le_polyBd_self M_sel S_tot)
        (Nat.pow_le_pow_right hU1 (by omega))
    have a10 : S_np ≤ U ^ E0 :=
      le_trans (by dsimp only [U]; omega)
        (le_trans (Nat.le_self_pow (by decide : 1 ≠ 0) U)
          (Nat.pow_le_pow_right hU1 (by omega)))
    have a11 : 300 ≤ 3 * U ^ E0 := by
      have : 300 ≤ U ^ 4 := le_trans (by decide : 300 ≤ 5 ^ 4) (Nat.pow_le_pow_left hU5 4)
      have : U ^ 4 ≤ U ^ E0 := Nat.pow_le_pow_right hU1 (by omega)
      omega
    dsimp only [B_s35, L_sel_out]; omega
  have h122 : 122 ≤ U ^ 4 := le_trans (by decide : 122 ≤ 5 ^ 4) (Nat.pow_le_pow_left hU5 4)
  calc 1 + B_s1 + (1 + (B_s2_nat + polyBd kLoop B_loop_in) + B_s35)
      ≤ 122 * U ^ E0 := by omega
    _ ≤ U ^ 4 * U ^ E0 := Nat.mul_le_mul_right _ h122
    _ = U ^ (E0 + 4) := by rw [← pow_add, add_comm 4 E0]
    _ ≤ U ^ k_all := Nat.pow_le_pow_right hU1 (by omega)
    _ = polyBd k_all S_tot := rfl

/-- **Theorem 2.2 (Las Vegas classical compilation and expected bit cost)** from any
constructive single-program compiler `SP` and selection-circuit emitter `CS`. -/
theorem theorem12_of_compilers (SP : CompiledSingleProg) (CS : CompiledSelect) :
    Theorem12LasVegasStatement := by
  let kSetup := genSetupBundle.k
  let kSetupOut := Classical.choose genSetupBundle.small
  have hSetupOut := Classical.choose_spec genSetupBundle.small
  let kPubOut := Classical.choose genPublicLevelData.small
  have hPubOut := Classical.choose_spec genPublicLevelData.small
  let kLoop := Classical.choose (progResidualLoop_spec SP)
  have hLoopSpec := Classical.choose_spec (progResidualLoop_spec SP)
  let kReord := genReorderArr.k
  let kReordOut := Classical.choose genReorderArr.small
  have hReordOut := Classical.choose_spec genReorderArr.small
  let kWA := genWrapAmpDesc.k
  let kWAOut := Classical.choose genWrapAmpDesc.small
  have hWAOut := Classical.choose_spec genWrapAmpDesc.small
  let M_loop := max 2 (stmtMaxReg (progResidualLoop SP))
  let M_sel := max 2 (stmtMaxReg CS.emit)
  let C_nat : ℕ := ⌈CS.C_sel⌉₊ + 1
  let k_xs : ℕ := 8210
  let k_sel_in : ℕ := max (kPubOut * 4098) k_xs + 20
  let k_sel_cost : ℕ := CS.k_emit * 4099
  let k_wa_sz : ℕ := max k_sel_in k_sel_cost + C_nat + 4200
  let k_y : ℕ := kWAOut * (k_wa_sz + 2)
  let k_eval_np : ℕ := k_eval * (k_y + 2)
  let k_s1 : ℕ := max kSetup kSetupOut + 20
  let k_s2 : ℕ := kLoop * 4099
  let k_s3 : ℕ := (max kReord kReordOut) * (k_sel_in + 2) + 20
  let k_s4 : ℕ := max k_sel_in k_sel_cost + M_sel + 20
  let k_s5 : ℕ := (max kWA kWAOut) * (k_wa_sz + 2) + k_wa_sz + 20
  let k_all : ℕ := max (max (max k_s1 k_s2) (max k_s3 (max k_s4 k_s5)))
    (max (max k_y k_eval_np) (M_loop + M_sel + 60)) + 200
  refine ⟨progCompileTheorem12 SP CS, evalFullRecordProg, k_all, K_theorem12 CS,
    K_theorem12_pos CS, fun N p M hN hp ⟨U₀, hU₀, hNear₀⟩ => ?_⟩
  set q := Upper.qOf N
  have hq : 4095 ≤ q := le_max_left _ _
  set k := Upper.kOf p
  set P := 2 ^ (k + 1)
  set A₀ := initTargetD N p M
  set pub := mkPublicLevelData hq
  set S_np := N + p
  set S_tot := N + p + M.maxBitLen
  have hSnp_le : S_np ≤ S_tot := by omega
  have hP_le : P ≤ 8 * p := Upper.two_pow_kOf_le hp
  have hq_le : q ≤ 4095 + N := by
    have := clog2_le_self N; dsimp only [q, Upper.qOf]; omega
  have hA0_mb : A₀.maxBitLen ≤ M.maxBitLen + 2 * p + 32 := initTargetD_maxBitLen_le N p M
  have hA0_norm : ‖A₀.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 := (initTargetD_bounds hU₀ hNear₀).1
  have h2q_pow_np : 2 ^ q ≤ (S_np + 2) ^ 4096 := two_pow_qOf_le_pow_4096 hN
  have hP_pow_np : P ≤ (S_np + 2) ^ 3 := by
    have h8 : 8 ≤ (S_np + 2) ^ 2 := le_trans (by decide : 8 ≤ 5 ^ 2) (Nat.pow_le_pow_left (by omega) 2)
    calc P ≤ 8 * p := hP_le
      _ ≤ (S_np + 2) ^ 2 * (S_np + 2) := Nat.mul_le_mul h8 (by omega)
      _ = (S_np + 2) ^ 3 := (pow_succ (S_np + 2) 2).symm
  have hPub_bl : (pubVal pub).bitLen ≤ polyBd (kPubOut * 4098) S_np := by
    have h1 : (pubVal pub).bitLen ≤ polyBd kPubOut (2 ^ q) := hPubOut ⟨q, hq⟩
    exact le_trans (le_trans h1 (polyBd_mono_right h2q_pow_np)) (polyBd_pow_le kPubOut 4096 S_np)
  have hXs_poly : ∀ xs : Fin P → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1),
      (valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs).bitLen ≤ polyBd k_xs S_np := fun xs => by
    have h1 := bitLen_valOfFinVec_le (enc := valOfFDesc (Depth.kk q + 1)) (f := xs)
      (B := (90 + 5 * q) * (2 ^ q) ^ 2) (fun i => bitLen_valOfFDesc_root_le hq (xs i))
    set U := S_np + 2
    have hU5 : 5 ≤ U := by dsimp only [U, S_np]; omega
    have hU1 : 1 ≤ U := by omega
    have hq_u : 90 + 5 * q ≤ U ^ 8 := by
      have h5 : 21000 ≤ U ^ 7 := le_trans (by decide : 21000 ≤ 5 ^ 7) (Nat.pow_le_pow_left hU5 7)
      have hlin : 90 + 5 * q ≤ 21000 * U := by dsimp only [U, S_np]; omega
      calc 90 + 5 * q ≤ 21000 * U := hlin
        _ ≤ U ^ 7 * U := Nat.mul_le_mul_right U h5
        _ = U ^ 8 := (pow_succ U 7).symm
    have hcell2 : (90 + 5 * q) * (2 ^ q) ^ 2 ≤ U ^ 8200 := by
      calc (90 + 5 * q) * (2 ^ q) ^ 2
          ≤ U ^ 8 * (U ^ 4096) ^ 2 := Nat.mul_le_mul hq_u (Nat.pow_le_pow_left h2q_pow_np 2)
        _ = U ^ 8200 := by rw [← pow_mul, ← pow_add]
    have hU8200 : 1 ≤ U ^ 8200 := Nat.one_le_pow 8200 U hU1
    have hcell3 : 1 + (90 + 5 * q) * (2 ^ q) ^ 2 ≤ U ^ 8201 := calc
      1 + (90 + 5 * q) * (2 ^ q) ^ 2 ≤ U ^ 8200 + U ^ 8200 := Nat.add_le_add hU8200 hcell2
      _ = 2 * U ^ 8200 := (two_mul _).symm
      _ ≤ U * U ^ 8200 := Nat.mul_le_mul_right _ (by omega)
      _ = U ^ 8201 := (pow_succ' U 8200).symm
    have hmul2 : P * (1 + (90 + 5 * q) * (2 ^ q) ^ 2) ≤ U ^ 8204 := by
      calc P * (1 + (90 + 5 * q) * (2 ^ q) ^ 2)
          ≤ U ^ 3 * U ^ 8201 := Nat.mul_le_mul hP_pow_np hcell3
        _ = U ^ 8204 := (pow_add U 3 8201).symm
    have hU8204 : 1 ≤ U ^ 8204 := Nat.one_le_pow 8204 U hU1
    have hfin : 1 + P * (1 + (90 + 5 * q) * (2 ^ q) ^ 2) ≤ U ^ 8205 := calc
      1 + P * (1 + (90 + 5 * q) * (2 ^ q) ^ 2) ≤ U ^ 8204 + U ^ 8204 := Nat.add_le_add hU8204 hmul2
      _ = 2 * U ^ 8204 := (two_mul _).symm
      _ ≤ U * U ^ 8204 := Nat.mul_le_mul_right _ (by omega)
      _ = U ^ 8205 := (pow_succ' U 8204).symm
    exact le_trans h1 (le_trans hfin (Nat.pow_le_pow_right hU1 (by dsimp only [k_xs]; omega)))
  -- Stage 1
  set B_b : ℕ := polyBd kSetupOut S_tot
  set B_s1 : ℕ :=
    (2 + polyBd 4 S_tot + polyBd kSetup S_tot + B_b) +
    5 * (2 * B_b + 12) + (10 * B_b + 30) + 20
  have hStage1 := t12_stage1_spec (M := M) hN hp hSetupOut
  -- Stage 2
  obtain ⟨hLoop_term, hLoop_cost, hLoop_post⟩ := hLoopSpec q hq P A₀ hA0_norm
  set B_loop_in : ℕ := 2 ^ q + P + A₀.maxBitLen
  have hLoop_in_le : B_loop_in ≤ (S_tot + 2) ^ 4097 := by
    have h1 : 2 ^ q ≤ (S_tot + 2) ^ 4096 :=
      le_trans h2q_pow_np (Nat.pow_le_pow_left (by omega) 4096)
    have h2 : P ≤ (S_tot + 2) ^ 4096 :=
      le_trans (le_trans hP_pow_np (Nat.pow_le_pow_left (by omega) 3))
        (Nat.pow_le_pow_right (by omega) (by decide))
    have h3 : A₀.maxBitLen ≤ (S_tot + 2) ^ 4096 := by
      have ha : A₀.maxBitLen ≤ 32 * (S_tot + 2) := by dsimp only [S_tot]; omega
      have h32 : 32 ≤ (S_tot + 2) ^ 3 := le_trans (by decide : 32 ≤ 5 ^ 3) (Nat.pow_le_pow_left (by omega) 3)
      have h4 : A₀.maxBitLen ≤ (S_tot + 2) ^ 4 := calc
        A₀.maxBitLen ≤ 32 * (S_tot + 2) := ha
        _ ≤ (S_tot + 2) ^ 3 * (S_tot + 2) := Nat.mul_le_mul_right _ h32
        _ = (S_tot + 2) ^ 4 := (pow_succ _ 3).symm
      exact le_trans h4 (Nat.pow_le_pow_right (by omega) (by decide))
    have h4 : 3 * (S_tot + 2) ^ 4096 ≤ (S_tot + 2) ^ 4097 :=
      mul_pow_4096_le_4097 (by omega)
    dsimp only [B_loop_in]; omega
  set L_xs_max : ℕ := polyBd k_xs S_np
  let Q_loop : Val → Prop := fun y =>
    ∃ xs : Fin P → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1),
      y = valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs ∧
      ∀ i : Fin P,
        ‖Precision.progBlock (finUnitC (xs i)) -
          Precision.resid (A₀.toOpFin q)
            (fun j => if hj : j < P then Precision.progBlock (finUnitC (xs ⟨j, hj⟩)) else 0)
            i.1‖ ≤ Precision.cRad / 4
  have hLoop_post' : ∀ y : Val,
      0 < BitWhile.haltProb (progResidualLoop SP)
        (valOfTriple (valOfNat q) (valOfNat P) (valOfDyadicMat A₀)) y →
      Q_loop y ∧ y.bitLen ≤ L_xs_max := fun y hy => by
    obtain ⟨xs, hyEq, hAcc⟩ := hLoop_post y hy
    exact ⟨⟨xs, hyEq, hAcc⟩, hyEq ▸ hXs_poly xs⟩
  have hBundle_bl : (Val.arr [valOfNat q, valOfNat k, valOfNat P, valOfDyadicMat A₀, pubVal pub]).bitLen ≤ B_b :=
    hSetupOut ⟨N, p, M, hN, hp⟩
  have hTriple_bl : (valOfTriple (valOfNat q) (valOfNat P) (valOfDyadicMat A₀)).bitLen ≤ 3 * B_b + 6 := by
    simp only [Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hBundle_bl
    simp only [bitLen_valOfTriple]; omega
  set B_s2_nat : ℕ := 3 * M_loop + 4 + (3 * B_b + 6) + L_xs_max
  set B_s2_exp : ENNReal := (polyBd kLoop B_loop_in : ENNReal)
  have hStage2 : LVSpec (callRandProg (progResidualLoop SP) 13 8 16)
      (fun e =>
        e 3 = valOfNat q ∧ e 4 = valOfNat k ∧ e 5 = valOfNat P ∧
        e 6 = valOfDyadicMat A₀ ∧ e 7 = pubVal pub ∧
        e 13 = valOfTriple (valOfNat q) (valOfNat P) (valOfDyadicMat A₀))
      (fun _ e' =>
        e' 3 = valOfNat q ∧ e' 4 = valOfNat k ∧ e' 7 = pubVal pub ∧ Q_loop (e' 8))
      (fun _ => (B_s2_nat : ENNReal) + B_s2_exp) := by
    have hraw := callRandProg_spec hLoop_term hLoop_cost hLoop_post' 13 8 16 (by omega)
    refine lvSpec_weaken hraw (fun _ h => h.2.2.2.2.2)
      (fun e e' ⟨h3, h4, _, _, h7, _⟩ ⟨hQ, _, hfr⟩ _ =>
        ⟨by rw [hfr 3 (by omega) (by omega), h3],
         by rw [hfr 4 (by omega) (by omega), h4],
         by rw [hfr 7 (by omega) (by omega), h7], hQ⟩)
      (fun _ _ => by
        have h1 : 3 * max 2 (stmtMaxReg (progResidualLoop SP)) + 4 +
            (valOfTriple (valOfNat q) (valOfNat P) (valOfDyadicMat A₀)).bitLen + L_xs_max ≤
            B_s2_nat := by dsimp only [B_s2_nat, M_loop]; omega
        have hcast := (Nat.cast_le (α := ENNReal)).mpr h1
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
        exact add_le_add hcast le_rfl)
  -- Stages 3-5
  set L_sel_in : ℕ := polyBd k_sel_in S_np
  set B_sel_cost : ℕ := polyBd k_sel_cost S_np
  set L_sel_out : ℕ := L_sel_in + 2 * B_sel_cost
  set B_wa_sz : ℕ := polyBd k_wa_sz S_np
  set L_y_max : ℕ := polyBd k_y S_np
  set B_s35 : ℕ :=
    (6 * L_xs_max + 20) +
    (2 + (L_xs_max + 2 * S_np + 20) + polyBd kReord (P + L_xs_max) + polyBd kReordOut (P + L_xs_max)) +
    (16 * L_sel_in + 60) +
    (3 * M_sel + 4 + L_sel_in + B_sel_cost + L_sel_out) +
    2 * (2 * L_sel_out + 12) +
    (16 * B_wa_sz + 40) +
    (2 + (B_wa_sz + 20) + polyBd kWA B_wa_sz + L_y_max) + 60
  have hk_all_y : k_y ≤ k_all :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
      (Nat.le_add_right _ _)
  have hk_all_eval : k_eval * (k_y + 2) ≤ k_all :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
      (Nat.le_add_right _ _)
  have hStage35 := t12_stage35_spec CS (M := M) hN hp
    (k_xs := k_xs) (k_sel_in := k_sel_in) (k_sel_cost := k_sel_cost)
    (k_wa_sz := k_wa_sz) (k_y := k_y) (k_all := k_all)
    hPub_bl hReordOut hWAOut hXs_poly
    (by decide : 10 ≤ 8210)
    (Nat.add_le_add_left (by decide : 1 ≤ 20) _)
    le_rfl
    (Nat.add_le_add_left (by decide : 4152 ≤ 4200) _)
    le_rfl
    hk_all_y
    hk_all_eval
  -- Compose Stages 1, 2, and 3-5 via `lvSpec_seq_const`
  have hL1 := lvSpec_of_det hStage1
  have hL35 := lvSpec_of_det hStage35
  have hL235 := lvSpec_seq_const hStage2 hL35
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp) (fun _ _ _ _ _ => le_rfl)
  have hLAll := lvSpec_seq_const hL1 hL235
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp) (fun _ _ _ _ _ => le_rfl)
  -- Bound the combined expected cost by `polyBd k_all S_tot`!
  have hTotCost :
      (1 : ENNReal) + (B_s1 : ENNReal) + (1 + ((B_s2_nat : ENNReal) + B_s2_exp) + (B_s35 : ENNReal)) ≤
      (polyBd k_all S_tot : ENNReal) := by
    have hEqCast :
        (1 : ENNReal) + (B_s1 : ENNReal) + (1 + ((B_s2_nat : ENNReal) + B_s2_exp) + (B_s35 : ENNReal)) =
        ((1 + B_s1 + (1 + (B_s2_nat + polyBd kLoop B_loop_in) + B_s35) : ℕ) : ENNReal) := by
      dsimp only [B_s2_exp]; push_cast; ring
    rw [hEqCast]
    exact (Nat.cast_le (α := ENNReal)).mpr
      (t12_total_cost_bound (by omega) hSnp_le hP_pow_np hLoop_in_le
        (by dsimp only [k_xs]; omega) (by dsimp only [k_sel_in]; omega)
        le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl)
  obtain ⟨hterm, hcost, hpost⟩ := lvSpec_to_endpoint
    (lvSpec_weaken hLAll (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => hTotCost)) rfl le_rfl
  exact ⟨hterm, hcost, fun y hy => by
    obtain ⟨env', hp, _, h1⟩ := hpost y hy
    rwa [← h1]⟩

/-- **Logarithmic-input corollary of Theorem 2.2**: on the promised domain when the input matrix `M` has entry bit
length `M.maxBitLen ≤ K * (Nat.clog 2 N + p)`, the expected bit cost of the same Las Vegas
compiler is polynomial in `(N + p)` alone. -/
theorem theorem12_log_input_of_compilers (SP : CompiledSingleProg) (CS : CompiledSelect)
    (K : ℕ) :
    ∃ (a : BitWhile.RandomProg) (e : BitWhile.DetProg) (k' : ℕ) (C : ℝ),
      0 < C ∧
      ∀ (N p : ℕ) (M : DyadicMat N),
        2 ≤ N → 1 ≤ p →
        M.maxBitLen ≤ K * (Nat.clog 2 N + p) →
        (∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U₀) →
        let inp := compileInputVal N p M
        BitWhile.termProb a inp = 1 ∧
        BitWhile.expectedCost a inp ≤ (polyBd k' (N + p) : ENNReal) ∧
        ∀ y : BitWhile.Val, 0 < BitWhile.haltProb a inp y →
          ∃ d : CompilerOutput N,
            y = outputVal d ∧
            y.bitLen ≤ polyBd k' (N + p) ∧
            d.desc.numSites ≤ polyBd k' (N + p) ∧
            (∀ fr : FullRecord d.desc,
              BitWhile.Runs e (fullReqVal y fr) (gateListsVal fr.allActions) (polyBd k' (N + p))) ∧
            ∃ (V : Op (Fin d.n ⊕ Fin d.A_sz))
              (hi : Implements d.desc.circ (cleanEmb (Fin d.n ⊕ Fin d.A_sz) (Fin d.T_sz)) V),
              ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
                ∃ hd : DiamondLE (V * dataEmb N d.n (Fin d.A_sz))
                    (dataEmb N d.n (Fin d.A_sz) * U) ((1 / 2 : ℝ) ^ p),
                  SimBounds C p ⟨d.n, Fin d.A_sz, Fin d.T_sz, d.desc.circ, V, d.dim_le, hi, hd⟩ := by
  obtain ⟨a, e, k, C, hC, hSpec⟩ := theorem12_of_compilers SP CS
  let k' : ℕ := k * (K + 4)
  have hkk' : k ≤ k' := Nat.le_mul_of_pos_right k (by omega)
  refine ⟨a, e, k', C, hC, fun N p M hN hp hMlen hNear => ?_⟩
  obtain ⟨hterm, hcost, hpost⟩ := hSpec N p M hN hp hNear
  have hcl : Nat.clog 2 N ≤ N := clog2_le_self N
  have harg : N + p + M.maxBitLen ≤ (K + 1) * (N + p) + (K + 1) := by
    have : M.maxBitLen ≤ K * (N + p) := le_trans hMlen (Nat.mul_le_mul_left K (by omega))
    have : (K + 1) * (N + p) = K * (N + p) + (N + p) := by ring
    omega
  have hpoly : polyBd k (N + p + M.maxBitLen) ≤ polyBd k' (N + p) :=
    le_trans (polyBd_mono_right harg) (polyBd_mul_arg_le k (K + 1) (N + p))
  refine ⟨hterm, hcost.trans ((Nat.cast_le (α := ENNReal)).mpr hpoly), fun y hy => ?_⟩
  obtain ⟨d, hyEq, hbl, hsites, heval, V, hi, hall⟩ := hpost y hy
  exact ⟨d, hyEq, le_trans hbl (polyBd_mono_left hkk'), le_trans hsites (polyBd_mono_left hkk'),
    fun fr => (heval fr).mono (polyBd_mono_left hkk'), V, hi, hall⟩

end MainCompiler

end Graded.CompileV3
