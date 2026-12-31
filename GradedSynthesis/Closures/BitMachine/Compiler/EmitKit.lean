import GradedSynthesis.Closures.BitMachine.Language.BitWhile
import GradedSynthesis.Closures.BitMachine.Language.Codecs
import GradedSynthesis.Closures.BitMachine.Language.BitLib
import GradedSynthesis.Closures.BitMachine.Compiler.CircuitDesc
import GradedSynthesis.Closures.BitMachine.Select.DfsLin
import GradedSynthesis.Closures.BitMachine.Select.ExtRead
import GradedSynthesis.Closures.BitMachine.Select.TsSwap
import GradedSynthesis.Semantics.Control
import GradedSynthesis.Phys.OpAlg
import GradedSynthesis.Bank.Route
import GradedSynthesis.Programs.BoolProg

/-!
# Composable `BitWhile` generation combinators and circuit-description emitters

Provides register-shift framing (`Expr.shift`, `Stmt.shift`, `detSpec_shift`), uniform
polynomial-time `BitWhile` generation combinators (`GenCtx`, `Small`, `Gen`, `Gen.scan`,
`Gen.tabulate`, `Gen.flatMapArr`, `Gen.mapArr`, `Gen.filterArr`, `BitLib` wrappers), additive
`Val.bitLen` lemmas for `CircuitDesc` and gate lists, the `Emits` combinator family, and general
emitters for gates, register layers, legalization, controlled/adjoint gate lists, `Circ.decoder`,
`Prop21.dfsLinMap`, `Prop21.dfsPhase`, `Prop21.ctrlXor`, `Prop21.extRead`, and `BProg`.
-/

open Matrix
open Graded.BitWhile

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded.BitWhile

/-! ## Part 1: Register-shift framing (`Expr.shift`, `Stmt.shift`) -/

/-- Shift every register reference in an expression up by `off`. -/
def Expr.shift (off : ℕ) : Expr → Expr
  | .const z => .const z
  | .emptyArr => .emptyArr
  | .var r => .var (r + off)
  | .add e₁ e₂ => .add (e₁.shift off) (e₂.shift off)
  | .sub e₁ e₂ => .sub (e₁.shift off) (e₂.shift off)
  | .mul e₁ e₂ => .mul (e₁.shift off) (e₂.shift off)
  | .div e₁ e₂ => .div (e₁.shift off) (e₂.shift off)
  | .mod e₁ e₂ => .mod (e₁.shift off) (e₂.shift off)
  | .shiftL e₁ e₂ => .shiftL (e₁.shift off) (e₂.shift off)
  | .shiftR e₁ e₂ => .shiftR (e₁.shift off) (e₂.shift off)
  | .eq e₁ e₂ => .eq (e₁.shift off) (e₂.shift off)
  | .le e₁ e₂ => .le (e₁.shift off) (e₂.shift off)
  | .get a i => .get (a.shift off) (i.shift off)
  | .set a i v => .set (a.shift off) (i.shift off) (v.shift off)
  | .push a v => .push (a.shift off) (v.shift off)
  | .len a => .len (a.shift off)

/-- Shift every register read and write in a statement up by `off`. -/
def Stmt.shift {r : Bool} (off : ℕ) : Stmt r → Stmt r
  | .skip => .skip
  | .assign dst e => .assign (dst + off) (e.shift off)
  | .seq s₁ s₂ => .seq (s₁.shift off) (s₂.shift off)
  | .ite cond t f => .ite (cond.shift off) (t.shift off) (f.shift off)
  | .while cond body => .while (cond.shift off) (body.shift off)
  | .coin dst h => .coin (dst + off) h

/-- Register-shift specialized to deterministic programs. -/
abbrev DetProg.shift (off : ℕ) (p : DetProg) : DetProg := Stmt.shift off p

end Graded.BitWhile

namespace Graded.CompileV3

/-- View an environment shifted up by `off` registers. -/
def envShift (off : ℕ) (env : ℕ → Val) : ℕ → Val :=
  fun r => env (r + off)

/-- Splice a lower bank `base` (for registers `< off`) with a shifted upper bank `shifted`. -/
def envSplice (off : ℕ) (base shifted : ℕ → Val) : ℕ → Val :=
  fun r => if r < off then base r else shifted (r - off)

lemma envShift_envSplice (off : ℕ) (base shifted : ℕ → Val) :
    envShift off (envSplice off base shifted) = shifted := by
  funext r
  simp only [envShift, envSplice]
  rw [if_neg (by omega), Nat.add_sub_cancel]

lemma envSplice_envShift (off : ℕ) (env : ℕ → Val) :
    envSplice off env (envShift off env) = env := by
  funext r
  simp only [envSplice, envShift]
  split_ifs with h
  · rfl
  · congr 1; omega

lemma envSplice_envSet (off : ℕ) (base shifted : ℕ → Val) (dst : ℕ) (v : Val) :
    envSplice off base (envSet shifted dst v) =
      envSet (envSplice off base shifted) (dst + off) v := by
  funext r
  simp only [envSplice, envSet]
  by_cases hlt : r < off
  · rw [if_pos hlt, if_neg (by omega), if_pos hlt]
  · rw [if_neg hlt]
    by_cases heq : r = dst + off
    · subst heq
      rw [if_pos rfl, Nat.add_sub_cancel, if_pos rfl]
    · rw [if_neg heq, if_neg hlt, if_neg (by omega)]

lemma evalExpr_shift (off : ℕ) (env : ℕ → Val) (e : Expr) :
    evalExpr env (e.shift off) = evalExpr (fun r => env (r + off)) e := by
  induction e with
  | const z => rfl
  | emptyArr => rfl
  | var r => rfl
  | add e₁ e₂ ih₁ ih₂ => simp only [Expr.shift, evalExpr, ih₁, ih₂]
  | sub e₁ e₂ ih₁ ih₂ => simp only [Expr.shift, evalExpr, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ => simp only [Expr.shift, evalExpr, ih₁, ih₂]
  | div e₁ e₂ ih₁ ih₂ => simp only [Expr.shift, evalExpr, ih₁, ih₂]
  | mod e₁ e₂ ih₁ ih₂ => simp only [Expr.shift, evalExpr, ih₁, ih₂]
  | shiftL e₁ e₂ ih₁ ih₂ => simp only [Expr.shift, evalExpr, ih₁, ih₂]
  | shiftR e₁ e₂ ih₁ ih₂ => simp only [Expr.shift, evalExpr, ih₁, ih₂]
  | eq e₁ e₂ ih₁ ih₂ => simp only [Expr.shift, evalExpr, ih₁, ih₂]
  | le e₁ e₂ ih₁ ih₂ => simp only [Expr.shift, evalExpr, ih₁, ih₂]
  | get a i iha ihi => simp only [Expr.shift, evalExpr, iha, ihi]
  | set a i v iha ihi ihv => simp only [Expr.shift, evalExpr, iha, ihi, ihv]
  | push a v iha ihv => simp only [Expr.shift, evalExpr, iha, ihv]
  | len a iha => simp only [Expr.shift, evalExpr, iha]

lemma mem_mods_shift_iff {rb : Bool} (off r : ℕ) (p : Stmt rb) :
    r ∈ (p.shift off).mods ↔ off ≤ r ∧ r - off ∈ p.mods := by
  induction p with
  | skip => simp [Stmt.shift, Stmt.mods]
  | assign dst e =>
      simp only [Stmt.shift, Stmt.mods, Finset.mem_singleton]
      omega
  | seq s₁ s₂ ih₁ ih₂ =>
      simp only [Stmt.shift, Stmt.mods, Finset.mem_union, ih₁, ih₂]
      tauto
  | ite cond t f iht ihf =>
      simp only [Stmt.shift, Stmt.mods, Finset.mem_union, iht, ihf]
      tauto
  | «while» cond body ih =>
      simpa [Stmt.shift, Stmt.mods] using ih
  | coin dst h =>
      simp only [Stmt.shift, Stmt.mods, Finset.mem_singleton]
      omega

lemma mem_mods_shift {rb : Bool} {off r : ℕ} {p : Stmt rb}
    (hr : r ∈ (p.shift off).mods) : off ≤ r :=
  ((mem_mods_shift_iff off r p).mp hr).1

/-- Lift a deterministic configuration to offset `off`, preserving `base` below `off`. -/
private def cfgLift (off : ℕ) (base : ℕ → Val) (c : Cfg false) : Cfg false :=
  ⟨envSplice off base c.env, c.todo.map (Stmt.shift off), c.cost⟩

private lemma stepDet_cfgLift (off : ℕ) (base : ℕ → Val) (c : Cfg false) :
    stepDet (cfgLift off base c) = cfgLift off base (stepDet c) := by
  cases c with
  | mk env todo cost =>
    cases todo with
    | nil => rfl
    | cons s rest =>
      cases s with
      | skip => rfl
      | assign dst e =>
          simp only [cfgLift, List.map_cons, Stmt.shift, stepDet, evalExpr_shift]
          have hsh : (fun r => envSplice off base env (r + off)) = env :=
            envShift_envSplice off base env
          rw [hsh, envSplice_envSet]
      | seq s₁ s₂ => rfl
      | ite cond t f =>
          simp only [cfgLift, List.map_cons, Stmt.shift, stepDet, evalExpr_shift]
          have hsh : (fun r => envSplice off base env (r + off)) = env :=
            envShift_envSplice off base env
          rw [hsh]
          split_ifs <;> rfl
      | «while» cond body =>
          simp only [cfgLift, List.map_cons, Stmt.shift, stepDet, evalExpr_shift]
          have hsh : (fun r => envSplice off base env (r + off)) = env :=
            envShift_envSplice off base env
          rw [hsh]
          split_ifs <;> rfl
      | coin _ h => nomatch h

private lemma stepDet_iter_cfgLift (off : ℕ) (base : ℕ → Val) (n : ℕ) (c : Cfg false) :
    stepDet^[n] (cfgLift off base c) = cfgLift off base (stepDet^[n] c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, stepDet_cfgLift, ih]

/-- Shift-framing theorem for `DetSpec`: shifting `p` by `off` transports its specification to the
slice `r ↦ env (r + off)` while automatically preserving every register `< off`. -/
theorem detSpec_shift (off : ℕ) {p : DetProg}
    {Pre : (ℕ → Val) → Prop} {Post : (ℕ → Val) → (ℕ → Val) → Prop} {B : (ℕ → Val) → ℕ}
    (h : DetSpec p Pre Post B) :
    DetSpec (p.shift off)
      (fun env => Pre (envShift off env))
      (fun env env' => Post (envShift off env) (envShift off env') ∧ ∀ r < off, env' r = env r)
      (fun env => B (envShift off env)) := by
  intro env hPre
  obtain ⟨n, hd, hpost, hfr, hcost⟩ := h (envShift off env) hPre
  set c := stepDet^[n] ⟨envShift off env, [p], 0⟩
  have hinit : (⟨env, [p.shift off], 0⟩ : Cfg false) =
      cfgLift off env ⟨envShift off env, [p], 0⟩ := by
    simp [cfgLift, envSplice_envShift]
  refine ⟨n, ?_, ?_, ?_, ?_⟩
  · rw [hinit, stepDet_iter_cfgLift]
    change c.todo.map (Stmt.shift off) = []
    rw [hd]; rfl
  · rw [hinit, stepDet_iter_cfgLift]
    refine ⟨?_, ?_⟩
    · change Post (envShift off env) (envShift off (envSplice off env c.env))
      rw [envShift_envSplice]
      exact hpost
    · intro r hr
      change envSplice off env c.env r = env r
      simp [envSplice, hr]
  · intro r hr
    rw [hinit, stepDet_iter_cfgLift]
    change envSplice off env c.env r = env r
    by_cases hlt : r < off
    · simp [envSplice, hlt]
    · simp only [envSplice, hlt, ↓reduceIte]
      have hr' : r - off ∉ p.mods := fun hm => hr ((mem_mods_shift_iff off r p).mpr ⟨by omega, hm⟩)
      rw [hfr (r - off) hr']
      simp only [envShift]
      congr 1; omega
  · rw [hinit, stepDet_iter_cfgLift]
    exact hcost

/-- Lift a `BitWhile.Runs` execution to a shifted `DetSpec` starting from an environment holding
`inp` at `off` and `0` above `off`. -/
theorem detSpec_of_runs_shift (off : ℕ) {p : DetProg} {inp out : Val} {B : ℕ}
    (h : BitWhile.Runs p inp out B) :
    DetSpec (p.shift off)
      (fun env => env off = inp ∧ ∀ k > 0, env (off + k) = .int 0)
      (fun env env' => env' (off + 1) = out ∧ ∀ r < off, env' r = env r)
      (fun _ => B) := by
  intro env ⟨hoff, hhi⟩
  obtain ⟨n, hd, hout, hcost⟩ := h
  set c := stepDet^[n] (initCfg p inp)
  have hsh : envShift off env = initEnv inp := by
    funext k
    cases k with
    | zero => simpa [envShift, initEnv] using hoff
    | succ k =>
        simp only [envShift, initEnv, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [Nat.add_comm]
        exact hhi (k + 1) (Nat.succ_pos k)
  have hinit : (⟨env, [p.shift off], 0⟩ : Cfg false) = cfgLift off env (initCfg p inp) := by
    simp [cfgLift, initCfg, ← hsh, envSplice_envShift]
  refine ⟨n, ?_, ?_, ?_, ?_⟩
  · rw [hinit, stepDet_iter_cfgLift]
    change c.todo.map (Stmt.shift off) = []
    rw [hd]; rfl
  · rw [hinit, stepDet_iter_cfgLift]
    refine ⟨?_, ?_⟩
    · change envSplice off env c.env (off + 1) = out
      simp only [envSplice, show ¬ off + 1 < off by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      exact hout
    · intro r hr
      change envSplice off env c.env r = env r
      simp [envSplice, hr]
  · intro r hr
    have hfr := (stepDet_iter_frame n ⟨env, [p.shift off], 0⟩).2 r
    simp only [listMods_singleton] at hfr
    exact hfr hr
  · rw [hinit, stepDet_iter_cfgLift]
    exact hcost

/-- Call a register-`0`-input, register-`1`-output program `p` with argument from `argReg`,
storing the result in `dstReg`, using only registers `≥ off` as scratch. -/
def callProg (p : DetProg) (argReg dstReg off : ℕ) : DetProg :=
  .assign off (.var argReg) ;;
  p.shift off ;;
  .assign dstReg (.var (off + 1))

lemma mem_mods_callProg {p : DetProg} {argReg dstReg off r : ℕ}
    (hr : r ∈ (callProg p argReg dstReg off).mods) :
    r = dstReg ∨ off ≤ r := by
  simp only [callProg, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | hr | rfl
  · exact Or.inr le_rfl
  · exact Or.inr (mem_mods_shift hr)
  · exact Or.inl rfl

theorem callProg_spec {p : DetProg} {inp out : Val} {B : ℕ}
    (hp : DetSpec p (fun env => env 0 = inp) (fun _ env' => env' 1 = out) (fun _ => B))
    (argReg dstReg off : ℕ) :
    DetSpec (callProg p argReg dstReg off)
      (fun env => env argReg = inp)
      (fun env env' => env' dstReg = out ∧ ∀ r < off, r ≠ dstReg → env' r = env r)
      (fun _ => 2 + inp.bitLen + B + out.bitLen) := by
  unfold callProg
  have h1 : DetSpec (.assign off (.var argReg))
      (fun env => env argReg = inp)
      (fun env env₁ => env₁ = envSet env off inp)
      (fun _ => inp.bitLen) :=
    detSpec_assign_const off (.var argReg) _ (fun _ => inp) inp.bitLen
      (fun env h => by simp [evalExpr, h])
      (fun env h => by simp [evalExpr, h])
  have h2 := detSpec_shift off hp
  have h3 : DetSpec (.assign dstReg (.var (off + 1)))
      (fun env₂ => env₂ (off + 1) = out)
      (fun env₂ env₃ => env₃ = envSet env₂ dstReg out)
      (fun _ => out.bitLen) :=
    detSpec_assign_const dstReg (.var (off + 1)) _ (fun _ => out) out.bitLen
      (fun env₂ h => by simp [evalExpr, h])
      (fun env₂ h => by simp [evalExpr, h])
  have h23 : DetSpec (p.shift off ;; .assign dstReg (.var (off + 1)))
      (fun env₁ => envShift off env₁ 0 = inp)
      (fun env₁ env₃ => env₃ dstReg = out ∧ ∀ r < off, r ≠ dstReg → env₃ r = env₁ r)
      (fun _ => 1 + B + out.bitLen) :=
    detSpec_seq_const h2 h3
      (fun _ env₂ _ ⟨h2out, _⟩ _ => by
        simpa [envShift, Nat.add_comm] using h2out)
      (fun env₁ env₂ env₃ _ ⟨_, h2fr⟩ h3eq _ _ => by
        refine ⟨by rw [h3eq, envSet_self], fun r hr hne => ?_⟩
        rw [h3eq, envSet_ne _ hne, h2fr r hr])
  have h123 : DetSpec (.assign off (.var argReg) ;; p.shift off ;; .assign dstReg (.var (off + 1)))
      (fun env => env argReg = inp)
      (fun env env₃ => env₃ dstReg = out ∧ ∀ r < off, r ≠ dstReg → env₃ r = env r)
      (fun _ => 1 + inp.bitLen + (1 + B + out.bitLen)) :=
    detSpec_seq_const h1 h23
      (fun env env₁ _ h1eq _ => by
        simp [envShift, h1eq])
      (fun env env₁ env₃ _ h1eq ⟨h3out, h3fr⟩ _ _ => by
        refine ⟨h3out, fun r hr hne => ?_⟩
        rw [h3fr r hr hne, h1eq, envSet_ne _ (by omega)])
  exact detSpec_weaken h123 (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => by omega)

/-- Framed call rule: preserves any invariant `P` depending only on registers `< off` other than
`dstReg`. -/
theorem callProg_frame {p : DetProg} {inp out : Val} {B : ℕ}
    (hp : DetSpec p (fun env => env 0 = inp) (fun _ env' => env' 1 = out) (fun _ => B))
    (argReg dstReg off : ℕ) (P : (ℕ → Val) → Prop)
    (hP : ∀ env env', (∀ r < off, r ≠ dstReg → env' r = env r) → P env → P env') :
    DetSpec (callProg p argReg dstReg off)
      (fun env => env argReg = inp ∧ P env)
      (fun _ env' => env' dstReg = out ∧ P env')
      (fun _ => 2 + inp.bitLen + B + out.bitLen) :=
  detSpec_weaken (callProg_spec hp argReg dstReg off)
    (fun _ h => h.1)
    (fun env env' h ⟨hout, hfr⟩ _ => ⟨hout, hP env env' hfr h.2⟩)
    (fun _ _ => le_rfl)

/-! ## Part 2: `GenCtx`, `Small`, and the core `Gen` combinator library -/

/-- Uniform generation context: parameter type `X`, problem size `size ≥ 2`, and polynomially
bounded input encoding `input : X → Val`. -/
structure GenCtx.{u} where
  X : Type u
  size : X → ℕ
  input : X → Val
  ge : ∀ x, 2 ≤ size x
  small : ∃ k, ∀ x, (input x).bitLen ≤ polyBd k (size x)

/-- Polynomial boundedness relative to a `GenCtx`. -/
def Small.{u} (Γ : GenCtx.{u}) (f : Γ.X → ℕ) : Prop :=
  ∃ k, ∀ x, f x ≤ polyBd k (Γ.size x)

lemma nat_le_polyBd_self (c n : ℕ) : c ≤ polyBd c n := by
  unfold polyBd
  induction c with
  | zero => simp
  | succ c ih =>
      rw [pow_succ]
      have h1 : 1 ≤ (n + 2) ^ c := Nat.one_le_pow c (n + 2) (by omega)
      nlinarith

lemma polyBd_comp_le {n : ℕ} (hn : 2 ≤ n) (k₁ k₂ : ℕ) :
    polyBd k₁ (polyBd k₂ n) ≤ polyBd (k₁ * (k₂ + 1)) n := by
  have hstep : polyBd k₂ n + 2 ≤ polyBd (k₂ + 1) n := by
    unfold polyBd
    rw [pow_succ']
    have h1 : 1 ≤ (n + 2) ^ k₂ := Nat.one_le_pow k₂ (n + 2) (by omega)
    nlinarith
  unfold polyBd at hstep ⊢
  calc ((n + 2) ^ k₂ + 2) ^ k₁
      ≤ ((n + 2) ^ (k₂ + 1)) ^ k₁ := Nat.pow_le_pow_left hstep k₁
    _ = (n + 2) ^ ((k₂ + 1) * k₁) := (pow_mul (n + 2) (k₂ + 1) k₁).symm
    _ = (n + 2) ^ (k₁ * (k₂ + 1)) := by rw [Nat.mul_comm]

namespace Small

lemma const {Γ : GenCtx} (c : ℕ) : Small Γ (fun _ => c) :=
  ⟨c, fun x => nat_le_polyBd_self c (Γ.size x)⟩

lemma size {Γ : GenCtx} : Small Γ Γ.size :=
  ⟨1, fun x => by simp [BitWhile.polyBd]⟩

lemma input {Γ : GenCtx} : Small Γ (fun x => (Γ.input x).bitLen) :=
  Γ.small

lemma mono {Γ : GenCtx} {f g : Γ.X → ℕ} (hg : Small Γ g) (h : ∀ x, f x ≤ g x) : Small Γ f := by
  rcases hg with ⟨k, hk⟩
  exact ⟨k, fun x => le_trans (h x) (hk x)⟩

lemma add {Γ : GenCtx} {f g : Γ.X → ℕ} (hf : Small Γ f) (hg : Small Γ g) :
    Small Γ (fun x => f x + g x) := by
  rcases hf with ⟨k₁, hk₁⟩
  rcases hg with ⟨k₂, hk₂⟩
  refine ⟨max k₁ k₂ + 1, fun x => ?_⟩
  exact le_trans (Nat.add_le_add (hk₁ x) (hk₂ x)) (polyBd_add_le k₁ k₂ (Γ.size x))

lemma mul {Γ : GenCtx} {f g : Γ.X → ℕ} (hf : Small Γ f) (hg : Small Γ g) :
    Small Γ (fun x => f x * g x) := by
  rcases hf with ⟨k₁, hk₁⟩
  rcases hg with ⟨k₂, hk₂⟩
  refine ⟨k₁ + k₂, fun x => ?_⟩
  exact le_trans (Nat.mul_le_mul (hk₁ x) (hk₂ x)) (polyBd_mul_le k₁ k₂ (Γ.size x))

lemma pow_const {Γ : GenCtx} {f : Γ.X → ℕ} (hf : Small Γ f) (d : ℕ) :
    Small Γ (fun x => f x ^ d) := by
  rcases hf with ⟨k, hk⟩
  refine ⟨k * d, fun x => ?_⟩
  calc f x ^ d ≤ (BitWhile.polyBd k (Γ.size x)) ^ d := Nat.pow_le_pow_left (hk x) d
    _ = BitWhile.polyBd (k * d) (Γ.size x) := by unfold BitWhile.polyBd; rw [← pow_mul]

lemma max_of {Γ : GenCtx} {f g : Γ.X → ℕ} (hf : Small Γ f) (hg : Small Γ g) :
    Small Γ (fun x => max (f x) (g x)) :=
  mono (add hf hg) (fun x => by omega)

lemma polyBd {Γ : GenCtx} {f : Γ.X → ℕ} (hf : Small Γ f) (k : ℕ) :
    Small Γ (fun x => BitWhile.polyBd k (f x)) := by
  rcases hf with ⟨k₂, hk₂⟩
  refine ⟨k * (k₂ + 1), fun x => ?_⟩
  exact le_trans (polyBd_mono_right (hk₂ x)) (polyBd_comp_le (Γ.ge x) k k₂)

lemma of_le_mul {Γ : GenCtx} {f g : Γ.X → ℕ} (c : ℕ) (hg : Small Γ g)
    (h : ∀ x, f x ≤ c * g x) : Small Γ f :=
  mono (mul (const c) hg) h

lemma of_bitLen {Γ : GenCtx} {f : Γ.X → Val} {g : Γ.X → ℕ}
    (hf : Small Γ (fun x => (f x).bitLen)) (h : ∀ x, g x ≤ (f x).bitLen) : Small Γ g :=
  mono hf h

lemma natSize {Γ : GenCtx} {f : Γ.X → ℕ} (hf : Small Γ f) :
    Small Γ (fun x => (f x).size) :=
  mono hf (fun x => nat_size_le_self (f x))

lemma bitLen_valOfNat {Γ : GenCtx} {f : Γ.X → ℕ} (hf : Small Γ f) :
    Small Γ (fun x => (valOfNat (f x)).bitLen) :=
  mono (add hf (const 2)) (fun x => by
    have := nat_size_le_self (f x)
    simp only [BitWhile.bitLen_valOfNat]; omega)

lemma bitLen_valOfBool {Γ : GenCtx} (f : Γ.X → Bool) :
    Small Γ (fun x => (valOfBool (f x)).bitLen) :=
  mono (const 3) (fun x => bitLen_valOfBool_le (f x))

lemma length_of_arr {Γ : GenCtx} {xs : Γ.X → List Val}
    (h : Small Γ (fun x => (Val.arr (xs x)).bitLen)) :
    Small Γ (fun x => (xs x).length) :=
  mono h (fun x => by
    have := Val.two_mul_length_add_one_le_bitLen (xs x)
    omega)

lemma sum_fin {Γ : GenCtx} {n : Γ.X → ℕ} {f : ∀ x, Fin (n x) → ℕ}
    (hn : Small Γ n) (hf : ∃ k, ∀ x (i : Fin (n x)), f x i ≤ BitWhile.polyBd k (Γ.size x)) :
    Small Γ (fun x => ∑ i : Fin (n x), f x i) := by
  rcases hf with ⟨k, hk⟩
  refine mono (mul hn ⟨k, fun _ => le_rfl⟩) fun x => ?_
  calc ∑ i : Fin (n x), f x i
      ≤ ∑ _i : Fin (n x), BitWhile.polyBd k (Γ.size x) :=
        Finset.sum_le_sum fun i _ => hk x i
    _ = n x * BitWhile.polyBd k (Γ.size x) := by simp

end Small

/-- Uniform polynomial-time `BitWhile` generator for `f : Γ.X → Val`:
`prog` is a computable `DetProg` that reads `Γ.input x` from register `0`, writes `f x` to
register `1` (matching `BitWhile.Runs`), and halts in `polyBd k (Γ.size x)` bit operations
regardless of initial registers `> 0`. -/
structure Gen.{u} (Γ : GenCtx.{u}) (f : Γ.X → Val) where
  prog : DetProg
  spec_exists : ∃ k, ∀ x, DetSpec prog (fun env => env 0 = Γ.input x) (fun _ env' => env' 1 = f x)
    (fun _ => polyBd k (Γ.size x))
  small : Small Γ (fun x => (f x).bitLen)

namespace Gen

/-- Chosen polynomial degree exponent of a generator. -/
noncomputable def k {Γ : GenCtx} {f : Γ.X → Val} (g : Gen Γ f) : ℕ :=
  Classical.choose g.spec_exists

/-- Uniform `DetSpec` of `g.prog` with polynomial bound `polyBd g.k (Γ.size x)`. -/
theorem spec {Γ : GenCtx} {f : Γ.X → Val} (g : Gen Γ f) (x : Γ.X) :
    DetSpec g.prog (fun env => env 0 = Γ.input x) (fun _ env' => env' 1 = f x)
      (fun _ => polyBd g.k (Γ.size x)) :=
  Classical.choose_spec g.spec_exists x

/-- Every `Gen` yields a `BitWhile.Runs` execution directly on `g.prog`. -/
theorem runs {Γ : GenCtx} {f : Γ.X → Val} (g : Gen Γ f) (x : Γ.X) :
    BitWhile.Runs g.prog (Γ.input x) (f x) (polyBd g.k (Γ.size x)) :=
  detSpec_to_runs (g.spec x) rfl (fun _ h _ => h) le_rfl

/-- Construct a computable `Gen` from a `DetSpec` with an explicit degree `k`. -/
def ofSpec {Γ : GenCtx} {f : Γ.X → Val} (prog : DetProg) (k : ℕ)
    (spec : ∀ x, DetSpec prog (fun env => env 0 = Γ.input x) (fun _ env' => env' 1 = f x)
      (fun _ => polyBd k (Γ.size x))) : Gen Γ f where
  prog := prog
  spec_exists := ⟨k, spec⟩
  small := by
    refine Small.mono (Small.add Γ.small (Small.of_le_mul 2 ⟨k, fun _ => le_rfl⟩ (fun _ => le_rfl)))
      fun x => ?_
    have hr : BitWhile.Runs prog (Γ.input x) (f x) (polyBd k (Γ.size x)) :=
      detSpec_to_runs (spec x) rfl (fun _ h _ => h) le_rfl
    exact hr.bitLen_out_le_tight

/-- Construct a computable `Gen` from an existential `Small Γ` cost bound and `DetSpec`. -/
def ofSmallSpec {Γ : GenCtx} {f : Γ.X → Val} (prog : DetProg)
    (h : ∃ B : Γ.X → ℕ, Small Γ B ∧
      ∀ x, DetSpec prog (fun env => env 0 = Γ.input x) (fun _ env' => env' 1 = f x)
        (fun _ => B x)) : Gen Γ f where
  prog := prog
  spec_exists := by
    rcases h with ⟨B, ⟨k, hk⟩, hspec⟩
    exact ⟨k, fun x => detSpec_weaken (hspec x) (fun _ h => h) (fun _ _ _ hp _ => hp)
      (fun _ _ => hk x)⟩
  small := by
    rcases h with ⟨B, hB, hspec⟩
    refine Small.mono (Small.add Γ.small (Small.of_le_mul 2 hB (fun _ => le_rfl))) fun x => ?_
    have hr : BitWhile.Runs prog (Γ.input x) (f x) (B x) :=
      detSpec_to_runs (hspec x) rfl (fun _ h _ => h) le_rfl
    exact hr.bitLen_out_le_tight

/-- Replace the target function by a pointwise equal function without changing the program. -/
def congr {Γ : GenCtx} {f f' : Γ.X → Val} (g : Gen Γ f) (h : ∀ x, f x = f' x) : Gen Γ f' where
  prog := g.prog
  spec_exists := by
    rcases g.spec_exists with ⟨k, hk⟩
    exact ⟨k, fun x => by simpa [h x] using hk x⟩
  small := by
    have hm := g.small
    simpa [h] using hm

/-! ### Arity-1, arity-2, and arity-3 expression-lifting combinators -/

/-- Lift a unary expression `op (.var 2)` on top of a generator `g`. -/
def unaryOp {Γ : GenCtx} {f : Γ.X → Val} (op : Expr → Expr) (val : Γ.X → Val) (cost : Γ.X → ℕ)
    (g : Gen Γ f)
    (hval : ∀ x env, env 2 = f x → (evalExpr env (op (.var 2))).1 = val x)
    (hcost : ∀ x env, env 2 = f x → (evalExpr env (op (.var 2))).2 ≤ cost x)
    (hSmallCost : Small Γ cost) : Gen Γ val :=
  ofSmallSpec (callProg g.prog 0 2 4 ;; .assign 1 (op (.var 2))) (by
    rcases g.spec_exists with ⟨kg, hkg⟩
    refine ⟨fun x => 1 + (2 + (Γ.input x).bitLen + polyBd kg (Γ.size x) + (f x).bitLen) + cost x,
      ?_, fun x => ?_⟩
    · have hcall : Small Γ (fun x => 2 + (Γ.input x).bitLen + polyBd kg (Γ.size x) + (f x).bitLen) :=
        Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨kg, fun _ => le_rfl⟩) g.small
      exact Small.add (Small.add (Small.const 1) hcall) hSmallCost
    · have h1 := callProg_spec (hkg x) 0 2 4
      have h2 : DetSpec (.assign 1 (op (.var 2)))
          (fun env => env 2 = f x)
          (fun env env' => env' = envSet env 1 (val x))
          (fun _ => cost x) :=
        detSpec_assign_const 1 (op (.var 2)) _ (fun _ => val x) (cost x)
          (fun env h => hval x env h) (fun env h => hcost x env h)
      exact detSpec_seq_const h1 h2
        (fun _ _ _ hp _ => hp.1)
        (fun _ _ _ _ _ hp₂ _ _ => by rw [hp₂, envSet_self]))

/-- Lift a binary expression `op (.var 2) (.var 3)` on top of generators `g₁, g₂`. -/
def binaryOp {Γ : GenCtx} {f₁ f₂ : Γ.X → Val} (op : Expr → Expr → Expr)
    (val : Γ.X → Val) (cost : Γ.X → ℕ)
    (g₁ : Gen Γ f₁) (g₂ : Gen Γ f₂)
    (hval : ∀ x env, env 2 = f₁ x → env 3 = f₂ x →
      (evalExpr env (op (.var 2) (.var 3))).1 = val x)
    (hcost : ∀ x env, env 2 = f₁ x → env 3 = f₂ x →
      (evalExpr env (op (.var 2) (.var 3))).2 ≤ cost x)
    (hSmallCost : Small Γ cost) : Gen Γ val :=
  ofSmallSpec
    (callProg g₁.prog 0 2 4 ;; callProg g₂.prog 0 3 4 ;; .assign 1 (op (.var 2) (.var 3)))
    (by
      rcases g₁.spec_exists with ⟨k₁, hk₁⟩
      rcases g₂.spec_exists with ⟨k₂, hk₂⟩
      let B₁ : Γ.X → ℕ := fun x => 2 + (Γ.input x).bitLen + polyBd k₁ (Γ.size x) + (f₁ x).bitLen
      let B₂ : Γ.X → ℕ := fun x => 2 + (Γ.input x).bitLen + polyBd k₂ (Γ.size x) + (f₂ x).bitLen
      have hB₁ : Small Γ B₁ :=
        Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨k₁, fun _ => le_rfl⟩) g₁.small
      have hB₂ : Small Γ B₂ :=
        Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨k₂, fun _ => le_rfl⟩) g₂.small
      refine ⟨fun x => 1 + B₁ x + (1 + B₂ x + cost x),
        Small.add (Small.add (Small.const 1) hB₁) (Small.add (Small.add (Small.const 1) hB₂) hSmallCost),
        fun x => ?_⟩
      have h1 := callProg_frame (hk₁ x) 0 2 4 (fun env => env 0 = Γ.input x)
        (fun env env' hfr h0 => by rw [hfr 0 (by omega) (by omega)]; exact h0)
      have h2 := callProg_frame (hk₂ x) 0 3 4 (fun env => env 2 = f₁ x)
        (fun env env' hfr h2 => by rw [hfr 2 (by omega) (by omega)]; exact h2)
      have h3 : DetSpec (.assign 1 (op (.var 2) (.var 3)))
          (fun env => env 2 = f₁ x ∧ env 3 = f₂ x)
          (fun env env' => env' = envSet env 1 (val x))
          (fun _ => cost x) :=
        detSpec_assign_const 1 (op (.var 2) (.var 3)) _ (fun _ => val x) (cost x)
          (fun env h => hval x env h.1 h.2) (fun env h => hcost x env h.1 h.2)
      have h23 : DetSpec (callProg g₂.prog 0 3 4 ;; .assign 1 (op (.var 2) (.var 3)))
          (fun env => env 0 = Γ.input x ∧ env 2 = f₁ x)
          (fun _ env' => env' 1 = val x)
          (fun _ => 1 + B₂ x + cost x) :=
        detSpec_seq_const h2 h3
          (fun _ _ _ hp _ => ⟨hp.2, hp.1⟩)
          (fun _ _ _ _ _ hp₂ _ _ => by rw [hp₂, envSet_self])
      have h1' : DetSpec (callProg g₁.prog 0 2 4)
          (fun env => env 0 = Γ.input x)
          (fun _ env' => env' 2 = f₁ x ∧ env' 0 = Γ.input x)
          (fun _ => B₁ x) :=
        detSpec_weaken h1 (fun _ h => ⟨h, h⟩) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
      exact detSpec_seq_const h1' h23
        (fun _ _ _ hp _ => ⟨hp.2, hp.1⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂))

/-- Lift a ternary expression `op (.var 2) (.var 3) (.var 4)` on top of generators `g₁, g₂, g₃`. -/
def ternaryOp {Γ : GenCtx} {f₁ f₂ f₃ : Γ.X → Val} (op : Expr → Expr → Expr → Expr)
    (val : Γ.X → Val) (cost : Γ.X → ℕ)
    (g₁ : Gen Γ f₁) (g₂ : Gen Γ f₂) (g₃ : Gen Γ f₃)
    (hval : ∀ x env, env 2 = f₁ x → env 3 = f₂ x → env 4 = f₃ x →
      (evalExpr env (op (.var 2) (.var 3) (.var 4))).1 = val x)
    (hcost : ∀ x env, env 2 = f₁ x → env 3 = f₂ x → env 4 = f₃ x →
      (evalExpr env (op (.var 2) (.var 3) (.var 4))).2 ≤ cost x)
    (hSmallCost : Small Γ cost) : Gen Γ val :=
  ofSmallSpec
    (callProg g₁.prog 0 2 5 ;; callProg g₂.prog 0 3 5 ;; callProg g₃.prog 0 4 5 ;;
      .assign 1 (op (.var 2) (.var 3) (.var 4)))
    (by
      rcases g₁.spec_exists with ⟨k₁, hk₁⟩
      rcases g₂.spec_exists with ⟨k₂, hk₂⟩
      rcases g₃.spec_exists with ⟨k₃, hk₃⟩
      let B₁ : Γ.X → ℕ := fun x => 2 + (Γ.input x).bitLen + polyBd k₁ (Γ.size x) + (f₁ x).bitLen
      let B₂ : Γ.X → ℕ := fun x => 2 + (Γ.input x).bitLen + polyBd k₂ (Γ.size x) + (f₂ x).bitLen
      let B₃ : Γ.X → ℕ := fun x => 2 + (Γ.input x).bitLen + polyBd k₃ (Γ.size x) + (f₃ x).bitLen
      have hB₁ : Small Γ B₁ :=
        Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨k₁, fun _ => le_rfl⟩) g₁.small
      have hB₂ : Small Γ B₂ :=
        Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨k₂, fun _ => le_rfl⟩) g₂.small
      have hB₃ : Small Γ B₃ :=
        Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨k₃, fun _ => le_rfl⟩) g₃.small
      refine ⟨fun x => 1 + B₁ x + (1 + B₂ x + (1 + B₃ x + cost x)),
        Small.add (Small.add (Small.const 1) hB₁)
          (Small.add (Small.add (Small.const 1) hB₂) (Small.add (Small.add (Small.const 1) hB₃) hSmallCost)),
        fun x => ?_⟩
      have h1 := callProg_frame (hk₁ x) 0 2 5 (fun env => env 0 = Γ.input x)
        (fun env env' hfr h0 => by rw [hfr 0 (by omega) (by omega)]; exact h0)
      have h2 := callProg_frame (hk₂ x) 0 3 5 (fun env => env 0 = Γ.input x ∧ env 2 = f₁ x)
        (fun env env' hfr ⟨h0, h2⟩ =>
          ⟨by rw [hfr 0 (by omega) (by omega)]; exact h0,
           by rw [hfr 2 (by omega) (by omega)]; exact h2⟩)
      have h3 := callProg_frame (hk₃ x) 0 4 5 (fun env => env 2 = f₁ x ∧ env 3 = f₂ x)
        (fun env env' hfr ⟨h2, h3⟩ =>
          ⟨by rw [hfr 2 (by omega) (by omega)]; exact h2,
           by rw [hfr 3 (by omega) (by omega)]; exact h3⟩)
      have h4 : DetSpec (.assign 1 (op (.var 2) (.var 3) (.var 4)))
          (fun env => env 2 = f₁ x ∧ env 3 = f₂ x ∧ env 4 = f₃ x)
          (fun env env' => env' = envSet env 1 (val x))
          (fun _ => cost x) :=
        detSpec_assign_const 1 (op (.var 2) (.var 3) (.var 4)) _ (fun _ => val x) (cost x)
          (fun env h => hval x env h.1 h.2.1 h.2.2)
          (fun env h => hcost x env h.1 h.2.1 h.2.2)
      have h34 : DetSpec (callProg g₃.prog 0 4 5 ;; .assign 1 (op (.var 2) (.var 3) (.var 4)))
          (fun env => env 0 = Γ.input x ∧ env 2 = f₁ x ∧ env 3 = f₂ x)
          (fun _ env' => env' 1 = val x)
          (fun _ => 1 + B₃ x + cost x) :=
        detSpec_seq_const h3 h4
          (fun _ _ _ hp _ => ⟨hp.2.1, hp.2.2, hp.1⟩)
          (fun _ _ _ _ _ hp₂ _ _ => by rw [hp₂, envSet_self])
      have h234 : DetSpec (callProg g₂.prog 0 3 5 ;; callProg g₃.prog 0 4 5 ;;
            .assign 1 (op (.var 2) (.var 3) (.var 4)))
          (fun env => env 0 = Γ.input x ∧ env 2 = f₁ x)
          (fun _ env' => env' 1 = val x)
          (fun _ => 1 + B₂ x + (1 + B₃ x + cost x)) :=
        detSpec_seq_const
          (detSpec_weaken h2 (fun _ h => ⟨h.1, h⟩) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
          h34
          (fun _ _ _ hp _ => ⟨hp.2.1, hp.2.2, hp.1⟩)
          (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const
        (detSpec_weaken h1 (fun _ h => ⟨h, h⟩) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
        h234
        (fun _ _ _ hp _ => ⟨hp.2, hp.1⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂))

/-! ### Core generators: identity, constants, composition, bind, tuples, branching -/

/-- Identity generator returning `Γ.input x`. -/
def id {Γ : GenCtx} : Gen Γ Γ.input :=
  ofSmallSpec (.assign 1 (.var 0))
    ⟨fun x => (Γ.input x).bitLen, Γ.small, fun x =>
      detSpec_weaken (detSpec_assign_const 1 (.var 0) (fun env => env 0 = Γ.input x)
        (fun _ => Γ.input x) (Γ.input x).bitLen
        (fun env h => by simp [evalExpr, h])
        (fun env h => by simp [evalExpr, h]))
        (fun _ h => h) (fun _ _ _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)⟩

/-- Build a constant `Expr` evaluating to any fixed `Val`. -/
def exprOfVal : Val → Expr
  | .int z => .const z
  | .arr xs => exprOfValPush .emptyArr xs
where
  exprOfValPush (acc : Expr) : List Val → Expr
    | [] => acc
    | x :: xs => exprOfValPush (.push acc (exprOfVal x)) xs

mutual
private lemma evalExpr_exprOfValPush (xs : List Val) :
    ∀ (acc : Expr) (ys : List Val) (ca : ℕ),
      (∀ env, evalExpr env acc = (.arr ys, ca)) →
      ∃ c, ∀ env, evalExpr env (exprOfVal.exprOfValPush acc xs) = (.arr (ys ++ xs), c) := by
  cases xs with
  | nil =>
      intro acc ys ca hacc
      exact ⟨ca, fun env => by simpa [exprOfVal.exprOfValPush] using hacc env⟩
  | cons x xs =>
      intro acc ys ca hacc
      obtain ⟨cx, hcx⟩ := evalExpr_exprOfVal x
      obtain ⟨c, hc⟩ := evalExpr_exprOfValPush xs (.push acc (exprOfVal x)) (ys ++ [x])
        (ca + cx + (Val.arr ys).bitLen + x.bitLen) (fun env => by
          simp [evalExpr, hacc env, hcx env])
      exact ⟨c, fun env => by
        simpa [exprOfVal.exprOfValPush, List.append_assoc] using hc env⟩
termination_by sizeOf xs
decreasing_by all_goals (simp_wf; try omega)

private lemma evalExpr_exprOfVal (v : Val) :
    ∃ c, ∀ env, evalExpr env (exprOfVal v) = (v, c) := by
  cases v with
  | int z => exact ⟨z.natAbs.size + 2, fun _ => rfl⟩
  | arr xs =>
      obtain ⟨c, hc⟩ := evalExpr_exprOfValPush xs .emptyArr [] 1 (fun _ => rfl)
      exact ⟨c, fun env => by simpa [exprOfVal] using hc env⟩
termination_by sizeOf v
decreasing_by all_goals (simp_wf; try omega)
end

/-- Constant generator returning any fixed `Val`. -/
def const {Γ : GenCtx} (v : Val) : Gen Γ (fun _ => v) :=
  ofSmallSpec (.assign 1 (exprOfVal v)) (by
    obtain ⟨c, hc⟩ := evalExpr_exprOfVal v
    refine ⟨fun _ => c, Small.const c, fun _ => ?_⟩
    exact detSpec_weaken (detSpec_assign_const 1 (exprOfVal v) _ (fun _ => v) c
      (fun env _ => by rw [hc env])
      (fun env _ => by rw [hc env]))
      (fun _ h => h) (fun _ _ _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl))

/-- Constant natural number generator. -/
def constNat {Γ : GenCtx} (n : ℕ) : Gen Γ (fun _ => valOfNat n) := const (valOfNat n)

/-- Constant integer generator. -/
def constInt {Γ : GenCtx} (z : ℤ) : Gen Γ (fun _ => valOfInt z) := const (valOfInt z)

/-- Constant boolean generator. -/
def constBool {Γ : GenCtx} (b : Bool) : Gen Γ (fun _ => valOfBool b) := const (valOfBool b)

/-- Constant empty array generator. -/
def emptyArr {Γ : GenCtx} : Gen Γ (fun _ => Val.arr []) := const (.arr [])

/-- Pull back a generator along a context map whose input is generated by `gIn`. -/
def precomp {Γ₁ Γ₂ : GenCtx} {h : Γ₁.X → Γ₂.X} {f : Γ₂.X → Val}
    (gIn : Gen Γ₁ (fun x => Γ₂.input (h x)))
    (hSize : Small Γ₁ (fun x => Γ₂.size (h x)))
    (g : Gen Γ₂ f) : Gen Γ₁ (fun x => f (h x)) :=
  ofSmallSpec (callProg gIn.prog 0 2 4 ;; callProg g.prog 2 1 4) (by
    rcases gIn.spec_exists with ⟨kIn, hkIn⟩
    rcases g.spec_exists with ⟨kg, hkg⟩
    have hfSmall : Small Γ₁ (fun x => (f (h x)).bitLen) := by
      rcases g.small with ⟨kf, hkf⟩
      exact Small.mono (Small.polyBd hSize kf) (fun x => hkf (h x))
    let B₁ : Γ₁.X → ℕ := fun x =>
      2 + (Γ₁.input x).bitLen + polyBd kIn (Γ₁.size x) + (Γ₂.input (h x)).bitLen
    let B₂ : Γ₁.X → ℕ := fun x =>
      2 + (Γ₂.input (h x)).bitLen + polyBd kg (Γ₂.size (h x)) + (f (h x)).bitLen
    have hB₁ : Small Γ₁ B₁ :=
      Small.add (Small.add (Small.add (Small.const 2) Γ₁.small) ⟨kIn, fun _ => le_rfl⟩) gIn.small
    have hB₂ : Small Γ₁ B₂ :=
      Small.add (Small.add (Small.add (Small.const 2) gIn.small) (Small.polyBd hSize kg)) hfSmall
    refine ⟨fun x => 1 + B₁ x + B₂ x, Small.add (Small.add (Small.const 1) hB₁) hB₂, fun x => ?_⟩
    exact detSpec_seq_const (callProg_spec (hkIn x) 0 2 4) (callProg_spec (hkg (h x)) 2 1 4)
      (fun _ _ _ hp _ => hp.1)
      (fun _ _ _ _ _ hp₂ _ _ => hp₂.1))

/-- Pull back a generator along a context map preserving `input`. -/
def comp {Γ₁ Γ₂ : GenCtx} {h : Γ₁.X → Γ₂.X} {f : Γ₂.X → Val}
    (hIn : ∀ x, Γ₂.input (h x) = Γ₁.input x)
    (hSize : Small Γ₁ (fun x => Γ₂.size (h x)))
    (g : Gen Γ₂ f) : Gen Γ₁ (fun x => f (h x)) :=
  ofSmallSpec g.prog (by
    rcases g.spec_exists with ⟨kg, hkg⟩
    refine ⟨fun x => polyBd kg (Γ₂.size (h x)), Small.polyBd hSize kg, fun x => ?_⟩
    have hs := hkg (h x)
    simpa [hIn x] using hs)

/-- Construct a 1-element array `[f x]`. -/
def arr1 {Γ : GenCtx} {f : Γ.X → Val} (g : Gen Γ f) : Gen Γ (fun x => Val.arr [f x]) :=
  unaryOp (fun a => .push .emptyArr a) (fun x => Val.arr [f x])
    (fun x => 2 + 2 * (f x).bitLen) g
    (fun x env h2 => by simp [evalExpr, h2])
    (fun x env h2 => by simp [evalExpr, h2]; omega)
    (Small.add (Small.const 2) (Small.of_le_mul 2 g.small (fun _ => le_rfl)))

/-- Construct a 2-element pair array `valOfPair (f₁ x) (f₂ x)`. -/
def pair {Γ : GenCtx} {f₁ f₂ : Γ.X → Val} (g₁ : Gen Γ f₁) (g₂ : Gen Γ f₂) :
    Gen Γ (fun x => valOfPair (f₁ x) (f₂ x)) :=
  binaryOp ePair (fun x => valOfPair (f₁ x) (f₂ x))
    (fun x => 4 + 3 * (f₁ x).bitLen + 2 * (f₂ x).bitLen) g₁ g₂
    (fun x env h2 h3 => by simp [ePair, evalExpr, h2, h3, valOfPair])
    (fun x env h2 h3 => by simp [ePair, evalExpr, h2, h3]; omega)
    (Small.add (Small.add (Small.const 4) (Small.of_le_mul 3 g₁.small (fun _ => le_rfl)))
      (Small.of_le_mul 2 g₂.small (fun _ => le_rfl)))

/-- Alias for `pair` producing `Val.arr [f₁ x, f₂ x]`. -/
abbrev arr2 {Γ : GenCtx} {f₁ f₂ : Γ.X → Val} (g₁ : Gen Γ f₁) (g₂ : Gen Γ f₂) :
    Gen Γ (fun x => Val.arr [f₁ x, f₂ x]) := pair g₁ g₂

/-- Project the first component of a pair `valOfPair (f₁ x) (f₂ x)`. -/
def fst {Γ : GenCtx} {f₁ f₂ : Γ.X → Val} (g : Gen Γ (fun x => valOfPair (f₁ x) (f₂ x))) :
    Gen Γ f₁ :=
  unaryOp (fun p => .get p (.const 0)) f₁
    (fun x => 4 + 2 * (valOfPair (f₁ x) (f₂ x)).bitLen) g
    (fun x env h2 => by simp [evalExpr, h2, valOfPair])
    (fun x env h2 => by simp [evalExpr, h2, valOfPair]; omega)
    (Small.add (Small.const 4) (Small.of_le_mul 2 g.small (fun _ => le_rfl)))

/-- Project the second component of a pair `valOfPair (f₁ x) (f₂ x)`. -/
def snd {Γ : GenCtx} {f₁ f₂ : Γ.X → Val} (g : Gen Γ (fun x => valOfPair (f₁ x) (f₂ x))) :
    Gen Γ f₂ :=
  unaryOp (fun p => .get p (.const 1)) f₂
    (fun x => 6 + 2 * (valOfPair (f₁ x) (f₂ x)).bitLen) g
    (fun x env h2 => by simp [evalExpr, h2, valOfPair])
    (fun x env h2 => by
      have h1 : (1 : ℕ).size = 1 := nat_size_one
      simp [evalExpr, h2, valOfPair, h1]; omega)
    (Small.add (Small.const 6) (Small.of_le_mul 2 g.small (fun _ => le_rfl)))

/-- Construct a 3-element array `valOfTriple (f₁ x) (f₂ x) (f₃ x)`. -/
def triple {Γ : GenCtx} {f₁ f₂ f₃ : Γ.X → Val}
    (g₁ : Gen Γ f₁) (g₂ : Gen Γ f₂) (g₃ : Gen Γ f₃) :
    Gen Γ (fun x => valOfTriple (f₁ x) (f₂ x) (f₃ x)) :=
  ternaryOp eTriple (fun x => valOfTriple (f₁ x) (f₂ x) (f₃ x))
    (fun x => 7 + 4 * (f₁ x).bitLen + 3 * (f₂ x).bitLen + 2 * (f₃ x).bitLen) g₁ g₂ g₃
    (fun x env h2 h3 h4 => by simp [eTriple, evalExpr, h2, h3, h4, valOfTriple])
    (fun x env h2 h3 h4 => by simp [eTriple, evalExpr, h2, h3, h4]; omega)
    (Small.add
      (Small.add (Small.add (Small.const 7) (Small.of_le_mul 4 g₁.small (fun _ => le_rfl)))
        (Small.of_le_mul 3 g₂.small (fun _ => le_rfl)))
      (Small.of_le_mul 2 g₃.small (fun _ => le_rfl)))

/-- Alias for `triple` producing `Val.arr [f₁ x, f₂ x, f₃ x]`. -/
abbrev arr3 {Γ : GenCtx} {f₁ f₂ f₃ : Γ.X → Val}
    (g₁ : Gen Γ f₁) (g₂ : Gen Γ f₂) (g₃ : Gen Γ f₃) :
    Gen Γ (fun x => Val.arr [f₁ x, f₂ x, f₃ x]) := triple g₁ g₂ g₃

/-- Append one value onto the end of a `Val.arr`. -/
def pushArr {Γ : GenCtx} {xs : Γ.X → List Val} {v : Γ.X → Val}
    (ga : Gen Γ (fun x => Val.arr (xs x))) (gv : Gen Γ v) :
    Gen Γ (fun x => Val.arr (xs x ++ [v x])) :=
  binaryOp (fun a b => .push a b) (fun x => Val.arr (xs x ++ [v x]))
    (fun x => 2 * (Val.arr (xs x)).bitLen + 2 * (v x).bitLen) ga gv
    (fun x env h2 h3 => by simp [evalExpr, h2, h3])
    (fun x env h2 h3 => by simp [evalExpr, h2, h3]; omega)
    (Small.add (Small.of_le_mul 2 ga.small (fun _ => le_rfl))
      (Small.of_le_mul 2 gv.small (fun _ => le_rfl)))

/-- Construct a 4-element array `Val.arr [f₁ x, f₂ x, f₃ x, f₄ x]`. -/
def arr4 {Γ : GenCtx} {f₁ f₂ f₃ f₄ : Γ.X → Val}
    (g₁ : Gen Γ f₁) (g₂ : Gen Γ f₂) (g₃ : Gen Γ f₃) (g₄ : Gen Γ f₄) :
    Gen Γ (fun x => Val.arr [f₁ x, f₂ x, f₃ x, f₄ x]) :=
  congr (pushArr (arr3 g₁ g₂ g₃) g₄) (fun _ => rfl)

/-- Construct a 5-element array `Val.arr [f₁ x, f₂ x, f₃ x, f₄ x, f₅ x]`. -/
def arr5 {Γ : GenCtx} {f₁ f₂ f₃ f₄ f₅ : Γ.X → Val}
    (g₁ : Gen Γ f₁) (g₂ : Gen Γ f₂) (g₃ : Gen Γ f₃) (g₄ : Gen Γ f₄) (g₅ : Gen Γ f₅) :
    Gen Γ (fun x => Val.arr [f₁ x, f₂ x, f₃ x, f₄ x, f₅ x]) :=
  congr (pushArr (arr4 g₁ g₂ g₃ g₄) g₅) (fun _ => rfl)

/-- Extend context `Γ` by pairing `Γ.input x` with an auxiliary value `f₁ x`. -/
def bindCtx.{u} (Γ : GenCtx.{u}) {f₁ : Γ.X → Val} (hf₁ : Small Γ (fun x => (f₁ x).bitLen)) :
    GenCtx.{u} where
  X := Γ.X
  size := Γ.size
  input x := valOfPair (Γ.input x) (f₁ x)
  ge := Γ.ge
  small := Small.mono (Small.add (Small.add Γ.small hf₁) (Small.const 3))
    (fun x => by simp [bitLen_valOfPair])

/-- Sequential bind: compute `f₁ x` once and make `(Γ.input x, f₁ x)` available to `g₂`. -/
def bind {Γ : GenCtx} {f₁ f₂ : Γ.X → Val}
    (g₁ : Gen Γ f₁) (g₂ : Gen (bindCtx Γ g₁.small) f₂) : Gen Γ f₂ :=
  precomp (Γ₁ := Γ) (Γ₂ := bindCtx Γ g₁.small) (h := _root_.id) (pair Gen.id g₁) Small.size g₂

/-- Access the original context input inside `bindCtx`. -/
def bindOrig {Γ : GenCtx} {f₁ : Γ.X → Val} {hf₁ : Small Γ (fun x => (f₁ x).bitLen)} :
    Gen (bindCtx Γ hf₁) Γ.input :=
  fst (Γ := bindCtx Γ hf₁) Gen.id

/-- Access the bound value inside `bindCtx`. -/
def bindVal {Γ : GenCtx} {f₁ : Γ.X → Val} {hf₁ : Small Γ (fun x => (f₁ x).bitLen)} :
    Gen (bindCtx Γ hf₁) f₁ :=
  snd (Γ := bindCtx Γ hf₁) Gen.id

/-- Lift any generator on `Γ` into `bindCtx Γ hf₁`. -/
def liftBind {Γ : GenCtx} {f₁ f : Γ.X → Val} {hf₁ : Small Γ (fun x => (f₁ x).bitLen)}
    (g : Gen Γ f) : Gen (bindCtx Γ hf₁) f :=
  precomp (Γ₁ := bindCtx Γ hf₁) (Γ₂ := Γ) (h := _root_.id) (bindOrig (hf₁ := hf₁)) Small.size g

/-- Restrict a context `Γ` to the subtype `{x : Γ.X // P x}`. -/
def subCtx.{u} (Γ : GenCtx.{u}) (P : Γ.X → Prop) : GenCtx.{u} where
  X := { x : Γ.X // P x }
  size x := Γ.size x.1
  input x := Γ.input x.1
  ge x := Γ.ge x.1
  small := by
    rcases Γ.small with ⟨k, hk⟩
    exact ⟨k, fun x => hk x.1⟩

/-- Lift any generator on `Γ` to `subCtx Γ P`. -/
def liftSub {Γ : GenCtx} {P : Γ.X → Prop} {f : Γ.X → Val} (g : Gen Γ f) :
    Gen (subCtx Γ P) (fun x => f x.1) :=
  comp (Γ₁ := subCtx Γ P) (Γ₂ := Γ) (h := Subtype.val) (fun _ => rfl) Small.size g

/-- Dependent boolean branch: `gt` is only required on `c x = true`, `gf` only on `c x = false`. -/
def iteDep {Γ : GenCtx} {c : Γ.X → Bool} {f : Γ.X → Val}
    (cond : Gen Γ (fun x => valOfBool (c x)))
    (gt : Gen (subCtx Γ (fun x => c x = true)) (fun x => f x.1))
    (gf : Gen (subCtx Γ (fun x => c x = false)) (fun x => f x.1)) : Gen Γ f :=
  ofSmallSpec
    (callProg cond.prog 0 2 4 ;;
      .ite (.var 2) (callProg gt.prog 0 1 4) (callProg gf.prog 0 1 4))
    (by
      rcases cond.spec_exists with ⟨kc, hkc⟩
      rcases gt.spec_exists with ⟨kt, hkt⟩
      rcases gf.spec_exists with ⟨kf, hkf⟩
      let Bc : Γ.X → ℕ := fun x => 2 + (Γ.input x).bitLen + polyBd kc (Γ.size x) + 3
      let Bt : Γ.X → ℕ := fun x =>
        2 + (Γ.input x).bitLen + polyBd kt (Γ.size x) +
          ((Γ.input x).bitLen + 2 * polyBd kt (Γ.size x))
      let Bf : Γ.X → ℕ := fun x =>
        2 + (Γ.input x).bitLen + polyBd kf (Γ.size x) +
          ((Γ.input x).bitLen + 2 * polyBd kf (Γ.size x))
      have hBc : Small Γ Bc :=
        Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨kc, fun _ => le_rfl⟩) (Small.const 3)
      have hBt : Small Γ Bt :=
        Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨kt, fun _ => le_rfl⟩)
          (Small.add Γ.small (Small.of_le_mul 2 ⟨kt, fun _ => le_rfl⟩ (fun _ => le_rfl)))
      have hBf : Small Γ Bf :=
        Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨kf, fun _ => le_rfl⟩)
          (Small.add Γ.small (Small.of_le_mul 2 ⟨kf, fun _ => le_rfl⟩ (fun _ => le_rfl)))
      refine ⟨fun x => 1 + Bc x + (3 + max (Bt x) (Bf x)),
        Small.add (Small.add (Small.const 1) hBc) (Small.add (Small.const 3) (Small.max_of hBt hBf)),
        fun x => ?_⟩
      have hbc : (valOfBool (c x)).bitLen ≤ 3 := bitLen_valOfBool_le (c x)
      have h1 : DetSpec (callProg cond.prog 0 2 4)
          (fun env => env 0 = Γ.input x)
          (fun _ env' => env' 2 = valOfBool (c x) ∧ env' 0 = Γ.input x)
          (fun _ => Bc x) :=
        detSpec_weaken
          (callProg_frame (hkc x) 0 2 4 (fun env => env 0 = Γ.input x)
            (fun env env' hfr h0 => by rw [hfr 0 (by omega) (by omega)]; exact h0))
          (fun _ h => ⟨h, h⟩) (fun _ _ _ hp _ => hp) (fun _ _ => by dsimp [Bc]; omega)
      have hIte : DetSpec (.ite (.var 2) (callProg gt.prog 0 1 4) (callProg gf.prog 0 1 4))
          (fun env => env 0 = Γ.input x ∧ env 2 = valOfBool (c x))
          (fun _ env' => env' 1 = f x)
          (fun _ => 3 + max (Bt x) (Bf x)) := by
        refine detSpec_ite_const
          (fun env ⟨_, h2⟩ => by simp [evalExpr, h2]; exact hbc) ?_ ?_
        · intro env ⟨⟨h0, h2⟩, hbt⟩
          have hct : c x = true := by
            cases hcx : c x
            · simp [hcx, evalExpr, h2, valOfBool] at hbt
            · rfl
          let xt : (subCtx Γ (fun y => c y = true)).X := ⟨x, hct⟩
          have hr : BitWhile.Runs gt.prog (Γ.input x) (f x) (polyBd kt (Γ.size x)) :=
            detSpec_to_runs (hkt xt) rfl (fun _ h _ => h) le_rfl
          have hfx := hr.bitLen_out_le_tight
          exact detSpec_weaken (B' := fun _ => Bt x) (callProg_spec (hkt xt) 0 1 4)
            (fun _ h => h) (fun _ _ _ hp _ => hp.1)
            (fun _ _ => by dsimp only [Bt, subCtx, xt]; omega) env h0
        · intro env ⟨⟨h0, h2⟩, hbf⟩
          have hcf : c x = false := by
            cases hcx : c x
            · rfl
            · simp [hcx, evalExpr, h2, valOfBool] at hbf
          let xf : (subCtx Γ (fun y => c y = false)).X := ⟨x, hcf⟩
          have hr : BitWhile.Runs gf.prog (Γ.input x) (f x) (polyBd kf (Γ.size x)) :=
            detSpec_to_runs (hkf xf) rfl (fun _ h _ => h) le_rfl
          have hfx := hr.bitLen_out_le_tight
          exact detSpec_weaken (B' := fun _ => Bf x) (callProg_spec (hkf xf) 0 1 4)
            (fun _ h => h) (fun _ _ _ hp _ => hp.1)
            (fun _ _ => by dsimp only [Bf, subCtx, xf]; omega) env h0
      exact detSpec_seq_const h1 hIte
        (fun _ _ _ hp _ => ⟨hp.2, hp.1⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂))

/-- Non-dependent boolean branch. -/
def ite {Γ : GenCtx} {c : Γ.X → Bool} {ft ff : Γ.X → Val}
    (cond : Gen Γ (fun x => valOfBool (c x))) (gt : Gen Γ ft) (gf : Gen Γ ff) :
    Gen Γ (fun x => if c x then ft x else ff x) :=
  iteDep cond
    (congr (liftSub gt) (fun x => by have hx : c x.1 = true := x.2; simp [hx]))
    (congr (liftSub gf) (fun x => by have hx : c x.1 = false := x.2; simp [hx]))

/-! ### Primitive arithmetic, comparison, boolean, and array combinators -/

/-- Natural number addition `a x + b x`. -/
def addNat {Γ : GenCtx} {a b : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfNat (a x))) (gb : Gen Γ (fun x => valOfNat (b x))) :
    Gen Γ (fun x => valOfNat (a x + b x)) :=
  binaryOp .add (fun x => valOfNat (a x + b x))
    (fun x => 2 * (valOfNat (a x)).bitLen + 2 * (valOfNat (b x)).bitLen) ga gb
    (fun x env h2 h3 => by simp [evalExpr, h2, h3, valOfNat])
    (fun x env h2 h3 => by simp [evalExpr, h2, h3, valOfNat]; omega)
    (Small.add (Small.of_le_mul 2 ga.small (fun _ => le_rfl))
      (Small.of_le_mul 2 gb.small (fun _ => le_rfl)))

/-- Truncated natural number subtraction `a x - b x` (clamped at `0` when `a x < b x`). -/
def subNat {Γ : GenCtx} {a b : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfNat (a x))) (gb : Gen Γ (fun x => valOfNat (b x))) :
    Gen Γ (fun x => valOfNat (a x - b x)) :=
  ofSmallSpec
    (callProg ga.prog 0 2 4 ;; callProg gb.prog 0 3 4 ;;
      .ite (.le (.var 3) (.var 2))
        (.assign 1 (.sub (.var 2) (.var 3)))
        (.assign 1 (.const 0)))
    (by
      rcases ga.spec_exists with ⟨ka, hka⟩
      rcases gb.spec_exists with ⟨kb, hkb⟩
      let B₁ : Γ.X → ℕ := fun x => 2 + (Γ.input x).bitLen + polyBd ka (Γ.size x) + (valOfNat (a x)).bitLen
      let B₂ : Γ.X → ℕ := fun x => 2 + (Γ.input x).bitLen + polyBd kb (Γ.size x) + (valOfNat (b x)).bitLen
      let Bab : Γ.X → ℕ := fun x => 2 * (valOfNat (a x)).bitLen + 2 * (valOfNat (b x)).bitLen
      have hB₁ : Small Γ B₁ :=
        Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨ka, fun _ => le_rfl⟩) ga.small
      have hB₂ : Small Γ B₂ :=
        Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨kb, fun _ => le_rfl⟩) gb.small
      have hBab : Small Γ Bab :=
        Small.add (Small.of_le_mul 2 ga.small (fun _ => le_rfl))
          (Small.of_le_mul 2 gb.small (fun _ => le_rfl))
      refine ⟨fun x => 1 + B₁ x + (1 + B₂ x + (Bab x + max (Bab x) 2)),
        Small.add (Small.add (Small.const 1) hB₁)
          (Small.add (Small.add (Small.const 1) hB₂)
            (Small.add hBab (Small.max_of hBab (Small.const 2)))),
        fun x => ?_⟩
      have h1 := callProg_frame (hka x) 0 2 4 (fun env => env 0 = Γ.input x)
        (fun env env' hfr h0 => by rw [hfr 0 (by omega) (by omega)]; exact h0)
      have h2 := callProg_frame (hkb x) 0 3 4 (fun env => env 2 = valOfNat (a x))
        (fun env env' hfr h2 => by rw [hfr 2 (by omega) (by omega)]; exact h2)
      have hIte : DetSpec (.ite (.le (.var 3) (.var 2))
            (.assign 1 (.sub (.var 2) (.var 3))) (.assign 1 (.const 0)))
          (fun env => env 2 = valOfNat (a x) ∧ env 3 = valOfNat (b x))
          (fun _ env' => env' 1 = valOfNat (a x - b x))
          (fun _ => Bab x + max (Bab x) 2) := by
        refine detSpec_ite_const
          (fun env ⟨h2, h3⟩ => by simp [evalExpr, h2, h3, valOfNat, Bab]; omega) ?_ ?_
        · refine detSpec_weaken (detSpec_assign_const 1 (.sub (.var 2) (.var 3)) _
            (fun _ => valOfNat (a x - b x)) (Bab x) ?_ ?_)
            (fun _ h => h) (fun _ _ _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
          · intro env ⟨⟨h2, h3⟩, ht⟩
            have hle : b x ≤ a x := by
              simp only [evalExpr, h2, h3, valOfNat] at ht
              by_contra hlt
              have hnot : ¬ ((b x : ℤ) ≤ (a x : ℤ)) := by omega
              rw [if_neg hnot] at ht; simp at ht
            simp only [evalExpr, h2, h3, valOfNat]
            congr 1; omega
          · intro env ⟨⟨h2, h3⟩, _⟩
            simp [evalExpr, h2, h3, valOfNat, Bab]; omega
        · refine detSpec_weaken (detSpec_assign_const 1 (.const 0) _
            (fun _ => valOfNat (a x - b x)) 2 ?_ ?_)
            (fun _ h => h) (fun _ _ _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
          · intro env ⟨⟨h2, h3⟩, hf⟩
            have hlt : a x < b x := by
              simp only [evalExpr, h2, h3, valOfNat] at hf
              by_contra hge
              have hle : ((b x : ℤ) ≤ (a x : ℤ)) := by omega
              rw [if_pos hle] at hf; simp at hf
            have hsub : a x - b x = 0 := by omega
            simp [evalExpr, hsub, valOfNat]
          · intro _ _; simp [evalExpr]
      have h23 : DetSpec (callProg gb.prog 0 3 4 ;;
            .ite (.le (.var 3) (.var 2)) (.assign 1 (.sub (.var 2) (.var 3))) (.assign 1 (.const 0)))
          (fun env => env 0 = Γ.input x ∧ env 2 = valOfNat (a x))
          (fun _ env' => env' 1 = valOfNat (a x - b x))
          (fun _ => 1 + B₂ x + (Bab x + max (Bab x) 2)) :=
        detSpec_seq_const h2 hIte
          (fun _ _ _ hp _ => ⟨hp.2, hp.1⟩)
          (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const
        (detSpec_weaken h1 (fun _ h => ⟨h, h⟩) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
        h23 (fun _ _ _ hp _ => ⟨hp.2, hp.1⟩) (fun _ _ _ _ _ hp₂ _ _ => hp₂))

/-- Natural number multiplication `a x * b x`. -/
def mulNat {Γ : GenCtx} {a b : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfNat (a x))) (gb : Gen Γ (fun x => valOfNat (b x))) :
    Gen Γ (fun x => valOfNat (a x * b x)) :=
  binaryOp .mul (fun x => valOfNat (a x * b x))
    (fun x => (valOfNat (a x)).bitLen + (valOfNat (b x)).bitLen +
      (valOfNat (a x)).bitLen * (valOfNat (b x)).bitLen) ga gb
    (fun x env h2 h3 => by simp [evalExpr, h2, h3, valOfNat])
    (fun x env h2 h3 => by simp [evalExpr, h2, h3, valOfNat])
    (Small.add (Small.add ga.small gb.small) (Small.mul ga.small gb.small))

/-- Natural number Euclidean division `a x / b x`. -/
def divNat {Γ : GenCtx} {a b : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfNat (a x))) (gb : Gen Γ (fun x => valOfNat (b x))) :
    Gen Γ (fun x => valOfNat (a x / b x)) :=
  binaryOp .div (fun x => valOfNat (a x / b x))
    (fun x => (valOfNat (a x)).bitLen + (valOfNat (b x)).bitLen +
      (valOfNat (a x)).bitLen * (valOfNat (b x)).bitLen) ga gb
    (fun x env h2 h3 => by simp [evalExpr, h2, h3, valOfNat])
    (fun x env h2 h3 => by simp [evalExpr, h2, h3, valOfNat])
    (Small.add (Small.add ga.small gb.small) (Small.mul ga.small gb.small))

/-- Natural number remainder `a x % b x`. -/
def modNat {Γ : GenCtx} {a b : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfNat (a x))) (gb : Gen Γ (fun x => valOfNat (b x))) :
    Gen Γ (fun x => valOfNat (a x % b x)) :=
  binaryOp .mod (fun x => valOfNat (a x % b x))
    (fun x => (valOfNat (a x)).bitLen + (valOfNat (b x)).bitLen +
      (valOfNat (a x)).bitLen * (valOfNat (b x)).bitLen) ga gb
    (fun x env h2 h3 => by simp [evalExpr, h2, h3, valOfNat])
    (fun x env h2 h3 => by simp [evalExpr, h2, h3, valOfNat])
    (Small.add (Small.add ga.small gb.small) (Small.mul ga.small gb.small))

/-- Left bit-shift `a x * 2 ^ b x` (requires `Small Γ b` since output bit-length grows by `b x`). -/
def shiftLNat {Γ : GenCtx} {a b : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfNat (a x))) (gb : Gen Γ (fun x => valOfNat (b x)))
    (hb : Small Γ b) :
    Gen Γ (fun x => valOfNat (a x * 2 ^ b x)) :=
  binaryOp .shiftL (fun x => valOfNat (a x * 2 ^ b x))
    (fun x => 2 * (valOfNat (a x)).bitLen + (valOfNat (b x)).bitLen + b x + 1) ga gb
    (fun x env h2 h3 => by
      simp only [evalExpr, h2, h3, valOfNat, Int.toNat_natCast, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat])
    (fun x env h2 h3 => by
      simp only [evalExpr, h2, h3, valOfNat, Int.toNat_natCast]
      omega)
    (Small.add
      (Small.add (Small.add (Small.of_le_mul 2 ga.small (fun _ => le_rfl)) gb.small) hb)
      (Small.const 1))

/-- Right bit-shift `a x / 2 ^ b x` (no `Small Γ b` required). -/
def shiftRNat {Γ : GenCtx} {a b : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfNat (a x))) (gb : Gen Γ (fun x => valOfNat (b x))) :
    Gen Γ (fun x => valOfNat (a x / 2 ^ b x)) :=
  binaryOp .shiftR (fun x => valOfNat (a x / 2 ^ b x))
    (fun x => 2 * (valOfNat (a x)).bitLen + 2 * (valOfNat (b x)).bitLen) ga gb
    (fun x env h2 h3 => by
      simp only [evalExpr, h2, h3, valOfNat, Int.toNat_natCast]
      exact congrArg Val.int (by rw [Int.natCast_ediv, Int.natCast_pow]; rfl))
    (fun x env h2 h3 => by simp [evalExpr, h2, h3, valOfNat]; omega)
    (Small.add (Small.of_le_mul 2 ga.small (fun _ => le_rfl))
      (Small.of_le_mul 2 gb.small (fun _ => le_rfl)))

/-- Structural equality test `decide (f₁ x = f₂ x)`. -/
def eqVal {Γ : GenCtx} {f₁ f₂ : Γ.X → Val} (g₁ : Gen Γ f₁) (g₂ : Gen Γ f₂) :
    Gen Γ (fun x => valOfBool (decide (f₁ x = f₂ x))) :=
  binaryOp .eq (fun x => valOfBool (decide (f₁ x = f₂ x)))
    (fun x => 2 * (f₁ x).bitLen + 2 * (f₂ x).bitLen) g₁ g₂
    (fun x env h2 h3 => by
      simp only [evalExpr, h2, h3, valOfBool]
      by_cases h : f₁ x = f₂ x <;> simp [h])
    (fun x env h2 h3 => by simp [evalExpr, h2, h3]; omega)
    (Small.add (Small.of_le_mul 2 g₁.small (fun _ => le_rfl))
      (Small.of_le_mul 2 g₂.small (fun _ => le_rfl)))

/-- Natural number comparison `decide (a x ≤ b x)`. -/
def leNat {Γ : GenCtx} {a b : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfNat (a x))) (gb : Gen Γ (fun x => valOfNat (b x))) :
    Gen Γ (fun x => valOfBool (decide (a x ≤ b x))) :=
  binaryOp .le (fun x => valOfBool (decide (a x ≤ b x)))
    (fun x => 2 * (valOfNat (a x)).bitLen + 2 * (valOfNat (b x)).bitLen) ga gb
    (fun x env h2 h3 => by
      simp only [evalExpr, h2, h3, valOfNat, valOfBool]
      have hiff : ((a x : ℤ) ≤ (b x : ℤ)) ↔ a x ≤ b x := by exact_mod_cast Iff.rfl
      by_cases h : a x ≤ b x
      · simp [h, hiff.2 h]
      · simp [h, mt hiff.1 h])
    (fun x env h2 h3 => by simp [evalExpr, h2, h3, valOfNat]; omega)
    (Small.add (Small.of_le_mul 2 ga.small (fun _ => le_rfl))
      (Small.of_le_mul 2 gb.small (fun _ => le_rfl)))

/-- Natural number strict comparison `decide (a x < b x)`. -/
def ltNat {Γ : GenCtx} {a b : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfNat (a x))) (gb : Gen Γ (fun x => valOfNat (b x))) :
    Gen Γ (fun x => valOfBool (decide (a x < b x))) :=
  congr (leNat (addNat ga (constNat 1)) gb) (fun _ => rfl)

/-- Boolean conjunction `a x && b x`. -/
def boolAnd {Γ : GenCtx} {a b : Γ.X → Bool}
    (ga : Gen Γ (fun x => valOfBool (a x))) (gb : Gen Γ (fun x => valOfBool (b x))) :
    Gen Γ (fun x => valOfBool (a x && b x)) :=
  binaryOp .mul (fun x => valOfBool (a x && b x)) (fun _ => 20) ga gb
    (fun x env h2 h3 => by cases ha : a x <;> cases hb : b x <;> simp [ha, hb, evalExpr, h2, h3, valOfBool])
    (fun x env h2 h3 => by
      cases ha : a x <;> cases hb : b x <;> simp [ha, hb, evalExpr, h2, h3, valOfBool])
    (Small.const 20)

/-- Boolean disjunction `a x || b x`. -/
def boolOr {Γ : GenCtx} {a b : Γ.X → Bool}
    (ga : Gen Γ (fun x => valOfBool (a x))) (gb : Gen Γ (fun x => valOfBool (b x))) :
    Gen Γ (fun x => valOfBool (a x || b x)) :=
  binaryOp (fun e₁ e₂ => .le (.const 1) (.add e₁ e₂)) (fun x => valOfBool (a x || b x))
    (fun _ => 30) ga gb
    (fun x env h2 h3 => by cases ha : a x <;> cases hb : b x <;> simp [ha, hb, evalExpr, h2, h3, valOfBool])
    (fun x env h2 h3 => by
      (cases ha : a x <;> cases hb : b x <;> simp [ha, hb, evalExpr, h2, h3, valOfBool]); decide)
    (Small.const 30)

/-- Boolean negation `!a x`. -/
def boolNot {Γ : GenCtx} {a : Γ.X → Bool} (ga : Gen Γ (fun x => valOfBool (a x))) :
    Gen Γ (fun x => valOfBool (!a x)) :=
  unaryOp (fun e => .eq e (.const 0)) (fun x => valOfBool (!a x)) (fun _ => 20) ga
    (fun x env h2 => by cases ha : a x <;> simp [ha, evalExpr, h2, valOfBool])
    (fun x env h2 => by cases ha : a x <;> simp [ha, evalExpr, h2, valOfBool])
    (Small.const 20)

/-- Boolean exclusive-OR `xor (a x) (b x)`. -/
def boolXor {Γ : GenCtx} {a b : Γ.X → Bool}
    (ga : Gen Γ (fun x => valOfBool (a x))) (gb : Gen Γ (fun x => valOfBool (b x))) :
    Gen Γ (fun x => valOfBool (xor (a x) (b x))) :=
  binaryOp (fun e₁ e₂ => .mod (.add e₁ e₂) (.const 2)) (fun x => valOfBool (xor (a x) (b x)))
    (fun _ => 60) ga gb
    (fun x env h2 h3 => by cases ha : a x <;> cases hb : b x <;> simp [ha, hb, evalExpr, h2, h3, valOfBool])
    (fun x env h2 h3 => by
      cases ha : a x <;> cases hb : b x <;> simp [ha, hb, evalExpr, h2, h3, valOfBool] <;> decide)
    (Small.const 60)

/-- Total array indexing with default `.int 0` (`xs.getD i (.int 0)`). -/
def getArrD {Γ : GenCtx} {xs : Γ.X → List Val} {i : Γ.X → ℕ}
    (ga : Gen Γ (fun x => Val.arr (xs x))) (gi : Gen Γ (fun x => valOfNat (i x))) :
    Gen Γ (fun x => (xs x).getD (i x) (.int 0)) :=
  binaryOp .get (fun x => (xs x).getD (i x) (.int 0))
    (fun x => 2 * (Val.arr (xs x)).bitLen + 2 * (valOfNat (i x)).bitLen) ga gi
    (fun x env h2 h3 => by simp [evalExpr, h2, h3, valOfNat])
    (fun x env h2 h3 => by simp [evalExpr, h2, h3, valOfNat]; omega)
    (Small.add (Small.of_le_mul 2 ga.small (fun _ => le_rfl))
      (Small.of_le_mul 2 gi.small (fun _ => le_rfl)))

/-- In-bounds array indexing `(xs x)[i x]`. -/
def getArr {Γ : GenCtx} {xs : Γ.X → List Val} {i : Γ.X → ℕ}
    (ga : Gen Γ (fun x => Val.arr (xs x))) (gi : Gen Γ (fun x => valOfNat (i x)))
    (hi : ∀ x, i x < (xs x).length) :
    Gen Γ (fun x => (xs x)[i x]'(hi x)) :=
  congr (getArrD ga gi) (fun x => by simp [List.getD_eq_getElem?_getD, hi x])

/-- In-bounds indexing into a `valOfFinVec` array. -/
def getFinVec {Γ : GenCtx} {α : Γ.X → Type*} {n : Γ.X → ℕ}
    {enc : ∀ x, α x → Val} {f : ∀ x, Fin (n x) → α x} {i : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfFinVec (enc x) (f x)))
    (gi : Gen Γ (fun x => valOfNat (i x)))
    (hi : ∀ x, i x < n x) :
    Gen Γ (fun x => enc x (f x ⟨i x, hi x⟩)) :=
  congr (getArrD (xs := fun x => (List.ofFn (f x)).map (enc x)) ga gi)
    (fun x => list_getD_valOfFinVec (enc x) (f x) (hi x))

/-- Array update `Val.arr ((xs x).set (i x) (v x))`. -/
def setArr {Γ : GenCtx} {xs : Γ.X → List Val} {i : Γ.X → ℕ} {v : Γ.X → Val}
    (ga : Gen Γ (fun x => Val.arr (xs x)))
    (gi : Gen Γ (fun x => valOfNat (i x)))
    (gv : Gen Γ v) :
    Gen Γ (fun x => Val.arr ((xs x).set (i x) (v x))) :=
  ternaryOp .set (fun x => Val.arr ((xs x).set (i x) (v x)))
    (fun x => 2 * (Val.arr (xs x)).bitLen + 2 * (valOfNat (i x)).bitLen + 2 * (v x).bitLen)
    ga gi gv
    (fun x env h2 h3 h4 => by simp [evalExpr, h2, h3, h4, valOfNat])
    (fun x env h2 h3 h4 => by simp [evalExpr, h2, h3, h4, valOfNat]; omega)
    (Small.add
      (Small.add (Small.of_le_mul 2 ga.small (fun _ => le_rfl))
        (Small.of_le_mul 2 gi.small (fun _ => le_rfl)))
      (Small.of_le_mul 2 gv.small (fun _ => le_rfl)))

/-- Array length `valOfNat (xs x).length`. -/
def lenArr {Γ : GenCtx} {xs : Γ.X → List Val} (ga : Gen Γ (fun x => Val.arr (xs x))) :
    Gen Γ (fun x => valOfNat (xs x).length) :=
  unaryOp .len (fun x => valOfNat (xs x).length)
    (fun x => 2 * (Val.arr (xs x)).bitLen) ga
    (fun x env h2 => by simp [evalExpr, h2, valOfNat])
    (fun x env h2 => by simp [evalExpr, h2]; omega)
    (Small.of_le_mul 2 ga.small (fun _ => le_rfl))

/-- Bit extraction `valOfBool ((a x).testBit (i x))` via `shiftR` and `mod 2`. -/
def testBitNat {Γ : GenCtx} {a i : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfNat (a x))) (gi : Gen Γ (fun x => valOfNat (i x))) :
    Gen Γ (fun x => valOfBool ((a x).testBit (i x))) :=
  congr (eqVal (modNat (shiftRNat ga gi) (constNat 2)) (constNat 1)) (fun x => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    congr 1
    simp [valOfNat_inj.eq_iff])

/-! ### Core loop combinator `Gen.scan` and derived array combinators -/

/-- Step argument `(x, i)` with `i < n x` for `Gen.scan` and `Gen.tabulate`. -/
structure ScanArg.{u} (Γ : GenCtx.{u}) (n : Γ.X → ℕ) where
  x : Γ.X
  i : ℕ
  hi : i < n x

/-- Step context for `Gen.scan`: input is `valOfTriple (Γ.input x) (valOfNat i) (s x i)`. -/
def scanStepCtx.{u} (Γ : GenCtx.{u}) (n : Γ.X → ℕ) (s : Γ.X → ℕ → Val)
    (hn : Small Γ n)
    (hs : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x)) : GenCtx.{u} where
  X := ScanArg Γ n
  size z := Γ.size z.x
  input z := valOfTriple (Γ.input z.x) (valOfNat z.i) (s z.x z.i)
  ge z := Γ.ge z.x
  small := by
    rcases Γ.small with ⟨k₀, hk₀⟩
    rcases hn with ⟨k₁, hk₁⟩
    rcases hs with ⟨k₂, hk₂⟩
    have hIn : Small ⟨ScanArg Γ n, fun z => Γ.size z.x, fun z => Γ.input z.x,
        fun z => Γ.ge z.x, ⟨k₀, fun z => hk₀ z.x⟩⟩
        (fun z => (Γ.input z.x).bitLen + (valOfNat z.i).bitLen + (s z.x z.i).bitLen + 4) := by
      refine Small.add (Small.add (Small.add ⟨k₀, fun z => hk₀ z.x⟩ ?_) ?_) (Small.const 4)
      · refine Small.mono (Small.add ⟨k₁, fun z => hk₁ z.x⟩ (Small.const 2)) fun z => ?_
        have hsz : z.i.size ≤ z.i := nat_size_le_self z.i
        have hlt := z.hi
        simp only [bitLen_valOfNat]; omega
      · exact ⟨k₂, fun z => hk₂ z.x z.i (le_of_lt z.hi)⟩
    rcases hIn with ⟨k, hk⟩
    exact ⟨k, fun z => by simpa [bitLen_valOfTriple] using hk z⟩

/-- Access `Γ.input z.x` inside `scanStepCtx`. -/
def scanOrig {Γ : GenCtx} {n : Γ.X → ℕ} {s : Γ.X → ℕ → Val}
    {hn : Small Γ n} {hs : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x)} :
    Gen (scanStepCtx Γ n s hn hs) (fun z => Γ.input z.x) :=
  congr
    (getArrD (Γ := scanStepCtx Γ n s hn hs)
      (xs := fun z => [Γ.input z.x, valOfNat z.i, s z.x z.i]) Gen.id (constNat 0))
    (fun _ => rfl)

/-- Access `valOfNat z.i` inside `scanStepCtx`. -/
def scanIdx {Γ : GenCtx} {n : Γ.X → ℕ} {s : Γ.X → ℕ → Val}
    {hn : Small Γ n} {hs : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x)} :
    Gen (scanStepCtx Γ n s hn hs) (fun z => valOfNat z.i) :=
  congr
    (getArrD (Γ := scanStepCtx Γ n s hn hs)
      (xs := fun z => [Γ.input z.x, valOfNat z.i, s z.x z.i]) Gen.id (constNat 1))
    (fun _ => rfl)

/-- Access `s z.x z.i` inside `scanStepCtx`. -/
def scanState {Γ : GenCtx} {n : Γ.X → ℕ} {s : Γ.X → ℕ → Val}
    {hn : Small Γ n} {hs : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x)} :
    Gen (scanStepCtx Γ n s hn hs) (fun z => s z.x z.i) :=
  congr
    (getArrD (Γ := scanStepCtx Γ n s hn hs)
      (xs := fun z => [Γ.input z.x, valOfNat z.i, s z.x z.i]) Gen.id (constNat 2))
    (fun _ => rfl)

/-- Lift a generator on `Γ` into `scanStepCtx`. -/
def liftScan {Γ : GenCtx} {n : Γ.X → ℕ} {s : Γ.X → ℕ → Val}
    {hn : Small Γ n} {hs : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x)}
    {f : Γ.X → Val} (g : Gen Γ f) :
    Gen (scanStepCtx Γ n s hn hs) (fun z => f z.x) :=
  precomp (Γ₁ := scanStepCtx Γ n s hn hs) (Γ₂ := Γ) (h := ScanArg.x)
    (scanOrig (hn := hn) (hs := hs)) Small.size g

/-- **Core counted loop combinator `Gen.scan`:** iterates `step` for `i = 0, ..., n x - 1`
updating state `s x i ↦ s x (i + 1)` starting from `init = s x 0`, and returns `s x (n x)`. -/
def scan {Γ : GenCtx} (n : Γ.X → ℕ) (s : Γ.X → ℕ → Val)
    (count : Gen Γ (fun x => valOfNat (n x)))
    (countSmall : Small Γ n)
    (init : Gen Γ (fun x => s x 0))
    (stateSmall : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x))
    (step : Gen (scanStepCtx Γ n s countSmall stateSmall) (fun z => s z.x (z.i + 1))) :
    Gen Γ (fun x => s x (n x)) :=
  ofSmallSpec
    (callProg count.prog 0 2 6 ;;
      callProg init.prog 0 4 6 ;;
      progFor 3 2 (
        .assign 5 (eTriple (.var 0) (.var 3) (.var 4)) ;;
        callProg step.prog 5 4 6
      ) ;;
      .assign 1 (.var 4))
    (by
      rcases count.spec_exists with ⟨kc, hkc⟩
      rcases init.spec_exists with ⟨ki, hki⟩
      rcases step.spec_exists with ⟨kst, hkst⟩
      rcases stateSmall with ⟨ks, hks⟩
      let Bs : Γ.X → ℕ := fun x => polyBd ks (Γ.size x)
      let Bin : Γ.X → ℕ := fun x => (Γ.input x).bitLen
      let Bn : Γ.X → ℕ := fun x => (valOfNat (n x)).bitLen
      let Bbody : Γ.X → ℕ := fun x =>
        1 + (7 + 4 * Bin x + 3 * Bn x + 2 * Bs x) +
        (2 + (Bin x + Bn x + Bs x + 4) + polyBd kst (Γ.size x) + Bs x)
      let Bc : Γ.X → ℕ := fun x => 2 + Bin x + polyBd kc (Γ.size x) + Bn x
      let Bi : Γ.X → ℕ := fun x => 2 + Bin x + polyBd ki (Γ.size x) + Bs x
      let Bfor : Γ.X → ℕ := fun x =>
        1 + 2 + (n x * ((5 * (n x).size + 17) + (1 + Bbody x + (2 * (n x).size + 10))) +
          (5 * (n x).size + 17))
      have hBs : Small Γ Bs := ⟨ks, fun _ => le_rfl⟩
      have hBn : Small Γ Bn := count.small
      have hNsz : Small Γ (fun x => (n x).size) := Small.natSize countSmall
      have hBody : Small Γ Bbody :=
        Small.add
          (Small.add (Small.const 1)
            (Small.add (Small.add (Small.add (Small.const 7)
              (Small.of_le_mul 4 Γ.small (fun _ => le_rfl)))
              (Small.of_le_mul 3 hBn (fun _ => le_rfl)))
              (Small.of_le_mul 2 hBs (fun _ => le_rfl))))
          (Small.add (Small.add (Small.add (Small.const 2)
            (Small.add (Small.add (Small.add Γ.small hBn) hBs) (Small.const 4)))
            ⟨kst, fun _ => le_rfl⟩) hBs)
      have h5 : Small Γ (fun x => 5 * (n x).size + 17) :=
        Small.add (Small.of_le_mul 5 hNsz (fun _ => le_rfl)) (Small.const 17)
      have h2 : Small Γ (fun x => 2 * (n x).size + 10) :=
        Small.add (Small.of_le_mul 2 hNsz (fun _ => le_rfl)) (Small.const 10)
      have hFor : Small Γ Bfor :=
        Small.add (Small.add (Small.const 1) (Small.const 2))
          (Small.add (Small.mul countSmall (Small.add h5 (Small.add (Small.add (Small.const 1) hBody) h2))) h5)
      have hBc : Small Γ Bc :=
        Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨kc, fun _ => le_rfl⟩) hBn
      have hBi : Small Γ Bi :=
        Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨ki, fun _ => le_rfl⟩) hBs
      refine ⟨fun x => 1 + Bc x + (1 + Bi x + (1 + Bfor x + Bs x)),
        Small.add (Small.add (Small.const 1) hBc)
          (Small.add (Small.add (Small.const 1) hBi) (Small.add (Small.add (Small.const 1) hFor) hBs)),
        fun x => ?_⟩
      have hs0 : (s x 0).bitLen ≤ Bs x := hks x 0 (Nat.zero_le _)
      have hsn : (s x (n x)).bitLen ≤ Bs x := hks x (n x) le_rfl
      have h1 := callProg_frame (hkc x) 0 2 6 (fun env => env 0 = Γ.input x)
        (fun env env' hfr h0 => by rw [hfr 0 (by omega) (by omega)]; exact h0)
      have h2 : DetSpec (callProg init.prog 0 4 6)
          (fun env => env 0 = Γ.input x ∧ env 2 = valOfNat (n x))
          (fun _ env' => env' 4 = s x 0 ∧ env' 0 = Γ.input x ∧ env' 2 = valOfNat (n x))
          (fun _ => Bi x) :=
        detSpec_weaken
          (callProg_frame (hki x) 0 4 6 (fun env => env 0 = Γ.input x ∧ env 2 = valOfNat (n x))
            (fun env env' hfr ⟨h0, h2⟩ =>
              ⟨by rw [hfr 0 (by omega) (by omega)]; exact h0,
               by rw [hfr 2 (by omega) (by omega)]; exact h2⟩))
          (fun _ h => ⟨h.1, h⟩) (fun _ _ _ hp _ => hp)
          (fun _ _ => by dsimp only [Bi, Bin, Bs] at hs0 ⊢; omega)
      set body : DetProg :=
        .assign 5 (eTriple (.var 0) (.var 3) (.var 4)) ;;
        callProg step.prog 5 4 6
      have h3_notin : 3 ∉ body.mods := by
        simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton, not_or]
        refine ⟨by omega, fun h => ?_⟩
        rcases mem_mods_callProg h with h | h <;> omega
      have h2_notin : 2 ∉ body.mods := by
        simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton, not_or]
        refine ⟨by omega, fun h => ?_⟩
        rcases mem_mods_callProg h with h | h <;> omega
      have hForSpec : DetSpec (progFor 3 2 body)
          (fun env => (env 0 = Γ.input x ∧ env 4 = s x 0) ∧ env 2 = valOfNat (n x))
          (fun _ env' => (env' 0 = Γ.input x ∧ env' 4 = s x (n x)) ∧
            env' 3 = valOfNat (n x) ∧ env' 2 = valOfNat (n x))
          (fun _ => Bfor x) :=
        detSpec_for 3 2 (n x) body
          (fun i env => env 0 = Γ.input x ∧ env 4 = s x i) (Bbody x)
          (by omega) h3_notin h2_notin
          (fun i env v ⟨h0, h4⟩ => ⟨by rw [envSet_ne _ (by omega)]; exact h0,
            by rw [envSet_ne _ (by omega)]; exact h4⟩)
          (fun i hi => by
            let z : ScanArg Γ n := ⟨x, i, hi⟩
            have hsi : (s x i).bitLen ≤ Bs x := hks x i (le_of_lt hi)
            have hsi1 : (s x (i + 1)).bitLen ≤ Bs x := hks x (i + 1) hi
            have hbi : (valOfNat i).bitLen ≤ Bn x := by
              simp only [Bn, bitLen_valOfNat]
              have := nat_size_mono (le_of_lt hi)
              omega
            have hTrip : DetSpec (.assign 5 (eTriple (.var 0) (.var 3) (.var 4)))
                (fun env => (env 0 = Γ.input x ∧ env 4 = s x i) ∧
                  env 3 = valOfNat i ∧ env 2 = valOfNat (n x))
                (fun env env₁ => env₁ = envSet env 5 (valOfTriple (Γ.input x) (valOfNat i) (s x i)))
                (fun _ => 7 + 4 * Bin x + 3 * Bn x + 2 * Bs x) :=
              detSpec_assign_const 5 (eTriple (.var 0) (.var 3) (.var 4)) _
                (fun _ => valOfTriple (Γ.input x) (valOfNat i) (s x i))
                (7 + 4 * Bin x + 3 * Bn x + 2 * Bs x)
                (fun env ⟨⟨h0, h4⟩, h3, _⟩ => by simp [eTriple, evalExpr, h0, h3, h4, valOfTriple])
                (fun env ⟨⟨h0, h4⟩, h3, _⟩ => by
                  simp only [bitLen_valOfNat] at hbi
                  simp [eTriple, evalExpr, h0, h3, h4, Bin]; omega)
            have hStep : DetSpec (callProg step.prog 5 4 6)
                (fun env => env 5 = valOfTriple (Γ.input x) (valOfNat i) (s x i) ∧
                  env 0 = Γ.input x)
                (fun _ env' => env' 4 = s x (i + 1) ∧ env' 0 = Γ.input x)
                (fun _ => 2 + (Bin x + Bn x + Bs x + 4) + polyBd kst (Γ.size x) + Bs x) :=
              detSpec_weaken
                (callProg_frame (hkst z) 5 4 6 (fun env => env 0 = Γ.input x)
                  (fun env env' hfr h0 => by rw [hfr 0 (by omega) (by omega)]; exact h0))
                (fun _ h => h) (fun _ _ _ hp _ => hp)
                (fun _ _ => by
                  change 2 + (valOfTriple (Γ.input x) (valOfNat i) (s x i)).bitLen +
                    polyBd kst (Γ.size x) + (s x (i + 1)).bitLen ≤ _
                  rw [bitLen_valOfTriple]
                  dsimp only [Bin]; omega)
            exact detSpec_seq_const hTrip hStep
              (fun env env₁ ⟨⟨h0, _⟩, _, _⟩ h1eq _ =>
                ⟨by rw [h1eq, envSet_self], by rw [h1eq, envSet_ne _ (by omega)]; exact h0⟩)
              (fun _ _ _ _ _ hp₂ _ _ => ⟨hp₂.2, hp₂.1⟩))
      have hFin : DetSpec (.assign 1 (.var 4))
          (fun env => (env 0 = Γ.input x ∧ env 4 = s x (n x)) ∧
            env 3 = valOfNat (n x) ∧ env 2 = valOfNat (n x))
          (fun _ env' => env' 1 = s x (n x))
          (fun _ => Bs x) :=
        detSpec_weaken (detSpec_assign_const 1 (.var 4) _ (fun _ => s x (n x)) (Bs x)
          (fun env h => by dsimp only [evalExpr]; exact h.1.2)
          (fun env h => by dsimp only [evalExpr]; rw [h.1.2]; exact hsn))
          (fun _ h => h) (fun _ _ _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
      have hForFin : DetSpec (progFor 3 2 body ;; .assign 1 (.var 4))
          (fun env => (env 0 = Γ.input x ∧ env 4 = s x 0) ∧ env 2 = valOfNat (n x))
          (fun _ env' => env' 1 = s x (n x))
          (fun _ => 1 + Bfor x + Bs x) :=
        detSpec_seq_const hForSpec hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h2For : DetSpec (callProg init.prog 0 4 6 ;; progFor 3 2 body ;; .assign 1 (.var 4))
          (fun env => env 0 = Γ.input x ∧ env 2 = valOfNat (n x))
          (fun _ env' => env' 1 = s x (n x))
          (fun _ => 1 + Bi x + (1 + Bfor x + Bs x)) :=
        detSpec_seq_const h2 hForFin
          (fun _ _ _ hp _ => ⟨⟨hp.2.1, hp.1⟩, hp.2.2⟩)
          (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const
        (detSpec_weaken h1 (fun _ h => ⟨h, h⟩) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
        h2For
        (fun _ _ _ hp _ => ⟨hp.2, hp.1⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂))

/-- Context `(Γ.input x, valOfNat i)` for `i < n x`, used by `Gen.tabulate` and `Gen.flatMapArr`. -/
def finArgCtx.{u} (Γ : GenCtx.{u}) (n : Γ.X → ℕ) (hn : Small Γ n) : GenCtx.{u} where
  X := ScanArg Γ n
  size z := Γ.size z.x
  input z := valOfPair (Γ.input z.x) (valOfNat z.i)
  ge z := Γ.ge z.x
  small := by
    rcases Γ.small with ⟨k₀, hk₀⟩
    rcases hn with ⟨k₁, hk₁⟩
    have hsum : Small ⟨ScanArg Γ n, fun z => Γ.size z.x, fun z => Γ.input z.x,
        fun z => Γ.ge z.x, ⟨k₀, fun z => hk₀ z.x⟩⟩
        (fun z => (Γ.input z.x).bitLen + (valOfNat z.i).bitLen + 3) := by
      refine Small.add (Small.add ⟨k₀, fun z => hk₀ z.x⟩ ?_) (Small.const 3)
      refine Small.mono (Small.add ⟨k₁, fun z => hk₁ z.x⟩ (Small.const 2)) fun z => ?_
      have := nat_size_le_self z.i
      have := z.hi
      simp only [bitLen_valOfNat]; omega
    rcases hsum with ⟨k, hk⟩
    exact ⟨k, fun z => by simpa [bitLen_valOfPair] using hk z⟩

/-- Access `Γ.input z.x` inside `finArgCtx`. -/
def finOrig {Γ : GenCtx} {n : Γ.X → ℕ} {hn : Small Γ n} :
    Gen (finArgCtx Γ n hn) (fun z => Γ.input z.x) :=
  fst (Γ := finArgCtx Γ n hn) Gen.id

/-- Access `valOfNat z.i` inside `finArgCtx`. -/
def finIdx {Γ : GenCtx} {n : Γ.X → ℕ} {hn : Small Γ n} :
    Gen (finArgCtx Γ n hn) (fun z => valOfNat z.i) :=
  snd (Γ := finArgCtx Γ n hn) Gen.id

/-- Lift a generator on `Γ` into `finArgCtx`. -/
def liftFin {Γ : GenCtx} {n : Γ.X → ℕ} {hn : Small Γ n} {f : Γ.X → Val} (g : Gen Γ f) :
    Gen (finArgCtx Γ n hn) (fun z => f z.x) :=
  precomp (Γ₁ := finArgCtx Γ n hn) (Γ₂ := Γ) (h := ScanArg.x) (finOrig (hn := hn)) Small.size g

/-- Build `valOfFinVec _root_.id (f x)` by tabulating `elem` for `i = 0, ..., n x - 1`. -/
def tabulate {Γ : GenCtx} (n : Γ.X → ℕ) (f : ∀ x, Fin (n x) → Val)
    (count : Gen Γ (fun x => valOfNat (n x)))
    (countSmall : Small Γ n)
    (elem : Gen (finArgCtx Γ n countSmall) (fun z => f z.x ⟨z.i, z.hi⟩)) :
    Gen Γ (fun x => valOfFinVec _root_.id (f x)) :=
  let pref : Γ.X → ℕ → List Val := fun x i =>
    List.ofFn (fun j : Fin (min i (n x)) => f x ⟨j.1, by omega⟩)
  have hStateSmall : ∃ k, ∀ x i, i ≤ n x → (Val.arr (pref x i)).bitLen ≤ polyBd k (Γ.size x) := by
    rcases elem.small with ⟨ke, hke⟩
    have hsm : Small Γ (fun x => 1 + n x * (1 + polyBd ke (Γ.size x))) :=
      Small.add (Small.const 1) (Small.mul countSmall (Small.add (Small.const 1) ⟨ke, fun _ => le_rfl⟩))
    rcases hsm with ⟨k, hk⟩
    refine ⟨k, fun x i hi => ?_⟩
    have hlen : (Val.arr (pref x i)).bitLen ≤ 1 + min i (n x) * (1 + polyBd ke (Γ.size x)) := by
      have h := bitLen_valOfFinVec_le (enc := _root_.id)
        (f := fun j : Fin (min i (n x)) => f x ⟨j.1, by omega⟩) (B := polyBd ke (Γ.size x))
        (fun j => hke ⟨x, j.1, by omega⟩)
      simpa [pref, valOfFinVec, valOfList] using h
    have hmin : min i (n x) ≤ n x := min_le_right i (n x)
    exact le_trans hlen (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmin) 1) (hk x))
  let s : Γ.X → ℕ → Val := fun x i => Val.arr (pref x i)
  let step : Gen (scanStepCtx Γ n s countSmall hStateSmall) (fun z => s z.x (z.i + 1)) :=
    congr
      (pushArr (Γ := scanStepCtx Γ n s countSmall hStateSmall)
        (xs := fun z => pref z.x z.i) scanState
        (precomp (Γ₁ := scanStepCtx Γ n s countSmall hStateSmall)
          (Γ₂ := finArgCtx Γ n countSmall) (h := _root_.id)
          (pair scanOrig scanIdx) Small.size elem))
      (fun z => by
        simp only [s, pref]
        congr 1
        have hm1 : min z.i (n z.x) = z.i := min_eq_left (le_of_lt z.hi)
        have hm2 : min (z.i + 1) (n z.x) = z.i + 1 := min_eq_left z.hi
        apply List.ext_getElem
        · simp [hm1, hm2]
        · intro j hj₁ hj₂
          simp only [List.length_append, List.length_ofFn, List.length_singleton, hm1] at hj₁
          rw [List.getElem_ofFn]
          by_cases hlt : j < z.i
          · rw [List.getElem_append_left (by simp [hm1, hlt]), List.getElem_ofFn]
          · have hjeq : j = z.i := by omega
            subst hjeq
            rw [List.getElem_append_right (by simp [hm1])]
            simp [hm1])
  congr
    (scan n s count countSmall (congr emptyArr (fun x => by simp [s, pref])) hStateSmall step)
    (fun x => by
      simp only [s, pref, valOfFinVec, valOfList, List.map_id]
      congr 1
      apply List.ext_getElem
      · simp
      · intro j hj₁ hj₂
        simp only [List.getElem_ofFn])

lemma Val.bitLen_arr_append (xs ys : List Val) :
    (Val.arr (xs ++ ys)).bitLen = (Val.arr xs).bitLen + (Val.arr ys).bitLen - 1 := by
  simp only [Val.bitLen_arr, List.map_append, List.sum_append]
  omega

lemma Val.bitLen_arr_reverse (xs : List Val) :
    (Val.arr xs.reverse).bitLen = (Val.arr xs).bitLen := by
  simp only [Val.bitLen_arr, List.map_reverse, List.sum_reverse]

lemma Val.bitLen_arr_take_le (xs : List Val) (i : ℕ) :
    (Val.arr (xs.take i)).bitLen ≤ (Val.arr xs).bitLen := by
  have h := Val.bitLen_arr_append (xs.take i) (xs.drop i)
  rw [List.take_append_drop] at h
  have hdrop := one_le_bitLen (Val.arr (xs.drop i))
  omega

/-- Concatenate two `Val.arr` lists. -/
def appendArr {Γ : GenCtx} {xs ys : Γ.X → List Val}
    (gx : Gen Γ (fun x => Val.arr (xs x))) (gy : Gen Γ (fun x => Val.arr (ys x))) :
    Gen Γ (fun x => Val.arr (xs x ++ ys x)) :=
  let n : Γ.X → ℕ := fun x => (ys x).length
  have hn : Small Γ n := Small.length_of_arr gy.small
  let s : Γ.X → ℕ → Val := fun x i => Val.arr (xs x ++ (ys x).take i)
  have hStateSmall : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x) := by
    rcases Small.add gx.small gy.small with ⟨k, hk⟩
    refine ⟨k, fun x i _ => ?_⟩
    have h1 := Val.bitLen_arr_append (xs x) ((ys x).take i)
    have h2 := Val.bitLen_arr_take_le (ys x) i
    have h3 : (Val.arr (xs x)).bitLen + (Val.arr (ys x)).bitLen ≤ polyBd k (Γ.size x) := hk x
    dsimp only [s]; omega
  let step : Gen (scanStepCtx Γ n s hn hStateSmall) (fun z => s z.x (z.i + 1)) :=
    congr
      (pushArr (Γ := scanStepCtx Γ n s hn hStateSmall)
        (xs := fun z => xs z.x ++ (ys z.x).take z.i) scanState
        (getArr (liftScan gy) scanIdx (fun z => z.hi)))
      (fun z => by
        have hlt : z.i < (ys z.x).length := z.hi
        dsimp only [s]
        rw [List.append_assoc, ← List.take_succ_eq_append_getElem hlt])
  congr (scan n s (lenArr gy) hn (congr gx (fun x => by simp [s])) hStateSmall step)
    (fun x => by simp [s, n])

/-- Reverse a `Val.arr` list. -/
def reverseArr {Γ : GenCtx} {xs : Γ.X → List Val}
    (gx : Gen Γ (fun x => Val.arr (xs x))) :
    Gen Γ (fun x => Val.arr (xs x).reverse) :=
  let n : Γ.X → ℕ := fun x => (xs x).length
  have hn : Small Γ n := Small.length_of_arr gx.small
  congr
    (tabulate n (fun x i => (xs x)[(xs x).length - 1 - i.1]'(by have := i.2; dsimp only [n] at this; omega))
      (lenArr gx) hn
      (getArr (liftFin gx)
        (subNat (subNat (lenArr (liftFin gx)) (constNat 1)) finIdx)
        (fun z => by have := z.hi; dsimp only [n] at this; omega)))
    (fun x => by
      simp only [valOfFinVec, valOfList, List.map_id]
      congr 1
      apply List.ext_getElem
      · simp [n]
      · intro j hj₁ hj₂
        simp [List.getElem_ofFn, List.getElem_reverse, n])

/-- Concatenate arrays `f x i` across `i : Fin (n x)`. -/
def flatMapArr {Γ : GenCtx} (n : Γ.X → ℕ) (f : ∀ x, Fin (n x) → List Val)
    (count : Gen Γ (fun x => valOfNat (n x)))
    (countSmall : Small Γ n)
    (elem : Gen (finArgCtx Γ n countSmall) (fun z => Val.arr (f z.x ⟨z.i, z.hi⟩))) :
    Gen Γ (fun x => Val.arr ((List.finRange (n x)).flatMap (f x))) :=
  let pref : Γ.X → ℕ → List Val := fun x i =>
    ((List.finRange (n x)).take i).flatMap (f x)
  let s : Γ.X → ℕ → Val := fun x i => Val.arr (pref x i)
  have hStateSmall : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x) := by
    rcases elem.small with ⟨ke, hke⟩
    rcases Small.add (Small.const 1) (Small.mul countSmall ⟨ke, fun _ => le_rfl⟩) with ⟨k, hk⟩
    refine ⟨k, fun x i hi => ?_⟩
    have haux : ∀ (l : List (Fin (n x))),
        (Val.arr (l.flatMap (f x))).bitLen ≤ 1 + l.length * polyBd ke (Γ.size x) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
          rw [List.flatMap_cons, Val.bitLen_arr_append, List.length_cons, Nat.succ_mul]
          have ha : (Val.arr (f x a)).bitLen ≤ polyBd ke (Γ.size x) := hke ⟨x, a.1, a.2⟩
          have h1 := one_le_bitLen (Val.arr (f x a))
          omega
    have htake : ((List.finRange (n x)).take i).length ≤ n x := by
      simp
    have h1 := haux ((List.finRange (n x)).take i)
    exact le_trans h1 (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ htake) 1) (hk x))
  let step : Gen (scanStepCtx Γ n s countSmall hStateSmall) (fun z => s z.x (z.i + 1)) :=
    congr
      (appendArr (Γ := scanStepCtx Γ n s countSmall hStateSmall)
        (xs := fun z => pref z.x z.i) (ys := fun z => f z.x ⟨z.i, z.hi⟩)
        scanState
        (precomp (Γ₁ := scanStepCtx Γ n s countSmall hStateSmall)
          (Γ₂ := finArgCtx Γ n countSmall) (h := _root_.id)
          (pair scanOrig scanIdx) Small.size elem))
      (fun z => by
        simp only [s, pref]
        have hlt : z.i < (List.finRange (n z.x)).length := by
          rw [List.length_finRange]; exact z.hi
        rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        congr 2
        simp [List.getElem_finRange])
  congr (scan n s count countSmall (congr emptyArr (fun x => by simp [s, pref])) hStateSmall step)
    (fun x => by simp [s, pref, List.take_of_length_le])

/-- Element argument `(x, v)` with `v ∈ xs x` for `Gen.mapArr`, `Gen.flatMapValArr`, `Gen.filterArr`. -/
structure ElemArg.{u} (Γ : GenCtx.{u}) (xs : Γ.X → List Val) where
  x : Γ.X
  v : Val
  hv : v ∈ xs x

private lemma bitLen_mem_arr_le {v : Val} {xs : List Val} (hv : v ∈ xs) :
    v.bitLen ≤ (Val.arr xs).bitLen := by
  induction xs with
  | nil => simp at hv
  | cons y ys ih =>
      simp only [Val.bitLen_arr, List.map_cons, List.sum_cons] at ih ⊢
      rcases List.mem_cons.mp hv with rfl | hv'
      · omega
      · have := ih hv'; omega

/-- Context `(Γ.input x, v)` with `v ∈ xs x`. -/
def elemArgCtx.{u} (Γ : GenCtx.{u}) (xs : Γ.X → List Val)
    (hxs : Small Γ (fun x => (Val.arr (xs x)).bitLen)) : GenCtx.{u} where
  X := ElemArg Γ xs
  size z := Γ.size z.x
  input z := valOfPair (Γ.input z.x) z.v
  ge z := Γ.ge z.x
  small := by
    rcases Small.add (Small.add Γ.small hxs) (Small.const 3) with ⟨k, hk⟩
    refine ⟨k, fun z => ?_⟩
    rw [bitLen_valOfPair]
    have hv := bitLen_mem_arr_le z.hv
    have hhk : (Γ.input z.x).bitLen + (Val.arr (xs z.x)).bitLen + 3 ≤ polyBd k (Γ.size z.x) :=
      hk z.x
    omega

/-- Access `Γ.input z.x` inside `elemArgCtx`. -/
def elemOrig {Γ : GenCtx} {xs : Γ.X → List Val}
    {hxs : Small Γ (fun x => (Val.arr (xs x)).bitLen)} :
    Gen (elemArgCtx Γ xs hxs) (fun z => Γ.input z.x) :=
  fst (Γ := elemArgCtx Γ xs hxs) Gen.id

/-- Access element `z.v` inside `elemArgCtx`. -/
def elemVal {Γ : GenCtx} {xs : Γ.X → List Val}
    {hxs : Small Γ (fun x => (Val.arr (xs x)).bitLen)} :
    Gen (elemArgCtx Γ xs hxs) (fun z => z.v) :=
  snd (Γ := elemArgCtx Γ xs hxs) Gen.id

/-- Lift a generator on `Γ` into `elemArgCtx`. -/
def liftElem {Γ : GenCtx} {xs : Γ.X → List Val}
    {hxs : Small Γ (fun x => (Val.arr (xs x)).bitLen)} {f : Γ.X → Val} (g : Gen Γ f) :
    Gen (elemArgCtx Γ xs hxs) (fun z => f z.x) :=
  precomp (Γ₁ := elemArgCtx Γ xs hxs) (Γ₂ := Γ) (h := ElemArg.x)
    (elemOrig (hxs := hxs)) Small.size g

/-- Map a generator `gf` over every element of a `Val.arr`. -/
def mapArr {Γ : GenCtx} {xs : Γ.X → List Val} {f : Γ.X → Val → Val}
    (gx : Gen Γ (fun x => Val.arr (xs x)))
    (gf : Gen (elemArgCtx Γ xs gx.small) (fun z => f z.x z.v)) :
    Gen Γ (fun x => Val.arr ((xs x).map (f x))) :=
  let n : Γ.X → ℕ := fun x => (xs x).length
  have hn : Small Γ n := Small.length_of_arr gx.small
  congr
    (tabulate n (fun x i => f x ((xs x)[i.1]'i.2)) (lenArr gx) hn
      (precomp (Γ₁ := finArgCtx Γ n hn) (Γ₂ := elemArgCtx Γ xs gx.small)
        (h := fun z => ⟨z.x, (xs z.x)[z.i]'z.hi, List.getElem_mem z.hi⟩)
        (pair finOrig (getArr (liftFin gx) finIdx (fun z => z.hi)))
        Small.size gf))
    (fun x => by
      simp only [valOfFinVec, valOfList, List.map_id]
      congr 1
      apply List.ext_getElem
      · simp [n]
      · intro j hj₁ hj₂
        simp [n])

/-- FlatMap a generator `gf` returning arrays over every element of a `Val.arr`. -/
def flatMapValArr {Γ : GenCtx} {xs : Γ.X → List Val} {f : Γ.X → Val → List Val}
    (gx : Gen Γ (fun x => Val.arr (xs x)))
    (gf : Gen (elemArgCtx Γ xs gx.small) (fun z => Val.arr (f z.x z.v))) :
    Gen Γ (fun x => Val.arr ((xs x).flatMap (f x))) :=
  let n : Γ.X → ℕ := fun x => (xs x).length
  have hn : Small Γ n := Small.length_of_arr gx.small
  congr
    (flatMapArr n (fun x i => f x ((xs x)[i.1]'i.2)) (lenArr gx) hn
      (precomp (Γ₁ := finArgCtx Γ n hn) (Γ₂ := elemArgCtx Γ xs gx.small)
        (h := fun z => ⟨z.x, (xs z.x)[z.i]'z.hi, List.getElem_mem z.hi⟩)
        (pair finOrig (getArr (liftFin gx) finIdx (fun z => z.hi)))
        Small.size gf))
    (fun x => by
      congr 1
      have hlist : xs x = (List.finRange (n x)).map (fun i : Fin (n x) => (xs x)[i.1]'i.2) := by
        apply List.ext_getElem
        · simp [n]
        · intro j hj₁ hj₂; simp
      conv_rhs => rw [hlist, List.flatMap_map])

/-- Filter a `Val.arr` by a boolean predicate generator `gp`. -/
def filterArr {Γ : GenCtx} {xs : Γ.X → List Val} {p : Γ.X → Val → Bool}
    (gx : Gen Γ (fun x => Val.arr (xs x)))
    (gp : Gen (elemArgCtx Γ xs gx.small) (fun z => valOfBool (p z.x z.v))) :
    Gen Γ (fun x => Val.arr ((xs x).filter (p x))) :=
  congr
    (flatMapValArr (f := fun x v => if p x v then [v] else []) gx
      (congr (ite gp (arr1 elemVal) emptyArr) (fun z => by cases p z.x z.v <;> rfl)))
    (fun x => by
      congr 1
      induction xs x with
      | nil => rfl
      | cons y ys ih =>
          simp only [List.flatMap_cons, List.filter_cons]
          cases p x y <;> simp [ih])

/-! ### Wrappers around landed `BitLib` arithmetic -/

/-- Generic wrapper for unary `BitLib` subroutines `(nReg dst base : ℕ) → DetProg`. -/
def ofBitLibUnary {Γ : GenCtx} {a out : Γ.X → ℕ}
    (subProg : ℕ → ℕ → ℕ → DetProg) (subCost : ℕ → ℕ) (outOf : ℕ → ℕ)
    (hSub : ∀ nReg dst base n,
      DetSpec (subProg nReg dst base)
        (fun env => env nReg = valOfNat n)
        (fun _ env' => env' dst = valOfNat (outOf n))
        (fun _ => subCost n))
    (hOutEq : ∀ x, out x = outOf (a x))
    (ga : Gen Γ (fun x => valOfNat (a x)))
    (hCostSmall : Small Γ (fun x => subCost (a x))) :
    Gen Γ (fun x => valOfNat (out x)) :=
  ofSmallSpec (callProg ga.prog 0 2 4 ;; subProg 2 1 4) (by
    rcases ga.spec_exists with ⟨ka, hka⟩
    let B₁ : Γ.X → ℕ := fun x => 2 + (Γ.input x).bitLen + polyBd ka (Γ.size x) + (valOfNat (a x)).bitLen
    have hB₁ : Small Γ B₁ :=
      Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨ka, fun _ => le_rfl⟩) ga.small
    refine ⟨fun x => 1 + B₁ x + subCost (a x),
      Small.add (Small.add (Small.const 1) hB₁) hCostSmall, fun x => ?_⟩
    exact detSpec_seq_const (callProg_spec (hka x) 0 2 4) (hSub 2 1 4 (a x))
      (fun _ _ _ hp _ => hp.1)
      (fun _ _ _ _ _ hp₂ _ _ => by rw [hOutEq x]; exact hp₂))

/-- Generic wrapper for binary `BitLib` subroutines `(aReg bReg dst base : ℕ) → DetProg`. -/
def ofBitLibBinary {Γ : GenCtx} {a b out : Γ.X → ℕ} (width : ℕ)
    (subProg : ℕ → ℕ → ℕ → ℕ → DetProg) (subCost : ℕ → ℕ → ℕ) (outOf : ℕ → ℕ → ℕ)
    (hSub : ∀ aReg bReg dst base av bv, OutBlock bReg base width →
      DetSpec (subProg aReg bReg dst base)
        (fun env => env aReg = valOfNat av ∧ env bReg = valOfNat bv)
        (fun _ env' => env' dst = valOfNat (outOf av bv))
        (fun _ => subCost av bv))
    (hOutEq : ∀ x, out x = outOf (a x) (b x))
    (ga : Gen Γ (fun x => valOfNat (a x)))
    (gb : Gen Γ (fun x => valOfNat (b x)))
    (hCostSmall : Small Γ (fun x => subCost (a x) (b x))) :
    Gen Γ (fun x => valOfNat (out x)) :=
  ofSmallSpec (callProg ga.prog 0 2 5 ;; callProg gb.prog 0 3 5 ;; subProg 2 3 1 5) (by
    rcases ga.spec_exists with ⟨ka, hka⟩
    rcases gb.spec_exists with ⟨kb, hkb⟩
    let B₁ : Γ.X → ℕ := fun x => 2 + (Γ.input x).bitLen + polyBd ka (Γ.size x) + (valOfNat (a x)).bitLen
    let B₂ : Γ.X → ℕ := fun x => 2 + (Γ.input x).bitLen + polyBd kb (Γ.size x) + (valOfNat (b x)).bitLen
    have hB₁ : Small Γ B₁ :=
      Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨ka, fun _ => le_rfl⟩) ga.small
    have hB₂ : Small Γ B₂ :=
      Small.add (Small.add (Small.add (Small.const 2) Γ.small) ⟨kb, fun _ => le_rfl⟩) gb.small
    refine ⟨fun x => 1 + B₁ x + (1 + B₂ x + subCost (a x) (b x)),
      Small.add (Small.add (Small.const 1) hB₁) (Small.add (Small.add (Small.const 1) hB₂) hCostSmall),
      fun x => ?_⟩
    have h1 := callProg_frame (hka x) 0 2 5 (fun env => env 0 = Γ.input x)
      (fun env env' hfr h0 => by rw [hfr 0 (by omega) (by omega)]; exact h0)
    have h2 := callProg_frame (hkb x) 0 3 5 (fun env => env 2 = valOfNat (a x))
      (fun env env' hfr h2 => by rw [hfr 2 (by omega) (by omega)]; exact h2)
    have h3 := hSub 2 3 1 5 (a x) (b x) (Or.inl (by omega))
    have h23 : DetSpec (callProg gb.prog 0 3 5 ;; subProg 2 3 1 5)
        (fun env => env 0 = Γ.input x ∧ env 2 = valOfNat (a x))
        (fun _ env' => env' 1 = valOfNat (out x))
        (fun _ => 1 + B₂ x + subCost (a x) (b x)) :=
      detSpec_seq_const h2 h3
        (fun _ _ _ hp _ => ⟨hp.2, hp.1⟩)
        (fun _ _ _ _ _ hp₂ _ _ => by rw [hOutEq x]; exact hp₂)
    exact detSpec_seq_const
      (detSpec_weaken h1 (fun _ h => ⟨h, h⟩) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
      h23 (fun _ _ _ hp _ => ⟨hp.2, hp.1⟩) (fun _ _ _ _ _ hp₂ _ _ => hp₂))

private lemma small_natSize_of_gen {Γ : GenCtx} {a : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfNat (a x))) :
    Small Γ (fun x => (a x).size) :=
  Small.mono ga.small (fun x => by simp [bitLen_valOfNat])

/-- Exact integer square root `Nat.sqrt (a x)`. -/
def natSqrt {Γ : GenCtx} {a : Γ.X → ℕ} (ga : Gen Γ (fun x => valOfNat (a x))) :
    Gen Γ (fun x => valOfNat (Nat.sqrt (a x))) :=
  ofBitLibUnary progNatSqrt costNatSqrt Nat.sqrt progNatSqrt_spec (fun _ => rfl) ga
    (Small.of_le_mul 60 (Small.pow_const (Small.add (small_natSize_of_gen ga) (Small.const 4)) 3)
      (fun _ => le_rfl))

/-- Exact integer exponentiation `a x ^ b x` (requires `Small Γ b`). -/
def natPow {Γ : GenCtx} {a b : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfNat (a x))) (gb : Gen Γ (fun x => valOfNat (b x)))
    (hb : Small Γ b) :
    Gen Γ (fun x => valOfNat (a x ^ b x)) :=
  ofBitLibBinary 3 progNatPow costNatPow (· ^ ·) progNatPow_spec (fun _ => rfl) ga gb (by
    have hsa := small_natSize_of_gen ga
    have hsb := small_natSize_of_gen gb
    have hpowS : Small Γ (fun x => (a x ^ b x).size) :=
      Small.mono (Small.add (Small.mul hb hsa) (Small.const 1))
        (fun x => nat_size_pow_le (a x) (b x))
    exact Small.of_le_mul 30
      (Small.mul (Small.add hsb (Small.const 1))
        (Small.pow_const
          (Small.add (Small.add (Small.add hpowS hsa) hsb) (Small.const 4)) 2))
      (fun x => by unfold costNatPow; exact le_of_eq (by ring)))

/-- Binary bit-length `CompilerMath.bitLen (a x) = (a x).size`. -/
def bitLen {Γ : GenCtx} {a : Γ.X → ℕ} (ga : Gen Γ (fun x => valOfNat (a x))) :
    Gen Γ (fun x => valOfNat (CompilerMath.bitLen (a x))) :=
  ofBitLibUnary progBitLen costBitLen CompilerMath.bitLen progBitLen_spec (fun _ => rfl) ga
    (Small.of_le_mul 12 (Small.pow_const (Small.add (small_natSize_of_gen ga) (Small.const 4)) 2)
      (fun _ => le_rfl))

/-- Base-2 floor logarithm `Nat.log 2 (a x)`. -/
def log2 {Γ : GenCtx} {a : Γ.X → ℕ} (ga : Gen Γ (fun x => valOfNat (a x))) :
    Gen Γ (fun x => valOfNat (Nat.log 2 (a x))) :=
  ofBitLibUnary progLog2 costLog2 (Nat.log 2) progLog2_spec (fun _ => rfl) ga (by
    have hs := Small.add (small_natSize_of_gen ga) (Small.const 4)
    exact Small.add (Small.of_le_mul 12 (Small.pow_const hs 2) (fun _ => le_rfl))
      (Small.of_le_mul 10 hs (fun _ => le_rfl)))

/-- Base-2 ceiling logarithm `Nat.clog 2 (a x)`. -/
def clog2 {Γ : GenCtx} {a : Γ.X → ℕ} (ga : Gen Γ (fun x => valOfNat (a x))) :
    Gen Γ (fun x => valOfNat (Nat.clog 2 (a x))) :=
  ofBitLibUnary progClog2 costClog2 (Nat.clog 2) progClog2_spec (fun _ => rfl) ga (by
    have hs := Small.add (small_natSize_of_gen ga) (Small.const 4)
    exact Small.add (Small.of_le_mul 12 (Small.pow_const hs 2) (fun _ => le_rfl))
      (Small.of_le_mul 10 hs (fun _ => le_rfl)))

/-- Bitwise XOR `CompilerMath.polyXorMask (a x) (b x)`. -/
def xorNat {Γ : GenCtx} {a b : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfNat (a x))) (gb : Gen Γ (fun x => valOfNat (b x))) :
    Gen Γ (fun x => valOfNat (CompilerMath.polyXorMask (a x) (b x))) :=
  ofBitLibBinary 5 progXorNat costXorNat CompilerMath.polyXorMask progXorNat_spec
    (fun _ => rfl) ga gb (by
    have hs := Small.add (Small.add (small_natSize_of_gen ga) (small_natSize_of_gen gb))
      (Small.const 4)
    exact Small.of_le_mul 60 (Small.pow_const hs 2) (fun _ => le_rfl))

/-- Binary polynomial multiplication `CompilerMath.polyMulMask (a x) (b x)`. -/
def polyMulMask {Γ : GenCtx} {a b : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfNat (a x))) (gb : Gen Γ (fun x => valOfNat (b x))) :
    Gen Γ (fun x => valOfNat (CompilerMath.polyMulMask (a x) (b x))) :=
  ofBitLibBinary 8 progPolyMulMask costPolyMulMask CompilerMath.polyMulMask progPolyMulMask_spec
    (fun _ => rfl) ga gb (by
    have hsa := small_natSize_of_gen ga
    have hsb := small_natSize_of_gen gb
    exact Small.of_le_mul 300
      (Small.mul (Small.add hsa (Small.const 1))
        (Small.pow_const (Small.add (Small.add hsa hsb) (Small.const 4)) 2))
      (fun x => by unfold costPolyMulMask; exact le_of_eq (by ring)))

/-- Binary polynomial remainder `CompilerMath.polyModMask (a x) (m x)`. -/
def polyModMask {Γ : GenCtx} {a m : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfNat (a x))) (gm : Gen Γ (fun x => valOfNat (m x))) :
    Gen Γ (fun x => valOfNat (CompilerMath.polyModMask (a x) (m x))) :=
  ofBitLibBinary 12 progPolyModMask costPolyModMask CompilerMath.polyModMask progPolyModMask_spec
    (fun _ => rfl) ga gm (by
    have hsa := small_natSize_of_gen ga
    have hsm := Small.pow_const (Small.add (small_natSize_of_gen gm) (Small.const 4)) 2
    exact Small.mono
      (Small.add
        (Small.of_le_mul 300 (Small.mul (Small.add hsa (Small.const 1)) (Small.add hsa hsm))
          (fun _ => le_rfl))
        (Small.of_le_mul 50 hsm (fun _ => le_rfl)))
      (fun x => by unfold costPolyModMask; exact le_of_eq (by ring)))

end Gen

/-! ## Part 3: Additive `bitLen` lemmas, `Emits`, gate-list, `decoder`, `dfsLinMap`, and `BProg` emitters -/

/-! ### Part 3A: Additive `Val.bitLen` lemmas and rectangular `ZMod 2` matrix codec -/

lemma gateListValOf_map {ι ι' : Type*} (w : ι' → ℕ) (f : ι → ι') (gs : List (Gate ι)) :
    gateListValOf w (gs.map (Gate.map f)) = gateListValOf (w ∘ f) gs := by
  simp only [gateListValOf, valOfList, List.map_map, Function.comp_def, gateValOf_map]

lemma gateListValOf_append {ι : Type*} (w : ι → ℕ) (l₁ l₂ : List (Gate ι)) :
    gateListValOf w (l₁ ++ l₂) = Val.arr (l₁.map (gateValOf w) ++ l₂.map (gateValOf w)) := by
  simp [gateListValOf, valOfList]

lemma gateListValOf_reverse {ι : Type*} (w : ι → ℕ) (l : List (Gate ι)) :
    gateListValOf w l.reverse = Val.arr (l.map (gateValOf w)).reverse := by
  simp [gateListValOf, valOfList]

lemma bitLen_gateListValOf_le {ι : Type*} {w : ι → ℕ} {B_w : ℕ}
    (hw : ∀ v, (valOfNat (w v)).bitLen ≤ B_w) (l : List (Gate ι)) :
    (gateListValOf w l).bitLen ≤ 1 + l.length * (12 + 3 * B_w) := by
  have h := bitLen_valOfList_le (enc := gateValOf w) (xs := l) (B := 11 + 3 * B_w)
    (fun g _ => bitLen_gateValOf_le hw g)
  have hadd : 1 + (11 + 3 * B_w) = 12 + 3 * B_w := by omega
  rwa [hadd] at h

lemma bitLen_gateListValOf_append {ι : Type*} (w : ι → ℕ) (l₁ l₂ : List (Gate ι)) :
    (gateListValOf w (l₁ ++ l₂)).bitLen =
      (gateListValOf w l₁).bitLen + (gateListValOf w l₂).bitLen - 1 := by
  rw [gateListValOf_append, Gen.Val.bitLen_arr_append]
  rfl

lemma bitLen_gateListValOf_reverse {ι : Type*} (w : ι → ℕ) (l : List (Gate ι)) :
    (gateListValOf w l.reverse).bitLen = (gateListValOf w l).bitLen := by
  rw [gateListValOf_reverse, Gen.Val.bitLen_arr_reverse]
  rfl

lemma bitLen_descValOf_gates {ι : Type*} (w : ι → ℕ) (l : List (Gate ι)) :
    (descValOf w (.gates l)).bitLen = (gateListValOf w l).bitLen + 5 := by
  have h0 : (Val.int 0).bitLen = 2 := by decide
  simp only [descValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, h0]
  omega

/-- Encode a rectangular `b × a` binary matrix over `ZMod 2` as a `b`-element array of
`a`-element row arrays of `0`/`1` integers. Definitionally agrees with `valOfZMod2Mat` when `b = a`. -/
def valOfZMod2RectMat {b a : ℕ} (M : Matrix (Fin b) (Fin a) (ZMod 2)) : Val :=
  valOfFinVec (fun i : Fin b => valOfFinVec (fun j : Fin a => valOfZMod2 (M i j)) id) id

lemma valOfZMod2RectMat_eq_valOfZMod2Mat {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) :
    valOfZMod2RectMat M = valOfZMod2Mat M := rfl

lemma valOfZMod2RectMat_inj {b a : ℕ} : Function.Injective (valOfZMod2RectMat (b := b) (a := a)) := by
  intro M₁ M₂ h
  have hrows : ∀ i : Fin b,
      valOfFinVec (fun j : Fin a => valOfZMod2 (M₁ i j)) id =
        valOfFinVec (fun j : Fin a => valOfZMod2 (M₂ i j)) id := by
    have hf := congrFun (List.ofFn_injective (valOfList_inj Function.injective_id (by
      simpa [valOfZMod2RectMat, valOfFinVec, valOfList, List.map_ofFn] using h)))
    intro i
    simpa [valOfFinVec, valOfList] using hf i
  funext i j
  have hrow := hrows i
  unfold valOfFinVec valOfList at hrow
  injection hrow with hl
  have hfn := congrFun (List.ofFn_injective (by simpa [List.map_ofFn] using hl)) j
  exact valOfZMod2_inj hfn

lemma bitLen_valOfZMod2_le (x : ZMod 2) : (valOfZMod2 x).bitLen ≤ 3 := by
  have hlt : x.val < 2 := x.val_lt
  have hsz : x.val.size ≤ 1 := Nat.size_le.mpr (by omega)
  simp only [valOfZMod2, bitLen_valOfNat]; omega

lemma bitLen_valOfZMod2RectMat_le {b a : ℕ} (M : Matrix (Fin b) (Fin a) (ZMod 2)) :
    (valOfZMod2RectMat M).bitLen ≤ 1 + b * (2 + 4 * a) := by
  have hrow : ∀ i : Fin b,
      (valOfFinVec (fun j : Fin a => valOfZMod2 (M i j)) id).bitLen ≤ 1 + 4 * a := by
    intro i
    have h := bitLen_valOfFinVec_le (enc := fun j : Fin a => valOfZMod2 (M i j)) (f := id)
      (B := 3) (fun j => bitLen_valOfZMod2_le (M i j))
    omega
  have hall := bitLen_valOfFinVec_le
    (enc := fun i : Fin b => valOfFinVec (fun j : Fin a => valOfZMod2 (M i j)) id)
    (f := id) (B := 1 + 4 * a) hrow
  have heq : 1 + (1 + 4 * a) = 2 + 4 * a := by omega
  rwa [heq] at hall

lemma bitLen_valOfZMod2Mat_le {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) :
    (valOfZMod2Mat M).bitLen ≤ 1 + m * (2 + 4 * m) :=
  bitLen_valOfZMod2RectMat_le M

private lemma bitLen_arr_nil : (Val.arr []).bitLen = 1 := rfl

private lemma bitLen_arr_cons (a : Val) (as : List Val) :
    (Val.arr (a :: as)).bitLen = 1 + a.bitLen + (Val.arr as).bitLen := by
  simp only [Val.bitLen_arr, List.map_cons, List.sum_cons]
  omega

/-- Clean explicit polynomial upper bound on the bit length of an `extCorr` feed description. -/
lemma bitLen_descValOf_feedExtCorr_le {ι : Type*} {w : ι → ℕ} {B_w : ℕ}
    (hw : ∀ v, (valOfNat (w v)).bitLen ≤ B_w)
    (m Lr Lc Lin : ℕ) (r o : Fin m → ι)
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι)
    (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι)
    (W : Bits (Fin Lc) × Fin (m + 1) → ι)
    (acc : ι) (c : Fin m → ι) (c₀ : ι) (o' : Fin m → ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    (descValOf w (.feed m r o (.extCorr Lr Lc Lin g lab ec W acc c c₀ o' Q none))).bitLen ≤
      50 + m + Lr + Lc + Lin + 2 * B_w +
      (4 * m + (Lr + Lc + Lin) + 2 ^ Lr * 2 ^ Lin + 2 ^ Lc + 2 ^ Lc * (m + 1)) * (1 + B_w) +
      2 ^ (Lr + Lc + Lin) * (2 + m * (2 + 4 * m)) := by
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have h0b : (optNatVal none).bitLen = 2 := by decide
  have hm : (valOfNat m).bitLen ≤ m + 2 := by
    have := nat_size_le_self m; simp [bitLen_valOfNat]; omega
  have hLr : (valOfNat Lr).bitLen ≤ Lr + 2 := by
    have := nat_size_le_self Lr; simp [bitLen_valOfNat]; omega
  have hLc : (valOfNat Lc).bitLen ≤ Lc + 2 := by
    have := nat_size_le_self Lc; simp [bitLen_valOfNat]; omega
  have hLin : (valOfNat Lin).bitLen ≤ Lin + 2 := by
    have := nat_size_le_self Lin; simp [bitLen_valOfNat]; omega
  have hr : (valOfFinVec (fun i : Fin m => valOfNat (w (r i))) id).bitLen ≤ 1 + m * (1 + B_w) :=
    bitLen_valOfFinVec_le (fun i => hw (r i))
  have ho : (valOfFinVec (fun i : Fin m => valOfNat (w (o i))) id).bitLen ≤ 1 + m * (1 + B_w) :=
    bitLen_valOfFinVec_le (fun i => hw (o i))
  have hg : (valOfFinVec (fun idx : Fin (2 ^ Lr * 2 ^ Lin) =>
      valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id).bitLen ≤ 1 + (2 ^ Lr * 2 ^ Lin) * (1 + B_w) :=
    bitLen_valOfFinVec_le (fun idx => hw _)
  have hlab : (valOfFinVec (fun i : Fin (Lr + Lc + Lin) => valOfNat (w (lab i))) id).bitLen ≤
      1 + (Lr + Lc + Lin) * (1 + B_w) :=
    bitLen_valOfFinVec_le (fun i => hw (lab i))
  have hec : (valOfFinVec (fun idx : Fin (2 ^ Lc) =>
      valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id).bitLen ≤ 1 + 2 ^ Lc * (1 + B_w) :=
    bitLen_valOfFinVec_le (fun idx => hw _)
  have hW : (valOfFinVec (fun idx : Fin (2 ^ Lc * (m + 1)) =>
      valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id).bitLen ≤
      1 + (2 ^ Lc * (m + 1)) * (1 + B_w) :=
    bitLen_valOfFinVec_le (fun idx => hw _)
  have hacc : (valOfNat (w acc)).bitLen ≤ B_w := hw acc
  have hc : (valOfFinVec (fun k : Fin m => valOfNat (w (c k))) id).bitLen ≤ 1 + m * (1 + B_w) :=
    bitLen_valOfFinVec_le (fun k => hw (c k))
  have hc₀ : (valOfNat (w c₀)).bitLen ≤ B_w := hw c₀
  have ho' : (valOfFinVec (fun k : Fin m => valOfNat (w (o' k))) id).bitLen ≤ 1 + m * (1 + B_w) :=
    bitLen_valOfFinVec_le (fun k => hw (o' k))
  have hQ : (valOfFinVec (fun idx : Fin (2 ^ (Lr + Lc + Lin)) =>
      valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx))) id).bitLen ≤
      1 + 2 ^ (Lr + Lc + Lin) * (2 + m * (2 + 4 * m)) := by
    have h := bitLen_valOfFinVec_le
      (enc := fun idx : Fin (2 ^ (Lr + Lc + Lin)) =>
        valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx)))
      (f := id) (B := 1 + m * (2 + 4 * m)) (fun idx => bitLen_valOfZMod2Mat_le _)
    have heq : 1 + (1 + m * (2 + 4 * m)) = 2 + m * (2 + 4 * m) := by omega
    rwa [heq] at h
  have hrule : (feedRuleValOf w (.extCorr Lr Lc Lin g lab ec W acc c c₀ o' Q none)).bitLen ≤
      37 + Lr + Lc + Lin + 2 * B_w +
      (2 * m + (Lr + Lc + Lin) + 2 ^ Lr * 2 ^ Lin + 2 ^ Lc + 2 ^ Lc * (m + 1)) * (1 + B_w) +
      2 ^ (Lr + Lc + Lin) * (2 + m * (2 + 4 * m)) := by
    have hsum1 :
        (2 * m + (Lr + Lc + Lin) + 2 ^ Lr * 2 ^ Lin + 2 ^ Lc + 2 ^ Lc * (m + 1)) * (1 + B_w) =
        m * (1 + B_w) + m * (1 + B_w) + (Lr + Lc + Lin) * (1 + B_w) +
        (2 ^ Lr * 2 ^ Lin) * (1 + B_w) + 2 ^ Lc * (1 + B_w) +
        (2 ^ Lc * (m + 1)) * (1 + B_w) := by ring
    unfold feedRuleValOf
    simp only [bitLen_arr_cons, bitLen_arr_nil, h1b, h0b]
    rw [hsum1]
    omega
  have hsum2 :
      (4 * m + (Lr + Lc + Lin) + 2 ^ Lr * 2 ^ Lin + 2 ^ Lc + 2 ^ Lc * (m + 1)) * (1 + B_w) =
      2 * m * (1 + B_w) +
      (2 * m + (Lr + Lc + Lin) + 2 ^ Lr * 2 ^ Lin + 2 ^ Lc + 2 ^ Lc * (m + 1)) * (1 + B_w) := by ring
  unfold descValOf
  simp only [bitLen_arr_cons, bitLen_arr_nil, h1b]
  rw [hsum2]
  have h2m : 2 * m * (1 + B_w) = m * (1 + B_w) + m * (1 + B_w) := by ring
  rw [h2m]
  omega

/-- Right-nested sequential chain of a list of circuit descriptions. -/
def seqListDesc {ι : Type*} : List (CircuitDesc ι) → CircuitDesc ι
  | [] => .gates []
  | D :: Ds => .seq D (seqListDesc Ds)

lemma seqListDesc_noCrossDep {ι : Type*} {Ds : List (CircuitDesc ι)}
    (h : ∀ D ∈ Ds, D.NoCrossDep) : (seqListDesc Ds).NoCrossDep := by
  induction Ds with
  | nil => trivial
  | cons D Ds ih =>
      exact ⟨h D List.mem_cons_self, ih fun D' hD' => h D' (List.mem_cons_of_mem _ hD')⟩

lemma seqListDesc_circ {ι : Type*} [DecidableEq ι] {Ds : List (CircuitDesc ι)}
    (h : ∀ D ∈ Ds, D.NoCrossDep) :
    (seqListDesc Ds).circ = Ds.foldr (fun D acc => D.circ.seq acc) Circ.stop := by
  induction Ds with
  | nil => simp [seqListDesc, Circ.ofList]
  | cons D Ds ih =>
      have hDs := seqListDesc_noCrossDep fun D' hD' => h D' (List.mem_cons_of_mem _ hD')
      rw [seqListDesc, CircuitDesc.circ_seq D (seqListDesc Ds) hDs,
        ih (fun D' hD' => h D' (List.mem_cons_of_mem _ hD')), List.foldr_cons]

lemma bitLen_descValOf_seqList {ι : Type*} (w : ι → ℕ) (Ds : List (CircuitDesc ι)) :
    (descValOf w (seqListDesc Ds)).bitLen =
      6 + (Ds.map fun D => 8 + (descValOf w D).bitLen).sum := by
  induction Ds with
  | nil =>
      simp [seqListDesc, descValOf, gateListValOf, valOfList]
  | cons D Ds ih =>
      rw [seqListDesc, bitLen_descValOf_seq, ih, List.map_cons, List.sum_cons]
      omega

/-! ### Part 3B: `Emits` combinators for `CircuitDesc` -/

/-- A `Gen` emitting `descValOf (w x) (D x)` for a family of circuit descriptions `D`. -/
abbrev Emits.{u, v} (Γ : GenCtx.{u}) {ι : Γ.X → Type v} (w : ∀ x, ι x → ℕ)
    (D : ∀ x, CircuitDesc (ι x)) :=
  Gen Γ (fun x => descValOf (w x) (D x))

namespace Emits

/-- Emit a `.gates` description from a gate-list generator. -/
def gates {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {l : ∀ x, List (Gate (ι x))}
    (gl : Gen Γ (fun x => gateListValOf (w x) (l x))) :
    Emits Γ w (fun x => .gates (l x)) :=
  Gen.congr (Gen.pair (Gen.constInt 0) gl) (fun _ => rfl)

/-- Emit a `.seq` description from two child description emitters. -/
def seq {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {D₁ D₂ : ∀ x, CircuitDesc (ι x)}
    (e₁ : Emits Γ w D₁) (e₂ : Emits Γ w D₂) :
    Emits Γ w (fun x => .seq (D₁ x) (D₂ x)) :=
  Gen.congr (Gen.triple (Gen.constInt 3) e₁ e₂) (fun _ => rfl)

/-- Emit a wire-mapped description `D.map f` via `descValOf_map`. -/
def map {Γ : GenCtx} {ι₁ ι₂ : Γ.X → Type*} {w₂ : ∀ x, ι₂ x → ℕ}
    (f : ∀ x, ι₁ x → ι₂ x) {D : ∀ x, CircuitDesc (ι₁ x)}
    (e : Emits Γ (fun x i => w₂ x (f x i)) D) :
    Emits Γ w₂ (fun x => (D x).map (f x)) :=
  Gen.congr e (fun x => (descValOf_map (w₂ x) (f x) (D x)).symm)

/-- Emit a `.feed m r o (.extCorr Lr Lc Lin g lab ec W acc c c₀ o' Q none)` description. -/
def feedExtCorr {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    {m Lr Lc Lin : Γ.X → ℕ}
    {r o : ∀ x, Fin (m x) → ι x}
    {g : ∀ x, Bits (Fin (Lr x)) × Bits (Fin (Lin x)) → ι x}
    {lab : ∀ x, Fin (Lr x + Lc x + Lin x) → ι x}
    {ec : ∀ x, Bits (Fin (Lc x)) → ι x}
    {W : ∀ x, Bits (Fin (Lc x)) × Fin (m x + 1) → ι x}
    {acc : ∀ x, ι x}
    {c : ∀ x, Fin (m x) → ι x}
    {c₀ : ∀ x, ι x}
    {o' : ∀ x, Fin (m x) → ι x}
    {Q : ∀ x, Bits (Fin (Lr x + Lc x + Lin x)) → Matrix (Fin (m x)) (Fin (m x)) (ZMod 2)}
    (gm : Gen Γ (fun x => valOfNat (m x)))
    (gr : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (r x i))) id))
    (go : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (o x i))) id))
    (gLr : Gen Γ (fun x => valOfNat (Lr x)))
    (gLc : Gen Γ (fun x => valOfNat (Lc x)))
    (gLin : Gen Γ (fun x => valOfNat (Lin x)))
    (gg : Gen Γ (fun x => valOfFinVec (fun idx => valOfNat (w x (g x (Prop21.eIn (Lr x) (Lin x) idx)))) id))
    (glab : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (lab x i))) id))
    (gec : Gen Γ (fun x => valOfFinVec (fun idx => valOfNat (w x (ec x (Prop21.bitsEquivFin (Lc x) idx)))) id))
    (gW : Gen Γ (fun x => valOfFinVec (fun idx => valOfNat (w x (W x (Prop21.eOut (Lc x) (m x + 1) idx)))) id))
    (gacc : Gen Γ (fun x => valOfNat (w x (acc x))))
    (gc : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x (c x k))) id))
    (gc₀ : Gen Γ (fun x => valOfNat (w x (c₀ x))))
    (go' : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x (o' x k))) id))
    (gQ : Gen Γ (fun x => valOfFinVec (fun idx =>
      valOfZMod2Mat (Q x (Prop21.bitsEquivFin (Lr x + Lc x + Lin x) idx))) id)) :
    Emits Γ w (fun x =>
      .feed (m x) (r x) (o x)
        (.extCorr (Lr x) (Lc x) (Lin x) (g x) (lab x) (ec x) (W x) (acc x) (c x) (c₀ x) (o' x) (Q x) none)) :=
  let r5 := Gen.arr5 (Gen.constInt 1) gLr gLc gLin (Gen.constNat 0)
  let r6 := Gen.pushArr r5 gg
  let r7 := Gen.pushArr r6 glab
  let r8 := Gen.pushArr r7 gec
  let r9 := Gen.pushArr r8 gW
  let r10 := Gen.pushArr r9 gacc
  let r11 := Gen.pushArr r10 gc
  let r12 := Gen.pushArr r11 gc₀
  let r13 := Gen.pushArr r12 go'
  let rule := Gen.pushArr r13 gQ
  Gen.congr (Gen.arr5 (Gen.constInt 1) gm gr go rule) (fun _ => rfl)

/-- Emit a right-nested `seqListDesc (List.ofFn (D x))` chain via one reverse-order `Gen.scan`. -/
def seqList {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    (n : Γ.X → ℕ) (D : ∀ x, Fin (n x) → CircuitDesc (ι x))
    (count : Gen Γ (fun x => valOfNat (n x)))
    (countSmall : Small Γ n)
    (elem : Emits (Gen.finArgCtx Γ n countSmall) (fun z => w z.x) (fun z => D z.x ⟨z.i, z.hi⟩)) :
    Emits Γ w (fun x => seqListDesc (List.ofFn (D x))) :=
  let suf : ∀ x, ℕ → CircuitDesc (ι x) := fun x i =>
    seqListDesc ((List.ofFn (D x)).drop (n x - i))
  let s : Γ.X → ℕ → Val := fun x i => descValOf (w x) (suf x i)
  have hStateSmall : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x) := by
    rcases elem.small with ⟨ke, hke⟩
    rcases Small.add (Small.const 6)
      (Small.mul countSmall (Small.add (Small.const 8) ⟨ke, fun _ => le_rfl⟩)) with ⟨k, hk⟩
    refine ⟨k, fun x i _ => ?_⟩
    dsimp only [s, suf]
    rw [bitLen_descValOf_seqList]
    have hsum : ∀ (l : List (CircuitDesc (ι x))),
        (∀ d ∈ l, (descValOf (w x) d).bitLen ≤ polyBd ke (Γ.size x)) →
        (l.map fun d => 8 + (descValOf (w x) d).bitLen).sum ≤
          l.length * (8 + polyBd ke (Γ.size x)) := by
      intro l hl
      induction l with
      | nil => simp
      | cons d ds ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have hd := hl d List.mem_cons_self
          have hds := ih (fun d' hd' => hl d' (List.mem_cons_of_mem _ hd'))
          omega
    have hmem : ∀ d ∈ (List.ofFn (D x)).drop (n x - i),
        (descValOf (w x) d).bitLen ≤ polyBd ke (Γ.size x) := by
      intro d hd
      have hd' : d ∈ List.ofFn (D x) := List.mem_of_mem_drop hd
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd'
      exact hke ⟨x, j.1, j.2⟩
    have hlen : ((List.ofFn (D x)).drop (n x - i)).length ≤ n x := by simp
    have h1 := hsum _ hmem
    have h2 := Nat.mul_le_mul_right (8 + polyBd ke (Γ.size x)) hlen
    have h3 : 6 + n x * (8 + polyBd ke (Γ.size x)) ≤ polyBd k (Γ.size x) := hk x
    omega
  let idxRev : Gen (Gen.scanStepCtx Γ n s countSmall hStateSmall) (fun z => valOfNat (n z.x - 1 - z.i)) :=
    Gen.subNat (Gen.subNat (Gen.liftScan count) (Gen.constNat 1)) Gen.scanIdx
  let step : Gen (Gen.scanStepCtx Γ n s countSmall hStateSmall) (fun z => s z.x (z.i + 1)) :=
    Gen.congr
      (Gen.triple (Gen.constInt 3)
        (Gen.precomp (Γ₁ := Gen.scanStepCtx Γ n s countSmall hStateSmall)
          (Γ₂ := Gen.finArgCtx Γ n countSmall)
          (h := fun z => ⟨z.x, n z.x - 1 - z.i, by have := z.hi; omega⟩)
          (Gen.pair Gen.scanOrig idxRev) Small.size elem)
        Gen.scanState)
      (fun z => by
        have hzi : z.i < n z.x := z.hi
        have hlt : n z.x - 1 - z.i < (List.ofFn (D z.x)).length := by
          rw [List.length_ofFn]; omega
        have hsub : n z.x - (z.i + 1) = n z.x - 1 - z.i := by omega
        have hsub1 : n z.x - 1 - z.i + 1 = n z.x - z.i := by omega
        have hdrop : (List.ofFn (D z.x)).drop (n z.x - (z.i + 1)) =
            D z.x ⟨n z.x - 1 - z.i, by omega⟩ ::
              (List.ofFn (D z.x)).drop (n z.x - z.i) := by
          rw [hsub, List.drop_eq_getElem_cons hlt, List.getElem_ofFn, hsub1]
        simp only [s, suf, hdrop, seqListDesc, descValOf, valOfTriple, valOfInt])
  Gen.congr
    (Gen.scan n s count countSmall
      (Gen.congr (Gen.pair (Gen.constInt 0) Gen.emptyArr) (fun x => by
        have hdrop : (List.ofFn (D x)).drop (n x) = [] := by
          rw [List.drop_eq_nil_iff, List.length_ofFn]
        simp [s, suf, hdrop, seqListDesc, descValOf, gateListValOf, valOfList, valOfPair, valOfInt]))
      hStateSmall step)
    (fun x => by simp [s, suf])

/-- Emit a repeated loop description `(D x).loop (n x)` via `Gen.scan`. -/
def loop {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    (n : Γ.X → ℕ) (D : ∀ x, CircuitDesc (ι x))
    (count : Gen Γ (fun x => valOfNat (n x)))
    (countSmall : Small Γ n)
    (eD : Emits Γ w D) :
    Emits Γ w (fun x => (D x).loop (n x)) :=
  let s : Γ.X → ℕ → Val := fun x i => descValOf (w x) ((D x).loop i)
  have hStateSmall : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x) := by
    rcases Small.add (Small.const 6)
      (Small.mul countSmall (Small.add (Small.const 8) eD.small)) with ⟨k, hk⟩
    refine ⟨k, fun x i hi => ?_⟩
    dsimp only [s]
    rw [bitLen_descValOf_loop]
    have hmul := Nat.mul_le_mul_right (8 + (descValOf (w x) (D x)).bitLen) hi
    have h3 : 6 + n x * (8 + (descValOf (w x) (D x)).bitLen) ≤ polyBd k (Γ.size x) := hk x
    omega
  Gen.scan n s count countSmall
    (Gen.congr (Gen.pair (Gen.constInt 0) Gen.emptyArr) (fun x => by
      simp [s, CircuitDesc.loop, descValOf, gateListValOf, valOfList, valOfPair, valOfInt]))
    hStateSmall
    (Gen.congr (Gen.triple (Gen.constInt 3) (Gen.liftScan eD) Gen.scanState) (fun _ => rfl))

end Emits

/-! ### Part 3C: Gate, register-layer, legalization, control, and adjoint emitters -/

namespace Gen

/-- Emit `gateValOf (w x) (Gate.h (i x))`. -/
def gateH {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {i : ∀ x, ι x}
    (gi : Gen Γ (fun x => valOfNat (w x (i x)))) :
    Gen Γ (fun x => gateValOf (w x) (Gate.h (i x))) :=
  congr (arr2 (constInt 0) gi) (fun _ => rfl)

/-- Emit `gateValOf (w x) (Gate.x (i x))`. -/
def gateX {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {i : ∀ x, ι x}
    (gi : Gen Γ (fun x => valOfNat (w x (i x)))) :
    Gen Γ (fun x => gateValOf (w x) (Gate.x (i x))) :=
  congr (arr2 (constInt 1) gi) (fun _ => rfl)

/-- Emit `gateValOf (w x) (Gate.z (i x))`. -/
def gateZ {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {i : ∀ x, ι x}
    (gi : Gen Γ (fun x => valOfNat (w x (i x)))) :
    Gen Γ (fun x => gateValOf (w x) (Gate.z (i x))) :=
  congr (arr2 (constInt 2) gi) (fun _ => rfl)

/-- Emit `gateValOf (w x) (Gate.s (i x))`. -/
def gateS {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {i : ∀ x, ι x}
    (gi : Gen Γ (fun x => valOfNat (w x (i x)))) :
    Gen Γ (fun x => gateValOf (w x) (Gate.s (i x))) :=
  congr (arr2 (constInt 3) gi) (fun _ => rfl)

/-- Emit `gateValOf (w x) (Gate.sdg (i x))`. -/
def gateSdg {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {i : ∀ x, ι x}
    (gi : Gen Γ (fun x => valOfNat (w x (i x)))) :
    Gen Γ (fun x => gateValOf (w x) (Gate.sdg (i x))) :=
  congr (arr2 (constInt 4) gi) (fun _ => rfl)

/-- Emit `gateValOf (w x) (Gate.cnot (c x) (t x))`. -/
def gateCnot {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {c t : ∀ x, ι x}
    (gc : Gen Γ (fun x => valOfNat (w x (c x))))
    (gt : Gen Γ (fun x => valOfNat (w x (t x)))) :
    Gen Γ (fun x => gateValOf (w x) (Gate.cnot (c x) (t x))) :=
  congr (arr3 (constInt 5) gc gt) (fun _ => rfl)

/-- Emit `gateValOf (w x) (Gate.cz (a x) (b x))`. -/
def gateCz {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {a b : ∀ x, ι x}
    (ga : Gen Γ (fun x => valOfNat (w x (a x))))
    (gb : Gen Γ (fun x => valOfNat (w x (b x)))) :
    Gen Γ (fun x => gateValOf (w x) (Gate.cz (a x) (b x))) :=
  congr (arr3 (constInt 6) ga gb) (fun _ => rfl)

/-- Emit `gateValOf (w x) (Gate.t (i x))`. -/
def gateT {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {i : ∀ x, ι x}
    (gi : Gen Γ (fun x => valOfNat (w x (i x)))) :
    Gen Γ (fun x => gateValOf (w x) (Gate.t (i x))) :=
  congr (arr2 (constInt 7) gi) (fun _ => rfl)

/-- Emit `gateValOf (w x) (Gate.tdg (i x))`. -/
def gateTdg {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {i : ∀ x, ι x}
    (gi : Gen Γ (fun x => valOfNat (w x (i x)))) :
    Gen Γ (fun x => gateValOf (w x) (Gate.tdg (i x))) :=
  congr (arr2 (constInt 8) gi) (fun _ => rfl)

/-- Emit the encoded doubly controlled X gate on the three specified wires. -/
def gateTof {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {c₁ c₂ t : ∀ x, ι x}
    (gc₁ : Gen Γ (fun x => valOfNat (w x (c₁ x))))
    (gc₂ : Gen Γ (fun x => valOfNat (w x (c₂ x))))
    (gt : Gen Γ (fun x => valOfNat (w x (t x)))) :
    Gen Γ (fun x => gateValOf (w x) (Gate.toffoli (c₁ x) (c₂ x) (t x))) :=
  congr (arr4 (constInt 9) gc₁ gc₂ gt) (fun _ => rfl)

/-- Emit `gateListValOf (w x) (Circ.hReg (r x))`. -/
def hReg {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {m : Γ.X → ℕ}
    {r : ∀ x, Fin (m x) → ι x}
    (gr : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (r x i))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (Circ.hReg (r x))) :=
  let hm : Small Γ m := Small.mono (Small.length_of_arr gr.small) (fun x => by simp)
  congr
    (tabulate m (fun x i => gateValOf (w x) (Gate.h (r x i)))
      (congr (lenArr gr) (fun x => by simp)) hm
      (gateH (getFinVec (liftFin gr) finIdx (fun z => z.hi))))
    (fun x => by
      simp only [Circ.hReg, Circ.hLayer, gateListValOf, valOfFinVec, valOfList,
        Function.comp_def, List.map_ofFn]
      rfl)

/-- Emit `gateListValOf (w x) (Circ.cxReg (c x) (t x))`. -/
def cxReg {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {m : Γ.X → ℕ}
    {c t : ∀ x, Fin (m x) → ι x}
    (gc : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (c x i))) _root_.id))
    (gt : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (t x i))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (Circ.cxReg (c x) (t x))) :=
  let hm : Small Γ m := Small.mono (Small.length_of_arr gc.small) (fun x => by simp)
  congr
    (tabulate m (fun x i => gateValOf (w x) (Gate.cnot (c x i) (t x i)))
      (congr (lenArr gc) (fun x => by simp)) hm
      (gateCnot (getFinVec (liftFin gc) finIdx (fun z => z.hi))
        (getFinVec (liftFin gt) finIdx (fun z => z.hi))))
    (fun x => by
      simp only [Circ.cxReg, Circ.cnotOf, gateListValOf, valOfFinVec, valOfList,
        List.map_map, Function.comp_def, List.ofFn_eq_map]
      rfl)

/-- Emit `gateListValOf (w x) (Bank.fred (c x) (a x) (b x))`. -/
def fred {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {c a b : ∀ x, ι x}
    (gc : Gen Γ (fun x => valOfNat (w x (c x))))
    (ga : Gen Γ (fun x => valOfNat (w x (a x))))
    (gb : Gen Γ (fun x => valOfNat (w x (b x)))) :
    Gen Γ (fun x => gateListValOf (w x) (Bank.fred (c x) (a x) (b x))) :=
  congr (arr3 (gateCnot gb ga) (gateTof gc ga gb) (gateCnot gb ga)) (fun _ => rfl)

/-- Value-level gate legalization matching `Gate.legal` on injective wire encodings. -/
def legalGateVal : Val → List Val
  | .arr [.int 6, a, b] =>
      if a = b then [.arr [.int 2, a]]
      else [.arr [.int 0, b], .arr [.int 5, a, b], .arr [.int 0, b]]
  | .arr [.int 5, c, tg] =>
      if c = tg then [] else [.arr [.int 5, c, tg]]
  | .arr [.int 9, c₁, c₂, tg] =>
      if c₁ = tg ∨ c₂ = tg then []
      else if c₁ = c₂ then [.arr [.int 5, c₁, tg]]
      else [.arr [.int 9, c₁, c₂, tg]]
  | v => [v]

lemma legalGateVal_gateValOf {ι : Type*} [DecidableEq ι] {w : ι → ℕ} (hw : Function.Injective w)
    (g : Gate ι) :
    legalGateVal (gateValOf w g) = g.legal.map (gateValOf w) := by
  have heq : ∀ a b : ι, (valOfNat (w a) = valOfNat (w b)) ↔ a = b := fun a b =>
    ⟨fun h => hw (valOfNat_inj h), fun h => by rw [h]⟩
  cases g with
  | cz a b =>
      simp only [gateValOf, legalGateVal, Gate.legal, heq]
      split_ifs <;> rfl
  | cnot c tg =>
      simp only [gateValOf, legalGateVal, Gate.legal, heq]
      split_ifs <;> rfl
  | toffoli c₁ c₂ tg =>
      simp only [gateValOf, legalGateVal, Gate.legal, heq]
      split_ifs <;> rfl
  | _ => rfl

/-- Internal helper generating `Val.arr (legalGateVal (v x))` when `v x` is a gate value. -/
private def legalGateValGen {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    {v : Γ.X → Val} (hv : ∀ x, ∃ g : Gate (ι x), gateValOf (w x) g = v x)
    (gv : Gen Γ v) :
    Gen Γ (fun x => Val.arr (legalGateVal (v x))) :=
  let gArr : Gen Γ (fun x => Val.arr (match v x with | .arr xs => xs | _ => [])) :=
    congr gv (fun x => by obtain ⟨g, hg⟩ := hv x; rw [← hg]; cases g <;> rfl)
  let tag := getArrD gArr (constNat 0)
  let a1 := getArrD gArr (constNat 1)
  let a2 := getArrD gArr (constNat 2)
  let a3 := getArrD gArr (constNat 3)
  let resCz := ite (eqVal a1 a2)
    (arr1 (arr2 (constInt 2) a1))
    (arr3 (arr2 (constInt 0) a2) (arr3 (constInt 5) a1 a2) (arr2 (constInt 0) a2))
  let resCnot := ite (eqVal a1 a2) emptyArr (arr1 gv)
  let resTof := ite (boolOr (eqVal a1 a3) (eqVal a2 a3))
    emptyArr
    (ite (eqVal a1 a2) (arr1 (arr3 (constInt 5) a1 a3)) (arr1 gv))
  congr
    (ite (eqVal tag (constInt 6)) resCz
      (ite (eqVal tag (constInt 5)) resCnot
        (ite (eqVal tag (constInt 9)) resTof (arr1 gv))))
    (fun x => by
      obtain ⟨g, hg⟩ := hv x
      rw [← hg]
      cases g with
      | cz a b =>
          simp only [gateValOf, legalGateVal, valOfInt,
            List.getD_cons_zero, List.getD_cons_succ, decide_true, ↓reduceIte, decide_eq_true_eq]
          split_ifs <;> rfl
      | cnot c tg =>
          have h56 : (Val.int 5 = Val.int 6) = False := by decide
          simp only [gateValOf, legalGateVal, valOfInt,
            List.getD_cons_zero, List.getD_cons_succ, h56, decide_false, Bool.false_eq_true,
            ↓reduceIte, decide_true, decide_eq_true_eq]
          split_ifs <;> rfl
      | toffoli c₁ c₂ tg =>
          have h96 : (Val.int 9 = Val.int 6) = False := by decide
          have h95 : (Val.int 9 = Val.int 5) = False := by decide
          simp only [gateValOf, legalGateVal, valOfInt,
            List.getD_cons_zero, List.getD_cons_succ, h96, h95, decide_false, Bool.false_eq_true,
            ↓reduceIte, decide_true, Bool.or_eq_true, decide_eq_true_eq]
          split_ifs <;> rfl
      | h i | x i | z i | s i | sdg i | t i | tdg i =>
          simp [gateValOf, legalGateVal, valOfInt])

/-- Emit `gateListValOf (w x) (g x).legal` for any gate generator on an injective wire map. -/
def legalGate {Γ : GenCtx} {ι : Γ.X → Type*} [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} (hw : ∀ x, Function.Injective (w x))
    {g : ∀ x, Gate (ι x)}
    (gg : Gen Γ (fun x => gateValOf (w x) (g x))) :
    Gen Γ (fun x => gateListValOf (w x) (g x).legal) :=
  congr (legalGateValGen (fun x => ⟨g x, rfl⟩) gg) (fun x => by
    rw [legalGateVal_gateValOf (hw x)]; rfl)

/-- Legalize a gate list, emitting `gateListValOf (w x) (Prop21.legalList (gs x))`. -/
def legalList {Γ : GenCtx} {ι : Γ.X → Type*} [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} (hw : ∀ x, Function.Injective (w x))
    {gs : ∀ x, List (Gate (ι x))}
    (ggs : Gen Γ (fun x => gateListValOf (w x) (gs x))) :
    Gen Γ (fun x => gateListValOf (w x) (Prop21.legalList (gs x))) :=
  congr
    (flatMapValArr (xs := fun x => (gs x).map (gateValOf (w x))) (f := fun _ v => legalGateVal v) ggs
      (legalGateValGen (Γ := elemArgCtx Γ (fun x => (gs x).map (gateValOf (w x))) ggs.small)
        (ι := fun z => ι z.x) (w := fun z => w z.x)
        (fun z => by obtain ⟨g, _, hg⟩ := List.mem_map.mp z.hv; exact ⟨g, hg⟩)
        (elemVal (hxs := ggs.small))))
    (fun x => by
      simp only [Prop21.legalList, gateListValOf, valOfList, List.flatMap_map, List.map_flatMap]
      congr 1
      apply List.flatMap_congr
      intro g _
      exact legalGateVal_gateValOf (hw x) g)

/-- Alias for `Gen.legalList`. -/
abbrev emitLegalList := @legalList

/-- Legalize a classical gate (`Prop21.legalClass` is definitionally `gs.flatMap Gate.legal`). -/
abbrev legalClassGate {Γ : GenCtx} {ι : Γ.X → Type*} [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} (hw : ∀ x, Function.Injective (w x))
    {g : ∀ x, Gate (ι x)}
    (gg : Gen Γ (fun x => gateValOf (w x) (g x))) :
    Gen Γ (fun x => gateListValOf (w x) (g x).legal) :=
  legalGate hw gg

/-- Legalize a classical gate list, emitting `gateListValOf (w x) (Prop21.legalClass (gs x))`. -/
def legalClassList {Γ : GenCtx} {ι : Γ.X → Type*} [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} (hw : ∀ x, Function.Injective (w x))
    {gs : ∀ x, List (Gate (ι x))}
    (ggs : Gen Γ (fun x => gateListValOf (w x) (gs x))) :
    Gen Γ (fun x => gateListValOf (w x) (Prop21.legalClass (gs x))) :=
  legalList hw ggs

/-- Value-level controlled gate transformation matching `Gate.ctrl`. -/
def ctrlGateVal (cW qW : Val) : Val → List Val
  | .arr [.int 0, i] =>
      [.arr [.int 4, i], .arr [.int 0, i], .arr [.int 7, i], .arr [.int 0, i], .arr [.int 3, i],
       .arr [.int 5, cW, i],
       .arr [.int 4, i], .arr [.int 0, i], .arr [.int 8, i], .arr [.int 0, i], .arr [.int 3, i]]
  | .arr [.int 1, i] => [.arr [.int 5, cW, i]]
  | .arr [.int 2, i] => [.arr [.int 6, cW, i]]
  | .arr [.int 3, i] => [.arr [.int 9, cW, i, qW], .arr [.int 3, qW], .arr [.int 9, cW, i, qW]]
  | .arr [.int 4, i] => [.arr [.int 9, cW, i, qW], .arr [.int 4, qW], .arr [.int 9, cW, i, qW]]
  | .arr [.int 5, a, i] => [.arr [.int 9, cW, a, i]]
  | .arr [.int 6, a, i] => [.arr [.int 0, i], .arr [.int 9, cW, a, i], .arr [.int 0, i]]
  | .arr [.int 7, i] => [.arr [.int 9, cW, i, qW], .arr [.int 7, qW], .arr [.int 9, cW, i, qW]]
  | .arr [.int 8, i] => [.arr [.int 9, cW, i, qW], .arr [.int 8, qW], .arr [.int 9, cW, i, qW]]
  | .arr [.int 9, a, b, i] =>
      [.arr [.int 9, cW, a, qW], .arr [.int 9, qW, b, i], .arr [.int 9, cW, a, qW]]
  | _ => []

lemma ctrlGateVal_gateValOf {ι : Type*} (w : ι → ℕ) (c q : ι) (g : Gate ι) :
    ctrlGateVal (valOfNat (w c)) (valOfNat (w q)) (gateValOf w g) =
      (g.ctrl c q).map (gateValOf w) := by
  cases g <;> rfl

/-- Internal helper generating `Val.arr (ctrlGateVal (cW x) (qW x) (v x))` when `v x` is a gate value. -/
private def ctrlGateValGen {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    {c q : ∀ x, ι x} {v : Γ.X → Val}
    (hv : ∀ x, ∃ g : Gate (ι x), gateValOf (w x) g = v x)
    (gc : Gen Γ (fun x => valOfNat (w x (c x))))
    (gq : Gen Γ (fun x => valOfNat (w x (q x))))
    (gv : Gen Γ v) :
    Gen Γ (fun x => Val.arr (ctrlGateVal (valOfNat (w x (c x))) (valOfNat (w x (q x))) (v x))) :=
  let gArr : Gen Γ (fun x => Val.arr (match v x with | .arr xs => xs | _ => [])) :=
    congr gv (fun x => by obtain ⟨g, hg⟩ := hv x; rw [← hg]; cases g <;> rfl)
  let tag := getArrD gArr (constNat 0)
  let a1 := getArrD gArr (constNat 1)
  let a2 := getArrD gArr (constNat 2)
  let a3 := getArrD gArr (constNat 3)
  let h0a := arr5 (arr2 (constInt 4) a1) (arr2 (constInt 0) a1) (arr2 (constInt 7) a1)
    (arr2 (constInt 0) a1) (arr2 (constInt 3) a1)
  let h0b := arr1 (arr3 (constInt 5) gc a1)
  let h0c := arr5 (arr2 (constInt 4) a1) (arr2 (constInt 0) a1) (arr2 (constInt 8) a1)
    (arr2 (constInt 0) a1) (arr2 (constInt 3) a1)
  let res0 := appendArr (appendArr h0a h0b) h0c
  let res1 := arr1 (arr3 (constInt 5) gc a1)
  let res2 := arr1 (arr3 (constInt 6) gc a1)
  let resPhase := arr3 (arr4 (constInt 9) gc a1 gq) (arr2 tag gq) (arr4 (constInt 9) gc a1 gq)
  let res5 := arr1 (arr4 (constInt 9) gc a1 a2)
  let res6 := arr3 (arr2 (constInt 0) a2) (arr4 (constInt 9) gc a1 a2) (arr2 (constInt 0) a2)
  let res9 := arr3 (arr4 (constInt 9) gc a1 gq) (arr4 (constInt 9) gq a2 a3)
    (arr4 (constInt 9) gc a1 gq)
  congr
    (ite (eqVal tag (constInt 0)) res0
      (ite (eqVal tag (constInt 1)) res1
        (ite (eqVal tag (constInt 2)) res2
          (ite (eqVal tag (constInt 5)) res5
            (ite (eqVal tag (constInt 6)) res6
              (ite (eqVal tag (constInt 9)) res9 resPhase))))))
    (fun x => by
      obtain ⟨g, hg⟩ := hv x
      rw [← hg]
      cases g <;> simp [gateValOf, ctrlGateVal, valOfInt])

/-- Emit `gateListValOf (w x) ((g x).ctrl (c x) (q x))`. -/
def ctrlGate {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    {c q : ∀ x, ι x} {g : ∀ x, Gate (ι x)}
    (gc : Gen Γ (fun x => valOfNat (w x (c x))))
    (gq : Gen Γ (fun x => valOfNat (w x (q x))))
    (gg : Gen Γ (fun x => gateValOf (w x) (g x))) :
    Gen Γ (fun x => gateListValOf (w x) ((g x).ctrl (c x) (q x))) :=
  congr (ctrlGateValGen (fun x => ⟨g x, rfl⟩) gc gq gg) (fun x => by
    rw [ctrlGateVal_gateValOf]; rfl)

/-- Emit `gateListValOf (w x) (ctrlList (c x) (q x) (gs x))`. -/
def ctrlList {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    {c q : ∀ x, ι x} {gs : ∀ x, List (Gate (ι x))}
    (gc : Gen Γ (fun x => valOfNat (w x (c x))))
    (gq : Gen Γ (fun x => valOfNat (w x (q x))))
    (ggs : Gen Γ (fun x => gateListValOf (w x) (gs x))) :
    Gen Γ (fun x => gateListValOf (w x) (Graded.ctrlList (c x) (q x) (gs x))) :=
  congr
    (flatMapValArr (xs := fun x => (gs x).map (gateValOf (w x)))
      (f := fun x v => ctrlGateVal (valOfNat (w x (c x))) (valOfNat (w x (q x))) v) ggs
      (ctrlGateValGen (Γ := elemArgCtx Γ (fun x => (gs x).map (gateValOf (w x))) ggs.small)
        (ι := fun z => ι z.x) (w := fun z => w z.x)
        (c := fun z => c z.x) (q := fun z => q z.x)
        (fun z => by obtain ⟨g, _, hg⟩ := List.mem_map.mp z.hv; exact ⟨g, hg⟩)
        (liftElem gc) (liftElem gq) (elemVal (hxs := ggs.small))))
    (fun x => by
      simp only [Graded.ctrlList, gateListValOf, valOfList, List.flatMap_map, List.map_flatMap]
      congr 1
      apply List.flatMap_congr
      intro g _
      exact ctrlGateVal_gateValOf (w x) (c x) (q x) g)

/-- Value-level adjoint gate transformation matching `S1.adjG`. -/
def adjGateVal : Val → Val
  | .arr [.int 3, i] => .arr [.int 4, i]
  | .arr [.int 4, i] => .arr [.int 3, i]
  | .arr [.int 7, i] => .arr [.int 8, i]
  | .arr [.int 8, i] => .arr [.int 7, i]
  | v => v

lemma adjGateVal_gateValOf {ι : Type*} (w : ι → ℕ) (g : Gate ι) :
    adjGateVal (gateValOf w g) = gateValOf w (S1.adjG g) := by
  cases g <;> rfl

private def adjGateValGen {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    {v : Γ.X → Val} (hv : ∀ x, ∃ g : Gate (ι x), gateValOf (w x) g = v x)
    (gv : Gen Γ v) :
    Gen Γ (fun x => adjGateVal (v x)) :=
  let gArr : Gen Γ (fun x => Val.arr (match v x with | .arr xs => xs | _ => [])) :=
    congr gv (fun x => by obtain ⟨g, hg⟩ := hv x; rw [← hg]; cases g <;> rfl)
  let tag := getArrD gArr (constNat 0)
  let a1 := getArrD gArr (constNat 1)
  congr
    (ite (eqVal tag (constInt 3)) (arr2 (constInt 4) a1)
      (ite (eqVal tag (constInt 4)) (arr2 (constInt 3) a1)
        (ite (eqVal tag (constInt 7)) (arr2 (constInt 8) a1)
          (ite (eqVal tag (constInt 8)) (arr2 (constInt 7) a1) gv))))
    (fun x => by
      obtain ⟨g, hg⟩ := hv x
      rw [← hg]
      cases g <;> simp [gateValOf, adjGateVal, valOfInt])

/-- Emit `gateValOf (w x) (S1.adjG (g x))`. -/
def adjGate {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {g : ∀ x, Gate (ι x)}
    (gg : Gen Γ (fun x => gateValOf (w x) (g x))) :
    Gen Γ (fun x => gateValOf (w x) (S1.adjG (g x))) :=
  congr (adjGateValGen (fun x => ⟨g x, rfl⟩) gg) (fun x => adjGateVal_gateValOf (w x) (g x))

/-- Emit `gateListValOf (w x) (S1.adjL (gs x))`. -/
def adjList {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ} {gs : ∀ x, List (Gate (ι x))}
    (ggs : Gen Γ (fun x => gateListValOf (w x) (gs x))) :
    Gen Γ (fun x => gateListValOf (w x) (S1.adjL (gs x))) :=
  congr
    (reverseArr
      (mapArr (xs := fun x => (gs x).map (gateValOf (w x))) (f := fun _ v => adjGateVal v) ggs
        (adjGateValGen (Γ := elemArgCtx Γ (fun x => (gs x).map (gateValOf (w x))) ggs.small)
          (ι := fun z => ι z.x) (w := fun z => w z.x)
          (fun z => by obtain ⟨g, _, hg⟩ := List.mem_map.mp z.hv; exact ⟨g, hg⟩)
          (elemVal (hxs := ggs.small)))))
    (fun x => by
      simp only [S1.adjL, gateListValOf, valOfList, List.map_reverse, List.map_map]
      congr 2
      apply List.map_congr_left
      intro g _
      exact adjGateVal_gateValOf (w x) g)

/-! ### Part 3D: General `Gen.emitDecoder` -/

private lemma list_finRange_flatMap_eq_range {α : Type*} (n : ℕ) (f : ℕ → List α) :
    (List.finRange n).flatMap (fun i => f i.1) = (List.range n).flatMap f := by
  have hmap : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro j hj₁ hj₂; simp
  rw [← hmap, List.flatMap_map]

private lemma list_finRange_flatMap_eq_range_dite {α : Type*} (n : ℕ)
    (f : ∀ k, k < n → List α) :
    (List.finRange n).flatMap (fun i => f i.1 i.2) =
      (List.range n).flatMap (fun k => if h : k < n then f k h else []) := by
  have h1 : (List.finRange n).flatMap (fun i => f i.1 i.2) =
      (List.finRange n).flatMap (fun i => if h : i.1 < n then f i.1 h else []) :=
    List.flatMap_congr fun i _ => (dif_pos i.2).symm
  exact h1.trans (list_finRange_flatMap_eq_range n fun k => if h : k < n then f k h else [])

/-- General one-hot decoder emitter: given wire arrays `lc` and `ec` (of length `Lc` and `2 ^ Lc`),
emits `gateListValOf (w x) (Circ.decoder (Lc x) (lc x) (ec x))`. -/
def emitDecoder {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    {Lc : Γ.X → ℕ} {lc : ∀ x, Fin (Lc x) → ι x} {ec : ∀ x, Bits (Fin (Lc x)) → ι x}
    (gLc : Gen Γ (fun x => valOfNat (Lc x)))
    (glc : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (lc x i))) _root_.id))
    (gec : Gen Γ (fun x => valOfFinVec (fun idx =>
      valOfNat (w x (ec x (Prop21.bitsEquivFin (Lc x) idx)))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (Circ.decoder (Lc x) (lc x) (ec x))) :=
  have hPowLc : Small Γ (fun x => 2 ^ Lc x) :=
    Small.mono (Small.length_of_arr gec.small) (fun x => by simp)
  have hLc : Small Γ Lc := Small.mono hPowLc (fun x => le_of_lt Nat.lt_two_pow_self)
  let ecN : ∀ x, ℕ → ι x := fun x j =>
    if h : j < 2 ^ Lc x then ec x (Prop21.bitsEquivFin (Lc x) ⟨j, h⟩) else ec x (fun _ => false)
  let initG : Gen Γ (fun x => Val.arr [gateValOf (w x) (Gate.x (ecN x 0))]) :=
    congr (arr1 (gateX (getFinVec gec (constNat 0) (fun x => Nat.two_pow_pos (Lc x)))))
      (fun x => by simp [ecN])
  let stepCtx := finArgCtx Γ Lc hLc
  have hStepSmall : Small stepCtx (fun z => z.i) := by
    rcases hLc with ⟨k, hk⟩
    exact ⟨k, fun z => le_trans (le_of_lt z.hi) (hk z.x)⟩
  have hPowStepSmall : Small stepCtx (fun z => 2 ^ z.i) := by
    rcases hPowLc with ⟨k, hk⟩
    exact ⟨k, fun z => le_trans (Nat.pow_le_pow_right (by decide) (le_of_lt z.hi)) (hk z.x)⟩
  let gPow : Gen stepCtx (fun z => valOfNat (2 ^ z.i)) :=
    congr (shiftLNat (constNat 1) finIdx hStepSmall) (fun z => by simp)
  let gxWire : Gen stepCtx (fun z => valOfNat (w z.x (lc z.x ⟨Lc z.x - 1 - z.i, by have := z.hi; omega⟩))) :=
    getFinVec (liftFin glc)
      (subNat (subNat (liftFin gLc) (constNat 1)) finIdx)
      (fun z => by have := z.hi; omega)
  let innerCtx := finArgCtx stepCtx (fun z => 2 ^ z.i) hPowStepSmall
  let innerElem : Gen innerCtx (fun u =>
      Val.arr ([Gate.toffoli (ecN u.x.x u.i) (lc u.x.x ⟨Lc u.x.x - 1 - u.x.i, by have := u.x.hi; omega⟩)
                  (ecN u.x.x (2 ^ u.x.i + u.i)),
                Gate.cnot (ecN u.x.x (2 ^ u.x.i + u.i)) (ecN u.x.x u.i)].map (gateValOf (w u.x.x)))) :=
    have hlt0 : ∀ u : innerCtx.X, u.i < 2 ^ Lc u.x.x := fun u =>
      lt_of_lt_of_le u.hi (Nat.pow_le_pow_right (by decide) (le_of_lt u.x.hi))
    have hlt1 : ∀ u : innerCtx.X, 2 ^ u.x.i + u.i < 2 ^ Lc u.x.x := fun u => by
      have h1 : 2 ^ u.x.i + u.i < 2 ^ (u.x.i + 1) := by
        rw [pow_succ, mul_two]; have := u.hi; omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) u.x.hi)
    let gw0 := getFinVec (liftFin (liftFin gec)) finIdx hlt0
    let gw1 := getFinVec (liftFin (liftFin gec)) (addNat (liftFin gPow) finIdx) hlt1
    congr
      (arr2 (gateTof gw0 (liftFin gxWire) gw1) (gateCnot gw1 gw0))
      (fun u => by
        dsimp only [ecN, id_eq, valOfPair]
        rw [dif_pos (hlt0 u), dif_pos (hlt1 u)]
        rfl)
  let stepBody : Gen stepCtx (fun z =>
      Val.arr ((decoderStep (lc z.x ⟨Lc z.x - 1 - z.i, by have := z.hi; omega⟩)
        (ecN z.x) (2 ^ z.i)).map (gateValOf (w z.x)))) :=
    congr
      (flatMapArr (Γ := stepCtx) (fun z => 2 ^ z.i)
        (fun z j => [Gate.toffoli (ecN z.x j.1) (lc z.x ⟨Lc z.x - 1 - z.i, by have := z.hi; omega⟩)
            (ecN z.x (2 ^ z.i + j.1)),
          Gate.cnot (ecN z.x (2 ^ z.i + j.1)) (ecN z.x j.1)].map (gateValOf (w z.x)))
        gPow hPowStepSmall innerElem)
      (fun z => by
        congr 1
        rw [decoderStep, List.map_flatMap]
        exact list_finRange_flatMap_eq_range (2 ^ z.i) fun a =>
          [Gate.toffoli (ecN z.x a) (lc z.x ⟨Lc z.x - 1 - z.i, by have := z.hi; omega⟩)
              (ecN z.x (2 ^ z.i + a)),
            Gate.cnot (ecN z.x (2 ^ z.i + a)) (ecN z.x a)].map (gateValOf (w z.x)))
  let body := flatMapArr Lc
    (fun x step => (decoderStep (lc x ⟨Lc x - 1 - step.1, by omega⟩) (ecN x) (2 ^ step.1)).map
      (gateValOf (w x)))
    gLc hLc stepBody
  congr (appendArr initG body) (fun x => by
    rw [← iterDecoder_eq_decoder (Lc x) (lc x) (ec x) (ecN x) (fun j hj => dif_pos hj)]
    simp only [iterDecoder, gateListValOf, valOfList, List.map_append, List.map_cons,
      List.map_nil, List.map_flatMap]
    congr 2
    rw [list_finRange_flatMap_eq_range_dite (Lc x)
      (fun step hstep => (decoderStep (lc x ⟨Lc x - 1 - step, by omega⟩) (ecN x) (2 ^ step)).map
        (gateValOf (w x)))]
    apply List.flatMap_congr
    intro step _
    split_ifs <;> rfl)

/-! ### Part 3E: General `Gen.emitDfsLinMap`, `Gen.emitDfsPhase`, `Gen.emitCtrlXor`, `Gen.emitExtRead` -/

/-- Accessor helpers for `DfsFrame`. -/
def dfsFrameIsGate {a b : ℕ} {ι : Type*} : DfsFrame a b ι → Bool
  | .gate _ => true
  | .block _ _ _ _ => false

def dfsFrameColIdx {a b : ℕ} {ι : Type*} : DfsFrame a b ι → ℕ
  | .gate _ => 0
  | .block c _ _ _ => c

def dfsFrameWidth {a b : ℕ} {ι : Type*} : DfsFrame a b ι → ℕ
  | .gate _ => 0
  | .block _ k _ _ => k

def dfsFrameRows {a b : ℕ} {ι : Type*} : DfsFrame a b ι → List (Fin b)
  | .gate _ => []
  | .block _ _ _ rs => rs

/-- Pure one-step DFS work-stack transition matching `DfsFrame.emit`. -/
def dfsStep {a b : ℕ} {ι : Type*} (x : Fin a → ι) (y : Fin b → ι) (acc : ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) :
    List (DfsFrame a b ι) × List (Gate ι) → List (DfsFrame a b ι) × List (Gate ι)
  | ([], out) => ([], out)
  | (.gate g :: rest, out) => (rest, out ++ [g])
  | (.block _ 0 _ rows :: rest, out) =>
      (rest, out ++ rows.map fun r => Gate.cnot acc (y r))
  | (.block colIdx (k + 1) hle rows :: rest, out) =>
      let rows0 := rows.filter fun r => !decide (M r ⟨colIdx, by omega⟩ = 1)
      let rows1 := rows.filter fun r => decide (M r ⟨colIdx, by omega⟩ = 1)
      let g := Gate.cnot (x ⟨colIdx, by omega⟩) acc
      ([.block (colIdx + 1) k (by omega) rows0, .gate g,
        .block (colIdx + 1) k (by omega) rows1, .gate g] ++ rest, out)

lemma dfsStep_inv {a b : ℕ} {ι : Type*} (x : Fin a → ι) (y : Fin b → ι) (acc : ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) (st : List (DfsFrame a b ι) × List (Gate ι)) :
    (dfsStep x y acc M st).2 ++ (dfsStep x y acc M st).1.flatMap (DfsFrame.emit x y acc M) =
      st.2 ++ st.1.flatMap (DfsFrame.emit x y acc M) := by
  rcases st with ⟨stack, out⟩
  cases stack with
  | nil => rfl
  | cons f rest =>
      cases f with
      | gate g =>
          simp [dfsStep, DfsFrame.emit, List.append_assoc]
      | block colIdx k hle rows =>
          cases k with
          | zero =>
              simp [dfsStep, DfsFrame.emit_block_zero, List.append_assoc]
          | succ k =>
              simp only [dfsStep, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil]
              rw [DfsFrame.emit_block_succ x y acc M colIdx k hle rows]
              simp only [List.append_assoc]

lemma dfsStep_pops {a b : ℕ} {ι : Type*} (x : Fin a → ι) (y : Fin b → ι) (acc : ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) (stack : List (DfsFrame a b ι)) (out : List (Gate ι))
    (hne : stack ≠ []) :
    ((dfsStep x y acc M (stack, out)).1.map DfsFrame.pops).sum + 1 =
      (stack.map DfsFrame.pops).sum := by
  cases stack with
  | nil => exact absurd rfl hne
  | cons f rest =>
      cases f with
      | gate g =>
          simp [dfsStep, DfsFrame.pops]; omega
      | block colIdx k hle rows =>
          cases k with
          | zero =>
              simp [dfsStep, DfsFrame.pops]; omega
          | succ k =>
              have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              simp only [dfsStep, List.map_append, List.map_cons, List.map_nil,
                List.sum_append, List.sum_cons, List.sum_nil, DfsFrame.pops, pow_succ]
              omega

lemma dfsStep_iter_inv {a b : ℕ} {ι : Type*} (x : Fin a → ι) (y : Fin b → ι) (acc : ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) (t : ℕ) (st : List (DfsFrame a b ι) × List (Gate ι)) :
    ((dfsStep x y acc M)^[t] st).2 ++
      ((dfsStep x y acc M)^[t] st).1.flatMap (DfsFrame.emit x y acc M) =
      st.2 ++ st.1.flatMap (DfsFrame.emit x y acc M) := by
  induction t generalizing st with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply, ih, dfsStep_inv]

lemma dfsStep_iter_pops {a b : ℕ} {ι : Type*} (x : Fin a → ι) (y : Fin b → ι) (acc : ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) (t : ℕ) (st : List (DfsFrame a b ι) × List (Gate ι))
    (ht : t ≤ (st.1.map DfsFrame.pops).sum) :
    (((dfsStep x y acc M)^[t] st).1.map DfsFrame.pops).sum + t =
      (st.1.map DfsFrame.pops).sum := by
  induction t generalizing st with
  | zero => simp
  | succ t ih =>
      rcases st with ⟨stack, out⟩
      dsimp only at ht ⊢
      have hne : stack ≠ [] := by
        intro hnil; subst hnil; simp at ht
      have h1 := dfsStep_pops x y acc M stack out hne
      have ht' : t ≤ ((dfsStep x y acc M (stack, out)).1.map DfsFrame.pops).sum := by omega
      have h2 := ih (dfsStep x y acc M (stack, out)) ht'
      rw [Function.iterate_succ_apply]
      omega

lemma dfsStep_iter_rows_le {a b : ℕ} {ι : Type*} (x : Fin a → ι) (y : Fin b → ι) (acc : ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) (t : ℕ) (st : List (DfsFrame a b ι) × List (Gate ι))
    (h0 : ∀ f ∈ st.1, (dfsFrameRows f).length ≤ b) :
    ∀ f ∈ ((dfsStep x y acc M)^[t] st).1, (dfsFrameRows f).length ≤ b := by
  induction t generalizing st with
  | zero => exact h0
  | succ t ih =>
      rw [Function.iterate_succ_apply]
      apply ih
      rcases st with ⟨stack, out⟩
      cases stack with
      | nil => exact h0
      | cons f rest =>
          have hrest : ∀ f' ∈ rest, (dfsFrameRows f').length ≤ b :=
            fun f' hf' => h0 f' (List.mem_cons_of_mem _ hf')
          cases f with
          | gate g => exact hrest
          | block colIdx k hle rows =>
              have hrows : rows.length ≤ b := h0 _ List.mem_cons_self
              cases k with
              | zero => exact hrest
              | succ k =>
                  intro f' hf'
                  simp only [dfsStep, List.mem_append, List.mem_cons, List.not_mem_nil,
                    or_false] at hf'
                  rcases hf' with (rfl | rfl | rfl | rfl) | hf'
                  · exact le_trans (List.length_filter_le _ _) hrows
                  · simp [dfsFrameRows]
                  · exact le_trans (List.length_filter_le _ _) hrows
                  · simp [dfsFrameRows]
                  · exact hrest f' hf'

lemma dfsStep_iter_gate_bound {a b : ℕ} {ι : Type*} (w : ι → ℕ) (B_w : ℕ)
    (x : Fin a → ι) (y : Fin b → ι) (acc : ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2))
    (hx : ∀ j, (valOfNat (w (x j))).bitLen ≤ B_w)
    (hy : ∀ r, (valOfNat (w (y r))).bitLen ≤ B_w)
    (hacc : (valOfNat (w acc)).bitLen ≤ B_w) :
    ∀ (t : ℕ) (st : List (DfsFrame a b ι) × List (Gate ι)),
      (∀ g ∈ st.2, (gateValOf w g).bitLen ≤ 11 + 3 * B_w) →
      (∀ f ∈ st.1, match f with | .gate g => (gateValOf w g).bitLen ≤ 11 + 3 * B_w | .block _ _ _ _ => True) →
      (∀ g ∈ ((dfsStep x y acc M)^[t] st).2, (gateValOf w g).bitLen ≤ 11 + 3 * B_w) ∧
      (∀ f ∈ ((dfsStep x y acc M)^[t] st).1,
        match f with | .gate g => (gateValOf w g).bitLen ≤ 11 + 3 * B_w | .block _ _ _ _ => True) := by
  have hcnot : ∀ u v : ι, (valOfNat (w u)).bitLen ≤ B_w → (valOfNat (w v)).bitLen ≤ B_w →
      (gateValOf w (Gate.cnot u v)).bitLen ≤ 11 + 3 * B_w := by
    intro u v hu hv
    have h5 : (Val.int 5).bitLen = 5 := by decide
    simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, h5]
    omega
  intro t
  induction t with
  | zero => intro st h1 h2; exact ⟨h1, h2⟩
  | succ t ih =>
      intro st h1 h2
      rw [Function.iterate_succ_apply]
      apply ih
      · rcases st with ⟨stack, out⟩
        cases stack with
        | nil => exact h1
        | cons f rest =>
            cases f with
            | gate g =>
                intro g' hg'
                simp only [dfsStep, List.mem_append, List.mem_singleton] at hg'
                rcases hg' with hg' | rfl
                · exact h1 g' hg'
                · exact h2 _ List.mem_cons_self
            | block colIdx k hle rows =>
                cases k with
                | zero =>
                    intro g' hg'
                    simp only [dfsStep, List.mem_append, List.mem_map] at hg'
                    rcases hg' with hg' | ⟨r, _, rfl⟩
                    · exact h1 g' hg'
                    · exact hcnot acc (y r) hacc (hy r)
                | succ k => exact h1
      · rcases st with ⟨stack, out⟩
        cases stack with
        | nil => exact h2
        | cons f rest =>
            have hrest := fun f' hf' => h2 f' (List.mem_cons_of_mem _ hf')
            cases f with
            | gate g => exact hrest
            | block colIdx k hle rows =>
                cases k with
                | zero => exact hrest
                | succ k =>
                    intro f' hf'
                    simp only [dfsStep, List.mem_append, List.mem_cons, List.not_mem_nil,
                      or_false] at hf'
                    rcases hf' with (rfl | rfl | rfl | rfl) | hf'
                    · trivial
                    · exact hcnot (x ⟨colIdx, by omega⟩) acc (hx _) hacc
                    · trivial
                    · exact hcnot (x ⟨colIdx, by omega⟩) acc (hx _) hacc
                    · exact hrest f' hf'

private lemma length_le_sum_pops {a b : ℕ} {ι : Type*} (live : List (DfsFrame a b ι)) :
    live.length ≤ (live.map DfsFrame.pops).sum := by
  induction live with
  | nil => simp
  | cons f fs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := f.pops_pos
      omega

private lemma bitLen_dfsFrameValOf_bound {a b : ℕ} {ι : Type*} (w : ι → ℕ) (B_w : ℕ)
    (f : DfsFrame a b ι)
    (hgate : match f with | .gate g => (gateValOf w g).bitLen ≤ 11 + 3 * B_w | .block _ _ _ _ => True)
    (hrows : (dfsFrameRows f).length ≤ b) :
    (dfsFrameValOf w f).bitLen ≤ 20 + 3 * B_w + a + a + b * (b + 3) := by
  have h0b : (Val.int 0).bitLen = 2 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  cases f with
  | gate g =>
      dsimp only at hgate
      simp only [dfsFrameValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, h1b]
      omega
  | block colIdx k hle rows =>
      dsimp only [dfsFrameRows] at hrows
      have hcol : (Val.int colIdx).bitLen ≤ a + 2 := by
        have := nat_size_le_self colIdx; simp; omega
      have hk : (Val.int k).bitLen ≤ a + 2 := by
        have := nat_size_le_self k; simp; omega
      have hrl : (valOfList (fun r : Fin b => Val.int r.1) rows).bitLen ≤ 1 + b * (b + 3) := by
        have h1 := bitLen_valOfList_le (enc := fun r : Fin b => Val.int r.1) (xs := rows) (B := b + 2)
          (fun r _ => by have := nat_size_le_self r.1; have := r.2; simp; omega)
        have h2 : rows.length * (1 + (b + 2)) ≤ b * (b + 3) := Nat.mul_le_mul hrows (by omega)
        omega
      simp only [dfsFrameValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, h0b]
      omega

private lemma two_pow_max_log_le' {b : ℕ} (hb : 1 ≤ b) :
    2 ^ (max 1 (Nat.log 2 b)) ≤ 2 * b := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · simp
  · have hlog : 1 ≤ Nat.log 2 b := Nat.le_log_of_pow_le (by norm_num) (by omega)
    rw [max_eq_right hlog]
    exact (Nat.pow_log_le_self 2 (by omega)).trans (by omega)

private lemma dfsBlock_stateSmall {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    {a b colOff k : Γ.X → ℕ}
    (hle : ∀ x, colOff x + k x ≤ a x)
    (hPowK : Small Γ (fun x => 2 ^ k x))
    {xw : ∀ x, Fin (a x) → ι x} {yw : ∀ x, Fin (b x) → ι x} {acc : ∀ x, ι x}
    {M : ∀ x, Matrix (Fin (b x)) (Fin (a x)) (ZMod 2)}
    (hxSmall : Small Γ (fun x => (valOfFinVec (fun j => valOfNat (w x (xw x j))) _root_.id).bitLen))
    (hySmall : Small Γ (fun x => (valOfFinVec (fun r => valOfNat (w x (yw x r))) _root_.id).bitLen))
    (haccSmall : Small Γ (fun x => (valOfNat (w x (acc x))).bitLen)) :
    ∃ d, ∀ x t, t ≤ 4 * 2 ^ k x - 3 →
      (valOfPair
        (valOfList (dfsFrameValOf (w x))
          ((dfsStep (xw x) (yw x) (acc x) (M x))^[t]
            ([.block (colOff x) (k x) (hle x) (List.finRange (b x))], [])).1)
        (gateListValOf (w x)
          ((dfsStep (xw x) (yw x) (acc x) (M x))^[t]
            ([.block (colOff x) (k x) (hle x) (List.finRange (b x))], [])).2)).bitLen ≤
      polyBd d (Γ.size x) := by
  have haSmall : Small Γ a := Small.mono (Small.length_of_arr hxSmall) (fun x => by simp)
  have hbSmall : Small Γ b := Small.mono (Small.length_of_arr hySmall) (fun x => by simp)
  let steps : Γ.X → ℕ := fun x => 4 * 2 ^ k x - 3
  have hStepsSmall : Small Γ steps :=
    Small.mono (Small.of_le_mul 4 hPowK (fun _ => le_rfl)) (fun x => Nat.sub_le _ _)
  let Bw : Γ.X → ℕ := fun x =>
    (valOfFinVec (fun j => valOfNat (w x (xw x j))) _root_.id).bitLen +
    (valOfFinVec (fun r => valOfNat (w x (yw x r))) _root_.id).bitLen +
    (valOfNat (w x (acc x))).bitLen + 1
  have hBwSmall : Small Γ Bw :=
    Small.add (Small.add (Small.add hxSmall hySmall) haccSmall) (Small.const 1)
  let Bf : Γ.X → ℕ := fun x => 20 + 3 * Bw x + a x + a x + b x * (b x + 3)
  have hBfSmall : Small Γ Bf :=
    Small.add
      (Small.add
        (Small.add (Small.add (Small.const 20) (Small.of_le_mul 3 hBwSmall (fun _ => le_rfl))) haSmall)
        haSmall)
      (Small.mul hbSmall (Small.add hbSmall (Small.const 3)))
  let Bout : Γ.X → ℕ := fun x => 1 + (2 * 2 ^ k x + b x) * (12 + 3 * Bw x)
  have hBoutSmall : Small Γ Bout :=
    Small.add (Small.const 1)
      (Small.mul (Small.add (Small.of_le_mul 2 hPowK (fun _ => le_rfl)) hbSmall)
        (Small.add (Small.const 12) (Small.of_le_mul 3 hBwSmall (fun _ => le_rfl))))
  have hTot : Small Γ (fun x => (1 + steps x * (1 + Bf x)) + Bout x + 3) :=
    Small.add (Small.add (Small.add (Small.const 1) (Small.mul hStepsSmall (Small.add (Small.const 1) hBfSmall)))
      hBoutSmall) (Small.const 3)
  rcases hTot with ⟨d, hd⟩
  refine ⟨d, fun x t ht => ?_⟩
  let initSt : List (DfsFrame (a x) (b x) (ι x)) × List (Gate (ι x)) :=
    ([.block (colOff x) (k x) (hle x) (List.finRange (b x))], [])
  let st := (dfsStep (xw x) (yw x) (acc x) (M x))^[t] initSt
  have hxwB : ∀ j : Fin (a x), (valOfNat (w x (xw x j))).bitLen ≤ Bw x := fun j => by
    have h1 := Val.bitLen_getD_le
      ((List.ofFn (_root_.id : Fin (a x) → Fin (a x))).map fun j' => valOfNat (w x (xw x j'))) j.1
    rw [list_getD_valOfFinVec _ _ j.2] at h1
    simp only [id_eq, Fin.eta] at h1
    change (valOfNat (w x (xw x j))).bitLen ≤
      (valOfFinVec (fun j' => valOfNat (w x (xw x j'))) _root_.id).bitLen + 1 at h1
    dsimp only [Bw]; omega
  have hywB : ∀ r : Fin (b x), (valOfNat (w x (yw x r))).bitLen ≤ Bw x := fun r => by
    have h1 := Val.bitLen_getD_le
      ((List.ofFn (_root_.id : Fin (b x) → Fin (b x))).map fun r' => valOfNat (w x (yw x r'))) r.1
    rw [list_getD_valOfFinVec _ _ r.2] at h1
    simp only [id_eq, Fin.eta] at h1
    change (valOfNat (w x (yw x r))).bitLen ≤
      (valOfFinVec (fun r' => valOfNat (w x (yw x r'))) _root_.id).bitLen + 1 at h1
    dsimp only [Bw]; omega
  have haccB : (valOfNat (w x (acc x))).bitLen ≤ Bw x := by dsimp only [Bw]; omega
  have hrows := dfsStep_iter_rows_le (xw x) (yw x) (acc x) (M x) t initSt (by
    intro f hf; simp only [initSt, List.mem_singleton] at hf; subst hf; simp [dfsFrameRows])
  have hgB := dfsStep_iter_gate_bound (w x) (Bw x) (xw x) (yw x) (acc x) (M x) hxwB hywB haccB
    t initSt (fun _ h => by simp [initSt] at h) (by
      intro f hf; simp only [initSt, List.mem_singleton] at hf; subst hf; trivial)
  have hpops0 : (initSt.1.map DfsFrame.pops).sum = steps x := by
    simp [initSt, DfsFrame.pops, steps]
  have hpopsT := dfsStep_iter_pops (xw x) (yw x) (acc x) (M x) t initSt (by rw [hpops0]; exact ht)
  change (st.1.map DfsFrame.pops).sum + t = (initSt.1.map DfsFrame.pops).sum at hpopsT
  have hstLen : st.1.length ≤ steps x := by
    have := length_le_sum_pops st.1
    omega
  have hstBit : (valOfList (dfsFrameValOf (w x)) st.1).bitLen ≤ 1 + steps x * (1 + Bf x) := by
    have h1 := bitLen_valOfList_le (enc := dfsFrameValOf (w x)) (xs := st.1) (B := Bf x)
      (fun f hf => bitLen_dfsFrameValOf_bound (w x) (Bw x) f (hgB.2 f hf) (hrows f hf))
    exact le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hstLen) 1)
  have houtLen : st.2.length ≤ 2 * 2 ^ k x + b x := by
    have hinv := dfsStep_iter_inv (xw x) (yw x) (acc x) (M x) t initSt
    have hlen := congrArg List.length hinv
    change (st.2 ++ st.1.flatMap (DfsFrame.emit (xw x) (yw x) (acc x) (M x))).length =
      (initSt.2 ++ initSt.1.flatMap (DfsFrame.emit (xw x) (yw x) (acc x) (M x))).length at hlen
    simp only [List.length_append, initSt, List.length_nil, zero_add, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, DfsFrame.emit, Prop21.length_dfsBlock,
      List.length_finRange] at hlen
    omega
  have houtBit : (gateListValOf (w x) st.2).bitLen ≤ Bout x := by
    have h1 := bitLen_valOfList_le (enc := gateValOf (w x)) (xs := st.2)
      (B := 11 + 3 * Bw x) (fun g hg => hgB.1 g hg)
    have hadd : 1 + (11 + 3 * Bw x) = 12 + 3 * Bw x := by omega
    rw [hadd] at h1
    exact le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ houtLen) 1)
  have hpair : (valOfPair (valOfList (dfsFrameValOf (w x)) st.1) (gateListValOf (w x) st.2)).bitLen =
      (valOfList (dfsFrameValOf (w x)) st.1).bitLen + (gateListValOf (w x) st.2).bitLen + 3 :=
    bitLen_valOfPair _ _
  have hdd : (1 + steps x * (1 + Bf x)) + Bout x + 3 ≤ polyBd d (Γ.size x) := hd x
  change (valOfPair (valOfList (dfsFrameValOf (w x)) st.1) (gateListValOf (w x) st.2)).bitLen ≤ _
  omega

private def dfsBlockBranchGate {ctx : GenCtx} {ι : ctx.X → Type*} {w : ∀ z, ι z → ℕ}
    {a b : ctx.X → ℕ} {xw : ∀ z, Fin (a z) → ι z} {yw : ∀ z, Fin (b z) → ι z}
    {acc : ∀ z, ι z} {M : ∀ z, Matrix (Fin (b z)) (Fin (a z)) (ZMod 2)}
    {st : ∀ z, List (DfsFrame (a z) (b z) (ι z)) × List (Gate (ι z))}
    (hne : ∀ z, (st z).1 ≠ [])
    (hgate : ∀ z, dfsFrameIsGate ((st z).1.head (hne z)) = true)
    (gRest : Gen ctx (fun z => Val.arr ((st z).1.tail.map (dfsFrameValOf (w z)))))
    (gOut : Gen ctx (fun z => Val.arr ((st z).2.map (gateValOf (w z)))))
    (gTopArr : Gen ctx (fun z =>
      Val.arr (match dfsFrameValOf (w z) ((st z).1.head (hne z)) with | .arr xs => xs | _ => []))) :
    Gen ctx (fun z => valOfPair
      (valOfList (dfsFrameValOf (w z)) (dfsStep (xw z) (yw z) (acc z) (M z) (st z)).1)
      (gateListValOf (w z) (dfsStep (xw z) (yw z) (acc z) (M z) (st z)).2)) :=
  congr (pair gRest (pushArr gOut (getArrD gTopArr (constNat 1)))) (fun z => by
    obtain ⟨f, rest, hs⟩ := List.exists_cons_of_ne_nil (hne z)
    have hhead : (st z).1.head (hne z) = f := by simp [hs]
    have htail : (st z).1.tail = rest := by simp [hs]
    have hg : dfsFrameIsGate f = true := by rw [← hhead]; exact hgate z
    cases f with
    | block _ _ _ _ => simp [dfsFrameIsGate] at hg
    | gate g =>
        rw [hhead, htail, show st z = (.gate g :: rest, (st z).2) from Prod.ext hs rfl]
        simp [dfsStep, valOfList, gateListValOf, dfsFrameValOf])

private def dfsBlockBranchLeaf {ctx : GenCtx} {ι : ctx.X → Type*} {w : ∀ z, ι z → ℕ}
    {a b : ctx.X → ℕ} {xw : ∀ z, Fin (a z) → ι z} {yw : ∀ z, Fin (b z) → ι z}
    {acc : ∀ z, ι z} {M : ∀ z, Matrix (Fin (b z)) (Fin (a z)) (ZMod 2)}
    {st : ∀ z, List (DfsFrame (a z) (b z) (ι z)) × List (Gate (ι z))}
    (hne : ∀ z, (st z).1 ≠ [])
    (hblk : ∀ z, dfsFrameIsGate ((st z).1.head (hne z)) = false)
    (hkk0 : ∀ z, dfsFrameWidth ((st z).1.head (hne z)) = 0)
    (gy : Gen ctx (fun z => valOfFinVec (fun r => valOfNat (w z (yw z r))) _root_.id))
    (gacc : Gen ctx (fun z => valOfNat (w z (acc z))))
    (gRest : Gen ctx (fun z => Val.arr ((st z).1.tail.map (dfsFrameValOf (w z)))))
    (gOut : Gen ctx (fun z => Val.arr ((st z).2.map (gateValOf (w z)))))
    (gRows : Gen ctx (fun z => Val.arr ((dfsFrameRows ((st z).1.head (hne z))).map fun r => valOfNat r.1))) :
    Gen ctx (fun z => valOfPair
      (valOfList (dfsFrameValOf (w z)) (dfsStep (xw z) (yw z) (acc z) (M z) (st z)).1)
      (gateListValOf (w z) (dfsStep (xw z) (yw z) (acc z) (M z) (st z)).2)) :=
  let leafElemCtx := elemArgCtx ctx
    (fun z => (dfsFrameRows ((st z).1.head (hne z))).map fun r => valOfNat r.1) gRows.small
  let gLeafGates : Gen ctx (fun z => Val.arr
      (((dfsFrameRows ((st z).1.head (hne z))).map fun r => valOfNat r.1).map fun rv =>
        Val.arr [.int 5, valOfNat (w z (acc z)),
          ((List.ofFn (_root_.id : Fin (b z) → Fin (b z))).map
            fun r => valOfNat (w z (yw z r))).getD ((natOfVal rv).getD 0) (.int 0)])) :=
    mapArr gRows
      (arr3 (constInt 5) (liftElem gacc)
        (getArrD (Γ := leafElemCtx)
          (xs := fun u => (List.ofFn (_root_.id : Fin (b u.x) → Fin (b u.x))).map
            fun r => valOfNat (w u.x (yw u.x r)))
          (liftElem gy)
          (congr (elemVal (hxs := gRows.small)) (fun u => by
            obtain ⟨r, _, hr⟩ := List.mem_map.mp u.hv
            rw [← hr]; simp))))
  congr (pair gRest (appendArr gOut gLeafGates)) (fun z => by
    obtain ⟨f, rest, hs⟩ := List.exists_cons_of_ne_nil (hne z)
    have hhead : (st z).1.head (hne z) = f := by simp [hs]
    have htail : (st z).1.tail = rest := by simp [hs]
    have hb : dfsFrameIsGate f = false := by rw [← hhead]; exact hblk z
    have hk : dfsFrameWidth f = 0 := by rw [← hhead]; exact hkk0 z
    cases f with
    | gate _ => simp [dfsFrameIsGate] at hb
    | block colIdx kk hle' rows =>
        simp only [dfsFrameWidth] at hk
        subst hk
        rw [hhead, htail, show st z = (.block colIdx 0 hle' rows :: rest, (st z).2) from Prod.ext hs rfl]
        simp only [dfsStep, valOfList, gateListValOf, List.map_append, List.map_map,
          Function.comp_def, dfsFrameRows, valOfPair,
          Val.arr.injEq, List.cons.injEq, List.append_cancel_left_eq, and_true, true_and]
        apply List.map_congr_left
        intro r _
        rw [natOfVal_valOfNat, Option.getD_some, list_getD_valOfFinVec _ _ r.2]
        simp only [id_eq, Fin.eta, gateValOf, valOfNat])

private def dfsBlockBranchSplit {ctx : GenCtx} {ι : ctx.X → Type*} {w : ∀ z, ι z → ℕ}
    {a b : ctx.X → ℕ} {xw : ∀ z, Fin (a z) → ι z} {yw : ∀ z, Fin (b z) → ι z}
    {acc : ∀ z, ι z} {M : ∀ z, Matrix (Fin (b z)) (Fin (a z)) (ZMod 2)}
    {st : ∀ z, List (DfsFrame (a z) (b z) (ι z)) × List (Gate (ι z))}
    (hne : ∀ z, (st z).1 ≠ [])
    (hblk : ∀ z, dfsFrameIsGate ((st z).1.head (hne z)) = false)
    (hkkne : ∀ z, dfsFrameWidth ((st z).1.head (hne z)) ≠ 0)
    (gx : Gen ctx (fun z => valOfFinVec (fun j => valOfNat (w z (xw z j))) _root_.id))
    (gacc : Gen ctx (fun z => valOfNat (w z (acc z))))
    (gM : Gen ctx (fun z => valOfZMod2RectMat (M z)))
    (gRest : Gen ctx (fun z => Val.arr ((st z).1.tail.map (dfsFrameValOf (w z)))))
    (gOut : Gen ctx (fun z => Val.arr ((st z).2.map (gateValOf (w z)))))
    (gCol : Gen ctx (fun z => valOfNat (dfsFrameColIdx ((st z).1.head (hne z)))))
    (gKk : Gen ctx (fun z => valOfNat (dfsFrameWidth ((st z).1.head (hne z)))))
    (gRows : Gen ctx (fun z => Val.arr ((dfsFrameRows ((st z).1.head (hne z))).map fun r => valOfNat r.1))) :
    Gen ctx (fun z => valOfPair
      (valOfList (dfsFrameValOf (w z)) (dfsStep (xw z) (yw z) (acc z) (M z) (st z)).1)
      (gateListValOf (w z) (dfsStep (xw z) (yw z) (acc z) (M z) (st z)).2)) :=
  let spElemCtx := elemArgCtx ctx
    (fun z => (dfsFrameRows ((st z).1.head (hne z))).map fun r => valOfNat r.1) gRows.small
  let gRowIdx : Gen spElemCtx (fun u => valOfNat ((natOfVal u.v).getD 0)) :=
    congr (elemVal (hxs := gRows.small)) (fun u => by
      obtain ⟨r, _, hr⟩ := List.mem_map.mp u.hv
      rw [← hr]; simp)
  let gRowM : Gen spElemCtx (fun u =>
      Val.arr (match ((List.ofFn (_root_.id : Fin (b u.x) → Fin (b u.x))).map
          fun r => valOfFinVec (fun j => valOfZMod2 (M u.x r j)) _root_.id).getD
            ((natOfVal u.v).getD 0) (.int 0) with | .arr xs => xs | _ => [])) :=
    congr
      (getArrD (Γ := spElemCtx)
        (xs := fun u => (List.ofFn (_root_.id : Fin (b u.x) → Fin (b u.x))).map
          fun r => valOfFinVec (fun j => valOfZMod2 (M u.x r j)) _root_.id)
        (liftElem gM) gRowIdx)
      (fun u => by
        obtain ⟨r, _, hr⟩ := List.mem_map.mp u.hv
        rw [← hr]
        simp only [natOfVal_valOfNat, Option.getD_some]
        rw [list_getD_valOfFinVec _ _ r.2]
        simp only [valOfFinVec, valOfList])
  let gEntry := getArrD gRowM (liftElem gCol)
  let entryOf : ctx.X → Val → Val := fun z v =>
    (match ((List.ofFn (_root_.id : Fin (b z) → Fin (b z))).map
        fun r => valOfFinVec (fun j => valOfZMod2 (M z r j)) _root_.id).getD
          ((natOfVal v).getD 0) (.int 0) with | .arr xs => xs | _ => []).getD
      (dfsFrameColIdx ((st z).1.head (hne z))) (.int 0)
  let gRows0 := filterArr (p := fun z v => decide (entryOf z v = valOfNat 0)) gRows
    (eqVal gEntry (constNat 0))
  let gRows1 := filterArr (p := fun z v => decide (entryOf z v = valOfNat 1)) gRows
    (eqVal gEntry (constNat 1))
  let gXcol := getArrD (Γ := ctx)
    (xs := fun z => (List.ofFn (_root_.id : Fin (a z) → Fin (a z))).map
      fun j => valOfNat (w z (xw z j)))
    gx gCol
  let gCnot := arr3 (constInt 5) gXcol gacc
  let gCol1 := addNat gCol (constNat 1)
  let gKk1 := subNat gKk (constNat 1)
  let gf0 := arr4 (constInt 0) gCol1 gKk1 gRows0
  let gfg := arr2 (constInt 1) gCnot
  let gf1 := arr4 (constInt 0) gCol1 gKk1 gRows1
  congr (pair (appendArr (arr4 gf0 gfg gf1 gfg) gRest) gOut) (fun z => by
    obtain ⟨f, rest, hs⟩ := List.exists_cons_of_ne_nil (hne z)
    have hhead : (st z).1.head (hne z) = f := by simp [hs]
    have htail : (st z).1.tail = rest := by simp [hs]
    have hb : dfsFrameIsGate f = false := by rw [← hhead]; exact hblk z
    have hkne : dfsFrameWidth f ≠ 0 := by rw [← hhead]; exact hkkne z
    cases f with
    | gate _ => simp [dfsFrameIsGate] at hb
    | block colIdx kk hle' rows =>
        cases kk with
        | zero => simp [dfsFrameWidth] at hkne
        | succ kk' =>
            have hcolLt : colIdx < a z := by omega
            have hfilt0 :
                (rows.map fun r => valOfNat r.1).filter (fun rv => decide (entryOf z rv = valOfNat 0)) =
                (rows.filter fun r => !decide (M z r ⟨colIdx, hcolLt⟩ = 1)).map
                  (fun r => Val.int r.1) := by
              rw [List.filter_map]
              apply congrArg (List.map fun r : Fin (b z) => Val.int r.1)
              apply List.filter_congr
              intro r _
              simp only [Function.comp_apply, entryOf, hhead, dfsFrameColIdx, natOfVal_valOfNat,
                Option.getD_some, list_getD_valOfFinVec _ _ r.2, valOfFinVec, valOfList,
                list_getD_valOfFinVec _ _ hcolLt, id_eq, Fin.eta, valOfZMod2, valOfNat_inj.eq_iff]
              have hzv0 : (0 : ZMod 2).val = 0 := rfl
              have hzv1 : (1 : ZMod 2).val = 1 := rfl
              rcases zmod2_cases (M z r ⟨colIdx, hcolLt⟩) with h0 | h1
              · simp [h0, hzv0]
              · simp [h1, hzv1]
            have hfilt1 :
                (rows.map fun r => valOfNat r.1).filter (fun rv => decide (entryOf z rv = valOfNat 1)) =
                (rows.filter fun r => decide (M z r ⟨colIdx, hcolLt⟩ = 1)).map
                  (fun r => Val.int r.1) := by
              rw [List.filter_map]
              apply congrArg (List.map fun r : Fin (b z) => Val.int r.1)
              apply List.filter_congr
              intro r _
              simp only [Function.comp_apply, entryOf, hhead, dfsFrameColIdx, natOfVal_valOfNat,
                Option.getD_some, list_getD_valOfFinVec _ _ r.2, valOfFinVec, valOfList,
                list_getD_valOfFinVec _ _ hcolLt, id_eq, Fin.eta, valOfZMod2, valOfNat_inj.eq_iff]
              have hzv0 : (0 : ZMod 2).val = 0 := rfl
              have hzv1 : (1 : ZMod 2).val = 1 := rfl
              rcases zmod2_cases (M z r ⟨colIdx, hcolLt⟩) with h0 | h1
              · simp [h0, hzv0]
              · simp [h1, hzv1]
            rw [hhead, htail, show st z = (.block colIdx (kk' + 1) hle' rows :: rest, (st z).2) from Prod.ext hs rfl]
            simp only [dfsStep, valOfList, gateListValOf, List.map_append,
              List.map_cons, List.map_nil, dfsFrameColIdx, dfsFrameWidth,
              dfsFrameRows, Nat.add_sub_cancel, list_getD_valOfFinVec _ _ hcolLt, id_eq]
            rw [hfilt0, hfilt1]
            rfl)

/-- Emit one DFS block `DfsFrame.emit x y acc M (.block colOff k hle (List.finRange b))`
via a fixed-count `Gen.scan` of `4 * 2 ^ k - 3` stack steps. -/
def emitDfsBlock {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    {a b colOff k : Γ.X → ℕ}
    (hle : ∀ x, colOff x + k x ≤ a x)
    (hPowK : Small Γ (fun x => 2 ^ k x))
    {xw : ∀ x, Fin (a x) → ι x} {yw : ∀ x, Fin (b x) → ι x} {acc : ∀ x, ι x}
    {M : ∀ x, Matrix (Fin (b x)) (Fin (a x)) (ZMod 2)}
    (gb : Gen Γ (fun x => valOfNat (b x)))
    (gx : Gen Γ (fun x => valOfFinVec (fun j => valOfNat (w x (xw x j))) _root_.id))
    (gy : Gen Γ (fun x => valOfFinVec (fun r => valOfNat (w x (yw x r))) _root_.id))
    (gacc : Gen Γ (fun x => valOfNat (w x (acc x))))
    (gM : Gen Γ (fun x => valOfZMod2RectMat (M x)))
    (gColOff : Gen Γ (fun x => valOfNat (colOff x)))
    (gk : Gen Γ (fun x => valOfNat (k x))) :
    Gen Γ (fun x => gateListValOf (w x)
      (DfsFrame.emit (xw x) (yw x) (acc x) (M x) (.block (colOff x) (k x) (hle x) (List.finRange (b x))))) :=
  have hbSmall : Small Γ b := Small.mono (Small.length_of_arr gy.small) (fun x => by simp)
  have hkSmall : Small Γ k := Small.mono hPowK (fun x => le_of_lt Nat.lt_two_pow_self)
  let initSt : ∀ x, List (DfsFrame (a x) (b x) (ι x)) × List (Gate (ι x)) := fun x =>
    ([.block (colOff x) (k x) (hle x) (List.finRange (b x))], [])
  let stAt : ∀ x, ℕ → List (DfsFrame (a x) (b x) (ι x)) × List (Gate (ι x)) := fun x t =>
    (dfsStep (xw x) (yw x) (acc x) (M x))^[t] (initSt x)
  let steps : Γ.X → ℕ := fun x => 4 * 2 ^ k x - 3
  have hStepsSmall : Small Γ steps :=
    Small.mono (Small.of_le_mul 4 hPowK (fun _ => le_rfl)) (fun x => Nat.sub_le _ _)
  let s : Γ.X → ℕ → Val := fun x t =>
    valOfPair (valOfList (dfsFrameValOf (w x)) (stAt x t).1) (gateListValOf (w x) (stAt x t).2)
  have hStateSmall : ∃ d, ∀ x t, t ≤ steps x → (s x t).bitLen ≤ polyBd d (Γ.size x) :=
    dfsBlock_stateSmall hle hPowK gx.small gy.small gacc.small
  let gSteps : Gen Γ (fun x => valOfNat (steps x)) :=
    subNat (mulNat (constNat 4) (congr (shiftLNat (constNat 1) gk hkSmall) (fun x => by simp)))
      (constNat 3)
  let initRows : Gen Γ (fun x => valOfList (fun r : Fin (b x) => Val.int r.1) (List.finRange (b x))) :=
    congr (tabulate b (fun _ r => valOfNat r.1) gb hbSmall finIdx) (fun x => by
      simp only [valOfFinVec, valOfList, List.ofFn_eq_map, List.map_map,
        Function.comp_def, valOfNat, id_eq])
  let gInit : Gen Γ (fun x => s x 0) :=
    congr (pair (arr1 (arr4 (constInt 0) gColOff gk initRows)) emptyArr) (fun x => by
      simp [s, stAt, initSt, dfsFrameValOf, valOfList, gateListValOf, valOfInt, valOfNat])
  let ctx := scanStepCtx Γ steps s hStepsSmall hStateSmall
  let gStack : Gen ctx (fun z => Val.arr ((stAt z.x z.i).1.map (dfsFrameValOf (w z.x)))) :=
    fst (Γ := ctx) scanState
  let gOut : Gen ctx (fun z => Val.arr ((stAt z.x z.i).2.map (gateValOf (w z.x)))) :=
    snd (Γ := ctx) scanState
  have hStackNe : ∀ z : ctx.X, (stAt z.x z.i).1 ≠ [] := fun z => by
    have hpops0 : ((initSt z.x).1.map DfsFrame.pops).sum = steps z.x := by
      simp [initSt, DfsFrame.pops, steps]
    have hp := dfsStep_iter_pops (xw z.x) (yw z.x) (acc z.x) (M z.x) z.i (initSt z.x)
      (by rw [hpops0]; exact le_of_lt z.hi)
    intro hnil
    dsimp only [stAt] at hnil
    rw [hnil] at hp
    have := z.hi
    simp only [List.map_nil, List.sum_nil, zero_add] at hp
    omega
  let topF : ∀ z : ctx.X, DfsFrame (a z.x) (b z.x) (ι z.x) := fun z => (stAt z.x z.i).1.head (hStackNe z)
  let gTop : Gen ctx (fun z => dfsFrameValOf (w z.x) (topF z)) :=
    congr (getArrD gStack (constNat 0)) (fun z => by
      cases hs : (stAt z.x z.i).1 with
      | nil => exact absurd hs (hStackNe z)
      | cons f rest => simp [topF, hs])
  let gTopArr : Gen ctx (fun z => Val.arr (match dfsFrameValOf (w z.x) (topF z) with | .arr xs => xs | _ => [])) :=
    congr gTop (fun z => by cases topF z <;> rfl)
  let gRestLen : Gen ctx (fun z => valOfNat (((stAt z.x z.i).1.map (dfsFrameValOf (w z.x))).length - 1)) :=
    subNat (lenArr gStack) (constNat 1)
  have hRestLenSmall : Small ctx (fun z => ((stAt z.x z.i).1.map (dfsFrameValOf (w z.x))).length - 1) :=
    Small.mono (Small.length_of_arr gStack.small) (fun _ => Nat.sub_le _ _)
  let gRest : Gen ctx (fun z => Val.arr ((stAt z.x z.i).1.tail.map (dfsFrameValOf (w z.x)))) :=
    congr
      (tabulate (Γ := ctx) (fun z => ((stAt z.x z.i).1.map (dfsFrameValOf (w z.x))).length - 1)
        (fun z j => ((stAt z.x z.i).1.map (dfsFrameValOf (w z.x))).getD (j.1 + 1) (.int 0))
        gRestLen hRestLenSmall
        (getArrD (liftFin gStack) (addNat finIdx (constNat 1))))
      (fun z => by
        simp only [valOfFinVec, valOfList, List.map_id]
        congr 1
        cases hs : (stAt z.x z.i).1 with
        | nil => exact absurd hs (hStackNe z)
        | cons f rest =>
            apply List.ext_getElem
            · simp
            · intro j hj₁ hj₂
              simp [List.getD_eq_getElem?_getD])
  let gIsGate : Gen ctx (fun z => valOfBool (dfsFrameIsGate (topF z))) :=
    congr (eqVal (getArrD gTopArr (constNat 0)) (constInt 1)) (fun z => by
      cases topF z <;> simp [dfsFrameValOf, dfsFrameIsGate, valOfInt])
  let gateCtx := subCtx ctx (fun z => dfsFrameIsGate (topF z) = true)
  let nextVal : ctx.X → Val := fun z =>
    valOfPair
      (valOfList (dfsFrameValOf (w z.x)) (dfsStep (xw z.x) (yw z.x) (acc z.x) (M z.x) (stAt z.x z.i)).1)
      (gateListValOf (w z.x) (dfsStep (xw z.x) (yw z.x) (acc z.x) (M z.x) (stAt z.x z.i)).2)
  let branchGate : Gen gateCtx (fun z => nextVal z.1) :=
    dfsBlockBranchGate (ctx := gateCtx)
      (xw := fun z => xw z.1.x) (yw := fun z => yw z.1.x)
      (acc := fun z => acc z.1.x) (M := fun z => M z.1.x)
      (st := fun z => stAt z.1.x z.1.i)
      (fun z => hStackNe z.1) (fun z => z.2)
      (liftSub gRest) (liftSub gOut) (liftSub gTopArr)
  let blkCtx := subCtx ctx (fun z => dfsFrameIsGate (topF z) = false)
  let gCol : Gen blkCtx (fun z => valOfNat (dfsFrameColIdx (topF z.1))) :=
    congr (getArrD (liftSub gTopArr) (constNat 1)) (fun z => by
      have hblk : dfsFrameIsGate (topF z.1) = false := z.2
      cases hf : topF z.1 with
      | gate _ => simp [hf, dfsFrameIsGate] at hblk
      | block colIdx kk hle' rows => simp [dfsFrameValOf, dfsFrameColIdx, valOfNat])
  let gKk : Gen blkCtx (fun z => valOfNat (dfsFrameWidth (topF z.1))) :=
    congr (getArrD (liftSub gTopArr) (constNat 2)) (fun z => by
      have hblk : dfsFrameIsGate (topF z.1) = false := z.2
      cases hf : topF z.1 with
      | gate _ => simp [hf, dfsFrameIsGate] at hblk
      | block colIdx kk hle' rows => simp [dfsFrameValOf, dfsFrameWidth, valOfNat])
  let gRows : Gen blkCtx (fun z => Val.arr ((dfsFrameRows (topF z.1)).map fun r => valOfNat r.1)) :=
    congr (getArrD (liftSub gTopArr) (constNat 3)) (fun z => by
      have hblk : dfsFrameIsGate (topF z.1) = false := z.2
      cases hf : topF z.1 with
      | gate _ => simp [hf, dfsFrameIsGate] at hblk
      | block colIdx kk hle' rows => simp [dfsFrameValOf, dfsFrameRows, valOfList, valOfNat])
  let gIsLeaf : Gen blkCtx (fun z => valOfBool (decide (dfsFrameWidth (topF z.1) = 0))) :=
    congr (eqVal gKk (constNat 0)) (fun z => by
      congr 1; simp [valOfNat_inj.eq_iff])
  let leafCtx := subCtx blkCtx (fun z => decide (dfsFrameWidth (topF z.1) = 0) = true)
  let branchLeaf : Gen leafCtx (fun z => nextVal z.1.1) :=
    dfsBlockBranchLeaf (ctx := leafCtx)
      (xw := fun z => xw z.1.1.x) (yw := fun z => yw z.1.1.x)
      (acc := fun z => acc z.1.1.x) (M := fun z => M z.1.1.x)
      (st := fun z => stAt z.1.1.x z.1.1.i)
      (fun z => hStackNe z.1.1) (fun z => z.1.2) (fun z => of_decide_eq_true z.2)
      (liftSub (liftSub (liftScan gy))) (liftSub (liftSub (liftScan gacc)))
      (liftSub (liftSub gRest)) (liftSub (liftSub gOut))
      (liftSub (P := fun z : blkCtx.X => decide (dfsFrameWidth (topF z.1) = 0) = true) gRows)
  let splitCtx := subCtx blkCtx (fun z => decide (dfsFrameWidth (topF z.1) = 0) = false)
  let branchSplit : Gen splitCtx (fun z => nextVal z.1.1) :=
    dfsBlockBranchSplit (ctx := splitCtx)
      (xw := fun z => xw z.1.1.x) (yw := fun z => yw z.1.1.x)
      (acc := fun z => acc z.1.1.x) (M := fun z => M z.1.1.x)
      (st := fun z => stAt z.1.1.x z.1.1.i)
      (fun z => hStackNe z.1.1) (fun z => z.1.2) (fun z => of_decide_eq_false z.2)
      (liftSub (liftSub (liftScan gx))) (liftSub (liftSub (liftScan gacc))) (liftSub (liftSub (liftScan gM)))
      (liftSub (liftSub gRest)) (liftSub (liftSub gOut))
      (liftSub (P := fun z : blkCtx.X => decide (dfsFrameWidth (topF z.1) = 0) = false) gCol)
      (liftSub (P := fun z : blkCtx.X => decide (dfsFrameWidth (topF z.1) = 0) = false) gKk)
      (liftSub (P := fun z : blkCtx.X => decide (dfsFrameWidth (topF z.1) = 0) = false) gRows)
  let branchBlk : Gen blkCtx (fun z => nextVal z.1) := iteDep gIsLeaf branchLeaf branchSplit
  let step : Gen ctx (fun z => s z.x (z.i + 1)) :=
    congr (iteDep gIsGate branchGate branchBlk) (fun z => by
      simp only [nextVal, s, stAt, Function.iterate_succ_apply'])
  congr (snd (scan steps s gSteps hStepsSmall gInit hStateSmall step)) (fun x => by
    have hpops0 : ((initSt x).1.map DfsFrame.pops).sum = steps x := by
      simp [initSt, DfsFrame.pops, steps]
    have hpopsEnd := dfsStep_iter_pops (xw x) (yw x) (acc x) (M x) (steps x) (initSt x) (by omega)
    have hnil : (stAt x (steps x)).1 = [] := by
      cases hst : (stAt x (steps x)).1 with
      | nil => rfl
      | cons f rest =>
          dsimp only [stAt] at hst
          rw [hst, List.map_cons, List.sum_cons] at hpopsEnd
          have := f.pops_pos
          omega
    have hinv := dfsStep_iter_inv (xw x) (yw x) (acc x) (M x) (steps x) (initSt x)
    dsimp only [stAt] at hnil ⊢
    rw [hnil, List.flatMap_nil, List.append_nil] at hinv
    simp only [initSt, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hinv
    rw [hinv])

private lemma list_finRange_flatMap_congr_len {α : Type*} {n m : ℕ} (h : n = m)
    (f : Fin n → List α) (g : Fin m → List α)
    (hfg : ∀ (i : Fin n) (j : Fin m), i.1 = j.1 → f i = g j) :
    (List.finRange n).flatMap f = (List.finRange m).flatMap g := by
  subst h
  exact List.flatMap_congr fun i _ => hfg i i rfl

private lemma dfsFrame_block_congr {a b : ℕ} {ι : Type*}
    {c₁ c₂ k₁ k₂ : ℕ} {h₁ : c₁ + k₁ ≤ a} {h₂ : c₂ + k₂ ≤ a} {rs : List (Fin b)}
    (hc : c₁ = c₂) (hk : k₁ = k₂) :
    (DfsFrame.block c₁ k₁ h₁ rs : DfsFrame a b ι) = DfsFrame.block c₂ k₂ h₂ rs := by
  subst hc; subst hk; rfl

private lemma dfsBlocksFrom_eq_nil_of_eq {ι : Type*} (s : ℕ) (hs : 1 ≤ s) {a b : ℕ}
    (y : Fin b → ι) (acc : ι) (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2))
    {colOff : ℕ} (hoff : colOff ≤ a) (heq : colOff = a) :
    dfsBlocksFrom s hs y acc x M colOff hoff = [] := by
  subst heq
  exact dfsBlocksFrom_eq_nil s hs y acc x M

private lemma dfsBlocksFrom_eq_flatMap_blocks_aux {ι : Type*} (s : ℕ) (hs : 1 ≤ s) {a b : ℕ}
    (y : Fin b → ι) (acc : ι) (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2)) :
    ∀ (rem colOff : ℕ) (hoff : colOff ≤ a), a - colOff = rem →
      dfsBlocksFrom s hs y acc x M colOff hoff =
        (List.finRange ((a - colOff + s - 1) / s)).flatMap fun bi =>
          DfsFrame.emit x y acc M
            (.block (colOff + bi.1 * s) (min s (a - (colOff + bi.1 * s))) (by
              have hbi : bi.1 < (a - colOff + s - 1) / s := bi.2
              have hlt : bi.1 * s < a - colOff := by
                by_contra h
                have : a - colOff ≤ bi.1 * s := Nat.le_of_not_lt h
                have hdiv : (a - colOff + s - 1) / s ≤ bi.1 := by
                  rw [Nat.div_le_iff_le_mul_add_pred (by omega), Nat.mul_comm]
                  omega
                omega
              omega) (List.finRange b)) := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
      intro colOff hoff hn
      rcases eq_or_lt_of_le hoff with heq | hlt
      · have h0 : (a - colOff + s - 1) / s = 0 := by
          rw [heq, Nat.sub_self, zero_add]; exact Nat.div_eq_of_lt (by omega)
        rw [dfsBlocksFrom_eq_nil_of_eq s hs y acc x M hoff heq]
        symm
        rw [list_finRange_flatMap_congr_len h0 _ (fun i => Fin.elim0 i) (fun _ j _ => Fin.elim0 j)]
        rfl
      · have hstep := dfsBlocksFrom_step s hs y acc x M colOff hlt
        rw [hstep]
        set k := min s (a - colOff)
        have hpos : 1 ≤ (a - colOff + s - 1) / s := by
          rw [Nat.le_div_iff_mul_le (by omega)]; omega
        by_cases hle : a - colOff ≤ s
        · have hk : k = a - colOff := min_eq_right hle
          have hq : (a - colOff + s - 1) / s = 1 := by
            apply le_antisymm
            · rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
            · exact hpos
          have hend : colOff + k = a := by omega
          have hnil : dfsBlocksFrom s hs y acc x M (colOff + k) (by omega) = [] :=
            dfsBlocksFrom_eq_nil_of_eq s hs y acc x M (by omega) hend
          rw [hnil, List.append_nil]
          symm
          rw [list_finRange_flatMap_congr_len hq _
            (fun _ : Fin 1 => DfsFrame.emit x y acc M (.block colOff k (by omega) (List.finRange b)))
            (fun i j hij => by
              have hi0 : i.1 = 0 := by omega
              simp only [hi0, zero_mul, add_zero, k])]
          simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.flatMap_cons,
            List.flatMap_nil, List.append_nil]
          rfl
        · have hk : k = s := min_eq_left (by omega)
          have hq : (a - colOff + s - 1) / s = (a - (colOff + k) + s - 1) / s + 1 := by
            have h1 : a - colOff + s - 1 = (a - (colOff + k) + s - 1) + s := by omega
            rw [h1, Nat.add_div_right _ (by omega)]
          have hrec := ih (a - (colOff + k)) (by omega) (colOff + k) (by omega) rfl
          rw [hrec]
          symm
          rw [list_finRange_flatMap_congr_len hq _
            (fun j : Fin ((a - (colOff + k) + s - 1) / s + 1) =>
              DfsFrame.emit x y acc M
                (.block (colOff + j.1 * s) (min s (a - (colOff + j.1 * s))) (by
                  have hj : j.1 < (a - colOff + s - 1) / s := by omega
                  have hlt' : j.1 * s < a - colOff := by
                    by_contra h
                    have hge : a - colOff ≤ j.1 * s := Nat.le_of_not_lt h
                    have hdiv : (a - colOff + s - 1) / s ≤ j.1 := by
                      rw [Nat.div_le_iff_le_mul_add_pred (by omega), Nat.mul_comm]
                      omega
                    omega
                  omega) (List.finRange b)))
            (fun i j hij => by
              simp only [hij])]
          rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
          congr 1
          · simp only [Fin.val_zero, zero_mul, add_zero, k]
          · apply List.flatMap_congr
            intro bi _
            have hmul : colOff + (bi.1 + 1) * s = colOff + k + bi.1 * s := by
              have h1 : colOff + (bi.1 + 1) * s = colOff + s + bi.1 * s := by ring
              omega
            simp only [Fin.val_succ]
            apply congrArg (DfsFrame.emit x y acc M)
            exact dfsFrame_block_congr hmul (by rw [hmul])

private lemma dfsBlocksFrom_eq_flatMap_blocks {ι : Type*} (s : ℕ) (hs : 1 ≤ s) {a b : ℕ}
    (y : Fin b → ι) (acc : ι) (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2))
    (colOff : ℕ) (hoff : colOff ≤ a) :
    dfsBlocksFrom s hs y acc x M colOff hoff =
      (List.finRange ((a - colOff + s - 1) / s)).flatMap fun bi =>
        DfsFrame.emit x y acc M
          (.block (colOff + bi.1 * s) (min s (a - (colOff + bi.1 * s))) (by
            have hbi : bi.1 < (a - colOff + s - 1) / s := bi.2
            have hlt : bi.1 * s < a - colOff := by
              by_contra h
              have : a - colOff ≤ bi.1 * s := Nat.le_of_not_lt h
              have hdiv : (a - colOff + s - 1) / s ≤ bi.1 := by
                rw [Nat.div_le_iff_le_mul_add_pred (by omega), Nat.mul_comm]
                omega
              omega
            omega) (List.finRange b)) :=
  dfsBlocksFrom_eq_flatMap_blocks_aux s hs y acc x M (a - colOff) colOff hoff rfl

private lemma dfsBlocks_eq_flatMap_blocks {ι : Type*} (s : ℕ) (hs : 1 ≤ s) {a b : ℕ}
    (y : Fin b → ι) (acc : ι) (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2)) :
    Prop21.dfsBlocks s hs y acc x M =
      (List.finRange ((a + s - 1) / s)).flatMap fun bi =>
        DfsFrame.emit x y acc M
          (.block (bi.1 * s) (min s (a - bi.1 * s)) (by
            have hbi : bi.1 < (a + s - 1) / s := bi.2
            have hlt : bi.1 * s < a := by
              by_contra h
              have : a ≤ bi.1 * s := Nat.le_of_not_lt h
              have hdiv : (a + s - 1) / s ≤ bi.1 := by
                rw [Nat.div_le_iff_le_mul_add_pred (by omega), Nat.mul_comm]
                omega
              omega
            omega) (List.finRange b)) := by
  have h := dfsBlocksFrom_eq_flatMap_blocks s hs y acc x M 0 (Nat.zero_le a)
  rw [dfsBlocksFrom_zero] at h
  simpa only [Nat.sub_zero, zero_add] using h

/-- General `Prop21.dfsLinMap` emitter for arbitrary dimensions `a, b`, wire arrays `x, y`,
ancilla `acc`, and rectangular binary matrix `M : Matrix (Fin b) (Fin a) (ZMod 2)`. -/
def emitDfsLinMap {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    {a b : Γ.X → ℕ}
    {xw : ∀ x, Fin (a x) → ι x} {yw : ∀ x, Fin (b x) → ι x} {acc : ∀ x, ι x}
    {M : ∀ x, Matrix (Fin (b x)) (Fin (a x)) (ZMod 2)}
    (ga : Gen Γ (fun x => valOfNat (a x)))
    (gb : Gen Γ (fun x => valOfNat (b x)))
    (gx : Gen Γ (fun x => valOfFinVec (fun j => valOfNat (w x (xw x j))) _root_.id))
    (gy : Gen Γ (fun x => valOfFinVec (fun r => valOfNat (w x (yw x r))) _root_.id))
    (gacc : Gen Γ (fun x => valOfNat (w x (acc x))))
    (gM : Gen Γ (fun x => valOfZMod2RectMat (M x))) :
    Gen Γ (fun x => gateListValOf (w x) (Prop21.dfsLinMap (xw x) (yw x) (acc x) (M x))) :=
  let gZero : Gen Γ (fun x => valOfBool (decide (a x = 0) || decide (b x = 0))) :=
    boolOr (congr (eqVal ga (constNat 0)) (fun _ => by congr 1; simp [valOfNat_inj.eq_iff]))
      (congr (eqVal gb (constNat 0)) (fun _ => by congr 1; simp [valOfNat_inj.eq_iff]))
  let zCtx := subCtx Γ (fun x => (decide (a x = 0) || decide (b x = 0)) = true)
  let nzCtx := subCtx Γ (fun x => (decide (a x = 0) || decide (b x = 0)) = false)
  let branchZero : Gen zCtx (fun x => gateListValOf (w x.1) (Prop21.dfsLinMap (xw x.1) (yw x.1) (acc x.1) (M x.1))) :=
    congr emptyArr (fun x => by
      have hz : a x.1 = 0 ∨ b x.1 = 0 := by
        have h := x.2
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        exact h
      simp [Prop21.dfsLinMap, hz, gateListValOf, valOfList])
  let ga' := liftSub (P := fun x => (decide (a x = 0) || decide (b x = 0)) = false) ga
  let gb' := liftSub (P := fun x => (decide (a x = 0) || decide (b x = 0)) = false) gb
  let gx' := liftSub (P := fun x => (decide (a x = 0) || decide (b x = 0)) = false) gx
  let gy' := liftSub (P := fun x => (decide (a x = 0) || decide (b x = 0)) = false) gy
  let gacc' := liftSub (P := fun x => (decide (a x = 0) || decide (b x = 0)) = false) gacc
  let gM' := liftSub (P := fun x => (decide (a x = 0) || decide (b x = 0)) = false) gM
  let sBlk : nzCtx.X → ℕ := fun x => max 1 (Nat.log 2 (b x.1))
  let gLog : Gen nzCtx (fun x => valOfNat (Nat.log 2 (b x.1))) := log2 gb'
  let gLogZero : Gen nzCtx (fun x => valOfBool (decide (Nat.log 2 (b x.1) = 0))) :=
    congr (eqVal gLog (constNat 0)) (fun _ => by simp [valOfNat_inj.eq_iff])
  let gS : Gen nzCtx (fun x => valOfNat (sBlk x)) :=
    congr (ite gLogZero (constNat 1) gLog) (fun x => by
      dsimp only [sBlk]
      by_cases h0 : Nat.log 2 (b x.1) = 0
      · simp [h0]
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
        congr 1; omega)
  let nBlk : nzCtx.X → ℕ := fun x => (a x.1 + sBlk x - 1) / sBlk x
  have haSmall' : Small nzCtx (fun x => a x.1) :=
    Small.mono (Small.length_of_arr gx'.small) (fun x => by simp)
  have hbSmall' : Small nzCtx (fun x => b x.1) :=
    Small.mono (Small.length_of_arr gy'.small) (fun x => by simp)
  have hnBlkSmall : Small nzCtx nBlk :=
    Small.mono haSmall' (fun x => by
      have hs1 : 1 ≤ sBlk x := le_max_left 1 _
      dsimp only [nBlk]
      rw [Nat.div_le_iff_le_mul_add_pred (by omega), Nat.mul_comm]
      have : a x.1 ≤ a x.1 * sBlk x := Nat.le_mul_of_pos_right _ (by omega)
      omega)
  let gNBlk : Gen nzCtx (fun x => valOfNat (nBlk x)) :=
    divNat (subNat (addNat ga' gS) (constNat 1)) gS
  let blkArgCtx := finArgCtx nzCtx nBlk hnBlkSmall
  let colOff : blkArgCtx.X → ℕ := fun z => z.i * sBlk z.x
  let kW : blkArgCtx.X → ℕ := fun z => min (sBlk z.x) (a z.x.1 - colOff z)
  have hleBlk : ∀ z : blkArgCtx.X, colOff z + kW z ≤ a z.x.1 := fun z => by
    have hs1 : 1 ≤ sBlk z.x := le_max_left 1 _
    have hbi : z.i < (a z.x.1 + sBlk z.x - 1) / sBlk z.x := z.hi
    have hlt : z.i * sBlk z.x < a z.x.1 := by
      by_contra h
      have hge : a z.x.1 ≤ z.i * sBlk z.x := Nat.le_of_not_lt h
      have hdiv : (a z.x.1 + sBlk z.x - 1) / sBlk z.x ≤ z.i := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega), Nat.mul_comm]
        omega
      omega
    dsimp only [colOff, kW]; omega
  have hPowKSmall : Small blkArgCtx (fun z => 2 ^ kW z) := by
    rcases hbSmall' with ⟨kb, hkb⟩
    refine Small.mono (Small.of_le_mul 2 ⟨kb, fun z => hkb z.x⟩ (fun _ => le_rfl)) fun z => ?_
    have hb1 : 1 ≤ b z.x.1 := by
      have h := z.x.2
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      omega
    have hkLe : kW z ≤ sBlk z.x := min_le_left _ _
    exact le_trans (Nat.pow_le_pow_right (by decide) hkLe) (two_pow_max_log_le' hb1)
  let gColOff : Gen blkArgCtx (fun z => valOfNat (colOff z)) := mulNat finIdx (liftFin gS)
  let gRem : Gen blkArgCtx (fun z => valOfNat (a z.x.1 - colOff z)) := subNat (liftFin ga') gColOff
  let gKW : Gen blkArgCtx (fun z => valOfNat (kW z)) :=
    congr (ite (leNat (liftFin gS) gRem) (liftFin gS) gRem) (fun z => by
      dsimp only [kW]
      by_cases h : sBlk z.x ≤ a z.x.1 - colOff z
      · rw [if_pos (by simpa using h)]; congr 1; omega
      · rw [if_neg (by simpa using h)]; congr 1; omega)
  let gBlock := emitDfsBlock hleBlk hPowKSmall
    (liftFin gb') (liftFin gx') (liftFin gy') (liftFin gacc') (liftFin gM') gColOff gKW
  let branchNonZero : Gen nzCtx (fun x => gateListValOf (w x.1)
      (Prop21.dfsLinMap (xw x.1) (yw x.1) (acc x.1) (M x.1))) :=
    congr
      (flatMapArr (Γ := nzCtx) nBlk
        (fun x bi => (DfsFrame.emit (xw x.1) (yw x.1) (acc x.1) (M x.1)
          (.block (bi.1 * sBlk x) (min (sBlk x) (a x.1 - bi.1 * sBlk x))
            (hleBlk ⟨x, bi.1, bi.2⟩) (List.finRange (b x.1)))).map (gateValOf (w x.1)))
        gNBlk hnBlkSmall gBlock)
      (fun x => by
        have hnz : ¬ (a x.1 = 0 ∨ b x.1 = 0) := by
          have h := x.2
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
          rintro (h1 | h2)
          · exact h.1 h1
          · exact h.2 h2
        dsimp only [gateListValOf, valOfList, Prop21.dfsLinMap, nBlk]
        rw [if_neg hnz, dfsBlocks_eq_flatMap_blocks (sBlk x) (le_max_left 1 _), List.map_flatMap])
  iteDep gZero branchZero branchNonZero

/-- Transpose a rectangular `a × b` binary matrix over `ZMod 2`. -/
def transposeZMod2Mat {Γ : GenCtx} {a b : Γ.X → ℕ}
    {F : ∀ x, Matrix (Fin (a x)) (Fin (b x)) (ZMod 2)}
    (ga : Gen Γ (fun x => valOfNat (a x)))
    (gb : Gen Γ (fun x => valOfNat (b x)))
    (hbSmall : Small Γ b)
    (gF : Gen Γ (fun x => valOfZMod2RectMat (F x))) :
    Gen Γ (fun x => valOfZMod2RectMat (F x)ᵀ) :=
  have haSmall : Small Γ a := Small.mono (Small.length_of_arr gF.small) (fun x => by simp)
  let rowCtx := finArgCtx Γ b hbSmall
  have haSmall' : Small rowCtx (fun z => a z.x) := by
    rcases haSmall with ⟨k, hk⟩
    exact ⟨k, fun z => hk z.x⟩
  let gRow : Gen rowCtx (fun z =>
      valOfFinVec (fun i : Fin (a z.x) => valOfZMod2 (F z.x i ⟨z.i, z.hi⟩)) _root_.id) :=
    let cellCtx := finArgCtx rowCtx (fun z => a z.x) haSmall'
    let gRowArr : Gen cellCtx (fun u =>
        valOfFinVec (fun j : Fin (b u.x.x) => valOfZMod2 (F u.x.x ⟨u.i, u.hi⟩ j)) _root_.id) :=
      getFinVec (liftFin (liftFin gF)) finIdx (fun u => u.hi)
    let gEntry : Gen cellCtx (fun u => valOfZMod2 (F u.x.x ⟨u.i, u.hi⟩ ⟨u.x.i, u.x.hi⟩)) :=
      getFinVec gRowArr (liftFin finIdx) (fun u => u.x.hi)
    congr (tabulate (Γ := rowCtx) (fun z => a z.x) (fun z i => valOfZMod2 (F z.x i ⟨z.i, z.hi⟩))
      (liftFin ga) haSmall' gEntry) (fun z => by
      simp [valOfFinVec, valOfList])
  congr (tabulate b (fun x j => valOfFinVec (fun i => valOfZMod2 (F x i j)) _root_.id)
    gb hbSmall gRow) (fun x => by
    simp [valOfZMod2RectMat, valOfFinVec, valOfList, Matrix.transpose_apply])

/-- General `Prop21.dfsPhase` emitter (`H_v ++ dfsLinMap u v acc Fᵀ ++ H_v`, or `[]` when
`a = 0 ∨ b = 0`). -/
def emitDfsPhase {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    {a b : Γ.X → ℕ}
    {u : ∀ x, Fin (a x) → ι x} {v : ∀ x, Fin (b x) → ι x} {acc : ∀ x, ι x}
    {F : ∀ x, Matrix (Fin (a x)) (Fin (b x)) (ZMod 2)}
    (ga : Gen Γ (fun x => valOfNat (a x)))
    (gb : Gen Γ (fun x => valOfNat (b x)))
    (gu : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (u x i))) _root_.id))
    (gv : Gen Γ (fun x => valOfFinVec (fun j => valOfNat (w x (v x j))) _root_.id))
    (gacc : Gen Γ (fun x => valOfNat (w x (acc x))))
    (gF : Gen Γ (fun x => valOfZMod2RectMat (F x))) :
    Gen Γ (fun x => gateListValOf (w x) (Prop21.dfsPhase (u x) (v x) (acc x) (F x))) :=
  have hbSmall : Small Γ b := Small.mono (Small.length_of_arr gv.small) (fun x => by simp)
  let gZero : Gen Γ (fun x => valOfBool (decide (a x = 0) || decide (b x = 0))) :=
    boolOr (congr (eqVal ga (constNat 0)) (fun _ => by congr 1; simp [valOfNat_inj.eq_iff]))
      (congr (eqVal gb (constNat 0)) (fun _ => by congr 1; simp [valOfNat_inj.eq_iff]))
  let gHv := hReg gv
  let gLin := emitDfsLinMap ga gb gu gv gacc (transposeZMod2Mat ga gb hbSmall gF)
  let gBody := appendArr (appendArr gHv gLin) gHv
  congr (ite gZero emptyArr gBody) (fun x => by
    unfold Prop21.dfsPhase
    by_cases h0 : a x = 0 ∨ b x = 0
    · have ht : (decide (a x = 0) || decide (b x = 0)) = true := by
        simp [Bool.or_eq_true, h0]
      simp [h0, ht, gateListValOf, valOfList]
    · have hf : (decide (a x = 0) || decide (b x = 0)) = false := by
        rw [not_or] at h0; simp [h0]
      simp [h0, hf, gateListValOf, valOfList])

/-- General `Prop21.ctrlXor` emitter (`2 ^ Lc * K` Toffoli gates). -/
def emitCtrlXor {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    {Lc K : Γ.X → ℕ}
    {ec : ∀ x, Bits (Fin (Lc x)) → ι x}
    {W : ∀ x, Bits (Fin (Lc x)) × Fin (K x) → ι x}
    {dst : ∀ x, Fin (K x) → ι x}
    (gLc : Gen Γ (fun x => valOfNat (Lc x)))
    (gK : Gen Γ (fun x => valOfNat (K x)))
    (gec : Gen Γ (fun x => valOfFinVec (fun idx =>
      valOfNat (w x (ec x (Prop21.bitsEquivFin (Lc x) idx)))) _root_.id))
    (gW : Gen Γ (fun x => valOfFinVec (fun idx =>
      valOfNat (w x (W x (Prop21.eOut (Lc x) (K x) idx)))) _root_.id))
    (gdst : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x (dst x k))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (Prop21.ctrlXor (ec x) (W x) (dst x))) :=
  have hPowLc : Small Γ (fun x => 2 ^ Lc x) :=
    Small.mono (Small.length_of_arr gec.small) (fun x => by simp)
  have hLcSmall : Small Γ Lc := Small.mono hPowLc (fun x => le_of_lt Nat.lt_two_pow_self)
  have hKSmall : Small Γ K := Small.mono (Small.length_of_arr gdst.small) (fun x => by simp)
  let gPowLc : Gen Γ (fun x => valOfNat (2 ^ Lc x)) :=
    congr (shiftLNat (constNat 1) gLc hLcSmall) (fun x => by simp)
  let colCtx := finArgCtx Γ (fun x => 2 ^ Lc x) hPowLc
  have hKSmall' : Small colCtx (fun z => K z.x) := by
    rcases hKSmall with ⟨k, hk⟩
    exact ⟨k, fun z => hk z.x⟩
  let innerCtx := finArgCtx colCtx (fun z => K z.x) hKSmall'
  have hWlt : ∀ u : innerCtx.X, u.x.i * K u.x.x + u.i < 2 ^ Lc u.x.x * K u.x.x := fun u => by
    have h1 : u.x.i + 1 ≤ 2 ^ Lc u.x.x := u.x.hi
    have h2 : (u.x.i + 1) * K u.x.x ≤ 2 ^ Lc u.x.x * K u.x.x := Nat.mul_le_mul_right _ h1
    have h3 : u.i < K u.x.x := u.hi
    rw [Nat.add_mul, one_mul] at h2
    omega
  let gEcW := getFinVec (liftFin (liftFin gec)) (liftFin finIdx) (fun u => u.x.hi)
  let gWW := getFinVec (liftFin (liftFin gW))
    (addNat (mulNat (liftFin finIdx) (liftFin (liftFin gK))) finIdx) hWlt
  let gDstW := getFinVec (liftFin (liftFin gdst)) finIdx (fun u => u.hi)
  let gInner : Gen colCtx (fun z => Val.arr
      ((List.finRange (K z.x)).map fun k =>
        gateValOf (w z.x) (Gate.toffoli (ec z.x (Prop21.bitsEquivFin (Lc z.x) ⟨z.i, z.hi⟩))
          (W z.x (Prop21.bitsEquivFin (Lc z.x) ⟨z.i, z.hi⟩, k)) (dst z.x k)))) :=
    congr
      (tabulate (Γ := colCtx) (fun z => K z.x)
        (fun z k => gateValOf (w z.x)
          (Gate.toffoli (ec z.x (Prop21.bitsEquivFin (Lc z.x) ⟨z.i, z.hi⟩))
            (W z.x (Prop21.eOut (Lc z.x) (K z.x) ⟨z.i * K z.x + k.1, hWlt ⟨z, k.1, k.2⟩⟩))
            (dst z.x k)))
        (liftFin gK) hKSmall'
        (gateTof gEcW gWW gDstW))
      (fun z => by
        simp only [valOfFinVec, valOfList, List.map_id, List.ofFn_eq_map]
        congr 1
        apply List.map_congr_left
        intro k _
        have hKpos : 0 < K z.x := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
        rw [eOut_eq_div_mod (Lc z.x) (K z.x) hKpos]
        have hdiv : (z.i * K z.x + k.1) / K z.x = z.i := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hKpos, Nat.div_eq_of_lt k.2, zero_add]
        have hmod : (z.i * K z.x + k.1) % K z.x = k.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
        congr 2
        apply congrArg (W z.x)
        exact Prod.ext (congrArg (Prop21.bitsEquivFin (Lc z.x)) (Fin.ext hdiv)) (Fin.ext hmod))
  congr
    (flatMapArr (fun x => 2 ^ Lc x)
      (fun x ci => (List.finRange (K x)).map fun k =>
        gateValOf (w x) (Gate.toffoli (ec x (Prop21.bitsEquivFin (Lc x) ci))
          (W x (Prop21.bitsEquivFin (Lc x) ci, k)) (dst x k)))
      gPowLc hPowLc gInner)
    (fun x => by
      simp only [Prop21.ctrlXor, Prop21.ctrlXorTriples, allBits_eq_ofFn_bitsEquivFin,
        gateListValOf, valOfList, List.ofFn_eq_map, List.map_map, List.map_flatMap,
        List.flatMap_map, Function.comp_def, Circ.tofOf])

/-- Build `valOfZMod2RectMat (Prop21.extMat (tbl x))` from a generator evaluating `tbl x` on
`(outIdx, inIdx)` pairs (`outIdx < 2 ^ Lc * K`, `inIdx < 2 ^ Lr * 2 ^ Lin`). -/
def emitExtMat {Γ : GenCtx} {Lr Lc Lin K : Γ.X → ℕ}
    {tbl : ∀ x, Bits (Fin (Lr x)) → Bits (Fin (Lc x)) → Bits (Fin (Lin x)) → Bits (Fin (K x))}
    (gRowN : Gen Γ (fun x => valOfNat (2 ^ Lc x * K x)))
    (gColN : Gen Γ (fun x => valOfNat (2 ^ Lr x * 2 ^ Lin x)))
    (hRowSmall : Small Γ (fun x => 2 ^ Lc x * K x))
    (hColSmall : Small Γ (fun x => 2 ^ Lr x * 2 ^ Lin x))
    (gBit : Gen
      (finArgCtx (finArgCtx Γ (fun x => 2 ^ Lc x * K x) hRowSmall)
        (fun z => 2 ^ Lr z.x * 2 ^ Lin z.x)
        (by rcases hColSmall with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩))
      (fun u => valOfBool
        (tbl u.x.x (Prop21.eIn (Lr u.x.x) (Lin u.x.x) ⟨u.i, u.hi⟩).1
          (Prop21.eOut (Lc u.x.x) (K u.x.x) ⟨u.x.i, u.x.hi⟩).1
          (Prop21.eIn (Lr u.x.x) (Lin u.x.x) ⟨u.i, u.hi⟩).2
          (Prop21.eOut (Lc u.x.x) (K u.x.x) ⟨u.x.i, u.x.hi⟩).2))) :
    Gen Γ (fun x => valOfZMod2RectMat (Prop21.extMat (tbl x))) :=
  have hColSmall' : Small (finArgCtx Γ (fun x => 2 ^ Lc x * K x) hRowSmall)
      (fun z => 2 ^ Lr z.x * 2 ^ Lin z.x) := by
    rcases hColSmall with ⟨k, hk⟩
    exact ⟨k, fun z => hk z.x⟩
  let gRow := tabulate (Γ := finArgCtx Γ (fun x => 2 ^ Lc x * K x) hRowSmall)
    (fun z => 2 ^ Lr z.x * 2 ^ Lin z.x)
    (fun z inIdx => valOfZMod2 (Prop21.extMat (tbl z.x) ⟨z.i, z.hi⟩ inIdx))
    (liftFin gColN) hColSmall'
    (congr gBit (fun u => by
      simp only [Prop21.extMat, Matrix.of_apply, valOfZMod2, valOfBool, valOfNat]
      cases tbl u.x.x _ _ _ _ <;> rfl))
  congr
    (tabulate (fun x => 2 ^ Lc x * K x)
      (fun x outIdx => valOfFinVec (fun inIdx => valOfZMod2 (Prop21.extMat (tbl x) outIdx inIdx)) _root_.id)
      gRowN hRowSmall
      (congr gRow (fun z => by simp [valOfFinVec, valOfList])))
    (fun x => by simp [valOfZMod2RectMat, valOfFinVec, valOfList])

/-- General `Prop21.extRead` emitter for any table `tbl` (provided via its binary matrix
`valOfZMod2RectMat (Prop21.extMat (tbl x))`). -/
def emitExtRead {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    {Lr Lc Lin K : Γ.X → ℕ}
    {g : ∀ x, Bits (Fin (Lr x)) × Bits (Fin (Lin x)) → ι x}
    {lc : ∀ x, Fin (Lc x) → ι x}
    {ec : ∀ x, Bits (Fin (Lc x)) → ι x}
    {W : ∀ x, Bits (Fin (Lc x)) × Fin (K x) → ι x}
    {acc : ∀ x, ι x}
    {dst : ∀ x, Fin (K x) → ι x}
    {tbl : ∀ x, Bits (Fin (Lr x)) → Bits (Fin (Lc x)) → Bits (Fin (Lin x)) → Bits (Fin (K x))}
    (_gLr : Gen Γ (fun x => valOfNat (Lr x)))
    (gLc : Gen Γ (fun x => valOfNat (Lc x)))
    (_gLin : Gen Γ (fun x => valOfNat (Lin x)))
    (gK : Gen Γ (fun x => valOfNat (K x)))
    (gg : Gen Γ (fun x => valOfFinVec (fun idx =>
      valOfNat (w x (g x (Prop21.eIn (Lr x) (Lin x) idx)))) _root_.id))
    (glc : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (lc x i))) _root_.id))
    (gec : Gen Γ (fun x => valOfFinVec (fun idx =>
      valOfNat (w x (ec x (Prop21.bitsEquivFin (Lc x) idx)))) _root_.id))
    (gW : Gen Γ (fun x => valOfFinVec (fun idx =>
      valOfNat (w x (W x (Prop21.eOut (Lc x) (K x) idx)))) _root_.id))
    (gacc : Gen Γ (fun x => valOfNat (w x (acc x))))
    (gdst : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x (dst x k))) _root_.id))
    (gMat : Gen Γ (fun x => valOfZMod2RectMat (Prop21.extMat (tbl x)))) :
    Gen Γ (fun x => gateListValOf (w x)
      (Prop21.extRead (g x) (lc x) (ec x) (W x) (acc x) (dst x) (tbl x))) :=
  let gA : Gen Γ (fun x => valOfNat (2 ^ Lr x * 2 ^ Lin x)) :=
    congr (lenArr gg) (fun x => by simp)
  let gB : Gen Γ (fun x => valOfNat (2 ^ Lc x * K x)) :=
    congr (lenArr gW) (fun x => by simp)
  let gDec := emitDecoder gLc glc gec
  let gLin := emitDfsLinMap gA gB gg gW gacc gMat
  let gFwd : Gen Γ (fun x => gateListValOf (w x)
      (Prop21.extReadFwd (g x) (lc x) (ec x) (W x) (acc x) (tbl x))) :=
    congr (appendArr gDec gLin) (fun x => by
      simp [Prop21.extReadFwd, gateListValOf, valOfList, Function.comp_def])
  let gCx := emitCtrlXor gLc gK gec gW gdst
  congr (appendArr (appendArr gFwd gCx) (reverseArr gFwd)) (fun x => by
    simp [Prop21.extRead, gateListValOf, valOfList])

end Gen

/-! ### Part 3F: Computable `BProg` compilation (`copyOutOf`, `compileOf`) and generic emitters -/

/-- Computable output-copy gate list of a `BProg` along an explicit output ordering `outs`. -/
def _root_.Graded.BProg.copyOutOf {I O : Type*} {ng : ℕ} (P : BProg I ng O)
    (outs : List O) : List (Gate (BW I ng O)) :=
  outs.map fun o => Gate.cnot (BProg.sigW (P.out o)) (.inr (.inr o))

/-- Computable clean reversible compilation of a `BProg` along an explicit output ordering `outs`. -/
def _root_.Graded.BProg.compileOf {I O : Type*} {ng : ℕ} (P : BProg I ng O)
    (outs : List O) : List (Gate (BW I ng O)) :=
  P.fwd ++ P.copyOutOf outs ++ P.fwd.reverse

lemma BProg.listFn_copyOutOf {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Enum O] {ng : ℕ} (P : BProg I ng O) {outs : List O} (hnd : outs.Nodup) (hmem : ∀ o : O, o ∈ outs)
    (z : Bits (BW I ng O)) :
    Circ.listFn (P.copyOutOf outs) z = Circ.listFn P.copyOut z := by
  rw [BProg.st_decomp z]
  unfold BProg.copyOutOf
  rw [BProg.listFn_copyList P _ _ outs _ hnd, BProg.listFn_copyOut]
  congr 1
  funext o
  simp [hmem o]

lemma BProg.classical_compileOf {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Enum O] {ng : ℕ} (P : BProg I ng O) (outs : List O) :
    ∀ g ∈ P.compileOf outs, Circ.Classical g := by
  intro g hg
  unfold BProg.compileOf at hg
  simp only [List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact BProg.classical_compile P g (by
      unfold BProg.compile; exact List.mem_append_left _ (List.mem_append_left _ hg))
  · unfold BProg.copyOutOf at hg
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp hg
    trivial
  · exact BProg.classical_compile P g (by
      unfold BProg.compile; exact List.mem_append_left _ (List.mem_append_left _ hg))

lemma BProg.listOp_compileOf_eq_compile {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Enum O] {ng : ℕ} (P : BProg I ng O) {outs : List O}
    (hnd : outs.Nodup) (hmem : ∀ o : O, o ∈ outs) :
    Circ.listOp (P.compileOf outs) = Circ.listOp P.compile := by
  rw [Circ.listOp_classical _ (BProg.classical_compileOf P outs), BProg.listOp_compile]
  congr 1
  funext z
  simp only [BProg.compileOf, BProg.compile, Circ.listFn_append, Function.comp_apply,
    BProg.listFn_copyOutOf P hnd hmem]

/-- Encode gate `j` of a `BProg` as `[aW, bW, tW, c0, c1, c2, c3]` under wire map `w`. -/
def bGateRowVal {I O : Type*} {ng : ℕ} (w : BW I ng O → ℕ) (P : BProg I ng O) (j : Fin ng) : Val :=
  let g := P.gate j
  .arr [
    valOfNat (w (BProg.sigW g.a)),
    valOfNat (w (BProg.sigW g.b)),
    valOfNat (w (.inr (.inl j))),
    valOfBool g.c₀,
    valOfBool g.c₁,
    valOfBool g.c₂,
    valOfBool g.c₃
  ]

namespace Gen

/-- Generic `BProg.fwd` emitter: given `ng` and a row generator producing
`bGateRowVal (w z.x) (P z.x) j = [aW, bW, tW, c0, c1, c2, c3]` for each `j < ng`,
emits `gateListValOf (w x) (P x).fwd`. -/
def emitBProgFwd {Γ : GenCtx} {I O : Γ.X → Type*} {ng : Γ.X → ℕ}
    {w : ∀ x, BW (I x) (ng x) (O x) → ℕ}
    {P : ∀ x, BProg (I x) (ng x) (O x)}
    (gNg : Gen Γ (fun x => valOfNat (ng x)))
    (hNg : Small Γ ng)
    (gateRow : Gen (finArgCtx Γ ng hNg) (fun z => bGateRowVal (w z.x) (P z.x) ⟨z.i, z.hi⟩)) :
    Gen Γ (fun x => gateListValOf (w x) (P x).fwd) :=
  let rowCtx := finArgCtx Γ ng hNg
  let gRowArr : Gen rowCtx (fun z => Val.arr [
      valOfNat (w z.x (BProg.sigW ((P z.x).gate ⟨z.i, z.hi⟩).a)),
      valOfNat (w z.x (BProg.sigW ((P z.x).gate ⟨z.i, z.hi⟩).b)),
      valOfNat (w z.x (.inr (.inl ⟨z.i, z.hi⟩))),
      valOfBool ((P z.x).gate ⟨z.i, z.hi⟩).c₀,
      valOfBool ((P z.x).gate ⟨z.i, z.hi⟩).c₁,
      valOfBool ((P z.x).gate ⟨z.i, z.hi⟩).c₂,
      valOfBool ((P z.x).gate ⟨z.i, z.hi⟩).c₃]) :=
    congr gateRow (fun _ => rfl)
  let gaW : Gen rowCtx (fun z => valOfNat (w z.x (BProg.sigW ((P z.x).gate ⟨z.i, z.hi⟩).a))) :=
    congr (getArrD gRowArr (constNat 0)) (fun _ => rfl)
  let gbW : Gen rowCtx (fun z => valOfNat (w z.x (BProg.sigW ((P z.x).gate ⟨z.i, z.hi⟩).b))) :=
    congr (getArrD gRowArr (constNat 1)) (fun _ => rfl)
  let gtW : Gen rowCtx (fun z => valOfNat (w z.x (.inr (.inl ⟨z.i, z.hi⟩)))) :=
    congr (getArrD gRowArr (constNat 2)) (fun _ => rfl)
  let gc0 : Gen rowCtx (fun z => valOfBool ((P z.x).gate ⟨z.i, z.hi⟩).c₀) :=
    congr (getArrD gRowArr (constNat 3)) (fun _ => rfl)
  let gc1 : Gen rowCtx (fun z => valOfBool ((P z.x).gate ⟨z.i, z.hi⟩).c₁) :=
    congr (getArrD gRowArr (constNat 4)) (fun _ => rfl)
  let gc2 : Gen rowCtx (fun z => valOfBool ((P z.x).gate ⟨z.i, z.hi⟩).c₂) :=
    congr (getArrD gRowArr (constNat 5)) (fun _ => rfl)
  let gc3 : Gen rowCtx (fun z => valOfBool ((P z.x).gate ⟨z.i, z.hi⟩).c₃) :=
    congr (getArrD gRowArr (constNat 6)) (fun _ => rfl)
  let g3 := ite gc3 (arr1 (gateTof gaW gbW gtW)) emptyArr
  let g1 := ite gc1 (arr1 (gateCnot gaW gtW)) emptyArr
  let g2 := ite gc2 (arr1 (gateCnot gbW gtW)) emptyArr
  let g0 := ite gc0 (arr1 (gateX gtW)) emptyArr
  let g31 := appendArr (Γ := rowCtx)
    (xs := fun z => if ((P z.x).gate ⟨z.i, z.hi⟩).c₃ then
      [gateValOf (w z.x) (Gate.toffoli (BProg.sigW ((P z.x).gate ⟨z.i, z.hi⟩).a)
        (BProg.sigW ((P z.x).gate ⟨z.i, z.hi⟩).b) (.inr (.inl ⟨z.i, z.hi⟩)))] else [])
    (ys := fun z => if ((P z.x).gate ⟨z.i, z.hi⟩).c₁ then
      [gateValOf (w z.x) (Gate.cnot (BProg.sigW ((P z.x).gate ⟨z.i, z.hi⟩).a)
        (.inr (.inl ⟨z.i, z.hi⟩)))] else [])
    (congr g3 (fun z => by cases ((P z.x).gate ⟨z.i, z.hi⟩).c₃ <;> rfl))
    (congr g1 (fun z => by cases ((P z.x).gate ⟨z.i, z.hi⟩).c₁ <;> rfl))
  let g312 := appendArr (Γ := rowCtx)
    (ys := fun z => if ((P z.x).gate ⟨z.i, z.hi⟩).c₂ then
      [gateValOf (w z.x) (Gate.cnot (BProg.sigW ((P z.x).gate ⟨z.i, z.hi⟩).b)
        (.inr (.inl ⟨z.i, z.hi⟩)))] else [])
    g31 (congr g2 (fun z => by cases ((P z.x).gate ⟨z.i, z.hi⟩).c₂ <;> rfl))
  let gGate := appendArr (Γ := rowCtx)
    (ys := fun z => if ((P z.x).gate ⟨z.i, z.hi⟩).c₀ then
      [gateValOf (w z.x) (Gate.x (.inr (.inl ⟨z.i, z.hi⟩)))] else [])
    g312 (congr g0 (fun z => by cases ((P z.x).gate ⟨z.i, z.hi⟩).c₀ <;> rfl))
  congr
    (flatMapArr ng (fun x j => ((P x).gateGates j).map (gateValOf (w x))) gNg hNg
      (congr gGate (fun z => by
        simp only [BProg.gateGates, List.map_append]
        congr 1
        · cases ((P z.x).gate ⟨z.i, z.hi⟩).c₃ <;> cases ((P z.x).gate ⟨z.i, z.hi⟩).c₁ <;>
            cases ((P z.x).gate ⟨z.i, z.hi⟩).c₂ <;> cases ((P z.x).gate ⟨z.i, z.hi⟩).c₀ <;> rfl)))
    (fun x => by
      simp [BProg.fwd, gateListValOf, valOfList, List.map_flatMap])

/-- Generic `BProg.copyOutOf` emitter: given `outs` and a row generator producing
`valOfPair (valOfNat srcW) (valOfNat dstW)` for each output index `i < (outs x).length`,
emits `gateListValOf (w x) ((P x).copyOutOf (outs x))`. -/
def emitBProgCopyOut {Γ : GenCtx} {I O : Γ.X → Type*} {ng : Γ.X → ℕ}
    {w : ∀ x, BW (I x) (ng x) (O x) → ℕ}
    {P : ∀ x, BProg (I x) (ng x) (O x)}
    {outs : ∀ x, List (O x)}
    (gNOut : Gen Γ (fun x => valOfNat (outs x).length))
    (hNOut : Small Γ (fun x => (outs x).length))
    (outRow : Gen (finArgCtx Γ (fun x => (outs x).length) hNOut) (fun z =>
      valOfPair
        (valOfNat (w z.x (BProg.sigW ((P z.x).out ((outs z.x)[z.i]'z.hi)))))
        (valOfNat (w z.x (.inr (.inr ((outs z.x)[z.i]'z.hi))))))) :
    Gen Γ (fun x => gateListValOf (w x) ((P x).copyOutOf (outs x))) :=
  congr
    (tabulate (fun x => (outs x).length)
      (fun x i => gateValOf (w x)
        (Gate.cnot (BProg.sigW ((P x).out ((outs x)[i.1]'i.2))) (.inr (.inr ((outs x)[i.1]'i.2)))))
      gNOut hNOut
      (gateCnot (fst outRow) (snd outRow)))
    (fun x => by
      simp only [BProg.copyOutOf, gateListValOf, valOfFinVec, valOfList, List.map_id]
      congr 1
      apply List.ext_getElem
      · simp
      · intro j hj₁ hj₂
        simp [List.getElem_ofFn])

/-- Generic `BProg.compileOf` emitter (`fwd ++ copyOut ++ fwd.reverse`). -/
def emitBProgCompile {Γ : GenCtx} {I O : Γ.X → Type*} {ng : Γ.X → ℕ}
    {w : ∀ x, BW (I x) (ng x) (O x) → ℕ}
    {P : ∀ x, BProg (I x) (ng x) (O x)}
    {outs : ∀ x, List (O x)}
    (gNg : Gen Γ (fun x => valOfNat (ng x)))
    (hNg : Small Γ ng)
    (gateRow : Gen (finArgCtx Γ ng hNg) (fun z => bGateRowVal (w z.x) (P z.x) ⟨z.i, z.hi⟩))
    (gNOut : Gen Γ (fun x => valOfNat (outs x).length))
    (hNOut : Small Γ (fun x => (outs x).length))
    (outRow : Gen (finArgCtx Γ (fun x => (outs x).length) hNOut) (fun z =>
      valOfPair
        (valOfNat (w z.x (BProg.sigW ((P z.x).out ((outs z.x)[z.i]'z.hi)))))
        (valOfNat (w z.x (.inr (.inr ((outs z.x)[z.i]'z.hi))))))) :
    Gen Γ (fun x => gateListValOf (w x) ((P x).compileOf (outs x))) :=
  let gFwd := emitBProgFwd gNg hNg gateRow
  let gCopy := emitBProgCopyOut gNOut hNOut outRow
  congr (appendArr (appendArr gFwd gCopy) (reverseArr gFwd)) (fun x => by
    simp [BProg.compileOf, gateListValOf, valOfList])

/-- Alias for `Gen.emitBProgCompile`. -/
abbrev emitBProg := @emitBProgCompile

end Gen

end Graded.CompileV3
