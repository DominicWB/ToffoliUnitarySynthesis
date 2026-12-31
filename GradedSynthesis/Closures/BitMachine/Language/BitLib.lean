import GradedSynthesis.Closures.BitMachine.Language.BitWhile
import GradedSynthesis.Closures.BitMachine.Language.Codecs
import GradedSynthesis.Closures.BitMachine.Compiler.PolyWalsh
import Mathlib.Data.Nat.Log
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Certified `BitWhile` arithmetic, binary-polynomial, and integer-matrix library

Provides composable, register-framed `BitWhile.DetProg` subroutines with proved `DetSpec`
correctness and explicit polynomial bit-cost bounds:

* Register-block framing (`InBlock`, `OutBlock`) and `DetSpec` composition combinators
  (`detSpec_assign_eq`, `detSpec_assign_const`, `detSpec_seq_const`, `detSpec_ite_const`,
  `detSpec_while_const`, `detSpec_for`).
* Elementary arithmetic: `progNatSqrt` (`Nat.sqrt`), `progNatPow` (`a ^ b`), `progBitLen`
  (`CompilerMath.bitLen`), `progLog2` (`Nat.log 2`), `progClog2` (`Nat.clog 2`), and
  `progCeilRoot` (least `d` with `n ≤ d ^ q`).
* Binary polynomial bitmask operations: `progXorNat` (`CompilerMath.polyXorMask`),
  `progPolyMulMask` (`CompilerMath.polyMulMask`), and `progPolyModMask`
  (`CompilerMath.polyModMask`).
* Integer matrix encoding (`valOfIntMat`, `valOfIntMat_inj`, `bitLen_valOfIntMat_le`) and
  certified matrix operations: `progIntMatAdd`, `progIntMatSub`, `progIntMatNeg`,
  `progIntMatScale`, `progIntMatTranspose`, `progIntMatMul`, and `progIntMatTrace`.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Graded.BitWhile

/-! ### Register-block framing and `DetSpec` combinators -/

/-- Register `r` lies inside the half-open scratch block `[base, base + width)`. -/
def InBlock (r base width : ℕ) : Prop :=
  base ≤ r ∧ r < base + width

/-- Register `r` lies outside the half-open scratch block `[base, base + width)`. -/
def OutBlock (r base width : ℕ) : Prop :=
  r < base ∨ base + width ≤ r

lemma outBlock_ne_inBlock {r s base width : ℕ} (hr : OutBlock r base width)
    (hs : InBlock s base width) : r ≠ s := by
  rcases hr with h | h <;> rcases hs with ⟨h1, h2⟩ <;> omega

lemma outBlock_mono {r base w₁ w₂ : ℕ} (h : OutBlock r base w₂) (hw : w₁ ≤ w₂) :
    OutBlock r base w₁ := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

lemma outBlock_sub {r base w₁ w₂ off : ℕ} (h : OutBlock r base w₂)
    (hoff : off + w₁ ≤ w₂) : OutBlock r (base + off) w₁ := by
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

lemma inBlock_sub {r base off w₁ w₂ : ℕ} (h : InBlock r (base + off) w₁)
    (hoff : off + w₁ ≤ w₂) : InBlock r base w₂ := by
  rcases h with ⟨h1, h2⟩
  exact ⟨by omega, by omega⟩

/-- Convenience infix for sequential composition of deterministic programs. -/
scoped infixr:60 " ;; " => Stmt.seq

lemma detSpec_assign_eq (dst : ℕ) (e : Expr) (Pre : (ℕ → Val) → Prop)
    (val : (ℕ → Val) → Val) (B : (ℕ → Val) → ℕ)
    (hval : ∀ env, Pre env → (evalExpr env e).1 = val env)
    (hB : ∀ env, Pre env → (evalExpr env e).2 ≤ B env) :
    DetSpec (.assign dst e) Pre (fun env env' => env' = envSet env dst (val env)) B := by
  refine detSpec_weaken (detSpec_assign dst e Pre) (fun _ h => h) ?_ hB
  intro env env' hP hpost _
  rw [hpost, hval env hP]

lemma detSpec_assign_const (dst : ℕ) (e : Expr) (Pre : (ℕ → Val) → Prop)
    (val : (ℕ → Val) → Val) (B : ℕ)
    (hval : ∀ env, Pre env → (evalExpr env e).1 = val env)
    (hB : ∀ env, Pre env → (evalExpr env e).2 ≤ B) :
    DetSpec (.assign dst e) Pre (fun env env' => env' = envSet env dst (val env)) (fun _ => B) :=
  detSpec_assign_eq dst e Pre val (fun _ => B) hval hB

lemma detSpec_seq_const {s₁ s₂ : DetProg}
    {Pre₁ Pre₂ : (ℕ → Val) → Prop}
    {Post₁ Post₂ Post : (ℕ → Val) → (ℕ → Val) → Prop}
    {B₁ B₂ : ℕ}
    (h₁ : DetSpec s₁ Pre₁ Post₁ (fun _ => B₁))
    (h₂ : DetSpec s₂ Pre₂ Post₂ (fun _ => B₂))
    (hMid : ∀ env env₁, Pre₁ env → Post₁ env env₁ → (∀ r ∉ s₁.mods, env₁ r = env r) → Pre₂ env₁)
    (hPost : ∀ env env₁ env₂, Pre₁ env → Post₁ env env₁ → Post₂ env₁ env₂ →
      (∀ r ∉ s₁.mods, env₁ r = env r) → (∀ r ∉ s₂.mods, env₂ r = env₁ r) → Post env env₂) :
    DetSpec (s₁ ;; s₂) Pre₁ Post (fun _ => 1 + B₁ + B₂) :=
  detSpec_seq h₁ h₂ hMid hPost (fun _ _ _ _ _ => le_rfl)

lemma detSpec_ite_const {cond : Expr} {t f : DetProg}
    {Pre : (ℕ → Val) → Prop} {Post : (ℕ → Val) → (ℕ → Val) → Prop}
    {Bg Bt Bf : ℕ}
    (hg : ∀ env, Pre env → (evalExpr env cond).2 ≤ Bg)
    (ht : DetSpec t (fun env => Pre env ∧ (evalExpr env cond).1.toBool = true) Post (fun _ => Bt))
    (hf : DetSpec f (fun env => Pre env ∧ (evalExpr env cond).1.toBool = false) Post (fun _ => Bf)) :
    DetSpec (.ite cond t f) Pre Post (fun _ => Bg + max Bt Bf) := by
  refine detSpec_weaken (detSpec_ite ht hf) (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro env hP
  have h1 := hg env hP
  split_ifs
  · have := le_max_left Bt Bf; omega
  · have := le_max_right Bt Bf; omega

lemma detSpec_while_const (cond : Expr) (body : DetProg)
    (Inv : (ℕ → Val) → Prop) (V : (ℕ → Val) → ℕ)
    (V₀ stepBound exitBound : ℕ)
    (hV₀ : ∀ env, Inv env → V env ≤ V₀)
    (hBody : DetSpec body (fun env => Inv env ∧ (evalExpr env cond).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env) (fun _ => stepBound))
    (hGuardT : ∀ env, Inv env → (evalExpr env cond).1.toBool = true →
      (evalExpr env cond).2 ≤ exitBound)
    (hGuardF : ∀ env, Inv env → (evalExpr env cond).1.toBool = false →
      (evalExpr env cond).2 ≤ exitBound) :
    DetSpec (.while cond body) Inv
      (fun _ env' => Inv env' ∧ (evalExpr env' cond).1.toBool = false)
      (fun _ => V₀ * (exitBound + stepBound) + exitBound) := by
  have hw := detSpec_while_uniform cond body Inv V (fun _ => stepBound)
    (exitBound + stepBound) exitBound hBody
    (fun env hI ht => by have := hGuardT env hI ht; omega) hGuardF
  refine detSpec_weaken hw (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro env hI
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hV₀ env hI)) _

/-! ### `Nat.size`, `CompilerMath.bitLen`, and `List.ofFn` helpers -/

lemma nat_lt_two_pow_size (n : ℕ) : n < 2 ^ n.size :=
  Nat.size_le.mp le_rfl

lemma nat_size_mono {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size :=
  Nat.size_le.mpr (lt_of_le_of_lt h (nat_lt_two_pow_size b))

lemma nat_size_le_self (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

lemma nat_size_pos {n : ℕ} (hn : 0 < n) : 0 < n.size := by
  by_contra h
  have hz : n.size = 0 := by omega
  have hlt := nat_lt_two_pow_size n
  rw [hz, pow_zero] at hlt
  omega

lemma nat_two_pow_pred_le {n : ℕ} (hn : 0 < n) : 2 ^ (n.size - 1) ≤ n := by
  have hs := nat_size_pos hn
  by_contra h
  have hlt : n < 2 ^ (n.size - 1) := Nat.lt_of_not_ge h
  have hle : n.size ≤ n.size - 1 := Nat.size_le.mpr hlt
  omega

lemma nat_size_one : (1 : ℕ).size = 1 := by decide

lemma nat_size_two : (2 : ℕ).size = 2 := by decide

lemma nat_size_two_pow (k : ℕ) : (2 ^ k).size = k + 1 := by
  apply le_antisymm
  · exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
  · by_contra h
    have hle : (2 ^ k).size ≤ k := by omega
    have hlt : 2 ^ k < 2 ^ k := Nat.size_le.mp hle
    exact lt_irrefl _ hlt

lemma nat_size_eq_bitLen (n : ℕ) : n.size = CompilerMath.bitLen n := by
  unfold CompilerMath.bitLen
  split_ifs with h
  · subst h; simp
  · have hlo : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 h
    have hhi : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    apply le_antisymm
    · exact Nat.size_le.mpr hhi
    · by_contra hlt
      have hle : n.size ≤ Nat.log 2 n := by omega
      have := Nat.size_le.mp hle
      omega

lemma nat_log_two_eq_size_sub_one (n : ℕ) : Nat.log 2 n = n.size - 1 := by
  by_cases h : n = 0
  · subst h; simp
  · have heq := nat_size_eq_bitLen n
    unfold CompilerMath.bitLen at heq
    rw [if_neg h] at heq
    omega

lemma nat_clog_two_eq_size_pred (n : ℕ) : Nat.clog 2 n = (n - 1).size := by
  by_cases h : n ≤ 1
  · interval_cases n <;> simp
  · apply le_antisymm
    · rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
      have hlt := nat_lt_two_pow_size (n - 1)
      omega
    · rw [Nat.size_le]
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) n
      omega

lemma nat_size_div_two (n : ℕ) : (n / 2).size = n.size - 1 := by
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases h1 : n = 1
    · subst h1; simp [nat_size_one]
    · have hge2 : 2 ≤ n := by omega
      have hs2 : 2 ≤ n.size := by
        have := nat_size_mono hge2
        rw [nat_size_two] at this
        exact this
      apply le_antisymm
      · apply Nat.size_le.mpr
        have hlt := nat_lt_two_pow_size n
        have hpow : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
          conv_lhs => rw [show n.size = (n.size - 1) + 1 by omega, pow_succ']
        omega
      · by_contra hlt
        have hle : (n / 2).size ≤ n.size - 2 := by omega
        have hdiv_lt : n / 2 < 2 ^ (n.size - 2) := Nat.size_le.mp hle
        have hlo : 2 ^ (n.size - 1) ≤ n := nat_two_pow_pred_le (by omega)
        have hpow : 2 ^ (n.size - 1) = 2 * 2 ^ (n.size - 2) := by
          conv_lhs => rw [show n.size - 1 = (n.size - 2) + 1 by omega, pow_succ']
        omega

lemma nat_size_div_two_lt {n : ℕ} (hn : 0 < n) : (n / 2).size < n.size := by
  rw [nat_size_div_two]
  have := nat_size_pos hn
  omega

lemma nat_size_succ_le (n : ℕ) : (n + 1).size ≤ n.size + 1 := by
  apply Nat.size_le.mpr
  have h := nat_lt_two_pow_size n
  rw [pow_succ, mul_two]
  have : 1 ≤ 2 ^ n.size := Nat.one_le_two_pow
  omega

lemma nat_size_two_mul_le (m : ℕ) : (2 * m).size ≤ m.size + 1 := by
  apply Nat.size_le.mpr
  have h := nat_lt_two_pow_size m
  rw [pow_succ']
  omega

lemma nat_size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  apply Nat.size_le.mpr
  have ha : a < 2 ^ max a.size b.size :=
    lt_of_lt_of_le (nat_lt_two_pow_size a) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2 ^ max a.size b.size :=
    lt_of_lt_of_le (nat_lt_two_pow_size b) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [pow_succ, mul_two]
  omega

lemma nat_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (nat_lt_two_pow_size a) (nat_lt_two_pow_size b)

lemma nat_size_pow_le (a b : ℕ) : (a ^ b).size ≤ b * a.size + 1 := by
  induction b with
  | zero => simp [nat_size_one]
  | succ b ih =>
    rw [pow_succ]
    have h := nat_size_mul_le (a ^ b) a
    have hmul : (b + 1) * a.size = b * a.size + a.size := by ring
    omega

lemma nat_size_sq_le (n : ℕ) : n.size ^ 2 ≤ 4 * n + 4 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hlo : 2 ^ (n.size - 1) ≤ n := nat_two_pow_pred_le hpos
    have haux : ∀ k : ℕ, k ^ 2 ≤ 4 * 2 ^ (k - 1) + 4 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ k =>
          rcases lt_or_ge k 4 with hk | hk
          · interval_cases k <;> norm_num
          · have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
            have hstep : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
            have hpow : 4 * 2 ^ k ≥ 4 := by
              have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              omega
            simp only [Nat.add_sub_cancel] at ih ⊢
            nlinarith
    have h1 := haux n.size
    omega

@[simp] lemma int_natAbs_natCast_add (a b : ℕ) : ((a : ℤ) + (b : ℤ)).natAbs = a + b := by
  rw [← Int.natCast_add, Int.natAbs_natCast]

@[simp] lemma int_natAbs_natCast_add_one (a : ℕ) : ((a : ℤ) + 1).natAbs = a + 1 := by
  simpa using int_natAbs_natCast_add a 1

@[simp] lemma int_natAbs_natCast_mul (a b : ℕ) : ((a : ℤ) * (b : ℤ)).natAbs = a * b := by
  rw [← Int.natCast_mul, Int.natAbs_natCast]

lemma list_ofFn_take_append {α : Type*} {n : ℕ} (f : Fin n → α) {i : ℕ} (hi : i < n) :
    List.ofFn (fun j : Fin i => f ⟨j.val, lt_trans j.isLt hi⟩) ++ [f ⟨i, hi⟩] =
    List.ofFn (fun j : Fin (i + 1) => f ⟨j.val, Nat.lt_of_lt_of_le j.isLt hi⟩) := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    rw [List.getElem_ofFn]
    by_cases hk : k < i
    · rw [List.getElem_append_left (by simp [hk]), List.getElem_ofFn]
    · simp only [List.length_append, List.length_ofFn, List.length_singleton] at hk₁
      have hki : k = i := by omega
      subst hki
      rw [List.getElem_append_right (by simp)]
      simp

lemma list_getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) {i : ℕ} (hi : i < n) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hi]

lemma list_getD_valOfFinVec {α : Type*} {n : ℕ} (enc : α → Val) (f : Fin n → α)
    {i : ℕ} (hi : i < n) :
    ((List.ofFn f).map enc).getD i (.int 0) = enc (f ⟨i, hi⟩) := by
  rw [← List.ofFn_comp']
  exact list_getD_ofFn (enc ∘ f) (.int 0) hi

/-! ### `Expr` shorthand constructors -/

/-- Strict integer less-than `e₁ < e₂`, encoded as `e₁ + 1 ≤ e₂`. -/
def eLt (e₁ e₂ : Expr) : Expr := .le (.add e₁ (.const 1)) e₂

/-- Boolean negation for `0`/`1` integers. -/
def eNot (e : Expr) : Expr := .eq e (.const 0)

/-- Integer negation `0 - e`. -/
def eNeg (e : Expr) : Expr := .sub (.const 0) e

/-- Construct a 2-element array `[e₁, e₂]`. -/
def ePair (e₁ e₂ : Expr) : Expr := .push (.push .emptyArr e₁) e₂

/-- Construct a 3-element array `[e₁, e₂, e₃]`. -/
def eTriple (e₁ e₂ e₃ : Expr) : Expr := .push (.push (.push .emptyArr e₁) e₂) e₃

/-! ### Counted `for` loop combinator (`i = 0, ..., n - 1`) -/

/-- Counted loop `idx := 0; while idx < lim { body; idx := idx + 1 }`. -/
def progFor (idx lim : ℕ) (body : DetProg) : DetProg :=
  .assign idx (.const 0) ;;
  .while (eLt (.var idx) (.var lim))
    (body ;; .assign idx (.add (.var idx) (.const 1)))

lemma progFor_mods (idx lim : ℕ) (body : DetProg) :
    (progFor idx lim body).mods = {idx} ∪ body.mods := by
  ext r
  simp [progFor, Stmt.mods]

theorem detSpec_for (idx lim n : ℕ) (body : DetProg)
    (Inv : ℕ → (ℕ → Val) → Prop) (B_body : ℕ)
    (hidx_ne_lim : idx ≠ lim)
    (hidx_notin : idx ∉ body.mods)
    (hlim_notin : lim ∉ body.mods)
    (hInv_idx : ∀ i env v, Inv i env → Inv i (envSet env idx v))
    (hBody : ∀ i, i < n →
      DetSpec body
        (fun env => Inv i env ∧ env idx = valOfNat i ∧ env lim = valOfNat n)
        (fun _ env' => Inv (i + 1) env')
        (fun _ => B_body)) :
    DetSpec (progFor idx lim body)
      (fun env => Inv 0 env ∧ env lim = valOfNat n)
      (fun _ env' => Inv n env' ∧ env' idx = valOfNat n ∧ env' lim = valOfNat n)
      (fun _ => 1 + 2 + (n * ((5 * n.size + 17) + (1 + B_body + (2 * n.size + 10))) +
        (5 * n.size + 17))) := by
  unfold progFor
  have hInit : DetSpec (.assign idx (.const 0))
      (fun env => Inv 0 env ∧ env lim = valOfNat n)
      (fun env env' => env' = envSet env idx (valOfNat 0))
      (fun _ => 2) :=
    detSpec_assign_const idx (.const 0) _ (fun _ => valOfNat 0) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  set WInv : (ℕ → Val) → Prop := fun env =>
    ∃ i ≤ n, Inv i env ∧ env idx = valOfNat i ∧ env lim = valOfNat n
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env idx) with
    | some i => n - i
    | none => 0
  have hGuardEval : ∀ env i, i ≤ n → env idx = valOfNat i → env lim = valOfNat n →
      (evalExpr env (eLt (.var idx) (.var lim))).1 = .int (if i < n then 1 else 0) ∧
      (evalExpr env (eLt (.var idx) (.var lim))).2 ≤ 5 * n.size + 17 := by
    intro env i hi hix hlm
    have h1 : (1 : ℕ).size = 1 := nat_size_one
    have hsi : i.size ≤ n.size := nat_size_mono hi
    have hsi1 : (i + 1).size ≤ n.size + 1 := le_trans (nat_size_succ_le i) (by omega)
    have h1z : ((i : ℤ) + 1 ≤ (n : ℤ)) ↔ i < n := by omega
    simp only [eLt, evalExpr, hix, hlm, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
      Int.natAbs_one, int_natAbs_natCast_add_one, h1]
    constructor
    · by_cases hlt : i < n
      · rw [if_pos hlt, if_pos (h1z.2 hlt)]
      · rw [if_neg hlt, if_neg (fun h => hlt (h1z.1 h))]
    · omega
  have hStep : DetSpec (body ;; .assign idx (.add (.var idx) (.const 1)))
      (fun env => WInv env ∧ (evalExpr env (eLt (.var idx) (.var lim))).1.toBool = true)
      (fun env env' => WInv env' ∧ V env' < V env)
      (fun _ => 1 + B_body + (2 * n.size + 10)) := by
    intro env ⟨⟨i, hi, hInv, hix, hlm⟩, hcond⟩
    obtain ⟨hge, _⟩ := hGuardEval env i hi hix hlm
    rw [hge] at hcond
    have hlt : i < n := by
      by_contra hnl
      rw [if_neg hnl] at hcond
      simp at hcond
    have hB1 := hBody i hlt
    have hInc : DetSpec (.assign idx (.add (.var idx) (.const 1)))
        (fun e => Inv (i + 1) e ∧ e idx = valOfNat i ∧ e lim = valOfNat n)
        (fun e e' => e' = envSet e idx (valOfNat (i + 1)))
        (fun _ => 2 * n.size + 10) := by
      refine detSpec_assign_const idx (.add (.var idx) (.const 1)) _
        (fun _ => valOfNat (i + 1)) (2 * n.size + 10) ?_ ?_
      · intro e ⟨_, heix, _⟩
        simp [evalExpr, heix, valOfNat]
      · intro e ⟨_, heix, _⟩
        have h1 : (1 : ℕ).size = 1 := nat_size_one
        have hsi : i.size ≤ n.size := nat_size_mono (le_of_lt hlt)
        simp only [evalExpr, heix, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one, h1]
        omega
    have hSeq : DetSpec (body ;; .assign idx (.add (.var idx) (.const 1)))
        (fun e => Inv i e ∧ e idx = valOfNat i ∧ e lim = valOfNat n)
        (fun e e' => WInv e' ∧ V e' < V e)
        (fun _ => 1 + B_body + (2 * n.size + 10)) :=
      detSpec_seq_const hB1 hInc
        (fun e e₁ ⟨_, heix, helm⟩ hp₁ hfr₁ =>
          ⟨hp₁, by rw [hfr₁ idx hidx_notin]; exact heix, by rw [hfr₁ lim hlim_notin]; exact helm⟩)
        (fun e e₁ e₂ ⟨_, heix, helm⟩ hp₁ hp₂ hfr₁ _ => by
          refine ⟨⟨i + 1, hlt, ?_, ?_, ?_⟩, ?_⟩
          · rw [hp₂]; exact hInv_idx (i + 1) e₁ (valOfNat (i + 1)) hp₁
          · rw [hp₂, envSet_self]
          · rw [hp₂, envSet_ne _ hidx_ne_lim.symm, hfr₁ lim hlim_notin, helm]
          · simp [V, heix, hp₂, envSet_self]; omega)
    exact hSeq env ⟨hInv, hix, hlm⟩
  have hWhile := detSpec_while_const (eLt (.var idx) (.var lim))
    (body ;; .assign idx (.add (.var idx) (.const 1))) WInv V n
    (1 + B_body + (2 * n.size + 10)) (5 * n.size + 17)
    (fun env ⟨i, _, _, hix, _⟩ => by simp [V, hix])
    hStep
    (fun env ⟨i, hi, _, hix, hlm⟩ _ => (hGuardEval env i hi hix hlm).2)
    (fun env ⟨i, hi, _, hix, hlm⟩ _ => (hGuardEval env i hi hix hlm).2)
  refine detSpec_seq_const hInit hWhile ?_ ?_
  · intro env env₁ ⟨hI0, hlm⟩ h1 _
    refine ⟨0, Nat.zero_le n, ?_, ?_, ?_⟩
    · rw [h1]; exact hInv_idx 0 env (valOfNat 0) hI0
    · rw [h1, envSet_self]
    · rw [h1, envSet_ne _ hidx_ne_lim.symm, hlm]
  · intro env env₁ env₂ _ _ ⟨⟨i, hi, hInv, hix, hlm⟩, hfalse⟩ _ _
    obtain ⟨hge, _⟩ := hGuardEval env₂ i hi hix hlm
    rw [hge] at hfalse
    have hnotlt : ¬ i < n := by
      intro hlt
      rw [if_pos hlt] at hfalse
      simp at hfalse
    have hin : i = n := by omega
    subst hin
    exact ⟨hInv, hix, hlm⟩

/-! ### `progNatSqrt`: exact integer square root via binary search -/

/-- Exact binary-search integer square root computing `Nat.sqrt n`.
Uses 4 scratch registers `[base, base + 4)`. -/
def progNatSqrt (nReg dst base : ℕ) : DetProg :=
  let rN := base
  let rLo := base + 1
  let rHi := base + 2
  let rMid := base + 3
  .assign rN (.var nReg) ;;
  .assign rLo (.const 0) ;;
  .assign rHi (.add (.var rN) (.const 1)) ;;
  .while (eLt (.add (.var rLo) (.const 1)) (.var rHi)) (
    .assign rMid (.div (.add (.var rLo) (.var rHi)) (.const 2)) ;;
    .ite (.le (.mul (.var rMid) (.var rMid)) (.var rN))
      (.assign rLo (.var rMid))
      (.assign rHi (.var rMid))
  ) ;;
  .assign dst (.var rLo)

lemma progNatSqrt_mods (nReg dst base : ℕ) :
    ∀ r ∈ (progNatSqrt nReg dst base).mods, r = dst ∨ InBlock r base 4 := by
  intro r hr
  simp only [progNatSqrt, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | (rfl | rfl | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progNatSqrt`. -/
def costNatSqrt (n : ℕ) : ℕ :=
  60 * (n.size + 4) ^ 3

theorem progNatSqrt_spec (nReg dst base n : ℕ) :
    DetSpec (progNatSqrt nReg dst base)
      (fun env => env nReg = valOfNat n)
      (fun _ env' => env' dst = valOfNat (Nat.sqrt n))
      (fun _ => costNatSqrt n) := by
  unfold progNatSqrt
  set rN := base
  set rLo := base + 1
  set rHi := base + 2
  set rMid := base + 3
  set s := n.size + 4
  have hs_n : n.size ≤ s - 4 := by omega
  have hs_def : s = n.size + 4 := rfl
  have hs_n1 : (n + 1).size ≤ n.size + 1 := nat_size_succ_le n
  set cond : Expr := eLt (.add (.var rLo) (.const 1)) (.var rHi)
  set Inv : (ℕ → Val) → Prop := fun env =>
    ∃ lo hi : ℕ, env rN = valOfNat n ∧ env rLo = valOfNat lo ∧ env rHi = valOfNat hi ∧
      lo < hi ∧ hi ≤ n + 1 ∧ lo * lo ≤ n ∧ n < hi * hi
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env rLo), natOfVal (env rHi) with
    | some lo, some hi => (hi - lo - 1).size
    | _, _ => 0
  have hCondEval : ∀ env lo hi, env rLo = valOfNat lo → env rHi = valOfNat hi →
      lo < hi → hi ≤ n + 1 →
      (evalExpr env cond).1 = .int (if lo + 1 < hi then 1 else 0) ∧
      (evalExpr env cond).2 ≤ 8 * s := by
    intro env lo hi hlo hhi hlt hle
    have h1 : (1 : ℕ).size = 1 := nat_size_one
    have hlo_s : lo.size ≤ n.size := nat_size_mono (by omega)
    have hhi_s : hi.size ≤ n.size + 1 := le_trans (nat_size_mono hle) hs_n1
    have hlo1_s : (lo + 1).size ≤ n.size + 1 := le_trans (nat_size_mono (by omega : lo + 1 ≤ n + 1)) hs_n1
    have hlo2_s : (lo + 2).size ≤ n.size + 2 :=
      le_trans (nat_size_succ_le (lo + 1)) (by omega)
    simp only [cond, eLt, evalExpr, hlo, hhi, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
      Int.natAbs_one, int_natAbs_natCast_add_one, h1]
    constructor
    · have hiff : ((lo : ℤ) + 1 + 1 ≤ (hi : ℤ)) ↔ lo + 1 < hi := by omega
      by_cases hc : lo + 1 < hi
      · rw [if_pos hc, if_pos (hiff.2 hc)]
      · rw [if_neg hc, if_neg (fun h => hc (hiff.1 h))]
    · have hna2 : ((lo : ℤ) + 1 + 1).natAbs = lo + 2 := by
        rw [show (lo : ℤ) + 1 + 1 = ((lo + 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      rw [hna2]
      omega
  have hBody : DetSpec
      (.assign rMid (.div (.add (.var rLo) (.var rHi)) (.const 2)) ;;
       .ite (.le (.mul (.var rMid) (.var rMid)) (.var rN))
         (.assign rLo (.var rMid))
         (.assign rHi (.var rMid)))
      (fun env => Inv env ∧ (evalExpr env cond).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => 6 * s * s + 16 * s) := by
    intro env ⟨⟨lo, hi, hN, hlo, hhi, hlt, hle, hlo2, hhi2⟩, hct⟩
    obtain ⟨hce, _⟩ := hCondEval env lo hi hlo hhi hlt hle
    rw [hce] at hct
    have hgap : lo + 1 < hi := by
      by_contra hng; rw [if_neg hng] at hct; simp at hct
    set mid := (lo + hi) / 2
    have hmid_lo : lo < mid := by omega
    have hmid_hi : mid < hi := by omega
    have hmid_le : mid ≤ n := by omega
    have hmid_s : mid.size ≤ n.size := nat_size_mono hmid_le
    have hsum_s : (lo + hi).size ≤ n.size + 2 := by
      have h1 : lo + hi ≤ 2 * (n + 1) := by omega
      exact le_trans (nat_size_mono h1) (le_trans (nat_size_two_mul_le (n + 1)) (by omega))
    have h1Mid : DetSpec (.assign rMid (.div (.add (.var rLo) (.var rHi)) (.const 2)))
        (fun e => e rN = valOfNat n ∧ e rLo = valOfNat lo ∧ e rHi = valOfNat hi)
        (fun e e' => e' = envSet e rMid (valOfNat mid))
        (fun _ => 10 * s) := by
      refine detSpec_assign_const rMid _ _ (fun _ => valOfNat mid) (10 * s) ?_ ?_
      · intro e ⟨_, helo, hehi⟩
        simp only [evalExpr, helo, hehi, valOfNat]
        congr 1
      · intro e ⟨_, helo, hehi⟩
        have h2s : (2 : ℕ).size = 2 := nat_size_two
        have hlo_s : lo.size ≤ n.size := nat_size_mono (by omega)
        have hhi_s : hi.size ≤ n.size + 1 := le_trans (nat_size_mono hle) hs_n1
        simp only [evalExpr, helo, hehi, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
          int_natAbs_natCast_add]
        have h2na : (2 : ℤ).natAbs = 2 := by decide
        rw [h2na, h2s]
        omega
    set gExpr : Expr := .le (.mul (.var rMid) (.var rMid)) (.var rN)
    have hG : ∀ e, e rN = valOfNat n → e rMid = valOfNat mid →
        (evalExpr e gExpr).1 = .int (if mid * mid ≤ n then 1 else 0) ∧
        (evalExpr e gExpr).2 ≤ 5 * s * s + 3 * s := by
      intro e heN heMid
      have hsq_s : (mid * mid).size ≤ 2 * n.size := by
        have := nat_size_mul_le mid mid; omega
      simp only [gExpr, evalExpr, heN, heMid, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
        int_natAbs_natCast_mul]
      constructor
      · have hiff : ((mid : ℤ) * (mid : ℤ) ≤ (n : ℤ)) ↔ mid * mid ≤ n := by exact_mod_cast Iff.rfl
        by_cases hc : mid * mid ≤ n
        · rw [if_pos hc, if_pos (hiff.2 hc)]
        · rw [if_neg hc, if_neg (fun h => hc (hiff.1 h))]
      · have : mid.size + 2 ≤ s := by omega
        have : n.size + 2 ≤ s := by omega
        nlinarith
    set ItePre : (ℕ → Val) → Prop := fun e =>
      e rN = valOfNat n ∧ e rLo = valOfNat lo ∧ e rHi = valOfNat hi ∧ e rMid = valOfNat mid
    have hIte : DetSpec (.ite gExpr (.assign rLo (.var rMid)) (.assign rHi (.var rMid)))
        ItePre (fun _ env' => Inv env' ∧ V env' < V env)
        (fun _ => (5 * s * s + 3 * s) + max s s) := by
      refine detSpec_ite_const (fun e hP => (hG e hP.1 hP.2.2.2).2) ?_ ?_
      · refine detSpec_weaken (detSpec_assign_const rLo (.var rMid) _ (fun _ => valOfNat mid) s
          (fun e hP => by simp [evalExpr, hP.1.2.2.2])
          (fun e hP => by simp [evalExpr, hP.1.2.2.2, valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨heN, helo, hehi, heMid⟩, hgt⟩ he' _
        obtain ⟨hge, _⟩ := hG e heN heMid
        rw [hge] at hgt
        have hsq : mid * mid ≤ n := by
          by_contra hc; rw [if_neg hc] at hgt; simp at hgt
        refine ⟨⟨mid, hi, ?_, ?_, ?_, hmid_hi, hle, hsq, hhi2⟩, ?_⟩
        · rw [he', envSet_ne _ (by omega)]; exact heN
        · rw [he', envSet_self]
        · rw [he', envSet_ne _ (by omega)]; exact hehi
        · simp only [V, he', envSet_self, envSet_ne _ (by omega : rHi ≠ rLo), hehi, hlo, hhi,
            natOfVal_valOfNat]
          have hsub : hi - mid - 1 ≤ (hi - lo - 1) / 2 := by omega
          exact lt_of_le_of_lt (nat_size_mono hsub) (nat_size_div_two_lt (by omega))
      · refine detSpec_weaken (detSpec_assign_const rHi (.var rMid) _ (fun _ => valOfNat mid) s
          (fun e hP => by simp [evalExpr, hP.1.2.2.2])
          (fun e hP => by simp [evalExpr, hP.1.2.2.2, valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨heN, helo, hehi, heMid⟩, hgf⟩ he' _
        obtain ⟨hge, _⟩ := hG e heN heMid
        rw [hge] at hgf
        have hsq : n < mid * mid := by
          by_contra hc
          have hle' : mid * mid ≤ n := Nat.le_of_not_lt hc
          rw [if_pos hle'] at hgf; simp at hgf
        refine ⟨⟨lo, mid, ?_, ?_, ?_, hmid_lo, by omega, hlo2, hsq⟩, ?_⟩
        · rw [he', envSet_ne _ (by omega)]; exact heN
        · rw [he', envSet_ne _ (by omega)]; exact helo
        · rw [he', envSet_self]
        · simp only [V, he', envSet_self, envSet_ne _ (by omega : rLo ≠ rHi), helo, hlo, hhi,
            natOfVal_valOfNat]
          have hsub : mid - lo - 1 ≤ (hi - lo - 1) / 2 := by omega
          exact lt_of_le_of_lt (nat_size_mono hsub) (nat_size_div_two_lt (by omega))
    have hSeq := detSpec_seq_const h1Mid hIte
      (fun e e₁ ⟨heN, helo, hehi⟩ he₁ _ => by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [he₁, envSet_ne _ (by omega)]; exact heN
        · rw [he₁, envSet_ne _ (by omega)]; exact helo
        · rw [he₁, envSet_ne _ (by omega)]; exact hehi
        · rw [he₁, envSet_self])
      (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    exact detSpec_weaken (B' := fun _ => 6 * s * s + 16 * s) hSeq
      (fun _ h => h) (fun _ _ _ hp _ => hp)
      (fun _ _ => by rw [max_self]; nlinarith) env ⟨hN, hlo, hhi⟩
  have hWhile := detSpec_while_const cond _ Inv V n.size (6 * s * s + 16 * s) (8 * s)
    (fun env ⟨lo, hi, _, hlo, hhi, hlt, hle, _, _⟩ => by
      simp only [V, hlo, hhi, natOfVal_valOfNat]
      exact nat_size_mono (by omega))
    hBody
    (fun env ⟨lo, hi, _, hlo, hhi, hlt, hle, _, _⟩ _ => (hCondEval env lo hi hlo hhi hlt hle).2)
    (fun env ⟨lo, hi, _, hlo, hhi, hlt, hle, _, _⟩ _ => (hCondEval env lo hi hlo hhi hlt hle).2)
  have h1 : DetSpec (.assign rN (.var nReg)) (fun env => env nReg = valOfNat n)
      (fun env env' => env' = envSet env rN (valOfNat n)) (fun _ => s) :=
    detSpec_assign_const rN (.var nReg) _ (fun _ => valOfNat n) s
      (fun env h => by simp [evalExpr, h])
      (fun env h => by simp [evalExpr, h, valOfNat]; omega)
  have h2 : DetSpec (.assign rLo (.const 0)) (fun env => env rN = valOfNat n)
      (fun env env' => env' = envSet env rLo (valOfNat 0)) (fun _ => 2) :=
    detSpec_assign_const rLo (.const 0) _ (fun _ => valOfNat 0) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have h3 : DetSpec (.assign rHi (.add (.var rN) (.const 1)))
      (fun env => env rN = valOfNat n ∧ env rLo = valOfNat 0)
      (fun env env' => env' = envSet env rHi (valOfNat (n + 1))) (fun _ => 3 * s) :=
    detSpec_assign_const rHi _ _ (fun _ => valOfNat (n + 1)) (3 * s)
      (fun env ⟨hN, _⟩ => by simp [evalExpr, hN, valOfNat])
      (fun env ⟨hN, _⟩ => by
        have h1s : (1 : ℕ).size = 1 := nat_size_one
        simp only [evalExpr, hN, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one, h1s]
        omega)
  have hFin : DetSpec (.assign dst (.var rLo))
      (fun env => Inv env ∧ (evalExpr env cond).1.toBool = false)
      (fun _ env' => env' dst = valOfNat (Nat.sqrt n)) (fun _ => s) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rLo) _ (fun _ => valOfNat (Nat.sqrt n)) s
      ?_ ?_) (fun _ h => h) (fun _ env' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
    · intro env ⟨⟨lo, hi, _, hlo, hhi, hlt, hle, hlo2, hhi2⟩, hf⟩
      obtain ⟨hce, _⟩ := hCondEval env lo hi hlo hhi hlt hle
      rw [hce] at hf
      have hng : ¬ lo + 1 < hi := by
        intro hc; rw [if_pos hc] at hf; simp at hf
      have hhi_eq : hi = lo + 1 := by omega
      rw [hhi_eq] at hhi2
      have hsq : lo = Nat.sqrt n := Nat.eq_sqrt.mpr ⟨hlo2, hhi2⟩
      simp [evalExpr, hlo, hsq]
    · intro env ⟨⟨lo, hi, _, hlo, _, hlt, hle, _, _⟩, _⟩
      have hlo_s : lo.size ≤ n.size := nat_size_mono (by omega)
      simp [evalExpr, hlo, valOfNat]
      omega
  have hWFin := detSpec_seq_const hWhile hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h3W := detSpec_seq_const h3 hWFin
    (fun env env₁ ⟨hN, hlo⟩ he₁ _ => by
      refine ⟨0, n + 1, ?_, ?_, ?_, by omega, le_rfl, by simp, ?_⟩
      · rw [he₁, envSet_ne _ (by omega)]; exact hN
      · rw [he₁, envSet_ne _ (by omega)]; exact hlo
      · rw [he₁, envSet_self]
      · nlinarith)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const h2 h3W
    (fun env env₁ hN he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hN, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const h1 h23
    (fun env env₁ _ he₁ _ => by rw [he₁, envSet_self])
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costNatSqrt
  have hs4 : 4 ≤ s := by omega
  have hns : n.size ≤ s := by omega
  have hsp : (n.size + 4) ^ 3 = s ^ 3 := rfl
  rw [hsp]
  nlinarith [sq_nonneg s]

/-! ### `progNatPow`: exact exponentiation by squaring -/

/-- Binary exponentiation computing `a ^ b`. Uses 3 scratch registers `[base, base + 3)`. -/
def progNatPow (aReg bReg dst base : ℕ) : DetProg :=
  let rRes := base
  let rCur := base + 1
  let rExp := base + 2
  .assign rCur (.var aReg) ;;
  .assign rExp (.var bReg) ;;
  .assign rRes (.const 1) ;;
  .while (.var rExp) (
    .ite (.mod (.var rExp) (.const 2))
      (.assign rRes (.mul (.var rRes) (.var rCur)))
      .skip ;;
    .assign rExp (.div (.var rExp) (.const 2)) ;;
    .ite (.var rExp)
      (.assign rCur (.mul (.var rCur) (.var rCur)))
      .skip
  ) ;;
  .assign dst (.var rRes)

lemma progNatPow_mods (aReg bReg dst base : ℕ) :
    ∀ r ∈ (progNatPow aReg bReg dst base).mods, r = dst ∨ InBlock r base 3 := by
  intro r hr
  simp only [progNatPow, Stmt.mods, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
    or_false] at hr
  rcases hr with rfl | rfl | rfl | (rfl | rfl | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progNatPow`. -/
def costNatPow (a b : ℕ) : ℕ :=
  30 * (b.size + 1) * ((a ^ b).size + a.size + b.size + 4) ^ 2

theorem progNatPow_spec (aReg bReg dst base a b : ℕ) (hb : OutBlock bReg base 3) :
    DetSpec (progNatPow aReg bReg dst base)
      (fun env => env aReg = valOfNat a ∧ env bReg = valOfNat b)
      (fun _ env' => env' dst = valOfNat (a ^ b))
      (fun _ => costNatPow a b) := by
  unfold progNatPow
  set rRes := base
  set rCur := base + 1
  set rExp := base + 2
  set M := (a ^ b).size + a.size + b.size + 4
  have hM4 : 4 ≤ M := by omega
  have hb_ne_cur : bReg ≠ rCur := outBlock_ne_inBlock hb ⟨by omega, by omega⟩
  set Inv : (ℕ → Val) → Prop := fun env =>
    ∃ res cur exp : ℕ,
      env rRes = valOfNat res ∧ env rCur = valOfNat cur ∧ env rExp = valOfNat exp ∧
      res * cur ^ exp = a ^ b ∧
      res ≤ max 1 (a ^ b) ∧
      (0 < exp → cur ≤ max 1 (a ^ b)) ∧
      (a = 0 → cur = 0) ∧
      (1 ≤ a → 1 ≤ res ∧ 1 ≤ cur) ∧
      exp ≤ b
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env rExp) with
    | some e => e.size
    | none => 0
  have hMaxSize : (max 1 (a ^ b)).size ≤ (a ^ b).size + 1 := by
    have h1 : (1 : ℕ).size = 1 := nat_size_one
    rcases le_total 1 (a ^ b) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h, h1]; omega
  have hBody : DetSpec
      (.ite (.mod (.var rExp) (.const 2))
        (.assign rRes (.mul (.var rRes) (.var rCur)))
        .skip ;;
       .assign rExp (.div (.var rExp) (.const 2)) ;;
       .ite (.var rExp)
         (.assign rCur (.mul (.var rCur) (.var rCur)))
         .skip)
      (fun env => Inv env ∧ (evalExpr env (.var rExp)).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => 12 * M * M) := by
    intro env ⟨⟨res, cur, exp, hRes, hCur, hExp, hEq, hResLe, hCurLe, ha0, ha1, hExpLe⟩, hct⟩
    have hexp_pos : 0 < exp := by
      simp [evalExpr, hExp, valOfNat] at hct
      omega
    have hcur_le : cur ≤ max 1 (a ^ b) := hCurLe hexp_pos
    have hres_s : res.size ≤ (a ^ b).size + 1 := le_trans (nat_size_mono hResLe) hMaxSize
    have hcur_s : cur.size ≤ (a ^ b).size + 1 := le_trans (nat_size_mono hcur_le) hMaxSize
    have hexp_s : exp.size ≤ b.size := nat_size_mono hExpLe
    set res₁ := if exp % 2 = 1 then res * cur else res
    set exp₁ := exp / 2
    set cur₁ := if 0 < exp₁ then cur * cur else cur
    have hModEval : ∀ e, e rExp = valOfNat exp →
        (evalExpr e (.mod (.var rExp) (.const 2))).1 = valOfNat (exp % 2) ∧
        (evalExpr e (.mod (.var rExp) (.const 2))).2 ≤ 5 * M := by
      intro e he
      have h2s : (2 : ℕ).size = 2 := nat_size_two
      simp only [evalExpr, he, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
      constructor
      · congr 1
      · have h2na : (2 : ℤ).natAbs = 2 := by decide
        rw [h2na, h2s]; omega
    have hRes1_le : res₁ ≤ max 1 (a ^ b) := by
      dsimp only [res₁]
      split_ifs with hodd
      · by_cases ha : a = 0
        · rw [ha0 ha, mul_zero]; exact Nat.zero_le _
        · have hge1 : 1 ≤ a := by omega
          have ⟨_, hc1⟩ := ha1 hge1
          have hpow : cur ≤ cur ^ exp := by
            calc cur = cur ^ 1 := (pow_one cur).symm
              _ ≤ cur ^ exp := Nat.pow_le_pow_right hc1 hexp_pos
          calc res * cur ≤ res * cur ^ exp := Nat.mul_le_mul_left res hpow
            _ = a ^ b := hEq
            _ ≤ max 1 (a ^ b) := le_max_right _ _
      · exact hResLe
    have hStep1 : DetSpec
        (.ite (.mod (.var rExp) (.const 2))
          (.assign rRes (.mul (.var rRes) (.var rCur)))
          .skip)
        (fun e => e rRes = valOfNat res ∧ e rCur = valOfNat cur ∧ e rExp = valOfNat exp)
        (fun e e' => e' rRes = valOfNat res₁ ∧ e' rCur = valOfNat cur ∧ e' rExp = valOfNat exp)
        (fun _ => 5 * M + max (4 * M * M) 1) := by
      refine detSpec_ite_const (fun e hP => (hModEval e hP.2.2).2) ?_ ?_
      · refine detSpec_weaken (detSpec_assign_const rRes (.mul (.var rRes) (.var rCur)) _
          (fun _ => valOfNat (res * cur)) (4 * M * M)
          (fun e hP => by
            simp only [evalExpr, hP.1.1, hP.1.2.1, valOfNat]; congr 1)
          (fun e hP => by
            simp only [evalExpr, hP.1.1, hP.1.2.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
            have : res.size + 2 ≤ M := by omega
            have : cur.size + 2 ≤ M := by omega
            nlinarith))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨heRes, heCur, heExp⟩, hmt⟩ he' _
        obtain ⟨hme, _⟩ := hModEval e heExp
        rw [hme] at hmt
        have hodd : exp % 2 = 1 := by
          simp [valOfNat] at hmt; omega
        refine ⟨?_, ?_, ?_⟩
        · rw [he', envSet_self]; simp [res₁, hodd]
        · rw [he', envSet_ne _ (by omega)]; exact heCur
        · rw [he', envSet_ne _ (by omega)]; exact heExp
      · refine detSpec_weaken (detSpec_skip _) (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨heRes, heCur, heExp⟩, hmf⟩ he' _
        obtain ⟨hme, _⟩ := hModEval e heExp
        rw [hme] at hmf
        have heven : exp % 2 ≠ 1 := by
          simp [valOfNat] at hmf; omega
        rw [he']
        exact ⟨by simp [res₁, heven, heRes], heCur, heExp⟩
    have hStep2 : DetSpec (.assign rExp (.div (.var rExp) (.const 2)))
        (fun e => e rRes = valOfNat res₁ ∧ e rCur = valOfNat cur ∧ e rExp = valOfNat exp)
        (fun e e' => e' rRes = valOfNat res₁ ∧ e' rCur = valOfNat cur ∧ e' rExp = valOfNat exp₁)
        (fun _ => 5 * M) := by
      refine detSpec_weaken (detSpec_assign_const rExp _ _ (fun _ => valOfNat exp₁) (5 * M)
        (fun e hP => by simp only [evalExpr, hP.2.2, valOfNat]; congr 1)
        (fun e hP => by
          have h2s : (2 : ℕ).size = 2 := nat_size_two
          have h2na : (2 : ℤ).natAbs = 2 := by decide
          simp only [evalExpr, hP.2.2, valOfNat, Val.bitLen_int, Int.natAbs_natCast, h2na, h2s]
          omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨h1, h2, _⟩ he' _
      exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
             by rw [he', envSet_ne _ (by omega)]; exact h2,
             by rw [he', envSet_self]⟩
    have hStep3 : DetSpec
        (.ite (.var rExp) (.assign rCur (.mul (.var rCur) (.var rCur))) .skip)
        (fun e => e rRes = valOfNat res₁ ∧ e rCur = valOfNat cur ∧ e rExp = valOfNat exp₁)
        (fun e e' => e' rRes = valOfNat res₁ ∧ e' rCur = valOfNat cur₁ ∧ e' rExp = valOfNat exp₁)
        (fun _ => M + max (4 * M * M) 1) := by
      refine detSpec_ite_const (fun e hP => by
        have : exp₁.size ≤ b.size := nat_size_mono (le_trans (Nat.div_le_self _ _) hExpLe)
        simp [evalExpr, hP.2.2, valOfNat]; omega) ?_ ?_
      · refine detSpec_weaken (detSpec_assign_const rCur (.mul (.var rCur) (.var rCur)) _
          (fun _ => valOfNat (cur * cur)) (4 * M * M)
          (fun e hP => by
            simp only [evalExpr, hP.1.2.1, valOfNat]; congr 1)
          (fun e hP => by
            simp only [evalExpr, hP.1.2.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
            have : cur.size + 2 ≤ M := by omega
            nlinarith))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨heRes, heCur, heExp⟩, hgt⟩ he' _
        have hpos1 : 0 < exp₁ := by simp [evalExpr, heExp, valOfNat] at hgt; omega
        exact ⟨by rw [he', envSet_ne _ (by omega)]; exact heRes,
               by rw [he', envSet_self]; simp [cur₁, hpos1],
               by rw [he', envSet_ne _ (by omega)]; exact heExp⟩
      · refine detSpec_weaken (detSpec_skip _) (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨heRes, heCur, heExp⟩, hgf⟩ he' _
        have hz1 : ¬ 0 < exp₁ := by simp [evalExpr, heExp, valOfNat] at hgf; omega
        rw [he']
        exact ⟨heRes, by simp [cur₁, hz1, heCur], heExp⟩
    have hEq1 : res₁ * cur₁ ^ exp₁ = a ^ b := by
      have hdiv : exp = 2 * exp₁ + exp % 2 := by omega
      by_cases hpos1 : 0 < exp₁
      · have hcur1 : cur₁ = cur * cur := by simp [cur₁, hpos1]
        rw [hcur1]
        have hpow : (cur * cur) ^ exp₁ = cur ^ (2 * exp₁) := by
          rw [← sq, ← pow_mul]
        rw [hpow]
        by_cases hodd : exp % 2 = 1
        · have hres1 : res₁ = res * cur := by simp [res₁, hodd]
          rw [hres1, mul_assoc, ← pow_succ', show 2 * exp₁ + 1 = exp by omega]
          exact hEq
        · have hmod0 : exp % 2 = 0 := by omega
          have hres1 : res₁ = res := by simp [res₁, hodd]
          rw [hres1, show 2 * exp₁ = exp by omega]
          exact hEq
      · have hz1 : exp₁ = 0 := by omega
        have hexp1 : exp = 1 := by omega
        have hodd : exp % 2 = 1 := by omega
        have hres1 : res₁ = res * cur := by simp [res₁, hodd]
        rw [hz1, pow_zero, mul_one, hres1]
        simpa [hexp1] using hEq
    have hCur1_le : 0 < exp₁ → cur₁ ≤ max 1 (a ^ b) := by
      intro hpos1
      have hcur1 : cur₁ = cur * cur := by simp [cur₁, hpos1]
      rw [hcur1]
      by_cases ha : a = 0
      · rw [ha0 ha, mul_zero]; exact Nat.zero_le _
      · have hge1 : 1 ≤ a := by omega
        have ⟨hr1, hc1⟩ := ha1 hge1
        have h2le : 2 ≤ exp := by omega
        calc cur * cur = cur ^ 2 := (sq cur).symm
          _ ≤ cur ^ exp := Nat.pow_le_pow_right hc1 h2le
          _ ≤ res * cur ^ exp := Nat.le_mul_of_pos_left _ hr1
          _ = a ^ b := hEq
          _ ≤ max 1 (a ^ b) := le_max_right _ _
    have ha0' : a = 0 → cur₁ = 0 := by
      intro ha
      dsimp only [cur₁]
      split_ifs <;> simp [ha0 ha]
    have ha1' : 1 ≤ a → 1 ≤ res₁ ∧ 1 ≤ cur₁ := by
      intro hge1
      have ⟨hr1, hc1⟩ := ha1 hge1
      constructor
      · dsimp only [res₁]
        split_ifs
        · exact Nat.mul_pos hr1 hc1
        · exact hr1
      · dsimp only [cur₁]
        split_ifs
        · exact Nat.mul_pos hc1 hc1
        · exact hc1
    have h23 := detSpec_seq_const hStep2 hStep3
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    have h123 : DetSpec _ _ (fun _ env' => Inv env' ∧ V env' < V env) _ :=
      detSpec_seq_const hStep1 h23
        (fun _ _ _ hp _ => hp) (fun _ _ e₂ _ _ ⟨h1, h2, h3⟩ _ _ => by
          refine ⟨⟨res₁, cur₁, exp₁, h1, h2, h3, hEq1, hRes1_le, hCur1_le, ha0', ha1', by omega⟩, ?_⟩
          simp only [V, h3, hExp, natOfVal_valOfNat]
          exact nat_size_div_two_lt hexp_pos)
    exact detSpec_weaken (B' := fun _ => 12 * M * M) h123 (fun _ h => h) (fun _ _ _ hp _ => hp)
      (fun _ _ => by
        have hm1 : max (4 * M * M) 1 = 4 * M * M := max_eq_left (by nlinarith)
        rw [hm1]; nlinarith) env ⟨hRes, hCur, hExp⟩
  have hWhile := detSpec_while_const (.var rExp) _ Inv V b.size (12 * M * M) M
    (fun env ⟨_, _, exp, _, _, hExp, _, _, _, _, _, hExpLe⟩ => by
      simp only [V, hExp, natOfVal_valOfNat]; exact nat_size_mono hExpLe)
    hBody
    (fun env ⟨_, _, exp, _, _, hExp, _, _, _, _, _, hExpLe⟩ _ => by
      have := nat_size_mono hExpLe; simp [evalExpr, hExp, valOfNat]; omega)
    (fun env ⟨_, _, exp, _, _, hExp, _, _, _, _, _, hExpLe⟩ _ => by
      have := nat_size_mono hExpLe; simp [evalExpr, hExp, valOfNat]; omega)
  have hInit1 : DetSpec (.assign rCur (.var aReg))
      (fun env => env aReg = valOfNat a ∧ env bReg = valOfNat b)
      (fun env env' => env' = envSet env rCur (valOfNat a)) (fun _ => M) :=
    detSpec_assign_const rCur (.var aReg) _ (fun _ => valOfNat a) M
      (fun env h => by simp [evalExpr, h.1])
      (fun env h => by simp [evalExpr, h.1, valOfNat]; omega)
  have hInit2 : DetSpec (.assign rExp (.var bReg))
      (fun env => env rCur = valOfNat a ∧ env bReg = valOfNat b)
      (fun env env' => env' = envSet env rExp (valOfNat b)) (fun _ => M) :=
    detSpec_assign_const rExp (.var bReg) _ (fun _ => valOfNat b) M
      (fun env h => by simp [evalExpr, h.2])
      (fun env h => by simp [evalExpr, h.2, valOfNat]; omega)
  have hInit3 : DetSpec (.assign rRes (.const 1))
      (fun env => env rCur = valOfNat a ∧ env rExp = valOfNat b)
      (fun env env' => env' = envSet env rRes (valOfNat 1)) (fun _ => 3) :=
    detSpec_assign_const rRes (.const 1) _ (fun _ => valOfNat 1) 3
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one])
  have hFin : DetSpec (.assign dst (.var rRes))
      (fun env => Inv env ∧ (evalExpr env (.var rExp)).1.toBool = false)
      (fun _ env' => env' dst = valOfNat (a ^ b)) (fun _ => M) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rRes) _ (fun _ => valOfNat (a ^ b)) M
      ?_ ?_) (fun _ h => h) (fun _ env' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
    · intro env ⟨⟨res, cur, exp, hRes, _, hExp, hEq, _, _, _, _, _⟩, hf⟩
      have hexp0 : exp = 0 := by simp [evalExpr, hExp, valOfNat] at hf; omega
      subst hexp0
      simp only [pow_zero, mul_one] at hEq
      simp [evalExpr, hRes, hEq]
    · intro env ⟨⟨res, _, _, hRes, _, _, _, hResLe, _, _, _, _⟩, _⟩
      have := le_trans (nat_size_mono hResLe) hMaxSize
      simp [evalExpr, hRes, valOfNat]
      omega
  have hWFin := detSpec_seq_const hWhile hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h3W := detSpec_seq_const hInit3 hWFin
    (fun env env₁ ⟨hCur, hExp⟩ he₁ _ => by
      refine ⟨1, a, b, ?_, ?_, ?_, by simp, le_max_left _ _, ?_, fun h => h, fun h => ⟨le_rfl, h⟩,
        le_rfl⟩
      · rw [he₁, envSet_self]
      · rw [he₁, envSet_ne _ (by omega)]; exact hCur
      · rw [he₁, envSet_ne _ (by omega)]; exact hExp
      · intro hbpos
        by_cases ha : a = 0
        · rw [ha]; exact Nat.zero_le _
        · exact le_trans (Nat.le_self_pow (by omega) a) (le_max_right _ _))
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hInit2 h3W
    (fun env env₁ ⟨hCur, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hCur,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hInit1 h23
    (fun env env₁ ⟨_, hB⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ hb_ne_cur]; exact hB⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costNatPow
  have hMp : ((a ^ b).size + a.size + b.size + 4) ^ 2 = M ^ 2 := rfl
  have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
  have hbM : b.size * M ≤ b.size * M ^ 2 := Nat.mul_le_mul_left _ hM2
  rw [hMp]
  nlinarith

/-! ### `progBitLen`, `progLog2`, and `progClog2` -/

/-- Exact binary bit length computing `CompilerMath.bitLen n = n.size`.
Uses 2 scratch registers `[base, base + 2)`. -/
def progBitLen (nReg dst base : ℕ) : DetProg :=
  let rX := base
  let rC := base + 1
  .assign rX (.var nReg) ;;
  .assign rC (.const 0) ;;
  .while (.var rX) (
    .assign rX (.shiftR (.var rX) (.const 1)) ;;
    .assign rC (.add (.var rC) (.const 1))
  ) ;;
  .assign dst (.var rC)

lemma progBitLen_mods (nReg dst base : ℕ) :
    ∀ r ∈ (progBitLen nReg dst base).mods, r = dst ∨ InBlock r base 2 := by
  intro r hr
  simp only [progBitLen, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | (rfl | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progBitLen`. -/
def costBitLen (n : ℕ) : ℕ :=
  12 * (n.size + 4) ^ 2

theorem progBitLen_spec (nReg dst base n : ℕ) :
    DetSpec (progBitLen nReg dst base)
      (fun env => env nReg = valOfNat n)
      (fun _ env' => env' dst = valOfNat (CompilerMath.bitLen n))
      (fun _ => costBitLen n) := by
  unfold progBitLen
  set rX := base
  set rC := base + 1
  set s := n.size + 4
  set Inv : (ℕ → Val) → Prop := fun env =>
    ∃ x c : ℕ, env rX = valOfNat x ∧ env rC = valOfNat c ∧ c + x.size = n.size ∧ x ≤ n
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env rX) with
    | some x => x.size
    | none => 0
  have hBody : DetSpec
      (.assign rX (.shiftR (.var rX) (.const 1)) ;;
       .assign rC (.add (.var rC) (.const 1)))
      (fun env => Inv env ∧ (evalExpr env (.var rX)).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => 7 * s) := by
    intro env ⟨⟨x, c, hX, hC, hSum, hLe⟩, hct⟩
    have hxpos : 0 < x := by simp [evalExpr, hX, valOfNat] at hct; omega
    have hxs : x.size ≤ n.size := nat_size_mono hLe
    have hcs : c.size ≤ n.size := le_trans (nat_size_le_self c) (by omega)
    have h1 : DetSpec (.assign rX (.shiftR (.var rX) (.const 1)))
        (fun e => e rX = valOfNat x ∧ e rC = valOfNat c)
        (fun e e' => e' = envSet e rX (valOfNat (x / 2)))
        (fun _ => 3 * s) :=
      detSpec_assign_const rX _ _ (fun _ => valOfNat (x / 2)) (3 * s)
        (fun e ⟨heX, _⟩ => by
          simp only [evalExpr, heX, valOfNat, Int.toNat_one, pow_one]
          congr 1)
        (fun e ⟨heX, _⟩ => by
          have h1s : (1 : ℕ).size = 1 := nat_size_one
          simp only [evalExpr, heX, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one, h1s]
          omega)
    have h2 : DetSpec (.assign rC (.add (.var rC) (.const 1)))
        (fun e => e rX = valOfNat (x / 2) ∧ e rC = valOfNat c)
        (fun e e' => e' = envSet e rC (valOfNat (c + 1)))
        (fun _ => 3 * s) :=
      detSpec_assign_const rC _ _ (fun _ => valOfNat (c + 1)) (3 * s)
        (fun e ⟨_, heC⟩ => by simp [evalExpr, heC, valOfNat])
        (fun e ⟨_, heC⟩ => by
          have h1s : (1 : ℕ).size = 1 := nat_size_one
          simp only [evalExpr, heC, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one, h1s]
          omega)
    have hSeq : DetSpec _ _ (fun _ env' => Inv env' ∧ V env' < V env) _ :=
      detSpec_seq_const h1 h2
        (fun e e₁ ⟨_, heC⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
          by rw [he₁, envSet_ne _ (by omega)]; exact heC⟩)
        (fun e e₁ e₂ _ he₁ he₂ _ _ => by
          refine ⟨⟨x / 2, c + 1, ?_, ?_, ?_, by omega⟩, ?_⟩
          · rw [he₂, envSet_ne _ (by omega), he₁, envSet_self]
          · rw [he₂, envSet_self]
          · rw [nat_size_div_two]
            have := nat_size_pos hxpos
            omega
          · simp only [V, he₂, envSet_ne _ (by omega : rX ≠ rC), he₁, envSet_self, hX,
              natOfVal_valOfNat]
            exact nat_size_div_two_lt hxpos)
    exact detSpec_weaken (B' := fun _ => 7 * s) hSeq (fun _ h => h) (fun _ _ _ hp _ => hp)
      (fun _ _ => by omega) env ⟨hX, hC⟩
  have hWhile := detSpec_while_const (.var rX) _ Inv V n.size (7 * s) s
    (fun env ⟨x, _, hX, _, _, hLe⟩ => by simp [V, hX]; exact nat_size_mono hLe)
    hBody
    (fun env ⟨x, _, hX, _, _, hLe⟩ _ => by
      have := nat_size_mono hLe; simp [evalExpr, hX, valOfNat]; omega)
    (fun env ⟨x, _, hX, _, _, hLe⟩ _ => by
      have := nat_size_mono hLe; simp [evalExpr, hX, valOfNat]; omega)
  have hI1 : DetSpec (.assign rX (.var nReg)) (fun env => env nReg = valOfNat n)
      (fun env env' => env' = envSet env rX (valOfNat n)) (fun _ => s) :=
    detSpec_assign_const rX (.var nReg) _ (fun _ => valOfNat n) s
      (fun env h => by simp [evalExpr, h])
      (fun env h => by simp [evalExpr, h, valOfNat]; omega)
  have hI2 : DetSpec (.assign rC (.const 0)) (fun env => env rX = valOfNat n)
      (fun env env' => env' = envSet env rC (valOfNat 0)) (fun _ => 2) :=
    detSpec_assign_const rC (.const 0) _ (fun _ => valOfNat 0) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hFin : DetSpec (.assign dst (.var rC))
      (fun env => Inv env ∧ (evalExpr env (.var rX)).1.toBool = false)
      (fun _ env' => env' dst = valOfNat (CompilerMath.bitLen n)) (fun _ => s) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rC) _
      (fun _ => valOfNat (CompilerMath.bitLen n)) s ?_ ?_)
      (fun _ h => h) (fun _ env' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
    · intro env ⟨⟨x, c, hX, hC, hSum, _⟩, hf⟩
      have hx0 : x = 0 := by simp [evalExpr, hX, valOfNat] at hf; omega
      subst hx0
      simp only [Nat.size_zero, add_zero] at hSum
      rw [← nat_size_eq_bitLen]
      simp [evalExpr, hC, hSum]
    · intro env ⟨⟨_, c, _, hC, hSum, _⟩, _⟩
      have hcs : c.size ≤ n.size := le_trans (nat_size_le_self c) (by omega)
      simp [evalExpr, hC, valOfNat]
      omega
  have hWFin := detSpec_seq_const hWhile hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h2W := detSpec_seq_const hI2 hWFin
    (fun env env₁ hX he₁ _ => ⟨n, 0, by rw [he₁, envSet_ne _ (by omega)]; exact hX,
      by rw [he₁, envSet_self], by omega, le_rfl⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h2W
    (fun env env₁ _ he₁ _ => by rw [he₁, envSet_self])
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costBitLen
  have hsp : (n.size + 4) ^ 2 = s ^ 2 := rfl
  have hs4 : 4 ≤ s := by omega
  have hns : n.size ≤ s := by omega
  rw [hsp]
  nlinarith

/-- Base-2 floor logarithm computing `Nat.log 2 n`. Uses 3 scratch registers `[base, base + 3)`. -/
def progLog2 (nReg dst base : ℕ) : DetProg :=
  let rB := base + 2
  progBitLen nReg rB base ;;
  .ite (.le (.const 1) (.var rB))
    (.assign rB (.sub (.var rB) (.const 1)))
    .skip ;;
  .assign dst (.var rB)

lemma progLog2_mods (nReg dst base : ℕ) :
    ∀ r ∈ (progLog2 nReg dst base).mods, r = dst ∨ InBlock r base 3 := by
  intro r hr
  simp only [progLog2, Stmt.mods, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
    or_false] at hr
  rcases hr with h | rfl | rfl
  · rcases progBitLen_mods nReg (base + 2) base r h with rfl | ⟨h1, h2⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨h1, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Bit-cost upper bound for `progLog2`. -/
def costLog2 (n : ℕ) : ℕ :=
  costBitLen n + 10 * (n.size + 4)

theorem progLog2_spec (nReg dst base n : ℕ) :
    DetSpec (progLog2 nReg dst base)
      (fun env => env nReg = valOfNat n)
      (fun _ env' => env' dst = valOfNat (Nat.log 2 n))
      (fun _ => costLog2 n) := by
  unfold progLog2
  set rB := base + 2
  set s := n.size + 4
  have hbs : (CompilerMath.bitLen n).size ≤ n.size := by
    rw [← nat_size_eq_bitLen]; exact nat_size_le_self _
  have h1 := progBitLen_spec nReg rB base n
  have hCond : ∀ e, e rB = valOfNat (CompilerMath.bitLen n) →
      (evalExpr e (.le (.const 1) (.var rB))).1 =
        .int (if 1 ≤ n.size then 1 else 0) ∧
      (evalExpr e (.le (.const 1) (.var rB))).2 ≤ 3 * s := by
    intro e he
    have h1s : (1 : ℕ).size = 1 := nat_size_one
    rw [← nat_size_eq_bitLen] at he
    simp only [evalExpr, he, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one, h1s]
    constructor
    · have hiff : (1 : ℤ) ≤ (n.size : ℤ) ↔ 1 ≤ n.size := by exact_mod_cast Iff.rfl
      by_cases h : 1 ≤ n.size
      · rw [if_pos h, if_pos (hiff.2 h)]
      · rw [if_neg h, if_neg (fun hc => h (hiff.1 hc))]
    · have := nat_size_le_self n.size; omega
  have h2 : DetSpec (.ite (.le (.const 1) (.var rB))
      (.assign rB (.sub (.var rB) (.const 1))) .skip)
      (fun e => e rB = valOfNat (CompilerMath.bitLen n))
      (fun _ e' => e' rB = valOfNat (Nat.log 2 n))
      (fun _ => 3 * s + max (3 * s) 1) := by
    refine detSpec_ite_const (fun e h => (hCond e h).2) ?_ ?_
    · refine detSpec_weaken (detSpec_assign_const rB (.sub (.var rB) (.const 1)) _
        (fun _ => valOfNat (Nat.log 2 n)) (3 * s) ?_ ?_)
        (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
      · intro e ⟨he, ht⟩
        obtain ⟨hce, _⟩ := hCond e he
        rw [hce] at ht
        have hge : 1 ≤ n.size := by by_contra h; rw [if_neg h] at ht; simp at ht
        rw [← nat_size_eq_bitLen] at he
        rw [nat_log_two_eq_size_sub_one]
        simp only [evalExpr, he, valOfNat]
        congr 1; omega
      · intro e ⟨he, _⟩
        have h1s : (1 : ℕ).size = 1 := nat_size_one
        rw [← nat_size_eq_bitLen] at he
        have := nat_size_le_self n.size
        simp only [evalExpr, he, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one, h1s]
        omega
    · refine detSpec_weaken (detSpec_skip _) (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨he, hf⟩ he' _
      obtain ⟨hce, _⟩ := hCond e he
      rw [hce] at hf
      have hz : n.size = 0 := by
        by_contra h
        have h1 : 1 ≤ n.size := by omega
        rw [if_pos h1] at hf; simp at hf
      rw [he', he, ← nat_size_eq_bitLen, nat_log_two_eq_size_sub_one, hz]
  have h3 : DetSpec (.assign dst (.var rB))
      (fun e => e rB = valOfNat (Nat.log 2 n))
      (fun _ e' => e' dst = valOfNat (Nat.log 2 n)) (fun _ => s) :=
    detSpec_weaken (detSpec_assign_const dst (.var rB) _ (fun _ => valOfNat (Nat.log 2 n)) s
      (fun e h => by simp [evalExpr, h])
      (fun e h => by
        rw [nat_log_two_eq_size_sub_one] at h
        have := le_trans (nat_size_le_self (n.size - 1)) (Nat.sub_le _ _)
        simp [evalExpr, h, valOfNat]; omega))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have h23 := detSpec_seq_const h2 h3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const h1 h23 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costLog2
  have : max (3 * s) 1 = 3 * s := max_eq_left (by omega)
  rw [this]
  omega

/-- Base-2 ceiling logarithm computing `Nat.clog 2 n`. Uses 3 scratch registers `[base, base + 3)`. -/
def progClog2 (nReg dst base : ℕ) : DetProg :=
  let rT := base + 2
  .assign rT (.var nReg) ;;
  .ite (.le (.const 1) (.var rT))
    (.assign rT (.sub (.var rT) (.const 1)))
    (.assign rT (.const 0)) ;;
  progBitLen rT dst base

lemma progClog2_mods (nReg dst base : ℕ) :
    ∀ r ∈ (progClog2 nReg dst base).mods, r = dst ∨ InBlock r base 3 := by
  intro r hr
  simp only [progClog2, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | (rfl | rfl) | h
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progBitLen_mods (base + 2) dst base r h with rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h1, by omega⟩

/-- Bit-cost upper bound for `progClog2`. -/
def costClog2 (n : ℕ) : ℕ :=
  costBitLen n + 10 * (n.size + 4)

theorem progClog2_spec (nReg dst base n : ℕ) :
    DetSpec (progClog2 nReg dst base)
      (fun env => env nReg = valOfNat n)
      (fun _ env' => env' dst = valOfNat (Nat.clog 2 n))
      (fun _ => costClog2 n) := by
  unfold progClog2
  set rT := base + 2
  set s := n.size + 4
  have h1 : DetSpec (.assign rT (.var nReg))
      (fun env => env nReg = valOfNat n)
      (fun _ env' => env' rT = valOfNat n) (fun _ => s) :=
    detSpec_weaken (detSpec_assign_const rT (.var nReg) _ (fun _ => valOfNat n) s
      (fun env h => by simp [evalExpr, h])
      (fun env h => by simp [evalExpr, h, valOfNat]; omega))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hCond : ∀ e, e rT = valOfNat n →
      (evalExpr e (.le (.const 1) (.var rT))).1 = .int (if 1 ≤ n then 1 else 0) ∧
      (evalExpr e (.le (.const 1) (.var rT))).2 ≤ 3 * s := by
    intro e he
    have h1s : (1 : ℕ).size = 1 := nat_size_one
    simp only [evalExpr, he, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one, h1s]
    constructor
    · have hiff : (1 : ℤ) ≤ (n : ℤ) ↔ 1 ≤ n := by exact_mod_cast Iff.rfl
      by_cases h : 1 ≤ n
      · rw [if_pos h, if_pos (hiff.2 h)]
      · rw [if_neg h, if_neg (fun hc => h (hiff.1 hc))]
    · omega
  have h2 : DetSpec (.ite (.le (.const 1) (.var rT))
      (.assign rT (.sub (.var rT) (.const 1))) (.assign rT (.const 0)))
      (fun e => e rT = valOfNat n)
      (fun _ e' => e' rT = valOfNat (n - 1))
      (fun _ => 3 * s + max (3 * s) 2) := by
    refine detSpec_ite_const (fun e h => (hCond e h).2) ?_ ?_
    · refine detSpec_weaken (detSpec_assign_const rT (.sub (.var rT) (.const 1)) _
        (fun _ => valOfNat (n - 1)) (3 * s) ?_ ?_)
        (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
      · intro e ⟨he, ht⟩
        obtain ⟨hce, _⟩ := hCond e he
        rw [hce] at ht
        have hge : 1 ≤ n := by by_contra h; rw [if_neg h] at ht; simp at ht
        simp only [evalExpr, he, valOfNat]; congr 1; omega
      · intro e ⟨he, _⟩
        have h1s : (1 : ℕ).size = 1 := nat_size_one
        simp only [evalExpr, he, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one, h1s]
        omega
    · refine detSpec_weaken (detSpec_assign_const rT (.const 0) _ (fun _ => valOfNat (n - 1)) 2
        ?_ (fun _ _ => by simp [evalExpr]))
        (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
      intro e ⟨he, hf⟩
      obtain ⟨hce, _⟩ := hCond e he
      rw [hce] at hf
      have hz : n = 0 := by
        by_contra h
        have h1 : 1 ≤ n := by omega
        rw [if_pos h1] at hf; simp at hf
      subst hz; rfl
  have h3 := progBitLen_spec rT dst base (n - 1)
  have h23 : DetSpec _ (fun e => e rT = valOfNat n)
      (fun _ env' => env' dst = valOfNat (Nat.clog 2 n)) _ :=
    detSpec_seq_const h2 h3 (fun _ _ _ hp _ => hp)
      (fun _ _ _ _ _ hp₂ _ _ => by
        rw [nat_clog_two_eq_size_pred, nat_size_eq_bitLen]; exact hp₂)
  have hAll := detSpec_seq_const h1 h23 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costClog2 costBitLen
  have hsp : s = n.size + 4 := rfl
  have hsz : (n - 1).size ≤ n.size := nat_size_mono (Nat.sub_le n 1)
  have hsq : ((n - 1).size + 4) ^ 2 ≤ (n.size + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hmax : max (3 * s) 2 = 3 * s := max_eq_left (by omega)
  rw [hmax, hsp]
  omega

/-! ### `ceilRoot` and `progCeilRoot`: least `d` with `n ≤ d ^ q` -/

private lemma ceilRoot_ex {n q : ℕ} (hq : 1 ≤ q) : ∃ d, n ≤ d ^ q :=
  ⟨n, by
    cases n with
    | zero => simp
    | succ m => exact Nat.le_self_pow (by omega) (m + 1)⟩

/-- Least natural number `d` with `n ≤ d ^ q` (defined as `0` when `q = 0`). -/
def ceilRoot (n q : ℕ) : ℕ :=
  if hq : 1 ≤ q then Nat.find (ceilRoot_ex (n := n) hq) else 0

lemma ceilRoot_zero (q : ℕ) : ceilRoot 0 q = 0 := by
  unfold ceilRoot
  split_ifs with hq
  · exact Nat.eq_zero_of_le_zero (Nat.find_min' (ceilRoot_ex (n := 0) hq) (Nat.zero_le _))
  · rfl

lemma le_ceilRoot_pow {n q : ℕ} (hq : 1 ≤ q) : n ≤ (ceilRoot n q) ^ q := by
  unfold ceilRoot
  rw [dif_pos hq]
  exact Nat.find_spec (ceilRoot_ex (n := n) hq)

lemma pow_lt_of_lt_ceilRoot {n q d : ℕ} (hq : 1 ≤ q) (hd : d < ceilRoot n q) : d ^ q < n := by
  unfold ceilRoot at hd
  rw [dif_pos hq] at hd
  exact Nat.lt_of_not_ge (Nat.find_min (ceilRoot_ex (n := n) hq) hd)

lemma eq_ceilRoot_of_bounds {n q d : ℕ} (hq : 1 ≤ q)
    (hhi : n ≤ d ^ q) (hlo : ∀ k < d, k ^ q < n) : d = ceilRoot n q := by
  apply le_antisymm
  · by_contra hlt
    have h := hlo (ceilRoot n q) (Nat.lt_of_not_ge hlt)
    have := le_ceilRoot_pow (n := n) hq
    omega
  · unfold ceilRoot
    rw [dif_pos hq]
    exact Nat.find_min' (ceilRoot_ex (n := n) hq) hhi

lemma ceilRoot_le {n q : ℕ} (hq : 1 ≤ q) : ceilRoot n q ≤ n := by
  unfold ceilRoot
  rw [dif_pos hq]
  apply Nat.find_min' (ceilRoot_ex (n := n) hq)
  cases n with
  | zero => simp
  | succ m => exact Nat.le_self_pow (by omega) (m + 1)

/-- Binary search for `ceilRoot n q` (least `d` with `n ≤ d ^ q`, for `1 ≤ q`).
Uses 9 scratch registers `[base, base + 9)`. -/
def progCeilRoot (nReg qReg dst base : ℕ) : DetProg :=
  let rN := base
  let rQ := base + 1
  let rLo := base + 2
  let rHi := base + 3
  let rMid := base + 4
  let rPow := base + 5
  .assign rN (.var nReg) ;;
  .assign rQ (.var qReg) ;;
  .ite (.var rN) (
    .assign rLo (.const 0) ;;
    .assign rHi (.var rN) ;;
    .while (eLt (.add (.var rLo) (.const 1)) (.var rHi)) (
      .assign rMid (.div (.add (.var rLo) (.var rHi)) (.const 2)) ;;
      progNatPow rMid rQ rPow (base + 6) ;;
      .ite (.le (.var rN) (.var rPow))
        (.assign rHi (.var rMid))
        (.assign rLo (.var rMid))
    ) ;;
    .assign dst (.var rHi)
  ) (
    .assign dst (.const 0)
  )

lemma progCeilRoot_mods (nReg qReg dst base : ℕ) :
    ∀ r ∈ (progCeilRoot nReg qReg dst base).mods, r = dst ∨ InBlock r base 9 := by
  intro r hr
  simp only [progCeilRoot, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | ((rfl | rfl | (rfl | h | rfl | rfl) | rfl) | rfl)
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progNatPow_mods (base + 4) (base + 1) (base + 5) (base + 6) r h with rfl | ⟨h1, h2⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- Bit-cost upper bound for `progCeilRoot`. -/
def costCeilRoot (n q : ℕ) : ℕ :=
  60 * (n.size + 1) * (q.size + 1) * (q * n.size + n.size + q.size + 5) ^ 2

theorem progCeilRoot_spec (nReg qReg dst base n q : ℕ)
    (hqReg : OutBlock qReg base 9) (hq : 1 ≤ q) :
    DetSpec (progCeilRoot nReg qReg dst base)
      (fun env => env nReg = valOfNat n ∧ env qReg = valOfNat q)
      (fun _ env' => env' dst = valOfNat (ceilRoot n q))
      (fun _ => costCeilRoot n q) := by
  unfold progCeilRoot
  set rN := base
  set rQ := base + 1
  set rLo := base + 2
  set rHi := base + 3
  set rMid := base + 4
  set rPow := base + 5
  set P := q * n.size + n.size + q.size + 5
  have hP5 : 5 ≤ P := by omega
  have hqReg_ne : qReg ≠ rN := outBlock_ne_inBlock hqReg ⟨by omega, by omega⟩
  have hInit1 : DetSpec (.assign rN (.var nReg))
      (fun env => env nReg = valOfNat n ∧ env qReg = valOfNat q)
      (fun env env' => env' = envSet env rN (valOfNat n)) (fun _ => P) :=
    detSpec_assign_const rN (.var nReg) _ (fun _ => valOfNat n) P
      (fun env h => by simp [evalExpr, h.1])
      (fun env h => by simp [evalExpr, h.1, valOfNat]; omega)
  have hInit2 : DetSpec (.assign rQ (.var qReg))
      (fun env => env rN = valOfNat n ∧ env qReg = valOfNat q)
      (fun env env' => env' = envSet env rQ (valOfNat q)) (fun _ => P) :=
    detSpec_assign_const rQ (.var qReg) _ (fun _ => valOfNat q) P
      (fun env h => by simp [evalExpr, h.2])
      (fun env h => by simp [evalExpr, h.2, valOfNat]; omega)
  set cond : Expr := eLt (.add (.var rLo) (.const 1)) (.var rHi)
  set Inv : (ℕ → Val) → Prop := fun env =>
    ∃ lo hi : ℕ, env rN = valOfNat n ∧ env rQ = valOfNat q ∧
      env rLo = valOfNat lo ∧ env rHi = valOfNat hi ∧
      lo < hi ∧ hi ≤ n ∧ lo ^ q < n ∧ n ≤ hi ^ q
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env rLo), natOfVal (env rHi) with
    | some lo, some hi => (hi - lo - 1).size
    | _, _ => 0
  have hCondEval : ∀ env lo hi, env rLo = valOfNat lo → env rHi = valOfNat hi →
      lo < hi → hi ≤ n →
      (evalExpr env cond).1 = .int (if lo + 1 < hi then 1 else 0) ∧
      (evalExpr env cond).2 ≤ 8 * P := by
    intro env lo hi hlo hhi hlt hle
    have h1s : (1 : ℕ).size = 1 := nat_size_one
    have hlo_s : lo.size ≤ n.size := nat_size_mono (by omega)
    have hhi_s : hi.size ≤ n.size := nat_size_mono hle
    have hlo1_s : (lo + 1).size ≤ n.size := nat_size_mono (by omega)
    have hlo2_s : (lo + 2).size ≤ n.size + 1 :=
      le_trans (nat_size_succ_le (lo + 1)) (by omega)
    simp only [cond, eLt, evalExpr, hlo, hhi, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
      Int.natAbs_one, int_natAbs_natCast_add_one, h1s]
    constructor
    · have hiff : ((lo : ℤ) + 1 + 1 ≤ (hi : ℤ)) ↔ lo + 1 < hi := by omega
      by_cases hc : lo + 1 < hi
      · rw [if_pos hc, if_pos (hiff.2 hc)]
      · rw [if_neg hc, if_neg (fun h => hc (hiff.1 h))]
    · have hna2 : ((lo : ℤ) + 1 + 1).natAbs = lo + 2 := by
        rw [show (lo : ℤ) + 1 + 1 = ((lo + 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      rw [hna2]; omega
  set Bstep : ℕ := 30 * (q.size + 1) * P ^ 2 + 16 * P
  have hBody : DetSpec
      (.assign rMid (.div (.add (.var rLo) (.var rHi)) (.const 2)) ;;
       progNatPow rMid rQ rPow (base + 6) ;;
       .ite (.le (.var rN) (.var rPow))
         (.assign rHi (.var rMid))
         (.assign rLo (.var rMid)))
      (fun env => Inv env ∧ (evalExpr env cond).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => Bstep) := by
    intro env ⟨⟨lo, hi, hN, hQ, hlo, hhi, hlt, hle, hloq, hhiq⟩, hct⟩
    obtain ⟨hce, _⟩ := hCondEval env lo hi hlo hhi hlt hle
    rw [hce] at hct
    have hgap : lo + 1 < hi := by
      by_contra hng; rw [if_neg hng] at hct; simp at hct
    set mid := (lo + hi) / 2
    have hmid_lo : lo < mid := by omega
    have hmid_hi : mid < hi := by omega
    have hmid_le : mid ≤ n := by omega
    have hmid_s : mid.size ≤ n.size := nat_size_mono hmid_le
    have hpow_s : (mid ^ q).size ≤ q * n.size + 1 := by
      have h1 := nat_size_pow_le mid q
      have h2 : q * mid.size ≤ q * n.size := Nat.mul_le_mul_left q hmid_s
      omega
    have hsum_s : (lo + hi).size ≤ n.size + 2 := by
      have h1 : lo + hi ≤ 2 * n := by omega
      exact le_trans (nat_size_mono h1) (le_trans (nat_size_two_mul_le n) (by omega))
    have h1Mid : DetSpec (.assign rMid (.div (.add (.var rLo) (.var rHi)) (.const 2)))
        (fun e => e rN = valOfNat n ∧ e rQ = valOfNat q ∧
          e rLo = valOfNat lo ∧ e rHi = valOfNat hi)
        (fun e e' => e' rN = valOfNat n ∧ e' rQ = valOfNat q ∧
          e' rLo = valOfNat lo ∧ e' rHi = valOfNat hi ∧ e' rMid = valOfNat mid)
        (fun _ => 10 * P) := by
      refine detSpec_weaken (detSpec_assign_const rMid _ _ (fun _ => valOfNat mid) (10 * P)
        (fun e hP => by simp only [evalExpr, hP.2.2.1, hP.2.2.2, valOfNat]; congr 1)
        (fun e hP => by
          have h2s : (2 : ℕ).size = 2 := nat_size_two
          have h2na : (2 : ℤ).natAbs = 2 := by decide
          have hlo_s : lo.size ≤ n.size := nat_size_mono (by omega)
          have hhi_s : hi.size ≤ n.size := nat_size_mono hle
          simp only [evalExpr, hP.2.2.1, hP.2.2.2, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
            int_natAbs_natCast_add, h2na, h2s]
          omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨h1, h2, h3, h4⟩ he' _
      exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
             by rw [he', envSet_ne _ (by omega)]; exact h2,
             by rw [he', envSet_ne _ (by omega)]; exact h3,
             by rw [he', envSet_ne _ (by omega)]; exact h4,
             by rw [he', envSet_self]⟩
    have hPowSpec := progNatPow_spec rMid rQ rPow (base + 6) mid q (Or.inl (by omega))
    have hPowCost : costNatPow mid q ≤ 30 * (q.size + 1) * P ^ 2 := by
      unfold costNatPow
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_left (by omega) 2
    have hG : ∀ e, e rN = valOfNat n → e rPow = valOfNat (mid ^ q) →
        (evalExpr e (.le (.var rN) (.var rPow))).1 = .int (if n ≤ mid ^ q then 1 else 0) ∧
        (evalExpr e (.le (.var rN) (.var rPow))).2 ≤ 4 * P := by
      intro e heN heP
      simp only [evalExpr, heN, heP, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
      constructor
      · have hiff : ((n : ℤ) ≤ ((mid ^ q : ℕ) : ℤ)) ↔ n ≤ mid ^ q := by exact_mod_cast Iff.rfl
        by_cases hc : n ≤ mid ^ q
        · rw [if_pos hc, if_pos (hiff.2 hc)]
        · rw [if_neg hc, if_neg (fun h => hc (hiff.1 h))]
      · omega
    set ItePre : (ℕ → Val) → Prop := fun e =>
      e rN = valOfNat n ∧ e rQ = valOfNat q ∧ e rLo = valOfNat lo ∧
      e rHi = valOfNat hi ∧ e rMid = valOfNat mid ∧ e rPow = valOfNat (mid ^ q)
    have hIte : DetSpec (.ite (.le (.var rN) (.var rPow))
        (.assign rHi (.var rMid)) (.assign rLo (.var rMid)))
        ItePre (fun _ env' => Inv env' ∧ V env' < V env)
        (fun _ => 4 * P + max P P) := by
      refine detSpec_ite_const (fun e hP => (hG e hP.1 hP.2.2.2.2.2).2) ?_ ?_
      · refine detSpec_weaken (detSpec_assign_const rHi (.var rMid) _ (fun _ => valOfNat mid) P
          (fun e hP => by simp [evalExpr, hP.1.2.2.2.2.1])
          (fun e hP => by simp [evalExpr, hP.1.2.2.2.2.1, valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨heN, heQ, helo, _, heMid, heP⟩, hgt⟩ he' _
        obtain ⟨hge, _⟩ := hG e heN heP
        rw [hge] at hgt
        have hle' : n ≤ mid ^ q := by by_contra hc; rw [if_neg hc] at hgt; simp at hgt
        refine ⟨⟨lo, mid, ?_, ?_, ?_, ?_, hmid_lo, hmid_le, hloq, hle'⟩, ?_⟩
        · rw [he', envSet_ne _ (by omega)]; exact heN
        · rw [he', envSet_ne _ (by omega)]; exact heQ
        · rw [he', envSet_ne _ (by omega)]; exact helo
        · rw [he', envSet_self]
        · simp only [V, he', envSet_self, envSet_ne _ (by omega : rLo ≠ rHi), helo, hlo, hhi,
            natOfVal_valOfNat]
          exact lt_of_le_of_lt (nat_size_mono (by omega : mid - lo - 1 ≤ (hi - lo - 1) / 2))
            (nat_size_div_two_lt (by omega))
      · refine detSpec_weaken (detSpec_assign_const rLo (.var rMid) _ (fun _ => valOfNat mid) P
          (fun e hP => by simp [evalExpr, hP.1.2.2.2.2.1])
          (fun e hP => by simp [evalExpr, hP.1.2.2.2.2.1, valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨heN, heQ, _, hehi, heMid, heP⟩, hgf⟩ he' _
        obtain ⟨hge, _⟩ := hG e heN heP
        rw [hge] at hgf
        have hlt' : mid ^ q < n := by
          by_contra hc
          have hle' : n ≤ mid ^ q := Nat.le_of_not_lt hc
          rw [if_pos hle'] at hgf; simp at hgf
        refine ⟨⟨mid, hi, ?_, ?_, ?_, ?_, hmid_hi, hle, hlt', hhiq⟩, ?_⟩
        · rw [he', envSet_ne _ (by omega)]; exact heN
        · rw [he', envSet_ne _ (by omega)]; exact heQ
        · rw [he', envSet_self]
        · rw [he', envSet_ne _ (by omega)]; exact hehi
        · simp only [V, he', envSet_self, envSet_ne _ (by omega : rHi ≠ rLo), hehi, hlo, hhi,
            natOfVal_valOfNat]
          exact lt_of_le_of_lt (nat_size_mono (by omega : hi - mid - 1 ≤ (hi - lo - 1) / 2))
            (nat_size_div_two_lt (by omega))
    have hPowSpecW : DetSpec (progNatPow rMid rQ rPow (base + 6))
        (fun e => e rN = valOfNat n ∧ e rQ = valOfNat q ∧ e rLo = valOfNat lo ∧
          e rHi = valOfNat hi ∧ e rMid = valOfNat mid)
        (fun _ e' => ItePre e')
        (fun _ => costNatPow mid q) := by
      refine detSpec_weaken hPowSpec (fun e h => ⟨h.2.2.2.2, h.2.1⟩) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨heN, heQ, helo, hehi, heMid⟩ hp hfr
      have hno : ∀ r, r < base + 5 → r ∉ (progNatPow rMid rQ rPow (base + 6)).mods := by
        intro r hr hm
        rcases progNatPow_mods rMid rQ rPow (base + 6) r hm with rfl | ⟨h1, _⟩ <;> omega
      exact ⟨by rw [hfr rN (hno _ (by omega))]; exact heN,
             by rw [hfr rQ (hno _ (by omega))]; exact heQ,
             by rw [hfr rLo (hno _ (by omega))]; exact helo,
             by rw [hfr rHi (hno _ (by omega))]; exact hehi,
             by rw [hfr rMid (hno _ (by omega))]; exact heMid, hp⟩
    have h23 := detSpec_seq_const hPowSpecW hIte
      (fun _ _ _ hp₁ _ => hp₁)
      (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    have h123 := detSpec_seq_const h1Mid h23
      (fun _ _ _ hp₁ _ => hp₁)
      (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    exact detSpec_weaken (B' := fun _ => Bstep) h123 (fun _ h => h) (fun _ _ _ hp _ => hp)
      (fun _ _ => by rw [max_self]; omega) env ⟨hN, hQ, hlo, hhi⟩
  have hWhile := detSpec_while_const cond _ Inv V n.size Bstep (8 * P)
    (fun env ⟨lo, hi, _, _, hlo, hhi, hlt, hle, _, _⟩ => by
      simp [V, hlo, hhi]; exact nat_size_mono (by omega))
    hBody
    (fun env ⟨lo, hi, _, _, hlo, hhi, hlt, hle, _, _⟩ _ => (hCondEval env lo hi hlo hhi hlt hle).2)
    (fun env ⟨lo, hi, _, _, hlo, hhi, hlt, hle, _, _⟩ _ => (hCondEval env lo hi hlo hhi hlt hle).2)
  have hTrue : DetSpec
      (.assign rLo (.const 0) ;; .assign rHi (.var rN) ;;
       .while cond
         (.assign rMid (.div (.add (.var rLo) (.var rHi)) (.const 2)) ;;
          progNatPow rMid rQ rPow (base + 6) ;;
          .ite (.le (.var rN) (.var rPow)) (.assign rHi (.var rMid)) (.assign rLo (.var rMid))) ;;
       .assign dst (.var rHi))
      (fun env => (env rN = valOfNat n ∧ env rQ = valOfNat q) ∧
        (evalExpr env (.var rN)).1.toBool = true)
      (fun _ env' => env' dst = valOfNat (ceilRoot n q))
      (fun _ => 1 + 2 + (1 + P + (1 + (n.size * (8 * P + Bstep) + 8 * P) + P))) := by
    have hL1 : DetSpec (.assign rLo (.const 0))
        (fun env => (env rN = valOfNat n ∧ env rQ = valOfNat q) ∧
          (evalExpr env (.var rN)).1.toBool = true)
        (fun env env' => env' = envSet env rLo (valOfNat 0)) (fun _ => 2) :=
      detSpec_assign_const rLo (.const 0) _ (fun _ => valOfNat 0) 2
        (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
    have hL2 : DetSpec (.assign rHi (.var rN))
        (fun env => env rN = valOfNat n ∧ env rQ = valOfNat q ∧ env rLo = valOfNat 0 ∧ 0 < n)
        (fun env env' => env' = envSet env rHi (valOfNat n)) (fun _ => P) :=
      detSpec_assign_const rHi (.var rN) _ (fun _ => valOfNat n) P
        (fun env h => by simp [evalExpr, h.1])
        (fun env h => by simp [evalExpr, h.1, valOfNat]; omega)
    have hFin : DetSpec (.assign dst (.var rHi))
        (fun env => Inv env ∧ (evalExpr env cond).1.toBool = false)
        (fun _ env' => env' dst = valOfNat (ceilRoot n q)) (fun _ => P) := by
      refine detSpec_weaken (detSpec_assign_const dst (.var rHi) _
        (fun _ => valOfNat (ceilRoot n q)) P ?_ ?_)
        (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
      · intro env ⟨⟨lo, hi, _, _, hlo, hhi, hlt, hle, hloq, hhiq⟩, hf⟩
        obtain ⟨hce, _⟩ := hCondEval env lo hi hlo hhi hlt hle
        rw [hce] at hf
        have hng : ¬ lo + 1 < hi := by intro hc; rw [if_pos hc] at hf; simp at hf
        have hhi_eq : hi = lo + 1 := by omega
        have heq : hi = ceilRoot n q := eq_ceilRoot_of_bounds hq hhiq fun k hk => by
          have hklo : k ≤ lo := by omega
          exact lt_of_le_of_lt (Nat.pow_le_pow_left hklo q) hloq
        simp [evalExpr, hhi, heq]
      · intro env ⟨⟨_, hi, _, _, _, hhi, _, hle, _, _⟩, _⟩
        have := nat_size_mono hle
        simp [evalExpr, hhi, valOfNat]; omega
    have hWFin := detSpec_seq_const hWhile hFin
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    have h2W := detSpec_seq_const hL2 hWFin
      (fun env env₁ ⟨hN, hQ, hlo, hn0⟩ he₁ _ => by
        refine ⟨0, n, ?_, ?_, ?_, ?_, hn0, le_rfl, ?_, ?_⟩
        · rw [he₁, envSet_ne _ (by omega)]; exact hN
        · rw [he₁, envSet_ne _ (by omega)]; exact hQ
        · rw [he₁, envSet_ne _ (by omega)]; exact hlo
        · rw [he₁, envSet_self]
        · rw [Nat.zero_pow (by omega)]; exact hn0
        · exact Nat.le_self_pow (by omega) n)
      (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    exact detSpec_seq_const hL1 h2W
      (fun env env₁ ⟨⟨hN, hQ⟩, hct⟩ he₁ _ => by
        have hn0 : 0 < n := by simp [evalExpr, hN, valOfNat] at hct; omega
        exact ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hN,
               by rw [he₁, envSet_ne _ (by omega)]; exact hQ,
               by rw [he₁, envSet_self], hn0⟩)
      (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hFalse : DetSpec (.assign dst (.const 0))
      (fun env => (env rN = valOfNat n ∧ env rQ = valOfNat q) ∧
        (evalExpr env (.var rN)).1.toBool = false)
      (fun _ env' => env' dst = valOfNat (ceilRoot n q)) (fun _ => 2) := by
    refine detSpec_weaken (detSpec_assign_const dst (.const 0) _
      (fun _ => valOfNat (ceilRoot n q)) 2 ?_ (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
    intro env ⟨⟨hN, _⟩, hcf⟩
    have hn0 : n = 0 := by simp [evalExpr, hN, valOfNat] at hcf; omega
    subst hn0; simp [evalExpr, ceilRoot_zero, valOfNat]
  have hIte := detSpec_ite_const (Bg := P) (fun env h => by simp [evalExpr, h.1, valOfNat]; omega)
    hTrue hFalse
  have h2Ite := detSpec_seq_const hInit2 hIte
    (fun env env₁ ⟨hN, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hN,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hInit1 h2Ite
    (fun env env₁ ⟨_, hQ⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ hqReg_ne]; exact hQ⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costCeilRoot
  have hPp : (q * n.size + n.size + q.size + 5) ^ 2 = P ^ 2 := rfl
  rw [hPp]
  have hmax : max (1 + 2 + (1 + P + (1 + (n.size * (8 * P + Bstep) + 8 * P) + P))) 2 =
      1 + 2 + (1 + P + (1 + (n.size * (8 * P + Bstep) + 8 * P) + P)) := max_eq_left (by omega)
  rw [hmax]
  dsimp only [Bstep]
  have hq1 : 1 ≤ q.size + 1 := by omega
  have hP2 : P ≤ P ^ 2 := Nat.le_self_pow (by decide) P
  have hP_q : P ≤ (q.size + 1) * P ^ 2 := le_trans hP2 (Nat.le_mul_of_pos_left _ hq1)
  have hnP : n.size * P ≤ n.size * ((q.size + 1) * P ^ 2) := Nat.mul_le_mul_left _ hP_q
  nlinarith

/-! ### `progXorNat`: bitwise XOR matching `CompilerMath.polyXorMask` -/

private lemma xor_bit_eq (a b k : ℕ) :
    ((a / 2 ^ k) % 2 + (b / 2 ^ k) % 2) % 2 = if (a ^^^ b).testBit k then 1 else 0 := by
  rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have ha : (a / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb : (b / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize (a / 2 ^ k) % 2 = u at ha ⊢
  generalize (b / 2 ^ k) % 2 = v at hb ⊢
  interval_cases u <;> interval_cases v <;> decide

private lemma testBit_add_two_pow {res k : ℕ} (hres : res < 2 ^ k) (b : Bool) (i : ℕ)
    (hi : i < k + 1) :
    (res + if b then 2 ^ k else 0).testBit i = if i < k then res.testBit i else b := by
  by_cases hik : i < k
  · rw [if_pos hik]
    cases b
    · simp
    · simp only [↓reduceIte]
      have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  · have hki : i = k := by omega
    subst hki
    rw [if_neg (lt_irrefl _)]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact CompilerMath.testBit_eq_false_of_lt_two_pow hres
    · simp only [↓reduceIte]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (by positivity),
        Nat.div_eq_of_lt hres]
      decide

/-- Bitwise XOR of natural numbers computing `CompilerMath.polyXorMask a b = a ^^^ b`.
Uses 5 scratch registers `[base, base + 5)`. -/
def progXorNat (aReg bReg dst base : ℕ) : DetProg :=
  let rX := base
  let rY := base + 1
  let rRes := base + 2
  let rPow := base + 3
  let rBit := base + 4
  .assign rX (.var aReg) ;;
  .assign rY (.var bReg) ;;
  .assign rRes (.const 0) ;;
  .assign rPow (.const 1) ;;
  .while (.add (.var rX) (.var rY)) (
    .assign rBit (.mod (.add (.mod (.var rX) (.const 2)) (.mod (.var rY) (.const 2))) (.const 2)) ;;
    .ite (.var rBit) (.assign rRes (.add (.var rRes) (.var rPow))) .skip ;;
    .assign rX (.shiftR (.var rX) (.const 1)) ;;
    .assign rY (.shiftR (.var rY) (.const 1)) ;;
    .assign rPow (.add (.var rPow) (.var rPow))
  ) ;;
  .assign dst (.var rRes)

lemma progXorNat_mods (aReg bReg dst base : ℕ) :
    ∀ r ∈ (progXorNat aReg bReg dst base).mods, r = dst ∨ InBlock r base 5 := by
  intro r hr
  simp only [progXorNat, Stmt.mods, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
    or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | (rfl | rfl | rfl | rfl | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progXorNat`. -/
def costXorNat (a b : ℕ) : ℕ :=
  60 * (a.size + b.size + 4) ^ 2

theorem progXorNat_spec (aReg bReg dst base a b : ℕ) (hb : OutBlock bReg base 5) :
    DetSpec (progXorNat aReg bReg dst base)
      (fun env => env aReg = valOfNat a ∧ env bReg = valOfNat b)
      (fun _ env' => env' dst = valOfNat (CompilerMath.polyXorMask a b))
      (fun _ => costXorNat a b) := by
  unfold progXorNat
  set rX := base
  set rY := base + 1
  set rRes := base + 2
  set rPow := base + 3
  set rBit := base + 4
  set M := max a.size b.size
  set S := a.size + b.size + 4
  have hS4 : 4 ≤ S := by omega
  have hMS : M ≤ S - 4 := by omega
  have hb_ne : bReg ≠ rX := outBlock_ne_inBlock hb ⟨by omega, by omega⟩
  set Inv : (ℕ → Val) → Prop := fun env =>
    ∃ k res : ℕ, k ≤ M ∧
      env rX = valOfNat (a / 2 ^ k) ∧ env rY = valOfNat (b / 2 ^ k) ∧
      env rRes = valOfNat res ∧ env rPow = valOfNat (2 ^ k) ∧
      res < 2 ^ k ∧ ∀ i < k, res.testBit i = (a ^^^ b).testBit i
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env rX), natOfVal (env rY) with
    | some x, some y => max x.size y.size
    | _, _ => 0
  have hGuardCost : ∀ env k, k ≤ M →
      env rX = valOfNat (a / 2 ^ k) → env rY = valOfNat (b / 2 ^ k) →
      (evalExpr env (.add (.var rX) (.var rY))).1 = valOfNat (a / 2 ^ k + b / 2 ^ k) ∧
      (evalExpr env (.add (.var rX) (.var rY))).2 ≤ 4 * S := by
    intro env k _ hX hY
    have hxs : (a / 2 ^ k).size ≤ a.size := nat_size_mono (Nat.div_le_self _ _)
    have hys : (b / 2 ^ k).size ≤ b.size := nat_size_mono (Nat.div_le_self _ _)
    simp only [evalExpr, hX, hY, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
    exact ⟨by congr 1, by omega⟩
  have hBody : DetSpec
      (.assign rBit (.mod (.add (.mod (.var rX) (.const 2)) (.mod (.var rY) (.const 2))) (.const 2)) ;;
       .ite (.var rBit) (.assign rRes (.add (.var rRes) (.var rPow))) .skip ;;
       .assign rX (.shiftR (.var rX) (.const 1)) ;;
       .assign rY (.shiftR (.var rY) (.const 1)) ;;
       .assign rPow (.add (.var rPow) (.var rPow)))
      (fun env => Inv env ∧ (evalExpr env (.add (.var rX) (.var rY))).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => 36 * S) := by
    intro env ⟨⟨k, res, hkM, hX, hY, hRes, hPow, hResLt, hBits⟩, hct⟩
    obtain ⟨hge, _⟩ := hGuardCost env k hkM hX hY
    rw [hge] at hct
    have hpos : 0 < a / 2 ^ k + b / 2 ^ k := by
      simp only [valOfNat, Val.toBool_int, decide_eq_true_eq] at hct
      exact Nat.pos_of_ne_zero (Int.ofNat_ne_zero.mp hct)
    have hklt : k < M := by
      by_contra hgeM
      have hkM' : M ≤ k := by omega
      have ha_lt : a < 2 ^ k := lt_of_lt_of_le (nat_lt_two_pow_size a)
        (Nat.pow_le_pow_right (by decide) (le_trans (le_max_left _ _) hkM'))
      have hb_lt : b < 2 ^ k := lt_of_lt_of_le (nat_lt_two_pow_size b)
        (Nat.pow_le_pow_right (by decide) (le_trans (le_max_right _ _) hkM'))
      rw [Nat.div_eq_of_lt ha_lt, Nat.div_eq_of_lt hb_lt] at hpos
      omega
    set x := a / 2 ^ k
    set y := b / 2 ^ k
    set bit := (x % 2 + y % 2) % 2
    set res₁ := if bit ≠ 0 then res + 2 ^ k else res
    have hxs : x.size ≤ a.size := nat_size_mono (Nat.div_le_self _ _)
    have hys : y.size ≤ b.size := nat_size_mono (Nat.div_le_self _ _)
    have hress : res.size ≤ k := Nat.size_le.mpr hResLt
    have hpows : (2 ^ k).size = k + 1 := nat_size_two_pow k
    have hbit_le : bit ≤ 1 := by dsimp only [bit]; omega
    have hS1 : DetSpec
        (.assign rBit (.mod (.add (.mod (.var rX) (.const 2)) (.mod (.var rY) (.const 2))) (.const 2)))
        (fun e => e rX = valOfNat x ∧ e rY = valOfNat y ∧ e rRes = valOfNat res ∧
          e rPow = valOfNat (2 ^ k))
        (fun e e' => e' rX = valOfNat x ∧ e' rY = valOfNat y ∧ e' rRes = valOfNat res ∧
          e' rPow = valOfNat (2 ^ k) ∧ e' rBit = valOfNat bit)
        (fun _ => 14 * S) := by
      refine detSpec_weaken (detSpec_assign_const rBit _ _ (fun _ => valOfNat bit) (14 * S)
        (fun e ⟨heX, heY, _, _⟩ => by simp only [evalExpr, heX, heY, valOfNat]; congr 1)
        (fun e ⟨heX, heY, _, _⟩ => by
          have h2s : (2 : ℕ).size = 2 := nat_size_two
          have h2na : (2 : ℤ).natAbs = 2 := by decide
          have hxm : (x % 2).size ≤ 1 := Nat.size_le.mpr (Nat.mod_lt x (by decide))
          have hym : (y % 2).size ≤ 1 := Nat.size_le.mpr (Nat.mod_lt y (by decide))
          have hsum_m : (x % 2 + y % 2).size ≤ 2 := Nat.size_le.mpr (by omega)
          have hxm_na : ((x : ℤ) % 2).natAbs = x % 2 := by
            rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Int.natAbs_natCast]
          have hym_na : ((y : ℤ) % 2).natAbs = y % 2 := by
            rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Int.natAbs_natCast]
          have hadd_na : ((x : ℤ) % 2 + (y : ℤ) % 2).natAbs = x % 2 + y % 2 := by
            rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_emod, ← Int.natCast_emod,
              ← Int.natCast_add, Int.natAbs_natCast]
          simp only [evalExpr, heX, heY, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
            h2na, h2s, hxm_na, hym_na, hadd_na]
          omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨h1, h2, h3, h4⟩ he' _
      exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
             by rw [he', envSet_ne _ (by omega)]; exact h2,
             by rw [he', envSet_ne _ (by omega)]; exact h3,
             by rw [he', envSet_ne _ (by omega)]; exact h4,
             by rw [he', envSet_self]⟩
    have hS2 : DetSpec (.ite (.var rBit) (.assign rRes (.add (.var rRes) (.var rPow))) .skip)
        (fun e => e rX = valOfNat x ∧ e rY = valOfNat y ∧ e rRes = valOfNat res ∧
          e rPow = valOfNat (2 ^ k) ∧ e rBit = valOfNat bit)
        (fun e e' => e' rX = valOfNat x ∧ e' rY = valOfNat y ∧ e' rRes = valOfNat res₁ ∧
          e' rPow = valOfNat (2 ^ k))
        (fun _ => 4 + max (4 * S) 1) := by
      refine detSpec_ite_const (Bg := 4) (fun e hP => by
        have h1 : bit.size ≤ 1 := Nat.size_le.mpr (by omega)
        simp [evalExpr, hP.2.2.2.2, valOfNat]; omega) ?_ ?_
      · refine detSpec_weaken (detSpec_assign_const rRes (.add (.var rRes) (.var rPow)) _
          (fun _ => valOfNat (res + 2 ^ k)) (4 * S)
          (fun e hP => by simp only [evalExpr, hP.1.2.2.1, hP.1.2.2.2.1, valOfNat]; congr 1)
          (fun e hP => by
            simp only [evalExpr, hP.1.2.2.1, hP.1.2.2.2.1, valOfNat, Val.bitLen_int,
              Int.natAbs_natCast, hpows]
            omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨h1, h2, _, h4, h5⟩, hbt⟩ he' _
        have hne : bit ≠ 0 := by simp [evalExpr, h5, valOfNat] at hbt; omega
        exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
               by rw [he', envSet_ne _ (by omega)]; exact h2,
               by rw [he', envSet_self]; simp [res₁, hne],
               by rw [he', envSet_ne _ (by omega)]; exact h4⟩
      · refine detSpec_weaken (detSpec_skip _) (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨h1, h2, h3, h4, h5⟩, hbf⟩ he' _
        have hz : bit = 0 := by simp [evalExpr, h5, valOfNat] at hbf; omega
        rw [he']
        exact ⟨h1, h2, by simp [res₁, hz, h3], h4⟩
    have hS3 : DetSpec (.assign rX (.shiftR (.var rX) (.const 1)))
        (fun e => e rX = valOfNat x ∧ e rY = valOfNat y ∧ e rRes = valOfNat res₁ ∧
          e rPow = valOfNat (2 ^ k))
        (fun e e' => e' rX = valOfNat (x / 2) ∧ e' rY = valOfNat y ∧ e' rRes = valOfNat res₁ ∧
          e' rPow = valOfNat (2 ^ k))
        (fun _ => 3 * S) := by
      refine detSpec_weaken (detSpec_assign_const rX _ _ (fun _ => valOfNat (x / 2)) (3 * S)
        (fun e hP => by simp only [evalExpr, hP.1, valOfNat, Int.toNat_one, pow_one]; congr 1)
        (fun e hP => by
          have h1s : (1 : ℕ).size = 1 := nat_size_one
          simp only [evalExpr, hP.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one, h1s]
          omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨_, h2, h3, h4⟩ he' _
      exact ⟨by rw [he', envSet_self],
             by rw [he', envSet_ne _ (by omega)]; exact h2,
             by rw [he', envSet_ne _ (by omega)]; exact h3,
             by rw [he', envSet_ne _ (by omega)]; exact h4⟩
    have hS4_step : DetSpec (.assign rY (.shiftR (.var rY) (.const 1)))
        (fun e => e rX = valOfNat (x / 2) ∧ e rY = valOfNat y ∧ e rRes = valOfNat res₁ ∧
          e rPow = valOfNat (2 ^ k))
        (fun e e' => e' rX = valOfNat (x / 2) ∧ e' rY = valOfNat (y / 2) ∧
          e' rRes = valOfNat res₁ ∧ e' rPow = valOfNat (2 ^ k))
        (fun _ => 3 * S) := by
      refine detSpec_weaken (detSpec_assign_const rY _ _ (fun _ => valOfNat (y / 2)) (3 * S)
        (fun e hP => by simp only [evalExpr, hP.2.1, valOfNat, Int.toNat_one, pow_one]; congr 1)
        (fun e hP => by
          have h1s : (1 : ℕ).size = 1 := nat_size_one
          simp only [evalExpr, hP.2.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one, h1s]
          omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨h1, _, h3, h4⟩ he' _
      exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
             by rw [he', envSet_self],
             by rw [he', envSet_ne _ (by omega)]; exact h3,
             by rw [he', envSet_ne _ (by omega)]; exact h4⟩
    have hS5 : DetSpec (.assign rPow (.add (.var rPow) (.var rPow)))
        (fun e => e rX = valOfNat (x / 2) ∧ e rY = valOfNat (y / 2) ∧
          e rRes = valOfNat res₁ ∧ e rPow = valOfNat (2 ^ k))
        (fun _ e' => Inv e' ∧ V e' < V env)
        (fun _ => 5 * S) := by
      refine detSpec_weaken (detSpec_assign_const rPow _ _ (fun _ => valOfNat (2 ^ (k + 1))) (5 * S)
        (fun e hP => by
          simp only [evalExpr, hP.2.2.2, valOfNat]
          congr 1; rw [pow_succ, mul_two]; push_cast; ring)
        (fun e hP => by
          simp only [evalExpr, hP.2.2.2, valOfNat, Val.bitLen_int, Int.natAbs_natCast, hpows]
          omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨h1, h2, h3, _⟩ he' _
      have hres1_eq : res₁ = res + if (a ^^^ b).testBit k then 2 ^ k else 0 := by
        dsimp only [res₁, bit, x, y]
        simp only [xor_bit_eq a b k]
        cases (a ^^^ b).testBit k <;> simp
      refine ⟨⟨k + 1, res₁, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [he', envSet_ne _ (by omega), h1, Nat.div_div_eq_div_mul, ← pow_succ]
      · rw [he', envSet_ne _ (by omega), h2, Nat.div_div_eq_div_mul, ← pow_succ]
      · rw [he', envSet_ne _ (by omega)]; exact h3
      · rw [he', envSet_self]
      · rw [hres1_eq, pow_succ, mul_two]; split_ifs <;> omega
      · intro i hi
        rw [hres1_eq, testBit_add_two_pow hResLt _ i hi]
        split_ifs with hik
        · exact hBits i hik
        · have hki : i = k := by omega
          subst hki; rfl
      · simp only [V, he', envSet_ne _ (by omega : rX ≠ rPow), envSet_ne _ (by omega : rY ≠ rPow),
          h1, h2, hX, hY, natOfVal_valOfNat, nat_size_div_two]
        have hmax_pos : 0 < max x.size y.size := by
          rcases Nat.eq_zero_or_pos x with hx0 | hxpos
          · have hypos : 0 < y := by omega
            exact lt_of_lt_of_le (nat_size_pos hypos) (le_max_right _ _)
          · exact lt_of_lt_of_le (nat_size_pos hxpos) (le_max_left _ _)
        omega
    have h45 := detSpec_seq_const hS4_step hS5 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    have h345 := detSpec_seq_const hS3 h45 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    have h2345 := detSpec_seq_const hS2 h345 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    have h12345 := detSpec_seq_const hS1 h2345 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    exact detSpec_weaken (B' := fun _ => 36 * S) h12345 (fun _ h => h) (fun _ _ _ hp _ => hp)
      (fun _ _ => by rw [max_eq_left (by omega : 1 ≤ 4 * S)]; omega) env ⟨hX, hY, hRes, hPow⟩
  have hWhile := detSpec_while_const (.add (.var rX) (.var rY)) _ Inv V M (36 * S) (4 * S)
    (fun env ⟨k, _, _, hX, hY, _, _, _, _⟩ => by
      simp only [V, hX, hY, natOfVal_valOfNat]
      exact max_le (le_trans (nat_size_mono (Nat.div_le_self _ _)) (le_max_left _ _))
        (le_trans (nat_size_mono (Nat.div_le_self _ _)) (le_max_right _ _)))
    hBody
    (fun env ⟨k, _, hkM, hX, hY, _, _, _, _⟩ _ => (hGuardCost env k hkM hX hY).2)
    (fun env ⟨k, _, hkM, hX, hY, _, _, _, _⟩ _ => (hGuardCost env k hkM hX hY).2)
  have hI1 : DetSpec (.assign rX (.var aReg))
      (fun env => env aReg = valOfNat a ∧ env bReg = valOfNat b)
      (fun env env' => env' = envSet env rX (valOfNat a)) (fun _ => S) :=
    detSpec_assign_const rX _ _ (fun _ => valOfNat a) S
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1, valOfNat]; omega)
  have hI2 : DetSpec (.assign rY (.var bReg))
      (fun env => env rX = valOfNat a ∧ env bReg = valOfNat b)
      (fun env env' => env' = envSet env rY (valOfNat b)) (fun _ => S) :=
    detSpec_assign_const rY _ _ (fun _ => valOfNat b) S
      (fun env h => by simp [evalExpr, h.2]) (fun env h => by simp [evalExpr, h.2, valOfNat]; omega)
  have hI3 : DetSpec (.assign rRes (.const 0))
      (fun env => env rX = valOfNat a ∧ env rY = valOfNat b)
      (fun env env' => env' = envSet env rRes (valOfNat 0)) (fun _ => 2) :=
    detSpec_assign_const rRes (.const 0) _ (fun _ => valOfNat 0) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hI4 : DetSpec (.assign rPow (.const 1))
      (fun env => env rX = valOfNat a ∧ env rY = valOfNat b ∧ env rRes = valOfNat 0)
      (fun env env' => env' = envSet env rPow (valOfNat 1)) (fun _ => 3) :=
    detSpec_assign_const rPow (.const 1) _ (fun _ => valOfNat 1) 3
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one])
  have hFin : DetSpec (.assign dst (.var rRes))
      (fun env => Inv env ∧ (evalExpr env (.add (.var rX) (.var rY))).1.toBool = false)
      (fun _ env' => env' dst = valOfNat (CompilerMath.polyXorMask a b)) (fun _ => S) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rRes) _
      (fun _ => valOfNat (CompilerMath.polyXorMask a b)) S ?_ ?_)
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
    · intro env ⟨⟨k, res, hkM, hX, hY, hRes, _, hResLt, hBits⟩, hf⟩
      obtain ⟨hge, _⟩ := hGuardCost env k hkM hX hY
      rw [hge] at hf
      have hz : a / 2 ^ k + b / 2 ^ k = 0 := by
        simp only [valOfNat, Val.toBool_int, decide_eq_false_iff_not, not_not] at hf
        exact Int.ofNat.inj hf
      have ⟨hza, hzb⟩ := Nat.add_eq_zero_iff.mp hz
      have ha_lt : a < 2 ^ k := by
        by_contra hge
        have h1 : 1 ≤ a / 2 ^ k := Nat.div_pos (Nat.le_of_not_lt hge) (by positivity)
        rw [hza] at h1; omega
      have hb_lt : b < 2 ^ k := by
        by_contra hge
        have h1 : 1 ≤ b / 2 ^ k := Nat.div_pos (Nat.le_of_not_lt hge) (by positivity)
        rw [hzb] at h1; omega
      have hxor_lt : a ^^^ b < 2 ^ k := CompilerMath.xor_lt_two_pow ha_lt hb_lt
      have heq : res = a ^^^ b := by
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hi : i < k
        · exact hBits i hi
        · have hge : k ≤ i := by omega
          rw [CompilerMath.testBit_eq_false_of_lt_two_pow
              (lt_of_lt_of_le hResLt (Nat.pow_le_pow_right (by decide) hge)),
            CompilerMath.testBit_eq_false_of_lt_two_pow
              (lt_of_lt_of_le hxor_lt (Nat.pow_le_pow_right (by decide) hge))]
      simp [evalExpr, hRes, heq, CompilerMath.polyXorMask]
    · intro env ⟨⟨k, res, hkM, _, _, hRes, _, hResLt, _⟩, _⟩
      have hress : res.size ≤ k := Nat.size_le.mpr hResLt
      simp [evalExpr, hRes, valOfNat]; omega
  have hWFin := detSpec_seq_const hWhile hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h4W := detSpec_seq_const hI4 hWFin
    (fun env env₁ ⟨h1, h2, h3⟩ he₁ _ => ⟨0, 0, Nat.zero_le _,
      by rw [he₁, envSet_ne _ (by omega)]; simpa using h1,
      by rw [he₁, envSet_ne _ (by omega)]; simpa using h2,
      by rw [he₁, envSet_ne _ (by omega)]; exact h3,
      by rw [he₁, envSet_self]; rfl, by norm_num, fun i hi => by omega⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h34 := detSpec_seq_const hI3 h4W
    (fun env env₁ ⟨h1, h2⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_ne _ (by omega)]; exact h2, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hI2 h34
    (fun env env₁ ⟨h1, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h23
    (fun env env₁ ⟨_, hB⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ hb_ne]; exact hB⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costXorNat
  have hSp : (a.size + b.size + 4) ^ 2 = S ^ 2 := rfl
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide) S
  have hMS' : M ≤ S := by omega
  have hMS2 : M * S ≤ S ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right S hMS'
  rw [hSp]
  nlinarith only [hS4, hMS', hMS2, hS2]

/-! ### `progPolyMulMask` and `progPolyModMask` -/

private lemma polyMulMaskAux_lt (a b : ℕ) :
    ∀ k : ℕ, CompilerMath.polyMulMaskAux a b k < 2 ^ (b.size + k)
  | 0 => by simp [CompilerMath.polyMulMaskAux]
  | k + 1 => by
    simp only [CompilerMath.polyMulMaskAux]
    have ih := polyMulMaskAux_lt a b k
    have hlt1 : CompilerMath.polyMulMaskAux a b k < 2 ^ (b.size + (k + 1)) :=
      lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    split_ifs
    · have hsh : b <<< k < 2 ^ (b.size + (k + 1)) := by
        rw [Nat.shiftLeft_eq]
        calc b * 2 ^ k < 2 ^ b.size * 2 ^ k := Nat.mul_lt_mul_of_pos_right (nat_lt_two_pow_size b) (by positivity)
          _ = 2 ^ (b.size + k) := (pow_add 2 b.size k).symm
          _ ≤ 2 ^ (b.size + (k + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      exact CompilerMath.xor_lt_two_pow hlt1 hsh
    · exact hlt1

/-- Binary polynomial multiplication on bitmasks computing `CompilerMath.polyMulMask a b`.
Uses 8 scratch registers `[base, base + 8)`. -/
def progPolyMulMask (aReg bReg dst base : ℕ) : DetProg :=
  let rX := base
  let rSh := base + 1
  let rRes := base + 2
  .assign rX (.var aReg) ;;
  .assign rSh (.var bReg) ;;
  .assign rRes (.const 0) ;;
  .while (.var rX) (
    .ite (.mod (.var rX) (.const 2))
      (progXorNat rRes rSh rRes (base + 3))
      .skip ;;
    .assign rX (.shiftR (.var rX) (.const 1)) ;;
    .assign rSh (.add (.var rSh) (.var rSh))
  ) ;;
  .assign dst (.var rRes)

lemma progPolyMulMask_mods (aReg bReg dst base : ℕ) :
    ∀ r ∈ (progPolyMulMask aReg bReg dst base).mods, r = dst ∨ InBlock r base 8 := by
  intro r hr
  simp only [progPolyMulMask, Stmt.mods, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
    or_false] at hr
  rcases hr with rfl | rfl | rfl | (h | rfl | rfl) | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progXorNat_mods (base + 2) (base + 1) (base + 2) (base + 3) r h with rfl | ⟨h1, h2⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Bit-cost upper bound for `progPolyMulMask`. -/
def costPolyMulMask (a b : ℕ) : ℕ :=
  300 * (a.size + 1) * (a.size + b.size + 4) ^ 2

theorem progPolyMulMask_spec (aReg bReg dst base a b : ℕ) (hb : OutBlock bReg base 8) :
    DetSpec (progPolyMulMask aReg bReg dst base)
      (fun env => env aReg = valOfNat a ∧ env bReg = valOfNat b)
      (fun _ env' => env' dst = valOfNat (CompilerMath.polyMulMask a b))
      (fun _ => costPolyMulMask a b) := by
  unfold progPolyMulMask
  set rX := base
  set rSh := base + 1
  set rRes := base + 2
  set S := a.size + b.size + 4
  have hS4 : 4 ≤ S := by omega
  have hb_ne : bReg ≠ rX := outBlock_ne_inBlock hb ⟨by omega, by omega⟩
  set Inv : (ℕ → Val) → Prop := fun env =>
    ∃ k : ℕ, k ≤ a.size ∧
      env rX = valOfNat (a / 2 ^ k) ∧
      env rSh = valOfNat (b <<< k) ∧
      env rRes = valOfNat (CompilerMath.polyMulMaskAux a b k)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env rX) with
    | some x => x.size
    | none => 0
  have hBody : DetSpec
      (.ite (.mod (.var rX) (.const 2)) (progXorNat rRes rSh rRes (base + 3)) .skip ;;
       .assign rX (.shiftR (.var rX) (.const 1)) ;;
       .assign rSh (.add (.var rSh) (.var rSh)))
      (fun env => Inv env ∧ (evalExpr env (.var rX)).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => 250 * S ^ 2) := by
    intro env ⟨⟨k, hka, hX, hSh, hRes⟩, hct⟩
    set x := a / 2 ^ k
    have hxpos : 0 < x := by
      simp only [evalExpr, hX, valOfNat, Val.toBool_int, decide_eq_true_eq] at hct
      exact Nat.pos_of_ne_zero (Int.ofNat_ne_zero.mp hct)
    have hklt : k < a.size := by
      by_contra hge
      have hka' : a.size ≤ k := by omega
      have ha_lt : a < 2 ^ k := lt_of_lt_of_le (nat_lt_two_pow_size a)
        (Nat.pow_le_pow_right (by decide) hka')
      have : x = 0 := Nat.div_eq_of_lt ha_lt
      omega
    have hxs : x.size ≤ a.size := nat_size_mono (Nat.div_le_self _ _)
    have hsh_lt : b <<< k < 2 ^ (b.size + k) := by
      rw [Nat.shiftLeft_eq, pow_add]
      exact Nat.mul_lt_mul_of_pos_right (nat_lt_two_pow_size b) (by positivity)
    have hsh_s : (b <<< k).size ≤ b.size + k := Nat.size_le.mpr hsh_lt
    have hres_s : (CompilerMath.polyMulMaskAux a b k).size ≤ b.size + k :=
      Nat.size_le.mpr (polyMulMaskAux_lt a b k)
    have hModEval : ∀ e, e rX = valOfNat x →
        (evalExpr e (.mod (.var rX) (.const 2))).1 = valOfNat (x % 2) ∧
        (evalExpr e (.mod (.var rX) (.const 2))).2 ≤ 5 * S := by
      intro e he
      have h2s : (2 : ℕ).size = 2 := nat_size_two
      have h2na : (2 : ℤ).natAbs = 2 := by decide
      simp only [evalExpr, he, valOfNat, Val.bitLen_int, Int.natAbs_natCast, h2na, h2s]
      exact ⟨by congr 1, by omega⟩
    have hXorSpec := progXorNat_spec rRes rSh rRes (base + 3)
      (CompilerMath.polyMulMaskAux a b k) (b <<< k) (Or.inl (by omega))
    have hXorCost : costXorNat (CompilerMath.polyMulMaskAux a b k) (b <<< k) ≤ 240 * S ^ 2 := by
      unfold costXorNat
      have h1 : (CompilerMath.polyMulMaskAux a b k).size + (b <<< k).size + 4 ≤ 2 * S := by omega
      have h2 := Nat.pow_le_pow_left h1 2
      nlinarith
    have hStep1 : DetSpec
        (.ite (.mod (.var rX) (.const 2)) (progXorNat rRes rSh rRes (base + 3)) .skip)
        (fun e => e rX = valOfNat x ∧ e rSh = valOfNat (b <<< k) ∧
          e rRes = valOfNat (CompilerMath.polyMulMaskAux a b k))
        (fun _ e' => e' rX = valOfNat x ∧ e' rSh = valOfNat (b <<< k) ∧
          e' rRes = valOfNat (CompilerMath.polyMulMaskAux a b (k + 1)))
        (fun _ => 5 * S + max (240 * S ^ 2) 1) := by
      refine detSpec_ite_const (Bg := 5 * S) (fun e hP => (hModEval e hP.1).2) ?_ ?_
      · refine detSpec_weaken (B' := fun _ => 240 * S ^ 2) hXorSpec
          (fun e hP => ⟨hP.1.2.2, hP.1.2.1⟩) ?_ (fun _ _ => hXorCost)
        intro e e' ⟨⟨heX, heSh, _⟩, hmt⟩ hp hfr
        obtain ⟨hme, _⟩ := hModEval e heX
        rw [hme] at hmt
        have hodd : x % 2 = 1 := by simp [valOfNat] at hmt; omega
        have htb : a.testBit k = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp [x, hodd]
        have hnoX : rX ∉ (progXorNat rRes rSh rRes (base + 3)).mods := by
          intro hm; rcases progXorNat_mods rRes rSh rRes (base + 3) rX hm with h | ⟨h1, _⟩ <;> omega
        have hnoSh : rSh ∉ (progXorNat rRes rSh rRes (base + 3)).mods := by
          intro hm; rcases progXorNat_mods rRes rSh rRes (base + 3) rSh hm with h | ⟨h1, _⟩ <;> omega
        refine ⟨by rw [hfr rX hnoX]; exact heX, by rw [hfr rSh hnoSh]; exact heSh, ?_⟩
        simpa [CompilerMath.polyMulMaskAux, htb, CompilerMath.polyXorMask] using hp
      · refine detSpec_weaken (detSpec_skip _) (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨heX, heSh, heRes⟩, hmf⟩ he' _
        obtain ⟨hme, _⟩ := hModEval e heX
        rw [hme] at hmf
        have hev : x % 2 = 0 := by simp [valOfNat] at hmf; omega
        have htb : a.testBit k = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp [x, hev]
        rw [he']
        exact ⟨heX, heSh, by simpa [CompilerMath.polyMulMaskAux, htb] using heRes⟩
    have hStep2 : DetSpec (.assign rX (.shiftR (.var rX) (.const 1)))
        (fun e => e rX = valOfNat x ∧ e rSh = valOfNat (b <<< k) ∧
          e rRes = valOfNat (CompilerMath.polyMulMaskAux a b (k + 1)))
        (fun _ e' => e' rX = valOfNat (x / 2) ∧ e' rSh = valOfNat (b <<< k) ∧
          e' rRes = valOfNat (CompilerMath.polyMulMaskAux a b (k + 1)))
        (fun _ => 3 * S) := by
      refine detSpec_weaken (detSpec_assign_const rX _ _ (fun _ => valOfNat (x / 2)) (3 * S)
        (fun e hP => by simp only [evalExpr, hP.1, valOfNat, Int.toNat_one, pow_one]; congr 1)
        (fun e hP => by
          have h1s : (1 : ℕ).size = 1 := nat_size_one
          simp only [evalExpr, hP.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one, h1s]
          omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨_, h2, h3⟩ he' _
      exact ⟨by rw [he', envSet_self],
             by rw [he', envSet_ne _ (by omega)]; exact h2,
             by rw [he', envSet_ne _ (by omega)]; exact h3⟩
    have hStep3 : DetSpec (.assign rSh (.add (.var rSh) (.var rSh)))
        (fun e => e rX = valOfNat (x / 2) ∧ e rSh = valOfNat (b <<< k) ∧
          e rRes = valOfNat (CompilerMath.polyMulMaskAux a b (k + 1)))
        (fun _ e' => Inv e' ∧ V e' < V env)
        (fun _ => 5 * S) := by
      refine detSpec_weaken (detSpec_assign_const rSh _ _ (fun _ => valOfNat (b <<< (k + 1))) (5 * S)
        (fun e hP => by
          simp only [evalExpr, hP.2.1, valOfNat]
          congr 1; simp only [Nat.shiftLeft_eq, pow_succ]; push_cast; ring)
        (fun e hP => by
          simp only [evalExpr, hP.2.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
          omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨h1, _, h3⟩ he' _
      refine ⟨⟨k + 1, by omega, ?_, ?_, ?_⟩, ?_⟩
      · rw [he', envSet_ne _ (by omega), h1, Nat.div_div_eq_div_mul, ← pow_succ]
      · rw [he', envSet_self]
      · rw [he', envSet_ne _ (by omega)]; exact h3
      · simp only [V, he', envSet_ne _ (by omega : rX ≠ rSh), h1, hX, natOfVal_valOfNat]
        exact nat_size_div_two_lt hxpos
    have h23 := detSpec_seq_const hStep2 hStep3
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    have h123 := detSpec_seq_const hStep1 h23
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    exact detSpec_weaken (B' := fun _ => 250 * S ^ 2) h123 (fun _ h => h) (fun _ _ _ hp _ => hp)
      (fun _ _ => by
        rw [max_eq_left (by nlinarith : 1 ≤ 240 * S ^ 2)]
        have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide) S
        nlinarith) env ⟨hX, hSh, hRes⟩
  have hWhile := detSpec_while_const (.var rX) _ Inv V a.size (250 * S ^ 2) S
    (fun env ⟨k, _, hX, _, _⟩ => by simp [V, hX]; exact nat_size_mono (Nat.div_le_self _ _))
    hBody
    (fun env ⟨k, _, hX, _, _⟩ _ => by
      have := nat_size_mono (Nat.div_le_self a (2 ^ k))
      simp only [evalExpr, hX, valOfNat, Val.bitLen_int, Int.natAbs_natCast]; omega)
    (fun env ⟨k, _, hX, _, _⟩ _ => by
      have := nat_size_mono (Nat.div_le_self a (2 ^ k))
      simp only [evalExpr, hX, valOfNat, Val.bitLen_int, Int.natAbs_natCast]; omega)
  have hI1 : DetSpec (.assign rX (.var aReg))
      (fun env => env aReg = valOfNat a ∧ env bReg = valOfNat b)
      (fun env env' => env' = envSet env rX (valOfNat a)) (fun _ => S) :=
    detSpec_assign_const rX _ _ (fun _ => valOfNat a) S
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1, valOfNat]; omega)
  have hI2 : DetSpec (.assign rSh (.var bReg))
      (fun env => env rX = valOfNat a ∧ env bReg = valOfNat b)
      (fun env env' => env' = envSet env rSh (valOfNat b)) (fun _ => S) :=
    detSpec_assign_const rSh _ _ (fun _ => valOfNat b) S
      (fun env h => by simp [evalExpr, h.2]) (fun env h => by simp [evalExpr, h.2, valOfNat]; omega)
  have hI3 : DetSpec (.assign rRes (.const 0))
      (fun env => env rX = valOfNat a ∧ env rSh = valOfNat b)
      (fun env env' => env' = envSet env rRes (valOfNat 0)) (fun _ => 2) :=
    detSpec_assign_const rRes (.const 0) _ (fun _ => valOfNat 0) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hFin : DetSpec (.assign dst (.var rRes))
      (fun env => Inv env ∧ (evalExpr env (.var rX)).1.toBool = false)
      (fun _ env' => env' dst = valOfNat (CompilerMath.polyMulMask a b)) (fun _ => S) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rRes) _
      (fun _ => valOfNat (CompilerMath.polyMulMask a b)) S ?_ ?_)
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
    · intro env ⟨⟨k, hka, hX, _, hRes⟩, hf⟩
      have hz : a / 2 ^ k = 0 := by
        simp only [evalExpr, hX, valOfNat, Val.toBool_int, decide_eq_false_iff_not, not_not] at hf
        exact Int.ofNat.inj hf
      have hkeq : k = a.size := by
        by_contra hne
        have hlt : k < a.size := by omega
        have hapos : 0 < a := by
          by_contra ha0; have : a = 0 := by omega
          subst this; simp at hlt
        have h2le : 2 ^ k ≤ a := le_trans (Nat.pow_le_pow_right (by decide) (by omega))
          (nat_two_pow_pred_le hapos)
        have : 1 ≤ a / 2 ^ k := Nat.div_pos h2le (by positivity)
        omega
      subst hkeq
      rw [nat_size_eq_bitLen] at hRes
      simpa [evalExpr, CompilerMath.polyMulMask] using hRes
    · intro env ⟨⟨k, hka, _, _, hRes⟩, _⟩
      have hs : (CompilerMath.polyMulMaskAux a b k).size ≤ b.size + k :=
        Nat.size_le.mpr (polyMulMaskAux_lt a b k)
      simp [evalExpr, hRes, valOfNat]; omega
  have hWFin := detSpec_seq_const hWhile hFin
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h3W := detSpec_seq_const hI3 hWFin
    (fun env env₁ ⟨h1, h2⟩ he₁ _ => ⟨0, Nat.zero_le _,
      by rw [he₁, envSet_ne _ (by omega)]; simpa using h1,
      by rw [he₁, envSet_ne _ (by omega)]; simpa using h2,
      by rw [he₁, envSet_self]; rfl⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23 := detSpec_seq_const hI2 h3W
    (fun env env₁ ⟨h1, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact h1,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h23
    (fun env env₁ ⟨_, hB⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ hb_ne]; exact hB⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costPolyMulMask
  have hSp : (a.size + b.size + 4) ^ 2 = S ^ 2 := rfl
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide) S
  have haS : a.size * S ≤ a.size * S ^ 2 := Nat.mul_le_mul_left _ hS2
  rw [hSp]
  nlinarith

private lemma polyOfMask_two_mul_add (u b : ℕ) (hb : b < 2) :
    CompilerMath.polyOfMask (2 * u + b) =
      CompilerMath.polyOfMask u * Polynomial.X + if b = 1 then 1 else 0 := by
  ext i
  rw [CompilerMath.coeff_polyOfMask, Polynomial.coeff_add,
    ← pow_one Polynomial.X, Polynomial.coeff_mul_X_pow']
  cases i with
  | zero =>
    simp only [Nat.not_le_of_lt (by decide : 0 < 1), ↓reduceIte, zero_add]
    rw [Nat.testBit_zero]
    interval_cases b <;> simp
  | succ i =>
    simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel,
      CompilerMath.coeff_polyOfMask]
    have hconst : (if b = 1 then (1 : Polynomial (ZMod 2)) else 0).coeff (i + 1) = 0 := by
      split_ifs <;> simp [Polynomial.coeff_one]
    rw [hconst, add_zero, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (2 * u + b) / 2 ^ (i + 1) = u / 2 ^ i := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have : (2 * u + b) / 2 = u := by omega
      rw [this]
    rw [hdiv]

/-- Binary polynomial remainder on bitmasks computing `CompilerMath.polyModMask a m` via
Horner bit-by-bit reduction. Uses 12 scratch registers `[base, base + 12)`. -/
def progPolyModMask (aReg mReg dst base : ℕ) : DetProg :=
  let rA := base
  let rM := base + 1
  let rD := base + 2
  let rJ := base + 3
  let rPow := base + 4
  let rRem := base + 5
  let rBit := base + 6
  let sub := base + 7
  .assign rA (.var aReg) ;;
  .assign rM (.var mReg) ;;
  .ite (.var rM) (
    progLog2 rM rD sub ;;
    progBitLen rA rJ sub ;;
    .assign rPow (.shiftL (.const 1) (.var rD)) ;;
    .assign rRem (.const 0) ;;
    .while (.var rJ) (
      .assign rJ (.sub (.var rJ) (.const 1)) ;;
      .assign rBit (.mod (.shiftR (.var rA) (.var rJ)) (.const 2)) ;;
      .assign rRem (.add (.add (.var rRem) (.var rRem)) (.var rBit)) ;;
      .ite (.le (.var rPow) (.var rRem))
        (progXorNat rRem rM rRem sub)
        .skip
    ) ;;
    .assign dst (.var rRem)
  ) (
    .assign dst (.var rA)
  )

lemma progPolyModMask_mods (aReg mReg dst base : ℕ) :
    ∀ r ∈ (progPolyModMask aReg mReg dst base).mods, r = dst ∨ InBlock r base 12 := by
  intro r hr
  simp only [progPolyModMask, Stmt.mods, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
    or_false] at hr
  rcases hr with rfl | rfl | ((h1 | h2 | rfl | rfl | (rfl | rfl | rfl | h3) | rfl) | rfl)
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progLog2_mods (base + 1) (base + 2) (base + 7) r h1 with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr ⟨by omega, by omega⟩
  · rcases progBitLen_mods base (base + 3) (base + 7) r h2 with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progXorNat_mods (base + 5) (base + 1) (base + 5) (base + 7) r h3 with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- Bit-cost upper bound for `progPolyModMask`. -/
def costPolyModMask (a m : ℕ) : ℕ :=
  300 * (a.size + 1) * (a.size + (m.size + 4) ^ 2) + 50 * (m.size + 4) ^ 2

theorem progPolyModMask_spec (aReg mReg dst base a m : ℕ) (hmReg : OutBlock mReg base 12) :
    DetSpec (progPolyModMask aReg mReg dst base)
      (fun env => env aReg = valOfNat a ∧ env mReg = valOfNat m)
      (fun _ env' => env' dst = valOfNat (CompilerMath.polyModMask a m))
      (fun _ => costPolyModMask a m) := by
  unfold progPolyModMask
  set rA := base
  set rM := base + 1
  set rD := base + 2
  set rJ := base + 3
  set rPow := base + 4
  set rRem := base + 5
  set rBit := base + 6
  set sub := base + 7
  set Sa := a.size + 4
  set Sm := m.size + 4
  have hSa4 : 4 ≤ Sa := by omega
  have hSm4 : 4 ≤ Sm := by omega
  have hm_ne : mReg ≠ rA := outBlock_ne_inBlock hmReg ⟨by omega, by omega⟩
  have hI1 : DetSpec (.assign rA (.var aReg))
      (fun env => env aReg = valOfNat a ∧ env mReg = valOfNat m)
      (fun env env' => env' = envSet env rA (valOfNat a)) (fun _ => Sa) :=
    detSpec_assign_const rA _ _ (fun _ => valOfNat a) Sa
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1, valOfNat]; omega)
  have hI2 : DetSpec (.assign rM (.var mReg))
      (fun env => env rA = valOfNat a ∧ env mReg = valOfNat m)
      (fun env env' => env' = envSet env rM (valOfNat m)) (fun _ => Sm) :=
    detSpec_assign_const rM _ _ (fun _ => valOfNat m) Sm
      (fun env h => by simp [evalExpr, h.2]) (fun env h => by simp [evalExpr, h.2, valOfNat]; omega)
  have hFalse : DetSpec (.assign dst (.var rA))
      (fun env => (env rA = valOfNat a ∧ env rM = valOfNat m) ∧
        (evalExpr env (.var rM)).1.toBool = false)
      (fun _ env' => env' dst = valOfNat (CompilerMath.polyModMask a m)) (fun _ => Sa) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rA) _
      (fun _ => valOfNat (CompilerMath.polyModMask a m)) Sa ?_ ?_)
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
    · intro env ⟨⟨hA, hM⟩, hmf⟩
      have hm0 : m = 0 := by simp [evalExpr, hM, valOfNat] at hmf; omega
      subst hm0; simp [evalExpr, hA, CompilerMath.polyModMask]
    · intro env ⟨⟨hA, _⟩, _⟩; simp [evalExpr, hA, valOfNat]; omega
  set Bstep : ℕ := 260 * Sm ^ 2 + 12 * Sa
  have hTrue : DetSpec
      (progLog2 rM rD sub ;;
       progBitLen rA rJ sub ;;
       .assign rPow (.shiftL (.const 1) (.var rD)) ;;
       .assign rRem (.const 0) ;;
       .while (.var rJ) (
         .assign rJ (.sub (.var rJ) (.const 1)) ;;
         .assign rBit (.mod (.shiftR (.var rA) (.var rJ)) (.const 2)) ;;
         .assign rRem (.add (.add (.var rRem) (.var rRem)) (.var rBit)) ;;
         .ite (.le (.var rPow) (.var rRem))
           (progXorNat rRem rM rRem sub)
           .skip
       ) ;;
       .assign dst (.var rRem))
      (fun env => (env rA = valOfNat a ∧ env rM = valOfNat m) ∧
        (evalExpr env (.var rM)).1.toBool = true)
      (fun _ env' => env' dst = valOfNat (CompilerMath.polyModMask a m))
      (fun _ => 1 + costLog2 m + (1 + costBitLen a + (1 + 4 * Sm +
        (1 + 2 + (1 + (a.size * (Sa + Bstep) + Sa) + Sm))))) := by
    intro env ⟨⟨hA, hM⟩, hmt⟩
    have hm0 : m ≠ 0 := by simp [evalExpr, hM, valOfNat] at hmt; omega
    set d := Nat.log 2 m
    have hd_lt : d < m.size := by
      dsimp only [d]; rw [nat_log_two_eq_size_sub_one]
      have := nat_size_pos (Nat.pos_of_ne_zero hm0); omega
    have hm_lt : m < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hm_bit : m.testBit d = true := CompilerMath.testBit_log_two hm0
    have hpow_s : (2 ^ d).size = d + 1 := nat_size_two_pow d
    set Inv : (ℕ → Val) → Prop := fun e =>
      ∃ j rem : ℕ, j ≤ a.size ∧
        e rA = valOfNat a ∧ e rM = valOfNat m ∧ e rD = valOfNat d ∧
        e rPow = valOfNat (2 ^ d) ∧ e rJ = valOfNat j ∧ e rRem = valOfNat rem ∧
        rem < 2 ^ d ∧
        ∃ q : Polynomial (ZMod 2),
          CompilerMath.polyOfMask (a / 2 ^ j) =
            CompilerMath.polyOfMask m * q + CompilerMath.polyOfMask rem
    set V : (ℕ → Val) → ℕ := fun e =>
      match natOfVal (e rJ) with
      | some j => j
      | none => 0
    have hBody : DetSpec
        (.assign rJ (.sub (.var rJ) (.const 1)) ;;
         .assign rBit (.mod (.shiftR (.var rA) (.var rJ)) (.const 2)) ;;
         .assign rRem (.add (.add (.var rRem) (.var rRem)) (.var rBit)) ;;
         .ite (.le (.var rPow) (.var rRem))
           (progXorNat rRem rM rRem sub)
           .skip)
        (fun e => Inv e ∧ (evalExpr e (.var rJ)).1.toBool = true)
        (fun e e' => Inv e' ∧ V e' < V e)
        (fun _ => Bstep) := by
      intro e ⟨⟨j, rem, hja, heA, heM, heD, hePow, heJ, heRem, hremLt, q, hq⟩, hjt⟩
      have hjpos : 0 < j := by simp [evalExpr, heJ, valOfNat] at hjt; omega
      set j' := j - 1
      have hj_eq : j = j' + 1 := by omega
      set bit := (a / 2 ^ j') % 2
      have hbit_lt : bit < 2 := Nat.mod_lt _ (by decide)
      set rem₁ := 2 * rem + bit
      have hrem1_lt : rem₁ < 2 ^ (d + 1) := by rw [pow_succ, mul_two]; omega
      have hrem1_s : rem₁.size ≤ d + 1 := Nat.size_le.mpr hrem1_lt
      have hrem_s : rem.size ≤ d := Nat.size_le.mpr hremLt
      have hj_s : j.size ≤ a.size := le_trans (nat_size_le_self j) hja
      have hj'_s : j'.size ≤ a.size := le_trans (nat_size_le_self j') (by omega)
      have hB1 : DetSpec (.assign rJ (.sub (.var rJ) (.const 1)))
          (fun s => s rA = valOfNat a ∧ s rM = valOfNat m ∧ s rD = valOfNat d ∧
            s rPow = valOfNat (2 ^ d) ∧ s rJ = valOfNat j ∧ s rRem = valOfNat rem)
          (fun _ s' => s' rA = valOfNat a ∧ s' rM = valOfNat m ∧ s' rD = valOfNat d ∧
            s' rPow = valOfNat (2 ^ d) ∧ s' rJ = valOfNat j' ∧ s' rRem = valOfNat rem)
          (fun _ => 3 * Sa) := by
        refine detSpec_weaken (detSpec_assign_const rJ _ _ (fun _ => valOfNat j') (3 * Sa)
          (fun s hP => by simp only [evalExpr, hP.2.2.2.2.1, valOfNat]; congr 1; omega)
          (fun s hP => by
            have h1s : (1 : ℕ).size = 1 := nat_size_one
            simp only [evalExpr, hP.2.2.2.2.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
              Int.natAbs_one, h1s]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro s s' ⟨h1, h2, h3, h4, _, h6⟩ hs' _
        exact ⟨by rw [hs', envSet_ne _ (by omega)]; exact h1,
               by rw [hs', envSet_ne _ (by omega)]; exact h2,
               by rw [hs', envSet_ne _ (by omega)]; exact h3,
               by rw [hs', envSet_ne _ (by omega)]; exact h4,
               by rw [hs', envSet_self],
               by rw [hs', envSet_ne _ (by omega)]; exact h6⟩
      have hB2 : DetSpec (.assign rBit (.mod (.shiftR (.var rA) (.var rJ)) (.const 2)))
          (fun s => s rA = valOfNat a ∧ s rM = valOfNat m ∧ s rD = valOfNat d ∧
            s rPow = valOfNat (2 ^ d) ∧ s rJ = valOfNat j' ∧ s rRem = valOfNat rem)
          (fun _ s' => s' rA = valOfNat a ∧ s' rM = valOfNat m ∧ s' rD = valOfNat d ∧
            s' rPow = valOfNat (2 ^ d) ∧ s' rJ = valOfNat j' ∧ s' rRem = valOfNat rem ∧
            s' rBit = valOfNat bit)
          (fun _ => 8 * Sa) := by
        refine detSpec_weaken (detSpec_assign_const rBit _ _ (fun _ => valOfNat bit) (8 * Sa)
          (fun s hP => by
            simp only [evalExpr, hP.1, hP.2.2.2.2.1, valOfNat, Int.toNat_natCast]
            congr 1)
          (fun s hP => by
            have h2s : (2 : ℕ).size = 2 := nat_size_two
            have h2na : (2 : ℤ).natAbs = 2 := by decide
            have hsh_s : (a / 2 ^ j').size ≤ a.size := nat_size_mono (Nat.div_le_self _ _)
            have hsh_na : ((a : ℤ) / (2 : ℤ) ^ j').natAbs = a / 2 ^ j' := by
              rw [show (2 : ℤ) ^ j' = ((2 ^ j' : ℕ) : ℤ) by norm_cast, ← Int.natCast_ediv,
                Int.natAbs_natCast]
            simp only [evalExpr, hP.1, hP.2.2.2.2.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
              Int.toNat_natCast, h2na, h2s, hsh_na]
            omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro s s' ⟨h1, h2, h3, h4, h5, h6⟩ hs' _
        exact ⟨by rw [hs', envSet_ne _ (by omega)]; exact h1,
               by rw [hs', envSet_ne _ (by omega)]; exact h2,
               by rw [hs', envSet_ne _ (by omega)]; exact h3,
               by rw [hs', envSet_ne _ (by omega)]; exact h4,
               by rw [hs', envSet_ne _ (by omega)]; exact h5,
               by rw [hs', envSet_ne _ (by omega)]; exact h6,
               by rw [hs', envSet_self]⟩
      have hB3 : DetSpec (.assign rRem (.add (.add (.var rRem) (.var rRem)) (.var rBit)))
          (fun s => s rA = valOfNat a ∧ s rM = valOfNat m ∧ s rD = valOfNat d ∧
            s rPow = valOfNat (2 ^ d) ∧ s rJ = valOfNat j' ∧ s rRem = valOfNat rem ∧
            s rBit = valOfNat bit)
          (fun _ s' => s' rA = valOfNat a ∧ s' rM = valOfNat m ∧ s' rD = valOfNat d ∧
            s' rPow = valOfNat (2 ^ d) ∧ s' rJ = valOfNat j' ∧ s' rRem = valOfNat rem₁)
          (fun _ => 6 * Sm) := by
        refine detSpec_weaken (detSpec_assign_const rRem _ _ (fun _ => valOfNat rem₁) (6 * Sm)
          (fun s hP => by
            simp only [evalExpr, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2, valOfNat]
            congr 1; dsimp only [rem₁]; push_cast; ring)
          (fun s hP => by
            have h2r_s : (rem + rem).size ≤ d + 1 := Nat.size_le.mpr (by rw [pow_succ, mul_two]; omega)
            have hbit_s : bit.size ≤ 1 := Nat.size_le.mpr hbit_lt
            simp only [evalExpr, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2, valOfNat, Val.bitLen_int,
              Int.natAbs_natCast, int_natAbs_natCast_add]
            omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro s s' ⟨h1, h2, h3, h4, h5, _, _⟩ hs' _
        exact ⟨by rw [hs', envSet_ne _ (by omega)]; exact h1,
               by rw [hs', envSet_ne _ (by omega)]; exact h2,
               by rw [hs', envSet_ne _ (by omega)]; exact h3,
               by rw [hs', envSet_ne _ (by omega)]; exact h4,
               by rw [hs', envSet_ne _ (by omega)]; exact h5,
               by rw [hs', envSet_self]⟩
      have hPolyStep : CompilerMath.polyOfMask (a / 2 ^ j') =
          CompilerMath.polyOfMask m * (q * Polynomial.X) + CompilerMath.polyOfMask rem₁ := by
        have hdiv : a / 2 ^ j' = 2 * (a / 2 ^ j) + bit := by
          rw [hj_eq, pow_succ, ← Nat.div_div_eq_div_mul]
          dsimp only [bit]; omega
        rw [hdiv, polyOfMask_two_mul_add _ _ hbit_lt, hq, add_mul, mul_assoc, add_assoc]
        congr 1
        exact (polyOfMask_two_mul_add rem bit hbit_lt).symm
      have hCmp : ∀ s, s rPow = valOfNat (2 ^ d) → s rRem = valOfNat rem₁ →
          (evalExpr s (.le (.var rPow) (.var rRem))).1 = .int (if 2 ^ d ≤ rem₁ then 1 else 0) ∧
          (evalExpr s (.le (.var rPow) (.var rRem))).2 ≤ 4 * Sm := by
        intro s hsP hsR
        simp only [evalExpr, hsP, hsR, valOfNat, Val.bitLen_int, Int.natAbs_natCast, hpow_s]
        constructor
        · have hiff : ((2 ^ d : ℕ) : ℤ) ≤ (rem₁ : ℤ) ↔ 2 ^ d ≤ rem₁ := by exact_mod_cast Iff.rfl
          by_cases hc : 2 ^ d ≤ rem₁
          · rw [if_pos hc, if_pos (hiff.2 hc)]
          · rw [if_neg hc, if_neg (fun h => hc (hiff.1 h))]
        · omega
      have hXorS := progXorNat_spec rRem rM rRem sub rem₁ m (Or.inl (by omega))
      have hXorC : costXorNat rem₁ m ≤ 240 * Sm ^ 2 := by
        unfold costXorNat
        have h1 : rem₁.size + m.size + 4 ≤ 2 * Sm := by omega
        have h2 : (rem₁.size + m.size + 4) ^ 2 ≤ (2 * Sm) ^ 2 := Nat.pow_le_pow_left h1 2
        have h3 : (2 * Sm) ^ 2 = 4 * Sm ^ 2 := by ring
        omega
      have hB4 : DetSpec (.ite (.le (.var rPow) (.var rRem)) (progXorNat rRem rM rRem sub) .skip)
          (fun s => s rA = valOfNat a ∧ s rM = valOfNat m ∧ s rD = valOfNat d ∧
            s rPow = valOfNat (2 ^ d) ∧ s rJ = valOfNat j' ∧ s rRem = valOfNat rem₁)
          (fun _ s' => Inv s' ∧ V s' < V e)
          (fun _ => 4 * Sm + max (240 * Sm ^ 2) 1) := by
        refine detSpec_ite_const (Bg := 4 * Sm) (fun s hP => (hCmp s hP.2.2.2.1 hP.2.2.2.2.2).2) ?_ ?_
        · refine detSpec_weaken (B' := fun _ => 240 * Sm ^ 2) hXorS
            (fun s hP => ⟨hP.1.2.2.2.2.2, hP.1.2.1⟩) ?_ (fun _ _ => hXorC)
          intro s s' ⟨⟨h1, h2, h3, h4, h5, h6⟩, hgt⟩ hp hfr
          obtain ⟨hce, _⟩ := hCmp s h4 h6
          rw [hce] at hgt
          have hge : 2 ^ d ≤ rem₁ := by by_contra hc; rw [if_neg hc] at hgt; simp at hgt
          have hno : ∀ r, r < base + 5 → r ∉ (progXorNat rRem rM rRem sub).mods := by
            intro r hr hm
            rcases progXorNat_mods rRem rM rRem sub r hm with h | ⟨ha, _⟩ <;> omega
          have hrem1_bit : rem₁.testBit d = true := by
            have hdiv1 : rem₁ / 2 ^ d = 1 := by
              have : rem₁ < 2 * 2 ^ d := by simpa [pow_succ', mul_comm] using hrem1_lt
              have hlt2 : rem₁ / 2 ^ d < 2 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at this)
              have hpos1 : 1 ≤ rem₁ / 2 ^ d := Nat.div_pos hge (by positivity)
              omega
            rw [Nat.testBit_eq_decide_div_mod_eq, hdiv1]; decide
          have hxor_lt : rem₁ ^^^ m < 2 ^ d := by
            apply CompilerMath.lt_two_pow_of_testBit_false
              (CompilerMath.xor_lt_two_pow hrem1_lt hm_lt)
            rw [Nat.testBit_xor, hrem1_bit, hm_bit]; rfl
          have hchar2 : ∀ p : Polynomial (ZMod 2), p + p = 0 := fun p => by
            ext i; simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
            generalize p.coeff i = c; fin_cases c <;> decide
          have hq' : CompilerMath.polyOfMask (a / 2 ^ j') =
              CompilerMath.polyOfMask m * (q * Polynomial.X + 1) +
                CompilerMath.polyOfMask (rem₁ ^^^ m) := by
            have hpm : CompilerMath.polyOfMask (rem₁ ^^^ m) =
                CompilerMath.polyOfMask rem₁ + CompilerMath.polyOfMask m :=
              CompilerMath.polyOfMask_xor rem₁ m
            rw [hpm, mul_add, mul_one, hPolyStep]
            calc CompilerMath.polyOfMask m * (q * Polynomial.X) + CompilerMath.polyOfMask rem₁
                = CompilerMath.polyOfMask m * (q * Polynomial.X) +
                    (CompilerMath.polyOfMask m + CompilerMath.polyOfMask m) +
                    CompilerMath.polyOfMask rem₁ := by rw [hchar2, add_zero]
              _ = CompilerMath.polyOfMask m * (q * Polynomial.X) + CompilerMath.polyOfMask m +
                    (CompilerMath.polyOfMask rem₁ + CompilerMath.polyOfMask m) := by ring
          refine ⟨⟨j', rem₁ ^^^ m, by omega,
            by rw [hfr rA (hno _ (by omega))]; exact h1,
            by rw [hfr rM (hno _ (by omega))]; exact h2,
            by rw [hfr rD (hno _ (by omega))]; exact h3,
            by rw [hfr rPow (hno _ (by omega))]; exact h4,
            by rw [hfr rJ (hno _ (by omega))]; exact h5,
            hp, hxor_lt, q * Polynomial.X + 1, hq'⟩, ?_⟩
          simp only [V, hfr rJ (hno _ (by omega)), h5, heJ, natOfVal_valOfNat]; omega
        · refine detSpec_weaken (detSpec_skip _) (fun _ h => h) ?_ (fun _ _ => le_rfl)
          intro s s' ⟨⟨h1, h2, h3, h4, h5, h6⟩, hgf⟩ hs' _
          obtain ⟨hce, _⟩ := hCmp s h4 h6
          rw [hce] at hgf
          have hlt : rem₁ < 2 ^ d := by
            by_contra hc; rw [if_pos (Nat.le_of_not_lt hc)] at hgf; simp at hgf
          rw [hs']
          refine ⟨⟨j', rem₁, by omega, h1, h2, h3, h4, h5, h6, hlt, q * Polynomial.X, hPolyStep⟩, ?_⟩
          simp only [V, h5, heJ, natOfVal_valOfNat]; omega
      have h34 := detSpec_seq_const hB3 hB4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h234 := detSpec_seq_const hB2 h34 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h1234 := detSpec_seq_const hB1 h234 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_weaken (B' := fun _ => Bstep) h1234 (fun _ h => h) (fun _ _ _ hp _ => hp)
        (fun _ _ => by
          have hSm2 : Sm ≤ Sm ^ 2 := Nat.le_self_pow (by decide) Sm
          have h1le : 1 ≤ 240 * Sm ^ 2 := by omega
          rw [max_eq_left h1le]
          dsimp only [Bstep]; omega)
        e ⟨heA, heM, heD, hePow, heJ, heRem⟩
    have hWhile := detSpec_while_const (.var rJ) _ Inv V a.size Bstep Sa
      (fun e ⟨j, _, hja, _, _, _, _, heJ, _, _, _⟩ => by simp [V, heJ]; exact hja)
      hBody
      (fun e ⟨j, _, hja, _, _, _, _, heJ, _, _, _⟩ _ => by
        have := le_trans (nat_size_le_self j) hja; simp [evalExpr, heJ, valOfNat]; omega)
      (fun e ⟨j, _, hja, _, _, _, _, heJ, _, _, _⟩ _ => by
        have := le_trans (nat_size_le_self j) hja; simp [evalExpr, heJ, valOfNat]; omega)
    have hFin : DetSpec (.assign dst (.var rRem))
        (fun e => Inv e ∧ (evalExpr e (.var rJ)).1.toBool = false)
        (fun _ e' => e' dst = valOfNat (CompilerMath.polyModMask a m)) (fun _ => Sm) := by
      refine detSpec_weaken (detSpec_assign_const dst (.var rRem) _
        (fun _ => valOfNat (CompilerMath.polyModMask a m)) Sm ?_ ?_)
        (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
      · intro e ⟨⟨j, rem, _, _, _, _, _, heJ, heRem, hremLt, q, hq⟩, hjf⟩
        have hj0 : j = 0 := by simp [evalExpr, heJ, valOfNat] at hjf; omega
        subst hj0
        simp only [pow_zero, Nat.div_one] at hq
        have hmon : (CompilerMath.polyOfMask m).Monic := CompilerMath.polyOfMask_monic hm0
        have hdeg_m : (CompilerMath.polyOfMask m).degree = (d : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree hmon.ne_zero, CompilerMath.polyOfMask_natDegree hm0]
        have hdeg_r : (CompilerMath.polyOfMask rem).degree < (CompilerMath.polyOfMask m).degree := by
          rw [hdeg_m]; exact CompilerMath.degree_polyOfMask_lt_of_lt hremLt
        have hmul0 : (CompilerMath.polyOfMask m * q) %ₘ CompilerMath.polyOfMask m = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd hmon).2 (dvd_mul_right _ _)
        have hmod : CompilerMath.polyOfMask (CompilerMath.polyModMask a m) =
            CompilerMath.polyOfMask rem := by
          rw [CompilerMath.polyOfMask_modByMonic a m hm0, hq, Polynomial.add_modByMonic, hmul0,
            zero_add, (Polynomial.modByMonic_eq_self_iff hmon).2 hdeg_r]
        have hreq : rem = CompilerMath.polyModMask a m :=
          (CompilerMath.polyOfMask_injective hmod).symm
        simp [evalExpr, heRem, hreq]
      · intro e ⟨⟨_, rem, _, _, _, _, _, _, heRem, hremLt, _⟩, _⟩
        have := Nat.size_le.mpr hremLt
        simp [evalExpr, heRem, valOfNat]; omega
    have hP1 : DetSpec (progLog2 rM rD sub)
        (fun e => e rA = valOfNat a ∧ e rM = valOfNat m)
        (fun _ e' => e' rA = valOfNat a ∧ e' rM = valOfNat m ∧ e' rD = valOfNat d)
        (fun _ => costLog2 m) := by
      refine detSpec_weaken (progLog2_spec rM rD sub m) (fun e h => h.2) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨h1, h2⟩ hp hfr
      have hno : ∀ r, r < base + 2 → r ∉ (progLog2 rM rD sub).mods := by
        intro r hr hm; rcases progLog2_mods rM rD sub r hm with h | ⟨ha, _⟩ <;> omega
      exact ⟨by rw [hfr rA (hno _ (by omega))]; exact h1,
             by rw [hfr rM (hno _ (by omega))]; exact h2, hp⟩
    have hP2 : DetSpec (progBitLen rA rJ sub)
        (fun e => e rA = valOfNat a ∧ e rM = valOfNat m ∧ e rD = valOfNat d)
        (fun _ e' => e' rA = valOfNat a ∧ e' rM = valOfNat m ∧ e' rD = valOfNat d ∧
          e' rJ = valOfNat a.size)
        (fun _ => costBitLen a) := by
      refine detSpec_weaken (progBitLen_spec rA rJ sub a) (fun e h => h.1) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨h1, h2, h3⟩ hp hfr
      have hno : ∀ r, r < base + 3 → r ∉ (progBitLen rA rJ sub).mods := by
        intro r hr hm; rcases progBitLen_mods rA rJ sub r hm with h | ⟨ha, _⟩ <;> omega
      rw [← nat_size_eq_bitLen] at hp
      exact ⟨by rw [hfr rA (hno _ (by omega))]; exact h1,
             by rw [hfr rM (hno _ (by omega))]; exact h2,
             by rw [hfr rD (hno _ (by omega))]; exact h3, hp⟩
    have hP3 : DetSpec (.assign rPow (.shiftL (.const 1) (.var rD)))
        (fun e => e rA = valOfNat a ∧ e rM = valOfNat m ∧ e rD = valOfNat d ∧
          e rJ = valOfNat a.size)
        (fun _ e' => e' rA = valOfNat a ∧ e' rM = valOfNat m ∧ e' rD = valOfNat d ∧
          e' rJ = valOfNat a.size ∧ e' rPow = valOfNat (2 ^ d))
        (fun _ => 4 * Sm) := by
      refine detSpec_weaken (detSpec_assign_const rPow _ _ (fun _ => valOfNat (2 ^ d)) (4 * Sm)
        (fun e hP => by
          simp only [evalExpr, hP.2.2.1, valOfNat, Int.toNat_natCast, one_mul]; congr 1)
        (fun e hP => by
          have h1s : (1 : ℕ).size = 1 := nat_size_one
          have hds : d.size ≤ d := nat_size_le_self d
          simp only [evalExpr, hP.2.2.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
            Int.natAbs_one, Int.toNat_natCast, h1s]
          omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨h1, h2, h3, h4⟩ he' _
      exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
             by rw [he', envSet_ne _ (by omega)]; exact h2,
             by rw [he', envSet_ne _ (by omega)]; exact h3,
             by rw [he', envSet_ne _ (by omega)]; exact h4,
             by rw [he', envSet_self]⟩
    have hP4 : DetSpec (.assign rRem (.const 0))
        (fun e => e rA = valOfNat a ∧ e rM = valOfNat m ∧ e rD = valOfNat d ∧
          e rJ = valOfNat a.size ∧ e rPow = valOfNat (2 ^ d))
        (fun _ e' => Inv e') (fun _ => 2) := by
      refine detSpec_weaken (detSpec_assign_const rRem (.const 0) _ (fun _ => valOfNat 0) 2
        (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨h1, h2, h3, h4, h5⟩ he' _
      refine ⟨a.size, 0, le_rfl,
        by rw [he', envSet_ne _ (by omega)]; exact h1,
        by rw [he', envSet_ne _ (by omega)]; exact h2,
        by rw [he', envSet_ne _ (by omega)]; exact h3,
        by rw [he', envSet_ne _ (by omega)]; exact h5,
        by rw [he', envSet_ne _ (by omega)]; exact h4,
        by rw [he', envSet_self], by positivity, 0, ?_⟩
      rw [Nat.div_eq_of_lt (nat_lt_two_pow_size a)]
      simp
    have hWFin := detSpec_seq_const hWhile hFin
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    have h4W := detSpec_seq_const hP4 hWFin
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    have h34 := detSpec_seq_const hP3 h4W
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    have h234 := detSpec_seq_const hP2 h34
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    have h1234 := detSpec_seq_const hP1 h234
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
    exact h1234 env ⟨hA, hM⟩
  have hIte := detSpec_ite_const (Bg := Sm)
    (fun env h => by simp [evalExpr, h.2, valOfNat]; omega) hTrue hFalse
  have h2Ite := detSpec_seq_const hI2 hIte
    (fun env env₁ ⟨hA, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h2Ite
    (fun env env₁ ⟨_, hM⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ hm_ne]; exact hM⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costPolyModMask costLog2 costBitLen
  have hmax : max (1 + (12 * (m.size + 4) ^ 2 + 10 * (m.size + 4)) +
      (1 + 12 * (a.size + 4) ^ 2 + (1 + 4 * Sm +
        (1 + 2 + (1 + (a.size * (Sa + Bstep) + Sa) + Sm))))) Sa =
      1 + (12 * (m.size + 4) ^ 2 + 10 * (m.size + 4)) +
      (1 + 12 * (a.size + 4) ^ 2 + (1 + 4 * Sm +
        (1 + 2 + (1 + (a.size * (Sa + Bstep) + Sa) + Sm)))) := max_eq_left (by omega)
  rw [hmax]
  dsimp only [Bstep]
  have hSap : a.size + 4 = Sa := rfl
  have hSmp : m.size + 4 = Sm := rfl
  rw [hSap, hSmp]
  have hSa_def : Sa = a.size + 4 := rfl
  have hSm2 : Sm ≤ Sm ^ 2 := Nat.le_self_pow (by decide) Sm
  have hSm16 : 16 ≤ Sm ^ 2 := by nlinarith only [hSm4]
  nlinarith only [hSa_def, hSm4, hSm2, hSm16]

/-! ### Prefix-array invariant helper and integer matrix encoding -/

/-- Prefix array `[f 0, ..., f (k - 1)]` used as a loop invariant while building `Val.arr`s. -/
def partialRow {n : ℕ} (f : Fin n → Val) (k : ℕ) (hk : k ≤ n) : Val :=
  .arr (List.ofFn (fun j : Fin k => f ⟨j.val, lt_of_lt_of_le j.isLt hk⟩))

lemma partialRow_zero {n : ℕ} (f : Fin n → Val) :
    partialRow f 0 (Nat.zero_le n) = .arr [] := rfl

lemma partialRow_full {n : ℕ} (f : Fin n → Val) :
    partialRow f n le_rfl = .arr (List.ofFn f) := rfl

lemma partialRow_valOfFinVec {α : Type*} {n : ℕ} (enc : α → Val) (f : Fin n → α) :
    partialRow (enc ∘ f) n le_rfl = valOfFinVec enc f := by
  simp [partialRow, valOfFinVec, valOfList, List.map_ofFn]; rfl

lemma partialRow_push {n : ℕ} (f : Fin n → Val) {k : ℕ} (hk : k < n) :
    Val.arr ((List.ofFn (fun j : Fin k => f ⟨j.val, lt_trans j.isLt hk⟩)) ++ [f ⟨k, hk⟩]) =
    partialRow f (k + 1) hk := by
  unfold partialRow
  rw [list_ofFn_take_append f hk]

lemma bitLen_partialRow_le {n : ℕ} (f : Fin n → Val) (k : ℕ) (hk : k ≤ n) {B : ℕ}
    (hB : ∀ j : Fin n, (f j).bitLen ≤ B) :
    (partialRow f k hk).bitLen ≤ 1 + k * (1 + B) := by
  have h := bitLen_valOfFinVec_le (enc := id)
    (f := fun j : Fin k => f ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) (B := B)
    (fun j => hB _)
  simpa [partialRow, valOfFinVec, valOfList] using h

/-! ### `evalExpr` compositional evaluation and cost lemmas -/

lemma evalExpr_var (env : ℕ → Val) (r : ℕ) :
    (evalExpr env (.var r)).1 = env r ∧ (evalExpr env (.var r)).2 = (env r).bitLen :=
  ⟨rfl, rfl⟩

lemma evalExpr_get_arr (env : ℕ → Val) (a i : Expr) (xs : List Val) (k : ℕ)
    (ha : (evalExpr env a).1 = .arr xs) (hi : (evalExpr env i).1 = valOfNat k) :
    (evalExpr env (.get a i)).1 = xs.getD k (.int 0) ∧
    (evalExpr env (.get a i)).2 = (evalExpr env a).2 + (evalExpr env i).2 +
      (Val.arr xs).bitLen + (valOfNat k).bitLen := by
  simp [evalExpr, ha, hi, valOfNat]

lemma evalExpr_len_arr (env : ℕ → Val) (a : Expr) (xs : List Val)
    (ha : (evalExpr env a).1 = .arr xs) :
    (evalExpr env (.len a)).1 = valOfNat xs.length ∧
    (evalExpr env (.len a)).2 = (evalExpr env a).2 + (Val.arr xs).bitLen := by
  simp [evalExpr, ha, valOfNat]

lemma evalExpr_push_arr (env : ℕ → Val) (a v : Expr) (xs : List Val)
    (ha : (evalExpr env a).1 = .arr xs) :
    (evalExpr env (.push a v)).1 = .arr (xs ++ [(evalExpr env v).1]) ∧
    (evalExpr env (.push a v)).2 = (evalExpr env a).2 + (evalExpr env v).2 +
      (Val.arr xs).bitLen + (evalExpr env v).1.bitLen := by
  simp [evalExpr, ha]

lemma evalExpr_get_valOfFinVec {α : Type*} {n : ℕ} (enc : α → Val) (f : Fin n → α)
    (env : ℕ → Val) (a i : Expr) {k : ℕ} (hk : k < n)
    (ha : (evalExpr env a).1 = valOfFinVec enc f) (hi : (evalExpr env i).1 = valOfNat k) :
    (evalExpr env (.get a i)).1 = enc (f ⟨k, hk⟩) ∧
    (evalExpr env (.get a i)).2 = (evalExpr env a).2 + (evalExpr env i).2 +
      (valOfFinVec enc f).bitLen + (valOfNat k).bitLen := by
  unfold valOfFinVec valOfList at ha ⊢
  obtain ⟨h1, h2⟩ := evalExpr_get_arr env a i ((List.ofFn f).map enc) k ha hi
  exact ⟨h1.trans (list_getD_valOfFinVec enc f hk), h2⟩

lemma evalExpr_len_valOfFinVec {α : Type*} {n : ℕ} (enc : α → Val) (f : Fin n → α)
    (env : ℕ → Val) (a : Expr) (ha : (evalExpr env a).1 = valOfFinVec enc f) :
    (evalExpr env (.len a)).1 = valOfNat n ∧
    (evalExpr env (.len a)).2 = (evalExpr env a).2 + (valOfFinVec enc f).bitLen := by
  unfold valOfFinVec valOfList at ha ⊢
  obtain ⟨h1, h2⟩ := evalExpr_len_arr env a ((List.ofFn f).map enc) ha
  exact ⟨by simpa using h1, h2⟩

lemma evalExpr_push_partialRow {n : ℕ} (f : Fin n → Val) {k : ℕ} (hk : k < n)
    (env : ℕ → Val) (a v : Expr)
    (ha : (evalExpr env a).1 = partialRow f k (le_of_lt hk))
    (hv : (evalExpr env v).1 = f ⟨k, hk⟩) :
    (evalExpr env (.push a v)).1 = partialRow f (k + 1) hk ∧
    (evalExpr env (.push a v)).2 = (evalExpr env a).2 + (evalExpr env v).2 +
      (partialRow f k (le_of_lt hk)).bitLen + (f ⟨k, hk⟩).bitLen := by
  unfold partialRow at ha
  obtain ⟨h1, h2⟩ := evalExpr_push_arr env a v _ ha
  rw [hv] at h1 h2
  exact ⟨h1.trans (partialRow_push f hk), h2⟩

lemma evalExpr_add_int (env : ℕ → Val) (e₁ e₂ : Expr) (z₁ z₂ : ℤ)
    (h₁ : (evalExpr env e₁).1 = valOfInt z₁) (h₂ : (evalExpr env e₂).1 = valOfInt z₂) :
    (evalExpr env (.add e₁ e₂)).1 = valOfInt (z₁ + z₂) ∧
    (evalExpr env (.add e₁ e₂)).2 = (evalExpr env e₁).2 + (evalExpr env e₂).2 +
      (valOfInt z₁).bitLen + (valOfInt z₂).bitLen := by
  simp [evalExpr, h₁, h₂, valOfInt]

lemma evalExpr_sub_int (env : ℕ → Val) (e₁ e₂ : Expr) (z₁ z₂ : ℤ)
    (h₁ : (evalExpr env e₁).1 = valOfInt z₁) (h₂ : (evalExpr env e₂).1 = valOfInt z₂) :
    (evalExpr env (.sub e₁ e₂)).1 = valOfInt (z₁ - z₂) ∧
    (evalExpr env (.sub e₁ e₂)).2 = (evalExpr env e₁).2 + (evalExpr env e₂).2 +
      (valOfInt z₁).bitLen + (valOfInt z₂).bitLen := by
  simp [evalExpr, h₁, h₂, valOfInt]

lemma evalExpr_mul_int (env : ℕ → Val) (e₁ e₂ : Expr) (z₁ z₂ : ℤ)
    (h₁ : (evalExpr env e₁).1 = valOfInt z₁) (h₂ : (evalExpr env e₂).1 = valOfInt z₂) :
    (evalExpr env (.mul e₁ e₂)).1 = valOfInt (z₁ * z₂) ∧
    (evalExpr env (.mul e₁ e₂)).2 = (evalExpr env e₁).2 + (evalExpr env e₂).2 +
      (valOfInt z₁).bitLen * (valOfInt z₂).bitLen := by
  simp [evalExpr, h₁, h₂, valOfInt]

lemma evalExpr_neg_int (env : ℕ → Val) (e : Expr) (z : ℤ)
    (h : (evalExpr env e).1 = valOfInt z) :
    (evalExpr env (eNeg e)).1 = valOfInt (-z) ∧
    (evalExpr env (eNeg e)).2 = 2 + (evalExpr env e).2 + 2 + (valOfInt z).bitLen := by
  unfold eNeg
  have h0 : (evalExpr env (.const 0)).1 = valOfInt 0 := rfl
  obtain ⟨hv, hc⟩ := evalExpr_sub_int env (.const 0) e 0 z h0 h
  simp only [zero_sub] at hv
  simp only [evalExpr, bitLen_valOfInt, Int.natAbs_zero, Nat.size_zero, zero_add] at hc
  exact ⟨hv, hc⟩

/-- Encode an `m × n` integer matrix as an `m`-element array of `n`-element integer arrays. -/
def valOfIntMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Val :=
  valOfFinVec (fun i : Fin m => valOfFinVec valOfInt (A i)) id

lemma evalExpr_get_valOfIntMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (env : ℕ → Val) (a i : Expr) {k : ℕ} (hk : k < m)
    (ha : (evalExpr env a).1 = valOfIntMat A) (hi : (evalExpr env i).1 = valOfNat k) :
    (evalExpr env (.get a i)).1 = valOfFinVec valOfInt (A ⟨k, hk⟩) ∧
    (evalExpr env (.get a i)).2 = (evalExpr env a).2 + (evalExpr env i).2 +
      (valOfIntMat A).bitLen + (valOfNat k).bitLen :=
  evalExpr_get_valOfFinVec (fun r : Fin m => valOfFinVec valOfInt (A r)) id env a i hk ha hi

lemma evalExpr_len_valOfIntMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (env : ℕ → Val) (a : Expr) (ha : (evalExpr env a).1 = valOfIntMat A) :
    (evalExpr env (.len a)).1 = valOfNat m ∧
    (evalExpr env (.len a)).2 = (evalExpr env a).2 + (valOfIntMat A).bitLen :=
  evalExpr_len_valOfFinVec (fun r : Fin m => valOfFinVec valOfInt (A r)) id env a ha

theorem valOfIntMat_inj {m n : ℕ} : Function.Injective (valOfIntMat (m := m) (n := n)) := by
  intro A B h
  unfold valOfIntMat valOfFinVec valOfList at h
  injection h with hrows
  have hfn : (fun i : Fin m => Val.arr (List.ofFn (valOfInt ∘ A i))) =
      (fun i : Fin m => Val.arr (List.ofFn (valOfInt ∘ B i))) := by
    apply List.ofFn_injective
    simpa [List.map_ofFn] using hrows
  ext i j
  have hi := congrFun hfn i
  injection hi with hlist
  exact valOfInt_inj (congrFun (List.ofFn_injective hlist) j)

/-- Maximum entry bit width `max_{i,j} (A i j).natAbs.size` of an integer matrix. -/
def intMatMaxBits {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  Finset.univ.sup fun p : Fin m × Fin n => (A p.1 p.2).natAbs.size

lemma natAbs_size_le_intMatMaxBits {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) (j : Fin n) : (A i j).natAbs.size ≤ intMatMaxBits A :=
  Finset.le_sup (f := fun p : Fin m × Fin n => (A p.1 p.2).natAbs.size) (Finset.mem_univ (i, j))

lemma bitLen_valOfIntRow_le {n : ℕ} (row : Fin n → ℤ) {b : ℕ}
    (hb : ∀ j : Fin n, (row j).natAbs.size ≤ b) :
    (valOfFinVec valOfInt row).bitLen ≤ 1 + n * (b + 3) := by
  have h := bitLen_valOfFinVec_le (enc := valOfInt) (f := row) (B := b + 2)
    (fun j => by simp only [bitLen_valOfInt]; have := hb j; omega)
  simpa [show 1 + (b + 2) = b + 3 by omega] using h

lemma bitLen_valOfIntMat_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) {b : ℕ}
    (hb : ∀ i j, (A i j).natAbs.size ≤ b) :
    (valOfIntMat A).bitLen ≤ 1 + 2 * m + m * n * (b + 3) := by
  have hrow : ∀ i : Fin m, (valOfFinVec valOfInt (A i)).bitLen ≤ 1 + n * (b + 3) :=
    fun i => bitLen_valOfIntRow_le (A i) (hb i)
  have hall := bitLen_valOfFinVec_le
    (enc := fun i : Fin m => valOfFinVec valOfInt (A i))
    (f := id) (B := 1 + n * (b + 3)) (fun i => hrow i)
  have heq : 1 + m * (1 + (1 + n * (b + 3))) = 1 + 2 * m + m * n * (b + 3) := by ring
  exact le_trans hall heq.le

lemma bitLen_valOfIntMat_maxBits {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (valOfIntMat A).bitLen ≤ 1 + 2 * m + m * n * (intMatMaxBits A + 3) :=
  bitLen_valOfIntMat_le A (natAbs_size_le_intMatMaxBits A)

lemma int_natAbs_add_size_le (x y : ℤ) :
    (x + y).natAbs.size ≤ max x.natAbs.size y.natAbs.size + 1 :=
  le_trans (nat_size_mono (Int.natAbs_add_le x y)) (nat_size_add_le x.natAbs y.natAbs)

lemma int_natAbs_sub_size_le (x y : ℤ) :
    (x - y).natAbs.size ≤ max x.natAbs.size y.natAbs.size + 1 := by
  have hsub : (x - y).natAbs ≤ x.natAbs + y.natAbs := by
    simpa [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le x (-y)
  exact le_trans (nat_size_mono hsub) (nat_size_add_le x.natAbs y.natAbs)

lemma int_natAbs_mul_size_le (x y : ℤ) :
    (x * y).natAbs.size ≤ x.natAbs.size + y.natAbs.size := by
  rw [Int.natAbs_mul]
  exact nat_size_mul_le x.natAbs y.natAbs

/-! ### `progIntMatAdd` and `progIntMatSub` -/

/-- Entrywise integer matrix addition (`isSub = false`) or subtraction (`isSub = true`).
Uses 10 scratch registers `[base, base + 10)`. -/
def progIntMatBinOp (isSub : Bool) (aReg bReg dst base : ℕ) : DetProg :=
  let rA := base
  let rB := base + 1
  let rM := base + 2
  let rN := base + 3
  let rI := base + 4
  let rJ := base + 5
  let rRowA := base + 6
  let rRowB := base + 7
  let rOutRow := base + 8
  let rOut := base + 9
  .assign rA (.var aReg) ;;
  .assign rB (.var bReg) ;;
  .assign rM (.len (.var rA)) ;;
  .assign rOut .emptyArr ;;
  progFor rI rM (
    .assign rRowA (.get (.var rA) (.var rI)) ;;
    .assign rRowB (.get (.var rB) (.var rI)) ;;
    .assign rN (.len (.var rRowA)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rN (
      .assign rOutRow (.push (.var rOutRow)
        (if isSub then .sub (.get (.var rRowA) (.var rJ)) (.get (.var rRowB) (.var rJ))
         else .add (.get (.var rRowA) (.var rJ)) (.get (.var rRowB) (.var rJ))))
    ) ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  ) ;;
  .assign dst (.var rOut)

/-- Entrywise addition `A + B` of `m × n` integer matrices. Uses `[base, base + 10)`. -/
def progIntMatAdd (aReg bReg dst base : ℕ) : DetProg :=
  progIntMatBinOp false aReg bReg dst base

/-- Entrywise subtraction `A - B` of `m × n` integer matrices. Uses `[base, base + 10)`. -/
def progIntMatSub (aReg bReg dst base : ℕ) : DetProg :=
  progIntMatBinOp true aReg bReg dst base

lemma progIntMatBinOp_mods (isSub : Bool) (aReg bReg dst base : ℕ) :
    ∀ r ∈ (progIntMatBinOp isSub aReg bReg dst base).mods, r = dst ∨ InBlock r base 10 := by
  intro r hr
  simp only [progIntMatBinOp, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | (rfl | rfl | rfl | rfl | rfl | (rfl | rfl) | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

lemma progIntMatAdd_mods (aReg bReg dst base : ℕ) :
    ∀ r ∈ (progIntMatAdd aReg bReg dst base).mods, r = dst ∨ InBlock r base 10 :=
  progIntMatBinOp_mods false aReg bReg dst base

lemma progIntMatSub_mods (aReg bReg dst base : ℕ) :
    ∀ r ∈ (progIntMatSub aReg bReg dst base).mods, r = dst ∨ InBlock r base 10 :=
  progIntMatBinOp_mods true aReg bReg dst base

/-- Bit-cost upper bound for `progIntMatAdd` / `progIntMatSub`. -/
def costIntMatBinOp (m n b : ℕ) : ℕ :=
  64 * (m + 1) * (n + 1) * (m + n + 2) * (b + 6)

theorem progIntMatBinOp_spec (isSub : Bool) (aReg bReg dst base m n : ℕ)
    (A B : Matrix (Fin m) (Fin n) ℤ) (hbReg : OutBlock bReg base 10) :
    DetSpec (progIntMatBinOp isSub aReg bReg dst base)
      (fun env => env aReg = valOfIntMat A ∧ env bReg = valOfIntMat B)
      (fun _ env' => env' dst = valOfIntMat (if isSub then A - B else A + B))
      (fun _ => costIntMatBinOp m n (max (intMatMaxBits A) (intMatMaxBits B))) := by
  unfold progIntMatBinOp
  set rA := base
  set rB := base + 1
  set rM := base + 2
  set rN := base + 3
  set rI := base + 4
  set rJ := base + 5
  set rRowA := base + 6
  set rRowB := base + 7
  set rOutRow := base + 8
  set rOut := base + 9
  set b := max (intMatMaxBits A) (intMatMaxBits B)
  set C : Matrix (Fin m) (Fin n) ℤ := if isSub then A - B else A + B
  have hb_ne : bReg ≠ rA := outBlock_ne_inBlock hbReg ⟨by omega, by omega⟩
  have hAb : ∀ i j, (A i j).natAbs.size ≤ b :=
    fun i j => le_trans (natAbs_size_le_intMatMaxBits A i j) (le_max_left _ _)
  have hBb : ∀ i j, (B i j).natAbs.size ≤ b :=
    fun i j => le_trans (natAbs_size_le_intMatMaxBits B i j) (le_max_right _ _)
  have hCb : ∀ i j, (C i j).natAbs.size ≤ b + 1 := by
    intro i j
    cases isSub
    · simp only [C, Bool.false_eq_true, ↓reduceIte, Matrix.add_apply]
      have h := int_natAbs_add_size_le (A i j) (B i j)
      have ha := hAb i j; have hb' := hBb i j; omega
    · simp only [C, ↓reduceIte, Matrix.sub_apply]
      have h := int_natAbs_sub_size_le (A i j) (B i j)
      have ha := hAb i j; have hb' := hBb i j; omega
  set R := 1 + n * (b + 4)
  set M_sz := 1 + 2 * m + m * n * (b + 4)
  have hLenA : (valOfIntMat A).bitLen ≤ M_sz := by
    have h := bitLen_valOfIntMat_le A hAb
    have : m * n * (b + 3) ≤ m * n * (b + 4) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hLenB : (valOfIntMat B).bitLen ≤ M_sz := by
    have h := bitLen_valOfIntMat_le B hBb
    have : m * n * (b + 3) ≤ m * n * (b + 4) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hLenC : (valOfIntMat C).bitLen ≤ M_sz := bitLen_valOfIntMat_le C hCb
  have hRowA_bl : ∀ i : Fin m, (valOfFinVec valOfInt (A i)).bitLen ≤ R := fun i => by
    have h := bitLen_valOfIntRow_le (A i) (hAb i)
    have : n * (b + 3) ≤ n * (b + 4) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hRowB_bl : ∀ i : Fin m, (valOfFinVec valOfInt (B i)).bitLen ≤ R := fun i => by
    have h := bitLen_valOfIntRow_le (B i) (hBb i)
    have : n * (b + 3) ≤ n * (b + 4) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hRowC_bl : ∀ i : Fin m, (valOfFinVec valOfInt (C i)).bitLen ≤ R := fun i =>
    bitLen_valOfIntRow_le (C i) (hCb i)
  have hms : m.size ≤ m := nat_size_le_self m
  have hns : n.size ≤ n := nat_size_le_self n
  set B_in : ℕ := 8 * R + 6 * n + 20 * (b + 6)
  set B_forJ : ℕ := 1 + 2 + (n * ((5 * n.size + 17) + (1 + B_in + (2 * n.size + 10))) + (5 * n.size + 17))
  set B_outer : ℕ := 1 + (2 * M_sz + 2 * m + 6) + (1 + (2 * M_sz + 2 * m + 6) +
    (1 + (2 * R) + (1 + 1 + (1 + B_forJ + (2 * M_sz + 2 * R)))))
  set rowF : Fin m → Val := fun i => valOfFinVec valOfInt (C i)
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ m, env rA = valOfIntMat A ∧ env rB = valOfIntMat B ∧
      env rOut = partialRow rowF i hi
  set bodyJ : DetProg := .assign rOutRow (.push (.var rOutRow)
    (if isSub then .sub (.get (.var rRowA) (.var rJ)) (.get (.var rRowB) (.var rJ))
     else .add (.get (.var rRowA) (.var rJ)) (.get (.var rRowB) (.var rJ))))
  set bodyI : DetProg :=
    .assign rRowA (.get (.var rA) (.var rI)) ;;
    .assign rRowB (.get (.var rB) (.var rI)) ;;
    .assign rN (.len (.var rRowA)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rN bodyJ ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  have hForI := detSpec_for rI rM m bodyI OuterInv B_outer (by omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (fun i env v ⟨hi, h1, h2, h3⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3⟩)
    (fun i hi => by
      set iF : Fin m := ⟨i, hi⟩
      set colF : Fin n → Val := fun j => valOfInt (C iF j)
      have his : i.size ≤ m := le_trans (nat_size_le_self i) (le_of_lt hi)
      have hG1 : DetSpec (.assign rRowA (.get (.var rA) (.var rI)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m)
          (fun _ e' => OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rM = valOfNat m ∧
            e' rRowA = valOfFinVec valOfInt (A iF))
          (fun _ => 2 * M_sz + 2 * m + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRowA _ _
          (fun _ => valOfFinVec valOfInt (A iF)) (2 * M_sz + 2 * m + 6)
          (fun e ⟨⟨_, hA, _, _⟩, hI, _⟩ =>
            (evalExpr_get_valOfIntMat A e (.var rA) (.var rI) hi hA hI).1)
          (fun e ⟨⟨_, hA, _, _⟩, hI, _⟩ => by
            have hc := (evalExpr_get_valOfIntMat A e (.var rA) (.var rI) hi hA hI).2
            rw [hc]; simp only [evalExpr, hA, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hB, hO⟩, hI, hM⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hB,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_self]⟩
      have hG2 : DetSpec (.assign rRowB (.get (.var rB) (.var rI)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m ∧
            e rRowA = valOfFinVec valOfInt (A iF))
          (fun _ e' => OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rM = valOfNat m ∧
            e' rRowA = valOfFinVec valOfInt (A iF) ∧ e' rRowB = valOfFinVec valOfInt (B iF))
          (fun _ => 2 * M_sz + 2 * m + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRowB _ _
          (fun _ => valOfFinVec valOfInt (B iF)) (2 * M_sz + 2 * m + 6)
          (fun e ⟨⟨_, _, hB, _⟩, hI, _, _⟩ =>
            (evalExpr_get_valOfIntMat B e (.var rB) (.var rI) hi hB hI).1)
          (fun e ⟨⟨_, _, hB, _⟩, hI, _, _⟩ => by
            have hc := (evalExpr_get_valOfIntMat B e (.var rB) (.var rI) hi hB hI).2
            rw [hc]; simp only [evalExpr, hB, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hB, hO⟩, hI, hM, hRA⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hB,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact hRA,
          by rw [he', envSet_self]⟩
      have hG3 : DetSpec (.assign rN (.len (.var rRowA)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m ∧
            e rRowA = valOfFinVec valOfInt (A iF) ∧ e rRowB = valOfFinVec valOfInt (B iF))
          (fun _ e' => OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rM = valOfNat m ∧
            e' rRowA = valOfFinVec valOfInt (A iF) ∧ e' rRowB = valOfFinVec valOfInt (B iF) ∧
            e' rN = valOfNat n)
          (fun _ => 2 * R) := by
        refine detSpec_weaken (detSpec_assign_const rN _ _ (fun _ => valOfNat n) (2 * R)
          (fun e ⟨_, _, _, hRA, _⟩ => (evalExpr_len_valOfFinVec valOfInt (A iF) e (.var rRowA) hRA).1)
          (fun e ⟨_, _, _, hRA, _⟩ => by
            have hc := (evalExpr_len_valOfFinVec valOfInt (A iF) e (.var rRowA) hRA).2
            have := hRowA_bl iF
            rw [hc]; simp only [evalExpr, hRA]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hB, hO⟩, hI, hM, hRA, hRB⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hB,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact hRA,
          by rw [he', envSet_ne _ (by omega)]; exact hRB,
          by rw [he', envSet_self]⟩
      have hG4 : DetSpec (.assign rOutRow .emptyArr)
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m ∧
            e rRowA = valOfFinVec valOfInt (A iF) ∧ e rRowB = valOfFinVec valOfInt (B iF) ∧
            e rN = valOfNat n)
          (fun _ e' => (OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rM = valOfNat m ∧
            e' rRowA = valOfFinVec valOfInt (A iF) ∧ e' rRowB = valOfFinVec valOfInt (B iF) ∧
            e' rOutRow = partialRow colF 0 (Nat.zero_le n)) ∧ e' rN = valOfNat n)
          (fun _ => 1) := by
        refine detSpec_weaken (detSpec_assign_const rOutRow .emptyArr _ (fun _ => .arr []) 1
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hB, hO⟩, hI, hM, hRA, hRB, hN⟩ he' _
        exact ⟨⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hB,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact hRA,
          by rw [he', envSet_ne _ (by omega)]; exact hRB,
          by rw [he', envSet_self]; rfl⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hN⟩
      set InnerInv : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ n, OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m ∧
          e rRowA = valOfFinVec valOfInt (A iF) ∧ e rRowB = valOfFinVec valOfInt (B iF) ∧
          e rOutRow = partialRow colF j hj
      have hForJ := detSpec_for rJ rN n bodyJ InnerInv B_in (by omega)
        (by simp [bodyJ, Stmt.mods]; omega) (by simp [bodyJ, Stmt.mods]; omega)
        (fun j e v ⟨hj, ⟨hi', hA, hB, hO⟩, hI, hM, hRA, hRB, hOR⟩ =>
          ⟨hj, ⟨hi', by rw [envSet_ne _ (by omega)]; exact hA,
            by rw [envSet_ne _ (by omega)]; exact hB,
            by rw [envSet_ne _ (by omega)]; exact hO⟩,
            by rw [envSet_ne _ (by omega)]; exact hI,
            by rw [envSet_ne _ (by omega)]; exact hM,
            by rw [envSet_ne _ (by omega)]; exact hRA,
            by rw [envSet_ne _ (by omega)]; exact hRB,
            by rw [envSet_ne _ (by omega)]; exact hOR⟩)
        (fun j hj => by
          set jF : Fin n := ⟨j, hj⟩
          have hjs : j.size ≤ n := le_trans (nat_size_le_self j) (le_of_lt hj)
          have hOR_bl : (partialRow colF j (le_of_lt hj)).bitLen ≤ R := by
            have h1 := bitLen_partialRow_le colF j (le_of_lt hj) (B := b + 3)
              (fun k => by simp only [colF, bitLen_valOfInt]; have := hCb iF k; omega)
            have h2 : j * (1 + (b + 3)) ≤ n * (b + 4) := by
              rw [show 1 + (b + 3) = b + 4 by omega]
              exact Nat.mul_le_mul_right _ (le_of_lt hj)
            omega
          refine detSpec_weaken (detSpec_assign_const rOutRow
            (.push (.var rOutRow)
              (if isSub then .sub (.get (.var rRowA) (.var rJ)) (.get (.var rRowB) (.var rJ))
               else .add (.get (.var rRowA) (.var rJ)) (.get (.var rRowB) (.var rJ))))
            _ (fun _ => partialRow colF (j + 1) hj) B_in ?_ ?_)
            (fun _ h => h) ?_ (fun _ _ => le_rfl)
          · intro e ⟨⟨_, _, _, _, hRA, hRB, hOR⟩, hJ, _⟩
            obtain ⟨h1, _⟩ := evalExpr_get_valOfFinVec valOfInt (A iF) e (.var rRowA) (.var rJ) hj hRA hJ
            obtain ⟨h2, _⟩ := evalExpr_get_valOfFinVec valOfInt (B iF) e (.var rRowB) (.var rJ) hj hRB hJ
            cases isSub
            · simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨h3, _⟩ := evalExpr_add_int e (.get (.var rRowA) (.var rJ))
                (.get (.var rRowB) (.var rJ)) (A iF jF) (B iF jF) h1 h2
              exact (evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR (by simpa [colF, C] using h3)).1
            · simp only [↓reduceIte]
              obtain ⟨h3, _⟩ := evalExpr_sub_int e (.get (.var rRowA) (.var rJ))
                (.get (.var rRowB) (.var rJ)) (A iF jF) (B iF jF) h1 h2
              exact (evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR (by simpa [colF, C] using h3)).1
          · intro e ⟨⟨_, _, _, _, hRA, hRB, hOR⟩, hJ, _⟩
            obtain ⟨h1, c1⟩ := evalExpr_get_valOfFinVec valOfInt (A iF) e (.var rRowA) (.var rJ) hj hRA hJ
            obtain ⟨h2, c2⟩ := evalExpr_get_valOfFinVec valOfInt (B iF) e (.var rRowB) (.var rJ) hj hRB hJ
            have hR1 := hRowA_bl iF; have hR2 := hRowB_bl iF
            have ha := hAb iF jF; have hb' := hBb iF jF
            have hcf : (colF ⟨j, hj⟩).bitLen ≤ b + 3 := by
              simp only [colF, bitLen_valOfInt]; have := hCb iF ⟨j, hj⟩; omega
            cases isSub
            · simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨h3, c3⟩ := evalExpr_add_int e (.get (.var rRowA) (.var rJ))
                (.get (.var rRowB) (.var rJ)) (A iF jF) (B iF jF) h1 h2
              obtain ⟨_, c4⟩ := evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR (by simpa [colF, C] using h3)
              rw [c4, c3, c1, c2]
              simp only [evalExpr, hOR, hRA, hRB, hJ, bitLen_valOfNat, bitLen_valOfInt]
              omega
            · simp only [↓reduceIte]
              obtain ⟨h3, c3⟩ := evalExpr_sub_int e (.get (.var rRowA) (.var rJ))
                (.get (.var rRowB) (.var rJ)) (A iF jF) (B iF jF) h1 h2
              obtain ⟨_, c4⟩ := evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR (by simpa [colF, C] using h3)
              rw [c4, c3, c1, c2]
              simp only [evalExpr, hOR, hRA, hRB, hJ, bitLen_valOfNat, bitLen_valOfInt]
              omega
          · intro e e' ⟨⟨_, ⟨hi', hA, hB, hO⟩, hI, hM, hRA, hRB, _⟩, _, _⟩ he' _
            exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hB,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hI,
              by rw [he', envSet_ne _ (by omega)]; exact hM,
              by rw [he', envSet_ne _ (by omega)]; exact hRA,
              by rw [he', envSet_ne _ (by omega)]; exact hRB,
              by rw [he', envSet_self]⟩)
      have hPushOut : DetSpec (.assign rOut (.push (.var rOut) (.var rOutRow)))
          (fun e => InnerInv n e ∧ e rJ = valOfNat n ∧ e rN = valOfNat n)
          (fun _ e' => OuterInv (i + 1) e')
          (fun _ => 2 * M_sz + 2 * R) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _ (fun _ => partialRow rowF (i + 1) hi)
          (2 * M_sz + 2 * R)
          (fun e ⟨⟨_, ⟨_, _, _, hO⟩, _, _, _, _, hOR⟩, _, _⟩ =>
            (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO
              (hOR.trans (partialRow_valOfFinVec valOfInt (C iF)))).1)
          (fun e ⟨⟨_, ⟨hi', _, _, hO⟩, _, _, _, _, hOR⟩, _, _⟩ => by
            have hOR' : e rOutRow = rowF ⟨i, hi⟩ :=
              hOR.trans (partialRow_valOfFinVec valOfInt (C iF))
            have hc := (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO hOR').2
            have h1 := bitLen_partialRow_le rowF i hi' (B := R) hRowC_bl
            have h2 : i * (1 + R) ≤ m * (1 + R) := Nat.mul_le_mul_right _ hi'
            have h3 : 1 + m * (1 + R) = M_sz := by dsimp only [R, M_sz]; ring
            have h4 : (rowF ⟨i, hi⟩).bitLen ≤ R := hRowC_bl ⟨i, hi⟩
            rw [hc]; simp only [evalExpr, hO, hOR']; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, ⟨_, hA, hB, _⟩, _, _, _, _, _⟩, _, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hB, by rw [he', envSet_self]⟩
      have h56 := detSpec_seq_const hForJ hPushOut (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h456 := detSpec_seq_const hG4 h56
        (fun _ _ _ ⟨h1, h2⟩ _ => ⟨⟨Nat.zero_le n, h1⟩, h2⟩) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h3456 := detSpec_seq_const hG3 h456 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h23456 := detSpec_seq_const hG2 h3456 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const hG1 h23456 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
  have hI1 : DetSpec (.assign rA (.var aReg))
      (fun env => env aReg = valOfIntMat A ∧ env bReg = valOfIntMat B)
      (fun env env' => env' = envSet env rA (valOfIntMat A)) (fun _ => M_sz) :=
    detSpec_assign_const rA _ _ (fun _ => valOfIntMat A) M_sz
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1]; exact hLenA)
  have hI2 : DetSpec (.assign rB (.var bReg))
      (fun env => env rA = valOfIntMat A ∧ env bReg = valOfIntMat B)
      (fun env env' => env' = envSet env rB (valOfIntMat B)) (fun _ => M_sz) :=
    detSpec_assign_const rB _ _ (fun _ => valOfIntMat B) M_sz
      (fun env h => by simp [evalExpr, h.2]) (fun env h => by simp [evalExpr, h.2]; exact hLenB)
  have hI3 : DetSpec (.assign rM (.len (.var rA)))
      (fun env => env rA = valOfIntMat A ∧ env rB = valOfIntMat B)
      (fun env env' => env' = envSet env rM (valOfNat m)) (fun _ => 2 * M_sz) :=
    detSpec_assign_const rM _ _ (fun _ => valOfNat m) (2 * M_sz)
      (fun env h => (evalExpr_len_valOfIntMat A env (.var rA) h.1).1)
      (fun env h => by
        have hc := (evalExpr_len_valOfIntMat A env (.var rA) h.1).2
        rw [hc]; simp only [evalExpr, h.1]; omega)
  have hI4 : DetSpec (.assign rOut .emptyArr)
      (fun env => env rA = valOfIntMat A ∧ env rB = valOfIntMat B ∧ env rM = valOfNat m)
      (fun _ env' => OuterInv 0 env' ∧ env' rM = valOfNat m) (fun _ => 1) := by
    refine detSpec_weaken (detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro env env' ⟨hA, hB, hM⟩ he' _
    exact ⟨⟨Nat.zero_le m, by rw [he', envSet_ne _ (by omega)]; exact hA,
      by rw [he', envSet_ne _ (by omega)]; exact hB, by rw [he', envSet_self]; rfl⟩,
      by rw [he', envSet_ne _ (by omega)]; exact hM⟩
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun env => OuterInv m env ∧ env rI = valOfNat m ∧ env rM = valOfNat m)
      (fun _ env' => env' dst = valOfIntMat C) (fun _ => M_sz) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfIntMat C) M_sz
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        simp only [evalExpr, hO]
        exact partialRow_valOfFinVec (fun i : Fin m => valOfFinVec valOfInt (C i)) id)
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        have hEq : partialRow rowF m le_rfl = valOfIntMat C :=
          partialRow_valOfFinVec (fun i : Fin m => valOfFinVec valOfInt (C i)) id
        simp only [evalExpr, hO, hEq]; exact hLenC))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have h56 := detSpec_seq_const hForI hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h456 := detSpec_seq_const hI4 h56 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h3456 := detSpec_seq_const hI3 h456
    (fun env env₁ ⟨hA, hB⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA,
      by rw [he₁, envSet_ne _ (by omega)]; exact hB, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h23456 := detSpec_seq_const hI2 h3456
    (fun env env₁ ⟨hA, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h23456
    (fun env env₁ ⟨_, hB⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ hb_ne]; exact hB⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costIntMatBinOp
  set P := (m + 1) * (n + 1) * (m + n + 2) * (b + 6)
  have hR_le : R ≤ (n + 1) * (b + 6) := by dsimp only [R]; nlinarith
  have hM_le : M_sz ≤ (m + 1) * (n + 1) * (b + 6) := by dsimp only [M_sz]; nlinarith
  have hBin_le : B_in ≤ 28 * (n + 1) * (b + 6) := by dsimp only [B_in]; nlinarith
  have hForJ_le : B_forJ ≤ 35 * (n + 1) * (n + 1) * (b + 6) := by
    dsimp only [B_forJ]
    have h1 : (5 * n.size + 17) + (1 + B_in + (2 * n.size + 10)) ≤ 34 * (n + 1) * (b + 6) := by nlinarith
    have h2 : n * ((5 * n.size + 17) + (1 + B_in + (2 * n.size + 10))) ≤
        n * (34 * (n + 1) * (b + 6)) := Nat.mul_le_mul_left n h1
    nlinarith
  have hOut_le : B_outer ≤ 50 * (n + 1) * (m + n + 2) * (b + 6) := by
    dsimp only [B_outer]
    have hmn : (n + 1) * (n + 1) ≤ (n + 1) * (m + n + 2) := Nat.mul_le_mul_left _ (by omega)
    have hmn2 : (m + 1) * (n + 1) ≤ (n + 1) * (m + n + 2) := by
      rw [mul_comm (m + 1)]; exact Nat.mul_le_mul_left _ (by omega)
    have h1 := Nat.mul_le_mul_right (b + 6) hmn
    have h2 := Nat.mul_le_mul_right (b + 6) hmn2
    have h3 : (n + 1) * (b + 6) ≤ (n + 1) * (m + n + 2) * (b + 6) :=
      Nat.mul_le_mul_right (b + 6) (Nat.le_mul_of_pos_right _ (by omega))
    have h4 : 4 * m + 18 ≤ 3 * ((n + 1) * (m + n + 2) * (b + 6)) := by
      have : m + 1 ≤ (n + 1) * (m + n + 2) := by nlinarith
      nlinarith only [this]
    nlinarith only [hForJ_le, hM_le, hR_le, h1, h2, h3, h4]
  have hStep_le : (5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10)) ≤
      54 * (n + 1) * (m + n + 2) * (b + 6) := by
    have h1 : m + 1 ≤ (n + 1) * (m + n + 2) := by nlinarith
    have h2 : 7 * m + 28 ≤ 4 * ((n + 1) * (m + n + 2) * (b + 6)) := by nlinarith only [h1]
    nlinarith only [hOut_le, hms, h2]
  have hmStep : m * ((5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10))) ≤ 54 * P := by
    calc m * ((5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10)))
        ≤ (m + 1) * (54 * (n + 1) * (m + n + 2) * (b + 6)) := Nat.mul_le_mul (by omega) hStep_le
      _ = 54 * P := by dsimp only [P]; ring
  have hM_P : M_sz ≤ P := by
    have h1 : (m + 1) * (n + 1) ≤ (m + 1) * (n + 1) * (m + n + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    exact le_trans hM_le (Nat.mul_le_mul_right (b + 6) h1)
  have hm_P : 5 * m.size + 36 ≤ 3 * P := by
    have h1 : 12 * (m + 1) ≤ P := by
      dsimp only [P]
      calc 12 * (m + 1) = (m + 1) * 1 * 2 * 6 := by ring
        _ ≤ (m + 1) * (n + 1) * (m + n + 2) * (b + 6) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega)
    omega
  rw [show 64 * (m + 1) * (n + 1) * (m + n + 2) * (b + 6) = 64 * P by dsimp only [P]; ring]
  omega

theorem progIntMatAdd_spec (aReg bReg dst base m n : ℕ)
    (A B : Matrix (Fin m) (Fin n) ℤ) (hbReg : OutBlock bReg base 10) :
    DetSpec (progIntMatAdd aReg bReg dst base)
      (fun env => env aReg = valOfIntMat A ∧ env bReg = valOfIntMat B)
      (fun _ env' => env' dst = valOfIntMat (A + B))
      (fun _ => costIntMatBinOp m n (max (intMatMaxBits A) (intMatMaxBits B))) :=
  progIntMatBinOp_spec false aReg bReg dst base m n A B hbReg

theorem progIntMatSub_spec (aReg bReg dst base m n : ℕ)
    (A B : Matrix (Fin m) (Fin n) ℤ) (hbReg : OutBlock bReg base 10) :
    DetSpec (progIntMatSub aReg bReg dst base)
      (fun env => env aReg = valOfIntMat A ∧ env bReg = valOfIntMat B)
      (fun _ env' => env' dst = valOfIntMat (A - B))
      (fun _ => costIntMatBinOp m n (max (intMatMaxBits A) (intMatMaxBits B))) :=
  progIntMatBinOp_spec true aReg bReg dst base m n A B hbReg

/-! ### `progIntMatNeg` and `progIntMatScale` -/

/-- Entrywise integer matrix negation `-A`. Uses 8 scratch registers `[base, base + 8)`. -/
def progIntMatNeg (aReg dst base : ℕ) : DetProg :=
  let rA := base
  let rM := base + 1
  let rN := base + 2
  let rI := base + 3
  let rJ := base + 4
  let rRowA := base + 5
  let rOutRow := base + 6
  let rOut := base + 7
  .assign rA (.var aReg) ;;
  .assign rM (.len (.var rA)) ;;
  .assign rOut .emptyArr ;;
  progFor rI rM (
    .assign rRowA (.get (.var rA) (.var rI)) ;;
    .assign rN (.len (.var rRowA)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rN (
      .assign rOutRow (.push (.var rOutRow) (eNeg (.get (.var rRowA) (.var rJ))))
    ) ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  ) ;;
  .assign dst (.var rOut)

lemma progIntMatNeg_mods (aReg dst base : ℕ) :
    ∀ r ∈ (progIntMatNeg aReg dst base).mods, r = dst ∨ InBlock r base 8 := by
  intro r hr
  simp only [progIntMatNeg, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | (rfl | rfl | rfl | rfl | (rfl | rfl) | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progIntMatNeg`. -/
def costIntMatNeg (m n b : ℕ) : ℕ :=
  54 * (m + 1) * (n + 1) * (m + n + 2) * (b + 6)

theorem progIntMatNeg_spec (aReg dst base m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    DetSpec (progIntMatNeg aReg dst base)
      (fun env => env aReg = valOfIntMat A)
      (fun _ env' => env' dst = valOfIntMat (-A))
      (fun _ => costIntMatNeg m n (intMatMaxBits A)) := by
  unfold progIntMatNeg
  set rA := base
  set rM := base + 1
  set rN := base + 2
  set rI := base + 3
  set rJ := base + 4
  set rRowA := base + 5
  set rOutRow := base + 6
  set rOut := base + 7
  set b := intMatMaxBits A
  have hAb : ∀ i j, (A i j).natAbs.size ≤ b := natAbs_size_le_intMatMaxBits A
  have hNb : ∀ i j, ((-A) i j).natAbs.size ≤ b := fun i j => by
    simp only [Matrix.neg_apply, Int.natAbs_neg]; exact hAb i j
  set R := 1 + n * (b + 3)
  set M_sz := 1 + 2 * m + m * n * (b + 3)
  have hLenA : (valOfIntMat A).bitLen ≤ M_sz := bitLen_valOfIntMat_le A hAb
  have hLenN : (valOfIntMat (-A)).bitLen ≤ M_sz := bitLen_valOfIntMat_le (-A) hNb
  have hRowA_bl : ∀ i : Fin m, (valOfFinVec valOfInt (A i)).bitLen ≤ R :=
    fun i => bitLen_valOfIntRow_le (A i) (hAb i)
  have hRowN_bl : ∀ i : Fin m, (valOfFinVec valOfInt ((-A) i)).bitLen ≤ R :=
    fun i => bitLen_valOfIntRow_le ((-A) i) (hNb i)
  have hms : m.size ≤ m := nat_size_le_self m
  have hns : n.size ≤ n := nat_size_le_self n
  set B_in : ℕ := 6 * R + 4 * n + 14 * (b + 6)
  set B_forJ : ℕ := 1 + 2 + (n * ((5 * n.size + 17) + (1 + B_in + (2 * n.size + 10))) + (5 * n.size + 17))
  set B_outer : ℕ := 1 + (2 * M_sz + 2 * m + 6) + (1 + (2 * R) + (1 + 1 + (1 + B_forJ + (2 * M_sz + 2 * R))))
  set rowF : Fin m → Val := fun i => valOfFinVec valOfInt ((-A) i)
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ m, env rA = valOfIntMat A ∧ env rOut = partialRow rowF i hi
  set bodyJ : DetProg := .assign rOutRow (.push (.var rOutRow) (eNeg (.get (.var rRowA) (.var rJ))))
  set bodyI : DetProg :=
    .assign rRowA (.get (.var rA) (.var rI)) ;;
    .assign rN (.len (.var rRowA)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rN bodyJ ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  have hForI := detSpec_for rI rM m bodyI OuterInv B_outer (by omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (fun i env v ⟨hi, h1, h2⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact h1, by rw [envSet_ne _ (by omega)]; exact h2⟩)
    (fun i hi => by
      set iF : Fin m := ⟨i, hi⟩
      set colF : Fin n → Val := fun j => valOfInt ((-A) iF j)
      have his : i.size ≤ m := le_trans (nat_size_le_self i) (le_of_lt hi)
      have hG1 : DetSpec (.assign rRowA (.get (.var rA) (.var rI)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m)
          (fun _ e' => OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rM = valOfNat m ∧
            e' rRowA = valOfFinVec valOfInt (A iF))
          (fun _ => 2 * M_sz + 2 * m + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRowA _ _
          (fun _ => valOfFinVec valOfInt (A iF)) (2 * M_sz + 2 * m + 6)
          (fun e ⟨⟨_, hA, _⟩, hI, _⟩ =>
            (evalExpr_get_valOfIntMat A e (.var rA) (.var rI) hi hA hI).1)
          (fun e ⟨⟨_, hA, _⟩, hI, _⟩ => by
            have hc := (evalExpr_get_valOfIntMat A e (.var rA) (.var rI) hi hA hI).2
            rw [hc]; simp only [evalExpr, hA, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hO⟩, hI, hM⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hM, by rw [he', envSet_self]⟩
      have hG2 : DetSpec (.assign rN (.len (.var rRowA)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m ∧
            e rRowA = valOfFinVec valOfInt (A iF))
          (fun _ e' => OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rM = valOfNat m ∧
            e' rRowA = valOfFinVec valOfInt (A iF) ∧ e' rN = valOfNat n)
          (fun _ => 2 * R) := by
        refine detSpec_weaken (detSpec_assign_const rN _ _ (fun _ => valOfNat n) (2 * R)
          (fun e ⟨_, _, _, hRA⟩ => (evalExpr_len_valOfFinVec valOfInt (A iF) e (.var rRowA) hRA).1)
          (fun e ⟨_, _, _, hRA⟩ => by
            have hc := (evalExpr_len_valOfFinVec valOfInt (A iF) e (.var rRowA) hRA).2
            have := hRowA_bl iF; rw [hc]; simp only [evalExpr, hRA]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hO⟩, hI, hM, hRA⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact hRA, by rw [he', envSet_self]⟩
      have hG3 : DetSpec (.assign rOutRow .emptyArr)
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m ∧
            e rRowA = valOfFinVec valOfInt (A iF) ∧ e rN = valOfNat n)
          (fun _ e' => (OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rM = valOfNat m ∧
            e' rRowA = valOfFinVec valOfInt (A iF) ∧
            e' rOutRow = partialRow colF 0 (Nat.zero_le n)) ∧ e' rN = valOfNat n)
          (fun _ => 1) := by
        refine detSpec_weaken (detSpec_assign_const rOutRow .emptyArr _ (fun _ => .arr []) 1
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hO⟩, hI, hM, hRA, hN⟩ he' _
        exact ⟨⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact hRA,
          by rw [he', envSet_self]; rfl⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hN⟩
      set InnerInv : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ n, OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m ∧
          e rRowA = valOfFinVec valOfInt (A iF) ∧ e rOutRow = partialRow colF j hj
      have hForJ := detSpec_for rJ rN n bodyJ InnerInv B_in (by omega)
        (by simp [bodyJ, Stmt.mods]; omega) (by simp [bodyJ, Stmt.mods]; omega)
        (fun j e v ⟨hj, ⟨hi', hA, hO⟩, hI, hM, hRA, hOR⟩ =>
          ⟨hj, ⟨hi', by rw [envSet_ne _ (by omega)]; exact hA,
            by rw [envSet_ne _ (by omega)]; exact hO⟩,
            by rw [envSet_ne _ (by omega)]; exact hI,
            by rw [envSet_ne _ (by omega)]; exact hM,
            by rw [envSet_ne _ (by omega)]; exact hRA,
            by rw [envSet_ne _ (by omega)]; exact hOR⟩)
        (fun j hj => by
          set jF : Fin n := ⟨j, hj⟩
          have hjs : j.size ≤ n := le_trans (nat_size_le_self j) (le_of_lt hj)
          have hOR_bl : (partialRow colF j (le_of_lt hj)).bitLen ≤ R := by
            have h1 := bitLen_partialRow_le colF j (le_of_lt hj) (B := b + 2)
              (fun k => by simp only [colF, bitLen_valOfInt]; have := hNb iF k; omega)
            have h2 : j * (1 + (b + 2)) ≤ n * (b + 3) := by
              rw [show 1 + (b + 2) = b + 3 by omega]; exact Nat.mul_le_mul_right _ (le_of_lt hj)
            omega
          refine detSpec_weaken (detSpec_assign_const rOutRow
            (.push (.var rOutRow) (eNeg (.get (.var rRowA) (.var rJ))))
            _ (fun _ => partialRow colF (j + 1) hj) B_in ?_ ?_)
            (fun _ h => h) ?_ (fun _ _ => le_rfl)
          · intro e ⟨⟨_, _, _, _, hRA, hOR⟩, hJ, _⟩
            obtain ⟨h1, _⟩ := evalExpr_get_valOfFinVec valOfInt (A iF) e (.var rRowA) (.var rJ) hj hRA hJ
            obtain ⟨h2, _⟩ := evalExpr_neg_int e (.get (.var rRowA) (.var rJ)) (A iF jF) h1
            exact (evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR h2).1
          · intro e ⟨⟨_, _, _, _, hRA, hOR⟩, hJ, _⟩
            obtain ⟨h1, c1⟩ := evalExpr_get_valOfFinVec valOfInt (A iF) e (.var rRowA) (.var rJ) hj hRA hJ
            obtain ⟨h2, c2⟩ := evalExpr_neg_int e (.get (.var rRowA) (.var rJ)) (A iF jF) h1
            obtain ⟨_, c3⟩ := evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR h2
            have hR1 := hRowA_bl iF; have ha := hAb iF jF
            have hcf : (colF ⟨j, hj⟩).bitLen ≤ b + 2 := by
              simp only [colF, bitLen_valOfInt]; have := hNb iF ⟨j, hj⟩; omega
            rw [c3, c2, c1]
            simp only [evalExpr, hOR, hRA, hJ, bitLen_valOfNat, bitLen_valOfInt]
            omega
          · intro e e' ⟨⟨_, ⟨hi', hA, hO⟩, hI, hM, hRA, _⟩, _, _⟩ he' _
            exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hI,
              by rw [he', envSet_ne _ (by omega)]; exact hM,
              by rw [he', envSet_ne _ (by omega)]; exact hRA, by rw [he', envSet_self]⟩)
      have hPushOut : DetSpec (.assign rOut (.push (.var rOut) (.var rOutRow)))
          (fun e => InnerInv n e ∧ e rJ = valOfNat n ∧ e rN = valOfNat n)
          (fun _ e' => OuterInv (i + 1) e')
          (fun _ => 2 * M_sz + 2 * R) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _ (fun _ => partialRow rowF (i + 1) hi)
          (2 * M_sz + 2 * R)
          (fun e ⟨⟨_, ⟨_, _, hO⟩, _, _, _, hOR⟩, _, _⟩ =>
            (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO
              (hOR.trans (partialRow_valOfFinVec valOfInt ((-A) iF)))).1)
          (fun e ⟨⟨_, ⟨hi', _, hO⟩, _, _, _, hOR⟩, _, _⟩ => by
            have hOR' : e rOutRow = rowF ⟨i, hi⟩ :=
              hOR.trans (partialRow_valOfFinVec valOfInt ((-A) iF))
            have hc := (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO hOR').2
            have h1 := bitLen_partialRow_le rowF i hi' (B := R) hRowN_bl
            have h2 : i * (1 + R) ≤ m * (1 + R) := Nat.mul_le_mul_right _ hi'
            have h3 : 1 + m * (1 + R) = M_sz := by dsimp only [R, M_sz]; ring
            have h4 : (rowF ⟨i, hi⟩).bitLen ≤ R := hRowN_bl ⟨i, hi⟩
            rw [hc]; simp only [evalExpr, hO, hOR']; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, ⟨_, hA, _⟩, _, _, _, _⟩, _, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact hA, by rw [he', envSet_self]⟩
      have h45 := detSpec_seq_const hForJ hPushOut (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h345 := detSpec_seq_const hG3 h45
        (fun _ _ _ ⟨h1, h2⟩ _ => ⟨⟨Nat.zero_le n, h1⟩, h2⟩) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h2345 := detSpec_seq_const hG2 h345 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const hG1 h2345 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
  have hI1 : DetSpec (.assign rA (.var aReg))
      (fun env => env aReg = valOfIntMat A)
      (fun env env' => env' = envSet env rA (valOfIntMat A)) (fun _ => M_sz) :=
    detSpec_assign_const rA _ _ (fun _ => valOfIntMat A) M_sz
      (fun env h => by simp [evalExpr, h]) (fun env h => by simp [evalExpr, h]; exact hLenA)
  have hI2 : DetSpec (.assign rM (.len (.var rA)))
      (fun env => env rA = valOfIntMat A)
      (fun env env' => env' = envSet env rM (valOfNat m)) (fun _ => 2 * M_sz) :=
    detSpec_assign_const rM _ _ (fun _ => valOfNat m) (2 * M_sz)
      (fun env h => (evalExpr_len_valOfIntMat A env (.var rA) h).1)
      (fun env h => by
        have hc := (evalExpr_len_valOfIntMat A env (.var rA) h).2
        rw [hc]; simp only [evalExpr, h]; omega)
  have hI3 : DetSpec (.assign rOut .emptyArr)
      (fun env => env rA = valOfIntMat A ∧ env rM = valOfNat m)
      (fun _ env' => OuterInv 0 env' ∧ env' rM = valOfNat m) (fun _ => 1) := by
    refine detSpec_weaken (detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro env env' ⟨hA, hM⟩ he' _
    exact ⟨⟨Nat.zero_le m, by rw [he', envSet_ne _ (by omega)]; exact hA,
      by rw [he', envSet_self]; rfl⟩, by rw [he', envSet_ne _ (by omega)]; exact hM⟩
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun env => OuterInv m env ∧ env rI = valOfNat m ∧ env rM = valOfNat m)
      (fun _ env' => env' dst = valOfIntMat (-A)) (fun _ => M_sz) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfIntMat (-A)) M_sz
      (fun env ⟨⟨_, _, hO⟩, _, _⟩ => by
        simp only [evalExpr, hO]
        exact partialRow_valOfFinVec (fun i : Fin m => valOfFinVec valOfInt ((-A) i)) id)
      (fun env ⟨⟨_, _, hO⟩, _, _⟩ => by
        have hEq : partialRow rowF m le_rfl = valOfIntMat (-A) :=
          partialRow_valOfFinVec (fun i : Fin m => valOfFinVec valOfInt ((-A) i)) id
        simp only [evalExpr, hO, hEq]; exact hLenN))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have h45 := detSpec_seq_const hForI hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h345 := detSpec_seq_const hI3 h45 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h2345 := detSpec_seq_const hI2 h345
    (fun env env₁ hA he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h2345
    (fun env env₁ _ he₁ _ => by rw [he₁, envSet_self]) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costIntMatNeg
  set P := (m + 1) * (n + 1) * (m + n + 2) * (b + 6)
  have hR_le : R ≤ (n + 1) * (b + 6) := by dsimp only [R]; nlinarith
  have hM_le : M_sz ≤ (m + 1) * (n + 1) * (b + 6) := by dsimp only [M_sz]; nlinarith
  have hBin_le : B_in ≤ 20 * (n + 1) * (b + 6) := by dsimp only [B_in]; nlinarith
  have hForJ_le : B_forJ ≤ 28 * (n + 1) * (n + 1) * (b + 6) := by
    dsimp only [B_forJ]
    have h1 : (5 * n.size + 17) + (1 + B_in + (2 * n.size + 10)) ≤ 26 * (n + 1) * (b + 6) := by nlinarith
    have h2 : n * ((5 * n.size + 17) + (1 + B_in + (2 * n.size + 10))) ≤
        n * (26 * (n + 1) * (b + 6)) := Nat.mul_le_mul_left n h1
    nlinarith
  have hOut_le : B_outer ≤ 40 * (n + 1) * (m + n + 2) * (b + 6) := by
    dsimp only [B_outer]
    have hmn : (n + 1) * (n + 1) ≤ (n + 1) * (m + n + 2) := Nat.mul_le_mul_left _ (by omega)
    have hmn2 : (m + 1) * (n + 1) ≤ (n + 1) * (m + n + 2) := by
      rw [mul_comm (m + 1)]; exact Nat.mul_le_mul_left _ (by omega)
    have h1 := Nat.mul_le_mul_right (b + 6) hmn
    have h2 := Nat.mul_le_mul_right (b + 6) hmn2
    have h3 : (n + 1) * (b + 6) ≤ (n + 1) * (m + n + 2) * (b + 6) :=
      Nat.mul_le_mul_right (b + 6) (Nat.le_mul_of_pos_right _ (by omega))
    have h4 : 2 * m + 12 ≤ 3 * ((n + 1) * (m + n + 2) * (b + 6)) := by
      have : m + 1 ≤ (n + 1) * (m + n + 2) := by nlinarith
      nlinarith only [this]
    nlinarith only [hForJ_le, hM_le, hR_le, h1, h2, h3, h4]
  have hStep_le : (5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10)) ≤
      44 * (n + 1) * (m + n + 2) * (b + 6) := by
    have h1 : m + 1 ≤ (n + 1) * (m + n + 2) := by nlinarith
    have h2 : 7 * m + 28 ≤ 4 * ((n + 1) * (m + n + 2) * (b + 6)) := by nlinarith only [h1]
    nlinarith only [hOut_le, hms, h2]
  have hmStep : m * ((5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10))) ≤ 44 * P := by
    calc m * ((5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10)))
        ≤ (m + 1) * (44 * (n + 1) * (m + n + 2) * (b + 6)) := Nat.mul_le_mul (by omega) hStep_le
      _ = 44 * P := by dsimp only [P]; ring
  have hM_P : M_sz ≤ P := by
    have h1 : (m + 1) * (n + 1) ≤ (m + 1) * (n + 1) * (m + n + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    exact le_trans hM_le (Nat.mul_le_mul_right (b + 6) h1)
  have hm_P : 5 * m.size + 36 ≤ 3 * P := by
    have h1 : 12 * (m + 1) ≤ P := by
      dsimp only [P]
      calc 12 * (m + 1) = (m + 1) * 1 * 2 * 6 := by ring
        _ ≤ (m + 1) * (n + 1) * (m + n + 2) * (b + 6) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega)
    omega
  rw [show 54 * (m + 1) * (n + 1) * (m + n + 2) * (b + 6) = 54 * P by dsimp only [P]; ring]
  omega

/-- Scalar multiplication `c • A` of an `m × n` integer matrix by `c : ℤ`.
Uses 9 scratch registers `[base, base + 9)`. -/
def progIntMatScale (cReg aReg dst base : ℕ) : DetProg :=
  let rC := base
  let rA := base + 1
  let rM := base + 2
  let rN := base + 3
  let rI := base + 4
  let rJ := base + 5
  let rRowA := base + 6
  let rOutRow := base + 7
  let rOut := base + 8
  .assign rC (.var cReg) ;;
  .assign rA (.var aReg) ;;
  .assign rM (.len (.var rA)) ;;
  .assign rOut .emptyArr ;;
  progFor rI rM (
    .assign rRowA (.get (.var rA) (.var rI)) ;;
    .assign rN (.len (.var rRowA)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rN (
      .assign rOutRow (.push (.var rOutRow) (.mul (.var rC) (.get (.var rRowA) (.var rJ))))
    ) ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  ) ;;
  .assign dst (.var rOut)

lemma progIntMatScale_mods (cReg aReg dst base : ℕ) :
    ∀ r ∈ (progIntMatScale cReg aReg dst base).mods, r = dst ∨ InBlock r base 9 := by
  intro r hr
  simp only [progIntMatScale, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | (rfl | rfl | rfl | rfl | (rfl | rfl) | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progIntMatScale`. -/
def costIntMatScale (m n bc ba : ℕ) : ℕ :=
  60 * (m + 1) * (n + 1) * (m + n + 2) * (bc + ba + 6) ^ 2

theorem progIntMatScale_spec (cReg aReg dst base m n : ℕ) (c : ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (haReg : OutBlock aReg base 9) :
    DetSpec (progIntMatScale cReg aReg dst base)
      (fun env => env cReg = valOfInt c ∧ env aReg = valOfIntMat A)
      (fun _ env' => env' dst = valOfIntMat (c • A))
      (fun _ => costIntMatScale m n c.natAbs.size (intMatMaxBits A)) := by
  unfold progIntMatScale
  set rC := base
  set rA := base + 1
  set rM := base + 2
  set rN := base + 3
  set rI := base + 4
  set rJ := base + 5
  set rRowA := base + 6
  set rOutRow := base + 7
  set rOut := base + 8
  set bc := c.natAbs.size
  set ba := intMatMaxBits A
  set B := bc + ba
  have ha_ne : aReg ≠ rC := outBlock_ne_inBlock haReg ⟨by omega, by omega⟩
  have hAb : ∀ i j, (A i j).natAbs.size ≤ B :=
    fun i j => le_trans (natAbs_size_le_intMatMaxBits A i j) (by omega)
  have hSb : ∀ i j, ((c • A) i j).natAbs.size ≤ B := fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    have h := int_natAbs_mul_size_le c (A i j)
    have := natAbs_size_le_intMatMaxBits A i j; omega
  set R := 1 + n * (B + 3)
  set M_sz := 1 + 2 * m + m * n * (B + 3)
  have hLenA : (valOfIntMat A).bitLen ≤ M_sz := bitLen_valOfIntMat_le A hAb
  have hLenS : (valOfIntMat (c • A)).bitLen ≤ M_sz := bitLen_valOfIntMat_le (c • A) hSb
  have hRowA_bl : ∀ i : Fin m, (valOfFinVec valOfInt (A i)).bitLen ≤ R :=
    fun i => bitLen_valOfIntRow_le (A i) (hAb i)
  have hRowS_bl : ∀ i : Fin m, (valOfFinVec valOfInt ((c • A) i)).bitLen ≤ R :=
    fun i => bitLen_valOfIntRow_le ((c • A) i) (hSb i)
  have hms : m.size ≤ m := nat_size_le_self m
  have hns : n.size ≤ n := nat_size_le_self n
  set B_in : ℕ := 6 * R + 4 * n + 4 * (B + 6) ^ 2
  set B_forJ : ℕ := 1 + 2 + (n * ((5 * n.size + 17) + (1 + B_in + (2 * n.size + 10))) + (5 * n.size + 17))
  set B_outer : ℕ := 1 + (2 * M_sz + 2 * m + 6) + (1 + (2 * R) + (1 + 1 + (1 + B_forJ + (2 * M_sz + 2 * R))))
  set rowF : Fin m → Val := fun i => valOfFinVec valOfInt ((c • A) i)
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ m, env rC = valOfInt c ∧ env rA = valOfIntMat A ∧ env rOut = partialRow rowF i hi
  set bodyJ : DetProg := .assign rOutRow (.push (.var rOutRow) (.mul (.var rC) (.get (.var rRowA) (.var rJ))))
  set bodyI : DetProg :=
    .assign rRowA (.get (.var rA) (.var rI)) ;;
    .assign rN (.len (.var rRowA)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rN bodyJ ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  have hForI := detSpec_for rI rM m bodyI OuterInv B_outer (by omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (fun i env v ⟨hi, h0, h1, h2⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact h0,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2⟩)
    (fun i hi => by
      set iF : Fin m := ⟨i, hi⟩
      set colF : Fin n → Val := fun j => valOfInt ((c • A) iF j)
      have his : i.size ≤ m := le_trans (nat_size_le_self i) (le_of_lt hi)
      have hG1 : DetSpec (.assign rRowA (.get (.var rA) (.var rI)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m)
          (fun _ e' => OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rM = valOfNat m ∧
            e' rRowA = valOfFinVec valOfInt (A iF))
          (fun _ => 2 * M_sz + 2 * m + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRowA _ _
          (fun _ => valOfFinVec valOfInt (A iF)) (2 * M_sz + 2 * m + 6)
          (fun e ⟨⟨_, _, hA, _⟩, hI, _⟩ =>
            (evalExpr_get_valOfIntMat A e (.var rA) (.var rI) hi hA hI).1)
          (fun e ⟨⟨_, _, hA, _⟩, hI, _⟩ => by
            have hc := (evalExpr_get_valOfIntMat A e (.var rA) (.var rI) hi hA hI).2
            rw [hc]; simp only [evalExpr, hA, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hC, hA, hO⟩, hI, hM⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hC,
          by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hM, by rw [he', envSet_self]⟩
      have hG2 : DetSpec (.assign rN (.len (.var rRowA)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m ∧
            e rRowA = valOfFinVec valOfInt (A iF))
          (fun _ e' => OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rM = valOfNat m ∧
            e' rRowA = valOfFinVec valOfInt (A iF) ∧ e' rN = valOfNat n)
          (fun _ => 2 * R) := by
        refine detSpec_weaken (detSpec_assign_const rN _ _ (fun _ => valOfNat n) (2 * R)
          (fun e ⟨_, _, _, hRA⟩ => (evalExpr_len_valOfFinVec valOfInt (A iF) e (.var rRowA) hRA).1)
          (fun e ⟨_, _, _, hRA⟩ => by
            have hc := (evalExpr_len_valOfFinVec valOfInt (A iF) e (.var rRowA) hRA).2
            have := hRowA_bl iF; rw [hc]; simp only [evalExpr, hRA]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hC, hA, hO⟩, hI, hM, hRA⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hC,
          by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact hRA, by rw [he', envSet_self]⟩
      have hG3 : DetSpec (.assign rOutRow .emptyArr)
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m ∧
            e rRowA = valOfFinVec valOfInt (A iF) ∧ e rN = valOfNat n)
          (fun _ e' => (OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rM = valOfNat m ∧
            e' rRowA = valOfFinVec valOfInt (A iF) ∧
            e' rOutRow = partialRow colF 0 (Nat.zero_le n)) ∧ e' rN = valOfNat n)
          (fun _ => 1) := by
        refine detSpec_weaken (detSpec_assign_const rOutRow .emptyArr _ (fun _ => .arr []) 1
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hC, hA, hO⟩, hI, hM, hRA, hN⟩ he' _
        exact ⟨⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hC,
          by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact hRA,
          by rw [he', envSet_self]; rfl⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hN⟩
      set InnerInv : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ n, OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m ∧
          e rRowA = valOfFinVec valOfInt (A iF) ∧ e rOutRow = partialRow colF j hj
      have hForJ := detSpec_for rJ rN n bodyJ InnerInv B_in (by omega)
        (by simp [bodyJ, Stmt.mods]; omega) (by simp [bodyJ, Stmt.mods]; omega)
        (fun j e v ⟨hj, ⟨hi', hC, hA, hO⟩, hI, hM, hRA, hOR⟩ =>
          ⟨hj, ⟨hi', by rw [envSet_ne _ (by omega)]; exact hC,
            by rw [envSet_ne _ (by omega)]; exact hA,
            by rw [envSet_ne _ (by omega)]; exact hO⟩,
            by rw [envSet_ne _ (by omega)]; exact hI,
            by rw [envSet_ne _ (by omega)]; exact hM,
            by rw [envSet_ne _ (by omega)]; exact hRA,
            by rw [envSet_ne _ (by omega)]; exact hOR⟩)
        (fun j hj => by
          set jF : Fin n := ⟨j, hj⟩
          have hjs : j.size ≤ n := le_trans (nat_size_le_self j) (le_of_lt hj)
          have hOR_bl : (partialRow colF j (le_of_lt hj)).bitLen ≤ R := by
            have h1 := bitLen_partialRow_le colF j (le_of_lt hj) (B := B + 2)
              (fun k => by simp only [colF, bitLen_valOfInt]; have := hSb iF k; omega)
            have h2 : j * (1 + (B + 2)) ≤ n * (B + 3) := by
              rw [show 1 + (B + 2) = B + 3 by omega]; exact Nat.mul_le_mul_right _ (le_of_lt hj)
            omega
          refine detSpec_weaken (detSpec_assign_const rOutRow
            (.push (.var rOutRow) (.mul (.var rC) (.get (.var rRowA) (.var rJ))))
            _ (fun _ => partialRow colF (j + 1) hj) B_in ?_ ?_)
            (fun _ h => h) ?_ (fun _ _ => le_rfl)
          · intro e ⟨⟨_, ⟨_, hC, _, _⟩, _, _, hRA, hOR⟩, hJ, _⟩
            obtain ⟨h1, _⟩ := evalExpr_get_valOfFinVec valOfInt (A iF) e (.var rRowA) (.var rJ) hj hRA hJ
            obtain ⟨h2, _⟩ := evalExpr_mul_int e (.var rC) (.get (.var rRowA) (.var rJ)) c (A iF jF) hC h1
            exact (evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR h2).1
          · intro e ⟨⟨_, ⟨_, hC, _, _⟩, _, _, hRA, hOR⟩, hJ, _⟩
            obtain ⟨h1, c1⟩ := evalExpr_get_valOfFinVec valOfInt (A iF) e (.var rRowA) (.var rJ) hj hRA hJ
            obtain ⟨h2, c2⟩ := evalExpr_mul_int e (.var rC) (.get (.var rRowA) (.var rJ)) c (A iF jF) hC h1
            obtain ⟨_, c3⟩ := evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR h2
            have hR1 := hRowA_bl iF; have ha := hAb iF jF
            have hcf : (colF ⟨j, hj⟩).bitLen ≤ B + 2 := by
              simp only [colF, bitLen_valOfInt]; have := hSb iF ⟨j, hj⟩; omega
            rw [c3, c2, c1]
            simp only [evalExpr, hOR, hC, hRA, hJ, bitLen_valOfNat, bitLen_valOfInt]
            have hcb : (c.natAbs.size + 2) * ((A iF jF).natAbs.size + 2) ≤ (B + 6) ^ 2 := by
              have h1' : c.natAbs.size + 2 ≤ B + 6 := by omega
              have h2' : (A iF jF).natAbs.size + 2 ≤ B + 6 := by omega
              rw [sq]; exact Nat.mul_le_mul h1' h2'
            have hB2 : 6 * (B + 6) ≤ (B + 6) ^ 2 := by
              rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
            have hcs : c.natAbs.size ≤ B := by omega
            dsimp only [B_in]
            omega
          · intro e e' ⟨⟨_, ⟨hi', hC, hA, hO⟩, hI, hM, hRA, _⟩, _, _⟩ he' _
            exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hC,
              by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hI,
              by rw [he', envSet_ne _ (by omega)]; exact hM,
              by rw [he', envSet_ne _ (by omega)]; exact hRA, by rw [he', envSet_self]⟩)
      have hPushOut : DetSpec (.assign rOut (.push (.var rOut) (.var rOutRow)))
          (fun e => InnerInv n e ∧ e rJ = valOfNat n ∧ e rN = valOfNat n)
          (fun _ e' => OuterInv (i + 1) e')
          (fun _ => 2 * M_sz + 2 * R) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _ (fun _ => partialRow rowF (i + 1) hi)
          (2 * M_sz + 2 * R)
          (fun e ⟨⟨_, ⟨_, _, _, hO⟩, _, _, _, hOR⟩, _, _⟩ =>
            (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO
              (hOR.trans (partialRow_valOfFinVec valOfInt ((c • A) iF)))).1)
          (fun e ⟨⟨_, ⟨hi', _, _, hO⟩, _, _, _, hOR⟩, _, _⟩ => by
            have hOR' : e rOutRow = rowF ⟨i, hi⟩ :=
              hOR.trans (partialRow_valOfFinVec valOfInt ((c • A) iF))
            have hc := (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO hOR').2
            have h1 := bitLen_partialRow_le rowF i hi' (B := R) hRowS_bl
            have h2 : i * (1 + R) ≤ m * (1 + R) := Nat.mul_le_mul_right _ hi'
            have h3 : 1 + m * (1 + R) = M_sz := by dsimp only [R, M_sz]; ring
            have h4 : (rowF ⟨i, hi⟩).bitLen ≤ R := hRowS_bl ⟨i, hi⟩
            rw [hc]; simp only [evalExpr, hO, hOR']; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, ⟨_, hC, hA, _⟩, _, _, _, _⟩, _, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact hC,
          by rw [he', envSet_ne _ (by omega)]; exact hA, by rw [he', envSet_self]⟩
      have h45 := detSpec_seq_const hForJ hPushOut (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h345 := detSpec_seq_const hG3 h45
        (fun _ _ _ ⟨h1, h2⟩ _ => ⟨⟨Nat.zero_le n, h1⟩, h2⟩) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h2345 := detSpec_seq_const hG2 h345 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const hG1 h2345 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
  have hI0 : DetSpec (.assign rC (.var cReg))
      (fun env => env cReg = valOfInt c ∧ env aReg = valOfIntMat A)
      (fun env env' => env' = envSet env rC (valOfInt c)) (fun _ => B + 6) :=
    detSpec_assign_const rC _ _ (fun _ => valOfInt c) (B + 6)
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1, valOfInt]; omega)
  have hI1 : DetSpec (.assign rA (.var aReg))
      (fun env => env rC = valOfInt c ∧ env aReg = valOfIntMat A)
      (fun env env' => env' = envSet env rA (valOfIntMat A)) (fun _ => M_sz) :=
    detSpec_assign_const rA _ _ (fun _ => valOfIntMat A) M_sz
      (fun env h => by simp [evalExpr, h.2]) (fun env h => by simp [evalExpr, h.2]; exact hLenA)
  have hI2 : DetSpec (.assign rM (.len (.var rA)))
      (fun env => env rC = valOfInt c ∧ env rA = valOfIntMat A)
      (fun env env' => env' = envSet env rM (valOfNat m)) (fun _ => 2 * M_sz) :=
    detSpec_assign_const rM _ _ (fun _ => valOfNat m) (2 * M_sz)
      (fun env h => (evalExpr_len_valOfIntMat A env (.var rA) h.2).1)
      (fun env h => by
        have hc := (evalExpr_len_valOfIntMat A env (.var rA) h.2).2
        rw [hc]; simp only [evalExpr, h.2]; omega)
  have hI3 : DetSpec (.assign rOut .emptyArr)
      (fun env => env rC = valOfInt c ∧ env rA = valOfIntMat A ∧ env rM = valOfNat m)
      (fun _ env' => OuterInv 0 env' ∧ env' rM = valOfNat m) (fun _ => 1) := by
    refine detSpec_weaken (detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro env env' ⟨hC, hA, hM⟩ he' _
    exact ⟨⟨Nat.zero_le m, by rw [he', envSet_ne _ (by omega)]; exact hC,
      by rw [he', envSet_ne _ (by omega)]; exact hA,
      by rw [he', envSet_self]; rfl⟩, by rw [he', envSet_ne _ (by omega)]; exact hM⟩
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun env => OuterInv m env ∧ env rI = valOfNat m ∧ env rM = valOfNat m)
      (fun _ env' => env' dst = valOfIntMat (c • A)) (fun _ => M_sz) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfIntMat (c • A)) M_sz
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        simp only [evalExpr, hO]
        exact partialRow_valOfFinVec (fun i : Fin m => valOfFinVec valOfInt ((c • A) i)) id)
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        have hEq : partialRow rowF m le_rfl = valOfIntMat (c • A) :=
          partialRow_valOfFinVec (fun i : Fin m => valOfFinVec valOfInt ((c • A) i)) id
        simp only [evalExpr, hO, hEq]; exact hLenS))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have h45 := detSpec_seq_const hForI hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h345 := detSpec_seq_const hI3 h45 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h2345 := detSpec_seq_const hI2 h345
    (fun env env₁ ⟨hC, hA⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hC,
      by rw [he₁, envSet_ne _ (by omega)]; exact hA, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h12345 := detSpec_seq_const hI1 h2345
    (fun env env₁ ⟨hC, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hC,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI0 h12345
    (fun env env₁ ⟨_, hA⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ ha_ne]; exact hA⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costIntMatScale
  set Q := (B + 6) ^ 2
  have hQ6 : 36 ≤ Q := by
    dsimp only [Q]
    calc 36 = 6 ^ 2 := by norm_num
      _ ≤ (B + 6) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hBQ : B + 6 ≤ Q := Nat.le_self_pow (by decide) (B + 6)
  set XQ := (n + 1) * Q
  set XQ2 := (n + 1) * (n + 1) * Q
  set XM := (n + 1) * (m + n + 2) * Q
  set P := (m + 1) * XM
  have hXQ_XM : XQ ≤ XM := Nat.mul_le_mul_right Q (Nat.le_mul_of_pos_right _ (by omega))
  have hXQ2_XM : XQ2 ≤ XM := Nat.mul_le_mul_right Q (Nat.mul_le_mul_left _ (by omega))
  have hR_le : R ≤ XQ := by
    have h1 : R ≤ (n + 1) * (B + 6) := by dsimp only [R]; nlinarith
    exact le_trans h1 (Nat.mul_le_mul_left _ hBQ)
  have hM_le : M_sz ≤ (m + 1) * (n + 1) * Q := by
    have h1 : M_sz ≤ (m + 1) * (n + 1) * (B + 6) := by dsimp only [M_sz]; nlinarith
    exact le_trans h1 (Nat.mul_le_mul_left _ hBQ)
  have hM_XM : M_sz ≤ XM := by
    have hmn2 : (m + 1) * (n + 1) ≤ (n + 1) * (m + n + 2) := by
      rw [mul_comm (m + 1)]; exact Nat.mul_le_mul_left _ (by omega)
    exact le_trans hM_le (Nat.mul_le_mul_right Q hmn2)
  have hBin_le : B_in ≤ 14 * XQ := by
    have hEq : B_in = 6 * R + 4 * n + 4 * Q := rfl
    have h1 : 4 * n ≤ 4 * XQ := by
      dsimp only [XQ]; nlinarith only [hQ6]
    have h2 : Q ≤ XQ := Nat.le_mul_of_pos_left Q (by omega)
    omega
  have hForJ_le : B_forJ ≤ 24 * XQ2 := by
    dsimp only [B_forJ]
    have h36n : 36 * (n + 1) ≤ XQ := by
      rw [mul_comm]; exact Nat.mul_le_mul_left (n + 1) hQ6
    have h1 : (5 * n.size + 17) + (1 + B_in + (2 * n.size + 10)) ≤ 20 * XQ := by omega
    have h2 : n * ((5 * n.size + 17) + (1 + B_in + (2 * n.size + 10))) ≤ 20 * XQ2 := by
      calc n * ((5 * n.size + 17) + (1 + B_in + (2 * n.size + 10)))
          ≤ (n + 1) * (20 * XQ) := Nat.mul_le_mul (by omega) h1
        _ = 20 * XQ2 := by dsimp only [XQ, XQ2]; ring
    have hXQ_XQ2 : XQ ≤ XQ2 := Nat.mul_le_mul_right Q (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hOut_le : B_outer ≤ 36 * XM := by
    dsimp only [B_outer]
    have h36m : 36 * (m + 1) ≤ XM := by
      dsimp only [XM]
      calc 36 * (m + 1) = 1 * (m + 1) * 36 := by ring
        _ ≤ (n + 1) * (m + n + 2) * Q :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hQ6
    omega
  have hStep_le : (5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10)) ≤ 40 * XM := by
    have h36m : 36 * (m + 1) ≤ XM := by
      dsimp only [XM]
      calc 36 * (m + 1) = 1 * (m + 1) * 36 := by ring
        _ ≤ (n + 1) * (m + n + 2) * Q :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hQ6
    omega
  have hmStep : m * ((5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10))) ≤ 40 * P := by
    calc m * ((5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10)))
        ≤ (m + 1) * (40 * XM) := Nat.mul_le_mul (by omega) hStep_le
      _ = 40 * P := by dsimp only [P]; ring
  have hXM_P : XM ≤ P := Nat.le_mul_of_pos_left XM (by omega)
  have hQ_P : Q ≤ P := by
    have : Q ≤ XM := le_trans (Nat.le_mul_of_pos_left Q (by omega)) hXQ_XM
    omega
  have hm_P : 5 * m.size + 36 ≤ P := by
    have h1 : 36 * (m + 1) ≤ P := by
      dsimp only [P, XM]
      calc 36 * (m + 1) = (m + 1) * (1 * 1 * 36) := by ring
        _ ≤ (m + 1) * ((n + 1) * (m + n + 2) * Q) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hQ6)
    omega
  rw [show 60 * (m + 1) * (n + 1) * (m + n + 2) * (bc + ba + 6) ^ 2 = 60 * P by
    dsimp only [P, XM, Q, B]; ring]
  omega

/-! ### `progIntMatTranspose`, `progIntMatMul`, and `progIntMatTrace` -/

/-- Transpose `Aᵀ` of a square `m × m` integer matrix. Uses 7 scratch registers `[base, base + 7)`. -/
def progIntMatTranspose (aReg dst base : ℕ) : DetProg :=
  let rA := base
  let rM := base + 1
  let rI := base + 2
  let rJ := base + 3
  let rRow := base + 4
  let rOutRow := base + 5
  let rOut := base + 6
  .assign rA (.var aReg) ;;
  .assign rM (.len (.var rA)) ;;
  .assign rOut .emptyArr ;;
  progFor rI rM (
    .assign rOutRow .emptyArr ;;
    progFor rJ rM (
      .assign rRow (.get (.var rA) (.var rJ)) ;;
      .assign rOutRow (.push (.var rOutRow) (.get (.var rRow) (.var rI)))
    ) ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  ) ;;
  .assign dst (.var rOut)

lemma progIntMatTranspose_mods (aReg dst base : ℕ) :
    ∀ r ∈ (progIntMatTranspose aReg dst base).mods, r = dst ∨ InBlock r base 7 := by
  intro r hr
  simp only [progIntMatTranspose, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | (rfl | rfl | (rfl | rfl | rfl) | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progIntMatTranspose`. -/
def costIntMatTranspose (m b : ℕ) : ℕ :=
  60 * (m + 1) ^ 4 * (b + 6)

theorem progIntMatTranspose_spec (aReg dst base m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) :
    DetSpec (progIntMatTranspose aReg dst base)
      (fun env => env aReg = valOfIntMat A)
      (fun _ env' => env' dst = valOfIntMat A.transpose)
      (fun _ => costIntMatTranspose m (intMatMaxBits A)) := by
  unfold progIntMatTranspose
  set rA := base
  set rM := base + 1
  set rI := base + 2
  set rJ := base + 3
  set rRow := base + 4
  set rOutRow := base + 5
  set rOut := base + 6
  set b := intMatMaxBits A
  have hAb : ∀ i j, (A i j).natAbs.size ≤ b := natAbs_size_le_intMatMaxBits A
  have hTb : ∀ i j, (A.transpose i j).natAbs.size ≤ b := fun i j => hAb j i
  set R := 1 + m * (b + 3)
  set M_sz := 1 + 2 * m + m * m * (b + 3)
  have hLenA : (valOfIntMat A).bitLen ≤ M_sz := bitLen_valOfIntMat_le A hAb
  have hLenT : (valOfIntMat A.transpose).bitLen ≤ M_sz := bitLen_valOfIntMat_le A.transpose hTb
  have hRowA_bl : ∀ i : Fin m, (valOfFinVec valOfInt (A i)).bitLen ≤ R :=
    fun i => bitLen_valOfIntRow_le (A i) (hAb i)
  have hRowT_bl : ∀ i : Fin m, (valOfFinVec valOfInt (A.transpose i)).bitLen ≤ R :=
    fun i => bitLen_valOfIntRow_le (A.transpose i) (hTb i)
  have hms : m.size ≤ m := nat_size_le_self m
  set B_in : ℕ := 1 + (2 * M_sz + 2 * m + 6) + (4 * R + 2 * m + 2 * (b + 6))
  set B_forJ : ℕ := 1 + 2 + (m * ((5 * m.size + 17) + (1 + B_in + (2 * m.size + 10))) + (5 * m.size + 17))
  set B_outer : ℕ := 1 + 1 + (1 + B_forJ + (2 * M_sz + 2 * R))
  set rowF : Fin m → Val := fun i => valOfFinVec valOfInt (A.transpose i)
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ m, env rA = valOfIntMat A ∧ env rOut = partialRow rowF i hi
  set bodyJ : DetProg :=
    .assign rRow (.get (.var rA) (.var rJ)) ;;
    .assign rOutRow (.push (.var rOutRow) (.get (.var rRow) (.var rI)))
  set bodyI : DetProg :=
    .assign rOutRow .emptyArr ;;
    progFor rJ rM bodyJ ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  have hForI := detSpec_for rI rM m bodyI OuterInv B_outer (by omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (fun i env v ⟨hi, h1, h2⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact h1, by rw [envSet_ne _ (by omega)]; exact h2⟩)
    (fun i hi => by
      set iF : Fin m := ⟨i, hi⟩
      set colF : Fin m → Val := fun j => valOfInt (A.transpose iF j)
      have his : i.size ≤ m := le_trans (nat_size_le_self i) (le_of_lt hi)
      have hG1 : DetSpec (.assign rOutRow .emptyArr)
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m)
          (fun _ e' => (OuterInv i e' ∧ e' rI = valOfNat i ∧
            e' rOutRow = partialRow colF 0 (Nat.zero_le m)) ∧ e' rM = valOfNat m)
          (fun _ => 1) := by
        refine detSpec_weaken (detSpec_assign_const rOutRow .emptyArr _ (fun _ => .arr []) 1
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hO⟩, hI, hM⟩ he' _
        exact ⟨⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_self]; rfl⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hM⟩
      set InnerInv : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ m, OuterInv i e ∧ e rI = valOfNat i ∧ e rOutRow = partialRow colF j hj
      have hForJ := detSpec_for rJ rM m bodyJ InnerInv B_in (by omega)
        (by simp [bodyJ, Stmt.mods]; omega) (by simp [bodyJ, Stmt.mods]; omega)
        (fun j e v ⟨hj, ⟨hi', hA, hO⟩, hI, hOR⟩ =>
          ⟨hj, ⟨hi', by rw [envSet_ne _ (by omega)]; exact hA,
            by rw [envSet_ne _ (by omega)]; exact hO⟩,
            by rw [envSet_ne _ (by omega)]; exact hI,
            by rw [envSet_ne _ (by omega)]; exact hOR⟩)
        (fun j hj => by
          set jF : Fin m := ⟨j, hj⟩
          have hjs : j.size ≤ m := le_trans (nat_size_le_self j) (le_of_lt hj)
          have hOR_bl : (partialRow colF j (le_of_lt hj)).bitLen ≤ R := by
            have h1 := bitLen_partialRow_le colF j (le_of_lt hj) (B := b + 2)
              (fun k => by simp only [colF, bitLen_valOfInt]; have := hTb iF k; omega)
            have h2 : j * (1 + (b + 2)) ≤ m * (b + 3) := by
              rw [show 1 + (b + 2) = b + 3 by omega]; exact Nat.mul_le_mul_right _ (le_of_lt hj)
            omega
          have hRow : DetSpec (.assign rRow (.get (.var rA) (.var rJ)))
              (fun e => InnerInv j e ∧ e rJ = valOfNat j ∧ e rM = valOfNat m)
              (fun _ e' => InnerInv j e' ∧ e' rRow = valOfFinVec valOfInt (A jF))
              (fun _ => 2 * M_sz + 2 * m + 6) := by
            refine detSpec_weaken (detSpec_assign_const rRow _ _
              (fun _ => valOfFinVec valOfInt (A jF)) (2 * M_sz + 2 * m + 6)
              (fun e ⟨⟨_, ⟨_, hA, _⟩, _, _⟩, hJ, _⟩ =>
                (evalExpr_get_valOfIntMat A e (.var rA) (.var rJ) hj hA hJ).1)
              (fun e ⟨⟨_, ⟨_, hA, _⟩, _, _⟩, hJ, _⟩ => by
                have hc := (evalExpr_get_valOfIntMat A e (.var rA) (.var rJ) hj hA hJ).2
                rw [hc]; simp only [evalExpr, hA, hJ, bitLen_valOfNat]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨hj', ⟨hi', hA, hO⟩, hI, hOR⟩, _, _⟩ he' _
            exact ⟨⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hI,
              by rw [he', envSet_ne _ (by omega)]; exact hOR⟩, by rw [he', envSet_self]⟩
          have hPush : DetSpec (.assign rOutRow (.push (.var rOutRow) (.get (.var rRow) (.var rI))))
              (fun e => InnerInv j e ∧ e rRow = valOfFinVec valOfInt (A jF))
              (fun _ e' => InnerInv (j + 1) e')
              (fun _ => 4 * R + 2 * m + 2 * (b + 6)) := by
            refine detSpec_weaken (detSpec_assign_const rOutRow _ _
              (fun _ => partialRow colF (j + 1) hj) (4 * R + 2 * m + 2 * (b + 6))
              (fun e ⟨⟨_, _, hI, hOR⟩, hRw⟩ => by
                obtain ⟨h1, _⟩ := evalExpr_get_valOfFinVec valOfInt (A jF) e (.var rRow) (.var rI) hi hRw hI
                exact (evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR h1).1)
              (fun e ⟨⟨_, _, hI, hOR⟩, hRw⟩ => by
                obtain ⟨h1, c1⟩ := evalExpr_get_valOfFinVec valOfInt (A jF) e (.var rRow) (.var rI) hi hRw hI
                obtain ⟨_, c2⟩ := evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR h1
                have hR1 := hRowA_bl jF; have ha := hAb jF iF
                have hcf : (colF ⟨j, hj⟩).bitLen ≤ b + 2 := by
                  simp only [colF, bitLen_valOfInt]; have := hTb iF ⟨j, hj⟩; omega
                rw [c2, c1]
                simp only [evalExpr, hOR, hRw, hI, bitLen_valOfNat, bitLen_valOfInt]
                omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨_, ⟨hi', hA, hO⟩, hI, _⟩, _⟩ he' _
            exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hI, by rw [he', envSet_self]⟩
          exact detSpec_seq_const hRow hPush (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
      have hPushOut : DetSpec (.assign rOut (.push (.var rOut) (.var rOutRow)))
          (fun e => InnerInv m e ∧ e rJ = valOfNat m ∧ e rM = valOfNat m)
          (fun _ e' => OuterInv (i + 1) e')
          (fun _ => 2 * M_sz + 2 * R) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _ (fun _ => partialRow rowF (i + 1) hi)
          (2 * M_sz + 2 * R)
          (fun e ⟨⟨_, ⟨_, _, hO⟩, _, hOR⟩, _, _⟩ =>
            (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO
              (hOR.trans (partialRow_valOfFinVec valOfInt (A.transpose iF)))).1)
          (fun e ⟨⟨_, ⟨hi', _, hO⟩, _, hOR⟩, _, _⟩ => by
            have hOR' : e rOutRow = rowF ⟨i, hi⟩ :=
              hOR.trans (partialRow_valOfFinVec valOfInt (A.transpose iF))
            have hc := (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO hOR').2
            have h1 := bitLen_partialRow_le rowF i hi' (B := R) hRowT_bl
            have h2 : i * (1 + R) ≤ m * (1 + R) := Nat.mul_le_mul_right _ hi'
            have h3 : 1 + m * (1 + R) = M_sz := by dsimp only [R, M_sz]; ring
            have h4 : (rowF ⟨i, hi⟩).bitLen ≤ R := hRowT_bl ⟨i, hi⟩
            rw [hc]; simp only [evalExpr, hO, hOR']; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, ⟨_, hA, _⟩, _, _⟩, _, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact hA, by rw [he', envSet_self]⟩
      have h23 := detSpec_seq_const hForJ hPushOut (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const hG1 h23
        (fun _ _ _ ⟨h1, h2⟩ _ => ⟨⟨Nat.zero_le m, h1⟩, h2⟩) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
  have hI1 : DetSpec (.assign rA (.var aReg))
      (fun env => env aReg = valOfIntMat A)
      (fun env env' => env' = envSet env rA (valOfIntMat A)) (fun _ => M_sz) :=
    detSpec_assign_const rA _ _ (fun _ => valOfIntMat A) M_sz
      (fun env h => by simp [evalExpr, h]) (fun env h => by simp [evalExpr, h]; exact hLenA)
  have hI2 : DetSpec (.assign rM (.len (.var rA)))
      (fun env => env rA = valOfIntMat A)
      (fun env env' => env' = envSet env rM (valOfNat m)) (fun _ => 2 * M_sz) :=
    detSpec_assign_const rM _ _ (fun _ => valOfNat m) (2 * M_sz)
      (fun env h => (evalExpr_len_valOfIntMat A env (.var rA) h).1)
      (fun env h => by
        have hc := (evalExpr_len_valOfIntMat A env (.var rA) h).2
        rw [hc]; simp only [evalExpr, h]; omega)
  have hI3 : DetSpec (.assign rOut .emptyArr)
      (fun env => env rA = valOfIntMat A ∧ env rM = valOfNat m)
      (fun _ env' => OuterInv 0 env' ∧ env' rM = valOfNat m) (fun _ => 1) := by
    refine detSpec_weaken (detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro env env' ⟨hA, hM⟩ he' _
    exact ⟨⟨Nat.zero_le m, by rw [he', envSet_ne _ (by omega)]; exact hA,
      by rw [he', envSet_self]; rfl⟩, by rw [he', envSet_ne _ (by omega)]; exact hM⟩
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun env => OuterInv m env ∧ env rI = valOfNat m ∧ env rM = valOfNat m)
      (fun _ env' => env' dst = valOfIntMat A.transpose) (fun _ => M_sz) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfIntMat A.transpose) M_sz
      (fun env ⟨⟨_, _, hO⟩, _, _⟩ => by
        simp only [evalExpr, hO]
        exact partialRow_valOfFinVec (fun i : Fin m => valOfFinVec valOfInt (A.transpose i)) id)
      (fun env ⟨⟨_, _, hO⟩, _, _⟩ => by
        have hEq : partialRow rowF m le_rfl = valOfIntMat A.transpose :=
          partialRow_valOfFinVec (fun i : Fin m => valOfFinVec valOfInt (A.transpose i)) id
        simp only [evalExpr, hO, hEq]; exact hLenT))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have h45 := detSpec_seq_const hForI hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h345 := detSpec_seq_const hI3 h45 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h2345 := detSpec_seq_const hI2 h345
    (fun env env₁ hA he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h2345
    (fun env env₁ _ he₁ _ => by rw [he₁, envSet_self]) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costIntMatTranspose
  set M1 := m + 1
  set B6 := b + 6
  set X1 := M1 * B6
  set X2 := M1 ^ 2 * B6
  set X3 := M1 ^ 3 * B6
  set X4 := M1 ^ 4 * B6
  have hM1_ge : 1 ≤ M1 := by omega
  have hX12 : X1 ≤ X2 := Nat.mul_le_mul_right B6 (Nat.le_self_pow (by decide) M1)
  have hX23 : X2 ≤ X3 := Nat.mul_le_mul_right B6 (Nat.pow_le_pow_right hM1_ge (by decide))
  have hX34 : X3 ≤ X4 := Nat.mul_le_mul_right B6 (Nat.pow_le_pow_right hM1_ge (by decide))
  have h6M_X1 : 6 * M1 ≤ X1 := by rw [mul_comm]; exact Nat.mul_le_mul_left M1 (by omega)
  have hB6_X1 : B6 ≤ X1 := Nat.le_mul_of_pos_left B6 (by omega)
  have hR_le : R ≤ X1 := by dsimp only [R, X1, M1, B6]; nlinarith
  have hM_le : M_sz ≤ X2 := by dsimp only [M_sz, X2, M1, B6]; nlinarith
  have hBin_le : B_in ≤ 12 * X2 := by
    have hEq : B_in = 1 + (2 * M_sz + 2 * m + 6) + (4 * R + 2 * m + 2 * B6) := rfl
    omega
  have hForJ_le : B_forJ ≤ 24 * X3 := by
    dsimp only [B_forJ]
    have h1 : (5 * m.size + 17) + (1 + B_in + (2 * m.size + 10)) ≤ 18 * X2 := by omega
    have h2 : m * ((5 * m.size + 17) + (1 + B_in + (2 * m.size + 10))) ≤ 18 * X3 := by
      calc m * ((5 * m.size + 17) + (1 + B_in + (2 * m.size + 10)))
          ≤ M1 * (18 * X2) := Nat.mul_le_mul (by omega) h1
        _ = 18 * X3 := by dsimp only [X2, X3]; ring
    omega
  have hOut_le : B_outer ≤ 30 * X3 := by dsimp only [B_outer]; omega
  have hStep_le : (5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10)) ≤ 36 * X3 := by omega
  have hmStep : m * ((5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10))) ≤ 36 * X4 := by
    calc m * ((5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10)))
        ≤ M1 * (36 * X3) := Nat.mul_le_mul (by omega) hStep_le
      _ = 36 * X4 := by dsimp only [X3, X4]; ring
  rw [show 60 * (m + 1) ^ 4 * (b + 6) = 60 * X4 by dsimp only [X4, M1, B6]; ring]
  omega

/-- Square integer matrix multiplication `A * B` via transposing `B` first.
Uses 19 scratch registers `[base, base + 19)`. -/
def progIntMatMul (aReg bReg dst base : ℕ) : DetProg :=
  let rA := base
  let rB := base + 1
  let rBT := base + 2
  let rM := base + 3
  let rI := base + 4
  let rJ := base + 5
  let rK := base + 6
  let rRowA := base + 7
  let rRowB := base + 8
  let rAcc := base + 9
  let rOutRow := base + 10
  let rOut := base + 11
  .assign rA (.var aReg) ;;
  .assign rB (.var bReg) ;;
  progIntMatTranspose rB rBT (base + 12) ;;
  .assign rM (.len (.var rA)) ;;
  .assign rOut .emptyArr ;;
  progFor rI rM (
    .assign rRowA (.get (.var rA) (.var rI)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rM (
      .assign rRowB (.get (.var rBT) (.var rJ)) ;;
      .assign rAcc (.const 0) ;;
      progFor rK rM (
        .assign rAcc (.add (.var rAcc) (.mul (.get (.var rRowA) (.var rK)) (.get (.var rRowB) (.var rK))))
      ) ;;
      .assign rOutRow (.push (.var rOutRow) (.var rAcc))
    ) ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  ) ;;
  .assign dst (.var rOut)

lemma progIntMatMul_mods (aReg bReg dst base : ℕ) :
    ∀ r ∈ (progIntMatMul aReg bReg dst base).mods, r = dst ∨ InBlock r base 19 := by
  intro r hr
  simp only [progIntMatMul, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | hT | rfl | rfl |
      (rfl | rfl | rfl | (rfl | rfl | rfl | (rfl | rfl) | rfl) | rfl) | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntMatTranspose_mods (base + 1) (base + 2) (base + 12) r hT with rfl | ⟨h1, h2⟩ <;>
      exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Bit-cost upper bound for `progIntMatMul` (polynomial in `m` and entry bit width `b`). -/
def costIntMatMul (m b : ℕ) : ℕ :=
  160 * (m + 1) ^ 4 * (b + m.size + 6) + 80 * (m + 1) ^ 3 * (b + m.size + 6) ^ 2

private lemma sum_fin_int_natAbs_size_le {k : ℕ} (f : Fin k → ℤ) {w : ℕ}
    (hf : ∀ t : Fin k, (f t).natAbs.size ≤ w) :
    (∑ t : Fin k, f t).natAbs.size ≤ k.size + w := by
  apply Nat.size_le.mpr
  have h1 : (∑ t : Fin k, f t).natAbs ≤ ∑ t : Fin k, (f t).natAbs := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      exact le_trans (Int.natAbs_add_le _ _)
        (Nat.add_le_add_right (ih _ (fun t => hf t.castSucc)) _)
  have h2 : ∑ t : Fin k, (f t).natAbs ≤ k * (2 ^ w - 1) := by
    have hle : ∀ t : Fin k, (f t).natAbs ≤ 2 ^ w - 1 := fun t => by
      have := Nat.size_le.mp (hf t); omega
    calc ∑ t : Fin k, (f t).natAbs ≤ ∑ _t : Fin k, (2 ^ w - 1) := Finset.sum_le_sum fun t _ => hle t
      _ = k * (2 ^ w - 1) := by simp
  have h3 : k * (2 ^ w - 1) < 2 ^ (k.size + w) := by
    rw [pow_add]
    have hk : k < 2 ^ k.size := nat_lt_two_pow_size k
    have hw : 2 ^ w - 1 < 2 ^ w := by have : 1 ≤ 2 ^ w := Nat.one_le_two_pow; omega
    calc k * (2 ^ w - 1) ≤ k * 2 ^ w := Nat.mul_le_mul_left k (Nat.sub_le _ _)
      _ < 2 ^ k.size * 2 ^ w := Nat.mul_lt_mul_of_pos_right hk (by positivity)
  omega

theorem progIntMatMul_spec (aReg bReg dst base m : ℕ)
    (A B : Matrix (Fin m) (Fin m) ℤ) (hbReg : OutBlock bReg base 19) :
    DetSpec (progIntMatMul aReg bReg dst base)
      (fun env => env aReg = valOfIntMat A ∧ env bReg = valOfIntMat B)
      (fun _ env' => env' dst = valOfIntMat (A * B))
      (fun _ => costIntMatMul m (max (intMatMaxBits A) (intMatMaxBits B))) := by
  unfold progIntMatMul
  set rA := base
  set rB := base + 1
  set rBT := base + 2
  set rM := base + 3
  set rI := base + 4
  set rJ := base + 5
  set rK := base + 6
  set rRowA := base + 7
  set rRowB := base + 8
  set rAcc := base + 9
  set rOutRow := base + 10
  set rOut := base + 11
  set b := max (intMatMaxBits A) (intMatMaxBits B)
  set C := A * B
  have hb_ne : bReg ≠ rA := outBlock_ne_inBlock hbReg ⟨by omega, by omega⟩
  have hAb : ∀ i j, (A i j).natAbs.size ≤ b :=
    fun i j => le_trans (natAbs_size_le_intMatMaxBits A i j) (le_max_left _ _)
  have hBb : ∀ i j, (B i j).natAbs.size ≤ b :=
    fun i j => le_trans (natAbs_size_le_intMatMaxBits B i j) (le_max_right _ _)
  have hBTb : ∀ i j, (B.transpose i j).natAbs.size ≤ b := fun i j => hBb j i
  set W := 2 * b + m.size
  have hCb : ∀ i j, (C i j).natAbs.size ≤ W := fun i j => by
    change (∑ t : Fin m, A i t * B t j).natAbs.size ≤ 2 * b + m.size
    have h := sum_fin_int_natAbs_size_le (fun t : Fin m => A i t * B t j) (w := 2 * b)
      (fun t => by have := int_natAbs_mul_size_le (A i t) (B t j); have := hAb i t; have := hBb t j; omega)
    omega
  set Rin := 1 + m * (b + 3)
  set Rout := 1 + m * (W + 3)
  set Min := 1 + 2 * m + m * m * (b + 3)
  set Mout := 1 + 2 * m + m * m * (W + 3)
  have hLenA : (valOfIntMat A).bitLen ≤ Min := bitLen_valOfIntMat_le A hAb
  have hLenB : (valOfIntMat B).bitLen ≤ Min := bitLen_valOfIntMat_le B hBb
  have hLenBT : (valOfIntMat B.transpose).bitLen ≤ Min := bitLen_valOfIntMat_le B.transpose hBTb
  have hLenC : (valOfIntMat C).bitLen ≤ Mout := bitLen_valOfIntMat_le C hCb
  have hRowA_bl : ∀ i : Fin m, (valOfFinVec valOfInt (A i)).bitLen ≤ Rin :=
    fun i => bitLen_valOfIntRow_le (A i) (hAb i)
  have hRowBT_bl : ∀ j : Fin m, (valOfFinVec valOfInt (B.transpose j)).bitLen ≤ Rin :=
    fun j => bitLen_valOfIntRow_le (B.transpose j) (hBTb j)
  have hRowC_bl : ∀ i : Fin m, (valOfFinVec valOfInt (C i)).bitLen ≤ Rout :=
    fun i => bitLen_valOfIntRow_le (C i) (hCb i)
  have hms : m.size ≤ m := nat_size_le_self m
  set B_k : ℕ := 6 * Rin + 6 * m + 4 * (b + m.size + 6) ^ 2
  set B_forK : ℕ := 1 + 2 + (m * ((5 * m.size + 17) + (1 + B_k + (2 * m.size + 10))) + (5 * m.size + 17))
  set B_j : ℕ := 1 + (2 * Min + 2 * m + 6) + (1 + 2 + (1 + B_forK + (2 * Rout + 2 * (W + 4))))
  set B_forJ : ℕ := 1 + 2 + (m * ((5 * m.size + 17) + (1 + B_j + (2 * m.size + 10))) + (5 * m.size + 17))
  set B_i : ℕ := 1 + (2 * Min + 2 * m + 6) + (1 + 1 + (1 + B_forJ + (2 * Mout + 2 * Rout)))
  set rowF : Fin m → Val := fun i => valOfFinVec valOfInt (C i)
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ m, env rA = valOfIntMat A ∧ env rBT = valOfIntMat B.transpose ∧
      env rOut = partialRow rowF i hi
  set bodyK : DetProg :=
    .assign rAcc (.add (.var rAcc) (.mul (.get (.var rRowA) (.var rK)) (.get (.var rRowB) (.var rK))))
  set bodyJ : DetProg :=
    .assign rRowB (.get (.var rBT) (.var rJ)) ;;
    .assign rAcc (.const 0) ;;
    progFor rK rM bodyK ;;
    .assign rOutRow (.push (.var rOutRow) (.var rAcc))
  set bodyI : DetProg :=
    .assign rRowA (.get (.var rA) (.var rI)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rM bodyJ ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  have hForI := detSpec_for rI rM m bodyI OuterInv B_i (by omega)
    (by simp [bodyI, bodyJ, bodyK, progFor_mods, Stmt.mods]; omega)
    (by simp [bodyI, bodyJ, bodyK, progFor_mods, Stmt.mods]; omega)
    (fun i env v ⟨hi, h1, h2, h3⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3⟩)
    (fun i hi => by
      set iF : Fin m := ⟨i, hi⟩
      set colF : Fin m → Val := fun j => valOfInt (C iF j)
      have his : i.size ≤ m := le_trans (nat_size_le_self i) (le_of_lt hi)
      have hG1 : DetSpec (.assign rRowA (.get (.var rA) (.var rI)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m)
          (fun _ e' => OuterInv i e' ∧ e' rM = valOfNat m ∧ e' rRowA = valOfFinVec valOfInt (A iF))
          (fun _ => 2 * Min + 2 * m + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRowA _ _
          (fun _ => valOfFinVec valOfInt (A iF)) (2 * Min + 2 * m + 6)
          (fun e ⟨⟨_, hA, _, _⟩, hI, _⟩ =>
            (evalExpr_get_valOfIntMat A e (.var rA) (.var rI) hi hA hI).1)
          (fun e ⟨⟨_, hA, _, _⟩, hI, _⟩ => by
            have hc := (evalExpr_get_valOfIntMat A e (.var rA) (.var rI) hi hA hI).2
            rw [hc]; simp only [evalExpr, hA, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hBT, hO⟩, _, hM⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hBT,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hM, by rw [he', envSet_self]⟩
      have hG2 : DetSpec (.assign rOutRow .emptyArr)
          (fun e => OuterInv i e ∧ e rM = valOfNat m ∧ e rRowA = valOfFinVec valOfInt (A iF))
          (fun _ e' => (OuterInv i e' ∧ e' rRowA = valOfFinVec valOfInt (A iF) ∧
            e' rOutRow = partialRow colF 0 (Nat.zero_le m)) ∧ e' rM = valOfNat m)
          (fun _ => 1) := by
        refine detSpec_weaken (detSpec_assign_const rOutRow .emptyArr _ (fun _ => .arr []) 1
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hBT, hO⟩, hM, hRA⟩ he' _
        exact ⟨⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hBT,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hRA,
          by rw [he', envSet_self]; rfl⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hM⟩
      set MidInv : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ m, OuterInv i e ∧ e rRowA = valOfFinVec valOfInt (A iF) ∧
          e rOutRow = partialRow colF j hj
      have hForJ := detSpec_for rJ rM m bodyJ MidInv B_j (by omega)
        (by simp [bodyJ, bodyK, progFor_mods, Stmt.mods]; omega)
        (by simp [bodyJ, bodyK, progFor_mods, Stmt.mods]; omega)
        (fun j e v ⟨hj, ⟨hi', hA, hBT, hO⟩, hRA, hOR⟩ =>
          ⟨hj, ⟨hi', by rw [envSet_ne _ (by omega)]; exact hA,
            by rw [envSet_ne _ (by omega)]; exact hBT,
            by rw [envSet_ne _ (by omega)]; exact hO⟩,
            by rw [envSet_ne _ (by omega)]; exact hRA,
            by rw [envSet_ne _ (by omega)]; exact hOR⟩)
        (fun j hj => by
          set jF : Fin m := ⟨j, hj⟩
          have hjs : j.size ≤ m := le_trans (nat_size_le_self j) (le_of_lt hj)
          have hOR_bl : (partialRow colF j (le_of_lt hj)).bitLen ≤ Rout := by
            have h1 := bitLen_partialRow_le colF j (le_of_lt hj) (B := W + 2)
              (fun k => by simp only [colF, bitLen_valOfInt]; have := hCb iF k; omega)
            have h2 : j * (1 + (W + 2)) ≤ m * (W + 3) := by
              rw [show 1 + (W + 2) = W + 3 by omega]; exact Nat.mul_le_mul_right _ (le_of_lt hj)
            omega
          have hJ1 : DetSpec (.assign rRowB (.get (.var rBT) (.var rJ)))
              (fun e => MidInv j e ∧ e rJ = valOfNat j ∧ e rM = valOfNat m)
              (fun _ e' => MidInv j e' ∧ e' rM = valOfNat m ∧
                e' rRowB = valOfFinVec valOfInt (B.transpose jF))
              (fun _ => 2 * Min + 2 * m + 6) := by
            refine detSpec_weaken (detSpec_assign_const rRowB _ _
              (fun _ => valOfFinVec valOfInt (B.transpose jF)) (2 * Min + 2 * m + 6)
              (fun e ⟨⟨_, ⟨_, _, hBT, _⟩, _, _⟩, hJ, _⟩ =>
                (evalExpr_get_valOfIntMat B.transpose e (.var rBT) (.var rJ) hj hBT hJ).1)
              (fun e ⟨⟨_, ⟨_, _, hBT, _⟩, _, _⟩, hJ, _⟩ => by
                have hc := (evalExpr_get_valOfIntMat B.transpose e (.var rBT) (.var rJ) hj hBT hJ).2
                rw [hc]; simp only [evalExpr, hBT, hJ, bitLen_valOfNat]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨hj', ⟨hi', hA, hBT, hO⟩, hRA, hOR⟩, _, hM⟩ he' _
            exact ⟨⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hBT,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hRA,
              by rw [he', envSet_ne _ (by omega)]; exact hOR⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hM, by rw [he', envSet_self]⟩
          set partSum : ∀ k, k ≤ m → ℤ := fun k hk =>
            ∑ t : Fin k, A iF ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ *
              B ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ jF
          set KInv : ℕ → (ℕ → Val) → Prop := fun k e =>
            ∃ hk : k ≤ m, MidInv j e ∧ e rRowB = valOfFinVec valOfInt (B.transpose jF) ∧
              e rAcc = valOfInt (partSum k hk)
          have hJ2 : DetSpec (.assign rAcc (.const 0))
              (fun e => MidInv j e ∧ e rM = valOfNat m ∧
                e rRowB = valOfFinVec valOfInt (B.transpose jF))
              (fun _ e' => KInv 0 e' ∧ e' rM = valOfNat m) (fun _ => 2) := by
            refine detSpec_weaken (detSpec_assign_const rAcc (.const 0) _ (fun _ => valOfInt 0) 2
              (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨hj', ⟨hi', hA, hBT, hO⟩, hRA, hOR⟩, hM, hRB⟩ he' _
            exact ⟨⟨Nat.zero_le m, ⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hBT,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hRA,
              by rw [he', envSet_ne _ (by omega)]; exact hOR⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hRB,
              by rw [he', envSet_self]; simp [partSum]⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hM⟩
          have hForK := detSpec_for rK rM m bodyK KInv B_k (by omega)
            (by simp [bodyK, Stmt.mods]; omega) (by simp [bodyK, Stmt.mods]; omega)
            (fun k e v ⟨hk, ⟨hj', ⟨hi', hA, hBT, hO⟩, hRA, hOR⟩, hRB, hAcc⟩ =>
              ⟨hk, ⟨hj', ⟨hi', by rw [envSet_ne _ (by omega)]; exact hA,
                by rw [envSet_ne _ (by omega)]; exact hBT,
                by rw [envSet_ne _ (by omega)]; exact hO⟩,
                by rw [envSet_ne _ (by omega)]; exact hRA,
                by rw [envSet_ne _ (by omega)]; exact hOR⟩,
                by rw [envSet_ne _ (by omega)]; exact hRB,
                by rw [envSet_ne _ (by omega)]; exact hAcc⟩)
            (fun k hk => by
              set kF : Fin m := ⟨k, hk⟩
              have hks : k.size ≤ m := le_trans (nat_size_le_self k) (le_of_lt hk)
              have hacc_s : (partSum k (le_of_lt hk)).natAbs.size ≤ W := by
                have h := sum_fin_int_natAbs_size_le
                  (fun t : Fin k => A iF ⟨t.val, lt_trans t.isLt hk⟩ * B ⟨t.val, lt_trans t.isLt hk⟩ jF)
                  (w := 2 * b) (fun t => by
                    have hm := int_natAbs_mul_size_le
                      (A iF ⟨t.val, lt_trans t.isLt hk⟩) (B ⟨t.val, lt_trans t.isLt hk⟩ jF)
                    have ha' := hAb iF ⟨t.val, lt_trans t.isLt hk⟩
                    have hb' := hBb ⟨t.val, lt_trans t.isLt hk⟩ jF
                    omega)
                have hks' : k.size ≤ m.size := nat_size_mono (le_of_lt hk)
                dsimp only [partSum]
                omega
              refine detSpec_weaken (detSpec_assign_const rAcc
                (.add (.var rAcc) (.mul (.get (.var rRowA) (.var rK)) (.get (.var rRowB) (.var rK))))
                _ (fun _ => valOfInt (partSum (k + 1) hk)) B_k ?_ ?_)
                (fun _ h => h) ?_ (fun _ _ => le_rfl)
              · intro e ⟨⟨_, ⟨_, _, hRA, _⟩, hRB, hAcc⟩, hK, _⟩
                obtain ⟨h1, _⟩ := evalExpr_get_valOfFinVec valOfInt (A iF) e (.var rRowA) (.var rK) hk hRA hK
                obtain ⟨h2, _⟩ := evalExpr_get_valOfFinVec valOfInt (B.transpose jF) e (.var rRowB) (.var rK) hk hRB hK
                obtain ⟨h3, _⟩ := evalExpr_mul_int e (.get (.var rRowA) (.var rK))
                  (.get (.var rRowB) (.var rK)) (A iF kF) (B kF jF) h1 h2
                obtain ⟨h4, _⟩ := evalExpr_add_int e (.var rAcc) _ (partSum k (le_of_lt hk)) (A iF kF * B kF jF) hAcc h3
                rw [h4]; congr 1; dsimp only [partSum]; rw [Fin.sum_univ_castSucc]; rfl
              · intro e ⟨⟨_, ⟨_, _, hRA, _⟩, hRB, hAcc⟩, hK, _⟩
                obtain ⟨h1, c1⟩ := evalExpr_get_valOfFinVec valOfInt (A iF) e (.var rRowA) (.var rK) hk hRA hK
                obtain ⟨h2, c2⟩ := evalExpr_get_valOfFinVec valOfInt (B.transpose jF) e (.var rRowB) (.var rK) hk hRB hK
                obtain ⟨h3, c3⟩ := evalExpr_mul_int e (.get (.var rRowA) (.var rK))
                  (.get (.var rRowB) (.var rK)) (A iF kF) (B kF jF) h1 h2
                obtain ⟨_, c4⟩ := evalExpr_add_int e (.var rAcc) _ (partSum k (le_of_lt hk)) (A iF kF * B kF jF) hAcc h3
                have hR1 := hRowA_bl iF; have hR2 := hRowBT_bl jF
                have ha := hAb iF kF; have hb' := hBb kF jF
                have hmul_s := int_natAbs_mul_size_le (A iF kF) (B kF jF)
                rw [c4, c3, c1, c2]
                simp only [evalExpr, hAcc, hRA, hRB, hK, bitLen_valOfNat, bitLen_valOfInt]
                have hprod : ((A iF kF).natAbs.size + 2) * ((B kF jF).natAbs.size + 2) ≤
                    (b + m.size + 6) ^ 2 := by
                  have h1' : (A iF kF).natAbs.size + 2 ≤ b + m.size + 6 := by omega
                  have h2' : (B kF jF).natAbs.size + 2 ≤ b + m.size + 6 := by omega
                  rw [sq]; exact Nat.mul_le_mul h1' h2'
                have hWle : W + 6 ≤ 2 * (b + m.size + 6) := by omega
                have hQ : 6 * (b + m.size + 6) ≤ (b + m.size + 6) ^ 2 := by
                  rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
                dsimp only [B_k]
                omega
              · intro e e' ⟨⟨_, ⟨hj', ⟨hi', hA, hBT, hO⟩, hRA, hOR⟩, hRB, _⟩, _, _⟩ he' _
                exact ⟨hk, ⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
                  by rw [he', envSet_ne _ (by omega)]; exact hBT,
                  by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
                  by rw [he', envSet_ne _ (by omega)]; exact hRA,
                  by rw [he', envSet_ne _ (by omega)]; exact hOR⟩,
                  by rw [he', envSet_ne _ (by omega)]; exact hRB, by rw [he', envSet_self]⟩)
          have hPushRow : DetSpec (.assign rOutRow (.push (.var rOutRow) (.var rAcc)))
              (fun e => KInv m e ∧ e rK = valOfNat m ∧ e rM = valOfNat m)
              (fun _ e' => MidInv (j + 1) e')
              (fun _ => 2 * Rout + 2 * (W + 4)) := by
            have hPartEq : partSum m le_rfl = C iF jF := by
              simp only [partSum, C, Matrix.mul_apply]
            refine detSpec_weaken (detSpec_assign_const rOutRow _ _
              (fun _ => partialRow colF (j + 1) hj) (2 * Rout + 2 * (W + 4))
              (fun e ⟨⟨_, ⟨_, _, _, hOR⟩, _, hAcc⟩, _, _⟩ =>
                (evalExpr_push_partialRow colF hj e (.var rOutRow) (.var rAcc) hOR
                  (by simp only [evalExpr, hAcc, hPartEq]; rfl)).1)
              (fun e ⟨⟨_, ⟨_, _, _, hOR⟩, _, hAcc⟩, _, _⟩ => by
                have hAcc' : e rAcc = colF ⟨j, hj⟩ := by rw [hAcc, hPartEq]
                have hc := (evalExpr_push_partialRow colF hj e (.var rOutRow) (.var rAcc) hOR hAcc').2
                have hcb : (colF ⟨j, hj⟩).bitLen ≤ W + 2 := by
                  simp only [colF, bitLen_valOfInt]; have := hCb iF ⟨j, hj⟩; omega
                rw [hc]; simp only [evalExpr, hOR, hAcc']; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨_, ⟨_, ⟨hi', hA, hBT, hO⟩, hRA, _⟩, _, _⟩, _, _⟩ he' _
            exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hBT,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hRA, by rw [he', envSet_self]⟩
          have hK2 := detSpec_seq_const hForK hPushRow (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
          have hJ2K := detSpec_seq_const hJ2 hK2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
          exact detSpec_seq_const hJ1 hJ2K (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
      have hPushOut : DetSpec (.assign rOut (.push (.var rOut) (.var rOutRow)))
          (fun e => MidInv m e ∧ e rJ = valOfNat m ∧ e rM = valOfNat m)
          (fun _ e' => OuterInv (i + 1) e')
          (fun _ => 2 * Mout + 2 * Rout) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _ (fun _ => partialRow rowF (i + 1) hi)
          (2 * Mout + 2 * Rout)
          (fun e ⟨⟨_, ⟨_, _, _, hO⟩, _, hOR⟩, _, _⟩ =>
            (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO
              (hOR.trans (partialRow_valOfFinVec valOfInt (C iF)))).1)
          (fun e ⟨⟨_, ⟨hi', _, _, hO⟩, _, hOR⟩, _, _⟩ => by
            have hOR' : e rOutRow = rowF ⟨i, hi⟩ :=
              hOR.trans (partialRow_valOfFinVec valOfInt (C iF))
            have hc := (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO hOR').2
            have h1 := bitLen_partialRow_le rowF i hi' (B := Rout) hRowC_bl
            have h2 : i * (1 + Rout) ≤ m * (1 + Rout) := Nat.mul_le_mul_right _ hi'
            have h3 : 1 + m * (1 + Rout) = Mout := by dsimp only [Rout, Mout]; ring
            have h4 : (rowF ⟨i, hi⟩).bitLen ≤ Rout := hRowC_bl ⟨i, hi⟩
            rw [hc]; simp only [evalExpr, hO, hOR']; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, ⟨_, hA, hBT, _⟩, _, _⟩, _, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hBT, by rw [he', envSet_self]⟩
      have h34 := detSpec_seq_const hForJ hPushOut (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h234 := detSpec_seq_const hG2 h34
        (fun _ _ _ ⟨h1, h2⟩ _ => ⟨⟨Nat.zero_le m, h1⟩, h2⟩) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const hG1 h234 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
  have hI1 : DetSpec (.assign rA (.var aReg))
      (fun env => env aReg = valOfIntMat A ∧ env bReg = valOfIntMat B)
      (fun env env' => env' = envSet env rA (valOfIntMat A)) (fun _ => Min) :=
    detSpec_assign_const rA _ _ (fun _ => valOfIntMat A) Min
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1]; exact hLenA)
  have hI2 : DetSpec (.assign rB (.var bReg))
      (fun env => env rA = valOfIntMat A ∧ env bReg = valOfIntMat B)
      (fun env env' => env' = envSet env rB (valOfIntMat B)) (fun _ => Min) :=
    detSpec_assign_const rB _ _ (fun _ => valOfIntMat B) Min
      (fun env h => by simp [evalExpr, h.2]) (fun env h => by simp [evalExpr, h.2]; exact hLenB)
  have hTr : DetSpec (progIntMatTranspose rB rBT (base + 12))
      (fun env => env rA = valOfIntMat A ∧ env rB = valOfIntMat B)
      (fun _ env' => env' rA = valOfIntMat A ∧ env' rBT = valOfIntMat B.transpose)
      (fun _ => costIntMatTranspose m b) := by
    refine detSpec_weaken (B' := fun _ => costIntMatTranspose m b)
      (progIntMatTranspose_spec rB rBT (base + 12) m B)
      (fun env h => h.2) ?_ ?_
    · intro env env' ⟨hA, _⟩ hp hfr
      have hno : rA ∉ (progIntMatTranspose rB rBT (base + 12)).mods := by
        intro hm; rcases progIntMatTranspose_mods rB rBT (base + 12) rA hm with h | ⟨h1, _⟩ <;> omega
      exact ⟨by rw [hfr rA hno]; exact hA, hp⟩
    · intro _ _; unfold costIntMatTranspose
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_max_right _ _) 6)
  have hI3 : DetSpec (.assign rM (.len (.var rA)))
      (fun env => env rA = valOfIntMat A ∧ env rBT = valOfIntMat B.transpose)
      (fun env env' => env' = envSet env rM (valOfNat m)) (fun _ => 2 * Min) :=
    detSpec_assign_const rM _ _ (fun _ => valOfNat m) (2 * Min)
      (fun env h => (evalExpr_len_valOfIntMat A env (.var rA) h.1).1)
      (fun env h => by
        have hc := (evalExpr_len_valOfIntMat A env (.var rA) h.1).2
        rw [hc]; simp only [evalExpr, h.1]; omega)
  have hI4 : DetSpec (.assign rOut .emptyArr)
      (fun env => env rA = valOfIntMat A ∧ env rBT = valOfIntMat B.transpose ∧ env rM = valOfNat m)
      (fun _ env' => OuterInv 0 env' ∧ env' rM = valOfNat m) (fun _ => 1) := by
    refine detSpec_weaken (detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro env env' ⟨hA, hBT, hM⟩ he' _
    exact ⟨⟨Nat.zero_le m, by rw [he', envSet_ne _ (by omega)]; exact hA,
      by rw [he', envSet_ne _ (by omega)]; exact hBT,
      by rw [he', envSet_self]; rfl⟩, by rw [he', envSet_ne _ (by omega)]; exact hM⟩
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun env => OuterInv m env ∧ env rI = valOfNat m ∧ env rM = valOfNat m)
      (fun _ env' => env' dst = valOfIntMat C) (fun _ => Mout) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfIntMat C) Mout
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        simp only [evalExpr, hO]
        exact partialRow_valOfFinVec (fun i : Fin m => valOfFinVec valOfInt (C i)) id)
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        have hEq : partialRow rowF m le_rfl = valOfIntMat C :=
          partialRow_valOfFinVec (fun i : Fin m => valOfFinVec valOfInt (C i)) id
        simp only [evalExpr, hO, hEq]; exact hLenC))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have h56 := detSpec_seq_const hForI hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h456 := detSpec_seq_const hI4 h56 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h3456 := detSpec_seq_const hI3 h456
    (fun env env₁ ⟨hA, hBT⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA,
      by rw [he₁, envSet_ne _ (by omega)]; exact hBT, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hTrAll := detSpec_seq_const hTr h3456 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h2All := detSpec_seq_const hI2 hTrAll
    (fun env env₁ ⟨hA, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h2All
    (fun env env₁ ⟨_, hB⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ hb_ne]; exact hB⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costIntMatMul costIntMatTranspose
  set M1 := m + 1
  set D := b + m.size + 6
  set X1 := M1 * D
  set X2 := M1 ^ 2 * D
  set X3 := M1 ^ 3 * D
  set X4 := M1 ^ 4 * D
  set Y0 := D ^ 2
  set Y1 := M1 * D ^ 2
  set Y2 := M1 ^ 2 * D ^ 2
  set Y3 := M1 ^ 3 * D ^ 2
  have hD6 : 6 ≤ D := by omega
  have hM1_ge : 1 ≤ M1 := by omega
  have hX12 : X1 ≤ X2 := Nat.mul_le_mul_right D (Nat.le_self_pow (by decide) M1)
  have hX23 : X2 ≤ X3 := Nat.mul_le_mul_right D (Nat.pow_le_pow_right hM1_ge (by decide))
  have hX34 : X3 ≤ X4 := Nat.mul_le_mul_right D (Nat.pow_le_pow_right hM1_ge (by decide))
  have h6M_X1 : 6 * M1 ≤ X1 := by rw [mul_comm]; exact Nat.mul_le_mul_left M1 hD6
  have hD_X1 : D ≤ X1 := Nat.le_mul_of_pos_left D (by omega)
  have hRin : Rin ≤ X1 := by dsimp only [Rin, X1, M1, D]; nlinarith
  have hRout : Rout ≤ 2 * X1 := by dsimp only [Rout, W, X1, M1, D]; nlinarith
  have hMin : Min ≤ X2 := by
    have h1 : 1 + 2 * m + m * m ≤ M1 ^ 2 := by dsimp only [M1]; nlinarith
    have h2 : 1 + 2 * m ≤ (1 + 2 * m) * D := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : m * m * (b + 3) ≤ m * m * D := Nat.mul_le_mul_left _ (by omega)
    have h4 : (1 + 2 * m) * D + m * m * D = (1 + 2 * m + m * m) * D := by ring
    have h5 : (1 + 2 * m + m * m) * D ≤ X2 := Nat.mul_le_mul_right D h1
    dsimp only [Min]; omega
  have hMout : Mout ≤ 2 * X2 := by
    have h1 : 1 + 2 * m + m * m ≤ M1 ^ 2 := by dsimp only [M1]; nlinarith
    have h2 : 1 + 2 * m ≤ (1 + 2 * m) * (2 * D) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : m * m * (W + 3) ≤ m * m * (2 * D) := Nat.mul_le_mul_left _ (by dsimp only [W, D]; omega)
    have h4 : (1 + 2 * m) * (2 * D) + m * m * (2 * D) = (1 + 2 * m + m * m) * (2 * D) := by ring
    have h5 : (1 + 2 * m + m * m) * (2 * D) ≤ M1 ^ 2 * (2 * D) := Nat.mul_le_mul_right _ h1
    have h6 : M1 ^ 2 * (2 * D) = 2 * X2 := by dsimp only [X2]; ring
    dsimp only [Mout]; omega
  have hBk : B_k ≤ 12 * X1 + 4 * Y0 := by
    have hEq : B_k = 6 * Rin + 6 * m + 4 * Y0 := rfl
    omega
  have hForK : B_forK ≤ 24 * X2 + 4 * Y1 := by
    dsimp only [B_forK]
    have h1 : (5 * m.size + 17) + (1 + B_k + (2 * m.size + 10)) ≤ 18 * X1 + 4 * Y0 := by omega
    have h2 : m * ((5 * m.size + 17) + (1 + B_k + (2 * m.size + 10))) ≤ 18 * X2 + 4 * Y1 := by
      calc m * ((5 * m.size + 17) + (1 + B_k + (2 * m.size + 10)))
          ≤ M1 * (18 * X1 + 4 * Y0) := Nat.mul_le_mul (by omega) h1
        _ = 18 * X2 + 4 * Y1 := by dsimp only [X1, X2, Y0, Y1]; ring
    omega
  have hBj : B_j ≤ 36 * X2 + 4 * Y1 := by
    dsimp only [B_j]
    have hWD : W + 4 ≤ 2 * D := by dsimp only [W, D]; omega
    omega
  have hForJ : B_forJ ≤ 48 * X3 + 4 * Y2 := by
    dsimp only [B_forJ]
    have h1 : (5 * m.size + 17) + (1 + B_j + (2 * m.size + 10)) ≤ 42 * X2 + 4 * Y1 := by omega
    have h2 : m * ((5 * m.size + 17) + (1 + B_j + (2 * m.size + 10))) ≤ 42 * X3 + 4 * Y2 := by
      calc m * ((5 * m.size + 17) + (1 + B_j + (2 * m.size + 10)))
          ≤ M1 * (42 * X2 + 4 * Y1) := Nat.mul_le_mul (by omega) h1
        _ = 42 * X3 + 4 * Y2 := by dsimp only [X2, X3, Y1, Y2]; ring
    omega
  have hBi : B_i ≤ 64 * X3 + 4 * Y2 := by dsimp only [B_i]; omega
  have hStep : (5 * m.size + 17) + (1 + B_i + (2 * m.size + 10)) ≤ 70 * X3 + 4 * Y2 := by omega
  have hmStep : m * ((5 * m.size + 17) + (1 + B_i + (2 * m.size + 10))) ≤ 70 * X4 + 4 * Y3 := by
    calc m * ((5 * m.size + 17) + (1 + B_i + (2 * m.size + 10)))
        ≤ M1 * (70 * X3 + 4 * Y2) := Nat.mul_le_mul (by omega) hStep
      _ = 70 * X4 + 4 * Y3 := by dsimp only [X3, X4, Y2, Y3]; ring
  have hTrBd : 60 * M1 ^ 4 * (b + 6) ≤ 60 * X4 := by
    calc 60 * M1 ^ 4 * (b + 6) = 60 * (M1 ^ 4 * (b + 6)) := by ring
      _ ≤ 60 * X4 := Nat.mul_le_mul_left 60 (Nat.mul_le_mul_left _ (by omega))
  rw [show 160 * (m + 1) ^ 4 * (b + m.size + 6) + 80 * (m + 1) ^ 3 * (b + m.size + 6) ^ 2 =
      160 * X4 + 80 * Y3 by dsimp only [X4, Y3, M1, D]; ring]
  omega

/-- Trace `Matrix.trace A` of a square `m × m` integer matrix.
Uses 5 scratch registers `[base, base + 5)`. -/
def progIntMatTrace (aReg dst base : ℕ) : DetProg :=
  let rA := base
  let rM := base + 1
  let rI := base + 2
  let rRow := base + 3
  let rAcc := base + 4
  .assign rA (.var aReg) ;;
  .assign rM (.len (.var rA)) ;;
  .assign rAcc (.const 0) ;;
  progFor rI rM (
    .assign rRow (.get (.var rA) (.var rI)) ;;
    .assign rAcc (.add (.var rAcc) (.get (.var rRow) (.var rI)))
  ) ;;
  .assign dst (.var rAcc)

lemma progIntMatTrace_mods (aReg dst base : ℕ) :
    ∀ r ∈ (progIntMatTrace aReg dst base).mods, r = dst ∨ InBlock r base 5 := by
  intro r hr
  simp only [progIntMatTrace, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | (rfl | rfl | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progIntMatTrace`. -/
def costIntMatTrace (m b : ℕ) : ℕ :=
  30 * (m + 1) ^ 3 * (b + 6)

theorem progIntMatTrace_spec (aReg dst base m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) :
    DetSpec (progIntMatTrace aReg dst base)
      (fun env => env aReg = valOfIntMat A)
      (fun _ env' => env' dst = valOfInt (Matrix.trace A))
      (fun _ => costIntMatTrace m (intMatMaxBits A)) := by
  unfold progIntMatTrace
  set rA := base
  set rM := base + 1
  set rI := base + 2
  set rRow := base + 3
  set rAcc := base + 4
  set b := intMatMaxBits A
  have hAb : ∀ i j, (A i j).natAbs.size ≤ b := natAbs_size_le_intMatMaxBits A
  set R := 1 + m * (b + 3)
  set M_sz := 1 + 2 * m + m * m * (b + 3)
  have hLenA : (valOfIntMat A).bitLen ≤ M_sz := bitLen_valOfIntMat_le A hAb
  have hRowA_bl : ∀ i : Fin m, (valOfFinVec valOfInt (A i)).bitLen ≤ R :=
    fun i => bitLen_valOfIntRow_le (A i) (hAb i)
  have hms : m.size ≤ m := nat_size_le_self m
  set partTr : ∀ k, k ≤ m → ℤ := fun k hk =>
    ∑ t : Fin k, A ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ ⟨t.val, lt_of_lt_of_le t.isLt hk⟩
  set B_step : ℕ := 1 + (2 * M_sz + 2 * m + 6) + (2 * R + 4 * m + 4 * (b + 6))
  set Inv : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ m, env rA = valOfIntMat A ∧ env rAcc = valOfInt (partTr i hi)
  set bodyI : DetProg :=
    .assign rRow (.get (.var rA) (.var rI)) ;;
    .assign rAcc (.add (.var rAcc) (.get (.var rRow) (.var rI)))
  have hForI := detSpec_for rI rM m bodyI Inv B_step (by omega)
    (by simp [bodyI, Stmt.mods]; omega) (by simp [bodyI, Stmt.mods]; omega)
    (fun i env v ⟨hi, hA, hAcc⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact hA, by rw [envSet_ne _ (by omega)]; exact hAcc⟩)
    (fun i hi => by
      set iF : Fin m := ⟨i, hi⟩
      have his : i.size ≤ m := le_trans (nat_size_le_self i) (le_of_lt hi)
      have htr_s : (partTr i (le_of_lt hi)).natAbs.size ≤ m.size + b := by
        have h := sum_fin_int_natAbs_size_le
          (fun t : Fin i => A ⟨t.val, lt_trans t.isLt hi⟩ ⟨t.val, lt_trans t.isLt hi⟩)
          (w := b) (fun t => hAb _ _)
        have : i.size ≤ m.size := nat_size_mono (le_of_lt hi)
        dsimp only [partTr]
        omega
      have hS1 : DetSpec (.assign rRow (.get (.var rA) (.var rI)))
          (fun e => Inv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m)
          (fun _ e' => Inv i e' ∧ e' rI = valOfNat i ∧ e' rRow = valOfFinVec valOfInt (A iF))
          (fun _ => 2 * M_sz + 2 * m + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRow _ _
          (fun _ => valOfFinVec valOfInt (A iF)) (2 * M_sz + 2 * m + 6)
          (fun e ⟨⟨_, hA, _⟩, hI, _⟩ =>
            (evalExpr_get_valOfIntMat A e (.var rA) (.var rI) hi hA hI).1)
          (fun e ⟨⟨_, hA, _⟩, hI, _⟩ => by
            have hc := (evalExpr_get_valOfIntMat A e (.var rA) (.var rI) hi hA hI).2
            rw [hc]; simp only [evalExpr, hA, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hAcc⟩, hI, _⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hAcc⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI, by rw [he', envSet_self]⟩
      have hS2 : DetSpec (.assign rAcc (.add (.var rAcc) (.get (.var rRow) (.var rI))))
          (fun e => Inv i e ∧ e rI = valOfNat i ∧ e rRow = valOfFinVec valOfInt (A iF))
          (fun _ e' => Inv (i + 1) e')
          (fun _ => 2 * R + 4 * m + 4 * (b + 6)) := by
        refine detSpec_weaken (detSpec_assign_const rAcc _ _
          (fun _ => valOfInt (partTr (i + 1) hi)) (2 * R + 4 * m + 4 * (b + 6))
          (fun e ⟨⟨_, _, hAcc⟩, hI, hRw⟩ => by
            obtain ⟨h1, _⟩ := evalExpr_get_valOfFinVec valOfInt (A iF) e (.var rRow) (.var rI) hi hRw hI
            obtain ⟨h2, _⟩ := evalExpr_add_int e (.var rAcc) (.get (.var rRow) (.var rI))
              (partTr i (le_of_lt hi)) (A iF iF) hAcc h1
            rw [h2]; congr 1; dsimp only [partTr]; rw [Fin.sum_univ_castSucc]; rfl)
          (fun e ⟨⟨_, _, hAcc⟩, hI, hRw⟩ => by
            obtain ⟨h1, c1⟩ := evalExpr_get_valOfFinVec valOfInt (A iF) e (.var rRow) (.var rI) hi hRw hI
            obtain ⟨_, c2⟩ := evalExpr_add_int e (.var rAcc) (.get (.var rRow) (.var rI))
              (partTr i (le_of_lt hi)) (A iF iF) hAcc h1
            have hR1 := hRowA_bl iF; have ha := hAb iF iF
            rw [c2, c1]; simp only [evalExpr, hAcc, hRw, hI, bitLen_valOfNat, bitLen_valOfInt]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, hA, _⟩, _, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact hA, by rw [he', envSet_self]⟩
      exact detSpec_seq_const hS1 hS2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
  have hI1 : DetSpec (.assign rA (.var aReg))
      (fun env => env aReg = valOfIntMat A)
      (fun env env' => env' = envSet env rA (valOfIntMat A)) (fun _ => M_sz) :=
    detSpec_assign_const rA _ _ (fun _ => valOfIntMat A) M_sz
      (fun env h => by simp [evalExpr, h]) (fun env h => by simp [evalExpr, h]; exact hLenA)
  have hI2 : DetSpec (.assign rM (.len (.var rA)))
      (fun env => env rA = valOfIntMat A)
      (fun env env' => env' = envSet env rM (valOfNat m)) (fun _ => 2 * M_sz) :=
    detSpec_assign_const rM _ _ (fun _ => valOfNat m) (2 * M_sz)
      (fun env h => (evalExpr_len_valOfIntMat A env (.var rA) h).1)
      (fun env h => by
        have hc := (evalExpr_len_valOfIntMat A env (.var rA) h).2
        rw [hc]; simp only [evalExpr, h]; omega)
  have hI3 : DetSpec (.assign rAcc (.const 0))
      (fun env => env rA = valOfIntMat A ∧ env rM = valOfNat m)
      (fun _ env' => Inv 0 env' ∧ env' rM = valOfNat m) (fun _ => 2) := by
    refine detSpec_weaken (detSpec_assign_const rAcc (.const 0) _ (fun _ => valOfInt 0) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro env env' ⟨hA, hM⟩ he' _
    exact ⟨⟨Nat.zero_le m, by rw [he', envSet_ne _ (by omega)]; exact hA,
      by rw [he', envSet_self]; simp [partTr]⟩, by rw [he', envSet_ne _ (by omega)]; exact hM⟩
  have hFin : DetSpec (.assign dst (.var rAcc))
      (fun env => Inv m env ∧ env rI = valOfNat m ∧ env rM = valOfNat m)
      (fun _ env' => env' dst = valOfInt (Matrix.trace A)) (fun _ => m + b + 4) := by
    have hTrEq : partTr m le_rfl = Matrix.trace A := by
      simp only [partTr, Matrix.trace, Matrix.diag]
    refine detSpec_weaken (detSpec_assign_const dst (.var rAcc) _
      (fun _ => valOfInt (Matrix.trace A)) (m + b + 4)
      (fun env ⟨⟨_, _, hAcc⟩, _, _⟩ => by
        simp only [evalExpr, hAcc, hTrEq])
      (fun env ⟨⟨_, _, hAcc⟩, _, _⟩ => by
        have htr := sum_fin_int_natAbs_size_le (fun t : Fin m => A t t) (w := b) (fun t => hAb t t)
        simp only [evalExpr, hAcc, hTrEq, Matrix.trace, Matrix.diag, valOfInt, Val.bitLen_int]; omega))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have h45 := detSpec_seq_const hForI hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h345 := detSpec_seq_const hI3 h45 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h2345 := detSpec_seq_const hI2 h345
    (fun env env₁ hA he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 h2345
    (fun env env₁ _ he₁ _ => by rw [he₁, envSet_self]) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costIntMatTrace
  set M1 := m + 1
  set B6 := b + 6
  set X1 := M1 * B6
  set X2 := M1 ^ 2 * B6
  set X3 := M1 ^ 3 * B6
  have hM1_ge : 1 ≤ M1 := by omega
  have hX12 : X1 ≤ X2 := Nat.mul_le_mul_right B6 (Nat.le_self_pow (by decide) M1)
  have hX23 : X2 ≤ X3 := Nat.mul_le_mul_right B6 (Nat.pow_le_pow_right hM1_ge (by decide))
  have h6M_X1 : 6 * M1 ≤ X1 := by rw [mul_comm]; exact Nat.mul_le_mul_left M1 (by omega)
  have hB6_X1 : B6 ≤ X1 := Nat.le_mul_of_pos_left B6 (by omega)
  have hR_le : R ≤ X1 := by dsimp only [R, X1, M1, B6]; nlinarith
  have hM_le : M_sz ≤ X2 := by dsimp only [M_sz, X2, M1, B6]; nlinarith
  have hStep : (5 * m.size + 17) + (1 + B_step + (2 * m.size + 10)) ≤ 18 * X2 := by
    have hEq : B_step = 1 + (2 * M_sz + 2 * m + 6) + (2 * R + 4 * m + 4 * B6) := rfl
    omega
  have hmStep : m * ((5 * m.size + 17) + (1 + B_step + (2 * m.size + 10))) ≤ 18 * X3 := by
    calc m * ((5 * m.size + 17) + (1 + B_step + (2 * m.size + 10)))
        ≤ M1 * (18 * X2) := Nat.mul_le_mul (by omega) hStep
      _ = 18 * X3 := by dsimp only [X2, X3]; ring
  rw [show 30 * (m + 1) ^ 3 * (b + 6) = 30 * X3 by dsimp only [X3, M1, B6]; ring]
  omega

end Graded.BitWhile
