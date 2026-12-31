import GradedSynthesis.Closures.BitMachine.BankDet.BankConstruction
import GradedSynthesis.Closures.BitMachine.Language.BitLib

/-!
# Programs whose running time is polynomial in `M h`

A small calculus for deterministic programs on integers and arrays that receive two positive
integers `M` and `h`. All constants may depend on the program but not on `M` and `h`.

* `PolyBound I f`: on the instances in `I`, `f M h` is at most a fixed power of `M h + 2`.
* `Regs L`: the registers listed in `L M h` hold the listed values.
* `Evals I S e f`: in every state satisfying `S`, the expression `e` evaluates to `f M h`, with
  polynomial bit cost.
* `PolyTime I P Pre Post`: `P` takes every state satisfying `Pre` to one satisfying `Post`, with
  polynomial bit cost.

Each notion has the closure rules needed to assemble a program from known parts.
-/

namespace Graded.Paper.InducedMatchings

open Graded.BankDet Graded.BitWhile

variable {I : ℕ → ℕ → Prop}

/-! ### Polynomially bounded functions -/

/-- On the instances in `I`, `f M h` is at most a fixed power of `M h + 2`. -/
def PolyBound (I : ℕ → ℕ → Prop) (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ d, ∀ M h, I M h → f M h ≤ (M * h + 2) ^ d

namespace PolyBound

variable {f g : ℕ → ℕ → ℕ}

lemma mono (hg : PolyBound I g) (hfg : ∀ M h, I M h → f M h ≤ g M h) : PolyBound I f := by
  obtain ⟨d, hd⟩ := hg
  exact ⟨d, fun M h hI => (hfg M h hI).trans (hd M h hI)⟩

lemma const (c : ℕ) : PolyBound I (fun _ _ => c) :=
  ⟨c, fun _ _ _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)⟩

lemma prod : PolyBound I (fun M h => M * h) := ⟨1, fun M h _ => by rw [pow_one]; exact Nat.le_add_right _ _⟩

lemma add (hf : PolyBound I f) (hg : PolyBound I g) : PolyBound I (fun M h => f M h + g M h) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨e, he⟩ := hg
  refine ⟨d + e + 1, fun M h hI => ?_⟩
  have h1 : (M * h + 2) ^ d ≤ (M * h + 2) ^ (d + e) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (M * h + 2) ^ e ≤ (M * h + 2) ^ (d + e) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 * (M * h + 2) ^ (d + e) ≤ (M * h + 2) ^ (d + e + 1) := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have := hd M h hI
  have := he M h hI
  show f M h + g M h ≤ _
  omega

lemma mul (hf : PolyBound I f) (hg : PolyBound I g) : PolyBound I (fun M h => f M h * g M h) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨e, he⟩ := hg
  exact ⟨d + e, fun M h hI => by rw [pow_add]; exact Nat.mul_le_mul (hd M h hI) (he M h hI)⟩

lemma pow (hf : PolyBound I f) (c : ℕ) : PolyBound I (fun M h => f M h ^ c) := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨d * c, fun M h hI => by rw [pow_mul]; exact Nat.pow_le_pow_left (hd M h hI) c⟩

lemma size (hf : PolyBound I f) : PolyBound I (fun M h => (f M h).size) :=
  hf.mono fun _ _ _ => nat_size_le_self' _

lemma restrict {J : ℕ → ℕ → Prop} (hf : PolyBound I f) (hJ : ∀ M h, J M h → I M h) :
    PolyBound J f := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨d, fun M h hI => hd M h (hJ M h hI)⟩

end PolyBound

/-- Closes goals `PolyBound I f` for `f` built by sums, products, fixed powers and binary lengths
from functions bounded by hypotheses. -/
macro "poly_bound" : tactic =>
  `(tactic| repeat' with_reducible first
    | assumption
    | exact PolyBound.const _
    | exact PolyBound.prod
    | apply PolyBound.add
    | apply PolyBound.mul
    | apply PolyBound.pow
    | apply PolyBound.size)

/-! ### Register contents -/

/-- The registers listed in `L M h` hold the listed values. -/
def Regs (L : ℕ → ℕ → List (ℕ × Val)) (M h : ℕ) (env : ℕ → Val) : Prop :=
  ∀ p ∈ L M h, env p.1 = p.2

lemma Regs.get {L : ℕ → ℕ → List (ℕ × Val)} {M h : ℕ} {env : ℕ → Val} (hL : Regs L M h env)
    {r : ℕ} {v : Val} (hr : (r, v) ∈ L M h) : env r = v := hL (r, v) hr

/-! ### Expressions -/

/-- In every state satisfying `S`, `e` evaluates to `f M h` with polynomial bit cost. -/
def Evals (I : ℕ → ℕ → Prop) (S : ℕ → ℕ → (ℕ → Val) → Prop) (e : Expr) (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ d, ∀ M h env, I M h → S M h env →
    (evalExpr env e).1 = valOfNat (f M h) ∧ (evalExpr env e).2 ≤ (M * h + 2) ^ d

namespace Evals

variable {S : ℕ → ℕ → (ℕ → Val) → Prop} {e e₁ e₂ : Expr} {f g : ℕ → ℕ → ℕ}

lemma congr (he : Evals I S e f) (hfg : ∀ M h, I M h → f M h = g M h) : Evals I S e g := by
  obtain ⟨d, hd⟩ := he
  exact ⟨d, fun M h env hI hS => by rw [← hfg M h hI]; exact hd M h env hI hS⟩

lemma const (c : ℕ) : Evals I S (.const c) (fun _ _ => c) := by
  obtain ⟨d, hd⟩ := PolyBound.const (I := I) (c.size + 2)
  exact ⟨d, fun M h env hI _ => ⟨rfl, by simpa [evalExpr] using hd M h hI⟩⟩

lemma var {r : ℕ} (hr : ∀ M h env, I M h → S M h env → env r = valOfNat (f M h))
    (hf : PolyBound I f) : Evals I S (.var r) f := by
  obtain ⟨d, hd⟩ := hf.size.add (PolyBound.const 2)
  refine ⟨d, fun M h env hI hS => ?_⟩
  have h1 := hr M h env hI hS
  exact ⟨h1, by simpa [evalExpr, h1] using hd M h hI⟩

private lemma bitLen_le_cost {env : ℕ → Val} {e : Expr} {v : Val} (hv : (evalExpr env e).1 = v) :
    v.bitLen ≤ (evalExpr env e).2 := hv ▸ bitLen_evalExpr_le env e

private lemma two_cost {X d e c₁ c₂ b₁ b₂ : ℕ} (hX : 2 ≤ X) (h1 : c₁ ≤ X ^ d) (h2 : c₂ ≤ X ^ e)
    (h3 : b₁ ≤ c₁) (h4 : b₂ ≤ c₂) :
    c₁ + c₂ + b₁ + b₂ ≤ X ^ (d + e + 2) ∧ c₁ + c₂ + b₁ * b₂ ≤ X ^ (d + e + 2) := by
  have hd : X ^ d ≤ X ^ (d + e) := Nat.pow_le_pow_right (by omega) (by omega)
  have he : X ^ e ≤ X ^ (d + e) := Nat.pow_le_pow_right (by omega) (by omega)
  have hX2 : 4 ≤ X ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hX 2)
  have h5 : 4 * X ^ (d + e) ≤ X ^ (d + e + 2) := by
    rw [pow_add X (d + e) 2, mul_comm]; exact Nat.mul_le_mul_left _ hX2
  have h6 : b₁ * b₂ ≤ X ^ (d + e) := by
    rw [pow_add]; exact Nat.mul_le_mul (h3.trans h1) (h4.trans h2)
  constructor <;> omega

lemma add (h₁ : Evals I S e₁ f) (h₂ : Evals I S e₂ g) :
    Evals I S (.add e₁ e₂) (fun M h => f M h + g M h) := by
  obtain ⟨d, hd⟩ := h₁
  obtain ⟨e, he⟩ := h₂
  refine ⟨d + e + 2, fun M h env hI hS => ?_⟩
  obtain ⟨hv, hc⟩ := hd M h env hI hS
  obtain ⟨hv', hc'⟩ := he M h env hI hS
  have hk := evalExpr_add_int env e₁ e₂ (f M h) (g M h) hv hv'
  refine ⟨by rw [hk.1]; simp [valOfInt, valOfNat], ?_⟩
  rw [hk.2]
  exact (two_cost (by omega) hc hc' (bitLen_le_cost hv) (bitLen_le_cost hv')).1

lemma sub (h₁ : Evals I S e₁ f) (h₂ : Evals I S e₂ g) (hgf : ∀ M h, I M h → g M h ≤ f M h) :
    Evals I S (.sub e₁ e₂) (fun M h => f M h - g M h) := by
  obtain ⟨d, hd⟩ := h₁
  obtain ⟨e, he⟩ := h₂
  refine ⟨d + e + 2, fun M h env hI hS => ?_⟩
  obtain ⟨hv, hc⟩ := hd M h env hI hS
  obtain ⟨hv', hc'⟩ := he M h env hI hS
  have hk := evalExpr_sub_int env e₁ e₂ (f M h) (g M h) hv hv'
  refine ⟨by rw [hk.1]; simp [valOfInt, valOfNat, Nat.cast_sub (hgf M h hI)], ?_⟩
  rw [hk.2]
  exact (two_cost (by omega) hc hc' (bitLen_le_cost hv) (bitLen_le_cost hv')).1

lemma mul (h₁ : Evals I S e₁ f) (h₂ : Evals I S e₂ g) :
    Evals I S (.mul e₁ e₂) (fun M h => f M h * g M h) := by
  obtain ⟨d, hd⟩ := h₁
  obtain ⟨e, he⟩ := h₂
  refine ⟨d + e + 2, fun M h env hI hS => ?_⟩
  obtain ⟨hv, hc⟩ := hd M h env hI hS
  obtain ⟨hv', hc'⟩ := he M h env hI hS
  have hk := evalExpr_mul_int env e₁ e₂ (f M h) (g M h) hv hv'
  refine ⟨by rw [hk.1]; simp [valOfInt, valOfNat], ?_⟩
  rw [hk.2]
  exact (two_cost (by omega) hc hc' (bitLen_le_cost hv) (bitLen_le_cost hv')).2

/-- The comparison `e₁ ≤ e₂` evaluates to `1` or `0`. -/
lemma le (h₁ : Evals I S e₁ f) (h₂ : Evals I S e₂ g) :
    Evals I S (.le e₁ e₂) (fun M h => if f M h ≤ g M h then 1 else 0) := by
  obtain ⟨d, hd⟩ := h₁
  obtain ⟨e, he⟩ := h₂
  refine ⟨d + e + 2, fun M h env hI hS => ?_⟩
  obtain ⟨hv, hc⟩ := hd M h env hI hS
  obtain ⟨hv', hc'⟩ := he M h env hI hS
  have hval : (evalExpr env (.le e₁ e₂)).1 = valOfNat (if f M h ≤ g M h then 1 else 0) ∧
      (evalExpr env (.le e₁ e₂)).2 = (evalExpr env e₁).2 + (evalExpr env e₂).2 +
        (valOfNat (f M h)).bitLen + (valOfNat (g M h)).bitLen := by
    simp only [evalExpr, hv, hv', valOfNat]
    refine ⟨?_, trivial⟩
    split_ifs with h1 h2 h2 <;> simp_all
  refine ⟨hval.1, ?_⟩
  rw [hval.2]
  exact (two_cost (by omega) hc hc' (bitLen_le_cost hv) (bitLen_le_cost hv')).1

/-- The product of two tests is the test of the conjunction. -/
lemma and {p q : ℕ → ℕ → Prop} [∀ M h, Decidable (p M h)] [∀ M h, Decidable (q M h)]
    (h₁ : Evals I S e₁ (fun M h => if p M h then 1 else 0))
    (h₂ : Evals I S e₂ (fun M h => if q M h then 1 else 0)) :
    Evals I S (.mul e₁ e₂) (fun M h => if p M h ∧ q M h then 1 else 0) :=
  (h₁.mul h₂).congr fun M h _ => by
    by_cases hp : p M h <;> by_cases hq : q M h <;> simp [hp, hq]

/-- The length of an array of polynomial size. -/
lemma len {r : ℕ} {xs : ℕ → ℕ → List Val} {s : ℕ → ℕ → ℕ}
    (hr : ∀ M h env, I M h → S M h env → env r = .arr (xs M h))
    (hs : PolyBound I s) (hxs : ∀ M h, I M h → (Val.arr (xs M h)).bitLen ≤ s M h) :
    Evals I S (.len (.var r)) (fun M h => (xs M h).length) := by
  obtain ⟨d, hd⟩ := hs.add hs
  refine ⟨d, fun M h env hI hS => ?_⟩
  have h1 := hr M h env hI hS
  have h2 : s M h + s M h ≤ _ := hd M h hI
  have h3 := hxs M h hI
  have hk := evalExpr_len_arr env (.var r) (xs M h) h1
  refine ⟨hk.1, ?_⟩
  rw [hk.2, show (evalExpr env (.var r)).2 = (env r).bitLen from rfl, h1]
  omega

end Evals

/-- The expression `e ^ c` for a fixed exponent `c`. -/
def powE (e : Expr) : ℕ → Expr
  | 0 => .const 1
  | c + 1 => .mul (powE e c) e

lemma Evals.pow {S : ℕ → ℕ → (ℕ → Val) → Prop} {e : Expr} {f : ℕ → ℕ → ℕ} (he : Evals I S e f) :
    ∀ c, Evals I S (powE e c) (fun M h => f M h ^ c)
  | 0 => (Evals.const 1).congr fun _ _ _ => (pow_zero _).symm
  | c + 1 => ((he.pow c).mul he).congr fun _ _ _ => (pow_succ _ _).symm

/-! ### Programs -/

/-- `P` takes every state satisfying `Pre` to one satisfying `Post`, with bit cost at most a fixed
power of `M h + 2`. -/
def PolyTime (I : ℕ → ℕ → Prop) (P : DetProg) (Pre Post : ℕ → ℕ → (ℕ → Val) → Prop) : Prop :=
  ∃ d, ∀ M h, I M h → DetSpec P (Pre M h) (fun _ env' => Post M h env') (fun _ => (M * h + 2) ^ d)

namespace PolyTime

variable {P P₁ P₂ : DetProg} {Pre Mid Post : ℕ → ℕ → (ℕ → Val) → Prop}
  {L : ℕ → ℕ → List (ℕ × Val)}

lemma seq (h₁ : PolyTime I P₁ Pre Mid) (h₂ : PolyTime I P₂ Mid Post) :
    PolyTime I (.seq P₁ P₂) Pre Post := by
  obtain ⟨d, hd⟩ := h₁
  obtain ⟨e, he⟩ := h₂
  refine ⟨d + e + 2, fun M h hI => ?_⟩
  refine detSpec_seq_chain (hd M h hI) (he M h hI) (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => ?_)
  have h1 : (M * h + 2) ^ d ≤ (M * h + 2) ^ (d + e) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (M * h + 2) ^ e ≤ (M * h + 2) ^ (d + e) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 1 ≤ (M * h + 2) ^ (d + e) := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ (M * h + 2) ^ 2 :=
    Nat.pow_le_pow_left (show 2 ≤ M * h + 2 by omega) 2
  have h5 : 4 * (M * h + 2) ^ (d + e) ≤ (M * h + 2) ^ (d + e + 2) := by
    rw [pow_add _ (d + e) 2, mul_comm]; exact Nat.mul_le_mul_left _ h4
  omega

lemma weaken {Pre' Post' : ℕ → ℕ → (ℕ → Val) → Prop} (hP : PolyTime I P Pre Post)
    (h1 : ∀ M h env, I M h → Pre' M h env → Pre M h env)
    (h2 : ∀ M h env, I M h → Post M h env → Post' M h env) : PolyTime I P Pre' Post' := by
  obtain ⟨d, hd⟩ := hP
  exact ⟨d, fun M h hI => detSpec_weaken (hd M h hI) (fun env => h1 M h env hI)
    (fun _ env' _ hp _ => h2 M h env' hI hp) (fun _ _ => le_rfl)⟩

/-- Assigning the value of an expression to a new register. -/
lemma assign {r : ℕ} {e : Expr} {f : ℕ → ℕ → ℕ} (he : Evals I (Regs L) e f)
    (hr : ∀ M h, ∀ p ∈ L M h, p.1 ≠ r) :
    PolyTime I (.assign r e) (Regs L) (Regs fun M h => (r, valOfNat (f M h)) :: L M h) := by
  obtain ⟨d, hd⟩ := he
  refine ⟨d, fun M h hI => detSpec_weaken (detSpec_assign r e (Regs L M h)) (fun _ h => h) ?_ ?_⟩
  · rintro env env' hS rfl -
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [envSet_self]; exact (hd M h env hI hS).1
    · rw [envSet_ne _ (hr M h p hp)]; exact hS p hp
  · intro env hS; exact (hd M h env hI hS).2

/-- Running a program with a known specification that leaves the listed registers unchanged. -/
lemma call {T : Finset ℕ} (hT : P.mods ⊆ T) (hL : ∀ M h, ∀ p ∈ L M h, p.1 ∉ T)
    {N : ℕ → ℕ → List (ℕ × Val)} {c : ℕ → ℕ → ℕ} (hc : PolyBound I c)
    (hP : ∀ M h, I M h → ∃ Pre' Post', DetSpec P Pre' Post' (fun _ => c M h) ∧
      (∀ env, Regs L M h env → Pre' env) ∧
      ∀ env env', Regs L M h env → Post' env env' → Regs N M h env') :
    PolyTime I P (Regs L) (Regs fun M h => N M h ++ L M h) := by
  obtain ⟨d, hd⟩ := hc
  refine ⟨d, fun M h hI => ?_⟩
  obtain ⟨Pre', Post', hs, h1, h2⟩ := hP M h hI
  refine detSpec_weaken hs h1 ?_ (fun _ _ => hd M h hI)
  intro env env' hS hp hfr p hp'
  rcases List.mem_append.1 hp' with h3 | h3
  · exact h2 env env' hS hp p h3
  · rw [hfr p.1 fun hm => hL M h p h3 (hT hm)]; exact hS p h3

/-- A conditional on a test with polynomial cost. -/
lemma ite {t f : DetProg} {cond : Expr} {c : ℕ → ℕ → Prop} [∀ M h, Decidable (c M h)]
    (hcond : Evals I Pre cond (fun M h => if c M h then 1 else 0))
    (ht : PolyTime (fun M h => I M h ∧ c M h) t Pre Post)
    (hf : PolyTime (fun M h => I M h ∧ ¬ c M h) f Pre Post) :
    PolyTime I (.ite cond t f) Pre Post := by
  obtain ⟨d, hd⟩ := hcond
  obtain ⟨a, ha⟩ := ht
  obtain ⟨b, hb⟩ := hf
  refine ⟨d + (a + b) + 1, fun M h hI => ?_⟩
  have hX : ∀ x, x ≤ d + (a + b) → (M * h + 2) ^ x ≤ (M * h + 2) ^ (d + (a + b)) := fun x hx =>
    Nat.pow_le_pow_right (by omega) hx
  have h2 : 2 * (M * h + 2) ^ (d + (a + b)) ≤ (M * h + 2) ^ (d + (a + b) + 1) := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hd1 := hX d (by omega)
  have ha1 := hX a (by omega)
  have hb1 := hX b (by omega)
  have hno : ∀ (Q : DetProg) (Pr : (ℕ → Val) → Prop) (B : ℕ), (∀ env, ¬ Pr env) →
      DetSpec Q Pr (fun _ env' => Post M h env') (fun _ => B) := fun Q Pr B hn env he =>
    absurd he (hn env)
  by_cases hc : c M h
  · refine detSpec_ite_const (Bt := (M * h + 2) ^ a) (Bf := 0)
      (detSpec_weaken (ha M h ⟨hI, hc⟩) (fun _ h => h.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
      (hno _ _ _ fun env he => ?_) (fun env he => ?_)
    · rw [(hd M h env hI he.1).1] at he
      simp [valOfNat, hc] at he
    · have := (hd M h env hI he).2
      simp only [Nat.zero_le, max_eq_left]; omega
  · refine detSpec_ite_const (Bt := 0) (Bf := (M * h + 2) ^ b)
      (hno _ _ _ fun env he => ?_)
      (detSpec_weaken (hb M h ⟨hI, hc⟩) (fun _ h => h.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
      (fun env he => ?_)
    · rw [(hd M h env hI he.1).1] at he
      simp [valOfNat, hc] at he
    · have := (hd M h env hI he).2
      simp only [Nat.zero_le, max_eq_right]; omega

/-- Writing the empty array. -/
lemma assignEmpty {r : ℕ}
    (hPost : ∀ M h env, I M h → Pre M h env → env r = .arr [] → Post M h env)
    (hind : ∀ M h env v, I M h → Pre M h env → Pre M h (envSet env r v)) :
    PolyTime I (.assign r .emptyArr) Pre Post := by
  refine ⟨0, fun M h hI => detSpec_weaken (detSpec_assign r .emptyArr (Pre M h)) (fun _ h => h) ?_ ?_⟩
  · rintro env env' hS rfl -
    exact hPost M h _ hI (hind M h env _ hI hS) (envSet_self _ _ _)
  · intro env _; simp [evalExpr]

end PolyTime

end Graded.Paper.InducedMatchings
