import GradedSynthesis.Endpoint.Statements
import GradedSynthesis.Prob.Hoeffding
import GradedSynthesis.Exec.Cnt
import Mathlib.Data.Fin.Tuple.Basic
import GradedSynthesis.Semantics.Enum

/-!
# Randomised computations with fair coins and charged bit operations

The model of computation of the Las Vegas compiler of Theorem 2.2.

* `Rnd α`: a finite tree whose internal nodes are **fair coin flips** (`coin`) or **charges** of
  bit operations (`tick c`), and whose leaves return a value (`ret`). Every run follows one path;
  its cost is the sum of the charges on that path. Bind (`>>=`) grafts trees, so programs are
  written with `do` notation. A loop is written with an explicit bound on its number of rounds.
* `ex r f`: the expectation of `f` of the output (each coin is fair); `ecost r`: the expected cost;
  `prob r p`: the probability that the output satisfies `p`; `Outs r a`: `a` is a possible output.
* `ecost_bind`: the expected cost of a sequential composition is the expected cost of the first
  part plus the expected cost of the second, averaged over the output of the first. No
  independence is needed.
* `retry draw acc m`: at most `m` independent draws, stopped at the first accepted one.
  `ecost_retry`: if a draw is rejected with probability at most `1/2`, the expected cost is at most
  twice the expected cost of one draw, whatever `m`; `prob_retry_none`: every draw is rejected with
  probability at most `2^{-m}`.
* `bitsR n`: `n` fair bits; `pairR`, `piR`: independent products; `HasLaw r μ`: the output of `r`
  has the finite law `μ` (`hasLaw_bitsR`, `hasLaw_pair`, `hasLaw_piR`); `bernR t j`: a coin with
  probability `j/2^t` of `true`, from `t` fair bits (`hasLaw_bernR`).
-/

open scoped BigOperators

namespace Graded

namespace Algo

/-- **A randomised computation** with fair coins and charged bit operations. -/
inductive Rnd (α : Type) : Type
  | ret : α → Rnd α
  | coin : (Bool → Rnd α) → Rnd α
  | tick : ℕ → Rnd α → Rnd α

namespace Rnd

variable {α β γ : Type}

/-- Sequential composition. -/
def bind : Rnd α → (α → Rnd β) → Rnd β
  | ret a, f => f a
  | coin k, f => coin fun b => bind (k b) f
  | tick c r, f => tick c (bind r f)

instance : Monad Rnd where
  pure := ret
  bind := bind

@[simp] lemma pure_eq (a : α) : (pure a : Rnd α) = ret a := rfl
@[simp] lemma bind_eq (x : Rnd α) (f : α → Rnd β) : x >>= f = bind x f := rfl

@[simp] lemma bind_ret (a : α) (f : α → Rnd β) : bind (ret a) f = f a := rfl

lemma bind_assoc : ∀ (x : Rnd α) (f : α → Rnd β) (g : β → Rnd γ),
    bind (bind x f) g = bind x fun a => bind (f a) g
  | ret _, _, _ => rfl
  | coin k, f, g => by
    simp only [bind]
    congr 1
    funext b
    exact bind_assoc (k b) f g
  | tick c r, f, g => by
    simp only [bind]
    rw [bind_assoc r f g]

/-- The expectation of `f` of the output. -/
noncomputable def ex : Rnd α → (α → ℝ) → ℝ
  | ret a, f => f a
  | coin k, f => (ex (k true) f + ex (k false) f) / 2
  | tick _ r, f => ex r f

/-- **The expected cost**: the expected sum of the charges along the path. -/
noncomputable def ecost : Rnd α → ℝ
  | ret _ => 0
  | coin k => (ecost (k true) + ecost (k false)) / 2
  | tick c r => c + ecost r

/-- `a` is a possible output. -/
def Outs : Rnd α → α → Prop
  | ret a, x => x = a
  | coin k, x => Outs (k true) x ∨ Outs (k false) x
  | tick _ r, x => Outs r x

/-- The probability that the output satisfies `p`. -/
noncomputable def prob (r : Rnd α) (p : α → Prop) : ℝ := by
  classical exact ex r fun a => if p a then 1 else 0

@[simp] lemma ex_ret (a : α) (f : α → ℝ) : ex (ret a) f = f a := rfl
@[simp] lemma ex_coin (k : Bool → Rnd α) (f : α → ℝ) :
    ex (coin k) f = (ex (k true) f + ex (k false) f) / 2 := rfl
@[simp] lemma ex_tick (c : ℕ) (r : Rnd α) (f : α → ℝ) : ex (tick c r) f = ex r f := rfl
@[simp] lemma ecost_ret (a : α) : ecost (ret a) = 0 := rfl
@[simp] lemma ecost_coin (k : Bool → Rnd α) :
    ecost (coin k) = (ecost (k true) + ecost (k false)) / 2 := rfl
@[simp] lemma ecost_tick (c : ℕ) (r : Rnd α) : ecost (tick c r) = c + ecost r := rfl
@[simp] lemma outs_ret (a x : α) : Outs (ret a) x ↔ x = a := Iff.rfl
@[simp] lemma outs_coin (k : Bool → Rnd α) (x : α) :
    Outs (coin k) x ↔ Outs (k true) x ∨ Outs (k false) x := Iff.rfl
@[simp] lemma outs_tick (c : ℕ) (r : Rnd α) (x : α) : Outs (tick c r) x ↔ Outs r x := Iff.rfl

/-! ### Expectations -/

lemma ex_bind : ∀ (x : Rnd α) (f : α → Rnd β) (g : β → ℝ),
    ex (bind x f) g = ex x fun a => ex (f a) g
  | ret _, _, _ => rfl
  | coin k, f, g => by
    simp only [bind, ex_coin]
    rw [ex_bind (k true) f g, ex_bind (k false) f g]
  | tick c r, f, g => by
    simp only [bind, ex_tick]
    exact ex_bind r f g

/-- **The expected cost of a sequential composition.** -/
lemma ecost_bind : ∀ (x : Rnd α) (f : α → Rnd β),
    ecost (bind x f) = ecost x + ex x fun a => ecost (f a)
  | ret _, _ => by simp [bind]
  | coin k, f => by
    simp only [bind, ecost_coin, ex_coin]
    rw [ecost_bind (k true) f, ecost_bind (k false) f]
    ring
  | tick c r, f => by
    simp only [bind, ecost_tick, ex_tick]
    rw [ecost_bind r f]
    ring

lemma outs_bind : ∀ (x : Rnd α) (f : α → Rnd β) (b : β),
    Outs (bind x f) b ↔ ∃ a, Outs x a ∧ Outs (f a) b
  | ret a, f, b => by simp [bind]
  | coin k, f, b => by
    simp only [bind, outs_coin]
    rw [outs_bind (k true) f b, outs_bind (k false) f b]
    constructor
    · rintro (⟨a, h1, h2⟩ | ⟨a, h1, h2⟩)
      · exact ⟨a, Or.inl h1, h2⟩
      · exact ⟨a, Or.inr h1, h2⟩
    · rintro ⟨a, h1 | h1, h2⟩
      · exact Or.inl ⟨a, h1, h2⟩
      · exact Or.inr ⟨a, h1, h2⟩
  | tick c r, f, b => by
    simp only [bind, outs_tick]
    exact outs_bind r f b

lemma ex_const : ∀ (x : Rnd α) (c : ℝ), ex x (fun _ => c) = c
  | ret _, _ => rfl
  | coin k, c => by simp only [ex_coin]; rw [ex_const (k true), ex_const (k false)]; ring
  | tick _ r, c => ex_const r c

lemma ex_add : ∀ (x : Rnd α) (f g : α → ℝ), ex x (fun a => f a + g a) = ex x f + ex x g
  | ret _, _, _ => rfl
  | coin k, f, g => by
    simp only [ex_coin]; rw [ex_add (k true), ex_add (k false)]; ring
  | tick _ r, f, g => ex_add r f g

lemma ex_mul_const : ∀ (x : Rnd α) (c : ℝ) (f : α → ℝ), ex x (fun a => c * f a) = c * ex x f
  | ret _, _, _ => rfl
  | coin k, c, f => by
    simp only [ex_coin]; rw [ex_mul_const (k true), ex_mul_const (k false)]; ring
  | tick _ r, c, f => ex_mul_const r c f

lemma ex_mono : ∀ (x : Rnd α) {f g : α → ℝ}, (∀ a, Outs x a → f a ≤ g a) → ex x f ≤ ex x g
  | ret a, f, g, h => h a rfl
  | coin k, f, g, h => by
    simp only [ex_coin]
    have h1 := ex_mono (k true) (fun a ha => h a (Or.inl ha))
    have h2 := ex_mono (k false) (fun a ha => h a (Or.inr ha))
    linarith
  | tick _ r, f, g, h => ex_mono r h

lemma ex_le_of_outs (x : Rnd α) {f : α → ℝ} {B : ℝ} (h : ∀ a, Outs x a → f a ≤ B) :
    ex x f ≤ B := by
  have := ex_mono x (g := fun _ => B) h
  rwa [ex_const] at this

lemma ex_nonneg (x : Rnd α) {f : α → ℝ} (h : ∀ a, Outs x a → 0 ≤ f a) : 0 ≤ ex x f := by
  have := ex_mono x (f := fun _ => (0 : ℝ)) h
  rwa [ex_const] at this

lemma ex_congr (x : Rnd α) {f g : α → ℝ} (h : ∀ a, Outs x a → f a = g a) : ex x f = ex x g :=
  le_antisymm (ex_mono x fun a ha => (h a ha).le) (ex_mono x fun a ha => (h a ha).ge)

lemma ecost_nonneg : ∀ x : Rnd α, 0 ≤ ecost x
  | ret _ => le_rfl
  | coin k => by
    simp only [ecost_coin]
    have := ecost_nonneg (k true)
    have := ecost_nonneg (k false)
    linarith
  | tick c r => by
    simp only [ecost_tick]
    have := ecost_nonneg r
    positivity

/-- Some output exists. -/
lemma exists_outs : ∀ x : Rnd α, ∃ a, Outs x a
  | ret a => ⟨a, rfl⟩
  | coin k => let ⟨a, h⟩ := exists_outs (k true); ⟨a, Or.inl h⟩
  | tick _ r => exists_outs r

/-! ### Probabilities -/

lemma prob_eq (x : Rnd α) (p : α → Prop) [DecidablePred p] :
    prob x p = ex x fun a => if p a then 1 else 0 := by
  unfold prob
  congr 1
  funext a
  split_ifs <;> rfl

lemma prob_nonneg (x : Rnd α) (p : α → Prop) : 0 ≤ prob x p := by
  classical
  rw [prob_eq]
  exact ex_nonneg x fun a _ => by split_ifs <;> norm_num

lemma prob_le_one (x : Rnd α) (p : α → Prop) : prob x p ≤ 1 := by
  classical
  rw [prob_eq]
  exact ex_le_of_outs x fun a _ => by split_ifs <;> norm_num

lemma prob_mono (x : Rnd α) {p q : α → Prop} (h : ∀ a, Outs x a → p a → q a) :
    prob x p ≤ prob x q := by
  classical
  rw [prob_eq, prob_eq]
  refine ex_mono x fun a ha => ?_
  by_cases hp : p a
  · rw [if_pos hp, if_pos (h a ha hp)]
  · rw [if_neg hp]; split_ifs <;> norm_num

lemma prob_or_le (x : Rnd α) (p q : α → Prop) :
    prob x (fun a => p a ∨ q a) ≤ prob x p + prob x q := by
  classical
  rw [prob_eq, prob_eq, prob_eq, ← ex_add]
  refine ex_mono x fun a _ => ?_
  by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq]

lemma prob_eq_zero_of (x : Rnd α) {p : α → Prop} (h : ∀ a, Outs x a → ¬ p a) : prob x p = 0 := by
  classical
  rw [prob_eq]
  rw [ex_congr x (g := fun _ => (0 : ℝ)) fun a ha => by rw [if_neg (h a ha)], ex_const]

lemma prob_bind (x : Rnd α) (f : α → Rnd β) (p : β → Prop) :
    prob (bind x f) p = ex x fun a => prob (f a) p := by
  classical
  simp only [prob_eq, ex_bind]

/-- Bound the probability of a composition through bounds on the second part. -/
lemma prob_bind_le (x : Rnd α) (f : α → Rnd β) (p : β → Prop) (q : α → Prop) {e₁ e₂ : ℝ}
    (he₂ : 0 ≤ e₂) (h1 : prob x q ≤ e₁) (h2 : ∀ a, Outs x a → ¬ q a → prob (f a) p ≤ e₂) :
    prob (bind x f) p ≤ e₁ + e₂ := by
  classical
  rw [prob_bind]
  calc ex x (fun a => prob (f a) p)
      ≤ ex x (fun a => (if q a then 1 else 0) + e₂) := by
        refine ex_mono x fun a ha => ?_
        by_cases hq : q a
        · rw [if_pos hq]; linarith [prob_le_one (f a) p]
        · rw [if_neg hq, zero_add]; exact h2 a ha hq
    _ = prob x q + e₂ := by rw [ex_add, ex_const, prob_eq]
    _ ≤ e₁ + e₂ := by linarith

/-! ### Charged deterministic computations -/

/-- A counted deterministic computation run inside a randomised one. -/
def ofCnt (c : Exec.Cnt α) : Rnd α := tick c.cost (ret c.val)

@[simp] lemma ex_ofCnt (c : Exec.Cnt α) (f : α → ℝ) : ex (ofCnt c) f = f c.val := rfl
@[simp] lemma ecost_ofCnt (c : Exec.Cnt α) : ecost (ofCnt c) = c.cost := by simp [ofCnt]
@[simp] lemma outs_ofCnt (c : Exec.Cnt α) (a : α) : Outs (ofCnt c) a ↔ a = c.val := Iff.rfl

/-! ### Retries -/

/-- **At most `m` independent draws, stopped at the first accepted one.** -/
def retry (draw : Rnd β) (acc : β → Bool) : ℕ → Rnd (Option β)
  | 0 => ret none
  | m + 1 => bind draw fun b => if acc b then ret (some b) else retry draw acc m

lemma outs_retry_some (draw : Rnd β) (acc : β → Bool) :
    ∀ (m : ℕ) (b : β), Outs (retry draw acc m) (some b) → Outs draw b ∧ acc b = true
  | 0, b, h => by simp [retry] at h
  | m + 1, b, h => by
    simp only [retry] at h
    rw [outs_bind] at h
    obtain ⟨a, ha, h2⟩ := h
    by_cases hacc : acc a = true
    · rw [if_pos hacc, outs_ret] at h2
      cases h2
      exact ⟨ha, hacc⟩
    · rw [if_neg hacc] at h2
      exact outs_retry_some draw acc m b h2

/-- **Every one of `m` draws is rejected with probability at most `2^{-m}`.** -/
theorem prob_retry_none (draw : Rnd β) (acc : β → Bool)
    (hacc : prob draw (fun b => acc b = false) ≤ 1 / 2) :
    ∀ m : ℕ, prob (retry draw acc m) (fun o => o = none) ≤ (1 / 2) ^ m
  | 0 => by rw [pow_zero]; exact prob_le_one _ _
  | m + 1 => by
    classical
    have ih := prob_retry_none draw acc hacc m
    simp only [retry]
    rw [prob_bind]
    calc ex draw (fun b => prob (if acc b then ret (some b) else retry draw acc m) (· = none))
        ≤ ex draw (fun b => (if acc b = false then 1 else 0) * (1 / 2) ^ m) := by
          refine ex_mono draw fun b _ => ?_
          by_cases h : acc b = true
          · rw [if_pos h]
            have : acc b ≠ false := by rw [h]; decide
            rw [if_neg this, zero_mul]
            rw [prob_eq]
            simp
          · rw [if_neg h]
            have : acc b = false := by simpa using h
            rw [if_pos this, one_mul]
            exact ih
      _ = (1 / 2) ^ m * prob draw (fun b => acc b = false) := by
          rw [prob_eq, ← ex_mul_const]
          congr 1
          funext b
          ring
      _ ≤ (1 / 2) ^ m * (1 / 2) := by gcongr
      _ = (1 / 2) ^ (m + 1) := by ring

/-- **The expected cost of the retries is at most twice that of one draw.** -/
theorem ecost_retry (draw : Rnd β) (acc : β → Bool)
    (hacc : prob draw (fun b => acc b = false) ≤ 1 / 2) :
    ∀ m : ℕ, ecost (retry draw acc m) ≤ 2 * ecost draw
  | 0 => by simp only [retry, ecost_ret]; have := ecost_nonneg draw; linarith
  | m + 1 => by
    classical
    have ih := ecost_retry draw acc hacc m
    have h0 := ecost_nonneg draw
    simp only [retry]
    rw [ecost_bind]
    have h1 : ex draw (fun b => ecost (if acc b then ret (some b) else retry draw acc m)) ≤
        ex draw (fun b => (if acc b = false then 1 else 0) * (2 * ecost draw)) := by
      refine ex_mono draw fun b _ => ?_
      by_cases h : acc b = true
      · rw [if_pos h]
        have : acc b ≠ false := by rw [h]; decide
        rw [if_neg this, zero_mul, ecost_ret]
      · rw [if_neg h]
        have : acc b = false := by simpa using h
        rw [if_pos this, one_mul]
        exact ih
    have h2 : ex draw (fun b => (if acc b = false then 1 else 0) * (2 * ecost draw)) =
        2 * ecost draw * prob draw (fun b => acc b = false) := by
      rw [prob_eq, ← ex_mul_const]
      congr 1
      funext b
      ring
    rw [h2] at h1
    have h3 : 2 * ecost draw * prob draw (fun b => acc b = false) ≤ 2 * ecost draw * (1 / 2) :=
      mul_le_mul_of_nonneg_left hacc (by linarith)
    linarith

/-! ### Laws -/

/-- **The output of `r` has the finite law `μ`.** -/
def HasLaw [Fintype α] (r : Rnd α) (μ : FinLaw α) : Prop := ∀ f, ex r f = μ.E f

lemma HasLaw.prob [Fintype α] {r : Rnd α} {μ : FinLaw α} (h : HasLaw r μ) (p : α → Prop) :
    prob r p = μ.P {a | p a} := by
  classical
  rw [prob_eq, h, FinLaw.P_eq_E]
  rfl

/-- `n` fair bits. -/
def bitsR : (n : ℕ) → Rnd (Bits (Fin n))
  | 0 => ret fun i => i.elim0
  | n + 1 => coin fun b => tick 1 (bind (bitsR n) fun x => ret (Fin.cons b x))

lemma sum_bits_succ (n : ℕ) (f : Bits (Fin (n + 1)) → ℝ) :
    ∑ x, f x = ∑ b : Bool, ∑ y : Bits (Fin n), f (Fin.cons b y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => Bool).symm _ _
    (fun x => by simp [Fin.consEquiv])).trans rfl

/-- **`n` fair bits have the uniform law `bitsLaw n`.** -/
theorem hasLaw_bitsR : ∀ n : ℕ, HasLaw (bitsR n) (bitsLaw n)
  | 0 => fun f => by
    simp only [bitsR, ex_ret, FinLaw.E, bitsLaw, pow_zero, div_one, one_mul]
    rw [Fintype.sum_unique]
    congr 1
  | n + 1 => fun f => by
    simp only [bitsR, ex_coin, ex_tick, ex_bind, ex_ret]
    rw [hasLaw_bitsR n, hasLaw_bitsR n]
    simp only [FinLaw.E, bitsLaw]
    rw [sum_bits_succ n (fun x => 1 / 2 ^ (n + 1) * f x), Fintype.sum_bool,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, pow_succ]
    field_simp

/-- Two independent draws. -/
def pairR (r₁ : Rnd α) (r₂ : Rnd β) : Rnd (α × β) :=
  bind r₁ fun a => bind r₂ fun b => ret (a, b)

theorem hasLaw_pair [Fintype α] [Fintype β] {r₁ : Rnd α} {r₂ : Rnd β} {μ₁ : FinLaw α}
    {μ₂ : FinLaw β} (h₁ : HasLaw r₁ μ₁) (h₂ : HasLaw r₂ μ₂) : HasLaw (pairR r₁ r₂) (μ₁.prod μ₂) := by
  intro f
  have h₂' : ∀ g, ex r₂ g = μ₂.E g := h₂
  simp only [pairR, ex_bind, ex_ret]
  rw [h₁]
  simp only [h₂']
  simp only [FinLaw.E, FinLaw.prod, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma ecost_pair (r₁ : Rnd α) (r₂ : Rnd β) : ecost (pairR r₁ r₂) = ecost r₁ + ecost r₂ := by
  simp only [pairR, ecost_bind, ecost_ret, ex_const, add_zero]

/-- Independent draws indexed by `Fin n`. -/
def piFin : (n : ℕ) → (Fin n → Rnd β) → Rnd (Fin n → β)
  | 0, _ => ret fun i => i.elim0
  | n + 1, rs => bind (rs 0) fun b => bind (piFin n fun i => rs i.succ) fun x => ret (Fin.cons b x)

lemma sum_fin_succ_fun {β : Type} [Fintype β] (n : ℕ) (f : (Fin (n + 1) → β) → ℝ) :
    ∑ x, f x = ∑ b : β, ∑ y : Fin n → β, f (Fin.cons b y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => β).symm _ _
    (fun x => by simp [Fin.consEquiv])).trans rfl

theorem hasLaw_piFin [Fintype β] :
    ∀ (n : ℕ) (rs : Fin n → Rnd β) (μ : Fin n → FinLaw β), (∀ i, HasLaw (rs i) (μ i)) →
      HasLaw (piFin n rs) (FinLaw.pi μ)
  | 0, rs, μ, _ => fun f => by
    simp only [piFin, ex_ret, FinLaw.E, FinLaw.pi, Finset.univ_eq_empty, Finset.prod_empty,
      one_mul]
    rw [Fintype.sum_unique]
    congr 1
  | n + 1, rs, μ, h => fun f => by
    have ih := hasLaw_piFin n (fun i => rs i.succ) (fun i => μ i.succ) (fun i => h i.succ)
    have ih' : ∀ g, ex (piFin n fun i => rs i.succ) g = (FinLaw.pi fun i => μ i.succ).E g := ih
    have h0 : ∀ g, ex (rs 0) g = (μ 0).E g := h 0
    simp only [piFin, ex_bind, ex_ret]
    rw [h0]
    simp only [ih']
    simp only [FinLaw.E, FinLaw.pi]
    rw [sum_fin_succ_fun n]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

lemma ecost_piFin :
    ∀ (n : ℕ) (rs : Fin n → Rnd β), ecost (piFin n rs) = ∑ i, ecost (rs i)
  | 0, rs => by simp [piFin]
  | n + 1, rs => by
    simp only [piFin, ecost_bind, ecost_ret, ex_const, add_zero]
    rw [ecost_piFin n (fun i => rs i.succ), Fin.sum_univ_succ]

/-- **Independent draws indexed by a finite type**, through its enumeration. -/
def piR {ι : Type} [Fintype ι] [Rk ι] (rs : ι → Rnd β) : Rnd (ι → β) :=
  bind (piFin (Fintype.card ι) fun k =>
      rs ((Rk.eqvOfCard (α := ι) Rk.card_eq_fintypeCard).symm k))
    fun x => ret fun j => x (Rk.eqvOfCard (α := ι) Rk.card_eq_fintypeCard j)

theorem hasLaw_piR {ι : Type} [Fintype ι] [DecidableEq ι] [Rk ι] [Fintype β] (rs : ι → Rnd β)
    (μ : ι → FinLaw β) (h : ∀ i, HasLaw (rs i) (μ i)) : HasLaw (piR rs) (FinLaw.pi μ) := by
  classical
  intro f
  set e := Rk.eqvOfCard (α := ι) Rk.card_eq_fintypeCard
  have hpi := hasLaw_piFin (Fintype.card ι) (fun k => rs (e.symm k)) (fun k => μ (e.symm k))
    (fun k => h _)
  have hpi' : ∀ g, ex (piFin (Fintype.card ι) fun k => rs (e.symm k)) g =
      (FinLaw.pi fun k => μ (e.symm k)).E g := hpi
  unfold piR
  rw [ex_bind]
  simp only [ex_ret]
  rw [hpi']
  simp only [FinLaw.E, FinLaw.pi]
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl β)).symm _ _ fun x => ?_
  have hprod : ∏ k : Fin (Fintype.card ι), (μ (e.symm k)).w (x k) =
      ∏ j : ι, (μ j).w (x (e j)) := by
    rw [← e.symm.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp
  rw [hprod]
  congr 1

lemma ecost_piR_le {ι : Type} [Fintype ι] [Rk ι] (rs : ι → Rnd β) {B : ℝ} (hB : ∀ i, ecost (rs i) ≤ B) :
    ecost (piR rs) ≤ Fintype.card ι * B := by
  unfold piR
  rw [ecost_bind, ecost_piFin]
  simp only [ecost_ret, ex_const, add_zero]
  calc ∑ k, ecost (rs ((Rk.eqvOfCard (α := ι) Rk.card_eq_fintypeCard).symm k)) ≤
        ∑ _k : Fin (Fintype.card ι), B :=
        Finset.sum_le_sum fun k _ => hB _
    _ = Fintype.card ι * B := by simp

lemma ecost_piR {ι : Type} [Fintype ι] [Rk ι] (rs : ι → Rnd β) :
    ecost (piR rs) = ∑ i, ecost (rs i) := by
  unfold piR
  rw [ecost_bind, ecost_piFin]
  simp only [ecost_ret, ex_const, add_zero]
  exact Fintype.sum_equiv (Rk.eqvOfCard (α := ι) Rk.card_eq_fintypeCard).symm _ _ fun k => rfl

/-- Bit strings read as numbers below `2^t`. -/
def bitsEquiv (t : ℕ) : Bits (Fin t) ≃ Fin (2 ^ t) :=
  (Equiv.arrowCongr (Equiv.refl (Fin t)) finTwoEquiv.symm).trans finFunctionFinEquiv

lemma card_bitsEquiv_lt (t j : ℕ) (hj : j ≤ 2 ^ t) :
    (Finset.univ.filter fun x : Bits (Fin t) => ((bitsEquiv t x : ℕ) < j)).card = j := by
  classical
  rw [Finset.card_equiv (bitsEquiv t) (t := Finset.univ.filter fun k : Fin (2 ^ t) => (k : ℕ) < j)
    (fun x => by simp)]
  rw [Fin.card_filter_val_lt, min_eq_right hj]

/-- A coin with probability `j/2^t` of `true`, from `t` fair bits (`j ≤ 2^t`). -/
def bernR (t j : ℕ) : Rnd Bool :=
  bind (bitsR t) fun x => ret (decide ((bitsEquiv t x : ℕ) < j))

/-- **The dyadic coin has the law `bern (j/2^t)`.** -/
theorem hasLaw_bernR (t j : ℕ) (hj : j ≤ 2 ^ t) :
    HasLaw (bernR t j) (bern ((j : ℝ) / 2 ^ t)) := by
  classical
  intro f
  have h0 : (0 : ℝ) ≤ (j : ℝ) / 2 ^ t := by positivity
  have h1 : (j : ℝ) / 2 ^ t ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hj
  rw [bern_E h0 h1]
  simp only [bernR, ex_bind, ex_ret]
  rw [hasLaw_bitsR t]
  simp only [FinLaw.E, bitsLaw]
  have hsplit : ∑ x : Bits (Fin t), 1 / (2 : ℝ) ^ t * f (decide ((bitsEquiv t x : ℕ) < j)) =
      1 / (2 : ℝ) ^ t *
        (∑ x : Bits (Fin t), if (bitsEquiv t x : ℕ) < j then f true else f false) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : (bitsEquiv t x : ℕ) < j <;> simp [hx]
  rw [hsplit, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_bitsEquiv_lt t j hj]
  have hc : (Finset.univ.filter fun x : Bits (Fin t) => ¬ (bitsEquiv t x : ℕ) < j).card =
      2 ^ t - j := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Bits (Fin t)))) (fun x => (bitsEquiv t x : ℕ) < j)
    rw [card_bitsEquiv_lt t j hj, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at this
    omega
  rw [hc]
  have hc' : ((2 ^ t - j : ℕ) : ℝ) = 2 ^ t - j := by
    rw [Nat.cast_sub hj]; push_cast; ring
  rw [hc']
  field_simp
  ring

lemma ecost_bitsR : ∀ n : ℕ, ecost (bitsR n) = n
  | 0 => by simp [bitsR]
  | n + 1 => by
    simp only [bitsR, ecost_coin, ecost_tick, ecost_bind, ecost_ret]
    rw [ex_const, ecost_bitsR n]
    push_cast
    ring

lemma ecost_bernR (t j : ℕ) : ecost (bernR t j) = t := by
  simp only [bernR, ecost_bind, ecost_ret, ecost_bitsR]
  rw [ex_const, add_zero]

end Rnd

end Algo

end Graded
