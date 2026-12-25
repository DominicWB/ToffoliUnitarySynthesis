import GradedSynthesis.Prob.FinLaw
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Random readers, lazy sampling and expected queries

The generalisation of `Exec/Lazy.lean` needed for the root attempt of the compiler: readers that
also draw random coins, answers whose type depends on the key, and a cost charged per query
actually made.

* `RT K V α`: **a random reader** — return, ask a key `k` and continue with an answer in `V k`,
  or draw from a finite law and continue; `bind`.
* `evalE t θ G`: **the eager semantics** with a table `θ : ∀ k, V k`, in continuation form: the
  expectation of `G a n` over the coins, `a` the result and `n` the number of asks on the path.
* `lazyE ν t c G`: **the lazy semantics** from the cache `c`: a cached key is answered from the
  cache, a new key `k` is drawn from `ν k` and recorded; `G a c' n` sees the result, the final
  cache and the number of asks.
* `AsksIn s t`, `keys t` (all keys on all branches, a finite set), `asksIn_keys`.
* **`lazy_eq_eager`**: for every reader asking only keys of a finite set `K₀`, every cache and
  every `G` of the result and the number of asks, the lazy expectation equals the expectation
  under independent draws at the keys of `K₀` (`FinLaw.pi`), completed by the cache and by an
  arbitrary default elsewhere. Nothing is claimed or needed at keys that are not read.
* Support predicates: `LAll` (every lazy outcome of positive weight), `EAll` (every eager outcome
  of positive weight); `eall_of_evalE` (from a vanishing expectation); **`lall_of_eall`**: every
  lazy outcome with final cache `c'` is an outcome of the eager semantics for **every** table
  extending `c'` — the consistency of what a lazy run returns with what it has read.
  `lall_cache` (the cache only holds answers of positive weight), `lazyE_congr`.
* **`lazyCost_le_queries`**: the expected cost of the lazy sampler (a lookup per ask; for a new
  key the draw and an insertion) is at most `(2 (L + 1) + B)` times **the expected number of
  queries actually made**, for keys of encoding length at most `L` and expected draw costs at
  most `B` on the keys that are asked.
-/

open Finset

namespace Graded

namespace FinLaw

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

/-- Fubini for finite laws. -/
lemma E_comm (μ : FinLaw Ω) (ν : FinLaw Ω') (F : Ω → Ω' → ℝ) :
    μ.E (fun a => ν.E (fun b => F a b)) = ν.E (fun b => μ.E (fun a => F a b)) := by
  unfold E
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- A nonnegative variable of zero expectation vanishes on the support. -/
lemma eq_zero_of_E_eq_zero (μ : FinLaw Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (h : μ.E f = 0)
    {ω : Ω} (hω : μ.w ω ≠ 0) : f ω = 0 := by
  unfold E at h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (μ.nonneg i) (hf i))).1 h ω (Finset.mem_univ ω)
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 hω
  · exact h3

/-- Expectations agree if the variables agree on the support. -/
lemma E_congr_supp (μ : FinLaw Ω) {f g : Ω → ℝ} (h : ∀ ω, μ.w ω ≠ 0 → f ω = g ω) :
    μ.E f = μ.E g := by
  unfold E
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : μ.w ω = 0
  · rw [hω, zero_mul, zero_mul]
  · rw [h ω hω]

lemma prod_w_update {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ : ∀ i, FinLaw (A i)) (k : ι) (T : ∀ i, A i) (a : A k) :
    ∏ i, (μ i).w (Function.update T k a i) =
      (μ k).w a * ∏ i ∈ Finset.univ.erase k, (μ i).w (T i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- **Resampling one coordinate of a product law does not change it**, for dependent
coordinates. -/
theorem E_pi_update' {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ : ∀ i, FinLaw (A i)) (k : ι) (F : (∀ i, A i) → ℝ) :
    (pi μ).E F = (μ k).E (fun v => (pi μ).E (fun T => F (Function.update T k v))) := by
  classical
  let e : A k × (∀ i, A i) ≃ (∀ i, A i) × A k :=
    { toFun := fun p => (Function.update p.2 k p.1, p.2 k)
      invFun := fun q => (q.1 k, Function.update q.1 k q.2)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have hW : ∀ T : ∀ i, A i, (pi μ).w T = ∏ i, (μ i).w (T i) := fun _ => rfl
  unfold E
  simp only [hW]
  -- the right side as a sum over pairs, relabelled by `e`
  have h1 : ∑ v, (μ k).w v * ∑ T, (∏ i, (μ i).w (T i)) * F (Function.update T k v) =
      ∑ p : A k × (∀ i, A i), (μ k).w p.1 * ((∏ i, (μ i).w (p.2 i)) *
        F (Function.update p.2 k p.1)) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
  have h2 : ∑ p : A k × (∀ i, A i), (μ k).w p.1 * ((∏ i, (μ i).w (p.2 i)) *
        F (Function.update p.2 k p.1)) =
      ∑ q : (∀ i, A i) × A k, (μ k).w q.2 * ((∏ i, (μ i).w (q.1 i)) * F q.1) := by
    refine Fintype.sum_equiv e _ _ fun p => ?_
    show (μ k).w p.1 * ((∏ i, (μ i).w (p.2 i)) * F (Function.update p.2 k p.1)) =
      (μ k).w (p.2 k) * ((∏ i, (μ i).w (Function.update p.2 k p.1 i)) *
        F (Function.update p.2 k p.1))
    rw [prod_w_update μ k p.2 p.1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    ring
  rw [h1, h2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun T _ => ?_
  dsimp only
  rw [← Finset.sum_mul, (μ k).sum_one, one_mul]

/-- **A product over `Fin (n + 1)` is the first coordinate and the product of the others.** -/
theorem E_pi_succ {Ω : Type*} [Fintype Ω] {n : ℕ} (μ : Fin (n + 1) → FinLaw Ω)
    (F : (Fin (n + 1) → Ω) → ℝ) :
    (pi μ).E F = (μ 0).E (fun a => (pi (fun i : Fin n => μ i.succ)).E (fun r => F (Fin.cons a r))) := by
  classical
  let e : Ω × (Fin n → Ω) ≃ (Fin (n + 1) → Ω) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun τ => (τ 0, Fin.tail τ)
      left_inv := fun p => by simp
      right_inv := fun τ => by simp }
  unfold E pi
  simp only
  rw [← Fintype.sum_equiv e (fun p => (∏ i, (μ i).w (e p i)) * F (e p)) _ (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  show (∏ i, (μ i).w ((Fin.cons a r : Fin (n + 1) → Ω) i)) * F (Fin.cons a r) =
    (μ 0).w a * ((∏ i : Fin n, (μ i.succ).w (r i)) * F (Fin.cons a r))
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- **Relabelling the index of a product.** -/
theorem E_pi_equiv {Ω : Type*} [Fintype Ω] {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (μ : ι → FinLaw Ω) (F : (ι → Ω) → ℝ) :
    (pi μ).E F = (pi (fun j => μ (e.symm j))).E (fun r => F (fun i => r (e i))) := by
  classical
  let E' : (ι' → Ω) ≃ (ι → Ω) :=
    { toFun := fun r i => r (e i)
      invFun := fun τ j => τ (e.symm j)
      left_inv := fun r => by funext j; simp
      right_inv := fun τ => by funext i; simp }
  unfold E pi
  simp only
  rw [← Fintype.sum_equiv E' (fun r => (∏ i, (μ i).w (E' r i)) * F (E' r)) _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  exact Fintype.prod_equiv e _ _ (fun i => by simp [E'])

/-- The point mass on the unit. -/
lemma E_dirac_unit' (f : Unit → ℝ) : (dirac ()).E f = f () := by
  unfold E dirac
  simp

end FinLaw

namespace Exec

/-- **A random reader** of a table with keys `K` and answers `V k`. -/
inductive RT (K : Type) (V : K → Type) (α : Type) : Type 1 where
  | ret (a : α)
  | ask (k : K) (f : V k → RT K V α)
  | rand {Ω : Type} [Fintype Ω] (μ : FinLaw Ω) (f : Ω → RT K V α)

namespace RT

variable {K : Type} {V : K → Type} {α β : Type}

/-- Sequencing of readers. -/
def bind : RT K V α → (α → RT K V β) → RT K V β
  | ret a, g => g a
  | ask k f, g => ask k fun v => bind (f v) g
  | rand μ f, g => rand μ fun ω => bind (f ω) g

/-! ### The eager semantics -/

/-- **The eager semantics** with a table `θ`: the expectation over the coins of `G a n`, `a` the
result and `n` the number of asks on the path. -/
noncomputable def evalE : RT K V α → (∀ k, V k) → (α → ℕ → ℝ) → ℝ
  | ret a, _, G => G a 0
  | ask k f, θ, G => evalE (f (θ k)) θ fun a n => G a (n + 1)
  | rand μ f, θ, G => μ.E fun ω => evalE (f ω) θ G

@[simp] lemma evalE_ret (a : α) (θ : ∀ k, V k) (G : α → ℕ → ℝ) :
    evalE (ret a : RT K V α) θ G = G a 0 := rfl

@[simp] lemma evalE_ask (k : K) (f : V k → RT K V α) (θ : ∀ k, V k) (G : α → ℕ → ℝ) :
    evalE (ask k f) θ G = evalE (f (θ k)) θ fun a n => G a (n + 1) := rfl

@[simp] lemma evalE_rand {Ω : Type} [Fintype Ω] (μ : FinLaw Ω) (f : Ω → RT K V α)
    (θ : ∀ k, V k) (G : α → ℕ → ℝ) :
    evalE (rand μ f) θ G = μ.E fun ω => evalE (f ω) θ G := rfl

theorem evalE_bind : ∀ (t : RT K V α) (g : α → RT K V β) (θ : ∀ k, V k) (G : β → ℕ → ℝ),
    evalE (t.bind g) θ G = evalE t θ fun a n => evalE (g a) θ fun b m => G b (n + m)
  | ret a, g, θ, G => by simp [bind]
  | ask k f, g, θ, G => by
    simp only [bind, evalE_ask]
    rw [evalE_bind (f (θ k)) g θ]
    congr 1; funext a n; congr 1; funext b m; congr 1; omega
  | rand μ f, g, θ, G => by
    simp only [bind, evalE_rand]
    congr 1; funext ω; exact evalE_bind (f ω) g θ G

theorem evalE_add : ∀ (t : RT K V α) (θ : ∀ k, V k) (G₁ G₂ : α → ℕ → ℝ),
    evalE t θ (fun a n => G₁ a n + G₂ a n) = evalE t θ G₁ + evalE t θ G₂
  | ret a, θ, G₁, G₂ => rfl
  | ask k f, θ, G₁, G₂ => evalE_add (f (θ k)) θ _ _
  | rand μ f, θ, G₁, G₂ => by
    simp only [evalE_rand]
    rw [← FinLaw.E_add']
    congr 1; funext ω; exact evalE_add (f ω) θ G₁ G₂

theorem evalE_const_mul : ∀ (t : RT K V α) (θ : ∀ k, V k) (c : ℝ) (G : α → ℕ → ℝ),
    evalE t θ (fun a n => c * G a n) = c * evalE t θ G
  | ret a, θ, c, G => rfl
  | ask k f, θ, c, G => evalE_const_mul (f (θ k)) θ c _
  | rand μ f, θ, c, G => by
    simp only [evalE_rand]
    rw [← FinLaw.E_const_mul]
    congr 1; funext ω; exact evalE_const_mul (f ω) θ c G

theorem evalE_const : ∀ (t : RT K V α) (θ : ∀ k, V k) (c : ℝ), evalE t θ (fun _ _ => c) = c
  | ret a, θ, c => rfl
  | ask k f, θ, c => evalE_const (f (θ k)) θ c
  | rand μ f, θ, c => by
    simp only [evalE_rand]
    rw [show (fun ω => evalE (f ω) θ fun _ _ => c) = fun _ => c from
      funext fun ω => evalE_const (f ω) θ c]
    exact FinLaw.E_const _ _

theorem evalE_mono : ∀ (t : RT K V α) (θ : ∀ k, V k) {G₁ G₂ : α → ℕ → ℝ},
    (∀ a n, G₁ a n ≤ G₂ a n) → evalE t θ G₁ ≤ evalE t θ G₂
  | ret a, _, _, _, h => h a 0
  | ask k f, θ, _, _, h => evalE_mono (f (θ k)) θ fun a n => h a (n + 1)
  | rand _ f, θ, _, _, h => FinLaw.E_mono _ fun ω _ => evalE_mono (f ω) θ h

theorem evalE_nonneg (t : RT K V α) (θ : ∀ k, V k) {G : α → ℕ → ℝ} (h : ∀ a n, 0 ≤ G a n) :
    0 ≤ evalE t θ G := by
  have := evalE_mono t θ (G₁ := fun _ _ => 0) h
  rwa [evalE_const] at this

/-- **The sequential product of `n` readers.** -/
def piFin : (n : ℕ) → (Fin n → RT K V β) → RT K V (Fin n → β)
  | 0, _ => ret Fin.elim0
  | n + 1, f => (f 0).bind fun b => (piFin n fun i => f i.succ).bind fun r => ret (Fin.cons b r)

/-- **The sequential product of readers with independent laws** has the product law; the numbers
of asks add up. -/
theorem evalE_piFin {Ω : Type} [Fintype Ω] (θ : ∀ k, V k) :
    ∀ (n : ℕ) (f : Fin n → RT K V β) (μ : Fin n → FinLaw Ω) (φ : Fin n → Ω → β)
      (cnt : Fin n → Ω → ℕ),
      (∀ i (H : β → ℕ → ℝ), evalE (f i) θ H = (μ i).E (fun x => H (φ i x) (cnt i x))) →
      ∀ G : (Fin n → β) → ℕ → ℝ, evalE (piFin n f) θ G =
        (FinLaw.pi μ).E (fun τ => G (fun i => φ i (τ i)) (∑ i, cnt i (τ i)))
  | 0, f, μ, φ, cnt, _, G => by
    classical
    simp only [piFin, evalE_ret]
    have h1 : ∀ τ : Fin 0 → Ω, G (fun i => φ i (τ i)) (∑ i, cnt i (τ i)) = G Fin.elim0 0 := by
      intro τ
      have e : (fun i => φ i (τ i)) = Fin.elim0 := funext fun i => i.elim0
      rw [e]
      simp
    rw [show (fun τ : Fin 0 → Ω => G (fun i => φ i (τ i)) (∑ i, cnt i (τ i))) =
      fun _ => G Fin.elim0 0 from funext h1, FinLaw.E_const]
  | n + 1, f, μ, φ, cnt, hf, G => by
    simp only [piFin, evalE_bind, evalE_ret]
    rw [hf 0, FinLaw.E_pi_succ]
    refine congrArg _ (funext fun x => ?_)
    rw [evalE_piFin θ n (fun i => f i.succ) (fun i => μ i.succ) (fun i => φ i.succ)
      (fun i => cnt i.succ) (fun i H => hf i.succ H)]
    refine congrArg _ (funext fun r => ?_)
    congr 1
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    · rw [Fin.sum_univ_succ]
      simp

/-! ### Keys -/

/-- **The reader asks only keys of `s`**, on every branch. -/
def AsksIn (s : Set K) : RT K V α → Prop
  | ret _ => True
  | ask k f => k ∈ s ∧ ∀ v, AsksIn s (f v)
  | rand _ f => ∀ ω, AsksIn s (f ω)

lemma AsksIn.mono {s s' : Set K} (hs : s ⊆ s') : ∀ {t : RT K V α}, AsksIn s t → AsksIn s' t
  | ret _, _ => trivial
  | ask _ f, h => ⟨hs h.1, fun v => AsksIn.mono hs (t := f v) (h.2 v)⟩
  | rand _ f, h => fun ω => AsksIn.mono hs (t := f ω) (h ω)

lemma asksIn_bind {s : Set K} {g : α → RT K V β} (hg : ∀ a, AsksIn s (g a)) :
    ∀ {t : RT K V α}, AsksIn s t → AsksIn s (t.bind g)
  | ret a, _ => hg a
  | ask _ f, h => ⟨h.1, fun v => asksIn_bind hg (t := f v) (h.2 v)⟩
  | rand _ f, h => fun ω => asksIn_bind hg (t := f ω) (h ω)

lemma asksIn_univ : ∀ t : RT K V α, AsksIn Set.univ t
  | ret _ => trivial
  | ask _ f => ⟨Set.mem_univ _, fun v => asksIn_univ (f v)⟩
  | rand _ f => fun ω => asksIn_univ (f ω)

variable [DecidableEq K] [∀ k, Fintype (V k)]

/-- **All keys asked on all branches** (finitely many: the answers and coins are finite). -/
noncomputable def keys : RT K V α → Finset K
  | ret _ => ∅
  | ask k f => insert k (Finset.univ.biUnion fun v => keys (f v))
  | rand _ f => Finset.univ.biUnion fun ω => keys (f ω)

theorem asksIn_keys : ∀ t : RT K V α, AsksIn (↑(keys t) : Set K) t
  | ret _ => trivial
  | ask k f => by
    refine ⟨Finset.mem_coe.2 (Finset.mem_insert_self _ _), fun v => ?_⟩
    refine AsksIn.mono ?_ (asksIn_keys (f v))
    intro x hx
    exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
      ⟨v, Finset.mem_univ _, Finset.mem_coe.1 hx⟩))
  | rand _ f => fun ω => by
    refine AsksIn.mono ?_ (asksIn_keys (f ω))
    intro x hx
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨ω, Finset.mem_univ _, Finset.mem_coe.1 hx⟩)

/-! ### The lazy semantics -/

/-- A cache: the answers recorded so far. -/
abbrev Cache (K : Type) (V : K → Type) := ∀ k, Option (V k)

/-- **The lazy semantics** from the cache `c`: a cached key is answered from the cache, a new key
`k` is drawn from `ν k` and recorded; `G a c' n` sees the result, the final cache and the number
of asks. -/
noncomputable def lazyE (ν : ∀ k, FinLaw (V k)) :
    RT K V α → Cache K V → (α → Cache K V → ℕ → ℝ) → ℝ
  | ret a, c, G => G a c 0
  | ask k f, c, G =>
    match c k with
    | some v => lazyE ν (f v) c fun a c' n => G a c' (n + 1)
    | none => (ν k).E fun v => lazyE ν (f v) (Function.update c k (some v))
        fun a c' n => G a c' (n + 1)
  | rand μ f, c, G => μ.E fun ω => lazyE ν (f ω) c G

variable (ν : ∀ k, FinLaw (V k))

lemma lazyE_ask_some {k : K} {f : V k → RT K V α} {c : Cache K V} {v : V k} (hc : c k = some v)
    (G : α → Cache K V → ℕ → ℝ) :
    lazyE ν (ask k f) c G = lazyE ν (f v) c fun a c' n => G a c' (n + 1) := by
  simp only [lazyE, hc]

lemma lazyE_ask_none {k : K} {f : V k → RT K V α} {c : Cache K V} (hc : c k = none)
    (G : α → Cache K V → ℕ → ℝ) :
    lazyE ν (ask k f) c G = (ν k).E fun v => lazyE ν (f v) (Function.update c k (some v))
      fun a c' n => G a c' (n + 1) := by
  simp only [lazyE, hc]

theorem lazyE_add : ∀ (t : RT K V α) (c : Cache K V) (G₁ G₂ : α → Cache K V → ℕ → ℝ),
    lazyE ν t c (fun a c' n => G₁ a c' n + G₂ a c' n) = lazyE ν t c G₁ + lazyE ν t c G₂
  | ret a, c, G₁, G₂ => rfl
  | ask k f, c, G₁, G₂ => by
    rcases hc : c k with _ | v
    · simp only [lazyE_ask_none ν hc]
      rw [← FinLaw.E_add']
      congr 1; funext v; exact lazyE_add (f v) _ _ _
    · simp only [lazyE_ask_some ν hc]
      exact lazyE_add (f v) c _ _
  | rand μ f, c, G₁, G₂ => by
    simp only [lazyE]
    rw [← FinLaw.E_add']
    congr 1; funext ω; exact lazyE_add (f ω) c G₁ G₂

theorem lazyE_const_mul : ∀ (t : RT K V α) (c : Cache K V) (b : ℝ) (G : α → Cache K V → ℕ → ℝ),
    lazyE ν t c (fun a c' n => b * G a c' n) = b * lazyE ν t c G
  | ret a, c, b, G => rfl
  | ask k f, c, b, G => by
    rcases hc : c k with _ | v
    · simp only [lazyE_ask_none ν hc]
      rw [← FinLaw.E_const_mul]
      congr 1; funext v; exact lazyE_const_mul (f v) _ b _
    · simp only [lazyE_ask_some ν hc]
      exact lazyE_const_mul (f v) c b _
  | rand μ f, c, b, G => by
    simp only [lazyE]
    rw [← FinLaw.E_const_mul]
    congr 1; funext ω; exact lazyE_const_mul (f ω) c b G

theorem lazyE_const : ∀ (t : RT K V α) (c : Cache K V) (b : ℝ), lazyE ν t c (fun _ _ _ => b) = b
  | ret a, c, b => rfl
  | ask k f, c, b => by
    rcases hc : c k with _ | v
    · simp only [lazyE_ask_none ν hc]
      rw [show (fun v => lazyE ν (f v) (Function.update c k (some v)) fun _ _ _ => b) =
        fun _ => b from funext fun v => lazyE_const (f v) _ b]
      exact FinLaw.E_const _ _
    · simp only [lazyE_ask_some ν hc]
      exact lazyE_const (f v) c b
  | rand μ f, c, b => by
    simp only [lazyE]
    rw [show (fun ω => lazyE ν (f ω) c fun _ _ _ => b) = fun _ => b from
      funext fun ω => lazyE_const (f ω) c b]
    exact FinLaw.E_const _ _

/-! ### Lazy = eager -/

/-- The table completed by the cache. -/
def merge (c : Cache K V) (θ : ∀ k, V k) : ∀ k, V k := fun k => (c k).getD (θ k)

/-- A table on the keys of `K₀`, completed by the default `d`. -/
def extend (K₀ : Finset K) (T : ∀ v : K₀, V v.1) (d : ∀ k, V k) : ∀ k, V k :=
  fun k => if h : k ∈ K₀ then T ⟨k, h⟩ else d k

omit [∀ k, Fintype (V k)] in
lemma merge_update_extend {K₀ : Finset K} {k : K} (hk : k ∈ K₀) {c : Cache K V} (hc : c k = none)
    (T : ∀ v : K₀, V v.1) (d : ∀ k, V k) (v : V k) :
    merge c (extend K₀ (Function.update T ⟨k, hk⟩ v) d) =
      merge (Function.update c k (some v)) (extend K₀ T d) := by
  funext j
  by_cases hj : j = k
  · subst hj
    simp only [merge, extend, hc, Function.update_self, dif_pos hk, Option.getD_none,
      Option.getD_some]
  · simp only [merge, Function.update_of_ne hj]
    congr 1
    unfold extend
    split_ifs with h
    · rw [Function.update_of_ne]
      exact fun e => hj (congrArg Subtype.val e)
    · rfl

/-- **Lazy and eager sampling agree** for readers asking only keys of `K₀`: the lazy expectation
of a function of the result and of the number of asks equals its expectation under independent
draws at the keys of `K₀`, completed by the cache and, at the other keys (never read), by an
arbitrary default. -/
theorem lazy_eq_eager (K₀ : Finset K) (d : ∀ k, V k) :
    ∀ (t : RT K V α), AsksIn (↑K₀ : Set K) t → ∀ (c : Cache K V) (G : α → ℕ → ℝ),
      lazyE ν t c (fun a _ n => G a n) =
        (FinLaw.pi fun v : K₀ => ν v.1).E fun T => evalE t (merge c (extend K₀ T d)) G
  | ret a, _, c, G => by simp [lazyE, FinLaw.E_const]
  | ask k f, h, c, G => by
    have hk : k ∈ K₀ := Finset.mem_coe.1 h.1
    rcases hc : c k with _ | v
    · rw [lazyE_ask_none ν hc]
      have ih : ∀ v, lazyE ν (f v) (Function.update c k (some v)) (fun a _ n => G a (n + 1)) =
          (FinLaw.pi fun v : K₀ => ν v.1).E (fun T => evalE (f v)
            (merge (Function.update c k (some v)) (extend K₀ T d)) fun a n => G a (n + 1)) :=
        fun v => lazy_eq_eager K₀ d (f v) (h.2 v) _ fun a n => G a (n + 1)
      simp_rw [ih]
      rw [FinLaw.E_pi_update' (fun v : K₀ => ν v.1) ⟨k, hk⟩]
      refine congrArg _ (funext fun v => congrArg _ (funext fun T => ?_))
      have hm := merge_update_extend hk hc T d v
      have hkv : merge c (extend K₀ (Function.update T ⟨k, hk⟩ v) d) k = v := by
        rw [hm]; simp [merge]
      rw [evalE_ask, hkv, hm]
    · rw [lazyE_ask_some ν hc]
      rw [lazy_eq_eager K₀ d (f v) (h.2 v) c fun a n => G a (n + 1)]
      refine congrArg _ (funext fun T => ?_)
      have hkv : merge c (extend K₀ T d) k = v := by simp [merge, hc]
      rw [evalE_ask, hkv]
  | rand μ f, h, c, G => by
    simp only [lazyE, evalE_rand]
    simp_rw [lazy_eq_eager K₀ d (f _) (h _) c G]
    exact FinLaw.E_comm _ _ _

/-! ### Support predicates and consistency -/

/-- **Every lazy outcome of positive weight** (from the cache `c`) satisfies `P`. -/
def LAll : RT K V α → Cache K V → (α → Cache K V → Prop) → Prop
  | ret a, c, P => P a c
  | ask k f, c, P =>
    match c k with
    | some v => LAll (f v) c P
    | none => ∀ v, (ν k).w v ≠ 0 → LAll (f v) (Function.update c k (some v)) P
  | rand μ f, c, P => ∀ ω, μ.w ω ≠ 0 → LAll (f ω) c P

/-- **Every eager outcome of positive weight** (with the table `θ`) satisfies `P`. -/
def EAll : RT K V α → (∀ k, V k) → (α → Prop) → Prop
  | ret a, _, P => P a
  | ask k f, θ, P => EAll (f (θ k)) θ P
  | rand μ f, θ, P => ∀ ω, μ.w ω ≠ 0 → EAll (f ω) θ P

omit [DecidableEq K] [∀ k, Fintype (V k)] in
/-- **A vanishing expectation of a nonnegative function** gives its zeros on every eager outcome
of positive weight. -/
theorem eall_of_evalE : ∀ (t : RT K V α) (θ : ∀ k, V k) {g : α → ℝ}, (∀ a, 0 ≤ g a) →
    evalE t θ (fun a _ => g a) = 0 → EAll t θ (fun a => g a = 0)
  | ret _, _, _, _, h => h
  | ask k f, θ, _, hg, h => eall_of_evalE (f (θ k)) θ hg h
  | rand μ f, θ, _, hg, h => fun ω hω =>
    eall_of_evalE (f ω) θ hg (FinLaw.eq_zero_of_E_eq_zero μ
      (fun ω => evalE_nonneg (f ω) θ fun a _ => hg a) h hω)

omit [DecidableEq K] [∀ k, Fintype (V k)] in
lemma EAll.mono {P Q : α → Prop} (hPQ : ∀ a, P a → Q a) :
    ∀ {t : RT K V α} {θ : ∀ k, V k}, EAll t θ P → EAll t θ Q
  | ret a, _, h => hPQ a h
  | ask k f, θ, h => EAll.mono hPQ (t := f (θ k)) h
  | rand _ f, _, h => fun ω hω => EAll.mono hPQ (t := f ω) (h ω hω)

/-- A table extends a cache. -/
def Ext (c : Cache K V) (θ : ∀ k, V k) : Prop := ∀ k v, c k = some v → θ k = v

/-- **Consistency of the lazy outcomes**: if for every table extending the cache every eager
outcome satisfies `P θ`, then every lazy outcome, with final cache `c'`, satisfies `P θ` for every
table `θ` extending `c'`. -/
theorem lall_of_eall : ∀ (t : RT K V α) (c : Cache K V) (P : (∀ k, V k) → α → Prop),
    (∀ θ, Ext c θ → EAll t θ (P θ)) → LAll ν t c (fun a c' => ∀ θ, Ext c' θ → P θ a)
  | ret a, c, P, h => fun θ hθ => h θ hθ
  | ask k f, c, P, h => by
    rcases hc : c k with _ | v
    · simp only [LAll, hc]
      intro v _
      refine lall_of_eall (f v) _ P fun θ hθ => ?_
      have hθk : θ k = v := hθ k v (by simp)
      have hθc : Ext c θ := fun j w hj => by
        have hjk : j ≠ k := fun e => by subst e; rw [hc] at hj; cases hj
        exact hθ j w (by rw [Function.update_of_ne hjk]; exact hj)
      have := h θ hθc
      simp only [EAll, hθk] at this
      exact this
    · simp only [LAll, hc]
      refine lall_of_eall (f v) c P fun θ hθ => ?_
      have hθk : θ k = v := hθ k v hc
      have := h θ hθ
      simp only [EAll, hθk] at this
      exact this
  | rand μ f, c, P, h => fun ω hω =>
    lall_of_eall (f ω) c P fun θ hθ => h θ hθ ω hω

lemma LAll.mono {P Q : α → Cache K V → Prop} (hPQ : ∀ a c, P a c → Q a c) :
    ∀ {t : RT K V α} {c : Cache K V}, LAll ν t c P → LAll ν t c Q
  | ret a, c, h => hPQ a c h
  | ask k f, c, h => by
    rcases hc : c k with _ | v
    · simp only [LAll, hc] at h ⊢
      exact fun v hv => LAll.mono hPQ (t := f v) (h v hv)
    · simp only [LAll, hc] at h ⊢
      exact LAll.mono hPQ (t := f v) h
  | rand μ f, c, h => fun ω hω => LAll.mono hPQ (t := f ω) (h ω hω)

lemma LAll.and {P Q : α → Cache K V → Prop} :
    ∀ {t : RT K V α} {c : Cache K V}, LAll ν t c P → LAll ν t c Q →
      LAll ν t c (fun a c' => P a c' ∧ Q a c')
  | ret a, c, h₁, h₂ => ⟨h₁, h₂⟩
  | ask k f, c, h₁, h₂ => by
    rcases hc : c k with _ | v
    · simp only [LAll, hc] at h₁ h₂ ⊢
      exact fun v hv => LAll.and (t := f v) (h₁ v hv) (h₂ v hv)
    · simp only [LAll, hc] at h₁ h₂ ⊢
      exact LAll.and (t := f v) h₁ h₂
  | rand μ f, c, h₁, h₂ => fun ω hω => LAll.and (t := f ω) (h₁ ω hω) (h₂ ω hω)

/-- **The cache holds only answers of positive weight** and only grows. -/
theorem lall_cache : ∀ (t : RT K V α) (c : Cache K V),
    LAll ν t c (fun _ c' => (∀ k v, c k = some v → c' k = some v) ∧
      ∀ k v, c' k = some v → c k = some v ∨ (ν k).w v ≠ 0)
  | ret a, c => ⟨fun _ _ h => h, fun _ _ h => Or.inl h⟩
  | ask k f, c => by
    rcases hc : c k with _ | v
    · simp only [LAll, hc]
      intro v hv
      refine LAll.mono ν ?_ (lall_cache (f v) _)
      rintro a c' ⟨h1, h2⟩
      refine ⟨fun j w hj => h1 j w ?_, fun j w hj => ?_⟩
      · have hjk : j ≠ k := fun e => by subst e; rw [hc] at hj; cases hj
        rw [Function.update_of_ne hjk]; exact hj
      · rcases h2 j w hj with h3 | h3
        · by_cases hjk : j = k
          · subst hjk
            simp only [Function.update_self, Option.some.injEq] at h3
            subst h3
            exact Or.inr hv
          · rw [Function.update_of_ne hjk] at h3
            exact Or.inl h3
        · exact Or.inr h3
    · simp only [LAll, hc]
      exact lall_cache (f v) c
  | rand μ f, c => fun ω _ => lall_cache (f ω) c

/-- **Expectations agree if the integrands agree on every lazy outcome.** -/
theorem lazyE_congr : ∀ (t : RT K V α) (c : Cache K V) {G₁ G₂ : α → Cache K V → ℕ → ℝ},
    LAll ν t c (fun a c' => ∀ n, G₁ a c' n = G₂ a c' n) → lazyE ν t c G₁ = lazyE ν t c G₂
  | ret a, c, G₁, G₂, h => h 0
  | ask k f, c, G₁, G₂, h => by
    rcases hc : c k with _ | v
    · simp only [LAll, hc] at h
      rw [lazyE_ask_none ν hc, lazyE_ask_none ν hc]
      refine FinLaw.E_congr_supp _ fun v hv => lazyE_congr (f v) _ ?_
      exact LAll.mono ν (fun a c' h n => h (n + 1)) (h v hv)
    · simp only [LAll, hc] at h
      rw [lazyE_ask_some ν hc, lazyE_ask_some ν hc]
      exact lazyE_congr (f v) c (LAll.mono ν (fun a c' h n => h (n + 1)) h)
  | rand μ f, c, G₁, G₂, h => by
    simp only [lazyE]
    exact FinLaw.E_congr_supp _ fun ω hω => lazyE_congr (f ω) c (h ω hω)

/-- A nonnegative integrand vanishing on every lazy outcome has zero expectation. -/
lemma lazyE_eq_zero {t : RT K V α} {c : Cache K V} {G : α → Cache K V → ℕ → ℝ}
    (h : LAll ν t c (fun a c' => ∀ n, G a c' n = 0)) : lazyE ν t c G = 0 := by
  rw [lazyE_congr ν t c (G₂ := fun _ _ _ => 0) h, lazyE_const]

theorem lazyE_mono : ∀ (t : RT K V α) (c : Cache K V) {G₁ G₂ : α → Cache K V → ℕ → ℝ},
    (∀ a c' n, G₁ a c' n ≤ G₂ a c' n) → lazyE ν t c G₁ ≤ lazyE ν t c G₂
  | ret a, c, G₁, G₂, h => h a c 0
  | ask k f, c, G₁, G₂, h => by
    rcases hc : c k with _ | v
    · rw [lazyE_ask_none ν hc, lazyE_ask_none ν hc]
      exact FinLaw.E_mono _ fun v _ => lazyE_mono (f v) _ fun a c' n => h a c' (n + 1)
    · rw [lazyE_ask_some ν hc, lazyE_ask_some ν hc]
      exact lazyE_mono (f v) c fun a c' n => h a c' (n + 1)
  | rand μ f, c, G₁, G₂, h => FinLaw.E_mono _ fun ω _ => lazyE_mono (f ω) c h

lemma lazyE_nonneg (t : RT K V α) (c : Cache K V) {G : α → Cache K V → ℕ → ℝ}
    (h : ∀ a c' n, 0 ≤ G a c' n) : 0 ≤ lazyE ν t c G := by
  have := lazyE_mono ν t c (G₁ := fun _ _ _ => 0) h
  rwa [lazyE_const] at this

/-- Monotonicity on the lazy outcomes. -/
lemma lazyE_mono_supp {t : RT K V α} {c : Cache K V} {G₁ G₂ : α → Cache K V → ℕ → ℝ}
    (h : LAll ν t c (fun a c' => ∀ n, G₁ a c' n ≤ G₂ a c' n)) :
    lazyE ν t c G₁ ≤ lazyE ν t c G₂ := by
  have e : lazyE ν t c G₁ = lazyE ν t c (fun a c' n => min (G₁ a c' n) (G₂ a c' n)) :=
    lazyE_congr ν t c (LAll.mono ν (fun a c' h n => (min_eq_left (h n)).symm) h)
  rw [e]
  exact lazyE_mono ν t c fun a c' n => min_le_right _ _

/-! ### The cost of the lazy sampler: expected queries -/

/-- **The expected cost of the lazy sampler** from the cache `c`: a lookup (`len k + 1`) per ask;
for a new key, the expected cost `cs k` of drawing its answer and an insertion (`len k + 1`). -/
noncomputable def lazyCost (len : K → ℕ) (cs : K → ℝ) : RT K V α → Cache K V → ℝ
  | ret _, _ => 0
  | ask k f, c =>
    (len k + 1 : ℝ) +
      match c k with
      | some v => lazyCost len cs (f v) c
      | none => cs k + (len k + 1 : ℝ) +
          (ν k).E fun v => lazyCost len cs (f v) (Function.update c k (some v))
  | rand μ f, c => μ.E fun ω => lazyCost len cs (f ω) c

/-- **The cost of the lazy sampler is charged by the queries actually made**: at most
`2 (L + 1) + B` per query in expectation, for keys of `s` of encoding length at most `L` and
expected draw costs at most `B`; `lazyE ν t c (fun _ _ n => n)` is the expected number of
queries (cache hits included) from the cache `c`. -/
theorem lazyCost_le_queries (len : K → ℕ) (cs : K → ℝ) {s : Set K} {L : ℕ} {B : ℝ}
    (hlen : ∀ k ∈ s, len k ≤ L) (hcs : ∀ k ∈ s, cs k ≤ B) (hB : 0 ≤ B) :
    ∀ (t : RT K V α), AsksIn s t → ∀ c : Cache K V,
      lazyCost ν len cs t c ≤ (2 * (L + 1) + B) * lazyE ν t c (fun _ _ n => (n : ℝ))
  | ret _, _, c => by simp [lazyCost, lazyE]
  | ask k f, h, c => by
    have hl : (len k + 1 : ℝ) ≤ L + 1 := by exact_mod_cast Nat.succ_le_succ (hlen k h.1)
    have hc' := hcs k h.1
    have hsucc : ∀ (t' : RT K V α) (c' : Cache K V),
        lazyE ν t' c' (fun _ _ n => ((n + 1 : ℕ) : ℝ)) = lazyE ν t' c' (fun _ _ n => (n : ℝ)) + 1 :=
      fun t' c' => by
        rw [← lazyE_const ν t' c' 1, ← lazyE_add]
        congr 1; funext a c'' n; push_cast; ring
    rcases hcc : c k with _ | v
    · simp only [lazyCost, hcc]
      rw [lazyE_ask_none ν hcc]
      simp_rw [hsucc]
      have hE : (ν k).E (fun v => lazyCost ν len cs (f v) (Function.update c k (some v))) ≤
          (2 * (L + 1) + B) * (ν k).E (fun v => lazyE ν (f v) (Function.update c k (some v))
            fun _ _ n => (n : ℝ)) := by
        rw [← FinLaw.E_const_mul]
        exact FinLaw.E_mono _ fun v _ =>
          lazyCost_le_queries len cs hlen hcs hB (f v) (h.2 v) _
      rw [FinLaw.E_add', FinLaw.E_const]
      linarith
    · simp only [lazyCost, hcc]
      rw [lazyE_ask_some ν hcc, hsucc]
      have := lazyCost_le_queries len cs hlen hcs hB (f v) (h.2 v) c
      linarith
  | rand μ f, h, c => by
    simp only [lazyCost, lazyE]
    rw [← FinLaw.E_const_mul]
    exact FinLaw.E_mono _ fun ω _ => lazyCost_le_queries len cs hlen hcs hB (f ω) (h ω) c

end RT

end Exec

end Graded
