import GradedSynthesis.Prob.FinLaw
import GradedSynthesis.Exec.Cnt

/-!
# Lazy sampling with a cache

The result applies to adaptive readers.

A table of accepted pairs is modelled in `Sec4/Words.lean` (`tabLaw`, `tabWC`) by independent
draws at all keys of a supplied finite set. A run reads only some entries, and which entries it
reads depends on the answers it has already received. The lazy sampler draws an accepted value at
the **first** request of a key, stores it in a cache, and returns the stored value on every later
request of the same key; no other key is ever drawn, and there is no fallback.

* `QT K V α`: an adaptive reader (a decision tree: ask a key, continue with the answer);
  `run t T` its result with a table `T`, `trace t T` **the transcript actually read** (the keys
  asked, in order, with their answers), `traced t` the reader returning its transcript too
  (`run_traced`).
* `lazyE μ t c g`: the expectation of `g` of the result under the lazy sampler started with the
  cache `c` (keys in the cache are reused, a new key `k` is drawn from `μ k` and recorded).
* **`E_pi_update`**: resampling one coordinate of a product law does not change it.
* **`lazy_eq_eager`**: for every reader, every cache and every `g`, the lazy expectation equals
  the expectation under independent draws at **all** keys (completed by the cache): the law of
  the result, and with `traced` the law of the transcript, is the same under lazy and eager
  sampling, for keys chosen adaptively from previous answers.
* The cache as a binary **trie** keyed by a canonical exact encoding `enc : K → List Bool`
  (injective): `Trie.find?`, `Trie.insert`, `find?_insert_self`, `find?_insert_ne`; a lookup or
  an insertion costs one step per bit of the key (`Trie.findC`, `Trie.insertC`), so no second
  moment of a list scan is needed. `Represents`: the trie represents the functional cache;
  `represents_insert`.
* **`lazyCost_le`**: conditional on any past (any cache), the expected remaining cost of the lazy
  sampler (lookup, and for a new key the expected cost of drawing an accepted value — rejected
  proposals and tests included — and the insertion) is at most `depth t · (2 (L + 1) + B)`, for
  keys of encoding length at most `L` and an expected per-draw cost at most `B`.
-/

namespace Graded

namespace Exec

/-- **An adaptive reader** of a table with keys `K` and values `V`. -/
inductive QT (K V α : Type) where
  | ret (a : α)
  | ask (k : K) (f : V → QT K V α)

namespace QT

variable {K V α : Type}

/-- The result of a reader with a table. -/
def run : QT K V α → (K → V) → α
  | ret a, _ => a
  | ask k f, T => run (f (T k)) T

/-- **The transcript actually read**: the keys asked, in order, with their answers. -/
def trace : QT K V α → (K → V) → List (K × V)
  | ret _, _ => []
  | ask k f, T => (k, T k) :: trace (f (T k)) T

/-- The reader that also returns its transcript. -/
def traced : QT K V α → List (K × V) → QT K V (α × List (K × V))
  | ret a, acc => ret (a, acc.reverse)
  | ask k f, acc => ask k fun v => traced (f v) ((k, v) :: acc)

theorem run_traced : ∀ (t : QT K V α) (T : K → V) (acc : List (K × V)),
    run (traced t acc) T = (run t T, acc.reverse ++ trace t T)
  | ret a, T, acc => by simp [traced, run, trace]
  | ask k f, T, acc => by
    simp only [traced, run, trace]
    rw [run_traced (f (T k)) T ((k, T k) :: acc)]
    simp

variable [Fintype V]

/-- The number of keys asked along the longest path. -/
def depth : QT K V α → ℕ
  | ret _ => 0
  | ask _ f => 1 + Finset.univ.sup fun v => depth (f v)

lemma depth_le (k : K) (f : V → QT K V α) (v : V) : (f v).depth + 1 ≤ (ask k f).depth := by
  simp only [depth]
  have : (f v).depth ≤ Finset.univ.sup fun v => depth (f v) :=
    Finset.le_sup (f := fun v => depth (f v)) (Finset.mem_univ v)
  omega

end QT

open QT

variable {K V α : Type} [DecidableEq K] [Fintype V]

/-- The table completed by the cache. -/
def merge (c : K → Option V) (T : K → V) : K → V := fun k => (c k).getD (T k)

/-- **The expectation under the lazy sampler** started with cache `c`: a key in the cache is
answered from the cache; a new key `k` is drawn from `μ k` and recorded. -/
noncomputable def lazyE (μ : K → FinLaw V) : QT K V α → (K → Option V) → (α → ℝ) → ℝ
  | ret a, _, g => g a
  | ask k f, c, g =>
    match c k with
    | some v => lazyE μ (f v) c g
    | none => (μ k).E fun v => lazyE μ (f v) (Function.update c k (some v)) g

lemma E_indicator {Ω : Type} [Fintype Ω] [DecidableEq Ω] (μ : FinLaw Ω) (s : Ω) :
    μ.E (fun t => if t = s then (1 : ℝ) else 0) = μ.w s := by
  unfold FinLaw.E
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- **Resampling one coordinate of a product law does not change it.** -/
theorem E_pi_update [Fintype K] [DecidableEq V] (μ : K → FinLaw V) (k : K) (F : (K → V) → ℝ) :
    (FinLaw.pi μ).E F =
      (μ k).E (fun v => (FinLaw.pi μ).E (fun T => F (Function.update T k v))) := by
  classical
  set δ : V → V → ℝ := fun t s => if t = s then 1 else 0 with hδ
  have hdec : ∀ G : (K → V) → ℝ, G = fun T => ∑ S : K → V, G S * ∏ i, δ (T i) (S i) := by
    intro G
    funext T
    rw [Finset.sum_eq_single T]
    · simp [hδ]
    · intro S _ hS
      have : ∃ i, T i ≠ S i := by
        by_contra h
        exact hS (funext fun i => by by_contra hi; exact h ⟨i, fun e => hi e.symm⟩)
      obtain ⟨i, hi⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hδ, hi]), mul_zero]
    · simp
  -- the left side
  have hL : (FinLaw.pi μ).E F = ∑ S : K → V, F S * ∏ i, (μ i).w (S i) := by
    conv_lhs => rw [hdec F]
    rw [FinLaw.E_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [FinLaw.E_const_mul, FinLaw.E_pi_prod (μ := μ) (fun i t => δ t (S i))]
    congr 1
    exact Finset.prod_congr rfl fun i _ => E_indicator (μ i) (S i)
  -- the inner expectation of the right side
  have hI : ∀ v, (FinLaw.pi μ).E (fun T => F (Function.update T k v)) =
      ∑ S : K → V, F S * (δ v (S k) * ∏ i ∈ Finset.univ.erase k, (μ i).w (S i)) := by
    intro v
    have e1 : (fun T => F (Function.update T k v)) =
        fun T => ∑ S : K → V, F S * ∏ i, δ (Function.update T k v i) (S i) := by
      funext T; exact congrFun (hdec F) (Function.update T k v)
    rw [e1, FinLaw.E_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [FinLaw.E_const_mul]
    congr 1
    have e2 : (fun T : K → V => ∏ i, δ (Function.update T k v i) (S i)) =
        fun T => ∏ i, (fun i t => if i = k then δ v (S k) else δ t (S i)) i (T i) := by
      funext T
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = k
      · subst hi; simp
      · simp [hi]
    rw [e2, FinLaw.E_pi_prod (μ := μ) (fun i t => if i = k then δ v (S k) else δ t (S i)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    simp only [if_true, FinLaw.E_const]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [if_neg (Finset.ne_of_mem_erase hi)]
    exact E_indicator (μ i) (S i)
  rw [hL]
  simp_rw [hI]
  rw [FinLaw.E_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have e3 : (fun v => F S * (δ v (S k) * ∏ i ∈ Finset.univ.erase k, (μ i).w (S i))) =
      fun v => (F S * ∏ i ∈ Finset.univ.erase k, (μ i).w (S i)) * δ v (S k) := by
    funext v; ring
  rw [e3, FinLaw.E_const_mul, E_indicator (μ k) (S k), ← Finset.mul_prod_erase _ _
    (Finset.mem_univ k)]
  ring

/-- **Lazy and eager sampling give the same law**: for every adaptive reader, every cache (the
past) and every function `g` of the result, the expectation under the lazy sampler equals the
expectation under independent draws at all keys, completed by the cache. With `traced`, `g` may
depend on the transcript actually read. -/
theorem lazy_eq_eager [Fintype K] [DecidableEq V] (μ : K → FinLaw V) :
    ∀ (t : QT K V α) (c : K → Option V) (g : α → ℝ),
      lazyE μ t c g = (FinLaw.pi μ).E (fun T => g (run t (merge c T)))
  | ret a, c, g => by simp [lazyE, run, FinLaw.E_const]
  | ask k f, c, g => by
    rcases hc : c k with _ | v
    · simp only [lazyE, hc]
      have ih : ∀ v, lazyE μ (f v) (Function.update c k (some v)) g =
          (FinLaw.pi μ).E (fun T => g (run (f v) (merge (Function.update c k (some v)) T))) :=
        fun v => lazy_eq_eager μ (f v) _ g
      simp_rw [ih]
      rw [E_pi_update μ k (fun T => g (run (ask k f) (merge c T)))]
      refine congrArg _ (funext fun v => congrArg _ (funext fun T => ?_))
      have hm : merge c (Function.update T k v) = merge (Function.update c k (some v)) T := by
        funext j
        by_cases hj : j = k
        · subst hj; simp [merge, hc]
        · simp [merge, Function.update_of_ne hj]
      have hk : merge c (Function.update T k v) k = v := by simp [merge, hc]
      simp only [run, hk, hm]
    · simp only [lazyE, hc]
      rw [lazy_eq_eager μ (f v) c g]
      refine congrArg _ (funext fun T => ?_)
      have hk : merge c T k = v := by simp [merge, hc]
      simp only [run, hk]

/-- **The transcript actually read has the same law** under lazy and eager sampling (`traced`). -/
theorem lazy_trace_eq_eager [Fintype K] [DecidableEq V] (μ : K → FinLaw V) (t : QT K V α)
    (c : K → Option V) (g : α × List (K × V) → ℝ) :
    lazyE μ (traced t []) c g = (FinLaw.pi μ).E (fun T => g (run t (merge c T), trace t (merge c T))) := by
  rw [lazy_eq_eager]
  refine congrArg _ (funext fun T => ?_)
  rw [run_traced]
  simp

/-! ### The cache as a trie -/

/-- **A binary trie** with values at the nodes (`false` to the left). -/
inductive Trie (V : Type) where
  | leaf
  | node (val : Option V) (l r : Trie V)

namespace Trie

variable {V : Type}

/-- Lookup. -/
def find? : Trie V → List Bool → Option V
  | leaf, _ => none
  | node v _ _, [] => v
  | node _ l r, b :: bs => if b then find? r bs else find? l bs

/-- Insertion. -/
def insert : Trie V → List Bool → V → Trie V
  | leaf, [], x => node (some x) leaf leaf
  | leaf, b :: bs, x =>
    if b then node none leaf (insert leaf bs x) else node none (insert leaf bs x) leaf
  | node _ l r, [], x => node (some x) l r
  | node v l r, b :: bs, x =>
    if b then node v l (insert r bs x) else node v (insert l bs x) r

@[simp] lemma find?_leaf (key : List Bool) : (leaf : Trie V).find? key = none := by
  cases key <;> rfl

theorem find?_insert_self : ∀ (t : Trie V) (key : List Bool) (x : V),
    (t.insert key x).find? key = some x
  | leaf, [], x => rfl
  | leaf, b :: bs, x => by
    cases b <;> simp [insert, find?, find?_insert_self leaf bs x]
  | node v l r, [], x => rfl
  | node v l r, b :: bs, x => by
    cases b <;> simp [insert, find?, find?_insert_self _ bs x]

theorem find?_insert_ne : ∀ (t : Trie V) (k₁ k₂ : List Bool) (x : V), k₁ ≠ k₂ →
    (t.insert k₁ x).find? k₂ = t.find? k₂
  | leaf, [], [], x, h => absurd rfl h
  | leaf, [], b :: bs, x, _ => by cases b <;> simp [insert, find?]
  | leaf, b :: bs, [], x, _ => by cases b <;> simp [insert, find?]
  | leaf, b :: bs, c :: cs, x, h => by
    by_cases hbc : b = c
    · subst hbc
      have hne : bs ≠ cs := fun e => h (by rw [e])
      cases b <;> simp [insert, find?, find?_insert_ne leaf bs cs x hne]
    · cases b <;> cases c <;> simp_all [insert, find?]
  | node v l r, [], [], x, h => absurd rfl h
  | node v l r, [], b :: bs, x, _ => by cases b <;> simp [insert, find?]
  | node v l r, b :: bs, [], x, _ => by cases b <;> simp [insert, find?]
  | node v l r, b :: bs, c :: cs, x, h => by
    by_cases hbc : b = c
    · subst hbc
      have hne : bs ≠ cs := fun e => h (by rw [e])
      cases b
      · simp [insert, find?, find?_insert_ne l bs cs x hne]
      · simp [insert, find?, find?_insert_ne r bs cs x hne]
    · cases b <;> cases c <;> simp_all [insert, find?]

/-- **A counted lookup**: one step per bit of the key. -/
def findC (t : Trie V) (key : List Bool) : Cnt (Option V) := ⟨t.find? key, key.length + 1⟩

/-- **A counted insertion**: one step per bit of the key. -/
def insertC (t : Trie V) (key : List Bool) (x : V) : Cnt (Trie V) :=
  ⟨t.insert key x, key.length + 1⟩

@[simp] lemma findC_val (t : Trie V) (key : List Bool) : (t.findC key).val = t.find? key := rfl
@[simp] lemma insertC_val (t : Trie V) (key : List Bool) (x : V) :
    (t.insertC key x).val = t.insert key x := rfl

end Trie

/-- The trie represents the functional cache under the encoding `enc`. -/
def Represents {K V : Type} (enc : K → List Bool) (tr : Trie V) (c : K → Option V) : Prop :=
  ∀ k, tr.find? (enc k) = c k

lemma represents_leaf {K V : Type} (enc : K → List Bool) :
    Represents enc (Trie.leaf : Trie V) (fun _ => none) := fun _ => Trie.find?_leaf _

/-- **Insertion in the trie is insertion in the cache** (for an injective encoding). -/
lemma represents_insert {K V : Type} [DecidableEq K] {enc : K → List Bool}
    (henc : Function.Injective enc) {tr : Trie V} {c : K → Option V} (h : Represents enc tr c)
    (k : K) (v : V) :
    Represents enc (tr.insert (enc k) v) (Function.update c k (some v)) := by
  intro j
  by_cases hj : j = k
  · subst hj; simp [Trie.find?_insert_self]
  · rw [Trie.find?_insert_ne _ _ _ _ (fun e => hj (henc e).symm), Function.update_of_ne hj]
    exact h j

/-! ### The cost of the lazy sampler, conditional on the past -/

/-- **The expected remaining cost of the lazy sampler** with cache `c`: a lookup (`len k + 1`);
for a new key, the expected cost `cs k` of drawing an accepted value (rejected proposals and
tests included) and an insertion (`len k + 1`). -/
noncomputable def lazyCost (μ : K → FinLaw V) (len : K → ℕ) (cs : K → ℝ) :
    QT K V α → (K → Option V) → ℝ
  | ret _, _ => 0
  | ask k f, c =>
    (len k + 1 : ℝ) +
      match c k with
      | some v => lazyCost μ len cs (f v) c
      | none => cs k + (len k + 1 : ℝ) +
          (μ k).E fun v => lazyCost μ len cs (f v) (Function.update c k (some v))

/-- **The cost of the lazy sampler, conditional on the past**: for every cache, at most
`depth · (2 (L + 1) + B)` for encodings of length at most `L` and expected draw costs at most
`B`. -/
theorem lazyCost_le (μ : K → FinLaw V) (len : K → ℕ) (cs : K → ℝ) {L : ℕ} {B : ℝ}
    (hlen : ∀ k, len k ≤ L) (hcs : ∀ k, cs k ≤ B) (hB : 0 ≤ B) :
    ∀ (t : QT K V α) (c : K → Option V),
      lazyCost μ len cs t c ≤ t.depth * (2 * (L + 1) + B)
  | ret _, _ => by simp [lazyCost, depth]
  | ask k f, c => by
    have hX : (0 : ℝ) ≤ 2 * (L + 1) + B := by positivity
    have hl : (len k + 1 : ℝ) ≤ L + 1 := by exact_mod_cast Nat.succ_le_succ (hlen k)
    have hd : ∀ v, ((f v).depth : ℝ) + 1 ≤ (ask k f).depth := fun v => by
      exact_mod_cast QT.depth_le k f v
    rcases hc : c k with _ | v
    · simp only [lazyCost, hc]
      have hE : (μ k).E (fun v => lazyCost μ len cs (f v) (Function.update c k (some v))) ≤
          ((ask k f).depth - 1) * (2 * (L + 1) + B) := by
        have : ∀ v, lazyCost μ len cs (f v) (Function.update c k (some v)) ≤
            ((ask k f).depth - 1) * (2 * (L + 1) + B) := fun v => by
          refine (lazyCost_le μ len cs hlen hcs hB (f v) _).trans ?_
          exact mul_le_mul_of_nonneg_right (by linarith [hd v]) hX
        calc (μ k).E (fun v => lazyCost μ len cs (f v) (Function.update c k (some v)))
            ≤ (μ k).E (fun _ => ((ask k f).depth - 1) * (2 * (L + 1) + B)) :=
              FinLaw.E_mono _ fun v _ => this v
          _ = _ := FinLaw.E_const _ _
      have := hcs k
      nlinarith
    · simp only [lazyCost, hc]
      have ih := lazyCost_le μ len cs hlen hcs hB (f v) c
      have : ((f v).depth : ℝ) * (2 * (L + 1) + B) ≤
          ((ask k f).depth - 1) * (2 * (L + 1) + B) :=
        mul_le_mul_of_nonneg_right (by linarith [hd v]) hX
      nlinarith

end Exec

end Graded
