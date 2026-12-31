import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Finite probability laws

Every distribution in the fixed-error analyses is finite: the entry roundings at the leaves, the
fair coins, the pilot trials of the sampler of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md), and the resulting program trees. We therefore use explicit finite
laws: a nonnegative weight function summing to one on a `Fintype`. Expectations are finite sums, no
measure theory is involved.

* `FinLaw Ω`: a probability law on the finite type `Ω`.
* `E` (real expectation), `EM` (expectation of a matrix-valued variable), `P` (probability of a
  set).
* `dirac`, `pi` (independent product over a finite index type), `prod`, `bind` (a law and a
  kernel; the result keeps both coordinates, so conditioning on the first coordinate is evaluation
  of the kernel: no division is ever needed).
* `Indep`: a family of random variables is independent iff expectations of products of functions
  of the individual variables factor. For finite laws this is equivalent to the joint law being the
  product of the marginals, which is the hypothesis of the published concentration inequalities.

Conditional expectations in the construction with a cubic amplification step (given the pilot data
above a depth, or all internal pilot data) are never formed abstractly: the laws of the random tree
are built from kernels (`Sec5/Tree.lean`, `Sec5/Split.lean`) and every conditional statement is a
statement about the kernel law with the conditioning data fixed.
-/

open scoped BigOperators
open Matrix

namespace Graded

/-- A probability law on a finite type. -/
structure FinLaw (Ω : Type*) [Fintype Ω] where
  /-- The weight (probability) of an outcome. -/
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  sum_one : ∑ ω, w ω = 1

namespace FinLaw

variable {Ω : Type*} [Fintype Ω]

/-- Expectation of a real random variable. -/
def E (μ : FinLaw Ω) (f : Ω → ℝ) : ℝ := ∑ ω, μ.w ω * f ω

/-- Expectation of a matrix-valued random variable. -/
noncomputable def EM {m n : Type*} (μ : FinLaw Ω) (f : Ω → Matrix m n ℂ) : Matrix m n ℂ :=
  ∑ ω, ((μ.w ω : ℝ) : ℂ) • f ω

/-- Expectation of a complex random variable. -/
noncomputable def EC (μ : FinLaw Ω) (f : Ω → ℂ) : ℂ := ∑ ω, ((μ.w ω : ℝ) : ℂ) * f ω

/-- Probability of an event. -/
noncomputable def P (μ : FinLaw Ω) (s : Set Ω) : ℝ := by
  classical exact ∑ ω, if ω ∈ s then μ.w ω else 0

/-- The support: outcomes of positive weight. -/
def supp (μ : FinLaw Ω) : Set Ω := {ω | μ.w ω ≠ 0}

/-- Point mass. -/
def dirac [DecidableEq Ω] (a : Ω) : FinLaw Ω where
  w ω := if ω = a then 1 else 0
  nonneg ω := by split_ifs <;> norm_num
  sum_one := by simp

/-- Independent product over a finite index type. -/
def pi {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (μ : ∀ i, FinLaw (Ω i)) : FinLaw (∀ i, Ω i) where
  w ω := ∏ i, (μ i).w (ω i)
  nonneg ω := Finset.prod_nonneg fun i _ => (μ i).nonneg (ω i)
  sum_one := by
    classical
    have h := Finset.prod_univ_sum (fun i => (Finset.univ : Finset (Ω i))) (fun i j => (μ i).w j)
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    simp [FinLaw.sum_one]

/-- Independent product of two laws. -/
def prod {α β : Type*} [Fintype α] [Fintype β] (μ : FinLaw α) (ν : FinLaw β) : FinLaw (α × β) where
  w p := μ.w p.1 * ν.w p.2
  nonneg p := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, ν.sum_one, μ.sum_one]

/-- A law and a kernel: first draw `a ∼ μ`, then `b ∼ κ a`; both coordinates are kept. -/
def bind {α β : Type*} [Fintype α] [Fintype β] (μ : FinLaw α) (κ : α → FinLaw β) :
    FinLaw (α × β) where
  w p := μ.w p.1 * (κ p.1).w p.2
  nonneg p := mul_nonneg (μ.nonneg _) ((κ _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, FinLaw.sum_one, μ.sum_one]

/-- Pushforward along an equivalence (relabelling of outcomes). -/
def relabel {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (μ : FinLaw α) : FinLaw β where
  w b := μ.w (e.symm b)
  nonneg b := μ.nonneg _
  sum_one := by
    rw [← μ.sum_one]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

/-- A family of random variables `X i : Ω → S i` is independent under `μ`. -/
def Indep {ι : Type*} [Fintype ι] {S : ι → Type*} (μ : FinLaw Ω) (X : ∀ i, Ω → S i) : Prop :=
  ∀ f : ∀ i, S i → ℝ, μ.E (fun ω => ∏ i, f i (X i ω)) = ∏ i, μ.E (fun ω => f i (X i ω))

/-! ### Basic properties -/

lemma w_le_one (μ : FinLaw Ω) (ω : Ω) : μ.w ω ≤ 1 := by
  classical
  rw [← μ.sum_one]
  exact Finset.single_le_sum (fun i _ => μ.nonneg i) (Finset.mem_univ ω)

/-- Some outcome has positive weight (the weights sum to one). -/
lemma exists_w_ne_zero (μ : FinLaw Ω) : ∃ ω, μ.w ω ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := μ.sum_one
  simp [h] at h1

lemma E_add (μ : FinLaw Ω) (f g : Ω → ℝ) : μ.E (f + g) = μ.E f + μ.E g := by
  simp [E, mul_add, Finset.sum_add_distrib]

lemma E_add' (μ : FinLaw Ω) (f g : Ω → ℝ) :
    μ.E (fun ω => f ω + g ω) = μ.E f + μ.E g := E_add μ f g

lemma E_sub' (μ : FinLaw Ω) (f g : Ω → ℝ) :
    μ.E (fun ω => f ω - g ω) = μ.E f - μ.E g := by
  simp [E, mul_sub, Finset.sum_sub_distrib]

lemma E_const (μ : FinLaw Ω) (c : ℝ) : μ.E (fun _ => c) = c := by
  simp [E, ← Finset.sum_mul, μ.sum_one]

lemma E_const_mul (μ : FinLaw Ω) (c : ℝ) (f : Ω → ℝ) :
    μ.E (fun ω => c * f ω) = c * μ.E f := by
  unfold E
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

lemma E_sum {ι : Type*} (μ : FinLaw Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    μ.E (fun ω => ∑ j ∈ s, f j ω) = ∑ j ∈ s, μ.E (f j) := by
  unfold E
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma E_mono (μ : FinLaw Ω) {f g : Ω → ℝ} (h : ∀ ω, μ.w ω ≠ 0 → f ω ≤ g ω) :
    μ.E f ≤ μ.E g := by
  unfold E
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hw : μ.w ω = 0
  · simp [hw]
  · exact mul_le_mul_of_nonneg_left (h ω hw) (μ.nonneg ω)

lemma E_nonneg (μ : FinLaw Ω) {f : Ω → ℝ} (h : ∀ ω, μ.w ω ≠ 0 → 0 ≤ f ω) : 0 ≤ μ.E f := by
  have := E_mono μ (f := fun _ => (0 : ℝ)) h
  rwa [E_const] at this

/-- The probability as a sum, for any decidability instance. -/
lemma P_eq_sum (μ : FinLaw Ω) (s : Set Ω) [DecidablePred (· ∈ s)] :
    μ.P s = ∑ ω, if ω ∈ s then μ.w ω else 0 := by
  unfold P
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω ∈ s <;> simp [h]

/-- The probability is the expectation of the indicator. -/
lemma P_eq_E (μ : FinLaw Ω) (s : Set Ω) [DecidablePred (· ∈ s)] :
    μ.P s = μ.E (fun ω => if ω ∈ s then 1 else 0) := by
  rw [P_eq_sum]
  unfold E
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω ∈ s <;> simp [h]

lemma P_nonneg (μ : FinLaw Ω) (s : Set Ω) : 0 ≤ μ.P s := by
  classical
  unfold P
  exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [μ.nonneg]

lemma P_le_one (μ : FinLaw Ω) (s : Set Ω) : μ.P s ≤ 1 := by
  classical
  unfold P
  rw [← μ.sum_one]
  exact Finset.sum_le_sum fun ω _ => by split_ifs <;> simp [μ.nonneg]

/-- **Union bound.** -/
lemma P_union_le {ι : Type*} [Fintype ι] (μ : FinLaw Ω) (s : ι → Set Ω) :
    μ.P (⋃ i, s i) ≤ ∑ i, μ.P (s i) := by
  classical
  simp only [P_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ω ∈ ⋃ i, s i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
    rw [if_pos h]
    calc μ.w ω = (if ω ∈ s i then μ.w ω else 0) := by rw [if_pos hi]
      _ ≤ ∑ j, (if ω ∈ s j then μ.w ω else 0) :=
        Finset.single_le_sum (f := fun j => if ω ∈ s j then μ.w ω else 0)
          (fun j _ => by split_ifs <;> simp [μ.nonneg]) (Finset.mem_univ i)
  · rw [if_neg h]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp [μ.nonneg]

lemma P_mono (μ : FinLaw Ω) {s t : Set Ω} (h : s ⊆ t) : μ.P s ≤ μ.P t := by
  classical
  simp only [P_eq_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hs : ω ∈ s
  · rw [if_pos hs, if_pos (h hs)]
  · rw [if_neg hs]
    split_ifs <;> simp [μ.nonneg]

lemma P_union_two (μ : FinLaw Ω) (s t : Set Ω) : μ.P (s ∪ t) ≤ μ.P s + μ.P t := by
  classical
  simp only [P_eq_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hw := μ.nonneg ω
  by_cases hs : ω ∈ s <;> by_cases ht : ω ∈ t <;> simp [hs, ht, hw]

/-- **Markov's inequality.** -/
lemma markov (μ : FinLaw Ω) (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) :
    μ.P {ω | t ≤ f ω} ≤ μ.E f / t := by
  classical
  rw [P_eq_sum]
  unfold E
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [← div_eq_mul_inv]
  split_ifs with h
  · rw [le_div_iff₀ ht]
    exact mul_le_mul_of_nonneg_left h (μ.nonneg ω)
  · exact div_nonneg (mul_nonneg (μ.nonneg ω) (hf ω)) ht.le

/-- **Positive probability gives a realisation.** If the bad event has probability `< 1`, some
outcome of positive weight avoids it. This is how the probabilistic analysis selects one finite
program (in Section 5.5, a rounding that passes the root test exists). -/
lemma exists_good (μ : FinLaw Ω) (s : Set Ω) (h : μ.P s < 1) : ∃ ω, μ.w ω ≠ 0 ∧ ω ∉ s := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : μ.P s = 1 := by
    rw [P_eq_sum, ← μ.sum_one]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hw : μ.w ω = 0
    · simp [hw]
    · rw [if_pos (hcon ω hw)]
  rw [h1] at h
  exact lt_irrefl _ h

/-- Expectation under a product: the coordinates are independent. -/
lemma E_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (μ : ∀ i, FinLaw (Ω i)) (f : ∀ i, Ω i → ℝ) :
    (pi μ).E (fun ω => ∏ i, f i (ω i)) = ∏ i, (μ i).E (f i) := by
  unfold E pi
  simp only
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun ω _ => (Finset.prod_mul_distrib).symm

/-- Marginal of a product law. -/
lemma E_pi_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (μ : ∀ i, FinLaw (Ω i)) (i : ι) (g : Ω i → ℝ) :
    (pi μ).E (fun ω => g (ω i)) = (μ i).E g := by
  have h := E_pi_prod μ (Function.update (fun j (_ : Ω j) => (1 : ℝ)) i g)
  have h1 : (fun ω : ∀ j, Ω j => ∏ j, Function.update (fun j (_ : Ω j) => (1 : ℝ)) i g j (ω j)) =
      fun ω => g (ω i) := by
    funext ω
    rw [Finset.prod_eq_single i]
    · rw [Function.update_self]
    · intro j _ hj
      rw [Function.update_of_ne hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [h1] at h
  rw [h, Finset.prod_eq_single i]
  · rw [Function.update_self]
  · intro j _ hj
    rw [Function.update_of_ne hj]
    exact E_const _ 1
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Coordinates of a product law form an independent family. -/
lemma indep_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (μ : ∀ i, FinLaw (Ω i)) : (pi μ).Indep (fun i (ω : ∀ j, Ω j) => ω i) := by
  intro f
  rw [E_pi_prod]
  exact Finset.prod_congr rfl fun i _ => (E_pi_apply μ i (f i)).symm

/-- Functions of the individual members of an independent family are independent. -/
lemma Indep.comp {ι : Type*} [Fintype ι] {S T : ι → Type*} {μ : FinLaw Ω} {X : ∀ i, Ω → S i}
    (hX : μ.Indep X) (g : ∀ i, S i → T i) : μ.Indep (fun i ω => g i (X i ω)) := by
  intro f
  exact hX (fun i s => f i (g i s))

/-! ### Independence: joint law, decoupling and regrouping -/

/-- Indicator expansion of a function of finitely many values. -/
lemma sum_piFinset_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, DecidableEq (S i)] (V : ∀ i, Finset (S i)) (x : ∀ i, S i) (hx : ∀ i, x i ∈ V i)
    (φ : (∀ i, S i) → ℝ) :
    ∑ v ∈ Fintype.piFinset V, φ v * ∏ i, (if x i = v i then (1 : ℝ) else 0) = φ x := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro v _ hv
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ v i := by
      by_contra h
      push Not at h
      exact hv (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · intro hx'
    exact absurd (Fintype.mem_piFinset.2 hx) hx'

/-- The joint law of an independent family is the product of the marginals. -/
lemma Indep.E_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, DecidableEq (S i)] {μ : FinLaw Ω} {X : ∀ i, Ω → S i} (hX : μ.Indep X)
    (V : ∀ i, Finset (S i)) (hV : ∀ i ω, X i ω ∈ V i) (φ : (∀ i, S i) → ℝ) :
    μ.E (fun ω => φ (fun i => X i ω)) =
      ∑ v ∈ Fintype.piFinset V, φ v * ∏ i, μ.E (fun ω => if X i ω = v i then 1 else 0) := by
  have h1 : (fun ω => φ (fun i => X i ω)) = fun ω =>
      ∑ v ∈ Fintype.piFinset V, φ v * ∏ i, (if X i ω = v i then (1 : ℝ) else 0) := by
    funext ω
    exact (sum_piFinset_indicator V _ (fun i => hV i ω) φ).symm
  rw [h1, E_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [E_const_mul]
  congr 1
  exact hX (fun i s => if s = v i then 1 else 0)

/-- **Decoupling.** Under independence, any function of the family has the same expectation as
under independent copies (the product of `μ` with itself, one copy per member). -/
lemma Indep.E_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    {μ : FinLaw Ω} {X : ∀ i, Ω → S i} (hX : μ.Indep X) (φ : (∀ i, S i) → ℝ) :
    μ.E (fun ω => φ (fun i => X i ω)) =
      (pi (fun _ : ι => μ)).E (fun ω' => φ (fun i => X i (ω' i))) := by
  classical
  let V : ∀ i, Finset (S i) := fun i => Finset.univ.image (X i)
  have hV : ∀ i ω, X i ω ∈ V i := fun i ω => Finset.mem_image_of_mem _ (Finset.mem_univ ω)
  have hX' : (pi (fun _ : ι => μ)).Indep (fun i (ω' : ι → Ω) => X i (ω' i)) :=
    (indep_pi (fun _ : ι => μ)).comp (T := S) (fun i => X i)
  rw [hX.E_eq_sum V hV φ, hX'.E_eq_sum V (fun i ω' => hV i (ω' i)) φ]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (E_pi_apply (fun _ : ι => μ) i (fun a => if X i a = v i then 1 else 0)).symm

/-- Under a product law, functions of disjoint blocks of coordinates factor. -/
lemma E_pi_blocks {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Type*} [∀ i, Fintype (A i)] (ν : ∀ i, FinLaw (A i)) (ρ : ι → κ)
    (G : ∀ k, (∀ j : {i // ρ i = k}, A j) → ℝ) :
    (pi ν).E (fun ω => ∏ k, G k (fun j => ω j)) =
      ∏ k, (pi (fun j : {i // ρ i = k} => ν j)).E (G k) := by
  unfold E pi
  simp only
  rw [Fintype.prod_sum]
  refine Fintype.sum_bijective (fun (ω : ∀ i, A i) (k : κ) (j : {i // ρ i = k}) => ω j)
    ⟨?_, ?_⟩ _ _ ?_
  · intro ω ω' h
    funext i
    exact congr_fun (congr_fun h (ρ i)) ⟨i, rfl⟩
  · intro U
    refine ⟨fun i => U (ρ i) ⟨i, rfl⟩, ?_⟩
    funext k j
    obtain ⟨j, rfl⟩ := j
    rfl
  · intro ω
    rw [Finset.prod_mul_distrib, Fintype.prod_fiberwise ρ (fun i => (ν i).w (ω i))]

/-- Marginal of a block of coordinates under a product law. -/
lemma E_pi_block {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Type*} [∀ i, Fintype (A i)] (ν : ∀ i, FinLaw (A i)) (ρ : ι → κ) (k : κ)
    (G : (∀ j : {i // ρ i = k}, A j) → ℝ) :
    (pi ν).E (fun ω => G (fun j => ω j)) = (pi (fun j : {i // ρ i = k} => ν j)).E G := by
  have h := E_pi_blocks ν ρ
    (Function.update (fun k' (_ : ∀ j : {i // ρ i = k'}, A j) => (1 : ℝ)) k G)
  rw [Finset.prod_eq_single k, Function.update_self] at h
  · rw [← h]
    congr 1
    funext ω
    rw [Finset.prod_eq_single k]
    · rw [Function.update_self]
    · intro b _ hb
      rw [Function.update_of_ne hb]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  · intro b _ hb
    rw [Function.update_of_ne hb]
    exact E_const _ 1
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Disjoint blocks of an independent family are independent (regrouping by a map `ρ` from the
members to the blocks). Used to pass from leaf-level independence to the independence of subtree
quantities at a fixed depth. -/
lemma Indep.regroup {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {S : ι → Type*}
    {μ : FinLaw Ω} {X : ∀ i, Ω → S i} (hX : μ.Indep X) (ρ : ι → κ) {T : κ → Type*}
    (Y : ∀ k, Ω → T k) (hY : ∀ k, ∃ g : (∀ i : {i // ρ i = k}, S i) → T k,
      ∀ ω, Y k ω = g (fun i => X i ω)) : μ.Indep Y := by
  classical
  choose g hg using hY
  intro f
  have hL : μ.E (fun ω => ∏ k, f k (Y k ω)) =
      (pi (fun _ : ι => μ)).E (fun ω' => ∏ k, f k (g k (fun j => X j (ω' j)))) := by
    have h := hX.E_eq_pi (fun v => ∏ k, f k (g k (fun j => v j)))
    simp only [hg]
    exact h
  have hR : ∀ k, μ.E (fun ω => f k (Y k ω)) =
      (pi (fun _ : ι => μ)).E (fun ω' => f k (g k (fun j => X j (ω' j)))) := by
    intro k
    have h := hX.E_eq_pi (fun v => f k (g k (fun j => v j)))
    simp only [hg]
    exact h
  rw [hL, Finset.prod_congr rfl fun k _ => hR k]
  rw [E_pi_blocks (fun _ : ι => μ) ρ (fun k u => f k (g k (fun j => X j (u j))))]
  refine Finset.prod_congr rfl fun k _ => ?_
  exact (E_pi_block (fun _ : ι => μ) ρ k (fun u => f k (g k (fun j => X j (u j))))).symm

/-- Pairwise factorisation for two distinct members of an independent family. -/
lemma Indep.E_mul {ι : Type*} [Fintype ι] {S : ι → Type*} {μ : FinLaw Ω} {X : ∀ i, Ω → S i}
    (hX : μ.Indep X) {i j : ι} (hij : i ≠ j) (f : S i → ℝ) (g : S j → ℝ) :
    μ.E (fun ω => f (X i ω) * g (X j ω)) =
      μ.E (fun ω => f (X i ω)) * μ.E (fun ω => g (X j ω)) := by
  classical
  let F : ∀ k, S k → ℝ := Function.update (Function.update (fun k _ => 1) i f) j g
  have hFi : F i = f := by
    simp only [F]
    rw [Function.update_of_ne hij, Function.update_self]
  have hFj : F j = g := by
    simp only [F]
    rw [Function.update_self]
  have hFk : ∀ k, k ≠ i → k ≠ j → F k = fun _ => 1 := by
    intro k hki hkj
    simp only [F]
    rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  have h := hX F
  have h1 : (fun ω => ∏ k, F k (X k ω)) = fun ω => f (X i ω) * g (X j ω) := by
    funext ω
    rw [Finset.prod_eq_mul i j hij (fun k _ hk => by rw [hFk k hk.1 hk.2])
      (fun hi => absurd (Finset.mem_univ i) hi) (fun hj => absurd (Finset.mem_univ j) hj),
      hFi, hFj]
  rw [h1] at h
  rw [h, Finset.prod_eq_mul i j hij (fun k _ hk => by rw [hFk k hk.1 hk.2]; exact E_const _ 1)
    (fun hi => absurd (Finset.mem_univ i) hi) (fun hj => absurd (Finset.mem_univ j) hj), hFi, hFj]

/-- Law of total expectation for `bind`. -/
lemma E_bind {α β : Type*} [Fintype α] [Fintype β] (μ : FinLaw α) (κ : α → FinLaw β)
    (f : α × β → ℝ) : (bind μ κ).E f = μ.E (fun a => (κ a).E (fun b => f (a, b))) := by
  unfold E bind
  simp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma EM_bind {α β : Type*} [Fintype α] [Fintype β] {m n : Type*} (μ : FinLaw α)
    (κ : α → FinLaw β) (f : α × β → Matrix m n ℂ) :
    (bind μ κ).EM f = μ.EM (fun a => (κ a).EM (fun b => f (a, b))) := by
  unfold EM bind
  simp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [Complex.ofReal_mul, mul_smul]

lemma P_bind {α β : Type*} [Fintype α] [Fintype β] (μ : FinLaw α) (κ : α → FinLaw β)
    (s : Set (α × β)) : (bind μ κ).P s = μ.E (fun a => (κ a).P {b | (a, b) ∈ s}) := by
  classical
  simp only [P_eq_sum]
  unfold E bind
  simp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Set.mem_setOf_eq]
  split_ifs <;> simp

/-- If every conditional probability is at most `p`, so is the total probability. -/
lemma P_bind_le {α β : Type*} [Fintype α] [Fintype β] (μ : FinLaw α) (κ : α → FinLaw β)
    (s : Set (α × β)) {p : ℝ} (h : ∀ a, μ.w a ≠ 0 → (κ a).P {b | (a, b) ∈ s} ≤ p) :
    (bind μ κ).P s ≤ p := by
  rw [P_bind]
  calc μ.E (fun a => (κ a).P {b | (a, b) ∈ s}) ≤ μ.E (fun _ => p) := E_mono μ h
    _ = p := E_const μ p

lemma EM_add {m n : Type*} (μ : FinLaw Ω) (f g : Ω → Matrix m n ℂ) :
    μ.EM (f + g) = μ.EM f + μ.EM g := by
  simp [EM, smul_add, Finset.sum_add_distrib]

lemma EM_const {m n : Type*} (μ : FinLaw Ω) (A : Matrix m n ℂ) : μ.EM (fun _ => A) = A := by
  simp only [EM]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, μ.sum_one]
  simp

lemma EM_smul {m n : Type*} (μ : FinLaw Ω) (c : ℂ) (f : Ω → Matrix m n ℂ) :
    μ.EM (fun ω => c • f ω) = c • μ.EM f := by
  simp only [EM, Finset.smul_sum, smul_smul, mul_comm]

lemma EM_mul_left {l m n : Type*} [Fintype m] (μ : FinLaw Ω) (A : Matrix l m ℂ)
    (f : Ω → Matrix m n ℂ) : μ.EM (fun ω => A * f ω) = A * μ.EM f := by
  simp only [EM, Matrix.mul_sum, Matrix.mul_smul]

lemma EM_mul_right {l m n : Type*} [Fintype m] (μ : FinLaw Ω) (f : Ω → Matrix l m ℂ)
    (B : Matrix m n ℂ) : μ.EM (fun ω => f ω * B) = μ.EM f * B := by
  simp only [EM, Matrix.sum_mul, Matrix.smul_mul]

lemma EM_conjTranspose {m n : Type*} (μ : FinLaw Ω) (f : Ω → Matrix m n ℂ) :
    μ.EM (fun ω => (f ω)ᴴ) = (μ.EM f)ᴴ := by
  simp only [EM, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal]

lemma EM_sum {ι m n : Type*} (μ : FinLaw Ω) (s : Finset ι) (f : ι → Ω → Matrix m n ℂ) :
    μ.EM (fun ω => ∑ j ∈ s, f j ω) = ∑ j ∈ s, μ.EM (f j) := by
  unfold EM
  simp_rw [Finset.smul_sum]
  exact Finset.sum_comm

lemma EM_apply {m n : Type*} (μ : FinLaw Ω) (f : Ω → Matrix m n ℂ) (a : m) (b : n) :
    μ.EM f a b = μ.EC (fun ω => f ω a b) := by
  simp [EM, EC, Matrix.sum_apply, Matrix.smul_apply]

lemma EC_sum {ι : Type*} (μ : FinLaw Ω) (s : Finset ι) (f : ι → Ω → ℂ) :
    μ.EC (fun ω => ∑ j ∈ s, f j ω) = ∑ j ∈ s, μ.EC (f j) := by
  unfold EC
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma EC_re (μ : FinLaw Ω) (f : Ω → ℂ) : (μ.EC f).re = μ.E (fun ω => (f ω).re) := by
  simp [EC, E, Complex.re_sum]

lemma EC_im (μ : FinLaw Ω) (f : Ω → ℂ) : (μ.EC f).im = μ.E (fun ω => (f ω).im) := by
  simp [EC, E, Complex.im_sum]

/-- Pairwise factorisation of complex expectations for two distinct members of an independent
family. -/
lemma Indep.EC_mul {ι : Type*} [Fintype ι] {S : ι → Type*} {μ : FinLaw Ω} {X : ∀ i, Ω → S i}
    (hX : μ.Indep X) {i j : ι} (hij : i ≠ j) (u : S i → ℂ) (v : S j → ℂ) :
    μ.EC (fun ω => u (X i ω) * v (X j ω)) =
      μ.EC (fun ω => u (X i ω)) * μ.EC (fun ω => v (X j ω)) := by
  apply Complex.ext
  · rw [EC_re, Complex.mul_re, EC_re, EC_re, EC_im, EC_im]
    simp only [Complex.mul_re]
    rw [E_sub', hX.E_mul hij (fun s => (u s).re) (fun s => (v s).re),
      hX.E_mul hij (fun s => (u s).im) (fun s => (v s).im)]
  · rw [EC_im, Complex.mul_im, EC_re, EC_re, EC_im, EC_im]
    simp only [Complex.mul_im]
    rw [E_add', hX.E_mul hij (fun s => (u s).re) (fun s => (v s).im),
      hX.E_mul hij (fun s => (u s).im) (fun s => (v s).re)]

/-- Pairwise factorisation of matrix expectations for two distinct members of an independent
family: `𝔼[F(X_i) G(X_j)] = 𝔼F(X_i) 𝔼G(X_j)`. -/
lemma Indep.EM_mul {ι : Type*} [Fintype ι] {S : ι → Type*} {μ : FinLaw Ω} {X : ∀ i, Ω → S i}
    (hX : μ.Indep X) {i j : ι} (hij : i ≠ j) {l m n : Type*} [Fintype m]
    (F : S i → Matrix l m ℂ) (G : S j → Matrix m n ℂ) :
    μ.EM (fun ω => F (X i ω) * G (X j ω)) =
      μ.EM (fun ω => F (X i ω)) * μ.EM (fun ω => G (X j ω)) := by
  ext a b
  rw [EM_apply, Matrix.mul_apply]
  simp only [EM_apply, Matrix.mul_apply]
  rw [EC_sum]
  exact Finset.sum_congr rfl fun c _ => hX.EC_mul hij (fun s => F s a c) (fun s => G s c b)

end FinLaw

end Graded
