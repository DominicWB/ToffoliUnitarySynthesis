import GradedSynthesis.Sec5.Tree

/-!
# Conditioning on the pilot data above a depth: the depth split of the tree law

The fixed-error analysis of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md) conditions the law of a subtree in two ways.

* for the **leaf** contribution, the pilot data (and hence the candidates) of *all* internal nodes
  of the subtree are fixed; given them, the leaf roundings are independent with the prescribed
  product laws;
* for the terms **born at a common internal depth `j`**, only the pilot data at depths *strictly
  less than* `j` are fixed; given them, the subtrees rooted at depth `j` are independent, each
  with the law determined by its own (now fixed) prescribed target.

Both are instances of one exact factorisation of the recursive law, proved here. Consider the
children's sample `ω : Cell k → Samp k` of a node of height `k + 1`. For a gap `g ≤ k`, the nodes
at height `bh g k = k - g` sit at positions `Pos g k` (a cell at each of the `g + 1` levels in
between); the pilot data strictly above them form the top part `topOf g k ω : Top g k`, and the
subtree samples at the positions are `botOf g k ω p : Samp (k - g)`. The split is a bijection
(`joinEquiv`), and the law factorises (`kidsLaw_w_join`):

`ℙ(ω) = topW(τ) · ∏_p ℙ_{law(inp τ p)}(β p)`, for `ω = join τ β`,

where `inp g k T τ p` is the prescribed target of the node at `p` (a function of the top part only)
and `topW` is the weight of the top part. Hence every conditional statement is a statement about a
product law `FinLaw.pi` with the conditioning data fixed (`E_kidsLaw_split`, `P_kidsLaw_le`). The
leaf conditioning is the case `g = k` (the positions are the leaves, the top part is the pilot data
of all internal nodes).

This is the conditional independence used in that analysis. No independence *across* depths is
used anywhere.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec5

/-! ### Positions and top parts -/

/-- Height of the nodes at gap `g` below the children of a node of height `k + 1`. -/
abbrev bh : ℕ → ℕ → ℕ
  | 0, k => k
  | _ + 1, 0 => 0
  | g + 1, k + 1 => bh g k

lemma bh_eq (g k : ℕ) : bh g k = k - g := by
  induction g generalizing k with
  | zero => rfl
  | succ g ih =>
    cases k with
    | zero => simp [bh]
    | succ k => simp [bh, ih]

variable (sh : Shape)

/-- Positions at gap `g` below the children of a node of height `k + 1`: a cell at each of the
levels `k, k-1, …, k-g` (empty if `g > k`). -/
abbrev Pos : ℕ → ℕ → Type
  | 0, k => Cell sh k
  | _ + 1, 0 => Empty
  | g + 1, k + 1 => Cell sh (k + 1) × Pos g k

/-- The pilot data strictly above the positions at gap `g`. -/
abbrev Top : ℕ → ℕ → Type
  | 0, _ => Unit
  | _ + 1, 0 => Unit
  | g + 1, k + 1 => Cell sh (k + 1) → PIx sh k × Top g k

@[reducible] noncomputable def Pos.instFintype : (g k : ℕ) → Fintype (Pos sh g k)
  | 0, k => inferInstanceAs (Fintype (Cell sh k))
  | _ + 1, 0 => inferInstanceAs (Fintype Empty)
  | g + 1, k + 1 =>
    letI := Pos.instFintype g k
    inferInstanceAs (Fintype (Cell sh (k + 1) × Pos sh g k))

@[reducible] def Pos.instDecEq : (g k : ℕ) → DecidableEq (Pos sh g k)
  | 0, k => inferInstanceAs (DecidableEq (Cell sh k))
  | _ + 1, 0 => inferInstanceAs (DecidableEq Empty)
  | g + 1, k + 1 =>
    letI := Pos.instDecEq g k
    inferInstanceAs (DecidableEq (Cell sh (k + 1) × Pos sh g k))

@[reducible] noncomputable def Top.instFintype : (g k : ℕ) → Fintype (Top sh g k)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | _ + 1, 0 => inferInstanceAs (Fintype Unit)
  | g + 1, k + 1 =>
    letI := Top.instFintype g k
    inferInstanceAs (Fintype (Cell sh (k + 1) → PIx sh k × Top sh g k))

noncomputable instance (g k : ℕ) : Fintype (Pos sh g k) := Pos.instFintype sh g k
instance (g k : ℕ) : DecidableEq (Pos sh g k) := Pos.instDecEq sh g k
noncomputable instance (g k : ℕ) : Fintype (Top sh g k) := Top.instFintype sh g k

variable {sh}

/-- The top part of a children's sample. -/
def topOf : (g k : ℕ) → (Cell sh k → Samp sh k) → Top sh g k
  | 0, _, _ => ()
  | _ + 1, 0, _ => ()
  | g + 1, k + 1, ω => fun c => ((ω c).1, topOf g k (ω c).2)

/-- The subtree samples at the positions. -/
def botOf : (g k : ℕ) → (Cell sh k → Samp sh k) → Pos sh g k → Samp sh (bh g k)
  | 0, _, ω, c => ω c
  | _ + 1, 0, _, p => p.elim
  | g + 1, k + 1, ω, p => botOf g k (ω p.1).2 p.2

/-- Reassemble a children's sample from its top part and the subtree samples. -/
def join : (g k : ℕ) → g ≤ k → Top sh g k → (Pos sh g k → Samp sh (bh g k)) →
    (Cell sh k → Samp sh k)
  | 0, _, _, _, β => β
  | _ + 1, 0, h, _, _ => absurd h (by omega)
  | g + 1, k + 1, h, τ, β => fun c => ((τ c).1, join g k (by omega) (τ c).2 fun p => β (c, p))

lemma join_topOf_botOf : ∀ (g k : ℕ) (h : g ≤ k) (ω : Cell sh k → Samp sh k),
    join g k h (topOf g k ω) (botOf g k ω) = ω
  | 0, _, _, _ => rfl
  | _ + 1, 0, h, _ => absurd h (by omega)
  | g + 1, k + 1, h, ω => by
    funext c
    exact Prod.ext rfl (join_topOf_botOf g k (by omega) (ω c).2)

lemma topOf_join : ∀ (g k : ℕ) (h : g ≤ k) (τ : Top sh g k) (β : Pos sh g k → Samp sh (bh g k)),
    topOf g k (join g k h τ β) = τ
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, h, _, _ => absurd h (by omega)
  | g + 1, k + 1, h, τ, β => by
    funext c
    exact Prod.ext rfl (topOf_join g k (by omega) (τ c).2 _)

lemma botOf_join : ∀ (g k : ℕ) (h : g ≤ k) (τ : Top sh g k) (β : Pos sh g k → Samp sh (bh g k)),
    botOf g k (join g k h τ β) = β
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, h, _, _ => absurd h (by omega)
  | g + 1, k + 1, h, τ, β => by
    funext p
    exact congrFun (botOf_join g k (by omega) (τ p.1).2 (fun q => β (p.1, q))) p.2

/-- The depth split as an equivalence. -/
def joinEquiv (g k : ℕ) (h : g ≤ k) :
    Top sh g k × (Pos sh g k → Samp sh (bh g k)) ≃ (Cell sh k → Samp sh k) where
  toFun x := join g k h x.1 x.2
  invFun ω := (topOf g k ω, botOf g k ω)
  left_inv x := Prod.ext (topOf_join g k h x.1 x.2) (botOf_join g k h x.1 x.2)
  right_inv ω := join_topOf_botOf g k h ω

/-- Sums over children's samples split into sums over top parts and subtree samples. -/
lemma sum_join {M : Type*} [AddCommMonoid M] (g k : ℕ) (h : g ≤ k)
    (f : (Cell sh k → Samp sh k) → M) :
    ∑ ω, f ω = ∑ τ, ∑ β, f (join g k h τ β) := by
  rw [← Fintype.sum_prod_type', ← (joinEquiv g k h).sum_comp]
  rfl

/-! ### Targets and weights of the top part -/

variable (D : Data sh)

/-- The prescribed target of the node at a position, given the children's targets `T` and the top
part (a function of the top part only). -/
noncomputable def inp : (g k : ℕ) → (Cell sh k → Mat sh k) → Top sh g k → Pos sh g k →
    Mat sh (bh g k)
  | 0, _, T, _, c => T c
  | _ + 1, 0, _, _, p => p.elim
  | g + 1, k + 1, T, τ, p => inp g k (tgt D k (T p.1) (τ p.1).1) (τ p.1).2 p.2

/-- The weight of a top part. -/
noncomputable def topW : (g k : ℕ) → (Cell sh k → Mat sh k) → Top sh g k → ℝ
  | 0, _, _, _ => 1
  | _ + 1, 0, _, _ => 1
  | g + 1, k + 1, T, τ =>
    ∏ c, ((wts D k (T c)).w (τ c).1 * topW g k (tgt D k (T c) (τ c).1) (τ c).2)

lemma topW_nonneg : ∀ (g k : ℕ) (T : Cell sh k → Mat sh k) (τ : Top sh g k),
    0 ≤ topW D g k T τ
  | 0, _, _, _ => zero_le_one
  | _ + 1, 0, _, _ => zero_le_one
  | g + 1, k + 1, T, τ => Finset.prod_nonneg fun c _ =>
      mul_nonneg ((wts D k (T c)).nonneg _) (topW_nonneg g k _ _)

lemma topW_sum : ∀ (g k : ℕ) (T : Cell sh k → Mat sh k), ∑ τ, topW D g k T τ = 1
  | 0, _, _ => by simp [topW]
  | _ + 1, 0, _ => by simp [topW]
  | g + 1, k + 1, T => by
    change ∑ τ : (Cell sh (k + 1) → PIx sh k × Top sh g k),
      ∏ c, ((wts D k (T c)).w (τ c).1 * topW D g k (tgt D k (T c) (τ c).1) (τ c).2) = 1
    rw [← Fintype.prod_sum (fun c (x : PIx sh k × Top sh g k) =>
      (wts D k (T c)).w x.1 * topW D g k (tgt D k (T c) x.1) x.2)]
    refine Finset.prod_eq_one fun c _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, topW_sum g k]
    simp [(wts D k (T c)).sum_one]

/-- The conditional law of the subtree samples given the top part: a product law. -/
noncomputable def subLaw (g k : ℕ) (T : Cell sh k → Mat sh k) (τ : Top sh g k) :
    FinLaw (Pos sh g k → Samp sh (bh g k)) :=
  FinLaw.pi fun p => law D (bh g k) (inp D g k T τ p)

/-- **Depth factorisation of the law.** -/
lemma kidsLaw_w_join : ∀ (g k : ℕ) (h : g ≤ k) (T : Cell sh k → Mat sh k) (τ : Top sh g k)
    (β : Pos sh g k → Samp sh (bh g k)),
    (kidsLaw D k T).w (join g k h τ β) = topW D g k T τ * (subLaw D g k T τ).w β
  | 0, _, _, T, τ, β => by
    simp only [join, topW, one_mul]
    rfl
  | _ + 1, 0, h, _, _, _ => absurd h (by omega)
  | g + 1, k + 1, h, T, τ, β => by
    have e1 : (kidsLaw D (k + 1) T).w (join (g + 1) (k + 1) h τ β) =
        ∏ c, ((wts D k (T c)).w (τ c).1 *
          (kidsLaw D k (tgt D k (T c) (τ c).1)).w
            (join g k (by omega) (τ c).2 fun p => β (c, p))) := rfl
    rw [e1]
    simp only [kidsLaw_w_join g k (by omega)]
    have e2 : (subLaw D (g + 1) (k + 1) T τ).w β =
        ∏ c, (subLaw D g k (tgt D k (T c) (τ c).1) (τ c).2).w (fun p => β (c, p)) := by
      change ∏ q : Cell sh (k + 1) × Pos sh g k, _ = _
      rw [Fintype.prod_prod_type]
      rfl
    rw [e2]
    change _ = (∏ c, ((wts D k (T c)).w (τ c).1 *
      topW D g k (tgt D k (T c) (τ c).1) (τ c).2)) * _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    ring

/-- Expectations split along the depth factorisation. -/
lemma E_kidsLaw_split (g k : ℕ) (h : g ≤ k) (T : Cell sh k → Mat sh k)
    (f : (Cell sh k → Samp sh k) → ℝ) :
    (kidsLaw D k T).E f =
      ∑ τ, topW D g k T τ * (subLaw D g k T τ).E (fun β => f (join g k h τ β)) := by
  unfold FinLaw.E
  rw [sum_join g k h]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [kidsLaw_w_join D g k h]
  ring

/-- Probabilities split along the depth factorisation. -/
lemma P_kidsLaw_split (g k : ℕ) (h : g ≤ k) (T : Cell sh k → Mat sh k)
    (S : Set (Cell sh k → Samp sh k)) :
    (kidsLaw D k T).P S =
      ∑ τ, topW D g k T τ * (subLaw D g k T τ).P {β | join g k h τ β ∈ S} := by
  classical
  rw [FinLaw.P_eq_E, E_kidsLaw_split D g k h]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [FinLaw.P_eq_E]
  rfl

/-- **A conditional bound averages**: if, for every top part, the conditional probability of `S`
is at most `ε`, then so is its probability. -/
lemma P_kidsLaw_le (g k : ℕ) (h : g ≤ k) (T : Cell sh k → Mat sh k)
    (S : Set (Cell sh k → Samp sh k)) {ε : ℝ}
    (hS : ∀ τ, (subLaw D g k T τ).P {β | join g k h τ β ∈ S} ≤ ε) :
    (kidsLaw D k T).P S ≤ ε := by
  rw [P_kidsLaw_split D g k h]
  calc ∑ τ, topW D g k T τ * (subLaw D g k T τ).P {β | join g k h τ β ∈ S}
      ≤ ∑ τ, topW D g k T τ * ε :=
        Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hS τ) (topW_nonneg D g k T τ)
    _ = ε := by rw [← Finset.sum_mul, topW_sum, one_mul]

end Graded.Sec5
