import GradedSynthesis.Haar.Axioms
import Mathlib.Analysis.Matrix.PosDef

/-!
# Balanced polynomials and the design transfer

These serve the balancing lemma of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md).

A *balanced polynomial* in the entries of a matrix `V` is a finite combination of monomials
`∏ V e.1 e.2 · conj (∏ V e'.1 e'.2)` with as many plain as conjugated factors. `IsBP t B f` says
that `f` is such a polynomial of degree at most `t` with coefficient absolute sum at most `B`;
`IsBPM t c A` says the same entrywise for a matrix-valued function, with row and column sums of
the entry bounds at most `c`.

**Design transfer** (`design_transfer`): if a finite law of unitaries is a relative
`ε`-approximate `t`-design (`RelDesign`), the expectation of every balanced polynomial of degree at
most `t` differs from its Haar expectation by at most `ε z^t B`. Degree-`t` monomials are entries
of the Choi matrices; the positive semidefinite `2 × 2` minors of the two order relations bound
their difference by `ε`; lower degrees are padded with the column identities `∑ₓ |V_{x y}|² = 1`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

set_option synthInstance.maxSize 2048
set_option linter.unusedSectionVars false

namespace Graded.BP

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### Monomials -/

/-- The monomial `∏ V e.1 e.2` of a list of entry positions. -/
def mono (V : Matrix I I ℂ) (l : List (I × I)) : ℂ := (l.map fun e => V e.1 e.2).prod

@[simp] lemma mono_nil (V : Matrix I I ℂ) : mono V [] = 1 := rfl

lemma mono_cons (V : Matrix I I ℂ) (e : I × I) (l : List (I × I)) :
    mono V (e :: l) = V e.1 e.2 * mono V l := by simp [mono]

lemma mono_append (V : Matrix I I ℂ) (l l' : List (I × I)) :
    mono V (l ++ l') = mono V l * mono V l' := by simp [mono, List.prod_append]

lemma continuous_mono (l : List (I × I)) : Continuous fun V : Matrix I I ℂ => mono V l := by
  induction l with
  | nil => simp only [mono_nil]; exact continuous_const
  | cons e l ih =>
    simp only [mono_cons]
    exact (continuous_id.matrix_elem e.1 e.2).mul ih

lemma norm_mono_le_one {V : Matrix I I ℂ} (hV : V ∈ Matrix.unitaryGroup I ℂ) (l : List (I × I)) :
    ‖mono V l‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [mono_cons, norm_mul]
    exact mul_le_one₀ (entry_norm_bound_of_unitary hV e.1 e.2) (norm_nonneg _) ih

/-! ### Balanced polynomials -/

/-- `f` is a balanced polynomial of degree at most `t` with coefficient sum at most `B`. -/
def IsBP (t : ℕ) (B : ℝ) (f : Matrix I I ℂ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (l l' : ι → List (I × I)),
    (∀ x, (l x).length = (l' x).length ∧ (l x).length ≤ t) ∧ (∑ x, ‖c x‖ ≤ B) ∧
    ∀ V, f V = ∑ x, c x * (mono V (l x) * star (mono V (l' x)))

namespace IsBP

variable {t t' : ℕ} {B B' : ℝ} {f g : Matrix I I ℂ → ℂ}

lemma nonneg (hf : IsBP t B f) : 0 ≤ B := by
  obtain ⟨ι, _, c, l, l', -, hB, -⟩ := hf
  exact (Finset.sum_nonneg fun x _ => norm_nonneg (c x)).trans hB

lemma mono' (hf : IsBP t B f) (ht : t ≤ t') (hB : B ≤ B') : IsBP t' B' f := by
  obtain ⟨ι, hι, c, l, l', hl, hcB, hf⟩ := hf
  exact ⟨ι, hι, c, l, l', fun x => ⟨(hl x).1, (hl x).2.trans ht⟩, hcB.trans hB, hf⟩

lemma congr (hf : IsBP t B f) (h : ∀ V, f V = g V) : IsBP t B g := by
  obtain ⟨ι, hι, c, l, l', hl, hcB, hf⟩ := hf
  exact ⟨ι, hι, c, l, l', hl, hcB, fun V => (h V).symm.trans (hf V)⟩

lemma const (a : ℂ) : IsBP (I := I) 0 ‖a‖ (fun _ => a) :=
  ⟨Unit, inferInstance, fun _ => a, fun _ => [], fun _ => [], fun _ => ⟨rfl, le_rfl⟩,
    by simp, fun V => by simp⟩

lemma zero : IsBP (I := I) 0 0 (fun _ => 0) :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => [], fun _ => [], fun x => x.elim, by simp,
    fun V => by simp⟩

lemma add (hf : IsBP t B f) (hg : IsBP t B' g) : IsBP t (B + B') (fun V => f V + g V) := by
  obtain ⟨ι, hι, c, l, l', hl, hcB, hf⟩ := hf
  obtain ⟨κ, hκ, d, m, m', hm, hdB, hg⟩ := hg
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim c d, Sum.elim l m, Sum.elim l' m', ?_, ?_, ?_⟩
  · rintro (x | x)
    · exact hl x
    · exact hm x
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    linarith
  · intro V
    show f V + g V = _
    rw [Fintype.sum_sum_type, hf, hg]
    rfl

lemma smul (a : ℂ) (hf : IsBP t B f) : IsBP t (‖a‖ * B) (fun V => a * f V) := by
  obtain ⟨ι, hι, c, l, l', hl, hcB, hf⟩ := hf
  refine ⟨ι, hι, fun x => a * c x, l, l', hl, ?_, ?_⟩
  · simp only [norm_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hcB (norm_nonneg a)
  · intro V
    show a * f V = _
    rw [hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

lemma neg (hf : IsBP t B f) : IsBP t B (fun V => -f V) := by
  have := hf.smul (-1)
  simp only [norm_neg, norm_one, one_mul] at this
  exact this.congr fun V => by ring

lemma sub (hf : IsBP t B f) (hg : IsBP t B' g) : IsBP t (B + B') (fun V => f V - g V) :=
  (hf.add hg.neg).congr fun V => by ring

lemma mul (hf : IsBP t B f) (hg : IsBP t' B' g) :
    IsBP (t + t') (B * B') (fun V => f V * g V) := by
  have hB0 := hf.nonneg
  obtain ⟨ι, hι, c, l, l', hl, hcB, hf⟩ := hf
  obtain ⟨κ, hκ, d, m, m', hm, hdB, hg⟩ := hg
  refine ⟨ι × κ, inferInstance, fun p => c p.1 * d p.2, fun p => l p.1 ++ m p.2,
    fun p => l' p.1 ++ m' p.2, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩
    simp only [List.length_append]
    exact ⟨by rw [(hl x).1, (hm y).1], add_le_add (hl x).2 (hm y).2⟩
  · calc ∑ p : ι × κ, ‖c p.1 * d p.2‖ = (∑ x, ‖c x‖) * (∑ y, ‖d y‖) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => norm_mul _ _
      _ ≤ B * B' := mul_le_mul hcB hdB (Finset.sum_nonneg fun _ _ => norm_nonneg _) hB0
  · intro V
    show f V * g V = _
    rw [hf, hg, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [mono_append, star_mul']
    ring

lemma star' (hf : IsBP t B f) : IsBP t B (fun V => star (f V)) := by
  obtain ⟨ι, hι, c, l, l', hl, hcB, hf⟩ := hf
  refine ⟨ι, hι, fun x => star (c x), l', l, fun x => ⟨(hl x).1.symm, (hl x).1 ▸ (hl x).2⟩,
    by simpa using hcB, fun V => ?_⟩
  show star (f V) = _
  rw [hf, star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [star_mul', star_star]
  ring

lemma sum {κ : Type*} (s : Finset κ) {F : κ → Matrix I I ℂ → ℂ} {Bs : κ → ℝ}
    (h : ∀ i ∈ s, IsBP t (Bs i) (F i)) : IsBP t (∑ i ∈ s, Bs i) (fun V => ∑ i ∈ s, F i V) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (I := I)).mono' (Nat.zero_le t) le_rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun V => by rw [Finset.sum_insert ha]

lemma pow (hf : IsBP t B f) (k : ℕ) : IsBP (k * t) (B ^ k) (fun V => f V ^ k) := by
  induction k with
  | zero => simpa using (const (I := I) 1)
  | succ k ih =>
    have := ih.mul hf
    refine (this.mono' (by rw [Nat.succ_mul]) (by rw [pow_succ])).congr fun V => ?_
    rw [pow_succ]

lemma continuous (hf : IsBP t B f) : Continuous f := by
  obtain ⟨ι, hι, c, l, l', -, -, hf⟩ := hf
  have : f = fun V => ∑ x, c x * (mono V (l x) * star (mono V (l' x))) := funext hf
  rw [this]
  exact continuous_finsetSum _ fun x _ =>
    continuous_const.mul ((continuous_mono _).mul (continuous_mono _).star)

/-- An entry of the conjugated matrix `V H Vᴴ` is balanced of degree one. -/
lemma conjEntry (H : Matrix I I ℂ) (i j : I) :
    IsBP (I := I) 1 (∑ k, ∑ l, ‖H k l‖) (fun V => (V * H * Vᴴ) i j) := by
  refine ⟨I × I, inferInstance, fun p => H p.1 p.2, fun p => [(i, p.1)], fun p => [(j, p.2)],
    fun p => ⟨rfl, le_rfl⟩, by rw [Fintype.sum_prod_type], fun V => ?_⟩
  show (V * H * Vᴴ) i j = _
  rw [Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mono_cons, mono_nil, mul_one,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Relabelling the indices keeps a balanced polynomial balanced. -/
lemma reindex {J : Type} [Fintype J] [DecidableEq J] (σ : J ≃ I) (hf : IsBP t B f) :
    IsBP (I := J) t B (fun U => f (Matrix.reindex σ σ U)) := by
  obtain ⟨ι, hι, c, l, l', hl, hcB, hf⟩ := hf
  let φ : I × I → J × J := fun e => (σ.symm e.1, σ.symm e.2)
  have hm : ∀ (U : Matrix J J ℂ) (L : List (I × I)),
      mono (Matrix.reindex σ σ U) L = mono U (L.map φ) := by
    intro U L
    induction L with
    | nil => rfl
    | cons e L ih =>
      rw [mono_cons, List.map_cons, mono_cons, ih]
      rfl
  refine ⟨ι, hι, c, fun x => (l x).map φ, fun x => (l' x).map φ, fun x => ?_, hcB, fun U => ?_⟩
  · simp only [List.length_map]; exact hl x
  · show f (Matrix.reindex σ σ U) = _
    rw [hf]
    simp only [hm]

end IsBP

/-! ### Matrix-valued balanced polynomials -/

/-- Entrywise balanced polynomials whose coefficient bounds have row and column sums at most `c`. -/
def IsBPM {n : Type*} [Fintype n] (t : ℕ) (c : ℝ) (A : Matrix I I ℂ → Matrix n n ℂ) : Prop :=
  0 ≤ c ∧ ∃ β : n → n → ℝ, (∀ i j, IsBP t (β i j) (fun V => A V i j)) ∧
    (∀ i, ∑ j, β i j ≤ c) ∧ (∀ j, ∑ i, β i j ≤ c)

namespace IsBPM

variable {n : Type*} [Fintype n] [DecidableEq n] {t t' : ℕ} {c c' : ℝ}
  {A B : Matrix I I ℂ → Matrix n n ℂ}

lemma nonneg (hA : IsBPM t c A) : 0 ≤ c := hA.1

lemma entry (hA : IsBPM t c A) (i j : n) : IsBP t c (fun V => A V i j) := by
  obtain ⟨hc, β, hβ, hrow, -⟩ := hA
  refine (hβ i j).mono' le_rfl ((?_ : β i j ≤ ∑ j', β i j').trans (hrow i))
  exact Finset.single_le_sum (f := fun j' => β i j') (fun j' _ => (hβ i j').nonneg)
    (Finset.mem_univ j)

lemma mono' (hA : IsBPM t c A) (ht : t ≤ t') (hc : c ≤ c') : IsBPM t' c' A := by
  obtain ⟨hc0, β, hβ, hrow, hcol⟩ := hA
  exact ⟨hc0.trans hc, β, fun i j => (hβ i j).mono' ht le_rfl, fun i => (hrow i).trans hc,
    fun j => (hcol j).trans hc⟩

lemma congr (hA : IsBPM t c A) (h : ∀ V, A V = B V) : IsBPM t c B := by
  obtain ⟨hc0, β, hβ, hrow, hcol⟩ := hA
  exact ⟨hc0, β, fun i j => (hβ i j).congr fun V => by rw [h V], hrow, hcol⟩

lemma zero : IsBPM (I := I) (n := n) 0 0 (fun _ => 0) :=
  ⟨le_rfl, fun _ _ => 0, fun i j => (IsBP.zero (I := I)).congr fun V => by simp,
    fun i => by simp, fun j => by simp⟩

lemma one : IsBPM (I := I) (n := n) 0 1 (fun _ => 1) := by
  refine ⟨zero_le_one, fun i j => if i = j then 1 else 0, fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · by_cases hij : i = j
    · subst hij
      exact ((IsBP.const (I := I) 1).congr fun V => by simp).mono' le_rfl (by simp)
    · exact ((IsBP.zero (I := I)).congr fun V => by simp [Matrix.one_apply_ne hij]).mono' le_rfl
        (by simp [hij])
  · simp
  · simp

lemma add (hA : IsBPM t c A) (hB : IsBPM t c' B) : IsBPM t (c + c') (fun V => A V + B V) := by
  obtain ⟨hc0, β, hβ, hrow, hcol⟩ := hA
  obtain ⟨hc0', β', hβ', hrow', hcol'⟩ := hB
  refine ⟨add_nonneg hc0 hc0', fun i j => β i j + β' i j, fun i j => ((hβ i j).add (hβ' i j)).congr
    fun V => by simp, fun i => ?_, fun j => ?_⟩
  · rw [Finset.sum_add_distrib]; exact add_le_add (hrow i) (hrow' i)
  · rw [Finset.sum_add_distrib]; exact add_le_add (hcol j) (hcol' j)

lemma smul (a : ℂ) (hA : IsBPM t c A) : IsBPM t (‖a‖ * c) (fun V => a • A V) := by
  obtain ⟨hc0, β, hβ, hrow, hcol⟩ := hA
  refine ⟨mul_nonneg (norm_nonneg a) hc0, fun i j => ‖a‖ * β i j,
    fun i j => ((hβ i j).smul a).congr fun V => by simp, fun i => ?_, fun j => ?_⟩
  · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow i) (norm_nonneg a)
  · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hcol j) (norm_nonneg a)

lemma neg (hA : IsBPM t c A) : IsBPM t c (fun V => -A V) := by
  have := hA.smul (-1)
  simp only [norm_neg, norm_one, one_mul, neg_one_smul] at this
  exact this

lemma sub (hA : IsBPM t c A) (hB : IsBPM t c' B) : IsBPM t (c + c') (fun V => A V - B V) :=
  (hA.add hB.neg).congr fun V => by rw [sub_eq_add_neg]

lemma mul (hA : IsBPM t c A) (hB : IsBPM t' c' B) :
    IsBPM (t + t') (c * c') (fun V => A V * B V) := by
  obtain ⟨hc0, β, hβ, hrow, hcol⟩ := hA
  obtain ⟨hc0', β', hβ', hrow', hcol'⟩ := hB
  have hβ0 : ∀ i j, 0 ≤ β i j := fun i j => (hβ i j).nonneg
  have hβ0' : ∀ i j, 0 ≤ β' i j := fun i j => (hβ' i j).nonneg
  refine ⟨mul_nonneg hc0 hc0', fun i k => ∑ j, β i j * β' j k, fun i k => ?_, fun i => ?_,
    fun k => ?_⟩
  · exact (IsBP.sum Finset.univ fun j _ => (hβ i j).mul (hβ' j k)).congr fun V => by
      show _ = (A V * B V) i k
      rw [Matrix.mul_apply]
  · rw [Finset.sum_comm]
    calc ∑ j, ∑ k, β i j * β' j k = ∑ j, β i j * ∑ k, β' j k := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ j, β i j * c' :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrow' j) (hβ0 i j)
      _ = (∑ j, β i j) * c' := by rw [Finset.sum_mul]
      _ ≤ c * c' := mul_le_mul_of_nonneg_right (hrow i) hc0'
  · calc ∑ i, ∑ j, β i j * β' j k = ∑ j, (∑ i, β i j) * β' j k := by
          rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      _ ≤ ∑ j, c * β' j k :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (hβ0' j k)
      _ = c * ∑ j, β' j k := by rw [Finset.mul_sum]
      _ ≤ c * c' := mul_le_mul_of_nonneg_left (hcol' k) hc0

lemma sum {κ : Type*} (s : Finset κ) {As : κ → Matrix I I ℂ → Matrix n n ℂ} {cs : κ → ℝ}
    (h : ∀ i ∈ s, IsBPM t (cs i) (As i)) :
    IsBPM t (∑ i ∈ s, cs i) (fun V => ∑ i ∈ s, As i V) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (I := I) (n := n)).mono' (Nat.zero_le t) le_rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun V => by rw [Finset.sum_insert ha]

lemma conjTranspose (hA : IsBPM t c A) : IsBPM t c (fun V => (A V)ᴴ) := by
  obtain ⟨hc0, β, hβ, hrow, hcol⟩ := hA
  exact ⟨hc0, fun i j => β j i, fun i j => (hβ j i).star'.congr fun V => by
    simp [Matrix.conjTranspose_apply], hcol, hrow⟩

/-- Masking entries (e.g. colour parts). -/
lemma mask (p : n → n → Prop) [∀ i j, Decidable (p i j)] (hA : IsBPM t c A) :
    IsBPM t c (fun V => Matrix.of fun i j => if p i j then A V i j else 0) := by
  obtain ⟨hc0, β, hβ, hrow, hcol⟩ := hA
  have hβ0 : ∀ i j, 0 ≤ β i j := fun i j => (hβ i j).nonneg
  refine ⟨hc0, fun i j => if p i j then β i j else 0, fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · by_cases hp : p i j
    · simpa [hp] using hβ i j
    · simpa [hp] using (IsBP.zero (I := I)).mono' (Nat.zero_le t) le_rfl
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hrow i)
    show (if p i j then β i j else 0) ≤ β i j
    split_ifs
    · exact le_rfl
    · exact hβ0 i j
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hcol j)
    show (if p i j then β i j else 0) ≤ β i j
    split_ifs
    · exact le_rfl
    · exact hβ0 i j

lemma trace (hA : IsBPM t c A) :
    IsBP t ((Fintype.card n : ℝ) * c) (fun V => (A V).trace) := by
  have := IsBP.sum Finset.univ fun i _ => hA.entry i i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  exact this.congr fun V => rfl

/-- Restriction to a block given by injective index maps. -/
lemma submatrix {J : Type*} [Fintype J] (e₁ e₂ : J → n) (h₁ : Function.Injective e₁)
    (h₂ : Function.Injective e₂) (hA : IsBPM t c A) :
    IsBPM t c (fun V => (A V).submatrix e₁ e₂) := by
  classical
  obtain ⟨hc0, β, hβ, hrow, hcol⟩ := hA
  have hβ0 : ∀ i j, 0 ≤ β i j := fun i j => (hβ i j).nonneg
  refine ⟨hc0, fun i j => β (e₁ i) (e₂ j), fun i j => (hβ _ _).congr fun V => rfl,
    fun i => ?_, fun j => ?_⟩
  · refine le_trans ?_ (hrow (e₁ i))
    show ∑ j, β (e₁ i) (e₂ j) ≤ _
    rw [← Finset.sum_image (f := fun j' => β (e₁ i) j') (fun x _ y _ h => h₂ h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ => hβ0 _ _
  · refine le_trans ?_ (hcol (e₂ j))
    show ∑ i, β (e₁ i) (e₂ j) ≤ _
    rw [← Finset.sum_image (f := fun i' => β i' (e₂ j)) (fun x _ y _ h => h₁ h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => hβ0 _ _

/-- The squared Frobenius norm `∑ |A_ij|²` of a balanced matrix polynomial. -/
lemma sumSq (hA : IsBPM t c A) :
    IsBP (t + t) ((Fintype.card n : ℝ) * c ^ 2)
      (fun V => ∑ i, ∑ j, A V i j * star (A V i j)) := by
  obtain ⟨hc0, β, hβ, hrow, hcol⟩ := hA
  have hβ0 : ∀ i j, 0 ≤ β i j := fun i j => (hβ i j).nonneg
  have h := IsBP.sum Finset.univ fun i _ =>
    IsBP.sum Finset.univ fun j _ => (hβ i j).mul (hβ i j).star'
  refine h.mono' le_rfl ?_
  calc ∑ i, ∑ j, β i j * β i j ≤ ∑ i : n, c * c := Finset.sum_le_sum fun i _ => by
        calc ∑ j, β i j * β i j ≤ ∑ j, β i j * c := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (le_trans (Finset.single_le_sum
                (f := fun j' => β i j') (fun j' _ => hβ0 i j') (Finset.mem_univ j)) (hrow i))
                (hβ0 i j)
          _ = (∑ j, β i j) * c := by rw [Finset.sum_mul]
          _ ≤ c * c := mul_le_mul_of_nonneg_right (hrow i) hc0
    _ = Fintype.card n * c ^ 2 := by simp [sq]

end IsBPM

/-! ### The design transfer -/

section Design

lemma mul_single_mul_conjT_apply {m : Type*} [Fintype m] [DecidableEq m] (A B : Matrix m m ℂ)
    (a b i j : m) :
    (A * (Matrix.single a b (1 : ℂ) : Matrix m m ℂ) * Bᴴ) i j = A i a * star (B j b) := by
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- The `2 × 2` minors of a positive semidefinite matrix: `|A_pq|² ≤ A_pp A_qq`. -/
lemma psd_entry_sq_le {N : Type*} [Fintype N] [DecidableEq N] {A : Matrix N N ℂ}
    (hA : A.PosSemidef) (p q : N) : ‖A p q‖ ^ 2 ≤ (A p p).re * (A q q).re := by
  have hdet := (hA.submatrix ![p, q]).det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hH := hA.isHermitian
  have hqp : A q p = star (A p q) := (hH.apply q p).symm
  have hpp : (A p p).im = 0 := by
    have := hH.apply p p
    rw [Complex.star_def, Complex.conj_eq_iff_im] at this
    exact this
  have hqq : (A q q).im = 0 := by
    have := hH.apply q q
    rw [Complex.star_def, Complex.conj_eq_iff_im] at this
    exact this
  rw [hqp, Complex.star_def, Complex.mul_conj] at hdet
  have := (Complex.nonneg_iff.mp hdet).1
  simp only [Complex.sub_re, Complex.mul_re, hpp, hqq, mul_zero, sub_zero, Complex.ofReal_re]
    at this
  rw [Complex.normSq_eq_norm_sq] at this
  linarith

lemma choi_twirl_apply {Ω : Type} [Fintype Ω] (μ : FinLaw Ω) (V : Ω → Matrix I I ℂ) (t : ℕ)
    (p q : (Fin t → I) × (Fin t → I)) :
    choi (twirl μ V t) p q =
      μ.EC (fun ω => tensPow t (V ω) p.2 p.1 * star (tensPow t (V ω) q.2 q.1)) := by
  simp only [choi, twirl, Matrix.of_apply, FinLaw.EM, FinLaw.EC, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, mul_single_mul_conjT_apply]

lemma choi_haarTwirl_apply (μH : Measure (UGrp I)) (t : ℕ) (p q : (Fin t → I) × (Fin t → I)) :
    choi (haarTwirl μH t) p q =
      ∫ U : UGrp I, tensPow t (U : Matrix I I ℂ) p.2 p.1 *
        star (tensPow t (U : Matrix I I ℂ) q.2 q.1) ∂μH := by
  simp only [choi, haarTwirl, Matrix.of_apply, mul_single_mul_conjT_apply]

lemma continuous_tensPow_apply (t : ℕ) (a b : Fin t → I) :
    Continuous fun V : Matrix I I ℂ => tensPow t V a b := by
  simp only [tensPow, Matrix.of_apply]
  exact continuous_finset_prod _ fun s _ => continuous_id.matrix_elem _ _

lemma norm_tensPow_apply_le {V : Matrix I I ℂ} (hV : V ∈ Matrix.unitaryGroup I ℂ) (t : ℕ)
    (a b : Fin t → I) : ‖tensPow t V a b‖ ≤ 1 := by
  simp only [tensPow, Matrix.of_apply, norm_prod]
  exact Finset.prod_le_one (fun s _ => norm_nonneg _)
    fun s _ => entry_norm_bound_of_unitary hV _ _

/-- Continuous functions on the compact group are integrable. -/
lemma integrable_of_continuous {E : Type*} [NormedAddCommGroup E] {f : UGrp I → E}
    (hf : Continuous f) (μ : Measure (UGrp I)) [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- **Design error for degree-`t` monomials.** -/
lemma design_mono {Ω : Type} [Fintype Ω] (μ : FinLaw Ω) (V : Ω → Matrix I I ℂ)
    (μH : Measure (UGrp I)) [IsProbabilityMeasure μH] {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hD : RelDesign μ V μH t ε) (p q : (Fin t → I) × (Fin t → I)) :
    ‖μ.EC (fun ω => tensPow t (V ω) p.2 p.1 * star (tensPow t (V ω) q.2 q.1)) -
      ∫ U : UGrp I, tensPow t (U : Matrix I I ℂ) p.2 p.1 *
        star (tensPow t (U : Matrix I I ℂ) q.2 q.1) ∂μH‖ ≤ ε := by
  rw [← choi_twirl_apply, ← choi_haarTwirl_apply]
  set Cμ := choi (twirl μ V t)
  set CH := choi (haarTwirl μH t)
  obtain ⟨hA, hB⟩ := hD
  set A := Cμ - ((1 - ε : ℝ) : ℂ) • CH with hAdef
  set B := ((1 + ε : ℝ) : ℂ) • CH - Cμ with hBdef
  have hdiag : ∀ r : (Fin t → I) × (Fin t → I), (CH r r).re ≤ 1 := by
    intro r
    set g : UGrp I → ℝ := fun U => Complex.normSq (tensPow t (U : Matrix I I ℂ) r.2 r.1) with hg
    have hCH : CH r r = ∫ U : UGrp I, ((g U : ℝ) : ℂ) ∂μH := by
      simp only [CH]
      rw [choi_haarTwirl_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      simp only [g, Complex.star_def, Complex.mul_conj]
    rw [hCH, integral_complex_ofReal, Complex.ofReal_re]
    have hint : Integrable g μH :=
      integrable_of_continuous (Complex.continuous_normSq.comp
        ((continuous_tensPow_apply t r.2 r.1).comp continuous_subtype_val)) μH
    calc ∫ U : UGrp I, g U ∂μH
        ≤ ∫ _U : UGrp I, (1 : ℝ) ∂μH := by
          refine integral_mono hint (integrable_const _) fun U => ?_
          simp only [g]
          rw [Complex.normSq_eq_norm_sq]
          have := norm_tensPow_apply_le U.2 t r.2 r.1
          have h0 := norm_nonneg (tensPow t (U : Matrix I I ℂ) r.2 r.1)
          nlinarith
      _ = 1 := by simp
  have hAB : Cμ p q - CH p q = (A p q - B p q) / 2 := by
    simp only [A, B, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hApB : ∀ r, (A r r).re + (B r r).re = 2 * ε * (CH r r).re := by
    intro r
    simp only [A, B, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hA0 : ∀ r, 0 ≤ (A r r).re := fun r => (Complex.nonneg_iff.mp hA.diag_nonneg).1
  have hB0 : ∀ r, 0 ≤ (B r r).re := fun r => (Complex.nonneg_iff.mp hB.diag_nonneg).1
  have h1 := psd_entry_sq_le hA p q
  have h2 := psd_entry_sq_le hB p q
  set x := (A p p).re
  set y := (A q q).re
  set u := (B p p).re
  set v := (B q q).re
  set α := ‖A p q‖
  set β := ‖B p q‖
  have hx := hA0 p
  have hy := hA0 q
  have hu := hB0 p
  have hv := hB0 q
  have hα : 0 ≤ α := norm_nonneg _
  have hβ : 0 ≤ β := norm_nonneg _
  have hxu : x + u ≤ 2 * ε := by
    rw [hApB p]; nlinarith [hdiag p]
  have hyv : y + v ≤ 2 * ε := by
    rw [hApB q]; nlinarith [hdiag q]
  have h3 : (α * β) ^ 2 ≤ (x * v) * (u * y) := by
    calc (α * β) ^ 2 = α ^ 2 * β ^ 2 := by ring
      _ ≤ (x * y) * (u * v) := mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hx hy)
      _ = (x * v) * (u * y) := by ring
  have h4 : 2 * (α * β) ≤ x * v + u * y := by
    have hxv : 0 ≤ x * v := mul_nonneg hx hv
    have huy : 0 ≤ u * y := mul_nonneg hu hy
    nlinarith [sq_nonneg (x * v - u * y), mul_nonneg hα hβ]
  have h5 : (α + β) ^ 2 ≤ (2 * ε) ^ 2 := by
    calc (α + β) ^ 2 = α ^ 2 + β ^ 2 + 2 * (α * β) := by ring
      _ ≤ x * y + u * v + (x * v + u * y) := by linarith
      _ = (x + u) * (y + v) := by ring
      _ ≤ (2 * ε) * (2 * ε) := mul_le_mul hxu hyv (by linarith) (by linarith)
      _ = (2 * ε) ^ 2 := by ring
  have h6 : α + β ≤ 2 * ε := by nlinarith
  rw [hAB, norm_div]
  have h7 : ‖A p q - B p q‖ ≤ α + β := norm_sub_le _ _
  rw [show ‖(2 : ℂ)‖ = 2 by simp]
  linarith

lemma mono_eq_tensPow (V : Matrix I I ℂ) (L : List (I × I)) {t : ℕ} (h : L.length = t) :
    mono V L = tensPow t V (fun s => (L.get (Fin.cast h.symm s)).1)
      (fun s => (L.get (Fin.cast h.symm s)).2) := by
  subst h
  simp only [tensPow, Matrix.of_apply, mono]
  conv_lhs => rw [← List.ofFn_get L]
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

/-- Design error for monomials given as lists of length `t`. -/
lemma design_mono_list {Ω : Type} [Fintype Ω] (μ : FinLaw Ω) (V : Ω → Matrix I I ℂ)
    (μH : Measure (UGrp I)) [IsProbabilityMeasure μH] {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hD : RelDesign μ V μH t ε) (L L' : List (I × I)) (hL : L.length = t) (hL' : L'.length = t) :
    ‖μ.EC (fun ω => mono (V ω) L * star (mono (V ω) L')) -
      ∫ U : UGrp I, mono (U : Matrix I I ℂ) L * star (mono (U : Matrix I I ℂ) L') ∂μH‖ ≤ ε := by
  have := design_mono μ V μH hε hD
    ((fun s => (L.get (Fin.cast hL.symm s)).2), (fun s => (L.get (Fin.cast hL.symm s)).1))
    ((fun s => (L'.get (Fin.cast hL'.symm s)).2), (fun s => (L'.get (Fin.cast hL'.symm s)).1))
  simp only [← mono_eq_tensPow _ L hL, ← mono_eq_tensPow _ L' hL'] at this
  exact this

/-- The padding list `[(x 0, y₀), …, (x (k-1), y₀)]`. -/
def padL (y₀ : I) {k : ℕ} (x : Fin k → I) : List (I × I) := List.ofFn fun s => (x s, y₀)

lemma padL_length (y₀ : I) {k : ℕ} (x : Fin k → I) : (padL y₀ x).length = k := by
  simp [padL]

lemma pad_sum {V : Matrix I I ℂ} (hV : V ∈ Matrix.unitaryGroup I ℂ) (y₀ : I) (k : ℕ) :
    ∑ x : Fin k → I, mono V (padL y₀ x) * star (mono V (padL y₀ x)) = 1 := by
  have hcol : ∑ i, V i y₀ * (starRingEnd ℂ) (V i y₀) = 1 := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hV) y₀) y₀
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.star_apply, mul_comm]
    rfl
  have hm : ∀ x : Fin k → I, mono V (padL y₀ x) = ∏ s, V (x s) y₀ := by
    intro x
    simp only [padL, mono, List.map_ofFn, List.prod_ofFn, Function.comp_def]
  simp only [hm, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset I))
    (fun _ i => V i y₀ * star (V i y₀))]
  rw [Finset.prod_const]
  simp only [Complex.star_def, hcol, one_pow]

lemma mono_pad {V : Matrix I I ℂ} (hV : V ∈ Matrix.unitaryGroup I ℂ) (y₀ : I) (k : ℕ)
    (L L' : List (I × I)) :
    mono V L * star (mono V L') =
      ∑ x : Fin k → I, mono V (L ++ padL y₀ x) * star (mono V (L' ++ padL y₀ x)) := by
  have h := pad_sum hV y₀ k
  calc mono V L * star (mono V L') = mono V L * star (mono V L') * 1 := (mul_one _).symm
    _ = _ := by
      rw [← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [mono_append, star_mul']
      ring

lemma EC_const_mul {Ω : Type} [Fintype Ω] (μ : FinLaw Ω) (a : ℂ) (f : Ω → ℂ) :
    μ.EC (fun ω => a * f ω) = a * μ.EC f := by
  simp only [FinLaw.EC, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- **Design transfer.** For a relative `ε`-approximate `t`-design of unitaries, every balanced
polynomial of degree at most `t` and coefficient sum at most `B` has expectation within
`ε z^t B` of its Haar expectation. -/
theorem design_transfer [Nonempty I] {Ω : Type} [Fintype Ω] (μ : FinLaw Ω)
    (V : Ω → Matrix I I ℂ) (hV : ∀ ω, V ω ∈ Matrix.unitaryGroup I ℂ) (μH : Measure (UGrp I))
    [IsProbabilityMeasure μH] {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hD : RelDesign μ V μH t ε) {B : ℝ}
    {f : Matrix I I ℂ → ℂ} (hf : IsBP t B f) :
    ‖μ.EC (fun ω => f (V ω)) - ∫ U : UGrp I, f (U : Matrix I I ℂ) ∂μH‖ ≤
      ε * (Fintype.card I : ℝ) ^ t * B := by
  obtain ⟨ι, hι, c, l, l', hl, hcB, hf⟩ := hf
  obtain ⟨y₀⟩ := ‹Nonempty I›
  have hz : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hcontM : ∀ L L' : List (I × I), Continuous fun U : UGrp I =>
      mono (U : Matrix I I ℂ) L * star (mono (U : Matrix I I ℂ) L') := fun L L' =>
    ((continuous_mono L).mul (continuous_mono L').star).comp continuous_subtype_val
  have hterm : ∀ x, ‖μ.EC (fun ω => mono (V ω) (l x) * star (mono (V ω) (l' x))) -
      ∫ U : UGrp I, mono (U : Matrix I I ℂ) (l x) * star (mono (U : Matrix I I ℂ) (l' x)) ∂μH‖ ≤
      ε * (Fintype.card I : ℝ) ^ t := by
    intro x
    set k := t - (l x).length with hk
    have hlen : ∀ y : Fin k → I, (l x ++ padL y₀ y).length = t := fun y => by
      rw [List.length_append, padL_length]; have := (hl x).2; omega
    have hlen' : ∀ y : Fin k → I, (l' x ++ padL y₀ y).length = t := fun y => by
      rw [List.length_append, padL_length, ← (hl x).1]; have := (hl x).2; omega
    have hEC : μ.EC (fun ω => mono (V ω) (l x) * star (mono (V ω) (l' x))) =
        ∑ y : Fin k → I, μ.EC (fun ω => mono (V ω) (l x ++ padL y₀ y) *
          star (mono (V ω) (l' x ++ padL y₀ y))) := by
      rw [← FinLaw.EC_sum]
      congr 1
      funext ω
      exact mono_pad (hV ω) y₀ k _ _
    have hint : ∫ U : UGrp I, mono (U : Matrix I I ℂ) (l x) * star (mono (U : Matrix I I ℂ) (l' x))
        ∂μH = ∑ y : Fin k → I, ∫ U : UGrp I, mono (U : Matrix I I ℂ) (l x ++ padL y₀ y) *
          star (mono (U : Matrix I I ℂ) (l' x ++ padL y₀ y)) ∂μH := by
      rw [← integral_finset_sum _ fun y _ => integrable_of_continuous (hcontM _ _) μH]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      exact mono_pad U.2 y₀ k _ _
    rw [hEC, hint, ← Finset.sum_sub_distrib]
    calc ‖∑ y : Fin k → I, (μ.EC (fun ω => mono (V ω) (l x ++ padL y₀ y) *
            star (mono (V ω) (l' x ++ padL y₀ y))) -
          ∫ U : UGrp I, mono (U : Matrix I I ℂ) (l x ++ padL y₀ y) *
            star (mono (U : Matrix I I ℂ) (l' x ++ padL y₀ y)) ∂μH)‖
        ≤ ∑ y : Fin k → I, ‖μ.EC (fun ω => mono (V ω) (l x ++ padL y₀ y) *
            star (mono (V ω) (l' x ++ padL y₀ y))) -
          ∫ U : UGrp I, mono (U : Matrix I I ℂ) (l x ++ padL y₀ y) *
            star (mono (U : Matrix I I ℂ) (l' x ++ padL y₀ y)) ∂μH‖ := norm_sum_le _ _
      _ ≤ ∑ _y : Fin k → I, ε := Finset.sum_le_sum fun y _ =>
          design_mono_list μ V μH hε hD _ _ (hlen y) (hlen' y)
      _ = (Fintype.card I : ℝ) ^ k * ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ (Fintype.card I : ℝ) ^ t * ε :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (by omega)) hε
      _ = ε * (Fintype.card I : ℝ) ^ t := by ring
  have hEC : μ.EC (fun ω => f (V ω)) = ∑ x, c x * μ.EC (fun ω => mono (V ω) (l x) *
      star (mono (V ω) (l' x))) := by
    simp only [hf]
    rw [FinLaw.EC_sum]
    exact Finset.sum_congr rfl fun x _ => EC_const_mul μ _ _
  have hint : ∫ U : UGrp I, f (U : Matrix I I ℂ) ∂μH = ∑ x, c x * ∫ U : UGrp I,
      mono (U : Matrix I I ℂ) (l x) * star (mono (U : Matrix I I ℂ) (l' x)) ∂μH := by
    simp only [hf]
    rw [integral_finset_sum _ fun x _ => integrable_of_continuous
      (f := fun U : UGrp I => c x * (mono (U : Matrix I I ℂ) (l x) *
        star (mono (U : Matrix I I ℂ) (l' x)))) (continuous_const.mul (hcontM _ _)) μH]
    exact Finset.sum_congr rfl fun x _ => integral_const_mul _ _
  rw [hEC, hint, ← Finset.sum_sub_distrib]
  calc ‖∑ x, (c x * μ.EC (fun ω => mono (V ω) (l x) * star (mono (V ω) (l' x))) -
        c x * ∫ U : UGrp I, mono (U : Matrix I I ℂ) (l x) *
          star (mono (U : Matrix I I ℂ) (l' x)) ∂μH)‖
      ≤ ∑ x, ‖c x‖ * (ε * (Fintype.card I : ℝ) ^ t) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left (hterm x) (norm_nonneg _)
    _ = (∑ x, ‖c x‖) * (ε * (Fintype.card I : ℝ) ^ t) := by rw [Finset.sum_mul]
    _ ≤ B * (ε * (Fintype.card I : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_right hcB (by positivity)
    _ = ε * (Fintype.card I : ℝ) ^ t * B := by ring

end Design

end Graded.BP
