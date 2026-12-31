import GradedSynthesis.Semantics.Teleport
import GradedSynthesis.Semantics.PhaseFeed
import GradedSynthesis.Semantics.Elementary
import GradedSynthesis.Semantics.Implements

/-!
# Record-weight and `RecordsAre` composition calculus

Provides a clean weight-validity predicate `ValidWeights` (matching `Weights · 1`), its closure
under `[1]`, `teleWeights m`, and sequential `flatMap` composition, bridges from `RecordsAre` to
`Implements`, and the `Fin n`-indexed loop combinator `circSeqFin` / `recordsAre_fin_loop`
preserving `Circ.Elem`, additive `tofCount` and `opCount` (with coefficient `1`), and exact
record weights `teleWeights (n * m)`.
-/

open Matrix

namespace Graded

namespace Prop21

/-- Admissible normalized record weights: every weight is nonnegative and the squares sum to `1`.
Definitionally `Weights γ 1`. -/
def ValidWeights (γ : List ℝ) : Prop :=
  (∀ g ∈ γ, 0 ≤ g) ∧ (γ.map (· ^ 2)).sum = 1

lemma validWeights_iff_weights (γ : List ℝ) : ValidWeights γ ↔ Weights γ 1 := Iff.rfl

lemma validWeights_one : ValidWeights [1] := by
  refine ⟨?_, ?_⟩ <;> simp

lemma validWeights_teleWeights (m : ℕ) : ValidWeights (teleWeights m) :=
  teleWeights_weights m

lemma ValidWeights.seq {γ δ : List ℝ} (hγ : ValidWeights γ) (hδ : ValidWeights δ) :
    ValidWeights (γ.flatMap fun g => δ.map (· * g)) := by
  have h := Weights.flatMap hγ hδ
  rwa [mul_one] at h

lemma teleWeights_zero : teleWeights 0 = [1] := by
  simp [teleWeights, allBits]

lemma flatMap_one_left (γ : List ℝ) :
    (([1] : List ℝ).flatMap fun g => γ.map (· * g)) = γ := by
  simp

lemma flatMap_one_right (γ : List ℝ) :
    (γ.flatMap fun g => ([1] : List ℝ).map (· * g)) = γ := by
  induction γ with
  | nil => rfl
  | cons x xs ih => simp [ih]

section Records

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

/-- A `RecordsAre` witness with logical target `E * V` and valid weights gives `Implements`. -/
theorem implements_of_recordsAre {c : Circ ι} {E : Matrix (Bits ι) K ℂ} {V : Matrix K K ℂ}
    {γ : List ℝ} (hr : RecordsAre c E (E * V) 1 γ) (hw : ValidWeights γ) :
    Implements c E V :=
  ⟨γ, hw.1, hw.2, hr.imp fun _ _ h => by simpa only [Matrix.mul_one] using h⟩

/-- Direct variant when `V` is carried in the `V` slot of `RecordsAre`. -/
theorem implements_of_recordsAre' {c : Circ ι} {E : Matrix (Bits ι) K ℂ} {V : Matrix K K ℂ}
    {γ : List ℝ} (hr : RecordsAre c E E V γ) (hw : ValidWeights γ) :
    Implements c E V :=
  ⟨γ, hw.1, hw.2, hr⟩

/-- A measurement-free gate list mapping `E₁` to `E₂` has singleton record weight `[1]`. -/
theorem recordsAre_ofList_one {gs : List (Gate ι)} {E₁ E₂ : Matrix (Bits ι) K ℂ}
    (h : Circ.listOp gs * E₁ = E₂) :
    RecordsAre (Circ.ofList gs) E₁ E₂ 1 [1] :=
  RecordsAre.ofList_iff.2 (by simpa only [Complex.ofReal_one, one_smul, Matrix.mul_one] using h)

/-- Composing two circuits with `teleWeights a` and `teleWeights b` gives `teleWeights (a + b)`. -/
theorem recordsAre_teleWeights_seq {c₁ c₂ : Circ ι} {E₁ E₂ E₃ : Matrix (Bits ι) K ℂ}
    {a b : ℕ} (h₁ : RecordsAre c₁ E₁ E₂ 1 (teleWeights a))
    (h₂ : RecordsAre c₂ E₂ E₃ 1 (teleWeights b)) :
    RecordsAre (c₁.seq c₂) E₁ E₃ 1 (teleWeights (a + b)) := by
  have h := h₁.seq h₂
  rwa [Matrix.one_mul, teleWeights_seq] at h

/-- Composing a `[1]`-weight prefix with a circuit of weights `γ` preserves `γ`. -/
theorem recordsAre_seq_one_left {c₁ c₂ : Circ ι} {E₁ E₂ E₃ : Matrix (Bits ι) K ℂ}
    {γ : List ℝ} (h₁ : RecordsAre c₁ E₁ E₂ 1 [1]) (h₂ : RecordsAre c₂ E₂ E₃ 1 γ) :
    RecordsAre (c₁.seq c₂) E₁ E₃ 1 γ := by
  have h := h₁.seq h₂
  rwa [Matrix.one_mul, flatMap_one_left] at h

/-- Composing a circuit of weights `γ` with a `[1]`-weight suffix preserves `γ`. -/
theorem recordsAre_seq_one_right {c₁ c₂ : Circ ι} {E₁ E₂ E₃ : Matrix (Bits ι) K ℂ}
    {γ : List ℝ} (h₁ : RecordsAre c₁ E₁ E₂ 1 γ) (h₂ : RecordsAre c₂ E₂ E₃ 1 [1]) :
    RecordsAre (c₁.seq c₂) E₁ E₃ 1 γ := by
  have h := h₁.seq h₂
  rwa [Matrix.one_mul, flatMap_one_right] at h

end Records

/-! ### Chaining `Fin n`-indexed circuits -/

/-- Sequential composition of `n` circuits `c 0, c 1, …, c (n - 1)`. -/
def circSeqFin {ι : Type*} : ∀ {n : ℕ}, (Fin n → Circ ι) → Circ ι
  | 0, _ => Circ.stop
  | _ + 1, c => (c 0).seq (circSeqFin fun i => c i.succ)

lemma circSeqFin_map {ι κ : Type*} [DecidableEq ι] (f : ι → κ) :
    ∀ {n : ℕ} (c : Fin n → Circ ι),
      (circSeqFin c).map f = circSeqFin (fun i => (c i).map f)
  | 0, _ => rfl
  | _ + 1, c => by
    simp only [circSeqFin, Circ.map_seq, circSeqFin_map f]

lemma circSeqFin_elem {ι : Type*} [DecidableEq ι] :
    ∀ {n : ℕ} (c : Fin n → Circ ι), (∀ i, (c i).Elem) → (circSeqFin c).Elem
  | 0, _, _ => trivial
  | _ + 1, c, hc => (hc 0).seq (circSeqFin_elem (fun i => c i.succ) (fun i => hc i.succ))

lemma circSeqFin_tofCount {ι : Type*} :
    ∀ {n : ℕ} (c : Fin n → Circ ι), (circSeqFin c).tofCount = ∑ i : Fin n, (c i).tofCount
  | 0, _ => rfl
  | _ + 1, c => by
    rw [circSeqFin, Circ.tofCount_seq, Fin.sum_univ_succ, circSeqFin_tofCount]

lemma circSeqFin_opCount {ι : Type*} :
    ∀ {n : ℕ} (c : Fin n → Circ ι), (circSeqFin c).opCount = ∑ i : Fin n, (c i).opCount
  | 0, _ => rfl
  | _ + 1, c => by
    rw [circSeqFin, Circ.opCount_seq, Fin.sum_univ_succ, circSeqFin_opCount]

/-- Variable-weight `Fin n` loop: composing circuits with weights `teleWeights (m i)` gives
`teleWeights (∑ i, m i)`. -/
theorem circSeqFin_recordsAre_var {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype K] [DecidableEq K] :
    ∀ {n : ℕ} (c : Fin n → Circ ι) (m : Fin n → ℕ) (E : ℕ → Matrix (Bits ι) K ℂ),
      (∀ i : Fin n, RecordsAre (c i) (E i.val) (E (i.val + 1)) 1 (teleWeights (m i))) →
      RecordsAre (circSeqFin c) (E 0) (E n) 1 (teleWeights (∑ i, m i))
  | 0, _, _, E, _ => by
    simp only [circSeqFin, Finset.univ_eq_empty, Finset.sum_empty, teleWeights_zero]
    exact RecordsAre.stop_iff.2 (by simp)
  | n + 1, c, m, E, hrec => by
    rw [circSeqFin, Fin.sum_univ_succ]
    have h0 : RecordsAre (c 0) (E 0) (E 1) 1 (teleWeights (m 0)) := hrec 0
    have hrest : RecordsAre (circSeqFin fun i : Fin n => c i.succ) (E 1) (E (n + 1)) 1
        (teleWeights (∑ i : Fin n, m i.succ)) := by
      have ih := circSeqFin_recordsAre_var (fun i : Fin n => c i.succ)
        (fun i : Fin n => m i.succ) (fun k => E (k + 1))
        (fun i => by simpa only [Fin.val_succ, Nat.add_comm 1] using hrec i.succ)
      simpa only [Nat.zero_add] using ih
    exact recordsAre_teleWeights_seq h0 hrest

/-- Uniform-weight `Fin n` loop: chaining `n` elementary circuits with weights `teleWeights m`
produces a single elementary circuit with weights `teleWeights (n * m)`, exact additive
`tofCount` and exact additive `opCount` (coefficient `1`). -/
theorem recordsAre_fin_loop {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype K] [DecidableEq K] {n m : ℕ} (c : Fin n → Circ ι)
    (E : ℕ → Matrix (Bits ι) K ℂ) (helem : ∀ i, (c i).Elem)
    (hrec : ∀ i : Fin n, RecordsAre (c i) (E i.val) (E (i.val + 1)) 1 (teleWeights m)) :
    (circSeqFin c).Elem ∧
      RecordsAre (circSeqFin c) (E 0) (E n) 1 (teleWeights (n * m)) ∧
      (circSeqFin c).tofCount = ∑ i, (c i).tofCount ∧
      (circSeqFin c).opCount = ∑ i, (c i).opCount := by
  refine ⟨circSeqFin_elem c helem, ?_, circSeqFin_tofCount c, circSeqFin_opCount c⟩
  have h := circSeqFin_recordsAre_var c (fun _ => m) E hrec
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h

/-- `Fin (n + 1)`-indexed state variant of `recordsAre_fin_loop`. -/
theorem recordsAre_fin_loop' {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype K] [DecidableEq K] {n m : ℕ} (c : Fin n → Circ ι)
    (E : Fin (n + 1) → Matrix (Bits ι) K ℂ) (helem : ∀ i, (c i).Elem)
    (hrec : ∀ i : Fin n, RecordsAre (c i) (E i.castSucc) (E i.succ) 1 (teleWeights m)) :
    (circSeqFin c).Elem ∧
      RecordsAre (circSeqFin c) (E 0) (E (Fin.last n)) 1 (teleWeights (n * m)) ∧
      (circSeqFin c).tofCount = ∑ i, (c i).tofCount ∧
      (circSeqFin c).opCount = ∑ i, (c i).opCount := by
  let E' : ℕ → Matrix (Bits ι) K ℂ := fun k =>
    if hk : k < n + 1 then E ⟨k, hk⟩ else 0
  have hE0 : E' 0 = E 0 := by simp [E']
  have hEn : E' n = E (Fin.last n) := by simp [E', Fin.last]
  have h := recordsAre_fin_loop c E' helem fun i => by
    have h1 : E' i.val = E i.castSucc := by
      simp only [E', dif_pos (Nat.lt_succ_of_lt i.isLt)]; rfl
    have h2 : E' (i.val + 1) = E i.succ := by
      simp only [E', dif_pos (Nat.succ_lt_succ i.isLt)]; rfl
    rw [h1, h2]
    exact hrec i
  rw [hE0, hEn] at h
  exact h

end Prop21

end Graded
