import GradedSynthesis.Endpoint.Statements
import GradedSynthesis.Lower.Statement

/-!
# The circuit models of Sections 2.1 and 10

The upper bounds of Theorem 2.1 are stated for one circuit witness (`GradedWitness`) with the
**full-output** diamond bound on the data and the persistent work. The lower bounds of Section 10
(`LowerStatement`) concern static five-generator elementary circuits with simultaneous `Tb, Gb, Wb` caps and their
**data output** channel, whose Kraus operators are the refined branches. This file relates the
two formulations to each other and to the fixed-output dynamic model with five one-qubit Cliffords, in which qubits are
prepared, discarded, reset and reused.

**Full output to data output.** `GradedWitness.toAdaptive` keeps the circuit of a witness, with
the persistent work as the wires `A` and the temporaries as `T`. Its refined data channel is the
partial trace over the persistent work of the full-output channel `ρ ↦ V J ρ (V J)†`
(`toAdaptive_channel`, using the record property of the witness), and the ideal data output is
the partial trace of the ideal full output (`toAdaptive_ideal`). The trace norm does not increase
under the partial trace (`traceNormLE_ptrace`): each test observable `Z` with `‖Z‖ ≤ 1` on the
remaining wires is lifted to `Z ⊗ 1`, again a contraction. Hence every witness gives an adaptive
circuit approximating `U` within `ε`, with the same Toffoli count, number of operations and width
(`toAdaptive_admissible`), and the lower bounds of Section 10 apply to the circuits of the upper
bounds (`lowerStatementWitness`).

**The fixed-output dynamic model with five one-qubit Cliffords.** A program `DynCirc n` acts on `n` data qubits and on work
qubits named by natural numbers, with a dynamic set of live wires. Its instructions are `prep`
(a fresh work qubit in `|0⟩`), elementary gates on live wires, computational-basis measurement
with classical feed-forward (`meas`), `reset` (measure and apply `X` on outcome one) and
`discard` (trace out a live work qubit; its name may be prepared again later). `DynCirc.WF`
checks this discipline. The semantics (`DynCirc.kraus`) is a list of Kraus operators between the
spaces of the live wires: one per complete record and per computational-basis value of every
discarded qubit, including the work that is still live at the end. `PaperCircuit N` adds the
input dimension. Its counts are taken on the most expensive record: the Toffolis, and the
operations, charging each preparation, gate, measurement and reset once (discards are free, as
in Section 2.1); its width is the **peak** number of live qubits, data included
(`PaperCircuit.peakWidth`).

**Compilation with reuse.** `PaperCircuit.compile` places the live work qubits on `m`
temporaries, `m` the peak number of live work qubits (`DynCirc.alloc`). A preparation takes a
free temporary, which holds `|0⟩`; a discard becomes a measurement (the refinement) followed by a
conditional `X`, so that the temporary is clean again for later preparations. The compiled
adaptive circuit is elementary for well-formed elementary inputs (`compile_elem`), has the same data channel (`compile_channel`,
`compile_approximates_iff`) and the same Toffoli count (`compile_tofCount`), at most three times
the number of operations (`compile_gateCount_le`), and width equal to the peak width
(`compile_width`). The lower bounds therefore hold in the fixed-output dynamic model with five one-qubit Cliffords with the peak
width (`lowerStatementPaperModel`), for well-formed elementary families with simultaneous `Tb, Gb, Wb` caps, without the record property of the
upper construction.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace Graded

namespace Lower

/-! ### Conjugation with the identity on a reference system -/

section Conj

variable {α β γ : Type*} [Fintype β] [Fintype γ]

/-- `Y ↦ (M ⊗ 1) Y (M ⊗ 1)ᴴ`, with the identity acting on a reference system `Fin k`. -/
noncomputable def conjRef (k : ℕ) (M : Matrix α β ℂ) (Y : Matrix (β × Fin k) (β × Fin k) ℂ) :
    Matrix (α × Fin k) (α × Fin k) ℂ :=
  (M ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * Y * (M ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ

/-- Conjugation by a product is the composition of the conjugations. -/
lemma conjRef_mul (k : ℕ) (A : Matrix α β ℂ) (B : Matrix β γ ℂ)
    (Y : Matrix (γ × Fin k) (γ × Fin k) ℂ) : conjRef k (A * B) Y = conjRef k A (conjRef k B Y) := by
  unfold conjRef
  have h : (A * B) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) =
      (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * (B ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [h, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma conjRef_smul (k : ℕ) (c : ℂ) (M : Matrix α β ℂ) (Y : Matrix (β × Fin k) (β × Fin k) ℂ) :
    conjRef k (c • M) Y = (c * star c) • conjRef k M Y := by
  unfold conjRef
  rw [Matrix.smul_kronecker, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]

lemma conjRef_zero (k : ℕ) (Y : Matrix (β × Fin k) (β × Fin k) ℂ) :
    conjRef k (0 : Matrix α β ℂ) Y = 0 := by
  simp [conjRef]

lemma conjRef_sub (k : ℕ) (M : Matrix α β ℂ) (Y Y' : Matrix (β × Fin k) (β × Fin k) ℂ) :
    conjRef k M (Y - Y') = conjRef k M Y - conjRef k M Y' := by
  simp only [conjRef, Matrix.mul_sub, Matrix.sub_mul]

end Conj

/-! ### The partial trace does not increase the trace norm -/

section PTrace

variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- Splitting a sum over the basis of `P ⊕ Q`. -/
private lemma sum_bits_sum {M : Type*} [AddCommMonoid M] (f : Bits (P ⊕ Q) → M) :
    ∑ y, f y = ∑ x : Bits P, ∑ a : Bits Q, f (Sum.elim x a) := by
  rw [← (Equiv.sumArrowEquivProdArrow P Q Bool).symm.sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
private lemma eq_elim_iff (y : Bits (P ⊕ Q)) (x : Bits P) (a : Bits Q) :
    y = Sum.elim x a ↔ x = y ∘ Sum.inl ∧ y ∘ Sum.inr = a := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact (Sum.elim_comp_inl_inr y).symm

/-- The restriction to the value `a` of the wires `Q`: the map `⟨x, a'| ↦ δ_{a a'} ⟨x|` from the
wires `P ⊕ Q` to the wires `P`. The partial trace over `Q` is `Y ↦ ∑ₐ slice a Y (slice a)ᴴ`. -/
noncomputable def slice (a : Bits Q) : Matrix (Bits P) (Bits (P ⊕ Q)) ℂ :=
  (bemb fun x : Bits P => (Sum.elim x a : Bits (P ⊕ Q)))ᴴ

omit [DecidableEq P] [DecidableEq Q] in
lemma slice_apply (a : Bits Q) (x : Bits P) (y : Bits (P ⊕ Q)) :
    slice a x y = if y = Sum.elim x a then 1 else 0 := by
  rw [slice, conjTranspose_apply, bemb_apply]
  split_ifs <;> simp

lemma slice_kron_mulVec (k : ℕ) (a : Bits Q) (v : Bits (P ⊕ Q) × Fin k → ℂ) (x : Bits P)
    (r : Fin k) :
    ((slice a ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ v) (x, r) = v (Sum.elim x a, r) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, slice_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Sum.elim x a)]
  · simp
  · intro y _ hy; simp [hy]
  · simp

omit [DecidableEq Q] in
lemma slice_kron_conjTranspose_mulVec (k : ℕ) (a : Bits Q) (u : Bits P × Fin k → ℂ)
    (y : Bits (P ⊕ Q)) (r : Fin k) :
    ((slice a ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ *ᵥ u) (y, r) =
      if y ∘ Sum.inr = a then u (y ∘ Sum.inl, r) else 0 := by
  rw [conjTranspose_kronecker, conjTranspose_one, slice, conjTranspose_conjTranspose]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, bemb_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  by_cases h : y ∘ Sum.inr = a
  · rw [if_pos h, Finset.sum_eq_single (y ∘ Sum.inl)]
    · simp only [if_pos ((eq_elim_iff y _ a).2 ⟨rfl, h⟩), Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
    · intro x _ hx
      simp only [if_neg (fun e => hx ((eq_elim_iff y x a).1 e).1), Finset.sum_const_zero]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [if_neg (fun e => h ((eq_elim_iff y x a).1 e).2), Finset.sum_const_zero]

/-- **The lifted observable.** For a contraction `Z` on the wires `P` (and the reference),
`∑ₐ (slice a ⊗ 1)ᴴ Z (slice a ⊗ 1)` is `Z ⊗ 1` on `P ⊕ Q`, again a contraction. -/
lemma norm_sum_sliceObs_le (k : ℕ) (Z : Matrix (Bits P × Fin k) (Bits P × Fin k) ℂ)
    (hZ : ‖Z‖ ≤ 1) :
    ‖∑ a : Bits Q, (slice a ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ * Z *
      (slice a ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))‖ ≤ 1 := by
  set K : Bits Q → Matrix (Bits P × Fin k) (Bits (P ⊕ Q) × Fin k) ℂ :=
    fun a => slice a ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) with hK
  apply l2_opNorm_le_of_sum zero_le_one
  intro v
  have hv : ∀ y r, ((∑ a, (K a)ᴴ * Z * K a) *ᵥ v) (y, r) =
      (Z *ᵥ (K (y ∘ Sum.inr) *ᵥ v)) (y ∘ Sum.inl, r) := by
    intro y r
    rw [Matrix.sum_mulVec]
    simp only [Finset.sum_apply]
    simp_rw [← Matrix.mulVec_mulVec]
    simp only [hK, slice_kron_conjTranspose_mulVec]
    rw [Finset.sum_ite_eq]
    simp
  have hZ2 : ‖Z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg Z]
  calc ∑ i, ‖((∑ a, (K a)ᴴ * Z * K a) *ᵥ v) i‖ ^ 2
      = ∑ y : Bits (P ⊕ Q), ∑ r : Fin k, ‖(Z *ᵥ (K (y ∘ Sum.inr) *ᵥ v)) (y ∘ Sum.inl, r)‖ ^ 2 := by
        rw [Fintype.sum_prod_type]; simp_rw [hv]
    _ = ∑ a : Bits Q, ∑ i, ‖(Z *ᵥ (K a *ᵥ v)) i‖ ^ 2 := by
        rw [sum_bits_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
        rfl
    _ ≤ ∑ a : Bits Q, ‖Z‖ ^ 2 * ∑ j, ‖(K a *ᵥ v) j‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => sum_norm_sq_mulVec_le Z _
    _ ≤ ∑ a : Bits Q, ∑ j, ‖(K a *ᵥ v) j‖ ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        have : 0 ≤ ∑ j, ‖(K a *ᵥ v) j‖ ^ 2 := by positivity
        nlinarith
    _ = 1 ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
        have h1 : ∑ j, ‖v j‖ ^ 2 =
            ∑ a : Bits Q, ∑ x : Bits P, ∑ r : Fin k, ‖v (Sum.elim x a, r)‖ ^ 2 := by
          rw [Fintype.sum_prod_type, sum_bits_sum (P := P) (Q := Q), Finset.sum_comm]
        have h2 : ∀ a : Bits Q, ∑ j, ‖(K a *ᵥ v) j‖ ^ 2 =
            ∑ x : Bits P, ∑ r : Fin k, ‖v (Sum.elim x a, r)‖ ^ 2 := by
          intro a
          rw [Fintype.sum_prod_type]
          simp only [hK, slice_kron_mulVec]
        rw [one_pow, one_mul, h1]
        exact Finset.sum_congr rfl fun a _ => h2 a

/-- **The trace norm does not increase under the partial trace** over the wires `Q`. -/
theorem traceNormLE_ptrace {k : ℕ} {Y : Matrix (Bits (P ⊕ Q) × Fin k) (Bits (P ⊕ Q) × Fin k) ℂ}
    {t : ℝ} (h : TraceNormLE Y t) :
    TraceNormLE (∑ a : Bits Q, conjRef k (slice (P := P) a) Y) t := by
  intro Z hZ
  have htr : (Z * ∑ a : Bits Q, conjRef k (slice (P := P) a) Y).trace =
      ((∑ a : Bits Q, (slice a ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ * Z *
        (slice a ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))) * Y).trace := by
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold conjRef
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr]
  exact h _ (norm_sum_sliceObs_le k Z hZ)

end PTrace

end Lower

/-! ### The circuit of a witness as an adaptive circuit -/

namespace GradedWitness

variable {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}

/-- **The circuit of a witness as an adaptive circuit of Section 10**: data `Fin n`, the
persistent work as `A`, the temporaries as `T`, and the same circuit. Its data output discards
the persistent work. -/
abbrev toAdaptive (w : GradedWitness N U ε) : AdaptiveCircuit N where
  n := w.n
  A := w.A
  T := w.T
  circ := w.circ
  dim_le := w.dim_le

end GradedWitness

namespace Lower

private lemma bembH_mul_apply {α β γ : Type*} [Fintype α] [DecidableEq α] (f : β → α)
    (M : Matrix α γ ℂ) (b : β) (c : γ) : ((bemb f)ᴴ * M) b c = M (f b) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f b)]
  · simp [conjTranspose_apply, bemb_apply]
  · intro a _ ha
    simp [conjTranspose_apply, bemb_apply, ha]
  · simp

private lemma sum_elim_eq_iff {α β : Type*} (f f' : α → Bool) (g g' : β → Bool) :
    (Sum.elim f g : α ⊕ β → Bool) = Sum.elim f' g' ↔ f = f' ∧ g = g' := by
  constructor
  · intro h
    exact ⟨congrArg (· ∘ Sum.inl) h, congrArg (· ∘ Sum.inr) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

section Witness

variable {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}

/-- `⟨x, v|`: the value `x` of the data and the value `v` of the other wires. -/
noncomputable def outRow (n : ℕ) {A T : Type*} [Fintype A] [DecidableEq A] [Fintype T]
    [DecidableEq T] (v : Bits (A ⊕ T)) : Matrix (Bits (Fin n)) (Bits ((Fin n ⊕ A) ⊕ T)) ℂ :=
  (bemb fun x : Bits (Fin n) =>
    (Sum.elim (Sum.elim x (v ∘ Sum.inl)) (v ∘ Sum.inr) : Bits ((Fin n ⊕ A) ⊕ T)))ᴴ

/-- A refined branch is `⟨·, v| R J`, for the record map `R` and the input embedding `J`. -/
lemma branch_eq_outRow (a : AdaptiveCircuit N) (i : Fin a.circ.recs.length)
    (v : Bits (a.A ⊕ a.T)) :
    a.branch i v = outRow a.n v * (a.circ.recs.get i * a.inEmb) := by
  ext x j
  rw [AdaptiveCircuit.branch, Matrix.of_apply, outRow, bembH_mul_apply]
  rfl

variable {n : ℕ} {A T : Type} [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]

/-- Reading the value `v` of the wires `A ⊕ T` after the clean embedding of `A`. -/
lemma outRow_mul_cleanEmb (v : Bits (A ⊕ T)) :
    outRow n v * cleanEmb (Fin n ⊕ A) T =
      if v ∘ Sum.inr = (fun _ => false) then slice (v ∘ Sum.inl) else 0 := by
  ext x y
  rw [outRow, bembH_mul_apply, cleanEmb, bemb_apply]
  by_cases hv : v ∘ Sum.inr = fun _ => false
  · rw [if_pos hv, slice_apply]
    by_cases hy : y = Sum.elim x (v ∘ Sum.inl)
    · rw [if_pos hy, if_pos ((sum_elim_eq_iff _ _ _ _).2 ⟨hy.symm, hv⟩)]
    · rw [if_neg hy, if_neg (fun h => hy ((sum_elim_eq_iff _ _ _ _).1 h).1.symm)]
  · rw [if_neg hv, Matrix.zero_apply, if_neg (fun h => hv ((sum_elim_eq_iff _ _ _ _).1 h).2)]

/-- Only the value zero of the persistent work carries the embedded input. -/
lemma slice_mul_dataEmb (a : Bits A) :
    slice (P := Fin n) a * dataEmb N n A =
      if a = (fun _ => false) then bemb (fun j : Fin N => binEnc n j) else 0 := by
  ext x j
  rw [slice, bembH_mul_apply, dataEmb, bemb_apply]
  by_cases ha : a = fun _ => false
  · rw [if_pos ha, bemb_apply]
    by_cases hx : x = binEnc n j
    · rw [if_pos hx, if_pos ((sum_elim_eq_iff _ _ _ _).2 ⟨hx, ha⟩)]
    · rw [if_neg hx, if_neg (fun h => hx ((sum_elim_eq_iff _ _ _ _).1 h).1)]
  · rw [if_neg ha, Matrix.zero_apply, if_neg (fun h => ha ((sum_elim_eq_iff _ _ _ _).1 h).2)]

/-- Summing over the records of an implementation with weights `γ_r²`. -/
private lemma sum_map_of_forall₂ {α M : Type*} [AddCommMonoid M] [Module ℂ M] {Rel : α → ℝ → Prop}
    {F : α → M} {S : M} (hF : ∀ R g, Rel R g → F R = ((g ^ 2 : ℝ) : ℂ) • S) :
    ∀ {l : List α} {γ : List ℝ}, List.Forall₂ Rel l γ →
      (l.map F).sum = (((γ.map (· ^ 2)).sum : ℝ) : ℂ) • S := by
  intro l γ h
  induction h with
  | nil => simp
  | cons hRg _ ih =>
    rw [List.map_cons, List.sum_cons, ih, hF _ _ hRg, List.map_cons, List.sum_cons]
    push_cast
    rw [add_smul]

/-- **The refined data channel of a witness is the partial trace of its full-output channel**
over the persistent work. On every record `R J = γ_R (J V)` with `∑ γ_R² = 1`, the values of the
temporaries other than zero contribute nothing, and the values of the persistent work give the
partial trace. -/
theorem toAdaptive_channel (w : GradedWitness N U ε) (k : ℕ)
    (X : Matrix (Fin N × Fin k) (Fin N × Fin k) ℂ) :
    ∑ i, ∑ v, conjRef k (w.toAdaptive.branch i v) X =
      ∑ a : Bits w.A, conjRef k (slice (P := Fin w.n) a)
        (conjRef k (w.V * dataEmb N w.n w.A) X) := by
  obtain ⟨γ, -, hγ1, hγ⟩ := w.records
  set E := cleanEmb (Fin w.n ⊕ w.A) w.T with hE
  set D := dataEmb N w.n w.A with hD
  set S := ∑ a : Bits w.A, conjRef k (slice (P := Fin w.n) a) (conjRef k (w.V * D) X) with hS
  set F : Op ((Fin w.n ⊕ w.A) ⊕ w.T) →
      Matrix (Bits (Fin w.n) × Fin k) (Bits (Fin w.n) × Fin k) ℂ :=
    fun R => ∑ v : Bits (w.A ⊕ w.T), conjRef k (outRow w.n v * (R * (E * D))) X with hF
  have hrec : ∀ (R : Op ((Fin w.n ⊕ w.A) ⊕ w.T)) (g : ℝ), R * E = (g : ℂ) • (E * w.V) →
      F R = ((g ^ 2 : ℝ) : ℂ) • S := by
    intro R g hR
    have h1 : ∀ v : Bits (w.A ⊕ w.T), outRow w.n v * (R * (E * D)) =
        (g : ℂ) • ((outRow w.n v * E) * (w.V * D)) := by
      intro v
      rw [← Matrix.mul_assoc R, hR, Matrix.smul_mul, Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
    have h2 : (g : ℂ) * star (g : ℂ) = ((g ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    simp only [hF, h1, conjRef_smul, h2, ← Finset.smul_sum]
    congr 1
    rw [sum_bits_sum (P := w.A) (Q := w.T)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (fun _ => false)]
    · rw [outRow_mul_cleanEmb, Sum.elim_comp_inr, Sum.elim_comp_inl, if_pos rfl, conjRef_mul]
    · intro t _ ht
      rw [outRow_mul_cleanEmb, Sum.elim_comp_inr, if_neg ht, Matrix.zero_mul, conjRef_zero]
    · simp
  have h3 : ∀ i : Fin w.circ.recs.length,
      ∑ v, conjRef k (w.toAdaptive.branch i v) X = F (w.circ.recs[(i : ℕ)]) := by
    intro i
    simp only [hF, branch_eq_outRow]
    rfl
  calc ∑ i, ∑ v, conjRef k (w.toAdaptive.branch i v) X
      = ∑ i : Fin w.circ.recs.length, F (w.circ.recs[(i : ℕ)]) :=
        Finset.sum_congr rfl fun i _ => h3 i
    _ = (w.circ.recs.map F).sum := Fin.sum_univ_fun_getElem _ _
    _ = S := by rw [sum_map_of_forall₂ hrec hγ, hγ1]; simp

/-- The ideal data output `ρ ↦ (J_N U) ρ (J_N U)ᴴ` is the partial trace over the persistent work
of the ideal full output. -/
theorem toAdaptive_ideal (w : GradedWitness N U ε) (k : ℕ)
    (X : Matrix (Fin N × Fin k) (Fin N × Fin k) ℂ) :
    conjRef k (w.toAdaptive.ideal U) X =
      ∑ a : Bits w.A, conjRef k (slice (P := Fin w.n) a)
        (conjRef k (dataEmb N w.n w.A * U) X) := by
  simp_rw [← conjRef_mul, ← Matrix.mul_assoc, slice_mul_dataEmb]
  rw [Finset.sum_eq_single (fun _ => false)]
  · rw [if_pos rfl]; rfl
  · intro a _ ha; rw [if_neg ha, Matrix.zero_mul, conjRef_zero]
  · simp

/-- **A witness approximates `U` within `ε` as an adaptive circuit**: the data output channel
is within `ε` of `U` in diamond norm, since the partial trace does not increase the full-output
error. -/
theorem toAdaptive_approximates (w : GradedWitness N U ε) : w.toAdaptive.Approximates U ε := by
  intro k X hX
  change TraceNormLE (∑ i, ∑ v, conjRef k (w.toAdaptive.branch i v) X -
    conjRef k (w.toAdaptive.ideal U) X) ε
  rw [toAdaptive_channel, toAdaptive_ideal, ← Finset.sum_sub_distrib]
  simp_rw [← conjRef_sub]
  exact traceNormLE_ptrace (w.diamond k X hX)

end Witness

end Lower

namespace Lower

variable {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}

/-- The adaptive circuit has the Toffoli count of the witness. -/
@[simp] lemma toAdaptive_tofCount (w : GradedWitness N U ε) :
    w.toAdaptive.tofCount = w.tofCount := rfl

/-- The adaptive circuit has the width of the witness. -/
@[simp] lemma toAdaptive_width (w : GradedWitness N U ε) : w.toAdaptive.width = w.width := rfl

/-- The adaptive circuit has the number of operations of the witness. -/
@[simp] lemma toAdaptive_gateCount (w : GradedWitness N U ε) :
    w.toAdaptive.gateCount = w.gateCount := rfl

/-- **The circuits of the upper bounds are admissible for the lower bounds.** For a witness with
an elementary circuit, the adaptive circuit is elementary, approximates `U` within `ε`, and has
the same Toffoli count, number of operations and width. -/
theorem toAdaptive_admissible (w : GradedWitness N U ε) (h : w.circ.Elem) :
    w.toAdaptive.circ.Elem ∧ w.toAdaptive.Approximates U ε ∧
      w.toAdaptive.tofCount = w.tofCount ∧ w.toAdaptive.gateCount = w.gateCount ∧
      w.toAdaptive.width = w.width :=
  ⟨h, toAdaptive_approximates w, rfl, rfl, rfl⟩

end Lower

/-- **The lower bounds of Section 10 for families of witnesses**: the conclusions of
`LowerStatement` for elementary witnesses of all unitaries of dimension `N` at error `ε`, with
common bounds on their Toffoli count, number of operations and width. -/
def LowerStatementWitness : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, GradedWitness N U ε,
      (∀ U (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ), (F U hU).circ.Elem) →
      ∀ Tb Gb Wb : ℝ, (∀ U (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ),
        ((F U hU).tofCount : ℝ) ≤ Tb ∧ ((F U hU).gateCount : ℝ) ≤ Gb ∧
          ((F U hU).width : ℝ) ≤ Wb) →
      c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb ∧
      c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb ∧
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb

namespace Lower

/-- The lower bounds of Section 10 apply to the witnesses of the upper bounds. -/
theorem lowerStatementWitness : LowerStatementWitness := by
  obtain ⟨c, L₀, hc, h⟩ := lowerStatement
  refine ⟨c, L₀, hc, fun N hN ε h0 h1 hL F hE Tb Gb Wb hB => ?_⟩
  classical
  let G : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N := fun U =>
    if hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ then (F U hU).toAdaptive
    else (F 1 (one_mem _)).toAdaptive
  have hG : ∀ U (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ), G U = (F U hU).toAdaptive :=
    fun U hU => dif_pos hU
  refine h N hN ε h0 h1 hL G (fun U hU => ?_) Tb Gb Wb (fun U hU => ?_)
  · rw [hG U hU]; exact ⟨hE U hU, toAdaptive_approximates _⟩
  · rw [hG U hU]; exact hB U hU

end Lower

/-! ### The fixed-output dynamic model with five one-qubit Cliffords -/

/-- **Programs of the fixed-output dynamic model with five one-qubit Cliffords** on `n` data qubits and work qubits named by
natural numbers. `prep w` prepares the work qubit `w` in `|0⟩`; `gate g` applies an elementary
gate; `meas w c₀ c₁` measures `w` in the computational basis and continues with `c₀` or `c₁`;
`reset w` measures `w` and applies `X` on outcome one; `discard w` traces out the work qubit `w`,
whose name may be prepared again later. -/
inductive DynCirc (n : ℕ) : Type where
  | stop : DynCirc n
  | prep (w : ℕ) (c : DynCirc n) : DynCirc n
  | gate (g : Gate (Fin n ⊕ ℕ)) (c : DynCirc n) : DynCirc n
  | meas (w : Fin n ⊕ ℕ) (c₀ c₁ : DynCirc n) : DynCirc n
  | reset (w : Fin n ⊕ ℕ) (c : DynCirc n) : DynCirc n
  | discard (w : ℕ) (c : DynCirc n) : DynCirc n

namespace DynCirc

variable {n : ℕ}

/-- The live wires when the work qubits `L` are live: the data qubits and `L`. -/
abbrev Live (n : ℕ) (L : Finset ℕ) : Type := Fin n ⊕ {w // w ∈ L}

/-- The name of a live wire. -/
def name {L : Finset ℕ} : Live n L → Fin n ⊕ ℕ := Sum.map id Subtype.val

/-- A wire as a live wire, if it is live. -/
def liveWire (L : Finset ℕ) : Fin n ⊕ ℕ → Option (Live n L)
  | .inl i => some (.inl i)
  | .inr w => if h : w ∈ L then some (.inr ⟨w, h⟩) else none

/-- A gate as a gate on the live wires, if all its wires are live. -/
def gateLive (L : Finset ℕ) : Gate (Fin n ⊕ ℕ) → Option (Gate (Live n L))
  | .h i => (liveWire L i).map .h
  | .x i => (liveWire L i).map .x
  | .z i => (liveWire L i).map .z
  | .s i => (liveWire L i).map .s
  | .sdg i => (liveWire L i).map .sdg
  | .t i => (liveWire L i).map .t
  | .tdg i => (liveWire L i).map .tdg
  | .cnot c t => (liveWire L c).bind fun c' => (liveWire L t).map (.cnot c')
  | .cz a b => (liveWire L a).bind fun a' => (liveWire L b).map (.cz a')
  | .toffoli c₁ c₂ t =>
    (liveWire L c₁).bind fun a => (liveWire L c₂).bind fun b => (liveWire L t).map (.toffoli a b)

/-- Preparation of the work qubit `w` in `|0⟩`: the basis value on the live wires `insert w L`. -/
def prepBits (L : Finset ℕ) (w : ℕ) (z : Bits (Live n L)) : Bits (Live n (insert w L)) :=
  Sum.elim (z ∘ Sum.inl) fun l =>
    if h : (l : ℕ) = w then false else z (.inr ⟨l, (Finset.mem_insert.1 l.2).resolve_left h⟩)

/-- The basis value on the live wires `L` with the value `b` on the work qubit `w`. -/
def discBits (L : Finset ℕ) (w : ℕ) (b : Bool) (z : Bits (Live n (L.erase w))) :
    Bits (Live n L) :=
  Sum.elim (z ∘ Sum.inl) fun l =>
    if h : (l : ℕ) = w then b else z (.inr ⟨l, Finset.mem_erase.2 ⟨h, l.2⟩⟩)

/-- `⟨x, u|`: the final discard of the live work qubits `L` at the value `u`. -/
noncomputable def outLive (L : Finset ℕ) (u : Bits {w // w ∈ L}) :
    Matrix (Bits (Fin n)) (Bits (Live n L)) ℂ :=
  (bemb fun x : Bits (Fin n) => (Sum.elim x u : Bits (Live n L)))ᴴ

/-- **The Kraus operators of a program** from the live wires (the data and `L`) to the data:
one per complete record and per computational-basis value of every discarded qubit. A gate acts
on the live wires; a measurement or a reset contributes its two outcomes (`P₀` and `P₁`, and
`P₀` and `X P₁`); a discard of `w` contributes `⟨0|_w` and `⟨1|_w`; at the end the live work
qubits are discarded. -/
noncomputable def kraus : (L : Finset ℕ) → DynCirc n →
    List (Matrix (Bits (Fin n)) (Bits (Live n L)) ℂ)
  | L, stop => (Finset.univ : Finset (Bits {w // w ∈ L})).toList.map (outLive L)
  | L, prep w c => (kraus (insert w L) c).map (· * bemb (prepBits L w))
  | L, gate g c => match gateLive L g with
    | some g' => (kraus L c).map (· * g'.op)
    | none => []
  | L, meas w c₀ c₁ => match liveWire L w with
    | some u =>
      (kraus L c₀).map (fun K : Matrix (Bits (Fin n)) (Bits (Live n L)) ℂ =>
          K * Circ.proj u false) ++
        (kraus L c₁).map (fun K : Matrix (Bits (Fin n)) (Bits (Live n L)) ℂ =>
          K * Circ.proj u true)
    | none => []
  | L, reset w c => match liveWire L w with
    | some u =>
      (kraus L c).map (fun K : Matrix (Bits (Fin n)) (Bits (Live n L)) ℂ =>
          K * Circ.proj u false) ++
        (kraus L c).map (fun K : Matrix (Bits (Fin n)) (Bits (Live n L)) ℂ =>
          K * ((Gate.x u).op * Circ.proj u true))
    | none => []
  | L, discard w c => (kraus (L.erase w) c).map (· * (bemb (discBits L w false))ᴴ) ++
      (kraus (L.erase w) c).map (· * (bemb (discBits L w true))ᴴ)

/-- **The live discipline**: gates, measurements and resets act on live wires, a preparation
takes a work qubit that is not live, and a discard a live work qubit. -/
def WF : Finset ℕ → DynCirc n → Prop
  | _, stop => True
  | L, prep w c => w ∉ L ∧ WF (insert w L) c
  | L, gate g c => (gateLive L g).isSome ∧ WF L c
  | L, meas w c₀ c₁ => (liveWire L w).isSome ∧ WF L c₀ ∧ WF L c₁
  | L, reset w c => (liveWire L w).isSome ∧ WF L c
  | L, discard w c => w ∈ L ∧ WF (L.erase w) c

/-- Decidability of the live discipline. -/
def decWF : (L : Finset ℕ) → (c : DynCirc n) → Decidable (WF L c)
  | _, stop => isTrue trivial
  | L, prep w c =>
    haveI := decWF (insert w L) c
    inferInstanceAs (Decidable (w ∉ L ∧ WF (insert w L) c))
  | L, gate g c =>
    haveI := decWF L c
    inferInstanceAs (Decidable ((gateLive L g).isSome ∧ WF L c))
  | L, meas w c₀ c₁ =>
    haveI := decWF L c₀
    haveI := decWF L c₁
    inferInstanceAs (Decidable ((liveWire L w).isSome ∧ WF L c₀ ∧ WF L c₁))
  | L, reset w c =>
    haveI := decWF L c
    inferInstanceAs (Decidable ((liveWire L w).isSome ∧ WF L c))
  | L, discard w c =>
    haveI := decWF (L.erase w) c
    inferInstanceAs (Decidable (w ∈ L ∧ WF (L.erase w) c))

instance (L : Finset ℕ) (c : DynCirc n) : Decidable (WF L c) := decWF L c

/-- Every gate on every branch is elementary. -/
def Elem : DynCirc n → Prop
  | stop => True
  | prep _ c => Elem c
  | gate g c => g.Elem ∧ Elem c
  | meas _ c₀ c₁ => Elem c₀ ∧ Elem c₁
  | reset _ c => Elem c
  | discard _ c => Elem c

/-- Decidability of `Gate.Elem`. -/
def decGateElem {ι : Type*} [DecidableEq ι] : (g : Gate ι) → Decidable g.Elem
  | .h _ => isTrue trivial
  | .x _ => isTrue trivial
  | .z _ => isTrue trivial
  | .s _ => isTrue trivial
  | .sdg _ => isTrue trivial
  | .cnot c t => inferInstanceAs (Decidable (c ≠ t))
  | .cz _ _ => isFalse id
  | .t _ => isFalse id
  | .tdg _ => isFalse id
  | .toffoli a b t => inferInstanceAs (Decidable (a ≠ b ∧ a ≠ t ∧ b ≠ t))

/-- Decidability of `DynCirc.Elem`. -/
def decElem : (c : DynCirc n) → Decidable c.Elem
  | stop => isTrue trivial
  | prep _ c => decElem c
  | gate g c =>
    haveI := decGateElem g
    haveI := decElem c
    inferInstanceAs (Decidable (g.Elem ∧ c.Elem))
  | meas _ c₀ c₁ =>
    haveI := decElem c₀
    haveI := decElem c₁
    inferInstanceAs (Decidable (c₀.Elem ∧ c₁.Elem))
  | reset _ c => decElem c
  | discard _ c => decElem c

instance (c : DynCirc n) : Decidable c.Elem := decElem c

/-- The largest number of Toffoli gates on a record. -/
def tofCount : DynCirc n → ℕ
  | stop => 0
  | prep _ c => tofCount c
  | gate g c => g.tof + tofCount c
  | meas _ c₀ c₁ => max (tofCount c₀) (tofCount c₁)
  | reset _ c => tofCount c
  | discard _ c => tofCount c

/-- The largest number of operations on a record: each preparation, gate, measurement and reset
counts once; discards are free (Section 2.1). -/
def opCount : DynCirc n → ℕ
  | stop => 0
  | prep _ c => 1 + opCount c
  | gate _ c => 1 + opCount c
  | meas _ c₀ c₁ => 1 + max (opCount c₀) (opCount c₁)
  | reset _ c => 1 + opCount c
  | discard _ c => opCount c

/-- The largest number of live work qubits at any time on any record, starting from `L`. -/
def peakWork : Finset ℕ → DynCirc n → ℕ
  | L, stop => L.card
  | L, prep w c => max L.card (peakWork (insert w L) c)
  | L, gate _ c => max L.card (peakWork L c)
  | L, meas _ c₀ c₁ => max L.card (max (peakWork L c₀) (peakWork L c₁))
  | L, reset _ c => max L.card (peakWork L c)
  | L, discard w c => max L.card (peakWork (L.erase w) c)

/-- The positions of a compiled program: the data, no persistent work, and `m` temporaries. -/
abbrev Pos (n m : ℕ) : Type := (Fin n ⊕ Empty) ⊕ Fin m

/-- The basis value on the live wires after discarding `w`. -/
def restrErase (L : Finset ℕ) (w : ℕ) (z : Bits (Live n L)) : Bits (Live n (L.erase w)) :=
  Sum.elim (z ∘ Sum.inl) fun l => z (.inr ⟨l, Finset.mem_of_mem_erase l.2⟩)

/-- The position of a live wire under the assignment `σ` of the live work qubits. -/
def place {m : ℕ} {L : Finset ℕ} (σ : {w // w ∈ L} → Fin m) : Live n L → Pos n m :=
  Sum.elim (fun i => .inl (.inl i)) fun l => .inr (σ l)

/-- A temporary that holds no live work qubit, if there is one. -/
def freePos (m : ℕ) (L : Finset ℕ) (σ : {w // w ∈ L} → Fin m) : Option (Fin m) :=
  (List.finRange m).find? fun q => decide (∀ l, σ l ≠ q)

/-- The assignment after preparing `w` on the temporary `q`. -/
def assignIns {m : ℕ} {L : Finset ℕ} (σ : {w // w ∈ L} → Fin m) (w : ℕ) (q : Fin m) :
    {x // x ∈ insert w L} → Fin m :=
  fun l => if h : (l : ℕ) = w then q else σ ⟨l, (Finset.mem_insert.1 l.2).resolve_left h⟩

/-- The assignment after discarding `w`. -/
def assignErase {m : ℕ} {L : Finset ℕ} (σ : {w // w ∈ L} → Fin m) (w : ℕ) :
    {x // x ∈ L.erase w} → Fin m :=
  fun l => σ ⟨l, Finset.mem_of_mem_erase l.2⟩

/-- The assignment of the empty set of work qubits. -/
def assignEmpty (m : ℕ) : {w // w ∈ (∅ : Finset ℕ)} → Fin m :=
  fun l => absurd l.2 (Finset.notMem_empty _)

/-- **Placing a program on `m` temporaries.** A preparation takes a free temporary, which holds
`|0⟩`; a discard measures the temporary and applies `X` on outcome one, so that it holds `|0⟩`
again and can be reused; a reset is compiled the same way, keeping the qubit live. -/
def alloc (m : ℕ) : (L : Finset ℕ) → ({w // w ∈ L} → Fin m) → DynCirc n → Circ (Pos n m)
  | _, _, stop => .stop
  | L, σ, prep w c => match freePos m L σ with
    | some q => alloc m (insert w L) (assignIns σ w q) c
    | none => .stop
  | L, σ, gate g c => match gateLive L g with
    | some g' => .gate (g'.map (place σ)) (alloc m L σ c)
    | none => .stop
  | L, σ, meas w c₀ c₁ => match liveWire L w with
    | some u => .meas (place σ u) (alloc m L σ c₀) (alloc m L σ c₁)
    | none => .stop
  | L, σ, reset w c => match liveWire L w with
    | some u => .meas (place σ u) (alloc m L σ c) (.gate (.x (place σ u)) (alloc m L σ c))
    | none => .stop
  | L, σ, discard w c => match liveWire L (.inr w) with
    | some u => .meas (place σ u) (alloc m (L.erase w) (assignErase σ w) c)
        (.gate (.x (place σ u)) (alloc m (L.erase w) (assignErase σ w) c))
    | none => .stop

end DynCirc

/-! ### Circuits of the fixed-output dynamic model with five one-qubit Cliffords and their compilation -/

/-- **A circuit of the fixed-output dynamic model with five one-qubit Cliffords** for `N`-dimensional inputs: `n` data qubits carrying
the input in binary, and a program with work qubits prepared, reset, discarded and reused. -/
structure PaperCircuit (N : ℕ) where
  /-- Number of data qubits. -/
  n : ℕ
  /-- The program. -/
  prog : DynCirc n
  dim_le : N ≤ 2 ^ n

namespace PaperCircuit

variable {N : ℕ} (p : PaperCircuit N)

/-- The program respects the live discipline. -/
def WF : Prop := DynCirc.WF ∅ p.prog

/-- The program is elementary. -/
def Elem : Prop := p.prog.Elem

instance : Decidable p.WF := inferInstanceAs (Decidable (DynCirc.WF ∅ p.prog))

instance : Decidable p.Elem := inferInstanceAs (Decidable p.prog.Elem)

/-- Toffolis on the most expensive record. -/
def tofCount : ℕ := p.prog.tofCount

/-- Elementary operations: the preparations of the data qubits not carrying the input, and the
operations on the most expensive record, one per preparation, gate, measurement and reset. -/
def gateCount : ℕ := (p.n - Nat.clog 2 N) + p.prog.opCount

/-- **The peak width**: the largest number of simultaneously live qubits, data included. -/
def peakWidth : ℕ := p.n + DynCirc.peakWork ∅ p.prog

/-- The input embedding: the index in binary on the data qubits, no live work. -/
noncomputable def inEmb : Matrix (Bits (DynCirc.Live p.n ∅)) (Fin N) ℂ :=
  bemb fun j : Fin N => (Sum.elim (binEnc p.n j) fun _ => false : Bits (DynCirc.Live p.n ∅))

/-- The Kraus operators of the data output channel. -/
noncomputable def kraus : List (Matrix (Bits (Fin p.n)) (Fin N) ℂ) :=
  (DynCirc.kraus ∅ p.prog).map (· * p.inEmb)

/-- **The data output channel is within `ε` of `U` in diamond norm**, with an arbitrary finite
reference. -/
def Approximates (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin N × Fin k) (Fin N × Fin k) ℂ), TraceNormLE X 1 →
    TraceNormLE ((p.kraus.map fun K => (K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X *
        (K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ).sum -
      ((bemb (fun i : Fin N => binEnc p.n i) * U) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X *
        ((bemb (fun i : Fin N => binEnc p.n i) * U) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ) ε

/-- **The compiled adaptive circuit**: the program placed on as many temporaries as the peak number
of live work qubits. -/
abbrev compile : AdaptiveCircuit N where
  n := p.n
  A := Empty
  T := Fin (DynCirc.peakWork ∅ p.prog)
  circ := DynCirc.alloc _ ∅ (DynCirc.assignEmpty _) p.prog
  dim_le := p.dim_le

end PaperCircuit

namespace Lower

open DynCirc

/-! ### Live wires, gates and counts -/

section Basic

variable {n : ℕ}

lemma name_injective (L : Finset ℕ) : Function.Injective (name (n := n) (L := L)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩

lemma name_of_liveWire {L : Finset ℕ} {w : Fin n ⊕ ℕ} {u : Live n L}
    (h : liveWire L w = some u) : name u = w := by
  rcases w with i | w
  · simp only [liveWire, Option.some.injEq] at h
    subst h; rfl
  · simp only [liveWire] at h
    split_ifs at h with hw
    simp only [Option.some.injEq] at h
    subst h; rfl

lemma map_name_of_gateLive {L : Finset ℕ} {g : Gate (Fin n ⊕ ℕ)} {g' : Gate (Live n L)}
    (h : gateLive L g = some g') : g'.map name = g := by
  cases g with
  | cnot c t =>
    obtain ⟨a, ha, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h2
    simp only [Gate.map, name_of_liveWire ha, name_of_liveWire hb]
  | cz c t =>
    obtain ⟨a, ha, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h2
    simp only [Gate.map, name_of_liveWire ha, name_of_liveWire hb]
  | toffoli c₁ c₂ t =>
    obtain ⟨a, ha, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, h3⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h3
    simp only [Gate.map, name_of_liveWire ha, name_of_liveWire hb, name_of_liveWire hd]
  | h i =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Gate.map, name_of_liveWire ha]
  | x i =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Gate.map, name_of_liveWire ha]
  | z i =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Gate.map, name_of_liveWire ha]
  | s i =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Gate.map, name_of_liveWire ha]
  | sdg i =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Gate.map, name_of_liveWire ha]
  | t i =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Gate.map, name_of_liveWire ha]
  | tdg i =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Gate.map, name_of_liveWire ha]

private lemma gate_elem_of_map {ι κ : Type*} {f : ι → κ} {g : Gate ι} (h : (g.map f).Elem) :
    g.Elem := by
  cases g with
  | cnot c t => exact fun e => h (by rw [e])
  | toffoli a b t =>
    exact ⟨fun e => h.1 (by rw [e]), fun e => h.2.1 (by rw [e]), fun e => h.2.2 (by rw [e])⟩
  | _ => exact h

/-- The peak is at least the current number of live work qubits. -/
lemma card_le_peakWork (L : Finset ℕ) (c : DynCirc n) : L.card ≤ peakWork L c := by
  cases c <;> simp only [peakWork, le_refl, le_max_left]

/-- Every live work qubit was prepared, so the peak is at most the current number plus the
number of operations. -/
lemma peakWork_le (c : DynCirc n) : ∀ L : Finset ℕ, peakWork L c ≤ L.card + c.opCount := by
  induction c with
  | stop => intro L; simp [peakWork, opCount]
  | prep w c ih =>
    intro L
    have h1 := ih (insert w L)
    have h2 := Finset.card_insert_le w L
    simp only [peakWork, opCount]
    omega
  | gate g c ih => intro L; have := ih L; simp only [peakWork, opCount]; omega
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L; have := ih₀ L; have := ih₁ L; simp only [peakWork, opCount]; omega
  | reset w c ih => intro L; have := ih L; simp only [peakWork, opCount]; omega
  | discard w c ih =>
    intro L
    have h1 := ih (L.erase w)
    have h2 : (L.erase w).card ≤ L.card := Finset.card_erase_le
    simp only [peakWork, opCount]
    omega

end Basic

end Lower

namespace Lower

open DynCirc

/-! ### The embedding of the live wires into the positions -/

section Sim

variable {n m : ℕ}

lemma place_injective {L : Finset ℕ} {σ : {w // w ∈ L} → Fin m} (hσ : Function.Injective σ) :
    Function.Injective (place (n := n) σ) := by
  rintro (i | l) (i' | l') h <;>
    simp only [place, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at h
  · rw [h]
  · rw [hσ h]

lemma assignIns_injective {L : Finset ℕ} {σ : {w // w ∈ L} → Fin m} (hσ : Function.Injective σ)
    {w : ℕ} {q : Fin m} (hq : ∀ l, σ l ≠ q) :
    Function.Injective (assignIns σ w q) := by
  intro a b h
  unfold assignIns at h
  split_ifs at h with ha hb hb
  · exact Subtype.ext (ha.trans hb.symm)
  · exact absurd h.symm (hq _)
  · exact absurd h (hq _)
  · have h' := congrArg Subtype.val (hσ h)
    exact Subtype.ext h'

lemma assignErase_injective {L : Finset ℕ} {σ : {w // w ∈ L} → Fin m}
    (hσ : Function.Injective σ) (w : ℕ) : Function.Injective (assignErase σ w) := by
  intro a b h
  have h' := congrArg Subtype.val (hσ h)
  exact Subtype.ext h'

/-- The embedding of the live wires into the positions: the free temporaries hold zero. -/
noncomputable def embP {L : Finset ℕ} (σ : {w // w ∈ L} → Fin m) :
    Matrix (Bits (Pos n m)) (Bits (Live n L)) ℂ :=
  bemb (zeroExt (place σ))

lemma zeroExt_place {L : Finset ℕ} {σ : {w // w ∈ L} → Fin m} (hσ : Function.Injective σ)
    (z : Bits (Live n L)) :
    zeroExt (place σ) z =
      Sum.elim (Sum.elim (z ∘ Sum.inl) fun e => e.elim) (zeroExt σ (z ∘ Sum.inr)) := by
  funext p
  rcases p with (i | e) | q
  · exact zeroExt_apply_image (place_injective hσ) z (.inl i)
  · exact e.elim
  · by_cases hq : ∃ l, σ l = q
    · obtain ⟨l, rfl⟩ := hq
      have h1 : zeroExt (place σ) z (.inr (σ l)) = z (.inr l) :=
        zeroExt_apply_image (place_injective hσ) z (.inr l)
      rw [h1]
      simp only [Sum.elim_inr]
      rw [zeroExt_apply_image hσ]
      rfl
    · rw [zeroExt_apply_of_not_mem z _ ?_]
      · simp only [Sum.elim_inr]
        rw [zeroExt_apply_of_not_mem _ _ hq]
      · rintro ⟨a | l, ha⟩
        · exact Sum.inl_ne_inr ha
        · exact hq ⟨l, Sum.inr.inj ha⟩

lemma join_eq_zeroExt_iff {L : Finset ℕ} {σ : {w // w ∈ L} → Fin m}
    (hσ : Function.Injective σ) (x : Bits (Fin n)) (v : Bits (Empty ⊕ Fin m))
    (z : Bits (Live n L)) :
    (Sum.elim (Sum.elim x (v ∘ Sum.inl)) (v ∘ Sum.inr) : Bits (Pos n m)) = zeroExt (place σ) z ↔
      x = z ∘ Sum.inl ∧ v ∘ Sum.inr = zeroExt σ (z ∘ Sum.inr) := by
  rw [zeroExt_place hσ, sum_elim_eq_iff, sum_elim_eq_iff]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, funext fun e => e.elim⟩, h2⟩

/-- The final discard: refining all positions is refining the live work qubits. -/
lemma sum_outRow_embP {L : Finset ℕ} {σ : {w // w ∈ L} → Fin m} (hσ : Function.Injective σ)
    (k : ℕ) (Y : Matrix (Bits (Live n L) × Fin k) (Bits (Live n L) × Fin k) ℂ) :
    ∑ v : Bits (Empty ⊕ Fin m), conjRef k (outRow n v * embP (n := n) σ) Y =
      ∑ u : Bits {w // w ∈ L}, conjRef k (outLive L u) Y := by
  symm
  refine Fintype.sum_of_injective
    (fun u => (Sum.elim (fun e => e.elim) (zeroExt σ u) : Bits (Empty ⊕ Fin m))) ?_ _ _ ?_ ?_
  · intro u u' h
    exact zeroExt_injective hσ (congrArg (· ∘ Sum.inr) h)
  · intro v hv
    have h0 : outRow n v * embP (n := n) σ = 0 := by
      ext x z
      rw [outRow, embP, bembH_mul_apply, bemb_apply, Matrix.zero_apply, if_neg]
      intro h
      apply hv
      refine ⟨z ∘ Sum.inr, ?_⟩
      have h2 := ((join_eq_zeroExt_iff hσ x v z).1 h).2
      funext t
      rcases t with e | q
      · exact e.elim
      · exact (congrFun h2 q).symm
    rw [h0, conjRef_zero]
  · intro u
    congr 1
    ext x z
    rw [outRow, embP, bembH_mul_apply, bemb_apply, outLive, conjTranspose_apply, bemb_apply]
    by_cases hz : z = Sum.elim x u
    · rw [if_pos ((join_eq_zeroExt_iff hσ x _ z).2 ⟨by rw [hz]; rfl, by rw [hz]; rfl⟩),
        if_pos hz, star_one]
    · rw [if_neg hz, star_zero, if_neg]
      intro h
      obtain ⟨h1, h2⟩ := (join_eq_zeroExt_iff hσ x _ z).1 h
      apply hz
      rw [(eq_elim_iff z x u).2 ⟨h1, (zeroExt_injective hσ h2).symm⟩]

/-- A preparation on a free temporary is the identity on the positions. -/
lemma embP_prep {L : Finset ℕ} {σ : {w // w ∈ L} → Fin m} (hσ : Function.Injective σ) {w : ℕ}
    (hw : w ∉ L) {q : Fin m} (hq : ∀ l, σ l ≠ q) :
    embP (n := n) σ = embP (assignIns σ w q) * bemb (prepBits L w) := by
  have hσ' := assignIns_injective (w := w) hσ hq
  rw [embP, embP, bemb_mul_bemb]
  congr 1
  funext z
  rw [Function.comp_apply, zeroExt_place hσ, zeroExt_place hσ']
  congr 1
  funext q'
  by_cases h1 : ∃ l, σ l = q'
  · obtain ⟨l, rfl⟩ := h1
    have hl : (l : ℕ) ≠ w := fun e => hw (e ▸ l.2)
    have h3 : assignIns σ w q ⟨l, Finset.mem_insert_of_mem l.2⟩ = σ l := by
      simp only [assignIns, dif_neg hl]
    rw [zeroExt_apply_image hσ, ← h3, zeroExt_apply_image hσ']
    simp only [Function.comp_apply, prepBits, Sum.elim_inr, dif_neg hl]
  · by_cases h2 : q' = q
    · subst h2
      have h3 : assignIns σ w q' ⟨w, Finset.mem_insert_self w L⟩ = q' := by
        unfold assignIns
        exact dif_pos rfl
      have h4 := zeroExt_apply_image hσ' (prepBits L w z ∘ Sum.inr) ⟨w, Finset.mem_insert_self w L⟩
      rw [h3] at h4
      rw [zeroExt_apply_of_not_mem _ _ h1, h4]
      simp only [Function.comp_apply, prepBits, Sum.elim_inr]
      rw [dif_pos trivial]
    · rw [zeroExt_apply_of_not_mem _ _ h1, zeroExt_apply_of_not_mem]
      rintro ⟨l, hl⟩
      unfold assignIns at hl
      split_ifs at hl with h
      · exact h2 hl.symm
      · exact h1 ⟨_, hl⟩

/-- Resetting the temporary of `w` to zero gives the embedding after discarding `w`. -/
lemma update_zeroExt_place_erase {L : Finset ℕ} {σ : {w // w ∈ L} → Fin m}
    (hσ : Function.Injective σ) {w : ℕ} (hw : w ∈ L) (z : Bits (Live n L)) :
    Function.update (zeroExt (place σ) z) (.inr (σ ⟨w, hw⟩)) false =
      zeroExt (place (assignErase σ w)) (restrErase L w z) := by
  have hσ' := assignErase_injective hσ w
  rw [zeroExt_place hσ, zeroExt_place hσ']
  funext p
  rcases p with (i | e) | q
  · rw [Function.update_of_ne (by simp)]
    rfl
  · exact e.elim
  · by_cases hq : q = σ ⟨w, hw⟩
    · subst hq
      rw [Function.update_self]
      simp only [Sum.elim_inr]
      rw [zeroExt_apply_of_not_mem]
      rintro ⟨l, hl⟩
      have := congrArg Subtype.val (hσ hl)
      exact (Finset.mem_erase.1 l.2).1 this
    · rw [Function.update_of_ne (by simpa using hq)]
      simp only [Sum.elim_inr]
      by_cases h1 : ∃ l, σ l = q
      · obtain ⟨l, rfl⟩ := h1
        have hl : (l : ℕ) ≠ w := fun e => hq (congrArg σ (Subtype.ext e))
        have h3 : assignErase σ w ⟨l, Finset.mem_erase.2 ⟨hl, l.2⟩⟩ = σ l := rfl
        rw [zeroExt_apply_image hσ, ← h3, zeroExt_apply_image hσ']
        rfl
      · rw [zeroExt_apply_of_not_mem _ _ h1, zeroExt_apply_of_not_mem]
        rintro ⟨l, hl⟩
        exact h1 ⟨_, hl⟩

private lemma mono_eq_of {α β : Type*} [DecidableEq α] {φ φ' : β → α} {θ θ' : β → ℂ}
    (h : ∀ b, θ b = θ' b) (h' : ∀ b, θ b ≠ 0 → φ b = φ' b) : mono φ θ = mono φ' θ' := by
  ext a b
  simp only [mono_apply]
  by_cases hθ : θ b = 0
  · rw [← h b, hθ]; simp
  · rw [h' b hθ, h b]

/-- `⟨b|_w` restricts to the live wires after discarding `w`, with amplitude `[z_w = b]`. -/
lemma discBits_bembH {L : Finset ℕ} {w : ℕ} (hw : w ∈ L) (b : Bool) :
    (bemb (discBits (n := n) L w b))ᴴ =
      mono (restrErase L w) fun z => if z (.inr ⟨w, hw⟩) = b then 1 else 0 := by
  ext z' z
  rw [conjTranspose_apply, bemb_apply, mono_apply]
  have key : z = discBits L w b z' ↔ z' = restrErase L w z ∧ z (.inr ⟨w, hw⟩) = b := by
    constructor
    · rintro rfl
      refine ⟨?_, by simp [discBits]⟩
      funext t
      rcases t with i | l
      · rfl
      · simp only [restrErase, discBits, Sum.elim_inr, dif_neg (Finset.mem_erase.1 l.2).1]
    · rintro ⟨rfl, hb⟩
      funext t
      rcases t with i | l
      · rfl
      · simp only [discBits, restrErase, Sum.elim_inr]
        split_ifs with h
        · rw [← hb]; congr 2; exact Subtype.ext h
        · rfl
  by_cases h1 : z = discBits L w b z'
  · obtain ⟨h2, h3⟩ := key.1 h1
    rw [if_pos h1, if_pos h2, if_pos h3, star_one]
  · rw [if_neg h1, star_zero]
    by_cases h2 : z' = restrErase L w z
    · rw [if_pos h2, if_neg (fun h3 => h1 (key.2 ⟨h2, h3⟩))]
    · rw [if_neg h2]

/-- A discard, outcome zero: the measurement projector on the temporary of `w`. -/
lemma proj_embP_discard {L : Finset ℕ} {σ : {w // w ∈ L} → Fin m} (hσ : Function.Injective σ)
    {w : ℕ} (hw : w ∈ L) :
    Circ.proj (place σ (.inr ⟨w, hw⟩)) false * embP (n := n) σ =
      embP (assignErase σ w) * (bemb (discBits L w false))ᴴ := by
  rw [discBits_bembH hw, Circ.proj, embP, embP, bemb, bemb, mono_mul_mono, mono_mul_mono]
  apply mono_eq_of
  · intro z
    simp only [one_mul, mul_one]
    rw [zeroExt_apply_image (place_injective hσ)]
  · intro z hz
    simp only [mul_one] at hz
    rw [zeroExt_apply_image (place_injective hσ)] at hz
    have hz' : z (.inr ⟨w, hw⟩) = false := by
      by_contra h; exact hz (if_neg h)
    simp only [Function.comp_apply, id]
    rw [← update_zeroExt_place_erase hσ hw z]
    symm
    apply Function.update_eq_self_iff.2
    exact ((zeroExt_apply_image (place_injective hσ) z (.inr ⟨w, hw⟩)).trans hz').symm

/-- A discard, outcome one: the measurement projector followed by `X`. -/
lemma xproj_embP_discard {L : Finset ℕ} {σ : {w // w ∈ L} → Fin m}
    (hσ : Function.Injective σ) {w : ℕ} (hw : w ∈ L) :
    (Gate.x (place σ (.inr ⟨w, hw⟩))).op * Circ.proj (place σ (.inr ⟨w, hw⟩)) true *
        embP (n := n) σ =
      embP (assignErase σ w) * (bemb (discBits L w true))ᴴ := by
  rw [discBits_bembH hw, Gate.op_eq_mono _ rfl, Circ.proj, embP, embP, bemb, bemb,
    mono_mul_mono, mono_mul_mono, mono_mul_mono]
  apply mono_eq_of
  · intro z
    simp only [Gate.ph, one_mul, mul_one]
    rw [zeroExt_apply_image (place_injective hσ)]
  · intro z hz
    simp only [Gate.ph, one_mul, mul_one] at hz
    rw [zeroExt_apply_image (place_injective hσ)] at hz
    have hz' : z (.inr ⟨w, hw⟩) = true := by
      by_contra h; exact hz (if_neg h)
    simp only [Function.comp_apply, id, Gate.fn, xFun]
    rw [← update_zeroExt_place_erase hσ hw z]
    congr 1
    rw [zeroExt_apply_image (place_injective hσ), hz']
    rfl

/-- A gate on the positions acts on the embedded live wires as the gate on the live wires. -/
lemma op_embP {L : Finset ℕ} {σ : {w // w ∈ L} → Fin m} (hσ : Function.Injective σ)
    (g : Gate (Live n L)) : (g.map (place σ)).op * embP σ = embP σ * g.op := by
  rw [Gate.op_map (place_injective hσ), embP, liftOp_mul_bemb_zeroExt (place_injective hσ)]

/-- A measurement projector on the positions acts as the projector on the live wires. -/
lemma proj_embP {L : Finset ℕ} {σ : {w // w ∈ L} → Fin m} (hσ : Function.Injective σ)
    (u : Live n L) (b : Bool) :
    Circ.proj (place σ u) b * embP σ = embP σ * Circ.proj u b := by
  rw [← Circ.proj_map (place_injective hσ), embP,
    liftOp_mul_bemb_zeroExt (place_injective hσ)]

end Sim

end Lower

namespace Lower

open DynCirc

/-! ### The compiled circuit simulates the program -/

section Sim2

variable {n m : ℕ}

/-- There is a free temporary while fewer than `m` work qubits are live. -/
lemma freePos_spec {L : Finset ℕ} (σ : {w // w ∈ L} → Fin m) (h : L.card < m) :
    ∃ q, freePos m L σ = some q ∧ ∀ l, σ l ≠ q := by
  cases hf : freePos m L σ with
  | none =>
    exfalso
    rw [freePos, List.find?_eq_none] at hf
    have hsurj : Function.Surjective σ := by
      intro q
      have h1 := hf q (List.mem_finRange q)
      simp only [decide_eq_true_eq, not_forall, not_not] at h1
      exact h1
    have h2 := Fintype.card_le_of_surjective σ hsurj
    rw [Fintype.card_fin, Fintype.card_coe] at h2
    omega
  | some q =>
    refine ⟨q, rfl, ?_⟩
    have h1 := List.find?_some hf
    simpa using h1

/-- One step of the compiled circuit, moved to the input of the continuation. -/
lemma map_step {L L' : Finset ℕ} {σ : {w // w ∈ L} → Fin m} {σ' : {w // w ∈ L'} → Fin m}
    (l : List (Op (Pos n m))) {G : Op (Pos n m)}
    {K : Matrix (Bits (Live n L')) (Bits (Live n L)) ℂ} (hG : G * embP σ = embP σ' * K) (k : ℕ)
    (Y : Matrix (Bits (Live n L) × Fin k) (Bits (Live n L) × Fin k) ℂ) :
    ((l.map fun R => R * G).map fun R =>
        ∑ v : Bits (Empty ⊕ Fin m), conjRef k (outRow n v * R * embP σ) Y) =
      l.map fun R => ∑ v : Bits (Empty ⊕ Fin m),
        conjRef k (outRow n v * R * embP σ') (conjRef k K Y) := by
  rw [List.map_map]
  refine List.map_congr_left fun R _ => Finset.sum_congr rfl fun v _ => ?_
  rw [← conjRef_mul]
  congr 1
  simp only [Matrix.mul_assoc, hG]

/-- One step of the program, moved to the input of the continuation. -/
lemma kraus_step {L L' : Finset ℕ} (l : List (Matrix (Bits (Fin n)) (Bits (Live n L')) ℂ))
    (K : Matrix (Bits (Live n L')) (Bits (Live n L)) ℂ) (k : ℕ)
    (Y : Matrix (Bits (Live n L) × Fin k) (Bits (Live n L) × Fin k) ℂ) :
    ((l.map fun K' => K' * K).map fun K' => conjRef k K' Y) =
      l.map fun K' => conjRef k K' (conjRef k K Y) := by
  rw [List.map_map]
  exact List.map_congr_left fun K' _ => conjRef_mul k K' K Y

private lemma map_mul_map_mul {α : Type*} [Fintype α] (l : List (Matrix α α ℂ))
    (A B : Matrix α α ℂ) :
    ((l.map fun R => R * A).map fun R => R * B) = l.map fun R => R * (A * B) := by
  rw [List.map_map]
  exact List.map_congr_left fun R _ => Matrix.mul_assoc R A B

lemma liveWire_inr_of_mem {L : Finset ℕ} {w : ℕ} (hw : w ∈ L) :
    liveWire (n := n) L (.inr w) = some (.inr ⟨w, hw⟩) := by
  simp only [liveWire, dif_pos hw]

/-- **The compiled circuit has the channel of the program.** For a program respecting the live
discipline, starting from the live work qubits `L` with an injective assignment `σ` and at most
`m` live work qubits at any time, the refined channel of the compiled circuit on the embedded
live wires is the Kraus channel of the program. -/
theorem alloc_channel (c : DynCirc n) : ∀ (L : Finset ℕ) (σ : {w // w ∈ L} → Fin m),
    Function.Injective σ → WF L c → peakWork L c ≤ m →
    ∀ (k : ℕ) (Y : Matrix (Bits (Live n L) × Fin k) (Bits (Live n L) × Fin k) ℂ),
      ((alloc m L σ c).recs.map fun R =>
          ∑ v : Bits (Empty ⊕ Fin m), conjRef k (outRow n v * R * embP σ) Y).sum =
        ((kraus L c).map fun K => conjRef k K Y).sum := by
  induction c with
  | stop =>
    intro L σ hσ _ _ k Y
    simp only [alloc, Circ.recs, kraus, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Matrix.mul_one, List.map_map]
    rw [sum_outRow_embP hσ]
    exact (Finset.sum_map_toList _ _).symm
  | prep w c ih =>
    intro L σ hσ hwf hpk k Y
    obtain ⟨hw, hwf'⟩ := hwf
    have hpk' : peakWork (insert w L) c ≤ m := le_trans (le_max_right _ _) hpk
    have hcard : L.card < m := by
      have h1 := card_le_peakWork (insert w L) c
      rw [Finset.card_insert_of_notMem hw] at h1
      omega
    obtain ⟨q, hq, hqf⟩ := freePos_spec σ hcard
    have hσ' := assignIns_injective (w := w) hσ hqf
    have e1 : alloc m L σ (prep w c) = alloc m (insert w L) (assignIns σ w q) c := by
      simp only [alloc, hq]
    rw [e1, kraus, kraus_step, ← ih (insert w L) (assignIns σ w q) hσ' hwf' hpk' k]
    congr 1
    refine List.map_congr_left fun R _ => Finset.sum_congr rfl fun v _ => ?_
    rw [embP_prep hσ hw hqf, ← Matrix.mul_assoc, conjRef_mul]
  | gate g c ih =>
    intro L σ hσ hwf hpk k Y
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hwf.1
    have hpk' : peakWork L c ≤ m := le_trans (le_max_right _ _) hpk
    have e1 : alloc m L σ (gate g c) = .gate (g'.map (place σ)) (alloc m L σ c) := by
      simp only [alloc, hg]
    have e2 : kraus L (gate g c) =
        (kraus L c).map fun K : Matrix (Bits (Fin n)) (Bits (Live n L)) ℂ => K * g'.op := by
      simp only [kraus, hg]
    rw [e1, e2, Circ.recs, map_step _ (op_embP hσ g') k Y, ih L σ hσ hwf.2 hpk' k, kraus_step]
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L σ hσ hwf hpk k Y
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have hpk₀ : peakWork L c₀ ≤ m :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpk
    have hpk₁ : peakWork L c₁ ≤ m :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpk
    have e1 : alloc m L σ (meas w c₀ c₁) =
        .meas (place σ u) (alloc m L σ c₀) (alloc m L σ c₁) := by
      simp only [alloc, hu]
    have e2 : kraus L (meas w c₀ c₁) =
        (kraus L c₀).map (fun K : Matrix (Bits (Fin n)) (Bits (Live n L)) ℂ =>
            K * Circ.proj u false) ++
          (kraus L c₁).map (fun K : Matrix (Bits (Fin n)) (Bits (Live n L)) ℂ =>
            K * Circ.proj u true) := by
      simp only [kraus, hu]
    rw [e1, e2, Circ.recs, List.map_append, List.sum_append, List.map_append, List.sum_append,
      map_step _ (proj_embP hσ u false) k Y, map_step _ (proj_embP hσ u true) k Y,
      ih₀ L σ hσ hwf.2.1 hpk₀ k, ih₁ L σ hσ hwf.2.2 hpk₁ k, kraus_step, kraus_step]
  | reset w c ih =>
    intro L σ hσ hwf hpk k Y
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have hpk' : peakWork L c ≤ m := le_trans (le_max_right _ _) hpk
    have e1 : alloc m L σ (reset w c) = .meas (place σ u) (alloc m L σ c)
        (.gate (.x (place σ u)) (alloc m L σ c)) := by
      simp only [alloc, hu]
    have e2 : kraus L (reset w c) =
        (kraus L c).map (fun K : Matrix (Bits (Fin n)) (Bits (Live n L)) ℂ =>
            K * Circ.proj u false) ++
          (kraus L c).map (fun K : Matrix (Bits (Fin n)) (Bits (Live n L)) ℂ =>
            K * ((Gate.x u).op * Circ.proj u true)) := by
      simp only [kraus, hu]
    have hX : (Gate.x (place σ u)).op * Circ.proj (place σ u) true * embP σ =
        embP σ * ((Gate.x u).op * Circ.proj u true) := by
      rw [Matrix.mul_assoc, proj_embP hσ u true, ← Matrix.mul_assoc,
        show (Gate.x (place σ u)).op = ((Gate.x u).map (place σ)).op from rfl,
        op_embP hσ, Matrix.mul_assoc]
    rw [e1, e2, Circ.recs, Circ.recs, map_mul_map_mul, List.map_append, List.sum_append,
      List.map_append, List.sum_append, map_step _ (proj_embP hσ u false) k Y,
      map_step _ hX k Y, ih L σ hσ hwf.2 hpk' k, ih L σ hσ hwf.2 hpk' k, kraus_step,
      kraus_step]
  | discard w c ih =>
    intro L σ hσ hwf hpk k Y
    obtain ⟨hw, hwf'⟩ := hwf
    have hpk' : peakWork (L.erase w) c ≤ m := le_trans (le_max_right _ _) hpk
    have hσ' := assignErase_injective hσ w
    have e1 : alloc m L σ (discard w c) = .meas (place σ (.inr ⟨w, hw⟩))
        (alloc m (L.erase w) (assignErase σ w) c)
        (.gate (.x (place σ (.inr ⟨w, hw⟩))) (alloc m (L.erase w) (assignErase σ w) c)) := by
      simp only [alloc, liveWire_inr_of_mem hw]
    rw [e1, kraus, Circ.recs, Circ.recs, map_mul_map_mul, List.map_append, List.sum_append,
      List.map_append, List.sum_append, map_step _ (proj_embP_discard hσ hw) k Y,
      map_step _ (xproj_embP_discard hσ hw) k Y, ih (L.erase w) _ hσ' hwf' hpk' k,
      ih (L.erase w) _ hσ' hwf' hpk' k, kraus_step, kraus_step]

end Sim2

end Lower

namespace Lower

open DynCirc

/-! ### Counts of the compiled circuit -/

section Counts

variable {n m : ℕ}

/-- A preparation is compiled on a free temporary. -/
lemma alloc_prep_eq {L : Finset ℕ} (σ : {w // w ∈ L} → Fin m) {w : ℕ} {c : DynCirc n}
    (hw : w ∉ L) (hpk : peakWork L (prep w c) ≤ m) :
    ∃ q, (∀ l, σ l ≠ q) ∧ alloc m L σ (prep w c) = alloc m (insert w L) (assignIns σ w q) c := by
  have hcard : L.card < m := by
    have h1 := card_le_peakWork (insert w L) c
    rw [Finset.card_insert_of_notMem hw] at h1
    have h2 : peakWork (insert w L) c ≤ m := le_trans (le_max_right _ _) hpk
    omega
  obtain ⟨q, hq, hqf⟩ := freePos_spec σ hcard
  exact ⟨q, hqf, by simp only [alloc, hq]⟩

/-- Compilation adds no Toffoli gate. -/
theorem tofCount_alloc (c : DynCirc n) : ∀ (L : Finset ℕ) (σ : {w // w ∈ L} → Fin m),
    WF L c → peakWork L c ≤ m → (alloc m L σ c).tofCount = c.tofCount := by
  induction c with
  | stop => intro L σ _ _; rfl
  | prep w c ih =>
    intro L σ hwf hpk
    obtain ⟨q, -, e1⟩ := alloc_prep_eq σ hwf.1 hpk
    rw [e1, ih _ _ hwf.2 (le_trans (le_max_right _ _) hpk)]
    rfl
  | gate g c ih =>
    intro L σ hwf hpk
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : alloc m L σ (gate g c) = .gate (g'.map (place σ)) (alloc m L σ c) := by
      simp only [alloc, hg]
    rw [e1, Circ.tofCount, ih L σ hwf.2 (le_trans (le_max_right _ _) hpk), Gate.tof_map,
      tofCount, ← map_name_of_gateLive hg, Gate.tof_map]
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L σ hwf hpk
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : alloc m L σ (meas w c₀ c₁) =
        .meas (place σ u) (alloc m L σ c₀) (alloc m L σ c₁) := by
      simp only [alloc, hu]
    rw [e1, Circ.tofCount,
      ih₀ L σ hwf.2.1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpk),
      ih₁ L σ hwf.2.2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpk)]
    rfl
  | reset w c ih =>
    intro L σ hwf hpk
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : alloc m L σ (reset w c) = .meas (place σ u) (alloc m L σ c)
        (.gate (.x (place σ u)) (alloc m L σ c)) := by
      simp only [alloc, hu]
    rw [e1, Circ.tofCount, Circ.tofCount, ih L σ hwf.2 (le_trans (le_max_right _ _) hpk)]
    simp [Gate.tof, tofCount]
  | discard w c ih =>
    intro L σ hwf hpk
    have e1 : alloc m L σ (discard w c) = .meas (place σ (.inr ⟨w, hwf.1⟩))
        (alloc m (L.erase w) (assignErase σ w) c)
        (.gate (.x (place σ (.inr ⟨w, hwf.1⟩))) (alloc m (L.erase w) (assignErase σ w) c)) := by
      simp only [alloc, liveWire_inr_of_mem hwf.1]
    rw [e1, Circ.tofCount, Circ.tofCount, ih _ _ hwf.2 (le_trans (le_max_right _ _) hpk)]
    simp [Gate.tof, tofCount]

/-- Compilation at most doubles the operations, counting two for every live work qubit (each
can still be discarded, at the cost of a measurement and an `X`). -/
theorem opCount_alloc (c : DynCirc n) : ∀ (L : Finset ℕ) (σ : {w // w ∈ L} → Fin m),
    WF L c → peakWork L c ≤ m → (alloc m L σ c).opCount ≤ 2 * c.opCount + 2 * L.card := by
  induction c with
  | stop => intro L σ _ _; simp [alloc, Circ.opCount]
  | prep w c ih =>
    intro L σ hwf hpk
    obtain ⟨q, -, e1⟩ := alloc_prep_eq σ hwf.1 hpk
    have h1 := ih (insert w L) (assignIns σ w q) hwf.2 (le_trans (le_max_right _ _) hpk)
    rw [Finset.card_insert_of_notMem hwf.1] at h1
    rw [e1, opCount]
    omega
  | gate g c ih =>
    intro L σ hwf hpk
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : alloc m L σ (gate g c) = .gate (g'.map (place σ)) (alloc m L σ c) := by
      simp only [alloc, hg]
    have h1 := ih L σ hwf.2 (le_trans (le_max_right _ _) hpk)
    rw [e1, Circ.opCount, opCount]
    omega
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L σ hwf hpk
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : alloc m L σ (meas w c₀ c₁) =
        .meas (place σ u) (alloc m L σ c₀) (alloc m L σ c₁) := by
      simp only [alloc, hu]
    have h0 := ih₀ L σ hwf.2.1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpk)
    have h1 := ih₁ L σ hwf.2.2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpk)
    rw [e1, Circ.opCount, opCount]
    omega
  | reset w c ih =>
    intro L σ hwf hpk
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : alloc m L σ (reset w c) = .meas (place σ u) (alloc m L σ c)
        (.gate (.x (place σ u)) (alloc m L σ c)) := by
      simp only [alloc, hu]
    have h1 := ih L σ hwf.2 (le_trans (le_max_right _ _) hpk)
    rw [e1, Circ.opCount, Circ.opCount, opCount]
    omega
  | discard w c ih =>
    intro L σ hwf hpk
    have e1 : alloc m L σ (discard w c) = .meas (place σ (.inr ⟨w, hwf.1⟩))
        (alloc m (L.erase w) (assignErase σ w) c)
        (.gate (.x (place σ (.inr ⟨w, hwf.1⟩))) (alloc m (L.erase w) (assignErase σ w) c)) := by
      simp only [alloc, liveWire_inr_of_mem hwf.1]
    have h1 := ih _ (assignErase σ w) hwf.2 (le_trans (le_max_right _ _) hpk)
    have h2 := Finset.card_erase_add_one hwf.1
    rw [e1, Circ.opCount, Circ.opCount, opCount]
    omega

/-- The compiled circuit of an elementary program is elementary. -/
theorem elem_alloc (c : DynCirc n) : ∀ (L : Finset ℕ) (σ : {w // w ∈ L} → Fin m),
    Function.Injective σ → WF L c → peakWork L c ≤ m → c.Elem → (alloc m L σ c).Elem := by
  induction c with
  | stop => intro L σ _ _ _ _; trivial
  | prep w c ih =>
    intro L σ hσ hwf hpk he
    obtain ⟨q, hq, e1⟩ := alloc_prep_eq σ hwf.1 hpk
    rw [e1]
    exact ih _ _ (assignIns_injective hσ hq) hwf.2 (le_trans (le_max_right _ _) hpk) he
  | gate g c ih =>
    intro L σ hσ hwf hpk he
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : alloc m L σ (gate g c) = .gate (g'.map (place σ)) (alloc m L σ c) := by
      simp only [alloc, hg]
    rw [e1]
    have hg' : g'.Elem := gate_elem_of_map (f := name) (by rw [map_name_of_gateLive hg]; exact he.1)
    exact ⟨hg'.map (place_injective hσ), ih L σ hσ hwf.2 (le_trans (le_max_right _ _) hpk) he.2⟩
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L σ hσ hwf hpk he
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : alloc m L σ (meas w c₀ c₁) =
        .meas (place σ u) (alloc m L σ c₀) (alloc m L σ c₁) := by
      simp only [alloc, hu]
    rw [e1]
    exact ⟨ih₀ L σ hσ hwf.2.1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpk) he.1,
      ih₁ L σ hσ hwf.2.2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpk) he.2⟩
  | reset w c ih =>
    intro L σ hσ hwf hpk he
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : alloc m L σ (reset w c) = .meas (place σ u) (alloc m L σ c)
        (.gate (.x (place σ u)) (alloc m L σ c)) := by
      simp only [alloc, hu]
    have h1 := ih L σ hσ hwf.2 (le_trans (le_max_right _ _) hpk) he
    rw [e1]
    exact ⟨h1, trivial, h1⟩
  | discard w c ih =>
    intro L σ hσ hwf hpk he
    have e1 : alloc m L σ (discard w c) = .meas (place σ (.inr ⟨w, hwf.1⟩))
        (alloc m (L.erase w) (assignErase σ w) c)
        (.gate (.x (place σ (.inr ⟨w, hwf.1⟩))) (alloc m (L.erase w) (assignErase σ w) c)) := by
      simp only [alloc, liveWire_inr_of_mem hwf.1]
    have h1 := ih _ _ (assignErase_injective hσ w) hwf.2 (le_trans (le_max_right _ _) hpk) he
    rw [e1]
    exact ⟨h1, trivial, h1⟩

end Counts

/-! ### Compilation of a circuit of the fixed-output dynamic model with five one-qubit Cliffords -/

section Paper

variable {N : ℕ}

lemma assignEmpty_injective (m : ℕ) : Function.Injective (DynCirc.assignEmpty m) :=
  fun a => absurd a.2 (Finset.notMem_empty _)

/-- The input embedding of the compiled circuit. -/
lemma compile_inEmb (p : PaperCircuit N) :
    p.compile.inEmb = embP (DynCirc.assignEmpty (peakWork ∅ p.prog)) * p.inEmb := by
  rw [AdaptiveCircuit.inEmb, cleanEmb, dataEmb, embP, PaperCircuit.inEmb, bemb_mul_bemb,
    bemb_mul_bemb]
  congr 1
  funext j
  rw [Function.comp_apply, Function.comp_apply, zeroExt_place (assignEmpty_injective _)]
  funext t
  rcases t with (i | e) | q
  · rfl
  · exact e.elim
  · simp only [Sum.elim_inr]
    rw [zeroExt_apply_of_not_mem]
    rintro ⟨a, -⟩
    exact absurd a.2 (Finset.notMem_empty _)

/-- **The data channel of the compiled circuit is the channel of the program.** -/
theorem compile_channel (p : PaperCircuit N) (hp : p.WF) (k : ℕ)
    (X : Matrix (Fin N × Fin k) (Fin N × Fin k) ℂ) :
    ∑ i, ∑ v, conjRef k (p.compile.branch i v) X = (p.kraus.map fun K => conjRef k K X).sum := by
  set m := peakWork ∅ p.prog
  set F : Op (Pos p.n m) → Matrix (Bits (Fin p.n) × Fin k) (Bits (Fin p.n) × Fin k) ℂ :=
    fun R => ∑ v : Bits (Empty ⊕ Fin m),
      conjRef k (outRow p.n v * R * embP (DynCirc.assignEmpty m)) (conjRef k p.inEmb X) with hF
  calc ∑ i, ∑ v, conjRef k (p.compile.branch i v) X
      = ∑ i : Fin p.compile.circ.recs.length, F (p.compile.circ.recs[(i : ℕ)]) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
        rw [branch_eq_outRow, compile_inEmb, ← conjRef_mul, List.get_eq_getElem]
        congr 1
        simp only [Matrix.mul_assoc]
        rfl
    _ = (p.compile.circ.recs.map F).sum := Fin.sum_univ_fun_getElem _ _
    _ = ((DynCirc.kraus ∅ p.prog).map fun K => conjRef k K (conjRef k p.inEmb X)).sum :=
        alloc_channel p.prog ∅ _ (assignEmpty_injective m) hp le_rfl k _
    _ = (p.kraus.map fun K => conjRef k K X).sum := by
        rw [PaperCircuit.kraus, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun K _ => (conjRef_mul k K p.inEmb X).symm)

/-- **`Approximates` transfers** between a program and its compiled circuit. -/
theorem compile_approximates_iff (p : PaperCircuit N) (hp : p.WF)
    (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    p.compile.Approximates U ε ↔ p.Approximates U ε := by
  constructor
  · intro h k X hX
    have h1 := h k X hX
    change TraceNormLE (∑ i, ∑ v, conjRef k (p.compile.branch i v) X -
      conjRef k (p.compile.ideal U) X) ε at h1
    rw [compile_channel p hp k X] at h1
    exact h1
  · intro h k X hX
    change TraceNormLE (∑ i, ∑ v, conjRef k (p.compile.branch i v) X -
      conjRef k (p.compile.ideal U) X) ε
    rw [compile_channel p hp k X]
    exact h k X hX

/-- The compiled circuit of an elementary program is elementary. -/
theorem compile_elem (p : PaperCircuit N) (hp : p.WF) (he : p.Elem) : p.compile.circ.Elem :=
  elem_alloc p.prog ∅ _ (assignEmpty_injective _) hp le_rfl he

/-- The compiled circuit has the same Toffoli count. -/
theorem compile_tofCount (p : PaperCircuit N) (hp : p.WF) :
    p.compile.tofCount = p.tofCount :=
  tofCount_alloc p.prog ∅ _ hp le_rfl

/-- The compiled circuit has at most three times the number of operations. -/
theorem compile_gateCount_le (p : PaperCircuit N) (hp : p.WF) :
    p.compile.gateCount ≤ 3 * p.gateCount := by
  have h1 := opCount_alloc p.prog ∅ (DynCirc.assignEmpty _) hp le_rfl
  have h2 := peakWork_le p.prog ∅
  simp only [Finset.card_empty, mul_zero, add_zero, zero_add] at h1 h2
  simp only [AdaptiveCircuit.gateCount, PaperCircuit.gateCount, Fintype.card_fin,
    Fintype.card_empty]
  omega

/-- The width of the compiled circuit is the peak width. -/
theorem compile_width (p : PaperCircuit N) : p.compile.width = p.peakWidth := by
  simp [AdaptiveCircuit.width, PaperCircuit.peakWidth, Fintype.card_sum]

end Paper

end Lower

/-- **The lower bounds of Section 10 in the fixed-output dynamic model with five one-qubit Cliffords**: for well-formed elementary families with `N ≥ 2`, `0 < ε ≤ 1/2`,
preparation, discard, reset and reuse that approximate every unitary of dimension `N` to diamond
error `ε ≤ 1/2`, with common bounds `T, G, W` on the Toffoli count, the number of operations and
the **peak** width, `T ≥ c (N √ℓ + ℓ)`, `G ≥ c (N² ℓ / log₂ (2 + N ℓ) + ℓ)` and
`W² + W T ≥ c N² ℓ`, for `N² ℓ ≥ L₀`. -/
def LowerStatementPaperModel : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).gateCount : ℝ) ≤ Gb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb ∧
      c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb ∧
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb

namespace Lower

/-- **Properties of the compilation**: for a program respecting the live discipline, the compiled
circuit is elementary if the program is, has the same data channel, the same Toffoli count, at
most three times the operations, and width equal to the peak width. -/
theorem compile_spec {N : ℕ} (p : PaperCircuit N) (hp : p.WF) :
    (p.Elem → p.compile.circ.Elem) ∧
      (∀ (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ), p.compile.Approximates U ε ↔ p.Approximates U ε) ∧
      p.compile.tofCount = p.tofCount ∧ p.compile.gateCount ≤ 3 * p.gateCount ∧
      p.compile.width = p.peakWidth :=
  ⟨compile_elem p hp, compile_approximates_iff p hp, compile_tofCount p hp,
    compile_gateCount_le p hp, compile_width p⟩

/-- **The lower bounds in the fixed-output dynamic model with five one-qubit Cliffords**, from `lowerStatement` through the
compilation under the joint caps of `LowerStatementPaperModel`, with the constant divided by three. -/
theorem lowerStatementPaperModel : LowerStatementPaperModel := by
  obtain ⟨c, L₀, hc, h⟩ := lowerStatement
  refine ⟨c / 3, L₀, by positivity, fun N hN ε h0 h1 hL F hF Tb Gb Wb hB => ?_⟩
  obtain ⟨hT, hG, hW⟩ := h N hN ε h0 h1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_elem _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    Tb (3 * Gb) Wb (fun U hU => by
      obtain ⟨hT, hG, hW⟩ := hB U hU
      refine ⟨?_, ?_, ?_⟩
      · rw [compile_tofCount _ (hF U hU).1]; exact hT
      · have h3 : ((F U).compile.gateCount : ℝ) ≤ 3 * (F U).gateCount := by
          exact_mod_cast compile_gateCount_le _ (hF U hU).1
        linarith
      · rw [compile_width]; exact hW)
  have hℓ := one_le_ell h0 h1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hX1 : 0 ≤ (N : ℝ) * Real.sqrt (ell ε) + ell ε :=
    add_nonneg (mul_nonneg hN0 (Real.sqrt_nonneg _)) (by linarith)
  have hlog : 0 ≤ Real.logb 2 (2 + N * ell ε) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hX2 : 0 ≤ (N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε :=
    add_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hlog) (by linarith)
  have hX3 : 0 ≤ (N : ℝ) ^ 2 * ell ε := mul_nonneg (sq_nonneg _) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hc.le hX1]
  · nlinarith [mul_nonneg hc.le hX2]
  · nlinarith [mul_nonneg hc.le hX3]

end Lower

namespace Lower

open DynCirc

/-! ### Examples -/

/-- One data qubit; a work qubit is entangled with the data and discarded, and a second work
qubit is then prepared on the same temporary. -/
private def exProg : DynCirc 1 :=
  .prep 0 (.gate (.cnot (.inl 0) (.inr 0)) (.discard 0
    (.prep 1 (.gate (.h (.inr 1)) (.discard 1 .stop)))))

private def exPaper : PaperCircuit 2 := ⟨1, exProg, by norm_num⟩

example : DynCirc.WF ∅ exProg := by decide

example : exPaper.peakWidth = 2 := by decide

example : exPaper.gateCount = 4 ∧ exPaper.tofCount = 0 := by decide

example : exPaper.compile.width = 2 := (compile_width exPaper).trans (by decide)

example : alloc 1 ∅ (DynCirc.assignEmpty 1) exProg =
    .gate (.cnot (.inl (.inl 0)) (.inr 0))
      (.meas (.inr 0)
        (.gate (.h (.inr 0)) (.meas (.inr 0) .stop (.gate (.x (.inr 0)) .stop)))
        (.gate (.x (.inr 0))
          (.gate (.h (.inr 0)) (.meas (.inr 0) .stop (.gate (.x (.inr 0)) .stop))))) := rfl

example : exPaper.compile.circ.Elem :=
  compile_elem exPaper (by decide) (by decide)

example (U : Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) :
    exPaper.compile.Approximates U ε ↔ exPaper.Approximates U ε :=
  compile_approximates_iff exPaper (by decide) U ε

/-- Two data qubits, a Toffoli into a work qubit, a reset, and a second work qubit. -/
private def exProg2 : DynCirc 2 :=
  .prep 0 (.gate (.toffoli (.inl 0) (.inl 1) (.inr 0)) (.reset (.inr 0)
    (.prep 1 (.gate (.cnot (.inr 1) (.inr 0)) (.discard 1 (.discard 0 .stop))))))

private def exPaper2 : PaperCircuit 4 := ⟨2, exProg2, by norm_num⟩

example : DynCirc.WF ∅ exProg2 ∧ exProg2.Elem := by decide

example : exPaper2.peakWidth = 4 ∧ exPaper2.tofCount = 1 ∧ exPaper2.gateCount = 5 := by decide

example : exPaper2.compile.tofCount = 1 := compile_tofCount exPaper2 (by decide)

example : exPaper2.compile.gateCount ≤ 15 := by
  have := compile_gateCount_le exPaper2 (by decide)
  have h5 : exPaper2.gateCount = 5 := by decide
  omega

end Lower

end Graded
