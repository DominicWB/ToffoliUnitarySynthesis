import GradedSynthesis.Haar.Base
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Density of the Clifford+T alphabet from the universality of `{H, T, CNOT}`

`ct_dense` (the density hypothesis of `bhh_design` for the alphabet `ctGate`) is derived from one
published input, the universality of the basis `{H, σ_z^{1/4}, Λ₁(σ_x)}` of
Boykin–Mor–Pulver–Roychowdhury–Vatan, stated for a register of two qubits (`bmprv_universal`).

**Derivation** (connectedness of `SU(4)` is not used). Let `S` be the set of products of letters
`ctGate` and `K` its closure. Every letter has determinant one and `SU(4)` is closed, so `K ⊆ SU(4)`
(`CTUniv.closure_subset_su`). Every BMPRV generator is a unimodular scalar times a letter
(`CTUniv.bmprvGate_eq`: `T = e^{iπ/8} (e^{-iπ/8} T)`, `CNOT = e^{-iπ/4} (e^{iπ/4} CNOT)`), so every
BMPRV word is a unimodular scalar times an element of `S` (`CTUniv.bmprv_word`). The set `S¹·K` is
the image of the compact set `S¹ × K` under scalar multiplication, hence closed
(`CTUniv.isClosed_phaseK`), so by universality it contains every unitary
(`CTUniv.unitary_mem_phaseK`). For `V = λW ∈ SU(4)` with `|λ| = 1` and `W ∈ K`, taking determinants
gives `λ⁴ = 1`, so `λ = i^m` (`CTUniv.fourth_root`). Finally `i·I = (e^{iπ/4} CNOT)²` is a word
(`CTUniv.I_smul_one_mem`) and `K` is stable under left multiplication by words
(`CTUniv.mul_mem_closure`), so `V = (i·I)^m W ∈ K` (`CTUniv.I_pow_smul_mem`).
-/

open Matrix

namespace Graded

/-! ### The published input -/

/-- The gates of the Boykin–Mor–Pulver–Roychowdhury–Vatan basis `H, σ_z^{1/4}, Λ₁(σ_x)` acting on the
qubits of a two-qubit register (library matrices `Gate.op` on the wires `Fin 2`, computational basis
`Bits (Fin 2)`): `H = (σ_x + σ_z)/√2` on wire `0` or `1`; `σ_z^{1/4} = T = diag(1, e^{iπ/4})` on wire
`0` or `1`; `Λ₁(σ_x) = CNOT` with control `0` and target `1`, or control `1` and target `0`. -/
noncomputable def bmprvGate : Fin 6 → Op (Fin 2) :=
  ![(Gate.h (0 : Fin 2)).op, (Gate.h (1 : Fin 2)).op, (Gate.t (0 : Fin 2)).op,
    (Gate.t (1 : Fin 2)).op, (Gate.cnot (0 : Fin 2) 1).op, (Gate.cnot (1 : Fin 2) 0).op]

open scoped Matrix.Norms.L2Operator in
/-- **Published input (universality of `{H, σ_z^{1/4}, CNOT}`).** P. O. Boykin, T. Mor, M. Pulver,
V. Roychowdhury, F. Vatan, *A new universal and fault-tolerant quantum basis*, Inf. Process. Lett.
75 (2000) 101–107 (arXiv:quant-ph/9906054v1, *On universal and fault-tolerant quantum computing*).
The preprint abstract states that "A novel universal and
fault-tolerant basis (set of gates) for quantum computation is described." The basis is eq. (2),
"our basis consists of the following three gates `H, σ_z^{1/4}, Λ₁(σ_x)`", with
`H = (σ_x + σ_z)/√2`, `σ_z^{1/4} = diag(1, e^{iπ/4})` and `Λ₁(σ_x)` the controlled-NOT (eq. (1)).
Universality is the claim of §3 "A proof of universality" (no theorem number): "H and σ_z^{1/4}
form a dense set in SU(2)", i.e. "for any element of SU(2) and desired degree of precision, there
exists a finite product of H and σ_z^{1/4} that approximates it to this desired degree of
precision", and "Next we observe that for universal quantum computation all that is needed is
∧₁(σ_x) and SU(2) [4]", [4] being Barenco et al., Phys. Rev. A 52 (1995) 3457 (exact decomposition
of every unitary on `n` bits into these gates, no ancillas). It concludes: "Since
∧₁(σ_x) and SU(2) form a universal basis for quantum computation [4], it completes the proof of
universality of our basis." The same result for `{H, S, CNOT, T}` (with `S = T²`) is in
Nielsen–Chuang, *Quantum Computation and Quantum Information*, §4.5.3.

**Relation to the Lean statement.** "Universal" is used in the standard sense (Nielsen–Chuang
§4.5.3): every unitary on the register is approximated to arbitrary accuracy, up to an unobservable
global phase, by a finite product of basis gates acting on its qubits, the error being the operator
norm `max_{‖ψ‖ = 1} ‖(U − V)ψ‖` (the norm of `Matrix.Norms.L2Operator`). The statement is that claim
for a register of two qubits (`Op (Fin 2)`), whose basis gates are `H` and `T` on either wire and
`CNOT` with either wire as control (`bmprvGate`); the order of the factors is immaterial since all
words are allowed. The global phase `e^{iθ}` is part of the published notion and cannot be dropped:
every word has determinant in `{±1, ±i}`. -/
axiom bmprv_universal (U : Op (Fin 2)) (hU : U ∈ Matrix.unitaryGroup (Bits (Fin 2)) ℂ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w : List (Fin 6), ∃ θ : ℝ,
      ‖Complex.exp ((θ : ℂ) * Complex.I) • (w.map bmprvGate).prod - U‖ < ε

/-! ### Derivation of the density of the alphabet -/

namespace CTUniv

open CTAlph

/-- Products of letters of the alphabet. -/
abbrev ctSet : Set (Op (Fin 2)) := {U | ∃ w : List (Fin 11), U = (w.map ctGate).prod}

lemma mul_mem_ctSet {A B : Op (Fin 2)} (hA : A ∈ ctSet) (hB : B ∈ ctSet) : A * B ∈ ctSet := by
  obtain ⟨v, rfl⟩ := hA
  obtain ⟨w, rfl⟩ := hB
  exact ⟨v ++ w, by rw [List.map_append, List.prod_append]⟩

lemma ctSet_subset_su :
    ctSet ⊆ (Matrix.specialUnitaryGroup (Bits (Fin 2)) ℂ : Set (Op (Fin 2))) := by
  rintro _ ⟨w, rfl⟩
  refine Submonoid.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact ctGate_mem i

lemma isClosed_su :
    IsClosed (Matrix.specialUnitaryGroup (Bits (Fin 2)) ℂ : Set (Op (Fin 2))) := by
  have e : (Matrix.specialUnitaryGroup (Bits (Fin 2)) ℂ : Set (Op (Fin 2))) =
      (Matrix.unitaryGroup (Bits (Fin 2)) ℂ : Set (Op (Fin 2))) ∩ {U | U.det = 1} := by
    ext U
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_setOf_eq,
      Matrix.mem_specialUnitaryGroup_iff]
  rw [e]
  exact isCompact_unitaryGroup.isClosed.inter
    (isClosed_eq continuous_id.matrix_det continuous_const)

lemma closure_subset_su :
    closure ctSet ⊆ (Matrix.specialUnitaryGroup (Bits (Fin 2)) ℂ : Set (Op (Fin 2))) :=
  closure_minimal ctSet_subset_su isClosed_su

lemma cnot01_mul_self : (Gate.cnot (0 : Fin 2) 1).op * (Gate.cnot (0 : Fin 2) 1).op = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.1 (Gate.cnot (0 : Fin 2) 1).op_mem_unitaryGroup
  rwa [Matrix.star_eq_conjTranspose, cnot_op_conjT] at h

lemma cexp_pi_div_two : cexp (Real.pi / 2) = Complex.I := exp_pi_div_two_I

lemma cexp_zero : cexp 0 = 1 := by simp [cexp]

/-- `i·I = (e^{iπ/4} CNOT)²` is a word. -/
lemma I_smul_one_mem : Complex.I • (1 : Op (Fin 2)) ∈ ctSet := by
  refine ⟨[7, 7], ?_⟩
  rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
    mul_one, ctGate_7, smul_mul_smul_comm, cnot01_mul_self, cexp_mul_cexp,
    show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring, cexp_pi_div_two]

/-- The closure of the words is stable under left multiplication by words. -/
lemma mul_mem_closure {s k : Op (Fin 2)} (hs : s ∈ ctSet) (hk : k ∈ closure ctSet) :
    s * k ∈ closure ctSet := by
  have hcont : Continuous fun M : Op (Fin 2) => s * M := continuous_const.matrix_mul continuous_id
  refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨k, hk, rfl⟩)
  rintro _ ⟨M, hM, rfl⟩
  exact mul_mem_ctSet hs hM

lemma I_pow_smul_mem (m : ℕ) {k : Op (Fin 2)} (hk : k ∈ closure ctSet) :
    Complex.I ^ m • k ∈ closure ctSet := by
  induction m with
  | zero => simpa using hk
  | succ m ih =>
    have h := mul_mem_closure I_smul_one_mem ih
    rwa [smul_one_mul, smul_smul, ← pow_succ'] at h

/-- The fourth roots of unity are the powers of `i`. -/
lemma fourth_root {c : ℂ} (h : c ^ 4 = 1) : ∃ m : ℕ, c = Complex.I ^ m := by
  have h' : (c - 1) * (c + 1) * (c - Complex.I) * (c + Complex.I) = 0 := by
    linear_combination h + (1 - c ^ 2) * Complex.I_sq
  rcases mul_eq_zero.1 h' with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact ⟨0, by linear_combination h3⟩
      · exact ⟨2, by linear_combination h3 - Complex.I_sq⟩
    · exact ⟨1, by linear_combination h2⟩
  · exact ⟨3, by linear_combination h1 - Complex.I * Complex.I_sq⟩

/-- Every BMPRV generator is a unimodular scalar times a letter. -/
lemma bmprvGate_eq (m : Fin 6) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ i : Fin 11, bmprvGate m = c • ctGate i := by
  fin_cases m
  · exact ⟨1, norm_one, 1, by rw [ctGate_1, one_smul]; rfl⟩
  · exact ⟨1, norm_one, 2, by rw [ctGate_2, one_smul]; rfl⟩
  · refine ⟨cexp (Real.pi / 8), norm_expI _, 3, ?_⟩
    rw [ctGate_3, smul_smul, cexp_mul_cexp, show Real.pi / 8 + -(Real.pi / 8) = 0 by ring,
      cexp_zero, one_smul]
    rfl
  · refine ⟨cexp (Real.pi / 8), norm_expI _, 4, ?_⟩
    rw [ctGate_4, smul_smul, cexp_mul_cexp, show Real.pi / 8 + -(Real.pi / 8) = 0 by ring,
      cexp_zero, one_smul]
    rfl
  · refine ⟨cexp (-(Real.pi / 4)), norm_expI _, 7, ?_⟩
    rw [ctGate_7, smul_smul, cexp_mul_cexp, show -(Real.pi / 4) + Real.pi / 4 = 0 by ring,
      cexp_zero, one_smul]
    rfl
  · refine ⟨cexp (-(Real.pi / 4)), norm_expI _, 9, ?_⟩
    rw [ctGate_9, smul_smul, cexp_mul_cexp, show -(Real.pi / 4) + Real.pi / 4 = 0 by ring,
      cexp_zero, one_smul]
    rfl

/-- Every BMPRV word is a unimodular scalar times a word in the alphabet. -/
lemma bmprv_word (w : List (Fin 6)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ v : List (Fin 11), (w.map bmprvGate).prod = c • (v.map ctGate).prod := by
  induction w with
  | nil => exact ⟨1, norm_one, [], by simp⟩
  | cons m w ih =>
    obtain ⟨c, hc, v, hv⟩ := ih
    obtain ⟨c', hc', i, hi⟩ := bmprvGate_eq m
    refine ⟨c' * c, by rw [norm_mul, hc, hc', one_mul], i :: v, ?_⟩
    rw [List.map_cons, List.prod_cons, hv, hi, List.map_cons, List.prod_cons, smul_mul_smul_comm]

/-- `S¹·K`, the unimodular multiples of limits of words. -/
def phaseK : Set (Op (Fin 2)) :=
  (fun p : ℂ × Op (Fin 2) => p.1 • p.2) '' (Metric.sphere (0 : ℂ) 1 ×ˢ closure ctSet)

lemma isCompact_closure_ctSet : IsCompact (closure ctSet) :=
  isCompact_unitaryGroup.of_isClosed_subset isClosed_closure fun _ hU =>
    (Matrix.mem_specialUnitaryGroup_iff.1 (closure_subset_su hU)).1

lemma isClosed_phaseK : IsClosed phaseK :=
  (((isCompact_sphere (0 : ℂ) 1).prod isCompact_closure_ctSet).image continuous_smul).isClosed

lemma smul_mem_phaseK {c : ℂ} (hc : ‖c‖ = 1) {s : Op (Fin 2)} (hs : s ∈ ctSet) :
    c • s ∈ phaseK :=
  ⟨(c, s), ⟨mem_sphere_zero_iff_norm.2 hc, subset_closure hs⟩, rfl⟩

open scoped Matrix.Norms.L2Operator in
/-- By universality, `S¹·K` contains every unitary. -/
lemma unitary_mem_phaseK {U : Op (Fin 2)} (hU : U ∈ Matrix.unitaryGroup (Bits (Fin 2)) ℂ) :
    U ∈ phaseK := by
  refine isClosed_phaseK.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨w, θ, hw⟩ := bmprv_universal U hU ε hε
  obtain ⟨c, hc, v, hv⟩ := bmprv_word w
  refine ⟨(Complex.exp ((θ : ℂ) * Complex.I) * c) • (v.map ctGate).prod,
    smul_mem_phaseK (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hc, one_mul]) ⟨v, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, mul_smul, ← hv]
  exact hw

end CTUniv

open CTUniv in
/-- **Density of the two-qubit Clifford+T alphabet** (derived from
the published `bmprv_universal`). The determinant-normalised two-qubit Clifford+T gates `ctGate`
generate a dense subgroup of `SU(4)`: the closure of their products is `SU(4)` (the density
hypothesis of `bhh_design`, in the proof of the balancing lemma of the construction with a cubic
amplification step). -/
theorem ct_dense : closure {U : Op (Fin 2) | ∃ w : List (Fin 11), U = (w.map ctGate).prod} =
    (Matrix.specialUnitaryGroup (Bits (Fin 2)) ℂ : Set (Op (Fin 2))) := by
  refine Set.Subset.antisymm closure_subset_su fun V hV => ?_
  have hV' := Matrix.mem_specialUnitaryGroup_iff.1 hV
  obtain ⟨⟨c, W⟩, ⟨-, hW⟩, hcW⟩ := unitary_mem_phaseK hV'.1
  simp only at hcW
  subst hcW
  have hWdet := (Matrix.mem_specialUnitaryGroup_iff.1 (closure_subset_su hW)).2
  have h4 : c ^ 4 = 1 := by
    have h := hV'.2
    rwa [Matrix.det_smul, CTAlph.card_bits2, hWdet, mul_one] at h
  obtain ⟨m, rfl⟩ := fourth_root h4
  exact I_pow_smul_mem m hW

end Graded
