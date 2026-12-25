import GradedSynthesis.Count.Final

/-!
# Theorem 1.1 in the Clifford+T library

The manuscript counts non-Clifford gates in a fixed Clifford+$T$ library, a Toffoli in a
construction standing for a constant-size implementation (Section 1, the cost-model
paragraph before Theorem 1.1). The Lean gate library (`Semantics/Circuit.lean`) also has a
`toffoli` gate, charged one unit by `Gate.cost`, and `graded_uniform` bounds that count. This
file states the replacement of each Toffoli by the fixed exact, ancilla-free Clifford+$T$
implementation and the Clifford+T form of Theorem 1.1, as described in Appendix B.

Standing premise: the wire type `ι` has decidable equality (`[DecidableEq ι]`); `tofCT` uses it
to test whether wires coincide, so `tofCT`, both `expandTof` and every `Gate` or `Circ` statement
about them take it (`isToffoli` and `NoToffoli` do not). Statements about gate matrices or record
maps also take a finite wire type (`[Fintype ι]`).

* `Gate.tofCT c₁ c₂ tg`: the exact Clifford+T circuit of `toffoli c₁ c₂ tg`, matching the three
  cases of `tofFun`: empty if a control equals the target, one CNOT if the two controls agree,
  and otherwise the standard 7-T circuit (two `H`, six `CNOT`, four `T`, three `T†`; no global
  phase). `Gate.listOp_tofCT`: it has the same matrix as the Toffoli gate.
* `Circ.expandTof`: replace every Toffoli of a circuit by `Gate.tofCT`; measurements and every
  other gate are kept. `Circ.NoToffoli`: the circuit uses no Toffoli gate, i.e. it is a circuit
  over the Clifford+T library `{H, X, Z, S, S†, CNOT, CZ, T, T†}`, on which `Circ.tcount` is the
  worst-record number of `T` and `T†` gates.
* `Circ.recs_expandTof`, `Circ.tcount_expandTof_le`, `Circ.noToffoli_expandTof`: the expansion
  has the same record maps, at most seven times the count, and no Toffoli.
* `GradedWitness.expandTof`: the same witness with the expanded circuit (same wires, logical
  unitary, records, block and diamond error).
* **`Count.graded_uniform_cliffordT`**: Theorem 1.1 with a Toffoli-free witness.
-/

open Matrix

namespace Graded

variable {ι : Type*} [DecidableEq ι]

namespace Gate

/-- **The exact Clifford+T implementation of a Toffoli gate** (Section 1: a Toffoli stands
for a constant-size Clifford+$T$ implementation; Appendix B,
exact ancilla-free implementation). Premise: decidable equality
on the wire set `ι`. With controls `c₁, c₂` and target `tg`, in the cases of `tofFun`:
* if `c₁ = tg ∨ c₂ = tg` (the Toffoli gate is the identity): the empty list;
* else if `c₁ = c₂` (the Toffoli gate is `CNOT c₁ tg`): `[cnot c₁ tg]`;
* otherwise the standard 7-T circuit, listed in time order (`Circ.listOp` applies the head
  first): `H tg, CNOT c₂ tg, T† tg, CNOT c₁ tg, T tg, CNOT c₂ tg, T† tg, CNOT c₁ tg, T c₂, T tg,
  H tg, CNOT c₁ c₂, T c₁, T† c₂, CNOT c₁ c₂`. -/
def tofCT (c₁ c₂ tg : ι) : List (Gate ι) :=
  if c₁ = tg ∨ c₂ = tg then []
  else if c₁ = c₂ then [Gate.cnot c₁ tg]
  else
    [Gate.h tg, Gate.cnot c₂ tg, Gate.tdg tg, Gate.cnot c₁ tg, Gate.t tg, Gate.cnot c₂ tg,
      Gate.tdg tg, Gate.cnot c₁ tg, Gate.t c₂, Gate.t tg, Gate.h tg, Gate.cnot c₁ c₂,
      Gate.t c₁, Gate.tdg c₂, Gate.cnot c₁ c₂]

/-- Whether the gate is a Toffoli gate, the only gate of the library outside the Clifford+$T$
library of Section 1. No premises. -/
def isToffoli : Gate ι → Bool
  | toffoli _ _ _ => true
  | _ => false

/-- The Clifford+T replacement of one gate: `tofCT` for a Toffoli gate, the gate itself for every
other gate (Appendix B, using the fixed
exact implementation `tofCT`). Premise: decidable equality on the wire set `ι`. -/
def expandTof : Gate ι → List (Gate ι)
  | toffoli c₁ c₂ tg => tofCT c₁ c₂ tg
  | g => [g]

/-! ### Helper lemmas for `listOp_tofCT` -/

section Helpers

variable [Fintype ι]

private lemma op_cnot' (c tg : ι) : (cnot c tg).op = mono (cnotFun c tg) (fun _ => 1) := rfl
private lemma op_t' (i : ι) : (t i).op = mono id (phaseOn i omega8) := rfl
private lemma op_tdg' (i : ι) : (tdg i).op = mono id (phaseOn i omega8inv) := rfl

private lemma mul_oneQ_apply' (A : Op ι) (i : ι) (g : Matrix Bool Bool ℂ) (z z' : Bits ι) :
    (A * oneQ i g) z z' = ∑ b : Bool, A z (Function.update z' i b) * g b (z' i) := by
  rw [Matrix.mul_apply]
  simp_rw [oneQ_apply_sum, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

private lemma diag_comm_oneQ (i : ι) (g : Matrix Bool Bool ℂ) (θ : Bits ι → ℂ)
    (hθ : ∀ x b, θ (Function.update x i b) = θ x) :
    mono id θ * oneQ i g = oneQ i g * mono id θ := by
  rw [mono_id_eq_diagonal]
  ext z z'
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, oneQ_apply]
  split_ifs with h
  · have : θ z = θ z' := by rw [h, hθ]
    rw [this, mul_comm]
  · simp

private lemma hconj_ccz {c₁ c₂ tg : ι} (h1 : c₁ ≠ tg) (h2 : c₂ ≠ tg) :
    oneQ tg hadamardMat * (mono id (fun x => if x c₁ && x c₂ && x tg then -1 else 1) *
      oneQ tg hadamardMat) = (toffoli c₁ c₂ tg).op := by
  ext z z'
  rw [← Matrix.mul_assoc, mul_oneQ_apply', Fintype.sum_bool]
  simp only [mul_mono_apply, id, oneQ_apply, Function.update_idem, Function.update_self,
    Function.update_of_ne h1, Function.update_of_ne h2]
  show _ = mono (tofFun c₁ c₂ tg) (fun _ => 1) z z'
  rw [mono_apply]
  simp only [tofFun, h1, h2, or_self, if_false]
  have hs := invSqrt2_mul_self
  by_cases hz : z = Function.update z' tg (z tg)
  · have key : ∀ v, z = Function.update z' tg v ↔ z tg = v := fun v =>
      ⟨fun h => by rw [h, Function.update_self], fun h => by rw [← h]; exact hz⟩
    rw [if_pos hz, if_pos hz]
    simp only [key]
    generalize z tg = a
    generalize z' tg = a'
    generalize (z' c₁ && z' c₂) = p
    cases a <;> cases a' <;> cases p <;> simp [hadamardMat] <;>
      first | ring1 | linear_combination (2 : ℂ) * hs
  · have key : ∀ v, ¬ z = Function.update z' tg v := fun v h => hz (by
      have : z tg = v := by rw [h, Function.update_self]
      rw [this]; exact h)
    rw [if_neg hz, if_neg hz, if_neg (key _)]
    simp

private lemma tof_assemble {c₁ c₂ tg : ι} (h1 : c₁ ≠ tg) (h2 : c₂ ≠ tg)
    (φ₁ φ₂ : Bits ι → Bits ι) (θ₁ θ₂ : Bits ι → ℂ) (hφ₁ : φ₁ = id) (hφ₂ : φ₂ = id)
    (hθ₂ : ∀ x b, θ₂ (Function.update x tg b) = θ₂ x)
    (hθ : ∀ x, θ₂ x * θ₁ x = if x c₁ && x c₂ && x tg then -1 else 1) :
    mono φ₂ θ₂ * (oneQ tg hadamardMat * (mono φ₁ θ₁ * oneQ tg hadamardMat)) =
      (toffoli c₁ c₂ tg).op := by
  subst hφ₁ hφ₂
  rw [← Matrix.mul_assoc, diag_comm_oneQ tg hadamardMat θ₂ hθ₂, Matrix.mul_assoc,
    ← Matrix.mul_assoc (mono id θ₂), mono_mul_mono]
  rw [← hconj_ccz h1 h2]
  congr 3
  funext x
  exact hθ x

private lemma omega8_mul_omega8inv : omega8 * omega8inv = 1 := by
  rw [omega8_eq, omega8inv_eq]
  linear_combination (2 : ℂ) * invSqrt2_mul_self - invSqrt2 * invSqrt2 * Complex.I_mul_I

private lemma omega8_sq' : omega8 ^ 2 = Complex.I := by
  rw [omega8_eq]
  linear_combination (2 * Complex.I) * invSqrt2_mul_self + invSqrt2 * invSqrt2 * Complex.I_mul_I

private lemma omega8_pow_four : omega8 ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, omega8_sq', Complex.I_sq]

private lemma omega8_pow_eight : omega8 ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, omega8_pow_four]
  norm_num

private lemma omega8inv_eq_pow : omega8inv = omega8 ^ 7 := by
  linear_combination (-omega8inv) * omega8_pow_eight + omega8 ^ 7 * omega8_mul_omega8inv

private lemma omega8_pow_mod (n : ℕ) : omega8 ^ n = omega8 ^ (n % 8) := by
  conv_lhs => rw [← Nat.mod_add_div n 8]
  rw [pow_add, pow_mul, omega8_pow_eight, one_pow, mul_one]

end Helpers

/-- **The Clifford+T circuit `tofCT` implements the Toffoli gate exactly** (Section 1;
Appendix B: the fixed exact implementation): for all wires
`c₁ c₂ tg` of any finite wire set with decidable equality, the product of the gate matrices of
`tofCT c₁ c₂ tg` (in time order) equals the matrix of `toffoli c₁ c₂ tg`, with no global phase. -/
theorem listOp_tofCT [Fintype ι] (c₁ c₂ tg : ι) :
    Circ.listOp (tofCT c₁ c₂ tg) = (toffoli c₁ c₂ tg).op := by
  unfold tofCT
  by_cases h : c₁ = tg ∨ c₂ = tg
  · rw [if_pos h]
    show (1 : Op ι) = mono (tofFun c₁ c₂ tg) (fun _ => 1)
    have : tofFun c₁ c₂ tg = id := by funext x; simp [tofFun, h]
    rw [this, mono_id_one]
  · rw [if_neg h]
    rw [not_or] at h
    obtain ⟨h1, h2⟩ := h
    by_cases h12 : c₁ = c₂
    · rw [if_pos h12]
      subst h12
      show 1 * mono (cnotFun c₁ tg) (fun _ => 1) = mono (tofFun c₁ c₁ tg) (fun _ => 1)
      rw [Matrix.one_mul]
      congr 1
      funext x
      simp [cnotFun, tofFun, h1]
    · rw [if_neg h12]
      rw [show [Gate.h tg, Gate.cnot c₂ tg, Gate.tdg tg, Gate.cnot c₁ tg, Gate.t tg,
          Gate.cnot c₂ tg, Gate.tdg tg, Gate.cnot c₁ tg, Gate.t c₂, Gate.t tg, Gate.h tg,
          Gate.cnot c₁ c₂, Gate.t c₁, Gate.tdg c₂, Gate.cnot c₁ c₂] =
          [Gate.h tg] ++ [Gate.cnot c₂ tg, Gate.tdg tg, Gate.cnot c₁ tg, Gate.t tg,
            Gate.cnot c₂ tg, Gate.tdg tg, Gate.cnot c₁ tg, Gate.t c₂, Gate.t tg] ++ [Gate.h tg] ++
            [Gate.cnot c₁ c₂, Gate.t c₁, Gate.tdg c₂, Gate.cnot c₁ c₂] from rfl,
        Circ.listOp_append, Circ.listOp_append, Circ.listOp_append]
      simp only [Circ.listOp, Matrix.one_mul, op_h, op_cnot', op_t', op_tdg', mono_mul_mono]
      apply tof_assemble h1 h2
      · funext x
        funext k
        simp only [Function.comp, id]
        by_cases hk : k = tg
        · subst hk
          simp only [cnotFun, h1, h2, if_false, Function.update_self,
            Function.update_of_ne h1, Function.update_of_ne h2]
          cases x c₁ <;> cases x c₂ <;> cases x k <;> rfl
        · simp only [cnotFun, h1, h2, if_false, Function.update_of_ne hk]
      · funext x
        simp only [Function.comp, id]
        exact cnotFun_involutive c₁ c₂ x
      · intro x b
        simp [phaseOn, cnotFun, h1, h2, h12]
      · intro x
        simp only [phaseOn, cnotFun, id, h1, h2, h12, if_false, Function.update_self,
          Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h12,
          one_mul, mul_one]
        rw [omega8inv_eq_pow]
        cases x c₁ <;> cases x c₂ <;> cases x tg <;> simp <;> ring_nf <;>
          rw [omega8_pow_mod] <;> norm_num [omega8_pow_four]

/-- The replacement of one gate has the gate's matrix (`listOp_tofCT` for a Toffoli gate, trivial
otherwise; Appendix B: the replacement is exact). Premises: a finite
wire set with decidable equality; any gate `g`. -/
theorem listOp_expandTof [Fintype ι] (g : Gate ι) : Circ.listOp g.expandTof = g.op := by
  cases g with
  | toffoli c₁ c₂ tg => exact listOp_tofCT c₁ c₂ tg
  | _ => simp [expandTof, Circ.listOp]

/-- `tofCT` charges at most seven units: its `Gate.cost` sum is at most `7` (Section 1:
constant size; the factor 7 of `Circ.tcount_expandTof_le`). Premise: decidable equality on the
wire set `ι`. -/
theorem cost_tofCT_le (c₁ c₂ tg : ι) : ((tofCT c₁ c₂ tg).map Gate.cost).sum ≤ 7 := by
  unfold tofCT
  split_ifs <;> simp [Gate.cost]

/-- The replacement of one gate charges at most seven times the gate's cost:
`(g.expandTof.map cost).sum ≤ 7 * g.cost` (Appendix B: at most
seven). Premise: decidable equality on the wire set `ι`. -/
theorem cost_expandTof_le (g : Gate ι) : (g.expandTof.map Gate.cost).sum ≤ 7 * g.cost := by
  cases g with
  | toffoli c₁ c₂ tg => simpa [expandTof, Gate.cost] using cost_tofCT_le c₁ c₂ tg
  | _ => simp [expandTof, Gate.cost]

/-- The replacement of one gate contains no Toffoli gate (it lies in the Clifford+$T$ library of
Section 1). Premises: decidable equality on the wire set `ι`; `h : g' ∈ g.expandTof`, for
gates `g g'`. -/
theorem isToffoli_of_mem_expandTof {g g' : Gate ι} (h : g' ∈ g.expandTof) :
    g'.isToffoli = false := by
  revert h
  cases g with
  | toffoli c₁ c₂ tg =>
    intro hm
    simp only [expandTof, tofCT] at hm
    split_ifs at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
      first
      | rfl
      | rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> rfl
  | _ => intro hm; simp only [expandTof, List.mem_singleton] at hm; subst hm; rfl

end Gate

namespace Circ

/-- **Replace every Toffoli gate of a circuit by its exact Clifford+T circuit** `Gate.tofCT`
(Appendix B). Premise: decidable equality on the wire set `ι`.
Measurements, their branching and every non-Toffoli gate are kept in place; the wire set is
unchanged. -/
def expandTof : Circ ι → Circ ι
  | stop => stop
  | gate g c => seq (ofList g.expandTof) (expandTof c)
  | meas i c₀ c₁ => meas i (expandTof c₀) (expandTof c₁)

/-- **The circuit uses no Toffoli gate** on any branch: it is a circuit over the Clifford+T
library `{H, X, Z, S, S†, CNOT, CZ, T, T†}` of Section 1, so its `tcount` is the worst-record
number of `T` and `T†` gates (`Gate.cost`). No premises. -/
def NoToffoli : Circ ι → Prop
  | stop => True
  | gate g c => g.isToffoli = false ∧ NoToffoli c
  | meas _ c₀ c₁ => NoToffoli c₀ ∧ NoToffoli c₁

omit [DecidableEq ι] in
private lemma noToffoli_seq {c d : Circ ι} (hc : c.NoToffoli) (hd : d.NoToffoli) :
    (seq c d).NoToffoli := by
  induction c with
  | stop => exact hd
  | gate g c ih => exact ⟨hc.1, ih hc.2⟩
  | meas i c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ hc.1, ih₁ hc.2⟩

omit [DecidableEq ι] in
private lemma noToffoli_ofList {gs : List (Gate ι)} (h : ∀ g ∈ gs, g.isToffoli = false) :
    (ofList gs).NoToffoli := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    exact ⟨h g List.mem_cons_self, ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')⟩

/-- **The expansion has the same record maps** (Appendix B: the
replacement is exact): for any finite wire set with decidable equality and any circuit `c`,
`(expandTof c).recs = c.recs`, as lists (same records, in the same order, with the same
matrices). -/
theorem recs_expandTof [Fintype ι] (c : Circ ι) : (expandTof c).recs = c.recs := by
  induction c with
  | stop => rfl
  | gate g c ih => simp [expandTof, recs_seq, recs_ofList, Gate.listOp_expandTof, ih, recs]
  | meas i c₀ c₁ ih₀ ih₁ => simp [expandTof, recs, ih₀, ih₁]

/-- **The expansion charges at most seven times the count** (Appendix B, worst-record non-Clifford count): for any
circuit `c`, `(expandTof c).tcount ≤ 7 * c.tcount`. Premise: decidable equality on the wire
set `ι`. -/
theorem tcount_expandTof_le (c : Circ ι) : (expandTof c).tcount ≤ 7 * c.tcount := by
  induction c with
  | stop => simp [expandTof, tcount]
  | gate g c ih =>
    have hg := Gate.cost_expandTof_le g
    simp only [expandTof, tcount_seq, tcount_ofList, tcount]
    omega
  | meas i c₀ c₁ ih₀ ih₁ =>
    simp only [expandTof, tcount]
    omega

/-- **The expansion is a Clifford+T circuit**: `expandTof c` has no Toffoli gate, for any
circuit `c` (Section 1). Premise: decidable equality on the wire set `ι`. -/
theorem noToffoli_expandTof (c : Circ ι) : (expandTof c).NoToffoli := by
  induction c with
  | stop => trivial
  | gate g c ih =>
    exact noToffoli_seq (noToffoli_ofList fun g' hg' => Gate.isToffoli_of_mem_expandTof hg') ih
  | meas i c₀ c₁ ih₀ ih₁ => exact ⟨ih₀, ih₁⟩

/-- **The expansion implements the same logical operator**: for any finite wire set `ι` and
finite logical index type `K` with decidable equality, any embedding `E` and logical matrix `V`,
if `c` implements `V` on `E` (`Implements`: every complete record acts as `γ_h V`, `γ_h ≥ 0`,
`∑ γ_h² = 1`; Theorem 1.1's record criterion in Section 1), then so does `expandTof c`.
(The same amplitudes witness it, since the record maps agree by `recs_expandTof`.) -/
theorem implements_expandTof [Fintype ι] {K : Type*} [Fintype K] [DecidableEq K] {c : Circ ι}
    {E : Matrix (Bits ι) K ℂ} {V : Matrix K K ℂ} (h : Implements c E V) :
    Implements (expandTof c) E V := by
  unfold Implements
  rw [recs_expandTof]
  exact h

end Circ

namespace GradedWitness

variable {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}

/-- **The graded witness with every Toffoli replaced by its exact Clifford+T circuit**
(Appendix B). Premise: a graded witness `w` for `U` at error `ε`. The
data qubits, persistent work wires, temporary wires, logical unitary `V`, records (through
`Circ.implements_expandTof`) and diamond error are those of `w`; the circuit is
`w.circ.expandTof`. -/
noncomputable def expandTof (w : GradedWitness N U ε) : GradedWitness N U ε where
  n := w.n
  A := w.A
  T := w.T
  circ := w.circ.expandTof
  V := w.V
  dim_le := w.dim_le
  records := Circ.implements_expandTof w.records
  diamond := w.diamond

/-- The expanded witness has the same logical unitary (Appendix B: the
replacement is exact). Premise: a graded witness `w`. -/
theorem expandTof_V (w : GradedWitness N U ε) : w.expandTof.V = w.V := by
  rfl

/-- The expanded witness has the same actual clean block (Section 1: clean block
`J^† V J`; Appendix B). Premise: a graded witness `w`. -/
theorem block_expandTof (w : GradedWitness N U ε) : w.expandTof.block = w.block := by
  rfl

/-- The expanded witness has the same peak live width (the replacement is ancilla-free; `W` of
Theorem 1.1; Appendix B). Premise: a graded witness `w`. -/
theorem width_expandTof (w : GradedWitness N U ε) : w.expandTof.width = w.width := by
  rfl

/-- The expanded witness has at most seven times the worst-record count (Appendix B: at most seven). Premise: a graded witness `w`. -/
theorem tcount_expandTof_le (w : GradedWitness N U ε) : w.expandTof.tcount ≤ 7 * w.tcount := by
  exact Circ.tcount_expandTof_le w.circ

/-- The circuit of the expanded witness has no Toffoli gate (a Clifford+T circuit,
Section 1). Premise: a graded witness `w`. -/
theorem noToffoli_expandTof (w : GradedWitness N U ε) : w.expandTof.circ.NoToffoli := by
  exact Circ.noToffoli_expandTof w.circ

end GradedWitness

namespace Count

/-- **Theorem 1.1 (uniform gate synthesis) in the Clifford+T library of
Section 1.** There is an absolute constant `C > 0` such that for every `N ≥ 2`, every
`U ∈ U(N)` and every `ε` with `0 < ε ≤ 1/2` there is a graded witness `w` (a finite adaptive
circuit whose every complete record acts as `γ_h V`, with full-output diamond error at most `ε`)
whose circuit uses no Toffoli gate (`Circ.NoToffoli`: a Clifford+T circuit, so `w.tcount` is its
worst-record number of `T` and `T†` gates), with worst-record count and number of wires at most
`C (N √ℓ + ℓ)`, `ℓ = log₂(1/ε)`. It follows from `graded_uniform` through
`GradedWitness.expandTof` (constant `7 C`; Appendix B). -/
theorem graded_uniform_cliffordT :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ w : GradedWitness N U ε, w.circ.NoToffoli ∧
        (w.tcount : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) ∧
        (w.width : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) := by
  obtain ⟨C, hC, h⟩ := graded_uniform
  refine ⟨7 * C, by positivity, fun N hN U hU ε h0 h1 => ?_⟩
  obtain ⟨w, hT, hW⟩ := h N hN U hU ε h0 h1
  refine ⟨w.expandTof, w.noToffoli_expandTof, ?_, ?_⟩
  · have h7 : (w.expandTof.tcount : ℝ) ≤ 7 * w.tcount := by exact_mod_cast w.tcount_expandTof_le
    nlinarith
  · rw [w.width_expandTof]
    have h0' : (0 : ℝ) ≤ w.width := Nat.cast_nonneg _
    nlinarith

end Count

end Graded
