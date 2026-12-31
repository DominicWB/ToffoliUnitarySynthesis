import GradedSynthesis.Haar.Fnorm
import GradedSynthesis.Prob.FinLaw
import Mathlib.Analysis.SpecialFunctions.Log.Base
import GradedSynthesis.Haar.Base
import GradedSynthesis.Haar.CTUniversal
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Haar measure, unitary designs and the finite gate alphabet

These are the published inputs of the balancing lemma of the construction with a cubic
amplification step (docs/CUBIC_CONSTRUCTION.md).

* `UGrp z`, `IsHaarProb μ`, `haar_exists` and the alphabet `ctWord`/`ctGate`: `Haar/Base.lean`.
* **Published input (Meckes–Meckes 2013, Theorem 15 and Corollary 17)**:
  `meckes_concentration`.
* **Published input (Brandão–Harrow–Horodecki, Cor. 7)**: `bhh_design`, local random circuits on a
  line of qubits are relative approximate `t`-designs; relative closeness is stated in the
  completely positive order through Choi matrices (`RelDesign`). The description of that
  construction cites Definition 2, Lemma 3 and Corollary 7.
* **Density of the two-qubit Clifford+T alphabet** `ct_dense`, for the determinant-normalised
  alphabet `ctGate` of library gates (`ctWord`): a theorem, derived in `Haar/CTUniversal.lean`
  from the **published input** `bmprv_universal` (Boykin–Mor–Pulver–Roychowdhury–Vatan,
  Inf. Process. Lett. 75 (2000)).

In that construction, Haar measure is used only in the proof of the balancing lemma; its random
tree uses finite laws (`FinLaw`).
-/

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker

namespace Graded

/-- The uniform law on a nonempty finite type. -/
noncomputable def unif (α : Type*) [Fintype α] [Nonempty α] : FinLaw α where
  w _ := 1 / Fintype.card α
  nonneg _ := by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp

/-! ### Haar concentration on `U(z)` -/

section Haar

/-- **Published input (Haar concentration).** E. S. Meckes and
M. W. Meckes, *Spectral measures of powers of random matrices*, Electron. Commun. Probab. 18,
no. 78 (2013), doi:10.1214/ECP.v18-2551, arXiv:1210.2681, Theorem 15 with the Herbst argument of
Corollary 17 (`k = 1`). If `f : U(z) → ℝ` is `L`-Lipschitz for the Hilbert–Schmidt distance and
`V` is Haar distributed, then `ℙ{f(V) ≥ 𝔼f(V) + t} ≤ exp(−(z−2)t²/(12L²))` for `t > 0`. The
logarithmic Sobolev inequality with constant `6/z` for Haar measure on `U(z)` (Theorem 15, for the
unnormalised Hilbert–Schmidt (Frobenius) distance, as here) and the Herbst argument give the
stronger tail `exp(−z t²/(12L²))` (see also
E. Meckes, *The random matrix theory of the classical compact groups*, Corollary 3.15). Degenerate cases: for `z ≤ 2` the right side is at least one; an empty index type gives the
one-point group, where the event is empty; `L ≤ 0` forces `f` constant or makes the hypothesis
false. -/
axiom meckes_concentration {z : Type} [Fintype z] [DecidableEq z] (μ : Measure (UGrp z))
    (hμ : IsHaarProb μ) (f : UGrp z → ℝ) (L : ℝ)
    (hf : ∀ U V : UGrp z, |f U - f V| ≤ L * fnorm ((U : Matrix z z ℂ) - (V : Matrix z z ℂ)))
    (t : ℝ) (ht : 0 < t) :
    (μ {U | (∫ V, f V ∂μ) + t ≤ f U}).toReal ≤
      Real.exp (-(((Fintype.card z : ℝ) - 2) * t ^ 2) / (12 * L ^ 2))

end Haar

/-! ### Twirls, Choi matrices and relative designs -/

section Designs

/-- The `t`-th tensor power of a matrix, indexed by `t`-tuples. -/
def tensPow {I : Type} [Fintype I] (t : ℕ) (V : Matrix I I ℂ) :
    Matrix (Fin t → I) (Fin t → I) ℂ :=
  Matrix.of fun a b => ∏ s, V (a s) (b s)

/-- The `t`-fold twirl `X ↦ 𝔼 V^{⊗t} X V^{†⊗t}` of a finite law of matrices. -/
noncomputable def twirl {Ω : Type} [Fintype Ω] {I : Type} [Fintype I] (μ : FinLaw Ω)
    (V : Ω → Matrix I I ℂ) (t : ℕ) (X : Matrix (Fin t → I) (Fin t → I) ℂ) :
    Matrix (Fin t → I) (Fin t → I) ℂ :=
  μ.EM fun ω => tensPow t (V ω) * X * (tensPow t (V ω))ᴴ

/-- The Haar `t`-fold twirl (entrywise Bochner integrals). -/
noncomputable def haarTwirl {I : Type} [Fintype I] [DecidableEq I] (μ : Measure (UGrp I)) (t : ℕ)
    (X : Matrix (Fin t → I) (Fin t → I) ℂ) : Matrix (Fin t → I) (Fin t → I) ℂ :=
  Matrix.of fun a b =>
    ∫ U : UGrp I, (tensPow t (U : Matrix I I ℂ) * X * (tensPow t (U : Matrix I I ℂ))ᴴ) a b ∂μ

/-- The Choi matrix `Σ_{ij} E_{ij} ⊗ Φ(E_{ij})` of a map on matrices. A linear map is completely
positive iff its Choi matrix is positive semidefinite. -/
noncomputable def choi {N : Type} [Fintype N] [DecidableEq N] (Φ : Matrix N N ℂ → Matrix N N ℂ) :
    Matrix (N × N) (N × N) ℂ :=
  Matrix.of fun p q => Φ (Matrix.single p.1 q.1 1) p.2 q.2

/-- **Relative `ε`-approximate `t`-design** (BHH, Definition 2):
`(1−ε) Δ_Haar ⪯ Δ_μ ⪯ (1+ε) Δ_Haar` in the completely positive order. -/
def RelDesign {Ω : Type} [Fintype Ω] {I : Type} [Fintype I] [DecidableEq I] (μ : FinLaw Ω)
    (V : Ω → Matrix I I ℂ) (μH : Measure (UGrp I)) (t : ℕ) (ε : ℝ) : Prop :=
  (choi (twirl μ V t) - ((1 - ε : ℝ) : ℂ) • choi (haarTwirl μH t)).PosSemidef ∧
  (((1 + ε : ℝ) : ℂ) • choi (haarTwirl μH t) - choi (twirl μ V t)).PosSemidef

end Designs

/-! ### Local random circuits on a line of qubits -/

section RandomCircuits

/-- A two-qubit matrix acting on the wires `a, b` (in this order) and as the identity elsewhere. -/
noncomputable def embed2 {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι) (U : Op (Fin 2)) : Op ι :=
  Matrix.of fun x y => if ∀ w, w ≠ a → w ≠ b → x w = y w then U ![x a, x b] ![y a, y b] else 0

/-- Samples of a local random circuit of length `L` on the line of qubits `Fin (q'+2)`, with an
alphabet of `m'+1` gates: for each step an adjacent pair `(i, i+1)` and a gate index. -/
abbrev RCSamp (q' m' L : ℕ) := Fin L → Fin (q' + 1) × Fin (m' + 1)

/-- The law of the local random circuit: independent uniform pairs and uniform gates. -/
noncomputable def rcLaw (q' m' L : ℕ) : FinLaw (RCSamp q' m' L) :=
  FinLaw.pi fun _ => FinLaw.prod (unif (Fin (q' + 1))) (unif (Fin (m' + 1)))

/-- The unitary of a random-circuit sample (step `0` acts first). -/
noncomputable def rcOp {q' m' L : ℕ} (g : Fin (m' + 1) → Op (Fin 2)) (ω : RCSamp q' m' L) :
    Op (Fin (q' + 2)) :=
  ((List.ofFn fun s : Fin L =>
      embed2 (ω s).1.castSucc (ω s).1.succ (g (ω s).2)).reverse).prod

/-- **Published input (unitary designs from local random circuits).** F. G. S. L. Brandão,
A. W. Harrow, M. Horodecki, *Local random quantum circuits are approximate polynomial-designs*,
Comm. Math. Phys. 346 (2016) 397–434, Corollary 7 (with Definition 2 and Lemma 3), for qubits
(`d = 2`). For a finite inverse-closed set of algebraic gates dense in `SU(4)` under multiplication,
the proof of the balancing lemma of the construction with a cubic amplification step uses the
following polynomial consequence of the design theorem. There are constants `C, A` depending only on
the alphabet such that every length `L ≥ C((q'+2) t (1 + ln(1/ε)))^A` gives a relative
`ε`-approximate `t`-design on `q'+2 ≥ A(log₂(4t) + 1)` qubits. Longer circuits remain designs
(composition with the Haar twirl is the Haar twirl, and the CP order is preserved under
composition), so "length at least" is implied by "length equal". The uniform law on an injective,
inverse-closed alphabet is a symmetric measure, as required by the spectral-gap input of BHH; the
orientation of a gate on an adjacent pair and the identification of `ℂ⁴` with `Bits (Fin 2)` only
conjugate the alphabet by a fixed permutation, which preserves all hypotheses.

Reading of "universal": BHH define universality as density in `U(d²)` but require the gates of
Corollary 7 to lie in `SU(d²)`; read literally no such set exists. The consistent reading, used
here, is density in `SU(d²)`, which is the hypothesis of the Bourgain–Gamburd spectral-gap
theorem that their proof uses (arXiv:1208.0692v4 gives
`A = 13`, `C = 16 C_𝒢`). -/
axiom bhh_design {m' : ℕ} (g : Fin (m' + 1) → Op (Fin 2)) (hinj : Function.Injective g)
    (hSU : ∀ i, g i ∈ Matrix.specialUnitaryGroup (Bits (Fin 2)) ℂ)
    (hinv : ∀ i, ∃ j, g j = (g i)ᴴ)
    (halg : ∀ i x y, IsAlgebraic ℚ (g i x y))
    (hdense : closure {U : Op (Fin 2) | ∃ w : List (Fin (m' + 1)), U = (w.map g).prod} =
      (Matrix.specialUnitaryGroup (Bits (Fin 2)) ℂ : Set (Op (Fin 2)))) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ (q' t L : ℕ) (ε : ℝ), 1 ≤ t → 0 < ε → ε ≤ 1 →
      A * (Real.logb 2 (4 * t) + 1) ≤ (q' : ℝ) + 2 →
      C * (((q' : ℝ) + 2) * t * (1 + Real.log (1 / ε))) ^ A ≤ L →
      ∀ μH : Measure (UGrp (Bits (Fin (q' + 2)))), IsHaarProb μH →
        RelDesign (rcLaw q' m' L) (rcOp g) μH t ε

end RandomCircuits

/-! ### Designs from the Clifford+T alphabet -/

section Alphabet

/-- **Designs from Clifford+T words** (`bhh_design` for the alphabet `ctGate`). -/
theorem ct_design : ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ (q' t L : ℕ) (ε : ℝ), 1 ≤ t → 0 < ε → ε ≤ 1 →
      A * (Real.logb 2 (4 * t) + 1) ≤ (q' : ℝ) + 2 →
      C * (((q' : ℝ) + 2) * t * (1 + Real.log (1 / ε))) ^ A ≤ L →
      ∀ μH : Measure (UGrp (Bits (Fin (q' + 2)))), IsHaarProb μH →
        RelDesign (rcLaw q' 10 L) (rcOp ctGate) μH t ε :=
  bhh_design ctGate ctGate_injective ctGate_mem ctGate_inv ctGate_algebraic ct_dense

/-- The physical word of a random-circuit sample over the Clifford+T alphabet: each step places the
library word of its gate on the adjacent pair (`Gate.map`). -/
noncomputable def rcWord {q' L : ℕ} (ω : RCSamp q' 10 L) : List (Gate (Fin (q' + 2))) :=
  (List.ofFn fun s : Fin L =>
    (ctWord (ω s).2).2.map (Gate.map ![(ω s).1.castSucc, (ω s).1.succ])).flatten

namespace CTAlph

lemma pair_injective {ι : Type} {a b : ι} (hab : a ≠ b) : Function.Injective ![a, b] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

lemma embed2_eq_liftOp {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (U : Op (Fin 2)) : embed2 a b U = liftOp ![a, b] U := by
  ext x y
  rw [liftOp_apply (pair_injective hab)]
  simp only [embed2, Matrix.of_apply]
  have hagree : (∀ w, w ≠ a → w ≠ b → x w = y w) ↔ AgreeOff ![a, b] x y := by
    constructor
    · intro h k hk
      refine h k ?_ ?_
      · rintro rfl; exact hk ⟨0, rfl⟩
      · rintro rfl; exact hk ⟨1, rfl⟩
    · intro h w hwa hwb
      refine h w ?_
      rintro ⟨i, hi⟩
      fin_cases i
      · exact hwa hi.symm
      · exact hwb hi.symm
  have hx : (x ∘ ![a, b]) = ![x a, x b] := by funext i; fin_cases i <;> rfl
  have hy : (y ∘ ![a, b]) = ![y a, y b] := by funext i; fin_cases i <;> rfl
  rw [hx, hy]
  by_cases h : ∀ w, w ≠ a → w ≠ b → x w = y w
  · rw [if_pos h, if_pos (hagree.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (hagree.2 h'))]

lemma listOp_flatten {ι : Type} [Fintype ι] [DecidableEq ι] (L : List (List (Gate ι))) :
    Circ.listOp L.flatten = (L.map Circ.listOp).reverse.prod := by
  induction L with
  | nil => simp [Circ.listOp]
  | cons w L ih =>
    rw [List.flatten_cons, Circ.listOp_append, ih]
    simp [List.prod_append]

end CTAlph

open CTAlph in
/-- The random-circuit unitary is the library word's unitary up to a unimodular scalar (the
determinant normalisations), so it has the same conjugation action. -/
lemma rcOp_eq_listOp {q' L : ℕ} (ω : RCSamp q' 10 L) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ rcOp ctGate ω = c • Circ.listOp (rcWord ω) := by
  have hne : ∀ s : Fin L, (ω s).1.castSucc ≠ (ω s).1.succ := fun s =>
    Fin.castSucc_lt_succ.ne
  have hstep : ∀ s : Fin L,
      embed2 (ω s).1.castSucc (ω s).1.succ (ctGate (ω s).2) =
        (ctWord (ω s).2).1 • Circ.listOp ((ctWord (ω s).2).2.map
          (Gate.map ![(ω s).1.castSucc, (ω s).1.succ])) := by
    intro s
    rw [embed2_eq_liftOp (hne s), ctGate, liftOp_smul (pair_injective (hne s)),
      Circ.listOp_map (pair_injective (hne s))]
  refine ⟨((List.finRange L).reverse.map fun s => (ctWord (ω s).2).1).prod,
    norm_list_prod_eq_one _ _ (fun s => norm_ctWord _), ?_⟩
  rw [rcOp, rcWord, listOp_flatten]
  simp only [hstep]
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map, ← List.map_reverse, ← List.map_reverse,
    list_prod_smul]
  rfl

end Alphabet

end Graded
