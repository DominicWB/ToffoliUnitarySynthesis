import GradedSynthesis.Compile.Endgame
import GradedSynthesis.Count.Final

/-!
# Theorem 2.2: every returned circuit is correct

The compiler of Theorem 2.2 returns the circuit of `compile_construction` for the programs it
has found: for every target a program whose sample passed the root test (as in Section 8.1), with
basis words read from tables of accepted pairs. In Lean such a family of choices is a selector
passing the root test (`Prog.Selector.Passes`); the words read from tables are admissible whatever
the tables (`Prog.Selector.passes_of_tables`). A run of the compiler only tests the targets that it
reaches; it is a passing selector after its choices at the other targets are fixed to passing
ones (which exist by `Sec4.compiled_block`).

* `selCompilerU q₁ sel hsel`: the interface of Proposition 3.1 for the programs of `sel`, with a
  threshold `q₀` and a constant `C₀` that **do not depend on the selector** (they come from the
  tower counts `Count.towerCounts`, the identification of the actual block `Prog.sampProg_block`
  and the schedule); `Count.selInterface` is the same interface with constants chosen per
  selector.
* **`compile_fixed_error`** (Theorem 2.2, correctness of the output): for every `ε₀ ∈ (0, 1/2]`
  there are `ρ₀ > 0` and `C₀` such that for every selector passing the root test, every `N ≥ 2`
  and every `N × N` matrix `M` within `ρ₀` of a unitary, there is a circuit with worst-record
  non-Clifford count and width at most `C₀ N`, it has a description (`Desc/Lang.lean`: gates and
  correction rules given by binary polynomials of the measurement record) of size at most
  `C₁ N⁴`, and its full-output channel is `ε₀`-close to the ideal clean output of every unitary
  `U` with `‖M − U‖ ≤ ρ₀`. The constants depend only on `ε₀` (and on the fixed threshold `q₁` of
  the root tests), not on the selector or on `M`.

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix Filter
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Compile

open Prog Root Count Sec4

/-! ### Constants that do not depend on the selector -/

/-- The threshold of the identification of the actual block (`Prog.sampProg_block`). -/
noncomputable def Qblk : ℕ := sampProg_block.choose

/-- The threshold of the schedule properties (`Sec4.sched_OK`). -/
noncomputable def Qok : ℕ := (eventually_atTop.1 (sched_OK eStart eStart_ge)).choose

/-- The threshold of Proposition 7.6 for arbitrary samples (`Root.sampFamily_of_counts`). -/
noncomputable def Qfam : ℕ := (sampFamily_of_counts towerCounts).choose

/-- The constant of Proposition 7.6 for arbitrary samples. -/
noncomputable def Cfam : ℝ := (sampFamily_of_counts towerCounts).choose_spec.choose

/-- The description constant of the circuits of Proposition 7.6, for arbitrary samples. -/
noncomputable def Cfam1 : ℝ := (sampFamily_of_counts towerCounts).choose_spec.choose_spec.choose

/-- The constant of the persistent work (`Prog.concWork_le`). -/
noncomputable def Cwork : ℝ := concWork_le.choose

/-- **The interface of Proposition 3.1 for a selector, with uniform constants.** -/
noncomputable def selCompilerU (q₁ : ℕ) (sel : Selector) (hsel : sel.Passes q₁) :
    FixedAccuracyCompiler where
  k := kStart
  one_le_k := one_le_kStart
  q₀ := max (max q₁ Qblk) (max Qok Qfam)
  C₀ := max Cwork Cfam
  work := concWork
  work_le q := (concWork_le.choose_spec.2 q).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  prog := selProg sel
  prog_unitary := selProg_unitary sel
  prog_close D _ _ hq X hX := by
    have hS : (Sq (Fintype.card D)).OK :=
      ((eventually_atTop.1 (sched_OK eStart eStart_ge)).choose_spec (Fintype.card D + 1)
        (by unfold Qok at hq; omega)).1
    have hq' : q₁ ≤ Fintype.card D := by omega
    rw [selProg_eq sel hS X, sampProg_block.choose_spec D (by unfold Qblk at hq; omega) hS _ _
      (hsel D hq' hS X hX).1 X hX]
    exact (hsel D hq' hS X hX).2
  family D _ _ hq L tgt htgt := by
    have hS : (Sq (Fintype.card D)).OK :=
      ((eventually_atTop.1 (sched_OK eStart eStart_ge)).choose_spec (Fintype.card D + 1)
        (by unfold Qok at hq; omega)).1
    have hq' : q₁ ≤ Fintype.card D := by omega
    have e : (fun x => selProg sel D (tgt x)) =
        fun x => sampProg D hS (sel.thr (Fintype.card D)) (sel.wc D hS (tgt x)) (tgt x)
          (sel.samp D hS (tgt x)) :=
      funext fun x => selProg_eq sel hS (tgt x)
    obtain ⟨t, cf, ca, h1, h2, h3, h4, h5, -, -⟩ :=
      (sampFamily_of_counts towerCounts).choose_spec.choose_spec.choose_spec D
        (by unfold Qfam at hq; omega)
        hS (sel.thr (Fintype.card D)) L tgt htgt (fun x => sel.wc D hS (tgt x))
        (fun x => (hsel D hq' hS (tgt x) (htgt x)).1) fun x => sel.samp D hS (tgt x)
    rw [← e] at h1 h2
    have hpos : 0 ≤ (2 : ℝ) ^ Fintype.card D * Real.sqrt (2 ^ L) := by positivity
    have hC := mul_le_mul_of_nonneg_right (le_max_right Cwork Cfam) hpos
    exact ⟨t, cf, ca, h1, h2, h3.trans hC, h4.trans hC, h5.trans hC⟩

/-- **Proposition 7.6 with descriptions for a selector**, with the uniform constant `Cfam1`. -/
lemma selCompilerU_desc (q₁ : ℕ) (sel : Selector) (hsel : sel.Passes q₁) :
    (selCompilerU q₁ sel hsel).FamilyDesc Cfam1 := by
  intro D _ _ hq₀ L tgt htgt
  have hq : max (max q₁ Qblk) (max Qok Qfam) ≤ Fintype.card D := hq₀
  have hS : (Sq (Fintype.card D)).OK :=
    ((eventually_atTop.1 (sched_OK eStart eStart_ge)).choose_spec (Fintype.card D + 1)
      (by unfold Qok at hq; omega)).1
  have hq' : q₁ ≤ Fintype.card D := by omega
  have e : (fun x => selProg sel D (tgt x)) =
      fun x => sampProg D hS (sel.thr (Fintype.card D)) (sel.wc D hS (tgt x)) (tgt x)
        (sel.samp D hS (tgt x)) :=
    funext fun x => selProg_eq sel hS (tgt x)
  obtain ⟨t, cf, ca, h1, h2, h3, h4, h5, h6, h7⟩ :=
    (sampFamily_of_counts towerCounts).choose_spec.choose_spec.choose_spec D
      (by unfold Qfam at hq; omega)
      hS (sel.thr (Fintype.card D)) L tgt htgt (fun x => sel.wc D hS (tgt x))
      (fun x => (hsel D hq' hS (tgt x) (htgt x)).1) fun x => sel.samp D hS (tgt x)
  rw [← e] at h1 h2
  have hpos : 0 ≤ (2 : ℝ) ^ Fintype.card D * Real.sqrt (2 ^ L) := by positivity
  have hC := mul_le_mul_of_nonneg_right (le_max_right Cwork Cfam) hpos
  exact ⟨t, cf, ca, h1, h2, h3.trans hC, h4.trans hC, h5.trans hC, h6, h7⟩

lemma selCompilerU_k (q₁ : ℕ) (sel : Selector) (hsel : sel.Passes q₁) :
    (selCompilerU q₁ sel hsel).k = kStart := rfl

lemma selCompilerU_prog (q₁ : ℕ) (sel : Selector) (hsel : sel.Passes q₁) :
    (selCompilerU q₁ sel hsel).prog = selProg sel := rfl

/-- **The constant of Theorem 2.2**, explicit in the fixed data (`kStart`, the thresholds and the
constants of Proposition 7.6) and in `ε₀`. -/
noncomputable def Ccomp (q₁ : ℕ) (ε₀ : ℝ) : ℝ :=
  31 * 3 ^ kStart * max (max Cwork Cfam) 1 * (2 + 2 ^ (max (max q₁ Qblk) (max Qok Qfam))) *
    (2 + 4 * (kStart : ℝ)) * (Real.sqrt (ell (ε₀ / 2)) + ell (ε₀ / 2))

lemma Cfix_selCompilerU (q₁ : ℕ) (sel : Selector) (hsel : sel.Passes q₁) (ε₀ : ℝ) :
    Cfix (selCompilerU q₁ sel hsel) ε₀ = Ccomp q₁ ε₀ := rfl

/-- **The description constant of Theorem 2.2** (explicit in the same data and in `ε₀`). -/
noncomputable def CdescU (q₁ : ℕ) (ε₀ : ℝ) : ℝ :=
  3 ^ kStart * (Cfam1 * (2 + 2 ^ (max (max q₁ Qblk) (max Qok Qfam))) ^ 4 *
      (2 * (⌈ell (ε₀ / 2)⌉₊ + 4 * kStart : ℕ)) +
    (2 * (⌈ell (ε₀ / 2)⌉₊ + 4 * kStart) + 2 * (2 * (3 * (⌈ell (ε₀ / 2)⌉₊ + 4 * kStart) + 1) +
      2 * Nat.clog 2 ((⌈ell (ε₀ / 2)⌉₊ + 4 * kStart) + 1) * ((⌈ell (ε₀ / 2)⌉₊ + 4 * kStart) + 1)) +
      4 * (⌈ell (ε₀ / 2)⌉₊ + 4 * kStart) + 7 : ℕ) +
    4 * max (max Cwork Cfam) 1 * (2 + 2 ^ (max (max q₁ Qblk) (max Qok Qfam))) *
      Real.sqrt (ell (ε₀ / 2)))

lemma Cdesc_selCompilerU (q₁ : ℕ) (sel : Selector) (hsel : sel.Passes q₁) (ε₀ : ℝ) :
    Cdesc (selCompilerU q₁ sel hsel) ε₀ Cfam1 = CdescU q₁ ε₀ := rfl

lemma Ccomp_pos (q₁ : ℕ) {ε₀ : ℝ} (h0 : 0 < ε₀) (h1 : ε₀ ≤ 1 / 2) : 0 < Ccomp q₁ ε₀ := by
  unfold Ccomp
  have := Params.one_le_ell (ε := ε₀ / 2) (by positivity) (by linarith)
  have : (1 : ℝ) ≤ max (max Cwork Cfam) 1 := le_max_right _ _
  positivity

/-! ### Theorem 2.2: correctness of every returned circuit -/

/-- **Theorem 2.2 (correctness and resources of the output).** For every `ε₀ ∈ (0, 1/2]` there are
`ρ₀ > 0` and `C₀`, depending only on `ε₀` and on the threshold `q₁` of the root tests, such that
for **every** selector of programs passing the root test, every `N ≥ 2` and every `N × N`
matrix `M` within `ρ₀` of a unitary, there is a finite adaptive circuit with worst-record
non-Clifford count and width at most `C₀ N` whose
full-output channel is at diamond distance at most `ε₀` from the ideal clean output of **every**
unitary `U` with `‖M − U‖ ≤ ρ₀`. The proof takes the circuit assembled from `M` and the selected
programs; the statement does not record this. For the circuit of a run it is part of the
statement in `las_vegas` and `lazy_public_circuit`. -/
theorem compile_fixed_error {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) (q₁ : ℕ) :
    ∃ ρ₀ C₀ C₁ : ℝ, 0 < ρ₀ ∧ 0 < C₀ ∧ ∀ (sel : Selector), sel.Passes q₁ →
      ∀ {N : ℕ}, 2 ≤ N → ∀ M : Matrix (Fin N) (Fin N) ℂ,
        (∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ ρ₀) →
        ∃ (n : ℕ) (A T : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype T)
          (_ : DecidableEq T) (circ : Circ ((Fin n ⊕ A) ⊕ T)) (V : Op (Fin n ⊕ A)),
          N ≤ 2 ^ n ∧ Implements circ (cleanEmb (Fin n ⊕ A) T) V ∧
          (circ.tcount : ℝ) ≤ C₀ * N ∧
          (Fintype.card ((Fin n ⊕ A) ⊕ T) : ℝ) ≤ C₀ * N ∧
          Nonempty (Describes circ (C₁ * N ^ 4)) ∧
          ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ ρ₀ →
            DiamondLE (V * dataEmb N n A) (dataEmb N n A * U) ε₀ := by
  refine ⟨rho0 kStart ε₀, Ccomp q₁ ε₀, CdescU q₁ ε₀, rho0_pos kStart hε0, Ccomp_pos q₁ hε0 hε,
    fun sel hsel N hN M hM => ?_⟩
  have h := compile_construction (selCompilerU q₁ sel hsel) (selCompilerU_desc q₁ sel hsel)
    hε0 hε hN M hM
  rwa [Cfix_selCompilerU, Cdesc_selCompilerU] at h

end Compile

end Graded
