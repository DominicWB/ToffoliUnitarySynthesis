import GradedSynthesis.Compile.Final
import GradedSynthesis.Compile.Exact
import GradedSynthesis.Compile.Input
import GradedSynthesis.Prog.BlockEq
import GradedSynthesis.Sec11.Uni.Seq
import GradedSynthesis.Count.Routes
import GradedSynthesis.Root.FamilyD
import GradedSynthesis.Sec4.LazyRoot

/-!
# Theorem 2.2: the circuit of one run of the compiler

A run of the compiler of Theorem 2.2 (Proposition 8.2(i) and the proof of Theorem 2.2 in
Section 9) compiles the programs of `P + 1` stages one after the other: stage `j` has a word
choice `θ j` (read from a table of accepted pairs) and a sample `ω j` (an accepted root attempt),
and its program is compiled for the target `X_j`: `X₀ = A₀ / c` for the dyadic root target
`A₀ = c̃ (1 − ρ₀) M̄` (`Compile/Input.lean`), and `X_{j+1} = 2 (X_j − B_j / c)` for the clean
block `B_j` of the program of stage `j`. The terminal stage here uses the full residual `X_P`.
The description of the construction with a cubic amplification step uses `X_P / 2` to obtain a
sharper error estimate.

* `runX`, `runProg`: the targets and the programs of the run, as functions of the input and of
  the stage data `(θ, ω)` alone (`runX_eq`: the residuals of `Sec11/Uni/Seq.lean`);
* `Vrun`: the logical unitary of the circuit of the run, the `k`-fold amplification of the coin
  selection of the `P + 1` stage programs; **explicit in the run's data**;
* **`compile_run`** (Theorem 2.2 for one run): if every stage's clean block passes
  `‖B_j − c X_j‖ ≤ c/4` (the soundness of the root test) and every word choice is admissible
  (words read from tables always are), the circuit assembled from the stage programs implements
  `Vrun` exactly, its worst-record non-Clifford count and width are at most `CrunT · N`, it has a
  description of size at most `CrunD · N⁴`, and its full-output channel is `ε₀`-close to the
  ideal clean output of **every** unitary `U` with `‖M − U‖ ≤ ρ₀`. The constants depend only on
  `ε₀` (not on the input or on the run).

The thresholds `Qrun` collect those of the schedule, of Proposition 7.6, of the exact block
identification, of the stages with certified sizes, of the admissibility of table words and of
the two-sided balancing lemma (`Sec3.nBal`);
`qRun N = max ⌈log₂ N⌉ Qrun` is the number of data qubits.

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix Filter
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Compile

open Prog Root Count Sec4 Layout

/-! ### Thresholds -/

/-- The threshold of the exact block identification. -/
noncomputable def QbE : ℕ := sampProg_block_eq.choose

/-- The threshold (in `n`) of the stages with certified sizes. -/
noncomputable def Qst : ℕ := (compiler_stages_exact eStart_ge kStart_ge kStart_spec).choose

/-- The threshold of the admissibility of words read from tables. -/
noncomputable def Qtab : ℕ := wordsOK_tab_Sq.choose

/-- The threshold of the tower bounds for every choice of tested routing graphs
(`Count.towerCounts_routes`). -/
noncomputable def QtG : ℕ := Count.towerCounts_routes.choose

/-- The constant of the tower bounds for every choice of tested routing graphs. -/
noncomputable def CtG : ℝ := Count.towerCounts_routes.choose_spec.choose

lemma CtG_nonneg : 0 ≤ CtG := Count.towerCounts_routes.choose_spec.choose_spec.1

/-- The threshold of Proposition 7.6 with explicit family circuits (`Root.sampFamilyC`). -/
noncomputable def QfC : ℕ := sampFamilyC.choose

/-- The work constant of Proposition 7.6 with explicit family circuits. -/
noncomputable def CwC : ℝ := sampFamilyC.choose_spec.choose

/-- The threshold of the root analysis for the lazy attempt (`root_words_lazy`). -/
noncomputable def Qlz : ℕ := (root_words_lazy eStart_ge kStart_ge kStart_spec).choose

/-- **The threshold of a run.** -/
noncomputable def Qrun : ℕ :=
  max (max (max Qok Qfam) (max (max QbE Qst) Qtab))
    (max (max QtG QfC) (max Qlz (Sec3.nBal (5 / 8))))

/-- **The number of data qubits of a run** for an `N × N` input. -/
noncomputable def qRun (N : ℕ) : ℕ := max (Nat.clog 2 N) Qrun

lemma Qrun_le (N : ℕ) : Qrun ≤ Fintype.card (Fin (qRun N)) := by
  rw [Fintype.card_fin]; exact le_max_right _ _

/-- The schedule of a run is admissible. -/
lemma hSrun (N : ℕ) : (Sq (Fintype.card (Fin (qRun N)))).OK := by
  have h := Qrun_le N
  exact ((eventually_atTop.1 (sched_OK eStart eStart_ge)).choose_spec
    (Fintype.card (Fin (qRun N)) + 1) (by unfold Qrun Qok at h; omega)).1

/-! ### The programs of a run -/

section RunDefs

variable {q : ℕ} (hS : (Sq (Fintype.card (Fin q))).OK) (τ : ℕ → ℝ)
  (θ : ℕ → (Sq (Fintype.card (Fin q))).WC)
  (ω : ℕ → Sec5.Samp (Sq (Fintype.card (Fin q))).shape (Sq (Fintype.card (Fin q))).L)
  (X₀ : Op (Fin q))

/-- **The targets of a run**: `X₀`, then the residual of the stage program. -/
noncomputable def runX : ℕ → Op (Fin q)
  | 0 => X₀
  | j + 1 => (2 : ℂ) • (runX j - ((cC⁻¹ : ℝ) : ℂ) •
      cblk (sampProg (Fin q) hS τ (θ j) (runX j) (ω j)))

/-- **The program of stage `j` of a run**, compiled for its target `X_j`. -/
noncomputable def runProg (j : ℕ) : Op (Q q (concWork (Fintype.card (Fin q)))) :=
  sampProg (Fin q) hS τ (θ j) (runX hS τ θ ω X₀ j) (ω j)

lemma runX_eq : runX hS τ θ ω X₀ = residS cC (fun j => cblk (runProg hS τ θ ω X₀ j)) X₀ := by
  funext j
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [runX, residS]
    rw [← ih]
    rfl

/-- **The logical unitary of the circuit of a run**: the `k`-fold amplification of the coin
selection of the stage programs (label `j ≤ P` selects stage `j`). -/
noncomputable def Vrun (ε₀ : ℝ) :
    Op (Fin q ⊕ Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin q)))) :=
  liftOp relabel (Vn (Hc * selectOp (fun s : Bits (Fin (PofG kStart ε₀)) =>
    labW (runProg hS τ θ ω X₀) (PofG kStart ε₀) (LofG kStart ε₀)
      (binEnc (LofG kStart ε₀) (firstOne (PofG kStart ε₀) s))) * Hc) kStart)

end RunDefs

/-! ### The constants -/

/-- **The count constant of a run**: `T, W ≤ CrunT ε₀ · N`. -/
noncomputable def CrunT (ε₀ : ℝ) : ℝ := CfixG kStart (max Cwork Cfam) Qrun ε₀

/-- **The description constant of a run**: size at most `CrunD ε₀ · N⁴`. -/
noncomputable def CrunD (ε₀ : ℝ) : ℝ := CdescG kStart (max Cwork Cfam) Cfam1 Qrun ε₀

lemma CrunT_pos {ε₀ : ℝ} (h0 : 0 < ε₀) (h1 : ε₀ ≤ 1 / 2) : 0 < CrunT ε₀ :=
  CfixG_pos _ _ _ h0 h1

/-! ### Theorem 2.2 for one run -/

/-- The number of programs of a run is at least `2`. -/
lemma two_le_PofG (ε₀ : ℝ) : 2 ≤ PofG kStart ε₀ := by
  have := one_le_kStart
  unfold PofG
  omega

/-- **The circuit of a run from its family circuits**: the relabelled `k`-fold cubic
amplification of the combination circuits of the forward and adjoint family circuits `cf`, `ca`
of the stage programs (`assemble_fixedC`). -/
noncomputable def runCircOf (ε₀ : ℝ) {q t : ℕ}
    (cf ca : Circ ((Fin (LofG kStart ε₀) ⊕ Q q (concWork (Fintype.card (Fin q)))) ⊕ Fin t)) :
    Circ ((Fin q ⊕ Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin q)))) ⊕
      Tmp (PofG kStart ε₀) (LofG kStart ε₀) t (concWork (Fintype.card (Fin q)))) :=
  (ampC (two_le_PofG ε₀) cf ca kStart).1.map (Sum.map relabel id)

set_option maxHeartbeats 1000000 in
/-- **The circuit of a returned run from any family circuits** of its stage programs, with
the counts of Proposition 7.6 (constants `C₀`, `Cd`): the explicit circuit `runCircOf ε₀ cf ca`
implements `Vrun`, with `T, W ≤ CfixG k C₀ Qrun ε₀ · N`, a description of size
`CdescG k C₀ Cd Qrun ε₀ · N⁴`, and full-output error `ε₀` for every unitary within `ρ₀` of `M`. -/
theorem compile_runQC {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) {N : ℕ} (hN : 2 ≤ N) {q : ℕ}
    (hS : (Sq (Fintype.card (Fin q))).OK) (hNq : N ≤ 2 ^ q) (h2q : 2 ^ q ≤ 2 * N + 2 ^ Qrun)
    (M : Matrix (Fin N) (Fin N) ℂ)
    (hM : ∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ rhoD ε₀) (τ : ℕ → ℝ)
    (θ : ℕ → (Sq (Fintype.card (Fin q))).WC)
    (ω : ℕ → Sec5.Samp (Sq (Fintype.card (Fin q))).shape (Sq (Fintype.card (Fin q))).L)
    (hroot : ∀ j ≤ PofG kStart ε₀,
      ‖cblk (runProg hS τ θ ω (X0 ε₀ q M) j) -
        ((cC : ℝ) : ℂ) • runX hS τ θ ω (X0 ε₀ q M) j‖ ≤ cC / 4)
    {C₀ Cd : ℝ} {t : ℕ}
    (cf ca : Circ ((Fin (LofG kStart ε₀) ⊕ Q q (concWork (Fintype.card (Fin q)))) ⊕ Fin t))
    (hcf : Implements cf (cleanEmb (Fin (LofG kStart ε₀) ⊕ Q q (concWork (Fintype.card (Fin q))))
      (Fin t)) (selectOp (labW (runProg hS τ θ ω (X0 ε₀ q M)) (PofG kStart ε₀) (LofG kStart ε₀))))
    (hca : Implements ca (cleanEmb (Fin (LofG kStart ε₀) ⊕ Q q (concWork (Fintype.card (Fin q))))
      (Fin t)) (selectOp (labW (runProg hS τ θ ω (X0 ε₀ q M)) (PofG kStart ε₀)
        (LofG kStart ε₀)))ᴴ)
    (htf : (cf.tcount : ℝ) ≤ C₀ * (2 ^ q * Real.sqrt (2 ^ LofG kStart ε₀)))
    (hta : (ca.tcount : ℝ) ≤ C₀ * (2 ^ q * Real.sqrt (2 ^ LofG kStart ε₀)))
    (hw : (Fintype.card ((Fin (LofG kStart ε₀) ⊕ (Fin q ⊕ Fin (concWork (Fintype.card (Fin q))))) ⊕
      Fin t) : ℝ) ≤ C₀ * (2 ^ q * Real.sqrt (2 ^ LofG kStart ε₀)))
    (hdf : Describes cf (Cd * (2 ^ q) ^ 4 * 2 ^ LofG kStart ε₀))
    (hda : Describes ca (Cd * (2 ^ q) ^ 4 * 2 ^ LofG kStart ε₀))
    (har0 : (concWork (Fintype.card (Fin q)) : ℝ) ≤ C₀ * 2 ^ q) :
    Implements (runCircOf ε₀ cf ca) (cleanEmb _ _) (Vrun hS τ θ ω (X0 ε₀ q M) ε₀) ∧
      ((runCircOf ε₀ cf ca).tcount : ℝ) ≤ CfixG kStart C₀ Qrun ε₀ * N ∧
      (Fintype.card ((Fin q ⊕ Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin q)))) ⊕
        Tmp (PofG kStart ε₀) (LofG kStart ε₀) t (concWork (Fintype.card (Fin q)))) : ℝ) ≤
        CfixG kStart C₀ Qrun ε₀ * N ∧
      ((((describes_ampC (two_le_PofG ε₀) hdf hda kStart).1.map (Sum.map relabel id)).D.size :
        ℕ) : ℝ) ≤ CdescG kStart C₀ Cd Qrun ε₀ * N ^ 4 ∧
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ rhoD ε₀ →
        DiamondLE (Vrun hS τ θ ω (X0 ε₀ q M) ε₀ *
            dataEmb N q (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin q)))))
          (dataEmb N q (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin q)))) * U) ε₀ := by
  have hk1 := one_le_kStart
  have hceil : 0 < ⌈ell (ε₀ / 2)⌉₊ :=
    Nat.ceil_pos.2 (by have := Params.one_le_ell (ε := ε₀ / 2) (by positivity) (by linarith); linarith)
  have hP1 : 1 ≤ PofG kStart ε₀ := by unfold PofG; omega
  obtain ⟨hPL, -⟩ := Params.label_facts hP1
  have hL : LofG kStart ε₀ = Nat.clog 2 (PofG kStart ε₀ + 1) := rfl
  rw [← hL] at hPL
  have hc : 0 < cC := cAmp_pos kStart
  obtain ⟨U₀, hU₀, hMU₀⟩ := hM
  obtain ⟨hX1', hXU⟩ := X0_facts (q := q) hε0 hε hNq (M := M)
  have hX₀1 : ‖X0 ε₀ q M‖ ≤ 1 := hX1' U₀ hU₀ hMU₀
  -- the stage programs and their residuals
  have hB : ∀ j ≤ PofG kStart ε₀, ‖cblk (runProg hS τ θ ω (X0 ε₀ q M) j) - ((cC : ℝ) : ℂ) •
      residS cC (fun j => cblk (runProg hS τ θ ω (X0 ε₀ q M) j)) (X0 ε₀ q M) j‖ ≤ cC / 4 := by
    intro j hj
    rw [← runX_eq]
    exact hroot j hj
  -- the block of the coin selection
  have hblock : ‖Bn (Hc * selectOp (fun s : Bits (Fin (PofG kStart ε₀)) =>
      labW (runProg hS τ θ ω (X0 ε₀ q M)) (PofG kStart ε₀) (LofG kStart ε₀)
        (binEnc (LofG kStart ε₀) (firstOne (PofG kStart ε₀) s))) * Hc) 0 -
        ((cAmp kStart / 2 : ℝ) : ℂ) • X0 ε₀ q M‖ ≤ cAmp kStart / 2 * (1 / 2) ^ PofG kStart ε₀ := by
    show ‖Jdᴴ * (Hc * selectOp (fun s : Bits (Fin (PofG kStart ε₀)) =>
      labW (runProg hS τ θ ω (X0 ε₀ q M)) (PofG kStart ε₀) (LofG kStart ε₀)
        (binEnc (LofG kStart ε₀) (firstOne (PofG kStart ε₀) s))) * Hc) * Jd -
        ((cAmp kStart / 2 : ℝ) : ℂ) • X0 ε₀ q M‖ ≤ _
    rw [block_V]
    exact block_closeS hc hX₀1 hP1 hPL hB
  have hδ : 3 * rhoD ε₀ ≤ ε₀ / 2 * (1 / 16) ^ kStart := by
    have := rhoD_le hε0
    have h0 : (0 : ℝ) ≤ ε₀ * (1 / 16) ^ kStart := by positivity
    linarith
  have hδ0 : (0 : ℝ) ≤ 3 * rhoD ε₀ := by have := rhoD_pos ε₀; linarith
  exact assemble_fixedC hε0 hε hk1 (q₀ := Qrun) hN hNq h2q har0 rfl (two_le_PofG ε₀) hL
    (W := labW (runProg hS τ θ ω (X0 ε₀ q M)) (PofG kStart ε₀) (LofG kStart ε₀))
    hcf hca htf hta hw hdf hda hδ0 hδ (X₀ := X0 ε₀ q M) (M := M)
    (fun U hU hMU => hXU U hU hMU) hblock

set_option maxHeartbeats 1000000 in
/-- **The circuit of a returned run on `q` data qubits** (Theorem 2.2, for any admissible number
of data qubits with `N ≤ 2^q ≤ 2N + 2^{Qrun}`). -/
theorem compile_runQ {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) {N : ℕ} (hN : 2 ≤ N) {q : ℕ}
    (hS : (Sq (Fintype.card (Fin q))).OK) (hNq : N ≤ 2 ^ q) (h2q : 2 ^ q ≤ 2 * N + 2 ^ Qrun)
    (hqf : Qfam ≤ Fintype.card (Fin q)) (M : Matrix (Fin N) (Fin N) ℂ)
    (hM : ∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ rhoD ε₀) (τ : ℕ → ℝ)
    (θ : ℕ → (Sq (Fintype.card (Fin q))).WC)
    (hθ : ∀ j, (Sq (Fintype.card (Fin q))).WordsOK (σC hS τ) (θ j) cC)
    (ω : ℕ → Sec5.Samp (Sq (Fintype.card (Fin q))).shape (Sq (Fintype.card (Fin q))).L)
    (hroot : ∀ j ≤ PofG kStart ε₀,
      ‖cblk (runProg hS τ θ ω (X0 ε₀ q M) j) -
        ((cC : ℝ) : ℂ) • runX hS τ θ ω (X0 ε₀ q M) j‖ ≤ cC / 4) :
    ∃ (t : ℕ) (circ : Circ ((Fin q ⊕ Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin q)))) ⊕
        Tmp (PofG kStart ε₀) (LofG kStart ε₀) t (concWork (Fintype.card (Fin q))))),
      Implements circ (cleanEmb _ _) (Vrun hS τ θ ω (X0 ε₀ q M) ε₀) ∧
      (circ.tcount : ℝ) ≤ CrunT ε₀ * N ∧
      (Fintype.card ((Fin q ⊕ Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin q)))) ⊕
        Tmp (PofG kStart ε₀) (LofG kStart ε₀) t (concWork (Fintype.card (Fin q)))) : ℝ) ≤
        CrunT ε₀ * N ∧
      Nonempty (Describes circ (CrunD ε₀ * N ^ 4)) ∧
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ rhoD ε₀ →
        DiamondLE (Vrun hS τ θ ω (X0 ε₀ q M) ε₀ *
            dataEmb N q (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin q)))))
          (dataEmb N q (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin q)))) * U) ε₀ := by
  have hk1 := one_le_kStart
  have hceil : 0 < ⌈ell (ε₀ / 2)⌉₊ :=
    Nat.ceil_pos.2 (by have := Params.one_le_ell (ε := ε₀ / 2) (by positivity) (by linarith); linarith)
  have hP1 : 1 ≤ PofG kStart ε₀ := by unfold PofG; omega
  obtain ⟨hPL, -⟩ := Params.label_facts hP1
  have hL : LofG kStart ε₀ = Nat.clog 2 (PofG kStart ε₀ + 1) := rfl
  rw [← hL] at hPL
  have hc : 0 < cC := cAmp_pos kStart
  obtain ⟨U₀, hU₀, hMU₀⟩ := hM
  obtain ⟨hX1', hXU⟩ := X0_facts (q := q) hε0 hε hNq (M := M)
  have hX₀1 : ‖X0 ε₀ q M‖ ≤ 1 := hX1' U₀ hU₀ hMU₀
  -- the stage programs and their residuals
  have hB : ∀ j ≤ PofG kStart ε₀, ‖cblk (runProg hS τ θ ω (X0 ε₀ q M) j) - ((cC : ℝ) : ℂ) •
      residS cC (fun j => cblk (runProg hS τ θ ω (X0 ε₀ q M) j)) (X0 ε₀ q M) j‖ ≤ cC / 4 := by
    intro j hj
    rw [← runX_eq]
    exact hroot j hj
  obtain ⟨hcontr, -⟩ :=
    residS_contr hc (fun j => cblk (runProg hS τ θ ω (X0 ε₀ q M) j)) hX₀1 hB
  -- the family circuits of the label selection
  have htgt : ∀ x : Bits (Fin (LofG kStart ε₀)),
      ‖runX hS τ θ ω (X0 ε₀ q M) (min (labelDec x) (PofG kStart ε₀))‖ ≤ 1 := by
    intro x
    rw [runX_eq]
    exact hcontr _ (by omega)
  obtain ⟨t, cf, ca, h1, h2, h3, h4, h5, ⟨h6⟩, ⟨h7⟩⟩ :=
    (sampFamily_of_counts towerCounts).choose_spec.choose_spec.choose_spec (Fin q) hqf
      hS τ (LofG kStart ε₀)
      (fun x => runX hS τ θ ω (X0 ε₀ q M) (min (labelDec x) (PofG kStart ε₀))) htgt
      (fun x => θ (min (labelDec x) (PofG kStart ε₀))) (fun x => hθ _)
      (fun x => ω (min (labelDec x) (PofG kStart ε₀)))
  have hcard : (2 : ℝ) ^ Fintype.card (Fin q) = 2 ^ q := by rw [Fintype.card_fin]
  rw [hcard] at h3 h4 h5 h6 h7
  have hpos : 0 ≤ (2 : ℝ) ^ q * Real.sqrt (2 ^ LofG kStart ε₀) := by positivity
  have hC := mul_le_mul_of_nonneg_right (le_max_right Cwork Cfam) hpos
  have har0 : (concWork (Fintype.card (Fin q)) : ℝ) ≤ max Cwork Cfam * 2 ^ q := by
    have h := concWork_le.choose_spec.2 (Fintype.card (Fin q))
    rw [hcard] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  -- the block of the coin selection
  have hblock : ‖Bn (Hc * selectOp (fun s : Bits (Fin (PofG kStart ε₀)) =>
      labW (runProg hS τ θ ω (X0 ε₀ q M)) (PofG kStart ε₀) (LofG kStart ε₀)
        (binEnc (LofG kStart ε₀) (firstOne (PofG kStart ε₀) s))) * Hc) 0 -
        ((cAmp kStart / 2 : ℝ) : ℂ) • X0 ε₀ q M‖ ≤ cAmp kStart / 2 * (1 / 2) ^ PofG kStart ε₀ := by
    show ‖Jdᴴ * (Hc * selectOp (fun s : Bits (Fin (PofG kStart ε₀)) =>
      labW (runProg hS τ θ ω (X0 ε₀ q M)) (PofG kStart ε₀) (LofG kStart ε₀)
        (binEnc (LofG kStart ε₀) (firstOne (PofG kStart ε₀) s))) * Hc) * Jd -
        ((cAmp kStart / 2 : ℝ) : ℂ) • X0 ε₀ q M‖ ≤ _
    rw [block_V]
    exact block_closeS hc hX₀1 hP1 hPL hB
  have hδ : 3 * rhoD ε₀ ≤ ε₀ / 2 * (1 / 16) ^ kStart := by
    have := rhoD_le hε0
    have h0 : (0 : ℝ) ≤ ε₀ * (1 / 16) ^ kStart := by positivity
    linarith
  have hδ0 : (0 : ℝ) ≤ 3 * rhoD ε₀ := by have := rhoD_pos ε₀; linarith
  obtain ⟨circ, hcirc, hT, hW, hD, hacc⟩ :=
    assemble_fixed hε0 hε hk1 (q₀ := Qrun) hN hNq h2q har0 rfl hL
      (W := labW (runProg hS τ θ ω (X0 ε₀ q M)) (PofG kStart ε₀) (LofG kStart ε₀))
      h1 h2 (h3.trans hC) (h4.trans hC) (h5.trans hC) h6 h7 hδ0 hδ (X₀ := X0 ε₀ q M) (M := M)
      (fun U hU hMU => hXU U hU hMU) hblock
  exact ⟨t, circ, hcirc, hT, hW, hD, hacc⟩

/-- **The circuit of a returned run** (Theorem 2.2). For every `N ≥ 2`, every `N × N` matrix `M`
within the dyadic radius `ρ₀` of a unitary, and all stage data `(θ, ω)` on `qRun N` data qubits
with admissible word choices whose `P + 1` clean blocks pass `‖B_j − c X_j‖ ≤ c/4`: the circuit
assembled from the stage programs implements `Vrun` exactly, has worst-record non-Clifford count
and width at most `CrunT ε₀ · N` and a description of size at most `CrunD ε₀ · N⁴`, and its
full-output channel is `ε₀`-close to the ideal clean output of every unitary `U` with
`‖M − U‖ ≤ ρ₀`. -/
theorem compile_run {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) {N : ℕ} (hN : 2 ≤ N)
    (M : Matrix (Fin N) (Fin N) ℂ)
    (hM : ∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ rhoD ε₀) (τ : ℕ → ℝ)
    (θ : ℕ → (Sq (Fintype.card (Fin (qRun N)))).WC)
    (hθ : ∀ j, (Sq (Fintype.card (Fin (qRun N)))).WordsOK (σC (hSrun N) τ) (θ j) cC)
    (ω : ℕ → Sec5.Samp (Sq (Fintype.card (Fin (qRun N)))).shape
      (Sq (Fintype.card (Fin (qRun N)))).L)
    (hroot : ∀ j ≤ PofG kStart ε₀,
      ‖cblk (runProg (hSrun N) τ θ ω (X0 ε₀ (qRun N) M) j) -
        ((cC : ℝ) : ℂ) • runX (hSrun N) τ θ ω (X0 ε₀ (qRun N) M) j‖ ≤ cC / 4) :
    ∃ (t : ℕ) (circ : Circ ((Fin (qRun N) ⊕ Anc (PofG kStart ε₀)
        (concWork (Fintype.card (Fin (qRun N))))) ⊕
        Tmp (PofG kStart ε₀) (LofG kStart ε₀) t (concWork (Fintype.card (Fin (qRun N)))))),
      N ≤ 2 ^ qRun N ∧
      Implements circ (cleanEmb _ _) (Vrun (hSrun N) τ θ ω (X0 ε₀ (qRun N) M) ε₀) ∧
      (circ.tcount : ℝ) ≤ CrunT ε₀ * N ∧
      (Fintype.card ((Fin (qRun N) ⊕ Anc (PofG kStart ε₀)
        (concWork (Fintype.card (Fin (qRun N))))) ⊕
        Tmp (PofG kStart ε₀) (LofG kStart ε₀) t (concWork (Fintype.card (Fin (qRun N))))) : ℝ) ≤
        CrunT ε₀ * N ∧
      Nonempty (Describes circ (CrunD ε₀ * N ^ 4)) ∧
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ rhoD ε₀ →
        DiamondLE (Vrun (hSrun N) τ θ ω (X0 ε₀ (qRun N) M) ε₀ *
            dataEmb N (qRun N) (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))))
          (dataEmb N (qRun N) (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))) *
            U) ε₀ := by
  obtain ⟨hNk, hlt, -⟩ := Params.clog_facts hN
  have hNq : N ≤ 2 ^ qRun N := hNk.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have h2q : 2 ^ qRun N ≤ 2 * N + 2 ^ Qrun := by
    have hg : 0 < 2 ^ Qrun := pow_pos (by norm_num) _
    rcases le_total (Nat.clog 2 N) Qrun with h | h
    · rw [qRun, max_eq_right h]; omega
    · rw [qRun, max_eq_left h]; omega
  have hqf : Qfam ≤ Fintype.card (Fin (qRun N)) := by
    have := Qrun_le N; unfold Qrun at this; omega
  obtain ⟨t, circ, h⟩ := compile_runQ hε0 hε hN (hSrun N) hNq h2q hqf M hM τ θ hθ ω hroot
  exact ⟨t, circ, hNq, h⟩

end Compile

end Graded
