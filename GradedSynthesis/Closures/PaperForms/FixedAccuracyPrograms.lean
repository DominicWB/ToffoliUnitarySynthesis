import GradedSynthesis.Closures.OnlineBridge.Admissible
import GradedSynthesis.Closures.RecursiveUniform.CommonLayout
import GradedSynthesis.Closures.SelBin.PaidCorrections
import GradedSynthesis.Closures.SelBin.PaidSelGen

/-!
# Fixed-accuracy programs (Proposition 3.1)

For each power of two `d = 2^l`, `l ≥ 4095`, one family of programs has all the properties of
Proposition 3.1: the well-formed descriptions, those whose leaf strings are valid leaf codes.

* `exists_wellFormed`: on any register of at least 4095 qubits, every matrix of norm at most
  `2⁻¹⁰` has a well-formed description whose clean block is within `2⁻¹⁰/4` of it.
* `family d`, `V ω`, `J₀ d`, `B ω`: the family, the unitary of a program on the data and
  persistent work qubits, the common isometry and the clean block `B_ω = J₀† V_ω J₀`.
* `circuit ω`, `selection k xs hx μ`: the circuit of one program, and the circuit that selects
  coherently among the programs of the list `xs`. Their wires do not depend on the programs.
* `dyadic A`, `input A`, `listed A`: a table of complex dyadic numbers as a matrix and as an input
  of the classical algorithm, and the order in which the algorithms list the entries of a matrix.
* `fixed_accuracy_programs`: Proposition 3.1 (i), (ii) and (iii) for this family.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 65536

namespace Graded.Paper.FixedAccuracy

open Exec Gen Gen.BinSel Upper Round Depth Sec5 Algo Algo.X Algo.X.Paid CommonLayout

/-! ### Every target has a well-formed description -/

/-- **Proposition 3.1(i) with well-formed descriptions**: on a data register `D` of at least 4095
qubits, every matrix `A` with `‖A‖ ≤ 2⁻¹⁰` has a well-formed description whose clean block is
within `2⁻¹⁰/4` of `A`. -/
theorem exists_wellFormed (D : Type) [Fintype D] [DecidableEq D] (hD : 4095 ≤ Fintype.card D)
    (A : Op D) (hA : ‖A‖ ≤ (2⁻¹ : ℝ) ^ 10) :
    ∃ x : FDesc (walshFam (Fintype.card D)) (kk (Fintype.card D) + 1),
      WFDesc (kk (Fintype.card D) + 1) x ∧
      ‖Precision.progBlock (Level.KX.unit (D := D) x) - A‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 := by
  obtain ⟨x, ⟨S, w, -, hτ, hxS⟩, hx⟩ := exists_gen hD (absSupply_walshFam _ hD)
    (trIS D hD (eDataX D hD) A) (by rw [norm_trIS]; exact hA)
  have hb : trIS D hD (eDataX D hD) (Precision.progBlock (Level.KX.unit (D := D) x)) =
      decBlock hD x := by
    rw [show Level.KX.unit (D := D) x = _ from finCoreX_unit walshFam absSupply_walshFam D hD x]
    exact trIS_progBlock hD (eDataX D hD) (ωX hD) walshFam x
  refine ⟨x, hxS ▸ wfDesc_genD hD _ S _ hτ w, ?_⟩
  rw [← norm_trIS hD (eDataX D hD), trIS_sub, hb]
  exact hx

/-! ### The family of programs in dimension `d` -/

/-- The data register of dimension `d`: `log₂ d` qubits for a power of two `d ≥ 2^4095`. -/
abbrev Data (d : ℕ) : Type := Fin (qOf d)

/-- The persistent work register, the same for all programs of dimension `d`. -/
abbrev Work (d : ℕ) : Type := Fin (concWork (lN d))

/-- **The family of programs in dimension `d`**: the well-formed descriptions. -/
def family (d : ℕ) : Set (Program d) := {ω | WFDesc (kk (lN d) + 1) ω}

/-- **The common isometry** `J₀`: append the persistent work qubits in state `|0⟩`. -/
noncomputable def J₀ (d : ℕ) : Matrix (Bits (Data d ⊕ Work d)) (Bits (Data d)) ℂ :=
  cleanEmb (Data d) (Work d)

/-- The unitary `V_ω` of a program, on the data and persistent work qubits. -/
noncomputable def V {d : ℕ} (ω : Program d) : Op (Data d ⊕ Work d) := Level.KX.unit ω

/-- **The clean block** `B_ω = J₀† V_ω J₀`. -/
noncomputable def B {d : ℕ} (ω : Program d) : Op (Data d) := (J₀ d)ᴴ * V ω * J₀ d

/-- The temporary qubits of the circuit of a single program. -/
abbrev Temp (d : ℕ) : Type := Fin (progTemp (lN d))

/-- The circuit of a single program. Its wires depend on `d` alone. -/
noncomputable def circuit {d : ℕ} (ω : Program d) : Circ ((Data d ⊕ Work d) ⊕ Temp d) :=
  progCirc (Data d) (hlN d) ω

/-- **The circuit for `SEL_bin`**: coherent selection among the programs of the nonempty list
`xs`, with `k` control qubits, `⌈log₂ m⌉` qubits for the binary index, `m = xs.length`, and the
table `μ` that gives the operation (`V_j`, its adjoint or the identity) for each index `j < m` and
each control setting. Its wires depend on `d`, `k` and `m` alone. -/
noncomputable def selection {d : ℕ} (k : ℕ) (xs : List (Program d)) (hx : xs ≠ [])
    (μ : Fin xs.length → Bits (Fin k) → Bits (Fin 2)) :
    Circ ((Fin k ⊕ (Fin (Nat.clog 2 xs.length) ⊕ (Data d ⊕ Work d))) ⊕ TL d k xs.length) :=
  binCircL d k xs.length μ (asOut d xs (xs.head hx))

/-! ### Dyadic matrices -/

/-- A matrix on the data register with its rows and columns in the fixed order in which the
classical algorithms list the entries of a matrix. -/
noncomputable def listed {d : ℕ} (A : Op (Data d)) : Mat (shp (lN d)) (kk (lN d) + 1) :=
  trIS (Data d) (hlN d) (eDataX _ (hlN d)) A

/-- The matrix of a table of complex dyadic numbers. -/
noncomputable def dyadic {d : ℕ} (A : Bits (Data d) → Bits (Data d) → DyC) : Op (Data d) :=
  Matrix.of fun x y => (A x y).val

/-- A table of complex dyadic numbers as an input of the classical algorithm: the same entries,
with the rows and columns in the order of `listed`. -/
noncomputable def input {d : ℕ} (A : Bits (Data d) → Bits (Data d) → DyC) :
    InMat ((shp (lN d)).dim (kk (lN d) + 1)) :=
  let e := (rkIx (shp (lN d)) (kk (lN d) + 1)).symm.trans (ixES _ (hlN d) (eDataX _ (hlN d))).symm
  fun a b => A (e a) (e b)

private theorem listed_sub {d : ℕ} (A A' : Op (Data d)) :
    listed (A - A') = listed A - listed A' := trIS_sub _ _ _ _

private theorem norm_listed {d : ℕ} (A : Op (Data d)) : ‖listed A‖ = ‖A‖ := norm_trIS _ _ _

private theorem listed_B {d : ℕ} (ω : Program d) : listed (B ω) = decBlock (hlN d) ω :=
  clean_eq d ω

private theorem tgtIn_input {d : ℕ} (A : Bits (Data d) → Bits (Data d) → DyC) :
    tgtIn (input A) = listed (dyadic A) := by
  ext i j
  simp [tgtIn, input, listed, dyadic, trIS, InMat.val]

private theorem norm_input {d : ℕ} (A : Bits (Data d) → Bits (Data d) → DyC) :
    ‖(input A).val‖ = ‖dyadic A‖ :=
  (norm_tgtIn _).symm.trans ((congrArg norm (tgtIn_input A)).trans (norm_listed _))

/-! ### The parts of Proposition 3.1 -/

private theorem dimension_spec {l d : ℕ} (hl : 4095 ≤ l) (hd : d = 2 ^ l) :
    2 ≤ d ∧ qOf d = l ∧ lN d = l ∧ 2 ^ qOf d = d := by
  subst hd
  obtain ⟨h2, hq, hdl⟩ := dimension l hl
  exact ⟨h2, hq, hdl, by rw [hq]⟩

private theorem length_modeList {k m : ℕ} (μ : Fin m → Bits (Fin k) → Bits (Fin 2)) :
    (modeList μ).length = m * 2 ^ k * 2 := by simp [modeList]

private theorem circuit_spec {d : ℕ} (ω : Program d) :
    V ω ∈ Matrix.unitaryGroup (Bits (Data d ⊕ Work d)) ℂ ∧ (circuit ω).Elem ∧
      RecordsAre (circuit ω) (cleanEmb (Data d ⊕ Work d) (Temp d))
        (cleanEmb (Data d ⊕ Work d) (Temp d)) (V ω) (layoutWeights (lN d)) := by
  obtain ⟨Cp, -, hprog⟩ := progCirc_spec
  have h := hprog (Data d) (hlN d) ω
  exact ⟨Level.KX.unit_mem ω, h.1, h.2.1⟩

private theorem selection_spec {d : ℕ} (h2 : 2 ≤ d) (k : ℕ) (xs : List (Program d)) (hx : xs ≠ [])
    (μ : Fin xs.length → Bits (Fin k) → Bits (Fin 2)) :
    (selection k xs hx μ).Elem ∧
      Implements (selection k xs hx μ)
        (cleanEmb (Fin k ⊕ (Fin (Nat.clog 2 xs.length) ⊕ (Data d ⊕ Work d)))
          (TL d k xs.length))
        (Precision.binSel (fun j : Fin xs.length => V xs[j]) μ) := by
  have h := selector_spec d k xs hx (modeList μ) (length_modeList μ) h2
  simp only [modes_encode] at h
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

private theorem selection_counts : ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, 2 ≤ d → 2 ^ qOf d = d →
    ∀ (k : ℕ) (xs : List (Program d)) (hx : xs ≠ [])
      (μ : Fin xs.length → Bits (Fin k) → Bits (Fin 2)),
      ((selection k xs hx μ).tofCount : ℝ) ≤ C * 2 ^ k * (d * √xs.length) ∧
      (Fintype.card ((Fin k ⊕ (Fin (Nat.clog 2 xs.length) ⊕ (Data d ⊕ Work d))) ⊕
        TL d k xs.length) : ℝ) ≤ C * 2 ^ k * (d * √xs.length) ∧
      ((Fintype.card (TL d k xs.length) + (selection k xs hx μ).opCount : ℕ) : ℝ) ≤
        C * 2 ^ k * ((d : ℝ) ^ 2 * xs.length / Real.logb 2 (2 + d * xs.length)) := by
  obtain ⟨C, hC, Hc⟩ := selector_counts
  refine ⟨C, hC, fun {d} h2 hd k xs hx μ => ?_⟩
  have h := Hc d k xs hx (modeList μ) h2 (length_modeList μ)
  have hR : (2 : ℝ) ^ qOf d = d := by exact_mod_cast congrArg (Nat.cast (R := ℝ)) hd
  simp only [modes_encode, hR] at h
  exact h

/-- **The output of the search for one program**: a well-formed description within the accuracy of
Proposition 3.1(i), with the numerators of its clean block. -/
theorem corrections_output {l : ℕ} (hl : 4095 ≤ l) (M : InMat ((shp l).dim (kk l + 1)))
    (hM : ‖M.val‖ ≤ 2⁻¹ ^ 10) (r : ℕ)
    (out : List (FDesc (walshFam l) (kk l + 1) × BXX l × TX l (kk l + 1)))
    (h : Rnd.Outs (corrections hl 1 M r) (some out)) :
    ∃ x, WFDesc (kk l + 1) x ∧ ∃ X R, out = [(x, X, R)] ∧
      ‖decBlock hl x - tgtIn M‖ ≤ 2⁻¹ ^ 10 / 4 ∧ RepX (Er l 0 M.size + 1) X (decBlock hl x) := by
  obtain ⟨⟨x, X, R⟩, rfl, hz⟩ := (oneTarget hl M hM r).1 out h
  rw [corrections_eq] at h
  exact ⟨x, (Bridge.corrIn_admissible hl M hM le_rfl r _ h).2.2 x (List.mem_singleton_self _),
    X, R, rfl, hz.1, hz.2.2.1⟩

private theorem find_program {d : ℕ} (hd : 2 ^ qOf d = d)
    {A : Bits (Data d) → Bits (Data d) → DyC} {S : ℕ} (hS : ∀ x y, (A x y).size ≤ S)
    (hA : ‖dyadic A‖ ≤ (2⁻¹ : ℝ) ^ 10) (r : ℕ) :
    (∀ out, Rnd.Outs (corrections (hlN d) 1 (input A) r) (some out) →
      ∃ ω ∈ family d, ∃ X R, out = [(ω, X, R)] ∧
        ‖B ω - dyadic A‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 ∧
        RepX (Er (lN d) 0 (input A).size + 1) X (listed (B ω))) ∧
      Rnd.prob (corrections (hlN d) 1 (input A) r) (fun o => o = none) ≤ (1 / 2) ^ r ∧
      Rnd.ecost (corrections (hlN d) 1 (input A) r) ≤ 1205 * ((d + S + 3 : ℕ) : ℝ) ^ 1140 := by
  have hM := (norm_input A).trans_le hA
  have H := oneTarget (hlN d) (input A) hM r
  refine ⟨fun out h => ?_, H.2.1, H.2.2.trans ?_⟩
  · refine (corrections_output (hlN d) (input A) hM r out h).imp fun ω h1 => ⟨h1.1, ?_⟩
    refine h1.2.imp fun X => Exists.imp fun R h2 => ⟨h2.1, ?_, ?_⟩
    · rw [← norm_listed, listed_sub, listed_B, ← tgtIn_input]
      exact h2.2.1
    · rw [listed_B]
      exact h2.2.2
  · have hle : 2 ^ lN d + 1 + (input A).size + 2 ≤ d + S + 3 := by
      have h1 : (input A).size ≤ S := Finset.sup_le fun _ _ => hS _ _
      have h2 : 2 ^ lN d = d := by rw [Crude.lN_eq, hd]
      omega
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hle) 1140) (by norm_num)

private theorem compile_list : ∃ C K : ℕ, ∀ {d : ℕ}, 2 ≤ d → 2 ^ qOf d = d →
    ∀ (k : ℕ) (xs : List (Program d)) (hx : xs ≠ [])
      (μ : Fin xs.length → Bits (Fin k) → Bits (Fin 2)), (∀ ω ∈ xs, ω ∈ family d) →
      let a := compileList d k xs hx (modeList μ)
      List.Forall₂ (fun X ω => RepX (eB (lN d) (kk (lN d) + 1)) X (listed (B ω))) a.val.1 xs ∧
      Prg.circ LRule.sem a.val.2 = (selection k xs hx μ).map (numL d k xs.length) ∧
      Function.Injective (numL d k xs.length) ∧
      ∀ h : List Bool,
        (controller (wcBL d k xs.length) a.val.2 h).val =
          ((selection k xs hx μ).map (numL d k xs.length)).run h ∧
        a.cost + Prg.size LRule.sem a.val.2 +
            (controller (wcBL d k xs.length) a.val.2 h).cost ≤
          C * (d + xs.length + 2 ^ k + 2) ^ K := by
  refine supplied_spec.imp fun C => Exists.imp fun K Hs {d} h2 hd k xs hx μ hxs => ?_
  have h := Hs d k xs hx (modeList μ) h2 (length_modeList μ) hxs
  simp only [modes_encode, hd] at h
  exact ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-! ### Proposition 3.1 -/

/-- **Proposition 3.1 (fixed-accuracy programs).** There are absolute constants `C > 0` and
`C', K` such that for every power of two `d = 2^l` with `l ≥ 4095` the one family `family d`, of
unitaries `V_ω` on the data and persistent work qubits, has the following properties.

* *Common layout.* The circuits `circuit ω` consist of elementary gates on the same wires. On every
  measurement record `h` and every input, `circuit ω` applies `γ_h V_ω` and restores its temporary
  qubits to `|0⟩`, with `γ_h ≥ 0`, `∑_h γ_h² = 1` and the same scalars for all programs. The
  isometry `J₀`, which appends the persistent work qubits in state `|0⟩`, is common to them.
* *(i) Approximation.* Every matrix `A` with `‖A‖ ≤ 2⁻¹⁰` has a program `ω` in the family with
  `‖B_ω - A‖ ≤ 2⁻¹⁰/4`, where `B_ω = J₀† V_ω J₀`.
* *(ii) Coherent selection.* For any list of `m ≥ 1` programs of the family, `k` control qubits
  and any table `μ` of operations, `selection k xs hx μ` implements `SEL_bin` (Eq. (40)) in the
  sense of Eq. (38) on arbitrary inputs. On every record it uses at most `C 2^k d √m` Toffoli
  gates and at most `C 2^k d² m / log₂(2 + d m)` elementary operations, the preparation of its
  temporary qubits included, and it has at most `C 2^k d √m` qubits in all.
* *(iii) Classical compilation, one target.* For a complex dyadic `A` with `‖A‖ ≤ 2⁻¹⁰` whose
  numerators and denominators have at most `S` bits, the algorithm returns a program `ω` as in (i)
  and the numerators `X` of its exact clean block `B_ω` over a power of two. For every bound `r` on
  the number of trials it returns nothing with probability at most `2^(-r)`, and the expected sum of
  the charges recorded by the structured counter `Rnd` is at most `1205 (d + S + 3)^1140`. These
  include the scan and alignment of the input. The polynomials that define the binary fields and the
  thresholds of the norm tests are used as given numbers. In particular, the search for these
  polynomials is not charged here.
* *(iii) Classical compilation, a list.* From the programs and the table of (ii),
  `compileList` deterministically computes the exact clean blocks and a description of the circuit
  `selection k xs hx μ` with numbered wires. On every measurement record the controller issues the
  operations of this circuit. The charges recorded by the counter `Cnt` for the compilation, the
  size of the description and the charges recorded for the controller during execution have a sum
  of at most `C' (d + m + 2^k + 2)^K`.

The count here is that of the Toffoli instructions; `coherent_selection_cliffordT` gives the bounds
for the `T` count of the paper. -/
theorem fixed_accuracy_programs :
    ∃ (C : ℝ) (C' K : ℕ), 0 < C ∧ ∀ l d : ℕ, 4095 ≤ l → d = 2 ^ l →
      -- the common circuit layout and the common isometry
      (qOf d = l ∧ (J₀ d)ᴴ * J₀ d = 1 ∧ Weights (layoutWeights l) 1 ∧
        ∀ ω ∈ family d, V ω ∈ Matrix.unitaryGroup (Bits (Data d ⊕ Work d)) ℂ ∧
          (circuit ω).Elem ∧
          RecordsAre (circuit ω) (cleanEmb (Data d ⊕ Work d) (Temp d))
            (cleanEmb (Data d ⊕ Work d) (Temp d)) (V ω) (layoutWeights l)) ∧
      -- (i) approximation
      (∀ A : Op (Data d), ‖A‖ ≤ (2⁻¹ : ℝ) ^ 10 →
        ∃ ω ∈ family d, ‖B ω - A‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4) ∧
      -- (ii) coherent selection
      (∀ (k : ℕ) (xs : List (Program d)) (hx : xs ≠ [])
        (μ : Fin xs.length → Bits (Fin k) → Bits (Fin 2)), (∀ ω ∈ xs, ω ∈ family d) →
        (selection k xs hx μ).Elem ∧
        Implements (selection k xs hx μ)
          (cleanEmb (Fin k ⊕ (Fin (Nat.clog 2 xs.length) ⊕ (Data d ⊕ Work d)))
            (TL d k xs.length))
          (Precision.binSel (fun j : Fin xs.length => V xs[j]) μ) ∧
        ((selection k xs hx μ).tofCount : ℝ) ≤ C * 2 ^ k * (d * √xs.length) ∧
        (Fintype.card ((Fin k ⊕ (Fin (Nat.clog 2 xs.length) ⊕ (Data d ⊕ Work d))) ⊕
          TL d k xs.length) : ℝ) ≤ C * 2 ^ k * (d * √xs.length) ∧
        ((Fintype.card (TL d k xs.length) + (selection k xs hx μ).opCount : ℕ) : ℝ) ≤
          C * 2 ^ k * ((d : ℝ) ^ 2 * xs.length / Real.logb 2 (2 + d * xs.length))) ∧
      -- (iii) classical compilation: finding a program for one target
      (∀ (A : Bits (Data d) → Bits (Data d) → DyC) (S : ℕ), (∀ x y, (A x y).size ≤ S) →
        ‖dyadic A‖ ≤ (2⁻¹ : ℝ) ^ 10 → ∀ r : ℕ,
        (∀ out, Rnd.Outs (corrections (hlN d) 1 (input A) r) (some out) →
          ∃ ω ∈ family d, ∃ X R, out = [(ω, X, R)] ∧
            ‖B ω - dyadic A‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 ∧
            RepX (Er (lN d) 0 (input A).size + 1) X (listed (B ω))) ∧
        Rnd.prob (corrections (hlN d) 1 (input A) r) (fun o => o = none) ≤ (1 / 2) ^ r ∧
        Rnd.ecost (corrections (hlN d) 1 (input A) r) ≤ 1205 * ((d + S + 3 : ℕ) : ℝ) ^ 1140) ∧
      -- (iii) classical compilation: constructing and executing the circuit of (ii)
      (∀ (k : ℕ) (xs : List (Program d)) (hx : xs ≠ [])
        (μ : Fin xs.length → Bits (Fin k) → Bits (Fin 2)), (∀ ω ∈ xs, ω ∈ family d) →
        let a := compileList d k xs hx (modeList μ)
        List.Forall₂ (fun X ω => RepX (eB (lN d) (kk (lN d) + 1)) X (listed (B ω))) a.val.1 xs ∧
        Prg.circ LRule.sem a.val.2 = (selection k xs hx μ).map (numL d k xs.length) ∧
        Function.Injective (numL d k xs.length) ∧
        ∀ h : List Bool,
          (controller (wcBL d k xs.length) a.val.2 h).val =
            ((selection k xs hx μ).map (numL d k xs.length)).run h ∧
          a.cost + Prg.size LRule.sem a.val.2 +
              (controller (wcBL d k xs.length) a.val.2 h).cost ≤
            C' * (d + xs.length + 2 ^ k + 2) ^ K) := by
  refine selection_counts.imp fun C hC => compile_list.imp fun C' => Exists.imp fun K hcomp =>
    ⟨hC.1, fun l d hl hd => ?_⟩
  obtain ⟨h2, hq, hdl, hp⟩ := dimension_spec hl hd
  refine ⟨⟨hq, cleanEmb_isometry _ _, layoutWeights_valid l, fun ω _ => ?_⟩,
    fun A hA => exists_wellFormed (Data d) (hlN d) A hA,
    fun k xs hx μ _ => ⟨(selection_spec h2 k xs hx μ).1, (selection_spec h2 k xs hx μ).2,
      hC.2 h2 hp k xs hx μ⟩,
    fun A S hS hA r => find_program hp hS hA r, fun k xs hx μ hxs => hcomp h2 hp k xs hx μ hxs⟩
  rw [← hdl]
  exact circuit_spec ω

end Graded.Paper.FixedAccuracy
