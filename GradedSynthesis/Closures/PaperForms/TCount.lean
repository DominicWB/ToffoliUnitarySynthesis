import GradedSynthesis.Closures.Elementary.TCount
import GradedSynthesis.Closures.HighPrecisionMachine.Execution
import GradedSynthesis.Closures.InputPrecision.InputRounding
import GradedSynthesis.Closures.OnlineBridge.Execution
import GradedSynthesis.Closures.PaperForms.FixedAccuracyPrograms
import GradedSynthesis.Closures.PaperForms.GeometricPreparation
import GradedSynthesis.Closures.PaperForms.SingleProgram
import GradedSynthesis.Closures.SuppliedListMachine.Execution

/-!
# The results of the paper for the `T` count

The paper bounds the number `G_T` of `T` and `T†` gates. The circuits of the construction are
specified with Toffoli instructions, and the theorems on the individual constructions bound the
number of these instructions. Here we state the results for the circuit in which every instruction is
replaced by its exact circuit of seven `T` or `T†` gates, six CNOTs and two Hadamard gates
(`Circ.expandTof`, Section 2.1). This circuit has the same wires and the same maps on every record.
Every `T` or `T†` gate and all fifteen gates of each instruction are counted.

* `FixedAccuracy.coherent_selection_cliffordT`: the programs and part (ii) of Proposition 3.1.
* `SingleProgram.single_program_cliffordT`: the costs in Lemma 7.4.
* `ProgScheme.selectBin_cliffordT`: Proposition 7.6.
* `SuppliedListMachine.selection_execution_cliffordT`: Proposition 8.2(ii) and the last two
  sentences of Proposition 3.1(iii) on the bit machine.
* `GeometricPreparation.geometric_preparation_cliffordT`: Lemma 9.1.
* `CompileV3.Bridge.theorem12_execution_cliffordT`: Theorem 2.2 on the bit machine.
* `InputRounding.rounded_input_cliffordT`: the remark on `O(log N + p)` bits per matrix element.
* `HighPrecisionMachine.propositionE1_execution_cliffordT`: Proposition E.1 on the bit machine.

The programs on the bit machine write a Toffoli gate as one instruction, as the paper allows, and
their running times are those for this description. By `Circ.run_expandTof` each instruction can be
expanded when it occurs, for every sequence of measurement outcomes.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 65536

namespace Graded

/-! ### Proposition 7.6 -/

namespace Precision.ProgScheme

open Precision Precision.Bin

/-- **Proposition 7.6 for the `T` count.** The statement of `selectBin` for a circuit of elementary
Clifford+`T` gates: on arbitrary inputs and every measurement record it implements the selection of
Eq. (40). Its number of `T` and `T†` gates and its number of qubits are at most `C 2^k d √m`, and its
number of elementary operations, together with the preparation of its temporary qubits, at most
`C 2^k d² m / log₂ (2 + d m)`, with `C = 15 Cbin`. -/
theorem selectBin_cliffordT (S : ProgScheme) (D : Type) [Fintype D] [DecidableEq D]
    (hD : 4095 ≤ Fintype.card D) {m : ℕ} (hm : 0 < m) (k : ℕ) (xs : Fin m → S.Desc D)
    (μ : Fin m → Bits (Fin k) → Bits (Fin 2)) :
    ∃ (t : ℕ) (cs : Circ ((Fin k ⊕ (Fin (Nat.clog 2 m) ⊕
        (D ⊕ Fin (S.work (Fintype.card D))))) ⊕ Fin t)),
      cs.ElemCT ∧
      Implements cs (cleanEmb (Fin k ⊕ (Fin (Nat.clog 2 m) ⊕
          (D ⊕ Fin (S.work (Fintype.card D))))) (Fin t))
        (binSel (fun j => S.unit (xs j)) μ) ∧
      (cs.tcount : ℝ) ≤ 15 * S.Cbin * 2 ^ k * (2 ^ Fintype.card D * Real.sqrt m) ∧
      (Fintype.card ((Fin k ⊕ (Fin (Nat.clog 2 m) ⊕ (D ⊕ Fin (S.work (Fintype.card D))))) ⊕
          Fin t) : ℝ) ≤ 15 * S.Cbin * 2 ^ k * (2 ^ Fintype.card D * Real.sqrt m) ∧
      ((t + cs.opCount : ℕ) : ℝ) ≤ 15 * S.Cbin * 2 ^ k *
        (((2 : ℝ) ^ Fintype.card D) ^ 2 * m / Real.logb 2 (2 + 2 ^ Fintype.card D * m)) := by
  obtain ⟨t, cs, he, hi, ht, hw, ho⟩ := S.selectBin D hD hm k xs μ
  obtain ⟨h1, h2, h3⟩ := Circ.cliffordT_of_elem he
  have h2' : (cs.expandTof.tcount : ℝ) = 7 * cs.tofCount := by exact_mod_cast h2
  have h3' : ((t + cs.expandTof.opCount : ℕ) : ℝ) ≤ 15 * ((t + cs.opCount : ℕ) : ℝ) := by
    exact_mod_cast (by omega : t + cs.expandTof.opCount ≤ 15 * (t + cs.opCount))
  have h0 : (0 : ℝ) ≤ cs.tofCount := Nat.cast_nonneg _
  have hw0 := (Nat.cast_nonneg (α := ℝ) _).trans hw
  exact ⟨t, cs.expandTof, h1, Circ.implements_expandTof hi, by linarith, by linarith, by linarith⟩

end Precision.ProgScheme

namespace Paper

/-! ### Proposition 3.1 -/

namespace FixedAccuracy

open Exec Gen Gen.BinSel Upper Round Depth Sec5 Algo Algo.X Algo.X.Paid CommonLayout

/-- **The circuits of Proposition 3.1 and part (ii) for the `T` count.** There is a constant `C > 0`
such that for every power of two `d = 2^l` with `l ≥ 4095`:

* for every program `ω` of the family the expanded circuit consists of elementary Clifford+`T` gates
  and applies `γ_h V_ω` on every measurement record `h`, with the scalars common to all programs;
* for any list of `m ≥ 1` programs of the family, `k` control qubits and any table `μ` of
  operations, the expanded selection circuit consists of elementary Clifford+`T` gates and
  implements `SEL_bin` (Eq. (40)) on arbitrary inputs. On every record it uses at most `C 2^k d √m`
  gates `T` or `T†` and at most `C 2^k d² m / log₂ (2 + d m)` elementary operations, the preparation
  of its temporary qubits included, and it has at most `C 2^k d √m` qubits in all.

The family, its circuits and the selection circuits are those of `fixed_accuracy_programs`. -/
theorem coherent_selection_cliffordT : ∃ C : ℝ, 0 < C ∧ ∀ l d : ℕ, 4095 ≤ l → d = 2 ^ l →
    (∀ ω ∈ family d, (circuit ω).expandTof.ElemCT ∧
      RecordsAre (circuit ω).expandTof (cleanEmb (Data d ⊕ Work d) (Temp d))
        (cleanEmb (Data d ⊕ Work d) (Temp d)) (V ω) (layoutWeights l)) ∧
    ∀ (k : ℕ) (xs : List (Program d)) (hx : xs ≠ [])
      (μ : Fin xs.length → Bits (Fin k) → Bits (Fin 2)), (∀ ω ∈ xs, ω ∈ family d) →
      (selection k xs hx μ).expandTof.ElemCT ∧
      Implements (selection k xs hx μ).expandTof
        (cleanEmb (Fin k ⊕ (Fin (Nat.clog 2 xs.length) ⊕ (Data d ⊕ Work d))) (TL d k xs.length))
        (Precision.binSel (fun j : Fin xs.length => V xs[j]) μ) ∧
      ((selection k xs hx μ).expandTof.tcount : ℝ) ≤ C * 2 ^ k * (d * √xs.length) ∧
      (Fintype.card ((Fin k ⊕ (Fin (Nat.clog 2 xs.length) ⊕ (Data d ⊕ Work d))) ⊕
        TL d k xs.length) : ℝ) ≤ C * 2 ^ k * (d * √xs.length) ∧
      ((Fintype.card (TL d k xs.length) + (selection k xs hx μ).expandTof.opCount : ℕ) : ℝ) ≤
        C * 2 ^ k * ((d : ℝ) ^ 2 * xs.length / Real.logb 2 (2 + d * xs.length)) := by
  obtain ⟨C, C', K, hC, h⟩ := fixed_accuracy_programs
  refine ⟨15 * C, by positivity, fun l d hl hd => ?_⟩
  obtain ⟨⟨-, -, -, h1⟩, -, h2, -⟩ := h l d hl hd
  refine ⟨fun ω hω => ⟨Circ.elemCT_expandTof (h1 ω hω).2.1, ?_⟩, fun k xs hx μ hxs => ?_⟩
  · have := (h1 ω hω).2.2
    unfold RecordsAre at this ⊢
    rwa [Circ.recs_expandTof]
  obtain ⟨he, hi, ht, hw, ho⟩ := h2 k xs hx μ hxs
  obtain ⟨k1, k2, k3⟩ := Circ.cliffordT_of_elem he
  have k2' : ((selection k xs hx μ).expandTof.tcount : ℝ) = 7 * (selection k xs hx μ).tofCount := by
    exact_mod_cast k2
  have k3' : ((Fintype.card (TL d k xs.length) + (selection k xs hx μ).expandTof.opCount : ℕ) : ℝ) ≤
      15 * ((Fintype.card (TL d k xs.length) + (selection k xs hx μ).opCount : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Fintype.card (TL d k xs.length) +
      (selection k xs hx μ).expandTof.opCount ≤
        15 * (Fintype.card (TL d k xs.length) + (selection k xs hx μ).opCount))
  have h0 : (0 : ℝ) ≤ (selection k xs hx μ).tofCount := Nat.cast_nonneg _
  have hw0 := (Nat.cast_nonneg (α := ℝ) _).trans hw
  exact ⟨k1, Circ.implements_expandTof hi, by linarith, by linarith, by linarith⟩

end FixedAccuracy

/-! ### Lemma 7.4 -/

namespace SingleProgram

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {I O : Set ι}

omit [Fintype ι] in
private lemma expandTof_ofList_cnot : ∀ (gs : List (Gate ι)) (c : Circ ι),
    (∀ g ∈ gs, ∃ u v, g = Gate.cnot u v) →
      ((Circ.ofList gs).seq c).expandTof = (Circ.ofList gs).seq c.expandTof
  | [], _, _ => rfl
  | g :: gs, c, h => by
    obtain ⟨u, v, rfl⟩ := h g List.mem_cons_self
    show (Circ.ofList (Gate.cnot u v).expandTof).seq ((Circ.ofList gs).seq c).expandTof = _
    rw [expandTof_ofList_cnot gs c fun g hg => h g (List.mem_cons_of_mem _ hg)]
    rfl

omit [Fintype ι] in
private lemma CostApart.ofList_seq {c : Circ ι} {n K : ℕ} (hc : CostApart I O c n K) :
    ∀ gs : List (Gate ι), CostApart I O ((Circ.ofList gs).seq c) (n + gs.length) K
  | [] => hc
  | g :: gs => (CostApart.ofList_seq hc gs).gate g

omit [Fintype ι] in
/-- Replacing every Toffoli gate by fifteen gates multiplies the number of operations apart from
the binary linear maps by at most fifteen. The linear maps consist of CNOTs and do not change. -/
lemma CostApart.expandTof {c : Circ ι} {n K : ℕ} (hc : CostApart I O c n K) :
    CostApart I O c.expandTof (15 * n) K := by
  induction hc with
  | stop => exact .stop
  | gate g _ ih =>
    refine (ih.ofList_seq g.expandTof).more ?_
    have h1 := g.length_expandTof_le
    have h2 := g.tof_le_one
    omega
  | meas i _ _ ih₀ ih₁ => exact (ih₀.meas i ih₁).more (by omega)
  | reads hg _ ih =>
    rw [expandTof_ofList_cnot _ _ fun g h => by
      obtain ⟨u, v, -, -, -, h⟩ := hg.1 g h
      exact ⟨u, v, h⟩]
    exact ih.reads hg
  | more _ hn ih => exact ih.more (by omega)

end

open Level Level.Controls Level.Pub Prog Round Depth Supply Bank Colour ControlledPrograms

/-- **The costs in Lemma 7.4 for the `T` count.** There is a constant `C` such that for every
`l ≥ 4095` one application of a fixed program `p` of dimension `d = 2^l` has the following
properties. Here `whole` is the circuit of `single_program`: it consists of the gates `inds`, `hads`
and `czs`, the recursive circuit `c` of the construction (`IsConstructedTop`) and the gates `inds`
again.

* The circuit in which every Toffoli gate is replaced by its exact circuit consists of elementary
  Clifford+`T` gates and applies the program on every measurement record, from zero temporary qubits
  to zero temporary qubits.
* It has at most `C d` gates `T` or `T†` and at most `C d` qubits.
* Apart from the Clifford gates implementing the phase operations at the root (`czs`) and the binary
  linear maps for reading and erasing instructions, which have `instructionBits l ≤ C d` output bits
  altogether, it has at most `C d` elementary operations. -/
theorem single_program_cliffordT : ∃ C : ℕ, ∀ (l : ℕ) (hl : 4095 ≤ l),
    instructionBits l ≤ C * 2 ^ l ∧
    ∃ (Scc : Type) (_ : Fintype Scc) (_ : DecidableEq Scc) (_ : Rk Scc),
      Fintype.card (IW (plan l) (kk l) 0 0 0 Scc) ≤ C * 2 ^ l ∧
      ∀ p : FDesc (walshFam l) (kk l + 1),
        ∃ (cs : Fin (2 ^ hcL l (kk l)) →
            Circ ((plan l).CW (kk l) 0 0 (Lch (plan l) (kk l) 0) Scc))
          (c : Circ (IW (plan l) (kk l) 0 0 0 Scc)),
          let inds := rootIndicators (plan l) (kk l) Scc
          let hads := rootHadamards (plan l) (kk l) Scc
          let czs := rootPhases (plan l) hl (kk l) Scc p
          let whole := ((Circ.ofList (inds ++ hads ++ czs)).legal.seq c).seq (Circ.ofList inds)
          IsConstructedTop (plan l) hl (kk l) (fun _ _ _ _ => p) cs c
            (∑ ℓ ∈ Finset.range (kk l + 1), EE l ℓ * indicators l ℓ) ∧
          (∀ {Kc : Type} [Fintype Kc] [DecidableEq Kc]
            (E : Matrix (Bits (IW (plan l) (kk l) 0 0 0 Scc)) Kc ℂ),
            (∀ z κ, E z κ ≠ 0 → TempsZero (plan l) (kk l) Scc z) →
            RecordsAre whole.expandTof E
              ((callOp fun _ => decU hl (kk l + 1) p : Op (IW (plan l) (kk l) 0 0 0 Scc)) * E)
              (1 : Matrix Kc Kc ℂ) (teleWeights (widthsAt l 0).sum) ∧
            ∀ z κ, ((callOp fun _ => decU hl (kk l + 1) p :
                Op (IW (plan l) (kk l) 0 0 0 Scc)) * E) z κ ≠ 0 →
              TempsZero (plan l) (kk l) Scc z) ∧
          whole.expandTof.ElemCT ∧ whole.expandTof.tcount ≤ C * 2 ^ l ∧
          ∃ n : ℕ,
            CostApart (workQubits (plan l) (kk l + 1) 0 0 0 _)
              (workQubits (plan l) (kk l + 1) 0 0 0 _) c.expandTof n (instructionBits l) ∧
            2 * inds.length + hads.length + n ≤ C * 2 ^ l := by
  obtain ⟨C, h⟩ := single_program
  refine ⟨15 * C, fun l hl => ?_⟩
  obtain ⟨-, -, hb, -, -, -, -, Scc, i1, i2, i3, hcard, hp⟩ := h l hl
  have hm : ∀ {a : ℕ}, a ≤ C * 2 ^ l → 15 * a ≤ 15 * C * 2 ^ l := fun h => by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ h
  refine ⟨by have := hm hb; omega, Scc, i1, i2, i3, by have := hm hcard; omega, fun p => ?_⟩
  obtain ⟨cs, c, htop, hrec, hel, htof, -, -, -, -, -, I, n, a, -, hcost, hn, -⟩ := hp p
  refine ⟨cs, c, htop, fun E hE => ⟨?_, (hrec E hE).2⟩, Circ.elemCT_expandTof hel, ?_, 15 * n,
    hcost.expandTof, ?_⟩
  · have := (hrec E hE).1
    unfold RecordsAre at this ⊢
    rwa [Circ.recs_expandTof]
  · have h1 := (Circ.counts_expandTof hel).1
    have h2 := hm htof
    omega
  · have := hm hn
    omega

end SingleProgram

/-! ### Proposition 8.2(ii) -/

namespace SuppliedListMachine

open Precision Precision.Bin CompileV3 BitWhile HighPrecisionMachine Algo.X

/-- **The selection circuit for a given list, with every Toffoli instruction expanded.** `D` is the
description that the program writes and `C` is the constant in Eqs. (42) and (43). -/
structure ExpandedSelection {q m k T : ℕ} (C : ℝ) (xs : Fin m → Program q)
    (μ : Fin m → Bits (Fin k) → Bits (Fin 2)) (D : CircuitDesc (Registers q m k ⊕ Fin T)) :
    Prop where
  /-- The circuit consists of elementary Clifford+`T` gates. -/
  elementary : D.circ.expandTof.ElemCT
  /-- The circuit implements the selection of Eq. (40) for arbitrary inputs and every measurement
  record, with all temporary qubits returned to `|0⟩`. -/
  selects : Implements D.circ.expandTof (cleanEmb (Registers q m k) (Fin T))
    (binSel (fun j => finUnitC (xs j)) μ)
  /-- Eq. (42) for the number of `T` and `T†` gates. -/
  tcount : (D.circ.expandTof.tcount : ℝ) ≤ C * (2 ^ q * Real.sqrt m)
  /-- Eq. (42) for the number of qubits. -/
  qubits : (Fintype.card (Registers q m k ⊕ Fin T) : ℝ) ≤ C * (2 ^ q * Real.sqrt m)
  /-- Eq. (43) for the number of elementary operations, even together with the number of qubits. -/
  operations : (D.circ.expandTof.opCount : ℝ) + Fintype.card (Registers q m k ⊕ Fin T) ≤
    C * (((2 : ℝ) ^ q) ^ 2 * m / Real.logb 2 (2 + 2 ^ q * m))

/-- Every circuit compiled from a given list satisfies the bounds for the `T` count. -/
theorem Compiles.expandTof {a e : DetProg} {q m k T c : ℕ}
    {num : Registers q m k ⊕ Fin T → Fin (Fintype.card (Registers q m k ⊕ Fin T))}
    {R : ℕ} {C : ℝ} {xs : Fin m → Program q} {μ : Fin m → Bits (Fin k) → Bits (Fin 2)}
    {B : Fin m → DyadicMat (2 ^ q)} {D : CircuitDesc (Registers q m k ⊕ Fin T)}
    (h : Compiles a e c num R C xs μ B D) : ExpandedSelection (15 * C) xs μ D := by
  obtain ⟨h1, h2, h3⟩ := Circ.cliffordT_of_elem h.elementary
  have h2' : (D.circ.expandTof.tcount : ℝ) = 7 * D.circ.tofCount := by exact_mod_cast h2
  have h3' : (D.circ.expandTof.opCount : ℝ) ≤ 15 * D.circ.opCount := by exact_mod_cast h3
  have h0 : (0 : ℝ) ≤ D.circ.tofCount := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ Fintype.card (Registers q m k ⊕ Fin T) := Nat.cast_nonneg _
  have ht := h.toffoli
  have hq := h.qubits
  have ho := h.operations
  exact ⟨h1, Circ.implements_expandTof h.selects, by linarith, by linarith, by linarith⟩

/-- **Proposition 8.2(ii), and the last two sentences of Proposition 3.1(iii), on the bit machine,
for the `T` count.** The statement is `selection_execution_constant_control` with the bounds of
Eqs. (42) and (43) for the circuit in which every Toffoli instruction is replaced by its exact
Clifford+`T` circuit (`ExpandedSelection`). -/
theorem selection_execution_cliffordT : ∃ (a e store step : DetProg) (T : ℕ → ℕ → ℕ → ℕ)
    (ctl : ℕ → ℕ → ℕ) (num : ∀ q m k, Registers q m k ⊕ Fin (T q m k) →
      Fin (Fintype.card (Registers q m k ⊕ Fin (T q m k)))),
    (∀ q m k, Numbering (ctl q m) (num q m k)) ∧
    ∀ K : ℕ, ∃ (κ : ℕ) (C : ℝ), 0 < C ∧
      ∀ q m k : ℕ, 4095 ≤ q → 1 ≤ m → k ≤ K → ∀ xs : Fin m → Program q,
        (∀ j, WFDesc _ (xs j)) → ∀ μ : Fin m → Bits (Fin k) → Bits (Fin 2),
          ∃ (B : Fin m → DyadicMat (2 ^ q)) (D : CircuitDesc (Registers q m k ⊕ Fin (T q m k))),
            Compiles a e (ctl q m) (num q m k) (polyBd κ (2 ^ q + m)) C xs μ B D ∧
            Bridge.Controls store step (numbered (num q m k) D) (polyBd κ (2 ^ q + m)) ∧
            ExpandedSelection C xs μ D := by
  obtain ⟨a, e, store, step, T, ctl, num, hnum, h⟩ := selection_execution_constant_control
  refine ⟨a, e, store, step, T, ctl, num, hnum, fun K => ?_⟩
  obtain ⟨κ, C, hC, hK⟩ := h K
  refine ⟨κ, 15 * C, by positivity, fun q m k hq hm hk xs hxs μ => ?_⟩
  obtain ⟨B, D, hD, hc⟩ := hK q m k hq hm hk xs hxs μ
  exact ⟨B, D, hD.mono le_rfl (by linarith), hc, hD.expandTof⟩

end SuppliedListMachine

/-! ### Lemma 9.1 -/

namespace GeometricPreparation

open Coins

private lemma listOp_flatMap_expandTof {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ gs : List (Gate ι), Circ.listOp (gs.flatMap Gate.expandTof) = Circ.listOp gs
  | [] => rfl
  | g :: gs => by
    rw [List.flatMap_cons, Circ.listOp_append, listOp_flatMap_expandTof gs, Gate.listOp_expandTof]
    rfl

private lemma counts_flatMap {ι : Type*} [DecidableEq ι] : ∀ gs : List (Gate ι),
    (∀ g ∈ gs, g.Elem) →
      ((gs.flatMap Gate.expandTof).map Gate.cost).sum = 7 * (gs.map Gate.tof).sum ∧
      (gs.flatMap Gate.expandTof).length = gs.length + 14 * (gs.map Gate.tof).sum
  | [], _ => ⟨rfl, rfl⟩
  | g :: gs, h => by
    have h1 := Gate.counts_expandTof (h g List.mem_cons_self)
    have h2 := counts_flatMap gs fun g hg => h g (List.mem_cons_of_mem _ hg)
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_append,
      List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- **Lemma 9.1 for the `T` count.** The statement of `geometric_preparation` for the circuits in
which every Toffoli gate is replaced by its exact circuit. In either direction there are
`103 P - 130` elementary Clifford+`T` gates, of which `42 P - 56` are `T` or `T†`, on the same
`2 log₂ P + 4` qubits, and there are no measurements. -/
theorem geometric_preparation_cliffordT {k P : ℕ} (hP : P = 2 ^ (k + 1)) :
    ∃ PREP ∈ Matrix.unitaryGroup (Bits (Fin k ⊕ Fin 2)) ℂ,
      PREP *ᵥ ket 0 false false =
        ∑ x ∈ Finset.range (P / 2),
          (2⁻¹ : ℂ) ^ (x + 1) • (ket x true false + ket x true true + ket x false true) +
        (2⁻¹ : ℂ) ^ (P / 2) • ket 0 false false ∧
      (∀ gs ∈ [((prep k).flatMap Gate.expandTof, PREP),
          ((prep k).reverse.flatMap Gate.expandTof, PREPᴴ)],
        Circ.listOp gs.1 * cleanEmb (Fin k ⊕ Fin 2) (Tmp k) =
          cleanEmb (Fin k ⊕ Fin 2) (Tmp k) * gs.2 ∧
        (∀ g ∈ gs.1, g.ElemCT) ∧ gs.1.length = 103 * P - 130 ∧
        (gs.1.map Gate.cost).sum = 42 * P - 56) ∧
      Fintype.card ((Fin k ⊕ Fin 2) ⊕ Tmp k) = 2 * Nat.log 2 P + 4 := by
  obtain ⟨PREP, hU, h0, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, hc⟩ := geometric_preparation hP
  have hP2 : 2 ≤ P := by
    rw [hP, pow_succ]
    have := Nat.one_le_two_pow (n := k)
    omega
  have hel : ∀ gs : List (Gate (CW k)), (∀ g ∈ gs, g.Elem) →
      ∀ g ∈ gs.flatMap Gate.expandTof, g.ElemCT := fun gs h g hg => by
    obtain ⟨g', h1, h2⟩ := List.mem_flatMap.1 hg
    exact Gate.elemCT_of_mem_expandTof (h g' h1) h2
  refine ⟨PREP, hU, h0, ?_, hc⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  obtain ⟨c1, c2⟩ := counts_flatMap _ a2
  obtain ⟨d1, d2⟩ := counts_flatMap _ b2
  refine ⟨⟨by rw [listOp_flatMap_expandTof, a1], hel _ a2, ?_, ?_⟩,
    ⟨by rw [listOp_flatMap_expandTof, b1], hel _ b2, ?_, ?_⟩⟩ <;> omega

end GeometricPreparation

end Paper

/-! ### Theorem 2.2 and Proposition E.1 on the bit machine -/

namespace CompileV3.Bridge

open BitWhile

/-- **Theorem 2.2 on the finite bit machine, for the `T` count.** The statement of
`theorem12_execution` with Eqs. (5)–(7) for the Clifford+`T` circuit. The description that the
program writes has Clifford gates and Toffoli instructions. When every instruction is replaced by
its exact circuit of seven `T` or `T†` gates, six CNOTs and two Hadamard gates (`expandTof`), the
circuit consists of elementary Clifford+`T` gates, satisfies Eqs. (5)–(7) for its number of `T` and
`T†` gates, its number of qubits and its number of elementary operations (`SimBoundsCT`), and has
error at most `2 ^ (-p)` for every unitary `U` within `2 ^ (-(p + 6))` of `M` (`GradedWitness`). -/
theorem theorem12_execution_cliffordT :
  ∃ (a : RandomProg) (e store step : DetProg) (k : ℕ) (C : ℝ),
    0 < C ∧
    ∀ (N p : ℕ) (M : DyadicMat N),
      2 ≤ N → 1 ≤ p →
      (∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U₀) →
      let inp := compileInputVal N p M
      termProb a inp = 1 ∧
      expectedCost a inp ≤ (polyBd k (N + p + M.maxBitLen) : ENNReal) ∧
      ∀ y : Val, 0 < haltProb a inp y →
        ∃ d : CompilerOutput N,
          y = outputVal d ∧
          y.bitLen ≤ polyBd k (N + p) ∧
          d.desc.numSites ≤ polyBd k (N + p) ∧
          (∀ fr : FullRecord d.desc,
            Runs e (fullReqVal y fr) (gateListsVal fr.allActions) (polyBd k (N + p))) ∧
          Controls store step d (polyBd k (N + p)) ∧
          d.desc.circ.Elem ∧
          ∃ (V : Op (Fin d.n ⊕ Fin d.A_sz))
            (hi : Implements d.desc.circ (cleanEmb (Fin d.n ⊕ Fin d.A_sz) (Fin d.T_sz)) V),
            ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
              ∃ hd : DiamondLE (V * dataEmb N d.n (Fin d.A_sz))
                  (dataEmb N d.n (Fin d.A_sz) * U) ((1 / 2 : ℝ) ^ p),
                SimBoundsCT C p (GradedWitness.expandTof
                  ⟨d.n, Fin d.A_sz, Fin d.T_sz, d.desc.circ, V, d.dim_le, hi, hd⟩) := by
  obtain ⟨a, e, store, step, k, C, hC, H⟩ := theorem12_execution
  refine ⟨a, e, store, step, k, 15 * C, by positivity, fun N p M hn hp h => ?_⟩
  obtain ⟨ht, hc, hy⟩ := H N p M hn hp h
  refine ⟨ht, hc, fun y hprob => ?_⟩
  obtain ⟨d, he, hl, hs, hr, hctl, V, hi, hV⟩ := hy y hprob
  obtain ⟨U₀, hU₀, hM⟩ := h
  refine ⟨d, he, hl, hs, hr, hctl, (hV U₀ hU₀ hM).choose_spec.elem, V, hi, fun U hU hMU => ?_⟩
  obtain ⟨hd, hb⟩ := hV U hU hMU
  exact ⟨hd, hb.expandTof⟩

end CompileV3.Bridge

namespace Paper

namespace InputRounding

open CompileV3 BitWhile

/-- **`O(log N + p)` bits per matrix element suffice, for the `T` count.** The statement of
`rounded_input_suffices` with Eqs. (5)–(7) for the circuit in which every Toffoli instruction is
replaced by its exact Clifford+`T` circuit. -/
theorem rounded_input_cliffordT :
    ∃ (a : RandomProg) (e : DetProg) (k : ℕ) (C : ℝ), 0 < C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      let p := ⌈Real.logb 2 (1 / ε)⌉₊
      let εin := (1 / 2 : ℝ) ^ (p + 6)
      let Close := fun M : DyadicMat N => ∀ i j,
        |(M.toMat i j).re - (U i j).re| ≤ εin / (2 * N) ∧
          |(M.toMat i j).im - (U i j).im| ≤ εin / (2 * N)
      (1 / 2 : ℝ) ^ p ≤ ε ∧
      (Close (roundedInput p U) ∧ (roundedInput p U).maxBitLen ≤ 6 * (Nat.clog 2 N + p)) ∧
      ∀ M : DyadicMat N, Close M →
        (‖M.toMat - U‖ ≤ fnorm (M.toMat - U) ∧ fnorm (M.toMat - U) ≤ εin / Real.sqrt 2 ∧
          εin / Real.sqrt 2 < εin ∧ M.Near p U) ∧
        (∀ K : ℕ, M.maxBitLen ≤ K * (Nat.clog 2 N + p) →
          termProb a (compileInputVal N p M) = 1 ∧
          expectedCost a (compileInputVal N p M) ≤
            ((((K + 1) * (N + p + 2)) ^ k : ℕ) : ENNReal)) ∧
        ∀ y : Val, 0 < haltProb a (compileInputVal N p M) y →
          ∃ d : CompilerOutput N,
            y = outputVal d ∧
            (∀ fr : FullRecord d.desc,
              Runs e (fullReqVal y fr) (gateListsVal fr.allActions) (polyBd k (N + p))) ∧
            d.desc.circ.Elem ∧
            ∃ (V : Op (Fin d.n ⊕ Fin d.A_sz))
              (hi : Implements d.desc.circ (cleanEmb (Fin d.n ⊕ Fin d.A_sz) (Fin d.T_sz)) V)
              (hd : DiamondLE (V * dataEmb N d.n (Fin d.A_sz))
                (dataEmb N d.n (Fin d.A_sz) * U) ((1 / 2 : ℝ) ^ p)),
              SimBoundsCT C p (GradedWitness.expandTof
                ⟨d.n, Fin d.A_sz, Fin d.T_sz, d.desc.circ, V, d.dim_le, hi, hd⟩) := by
  obtain ⟨a, e, k, C, hC, H⟩ := rounded_input_suffices
  refine ⟨a, e, k, 15 * C, by positivity, fun N hN ε hε hε2 U hU => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H N hN ε hε hε2 U hU
  refine ⟨h1, h2, fun M hM => ?_⟩
  obtain ⟨h4, h5, h6⟩ := h3 M hM
  refine ⟨h4, h5, fun y hy => ?_⟩
  obtain ⟨d, hd, he, V, hi, hdi, hb⟩ := h6 y hy
  exact ⟨d, hd, he, hb.elem, V, hi, hdi, hb.expandTof⟩

end InputRounding

namespace HighPrecisionMachine

open CompileV3 BitWhile

/-- **Proposition E.1 on the bit machine, for the `T` count.** The statement of
`propositionE1_execution` with Eqs. (E15)–(E17) for the circuit in which every Toffoli instruction
is replaced by its exact Clifford+`T` circuit. -/
theorem propositionE1_execution_cliffordT :
    ∃ (a : RandomProg) (e store step : DetProg) (k : ℕ) (C : ℝ), 0 < C ∧
      ∀ (N p : ℕ) (M : DyadicMat N), 2 ≤ N → 1 ≤ p →
        (∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U₀) →
        let inp := compileInputVal N p M
        termProb a inp = 1 ∧
        expectedCost a inp ≤ (polyBd k (N + p + M.maxBitLen) : ENNReal) ∧
        ∀ y : Val, 0 < haltProb a inp y →
          ∃ d : CompilerOutput N,
            y = outputVal d ∧
            y.bitLen ≤ polyBd k (N + p) ∧
            d.desc.numSites ≤ polyBd k (N + p) ∧
            (∀ fr : FullRecord d.desc,
              Runs e (fullReqVal y fr) (gateListsVal fr.allActions) (polyBd k (N + p))) ∧
            Bridge.Controls store step d (polyBd k (N + p)) ∧
            d.desc.circ.Elem ∧
            ∃ (V : Op (Fin d.n ⊕ Fin d.A_sz))
              (hi : Implements d.desc.circ (cleanEmb (Fin d.n ⊕ Fin d.A_sz) (Fin d.T_sz)) V),
              ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
                ∃ hd : DiamondLE (V * dataEmb N d.n (Fin d.A_sz))
                    (dataEmb N d.n (Fin d.A_sz) * U) ((1 / 2 : ℝ) ^ p),
                  let w : GradedWitness N U ((1 / 2 : ℝ) ^ p) := GradedWitness.expandTof
                    ⟨d.n, Fin d.A_sz, Fin d.T_sz, d.desc.circ, V, d.dim_le, hi, hd⟩
                  w.circ.ElemCT ∧
                  (w.tcount : ℝ) ≤ C * (N * Real.sqrt p + p) ∧
                  (w.width : ℝ) ≤
                    C * (min (N * Real.sqrt p) ((N : ℝ) ^ 2) + Real.logb 2 (2 + p)) ∧
                  (w.gateCount : ℝ) ≤
                    C * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N) + p) := by
  obtain ⟨a, e, store, step, k, C, hC, H⟩ := propositionE1_execution
  refine ⟨a, e, store, step, k, 15 * C, by positivity, fun N p M hn hp h => ?_⟩
  obtain ⟨ht, hc, hy⟩ := H N p M hn hp h
  refine ⟨ht, hc, fun y hprob => ?_⟩
  obtain ⟨d, he, hl, hs, hr, hctl, V, hi, hV⟩ := hy y hprob
  obtain ⟨U₀, hU₀, hM⟩ := h
  refine ⟨d, he, hl, hs, hr, hctl, (hV U₀ hU₀ hM).choose_spec.1, V, hi, fun U hU hMU => ?_⟩
  obtain ⟨hd, h1, h2, h3, h4⟩ := hV U hU hMU
  obtain ⟨k1, k2, k3⟩ := GradedWitness.expandTof_bounds h1 h2 h3 h4
  exact ⟨hd, GradedWitness.elemCT_expandTof h1, by linarith, by linarith, by linarith⟩

end HighPrecisionMachine

end Paper

end Graded
