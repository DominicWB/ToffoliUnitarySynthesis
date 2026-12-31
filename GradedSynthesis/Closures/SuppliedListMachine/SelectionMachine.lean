import GradedSynthesis.Closures.OnlineBridge.Causal
import GradedSynthesis.Closures.SuppliedListMachine.Emitter

/-!
# Compiling a given list of programs on a finite bit machine

Proposition 8.2(ii) and the last two sentences of Proposition 3.1(iii) state that for any list of
`m` programs we can calculate their exact clean blocks and construct the selection circuit
deterministically in time polynomial in `d` and `m`, and that the classical computation during
execution also takes polynomial time for every measurement record. We prove this for one
deterministic program and one deterministic evaluator on the bit machine of Theorem 2.2.

* `Compiles`: what the program and the evaluator guarantee for a list of programs;
* `selection_machine`: for any number `k` of control qubits, with time polynomial in
  `d + m + 2 ^ k` and a factor `2 ^ k` in the size of the circuit;
* `selection_machine_constant_control`: for a control register of constant size, as in the paper,
  with time polynomial in `d + m` and the bounds of Eqs. (42) and (43).
-/

open Matrix

open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 4096

namespace Graded.Paper.SuppliedListMachine

open Precision Precision.Bin CompileV3 BitWhile HighPrecisionMachine Algo.X

/-- **The registers on which the selection of Eq. (40) acts**: `k` control qubits, `⌈log m⌉` qubits
for the index of the program, `q` data qubits and the persistent work of the common layout. -/
abbrev Registers (q m k : ℕ) : Type :=
  Fin k ⊕ (Fin (Nat.clog 2 m) ⊕ (Fin q ⊕ Fin (Round.concWork q)))

/-- **The input**: the numbers `q`, `m` and `k`, the descriptions of the programs, and the table
with the mode of each program for each setting of the control register. -/
noncomputable def listInput {q m k : ℕ} (xs : Fin m → Program q)
    (μ : Fin m → Bits (Fin k) → Bits (Fin 2)) : Val :=
  .arr [valOfNat q, valOfNat m, valOfNat k, valOfFinVec (valOfFDesc (Depth.kk q + 1)) xs,
    valOfFinVec Supplied.rowV μ]

/-- A circuit description with its wires numbered by `num`, as the compiler writes it. -/
def numbered {ι : Type} {W : ℕ} (num : ι → Fin W) (D : CircuitDesc ι) : CompilerOutput 1 :=
  ⟨W, 0, 0, Nat.one_le_two_pow, D.map fun w => .inl (.inl (num w))⟩

/-- **The output**: the matrices `B`, the number `c` of the first control qubit, and the description
`D` of a circuit whose wires are numbered by `num`. -/
noncomputable def listOutput {q m : ℕ} {ι : Type} {W : ℕ} (B : Fin m → DyadicMat (2 ^ q)) (c : ℕ)
    (num : ι → Fin W) (D : CircuitDesc ι) : Val :=
  valOfPair (valOfFinVec valOfDyadicMat B) (valOfPair (valOfNat c) (outputVal (numbered num D)))

/-- **The numbers of the wires.** Wires `0` and `1` are temporary. The qubits for the index of the
program, the data qubits and the persistent work qubits follow in this order from wire `2`, and the
control qubits are the wires from `c`, after all of these. All other wires are temporary. -/
structure Numbering {q m k T : ℕ} (c : ℕ)
    (num : Registers q m k ⊕ Fin T → Fin (Fintype.card (Registers q m k ⊕ Fin T))) : Prop where
  /-- Different wires have different numbers, and every number is used. -/
  bijective : Function.Bijective num
  /-- The control qubits. -/
  control : ∀ j, (num (.inl (.inl j))).val = c + j
  /-- The qubits for the index of the program. -/
  index : ∀ j, (num (.inl (.inr (.inl j)))).val = 2 + j
  /-- The data qubits. -/
  data : ∀ j, (num (.inl (.inr (.inr (.inl j))))).val = 2 + Nat.clog 2 m + j
  /-- The persistent work qubits. -/
  work : ∀ j, (num (.inl (.inr (.inr (.inr j))))).val = 2 + Nat.clog 2 m + q + j
  /-- The control qubits come after the persistent work qubits, so wires `0` and `1` are not among
  the registers. -/
  after_work : 2 + Nat.clog 2 m + q + Round.concWork q ≤ c

/-- **The guarantees for a given list of programs.** The program `a` compiles the list `xs` with the
modes `μ`, and the evaluator `e` computes the corrections during execution. The circuit has `T`
temporary qubits, `num` gives the numbers of its wires, `c` is the number of the first control
qubit, `R` bounds the running times and `C` is the constant in Eqs. (42) and (43). -/
structure Compiles (a e : DetProg) {q m k T : ℕ} (c : ℕ)
    (num : Registers q m k ⊕ Fin T → Fin (Fintype.card (Registers q m k ⊕ Fin T)))
    (R : ℕ) (C : ℝ) (xs : Fin m → Program q) (μ : Fin m → Bits (Fin k) → Bits (Fin 2))
    (B : Fin m → DyadicMat (2 ^ q)) (D : CircuitDesc (Registers q m k ⊕ Fin T)) : Prop where
  /-- From this input the program writes the matrices `B`, the number `c` and the description `D`
  within `R` bit operations. -/
  run : Runs a (listInput xs μ) (listOutput B c num D) R
  /-- The input has at most `R` bits. -/
  input_length : (listInput xs μ).bitLen ≤ R
  /-- The output has at most `R` bits. -/
  output_length : (listOutput B c num D).bitLen ≤ R
  /-- The matrices `B` are the exact clean blocks of the programs. -/
  blocks : ∀ j, (B j).toOpFin q = progBlock (finUnitC (xs j))
  /-- The circuit consists of elementary gates. -/
  elementary : D.circ.Elem
  /-- The circuit implements the selection of Eq. (40) for arbitrary inputs and every measurement
  record, with all temporary qubits returned to `|0⟩`. -/
  selects : Implements D.circ (cleanEmb (Registers q m k) (Fin T))
    (binSel (fun j => finUnitC (xs j)) μ)
  /-- Eq. (42) for the number of Toffoli gates. -/
  toffoli : (D.circ.tofCount : ℝ) ≤ C * (2 ^ q * Real.sqrt m)
  /-- Eq. (42) for the number of qubits. -/
  qubits : (Fintype.card (Registers q m k ⊕ Fin T) : ℝ) ≤ C * (2 ^ q * Real.sqrt m)
  /-- Eq. (43) for the number of elementary operations, even together with the number of qubits. -/
  operations : (D.circ.opCount : ℝ) + Fintype.card (Registers q m k ⊕ Fin T) ≤
    C * (((2 : ℝ) ^ q) ^ 2 * m / Real.logb 2 (2 + 2 ^ q * m))
  /-- The description that the program writes is one of the same circuit. -/
  circuit : (numbered num D).desc.circ = D.circ.map fun w => .inl (.inl (num w))
  /-- There are at most `R` places in the circuit where the gates depend on earlier measurement
  outcomes. The evaluator is called once for each of them. -/
  sites : (numbered num D).desc.numSites ≤ R
  /-- For every measurement record the evaluator computes all corrections within `R` bit
  operations. -/
  evaluate : ∀ fr : FullRecord (numbered num D).desc,
    Runs e (fullReqVal (outputVal (numbered num D)) fr) (gateListsVal fr.allActions) R
  /-- When the outcomes arrive one at a time, the evaluator computes the corrections for each
  operation from the outcomes seen so far, within `R ^ 2` bit operations in total. -/
  online : ∀ fr : FullRecord (numbered num D).desc,
    (∀ i : Fin (numbered num D).desc.numSites,
      let p := Bridge.padded fr (i.val + 1)
      Runs e (fullReqVal (outputVal (numbered num D)) p) (gateListsVal p.allActions) R ∧
        p.allActions.take (i.val + 1) = fr.allActions.take (i.val + 1)) ∧
    (∑ _i : Fin (numbered num D).desc.numSites, R) ≤ R ^ 2

/-- The guarantees hold for larger bounds. -/
lemma Compiles.mono {a e : DetProg} {q m k T c : ℕ}
    {num : Registers q m k ⊕ Fin T → Fin (Fintype.card (Registers q m k ⊕ Fin T))}
    {R R' : ℕ} {C C' : ℝ} {xs : Fin m → Program q} {μ : Fin m → Bits (Fin k) → Bits (Fin 2)}
    {B : Fin m → DyadicMat (2 ^ q)} {D : CircuitDesc (Registers q m k ⊕ Fin T)}
    (h : Compiles a e c num R C xs μ B D) (hR : R ≤ R') (hC : C ≤ C') :
    Compiles a e c num R' C' xs μ B D where
  run := h.run.mono hR
  input_length := h.input_length.trans hR
  output_length := h.output_length.trans hR
  blocks := h.blocks
  elementary := h.elementary
  selects := h.selects
  toffoli := h.toffoli.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  qubits := h.qubits.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  operations := h.operations.trans (mul_le_mul_of_nonneg_right hC (by
    have : 0 ≤ Real.logb 2 (2 + 2 ^ q * (m : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by
        have : (0 : ℝ) ≤ 2 ^ q * m := by positivity
        linarith)
    positivity))
  circuit := h.circuit
  sites := h.sites.trans hR
  evaluate := fun fr => (h.evaluate fr).mono hR
  online := Bridge.replay (h.sites.trans hR) fun fr => (h.evaluate fr).mono hR

section Layout

variable (CS : CompiledSelect) (q m k : ℕ)

/-- The temporary qubits of the selection circuit. -/
abbrev Temps : Type :=
  Fin 2 ⊕ (LkT (rL (labels m)) (cL (labels m)) k ⊕ Fin (tmpB CS q (labels m)))

/-- The wires of the selection circuit, with the temporary qubits in one register. -/
noncomputable def oneTemp :
    Wires CS q m k ≃ Registers q m k ⊕ Fin (Fintype.card (Temps CS q m k)) :=
  Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin (Temps CS q m k))

/-- The numbers of the wires in the output of the compiler. -/
noncomputable def outNum (w : Registers q m k ⊕ Fin (Fintype.card (Temps CS q m k))) :
    Fin (Fintype.card (Registers q m k ⊕ Fin (Fintype.card (Temps CS q m k)))) :=
  ⟨wireNum q (labels m) k (tmpB CS q (labels m)) ((oneTemp CS q m k).symm w),
    (wireNum_lt _).trans_eq (Fintype.card_congr (oneTemp CS q m k))⟩

lemma outNum_bijective : Function.Bijective (outNum CS q m k) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨fun u v h => (oneTemp CS q m k).symm.injective
    (wireNum_injective (Fin.ext_iff.1 h)), by rw [Fintype.card_fin]⟩

/-- The number of the first control qubit in the output of the compiler. -/
noncomputable def outCtl : ℕ := ctlNum q (labels m) (tmpB CS q (labels m))

lemma outNum_numbering : Numbering (outCtl CS q m) (outNum CS q m k) :=
  ⟨outNum_bijective CS q m k, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    Nat.le_add_right _ _⟩

end Layout

section Program

variable (CS : CompiledSelect)

/-- The description that our program writes. -/
noncomputable def listDesc (x : Supplied) :
    CircuitDesc (Registers x.q x.m x.k ⊕ Fin (Fintype.card (Temps CS x.q x.m x.k))) :=
  (selDesc CS x.hq x.hm x.xs x.μ).map (oneTemp CS x.q x.m x.k)

/-- The circuit that our program writes, as an output of the compiler. -/
noncomputable abbrev listOut (x : Supplied) : CompilerOutput 1 :=
  numbered (outNum CS x.q x.m x.k) (listDesc CS x)

lemma outputVal_listOut (x : Supplied) : outputVal (listOut CS x) =
    .arr [valOfNat (Fintype.card (Wires CS x.q x.m x.k)), valOfNat 0, valOfNat 0,
      descValOf (num CS x) (selDesc CS x.hq x.hm x.xs x.μ)] := by
  have h1 := Fintype.card_congr (oneTemp CS x.q x.m x.k)
  have h2 : descVal (listOut CS x).desc =
      descValOf (num CS x) (selDesc CS x.hq x.hm x.xs x.μ) := by
    change descValOf _ (((selDesc CS x.hq x.hm x.xs x.μ).map _).map _) = _
    rw [descValOf_map, descValOf_map]
    congr 1
    funext w
    simp [outNum, num, wireIdx]
  rw [outputVal, h2, h1]
  rfl

/-- What our program writes. -/
noncomputable abbrev listAnswer (x : Supplied) : Val :=
  listOutput (fun j => cleanBlock (x.xs j)) (outCtl CS x.q x.m) (outNum CS x.q x.m x.k)
    (listDesc CS x)

/-- **The program**: write the exact clean blocks, the number of the first control qubit and the
selection circuit. -/
noncomputable def genList : Gen Supplied.ctx (listAnswer CS) :=
  Gen.pair genBlocks <| Gen.pair (genCtl CS) <|
    Gen.congr (Gen.arr4 (genWidth CS) (Gen.constNat 0) (Gen.constNat 0)
    (genSelDesc CS)) fun x => (outputVal_listOut CS x).symm

/-- The bounds on the running times are polynomial. -/
private lemma times : ∃ κ : ℕ, ∀ x : Supplied,
    polyBd (genList CS).k x.size ≤ polyBd κ x.size ∧
      (listAnswer CS x).bitLen ≤ polyBd κ x.size ∧
      polyBd k_eval (outputVal (listOut CS x)).bitLen ≤ polyBd κ x.size ∧
      x.input.bitLen ≤ polyBd κ x.size := by
  have hS : Small Supplied.ctx Supplied.size := Small.size
  obtain ⟨κ, h⟩ := Small.add (Small.add (Small.add (Small.polyBd hS (genList CS).k)
    (genList CS).small) (Small.polyBd (genList CS).small k_eval)) Supplied.ctx.small
  refine ⟨κ, fun x => ?_⟩
  have h1 : polyBd (genList CS).k x.size +
      (listAnswer CS x).bitLen + polyBd k_eval (listAnswer CS x).bitLen + x.input.bitLen ≤
        polyBd κ x.size := h x
  have h2 : (outputVal (listOut CS x)).bitLen ≤ (listAnswer CS x).bitLen := by
    change _ ≤ (valOfPair _ (valOfPair _ (outputVal (listOut CS x)))).bitLen
    rw [bitLen_valOfPair, bitLen_valOfPair]
    omega
  have h3 := polyBd_mono_right (k := k_eval) h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The program and the evaluator have all the properties in `Compiles`. -/
private theorem list_spec {κ : ℕ} (x : Supplied)
    (h1 : polyBd (genList CS).k x.size ≤ polyBd κ x.size)
    (h2 : (listAnswer CS x).bitLen ≤ polyBd κ x.size)
    (h3 : polyBd k_eval (outputVal (listOut CS x)).bitLen ≤ polyBd κ x.size)
    (h4 : x.input.bitLen ≤ polyBd κ x.size) :
    Compiles (genList CS).prog evalFullRecordProg (outCtl CS x.q x.m) (outNum CS x.q x.m x.k)
      (polyBd κ x.size) (Clist CS * 2 ^ x.k) x.xs x.μ (fun j => cleanBlock (x.xs j))
      (listDesc CS x) := by
  have hinj := (oneTemp CS x.q x.m x.k).injective
  have hc : (listDesc CS x).circ =
      (selDesc CS x.hq x.hm x.xs x.μ).circ.map (oneTemp CS x.q x.m x.k) :=
    CircuitDesc.circ_map hinj _
  have hW := Fintype.card_congr (oneTemp CS x.q x.m x.k)
  obtain ⟨hel, himp⟩ := selDesc_spec CS x.hq x.hm x.xs x.μ
  obtain ⟨c1, c2, c3⟩ := selDesc_counts CS x.hq x.hm x.xs x.μ
  have hsites : (listOut CS x).desc.numSites ≤ polyBd κ x.size := by
    refine ((numSites_le_bitLen_descValOf _ _).trans (bitLen_descVal_le_outputVal _)).trans
      (le_trans ?_ h2)
    change _ ≤ (valOfPair _ (valOfPair _ (outputVal (listOut CS x)))).bitLen
    rw [bitLen_valOfPair, bitLen_valOfPair]
    omega
  have heval (fr : FullRecord (listOut CS x).desc) :
      Runs evalFullRecordProg (fullReqVal (outputVal (listOut CS x)) fr)
        (gateListsVal fr.allActions) (polyBd κ x.size) :=
    (evalFullRecordProg_spec _ fr).mono h3
  have hrun : Runs (genList CS).prog (listInput x.xs x.μ) (listAnswer CS x) (polyBd κ x.size) := by
    obtain ⟨n, hd, ho, -, hn⟩ := (genList CS).spec x (initEnv (listInput x.xs x.μ)) rfl
    exact ⟨n, hd, ho, hn.trans h1⟩
  exact
    { run := hrun
      input_length := h4
      output_length := h2
      blocks := fun j => cleanBlock_toOpFin x.hq (x.valid j)
      elementary := by rw [hc]; exact hel.map hinj
      selects := by rw [hc]; exact implements_renumT _ himp
      toffoli := by rw [hc, Circ.tofCount_map]; exact c1
      qubits := by rw [← hW]; exact c2
      operations := by rw [hc, Circ.opCount_map, ← hW]; exact c3
      circuit := CircuitDesc.circ_map (fun u v h => (outNum_bijective CS _ _ _).1
        (Sum.inl_injective (Sum.inl_injective h))) _
      sites := hsites
      evaluate := heval
      online := Bridge.replay hsites heval }

end Program

/-- **Compilation of a given list of programs with any number of control qubits.** There are one
deterministic program `a`, one deterministic evaluator `e`, an exponent `κ` and a constant `C` with
the following property. For every dimension `d = 2 ^ q` with `q ≥ 4095`, every `m ≥ 1`, every number
`k` of control qubits, every list of `m` programs of the family of Proposition 3.1, with
repetitions allowed, and every table of modes, `a` computes the exact clean blocks and writes the
description of a circuit for the selection of Eq. (40), and `e` computes all corrections for every
measurement record. Both take time polynomial in `d + m + 2 ^ k`. The layout of the circuit, that is
the number `T` of temporary qubits and the numbers `num` of the wires, depends only on `q`, `m` and
`k`, and `Numbering` gives the numbers of all registers. The program also writes the number
`ctl q m` of the first control qubit. The number of Toffoli gates and the number of qubits are at
most `C 2 ^ k d √m`, and the number of elementary operations is at most `C 2 ^ k d ^ 2 m / log (2 + d m)`. -/
theorem selection_machine : ∃ (a e : DetProg) (κ : ℕ) (C : ℝ) (T : ℕ → ℕ → ℕ → ℕ)
    (ctl : ℕ → ℕ → ℕ) (num : ∀ q m k, Registers q m k ⊕ Fin (T q m k) →
      Fin (Fintype.card (Registers q m k ⊕ Fin (T q m k)))),
    0 < C ∧ (∀ q m k, Numbering (ctl q m) (num q m k)) ∧
    ∀ q m k : ℕ, 4095 ≤ q → 1 ≤ m → ∀ xs : Fin m → Program q, (∀ j, WFDesc _ (xs j)) →
      ∀ μ : Fin m → Bits (Fin k) → Bits (Fin 2),
        ∃ (B : Fin m → DyadicMat (2 ^ q)) (D : CircuitDesc (Registers q m k ⊕ Fin (T q m k))),
          Compiles a e (ctl q m) (num q m k) (polyBd κ (2 ^ q + m + 2 ^ k)) (C * 2 ^ k) xs μ B
            D := by
  have CS : CompiledSelect := compiledSelect_proved
  obtain ⟨κ, hκ⟩ := times CS
  refine ⟨(genList CS).prog, evalFullRecordProg, κ, Clist CS,
    fun q m k => Fintype.card (Temps CS q m k), outCtl CS, outNum CS, Clist_pos CS,
    outNum_numbering CS,
    fun q m k hq hm xs hxs μ => ?_⟩
  let x : Supplied := ⟨q, hq, m, hm, k, xs, hxs, μ⟩
  obtain ⟨h1, h2, h3, h4⟩ := hκ x
  exact ⟨_, _, list_spec CS x h1 h2 h3 h4⟩

/-- A polynomial bound with a constant added to the variable. -/
private lemma polyBd_add_le (κ n c : ℕ) : polyBd κ (n + c) ≤ polyBd ((c + 1) * κ) n := by
  unfold polyBd
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ κ
  have h1 : c < 2 ^ c := Nat.lt_two_pow_self
  have h2 : 2 ^ c ≤ (n + 2) ^ c := Nat.pow_le_pow_left (by omega) c
  rw [pow_succ]
  nlinarith

/-- **Proposition 8.2(ii), and the last two sentences of Proposition 3.1(iii), on the bit machine.**
There are one deterministic program `a` and one deterministic evaluator `e` with the following
property for a control register of constant size, that is with at most `K` qubits. For every
dimension `d = 2 ^ q` with `q ≥ 4095`, every `m ≥ 1`, every list of `m` programs of the family of
Proposition 3.1 and every table of modes, `a` computes the exact clean blocks and writes the
description of a circuit for the selection of Eq. (40), and `e` computes all corrections for every
measurement record. Both take time polynomial in `d + m`. The circuit satisfies Eqs. (42) and (43):
it has at most `C d √m` Toffoli gates and qubits, and at most `C d ^ 2 m / log (2 + d m)` elementary
operations. `Numbering` gives the numbers of all its registers, and the program writes the number
`ctl q m` of the first control qubit.

The count here is that of the Toffoli instructions; `selection_execution_cliffordT` gives the bounds
for the `T` count of the paper. -/
theorem selection_machine_constant_control : ∃ (a e : DetProg) (T : ℕ → ℕ → ℕ → ℕ)
    (ctl : ℕ → ℕ → ℕ) (num : ∀ q m k, Registers q m k ⊕ Fin (T q m k) →
      Fin (Fintype.card (Registers q m k ⊕ Fin (T q m k)))),
    (∀ q m k, Numbering (ctl q m) (num q m k)) ∧
    ∀ K : ℕ, ∃ (κ : ℕ) (C : ℝ), 0 < C ∧
      ∀ q m k : ℕ, 4095 ≤ q → 1 ≤ m → k ≤ K → ∀ xs : Fin m → Program q,
        (∀ j, WFDesc _ (xs j)) → ∀ μ : Fin m → Bits (Fin k) → Bits (Fin 2),
          ∃ (B : Fin m → DyadicMat (2 ^ q)) (D : CircuitDesc (Registers q m k ⊕ Fin (T q m k))),
            Compiles a e (ctl q m) (num q m k) (polyBd κ (2 ^ q + m)) C xs μ B D := by
  obtain ⟨a, e, κ, C, T, ctl, num, hC, hnum, h⟩ := selection_machine
  refine ⟨a, e, T, ctl, num, hnum, fun K => ⟨(2 ^ K + 1) * κ, C * 2 ^ K, by positivity,
    fun q m k hq hm hk xs hxs μ => ?_⟩⟩
  obtain ⟨B, D, hD⟩ := h q m k hq hm xs hxs μ
  have hp : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hk
  refine ⟨B, D, hD.mono ((polyBd_mono_right (Nat.add_le_add_left hp _)).trans
    (polyBd_add_le κ _ _)) (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  exact_mod_cast hp

end Graded.Paper.SuppliedListMachine
