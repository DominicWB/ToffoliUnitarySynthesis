import GradedSynthesis.Semantics.PhaseFeed
import GradedSynthesis.Exec.Cnt

/-!
# Compact descriptions of adaptive circuits and their controller (Theorem 2.2)

A circuit `Circ ι` is a decision tree: it branches at every measurement, so writing it out lists
every measurement record. The circuits of this construction measure only to consume phase states
(`Circ.feedWith`, Eq. (160)): the register is XOR-ed with the data, measured and reset, and a
correction computed from the observed bits is applied. They are described compactly by
straight-line programs (`Prg ρ ι`):

* `gates l`: a finite list of gates;
* `feed r o x`: the consumption of a phase state held on the register `r` for the data register
  `o`, with the correction rule `x`: a finite datum from which the controller computes the
  correction gates of an outcome `s`;
* `seq a b`: `a`, then `b`;
* `rep n a`: `n` repetitions of `a`.

The correction rules are interpreted by a `RuleSem`: the number of measured bits, the correction
gates of every outcome (the mathematical semantics) and a counted computation of them
(`Exec.Cnt`) with a cost bound in terms of the size of the rule.

* `Prg.circ S d`: **the expansion** of a description into one circuit (`Circ.feedWith` for every
  consumption). Only this expansion lists all records.
* `Prg.exec S d ω`: **the controller**: given the outcomes `ω` of the measurements in the order in
  which it performs them, it emits the operations (gates and measurements with their outcomes)
  one after the other; at a consumption it emits the XOR and, for each measured bit, the
  measurement followed by `X` if the outcome is one, and then the correction gates computed by
  the counted rule from the bits just observed. It reads only the outcomes it has produced so
  far: nothing else of the history, and no other record.
* `Circ.run c ω`: the operations along the record of `c` with outcomes `ω`.
* **`Prg.exec_val`**: the controller emits exactly the operations of the expanded circuit along
  every record: `(exec S d ω).val = (circ S d).run ω`.
* `Prg.exec_cost_le` bounds execution by `Prg.work S wc d`. Gate lists, feed XOR gates
  and register actions use the rate `wc`. The rule pays for computing corrections.
  The subsequent `emit 0` adds no per-gate charge for that list.
* `Circ.run_append_unread`: outcomes after the last measurement of a record are never read.
-/

namespace Graded

namespace Gen

open Exec

variable {ι : Type*} [DecidableEq ι]

/-! ### Operations along a record -/

/-- **An operation emitted along a record**: a gate, or a computational-basis measurement of a
wire with its outcome. -/
inductive Act (ι : Type*) where
  | gate (g : Gate ι)
  | meas (w : ι) (b : Bool)
  deriving DecidableEq

end Gen

namespace Circ

open Gen

variable {ι : Type*} [DecidableEq ι]

/-- **The operations along the record with outcomes `ω`** (in the order of the measurements),
and the outcomes not read. An outcome missing from `ω` counts as `false`. -/
def run : Circ ι → List Bool → List (Act ι) × List Bool
  | stop, ω => ([], ω)
  | gate g c, ω => (Act.gate g :: (run c ω).1, (run c ω).2)
  | meas i c₀ _, [] => (Act.meas i false :: (run c₀ []).1, (run c₀ []).2)
  | meas i c₀ _, false :: ω => (Act.meas i false :: (run c₀ ω).1, (run c₀ ω).2)
  | meas i _ c₁, true :: ω => (Act.meas i true :: (run c₁ ω).1, (run c₁ ω).2)

lemma run_meas (i : ι) (c₀ c₁ : Circ ι) (ω : List Bool) :
    run (meas i c₀ c₁) ω = (Act.meas i (ω.headD false) ::
      (run (if ω.headD false then c₁ else c₀) ω.tail).1,
      (run (if ω.headD false then c₁ else c₀) ω.tail).2) := by
  match ω with
  | [] => rfl
  | false :: ω => rfl
  | true :: ω => rfl

lemma run_seq (c d : Circ ι) (ω : List Bool) :
    run (seq c d) ω = ((run c ω).1 ++ (run d (run c ω).2).1, (run d (run c ω).2).2) := by
  induction c generalizing ω with
  | stop => rfl
  | gate g c ih => simp only [seq, run, ih, List.cons_append]
  | meas i c₀ c₁ ih₀ ih₁ =>
    rw [seq, run_meas, run_meas]
    cases ω.headD false
    · simp [ih₀]
    · simp [ih₁]

lemma run_ofList (l : List (Gate ι)) (ω : List Bool) :
    run (ofList l) ω = (l.map Act.gate, ω) := by
  induction l with
  | nil => rfl
  | cons g l ih => simp [ofList, run, ih]

/-- The number of outcomes read along the record `ω`. -/
def nRead : Circ ι → List Bool → ℕ
  | stop, _ => 0
  | gate _ c, ω => nRead c ω
  | meas _ c₀ _, [] => nRead c₀ [] + 1
  | meas _ c₀ _, false :: ω => nRead c₀ ω + 1
  | meas _ _ c₁, true :: ω => nRead c₁ ω + 1

/-- **Outcomes after the last measurement of a record are never read**: appending outcomes to a
record that already determines a complete path changes neither the operations nor the outcomes
read. -/
theorem run_append_unread (c : Circ ι) (ω ω' : List Bool) (h : nRead c ω ≤ ω.length) :
    run c (ω ++ ω') = ((run c ω).1, (run c ω).2 ++ ω') := by
  induction c generalizing ω with
  | stop => rfl
  | gate g c ih =>
    simp only [run]
    rw [ih ω h]
  | meas i c₀ c₁ ih₀ ih₁ =>
    match ω with
    | [] => simp [nRead] at h
    | false :: ω =>
      simp only [nRead, List.length_cons] at h
      simp only [List.cons_append, run]
      rw [ih₀ ω (by omega)]
    | true :: ω =>
      simp only [nRead, List.length_cons] at h
      simp only [List.cons_append, run]
      rw [ih₁ ω (by omega)]

/-- The operations of measuring and resetting a register, as emitted by the controller: for each
wire, the measurement with its outcome, then `X` if the outcome is one; the continuation then
runs with the observed bits. -/
def regOps {m : ℕ} (r : Fin m → ι) (ω : List Bool) : List (Act ι) :=
  (List.finRange m).flatMap fun i =>
    Act.meas (r i) (ω.getD i false) :: if ω.getD i false then [Act.gate (Gate.x (r i))] else []

/-- The bits observed on a register of `m` wires. -/
def regBits (m : ℕ) (ω : List Bool) : Bits (Fin m) := fun i => ω.getD i false

lemma run_measRegReset : ∀ (m : ℕ) (r : Fin m → ι) (k : Bits (Fin m) → Circ ι) (ω : List Bool),
    run (measRegReset m r k) ω =
      (regOps r ω ++ (run (k (regBits m ω)) (ω.drop m)).1, (run (k (regBits m ω)) (ω.drop m)).2)
  | 0, r, k, ω => by
    simp only [measRegReset, regOps, List.finRange_zero, List.flatMap_nil, List.nil_append,
      List.drop_zero]
    congr 2 <;> (congr 1; funext i; exact i.elim0)
  | m + 1, r, k, ω => by
    have hb : regBits (m + 1) ω = Fin.cons (ω.headD false) (regBits m ω.tail) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · cases ω <;> rfl
      · cases ω <;> simp [regBits, List.getD]
    have hops : regOps r ω = Act.meas (r 0) (ω.headD false) ::
        ((if ω.headD false then [Act.gate (Gate.x (r 0))] else []) ++
          regOps (fun i => r i.succ) ω.tail) := by
      simp only [regOps, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      cases ω with
      | nil => simp [List.getD]
      | cons b ω =>
        cases b <;> simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, List.headD_cons, List.tail_cons, Fin.val_succ, Fin.val_zero,
          Bool.false_eq_true, if_false, if_true, List.nil_append, List.cons_append] <;>
          congr 1
    rw [hb, hops, measRegReset, run_meas]
    cases hω : ω.headD false
    · simp only [if_false, Bool.false_eq_true]
      rw [run_measRegReset m (fun i => r i.succ) (fun o => k (Fin.cons false o)) ω.tail]
      cases ω <;> simp_all <;> rfl
    · simp only [if_true]
      rw [run, run_measRegReset m (fun i => r i.succ) (fun o => k (Fin.cons true o)) ω.tail]
      cases ω <;> simp_all <;> rfl

end Circ

namespace Gen

open Exec Circ

variable {ι : Type*} [DecidableEq ι] {ρ : Type*}

/-! ### Correction rules -/

/-- **The semantics of correction rules** of type `ρ`: the number of measured bits, the correction
gates of every outcome, their counted computation and its cost bound in terms of the size of the
rule. -/
structure RuleSem (ρ : Type*) (ι : Type*) where
  /-- The number of measured bits. -/
  m : ρ → ℕ
  /-- The correction gates of an outcome. -/
  corr : (x : ρ) → Bits (Fin (m x)) → List (Gate ι)
  /-- The counted computation of the correction gates. -/
  corrC : (x : ρ) → Bits (Fin (m x)) → Cnt (List (Gate ι))
  corrC_val : ∀ x s, (corrC x s).val = corr x s
  /-- The size of a rule (number of symbols of its data). -/
  size : ρ → ℕ
  /-- The cost bound of computing a correction from a rule of a given size. -/
  bound : ℕ → ℕ
  corrC_cost : ∀ x s, (corrC x s).cost ≤ bound (size x)

/-! ### Descriptions -/

/-- **A description of an adaptive circuit**: gate blocks, consumptions of phase states with
correction rules, sequencing and repetition. -/
inductive Prg (ρ : Type*) (ι : Type*) where
  | gates (l : List (Gate ι))
  | feed (r o : List ι) (x : ρ)
  | seq (a b : Prg ρ ι)
  | rep (n : ℕ) (a : Prg ρ ι)

/-- `n` repetitions of a circuit. -/
def loopC (c : Circ ι) : ℕ → Circ ι
  | 0 => Circ.stop
  | n + 1 => c.seq (loopC c n)

namespace Prg

variable (S : RuleSem ρ ι)

/-- The register of a consumption, as wires indexed by `Fin m`. -/
def reg (l : List ι) {m : ℕ} (h : l.length = m) : Fin m → ι := fun i => l.get (i.cast h.symm)

/-- **The expansion of a description**: one circuit. A consumption whose registers do not have
the length of its rule is the empty circuit. -/
noncomputable def circ : Prg ρ ι → Circ ι
  | gates l => Circ.ofList l
  | feed r o x =>
    if h : r.length = S.m x ∧ o.length = S.m x then
      Circ.feedWith (reg r h.1) (reg o h.2) (S.corr x)
    else Circ.stop
  | seq a b => (circ a).seq (circ b)
  | rep n a => loopC (circ a) n

/-- **The size of a description**: one symbol per gate, per register wire and per symbol of a
rule, one per node, and the bit length of every repetition count. -/
def size : Prg ρ ι → ℕ
  | gates l => l.length + 1
  | feed r o x => r.length + o.length + S.size x + 1
  | seq a b => size a + size b + 1
  | rep n a => size a + Nat.size n + 1

/-- Wire renaming. -/
def map {κ : Type*} (f : ι → κ) (g : ρ → ρ) : Prg ρ ι → Prg ρ κ
  | gates l => gates (l.map (Gate.map f))
  | feed r o x => feed (r.map f) (o.map f) (g x)
  | seq a b => seq (map f g a) (map f g b)
  | rep n a => rep n (map f g a)

/-- The work bound weights ordinary gates and feed XOR and register actions by `wc`.
Each feed adds the rule bound. Repetitions include the work of each iteration. -/
def work (wc : ℕ) : Prg ρ ι → ℕ
  | gates l => wc * l.length + 1
  | feed r _ x => wc * (3 * r.length) + S.bound (S.size x) + 1
  | seq a b => work wc a + work wc b + 1
  | rep n a => n * (work wc a + 1) + 1

/-! ### The controller -/

/-- One counted emission step: `wc` bit operations. -/
def emit (wc : ℕ) (o : List (Act ι)) : Cnt (List (Act ι)) := ⟨o, wc * o.length⟩

/-- `n` repetitions of a counted run on the outcomes. -/
def repC (f : List Bool → Cnt (List (Act ι) × List Bool)) :
    ℕ → List Bool → Cnt (List (Act ι) × List Bool)
  | 0, ω => do tick 1; pure ([], ω)
  | n + 1, ω => do
    let p ← f ω
    let q ← repC f n p.2
    tick 1
    pure (p.1 ++ q.1, q.2)

/-- Emit the record operations and return the unread suffix. Gate lists and the XOR
and register operations of a feed use `wc`. The counted rule computes the corrections,
then `emit 0` dispatches them with no additional per-gate charge. -/
def exec (wc : ℕ) : Prg ρ ι → List Bool → Cnt (List (Act ι) × List Bool)
  | gates l, ω => do
    let o ← emit wc (l.map Act.gate)
    tick 1
    pure (o, ω)
  | feed r o x, ω =>
    if h : r.length = S.m x ∧ o.length = S.m x then do
      let o₁ ← emit wc ((Circ.cxReg (reg o h.2) (reg r h.1)).map Act.gate)
      let o₂ ← emit wc (Circ.regOps (reg r h.1) ω)
      let cg ← S.corrC x (Circ.regBits (S.m x) ω)
      let o₃ ← emit 0 (cg.map Act.gate)
      tick 1
      pure (o₁ ++ o₂ ++ o₃, ω.drop (S.m x))
    else do
      tick 1
      pure ([], ω)
  | seq a b, ω => do
    let p ← exec wc a ω
    let q ← exec wc b p.2
    tick 1
    pure (p.1 ++ q.1, q.2)
  | rep n a, ω => repC (exec wc a) n ω

lemma run_loopC (c : Circ ι) (n : ℕ) (ω : List Bool) :
    (loopC c (n + 1)).run ω =
      ((c.run ω).1 ++ ((loopC c n).run (c.run ω).2).1, ((loopC c n).run (c.run ω).2).2) := by
  rw [loopC, run_seq]

/-- **The controller emits exactly the operations of the expansion along every record.** -/
theorem exec_val (wc : ℕ) : ∀ (d : Prg ρ ι) (ω : List Bool),
    (exec S wc d ω).val = (circ S d).run ω
  | gates l, ω => by simp [exec, circ, emit, run_ofList]
  | feed r o x, ω => by
    by_cases h : r.length = S.m x ∧ o.length = S.m x
    · simp only [exec, circ, dif_pos h, Circ.feedWith, run_seq, run_ofList, run_measRegReset,
        val_bind, emit, S.corrC_val, val_pure, tick, List.append_assoc]
    · simp [exec, circ, dif_neg h]; rfl
  | seq a b, ω => by
    simp only [exec, circ, val_bind, val_pure, run_seq, exec_val wc a, exec_val wc b, tick]
  | rep n a, ω => by
    simp only [exec, circ]
    induction n generalizing ω with
    | zero => rfl
    | succ n ih =>
      simp only [repC, val_bind, val_pure, run_loopC, exec_val wc a, ih, tick]

omit [DecidableEq ι] in
lemma length_regOps {m : ℕ} (r : Fin m → ι) (ω : List Bool) :
    (Circ.regOps r ω).length ≤ 2 * m := by
  unfold Circ.regOps
  rw [List.length_flatMap]
  calc ((List.finRange m).map fun i => (Act.meas (r i) (ω.getD i false) ::
        if ω.getD i false then [Act.gate (Gate.x (r i))] else []).length).sum
      ≤ ((List.finRange m).map fun _ => 2).sum := by
        refine List.sum_le_sum fun i _ => ?_
        split_ifs <;> simp
    _ = 2 * m := by simp [Nat.mul_comm]

/-- **The cost of the controller along every record** is at most its work. -/
theorem exec_cost_le (wc : ℕ) : ∀ (d : Prg ρ ι) (ω : List Bool),
    (exec S wc d ω).cost ≤ work S wc d
  | gates l, ω => by simp [exec, work, emit]
  | feed r o x, ω => by
    by_cases h : r.length = S.m x ∧ o.length = S.m x
    · simp only [exec, dif_pos h, cost_bind, emit, Exec.cost_mk, cost_tick, cost_pure, work,
        List.length_map, zero_mul, Nat.add_zero]
      have h1 : (Circ.cxReg (reg o h.2) (reg r h.1)).length = S.m x := by
        simp [Circ.cxReg]
      have h2 := Nat.mul_le_mul_left wc (length_regOps (reg r h.1) ω)
      have h3 := S.corrC_cost x (Circ.regBits (S.m x) ω)
      have hr : r.length = S.m x := h.1
      rw [h1]
      have e : wc * (3 * r.length) = wc * S.m x + wc * (2 * S.m x) := by rw [hr]; ring
      omega
    · simp [exec, dif_neg h, work]
  | seq a b, ω => by
    simp only [exec, cost_bind, cost_tick, cost_pure, work]
    have := exec_cost_le wc a ω
    have := exec_cost_le wc b (exec S wc a ω).val.2
    omega
  | rep n a, ω => by
    simp only [exec, work]
    induction n generalizing ω with
    | zero => simp [repC]
    | succ n ih =>
      simp only [repC, cost_bind, cost_tick, cost_pure]
      have h1 := exec_cost_le wc a ω
      have h2 := ih (exec S wc a ω).val.2
      nlinarith

/-- The expansion of a renamed description is the renamed expansion, for an injective renaming
that leaves the rules' semantics unchanged. -/
lemma loopC_map {κ : Type*} (f : ι → κ) (c : Circ ι) :
    ∀ n, (loopC c n).map f = loopC (c.map f) n
  | 0 => rfl
  | n + 1 => by rw [loopC, Circ.map_seq, loopC_map f c n]; rfl

end Prg

end Gen

end Graded
