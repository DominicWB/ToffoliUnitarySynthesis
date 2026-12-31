import GradedSynthesis.Closures.DynamicModel.LiveClifford

/-!
# Portions of a branch

A branch of a circuit is the list of the operations performed for one sequence of measurement
outcomes. Once the outcomes are fixed, every operation is a linear map on the live qubits
(`BranchOp.mat`): preparations, Clifford gates, Toffoli gates, projections onto a basis state,
resets `|0⟩⟨β|` and discards `⟨β|`. `Portion a b` is any portion of a branch of a circuit
of Clifford and Toffoli gates, with `a` input qubits and `b` output qubits, both in a stated order,
and `Portion.map` is its unnormalised linear map. For `T` and `T†` gates see `CliffordTBranch`.
The circuits are those of the general model `GenModel.PaperCircuitGen24`: any qubit
may be discarded and prepared again, every one-qubit Clifford gate is available, and each branch
names its output qubits.

* `IsBranch L c ops out`: the program `c`, started on the live qubits `L`, has a branch that
  performs the operations `ops` and returns the qubits `out`.
* `exists_branch_of_mem_kraus`: every Kraus operator of a program is the map of a branch.
* `IsBranch.valid`: for a well-formed circuit of Clifford and Toffoli gates the operations are
  legal.
* `IsBranch.tof_le`: there are at most `tofCount` Toffoli gates.
-/

open Matrix

namespace Graded.Paper.Branch

open Lower GenModel DynCircGen

/-- **One operation on a branch**, with the outcome `β` of its measurement, if any. A discarded or
reset qubit is measured first. -/
inductive BranchOp where
  /-- Preparation of a qubit in `|0⟩`. -/
  | prep (w : ℕ)
  /-- A gate. -/
  | gate (g : Gate24 ℕ)
  /-- A measurement in the computational basis. -/
  | meas (w : ℕ) (β : Bool)
  /-- A reset to `|0⟩`. -/
  | reset (w : ℕ) (β : Bool)
  /-- A discard. -/
  | discard (w : ℕ) (β : Bool)

namespace BranchOp

/-- The live qubits after an operation. -/
def next (L : Finset ℕ) : BranchOp → Finset ℕ
  | prep w => insert w L
  | gate _ => L
  | meas _ _ => L
  | reset _ _ => L
  | discard w _ => L.erase w

/-- The operation is legal on the live qubits `L`: a prepared qubit is not live, all other
operations act on live qubits, and a gate is a Clifford gate or a Toffoli gate on three distinct
qubits. -/
def Valid (L : Finset ℕ) : BranchOp → Prop
  | prep w => w ∉ L
  | gate g => (g.Elem ∨ g.cost = 0) ∧ (DynCircGen24.gateLive24 L g).isSome
  | meas w _ => (liveG L w).isSome
  | reset w _ => (liveG L w).isSome
  | discard w _ => w ∈ L

/-- One for a Toffoli gate, zero for every other operation. -/
def tof : BranchOp → ℕ
  | gate g => g.tof
  | _ => 0

/-- The unnormalised linear map of an operation on the live qubits `L`. -/
noncomputable def mat (L : Finset ℕ) :
    (o : BranchOp) → Matrix (Bits (Wr (o.next L))) (Bits (Wr L)) ℂ
  | prep w => bemb (prepBitsG L w)
  | gate g => match DynCircGen24.gateLive24 L g with
    | some g' => g'.op
    | none => 0
  | meas w β => match liveG L w with
    | some u => Circ.proj u β
    | none => 0
  | reset w β => match liveG L w with
    | some u => if β then (Gate.x u).op * Circ.proj u true else Circ.proj u false
    | none => 0
  | discard w β => (bemb (discBitsG L w β))ᴴ

end BranchOp

/-- The live qubits after a list of operations. -/
def after : Finset ℕ → List BranchOp → Finset ℕ
  | L, [] => L
  | L, o :: ops => after (o.next L) ops

/-- Every operation of the list is legal when its turn comes. -/
def ValidOps : Finset ℕ → List BranchOp → Prop
  | _, [] => True
  | L, o :: ops => o.Valid L ∧ ValidOps (o.next L) ops

/-- The number of Toffoli gates in a list of operations. -/
def tofs (ops : List BranchOp) : ℕ := (ops.map BranchOp.tof).sum

/-- The unnormalised linear map of a list of operations. -/
noncomputable def mapOn : (L : Finset ℕ) → (ops : List BranchOp) →
    Matrix (Bits (Wr (after L ops))) (Bits (Wr L)) ℂ
  | L, [] => (1 : Op (Wr L))
  | L, o :: ops => mapOn (o.next L) ops * o.mat L

/-- **A portion of a branch** of a circuit of Clifford and Toffoli gates, with `a` input qubits and
`b` output qubits: the live qubits at the
start in a stated order, the operations with their measurement outcomes, the output qubits in a
stated order, and the outcomes for the other live qubits, which are discarded at the end. -/
structure Portion (a b : ℕ) where
  /-- The live qubits at the start. -/
  live : Finset ℕ
  /-- Their order. -/
  inp : Fin a ≃ Wr live
  /-- The operations. -/
  ops : List BranchOp
  /-- The output qubits in order. -/
  out : Fin b → ℕ
  /-- The outcomes for the remaining live qubits, which are discarded. -/
  rest : Bits (Wr (restG (after live ops) out))
  /-- The operations are legal. -/
  valid : ValidOps live ops
  /-- The output qubits are distinct. -/
  out_injective : Function.Injective out
  /-- The output qubits are live. -/
  out_live : ∀ i, out i ∈ after live ops

namespace Portion

variable {a b : ℕ}

/-- **The unnormalised linear map of a portion of a branch.** -/
noncomputable def map (p : Portion a b) : Matrix (Bits (Fin b)) (Bits (Fin a)) ℂ :=
  Matrix.of fun x y =>
    (outG (after p.live p.ops) p.out p.rest * mapOn p.live p.ops) x (y ∘ p.inp.symm)

/-- The number of Toffoli gates of a portion of a branch. -/
def tofCount (p : Portion a b) : ℕ := tofs p.ops

end Portion

/-! ### Branches of a program -/

/-- **A branch of a program**: started on the live qubits `L`, the program `c` performs the
operations `ops` for some sequence of measurement outcomes and returns the qubits `out`. -/
inductive IsBranch {n : ℕ} :
    Finset ℕ → DynCircGen24 n → List BranchOp → (Fin n → ℕ) → Prop
  | stop (L : Finset ℕ) (out : Fin n → ℕ) : IsBranch L (.stop out) [] out
  | prep {L : Finset ℕ} {w : ℕ} {c : DynCircGen24 n} {ops : List BranchOp} {out : Fin n → ℕ}
      (h : IsBranch (insert w L) c ops out) : IsBranch L (.prep w c) (.prep w :: ops) out
  | gate {L : Finset ℕ} {g : Gate24 ℕ} {c : DynCircGen24 n} {ops : List BranchOp}
      {out : Fin n → ℕ} (h : IsBranch L c ops out) : IsBranch L (.gate g c) (.gate g :: ops) out
  | meas_false {L : Finset ℕ} {w : ℕ} {c₀ c₁ : DynCircGen24 n} {ops : List BranchOp}
      {out : Fin n → ℕ} (h : IsBranch L c₀ ops out) :
      IsBranch L (.meas w c₀ c₁) (.meas w false :: ops) out
  | meas_true {L : Finset ℕ} {w : ℕ} {c₀ c₁ : DynCircGen24 n} {ops : List BranchOp}
      {out : Fin n → ℕ} (h : IsBranch L c₁ ops out) :
      IsBranch L (.meas w c₀ c₁) (.meas w true :: ops) out
  | reset {L : Finset ℕ} {w : ℕ} {c : DynCircGen24 n} {ops : List BranchOp} {out : Fin n → ℕ}
      (β : Bool) (h : IsBranch L c ops out) :
      IsBranch L (.reset w c) (.reset w β :: ops) out
  | discard {L : Finset ℕ} {w : ℕ} {c : DynCircGen24 n} {ops : List BranchOp} {out : Fin n → ℕ}
      (β : Bool) (h : IsBranch (L.erase w) c ops out) :
      IsBranch L (.discard w c) (.discard w β :: ops) out

variable {n : ℕ}

/-- The gates of a program are Clifford gates and Toffoli gates on distinct qubits. -/
def CliffordToffoli : DynCircGen24 n → Prop
  | .stop _ => True
  | .prep _ c => CliffordToffoli c
  | .gate g c => (g.Elem ∨ g.cost = 0) ∧ CliffordToffoli c
  | .meas _ c₀ c₁ => CliffordToffoli c₀ ∧ CliffordToffoli c₁
  | .reset _ c => CliffordToffoli c
  | .discard _ c => CliffordToffoli c

/-- Elementary programs use Clifford gates and Toffoli gates on distinct qubits. -/
lemma cliffordToffoli_of_elem {c : DynCircGen24 n} (h : c.Elem) : CliffordToffoli c := by
  induction c with
  | stop _ => trivial
  | prep _ c ih => exact ih h
  | gate g c ih => exact ⟨Or.inl h.1, ih h.2⟩
  | meas _ c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩
  | reset _ c ih => exact ih h
  | discard _ c ih => exact ih h

/-- Programs without non-Clifford gates. -/
lemma cliffordToffoli_of_tcount {c : DynCircGen24 n} (h : c.tcount = 0) : CliffordToffoli c := by
  induction c with
  | stop _ => trivial
  | prep _ c ih => exact ih h
  | gate g c ih =>
    have h' : g.cost + c.tcount = 0 := h
    exact ⟨Or.inr (by omega), ih (by omega)⟩
  | meas _ c₀ c₁ ih₀ ih₁ =>
    have h' : max c₀.tcount c₁.tcount = 0 := h
    exact ⟨ih₀ (by omega), ih₁ (by omega)⟩
  | reset _ c ih => exact ih h
  | discard _ c ih => exact ih h

/-- The operations of a branch are legal, and its output qubits are distinct and live. -/
theorem IsBranch.valid {L : Finset ℕ} {c : DynCircGen24 n} {ops : List BranchOp}
    {out : Fin n → ℕ} (h : IsBranch L c ops out) (hw : c.WF L) (hc : CliffordToffoli c) :
    ValidOps L ops ∧ Function.Injective out ∧ ∀ i, out i ∈ after L ops := by
  induction h with
  | stop L out => exact ⟨trivial, hw⟩
  | prep _ ih => exact ⟨⟨hw.1, (ih hw.2 hc).1⟩, (ih hw.2 hc).2⟩
  | gate _ ih => exact ⟨⟨⟨hc.1, hw.1⟩, (ih hw.2 hc.2).1⟩, (ih hw.2 hc.2).2⟩
  | meas_false _ ih => exact ⟨⟨hw.1, (ih hw.2.1 hc.1).1⟩, (ih hw.2.1 hc.1).2⟩
  | meas_true _ ih => exact ⟨⟨hw.1, (ih hw.2.2 hc.2).1⟩, (ih hw.2.2 hc.2).2⟩
  | reset β _ ih => exact ⟨⟨hw.1, (ih hw.2 hc).1⟩, (ih hw.2 hc).2⟩
  | discard β _ ih => exact ⟨⟨hw.1, (ih hw.2 hc).1⟩, (ih hw.2 hc).2⟩

/-- A branch has at most `tofCount` Toffoli gates. -/
theorem IsBranch.tof_le {L : Finset ℕ} {c : DynCircGen24 n} {ops : List BranchOp}
    {out : Fin n → ℕ} (h : IsBranch L c ops out) : tofs ops ≤ c.tofCount := by
  induction h with
  | stop L out => exact le_rfl
  | prep _ ih => simpa [tofs, BranchOp.tof, DynCircGen24.tofCount] using ih
  | gate _ ih => simpa [tofs, BranchOp.tof, DynCircGen24.tofCount] using ih
  | @meas_false L w c₀ c₁ ops out _ ih =>
    refine le_trans ?_ (le_max_left c₀.tofCount c₁.tofCount)
    simpa [tofs, BranchOp.tof] using ih
  | @meas_true L w c₀ c₁ ops out _ ih =>
    refine le_trans ?_ (le_max_right c₀.tofCount c₁.tofCount)
    simpa [tofs, BranchOp.tof] using ih
  | reset β _ ih => simpa [tofs, BranchOp.tof, DynCircGen24.tofCount] using ih
  | discard β _ ih => simpa [tofs, BranchOp.tof, DynCircGen24.tofCount] using ih

/-- **Every Kraus operator of a program is the map of a branch**, with values `u` for the live
qubits discarded at the end. -/
theorem exists_branch_of_mem_kraus {c : DynCircGen24 n} : ∀ {L : Finset ℕ}, c.WF L →
    ∀ K ∈ c.kraus L, ∃ (ops : List BranchOp) (out : Fin n → ℕ)
      (u : Bits (Wr (restG (after L ops) out))),
      IsBranch L c ops out ∧ K = outG (after L ops) out u * mapOn L ops := by
  induction c with
  | stop out =>
    intro L _ K hK
    simp only [DynCircGen24.kraus, List.mem_map] at hK
    obtain ⟨u, -, rfl⟩ := hK
    exact ⟨[], out, u, .stop L out, (Matrix.mul_one _).symm⟩
  | prep w c ih =>
    intro L hw K hK
    simp only [DynCircGen24.kraus, List.mem_map] at hK
    obtain ⟨K', hK', rfl⟩ := hK
    obtain ⟨ops, out, u, hb, rfl⟩ := ih hw.2 K' hK'
    exact ⟨.prep w :: ops, out, u, .prep hb, Matrix.mul_assoc _ _ _⟩
  | gate g c ih =>
    intro L hw K hK
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 hw.1
    simp only [DynCircGen24.kraus, hg', List.mem_map] at hK
    obtain ⟨K', hK', rfl⟩ := hK
    obtain ⟨ops, out, u, hb, rfl⟩ := ih hw.2 K' hK'
    refine ⟨.gate g :: ops, out, u, .gate hb, ?_⟩
    have : (BranchOp.gate g).mat L = g'.op := by simp only [BranchOp.mat, hg']
    exact (Matrix.mul_assoc _ _ _).trans (by rw [← this]; rfl)
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L hw K hK
    obtain ⟨u₀, hu₀⟩ := Option.isSome_iff_exists.1 hw.1
    simp only [DynCircGen24.kraus, hu₀, List.mem_append, List.mem_map] at hK
    have hm : ∀ β, (BranchOp.meas w β).mat L = Circ.proj u₀ β := fun β => by
      simp only [BranchOp.mat, hu₀]; rfl
    rcases hK with ⟨K', hK', rfl⟩ | ⟨K', hK', rfl⟩
    · obtain ⟨ops, out, u, hb, rfl⟩ := ih₀ hw.2.1 K' hK'
      exact ⟨.meas w false :: ops, out, u, .meas_false hb,
        (Matrix.mul_assoc _ _ _).trans (by rw [← hm]; rfl)⟩
    · obtain ⟨ops, out, u, hb, rfl⟩ := ih₁ hw.2.2 K' hK'
      exact ⟨.meas w true :: ops, out, u, .meas_true hb,
        (Matrix.mul_assoc _ _ _).trans (by rw [← hm]; rfl)⟩
  | reset w c ih =>
    intro L hw K hK
    obtain ⟨u₀, hu₀⟩ := Option.isSome_iff_exists.1 hw.1
    simp only [DynCircGen24.kraus, hu₀, List.mem_append, List.mem_map] at hK
    have hm : ∀ β, (BranchOp.reset w β).mat L =
        if β then (Gate.x u₀).op * Circ.proj u₀ true else Circ.proj u₀ false := fun β => by
      simp only [BranchOp.mat, hu₀]; rfl
    rcases hK with ⟨K', hK', rfl⟩ | ⟨K', hK', rfl⟩
    · obtain ⟨ops, out, u, hb, rfl⟩ := ih hw.2 K' hK'
      exact ⟨.reset w false :: ops, out, u, .reset false hb,
        (Matrix.mul_assoc _ _ _).trans (by
          have := hm false
          rw [if_neg (by decide)] at this
          rw [← this]; rfl)⟩
    · obtain ⟨ops, out, u, hb, rfl⟩ := ih hw.2 K' hK'
      exact ⟨.reset w true :: ops, out, u, .reset true hb,
        (Matrix.mul_assoc _ _ _).trans (by
          have := hm true
          rw [if_pos rfl] at this
          rw [← this]; rfl)⟩
  | discard w c ih =>
    intro L hw K hK
    simp only [DynCircGen24.kraus, List.mem_append, List.mem_map] at hK
    rcases hK with ⟨K', hK', rfl⟩ | ⟨K', hK', rfl⟩
    · obtain ⟨ops, out, u, hb, rfl⟩ := ih hw.2 K' hK'
      exact ⟨.discard w false :: ops, out, u, .discard false hb, Matrix.mul_assoc _ _ _⟩
    · obtain ⟨ops, out, u, hb, rfl⟩ := ih hw.2 K' hK'
      exact ⟨.discard w true :: ops, out, u, .discard true hb, Matrix.mul_assoc _ _ _⟩

/-! ### Joining portions -/

lemma after_append (L : Finset ℕ) (ops ops' : List BranchOp) :
    after L (ops ++ ops') = after (after L ops) ops' := by
  induction ops generalizing L with
  | nil => rfl
  | cons o ops ih => exact ih (o.next L)

lemma validOps_append {L : Finset ℕ} {ops ops' : List BranchOp} :
    ValidOps L (ops ++ ops') ↔ ValidOps L ops ∧ ValidOps (after L ops) ops' := by
  induction ops generalizing L with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons o ops ih =>
    constructor
    · intro h; exact ⟨⟨h.1, (ih.1 h.2).1⟩, (ih.1 h.2).2⟩
    · intro h; exact ⟨h.1.1, ih.2 ⟨h.1.2, h.2⟩⟩

lemma tofs_append (ops ops' : List BranchOp) : tofs (ops ++ ops') = tofs ops + tofs ops' := by
  simp [tofs]

/-- The map of a composite list, with the live qubits after it named by an equation. -/
lemma mapOn_append (L : Finset ℕ) (ops ops' : List BranchOp) (x : Bits (Wr (after L (ops ++ ops'))))
    (y : Bits (Wr L)) :
    mapOn L (ops ++ ops') x y =
      (mapOn (after L ops) ops' * mapOn L ops)
        (fun w => x ⟨w.1, by rw [after_append]; exact w.2⟩) y := by
  induction ops generalizing L with
  | nil =>
    change mapOn L ops' x y = (mapOn L ops' * (1 : Op (Wr L))) _ y
    rw [Matrix.mul_one]
    rfl
  | cons o ops ih =>
    change (mapOn (o.next L) (ops ++ ops') * o.mat L) x y =
      (mapOn (after (o.next L) ops) ops' * (mapOn (o.next L) ops * o.mat L)) _ y
    rw [← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => congrArg (· * o.mat L z y) (ih _ x z)

end Graded.Paper.Branch
