import GradedSynthesis.Semantics.Measure
import GradedSynthesis.Semantics.ExpandTof

/-!
# Elementary circuits and their two gate counts

The circuit model of Section 2.1 uses single-qubit Clifford gates, CNOT, Toffoli, clean ancillas
and computational-basis measurements with classical feed-forward. The gate library of
`Semantics/Circuit.lean` is larger, so this file isolates the elementary circuits and counts
their operations on the most expensive measurement record.

* `Gate.Elem`, `Circ.Elem`: an elementary gate is one of `H, X, Z, S, S†`, a CNOT on two distinct
  wires or a Toffoli on three distinct wires; a circuit is elementary if every gate on every
  branch is. `Gate.NoT`, `Circ.NoT`: no `T` or `T†` gate on any branch.
* `Circ.tofCount`: the largest number of Toffoli gates on a record.
* `Circ.opCount`: the largest number of gates and measurements on a record. At a measurement the
  larger of the two continuations is taken, and the measurement adds one operation. The maximum
  is over whole records: the two counters can have their maxima on different records.
* Both counters are additive under `Circ.seq` (`tofCount_seq`, `opCount_seq`) and invariant under
  renaming of wires. On circuits without `T` and `T†`, `Circ.tcount` is `Circ.tofCount`
  (`tcount_eq_tofCount`).
* `Gate.legal`, `Circ.legal`: gates with coinciding arguments and `CZ` gates are rewritten in the
  elementary gate set. The records are unchanged (`recs_legal`), the Toffoli count does not
  increase and the number of operations grows by a factor of at most three.
* `Circ.opCount_expandTof_le`: replacing every Toffoli by its seven-`T` circuit adds at most 14
  operations per Toffoli, so at most `15` times the original number of operations in total.
-/

open Matrix

namespace Graded

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-! ### Elementary gates -/

namespace Gate

/-- The gate is neither `T` nor `T†`. -/
def NoT : Gate ι → Prop
  | t _ => False
  | tdg _ => False
  | _ => True

/-- The elementary gates of the circuit model: the single-qubit Clifford gates `H, X, Z, S, S†`,
CNOT on two distinct wires and Toffoli on three distinct wires. -/
def Elem : Gate ι → Prop
  | t _ => False
  | tdg _ => False
  | cz _ _ => False
  | cnot c tg => c ≠ tg
  | toffoli c₁ c₂ tg => c₁ ≠ c₂ ∧ c₁ ≠ tg ∧ c₂ ≠ tg
  | _ => True

/-- One for a Toffoli gate, zero for every other gate. -/
def tof : Gate ι → ℕ
  | toffoli _ _ _ => 1
  | _ => 0

omit [DecidableEq ι] in
lemma Elem.noT {g : Gate ι} (h : g.Elem) : g.NoT := by
  cases g <;> trivial

omit [DecidableEq ι] in
lemma tof_le_one (g : Gate ι) : g.tof ≤ 1 := by cases g <;> simp [tof]

omit [DecidableEq ι] in
lemma cost_eq_tof {g : Gate ι} (h : g.NoT) : g.cost = g.tof := by
  cases g <;> first | rfl | exact absurd h id

omit [DecidableEq ι] in
lemma tof_le_cost (g : Gate ι) : g.tof ≤ g.cost := by cases g <;> simp [tof, cost]

omit [DecidableEq ι] [DecidableEq κ] in
@[simp] lemma tof_map (f : ι → κ) (g : Gate ι) : (g.map f).tof = g.tof := by cases g <;> rfl

omit [DecidableEq ι] [DecidableEq κ] in
lemma NoT.map {g : Gate ι} (h : g.NoT) (f : ι → κ) : (g.map f).NoT := by cases g <;> exact h

omit [DecidableEq ι] [DecidableEq κ] in
lemma Elem.map {g : Gate ι} (h : g.Elem) {f : ι → κ} (hf : Function.Injective f) :
    (g.map f).Elem := by
  cases g with
  | cnot c tg => exact fun e => h (hf e)
  | toffoli c₁ c₂ tg =>
    exact ⟨fun e => h.1 (hf e), fun e => h.2.1 (hf e), fun e => h.2.2 (hf e)⟩
  | _ => exact h

omit [DecidableEq ι] in
/-- A classical gate is not a `T` gate. -/
lemma _root_.Graded.Circ.Classical.noT {g : Gate ι} (h : Circ.Classical g) : g.NoT := by
  cases g <;> trivial

/-! ### Rewriting a gate in the elementary gate set -/

/-- An exact elementary circuit for a gate of the library other than `T` and `T†`: `CZ` on
distinct wires is `H, CNOT, H`, a `CZ` with equal arguments is `Z`, and a CNOT or Toffoli with
coinciding arguments is resolved as in `cnotFun` and `tofFun`. -/
def legal : Gate ι → List (Gate ι)
  | cz a b => if a = b then [z a] else [h b, cnot a b, h b]
  | cnot c tg => if c = tg then [] else [cnot c tg]
  | toffoli c₁ c₂ tg =>
    if c₁ = tg ∨ c₂ = tg then []
    else if c₁ = c₂ then [cnot c₁ tg] else [toffoli c₁ c₂ tg]
  | g => [g]

lemma elem_of_mem_legal {g g' : Gate ι} (hg : g.NoT) (h : g' ∈ g.legal) : g'.Elem := by
  cases g with
  | cz a b =>
    simp only [legal] at h
    split_ifs at h with hab
    · simp only [List.mem_singleton] at h; subst h; trivial
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · trivial
      · exact hab
      · trivial
  | cnot c tg =>
    simp only [legal] at h
    split_ifs at h with hab
    · simp at h
    · simp only [List.mem_singleton] at h; subst h; exact hab
  | toffoli c₁ c₂ tg =>
    simp only [legal] at h
    split_ifs at h with h1 h2
    · simp at h
    · simp only [List.mem_singleton] at h; subst h
      exact fun e => h1 (Or.inl e)
    · simp only [List.mem_singleton] at h; subst h
      exact ⟨h2, fun e => h1 (Or.inl e), fun e => h1 (Or.inr e)⟩
  | t i => exact absurd hg id
  | tdg i => exact absurd hg id
  | _ => simp only [legal, List.mem_singleton] at h; subst h; trivial

lemma length_legal_le (g : Gate ι) : g.legal.length ≤ 3 := by
  cases g <;> simp only [legal] <;> (try split_ifs) <;> simp

lemma tof_legal_le (g : Gate ι) : (g.legal.map tof).sum ≤ g.tof := by
  cases g <;> simp only [legal] <;> (try split_ifs) <;> simp [tof]

section Matrices

variable [Fintype ι]

private lemma oneQ_h_mul_self (i : ι) : oneQ i hadamardMat * oneQ i hadamardMat = 1 := by
  have h := (h i : Gate ι).op_conjTranspose_mul_self
  rw [op_h] at h
  have hh : (oneQ i hadamardMat)ᴴ = oneQ i hadamardMat := by
    ext z z'
    rw [conjTranspose_apply, oneQ_apply, oneQ_apply]
    by_cases hz : z' = Function.update z i (z' i)
    · have hz' : z = Function.update z' i (z i) := by
        rw [hz, Function.update_idem, Function.update_eq_self]
      rw [if_pos hz, if_pos hz']
      cases z i <;> cases z' i <;> simp [hadamardMat, star_invSqrt2]
    · have hz' : ¬ z = Function.update z' i (z i) := by
        intro h'
        apply hz
        rw [h', Function.update_idem, Function.update_eq_self]
      rw [if_neg hz, if_neg hz', star_zero]
  rwa [hh] at h

/-- The elementary circuit has the matrix of the gate. -/
theorem listOp_legal (g : Gate ι) : Circ.listOp g.legal = g.op := by
  cases g with
  | cz a b =>
    simp only [legal]
    split_ifs with hab
    · subst hab
      simp only [Circ.listOp, Matrix.one_mul]
      change mono id (phaseOn a (-1)) = mono id (czPhase a a)
      congr 1
      funext x
      simp [phaseOn, czPhase]
    · have hc : (cnot a b : Gate ι).op = (toffoli a a b : Gate ι).op := by
        change mono (cnotFun a b) (fun _ => 1) = mono (tofFun a a b) (fun _ => 1)
        congr 1
        funext x
        simp [cnotFun, tofFun, hab]
      simp only [Circ.listOp, Matrix.one_mul, op_h]
      rw [hc, ← hconj_ccz hab hab]
      calc oneQ b hadamardMat * (oneQ b hadamardMat *
              (mono id (fun x => if x a && x a && x b then -1 else 1) * oneQ b hadamardMat)) *
              oneQ b hadamardMat
          = (oneQ b hadamardMat * oneQ b hadamardMat) *
              mono id (fun x => if x a && x a && x b then -1 else 1) *
              (oneQ b hadamardMat * oneQ b hadamardMat) := by simp only [Matrix.mul_assoc]
        _ = (cz a b).op := by
            rw [oneQ_h_mul_self, Matrix.one_mul, Matrix.mul_one]
            change mono id _ = mono id (czPhase a b)
            congr 1
            funext x
            simp [czPhase]
  | cnot c tg =>
    simp only [legal]
    split_ifs with h
    · subst h
      change (1 : Op ι) = mono (cnotFun c c) (fun _ => 1)
      have : cnotFun c c = (id : Bits ι → Bits ι) := by funext x; simp [cnotFun]
      rw [this, mono_id_one]
    · simp [Circ.listOp]
  | toffoli c₁ c₂ tg =>
    simp only [legal]
    split_ifs with h1 h2
    · change (1 : Op ι) = mono (tofFun c₁ c₂ tg) (fun _ => 1)
      have : tofFun c₁ c₂ tg = (id : Bits ι → Bits ι) := by funext x; simp [tofFun, h1]
      rw [this, mono_id_one]
    · subst h2
      simp only [Circ.listOp, Matrix.one_mul]
      change mono (cnotFun c₁ tg) (fun _ => 1) = mono (tofFun c₁ c₁ tg) (fun _ => 1)
      congr 1
      funext x
      rw [not_or] at h1
      simp [cnotFun, tofFun, h1.1]
    · simp [Circ.listOp]
  | _ => simp [legal, Circ.listOp]

end Matrices

/-! ### Lengths of the seven-`T` circuit -/

lemma length_expandTof_le (g : Gate ι) : g.expandTof.length ≤ 1 + 14 * g.tof := by
  cases g with
  | toffoli c₁ c₂ tg => simp only [expandTof, tofCT, tof]; split_ifs <;> simp
  | _ => simp [expandTof, tof]

end Gate

/-! ### The two counters of a circuit -/

namespace Circ

/-- No `T` or `T†` gate on any branch. -/
def NoT : Circ ι → Prop
  | stop => True
  | gate g c => g.NoT ∧ NoT c
  | meas _ c₀ c₁ => NoT c₀ ∧ NoT c₁

/-- Every gate on every branch is elementary. -/
def Elem : Circ ι → Prop
  | stop => True
  | gate g c => g.Elem ∧ Elem c
  | meas _ c₀ c₁ => Elem c₀ ∧ Elem c₁

/-- The largest number of Toffoli gates on a measurement record. -/
def tofCount : Circ ι → ℕ
  | stop => 0
  | gate g c => g.tof + tofCount c
  | meas _ c₀ c₁ => max (tofCount c₀) (tofCount c₁)

/-- The largest number of operations (gates and measurements) on a measurement record. -/
def opCount : Circ ι → ℕ
  | stop => 0
  | gate _ c => 1 + opCount c
  | meas _ c₀ c₁ => 1 + max (opCount c₀) (opCount c₁)

omit [DecidableEq ι] in
lemma Elem.noT {c : Circ ι} (h : c.Elem) : c.NoT := by
  induction c with
  | stop => trivial
  | gate g c ih => exact ⟨h.1.noT, ih h.2⟩
  | meas i c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩

omit [DecidableEq ι] in
/-- On circuits without `T` and `T†` the non-Clifford count is the Toffoli count. -/
theorem tcount_eq_tofCount {c : Circ ι} (h : c.NoT) : c.tcount = c.tofCount := by
  induction c with
  | stop => rfl
  | gate g c ih => simp only [tcount, tofCount, ih h.2, Gate.cost_eq_tof h.1]
  | meas i c₀ c₁ ih₀ ih₁ => simp only [tcount, tofCount, ih₀ h.1, ih₁ h.2]

omit [DecidableEq ι] in
lemma tofCount_le_tcount (c : Circ ι) : c.tofCount ≤ c.tcount := by
  induction c with
  | stop => rfl
  | gate g c ih => simp only [tcount, tofCount]; exact Nat.add_le_add g.tof_le_cost ih
  | meas i c₀ c₁ ih₀ ih₁ => simp only [tcount, tofCount]; exact max_le_max ih₀ ih₁

omit [DecidableEq ι] in
/-- Every Toffoli is an operation. -/
lemma tofCount_le_opCount (c : Circ ι) : c.tofCount ≤ c.opCount := by
  induction c with
  | stop => rfl
  | gate g c ih => simp only [tofCount, opCount]; exact Nat.add_le_add g.tof_le_one ih
  | meas i c₀ c₁ ih₀ ih₁ =>
    simp only [tofCount, opCount]
    exact (max_le_max ih₀ ih₁).trans (Nat.le_add_left _ _)

/-! #### Composition -/

omit [DecidableEq ι] in
@[simp] lemma tofCount_seq (c d : Circ ι) : (seq c d).tofCount = c.tofCount + d.tofCount := by
  induction c with
  | stop => simp [seq, tofCount]
  | gate g c ih => simp [seq, tofCount, ih, Nat.add_assoc]
  | meas i c₀ c₁ ih₀ ih₁ => simp only [seq, tofCount, ih₀, ih₁]; omega

omit [DecidableEq ι] in
@[simp] lemma opCount_seq (c d : Circ ι) : (seq c d).opCount = c.opCount + d.opCount := by
  induction c with
  | stop => simp [seq, opCount]
  | gate g c ih => simp [seq, opCount, ih, Nat.add_assoc]
  | meas i c₀ c₁ ih₀ ih₁ => simp only [seq, opCount, ih₀, ih₁]; omega

omit [DecidableEq ι] [DecidableEq κ] in
@[simp] lemma tofCount_map (f : ι → κ) (c : Circ ι) : (map f c).tofCount = c.tofCount := by
  induction c with
  | stop => rfl
  | gate g c ih => simp [map, tofCount, ih]
  | meas i c₀ c₁ ih₀ ih₁ => simp [map, tofCount, ih₀, ih₁]

omit [DecidableEq ι] [DecidableEq κ] in
@[simp] lemma opCount_map (f : ι → κ) (c : Circ ι) : (map f c).opCount = c.opCount := by
  induction c with
  | stop => rfl
  | gate g c ih => simp [map, opCount, ih]
  | meas i c₀ c₁ ih₀ ih₁ => simp [map, opCount, ih₀, ih₁]

omit [DecidableEq ι] in
lemma tofCount_ofList (gs : List (Gate ι)) :
    (ofList gs).tofCount = (gs.map Gate.tof).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [ofList, tofCount, ih]

omit [DecidableEq ι] in
@[simp] lemma opCount_ofList (gs : List (Gate ι)) : (ofList gs).opCount = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [ofList, opCount, ih, Nat.add_comm]

omit [DecidableEq ι] in
lemma NoT.seq {c d : Circ ι} (hc : c.NoT) (hd : d.NoT) : (seq c d).NoT := by
  induction c with
  | stop => exact hd
  | gate g c ih => exact ⟨hc.1, ih hc.2⟩
  | meas i c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ hc.1, ih₁ hc.2⟩

omit [DecidableEq ι] in
lemma Elem.seq {c d : Circ ι} (hc : c.Elem) (hd : d.Elem) : (seq c d).Elem := by
  induction c with
  | stop => exact hd
  | gate g c ih => exact ⟨hc.1, ih hc.2⟩
  | meas i c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ hc.1, ih₁ hc.2⟩

omit [DecidableEq ι] [DecidableEq κ] in
lemma NoT.map {c : Circ ι} (h : c.NoT) (f : ι → κ) : (map f c).NoT := by
  induction c with
  | stop => trivial
  | gate g c ih => exact ⟨h.1.map f, ih h.2⟩
  | meas i c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩

omit [DecidableEq ι] [DecidableEq κ] in
lemma Elem.map {c : Circ ι} (h : c.Elem) {f : ι → κ} (hf : Function.Injective f) :
    (map f c).Elem := by
  induction c with
  | stop => trivial
  | gate g c ih => exact ⟨h.1.map hf, ih h.2⟩
  | meas i c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩

omit [DecidableEq ι] in
lemma noT_ofList {gs : List (Gate ι)} (h : ∀ g ∈ gs, g.NoT) : (ofList gs).NoT := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    exact ⟨h g List.mem_cons_self, ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')⟩

omit [DecidableEq ι] in
lemma elem_ofList {gs : List (Gate ι)} (h : ∀ g ∈ gs, g.Elem) : (ofList gs).Elem := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    exact ⟨h g List.mem_cons_self, ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')⟩

/-! #### Measuring and resetting a register

Each measured wire is charged for its measurement and, after outcome one, for the `X` gate that
resets it. -/

omit [DecidableEq ι] in
lemma tofCount_measRegReset (m : ℕ) (r : Fin m → ι) (k : Bits (Fin m) → Circ ι) (B : ℕ)
    (hk : ∀ o, (k o).tofCount ≤ B) : (measRegReset m r k).tofCount ≤ B := by
  induction m generalizing B with
  | zero => exact hk _
  | succ m ih =>
    simp only [measRegReset, tofCount, Gate.tof, zero_add]
    exact max_le (ih _ _ B fun o => hk _) (ih _ _ B fun o => hk _)

omit [DecidableEq ι] in
lemma opCount_measRegReset (m : ℕ) (r : Fin m → ι) (k : Bits (Fin m) → Circ ι) (B : ℕ)
    (hk : ∀ o, (k o).opCount ≤ B) : (measRegReset m r k).opCount ≤ 2 * m + B := by
  induction m generalizing B with
  | zero => simpa [measRegReset] using hk _
  | succ m ih =>
    simp only [measRegReset, opCount]
    have h0 := ih (fun i => r i.succ) (fun o => k (Fin.cons false o)) B fun o => hk _
    have h1 := ih (fun i => r i.succ) (fun o => k (Fin.cons true o)) B fun o => hk _
    omega

omit [DecidableEq ι] in
lemma noT_measRegReset (m : ℕ) (r : Fin m → ι) (k : Bits (Fin m) → Circ ι)
    (hk : ∀ o, (k o).NoT) : (measRegReset m r k).NoT := by
  induction m with
  | zero => exact hk _
  | succ m ih => exact ⟨ih _ _ fun o => hk _, trivial, ih _ _ fun o => hk _⟩

/-! #### Rewriting a circuit in the elementary gate set -/

/-- Rewrite every gate of a circuit in the elementary gate set; measurements are kept. -/
def legal : Circ ι → Circ ι
  | stop => stop
  | gate g c => seq (ofList g.legal) (legal c)
  | meas i c₀ c₁ => meas i (legal c₀) (legal c₁)

theorem elem_legal {c : Circ ι} (h : c.NoT) : (legal c).Elem := by
  induction c with
  | stop => trivial
  | gate g c ih =>
    exact (elem_ofList fun g' hg' => Gate.elem_of_mem_legal h.1 hg').seq (ih h.2)
  | meas i c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩

theorem recs_legal [Fintype ι] (c : Circ ι) : (legal c).recs = c.recs := by
  induction c with
  | stop => rfl
  | gate g c ih => simp [legal, recs_seq, recs_ofList, Gate.listOp_legal, ih, recs]
  | meas i c₀ c₁ ih₀ ih₁ => simp [legal, recs, ih₀, ih₁]

theorem tofCount_legal_le (c : Circ ι) : (legal c).tofCount ≤ c.tofCount := by
  induction c with
  | stop => rfl
  | gate g c ih =>
    simp only [legal, tofCount_seq, tofCount_ofList, tofCount]
    exact Nat.add_le_add g.tof_legal_le ih
  | meas i c₀ c₁ ih₀ ih₁ => simp only [legal, tofCount]; exact max_le_max ih₀ ih₁

theorem opCount_legal_le (c : Circ ι) : (legal c).opCount ≤ 3 * c.opCount := by
  induction c with
  | stop => rfl
  | gate g c ih =>
    have hg := g.length_legal_le
    simp only [legal, opCount_seq, opCount_ofList, opCount]
    omega
  | meas i c₀ c₁ ih₀ ih₁ => simp only [legal, opCount]; omega

/-- The elementary circuit implements the same logical operator. -/
theorem implements_legal [Fintype ι] {K : Type*} [Fintype K] [DecidableEq K] {c : Circ ι}
    {E : Matrix (Bits ι) K ℂ} {V : Matrix K K ℂ} (h : Implements c E V) :
    Implements (legal c) E V := by
  unfold Implements
  rw [recs_legal]
  exact h

/-! #### Operations of the seven-`T` expansion -/

/-- **Operations of the Clifford+T expansion.** Each Toffoli on three distinct wires is replaced
by fifteen gates, so the expansion adds at most fourteen operations per Toffoli of a record.
(The bound is by the two maxima over records, which may be attained on different records.) -/
theorem opCount_expandTof_le (c : Circ ι) :
    (expandTof c).opCount ≤ c.opCount + 14 * c.tofCount := by
  induction c with
  | stop => rfl
  | gate g c ih =>
    have hg := g.length_expandTof_le
    simp only [expandTof, opCount_seq, opCount_ofList, opCount, tofCount]
    omega
  | meas i c₀ c₁ ih₀ ih₁ => simp only [expandTof, opCount, tofCount]; omega

/-- The expansion has at most fifteen times the number of operations. -/
theorem opCount_expandTof_le' (c : Circ ι) : (expandTof c).opCount ≤ 15 * c.opCount := by
  have h1 := opCount_expandTof_le c
  have h2 := tofCount_le_opCount c
  omega

end Circ

end Graded
