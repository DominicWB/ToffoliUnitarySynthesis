import GradedSynthesis.Gen.PrgLegal
import GradedSynthesis.Gen.PrgMap

/-!
# The phase states a circuit consumes, in order (Lemma 7.1)

Lemma 7.1 fixes the number of calls to the smaller programs and the *ordered* list of the widths
of the phase states consumed. A circuit is a tree of gates and measurements. The list is
determined by this tree. The number of calls is not: a call is a part of the circuit that satisfies
a given condition, and the predicate exhibits a sequence of parts with `n` calls among them.

* `Consumes K c ws n`: the circuit `c` consumes phase states of widths `ws`, in this order, on
  every measurement record, and makes `n` calls to circuits in `K`. A gate list consumes nothing;
  the consumption of Lemma 6.1 on a register of `2w` qubits (copy the input in, measure and reset
  the register, correct) contributes the width `w`; lists are appended along a sequence; a call
  contributes the list that `K` assigns to the called circuit.
* `measuredRuns c`: the lengths of the successive blocks of adjacent measurements of `c` on the
  record in which every outcome is zero. `Consumes.measuredRuns_eq` shows that these are
  `2 w'_1, 2 w'_2, …` when every circuit in `K` consumes the list that `K` assigns to it. Then the
  list is determined by the circuit (`Consumes.widths_unique`): no reordering of it, and no other
  list with the same sum, satisfies the predicate.
* `Consumes.map`, `Consumes.legal`: the predicate is kept by injective relabellings of the qubits
  and by the rewriting in elementary gates.
-/

namespace Graded.Paper.ControlledPrograms

variable {ι κ : Type*}

/-- **The phase states consumed and the calls made by a circuit.** `Consumes K c ws n` holds when
`c` is built from gate lists, consumptions of phase states on `2w` distinct qubits outside the
input register, and `n` calls to circuits `d` with `K d vs`, in such a way that the widths of the
phase states, in the order of consumption, form the list `ws`. The circuit that follows a
measurement in `Circ.seq` is the same for every outcome, so the list and the number of calls do
not depend on the measurement record.

The predicate describes the schedule of the measurements only. It does not say that the register
`r` holds a phase state, nor that `corr s` is the right correction for the outcome `s`; the list
`corr s` may even be empty. That the circuit is correct is stated separately, for all inputs and
every record, by `RecordsAre` for the whole circuit and by the contract `Plan.CallRec` for every
call (`IsCall`). The number `n` belongs to the decomposition that is exhibited, whereas the list
`ws` is the same for every decomposition when every circuit in `K` consumes the list that `K`
assigns to it (`Consumes.widths_unique`). -/
inductive Consumes (K : Circ ι → List ℕ → Prop) : Circ ι → List ℕ → ℕ → Prop
  /-- Gates alone consume no phase state. -/
  | gates (gs : List (Gate ι)) : Consumes K (.ofList gs) [] 0
  /-- One consumption of the phase state on the `2w` qubits `r` for the input register `o`. -/
  | state {w : ℕ} (hw : 0 < w) (r o : Fin (w + w) → ι) (corr : Bits (Fin (w + w)) → List (Gate ι))
      (hr : Function.Injective r) (hro : ∀ i j, r i ≠ o j) : Consumes K (.feedWith r o corr) [w] 0
  /-- One circuit after another: the lists are appended and the calls add up. -/
  | seq {c d : Circ ι} {ws vs : List ℕ} {m n : ℕ} (hc : Consumes K c ws m)
      (hd : Consumes K d vs n) : Consumes K (c.seq d) (ws ++ vs) (m + n)
  /-- One call to a smaller program. -/
  | call {c : Circ ι} {ws : List ℕ} (h : K c ws) : Consumes K c ws 1

/-- No calls at all: the predicate for a circuit whose calls have been written out. -/
def NoCalls : Circ ι → List ℕ → Prop := fun _ _ => False

namespace Consumes

variable {K K' : Circ ι → List ℕ → Prop} {c d : Circ ι} {ws vs : List ℕ} {m n : ℕ}

/-- Gates before a circuit change neither the list nor the number of calls. -/
lemma gates_seq (gs : List (Gate ι)) (h : Consumes K c ws n) :
    Consumes K ((Circ.ofList gs).seq c) ws n := by
  simpa using (gates gs).seq h

/-- Gates after a circuit change neither the list nor the number of calls. -/
lemma seq_gates (h : Consumes K c ws n) (gs : List (Gate ι)) :
    Consumes K (c.seq (Circ.ofList gs)) ws n := by
  simpa using h.seq (gates gs)

/-- The predicate for fewer kinds of calls implies it for more. -/
lemma mono (hK : ∀ d vs, K d vs → K' d vs) (h : Consumes K c ws n) : Consumes K' c ws n := by
  induction h with
  | gates gs => exact gates gs
  | state hw r o corr hr hro => exact state hw r o corr hr hro
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | call h => exact call (hK _ _ h)

/-- Writing out the calls: if every called circuit consumes its list, so does the whole circuit,
now without calls. -/
lemma writeOut (hK : ∀ d vs, K d vs → Consumes NoCalls d vs 0) (h : Consumes K c ws n) :
    Consumes NoCalls c ws 0 := by
  induction h with
  | gates gs => exact gates gs
  | state hw r o corr hr hro => exact state hw r o corr hr hro
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | call h => exact hK _ _ h

/-- A relabelling of the qubits by an injective map keeps the list and the number of calls. -/
lemma map [DecidableEq ι] [DecidableEq κ] {K' : Circ κ → List ℕ → Prop} {f : ι → κ}
    (hf : Function.Injective f)
    (hK : ∀ d vs, K d vs → K' (d.map f) vs) (h : Consumes K c ws n) :
    Consumes K' (c.map f) ws n := by
  induction h with
  | gates gs => rw [Circ.map_ofList]; exact gates _
  | state hw r o corr hr hro =>
    rw [Circ.map_feedWith]
    exact state hw _ _ _ (hf.comp hr) fun i j e => hro i j (hf e)
  | seq _ _ ih₁ ih₂ => rw [Circ.map_seq]; exact ih₁.seq ih₂
  | call h => exact call (hK _ _ h)

/-- Rewriting the gates in the elementary gate set keeps the list and the number of calls. -/
lemma legal [DecidableEq ι] (hK : ∀ d vs, K d vs → K' d.legal vs) (h : Consumes K c ws n) :
    Consumes K' c.legal ws n := by
  induction h with
  | gates gs => rw [Circ.legal_ofList]; exact gates _
  | state hw r o corr hr hro =>
    rw [Circ.legal_feedWith _ _ _ fun i => (hro i i).symm]
    exact state hw _ _ _ hr hro
  | seq _ _ ih₁ ih₂ => rw [Circ.legal_seq]; exact ih₁.seq ih₂
  | call h => exact call (hK _ _ h)

end Consumes

/-! ### Reading the list off the circuit -/

/-- A block of `m` adjacent measurements, omitted when it is empty. -/
def block (m : ℕ) : List ℕ := if m = 0 then [] else [m]

/-- The lengths of the blocks of adjacent measurements on the all-zero record, when `m`
measurements immediately precede the circuit. -/
def runsAfter : Circ ι → ℕ → List ℕ
  | .stop, m => block m
  | .gate _ c, m => block m ++ runsAfter c 0
  | .meas _ c₀ _, m => runsAfter c₀ (m + 1)

/-- **The blocks of adjacent measurements of a circuit**, in order, on the record in which every
outcome is zero. -/
def measuredRuns (c : Circ ι) : List ℕ := runsAfter c 0

/-- A circuit that does not begin with a measurement. -/
def StartsUnmeasured : Circ ι → Prop
  | .meas _ _ _ => False
  | _ => True

lemma StartsUnmeasured.runsAfter {c : Circ ι} (h : StartsUnmeasured c) (m : ℕ) :
    runsAfter c m = block m ++ measuredRuns c := by
  cases c with
  | stop => simp [measuredRuns, ControlledPrograms.runsAfter, block]
  | gate g c => simp [measuredRuns, ControlledPrograms.runsAfter, block]
  | meas i c₀ c₁ => exact h.elim

lemma measuredRuns_ofList_seq (gs : List (Gate ι)) (d : Circ ι) :
    measuredRuns ((Circ.ofList gs).seq d) = measuredRuns d := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simpa [Circ.ofList, Circ.seq, measuredRuns, runsAfter, block] using ih

lemma startsUnmeasured_ofList_seq (gs : List (Gate ι)) {d : Circ ι} (hd : StartsUnmeasured d) :
    StartsUnmeasured ((Circ.ofList gs).seq d) := by
  cases gs with
  | nil => exact hd
  | cons g gs => trivial

/-- Measuring and resetting `m` qubits adds `m` to the block of measurements before it. -/
lemma runsAfter_measRegReset_seq (d : Circ ι) : ∀ (m : ℕ) (r : Fin m → ι)
    (k : Bits (Fin m) → Circ ι) (a : ℕ),
    runsAfter ((Circ.measRegReset m r k).seq d) a =
      runsAfter ((k fun _ => false).seq d) (a + m)
  | 0, r, k, a => by
    rw [Circ.measRegReset, Subsingleton.elim (fun i : Fin 0 => i.elim0) (fun _ => false)]
    rfl
  | m + 1, r, k, a => by
    show runsAfter ((Circ.measRegReset m _ _).seq d) (a + 1) = _
    rw [runsAfter_measRegReset_seq d m, show a + (m + 1) = a + 1 + m by omega]
    congr 3
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

lemma cxReg_eq_cons : ∀ {m : ℕ}, 0 < m → ∀ r o : Fin m → ι,
    ∃ g gs, Circ.cxReg o r = g :: gs
  | m + 1, _, r, o => ⟨_, _, by rw [Circ.cxReg, List.finRange_succ]; rfl⟩

/-- **The list is read off the circuit**: when every called circuit consumes its list, the blocks
of adjacent measurements on the all-zero record have lengths `2 w'_1, 2 w'_2, …`. -/
theorem Consumes.measuredRuns_eq {K : Circ ι → List ℕ → Prop} {c : Circ ι} {ws : List ℕ} {n : ℕ}
    (hK : ∀ d vs, K d vs → Consumes NoCalls d vs 0) (h : Consumes K c ws n) :
    measuredRuns c = ws.map (2 * ·) := by
  classical
  have key : ∀ {c : Circ ι} {ws : List ℕ} {n : ℕ}, Consumes NoCalls c ws n → ∀ d : Circ ι,
      StartsUnmeasured d → StartsUnmeasured (c.seq d) ∧
        measuredRuns (c.seq d) = ws.map (2 * ·) ++ measuredRuns d := by
    intro c ws n h
    induction h with
    | gates gs =>
      exact fun d hd => ⟨startsUnmeasured_ofList_seq gs hd, by simp [measuredRuns_ofList_seq]⟩
    | @state w hw r o corr hr hro =>
      intro d hd
      constructor
      · obtain ⟨g, gs, e⟩ := cxReg_eq_cons (by omega : 0 < w + w) r o
        unfold Circ.feedWith
        rw [e]
        trivial
      · unfold Circ.feedWith
        rw [Circ.seq_assoc, measuredRuns_ofList_seq, measuredRuns, runsAfter_measRegReset_seq,
          (startsUnmeasured_ofList_seq _ hd).runsAfter, measuredRuns_ofList_seq]
        simp only [block, List.map_cons, List.map_nil]
        rw [if_neg (by omega), show 0 + (w + w) = 2 * w by omega]
    | seq _ _ ih₁ ih₂ =>
      intro e he
      obtain ⟨h₂, r₂⟩ := ih₂ e he
      obtain ⟨h₁, r₁⟩ := ih₁ _ h₂
      rw [Circ.seq_assoc]
      exact ⟨h₁, by rw [r₁, r₂, List.map_append, List.append_assoc]⟩
    | call h => exact h.elim
  have hstop : ∀ c : Circ ι, c.seq .stop = c := by
    intro c
    induction c with
    | stop => rfl
    | gate g c ih => simp [Circ.seq, ih]
    | meas i c₀ c₁ ih₀ ih₁ => simp [Circ.seq, ih₀, ih₁]
  have := (key (h.writeOut hK) .stop trivial).2
  rwa [hstop, show measuredRuns (.stop : Circ ι) = [] from rfl, List.append_nil] at this

/-- **A circuit has only one list of widths**: two lists satisfying the predicate for the same
circuit are equal, entry by entry, when every called circuit consumes the list assigned to it
(`hK`, `hK'`). -/
theorem Consumes.widths_unique {K K' : Circ ι → List ℕ → Prop} {c : Circ ι} {ws ws' : List ℕ}
    {n n' : ℕ} (hK : ∀ d vs, K d vs → Consumes NoCalls d vs 0)
    (hK' : ∀ d vs, K' d vs → Consumes NoCalls d vs 0) (h : Consumes K c ws n)
    (h' : Consumes K' c ws' n') : ws = ws' :=
  List.map_injective_iff.2 (fun a b (e : 2 * a = 2 * b) => by omega)
    ((h.measuredRuns_eq hK).symm.trans (h'.measuredRuns_eq hK'))

end Graded.Paper.ControlledPrograms
