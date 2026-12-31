import GradedSynthesis.Semantics.Decoder
import GradedSynthesis.Semantics.Enum

/-!
# Boolean straight-line programs and their clean reversible compilation

A *Boolean straight-line program* with inputs `I`, `ng` gates and outputs `O`: gate `j` computes
an arbitrary two-input Boolean function, in algebraic normal form
`c₀ ⊕ c₁ a ⊕ c₂ b ⊕ c₃ a b`, of two signals (inputs or gates). Gates are evaluated in order on a
running assignment in which not-yet-computed gates read `false`.

The compiled circuit uses one ancilla per gate: gate `j` becomes
`Toffoli(a, b, t)^{c₃}, CNOT(a, t)^{c₁}, CNOT(b, t)^{c₂}, X(t)^{c₀}` with target ancilla `t`;
the outputs are XOR-ed into the output wires by CNOTs, and the gates are uncomputed. On clean
ancillas the circuit maps `|x, y, 0⟩ ↦ |x, y ⊕ P(x), 0⟩` with `2 #{j : c₃ j}` Toffoli gates.
-/

open Matrix

namespace Graded

/-- A two-input Boolean gate in algebraic normal form. -/
structure BGate (S : Type*) where
  a : S
  b : S
  c₀ : Bool
  c₁ : Bool
  c₂ : Bool
  c₃ : Bool

/-- Value of a gate. -/
def BGate.eval {S : Type*} (g : BGate S) (s : S → Bool) : Bool :=
  xor (xor (xor g.c₀ (g.c₁ && s g.a)) (g.c₂ && s g.b)) (g.c₃ && (s g.a && s g.b))

/-- A Boolean straight-line program. -/
structure BProg (I : Type*) (ng : ℕ) (O : Type*) where
  gate : Fin ng → BGate (I ⊕ Fin ng)
  out : O → I ⊕ Fin ng

namespace BProg

variable {I O : Type*} {ng : ℕ}

/-- The running gate assignment after processing the gates `js` in order. -/
def runList (P : BProg I ng O) (x : Bits I) : List (Fin ng) → Bits (Fin ng) → Bits (Fin ng)
  | [], acc => acc
  | j :: js, acc =>
    runList P x js (Function.update acc j ((P.gate j).eval (Sum.elim x acc)))

/-- The gate values. -/
def run (P : BProg I ng O) (x : Bits I) : Bits (Fin ng) :=
  P.runList x (List.finRange ng) fun _ => false

/-- The program's output. -/
def eval (P : BProg I ng O) (x : Bits I) : Bits O := fun o => Sum.elim x (P.run x) (P.out o)

/-- Number of nonlinear gates. -/
def andCount (P : BProg I ng O) : ℕ :=
  ((List.finRange ng).map fun j => if (P.gate j).c₃ then 1 else 0).sum

lemma andCount_le (P : BProg I ng O) : P.andCount ≤ ng := by
  unfold andCount
  calc ((List.finRange ng).map fun j => if (P.gate j).c₃ then 1 else 0).sum
      ≤ ((List.finRange ng).map fun _ => 1).sum := by
        apply List.sum_le_sum
        intro j _
        split_ifs <;> omega
    _ = ng := by simp

end BProg

/-- Wires of a compiled program: inputs, ancillas, outputs. -/
abbrev BW (I : Type*) (ng : ℕ) (O : Type*) := I ⊕ Fin ng ⊕ O

namespace BProg

variable {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Enum O] {ng : ℕ}

/-- The wire of a signal. -/
def sigW : I ⊕ Fin ng → BW I ng O
  | .inl i => .inl i
  | .inr j => .inr (.inl j)

/-- The compiled gates of gate `j`. -/
def gateGates (P : BProg I ng O) (j : Fin ng) : List (Gate (BW I ng O)) :=
  let g := P.gate j
  let t : BW I ng O := .inr (.inl j)
  (if g.c₃ then [Gate.toffoli (sigW g.a) (sigW g.b) t] else []) ++
    (if g.c₁ then [Gate.cnot (sigW g.a) t] else []) ++
    (if g.c₂ then [Gate.cnot (sigW g.b) t] else []) ++
    (if g.c₀ then [Gate.x t] else [])

/-- The forward computation of all gates. -/
def fwd (P : BProg I ng O) : List (Gate (BW I ng O)) := (List.finRange ng).flatMap P.gateGates

/-- XOR of the outputs into the output wires, in the order of the enumeration of the outputs. -/
def copyOut (P : BProg I ng O) : List (Gate (BW I ng O)) :=
  (Enum.elems : List O).map fun o => Gate.cnot (sigW (P.out o)) (.inr (.inr o))

/-- The clean reversible compilation. -/
def compile (P : BProg I ng O) : List (Gate (BW I ng O)) := P.fwd ++ P.copyOut ++ P.fwd.reverse

/-! ### Correctness of the compilation -/

/-- The wire state with inputs `x`, ancillas `acc` and outputs `y`. -/
def st (x : Bits I) (acc : Bits (Fin ng)) (y : Bits O) : Bits (BW I ng O) :=
  Sum.elim x (Sum.elim acc y)

lemma update_st_anc (x : Bits I) (acc : Bits (Fin ng)) (y : Bits O) (j : Fin ng) (v : Bool) :
    Function.update (st x acc y) (.inr (.inl j)) v = st x (Function.update acc j v) y := by
  unfold st
  rw [← Sum.elim_update_right, ← Sum.elim_update_left]

lemma update_st_out (x : Bits I) (acc : Bits (Fin ng)) (y : Bits O) (o : O) (v : Bool) :
    Function.update (st x acc y) (.inr (.inr o)) v = st x acc (Function.update y o v) := by
  unfold st
  rw [← Sum.elim_update_right, ← Sum.elim_update_right]

lemma sigW_eq_anc_iff (u : I ⊕ Fin ng) (j : Fin ng) :
    (sigW u : BW I ng O) = .inr (.inl j) ↔ u = .inr j := by
  cases u with
  | inl i => simp [sigW]
  | inr j' => simp [sigW]

lemma sigW_ne_out (u : I ⊕ Fin ng) (o : O) : (sigW u : BW I ng O) ≠ .inr (.inr o) := by
  cases u <;> simp [sigW]

lemma st_sigW (x : Bits I) (acc : Bits (Fin ng)) (y : Bits O) (u : I ⊕ Fin ng) :
    st x acc y (sigW u) = Sum.elim x acc u := by
  cases u <;> rfl

lemma st_anc (x : Bits I) (acc : Bits (Fin ng)) (y : Bits O) (j : Fin ng) :
    st x acc y (.inr (.inl j)) = acc j := rfl

lemma st_sigW_update (x : Bits I) (acc : Bits (Fin ng)) (y : Bits O) (j : Fin ng) (v : Bool)
    (u : I ⊕ Fin ng) (hu : u ≠ .inr j) :
    st x (Function.update acc j v) y (sigW u) = Sum.elim x acc u := by
  cases u with
  | inl i => rfl
  | inr j' =>
    have : j' ≠ j := fun h => hu (by rw [h])
    show Function.update acc j v j' = acc j'
    exact Function.update_of_ne this _ _

section Step

variable (x : Bits I) (acc : Bits (Fin ng)) (y : Bits O) (j : Fin ng) (hj : acc j = false)
include hj

lemma tof_step (a b : I ⊕ Fin ng) (v : Bool) :
    (Gate.toffoli (sigW a) (sigW b) (.inr (.inl j) : BW I ng O)).fn
        (st x (Function.update acc j v) y) =
      st x (Function.update acc j (xor v (Sum.elim x acc a && Sum.elim x acc b))) y := by
  simp only [Gate.fn, tofFun]
  by_cases ha : a = .inr j
  · rw [if_pos (Or.inl ((sigW_eq_anc_iff a j).2 ha))]
    subst ha
    simp [hj]
  by_cases hb : b = .inr j
  · rw [if_pos (Or.inr ((sigW_eq_anc_iff b j).2 hb))]
    subst hb
    simp [hj]
  rw [if_neg (by
    rintro (h | h)
    · exact ha ((sigW_eq_anc_iff a j).1 h)
    · exact hb ((sigW_eq_anc_iff b j).1 h)),
    st_anc, Function.update_self, st_sigW_update x acc y j v a ha,
    st_sigW_update x acc y j v b hb, update_st_anc, Function.update_idem]

lemma cnot_step (a : I ⊕ Fin ng) (v : Bool) :
    (Gate.cnot (sigW a) (.inr (.inl j) : BW I ng O)).fn (st x (Function.update acc j v) y) =
      st x (Function.update acc j (xor v (Sum.elim x acc a))) y := by
  simp only [Gate.fn, cnotFun]
  by_cases ha : a = .inr j
  · rw [if_pos ((sigW_eq_anc_iff a j).2 ha)]
    subst ha
    simp [hj]
  rw [if_neg (fun h => ha ((sigW_eq_anc_iff a j).1 h)), st_anc, Function.update_self,
    st_sigW_update x acc y j v a ha, update_st_anc, Function.update_idem]

omit hj in
lemma x_step (v : Bool) :
    (Gate.x (.inr (.inl j) : BW I ng O)).fn (st x (Function.update acc j v) y) =
      st x (Function.update acc j (xor v true)) y := by
  simp only [Gate.fn, xFun]
  rw [st_anc, Function.update_self, update_st_anc, Function.update_idem, Bool.xor_true]

end Step

lemma listFn_opt (c : Bool) (g : Gate (BW I ng O)) (z : Bits (BW I ng O)) :
    Circ.listFn (if c then [g] else []) z = if c then g.fn z else z := by
  cases c <;> rfl

lemma bool_anf (c₀ c₁ c₂ c₃ a b : Bool) :
    xor (xor (xor (xor false (c₃ && (a && b))) (c₁ && a)) (c₂ && b)) c₀ =
      xor (xor (xor c₀ (c₁ && a)) (c₂ && b)) (c₃ && (a && b)) := by
  revert c₀ c₁ c₂ c₃ a b; decide

/-- One compiled gate writes its value into its clean ancilla. -/
lemma listFn_gateGates (P : BProg I ng O) (x : Bits I) (acc : Bits (Fin ng)) (y : Bits O)
    (j : Fin ng) (hj : acc j = false) :
    Circ.listFn (P.gateGates j) (st x acc y) =
      st x (Function.update acc j ((P.gate j).eval (Sum.elim x acc))) y := by
  have h0 : st x acc y = st x (Function.update acc j false) y := by
    rw [← hj, Function.update_eq_self]
  rw [h0]
  unfold gateGates
  simp only [Circ.listFn_append, Function.comp_apply, listFn_opt]
  set g := P.gate j
  have e1 : (if g.c₃ then (Gate.toffoli (sigW g.a) (sigW g.b) (.inr (.inl j) : BW I ng O)).fn
      (st x (Function.update acc j false) y) else st x (Function.update acc j false) y) =
      st x (Function.update acc j (xor false (g.c₃ && (Sum.elim x acc g.a && Sum.elim x acc g.b))))
        y := by
    split_ifs with h
    · rw [tof_step x acc y j hj, h, Bool.true_and]
    · simp [h]
  rw [e1]
  have e2 : ∀ v, (if g.c₁ then (Gate.cnot (sigW g.a) (.inr (.inl j) : BW I ng O)).fn
      (st x (Function.update acc j v) y) else st x (Function.update acc j v) y) =
      st x (Function.update acc j (xor v (g.c₁ && Sum.elim x acc g.a))) y := by
    intro v
    split_ifs with h
    · rw [cnot_step x acc y j hj, h, Bool.true_and]
    · simp [h]
  rw [e2]
  have e3 : ∀ v, (if g.c₂ then (Gate.cnot (sigW g.b) (.inr (.inl j) : BW I ng O)).fn
      (st x (Function.update acc j v) y) else st x (Function.update acc j v) y) =
      st x (Function.update acc j (xor v (g.c₂ && Sum.elim x acc g.b))) y := by
    intro v
    split_ifs with h
    · rw [cnot_step x acc y j hj, h, Bool.true_and]
    · simp [h]
  rw [e3]
  have e4 : ∀ v, (if g.c₀ then (Gate.x (.inr (.inl j) : BW I ng O)).fn
      (st x (Function.update acc j v) y) else st x (Function.update acc j v) y) =
      st x (Function.update acc j (xor v g.c₀)) y := by
    intro v
    split_ifs with h
    · rw [x_step, h]
    · simp [h]
  rw [e4, BGate.eval, bool_anf]

lemma listFn_flatMap_gateGates (P : BProg I ng O) (x : Bits I) (y : Bits O) :
    ∀ (js : List (Fin ng)) (acc : Bits (Fin ng)), js.Nodup → (∀ j ∈ js, acc j = false) →
      Circ.listFn (js.flatMap P.gateGates) (st x acc y) = st x (P.runList x js acc) y := by
  intro js
  induction js with
  | nil => intro acc _ _; rfl
  | cons j js ih =>
    intro acc hnd hacc
    rw [List.flatMap_cons, Circ.listFn_append, Function.comp_apply,
      listFn_gateGates P x acc y j (hacc j List.mem_cons_self)]
    rw [List.nodup_cons] at hnd
    rw [ih _ hnd.2]
    · rfl
    · intro j' hj'
      have hne : j' ≠ j := fun h => hnd.1 (h ▸ hj')
      rw [Function.update_of_ne hne]
      exact hacc j' (List.mem_cons_of_mem _ hj')

/-- The forward pass computes all gate values into the clean ancillas. -/
lemma listFn_fwd (P : BProg I ng O) (x : Bits I) (y : Bits O) :
    Circ.listFn P.fwd (st x (fun _ => false) y) = st x (P.run x) y :=
  listFn_flatMap_gateGates P x y _ _ (List.nodup_finRange ng) (fun _ _ => rfl)

lemma listFn_copyList (P : BProg I ng O) (x : Bits I) (r : Bits (Fin ng)) :
    ∀ (l : List O) (y : Bits O), l.Nodup →
      Circ.listFn (l.map fun o => Gate.cnot (sigW (P.out o)) (.inr (.inr o) : BW I ng O))
        (st x r y) = st x r (fun o => if o ∈ l then xor (y o) (Sum.elim x r (P.out o)) else y o) := by
  intro l
  induction l with
  | nil => intro y _; simp
  | cons o l ih =>
    intro y hnd
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, Circ.listFn_cons, Function.comp_apply]
    have hstep : (Gate.cnot (sigW (P.out o)) (.inr (.inr o) : BW I ng O)).fn (st x r y) =
        st x r (Function.update y o (xor (y o) (Sum.elim x r (P.out o)))) := by
      simp only [Gate.fn, cnotFun]
      rw [if_neg (sigW_ne_out _ _), update_st_out, st_sigW]
      rfl
    rw [hstep, ih _ hnd.2]
    congr 1
    funext o'
    by_cases ho : o' = o
    · subst ho
      simp [hnd.1]
    · simp [Function.update_of_ne ho, ho]

lemma listFn_copyOut (P : BProg I ng O) (x : Bits I) (r : Bits (Fin ng)) (y : Bits O) :
    Circ.listFn P.copyOut (st x r y) = st x r (fun o => xor (y o) (Sum.elim x r (P.out o))) := by
  unfold copyOut
  rw [listFn_copyList P x r _ y Enum.nodup_elems]
  congr 1
  funext o
  simp [Enum.mem_elems o]

/-- **Correctness of the compilation**: on clean ancillas, the outputs are XOR-ed with the value
of the program and everything else is restored. -/
theorem listFn_compile (P : BProg I ng O) (x : Bits I) (y : Bits O) :
    Circ.listFn P.compile (st x (fun _ => false) y) =
      st x (fun _ => false) (fun o => xor (y o) (P.eval x o)) := by
  unfold compile
  rw [Circ.listFn_append, Circ.listFn_append, Function.comp_apply, Function.comp_apply,
    listFn_fwd, listFn_copyOut, ← listFn_fwd P x, Circ.listFn_reverse_apply]
  rfl

lemma st_decomp (z : Bits (BW I ng O)) :
    z = st (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr) := by
  funext w
  rcases w with i | j | o <;> rfl

/-- Correctness in terms of an arbitrary wire state with clean ancillas. -/
theorem listFn_compile' (P : BProg I ng O) (z : Bits (BW I ng O))
    (hz : ∀ j, z (.inr (.inl j)) = false) :
    Circ.listFn P.compile z =
      st (z ∘ Sum.inl) (fun _ => false)
        (fun o => xor (z (.inr (.inr o))) (P.eval (z ∘ Sum.inl) o)) := by
  have h : z = st (z ∘ Sum.inl) (fun _ => false) (z ∘ Sum.inr ∘ Sum.inr) := by
    conv_lhs => rw [st_decomp z]
    congr 1
    funext j
    exact hz j
  rw [h, listFn_compile]
  rfl

lemma classical_compile (P : BProg I ng O) : ∀ g ∈ P.compile, Circ.Classical g := by
  have hg : ∀ j, ∀ g ∈ P.gateGates j, Circ.Classical g := by
    intro j g hg
    unfold gateGates at hg
    simp only [List.mem_append] at hg
    rcases hg with ((h | h) | h) | h <;> (split_ifs at h <;> simp at h <;> subst h <;> trivial)
  have hf : ∀ g ∈ P.fwd, Circ.Classical g := by
    intro g h
    rcases List.mem_flatMap.1 h with ⟨j, _, hj⟩
    exact hg j g hj
  intro g h
  unfold compile at h
  simp only [List.mem_append, List.mem_reverse] at h
  rcases h with (h | h) | h
  · exact hf g h
  · unfold copyOut at h
    rcases List.mem_map.1 h with ⟨o, _, rfl⟩
    trivial
  · exact hf g h

/-- The compiled program as an operator. -/
theorem listOp_compile (P : BProg I ng O) :
    Circ.listOp P.compile = mono (Circ.listFn P.compile) fun _ => 1 :=
  Circ.listOp_classical _ P.classical_compile

lemma cost_gateGates (P : BProg I ng O) (j : Fin ng) :
    ((P.gateGates j).map Gate.cost).sum = if (P.gate j).c₃ then 1 else 0 := by
  unfold gateGates
  simp only [List.map_append, List.sum_append]
  split_ifs <;> simp [Gate.cost]

lemma cost_fwd (P : BProg I ng O) : (P.fwd.map Gate.cost).sum = P.andCount := by
  unfold fwd andCount
  rw [Circ.sum_map_flatMap]
  congr 1
  simp only [cost_gateGates]

/-- **Cost**: two Toffoli gates per nonlinear gate. -/
theorem cost_compile (P : BProg I ng O) : (P.compile.map Gate.cost).sum = 2 * P.andCount := by
  unfold compile
  simp only [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse, cost_fwd]
  have : (P.copyOut.map Gate.cost).sum = 0 := by
    unfold copyOut
    rw [List.map_map]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨o, -, rfl⟩ := List.mem_map.1 hx
      rfl
  omega

/-! ### The compilation on arbitrary ancillas -/

/-- The wires of the compilation other than the outputs. -/
def NotOut (w : BW I ng O) : Prop := ∀ o, w ≠ .inr (.inr o)

lemma frame_gateGates (P : BProg I ng O) (j : Fin ng) : Circ.Frame (P.gateGates j) NotOut := by
  intro g hg w hw o
  unfold gateGates at hg
  simp only [List.mem_append] at hg
  rcases hg with ((h | h) | h) | h <;> (split_ifs at h <;> simp at h <;> subst h <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    rcases hw with rfl | rfl | rfl <;> first | exact sigW_ne_out _ o | simp)

lemma frame_fwd (P : BProg I ng O) : Circ.Frame P.fwd NotOut := by
  intro g hg
  rcases List.mem_flatMap.1 hg with ⟨j, _, hj⟩
  exact frame_gateGates P j g hj

lemma st_decomp' (z : Bits (BW I ng O)) (u : I ⊕ Fin ng) :
    Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl) u = z (sigW u) := by
  cases u <;> rfl

/-- **The compilation on arbitrary ancillas**: inputs and ancillas are restored. -/
theorem listFn_compile_notOut (P : BProg I ng O) (z : Bits (BW I ng O)) (w : BW I ng O)
    (hw : NotOut w) : Circ.listFn P.compile z w = z w := by
  unfold compile
  rw [Circ.listFn_append, Circ.listFn_append, Function.comp_apply, Function.comp_apply]
  set z1 := Circ.listFn P.fwd z
  have h2 : ∀ v, NotOut v → Circ.listFn P.copyOut z1 v = z1 v := by
    intro v hv
    rw [st_decomp z1, listFn_copyOut]
    rcases v with i | j | o
    · rfl
    · rfl
    · exact absurd rfl (hv o)
  rw [Circ.listFn_congr_of_frame (frame_fwd P).reverse _ z1 h2 w hw, Circ.listFn_reverse_apply]

/-- **The compilation on arbitrary ancillas**: the outputs are XOR-ed with values depending only
on the inputs and the ancillas. -/
theorem listFn_compile_out (P : BProg I ng O) (z : Bits (BW I ng O)) (o : O) :
    Circ.listFn P.compile z (.inr (.inr o)) =
      xor (z (.inr (.inr o))) (Circ.listFn P.fwd z (sigW (P.out o))) := by
  unfold compile
  rw [Circ.listFn_append, Circ.listFn_append, Function.comp_apply, Function.comp_apply]
  set z1 := Circ.listFn P.fwd z with hz1
  have hno : ¬ NotOut (.inr (.inr o) : BW I ng O) := fun h => h o rfl
  have hc := listFn_copyOut P (z1 ∘ Sum.inl) (z1 ∘ Sum.inr ∘ Sum.inl) (z1 ∘ Sum.inr ∘ Sum.inr)
  rw [← st_decomp z1] at hc
  rw [Circ.listFn_apply_of_frame (frame_fwd P).reverse _ _ hno, hc]
  show xor (z1 (.inr (.inr o))) (Sum.elim (z1 ∘ Sum.inl) (z1 ∘ Sum.inr ∘ Sum.inl) (P.out o)) = _
  rw [st_decomp', hz1, Circ.listFn_apply_of_frame (frame_fwd P) _ _ hno]

/-- The values XOR-ed into the outputs depend only on the inputs and the ancillas. -/
lemma listFn_fwd_congr (P : BProg I ng O) (z z' : Bits (BW I ng O))
    (h : ∀ w, NotOut w → z w = z' w) (o : O) :
    Circ.listFn P.fwd z (sigW (P.out o)) = Circ.listFn P.fwd z' (sigW (P.out o)) :=
  Circ.listFn_congr_of_frame (frame_fwd P) z z' h _ (fun o' => sigW_ne_out _ o')

/-- On clean ancillas the XOR-ed values are the program's outputs. -/
lemma listFn_fwd_out_clean (P : BProg I ng O) (x : Bits I) (y : Bits O) (o : O) :
    Circ.listFn P.fwd (st x (fun _ => false) y) (sigW (P.out o)) = P.eval x o := by
  rw [listFn_fwd, st_sigW]
  rfl

/-- The length of the compilation. -/
lemma length_compile_le (P : BProg I ng O) : P.compile.length ≤ 8 * ng + Fintype.card O := by
  have hg : ∀ j, (P.gateGates j).length ≤ 4 := by
    intro j
    unfold gateGates
    simp only [List.length_append]
    split_ifs <;> simp
  have hf : P.fwd.length ≤ 4 * ng := by
    unfold fwd
    rw [List.length_flatMap]
    calc ((List.finRange ng).map fun j => (P.gateGates j).length).sum
        ≤ ((List.finRange ng).map fun _ => 4).sum := List.sum_le_sum (fun j _ => hg j)
      _ = 4 * ng := by simp [mul_comm]
  have hc : P.copyOut.length = Fintype.card O := by
    unfold copyOut
    rw [List.length_map, Enum.length_elems]
  unfold compile
  simp only [List.length_append, List.length_reverse, hc]
  omega

end BProg

end Graded
