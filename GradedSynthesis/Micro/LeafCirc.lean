import GradedSynthesis.Micro.InterpB
import GradedSynthesis.Semantics.Control
import GradedSynthesis.Semantics.Elementary
import GradedSynthesis.Phys.OpAlg
import GradedSynthesis.GNode.Basic
import GradedSynthesis.Precision.Selection

/-!
# The leaf program as one elementary circuit with forward, adjoint and disabled modes

The persistent wires are two mode wires, the program register of `K` bits and the leaf wires
(address, flag, data). The temporaries are the interpreter's scratch, a forward enable, an adjoint
enable and one ancilla for the controlled gates. The gate list `leafG P`:

1. `enG`: the enables `e_f = μ₀ ∧ ¬μ₁` and `e_a = ¬μ₀ ∧ μ₁` are computed from the mode;
2. the address Hadamards, **always applied**;
3. the decoder (`decCP P`), uncontrolled: it XORs the decoded tuple into clean outputs;
4. the data operation controlled by `e_f` (`cFwd`) and its adjoint controlled by `e_a` (`cAdj`).
   Only the copy of the flag test and the gates after it are controlled; the flag test's own
   computation and uncomputation run unconditionally;
5. the decoder again (erasing the tuple), the address Hadamards, and `enG` again.

Forward mode gives the interpreter `H·D·Op·D·H`, adjoint mode `H·D·Op†·D·H`, which is its exact
adjoint since `H` and `D` are self-inverse and self-adjoint, and the disabled modes give
`H·D·D·H = 1`. With the interpreter's action on a clean scratch (`Micro.listOp_ipLP_Emb`) the list
implements `modeSelect (csemG Lk)` on the clean embedding (`listOp_leafG_mul_bemb`): every
program string, well formed or not, both flag values and every persistent input.

`leafCirc` rewrites the list in the elementary gate set (`Circ.legal`) and relabels its wires to
`(Fin 2 ⊕ (Fin K ⊕ QL)) ⊕ Fin tL`. `implements_leafCirc`, `elem_leafCirc` and the counts
`opCount_leafCirc_le`, `tofCount_leafCirc_le` give the elementary implementation; for the
decoder with seven remainder bits it implements `modeSelect (Micro.csemLB 7 bexp m K)`
(`implements_leafCircB`).
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

/-! ### Generic facts on gate lists -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma Circ.Classical.op_mul_self {g : Gate ι} (hg : Circ.Classical g) : g.op * g.op = 1 := by
  rw [Gate.op_eq_mono g hg.isH, mono_mul_mono]
  have : (g.fn ∘ g.fn) = id := funext fun x => g.fn_involutive x
  rw [this]
  simp only [hg.ph, mul_one]
  exact mono_id_one

/-- A reversed list of self-inverse gates undoes the list. -/
lemma listOp_reverse_mul {gs : List (Gate ι)} (h : ∀ g ∈ gs, g.op * g.op = 1) :
    Circ.listOp gs.reverse * Circ.listOp gs = 1 := by
  induction gs with
  | nil => simp [Circ.listOp]
  | cons g gs ih =>
    rw [List.reverse_cons, Circ.listOp_append]
    show Circ.listOp [g] * Circ.listOp gs.reverse * (Circ.listOp gs * g.op) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Circ.listOp gs.reverse),
      ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')), Matrix.one_mul]
    simp [Circ.listOp, h g List.mem_cons_self]

/-- A unitary squaring to the identity is self-adjoint. -/
lemma conjTranspose_eq_of_mul_self {M : Op ι} (hM : M ∈ Matrix.unitaryGroup (Bits ι) ℂ)
    (h : M * M = 1) : Mᴴ = M := by
  have hU : Mᴴ * M = 1 := (Matrix.mem_unitaryGroup_iff').1 hM
  calc Mᴴ = Mᴴ * (M * M) := by rw [h, Matrix.mul_one]
    _ = Mᴴ * M * M := by rw [Matrix.mul_assoc]
    _ = M := by rw [hU, Matrix.one_mul]

/-- A gate list of classical gates on a basis embedding. -/
lemma listOp_classical_mul_bemb_comp {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g)
    {κ : Type*} (f : κ → Bits ι) :
    Circ.listOp gs * bemb f = bemb (Circ.listFn gs ∘ f) := by
  rw [Circ.listOp_eq_mono _ (fun g hg => (h g hg).isH), bemb, mono_mul_mono]
  simp only [Circ.listPh_classical _ h, mul_one]
  rfl

/-- A projector on a wire whose value is constant on a basis embedding. -/
lemma proj_mul_bemb_of_const (v : ι) (b c : Bool) {κ : Type*} (f : κ → Bits ι)
    (hf : ∀ x, f x v = c) : Circ.proj v b * bemb f = if c = b then bemb f else 0 := by
  unfold Circ.proj bemb
  rw [mono_mul_mono]
  ext z x
  simp only [mono_apply, Function.comp_apply, id, hf, mul_one]
  split_ifs <;> simp_all

/-- Lifting from a left summand past a basis embedding with a fixed right part. -/
lemma liftOp_inl_mul_bemb {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Op α) (c : Bits β) :
    liftOp (Sum.inl : α → α ⊕ β) X * bemb (fun x : Bits α => Sum.elim x c) =
      bemb (fun x : Bits α => Sum.elim x c) * X := by
  have e : (fun x : Bits α => Sum.elim x c) =
      fun x => Function.extend Sum.inl x (Sum.elim (fun _ => false) c) := by
    funext x v
    rcases v with a | b
    · exact (Sum.inl_injective.extend_apply x _ a).symm
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)]
      rfl
  rw [e]
  exact Micro.liftOp_mul_bemb_extend Sum.inl_injective X _

/-- Lifting from a right summand past a basis embedding with a fixed left part. -/
lemma liftOp_inr_mul_bemb {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Op β) (c : Bits α) :
    liftOp (Sum.inr : β → α ⊕ β) X * bemb (fun y : Bits β => Sum.elim c y) =
      bemb (fun y : Bits β => Sum.elim c y) * X := by
  have e : (fun y : Bits β => Sum.elim c y) =
      fun y => Function.extend Sum.inr y (Sum.elim c (fun _ => false)) := by
    funext y v
    rcases v with a | b
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨b, hb⟩; cases hb)]
      rfl
    · exact (Sum.inr_injective.extend_apply y _ b).symm
  rw [e]
  exact Micro.liftOp_mul_bemb_extend Sum.inr_injective X _

/-- **A controlled gate list on a basis embedding** with a clean ancilla and a constant control
value: the gate list when the control is set, the identity otherwise. -/
lemma listOp_ctrlList_mul_bemb {c q : ι} (gs : List (Gate ι)) (hc : ∀ g ∈ gs, c ∉ g.wires)
    (hq : ∀ g ∈ gs, q ∉ g.wires) (hnd : ∀ g ∈ gs, g.wires.Nodup) (hcq : c ≠ q) {κ : Type*}
    (f : κ → Bits ι) (hfq : ∀ x, f x q = false) (b : Bool) (hfc : ∀ x, f x c = b) :
    Circ.listOp (ctrlList c q gs) * bemb f =
      if b then Circ.listOp gs * bemb f else bemb f := by
  have h1 : bemb f = Circ.proj q false * bemb f := by
    rw [proj_mul_bemb_of_const q false false f hfq, if_pos rfl]
  rw [h1, ← Matrix.mul_assoc, listOp_ctrlList gs hc hq hnd hcq, Matrix.mul_assoc, ← h1]
  unfold ctrlOp
  rw [Matrix.add_mul, Matrix.mul_assoc, proj_mul_bemb_of_const c false b f hfc,
    ← Matrix.mul_assoc, proj_comm_listOp gs hc true, Matrix.mul_assoc,
    proj_mul_bemb_of_const c true b f hfc]
  cases b <;> simp

/-- The compiled program is an involution on every input. -/
lemma BProg.listFn_compile_involutive {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    [DecidableEq O] [Enum O] {ng : ℕ} (P : BProg I ng O) : Function.Involutive (Circ.listFn P.compile) := by
  intro z
  funext w
  by_cases hw : BProg.NotOut w
  · rw [BProg.listFn_compile_notOut _ _ _ hw, BProg.listFn_compile_notOut _ _ _ hw]
  · simp only [BProg.NotOut, not_forall, not_not] at hw
    obtain ⟨o, rfl⟩ := hw
    have hc : Circ.listFn P.fwd (Circ.listFn P.compile z) (BProg.sigW (P.out o)) =
        Circ.listFn P.fwd z (BProg.sigW (P.out o)) :=
      BProg.listFn_fwd_congr P _ _ (fun v hv => BProg.listFn_compile_notOut P z v hv) o
    rw [BProg.listFn_compile_out P (Circ.listFn P.compile z), hc, BProg.listFn_compile_out P z]
    simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- The compiled program squares to the identity. -/
lemma BProg.listOp_compile_mul_self {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    [DecidableEq O] [Enum O] {ng : ℕ} (P : BProg I ng O) :
    Circ.listOp P.compile * Circ.listOp P.compile = 1 := by
  have hc := BProg.classical_compile P
  rw [Circ.listOp_eq_mono _ (fun g hg => (hc g hg).isH), mono_mul_mono]
  simp only [Circ.listPh_classical _ hc, mul_one]
  have : (Circ.listFn P.compile ∘ Circ.listFn P.compile) = id :=
    funext (BProg.listFn_compile_involutive P)
  rw [this]
  exact mono_id_one

lemma BProg.nodup_copyOut {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Enum O] {ng : ℕ} (P : BProg I ng O) : ∀ g ∈ P.copyOut, g.wires.Nodup := by
  intro g hg
  simp only [BProg.copyOut, List.mem_map] at hg
  obtain ⟨o, -, rfl⟩ := hg
  simp only [Gate.wires, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true]
  rcases P.out o with i | j <;> simp [BProg.sigW]

lemma BProg.classical_fwd {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Enum O]
    {ng : ℕ} (P : BProg I ng O) : ∀ g ∈ P.fwd, Circ.Classical g :=
  fun g hg => BProg.classical_compile P g (by
    unfold BProg.compile; exact List.mem_append_left _ (List.mem_append_left _ hg))

lemma BProg.classical_copyOut {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    [DecidableEq O] [Enum O] {ng : ℕ} (P : BProg I ng O) : ∀ g ∈ P.copyOut, Circ.Classical g :=
  fun g hg => BProg.classical_compile P g (by
    unfold BProg.compile; exact List.mem_append_left _ (List.mem_append_right _ hg))

lemma BProg.length_fwd_le {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    [DecidableEq O] [Enum O] {ng : ℕ} (P : BProg I ng O) : P.fwd.length ≤ 4 * ng := by
  have hg : ∀ j, (P.gateGates j).length ≤ 4 := by
    intro j
    unfold BProg.gateGates
    simp only [List.length_append]
    split_ifs <;> simp
  unfold BProg.fwd
  rw [List.length_flatMap]
  calc ((List.finRange ng).map fun j => (P.gateGates j).length).sum
      ≤ ((List.finRange ng).map fun _ => 4).sum := List.sum_le_sum (fun j _ => hg j)
    _ = 4 * ng := by simp [mul_comm]

omit [Fintype ι] in
lemma tofFun_apply_target {a b t : ι} (ha : a ≠ t) (hb : b ≠ t) (x : Bits ι) :
    tofFun a b t x t = xor (x t) (x a && x b) := by
  unfold tofFun
  rw [if_neg (by rintro (h | h) <;> contradiction), Function.update_self]

omit [Fintype ι] in
lemma tofFun_apply_ne {a b t v : ι} (hv : v ≠ t) (x : Bits ι) : tofFun a b t x v = x v := by
  unfold tofFun
  split_ifs
  · rfl
  · rw [Function.update_of_ne hv]

omit [Fintype ι] in
lemma cnotFun_apply_target {c t : ι} (hc : c ≠ t) (x : Bits ι) :
    cnotFun c t x t = xor (x t) (x c) := by
  unfold cnotFun
  rw [if_neg hc, Function.update_self]

omit [Fintype ι] in
lemma cnotFun_apply_ne {c t v : ι} (hv : v ≠ t) (x : Bits ι) : cnotFun c t x v = x v := by
  unfold cnotFun
  split_ifs
  · rfl
  · rw [Function.update_of_ne hv]

/-- Intertwining relations compose along appended gate lists. -/
lemma listOp_append_intertwine {κ : Type*} [Fintype κ] {gs hs : List (Gate ι)}
    {G : Matrix (Bits ι) κ ℂ} {X Y : Matrix κ κ ℂ} (h1 : Circ.listOp gs * G = G * X)
    (h2 : Circ.listOp hs * G = G * Y) : Circ.listOp (gs ++ hs) * G = G * (Y * X) := by
  rw [Circ.listOp_append, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc]

lemma BProg.length_copyOut {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    [DecidableEq O] [Enum O] {ng : ℕ} (P : BProg I ng O) : P.copyOut.length = Fintype.card O := by
  unfold BProg.copyOut
  rw [List.length_map, Enum.length_elems]

end Generic

namespace Micro

open SLP S1

/-! ### The pieces of the data operation -/

section Pieces

variable {bexp m K : ℕ}

variable (bexp m K) in
/-- The flag test's computation, on the interpreter wires. -/
noncomputable def fwdF : List (Gate (IWm bexp m K)) := (flagP bexp).fwd.map (Gate.map φF)

variable (bexp m K) in
/-- The copy of the flag test into the flag. -/
noncomputable def copyF : List (Gate (IWm bexp m K)) := (flagP bexp).copyOut.map (Gate.map φF)

variable (bexp m K) in
/-- The data operation after the flag test: flip the flag, `x ⊕= k`, `x ⊕= i`, `S`, `Z`. -/
noncomputable def restOp : List (Gate (IWm bexp m K)) :=
  [Gate.x flagW] ++ Circ.cxReg kW dataW ++ Circ.cxReg iW dataW ++ [Gate.s partW, Gate.z osW]

lemma flC_eq : flC bexp m K = fwdF bexp m K ++ copyF bexp m K ++ (fwdF bexp m K).reverse := by
  unfold flC BProg.compile fwdF copyF
  simp only [List.map_append, List.map_reverse]

lemma dataOp_eq : dataOp bexp m K = flC bexp m K ++ restOp bexp m K := by
  unfold dataOp dataCl restOp
  simp only [List.append_assoc, List.cons_append, List.nil_append]

lemma classical_fwdF : ∀ g ∈ fwdF bexp m K, Circ.Classical g := by
  intro g hg
  simp only [fwdF, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have := BProg.classical_fwd _ g₀ hg₀
  cases g₀ <;> trivial

lemma classical_copyF : ∀ g ∈ copyF bexp m K, Circ.Classical g := by
  intro g hg
  simp only [copyF, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have := BProg.classical_copyOut _ g₀ hg₀
  cases g₀ <;> trivial

lemma listOp_fwdF_rev :
    Circ.listOp (fwdF bexp m K).reverse * Circ.listOp (fwdF bexp m K) = 1 :=
  listOp_reverse_mul fun g hg => (classical_fwdF g hg).op_mul_self

lemma listOp_fwdF_rev_eq :
    Circ.listOp (fwdF bexp m K).reverse = (Circ.listOp (fwdF bexp m K))ᴴ := by
  have hU := (Matrix.mem_unitaryGroup_iff').1 (Layout.listOp_mem_unitaryGroup (fwdF bexp m K))
  have h := listOp_fwdF_rev (bexp := bexp) (m := m) (K := K)
  have h' : Circ.listOp (fwdF bexp m K) * Circ.listOp (fwdF bexp m K).reverse = 1 :=
    mul_eq_one_comm.1 h
  calc Circ.listOp (fwdF bexp m K).reverse
      = (Circ.listOp (fwdF bexp m K))ᴴ * Circ.listOp (fwdF bexp m K) *
          Circ.listOp (fwdF bexp m K).reverse := by
        rw [star_eq_conjTranspose] at hU; rw [hU, Matrix.one_mul]
    _ = (Circ.listOp (fwdF bexp m K))ᴴ := by rw [Matrix.mul_assoc, h', Matrix.mul_one]

lemma listOp_copyF_conjTranspose :
    (Circ.listOp (copyF bexp m K))ᴴ = Circ.listOp (copyF bexp m K) := by
  have hcopy : copyF bexp m K =
      [Gate.map φF (Gate.cnot (BProg.sigW ((flagP bexp).out ())) (.inr (.inr ())))] := by
    unfold copyF BProg.copyOut
    rw [Enum.elems_eq]
    rfl
  rw [hcopy]
  simp only [Circ.listOp, Matrix.one_mul]
  apply conjTranspose_eq_of_mul_self (Gate.op_mem_unitaryGroup _)
  exact Circ.Classical.op_mul_self (by trivial)

/-- The flag test is `F† C F`. -/
lemma listOp_flC :
    Circ.listOp (flC bexp m K) = (Circ.listOp (fwdF bexp m K))ᴴ * Circ.listOp (copyF bexp m K) *
      Circ.listOp (fwdF bexp m K) := by
  rw [flC_eq, Circ.listOp_append, Circ.listOp_append, listOp_fwdF_rev_eq, Matrix.mul_assoc]

/-- The flag test is self-adjoint. -/
lemma listOp_flC_conjTranspose :
    (Circ.listOp (flC bexp m K))ᴴ = Circ.listOp (flC bexp m K) := by
  rw [listOp_flC, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    listOp_copyF_conjTranspose, Matrix.mul_assoc]

lemma nodup_restOp : ∀ g ∈ restOp bexp m K, g.wires.Nodup := by
  intro g hg
  simp only [restOp, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((h | h) | h) | h | h
  · subst h; simp [Gate.wires]
  · simp only [Circ.cxReg, List.mem_map, List.mem_finRange, true_and] at h
    obtain ⟨b, ⟨a, rfl⟩, rfl⟩ := h
    simp [Circ.cnotOf, Gate.wires, kW, dOutW, dataW, qW]
  · simp only [Circ.cxReg, List.mem_map, List.mem_finRange, true_and] at h
    obtain ⟨b, ⟨a, rfl⟩, rfl⟩ := h
    simp [Circ.cnotOf, Gate.wires, iW, dOutW, dataW, qW]
  · subst h; simp [Gate.wires]
  · subst h; simp [Gate.wires]

lemma nodup_adjL_restOp : ∀ g ∈ adjL (restOp bexp m K), g.wires.Nodup := by
  intro g hg
  simp only [adjL, List.mem_reverse, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  rw [wires_adjG]
  exact nodup_restOp g₀ hg₀

lemma nodup_copyF : ∀ g ∈ copyF bexp m K, g.wires.Nodup := by
  intro g hg
  simp only [copyF, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  rw [wires_map]
  exact (BProg.nodup_copyOut _ g₀ hg₀).map φF_injective

end Pieces

/-! ### The controlled middle on the interpreter wires and the enables -/

section Middle

variable (bexp m K : ℕ)

/-- The interpreter wires with the forward enable, the adjoint enable and the ancilla. -/
abbrev IWE := IWm bexp m K ⊕ Fin 3

variable {bexp m K}

/-- The forward enable. -/
def efE : IWE bexp m K := .inr 0
/-- The adjoint enable. -/
def eaE : IWE bexp m K := .inr 1
/-- The ancilla of the controlled gates. -/
def anE : IWE bexp m K := .inr 2

/-- Gates of the interpreter wires. -/
def liftL (gs : List (Gate (IWm bexp m K))) : List (Gate (IWE bexp m K)) :=
  gs.map (Gate.map Sum.inl)

variable (bexp m K) in
/-- **The data operation controlled by the forward enable.** Only the copy of the flag test and
the gates after it are controlled. -/
noncomputable def cFwd : List (Gate (IWE bexp m K)) :=
  liftL (fwdF bexp m K) ++ ctrlList efE anE (liftL (copyF bexp m K)) ++
    liftL (fwdF bexp m K).reverse ++ ctrlList efE anE (liftL (restOp bexp m K))

variable (bexp m K) in
/-- **The adjoint data operation controlled by the adjoint enable.** -/
noncomputable def cAdj : List (Gate (IWE bexp m K)) :=
  ctrlList eaE anE (liftL (adjL (restOp bexp m K))) ++ liftL (fwdF bexp m K) ++
    ctrlList eaE anE (liftL (copyF bexp m K)) ++ liftL (fwdF bexp m K).reverse

/-- **The controlled middle**: Hadamards, decoder, the two controlled data operations, decoder,
Hadamards. -/
noncomputable def midE (P : BProg (Fin (K + m)) (nD bexp m K) (DecO bexp)) :
    List (Gate (IWE bexp m K)) :=
  liftL (hA bexp m K) ++ liftL (decCP P) ++ cFwd bexp m K ++ cAdj bexp m K ++ liftL (decCP P) ++
    liftL (hA bexp m K)

/-- The enable and ancilla values: forward enable `f`, adjoint enable `a`, clean ancilla. -/
def cfg (f a : Bool) : Bits (Fin 3) := fun k => if k = 0 then f else if k = 1 then a else false

/-- The embedding of the interpreter wires with enables `c`. -/
noncomputable def GE (c : Bits (Fin 3)) : Matrix (Bits (IWE bexp m K)) (Bits (IWm bexp m K)) ℂ :=
  bemb fun x => Sum.elim x c

lemma listOp_liftL (gs : List (Gate (IWm bexp m K))) :
    Circ.listOp (liftL gs) = liftOp Sum.inl (Circ.listOp gs) :=
  Circ.listOp_map Sum.inl_injective gs

lemma listOp_liftL_GE (gs : List (Gate (IWm bexp m K))) (c : Bits (Fin 3)) :
    Circ.listOp (liftL gs) * GE c = GE c * Circ.listOp gs := by
  rw [listOp_liftL, GE]
  exact liftOp_inl_mul_bemb _ c

lemma wires_liftL {gs : List (Gate (IWm bexp m K))} {g : Gate (IWE bexp m K)}
    (hg : g ∈ liftL gs) (k : Fin 3) : (Sum.inr k : IWE bexp m K) ∉ g.wires := by
  simp only [liftL, List.mem_map] at hg
  obtain ⟨g₀, -, rfl⟩ := hg
  rw [wires_map]
  simp

lemma nodup_liftL {gs : List (Gate (IWm bexp m K))} (h : ∀ g ∈ gs, g.wires.Nodup) :
    ∀ g ∈ liftL gs, g.wires.Nodup := by
  intro g hg
  simp only [liftL, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  rw [wires_map]
  exact (h g₀ hg₀).map Sum.inl_injective

/-- A controlled list of interpreter gates on the embedding with enables `c`. -/
lemma listOp_ctrl_GE (e : IWE bexp m K) (k : Fin 3) (he : e = .inr k) (hk : k ≠ 2)
    (gs : List (Gate (IWm bexp m K))) (hnd : ∀ g ∈ gs, g.wires.Nodup) (c : Bits (Fin 3))
    (hc : c 2 = false) :
    Circ.listOp (ctrlList e anE (liftL gs)) * GE c =
      GE c * (if c k then Circ.listOp gs else 1) := by
  subst he
  have h := listOp_ctrlList_mul_bemb (c := (Sum.inr k : IWE bexp m K)) (q := anE) (liftL gs)
    (fun g hg => wires_liftL hg k) (fun g hg => wires_liftL hg 2) (nodup_liftL hnd)
    (by simp [anE, hk]) (fun x : Bits (IWm bexp m K) => Sum.elim x c) (fun _ => hc) (c k)
    (fun _ => rfl)
  rw [GE, h]
  split_ifs
  · rw [← GE, listOp_liftL_GE]
  · rw [Matrix.mul_one]

/-- **The forward controlled data operation**: the data operation when the forward enable is set,
the identity otherwise. -/
lemma listOp_cFwd_GE (c : Bits (Fin 3)) (hc : c 2 = false) :
    Circ.listOp (cFwd bexp m K) * GE c =
      GE c * (if c 0 then Circ.listOp (dataOp bexp m K) else 1) := by
  unfold cFwd
  have h := listOp_append_intertwine (listOp_append_intertwine (listOp_append_intertwine
    (listOp_liftL_GE (fwdF bexp m K) c)
    (listOp_ctrl_GE efE 0 rfl (by decide) _ nodup_copyF c hc))
    (listOp_liftL_GE (fwdF bexp m K).reverse c))
    (listOp_ctrl_GE efE 0 rfl (by decide) _ nodup_restOp c hc)
  rw [h]
  congr 1
  cases c 0
  · simp only [Bool.false_eq_true, if_false, Matrix.one_mul]
    exact listOp_fwdF_rev
  · simp only [if_true]
    rw [dataOp_eq, Circ.listOp_append, flC_eq, Circ.listOp_append, Circ.listOp_append]

/-- **The adjoint controlled data operation**: the adjoint of the data operation when the adjoint
enable is set, the identity otherwise. -/
lemma listOp_cAdj_GE (c : Bits (Fin 3)) (hc : c 2 = false) :
    Circ.listOp (cAdj bexp m K) * GE c =
      GE c * (if c 1 then (Circ.listOp (dataOp bexp m K))ᴴ else 1) := by
  unfold cAdj
  have h := listOp_append_intertwine (listOp_append_intertwine (listOp_append_intertwine
    (listOp_ctrl_GE eaE 1 rfl (by decide) _ nodup_adjL_restOp c hc)
    (listOp_liftL_GE (fwdF bexp m K) c))
    (listOp_ctrl_GE eaE 1 rfl (by decide) _ nodup_copyF c hc))
    (listOp_liftL_GE (fwdF bexp m K).reverse c)
  rw [h]
  congr 1
  cases c 1
  · simp only [Bool.false_eq_true, if_false, Matrix.one_mul, Matrix.mul_one]
    exact listOp_fwdF_rev
  · simp only [if_true]
    rw [dataOp_eq, Circ.listOp_append, conjTranspose_mul, listOp_flC_conjTranspose, listOp_flC,
      listOp_adjL, listOp_fwdF_rev_eq]
    simp only [Matrix.mul_assoc]

/-! #### The Hadamards and the decoder are self-inverse and self-adjoint -/

lemma listOp_hA_mul_self :
    Circ.listOp (hA bexp m K) * Circ.listOp (hA bexp m K) = 1 := by
  rw [listOp_hA, ← liftOp_mul qW_injective, ← liftOp_mul Prog.eL.injective, Node.HcG_mul_self,
    liftOp_one Prog.eL.injective, liftOp_one qW_injective]

lemma listOp_hA_conjTranspose : (Circ.listOp (hA bexp m K))ᴴ = Circ.listOp (hA bexp m K) := by
  rw [listOp_hA, ← liftOp_conjTranspose qW_injective, ← liftOp_conjTranspose Prog.eL.injective,
    Node.HcG_conjTranspose]

variable (P : BProg (Fin (K + m)) (nD bexp m K) (DecO bexp))

lemma listOp_decCP_mul_self : Circ.listOp (decCP P) * Circ.listOp (decCP P) = 1 := by
  unfold decCP
  rw [Circ.listOp_map φD_injective, ← liftOp_mul φD_injective, BProg.listOp_compile_mul_self,
    liftOp_one φD_injective]

lemma listOp_decCP_conjTranspose : (Circ.listOp (decCP P))ᴴ = Circ.listOp (decCP P) :=
  conjTranspose_eq_of_mul_self (Layout.listOp_mem_unitaryGroup _) (listOp_decCP_mul_self P)

/-- The listed product of the controlled middle. -/
lemma listOp_midE_GE (c : Bits (Fin 3)) (hc : c 2 = false) :
    Circ.listOp (midE P) * GE c =
      GE c * (Circ.listOp (hA bexp m K) * (Circ.listOp (decCP P) *
        ((if c 1 then (Circ.listOp (dataOp bexp m K))ᴴ else 1) *
          ((if c 0 then Circ.listOp (dataOp bexp m K) else 1) *
            (Circ.listOp (decCP P) * Circ.listOp (hA bexp m K)))))) := by
  unfold midE
  exact listOp_append_intertwine (listOp_append_intertwine (listOp_append_intertwine
    (listOp_append_intertwine (listOp_append_intertwine (listOp_liftL_GE _ c)
    (listOp_liftL_GE _ c)) (listOp_cFwd_GE c hc)) (listOp_cAdj_GE c hc))
    (listOp_liftL_GE _ c)) (listOp_liftL_GE _ c)

/-- The enables of a mode: forward `μ₀ ∧ ¬μ₁`, adjoint `¬μ₀ ∧ μ₁`, clean ancilla. -/
def cfgOf (μ : Bits (Fin 2)) : Bits (Fin 3) := cfg (μ 0 && !μ 1) (!μ 0 && μ 1)

lemma listOp_ipLP_eq :
    Circ.listOp (ipLP P) = Circ.listOp (hA bexp m K) * (Circ.listOp (decCP P) *
      (Circ.listOp (dataOp bexp m K) * (Circ.listOp (decCP P) * Circ.listOp (hA bexp m K)))) := by
  unfold ipLP midLP
  simp only [Circ.listOp_append, Matrix.mul_assoc]

/-- **The controlled middle in every mode**: the interpreter, its adjoint, or the identity. -/
theorem listOp_midE_mode (μ : Bits (Fin 2)) :
    Circ.listOp (midE P) * GE (cfgOf μ) = GE (cfgOf μ) * modeOp (Circ.listOp (ipLP P)) μ := by
  rw [listOp_midE_GE P (cfgOf μ) rfl]
  congr 1
  have h0 : cfgOf μ 0 = (μ 0 && !μ 1) := rfl
  have h1 : cfgOf μ 1 = (!μ 0 && μ 1) := rfl
  rw [h0, h1]
  unfold modeOp
  rcases h0' : μ 0 <;> rcases h1' : μ 1 <;>
    simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      Bool.true_eq_false, and_false, and_self, if_false, if_true, Matrix.one_mul, and_true]
  · rw [← Matrix.mul_assoc (Circ.listOp (decCP P)), listOp_decCP_mul_self, Matrix.one_mul,
      listOp_hA_mul_self]
  · rw [listOp_ipLP_eq]
    simp only [conjTranspose_mul, listOp_hA_conjTranspose, listOp_decCP_conjTranspose,
      Matrix.mul_assoc]
  · rw [listOp_ipLP_eq]
  · rw [← Matrix.mul_assoc (Circ.listOp (decCP P)), listOp_decCP_mul_self, Matrix.one_mul,
      listOp_hA_mul_self]

variable {P} {Lk : Bits (Fin K) → Bits (Fin m) → LSt}

/-- **The interpreter in every mode on a clean scratch.** -/
theorem modeOp_ipLP_Emb (hP : ∀ p a, P.eval (decIn m K p a) = decOut bexp (Lk p a))
    (μ : Bits (Fin 2)) (p : Bits (Fin K)) :
    modeOp (Circ.listOp (ipLP P)) μ * Emb p (scrY fun _ => false) =
      Emb p (scrY fun _ => false) * modeOp (csemG Lk p) μ := by
  have h := listOp_ipLP_Emb hP p
  have hE : (Emb (bexp := bexp) (m := m) p (scrY fun _ => false))ᴴ *
      Emb (bexp := bexp) (m := m) p (scrY fun _ => false) = 1 := by
    unfold Emb
    exact conjTranspose_bemb_mul_bemb (asm_injective p _)
  unfold modeOp
  split_ifs
  · exact h
  · exact Layout.conjTranspose_intertwine (Layout.listOp_mem_unitaryGroup _) hE h
  · rw [Matrix.one_mul, Matrix.mul_one]

end Middle

/-! ### The whole list on the mode, interpreter and enable wires -/

section Whole

variable (bexp m K : ℕ)

/-- The wires of the leaf circuit: mode ⊕ (interpreter ⊕ enables and ancilla). -/
abbrev XW := Fin 2 ⊕ IWE bexp m K

variable {bexp m K}

/-- **The enables from the mode**: `e_f ⊕= μ₀ ∧ ¬μ₁` (`μ₀ ∧ μ₁`, then `⊕ μ₀`) and
`e_a ⊕= ¬μ₀ ∧ μ₁`. The mode wires are only controls. -/
def enG : List (Gate (XW bexp m K)) :=
  [Gate.toffoli (.inl 0) (.inl 1) (.inr efE), Gate.cnot (.inl 0) (.inr efE),
    Gate.toffoli (.inl 0) (.inl 1) (.inr eaE), Gate.cnot (.inl 1) (.inr eaE)]

lemma classical_enG : ∀ g ∈ (enG : List (Gate (XW bexp m K))), Circ.Classical g := by
  intro g hg
  simp only [enG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> trivial

lemma listFn_enG (μ : Bits (Fin 2)) (x : Bits (IWm bexp m K)) (f a : Bool) :
    Circ.listFn (enG : List (Gate (XW bexp m K))) (Sum.elim μ (Sum.elim x (cfg f a))) =
      Sum.elim μ (Sum.elim x (cfg (xor f (μ 0 && !μ 1)) (xor a (!μ 0 && μ 1)))) := by
  set z : Bits (XW bexp m K) := Sum.elim μ (Sum.elim x (cfg f a)) with hz
  have hfn : Circ.listFn (enG : List (Gate (XW bexp m K))) z =
      cnotFun (.inl 1) (.inr eaE) (tofFun (.inl 0) (.inl 1) (.inr eaE)
        (cnotFun (.inl 0) (.inr efE) (tofFun (.inl 0) (.inl 1) (.inr efE) z))) := rfl
  have n1 : ∀ i : Fin 2, (Sum.inl i : XW bexp m K) ≠ .inr efE := fun i h => by cases h
  have n2 : ∀ i : Fin 2, (Sum.inl i : XW bexp m K) ≠ .inr eaE := fun i h => by cases h
  have nfa : (Sum.inr efE : XW bexp m K) ≠ .inr eaE := by simp [efE, eaE]
  rw [hfn]
  funext v
  rcases v with i | w | k
  · rw [cnotFun_apply_ne (n2 i), tofFun_apply_ne (n2 i), cnotFun_apply_ne (n1 i),
      tofFun_apply_ne (n1 i)]
    rfl
  · have h1 : (Sum.inr (Sum.inl w) : XW bexp m K) ≠ .inr efE := by simp [efE]
    have h2 : (Sum.inr (Sum.inl w) : XW bexp m K) ≠ .inr eaE := by simp [eaE]
    rw [cnotFun_apply_ne h2, tofFun_apply_ne h2, cnotFun_apply_ne h1, tofFun_apply_ne h1]
    rfl
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · show _ = cfg (xor f (μ 0 && !μ 1)) (xor a (!μ 0 && μ 1)) 0
      rw [show (Sum.inr (Sum.inr 0) : XW bexp m K) = .inr efE from rfl,
        cnotFun_apply_ne nfa, tofFun_apply_ne nfa, cnotFun_apply_target (n1 0),
        tofFun_apply_target (n1 0) (n1 1), tofFun_apply_ne (n1 0)]
      simp only [hz, Sum.elim_inl, Sum.elim_inr, efE, cfg]
      cases μ 0 <;> cases μ 1 <;> cases f <;> rfl
    · show _ = cfg (xor f (μ 0 && !μ 1)) (xor a (!μ 0 && μ 1)) 1
      rw [show (Sum.inr (Sum.inr 1) : XW bexp m K) = .inr eaE from rfl,
        cnotFun_apply_target (n2 1), tofFun_apply_target (n2 0) (n2 1), tofFun_apply_ne (n2 1),
        cnotFun_apply_ne nfa.symm, tofFun_apply_ne nfa.symm, cnotFun_apply_ne (n1 0),
        tofFun_apply_ne (n1 0), cnotFun_apply_ne (n1 1), tofFun_apply_ne (n1 1)]
      simp only [hz, Sum.elim_inl, Sum.elim_inr, eaE, cfg]
      cases μ 0 <;> cases μ 1 <;> cases a <;> rfl
    · have h1 : (Sum.inr (Sum.inr 2) : XW bexp m K) ≠ .inr efE := by simp [efE]
      have h2 : (Sum.inr (Sum.inr 2) : XW bexp m K) ≠ .inr eaE := by simp [eaE]
      rw [cnotFun_apply_ne h2, tofFun_apply_ne h2, cnotFun_apply_ne h1, tofFun_apply_ne h1]
      rfl

variable (P : BProg (Fin (K + m)) (nD bexp m K) (DecO bexp))

/-- **The leaf circuit as a gate list**: enables, the controlled middle, enables again. -/
noncomputable def leafG : List (Gate (XW bexp m K)) :=
  enG ++ (midE P).map (Gate.map Sum.inr) ++ enG

/-- The sector of mode `μ` and program `p` with a clean scratch and clean enables. -/
noncomputable def secJ (μ : Bits (Fin 2)) (p : Bits (Fin K)) (c : Bits (Fin 3)) :
    Matrix (Bits (XW bexp m K)) (Bits (QL bexp m)) ℂ :=
  bemb fun q => Sum.elim μ (Sum.elim (asm p q (scrY fun _ => false)) c)

lemma secJ_eq (μ : Bits (Fin 2)) (p : Bits (Fin K)) (c : Bits (Fin 3)) :
    (secJ μ p c : Matrix (Bits (XW bexp m K)) (Bits (QL bexp m)) ℂ) =
      bemb (fun y : Bits (IWE bexp m K) => Sum.elim μ y) * (GE c * Emb p (scrY fun _ => false)) := by
  unfold secJ GE Emb
  rw [bemb_mul_bemb, bemb_mul_bemb]
  rfl

lemma listOp_enG_secJ (μ : Bits (Fin 2)) (p : Bits (Fin K)) (f a : Bool) :
    Circ.listOp (enG : List (Gate (XW bexp m K))) * secJ μ p (cfg f a) =
      secJ μ p (cfg (xor f (μ 0 && !μ 1)) (xor a (!μ 0 && μ 1))) := by
  unfold secJ
  rw [listOp_classical_mul_bemb_comp classical_enG]
  congr 1
  funext q
  exact listFn_enG μ _ f a

variable {P} {Lk : Bits (Fin K) → Bits (Fin m) → LSt}

/-- **The leaf circuit on one sector**: mode `μ` and program `p` with clean temporaries are
mapped as `modeOp (csemG Lk p) μ`. -/
theorem listOp_leafG_secJ (hP : ∀ p a, P.eval (decIn m K p a) = decOut bexp (Lk p a))
    (μ : Bits (Fin 2)) (p : Bits (Fin K)) :
    Circ.listOp (leafG P) * secJ μ p (cfg false false) =
      secJ μ p (cfg false false) * modeOp (csemG Lk p) μ := by
  have h1 := listOp_enG_secJ (bexp := bexp) (m := m) μ p false false
  simp only [Bool.false_xor] at h1
  have h2 : Circ.listOp ((midE P).map (Gate.map Sum.inr)) * secJ μ p (cfgOf μ) =
      secJ μ p (cfgOf μ) * modeOp (csemG Lk p) μ := by
    rw [Circ.listOp_map Sum.inr_injective, secJ_eq, ← Matrix.mul_assoc, liftOp_inr_mul_bemb,
      Matrix.mul_assoc, ← Matrix.mul_assoc (Circ.listOp (midE P)), listOp_midE_mode,
      Matrix.mul_assoc, modeOp_ipLP_Emb hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  have h3 := listOp_enG_secJ (bexp := bexp) (m := m) μ p (μ 0 && !μ 1) (!μ 0 && μ 1)
  simp only [Bool.xor_self] at h3
  unfold leafG
  rw [Circ.listOp_append, Circ.listOp_append, Matrix.mul_assoc, Matrix.mul_assoc, h1]
  unfold cfgOf at h2
  rw [h2, ← Matrix.mul_assoc, h3]

/-! #### The clean embedding of the persistent wires -/

variable (bexp m K) in
/-- The persistent wires: mode ⊕ (program ⊕ leaf wires). -/
abbrev PL := Fin 2 ⊕ (Fin K ⊕ QL bexp m)

/-- The persistent wires inside the leaf circuit's wires. -/
def persX : PL bexp m K → XW bexp m K
  | .inl i => .inl i
  | .inr (.inl j) => .inr (.inl (.inl j))
  | .inr (.inr q) => .inr (.inl (.inr (.inl q)))

lemma persX_injective : Function.Injective (persX : PL bexp m K → XW bexp m K) := by
  rintro (i | j | q) (i' | j' | q') h <;> simp_all [persX]

lemma zeroExt_persX (μ : Bits (Fin 2)) (p : Bits (Fin K)) (q : Bits (QL bexp m)) :
    zeroExt (persX : PL bexp m K → XW bexp m K) (Sum.elim μ (Sum.elim p q)) =
      Sum.elim μ (Sum.elim (asm p q (scrY fun _ => false)) (cfg false false)) := by
  have hz : ∀ s : ScrM bexp m K, (scrY fun _ => false : Bits (ScrM bexp m K)) s = false := by
    intro s; rw [scrY_zero]
  funext v
  rcases v with i | (j | (qq | sc)) | k
  · exact zeroExt_apply_image persX_injective _ (.inl i)
  · exact zeroExt_apply_image persX_injective _ (.inr (.inl j))
  · exact zeroExt_apply_image persX_injective _ (.inr (.inr qq))
  · rw [zeroExt_apply_of_not_mem _ _ (by rintro ⟨u, hu⟩; rcases u with i | j | q <;> cases hu)]
    exact (hz sc).symm
  · rw [zeroExt_apply_of_not_mem _ _ (by rintro ⟨u, hu⟩; rcases u with i | j | q <;> cases hu)]
    simp only [Sum.elim_inr, cfg]
    split_ifs <;> rfl

/-- Two matrices on the selection space agree if they agree on every sector. -/
lemma ext_sectorEmb {X : Type*} {L : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {M N : Matrix X (Bits (Fin 2 ⊕ (Fin L ⊕ R))) ℂ}
    (h : ∀ μ x, M * Precision.sectorEmb μ x = N * Precision.sectorEmb μ x) : M = N := by
  ext z w
  have := congrFun (congrFun (h (w ∘ Sum.inl) (w ∘ Sum.inr ∘ Sum.inl)) z) (w ∘ Sum.inr ∘ Sum.inr)
  rw [Precision.sectorEmb, mul_bemb_apply, mul_bemb_apply] at this
  have hw : Sum.elim (w ∘ Sum.inl) (Sum.elim (w ∘ Sum.inr ∘ Sum.inl) (w ∘ Sum.inr ∘ Sum.inr)) =
      w := by
    funext v; rcases v with a | b | c <;> rfl
  rwa [hw] at this

/-- **The leaf circuit's gate list implements the mode selection of the leaf operators** on the
clean embedding: for every mode, every program string and every input of the leaf wires. -/
theorem listOp_leafG_mul_bemb (hP : ∀ p a, P.eval (decIn m K p a) = decOut bexp (Lk p a)) :
    Circ.listOp (leafG P) * bemb (zeroExt (persX : PL bexp m K → XW bexp m K)) =
      bemb (zeroExt (persX : PL bexp m K → XW bexp m K)) * modeSelect fun p => csemG Lk p := by
  apply ext_sectorEmb
  intro μ p
  have e : zeroExt (persX : PL bexp m K → XW bexp m K) ∘ (fun q => Sum.elim μ (Sum.elim p q)) =
      fun q => Sum.elim μ (Sum.elim (asm p q (scrY fun _ => false)) (cfg false false)) :=
    funext fun q => zeroExt_persX μ p q
  have hL : Circ.listOp (leafG P) * bemb (zeroExt (persX : PL bexp m K → XW bexp m K)) *
      Precision.sectorEmb μ p = Circ.listOp (leafG P) * secJ μ p (cfg false false) := by
    rw [Matrix.mul_assoc, Precision.sectorEmb, bemb_mul_bemb, e]
    rfl
  have hR : bemb (zeroExt (persX : PL bexp m K → XW bexp m K)) * (modeSelect fun p => csemG Lk p) *
      Precision.sectorEmb μ p = secJ μ p (cfg false false) * modeOp (csemG Lk p) μ := by
    rw [Matrix.mul_assoc, Precision.modeSelect_mul_sectorEmb, ← Matrix.mul_assoc,
      Precision.sectorEmb, bemb_mul_bemb, e]
    rfl
  rw [hL, hR]
  exact listOp_leafG_secJ hP μ p

theorem implements_leafG (hP : ∀ p a, P.eval (decIn m K p a) = decOut bexp (Lk p a)) :
    Implements (Circ.ofList (leafG P)) (bemb (zeroExt (persX : PL bexp m K → XW bexp m K)))
      (modeSelect fun p => csemG Lk p) :=
  S1.implements_ofList (listOp_leafG_mul_bemb hP)

/-! #### No `T` gates -/

lemma noT_ctrlList {ι : Type*} [Fintype ι] [DecidableEq ι] {c q : ι} {gs : List (Gate ι)} (hT : ∀ g ∈ gs, g.NoT)
    (hH : ∀ g ∈ gs, g.isH = false) : ∀ g ∈ ctrlList c q gs, g.NoT := by
  intro g hg
  simp only [ctrlList, List.mem_flatMap] at hg
  obtain ⟨g₀, hg₀, hg⟩ := hg
  have h1 := hT g₀ hg₀
  have h2 := hH g₀ hg₀
  cases g₀ <;> simp_all [Gate.ctrl, Gate.NoT, Gate.isH] <;> rcases hg with rfl | rfl | rfl <;>
    trivial

lemma noT_liftL {gs : List (Gate (IWm bexp m K))} (h : ∀ g ∈ gs, g.NoT) :
    ∀ g ∈ liftL gs, g.NoT := by
  intro g hg
  simp only [liftL, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  exact (h g₀ hg₀).map _

lemma noH_liftL {gs : List (Gate (IWm bexp m K))} (h : ∀ g ∈ gs, g.isH = false) :
    ∀ g ∈ liftL gs, g.isH = false := by
  intro g hg
  simp only [liftL, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  rw [Gate.isH_map]
  exact h g₀ hg₀

lemma noTH_restOp : ∀ g ∈ restOp bexp m K, g.NoT ∧ g.isH = false := by
  intro g hg
  simp only [restOp, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((h | h) | h) | h | h
  · subst h; exact ⟨trivial, rfl⟩
  · simp only [Circ.cxReg, List.mem_map, List.mem_finRange, true_and] at h
    obtain ⟨b, -, rfl⟩ := h
    exact ⟨trivial, rfl⟩
  · simp only [Circ.cxReg, List.mem_map, List.mem_finRange, true_and] at h
    obtain ⟨b, -, rfl⟩ := h
    exact ⟨trivial, rfl⟩
  · subst h; exact ⟨trivial, rfl⟩
  · subst h; exact ⟨trivial, rfl⟩

lemma noTH_adjL_restOp : ∀ g ∈ adjL (restOp bexp m K), g.NoT ∧ g.isH = false := by
  intro g hg
  simp only [adjL, List.mem_reverse, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  obtain ⟨h1, h2⟩ := noTH_restOp g₀ hg₀
  cases g₀ <;> simp_all [adjG, Gate.NoT, Gate.isH]

lemma noT_hA : ∀ g ∈ hA bexp m K, g.NoT := by
  intro g hg
  simp only [hA, Circ.hLayer, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  obtain ⟨v, -, rfl⟩ := hg₀
  trivial

lemma noT_midE (P : BProg (Fin (K + m)) (nD bexp m K) (DecO bexp)) :
    ∀ g ∈ midE P, g.NoT := by
  have hdec : ∀ g ∈ decCP P, g.NoT := fun g hg => (classical_decCP P g hg).noT
  have hfw : ∀ g ∈ fwdF bexp m K, g.NoT := fun g hg => (classical_fwdF g hg).noT
  have hfwr : ∀ g ∈ (fwdF bexp m K).reverse, g.NoT :=
    fun g hg => hfw g (List.mem_reverse.1 hg)
  have hcp : ∀ g ∈ ctrlList (efE : IWE bexp m K) anE (liftL (copyF bexp m K)), g.NoT :=
    noT_ctrlList (noT_liftL fun g hg => (classical_copyF g hg).noT)
      (noH_liftL fun g hg => (classical_copyF g hg).isH)
  have hcp' : ∀ g ∈ ctrlList (eaE : IWE bexp m K) anE (liftL (copyF bexp m K)), g.NoT :=
    noT_ctrlList (noT_liftL fun g hg => (classical_copyF g hg).noT)
      (noH_liftL fun g hg => (classical_copyF g hg).isH)
  have hre : ∀ g ∈ ctrlList (efE : IWE bexp m K) anE (liftL (restOp bexp m K)), g.NoT :=
    noT_ctrlList (noT_liftL fun g hg => (noTH_restOp g hg).1)
      (noH_liftL fun g hg => (noTH_restOp g hg).2)
  have hra : ∀ g ∈ ctrlList (eaE : IWE bexp m K) anE (liftL (adjL (restOp bexp m K))), g.NoT :=
    noT_ctrlList (noT_liftL fun g hg => (noTH_adjL_restOp g hg).1)
      (noH_liftL fun g hg => (noTH_adjL_restOp g hg).2)
  intro g hg
  simp only [midE, cFwd, cAdj, List.mem_append] at hg
  rcases hg with (((((h | h) | ((h | h) | h) | h) | ((h | h) | h) | h) | h) | h)
  · exact noT_liftL noT_hA g h
  · exact noT_liftL hdec g h
  · exact noT_liftL hfw g h
  · exact hcp g h
  · exact noT_liftL hfwr g h
  · exact hre g h
  · exact hra g h
  · exact noT_liftL hfw g h
  · exact hcp' g h
  · exact noT_liftL hfwr g h
  · exact noT_liftL hdec g h
  · exact noT_liftL noT_hA g h

lemma noT_leafG (P : BProg (Fin (K + m)) (nD bexp m K) (DecO bexp)) :
    ∀ g ∈ leafG P, g.NoT := by
  have hen : ∀ g ∈ (enG : List (Gate (XW bexp m K))), g.NoT :=
    fun g hg => (classical_enG g hg).noT
  intro g hg
  simp only [leafG, List.mem_append, List.mem_map] at hg
  rcases hg with (h | ⟨g₀, hg₀, rfl⟩) | h
  · exact hen g h
  · exact (noT_midE P g₀ hg₀).map _
  · exact hen g h

end Whole

/-! ### The elementary circuit -/

section Circuit

variable (bexp m K : ℕ)

/-- The number of temporaries: the interpreter's scratch, the two enables and the ancilla. -/
abbrev tL : ℕ := Fintype.card (ScrM bexp m K ⊕ Fin 3)

lemma tL_eq : tL bexp m K = nD bexp m K + (2 * bexp + 3) + nF bexp + 3 := by
  simp only [tL, Fintype.card_sum, Fintype.card_fin, DecO, Fintype.card_unit, Prog.k2]
  ring

variable {bexp m K}

/-- The temporaries numbered. -/
def eT : ScrM bexp m K ⊕ Fin 3 ≃ Fin (tL bexp m K) :=
  Rk.eqvOfCard (Rk.card_eq_fintypeCard.trans rfl)

/-- The leaf circuit's wires as persistent wires and numbered temporaries. -/
noncomputable def outX : XW bexp m K → PL bexp m K ⊕ Fin (tL bexp m K)
  | .inl i => .inl (.inl i)
  | .inr (.inl (.inl j)) => .inl (.inr (.inl j))
  | .inr (.inl (.inr (.inl q))) => .inl (.inr (.inr q))
  | .inr (.inl (.inr (.inr s))) => .inr (eT (.inl s))
  | .inr (.inr k) => .inr (eT (.inr k))

lemma outX_injective : Function.Injective (outX : XW bexp m K → PL bexp m K ⊕ Fin (tL bexp m K)) := by
  rintro (i | (j | (q | s)) | k) (i' | (j' | (q' | s')) | k') h <;>
    simp only [outX, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, EmbeddingLike.apply_eq_iff_eq]
      at h <;> subst h <;> rfl

lemma wc_outX : WireCompat (outX : XW bexp m K → PL bexp m K ⊕ Fin (tL bexp m K)) persX Sum.inl
    id where
  inj_f := outX_injective
  inj_i₁ := persX_injective
  inj_i₂ := Sum.inl_injective
  inj_h := Function.injective_id
  comm := by rintro (i | j | q) <;> rfl
  temp := by
    rintro (i | (j | (q | s)) | k) ha
    · exact absurd ⟨.inl i, rfl⟩ ha
    · exact absurd ⟨.inr (.inl j), rfl⟩ ha
    · exact absurd ⟨.inr (.inr q), rfl⟩ ha
    · rintro ⟨u, hu⟩; cases hu
    · rintro ⟨u, hu⟩; cases hu

variable (P : BProg (Fin (K + m)) (nD bexp m K) (DecO bexp))

/-- **The leaf circuit**: the gate list rewritten in the elementary gate set, on the persistent
wires and `tL` numbered temporaries. -/
noncomputable def leafCirc : Circ (PL bexp m K ⊕ Fin (tL bexp m K)) :=
  (Circ.legal (Circ.ofList (leafG P))).map outX

theorem elem_leafCirc : (leafCirc P).Elem :=
  (Circ.elem_legal (Circ.noT_ofList (noT_leafG P))).map outX_injective

variable {P} {Lk : Bits (Fin K) → Bits (Fin m) → LSt}

/-- **The leaf circuit implements the mode selection of the leaf operators**: forward, adjoint
and disabled modes, every program string, both flag values and every input of the leaf wires,
with the temporaries returned clean. -/
theorem implements_leafCirc (hP : ∀ p a, P.eval (decIn m K p a) = decOut bexp (Lk p a)) :
    Implements (leafCirc P) (cleanEmb (PL bexp m K) (Fin (tL bexp m K)))
      (modeSelect fun p => csemG Lk p) := by
  have h := (Circ.implements_legal (implements_leafG hP)).map wc_outX
  rw [liftOp_id] at h
  rw [cleanEmb_eq]
  exact h

variable (P)

/-! #### Counts -/

lemma length_ctrl_le {ι : Type*} [Fintype ι] [DecidableEq ι] (c q : ι) {g : Gate ι} (hg : g.isH = false) :
    (g.ctrl c q).length ≤ 3 := by
  cases g <;> simp_all [Gate.ctrl, Gate.isH]

lemma length_ctrlList_le {ι : Type*} [Fintype ι] [DecidableEq ι] (c q : ι) {gs : List (Gate ι)}
    (h : ∀ g ∈ gs, g.isH = false) : (ctrlList c q gs).length ≤ 3 * gs.length := by
  induction gs with
  | nil => simp [ctrlList]
  | cons g gs ih =>
    rw [ctrlList_cons, List.length_append, List.length_cons]
    have := length_ctrl_le c q (h g List.mem_cons_self)
    have := ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    omega

/-- **Length of the leaf circuit's gate list.** -/
theorem length_leafG_le :
    (leafG P).length ≤ 50 + 2 * m + 16 * nD bexp m K + 16 * nF bexp + 16 * bexp := by
  have hD := BProg.length_compile_le P
  have hcD : Fintype.card (DecO bexp) = 2 * bexp + 3 := by
    simp [DecO, Prog.k2]; ring
  rw [hcD] at hD
  have hF := BProg.length_fwd_le (flagP bexp)
  have hA' : (hA bexp m K).length = m := by
    simp [hA, Circ.hLayer, Logical.coinW]
  have hcopy : (copyF bexp m K).length = 1 := by
    simp [copyF, BProg.length_copyOut]
  have hrest : (restOp bexp m K).length = 2 * bexp + 3 := by
    simp [restOp, Circ.cxReg]; ring
  have hc1 := length_ctrlList_le (efE : IWE bexp m K) anE
    (noH_liftL (gs := copyF bexp m K) fun g hg => (classical_copyF g hg).isH)
  have hc2 := length_ctrlList_le (eaE : IWE bexp m K) anE
    (noH_liftL (gs := copyF bexp m K) fun g hg => (classical_copyF g hg).isH)
  have hc3 := length_ctrlList_le (efE : IWE bexp m K) anE
    (noH_liftL (gs := restOp bexp m K) fun g hg => (noTH_restOp g hg).2)
  have hc4 := length_ctrlList_le (eaE : IWE bexp m K) anE
    (noH_liftL (gs := adjL (restOp bexp m K)) fun g hg => (noTH_adjL_restOp g hg).2)
  have hadj : (adjL (restOp bexp m K)).length = 2 * bexp + 3 := by
    simp [adjL, hrest]
  have hfF : (fwdF bexp m K).length ≤ 4 * nF bexp := by
    simp only [fwdF, List.length_map]; exact hF
  simp only [liftL, List.length_map] at hc1 hc2 hc3 hc4
  unfold leafG midE cFwd cAdj liftL decCP
  simp only [List.length_append, List.length_map, List.length_reverse, enG, List.length_cons,
    List.length_nil, hA', hcopy] at hc1 hc2 hc3 hc4 ⊢
  rw [hrest] at hc3
  rw [hadj] at hc4
  omega

/-- **Toffoli count of the leaf circuit** (on its single record). -/
theorem tofCount_leafCirc_le : (leafCirc P).tofCount ≤ (leafG P).length := by
  unfold leafCirc
  rw [Circ.tofCount_map]
  refine (Circ.tofCount_legal_le _).trans ?_
  rw [Circ.tofCount_ofList]
  calc ((leafG P).map Gate.tof).sum ≤ ((leafG P).map fun _ => 1).sum :=
        List.sum_le_sum fun g _ => Gate.tof_le_one g
    _ = (leafG P).length := by simp

/-- **Number of operations of the leaf circuit**, including the elementary rewriting. -/
theorem opCount_leafCirc_le : (leafCirc P).opCount ≤ 3 * (leafG P).length := by
  unfold leafCirc
  rw [Circ.opCount_map]
  refine (Circ.opCount_legal_le _).trans ?_
  rw [Circ.opCount_ofList]

end Circuit

/-! ### Seven remainder bits -/

section Seven

variable (bexp m K : ℕ)

/-- **The leaf circuit of the code with seven remainder bits.** -/
noncomputable abbrev leafCircB : Circ (PL bexp m K ⊕ Fin (tL bexp m K)) :=
  leafCirc (decP7 bexp m K)

/-- **The leaf circuit implements the mode selection of `Micro.csemLB 7`** for every string. -/
theorem implements_leafCircB :
    Implements (leafCircB bexp m K) (cleanEmb (PL bexp m K) (Fin (tL bexp m K)))
      (modeSelect fun p => csemLB 7 bexp m K p) :=
  implements_leafCirc (decPB_eval 7 bexp m K)

theorem elem_leafCircB : (leafCircB bexp m K).Elem := elem_leafCirc _

lemma nD_eq : nD bexp m K = 2 + (17 + 7 * m + 8 * bexp) * K := by
  rw [nD, length_decGates, lookLen, stepLen, Prog.k2]
  ring

/-- **Counts of the leaf circuit with seven remainder bits**: Toffolis on its record, operations
and temporaries, in terms of `bexp`, the address width `m` and the string length `K`. -/
theorem counts_leafCircB :
    (leafCircB bexp m K).tofCount ≤ 50 + 2 * m + 16 * (2 + (17 + 7 * m + 8 * bexp) * K) +
        48 * bexp ∧
      (leafCircB bexp m K).opCount ≤ 3 * (50 + 2 * m + 16 * (2 + (17 + 7 * m + 8 * bexp) * K) +
        48 * bexp) ∧
      tL bexp m K = (2 + (17 + 7 * m + 8 * bexp) * K) + (2 * bexp + 3) + 2 * bexp + 3 := by
  have hL := length_leafG_le (decP7 bexp m K)
  have hnF : nF bexp = 2 * bexp := length_flagGates bexp
  rw [nD_eq, hnF] at hL
  refine ⟨(tofCount_leafCirc_le _).trans (by omega), (opCount_leafCirc_le _).trans (by omega),
    ?_⟩
  rw [tL_eq, nD_eq, hnF]

end Seven

end Micro

end Graded
