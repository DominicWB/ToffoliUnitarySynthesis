import GradedSynthesis.Semantics.Implements

/-!
# Classical reversible gate lists

For a list of gates without Hadamards the product of the gate matrices is monomial:
`listOp gs = mono (listFn gs) (listPh gs)`. Every gate's basis map is an involution, so the
reversed list undoes the basis map. This file records

* the monomial form of `H`-free gate lists,
* reversal and compute–phase–uncompute identities,
* the specification of a Toffoli AND-ladder, and
* the specification of a layer of Toffoli gates that XOR products of control bits into target
  wires.
-/

open Matrix

namespace Graded

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Circ

/-- Basis map of a gate list, applied from left to right. -/
def listFn : List (Gate ι) → Bits ι → Bits ι
  | [] => id
  | g :: gs => listFn gs ∘ g.fn

/-- Phase of an `H`-free gate list along the basis trajectory. -/
noncomputable def listPh : List (Gate ι) → Bits ι → ℂ
  | [] => fun _ => 1
  | g :: gs => fun x => listPh gs (g.fn x) * g.ph x

@[simp] lemma listFn_nil : listFn ([] : List (Gate ι)) = id := rfl

@[simp] lemma listFn_cons (g : Gate ι) (gs : List (Gate ι)) :
    listFn (g :: gs) = listFn gs ∘ g.fn := rfl

lemma listFn_append (gs hs : List (Gate ι)) : listFn (gs ++ hs) = listFn hs ∘ listFn gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [ih, Function.comp_assoc]

lemma listPh_append (gs hs : List (Gate ι)) (x : Bits ι) :
    listPh (gs ++ hs) x = listPh hs (listFn gs x) * listPh gs x := by
  induction gs generalizing x with
  | nil => simp [listPh]
  | cons g gs ih => simp [listPh, ih, mul_assoc]

lemma listFn_reverse_comp (gs : List (Gate ι)) : listFn gs.reverse ∘ listFn gs = id := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, listFn_append, listFn_cons]
    funext x
    simp only [Function.comp_apply, listFn_cons, listFn_nil, Function.id_comp]
    have := congrFun ih (g.fn x)
    simp only [Function.comp_apply, id] at this
    rw [this]
    exact g.fn_involutive x

lemma listFn_reverse_apply (gs : List (Gate ι)) (x : Bits ι) :
    listFn gs.reverse (listFn gs x) = x :=
  congrFun (listFn_reverse_comp gs) x

/-- A gate list without Hadamard gates. -/
def NoH (gs : List (Gate ι)) : Prop := ∀ g ∈ gs, g.isH = false

lemma listOp_eq_mono (gs : List (Gate ι)) (h : NoH gs) :
    listOp gs = mono (listFn gs) (listPh gs) := by
  induction gs with
  | nil => simp [listOp, listPh, mono_id_one]
  | cons g gs ih =>
    rw [listOp, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')),
      Gate.op_eq_mono g (h g List.mem_cons_self), mono_mul_mono]
    rfl

/-- A gate is classical if it is `X`, `CNOT` or Toffoli. -/
def Classical : Gate ι → Prop
  | .x _ => True
  | .cnot _ _ => True
  | .toffoli _ _ _ => True
  | _ => False

lemma Classical.isH {g : Gate ι} (hg : Classical g) : g.isH = false := by
  cases g <;> first | rfl | exact hg.elim

lemma Classical.ph {g : Gate ι} (hg : Classical g) (x : Bits ι) : g.ph x = 1 := by
  cases g <;> first | rfl | exact hg.elim

lemma listPh_classical (gs : List (Gate ι)) (h : ∀ g ∈ gs, Classical g) (x : Bits ι) :
    listPh gs x = 1 := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [listPh]
    rw [ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')), (h g List.mem_cons_self).ph,
      mul_one]

lemma listOp_classical (gs : List (Gate ι)) (h : ∀ g ∈ gs, Classical g) :
    listOp gs = mono (listFn gs) (fun _ => 1) := by
  rw [listOp_eq_mono gs (fun g hg => (h g hg).isH)]
  congr 1
  funext x
  exact listPh_classical gs h x

lemma classical_reverse {gs : List (Gate ι)} (h : ∀ g ∈ gs, Classical g) :
    ∀ g ∈ gs.reverse, Classical g := fun g hg => h g (List.mem_reverse.1 hg)

/-- A diagonal gate list has identity basis map. -/
def Diag (gs : List (Gate ι)) : Prop := ∀ g ∈ gs, g.isH = false ∧ g.fn = id

lemma listFn_diag {gs : List (Gate ι)} (h : Diag gs) : listFn gs = id := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [listFn_cons, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')),
      (h g List.mem_cons_self).2]
    rfl

/-- Compute, apply diagonal phases, uncompute: the result is diagonal with the phase evaluated
on the computed state. -/
lemma listOp_compute_phase_uncompute (fwd mid : List (Gate ι))
    (hf : ∀ g ∈ fwd, Classical g) (hm : Diag mid) :
    listOp (fwd ++ mid ++ fwd.reverse) =
      mono id (fun x => listPh mid (listFn fwd x)) := by
  have hNoH : NoH (fwd ++ mid ++ fwd.reverse) := by
    intro g hg
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact (hf g hg).isH
    · exact (hm g hg).1
    · exact (classical_reverse hf g hg).isH
  rw [listOp_eq_mono _ hNoH]
  congr 1
  · funext x
    rw [listFn_append, listFn_append, listFn_diag hm]
    exact listFn_reverse_apply fwd x
  · funext x
    rw [listPh_append, listPh_append, listPh_classical _ (classical_reverse hf),
      listPh_classical _ hf]
    ring

lemma all_congr_of_mem {l : List ι} {f g : ι → Bool} (h : ∀ v ∈ l, f v = g v) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [List.all_cons, h a List.mem_cons_self, ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

/-! ### The Toffoli AND-ladder -/

/-- The AND-ladder `a₁ ← prev ∧ w₁`, `a₂ ← a₁ ∧ w₂`, … (one Toffoli per step). -/
def andChain : ι → List ι → List ι → List (Gate ι)
  | prev, w :: ws, a :: as => Gate.toffoli prev w a :: andChain a ws as
  | _, _, _ => []

lemma andChain_classical (prev : ι) (ws as : List ι) : ∀ g ∈ andChain prev ws as, Classical g := by
  induction ws generalizing prev as with
  | nil => intro g hg; cases as <;> simp [andChain] at hg
  | cons w ws ih =>
    cases as with
    | nil => intro g hg; simp [andChain] at hg
    | cons a as =>
      intro g hg
      simp only [andChain, List.mem_cons] at hg
      rcases hg with rfl | hg
      · trivial
      · exact ih a as g hg

lemma length_andChain (prev : ι) (ws as : List ι) (h : ws.length = as.length) :
    (andChain prev ws as).length = ws.length := by
  induction ws generalizing prev as with
  | nil => cases as <;> simp [andChain]
  | cons w ws ih =>
    cases as with
    | nil => simp at h
    | cons a as =>
      simp only [andChain, List.length_cons]
      rw [ih a as (by simpa using h)]

/-- Wires off the ancilla list are not changed by the ladder. -/
lemma andChain_apply_of_not_mem (prev : ι) (ws as : List ι) (z : Bits ι) (v : ι)
    (hv : v ∉ as) : listFn (andChain prev ws as) z v = z v := by
  induction ws generalizing prev as z with
  | nil => cases as <;> rfl
  | cons w ws ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      simp only [andChain, listFn_cons, Function.comp_apply]
      rw [ih a as _ (fun h => hv (List.mem_cons_of_mem _ h))]
      simp only [Gate.fn, tofFun]
      have hva : v ≠ a := fun h => hv (h ▸ List.mem_cons_self)
      split_ifs
      · rfl
      · rw [Function.update_of_ne hva]

/-- The ladder writes the running conjunctions into the ancillas, provided the ancillas start in
`0` and all wires involved are distinct. -/
lemma andChain_apply_ancilla (prev : ι) (ws as : List ι) (hlen : ws.length = as.length)
    (hprev : prev ∉ as) (hws : ∀ w ∈ ws, w ∉ as) (has : as.Nodup)
    (z : Bits ι) (hz : ∀ a ∈ as, z a = false) (j : ℕ) (hj : j < as.length) :
    listFn (andChain prev ws as) z (as.get ⟨j, hj⟩) =
      (z prev && (ws.take (j + 1)).all z) := by
  induction ws generalizing prev as z j with
  | nil => cases as with
    | nil => simp at hj
    | cons a as => simp at hlen
  | cons w ws ih =>
    cases as with
    | nil => simp at hj
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [andChain, listFn_cons, Function.comp_apply]
      have hpa : prev ≠ a := fun h => hprev (h ▸ List.mem_cons_self)
      have hwa : w ≠ a := fun h => hws w List.mem_cons_self (h ▸ List.mem_cons_self)
      have haas : a ∉ as := (List.nodup_cons.1 has).1
      have has' : as.Nodup := (List.nodup_cons.1 has).2
      have hws' : ∀ v ∈ ws, v ∉ as := fun v hv h =>
        hws v (List.mem_cons_of_mem _ hv) (List.mem_cons_of_mem _ h)
      have hwsa : ∀ v ∈ ws, v ≠ a := fun v hv h =>
        hws v (List.mem_cons_of_mem _ hv) (h ▸ List.mem_cons_self)
      have hz1 : ∀ a' ∈ as, Function.update z a (z a ^^ (z prev && z w)) a' = false := by
        intro a' ha'
        have : a' ≠ a := fun h => haas (h ▸ ha')
        rw [Function.update_of_ne this]
        exact hz a' (List.mem_cons_of_mem _ ha')
      have hfn : (Gate.toffoli prev w a).fn z =
          Function.update z a (z a ^^ (z prev && z w)) := by
        simp [Gate.fn, tofFun, hpa, hwa]
      rw [hfn]
      cases j with
      | zero =>
        simp only [List.get_eq_getElem, List.getElem_cons_zero]
        rw [andChain_apply_of_not_mem _ _ _ _ _ haas]
        simp [hz a List.mem_cons_self]
      | succ j =>
        simp only [List.get_eq_getElem, List.getElem_cons_succ]
        have := ih a as hlen haas hws' has' _ hz1 j (by simpa using hj)
        simp only [List.get_eq_getElem] at this
        rw [this]
        simp only [Function.update_self, hz a List.mem_cons_self, Bool.false_xor]
        have hws2 : ∀ v ∈ ws.take (j + 1),
            Function.update z a (z prev && z w) v = z v := by
          intro v hv
          rw [Function.update_of_ne (hwsa v (List.mem_of_mem_take hv))]
        rw [all_congr_of_mem hws2]
        simp [List.take_succ_cons, List.all_cons, Bool.and_assoc]

/-! ### XOR layers of Toffoli gates -/

/-- A Toffoli gate from a triple `(c₁, c₂, τ)`: XOR `c₁ ∧ c₂` into `τ`. -/
def tofOf (g : ι × ι × ι) : Gate ι := Gate.toffoli g.1 g.2.1 g.2.2

/-- The total XOR written into the wire `v` by a list of Toffoli triples, evaluated on `z`. -/
def xorVal (gs : List (ι × ι × ι)) (z : Bits ι) (v : ι) : Bool :=
  gs.foldr (fun g acc => if g.2.2 = v then xor (z g.1 && z g.2.1) acc else acc) false

lemma xorLayer_classical (gs : List (ι × ι × ι)) : ∀ g ∈ gs.map tofOf, Classical g := by
  intro g hg
  simp only [List.mem_map] at hg
  obtain ⟨t, _, rfl⟩ := hg
  trivial

lemma xorVal_congr (gs : List (ι × ι × ι)) (z z' : Bits ι) (v : ι)
    (h : ∀ g ∈ gs, z g.1 = z' g.1 ∧ z g.2.1 = z' g.2.1) : xorVal gs z v = xorVal gs z' v := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [xorVal, List.foldr_cons] at ih ⊢
    rw [ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')), (h g List.mem_cons_self).1,
      (h g List.mem_cons_self).2]

/-- A layer of Toffoli gates whose controls are never targets XORs the products of controls
into the targets. -/
lemma listFn_xorLayer (gs : List (ι × ι × ι))
    (hctrl : ∀ g ∈ gs, ∀ g' ∈ gs, g.1 ≠ g'.2.2 ∧ g.2.1 ≠ g'.2.2) (z : Bits ι) (v : ι) :
    listFn (gs.map tofOf) z v = xor (z v) (xorVal gs z v) := by
  induction gs generalizing z with
  | nil => simp [xorVal]
  | cons g gs ih =>
    simp only [List.map_cons, listFn_cons, Function.comp_apply]
    have hg := hctrl g List.mem_cons_self g List.mem_cons_self
    rw [ih (fun a ha b hb => hctrl a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]
    have hfn : (tofOf g).fn z = Function.update z g.2.2 (z g.2.2 ^^ (z g.1 && z g.2.1)) := by
      simp [tofOf, Gate.fn, tofFun, hg.1, hg.2]
    rw [hfn]
    have hrest : xorVal gs (Function.update z g.2.2 (z g.2.2 ^^ (z g.1 && z g.2.1))) v =
        xorVal gs z v := by
      apply xorVal_congr
      intro g' hg'
      have h' := hctrl g' (List.mem_cons_of_mem _ hg') g List.mem_cons_self
      exact ⟨Function.update_of_ne h'.1 _ _, Function.update_of_ne h'.2 _ _⟩
    rw [hrest]
    simp only [xorVal, List.foldr_cons]
    by_cases hv : g.2.2 = v
    · subst hv
      simp only [Function.update_self, if_true]
      simp [Bool.xor_assoc]
    · rw [Function.update_of_ne (Ne.symm hv), if_neg hv]


/-! ### Frames: gates acting inside a set of wires -/

/-- The wires a gate acts on. -/
def _root_.Graded.Gate.wires : Gate ι → List ι
  | .h i => [i]
  | .x i => [i]
  | .z i => [i]
  | .s i => [i]
  | .sdg i => [i]
  | .cnot c t => [c, t]
  | .cz a b => [a, b]
  | .t i => [i]
  | .tdg i => [i]
  | .toffoli c₁ c₂ t => [c₁, c₂, t]

/-- Every gate of `gs` acts only on wires satisfying `U`. -/
def Frame (gs : List (Gate ι)) (U : ι → Prop) : Prop := ∀ g ∈ gs, ∀ w ∈ g.wires, U w

lemma Frame.cons {g : Gate ι} {gs : List (Gate ι)} {U : ι → Prop} (h : Frame (g :: gs) U) :
    Frame gs U := fun g' hg' => h g' (List.mem_cons_of_mem _ hg')

lemma Frame.head {g : Gate ι} {gs : List (Gate ι)} {U : ι → Prop} (h : Frame (g :: gs) U) :
    ∀ w ∈ g.wires, U w := h g List.mem_cons_self

lemma Frame.append {gs hs : List (Gate ι)} {U : ι → Prop} (h₁ : Frame gs U) (h₂ : Frame hs U) :
    Frame (gs ++ hs) U := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact h₁ g hg
  · exact h₂ g hg

lemma Frame.reverse {gs : List (Gate ι)} {U : ι → Prop} (h : Frame gs U) :
    Frame gs.reverse U := fun g hg => h g (List.mem_reverse.1 hg)

lemma Frame.mono {gs : List (Gate ι)} {U U' : ι → Prop} (h : Frame gs U) (hU : ∀ w, U w → U' w) :
    Frame gs U' := fun g hg w hw => hU w (h g hg w hw)

lemma gate_fn_apply_of_not_mem (g : Gate ι) (z : Bits ι) (v : ι) (hv : v ∉ g.wires) :
    g.fn z v = z v := by
  cases g with
  | x i =>
    simp only [Gate.wires, List.mem_singleton] at hv
    simp [Gate.fn, xFun, Function.update_of_ne hv]
  | cnot c t =>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    simp only [Gate.fn, cnotFun]
    split_ifs
    · rfl
    · rw [Function.update_of_ne hv.2]
  | toffoli c₁ c₂ t =>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    simp only [Gate.fn, tofFun]
    split_ifs
    · rfl
    · rw [Function.update_of_ne hv.2.2]
  | _ => rfl

lemma gate_fn_congr (g : Gate ι) (U : ι → Prop) (hg : ∀ w ∈ g.wires, U w) (z z' : Bits ι)
    (hz : ∀ v, U v → z v = z' v) (v : ι) (hv : U v) : g.fn z v = g.fn z' v := by
  cases g with
  | x i =>
    simp only [Gate.fn, xFun]
    by_cases h : v = i
    · subst h; simp [hz v hv]
    · simp [Function.update_of_ne h, hz v hv]
  | cnot c t =>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hg
    simp only [Gate.fn, cnotFun]
    split_ifs
    · exact hz v hv
    · by_cases h : v = t
      · subst h; simp [hz _ hg.1, hz _ hg.2]
      · simp [Function.update_of_ne h, hz v hv]
  | toffoli c₁ c₂ t =>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hg
    simp only [Gate.fn, tofFun]
    split_ifs
    · exact hz v hv
    · by_cases h : v = t
      · subst h; simp [hz _ hg.1, hz _ hg.2.1, hz _ hg.2.2]
      · simp [Function.update_of_ne h, hz v hv]
  | _ => exact hz v hv

/-- Wires outside the frame are untouched. -/
lemma listFn_apply_of_frame {gs : List (Gate ι)} {U : ι → Prop} (h : Frame gs U) (z : Bits ι)
    (v : ι) (hv : ¬U v) : listFn gs z v = z v := by
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih =>
    simp only [listFn_cons, Function.comp_apply]
    rw [ih h.cons]
    exact gate_fn_apply_of_not_mem g z v (fun hw => hv (h.head v hw))

/-- Inside the frame, the result depends only on the input inside the frame. -/
lemma listFn_congr_of_frame {gs : List (Gate ι)} {U : ι → Prop} (h : Frame gs U)
    (z z' : Bits ι) (hz : ∀ v, U v → z v = z' v) (v : ι) (hv : U v) :
    listFn gs z v = listFn gs z' v := by
  induction gs generalizing z z' with
  | nil => exact hz v hv
  | cons g gs ih =>
    simp only [listFn_cons, Function.comp_apply]
    exact ih h.cons _ _ (fun w hw => gate_fn_congr g U h.head z z' hz w hw)

end Circ

end Graded
