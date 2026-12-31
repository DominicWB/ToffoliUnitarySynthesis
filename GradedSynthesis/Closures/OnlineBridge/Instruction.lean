import GradedSynthesis.Closures.JointSupply.JointPrep

/-! Realize a Boolean instruction word on its own wires. Reading and unreading
the word is accounted for separately from the packed circuit. -/

namespace Graded.Supply.JointPrep.Instruction
open Circ
variable {ι : Type} [DecidableEq ι]

def Allowed (C T : ι → Prop) (g : Gate ι) : Prop :=
  g.Elem ∧ Classical g ∧ (∀ w ∈ g.wires, C w ∨ T w) ∧ ∀ w ∈ g.targets, T w

def Loaded (C T : ι → Prop) (t : ι) (f : Bits ι → Bool) : Prop :=
  ∃ gs : List (Gate ι), (∀ g ∈ gs, Allowed C T g) ∧
    ∀ z, listFn gs z = Function.update z t (xor (z t) (f z))

lemma constant {C T : ι → Prop} {t : ι} (ht : T t) (b : Bool) :
    Loaded C T t (fun _ => b) := by
  cases b with
  | false => exact ⟨[], by simp, fun z => by simp⟩
  | true =>
    refine ⟨[.x t], ?_, fun z => ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst g
      exact ⟨trivial, trivial, by simp [Gate.wires, ht], by simp [Gate.targets, ht]⟩
    · simp [Gate.fn, xFun]

def LocalOn (xs : List ι) (f : Bits ι → Bool) : Prop :=
  ∀ x y, (∀ i ∈ xs, x i = y i) → f x = f y

lemma freeze {T : ι → Prop} {xs : List ι} {f : Bits ι → Bool} (hf : LocalOn xs f)
    (hs : ∀ i ∈ xs, ¬ T i) {v : ι} (hv : T v) (z : Bits ι) (b : Bool) :
    f (Function.update z v b) = f z := by
  apply hf
  intro i hi
  exact Function.update_of_ne (show i ≠ v from fun h => hs i hi (h.symm ▸ hv)) _ _

variable [Fintype ι]

private lemma step {C T : ι → Prop} {c u t : ι} (hc : C c) (hu : T u) (ht : T t)
    (hcu : c ≠ u) (hct : c ≠ t) (hut : u ≠ t) {a b : Bits ι → Bool}
    (ha : Loaded C T t a) (hb : Loaded C T u b)
    (hb1 : ∀ z v, b (Function.update z t v) = b z)
    (hb2 : ∀ z v, b (Function.update z u v) = b z) :
    Loaded C T t (fun z => xor (a z) (z c && b z)) := by
  obtain ⟨as, hA, ea⟩ := ha
  obtain ⟨bs, hB, eb⟩ := hb
  let g := Gate.toffoli c u t
  have hg : Allowed C T g := by
    exact ⟨⟨hcu, hct, hut⟩, trivial, by simp [g, Gate.wires, hc, hu, ht],
      by simp [g, Gate.targets, ht]⟩
  refine ⟨as ++ [g] ++ bs ++ [g] ++ bs, ?_, fun z => ?_⟩
  · simp only [List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨⟨⟨⟨hA, hg⟩, hB⟩, hg⟩, hB⟩
  · rw [Circ.listFn_append, Circ.listFn_append, Circ.listFn_append, Circ.listFn_append]
    simp only [Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, ea, eb,
      g, Gate.fn, tofFun, hct, hut, or_self, if_false, hb1, hb2, Function.update_self,
      Function.update_of_ne hct, Function.update_of_ne hut, Function.update_of_ne hcu,
      Function.update_of_ne hut.symm]
    funext i
    by_cases hit : i = t
    · subst i
      simp only [Function.update_of_ne hut.symm, Function.update_self]
      generalize z c = cc; generalize z t = tt; generalize z u = uu
      generalize a z = aa; generalize b z = bb
      revert cc tt uu aa bb
      decide
    by_cases hiu : i = u
    · subst i
      simp [hut]
    simp [hit, hiu]

/-- Branch on one control at a time. The second output is borrowed in an
arbitrary state and restored. No label wire is ever the target of a gate. -/
lemma one {C T : ι → Prop} (xs : List ι) (hc : ∀ i ∈ xs, C i) (hs : ∀ i ∈ xs, ¬ T i)
    (t u : ι) (ht : T t) (hu : T u) (hne : u ≠ t)
    (f : Bits ι → Bool) (hf : LocalOn xs f) : Loaded C T t f := by
  induction xs generalizing t u f with
  | nil =>
    have he : f = fun _ => f (fun _ => false) :=
      funext fun z => hf z _ (by simp)
    rw [he]
    exact constant ht _
  | cons c xs ih =>
    let p := fun (b : Bool) (z : Bits ι) => f (Function.update z c b)
    have hp : ∀ b, LocalOn xs (p b) := by
      intro b x y h
      apply hf
      intro i hi
      by_cases h' : i = c
      · subst i; simp
      · simp only [Function.update_of_ne h']
        exact h i ((List.mem_cons.mp hi).resolve_left h')
    let d := fun z => xor (p false z) (p true z)
    have hd : LocalOn xs d := fun x y h => congrArg₂ xor (hp false x y h) (hp true x y h)
    have hc' := fun i hi => hc i (List.mem_cons_of_mem c hi)
    have hs' := fun i hi => hs i (List.mem_cons_of_mem c hi)
    have a := ih hc' hs' t u ht hu hne _ (hp false)
    have b := ih hc' hs' u t hu ht hne.symm _ hd
    have nc := hs c List.mem_cons_self
    have he : f = fun z => xor (p false z) (z c && d z) := by
      funext z
      have hz : p (z c) z = f z := by simp [p]
      unfold d
      cases h : z c <;> rw [h] at hz <;> simp [hz]
    rw [he]
    exact step (hc c List.mem_cons_self) hu ht (fun h => nc (h.symm ▸ hu))
      (fun h => nc (h.symm ▸ ht)) hne a b (freeze hd hs' ht) (freeze hd hs' hu)

/-- Write all outputs, allowing repeated values in the instruction table. -/
lemma word {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (lab : α → ι) (out : β → ι) (hin : Function.Injective out)
    (hdis : ∀ i j, lab i ≠ out j) (f : β → Bits α → Bool)
    (haux : ∀ j, (∃ k, k ≠ j) ∨ ∃ b, ∀ x, f j x = b) :
    ∃ gs : List (Gate ι), (∀ g ∈ gs, Allowed (fun i => ∃ a, lab a = i) (fun i => ∃ b, out b = i) g) ∧
      ∀ z : Bits ι, (∀ j, z (out j) = false) → ∀ j, listFn gs z (out j) = f j (z ∘ lab) := by
  classical
  let C := fun i => ∃ a, lab a = i
  let T := fun i => ∃ b, out b = i
  have onebit : ∀ j, Loaded C T (out j) (fun z => f j (z ∘ lab)) := by
    intro j
    rcases haux j with ⟨k, hkj⟩ | ⟨b, hb⟩
    · let xs := (Finset.univ : Finset α).toList.map lab
      have hc : ∀ i ∈ xs, C i := by
        intro i hi
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
        exact ⟨a, rfl⟩
      refine one xs hc ?_ _ (out k) ⟨j,rfl⟩ ⟨k,rfl⟩ (hin.ne hkj) _ ?_
      · intro i hi hi'
        obtain ⟨a, rfl⟩ := hc i hi
        obtain ⟨b, h⟩ := hi'
        exact hdis a b h.symm
      · intro x y h
        exact congrArg (f j) (funext fun a => h (lab a) (List.mem_map.mpr ⟨a, by simp, rfl⟩))
    · simp only [hb]
      exact constant ⟨j,rfl⟩ b
  have allbits : ∀ js : List β, js.Nodup →
      ∃ gs : List (Gate ι), (∀ g ∈ gs, Allowed C T g) ∧
        ∀ (z : Bits ι) (j : β), listFn gs z (out j) =
          xor (z (out j)) (if j ∈ js then f j (z ∘ lab) else false) := by
    intro js
    induction js with
    | nil => exact fun _ => ⟨[], by simp, by simp⟩
    | cons i js ih =>
      intro hnd
      obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnd
      obtain ⟨g, hg, eg⟩ := onebit i
      obtain ⟨gs, hgs, egs⟩ := ih htail
      refine ⟨g ++ gs, List.forall_mem_append.mpr ⟨hg,hgs⟩, fun z j => ?_⟩
      rw [Circ.listFn_append, Function.comp_apply, egs, eg]
      have e : Function.update z (out i) (xor (z (out i)) (f i (z ∘ lab))) ∘ lab = z ∘ lab :=
        funext fun a => Function.update_of_ne (hdis a i) _ _
      rw [e]
      by_cases hj : j = i
      · subst j; simp [hnot]
      simp [hj, Function.update_of_ne (hin.ne hj)]
  obtain ⟨gs,hgs,e⟩ := allbits Finset.univ.toList (Finset.nodup_toList _)
  exact ⟨gs,hgs,fun z hz j => by simpa [hz] using e z j⟩

end Graded.Supply.JointPrep.Instruction
