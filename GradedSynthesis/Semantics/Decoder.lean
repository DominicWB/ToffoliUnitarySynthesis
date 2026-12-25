import GradedSynthesis.Semantics.Control

/-!
# One-hot decoders and parity loads

* `Circ.decoder k x e` computes the one-hot indicators `e a ← [x = a]` of a `k`-bit address
  register `x` into `2^k` clean wires, with `2^k − 1` Toffoli gates (binary prefix tree,
  proof of Lemma 8.3). Its reverse erases them.
* `Circ.parityLoad e f t` XORs a table bit `f(x)` into a wire `t` by CNOTs from the indicators
  (Clifford), equation (40).
-/

open Matrix

namespace Graded

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Targets of classical gates -/

/-- The wire changed by a gate's basis map (empty for diagonal gates and `H`). -/
def Gate.targets : Gate ι → List ι
  | .x i => [i]
  | .cnot _ tg => [tg]
  | .toffoli _ _ tg => [tg]
  | _ => []

lemma Gate.targets_sub_wires (g : Gate ι) : ∀ v ∈ g.targets, v ∈ g.wires := by
  cases g <;> simp [Gate.targets, Gate.wires]

lemma gate_fn_apply_of_not_target (g : Gate ι) (z : Bits ι) (v : ι) (hv : v ∉ g.targets) :
    g.fn z v = z v := by
  cases g with
  | x i =>
    simp only [Gate.targets, List.mem_singleton] at hv
    simp [Gate.fn, xFun, Function.update_of_ne hv]
  | cnot c t =>
    simp only [Gate.targets, List.mem_singleton] at hv
    simp only [Gate.fn, cnotFun]
    split_ifs
    · rfl
    · rw [Function.update_of_ne hv]
  | toffoli c₁ c₂ t =>
    simp only [Gate.targets, List.mem_singleton] at hv
    simp only [Gate.fn, tofFun]
    split_ifs
    · rfl
    · rw [Function.update_of_ne hv]
  | _ => rfl

namespace Circ

/-- Wires that are not targets of any gate keep their values. -/
lemma listFn_apply_of_not_target {gs : List (Gate ι)} (z : Bits ι) (v : ι)
    (hv : ∀ g ∈ gs, v ∉ g.targets) : listFn gs z v = z v := by
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih =>
    simp only [listFn_cons, Function.comp_apply]
    rw [ih _ (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'))]
    exact gate_fn_apply_of_not_target g z v (hv g List.mem_cons_self)

/-- **Parallel blocks.** Blocks indexed by a duplicate-free list, writing into pairwise disjoint
wire sets `U a` and reading only inside `U a ∪ S`, where no block writes into `S`. -/
lemma listFn_flatMap_disjoint {α : Type*} (l : List α) (hl : l.Nodup)
    (blk : α → List (Gate ι)) (U : α → ι → Prop) (S : ι → Prop)
    (hframe : ∀ a ∈ l, Frame (blk a) (fun w => U a w ∨ S w))
    (htgt : ∀ a ∈ l, ∀ g ∈ blk a, ∀ w ∈ g.targets, U a w)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ w, U a w → ¬U b w)
    (hS : ∀ a ∈ l, ∀ w, U a w → ¬S w) (z : Bits ι) :
    (∀ a ∈ l, ∀ v, U a v → listFn (l.flatMap blk) z v = listFn (blk a) z v) ∧
      (∀ v, (∀ a ∈ l, ¬U a v) → listFn (l.flatMap blk) z v = z v) := by
  induction l generalizing z with
  | nil => simp
  | cons b l ih =>
    have hl' := (List.nodup_cons.1 hl).2
    have hbl := (List.nodup_cons.1 hl).1
    have ih' := ih hl' (fun a ha => hframe a (List.mem_cons_of_mem _ ha))
      (fun a ha => htgt a (List.mem_cons_of_mem _ ha))
      (fun a ha c hc => hdisj a (List.mem_cons_of_mem _ ha) c (List.mem_cons_of_mem _ hc))
      (fun a ha => hS a (List.mem_cons_of_mem _ ha)) (listFn (blk b) z)
    -- the first block only writes into `U b`
    have hb_out : ∀ v, ¬U b v → listFn (blk b) z v = z v := fun v hv =>
      listFn_apply_of_not_target z v (fun g hg hw => hv (htgt b List.mem_cons_self g hg v hw))
    simp only [List.flatMap_cons, listFn_append, Function.comp_apply]
    refine ⟨fun a ha v hv => ?_, fun v hv => ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha'
      · rw [ih'.2 v (fun c hc hcv => hdisj a List.mem_cons_self c (List.mem_cons_of_mem _ hc)
          (fun h => hbl (h ▸ hc)) v hv hcv)]
      · rw [ih'.1 a ha' v hv]
        apply listFn_congr_of_frame (hframe a ha) _ _ _ v (Or.inl hv)
        intro w hw
        apply hb_out
        rcases hw with hw | hw
        · exact hdisj a ha b List.mem_cons_self (fun h => hbl (h ▸ ha')) w hw
        · exact fun hbw => hS b List.mem_cons_self w hbw hw
    · rw [ih'.2 v (fun a ha => hv a (List.mem_cons_of_mem _ ha))]
      exact hb_out v (hv b List.mem_cons_self)

end Circ

/-! ### Enumerating bit strings -/

lemma mem_allBits : ∀ (k : ℕ) (a : Bits (Fin k)), a ∈ allBits k
  | 0, a => by
    simp only [allBits, List.mem_singleton]
    funext i; exact i.elim0
  | k + 1, a => by
    simp only [allBits, List.mem_append, List.mem_map]
    have ha : a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
    cases h0 : a 0
    · left; exact ⟨Fin.tail a, mem_allBits k _, by rw [← h0, Fin.cons_self_tail]⟩
    · right; exact ⟨Fin.tail a, mem_allBits k _, by rw [← h0, Fin.cons_self_tail]⟩

lemma nodup_allBits : ∀ k : ℕ, (allBits k).Nodup
  | 0 => by simp [allBits]
  | k + 1 => by
    simp only [allBits]
    rw [List.nodup_append]
    refine ⟨(nodup_allBits k).map (Fin.cons_right_injective _),
      (nodup_allBits k).map (Fin.cons_right_injective _), ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    obtain ⟨a', -, rfl⟩ := ha
    obtain ⟨b', -, rfl⟩ := hb
    have := congrFun hab 0
    simp at this

/-! ### The one-hot decoder -/

namespace Circ

/-- One-hot decoder for the address wires `x`, writing `[x = a]` on wire `e a`. -/
def decoder : (k : ℕ) → (Fin k → ι) → (Bits (Fin k) → ι) → List (Gate ι)
  | 0, _, e => [Gate.x (e fun i => i.elim0)]
  | k + 1, x, e =>
    decoder k (fun i => x i.succ) (fun a => e (Fin.cons false a)) ++
      (allBits k).flatMap fun a =>
        [Gate.toffoli (e (Fin.cons false a)) (x 0) (e (Fin.cons true a)),
          Gate.cnot (e (Fin.cons true a)) (e (Fin.cons false a))]

lemma decoder_classical : ∀ (k : ℕ) (x : Fin k → ι) (e : Bits (Fin k) → ι),
    ∀ g ∈ decoder k x e, Classical g
  | 0, x, e => by simp [decoder, Classical]
  | k + 1, x, e => by
    intro g hg
    simp only [decoder, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with hg | ⟨a, -, rfl | rfl⟩
    · exact decoder_classical k _ _ g hg
    · trivial
    · trivial

lemma sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (c : β → ℕ) :
    ((l.flatMap f).map c).sum = (l.map fun a => ((f a).map c).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- Toffoli count of the decoder. -/
lemma cost_decoder : ∀ (k : ℕ) (x : Fin k → ι) (e : Bits (Fin k) → ι),
    ((decoder k x e).map Gate.cost).sum = 2 ^ k - 1
  | 0, x, e => by simp [decoder, Gate.cost]
  | k + 1, x, e => by
    simp only [decoder, List.map_append, List.sum_append, cost_decoder k, sum_map_flatMap]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.cost]
    rw [List.map_const', List.sum_replicate, length_allBits]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp only [smul_eq_mul, mul_one, Nat.add_zero, zero_add]
    rw [pow_succ]; omega

/-- Wires touched by the decoder. -/
lemma decoder_frame : ∀ (k : ℕ) (x : Fin k → ι) (e : Bits (Fin k) → ι),
    Frame (decoder k x e) (fun w => (∃ i, x i = w) ∨ ∃ a, e a = w)
  | 0, x, e => by
    intro g hg w hw
    simp only [decoder, List.mem_singleton] at hg
    subst hg
    simp only [Gate.wires, List.mem_singleton] at hw
    exact Or.inr ⟨_, hw.symm⟩
  | k + 1, x, e => by
    intro g hg w hw
    simp only [decoder, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with hg | ⟨a, -, rfl | rfl⟩
    · rcases decoder_frame k _ _ g hg w hw with ⟨i, hi⟩ | ⟨a, ha⟩
      · exact Or.inl ⟨i.succ, hi⟩
      · exact Or.inr ⟨_, ha⟩
    · simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
    · simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩

/-- The decoder writes only indicator wires. -/
lemma decoder_targets : ∀ (k : ℕ) (x : Fin k → ι) (e : Bits (Fin k) → ι),
    ∀ g ∈ decoder k x e, ∀ w ∈ g.targets, ∃ a, e a = w
  | 0, x, e => by
    intro g hg w hw
    simp only [decoder, List.mem_singleton] at hg
    subst hg
    simp only [Gate.targets, List.mem_singleton] at hw
    exact ⟨_, hw.symm⟩
  | k + 1, x, e => by
    intro g hg w hw
    simp only [decoder, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with hg | ⟨a, -, rfl | rfl⟩
    · obtain ⟨a, ha⟩ := decoder_targets k _ _ g hg w hw
      exact ⟨_, ha⟩
    · simp only [Gate.targets, List.mem_singleton] at hw
      exact ⟨_, hw.symm⟩
    · simp only [Gate.targets, List.mem_singleton] at hw
      exact ⟨_, hw.symm⟩

/-- **Decoder specification.** On clean indicator wires, the decoder writes the one-hot
indicators of the address and changes nothing else. -/
theorem listFn_decoder : ∀ (k : ℕ) (x : Fin k → ι) (e : Bits (Fin k) → ι)
    (_ : Function.Injective e) (_ : ∀ i a, x i ≠ e a) (z : Bits ι)
    (_ : ∀ a, z (e a) = false),
    (∀ a, listFn (decoder k x e) z (e a) = decide (z ∘ x = a)) ∧
      ∀ v, (∀ a, e a ≠ v) → listFn (decoder k x e) z v = z v
  | 0, x, e, he, hxe, z, hz => by
    refine ⟨fun a => ?_, fun v hv => ?_⟩
    · have ha : a = fun i => i.elim0 := funext fun i => i.elim0
      subst ha
      simp only [decoder, listFn_cons, listFn_nil, Function.comp_apply, id, Gate.fn, xFun,
        Function.update_self, hz]
      exact (decide_eq_true (funext fun i => i.elim0)).symm
    · simp only [decoder, listFn_cons, listFn_nil, Function.comp_apply, id, Gate.fn, xFun]
      rw [Function.update_of_ne (Ne.symm (hv _))]
  | k + 1, x, e, he, hxe, z, hz => by
    set e₀ : Bits (Fin k) → ι := fun a => e (Fin.cons false a) with he₀
    set e₁ : Bits (Fin k) → ι := fun a => e (Fin.cons true a) with he₁
    have he₀i : Function.Injective e₀ := fun a b h => Fin.cons_right_injective _ (he h)
    obtain ⟨ih1, ih2⟩ := listFn_decoder k (fun i => x i.succ) e₀ he₀i
      (fun i a => hxe i.succ _) z (fun a => hz _)
    set z₁ := listFn (decoder k (fun i => x i.succ) e₀) z with hz₁
    have he01 : ∀ a b, e₀ a ≠ e₁ b := by
      intro a b h
      have := congrFun (he h) 0
      simp at this
    -- the second stage
    have hpar := listFn_flatMap_disjoint (allBits k) (nodup_allBits k)
      (fun a => [Gate.toffoli (e₀ a) (x 0) (e₁ a), Gate.cnot (e₁ a) (e₀ a)])
      (fun a w => w = e₀ a ∨ w = e₁ a) (fun w => w = x 0)
      (by
        intro a _ g hg w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;>
          simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;> tauto)
      (by
        intro a _ g hg w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;>
          simp only [Gate.targets, List.mem_singleton] at hw <;> tauto)
      (by
        intro a _ b _ hab w hw hw'
        rcases hw with rfl | rfl <;> rcases hw' with h | h
        · exact hab (he₀i h)
        · exact he01 _ _ h
        · exact he01 _ _ h.symm
        · exact hab (Fin.cons_right_injective _ (he h)))
      (by
        intro a _ w hw hw'
        subst hw'
        rcases hw with h | h
        · exact hxe 0 _ h
        · exact hxe 0 _ h)
      z₁
    have hstage : ∀ a, (listFn ((allBits k).flatMap fun a =>
        [Gate.toffoli (e₀ a) (x 0) (e₁ a), Gate.cnot (e₁ a) (e₀ a)]) z₁ (e₀ a) =
          (z₁ (e₀ a) && !z₁ (x 0))) ∧
        listFn ((allBits k).flatMap fun a =>
          [Gate.toffoli (e₀ a) (x 0) (e₁ a), Gate.cnot (e₁ a) (e₀ a)]) z₁ (e₁ a) =
          (z₁ (e₀ a) && z₁ (x 0)) := by
      intro a
      have hz₁e₁ : z₁ (e₁ a) = false := by
        rw [ih2 _ (fun b h => he01 b a h)]; exact hz _
      have hne1 : e₀ a ≠ e₁ a := he01 a a
      have hx0 : x 0 ≠ e₁ a := hxe 0 _
      have hx0' : x 0 ≠ e₀ a := hxe 0 _
      have c1 : ¬(e₀ a = e₁ a ∨ x 0 = e₁ a) := fun h => h.elim hne1 hx0
      have c2 : ¬(e₁ a = e₀ a) := hne1.symm
      rw [hpar.1 a (mem_allBits k a) (e₀ a) (Or.inl rfl),
        hpar.1 a (mem_allBits k a) (e₁ a) (Or.inr rfl)]
      simp only [listFn_cons, listFn_nil, Function.comp_apply, id, Gate.fn, tofFun, cnotFun, c1,
        c2, if_false]
      simp only [Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hx0',
        Function.update_of_ne hne1.symm, Function.update_of_ne hx0, hz₁e₁]
      constructor
      · cases z₁ (e₀ a) <;> cases z₁ (x 0) <;> rfl
      · cases z₁ (e₀ a) <;> cases z₁ (x 0) <;> rfl
    have hx0z : z₁ (x 0) = z (x 0) := ih2 _ (fun b h => hxe 0 _ h.symm)
    refine ⟨fun a => ?_, fun v hv => ?_⟩
    · simp only [decoder, listFn_append, Function.comp_apply]
      rw [← hz₁]
      obtain ⟨b, a', rfl⟩ : ∃ b a', a = Fin.cons b a' :=
        ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
      have hdec : decide (z ∘ x = Fin.cons b a') =
          (decide ((z ∘ fun i => x i.succ) = a') && decide (z (x 0) = b)) := by
        rw [← Bool.decide_and]
        congr 1
        apply propext
        constructor
        · intro h
          refine ⟨funext fun i => ?_, ?_⟩
          · have := congrFun h i.succ; simpa using this
          · have := congrFun h 0; simpa using this
        · rintro ⟨h1, h2⟩
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using h2
          · have := congrFun h1 j; simpa using this
      cases b
      · have h' := (hstage a').1
        rw [show e (Fin.cons false a') = e₀ a' from rfl, h', hdec, ih1, hx0z]
        cases z (x 0) <;> simp
      · have h' := (hstage a').2
        rw [show e (Fin.cons true a') = e₁ a' from rfl, h', hdec, ih1, hx0z]
        cases z (x 0) <;> simp
    · simp only [decoder, listFn_append, Function.comp_apply]
      rw [← hz₁, hpar.2 v (by
        intro a _ h
        rcases h with rfl | rfl
        · exact hv _ rfl
        · exact hv _ rfl)]
      exact ih2 v (fun a h => hv _ h)

end Circ

end Graded
