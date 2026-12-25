import GradedSynthesis.Programs.BoolProg

/-!
# Straight-line Boolean programs with absolute signal indices

A program with `nin` inputs is a list `gs` of two-input gates (`BGate ℕ`, algebraic normal form).
Signals `0, …, nin-1` are the inputs and signal `nin + j` is the value of gate `j`. A gate reads
two signals; a read of a signal that is not yet computed (index at least its own) gives `false`.

* `val nin gs x` — the signal values (well-founded recursion on the index);
* `ConsC V n gs` — the declarative specification of a block of gates placed at offset `n`:
  `V (n + j)` is gate `j` evaluated on `V` clamped below `n + j`. The actual values satisfy it
  (`consC_val`), and blocks compose by concatenation (`consC_append`);
* `toBProg` — the translation into a `BProg` (`Programs/BoolProg.lean`), whose clean reversible
  compilation is already verified; `toBProg_eval` identifies its outputs.
-/

namespace Graded

namespace Micro

namespace SLP

/-- Gates with absolute signal indices. -/
abbrev G := BGate ℕ

/-- `V` restricted to the indices below `q` (later signals read `false`). -/
def clampV (q : ℕ) (V : ℕ → Bool) (i : ℕ) : Bool := if i < q then V i else false

/-- Evaluation of a gate placed at position `q`. -/
def evq (g : G) (q : ℕ) (V : ℕ → Bool) : Bool := g.eval (clampV q V)

lemma clampV_of_lt {q i : ℕ} (V : ℕ → Bool) (h : i < q) : clampV q V i = V i := if_pos h

lemma evq_of_lt {g : G} {q : ℕ} (V : ℕ → Bool) (ha : g.a < q) (hb : g.b < q) :
    evq g q V = g.eval V := by
  unfold evq BGate.eval
  rw [clampV_of_lt V ha, clampV_of_lt V hb]

/-- The signal values of the program `gs` with `nin` inputs `x`. -/
def val (nin : ℕ) (gs : List G) (x : ℕ → Bool) : ℕ → Bool
  | i =>
    if i < nin then x i else
      if hj : i - nin < gs.length then
        (gs[i - nin]).eval (fun k => if hk : k < i then val nin gs x k else false)
      else false
termination_by i => i

lemma val_of_lt {nin : ℕ} (gs : List G) (x : ℕ → Bool) {i : ℕ} (h : i < nin) :
    val nin gs x i = x i := by
  rw [val, if_pos h]

lemma val_gate {nin : ℕ} (gs : List G) (x : ℕ → Bool) {j : ℕ} (hj : j < gs.length) :
    val nin gs x (nin + j) = evq gs[j] (nin + j) (val nin gs x) := by
  rw [val, if_neg (by omega)]
  have h1 : nin + j - nin = j := by omega
  have h2 : nin + j - nin < gs.length := by omega
  rw [dif_pos h2]
  unfold evq
  simp only [h1]
  congr 1

/-! ### Declarative specification of blocks -/

/-- The values `V` are consistent with the gates `gs` placed at offset `n`. -/
def ConsC (V : ℕ → Bool) (n : ℕ) (gs : List G) : Prop :=
  ∀ j (hj : j < gs.length), V (n + j) = evq gs[j] (n + j) V

lemma consC_val (nin : ℕ) (gs : List G) (x : ℕ → Bool) : ConsC (val nin gs x) nin gs :=
  fun _ hj => val_gate gs x hj

lemma consC_nil (V : ℕ → Bool) (n : ℕ) : ConsC V n [] := fun j hj => absurd hj (by simp)

lemma consC_cons {V : ℕ → Bool} {n : ℕ} {g : G} {gs : List G} :
    ConsC V n (g :: gs) ↔ V n = evq g n V ∧ ConsC V (n + 1) gs := by
  constructor
  · intro h
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    refine ⟨h0, fun j hj => ?_⟩
    have := h (j + 1) (by simp; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
  · rintro ⟨h0, h1⟩ j hj
    cases j with
    | zero => simpa using h0
    | succ j =>
      have := h1 j (by simp at hj; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

lemma consC_append {V : ℕ → Bool} {n : ℕ} {gs hs : List G} :
    ConsC V n (gs ++ hs) ↔ ConsC V n gs ∧ ConsC V (n + gs.length) hs := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h j (by simp; omega)
      rwa [List.getElem_append_left hj] at this
    · have := h (gs.length + j) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨h1, h2⟩ j hj
    by_cases hj' : j < gs.length
    · rw [List.getElem_append_left hj']
      exact h1 j hj'
    · rw [List.getElem_append_right (by omega)]
      have := h2 (j - gs.length) (by simp at hj; omega)
      have e : n + gs.length + (j - gs.length) = n + j := by omega
      rwa [e] at this

lemma consC_singleton {V : ℕ → Bool} {n : ℕ} {g : G} :
    ConsC V n [g] ↔ V n = evq g n V := by
  rw [consC_cons]
  exact ⟨fun h => h.1, fun h => ⟨h, consC_nil _ _⟩⟩

/-- Blocks of a fixed size placed one after another. -/
lemma consC_flatMap_range {V : ℕ → Bool} {n c : ℕ} (blk : ℕ → List G)
    (hlen : ∀ i, (blk i).length = c) :
    ∀ m, ConsC V n ((List.range m).flatMap blk) ↔ ∀ i < m, ConsC V (n + c * i) (blk i) := by
  intro m
  induction m with
  | zero => simp [consC_nil]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, consC_append, ih, List.flatMap_singleton]
    have hl : ((List.range m).flatMap blk).length = c * m := by
      rw [List.length_flatMap]
      simp [hlen, List.sum_replicate, Nat.mul_comm]
    rw [hl]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h1 i hi
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h m (by omega)⟩

lemma length_flatMap_range (blk : ℕ → List G) {c : ℕ} (hlen : ∀ i, (blk i).length = c) (m : ℕ) :
    ((List.range m).flatMap blk).length = c * m := by
  rw [List.length_flatMap]
  simp [hlen, List.sum_replicate, Nat.mul_comm]

/-! ### Gate constructors -/

/-- `a ∧ b`. -/
def gAnd (a b : ℕ) : G := ⟨a, b, false, false, false, true⟩
/-- `a ⊕ b`. -/
def gXor (a b : ℕ) : G := ⟨a, b, false, true, true, false⟩
/-- `a ∨ b`. -/
def gOr (a b : ℕ) : G := ⟨a, b, false, true, true, true⟩
/-- `a ∧ ¬b`. -/
def gAndN (a b : ℕ) : G := ⟨a, b, false, true, false, true⟩
/-- `¬a ∨ b`. -/
def gNOr (a b : ℕ) : G := ⟨a, b, true, true, false, true⟩
/-- `¬a ∧ b`. -/
def gNAnd (a b : ℕ) : G := ⟨a, b, false, false, true, true⟩
/-- The constant `c`. -/
def gConst (c : Bool) : G := ⟨0, 0, c, false, false, false⟩

@[simp] lemma eval_gAnd (a b : ℕ) (s : ℕ → Bool) : (gAnd a b).eval s = (s a && s b) := by
  simp [gAnd, BGate.eval]
@[simp] lemma eval_gXor (a b : ℕ) (s : ℕ → Bool) : (gXor a b).eval s = xor (s a) (s b) := by
  simp [gXor, BGate.eval]
@[simp] lemma eval_gOr (a b : ℕ) (s : ℕ → Bool) : (gOr a b).eval s = (s a || s b) := by
  simp only [gOr, BGate.eval]; cases s a <;> cases s b <;> rfl
@[simp] lemma eval_gAndN (a b : ℕ) (s : ℕ → Bool) : (gAndN a b).eval s = (s a && !s b) := by
  simp only [gAndN, BGate.eval]; cases s a <;> cases s b <;> rfl
@[simp] lemma eval_gNOr (a b : ℕ) (s : ℕ → Bool) : (gNOr a b).eval s = (!s a || s b) := by
  simp only [gNOr, BGate.eval]; cases s a <;> cases s b <;> rfl
@[simp] lemma eval_gNAnd (a b : ℕ) (s : ℕ → Bool) : (gNAnd a b).eval s = (!s a && s b) := by
  simp only [gNAnd, BGate.eval]; cases s a <;> cases s b <;> rfl
@[simp] lemma eval_gConst (c : Bool) (s : ℕ → Bool) : (gConst c).eval s = c := by
  simp only [gConst, BGate.eval]; cases c <;> rfl

@[simp] lemma gAnd_a (a b : ℕ) : (gAnd a b).a = a := rfl
@[simp] lemma gAnd_b (a b : ℕ) : (gAnd a b).b = b := rfl
@[simp] lemma gXor_a (a b : ℕ) : (gXor a b).a = a := rfl
@[simp] lemma gXor_b (a b : ℕ) : (gXor a b).b = b := rfl
@[simp] lemma gOr_a (a b : ℕ) : (gOr a b).a = a := rfl
@[simp] lemma gOr_b (a b : ℕ) : (gOr a b).b = b := rfl
@[simp] lemma gAndN_a (a b : ℕ) : (gAndN a b).a = a := rfl
@[simp] lemma gAndN_b (a b : ℕ) : (gAndN a b).b = b := rfl
@[simp] lemma gNOr_a (a b : ℕ) : (gNOr a b).a = a := rfl
@[simp] lemma gNOr_b (a b : ℕ) : (gNOr a b).b = b := rfl
@[simp] lemma gNAnd_a (a b : ℕ) : (gNAnd a b).a = a := rfl
@[simp] lemma gNAnd_b (a b : ℕ) : (gNAnd a b).b = b := rfl

lemma evq_gConst (c : Bool) (q : ℕ) (V : ℕ → Bool) : evq (gConst c) q V = c := by
  unfold evq; simp

lemma evq_gAnd (V : ℕ → Bool) {a b q : ℕ} (ha : a < q) (hb : b < q) :
    evq (gAnd a b) q V = (V a && V b) := by rw [evq_of_lt V ha hb]; simp
lemma evq_gXor (V : ℕ → Bool) {a b q : ℕ} (ha : a < q) (hb : b < q) :
    evq (gXor a b) q V = xor (V a) (V b) := by rw [evq_of_lt V ha hb]; simp
lemma evq_gOr (V : ℕ → Bool) {a b q : ℕ} (ha : a < q) (hb : b < q) :
    evq (gOr a b) q V = (V a || V b) := by rw [evq_of_lt V ha hb]; simp
lemma evq_gAndN (V : ℕ → Bool) {a b q : ℕ} (ha : a < q) (hb : b < q) :
    evq (gAndN a b) q V = (V a && !V b) := by rw [evq_of_lt V ha hb]; simp
lemma evq_gNOr (V : ℕ → Bool) {a b q : ℕ} (ha : a < q) (hb : b < q) :
    evq (gNOr a b) q V = (!V a || V b) := by rw [evq_of_lt V ha hb]; simp
lemma evq_gNAnd (V : ℕ → Bool) {a b q : ℕ} (ha : a < q) (hb : b < q) :
    evq (gNAnd a b) q V = (!V a && V b) := by rw [evq_of_lt V ha hb]; simp

/-- Evaluation at a position after both inputs. -/
lemma evq_two {g : G} {q : ℕ} (V : ℕ → Bool) (ha : g.a < q) (hb : g.b < q) :
    evq g q V = g.eval V := evq_of_lt V ha hb

/-! ### Translation into a `BProg` -/

/-- Translation of a read of signal `i` by gate `j`. -/
def trI (nin : ℕ) {ng : ℕ} (j : Fin ng) (i : ℕ) : Fin nin ⊕ Fin ng :=
  if h : i < nin then .inl ⟨i, h⟩
  else if h' : i - nin < j.val then .inr ⟨i - nin, by omega⟩ else .inr j

/-- The `BProg` of a straight-line program with outputs `out` (signal indices). -/
def toBProg (nin : ℕ) (gs : List G) {O : Type*} (out : O → ℕ)
    (hout : ∀ o, out o < nin + gs.length) : BProg (Fin nin) gs.length O where
  gate j := ⟨trI nin j (gs[j]).a, trI nin j (gs[j]).b, (gs[j]).c₀, (gs[j]).c₁, (gs[j]).c₂,
    (gs[j]).c₃⟩
  out o := if h : out o < nin then .inl ⟨out o, h⟩ else .inr ⟨out o - nin, by
    have := hout o; omega⟩

/-- Inputs of a `Fin nin`-indexed assignment as a function of signal indices. -/
def extX {nin : ℕ} (x : Bits (Fin nin)) (i : ℕ) : Bool := if h : i < nin then x ⟨i, h⟩ else false

namespace BProgAux

variable {I O : Type*} {ng : ℕ}

lemma runList_append (P : BProg I ng O) (x : Bits I) (l₁ l₂ : List (Fin ng))
    (acc : Bits (Fin ng)) :
    P.runList x (l₁ ++ l₂) acc = P.runList x l₂ (P.runList x l₁ acc) := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons j l₁ ih => exact ih _

end BProgAux

lemma take_finRange_succ {ng m : ℕ} (hm : m < ng) :
    (List.finRange ng).take (m + 1) = (List.finRange ng).take m ++ [⟨m, hm⟩] := by
  rw [List.take_succ]
  congr 1
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp

theorem toBProg_run (nin : ℕ) (gs : List G) {O : Type*} (out : O → ℕ)
    (hout : ∀ o, out o < nin + gs.length) (x : Bits (Fin nin)) :
    (toBProg nin gs out hout).run x = fun j : Fin gs.length => val nin gs (extX x) (nin + j.val) := by
  set P := toBProg nin gs out hout with hP
  set V := val nin gs (extX x) with hV
  have key : ∀ m, m ≤ gs.length →
      P.runList x ((List.finRange gs.length).take m) (fun _ => false) =
        fun j : Fin gs.length => if j.val < m then V (nin + j.val) else false := by
    intro m
    induction m with
    | zero => intro _; funext j; simp [BProg.runList]
    | succ m ih =>
      intro hm
      rw [take_finRange_succ (by omega), BProgAux.runList_append, ih (by omega)]
      simp only [BProg.runList]
      funext j
      by_cases hj : j = ⟨m, by omega⟩
      · subst hj
        simp only [Function.update_self, lt_add_iff_pos_right, Nat.lt_irrefl, if_true,
          Nat.lt_succ_self]
        have hg := val_gate (nin := nin) gs (extX x) (show m < gs.length by omega)
        rw [← hV] at hg
        rw [hg]
        unfold evq BGate.eval
        have hread : ∀ i : ℕ, Sum.elim x (fun j : Fin gs.length =>
            if j.val < m then V (nin + j.val) else false) (trI nin ⟨m, by omega⟩ i) =
            clampV (nin + m) V i := by
          intro i
          unfold trI clampV
          by_cases h1 : i < nin
          · rw [dif_pos h1, if_pos (by omega), hV, val_of_lt _ _ h1]
            simp [extX, h1]
          · rw [dif_neg h1]
            by_cases h2 : i - nin < m
            · rw [dif_pos h2, if_pos (by omega)]
              simp only [Sum.elim_inr, h2, if_true]
              congr 1; omega
            · rw [dif_neg h2, if_neg (by omega)]
              simp
        simp only [P, toBProg, BGate.eval, hread]
        rfl
      · rw [Function.update_of_ne hj]
        have : j.val ≠ m := fun h => hj (Fin.ext h)
        by_cases hjm : j.val < m
        · rw [if_pos hjm, if_pos (by omega)]
        · rw [if_neg hjm, if_neg (by omega)]
  have := key gs.length le_rfl
  rw [List.take_of_length_le (by simp)] at this
  unfold BProg.run
  rw [this]
  funext j
  rw [if_pos j.isLt]

theorem toBProg_eval (nin : ℕ) (gs : List G) {O : Type*} (out : O → ℕ)
    (hout : ∀ o, out o < nin + gs.length) (x : Bits (Fin nin)) (o : O) :
    (toBProg nin gs out hout).eval x o = val nin gs (extX x) (out o) := by
  unfold BProg.eval
  rw [toBProg_run]
  simp only [toBProg]
  by_cases h : out o < nin
  · rw [dif_pos h]
    simp [val_of_lt _ _ h, extX, h]
  · rw [dif_neg h]
    simp only [Sum.elim_inr]
    congr 1; omega

end SLP

end Micro

end Graded
