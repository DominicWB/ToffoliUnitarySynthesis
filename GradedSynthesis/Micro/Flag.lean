import GradedSynthesis.Micro.SLP

/-!
# The signal-flag test as a Boolean program

Inputs `1 + 2 bexp`: the found flag (signal `0`), the data bits `x` (signals `1, …, bexp`) and the
column bits `k` (signals `bexp + 1, …, 2 bexp`). The program computes `fd ∧ [x = k]`: one
`XNOR` per bit, then an `AND` chain started at the found flag (`flagP_eval`). In the leaf circuit
the signal flag is XOR-ed with this value and then flipped, which is the flag update
`t ⊕ [x ≠ k]` of a used address and the flip of an unused one.
-/

namespace Graded

namespace Micro

open SLP

variable (bexp : ℕ)

/-- `1 ⊕ a ⊕ b`. -/
def xnorG (a b : ℕ) : G := ⟨a, b, true, true, true, false⟩

lemma eval_xnorG (a b : ℕ) (s : ℕ → Bool) : (xnorG a b).eval s = decide (s a = s b) := by
  unfold xnorG BGate.eval
  cases s a <;> cases s b <;> rfl

/-- The accumulator signals: the found flag, then the chain. -/
def accIdx : ℕ → ℕ
  | 0 => 0
  | b + 1 => 1 + 2 * bexp + bexp + b

/-- The gates: `bexp` XNORs, then the `AND` chain. -/
def flagGates : List G :=
  (List.range bexp).map (fun b => xnorG (1 + b) (1 + bexp + b)) ++
    (List.range bexp).map (fun b => gAnd (accIdx bexp b) (1 + 2 * bexp + b))

lemma length_flagGates : (flagGates bexp).length = 2 * bexp := by
  simp [flagGates]; ring

lemma accIdx_lt (b : ℕ) : accIdx bexp b < 1 + 2 * bexp + bexp + b := by
  cases b with
  | zero => simp [accIdx]
  | succ b => simp only [accIdx]; omega

/-- **The flag test on its signals.** -/
lemma flag_val (e : ℕ → Bool) :
    ∀ b ≤ bexp, val (1 + 2 * bexp) (flagGates bexp) e (accIdx bexp b) =
      (e 0 && decide (∀ b' < b, e (1 + b') = e (1 + bexp + b'))) := by
  set V := val (1 + 2 * bexp) (flagGates bexp) e with hV
  have hc := consC_val (1 + 2 * bexp) (flagGates bexp) e
  rw [← hV, flagGates, consC_append] at hc
  obtain ⟨h1, h2⟩ := hc
  simp only [List.length_map, List.length_range] at h2
  have hVe : ∀ i < 1 + 2 * bexp, V i = e i := fun i hi => val_of_lt _ _ hi
  have hx : ∀ j < bexp, V (1 + 2 * bexp + j) = decide (e (1 + j) = e (1 + bexp + j)) := by
    intro j hj
    have := h1 j (by simpa using hj)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, evq_of_lt V (by simp [xnorG]; omega) (by simp [xnorG]; omega), eval_xnorG,
      hVe _ (by omega), hVe _ (by omega)]
  have ha : ∀ j < bexp, V (1 + 2 * bexp + bexp + j) = (V (accIdx bexp j) && V (1 + 2 * bexp + j)) := by
    intro j hj
    have := h2 j (by simpa using hj)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, evq_of_lt V (by have := accIdx_lt bexp j; simp; omega) (by simp; omega)]
    simp
  intro b
  induction b with
  | zero =>
    intro _
    show V 0 = _
    rw [hVe 0 (by omega)]
    simp
  | succ b ih =>
    intro hb
    show V (1 + 2 * bexp + bexp + b) = _
    rw [ha b (by omega), ih (by omega), hx b (by omega)]
    have : decide (∀ b' < b + 1, e (1 + b') = e (1 + bexp + b')) =
        (decide (∀ b' < b, e (1 + b') = e (1 + bexp + b')) &&
          decide (e (1 + b) = e (1 + bexp + b))) := by
      by_cases hp : ∀ b' < b, e (1 + b') = e (1 + bexp + b')
      · by_cases hq : e (1 + b) = e (1 + bexp + b)
        · rw [decide_eq_true (fun b' hb' => by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hb' with h | h
            · exact hp b' h
            · subst h; exact hq), decide_eq_true hp, decide_eq_true hq]; rfl
        · rw [decide_eq_false (fun h => hq (h b (by omega))), decide_eq_false hq]; simp
      · rw [decide_eq_false (fun h => hp (fun b' hb' => h b' (by omega))), decide_eq_false hp]
        simp
    rw [this, Bool.and_assoc]

/-- **The flag program.** -/
def flagP : BProg (Fin (1 + 2 * bexp)) (flagGates bexp).length Unit :=
  toBProg (1 + 2 * bexp) (flagGates bexp) (fun _ => accIdx bexp bexp) (fun _ => by
    rw [length_flagGates]
    cases bexp with
    | zero => simp [accIdx]
    | succ b => simp only [accIdx]; omega)

/-- **The flag program computes `fd ∧ [x = k]`.** -/
theorem flagP_eval (u : Bits (Fin (1 + 2 * bexp))) :
    (flagP bexp).eval u () = (extX u 0 &&
      decide (∀ b < bexp, extX u (1 + b) = extX u (1 + bexp + b))) := by
  rw [flagP, toBProg_eval, flag_val bexp _ bexp le_rfl]

end Micro

end Graded
