import GradedSynthesis.Precision.Upper

/-!
# Batched selection for the width trade-off (Proposition E.1, Appendix E, Eqs. (E15)–(E17))

When `P > d²` the selection of the `P` programs is split into batches of `m` programs,
`m = min(P, d²)`. The batches are visited by a depth-first traversal of the high label bits: at
each internal vertex the two subtrees are run one after the other, each with the mode bits masked
by the current label bit. The masked modes are temporary bits computed from the persistent modes
and erased afterwards, so a disabled half acts as the identity on every input and the record
scalars stay common to all labels and modes.

* `dbl`, `implements_dbl`: one selection over `L + 1` label bits from two selections over `L` label
  bits that share their temporaries, with `8` extra Toffolis and `12` extra operations
  (`tofCount_dbl`, `opCount_dbl`, `elem_dbl`) and two extra qubits.
* `modeSelect_mul_of_comm`: two mode selections with commuting programs compose label by label.
* `select_ext`: for at least 4095 data wires and `L ≥ b`, the selection of `2^L` interface programs from `2^{L−b}` interface
  selections of `2^b` programs, with temporaries shared by all batches (`implements_mapT`).
* `exists_witness_trade`: the circuit of Section 9 with the batched selection,
  `2^b = min(P, d²)` (`bOf`), and its resource data `TradeData`.
* `exists_witness_trade_out`: the same circuit for a promised input `M`, a witness for a unitary
  `U₀` within `2^{−p−6}` of `M` whose channel is within `2^{−p}` of every such unitary.
* `trade_bounds_of_data`: for `N ≥ 2` and `p ≥ 1`, the bounds of Appendix E, Eqs. (E15)–(E17) from the resource data `TradeData`, with
  the scalar estimates `batch_tB_le`, `tB_le_min`, `batch_gB_le`, `kOf_le_logb` and
  `trade_scalars`; `trade_of_scheme`, `trade_of_fixedAccuracy`:
  `FixedAccuracyStatement → TradeStatement`.
* `TradeOutputStatement`, `tradeOutput_of_scheme`, `tradeOutput_of_fixedAccuracy`: Proposition E.1
  for `N ≥ 2`, `p ≥ 1` and `M` within `ρ = 2^{−p−6}` of a unitary, with one circuit for all compatible unitaries; `trade_of_tradeOutput`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace Graded

namespace Batch

open Precision

/-! ### Entries of a mode selection -/

section Entries

variable {R : Type} [Fintype R] [DecidableEq R] {L : ℕ}

/-- The persistent wires of a selection with `L` label bits: two mode bits, the labels and the
target. -/
abbrev PS (L : ℕ) (R : Type) := Fin 2 ⊕ (Fin L ⊕ R)

omit [Fintype R] [DecidableEq R] in
lemma fun_sum_eq_iff {α β γ : Type*} (f g : α ⊕ β → γ) :
    f = g ↔ f ∘ Sum.inl = g ∘ Sum.inl ∧ f ∘ Sum.inr = g ∘ Sum.inr := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext x
    rcases x with x | x
    · exact congrFun h1 x
    · exact congrFun h2 x

lemma modeSelect_apply (W : Bits (Fin L) → Op R) (a b : Bits (PS L R)) :
    modeSelect W a b =
      if a ∘ Sum.inl = b ∘ Sum.inl ∧ (a ∘ Sum.inr) ∘ Sum.inl = (b ∘ Sum.inr) ∘ Sum.inl then
        modeOp (W ((a ∘ Sum.inr) ∘ Sum.inl)) (a ∘ Sum.inl) ((a ∘ Sum.inr) ∘ Sum.inr)
          ((b ∘ Sum.inr) ∘ Sum.inr)
      else 0 := by
  simp only [modeSelect, selectOp, Matrix.of_apply]
  by_cases hm : a ∘ Sum.inl = b ∘ Sum.inl
  · rw [if_pos hm]
    by_cases hl : (a ∘ Sum.inr) ∘ Sum.inl = (b ∘ Sum.inr) ∘ Sum.inl
    · rw [if_pos ⟨hm, hl⟩]
      have hi : a ∘ Sum.inr = b ∘ Sum.inr ↔ (a ∘ Sum.inr) ∘ Sum.inr = (b ∘ Sum.inr) ∘ Sum.inr := by
        rw [fun_sum_eq_iff (a ∘ Sum.inr)]
        exact ⟨fun h => h.2, fun h => ⟨hl, h⟩⟩
      simp only [modeOp]
      split_ifs <;> simp [hl, hi, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply]
    · rw [if_neg (fun h => hl h.2)]
      have hi : ¬ a ∘ Sum.inr = b ∘ Sum.inr := by
        rw [fun_sum_eq_iff (a ∘ Sum.inr)]
        exact fun h => hl h.1
      simp only [modeOp]
      split_ifs <;> simp [hl, hi, Ne.symm hl, Matrix.conjTranspose_apply, Matrix.of_apply]
  · rw [if_neg hm, if_neg (fun h => hm h.1)]

lemma modeOp_one (μ : Bits (Fin 2)) : modeOp (1 : Op R) μ = 1 := by
  simp only [modeOp]
  split_ifs <;> simp

lemma modeOp_mul_of_comm {A B : Op R} (h : A * B = B * A) (μ : Bits (Fin 2)) :
    modeOp A μ * modeOp B μ = modeOp (A * B) μ := by
  simp only [modeOp]
  split_ifs
  · rfl
  · rw [← Matrix.conjTranspose_mul, h]
  · simp

/-- **Composition of two mode selections** whose programs commute label by label. -/
theorem modeSelect_mul_of_comm {A B : Bits (Fin L) → Op R} (h : ∀ y, A y * B y = B y * A y) :
    modeSelect A * modeSelect B = modeSelect fun y => A y * B y := by
  ext a b
  rw [Matrix.mul_apply, modeSelect_apply]
  simp_rw [modeSelect_apply A, modeSelect_apply B]
  by_cases hab : a ∘ Sum.inl = b ∘ Sum.inl ∧ (a ∘ Sum.inr) ∘ Sum.inl = (b ∘ Sum.inr) ∘ Sum.inl
  · rw [if_pos hab, ← modeOp_mul_of_comm (h _), Matrix.mul_apply]
    -- the intermediate states share the modes and labels of `a`
    let emb : Bits R → Bits (PS L R) := fun r =>
      Sum.elim (a ∘ Sum.inl) (Sum.elim ((a ∘ Sum.inr) ∘ Sum.inl) r)
    have hemb : Function.Injective emb := by
      intro r r' hr
      funext x
      have := congrFun hr (Sum.inr (Sum.inr x))
      simpa [emb] using this
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun r _ r' _ hr => hemb hr)]
      apply Finset.sum_congr rfl
      intro r _
      have e1 : emb r ∘ Sum.inl = a ∘ Sum.inl := rfl
      have e2 : (emb r ∘ Sum.inr) ∘ Sum.inl = (a ∘ Sum.inr) ∘ Sum.inl := rfl
      have e3 : (emb r ∘ Sum.inr) ∘ Sum.inr = r := rfl
      rw [if_pos ⟨e1.symm, e2.symm⟩, e1, e2, e3, if_pos ⟨hab.1, hab.2⟩]
    · intro u _ hu
      have hne : ¬ (a ∘ Sum.inl = u ∘ Sum.inl ∧
          (a ∘ Sum.inr) ∘ Sum.inl = (u ∘ Sum.inr) ∘ Sum.inl) := by
        rintro ⟨h1, h2⟩
        apply hu
        refine Finset.mem_image.2 ⟨(u ∘ Sum.inr) ∘ Sum.inr, Finset.mem_univ _, ?_⟩
        funext x
        rcases x with j | i | r
        · exact congrFun h1 j
        · exact congrFun h2 i
        · rfl
      rw [if_neg hne, zero_mul]
  · rw [if_neg hab]
    apply Finset.sum_eq_zero
    intro u _
    by_cases h1 : a ∘ Sum.inl = u ∘ Sum.inl ∧ (a ∘ Sum.inr) ∘ Sum.inl = (u ∘ Sum.inr) ∘ Sum.inl
    · rw [if_pos h1]
      have h2 : ¬ (u ∘ Sum.inl = b ∘ Sum.inl ∧
          (u ∘ Sum.inr) ∘ Sum.inl = (b ∘ Sum.inr) ∘ Sum.inl) := by
        rintro ⟨h3, h4⟩
        exact hab ⟨h1.1.trans h3, h1.2.trans h4⟩
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

end Entries

/-! ### The doubled selection -/

section Double

variable {R : Type} [Fintype R] [DecidableEq R] {L t : ℕ}

/-- The middle layout of the doubled selection: the persistent wires for `L + 1` labels and two
masked mode bits. -/
abbrev QS (L : ℕ) (R : Type) := PS (L + 1) R ⊕ Fin 2

/-- The wires of the doubled selection: persistent wires, the two masked mode bits and the shared
temporaries of the two halves. -/
abbrev WS (L : ℕ) (R : Type) (t : ℕ) := PS (L + 1) R ⊕ (Fin 2 ⊕ Fin t)

/-- A mode bit, the top label bit and a masked mode bit of the middle layout. -/
abbrev qmu (j : Fin 2) : QS L R := Sum.inl (Sum.inl j)

abbrev qtop : QS L R := Sum.inl (Sum.inr (Sum.inl (Fin.last L)))

abbrev qm (j : Fin 2) : QS L R := Sum.inr j

/-- Mask the modes by the top label bit: `m_j ⊕= μ_j ∧ top`. -/
def mask1 : List (Gate (QS L R)) :=
  [Gate.toffoli (qmu 0) qtop (qm 0), Gate.toffoli (qmu 1) qtop (qm 1)]

/-- Mask the modes by the complement of the top label bit. -/
def mask0 : List (Gate (QS L R)) := [Gate.x qtop] ++ mask1 ++ [Gate.x qtop]

/-- The masking as a basis map: `m_j ⊕= μ_j ∧ [top = c]`. -/
def maskFn (c : Bool) (y : Bits (QS L R)) : Bits (QS L R) :=
  Function.update (Function.update y (qm 0) (xor (y (qm 0)) (y (qmu 0) && decide (y qtop = c))))
    (qm 1) (xor (y (qm 1)) (y (qmu 1) && decide (y qtop = c)))

omit [Fintype R] in
lemma maskFn_qm0 (c : Bool) (y : Bits (QS L R)) :
    maskFn c y (qm 0) = xor (y (qm 0)) (y (qmu 0) && decide (y qtop = c)) := by
  simp [maskFn]

omit [Fintype R] in
lemma maskFn_qm1 (c : Bool) (y : Bits (QS L R)) :
    maskFn c y (qm 1) = xor (y (qm 1)) (y (qmu 1) && decide (y qtop = c)) := by
  simp [maskFn]

omit [Fintype R] in
lemma maskFn_inl (c : Bool) (y : Bits (QS L R)) (v : PS (L + 1) R) :
    maskFn c y (Sum.inl v) = y (Sum.inl v) := by
  simp [maskFn]

omit [Fintype R] in
lemma maskFn_involutive (c : Bool) : Function.Involutive (maskFn (L := L) (R := R) c) := by
  intro y
  funext v
  rcases v with v | j
  · rw [maskFn_inl, maskFn_inl]
  · fin_cases j
    · show maskFn c (maskFn c y) (qm 0) = y (qm 0)
      rw [maskFn_qm0, maskFn_qm0, maskFn_inl, maskFn_inl]
      simp
    · show maskFn c (maskFn c y) (qm 1) = y (qm 1)
      rw [maskFn_qm1, maskFn_qm1, maskFn_inl, maskFn_inl]
      simp

omit [Fintype R] in
lemma listFn_mask1 : Circ.listFn (mask1 : List (Gate (QS L R))) = maskFn true := by
  funext y v
  simp only [mask1, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn,
    tofFun, maskFn]
  rcases v with v | j
  · simp
  · fin_cases j <;> simp

omit [Fintype R] in
lemma listFn_mask0 : Circ.listFn (mask0 : List (Gate (QS L R))) = maskFn false := by
  funext y v
  simp only [mask0, mask1, List.cons_append, List.nil_append,
    Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn, tofFun, xFun, maskFn]
  rcases v with v | j
  · by_cases hv : (Sum.inl v : QS L R) = qtop
    · rw [hv]
      simp
    · simp [hv]
  · fin_cases j <;> simp

omit [Fintype R] [DecidableEq R] in
lemma mask1_classical : ∀ g ∈ (mask1 : List (Gate (QS L R))), Circ.Classical g := by
  simp [mask1, Circ.Classical]

omit [Fintype R] [DecidableEq R] in
lemma mask0_classical : ∀ g ∈ (mask0 : List (Gate (QS L R))), Circ.Classical g := by
  simp [mask0, mask1, Circ.Classical]

lemma listOp_mask1 : Circ.listOp (mask1 : List (Gate (QS L R))) = bemb (maskFn true) := by
  rw [Circ.listOp_classical _ mask1_classical, listFn_mask1]
  rfl

lemma listOp_mask0 : Circ.listOp (mask0 : List (Gate (QS L R))) = bemb (maskFn false) := by
  rw [Circ.listOp_classical _ mask0_classical, listFn_mask0]
  rfl

/-- The wires of a half-selection in the middle layout: its modes are the masked modes and its
labels the low label bits. -/
def hS : PS L R → QS L R :=
  Sum.elim (fun j => Sum.inr j)
    (Sum.elim (fun i => Sum.inl (Sum.inr (Sum.inl i.castSucc)))
      fun r => Sum.inl (Sum.inr (Sum.inr r)))

omit [Fintype R] [DecidableEq R] in
lemma hS_injective : Function.Injective (hS : PS L R → QS L R) := by
  intro a b h
  rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp only [hS, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      Fin.castSucc_inj] at h <;> simp [h]

omit [Fintype R] [DecidableEq R] in
lemma not_mem_range_hS (v : QS L R) :
    (¬∃ a, hS a = v) ↔ v = qmu 0 ∨ v = qmu 1 ∨ v = qtop := by
  constructor
  · intro hv
    rcases v with (j | (i | r)) | j
    · fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · by_cases hi : i = Fin.last L
      · subst hi
        exact Or.inr (Or.inr rfl)
      · exact absurd ⟨Sum.inr (Sum.inl (i.castPred hi)), by simp [hS]⟩ hv
    · exact absurd ⟨Sum.inr (Sum.inr r), rfl⟩ hv
    · exact absurd ⟨Sum.inl j, rfl⟩ hv
  · rintro (rfl | rfl | rfl) ⟨a, ha⟩ <;> rcases a with a | a | a <;>
      simp [hS, Fin.castSucc_ne_last] at ha

omit [Fintype R] [DecidableEq R] in
lemma agreeOff_hS_iff (u v : Bits (QS L R)) :
    AgreeOff hS u v ↔ u (qmu 0) = v (qmu 0) ∧ u (qmu 1) = v (qmu 1) ∧ u qtop = v qtop := by
  constructor
  · intro h
    exact ⟨h _ ((not_mem_range_hS _).2 (Or.inl rfl)),
      h _ ((not_mem_range_hS _).2 (Or.inr (Or.inl rfl))),
      h _ ((not_mem_range_hS _).2 (Or.inr (Or.inr rfl)))⟩
  · rintro ⟨h0, h1, h2⟩ k hk
    rcases (not_mem_range_hS k).1 hk with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2

/-- Clean masked modes. -/
def e2 (x : Bits (PS (L + 1) R)) : Bits (QS L R) := Sum.elim x fun _ => false

omit [Fintype R] [DecidableEq R] in
lemma e2_injective : Function.Injective (e2 : Bits (PS (L + 1) R) → Bits (QS L R)) := by
  intro x x' h
  funext v
  exact congrFun h (Sum.inl v)

/-- The half family: `V` on the labels whose top bit is `c`, the identity elsewhere. -/
def half (c : Bool) (V : Bits (Fin L) → Op R) (y : Bits (Fin (L + 1))) : Op R :=
  if y (Fin.last L) = c then V (fun i => y i.castSucc) else 1

/-- **One half of the doubled selection**: computing the masked modes, running the selection on
them and erasing them acts, on clean masked modes, as the mode selection of the half family. -/
theorem blk (c : Bool) (V : Bits (Fin L) → Op R) :
    bemb (maskFn c) * liftOp hS (modeSelect V) * bemb (maskFn c) *
        bemb (e2 (L := L) (R := R)) =
      bemb e2 * modeSelect (half c V) := by
  ext z x
  rw [Matrix.mul_assoc, bemb_mul_bemb, Matrix.mul_assoc,
    Coins.bemb_mul_entry_of_inv (maskFn_involutive c) (maskFn_involutive c), mul_bemb_apply,
    liftOp_apply hS_injective, Function.comp_apply]
  -- evaluation of the masked states
  have hz : ∀ v : PS (L + 1) R, maskFn c z (Sum.inl v) = z (Sum.inl v) := maskFn_inl c z
  have hx : ∀ v : PS (L + 1) R, maskFn c (e2 x) (Sum.inl v) = x v := fun v => by
    rw [maskFn_inl]; rfl
  have hzm : ∀ j : Fin 2, maskFn c z (qm j) =
      xor (z (qm j)) (z (qmu j) && decide (z qtop = c)) := by
    intro j
    fin_cases j
    · exact maskFn_qm0 c z
    · exact maskFn_qm1 c z
  have hxm : ∀ j : Fin 2, maskFn c (e2 x) (qm j) =
      (x (Sum.inl j) && decide (x (Sum.inr (Sum.inl (Fin.last L))) = c)) := by
    intro j
    fin_cases j
    · show maskFn c (e2 x) (qm 0) = _
      rw [maskFn_qm0]
      simp only [e2, Sum.elim_inl, Sum.elim_inr, Bool.false_xor]
      rfl
    · show maskFn c (e2 x) (qm 1) = _
      rw [maskFn_qm1]
      simp only [e2, Sum.elim_inl, Sum.elim_inr, Bool.false_xor]
      rfl
  have e1 : ((maskFn c z ∘ hS) ∘ Sum.inl : Bits (Fin 2)) =
      fun j => xor (z (qm j)) (z (qmu j) && decide (z qtop = c)) := funext hzm
  have e2' : ((maskFn c (e2 x) ∘ hS) ∘ Sum.inl : Bits (Fin 2)) =
      fun j => (x (Sum.inl j) && decide (x (Sum.inr (Sum.inl (Fin.last L))) = c)) := funext hxm
  have e3 : ((maskFn c z ∘ hS) ∘ Sum.inr) ∘ Sum.inl =
      fun i : Fin L => z (Sum.inl (Sum.inr (Sum.inl i.castSucc))) := funext fun i => hz _
  have e4 : ((maskFn c (e2 x) ∘ hS) ∘ Sum.inr) ∘ Sum.inl =
      fun i : Fin L => x (Sum.inr (Sum.inl i.castSucc)) := funext fun i => hx _
  have e5 : ((maskFn c z ∘ hS) ∘ Sum.inr) ∘ Sum.inr =
      fun r : R => z (Sum.inl (Sum.inr (Sum.inr r))) := funext fun r => hz _
  have e6 : ((maskFn c (e2 x) ∘ hS) ∘ Sum.inr) ∘ Sum.inr =
      fun r : R => x (Sum.inr (Sum.inr r)) := funext fun r => hx _
  have hAiff : AgreeOff hS (maskFn c z) (maskFn c (e2 x)) ↔
      z (qmu 0) = x (Sum.inl 0) ∧ z (qmu 1) = x (Sum.inl 1) ∧
        z qtop = x (Sum.inr (Sum.inl (Fin.last L))) := by
    rw [agreeOff_hS_iff, hz, hz, hz, hx, hx, hx]
  by_cases hm : ∀ j, z (qm j) = false
  · have hze : z = e2 (z ∘ Sum.inl) := by
      funext v
      rcases v with v | j
      · rfl
      · simp [e2, hm j]
    have hR := bemb_mul_apply_of_injective e2_injective (modeSelect (half c V)) (z ∘ Sum.inl) x
    rw [← hze] at hR
    rw [hR, modeSelect_apply (half c V)]
    by_cases hA : AgreeOff hS (maskFn c z) (maskFn c (e2 x))
    · rw [if_pos hA, modeSelect_apply V, e1, e2', e3, e4, e5, e6]
      obtain ⟨h0, h1, h2⟩ := hAiff.1 hA
      have hmodes : (fun j : Fin 2 => xor (z (qm j)) (z (qmu j) && decide (z qtop = c))) =
          fun j => (x (Sum.inl j) && decide (x (Sum.inr (Sum.inl (Fin.last L))) = c)) := by
        funext j
        rw [hm j, Bool.false_xor]
        fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue]
          rw [h0, h2]
        · simp only [Fin.mk_one, Fin.isValue]
          rw [h1, h2]
      have hμ : (z ∘ Sum.inl) ∘ Sum.inl = x ∘ Sum.inl := by
        funext j
        fin_cases j
        · exact h0
        · exact h1
      by_cases hl : (fun i : Fin L => z (Sum.inl (Sum.inr (Sum.inl i.castSucc)))) =
          fun i => x (Sum.inr (Sum.inl i.castSucc))
      · have hlab : ((z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl = (x ∘ Sum.inr) ∘ Sum.inl := by
          funext i
          by_cases hi : i = Fin.last L
          · subst hi
            exact h2
          · have := congrFun hl (i.castPred hi)
            simpa using this
        rw [if_pos ⟨hmodes, hl⟩, if_pos ⟨hμ, hlab⟩]
        unfold half
        simp only [Function.comp_apply]
        by_cases hc : z qtop = c
        · have hmz : (fun j : Fin 2 => xor (z (qm j)) (z (qmu j) && decide (z qtop = c))) =
              (z ∘ Sum.inl) ∘ Sum.inl := by
            funext j
            rw [hm j, Bool.false_xor]
            simp [hc]
          rw [hmz, if_pos hc]
          rfl
        · have hmz : (fun j : Fin 2 => xor (z (qm j)) (z (qmu j) && decide (z qtop = c))) =
              offMode := by
            funext j
            rw [hm j, Bool.false_xor]
            simp [hc, offMode]
          rw [hmz, if_neg hc, modeOp_off, modeOp_one]
          rfl
      · rw [if_neg (fun h => hl h.2), if_neg]
        intro h
        apply hl
        funext i
        exact congrFun h.2 i.castSucc
    · rw [if_neg hA, if_neg]
      intro h
      apply hA
      rw [hAiff]
      exact ⟨congrFun h.1 0, congrFun h.1 1, congrFun h.2 (Fin.last L)⟩
  · obtain ⟨j, hj⟩ := not_forall.1 hm
    have hj' : z (qm j) = true := by simpa using hj
    rw [bemb_mul_apply_of_not_mem]
    · rw [ite_eq_right_iff]
      intro hA
      obtain ⟨h0, h1, h2⟩ := hAiff.1 hA
      rw [modeSelect_apply V, e1, e2', if_neg]
      intro h
      have := congrFun h.1 j
      rw [hj'] at this
      have hcases : ∀ a b : Bool, (xor true (a && b)) ≠ (a && b) := by decide
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue] at this
        rw [h0, h2] at this
        exact hcases _ _ this
      · simp only [Fin.mk_one, Fin.isValue] at this
        rw [h1, h2] at this
        exact hcases _ _ this
    · intro y hy
      have := congrFun hy (qm j)
      rw [hj'] at this
      simp [e2] at this

/-- The family selected by the doubled selection: `W₁` on the labels whose top bit is set, `W₀`
on the others. -/
def joinFam (W₀ W₁ : Bits (Fin L) → Op R) (y : Bits (Fin (L + 1))) : Op R :=
  if y (Fin.last L) = true then W₁ (fun i => y i.castSucc) else W₀ (fun i => y i.castSucc)

lemma half_mul_half (W₀ W₁ : Bits (Fin L) → Op R) (y : Bits (Fin (L + 1))) :
    half true W₁ y * half false W₀ y = joinFam W₀ W₁ y := by
  unfold half joinFam
  cases y (Fin.last L) <;> simp

lemma half_comm (W₀ W₁ : Bits (Fin L) → Op R) (y : Bits (Fin (L + 1))) :
    half true W₁ y * half false W₀ y = half false W₀ y * half true W₁ y := by
  unfold half
  cases y (Fin.last L) <;> simp

/-- The middle layout inside the full wires. -/
def iM : QS L R → WS L R t := Sum.elim Sum.inl fun j => Sum.inr (Sum.inl j)

omit [Fintype R] [DecidableEq R] in
lemma iM_injective : Function.Injective (iM : QS L R → WS L R t) := by
  rintro (a | a) (b | b) h <;> simp [iM] at h <;> simp [h]

/-- The wires of a half circuit in the full layout. -/
def fH : PS L R ⊕ Fin t → WS L R t := Sum.elim (fun p => iM (hS p)) fun j => Sum.inr (Sum.inr j)

omit [Fintype R] [DecidableEq R] in
lemma wc_half : WireCompat (fH (L := L) (R := R) (t := t)) Sum.inl iM hS where
  inj_f := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (hS_injective (iM_injective h))
    · rcases a with a | a | a <;> simp [fH, iM, hS] at h
    · rcases b with b | b | b <;> simp [fH, iM, hS] at h
    · simp only [fH, Sum.elim_inr, Sum.inr.injEq] at h
      rw [h]
  inj_i₁ := Sum.inl_injective
  inj_i₂ := iM_injective
  inj_h := hS_injective
  comm := fun _ => rfl
  temp := by
    rintro (a | a) ha
    · exact absurd ⟨a, rfl⟩ ha
    · rintro ⟨q, hq⟩
      rcases q with q | q <;> simp [iM, fH] at hq

omit [Fintype R] [DecidableEq R] in
lemma wc_mid : WireCompat (iM (L := L) (R := R) (t := t)) id iM id where
  inj_f := iM_injective
  inj_i₁ := Function.injective_id
  inj_i₂ := iM_injective
  inj_h := Function.injective_id
  comm := fun _ => rfl
  temp := fun a ha => absurd ⟨a, rfl⟩ ha

/-- A gate list on the middle layout. -/
lemma implements_mid (gs : List (Gate (QS L R))) :
    Implements ((Circ.ofList gs).map (iM (t := t))) (bemb (zeroExt iM)) (Circ.listOp gs) := by
  have h0 : Implements (Circ.ofList gs) (bemb (zeroExt (id : QS L R → QS L R)))
      (Circ.listOp gs) := by
    apply implements_of_recs (Circ.recs_ofList _)
    rw [bemb_zeroExt_id, Matrix.mul_one, Matrix.one_mul]
  have := h0.map (wc_mid (t := t))
  rwa [liftOp_id] at this

/-- A half circuit in the full layout. -/
lemma implements_half {W : Bits (Fin L) → Op R} {c : Circ (PS L R ⊕ Fin t)}
    (hc : Implements c (cleanEmb (PS L R) (Fin t)) (modeSelect W)) :
    Implements (c.map fH) (bemb (zeroExt (iM (t := t)))) (liftOp hS (modeSelect W)) := by
  rw [cleanEmb_eq] at hc
  exact hc.map wc_half

lemma emb_mid : bemb (zeroExt (iM (L := L) (R := R) (t := t))) * bemb e2 =
    cleanEmb (PS (L + 1) R) (Fin 2 ⊕ Fin t) := by
  rw [bemb_mul_bemb, cleanEmb]
  congr 1
  funext x v
  simp only [Function.comp_apply]
  rcases v with v | j | j
  · exact zeroExt_apply_image iM_injective (e2 x) (Sum.inl v)
  · exact zeroExt_apply_image iM_injective (e2 x) (Sum.inr j)
  · rw [zeroExt_apply_of_not_mem]
    · rfl
    · rintro ⟨q, hq⟩
      rcases q with q | q <;> simp [iM] at hq

/-- **The doubled selection**: mask the modes by the complement of the top label bit, run the
first half, re-mask by the top label bit, run the second half, erase the masked modes. -/
def dbl (c₀ c₁ : Circ (PS L R ⊕ Fin t)) : Circ (WS L R t) :=
  ((Circ.ofList mask0).map iM).seq ((c₀.map fH).seq
    (((Circ.ofList (mask0 ++ mask1)).map iM).seq ((c₁.map fH).seq ((Circ.ofList mask1).map iM))))

/-- **The doubled selection implements the mode selection of the joined family**, on arbitrary
persistent inputs, with the two halves sharing their temporaries. -/
theorem implements_dbl {W₀ W₁ : Bits (Fin L) → Op R} {c₀ c₁ : Circ (PS L R ⊕ Fin t)}
    (h₀ : Implements c₀ (cleanEmb (PS L R) (Fin t)) (modeSelect W₀))
    (h₁ : Implements c₁ (cleanEmb (PS L R) (Fin t)) (modeSelect W₁)) :
    Implements (dbl c₀ c₁) (cleanEmb (PS (L + 1) R) (Fin 2 ⊕ Fin t))
      (modeSelect (joinFam W₀ W₁)) := by
  have h := (implements_mid (t := t) (mask0 (L := L) (R := R))).seq ((implements_half h₀).seq
    ((implements_mid (t := t) (mask0 ++ mask1)).seq ((implements_half h₁).seq
      (implements_mid (t := t) mask1))))
  have hO : Circ.listOp (mask1 : List (Gate (QS L R))) * liftOp hS (modeSelect W₁) *
        Circ.listOp (mask0 ++ mask1) * liftOp hS (modeSelect W₀) * Circ.listOp mask0 =
      (bemb (maskFn true) * liftOp hS (modeSelect W₁) * bemb (maskFn true)) *
        (bemb (maskFn false) * liftOp hS (modeSelect W₀) * bemb (maskFn false)) := by
    rw [Circ.listOp_append, listOp_mask0, listOp_mask1]
    simp only [Matrix.mul_assoc]
  have hE : (Circ.listOp (mask1 : List (Gate (QS L R))) * liftOp hS (modeSelect W₁) *
        Circ.listOp (mask0 ++ mask1) * liftOp hS (modeSelect W₀) * Circ.listOp mask0) *
        bemb e2 = bemb e2 * modeSelect (joinFam W₀ W₁) := by
    have hf : (fun y => half true W₁ y * half false W₀ y) = joinFam W₀ W₁ :=
      funext (half_mul_half W₀ W₁)
    rw [hO, Matrix.mul_assoc, blk false W₀, ← Matrix.mul_assoc, blk true W₁, Matrix.mul_assoc,
      modeSelect_mul_of_comm (half_comm W₀ W₁), hf]
  have h2 := h.cleanup hE
  rw [emb_mid] at h2
  exact h2

omit [Fintype R] [DecidableEq R] in
lemma tofCount_dbl (c₀ c₁ : Circ (PS L R ⊕ Fin t)) :
    (dbl c₀ c₁).tofCount = c₀.tofCount + c₁.tofCount + 8 := by
  simp only [dbl, Circ.tofCount_seq, Circ.tofCount_map, Circ.tofCount_ofList]
  simp [mask0, mask1, Gate.tof]
  ring

omit [Fintype R] [DecidableEq R] in
lemma opCount_dbl (c₀ c₁ : Circ (PS L R ⊕ Fin t)) :
    (dbl c₀ c₁).opCount = c₀.opCount + c₁.opCount + 12 := by
  simp only [dbl, Circ.opCount_seq, Circ.opCount_map, Circ.opCount_ofList]
  simp [mask0, mask1]
  ring

omit [Fintype R] [DecidableEq R] in
lemma mask_elem : ∀ g ∈ (mask0 ++ mask1 : List (Gate (QS L R))), g.Elem := by
  simp [mask0, mask1, Gate.Elem]

omit [Fintype R] [DecidableEq R] in
lemma elem_dbl {c₀ c₁ : Circ (PS L R ⊕ Fin t)} (h₀ : c₀.Elem) (h₁ : c₁.Elem) :
    (dbl c₀ c₁).Elem := by
  have hm0 : ∀ g ∈ (mask0 : List (Gate (QS L R))), g.Elem := fun g hg =>
    mask_elem g (List.mem_append_left _ hg)
  have hm1 : ∀ g ∈ (mask1 : List (Gate (QS L R))), g.Elem := fun g hg =>
    mask_elem g (List.mem_append_right _ hg)
  have hinj := (wc_half (L := L) (R := R) (t := t)).inj_f
  exact ((Circ.elem_ofList hm0).map iM_injective).seq ((h₀.map hinj).seq
    (((Circ.elem_ofList mask_elem).map iM_injective).seq ((h₁.map hinj).seq
      ((Circ.elem_ofList hm1).map iM_injective))))

end Double

/-! ### Relabelling the temporaries -/

section Temps

variable {P T T' : Type} [Fintype P] [DecidableEq P] [Fintype T] [DecidableEq T] [Fintype T']
  [DecidableEq T']

omit [Fintype P] [DecidableEq P] [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] in
lemma wc_temps {g : T → T'} (hg : Function.Injective g) :
    WireCompat (Sum.map id g : P ⊕ T → P ⊕ T') Sum.inl Sum.inl id where
  inj_f := Sum.map_injective.2 ⟨Function.injective_id, hg⟩
  inj_i₁ := Sum.inl_injective
  inj_i₂ := Sum.inl_injective
  inj_h := Function.injective_id
  comm := fun _ => rfl
  temp := by
    rintro (a | a) ha
    · exact absurd ⟨a, rfl⟩ ha
    · rintro ⟨q, hq⟩
      simp at hq

/-- An implementation with its temporaries relabelled injectively (for instance into a larger
shared register). -/
lemma implements_mapT {c : Circ (P ⊕ T)} {V : Op P} (hc : Implements c (cleanEmb P T) V)
    {g : T → T'} (hg : Function.Injective g) :
    Implements (c.map (Sum.map id g)) (cleanEmb P T') V := by
  rw [cleanEmb_eq] at hc ⊢
  have := hc.map (wc_temps (P := P) hg)
  rwa [liftOp_id] at this

end Temps

/-! ### Batched selection of the interface programs -/

section Interface

variable (S : ProgScheme) (D : Type) [Fintype D] [DecidableEq D]

/-- The work of the interface at `D`. -/
abbrev wk : ℕ := S.work (Fintype.card D)

/-- The resource bounds of the interface selection for `2^b` programs. -/
noncomputable def tB (b : ℕ) : ℝ := S.C * (2 ^ Fintype.card D * Real.sqrt (2 ^ b))

noncomputable def gB (b : ℕ) : ℝ :=
  S.C * (((2 : ℝ) ^ Fintype.card D) ^ 2 * 2 ^ b / Real.logb 2 (2 + 2 ^ Fintype.card D * 2 ^ b))

/-- **The batched selection.** For at least 4095 data wires and `L ≥ b`, the mode selection of any `2^L` interface programs
is implemented by one elementary circuit built from `2^{L−b}` interface selections of `2^b`
programs each, visited by the doubled selection: at most `2^{L−b}` times the Toffoli and
operation bounds of one batch, plus `8` Toffolis and `12` operations per internal vertex, with
temporaries shared by all batches and two masked mode bits per level. -/
theorem select_ext (hD : 4095 ≤ Fintype.card D) (b : ℕ) :
    ∀ L, b ≤ L → ∀ xs : Bits (Fin L) → S.Desc D,
      ∃ (t : ℕ) (cs : Circ ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (wk S D)))) ⊕ Fin t)),
        cs.Elem ∧
        Implements cs (cleanEmb (Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (wk S D)))) (Fin t))
          (modeSelect fun y => S.unit (xs y)) ∧
        (cs.tofCount : ℝ) ≤ 2 ^ (L - b) * tB S D b + 8 * (2 ^ (L - b) - 1) ∧
        (t : ℝ) ≤ tB S D b + 2 * ((L - b : ℕ) : ℝ) ∧
        (cs.opCount : ℝ) ≤ 2 ^ (L - b) * gB S D b + 12 * (2 ^ (L - b) - 1) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base =>
    intro xs
    obtain ⟨t, cs, hel, himp, htof, hwid, hops⟩ := S.select D hD b xs
    refine ⟨t, cs, hel, himp, ?_, ?_, ?_⟩
    · rw [Nat.sub_self, pow_zero, one_mul]
      simp only [tB]
      linarith
    · rw [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
      simp only [tB]
      refine le_trans ?_ hwid
      simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
      have : (0 : ℝ) ≤ (2 + (b + (Fintype.card D + wk S D)) : ℕ) := Nat.cast_nonneg _
      push_cast at this ⊢
      linarith
    · rw [Nat.sub_self, pow_zero, one_mul]
      simp only [gB]
      have : ((t + cs.opCount : ℕ) : ℝ) = (t : ℝ) + cs.opCount := by push_cast; ring
      rw [this] at hops
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
      linarith
  | succ L hL ih =>
    intro xs
    obtain ⟨t₀, c₀, he₀, hi₀, hT₀, hw₀, hO₀⟩ := ih fun y => xs (Fin.snoc y false)
    obtain ⟨t₁, c₁, he₁, hi₁, hT₁, hw₁, hO₁⟩ := ih fun y => xs (Fin.snoc y true)
    set tm := max t₀ t₁ with htm
    have hi₀' := implements_mapT hi₀ (Fin.castLE_injective (le_max_left t₀ t₁))
    have hi₁' := implements_mapT hi₁ (Fin.castLE_injective (le_max_right t₀ t₁))
    have hd := implements_dbl hi₀' hi₁'
    have hfam : joinFam (fun y => S.unit (xs (Fin.snoc y false)))
        (fun y => S.unit (xs (Fin.snoc y true))) = fun y => S.unit (xs y) := by
      funext y
      have hy : Fin.snoc (α := fun _ => Bool) (fun i => y i.castSucc) (y (Fin.last L)) = y :=
        Fin.snoc_init_self (α := fun _ => Bool) y
      unfold joinFam
      cases h : y (Fin.last L)
      · rw [h] at hy
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hy]
      · rw [h] at hy
        simp only [↓reduceIte]
        rw [hy]
    rw [hfam] at hd
    have hd' := implements_mapT hd (finSumFinEquiv (m := 2) (n := tm)).injective
    refine ⟨2 + tm, (dbl (c₀.map (Sum.map id (Fin.castLE (le_max_left t₀ t₁))))
      (c₁.map (Sum.map id (Fin.castLE (le_max_right t₀ t₁))))).map
        (Sum.map id finSumFinEquiv), ?_, hd', ?_, ?_, ?_⟩
    · exact (elem_dbl (he₀.map (wc_temps (P := Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (wk S D))))
        (Fin.castLE_injective (le_max_left t₀ t₁))).inj_f)
        (he₁.map (wc_temps (P := Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (wk S D))))
        (Fin.castLE_injective (le_max_right t₀ t₁))).inj_f)).map
        (wc_temps (P := Fin 2 ⊕ (Fin (L + 1) ⊕ (D ⊕ Fin (wk S D))))
          (finSumFinEquiv (m := 2) (n := tm)).injective).inj_f
    · rw [Circ.tofCount_map, tofCount_dbl, Circ.tofCount_map, Circ.tofCount_map]
      have e : L + 1 - b = (L - b) + 1 := by omega
      rw [e, pow_succ]
      push_cast
      nlinarith
    · have e : L + 1 - b = (L - b) + 1 := by omega
      rw [e]
      have : ((2 + tm : ℕ) : ℝ) = 2 + (tm : ℝ) := by push_cast; ring
      rw [this]
      rcases le_total t₀ t₁ with h | h
      · rw [htm, max_eq_right h]
        push_cast
        linarith
      · rw [htm, max_eq_left h]
        push_cast
        linarith
    · rw [Circ.opCount_map, opCount_dbl, Circ.opCount_map, Circ.opCount_map]
      have e : L + 1 - b = (L - b) + 1 := by omega
      rw [e, pow_succ]
      push_cast
      nlinarith

end Interface

/-! ### The width trade-off of Appendix E, Eqs. (E15)–(E17) -/

section Trade

open Upper Amp

/-- The batch label width: `2^b = min(P, d²)` with `P = 2^{k+1}` and `d = 2^q`. -/
def bOf (N p : ℕ) : ℕ := min (kOf p + 1) (2 * qOf N)

lemma bOf_le (N p : ℕ) : bOf N p ≤ kOf p + 1 := min_le_left _ _

/-- **The resource data of the batched circuit**: the batched selection with its bounds
(`select_ext`), the exact counts of the amplified word built on it, and its width. -/
def TradeData (S : ProgScheme) (N p : ℕ) {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}
    (wit : GradedWitness N U ε) : Prop :=
  ∃ (t : ℕ) (cs : Circ ((Fin 2 ⊕ (Fin (kOf p + 1) ⊕ (Fin (qOf N) ⊕
      Fin (S.work (Fintype.card (Fin (qOf N))))))) ⊕ Fin t)),
    ((cs.tofCount : ℝ) ≤ 2 ^ (kOf p + 1 - bOf N p) * tB S (Fin (qOf N)) (bOf N p) +
        8 * (2 ^ (kOf p + 1 - bOf N p) - 1) ∧
      (t : ℝ) ≤ tB S (Fin (qOf N)) (bOf N p) + 2 * ((kOf p + 1 - bOf N p : ℕ) : ℝ) ∧
      (cs.opCount : ℝ) ≤ 2 ^ (kOf p + 1 - bOf N p) * gB S (Fin (qOf N)) (bOf N p) +
        12 * (2 ^ (kOf p + 1 - bOf N p) - 1)) ∧
    wit.tofCount = (cAmp cs).tofCount ∧ wit.circ.opCount = (cAmp cs).opCount ∧
    wit.width = qOf N + (S.work (Fintype.card (Fin (qOf N))) + (kOf p + 2 + 3)) +
      (t + (kOf p + 4 + (S.work (Fintype.card (Fin (qOf N))) + kOf p + 4))) ∧
    wit.prepCount ≤ wit.width

/-- **The batched circuit for `U` at error `2^{−p}`**: the construction of `exists_witness_sel`
with the batched selection of batch width `b = bOf N p`. -/
theorem exists_witness_trade (S : ProgScheme) {N : ℕ} (p : ℕ) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ wit : GradedWitness N U ((1 / 2 : ℝ) ^ p), wit.circ.Elem ∧ TradeData S N p wit := by
  have hD : 4095 ≤ Fintype.card (Fin (qOf N)) := by
    rw [Fintype.card_fin, qOf]
    exact le_max_left _ _
  obtain ⟨wit, hel, hd, -⟩ := exists_witness_sel S p
    (fun t cs => (cs.tofCount : ℝ) ≤ 2 ^ (kOf p + 1 - bOf N p) * tB S (Fin (qOf N)) (bOf N p) +
        8 * (2 ^ (kOf p + 1 - bOf N p) - 1) ∧
      (t : ℝ) ≤ tB S (Fin (qOf N)) (bOf N p) + 2 * ((kOf p + 1 - bOf N p : ℕ) : ℝ) ∧
      (cs.opCount : ℝ) ≤ 2 ^ (kOf p + 1 - bOf N p) * gB S (Fin (qOf N)) (bOf N p) +
        12 * (2 ^ (kOf p + 1 - bOf N p) - 1))
    (fun xs => select_ext S (Fin (qOf N)) hD (bOf N p) (kOf p + 1) (bOf_le N p) xs)
    (M := U) hU (by rw [sub_self, norm_zero]; positivity)
  exact ⟨wit, hel, hd⟩

/-- **The batched circuit for a promised input** (Proposition E.1): for every matrix `M` within
`2^{−p−6}` of a unitary `U₀`, one batched circuit, a witness for `U₀` with the resource data
`TradeData`, whose channel is within `2^{−p}` of **every** unitary `U` with
`‖M − U‖ ≤ 2^{−p−6}`. -/
theorem exists_witness_trade_out (S : ProgScheme) {N : ℕ} (p : ℕ)
    {M U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM₀ : ‖M - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) :
    ∃ wit : GradedWitness N U₀ ((1 / 2 : ℝ) ^ p), wit.circ.Elem ∧ TradeData S N p wit ∧
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
        DiamondLE (wit.V * dataEmb N wit.n wit.A) (dataEmb N wit.n wit.A * U)
          ((1 / 2 : ℝ) ^ p) := by
  have hD : 4095 ≤ Fintype.card (Fin (qOf N)) := by
    rw [Fintype.card_fin, qOf]
    exact le_max_left _ _
  obtain ⟨wit, hel, hd, hall⟩ := exists_witness_sel S p
    (fun t cs => (cs.tofCount : ℝ) ≤ 2 ^ (kOf p + 1 - bOf N p) * tB S (Fin (qOf N)) (bOf N p) +
        8 * (2 ^ (kOf p + 1 - bOf N p) - 1) ∧
      (t : ℝ) ≤ tB S (Fin (qOf N)) (bOf N p) + 2 * ((kOf p + 1 - bOf N p : ℕ) : ℝ) ∧
      (cs.opCount : ℝ) ≤ 2 ^ (kOf p + 1 - bOf N p) * gB S (Fin (qOf N)) (bOf N p) +
        12 * (2 ^ (kOf p + 1 - bOf N p) - 1))
    (fun xs => select_ext S (Fin (qOf N)) hD (bOf N p) (kOf p + 1) (bOf_le N p) xs)
    (M := M) hU₀ hM₀
  exact ⟨wit, hel, hd, hall⟩

/-! #### Scalar estimates -/

section Scalars

variable (S : ProgScheme) {N p : ℕ}

lemma batch_pow_mul (N p : ℕ) :
    (2 : ℝ) ^ (kOf p + 1 - bOf N p) * 2 ^ bOf N p = 2 ^ (kOf p + 1) := by
  rw [← pow_add, Nat.sub_add_cancel (bOf_le N p)]

lemma sqrt_two_pow_two_mul (q : ℕ) : Real.sqrt ((2 : ℝ) ^ (2 * q)) = 2 ^ q := by
  rw [pow_mul', Real.sqrt_sq (by positivity)]

/-- The Toffolis of all batches: `2^{k+1−b} · C d √m ≤ C (d √P + P)`. -/
lemma batch_tB_le :
    (2 : ℝ) ^ (kOf p + 1 - bOf N p) * tB S (Fin (qOf N)) (bOf N p) ≤
      S.C * (2 ^ qOf N * Real.sqrt (2 ^ (kOf p + 1)) + 2 ^ (kOf p + 1)) := by
  have hC := S.C_pos
  unfold tB
  rw [Fintype.card_fin]
  rcases le_total (kOf p + 1) (2 * qOf N) with h | h
  · have hb : bOf N p = kOf p + 1 := min_eq_left h
    rw [hb, Nat.sub_self, pow_zero, one_mul]
    have : (0 : ℝ) ≤ 2 ^ (kOf p + 1) := by positivity
    nlinarith
  · have hb : bOf N p = 2 * qOf N := min_eq_right h
    have e : (2 : ℝ) ^ (kOf p + 1 - bOf N p) * (2 ^ qOf N * Real.sqrt (2 ^ bOf N p)) =
        2 ^ (kOf p + 1) := by
      rw [← batch_pow_mul N p, hb, sqrt_two_pow_two_mul, pow_mul']
      ring
    have : (0 : ℝ) ≤ 2 ^ qOf N * Real.sqrt (2 ^ (kOf p + 1)) := by positivity
    calc (2 : ℝ) ^ (kOf p + 1 - bOf N p) * (S.C * (2 ^ qOf N * Real.sqrt (2 ^ bOf N p)))
        = S.C * 2 ^ (kOf p + 1) := by rw [← e]; ring
      _ ≤ S.C * (2 ^ qOf N * Real.sqrt (2 ^ (kOf p + 1)) + 2 ^ (kOf p + 1)) := by nlinarith

/-- The width of one batch: `C d √m ≤ C min(d √P, d²)`. -/
lemma tB_le_min :
    tB S (Fin (qOf N)) (bOf N p) ≤
      S.C * min (2 ^ qOf N * Real.sqrt (2 ^ (kOf p + 1))) (((2 : ℝ) ^ qOf N) ^ 2) := by
  have hC := S.C_pos
  unfold tB
  rw [Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hd : (0 : ℝ) ≤ 2 ^ qOf N := by positivity
  rcases le_total (kOf p + 1) (2 * qOf N) with h | h
  · have hb : bOf N p = kOf p + 1 := min_eq_left h
    rw [hb]
    apply le_min le_rfl
    rw [sq]
    apply mul_le_mul_of_nonneg_left _ hd
    rw [← sqrt_two_pow_two_mul (qOf N)]
    exact Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)
  · have hb : bOf N p = 2 * qOf N := min_eq_right h
    rw [hb, sqrt_two_pow_two_mul]
    apply le_min _ (le_of_eq (sq _).symm)
    apply mul_le_mul_of_nonneg_left _ hd
    rw [← sqrt_two_pow_two_mul (qOf N)]
    exact Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)

/-- The operations of all batches: `2^{k+1−b} · C d² m / log₂(2 + d m) ≤ C d² P / log₂(2 + d)`. -/
lemma batch_gB_le :
    (2 : ℝ) ^ (kOf p + 1 - bOf N p) * gB S (Fin (qOf N)) (bOf N p) ≤
      S.C * (((2 : ℝ) ^ qOf N) ^ 2 * 2 ^ (kOf p + 1) / Real.logb 2 (2 + 2 ^ qOf N)) := by
  have hC := S.C_pos
  unfold gB
  rw [Fintype.card_fin]
  have hd : (1 : ℝ) ≤ 2 ^ qOf N := one_le_pow₀ (by norm_num)
  have hm : (1 : ℝ) ≤ 2 ^ bOf N p := one_le_pow₀ (by norm_num)
  have hL1 : 0 < Real.logb 2 (2 + 2 ^ qOf N) := Real.logb_pos (by norm_num) (by linarith)
  have hL2 : Real.logb 2 (2 + 2 ^ qOf N) ≤ Real.logb 2 (2 + 2 ^ qOf N * 2 ^ bOf N p) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by nlinarith)
  have e : (2 : ℝ) ^ (kOf p + 1 - bOf N p) *
      (S.C * (((2 : ℝ) ^ qOf N) ^ 2 * 2 ^ bOf N p /
        Real.logb 2 (2 + 2 ^ qOf N * 2 ^ bOf N p))) =
      S.C * (((2 : ℝ) ^ qOf N) ^ 2 * 2 ^ (kOf p + 1) /
        Real.logb 2 (2 + 2 ^ qOf N * 2 ^ bOf N p)) := by
    rw [← batch_pow_mul N p]
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact div_le_div_of_nonneg_left (by positivity) hL1 hL2

lemma batch_le_P : (2 : ℝ) ^ (kOf p + 1 - bOf N p) ≤ 2 ^ (kOf p + 1) :=
  pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

end Scalars

/-- `k + 1 ≤ 4 log₂ (2 + p)` for the label width `k + 1` of the precision `p ≥ 1`, and
`1 ≤ log₂ (2 + p) ≤ 8 p`. -/
lemma kOf_le_logb {p : ℕ} (hp : 1 ≤ p) :
    ((kOf p : ℝ) + 1 ≤ 4 * Real.logb 2 (2 + p)) ∧ 1 ≤ Real.logb 2 (2 + p) ∧
      Real.logb 2 (2 + p) ≤ 8 * p := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hl1 : 1 ≤ Real.logb 2 (2 + (p : ℝ)) := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hP : (2 : ℝ) ^ (kOf p + 1) ≤ 8 * (2 + p) := by
    have := two_pow_kOf_le hp
    have h' : ((2 ^ (kOf p + 1) : ℕ) : ℝ) ≤ ((8 * p : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    linarith
  have hk : ((kOf p : ℝ) + 1) = Real.logb 2 ((2 : ℝ) ^ (kOf p + 1)) := by
    simp [Real.logb_pow]
  have h8 : Real.logb 2 (8 * (2 + (p : ℝ))) = 3 + Real.logb 2 (2 + p) := by
    rw [Real.logb_mul (by norm_num) (by positivity)]
    congr 1
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num]
    simp [Real.logb_pow]
  refine ⟨?_, hl1, ?_⟩
  · rw [hk]
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hP
    rw [h8] at this
    linarith
  · have h1 := logb_two_add_le hp1
    have h2 : Real.sqrt p ≤ p := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    linarith

/-- `N ≤ 8 N² p / log₂ (2 + N)` and `N √p ≤ 8 N² p / log₂ (2 + N)` for `N, p ≥ 1`. -/
lemma sqrt_le_div_logb_N {N p : ℝ} (hN : 1 ≤ N) (hp : 1 ≤ p) :
    N * Real.sqrt p ≤ 8 * (N ^ 2 * p / Real.logb 2 (2 + N)) := by
  have h := sqrt_le_div_logb hN hp
  have hL1 : 0 < Real.logb 2 (2 + N) := Real.logb_pos (by norm_num) (by linarith)
  have hL2 : Real.logb 2 (2 + N) ≤ Real.logb 2 (2 + N * p) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by nlinarith)
  have h3 : N ^ 2 * p / Real.logb 2 (2 + N * p) ≤ N ^ 2 * p / Real.logb 2 (2 + N) :=
    div_le_div_of_nonneg_left (by positivity) hL1 hL2
  linarith

/-- The scalar estimates for the bounds of Appendix E, Eqs. (E15)–(E17), for `N ≥ 2` and `p ≥ 1`. -/
lemma trade_scalars (S : ProgScheme) {N p : ℕ} (hN : 2 ≤ N) (hp : 1 ≤ p) :
    (N : ℝ) * Real.sqrt p ≤ 8 * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N)) ∧
    (N : ℝ) ≤ min ((N : ℝ) * Real.sqrt p) ((N : ℝ) ^ 2) ∧
    min ((N : ℝ) * Real.sqrt p) ((N : ℝ) ^ 2) ≤ 8 * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N)) ∧
    min ((2 : ℝ) ^ qOf N * Real.sqrt (2 ^ (kOf p + 1))) (((2 : ℝ) ^ qOf N) ^ 2) ≤
      3 * aConst ^ 2 * min ((N : ℝ) * Real.sqrt p) ((N : ℝ) ^ 2) ∧
    S.C * (((2 : ℝ) ^ qOf N) ^ 2 * 2 ^ (kOf p + 1) / Real.logb 2 (2 + 2 ^ qOf N)) ≤
      8 * (aConst ^ 2 * S.C) * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N)) ∧
    S.C * (2 : ℝ) ^ qOf N ≤ aConst * S.C * N ∧
    (N : ℝ) ≤ N * Real.sqrt p ∧
    0 ≤ (N : ℝ) ^ 2 * p / Real.logb 2 (2 + N) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hC1 : 1 ≤ S.C := S.one_le_C
  have ha1 : 1 ≤ aConst := one_le_aConst
  have hdN : (2 : ℝ) ^ qOf N ≤ aConst * N := two_pow_qOf_le_aConst (by omega)
  have hNd : (N : ℝ) ≤ 2 ^ qOf N := by exact_mod_cast le_two_pow_qOf N
  have hPp : (2 : ℝ) ^ (kOf p + 1) ≤ 8 * p := by exact_mod_cast two_pow_kOf_le hp
  have hsP : Real.sqrt ((2 : ℝ) ^ (kOf p + 1)) ≤ 3 * Real.sqrt p := by
    have e : (3 : ℝ) * Real.sqrt p = Real.sqrt (9 * p) := by
      rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [e]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsp1 : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.2 hp1
  have hNns : (N : ℝ) ≤ N * Real.sqrt p := by
    have := mul_le_mul_of_nonneg_left hsp1 (by linarith : (0 : ℝ) ≤ N)
    linarith
  have hLpos : 0 < Real.logb 2 (2 + (N : ℝ)) := Real.logb_pos (by norm_num) (by linarith)
  have hΛ0 : 0 ≤ (N : ℝ) ^ 2 * p / Real.logb 2 (2 + N) := div_nonneg (by positivity) hLpos.le
  have hNsΛ := sqrt_le_div_logb_N hN1 hp1
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hN1 (by linarith : (0 : ℝ) ≤ N)
    nlinarith
  have ha2 : aConst ≤ aConst ^ 2 := by
    have := mul_le_mul_of_nonneg_left ha1 (by linarith : (0 : ℝ) ≤ aConst)
    nlinarith
  refine ⟨hNsΛ, le_min hNns hNN, (min_le_left _ _).trans hNsΛ, ?_, ?_, ?_, hNns, hΛ0⟩
  · have h1 : (2 : ℝ) ^ qOf N * Real.sqrt (2 ^ (kOf p + 1)) ≤
        3 * aConst ^ 2 * ((N : ℝ) * Real.sqrt p) := by
      have h := mul_le_mul hdN hsP (by positivity) (by positivity)
      have h' : aConst * N * (3 * Real.sqrt p) ≤ aConst ^ 2 * N * (3 * Real.sqrt p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha2 (by linarith))
          (by positivity)
      calc (2 : ℝ) ^ qOf N * Real.sqrt (2 ^ (kOf p + 1)) ≤ aConst * N * (3 * Real.sqrt p) := h
        _ ≤ aConst ^ 2 * N * (3 * Real.sqrt p) := h'
        _ = 3 * aConst ^ 2 * ((N : ℝ) * Real.sqrt p) := by ring
    have h2 : ((2 : ℝ) ^ qOf N) ^ 2 ≤ 3 * aConst ^ 2 * ((N : ℝ) ^ 2) := by
      have h := pow_le_pow_left₀ (by positivity) hdN 2
      have h3 : (aConst * N) ^ 2 = aConst ^ 2 * (N : ℝ) ^ 2 := by ring
      have h4 : (0 : ℝ) ≤ aConst ^ 2 * (N : ℝ) ^ 2 := by positivity
      linarith
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact min_le_min h1 h2
  · have hL2 : Real.logb 2 (2 + (N : ℝ)) ≤ Real.logb 2 (2 + 2 ^ qOf N) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    have hnum : ((2 : ℝ) ^ qOf N) ^ 2 * 2 ^ (kOf p + 1) ≤ (aConst * N) ^ 2 * (8 * p) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hdN 2) hPp (by positivity) (by positivity)
    have h2 : ((2 : ℝ) ^ qOf N) ^ 2 * 2 ^ (kOf p + 1) / Real.logb 2 (2 + 2 ^ qOf N) ≤
        (aConst * N) ^ 2 * (8 * p) / Real.logb 2 (2 + N) :=
      div_le_div₀ (by positivity) hnum hLpos hL2
    have h3 : (aConst * N) ^ 2 * (8 * p) / Real.logb 2 (2 + N) =
        8 * aConst ^ 2 * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N)) := by ring
    rw [h3] at h2
    have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ S.C)
    calc S.C * (((2 : ℝ) ^ qOf N) ^ 2 * 2 ^ (kOf p + 1) / Real.logb 2 (2 + 2 ^ qOf N))
        ≤ S.C * (8 * aConst ^ 2 * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N))) := this
      _ = 8 * (aConst ^ 2 * S.C) * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N)) := by ring
  · have := mul_le_mul_of_nonneg_left hdN (by linarith : (0 : ℝ) ≤ S.C)
    calc S.C * (2 : ℝ) ^ qOf N ≤ S.C * (aConst * N) := this
      _ = aConst * S.C * N := by ring

/-- **The bounds of Appendix E, Eqs. (E15)–(E17) from the resource data of a batched circuit**:
`O(N √p + p)` Toffolis, width `O(min(N √p, N²) + log(2 + p))` and `O(N² p / log(2 + N) + p)`
elementary operations, for `N ≥ 2` and `p ≥ 1` with the constant `Kup S`. -/
theorem trade_bounds_of_data (S : ProgScheme) {N : ℕ} (hN : 2 ≤ N) {p : ℕ} (hp : 1 ≤ p)
    {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ} (wit : GradedWitness N U ε)
    (hdat : TradeData S N p wit) :
    (wit.tofCount : ℝ) ≤ Kup S * (N * Real.sqrt p + p) ∧
      (wit.width : ℝ) ≤
        Kup S * (min (N * Real.sqrt p) ((N : ℝ) ^ 2) + Real.logb 2 (2 + p)) ∧
      (wit.gateCount : ℝ) ≤ Kup S * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N) + p) := by
  obtain ⟨t, cs, ⟨hT, hW, hO⟩, htc, hoc, hwidth, hprep⟩ := hdat
  rw [tofCount_cAmp] at htc
  rw [opCount_cAmp] at hoc
  simp only [Fintype.card_fin] at htc hoc hwidth
  have hT1 := Coins.tofCount_prep (k := kOf p)
  have hO1 := Coins.opCount_prep (k := kOf p)
  rw [Circ.opCount_ofList] at hO1
  obtain ⟨-, hXN, -, -, hPp⟩ := scalar_bounds S (N := N) (by omega) hp rfl
  obtain ⟨hkl, hl1, hl8⟩ := kOf_le_logb hp
  obtain ⟨hNsΛ, hNμ, hμΛ, hminμ, hgB, hCd, hNns, hΛ0⟩ := trade_scalars S hN hp
  have hBT := batch_tB_le S (N := N) (p := p)
  have hTm := tB_le_min S (N := N) (p := p)
  have hBG := batch_gB_le S (N := N) (p := p)
  have hBP := batch_le_P (N := N) (p := p)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hC1 : 1 ≤ S.C := S.one_le_C
  have ha1 : 1 ≤ aConst := one_le_aConst
  have hdN : (2 : ℝ) ^ qOf N ≤ aConst * N := two_pow_qOf_le_aConst (by omega)
  have hq : (qOf N : ℝ) ≤ 2 ^ qOf N := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hwk : (S.work (qOf N) : ℝ) ≤ S.C * 2 ^ qOf N := S.work_le (qOf N)
  have hk : (kOf p : ℝ) ≤ 2 ^ (kOf p + 1) := by
    have : kOf p < 2 ^ (kOf p + 1) := Nat.lt_two_pow_self.trans
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
    exact_mod_cast this.le
  have hPk : (2 : ℝ) ^ (kOf p + 1) = 2 * 2 ^ kOf p := by rw [pow_succ]; ring
  have hK : Kup S = 10 ^ 7 * (aConst ^ 2 * S.C) := rfl
  have htcR : (wit.tofCount : ℝ) = 3217 * (2 * ((Circ.ofList (Coins.prep (kOf p))).tofCount : ℝ) +
      (cs.tofCount : ℝ) + 3) + 3216 * (2 * ((S.work (qOf N) : ℝ) + kOf p + 4)) := by
    rw [htc]; push_cast; ring
  have hocR : (wit.circ.opCount : ℝ) = 3217 * (2 * ((Coins.prep (kOf p)).length : ℝ) +
      (cs.opCount : ℝ)) + 1608 * (8 * ((S.work (qOf N) : ℝ) + kOf p + 4) + 50) + 17 := by
    rw [hoc]; push_cast; ring
  have hwidthR : (wit.width : ℝ) = (qOf N : ℝ) + ((S.work (qOf N) : ℝ) + (kOf p + 2 + 3)) +
      ((t : ℝ) + (kOf p + 4 + ((S.work (qOf N) : ℝ) + kOf p + 4))) := by
    rw [hwidth]; push_cast; ring
  have hprepR : (wit.prepCount : ℝ) ≤ wit.width := by exact_mod_cast hprep
  have hgR : (wit.gateCount : ℝ) = wit.prepCount + wit.circ.opCount := by
    rw [GradedWitness.gateCount]; push_cast; ring
  have hT1R : ((Circ.ofList (Coins.prep (kOf p))).tofCount : ℝ) + 8 = 12 * (2 : ℝ) ^ kOf p := by
    exact_mod_cast hT1
  have hO1R : ((Coins.prep (kOf p)).length : ℝ) + 18 = 38 * (2 : ℝ) ^ kOf p := by
    exact_mod_cast hO1
  have hnb : ((kOf p + 1 - bOf N p : ℕ) : ℝ) ≤ (kOf p : ℝ) + 1 := by
    have : kOf p + 1 - bOf N p ≤ kOf p + 1 := Nat.sub_le _ _
    exact_mod_cast this
  have hW0 : (0 : ℝ) ≤ S.work (qOf N) := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ kOf p := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  -- opaque atoms
  generalize hΛd : (N : ℝ) ^ 2 * p / Real.logb 2 (2 + N) = Λ at hNsΛ hμΛ hgB hΛ0
  generalize hμd : min ((N : ℝ) * Real.sqrt p) ((N : ℝ) ^ 2) = μ at hNμ hμΛ hminμ
  generalize hnsd : (N : ℝ) * Real.sqrt p = ns at hNsΛ hXN hNns
  have hμ0 : 0 ≤ μ := le_trans (by positivity) hNμ
  have hns0 : 0 ≤ ns := le_trans (by positivity) hNns
  -- products
  have hu1 : 1 ≤ aConst * S.C := one_le_mul_of_one_le_of_one_le ha1 hC1
  have haa : aConst ≤ aConst ^ 2 :=
    calc aConst = aConst * 1 := (mul_one _).symm
      _ ≤ aConst * aConst := mul_le_mul_of_nonneg_left ha1 (by linarith)
      _ = aConst ^ 2 := (sq _).symm
  have huv : aConst * S.C ≤ aConst ^ 2 * S.C := mul_le_mul_of_nonneg_right haa (by linarith)
  have hav : aConst ≤ aConst ^ 2 * S.C := by
    have := mul_le_mul_of_nonneg_left hC1 (sq_nonneg aConst)
    linarith
  have hCv : S.C ≤ aConst ^ 2 * S.C := by
    have : (1 : ℝ) ≤ aConst ^ 2 := le_trans ha1 haa
    have := mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ S.C)
    linarith
  have hv1 : 1 ≤ aConst ^ 2 * S.C := le_trans hu1 huv
  have hP1 := mul_le_mul_of_nonneg_right huv hns0
  have hP2 := mul_le_mul_of_nonneg_right hCv (by linarith : (0 : ℝ) ≤ p)
  have hP3 := mul_le_mul_of_nonneg_right hv1 (by linarith : (0 : ℝ) ≤ p)
  have hP4 := mul_le_mul_of_nonneg_left hNns (by linarith : (0 : ℝ) ≤ aConst * S.C)
  have hP5 := mul_le_mul_of_nonneg_left hPp (by linarith : (0 : ℝ) ≤ S.C)
  have hP6 := mul_le_mul_of_nonneg_left hNns (by linarith : (0 : ℝ) ≤ aConst)
  have hTmC := le_trans hTm (mul_le_mul_of_nonneg_left hminμ (by linarith : (0 : ℝ) ≤ S.C))
  have hQ1 := mul_le_mul_of_nonneg_right hav hμ0
  have hQ2 := mul_le_mul_of_nonneg_right huv hμ0
  have hQ3 := mul_le_mul_of_nonneg_right hv1 (by linarith : (0 : ℝ) ≤ Real.logb 2 (2 + p))
  have hQ4 := mul_le_mul_of_nonneg_left hNμ (by linarith : (0 : ℝ) ≤ aConst)
  have hQ5 := mul_le_mul_of_nonneg_left hNμ (by linarith : (0 : ℝ) ≤ aConst * S.C)
  have hR1 := mul_le_mul_of_nonneg_right hav hΛ0
  have hR2 := mul_le_mul_of_nonneg_right huv hΛ0
  have hR3 := mul_le_mul_of_nonneg_left hμΛ (by linarith : (0 : ℝ) ≤ aConst ^ 2 * S.C)
  have hR4 := mul_le_mul_of_nonneg_left hNsΛ (by linarith : (0 : ℝ) ≤ aConst * S.C)
  have hR5 := mul_le_mul_of_nonneg_left hNsΛ (by linarith : (0 : ℝ) ≤ aConst)
  have hCX : S.C * ((2 : ℝ) ^ qOf N * Real.sqrt (2 ^ (kOf p + 1)) + 2 ^ (kOf p + 1)) =
      S.C * ((2 : ℝ) ^ qOf N * Real.sqrt (2 ^ (kOf p + 1))) + S.C * 2 ^ (kOf p + 1) := by ring
  rw [hCX] at hBT
  have hCμ : S.C * (3 * aConst ^ 2 * μ) = 3 * (aConst ^ 2 * S.C) * μ := by ring
  have hwidthB : (wit.width : ℝ) ≤ aConst * N + 2 * (aConst * S.C * N) +
      3 * (aConst ^ 2 * S.C) * μ + 5 * ((kOf p : ℝ) + 1) + 10 := by
    rw [hwidthR]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hK, htcR]
    linarith
  · rw [hK]
    linarith
  · rw [hK, hgR, hocR]
    linarith

/-- **The bounds of Appendix E, Eqs. (E15)–(E17), conditional on the fixed-accuracy selection interface**: the
batched synthesis for `N ≥ 2`, `p ≥ 1` and a unitary target uses a
circuit with `O(N √p + p)` Toffolis, width `O(min(N √p, N²) + log(2 + p))` and
`O(N² p / log(2 + N) + p)` elementary operations, with the constant `Kup S`. -/
theorem trade_of_scheme (S : ProgScheme) : TradeStatement := by
  refine ⟨Kup S, Kup_pos S, fun N hN p hp U hU => ?_⟩
  obtain ⟨wit, hel, hdat⟩ := exists_witness_trade S p hU
  exact ⟨wit, hel, trade_bounds_of_data S hN hp wit hdat⟩

/-- **The bounds of Appendix E, Eqs. (E15)–(E17), conditional on Proposition 3.1**:
`FixedAccuracyStatement → TradeStatement`. -/
theorem trade_of_fixedAccuracy (h : FixedAccuracyStatement) : TradeStatement := by
  obtain ⟨S⟩ := scheme_of_fixedAccuracy h
  exact trade_of_scheme S

/-- **Proposition E.1, one circuit for every compatible unitary.** One constant `C` such that
for all `N ≥ 2`, `p ≥ 1` and every `N × N` matrix `M` within `ρ = 2^{−p−6}` of a unitary `U₀`,
one elementary circuit, a witness for `U₀` with the bounds of Appendix E, Eqs. (E15)–(E17)
(`O(N √p + p)` Toffolis, width `O(min(N √p, N²) + log(2 + p))`,
`O(N² p / log(2 + N) + p)` elementary operations), has a channel within `2^{−p}` of **every**
unitary `U` with `‖M − U‖ ≤ ρ`.

The count here is that of the Toffoli instructions; `Graded.tradeOutputStatementCliffordT` gives the
bounds for the `T` count of the paper. -/
def TradeOutputStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ p : ℕ, 1 ≤ p →
    ∀ M : Matrix (Fin N) (Fin N) ℂ,
    ∀ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
      ∃ w : GradedWitness N U₀ ((1 / 2 : ℝ) ^ p), w.circ.Elem ∧
        (w.tofCount : ℝ) ≤ C * (N * Real.sqrt p + p) ∧
        (w.width : ℝ) ≤ C * (min (N * Real.sqrt p) ((N : ℝ) ^ 2) + Real.logb 2 (2 + p)) ∧
        (w.gateCount : ℝ) ≤ C * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N) + p) ∧
        ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
          DiamondLE (w.V * dataEmb N w.n w.A) (dataEmb N w.n w.A * U) ((1 / 2 : ℝ) ^ p)

/-- **Proposition E.1 for every compatible unitary, conditional on the selection interface**:
for `N ≥ 2`, `p ≥ 1` and `M` within `ρ = 2^{−p−6}` of a unitary, the batched circuit of `exists_witness_trade_out` with the bounds of `trade_bounds_of_data`. -/
theorem tradeOutput_of_scheme (S : ProgScheme) : TradeOutputStatement := by
  refine ⟨Kup S, Kup_pos S, fun N hN p hp M U₀ hU₀ hM₀ => ?_⟩
  obtain ⟨wit, hel, hdat, hall⟩ := exists_witness_trade_out S p hU₀ hM₀
  obtain ⟨h1, h2, h3⟩ := trade_bounds_of_data S hN hp wit hdat
  exact ⟨wit, hel, h1, h2, h3, hall⟩

/-- **Proposition E.1 for every compatible unitary, for `N ≥ 2`, `p ≥ 1` and `M` within `ρ = 2^{−p−6}` of a unitary, conditional on `FixedAccuracyStatement`**. -/
theorem tradeOutput_of_fixedAccuracy (h : FixedAccuracyStatement) : TradeOutputStatement := by
  obtain ⟨S⟩ := scheme_of_fixedAccuracy h
  exact tradeOutput_of_scheme S

/-- The statement for every compatible unitary gives the trade-off statement (take `M = U`). -/
theorem trade_of_tradeOutput (h : TradeOutputStatement) : TradeStatement := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun N hN p hp U hU => ?_⟩
  obtain ⟨w, he, h1, h2, h3, -⟩ := h N hN p hp U U hU (by rw [sub_self, norm_zero]; positivity)
  exact ⟨w, he, h1, h2, h3⟩

/-- Below `P = d²` the batched selection is a single interface selection. -/
lemma bOf_of_le {N p : ℕ} (h : kOf p + 1 ≤ 2 * qOf N) : bOf N p = kOf p + 1 := min_eq_left h

/-- Above `P = d²` the batches have `m = d²` programs and there are `P / d²` of them. -/
lemma bOf_of_lt {N p : ℕ} (h : 2 * qOf N < kOf p + 1) :
    bOf N p = 2 * qOf N ∧
      (2 : ℝ) ^ (kOf p + 1 - bOf N p) * ((2 : ℝ) ^ qOf N) ^ 2 = 2 ^ (kOf p + 1) := by
  have hb : bOf N p = 2 * qOf N := min_eq_right h.le
  refine ⟨hb, ?_⟩
  rw [← pow_mul', ← hb, batch_pow_mul]

end Trade

end Batch

end Graded
