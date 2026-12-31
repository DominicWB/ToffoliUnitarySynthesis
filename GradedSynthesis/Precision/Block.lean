import GradedSynthesis.Precision.Coins
import Mathlib.Tactic.Module

/-!
# The clean block of the selected programs (Section 9.2)

The persistent wires (`PB D w k`) are the data `D`, the program work `Fin w`, the index and the
two coins of `Precision/Coins.lean`, two mode bits and the failure flag. The selection `S`
(`SF W`) computes the forward mode bit `z ≠ 00` from the coins, applies the coherent selection
`modeSelect W` with label wire `0` on the first coin and label wire `i + 1` on index bit `i`,
uncomputes the mode bit and flips the failure flag if `z = 00`. Program `j` is selected by the
labels whose value `2x + 1 − z₁` is `j` (`progIdx`).

* `JSJ`: between the clean data states `J_t` with index and coins `t`, the selection is diagonal
  in `t`; for `t` with coins `z ≠ 00` its block is the clean block of the selected program, and
  for `z = 00` it is zero (the failure flag is flipped, for every index).
* `block_identity`: `J†(R† S R)J = Σ_t |R_{t,0}|² J_t† S J_t` for any `R` on the index and coins.
* `clean_block`: with the two-coin preparation, `J†(R† S R)J = Σ_{j<P} 2^{−j−1} B_j` with
  `P = 2^{k+1}` (Eq. (272)).
-/

open Matrix

namespace Graded

namespace Block

open Coins Precision

/-! ### The persistent wires -/

/-- Persistent wires: data, program work, index and coins, two mode bits and the failure flag. -/
abbrev PB (D : Type) (w k : ℕ) := D ⊕ (Fin w ⊕ (Pers k ⊕ (Fin 2 ⊕ Fin 1)))

variable {D : Type} {w k : ℕ}

/-- Data wire. -/
abbrev dW (d : D) : PB D w k := Sum.inl d
/-- Work wire. -/
abbrev wW (j : Fin w) : PB D w k := Sum.inr (Sum.inl j)
/-- Index or coin wire. -/
abbrev pW (p : Pers k) : PB D w k := Sum.inr (Sum.inr (Sum.inl p))
/-- Mode wire. -/
abbrev mW (m : Fin 2) : PB D w k := Sum.inr (Sum.inr (Sum.inr (Sum.inl m)))
/-- The failure flag. -/
abbrev fW : PB D w k := Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))

/-- Label wire `0` is the first coin and label wire `i + 1` is index bit `i`. -/
def labW (l : Fin (k + 1)) : PB D w k :=
  Fin.cases (pW (Sum.inr 0)) (fun i => pW (Sum.inl i)) l

@[simp] lemma labW_zero : (labW 0 : PB D w k) = pW (Sum.inr 0) := rfl

@[simp] lemma labW_succ (i : Fin k) : (labW i.succ : PB D w k) = pW (Sum.inl i) := rfl

/-- The persistent wires of the selection (modes, label, data and work) in the layout. -/
def hSel : Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w)) → PB D w k
  | Sum.inl m => mW m
  | Sum.inr (Sum.inl l) => labW l
  | Sum.inr (Sum.inr (Sum.inl d)) => dW d
  | Sum.inr (Sum.inr (Sum.inr j)) => wW j

lemma labW_injective : Function.Injective (labW : Fin (k + 1) → PB D w k) := by
  intro l l' h
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨i, rfl⟩ <;>
  rcases Fin.eq_zero_or_eq_succ l' with rfl | ⟨i', rfl⟩
  · rfl
  · simp at h
  · simp at h
  · simp only [labW_succ, Sum.inr.injEq, Sum.inl.injEq] at h
    rw [h]

lemma labW_ne_coin1 (l : Fin (k + 1)) : (labW l : PB D w k) ≠ pW (Sum.inr 1) := by
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨i, rfl⟩ <;> simp

lemma labW_ne_flag (l : Fin (k + 1)) : (labW l : PB D w k) ≠ fW := by
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨i, rfl⟩ <;> simp

lemma hSel_injective : Function.Injective (hSel : _ → PB D w k) := by
  rintro (m | l | d | j) (m' | l' | d' | j') h <;>
    simp only [hSel, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  all_goals first
    | rw [h]
    | rw [labW_injective h]
    | (rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨i, rfl⟩ <;> simp at h)
    | (rcases Fin.eq_zero_or_eq_succ l' with rfl | ⟨i, rfl⟩ <;> simp at h)

lemma not_mem_range_hSel (v : PB D w k) :
    (¬∃ a, hSel a = v) ↔ v = pW (Sum.inr 1) ∨ v = fW := by
  constructor
  · intro h
    rcases v with d | j | (i | c) | (m | f)
    · exact absurd ⟨Sum.inr (Sum.inr (Sum.inl d)), rfl⟩ h
    · exact absurd ⟨Sum.inr (Sum.inr (Sum.inr j)), rfl⟩ h
    · exact absurd ⟨Sum.inr (Sum.inl i.succ), rfl⟩ h
    · fin_cases c
      · exact absurd ⟨Sum.inr (Sum.inl 0), rfl⟩ h
      · left; rfl
    · exact absurd ⟨Sum.inl m, rfl⟩ h
    · right
      fin_cases f
      rfl
  · rintro (rfl | rfl) ⟨a, ha⟩ <;> rcases a with m | l | d | j <;>
      simp only [hSel, reduceCtorEq, Sum.inr.injEq] at ha
    · exact labW_ne_coin1 l ha
    · exact labW_ne_flag l ha

lemma elim_eq_elim_iff {α β : Type*} (f f' : α → Bool) (g g' : β → Bool) :
    Sum.elim f g = Sum.elim f' g' ↔ f = f' ∧ g = g' := by
  constructor
  · intro h
    exact ⟨funext fun a => congrFun h (Sum.inl a), funext fun b => congrFun h (Sum.inr b)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

variable [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
lemma agreeOff_hSel (u v : Bits (PB D w k)) :
    AgreeOff (hSel (D := D) (w := w) (k := k)) u v ↔
      u (pW (Sum.inr 1)) = v (pW (Sum.inr 1)) ∧ u fW = v fW := by
  constructor
  · intro h
    exact ⟨h _ ((not_mem_range_hSel _).2 (Or.inl rfl)), h _ ((not_mem_range_hSel _).2 (Or.inr rfl))⟩
  · rintro ⟨h1, h2⟩ v' hv'
    rcases (not_mem_range_hSel v').1 hv' with rfl | rfl
    · exact h1
    · exact h2

/-! ### The selection -/

/-- The selection of the family `W` on the persistent wires. -/
noncomputable def Sel (W : Bits (Fin (k + 1)) → Op (D ⊕ Fin w)) : Op (PB D w k) :=
  liftOp hSel (modeSelect W)

/-- The mode bits, label and data-and-work part of a persistent basis state. -/
def modes (u : Bits (PB D w k)) : Bits (Fin 2) := fun m => u (mW m)

def labs (u : Bits (PB D w k)) : Bits (Fin (k + 1)) := fun l => u (labW l)

def dws (u : Bits (PB D w k)) : Bits (D ⊕ Fin w) := Sum.elim (fun d => u (dW d)) fun j => u (wW j)

omit [Fintype D] [DecidableEq D] in
lemma comp_hSel (u : Bits (PB D w k)) :
    u ∘ hSel = Sum.elim (modes u) (Sum.elim (labs u) (dws u)) := by
  funext a
  rcases a with m | l | d | j <;> rfl

lemma Sel_apply (W : Bits (Fin (k + 1)) → Op (D ⊕ Fin w)) (u v : Bits (PB D w k)) :
    Sel W u v = if u (pW (Sum.inr 1)) = v (pW (Sum.inr 1)) ∧ u fW = v fW then
      (if modes u = modes v ∧ labs u = labs v then
        modeOp (W (labs u)) (modes u) (dws u) (dws v) else 0) else 0 := by
  rw [Sel, liftOp_apply hSel_injective]
  by_cases hA : AgreeOff hSel u v
  · rw [if_pos hA, if_pos ((agreeOff_hSel u v).1 hA), comp_hSel, comp_hSel]
    simp only [modeSelect, selectOp, Matrix.of_apply, Sum.elim_comp_inl, Sum.elim_comp_inr]
    by_cases hm : modes u = modes v
    · rw [if_pos hm]
      by_cases hl : labs u = labs v
      · rw [if_pos ⟨hm, hl⟩]
        simp only [modeOp]
        split_ifs <;> simp [hl, Matrix.conjTranspose_apply, Matrix.one_apply, elim_eq_elim_iff]
      · rw [if_neg (fun h => hl h.2)]
        simp only [modeOp]
        split_ifs <;> simp [hl, Ne.symm hl, Matrix.conjTranspose_apply, elim_eq_elim_iff]
    · rw [if_neg hm, if_neg (fun h => hm h.1)]
  · rw [if_neg hA, if_neg (fun h => hA ((agreeOff_hSel u v).2 h))]

/-! ### The selection with the mode computed from the coins -/

/-- Toggle the forward mode bit if the coins are not both zero. -/
def orFn (y : Bits (PB D w k)) : Bits (PB D w k) :=
  Function.update y (mW 0) (xor (y (mW 0)) (y (pW (Sum.inr 0)) || y (pW (Sum.inr 1))))

/-- Toggle the failure flag if both coins are zero. -/
def flagFn (y : Bits (PB D w k)) : Bits (PB D w k) :=
  Function.update y fW (xor (y fW) (!(y (pW (Sum.inr 0))) && !(y (pW (Sum.inr 1)))))

omit [Fintype D] in
lemma orFn_of_ne {v : PB D w k} (hv : v ≠ mW 0) (y : Bits (PB D w k)) : orFn y v = y v :=
  Function.update_of_ne hv _ _

omit [Fintype D] in
lemma orFn_m0 (y : Bits (PB D w k)) :
    orFn y (mW 0) = xor (y (mW 0)) (y (pW (Sum.inr 0)) || y (pW (Sum.inr 1))) :=
  Function.update_self _ _ _

omit [Fintype D] in
lemma flagFn_of_ne {v : PB D w k} (hv : v ≠ fW) (y : Bits (PB D w k)) : flagFn y v = y v :=
  Function.update_of_ne hv _ _

omit [Fintype D] in
lemma flagFn_f (y : Bits (PB D w k)) :
    flagFn y fW = xor (y fW) (!(y (pW (Sum.inr 0))) && !(y (pW (Sum.inr 1)))) :=
  Function.update_self _ _ _

omit [Fintype D] in
lemma orFn_involutive : Function.Involutive (orFn (D := D) (w := w) (k := k)) := by
  intro y
  funext v
  by_cases hv : v = mW 0
  · subst hv
    rw [orFn_m0, orFn_m0, orFn_of_ne (by simp), orFn_of_ne (by simp)]
    simp
  · rw [orFn_of_ne hv, orFn_of_ne hv]

omit [Fintype D] in
lemma flagFn_involutive : Function.Involutive (flagFn (D := D) (w := w) (k := k)) := by
  intro y
  funext v
  by_cases hv : v = fW
  · subst hv
    rw [flagFn_f, flagFn_f, flagFn_of_ne (by simp), flagFn_of_ne (by simp)]
    simp
  · rw [flagFn_of_ne hv, flagFn_of_ne hv]

/-- **The selection `S`**: compute the forward mode bit `z ≠ 00`, select, uncompute the mode bit
and flip the failure flag if `z = 00`. -/
noncomputable def SF (W : Bits (Fin (k + 1)) → Op (D ⊕ Fin w)) : Op (PB D w k) :=
  bemb flagFn * bemb orFn * Sel W * bemb orFn

lemma SF_apply (W : Bits (Fin (k + 1)) → Op (D ⊕ Fin w)) (z y : Bits (PB D w k)) :
    SF W z y = Sel W (orFn (flagFn z)) (orFn y) := by
  rw [SF, mul_bemb_apply, bemb_mul_bemb, bemb_mul_entry_of_inv (ψ := orFn ∘ flagFn)]
  · rfl
  · intro x
    simp only [Function.comp_apply]
    rw [flagFn_involutive, orFn_involutive]
  · intro x
    simp only [Function.comp_apply]
    rw [orFn_involutive, flagFn_involutive]

/-- The clean data state with index and coins `t`. -/
def jt (t : Bits (Pers k)) (a : Bits D) : Bits (PB D w k) :=
  Sum.elim a (Sum.elim (fun _ => false) (Sum.elim t fun _ => false))

omit [Fintype D] [DecidableEq D] in
@[simp] lemma jt_pW (t : Bits (Pers k)) (a : Bits D) (p : Pers k) :
    jt (w := w) t a (pW p) = t p := rfl

omit [Fintype D] [DecidableEq D] in
@[simp] lemma jt_mW (t : Bits (Pers k)) (a : Bits D) (m : Fin 2) :
    jt (w := w) t a (mW m) = false := rfl

omit [Fintype D] [DecidableEq D] in
@[simp] lemma jt_fW (t : Bits (Pers k)) (a : Bits D) : jt (w := w) t a fW = false := rfl

omit [Fintype D] [DecidableEq D] in
@[simp] lemma jt_dW (t : Bits (Pers k)) (a : Bits D) (d : D) : jt (w := w) t a (dW d) = a d := rfl

omit [Fintype D] [DecidableEq D] in
@[simp] lemma jt_wW (t : Bits (Pers k)) (a : Bits D) (j : Fin w) :
    jt (w := w) t a (wW j) = false := rfl

/-- The label of index and coins `t`: the first coin, then the index bits. -/
def labOf (t : Bits (Pers k)) : Bits (Fin (k + 1)) :=
  fun l => Fin.cases (t (Sum.inr 0)) (fun i => t (Sum.inl i)) l

omit [Fintype D] [DecidableEq D] in
lemma labs_eq (t : Bits (Pers k)) (a : Bits D) (f : Bits (PB D w k) → Bits (PB D w k))
    (hf : ∀ y (p : Pers k), f y (pW p) = y (pW p)) : labs (f (jt t a)) = labOf t := by
  funext l
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨i, rfl⟩
  · simp only [labs, labW_zero, hf]; rfl
  · simp only [labs, labW_succ, hf]; rfl

omit [Fintype D] [DecidableEq D] in
lemma eq_of_labOf {t t' : Bits (Pers k)} (h1 : labOf t = labOf t')
    (h2 : t (Sum.inr 1) = t' (Sum.inr 1)) : t = t' := by
  funext p
  rcases p with i | c
  · exact congrFun h1 i.succ
  · fin_cases c
    · exact congrFun h1 0
    · exact h2

/-- **The selection between clean data states**: diagonal in the index and coins `t`; the clean
block of the selected program for coins `z ≠ 00`, and zero for `z = 00`. -/
theorem JSJ (W : Bits (Fin (k + 1)) → Op (D ⊕ Fin w)) (t t' : Bits (Pers k)) :
    (bemb (jt (w := w) t))ᴴ * SF W * bemb (jt (w := w) t') =
      if t = t' ∧ (t (Sum.inr 0) || t (Sum.inr 1)) = true then progBlock (W (labOf t)) else 0 := by
  ext a' a
  rw [Matrix.mul_assoc, bembH_mul_apply, mul_bemb_apply, SF_apply, Sel_apply]
  have hpf : ∀ y (p : Pers k), (orFn (flagFn y) : Bits (PB D w k)) (pW p) = y (pW p) := by
    intro y p
    rw [orFn_of_ne (by simp), flagFn_of_ne (by simp)]
  have hpo : ∀ y (p : Pers k), (orFn y : Bits (PB D w k)) (pW p) = y (pW p) := by
    intro y p
    rw [orFn_of_ne (by simp)]
  rw [labs_eq t a' _ hpf, labs_eq t' a _ hpo]
  have hfl1 : (orFn (flagFn (jt t a')) : Bits (PB D w k)) fW =
      (!(t (Sum.inr 0)) && !(t (Sum.inr 1))) := by
    rw [orFn_of_ne (by simp), flagFn_f]
    simp
  have hfl2 : (orFn (jt t' a) : Bits (PB D w k)) fW = false := by
    rw [orFn_of_ne (by simp)]
    rfl
  rw [hfl1, hfl2, hpf, hpo, jt_pW, jt_pW]
  have hdw1 : dws (orFn (flagFn (jt t a')) : Bits (PB D w k)) = Sum.elim a' fun _ => false := by
    funext e
    rcases e with d | j
    · simp only [dws, Sum.elim_inl]
      rw [orFn_of_ne (by simp), flagFn_of_ne (by simp)]
      rfl
    · simp only [dws, Sum.elim_inr]
      rw [orFn_of_ne (by simp), flagFn_of_ne (by simp)]
      rfl
  have hdw2 : dws (orFn (jt t' a) : Bits (PB D w k)) = Sum.elim a fun _ => false := by
    funext e
    rcases e with d | j
    · simp only [dws, Sum.elim_inl]
      rw [orFn_of_ne (by simp)]
      rfl
    · simp only [dws, Sum.elim_inr]
      rw [orFn_of_ne (by simp)]
      rfl
  have hm1 : modes (orFn (flagFn (jt t a')) : Bits (PB D w k)) =
      fun m => if m = 0 then (t (Sum.inr 0) || t (Sum.inr 1)) else false := by
    funext m
    simp only [modes]
    by_cases hm : m = 0
    · subst hm
      rw [orFn_m0, flagFn_of_ne (by simp), flagFn_of_ne (by simp), flagFn_of_ne (by simp)]
      simp
    · rw [orFn_of_ne (fun h => hm (by simpa using h)), flagFn_of_ne (by simp), if_neg hm]
      rfl
  have hm2 : modes (orFn (jt t' a) : Bits (PB D w k)) =
      fun m => if m = 0 then (t' (Sum.inr 0) || t' (Sum.inr 1)) else false := by
    funext m
    simp only [modes]
    by_cases hm : m = 0
    · subst hm
      rw [orFn_m0]
      simp
    · rw [orFn_of_ne (fun h => hm (by simpa using h)), if_neg hm]
      rfl
  rw [hdw1, hdw2, hm1, hm2]
  by_cases hc : (t (Sum.inr 0) || t (Sum.inr 1)) = true
  · have hnf : (!(t (Sum.inr 0)) && !(t (Sum.inr 1))) = false := by
      revert hc; cases t (Sum.inr 0) <;> cases t (Sum.inr 1) <;> simp
    rw [hnf]
    by_cases htt : t = t'
    · subst htt
      have hfwd : (fun m : Fin 2 => if m = 0 then (t (Sum.inr 0) || t (Sum.inr 1)) else false) =
          fwdMode := by
        funext m
        fin_cases m <;> simp [fwdMode, hc]
      rw [if_pos (show t (Sum.inr 1) = t (Sum.inr 1) ∧ false = false from ⟨rfl, rfl⟩),
        if_pos (show t = t ∧ (t (Sum.inr 0) || t (Sum.inr 1)) = true from ⟨rfl, hc⟩), hfwd,
        if_pos (show fwdMode = fwdMode ∧ labOf t = labOf t from ⟨rfl, rfl⟩), modeOp_fwd,
        progBlock]
      unfold cleanEmb
      rw [Matrix.mul_assoc, bembH_mul_apply, mul_bemb_apply]
    · rw [if_neg (show ¬(t = t' ∧ (t (Sum.inr 0) || t (Sum.inr 1)) = true) from
        fun h => htt h.1)]
      by_cases h1 : t (Sum.inr 1) = t' (Sum.inr 1)
      · rw [if_pos (show t (Sum.inr 1) = t' (Sum.inr 1) ∧ false = false from ⟨h1, rfl⟩)]
        by_cases h2 : labOf t = labOf t'
        · exact absurd (eq_of_labOf h2 h1) htt
        · rw [if_neg (fun h => h2 h.2)]
          rfl
      · rw [if_neg (show ¬(t (Sum.inr 1) = t' (Sum.inr 1) ∧ false = false) from
          fun h => h1 h.1)]
        rfl
  · have hnf : (!(t (Sum.inr 0)) && !(t (Sum.inr 1))) = true := by
      revert hc; cases t (Sum.inr 0) <;> cases t (Sum.inr 1) <;> simp
    rw [hnf, if_neg (show ¬(t (Sum.inr 1) = t' (Sum.inr 1) ∧ true = false) from
        fun h => Bool.noConfusion h.2),
      if_neg (show ¬(t = t' ∧ (t (Sum.inr 0) || t (Sum.inr 1)) = true) from fun h => hc h.2)]
    rfl

/-! ### The clean block -/

/-- The clean data states with index and coins `t`. -/
noncomputable abbrev Jt (t : Bits (Pers k)) : Matrix (Bits (PB D w k)) (Bits D) ℂ := bemb (jt t)

/-- The zero string on the index and coins. -/
def tz : Bits (Pers k) := fun _ => false

omit [Fintype D] [DecidableEq D] in
lemma pW_injective : Function.Injective (pW : Pers k → PB D w k) := by
  intro p p' h
  simpa using h

lemma liftOp_mul_J0 (R : Op (Pers k)) :
    liftOp (pW : Pers k → PB D w k) R * Jt (D := D) (w := w) (tz (k := k)) = ∑ t, R t tz • Jt t := by
  ext z a
  rw [mul_bemb_apply, liftOp_apply pW_injective]
  simp only [Matrix.sum_apply, Matrix.smul_apply, bemb_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  have hcomp : (jt tz a : Bits (PB D w k)) ∘ pW = tz := rfl
  rw [hcomp]
  have hjt : ∀ t, (jt t a : Bits (PB D w k)) ∘ pW = t := fun t => rfl
  by_cases hA : AgreeOff (pW : Pers k → PB D w k) z (jt tz a)
  · rw [if_pos hA]
    have hz : z = jt (z ∘ pW) a := by
      funext v
      rcases v with d | j | p | m | f
      · exact hA _ (by rintro ⟨p, hp⟩; simp at hp)
      · exact hA _ (by rintro ⟨p, hp⟩; simp at hp)
      · rfl
      · exact hA _ (by rintro ⟨p, hp⟩; simp at hp)
      · exact hA _ (by rintro ⟨p, hp⟩; simp at hp)
    rw [Finset.sum_eq_single (z ∘ pW)]
    · rw [if_pos hz]
    · intro t _ ht
      rw [if_neg]
      intro e
      apply ht
      rw [e, hjt]
    · simp
  · rw [if_neg hA]
    symm
    apply Finset.sum_eq_zero
    intro t _
    rw [if_neg]
    intro e
    apply hA
    rw [e]
    intro v hv
    rcases v with d | j | p | m | f
    · rfl
    · rfl
    · exact absurd ⟨p, rfl⟩ hv
    · rfl
    · rfl

/-- **The clean block of `R† S R`**: for any operator `R` on the index and coins,
`J†(R† S R)J = Σ_t |R_{t,0}|² J_t† S J_t`, and `J_t† S J_t` is the clean block of the program
selected by `t` if its coins are not both zero, and zero otherwise. -/
theorem block_identity (W : Bits (Fin (k + 1)) → Op (D ⊕ Fin w)) (R : Op (Pers k)) :
    (Jt (D := D) (w := w) (tz (k := k)))ᴴ * ((liftOp (pW (D := D) (w := w)) R)ᴴ * SF W * liftOp (pW (D := D) (w := w)) R) * Jt (D := D) (w := w) (tz (k := k)) =
      ∑ t, (star (R t tz) * R t tz) •
        (if (t (Sum.inr 0) || t (Sum.inr 1)) = true then progBlock (W (labOf t)) else 0) := by
  have e1 : (Jt (D := D) (w := w) (tz (k := k)))ᴴ * ((liftOp (pW (D := D) (w := w)) R)ᴴ * SF W * liftOp (pW (D := D) (w := w)) R) * Jt (D := D) (w := w) (tz (k := k)) =
      (liftOp (pW (D := D) (w := w)) R * Jt (D := D) (w := w) (tz (k := k)))ᴴ * SF W * (liftOp (pW (D := D) (w := w)) R * Jt (D := D) (w := w) (tz (k := k))) := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e1, liftOp_mul_J0, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [Finset.sum_eq_single t']
  · rw [JSJ, smul_smul, mul_comm (R t' tz)]
    by_cases hc : (t' (Sum.inr 0) || t' (Sum.inr 1)) = true
    · rw [if_pos ⟨rfl, hc⟩, if_pos hc]
    · rw [if_neg (fun h => hc h.2), if_neg hc]
  · intro x _ hx
    rw [JSJ, if_neg (fun h => hx h.1), smul_zero]
  · simp

/-! ### The weights of the two-coin preparation -/

/-- The program selected by a label: `2x + 1 − z₁` for the index bits `x` (label wires
`1, …, k`) and the first coin `z₁` (label wire `0`). -/
def progIdx (y : Bits (Fin (k + 1))) : ℕ :=
  2 * bitsVal (fun i : Fin k => y i.succ) + (if y 0 = true then 0 else 1)

lemma progIdx_labOf_enc {J : ℕ} (hJ : J < 2 ^ k) (c : Bool × Bool) :
    progIdx (labOf (enc (k := k) J c)) = 2 * J + (if c.1 = true then 0 else 1) := by
  have h1 : (fun i : Fin k => labOf (enc (k := k) J c) i.succ) = binEnc k J := by
    funext i
    rfl
  have h2 : labOf (enc (k := k) J c) 0 = c.1 := by
    simp [labOf, enc]
  rw [progIdx, h1, bitsVal_binEnc hJ, h2]

lemma testBit_bitsVal {L : ℕ} (y : Bits (Fin L)) (i : Fin L) : (bitsVal y).testBit i = y i :=
  congrFun (binEnc_bitsVal y) i

lemma enc_bijective :
    Function.Bijective (fun p : Fin (2 ^ k) × (Bool × Bool) => enc (k := k) p.1.val p.2) := by
  constructor
  · rintro ⟨J, c⟩ ⟨J', c'⟩ h
    simp only at h
    have hc : c = c' := by
      have e0 := congrFun h (Sum.inr 0)
      have e1 := congrFun h (Sum.inr 1)
      simp only [enc, Sum.elim_inr] at e0 e1
      exact Prod.ext (by simpa using e0) (by simpa using e1)
    have hJ : J = J' := by
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < k
      · have := congrFun h (Sum.inl ⟨i, hi⟩)
        simpa [enc] using this
      · have hk : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le J.isLt hk),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le J'.isLt hk)]
    rw [hJ, hc]
  · intro t
    refine ⟨(⟨bitsVal (fun i => t (Sum.inl i)), bitsVal_lt _⟩, (t (Sum.inr 0), t (Sum.inr 1))), ?_⟩
    funext p
    rcases p with i | c
    · exact testBit_bitsVal _ i
    · fin_cases c <;> rfl

@[simp] lemma enc_coin0 (J : ℕ) (c : Bool × Bool) : enc (k := k) J c (Sum.inr 0) = c.1 := rfl

@[simp] lemma enc_coin1 (J : ℕ) (c : Bool × Bool) : enc (k := k) J c (Sum.inr 1) = c.2 := rfl

lemma Rlog_enc {J : ℕ} (hJ : J < 2 ^ k) {c : Bool × Bool} (hc : (c.1 || c.2) = true) :
    Rlog k (enc J c) tz = (2⁻¹ : ℂ) ^ (J + 1) := by
  have hinj := (enc_bijective (k := k)).1
  have hne : enc (k := k) J c ≠ fun _ => false := by
    intro h
    have e0 := congrFun h (Sum.inr 0)
    have e1 := congrFun h (Sum.inr 1)
    simp only [enc, Sum.elim_inr] at e0 e1
    revert hc
    simp at e0 e1
    simp [e0, e1]
  unfold tz
  rw [Rlog_col, if_neg hne, add_zero, Finset.sum_eq_single J, Finset.sum_eq_single c]
  · rw [if_pos ⟨hc, rfl⟩]
  · intro c' _ hc'
    rw [if_neg]
    rintro ⟨_, h⟩
    have := @hinj (⟨J, hJ⟩, c) (⟨J, hJ⟩, c') h
    exact hc' (congrArg Prod.snd this).symm
  · simp
  · intro J' hJ' hne'
    apply Finset.sum_eq_zero
    intro c' _
    rw [if_neg]
    rintro ⟨_, h⟩
    have := @hinj (⟨J, hJ⟩, c) (⟨J', Finset.mem_range.1 hJ'⟩, c') h
    exact hne' (congrArg (fun p => p.1.val) this).symm
  · intro h
    exact absurd (Finset.mem_range.2 hJ) h

lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), f j = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- **The clean block of the full selection (Eq. (272))**: with the two-coin preparation
`R` and program `j` selected by the labels of value `j`, `J†(R† S R)J = Σ_{j<P} 2^{−j−1} B_j`
with `P = 2^{k+1}` and `B_j` the clean block of program `j`. -/
theorem clean_block (Wp : ℕ → Op (D ⊕ Fin w)) :
    (Jt (D := D) (w := w) (tz (k := k)))ᴴ *
        ((liftOp (pW (D := D) (w := w)) (Rlog k))ᴴ * SF (fun y => Wp (progIdx y)) *
          liftOp (pW (D := D) (w := w)) (Rlog k)) * Jt (D := D) (w := w) (tz (k := k)) =
      ∑ j ∈ Finset.range (2 ^ (k + 1)), (2⁻¹ : ℂ) ^ (j + 1) • progBlock (Wp j) := by
  rw [block_identity, ← Fintype.sum_bijective _ enc_bijective _ _ (fun _ => rfl),
    Fintype.sum_prod_type, pow_succ, mul_comm, sum_range_two_mul]
  rw [← Fin.sum_univ_eq_sum_range (fun J => (2⁻¹ : ℂ) ^ (2 * J + 1) • progBlock (Wp (2 * J)) +
    (2⁻¹ : ℂ) ^ (2 * J + 1 + 1) • progBlock (Wp (2 * J + 1))) (2 ^ k)]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hterm : ∀ c : Bool × Bool,
      (star (Rlog k (enc J.val c) tz) * Rlog k (enc J.val c) tz) •
        (if (enc (k := k) J.val c (Sum.inr 0) || enc (k := k) J.val c (Sum.inr 1)) = true then
          progBlock (Wp (progIdx (labOf (enc (k := k) J.val c)))) else 0) =
      if (c.1 || c.2) = true then
        ((2⁻¹ : ℂ) ^ (J.val + 1) * (2⁻¹ : ℂ) ^ (J.val + 1)) •
          progBlock (Wp (2 * J.val + (if c.1 = true then 0 else 1))) else 0 := by
    intro c
    rw [enc_coin0, enc_coin1]
    by_cases hc : (c.1 || c.2) = true
    · rw [if_pos hc, if_pos hc, Rlog_enc J.isLt hc, progIdx_labOf_enc J.isLt]
      congr 2
      simp
    · rw [if_neg hc, if_neg hc, smul_zero]
  simp only [hterm]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [Bool.or_true, Bool.or_false, if_true, if_false, Bool.false_eq_true, add_zero]
  module

end Block

end Graded
