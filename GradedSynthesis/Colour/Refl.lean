import GradedSynthesis.Colour.Exec
import GradedSynthesis.Phys.AmpRefl
import GradedSynthesis.Parity.Frame
import GradedSynthesis.Programs.Grid

/-!
# The reflections and the sign of a colour operation

Between the three executions of a colour operation the clean reflection of the piece is applied
when the operation is enabled (`if k then cleanRefl (Jw WN DQ) else 1`), and the enabled sign is
applied at the end (Section 4.2, Eq. (58)). On the colour wires:

* `reflL`: an `AND` chain loads `k ∧ (signal wires clean)` into a fresh wire, `Z` acts on it,
  and the chain is uncomputed; on inputs with a clean register it is the lifted controlled clean
  reflection (`refl_eq`).
* `signL`: `Z` on the enable wire (`sign_eq`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog Node Logical SelLeaf Micro.SLP

/-! ### The `AND` of the enable and the cleared signal wires -/

section AndQ

variable (n : ℕ)

/-- The accumulator signals of the chain. -/
def accA : ℕ → ℕ
  | 0 => 0
  | b + 1 => 1 + n + b

/-- **The chain** `x₀ ∧ ¬x₁ ∧ … ∧ ¬xₙ`. -/
def andGates : List G := (List.range n).map fun i => gAndN (accA n i) (1 + i)

lemma length_andGates : (andGates n).length = n := by simp [andGates]

lemma accA_lt (b : ℕ) : accA n b < 1 + n + b := by
  cases b with
  | zero => simp [accA]
  | succ b => simp only [accA]; omega

lemma andGates_val (e : ℕ → Bool) :
    ∀ b ≤ n, val (1 + n) (andGates n) e (accA n b) =
      (e 0 && decide (∀ i < b, e (1 + i) = false)) := by
  set V := val (1 + n) (andGates n) e with hV
  have hc : ConsC V (1 + n) (andGates n) := consC_val (1 + n) (andGates n) e
  have hVe : ∀ i < 1 + n, V i = e i := fun i hi => val_of_lt _ _ hi
  have hC : ∀ i < n, V (1 + n + i) = (V (accA n i) && !V (1 + i)) := by
    intro i hi
    have := hc i (by simpa [andGates] using hi)
    simp only [andGates, List.getElem_map, List.getElem_range] at this
    rw [this, evq_gAndN V (accA_lt n i) (by omega)]
  intro b
  induction b with
  | zero =>
    intro _
    show V 0 = _
    rw [hVe 0 (by omega)]
    simp
  | succ b ih =>
    intro hb
    show V (1 + n + b) = _
    rw [hC b (by omega), ih (by omega), hVe (1 + b) (by omega)]
    have : decide (∀ i < b + 1, e (1 + i) = false) =
        (decide (∀ i < b, e (1 + i) = false) && !e (1 + b)) := by
      by_cases hp : ∀ i < b, e (1 + i) = false
      · by_cases hq : e (1 + b) = false
        · rw [decide_eq_true (fun i hi => by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
            · exact hp i hi
            · subst hi; exact hq), decide_eq_true hp, hq]; rfl
        · rw [decide_eq_false (fun hh => hq (hh b (by omega)))]
          simp only [Bool.not_eq_false] at hq
          rw [hq]; simp
      · rw [decide_eq_false (fun hh => hp (fun i hi => hh i (by omega))), decide_eq_false hp]
        simp
    rw [this, Bool.and_assoc]

/-- The program. -/
def andQ : BProg (Fin (1 + n)) (andGates n).length (Fin 1) :=
  toBProg (1 + n) (andGates n) (fun _ => accA n n) (fun _ => by
    rw [length_andGates]
    cases n with
    | zero => simp [accA]
    | succ b => simp only [accA]; omega)

/-- The inputs in signal order: the enable, then the signal wires. -/
def eIA : Fin 1 ⊕ Fin n ≃ Fin (1 + n) := finSumFinEquiv

/-- **The chain on its inputs.** -/
theorem andQ_eval_inp (v : Bits (Fin 1 ⊕ Fin n)) (o : Fin 1) :
    (andQ n).eval (v ∘ (eIA n).symm) o = (v (.inl 0) && decide (∀ i, v (.inr i) = false)) := by
  rw [andQ, toBProg_eval, andGates_val n _ n le_rfl]
  have e : ∀ c, extX (v ∘ (eIA n).symm) (eIA n c).val = v c := by
    intro c; unfold extX; rw [dif_pos (eIA n c).isLt]; simp
  have e0 : extX (v ∘ (eIA n).symm) 0 = v (.inl 0) := e (.inl 0)
  have ei : ∀ i : Fin n, extX (v ∘ (eIA n).symm) (1 + i) = v (.inr i) := fun i => e (.inr i)
  rw [e0]
  congr 1
  apply decide_eq_decide.2
  constructor
  · intro hh i
    have := hh i i.isLt
    rwa [ei i] at this
  · intro hh i hi
    rw [ei ⟨i, hi⟩]
    exact hh ⟨i, hi⟩

end AndQ

/-! ### The reflection and the sign on the colour wires -/

section ReflC

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C]

/-- The number of signal wires of a node. -/
abbrev nW (h j m : ℕ) : ℕ := Fintype.card (WN h j (LW m))

/-- The signal wires, enumerated in the order of their ranks (`Rk`). -/
def eWN : Fin (nW h j m) ≃ WN h j (LW m) :=
  (Rk.eqvOfCard (α := WN h j (LW m)) Rk.card_eq_fintypeCard).symm

section Defs

variable (bexp m K L h j C)

/-- The inputs of the reflection test: the enable and the signal wires. -/
noncomputable def inpR : Fin (1 + nW h j m) → CWr bexp m K L h j C 23 (2 * h) (nW h j m) :=
  (Sum.elim (fun _ => mdC bexp m K L h j C 23 (2 * h) (nW h j m) 1)
    (fun i => nodC bexp m K L h j C 23 (2 * h) (nW h j m) (.inl (eWN i)))) ∘
    (eIA (nW h j m)).symm

/-- The output and work wires of the reflection test. -/
def l3W : Fin 1 ⊕ Fin (andGates (nW h j m)).length → CWr bexp m K L h j C 23 (2 * h) (nW h j m) :=
  fun v => l3C bexp m K L h j C 23 (2 * h) (nW h j m)
    (Sum.map id (finCongr (length_andGates (nW h j m))) v)

/-- The reflection test, loaded into its register. -/
noncomputable def L3 : List (Gate (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) :=
  ploadC (inpR bexp m K L h j C) (l3W bexp m K L h j C) (andQ (nW h j m))

/-- **The controlled clean reflection**: load `k ∧ (signal wires clean)`, `Z`, unload. -/
noncomputable def reflL : List (Gate (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) :=
  L3 bexp m K L h j C ++ [Gate.z (l3C bexp m K L h j C 23 (2 * h) (nW h j m) (.inl 0))] ++
    (L3 bexp m K L h j C).reverse

/-- **The enabled sign**: `Z` on the enable wire. -/
def signL : List (Gate (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) :=
  [Gate.z (mdC bexp m K L h j C 23 (2 * h) (nW h j m) 1)]

/-- The controlled clean reflection, logically, on the colour wires. -/
noncomputable def reflT : Op (CWr bexp m K L h j C 23 (2 * h) (nW h j m)) :=
  liftOp Sum.inl (selOpG fun c : Bits (Fin L ⊕ (Fin 4 ⊕ Fin 2)) =>
    if c (.inr (.inr 1)) then cleanRefl (Jw (WN h j (LW m)) (DQ h j (Fin bexp))) else 1)

/-- The enabled sign, logically, on the colour wires. -/
noncomputable def signT : Op (CWr bexp m K L h j C 23 (2 * h) (nW h j m)) :=
  liftOp Sum.inl (selOpG fun c : Bits (Fin L ⊕ (Fin 4 ⊕ Fin 2)) =>
    (if c (.inr (.inr 1)) then -1 else 1 : ℂ) • (1 : Op (WN h j (LW m) ⊕ DQ h j (Fin bexp))))

end Defs

lemma inpR_l3_injective :
    Function.Injective (Sum.elim (inpR bexp m K L h j C) (l3W bexp m K L h j C)) := by
  have hin : Function.Injective (inpR bexp m K L h j C) := by
    unfold inpR
    refine Function.Injective.comp ?_ (eIA (nW h j m)).symm.injective
    rintro (u | u) (v | v) hab
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · simp [mdC, nodC] at hab
    · simp [mdC, nodC] at hab
    · simp only [Sum.elim_inr, nodC, Sum.inl.injEq, Sum.inr.injEq] at hab
      exact congrArg Sum.inr (eWN.injective hab)
  rintro (a | a) (b | b) hab
  · rw [hin hab]
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr, inpR, Function.comp_apply] at hab
    generalize (eIA (nW h j m)).symm a = u at hab
    rcases u with u | u <;> rcases b with b | b <;> simp [mdC, nodC, l3W, l3C] at hab
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr, inpR, Function.comp_apply] at hab
    generalize (eIA (nW h j m)).symm b = u at hab
    rcases u with u | u <;> rcases a with a | a <;> simp [mdC, nodC, l3W, l3C] at hab
  · simp only [Sum.elim_inr] at hab
    rcases a with a | a <;> rcases b with b | b <;> simp_all [l3W, l3C]

/-- The value of the reflection test on a clean register. -/
lemma listFn_L3_out (z : Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m)))
    (hz : ∀ v, z (l3C bexp m K L h j C 23 (2 * h) (nW h j m) v) = false) :
    Circ.listFn (L3 bexp m K L h j C) z (l3C bexp m K L h j C 23 (2 * h) (nW h j m) (.inl 0)) =
      (z (mdC bexp m K L h j C 23 (2 * h) (nW h j m) 1) &&
        decide (∀ w, z (nodC bexp m K L h j C 23 (2 * h) (nW h j m) (.inl w)) = false)) := by
  have e := ploadC_apply_out inpR_l3_injective (andQ (nW h j m)) z (fun v => hz _) 0
  have e2 : z ∘ inpR bexp m K L h j C =
      (z ∘ Sum.elim (fun _ => mdC bexp m K L h j C 23 (2 * h) (nW h j m) 1)
        (fun i => nodC bexp m K L h j C 23 (2 * h) (nW h j m) (.inl (eWN i)))) ∘
        (eIA (nW h j m)).symm := rfl
  have e3 : l3W bexp m K L h j C (.inl 0) = l3C bexp m K L h j C 23 (2 * h) (nW h j m) (.inl 0) :=
    rfl
  rw [e2, andQ_eval_inp, e3] at e
  have hdec : decide (∀ i, (z ∘ Sum.elim (fun _ : Fin 1 => mdC bexp m K L h j C 23 (2 * h) (nW h j m) 1)
        (fun i => nodC bexp m K L h j C 23 (2 * h) (nW h j m) (.inl (eWN i)))) (.inr i) = false) =
      decide (∀ w, z (nodC bexp m K L h j C 23 (2 * h) (nW h j m) (.inl w)) = false) := by
    apply decide_eq_decide.2
    constructor
    · intro hh w
      have := hh (eWN.symm w)
      simp only [Function.comp_apply, Sum.elim_inr, Equiv.apply_symm_apply] at this
      exact this
    · intro hh i
      exact hh _
  rw [hdec] at e
  unfold L3
  exact e

lemma listOp_z (w : CWr bexp m K L h j C 23 (2 * h) (nW h j m)) :
    Circ.listOp [Gate.z w] = mono id (phaseOn w (-1)) := by
  rw [Circ.listOp_eq_mono _ (fun g hg => by simp at hg; subst hg; rfl)]
  congr 1
  funext z; simp [Circ.listPh, Gate.ph]

lemma reflT_mono : reflT bexp m K L h j C = mono id fun z =>
    if z (mdC bexp m K L h j C 23 (2 * h) (nW h j m) 1) &&
      decide (∀ w, z (nodC bexp m K L h j C 23 (2 * h) (nW h j m) (.inl w)) = false)
    then -1 else 1 := by
  unfold reflT
  rw [AmpRefl.cleanRefl_Jw]
  have e1 : (fun c : Bits (Fin L ⊕ (Fin 4 ⊕ Fin 2)) => if c (.inr (.inr 1)) then
      (mono id fun y : Bits (WN h j (LW m) ⊕ DQ h j (Fin bexp)) =>
        if y ∘ Sum.inl = zb then (-1 : ℂ) else 1) else 1) =
      fun c => mono id fun y => if c (.inr (.inr 1)) then
        (if y ∘ Sum.inl = zb then (-1 : ℂ) else 1) else 1 := by
    funext c
    split_ifs
    · rfl
    · exact mono_id_one.symm
  rw [e1, selOpG_mono, liftOp_mono Sum.inl_injective]
  congr 1
  · funext z; exact extend_comp_self Sum.inl_injective z
  · funext z
    simp only [Function.comp_apply]
    by_cases hk : z (mdC bexp m K L h j C 23 (2 * h) (nW h j m) 1)
    · have hk' : z (Sum.inl (Sum.inl (Sum.inr (Sum.inr 1)))) = true := hk
      rw [if_pos hk', hk]
      simp only [Bool.true_and]
      by_cases hw : ∀ w, z (nodC bexp m K L h j C 23 (2 * h) (nW h j m) (.inl w)) = false
      · rw [if_pos (show ((z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl = zb from funext fun w => hw w),
          if_pos (decide_eq_true hw)]
      · rw [if_neg (show ¬ ((z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl = zb from
          fun h => hw fun w => congrFun h w), if_neg (by simpa using hw)]
    · rw [if_neg (show ¬ z (Sum.inl (Sum.inl (Sum.inr (Sum.inr 1)))) = true from hk)]
      rw [if_neg (show ¬ (z (mdC bexp m K L h j C 23 (2 * h) (nW h j m) 1) &&
        decide (∀ w, z (nodC bexp m K L h j C 23 (2 * h) (nW h j m) (.inl w)) = false)) = true
        by rw [Bool.and_eq_true]; exact fun h => hk h.1)]

/-- **The controlled clean reflection on the colour wires**, on inputs with a clean register. -/
theorem refl_eq {Kc : Type*} (X : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) Kc ℂ)
    (hX : ∀ z k, X z k ≠ 0 → ∀ v, z (l3C bexp m K L h j C 23 (2 * h) (nW h j m) v) = false) :
    Circ.listOp (reflL bexp m K L h j C) * X = reflT bexp m K L h j C * X := by
  have hcl : ∀ g ∈ L3 bexp m K L h j C, Circ.Classical g := ploadC_classical _ _ _
  rw [reflL, Circ.listOp_append, Circ.listOp_append, listOp_z, ← Matrix.mul_assoc,
    Parity.listOp_conj_mono_id hcl]
  rw [reflT_mono]
  refine Circ.mono_id_mul_congr X fun z k hz => ?_
  show (if Circ.listFn (L3 bexp m K L h j C) z
    (l3C bexp m K L h j C 23 (2 * h) (nW h j m) (.inl 0)) then (-1 : ℂ) else 1) = _
  rw [listFn_L3_out z (hX z k hz)]

/-- **The enabled sign on the colour wires.** -/
theorem sign_eq : Circ.listOp (signL bexp m K L h j C) = signT bexp m K L h j C := by
  rw [signL, listOp_z]
  unfold signT
  have e1 : (fun c : Bits (Fin L ⊕ (Fin 4 ⊕ Fin 2)) =>
      (if c (.inr (.inr 1)) then -1 else 1 : ℂ) • (1 : Op (WN h j (LW m) ⊕ DQ h j (Fin bexp)))) =
      fun c => mono id fun _ => (if c (.inr (.inr 1)) then -1 else 1 : ℂ) := by
    funext c
    rw [← mono_id_one]
    ext a b
    simp only [Matrix.smul_apply, mono_apply, id, smul_eq_mul]
    split_ifs <;> simp
  rw [e1, selOpG_mono, liftOp_mono Sum.inl_injective]
  congr 1
  funext z; exact (extend_comp_self Sum.inl_injective z).symm

end ReflC

end Colour

end Graded
