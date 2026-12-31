import GradedSynthesis.GNode.Ts
import GradedSynthesis.Micro.SLP
import GradedSynthesis.Prog.Qt

/-!
# Computed bits from Boolean programs, and the colour test of the branch level

* `bloadI inp B`: the clean reversible compilation of a Boolean straight-line program `B`, its
  inputs read from distinct persistent wires `inp`, its ancillas and outputs in fresh registers.
  It is classical (`bloadI_classical`), never changes the persistent wires
  (`bloadI_persistent`), computes `B.eval (y ∘ inp)` into the outputs on clean registers
  (`bloadI_clean`), and uses `2 · andCount` non-Clifford gates (`cost_bloadI`).
* `colP h cA`: the colour test `[enable ∧ coins = 10 ∧ p ⊕ r = cA(a)]` of the branch level as a
  program with `3h + 2` gates on `2h + 4` inputs (`colP_eval_fs`): `h` XORs, `h` comparisons with
  the colour bit selected by the label bit `a`, and an `AND` chain. A local slot therefore costs
  `O(h)` for its colour test (Section 7.4: the local instructions of a slot are polynomial in `n`).
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace Node

open Prog

/-! ### Computed bits from Boolean programs -/

section BLoad

variable {P I K : Type} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  [Fintype K] [DecidableEq K] [Enum K] {ng : ℕ}

/-- The wires of a compiled program on `P ⊕ (K ⊕ Fin ng)`. -/
def φB (inp : I → P) : BW I ng K → P ⊕ (K ⊕ Fin ng)
  | .inl i => .inl (inp i)
  | .inr (.inl a) => .inr (.inr a)
  | .inr (.inr o) => .inr (.inl o)

lemma φB_injective {inp : I → P} (hinp : Function.Injective inp) :
    Function.Injective (φB (ng := ng) (K := K) inp) := by
  intro u v huv
  rcases u with i | a | o <;> rcases v with i' | a' | o' <;>
    simp only [φB, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at huv
  · rw [hinp huv]
  · rw [huv]
  · rw [huv]

/-- **The compiled program on the persistent wires `inp`.** -/
noncomputable def bloadI (inp : I → P) (B : BProg I ng K) : List (Gate (P ⊕ (K ⊕ Fin ng))) :=
  B.compile.map (Gate.map (φB inp))

lemma bloadI_classical (inp : I → P) (B : BProg I ng K) :
    ∀ g ∈ bloadI inp B, Circ.Classical g := by
  intro g hg
  simp only [bloadI, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have := BProg.classical_compile _ g₀ hg₀
  cases g₀ <;> first | trivial | exact this.elim

lemma not_mem_range_φB {inp : I → P} {v : P} (hv : ¬ ∃ i, inp i = v) :
    ¬ ∃ u, φB (ng := ng) (K := K) inp u = .inl v := by
  rintro ⟨u, hu⟩
  rcases u with i | a | o
  · exact hv ⟨i, Sum.inl_injective hu⟩
  · cases hu
  · cases hu

/-- The compiled program never changes the persistent wires. -/
lemma bloadI_persistent {inp : I → P} (hinp : Function.Injective inp) (B : BProg I ng K)
    (z : Bits (P ⊕ (K ⊕ Fin ng))) (v : P) :
    Circ.listFn (bloadI inp B) z (.inl v) = z (.inl v) := by
  unfold bloadI
  rw [listFn_map (φB_injective hinp)]
  by_cases hv : ∃ i, inp i = v
  · obtain ⟨i, rfl⟩ := hv
    rw [show (Sum.inl (inp i) : P ⊕ (K ⊕ Fin ng)) = φB inp (.inl i) from rfl,
      (φB_injective hinp).extend_apply,
      BProg.listFn_compile_notOut _ _ _ (fun o h => by cases h)]
    rfl
  · exact Function.extend_apply' _ _ _ (not_mem_range_φB hv)

/-- **On clean registers** the compiled program writes its value into the outputs. -/
lemma bloadI_clean {inp : I → P} (hinp : Function.Injective inp) (B : BProg I ng K)
    (y : Bits P) :
    Circ.listFn (bloadI inp B) (Sum.elim y fun _ => false) =
      Sum.elim y (Sum.elim (B.eval (y ∘ inp)) fun _ => false) := by
  unfold bloadI
  rw [listFn_map (φB_injective hinp)]
  have hst : (Sum.elim y (fun _ => false) : Bits (P ⊕ (K ⊕ Fin ng))) ∘ φB inp =
      BProg.st (y ∘ inp) (fun _ => false) (fun _ => false) := by
    funext u; rcases u with i | a | o <;> rfl
  rw [hst, BProg.listFn_compile]
  funext w
  rcases w with v | o | a
  · by_cases hv : ∃ i, inp i = v
    · obtain ⟨i, rfl⟩ := hv
      rw [show (Sum.inl (inp i) : P ⊕ (K ⊕ Fin ng)) = φB inp (.inl i) from rfl,
        (φB_injective hinp).extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ (not_mem_range_φB hv)]
      rfl
  · rw [show (Sum.inr (Sum.inl o) : P ⊕ (K ⊕ Fin ng)) = φB inp (.inr (.inr o)) from rfl,
      (φB_injective hinp).extend_apply]
    simp [BProg.st, φB]
  · rw [show (Sum.inr (Sum.inr a) : P ⊕ (K ⊕ Fin ng)) = φB inp (.inr (.inl a)) from rfl,
      (φB_injective hinp).extend_apply]
    rfl

lemma cost_bloadI (inp : I → P) (B : BProg I ng K) :
    ((bloadI inp B).map Gate.cost).sum = 2 * B.andCount := by
  unfold bloadI
  rw [List.map_map]
  have e : Gate.cost ∘ Gate.map (φB (ng := ng) (K := K) inp) = Gate.cost := by
    funext g; cases g <;> rfl
  rw [e, BProg.cost_compile]

end BLoad

/-! ### The colour test as a Boolean program -/

section Colour

open Micro.SLP

variable (h : ℕ) (cA : Bool → Fin h → Bool)

/-- Bit `i` of the colour selected by `a`, as a function of a natural index. -/
def cAN (a : Bool) (i : ℕ) : Bool := if hi : i < h then cA a ⟨i, hi⟩ else false

/-- The comparison `[u = cA(a)_i]`: `¬cF ⊕ u ⊕ (cF ⊕ cT) a`. -/
def cmpG (u a i : ℕ) : G :=
  ⟨u, a, !(cAN h cA false i), true, xor (cAN h cA false i) (cAN h cA true i), false⟩

lemma eval_cmpG (u a i : ℕ) (s : ℕ → Bool) :
    (cmpG h cA u a i).eval s = decide (s u = cAN h cA (s a) i) := by
  unfold cmpG BGate.eval
  simp only
  cases s a <;> generalize cAN h cA false i = x <;> generalize cAN h cA true i = y <;>
    cases s u <;> cases x <;> cases y <;> rfl

/-- The number of inputs: label, enable, two coins, `p`, `r`. -/
abbrev nC : ℕ := 2 * h + 4

/-- The accumulator signals of the `AND` chain. -/
def accC : ℕ → ℕ
  | 0 => nC h + 2 * h + 1
  | b + 1 => nC h + 2 * h + 2 + b

/-- **The colour-test gates**: `h` XORs, `h` comparisons, two gates for the branch condition,
and the `AND` chain. -/
def colGates : List G :=
  (List.range h).map (fun i => gXor (4 + i) (4 + h + i)) ++
    (List.range h).map (fun i => cmpG h cA (nC h + i) 0 i) ++
    [gAnd 1 2, gAndN (nC h + 2 * h) 3] ++
    (List.range h).map (fun i => gAnd (accC h i) (nC h + h + i))

lemma length_colGates : (colGates h cA).length = 3 * h + 2 := by
  simp [colGates]; ring

lemma accC_lt (b : ℕ) : accC h b < nC h + 2 * h + 2 + b := by
  cases b with
  | zero => simp [accC]
  | succ b => simp only [accC]; omega

/-- **The colour test on its signals.** -/
lemma col_val (e : ℕ → Bool) :
    ∀ b ≤ h, val (nC h) (colGates h cA) e (accC h b) =
      (e 1 && e 2 && !e 3 &&
        decide (∀ i < b, xor (e (4 + i)) (e (4 + h + i)) = cAN h cA (e 0) i)) := by
  have hn : nC h = 2 * h + 4 := rfl
  set V := val (nC h) (colGates h cA) e with hV
  have hc := consC_val (nC h) (colGates h cA) e
  rw [← hV, colGates, consC_append, consC_append, consC_append] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil] at h2 h3 h4
  have hVe : ∀ i < nC h, V i = e i := fun i hi => val_of_lt _ _ hi
  have hU : ∀ i < h, V (nC h + i) = xor (e (4 + i)) (e (4 + h + i)) := by
    intro i hi
    have := h1 i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, evq_gXor V (by omega) (by omega), hVe _ (by omega), hVe _ (by omega)]
  have hY : ∀ i < h, V (nC h + h + i) =
      decide (xor (e (4 + i)) (e (4 + h + i)) = cAN h cA (e 0) i) := by
    intro i hi
    have := h2 i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, evq_of_lt V (by simp only [cmpG]; omega) (by simp only [cmpG]; omega), eval_cmpG,
      hU i hi, hVe 0 (by omega)]
  have hA0 : V (nC h + 2 * h) = (e 1 && e 2) := by
    have := h3 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at this
    rw [show nC h + (h + h) = nC h + 2 * h by ring] at this
    rw [this, evq_gAnd V (by omega) (by omega), hVe 1 (by omega), hVe 2 (by omega)]
  have hA1 : V (nC h + 2 * h + 1) = (e 1 && e 2 && !e 3) := by
    have := h3 1 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
    rw [show nC h + (h + h) + 1 = nC h + 2 * h + 1 by ring] at this
    rw [this, evq_gAndN V (by omega) (by omega), hA0, hVe 3 (by omega)]
  have hC : ∀ i < h, V (nC h + 2 * h + 2 + i) = (V (accC h i) && V (nC h + h + i)) := by
    intro i hi
    have := h4 i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [show nC h + (h + h + 2) + i = nC h + 2 * h + 2 + i by ring] at this
    rw [this, evq_gAnd V (by have := accC_lt h i; omega) (by omega)]
  intro b
  induction b with
  | zero =>
    intro _
    show V (nC h + 2 * h + 1) = _
    rw [hA1]
    simp
  | succ b ih =>
    intro hb
    show V (nC h + 2 * h + 2 + b) = _
    rw [hC b (by omega), ih (by omega), hY b (by omega)]
    have : decide (∀ i < b + 1, xor (e (4 + i)) (e (4 + h + i)) = cAN h cA (e 0) i) =
        (decide (∀ i < b, xor (e (4 + i)) (e (4 + h + i)) = cAN h cA (e 0) i) &&
          decide (xor (e (4 + b)) (e (4 + h + b)) = cAN h cA (e 0) b)) := by
      by_cases hp : ∀ i < b, xor (e (4 + i)) (e (4 + h + i)) = cAN h cA (e 0) i
      · by_cases hq : xor (e (4 + b)) (e (4 + h + b)) = cAN h cA (e 0) b
        · rw [decide_eq_true (fun i hi => by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
            · exact hp i hi
            · subst hi; exact hq), decide_eq_true hp, decide_eq_true hq]; rfl
        · rw [decide_eq_false (fun hh => hq (hh b (by omega))), decide_eq_false hq]; simp
      · rw [decide_eq_false (fun hh => hp (fun i hi => hh i (by omega))), decide_eq_false hp]
        simp
    rw [this, Bool.and_assoc]

/-- **The colour-test program.** -/
def colP : BProg (Fin (nC h)) (colGates h cA).length (Fin 1) :=
  toBProg (nC h) (colGates h cA) (fun _ => accC h h) (fun _ => by
    rw [length_colGates]
    cases h with
    | zero => simp [accC]
    | succ b => simp only [accC]; omega)

lemma colP_eval (u : Bits (Fin (nC h))) (o : Fin 1) :
    (colP h cA).eval u o = (extX u 1 && extX u 2 && !extX u 3 &&
      decide (∀ i < h, xor (extX u (4 + i)) (extX u (4 + h + i)) = cAN h cA (extX u 0) i)) := by
  rw [colP, toBProg_eval, col_val h cA _ h le_rfl]

lemma colP_andCount : (colP h cA).andCount ≤ 3 * h + 2 :=
  (BProg.andCount_le _).trans (length_colGates h cA).le

/-! ### The inputs of the colour test -/

/-- The inputs of the colour test (label, enable and coins, `p`, `r`) in signal order. -/
def eIC : Fin 1 ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin h ⊕ Fin h)) ≃ Fin (nC h) :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)).trans
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by ring))))

lemma val_eIC_a : (eIC h (.inl 0)).val = 0 := rfl

lemma val_eIC_en : (eIC h (.inr (.inl (.inl 0)))).val = 1 := rfl

lemma val_eIC_c (c : Fin 2) : (eIC h (.inr (.inl (.inr c)))).val = 2 + c := by
  show 1 + (1 + (c : ℕ)) = 2 + c
  ring

lemma val_eIC_p (i : Fin h) : (eIC h (.inr (.inr (.inl i)))).val = 4 + i := by
  show 1 + (3 + (i : ℕ)) = 4 + i
  ring

lemma val_eIC_r (i : Fin h) : (eIC h (.inr (.inr (.inr i)))).val = 4 + h + i := by
  show 1 + (3 + (h + (i : ℕ))) = 4 + h + i
  ring

lemma extX_eIC (v : Bits (Fin 1 ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin h ⊕ Fin h))))
    (c : Fin 1 ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin h ⊕ Fin h))) :
    extX (v ∘ (eIC h).symm) (eIC h c).val = v c := by
  unfold extX
  rw [dif_pos (eIC h c).isLt]
  simp

/-- **The colour-test program on its inputs**: `enable ∧ coins = 10 ∧ p ⊕ r = cA(a)`. -/
theorem colP_eval_inp (v : Bits (Fin 1 ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin h ⊕ Fin h)))) (o : Fin 1) :
    (colP h cA).eval (v ∘ (eIC h).symm) o =
      (v (.inr (.inl (.inl 0))) && v (.inr (.inl (.inr 0))) && !v (.inr (.inl (.inr 1))) &&
        decide (gx (v ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) =
          cA (v (.inl 0)))) := by
  rw [colP_eval]
  have e0 : extX (v ∘ (eIC h).symm) 0 = v (.inl 0) := by
    have := extX_eIC h v (.inl 0); rwa [val_eIC_a] at this
  have e1 : extX (v ∘ (eIC h).symm) 1 = v (.inr (.inl (.inl 0))) := by
    have := extX_eIC h v (.inr (.inl (.inl 0))); rwa [val_eIC_en] at this
  have e2 : extX (v ∘ (eIC h).symm) 2 = v (.inr (.inl (.inr 0))) := by
    have := extX_eIC h v (.inr (.inl (.inr 0))); rwa [val_eIC_c] at this
  have e3 : extX (v ∘ (eIC h).symm) 3 = v (.inr (.inl (.inr 1))) := by
    have := extX_eIC h v (.inr (.inl (.inr 1))); rwa [val_eIC_c] at this
  have ep : ∀ i : Fin h, extX (v ∘ (eIC h).symm) (4 + i) = v (.inr (.inr (.inl i))) := by
    intro i; have := extX_eIC h v (.inr (.inr (.inl i))); rwa [val_eIC_p] at this
  have er : ∀ i : Fin h, extX (v ∘ (eIC h).symm) (4 + h + i) = v (.inr (.inr (.inr i))) := by
    intro i; have := extX_eIC h v (.inr (.inr (.inr i))); rwa [val_eIC_r] at this
  rw [e0, e1, e2, e3]
  congr 1
  apply decide_eq_decide.2
  constructor
  · intro H
    funext i
    have := H i.val i.isLt
    rw [ep i, er i] at this
    unfold cAN at this
    rw [dif_pos i.isLt] at this
    simpa [gx] using this
  · intro H i hi
    have := congrFun H ⟨i, hi⟩
    rw [ep ⟨i, hi⟩, er ⟨i, hi⟩]
    unfold cAN
    rw [dif_pos hi]
    simpa [gx] using this

end Colour

end Node

end Graded
