import GradedSynthesis.Closures.BitMachine.Compiler.EmitKit
import GradedSynthesis.Closures.BitMachine.Compiler.EmitBlocksCore
import GradedSynthesis.Closures.BitMachine.Compiler.SelectDesc
import GradedSynthesis.Closures.BitMachine.BankDet.BankConstruction
import GradedSynthesis.Closures.BitMachine.BankDet.BenesMach

/-!
# Constructive Block, Matrix, and Open Node-Shell Emitters (`EmitBlocksShell`)

Builds certified `EmitKit.Gen` emitters (100% computable `BitWhile.DetProg`s with polynomial
bit-cost bounds) for every `SelectDesc`-specific block, matrix table, and open node shell:

* Part 1: Leaf interpreter (`Gen.emitLeafCircBComp`), XOR lookup (`Gen.emitXorLkPreComp`,
  `Gen.emitXorLkDesc`), and height-1 leaf slot call (`Gen.emitLeafSlotCallDesc`).
* Part 2: Time-slot swap (`Gen.emitTsSwapComp`, `Gen.emitTimeSlotDesc`) and colour-step
  (`Gen.emitColPrepWC`, `Gen.emitColTestWC`, `Gen.emitColChMdWC`, `Gen.emitColourStepDesc`).
* Part 3: Beneš network (`Gen.emitNetComp`, `Gen.emitRouteComp`), per-level bank data
  (`Gen.emitLevelBankInfo`), packed supply (`Gen.emitBatchPreComp`, `Gen.emitPackedSupplyDesc`),
  and packed child call (`Gen.emitPackedChildCallDesc`).
* Part 4: Open node shell (`Gen.emitNodeAssembleDesc`) and bottom-up matrix builders
  (`Gen.emitBlockQ`, `Gen.emitLeafMatComp`, `Gen.emitPackedMatComp`).
-/

open Matrix
open Graded.BitWhile

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded.CompileV3

namespace Gen

/-! ## Shared Helpers -/

/-- Bind-guarded array append: evaluates `g₁` and `g₂` once each via a single pair bind. -/
private def appendArrB {Γ : GenCtx} {xs ys : Γ.X → List Val}
    (g₁ : Gen Γ (fun x => Val.arr (xs x)))
    (g₂ : Gen Γ (fun x => Val.arr (ys x))) :
    Gen Γ (fun x => Val.arr (xs x ++ ys x)) :=
  let gp := pair g₁ g₂
  bind gp (appendArr (fst (bindVal (hf₁ := gp.small))) (snd (bindVal (hf₁ := gp.small))))

/-- Helper lemma: `valOfFinVec f _root_.id = Val.arr (List.ofFn f)`. -/
lemma valOfFinVec_id_eq {n : ℕ} (f : Fin n → Val) :
    valOfFinVec f _root_.id = Val.arr (List.ofFn f) := by
  simp [valOfFinVec, valOfList, List.map_ofFn]

/-- Helper lemma: `valOfFinVec _root_.id f = Val.arr (List.ofFn f)`. -/
lemma valOfFinVec_id_left {n : ℕ} (f : Fin n → Val) :
    valOfFinVec _root_.id f = Val.arr (List.ofFn f) := by
  simp [valOfFinVec, valOfList]

/-- Helper lemma: `Val.arr ((gs.map (gateValOf w)).reverse) = gateListValOf w gs.reverse`. -/
lemma arr_reverse_gateListValOf {ι : Type*} (w : ι → ℕ) (gs : List (Gate ι)) :
    Val.arr ((gs.map (gateValOf w)).reverse) = gateListValOf w gs.reverse := by
  simp [gateListValOf, valOfList, List.map_reverse]

/-- Helper lemma: `Small` for `Fin.val` inside `finArgCtx`. -/
lemma small_finIdx {Γ : GenCtx} {n : Γ.X → ℕ} (hn : Small Γ n) :
    Small (finArgCtx Γ n hn) (fun z => z.i) := by
  rcases hn with ⟨k, hk⟩
  exact ⟨k, fun z => le_trans (le_of_lt z.hi) (hk z.x)⟩

/-- Helper lemma: lift `Small` along `finArgCtx`. -/
lemma small_liftFin {Γ : GenCtx} {n f : Γ.X → ℕ} (hn : Small Γ n) (hf : Small Γ f) :
    Small (finArgCtx Γ n hn) (fun z => f z.x) := by
  rcases hf with ⟨k, hk⟩
  exact ⟨k, fun z => hk z.x⟩

/-- Helper lemma: lift `Small` along `bindCtx`. -/
lemma small_liftBind {Γ : GenCtx} {f₁ : Γ.X → Val} {hf₁ : Small Γ (fun x => (f₁ x).bitLen)}
    {f : Γ.X → ℕ} (hf : Small Γ f) :
    Small (bindCtx Γ hf₁) f := hf

/-- Helper lemma: `Small` for `n` from a `valOfFinVec` generator of length `n`. -/
lemma small_len_valOfFinVec {Γ : GenCtx} {n : Γ.X → ℕ} {v : ∀ x, Fin (n x) → Val}
    (g : Gen Γ (fun x => valOfFinVec (v x) _root_.id)) : Small Γ n :=
  Small.mono (Small.length_of_arr g.small) (fun x => by simp)

/-- Helper lemma: monotonicity of `Nat.size`. -/
private lemma nat_size_mono' {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size :=
  BankDet.nat_size_mono' h

/-- Helper lemma: `l.length ≤ (Val.arr l).bitLen`. -/
lemma list_length_le_bitLen_arr (l : List Val) : l.length ≤ (Val.arr l).bitLen := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [Val.bitLen_arr, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega

/-- General array-or-value indexing `valGetD` working on ANY `Gen Γ f` (no `Val.arr` head required). -/
def valGetD (v : Val) (i : ℕ) : Val :=
  match v with
  | .arr xs => xs.getD i (.int 0)
  | _ => .int 0

@[simp] lemma valGetD_arr (xs : List Val) (i : ℕ) :
    valGetD (Val.arr xs) i = xs.getD i (.int 0) := rfl

@[simp] lemma valGetD_valOfFinVec {α : Type*} {n : ℕ} (enc : α → Val) (v : Fin n → α)
    (i : ℕ) (hi : i < n) :
    valGetD (valOfFinVec enc v) i = enc (v ⟨i, hi⟩) := by
  simp [valGetD, valOfFinVec, valOfList, List.getD_eq_getElem?_getD, hi]

@[simp] lemma valGetD_valOfBits {n : ℕ} (v : Fin n → Bool) (i : ℕ) (hi : i < n) :
    valGetD (valOfBits v) i = valOfBool (v ⟨i, hi⟩) :=
  valGetD_valOfFinVec valOfBool v i hi

@[simp] lemma valGetD_valOfPair_zero (a b : Val) : valGetD (valOfPair a b) 0 = a := rfl
@[simp] lemma valGetD_valOfPair_one (a b : Val) : valGetD (valOfPair a b) 1 = b := rfl

/-- General indexing combinator working on any `Gen Γ f` without requiring a `Val.arr` head. -/
def getValD {Γ : GenCtx} {f : Γ.X → Val} {i : Γ.X → ℕ}
    (ga : Gen Γ f) (gi : Gen Γ (fun x => valOfNat (i x))) :
    Gen Γ (fun x => valGetD (f x) (i x)) :=
  binaryOp .get (fun x => valGetD (f x) (i x))
    (fun x => 2 * (f x).bitLen + 2 * (valOfNat (i x)).bitLen + 2) ga gi
    (fun x env h2 h3 => by cases hfx : f x <;> simp [evalExpr, valGetD, h2, h3, hfx, valOfNat])
    (fun x env h2 h3 => by cases hfx : f x <;> simp [evalExpr, h2, h3, hfx, valOfNat] <;> omega)
    (Small.add (Small.add (Small.of_le_mul 2 ga.small (fun _ => le_rfl))
      (Small.of_le_mul 2 gi.small (fun _ => le_rfl))) (Small.const 2))

/-- Boolean conjunction combinator on `Gen`. -/
private def andBool {Γ : GenCtx} {a b : Γ.X → Bool}
    (ga : Gen Γ (fun x => valOfBool (a x)))
    (gb : Gen Γ (fun x => valOfBool (b x))) :
    Gen Γ (fun x => valOfBool (a x && b x)) :=
  iteDep ga
    (congr (liftSub gb) (fun z => by change valOfBool (b z.1) = valOfBool (a z.1 && b z.1); rw [z.2]; rfl))
    (congr (constBool false) (fun z => by change valOfBool false = valOfBool (a z.1 && b z.1); rw [z.2]; rfl))

/-- Helper lemma: `h ∘ Fin.append f g = Fin.append (h ∘ f) (h ∘ g)`. -/
lemma comp_finAppend {α β : Type*} {a b : ℕ} (h : α → β) (f : Fin a → α) (g : Fin b → α) :
    (fun k : Fin (a + b) => h (Fin.append f g k)) = Fin.append (h ∘ f) (h ∘ g) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- Helper lemma: `l.flatMap (fun a => [f a]) = l.map f`. -/
lemma flatMap_singleton_fn {α β : Type*} (f : α → β) (l : List α) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- Helper lemma: `valOfFinVec` of an appended `Fin (a + b)` vector equals array append. -/
lemma valOfFinVec_finAppend {a b : ℕ} {f : Fin a → Val} {g : Fin b → Val} :
    valOfFinVec (Fin.append f g) _root_.id =
      Val.arr ((List.ofFn f) ++ (List.ofFn g)) := by
  rw [valOfFinVec_id_eq]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    by_cases hlt : i < a
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      have hcast : (⟨i, by simp at hi1; omega⟩ : Fin (a + b)) = Fin.castAdd b ⟨i, hlt⟩ := rfl
      rw [hcast, Fin.append_left]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      have hi_lt : i < a + b := by simpa using hi1
      have hnat : (⟨i, hi_lt⟩ : Fin (a + b)) = Fin.natAdd a ⟨i - a, by omega⟩ := by
        ext; dsimp; omega
      rw [hnat, Fin.append_right]
      simp

/-- Helper lemma: `valOfFinVec` of `Fin.snoc f x` equals pushing `x` onto `valOfFinVec f`. -/
lemma valOfFinVec_finSnoc {n : ℕ} {f : Fin n → Val} {x : Val} :
    valOfFinVec (Fin.snoc f x) _root_.id =
      Val.arr (List.ofFn f ++ [x]) := by
  rw [valOfFinVec_id_eq]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    by_cases hlt : i < n
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      have hcast : (⟨i, by simp at hi1; omega⟩ : Fin (n + 1)) = (⟨i, hlt⟩ : Fin n).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    · have hi : i = n := by simp at hi1; omega
      subst hi
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
      have hlast : (⟨i, by omega⟩ : Fin (i + 1)) = Fin.last i := rfl
      rw [hlast, Fin.snoc_last]

/-- Helper lemma: `List.ofFn (Prop21.bitsEquivFin k) = allBits k`. -/
lemma ofFn_bitsEquivFin_eq_allBits : ∀ k : ℕ,
    List.ofFn (Prop21.bitsEquivFin k) = allBits k
  | 0 => by
      simp only [allBits, List.ofFn_succ, List.ofFn_zero]
      rfl
  | k + 1 => by
      rw [allBits.eq_def]
      dsimp only
      apply List.ext_getElem
      · simp [length_allBits]; rw [pow_succ]; omega
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        by_cases hlt : i < 2 ^ k
        · rw [List.getElem_append_left (by simp [length_allBits, hlt])]
          simp only [List.getElem_map, ← ofFn_bitsEquivFin_eq_allBits k, List.getElem_ofFn]
          simp only [Prop21.bitsEquivFin, Equiv.trans_apply, Equiv.prodCongr_apply,
            finCongr_apply, finProdFinEquiv_symm_apply, Prod.map_apply,
            Fin.consEquiv_apply, Fin.coe_cast]
          have hdiv : i / 2 ^ k = 0 := Nat.div_eq_of_lt hlt
          have hmod : i % 2 ^ k = i := Nat.mod_eq_of_lt hlt
          simp [Fin.divNat, Fin.modNat, hdiv, hmod, Prop21.finTwoEquivBool]
          rfl
        · rw [List.getElem_append_right (by simp [length_allBits]; omega)]
          simp only [List.length_map, length_allBits, List.getElem_map,
            ← ofFn_bitsEquivFin_eq_allBits k, List.getElem_ofFn]
          simp only [Prop21.bitsEquivFin, Equiv.trans_apply, Equiv.prodCongr_apply,
            finCongr_apply, finProdFinEquiv_symm_apply, Prod.map_apply,
            Fin.consEquiv_apply, Fin.coe_cast]
          have hi_lt : i < 2 ^ (k + 1) := by simpa using hi1
          have hdiv : i / 2 ^ k = 1 := by
            have h1 : i < 2 * 2 ^ k := by rw [← pow_succ']; exact hi_lt
            have h2 : 1 ≤ i / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).2 (by omega)
            have h3 : i / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).2 (by omega)
            omega
          have hmod : i % 2 ^ k = i - 2 ^ k := by
            have := Nat.div_add_mod i (2 ^ k)
            rw [hdiv, mul_one] at this
            omega
          simp [Fin.divNat, Fin.modNat, hdiv, hmod, Prop21.finTwoEquivBool]
          rfl

/-- Helper lemma: `seqListDesc (List.ofFn d) = circSeqFinDesc d`. -/
lemma seqListDesc_ofFn_eq_circSeqFinDesc {ι : Type*} :
    ∀ {n : ℕ} (d : Fin n → CircuitDesc ι),
      seqListDesc (List.ofFn d) = circSeqFinDesc d
  | 0, _ => rfl
  | _ + 1, d => by
      simp only [List.ofFn_succ, seqListDesc, circSeqFinDesc]
      rw [seqListDesc_ofFn_eq_circSeqFinDesc]

/-- Helper lemma: indexing into a flattened 2D `finRange` grid `(List.finRange a).flatMap ...`. -/
lemma flatMap_finRange_eq_ofFn {α : Type*} (a b : ℕ) (f : Fin a → Fin b → α) :
    (List.finRange a).flatMap (fun i => (List.finRange b).map fun k => f i k) =
      List.ofFn (fun idx : Fin (a * b) =>
        let p := finProdFinEquiv.symm idx
        f p.1 p.2) := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      simp only [Function.comp_def]
      rw [ih (fun i k => f i.succ k)]
      apply List.ext_getElem
      · simp [Nat.succ_mul]; omega
      · intro j hj1 hj2
        have hj_lt : j < (a + 1) * b := by simpa using hj2
        have hbpos : 0 < b := by
          by_contra h0; simp only [not_lt, Nat.le_zero] at h0
          rw [h0, mul_zero] at hj_lt; exact Nat.not_lt_zero _ hj_lt
        rw [List.getElem_ofFn]
        by_cases hjb : j < b
        · rw [List.getElem_append_left (by simp [hjb])]
          simp only [List.getElem_map, List.getElem_finRange, finProdFinEquiv_symm_apply,
            Fin.divNat, Fin.modNat]
          have hdiv : j / b = 0 := Nat.div_eq_of_lt hjb
          have hmod : j % b = j := Nat.mod_eq_of_lt hjb
          congr 1 <;> ext <;> simp [hdiv, hmod]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, List.getElem_ofFn,
            finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
          have hdiv : (j - b) / b + 1 = j / b := by
            have h1 : 1 ≤ j / b := (Nat.le_div_iff_mul_le hbpos).2 (by omega)
            have h2 : j = (j - b) + b := by omega
            conv_rhs => rw [h2, Nat.add_div_right _ hbpos]
          have hmod : (j - b) % b = j % b := by
            have h2 : j = (j - b) + b := by omega
            conv_rhs => rw [h2, Nat.add_mod_right]
          congr 1 <;> ext <;> simp [hdiv, hmod]

/-- Slice a subarray `[off, off + len)` out of an array `arr`. -/
private def sliceArr {Γ : GenCtx} {xs : Γ.X → List Val} {off len : Γ.X → ℕ}
    (gArr : Gen Γ (fun x => Val.arr (xs x)))
    (gOff : Gen Γ (fun x => valOfNat (off x)))
    (gLen : Gen Γ (fun x => valOfNat (len x)))
    (hLen : Small Γ len)
    (hBound : ∀ x, off x + len x ≤ (xs x).length) :
    Gen Γ (fun x => Val.arr (List.ofFn fun i : Fin (len x) =>
      (xs x)[off x + i.1]'(by have := hBound x; omega))) :=
  congr
    (tabulate len
      (fun x i => (xs x)[off x + i.1]'(by have := hBound x; omega))
      gLen hLen
      (congr (getArrD (liftFin gArr) (addNat (liftFin gOff) finIdx)) (fun z => by
        have hlt : off z.x + z.i < (xs z.x).length := by have := hBound z.x; have := z.hi; omega
        rw [List.getD_eq_getElem _ _ hlt])))
    (fun x => valOfFinVec_id_left _)

/-! ## Part 1: Leaf Interpreter (`emitLeafCircBComp`) & XOR Lookup (`emitXorLkDesc`, `emitLeafSlotCallDesc`) -/

section LeafAndXorLk

private lemma hAComp_eq_hReg (bexp m K : ℕ) :
    hAComp bexp m K = Circ.hReg (Micro.addrW (bexp := bexp) (m := m) (K := K)) := by
  unfold hAComp Circ.hReg Circ.hLayer Logical.coinW
  rw [List.ofFn_eq_map, List.map_map, List.map_map, List.map_map]
  rfl

private lemma copyFComp_eq_single (bexp m K : ℕ) :
    copyFComp bexp m K =
      [Gate.cnot
        (Micro.φF (BProg.sigW ((Micro.flagP bexp).out ())))
        (Micro.flagW (bexp := bexp) (m := m) (K := K))] := rfl

private lemma flagP_out_sigW_eq (bexp m K : ℕ) :
    Micro.φF (bexp := bexp) (m := m) (K := K) (BProg.sigW ((Micro.flagP bexp).out ())) =
      if h : bexp = 0 then
        Micro.dOutW Micro.fdO
      else
        Micro.fAncW ⟨2 * bexp - 1, by unfold Micro.nF; rw [Micro.length_flagGates]; omega⟩ := by
  cases bexp with
  | zero =>
      simp [Micro.flagP, Micro.SLP.toBProg, Micro.accIdx, BProg.sigW, Micro.φF, Micro.flagInW]
  | succ b =>
      have hne : b + 1 ≠ 0 := Nat.succ_ne_zero b
      rw [dif_neg hne]
      have hge : ¬ Micro.accIdx (b + 1) (b + 1) < 1 + 2 * (b + 1) := by
        simp only [Micro.accIdx]; omega
      simp only [Micro.flagP, Micro.SLP.toBProg, dif_neg hge, BProg.sigW, Micro.φF]
      congr 1
      ext
      simp only [Micro.accIdx]
      omega

private lemma eTC_dAncW (bexp m K : ℕ) (j : Fin (Micro.nD bexp m K)) :
    (eTC bexp m K (.inl (.inl j))).1 = j.1 := by
  unfold eTC tLComp eScrMC
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
    finSumFinEquiv_apply_left, finCongr_apply, Fin.val_castAdd, Fin.val_cast]

private lemma eTC_fdO (bexp m K : ℕ) :
    (eTC bexp m K (.inl (.inr (.inl Micro.fdO)))).1 = Micro.nD bexp m K := by
  unfold eTC tLComp eScrMC eDecOC Micro.fdO
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply,
    Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast]
  rfl

private lemma eTC_obO (bexp m K : ℕ) (i : Fin (Prog.k2 bexp)) :
    (eTC bexp m K (.inl (.inr (.inl (Micro.obO i.1 i.2))))).1 = Micro.nD bexp m K + 1 + i.1 := by
  unfold eTC tLComp eScrMC eDecOC Micro.obO
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply,
    Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast]
  omega

private lemma eTC_osO (bexp m K : ℕ) :
    (eTC bexp m K (.inl (.inr (.inl Micro.osO)))).1 = Micro.nD bexp m K + 2 * bexp + 2 := by
  unfold eTC tLComp eScrMC eDecOC Micro.osO Prog.k2
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply,
    Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast]
  change Micro.nD bexp m K + (1 + (2 * bexp + 1 + 0)) = _
  omega

private lemma eTC_fAncW (bexp m K : ℕ) (j : Fin (Micro.nF bexp)) :
    (eTC bexp m K (.inl (.inr (.inr j)))).1 = Micro.nD bexp m K + (2 * bexp + 3) + j.1 := by
  unfold eTC tLComp eScrMC
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply,
    Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast]
  omega

private lemma eTC_ctrl (bexp m K : ℕ) (k : Fin 3) :
    (eTC bexp m K (.inr k)).1 =
      Micro.nD bexp m K + (2 * bexp + 3) + Micro.nF bexp + k.1 := by
  unfold eTC tLComp
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
    finSumFinEquiv_apply_right, Fin.val_natAdd]

private lemma nD_eq_formula (bexp m K : ℕ) :
    Micro.nD bexp m K = 2 + (17 + 7 * m + 8 * bexp) * K :=
  Micro.nD_eq bexp m K

private lemma decOuts_eq_decOList (bexp : ℕ) : decOuts bexp = decOList bexp := rfl

private lemma eTC_decOuts (bexp m K : ℕ) (k : Fin (decOuts bexp).length) :
    (eTC bexp m K (.inl (.inr (.inl ((decOuts bexp)[k.1]'k.2))))).1 =
      Micro.nD bexp m K + k.1 := by
  have hk_lt : k.1 < 2 * bexp + 3 := by rw [← length_decOuts bexp]; exact k.2
  by_cases h0 : k.1 = 0
  · have hget : (decOuts bexp)[k.1]'k.2 = Micro.fdO := by
      simp [decOuts, h0, Micro.fdO]
    rw [hget, eTC_fdO, h0, add_zero]
  · by_cases hmid : k.1 < 2 * bexp + 2
    · have hi : k.1 - 1 < Prog.k2 bexp := by unfold Prog.k2; omega
      have hlen1 : ([Sum.inl ()] ++ (List.finRange (Prog.k2 bexp)).map
          (fun i => (Sum.inr (Sum.inl i) : Micro.DecO bexp))).length = 1 + Prog.k2 bexp := by
        simp; omega
      have hget : (decOuts bexp)[k.1]'k.2 = Micro.obO (k.1 - 1) hi := by
        unfold decOuts
        rw [List.getElem_append_left (by rw [hlen1]; unfold Prog.k2; omega)]
        rw [List.getElem_append_right (by simp; omega)]
        simp [Micro.obO]
      rw [hget, eTC_obO bexp m K ⟨k.1 - 1, hi⟩]
      dsimp only
      omega
    · have hlast : k.1 = 2 * bexp + 2 := by omega
      have hlen1 : ([Sum.inl ()] ++ (List.finRange (Prog.k2 bexp)).map
          (fun i => (Sum.inr (Sum.inl i) : Micro.DecO bexp))).length = 2 * bexp + 2 := by
        simp [Prog.k2]
      have hget : (decOuts bexp)[k.1]'k.2 = Micro.osO := by
        unfold decOuts
        rw [List.getElem_append_right (by rw [hlen1]; omega)]
        simp [hlen1, hlast, Micro.osO]
      rw [hget, eTC_osO, hlast]
      omega

/-- Abbreviated wire maps for `emitLeafCircBComp`. -/
private abbrev leafWX {bexp m K : ℕ}
    (w : Micro.PL bexp m K ⊕ Fin (tLComp bexp m K) → ℕ) : Micro.XW bexp m K → ℕ :=
  fun u => w (outXC u)

private abbrev leafWE {bexp m K : ℕ}
    (w : Micro.PL bexp m K ⊕ Fin (tLComp bexp m K) → ℕ) : Micro.IWE bexp m K → ℕ :=
  fun u => leafWX w (.inr u)

private abbrev leafWI {bexp m K : ℕ}
    (w : Micro.PL bexp m K ⊕ Fin (tLComp bexp m K) → ℕ) : Micro.IWm bexp m K → ℕ :=
  fun u => leafWE w (.inl u)

/-- Helper lemma: `Micro.φF (.inl i)` decomposed as `[fdO] ++ data ++ kW`. -/
private lemma flagInW_eq_append {bexp m K : ℕ}
    (w : Micro.PL bexp m K ⊕ Fin (tLComp bexp m K) → ℕ) :
    Val.arr ([valOfNat (leafWI w (Micro.dOutW Micro.fdO))] ++
      (List.ofFn (fun b : Fin bexp => valOfNat (w (.inl (.inr (.inr (.inr b)))))) ++
       List.ofFn (fun b : Fin bexp => valOfNat (leafWI w (Micro.kW b))))) =
      valOfFinVec (fun i : Fin (1 + 2 * bexp) => valOfNat (leafWI w (Micro.φF (.inl i)))) _root_.id := by
  rw [valOfFinVec_id_eq]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    have hi_lt : i < 1 + 2 * bexp := by simpa using hi2
    rw [List.getElem_ofFn]
    by_cases h0 : i = 0
    · subst h0; simp [Micro.φF, Micro.flagInW]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_singleton]
      by_cases h1 : i - 1 < bexp
      · rw [List.getElem_append_left (by simp [h1]), List.getElem_ofFn]
        simp [Micro.φF, Micro.flagInW, h0, h1, leafWI, leafWE, leafWX, Micro.dataW, Micro.qW, outXC]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
        simp only [List.length_ofFn, Micro.φF, Micro.flagInW, h0, h1, ↓reduceDIte]
        have hk : Micro.kW (bexp := bexp) (m := m) (K := K) ⟨i - 1 - bexp, by omega⟩ =
            Micro.dOutW (Micro.obO (bexp + (i - 1 - bexp)) (by unfold Prog.k2; omega)) := rfl
        rw [hk]
        apply congrArg (fun u => valOfNat (leafWI w (Micro.dOutW u)))
        have hnat : bexp + (i - 1 - bexp) = i - 1 := by omega
        simp only [Micro.obO]
        congr 2; ext; exact hnat

/-- Helper 1a: emit `decCPComp (Micro.decP7 bexp m K)` and `hAComp`. -/
private def emitLeafDecAndHA {Γ : GenCtx} {bexp m K : Γ.X → ℕ}
    {w : ∀ x, Micro.PL (bexp x) (m x) (K x) ⊕ Fin (tLComp (bexp x) (m x) (K x)) → ℕ}
    (gBexp : Gen Γ (fun x => valOfNat (bexp x)))
    (gM : Gen Γ (fun x => valOfNat (m x)))
    (gK : Gen Γ (fun x => valOfNat (K x)))
    (gProg : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (K x) => valOfNat (w x (.inl (.inr (.inl k))))) _root_.id))
    (gAddr : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (m x) =>
        valOfNat (w x (.inl (.inr (.inr (.inl (.inl i))))))) _root_.id))
    (gTmp : Gen Γ (fun x =>
      valOfFinVec (fun s : Fin (tLComp (bexp x) (m x) (K x)) =>
        valOfNat (w x (.inr s))) _root_.id)) :
    Gen Γ (fun x => Val.arr
      [gateListValOf (leafWI (w x)) (hAComp (bexp x) (m x) (K x)),
       gateListValOf (leafWI (w x)) (decCPComp (Micro.decP7 (bexp x) (m x) (K x)))]) :=
  have hTL : Small Γ (fun x => tLComp (bexp x) (m x) (K x)) := small_len_valOfFinVec gTmp
  have hND : Small Γ (fun x => Micro.nD (bexp x) (m x) (K x)) :=
    Small.mono hTL (fun x => by unfold tLComp; omega)
  have hDecOutLen : Small Γ (fun x => (decOuts (bexp x)).length) :=
    Small.mono hTL (fun x => by rw [length_decOuts]; unfold tLComp; omega)
  let gND : Gen Γ (fun x => valOfNat (Micro.nD (bexp x) (m x) (K x))) :=
    congr (addNat (constNat 2)
      (mulNat (addNat (addNat (constNat 17) (mulNat (constNat 7) gM))
        (mulNat (constNat 8) gBexp)) gK))
      (fun x => by rw [nD_eq_formula])
  let gTwoBexp3 : Gen Γ (fun x => valOfNat (2 * bexp x + 3)) :=
    addNat (mulNat (constNat 2) gBexp) (constNat 3)
  let gTmpArr : Gen Γ (fun x =>
      Val.arr (List.ofFn fun s : Fin (tLComp (bexp x) (m x) (K x)) => valOfNat (w x (.inr s)))) :=
    congr gTmp (fun x => valOfFinVec_id_eq _)
  let gDAnc : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Micro.nD (bexp x) (m x) (K x)) =>
        valOfNat (leafWI (w x) (Micro.dAncW j))) _root_.id) :=
    congr (sliceArr gTmpArr (constNat 0) gND hND
      (fun x => by simp only [List.length_ofFn, tLComp]; omega))
      (fun x => by
        rw [valOfFinVec_id_eq]; congr 1; apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_ofFn, leafWI, leafWE, leafWX, Micro.dAncW, outXC]
          congr 3; ext; rw [eTC_dAncW]; dsimp; omega)
  let gDOut : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (decOuts (bexp x)).length =>
        valOfNat (leafWI (w x) (Micro.dOutW ((decOuts (bexp x))[k.1]'k.2)))) _root_.id) :=
    congr (sliceArr gTmpArr gND
      (congr gTwoBexp3 (fun x => by rw [length_decOuts])) hDecOutLen
      (fun x => by simp only [List.length_ofFn, length_decOuts, tLComp]; omega))
      (fun x => by
        rw [valOfFinVec_id_eq]; congr 1; apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_ofFn, leafWI, leafWE, leafWX, Micro.dOutW, outXC]
          apply congrArg valOfNat; apply congrArg (w x); apply congrArg Sum.inr; apply Fin.ext
          exact (eTC_decOuts (bexp x) (m x) (K x) ⟨i, by simpa using hi2⟩).symm)
  let gHA : Gen Γ (fun x => gateListValOf (leafWI (w x)) (hAComp (bexp x) (m x) (K x))) :=
    congr (hReg (w := fun x => leafWI (w x)) (r := fun x => Micro.addrW) gAddr)
      (fun x => by rw [hAComp_eq_hReg])
  let gDecIn : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (K x + m x) => valOfNat (leafWI (w x) (Micro.φD (.inl i)))) _root_.id) :=
    congr (appendArrB (congr gProg (fun x => valOfFinVec_id_eq _))
      (congr gAddr (fun x => valOfFinVec_id_eq _)))
      (fun x => by
        have hfun : (fun i : Fin (K x + m x) => valOfNat (leafWI (w x) (Micro.φD (.inl i)))) =
            Fin.append (fun i => valOfNat (w x (.inl (.inr (.inl i)))))
              (fun i => valOfNat (w x (.inl (.inr (.inr (.inl (.inl i))))))) := by
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp [Micro.φD, Fin.append_left, Micro.progW, leafWI, leafWE, leafWX, outXC]
          · simp [Micro.φD, Fin.append_right, Micro.addrW, Micro.qW, leafWI, leafWE, leafWX, outXC]
        rw [hfun, valOfFinVec_finAppend])
  let gDecCP : Gen Γ (fun x =>
      gateListValOf (leafWI (w x)) (decCPComp (Micro.decP7 (bexp x) (m x) (K x)))) :=
    congr (emitDecP7CompileOf (w := fun x u => leafWI (w x) (Micro.φD u)) gBexp gM gK gDecIn gDAnc gDOut)
      (fun x => by unfold decCPComp; rw [gateListValOf_map, decOuts_eq_decOList]; rfl)
  arr2 gHA gDecCP

/-- Helper 1b: emit `fwdFComp`, `copyFComp`, `restOpComp`, `enG`, and the 3 control wires. -/
private def emitLeafFlagAndRest {Γ : GenCtx} {bexp m K : Γ.X → ℕ}
    {w : ∀ x, Micro.PL (bexp x) (m x) (K x) ⊕ Fin (tLComp (bexp x) (m x) (K x)) → ℕ}
    (gBexp : Gen Γ (fun x => valOfNat (bexp x)))
    (gM : Gen Γ (fun x => valOfNat (m x)))
    (gK : Gen Γ (fun x => valOfNat (K x)))
    (gMu : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin 2 => valOfNat (w x (.inl (.inl i)))) _root_.id))
    (gFlag : Gen Γ (fun x => valOfNat (w x (.inl (.inr (.inr (.inl (.inr ()))))))))
    (gData : Gen Γ (fun x =>
      valOfFinVec (fun b : Fin (bexp x) =>
        valOfNat (w x (.inl (.inr (.inr (.inr b)))))) _root_.id))
    (gTmp : Gen Γ (fun x =>
      valOfFinVec (fun s : Fin (tLComp (bexp x) (m x) (K x)) =>
        valOfNat (w x (.inr s))) _root_.id)) :
    Gen Γ (fun x => Val.arr
      [gateListValOf (leafWI (w x)) (fwdFComp (bexp x) (m x) (K x)),
       gateListValOf (leafWI (w x)) (copyFComp (bexp x) (m x) (K x)),
       gateListValOf (leafWI (w x)) (restOpComp (bexp x) (m x) (K x)),
       gateListValOf (leafWX (w x)) (Micro.enG (bexp := bexp x) (m := m x) (K := K x)),
       valOfNat (leafWE (w x) Micro.efE),
       valOfNat (leafWE (w x) Micro.eaE),
       valOfNat (leafWE (w x) Micro.anE)]) :=
  have hBexp : Small Γ bexp := small_len_valOfFinVec gData
  have hTL : Small Γ (fun x => tLComp (bexp x) (m x) (K x)) := small_len_valOfFinVec gTmp
  have hNF : Small Γ (fun x => Micro.nF (bexp x)) :=
    Small.mono hTL (fun x => by unfold tLComp; omega)
  let gND : Gen Γ (fun x => valOfNat (Micro.nD (bexp x) (m x) (K x))) :=
    congr (addNat (constNat 2)
      (mulNat (addNat (addNat (constNat 17) (mulNat (constNat 7) gM))
        (mulNat (constNat 8) gBexp)) gK))
      (fun x => by rw [nD_eq_formula])
  let gNF : Gen Γ (fun x => valOfNat (Micro.nF (bexp x))) :=
    congr (mulNat (constNat 2) gBexp) (fun x => by unfold Micro.nF; rw [Micro.length_flagGates])
  let gOffF : Gen Γ (fun x => valOfNat (Micro.nD (bexp x) (m x) (K x) + (2 * bexp x + 3))) :=
    addNat gND (addNat (mulNat (constNat 2) gBexp) (constNat 3))
  let gOffCtrl : Gen Γ (fun x =>
      valOfNat (Micro.nD (bexp x) (m x) (K x) + (2 * bexp x + 3) + Micro.nF (bexp x))) :=
    addNat gOffF gNF
  let gTmpArr : Gen Γ (fun x =>
      Val.arr (List.ofFn fun s : Fin (tLComp (bexp x) (m x) (K x)) => valOfNat (w x (.inr s)))) :=
    congr gTmp (fun x => valOfFinVec_id_eq _)
  let gFAnc : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Micro.nF (bexp x)) =>
        valOfNat (leafWI (w x) (Micro.fAncW j))) _root_.id) :=
    congr (sliceArr gTmpArr gOffF gNF hNF
      (fun x => by simp only [List.length_ofFn, tLComp]; omega))
      (fun x => by
        rw [valOfFinVec_id_eq]; congr 1; apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_ofFn, leafWI, leafWE, leafWX, Micro.fAncW, outXC]
          congr 3; ext; rw [eTC_fAncW])
  let gFdO : Gen Γ (fun x => valOfNat (leafWI (w x) (Micro.dOutW Micro.fdO))) :=
    congr (getFinVec gTmp gND (fun x => by unfold tLComp; omega))
      (fun x => by
        simp only [leafWI, leafWE, leafWX, Micro.dOutW, outXC]
        apply congrArg valOfNat; apply congrArg (w x); apply congrArg Sum.inr; apply Fin.ext
        exact (eTC_fdO _ _ _).symm)
  let gKW : Gen Γ (fun x =>
      valOfFinVec (fun b : Fin (bexp x) => valOfNat (leafWI (w x) (Micro.kW b))) _root_.id) :=
    congr (sliceArr gTmpArr (addNat (addNat gND (constNat 1)) gBexp) gBexp hBexp
      (fun x => by simp only [List.length_ofFn, tLComp]; omega))
      (fun x => by
        rw [valOfFinVec_id_eq]; congr 1; apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_ofFn, leafWI, leafWE, leafWX, Micro.kW, Micro.dOutW, outXC]
          apply congrArg valOfNat; apply congrArg (w x); apply congrArg Sum.inr; apply Fin.ext
          rw [eTC_obO (i := ⟨bexp x + i, by unfold Prog.k2; simp at hi2; omega⟩)]
          dsimp; omega)
  let gIW : Gen Γ (fun x =>
      valOfFinVec (fun b : Fin (bexp x) => valOfNat (leafWI (w x) (Micro.iW b))) _root_.id) :=
    congr (sliceArr gTmpArr (addNat gND (constNat 1)) gBexp hBexp
      (fun x => by simp only [List.length_ofFn, tLComp]; omega))
      (fun x => by
        rw [valOfFinVec_id_eq]; congr 1; apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_ofFn, leafWI, leafWE, leafWX, Micro.iW, Micro.dOutW, outXC]
          apply congrArg valOfNat; apply congrArg (w x); apply congrArg Sum.inr; apply Fin.ext
          rw [eTC_obO (i := ⟨i, by unfold Prog.k2; simp at hi2; omega⟩)])
  let gPartW : Gen Γ (fun x => valOfNat (leafWI (w x) Micro.partW)) :=
    congr (getFinVec gTmp (addNat (addNat gND (constNat 1)) (mulNat (constNat 2) gBexp))
      (fun x => by unfold tLComp; omega))
      (fun x => by
        simp only [leafWI, leafWE, leafWX, Micro.partW, Micro.dOutW, outXC]
        apply congrArg valOfNat; apply congrArg (w x); apply congrArg Sum.inr; apply Fin.ext
        rw [eTC_obO (i := ⟨2 * bexp x, by unfold Prog.k2; omega⟩)]; rfl)
  let gOsW : Gen Γ (fun x => valOfNat (leafWI (w x) Micro.osW)) :=
    congr (getFinVec gTmp (addNat (addNat gND (mulNat (constNat 2) gBexp)) (constNat 2))
      (fun x => by unfold tLComp; omega))
      (fun x => by
        simp only [leafWI, leafWE, leafWX, Micro.osW, Micro.dOutW, outXC]
        apply congrArg valOfNat; apply congrArg (w x); apply congrArg Sum.inr; apply Fin.ext
        exact (eTC_osO _ _ _).symm)
  let gEfE : Gen Γ (fun x => valOfNat (leafWE (w x) Micro.efE)) :=
    congr (getFinVec gTmp gOffCtrl (fun x => by unfold tLComp; omega))
      (fun x => by
        simp only [leafWE, leafWX, Micro.efE, outXC]
        apply congrArg valOfNat; apply congrArg (w x); apply congrArg Sum.inr; apply Fin.ext
        rw [eTC_ctrl]; simp)
  let gEaE : Gen Γ (fun x => valOfNat (leafWE (w x) Micro.eaE)) :=
    congr (getFinVec gTmp (addNat gOffCtrl (constNat 1)) (fun x => by unfold tLComp; omega))
      (fun x => by
        simp only [leafWE, leafWX, Micro.eaE, outXC]
        apply congrArg valOfNat; apply congrArg (w x); apply congrArg Sum.inr; apply Fin.ext
        rw [eTC_ctrl]; simp)
  let gAnE : Gen Γ (fun x => valOfNat (leafWE (w x) Micro.anE)) :=
    congr (getFinVec gTmp (addNat gOffCtrl (constNat 2)) (fun x => by unfold tLComp; omega))
      (fun x => by
        simp only [leafWE, leafWX, Micro.anE, outXC]
        apply congrArg valOfNat; apply congrArg (w x); apply congrArg Sum.inr; apply Fin.ext
        rw [eTC_ctrl]; simp)
  let gMu0 : Gen Γ (fun x => valOfNat (leafWX (w x) (.inl 0))) :=
    getFinVec gMu (constNat 0) (fun _ => by decide)
  let gMu1 : Gen Γ (fun x => valOfNat (leafWX (w x) (.inl 1))) :=
    getFinVec gMu (constNat 1) (fun _ => by decide)
  let gEnG : Gen Γ (fun x => gateListValOf (leafWX (w x)) (Micro.enG (bexp := bexp x) (m := m x) (K := K x))) :=
    congr (arr4 (gateTof gMu0 gMu1 gEfE) (gateCnot gMu0 gEfE)
      (gateTof gMu0 gMu1 gEaE) (gateCnot gMu1 gEaE))
      (fun _ => rfl)
  let gFlagIn : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (1 + 2 * bexp x) => valOfNat (leafWI (w x) (Micro.φF (.inl i)))) _root_.id) :=
    congr (appendArrB (arr1 gFdO)
      (appendArrB (congr gData (fun x => valOfFinVec_id_eq _))
        (congr gKW (fun x => valOfFinVec_id_eq _))))
      (fun x => flagInW_eq_append (w x))
  let gFwdF : Gen Γ (fun x => gateListValOf (leafWI (w x)) (fwdFComp (bexp x) (m x) (K x))) :=
    congr (emitFlagPFwd (w := fun x u => leafWI (w x) (Micro.φF u)) gBexp gFlagIn gFAnc)
      (fun x => by unfold fwdFComp; rw [gateListValOf_map]; rfl)
  let gCopyFSrc : Gen Γ (fun x =>
      valOfNat (leafWI (w x) (Micro.φF (BProg.sigW ((Micro.flagP (bexp x)).out ()))))) :=
    congr
      (iteDep (c := fun x => decide (bexp x = 0))
        (eqNat gBexp (constNat 0))
        (congr (liftSub gFdO) (fun z => by
          have h0 : bexp z.1 = 0 := of_decide_eq_true z.2
          rw [flagP_out_sigW_eq, dif_pos h0]))
        (congr
          (getFinVec (liftSub gFAnc)
            (subNat (mulNat (constNat 2) (liftSub gBexp)) (constNat 1))
            (fun z => by
              have hne : bexp z.1 ≠ 0 := of_decide_eq_false z.2
              unfold Micro.nF; rw [Micro.length_flagGates]; omega))
          (fun z => by
            have hne : bexp z.1 ≠ 0 := of_decide_eq_false z.2
            rw [flagP_out_sigW_eq, dif_neg hne]
            rfl)))
      (fun _ => rfl)
  let gFlagI : Gen Γ (fun x => valOfNat (leafWI (w x) Micro.flagW)) := gFlag
  let gCopyF : Gen Γ (fun x => gateListValOf (leafWI (w x)) (copyFComp (bexp x) (m x) (K x))) :=
    congr (arr1 (gateCnot gCopyFSrc gFlagI))
      (fun x => by rw [copyFComp_eq_single]; rfl)
  let gRestOp : Gen Γ (fun x => gateListValOf (leafWI (w x)) (restOpComp (bexp x) (m x) (K x))) :=
    congr
      (appendArrB
        (appendArrB
          (appendArrB (arr1 (gateX gFlagI))
            (cxReg (w := fun x => leafWI (w x)) (c := fun x => Micro.kW) (t := fun x => Micro.dataW) gKW gData))
          (cxReg (w := fun x => leafWI (w x)) (c := fun x => Micro.iW) (t := fun x => Micro.dataW) gIW gData))
        (arr2 (gateS gPartW) (gateZ gOsW)))
      (fun x => by unfold restOpComp; simp only [gateListValOf, valOfList, List.map_append]; rfl)
  congr (pushArr (pushArr (arr5 gFwdF gCopyF gRestOp gEnG gEfE) gEaE) gAnE)
    (fun _ => rfl)

/-- Helper 2: assemble `leafGComp` from the pair `(decHA, flagRest)`. -/
private def emitLeafGFromPair {Γ : GenCtx} {bexp m K : Γ.X → ℕ}
    {w : ∀ x, Micro.PL (bexp x) (m x) (K x) ⊕ Fin (tLComp (bexp x) (m x) (K x)) → ℕ}
    (vPair : Gen Γ (fun x => valOfPair
      (Val.arr
        [gateListValOf (leafWI (w x)) (hAComp (bexp x) (m x) (K x)),
         gateListValOf (leafWI (w x)) (decCPComp (Micro.decP7 (bexp x) (m x) (K x)))])
      (Val.arr
        [gateListValOf (leafWI (w x)) (fwdFComp (bexp x) (m x) (K x)),
         gateListValOf (leafWI (w x)) (copyFComp (bexp x) (m x) (K x)),
         gateListValOf (leafWI (w x)) (restOpComp (bexp x) (m x) (K x)),
         gateListValOf (leafWX (w x)) (Micro.enG (bexp := bexp x) (m := m x) (K := K x)),
         valOfNat (leafWE (w x) Micro.efE),
         valOfNat (leafWE (w x) Micro.eaE),
         valOfNat (leafWE (w x) Micro.anE)]))) :
    Gen Γ (fun x =>
      gateListValOf (leafWX (w x)) (leafGComp (Micro.decP7 (bexp x) (m x) (K x)))) :=
  let vLeft := fst vPair
  let vRight := snd vPair
  let vHA : Gen Γ (fun x => gateListValOf (leafWI (w x)) (hAComp (bexp x) (m x) (K x))) :=
    congr (getArrD vLeft (constNat 0)) (fun _ => rfl)
  let vDec : Gen Γ (fun x => gateListValOf (leafWI (w x)) (decCPComp (Micro.decP7 (bexp x) (m x) (K x)))) :=
    congr (getArrD vLeft (constNat 1)) (fun _ => rfl)
  let vFwd : Gen Γ (fun x => gateListValOf (leafWI (w x)) (fwdFComp (bexp x) (m x) (K x))) :=
    congr (getArrD vRight (constNat 0)) (fun _ => rfl)
  let vCopy : Gen Γ (fun x => gateListValOf (leafWI (w x)) (copyFComp (bexp x) (m x) (K x))) :=
    congr (getArrD vRight (constNat 1)) (fun _ => rfl)
  let vRest : Gen Γ (fun x => gateListValOf (leafWI (w x)) (restOpComp (bexp x) (m x) (K x))) :=
    congr (getArrD vRight (constNat 2)) (fun _ => rfl)
  let vEn : Gen Γ (fun x => gateListValOf (leafWX (w x)) (Micro.enG (bexp := bexp x) (m := m x) (K := K x))) :=
    congr (getArrD vRight (constNat 3)) (fun _ => rfl)
  let vEf : Gen Γ (fun x => valOfNat (leafWE (w x) Micro.efE)) :=
    congr (getArrD vRight (constNat 4)) (fun _ => rfl)
  let vEa : Gen Γ (fun x => valOfNat (leafWE (w x) Micro.eaE)) :=
    congr (getArrD vRight (constNat 5)) (fun _ => rfl)
  let vAn : Gen Γ (fun x => valOfNat (leafWE (w x) Micro.anE)) :=
    congr (getArrD vRight (constNat 6)) (fun _ => rfl)
  let vFwdL : Gen Γ (fun x => gateListValOf (leafWE (w x)) (Micro.liftL (fwdFComp (bexp x) (m x) (K x)))) :=
    congr vFwd (fun x => by unfold Micro.liftL; rw [gateListValOf_map]; rfl)
  let vCopyL : Gen Γ (fun x => gateListValOf (leafWE (w x)) (Micro.liftL (copyFComp (bexp x) (m x) (K x)))) :=
    congr vCopy (fun x => by unfold Micro.liftL; rw [gateListValOf_map]; rfl)
  let vRestL : Gen Γ (fun x => gateListValOf (leafWE (w x)) (Micro.liftL (restOpComp (bexp x) (m x) (K x)))) :=
    congr vRest (fun x => by unfold Micro.liftL; rw [gateListValOf_map]; rfl)
  let vAdjRestL : Gen Γ (fun x => gateListValOf (leafWE (w x)) (Micro.liftL (S1.adjL (restOpComp (bexp x) (m x) (K x))))) :=
    congr (adjList (w := fun x => leafWI (w x)) vRest) (fun x => by unfold Micro.liftL; rw [gateListValOf_map]; rfl)
  let vHAL : Gen Γ (fun x => gateListValOf (leafWE (w x)) (Micro.liftL (hAComp (bexp x) (m x) (K x)))) :=
    congr vHA (fun x => by unfold Micro.liftL; rw [gateListValOf_map]; rfl)
  let vDecL : Gen Γ (fun x => gateListValOf (leafWE (w x)) (Micro.liftL (decCPComp (Micro.decP7 (bexp x) (m x) (K x))))) :=
    congr vDec (fun x => by unfold Micro.liftL; rw [gateListValOf_map]; rfl)
  let vFwdLRev : Gen Γ (fun x => gateListValOf (leafWE (w x)) (Micro.liftL (fwdFComp (bexp x) (m x) (K x)).reverse)) :=
    congr (reverseArr vFwdL) (fun x => by
      rw [arr_reverse_gateListValOf]
      unfold Micro.liftL
      rw [List.map_reverse])
  let vCFwd : Gen Γ (fun x => gateListValOf (leafWE (w x)) (cFwdComp (bexp x) (m x) (K x))) :=
    congr
      (appendArrB
        (appendArrB
          (appendArrB vFwdL (ctrlList (w := fun x => leafWE (w x)) vEf vAn vCopyL))
          vFwdLRev)
        (ctrlList (w := fun x => leafWE (w x)) vEf vAn vRestL))
      (fun x => by unfold cFwdComp; simp only [gateListValOf, valOfList, List.map_append, List.append_assoc])
  let vCAdj : Gen Γ (fun x => gateListValOf (leafWE (w x)) (cAdjComp (bexp x) (m x) (K x))) :=
    congr
      (appendArrB
        (appendArrB
          (appendArrB (ctrlList (w := fun x => leafWE (w x)) vEa vAn vAdjRestL) vFwdL)
          (ctrlList (w := fun x => leafWE (w x)) vEa vAn vCopyL))
        vFwdLRev)
      (fun x => by unfold cAdjComp; simp only [gateListValOf, valOfList, List.map_append, List.append_assoc])
  let vMid : Gen Γ (fun x => gateListValOf (leafWX (w x)) ((midEComp (Micro.decP7 (bexp x) (m x) (K x))).map (Gate.map Sum.inr))) :=
    congr
      (appendArrB
        (appendArrB
          (appendArrB
            (appendArrB (appendArrB vHAL vDecL) vCFwd)
            vCAdj)
          vDecL)
        vHAL)
      (fun x => by
        rw [gateListValOf_map]
        unfold midEComp
        simp only [gateListValOf, valOfList, List.map_append, List.append_assoc]
        rfl)
  congr (appendArrB (appendArrB vEn vMid) vEn)
    (fun x => by unfold leafGComp; simp only [gateListValOf, valOfList, List.map_append, List.append_assoc])

/-- Emit `gateListValOf (w x) (leafGatesBComp (bexp x) (m x) (K x))` for the computable
7-remainder-bit leaf interpreter `leafCircBComp`. -/
def emitLeafCircBComp {Γ : GenCtx} {bexp m K : Γ.X → ℕ}
    {w : ∀ x, Micro.PL (bexp x) (m x) (K x) ⊕ Fin (tLComp (bexp x) (m x) (K x)) → ℕ}
    (hw : ∀ x, Function.Injective (w x))
    (gBexp : Gen Γ (fun x => valOfNat (bexp x)))
    (gM : Gen Γ (fun x => valOfNat (m x)))
    (gK : Gen Γ (fun x => valOfNat (K x)))
    (gMu : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin 2 => valOfNat (w x (.inl (.inl i)))) _root_.id))
    (gProg : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (K x) => valOfNat (w x (.inl (.inr (.inl k))))) _root_.id))
    (gAddr : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (m x) =>
        valOfNat (w x (.inl (.inr (.inr (.inl (.inl i))))))) _root_.id))
    (gFlag : Gen Γ (fun x => valOfNat (w x (.inl (.inr (.inr (.inl (.inr ()))))))))
    (gData : Gen Γ (fun x =>
      valOfFinVec (fun b : Fin (bexp x) =>
        valOfNat (w x (.inl (.inr (.inr (.inr b)))))) _root_.id))
    (gTmp : Gen Γ (fun x =>
      valOfFinVec (fun s : Fin (tLComp (bexp x) (m x) (K x)) =>
        valOfNat (w x (.inr s))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (leafGatesBComp (bexp x) (m x) (K x))) :=
  let gPair := pair
    (emitLeafDecAndHA gBexp gM gK gProg gAddr gTmp)
    (emitLeafFlagAndRest gBexp gM gK gMu gFlag gData gTmp)
  let gLeafG := bind gPair
    (emitLeafGFromPair (Γ := bindCtx Γ gPair.small) (bindVal (hf₁ := gPair.small)))
  congr
    (legalList (w := w) hw
      (congr gLeafG (fun x => by rw [gateListValOf_map]; rfl)))
    (fun _ => rfl)

/-- Emit `gateListValOf (w x) (prepRComp (W x))` for a `XorLk.Wires` instance. -/
def emitXorLkPrepRComp {Γ : GenCtx} {ι : Γ.X → Type*} [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {L ah al K : Γ.X → ℕ}
    {W : ∀ x, XorLk.Wires (ι x) (L x) (ah x) (al x) (K x)}
    (gAh : Gen Γ (fun x => valOfNat (ah x)))
    (gAl : Gen Γ (fun x => valOfNat (al x)))
    (gK : Gen Γ (fun x => valOfNat (K x)))
    (gHi : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).hi i))) _root_.id))
    (gLo : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).lo i))) _root_.id))
    (gDst : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((W x).dst k))) _root_.id))
    (gPa : Gen Γ (fun x => valOfFinVec (fun t => valOfNat (w x ((W x).pa t))) _root_.id))
    (gPb : Gen Γ (fun x => valOfFinVec (fun t => valOfNat (w x ((W x).pb t))) _root_.id))
    (gInd : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (w x ((W x).ind (Prop21.bitsEquivFin (al x) idx)))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (prepRComp (W x))) :=
  have hPowAh : Small Γ (fun x => 2 ^ ah x) :=
    Small.mono (small_len_valOfFinVec gPa) (fun x => le_max_left (2 ^ ah x) (2 ^ al x * K x))
  have hPowAl : Small Γ (fun x => 2 ^ al x) := small_len_valOfFinVec gInd
  have hK : Small Γ K := small_len_valOfFinVec gDst
  have hAl : Small Γ al := Small.mono hPowAl (fun x => le_of_lt Nat.lt_two_pow_self)
  have hAh : Small Γ ah := Small.mono hPowAh (fun x => le_of_lt Nat.lt_two_pow_self)
  let gPowAh : Gen Γ (fun x => valOfNat (2 ^ ah x)) :=
    congr (shiftLNat (constNat 1) gAh hAh) (fun x => by simp)
  let gPowAl : Gen Γ (fun x => valOfNat (2 ^ al x)) :=
    congr (shiftLNat (constNat 1) gAl hAl) (fun x => by simp)
  let gPaArr : Gen Γ (fun x =>
      Val.arr (List.ofFn fun t => valOfNat (w x ((W x).pa t)))) :=
    congr gPa (fun x => valOfFinVec_id_eq _)
  let gPaHi : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (w x (paHiC (W x) (Prop21.bitsEquivFin (ah x) idx)))) _root_.id) :=
    congr (sliceArr gPaArr (constNat 0) gPowAh hPowAh (fun x => by
        simp only [List.length_ofFn, Nat.zero_add]
        exact le_max_left (2 ^ ah x) (2 ^ al x * K x)))
      (fun x => by
        rw [valOfFinVec_id_eq]; congr 1; apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp [paHiC, LeafCall.hiIx])
  let gDecHi : Gen Γ (fun x => gateListValOf (w x) (decHiComp (W x))) :=
    emitDecoder gAh gHi gPaHi
  let gDecLo : Gen Γ (fun x => gateListValOf (w x) (W x).decLo) :=
    emitDecoder gAl gLo gInd
  have hProd : Small Γ (fun x => 2 ^ al x * K x) := Small.mul hPowAl hK
  let gProd : Gen Γ (fun x => valOfNat (2 ^ al x * K x)) := mulNat gPowAl gK
  let cP := finArgCtx Γ (fun x => 2 ^ al x * K x) hProd
  let gCopies : Gen Γ (fun x => gateListValOf (w x) (copiesComp (W x))) :=
    congr
      (tabulate (fun x => 2 ^ al x * K x)
        (fun x idx =>
          let p := eOutC (al x) (K x) idx
          gateValOf (w x) (Gate.toffoli ((W x).ind p.1) ((W x).dst p.2) (pbLoC (W x) p)))
        gProd hProd
        (let gBi := divNat finIdx (liftFin gK)
         let gKi := modNat finIdx (liftFin gK)
         have hKpos : ∀ z : cP.X, 0 < K z.x := fun z => by
           by_contra h0; simp only [not_lt, Nat.le_zero] at h0
           have := z.hi; rw [h0, mul_zero] at this; exact Nat.not_lt_zero _ this
         have hBiLt : ∀ z : cP.X, z.i / K z.x < 2 ^ al z.x := fun z =>
           (Nat.div_lt_iff_lt_mul (hKpos z)).2 z.hi
         have hKiLt : ∀ z : cP.X, z.i % K z.x < K z.x := fun z => Nat.mod_lt _ (hKpos z)
         have hPbLt : ∀ z : cP.X, z.i < LeafCall.wd (ah z.x) (al z.x) (K z.x) := fun z =>
           lt_of_lt_of_le z.hi (le_max_right (2 ^ ah z.x) (2 ^ al z.x * K z.x))
         congr
           (gateTof
             (getFinVec (liftFin gInd) gBi hBiLt)
             (getFinVec (liftFin gDst) gKi hKiLt)
             (getFinVec (liftFin gPb) finIdx hPbLt))
           (fun z => by
             change gateValOf (w z.x) (Gate.toffoli _ _ _) = gateValOf (w z.x) (Gate.toffoli _ _ _)
             apply congrArg (gateValOf (w z.x))
             have h1 : (⟨z.i / K z.x, hBiLt z⟩ : Fin (2 ^ al z.x)) =
                 (finProdFinEquiv.symm ⟨z.i, z.hi⟩).1 := by
               ext; simp [finProdFinEquiv_symm_apply, Fin.divNat]
             have h2 : (⟨z.i % K z.x, hKiLt z⟩ : Fin (K z.x)) =
                 (finProdFinEquiv.symm ⟨z.i, z.hi⟩).2 := by
               ext; simp [finProdFinEquiv_symm_apply, Fin.modNat]
             have h3 : (⟨z.i, hPbLt z⟩ : Fin (LeafCall.wd (ah z.x) (al z.x) (K z.x))) =
                 LeafCall.loIx (ah z.x) (al z.x) (K z.x)
                   ((eOutC (al z.x) (K z.x)).symm (eOutC (al z.x) (K z.x) ⟨z.i, z.hi⟩)) := by
               rw [Equiv.symm_apply_apply]; rfl
             change Gate.toffoli ((W z.x).ind (Prop21.bitsEquivFin (al z.x) ⟨z.i / K z.x, hBiLt z⟩))
                 ((W z.x).dst ⟨z.i % K z.x, hKiLt z⟩) ((W z.x).pb ⟨z.i, hPbLt z⟩) =
               Gate.toffoli ((W z.x).ind (eOutC (al z.x) (K z.x) ⟨z.i, z.hi⟩).1)
                 ((W z.x).dst (eOutC (al z.x) (K z.x) ⟨z.i, z.hi⟩).2)
                 (pbLoC (W z.x) (eOutC (al z.x) (K z.x) ⟨z.i, z.hi⟩))
             rw [h1, h2, h3]
             rfl)))
      (fun x => by
        rw [valOfFinVec_id_left]
        unfold copiesComp XorLk.Wires.copyIdx gateListValOf valOfList
        rw [← ofFn_bitsEquivFin_eq_allBits (al x)]
        congr 1
        symm
        rw [List.ofFn_eq_map, List.flatMap_map, List.map_flatMap]
        simp only [List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_cons, List.map_nil]
        rw [flatMap_finRange_eq_ofFn]
        rw [flatMap_singleton_fn, List.map_ofFn]
        rfl)
  congr (appendArrB (appendArrB gDecHi gDecLo) gCopies)
    (fun x => by unfold prepRComp; simp only [gateListValOf, valOfList, List.map_append, List.append_assoc])

/-- Emit `gateListValOf (w x) (preXorComp (W x))`. -/
def emitXorLkPreComp {Γ : GenCtx} {ι : Γ.X → Type*} [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {L ah al K : Γ.X → ℕ}
    {W : ∀ x, XorLk.Wires (ι x) (L x) (ah x) (al x) (K x)}
    (gAh : Gen Γ (fun x => valOfNat (ah x)))
    (gAl : Gen Γ (fun x => valOfNat (al x)))
    (gK : Gen Γ (fun x => valOfNat (K x)))
    (gHi : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).hi i))) _root_.id))
    (gLo : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).lo i))) _root_.id))
    (gDst : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((W x).dst k))) _root_.id))
    (gPa : Gen Γ (fun x => valOfFinVec (fun t => valOfNat (w x ((W x).pa t))) _root_.id))
    (gPb : Gen Γ (fun x => valOfFinVec (fun t => valOfNat (w x ((W x).pb t))) _root_.id))
    (gInd : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (w x ((W x).ind (Prop21.bitsEquivFin (al x) idx)))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (preXorComp (W x))) :=
  congr
    (appendArrB (hReg (w := w) (r := fun x => (W x).dst) gDst)
      (emitXorLkPrepRComp gAh gAl gK gHi gLo gDst gPa gPb gInd))
    (fun x => by unfold preXorComp; simp only [gateListValOf, valOfList, List.map_append])

/-- Emit `descValOf (w x) (xorLkDesc (W x) ...)` using `Emits.feedExtCorr`. -/
def emitXorLkDesc {Γ : GenCtx} {ι : Γ.X → Type*} [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {Lr Lc Lin ah al K : Γ.X → ℕ}
    {W : ∀ x, XorLk.Wires (ι x) (Lr x + Lc x + Lin x) (ah x) (al x) (K x)}
    {gExt : ∀ x, Bits (Fin (Lr x)) × Bits (Fin (Lin x)) → ι x}
    {ec : ∀ x, Bits (Fin (Lc x)) → ι x}
    {Wext : ∀ x, Bits (Fin (Lc x)) ×
      Fin (LeafCall.wd (ah x) (al x) (K x) + LeafCall.wd (ah x) (al x) (K x) + 1) → ι x}
    {acc : ∀ x, ι x}
    {c : ∀ x, Fin (LeafCall.wd (ah x) (al x) (K x) + LeafCall.wd (ah x) (al x) (K x)) → ι x}
    {c₀ : ∀ x, ι x}
    {f : ∀ x, Bits (Fin (Lr x + Lc x + Lin x)) →
      Bits (Fin (ah x)) → Bits (Fin (al x)) → Bits (Fin (K x))}
    (gLr : Gen Γ (fun x => valOfNat (Lr x)))
    (gLc : Gen Γ (fun x => valOfNat (Lc x)))
    (gLin : Gen Γ (fun x => valOfNat (Lin x)))
    (gAh : Gen Γ (fun x => valOfNat (ah x)))
    (gAl : Gen Γ (fun x => valOfNat (al x)))
    (gK : Gen Γ (fun x => valOfNat (K x)))
    (gWd : Gen Γ (fun x => valOfNat (LeafCall.wd (ah x) (al x) (K x))))
    (gLab : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).lab i))) _root_.id))
    (gHi : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).hi i))) _root_.id))
    (gLo : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).lo i))) _root_.id))
    (gDst : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((W x).dst k))) _root_.id))
    (gPa : Gen Γ (fun x => valOfFinVec (fun t => valOfNat (w x ((W x).pa t))) _root_.id))
    (gPb : Gen Γ (fun x => valOfFinVec (fun t => valOfNat (w x ((W x).pb t))) _root_.id))
    (gInd : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (w x ((W x).ind (Prop21.bitsEquivFin (al x) idx)))) _root_.id))
    (gRes : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((W x).res k))) _root_.id))
    (ggExt : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (w x (gExt x (Prop21.eIn (Lr x) (Lin x) idx)))) _root_.id))
    (gec : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (w x (ec x (Prop21.bitsEquivFin (Lc x) idx)))) _root_.id))
    (gWext : Gen Γ (fun x =>
      valOfFinVec (fun idx =>
        valOfNat (w x (Wext x (Prop21.eOut (Lc x)
          (LeafCall.wd (ah x) (al x) (K x) + LeafCall.wd (ah x) (al x) (K x) + 1) idx)))) _root_.id))
    (gAcc : Gen Γ (fun x => valOfNat (w x (acc x))))
    (gC : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x (c x k))) _root_.id))
    (gC0 : Gen Γ (fun x => valOfNat (w x (c₀ x))))
    (gQ : Gen Γ (fun x =>
      valOfFinVec (fun idx =>
        valOfZMod2Mat (lkQC (f x) (Prop21.bitsEquivFin (Lr x + Lc x + Lin x) idx))) _root_.id)) :
    Emits Γ w (fun x =>
      xorLkDesc (W x) (gExt x) (ec x) (Wext x) (acc x) (c x) (c₀ x) (f x)) :=
  let gHReg := hReg (w := w) (r := fun x => (W x).dst) gDst
  let gPrepR := emitXorLkPrepRComp gAh gAl gK gHi gLo gDst gPa gPb gInd
  let gPort : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((W x).port k))) _root_.id) :=
    congr (appendArrB (congr gPa (fun x => valOfFinVec_id_eq _))
      (congr gPb (fun x => valOfFinVec_id_eq _)))
      (fun x => by
        unfold XorLk.Wires.port
        rw [comp_finAppend (fun u => valOfNat (w x u)), valOfFinVec_finAppend]
        rfl)
  let gPack : Gen Γ (fun x => Val.arr
      [gateListValOf (w x) (Circ.hReg (W x).dst),
       gateListValOf (w x) (prepRComp (W x)),
       valOfFinVec (fun k => valOfNat (w x ((W x).port k))) _root_.id]) :=
    arr3 gHReg gPrepR gPort
  bind gPack <|
    let vPack := bindVal (hf₁ := gPack.small)
    let vH : Gen (bindCtx Γ gPack.small) (fun x => gateListValOf (w x) (Circ.hReg (W x).dst)) :=
      congr (getArrD vPack (constNat 0)) (fun _ => rfl)
    let vPrep : Gen (bindCtx Γ gPack.small) (fun x => gateListValOf (w x) (prepRComp (W x))) :=
      congr (getArrD vPack (constNat 1)) (fun _ => rfl)
    let vPort : Gen (bindCtx Γ gPack.small) (fun x => valOfFinVec (fun k => valOfNat (w x ((W x).port k))) _root_.id) :=
      congr (getArrD vPack (constNat 2)) (fun _ => rfl)
    let gPre : Gen (bindCtx Γ gPack.small) (fun x => gateListValOf (w x) (preXorComp (W x))) :=
      congr (appendArrB vH vPrep) (fun x => by unfold preXorComp; simp only [gateListValOf, valOfList, List.map_append])
    let gPost : Gen (bindCtx Γ gPack.small) (fun x => gateListValOf (w x) (postXorComp (W x))) :=
      congr
        (appendArrB (congr (reverseArr vPrep) (fun x => arr_reverse_gateListValOf (w x) _)) vH)
        (fun x => by unfold postXorComp; simp only [gateListValOf, valOfList, List.map_append])
    let gM2 := addNat (liftBind gWd) (liftBind gWd)
    let gFeed := Emits.feedExtCorr (Γ := bindCtx Γ gPack.small) (w := w)
      gM2 (liftBind gRes) vPort
      (liftBind gLr) (liftBind gLc) (liftBind gLin)
      (liftBind ggExt) (liftBind gLab) (liftBind gec) (liftBind gWext)
      (liftBind gAcc) (liftBind gC) (liftBind gC0) vPort (liftBind gQ)
    Emits.seq (Emits.gates gPre) (Emits.seq gFeed (Emits.gates gPost))

/-- Helper: assemble `leafSlotCallDesc` from its 4 prebuilt components without unfolding `LeafCallWiresC`. -/
private def emitLeafSlotCallAssemble {Γ : GenCtx} {ι : Γ.X → Type*}
    {w : ∀ x, ι x → ℕ}
    {bridge interp : ∀ x, List (Gate (ι x))}
    {dXor0 dXor1 : ∀ x, CircuitDesc (ι x)}
    (gBridge : Gen Γ (fun x => gateListValOf (w x) (bridge x)))
    (gInterp : Gen Γ (fun x => gateListValOf (w x) (interp x)))
    (gXor0 : Emits Γ w dXor0)
    (gXor1 : Emits Γ w dXor1) :
    Emits Γ w (fun x =>
      .seq (.gates (bridge x))
        (.seq (dXor0 x)
          (.seq (.gates (interp x))
            (.seq (dXor1 x) (.gates (bridge x).reverse))))) :=
  bind gBridge <|
    let vB := bindVal (hf₁ := gBridge.small)
    Emits.seq (Emits.gates vB)
      (Emits.seq (liftBind gXor0)
        (Emits.seq (Emits.gates (liftBind gInterp))
          (Emits.seq (liftBind gXor1)
            (Emits.gates (congr (reverseArr vB) (fun x => arr_reverse_gateListValOf (w x) _))))))

/-- Helper: emit one of the two XOR lookups (`b = false` or `b = true`) inside `leafSlotCallDesc`. -/
private def emitLeafSlotXor {Γ : GenCtx} {q Lr Lc Lin : Γ.X → ℕ}
    (hq : ∀ x, 4095 ≤ q x)
    {ColAnc ι : Γ.X → Type} [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ}
    {W : ∀ x, ColWiresC (ι x) (Round.hcL (q x) 0) (Round.jcL (q x) 0) (wnCardC (q x) 0)
      (WW4C (q x) 0) (Prog.DW (Depth.bexp (q x)) (Round.hcL (q x) 0) (Round.jcL (q x) 0) 0)
      (ColAnc x)}
    {lw : ∀ x, LeafCallWiresC (q x) (hq x) (Lr x) (Lc x) (Lin x) (W x)}
    {P : ∀ x, Bits (Fin (Lr x)) → Bits (Fin (Lc x)) → Bits (Fin (Lin x)) →
      Round.FDesc (polyWalshFamC (q x)) 1}
    {cA : ∀ x, Bool → Fin (Round.hcL (q x) 0) → Bool}
    (b : Bool)
    (gLr : Gen Γ (fun x => valOfNat (Lr x)))
    (gLc : Gen Γ (fun x => valOfNat (Lc x)))
    (gLin1 : Gen Γ (fun x => valOfNat (Lin x + 1)))
    (gAh : Gen Γ (fun x => valOfNat (CompileV3.ahKC (q x))))
    (gAl : Gen Γ (fun x => valOfNat (CompileV3.alKC (q x))))
    (gKL : Gen Γ (fun x => valOfNat (Round.KL (q x))))
    (gWd : Gen Γ (fun x => valOfNat (LeafCall.wd (CompileV3.ahKC (q x)) (CompileV3.alKC (q x)) (Round.KL (q x)))))
    (gLabAdj : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((lw x).labAdj i))) _root_.id))
    (gHi : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((lw x).hiW i))) _root_.id))
    (gLo : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((lw x).loW i))) _root_.id))
    (gProgK : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((lw x).progK k))) _root_.id))
    (gPa : Gen Γ (fun x => valOfFinVec (fun t => valOfNat (w x ((lw x).paW t))) _root_.id))
    (gPb : Gen Γ (fun x => valOfFinVec (fun t => valOfNat (w x ((lw x).pbW t))) _root_.id))
    (gInd : Gen Γ (fun x =>
      valOfFinVec (fun idx =>
        valOfNat (w x ((lw x).indW (Prop21.bitsEquivFin (CompileV3.alKC (q x)) idx)))) _root_.id))
    (gRes : Gen Γ (fun x =>
      valOfFinVec (fun k => valOfNat (w x (((lw x).lkWiresC b).res k))) _root_.id))
    (gGAdj : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (w x ((lw x).gAdj (Prop21.eIn (Lr x) (Lin x + 1) idx)))) _root_.id))
    (gEc : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (w x ((lw x).ecW (Prop21.bitsEquivFin (Lc x) idx)))) _root_.id))
    (gWork : Gen Γ (fun x =>
      valOfFinVec (fun idx =>
        valOfNat (w x ((lw x).workW (Prop21.eOut (Lc x)
          (CompileV3.wLeafC (q x) + CompileV3.wLeafC (q x) + 1) idx)))) _root_.id))
    (gAcc : Gen Γ (fun x => valOfNat (w x (lw x).accW)))
    (gCorrC : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((lw x).corrCW k))) _root_.id))
    (gCorrC0 : Gen Γ (fun x => valOfNat (w x (lw x).corrC0W)))
    (gQMat : Gen Γ (fun x =>
      valOfFinVec (fun idx =>
        valOfZMod2Mat (lkQC (leafTableC (hq x) (P x) (cA x))
          (Prop21.bitsEquivFin (Lr x + Lc x + (Lin x + 1)) idx))) _root_.id)) :
    Emits Γ w (fun x =>
      xorLkDesc ((lw x).lkWiresC b) (lw x).gAdj (lw x).ecW (lw x).workW (lw x).accW
        (lw x).corrCW (lw x).corrC0W (leafTableC (hq x) (P x) (cA x))) :=
  emitXorLkDesc
    (Lr := Lr) (Lc := Lc) (Lin := fun x => Lin x + 1)
    (ah := fun x => CompileV3.ahKC (q x)) (al := fun x => CompileV3.alKC (q x))
    (K := fun x => Round.KL (q x))
    (W := fun x => (lw x).lkWiresC b)
    (gExt := fun x => (lw x).gAdj) (ec := fun x => (lw x).ecW)
    (Wext := fun x => (lw x).workW) (acc := fun x => (lw x).accW)
    (c := fun x => (lw x).corrCW) (c₀ := fun x => (lw x).corrC0W)
    (f := fun x => leafTableC (hq x) (P x) (cA x))
    gLr gLc gLin1 gAh gAl gKL gWd gLabAdj gHi gLo gProgK gPa gPb gInd gRes
    gGAdj gEc gWork gAcc gCorrC gCorrC0 gQMat

/-- Emit `descValOf (w x) ((lw x).leafSlotCallDesc (P x) (cA x))` for one height-1 leaf slot call. -/
def emitLeafSlotCallDesc {Γ : GenCtx} {q Lr Lc Lin : Γ.X → ℕ}
    (hq : ∀ x, 4095 ≤ q x) (hqSmall : Small Γ q)
    {ColAnc ι : Γ.X → Type} [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} (hw : ∀ x, Function.Injective (w x))
    {W : ∀ x, ColWiresC (ι x) (Round.hcL (q x) 0) (Round.jcL (q x) 0) (wnCardC (q x) 0)
      (WW4C (q x) 0) (Prog.DW (Depth.bexp (q x)) (Round.hcL (q x) 0) (Round.jcL (q x) 0) 0)
      (ColAnc x)}
    {lw : ∀ x, LeafCallWiresC (q x) (hq x) (Lr x) (Lc x) (Lin x) (W x)}
    {P : ∀ x, Bits (Fin (Lr x)) → Bits (Fin (Lc x)) → Bits (Fin (Lin x)) →
      Round.FDesc (polyWalshFamC (q x)) 1}
    {cA : ∀ x, Bool → Fin (Round.hcL (q x) 0) → Bool}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gLr : Gen Γ (fun x => valOfNat (Lr x)))
    (gLc : Gen Γ (fun x => valOfNat (Lc x)))
    (gLin : Gen Γ (fun x => valOfNat (Lin x)))
    (gChAdj : Gen Γ (fun x => valOfNat (w x (W x).chAdj)))
    (gChEn : Gen Γ (fun x => valOfNat (w x (W x).chEn)))
    (gLabAdj : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((lw x).labAdj i))) _root_.id))
    (gHi : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((lw x).hiW i))) _root_.id))
    (gLo : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((lw x).loW i))) _root_.id))
    (gModeMu : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((lw x).modeμ i))) _root_.id))
    (gProgK : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((lw x).progK k))) _root_.id))
    (gAddrL : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (CompileV3.gridExpC (q x)) =>
        valOfNat (w x ((W x).qCh (.inl (.inl i))))) _root_.id))
    (gFlagL : Gen Γ (fun x => valOfNat (w x ((W x).qCh (.inl (.inr ()))))))
    (gDataL : Gen Γ (fun x =>
      valOfFinVec (fun b : Fin (Depth.bexp (q x)) =>
        valOfNat (w x ((W x).qCh (.inr b)))) _root_.id))
    (gTmpL : Gen Γ (fun x => valOfFinVec (fun s => valOfNat (w x ((lw x).tmpL s))) _root_.id))
    (gPa : Gen Γ (fun x => valOfFinVec (fun t => valOfNat (w x ((lw x).paW t))) _root_.id))
    (gPb : Gen Γ (fun x => valOfFinVec (fun t => valOfNat (w x ((lw x).pbW t))) _root_.id))
    (gInd : Gen Γ (fun x =>
      valOfFinVec (fun idx =>
        valOfNat (w x ((lw x).indW (Prop21.bitsEquivFin (CompileV3.alKC (q x)) idx)))) _root_.id))
    (gRes0 : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((lw x).res0 k))) _root_.id))
    (gRes1 : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((lw x).res1 k))) _root_.id))
    (gGAdj : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (w x ((lw x).gAdj (Prop21.eIn (Lr x) (Lin x + 1) idx)))) _root_.id))
    (gEc : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (w x ((lw x).ecW (Prop21.bitsEquivFin (Lc x) idx)))) _root_.id))
    (gWork : Gen Γ (fun x =>
      valOfFinVec (fun idx =>
        valOfNat (w x ((lw x).workW (Prop21.eOut (Lc x)
          (CompileV3.wLeafC (q x) + CompileV3.wLeafC (q x) + 1) idx)))) _root_.id))
    (gAcc : Gen Γ (fun x => valOfNat (w x (lw x).accW)))
    (gCorrC : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((lw x).corrCW k))) _root_.id))
    (gCorrC0 : Gen Γ (fun x => valOfNat (w x (lw x).corrC0W)))
    (gQMat : Gen Γ (fun x =>
      valOfFinVec (fun idx =>
        valOfZMod2Mat (lkQC (leafTableC (hq x) (P x) (cA x))
          (Prop21.bitsEquivFin (Lr x + Lc x + (Lin x + 1)) idx))) _root_.id)) :
    Emits Γ w (fun x => (lw x).leafSlotCallDesc (P x) (cA x)) :=
  let gBexp := depthBexp gQ
  let gM := Gen.gridExpC gQ
  let gKL := roundKL gQ
  let gAh := congr (Gen.ahKC gQ hqSmall) (fun x => by
    rw [ahKVal_eq_ahK (hq x), ahKC_eq_ahK (hq x)])
  let gAl := congr (Gen.alKC gQ hqSmall) (fun x => by
    rw [alKVal_eq_alK (hq x), alKC_eq_alK (hq x)])
  let gWd := congr (Gen.wLeafC gQ hqSmall) (fun x => by
    rw [wLeafVal_eq_wLeaf (hq x), ← wLeafC_eq_wLeaf (hq x)]; rfl)
  let gLin1 := addNat gLin (constNat 1)
  let gBridge := emitLeafModeBridge gChAdj gChEn gModeMu
  let gInterp : Gen Γ (fun x => gateListValOf (w x) (lw x).leafInterpGatesC) :=
    congr
      (emitLeafCircBComp (w := fun x u => w x ((lw x).leafInterpMap u))
        (fun x => (hw x).comp (lw x).leafInterpMap_inj)
        gBexp gM gKL gModeMu gProgK gAddrL gFlagL gDataL gTmpL)
      (fun x => by unfold LeafCallWiresC.leafInterpGatesC; rw [gateListValOf_map]; rfl)
  let gXor0 := emitLeafSlotXor hq false gLr gLc gLin1 gAh gAl gKL gWd gLabAdj gHi gLo gProgK
    gPa gPb gInd gRes0 gGAdj gEc gWork gAcc gCorrC gCorrC0 gQMat
  let gXor1 := emitLeafSlotXor hq true gLr gLc gLin1 gAh gAl gKL gWd gLabAdj gHi gLo gProgK
    gPa gPb gInd gRes1 gGAdj gEc gWork gAcc gCorrC gCorrC0 gQMat
  congr (emitLeafSlotCallAssemble gBridge gInterp gXor0 gXor1)
    (fun x => by unfold LeafCallWiresC.leafSlotCallDesc; rfl)

end LeafAndXorLk

/-! ## Part 2: Time-Slot (`emitTsSwapComp`, `emitTimeSlotDesc`) & Colour-Step (`emitColourStepDesc`) -/

section TimeSlotAndColour

/-- Emit `gateListValOf (w x) (tsSwapElemComp (eW x) (t x) (e_ts x) (ts x) (sig x) (anc x))`. -/
def emitTsSwapComp {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {h nW : Γ.X → ℕ} {W : Γ.X → Type}
    {eW : ∀ x, Fin (nW x) ≃ W x}
    {t : ∀ x, Fin (h x) → Bool} {e_ts : ∀ x, ι x}
    {ts : ∀ x, Fin (h x + 1) → ι x} {sig : ∀ x, W x → ι x}
    {anc : ∀ x, Prop21.TsAnc (h x) (nW x) → ι x}
    (gT : Gen Γ (fun x => valOfBits (t x)))
    (gETs : Gen Γ (fun x => valOfNat (w x (e_ts x))))
    (gTs : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x (ts x k))) _root_.id))
    (gSig : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (sig x (eW x i)))) _root_.id))
    (gSigOut : Gen Γ (fun x => valOfNat (w x (anc x (.inl (.inl 0))))))
    (gSigA0 : Gen Γ (fun x => valOfNat (w x (anc x (.inl (.inr (.inl 0)))))))
    (gSigA1 : Gen Γ (fun x => valOfNat (w x (anc x (.inl (.inr (.inl 1)))))))
    (gSigLad : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (nW x + 1) =>
        valOfNat (w x (anc x (.inl (.inr (.inr k)))))) _root_.id))
    (gTailOut : Gen Γ (fun x => valOfNat (w x (anc x (.inr (.inl (.inl 0)))))))
    (gTailA0 : Gen Γ (fun x => valOfNat (w x (anc x (.inr (.inl (.inr (.inl 0))))))))
    (gTailA1 : Gen Γ (fun x => valOfNat (w x (anc x (.inr (.inl (.inr (.inl 1))))))))
    (gTailLad : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (h x + 1) =>
        valOfNat (w x (anc x (.inr (.inl (.inr (.inr k))))))) _root_.id))
    (gTsTmp : Gen Γ (fun x => valOfNat (w x (anc x Prop21.tsTmpAnc)))) :
    Gen Γ (fun x =>
      gateListValOf (w x) (tsSwapElemComp (eW x) (t x) (e_ts x) (ts x) (sig x) (anc x))) :=
  have hH : Small Γ h := Small.mono (Small.length_of_arr gT.small) (fun x => by simp)
  let gH : Gen Γ (fun x => valOfNat (h x)) := congr (lenArr gT) (fun x => by simp)
  let gTsArr : Gen Γ (fun x => Val.arr (List.ofFn fun k => valOfNat (w x (ts x k)))) :=
    congr gTs (fun x => valOfFinVec_id_eq _)
  let gTsTail : Gen Γ (fun x =>
      valOfList (fun p : Fin (h x) => valOfNat (w x (ts x p.succ))) (List.finRange (h x))) :=
    congr (sliceArr gTsArr (constNat 1) gH hH (fun x => by simp; omega))
      (fun x => by
        unfold valOfList
        rw [← List.ofFn_eq_map]
        congr 1; apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_ofFn, Fin.succ]
          apply congrArg valOfNat; apply congrArg (w x); apply congrArg (ts x)
          ext; dsimp; omega)
  let gSigList : Gen Γ (fun x =>
      valOfList (fun p : Fin (nW x) => valOfNat (w x (sig x (eW x p)))) (List.finRange (nW x))) :=
    congr gSig (fun x => by
      rw [valOfFinVec_id_eq]; unfold valOfList; rw [← List.ofFn_eq_map])
  let gZtSig : Gen Γ (fun x => gateListValOf (w x) (ztSigComp (eW x) (sig x) (anc x))) :=
    congr
      (emitNodeZt (P := fun x => Fin (nW x)) (ts := fun x => List.finRange (nW x))
        (w := fun x u => w x (ztSigMapComp (eW x) (sig x) (anc x) u))
        gSigList gSigOut gSigA0 gSigA1
        (congr gSigLad (fun x => by
          have hlen := Prop21.length_rest_finRange (nW x)
          rw [valOfFinVec_id_eq, valOfFinVec_id_eq]
          congr 1; apply List.ext_getElem
          · simp [hlen]
          · intro i hi1 hi2
            simp only [List.getElem_ofFn, ztSigMapComp, finCongr_apply]
            rfl)))
      (fun x => by unfold ztSigComp; rw [gateListValOf_map]; rfl)
  let gZtTail : Gen Γ (fun x => gateListValOf (w x) (ztTailComp (ts x) (anc x))) :=
    congr
      (emitNodeZt (P := fun x => Fin (h x)) (ts := fun x => List.finRange (h x))
        (w := fun x u => w x (ztTailMapComp (ts x) (anc x) u))
        gTsTail gTailOut gTailA0 gTailA1
        (congr gTailLad (fun x => by
          have hlen := Prop21.length_rest_finRange (h x)
          rw [valOfFinVec_id_eq, valOfFinVec_id_eq]
          congr 1; apply List.ext_getElem
          · simp [hlen]
          · intro i hi1 hi2
            simp only [List.getElem_ofFn, ztTailMapComp, finCongr_apply]
            rfl)))
      (fun x => by unfold ztTailComp; rw [gateListValOf_map]; rfl)
  let gFan := emitFanout gT gTs
  let gComp : Gen Γ (fun x => gateListValOf (w x) (tsSwapComputeComp (eW x) (ts x) (sig x) (anc x))) :=
    congr (appendArrB (appendArrB gZtSig (arr1 (gateX gSigOut))) gZtTail)
      (fun x => by
        unfold tsSwapComputeComp Prop21.tsNzAnc
        simp only [gateListValOf, valOfList, List.map_append, List.append_assoc,
          List.map_cons, List.map_nil])
  let gTs0 : Gen Γ (fun x => valOfNat (w x (ts x 0))) :=
    getFinVec gTs (constNat 0) (fun x => Nat.zero_lt_succ _)
  let gMid : Gen Γ (fun x => gateListValOf (w x) (tsSwapMidComp (e_ts x) (ts x) (anc x))) :=
    congr (arr3 (gateTof gETs gSigOut gTsTmp) (gateTof gTsTmp gTailOut gTs0)
      (gateTof gETs gSigOut gTsTmp))
      (fun _ => rfl)
  let gPack : Gen Γ (fun x => Val.arr
      [gateListValOf (w x) (Prop21.fanout (t x) (ts x)),
       gateListValOf (w x) (tsSwapComputeComp (eW x) (ts x) (sig x) (anc x)),
       gateListValOf (w x) (tsSwapMidComp (e_ts x) (ts x) (anc x))]) :=
    arr3 gFan gComp gMid
  bind gPack <|
    let vPack := bindVal (hf₁ := gPack.small)
    let vFan : Gen (bindCtx Γ gPack.small) (fun x => gateListValOf (w x) (Prop21.fanout (t x) (ts x))) :=
      congr (getArrD vPack (constNat 0)) (fun _ => rfl)
    let vComp : Gen (bindCtx Γ gPack.small) (fun x => gateListValOf (w x) (tsSwapComputeComp (eW x) (ts x) (sig x) (anc x))) :=
      congr (getArrD vPack (constNat 1)) (fun _ => rfl)
    let vMid : Gen (bindCtx Γ gPack.small) (fun x => gateListValOf (w x) (tsSwapMidComp (e_ts x) (ts x) (anc x))) :=
      congr (getArrD vPack (constNat 2)) (fun _ => rfl)
    congr
      (appendArrB
        (appendArrB
          (appendArrB (appendArrB vFan vComp) vMid)
          (congr (reverseArr vComp) (fun x => arr_reverse_gateListValOf (w x) _)))
        (congr (reverseArr vFan) (fun x => arr_reverse_gateListValOf (w x) _)))
      (fun x => by unfold tsSwapElemComp; simp only [gateListValOf, valOfList, List.map_append, List.append_assoc])

/-- Emit `descValOf (w x) (timeSlotDesc (eW x) (adj x) (en x) (eAnc x) (cA x) (ts x) (sig x) (anc x) (dMid x))`. -/
def emitTimeSlotDesc {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {h nW : Γ.X → ℕ} {W : Γ.X → Type}
    {eW : ∀ x, Fin (nW x) ≃ W x}
    {adj en eAnc : ∀ x, ι x} {cA : ∀ x, Bool → Fin (h x) → Bool}
    {ts : ∀ x, Fin (h x + 1) → ι x} {sig : ∀ x, W x → ι x}
    {anc : ∀ x, Prop21.TsAnc (h x) (nW x) → ι x}
    {dMid : ∀ x, CircuitDesc (ι x)}
    (gAdj : Gen Γ (fun x => valOfNat (w x (adj x))))
    (gEn : Gen Γ (fun x => valOfNat (w x (en x))))
    (gEAnc : Gen Γ (fun x => valOfNat (w x (eAnc x))))
    (gCA0 : Gen Γ (fun x => valOfBits (cA x false)))
    (gCA1 : Gen Γ (fun x => valOfBits (cA x true)))
    (gTs : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x (ts x k))) _root_.id))
    (gSig : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (sig x (eW x i)))) _root_.id))
    (gSigOut : Gen Γ (fun x => valOfNat (w x (anc x (.inl (.inl 0))))))
    (gSigA0 : Gen Γ (fun x => valOfNat (w x (anc x (.inl (.inr (.inl 0)))))))
    (gSigA1 : Gen Γ (fun x => valOfNat (w x (anc x (.inl (.inr (.inl 1)))))))
    (gSigLad : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (nW x + 1) =>
        valOfNat (w x (anc x (.inl (.inr (.inr k)))))) _root_.id))
    (gTailOut : Gen Γ (fun x => valOfNat (w x (anc x (.inr (.inl (.inl 0)))))))
    (gTailA0 : Gen Γ (fun x => valOfNat (w x (anc x (.inr (.inl (.inr (.inl 0))))))))
    (gTailA1 : Gen Γ (fun x => valOfNat (w x (anc x (.inr (.inl (.inr (.inl 1))))))))
    (gTailLad : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (h x + 1) =>
        valOfNat (w x (anc x (.inr (.inl (.inr (.inr k))))))) _root_.id))
    (gTsTmp : Gen Γ (fun x => valOfNat (w x (anc x Prop21.tsTmpAnc))))
    (gMid : Emits Γ w dMid) :
    Emits Γ w (fun x =>
      timeSlotDesc (eW x) (adj x) (en x) (eAnc x) (cA x) (ts x) (sig x) (anc x) (dMid x)) :=
  let gSwapAdj := emitTsSwapComp (t := fun x => cA x true)
    gCA1 gEAnc gTs gSig gSigOut gSigA0 gSigA1 gSigLad gTailOut gTailA0 gTailA1 gTailLad gTsTmp
  let gSwapFwd := emitTsSwapComp (t := fun x => cA x false)
    gCA0 gEAnc gTs gSig gSigOut gSigA0 gSigA1 gSigLad gTailOut gTailA0 gTailA1 gTailLad gTsTmp
  let gTof := arr1 (gateTof gEn gAdj gEAnc)
  let gPre : Gen Γ (fun x =>
      gateListValOf (w x) (preTsGatesComp (eW x) (adj x) (en x) (eAnc x) (cA x true) (ts x) (sig x) (anc x))) :=
    congr (appendArrB (appendArrB gTof gSwapAdj) gTof)
      (fun x => by
        unfold preTsGatesComp
        simp only [gateListValOf, valOfList, List.map_append, List.append_assoc,
          List.map_cons, List.map_nil])
  let gPost : Gen Γ (fun x =>
      gateListValOf (w x) (postTsGatesComp (eW x) (adj x) (en x) (eAnc x) (cA x false) (ts x) (sig x) (anc x))) :=
    congr
      (appendArrB
        (appendArrB (arr2 (gateCnot gEn gEAnc) (gateTof gEn gAdj gEAnc)) gSwapFwd)
        (arr2 (gateTof gEn gAdj gEAnc) (gateCnot gEn gEAnc)))
      (fun x => by
        unfold postTsGatesComp
        simp only [gateListValOf, valOfList, List.map_append, List.append_assoc,
          List.map_cons, List.map_nil])
  Emits.seq (Emits.seq (Emits.gates gPre) gMid) (Emits.gates gPost)

/-- Emit `gateListValOf (w x) (colPrepWC (W x) (cA x))`. -/
def emitColPrepWC {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {h j nW : Γ.X → ℕ} {CW CD : Γ.X → Type}
    {W : ∀ x, ColWiresC (ι x) (h x) (j x) (nW x) (CW x) (CD x) (Prop21.ColAnc (h x))}
    {cA : ∀ x, Bool → Fin (h x) → Bool}
    (gCA0 : Gen Γ (fun x => valOfBits (cA x false)))
    (gCA1 : Gen Γ (fun x => valOfBits (cA x true)))
    (gAdj : Gen Γ (fun x => valOfNat (w x (W x).adj)))
    (gG : Gen Γ (fun x => valOfNat (w x ((W x).qX Prog.gW))))
    (gPG : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).qX (Prog.pG i)))) _root_.id))
    (gRG : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).qX (Prog.rG i)))) _root_.id))
    (gPI : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((W x).qX (Prog.pW (.inr k))))) _root_.id))
    (gRI : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((W x).qX (Prog.rI k)))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (colPrepWC (W x) (cA x))) :=
  emitPrepLG gCA0 gCA1 gAdj gG gPG gRG gPI gRI

/-- Emit `gateListValOf (w x) (colTestWC (W x) (cA x))`. -/
def emitColTestWC {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} (hw : ∀ x, Function.Injective (w x))
    {h j nW : Γ.X → ℕ} {CW CD : Γ.X → Type}
    {W : ∀ x, ColWiresC (ι x) (h x) (j x) (nW x) (CW x) (CD x) (Prop21.ColAnc (h x))}
    {cA : ∀ x, Bool → Fin (h x) → Bool}
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (gCA0 : Gen Γ (fun x => valOfBits (cA x false)))
    (gCA1 : Gen Γ (fun x => valOfBits (cA x true)))
    (gAdj : Gen Γ (fun x => valOfNat (w x (W x).adj)))
    (gBrOut0 : Gen Γ (fun x => valOfNat (w x ((W x).brOut 0))))
    (gPG : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).p (.inl i)))) _root_.id))
    (gRG : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).r (.inl i)))) _root_.id))
    (gColOut : Gen Γ (fun x => valOfNat (w x (W x).colOut)))
    (gAnc0 : Gen Γ (fun x => valOfNat (w x ((W x).colAnc (.inl 0)))))
    (gAnc1 : Gen Γ (fun x => valOfNat (w x ((W x).colAnc (.inl 1)))))
    (gAncWork : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (3 * h x + 2) => valOfNat (w x ((W x).colAnc (.inr k)))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (colTestWC (W x) (cA x))) :=
  congr (emitColQG hw gH gCA0 gCA1 gAdj gBrOut0 gPG gRG gColOut gAnc0 gAnc1 gAncWork)
    (fun x => by
      unfold colTestWC
      rw [colQGC_eq_colQG, colQGComp_eq]
      rfl)

/-- Emit `gateListValOf (w x) (colChMdWC (W x))`. -/
def emitColChMdWC {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {h j nW : Γ.X → ℕ} {CW CD : Γ.X → Type}
    {W : ∀ x, ColWiresC (ι x) (h x) (j x) (nW x) (CW x) (CD x) (Prop21.ColAnc (h x))}
    (gColOut : Gen Γ (fun x => valOfNat (w x (W x).colOut)))
    (gG : Gen Γ (fun x => valOfNat (w x (W x).g)))
    (gChAdj : Gen Γ (fun x => valOfNat (w x (W x).chAdj)))
    (gChEn : Gen Γ (fun x => valOfNat (w x (W x).chEn))) :
    Gen Γ (fun x => gateListValOf (w x) (colChMdWC (W x))) :=
  emitChMd gColOut gG gChAdj gChEn

private lemma ploadCOf_eq_map {ι I K' : Type} {ng : ℕ}
    (inp : I → ι) (outw : K' ⊕ Fin ng → ι) (B : BProg I ng K') (outs : List K') :
    ploadCOf inp outw B outs =
      (B.compileOf outs).map (Gate.map (Sum.elim inp outw ∘ Node.φB _root_.id)) := by
  unfold ploadCOf bloadIOf
  rw [List.map_map]
  refine List.map_congr_left fun g _ => ?_
  cases g <;> rfl

/-- Helper: bundle the shared precomputed gate lists for one colour step. -/
private def emitColStepPack {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} (hw : ∀ x, Function.Injective (w x))
    {h j nW : Γ.X → ℕ} {CW CD ColAnc : Γ.X → Type}
    {W : ∀ x, ColWiresC (ι x) (h x) (j x) (nW x) (CW x) (CD x) (ColAnc x)}
    {eW : ∀ x, Fin (nW x) ≃ Prog.WN (h x) (j x) (CW x)}
    {prep colQ chMd : ∀ x, List (Gate (ι x))}
    (gNW : Gen Γ (fun x => valOfNat (nW x)))
    (gSel : Gen Γ (fun x => valOfFinVec (fun s => valOfNat (w x ((W x).sel s))) _root_.id))
    (gMd : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).md i))) _root_.id))
    (gCoin : Gen Γ (fun x => valOfFinVec (fun c => valOfNat (w x ((W x).coin c))) _root_.id))
    (gFlag : Gen Γ (fun x => valOfNat (w x (W x).flag)))
    (gG : Gen Γ (fun x => valOfNat (w x (W x).g)))
    (gSig : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (nW x) => valOfNat (w x ((W x).nod (.inl (eW x i))))) _root_.id))
    (gBrOut : Gen Γ (fun x => valOfFinVec (fun o => valOfNat (w x ((W x).brOut o))) _root_.id))
    (gBrAnc : Gen Γ (fun x => valOfFinVec (fun a => valOfNat (w x ((W x).brAnc a))) _root_.id))
    (gColOut : Gen Γ (fun x => valOfNat (w x (W x).colOut)))
    (gReflOut : Gen Γ (fun x => valOfNat (w x (W x).reflOut)))
    (gReflAnc : Gen Γ (fun x => valOfFinVec (fun a => valOfNat (w x ((W x).reflAnc a))) _root_.id))
    (gPrep : Gen Γ (fun x => gateListValOf (w x) (prep x)))
    (gColQ : Gen Γ (fun x => gateListValOf (w x) (colQ x)))
    (gChMd : Gen Γ (fun x => gateListValOf (w x) (chMd x))) :
    Gen Γ (fun x => Val.arr
      [gateListValOf (w x) (L1Comp (W x) false),
       gateListValOf (w x) (L1Comp (W x) true),
       gateListValOf (w x) (reflLComp (W x) (eW x)),
       gateListValOf (w x) (prep x),
       gateListValOf (w x) (colQ x),
       gateListValOf (w x) (chMd x),
       gateListValOf (w x) (coinHComp (W x)),
       gateListValOf (w x) (czAComp (W x)),
       gateListValOf (w x) (flipGComp (W x)),
       gateListValOf (w x) (tailGComp (W x)),
       gateListValOf (w x) (signLComp (W x))]) :=
  let gCoin0 := getFinVec gCoin (constNat 0) (fun _ => by decide)
  let gCoin1 := getFinVec gCoin (constNat 1) (fun _ => by decide)
  let gEn := getFinVec gMd (constNat 1) (fun _ => by decide)
  let gBrOut1 := getFinVec gBrOut (constNat 1) (fun _ => by decide)
  let gBrOut2 := getFinVec gBrOut (constNat 2) (fun _ => by decide)
  let gBrOut3 := getFinVec gBrOut (constNat 3) (fun _ => by decide)
  let gBrOut4 := getFinVec gBrOut (constNat 4) (fun _ => by decide)
  let gBrOut5 := getFinVec gBrOut (constNat 5) (fun _ => by decide)
  let gCoinH : Gen Γ (fun x => gateListValOf (w x) (coinHComp (W x))) :=
    congr (arr2 (gateH gCoin0) (gateH gCoin1)) (fun _ => rfl)
  let gInpB : Gen Γ (fun x => valOfFinVec (fun i : Fin 8 => valOfNat (w x (inpBComp (W x) i))) _root_.id) :=
    congr (appendArrB (congr gMd (fun x => valOfFinVec_id_eq _))
      (appendArrB (congr gCoin (fun x => valOfFinVec_id_eq _))
        (congr gSel (fun x => valOfFinVec_id_eq _))))
      (fun x => by rw [valOfFinVec_id_eq]; rfl)
  let emitL1 (df : Bool) : Gen Γ (fun x => gateListValOf (w x) (L1Comp (W x) df)) :=
    congr
      (legalList (w := w) hw
        (congr
          (emitBrQ (df := fun _ => df)
            (w := fun x u => w x ((Sum.elim (inpBComp (W x)) (l1WComp (W x) df) ∘ Node.φB _root_.id) u))
            (constBool df)
            gInpB
            (congr gBrAnc (fun x => by rw [valOfFinVec_id_eq, valOfFinVec_id_eq]; rfl))
            gBrOut)
          (fun x => by unfold L1RawComp; rw [ploadCOf_eq_map, gateListValOf_map]; rfl)))
      (fun _ => rfl)
  let gInpR : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (1 + nW x) => valOfNat (w x (inpRComp (W x) (eW x) i))) _root_.id) :=
    congr (appendArrB (arr1 gEn) (congr gSig (fun x => valOfFinVec_id_eq _))) (fun x => by
      rw [valOfFinVec_id_eq]
      congr 1; apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        by_cases h0 : i = 0
        · subst h0
          have hfin0 : (Colour.eIA (nW x)).symm (0 : Fin (1 + nW x)) = Sum.inl 0 := by
            apply (Colour.eIA (nW x)).injective
            rw [Equiv.apply_symm_apply]; rfl
          simp [inpRComp, hfin0, ColWiresC.en]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          simp only [List.length_singleton]
          have hfin : (Colour.eIA (nW x)).symm ⟨i, by simp at hi2; omega⟩ =
              Sum.inr ⟨i - 1, by simp at hi2; omega⟩ := by
            apply (Colour.eIA (nW x)).injective
            rw [Equiv.apply_symm_apply]
            ext; simp [Colour.eIA]; omega
          simp [inpRComp, hfin])
  let gL3 : Gen Γ (fun x => gateListValOf (w x) (L3Comp (W x) (eW x))) :=
    congr
      (legalList (w := w) hw
        (congr
          (emitAndQ (n := nW)
            (w := fun x u => w x ((Sum.elim (inpRComp (W x) (eW x)) (l3WComp (W x)) ∘ Node.φB _root_.id) u))
            gNW gInpR
            (congr gReflAnc (fun x => by
              rw [valOfFinVec_id_eq, valOfFinVec_id_eq]
              congr 1; apply List.ext_getElem
              · simp [Colour.length_andGates]
              · intro i hi1 hi2
                simp only [List.getElem_ofFn, l3WComp, Node.φB, ColWiresC.reflReg, finCongr_apply]
                rfl))
            gReflOut)
          (fun x => by unfold L3RawComp; rw [ploadCOf_eq_map, gateListValOf_map]; rfl)))
      (fun _ => rfl)
  let gReflL : Gen Γ (fun x => gateListValOf (w x) (reflLComp (W x) (eW x))) :=
    bind gL3 <|
      let vL3 := bindVal (hf₁ := gL3.small)
      congr
        (appendArrB (appendArrB vL3 (arr1 (gateZ (liftBind gReflOut))))
          (congr (reverseArr vL3) (fun x => arr_reverse_gateListValOf (w x) _)))
        (fun x => by
          unfold reflLComp
          simp only [gateListValOf, valOfList, List.map_append, List.append_assoc,
            List.map_cons, List.map_nil])
  let gCzARaw : Gen Γ (fun x => gateListValOf (w x) [Gate.cz ((W x).brOut 1) (W x).g]) :=
    congr (arr1 (gateCz gBrOut1 gG)) (fun _ => rfl)
  let gCzA : Gen Γ (fun x => gateListValOf (w x) (czAComp (W x))) :=
    congr (legalList (w := w) hw gCzARaw) (fun _ => rfl)
  let gFlipG : Gen Γ (fun x => gateListValOf (w x) (flipGComp (W x))) :=
    congr (arr1 (gateCnot gColOut gG)) (fun _ => rfl)
  let gTailGRaw : Gen Γ (fun x => gateListValOf (w x)
      [Gate.cz ((W x).brOut 2) (W x).g, Gate.cnot ((W x).brOut 3) (W x).flag,
       Gate.s ((W x).brOut 4), Gate.z ((W x).brOut 5)]) :=
    congr (arr4 (gateCz gBrOut2 gG) (gateCnot gBrOut3 gFlag) (gateS gBrOut4) (gateZ gBrOut5))
      (fun _ => rfl)
  let gTailG : Gen Γ (fun x => gateListValOf (w x) (tailGComp (W x))) :=
    congr (legalList (w := w) hw gTailGRaw) (fun _ => rfl)
  let gSignL : Gen Γ (fun x => gateListValOf (w x) (signLComp (W x))) :=
    congr (arr1 (gateZ gEn)) (fun _ => rfl)
  congr (pushArr (pushArr (pushArr (pushArr (pushArr (pushArr
    (arr5 (emitL1 false) (emitL1 true) gReflL gPrep gColQ) gChMd) gCoinH) gCzA) gFlipG) gTailG) gSignL)
    (fun _ => rfl)

/-- Helper: assemble `colourStepDesc` from the 11-tuple produced by `emitColStepPack`. -/
private def emitColStepFromPack {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {h j nW : Γ.X → ℕ} {CW CD ColAnc : Γ.X → Type}
    {W : ∀ x, ColWiresC (ι x) (h x) (j x) (nW x) (CW x) (CD x) (ColAnc x)}
    {eW : ∀ x, Fin (nW x) ≃ Prog.WN (h x) (j x) (CW x)}
    {prep colQ chMd : ∀ x, List (Gate (ι x))}
    {dCall : ∀ x, Fin 3 → CircuitDesc (ι x)}
    (vPack : Gen Γ (fun x => Val.arr
      [gateListValOf (w x) (L1Comp (W x) false),
       gateListValOf (w x) (L1Comp (W x) true),
       gateListValOf (w x) (reflLComp (W x) (eW x)),
       gateListValOf (w x) (prep x),
       gateListValOf (w x) (colQ x),
       gateListValOf (w x) (chMd x),
       gateListValOf (w x) (coinHComp (W x)),
       gateListValOf (w x) (czAComp (W x)),
       gateListValOf (w x) (flipGComp (W x)),
       gateListValOf (w x) (tailGComp (W x)),
       gateListValOf (w x) (signLComp (W x))]))
    (gCall0 : Emits Γ w (fun x => dCall x 0))
    (gCall1 : Emits Γ w (fun x => dCall x 1))
    (gCall2 : Emits Γ w (fun x => dCall x 2)) :
    Emits Γ w (fun x => colourStepDesc (W x) (eW x) (prep x) (colQ x) (chMd x) (dCall x)) :=
  let vL1F : Gen Γ (fun x => gateListValOf (w x) (L1Comp (W x) false)) :=
    congr (getArrD vPack (constNat 0)) (fun _ => rfl)
  let vL1T : Gen Γ (fun x => gateListValOf (w x) (L1Comp (W x) true)) :=
    congr (getArrD vPack (constNat 1)) (fun _ => rfl)
  let vRefl : Gen Γ (fun x => gateListValOf (w x) (reflLComp (W x) (eW x))) :=
    congr (getArrD vPack (constNat 2)) (fun _ => rfl)
  let vPrep : Gen Γ (fun x => gateListValOf (w x) (prep x)) :=
    congr (getArrD vPack (constNat 3)) (fun _ => rfl)
  let vColQ : Gen Γ (fun x => gateListValOf (w x) (colQ x)) :=
    congr (getArrD vPack (constNat 4)) (fun _ => rfl)
  let vChMd : Gen Γ (fun x => gateListValOf (w x) (chMd x)) :=
    congr (getArrD vPack (constNat 5)) (fun _ => rfl)
  let vCoinH : Gen Γ (fun x => gateListValOf (w x) (coinHComp (W x))) :=
    congr (getArrD vPack (constNat 6)) (fun _ => rfl)
  let vCzA : Gen Γ (fun x => gateListValOf (w x) (czAComp (W x))) :=
    congr (getArrD vPack (constNat 7)) (fun _ => rfl)
  let vFlipG : Gen Γ (fun x => gateListValOf (w x) (flipGComp (W x))) :=
    congr (getArrD vPack (constNat 8)) (fun _ => rfl)
  let vTailG : Gen Γ (fun x => gateListValOf (w x) (tailGComp (W x))) :=
    congr (getArrD vPack (constNat 9)) (fun _ => rfl)
  let vSignL : Gen Γ (fun x => gateListValOf (w x) (signLComp (W x))) :=
    congr (getArrD vPack (constNat 10)) (fun _ => rfl)
  let vPrepRev := congr (reverseArr vPrep) (fun x => arr_reverse_gateListValOf (w x) _)
  let vColQRev := congr (reverseArr vColQ) (fun x => arr_reverse_gateListValOf (w x) _)
  let vChMdRev := congr (reverseArr vChMd) (fun x => arr_reverse_gateListValOf (w x) _)
  let vColCh := appendArrB vColQ vChMd
  let vPostMidCore := appendArrB (appendArrB vChMdRev vFlipG) vColQRev
  let mkExecPre (df : Bool) (vL1 : Gen Γ (fun x => gateListValOf (w x) (L1Comp (W x) df))) :
      Gen Γ (fun x => gateListValOf (w x) (execPreComp (W x) (prep x) (colQ x) (chMd x) df)) :=
    congr (appendArrB (appendArrB vCoinH vPrep) (appendArrB (appendArrB vL1 vCzA) vColCh))
      (fun x => by unfold execPreComp preMidComp; simp only [gateListValOf, valOfList, List.map_append, List.append_assoc])
  let mkExecPost (df : Bool) (vL1 : Gen Γ (fun x => gateListValOf (w x) (L1Comp (W x) df))) :
      Gen Γ (fun x => gateListValOf (w x) (execPostComp (W x) (prep x) (colQ x) (chMd x) df)) :=
    congr
      (appendArrB
        (appendArrB
          (appendArrB (appendArrB vPostMidCore vTailG)
            (congr (reverseArr vL1) (fun x => arr_reverse_gateListValOf (w x) _)))
          vPrepRev)
        vCoinH)
      (fun x => by unfold execPostComp postMidComp; simp only [gateListValOf, valOfList, List.map_append, List.append_assoc])
  let gPre0 : Gen Γ (fun x => gateListValOf (w x) (preCComp (W x) (eW x) (prep x) (colQ x) (chMd x) 0)) :=
    mkExecPre false vL1F
  let gPre1 : Gen Γ (fun x => gateListValOf (w x) (preCComp (W x) (eW x) (prep x) (colQ x) (chMd x) 1)) :=
    congr (appendArrB vRefl (mkExecPre true vL1T))
      (fun x => by unfold preCComp; simp only [gateListValOf, valOfList, List.map_append])
  let gPre2 : Gen Γ (fun x => gateListValOf (w x) (preCComp (W x) (eW x) (prep x) (colQ x) (chMd x) 2)) :=
    congr (appendArrB vRefl (mkExecPre false vL1F))
      (fun x => by unfold preCComp; simp only [gateListValOf, valOfList, List.map_append])
  let gPost0 : Gen Γ (fun x => gateListValOf (w x) (postCComp (W x) (prep x) (colQ x) (chMd x) 0)) :=
    mkExecPost false vL1F
  let gPost1 : Gen Γ (fun x => gateListValOf (w x) (postCComp (W x) (prep x) (colQ x) (chMd x) 1)) :=
    mkExecPost true vL1T
  let gPost2 : Gen Γ (fun x => gateListValOf (w x) (postCComp (W x) (prep x) (colQ x) (chMd x) 2)) :=
    congr (appendArrB (mkExecPost false vL1F) vSignL)
      (fun x => by unfold postCComp; simp only [gateListValOf, valOfList, List.map_append])
  let gStep0 : Emits Γ w (fun x => callStepDesc (W x) (eW x) (prep x) (colQ x) (chMd x) (dCall x) 0) :=
    Emits.seq (Emits.seq (Emits.gates gPre0) gCall0) (Emits.gates gPost0)
  let gStep1 : Emits Γ w (fun x => callStepDesc (W x) (eW x) (prep x) (colQ x) (chMd x) (dCall x) 1) :=
    Emits.seq (Emits.seq (Emits.gates gPre1) gCall1) (Emits.gates gPost1)
  let gStep2 : Emits Γ w (fun x => callStepDesc (W x) (eW x) (prep x) (colQ x) (chMd x) (dCall x) 2) :=
    Emits.seq (Emits.seq (Emits.gates gPre2) gCall2) (Emits.gates gPost2)
  Emits.seq (Emits.seq gStep0 gStep1) gStep2

/-- Emit `descValOf (w x) (colourStepDesc (W x) (eW x) (prep x) (colQ x) (chMd x) (dCall x))`. -/
def emitColourStepDesc {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} (hw : ∀ x, Function.Injective (w x))
    {h j nW : Γ.X → ℕ} {CW CD ColAnc : Γ.X → Type}
    {W : ∀ x, ColWiresC (ι x) (h x) (j x) (nW x) (CW x) (CD x) (ColAnc x)}
    {eW : ∀ x, Fin (nW x) ≃ Prog.WN (h x) (j x) (CW x)}
    {prep colQ chMd : ∀ x, List (Gate (ι x))}
    {dCall : ∀ x, Fin 3 → CircuitDesc (ι x)}
    (gNW : Gen Γ (fun x => valOfNat (nW x)))
    (gSel : Gen Γ (fun x => valOfFinVec (fun s => valOfNat (w x ((W x).sel s))) _root_.id))
    (gMd : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).md i))) _root_.id))
    (gCoin : Gen Γ (fun x => valOfFinVec (fun c => valOfNat (w x ((W x).coin c))) _root_.id))
    (gFlag : Gen Γ (fun x => valOfNat (w x (W x).flag)))
    (gG : Gen Γ (fun x => valOfNat (w x (W x).g)))
    (gSig : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (nW x) => valOfNat (w x ((W x).nod (.inl (eW x i))))) _root_.id))
    (gBrOut : Gen Γ (fun x => valOfFinVec (fun o => valOfNat (w x ((W x).brOut o))) _root_.id))
    (gBrAnc : Gen Γ (fun x => valOfFinVec (fun a => valOfNat (w x ((W x).brAnc a))) _root_.id))
    (gColOut : Gen Γ (fun x => valOfNat (w x (W x).colOut)))
    (gReflOut : Gen Γ (fun x => valOfNat (w x (W x).reflOut)))
    (gReflAnc : Gen Γ (fun x => valOfFinVec (fun a => valOfNat (w x ((W x).reflAnc a))) _root_.id))
    (gPrep : Gen Γ (fun x => gateListValOf (w x) (prep x)))
    (gColQ : Gen Γ (fun x => gateListValOf (w x) (colQ x)))
    (gChMd : Gen Γ (fun x => gateListValOf (w x) (chMd x)))
    (gCall0 : Emits Γ w (fun x => dCall x 0))
    (gCall1 : Emits Γ w (fun x => dCall x 1))
    (gCall2 : Emits Γ w (fun x => dCall x 2)) :
    Emits Γ w (fun x => colourStepDesc (W x) (eW x) (prep x) (colQ x) (chMd x) (dCall x)) :=
  let gPack := emitColStepPack hw gNW gSel gMd gCoin gFlag gG gSig gBrOut gBrAnc gColOut
    gReflOut gReflAnc gPrep gColQ gChMd
  bind gPack (emitColStepFromPack (Γ := bindCtx Γ gPack.small) (bindVal (hf₁ := gPack.small))
    (liftBind gCall0) (liftBind gCall1) (liftBind gCall2))

end TimeSlotAndColour

/-! ## Part 3: Beneš Network, Level Bank Info, Packed Supply, and Packed Child Call -/

section BankAndPackedSupply

/-! ### Part 3.1: Flattening `BankDet.valOfSwI` into `eSwI` order -/

/-- Recursive flat bit list of a Beneš switch setting matching `eSwI` order. -/
private def swFlatList : (k : ℕ) → (Bank.SwI k → Bool) → List Val
  | 0, _ => []
  | k + 1, sw =>
      (List.ofFn fun i : Fin (2 ^ k) => valOfBool (sw (Bank.SwI.inp ((Bank.posIdx k).symm i)))) ++
      swFlatList k (fun s => sw (Bank.SwI.top s)) ++
      swFlatList k (fun s => sw (Bank.SwI.bot s)) ++
      (List.ofFn fun i : Fin (2 ^ k) => valOfBool (sw (Bank.SwI.out ((Bank.posIdx k).symm i))))

private lemma length_swFlatList : ∀ (k : ℕ) (sw : Bank.SwI k → Bool),
    (swFlatList k sw).length = k * 2 ^ k
  | 0, _ => rfl
  | k + 1, sw => by
      simp only [swFlatList, List.length_append, List.length_ofFn, length_swFlatList k]
      ring

private lemma swFlatList_eq_valOfBits : ∀ (k : ℕ) (sw : Bank.SwI k → Bool),
    Val.arr (swFlatList k sw) =
      valOfBits (fun idx : Fin (k * 2 ^ k) => sw ((eSwI k).symm idx))
  | 0, _ => by simp [swFlatList, valOfBits, valOfFinVec, valOfList]
  | k + 1, sw => by
      simp only [valOfBits, valOfFinVec, valOfList, List.map_ofFn, Function.comp_def]
      congr 1
      apply List.ext_getElem
      · rw [length_swFlatList, List.length_ofFn]
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        have hi_lt : i < (k + 1) * 2 ^ (k + 1) := by simpa using hi2
        have hihT := congrArg (fun v => match v with | Val.arr l => l | _ => [])
          (swFlatList_eq_valOfBits k (fun s => sw (Bank.SwI.top s)))
        have hihB := congrArg (fun v => match v with | Val.arr l => l | _ => [])
          (swFlatList_eq_valOfBits k (fun s => sw (Bank.SwI.bot s)))
        simp only [valOfBits, valOfFinVec, valOfList, List.map_ofFn, Function.comp_def] at hihT hihB
        have hlen0 : (List.ofFn fun j : Fin (2 ^ k) =>
            valOfBool (sw (Bank.SwI.inp ((Bank.posIdx k).symm j)))).length = 2 ^ k := by simp
        have hlen1 := length_swFlatList k (fun s => sw (Bank.SwI.top s))
        have hlen2 := length_swFlatList k (fun s => sw (Bank.SwI.bot s))
        by_cases h1 : i < 2 ^ k
        · unfold swFlatList
          rw [List.getElem_append_left (by simp [hlen1, hlen2]; omega),
            List.getElem_append_left (by simp [hlen1]; omega),
            List.getElem_append_left (by simp [h1]), List.getElem_ofFn]
          have heq : (eSwI (k + 1)).symm ⟨i, hi_lt⟩ = Bank.SwI.inp ((Bank.posIdx k).symm ⟨i, h1⟩) := by
            apply (eSwI (k + 1)).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
            rw [eSwI_inp_val, Equiv.apply_symm_apply]
          rw [heq]
        · by_cases h2 : i < 2 ^ k + k * 2 ^ k
          · unfold swFlatList
            rw [List.getElem_append_left (by simp [hlen1, hlen2]; omega),
              List.getElem_append_left (by simp [hlen1]; omega),
              List.getElem_append_right (by simp; omega)]
            simp only [hlen0, hihT, List.getElem_ofFn]
            have heq : (eSwI (k + 1)).symm ⟨i, hi_lt⟩ =
                Bank.SwI.top ((eSwI k).symm ⟨i - 2 ^ k, by omega⟩) := by
              apply (eSwI (k + 1)).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
              rw [eSwI_top_val, Equiv.apply_symm_apply]; dsimp; omega
            rw [heq]
          · by_cases h3 : i < 2 ^ k + (k * 2 ^ k + k * 2 ^ k)
            · unfold swFlatList
              rw [List.getElem_append_left (by simp [hlen1, hlen2]; omega),
                List.getElem_append_right (by simp [hlen1]; omega)]
              simp only [List.length_append, hlen0, hlen1, hihB, List.getElem_ofFn]
              have heq : (eSwI (k + 1)).symm ⟨i, hi_lt⟩ =
                  Bank.SwI.bot ((eSwI k).symm ⟨i - (2 ^ k + k * 2 ^ k), by omega⟩) := by
                apply (eSwI (k + 1)).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
                rw [eSwI_bot_val, Equiv.apply_symm_apply]; dsimp; omega
              rw [heq]
            · unfold swFlatList
              rw [List.getElem_append_right (by simp [hlen1, hlen2]; omega),
                List.getElem_ofFn]
              simp only [List.length_append, hlen0, hlen1, hlen2]
              have hpow : (k + 1) * 2 ^ (k + 1) = 2 ^ k + (k * 2 ^ k + k * 2 ^ k) + 2 ^ k := by
                rw [pow_succ]; ring
              have heq : (eSwI (k + 1)).symm ⟨i, hi_lt⟩ =
                  Bank.SwI.out ((Bank.posIdx k).symm ⟨i - (2 ^ k + k * 2 ^ k + k * 2 ^ k), by omega⟩) := by
                apply (eSwI (k + 1)).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
                rw [eSwI_out_val, Equiv.apply_symm_apply]; dsimp; omega
              rw [heq]

/-- One BFS-expansion step on a tagged worklist of `[0, flatBits]` and `[1, swTree]` nodes. -/
private def swExpandItem (item : Val) : List Val :=
  match item with
  | .arr [.int 1, .arr [inp, top, bot, out]] =>
      [valOfPair (valOfNat 0) inp, valOfPair (valOfNat 1) top,
       valOfPair (valOfNat 1) bot, valOfPair (valOfNat 0) out]
  | _ => [item]

private def swExpandList (xs : List Val) : List Val :=
  xs.flatMap swExpandItem

private def swCollectFlat (xs : List Val) : List Val :=
  xs.flatMap fun item =>
    match item with
    | .arr [.int 0, .arr bs] => bs
    | _ => []

private lemma swExpandList_append (xs ys : List Val) :
    swExpandList (xs ++ ys) = swExpandList xs ++ swExpandList ys :=
  List.flatMap_append ..

private lemma swExpandList_iter_append (d : ℕ) (xs ys : List Val) :
    swExpandList^[d] (xs ++ ys) = swExpandList^[d] xs ++ swExpandList^[d] ys := by
  induction d generalizing xs ys with
  | zero => rfl
  | succ d ih =>
      simp only [Function.iterate_succ_apply, swExpandList_append]
      exact ih ..

private lemma swExpandList_iter_flat (d : ℕ) (bs : Val) :
    swExpandList^[d] [valOfPair (valOfNat 0) bs] = [valOfPair (valOfNat 0) bs] := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [Function.iterate_succ_apply]
      have h1 : swExpandList [valOfPair (valOfNat 0) bs] = [valOfPair (valOfNat 0) bs] := rfl
      rw [h1, ih]

private lemma swCollectFlat_append (xs ys : List Val) :
    swCollectFlat (xs ++ ys) = swCollectFlat xs ++ swCollectFlat ys :=
  List.flatMap_append ..

private lemma swCollectFlat_iter_swI : ∀ (k : ℕ) (sw : Bank.SwI k → Bool),
    swCollectFlat (swExpandList^[k] [valOfPair (valOfNat 1) (BankDet.valOfSwI k sw)]) =
      swFlatList k sw
  | 0, _ => rfl
  | k + 1, sw => by
      rw [Function.iterate_succ_apply]
      have hstep : swExpandList [valOfPair (valOfNat 1) (BankDet.valOfSwI (k + 1) sw)] =
          [valOfPair (valOfNat 0) (valOfBits fun i : Fin (2 ^ k) =>
              sw (Bank.SwI.inp ((Bank.posIdx k).symm i)))] ++
          ([valOfPair (valOfNat 1) (BankDet.valOfSwI k (fun s => sw (Bank.SwI.top s)))] ++
          ([valOfPair (valOfNat 1) (BankDet.valOfSwI k (fun s => sw (Bank.SwI.bot s)))] ++
          [valOfPair (valOfNat 0) (valOfBits fun i : Fin (2 ^ k) =>
              sw (Bank.SwI.out ((Bank.posIdx k).symm i)))])) := rfl
      rw [hstep, swExpandList_iter_append, swExpandList_iter_append, swExpandList_iter_append,
        swExpandList_iter_flat, swExpandList_iter_flat,
        swCollectFlat_append, swCollectFlat_append, swCollectFlat_append,
        swCollectFlat_iter_swI k (fun s => sw (Bank.SwI.top s)),
        swCollectFlat_iter_swI k (fun s => sw (Bank.SwI.bot s))]
      simp only [swCollectFlat, valOfPair, valOfNat, Int.ofNat_zero, valOfBits, valOfFinVec,
        valOfList, List.map_ofFn, Function.comp_def, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, swFlatList, List.append_assoc]

private lemma bitLen_swExpandList_iter_le : ∀ (d k : ℕ) (hd : d ≤ k) (sw : Bank.SwI k → Bool),
    (Val.arr (swExpandList^[d] [valOfPair (valOfNat 1) (BankDet.valOfSwI k sw)])).bitLen ≤
      32 * (k + 1) * 2 ^ k + 32
  | 0, k, _, sw => by
      simp only [Function.iterate_zero_apply, Val.bitLen_arr, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, bitLen_valOfPair, bitLen_valOfNat]
      have h := BankDet.bitLen_valOfSwI_le k sw
      have h1 : (1 : ℕ).size = 1 := by decide
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hmul : 8 * (k + 1) * 2 ^ k ≤ 32 * (k + 1) * 2 ^ k :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  | d + 1, k + 1, hd, sw => by
      rw [Function.iterate_succ_apply]
      have hstep : swExpandList [valOfPair (valOfNat 1) (BankDet.valOfSwI (k + 1) sw)] =
          [valOfPair (valOfNat 0) (valOfBits fun i : Fin (2 ^ k) =>
              sw (Bank.SwI.inp ((Bank.posIdx k).symm i)))] ++
          ([valOfPair (valOfNat 1) (BankDet.valOfSwI k (fun s => sw (Bank.SwI.top s)))] ++
          ([valOfPair (valOfNat 1) (BankDet.valOfSwI k (fun s => sw (Bank.SwI.bot s)))] ++
          [valOfPair (valOfNat 0) (valOfBits fun i : Fin (2 ^ k) =>
              sw (Bank.SwI.out ((Bank.posIdx k).symm i)))])) := rfl
      rw [hstep, swExpandList_iter_append, swExpandList_iter_append, swExpandList_iter_append,
        swExpandList_iter_flat, swExpandList_iter_flat]
      have hih1 := bitLen_swExpandList_iter_le d k (by omega) (fun s => sw (Bank.SwI.top s))
      have hih2 := bitLen_swExpandList_iter_le d k (by omega) (fun s => sw (Bank.SwI.bot s))
      have hb1 := bitLen_valOfBits_le (fun i : Fin (2 ^ k) => sw (Bank.SwI.inp ((Bank.posIdx k).symm i)))
      have hb2 := bitLen_valOfBits_le (fun i : Fin (2 ^ k) => sw (Bank.SwI.out ((Bank.posIdx k).symm i)))
      simp only [Val.bitLen_arr, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, bitLen_valOfPair, bitLen_valOfNat] at hih1 hih2 ⊢
      have h0 : (0 : ℕ).size = 0 := by decide
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have hlin : 32 * (k + 1 + 1) * 2 ^ (k + 1) =
          2 * (32 * (k + 1) * 2 ^ k) + 64 * 2 ^ k := by rw [hpow]; ring
      omega

private lemma swExpandList_iter_is_tagged : ∀ (d k : ℕ) (hd : d < k) (sw : Bank.SwI k → Bool),
    ∀ v ∈ swExpandList^[d] [valOfPair (valOfNat 1) (BankDet.valOfSwI k sw)],
      (∃ bs, v = valOfPair (valOfNat 0) bs) ∨
      (∃ inp top bot out, v = valOfPair (valOfNat 1) (.arr [inp, top, bot, out]))
  | 0, k + 1, _, sw => by
      intro v hv
      simp only [Function.iterate_zero_apply, List.mem_singleton] at hv
      subst hv
      exact Or.inr ⟨_, _, _, _, rfl⟩
  | d + 1, k + 1, hd, sw => by
      rw [Function.iterate_succ_apply]
      have hstep : swExpandList [valOfPair (valOfNat 1) (BankDet.valOfSwI (k + 1) sw)] =
          [valOfPair (valOfNat 0) (valOfBits fun i : Fin (2 ^ k) =>
              sw (Bank.SwI.inp ((Bank.posIdx k).symm i)))] ++
          ([valOfPair (valOfNat 1) (BankDet.valOfSwI k (fun s => sw (Bank.SwI.top s)))] ++
          ([valOfPair (valOfNat 1) (BankDet.valOfSwI k (fun s => sw (Bank.SwI.bot s)))] ++
          [valOfPair (valOfNat 0) (valOfBits fun i : Fin (2 ^ k) =>
              sw (Bank.SwI.out ((Bank.posIdx k).symm i)))])) := rfl
      rw [hstep, swExpandList_iter_append, swExpandList_iter_append, swExpandList_iter_append,
        swExpandList_iter_flat, swExpandList_iter_flat]
      intro v hv
      simp only [List.mem_append, List.mem_singleton] at hv
      rcases hv with rfl | hv | hv | rfl
      · exact Or.inl ⟨_, rfl⟩
      · exact swExpandList_iter_is_tagged d k (by omega) _ v hv
      · exact swExpandList_iter_is_tagged d k (by omega) _ v hv
      · exact Or.inl ⟨_, rfl⟩

private lemma swExpandList_iter_end_tagged : ∀ (k : ℕ) (sw : Bank.SwI k → Bool),
    ∀ v ∈ swExpandList^[k] [valOfPair (valOfNat 1) (BankDet.valOfSwI k sw)],
      (∃ bs : List Val, v = valOfPair (valOfNat 0) (.arr bs)) ∨
      v = valOfPair (valOfNat 1) (.arr [])
  | 0, _ => by
      intro v hv
      simp only [Function.iterate_zero_apply, List.mem_singleton] at hv
      exact Or.inr hv
  | k + 1, sw => by
      rw [Function.iterate_succ_apply]
      have hstep : swExpandList [valOfPair (valOfNat 1) (BankDet.valOfSwI (k + 1) sw)] =
          [valOfPair (valOfNat 0) (valOfBits fun i : Fin (2 ^ k) =>
              sw (Bank.SwI.inp ((Bank.posIdx k).symm i)))] ++
          ([valOfPair (valOfNat 1) (BankDet.valOfSwI k (fun s => sw (Bank.SwI.top s)))] ++
          ([valOfPair (valOfNat 1) (BankDet.valOfSwI k (fun s => sw (Bank.SwI.bot s)))] ++
          [valOfPair (valOfNat 0) (valOfBits fun i : Fin (2 ^ k) =>
              sw (Bank.SwI.out ((Bank.posIdx k).symm i)))])) := rfl
      rw [hstep, swExpandList_iter_append, swExpandList_iter_append, swExpandList_iter_append,
        swExpandList_iter_flat, swExpandList_iter_flat]
      intro v hv
      simp only [List.mem_append, List.mem_singleton] at hv
      rcases hv with rfl | hv | hv | rfl
      · exact Or.inl ⟨_, rfl⟩
      · exact swExpandList_iter_end_tagged k _ v hv
      · exact swExpandList_iter_end_tagged k _ v hv
      · exact Or.inl ⟨_, rfl⟩

private lemma length_swExpandList_iter_le (d k : ℕ) (hd : d ≤ k) (sw : Bank.SwI k → Bool) :
    (swExpandList^[d] [valOfPair (valOfNat 1) (BankDet.valOfSwI k sw)]).length ≤
      32 * (k + 1) * 2 ^ k + 32 := by
  have h1 := list_length_le_bitLen_arr (swExpandList^[d] [valOfPair (valOfNat 1) (BankDet.valOfSwI k sw)])
  have h2 := bitLen_swExpandList_iter_le d k hd sw
  omega

private def isTagOneVal : Val → Bool
  | .arr (.int 1 :: _) => true
  | _ => false

private def isTagZeroVal : Val → Bool
  | .arr (.int 0 :: _) => true
  | _ => false

/-- Flatten a tree-encoded Beneš switch setting `BankDet.valOfSwI (k x) (sw x)` into
the `eSwI`-ordered bit array `valOfBits (fun idx => sw x ((eSwI (k x)).symm idx))`. -/
def flattenSwI {Γ : GenCtx} {k : Γ.X → ℕ} {sw : ∀ x, Bank.SwI (k x) → Bool}
    (gK : Gen Γ (fun x => valOfNat (k x)))
    (hPowK : Small Γ (fun x => 2 ^ k x))
    (gSw : Gen Γ (fun x => BankDet.valOfSwI (k x) (sw x))) :
    Gen Γ (fun x => valOfBits (fun idx : Fin (k x * 2 ^ k x) => sw x ((eSwI (k x)).symm idx))) :=
  have hK : Small Γ k := Small.mono hPowK (fun x => le_of_lt Nat.lt_two_pow_self)
  let sList : Γ.X → ℕ → List Val := fun x d =>
    swExpandList^[d] [valOfPair (valOfNat 1) (BankDet.valOfSwI (k x) (sw x))]
  let s : Γ.X → ℕ → Val := fun x d => Val.arr (sList x d)
  have hStateSmall : ∃ c, ∀ x d, d ≤ k x → (s x d).bitLen ≤ polyBd c (Γ.size x) := by
    have hbd : Small Γ (fun x => 32 * (k x + 1) * 2 ^ k x + 32) :=
      Small.add (Small.mul (Small.of_le_mul 32 (Small.add hK (Small.const 1)) (fun _ => le_rfl)) hPowK)
        (Small.const 32)
    rcases hbd with ⟨c, hc⟩
    exact ⟨c, fun x d hd => le_trans (bitLen_swExpandList_iter_le d (k x) hd (sw x)) (hc x)⟩
  let gWorklist : Gen Γ (fun x => Val.arr (sList x (k x))) :=
    scan k s gK hK (arr1 (pair (constNat 1) gSw)) hStateSmall
      (let sc := scanStepCtx Γ k s hK hStateSmall
       have hLenS : Small sc (fun z => (sList z.x z.i).length) := by
         rcases hStateSmall with ⟨c, hc⟩
         exact ⟨c, fun z => le_trans (list_length_le_bitLen_arr _) (hc z.x z.i (le_of_lt z.hi))⟩
       let gLen : Gen sc (fun z => valOfNat (sList z.x z.i).length) := lenArr scanState
       let cL := finArgCtx sc (fun z => (sList z.x z.i).length) hLenS
       congr
         (flatMapArr (Γ := sc) (fun z => (sList z.x z.i).length)
           (fun z j => swExpandItem ((sList z.x z.i)[j.1]'j.2))
           gLen hLenS
           (let gItem : Gen cL (fun u => (sList u.x.x u.x.i)[u.i]'u.hi) :=
              getArr (liftFin scanState) finIdx (fun u => u.hi)
            let gTag := getValD gItem (constNat 0)
            let gBody := getValD gItem (constNat 1)
            iteDep (Γ := cL)
              (c := fun u => isTagOneVal ((sList u.x.x u.x.i)[u.i]'u.hi))
              (congr (eqVal (constNat 1) gTag) (fun u => by
                have hmem := List.getElem_mem u.hi
                rcases swExpandList_iter_is_tagged u.x.i (k u.x.x) u.x.hi (sw u.x.x) _ hmem with
                  ⟨bs, hbs⟩ | ⟨inp, top, bot, out, htr⟩
                · simp [hbs, isTagOneVal, valOfPair, valOfNat]
                · simp [htr, isTagOneVal, valOfPair, valOfNat]))
              (congr
                (arr4
                  (pair (constNat 0) (getValD (liftSub gBody) (constNat 0)))
                  (pair (constNat 1) (getValD (liftSub gBody) (constNat 1)))
                  (pair (constNat 1) (getValD (liftSub gBody) (constNat 2)))
                  (pair (constNat 0) (getValD (liftSub gBody) (constNat 3))))
                (fun v => by
                  have hmem := List.getElem_mem v.1.hi
                  rcases swExpandList_iter_is_tagged v.1.x.i (k v.1.x.x) v.1.x.hi (sw v.1.x.x) _ hmem with
                    ⟨bs, hbs⟩ | ⟨inp, top, bot, out, htr⟩
                  · have h2 := v.2; simp [hbs, isTagOneVal, valOfPair, valOfNat] at h2
                  · simp [htr, swExpandItem, valOfPair, valOfNat]))
              (congr (arr1 (liftSub gItem)) (fun v => by
                have hmem := List.getElem_mem v.1.hi
                rcases swExpandList_iter_is_tagged v.1.x.i (k v.1.x.x) v.1.x.hi (sw v.1.x.x) _ hmem with
                  ⟨bs, hbs⟩ | ⟨inp, top, bot, out, htr⟩
                · simp [hbs, swExpandItem, valOfPair, valOfNat]
                · have h2 := v.2; simp [htr, isTagOneVal, valOfPair, valOfNat] at h2))))
         (fun z => by
           dsimp only [s, sList]
           rw [Function.iterate_succ_apply']
           congr 1
           change ((List.finRange (sList z.x z.i).length).flatMap
             (fun j => swExpandItem ((sList z.x z.i)[j.1]'j.2))) =
             swExpandList (sList z.x z.i)
           rw [← List.flatMap_map, ← List.ofFn_eq_map, List.ofFn_getElem]
           rfl))
  bind gWorklist <|
    let bc := bindCtx Γ gWorklist.small
    let vWL : Gen bc (fun x => Val.arr (sList x (k x))) := bindVal (hf₁ := gWorklist.small)
    have hLenEnd : Small bc (fun x => (sList x (k x)).length) :=
      Small.length_of_arr vWL.small
    let gLenEnd : Gen bc (fun x => valOfNat (sList x (k x)).length) := lenArr vWL
    let cEnd := finArgCtx bc (fun x => (sList x (k x)).length) hLenEnd
    congr
      (flatMapArr (Γ := bc) (fun x => (sList x (k x)).length)
        (fun x j =>
          match (sList x (k x))[j.1]'j.2 with
          | .arr [.int 0, .arr bs] => bs
          | _ => [])
        gLenEnd hLenEnd
        (let gItem : Gen cEnd (fun u => (sList u.x (k u.x))[u.i]'u.hi) :=
           getArr (liftFin vWL) finIdx (fun u => u.hi)
         let gTag := getValD gItem (constNat 0)
         let gBody := getValD gItem (constNat 1)
         iteDep (Γ := cEnd)
           (c := fun u => isTagZeroVal ((sList u.x (k u.x))[u.i]'u.hi))
           (congr (eqVal (constNat 0) gTag) (fun u => by
             have hmem := List.getElem_mem u.hi
             rcases swExpandList_iter_end_tagged (k u.x) (sw u.x) _ hmem with
               ⟨bs, hbs⟩ | hnil
             · simp [hbs, isTagZeroVal, valOfPair, valOfNat]
             · simp [hnil, isTagZeroVal, valOfPair, valOfNat]))
           (congr (liftSub gBody) (fun v => by
             have hmem := List.getElem_mem v.1.hi
             rcases swExpandList_iter_end_tagged (k v.1.x) (sw v.1.x) _ hmem with
               ⟨bs, hbs⟩ | hnil
             · simp [hbs, valOfPair, valOfNat]
             · have h2 := v.2; simp [hnil, isTagZeroVal, valOfPair, valOfNat] at h2))
           (congr emptyArr (fun v => by
             have hmem := List.getElem_mem v.1.hi
             rcases swExpandList_iter_end_tagged (k v.1.x) (sw v.1.x) _ hmem with
               ⟨bs, hbs⟩ | hnil
             · have h2 := v.2; simp [hbs, isTagZeroVal, valOfPair, valOfNat] at h2
             · simp [hnil, valOfPair, valOfNat]))))
      (fun (x : bc.X) => by
        rw [← swFlatList_eq_valOfBits (k x) (sw x), ← swCollectFlat_iter_swI (k x) (sw x)]
        congr 1
        have hof : List.ofFn (fun j : Fin (sList x (k x)).length => (sList x (k x))[j.1]'j.2) =
            sList x (k x) := List.ofFn_getElem
        have hcf := congrArg swCollectFlat hof.symm
        rw [hcf]
        dsimp only [swCollectFlat]
        rw [List.ofFn_eq_map, List.flatMap_map])

/-! ### Part 3.2: Per-level deterministic bank info (`emitLevelBankInfo`) -/

/-- Packed `Val` representation of the 7 bank parameters at depth `j < kk q`:
`[bankRC, bankKC, levelBankMC, levelSwLIdxC, levelSwRIdxC, levelEnLC, levelEnRC]`. -/
def levelBankInfoVal (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q)
    (j : ℕ) (hj : j < Depth.kk q) : Val :=
  .arr
    [valOfNat (bankRC q j),
     valOfNat (bankKC q j),
     valOfFinVec (fun a => valOfFinVec BankDet.valOfEdge (levelBankMC q hq pub j hj a)) _root_.id,
     valOfFinVec (fun a => valOfBits (levelSwLIdxC q hq pub j hj a)) _root_.id,
     valOfFinVec (fun a => valOfBits (levelSwRIdxC q hq pub j hj a)) _root_.id,
     valOfFinVec (fun a => valOfFinVec (fun r => valOfBits (levelEnLC q hq pub j hj a r)) _root_.id) _root_.id,
     valOfFinVec (fun a => valOfFinVec (fun r => valOfBits (levelEnRC q hq pub j hj a r)) _root_.id) _root_.id]

private def bankValD {q j : ℕ} (pub : PublicLevelData q) (hj : j < Depth.kk q) : Val :=
  match pub.banks j hj with
  | some b => BankDet.bankVal b
  | none => .int 0

private lemma bankVal_m_eq_of_R {M h R0 : ℕ} (b : BankDet.PackedBank M h) (hR : b.R = R0) :
    valOfFinVec (fun row : Fin h → Fin b.R × Fin b.R => valOfFinVec BankDet.valOfEdge row) b.m =
      valOfFinVec (fun a : Fin M => valOfFinVec BankDet.valOfEdge
        (fun e : Fin h => (finCongr hR (b.m a e).1, finCongr hR (b.m a e).2))) _root_.id := by
  cases b with | mk R' k' m' swL' swR' enL' enR' =>
    dsimp only at hR ⊢; subst hR
    simp [valOfFinVec, valOfList, List.map_ofFn, Function.comp_def]

private lemma bankVal_swVec_eq_of_k {M h k0 : ℕ} (b : BankDet.PackedBank M h) (hk : b.k = k0)
    (sw : Fin M → Bank.SwI b.k → Bool) :
    valOfFinVec (BankDet.valOfSwI b.k) sw =
      valOfFinVec (fun a : Fin M =>
        BankDet.valOfSwI k0 (swOfIdx k0 (fun idx : Fin (k0 * 2 ^ k0) =>
          sw a ((eSwI b.k).symm (finCongr (by rw [hk]) idx))))) _root_.id := by
  cases b with | mk R' k' m' swL' swR' enL' enR' =>
    dsimp only at hk ⊢; subst hk
    simp only [valOfFinVec, valOfList, List.map_ofFn, Function.comp_def]
    congr 1; apply List.ext_getElem
    · simp
    · intro a ha1 ha2
      rw [List.getElem_ofFn, List.getElem_ofFn]
      congr 1; funext s
      simp [swOfIdx, finCongr_apply, Fin.cast_refl]

private def emitSwFlattenVec {Γ : GenCtx} {M k : Γ.X → ℕ}
    {swIdx : ∀ x, Fin (M x) → Fin (k x * 2 ^ k x) → Bool}
    (gM : Gen Γ (fun x => valOfNat (M x)))
    (gK : Gen Γ (fun x => valOfNat (k x)))
    (hM : Small Γ M) (hPowK : Small Γ (fun x => 2 ^ k x))
    (gSwTrees : Gen Γ (fun x =>
      valOfFinVec (fun a => BankDet.valOfSwI (k x) (swOfIdx (k x) (swIdx x a))) _root_.id)) :
    Gen Γ (fun x => valOfFinVec (fun a => valOfBits (swIdx x a)) _root_.id) :=
  let cM := finArgCtx Γ M hM
  have hPowKM : Small cM (fun u => 2 ^ k u.x) := small_liftFin hM hPowK
  congr
    (tabulate (Γ := Γ) M (fun x a => valOfBits (swIdx x a)) gM hM
      (let gSwTree : Gen cM (fun u =>
           BankDet.valOfSwI (k u.x) (swOfIdx (k u.x) (swIdx u.x ⟨u.i, u.hi⟩))) :=
         congr (getValD (liftFin gSwTrees) finIdx) (fun (u : cM.X) => by
           exact valGetD_valOfFinVec _ _ u.i u.hi)
       congr (flattenSwI (liftFin gK) hPowKM gSwTree) (fun (u : cM.X) => by
         congr 1; funext idx; simp [swOfIdx])))
    (fun z => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])

private lemma bankVal_en_eq_of_R {M h R0 : ℕ} (b : BankDet.PackedBank M h) (hR : b.R = R0)
    (en : Fin M → Fin b.R → Bool) (a : Fin M) (r : Fin R0) :
    Val.arr [valGetD (valGetD (valOfFinVec valOfBits en) a.1) r.1, valOfBool false, valOfBool false] =
      valOfBits (fun l : Fin 3 => decide (l = 0) && en a ((finCongr hR).symm r)) := by
  cases b with | mk R' k' m' swL' swR' enL' enR' =>
    dsimp only at hR ⊢; subst hR
    rw [valGetD_valOfFinVec _ _ a.1 a.2, valGetD_valOfBits _ r.1 r.2]
    simp [valOfBits, valOfFinVec, valOfList, List.ofFn_succ, List.ofFn_zero]

/-- Helper: emit `levelBankInfoVal` in the `U0_det ≤ Depth.uu q j` regime. -/
private def emitLevelBankInfoAbove {Γ : GenCtx} {q j : Γ.X → ℕ}
    (hq : ∀ x, 4095 ≤ q x) (hj : ∀ x, j x < Depth.kk (q x))
    (hu : ∀ x, U0_det ≤ Depth.uu (q x) (j x))
    {pub : ∀ x, PublicLevelData (q x)} (hpub : ∀ x, (pub x).Valid (hq x))
    (gM : Gen Γ (fun x => valOfNat (Prop21.Mgrp (q x) (j x))))
    (gOptBank : Gen Γ (fun x => optBankVal ((pub x).banks (j x) (hj x))))
    (hPowK : Small Γ (fun x => 2 ^ bankKC (q x) (j x)))
    (hR : Small Γ (fun x => bankRC (q x) (j x)))
    (hM : Small Γ (fun x => Prop21.Mgrp (q x) (j x))) :
    Gen Γ (fun x => levelBankInfoVal (q x) (hq x) (pub x) (j x) (hj x)) :=
  let gB : Gen Γ (fun z => bankValD (pub z) (hj z)) :=
    congr (getValD gOptBank (constNat 1)) (fun z => by
      obtain ⟨b, -, hbank, -, -, -⟩ := (hpub z).2 (j z) (hj z) (hu z)
      simp [optBankVal, bankValD, hbank])
  let gRb : Gen Γ (fun z => valOfNat (bankRC (q z) (j z))) :=
    congr (getValD gB (constNat 0)) (fun z => by
      obtain ⟨b, -, hbank, hR', -, -⟩ := (hpub z).2 (j z) (hj z) (hu z)
      have hRb : b.R = bankRC (q z) (j z) := hR'.trans (bankRC_eq_Rb (hq z) (j z) (hj z)).symm
      simp [bankValD, hbank, BankDet.bankVal, hRb])
  let gKb : Gen Γ (fun z => valOfNat (bankKC (q z) (j z))) :=
    congr (getValD gB (constNat 1)) (fun z => by
      obtain ⟨b, -, hbank, -, hk', -⟩ := (hpub z).2 (j z) (hj z) (hu z)
      have hKb : b.k = bankKC (q z) (j z) := hk'.trans (bankKC_eq_k (hq z) (j z) (hj z)).symm
      simp [bankValD, hbank, BankDet.bankVal, hKb])
  let gMb : Gen Γ (fun z =>
      valOfFinVec (fun a => valOfFinVec BankDet.valOfEdge
        (levelBankMC (q z) (hq z) (pub z) (j z) (hj z) a)) _root_.id) :=
    congr (getValD gB (constNat 2)) (fun z => by
      obtain ⟨b, -, hbank, hR', -, -⟩ := (hpub z).2 (j z) (hj z) (hu z)
      have hRb : b.R = bankRC (q z) (j z) := hR'.trans (bankRC_eq_Rb (hq z) (j z) (hj z)).symm
      have hlm : levelBankMC (q z) (hq z) (pub z) (j z) (hj z) =
          fun a e => (finCongr hRb (b.m a e).1, finCongr hRb (b.m a e).2) := by
        unfold levelBankMC; rw [dif_pos (hu z), hbank]; dsimp only; rw [dif_pos hRb]
      rw [hlm]
      simp only [bankValD, hbank, BankDet.bankVal, valGetD_arr, List.getD_cons_succ, List.getD_cons_zero]
      exact bankVal_m_eq_of_R b hRb)
  let gSwLVec : Gen Γ (fun z =>
      valOfFinVec (fun a => BankDet.valOfSwI (bankKC (q z) (j z))
        (swOfIdx (bankKC (q z) (j z)) (levelSwLIdxC (q z) (hq z) (pub z) (j z) (hj z) a))) _root_.id) :=
    congr (getValD gB (constNat 3)) (fun z => by
      obtain ⟨b, -, hbank, -, hk', -⟩ := (hpub z).2 (j z) (hj z) (hu z)
      have hKb : b.k = bankKC (q z) (j z) := hk'.trans (bankKC_eq_k (hq z) (j z) (hj z)).symm
      have hls : levelSwLIdxC (q z) (hq z) (pub z) (j z) (hj z) =
          fun a idx => b.swL a ((eSwI b.k).symm (finCongr (by rw [hKb]) idx)) := by
        unfold levelSwLIdxC; rw [dif_pos (hu z), hbank]; dsimp only; rw [dif_pos hKb]
      rw [hls]
      simp only [bankValD, hbank, BankDet.bankVal, valGetD_arr, List.getD_cons_succ, List.getD_cons_zero]
      exact bankVal_swVec_eq_of_k b hKb b.swL)
  let gSwRVec : Gen Γ (fun z =>
      valOfFinVec (fun a => BankDet.valOfSwI (bankKC (q z) (j z))
        (swOfIdx (bankKC (q z) (j z)) (levelSwRIdxC (q z) (hq z) (pub z) (j z) (hj z) a))) _root_.id) :=
    congr (getValD gB (constNat 4)) (fun z => by
      obtain ⟨b, -, hbank, -, hk', -⟩ := (hpub z).2 (j z) (hj z) (hu z)
      have hKb : b.k = bankKC (q z) (j z) := hk'.trans (bankKC_eq_k (hq z) (j z) (hj z)).symm
      have hls : levelSwRIdxC (q z) (hq z) (pub z) (j z) (hj z) =
          fun a idx => b.swR a ((eSwI b.k).symm (finCongr (by rw [hKb]) idx)) := by
        unfold levelSwRIdxC; rw [dif_pos (hu z), hbank]; dsimp only; rw [dif_pos hKb]
      rw [hls]
      simp only [bankValD, hbank, BankDet.bankVal, valGetD_arr, List.getD_cons_succ, List.getD_cons_zero]
      exact bankVal_swVec_eq_of_k b hKb b.swR)
  let gSwL := emitSwFlattenVec gM gKb hM hPowK gSwLVec
  let gSwR := emitSwFlattenVec gM gKb hM hPowK gSwRVec
  let gEnLArr := getValD gB (constNat 5)
  let gEnRArr := getValD gB (constNat 6)
  let cM := finArgCtx Γ (fun z => Prop21.Mgrp (q z) (j z)) hM
  let gEnL : Gen Γ (fun z =>
      valOfFinVec (fun a => valOfFinVec (fun r => valOfBits
        (levelEnLC (q z) (hq z) (pub z) (j z) (hj z) a r)) _root_.id) _root_.id) :=
    congr
      (tabulate (Γ := Γ) (fun z => Prop21.Mgrp (q z) (j z))
        (fun z a => valOfFinVec (fun r => valOfBits
          (levelEnLC (q z) (hq z) (pub z) (j z) (hj z) a r)) _root_.id)
        gM hM
        (have hRcM : Small cM (fun u => bankRC (q u.x) (j u.x)) := small_liftFin hM hR
         let cR := finArgCtx cM (fun u => bankRC (q u.x) (j u.x)) hRcM
         let gRow := getValD (liftFin gEnLArr) finIdx
         congr
           (tabulate (Γ := cM) (fun u => bankRC (q u.x) (j u.x))
             (fun u r => valOfBits (levelEnLC (q u.x) (hq u.x) (pub u.x) (j u.x) (hj u.x) ⟨u.i, u.hi⟩ r))
             (liftFin gRb) hRcM
             (congr (arr3 (getValD (liftFin gRow) finIdx) (constBool false) (constBool false))
               (fun (v : cR.X) => by
                 obtain ⟨b, -, hbank, hR', -, -⟩ := (hpub v.x.x).2 (j v.x.x) (hj v.x.x) (hu v.x.x)
                 have hRb : b.R = bankRC (q v.x.x) (j v.x.x) := hR'.trans (bankRC_eq_Rb (hq v.x.x) (j v.x.x) (hj v.x.x)).symm
                 have hle : levelEnLC (q v.x.x) (hq v.x.x) (pub v.x.x) (j v.x.x) (hj v.x.x) ⟨v.x.i, v.x.hi⟩ ⟨v.i, v.hi⟩ =
                     fun l : Fin 3 => decide (l = 0) && b.enL ⟨v.x.i, v.x.hi⟩ ((finCongr hRb).symm ⟨v.i, v.hi⟩) := by
                   unfold levelEnLC; rw [dif_pos (hu v.x.x), hbank]; dsimp only; rw [dif_pos hRb]
                 rw [hle]
                 simp only [bankValD, hbank, BankDet.bankVal, valGetD_arr, List.getD_cons_succ, List.getD_cons_zero]
                 exact bankVal_en_eq_of_R b hRb b.enL ⟨v.x.i, v.x.hi⟩ ⟨v.i, v.hi⟩)))
           (fun (u : cM.X) => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
      (fun z => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])
  let gEnR : Gen Γ (fun z =>
      valOfFinVec (fun a => valOfFinVec (fun r => valOfBits
        (levelEnRC (q z) (hq z) (pub z) (j z) (hj z) a r)) _root_.id) _root_.id) :=
    congr
      (tabulate (Γ := Γ) (fun z => Prop21.Mgrp (q z) (j z))
        (fun z a => valOfFinVec (fun r => valOfBits
          (levelEnRC (q z) (hq z) (pub z) (j z) (hj z) a r)) _root_.id)
        gM hM
        (have hRcM : Small cM (fun u => bankRC (q u.x) (j u.x)) := small_liftFin hM hR
         let cR := finArgCtx cM (fun u => bankRC (q u.x) (j u.x)) hRcM
         let gRow := getValD (liftFin gEnRArr) finIdx
         congr
           (tabulate (Γ := cM) (fun u => bankRC (q u.x) (j u.x))
             (fun u r => valOfBits (levelEnRC (q u.x) (hq u.x) (pub u.x) (j u.x) (hj u.x) ⟨u.i, u.hi⟩ r))
             (liftFin gRb) hRcM
             (congr (arr3 (getValD (liftFin gRow) finIdx) (constBool false) (constBool false))
               (fun (v : cR.X) => by
                 obtain ⟨b, -, hbank, hR', -, -⟩ := (hpub v.x.x).2 (j v.x.x) (hj v.x.x) (hu v.x.x)
                 have hRb : b.R = bankRC (q v.x.x) (j v.x.x) := hR'.trans (bankRC_eq_Rb (hq v.x.x) (j v.x.x) (hj v.x.x)).symm
                 have hle : levelEnRC (q v.x.x) (hq v.x.x) (pub v.x.x) (j v.x.x) (hj v.x.x) ⟨v.x.i, v.x.hi⟩ ⟨v.i, v.hi⟩ =
                     fun l : Fin 3 => decide (l = 0) && b.enR ⟨v.x.i, v.x.hi⟩ ((finCongr hRb).symm ⟨v.i, v.hi⟩) := by
                   unfold levelEnRC; rw [dif_pos (hu v.x.x), hbank]; dsimp only; rw [dif_pos hRb]
                 rw [hle]
                 simp only [bankValD, hbank, BankDet.bankVal, valGetD_arr, List.getD_cons_succ, List.getD_cons_zero]
                 exact bankVal_en_eq_of_R b hRb b.enR ⟨v.x.i, v.x.hi⟩ ⟨v.i, v.hi⟩)))
           (fun (u : cM.X) => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
      (fun z => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])
  congr (pushArr (pushArr (arr5 gRb gKb gMb gSwL gSwR) gEnL) gEnR) (fun _ => rfl)

/-- Helper: emit `levelBankInfoVal` in the `Depth.uu q j < U0_det` fallback regime. -/
private def emitLevelBankInfoBelow {Γ : GenCtx} {q j : Γ.X → ℕ}
    (hq : ∀ x, 4095 ≤ q x) (hj : ∀ x, j x < Depth.kk (q x))
    (hnu : ∀ x, ¬ U0_det ≤ Depth.uu (q x) (j x))
    {pub : ∀ x, PublicLevelData (q x)}
    (gGExp : Gen Γ (fun x => valOfNat (Prop21.gExp (q x) (j x))))
    (gHEv : Gen Γ (fun x => valOfNat (Prop21.hEv (q x) (j x))))
    (gM : Gen Γ (fun x => valOfNat (Prop21.Mgrp (q x) (j x))))
    (hPowK : Small Γ (fun x => 2 ^ bankKC (q x) (j x)))
    (hR : Small Γ (fun x => bankRC (q x) (j x)))
    (hM : Small Γ (fun x => Prop21.Mgrp (q x) (j x)))
    (hHEv : Small Γ (fun x => Prop21.hEv (q x) (j x))) :
    Gen Γ (fun x => levelBankInfoVal (q x) (hq x) (pub x) (j x) (hj x)) :=
  have hK : Small Γ (fun x => bankKC (q x) (j x)) :=
    Small.mono hPowK (fun z => le_of_lt Nat.lt_two_pow_self)
  have hGExp : Small Γ (fun x => Prop21.gExp (q x) (j x)) :=
    Small.mono hM (fun x => le_of_lt Nat.lt_two_pow_self)
  have hHalfG : Small Γ (fun x => (Prop21.gExp (q x) (j x) + 1) / 2) :=
    Small.mono (Small.add hGExp (Small.const 1)) (fun z => Nat.div_le_self _ 2)
  let gS : Gen Γ (fun z => valOfNat (detFallbackS (q z) (j z))) :=
    congr (shiftLNat (constNat 1) (divNat (addNat gGExp (constNat 1)) (constNat 2)) hHalfG)
      (fun z => by simp [detFallbackS])
  let gRb : Gen Γ (fun z => valOfNat (bankRC (q z) (j z))) :=
    congr (mulNat gS gHEv) (fun z => by rw [bankRC_def, if_neg (hnu z)])
  let gKb : Gen Γ (fun z => valOfNat (bankKC (q z) (j z))) :=
    congr (addNat (log2 gHEv) (constNat 1)) (fun z => by rw [bankKC, if_neg (hnu z)])
  let cM := finArgCtx Γ (fun z => Prop21.Mgrp (q z) (j z)) hM
  let gMb : Gen Γ (fun z =>
      valOfFinVec (fun a => valOfFinVec BankDet.valOfEdge
        (levelBankMC (q z) (hq z) (pub z) (j z) (hj z) a)) _root_.id) :=
    congr
      (tabulate (Γ := Γ) (fun z => Prop21.Mgrp (q z) (j z))
        (fun z a => valOfFinVec BankDet.valOfEdge
          (levelBankMC (q z) (hq z) (pub z) (j z) (hj z) a))
        gM hM
        (have hHcM : Small cM (fun u => Prop21.hEv (q u.x) (j u.x)) := small_liftFin hM hHEv
         let cE := finArgCtx cM (fun u => Prop21.hEv (q u.x) (j u.x)) hHcM
         congr
           (tabulate (Γ := cM) (fun u => Prop21.hEv (q u.x) (j u.x))
             (fun u e => BankDet.valOfEdge
               (levelBankMC (q u.x) (hq u.x) (pub u.x) (j u.x) (hj u.x) ⟨u.i, u.hi⟩ e))
             (liftFin gHEv) hHcM
             (let gA := liftFin finIdx
              let gS2 := liftFin (liftFin gS)
              let gH2 := liftFin (liftFin gHEv)
              congr
                (pair (addNat (mulNat (divNat gA gS2) gH2) finIdx)
                  (addNat (mulNat (modNat gA gS2) gH2) finIdx))
                (fun (v : cE.X) => by
                  unfold levelBankMC
                  rw [dif_neg (hnu v.x.x)]
                  simp [Bank.binBank, BankDet.valOfEdge])))
           (fun (u : cM.X) => by
             rw [valOfFinVec_id_left]
             simp only [valOfFinVec, valOfList, List.map_ofFn, Function.comp_def])))
      (fun z => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])
  let gPowK : Gen Γ (fun z => valOfNat (2 ^ bankKC (q z) (j z))) :=
    congr (shiftLNat (constNat 1) gKb hK) (fun z => by simp)
  let gK2K : Gen Γ (fun z => valOfNat (bankKC (q z) (j z) * 2 ^ bankKC (q z) (j z))) :=
    mulNat gKb gPowK
  have hK2K : Small Γ (fun z => bankKC (q z) (j z) * 2 ^ bankKC (q z) (j z)) := Small.mul hK hPowK
  let gFalseSw : Gen Γ (fun z =>
      valOfFinVec (fun _ : Fin (Prop21.Mgrp (q z) (j z)) =>
        valOfBits (fun _ : Fin (bankKC (q z) (j z) * 2 ^ bankKC (q z) (j z)) => false)) _root_.id) :=
    congr
      (tabulate (Γ := Γ) (fun z => Prop21.Mgrp (q z) (j z))
        (fun z _ => valOfBits (fun _ : Fin (bankKC (q z) (j z) * 2 ^ bankKC (q z) (j z)) => false))
        gM hM
        (congr
          (tabulate (Γ := cM) (fun u => bankKC (q u.x) (j u.x) * 2 ^ bankKC (q u.x) (j u.x))
            (fun _ _ => valOfBool false)
            (liftFin gK2K) (small_liftFin hM hK2K) (constBool false))
          (fun (_ : cM.X) => by simp [valOfBits, valOfFinVec, valOfList])))
      (fun z => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])
  let gSwL : Gen Γ (fun z =>
      valOfFinVec (fun a => valOfBits (levelSwLIdxC (q z) (hq z) (pub z) (j z) (hj z) a)) _root_.id) :=
    congr gFalseSw (fun z => by simp [levelSwLIdxC, dif_neg (hnu z)])
  let gSwR : Gen Γ (fun z =>
      valOfFinVec (fun a => valOfBits (levelSwRIdxC (q z) (hq z) (pub z) (j z) (hj z) a)) _root_.id) :=
    congr gFalseSw (fun z => by simp [levelSwRIdxC, dif_neg (hnu z)])
  let gEnL : Gen Γ (fun z =>
      valOfFinVec (fun a => valOfFinVec (fun r => valOfBits
        (levelEnLC (q z) (hq z) (pub z) (j z) (hj z) a r)) _root_.id) _root_.id) :=
    congr
      (tabulate (Γ := Γ) (fun z => Prop21.Mgrp (q z) (j z))
        (fun z a => valOfFinVec (fun r => valOfBits
          (levelEnLC (q z) (hq z) (pub z) (j z) (hj z) a r)) _root_.id)
        gM hM
        (have hRcM : Small cM (fun u => bankRC (q u.x) (j u.x)) := small_liftFin hM hR
         let cR := finArgCtx cM (fun u => bankRC (q u.x) (j u.x)) hRcM
         congr
           (tabulate (Γ := cM) (fun u => bankRC (q u.x) (j u.x))
             (fun u r => valOfBits (levelEnLC (q u.x) (hq u.x) (pub u.x) (j u.x) (hj u.x) ⟨u.i, u.hi⟩ r))
             (liftFin gRb) hRcM
             (let gA := liftFin finIdx
              let gS2 := liftFin (liftFin gS)
              let gH2 := liftFin (liftFin gHEv)
              let gB0 := eqNat (divNat finIdx gH2) (divNat gA gS2)
              congr (arr3 gB0 (constBool false) (constBool false)) (fun (v : cR.X) => by
                unfold levelEnLC
                rw [dif_neg (hnu v.x.x)]
                simp [valOfBits, valOfFinVec, valOfList, List.ofFn_succ, List.ofFn_zero])))
           (fun (u : cM.X) => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
      (fun z => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])
  let gEnR : Gen Γ (fun z =>
      valOfFinVec (fun a => valOfFinVec (fun r => valOfBits
        (levelEnRC (q z) (hq z) (pub z) (j z) (hj z) a r)) _root_.id) _root_.id) :=
    congr
      (tabulate (Γ := Γ) (fun z => Prop21.Mgrp (q z) (j z))
        (fun z a => valOfFinVec (fun r => valOfBits
          (levelEnRC (q z) (hq z) (pub z) (j z) (hj z) a r)) _root_.id)
        gM hM
        (have hRcM : Small cM (fun u => bankRC (q u.x) (j u.x)) := small_liftFin hM hR
         let cR := finArgCtx cM (fun u => bankRC (q u.x) (j u.x)) hRcM
         congr
           (tabulate (Γ := cM) (fun u => bankRC (q u.x) (j u.x))
             (fun u r => valOfBits (levelEnRC (q u.x) (hq u.x) (pub u.x) (j u.x) (hj u.x) ⟨u.i, u.hi⟩ r))
             (liftFin gRb) hRcM
             (let gA := liftFin finIdx
              let gS2 := liftFin (liftFin gS)
              let gH2 := liftFin (liftFin gHEv)
              let gB0 := eqNat (divNat finIdx gH2) (modNat gA gS2)
              congr (arr3 gB0 (constBool false) (constBool false)) (fun (v : cR.X) => by
                unfold levelEnRC
                rw [dif_neg (hnu v.x.x)]
                simp [valOfBits, valOfFinVec, valOfList, List.ofFn_succ, List.ofFn_zero])))
           (fun (u : cM.X) => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
      (fun z => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])
  congr (pushArr (pushArr (arr5 gRb gKb gMb gSwL gSwR) gEnL) gEnR) (fun _ => rfl)

/-- Emit `levelBankInfoVal (q x) (hq x) (pub x) (j x) (hj x)` given `optBankVal ((pub x).banks (j x) (hj x))`. -/
def emitLevelBankInfo {Γ : GenCtx} {q j : Γ.X → ℕ}
    (hq : ∀ x, 4095 ≤ q x) (hqSmall : Small Γ q) (hj : ∀ x, j x < Depth.kk (q x))
    {pub : ∀ x, PublicLevelData (q x)} (hpub : ∀ x, (pub x).Valid (hq x))
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gJ : Gen Γ (fun x => valOfNat (j x)))
    (gOptBank : Gen Γ (fun x => optBankVal ((pub x).banks (j x) (hj x))))
    (hPowK : Small Γ (fun x => 2 ^ bankKC (q x) (j x)))
    (hR : Small Γ (fun x => bankRC (q x) (j x)))
    (hM : Small Γ (fun x => Prop21.Mgrp (q x) (j x)))
    (hHEv : Small Γ (fun x => Prop21.hEv (q x) (j x))) :
    Gen Γ (fun x => levelBankInfoVal (q x) (hq x) (pub x) (j x) (hj x)) :=
  let gU := depthUU gQ gJ
  let gGExp := Gen.gExp gQ gJ
  let gHEv := Gen.hEv gQ gJ hqSmall
  have hGExp : Small Γ (fun x => Prop21.gExp (q x) (j x)) :=
    Small.mono hM (fun x => le_of_lt Nat.lt_two_pow_self)
  let gM : Gen Γ (fun x => valOfNat (Prop21.Mgrp (q x) (j x))) :=
    congr (shiftLNat (constNat 1) gGExp hGExp) (fun x => by simp [Prop21.Mgrp])
  let cAbove := subCtx Γ (fun x => decide (U0_det ≤ Depth.uu (q x) (j x)) = true)
  let cBelow := subCtx Γ (fun x => decide (U0_det ≤ Depth.uu (q x) (j x)) = false)
  iteDep (Γ := Γ)
    (c := fun x => decide (U0_det ≤ Depth.uu (q x) (j x)))
    (leNat (constNat U0_det) gU)
    (emitLevelBankInfoAbove (Γ := cAbove)
      (fun (z : cAbove.X) => hq z.1) (fun (z : cAbove.X) => hj z.1)
      (fun (z : cAbove.X) => of_decide_eq_true z.2)
      (fun (z : cAbove.X) => hpub z.1) (liftSub gM) (liftSub gOptBank)
      (by rcases hPowK with ⟨c, hc⟩; exact ⟨c, fun (z : cAbove.X) => hc z.1⟩)
      (by rcases hR with ⟨c, hc⟩; exact ⟨c, fun (z : cAbove.X) => hc z.1⟩)
      (by rcases hM with ⟨c, hc⟩; exact ⟨c, fun (z : cAbove.X) => hc z.1⟩))
    (emitLevelBankInfoBelow (Γ := cBelow)
      (fun (z : cBelow.X) => hq z.1) (fun (z : cBelow.X) => hj z.1)
      (fun (z : cBelow.X) => of_decide_eq_false z.2)
      (liftSub gGExp) (liftSub gHEv) (liftSub gM)
      (by rcases hPowK with ⟨c, hc⟩; exact ⟨c, fun (z : cBelow.X) => hc z.1⟩)
      (by rcases hR with ⟨c, hc⟩; exact ⟨c, fun (z : cBelow.X) => hc z.1⟩)
      (by rcases hM with ⟨c, hc⟩; exact ⟨c, fun (z : cBelow.X) => hc z.1⟩)
      (by rcases hHEv with ⟨c, hc⟩; exact ⟨c, fun (z : cBelow.X) => hc z.1⟩))

/-! ### Part 3.3: Beneš network (`emitNetComp`, `emitNetGComp`, `emitRouteComp`) -/

private lemma posIdx_pr_val (k : ℕ) (v : Fin k → Bool) (c : Bool) :
    (Bank.posIdx (k + 1) (Bank.pr v c)).1 =
      2 * (Bank.posIdx k v).1 + if c then 1 else 0 :=
  BankDet.posIdx_consE_val k c v

/-- Spec value of `(allPosIdx k, netTriples k)` for the `k`-step `netComp` scan. -/
private def netScanVal (k : ℕ) : Val :=
  valOfPair
    (Val.arr ((allBits k).map fun v => valOfNat (Bank.posIdx k v).1))
    (Val.arr ((netComp k).map fun s =>
      Val.arr [valOfNat (eSwI k s.1).1, valOfNat (Bank.posIdx k s.2.1).1,
               valOfNat (Bank.posIdx k s.2.2).1]))

private lemma bitLen_arr_map_le {α : Type*} (l : List α) (f : α → Val) (B : ℕ)
    (hB : ∀ a ∈ l, (f a).bitLen ≤ B) :
    (Val.arr (l.map f)).bitLen ≤ 1 + l.length * (1 + B) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, Val.bitLen_arr, List.sum_cons, List.length_cons] at ih ⊢
      have ha := hB a List.mem_cons_self
      have ht := ih (fun b hb => hB b (List.mem_cons_of_mem _ hb))
      rw [Nat.add_mul, one_mul]
      omega

private lemma bitLen_netScanVal_le (k : ℕ) :
    (netScanVal k).bitLen ≤ 20 * (k + 1) * (k + 2) * 2 ^ k + 20 := by
  have hsz_pos : ∀ v : Fin k → Bool, (valOfNat (Bank.posIdx k v).1).bitLen ≤ k + 4 := by
    intro v
    rw [bitLen_valOfNat]
    have h1 : (Bank.posIdx k v).1.size ≤ (2 ^ k).size := nat_size_mono' (le_of_lt (Bank.posIdx k v).2)
    have h2 : (2 ^ k).size = k + 1 := by simp [Nat.size_pow]
    omega
  have hsz_sw : ∀ s : Bank.SwI k, (valOfNat (eSwI k s).1).bitLen ≤ 2 * k + 5 := by
    intro s
    rw [bitLen_valOfNat]
    have hle : k * 2 ^ k ≤ 2 ^ (2 * k) := by
      have hk : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
      calc k * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hk
        _ = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
    have h1 : (eSwI k s).1.size ≤ (2 ^ (2 * k)).size := nat_size_mono' (le_trans (le_of_lt (eSwI k s).2) hle)
    have h2 : (2 ^ (2 * k)).size = 2 * k + 1 := by simp [Nat.size_pow]
    omega
  have h1 := bitLen_arr_map_le (allBits k) (fun v => valOfNat (Bank.posIdx k v).1) (k + 4)
    (fun v _ => hsz_pos v)
  have h2 := bitLen_arr_map_le (netComp k)
    (fun s => Val.arr [valOfNat (eSwI k s.1).1, valOfNat (Bank.posIdx k s.2.1).1,
                       valOfNat (Bank.posIdx k s.2.2).1])
    (4 * k + 17)
    (fun s _ => by
      simp only [Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have ha := hsz_sw s.1; have hb := hsz_pos s.2.1; have hc := hsz_pos s.2.2; omega)
  rw [length_allBits] at h1
  rw [length_netComp] at h2
  unfold netScanVal
  rw [bitLen_valOfPair]
  have hlin1 : 2 ^ k * (1 + (k + 4)) ≤ 5 * (k + 1) * 2 ^ k := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right (2 ^ k) (by omega)
  have hlin2 : k * 2 ^ k * (1 + (4 * k + 17)) ≤ 18 * (k + 1) * (k + 1) * 2 ^ k := by
    have h18 : 1 + (4 * k + 17) = 4 * k + 18 := by omega
    have ha : k * 2 ^ k * (1 + (4 * k + 17)) = (k * (4 * k + 18)) * 2 ^ k := by
      rw [h18, Nat.mul_right_comm]
    have hb : k * (4 * k + 18) ≤ (k + 1) * (18 * (k + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hc : (k + 1) * (18 * (k + 1)) = 18 * (k + 1) * (k + 1) := by
      rw [Nat.mul_left_comm, Nat.mul_assoc]
    rw [ha, ← hc]
    exact Nat.mul_le_mul_right (2 ^ k) hb
  have hlin3 : 5 * (k + 1) * 2 ^ k + 18 * (k + 1) * (k + 1) * 2 ^ k ≤
      20 * (k + 1) * (k + 2) * 2 ^ k := by
    have ha : 5 * (k + 1) * 2 ^ k + 18 * (k + 1) * (k + 1) * 2 ^ k =
        (5 + 18 * (k + 1)) * ((k + 1) * 2 ^ k) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    have hb : (20 * (k + 2)) * ((k + 1) * 2 ^ k) = 20 * (k + 1) * (k + 2) * 2 ^ k := by
      rw [← Nat.mul_assoc, Nat.mul_assoc 20 (k + 2) (k + 1), Nat.mul_comm (k + 2) (k + 1),
        ← Nat.mul_assoc 20 (k + 1) (k + 2)]
    rw [ha, ← hb]
    exact Nat.mul_le_mul_right _ (by omega)
  have h1' : (Val.arr ((allBits k).map fun v => valOfNat (Bank.posIdx k v).1)).bitLen ≤
      1 + 5 * (k + 1) * 2 ^ k := le_trans h1 (Nat.add_le_add_left hlin1 1)
  have h2' : (Val.arr ((netComp k).map fun s =>
        Val.arr [valOfNat (eSwI k s.1).1, valOfNat (Bank.posIdx k s.2.1).1,
                 valOfNat (Bank.posIdx k s.2.2).1])).bitLen ≤
      1 + 18 * (k + 1) * (k + 1) * 2 ^ k := le_trans h2 (Nat.add_le_add_left hlin2 1)
  calc (Val.arr ((allBits k).map fun v => valOfNat (Bank.posIdx k v).1)).bitLen +
        (Val.arr ((netComp k).map fun s =>
          Val.arr [valOfNat (eSwI k s.1).1, valOfNat (Bank.posIdx k s.2.1).1,
                   valOfNat (Bank.posIdx k s.2.2).1])).bitLen + 3
      ≤ (1 + 5 * (k + 1) * 2 ^ k) + (1 + 18 * (k + 1) * (k + 1) * 2 ^ k) + 3 := by
          omega
    _ = 5 + (5 * (k + 1) * 2 ^ k + 18 * (k + 1) * (k + 1) * 2 ^ k) := by omega
    _ ≤ 5 + 20 * (k + 1) * (k + 2) * 2 ^ k := Nat.add_le_add_left hlin3 5
    _ ≤ 20 * (k + 1) * (k + 2) * 2 ^ k + 20 := by omega

/-- Helper 1: advance `allPosIdx` from `i` to `i + 1`. -/
private def emitNetStepAllPos {Γ : GenCtx} {idx : Γ.X → ℕ}
    (gAllPos : Gen Γ (fun z => Val.arr ((allBits (idx z)).map fun v => valOfNat (Bank.posIdx (idx z) v).1)))
    (gPowI : Gen Γ (fun z => valOfNat (2 ^ idx z)))
    (hPowI : Small Γ (fun z => 2 ^ idx z)) :
    Gen Γ (fun z => Val.arr ((allBits (idx z + 1)).map fun v => valOfNat (Bank.posIdx (idx z + 1) v).1)) :=
  let cP := finArgCtx Γ (fun z => 2 ^ idx z) hPowI
  let gPosElem : Gen cP (fun u => valOfNat (Bank.posIdx (idx u.x)
      ((allBits (idx u.x))[u.i]'(by rw [length_allBits]; exact u.hi))).1) :=
    congr (getArr (liftFin gAllPos) finIdx (fun (u : cP.X) => by
      rw [List.length_map, length_allBits]; exact u.hi))
      (fun (u : cP.X) => by simp)
  let gAllPos0 := tabulate (Γ := Γ) (fun z => 2 ^ idx z)
    (fun z j => valOfNat (2 * (Bank.posIdx (idx z) ((allBits (idx z))[j.1]'(by rw [length_allBits]; exact j.2))).1))
    gPowI hPowI (mulNat (constNat 2) gPosElem)
  let gAllPos1 := tabulate (Γ := Γ) (fun z => 2 ^ idx z)
    (fun z j => valOfNat (2 * (Bank.posIdx (idx z) ((allBits (idx z))[j.1]'(by rw [length_allBits]; exact j.2))).1 + 1))
    gPowI hPowI (addNat (mulNat (constNat 2) gPosElem) (constNat 1))
  congr (appendArrB (congr gAllPos0 (fun _ => valOfFinVec_id_left _))
    (congr gAllPos1 (fun _ => valOfFinVec_id_left _)))
    (fun z => by
      conv_rhs => rw [allBits.eq_def]
      dsimp only
      congr 1
      rw [List.map_append, List.map_map, List.map_map]
      congr 1 <;>
      · apply List.ext_getElem
        · simp [length_allBits]
        · intro j hj1 hj2
          simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply]
          have hpr : ∀ (v : Fin (idx z) → Bool) (c : Bool), Fin.cons c v = Bank.pr v c := fun _ _ => rfl
          rw [hpr, posIdx_pr_val]; simp)

/-- Helper 2: emit input + output layers `(inp, out)` of `netComp (idx z + 1)`. -/
private def emitNetStepInpOut {Γ : GenCtx} {idx : Γ.X → ℕ}
    (gAllPos : Gen Γ (fun z => Val.arr ((allBits (idx z)).map fun v => valOfNat (Bank.posIdx (idx z) v).1)))
    (gPowI : Gen Γ (fun z => valOfNat (2 ^ idx z)))
    (gNetLen : Gen Γ (fun z => valOfNat (idx z * 2 ^ idx z)))
    (hPowI : Small Γ (fun z => 2 ^ idx z)) :
    Gen Γ (fun z => valOfPair
      (Val.arr ((layerComp (k := idx z) Bank.SwI.inp).map fun s =>
        Val.arr [valOfNat (eSwI (idx z + 1) s.1).1, valOfNat (Bank.posIdx (idx z + 1) s.2.1).1,
                 valOfNat (Bank.posIdx (idx z + 1) s.2.2).1]))
      (Val.arr ((layerComp (k := idx z) Bank.SwI.out).map fun s =>
        Val.arr [valOfNat (eSwI (idx z + 1) s.1).1, valOfNat (Bank.posIdx (idx z + 1) s.2.1).1,
                 valOfNat (Bank.posIdx (idx z + 1) s.2.2).1]))) :=
  let cP := finArgCtx Γ (fun z => 2 ^ idx z) hPowI
  let gP : Gen cP (fun u => valOfNat (Bank.posIdx (idx u.x)
      ((allBits (idx u.x))[u.i]'(by rw [length_allBits]; exact u.hi))).1) :=
    congr (getArr (liftFin gAllPos) finIdx (fun (u : cP.X) => by
      rw [List.length_map, length_allBits]; exact u.hi))
      (fun (u : cP.X) => by simp)
  let gInp := congr
    (tabulate (Γ := Γ) (fun z => 2 ^ idx z)
      (fun z j =>
        let v := (allBits (idx z))[j.1]'(by rw [length_allBits]; exact j.2)
        Val.arr [valOfNat (Bank.posIdx (idx z) v).1,
                 valOfNat (2 * (Bank.posIdx (idx z) v).1),
                 valOfNat (2 * (Bank.posIdx (idx z) v).1 + 1)])
      gPowI hPowI
      (arr3 gP (mulNat (constNat 2) gP) (addNat (mulNat (constNat 2) gP) (constNat 1))))
    (fun z => by
      rw [valOfFinVec_id_left]
      unfold layerComp
      congr 1; apply List.ext_getElem
      · simp [length_allBits]
      · intro j hj1 hj2
        simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply,
          eSwI_inp_val, posIdx_pr_val, Bool.false_eq_true, ↓reduceIte, add_zero])
  let gOut := congr
    (tabulate (Γ := Γ) (fun z => 2 ^ idx z)
      (fun z j =>
        let v := (allBits (idx z))[j.1]'(by rw [length_allBits]; exact j.2)
        Val.arr [valOfNat (2 ^ idx z + ((idx z * 2 ^ idx z + idx z * 2 ^ idx z) + (Bank.posIdx (idx z) v).1)),
                 valOfNat (2 * (Bank.posIdx (idx z) v).1),
                 valOfNat (2 * (Bank.posIdx (idx z) v).1 + 1)])
      gPowI hPowI
      (let gOff := addNat (liftFin gPowI) (addNat (addNat (liftFin gNetLen) (liftFin gNetLen)) gP)
       arr3 gOff (mulNat (constNat 2) gP) (addNat (mulNat (constNat 2) gP) (constNat 1))))
    (fun z => by
      rw [valOfFinVec_id_left]
      unfold layerComp
      congr 1; apply List.ext_getElem
      · simp [length_allBits]
      · intro j hj1 hj2
        simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply,
          eSwI_out_val, posIdx_pr_val, Bool.false_eq_true, ↓reduceIte, add_zero])
  pair gInp gOut

/-- Helper 3: emit recursive subnetwork layers `(top, bot)` of `netComp (idx z + 1)`. -/
private def emitNetStepTopBot {Γ : GenCtx} {idx : Γ.X → ℕ}
    (gNetT : Gen Γ (fun z => Val.arr ((netComp (idx z)).map fun s =>
      Val.arr [valOfNat (eSwI (idx z) s.1).1, valOfNat (Bank.posIdx (idx z) s.2.1).1,
               valOfNat (Bank.posIdx (idx z) s.2.2).1])))
    (gPowI : Gen Γ (fun z => valOfNat (2 ^ idx z)))
    (gNetLen : Gen Γ (fun z => valOfNat (idx z * 2 ^ idx z)))
    (hNetI : Small Γ (fun z => idx z * 2 ^ idx z)) :
    Gen Γ (fun z => valOfPair
      (Val.arr (((netComp (idx z)).map fun s => (.top s.1, Bank.pr s.2.1 false, Bank.pr s.2.2 false)).map fun s =>
        Val.arr [valOfNat (eSwI (idx z + 1) s.1).1, valOfNat (Bank.posIdx (idx z + 1) s.2.1).1,
                 valOfNat (Bank.posIdx (idx z + 1) s.2.2).1]))
      (Val.arr (((netComp (idx z)).map fun s => (.bot s.1, Bank.pr s.2.1 true, Bank.pr s.2.2 true)).map fun s =>
        Val.arr [valOfNat (eSwI (idx z + 1) s.1).1, valOfNat (Bank.posIdx (idx z + 1) s.2.1).1,
                 valOfNat (Bank.posIdx (idx z + 1) s.2.2).1]))) :=
  let cN := finArgCtx Γ (fun z => idx z * 2 ^ idx z) hNetI
  let gTr := getArr (liftFin gNetT) finIdx (fun (u : cN.X) => by
    rw [List.length_map, length_netComp]; exact u.hi)
  let gS : Gen cN (fun u => valOfNat (eSwI (idx u.x)
      ((netComp (idx u.x))[u.i]'(by rw [length_netComp]; exact u.hi)).1).1) :=
    congr (getValD gTr (constNat 0)) (fun (u : cN.X) => by simp)
  let gP1 : Gen cN (fun u => valOfNat (Bank.posIdx (idx u.x)
      ((netComp (idx u.x))[u.i]'(by rw [length_netComp]; exact u.hi)).2.1).1) :=
    congr (getValD gTr (constNat 1)) (fun (u : cN.X) => by simp)
  let gP2 : Gen cN (fun u => valOfNat (Bank.posIdx (idx u.x)
      ((netComp (idx u.x))[u.i]'(by rw [length_netComp]; exact u.hi)).2.2).1) :=
    congr (getValD gTr (constNat 2)) (fun (u : cN.X) => by simp)
  let gTop := congr
    (tabulate (Γ := Γ) (fun z => idx z * 2 ^ idx z)
      (fun z j =>
        let s := (netComp (idx z))[j.1]'(by rw [length_netComp]; exact j.2)
        Val.arr [valOfNat (2 ^ idx z + (eSwI (idx z) s.1).1),
                 valOfNat (2 * (Bank.posIdx (idx z) s.2.1).1),
                 valOfNat (2 * (Bank.posIdx (idx z) s.2.2).1)])
      gNetLen hNetI
      (arr3 (addNat (liftFin gPowI) gS) (mulNat (constNat 2) gP1) (mulNat (constNat 2) gP2)))
    (fun z => by
      rw [valOfFinVec_id_left]
      congr 1; apply List.ext_getElem
      · simp [length_netComp]
      · intro j hj1 hj2
        simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply,
          eSwI_top_val, posIdx_pr_val, Bool.false_eq_true, ↓reduceIte, add_zero])
  let gBot := congr
    (tabulate (Γ := Γ) (fun z => idx z * 2 ^ idx z)
      (fun z j =>
        let s := (netComp (idx z))[j.1]'(by rw [length_netComp]; exact j.2)
        Val.arr [valOfNat (2 ^ idx z + (idx z * 2 ^ idx z + (eSwI (idx z) s.1).1)),
                 valOfNat (2 * (Bank.posIdx (idx z) s.2.1).1 + 1),
                 valOfNat (2 * (Bank.posIdx (idx z) s.2.2).1 + 1)])
      gNetLen hNetI
      (arr3 (addNat (liftFin gPowI) (addNat (liftFin gNetLen) gS))
        (addNat (mulNat (constNat 2) gP1) (constNat 1))
        (addNat (mulNat (constNat 2) gP2) (constNat 1))))
    (fun z => by
      rw [valOfFinVec_id_left]
      congr 1; apply List.ext_getElem
      · simp [length_netComp]
      · intro j hj1 hj2
        simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply,
          eSwI_bot_val, posIdx_pr_val, ↓reduceIte])
  pair gTop gBot

/-- Helper: one step `i ↦ i + 1` of the `netComp` scan. -/
private def emitNetScanStep {Γ : GenCtx} {k : Γ.X → ℕ}
    (hK : Small Γ k) (hPowK : Small Γ (fun x => 2 ^ k x))
    (hStateSmall : ∃ c, ∀ x i, i ≤ k x → (netScanVal i).bitLen ≤ polyBd c (Γ.size x)) :
    Gen (scanStepCtx Γ k (fun _ i => netScanVal i) hK hStateSmall) (fun z => netScanVal (z.i + 1)) :=
  let sc := scanStepCtx Γ k (fun _ i => netScanVal i) hK hStateSmall
  have hPowI : Small sc (fun z => 2 ^ z.i) := by
    rcases hPowK with ⟨c, hc⟩
    exact ⟨c, fun z => le_trans (Nat.pow_le_pow_right (by omega) (le_of_lt z.hi)) (hc z.x)⟩
  have hNetI : Small sc (fun z => z.i * 2 ^ z.i) := by
    have hI : Small sc (fun z => z.i) := by
      rcases hK with ⟨c, hc⟩
      exact ⟨c, fun z => le_trans (le_of_lt z.hi) (hc z.x)⟩
    exact Small.mul hI hPowI
  let gAllPos : Gen sc (fun z => Val.arr ((allBits z.i).map fun v => valOfNat (Bank.posIdx z.i v).1)) :=
    fst scanState
  let gNetT : Gen sc (fun z => Val.arr ((netComp z.i).map fun s =>
      Val.arr [valOfNat (eSwI z.i s.1).1, valOfNat (Bank.posIdx z.i s.2.1).1,
               valOfNat (Bank.posIdx z.i s.2.2).1])) :=
    snd scanState
  let gPowI : Gen sc (fun z => valOfNat (2 ^ z.i)) :=
    congr (lenArr gAllPos) (fun z => by simp [length_allBits])
  let gNetLen : Gen sc (fun z => valOfNat (z.i * 2 ^ z.i)) :=
    congr (lenArr gNetT) (fun z => by simp [length_netComp])
  let gAllPos' := emitNetStepAllPos gAllPos gPowI hPowI
  let gIO := emitNetStepInpOut gAllPos gPowI gNetLen hPowI
  let gTB := emitNetStepTopBot gNetT gPowI gNetLen hNetI
  let gNet' : Gen sc (fun z => Val.arr ((netComp (z.i + 1)).map fun s =>
      Val.arr [valOfNat (eSwI (z.i + 1) s.1).1, valOfNat (Bank.posIdx (z.i + 1) s.2.1).1,
               valOfNat (Bank.posIdx (z.i + 1) s.2.2).1])) :=
    congr (appendArrB (appendArrB (appendArrB (fst gIO) (fst gTB)) (snd gTB)) (snd gIO))
      (fun z => by
        conv_rhs => unfold netComp
        simp only [List.map_append, List.append_assoc])
  pair gAllPos' gNet'

/-- Emit the flat triple list `(netComp (k x)).map fun s => [eSwI s.1, posIdx s.2.1, posIdx s.2.2]`. -/
def emitNetComp {Γ : GenCtx} {k : Γ.X → ℕ}
    (gK : Gen Γ (fun x => valOfNat (k x)))
    (hPowK : Small Γ (fun x => 2 ^ k x)) :
    Gen Γ (fun x => Val.arr ((netComp (k x)).map fun s =>
      Val.arr [valOfNat (eSwI (k x) s.1).1, valOfNat (Bank.posIdx (k x) s.2.1).1,
               valOfNat (Bank.posIdx (k x) s.2.2).1])) :=
  have hK : Small Γ k := Small.mono hPowK (fun x => le_of_lt Nat.lt_two_pow_self)
  have hStateSmall : ∃ c, ∀ x i, i ≤ k x → (netScanVal i).bitLen ≤ polyBd c (Γ.size x) := by
    have hbd : Small Γ (fun x => 20 * (k x + 1) * (k x + 2) * 2 ^ k x + 20) :=
      Small.add
        (Small.mul
          (Small.mul (Small.of_le_mul 20 (Small.add hK (Small.const 1)) (fun _ => le_rfl))
            (Small.add hK (Small.const 2)))
          hPowK)
        (Small.const 20)
    rcases hbd with ⟨c, hc⟩
    refine ⟨c, fun x i hi => le_trans (bitLen_netScanVal_le i) (le_trans ?_ (hc x))⟩
    have hp : 2 ^ i ≤ 2 ^ k x := Nat.pow_le_pow_right (by omega) hi
    have h1 : 20 * (i + 1) * (i + 2) ≤ 20 * (k x + 1) * (k x + 2) := by
      have ha : 20 * (i + 1) ≤ 20 * (k x + 1) := by omega
      have hb : i + 2 ≤ k x + 2 := by omega
      exact Nat.mul_le_mul ha hb
    have h2 := Nat.mul_le_mul h1 hp
    exact Nat.add_le_add_right h2 20
  let gScan : Gen Γ (fun x => netScanVal (k x)) :=
    scan k (fun _ i => netScanVal i) gK hK
      (congr (pair (arr1 (constNat 0)) emptyArr) (fun _ => by
        simp [netScanVal, allBits, netComp, Bank.posIdx]))
      hStateSmall
      (emitNetScanStep hK hPowK hStateSmall)
  snd gScan

/-- Emit `gateListValOf (w x) (netGComp (q := q x) (rt x))` for any router `rt`. -/
def emitNetGComp {Γ : GenCtx} {R h q : Γ.X → ℕ}
    {rt : ∀ x, Bank.Router (R x) (h x)}
    {w : ∀ x, Bank.RtW (R x) (h x) (q x) (rt x).k → ℕ}
    (gK : Gen Γ (fun x => valOfNat (rt x).k))
    (gSwW : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((rt x).k * 2 ^ (rt x).k) =>
        valOfNat (w x (.sw ((eSwI (rt x).k).symm idx)))) _root_.id))
    (gMidW : Gen Γ (fun x =>
      valOfFinVec (fun p : Fin (2 ^ (rt x).k) =>
        valOfNat (w x (.mid ((Bank.posIdx (rt x).k).symm p)))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (netGComp (q := q x) (rt x))) :=
  have hPowK : Small Γ (fun x => 2 ^ (rt x).k) := small_len_valOfFinVec gMidW
  have hNetLen : Small Γ (fun x => (rt x).k * 2 ^ (rt x).k) := small_len_valOfFinVec gSwW
  let gNet := emitNetComp gK hPowK
  bind gNet <|
    let bc := bindCtx Γ gNet.small
    let vNet : Gen bc (fun x => Val.arr ((netComp (rt x).k).map fun s =>
        Val.arr [valOfNat (eSwI (rt x).k s.1).1, valOfNat (Bank.posIdx (rt x).k s.2.1).1,
                 valOfNat (Bank.posIdx (rt x).k s.2.2).1])) :=
      bindVal (hf₁ := gNet.small)
    let gLen : Gen bc (fun x => valOfNat ((rt x).k * 2 ^ (rt x).k)) :=
      congr (lenArr vNet) (fun x => by simp [length_netComp])
    let cN := finArgCtx bc (fun x => (rt x).k * 2 ^ (rt x).k) hNetLen
    congr
      (flatMapArr (Γ := bc) (fun x => (rt x).k * 2 ^ (rt x).k)
        (fun x idx =>
          let s := (netComp (rt x).k)[idx.1]'(by rw [length_netComp]; exact idx.2)
          (Bank.fred (.sw s.1) (.mid s.2.1) (.mid s.2.2)).map (gateValOf (w x)))
        gLen hNetLen
        (let gTr := getArr (liftFin vNet) finIdx (fun (u : cN.X) => by
           rw [List.length_map, length_netComp]; exact u.hi)
         let gSIdx : Gen cN (fun u => valOfNat (eSwI (rt u.x).k
             ((netComp (rt u.x).k)[u.i]'(by rw [length_netComp]; exact u.hi)).1).1) :=
           congr (getValD gTr (constNat 0)) (fun (u : cN.X) => by simp)
         let gP1Idx : Gen cN (fun u => valOfNat (Bank.posIdx (rt u.x).k
             ((netComp (rt u.x).k)[u.i]'(by rw [length_netComp]; exact u.hi)).2.1).1) :=
           congr (getValD gTr (constNat 1)) (fun (u : cN.X) => by simp)
         let gP2Idx : Gen cN (fun u => valOfNat (Bank.posIdx (rt u.x).k
             ((netComp (rt u.x).k)[u.i]'(by rw [length_netComp]; exact u.hi)).2.2).1) :=
           congr (getValD gTr (constNat 2)) (fun (u : cN.X) => by simp)
         let gC : Gen cN (fun u => valOfNat (w u.x (.sw ((netComp (rt u.x).k)[u.i]'(by rw [length_netComp]; exact u.hi)).1))) :=
           congr (getFinVec (Γ := cN) (liftFin (liftBind gSwW)) gSIdx (fun (u : cN.X) => (eSwI _ _).2))
             (fun (u : cN.X) => by simp only [id_eq, Fin.eta, Equiv.symm_apply_apply])
         let gA : Gen cN (fun u => valOfNat (w u.x (.mid ((netComp (rt u.x).k)[u.i]'(by rw [length_netComp]; exact u.hi)).2.1))) :=
           congr (getFinVec (Γ := cN) (liftFin (liftBind gMidW)) gP1Idx (fun (u : cN.X) => (Bank.posIdx _ _).2))
             (fun (u : cN.X) => by simp only [id_eq, Fin.eta, Equiv.symm_apply_apply])
         let gB : Gen cN (fun u => valOfNat (w u.x (.mid ((netComp (rt u.x).k)[u.i]'(by rw [length_netComp]; exact u.hi)).2.2))) :=
           congr (getFinVec (Γ := cN) (liftFin (liftBind gMidW)) gP2Idx (fun (u : cN.X) => (Bank.posIdx _ _).2))
             (fun (u : cN.X) => by simp only [id_eq, Fin.eta, Equiv.symm_apply_apply])
         fred (Γ := cN) (w := fun (u : cN.X) => w u.x) gC gA gB))
      (fun (x : bc.X) => by
        unfold netGComp gateListValOf valOfList
        congr 1
        rw [List.map_flatMap]
        have hof : List.ofFn (fun idx : Fin ((rt x).k * 2 ^ (rt x).k) =>
            (netComp (rt x).k)[idx.1]'(by rw [length_netComp]; exact idx.2)) = netComp (rt x).k := by
          apply List.ext_getElem
          · simp [length_netComp]
          · intro i _ _; simp
        conv_rhs => rw [← hof]
        rw [List.ofFn_eq_map, List.flatMap_map])

/-- Emit `gateListValOf (w x) (routeComp (q := q x) (rt x))` given `gNbr` mapping `(r, l)` to
`(Bank.posIdx (rt x).k ((rt x).nbr r l)).1`. -/
def emitRouteComp {Γ : GenCtx} {R h q : Γ.X → ℕ}
    {rt : ∀ x, Bank.Router (R x) (h x)}
    {w : ∀ x, Bank.RtW (R x) (h x) (q x) (rt x).k → ℕ}
    (gR : Gen Γ (fun x => valOfNat (R x)))
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gK : Gen Γ (fun x => valOfNat (rt x).k))
    (hR : Small Γ R) (hH : Small Γ h) (hQ : Small Γ q)
    (gBankW : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (R x * q x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (.bank p.1 p.2))) _root_.id))
    (gSrcW : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (h x * q x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (.src p.1 p.2))) _root_.id))
    (gMidW : Gen Γ (fun x =>
      valOfFinVec (fun p : Fin (2 ^ (rt x).k) =>
        valOfNat (w x (.mid ((Bank.posIdx (rt x).k).symm p)))) _root_.id))
    (gSwW : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((rt x).k * 2 ^ (rt x).k) =>
        valOfNat (w x (.sw ((eSwI (rt x).k).symm idx)))) _root_.id))
    (gEnW : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (R x * 3) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (.en p.1 p.2))) _root_.id))
    (gNbrIdx : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (R x * 3) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (Bank.posIdx (rt x).k ((rt x).nbr p.1 p.2)).1) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (routeComp (q := q x) (rt x))) :=
  let gNetG := emitNetGComp gK gSwW gMidW
  bind gNetG <|
    let bc := bindCtx Γ gNetG.small
    let vNet : Gen bc (fun x => gateListValOf (w x) (netGComp (q := q x) (rt x))) :=
      bindVal (hf₁ := gNetG.small)
    let vNetRev : Gen bc (fun x => gateListValOf (w x) (netGComp (q := q x) (rt x)).reverse) :=
      congr (reverseArr vNet) (fun x => arr_reverse_gateListValOf (w x) _)
    congr
      (flatMapArr (Γ := bc) q
        (fun x b => (planeGComp (q := q x) (rt x) b).map (gateValOf (w x)))
        (liftBind gQ) hQ
        (let cQ := finArgCtx bc q hQ
         have hHcQ : Small cQ (fun u => h u.x) := small_liftFin (Γ := bc) hQ (small_liftBind hH)
         have hRcQ : Small cQ (fun u => R u.x) := small_liftFin (Γ := bc) hQ (small_liftBind hR)
         let cH := finArgCtx cQ (fun u => h u.x) hHcQ
         let cR := finArgCtx cQ (fun u => R u.x) hRcQ
         let gCpG : Gen cQ (fun u => gateListValOf (w u.x) (cpGComp (q := q u.x) (rt u.x) ⟨u.i, u.hi⟩)) :=
           congr
             (tabulate (Γ := cQ) (fun u => h u.x)
               (fun u j => gateValOf (w u.x) (Gate.cnot (.src j ⟨u.i, u.hi⟩) (.mid ((rt u.x).src0 j))))
               (liftFin (liftBind gH)) hHcQ
               (let gSrcIdx := addNat (mulNat finIdx (liftFin (liftFin (liftBind gQ)))) (liftFin finIdx)
                let gSrc := getFinVec (Γ := cH) (liftFin (liftFin (liftBind gSrcW))) gSrcIdx (fun (v : cH.X) => by
                  have hm := Nat.mul_le_mul_right (q v.x.x) v.hi
                  rw [Nat.succ_mul] at hm; have := v.x.hi; omega)
                let gMid := getFinVec (Γ := cH) (liftFin (liftFin (liftBind gMidW))) finIdx
                  (fun (v : cH.X) => lt_of_lt_of_le v.hi (rt v.x.x).hh)
                congr (gateCnot gSrc gMid) (fun (v : cH.X) => by
                  have hlt : v.i * q v.x.x + v.x.i < h v.x.x * q v.x.x := by
                    have hm := Nat.mul_le_mul_right (q v.x.x) v.hi
                    rw [Nat.succ_mul] at hm; have := v.x.hi; omega
                  have hp : (⟨v.i * q v.x.x + v.x.i, hlt⟩ : Fin (h v.x.x * q v.x.x)) =
                      finProdFinEquiv (⟨v.i, v.hi⟩, ⟨v.x.i, v.x.hi⟩) := by
                    apply Fin.ext; simp [finProdFinEquiv_apply_val]; ring
                  have hsrc0 : (Bank.posIdx (rt v.x.x).k).symm ⟨v.i, lt_of_lt_of_le v.hi (rt v.x.x).hh⟩ =
                      (rt v.x.x).src0 ⟨v.i, v.hi⟩ := rfl
                  dsimp only [_root_.id]
                  simp only [hp, Equiv.symm_apply_apply, hsrc0])))
             (fun u => by
               rw [valOfFinVec_id_left]
               unfold cpGComp gateListValOf valOfList
               rw [List.ofFn_eq_map, List.map_map]; rfl)
         let gLkT : Gen cQ (fun u =>
             gateListValOf (w u.x) (((rt u.x).lkT (q := q u.x) ⟨u.i, u.hi⟩).map Circ.tofOf)) :=
           congr
             (flatMapArr (Γ := cQ) (fun u => R u.x)
               (fun u r =>
                 (([0, 1, 2] : List (Fin 3)).map fun l =>
                   Gate.toffoli (.en r l) (.mid ((rt u.x).nbr r l)) (.bank r ⟨u.i, u.hi⟩)).map
                   (gateValOf (w u.x)))
               (liftFin (liftBind gR)) hRcQ
               (let gBankIdx := addNat (mulNat finIdx (liftFin (liftFin (liftBind gQ)))) (liftFin finIdx)
                let gBk := getFinVec (Γ := cR) (liftFin (liftFin (liftBind gBankW))) gBankIdx (fun (v : cR.X) => by
                  have hm := Nat.mul_le_mul_right (q v.x.x) v.hi
                  rw [Nat.succ_mul] at hm; have := v.x.hi; omega)
                let mkL (l : Fin 3) : Gen cR (fun v =>
                    gateValOf (w v.x.x) (Gate.toffoli (.en ⟨v.i, v.hi⟩ l)
                      (.mid ((rt v.x.x).nbr ⟨v.i, v.hi⟩ l)) (.bank ⟨v.i, v.hi⟩ ⟨v.x.i, v.x.hi⟩))) :=
                  let gRLIdx := addNat (mulNat (constNat 3) finIdx) (constNat l.1)
                  have hlt3 : ∀ v : cR.X, 3 * v.i + l.1 < R v.x.x * 3 := fun v => by
                    have := v.hi; have := l.2; omega
                  let gEn := getFinVec (Γ := cR) (liftFin (liftFin (liftBind gEnW))) gRLIdx hlt3
                  let gNbI : Gen cR (fun v => valOfNat (Bank.posIdx (rt v.x.x).k
                      ((rt v.x.x).nbr ⟨v.i, v.hi⟩ l)).1) :=
                    congr (getFinVec (Γ := cR) (liftFin (liftFin (liftBind gNbrIdx))) gRLIdx hlt3) (fun (v : cR.X) => by
                      have hp : (⟨3 * v.i + l.1, hlt3 v⟩ : Fin (R v.x.x * 3)) =
                          finProdFinEquiv (⟨v.i, v.hi⟩, l) := by
                        apply Fin.ext; simp [finProdFinEquiv_apply_val]; ring
                      simp only [id_eq, hp, Equiv.symm_apply_apply])
                  let gMid := getFinVec (Γ := cR) (liftFin (liftFin (liftBind gMidW))) gNbI
                    (fun (v : cR.X) => (Bank.posIdx _ _).2)
                  congr (gateTof gEn gMid gBk) (fun (v : cR.X) => by
                    have hltB : v.i * q v.x.x + v.x.i < R v.x.x * q v.x.x := by
                      have hm := Nat.mul_le_mul_right (q v.x.x) v.hi
                      rw [Nat.succ_mul] at hm; have := v.x.hi; omega
                    have hpB : (⟨v.i * q v.x.x + v.x.i, hltB⟩ : Fin (R v.x.x * q v.x.x)) =
                        finProdFinEquiv (⟨v.i, v.hi⟩, ⟨v.x.i, v.x.hi⟩) := by
                      apply Fin.ext; simp [finProdFinEquiv_apply_val]; ring
                    have hpE : (⟨3 * v.i + l.1, hlt3 v⟩ : Fin (R v.x.x * 3)) =
                        finProdFinEquiv (⟨v.i, v.hi⟩, l) := by
                      apply Fin.ext; simp [finProdFinEquiv_apply_val]; ring
                    dsimp only [_root_.id]
                    simp only [hpB, hpE, Equiv.symm_apply_apply, Fin.eta])
                congr (arr3 (mkL 0) (mkL 1) (mkL 2)) (fun _ => rfl)))
             (fun u => by
               unfold Bank.Router.lkT gateListValOf valOfList
               congr 1
               rw [List.map_flatMap, List.map_flatMap]
               refine List.flatMap_congr fun r _ => ?_
               simp [Circ.tofOf])
         bind gCpG <|
           let vCp := bindVal (hf₁ := gCpG.small)
           congr
             (appendArrB
               (appendArrB
                 (appendArrB (appendArrB vCp (liftBind (liftFin vNet))) (liftBind gLkT))
                 (liftBind (liftFin vNetRev)))
               vCp)
             (fun u => by
               unfold planeGComp
               simp only [gateListValOf, valOfList, List.map_append, List.append_assoc])))
      (fun x => by
        unfold routeComp gateListValOf valOfList
        rw [List.map_flatMap])

/-! ### Part 3.4: Loads and Batch Preparation (`emitLoadsCompOneTile`, `emitBatchPreComp`) -/

private lemma srcA_oneTileC {H w M R K ng : ℕ} (hw : 0 < w) (t : Fin H) (i : Fin w) :
    Bank.BatchW.srcA (M := M) (R := R) (K := K) (ng := ng) (oneTileC H w hw) t i =
      [Bank.BatchW.portA t i] := by
  unfold Bank.BatchW.srcA oneTileC
  simp [i.isLt]

private lemma srcB_oneTileC {H w M R K ng : ℕ} (hw : 0 < w) (t : Fin H) (j : Fin w) :
    Bank.BatchW.srcB (M := M) (R := R) (K := K) (ng := ng) (oneTileC H w hw) t j =
      [Bank.BatchW.portB t j] := by
  unfold Bank.BatchW.srcB oneTileC
  simp [j.isLt]

/-- Emit `gateListValOf (w x) (loadsComp (oneTileC (h x) (qt x) (hqt x)) ...)` for a
one-tile-per-event template with flattened switch and enable tables. -/
def emitLoadsCompOneTile {Γ : GenCtx} {M R qt h K k : Γ.X → ℕ}
    (hqt : ∀ x, 0 < qt x)
    {swLIdx swRIdx : ∀ x, Fin (M x) → Fin (k x * 2 ^ k x) → Bool}
    {enL enR : ∀ x, Fin (M x) → Fin (R x) → Fin 3 → Bool}
    {w : ∀ x, Bank.BatchW (h x) (fun _ => qt x) (M x) (R x) (qt x) (h x) (K x)
        (Bank.BatchW.ancN (k x) (R x)) → ℕ}
    (gM : Gen Γ (fun x => valOfNat (M x)))
    (gR : Gen Γ (fun x => valOfNat (R x)))
    (gQt : Gen Γ (fun x => valOfNat (qt x)))
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (gK : Gen Γ (fun x => valOfNat (k x)))
    (hM : Small Γ M) (hR : Small Γ R) (hQt : Small Γ qt) (hH : Small Γ h)
    (hPowK : Small Γ (fun x => 2 ^ k x))
    (gPortA : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (h x * qt x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (.portA p.1 p.2))) _root_.id))
    (gPortB : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (h x * qt x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (.portB p.1 p.2))) _root_.id))
    (gInd : Gen Γ (fun x =>
      valOfFinVec (fun a : Fin (M x) => valOfNat (w x (.ind a))) _root_.id))
    (gTA : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (h x * qt x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (.tA p.1 p.2))) _root_.id))
    (gTB : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (h x * qt x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (.tB p.1 p.2))) _root_.id))
    (gAnc : Gen Γ (fun x =>
      valOfFinVec (fun g : Fin (Bank.BatchW.ancN (k x) (R x)) => valOfNat (w x (.anc g))) _root_.id))
    (gSwL : Gen Γ (fun x =>
      valOfFinVec (fun a => valOfBits (swLIdx x a)) _root_.id))
    (gSwR : Gen Γ (fun x =>
      valOfFinVec (fun a => valOfBits (swRIdx x a)) _root_.id))
    (gEnL : Gen Γ (fun x =>
      valOfFinVec (fun a => valOfFinVec (fun r => valOfBits (enL x a r)) _root_.id) _root_.id))
    (gEnR : Gen Γ (fun x =>
      valOfFinVec (fun a => valOfFinVec (fun r => valOfBits (enR x a r)) _root_.id) _root_.id)) :
    Gen Γ (fun x =>
      gateListValOf (w x) (loadsComp (K := K x) (oneTileC (h x) (qt x) (hqt x))
        (fun a => swOfIdx (k x) (swLIdx x a)) (fun a => swOfIdx (k x) (swRIdx x a))
        (enL x) (enR x))) :=
  have hK : Small Γ k := Small.mono hPowK (fun x => le_of_lt Nat.lt_two_pow_self)
  have hHQt : Small Γ (fun x => h x * qt x) := Small.mul hH hQt
  have hK2K : Small Γ (fun x => k x * 2 ^ k x) := Small.mul hK hPowK
  have hAncN : Small Γ (fun x => Bank.BatchW.ancN (k x) (R x)) :=
    Small.add hPowK (Small.of_le_mul 2 (Small.add hK2K (Small.of_le_mul 3 hR (fun _ => le_rfl))) (fun _ => le_rfl))
  let gHQt := mulNat gH gQt
  let gPowK : Gen Γ (fun x => valOfNat (2 ^ k x)) :=
    congr (shiftLNat (constNat 1) gK hK) (fun x => by simp)
  let gK2K := mulNat gK gPowK
  let gSide := addNat gK2K (mulNat (constNat 3) gR)
  let gAncN : Gen Γ (fun x => valOfNat (Bank.BatchW.ancN (k x) (R x))) :=
    congr (addNat gPowK (mulNat (constNat 2) gSide)) (fun _ => rfl)
  let gLoadA := tabulate (fun x => h x * qt x)
    (fun x idx =>
      let p := finProdFinEquiv.symm idx
      gateValOf (w x) (Gate.cnot (.portA p.1 p.2) (.tA p.1 p.2)))
    gHQt hHQt
    (gateCnot (getFinVec (liftFin gPortA) finIdx (fun u => u.hi))
      (getFinVec (liftFin gTA) finIdx (fun u => u.hi)))
  let gLoadB := tabulate (fun x => h x * qt x)
    (fun x idx =>
      let p := finProdFinEquiv.symm idx
      gateValOf (w x) (Gate.cnot (.portB p.1 p.2) (.tB p.1 p.2)))
    gHQt hHQt
    (gateCnot (getFinVec (liftFin gPortB) finIdx (fun u => u.hi))
      (getFinVec (liftFin gTB) finIdx (fun u => u.hi)))
  let gLoadAnc := flatMapArr (fun x => Bank.BatchW.ancN (k x) (R x))
    (fun x g =>
      ((srcAncOf (H := h x) (w := fun _ => qt x) (q := qt x) (h := h x) (K := K x)
        (fun a => swOfIdx (k x) (swLIdx x a)) (fun a => swOfIdx (k x) (swRIdx x a))
        (enL x) (enR x) g).map fun c => Gate.cnot c (.anc g)).map (gateValOf (w x)))
    gAncN hAncN
    (let cG := finArgCtx Γ (fun x => Bank.BatchW.ancN (k x) (R x)) hAncN
     have hMcG : Small cG (fun u => M u.x) := small_liftFin hAncN hM
     let gWTarget := getFinVec (liftFin gAnc) finIdx (fun u => u.hi)
     let gPowK' := liftFin gPowK
     let gK2K' := liftFin gK2K
     let gSide' := liftFin gSide
     let gOffR := addNat gPowK' gSide'
     -- Helper: for each alternative a : Fin M, emit [Gate.cnot (ind a) (anc g)] iff ancSetOf ... = true
     congr
       (flatMapArr (Γ := cG) (fun u => M u.x)
         (fun u a =>
           if ancSetOf (fun a => swOfIdx (k u.x) (swLIdx u.x a))
               (fun a => swOfIdx (k u.x) (swRIdx u.x a))
               (enL u.x) (enR u.x) a ((ancEC (k u.x) (R u.x)).symm ⟨u.i, u.hi⟩) then
             [gateValOf (w u.x) (Gate.cnot (.ind a) (.anc ⟨u.i, u.hi⟩))]
           else [])
         (liftFin gM) hMcG
         (let cA := finArgCtx cG (fun u => M u.x) hMcG
          let gG := liftFin finIdx
          let gPK := liftFin gPowK'
          let gKK := liftFin gK2K'
          let gOR := liftFin gOffR
          -- Compute the boolean ancSetOf a ((ancEC k R).symm g) by range check on g
          let gBit : Gen cA (fun v =>
              valOfBool (ancSetOf (fun a => swOfIdx (k v.x.x) (swLIdx v.x.x a))
                (fun a => swOfIdx (k v.x.x) (swRIdx v.x.x a))
                (enL v.x.x) (enR v.x.x) ⟨v.i, v.hi⟩
                ((ancEC (k v.x.x) (R v.x.x)).symm ⟨v.x.i, v.x.hi⟩))) :=
            let sMidT := subCtx cA (fun v => decide (v.x.i < 2 ^ k v.x.x) = true)
            let sMidF := subCtx cA (fun v => decide (v.x.i < 2 ^ k v.x.x) = false)
            let sLeft := subCtx sMidF (fun z => decide (z.1.x.i < 2 ^ k z.1.x.x + (k z.1.x.x * 2 ^ k z.1.x.x + 3 * R z.1.x.x)) = true)
            let sRight := subCtx sMidF (fun z => decide (z.1.x.i < 2 ^ k z.1.x.x + (k z.1.x.x * 2 ^ k z.1.x.x + 3 * R z.1.x.x)) = false)
            let sSwL := subCtx sLeft (fun z => decide (z.1.1.x.i < 2 ^ k z.1.1.x.x + k z.1.1.x.x * 2 ^ k z.1.1.x.x) = true)
            let sEnL := subCtx sLeft (fun z => decide (z.1.1.x.i < 2 ^ k z.1.1.x.x + k z.1.1.x.x * 2 ^ k z.1.1.x.x) = false)
            let sSwR := subCtx sRight (fun z => decide (z.1.1.x.i < 2 ^ k z.1.1.x.x + (k z.1.1.x.x * 2 ^ k z.1.1.x.x + 3 * R z.1.1.x.x) + k z.1.1.x.x * 2 ^ k z.1.1.x.x) = true)
            let sEnR := subCtx sRight (fun z => decide (z.1.1.x.i < 2 ^ k z.1.1.x.x + (k z.1.1.x.x * 2 ^ k z.1.1.x.x + 3 * R z.1.1.x.x) + k z.1.1.x.x * 2 ^ k z.1.1.x.x) = false)
            iteDep (Γ := cA) (c := fun v => decide (v.x.i < 2 ^ k v.x.x))
              (ltNat gG gPK)
              (congr (constBool false) (fun (z : sMidT.X) => by
                have hlt : z.1.x.i < 2 ^ k z.1.x.x := of_decide_eq_true z.2
                have heq : (ancEC (k z.1.x.x) (R z.1.x.x)).symm ⟨z.1.x.i, z.1.x.hi⟩ =
                    .inl ((Bank.posIdx (k z.1.x.x)).symm ⟨z.1.x.i, hlt⟩) := by
                  apply (ancEC _ _).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
                  rw [ancEC_mid_val, Equiv.apply_symm_apply]
                simp [heq, ancSetOf]))
              (iteDep (Γ := sMidF) (c := fun z => decide (z.1.x.i < 2 ^ k z.1.x.x + (k z.1.x.x * 2 ^ k z.1.x.x + 3 * R z.1.x.x)))
                (ltNat (liftSub gG) (liftSub gOR))
                (iteDep (Γ := sLeft) (c := fun z => decide (z.1.1.x.i < 2 ^ k z.1.1.x.x + k z.1.1.x.x * 2 ^ k z.1.1.x.x))
                  (ltNat (liftSub (liftSub gG)) (addNat (liftSub (liftSub gPK)) (liftSub (liftSub gKK))))
                  (let gRow := getValD (liftSub (liftSub (liftSub (liftFin (liftFin gSwL))))) (liftSub (liftSub (liftSub finIdx)))
                   let gIdx := subNat (liftSub (liftSub (liftSub gG))) (liftSub (liftSub (liftSub gPK)))
                   congr (getValD gRow gIdx) (fun (z : sSwL.X) => by
                     have hge : ¬ z.1.1.1.x.i < 2 ^ k z.1.1.1.x.x := of_decide_eq_false z.1.1.2
                     have hlt : z.1.1.1.x.i < 2 ^ k z.1.1.1.x.x + k z.1.1.1.x.x * 2 ^ k z.1.1.1.x.x :=
                       of_decide_eq_true z.2
                     have hs : z.1.1.1.x.i - 2 ^ k z.1.1.1.x.x < k z.1.1.1.x.x * 2 ^ k z.1.1.1.x.x := by omega
                     have heq : (ancEC (k z.1.1.1.x.x) (R z.1.1.1.x.x)).symm ⟨z.1.1.1.x.i, z.1.1.1.x.hi⟩ =
                         .inr (.inl (.inl ((eSwI (k z.1.1.1.x.x)).symm ⟨z.1.1.1.x.i - 2 ^ k z.1.1.1.x.x, hs⟩))) := by
                       apply (ancEC _ _).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
                       rw [ancEC_swL_val, Equiv.apply_symm_apply]; dsimp; omega
                     rw [valGetD_valOfFinVec _ _ _ z.1.1.1.hi, valGetD_valOfBits _ _ hs]
                     simp [heq, ancSetOf, swOfIdx, Equiv.apply_symm_apply]))
                  (let gRow := getValD (liftSub (liftSub (liftSub (liftFin (liftFin gEnL))))) (liftSub (liftSub (liftSub finIdx)))
                   let gOff := subNat (liftSub (liftSub (liftSub gG))) (addNat (liftSub (liftSub (liftSub gPK))) (liftSub (liftSub (liftSub gKK))))
                   congr (getValD (getValD gRow (divNat gOff (constNat 3))) (modNat gOff (constNat 3))) (fun (z : sEnL.X) => by
                     have hge1 : ¬ z.1.1.1.x.i < 2 ^ k z.1.1.1.x.x := of_decide_eq_false z.1.1.2
                     have hlt1 : z.1.1.1.x.i < 2 ^ k z.1.1.1.x.x + (k z.1.1.1.x.x * 2 ^ k z.1.1.1.x.x + 3 * R z.1.1.1.x.x) :=
                       of_decide_eq_true z.1.2
                     have hge2 : ¬ z.1.1.1.x.i < 2 ^ k z.1.1.1.x.x + k z.1.1.1.x.x * 2 ^ k z.1.1.1.x.x :=
                       of_decide_eq_false z.2
                     let off := z.1.1.1.x.i - (2 ^ k z.1.1.1.x.x + k z.1.1.1.x.x * 2 ^ k z.1.1.1.x.x)
                     have hr : off / 3 < R z.1.1.1.x.x := by omega
                     have hl : off % 3 < 3 := Nat.mod_lt _ (by omega)
                     have heq : (ancEC (k z.1.1.1.x.x) (R z.1.1.1.x.x)).symm ⟨z.1.1.1.x.i, z.1.1.1.x.hi⟩ =
                         .inr (.inl (.inr (⟨off / 3, hr⟩, ⟨off % 3, hl⟩))) := by
                       apply (ancEC _ _).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
                       rw [ancEC_enL_val]; dsimp [off]; omega
                     rw [valGetD_valOfFinVec _ _ _ z.1.1.1.hi, valGetD_valOfFinVec _ _ _ hr, valGetD_valOfBits _ _ hl]
                     simp [heq, ancSetOf, off])))
                (iteDep (Γ := sRight) (c := fun z => decide (z.1.1.x.i < 2 ^ k z.1.1.x.x + (k z.1.1.x.x * 2 ^ k z.1.1.x.x + 3 * R z.1.1.x.x) + k z.1.1.x.x * 2 ^ k z.1.1.x.x))
                  (ltNat (liftSub (liftSub gG)) (addNat (liftSub (liftSub gOR)) (liftSub (liftSub gKK))))
                  (let gRow := getValD (liftSub (liftSub (liftSub (liftFin (liftFin gSwR))))) (liftSub (liftSub (liftSub finIdx)))
                   let gIdx := subNat (liftSub (liftSub (liftSub gG))) (liftSub (liftSub (liftSub gOR)))
                   congr (getValD gRow gIdx) (fun (z : sSwR.X) => by
                     have hge : ¬ z.1.1.1.x.i < 2 ^ k z.1.1.1.x.x + (k z.1.1.1.x.x * 2 ^ k z.1.1.1.x.x + 3 * R z.1.1.1.x.x) :=
                       of_decide_eq_false z.1.2
                     have hlt : z.1.1.1.x.i < 2 ^ k z.1.1.1.x.x + (k z.1.1.1.x.x * 2 ^ k z.1.1.1.x.x + 3 * R z.1.1.1.x.x) + k z.1.1.1.x.x * 2 ^ k z.1.1.1.x.x :=
                       of_decide_eq_true z.2
                     have hs : z.1.1.1.x.i - (2 ^ k z.1.1.1.x.x + (k z.1.1.1.x.x * 2 ^ k z.1.1.1.x.x + 3 * R z.1.1.1.x.x)) <
                         k z.1.1.1.x.x * 2 ^ k z.1.1.1.x.x := by omega
                     have heq : (ancEC (k z.1.1.1.x.x) (R z.1.1.1.x.x)).symm ⟨z.1.1.1.x.i, z.1.1.1.x.hi⟩ =
                         .inr (.inr (.inl ((eSwI (k z.1.1.1.x.x)).symm ⟨_, hs⟩))) := by
                       apply (ancEC _ _).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
                       rw [ancEC_swR_val, Equiv.apply_symm_apply]; dsimp; omega
                     rw [valGetD_valOfFinVec _ _ _ z.1.1.1.hi, valGetD_valOfBits _ _ hs]
                     simp [heq, ancSetOf, swOfIdx, Equiv.apply_symm_apply]))
                  (let gRow := getValD (liftSub (liftSub (liftSub (liftFin (liftFin gEnR))))) (liftSub (liftSub (liftSub finIdx)))
                   let gOff := subNat (liftSub (liftSub (liftSub gG))) (addNat (liftSub (liftSub (liftSub gOR))) (liftSub (liftSub (liftSub gKK))))
                   congr (getValD (getValD gRow (divNat gOff (constNat 3))) (modNat gOff (constNat 3))) (fun (z : sEnR.X) => by
                     have hge2 : ¬ z.1.1.1.x.i < 2 ^ k z.1.1.1.x.x + (k z.1.1.1.x.x * 2 ^ k z.1.1.1.x.x + 3 * R z.1.1.1.x.x) + k z.1.1.1.x.x * 2 ^ k z.1.1.1.x.x :=
                       of_decide_eq_false z.2
                     have hltAnc : z.1.1.1.x.i < Bank.BatchW.ancN (k z.1.1.1.x.x) (R z.1.1.1.x.x) := z.1.1.1.x.hi
                     unfold Bank.BatchW.ancN at hltAnc
                     let off := z.1.1.1.x.i - (2 ^ k z.1.1.1.x.x + (k z.1.1.1.x.x * 2 ^ k z.1.1.1.x.x + 3 * R z.1.1.1.x.x) + k z.1.1.1.x.x * 2 ^ k z.1.1.1.x.x)
                     have hr : off / 3 < R z.1.1.1.x.x := by omega
                     have hl : off % 3 < 3 := Nat.mod_lt _ (by omega)
                     have heq : (ancEC (k z.1.1.1.x.x) (R z.1.1.1.x.x)).symm ⟨z.1.1.1.x.i, z.1.1.1.x.hi⟩ =
                         .inr (.inr (.inr (⟨off / 3, hr⟩, ⟨off % 3, hl⟩))) := by
                       apply (ancEC _ _).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
                       rw [ancEC_enR_val]; dsimp [off]; omega
                     rw [valGetD_valOfFinVec _ _ _ z.1.1.1.hi, valGetD_valOfFinVec _ _ _ hr, valGetD_valOfBits _ _ hl]
                     simp [heq, ancSetOf, off]))))
          let gIndW := getFinVec (liftFin (liftFin gInd)) finIdx (fun v => v.hi)
          iteDep (Γ := cA) (c := fun v => ancSetOf (fun a => swOfIdx (k v.x.x) (swLIdx v.x.x a))
              (fun a => swOfIdx (k v.x.x) (swRIdx v.x.x a))
              (enL v.x.x) (enR v.x.x) ⟨v.i, v.hi⟩
              ((ancEC (k v.x.x) (R v.x.x)).symm ⟨v.x.i, v.x.hi⟩))
            gBit
            (congr (arr1 (gateCnot (liftSub gIndW) (liftSub (liftFin gWTarget)))) (fun z => by
              dsimp only [_root_.id]; rw [if_pos z.2]))
            (congr emptyArr (fun z => by
              dsimp only; rw [z.2]; rfl))))
       (fun u => by
         congr 1
         unfold srcAncOf
         have hfilt : ∀ {α β : Type} (p : α → Bool) (f : α → β) (l : List α),
             l.flatMap (fun a => if p a then [f a] else []) = (l.filter p).map f := by
           intro α β p f l
           induction l with
           | nil => rfl
           | cons a t ih =>
               cases h : p a <;> simp [h, ih]
         rw [List.map_map, List.map_map]
         exact hfilt _ (fun a => gateValOf (w u.x) (Gate.cnot (.ind a) (.anc ⟨u.i, u.hi⟩))) (List.finRange (M u.x))))
  congr
    (appendArrB
      (appendArrB (congr gLoadA (fun _ => valOfFinVec_id_left _))
        (congr gLoadB (fun _ => valOfFinVec_id_left _)))
      gLoadAnc)
    (fun x => by
      unfold loadsComp Circ.xorInto activeLoadTargets gateListValOf valOfList
      congr 1
      rw [List.map_flatMap, List.flatMap_append, List.flatMap_append]
      congr 1
      · congr 1
        · rw [List.flatMap_assoc]
          simp only [List.flatMap_map, ctrlsOf, srcA_oneTileC (hqt x), List.map_cons, List.map_nil,
            flatMap_singleton_fn]
          rw [flatMap_finRange_eq_ofFn]
        · rw [List.flatMap_assoc]
          simp only [List.flatMap_map, ctrlsOf, srcB_oneTileC (hqt x), List.map_cons, List.map_nil,
            flatMap_singleton_fn]
          rw [flatMap_finRange_eq_ofFn]
      · rw [List.flatMap_map]; rfl)

/-- Emit `gateListValOf (w x) (preComp (K := K x) (oneTileC (h x) (qt x) (hqt x)) (rt x) ...)`
given wire arrays for `BatchW`, flattened switch/enable tables, and `gNbrIdx`. -/
def emitBatchPreComp {Γ : GenCtx} {M R qt h K : Γ.X → ℕ}
    (hqt : ∀ x, 0 < qt x)
    {rt : ∀ x, Bank.Router (R x) (h x)}
    {swLIdx swRIdx : ∀ x, Fin (M x) → Fin ((rt x).k * 2 ^ (rt x).k) → Bool}
    {enL enR : ∀ x, Fin (M x) → Fin (R x) → Fin 3 → Bool}
    {w : ∀ x, Bank.BatchW (h x) (fun _ => qt x) (M x) (R x) (qt x) (h x) (K x)
        (Bank.BatchW.ancN (rt x).k (R x)) → ℕ}
    (gM : Gen Γ (fun x => valOfNat (M x)))
    (gR : Gen Γ (fun x => valOfNat (R x)))
    (gQt : Gen Γ (fun x => valOfNat (qt x)))
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (gK : Gen Γ (fun x => valOfNat (rt x).k))
    (hM : Small Γ M) (hR : Small Γ R) (hQt : Small Γ qt) (hH : Small Γ h)
    (hPowK : Small Γ (fun x => 2 ^ (rt x).k))
    (gPortA : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (h x * qt x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (.portA p.1 p.2))) _root_.id))
    (gPortB : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (h x * qt x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (.portB p.1 p.2))) _root_.id))
    (gInd : Gen Γ (fun x =>
      valOfFinVec (fun a : Fin (M x) => valOfNat (w x (.ind a))) _root_.id))
    (gTA : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (h x * qt x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (.tA p.1 p.2))) _root_.id))
    (gTB : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (h x * qt x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (.tB p.1 p.2))) _root_.id))
    (gBL : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (R x * qt x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (.bL p.1 p.2))) _root_.id))
    (gBR : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (R x * qt x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (.bR p.1 p.2))) _root_.id))
    (gAnc : Gen Γ (fun x =>
      valOfFinVec (fun g : Fin (Bank.BatchW.ancN (rt x).k (R x)) => valOfNat (w x (.anc g))) _root_.id))
    (gSwL : Gen Γ (fun x =>
      valOfFinVec (fun a => valOfBits (swLIdx x a)) _root_.id))
    (gSwR : Gen Γ (fun x =>
      valOfFinVec (fun a => valOfBits (swRIdx x a)) _root_.id))
    (gEnL : Gen Γ (fun x =>
      valOfFinVec (fun a => valOfFinVec (fun r => valOfBits (enL x a r)) _root_.id) _root_.id))
    (gEnR : Gen Γ (fun x =>
      valOfFinVec (fun a => valOfFinVec (fun r => valOfBits (enR x a r)) _root_.id) _root_.id))
    (gNbrIdx : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (R x * 3) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (Bank.posIdx (rt x).k ((rt x).nbr p.1 p.2)).1) _root_.id)) :
    Gen Γ (fun x =>
      gateListValOf (w x)
        (preComp (K := K x) (oneTileC (h x) (qt x) (hqt x)) (rt x)
          (fun a => swOfIdx (rt x).k (swLIdx x a))
          (fun a => swOfIdx (rt x).k (swRIdx x a)) (enL x) (enR x))) :=
  have hK : Small Γ (fun x => (rt x).k) := Small.mono hPowK (fun x => le_of_lt Nat.lt_two_pow_self)
  have hK2K : Small Γ (fun x => (rt x).k * 2 ^ (rt x).k) := Small.mul hK hPowK
  have hR3 : Small Γ (fun x => R x * 3) := Small.of_le_mul 3 hR (fun _ => by omega)
  let gPowK : Gen Γ (fun x => valOfNat (2 ^ (rt x).k)) :=
    congr (shiftLNat (constNat 1) gK hK) (fun x => by simp)
  let gK2K := mulNat gK gPowK
  let gR3 := mulNat gR (constNat 3)
  let gSide := addNat gK2K gR3
  let gAncArr := congr gAnc (fun x => valOfFinVec_id_eq _)
  let gMidW : Gen Γ (fun x =>
      valOfFinVec (fun p : Fin (2 ^ (rt x).k) =>
        valOfNat (w x (fLC (K := K x) (rt x).k (.mid ((Bank.posIdx (rt x).k).symm p))))) _root_.id) :=
    congr (sliceArr gAncArr (constNat 0) gPowK hPowK
        (fun x => by simp [Bank.BatchW.ancN]))
      (fun x => by
        rw [valOfFinVec_id_eq]; congr 1; apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_ofFn, fLC]
          apply congrArg valOfNat; apply congrArg (w x); apply congrArg Bank.BatchW.anc; apply Fin.ext
          rw [ancEC_mid_val, Equiv.apply_symm_apply]; simp)
  let gSwLW : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((rt x).k * 2 ^ (rt x).k) =>
        valOfNat (w x (fLC (K := K x) (rt x).k (.sw ((eSwI (rt x).k).symm idx))))) _root_.id) :=
    congr (sliceArr gAncArr gPowK gK2K hK2K
        (fun x => by simp only [List.length_ofFn, Bank.BatchW.ancN]; omega))
      (fun x => by
        rw [valOfFinVec_id_eq]; congr 1; apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_ofFn, fLC]
          apply congrArg valOfNat; apply congrArg (w x); apply congrArg Bank.BatchW.anc; apply Fin.ext
          rw [ancEC_swL_val, Equiv.apply_symm_apply])
  let gEnLW : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (R x * 3) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (fLC (K := K x) (rt x).k (.en p.1 p.2)))) _root_.id) :=
    congr (sliceArr gAncArr (addNat gPowK gK2K) gR3 hR3
        (fun x => by simp only [List.length_ofFn, Bank.BatchW.ancN]; omega))
      (fun x => by
        rw [valOfFinVec_id_eq]; congr 1; apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_ofFn, fLC]
          apply congrArg valOfNat; apply congrArg (w x); apply congrArg Bank.BatchW.anc; apply Fin.ext
          rw [ancEC_enL_val]
          have hdm := Nat.div_add_mod i 3
          simp only [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, Fin.val_mk]
          omega)
  let gSwRW : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((rt x).k * 2 ^ (rt x).k) =>
        valOfNat (w x (fRC (K := K x) (rt x).k (.sw ((eSwI (rt x).k).symm idx))))) _root_.id) :=
    congr (sliceArr gAncArr (addNat gPowK gSide) gK2K hK2K
        (fun x => by simp only [List.length_ofFn, Bank.BatchW.ancN]; omega))
      (fun x => by
        rw [valOfFinVec_id_eq]; congr 1; apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_ofFn, fRC]
          apply congrArg valOfNat; apply congrArg (w x); apply congrArg Bank.BatchW.anc; apply Fin.ext
          rw [ancEC_swR_val, Equiv.apply_symm_apply]; dsimp; omega)
  let gEnRW : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (R x * 3) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (fRC (K := K x) (rt x).k (.en p.1 p.2)))) _root_.id) :=
    congr (sliceArr gAncArr (addNat (addNat gPowK gSide) gK2K) gR3 hR3
        (fun x => by simp only [List.length_ofFn, Bank.BatchW.ancN]; omega))
      (fun x => by
        rw [valOfFinVec_id_eq]; congr 1; apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_ofFn, fRC]
          apply congrArg valOfNat; apply congrArg (w x); apply congrArg Bank.BatchW.anc; apply Fin.ext
          rw [ancEC_enR_val]
          have hdm := Nat.div_add_mod i 3
          simp only [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, Fin.val_mk]
          omega)
  let gLoads := emitLoadsCompOneTile hqt gM gR gQt gH gK hM hR hQt hH hPowK
    gPortA gPortB gInd gTA gTB gAnc gSwL gSwR gEnL gEnR
  let gRouteL : Gen Γ (fun x =>
      gateListValOf (w x) ((routeComp (q := qt x) (rt x)).map (Gate.map (fLC (K := K x) (rt x).k)))) :=
    congr
      (emitRouteComp (w := fun x u => w x (fLC (K := K x) (rt x).k u))
        gR gH gQt gK hR hH hQt gBL gTA gMidW gSwLW gEnLW gNbrIdx)
      (fun x => by
        change gateListValOf (w x ∘ fLC (K := K x) (rt x).k) _ = _
        rw [gateListValOf_map])
  let gRouteR : Gen Γ (fun x =>
      gateListValOf (w x) ((routeComp (q := qt x) (rt x)).map (Gate.map (fRC (K := K x) (rt x).k)))) :=
    congr
      (emitRouteComp (w := fun x u => w x (fRC (K := K x) (rt x).k u))
        gR gH gQt gK hR hH hQt gBR gTB gMidW gSwRW gEnRW gNbrIdx)
      (fun x => by
        change gateListValOf (w x ∘ fRC (K := K x) (rt x).k) _ = _
        rw [gateListValOf_map])
  congr (appendArrB (appendArrB gLoads gRouteL) gRouteR)
    (fun x => by unfold preComp; simp only [gateListValOf, valOfList, List.map_append, List.append_assoc])

/-! ### Part 3.5: Supply (`emitSupplyHY`, `emitSupplyFwd`), `emitPackedSupplyDesc`, `emitPackedChildCallDesc` -/

/-- Emit `gateListValOf (w x) (W x).hY`. -/
def emitSupplyHY {Γ : GenCtx} {ι : Γ.X → Type*} [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {L q H wd : Γ.X → ℕ}
    {W : ∀ x, Supply.Wires (ι x) (L x) (q x) (H x) (wd x)}
    (gH : Gen Γ (fun x => valOfNat (H x)))
    (gWd : Gen Γ (fun x => valOfNat (wd x)))
    (hH : Small Γ H) (hWd : Small Γ wd)
    (gYW : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((H x * 3) * (wd x + wd x)) =>
        let p := finProdFinEquiv.symm idx
        let cd := finProdFinEquiv.symm p.1
        valOfNat (w x ((W x).yW cd.1 cd.2 p.2))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (W x).hY) :=
  have hH3 : Small Γ (fun x => H x * 3) := Small.of_le_mul 3 hH (fun _ => by omega)
  have hW2 : Small Γ (fun x => wd x + wd x) := Small.add hWd hWd
  let gH3 := mulNat gH (constNat 3)
  let gW2 := addNat gWd gWd
  congr
    (flatMapArr (fun x => H x * 3)
      (fun x idx =>
        let cd := finProdFinEquiv.symm idx
        (Circ.hReg ((W x).yW cd.1 cd.2)).map (gateValOf (w x)))
      gH3 hH3
      (let cH3 := finArgCtx Γ (fun x => H x * 3) hH3
       let gOff := mulNat finIdx (liftFin gW2)
       let gYWArr := congr (liftFin gYW) (fun u => valOfFinVec_id_eq _)
       let gSlice : Gen cH3 (fun u =>
           valOfFinVec (fun β : Fin (wd u.x + wd u.x) =>
             let cd := finProdFinEquiv.symm ⟨u.i, u.hi⟩
             valOfNat (w u.x ((W u.x).yW cd.1 cd.2 β))) _root_.id) :=
         congr (sliceArr gYWArr gOff (liftFin gW2) (small_liftFin hH3 hW2) (fun u => by
           simp only [List.length_ofFn]
           have hm := Nat.mul_le_mul_right (wd u.x + wd u.x) u.hi
           rw [Nat.succ_mul] at hm; exact hm))
           (fun u => by
             rw [valOfFinVec_id_eq]; congr 1; apply List.ext_getElem
             · simp
             · intro β hβ1 hβ2
               simp only [List.getElem_ofFn]
               have hltP : u.i * (wd u.x + wd u.x) + β < (H u.x * 3) * (wd u.x + wd u.x) := by
                 have hm := Nat.mul_le_mul_right (wd u.x + wd u.x) u.hi
                 rw [Nat.succ_mul] at hm; simp at hβ2; omega
               have hp : (⟨u.i * (wd u.x + wd u.x) + β, hltP⟩ : Fin ((H u.x * 3) * (wd u.x + wd u.x))) =
                   finProdFinEquiv (⟨u.i, u.hi⟩, ⟨β, by simpa using hβ2⟩) := by
                 apply Fin.ext; simp [finProdFinEquiv_apply_val]; ring
               simp only [hp, Equiv.symm_apply_apply])
       hReg (Γ := cH3) (w := fun (u : cH3.X) => w u.x)
         (r := fun (u : cH3.X) => (W u.x).yW (finProdFinEquiv.symm ⟨u.i, u.hi⟩).1
           (finProdFinEquiv.symm ⟨u.i, u.hi⟩).2) gSlice))
    (fun x => by
      unfold Supply.Wires.hY gateListValOf valOfList
      congr 1
      rw [List.map_flatMap]
      change (List.finRange (H x * 3)).flatMap _ =
        ((List.finRange (H x)).flatMap fun c => (List.finRange 3).map fun d => (c, d)).flatMap _
      rw [flatMap_finRange_eq_ofFn, List.ofFn_eq_map, List.flatMap_map])

private lemma ofFn_encFin_symm_eq_encList (q : ℕ) :
    List.ofFn (Supply.encFin q).symm = Parity.encList q := by
  unfold Parity.encList
  have hlen1 : ((List.finRange q).flatMap fun a =>
      (List.finRange q).map fun b => (Sum.inl (a, b) : Fin q × Fin q ⊕ Fin q ⊕ Fin q)).length = q * q := by
    simp
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    have hi_lt : i < q * q + (q + q) := by simpa using hi1
    by_cases h1 : i < q * q
    · rw [List.getElem_append_left (by simp only [List.length_append, hlen1]; omega),
          List.getElem_append_left (by rw [hlen1]; exact h1)]
      have hprod : ((List.finRange q).flatMap fun a =>
          (List.finRange q).map fun b => (Sum.inl (a, b) : Fin q × Fin q ⊕ Fin q ⊕ Fin q)) =
          List.ofFn (fun idx : Fin (q * q) => Sum.inl (finProdFinEquiv.symm idx)) := by
        rw [flatMap_finRange_eq_ofFn]
      have hlt_p : i < (List.ofFn (fun idx : Fin (q * q) =>
          (Sum.inl (finProdFinEquiv.symm idx) : Fin q × Fin q ⊕ Fin q ⊕ Fin q))).length := by
        simp [h1]
      have hget : ((List.finRange q).flatMap fun a =>
          (List.finRange q).map fun b => (Sum.inl (a, b) : Fin q × Fin q ⊕ Fin q ⊕ Fin q))[i]'(by rw [hlen1]; exact h1) =
          Sum.inl (finProdFinEquiv.symm ⟨i, h1⟩) := by
        trans (List.ofFn (fun idx : Fin (q * q) =>
          (Sum.inl (finProdFinEquiv.symm idx) : Fin q × Fin q ⊕ Fin q ⊕ Fin q)))[i]'hlt_p
        · congr 1
        · rw [List.getElem_ofFn]
      rw [hget]
      apply (Supply.encFin q).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
      simp [Supply.encFin]
      have := Nat.div_add_mod i q; omega
    · by_cases h2 : i < q * q + q
      · rw [List.getElem_append_left (by simp [hlen1]; omega),
          List.getElem_append_right (by rw [hlen1]; omega)]
        simp only [hlen1, List.getElem_map, List.getElem_finRange]
        apply (Supply.encFin q).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
        simp [Supply.encFin]; omega
      · rw [List.getElem_append_right (by simp [hlen1]; omega)]
        simp only [List.length_append, hlen1, List.length_map, List.length_finRange,
          List.getElem_map, List.getElem_finRange]
        apply (Supply.encFin q).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
        simp [Supply.encFin]; omega

/-- Helper: emit `Supply.Wires.flagG`. -/
private def emitSupplyFlagG {Γ : GenCtx} {ι : Γ.X → Type*} [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {L q H wd : Γ.X → ℕ}
    {W : ∀ x, Supply.Wires (ι x) (L x) (q x) (H x) (wd x)}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (hQ : Small Γ q)
    (gPI : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (q x * q x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x ((W x).pI p))) _root_.id))
    (gRF : Gen Γ (fun x => valOfFinVec (fun a => valOfNat (w x ((W x).rF a))) _root_.id))
    (gCF : Gen Γ (fun x => valOfFinVec (fun b => valOfNat (w x ((W x).cF b))) _root_.id))
    (gT1 : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (q x * q x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x ((W x).t1 p))) _root_.id))
    (gT2 : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (q x * q x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x ((W x).t2 p))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (W x).flagG) :=
  have hQ2 : Small Γ (fun x => q x * q x) := Small.mul hQ hQ
  let gQ2 := mulNat gQ gQ
  let gRowG := tabulate (fun x => q x * q x)
    (fun x idx =>
      let p := finProdFinEquiv.symm idx
      gateValOf (w x) (Gate.cnot ((W x).pI p) ((W x).rF p.1)))
    gQ2 hQ2
    (have hQpos : ∀ u : (finArgCtx Γ (fun x => q x * q x) hQ2).X, 0 < q u.x := fun u => by
       by_contra h0; simp only [not_lt, Nat.le_zero] at h0
       have := u.hi; rw [h0, mul_zero] at this; exact Nat.not_lt_zero _ this
     let gA := divNat finIdx (liftFin gQ)
     congr
       (gateCnot (getFinVec (liftFin gPI) finIdx (fun u => u.hi))
         (getFinVec (liftFin gRF) gA (fun u => (Nat.div_lt_iff_lt_mul (hQpos u)).2 u.hi)))
       (fun u => by
         have ha : (⟨u.i / q u.x, (Nat.div_lt_iff_lt_mul (hQpos u)).2 u.hi⟩ : Fin (q u.x)) =
             (finProdFinEquiv.symm ⟨u.i, u.hi⟩).1 := by
           apply Fin.ext; simp [finProdFinEquiv_symm_apply, Fin.divNat]
         dsimp only [_root_.id]; rw [ha]))
  let gColG := tabulate (fun x => q x * q x)
    (fun x idx =>
      let p := finProdFinEquiv.symm idx
      gateValOf (w x) (Gate.cnot ((W x).pI (p.2, p.1)) ((W x).cF p.1)))
    gQ2 hQ2
    (have hQpos : ∀ u : (finArgCtx Γ (fun x => q x * q x) hQ2).X, 0 < q u.x := fun u => by
       by_contra h0; simp only [not_lt, Nat.le_zero] at h0
       have := u.hi; rw [h0, mul_zero] at this; exact Nat.not_lt_zero _ this
     let gB := divNat finIdx (liftFin gQ)
     let gA := modNat finIdx (liftFin gQ)
     let gPIdx := addNat (mulNat gA (liftFin gQ)) gB
     have hPlt : ∀ u : (finArgCtx Γ (fun x => q x * q x) hQ2).X,
         u.i % q u.x * q u.x + u.i / q u.x < q u.x * q u.x := fun u => by
       have h1 : u.i % q u.x < q u.x := Nat.mod_lt _ (hQpos u)
       have h2 : u.i / q u.x < q u.x := (Nat.div_lt_iff_lt_mul (hQpos u)).2 u.hi
       have hm := Nat.mul_le_mul_right (q u.x) h1
       rw [Nat.succ_mul] at hm; omega
     congr
       (gateCnot (getFinVec (liftFin gPI) gPIdx hPlt)
         (getFinVec (liftFin gCF) gB (fun u => (Nat.div_lt_iff_lt_mul (hQpos u)).2 u.hi)))
       (fun u => by
         have hb : (⟨u.i / q u.x, (Nat.div_lt_iff_lt_mul (hQpos u)).2 u.hi⟩ : Fin (q u.x)) =
             (finProdFinEquiv.symm ⟨u.i, u.hi⟩).1 := by
           apply Fin.ext; simp [finProdFinEquiv_symm_apply, Fin.divNat]
         have ha : (⟨u.i % q u.x, Nat.mod_lt _ (hQpos u)⟩ : Fin (q u.x)) =
             (finProdFinEquiv.symm ⟨u.i, u.hi⟩).2 := by
           apply Fin.ext; simp [finProdFinEquiv_symm_apply, Fin.modNat]
         have hp : (⟨u.i % q u.x * q u.x + u.i / q u.x, hPlt u⟩ : Fin (q u.x * q u.x)) =
             finProdFinEquiv ((finProdFinEquiv.symm ⟨u.i, u.hi⟩).2, (finProdFinEquiv.symm ⟨u.i, u.hi⟩).1) := by
           apply Fin.ext; rw [← ha, ← hb]; simp [finProdFinEquiv_apply_val]; ring
         dsimp only [_root_.id]; rw [hp, Equiv.symm_apply_apply, hb]))
  let gT1G := flatMapArr (fun x => q x * q x)
    (fun x idx =>
      let p := finProdFinEquiv.symm idx
      [gateValOf (w x) (Gate.cnot ((W x).rF p.1) ((W x).t1 p)),
       gateValOf (w x) (Gate.cnot ((W x).pI p) ((W x).t1 p))])
    gQ2 hQ2
    (have hQpos : ∀ u : (finArgCtx Γ (fun x => q x * q x) hQ2).X, 0 < q u.x := fun u => by
       by_contra h0; simp only [not_lt, Nat.le_zero] at h0
       have := u.hi; rw [h0, mul_zero] at this; exact Nat.not_lt_zero _ this
     let gA := divNat finIdx (liftFin gQ)
     let gRFW := getFinVec (liftFin gRF) gA (fun u => (Nat.div_lt_iff_lt_mul (hQpos u)).2 u.hi)
     let gPIW := getFinVec (liftFin gPI) finIdx (fun u => u.hi)
     let gT1W := getFinVec (liftFin gT1) finIdx (fun u => u.hi)
     congr (arr2 (gateCnot gRFW gT1W) (gateCnot gPIW gT1W)) (fun u => by
       have ha : (⟨u.i / q u.x, (Nat.div_lt_iff_lt_mul (hQpos u)).2 u.hi⟩ : Fin (q u.x)) =
           (finProdFinEquiv.symm ⟨u.i, u.hi⟩).1 := by
         apply Fin.ext; simp [finProdFinEquiv_symm_apply, Fin.divNat]
       dsimp only [_root_.id]; rw [ha]))
  let gT2G := flatMapArr (fun x => q x * q x)
    (fun x idx =>
      let p := finProdFinEquiv.symm idx
      [gateValOf (w x) (Gate.cnot ((W x).cF p.2) ((W x).t2 p)),
       gateValOf (w x) (Gate.cnot ((W x).pI p) ((W x).t2 p))])
    gQ2 hQ2
    (have hQpos : ∀ u : (finArgCtx Γ (fun x => q x * q x) hQ2).X, 0 < q u.x := fun u => by
       by_contra h0; simp only [not_lt, Nat.le_zero] at h0
       have := u.hi; rw [h0, mul_zero] at this; exact Nat.not_lt_zero _ this
     let gB := modNat finIdx (liftFin gQ)
     let gCFW := getFinVec (liftFin gCF) gB (fun u => Nat.mod_lt _ (hQpos u))
     let gPIW := getFinVec (liftFin gPI) finIdx (fun u => u.hi)
     let gT2W := getFinVec (liftFin gT2) finIdx (fun u => u.hi)
     congr (arr2 (gateCnot gCFW gT2W) (gateCnot gPIW gT2W)) (fun u => by
       have hb : (⟨u.i % q u.x, Nat.mod_lt _ (hQpos u)⟩ : Fin (q u.x)) =
           (finProdFinEquiv.symm ⟨u.i, u.hi⟩).2 := by
         apply Fin.ext; simp [finProdFinEquiv_symm_apply, Fin.modNat]
       dsimp only [_root_.id]; rw [hb]))
  congr
    (appendArrB
      (appendArrB (congr gRowG (fun _ => valOfFinVec_id_left _))
        (congr gColG (fun _ => valOfFinVec_id_left _)))
      (appendArrB gT1G gT2G))
    (fun x => by
      unfold Supply.Wires.flagG Supply.Wires.rcIdx Supply.Wires.tIdx gateListValOf valOfList
      congr 1
      rw [List.map_append, List.flatMap_append, List.flatMap_append, List.map_append,
        List.map_append]
      congr 1
      · congr 1
        · rw [List.flatMap_map, List.map_flatMap]
          simp only [Supply.Wires.rcBlk, List.map_map]
          rw [flatMap_finRange_eq_ofFn]; rfl
        · rw [List.flatMap_map, List.map_flatMap]
          simp only [Supply.Wires.rcBlk, List.map_map]
          rw [flatMap_finRange_eq_ofFn]; rfl
      · congr 1
        · rw [List.flatMap_map, List.map_flatMap]
          change _ = ((List.finRange (q x)).flatMap fun a => (List.finRange (q x)).map fun b => (a, b)).flatMap _
          rw [flatMap_finRange_eq_ofFn, List.ofFn_eq_map, List.flatMap_map]
          rfl
        · rw [List.flatMap_map, List.map_flatMap]
          change _ = ((List.finRange (q x)).flatMap fun a => (List.finRange (q x)).map fun b => (a, b)).flatMap _
          rw [flatMap_finRange_eq_ofFn, List.ofFn_eq_map, List.flatMap_map]
          rfl)

/-- Helper: emit one `copyBlk (c, encFin.symm kIdx, β)` gate list given precomputed wires. -/
private def emitSupplyCopyBlk {Γ : GenCtx} {ι : Γ.X → Type*} [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {L q H wd : Γ.X → ℕ}
    {W : ∀ x, Supply.Wires (ι x) (L x) (q x) (H x) (wd x)}
    {c : ∀ x, Fin (H x)} {kIdx : ∀ x, Fin (q x * q x + (q x + q x))} {β : ∀ x, Fin (wd x + wd x)}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gQ2 : Gen Γ (fun x => valOfNat (q x * q x)))
    (gK : Gen Γ (fun x => valOfNat (kIdx x).1))
    (gPI : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (q x * q x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x ((W x).pI p))) _root_.id))
    (gRF : Gen Γ (fun x => valOfFinVec (fun a => valOfNat (w x ((W x).rF a))) _root_.id))
    (gCF : Gen Γ (fun x => valOfFinVec (fun b => valOfNat (w x ((W x).cF b))) _root_.id))
    (gT1 : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (q x * q x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x ((W x).t1 p))) _root_.id))
    (gT2 : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (q x * q x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x ((W x).t2 p))) _root_.id))
    (gY0 : Gen Γ (fun x => valOfNat (w x ((W x).yW (c x) 0 (β x)))))
    (gY1 : Gen Γ (fun x => valOfNat (w x ((W x).yW (c x) 1 (β x)))))
    (gY2 : Gen Γ (fun x => valOfNat (w x ((W x).yW (c x) 2 (β x)))))
    (gS : Gen Γ (fun x => valOfNat (w x ((W x).sW (c x) ((Supply.encFin (q x)).symm (kIdx x)) (β x))))) :
    Gen Γ (fun x => gateListValOf (w x) ((W x).copyBlk (c x, (Supply.encFin (q x)).symm (kIdx x), β x))) :=
  let cLT := subCtx Γ (fun x => decide ((kIdx x).1 < q x * q x) = true)
  let cGE := subCtx Γ (fun x => decide ((kIdx x).1 < q x * q x) = false)
  let cRow := subCtx cGE (fun z => decide ((kIdx z.1).1 < q z.1 * q z.1 + q z.1) = true)
  let cCol := subCtx cGE (fun z => decide ((kIdx z.1).1 < q z.1 * q z.1 + q z.1) = false)
  iteDep (Γ := Γ) (c := fun x => decide ((kIdx x).1 < q x * q x))
    (ltNat gK gQ2)
    (let gPIW : Gen cLT (fun z =>
         valOfNat (w z.1 ((W z.1).pI (finProdFinEquiv.symm ⟨(kIdx z.1).1, of_decide_eq_true z.2⟩)))) :=
       congr (getValD (liftSub gPI) (liftSub gK)) (fun (z : cLT.X) => by
         rw [valGetD_valOfFinVec _ _ _ (of_decide_eq_true z.2)]; rfl)
     let gT1W : Gen cLT (fun z =>
         valOfNat (w z.1 ((W z.1).t1 (finProdFinEquiv.symm ⟨(kIdx z.1).1, of_decide_eq_true z.2⟩)))) :=
       congr (getValD (liftSub gT1) (liftSub gK)) (fun (z : cLT.X) => by
         rw [valGetD_valOfFinVec _ _ _ (of_decide_eq_true z.2)]; rfl)
     let gT2W : Gen cLT (fun z =>
         valOfNat (w z.1 ((W z.1).t2 (finProdFinEquiv.symm ⟨(kIdx z.1).1, of_decide_eq_true z.2⟩)))) :=
       congr (getValD (liftSub gT2) (liftSub gK)) (fun (z : cLT.X) => by
         rw [valGetD_valOfFinVec _ _ _ (of_decide_eq_true z.2)]; rfl)
     congr
       (arr3 (gateTof gPIW (liftSub gY0) (liftSub gS))
         (gateTof gT1W (liftSub gY1) (liftSub gS))
         (gateTof gT2W (liftSub gY2) (liftSub gS)))
       (fun (z : cLT.X) => by
         have hlt := of_decide_eq_true z.2
         have henc : (Supply.encFin (q z.1)).symm (kIdx z.1) = .inl (finProdFinEquiv.symm ⟨(kIdx z.1).1, hlt⟩) := by
           apply (Supply.encFin (q z.1)).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
           simp [Supply.encFin]
           have := Nat.div_add_mod (kIdx z.1).1 (q z.1); omega
         simp [Supply.Wires.copyBlk, Supply.Wires.flags, gateListValOf, valOfList, henc]))
    (iteDep (Γ := cGE) (c := fun z => decide ((kIdx z.1).1 < q z.1 * q z.1 + q z.1))
      (ltNat (liftSub gK) (addNat (liftSub gQ2) (liftSub gQ)))
      (let gRFW : Gen cRow (fun z =>
           valOfNat (w z.1.1 ((W z.1.1).rF ⟨(kIdx z.1.1).1 - q z.1.1 * q z.1.1, by
             have hge := of_decide_eq_false z.1.2; have hlt := of_decide_eq_true z.2; omega⟩))) :=
         congr (getValD (liftSub (liftSub gRF)) (subNat (liftSub (liftSub gK)) (liftSub (liftSub gQ2))))
           (fun (z : cRow.X) => by
             have hge := of_decide_eq_false z.1.2; have hlt := of_decide_eq_true z.2
             have ha : (kIdx z.1.1).1 - q z.1.1 * q z.1.1 < q z.1.1 := by omega
             rw [valGetD_valOfFinVec _ _ _ ha]; rfl)
       congr (arr1 (gateTof gRFW (liftSub (liftSub gY1)) (liftSub (liftSub gS))))
         (fun (z : cRow.X) => by
           have hge := of_decide_eq_false z.1.2; have hlt := of_decide_eq_true z.2
           have ha : (kIdx z.1.1).1 - q z.1.1 * q z.1.1 < q z.1.1 := by omega
           have henc : (Supply.encFin (q z.1.1)).symm (kIdx z.1.1) = .inr (.inl ⟨_, ha⟩) := by
             apply (Supply.encFin (q z.1.1)).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
             simp [Supply.encFin]; omega
           simp [Supply.Wires.copyBlk, Supply.Wires.flags, gateListValOf, valOfList, henc]))
      (let gCFW : Gen cCol (fun z =>
           valOfNat (w z.1.1 ((W z.1.1).cF ⟨(kIdx z.1.1).1 - (q z.1.1 * q z.1.1 + q z.1.1), by
             have hge := of_decide_eq_false z.2; have hlt := (kIdx z.1.1).2; omega⟩))) :=
         congr (getValD (liftSub (liftSub gCF))
             (subNat (liftSub (liftSub gK)) (addNat (liftSub (liftSub gQ2)) (liftSub (liftSub gQ)))))
           (fun (z : cCol.X) => by
             have hge := of_decide_eq_false z.2; have hlt := (kIdx z.1.1).2
             have hb : (kIdx z.1.1).1 - (q z.1.1 * q z.1.1 + q z.1.1) < q z.1.1 := by omega
             rw [valGetD_valOfFinVec _ _ _ hb]; rfl)
       congr (arr1 (gateTof gCFW (liftSub (liftSub gY2)) (liftSub (liftSub gS))))
         (fun (z : cCol.X) => by
           have hge := of_decide_eq_false z.2; have hlt := (kIdx z.1.1).2
           have hb : (kIdx z.1.1).1 - (q z.1.1 * q z.1.1 + q z.1.1) < q z.1.1 := by omega
           have henc : (Supply.encFin (q z.1.1)).symm (kIdx z.1.1) = .inr (.inr ⟨_, hb⟩) := by
             apply (Supply.encFin (q z.1.1)).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
             simp [Supply.encFin]; omega
           simp [Supply.Wires.copyBlk, Supply.Wires.flags, gateListValOf, valOfList, henc])))

/-- Helper: emit `Supply.Wires.copyG`. -/
private def emitSupplyCopyG {Γ : GenCtx} {ι : Γ.X → Type*} [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {L q H wd : Γ.X → ℕ}
    {W : ∀ x, Supply.Wires (ι x) (L x) (q x) (H x) (wd x)}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (H x)))
    (gWd : Gen Γ (fun x => valOfNat (wd x)))
    (hQ : Small Γ q) (hH : Small Γ H) (hWd : Small Γ wd)
    (gPI : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (q x * q x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x ((W x).pI p))) _root_.id))
    (gRF : Gen Γ (fun x => valOfFinVec (fun a => valOfNat (w x ((W x).rF a))) _root_.id))
    (gCF : Gen Γ (fun x => valOfFinVec (fun b => valOfNat (w x ((W x).cF b))) _root_.id))
    (gT1 : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (q x * q x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x ((W x).t1 p))) _root_.id))
    (gT2 : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (q x * q x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x ((W x).t2 p))) _root_.id))
    (gYW : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((H x * 3) * (wd x + wd x)) =>
        let p := finProdFinEquiv.symm idx
        let cd := finProdFinEquiv.symm p.1
        valOfNat (w x ((W x).yW cd.1 cd.2 p.2))) _root_.id))
    (gSW : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((H x * (q x * q x + (q x + q x))) * (wd x + wd x)) =>
        let p := finProdFinEquiv.symm idx
        let ck := finProdFinEquiv.symm p.1
        valOfNat (w x ((W x).sW ck.1 ((Supply.encFin (q x)).symm ck.2) p.2))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (W x).copyG) :=
  have hQ2 : Small Γ (fun x => q x * q x) := Small.mul hQ hQ
  have hEncN : Small Γ (fun x => q x * q x + (q x + q x)) := Small.add hQ2 (Small.add hQ hQ)
  have hW2 : Small Γ (fun x => wd x + wd x) := Small.add hWd hWd
  have hTot : Small Γ (fun x => (H x * (q x * q x + (q x + q x))) * (wd x + wd x)) :=
    Small.mul (Small.mul hH hEncN) hW2
  let gQ2 := mulNat gQ gQ
  let gEncN := addNat gQ2 (addNat gQ gQ)
  let gW2 := addNat gWd gWd
  let gTot := mulNat (mulNat gH gEncN) gW2
  congr
    (flatMapArr (fun x => (H x * (q x * q x + (q x + q x))) * (wd x + wd x))
      (fun x idx =>
        let p := finProdFinEquiv.symm idx
        let ck := finProdFinEquiv.symm p.1
        ((W x).copyBlk (ck.1, (Supply.encFin (q x)).symm ck.2, p.2)).map (gateValOf (w x)))
      gTot hTot
      (let cT := finArgCtx Γ (fun x => (H x * (q x * q x + (q x + q x))) * (wd x + wd x)) hTot
       have hW2pos : ∀ u : cT.X, 0 < wd u.x + wd u.x := fun u => by
         by_contra h0; simp only [not_lt, Nat.le_zero] at h0
         have := u.hi; rw [h0, mul_zero] at this; exact Nat.not_lt_zero _ this
       have hEncPos : ∀ u : cT.X, 0 < q u.x * q u.x + (q u.x + q u.x) := fun u => by
         by_contra h0; simp only [not_lt, Nat.le_zero] at h0
         have := u.hi; rw [h0, mul_zero, zero_mul] at this; exact Nat.not_lt_zero _ this
       let gCK := divNat finIdx (liftFin gW2)
       let gBeta := modNat finIdx (liftFin gW2)
       let gC := divNat gCK (liftFin gEncN)
       let gK : Gen cT (fun u => valOfNat (finProdFinEquiv.symm (finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin _)).1).2.1) :=
         congr (modNat gCK (liftFin gEncN)) (fun (u : cT.X) => by
           simp [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat])
       let gS : Gen cT (fun u =>
           let p := finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin _)
           let ck := finProdFinEquiv.symm p.1
           valOfNat (w u.x ((W u.x).sW ck.1 ((Supply.encFin (q u.x)).symm ck.2) p.2))) :=
         congr (getFinVec (Γ := cT) (liftFin gSW) finIdx (fun (u : cT.X) => u.hi))
           (fun (_ : cT.X) => rfl)
       let mkY (d : Fin 3) : Gen cT (fun u =>
           let p := finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin _)
           let ck := finProdFinEquiv.symm p.1
           valOfNat (w u.x ((W u.x).yW ck.1 d p.2))) :=
         let gCD := addNat (mulNat (constNat 3) gC) (constNat d.1)
         let gYIdx := addNat (mulNat gCD (liftFin gW2)) gBeta
         have hltY : ∀ u : cT.X,
             (3 * (u.i / (wd u.x + wd u.x) / (q u.x * q u.x + (q u.x + q u.x))) + d.1) *
               (wd u.x + wd u.x) + u.i % (wd u.x + wd u.x) < (H u.x * 3) * (wd u.x + wd u.x) := fun u => by
           have hck : u.i / (wd u.x + wd u.x) < H u.x * (q u.x * q u.x + (q u.x + q u.x)) :=
             (Nat.div_lt_iff_lt_mul (hW2pos u)).2 u.hi
           have hc : u.i / (wd u.x + wd u.x) / (q u.x * q u.x + (q u.x + q u.x)) < H u.x :=
             (Nat.div_lt_iff_lt_mul (hEncPos u)).2 hck
           have hcd : 3 * (u.i / (wd u.x + wd u.x) / (q u.x * q u.x + (q u.x + q u.x))) + d.1 < H u.x * 3 := by
             have := d.2; omega
           have hb : u.i % (wd u.x + wd u.x) < wd u.x + wd u.x := Nat.mod_lt _ (hW2pos u)
           have hm := Nat.mul_le_mul_right (wd u.x + wd u.x) hcd
           rw [Nat.succ_mul] at hm; omega
         congr (getFinVec (Γ := cT) (liftFin gYW) gYIdx hltY) (fun (u : cT.X) => by
           set p := finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin _)
           set ck := finProdFinEquiv.symm p.1
           have hc : ck.1.1 = u.i / (wd u.x + wd u.x) / (q u.x * q u.x + (q u.x + q u.x)) := by
             simp [ck, p, finProdFinEquiv_symm_apply, Fin.divNat]
           have hb : p.2.1 = u.i % (wd u.x + wd u.x) := by
             simp [p, finProdFinEquiv_symm_apply, Fin.modNat]
           have hy : finProdFinEquiv.symm (⟨_, hltY u⟩ : Fin ((H u.x * 3) * (wd u.x + wd u.x))) =
               (finProdFinEquiv (ck.1, d), p.2) := by
             apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
             simp only [finProdFinEquiv_apply_val, hc, hb]; ring
           dsimp only [_root_.id]; rw [hy, Equiv.symm_apply_apply])
       emitSupplyCopyBlk (Γ := cT) (w := fun u => w u.x) (W := fun u => W u.x)
         (c := fun u => (finProdFinEquiv.symm (finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin _)).1).1)
         (kIdx := fun u => (finProdFinEquiv.symm (finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin _)).1).2)
         (β := fun u => (finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin _)).2)
         (liftFin gQ) (liftFin gQ2) gK (liftFin gPI) (liftFin gRF) (liftFin gCF)
         (liftFin gT1) (liftFin gT2) (mkY 0) (mkY 1) (mkY 2) gS))
    (fun x => by
      unfold Supply.Wires.copyG Supply.Wires.cbIdx gateListValOf valOfList
      congr 1
      rw [List.map_flatMap, ← ofFn_encFin_symm_eq_encList (q x)]
      have hprod :
          (List.finRange (H x) ×ˢ
            (List.ofFn (Supply.encFin (q x)).symm ×ˢ List.finRange (wd x + wd x))) =
          List.ofFn (fun idx : Fin ((H x * (q x * q x + (q x + q x))) * (wd x + wd x)) =>
            let p := finProdFinEquiv.symm idx
            let ck := finProdFinEquiv.symm p.1
            (ck.1, (Supply.encFin (q x)).symm ck.2, p.2)) := by
        change (List.finRange (H x)).flatMap (fun c =>
          ((List.ofFn (Supply.encFin (q x)).symm).flatMap fun k =>
            (List.finRange (wd x + wd x)).map fun β => (k, β)).map fun kb => (c, kb)) = _
        rw [List.ofFn_eq_map, List.flatMap_map]
        simp only [List.map_flatMap, List.map_map, Function.comp_def]
        have hinner : (List.finRange (H x)).flatMap (fun c =>
            (List.finRange (q x * q x + (q x + q x))).map fun k => (c, k)) =
            List.ofFn (fun idx : Fin (H x * (q x * q x + (q x + q x))) => finProdFinEquiv.symm idx) := by
          rw [flatMap_finRange_eq_ofFn]
        have houter : ((List.finRange (H x)).flatMap fun c =>
            (List.finRange (q x * q x + (q x + q x))).flatMap fun k =>
              (List.finRange (wd x + wd x)).map fun β => (c, (Supply.encFin (q x)).symm k, β)) =
            ((List.finRange (H x * (q x * q x + (q x + q x)))).flatMap fun ckIdx =>
              (List.finRange (wd x + wd x)).map fun β =>
                let ck := finProdFinEquiv.symm ckIdx
                (ck.1, (Supply.encFin (q x)).symm ck.2, β)) := by
          have := congrArg (fun l => l.flatMap fun ck : Fin (H x) × Fin (q x * q x + (q x + q x)) =>
              (List.finRange (wd x + wd x)).map fun β => (ck.1, (Supply.encFin (q x)).symm ck.2, β)) hinner
          simp only [List.flatMap_assoc, List.flatMap_map, List.ofFn_eq_map] at this
          exact this
        rw [houter, flatMap_finRange_eq_ofFn]
      rw [hprod, List.ofFn_eq_map, List.flatMap_map])

/-- Emit `gateListValOf (w x) (W x).fwd`. -/
def emitSupplyFwd {Γ : GenCtx} {ι : Γ.X → Type*} [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {L q H wd : Γ.X → ℕ}
    {W : ∀ x, Supply.Wires (ι x) (L x) (q x) (H x) (wd x)}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (H x)))
    (gWd : Gen Γ (fun x => valOfNat (wd x)))
    (hQ : Small Γ q) (hH : Small Γ H) (hWd : Small Γ wd)
    (gPI : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (q x * q x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x ((W x).pI p))) _root_.id))
    (gRF : Gen Γ (fun x => valOfFinVec (fun a => valOfNat (w x ((W x).rF a))) _root_.id))
    (gCF : Gen Γ (fun x => valOfFinVec (fun b => valOfNat (w x ((W x).cF b))) _root_.id))
    (gT1 : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (q x * q x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x ((W x).t1 p))) _root_.id))
    (gT2 : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (q x * q x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x ((W x).t2 p))) _root_.id))
    (gYW : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((H x * 3) * (wd x + wd x)) =>
        let p := finProdFinEquiv.symm idx
        let cd := finProdFinEquiv.symm p.1
        valOfNat (w x ((W x).yW cd.1 cd.2 p.2))) _root_.id))
    (gSW : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((H x * (q x * q x + (q x + q x))) * (wd x + wd x)) =>
        let p := finProdFinEquiv.symm idx
        let ck := finProdFinEquiv.symm p.1
        valOfNat (w x ((W x).sW ck.1 ((Supply.encFin (q x)).symm ck.2) p.2))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (W x).fwd) :=
  congr
    (appendArrB (emitSupplyFlagG gQ hQ gPI gRF gCF gT1 gT2)
      (emitSupplyCopyG gQ gH gWd hQ hH hWd gPI gRF gCF gT1 gT2 gYW gSW))
    (fun x => by unfold Supply.Wires.fwd; simp only [gateListValOf, valOfList, List.map_append])

private lemma gateListValOf_cast_rev {ι : Type*} {H' wd M Rb qt hb Kb k : ℕ}
    {rt : Bank.Router Rb hb} (hk : rt.k = k)
    (w : ι → ℕ) (f : Bank.BatchW H' (fun _ => wd) M Rb qt hb Kb (Bank.BatchW.ancN k Rb) → ι)
    (gs : List (Gate (Bank.BatchW H' (fun _ => wd) M Rb qt hb Kb (Bank.BatchW.ancN rt.k Rb)))) :
    Val.arr ((gs.map (gateValOf fun b => w (f (hk ▸ b)))).reverse) =
      gateListValOf w ((gs.map (Gate.map fun b => f (hk ▸ b))).reverse) := by
  subst hk
  rw [arr_reverse_gateListValOf]
  change gateListValOf (w ∘ f) gs.reverse = gateListValOf w (gs.map (Gate.map f)).reverse
  rw [← List.map_reverse, gateListValOf_map]

private lemma gateListValOf_cast_map {ι : Type*} {H' wd M Rb qt hb Kb k : ℕ}
    {rt : Bank.Router Rb hb} (hk : rt.k = k)
    (w : ι → ℕ) (f : Bank.BatchW H' (fun _ => wd) M Rb qt hb Kb (Bank.BatchW.ancN k Rb) → ι)
    (gs : List (Gate (Bank.BatchW H' (fun _ => wd) M Rb qt hb Kb (Bank.BatchW.ancN rt.k Rb)))) :
    gateListValOf (fun b => w (f (hk ▸ b))) gs =
      gateListValOf w (gs.map (Gate.map fun b => f (hk ▸ b))) := by
  subst hk
  change gateListValOf (w ∘ f) gs = _
  rw [gateListValOf_map]

private lemma packedSupplyDescIdx_eq_seq {ι : Type*} [DecidableEq ι]
    {Lx M q H wd H' Rb qt hb Kb k Lr Lc Lin : ℕ}
    (W : Supply.Wires ι (Lx + M) q H wd)
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => wd) qt)
    (rt : Bank.Router Rb hb) (hk : rt.k = k)
    (swLIdx swRIdx : Fin M → Fin (k * 2 ^ k) → Bool)
    (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    (f : Bank.BatchW H' (fun _ => wd) M Rb qt hb Kb (Bank.BatchW.ancN k Rb) → ι)
    (r : Fin (Rb * qt + Rb * qt) → ι)
    (gExt : Bits (Fin Lr) × Bits (Fin Lin) → ι)
    (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι)
    (Wext : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι)
    (acc : ι) (c : Fin (Rb * qt + Rb * qt) → ι) (c₀ : ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2)) :
    let preG := (preComp (K := Kb) τ rt (fun a => swOfIdx rt.k (hk ▸ swLIdx a))
      (fun a => swOfIdx rt.k (hk ▸ swRIdx a)) enL enR).map (Gate.map fun b => f (hk ▸ b))
    CircuitDesc.seq (.gates W.hY)
      (.seq (.gates W.fwd)
        (.seq
          (.seq (.gates preG)
            (.seq (.feed (Rb * qt + Rb * qt) r (Bank.BatchW.bankReg f)
                (FeedRule.extCorr Lr Lc Lin gExt lab ec Wext acc c c₀ (Bank.BatchW.bankReg f) Q none))
              (.gates preG.reverse)))
          (.gates W.fwd.reverse))) =
    packedSupplyDescIdx W τ rt hk swLIdx swRIdx enL enR f r gExt lab ec Wext acc c c₀ Q := by
  subst hk
  unfold packedSupplyDescIdx packedSupplyDesc packedFeedDesc
  simp only [List.map_reverse]

/-- Assemble `packedSupplyDescIdx` from prebuilt `(hY, fwd, pre)` gate lists and `Emits.feedExtCorr`. -/
def emitPackedSupplyAssemble {Γ : GenCtx} {ι : Γ.X → Type*} [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {Lx M q H wd H' Rb qt hb Kb k Lr Lc Lin : Γ.X → ℕ}
    {W : ∀ x, Supply.Wires (ι x) (Lx x + M x) (q x) (H x) (wd x)}
    {τ : ∀ x, Fin (hb x) ≃ Bank.TileIdx (fun _ : Fin (H' x) => wd x) (qt x)}
    {rt : ∀ x, Bank.Router (Rb x) (hb x)} (hk : ∀ x, (rt x).k = k x)
    {swLIdx swRIdx : ∀ x, Fin (M x) → Fin (k x * 2 ^ k x) → Bool}
    {enL enR : ∀ x, Fin (M x) → Fin (Rb x) → Fin 3 → Bool}
    {f : ∀ x, Bank.BatchW (H' x) (fun _ => wd x) (M x) (Rb x) (qt x) (hb x) (Kb x)
        (Bank.BatchW.ancN (k x) (Rb x)) → ι x}
    {r : ∀ x, Fin (Rb x * qt x + Rb x * qt x) → ι x}
    {gExt : ∀ x, Bits (Fin (Lr x)) × Bits (Fin (Lin x)) → ι x}
    {lab : ∀ x, Fin (Lr x + Lc x + Lin x) → ι x}
    {ec : ∀ x, Bits (Fin (Lc x)) → ι x}
    {Wext : ∀ x, Bits (Fin (Lc x)) × Fin (Rb x * qt x + Rb x * qt x + 1) → ι x}
    {acc : ∀ x, ι x}
    {c : ∀ x, Fin (Rb x * qt x + Rb x * qt x) → ι x}
    {c₀ : ∀ x, ι x}
    {Q : ∀ x, Bits (Fin (Lr x + Lc x + Lin x)) →
      Matrix (Fin (Rb x * qt x + Rb x * qt x)) (Fin (Rb x * qt x + Rb x * qt x)) (ZMod 2)}
    (gM2 : Gen Γ (fun x => valOfNat (Rb x * qt x + Rb x * qt x)))
    (gLr : Gen Γ (fun x => valOfNat (Lr x)))
    (gLc : Gen Γ (fun x => valOfNat (Lc x)))
    (gLin : Gen Γ (fun x => valOfNat (Lin x)))
    (gHY : Gen Γ (fun x => gateListValOf (w x) (W x).hY))
    (gFwd : Gen Γ (fun x => gateListValOf (w x) (W x).fwd))
    (gPre : Gen Γ (fun x =>
      gateListValOf (fun b => w x (f x (hk x ▸ b)))
        (preComp (K := Kb x) (τ x) (rt x)
          (fun a => swOfIdx (rt x).k (hk x ▸ swLIdx x a))
          (fun a => swOfIdx (rt x).k (hk x ▸ swRIdx x a)) (enL x) (enR x))))
    (gR : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (r x i))) _root_.id))
    (gBankReg : Gen Γ (fun x =>
      valOfFinVec (fun i => valOfNat (w x (Bank.BatchW.bankReg (f x) i))) _root_.id))
    (ggExt : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (w x (gExt x (Prop21.eIn (Lr x) (Lin x) idx)))) _root_.id))
    (gLab : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (lab x i))) _root_.id))
    (gec : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (w x (ec x (Prop21.bitsEquivFin (Lc x) idx)))) _root_.id))
    (gWext : Gen Γ (fun x =>
      valOfFinVec (fun idx =>
        valOfNat (w x (Wext x (Prop21.eOut (Lc x) (Rb x * qt x + Rb x * qt x + 1) idx)))) _root_.id))
    (gAcc : Gen Γ (fun x => valOfNat (w x (acc x))))
    (gC : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (c x i))) _root_.id))
    (gC0 : Gen Γ (fun x => valOfNat (w x (c₀ x))))
    (gQ : Gen Γ (fun x =>
      valOfFinVec (fun idx =>
        valOfZMod2Mat (Q x (Prop21.bitsEquivFin (Lr x + Lc x + Lin x) idx))) _root_.id)) :
    Emits Γ w (fun x =>
      packedSupplyDescIdx (W x) (τ x) (rt x) (hk x) (swLIdx x) (swRIdx x) (enL x) (enR x)
        (f x) (r x) (gExt x) (lab x) (ec x) (Wext x) (acc x) (c x) (c₀ x) (Q x)) :=
  let gFeed := Emits.feedExtCorr gM2 gR gBankReg gLr gLc gLin ggExt gLab gec gWext gAcc gC gC0 gBankReg gQ
  let gPair := pair gFwd gPre
  bind gPair <|
    let vFwd := fst (bindVal (hf₁ := gPair.small))
    let vPre := snd (bindVal (hf₁ := gPair.small))
    let vFwdRev := congr (reverseArr vFwd) (fun x => arr_reverse_gateListValOf (w x) _)
    let vPreRev := congr (reverseArr vPre) (fun x => gateListValOf_cast_rev (hk x) (w x) (f x) _)
    let vPreMap := congr vPre (fun x => gateListValOf_cast_map (hk x) (w x) (f x) _)
    congr
      (Emits.seq (Emits.gates (liftBind gHY))
        (Emits.seq (Emits.gates vFwd)
          (Emits.seq
            (Emits.seq (Emits.gates vPreMap)
              (Emits.seq (liftBind gFeed) (Emits.gates vPreRev)))
            (Emits.gates vFwdRev))))
      (fun x => congrArg (descValOf (w x))
        (packedSupplyDescIdx_eq_seq (W x) (τ x) (rt x) (hk x) (swLIdx x) (swRIdx x) (enL x) (enR x)
          (f x) (r x) (gExt x) (lab x) (ec x) (Wext x) (acc x) (c x) (c₀ x) (Q x)))

/-- Emit `descValOf (w x) ((W x).packedChildWrapDesc (hq x) (hH1 x) (hH x) (pub x) (G x) (dChild x))`
from already-emitted `gSupply` and `gDChild`. -/
def emitPackedChildWrapDesc {Γ : GenCtx} {q H Lr Lc LinP : Γ.X → ℕ}
    (hq : ∀ x, 4095 ≤ q x) (hH1 : ∀ x, 1 ≤ H x) (hH : ∀ x, H x ≤ Depth.kk (q x))
    {pub : ∀ x, PublicLevelData (q x)}
    {ι : Γ.X → Type} [∀ x, DecidableEq (ι x)] {w : ∀ x, ι x → ℕ}
    {W : ∀ x, PackSupWiresC (q x) (H x) (Lr x) (Lc x) (LinP x) (ι x)}
    {G : ∀ x, Bits (Fin (Lr x + Lc x + LinP x)) → Fin (Prop21.Mgrp (q x) (Depth.kk (q x) - H x)) →
      Fin (Prop21.qSz (q x) (Depth.kk (q x) - H x)) × Fin (Prop21.qSz (q x) (Depth.kk (q x) - H x)) →
      Fin (nTrHC (q x) (H x)) → Matrix (Fin (wLevHC (q x) (H x))) (Fin (wLevHC (q x) (H x))) (ZMod 2)}
    {dChild : ∀ x, CircuitDesc (ι x)}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (H x)))
    (gAddr : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Prop21.addrExp (q x) (H x)) =>
        valOfNat (w x (Prop21.addrReg (q x) (H x) (W x).addr i))) _root_.id))
    (gIndG : Gen Γ (fun x =>
      valOfFinVec (fun a => valOfNat (w x ((W x).indG a))) _root_.id))
    (gPI : Gen Γ (fun x =>
      valOfFinVec (fun idx =>
        valOfNat (w x ((W x).regNL (.inl (finProdFinEquiv.symm idx))))) _root_.id))
    (gGP : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (w x ((W x).gP (Prop21.eIn (Lr x) (LinP x) idx)))) _root_.id))
    (gGChild : Gen Γ (fun x =>
      valOfFinVec (fun idx =>
        valOfNat (w x ((W x).gChild (Prop21.eIn (Lr x) (LinP x + Prop21.addrExp (q x) (H x)) idx)))) _root_.id))
    (gTmp : Gen Γ (fun x => valOfNat (w x (W x).tmp)))
    (gSupply : Emits Γ w (fun x => (W x).packedSupplyDescC (hq x) (hH1 x) (hH x) (pub x) (G x)))
    (gDChild : Emits Γ w dChild) :
    Emits Γ w (fun x => (W x).packedChildWrapDesc (hq x) (hH1 x) (hH x) (pub x) (G x) (dChild x)) :=
  let gDecs := emitAddrDecoders (pI := fun x p => (W x).regNL (.inl p)) hq hH gQ gH gAddr gIndG gPI
  let gBld := emitGChildBuildGE (pI := fun x p => (W x).regNL (.inl p)) hq hH gQ gH gGP gIndG gPI gGChild gTmp
  let gPair := pair gDecs gBld
  bind gPair <|
    let vDecs := fst (bindVal (hf₁ := gPair.small))
    let vBld := snd (bindVal (hf₁ := gPair.small))
    let vDecsRev := congr (reverseArr vDecs) (fun x => arr_reverse_gateListValOf (w x) _)
    let vBldRev := congr (reverseArr vBld) (fun x => arr_reverse_gateListValOf (w x) _)
    congr
      (Emits.seq (Emits.gates vDecs)
        (Emits.seq (liftBind gSupply)
          (Emits.seq (Emits.gates vBld)
            (Emits.seq (liftBind gDChild)
              (Emits.seq (Emits.gates vBldRev) (Emits.gates vDecsRev))))))
      (fun x => by unfold PackSupWiresC.packedChildWrapDesc; rfl)

end BankAndPackedSupply

/-! ## Part 4: Open Node Shell (`emitWalshWordWrapC`, `emitNodeAssembleDesc`) & Matrix Builders -/

section NodeShellAndMatrices

/-! ### Part 4.1: Coherent Walsh basis-word wrapper & Open Node Shell -/

/-- Emit `gateListValOf (w x) ((polyWalshGatesC (q x) (hq x) (h x) (hh x)).map (Gate.map (φ x)))`
via `EmitBlocksCore.Gen.emitPolyFullWFin`. -/
def emitPolyWalshGatesC {Γ : GenCtx} {q h : Γ.X → ℕ}
    (hq : ∀ x, 4095 ≤ q x) (hh : ∀ x, h x < Depth.kk (q x) + 1)
    {ι : Γ.X → Type} {w : ∀ x, ι x → ℕ}
    {φ : ∀ x, ((Fin 2 ⊕ (Fin (rSeedC (q x) (h x)) ⊕
        Prog.DW (Depth.bexp (q x)) (Round.hcL (q x)) (Round.jcL (q x)) (h x + 1))) ⊕
        Fin (tSeedC (q x) (h x))) → ι x}
    (hw : ∀ x, Function.Injective (w x))
    (hφ : ∀ x, Function.Injective (φ x))
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (hT : Small Γ (fun x => Round.tW (q x)))
    (gIrredMask : Gen Γ (fun x =>
      valOfNat (CompilerMath.minIrredMask (Round.uB (q x) (h x) + Round.bB (q x) (h x)))))
    (gMu : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin 2 => valOfNat (w x (φ x (.inl (.inl k))))) _root_.id))
    (gSeed : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (rSeedC (q x) (h x)) =>
        valOfNat (w x (φ x (.inl (.inr (.inl i)))))) _root_.id))
    (gData : Gen Γ (fun x =>
      valOfFinVec (fun b : Fin (Round.uB (q x) (h x) + Round.bB (q x) (h x)) =>
        valOfNat (w x (φ x (.inl (.inr (.inr (eWC (hq x) (hh x).le (finSumFinEquiv.symm b)))))))) _root_.id))
    (gSw : Gen Γ (fun x =>
      valOfFinVec (fun s : Fin (tSeedC (q x) (h x)) => valOfNat (w x (φ x (.inr s)))) _root_.id)) :
    Gen Γ (fun x =>
      gateListValOf (w x) ((polyWalshGatesC (q x) (hq x) (h x) (hh x)).map (Gate.map (φ x)))) :=
  let eP : ∀ x, Walsh.WG.Pw (Round.uB (q x) (h x)) (Round.bB (q x) (h x)) (Round.tW (q x)) ≃
      (Fin 2 ⊕ (Fin (rSeedC (q x) (h x)) ⊕
        Prog.DW (Depth.bexp (q x)) (Round.hcL (q x)) (Round.jcL (q x)) (h x + 1))) :=
    fun x => Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr (Equiv.refl _) (eWC (hq x) (hh x).le))
  let wPW : ∀ x, Walsh.WG.Pw (Round.uB (q x) (h x)) (Round.bB (q x) (h x)) (Round.tW (q x)) ⊕
      Fin (tSeedC (q x) (h x)) → ℕ :=
    fun x v => w x (φ x (Sum.map (eP x) _root_.id v))
  have hwPW : ∀ x, Function.Injective (wPW x) := fun x =>
    (hw x).comp ((hφ x).comp (Sum.map_injective.2 ⟨(eP x).injective, Function.injective_id⟩))
  congr
    (emitPolyFullWFin (u := fun x => Round.uB (q x) (h x))
      (β := fun x => Round.bB (q x) (h x)) (t := fun x => Round.tW (q x))
      (fun x => Round.qW_ne_zero (hq x) (hh x))
      (w := wPW) hwPW
      (roundUB gQ gH) (roundBB gQ gH) (roundTW gQ) hT gIrredMask
      gMu gSeed
      (congr gData (fun _ => rfl))
      gSw)
    (fun x => by
      unfold polyWalshGatesC
      rw [gateListValOf_map, gateListValOf_map]; rfl)

/-- Emit `gateListValOf (w x) (walshWordWrapC (q x) (hq x) (h x) (hh x) (φ x) (en x) isPost (ld x))`
from an already-emitted `gPoly` and `gLd`. -/
def emitWalshWordWrapFromPoly {Γ : GenCtx} {q h : Γ.X → ℕ}
    (hq : ∀ x, 4095 ≤ q x) (hh : ∀ x, h x < Depth.kk (q x) + 1)
    {ι : Γ.X → Type} {w : ∀ x, ι x → ℕ}
    {φ : ∀ x, ((Fin 2 ⊕ (Fin (rSeedC (q x) (h x)) ⊕
        Prog.DW (Depth.bexp (q x)) (Round.hcL (q x)) (Round.jcL (q x)) (h x + 1))) ⊕
        Fin (tSeedC (q x) (h x))) → ι x}
    {en : ∀ x, ι x} (isPost : Bool) {ld : ∀ x, List (Gate (ι x))}
    (gEn : Gen Γ (fun x => valOfNat (w x (en x))))
    (gMode : Gen Γ (fun x => valOfNat (w x (φ x (.inl (.inl (if isPost then 1 else 0)))))))
    (gPoly : Gen Γ (fun x =>
      gateListValOf (w x) ((polyWalshGatesC (q x) (hq x) (h x) (hh x)).map (Gate.map (φ x)))))
    (gLd : Gen Γ (fun x => gateListValOf (w x) (ld x))) :
    Gen Γ (fun x =>
      gateListValOf (w x) (walshWordWrapC (q x) (hq x) (h x) (hh x) (φ x) (en x) isPost (ld x))) :=
  let gCnot := arr1 (gateCnot gEn gMode)
  bind gLd <|
    let vLd := bindVal (hf₁ := gLd.small)
    let vLdRev := congr (reverseArr vLd) (fun x => arr_reverse_gateListValOf (w x) _)
    congr
      (appendArrB
        (appendArrB
          (appendArrB (appendArrB (liftBind gCnot) vLd) (liftBind gPoly))
          vLdRev)
        (liftBind gCnot))
      (fun x => by
        unfold walshWordWrapC
        simp only [gateListValOf, valOfList, List.map_append, List.append_assoc,
          List.map_cons, List.map_nil])

/-- Emit `preList` and `postList` of `nodeAssembleDesc` packed into a pair. -/
def emitNodePrePost {Γ : GenCtx} {q h Lr Lc Lin Kper wP scrCall : Γ.X → ℕ}
    (hq : ∀ x, 4095 ≤ q x) (hh : ∀ x, h x < Depth.kk (q x) + 1)
    {ι : Γ.X → Type} [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} (hw : ∀ x, Function.Injective (w x))
    {W : ∀ x, NodeWiresC (q x) (h x) (Lr x) (Lc x) (Lin x) (Kper x) (wP x) (scrCall x) (ι x)}
    {P : ∀ x, Bits (Fin (Lr x)) → Bits (Fin (Lc x)) → Bits (Fin (Lin x)) →
      Round.FDesc (polyWalshFamC (q x)) (h x + 1)}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (gLr : Gen Γ (fun x => valOfNat (Lr x)))
    (gLc : Gen Γ (fun x => valOfNat (Lc x)))
    (gLin : Gen Γ (fun x => valOfNat (Lin x)))
    (gKper : Gen Γ (fun x => valOfNat (Kper x)))
    (gWP : Gen Γ (fun x => valOfNat (wP x)))
    (hPowHc : Small Γ (fun x => 2 ^ Round.hcL (q x) (h x)))
    (hKper : Small Γ Kper) (hWP : Small Γ wP)
    (gGIn : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (w x ((W x).gIn (Prop21.eIn (Lr x) (Lin x) idx)))) _root_.id))
    (gAdj : Gen Γ (fun x => valOfNat (w x (W x).adj)))
    (gEn : Gen Γ (fun x => valOfNat (w x (W x).en)))
    (gGAdj : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (w x ((W x).gAdj (Prop21.eIn (Lr x) (Lin x + 1) idx)))) _root_.id))
    (gResFlat : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ Round.hcL (q x) (h x) * ((3 * Kper x) * (wP x + wP x))) =>
        let p := finProdFinEquiv.symm idx
        let r := finProdFinEquiv.symm p.2
        valOfNat (w x ((W x).resFlat p.1 r.1 r.2))) _root_.id))
    (gSel : Gen Γ (fun x => valOfFinVec (fun s => valOfNat (w x ((W x).sel s))) _root_.id))
    (gFlag4 : Gen Γ (fun x => valOfNat (w x (W x).flag4)))
    (gSelAnc0 : Gen Γ (fun x => valOfNat (w x ((W x).selAnc 0))))
    (gSelAnc1 : Gen Γ (fun x => valOfNat (w x ((W x).selAnc 1))))
    (gSelAnc2 : Gen Γ (fun x => valOfNat (w x ((W x).selAnc 2))))
    (gGrade : Gen Γ (fun x => valOfNat (w x (W x).grade)))
    (gGradeAnc0 : Gen Γ (fun x => valOfNat (w x ((W x).gradeAnc 0))))
    (gGradeAnc1 : Gen Γ (fun x => valOfNat (w x ((W x).gradeAnc 1))))
    (gLabC : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).labC i))) _root_.id))
    (gWEc : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (w x ((W x).wEc (Prop21.bitsEquivFin (Lc x) idx)))) _root_.id))
    (gWWork : Gen Γ (fun x =>
      valOfFinVec (fun idx =>
        valOfNat (w x ((W x).wWork (Prop21.eOut (Lc x) (rSeedC (q x) (h x)) idx)))) _root_.id))
    (gWAcc : Gen Γ (fun x => valOfNat (w x (W x).wAcc)))
    (gWSeed : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).wSeed i))) _root_.id))
    (gWMode : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((W x).wMode k))) _root_.id))
    (gPoly : Gen Γ (fun x =>
      gateListValOf (w x) ((polyWalshGatesC (q x) (hq x) (h x) (hh x)).map (Gate.map (W x).walshPhi))))
    (gPreSeedMat : Gen Γ (fun x => valOfZMod2RectMat (Prop21.extMat (preSeedTableC (hq x) (P x)))))
    (gPostSeedMat : Gen Γ (fun x => valOfZMod2RectMat (Prop21.extMat (postSeedTableC (hq x) (P x))))) :
    Gen Γ (fun x => valOfPair
      (gateListValOf (w x)
        (Prop21.gSplitAdj (W x).gIn (W x).adj (W x).gAdj ++
         Prop21.revSwapPend (W x).adj (W x).resFlat ++
         Circ.hReg (W x).sel ++
         Prop21.selSignFlagG (W x).en (W x).sel (W x).flag4
           ((W x).selAnc 0) ((W x).selAnc 1) ((W x).selAnc 2) ++
         preWalshGatesC (q x) (hq x) (h x) (hh x) (W x) (P x) ++
         Prop21.preGradeG (W x).adj (W x).en (W x).grade ((W x).gradeAnc 0) ((W x).gradeAnc 1)))
      (gateListValOf (w x)
        (Prop21.postGradeG (W x).adj (W x).en (W x).grade ((W x).gradeAnc 0) ((W x).gradeAnc 1) ++
         postWalshGatesC (q x) (hq x) (h x) (hh x) (W x) (P x) ++
         Circ.hReg (W x).sel ++
         (Prop21.gSplitAdj (W x).gIn (W x).adj (W x).gAdj).reverse))) :=
  have hHc : Small Γ (fun x => Round.hcL (q x) (h x)) :=
    Small.mono hPowHc (fun x => le_of_lt Nat.lt_two_pow_self)
  have hK3 : Small Γ (fun x => 3 * Kper x) := Small.of_le_mul 3 hKper (fun _ => le_rfl)
  let gPowHc : Gen Γ (fun x => valOfNat (2 ^ Round.hcL (q x) (h x))) :=
    congr (shiftLNat (constNat 1) (roundHcL gQ gH) hHc) (fun x => by simp)
  let gRSeed : Gen Γ (fun x => valOfNat (rSeedC (q x) (h x))) :=
    congr (lenArr gWSeed) (fun x => by simp)
  let gLin1 := addNat gLin (constNat 1)
  let gGSplit := emitGSplitAdj gGIn gAdj gGAdj
  let gRevSwap := emitRevSwapPend (S := fun x => 2 ^ Round.hcL (q x) (h x))
    (K := fun x => 3 * Kper x) (w := wP)
    gPowHc (mulNat (constNat 3) gKper) gWP hPowHc hK3 hWP gAdj gResFlat
  let gHSel := hReg (w := w) (r := fun x => (W x).sel) gSel
  let gSelSign := emitSelSignFlag gEn gSel gFlag4 gSelAnc0 gSelAnc1 gSelAnc2
  let gPreGrade := emitPreGrade gAdj gEn gGrade gGradeAnc0 gGradeAnc1
  let gPostGrade := emitPostGrade gAdj gEn gGrade gGradeAnc0 gGradeAnc1
  let gPreLd := emitExtRead gLr gLc gLin1 gRSeed gGAdj gLabC gWEc gWWork gWAcc gWSeed gPreSeedMat
  let gPostLd := emitExtRead gLr gLc gLin1 gRSeed gGAdj gLabC gWEc gWWork gWAcc gWSeed gPostSeedMat
  let gMode0 : Gen Γ (fun x => valOfNat (w x ((W x).walshPhi (.inl (.inl 0))))) :=
    getFinVec gWMode (constNat 0) (fun _ => by decide)
  let gMode1 : Gen Γ (fun x => valOfNat (w x ((W x).walshPhi (.inl (.inl 1))))) :=
    getFinVec gWMode (constNat 1) (fun _ => by decide)
  let gShared := arr3 gGSplit gHSel gPoly
  bind gShared <|
    let vSplit := congr (getArrD (bindVal (hf₁ := gShared.small)) (constNat 0)) (fun _ => rfl)
    let vHSel := congr (getArrD (bindVal (hf₁ := gShared.small)) (constNat 1)) (fun _ => rfl)
    let vPoly := congr (getArrD (bindVal (hf₁ := gShared.small)) (constNat 2)) (fun _ => rfl)
    let vPreWalsh : Gen (bindCtx Γ gShared.small)
        (fun x => gateListValOf (w x) (preWalshGatesC (q x) (hq x) (h x) (hh x) (W x) (P x))) :=
      emitWalshWordWrapFromPoly (Γ := bindCtx Γ gShared.small) hq hh false (liftBind gEn) (liftBind gMode0) vPoly (liftBind gPreLd)
    let vPostWalsh : Gen (bindCtx Γ gShared.small)
        (fun x => gateListValOf (w x) (postWalshGatesC (q x) (hq x) (h x) (hh x) (W x) (P x))) :=
      emitWalshWordWrapFromPoly (Γ := bindCtx Γ gShared.small) hq hh true (liftBind gEn) (liftBind gMode1) vPoly (liftBind gPostLd)
    let vPre := congr
      (appendArrB
        (appendArrB
          (appendArrB
            (appendArrB (appendArrB vSplit (liftBind gRevSwap)) vHSel)
            (liftBind gSelSign))
          vPreWalsh)
        (liftBind gPreGrade))
      (fun x => by simp only [gateListValOf, valOfList, List.map_append, List.append_assoc])
    let vPost := congr
      (appendArrB
        (appendArrB
          (appendArrB (liftBind gPostGrade) vPostWalsh)
          vHSel)
        (congr (reverseArr vSplit) (fun x => arr_reverse_gateListValOf (w x) _)))
      (fun x => by simp only [gateListValOf, valOfList, List.map_append, List.append_assoc])
    pair vPre vPost

/-- Helper: emit one time-slot `timeSlotDesc ... (colourStepDesc ...)` for a given `τ`. -/
private def emitNodeSlotOne {Γ : GenCtx} {q h Lr Lc Lin Kper wP scrCall : Γ.X → ℕ}
    {ι : Γ.X → Type} [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} (hw : ∀ x, Function.Injective (w x))
    {W : ∀ x, NodeWiresC (q x) (h x) (Lr x) (Lc x) (Lin x) (Kper x) (wP x) (scrCall x) (ι x)}
    {τ : ∀ x, Fin (2 ^ Round.hcL (q x) (h x))}
    {dCall : ∀ x, Fin 3 → CircuitDesc (ι x)}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (gHc : Gen Γ (fun x => valOfNat (Round.hcL (q x) (h x))))
    (hHc : Small Γ (fun x => Round.hcL (q x) (h x)))
    (gNW : Gen Γ (fun x => valOfNat (wnCardC (q x) (h x))))
    (gTau : Gen Γ (fun x => valOfNat (τ x).1))
    (gAdj : Gen Γ (fun x => valOfNat (w x (W x).adj)))
    (gEn : Gen Γ (fun x => valOfNat (w x (W x).en)))
    (gTsE : Gen Γ (fun x => valOfNat (w x (W x).tsE)))
    (gTs : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((W x).ts k))) _root_.id))
    (gSig : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (wnCardC (q x) (h x)) =>
        valOfNat (w x ((W x).sig (eWNCompL (q x) (h x) i)))) _root_.id))
    (gSigOut : Gen Γ (fun x => valOfNat (w x ((W x).tsAnc (.inl (.inl 0))))))
    (gSigA0 : Gen Γ (fun x => valOfNat (w x ((W x).tsAnc (.inl (.inr (.inl 0)))))))
    (gSigA1 : Gen Γ (fun x => valOfNat (w x ((W x).tsAnc (.inl (.inr (.inl 1)))))))
    (gSigLad : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (wnCardC (q x) (h x) + 1) =>
        valOfNat (w x ((W x).tsAnc (.inl (.inr (.inr k)))))) _root_.id))
    (gTailOut : Gen Γ (fun x => valOfNat (w x ((W x).tsAnc (.inr (.inl (.inl 0)))))))
    (gTailA0 : Gen Γ (fun x => valOfNat (w x ((W x).tsAnc (.inr (.inl (.inr (.inl 0))))))))
    (gTailA1 : Gen Γ (fun x => valOfNat (w x ((W x).tsAnc (.inr (.inl (.inr (.inl 1))))))))
    (gTailLad : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (Round.hcL (q x) (h x) + 1) =>
        valOfNat (w x ((W x).tsAnc (.inr (.inl (.inr (.inr k))))))) _root_.id))
    (gTsTmp : Gen Γ (fun x => valOfNat (w x ((W x).tsAnc Prop21.tsTmpAnc))))
    (gSel : Gen Γ (fun x => valOfFinVec (fun s => valOfNat (w x ((W x).colWiresC.sel s))) _root_.id))
    (gMd : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).colWiresC.md i))) _root_.id))
    (gCoin : Gen Γ (fun x => valOfFinVec (fun c => valOfNat (w x ((W x).colWiresC.coin c))) _root_.id))
    (gFlag : Gen Γ (fun x => valOfNat (w x (W x).colWiresC.flag)))
    (gG : Gen Γ (fun x => valOfNat (w x (W x).colWiresC.g)))
    (gPG : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).colWiresC.p (.inl i)))) _root_.id))
    (gRG : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).colWiresC.r (.inl i)))) _root_.id))
    (gPI : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((W x).colWiresC.qX (Prog.pW (.inr k))))) _root_.id))
    (gRI : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((W x).colWiresC.qX (Prog.rI k)))) _root_.id))
    (gBrOut : Gen Γ (fun x => valOfFinVec (fun o => valOfNat (w x ((W x).colWiresC.brOut o))) _root_.id))
    (gBrOut0 : Gen Γ (fun x => valOfNat (w x ((W x).colWiresC.brOut 0))))
    (gBrAnc : Gen Γ (fun x => valOfFinVec (fun a => valOfNat (w x ((W x).colWiresC.brAnc a))) _root_.id))
    (gColOut : Gen Γ (fun x => valOfNat (w x (W x).colWiresC.colOut)))
    (gColAnc0 : Gen Γ (fun x => valOfNat (w x ((W x).colWiresC.colAnc (.inl 0)))))
    (gColAnc1 : Gen Γ (fun x => valOfNat (w x ((W x).colWiresC.colAnc (.inl 1)))))
    (gColAncWork : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (3 * Round.hcL (q x) (h x) + 2) =>
        valOfNat (w x ((W x).colWiresC.colAnc (.inr k)))) _root_.id))
    (gReflOut : Gen Γ (fun x => valOfNat (w x (W x).colWiresC.reflOut)))
    (gReflAnc : Gen Γ (fun x => valOfFinVec (fun a => valOfNat (w x ((W x).colWiresC.reflAnc a))) _root_.id))
    (gChMd : Gen Γ (fun x => gateListValOf (w x) (colChMdWC (W x).colWiresC)))
    (gRow : Gen Γ (fun x => valOfFinVec (fun d : Fin 3 => descValOf (w x) (dCall x d)) _root_.id)) :
    Emits Γ w (fun x =>
      timeSlotDesc (eWNCompL (q x) (h x)) (W x).adj (W x).en (W x).tsE
        (Prop21.colAtSlot (q x) (h x) (τ x)) (W x).ts (W x).sig (W x).tsAnc
        (colourStepDesc (W x).colWiresC (eWNCompL (q x) (h x))
          (colPrepWC (W x).colWiresC (Prop21.colAtSlot (q x) (h x) (τ x)))
          (colTestWC (W x).colWiresC (Prop21.colAtSlot (q x) (h x) (τ x)))
          (colChMdWC (W x).colWiresC)
          (dCall x))) :=
  let gCA0 : Gen Γ (fun x => valOfBits (Prop21.colAtSlot (q x) (h x) (τ x) false)) :=
    colAtSlot (τ := τ) gQ gH gTau (constBool false) hHc
  let gCA1 : Gen Γ (fun x => valOfBits (Prop21.colAtSlot (q x) (h x) (τ x) true)) :=
    colAtSlot (τ := τ) gQ gH gTau (constBool true) hHc
  let gPrep := emitColPrepWC (W := fun x => (W x).colWiresC)
    gCA0 gCA1 gAdj gG gPG gRG gPI gRI
  let gColQ := emitColTestWC (W := fun x => (W x).colWiresC) hw
    gHc gCA0 gCA1 gAdj gBrOut0 gPG gRG gColOut gColAnc0 gColAnc1 gColAncWork
  let gCall0 : Emits Γ w (fun x => dCall x 0) :=
    getFinVec gRow (constNat 0) (fun _ => by decide)
  let gCall1 : Emits Γ w (fun x => dCall x 1) :=
    getFinVec gRow (constNat 1) (fun _ => by decide)
  let gCall2 : Emits Γ w (fun x => dCall x 2) :=
    getFinVec gRow (constNat 2) (fun _ => by decide)
  let gColStep := emitColourStepDesc (W := fun x => (W x).colWiresC)
    (eW := fun x => eWNCompL (q x) (h x)) hw
    gNW gSel gMd gCoin gFlag gG gSig gBrOut gBrAnc gColOut gReflOut gReflAnc
    gPrep gColQ gChMd gCall0 gCall1 gCall2
  emitTimeSlotDesc (eW := fun x => eWNCompL (q x) (h x))
    gAdj gEn gTsE gCA0 gCA1 gTs gSig gSigOut gSigA0 gSigA1 gSigLad
    gTailOut gTailA0 gTailA1 gTailLad gTsTmp gColStep

/-- Emit the `circSeqFinDesc` time-slot loop of `nodeAssembleDesc`. -/
def emitNodeSlotLoop {Γ : GenCtx} {q h Lr Lc Lin Kper wP scrCall : Γ.X → ℕ}
    {ι : Γ.X → Type} [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} (hw : ∀ x, Function.Injective (w x))
    {W : ∀ x, NodeWiresC (q x) (h x) (Lr x) (Lc x) (Lin x) (Kper x) (wP x) (scrCall x) (ι x)}
    {dCall : ∀ x, Fin (2 ^ Round.hcL (q x) (h x)) → Fin 3 → CircuitDesc (ι x)}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (hPowHc : Small Γ (fun x => 2 ^ Round.hcL (q x) (h x)))
    (gAdj : Gen Γ (fun x => valOfNat (w x (W x).adj)))
    (gEn : Gen Γ (fun x => valOfNat (w x (W x).en)))
    (gTsE : Gen Γ (fun x => valOfNat (w x (W x).tsE)))
    (gTs : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((W x).ts k))) _root_.id))
    (gSig : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (wnCardC (q x) (h x)) =>
        valOfNat (w x ((W x).sig (eWNCompL (q x) (h x) i)))) _root_.id))
    (gSigOut : Gen Γ (fun x => valOfNat (w x ((W x).tsAnc (.inl (.inl 0))))))
    (gSigA0 : Gen Γ (fun x => valOfNat (w x ((W x).tsAnc (.inl (.inr (.inl 0)))))))
    (gSigA1 : Gen Γ (fun x => valOfNat (w x ((W x).tsAnc (.inl (.inr (.inl 1)))))))
    (gSigLad : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (wnCardC (q x) (h x) + 1) =>
        valOfNat (w x ((W x).tsAnc (.inl (.inr (.inr k)))))) _root_.id))
    (gTailOut : Gen Γ (fun x => valOfNat (w x ((W x).tsAnc (.inr (.inl (.inl 0)))))))
    (gTailA0 : Gen Γ (fun x => valOfNat (w x ((W x).tsAnc (.inr (.inl (.inr (.inl 0))))))))
    (gTailA1 : Gen Γ (fun x => valOfNat (w x ((W x).tsAnc (.inr (.inl (.inr (.inl 1))))))))
    (gTailLad : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (Round.hcL (q x) (h x) + 1) =>
        valOfNat (w x ((W x).tsAnc (.inr (.inl (.inr (.inr k))))))) _root_.id))
    (gTsTmp : Gen Γ (fun x => valOfNat (w x ((W x).tsAnc Prop21.tsTmpAnc))))
    (gSel : Gen Γ (fun x => valOfFinVec (fun s => valOfNat (w x ((W x).colWiresC.sel s))) _root_.id))
    (gMd : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).colWiresC.md i))) _root_.id))
    (gCoin : Gen Γ (fun x => valOfFinVec (fun c => valOfNat (w x ((W x).colWiresC.coin c))) _root_.id))
    (gFlag : Gen Γ (fun x => valOfNat (w x (W x).colWiresC.flag)))
    (gG : Gen Γ (fun x => valOfNat (w x (W x).colWiresC.g)))
    (gChAdj : Gen Γ (fun x => valOfNat (w x (W x).colWiresC.chAdj)))
    (gChEn : Gen Γ (fun x => valOfNat (w x (W x).colWiresC.chEn)))
    (gPG : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).colWiresC.p (.inl i)))) _root_.id))
    (gRG : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x ((W x).colWiresC.r (.inl i)))) _root_.id))
    (gPI : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((W x).colWiresC.qX (Prog.pW (.inr k))))) _root_.id))
    (gRI : Gen Γ (fun x => valOfFinVec (fun k => valOfNat (w x ((W x).colWiresC.qX (Prog.rI k)))) _root_.id))
    (gBrOut : Gen Γ (fun x => valOfFinVec (fun o => valOfNat (w x ((W x).colWiresC.brOut o))) _root_.id))
    (gBrAnc : Gen Γ (fun x => valOfFinVec (fun a => valOfNat (w x ((W x).colWiresC.brAnc a))) _root_.id))
    (gColOut : Gen Γ (fun x => valOfNat (w x (W x).colWiresC.colOut)))
    (gColAnc0 : Gen Γ (fun x => valOfNat (w x ((W x).colWiresC.colAnc (.inl 0)))))
    (gColAnc1 : Gen Γ (fun x => valOfNat (w x ((W x).colWiresC.colAnc (.inl 1)))))
    (gColAncWork : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (3 * Round.hcL (q x) (h x) + 2) =>
        valOfNat (w x ((W x).colWiresC.colAnc (.inr k)))) _root_.id))
    (gReflOut : Gen Γ (fun x => valOfNat (w x (W x).colWiresC.reflOut)))
    (gReflAnc : Gen Γ (fun x => valOfFinVec (fun a => valOfNat (w x ((W x).colWiresC.reflAnc a))) _root_.id))
    (gDCall : Gen Γ (fun x =>
      valOfFinVec (fun τ : Fin (2 ^ Round.hcL (q x) (h x)) =>
        valOfFinVec (fun d : Fin 3 => descValOf (w x) (dCall x τ d)) _root_.id) _root_.id)) :
    Emits Γ w (fun x =>
      circSeqFinDesc fun τ : Fin (2 ^ Round.hcL (q x) (h x)) =>
        timeSlotDesc (eWNCompL (q x) (h x)) (W x).adj (W x).en (W x).tsE
          (Prop21.colAtSlot (q x) (h x) τ) (W x).ts (W x).sig (W x).tsAnc
          (colourStepDesc (W x).colWiresC (eWNCompL (q x) (h x))
            (colPrepWC (W x).colWiresC (Prop21.colAtSlot (q x) (h x) τ))
            (colTestWC (W x).colWiresC (Prop21.colAtSlot (q x) (h x) τ))
            (colChMdWC (W x).colWiresC)
            (dCall x τ))) :=
  have hHc : Small Γ (fun x => Round.hcL (q x) (h x)) :=
    Small.mono hPowHc (fun x => le_of_lt Nat.lt_two_pow_self)
  let gHc := roundHcL gQ gH
  let gPowHc : Gen Γ (fun x => valOfNat (2 ^ Round.hcL (q x) (h x))) :=
    congr (shiftLNat (constNat 1) gHc hHc) (fun x => by simp)
  let gNW : Gen Γ (fun x => valOfNat (wnCardC (q x) (h x))) :=
    congr (lenArr gSig) (fun x => by simp)
  let gChMd := emitColChMdWC (W := fun x => (W x).colWiresC) gColOut gG gChAdj gChEn
  let gBrOut0 : Gen Γ (fun x => valOfNat (w x ((W x).colWiresC.brOut 0))) :=
    getFinVec gBrOut (constNat 0) (fun _ => by decide)
  let cT := finArgCtx Γ (fun x => 2 ^ Round.hcL (q x) (h x)) hPowHc
  have hHcT : Small cT (fun u => Round.hcL (q u.x) (h u.x)) := small_liftFin hPowHc hHc
  congr
    (Emits.seqList (fun x => 2 ^ Round.hcL (q x) (h x))
      (fun x τ =>
        timeSlotDesc (eWNCompL (q x) (h x)) (W x).adj (W x).en (W x).tsE
          (Prop21.colAtSlot (q x) (h x) τ) (W x).ts (W x).sig (W x).tsAnc
          (colourStepDesc (W x).colWiresC (eWNCompL (q x) (h x))
            (colPrepWC (W x).colWiresC (Prop21.colAtSlot (q x) (h x) τ))
            (colTestWC (W x).colWiresC (Prop21.colAtSlot (q x) (h x) τ))
            (colChMdWC (W x).colWiresC)
            (dCall x τ)))
      gPowHc hPowHc
      (let gRow : Gen cT (fun u =>
           valOfFinVec (fun d : Fin 3 => descValOf (w u.x) (dCall u.x ⟨u.i, u.hi⟩ d)) _root_.id) :=
         congr (getFinVec (Γ := cT) (liftFin gDCall) finIdx (fun (u : cT.X) => u.hi))
           (fun (_ : cT.X) => rfl)
       emitNodeSlotOne (Γ := cT) (w := fun u => w u.x) (fun u => hw u.x)
         (W := fun u => W u.x) (τ := fun u => ⟨u.i, u.hi⟩) (dCall := fun u => dCall u.x ⟨u.i, u.hi⟩)
         (liftFin gQ) (liftFin gH) (liftFin gHc) hHcT (liftFin gNW) finIdx
         (liftFin gAdj) (liftFin gEn) (liftFin gTsE) (liftFin gTs) (liftFin gSig)
         (liftFin gSigOut) (liftFin gSigA0) (liftFin gSigA1) (liftFin gSigLad)
         (liftFin gTailOut) (liftFin gTailA0) (liftFin gTailA1) (liftFin gTailLad)
         (liftFin gTsTmp) (liftFin gSel) (liftFin gMd) (liftFin gCoin) (liftFin gFlag) (liftFin gG)
         (liftFin gPG) (liftFin gRG) (liftFin gPI) (liftFin gRI) (liftFin gBrOut) (liftFin gBrOut0)
         (liftFin gBrAnc) (liftFin gColOut) (liftFin gColAnc0) (liftFin gColAnc1)
         (liftFin gColAncWork) (liftFin gReflOut) (liftFin gReflAnc) (liftFin gChMd) gRow))
    (fun x => congrArg (descValOf (w x)) (seqListDesc_ofFn_eq_circSeqFinDesc _))

/-- Emit `descValOf (w x) (nodeAssembleDesc (q x) (hq x) (h x) (hh x) (W x) (P x) (dCall x))`
from precomputed pre/post lists and slot-call descriptions. -/
def emitNodeAssembleFromPrePost {Γ : GenCtx} {q h Lr Lc Lin Kper wP scrCall : Γ.X → ℕ}
    (hq : ∀ x, 4095 ≤ q x) (hh : ∀ x, h x < Depth.kk (q x) + 1)
    {ι : Γ.X → Type} [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ}
    {W : ∀ x, NodeWiresC (q x) (h x) (Lr x) (Lc x) (Lin x) (Kper x) (wP x) (scrCall x) (ι x)}
    {P : ∀ x, Bits (Fin (Lr x)) → Bits (Fin (Lc x)) → Bits (Fin (Lin x)) →
      Round.FDesc (polyWalshFamC (q x)) (h x + 1)}
    {dCall : ∀ x, Fin (2 ^ Round.hcL (q x) (h x)) → Fin 3 → CircuitDesc (ι x)}
    (gPrePost : Gen Γ (fun x => valOfPair
      (gateListValOf (w x)
        (Prop21.gSplitAdj (W x).gIn (W x).adj (W x).gAdj ++
         Prop21.revSwapPend (W x).adj (W x).resFlat ++
         Circ.hReg (W x).sel ++
         Prop21.selSignFlagG (W x).en (W x).sel (W x).flag4
           ((W x).selAnc 0) ((W x).selAnc 1) ((W x).selAnc 2) ++
         preWalshGatesC (q x) (hq x) (h x) (hh x) (W x) (P x) ++
         Prop21.preGradeG (W x).adj (W x).en (W x).grade ((W x).gradeAnc 0) ((W x).gradeAnc 1)))
      (gateListValOf (w x)
        (Prop21.postGradeG (W x).adj (W x).en (W x).grade ((W x).gradeAnc 0) ((W x).gradeAnc 1) ++
         postWalshGatesC (q x) (hq x) (h x) (hh x) (W x) (P x) ++
         Circ.hReg (W x).sel ++
         (Prop21.gSplitAdj (W x).gIn (W x).adj (W x).gAdj).reverse))))
    (gLoop : Emits Γ w (fun x =>
      circSeqFinDesc fun τ : Fin (2 ^ Round.hcL (q x) (h x)) =>
        timeSlotDesc (eWNCompL (q x) (h x)) (W x).adj (W x).en (W x).tsE
          (Prop21.colAtSlot (q x) (h x) τ) (W x).ts (W x).sig (W x).tsAnc
          (colourStepDesc (W x).colWiresC (eWNCompL (q x) (h x))
            (colPrepWC (W x).colWiresC (Prop21.colAtSlot (q x) (h x) τ))
            (colTestWC (W x).colWiresC (Prop21.colAtSlot (q x) (h x) τ))
            (colChMdWC (W x).colWiresC)
            (dCall x τ)))) :
    Emits Γ w (fun x => nodeAssembleDesc (q x) (hq x) (h x) (hh x) (W x) (P x) (dCall x)) :=
  bind gPrePost <|
    let vPre := fst (bindVal (hf₁ := gPrePost.small))
    let vPost := snd (bindVal (hf₁ := gPrePost.small))
    congr (Emits.seq (Emits.seq (Emits.gates vPre) (liftBind gLoop)) (Emits.gates vPost))
      (fun x => by unfold nodeAssembleDesc; rfl)

/-! ### Part 4.2: Bit-index helpers & Matrix Builders (`emitBlockQ`, `emitLeafMatComp`, `emitBankDataMat`, `emitFhatOneTile`) -/

/-- Lemma: `(Prop21.bitsEquivFin k ⟨idx, h⟩) b = idx.testBit (k - 1 - b.1)` (MSB-first). -/
lemma bitsEquivFin_apply_eq_testBit : ∀ (k : ℕ) (idx : Fin (2 ^ k)) (b : Fin k),
    Prop21.bitsEquivFin k idx b = idx.1.testBit (k - 1 - b.1)
  | 0, _, b => b.elim0
  | k + 1, idx, b => by
      simp only [Prop21.bitsEquivFin, Equiv.trans_apply, Equiv.prodCongr_apply, finCongr_apply,
        finProdFinEquiv_symm_apply, Prod.map_apply, Fin.consEquiv_apply, Fin.coe_cast]
      refine Fin.cases ?_ (fun b' => ?_) b
      · simp only [Fin.cons_zero, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
        have hlt : idx.1 < 2 * 2 ^ k := by rw [← pow_succ']; exact idx.2
        have hdiv : idx.1 / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).2 (by omega)
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hmod : (idx.1 / 2 ^ k) % 2 = idx.1 / 2 ^ k := Nat.mod_eq_of_lt hdiv
        rw [hmod]
        have hval : (Fin.divNat (Fin.cast (by rw [pow_succ']) idx)).1 = idx.1 / 2 ^ k := rfl
        have h01 : idx.1 / 2 ^ k = 0 ∨ idx.1 / 2 ^ k = 1 := by omega
        rcases h01 with h0 | h1
        · have hf : Fin.divNat (Fin.cast (by rw [pow_succ']) idx) = 0 := Fin.ext (by omega)
          rw [hf, h0]; decide
        · have hf : Fin.divNat (Fin.cast (by rw [pow_succ']) idx) = 1 := Fin.ext (by omega)
          rw [hf, h1]; decide
      · simp only [Fin.cons_succ, Fin.val_succ]
        rw [bitsEquivFin_apply_eq_testBit k]
        have hsub : k + 1 - 1 - (b'.1 + 1) = k - 1 - b'.1 := by omega
        rw [hsub]
        have hmod : (Fin.modNat (Fin.cast (by rw [pow_succ']) idx)).1 = idx.1 % 2 ^ k := rfl
        rw [hmod, Nat.testBit_mod_two_pow]
        have hlt : k - 1 - b'.1 < k := by have := b'.2; omega
        simp [hlt]

/-- Lemma: `((BitWhile.finBitsEquiv u).symm bits).1` is the LSB-first sum `∑ i, (if bits i then 2^i else 0)`. -/
private def lsbPrefixVal {u : ℕ} (bits : Fin u → Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
      lsbPrefixVal bits i + if h : i < u then (if bits ⟨i, h⟩ then 2 ^ i else 0) else 0

private lemma lsbPrefixVal_eq_binDec : ∀ (u : ℕ) (bits : Fin u → Bool) (m : ℕ) (hm : m ≤ u),
    lsbPrefixVal bits m =
      ∑ i : Fin m, (if bits ⟨i.1, lt_of_lt_of_le i.2 hm⟩ then 2 ^ i.1 else 0)
  | _, _, 0, _ => by simp [lsbPrefixVal]
  | u, bits, m + 1, hm => by
      rw [lsbPrefixVal, dif_pos (by omega), Fin.sum_univ_castSucc,
        lsbPrefixVal_eq_binDec u bits m (by omega)]
      rfl

private lemma lsbPrefixVal_full (u : ℕ) (bits : Fin u → Bool) :
    lsbPrefixVal bits u = ((BitWhile.finBitsEquiv u).symm bits).1 := by
  rw [lsbPrefixVal_eq_binDec u bits u le_rfl]
  change (∑ i : Fin u, if bits i then 2 ^ i.1 else 0) = BitWhile.binDec u bits
  unfold BitWhile.binDec
  refine Finset.sum_congr rfl fun i _ => ?_
  cases bits i <;> simp

/-- Emit `valOfBits (Prop21.bitsEquivFin (k x) ⟨idx x, hidx x⟩)` (MSB-first `k`-bit array). -/
def emitNatToMSBBits {Γ : GenCtx} {k idx : Γ.X → ℕ} (hidx : ∀ x, idx x < 2 ^ k x)
    (gK : Gen Γ (fun x => valOfNat (k x)))
    (hK : Small Γ k)
    (gIdx : Gen Γ (fun x => valOfNat (idx x))) :
    Gen Γ (fun x => valOfBits (Prop21.bitsEquivFin (k x) ⟨idx x, hidx x⟩)) :=
  congr
    (tabulate k (fun x b => valOfBool (Prop21.bitsEquivFin (k x) ⟨idx x, hidx x⟩ b))
      gK hK
      (congr (testBitNat (liftFin gIdx) (subNat (subNat (liftFin gK) (constNat 1)) finIdx))
        (fun u => by
          rw [bitsEquivFin_apply_eq_testBit (k u.x) ⟨idx u.x, hidx u.x⟩ ⟨u.i, u.hi⟩])))
    (fun x => by simp [valOfBits, valOfFinVec, valOfList, Function.comp_def])

/-- Emit `valOfNat ((BitWhile.finBitsEquiv (u x)).symm (bits x)).1` (LSB-first bit-array to `ℕ`). -/
def emitBitsToLSB {Γ : GenCtx} {u : Γ.X → ℕ} {bits : ∀ x, Fin (u x) → Bool}
    (gU : Gen Γ (fun x => valOfNat (u x)))
    (hU : Small Γ u)
    (gBits : Gen Γ (fun x => valOfBits (bits x))) :
    Gen Γ (fun x => valOfNat ((BitWhile.finBitsEquiv (u x)).symm (bits x)).1) :=
  have hStateSmall : ∃ c, ∀ x i, i ≤ u x → (valOfNat (lsbPrefixVal (bits x) i)).bitLen ≤ polyBd c (Γ.size x) := by
    have hbd : Small Γ (fun x => u x + 4) := Small.add hU (Small.const 4)
    rcases hbd with ⟨c, hc⟩
    refine ⟨c, fun x i hi => ?_⟩
    rw [bitLen_valOfNat]
    have hlt : lsbPrefixVal (bits x) i < 2 ^ i := by
      induction i with
      | zero => simp [lsbPrefixVal]
      | succ j ih =>
          rw [lsbPrefixVal]
          have hj := ih (by omega)
          have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
          split_ifs <;> omega
    have hle : lsbPrefixVal (bits x) i ≤ 2 ^ u x :=
      le_trans (le_of_lt hlt) (Nat.pow_le_pow_right (by omega) hi)
    have hsz : (lsbPrefixVal (bits x) i).size ≤ (2 ^ u x).size := nat_size_mono' hle
    have hsz2 : (2 ^ u x).size = u x + 1 := by simp [Nat.size_pow]
    have hcx := hc x
    have hbl : (valOfNat (lsbPrefixVal (bits x) i)).bitLen ≤ u x + 4 := by
      rw [bitLen_valOfNat]; omega
    exact le_trans hbl hcx
  congr
    (scan u (fun x i => valOfNat (lsbPrefixVal (bits x) i)) gU hU (constNat 0) hStateSmall
      (let sc := scanStepCtx Γ u (fun x i => valOfNat (lsbPrefixVal (bits x) i)) hU hStateSmall
       have hI : Small sc (fun z => z.i) := by
         rcases hU with ⟨c, hc⟩; exact ⟨c, fun z => le_trans (le_of_lt z.hi) (hc z.x)⟩
       let gBit : Gen sc (fun z => valOfBool (bits z.x ⟨z.i, z.hi⟩)) :=
         congr (getValD (liftScan gBits) scanIdx) (fun z => valGetD_valOfBits _ _ z.hi)
       let gPow : Gen sc (fun z => valOfNat (2 ^ z.i)) :=
         congr (shiftLNat (constNat 1) scanIdx hI) (fun z => by simp [Nat.shiftLeft_eq])
       let gTerm : Gen sc (fun z => valOfNat (if bits z.x ⟨z.i, z.hi⟩ then 2 ^ z.i else 0)) :=
         iteDep (Γ := sc) (c := fun z => bits z.x ⟨z.i, z.hi⟩) gBit
           (congr (liftSub gPow) (fun z => by dsimp only; rw [z.2]; rfl))
           (congr (constNat 0) (fun z => by dsimp only; rw [z.2]; rfl))
       congr (addNat scanState gTerm) (fun z => by
         rw [lsbPrefixVal, dif_pos z.hi])))
    (fun x => by rw [lsbPrefixVal_full])

/-- Emit `valOfZMod2Mat (Parity.blockQ (M x))` from `valOfZMod2Mat (M x)`. -/
def emitBlockQ {Γ : GenCtx} {wd : Γ.X → ℕ}
    {M : ∀ x, Matrix (Fin (wd x)) (Fin (wd x)) (ZMod 2)}
    (gW : Gen Γ (fun x => valOfNat (wd x)))
    (hW : Small Γ wd)
    (gM : Gen Γ (fun x => valOfZMod2Mat (M x))) :
    Gen Γ (fun x => valOfZMod2Mat (Parity.blockQ (M x))) :=
  have hW2 : Small Γ (fun x => wd x + wd x) := Small.add hW hW
  let gW2 := addNat gW gW
  congr
    (tabulate (fun x => wd x + wd x)
      (fun x i => valOfFinVec (fun j : Fin (wd x + wd x) => valOfZMod2 (Parity.blockQ (M x) i j)) _root_.id)
      gW2 hW2
      (let cI := finArgCtx Γ (fun x => wd x + wd x) hW2
       have hW2I : Small cI (fun u => wd u.x + wd u.x) := small_liftFin hW2 hW2
       congr
         (tabulate (Γ := cI) (fun u => wd u.x + wd u.x)
           (fun u j => valOfZMod2 (Parity.blockQ (M u.x) ⟨u.i, u.hi⟩ j))
           (liftFin gW2) hW2I
           (let cJ := finArgCtx cI (fun u => wd u.x + wd u.x) hW2I
            let gI := liftFin finIdx
            let gJ := finIdx
            let gW' := liftFin (liftFin gW)
            let sBQ1 := subCtx cJ (fun v => decide (v.x.i < wd v.x.x ∧ wd v.x.x ≤ v.i) = true)
            let sBQ0 := subCtx cJ (fun v => decide (v.x.i < wd v.x.x ∧ wd v.x.x ≤ v.i) = false)
            iteDep (Γ := cJ) (c := fun v => decide (v.x.i < wd v.x.x ∧ wd v.x.x ≤ v.i))
              (congr (andBool (ltNat gI gW') (leNat gW' gJ)) (fun _ => by simp [Bool.decide_and]))
              (let gRow := getValD (liftSub (liftFin (liftFin gM))) (liftSub gI)
               let gVal := getValD gRow (subNat (liftSub gJ) (liftSub gW'))
               congr gVal (fun (z : sBQ1.X) => by
                 obtain ⟨hi, hj⟩ := of_decide_eq_true z.2
                 have hj' : z.1.i - wd z.1.x.x < wd z.1.x.x := by have := z.1.hi; omega
                 have hfinI : (⟨z.1.x.i, z.1.x.hi⟩ : Fin (wd z.1.x.x + wd z.1.x.x)) =
                     Fin.castAdd (wd z.1.x.x) ⟨z.1.x.i, hi⟩ := rfl
                 have hfinJ : (⟨z.1.i, z.1.hi⟩ : Fin (wd z.1.x.x + wd z.1.x.x)) =
                     Fin.natAdd (wd z.1.x.x) ⟨z.1.i - wd z.1.x.x, hj'⟩ := by
                   apply Fin.ext; dsimp; omega
                 unfold valOfZMod2Mat
                 rw [valGetD_valOfFinVec _ _ _ hi, valGetD_valOfFinVec _ _ _ hj']
                 simp only [Parity.blockQ, Matrix.of_apply, hfinI, hfinJ, Fin.addCases_left, Fin.addCases_right]
                 dsimp only [_root_.id]))
              (congr (constNat 0) (fun (z : sBQ0.X) => by
                have hnot : ¬ (z.1.x.i < wd z.1.x.x ∧ wd z.1.x.x ≤ z.1.i) := of_decide_eq_false z.2
                by_cases hi : z.1.x.i < wd z.1.x.x
                · have hj : z.1.i < wd z.1.x.x := by omega
                  have hfinI : (⟨z.1.x.i, z.1.x.hi⟩ : Fin (wd z.1.x.x + wd z.1.x.x)) =
                      Fin.castAdd (wd z.1.x.x) ⟨z.1.x.i, hi⟩ := rfl
                  have hfinJ : (⟨z.1.i, z.1.hi⟩ : Fin (wd z.1.x.x + wd z.1.x.x)) =
                      Fin.castAdd (wd z.1.x.x) ⟨z.1.i, hj⟩ := rfl
                  simp only [Parity.blockQ, Matrix.of_apply, hfinI, hfinJ, Fin.addCases_left]; rfl
                · have hi' : z.1.x.i - wd z.1.x.x < wd z.1.x.x := by have := z.1.x.hi; omega
                  have hfinI : (⟨z.1.x.i, z.1.x.hi⟩ : Fin (wd z.1.x.x + wd z.1.x.x)) =
                      Fin.natAdd (wd z.1.x.x) ⟨z.1.x.i - wd z.1.x.x, hi'⟩ := by
                    apply Fin.ext; dsimp; omega
                  simp only [Parity.blockQ, Matrix.of_apply, hfinI, Fin.addCases_right]; rfl))))
         (fun u => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
    (fun x => by
      rw [valOfFinVec_id_left]
      simp [valOfZMod2Mat, valOfFinVec, valOfList])

private lemma hcL_add_jcL_eq_uB {q : ℕ} (hq : 4095 ≤ q) (h : ℕ) :
    Round.hcL q h + Round.jcL q h = Round.uB q h :=
  Round.hc_add_jc hq h

/-- Helper lemma: `encBLC` on `(p, nbr col p u)` from the concatenated `hcL + jcL + jcL` bit vector. -/
private lemma encBLC_of_altBits {q h : ℕ} (hq : 4095 ≤ q)
    (col : Fin (Round.hcL q h) → Bool)
    (allB : Fin (Round.hcL q h + Round.jcL q h + Round.jcL q h) → Bool) :
    let alt : Node.AltG (Round.hcL q h) (Round.jcL q h) :=
      (fun w => allB (finSumFinEquiv (.inl (finSumFinEquiv w))),
       fun u => allB (finSumFinEquiv (.inr u)))
    (encBLC hq h alt.1).1 =
      ((BitWhile.finBitsEquiv (Round.uB q h)).symm
        (fun i : Fin (Round.uB q h) =>
          allB ⟨i.1, by have := i.2; have := hcL_add_jcL_eq_uB hq h; omega⟩)).1 ∧
    (encBLC hq h (Prog.nbr col alt.1 alt.2)).1 =
      ((BitWhile.finBitsEquiv (Round.uB q h)).symm
        (fun i : Fin (Round.uB q h) =>
          if hi : i.1 < Round.hcL q h then
            xor (allB ⟨i.1, by omega⟩) (col ⟨i.1, hi⟩)
          else
            allB ⟨Round.jcL q h + i.1, by have := i.2; have := hcL_add_jcL_eq_uB hq h; omega⟩)).1 := by
  dsimp only
  have hsum : Round.hcL q h + Round.jcL q h = Round.uB q h := hcL_add_jcL_eq_uB hq h
  constructor
  · congr 1
    apply congrArg (BitWhile.finBitsEquiv (Round.uB q h)).symm
    funext i
    simp only [encBLC, eUC, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Equiv.symm_symm, finCongr_apply, Function.comp_apply]
    have heq : finSumFinEquiv (finSumFinEquiv.symm (Fin.cast hsum.symm i)) = Fin.cast hsum.symm i :=
      Equiv.apply_symm_apply _ _
    rw [heq]
    rfl
  · congr 1
    apply congrArg (BitWhile.finBitsEquiv (Round.uB q h)).symm
    funext i
    simp only [encBLC, eUC, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Equiv.symm_symm, finCongr_apply, Function.comp_apply]
    by_cases hi : i.1 < Round.hcL q h
    · rw [dif_pos hi]
      have hsymm : (finSumFinEquiv.symm (Fin.cast hsum.symm i) : Fin (Round.hcL q h) ⊕ Fin (Round.jcL q h)) =
          .inl ⟨i.1, hi⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp
      rw [hsymm]
      simp [Prog.nbr, Prog.grpB, Prog.gx]
    · rw [dif_neg hi]
      have hj : i.1 - Round.hcL q h < Round.jcL q h := by have := i.2; omega
      have hsymm : (finSumFinEquiv.symm (Fin.cast hsum.symm i) : Fin (Round.hcL q h) ⊕ Fin (Round.jcL q h)) =
          .inr ⟨i.1 - Round.hcL q h, hj⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp; omega
      rw [hsymm]
      simp only [Prog.nbr, Sum.elim_inr]
      congr 1; apply Fin.ext; simp; omega

/-- Emit `valOfPair (valOfNat (encBLC (hq x) (h x) alt.1).1) (valOfNat (encBLC (hq x) (h x) (Prog.nbr (col x) alt.1 alt.2)).1)`
given the concatenated `(hcL + jcL + jcL)`-bit array `gAllB` and colour `gCol`. -/
def emitEncBLCPair {Γ : GenCtx} {q h : Γ.X → ℕ} (hq : ∀ x, 4095 ≤ q x)
    {col : ∀ x, Fin (Round.hcL (q x) (h x)) → Bool}
    {allB : ∀ x, Fin (Round.hcL (q x) (h x) + Round.jcL (q x) (h x) + Round.jcL (q x) (h x)) → Bool}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (hUB : Small Γ (fun x => Round.uB (q x) (h x)))
    (gCol : Gen Γ (fun x => valOfBits (col x)))
    (gAllB : Gen Γ (fun x => valOfBits (allB x))) :
    Gen Γ (fun x =>
      let alt : Node.AltG (Round.hcL (q x) (h x)) (Round.jcL (q x) (h x)) :=
        (fun w => allB x (finSumFinEquiv (.inl (finSumFinEquiv w))),
         fun u => allB x (finSumFinEquiv (.inr u)))
      valOfPair
        (valOfNat (encBLC (hq x) (h x) alt.1).1)
        (valOfNat (encBLC (hq x) (h x) (Prog.nbr (col x) alt.1 alt.2)).1)) :=
  let gUB := roundUB gQ gH
  let gHc := roundHcL gQ gH
  let gJc := roundJcL gQ gH
  let gPBits : Gen Γ (fun x =>
      valOfBits (fun i : Fin (Round.uB (q x) (h x)) =>
        allB x ⟨i.1, by have := i.2; have := hcL_add_jcL_eq_uB (hq x) (h x); omega⟩)) :=
    congr
      (tabulate (fun x => Round.uB (q x) (h x))
        (fun x i => valOfBool (allB x ⟨i.1, by have := i.2; have := hcL_add_jcL_eq_uB (hq x) (h x); omega⟩))
        gUB hUB
        (congr (getValD (liftFin gAllB) finIdx) (fun u => by
          have hlt : u.i < Round.hcL (q u.x) (h u.x) + Round.jcL (q u.x) (h u.x) + Round.jcL (q u.x) (h u.x) := by
            have := hcL_add_jcL_eq_uB (hq u.x) (h u.x); have := u.hi; omega
          exact valGetD_valOfBits _ _ hlt)))
      (fun x => by simp [valOfBits, valOfFinVec, valOfList, Function.comp_def])
  let gRBits : Gen Γ (fun x =>
      valOfBits (fun i : Fin (Round.uB (q x) (h x)) =>
        if hi : i.1 < Round.hcL (q x) (h x) then
          xor (allB x ⟨i.1, by omega⟩) (col x ⟨i.1, hi⟩)
        else
          allB x ⟨Round.jcL (q x) (h x) + i.1, by have := i.2; have := hcL_add_jcL_eq_uB (hq x) (h x); omega⟩)) :=
    congr
      (tabulate (fun x => Round.uB (q x) (h x))
        (fun x i => valOfBool
          (if hi : i.1 < Round.hcL (q x) (h x) then
            xor (allB x ⟨i.1, by omega⟩) (col x ⟨i.1, hi⟩)
          else
            allB x ⟨Round.jcL (q x) (h x) + i.1, by have := i.2; have := hcL_add_jcL_eq_uB (hq x) (h x); omega⟩))
        gUB hUB
        (let cI := finArgCtx Γ (fun x => Round.uB (q x) (h x)) hUB
         let sLT := subCtx cI (fun u => decide (u.i < Round.hcL (q u.x) (h u.x)) = true)
         let sGE := subCtx cI (fun u => decide (u.i < Round.hcL (q u.x) (h u.x)) = false)
         iteDep (Γ := cI) (c := fun u => decide (u.i < Round.hcL (q u.x) (h u.x)))
           (ltNat finIdx (liftFin gHc))
           (let gA : Gen sLT (fun z => valOfNat (if allB z.1.x ⟨z.1.i, by have := of_decide_eq_true z.2; omega⟩ then 1 else 0)) :=
              congr (getValD (liftSub (liftFin gAllB)) (liftSub finIdx)) (fun (z : sLT.X) => by
                have hi := of_decide_eq_true z.2
                have hlt : z.1.i < Round.hcL (q z.1.x) (h z.1.x) + Round.jcL (q z.1.x) (h z.1.x) + Round.jcL (q z.1.x) (h z.1.x) := by omega
                rw [valGetD_valOfBits _ _ hlt]; cases allB z.1.x ⟨z.1.i, hlt⟩ <;> rfl)
            let gC : Gen sLT (fun z => valOfNat (if col z.1.x ⟨z.1.i, of_decide_eq_true z.2⟩ then 1 else 0)) :=
              congr (getValD (liftSub (liftFin gCol)) (liftSub finIdx)) (fun (z : sLT.X) => by
                have hi := of_decide_eq_true z.2
                rw [valGetD_valOfBits _ _ hi]; cases col z.1.x ⟨z.1.i, hi⟩ <;> rfl)
            congr (xorNat gA gC) (fun (z : sLT.X) => by
              have hi : z.1.i < Round.hcL (q z.1.x) (h z.1.x) := of_decide_eq_true z.2
              have hlt : z.1.i < Round.hcL (q z.1.x) (h z.1.x) + Round.jcL (q z.1.x) (h z.1.x) + Round.jcL (q z.1.x) (h z.1.x) := by omega
              rw [dif_pos hi]
              cases allB z.1.x ⟨z.1.i, hlt⟩ <;> cases col z.1.x ⟨z.1.i, hi⟩ <;> rfl))
           (let gIdx := addNat (liftSub (liftFin gJc)) (liftSub finIdx)
            congr (getValD (liftSub (liftFin gAllB)) gIdx) (fun (z : sGE.X) => by
              have hni : ¬ z.1.i < Round.hcL (q z.1.x) (h z.1.x) := of_decide_eq_false z.2
              have hlt : Round.jcL (q z.1.x) (h z.1.x) + z.1.i <
                  Round.hcL (q z.1.x) (h z.1.x) + Round.jcL (q z.1.x) (h z.1.x) + Round.jcL (q z.1.x) (h z.1.x) := by
                have := hcL_add_jcL_eq_uB (hq z.1.x) (h z.1.x); have := z.1.hi; omega
              rw [dif_neg hni, valGetD_valOfBits _ _ hlt]))))
      (fun x => by simp [valOfBits, valOfFinVec, valOfList, Function.comp_def])
  congr (pair (emitBitsToLSB gUB hUB gPBits) (emitBitsToLSB gUB hUB gRBits)) (fun x => by
    obtain ⟨h1, h2⟩ := encBLC_of_altBits (hq x) (col x) (allB x)
    simp only [h1, h2])

/-- Helper: `testBit` of `hi * 2^m + lo` (`lo < 2^m`). -/
private lemma testBit_mul_two_pow_add {hi lo m k : ℕ} (hlo : lo < 2 ^ m) :
    (hi * 2 ^ m + lo).testBit k = if k < m then lo.testBit k else hi.testBit (k - m) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with hlt
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hdiv : (hi * 2 ^ m + lo) / 2 ^ k = hi * 2 ^ (m - k) + lo / 2 ^ k := by
      rw [hpow, show hi * (2 ^ k * 2 ^ (m - k)) = 2 ^ k * (hi * 2 ^ (m - k)) by ring,
        Nat.mul_add_div (Nat.two_pow_pos k)]
    have h2 : 2 ∣ hi * 2 ^ (m - k) := by
      have hm1 : 1 ≤ m - k := by omega
      have : 2 ^ (m - k) = 2 * 2 ^ (m - k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
      rw [this]; exact ⟨hi * 2 ^ (m - k - 1), by ring⟩
    rw [hdiv, Nat.add_mod, Nat.mod_eq_zero_of_dvd h2, zero_add, Nat.mod_mod]
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ m * 2 ^ (k - m) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul, show hi * 2 ^ m = 2 ^ m * hi by ring,
      Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt hlo, add_zero]

/-- Helper: `Prop21.bitsToGE` on `bitsEquivFin (addrExp q H) idx` equals `(a, (s1, s2))` for
`idx = a * (qSz * qSz) + (s1 * qSz + s2)`. -/
private lemma bitsToGE_bitsEquivFin_of_triple {q H : ℕ} (hq : 4095 ≤ q) (hH : H ≤ Depth.kk q)
    (a : Fin (Prop21.Mgrp q (Depth.kk q - H)))
    (s : Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)))
    (hidx : a.1 * (Prop21.qSz q (Depth.kk q - H) * Prop21.qSz q (Depth.kk q - H)) +
      (s.1.1 * Prop21.qSz q (Depth.kk q - H) + s.2.1) < 2 ^ Prop21.addrExp q H) :
    Prop21.bitsToGE hq hH (Prop21.bitsEquivFin (Prop21.addrExp q H) ⟨_, hidx⟩) = (a, s) := by
  have hsum : Prop21.gExp q (Depth.kk q - H) + 2 * Prop21.aExp q (Depth.kk q - H) = Prop21.addrExp q H :=
    Prop21.gExp_add_two_aExp_eq_addrExp hq hH
  have hsum2 : Prop21.addrExp q H = Prop21.gExp q (Depth.kk q - H) +
      (Prop21.aExp q (Depth.kk q - H) + Prop21.aExp q (Depth.kk q - H)) := by omega
  let a' : Fin (2 ^ Prop21.gExp q (Depth.kk q - H)) := a
  let s1' : Fin (2 ^ Prop21.aExp q (Depth.kk q - H)) := s.1
  let s2' : Fin (2 ^ Prop21.aExp q (Depth.kk q - H)) := s.2
  have hs_lt : s1'.1 * 2 ^ Prop21.aExp q (Depth.kk q - H) + s2'.1 <
      2 ^ (2 * Prop21.aExp q (Depth.kk q - H)) := by
    have h1 := Nat.mul_le_mul_right (2 ^ Prop21.aExp q (Depth.kk q - H)) s1'.2
    rw [Nat.succ_mul] at h1
    have h2 : 2 ^ (2 * Prop21.aExp q (Depth.kk q - H)) =
        2 ^ Prop21.aExp q (Depth.kk q - H) * 2 ^ Prop21.aExp q (Depth.kk q - H) := by
      rw [two_mul, pow_add]
    have hs2 : s2'.1 < 2 ^ Prop21.aExp q (Depth.kk q - H) := s2'.2
    omega
  rw [← Equiv.eq_symm_apply]
  funext b
  rw [bitsEquivFin_apply_eq_testBit]
  have hnum : a.1 * (Prop21.qSz q (Depth.kk q - H) * Prop21.qSz q (Depth.kk q - H)) +
      (s.1.1 * Prop21.qSz q (Depth.kk q - H) + s.2.1) =
      a'.1 * 2 ^ (2 * Prop21.aExp q (Depth.kk q - H)) +
        (s1'.1 * 2 ^ Prop21.aExp q (Depth.kk q - H) + s2'.1) := by
    change a'.1 * (2 ^ Prop21.aExp q (Depth.kk q - H) * 2 ^ Prop21.aExp q (Depth.kk q - H)) +
      (s1'.1 * 2 ^ Prop21.aExp q (Depth.kk q - H) + s2'.1) = _
    rw [← pow_add, two_mul]
  dsimp only
  rw [hnum, testBit_mul_two_pow_add hs_lt]
  have hrhs : (Prop21.bitsToGE hq hH).symm (a, s) b =
      Sum.elim (Prop21.bitsEquivFin (Prop21.gExp q (Depth.kk q - H)) a')
        (Sum.elim (Prop21.bitsEquivFin (Prop21.aExp q (Depth.kk q - H)) s1')
          (Prop21.bitsEquivFin (Prop21.aExp q (Depth.kk q - H)) s2'))
        ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
          (finSumFinEquiv.symm (finCongr hsum2 b))) := by
    simp only [Prop21.bitsToGE, Prop21.eAddrGE, Prop21.eAddrSplit,
      Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.sumArrowEquivProdArrow,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply, Equiv.coe_fn_symm_mk, Function.comp_apply, Equiv.sumCongr_apply,
      Prod.map_apply, Equiv.symm_symm]
    cases finSumFinEquiv.symm (finCongr hsum2 b) with
    | inl i =>
        simp only [Sum.map_inl, Equiv.refl_apply, Sum.elim_inl]
        rfl
    | inr k =>
        simp only [Sum.map_inr, Sum.elim_inr, Equiv.trans_apply, Equiv.apply_symm_apply]
        rfl
  rw [hrhs]
  by_cases hb1 : b.1 < Prop21.gExp q (Depth.kk q - H)
  · have hnot : ¬ Prop21.addrExp q H - 1 - b.1 < 2 * Prop21.aExp q (Depth.kk q - H) := by omega
    rw [if_neg hnot]
    have hleft : finSumFinEquiv.symm (finCongr hsum2 b) = .inl ⟨b.1, hb1⟩ := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp
    rw [hleft, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, Sum.elim_inl,
      bitsEquivFin_apply_eq_testBit]
    congr 1; dsimp only; omega
  · have hlt2 : Prop21.addrExp q H - 1 - b.1 < 2 * Prop21.aExp q (Depth.kk q - H) := by omega
    rw [if_pos hlt2, testBit_mul_two_pow_add s2'.2]
    have hb_ge : b.1 - Prop21.gExp q (Depth.kk q - H) <
        Prop21.aExp q (Depth.kk q - H) + Prop21.aExp q (Depth.kk q - H) := by
      have := b.2; omega
    have hright : finSumFinEquiv.symm (finCongr hsum2 b) =
        .inr ⟨b.1 - Prop21.gExp q (Depth.kk q - H), hb_ge⟩ := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp; omega
    rw [hright, Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
    by_cases hb2 : b.1 - Prop21.gExp q (Depth.kk q - H) < Prop21.aExp q (Depth.kk q - H)
    · have hnot2 : ¬ Prop21.addrExp q H - 1 - b.1 < Prop21.aExp q (Depth.kk q - H) := by omega
      rw [if_neg hnot2]
      have hl : finSumFinEquiv.symm ⟨b.1 - Prop21.gExp q (Depth.kk q - H), hb_ge⟩ =
          .inl ⟨b.1 - Prop21.gExp q (Depth.kk q - H), hb2⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp
      rw [hl, Sum.elim_inl, bitsEquivFin_apply_eq_testBit]
      congr 1; dsimp only; omega
    · have hlt3 : Prop21.addrExp q H - 1 - b.1 < Prop21.aExp q (Depth.kk q - H) := by
        have := b.2; omega
      rw [if_pos hlt3]
      have hr : finSumFinEquiv.symm ⟨b.1 - Prop21.gExp q (Depth.kk q - H), hb_ge⟩ =
          .inr ⟨b.1 - Prop21.gExp q (Depth.kk q - H) - Prop21.aExp q (Depth.kk q - H), by omega⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp; omega
      rw [hr, Sum.elim_inr, bitsEquivFin_apply_eq_testBit]
      congr 1; dsimp only; omega

/-- Emit `valOfPair (valOfNat pEnc) (valOfNat rEnc)` for `packedChildDescC`:
given `(a, (s1, s2))` at height `H`, maps `alt = (Prop21.altToGE hq hH).symm (a, (s1, s2))` to
`(encBLC hq H alt.1, encBLC hq H (Prog.nbr col alt.1 alt.2))`. -/
def emitPackedChildIdx {Γ : GenCtx} {q H : Γ.X → ℕ}
    (hq : ∀ x, 4095 ≤ q x) (hH : ∀ x, H x ≤ Depth.kk (q x))
    {col : ∀ x, Fin (Round.hcL (q x) (H x)) → Bool}
    {a : ∀ x, Fin (Prop21.Mgrp (q x) (Depth.kk (q x) - H x))}
    {s : ∀ x, Fin (Prop21.qSz (q x) (Depth.kk (q x) - H x)) ×
      Fin (Prop21.qSz (q x) (Depth.kk (q x) - H x))}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (H x)))
    (hAddr : Small Γ (fun x => Prop21.addrExp (q x) (H x)))
    (gCol : Gen Γ (fun x => valOfBits (col x)))
    (gA : Gen Γ (fun x => valOfNat (a x).1))
    (gS1 : Gen Γ (fun x => valOfNat (s x).1.1))
    (gS2 : Gen Γ (fun x => valOfNat (s x).2.1)) :
    Gen Γ (fun x =>
      let alt := (Prop21.altToGE (hq x) (hH x)).symm (a x, s x)
      valOfPair
        (valOfNat (encBLC (hq x) (H x) alt.1).1)
        (valOfNat (encBLC (hq x) (H x) (Prog.nbr (col x) alt.1 alt.2)).1)) :=
  have hUB : Small Γ (fun x => Round.uB (q x) (H x)) :=
    Small.mono hAddr (fun x => by
      have h1 := hcL_add_jcL_eq_uB (hq x) (H x)
      unfold Prop21.addrExp; omega)
  have hAExp : Small Γ (fun x => Prop21.aExp (q x) (Depth.kk (q x) - H x)) :=
    Small.mono hAddr (fun x => by
      have := Prop21.gExp_add_two_aExp_eq_addrExp (hq x) (hH x); omega)
  let gJ := subNat (depthKK gQ) gH
  let gQSz : Gen Γ (fun x => valOfNat (Prop21.qSz (q x) (Depth.kk (q x) - H x))) :=
    congr (shiftLNat (constNat 1) (Gen.aExp gQ gJ) hAExp) (fun x => by simp [Prop21.qSz])
  let gIdxNat : Gen Γ (fun x =>
      valOfNat ((a x).1 * (Prop21.qSz (q x) (Depth.kk (q x) - H x) * Prop21.qSz (q x) (Depth.kk (q x) - H x)) +
        ((s x).1.1 * Prop21.qSz (q x) (Depth.kk (q x) - H x) + (s x).2.1))) :=
    addNat (mulNat gA (mulNat gQSz gQSz)) (addNat (mulNat gS1 gQSz) gS2)
  have hIdxLt : ∀ x,
      (a x).1 * (Prop21.qSz (q x) (Depth.kk (q x) - H x) * Prop21.qSz (q x) (Depth.kk (q x) - H x)) +
        ((s x).1.1 * Prop21.qSz (q x) (Depth.kk (q x) - H x) + (s x).2.1) <
      2 ^ Prop21.addrExp (q x) (H x) := fun x => by
    have hpow : 2 ^ Prop21.addrExp (q x) (H x) =
        Prop21.Mgrp (q x) (Depth.kk (q x) - H x) *
          (Prop21.qSz (q x) (Depth.kk (q x) - H x) * Prop21.qSz (q x) (Depth.kk (q x) - H x)) := by
      have h1 := Prop21.gExp_add_two_aExp_eq_addrExp (hq x) (hH x)
      rw [← h1, pow_add, two_mul, pow_add]; rfl
    rw [hpow]
    have hqpos := (s x).2.2
    have hs1 : (s x).1.1 * Prop21.qSz (q x) (Depth.kk (q x) - H x) + (s x).2.1 <
        Prop21.qSz (q x) (Depth.kk (q x) - H x) * Prop21.qSz (q x) (Depth.kk (q x) - H x) := by
      have hm := Nat.mul_le_mul_right (Prop21.qSz (q x) (Depth.kk (q x) - H x)) (s x).1.2
      rw [Nat.succ_mul] at hm; omega
    have hm := Nat.mul_le_mul_right
      (Prop21.qSz (q x) (Depth.kk (q x) - H x) * Prop21.qSz (q x) (Depth.kk (q x) - H x)) (a x).2
    rw [Nat.succ_mul] at hm; omega
  let gBits := emitNatToMSBBits hIdxLt (Gen.addrExp gQ gH) hAddr gIdxNat
  let gAllB : Gen Γ (fun x =>
      valOfBits (fun i : Fin (Round.hcL (q x) (H x) + Round.jcL (q x) (H x) + Round.jcL (q x) (H x)) =>
        Prop21.bitsEquivFin (Prop21.addrExp (q x) (H x)) ⟨_, hIdxLt x⟩
          (finCongr (by unfold Prop21.addrExp; omega) i))) :=
    congr gBits (fun x => by
      simp only [valOfBits, valOfFinVec, valOfList, List.map_ofFn, Function.comp_def]
      congr 1; apply List.ext_getElem
      · simp [Prop21.addrExp]; omega
      · intro i _ _; simp [finCongr_apply])
  congr (emitEncBLCPair hq gQ gH hUB gCol gAllB) (fun x => by
    have hge := bitsToGE_bitsEquivFin_of_triple (hq x) (hH x) (a x) (s x) (hIdxLt x)
    have haddr : Round.hcL (q x) (H x) + Round.jcL (q x) (H x) + Round.jcL (q x) (H x) =
        Prop21.addrExp (q x) (H x) := by unfold Prop21.addrExp; omega
    have halt : (Prop21.altToGE (hq x) (hH x)).symm (a x, s x) =
        (fun w => Prop21.bitsEquivFin (Prop21.addrExp (q x) (H x)) ⟨_, hIdxLt x⟩
            (finCongr haddr (finSumFinEquiv (.inl (finSumFinEquiv w)))),
         fun u => Prop21.bitsEquivFin (Prop21.addrExp (q x) (H x)) ⟨_, hIdxLt x⟩
            (finCongr haddr (finSumFinEquiv (.inr u)))) := by
      rw [← hge, Prop21.altToGE, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
      refine Prod.ext (funext fun w => ?_) (funext fun u => ?_) <;>
        simp [Prop21.altToBits, Prop21.eAddrFin]
    rw [halt])

private lemma round_KL_pos (q : ℕ) : 0 < Round.KL q := by
  unfold Round.KL; positivity

private lemma valOfBits_eq_arr {n : ℕ} (b : Fin n → Bool) :
    valOfBits b = Val.arr (List.ofFn (fun i => valOfBool (b i))) := by
  simp [valOfBits, valOfFinVec, valOfList]; rfl

/-- Extract the leaf grid array `valGetD (valOfFDesc 1 desc) 2` as a nested `valOfFinVec` of bit strings. -/
lemma valGetD_valOfFDesc_one_two {q : ℕ} (desc : Round.FDesc (polyWalshFamC q) 1) :
    valGetD (valOfFDesc 1 desc) 2 =
      valOfFinVec
        (fun i : Fin ((Round.shp q).R 0) =>
          valOfFinVec (fun j : Fin ((Round.shp q).R 0) => valOfBits (desc.2 (i, j))) _root_.id)
        _root_.id := by
  simp only [valOfFDesc, valOfTriple, valGetD_arr, List.getD_cons_succ, List.getD_cons_zero,
    valOfFinVec, valOfList, List.map_ofFn, Function.comp_def, _root_.id]

private lemma leaf_addr_sum_eq {q : ℕ} (hq : 4095 ≤ q) :
    Round.hcL q 0 + Round.jcL q 0 + Round.jcL q 0 = CompileV3.ahKC q + CompileV3.alKC q := by
  have h1 := Prop21.hcL_zero_add_two_jcL_zero hq
  have h2 := ahKC_add_alKC hq
  omega

/-- Helper: emit one in-bounds cell `(hi, loKL)` of `leafMatComp`. -/
private def emitLeafMatCell {Γ : GenCtx} {q iIdx jIdx : Γ.X → ℕ}
    (hq : ∀ x, 4095 ≤ q x)
    (hHiLt : ∀ x, iIdx x < 2 ^ CompileV3.ahKC (q x))
    (hLoKL : ∀ x, jIdx x < 2 ^ CompileV3.alKC (q x) * Round.KL (q x))
    {desc : ∀ x, Round.FDesc (polyWalshFamC (q x)) 1}
    {col : ∀ x, Fin (Round.hcL (q x) 0) → Bool}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gAh : Gen Γ (fun x => valOfNat (CompileV3.ahKC (q x))))
    (gAl : Gen Γ (fun x => valOfNat (CompileV3.alKC (q x))))
    (gKL : Gen Γ (fun x => valOfNat (Round.KL (q x))))
    (hAh : Small Γ (fun x => CompileV3.ahKC (q x)))
    (hAl : Small Γ (fun x => CompileV3.alKC (q x)))
    (hUB : Small Γ (fun x => Round.uB (q x) 0))
    (gI : Gen Γ (fun x => valOfNat (iIdx x)))
    (gJ : Gen Γ (fun x => valOfNat (jIdx x)))
    (gCol : Gen Γ (fun x => valOfBits (col x)))
    (gGrid : Gen Γ (fun x =>
      valOfFinVec
        (fun i : Fin ((Round.shp (q x)).R 0) =>
          valOfFinVec (fun j : Fin ((Round.shp (q x)).R 0) => valOfBits ((desc x).2 (i, j))) _root_.id)
        _root_.id)) :
    Gen Γ (fun x =>
      valOfZMod2 (bv (leafTableOfDescC (hq x) (desc x) (col x)
        (Prop21.bitsEquivFin (CompileV3.ahKC (q x)) ⟨iIdx x, hHiLt x⟩)
        (eOutC (CompileV3.alKC (q x)) (Round.KL (q x)) ⟨jIdx x, hLoKL x⟩).1
        (eOutC (CompileV3.alKC (q x)) (Round.KL (q x)) ⟨jIdx x, hLoKL x⟩).2))) :=
  have hLoLt : ∀ x, jIdx x / Round.KL (q x) < 2 ^ CompileV3.alKC (q x) :=
    fun x => (Nat.div_lt_iff_lt_mul (round_KL_pos _)).2 (hLoKL x)
  let gHiB := emitNatToMSBBits hHiLt gAh hAh gI
  let gLoB := emitNatToMSBBits hLoLt gAl hAl (divNat gJ gKL)
  let gKBit := modNat gJ gKL
  let gAllB : Gen Γ (fun x =>
      valOfBits (fun t : Fin (Round.hcL (q x) 0 + Round.jcL (q x) 0 + Round.jcL (q x) 0) =>
        Sum.elim (Prop21.bitsEquivFin (CompileV3.ahKC (q x)) ⟨iIdx x, hHiLt x⟩)
          (Prop21.bitsEquivFin (CompileV3.alKC (q x)) ⟨jIdx x / Round.KL (q x), hLoLt x⟩)
          ((@finSumFinEquiv (CompileV3.ahKC (q x)) (CompileV3.alKC (q x))).symm
            (finCongr (leaf_addr_sum_eq (hq x)) t)))) :=
    congr (appendArrB (congr gHiB (fun _ => valOfBits_eq_arr _))
      (congr gLoB (fun _ => valOfBits_eq_arr _)))
      (fun x => by
        rw [valOfBits_eq_arr]
        congr 1; apply List.ext_getElem
        · have hsum := leaf_addr_sum_eq (hq x)
          simp; omega
        · intro t ht1 ht2
          rw [List.getElem_ofFn]
          by_cases hlt : t < CompileV3.ahKC (q x)
          · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
            have hs : (@finSumFinEquiv (CompileV3.ahKC (q x)) (CompileV3.alKC (q x))).symm
                (finCongr (leaf_addr_sum_eq (hq x)) ⟨t, by simpa using ht2⟩) = .inl ⟨t, hlt⟩ := by
              apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp
            rw [hs]; rfl
          · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
            have hsub : t - CompileV3.ahKC (q x) < CompileV3.alKC (q x) := by
              have hsum := leaf_addr_sum_eq (hq x); simp at ht2; omega
            have hs : (@finSumFinEquiv (CompileV3.ahKC (q x)) (CompileV3.alKC (q x))).symm
                (finCongr (leaf_addr_sum_eq (hq x)) ⟨t, by simpa using ht2⟩) =
                .inr ⟨t - CompileV3.ahKC (q x), hsub⟩ := by
              apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp; omega
            rw [hs]; simp only [List.length_ofFn, Sum.elim_inr])
  let gPR := emitEncBLCPair hq gQ (constNat 0) hUB gCol gAllB
  congr (getValD (getValD (getValD gGrid (fst gPR)) (snd gPR)) gKBit) (fun x => by
    have halt : altOfLeafAddrC (hq x)
        (Prop21.bitsEquivFin (CompileV3.ahKC (q x)) ⟨iIdx x, hHiLt x⟩)
        (Prop21.bitsEquivFin (CompileV3.alKC (q x)) ⟨jIdx x / Round.KL (q x), hLoLt x⟩) =
        (fun w => Sum.elim (Prop21.bitsEquivFin (CompileV3.ahKC (q x)) ⟨iIdx x, hHiLt x⟩)
          (Prop21.bitsEquivFin (CompileV3.alKC (q x)) ⟨jIdx x / Round.KL (q x), hLoLt x⟩)
          ((@finSumFinEquiv (CompileV3.ahKC (q x)) (CompileV3.alKC (q x))).symm
            (finCongr (leaf_addr_sum_eq (hq x)) (finSumFinEquiv (.inl (finSumFinEquiv w))))),
         fun u => Sum.elim (Prop21.bitsEquivFin (CompileV3.ahKC (q x)) ⟨iIdx x, hHiLt x⟩)
          (Prop21.bitsEquivFin (CompileV3.alKC (q x)) ⟨jIdx x / Round.KL (q x), hLoLt x⟩)
          ((@finSumFinEquiv (CompileV3.ahKC (q x)) (CompileV3.alKC (q x))).symm
            (finCongr (leaf_addr_sum_eq (hq x)) (finSumFinEquiv (.inr u))))) := by
      refine Prod.ext (funext fun w => ?_) (funext fun u => ?_) <;>
        simp [altOfLeafAddrC, eLeafAddrC]
    have heout1 : (eOutC (CompileV3.alKC (q x)) (Round.KL (q x)) ⟨jIdx x, hLoKL x⟩).1 =
        Prop21.bitsEquivFin (CompileV3.alKC (q x)) ⟨jIdx x / Round.KL (q x), hLoLt x⟩ := by
      simp [eOutC, finProdFinEquiv_symm_apply, Fin.divNat]
    have heout2 : (eOutC (CompileV3.alKC (q x)) (Round.KL (q x)) ⟨jIdx x, hLoKL x⟩).2 =
        ⟨jIdx x % Round.KL (q x), Nat.mod_lt _ (round_KL_pos _)⟩ := by
      ext; simp [eOutC, finProdFinEquiv_symm_apply, Fin.modNat]
    have hbit : ∀ b : Bool, valOfBool b = valOfZMod2 (bv b) := fun b => by cases b <;> rfl
    dsimp only
    rw [valGetD_valOfFinVec _ _ _ (encBLC (hq x) 0 _).2,
      valGetD_valOfFinVec _ _ _ (encBLC (hq x) 0 _).2]
    dsimp only [_root_.id]
    rw [valGetD_valOfBits _ _ (Nat.mod_lt _ (round_KL_pos _))]
    simp only [leafTableOfDescC, Node.altsG, heout1, heout2, halt]
    exact hbit _)

/-- Helper: emit one entry `(i, j)` of `tableMatFComp` parameterized over abstract `(ah, al, K)`
so `iteDep` never unfolds `ahKC`/`alKC`/`Round.MkExp`. -/
private def emitTableMatEntry {Γ : GenCtx} {ah al K : Γ.X → ℕ}
    {tf : ∀ x, Bits (Fin (ah x)) → Bits (Fin (al x)) → Fin (K x) → ZMod 2}
    {i j : ∀ x, Fin (LeafCall.wd (ah x) (al x) (K x))}
    (gPowAh : Gen Γ (fun x => valOfNat (2 ^ ah x)))
    (gPowAlK : Gen Γ (fun x => valOfNat (2 ^ al x * K x)))
    (gI : Gen Γ (fun x => valOfNat (i x).1))
    (gJ : Gen Γ (fun x => valOfNat (j x).1))
    (gCell : Gen (subCtx Γ (fun x => decide ((i x).1 < 2 ^ ah x ∧ (j x).1 < 2 ^ al x * K x) = true))
      (fun z => valOfZMod2 (tf z.1
        (Prop21.bitsEquivFin (ah z.1) ⟨(i z.1).1, (of_decide_eq_true z.2).1⟩)
        (eOutC (al z.1) (K z.1) ⟨(j z.1).1, (of_decide_eq_true z.2).2⟩).1
        (eOutC (al z.1) (K z.1) ⟨(j z.1).1, (of_decide_eq_true z.2).2⟩).2))) :
    Gen Γ (fun x => valOfZMod2 (tableMatFComp (tf x) (i x) (j x))) :=
  iteDep (Γ := Γ)
    (c := fun x => decide ((i x).1 < 2 ^ ah x ∧ (j x).1 < 2 ^ al x * K x))
    (f := fun x => valOfZMod2 (tableMatFComp (tf x) (i x) (j x)))
    (congr (andBool (ltNat gI gPowAh) (ltNat gJ gPowAlK))
      (fun _ => by simp [Bool.decide_and]))
    (congr gCell (fun z => by
      have hcond := of_decide_eq_true z.2
      unfold tableMatFComp
      rw [Matrix.of_apply, dif_pos hcond]))
    (congr (constNat 0) (fun z => by
      have hnot := of_decide_eq_false z.2
      unfold tableMatFComp
      rw [Matrix.of_apply, dif_neg hnot]; rfl))

/-- Emit `valOfZMod2Mat (leafMatComp (hq x) (desc x) (col x))` from the leaf grid array
`valGetD (valOfFDesc 1 (desc x)) 2` (see `valGetD_valOfFDesc_one_two`) and `valOfBits (col x)`. -/
def emitLeafMatComp {Γ : GenCtx} {q : Γ.X → ℕ} (hq : ∀ x, 4095 ≤ q x) (hqSmall : Small Γ q)
    {desc : ∀ x, Round.FDesc (polyWalshFamC (q x)) 1}
    {col : ∀ x, Fin (Round.hcL (q x) 0) → Bool}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gGrid : Gen Γ (fun x =>
      valOfFinVec
        (fun i : Fin ((Round.shp (q x)).R 0) =>
          valOfFinVec (fun j : Fin ((Round.shp (q x)).R 0) => valOfBits ((desc x).2 (i, j))) _root_.id)
        _root_.id))
    (gCol : Gen Γ (fun x => valOfBits (col x)))
    (hWLeaf : Small Γ (fun x => CompileV3.wLeafC (q x))) :
    Gen Γ (fun x => valOfZMod2Mat (leafMatComp (hq x) (desc x) (col x))) :=
  have hAh : Small Γ (fun x => CompileV3.ahKC (q x)) :=
    Small.mono hWLeaf (fun x => le_trans (le_of_lt Nat.lt_two_pow_self) (le_max_left _ _))
  have hAl : Small Γ (fun x => CompileV3.alKC (q x)) :=
    Small.mono hWLeaf (fun x => by
      have hKL : 1 ≤ Round.KL (q x) := round_KL_pos (q x)
      calc CompileV3.alKC (q x) ≤ 2 ^ CompileV3.alKC (q x) := le_of_lt Nat.lt_two_pow_self
        _ ≤ 2 ^ CompileV3.alKC (q x) * Round.KL (q x) := Nat.le_mul_of_pos_right _ hKL
        _ ≤ CompileV3.wLeafC (q x) := le_max_right _ _)
  have hUB : Small Γ (fun x => Round.uB (q x) 0) :=
    Small.mono (Small.add hAh hAl) (fun x => by
      have h1 := hcL_add_jcL_eq_uB (hq x) 0
      have h2 := leaf_addr_sum_eq (hq x)
      omega)
  let gAh : Gen Γ (fun x => valOfNat (CompileV3.ahKC (q x))) :=
    congr (Gen.ahKC gQ hqSmall) (fun x => by rw [ahKVal_eq_ahK (hq x), ahKC_eq_ahK (hq x)])
  let gAl : Gen Γ (fun x => valOfNat (CompileV3.alKC (q x))) :=
    congr (Gen.alKC gQ hqSmall) (fun x => by rw [alKVal_eq_alK (hq x), alKC_eq_alK (hq x)])
  let gKL := roundKL gQ
  let gWLeaf : Gen Γ (fun x => valOfNat (CompileV3.wLeafC (q x))) :=
    congr (Gen.wLeafC gQ hqSmall) (fun x => by rw [wLeafVal_eq_wLeaf (hq x), ← wLeafC_eq_wLeaf (hq x)])
  let gPowAh : Gen Γ (fun x => valOfNat (2 ^ CompileV3.ahKC (q x))) :=
    congr (shiftLNat (constNat 1) gAh hAh) (fun x => by simp)
  let gPowAlKL : Gen Γ (fun x => valOfNat (2 ^ CompileV3.alKC (q x) * Round.KL (q x))) :=
    mulNat (congr (shiftLNat (constNat 1) gAl hAl) (fun x => by simp)) gKL
  congr
    (tabulate (fun x => CompileV3.wLeafC (q x))
      (fun x i => valOfFinVec (fun j => valOfZMod2 (leafMatComp (hq x) (desc x) (col x) i j)) _root_.id)
      gWLeaf hWLeaf
      (let cI := finArgCtx Γ (fun x => CompileV3.wLeafC (q x)) hWLeaf
       have hWLeafI : Small cI (fun u => CompileV3.wLeafC (q u.x)) := small_liftFin hWLeaf hWLeaf
       congr
         (tabulate (Γ := cI) (fun u => CompileV3.wLeafC (q u.x))
           (fun u j => valOfZMod2 (leafMatComp (hq u.x) (desc u.x) (col u.x) ⟨u.i, u.hi⟩ j))
           (liftFin gWLeaf) hWLeafI
           (let cJ := finArgCtx cI (fun u => CompileV3.wLeafC (q u.x)) hWLeafI
            let sc := subCtx cJ (fun v => decide (v.x.i < 2 ^ CompileV3.ahKC (q v.x.x) ∧
                v.i < 2 ^ CompileV3.alKC (q v.x.x) * Round.KL (q v.x.x)) = true)
            have hAhSc : Small sc (fun z => CompileV3.ahKC (q z.1.x.x)) := by
              rcases hAh with ⟨c, hc⟩; exact ⟨c, fun z => hc z.1.x.x⟩
            have hAlSc : Small sc (fun z => CompileV3.alKC (q z.1.x.x)) := by
              rcases hAl with ⟨c, hc⟩; exact ⟨c, fun z => hc z.1.x.x⟩
            have hUBSc : Small sc (fun z => Round.uB (q z.1.x.x) 0) := by
              rcases hUB with ⟨c, hc⟩; exact ⟨c, fun z => hc z.1.x.x⟩
            emitTableMatEntry (Γ := cJ)
              (ah := fun v => CompileV3.ahKC (q v.x.x))
              (al := fun v => CompileV3.alKC (q v.x.x))
              (K := fun v => Round.KL (q v.x.x))
              (tf := fun v hi lo k => bv (leafTableOfDescC (hq v.x.x) (desc v.x.x) (col v.x.x) hi lo k))
              (i := fun v => ⟨v.x.i, v.x.hi⟩) (j := fun v => ⟨v.i, v.hi⟩)
              (liftFin (liftFin gPowAh)) (liftFin (liftFin gPowAlKL))
              (liftFin finIdx) finIdx
              (emitLeafMatCell (Γ := sc) (fun z => hq z.1.x.x)
                (fun z => (of_decide_eq_true z.2).1) (fun z => (of_decide_eq_true z.2).2)
                (desc := fun z => desc z.1.x.x) (col := fun z => col z.1.x.x)
                (liftSub (liftFin (liftFin gQ))) (liftSub (liftFin (liftFin gAh)))
                (liftSub (liftFin (liftFin gAl))) (liftSub (liftFin (liftFin gKL)))
                hAhSc hAlSc hUBSc (liftSub (liftFin finIdx)) (liftSub finIdx)
                (liftSub (liftFin (liftFin gCol))) (liftSub (liftFin (liftFin gGrid))))))
         (fun u => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
    (fun x => by
      rw [valOfFinVec_id_left]
      simp [valOfZMod2Mat, valOfFinVec, valOfList])

/-- Helper: XOR-sum of a `Fin n → ZMod 2` sequence via `Gen.scan`. -/
private def zmod2PrefixSum {n : ℕ} (f : Fin n → ZMod 2) : ℕ → ZMod 2
  | 0 => 0
  | i + 1 => zmod2PrefixSum f i + if h : i < n then f ⟨i, h⟩ else 0

private lemma zmod2PrefixSum_full (n : ℕ) (f : Fin n → ZMod 2) :
    zmod2PrefixSum f n = ∑ i : Fin n, f i := by
  suffices ∀ m (hm : m ≤ n), zmod2PrefixSum f m = ∑ i : Fin m, f ⟨i.1, lt_of_lt_of_le i.2 hm⟩ by
    simpa using this n le_rfl
  intro m hm
  induction m with
  | zero => simp [zmod2PrefixSum]
  | succ m ih =>
      rw [zmod2PrefixSum, dif_pos (by omega), Fin.sum_univ_castSucc, ih (by omega)]
      rfl

/-- Emit `valOfZMod2 (∑ i : Fin (n x), f x i)` via `Gen.scan`. -/
def emitSumZMod2 {Γ : GenCtx} (n : Γ.X → ℕ) (f : ∀ x, Fin (n x) → ZMod 2)
    (gN : Gen Γ (fun x => valOfNat (n x))) (hN : Small Γ n)
    (gElem : Gen (finArgCtx Γ n hN) (fun z => valOfZMod2 (f z.x ⟨z.i, z.hi⟩))) :
    Gen Γ (fun x => valOfZMod2 (∑ i : Fin (n x), f x i)) :=
  have hStateSmall : ∃ c, ∀ x i, i ≤ n x → (valOfZMod2 (zmod2PrefixSum (f x) i)).bitLen ≤ polyBd c (Γ.size x) :=
    ⟨4, fun x i _ => by
      have hlt : (zmod2PrefixSum (f x) i).val < 2 := ZMod.val_lt _
      have hle : (zmod2PrefixSum (f x) i).val ≤ 1 := by omega
      have hsz : (zmod2PrefixSum (f x) i).val.size ≤ 1 := by
        have := nat_size_mono' hle; exact le_trans this (by decide)
      unfold valOfZMod2; rw [bitLen_valOfNat]
      have h2 : 16 ≤ (Γ.size x + 2) ^ 4 := by
        have hbase : 2 ≤ Γ.size x + 2 := by omega
        calc 16 = 2 ^ 4 := by decide
          _ ≤ (Γ.size x + 2) ^ 4 := Nat.pow_le_pow_left hbase 4
      unfold polyBd; omega⟩
  congr
    (scan n (fun x i => valOfZMod2 (zmod2PrefixSum (f x) i)) gN hN
      (congr (constNat 0) (fun _ => rfl)) hStateSmall
      (let sc := scanStepCtx Γ n (fun x i => valOfZMod2 (zmod2PrefixSum (f x) i)) hN hStateSmall
       let gCur : Gen sc (fun z => valOfZMod2 (f z.x ⟨z.i, z.hi⟩)) :=
         precomp (Γ₁ := sc) (Γ₂ := finArgCtx Γ n hN)
           (h := fun z => ⟨z.x, z.i, z.hi⟩) (pair scanOrig scanIdx) Small.size gElem
       congr (xorNat scanState gCur) (fun z => by
         rw [zmod2PrefixSum, dif_pos z.hi]
         have h1 : ∀ a b : ZMod 2, valOfNat (a.val ^^^ b.val) = valOfZMod2 (a + b) := by
           intro a b; fin_cases a <;> fin_cases b <;> decide
         exact h1 _ _)))
    (fun x => by rw [zmod2PrefixSum_full])

/-- Helper: emit one parity cell `(r, s)` of `Parity.encVal` for `kIdx ≥ q * q`. -/
private def emitBankDataParityCell {Γ : GenCtx} {q H wd : Γ.X → ℕ}
    {Ga : ∀ x, Fin (q x) × Fin (q x) → Fin (H x) → Matrix (Fin (wd x)) (Fin (wd x)) (ZMod 2)}
    {cIdx : ∀ x, Fin (H x)}
    {kIdx : ∀ x, Fin (q x * q x + (q x + q x))}
    (hge : ∀ x, ¬ (kIdx x).1 < q x * q x)
    {rIdx sIdx : ∀ x, Fin (wd x)}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gQ2 : Gen Γ (fun x => valOfNat (q x * q x)))
    (hQ : Small Γ q)
    (gC : Gen Γ (fun x => valOfNat (cIdx x).1))
    (gK : Gen Γ (fun x => valOfNat (kIdx x).1))
    (gR : Gen Γ (fun x => valOfNat (rIdx x).1))
    (gS : Gen Γ (fun x => valOfNat (sIdx x).1))
    (gGA : Gen Γ (fun x =>
      valOfFinVec (fun pIdx : Fin (q x * q x) =>
        valOfFinVec (fun c : Fin (H x) =>
          valOfZMod2Mat (Ga x (finProdFinEquiv.symm pIdx) c)) _root_.id) _root_.id)) :
    Gen Γ (fun x =>
      valOfZMod2 (Parity.encVal (fun p => Ga x p (cIdx x)) ((Supply.encFin (q x)).symm (kIdx x)) (rIdx x) (sIdx x))) :=
  let scR := subCtx Γ (fun x => decide ((kIdx x).1 < q x * q x + q x) = true)
  let scC := subCtx Γ (fun x => decide ((kIdx x).1 < q x * q x + q x) = false)
  have hQscR : Small scR (fun z => q z.1) := by rcases hQ with ⟨c, hc⟩; exact ⟨c, fun z => hc z.1⟩
  have hQscC : Small scC (fun z => q z.1) := by rcases hQ with ⟨c, hc⟩; exact ⟨c, fun z => hc z.1⟩
  iteDep (Γ := Γ) (c := fun x => decide ((kIdx x).1 < q x * q x + q x))
    (ltNat gK (addNat gQ2 gQ))
    (let gRowIdx := subNat (liftSub gK) (liftSub gQ2)
     congr
       (emitSumZMod2 (Γ := scR) (fun z => q z.1)
         (fun z j =>
           let rowI : Fin (q z.1) := ⟨(kIdx z.1).1 - q z.1 * q z.1, by
             have h1 := hge z.1; have h2 := of_decide_eq_true z.2; omega⟩
           Ga z.1 (rowI, j) (cIdx z.1) (rIdx z.1) (sIdx z.1))
         (liftSub gQ) hQscR
         (let cJ := finArgCtx scR (fun z => q z.1) hQscR
          let gPIdx := addNat (mulNat (liftFin gRowIdx) (liftFin (liftSub gQ))) finIdx
          congr (getValD (getValD (getValD (getValD (liftFin (liftSub gGA)) gPIdx)
            (liftFin (liftSub gC))) (liftFin (liftSub gR))) (liftFin (liftSub gS)))
            (fun (u : cJ.X) => by
              have h1 := hge u.x.1; have h2 := of_decide_eq_true u.x.2
              have hri : (kIdx u.x.1).1 - q u.x.1 * q u.x.1 < q u.x.1 := by omega
              have hplt : ((kIdx u.x.1).1 - q u.x.1 * q u.x.1) * q u.x.1 + u.i < q u.x.1 * q u.x.1 := by
                have hm := Nat.mul_le_mul_right (q u.x.1) hri; rw [Nat.succ_mul] at hm; have := u.hi; omega
              have hp : finProdFinEquiv.symm (⟨_, hplt⟩ : Fin (q u.x.1 * q u.x.1)) =
                  (⟨(kIdx u.x.1).1 - q u.x.1 * q u.x.1, hri⟩, ⟨u.i, u.hi⟩) := by
                apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
                simp [finProdFinEquiv_apply_val]; ring
              rw [valGetD_valOfFinVec _ _ _ hplt, valGetD_valOfFinVec _ _ _ (cIdx u.x.1).2]
              unfold valOfZMod2Mat
              rw [valGetD_valOfFinVec _ _ _ (rIdx u.x.1).2, valGetD_valOfFinVec _ _ _ (sIdx u.x.1).2]
              dsimp only [_root_.id]; rw [hp])))
       (fun (z : scR.X) => by
         have h1 := hge z.1; have h2 := of_decide_eq_true z.2
         have hri : (kIdx z.1).1 - q z.1 * q z.1 < q z.1 := by omega
         have henc : (Supply.encFin (q z.1)).symm (kIdx z.1) = .inr (.inl ⟨_, hri⟩) := by
           apply (Supply.encFin (q z.1)).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
           simp [Supply.encFin]; omega
         simp [henc, Parity.encVal, Matrix.sum_apply]))
    (let gColIdx := subNat (liftSub gK) (addNat (liftSub gQ2) (liftSub gQ))
     congr
       (emitSumZMod2 (Γ := scC) (fun z => q z.1)
         (fun z i =>
           let colJ : Fin (q z.1) := ⟨(kIdx z.1).1 - (q z.1 * q z.1 + q z.1), by
             have h2 := of_decide_eq_false z.2; have hlt := (kIdx z.1).2; omega⟩
           Ga z.1 (i, colJ) (cIdx z.1) (rIdx z.1) (sIdx z.1))
         (liftSub gQ) hQscC
         (let cI := finArgCtx scC (fun z => q z.1) hQscC
          let gPIdx := addNat (mulNat finIdx (liftFin (liftSub gQ))) (liftFin gColIdx)
          congr (getValD (getValD (getValD (getValD (liftFin (liftSub gGA)) gPIdx)
            (liftFin (liftSub gC))) (liftFin (liftSub gR))) (liftFin (liftSub gS)))
            (fun (u : cI.X) => by
              have h2 := of_decide_eq_false u.x.2; have hlt := (kIdx u.x.1).2
              have hcj : (kIdx u.x.1).1 - (q u.x.1 * q u.x.1 + q u.x.1) < q u.x.1 := by omega
              have hplt : u.i * q u.x.1 + ((kIdx u.x.1).1 - (q u.x.1 * q u.x.1 + q u.x.1)) < q u.x.1 * q u.x.1 := by
                have hm := Nat.mul_le_mul_right (q u.x.1) u.hi; rw [Nat.succ_mul] at hm; omega
              have hp : finProdFinEquiv.symm (⟨_, hplt⟩ : Fin (q u.x.1 * q u.x.1)) =
                  (⟨u.i, u.hi⟩, ⟨(kIdx u.x.1).1 - (q u.x.1 * q u.x.1 + q u.x.1), hcj⟩) := by
                apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
                simp [finProdFinEquiv_apply_val]; ring
              rw [valGetD_valOfFinVec _ _ _ hplt, valGetD_valOfFinVec _ _ _ (cIdx u.x.1).2]
              unfold valOfZMod2Mat
              rw [valGetD_valOfFinVec _ _ _ (rIdx u.x.1).2, valGetD_valOfFinVec _ _ _ (sIdx u.x.1).2]
              dsimp only [_root_.id]; rw [hp])))
       (fun (z : scC.X) => by
         have h2 := of_decide_eq_false z.2; have hlt := (kIdx z.1).2
         have hcj : (kIdx z.1).1 - (q z.1 * q z.1 + q z.1) < q z.1 := by omega
         have henc : (Supply.encFin (q z.1)).symm (kIdx z.1) = .inr (.inr ⟨_, hcj⟩) := by
           apply (Supply.encFin (q z.1)).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
           simp [Supply.encFin]; omega
         simp [henc, Parity.encVal, Matrix.sum_apply]))

/-- Emit `Supply.bankData (Supply.evE q H) G` for all `a : Fin M`, `e : Fin (H * (q*q + (q+q)))`,
returning `valOfFinVec (fun a => valOfFinVec (fun e => valOfZMod2Mat (F a e)) id) id`. -/
def emitBankDataMat {Γ : GenCtx} {M q H wd : Γ.X → ℕ}
    {G : ∀ x, Fin (M x) → Fin (q x) × Fin (q x) → Fin (H x) → Matrix (Fin (wd x)) (Fin (wd x)) (ZMod 2)}
    (gM : Gen Γ (fun x => valOfNat (M x)))
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (H x)))
    (gW : Gen Γ (fun x => valOfNat (wd x)))
    (hM : Small Γ M) (hQ : Small Γ q) (hH : Small Γ H) (hW : Small Γ wd)
    (gG : Gen Γ (fun x =>
      valOfFinVec (fun a : Fin (M x) =>
        valOfFinVec (fun pIdx : Fin (q x * q x) =>
          valOfFinVec (fun c : Fin (H x) =>
            valOfZMod2Mat (G x a (finProdFinEquiv.symm pIdx) c)) _root_.id) _root_.id) _root_.id)) :
    Gen Γ (fun x =>
      valOfFinVec (fun a : Fin (M x) =>
        valOfFinVec (fun e : Fin (Supply.nEv (q x) (H x)) =>
          valOfZMod2Mat (Parity.encVal (fun p => G x a p (Supply.evE (q x) (H x) e).1)
            (Supply.evE (q x) (H x) e).2)) _root_.id) _root_.id) :=
  have hQ2 : Small Γ (fun x => q x * q x) := Small.mul hQ hQ
  have hEncN : Small Γ (fun x => q x * q x + (q x + q x)) := Small.add hQ2 (Small.add hQ hQ)
  have hNEv : Small Γ (fun x => Supply.nEv (q x) (H x)) := Small.mul hH hEncN
  let gQ2 := mulNat gQ gQ
  let gEncN := addNat gQ2 (addNat gQ gQ)
  let gNEv : Gen Γ (fun x => valOfNat (Supply.nEv (q x) (H x))) := mulNat gH gEncN
  congr
    (tabulate M
      (fun x a =>
        valOfFinVec (fun e : Fin (Supply.nEv (q x) (H x)) =>
          valOfZMod2Mat (Parity.encVal (fun p => G x a p (Supply.evE (q x) (H x) e).1)
            (Supply.evE (q x) (H x) e).2)) _root_.id)
      gM hM
      (let cA := finArgCtx Γ M hM
       have hNEvA : Small cA (fun u => Supply.nEv (q u.x) (H u.x)) := small_liftFin hM hNEv
       let gGA : Gen cA (fun u =>
           valOfFinVec (fun pIdx : Fin (q u.x * q u.x) =>
             valOfFinVec (fun c : Fin (H u.x) =>
               valOfZMod2Mat (G u.x ⟨u.i, u.hi⟩ (finProdFinEquiv.symm pIdx) c)) _root_.id) _root_.id) :=
         congr (getFinVec (Γ := cA) (liftFin gG) finIdx (fun (u : cA.X) => u.hi)) (fun (_ : cA.X) => rfl)
       congr
         (tabulate (Γ := cA) (fun u => Supply.nEv (q u.x) (H u.x))
           (fun u e => valOfZMod2Mat (Parity.encVal (fun p => G u.x ⟨u.i, u.hi⟩ p (Supply.evE (q u.x) (H u.x) e).1)
             (Supply.evE (q u.x) (H u.x) e).2))
           (liftFin gNEv) hNEvA
           (let cE := finArgCtx cA (fun u => Supply.nEv (q u.x) (H u.x)) hNEvA
            have hEncPos : ∀ v : cE.X, 0 < q v.x.x * q v.x.x + (q v.x.x + q v.x.x) := fun v => by
              by_contra h0; simp only [not_lt, Nat.le_zero] at h0
              have := v.hi; unfold Supply.nEv at this; rw [h0, mul_zero] at this; exact Nat.not_lt_zero _ this
            have hWE : Small cE (fun v => wd v.x.x) := small_liftFin hNEvA (small_liftFin hM hW)
            have hQE : Small cE (fun v => q v.x.x) := small_liftFin hNEvA (small_liftFin hM hQ)
            let gEncN' := liftFin (liftFin gEncN)
            let gQ2' := liftFin (liftFin gQ2)
            let gQ' := liftFin (liftFin gQ)
            let gW' := liftFin (liftFin gW)
            let gC : Gen cE (fun v => valOfNat (Supply.evE (q v.x.x) (H v.x.x) ⟨v.i, v.hi⟩).1.1) :=
              congr (divNat finIdx gEncN') (fun (v : cE.X) => by
                simp [Supply.evE, finProdFinEquiv_symm_apply, Fin.divNat])
            let gK : Gen cE (fun v => valOfNat ((finProdFinEquiv.symm (⟨v.i, v.hi⟩ : Fin (Supply.nEv (q v.x.x) (H v.x.x)))).2).1) :=
              congr (modNat finIdx gEncN') (fun (v : cE.X) => by
                simp [finProdFinEquiv_symm_apply, Fin.modNat])
            let gGA' := liftFin gGA
            let cET := subCtx cE (fun v => decide ((finProdFinEquiv.symm (⟨v.i, v.hi⟩ : Fin (Supply.nEv (q v.x.x) (H v.x.x)))).2.1 < q v.x.x * q v.x.x) = true)
            let cEF := subCtx cE (fun v => decide ((finProdFinEquiv.symm (⟨v.i, v.hi⟩ : Fin (Supply.nEv (q v.x.x) (H v.x.x)))).2.1 < q v.x.x * q v.x.x) = false)
            iteDep (Γ := cE) (c := fun v => decide ((finProdFinEquiv.symm (⟨v.i, v.hi⟩ : Fin (Supply.nEv (q v.x.x) (H v.x.x)))).2.1 < q v.x.x * q v.x.x))
              (ltNat gK gQ2')
              (congr (getValD (getValD (liftSub gGA') (liftSub gK)) (liftSub gC)) (fun (z : cET.X) => by
                have hlt := of_decide_eq_true z.2
                have hc : (Supply.evE (q z.1.x.x) (H z.1.x.x) ⟨z.1.i, z.1.hi⟩).1.1 < H z.1.x.x :=
                  (Supply.evE (q z.1.x.x) (H z.1.x.x) ⟨z.1.i, z.1.hi⟩).1.2
                have hev2 : (Supply.evE (q z.1.x.x) (H z.1.x.x) ⟨z.1.i, z.1.hi⟩).2 =
                    .inl (finProdFinEquiv.symm ⟨(finProdFinEquiv.symm (⟨z.1.i, z.1.hi⟩ : Fin (Supply.nEv (q z.1.x.x) (H z.1.x.x)))).2.1, hlt⟩) := by
                  apply (Supply.encFin (q z.1.x.x)).injective; apply Fin.ext
                  simp [Supply.evE, Supply.encFin]
                  have := Nat.div_add_mod (z.1.i % (q z.1.x.x * q z.1.x.x + (q z.1.x.x + q z.1.x.x))) (q z.1.x.x)
                  omega
                rw [hev2, Parity.encVal, valGetD_valOfFinVec _ _ _ hlt, valGetD_valOfFinVec _ _ _ hc]
                dsimp only [_root_.id, Fin.eta]))
              (congr
                (tabulate (Γ := cEF) (fun z => wd z.1.x.x)
                  (fun z r => valOfFinVec (fun s : Fin (wd z.1.x.x) =>
                    valOfZMod2 (Parity.encVal (fun p => G z.1.x.x ⟨z.1.x.i, z.1.x.hi⟩ p (Supply.evE (q z.1.x.x) (H z.1.x.x) ⟨z.1.i, z.1.hi⟩).1)
                      (Supply.evE (q z.1.x.x) (H z.1.x.x) ⟨z.1.i, z.1.hi⟩).2 r s)) _root_.id)
                  (liftSub gW') (by rcases hWE with ⟨c, hc⟩; exact ⟨c, fun z => hc z.1⟩)
                  (let cR := finArgCtx cEF (fun z => wd z.1.x.x)
                     (by rcases hWE with ⟨c, hc⟩; exact ⟨c, fun z => hc z.1⟩)
                   have hWR : Small cR (fun z => wd z.x.1.x.x) := by
                     rcases hWE with ⟨c, hc⟩; exact ⟨c, fun z => hc z.x.1⟩
                   congr
                     (tabulate (Γ := cR) (fun z => wd z.x.1.x.x)
                       (fun z s => valOfZMod2 (Parity.encVal (fun p => G z.x.1.x.x ⟨z.x.1.x.i, z.x.1.x.hi⟩ p
                         (Supply.evE (q z.x.1.x.x) (H z.x.1.x.x) ⟨z.x.1.i, z.x.1.hi⟩).1)
                         (Supply.evE (q z.x.1.x.x) (H z.x.1.x.x) ⟨z.x.1.i, z.x.1.hi⟩).2 ⟨z.i, z.hi⟩ s))
                       (liftFin (liftSub gW')) hWR
                       (let cS := finArgCtx cR (fun z => wd z.x.1.x.x) hWR
                        have hQS : Small cS (fun z => q z.x.x.1.x.x) := by
                          rcases hQE with ⟨c, hc⟩; exact ⟨c, fun z => hc z.x.x.1⟩
                        emitBankDataParityCell (Γ := cS)
                          (Ga := fun z => G z.x.x.1.x.x ⟨z.x.x.1.x.i, z.x.x.1.x.hi⟩)
                          (cIdx := fun z => (Supply.evE (q z.x.x.1.x.x) (H z.x.x.1.x.x) ⟨z.x.x.1.i, z.x.x.1.hi⟩).1)
                          (kIdx := fun z => (finProdFinEquiv.symm (⟨z.x.x.1.i, z.x.x.1.hi⟩ : Fin (Supply.nEv (q z.x.x.1.x.x) (H z.x.x.1.x.x)))).2)
                          (fun z => of_decide_eq_false z.x.x.2)
                          (rIdx := fun z => ⟨z.x.i, z.x.hi⟩)
                          (sIdx := fun z => ⟨z.i, z.hi⟩)
                          (liftFin (liftFin (liftSub gQ'))) (liftFin (liftFin (liftSub gQ2'))) hQS
                          (liftFin (liftFin (liftSub gC))) (liftFin (liftFin (liftSub gK)))
                          (liftFin finIdx) finIdx (liftFin (liftFin (liftSub gGA')))))
                     (fun u => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
                (fun z => by
                  rw [valOfFinVec_id_left]
                  simp [valOfZMod2Mat, valOfFinVec, valOfList]))))
         (fun u => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
    (fun x => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])

/-- Helper: owner table built by scanning `M * h` edges of an edge-disjoint bank `m`. -/
private def edgeOwnerList {M h R : ℕ} (m : Fin M → Fin h → Fin R × Fin R) : ℕ → List Val
  | 0 => List.replicate (R * R) (valOfNat 0)
  | n + 1 =>
      let prev := edgeOwnerList m n
      if hn : n < M * h then
        let p := finProdFinEquiv.symm ⟨n, hn⟩
        let e := m p.1 p.2
        prev.set (e.1.1 * R + e.2.1) (Val.arr [valOfNat 1, valOfNat p.1.1, valOfNat p.2.1])
      else prev

private lemma length_edgeOwnerList {M h R : ℕ} (m : Fin M → Fin h → Fin R × Fin R) :
    ∀ n, (edgeOwnerList m n).length = R * R
  | 0 => by simp [edgeOwnerList]
  | n + 1 => by
      unfold edgeOwnerList
      split_ifs
      · simp [length_edgeOwnerList m n]
      · exact length_edgeOwnerList m n

private lemma isBank_pair_inj {M h R : ℕ} {m : Fin M → Fin h → Fin R × Fin R}
    (hm : Bank.IsBank m) {a a' : Fin M} {t t' : Fin h} (heq : m a t = m a' t') :
    a = a' ∧ t = t' := by
  have ha : a = a' := hm.disjoint a t a' t' heq
  subst ha
  exact ⟨rfl, hm.left_inj a (congrArg Prod.fst heq)⟩

private lemma edgeOwnerList_getElem {M h R : ℕ} {m : Fin M → Fin h → Fin R × Fin R}
    (hm : Bank.IsBank m) :
    ∀ n (hn : n ≤ M * h) (r₁ r₂ : Fin R),
      (edgeOwnerList m n)[r₁.1 * R + r₂.1]'(by
        rw [length_edgeOwnerList]
        have h1 := Nat.mul_le_mul_right R r₁.2; rw [Nat.succ_mul] at h1; have := r₂.2; omega) =
      if hex : ∃ idx : Fin n,
          let p := finProdFinEquiv.symm ⟨idx.1, lt_of_lt_of_le idx.2 hn⟩
          m p.1 p.2 = (r₁, r₂) then
        let p := finProdFinEquiv.symm ⟨hex.choose.1, lt_of_lt_of_le hex.choose.2 hn⟩
        Val.arr [valOfNat 1, valOfNat p.1.1, valOfNat p.2.1]
      else valOfNat 0
  | 0, _, r₁, r₂ => by
      simp [edgeOwnerList]
  | n + 1, hn, r₁, r₂ => by
      have hn' : n < M * h := by omega
      have hlen : (edgeOwnerList m n).length = R * R := length_edgeOwnerList m n
      set p := finProdFinEquiv.symm ⟨n, hn'⟩
      set e := m p.1 p.2
      have hidx_r : r₁.1 * R + r₂.1 < R * R := by
        have h1 := Nat.mul_le_mul_right R r₁.2; rw [Nat.succ_mul] at h1; have := r₂.2; omega
      have hidx_e : e.1.1 * R + e.2.1 < R * R := by
        have h1 := Nat.mul_le_mul_right R e.1.2; rw [Nat.succ_mul] at h1; have := e.2.2; omega
      simp only [edgeOwnerList, dif_pos hn']
      by_cases heq : e = (r₁, r₂)
      · have hpos : e.1.1 * R + e.2.1 = r₁.1 * R + r₂.1 := by rw [heq]
        rw [List.getElem_set, if_pos hpos]
        have hex : ∃ idx : Fin (n + 1),
            let q := finProdFinEquiv.symm ⟨idx.1, lt_of_lt_of_le idx.2 hn⟩
            m q.1 q.2 = (r₁, r₂) := ⟨⟨n, Nat.lt_succ_self n⟩, heq⟩
        rw [dif_pos hex]
        have huniq := isBank_pair_inj hm (heq.trans hex.choose_spec.symm)
        rw [huniq.1, huniq.2]
      · have hne : e.1.1 * R + e.2.1 ≠ r₁.1 * R + r₂.1 := by
          intro h
          apply heq
          have h1 : (finProdFinEquiv e).1 = (finProdFinEquiv (r₁, r₂)).1 := by
            simp only [finProdFinEquiv_apply_val]; linarith
          exact finProdFinEquiv.injective (Fin.ext h1)
        rw [List.getElem_set_ne hne]
        rw [edgeOwnerList_getElem hm n (by omega) r₁ r₂]
        by_cases hex0 : ∃ idx : Fin n,
            let q := finProdFinEquiv.symm ⟨idx.1, lt_of_lt_of_le idx.2 (by omega)⟩
            m q.1 q.2 = (r₁, r₂)
        · have hex1 : ∃ idx : Fin (n + 1),
              let q := finProdFinEquiv.symm ⟨idx.1, lt_of_lt_of_le idx.2 hn⟩
              m q.1 q.2 = (r₁, r₂) := ⟨⟨hex0.choose.1, Nat.lt_succ_of_lt hex0.choose.2⟩, hex0.choose_spec⟩
          rw [dif_pos hex0, dif_pos hex1]
          have huniq := isBank_pair_inj hm (hex0.choose_spec.trans hex1.choose_spec.symm)
          dsimp only
          rw [huniq.1, huniq.2]
        · have hnex1 : ¬ ∃ idx : Fin (n + 1),
              let q := finProdFinEquiv.symm ⟨idx.1, lt_of_lt_of_le idx.2 hn⟩
              m q.1 q.2 = (r₁, r₂) := by
            rintro ⟨⟨k, hk⟩, hmk⟩
            by_cases hkn : k < n
            · exact hex0 ⟨⟨k, hkn⟩, hmk⟩
            · have hk' : k = n := by omega
              subst hk'
              exact heq hmk
          rw [dif_neg hex0, dif_neg hnex1]

private lemma mem_set_elim {α : Type*} : ∀ (l : List α) (i : ℕ) (v x : α),
    x ∈ l.set i v → x ∈ l ∨ x = v
  | [], _, _, _, h => by simp at h
  | a :: t, 0, v, x, h => by
      simp only [List.set_cons_zero, List.mem_cons] at h ⊢
      rcases h with rfl | ht
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ht)
  | a :: t, i + 1, v, x, h => by
      simp only [List.set_cons_succ, List.mem_cons] at h ⊢
      rcases h with rfl | ht
      · exact Or.inl (Or.inl rfl)
      · rcases mem_set_elim t i v x ht with hl | rfl
        · exact Or.inl (Or.inr hl)
        · exact Or.inr rfl

private lemma nat_size_le_self' (n : ℕ) : n.size ≤ n := by
  cases n with
  | zero => simp
  | succ k => exact Nat.size_le.2 Nat.lt_two_pow_self

private lemma bitLen_edgeOwnerList_le {M h R : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (n : ℕ) :
    (Val.arr (edgeOwnerList m n)).bitLen ≤ 1 + (R * R) * (M.size + h.size + 16) := by
  have hmem : ∀ n (v : Val), v ∈ edgeOwnerList m n → v.bitLen ≤ M.size + h.size + 15 := by
    intro n
    induction n with
    | zero =>
        intro v hv
        simp only [edgeOwnerList, List.mem_replicate] at hv
        have h0 : (0 : ℕ).size = 0 := by decide
        rw [hv.2, bitLen_valOfNat]; omega
    | succ n ih =>
        intro v hv
        unfold edgeOwnerList at hv
        split_ifs at hv with hn
        · rcases mem_set_elim _ _ _ _ hv with hprev | rfl
          · exact ih v hprev
          · simp only [Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              bitLen_valOfNat]
            have h1 : (1 : ℕ).size = 1 := by decide
            have h2 := nat_size_mono' (le_of_lt (finProdFinEquiv.symm ⟨n, hn⟩).1.2)
            have h3 := nat_size_mono' (le_of_lt (finProdFinEquiv.symm ⟨n, hn⟩).2.2)
            omega
        · exact ih v hv
  have hsum : ∀ (l : List Val) (B : ℕ), (∀ v ∈ l, v.bitLen ≤ B) →
      (Val.arr l).bitLen ≤ 1 + l.length * (1 + B) := by
    intro l B hB
    induction l with
    | nil => simp
    | cons a t ih =>
        simp only [Val.bitLen_arr, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
        have ha := hB a List.mem_cons_self
        have ht := ih (fun b hb => hB b (List.mem_cons_of_mem _ hb))
        rw [Nat.add_mul, one_mul]; omega
  have hbd := hsum (edgeOwnerList m n) (M.size + h.size + 15) (hmem n)
  rw [length_edgeOwnerList] at hbd
  have heq : 1 + (M.size + h.size + 15) = M.size + h.size + 16 := by omega
  rw [heq] at hbd
  exact hbd

/-- Computable unique owner lookup `(a, t)` for an edge `(r₁, r₂)` in a bank `m`. -/
private def edgeOwnerOpt {M h R : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (r₁ r₂ : Fin R) :
    Option (Fin M × Fin h) :=
  ((List.finRange (M * h)).find? (fun idx =>
      let p := finProdFinEquiv.symm idx; decide (m p.1 p.2 = (r₁, r₂)))).map finProdFinEquiv.symm

private def edgeOwnerA {M h R : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (r₁ r₂ : Fin R) : ℕ :=
  match edgeOwnerOpt m r₁ r₂ with
  | some p => p.1.1
  | none => 0

private def edgeOwnerT {M h R : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (r₁ r₂ : Fin R) : ℕ :=
  match edgeOwnerOpt m r₁ r₂ with
  | some p => p.2.1
  | none => 0

private lemma edgeOwnerOpt_eq_some_of_mem {M h R : ℕ} {m : Fin M → Fin h → Fin R × Fin R}
    (hm : Bank.IsBank m) {a : Fin M} {t : Fin h} {r₁ r₂ : Fin R} (hat : m a t = (r₁, r₂)) :
    edgeOwnerOpt m r₁ r₂ = some (a, t) := by
  unfold edgeOwnerOpt
  cases hfind : (List.finRange (M * h)).find? (fun idx =>
      let p := finProdFinEquiv.symm idx; decide (m p.1 p.2 = (r₁, r₂))) with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.1 hfind (finProdFinEquiv (a, t)) (List.mem_finRange _)
      simp [hat] at hnone
  | some idx =>
      have hpred : m (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 = (r₁, r₂) :=
        of_decide_eq_true (by simpa using List.find?_some hfind)
      have huniq := isBank_pair_inj hm (hpred.trans hat.symm)
      simp only [Option.map_some]
      congr 1; exact Prod.ext huniq.1 huniq.2

private lemma edgeOwnerList_valGetD {M h R : ℕ} {m : Fin M → Fin h → Fin R × Fin R}
    (hm : Bank.IsBank m) (r₁ r₂ : Fin R) :
    valGetD (Val.arr (edgeOwnerList m (M * h))) (r₁.1 * R + r₂.1) =
      if ∃ a t, m a t = (r₁, r₂) then
        Val.arr [valOfNat 1, valOfNat (edgeOwnerA m r₁ r₂), valOfNat (edgeOwnerT m r₁ r₂)]
      else valOfNat 0 := by
  have hlt : r₁.1 * R + r₂.1 < (edgeOwnerList m (M * h)).length := by
    rw [length_edgeOwnerList]
    have h1 := Nat.mul_le_mul_right R r₁.2; rw [Nat.succ_mul] at h1; have := r₂.2; omega
  rw [valGetD_arr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    edgeOwnerList_getElem hm (M * h) le_rfl r₁ r₂]
  by_cases hex : ∃ a t, m a t = (r₁, r₂)
  · obtain ⟨a0, t0, hat0⟩ := hex
    have hex' : ∃ idx : Fin (M * h),
        let p := finProdFinEquiv.symm idx; m p.1 p.2 = (r₁, r₂) :=
      ⟨finProdFinEquiv (a0, t0), by simpa using hat0⟩
    rw [dif_pos hex', if_pos ⟨a0, t0, hat0⟩]
    have huniq := isBank_pair_inj hm (hex'.choose_spec.trans hat0.symm)
    have hopt := edgeOwnerOpt_eq_some_of_mem hm hat0
    simp only [edgeOwnerA, edgeOwnerT, hopt, huniq.1, huniq.2]
  · have hnex' : ¬ ∃ idx : Fin (M * h),
        let p := finProdFinEquiv.symm idx; m p.1 p.2 = (r₁, r₂) := by
      rintro ⟨idx, hidx⟩
      exact hex ⟨(finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2, hidx⟩
    rw [dif_neg hnex', if_neg hex]

/-- Helper: emit one cell `(p, p')` of `Bank.BatchW.Fhat` from precomputed `edgeOwnerList`. -/
private def emitFhatCell {Γ : GenCtx} {M h R wd : Γ.X → ℕ}
    (hwd : ∀ x, 0 < wd x)
    {m : ∀ x, Fin (M x) → Fin (h x) → Fin (R x) × Fin (R x)}
    (hm : ∀ x, Bank.IsBank (m x))
    {F : ∀ x, Fin (M x) → (e : Fin (h x)) → Matrix (Fin (wd x)) (Fin (wd x)) (ZMod 2)}
    {p p' : ∀ x, Fin (R x * wd x)}
    (gR : Gen Γ (fun x => valOfNat (R x)))
    (gW : Gen Γ (fun x => valOfNat (wd x)))
    (gP : Gen Γ (fun x => valOfNat (p x).1))
    (gP' : Gen Γ (fun x => valOfNat (p' x).1))
    (gOwner : Gen Γ (fun x => Val.arr (edgeOwnerList (m x) (M x * h x))))
    (gF : Gen Γ (fun x =>
      valOfFinVec (fun a => valOfFinVec (fun e => valOfZMod2Mat (F x a e)) _root_.id) _root_.id)) :
    Gen Γ (fun x =>
      valOfZMod2 (Bank.BatchW.Fhat (oneTileC (h x) (wd x) (hwd x)) (m x) (F x) (p x) (p' x))) :=
  let gR1 := divNat gP gW
  let gI1 := modNat gP gW
  let gR2 := divNat gP' gW
  let gI2 := modNat gP' gW
  let gCell := getValD gOwner (addNat (mulNat gR1 gR) gR2)
  let cFT := subCtx Γ (fun x => decide (∃ a : Fin (M x), ∃ t : Fin (h x),
      m x a t = ((finProdFinEquiv.symm (p x)).1, (finProdFinEquiv.symm (p' x)).1)) = true)
  let cFF := subCtx Γ (fun x => decide (∃ a : Fin (M x), ∃ t : Fin (h x),
      m x a t = ((finProdFinEquiv.symm (p x)).1, (finProdFinEquiv.symm (p' x)).1)) = false)
  iteDep (Γ := Γ) (c := fun x => decide (∃ a : Fin (M x), ∃ t : Fin (h x),
      m x a t = ((finProdFinEquiv.symm (p x)).1, (finProdFinEquiv.symm (p' x)).1)))
    (congr (eqVal (constNat 1) (getValD gCell (constNat 0))) (fun x => by
      set r₁ := (finProdFinEquiv.symm (p x)).1
      set r₂ := (finProdFinEquiv.symm (p' x)).1
      have hr1 : (p x).1 / wd x = r₁.1 := by simp [r₁, finProdFinEquiv_symm_apply, Fin.divNat]
      have hr2 : (p' x).1 / wd x = r₂.1 := by simp [r₂, finProdFinEquiv_symm_apply, Fin.divNat]
      rw [hr1, hr2, edgeOwnerList_valGetD (hm x) r₁ r₂]
      by_cases hex : ∃ a t, m x a t = (r₁, r₂)
      · rw [if_pos hex]; simp [hex, valOfNat]
      · rw [if_neg hex]; simp only [hex, decide_false, valOfNat]; decide))
    (let gA : Gen cFT (fun z => valOfNat (edgeOwnerA (m z.1)
         (finProdFinEquiv.symm (p z.1)).1 (finProdFinEquiv.symm (p' z.1)).1)) :=
       congr (getValD (liftSub gCell) (constNat 1)) (fun (z : cFT.X) => by
         have hex := of_decide_eq_true z.2
         set r₁ := (finProdFinEquiv.symm (p z.1)).1
         set r₂ := (finProdFinEquiv.symm (p' z.1)).1
         have hr1 : (p z.1).1 / wd z.1 = r₁.1 := by simp [r₁, finProdFinEquiv_symm_apply, Fin.divNat]
         have hr2 : (p' z.1).1 / wd z.1 = r₂.1 := by simp [r₂, finProdFinEquiv_symm_apply, Fin.divNat]
         rw [hr1, hr2, edgeOwnerList_valGetD (hm z.1) r₁ r₂, if_pos hex]; rfl)
     let gT : Gen cFT (fun z => valOfNat (edgeOwnerT (m z.1)
         (finProdFinEquiv.symm (p z.1)).1 (finProdFinEquiv.symm (p' z.1)).1)) :=
       congr (getValD (liftSub gCell) (constNat 2)) (fun (z : cFT.X) => by
         have hex := of_decide_eq_true z.2
         set r₁ := (finProdFinEquiv.symm (p z.1)).1
         set r₂ := (finProdFinEquiv.symm (p' z.1)).1
         have hr1 : (p z.1).1 / wd z.1 = r₁.1 := by simp [r₁, finProdFinEquiv_symm_apply, Fin.divNat]
         have hr2 : (p' z.1).1 / wd z.1 = r₂.1 := by simp [r₂, finProdFinEquiv_symm_apply, Fin.divNat]
         rw [hr1, hr2, edgeOwnerList_valGetD (hm z.1) r₁ r₂, if_pos hex]; rfl)
     congr (getValD (getValD (getValD (getValD (liftSub gF) gA) gT) (liftSub gI1)) (liftSub gI2))
       (fun (z : cFT.X) => by
         obtain ⟨a0, t0, hat0⟩ := of_decide_eq_true z.2
         set r₁ := (finProdFinEquiv.symm (p z.1)).1
         set i₁ := (finProdFinEquiv.symm (p z.1)).2
         set r₂ := (finProdFinEquiv.symm (p' z.1)).1
         set i₂ := (finProdFinEquiv.symm (p' z.1)).2
         have hi1 : (p z.1).1 % wd z.1 = i₁.1 := by simp [i₁, finProdFinEquiv_symm_apply, Fin.modNat]
         have hi2 : (p' z.1).1 % wd z.1 = i₂.1 := by simp [i₂, finProdFinEquiv_symm_apply, Fin.modNat]
         have hopt := edgeOwnerOpt_eq_some_of_mem (hm z.1) hat0
         have hFhat : Bank.BatchW.Fhat (oneTileC (h z.1) (wd z.1) (hwd z.1))
             (m z.1) (F z.1) (p z.1) (p' z.1) = F z.1 a0 t0 i₁ i₂ := by
           unfold Bank.BatchW.Fhat Bank.BatchW.Fhat0
           change (∑ a, ∑ t, if m z.1 a t = (r₁, r₂) then
             Bank.BatchW.tileOf (oneTileC (h z.1) (wd z.1) (hwd z.1)) (F z.1) a t i₁ i₂ else 0) = _
           rw [Finset.sum_eq_single a0, Finset.sum_eq_single t0]
           · rw [if_pos hat0]; unfold Bank.BatchW.tileOf Bank.tileMat oneTileC
             simp [i₁.2, i₂.2]
           · intro t' _ ht'
             rw [if_neg]; intro hmt
             exact ht' (isBank_pair_inj (hm z.1) (hmt.trans hat0.symm)).2
           · simp
           · intro a' _ ha'
             apply Finset.sum_eq_zero; intro t' _
             rw [if_neg]; intro hmt
             exact ha' (isBank_pair_inj (hm z.1) (hmt.trans hat0.symm)).1
           · simp
         rw [hFhat]
         simp only [hi1, hi2, edgeOwnerA, edgeOwnerT, hopt]
         rw [valGetD_valOfFinVec _ _ _ a0.2, valGetD_valOfFinVec _ _ _ t0.2]
         unfold valOfZMod2Mat
         rw [valGetD_valOfFinVec _ _ _ i₁.2, valGetD_valOfFinVec _ _ _ i₂.2]
         dsimp only [_root_.id]))
    (congr (constNat 0) (fun (z : cFF.X) => by
      have hnex := of_decide_eq_false z.2
      have hFhat : Bank.BatchW.Fhat (oneTileC (h z.1) (wd z.1) (hwd z.1))
          (m z.1) (F z.1) (p z.1) (p' z.1) = 0 := by
        unfold Bank.BatchW.Fhat Bank.BatchW.Fhat0
        apply Finset.sum_eq_zero; intro a _
        apply Finset.sum_eq_zero; intro t _
        rw [if_neg]; intro hmt
        exact hnex ⟨a, t, hmt⟩
      rw [hFhat]; rfl))

/-- Emit `valOfZMod2Mat (Bank.BatchW.Fhat (oneTileC (h x) (wd x) (hwd x)) (m x) (F x))` for
an edge-disjoint bank `hm : Bank.IsBank (m x)`. -/
def emitFhatOneTile {Γ : GenCtx} {M h R wd : Γ.X → ℕ}
    (hwd : ∀ x, 0 < wd x)
    {m : ∀ x, Fin (M x) → Fin (h x) → Fin (R x) × Fin (R x)}
    (hm : ∀ x, Bank.IsBank (m x))
    {F : ∀ x, Fin (M x) → (e : Fin (h x)) → Matrix (Fin (wd x)) (Fin (wd x)) (ZMod 2)}
    (gM : Gen Γ (fun x => valOfNat (M x)))
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (gR : Gen Γ (fun x => valOfNat (R x)))
    (gW : Gen Γ (fun x => valOfNat (wd x)))
    (hM : Small Γ M) (hH : Small Γ h) (hR : Small Γ R) (hW : Small Γ wd)
    (gBankM : Gen Γ (fun x =>
      valOfFinVec (fun a => valOfFinVec BankDet.valOfEdge (m x a)) _root_.id))
    (gF : Gen Γ (fun x =>
      valOfFinVec (fun a => valOfFinVec (fun e => valOfZMod2Mat (F x a e)) _root_.id) _root_.id)) :
    Gen Γ (fun x =>
      valOfZMod2Mat (Bank.BatchW.Fhat (oneTileC (h x) (wd x) (hwd x)) (m x) (F x))) :=
  have hR2 : Small Γ (fun x => R x * R x) := Small.mul hR hR
  have hMH : Small Γ (fun x => M x * h x) := Small.mul hM hH
  have hRW : Small Γ (fun x => R x * wd x) := Small.mul hR hW
  let gR2 := mulNat gR gR
  let gMH := mulNat gM gH
  let gRW := mulNat gR gW
  let gInit : Gen Γ (fun x => Val.arr (edgeOwnerList (m x) 0)) :=
    congr (tabulate (fun x => R x * R x) (fun _ _ => valOfNat 0) gR2 hR2 (constNat 0)) (fun x => by
      rw [valOfFinVec_id_left]
      simp [edgeOwnerList, List.ofFn_const])
  have hStateSmall : ∃ c, ∀ x n, n ≤ M x * h x →
      (Val.arr (edgeOwnerList (m x) n)).bitLen ≤ polyBd c (Γ.size x) := by
    have hbd : Small Γ (fun x => 1 + (R x * R x) * (M x + h x + 16)) :=
      Small.add (Small.const 1) (Small.mul hR2 (Small.add (Small.add hM hH) (Small.const 16)))
    rcases hbd with ⟨c, hc⟩
    refine ⟨c, fun x n _ => le_trans (bitLen_edgeOwnerList_le (m x) n) (le_trans ?_ (hc x))⟩
    have h1 : (M x).size ≤ M x := nat_size_le_self' (M x)
    have h2 : (h x).size ≤ h x := nat_size_le_self' (h x)
    have h3 : (M x).size + (h x).size + 16 ≤ M x + h x + 16 := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_left (R x * R x) h3) 1
  let gOwner : Gen Γ (fun x => Val.arr (edgeOwnerList (m x) (M x * h x))) :=
    scan (fun x => M x * h x) (fun x n => Val.arr (edgeOwnerList (m x) n))
      gMH hMH gInit hStateSmall
      (let sc := scanStepCtx Γ (fun x => M x * h x) (fun x n => Val.arr (edgeOwnerList (m x) n)) hMH hStateSmall
       have hHpos : ∀ z : sc.X, 0 < h z.x := fun z => by
         by_contra h0; simp only [not_lt, Nat.le_zero] at h0
         have := z.hi; rw [h0, mul_zero] at this; exact Nat.not_lt_zero _ this
       let gA := divNat scanIdx (liftScan gH)
       let gT := modNat scanIdx (liftScan gH)
       let gEdge := getValD (getValD (liftScan gBankM) gA) gT
       let gE1 : Gen sc (fun z =>
           valOfNat (m z.x (finProdFinEquiv.symm ⟨z.i, z.hi⟩).1 (finProdFinEquiv.symm ⟨z.i, z.hi⟩).2).1.1) :=
         congr (getValD gEdge (constNat 0)) (fun (z : sc.X) => by
           have ha : z.i / h z.x < M z.x := (Nat.div_lt_iff_lt_mul (hHpos z)).2 z.hi
           have ht : z.i % h z.x < h z.x := Nat.mod_lt _ (hHpos z)
           have hp1 : (finProdFinEquiv.symm (⟨z.i, z.hi⟩ : Fin (M z.x * h z.x))).1 = ⟨z.i / h z.x, ha⟩ := by
             apply Fin.ext; simp [finProdFinEquiv_symm_apply, Fin.divNat]
           have hp2 : (finProdFinEquiv.symm (⟨z.i, z.hi⟩ : Fin (M z.x * h z.x))).2 = ⟨z.i % h z.x, ht⟩ := by
             apply Fin.ext; simp [finProdFinEquiv_symm_apply, Fin.modNat]
           rw [valGetD_valOfFinVec _ _ _ ha, valGetD_valOfFinVec _ _ _ ht]
           simp only [hp1, hp2, BankDet.valOfEdge, valGetD_valOfPair_zero]; rfl)
       let gE2 : Gen sc (fun z =>
           valOfNat (m z.x (finProdFinEquiv.symm ⟨z.i, z.hi⟩).1 (finProdFinEquiv.symm ⟨z.i, z.hi⟩).2).2.1) :=
         congr (getValD gEdge (constNat 1)) (fun (z : sc.X) => by
           have ha : z.i / h z.x < M z.x := (Nat.div_lt_iff_lt_mul (hHpos z)).2 z.hi
           have ht : z.i % h z.x < h z.x := Nat.mod_lt _ (hHpos z)
           have hp1 : (finProdFinEquiv.symm (⟨z.i, z.hi⟩ : Fin (M z.x * h z.x))).1 = ⟨z.i / h z.x, ha⟩ := by
             apply Fin.ext; simp [finProdFinEquiv_symm_apply, Fin.divNat]
           have hp2 : (finProdFinEquiv.symm (⟨z.i, z.hi⟩ : Fin (M z.x * h z.x))).2 = ⟨z.i % h z.x, ht⟩ := by
             apply Fin.ext; simp [finProdFinEquiv_symm_apply, Fin.modNat]
           rw [valGetD_valOfFinVec _ _ _ ha, valGetD_valOfFinVec _ _ _ ht]
           simp only [hp1, hp2, BankDet.valOfEdge, valGetD_valOfPair_one]; rfl)
       let gPos := addNat (mulNat gE1 (liftScan gR)) gE2
       let gEntry := arr3 (constNat 1) gA gT
       congr (setArr scanState gPos gEntry) (fun (z : sc.X) => by
         have ha : z.i / h z.x < M z.x := (Nat.div_lt_iff_lt_mul (hHpos z)).2 z.hi
         have ht : z.i % h z.x < h z.x := Nat.mod_lt _ (hHpos z)
         have hp1 : (finProdFinEquiv.symm (⟨z.i, z.hi⟩ : Fin (M z.x * h z.x))).1 = ⟨z.i / h z.x, ha⟩ := by
           apply Fin.ext; simp [finProdFinEquiv_symm_apply, Fin.divNat]
         have hp2 : (finProdFinEquiv.symm (⟨z.i, z.hi⟩ : Fin (M z.x * h z.x))).2 = ⟨z.i % h z.x, ht⟩ := by
           apply Fin.ext; simp [finProdFinEquiv_symm_apply, Fin.modNat]
         conv_rhs => unfold edgeOwnerList
         rw [dif_pos z.hi]
         simp only [hp1, hp2]))
  bind gOwner <|
    let bc := bindCtx Γ gOwner.small
    let vOwn := bindVal (hf₁ := gOwner.small)
    congr
      (tabulate (Γ := bc) (fun x => R x * wd x)
        (fun x p => valOfFinVec (fun p' : Fin (R x * wd x) =>
          valOfZMod2 (Bank.BatchW.Fhat (oneTileC (h x) (wd x) (hwd x)) (m x) (F x) p p')) _root_.id)
        (liftBind gRW) (small_liftBind hRW)
        (let cP := finArgCtx bc (fun x => R x * wd x) (small_liftBind hRW)
         have hRWP : Small cP (fun u => R u.x * wd u.x) := small_liftFin (small_liftBind hRW) (small_liftBind hRW)
         congr
           (tabulate (Γ := cP) (fun u => R u.x * wd u.x)
             (fun u p' => valOfZMod2 (Bank.BatchW.Fhat (oneTileC (h u.x) (wd u.x) (hwd u.x)) (m u.x) (F u.x) ⟨u.i, u.hi⟩ p'))
             (liftFin (liftBind gRW)) hRWP
             (let cQ := finArgCtx cP (fun u => R u.x * wd u.x) hRWP
              emitFhatCell (Γ := cQ) (fun v => hwd v.x.x) (fun v => hm v.x.x)
                (F := fun v => F v.x.x)
                (p := fun v => ⟨v.x.i, v.x.hi⟩) (p' := fun v => ⟨v.i, v.hi⟩)
                (liftFin (liftFin (liftBind gR))) (liftFin (liftFin (liftBind gW)))
                (liftFin finIdx) finIdx (liftFin (liftFin vOwn))
                (liftFin (liftFin (liftBind gF)))))
           (fun u => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
      (fun x => by
        rw [valOfFinVec_id_left]
        simp [valOfZMod2Mat, valOfFinVec, valOfList])

end NodeShellAndMatrices

end Gen

end Graded.CompileV3
