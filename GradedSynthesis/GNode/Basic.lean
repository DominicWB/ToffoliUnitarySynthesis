import GradedSynthesis.Phys.Word
import GradedSynthesis.Phys.AmpRefl
import GradedSynthesis.Prog.Piece

/-!
# Generic facts for the physical node

* `CallH`: the child-call interface of a call provider as label-first consumers;
* keyed templates (`maskT_append`, `maskT_constKey`, `maskT_mapInr`, `gsub_liftOp_inr`);
* selections over a control register (`selOpG_if`, `mono_id_inl_eq_selOpG`, `condOp_mono_id`);
* the operation of a call in mode `(a, e)` (`execOp_*`), `tprod` lemmas;
* the cubic word in mode `(a, e)` (`execOp_ampWord`), relabelling along equivalences,
  reflections as resource-free steps (`LFree.refl`);
* the four-branch average in mode `(m, e)` for Hermitian `Q` (`execOp_avgOp`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Node

open Logical

/-! ### Wire embeddings and elementary operators -/

lemma zeroExt_equivN {ι κ : Type*} (e : ι ≃ κ) (y : Bits ι) : zeroExt e y = y ∘ e.symm := by
  funext w
  conv_lhs => rw [← e.apply_symm_apply w]
  rw [zeroExt_apply_image e.injective]
  rfl

lemma star_hadamardMat (a b : Bool) : star (hadamardMat a b) = hadamardMat b a := by
  have h : star invSqrt2 = invSqrt2 := by simp [invSqrt2]
  cases a <;> cases b <;> simp [hadamardMat, h]

lemma star_prod_map_hadamard {ι : Type*} (l : List ι) (z z' : Bits ι) :
    star (l.map fun w => hadamardMat (z w) (z' w)).prod =
      (l.map fun w => hadamardMat (z' w) (z w)).prod := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons, List.prod_cons, star_mul', ih, star_hadamardMat]

lemma HcG_conjTranspose {P : ℕ} {R : Type*} [Fintype R] [DecidableEq R] :
    (HcG P R)ᴴ = HcG P R := by
  ext z z'
  rw [conjTranspose_apply, HcG, Circ.listOp_hLayer _ coinW_nodup,
    Circ.listOp_hLayer _ coinW_nodup]
  by_cases h : ∀ v, v ∉ coinW P R → z v = z' v
  · rw [if_pos h, if_pos (fun v hv => (h v hv).symm), star_prod_map_hadamard]
  · rw [if_neg h, if_neg (fun h' => h fun v hv => (h' v hv).symm), star_zero]

lemma xFun_xFun {ι : Type*} [DecidableEq ι] (i : ι) (z : Bits ι) : xFun i (xFun i z) = z := by
  funext v
  by_cases hv : v = i
  · subst hv; simp [xFun]
  · simp [xFun, Function.update_of_ne hv]

lemma xFun_self {ι : Type*} [DecidableEq ι] (i : ι) (z : Bits ι) : xFun i z i = !z i := by
  simp [xFun]

lemma op_x' {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (Gate.x i).op = mono (xFun i) fun _ => 1 := rfl

lemma op_s' {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (Gate.s i).op = mono id (phaseOn i Complex.I) := rfl

lemma op_sdg' {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (Gate.sdg i).op = mono id (phaseOn i (-Complex.I)) := rfl

lemma op_z' {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (Gate.z i).op = mono id (phaseOn i (-1)) := rfl

/-! ### The call interface -/

/-- **The child-call interface** of a call provider, as consumers with the caller's split label
`Lz ⊕ Lx` (`Lz` undecoded) and a local label `Ly` (the `LCons` form of `CallProvider.call`). -/
def CallH (CW Lo CP : Type) [Fintype CW] [DecidableEq CW] [Fintype Lo] [DecidableEq Lo]
    (csem : CP → Op (CW ⊕ Lo)) (Mc : ℕ) (Evc : Type) [Fintype Evc] [DecidableEq Evc]
    (wc : Evc → ℕ) (coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2))
    (tcostc wcostc scostc : ℕ → ℕ → ℕ → ℝ) : Type 1 :=
  ∀ (Lz Lx Ly : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lx] [DecidableEq Lx] [Fintype Ly]
    [DecidableEq Ly]
    (progs : Bits (Lz ⊕ Lx) → Fin Mc → CP) (alt : Bits Ly → Fin Mc) (adj en : Bits Ly → Bool),
    LCons (Lz ⊕ Lx) (Ly ⊕ (CW ⊕ Lo)) Evc wc (fun x => coeffc (progs x))
      (fun x => selOpG fun y => execOp (csem (progs x (alt y))) (adj y) (en y))
      (tcostc (Fintype.card Lz) (Fintype.card Lx) (Fintype.card Ly))
      (wcostc (Fintype.card Lz) (Fintype.card Lx) (Fintype.card Ly))
      (scostc (Fintype.card Lz) (Fintype.card Lx) (Fintype.card Ly))



/-! ### Templates with keys -/

section Tm

variable {X K : Type} [Fintype X] [DecidableEq X]

lemma maskT_append (tm₁ tm₂ : List (Gate X × K)) (kv : Bits K) :
    maskT (tm₁ ++ tm₂) kv = maskT tm₂ kv * maskT tm₁ kv := by
  induction tm₁ with
  | nil => simp [maskT]
  | cons p tm ih =>
    show maskT (tm ++ tm₂) kv * _ = _ * (maskT tm kv * _)
    rw [ih, Matrix.mul_assoc]

lemma maskT_constKey (l : List (Gate X)) (κ : K) (kv : Bits K) :
    maskT (l.map fun g => (g, κ)) kv = if kv κ then Circ.listOp l else 1 := by
  induction l with
  | nil => simp [maskT, Circ.listOp]
  | cons g l ih =>
    show maskT (l.map fun g => (g, κ)) kv * _ = _
    rw [ih]
    by_cases hk : kv κ
    · simp only [hk, if_true]; rfl
    · simp only [hk, Bool.false_eq_true, if_false, Matrix.one_mul]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

lemma maskT_mapInr (tm : List (Gate X × K)) (kv : Bits K) :
    maskT (tm.map fun p => (p.1.map (Sum.inr : X → Y ⊕ X), p.2)) kv =
      liftOp Sum.inr (maskT tm kv) := by
  induction tm with
  | nil => simp [maskT, liftOp_one Sum.inr_injective]
  | cons p tm ih =>
    show maskT (tm.map _) kv * _ = _
    rw [ih]
    show _ = liftOp Sum.inr (maskT tm kv * (if kv p.2 then p.1.op else 1))
    rw [liftOp_mul Sum.inr_injective]
    congr 1
    split_ifs
    · exact Gate.op_map Sum.inr_injective p.1
    · exact (liftOp_one Sum.inr_injective).symm

lemma gsub_liftOp_inr (G : Bits Y → Bits K) (A : Bits K → Op X) :
    gsub (fun r : Bits (Y ⊕ X) => G (r ∘ Sum.inl)) (fun kv => liftOp Sum.inr (A kv)) =
      selOpG fun p => A (G p) := by
  ext r r'
  simp only [gsub, Matrix.of_apply, liftOp_apply Sum.inr_injective, selOpG]
  have hag : AgreeOff (Sum.inr : X → Y ⊕ X) r r' ↔ r ∘ Sum.inl = r' ∘ Sum.inl := by
    constructor
    · intro hA; funext y; exact hA (.inl y) (by rintro ⟨a, ha⟩; cases ha)
    · intro hA v hv
      rcases v with y | x
      · exact congrFun hA y
      · exact absurd ⟨x, rfl⟩ hv
  by_cases hrr : r ∘ Sum.inl = r' ∘ Sum.inl
  · rw [if_pos (hag.2 hrr), if_pos hrr]
  · rw [if_neg (fun h => hrr (hag.1 h)), if_neg hrr]

end Tm

/-! ### Selections over the control register -/

section Ctl

variable {L R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

lemma selOpG_if (P : Bits L → Bool) (B : Op R) :
    selOpG (fun a => if P a then B else 1) =
      condOp (fun z : Bits (L ⊕ R) => P (z ∘ Sum.inl)) (liftOp Sum.inr B) := by
  ext z z'
  rw [condOp_apply]
  by_cases hP : P (z ∘ Sum.inl)
  · rw [if_pos hP, liftOp_apply Sum.inr_injective]
    simp only [selOpG, Matrix.of_apply, hP, if_true]
    have hag : AgreeOff (Sum.inr : R → L ⊕ R) z z' ↔ z ∘ Sum.inl = z' ∘ Sum.inl := by
      constructor
      · intro hA; funext y; exact hA (.inl y) (by rintro ⟨a, ha⟩; cases ha)
      · intro hA v hv
        rcases v with y | x
        · exact congrFun hA y
        · exact absurd ⟨x, rfl⟩ hv
    by_cases hzz : z ∘ Sum.inl = z' ∘ Sum.inl
    · rw [if_pos hzz, if_pos (hag.2 hzz)]
    · rw [if_neg hzz, if_neg (fun h => hzz (hag.1 h))]
  · rw [if_neg hP, ← selOpG_one]
    simp only [selOpG, Matrix.of_apply]
    by_cases hzz : z ∘ Sum.inl = z' ∘ Sum.inl
    · rw [if_pos hzz, if_pos hzz, if_neg hP]
    · rw [if_neg hzz, if_neg hzz]

lemma mono_id_inl_eq_selOpG (ψ : Bits L → ℂ) :
    (mono id (fun r : Bits (L ⊕ R) => ψ (r ∘ Sum.inl)) : Op (L ⊕ R)) =
      selOpG fun kb => ψ kb • (1 : Op R) := by
  rw [← selOpG_mono (fun x (_ : Bits R) => ψ x)]
  congr 1
  funext kb
  exact mono_id_const _

lemma condOp_mono_id {Y : Type} [Fintype Y] [DecidableEq Y] (f : Bits Y → Bool)
    (θ : Bits Y → ℂ) :
    condOp f (mono id θ) = mono id fun r => if f r then θ r else 1 := by
  ext r r'
  rw [condOp_apply, mono_apply, mono_apply]
  by_cases hr : r = r'
  · subst hr
    rw [if_pos (show r = id r from rfl), if_pos (show r = id r from rfl)]
    split_ifs <;> simp
  · simp only [id, hr, if_false, Matrix.one_apply_ne hr, ite_self]

end Ctl

/-! ### Products indexed by `Fin n` -/

lemma tprod_eq {α : Type*} [Monoid α] : ∀ (n : ℕ) (f : Fin n → α),
    tprod n f = (List.ofFn f).reverse.prod
  | 0, f => by simp [tprod]
  | n + 1, f => by
    rw [tprod_succ, tprod_eq n, List.ofFn_succ, List.reverse_cons, List.prod_append,
      List.prod_singleton]

lemma tprod_congr {α : Type*} [Monoid α] {n : ℕ} {f g : Fin n → α} (h : ∀ i, f i = g i) :
    tprod n f = tprod n g := by
  rw [funext h]

lemma tprod_one {α : Type*} [Monoid α] (n : ℕ) : tprod n (fun _ => (1 : α)) = 1 := by
  rw [tprod_eq]; simp

/-! ### The operation of a call -/

section Exec

variable {S : Type*} [Fintype S] [DecidableEq S]

lemma execOp_false (U : Op S) (a : Bool) : execOp U a false = 1 := by
  simp [execOp]

lemma execOp_fwd (U : Op S) : execOp U false true = U := by simp [execOp]

lemma execOp_adj (U : Op S) : execOp U true true = Uᴴ := by simp [execOp]

lemma execOp_mul_comm {A B : Op S} (hAB : A * B = B * A) (a e : Bool) :
    execOp (A * B) a e = execOp A a e * execOp B a e := by
  cases e
  · simp [execOp]
  · cases a
    · simp [execOp]
    · simp only [execOp, if_true, conjTranspose_mul]
      have : Bᴴ * Aᴴ = Aᴴ * Bᴴ := by
        rw [← conjTranspose_mul, ← conjTranspose_mul, hAB]
      exact this

lemma execOp_conj {V T : Op S} (hV : Vᴴ * V = 1) (a e : Bool) :
    execOp (Vᴴ * T * V) a e = Vᴴ * execOp T a e * V := by
  cases e
  · simp [execOp, hV]
  · cases a
    · simp [execOp]
    · simp only [execOp, if_true, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma execOp_liftOp {κ : Type*} [Fintype κ] [DecidableEq κ] {f : S → κ}
    (hf : Function.Injective f) (U : Op S) (a e : Bool) :
    execOp (liftOp f U) a e = liftOp f (execOp U a e) := by
  cases e
  · simp [execOp, liftOp_one hf]
  · cases a
    · simp [execOp]
    · simp [execOp, liftOp_conjTranspose hf]

lemma execOp_smul_one (c : ℂ) (hc : star c * c = 1) (a e : Bool) :
    execOp (c • (1 : Op S)) a e = (if e then (if a then star c else c) else 1 : ℂ) • 1 := by
  cases e
  · simp [execOp]
  · cases a
    · simp [execOp]
    · simp [execOp, conjTranspose_smul]

end Exec

lemma liftOp_unitary_iso {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {f : ι → κ} (hf : Function.Injective f) {U : Op ι}
    (hU : U ∈ Matrix.unitaryGroup (Bits ι) ℂ) : (liftOp f U)ᴴ * liftOp f U = 1 := by
  rw [← liftOp_conjTranspose hf, ← liftOp_mul hf, ← star_eq_conjTranspose,
    (Matrix.mem_unitaryGroup_iff').1 hU, liftOp_one hf]



lemma mono_invol_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : Bits ι → Bits ι}
    (hφ : ∀ z, φ (φ z) = z) : (mono φ fun _ => 1 : Op ι)ᴴ = mono φ fun _ => 1 := by
  ext z z'
  simp only [conjTranspose_apply, mono_apply]
  by_cases h : z = φ z'
  · rw [if_pos h, if_pos (by rw [h, hφ])]; simp
  · rw [if_neg h, if_neg (fun h' => h (by rw [h', hφ])), star_zero]



/-! ### The amplifier word in mode `(a, e)` -/

section Amp

variable {S : Type*} [Fintype S] [DecidableEq S] {K : Type*} [Fintype K] [DecidableEq K]

/-- **The cubic word in mode `(a, e)`.** -/
lemma execOp_ampWord (V : Op S) (J : Matrix (Bits S) K ℂ) (a e : Bool) :
    execOp (ampWord V J) a e =
      ((if e then -1 else 1 : ℂ) • (1 : Op S)) *
        ((execOp V a e * (if e then cleanRefl J else 1)) *
          ((execOp V (!a) e * (if e then cleanRefl J else 1)) * execOp V a e)) := by
  cases e
  · simp [execOp]
  · cases a
    · simp only [execOp, if_true, Bool.not_false, Bool.false_eq_true, if_false]
      unfold ampWord
      simp only [neg_smul, one_smul, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_assoc]
    · simp only [execOp, if_true, Bool.not_true, Bool.false_eq_true, if_false]
      unfold ampWord
      rw [conjTranspose_neg]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose,
        neg_smul, one_smul, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_assoc]
      rw [cleanRefl_conjTranspose]

end Amp

/-! ### Relabelling along an equivalence -/

section Equiv

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma conjTranspose_bemb_zeroExt (e : ι ≃ κ) :
    (bemb (zeroExt e) : Matrix (Bits κ) (Bits ι) ℂ)ᴴ = bemb (zeroExt e.symm) := by
  ext y z
  simp only [conjTranspose_apply, bemb_apply, zeroExt_equivN, Equiv.symm_symm]
  by_cases hz : z = y ∘ e.symm
  · subst hz
    rw [if_pos rfl, if_pos (by funext w; simp), star_one]
  · rw [if_neg hz, star_zero, if_neg]
    intro h'
    apply hz
    subst h'
    funext w
    simp

lemma bemb_zeroExt_mul_conjTranspose (e : ι ≃ κ) :
    bemb (zeroExt e) * (bemb (zeroExt e))ᴴ = (1 : Op κ) := by
  rw [conjTranspose_bemb_zeroExt, bemb_mul_bemb]
  have : (zeroExt e ∘ zeroExt e.symm : Bits κ → Bits κ) = id := by
    funext z
    simp only [Function.comp_apply, zeroExt_equivN, Equiv.symm_symm, id]
    funext w
    simp
  rw [this]
  exact mono_id_one

lemma liftOp_equiv_eq (e : ι ≃ κ) (A : Op ι) :
    liftOp e A = bemb (zeroExt e) * A * (bemb (zeroExt e))ᴴ := by
  rw [← liftOp_mul_bemb_zeroExt (Equiv.injective e), Matrix.mul_assoc,
    bemb_zeroExt_mul_conjTranspose, Matrix.mul_one]

end Equiv

/-! ### Reflections as resource-free steps -/

section Refl

variable {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]

lemma reflOp_mapInr (l : List X) :
    ReflGadget.reflOp (l.map (Sum.inr : X → Lw ⊕ X)) =
      selOpG fun _ : Bits Lw => ReflGadget.reflOp l := by
  rw [selOpG_const]
  unfold ReflGadget.reflOp
  rw [liftOp_mono_id' Sum.inr_injective]
  congr 1
  funext y
  simp [List.all_map, Function.comp_def]

lemma length_andChain_le {ι : Type*} (prev : ι) :
    ∀ (ws as : List ι), (Circ.andChain prev ws as).length ≤ ws.length
  | [], _ => by cases ‹List ι› <;> simp [Circ.andChain]
  | _ :: _, [] => by simp [Circ.andChain]
  | w :: ws, a :: as => by
    simp only [Circ.andChain, List.length_cons]
    have := length_andChain_le a ws as
    omega

lemma AmpRefl.length_gates_le {P : Type} [Fintype P] [DecidableEq P] (ts : List P) :
    (AmpRefl.gates ts).length ≤ 4 * ts.length + 7 := by
  unfold AmpRefl.gates ReflGadget.gadget ReflGadget.fwd
  simp only [List.length_map, List.length_append, List.length_reverse, List.length_cons,
    List.length_nil]
  have h := length_andChain_le (Sum.inl (Sum.inr 0) : (P ⊕ Fin 2) ⊕ Fin (AmpRefl.rest ts).length)
    ((AmpRefl.rest ts).map Sum.inl)
    ((List.finRange (AmpRefl.rest ts).length).map Sum.inr)
  rw [List.length_map, AmpRefl.length_rest] at h
  rw [AmpRefl.length_rest]
  omega

/-- **A reflection about the clean subspace of a list of wires.** -/
@[irreducible] noncomputable def LFree.refl (l : List X) (hnd : l.Nodup) :
    LFree Lw X (fun _ => ReflGadget.reflOp l) (4 * l.length + 7) (l.length + 3)
      (4 * l.length + 7) := by
  have hl : (l.map (Sum.inr : X → Lw ⊕ X)).Nodup := hnd.map Sum.inr_injective
  refine ⟨AmpRefl.RT (l.map Sum.inr), inferInstance, inferInstance,
    Circ.ofList (AmpRefl.gates (l.map Sum.inr)), ?_, ?_, ?_, (Describes.ofList _).mono ?_⟩
  · have h := AmpRefl.transfers (l.map (Sum.inr : X → Lw ⊕ X)) hl
    rwa [reflOp_mapInr] at h
  · have := AmpRefl.tcount_gates (l.map (Sum.inr : X → Lw ⊕ X))
    rw [List.length_map] at this
    exact_mod_cast this
  · rw [AmpRefl.card_RT, List.length_map]
    push_cast; linarith
  · have := AmpRefl.length_gates_le (l.map (Sum.inr : X → Lw ⊕ X))
    rw [List.length_map] at this
    exact_mod_cast this

end Refl

/-! ### `Λ` in mode `(m, e)` -/

section Lam

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The branch operators of `Λ` (`m = false`) and of `Λᴴ` (`m = true`) for Hermitian `Q`. -/
noncomputable def branchE (Q : Op X) (m : Bool) (b : Bits (Fin 2)) : Op (Unit ⊕ X) :=
  if b 0 = false then 1
  else if b 1 = false then (if m then -Complex.I else Complex.I) • liftOp Sum.inr Q
  else flagFlip

lemma HcG_mul_self {P : ℕ} {R : Type*} [Fintype R] [DecidableEq R] :
    HcG P R * HcG P R = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff').1 (HcG_mem_unitaryGroup (P := P) (R := R))
  rwa [star_eq_conjTranspose, HcG_conjTranspose] at h

lemma flagFlip_conjTranspose : (flagFlip : Op (Unit ⊕ X))ᴴ = flagFlip := by
  unfold flagFlip
  rw [op_x']
  exact mono_invol_conjTranspose (xFun_xFun _)

/-- **`Λ` in mode `(m, e)`.** -/
theorem execOp_avgOp {Q : Op X} (hQ : Qᴴ = Q) (m e : Bool) :
    execOp (avgOp Q) m e =
      HcG 2 (Unit ⊕ X) * selectOp (fun b => if e then branchE Q m b else 1) * HcG 2 (Unit ⊕ X) := by
  cases e
  · show (1 : Op _) = _
    simp only [Bool.false_eq_true, if_false]
    rw [selectOp_one, Matrix.mul_one, HcG_mul_self]
  · cases m
    · show avgOp Q = _
      have e : (fun b => if true = true then branchE Q false b else 1) = branchOps Q := by
        funext b; unfold branchE branchOps; simp
      rw [e]; rfl
    · show (avgOp Q)ᴴ = _
      unfold avgOp
      rw [conjTranspose_mul, conjTranspose_mul, HcG_conjTranspose, selectOp_conjTranspose',
        ← Matrix.mul_assoc]
      have e : (fun b => (branchOps Q b)ᴴ) = fun b => if true = true then branchE Q true b else 1 := by
        funext b
        simp only [if_true]
        unfold branchE branchOps
        by_cases h0 : b 0 = false
        · simp [h0]
        · by_cases h1 : b 1 = false
          · rw [if_neg h0, if_neg h0, if_pos h1, if_pos h1, if_pos rfl, conjTranspose_smul,
              ← liftOp_conjTranspose Sum.inr_injective, hQ]
            simp [Complex.star_def, Complex.conj_I]
          · rw [if_neg h0, if_neg h0, if_neg h1, if_neg h1]
            exact flagFlip_conjTranspose
      rw [e]

end Lam

end Node

end Graded
