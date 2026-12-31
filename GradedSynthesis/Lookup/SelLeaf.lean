import GradedSynthesis.Lookup.Xor
import GradedSynthesis.Round.LeafLink

/-!
# The selected leaf call (Section 7.1)

The leaf call loads the word `p = f x i j` selected by a preserved label `x` and address `(i, j)`
into a clean program register of `K` qubits by one XOR lookup (`Lookup/Xor.lean`), runs the leaf
circuit `Micro.leafCirc P` on the persistent wires and its temporaries, and XORs the same word
again by a second lookup with a fresh phase state of the same matrix:

* `call`: the circuit; `callE`: the same with both lookups in the elementary gate set;
* `records`, `records_sel`: from the two pending phase states, every one of the `2^{4w}` paired
  records has amplitude `2^{-2w}` and acts as `selOp`, the mode `μ` of the leaf operator of
  `f x i j` on the leaf data (forward, actual adjoint, or the identity for both disabled
  encodings), with the identity on every other wire; both resources are consumed on every branch
  and the program register, the temporaries and the scratch are clean afterwards;
* `records_ind`: with corrections loaded from the label's indicators;
* `records_supplied`, `records_fixed`: composition with any supplier of the two pending states,
  and for a fixed table the Clifford preparation (158);
* `counts_callE`, `counts_callE_ind`, `card_SW`: Toffoli gates, operations and wires;
* `Round.selCall_records`, `Round.selCall_counts`: at the layout `l` with the interpreter
  `Round.leafCircL l` and the height-zero decoding `Round.decU hl 0`;
* `Round.terminal_bits`: `6 s_k w_k² ≤ 252 z_k²` at the last internal level.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace SelLeaf

open LeafCall (wd)
open Micro (PL tL)

section Layout

variable (bexp m K L ah al : ℕ) (C : Type) [Fintype C] [DecidableEq C]

/-- The lookup registers besides the destination: label, high and low address, the two ports,
the low indicators and the two resources. -/
abbrev LkX : Type :=
  Fin L ⊕ Fin ah ⊕ Fin al ⊕ Fin (wd ah al K) ⊕ Fin (wd ah al K) ⊕ Bits (Fin al) ⊕
    Fin (wd ah al K + wd ah al K) ⊕ Fin (wd ah al K + wd ah al K)

/-- **The wires of the selected call**: the leaf circuit's persistent wires (modes, program,
leaf data) and temporaries, a correction workspace `C`, and the lookup registers. -/
abbrev SW : Type := ((PL bexp m K ⊕ Fin (tL bexp m K)) ⊕ C) ⊕ LkX K L ah al

end Layout


/-! ### Two general facts about lifted operators -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A lifted operator changes only its own wires. -/
lemma supp_liftOp_mul {κ : Type*} [Fintype κ] [DecidableEq κ] {g : κ → ι}
    (hg : Function.Injective g) (M : Op κ) {Kc : Type*} {Y : Matrix (Bits ι) Kc ℂ}
    {P : Bits ι → Prop} (hP : ∀ z y, AgreeOff g z y → P y → P z)
    (hY : ∀ z k, Y z k ≠ 0 → P z) : ∀ z k, (liftOp g M * Y) z k ≠ 0 → P z := by
  intro z k hz
  rw [Matrix.mul_apply] at hz
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  rw [liftOp_apply hg] at hy
  split_ifs at hy with h
  · exact hP z y h (hY y k (right_ne_zero_of_mul hy))
  · exact absurd (zero_mul _) hy

/-- **Transport of an identity on clean temporaries.** If `R` maps clean temporaries to clean
temporaries, acting as `V` on the persistent wires, then its lift acts as the lift of `V` on every
input whose temporaries are clean. -/
lemma liftOp_mul_of_cleanEmb {P T : Type*} [Fintype P] [DecidableEq P] [Fintype T]
    [DecidableEq T] {f : P ⊕ T → ι} (hf : Function.Injective f) {R : Op (P ⊕ T)} {V : Op P}
    (hR : R * cleanEmb P T = cleanEmb P T * V) {Kc : Type*} (Y : Matrix (Bits ι) Kc ℂ)
    (hY : ∀ z k, Y z k ≠ 0 → ∀ τ, z (f (Sum.inr τ)) = false) :
    liftOp f R * Y = liftOp (f ∘ Sum.inl) V * Y := by
  have hfl : Function.Injective (f ∘ Sum.inl) := hf.comp Sum.inl_injective
  -- the columns of `R` on clean temporaries
  have hRc : ∀ u v, R u (Sum.elim v fun _ => false) =
      if u ∘ Sum.inr = (fun _ => false) then V (u ∘ Sum.inl) v else 0 := by
    intro u v
    have := congrFun (congrFun hR u) v
    unfold cleanEmb at this
    rw [mul_bemb_apply, bemb_mul_apply] at this
    rw [this]
    by_cases hu : u ∘ Sum.inr = fun _ => false
    · rw [if_pos hu, Finset.sum_eq_single (u ∘ Sum.inl)]
      · rw [if_pos]
        funext w; rcases w with p | t
        · rfl
        · exact congrFun hu t
      · intro b _ hb
        rw [if_neg]
        intro hub; apply hb; rw [hub]; rfl
      · simp
    · rw [if_neg hu]
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      intro hub; apply hu; rw [hub]; rfl
  ext z' k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hzk : Y z k = 0
  · rw [hzk, mul_zero, mul_zero]
  · congr 1
    have hcl := hY z k hzk
    have hzf : z ∘ f = Sum.elim (z ∘ f ∘ Sum.inl) fun _ => false := by
      funext w; rcases w with p | t
      · rfl
      · exact hcl t
    rw [liftOp_apply hf, liftOp_apply hfl, hzf, hRc]
    by_cases h1 : AgreeOff f z' z
    · rw [if_pos h1]
      by_cases h2 : (z' ∘ f) ∘ Sum.inr = fun _ => false
      · rw [if_pos h2, if_pos]
        · rfl
        intro v hv
        by_cases hv' : ∃ a, f a = v
        · obtain ⟨a, rfl⟩ := hv'
          rcases a with p | t
          · exact absurd ⟨p, rfl⟩ hv
          · have := congrFun h2 t
            simp only [Function.comp_apply] at this
            rw [this, hcl t]
        · exact h1 v hv'
      · rw [if_neg h2, if_neg]
        intro h3
        apply h2
        funext t
        simp only [Function.comp_apply]
        rw [h3 _ (by rintro ⟨p, hp⟩; exact Sum.inl_ne_inr (hf hp)), hcl t]
    · rw [if_neg h1, if_neg]
      intro h3
      apply h1
      intro v hv
      exact h3 v fun ⟨p, hp⟩ => hv ⟨Sum.inl p, hp⟩

lemma fun_sum_eq_iff' {α β γ : Type*} (f g : α ⊕ β → γ) :
    f = g ↔ f ∘ Sum.inl = g ∘ Sum.inl ∧ f ∘ Sum.inr = g ∘ Sum.inr := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext x
    rcases x with x | x
    · exact congrFun h1 x
    · exact congrFun h2 x

/-- Entries of the mode selection. -/
lemma modeSelect_apply' {L : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (V : Bits (Fin L) → Op R) (a b : Bits (Fin 2 ⊕ (Fin L ⊕ R))) :
    modeSelect V a b =
      if a ∘ Sum.inl = b ∘ Sum.inl ∧ (a ∘ Sum.inr) ∘ Sum.inl = (b ∘ Sum.inr) ∘ Sum.inl then
        modeOp (V ((a ∘ Sum.inr) ∘ Sum.inl)) (a ∘ Sum.inl) ((a ∘ Sum.inr) ∘ Sum.inr)
          ((b ∘ Sum.inr) ∘ Sum.inr)
      else 0 := by
  simp only [modeSelect, selectOp, Matrix.of_apply]
  by_cases hm : a ∘ Sum.inl = b ∘ Sum.inl
  · rw [if_pos hm]
    by_cases hl : (a ∘ Sum.inr) ∘ Sum.inl = (b ∘ Sum.inr) ∘ Sum.inl
    · rw [if_pos ⟨hm, hl⟩]
      have hi : a ∘ Sum.inr = b ∘ Sum.inr ↔
          (a ∘ Sum.inr) ∘ Sum.inr = (b ∘ Sum.inr) ∘ Sum.inr := by
        rw [fun_sum_eq_iff' (a ∘ Sum.inr)]
        exact ⟨fun h => h.2, fun h => ⟨hl, h⟩⟩
      simp only [modeOp]
      split_ifs <;> simp [hl, hi, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply]
    · rw [if_neg (fun h => hl h.2)]
      have hi : ¬ a ∘ Sum.inr = b ∘ Sum.inr := by
        rw [fun_sum_eq_iff' (a ∘ Sum.inr)]
        exact fun h => hl h.1
      simp only [modeOp]
      split_ifs <;> simp [hl, hi, Ne.symm hl, Matrix.conjTranspose_apply, Matrix.of_apply]
  · rw [if_neg hm, if_neg (fun h => hm h.1)]

end General

variable {bexp m K L ah al : ℕ} {C : Type} [Fintype C] [DecidableEq C]

/-- The placement of the lookup registers: the destination is the leaf program, the resource
is the first (`b = false`) or the second (`b = true`). -/
def eLk (b : Bool) : XorLk.Reg L ah al K → SW bexp m K L ah al C
  | .inl i => .inr (.inl i)
  | .inr (.inl i) => .inr (.inr (.inl i))
  | .inr (.inr (.inl i)) => .inr (.inr (.inr (.inl i)))
  | .inr (.inr (.inr (.inl k))) => .inl (.inl (.inl (.inr (.inl k))))
  | .inr (.inr (.inr (.inr (.inl t)))) => .inr (.inr (.inr (.inr (.inl t))))
  | .inr (.inr (.inr (.inr (.inr (.inl t))))) => .inr (.inr (.inr (.inr (.inr (.inl t)))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl β)))))) =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inl β))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
      if b then .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))))
      else .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl k)))))))

lemma eLk_injective (b : Bool) :
    Function.Injective (eLk (bexp := bexp) (m := m) (C := C) (L := L) (ah := ah) (al := al)
      (K := K) b) := by
  intro x y h
  rcases x with x | x | x | x | x | x | x | x <;> rcases y with y | y | y | y | y | y | y | y <;>
    cases b <;> simp_all [eLk]

/-- The wires of the first (`b = false`) or second (`b = true`) lookup. -/
def W (b : Bool) : XorLk.Wires (SW bexp m K L ah al C) L ah al K := ⟨eLk b, eLk_injective b⟩

/-! ### Placements -/

/-- The interpreter's wires inside the call. -/
def gI : PL bexp m K ⊕ Fin (tL bexp m K) → SW bexp m K L ah al C := fun v => .inl (.inl v)

lemma gI_injective : Function.Injective
    (gI : PL bexp m K ⊕ Fin (tL bexp m K) → SW bexp m K L ah al C) :=
  fun a b h => by simpa [gI] using h

/-- The persistent wires of the interpreter (modes, program, leaf data). -/
def gP : PL bexp m K → SW bexp m K L ah al C := fun p => .inl (.inl (.inl p))

/-- The interpreter's temporaries. -/
def tmpW (τ : Fin (tL bexp m K)) : SW bexp m K L ah al C := .inl (.inl (.inr τ))

/-- The correction workspace. -/
def cW (c : C) : SW bexp m K L ah al C := .inl (.inr c)

/-- The label. -/
def labW (i : Fin L) : SW bexp m K L ah al C := .inr (.inl i)

lemma lab_W (b : Bool) (i : Fin L) :
    (W (bexp := bexp) (m := m) (C := C) (ah := ah) (al := al) (K := K) b).lab i = labW i := rfl

lemma W_lab (b : Bool) :
    (W (bexp := bexp) (m := m) (C := C) (ah := ah) (al := al) (K := K) (L := L) b).lab =
      (W false).lab := rfl
lemma W_hi (b : Bool) :
    (W (bexp := bexp) (m := m) (C := C) (ah := ah) (al := al) (K := K) (L := L) b).hi =
      (W false).hi := by cases b <;> rfl
lemma W_lo (b : Bool) :
    (W (bexp := bexp) (m := m) (C := C) (ah := ah) (al := al) (K := K) (L := L) b).lo =
      (W false).lo := by cases b <;> rfl
lemma W_dst (b : Bool) :
    (W (bexp := bexp) (m := m) (C := C) (ah := ah) (al := al) (K := K) (L := L) b).dst =
      (W false).dst := by cases b <;> rfl
lemma W_pa (b : Bool) :
    (W (bexp := bexp) (m := m) (C := C) (ah := ah) (al := al) (K := K) (L := L) b).pa =
      (W false).pa := by cases b <;> rfl
lemma W_pb (b : Bool) :
    (W (bexp := bexp) (m := m) (C := C) (ah := ah) (al := al) (K := K) (L := L) b).pb =
      (W false).pb := by cases b <;> rfl
lemma W_ind (b : Bool) :
    (W (bexp := bexp) (m := m) (C := C) (ah := ah) (al := al) (K := K) (L := L) b).ind =
      (W false).ind := by cases b <;> rfl

/-- Both lookups apply the same XOR. -/
lemma xorOp_W (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) :
    (W (bexp := bexp) (m := m) (C := C) true).xorOp f = (W false).xorOp f := rfl

lemma clean_W (z : Bits (SW bexp m K L ah al C)) :
    (W (bexp := bexp) (m := m) (C := C) (ah := ah) (al := al) (K := K) (L := L) true).Clean z ↔
      (W false).Clean z := Iff.rfl

/-! ### The circuit -/

section Circuit

variable (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp))

/-- The interpreter (`Micro.leafCirc`) on the call's wires. -/
noncomputable def cI : Circ (SW bexp m K L ah al C) := (Micro.leafCirc P).map gI

/-- **The selected leaf call**: load the word `f x i j` into the clean program register by one
lookup, run the interpreter, and erase the word by a second lookup with a fresh phase state. -/
noncomputable def call
    (corr₁ corr₂ : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate (SW bexp m K L ah al C))) :
    Circ (SW bexp m K L ah al C) :=
  ((W false).circ corr₁).seq ((cI P).seq ((W true).circ corr₂))

/-- The interpreter's only record. -/
lemma recs_cI : (cI (L := L) (ah := ah) (al := al) (C := C) P).recs =
    [liftOp gI (liftOp Micro.outX (Circ.listOp (Micro.leafG P)))] := by
  unfold cI Micro.leafCirc
  rw [Circ.recs_map gI_injective, Circ.recs_map Micro.outX_injective, Circ.recs_legal,
    Circ.recs_ofList]
  rfl

/-- The record of the interpreter is a gate list on the interpreter's wires. -/
lemma rec_cI_eq : liftOp (gI (L := L) (ah := ah) (al := al) (C := C))
    (liftOp Micro.outX (Circ.listOp (Micro.leafG P))) =
      Circ.listOp ((Micro.leafG P).map (Gate.map (gI ∘ Micro.outX))) := by
  rw [Circ.listOp_map (gI_injective.comp Micro.outX_injective),
    liftOp_comp gI_injective Micro.outX_injective]

lemma frame_cI : Circ.Frame ((Micro.leafG P).map (Gate.map (gI ∘ Micro.outX)))
    (fun v : SW bexp m K L ah al C => ∃ u, gI u = v) := by
  intro g hg v hv
  simp only [List.mem_map] at hg
  obtain ⟨g', -, rfl⟩ := hg
  rw [S1.wires_map] at hv
  simp only [List.mem_map] at hv
  obtain ⟨a, -, rfl⟩ := hv
  exact ⟨_, rfl⟩

end Circuit

/-! ### Which wires belong to which part -/

section Wires

lemma eLk_ne_cW (b : Bool) (q : XorLk.Reg L ah al K) (c : C) :
    eLk (bexp := bexp) (m := m) b q ≠ cW c := by
  rcases q with q | q | q | q | q | q | q | q <;> cases b <;> simp [eLk, cW]

lemma eLk_ne_tmpW (b : Bool) (q : XorLk.Reg L ah al K) (τ : Fin (tL bexp m K)) :
    eLk (bexp := bexp) (m := m) (C := C) b q ≠ tmpW τ := by
  rcases q with q | q | q | q | q | q | q | q <;> cases b <;> simp [eLk, tmpW]

lemma not_work_labW (b : Bool) (i : Fin L) :
    ¬(W (bexp := bexp) (m := m) (C := C) (ah := ah) (al := al) (K := K) b).Work (labW i) :=
  (W b).not_work_lab i

lemma not_work_cW (b : Bool) (c : C) :
    ¬(W (bexp := bexp) (m := m) (L := L) (ah := ah) (al := al) (K := K) b).Work (cW c) := by
  rintro ⟨q, -, h⟩
  exact eLk_ne_cW b q c h

lemma not_work_res_other (b : Bool) (k : Fin (wd ah al K + wd ah al K)) :
    ¬(W (bexp := bexp) (m := m) (C := C) (L := L) b).Work ((W !b).res k) := by
  rintro ⟨q, hq, h⟩
  rcases q with q | q | q | q | q | q | q | q <;> cases b <;>
    simp_all [W, XorLk.Wires.res, eLk, XorLk.Wires.isWork]

/-- The lookup registers other than the destination are off the interpreter. -/
lemma not_gI_of (b : Bool) (q : XorLk.Reg L ah al K)
    (hq : ∀ k, q ≠ .inr (.inr (.inr (.inl k)))) (u : PL bexp m K ⊕ Fin (tL bexp m K)) :
    gI u ≠ eLk (C := C) b q := by
  rcases q with q | q | q | q | q | q | q | q <;> cases b <;> simp_all [eLk, gI]

lemma gI_ne_labW (u : PL bexp m K ⊕ Fin (tL bexp m K)) (i : Fin L) :
    gI u ≠ (labW i : SW bexp m K L ah al C) := by simp [gI, labW]

lemma gI_ne_cW (u : PL bexp m K ⊕ Fin (tL bexp m K)) (c : C) :
    gI u ≠ (cW c : SW bexp m K L ah al C) := by simp [gI, cW]

end Wires

/-! ### The interpreter on clean temporaries -/

section Main

variable {P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)}
  {Lk : Bits (Fin K) → Bits (Fin m) → Micro.LSt}

lemma gP_injective : Function.Injective (gP : PL bexp m K → SW bexp m K L ah al C) :=
  fun a b h => by simpa [gP] using h

variable (L ah al C) in
/-- **The interpreter's operator**: the forward, adjoint or disabled leaf operator of the
program register, selected by the modes (`modeSelect`), on the persistent wires. -/
noncomputable def intOp (V : Bits (Fin K) → Op (Micro.QL bexp m)) :
    Op (SW bexp m K L ah al C) :=
  liftOp gP (modeSelect V)

/-- The interpreter acts as its mode selection on every input with clean temporaries. -/
theorem rec_cI_mul (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    {Kc : Type*} (Y : Matrix (Bits (SW bexp m K L ah al C)) Kc ℂ)
    (hY : ∀ z k, Y z k ≠ 0 → ∀ τ, z (tmpW τ) = false) :
    liftOp gI (liftOp Micro.outX (Circ.listOp (Micro.leafG P))) * Y =
      intOp L ah al C (fun p => Micro.csemG Lk p) * Y := by
  have hR : liftOp Micro.outX (Circ.listOp (Micro.leafG P)) *
      cleanEmb (PL bexp m K) (Fin (tL bexp m K)) =
      cleanEmb (PL bexp m K) (Fin (tL bexp m K)) * modeSelect (fun p => Micro.csemG Lk p) := by
    have h := liftOp_mul_bemb_of_compat Micro.wc_outX (Micro.listOp_leafG_mul_bemb hP)
    rw [liftOp_id] at h
    rw [cleanEmb_eq]
    exact h
  exact liftOp_mul_of_cleanEmb gI_injective hR Y hY

end Main

/-! ### The records of the selected call -/

section Records

variable {P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)}
  {Lk : Bits (Fin K) → Bits (Fin m) → Micro.LSt}

/-- Decides disequalities between the call's wires. -/
macro "wires" : tactic => `(tactic| simp [W, eLk, XorLk.Wires.pa, XorLk.Wires.pb,
  XorLk.Wires.ind, XorLk.Wires.res, XorLk.Wires.lab, XorLk.Wires.dst, XorLk.Wires.hi,
  XorLk.Wires.lo, labW, cW, tmpW, gI, gP])

/-- The pending phase state of the lookup on resource `b`. -/
noncomputable def pend (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (b : Bool) : Op (SW bexp m K L ah al C) :=
  selQ (W b).lab (W b).res (XorLk.Wires.lkQ f) * Circ.listOp (Circ.hReg (W b).res)

/-- The XOR lookup of the call (the same for both lookups, `xorOp_W`). -/
noncomputable def xorC (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) :
    Op (SW bexp m K L ah al C) :=
  (W false).xorOp f

/-- Clean program register, interpreter temporaries, ports, low indicators and both
resources. -/
def Good (z : Bits (SW bexp m K L ah al C)) : Prop :=
  (∀ k, z ((W false).dst k) = false) ∧ (∀ τ, z (tmpW τ) = false) ∧ (W false).Clean z ∧
    z ∘ (W false).res = bzero ∧ z ∘ (W true).res = bzero

/-- A predicate reading only the label and the correction workspace. -/
def ReadsLC (G : Bits (SW bexp m K L ah al C) → Prop) : Prop :=
  ∀ z z', (∀ i, z (labW i) = z' (labW i)) → (∀ c, z (cW c) = z' (cW c)) → G z = G z'

lemma ReadsLC.indep_work {G : Bits (SW bexp m K L ah al C) → Prop} (hG : ReadsLC G)
    (b : Bool) : Parity.Indep (W b).Work G :=
  fun z z' hz => hG z z' (fun i => hz _ (not_work_labW b i)) (fun c => hz _ (not_work_cW b c))

lemma clean_eq {z z' : Bits (SW bexp m K L ah al C)}
    (hpa : ∀ t, z ((W false).pa t) = z' ((W false).pa t))
    (hpb : ∀ t, z ((W false).pb t) = z' ((W false).pb t))
    (hind : ∀ β, z ((W false).ind β) = z' ((W false).ind β)) :
    (W false).Clean z = (W false).Clean z' := by
  simp only [XorLk.Wires.Clean, hpa, hpb, hind]

/-- **The selected leaf call from two pending phase states.** Let the input carry the pending
phase states of `F_x` on the two resources (the second prepared before the first lookup), a clean
program register, interpreter temporaries, ports and low indicators, and inputs on which both
corrections are valid; the label, address, modes, leaf data and any other wires are arbitrary
(coherent superpositions included). Every one of the `2^{4w}` paired records of the call acts as
`2^{-2w}` times `X · U · X`: the lookup `X` of the word `f x i j`, the interpreter `U` (the
forward, actual adjoint or disabled leaf operator of the program register, `intOp`) and the
same lookup again. The second phase state survives the first lookup and the interpreter, and
both are consumed on every branch. -/
theorem records (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {corr₁ corr₂ : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate (SW bexp m K L ah al C))}
    {G : Bits (SW bexp m K L ah al C) → Prop}
    (hc₁ : CorrValid corr₁ (W false).lab (W false).port (XorLk.Wires.lkQ f) G)
    (hc₂ : CorrValid corr₂ (W true).lab (W true).port (XorLk.Wires.lkQ f) G)
    (hG : ReadsLC G) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits (SW bexp m K L ah al C)) Kc ℂ} (hE : ∀ z k, E z k ≠ 0 → Good z ∧ G z) :
    RecordsAre (call P corr₁ corr₂)
      ((pend f false : Op (SW bexp m K L ah al C)) *
        ((pend f true : Op (SW bexp m K L ah al C)) * E))
      ((xorC f : Op (SW bexp m K L ah al C)) *
        ((intOp L ah al C (fun p => Micro.csemG Lk p) : Op (SW bexp m K L ah al C)) *
          ((xorC f : Op (SW bexp m K L ah al C)) * E)))
      (1 : Matrix Kc Kc ℂ) (teleWeights (wd ah al K + wd ah al K)) := by
  set X : Op (SW bexp m K L ah al C) := xorC f with hX
  set U : Op (SW bexp m K L ah al C) := intOp L ah al C (fun p => Micro.csemG Lk p) with hU
  set R₂ : Op (SW bexp m K L ah al C) := pend f true with hR₂
  -- the first lookup, with the second phase state pending
  have hs1 : ∀ z k, (R₂ * E) z k ≠ 0 →
      z ∘ (W false).res = bzero ∧ (W false).Clean z ∧ G z := by
    intro z k hz
    rw [hR₂, pend, Matrix.mul_assoc] at hz
    refine Parity.supp_mono_id_mul (Parity.supp_listOp_mul (Parity.frame_hReg (W true).res)
      (P := fun z => z ∘ (W false).res = bzero ∧ (W false).Clean z ∧ G z) ?_
      (fun z k h => ⟨(hE z k h).1.2.2.2.1, (hE z k h).1.2.2.1, (hE z k h).2⟩)) z k hz
    intro y y' hy
    have h1 : y ∘ (W false).res = y' ∘ (W false).res :=
      funext fun j => hy _ (by rintro ⟨i, hi⟩; revert hi; wires)
    show (y ∘ (W false).res = bzero ∧ (W false).Clean y ∧ G y) =
      (y' ∘ (W false).res = bzero ∧ (W false).Clean y' ∧ G y')
    rw [h1, clean_eq (fun t => hy _ (by rintro ⟨i, hi⟩; revert hi; wires))
      (fun t => hy _ (by rintro ⟨i, hi⟩; revert hi; wires))
      (fun β => hy _ (by rintro ⟨i, hi⟩; revert hi; wires)),
      hG y y' (fun i => hy _ (by rintro ⟨j, hj⟩; revert hj; wires))
        (fun c => hy _ (by rintro ⟨j, hj⟩; revert hj; wires))]
  have h1 := (W false).records f hc₁ (hG.indep_work false) hs1
  have hcomm1 : (W false).xorOp f * (R₂ * E) * (1 : Matrix Kc Kc ℂ) =
      R₂ * (X * E) * (1 : Matrix Kc Kc ℂ) := by
    rw [Matrix.mul_one, Matrix.mul_one, hR₂, pend, hX, xorC]
    exact (W false).xorOp_comm_pending f (lab' := (W true).lab) (r' := (W true).res) _
      (fun i => not_work_labW false i) (fun k => not_work_res_other false k)
      (fun k i => by wires) E (fun z k h => (hE z k h).1.2.2.1)
  have h1' := h1.congr_out hcomm1
  -- the interpreter
  have hXtmp : ∀ z k, (X * E) z k ≠ 0 → ∀ τ, z (tmpW τ) = false := by
    refine (W false).supp_xorOp_mul f ?_ (fun z k h => (hE z k h).1.2.1)
    intro y y' hy
    simp only [eq_iff_iff]
    exact ⟨fun h τ => (hy _ (by rintro ⟨j, hj⟩; revert hj; wires)).symm.trans (h τ),
      fun h τ => (hy _ (by rintro ⟨j, hj⟩; revert hj; wires)).trans (h τ)⟩
  have h2 : RecordsAre (cI P) (R₂ * (X * E)) (R₂ * (U * (X * E))) 1 [1] := by
    unfold RecordsAre
    rw [recs_cI]
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    rw [Matrix.mul_one, Complex.ofReal_one, one_smul, hU, ← rec_cI_mul hP _ hXtmp, rec_cI_eq]
    have hS : selQ (W (bexp := bexp) (m := m) (C := C) true).lab (W true).res
        (XorLk.Wires.lkQ f) *
        Circ.listOp ((Micro.leafG P).map (Gate.map (gI (L := L) (ah := ah) (al := al) (C := C) ∘
          Micro.outX))) =
        Circ.listOp ((Micro.leafG P).map (Gate.map (gI ∘ Micro.outX))) *
          selQ (W true).lab (W true).res (XorLk.Wires.lkQ f) := by
      apply Parity.mono_id_comm_listOp (frame_cI P)
      intro y y' hy
      have ha : y ∘ (W true).lab = y' ∘ (W true).lab :=
        funext fun i => hy _ (by rintro ⟨u, hu⟩; revert hu; wires)
      have hb : y ∘ (W true).res = y' ∘ (W true).res :=
        funext fun i => hy _ (by rintro ⟨u, hu⟩; revert hu; wires)
      simp only [ha, hb]
    have hH : Circ.listOp ((Micro.leafG P).map (Gate.map (gI (L := L) (ah := ah) (al := al)
        (C := C) ∘ Micro.outX))) *
        Circ.listOp (Circ.hReg (W (bexp := bexp) (m := m) (C := C) true).res) =
        Circ.listOp (Circ.hReg (W true).res) *
          Circ.listOp ((Micro.leafG P).map (Gate.map (gI ∘ Micro.outX))) :=
      Parity.listOp_comm_of_disjoint (frame_cI P) (Parity.frame_hReg _)
        (fun v ⟨u, hu⟩ ⟨k, hk⟩ => by rw [← hk] at hu; revert hu; wires)
    rw [hR₂, pend]
    generalize Circ.listOp ((Micro.leafG P).map (Gate.map (gI (L := L) (ah := ah) (al := al)
      (C := C) ∘ Micro.outX))) = Lm at hS hH ⊢
    generalize selQ (W (bexp := bexp) (m := m) (C := C) true).lab (W true).res
      (XorLk.Wires.lkQ f) = S at hS ⊢
    generalize Circ.listOp (Circ.hReg (W (bexp := bexp) (m := m) (C := C) (L := L) (ah := ah)
      (al := al) (K := K) true).res) = H at hH ⊢
    calc Lm * (S * H * (X * E)) = (S * Lm) * H * (X * E) := by
          rw [hS]; simp only [Matrix.mul_assoc]
      _ = S * (H * Lm) * (X * E) := by rw [Matrix.mul_assoc S, hH]
      _ = S * H * (Lm * (X * E)) := by simp only [Matrix.mul_assoc]
  -- the second lookup
  have hP3 : Parity.Indep (fun v => ∃ k, (W false).dst k = v)
      (fun z : Bits (SW bexp m K L ah al C) =>
        z ∘ (W true).res = bzero ∧ (W true).Clean z ∧ G z) := by
    intro y y' hy
    have h1 : y ∘ (W true).res = y' ∘ (W true).res :=
      funext fun j => hy _ (by rintro ⟨i, hi⟩; revert hi; wires)
    show (y ∘ (W true).res = bzero ∧ (W true).Clean y ∧ G y) =
      (y' ∘ (W true).res = bzero ∧ (W true).Clean y' ∧ G y')
    rw [h1, show (W true).Clean y = (W true).Clean y' from
        clean_eq (fun t => hy _ (by rintro ⟨i, hi⟩; revert hi; wires))
          (fun t => hy _ (by rintro ⟨i, hi⟩; revert hi; wires))
          (fun β => hy _ (by rintro ⟨i, hi⟩; revert hi; wires)),
      hG y y' (fun i => hy _ (by rintro ⟨j, hj⟩; revert hj; wires))
        (fun c => hy _ (by rintro ⟨j, hj⟩; revert hj; wires))]
  have hs3 : ∀ z k, (U * (X * E)) z k ≠ 0 →
      z ∘ (W true).res = bzero ∧ (W true).Clean z ∧ G z := by
    refine supp_liftOp_mul gP_injective _ ?_ ?_
    · intro y y' hy hy'
      have h1 : y ∘ (W true).res = y' ∘ (W true).res :=
        funext fun j => hy _ (by rintro ⟨i, hi⟩; revert hi; wires)
      have h2 : (W true).Clean y = (W true).Clean y' :=
        clean_eq (fun t => hy _ (by rintro ⟨i, hi⟩; revert hi; wires))
          (fun t => hy _ (by rintro ⟨i, hi⟩; revert hi; wires))
          (fun β => hy _ (by rintro ⟨i, hi⟩; revert hi; wires))
      have h3 : G y = G y' := hG y y' (fun i => hy _ (by rintro ⟨j, hj⟩; revert hj; wires))
        (fun c => hy _ (by rintro ⟨j, hj⟩; revert hj; wires))
      rw [h1, h2, h3]
      exact hy'
    · exact (W false).supp_xorOp_mul f hP3 (fun z k h =>
        ⟨(hE z k h).1.2.2.2.2, (hE z k h).1.2.2.1, (hE z k h).2⟩)
  have h3 := (W true).records f hc₂ (hG.indep_work true) hs3
  -- composition
  have h := h1'.seq (h2.seq h3)
  simp only [Matrix.mul_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_map] at h
  have hw : ((teleWeights (wd ah al K)).flatMap fun g =>
      List.map ((fun x => x * g) ∘ fun x => x * 1) (teleWeights (wd ah al K))) =
      teleWeights (wd ah al K + wd ah al K) := by
    rw [← teleWeights_seq]
    congr 1
    funext g
    apply List.map_congr_left
    intro x _
    simp
  rw [hw] at h
  exact h

end Records

/-! ### The selected leaf operator -/

section SelOp

/-- The mode wires. -/
def modeW (i : Fin 2) : SW bexp m K L ah al C := gP (.inl i)

/-- The leaf data wires. -/
def qW (q : Micro.QL bexp m) : SW bexp m K L ah al C := gP (.inr (.inr q))

lemma qW_injective : Function.Injective (qW : Micro.QL bexp m → SW bexp m K L ah al C) :=
  fun a b h => by simpa [qW, gP] using h

/-- Decides disequalities between the call's wires, data and modes included. -/
macro "wires2" : tactic => `(tactic| simp [W, eLk, XorLk.Wires.pa, XorLk.Wires.pb,
  XorLk.Wires.ind, XorLk.Wires.res, XorLk.Wires.lab, XorLk.Wires.dst, XorLk.Wires.hi,
  XorLk.Wires.lo, labW, cW, tmpW, gI, gP, qW, modeW])

variable (L ah al C) in
/-- **The selected leaf operator.** For the label `x`, the address `(i, j)` and the modes `μ`
it applies the mode `μ` (forward, adjoint or disabled) of the leaf operator of the word
`f x i j` to the leaf data, and it is the identity on all other wires. -/
noncomputable def selOp (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) : Op (SW bexp m K L ah al C) :=
  Matrix.of fun z' z => if AgreeOff qW z' z then
    modeOp (V (f (z ∘ (W false).lab) (z ∘ (W false).hi) (z ∘ (W false).lo)))
      (z ∘ modeW) (z' ∘ qW) (z ∘ qW) else 0

/-- **Load, interpret, erase.** On inputs with a clean program register, the lookup, the
interpreter and the lookup again act as the selected leaf operator; in particular the program
register is clean afterwards on every branch, including the adjoint and disabled modes and
malformed words. -/
theorem xUx_eq (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) {Kc : Type*}
    (E : Matrix (Bits (SW bexp m K L ah al C)) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → z ∘ (W (bexp := bexp) (m := m) (C := C) false).dst = bzero) :
    (xorC f : Op (SW bexp m K L ah al C)) *
        ((intOp L ah al C V : Op (SW bexp m K L ah al C)) *
          ((xorC f : Op (SW bexp m K L ah al C)) * E)) =
      (selOp L ah al C f V : Op (SW bexp m K L ah al C)) * E := by
  set ψ := (W (bexp := bexp) (m := m) (C := C) false).xorMap f with hψ
  have hoff : ∀ y v, (∀ k, (W (bexp := bexp) (m := m) (C := C) false).dst k ≠ v) →
      ψ y v = y v := fun y v hv => (W false).xorMap_apply_of_not_dst f y v hv
  ext z' k
  rw [xorC, (W false).xorOp_mul_apply, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hzk : E z k = 0
  · rw [hzk, mul_zero, mul_zero]
  congr 1
  have hz0 := hE z k hzk
  rw [(W false).mul_xorOp_apply, intOp, liftOp_apply gP_injective, modeSelect_apply',
    selOp, Matrix.of_apply]
  -- the parts of the interpreter's wires after the XOR
  have hmode : ∀ y, ((ψ y ∘ gP) ∘ Sum.inl : Bits (Fin 2)) = y ∘ modeW := fun y =>
    funext fun i => hoff y _ (fun k => by wires2)
  have hdat : ∀ y, ((ψ y ∘ gP) ∘ Sum.inr) ∘ Sum.inr = y ∘ qW := fun y =>
    funext fun q => hoff y _ (fun k => by wires2)
  have hprog : ∀ y, ((ψ y ∘ gP) ∘ Sum.inr) ∘ Sum.inl =
      bxor (y ∘ (W false).dst) (f (y ∘ (W false).lab) (y ∘ (W false).hi) (y ∘ (W false).lo)) :=
    fun y => (W false).xorMap_dst f y
  rw [hmode, hmode, hdat, hdat, hprog, hprog, hz0, bxor_zero_left]
  have hlab : ∀ y, ψ y ∘ (W false).lab = y ∘ (W false).lab := (W false).xorMap_lab f
  by_cases hq : AgreeOff qW z' z
  · -- the data is the only difference
    have hag : ∀ v, (¬∃ q, qW q = v) → z' v = z v := hq
    have h1 : z' ∘ (W false).lab = z ∘ (W false).lab :=
      funext fun i => hag _ (by rintro ⟨q, hq⟩; revert hq; wires2)
    have h2 : z' ∘ (W false).hi = z ∘ (W false).hi :=
      funext fun i => hag _ (by rintro ⟨q, hq⟩; revert hq; wires2)
    have h3 : z' ∘ (W false).lo = z ∘ (W false).lo :=
      funext fun i => hag _ (by rintro ⟨q, hq⟩; revert hq; wires2)
    have h4 : z' ∘ (W false).dst = z ∘ (W false).dst :=
      funext fun i => hag _ (by rintro ⟨q, hq⟩; revert hq; wires2)
    have h5 : z' ∘ modeW = z ∘ modeW := funext fun i => hag _ (by rintro ⟨q, hq⟩; revert hq; wires2)
    have hgp : AgreeOff gP (ψ z') (ψ z) := by
      intro v hv
      have hvd : ∀ k, (W false).dst k ≠ v := fun k h => hv ⟨_, h⟩
      rw [hoff z' v hvd, hoff z v hvd]
      exact hag v fun ⟨q, hq⟩ => hv ⟨_, hq⟩
    rw [if_pos hgp, if_pos hq, h1, h2, h3, h4, hz0, bxor_zero_left, h5, if_pos ⟨rfl, rfl⟩]
  · rw [if_neg hq]
    split_ifs with hgp hc
    · exfalso
      apply hq
      intro v hv
      have hl : ∀ w, (¬∃ u, gP u = w) → z' w = z w := fun w hw => by
        have hwd : ∀ k, (W false).dst k ≠ w := fun k h => hw ⟨_, h⟩
        rw [← hoff z' w hwd, ← hoff z w hwd]
        exact hgp w hw
      have h1 : z' ∘ (W false).lab = z ∘ (W false).lab :=
        funext fun i => hl _ (by rintro ⟨u, hu⟩; revert hu; wires2)
      have h2 : z' ∘ (W false).hi = z ∘ (W false).hi :=
        funext fun i => hl _ (by rintro ⟨u, hu⟩; revert hu; wires2)
      have h3 : z' ∘ (W false).lo = z ∘ (W false).lo :=
        funext fun i => hl _ (by rintro ⟨u, hu⟩; revert hu; wires2)
      obtain ⟨hc1, hc2⟩ := hc
      rw [h1, h2, h3] at hc2
      have hd : z' ∘ (W false).dst = bzero := by
        have := congrArg (fun u => bxor u (f (z ∘ (W false).lab) (z ∘ (W false).hi)
          (z ∘ (W false).lo))) hc2
        simp only [bxor_bxor_cancel] at this
        rw [this]
        funext i
        simp [bxor, bzero]
      by_cases hvP : ∃ u, gP u = v
      · obtain ⟨u, rfl⟩ := hvP
        rcases u with i | (k' | q)
        · exact congrFun hc1 i
        · have e1 := congrFun hd k'
          have e2 := congrFun hz0 k'
          exact e1.trans e2.symm
        · exact absurd ⟨q, rfl⟩ hv
      · exact hl v hvP
    · rfl
    · rfl

end SelOp

/-! ### The selected leaf call -/

section Final

variable {P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)}
  {Lk : Bits (Fin K) → Bits (Fin m) → Micro.LSt}

lemma good_dst {z : Bits (SW bexp m K L ah al C)} (h : Good z) :
    z ∘ (W false).dst = bzero := funext fun k => h.1 k

/-- **The selected leaf call of Section 7.1, from two pending phase states.** Every one of the
`2^{4w}` paired records has amplitude `2^{-2w}`, independent of the input, and acts as the
selected leaf operator: for the label `x`, the address `(i, j)` and the modes `μ`, the mode `μ` of
the leaf operator of the word `f x i j` on the leaf data, the identity on all other wires; the
program register, the temporaries, the ports and both resources are clean afterwards. -/
theorem records_sel (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {corr₁ corr₂ : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate (SW bexp m K L ah al C))}
    {G : Bits (SW bexp m K L ah al C) → Prop}
    (hc₁ : CorrValid corr₁ (W false).lab (W false).port (XorLk.Wires.lkQ f) G)
    (hc₂ : CorrValid corr₂ (W true).lab (W true).port (XorLk.Wires.lkQ f) G)
    (hG : ReadsLC G) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits (SW bexp m K L ah al C)) Kc ℂ} (hE : ∀ z k, E z k ≠ 0 → Good z ∧ G z) :
    RecordsAre (call P corr₁ corr₂)
      ((pend f false : Op (SW bexp m K L ah al C)) *
        ((pend f true : Op (SW bexp m K L ah al C)) * E))
      ((selOp L ah al C f (fun p => Micro.csemG Lk p) : Op (SW bexp m K L ah al C)) * E)
      (1 : Matrix Kc Kc ℂ) (teleWeights (wd ah al K + wd ah al K)) := by
  have h := records hP f hc₁ hc₂ hG hE
  rwa [xUx_eq f _ E (fun z k hz => good_dst (hE z k hz).1)] at h

/-- A supplier of the two pending states composes with the call. -/
theorem records_supplied (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {corr₁ corr₂ : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate (SW bexp m K L ah al C))}
    {G : Bits (SW bexp m K L ah al C) → Prop}
    (hc₁ : CorrValid corr₁ (W false).lab (W false).port (XorLk.Wires.lkQ f) G)
    (hc₂ : CorrValid corr₂ (W true).lab (W true).port (XorLk.Wires.lkQ f) G)
    (hG : ReadsLC G) {Kc K₀ : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits (SW bexp m K L ah al C)) Kc ℂ} (hE : ∀ z k, E z k ≠ 0 → Good z ∧ G z)
    {sup : Circ (SW bexp m K L ah al C)} {E₀ : Matrix (Bits (SW bexp m K L ah al C)) K₀ ℂ}
    {V : Matrix Kc K₀ ℂ} {γ : List ℝ}
    (hs : RecordsAre sup E₀ ((pend f false : Op (SW bexp m K L ah al C)) *
      ((pend f true : Op (SW bexp m K L ah al C)) * E)) V γ) :
    RecordsAre (sup.seq (call P corr₁ corr₂)) E₀
      ((selOp L ah al C f (fun p => Micro.csemG Lk p) : Op (SW bexp m K L ah al C)) * E)
      ((1 : Matrix Kc Kc ℂ) * V)
      (γ.flatMap fun g => (teleWeights (wd ah al K + wd ah al K)).map (· * g)) :=
  hs.seq (records_sel hP f hc₁ hc₂ hG hE)

/-- **A fixed table** (`L = 0`): each pending state is the Clifford preparation of (158) for the
padded matrix of the table. -/
lemma pend_eq_phasePrep (f : Bits (Fin 0) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (b : Bool) :
    (pend f b : Op (SW bexp m K 0 ah al C)) =
      Circ.listOp (Circ.phasePrep (W b).res (XorLk.Wires.lkF f fun i => i.elim0)) := by
  rw [listOp_phasePrep (W b).lab, pend]
  congr 2
  funext x
  rw [show x = (fun i => i.elim0) from funext fun i => i.elim0]
  rfl

/-- **The self-contained selected call for a fixed table**: prepare both phase states by
Clifford circuits (`Circ.phasePrep`), then run the call. -/
theorem records_fixed (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (f : Bits (Fin 0) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {corr₁ corr₂ : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate (SW bexp m K 0 ah al C))}
    {G : Bits (SW bexp m K 0 ah al C) → Prop}
    (hc₁ : CorrValid corr₁ (W false).lab (W false).port (XorLk.Wires.lkQ f) G)
    (hc₂ : CorrValid corr₂ (W true).lab (W true).port (XorLk.Wires.lkQ f) G)
    (hG : ReadsLC G) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits (SW bexp m K 0 ah al C)) Kc ℂ} (hE : ∀ z k, E z k ≠ 0 → Good z ∧ G z) :
    RecordsAre ((Circ.ofList (Circ.phasePrep (W true).res (XorLk.Wires.lkF f fun i => i.elim0) ++
        Circ.phasePrep (W false).res (XorLk.Wires.lkF f fun i => i.elim0))).seq
        (call P corr₁ corr₂)) E
      ((selOp 0 ah al C f (fun p => Micro.csemG Lk p) : Op (SW bexp m K 0 ah al C)) * E)
      (1 : Matrix Kc Kc ℂ) (teleWeights (wd ah al K + wd ah al K)) := by
  apply RecordsAre.ofList_seq
  rw [Circ.listOp_append, ← pend_eq_phasePrep, ← pend_eq_phasePrep, Matrix.mul_assoc]
  exact records_sel hP f hc₁ hc₂ hG hE

/-! #### Indicator-loaded corrections -/

/-- The label indicators in the workspace `Bits (Fin L) ⊕ Unit`. -/
def eInd (a : Bits (Fin L)) : SW bexp m K L ah al (Bits (Fin L) ⊕ Unit) := cW (.inl a)

/-- The load wire in the workspace `Bits (Fin L) ⊕ Unit`. -/
def tInd : SW bexp m K L ah al (Bits (Fin L) ⊕ Unit) := cW (.inr ())

/-- The indicator-loaded corrections of the lookup on resource `b`. -/
noncomputable def corrInd (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (b : Bool) : Bits (Fin (wd ah al K + wd ah al K)) →
      List (Gate (SW bexp m K L ah al (Bits (Fin L) ⊕ Unit))) :=
  Circ.feedCorr eInd tInd (W b).port (XorLk.Wires.lkQ f)

lemma port_ne_tInd (b : Bool) (k : Fin (wd ah al K + wd ah al K)) :
    (W (bexp := bexp) (m := m) (L := L) (C := Bits (Fin L) ⊕ Unit) (K := K) (ah := ah) (al := al)
      b).port k ≠ tInd := by
  rcases (W (bexp := bexp) (m := m) (L := L) (C := Bits (Fin L) ⊕ Unit) (K := K) (ah := ah)
    (al := al) b).port_cases k with ⟨t, ht⟩ | ⟨t, ht⟩ <;> rw [ht] <;> cases b <;>
    simp [W, eLk, XorLk.Wires.pa, XorLk.Wires.pb, tInd, cW]

lemma eInd_ne_tInd (a : Bits (Fin L)) :
    (eInd a : SW bexp m K L ah al (Bits (Fin L) ⊕ Unit)) ≠ tInd := by simp [eInd, tInd, cW]

lemma readsLC_goodInd : ReadsLC (GoodInd (labW (bexp := bexp) (m := m) (K := K) (ah := ah)
    (al := al) (C := Bits (Fin L) ⊕ Unit) (L := L)) eInd tInd) := by
  intro z z' hl hc
  have h1 : z ∘ labW = z' ∘ labW := funext hl
  simp only [GoodInd, eInd, tInd, h1, hc]

/-- **The selected leaf call with indicator-loaded corrections**, from one-hot indicators of the
label in the workspace and a clean load wire. -/
theorem records_ind (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits (SW bexp m K L ah al (Bits (Fin L) ⊕ Unit))) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 → Good z ∧ GoodInd labW eInd tInd z) :
    RecordsAre (call P (corrInd f false) (corrInd f true))
      ((pend f false : Op (SW bexp m K L ah al (Bits (Fin L) ⊕ Unit))) *
        ((pend f true : Op (SW bexp m K L ah al (Bits (Fin L) ⊕ Unit))) * E))
      ((selOp L ah al (Bits (Fin L) ⊕ Unit) f (fun p => Micro.csemG Lk p) :
        Op (SW bexp m K L ah al (Bits (Fin L) ⊕ Unit))) * E)
      (1 : Matrix Kc Kc ℂ) (teleWeights (wd ah al K + wd ah al K)) :=
  records_sel hP f (feedCorr_valid (port_ne_tInd false) eInd_ne_tInd)
    (feedCorr_valid (port_ne_tInd true) eInd_ne_tInd) readsLC_goodInd hE

/-! #### The elementary circuit and its counts -/

variable (P) in
/-- **The elementary selected call**: the two lookups rewritten in the elementary gate set, and
the (already elementary) leaf circuit between them. -/
noncomputable def callE
    (corr₁ corr₂ : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate (SW bexp m K L ah al C))) :
    Circ (SW bexp m K L ah al C) :=
  (Circ.legal ((W false).circ corr₁)).seq ((cI P).seq (Circ.legal ((W true).circ corr₂)))

lemma recs_callE
    (corr₁ corr₂ : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate (SW bexp m K L ah al C))) :
    (callE P corr₁ corr₂).recs = (call P corr₁ corr₂).recs := by
  simp only [callE, call, Circ.recs_seq, Circ.recs_legal]

/-- The elementary call has the records of the call. -/
lemma RecordsAre.of_callE
    {corr₁ corr₂ : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate (SW bexp m K L ah al C))}
    {Kc Kc' : Type*} [Fintype Kc'] {E : Matrix (Bits (SW bexp m K L ah al C)) Kc ℂ}
    {E' : Matrix (Bits (SW bexp m K L ah al C)) Kc' ℂ} {V : Matrix Kc' Kc ℂ} {γ : List ℝ}
    (h : RecordsAre (call P corr₁ corr₂) E E' V γ) : RecordsAre (callE P corr₁ corr₂) E E' V γ := by
  unfold RecordsAre at h ⊢
  rwa [recs_callE]

/-- **Resources of the elementary selected call**: elementary; Toffoli gates at most the two
lookups' `6w` each, their corrections' and the leaf circuit's; operations at most three times the
lookups' `18w + B` each and the leaf circuit's. The correction costs `T` and `B` are those of the
supplied corrections (for the instruction reads of Sections 7.5 and 7.6 they are counted there). -/
theorem counts_callE (hK : 1 ≤ K)
    (corr₁ corr₂ : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate (SW bexp m K L ah al C)))
    (T B : ℕ) (hT₁ : ∀ s, ((corr₁ s).map Gate.tof).sum ≤ T)
    (hT₂ : ∀ s, ((corr₂ s).map Gate.tof).sum ≤ T)
    (hB₁ : ∀ s, (corr₁ s).length ≤ B) (hB₂ : ∀ s, (corr₂ s).length ≤ B)
    (hN₁ : ∀ s, ∀ g ∈ corr₁ s, g.NoT) (hN₂ : ∀ s, ∀ g ∈ corr₂ s, g.NoT) :
    (callE P corr₁ corr₂).Elem ∧
      (callE P corr₁ corr₂).tofCount ≤
        2 * (6 * wd ah al K + T) + (Micro.leafCirc P).tofCount ∧
      (callE P corr₁ corr₂).opCount ≤
        2 * (3 * (18 * wd ah al K + B)) + (Micro.leafCirc P).opCount := by
  obtain ⟨e₁, -, t₁, o₁⟩ := (W false).legal_circ corr₁ hN₁
  obtain ⟨e₂, -, t₂, o₂⟩ := (W true).legal_circ corr₂ hN₂
  have c₁ := (W false).counts_circ_le hK corr₁ T B hT₁ hB₁
  have c₂ := (W true).counts_circ_le hK corr₂ T B hT₂ hB₂
  refine ⟨Circ.Elem.seq e₁ (Circ.Elem.seq ((Micro.elem_leafCirc P).map gI_injective) e₂), ?_, ?_⟩
  · simp only [callE, Circ.tofCount_seq, cI, Circ.tofCount_map]
    omega
  · simp only [callE, Circ.opCount_seq, cI, Circ.opCount_map]
    omega

lemma noT_corrInd (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) (b : Bool)
    (s : Bits (Fin (wd ah al K + wd ah al K))) :
    ∀ g ∈ corrInd (bexp := bexp) (m := m) f b s, g.NoT := by
  intro g hg
  simp only [corrInd, Circ.feedCorr, Circ.loadBlock, Circ.parityLoad, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_reverse, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with (⟨k, _, ((⟨x, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩)⟩ | ((⟨x, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩))
    <;> trivial

/-- **Resources of the elementary selected call with indicator-loaded corrections**: the loaded
corrections add no Toffoli gates, so the Toffoli gates are the two lookups' `6w` each and the
leaf circuit's. -/
theorem counts_callE_ind (hK : 1 ≤ K)
    (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) :
    (callE P (corrInd f false) (corrInd f true)).Elem ∧
      (callE P (corrInd f false) (corrInd f true)).tofCount ≤
        2 * (6 * wd ah al K) + (Micro.leafCirc P).tofCount ∧
      (callE P (corrInd f false) (corrInd f true)).opCount ≤
        2 * (3 * (18 * wd ah al K + (wd ah al K + wd ah al K + 1) * (2 * 2 ^ L + 1))) +
          (Micro.leafCirc P).opCount := by
  have hT : ∀ b s, ((corrInd (bexp := bexp) (m := m) (ah := ah) (al := al) (K := K) f b s).map
      Gate.tof).sum ≤ 0 := by
    intro b s
    rw [Nat.le_zero]
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
    exact feedCorr_noT s g hg
  have hB : ∀ b s, (corrInd (bexp := bexp) (m := m) (ah := ah) (al := al) (K := K) f b s).length ≤
      (wd ah al K + wd ah al K + 1) * (2 * 2 ^ L + 1) := fun b s =>
    length_feedCorr_le (W b).port (XorLk.Wires.lkQ f) s
  have := counts_callE (P := P) hK (corrInd f false) (corrInd f true) 0 _ (hT false) (hT true)
    (hB false) (hB true) (noT_corrInd f false) (noT_corrInd f true)
  simpa using this

/-- **Wires of the selected call**: the leaf circuit's persistent wires and temporaries, the
correction workspace, the label and address, the two ports of `w` wires, `2^al` low indicators
and two resources of `2w` wires. -/
lemma card_SW : Fintype.card (SW bexp m K L ah al C) =
    (Fintype.card (PL bexp m K) + tL bexp m K + Fintype.card C) +
      (L + (ah + (al + (wd ah al K + (wd ah al K + (2 ^ al +
        ((wd ah al K + wd ah al K) + (wd ah al K + wd ah al K)))))))) := by
  simp [SW, LkX, Fintype.card_sum]

end Final

end SelLeaf

/-! ### The selected leaf call at the layout `l` -/

namespace Round

open Prog Logical Sec5 Depth Precision
open LeafCall (wd)

variable {l L ah al : ℕ} {C : Type} [Fintype C] [DecidableEq C]

/-- The interpreter of the call is `Round.leafCircL` on the call's wires. -/
lemma cI_eq_leafCircL :
    (SelLeaf.cI (L := L) (ah := ah) (al := al) (C := C)
      (Micro.decP7 (bexp l) (gridExp l) (KL l))) = (leafCircL l).map SelLeaf.gI := rfl

/-- **The selected leaf call at the layout `l`**: from two pending phase states for the table
`f`, the call with the interpreter `Round.leafCircL` acts on every record as `2^{-2w}` times the
selected mode of the height-zero decoding `Round.decU hl 0 (f x i j)`. -/
theorem selCall_records (F : SeedFamily l) (hl : 4095 ≤ l)
    (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin (KL l)))
    {corr₁ corr₂ : Bits (Fin (wd ah al (KL l) + wd ah al (KL l))) →
      List (Gate (SelLeaf.SW (bexp l) (gridExp l) (KL l) L ah al C))}
    {G : Bits (SelLeaf.SW (bexp l) (gridExp l) (KL l) L ah al C) → Prop}
    (hc₁ : CorrValid corr₁ (SelLeaf.W false).lab (SelLeaf.W false).port (XorLk.Wires.lkQ f) G)
    (hc₂ : CorrValid corr₂ (SelLeaf.W true).lab (SelLeaf.W true).port (XorLk.Wires.lkQ f) G)
    (hG : SelLeaf.ReadsLC G) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits (SelLeaf.SW (bexp l) (gridExp l) (KL l) L ah al C)) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 → SelLeaf.Good z ∧ G z) :
    RecordsAre (SelLeaf.call (Micro.decP7 (bexp l) (gridExp l) (KL l)) corr₁ corr₂)
      ((SelLeaf.pend f false : Op (SelLeaf.SW (bexp l) (gridExp l) (KL l) L ah al C)) *
        ((SelLeaf.pend f true : Op (SelLeaf.SW (bexp l) (gridExp l) (KL l) L ah al C)) * E))
      ((SelLeaf.selOp L ah al C f (fun x => decU (F := F) hl 0 x) :
        Op (SelLeaf.SW (bexp l) (gridExp l) (KL l) L ah al C)) * E)
      (1 : Matrix Kc Kc ℂ) (teleWeights (wd ah al (KL l) + wd ah al (KL l))) :=
  SelLeaf.records_sel (Micro.decPB_eval 7 _ _ _) f hc₁ hc₂ hG hE

lemma one_le_KL (l : ℕ) : 1 ≤ KL l := by
  unfold KL
  have : 1 ≤ (2 ^ bexp l) ^ 2 := Nat.one_le_pow _ _ (Nat.two_pow_pos _)
  omega

/-- **The selected leaf call at the layout `l` with indicator-loaded corrections.** -/
theorem selCall_records_ind (F : SeedFamily l) (hl : 4095 ≤ l)
    (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin (KL l)))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits (SelLeaf.SW (bexp l) (gridExp l) (KL l) L ah al (Bits (Fin L) ⊕ Unit))) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 → SelLeaf.Good z ∧ GoodInd SelLeaf.labW SelLeaf.eInd SelLeaf.tInd z) :
    RecordsAre (SelLeaf.call (Micro.decP7 (bexp l) (gridExp l) (KL l)) (SelLeaf.corrInd f false)
        (SelLeaf.corrInd f true))
      ((SelLeaf.pend f false :
          Op (SelLeaf.SW (bexp l) (gridExp l) (KL l) L ah al (Bits (Fin L) ⊕ Unit))) *
        ((SelLeaf.pend f true :
          Op (SelLeaf.SW (bexp l) (gridExp l) (KL l) L ah al (Bits (Fin L) ⊕ Unit))) * E))
      ((SelLeaf.selOp L ah al (Bits (Fin L) ⊕ Unit) f (fun x => decU (F := F) hl 0 x) :
        Op (SelLeaf.SW (bexp l) (gridExp l) (KL l) L ah al (Bits (Fin L) ⊕ Unit))) * E)
      (1 : Matrix Kc Kc ℂ) (teleWeights (wd ah al (KL l) + wd ah al (KL l))) :=
  SelLeaf.records_ind (Micro.decPB_eval 7 _ _ _) f hE

set_option maxHeartbeats 1000000 in
/-- **Resources of the elementary selected call at the layout `l`**: the two lookups (`6w` Toffoli
gates and `18w + B` operations each, before legalisation, plus the corrections' `T`), and the leaf
circuit of `Micro.counts_leafCircB`; at most three operations per gate after legalisation. -/
theorem selCall_counts (l : ℕ)
    (corr₁ corr₂ : Bits (Fin (wd ah al (KL l) + wd ah al (KL l))) →
      List (Gate (SelLeaf.SW (bexp l) (gridExp l) (KL l) L ah al C)))
    (T B : ℕ) (hT₁ : ∀ s, ((corr₁ s).map Gate.tof).sum ≤ T)
    (hT₂ : ∀ s, ((corr₂ s).map Gate.tof).sum ≤ T)
    (hB₁ : ∀ s, (corr₁ s).length ≤ B) (hB₂ : ∀ s, (corr₂ s).length ≤ B)
    (hN₁ : ∀ s, ∀ g ∈ corr₁ s, g.NoT) (hN₂ : ∀ s, ∀ g ∈ corr₂ s, g.NoT) :
    (SelLeaf.callE (Micro.decP7 (bexp l) (gridExp l) (KL l)) corr₁ corr₂).Elem ∧
      (SelLeaf.callE (Micro.decP7 (bexp l) (gridExp l) (KL l)) corr₁ corr₂).tofCount ≤
        2 * (6 * wd ah al (KL l) + T) + (50 + 2 * gridExp l +
          16 * (2 + (17 + 7 * gridExp l + 8 * bexp l) * KL l) + 48 * bexp l) ∧
      (SelLeaf.callE (Micro.decP7 (bexp l) (gridExp l) (KL l)) corr₁ corr₂).opCount ≤
        2 * (3 * (18 * wd ah al (KL l) + B)) + 3 * (50 + 2 * gridExp l +
          16 * (2 + (17 + 7 * gridExp l + 8 * bexp l) * KL l) + 48 * bexp l) := by
  obtain ⟨e, t, o⟩ := SelLeaf.counts_callE (P := Micro.decP7 (bexp l) (gridExp l) (KL l))
    (one_le_KL l) corr₁ corr₂ T B hT₁ hT₂ hB₁ hB₂ hN₁ hN₂
  have h := Micro.counts_leafCircB (bexp l) (gridExp l) (KL l)
  exact ⟨e, t.trans (Nat.add_le_add_left h.1 _), o.trans (Nat.add_le_add_left h.2.1 _)⟩

/-- The phase state consumed by use `u` (`0`: load, `1`: erase) of call `t` among the three calls
of one colour, which read the same table `f`. -/
noncomputable def occ (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin (KL l)))
    (_t : Fin 3) (u : Fin 2) : Op (SelLeaf.SW (bexp l) (gridExp l) (KL l) L ah al C) :=
  SelLeaf.pend f (u = 1)

/-- **Two triples per colour**: the six phase states of the three calls of one colour form two
triples, the loads and the erasures, of identical label-selected phase states of the same matrix
`F_x` (`XorLk.Wires.lkQ f`) on resources of the common width `2w`. -/
lemma occ_eq (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin (KL l)))
    (t t' : Fin 3) (u : Fin 2) :
    occ (C := C) f t u = occ f t' u ∧
      occ (C := C) f t u = selQ (SelLeaf.W (u = 1)).lab (SelLeaf.W (u = 1)).res
        (XorLk.Wires.lkQ f) * Circ.listOp (Circ.hReg (SelLeaf.W (u = 1)).res) :=
  ⟨rfl, rfl⟩

/-- **The coefficient count at the last internal level** (Section 7.3). With the split (187) of
the `M_k = 2^{MkExp l}` strings of `K = 21 b²` bits into `2^{MkExp l - a}` high and `2^a` low
indices, the `6 s_k` occurrences of the common width `w_k` (two triples per colour, `s_k`
colours) have `6 s_k w_k² ≤ 12 s_k M_k K = 252 z_k²` coefficients, with `s_k = 2^{f(u_k)}`,
`D_k = 2^{u_k}` and `z_k = D_k b`. -/
theorem terminal_bits (hl : 4095 ≤ l) : ∃ a ≤ MkExp l,
    6 * 2 ^ ff (uu l (kk l)) * (wd (MkExp l - a) a (KL l)) ^ 2 ≤
      252 * (2 ^ uu l (kk l) * 2 ^ bexp l) ^ 2 := by
  obtain ⟨a, ha, -, -, h1, h2⟩ := lookup_split (MkExp l) (KL l) (one_le_KL l) (KL_le_Mk hl)
  refine ⟨a, ha, ?_⟩
  have hw : (wd (MkExp l - a) a (KL l)) ^ 2 ≤ 2 * 2 ^ MkExp l * KL l := by
    unfold LeafCall.wd
    rcases le_total (2 ^ (MkExp l - a)) (2 ^ a * KL l) with h | h
    · rw [max_eq_right h]; exact h2
    · rw [max_eq_left h]; exact h1
  have hf : ff (uu l (kk l)) + MkExp l = 2 * uu l (kk l) := by
    have := ff_le (uu_kk_ge hl)
    unfold MkExp
    omega
  calc 6 * 2 ^ ff (uu l (kk l)) * (wd (MkExp l - a) a (KL l)) ^ 2
      ≤ 6 * 2 ^ ff (uu l (kk l)) * (2 * 2 ^ MkExp l * KL l) := by
        exact Nat.mul_le_mul_left _ hw
    _ = 12 * (2 ^ ff (uu l (kk l)) * 2 ^ MkExp l) * KL l := by ring
    _ = 12 * 2 ^ (2 * uu l (kk l)) * KL l := by rw [← pow_add, hf]
    _ = 252 * (2 ^ uu l (kk l) * 2 ^ bexp l) ^ 2 := by
        rw [show (2 : ℕ) ^ (2 * uu l (kk l)) = (2 ^ uu l (kk l)) ^ 2 by
          rw [← pow_mul, mul_comm]]
        unfold KL
        ring

end Round

end Graded
