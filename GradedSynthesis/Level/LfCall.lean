import GradedSynthesis.Level.Inv
import GradedSynthesis.Level.LeafCall
import GradedSynthesis.Level.ELoad

/-!
# The leaf level of the recursion as a canonical call

A call at height `0` is a selected leaf call (Section 7.1): two XOR lookups of the leaf string
selected by the outer label and the inner label (the leaf address of Eq. (187)), each from one
pending phase state of the lookup matrix of Eq. (187), with the interpreter of the leaf code
between them. Its phase states are consumed with the corrections of Eq. (161), whose correction
words are read from the indicators of the outer label by the table reads of Section 7.5
(Eq. (222)), in the read scratch of the call's read-only region `RoC` (`Level/Ctx.lean`).

* `Lf.RoX`: the workspace of the read-only region (indicators and read scratch), so that
  `RoC Lr Lc Li Kr = (outer label) ⊕ RoX Lr Lc Li Kr`.
* `Lf.tab D`: the table of the lookup on the joined outer label; `Lf.corr D b`: the corrections of
  lookup `b`, loaded by `Ext.corrLoad` into the target word of the read scratch;
  `Lf.corr_valid`: they are valid (`CorrValid`) on the inputs satisfying the read conditions `Lf.rG`
  (`Ext.extCorr_valid`).
* `Lf.place`: the placement of the selected leaf call on the canonical wires of a call
  (`leafW`, then the outer label at `RoC.labO`).
* `Lf.circ P D`: the placed circuit (irreducible, unfolded by `Lf.circ_eq`, so that elaboration
  never evaluates it for concrete layout parameters); `Lf.noT_circ`: it has no `T` gates.
* `Lf.records_place`: **the records of the placed call**: from the pending phase states
  `pendAll` of the lookup matrices of the outer label to the selected leaf operator `callOp`, on
  every input satisfying the conditions `RoC.Good` of the read-only region with clean resource
  registers and scratch.
* `Plan.leafC`, `Plan.noT_leafC`, `Plan.callRec_leafC`: the circuit of a leaf-level call at the
  layout `l` (interpreter `Micro.decP7`, decoded operator `Round.decU hl 0`) and its records
  `CallRec` with the weights `teleWeights (A 0)`.
* `Plan.levelOK_zero`: **the invariant `LevelOK` at height `0`**, with the scratch `LScW` of the
  leaf call.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Level

namespace Lf

open SelLeaf Colour
open LeafCall (wd)

/-! ### The wires of a leaf-level call -/

/-- The width of a read word of a leaf-level call: one correction word (mask of `2w` bits and the
scalar bit, Eq. (161)) of a phase state of the lookup of width `w = wd ah al K` (Eq. (187)). -/
abbrev kw (ah al K : ℕ) : ℕ := wd ah al K + wd ah al K + 1

/-- **The workspace of the read-only region**: the row, column and combined indicators and the
read scratch (words, target word, auxiliary wire) of `RoC Lr Lc Li Kr`, i.e. all of it but the
outer label. -/
abbrev RoX (Lr Lc Li Kr : ℕ) : Type :=
  (Bits (Fin Lr) ⊕ (Bits (Fin Lc) ⊕ (Bits (Fin Lr) × Bits (Fin Li)))) ⊕
    ((Bits (Fin Lc) × Fin Kr) ⊕ (Fin Kr ⊕ Unit))

/-- The wires of the selected leaf call of a leaf-level call: its label is the outer label of
`Lr + Lc + Li` bits, its correction workspace the workspace `RoX` of the read-only region. -/
abbrev LfW (bexp m K Lr Lc Li ah al : ℕ) : Type :=
  SW bexp m K (Lr + Lc + Li) ah al (RoX Lr Lc Li (kw ah al K))

/-- The canonical wires of a leaf-level call: `nb = 2` phase states of the lookup width, the leaf
data as persistent wires, the scratch `LScW` of the leaf call. -/
abbrev LfCW (bexp m K Lr Lc Li ah al : ℕ) : Type :=
  CallW (RoC Lr Lc Li (kw ah al K)) (ah + al) (Micro.QL bexp m) 2 (wd ah al K)
    (LScW bexp m K ah al)

variable {bexp m K Lr Lc Li ah al : ℕ}

/-- The row bits of the outer label. -/
def yrW (i : Fin Lr) : LfW bexp m K Lr Lc Li ah al := labW (Fin.castAdd Li (Fin.castAdd Lc i))
/-- The column bits of the outer label. -/
def ycW (i : Fin Lc) : LfW bexp m K Lr Lc Li ah al := labW (Fin.castAdd Li (Fin.natAdd Lr i))
/-- The internal bits of the outer label. -/
def yiW (i : Fin Li) : LfW bexp m K Lr Lc Li ah al := labW (Fin.natAdd (Lr + Lc) i)
/-- The row indicators `[row = a]`. -/
def iRW (a : Bits (Fin Lr)) : LfW bexp m K Lr Lc Li ah al := cW (.inl (.inl a))
/-- The column indicators `[column = c]`. -/
def iCW (c : Bits (Fin Lc)) : LfW bexp m K Lr Lc Li ah al := cW (.inl (.inr (.inl c)))
/-- The combined indicators `[row = a][internal = b]` of Eq. (221). -/
def iGW (ab : Bits (Fin Lr) × Bits (Fin Li)) : LfW bexp m K Lr Lc Li ah al :=
  cW (.inl (.inr (.inr ab)))
/-- The words of the read scratch, one per column value. -/
def wdW (q : Bits (Fin Lc) × Fin (kw ah al K)) : LfW bexp m K Lr Lc Li ah al :=
  cW (.inr (.inl q))
/-- The target word of the reads. -/
def twW (k : Fin (kw ah al K)) : LfW bexp m K Lr Lc Li ah al := cW (.inr (.inr (.inl k)))
/-- The auxiliary wire of the reads. -/
def axW : LfW bexp m K Lr Lc Li ah al := cW (.inr (.inr (.inr ())))
/-- The mask part of the target word. -/
def cR (k : Fin (wd ah al K + wd ah al K)) : LfW bexp m K Lr Lc Li ah al := twW (Fin.castAdd 1 k)
/-- The scalar wire of the target word. -/
def c0R : LfW bexp m K Lr Lc Li ah al := twW (Fin.natAdd (wd ah al K + wd ah al K) 0)

/-- The mask part followed by the scalar wire is the target word. -/
lemma append_cR :
    (Fin.append (cR : Fin (wd ah al K + wd ah al K) → LfW bexp m K Lr Lc Li ah al)
      fun _ : Fin 1 => (c0R : LfW bexp m K Lr Lc Li ah al)) = twW := by
  funext k
  refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right, Fin.fin_one_eq_zero k']; rfl

/-- **The read wires are disjoint as the reads require** (`Ext.ReadOK`). -/
lemma readOK : Ext.ReadOK (iGW : _ → LfW bexp m K Lr Lc Li ah al) iCW wdW axW
    (Fin.append cR fun _ : Fin 1 => c0R) := by
  rw [append_cR]
  refine ⟨fun a b h => ?_, fun a b h => ?_, fun p q => ?_, fun p => ?_, fun q => ?_,
    fun l q => ?_, fun l k => ?_, fun q k => ?_, fun p k => ?_, fun k => ?_⟩ <;>
    simp_all [iGW, iCW, wdW, twW, axW, cW]

/-- The ports of both lookups avoid the target word. -/
lemma port_ne (b : Bool) (k : Fin (wd ah al K + wd ah al K)) (k' : Fin (kw ah al K)) :
    (W (bexp := bexp) (m := m) (C := RoX Lr Lc Li (kw ah al K)) (L := Lr + Lc + Li) b).port k ≠
      Fin.append cR (fun _ : Fin 1 => c0R) k' := by
  rw [append_cR]
  rcases (W (bexp := bexp) (m := m) (C := RoX Lr Lc Li (kw ah al K)) (L := Lr + Lc + Li)
    (K := K) (ah := ah) (al := al) b).port_cases k with ⟨t, ht⟩ | ⟨t, ht⟩ <;> rw [ht] <;>
    cases b <;> simp [W, eLk, XorLk.Wires.pa, XorLk.Wires.pb, twW, cW]

/-! ### The table and the corrections -/

/-- A selection of leaf strings of `K` bits by the outer label `(row, column, internal)` and the
inner label (the leaf address of `ah + al` bits, Eq. (187)). -/
abbrev DescL (Lr Lc Li ah al K : ℕ) : Type :=
  Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Bits (Fin (ah + al)) → Bits (Fin K)

/-- **The table of the lookups** on the joined outer label `x`: the leaf string of the parts of `x`
at the address `(a, b)`. -/
def tab (D : DescL Lr Lc Li ah al K) (x : Bits (Fin (Lr + Lc + Li))) (a : Bits (Fin ah))
    (b : Bits (Fin al)) : Bits (Fin K) :=
  D (RoC.rowP x) (RoC.colP x) (RoC.intP x) (Fin.append a b)

/-- The matrix of a phase state of the lookups for the outer label `(r, c, i)`: the block form of
the padded matrix of Eq. (187). -/
noncomputable def lkQr (D : DescL Lr Lc Li ah al K) (r : Bits (Fin Lr)) (c : Bits (Fin Lc))
    (i : Bits (Fin Li)) :
    Matrix (Fin (wd ah al K + wd ah al K)) (Fin (wd ah al K + wd ah al K)) (ZMod 2) :=
  XorLk.Wires.lkQ (L := 0) (fun _ a b => D r c i (Fin.append a b)) fun j => j.elim0

/-- **The corrections of lookup `b`** (Eq. (161)): the word-register correction whose loader reads
the correction word of the outer label under the indicators (Eq. (222)) into the target word. -/
noncomputable def corr (D : DescL Lr Lc Li ah al K) (b : Bool) :
    Bits (Fin (wd ah al K + wd ah al K)) → List (Gate (LfW bexp m K Lr Lc Li ah al)) :=
  Circ.wordCorr (Ext.corrLoad (lkQr D) iGW iCW wdW axW cR c0R) cR c0R (W b).port

/-- **The read conditions**: correct indicators of the outer label, clean words and auxiliary wire
(`Ext.ReadGood`), and a clean target word. -/
def rG (z : Bits (LfW bexp m K Lr Lc Li ah al)) : Prop :=
  Ext.ReadGood yrW ycW yiW iRW iCW iGW wdW axW z ∧ (∀ k, z (cR k) = false) ∧ z c0R = false

/-- **The corrections are valid** on the inputs satisfying the read conditions. -/
theorem corr_valid (D : DescL Lr Lc Li ah al K) (b : Bool) :
    CorrValid (corr (bexp := bexp) (m := m) D b) (W b).lab (W b).port
      (XorLk.Wires.lkQ (tab D)) rG :=
  Ext.extCorr_valid (yr := yrW) (yc := ycW) (yi := yiW) (R := iRW) (lkQr D) (fun _ => rfl)
    readOK (port_ne b)

/-- The read conditions read only the outer label and the workspace. -/
lemma readsLC_rG : ReadsLC (rG : Bits (LfW bexp m K Lr Lc Li ah al) → Prop) := by
  intro z z' hl hc
  have e1 : ∀ v, Ext.CtxW yrW ycW yiW iRW iCW iGW wdW axW v → z v = z' v := by
    rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨a, rfl⟩ | ⟨c, rfl⟩ | ⟨p, rfl⟩ | ⟨q, rfl⟩ | rfl)
    · exact hl _
    · exact hl _
    · exact hl _
    · exact hc _
    · exact hc _
    · exact hc _
    · exact hc _
    · exact hc _
  have e2 : ∀ k, z (cR k) = z' (cR k) := fun k => hc _
  have e3 : z c0R = z' c0R := hc _
  unfold rG
  rw [Ext.readGood_congr e1]
  simp only [e2, e3]

/-- The corrections have no `T` or `T†` gates. -/
lemma noT_corr (D : DescL Lr Lc Li ah al K) (b : Bool) (s : Bits (Fin (wd ah al K + wd ah al K))) :
    ∀ g ∈ corr (bexp := bexp) (m := m) D b s, g.NoT := by
  intro g hg
  simp only [corr, Circ.wordCorr, Ext.corrLoad, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact (Ext.extRead_classical _ _ _ _ _ _ g hg).noT
  · simp only [Circ.wordApply, List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with ⟨k, -, rfl⟩ | rfl <;> trivial
  · exact (Ext.extRead_classical _ _ _ _ _ _ g hg).noT

/-! ### The placement on the canonical wires -/

/-- The read-only region of the selected leaf call in the canonical read-only region: the outer
label at `RoC.labO`, the workspace as itself. -/
def roIn {Kr : ℕ} : Fin (Lr + Lc + Li) ⊕ RoX Lr Lc Li Kr → RoC Lr Lc Li Kr :=
  Sum.elim RoC.labO Sum.inr

lemma roIn_injective {Kr : ℕ} :
    Function.Injective (roIn : Fin (Lr + Lc + Li) ⊕ RoX Lr Lc Li Kr → RoC Lr Lc Li Kr) :=
  RoC.labO_injective.sumElim Sum.inr_injective fun a b h => by simp [RoC.labO] at h

/-- **The placement of the selected leaf call** on the canonical wires of a leaf-level call:
`leafW`, then the outer label at `RoC.labO`. -/
def place : LfW bexp m K Lr Lc Li ah al → LfCW bexp m K Lr Lc Li ah al :=
  Sum.map (Sum.map roIn id) id ∘ leafW

lemma place_injective :
    Function.Injective (place : LfW bexp m K Lr Lc Li ah al → LfCW bexp m K Lr Lc Li ah al) :=
  ((roIn_injective.sumMap Function.injective_id).sumMap Function.injective_id).comp
    leafW_injective

/-- **The selected operator of a leaf-level call**: the leaf operator `V` of the leaf string
selected by the outer label `(row, column, internal)` and the inner label. -/
noncomputable def selU (V : Bits (Fin K) → Op (Micro.QL bexp m)) (D : DescL Lr Lc Li ah al K)
    (y : Bits (RoC Lr Lc Li (kw ah al K) ⊕ Fin (ah + al))) : Op (Micro.QL bexp m) :=
  V (D (y ∘ Sum.inl ∘ RoC.yr) (y ∘ Sum.inl ∘ RoC.yc) (y ∘ Sum.inl ∘ RoC.yi) (y ∘ Sum.inr))

/-- **The two placed pending states are the pending input of the canonical call.** -/
lemma liftOp_pend_place (D : DescL Lr Lc Li ah al K) :
    liftOp place (pend (tab D) false : Op (LfW bexp m K Lr Lc Li ah al)) *
        liftOp place (pend (tab D) true : Op (LfW bexp m K Lr Lc Li ah al)) =
      pendAll (CallW.ro ∘ RoC.labO) CallW.res (fun _ => XorLk.Wires.lkF (tab D)) := by
  rw [liftOp_pend place_injective, liftOp_pend place_injective]
  simp only [pendAll, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Matrix.mul_one]
  rfl

/-- The parts of the outer label read through `RoC.labO`. -/
lemma rowP_comp_labO {Kr : ℕ} (z : Bits (RoC Lr Lc Li Kr)) :
    RoC.rowP (z ∘ RoC.labO) = z ∘ RoC.yr := by rw [RoC.comp_labO, RoC.rowP_joinL]
lemma colP_comp_labO {Kr : ℕ} (z : Bits (RoC Lr Lc Li Kr)) :
    RoC.colP (z ∘ RoC.labO) = z ∘ RoC.yc := by rw [RoC.comp_labO, RoC.colP_joinL]
lemma intP_comp_labO {Kr : ℕ} (z : Bits (RoC Lr Lc Li Kr)) :
    RoC.intP (z ∘ RoC.labO) = z ∘ RoC.yi := by rw [RoC.comp_labO, RoC.intP_joinL]

/-- **The placed selected leaf operator is the selected operator of the canonical call.** -/
lemma liftOp_selOp_place (D : DescL Lr Lc Li ah al K) (V : Bits (Fin K) → Op (Micro.QL bexp m)) :
    liftOp place (selOp (Lr + Lc + Li) ah al (RoX Lr Lc Li (kw ah al K)) (tab D) V :
        Op (LfW bexp m K Lr Lc Li ah al)) =
      callOp (selU V D) := by
  have e : (selOp (Lr + Lc + Li) ah al (RoX Lr Lc Li (kw ah al K)) (tab D) V :
      Op (LfW bexp m K Lr Lc Li ah al)) =
      blk qW (fun z => modeOp (V (tab D (z ∘ (W false).lab) (z ∘ (W false).hi)
        (z ∘ (W false).lo))) (z ∘ modeW)) := rfl
  rw [e, liftOp_blk place_injective]
  unfold callOp
  congr 1
  funext z
  congr 1
  show V (D (RoC.rowP ((z ∘ CallW.ro) ∘ RoC.labO)) (RoC.colP ((z ∘ CallW.ro) ∘ RoC.labO))
      (RoC.intP ((z ∘ CallW.ro) ∘ RoC.labO))
      (Fin.append (fun a => (z ∘ CallW.li) (Fin.castAdd al a))
        (fun b => (z ∘ CallW.li) (Fin.natAdd ah b)))) =
    V (D ((z ∘ CallW.ro) ∘ RoC.yr) ((z ∘ CallW.ro) ∘ RoC.yc) ((z ∘ CallW.ro) ∘ RoC.yi)
      (z ∘ CallW.li))
  rw [rowP_comp_labO, colP_comp_labO, intP_comp_labO, Fin.append_castAdd_natAdd]

/-- **The conditions of the canonical call give those of the placed selected leaf call**: clean
program register, temporaries, ports, low indicators and resources, and the read conditions. -/
lemma good_place {z : Bits (LfCW bexp m K Lr Lc Li ah al)}
    (h : RoC.Good (z ∘ CallW.ro) ∧ (∀ b i, z (CallW.res b i) = false) ∧
      ∀ s, z (CallW.sc s) = false) :
    SelLeaf.Good (z ∘ place) ∧ rG (z ∘ place) := by
  obtain ⟨⟨hR, hC, hG, hw, ht, ha⟩, hres, hsc⟩ := h
  have er : (z ∘ place) ∘ yrW = (z ∘ CallW.ro) ∘ RoC.yr := rowP_comp_labO (z ∘ CallW.ro)
  have ec : (z ∘ place) ∘ ycW = (z ∘ CallW.ro) ∘ RoC.yc := colP_comp_labO (z ∘ CallW.ro)
  have ei : (z ∘ place) ∘ yiW = (z ∘ CallW.ro) ∘ RoC.yi := intP_comp_labO (z ∘ CallW.ro)
  refine ⟨⟨fun k' => hsc _, fun τ => hsc _, ⟨fun t => hsc _, fun t => hsc _, fun β => hsc _⟩,
    funext fun k' => hres 0 k', funext fun k' => hres 1 k'⟩,
    ⟨fun a => ?_, fun c => ?_, fun a b => ?_, fun q => hw _, ha⟩, fun k => ht _, ht _⟩
  · rw [er]; exact hR a
  · rw [ec]; exact hC c
  · rw [ei]
    have h1 : z (CallW.ro (RoC.iR a)) = decide ((z ∘ CallW.ro) ∘ RoC.yr = a) := hR a
    show z (CallW.ro (RoC.iG (a, b))) =
      (z (CallW.ro (RoC.iR a)) && decide ((z ∘ CallW.ro) ∘ RoC.yi = b))
    rw [h1]
    exact hG a b

/-! ### The records of the placed call -/

section Records

variable {P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)}
  {Lk : Bits (Fin K) → Bits (Fin m) → Micro.LSt}

/-- The circuit of a leaf-level call: the selected leaf call with the corrections `corr`, placed
on the canonical wires. It is irreducible and used through `circ_eq`: the elaborator puts the
types of applications into weak head normal form, which would otherwise evaluate the circuit for
concrete layout parameters. -/
@[irreducible] noncomputable def circ (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp))
    (D : DescL Lr Lc Li ah al K) : Circ (LfCW bexp m K Lr Lc Li ah al) :=
  (call P (corr D false) (corr D true)).map place

lemma circ_eq (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp))
    (D : DescL Lr Lc Li ah al K) :
    circ (Lr := Lr) (Lc := Lc) (Li := Li) P D = (call P (corr D false) (corr D true)).map place := by
  unfold circ
  rfl

/-- **The records of a leaf-level call.** On every input whose rows satisfy the conditions of the
read-only region with clean resource registers and scratch, each of the `2^{4w}` records of the
placed selected leaf call has weight `2^{-2w}` and takes the two pending phase states of the
lookup matrices of the outer label to the selected leaf operator in the mode of the mode wires. -/
theorem records_place (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (D : DescL Lr Lc Li ah al K) {Kc : Type} [Fintype Kc] [DecidableEq Kc]
    (E : Matrix (Bits (LfCW bexp m K Lr Lc Li ah al)) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → RoC.Good (z ∘ CallW.ro) ∧ (∀ b i, z (CallW.res b i) = false) ∧
      ∀ s, z (CallW.sc s) = false) :
    RecordsAre (circ P D)
      (pendAll (CallW.ro ∘ RoC.labO) CallW.res (fun _ => XorLk.Wires.lkF (tab D)) * E)
      (callOp (selU (fun p => Micro.csemG Lk p) D) * E) 1
      (teleWeights (wd ah al K + wd ah al K)) := by
  have h := records_sel_map hP (tab D) (corr_valid D false) (corr_valid D true) readsLC_rG
    place_injective (E := E) fun z k hz => good_place (hE z k hz)
  rw [← Matrix.mul_assoc, liftOp_pend_place, liftOp_selOp_place] at h
  rw [circ_eq]
  exact h

/-- The circuit of a leaf-level call has no `T` or `T†` gates. -/
lemma noT_circ (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp))
    (D : DescL Lr Lc Li ah al K) : (circ (Lr := Lr) (Lc := Lc) (Li := Li) P D).NoT := by
  rw [circ_eq]
  exact (((W false).noT_circ _ (noT_corr D false)).seq
    (((Micro.elem_leafCirc P).map gI_injective).noT.seq
      ((W true).noT_circ _ (noT_corr D true)))).map place

end Records

end Lf

namespace Plan

open Prog Round Depth

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l)

/-- The scratch of a leaf-level call: the scratch `LScW` of the selected leaf call (program
register, interpreter temporaries, the two ports and the low indicators). -/
abbrev LfSc : Type := LScW (bexp l) (gridExp l) (KL l) P.ah P.al

/-- **The circuit of a leaf-level call** for the selection `desc`: the selected leaf call of
Section 7.1 with the interpreter of the leaf code (`Micro.decP7`) and the corrections `Lf.corr`
read under the outer label (Eq. (222)), placed on the canonical wires. -/
noncomputable def leafC {Lr Lc Li : ℕ} (desc : P.DescF (F := F) 0 Lr Lc Li) :
    Circ (P.CW 0 Lr Lc Li P.LfSc) :=
  Lf.circ (bexp := bexp l) (m := gridExp l) (K := KL l) (Lr := Lr) (Lc := Lc) (Li := Li)
    (ah := P.ah) (al := P.al) (Micro.decP7 (bexp l) (gridExp l) (KL l)) desc

/-- The circuit of a leaf-level call has no `T` or `T†` gates. -/
theorem noT_leafC {Lr Lc Li : ℕ} (desc : P.DescF (F := F) 0 Lr Lc Li) : (P.leafC desc).NoT :=
  Lf.noT_circ _ desc

/-- **The records of a leaf-level call** (`CallRec` at height `0`): on every input whose rows
satisfy the conditions of the read-only region with clean resource registers and scratch, the
circuit takes the pending phase states of the lookup matrices `callF desc` (Eq. (187)) to the
selected operator `callUd desc`, the decoded leaf operator `Round.decU hl 0` of the selected leaf
string, in the mode of the mode wires, with the weights `teleWeights (A 0)`. -/
theorem callRec_leafC {Lr Lc Li : ℕ} (desc : P.DescF (F := F) 0 Lr Lc Li) :
    P.CallRec hl desc (P.leafC desc) (teleWeights (P.A 0)) := by
  intro Kc _ _ E hE
  exact Lf.records_place (Micro.decPB_eval 7 _ _ _) desc E hE

/-- **The invariant of the recursion at height `0`**: for all sizes of the outer label, with the
scratch of the selected leaf call, every selection of leaf strings has a circuit without `T` gates
with the records of a call and the weights `teleWeights (A 0)`. -/
theorem levelOK_zero : P.LevelOK (F := F) hl 0 :=
  fun _ _ _ => ⟨P.LfSc, inferInstance, inferInstance, fun desc =>
    ⟨P.leafC desc, P.noT_leafC desc, P.callRec_leafC hl desc⟩⟩

end Plan

end Level

end Graded
