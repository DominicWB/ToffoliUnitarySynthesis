import GradedSynthesis.Level.ILay

/-!
# The supply stage of an invocation

The first stage of an invocation at height `h + 1` consumes its packed phase state (the dense
bank matrix `Ψ (h + 1)` of its local family) by the compact packed supply (Sections 6.3, 6.4) and
reverses the order of the time slots when the direction is the adjoint (Section 7.2).

* `chLab`: the outer label of the child calls (row, column, the invocation's internal label, its
  inner label and its direction) on the invocation's wires; `kDir` the position of the direction.
* `supG`: the triple matrices of the supply, `gslI` the same read from the child label.
* `ulay`: the supply's layout (`supPl`); `corrI`: the correction of the consumed phase state,
  read from the tables of the outer label through the indicators of the read-only region.
* `corrI_valid`: the correction is valid on rows satisfying the conditions of the read-only
  region.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

open Prog Round Depth Supply Bank

section Child

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type)

/-- The internal label bits of the child calls on the invocation's wires: the invocation's
internal label, its inner label, its direction. -/
def yiCh : Fin (Lch P h Li) → IW P h Lr Lc Li Scc :=
  Fin.addCases (Fin.addCases (fun a => CallW.ro (RoC.yi a)) fun b => CallW.li b)
    fun _ => waW P h Lr Lc Li Scc

/-- **The outer label of the child calls** on the invocation's wires. -/
def chLab : Fin (Lr + Lc + Lch P h Li) → IW P h Lr Lc Li Scc :=
  Fin.append (Fin.append (fun k => CallW.ro (RoC.yr k)) fun k => CallW.ro (RoC.yc k))
    (yiCh P h Lr Lc Li Scc)

/-- The position of the direction in the child label. -/
def kDir : Fin (Lr + Lc + Lch P h Li) := Fin.natAdd (Lr + Lc) (Fin.last _)

lemma chLab_kDir : chLab P h Lr Lc Li Scc (kDir P h Lr Lc Li) = waW P h Lr Lc Li Scc := by
  unfold chLab kDir yiCh
  rw [Fin.append_right]
  have : (Fin.last (Li + P.Lin (h + 1)) : Fin (Lch P h Li)) = Fin.natAdd (Li + P.Lin (h + 1)) 0 :=
    Fin.ext (by simp)
  rw [this, Fin.addCases_right]

end Child

section Parts

variable {Lr Lc Li Ln : ℕ}

/-- The invocation's internal label in a child label. -/
def chInt (y : Bits (Fin (Li + Ln + 1))) : Bits (Fin Li) := fun a => y (Fin.castAdd 1 (Fin.castAdd Ln a))
/-- The invocation's inner label in a child label. -/
def chInn (y : Bits (Fin (Li + Ln + 1))) : Bits (Fin Ln) := fun b => y (Fin.castAdd 1 (Fin.natAdd Li b))
/-- The direction in a child label. -/
def chDir (y : Bits (Fin (Li + Ln + 1))) : Bool := y (Fin.last _)

end Parts

end Level

end Graded

namespace Graded

namespace Level

open Prog Round Depth Supply Bank

section Sup

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc]

/-- **The triple matrices of the supply**: triple `c` of the alternative `(a, s)` at the outer label
`x` is the matrix of time slot `slotOf c`, bundle `bunOf c`, of the program selected by `x`
and the inner label `(a, s)`. -/
noncomputable def supG (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (x : Bits (Fin (Lr + Lc + Li)))
    (a : Fin (P.sp h).M) (s : Fin (P.sp h).q × Fin (P.sp h).q) (c : Fin (Hn l h)) :
    Matrix (Fin (P.wid h)) (Fin (P.wid h)) (ZMod 2) :=
  P.Ψ hl h (P.childFam hl h (desc (RoC.rowP x) (RoC.colP x) (RoC.intP x)
    (Fin.append ((P.sp h).encG.symm a) ((P.sp h).enc.symm s))) (colF l h (slotOf l h c)))
    (bunOf l h c)

/-- The consumed matrix of an invocation is the dense bank matrix of the triple matrices. -/
lemma callF_succ (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (b : Fin (nbOf (h + 1)))
    (x : Bits (Fin (Lr + Lc + Li))) :
    P.callF hl desc b x = (P.sp h).bankMat (P.wid_pos h) (supG P hl h Lr Lc Li desc x) := rfl

/-- **The triple matrices read from the child label** (the direction is not read). -/
noncomputable def gslI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (c : Fin (Hn l h))
    (y : Bits (Fin (Lr + Lc + Lch P h Li))) : Matrix (Fin (P.wid h)) (Fin (P.wid h)) (ZMod 2) :=
  P.Ψ hl h (P.childFam hl h (desc (RoC.rowP y) (RoC.colP y) (chInt (RoC.intP y))
    (chInn (RoC.intP y))) (colF l h (slotOf l h c))) (bunOf l h c)

/-- The supply's layout. -/
def ulay : USup.ULay (IW P h Lr Lc Li Scc) (Lr + Lc + Li) (P.sp h).M (P.sp h).q (Hn l h) (P.wid h)
    (P.sp h).Rb (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb) (P.gI h) (P.kI h) :=
  USup.ULay.ofEmb (supPl P h Lr Lc Li Scc) (supPl_injective P h Lr Lc Li Scc)

lemma ulay_labX (i : Fin (Lr + Lc + Li)) :
    (ulay P h Lr Lc Li Scc).W.labX i = CallW.ro (RoC.labO i) := by
  show supPl P h Lr Lc Li Scc (.inl (.inl (Fin.castAdd (P.sp h).M i))) = _
  exact supPl_lab P h Lr Lc Li Scc i

lemma ulay_r (i : Fin (P.wid (h + 1) + P.wid (h + 1))) :
    (ulay P h Lr Lc Li Scc).r i = rW P h Lr Lc Li Scc i := rfl

lemma comp_ulay_labX (z : Bits (IW P h Lr Lc Li Scc)) :
    z ∘ (ulay P h Lr Lc Li Scc).W.labX =
      RoC.joinL (z ∘ CallW.ro ∘ RoC.yr) (z ∘ CallW.ro ∘ RoC.yc) (z ∘ CallW.ro ∘ RoC.yi) := by
  have e : z ∘ (ulay P h Lr Lc Li Scc).W.labX = (z ∘ CallW.ro) ∘ RoC.labO := by
    funext i; simp only [Function.comp_apply]; rw [ulay_labX]
  rw [e, RoC.comp_labO]
  rfl

lemma append_gB_eB (z : Bits (IW P h Lr Lc Li Scc)) :
    Fin.append (z ∘ (ulay P h Lr Lc Li Scc).gB) (z ∘ (ulay P h Lr Lc Li Scc).eB) =
      z ∘ CallW.li := by
  funext i
  induction i using Fin.addCases with
  | left j => simp [Fin.append_left, ulay, supPl]
  | right j => simp [Fin.append_right, ulay, supPl]

lemma comp_chLab (z : Bits (IW P h Lr Lc Li Scc)) :
    RoC.rowP (z ∘ chLab P h Lr Lc Li Scc) = z ∘ CallW.ro ∘ RoC.yr ∧
      RoC.colP (z ∘ chLab P h Lr Lc Li Scc) = z ∘ CallW.ro ∘ RoC.yc ∧
      chInt (RoC.intP (z ∘ chLab P h Lr Lc Li Scc)) = z ∘ CallW.ro ∘ RoC.yi ∧
      chInn (RoC.intP (z ∘ chLab P h Lr Lc Li Scc)) = z ∘ CallW.li := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext k <;>
    simp [RoC.rowP, RoC.colP, RoC.intP, chInt, chInn, chLab, yiCh, Fin.append_left,
      Fin.append_right]

/-- **The triple matrices of the supply agree with those read from the child label.** -/
lemma supG_eq_gslI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (z : Bits (IW P h Lr Lc Li Scc))
    (c : Fin (Hn l h)) :
    supG P hl h Lr Lc Li desc (z ∘ (ulay P h Lr Lc Li Scc).W.labX)
        ((P.sp h).encG (z ∘ (ulay P h Lr Lc Li Scc).gB))
        ((P.sp h).enc (z ∘ (ulay P h Lr Lc Li Scc).eB)) c =
      gslI P hl h Lr Lc Li desc c (z ∘ chLab P h Lr Lc Li Scc) := by
  obtain ⟨e1, e2, e3, e4⟩ := comp_chLab P h Lr Lc Li Scc z
  unfold supG gslI
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, append_gB_eB, comp_ulay_labX,
    RoC.rowP_joinL, RoC.colP_joinL, RoC.intP_joinL, e1, e2, e3, e4]

end Sup

end Level

end Graded

namespace Graded

namespace Level

open Prog Round Depth Supply Bank

section Corr

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc]

/-- The data register of the packed consumption: the bank's two registers. -/
def oI : Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h) → IW P h Lr Lc Li Scc :=
  BatchW.bankReg (ulay P h Lr Lc Li Scc).bk

/-- The matrix of the consumed phase state of the row, column and internal label. -/
noncomputable def QI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (r : Bits (Fin Lr))
    (c : Bits (Fin Lc)) (i : Bits (Fin Li)) :
    Matrix (Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h))
      (Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)) (ZMod 2) :=
  packedQ (P.wid_pos h) (supG P hl h Lr Lc Li desc) (P.sp h).m' (RoC.joinL r c i)

/-- The correction word register: the target word of the read scratch. -/
def tgC (k : Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)) : IW P h Lr Lc Li Scc :=
  CallW.ro (RoC.tw (Fin.castAdd 1 k))

/-- The scalar wire of the correction: the last wire of the target word. -/
def tgC₀ : IW P h Lr Lc Li Scc := CallW.ro (RoC.tw (Fin.last _))

/-- The read scratch words, the auxiliary wire and the indicators of the read-only region. -/
def wdI (ck : Bits (Fin Lc) × Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h + 1)) :
    IW P h Lr Lc Li Scc := CallW.ro (RoC.wd ck)

/-- **The correction of the consumed phase state** (Eq. (161)): the correction word of the outcome
read from the table of the outer label through the indicators of the read-only region. -/
noncomputable def corrI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) :
    Bits (Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)) → List (Gate (IW P h Lr Lc Li Scc)) :=
  Circ.wordCorr (Ext.corrLoad (QI P hl h Lr Lc Li desc) (fun p => CallW.ro (RoC.iG p))
      (fun c => CallW.ro (RoC.iC c)) (wdI P h Lr Lc Li Scc) (CallW.ro RoC.ax)
      (tgC P h Lr Lc Li Scc) (tgC₀ P h Lr Lc Li Scc))
    (tgC P h Lr Lc Li Scc) (tgC₀ P h Lr Lc Li Scc) (oI P h Lr Lc Li Scc)

/-- The condition of the correction: the read conditions of the read-only region and a clean
target word. -/
def PrI (z : Bits (IW P h Lr Lc Li Scc)) : Prop :=
  Ext.ReadGood (fun k => CallW.ro (RoC.yr k)) (fun k => CallW.ro (RoC.yc k))
      (fun k => CallW.ro (RoC.yi k)) (fun a => CallW.ro (RoC.iR a)) (fun c => CallW.ro (RoC.iC c))
      (fun p => CallW.ro (RoC.iG p)) (wdI P h Lr Lc Li Scc) (CallW.ro RoC.ax) z ∧
    (∀ k, z (tgC P h Lr Lc Li Scc k) = false) ∧ z (tgC₀ P h Lr Lc Li Scc) = false

lemma tgC_injective : Function.Injective (tgC P h Lr Lc Li Scc) := by
  intro a b hab
  simp only [tgC, CallW.ro, RoC.tw, Sum.inl.injEq, Sum.inr.injEq] at hab
  exact Fin.castAdd_injective _ _ hab

lemma tgC_ne (k : Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)) :
    tgC P h Lr Lc Li Scc k ≠ tgC₀ P h Lr Lc Li Scc := by
  intro hk
  simp only [tgC, tgC₀, CallW.ro, RoC.tw, Sum.inl.injEq, Sum.inr.injEq] at hk
  have := congrArg Fin.val hk
  simp at this
  omega

lemma readOK_I : Ext.ReadOK (fun p => CallW.ro (RoC.iG p) : _ → IW P h Lr Lc Li Scc)
    (fun c => CallW.ro (RoC.iC c)) (wdI P h Lr Lc Li Scc) (CallW.ro RoC.ax)
    (Fin.append (tgC P h Lr Lc Li Scc) fun _ : Fin 1 => tgC₀ P h Lr Lc Li Scc) := by
  have hT : ∀ k, ∃ k', (Fin.append (tgC P h Lr Lc Li Scc) fun _ : Fin 1 => tgC₀ P h Lr Lc Li Scc) k =
      CallW.ro (RoC.tw k') := by
    intro k
    induction k using Fin.addCases with
    | left k => exact ⟨_, by rw [Fin.append_left]; rfl⟩
    | right k => exact ⟨_, by rw [Fin.append_right]; rfl⟩
  refine ⟨?_, Ext.append_injective (tgC_injective P h Lr Lc Li Scc) (tgC_ne P h Lr Lc Li Scc),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [wdI, CallW.ro, RoC.wd, Sum.inl.injEq, Sum.inr.injEq] at hab
    exact hab
  all_goals first
    | (intro p k; obtain ⟨k', hk'⟩ := hT k; rw [hk']; simp [CallW.ro, RoC.iC, RoC.iG, RoC.tw]; done)
    | (intro q k; obtain ⟨k', hk'⟩ := hT k; rw [hk']; simp [wdI, CallW.ro, RoC.wd, RoC.tw]; done)
    | (intro k; obtain ⟨k', hk'⟩ := hT k; rw [hk']; simp [CallW.ro, RoC.ax, RoC.tw]; done)
    | (intro p q; simp [wdI, CallW.ro, RoC.wd, RoC.iG, RoC.iC]; done)
    | (intro p; simp [wdI, CallW.ro, RoC.wd, RoC.iG, RoC.ax]; done)

/-- The data register of the packed consumption lies in the scratch. -/
lemma oI_sc (k : Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)) :
    ∃ v, oI P h Lr Lc Li Scc k = CallW.sc v := by
  unfold oI BatchW.bankReg
  induction k using Fin.addCases with
  | left k => exact ⟨_, by rw [Fin.append_left]; rfl⟩
  | right k => exact ⟨_, by rw [Fin.append_right]; rfl⟩

/-- **The correction of the consumed phase state is valid** on the rows satisfying `PrI`. -/
theorem corrI_valid (desc : P.DescF (F := F) (h + 1) Lr Lc Li) :
    CorrValid (corrI P hl h Lr Lc Li Scc desc) (ulay P h Lr Lc Li Scc).W.labX
      (oI P h Lr Lc Li Scc) (packedQ (P.wid_pos h) (supG P hl h Lr Lc Li desc) (P.sp h).m')
      (PrI P h Lr Lc Li Scc) := by
  refine Ext.extCorr_valid (QI P hl h Lr Lc Li desc) (fun z => ?_) (readOK_I P h Lr Lc Li Scc)
    fun k k' => ?_
  · rw [comp_ulay_labX]; rfl
  · obtain ⟨v, hv⟩ := oI_sc P h Lr Lc Li Scc k
    rw [hv]
    induction k' using Fin.addCases with
    | left k' => rw [Fin.append_left]; simp [tgC, CallW.sc, CallW.ro]
    | right k' => rw [Fin.append_right]; simp [tgC₀, CallW.sc, CallW.ro]

end Corr

end Level

end Graded

namespace Graded

namespace Level

open Prog Round Depth Supply Bank

section Stage

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc]

/-- The triples of a node at height `h + 1`: one bundle of `nbOf h` triples per time slot. -/
lemma hHn : Hn l h = nbOf h * 2 ^ hcL l h := rfl

/-- **The chronological order of the slots**: time slot by time slot, call by call, bundle by
bundle. -/
def lI : List (Fin (Hn l h) × Fin 3) :=
  (List.finRange (2 ^ hcL l h)).flatMap fun i => (List.finRange 3).flatMap fun d =>
    (List.finRange (nbOf h)).map fun b => (RRev.trG (hHn h) i b, d)

lemma lI_nodup : (lI (l := l) h).Nodup := by
  unfold lI
  refine List.nodup_flatMap.2 ⟨fun i _ => List.nodup_flatMap.2 ⟨fun d _ =>
    (List.nodup_finRange _).map fun b b' hb => (RRev.trG_inj (hHn h) (Prod.ext_iff.1 hb).1).2, ?_⟩, ?_⟩
  · exact (List.nodup_finRange 3).pairwise_of_forall_ne fun d _ d' _ hdd' => by
      simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_finRange, true_and]
      rintro _ ⟨b, rfl⟩ ⟨b', hb'⟩
      exact hdd' (Prod.ext_iff.1 hb').2.symm
  · exact (List.nodup_finRange _).pairwise_of_forall_ne fun i _ i' _ hii' => by
      simp only [Function.onFun, List.disjoint_left, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and]
      rintro _ ⟨d, b, rfl⟩ ⟨d', b', hb'⟩
      exact hii' (RRev.trG_inj (hHn h) (Prod.ext_iff.1 hb').1).1.symm

lemma lI_perm : (lI (l := l) h).Perm (Wires.allSlots (Hn l h)) := by
  refine (List.perm_ext_iff_of_nodup (lI_nodup h) (Wires.allSlots_nodup _)).2 fun cd => ?_
  have h2 : cd ∈ Wires.allSlots (Hn l h) := by
    unfold Wires.allSlots
    exact List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩
  have h1 : cd ∈ lI (l := l) h := by
    unfold lI
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    refine ⟨RRev.colG (hHn h) cd.1, cd.2, RRev.eltG (hHn h) cd.1, ?_⟩
    rw [RRev.trG_colG]
  exact ⟨fun _ => h2, fun _ => h1⟩

omit [Fintype Scc] [DecidableEq Scc] in
lemma pendAll_one {ι : Type} [Fintype ι] [DecidableEq ι] {Lo w : ℕ} (lab : Fin Lo → ι)
    (res : Fin 1 → Fin (w + w) → ι) (Fm : Fin 1 → Bits (Fin Lo) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    pendAll lab res Fm = pendOf lab (res 0) (Fm 0) := by
  simp [pendAll, List.finRange_succ]

end Stage

end Level

end Graded

namespace Graded

namespace Level

open Prog Round Depth Supply Bank

section StageRec

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc]

lemma PrI_congr {z z' : Bits (IW P h Lr Lc Li Scc)} (e : ∀ r, z (CallW.ro r) = z' (CallW.ro r)) :
    PrI P h Lr Lc Li Scc z = PrI P h Lr Lc Li Scc z' := by
  have e1 : (z ∘ fun k => CallW.ro (RoC.yr k) : Bits (Fin Lr)) = z' ∘ fun k => CallW.ro (RoC.yr k) :=
    funext fun k => e _
  have e2 : (z ∘ fun k => CallW.ro (RoC.yc k) : Bits (Fin Lc)) = z' ∘ fun k => CallW.ro (RoC.yc k) :=
    funext fun k => e _
  have e3 : (z ∘ fun k => CallW.ro (RoC.yi k) : Bits (Fin Li)) = z' ∘ fun k => CallW.ro (RoC.yi k) :=
    funext fun k => e _
  simp only [PrI, Ext.ReadGood, tgC, tgC₀, wdI, e1, e2, e3, e]

/-- A condition on the read-only region does not read the scratch. -/
lemma indep_PrI {U : IW P h Lr Lc Li Scc → Prop} (hU : ∀ v, U v → ∀ r, v ≠ CallW.ro r) :
    Parity.Indep U (PrI P h Lr Lc Li Scc) := by
  intro z z' hzz
  exact PrI_congr P h Lr Lc Li Scc fun r => hzz _ fun hv => hU _ hv r rfl

lemma chLab_cases (i : Fin (Lr + Lc + Lch P h Li)) :
    (∃ r, chLab P h Lr Lc Li Scc i = CallW.ro r) ∨ (∃ b, chLab P h Lr Lc Li Scc i = CallW.li b) ∨
      chLab P h Lr Lc Li Scc i = waW P h Lr Lc Li Scc := by
  unfold chLab yiCh
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨_, by rw [Fin.append_left]⟩
    | right i => exact Or.inl ⟨_, by rw [Fin.append_right]⟩
  | right i =>
    rw [Fin.append_right]
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨_, by rw [Fin.addCases_left]⟩
      | right i => exact Or.inr (Or.inl ⟨_, by rw [Fin.addCases_right]⟩)
    | right i => exact Or.inr (Or.inr (by rw [Fin.addCases_right]))

lemma chLab_ne_sc (i : Fin (Lr + Lc + Lch P h Li)) (v : ScN P h Lr Lc Li Scc) :
    chLab P h Lr Lc Li Scc i ≠ CallW.sc v := by
  rcases chLab_cases P h Lr Lc Li Scc i with ⟨r, hr⟩ | ⟨b, hb⟩ | hw
  · rw [hr]; simp [CallW.ro, CallW.sc]
  · rw [hb]; simp [CallW.li, CallW.sc]
  · rw [hw]; simp [waW, CallW.md, CallW.sc]

/-- **The supply stage of an invocation** (Proposition 6.3, Lemma 6.2, Section 7.2): the compact
packed supply consumes the invocation's pending phase state and the controlled reversal of the
time slots by the direction leaves the pending states of all slots in chronological order, slot
`(c, d)` holding the matrix of triple `c` read from the child label with the direction
(`RRev.tabG`), on every input whose rows satisfy the conditions of the read-only region with a
clean resource register and clean registers of the supply. -/
theorem records_supStage (desc : P.DescF (F := F) (h + 1) Lr Lc Li) {Kc : Type} [Fintype Kc]
    [DecidableEq Kc] (E : Matrix (Bits (IW P h Lr Lc Li Scc)) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → RoC.Good (z ∘ CallW.ro) ∧ (∀ i, z (rW P h Lr Lc Li Scc i) = false) ∧
      ∀ x, z (sup P h Lr Lc Li Scc x) = false) :
    RecordsAre ((USup.pSupG (P.sp h).rt (ulay P h Lr Lc Li Scc) (P.wid_pos h) (P.sp h).encG
        (P.sp h).enc (P.sp h).m' (corrI P hl h Lr Lc Li Scc desc)).seq
        (Circ.ofList (RRev.revG (ulay P h Lr Lc Li Scc).W.yW (RRev.revTG (hHn h))
          (waW P h Lr Lc Li Scc))))
      (pendAll (CallW.ro ∘ RoC.labO) CallW.res (P.callF hl desc) * E)
      (((lI h).map fun cd => (ulay P h Lr Lc Li Scc).W.pendC
          (RRev.tabG (RRev.revTG (hHn h)) (gslI P hl h Lr Lc Li desc) (kDir P h Lr Lc Li) cd.1)
          (chLab P h Lr Lc Li Scc) cd).prod * E)
      1 (teleWeights (P.wid (h + 1))) := by
  set L := ulay P h Lr Lc Li Scc with hLdef
  -- the pending input of the call is the parent's pending state of the supply
  have hpend : pendAll (CallW.ro ∘ RoC.labO) CallW.res (P.callF hl desc) =
      selQ L.W.labX L.r (packedQ (P.wid_pos h) (supG P hl h Lr Lc Li desc) (P.sp h).m') *
        Circ.listOp (Circ.hReg L.r) := by
    refine (pendAll_one (CallW.ro ∘ RoC.labO) CallW.res (P.callF hl desc)).trans ?_
    have e1 : L.W.labX = CallW.ro ∘ RoC.labO := funext fun i => ulay_labX P h Lr Lc Li Scc i
    rw [e1]
    rfl
  -- the scratch wires
  have hsc : ∀ x, ∃ v, L.W.e (.inr x) = CallW.sc v := fun x => ⟨_, rfl⟩
  have hsr : ∀ r, ∀ v : ScN P h Lr Lc Li Scc, (CallW.sc v : IW P h Lr Lc Li Scc) ≠ CallW.ro r :=
    fun r v => by simp [CallW.sc, CallW.ro]
  have hfI : ∀ s, ∃ v, L.f s = CallW.sc v := fun s => ⟨_, rfl⟩
  have hgI : ∀ a, ∃ v, L.W.indG a = CallW.sc v := fun a => ⟨_, by
    show supPl P h Lr Lc Li Scc (.inl (.inl (Fin.natAdd (Lr + Lc + Li) a))) = _
    rw [supPl_ind]; rfl⟩
  have hPf : Parity.Indep (fun v => ∃ s, L.f s = v) (PrI P h Lr Lc Li Scc) :=
    indep_PrI P h Lr Lc Li Scc fun v ⟨s, hs⟩ r => by
      obtain ⟨u, hu⟩ := hfI s; rw [← hs, hu]; exact hsr r u
  have hPg : Parity.Indep (fun v => ∃ a, L.W.indG a = v) (PrI P h Lr Lc Li Scc) :=
    indep_PrI P h Lr Lc Li Scc fun v ⟨a, ha⟩ r => by
      obtain ⟨u, hu⟩ := hgI a; rw [← ha, hu]; exact hsr r u
  have hPown : Parity.Indep L.W.Own (PrI P h Lr Lc Li Scc) :=
    indep_PrI P h Lr Lc Li Scc fun v ⟨a, ha⟩ r => by
      obtain ⟨u, hu⟩ := hsc a; rw [← ha, hu]; exact hsr r u
  have h1 := USup.records_pSupG (P.sp h).rt L (P.wid_pos h) (P.sp h).encG (P.sp h).enc
    (supG P hl h Lr Lc Li desc) (P.sp h).m' (P.sp h).hm (P.sp h).hrt
    (corrI_valid P hl h Lr Lc Li Scc desc) hPf hPg hPown (gslI P hl h Lr Lc Li desc)
    (fun _ => chLab P h Lr Lc Li Scc)
    (fun _ i c' d β => by obtain ⟨u, hu⟩ := hsc _; rw [Wires.yW, hu]; exact chLab_ne_sc P h Lr Lc Li Scc i u)
    (fun _ i a => by obtain ⟨u, hu⟩ := hgI a; rw [hu]; exact chLab_ne_sc P h Lr Lc Li Scc i u)
    (fun _ i p => by obtain ⟨u, hu⟩ := hsc _; rw [Wires.pI, hu]; exact chLab_ne_sc P h Lr Lc Li Scc i u)
    (lI_perm h) (E := E) ?_ (fun z _ _ c => supG_eq_gslI P hl h Lr Lc Li Scc desc z c)
  · have h2 := Parity.RecordsAre.seq_ofList
      (gs := RRev.revG L.W.yW (RRev.revTG (hHn h)) (waW P h Lr Lc Li Scc)) h1
    rw [RRev.revG_pend_clean L.W (RRev.revTG_invol (hHn h)) (gslI P hl h Lr Lc Li desc)
      (fun _ => chLab P h Lr Lc Li Scc) (kDir P h Lr Lc Li) (waW P h Lr Lc Li Scc)
      (fun _ => chLab_kDir P h Lr Lc Li Scc) (fun _ => rfl)
      (fun _ i c' d β => by obtain ⟨u, hu⟩ := hsc _; rw [Wires.yW, hu]; exact chLab_ne_sc P h Lr Lc Li Scc i u)
      (lI_perm h) E (fun z k hz c d β => (hE z k hz).2.2 _)] at h2
    rw [hpend]
    exact h2
  · intro z k hz
    obtain ⟨hG, hr, hs⟩ := hE z k hz
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hG
    refine ⟨⟨fun a => hs _, fun b => hs _, fun p => hs _, fun p => hs _, fun c k' β => hs _⟩,
      fun p => hs _, fun a => ?_, funext fun i => hr i, ⟨⟨g1, g2, fun a b => ?_, fun q => g4 q,
        g6⟩, fun k' => g5 _, g5 _⟩, fun s => hs _⟩
    · have e : L.W.indG a = sup P h Lr Lc Li Scc (.inl a) := supPl_ind P h Lr Lc Li Scc a
      rw [e]
      exact hs _
    · have e3 := g3 a b
      have e1 := g1 a
      simp only [Function.comp_apply] at e3 e1
      rw [e3, e1]
      rfl

end StageRec

end Level

end Graded
