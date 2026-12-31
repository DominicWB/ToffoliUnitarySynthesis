import GradedSynthesis.Level.IChild

/-!
# The records of one time slot of an invocation

Time slot `i` of an invocation at height `h + 1` runs the colour circuit `colourSG` of
`Level/PShift.lean` with the slot's child call (`mkCallT`), placed on the invocation's wires by
`chPl i`.

* `chPl_lab`: the child label of the placed calls is the invocation's child label `chLab`.
* `liftOp_chPl_threeP`: the placed pending states of the three calls are the states the supply
  prepares on the slot's destination pairs (`pendC` of the routed matrices `tabG`), call by call
  and bundle by bundle.
* `liftOp_chPl_colTdG`: the placed colour operation is, on the node's wires, the piece of the
  direction's colour (`colF i` forward, `colF i.rev` in the adjoint) of the node's child family
  `UI desc` at the invocation's label.
* `records_slotI`: the slot takes its pending states to that piece, with the records of three
  calls (`teleWeights (3 A_h)`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

open Prog Round Depth Supply Bank Colour Node Logical

/-- The records of a colour of three calls with teleportation weights. -/
lemma colWG_teleWeights (a : ℕ) : colWG (teleWeights a) = teleWeights (3 * a) := by
  have e1 : ([1].flatMap fun g => (teleWeights a).map (· * g)) = teleWeights a := by
    simp
  unfold colWG
  rw [e1, teleWeights_seq, teleWeights_seq]
  congr 1
  ring

lemma prod_flatMap' {α M : Type*} [Monoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

section Lab

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- The colour's wire of a child read-only position. -/
noncomputable abbrev rmI (x : RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h) ⊕ Fin 2) :
    CWs P h Lr Lc Li Scc :=
  CWg.rmC (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) (hcL l h) (jcL l h) (CWt l h)
    (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h) (nWg (hcL l h) (jcL l h) (CWt l h)) x

/-- **The child label of the placed calls is the invocation's child label.** -/
lemma chPl_lab (i : Fin (2 ^ hcL l h)) (k : Fin (Lr + Lc + Lch P h Li)) :
    chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc
      (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) (RoC.labO k))) = chLab P h Lr Lc Li Scc k := by
  refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k
  · refine Fin.addCases (fun a => ?_) (fun c => ?_) k'
    · simp [RoC.labO, RoC.eLab, chLab, Fin.append_left, roV, roVf, CWg.rmC, CWg.labC, chPl, roPl]
    · simp [RoC.labO, RoC.eLab, chLab, Fin.append_left, Fin.append_right, roV, roVf, CWg.rmC,
        CWg.labC, chPl, roPl]
  · refine Fin.addCases (fun m => ?_) (fun u => ?_) k'
    · simp [RoC.labO, RoC.eLab, chLab, Fin.append_right, roV, roVf, CWg.rmC, CWg.labC, chPl, roPl,
        yiCh, yiM, Fin.addCases_left]
    · simp [RoC.labO, RoC.eLab, chLab, Fin.append_right, roV, roVf, CWg.rmC, CWg.mdC, chPl,
        yiCh, Fin.addCases_right]

end Lab

section Pend

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- The slots of time slot `i`: call by call, bundle by bundle. -/
def slI (i : Fin (2 ^ hcL l h)) : List (Fin (Hn l h) × Fin 3) :=
  (List.finRange 3).flatMap fun d => (List.finRange (nbOf h)).map fun b => (RRev.trG (hHn h) i b, d)

/-- The chronological order of the slots is the order of the time slots. -/
lemma lI_eq_flatMap : lI (l := l) h = (List.finRange (2 ^ hcL l h)).flatMap fun i => slI h i := rfl

/-- The prepared pending state of a slot of the supply. -/
noncomputable def pendS (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (cd : Fin (Hn l h) × Fin 3) :
    Op (IW P h Lr Lc Li Scc) :=
  (ulay P h Lr Lc Li Scc).W.pendC (RRev.tabG (RRev.revTG (hHn h)) (gslI P hl h Lr Lc Li desc)
    (kDir P h Lr Lc Li) cd.1) (chLab P h Lr Lc Li Scc) cd

/-- **The placed pending states of call `d` of slot `i`** are the prepared states of the slot's
destination pairs `(trG i b, d)`. -/
theorem liftOp_chPl_pendG (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (i : Fin (2 ^ hcL l h)) (d : Fin 3) :
    liftOp (chPl P h Lr Lc Li Scc i)
      (CWg.pendG (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) (hcL l h) (jcL l h)
        (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h))
        RoC.labO (P.callF hl (childDesc P hl h Lr Lc Li desc i)) d) =
      ((List.finRange (nbOf h)).map fun b =>
        pendS P hl h Lr Lc Li Scc desc (RRev.trG (hHn h) i b, d)).prod := by
  unfold CWg.pendG
  rw [liftOp_pendAll (chPl_injective P h Lr Lc Li Scc i)]
  unfold pendAll
  refine congrArg List.prod (List.map_congr_left fun b _ => ?_)
  have e1 : (chPl P h Lr Lc Li Scc i ∘ fun k => CWg.rmC (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li)
      (P.kr h)) (hcL l h) (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h)
      (nWg (hcL l h) (jcL l h) (CWt l h)) (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) (RoC.labO k))) =
      chLab P h Lr Lc Li Scc := funext fun k => chPl_lab P h Lr Lc Li Scc i k
  have e3 : P.callF hl (childDesc P hl h Lr Lc Li desc i) b =
      RRev.tabG (RRev.revTG (hHn h)) (gslI P hl h Lr Lc Li desc) (kDir P h Lr Lc Li)
        (RRev.trG (hHn h) i b) := funext (callF_childDesc P hl h Lr Lc Li desc i b)
  have e2 : (fun k => chPl P h Lr Lc Li Scc i (CWg.resC (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li)
      (P.kr h)) (hcL l h) (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h)
      (nWg (hcL l h) (jcL l h) (CWt l h)) d b k)) =
      (ulay P h Lr Lc Li Scc).W.yW (RRev.trG (hHn h) i b) d := funext fun k => rfl
  show pendOf (chPl P h Lr Lc Li Scc i ∘ fun k => CWg.rmC (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li)
      (P.kr h)) (hcL l h) (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h)
      (nWg (hcL l h) (jcL l h) (CWt l h)) (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) (RoC.labO k)))
      (fun k => chPl P h Lr Lc Li Scc i (CWg.resC (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li)
      (P.kr h)) (hcL l h) (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h)
      (nWg (hcL l h) (jcL l h) (CWt l h)) d b k)) (P.callF hl (childDesc P hl h Lr Lc Li desc i) b) = _
  rw [e1, e2, e3]
  rfl

/-- **The placed pending states of the three calls of slot `i`.** -/
theorem liftOp_chPl_threeP (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (i : Fin (2 ^ hcL l h)) (c : Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hc : P.CallRec hl (childDesc P hl h Lr Lc Li desc i) c (teleWeights (P.A h))) :
    liftOp (chPl P h Lr Lc Li Scc i) (threeP (hcL l h) (jcL l h)
      (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)) (mkCallT P hl h Lr Lc Li Scc hh desc i c hc)) =
      ((slI h i).map (pendS P hl h Lr Lc Li Scc desc)).prod := by
  have hinj := chPl_injective P h Lr Lc Li Scc i
  set G : Fin 3 → Op (CWs P h Lr Lc Li Scc) := fun d =>
    CWg.pendG (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) (hcL l h) (jcL l h)
      (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h))
      RoC.labO (P.callF hl (childDesc P hl h Lr Lc Li desc i)) d with hG
  have e0 : (threeP (hcL l h) (jcL l h) (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h))
      (mkCallT P hl h Lr Lc Li Scc hh desc i c hc) : Op (CWs P h Lr Lc Li Scc)) =
      G 0 * (G 1 * G 2) := rfl
  rw [e0, liftOp_mul hinj, liftOp_mul hinj, hG]
  rw [liftOp_chPl_pendG P hl h Lr Lc Li Scc hh desc i 0,
    liftOp_chPl_pendG P hl h Lr Lc Li Scc hh desc i 1,
    liftOp_chPl_pendG P hl h Lr Lc Li Scc hh desc i 2]
  unfold slI
  rw [List.map_flatMap, prod_flatMap']
  simp [List.finRange_succ, List.map_map, Function.comp_def]

end Pend

section Out

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- **The node description at the invocation's label.** -/
noncomputable def ndI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (z : Bits (IW P h Lr Lc Li Scc)) :
    FDesc F (h + 1) :=
  desc (z ∘ CallW.ro ∘ RoC.yr) (z ∘ CallW.ro ∘ RoC.yc) (z ∘ CallW.ro ∘ RoC.yi) (z ∘ CallW.li)

/-- **The child family of the node** at the invocation's label. -/
noncomputable def UI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (z : Bits (IW P h Lr Lc Li Scc))
    (p r : Bits (FW (hcL l h) (jcL l h))) : Op (CXh l h) :=
  decU hl h ((ndI P h Lr Lc Li Scc desc z).2 (encBL hl h p, encBL hl h r))

/-- **The piece of time slot `i`** in direction `a`: colour `colF i` forward, `colF i.rev` in the
adjoint, at the scale of the selector. -/
noncomputable def BI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (i : Fin (2 ^ hcL l h))
    (z : Bits (IW P h Lr Lc Li Scc)) (a : Bool) :
    Op (WN (hcL l h) (jcL l h) (CWt l h) ⊕ DQ (hcL l h) (jcL l h) (CDt l h)) :=
  pieceW4 (UI P hl h Lr Lc Li Scc desc z) (if a then colF l h i.rev else colF l h i)
    (σOf (z ∘ selW (nlI P h Lr Lc Li Scc).q4))

lemma chInt_comp (z : Bits (IW P h Lr Lc Li Scc)) (i : Fin (2 ^ hcL l h)) :
    chInt (fun y => z (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc
      (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) (RoC.yi y))))) = z ∘ CallW.ro ∘ RoC.yi := by
  funext a
  simp [chInt, RoC.yi, roV, roVf, CWg.rmC, CWg.labC, chPl, roPl, yiM, Fin.addCases_left]

lemma chInn_comp (z : Bits (IW P h Lr Lc Li Scc)) (i : Fin (2 ^ hcL l h)) :
    chInn (fun y => z (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc
      (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) (RoC.yi y))))) = z ∘ CallW.li := by
  funext b
  simp [chInn, RoC.yi, roV, roVf, CWg.rmC, CWg.labC, chPl, roPl, yiM, Fin.addCases_left,
    Fin.addCases_right]

/-- **The placed colour operation of slot `i` is the slot's piece on the node's wires.** -/
theorem liftOp_chPl_colTdG (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (i : Fin (2 ^ hcL l h)) :
    liftOp (chPl P h Lr Lc Li Scc i)
      (colTdG (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) (hcL l h) (jcL l h) (CWt l h)
        (CDt l h) Scc (nbOf h) (P.wid h)
        (fun x => VfI P hl h Lr Lc Li desc (x ∘ roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)))
        (colSelG (colF l h i) (colF l h i.rev)
          (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) (kcI P h Lr Lc Li)))) =
      blk (qN (nlI P h Lr Lc Li Scc).q4) (fun z => onSys (execOp
        (BI P hl h Lr Lc Li Scc desc i z (z (waW P h Lr Lc Li Scc))) (z (waW P h Lr Lc Li Scc))
        (z (enW P h Lr Lc Li Scc)))) := by
  have hinj := chPl_injective P h Lr Lc Li Scc i
  have hqN := (nlI_OK P h Lr Lc Li Scc).qN_inj
  unfold colTdG
  rw [selOpG_eq_blk, Colour.liftOp_blk Sum.inl_injective, Colour.liftOp_blk hinj]
  simp_rw [onSys_eq]
  rw [blk_liftOp hqN Sum.inr_injective]
  have hq : (chPl P h Lr Lc Li Scc i ∘ Sum.inl ∘ Sum.inr) = qN (nlI P h Lr Lc Li Scc).q4 ∘ Sum.inr :=
    funext fun v => rfl
  rw [hq]
  refine congrArg _ (funext fun z => ?_)
  have h0 : z (chPl P h Lr Lc Li Scc i (.inl (.inl (.inr (.inr 0))))) = z (waW P h Lr Lc Li Scc) := rfl
  have h1 : z (chPl P h Lr Lc Li Scc i (.inl (.inl (.inr (.inr 1))))) = z (enW P h Lr Lc Li Scc) := rfl
  have hk : roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) (kcI P h Lr Lc Li) = .inr 0 := roV_kcD _ _ _ _
  simp only [Function.comp_apply, rmS, colSelG, hk, Sum.elim_inr]
  rw [h0, h1]
  unfold BI
  have hlb : ((((z ∘ chPl P h Lr Lc Li Scc i) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl ⊕ᵥ
      (((z ∘ chPl P h Lr Lc Li Scc i) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inr) ∘
        ⇑(roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)) =
      fun y => z (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc
        (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) y))) := by
    funext y
    rcases hy : roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) y with r | m
    · simp [hy, rmI, CWg.rmC, CWg.labC]
    · simp [hy, rmI, CWg.rmC, CWg.mdC]
  have hV : VfI P hl h Lr Lc Li desc (fun y => z (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc
      (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) y)))) = UI P hl h Lr Lc Li Scc desc z := by
    funext p r
    unfold VfI UI ndI
    have er : (fun y => z (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc
        (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) y)))) ∘ RoC.yr = z ∘ CallW.ro ∘ RoC.yr := by
      funext k
      simp [RoC.yr, roV, roVf, rmI, CWg.rmC, CWg.labC, chPl, roPl]
    have ec : (fun y => z (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc
        (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) y)))) ∘ RoC.yc = z ∘ CallW.ro ∘ RoC.yc := by
      funext k
      simp [RoC.yc, roV, roVf, rmI, CWg.rmC, CWg.labC, chPl, roPl]
    have ei := chInt_comp P h Lr Lc Li Scc z i
    have en := chInn_comp P h Lr Lc Li Scc z i
    simp only [Function.comp_def] at er ec ei en ⊢
    rw [er, ec, ei, en]
  rw [hlb, hV]
  rfl

end Out

section SlotRec

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- **The circuit of time slot `i`**: the colour circuit of the slot's call, placed by `chPl i`. -/
noncomputable def slotC (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (i : Fin (2 ^ hcL l h)) (c : Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hc : P.CallRec hl (childDesc P hl h Lr Lc Li desc i) c (teleWeights (P.A h))) :
    Circ (IW P h Lr Lc Li Scc) :=
  (colourSG (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)) (P.eIn h hh).toEmbedding
    (mkCallT P hl h Lr Lc Li Scc hh desc i c hc) (colF l h i) (colF l h i.rev)
    (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) (kcI P h Lr Lc Li))).map (chPl P h Lr Lc Li Scc i)

/-- **The records of time slot `i`**: on every input whose rows are admissible for the slot's
calls, the slot takes the pending states prepared on its destination pairs to the slot's piece
in the direction of the invocation, with the records of three calls. -/
theorem records_slotI (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (i : Fin (2 ^ hcL l h)) (c : Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hc : P.CallRec hl (childDesc P hl h Lr Lc Li desc i) c (teleWeights (P.A h)))
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits (IW P h Lr Lc Li Scc)) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → AdmG RoC.Good (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h))
      (z ∘ chPl P h Lr Lc Li Scc i)) :
    RecordsAre (slotC P hl h Lr Lc Li Scc hh desc i c hc)
      (((slI h i).map (pendS P hl h Lr Lc Li Scc desc)).prod * E)
      (blk (qN (nlI P h Lr Lc Li Scc).q4) (fun z => onSys (execOp
        (BI P hl h Lr Lc Li Scc desc i z (z (waW P h Lr Lc Li Scc))) (z (waW P h Lr Lc Li Scc))
        (z (enW P h Lr Lc Li Scc)))) * E) 1 (teleWeights (3 * P.A h)) := by
  have hr := colourSG_records_table (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)) (P.eIn h hh)
    (colF l h i) (colF l h i.rev) (kcI P h Lr Lc Li) (VfI P hl h Lr Lc Li desc)
    (VfI_mem P hl h Lr Lc Li desc) (mkCallT P hl h Lr Lc Li Scc hh desc i c hc)
    (φ := chPl P h Lr Lc Li Scc i) (chPl_injective P h Lr Lc Li Scc i) E hE
  have e1 := liftOp_chPl_threeP P hl h Lr Lc Li Scc hh desc i c hc
  have e2 := liftOp_chPl_colTdG P hl h Lr Lc Li Scc desc i
  have hγ : colWG (mkCallT P hl h Lr Lc Li Scc hh desc i c hc).γ = teleWeights (3 * P.A h) :=
    colWG_teleWeights _
  rw [hγ] at hr
  have hr1 := hr.congr_in (E₁ := ((slI h i).map (pendS P hl h Lr Lc Li Scc desc)).prod * E)
    (congrArg (· * E) e1)
  exact hr1.congr_out (congrArg (fun X => X * E * 1) e2)

end SlotRec

end Level

end Graded
