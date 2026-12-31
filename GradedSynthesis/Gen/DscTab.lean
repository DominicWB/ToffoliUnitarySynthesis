import GradedSynthesis.Gen.DscFam

/-!
# The description tables read by the gates and the correction rules (Theorem 2.2, Section 7)

From a counted family of annotated programs computing the selection `desc` of a call
(`Dsc.Rep`), the tables that the circuit of the call reads under its outer label:

* `sdTR`, **`sdTR_val`**: the seed tables `IWord.sdT desc i` of the two basis words of an
  invocation (Eq. (222)), for the seed family (A4) (`Round.walshFam`): the table family read by
  `Ext.extReadR`;
* `QIR`, **`QIR_val`**: the entries of the matrices `ISup.QI desc r c i` of the consumed packed
  phase states of an invocation (`Supply.packedQ` of the triple matrices `ISup.supG`,
  Proposition 6.3, Lemma 6.2), the triple matrices read from the stored matrices of the
  annotations; `QItabR`, **`QItabR_val`**, `QItabR_val_ofAbs`: the full table in the layout of the
  correction rule `CRule.ofAbs` (the loops `QIloopC`);
* `rootFR`, **`rootFR_val`**: the matrices `RtSel.rootFm desc r c` of the root phase states
  (Eq. (220)) as the counted family `FR` read by the root preparation `Ext.rootPrepR`; for the
  root family (`Dsc.rootF`) they are the dense bank matrices of the root program's own stored
  matrices;
* `callF0R`, **`callF0R_val`**: the lookup matrices `Plan.callF desc` consumed by a leaf-level
  call (Eq. (187)), from the leaf data `Dsc.leafDR`.

The costs are in `Gen/DscTabCost.lean`.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Gen

namespace Dsc

open Exec Graded.Round Graded.Level Graded.Sec5 Graded.Prog

/-! ### The tables read by the gates and the correction rules -/

section TabDefs

variable {l : ℕ} (F : SeedFamily l) (R : PlanR)

/-- **The seed table of word `i`** (`IWord.sdT`) on ranks: at the row, the column and the child
label of ranks `r`, `c`, `y`, bit `k` of a seed of the program of the family at the row, the
column, the internal label `chInt y` and the inner label `chInn y`: the output seed when the
direction is `decide (i = 0)`, the input seed otherwise. -/
def sdTR (h Li : ℕ) (d : Fam F (h + 1)) (i r c y k : ℕ) : Cnt Bool := do
  let Ln ← R.LinR (h + 1)
  let z ← chLabC Li Ln y
  let x ← d r c z.1 z.2.1
  let dir ← eqN z.2.2 1
  let i0 ← eqN i 0
  tick 1
  pure (if hk : k < F.r h then (if dir = i0 then x.1.1 else x.1.2) ⟨k, hk⟩ else false)

/-- **An entry of the matrix of the consumed phase state of an invocation** (`ISup.QI`) at the
outer label of ranks `(r, c, i)`: the block matrix (`Supply.packedQR`) of the dense bank matrix of
the triple matrices `ISup.supG`, read from the stored matrices of the programs of the family
(`supGR`); `M`, `Rb`, `w`, `q`, `H` the data of the supply at height `h + 1`,
`pg = 2^{gI h}`. -/
def QIR (h : ℕ) (d : Fam F (h + 1)) (r c i M Rb w q H pg p p' : ℕ) : Cnt Bool :=
  Supply.packedQR M Rb w q H (R.mR h) (fun _ a s c' i' j' => supGR F R h pg (d r c i) a s c' i' j')
    0 p p'

/-- The loops of the table of the correction rule: the entries `QIR` over the ranks `< pr`,
`< pc`, `< pi` of the row, the column and the internal label and the two indices `< m`. -/
def QIloopC (h : ℕ) (d : Fam F (h + 1)) (M Rb w q H pg pr pc pi m : ℕ) :
    Cnt (List (List (List (List (List Bool))))) := do
  let as ← rangeC pr
  let ls ← rangeC pc
  let bs ← rangeC pi
  let is ← rangeC m
  mapC (fun a => mapC (fun l' => mapC (fun b => mapC (fun i => mapC (fun j =>
    QIR F R h d a l' b M Rb w q H pg i j) is) is) bs) ls) as

/-- **The table of the correction rule of an invocation** in the layout of `CRule.ofAbs`: the
entries `decide (QI … = 1)` by counted loops over the ranks of the row, the column, the internal
label and the two indices. -/
def QItabR (h Lr Lc Li : ℕ) (d : Fam F (h + 1)) : Cnt (List (List (List (List (List Bool))))) := do
  let M ← R.MR h
  let Rb ← R.RbR h
  let w ← R.widR h
  let q ← R.qR h
  let H ← Gen.Level.HnR h (hcL l h)
  let g ← R.gIR h
  let pg ← pow2C g
  let n ← mulC Rb w
  let m ← addN n n
  let pr ← pow2C Lr
  let pc ← pow2C Lc
  let pi ← pow2C Li
  QIloopC F R h d M Rb w q H pg pr pc pi m

/-- **An entry of the matrix of the root phase states** (`RtSel.rootFm`, Eq. (220)) of a family
at height `h + 1` with an empty internal label, at the row and column of ranks `r`, `c`: the dense
bank matrix of the triple matrices read from the stored matrices of the family's programs
(for the root family, those of the root program of the label). This is the counted family
`FR` read by the root preparation (`Ext.rootPrepR`). -/
def rootFR (h : ℕ) (d : Fam F (h + 1)) (r c k k' : ℕ) : Cnt Bool := do
  let M ← R.MR h
  let w ← R.widR h
  let q ← R.qR h
  let H ← Gen.Level.HnR h (hcL l h)
  let nev ← Supply.nEvR q H
  let g ← R.gIR h
  let pg ← pow2C g
  bankMatR M nev w q (R.mR h) (supGR F R h pg (d r c 0)) k k'

/-- The bits read by the lookup matrix of a leaf-level call: bit `k` of the leaf string at the
address of ranks `(h, β)` (rank `h + 2^{ah} β`, `ph = 2^{ah}`) and the outer label of ranks
`(r, c, i)`. -/
def callF0F (d : Fam F 0) (r c i ph _x hr βr k : ℕ) : Cnt Bool := do
  let t ← mulC ph βr
  let a ← addN hr t
  leafDR F d r c i a k

/-- **An entry of the lookup matrix consumed by a leaf-level call** (`Plan.callF` at height zero,
Eq. (187)) at the outer label of ranks `(r, c, i)`. -/
def callF0R (d : Fam F 0) (r c i p p' : ℕ) : Cnt Bool := do
  let ph ← pow2C R.ah
  let pl ← pow2C R.al
  let plK ← mulC pl (KL l)
  XorLk.lkFR ph plK (KL l) (callF0F F d r c i ph) 0 p p'

end TabDefs

section TabVal

variable {l : ℕ} {R : PlanR} {P : Plan l} (hl : 4095 ≤ l)

/-- **The counted seed tables are the seed tables of the words** (`IWord.sdT`). -/
theorem sdTR_val (hR : R.OK P) (h Lr Lc Li : ℕ) (d : Fam (walshFam l) (h + 1))
    (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (hd : Rep (walshFam l) P hl d desc)
    (i : Fin 2) (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (y : Bits (Fin (Lch P h Li)))
    (k : Fin (rS l h)) :
    (sdTR (walshFam l) R h Li d i (Rk.rk r : Fin (Rk.card (Bits (Fin Lr))))
      (Rk.rk c : Fin (Rk.card (Bits (Fin Lc)))) (Rk.rk y : Fin (Rk.card (Bits (Fin (Lch P h Li)))))
      k).val = sdT P hl h Lr Lc Li desc i r c y k := by
  have hy := chLabC_val (Li := Li) (Ln := P.Lin (h + 1)) y
  have hk : (k : ℕ) < (walshFam l).r h := by rw [walshFam_r_eq hl h]; exact k.isLt
  have hx := (hd r c (chInt y) (chInn y)).1
  have hdir : decide ((chDir y).toNat = 1) = chDir y := by cases chDir y <;> rfl
  have hi0 : decide ((i : ℕ) = 0) = decide (i = 0) := by
    by_cases hi : i = 0
    · subst hi; rfl
    · rw [decide_eq_false hi, decide_eq_false]
      exact fun h' => hi (Fin.ext h')
  simp only [sdTR, val_bind, hR.Lin, eqN_val, val_pure]
  rw [hy]
  simp only [hdir, hi0, dif_pos hk]
  unfold sdT
  rw [← hx]
  rfl

/-- **The counted entries of the matrix of the consumed phase state of an invocation.** -/
theorem QIR_val (hR : R.OK P) (h Lr Lc Li : ℕ) {F : SeedFamily l} (d : Fam F (h + 1))
    (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (hd : Rep F P hl d desc) (r : Bits (Fin Lr))
    (c : Bits (Fin Lc)) (i : Bits (Fin Li))
    (p p' : Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)) :
    bv (QIR F R h d (Rk.rk r : Fin (Rk.card (Bits (Fin Lr))))
      (Rk.rk c : Fin (Rk.card (Bits (Fin Lc)))) (Rk.rk i : Fin (Rk.card (Bits (Fin Li))))
      (P.sp h).M (P.sp h).Rb (P.wid h) (P.sp h).q (Hn l h) (2 ^ P.gI h) p p').val =
      QI P hl h Lr Lc Li desc r c i p p' := by
  have hG : ∀ (_x : Bits (Fin 0)) (a : Fin (P.sp h).M) (s : Fin (P.sp h).q × Fin (P.sp h).q)
      (c' : Fin (Hn l h)) (i' j' : Fin (P.wid h)),
      bv (supGR F R h (2 ^ P.gI h)
        (d (Rk.rk r : Fin (Rk.card (Bits (Fin Lr)))) (Rk.rk c : Fin (Rk.card (Bits (Fin Lc))))
          (Rk.rk i : Fin (Rk.card (Bits (Fin Li))))) a (Rk.rk s : Fin (Rk.card (Fin (P.sp h).q ×
          Fin (P.sp h).q))) c' i' j').val =
      supG P hl h Lr Lc Li desc (RoC.joinL r c i) a s c' i' j' := by
    intro _ a s c' i' j'
    rw [supGR_val F hl hR h _ (fun v => (hd r c i v).2) a s c' i' j', (hd r c i _).1]
    unfold supG
    rw [RoC.rowP_joinL, RoC.colP_joinL, RoC.intP_joinL]
  have h0 := Supply.bv_packedQR (Lx := 0) (P.wid_pos h)
    (fun _ => supG P hl h Lr Lc Li desc (RoC.joinL r c i)) (P.sp h).m' (R.mR h)
    (fun _ a s c' i' j' => supGR F R h (2 ^ P.gI h)
      (d (Rk.rk r : Fin (Rk.card (Bits (Fin Lr)))) (Rk.rk c : Fin (Rk.card (Bits (Fin Lc))))
        (Rk.rk i : Fin (Rk.card (Bits (Fin Li))))) a s c' i' j') (hR.m h) hG
    (fun i => i.elim0) p p'
  rw [rk_bits_zero] at h0
  exact h0

/-- **The counted table of the correction rule of an invocation** is the table of
`CRule.ofAbs` for the matrices `ISup.QI`. -/
theorem QItabR_val (hR : R.OK P) (h Lr Lc Li : ℕ) {F : SeedFamily l} (d : Fam F (h + 1))
    (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (hd : Rep F P hl d desc) :
    (QItabR F R h Lr Lc Li d).val =
      List.ofFn fun a : Fin (Rk.card (Bits (Fin Lr))) => List.ofFn fun l' : Fin (Rk.card
        (Bits (Fin Lc))) => List.ofFn fun b : Fin (Rk.card (Bits (Fin Li))) =>
      List.ofFn fun i : Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h) =>
      List.ofFn fun j : Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h) =>
        decide (QI P hl h Lr Lc Li desc (Rk.unrk a) (Rk.unrk l') (Rk.unrk b) i j = 1) := by
  simp only [QItabR, QIloopC, val_bind, hR.M, hR.Rb, hR.wid, hR.q, hR.gI, Gen.Level.HnR_val,
    pow2C_val, mulC_val, addN_val, rangeC_val', mapC_val]
  refine PrgLeaf.map_range_ofFn (n := Rk.card (Bits (Fin Lr))) _ _ fun a => ?_
  refine PrgLeaf.map_range_ofFn (n := Rk.card (Bits (Fin Lc))) _ _ fun l' => ?_
  refine PrgLeaf.map_range_ofFn (n := Rk.card (Bits (Fin Li))) _ _ fun b => ?_
  refine PrgLeaf.map_range_ofFn _ _ fun i => ?_
  refine PrgLeaf.map_range_ofFn _ _ fun j => ?_
  refine eq_decide_of_bv ?_
  have e := QIR_val hl hR h Lr Lc Li d desc hd (Rk.unrk a) (Rk.unrk l') (Rk.unrk b) i j
  rw [Rk.rk_unrk, Rk.rk_unrk, Rk.rk_unrk] at e
  exact e

/-- The counted table is the table of the correction rule `CRule.ofAbs` of the matrices `QI`,
whatever its wires. -/
theorem QItabR_val_ofAbs (hR : R.OK P) (h Lr Lc Li : ℕ) {F : SeedFamily l} (d : Fam F (h + 1))
    (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (hd : Rep F P hl d desc) {ι : Type} (f : ι → ℕ)
    (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (C : Bits (Fin Lc) → ι)
    (wd : Bits (Fin Lc) × Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h + 1) → ι) (aux : ι)
    (c : Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h) → ι) (c₀ : ι)
    (o : Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h) → ι) :
    (QItabR F R h Lr Lc Li d).val = (CRule.ofAbs f Lr Lc Li
      ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h) (QI P hl h Lr Lc Li desc) g C wd aux c c₀
      o).Q := by
  rw [QItabR_val hl hR h Lr Lc Li d desc hd]
  rfl

/-- **The counted matrices of the root phase states** (`RtSel.rootFm`): the family `FR` of the
root preparation, for a family at height `h + 1` computing `desc` (with an empty internal label). -/
theorem rootFR_val (hR : R.OK P) (h Lr Lc : ℕ) {F : SeedFamily l} (d : Fam F (h + 1))
    (desc : P.DescF (F := F) (h + 1) Lr Lc 0) (hd : Rep F P hl d desc) (r : Bits (Fin Lr))
    (c : Bits (Fin Lc)) (k k' : Fin (P.wid (h + 1))) :
    (rootFR F R h d (Rk.rk r : Fin (Rk.card (Bits (Fin Lr))))
      (Rk.rk c : Fin (Rk.card (Bits (Fin Lc)))) k k').val =
      decide (RtSel.rootFm P hl (h + 1) Lr Lc desc r c k k' = 1) := by
  refine eq_decide_of_bv ?_
  have hi0 : ((Rk.rk (fun i : Fin 0 => i.elim0 : Bits (Fin 0)) : Fin (Rk.card (Bits (Fin 0)))) :
      ℕ) = 0 := rk_bits_zero _
  simp only [rootFR, val_bind, hR.M, hR.wid, hR.q, Gen.Level.HnR_val, Supply.nEvR_val, hR.gI,
    pow2C_val]
  refine bv_bankMatR (P.sp h) (P.wid_pos h) _ (R.mR h) _ (hR.m h) (fun a s c' i j => ?_) k k'
  have e := supGR_val F hl hR h (d (Rk.rk r : Fin (Rk.card (Bits (Fin Lr))))
    (Rk.rk c : Fin (Rk.card (Bits (Fin Lc))))
    (Rk.rk (fun i : Fin 0 => i.elim0 : Bits (Fin 0)) : Fin (Rk.card (Bits (Fin 0)))))
    (fun v => (hd r c _ v).2) a s c' i j
  rw [(hd r c _ _).1, hi0] at e
  rw [e]
  simp only [RoC.rowP_joinL, RoC.colP_joinL, RoC.intP_joinL]

/-- **The counted entries of the lookup matrix consumed by a leaf-level call** (`Plan.callF` at
height zero, Eq. (187)). -/
theorem callF0R_val (hR : R.OK P) {Lr Lc Li : ℕ} {F : SeedFamily l} (d : Fam F 0)
    (desc : P.DescF (F := F) 0 Lr Lc Li) (hd : Rep F P hl d desc) (r : Bits (Fin Lr))
    (c : Bits (Fin Lc)) (i : Bits (Fin Li)) (b : Fin (nbOf 0)) (p p' : Fin (P.wid 0)) :
    bv (callF0R F R d (Rk.rk r) (Rk.rk c) (Rk.rk i) p p').val =
      P.callF hl desc b (RoC.joinL r c i) p p' := by
  have hf : ∀ (x : Bits (Fin 0)) (a : Bits (Fin P.ah)) (β : Bits (Fin P.al)) (k : Fin (KL l)),
      (callF0F F d (Rk.rk r) (Rk.rk c) (Rk.rk i) (2 ^ P.ah)
        (Rk.rk x : Fin (Rk.card (Bits (Fin 0)))) (Rk.rk a : Fin (Rk.card (Bits (Fin P.ah))))
        (Rk.rk β : Fin (Rk.card (Bits (Fin P.al)))) k).val = desc r c i (Fin.append a β) k := by
    intro x a β k
    have e2 := PrgLeaf.rk_append a β
    simp only [callF0F, val_bind, mulC_val, addN_val]
    rw [← e2]
    exact leafDR_val F hl d desc hd r c i (Fin.append a β) k
  have h0 := XorLk.lkFR_val (L := 0) (ah := P.ah) (al := P.al) (K := KL l)
    (fun _ a c' => desc r c i (Fin.append a c')) _ hf (fun i => i.elim0) p p'
  rw [rk_bits_zero] at h0
  simp only [callF0R, val_bind, pow2C_val, mulC_val, hR.ah, hR.al]
  rw [h0]
  unfold Plan.callF
  rw [RoC.rowP_joinL, RoC.colP_joinL, RoC.intP_joinL]
  rfl

end TabVal

end Dsc

end Gen

end Graded
