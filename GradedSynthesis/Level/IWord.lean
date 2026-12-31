import GradedSynthesis.Level.INl
import GradedSynthesis.Walsh.Lemma41

/-!
# The basis words of an invocation

The node wrapper of an invocation at height `h + 1` applies two basis words (Section 7.2 and
Appendix D): the first `W` forward and `V` in the adjoint, the second `V†` forward and `W†` in the
adjoint. For the seed family (A4) (`Round.walshFam`) both are word circuits (`Level/Word.lean`) on
the invocation's wires whose seeds are read from tables under the external label (Eq. (222)).

* `walshFam_r_eq`, `walshFam_V_eq`: below the root, the seeds of the family (A4) are the seed
  register of the basis words and its words are the seeded words (A4) on the qubits of
  Lemma 5.2, relabelled to the node's data wires (`eWI`).
* `nodeD desc z`: the program selected by the outer label and the inner label of the
  invocation (the program decoded by `Plan.callUd`, `callUd_nodeD`).
* `wLay`: the word layout of the invocation: mode wires `wμ`, seed register `wsd`, the node's
  data wires, scratch `wsc`, enable `enW`; `wLay_OK`.
* `sdT desc i`: the seed table of word `i` on the rows, the columns and the full child labels
  `(internal, inner, direction)`; `ldI desc i`: its read (`Ext.extRead`) through the combined
  indicators of the full label and the column indicators, into the seed register;
  `loadValid_ldI`: a valid seed loader on the inputs satisfying the read conditions `RdGood`.
* `wordI desc i`: the word circuit of word `i` (irreducible, unfolded by `wordI_eq`).
* `WdGood`: the conditions of the word circuits on an input: correct column and combined
  indicators, clean read scratch of the seed loads and clean word registers
  (`wdGood_of_readGood`: from the conditions `Ext.ReadGood` of a table read).
* `records_wordI₁`, `records_wordI₂`: **the two words of the node wrapper**: on every input
  whose rows satisfy `WdGood`, the word circuits apply `NodeLay.word₁` and `NodeLay.word₂` of
  the seeds of `nodeD`, in one record of weight one (the hypotheses `hw₁`, `hw₂` of
  `Level.records_nodeC`).
* `indep_WdGood`: the conditions do not read the node's wires (`indep_WdGood_of`: nor any wires
  off `WdWire`); `readsOff_comp_nodeD`: nor does the selected program; `noT_wordI`,
  `elem_legal_wordI`: no `T` gates.

The resources of the word circuits are in `Level/IWordCnt.lean`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

open Prog Round Depth Supply Bank Colour

/-! ### The family (A4) below the root -/

section Family

variable {l : ℕ}

/-- **The seeds of the family (A4) are the seed register of the basis words.** -/
lemma walshFam_r_eq (hl : 4095 ≤ l) (h : ℕ) : (walshFam l).r h = rS l h := by
  rw [walshFam_eq hl]
  rfl

/-- The relabelling of the qubits of Lemma 5.2 as the node's data wires (block wires, then child
data wires) at height `h + 1`. -/
noncomputable def eWI (hl : 4095 ≤ l) (h : ℕ) (hh : h ≤ kk l) :
    Fin (uB l h) ⊕ Fin (bB l h) ≃ FW (hcL l h) (jcL l h) ⊕ CDt l h :=
  eW hl (Nat.lt_succ_of_le hh).le

/-- **The words of the family (A4) below the root** are the seeded words (A4), with the seed read
in the seed register of the basis words, on the qubits of Lemma 5.2 relabelled by `eWI`. -/
lemma walshFam_V_eq (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ kk l) (s : Bits (Fin ((walshFam l).r h))) :
    (walshFam l).V h s = liftOp (eWI hl h hh)
      (Walsh.walshUB (uB l h) (bB l h) (qW_ne_zero hl (Nat.lt_succ_of_le hh)) (tW l)
        (s ∘ Fin.cast (walshFam_r_eq hl h).symm)) := by
  have key : ∀ F : SeedFamily l, F = walshFamily hl → ∀ (e : rS l h = F.r h)
      (s : Bits (Fin (F.r h))), F.V h s = liftOp (eWI hl h hh)
        (Walsh.walshUB (uB l h) (bB l h) (qW_ne_zero hl (Nat.lt_succ_of_le hh)) (tW l)
          (s ∘ Fin.cast e)) := by
    rintro F rfl e s
    exact walshFamily_V hl (Nat.lt_succ_of_le hh) s
  exact key _ (walshFam_eq hl) _ s

end Family

/-! ### The program of an invocation and the full child label -/

section Node

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc]

/-- **The program of the invocation**: the selection `desc` at the outer label (row, column,
internal label) and the inner label. -/
def nodeD (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (z : Bits (IW P h Lr Lc Li Scc)) :
    FDesc (walshFam l) (h + 1) :=
  desc (z ∘ CallW.ro ∘ RoC.yr) (z ∘ CallW.ro ∘ RoC.yc) (z ∘ CallW.ro ∘ RoC.yi) (z ∘ CallW.li)

/-- The selected operator of the invocation (`Plan.callUd`) is the decoded program `nodeD`. -/
lemma callUd_nodeD (hl : 4095 ≤ l) (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
    (z : Bits (IW P h Lr Lc Li Scc)) :
    P.callUd hl desc (z ∘ Sum.inl) = decU hl (h + 1) (nodeD P h Lr Lc Li Scc desc z) := rfl

/-- The wires of the full child label: the internal label, the inner label, the direction. -/
lemma yiCh_wires (i : Fin (Lch P h Li)) :
    (∃ a, yiCh P h Lr Lc Li Scc i = CallW.ro (RoC.yi a)) ∨
      (∃ b, yiCh P h Lr Lc Li Scc i = CallW.li b) ∨
      yiCh P h Lr Lc Li Scc i = waW P h Lr Lc Li Scc := by
  unfold yiCh
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.addCases_left]
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, by rw [Fin.addCases_left]⟩
    | right i => exact Or.inr (Or.inl ⟨i, by rw [Fin.addCases_right]⟩)
  | right i => exact Or.inr (Or.inr (by rw [Fin.addCases_right]))

/-- **The parts of the full child label** read on the invocation's wires: the internal label, the
inner label and the direction of the invocation. -/
lemma chParts_yiCh (z : Bits (IW P h Lr Lc Li Scc)) :
    chInt (z ∘ yiCh P h Lr Lc Li Scc) = z ∘ CallW.ro ∘ RoC.yi ∧
      chInn (z ∘ yiCh P h Lr Lc Li Scc) = z ∘ CallW.li ∧
      chDir (z ∘ yiCh P h Lr Lc Li Scc) = z (waW P h Lr Lc Li Scc) := by
  refine ⟨funext fun a => ?_, funext fun b => ?_, ?_⟩
  · simp [chInt, yiCh]
  · simp [chInn, yiCh]
  · have e : (Fin.last (Li + P.Lin (h + 1)) : Fin (Lch P h Li)) =
        Fin.natAdd (Li + P.Lin (h + 1)) 0 := Fin.ext (by simp)
    simp only [chDir, Function.comp_apply, yiCh, e, Fin.addCases_right]

end Node

/-! ### The word layout, the seed tables and the word circuits -/

section Word

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h : ℕ) (hh : h ≤ kk l) (Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc]

/-- **The word layout of an invocation**: the mode wires, the seed register and the scratch of the
basis words, the node's data wires relabelled by `eWI`, the enable. -/
noncomputable def wLay : WordLay (IW P h Lr Lc Li Scc) (uB l h) (bB l h) (tW l) where
  μ := wμ P h Lr Lc Li Scc
  sd := wsd P h Lr Lc Li Scc
  dat := (qN (nlI P h Lr Lc Li Scc).q4 ∘ dN) ∘ eWI hl h hh
  sc := wsc P h Lr Lc Li Scc
  we := enW P h Lr Lc Li Scc

/-- **The seed table of word `i`**: at the row `r`, the column `c` and the full child label `y`
(internal label, inner label, direction), a seed of the program selected by `r`, `c` and the
internal and inner label, as the bits of the seed register: for the first word (`i = 0`) the
output seed in the adjoint and the input seed forward, for the second word (`i = 1`) the other
one. -/
noncomputable def sdT (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2)
    (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (y : Bits (Fin (Lch P h Li))) : Bits (Fin (rS l h)) :=
  (if chDir y = decide (i = 0) then (desc r c (chInt y) (chInn y)).1.1
    else (desc r c (chInt y) (chInn y)).1.2) ∘ Fin.cast (walshFam_r_eq hl h).symm

lemma sdT_zero (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (r : Bits (Fin Lr))
    (c : Bits (Fin Lc)) (y : Bits (Fin (Lch P h Li))) :
    sdT P hl h Lr Lc Li desc 0 r c y =
      (if chDir y then (desc r c (chInt y) (chInn y)).1.1 else (desc r c (chInt y) (chInn y)).1.2) ∘
        Fin.cast (walshFam_r_eq hl h).symm := by
  simp [sdT]

lemma sdT_one (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (r : Bits (Fin Lr))
    (c : Bits (Fin Lc)) (y : Bits (Fin (Lch P h Li))) :
    sdT P hl h Lr Lc Li desc 1 r c y =
      (if chDir y then (desc r c (chInt y) (chInn y)).1.2 else (desc r c (chInt y) (chInn y)).1.1) ∘
        Fin.cast (walshFam_r_eq hl h).symm := by
  unfold sdT
  cases chDir y <;> simp

/-- **The seed loader of word `i`**: the read of the seed table `sdT desc i` (Eq. (222)) through the
combined indicators of the rows and the full child label and the column indicators, with the read
scratch of the seed loads, into the seed register. -/
noncomputable def ldI (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2) :
    List (Gate (IW P h Lr Lc Li Scc)) :=
  Ext.extRead (sdT P hl h Lr Lc Li desc i) (gW' P h Lr Lc Li Scc)
    (fun c => (CallW.ro (RoC.iC c) : IW P h Lr Lc Li Scc)) (swd P h Lr Lc Li Scc)
    (sax P h Lr Lc Li Scc) (wsd P h Lr Lc Li Scc)

/-- **The word circuit of word `i`** of an invocation: load the seed of the direction, copy the
enable into mode wire `i`, run the seeded word (A4), undo the copy and the load. It is
irreducible and used through `wordI_eq`. -/
@[irreducible] noncomputable def wordI (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
    (i : Fin 2) : Circ (IW P h Lr Lc Li Scc) :=
  Circ.ofList ((wLay P hl h hh Lr Lc Li Scc).wordG (qW_ne_zero hl (Nat.lt_succ_of_le hh)) i
    (ldI P hl h Lr Lc Li Scc desc i))

lemma wordI_eq (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2) :
    wordI P hl h hh Lr Lc Li Scc desc i =
      Circ.ofList ((wLay P hl h hh Lr Lc Li Scc).wordG (qW_ne_zero hl (Nat.lt_succ_of_le hh)) i
        (ldI P hl h Lr Lc Li Scc desc i)) := by
  unfold wordI
  rfl

end Word

/-! ### The wires of the word circuits -/

section Wires

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h : ℕ) (hh : h ≤ kk l) (Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc]

/-- **The word layout's wires are distinct and differ from the enable.** -/
theorem wLay_OK : (wLay P hl h hh Lr Lc Li Scc).OK where
  pl_inj := by
    rintro ((k | s | d) | x) ((k' | s' | d') | x') hxy <;>
      simp_all [WordLay.pl, wLay, wμ, wsd, wsc, sN, CallW.sc, nlI, qN, q4W, CallW.per, dN]
  we_ne := by
    rintro ((k | s | d) | x) <;>
      simp [WordLay.pl, wLay, wμ, wsd, wsc, enW, sN, CallW.sc, nlI, qN, q4W, CallW.per, dN]

/-- The read wires of the seed loads are disjoint as the reads require. -/
lemma readOK_ldI : Ext.ReadOK (gW' P h Lr Lc Li Scc)
    (fun c => (CallW.ro (RoC.iC c) : IW P h Lr Lc Li Scc)) (swd P h Lr Lc Li Scc)
    (sax P h Lr Lc Li Scc) (wsd P h Lr Lc Li Scc) := by
  refine ⟨fun a b hab => ?_, fun a b hab => ?_, fun p q => ?_, fun p => ?_, fun q => ?_,
    fun c q => ?_, fun c k => ?_, fun q k => ?_, fun p k => ?_, fun k => ?_⟩ <;>
    simp_all [gW', swd, sax, wsd, sN, CallW.sc, CallW.ro]

/-- The wires of the word layout are off the read-only region. -/
lemma wLay_pl_ne_ro (x : Walsh.WG.Ww (uB l h) (bB l h) (tW l)) (r : RoC Lr Lc Li (P.kr (h + 1))) :
    (wLay P hl h hh Lr Lc Li Scc).pl x ≠ CallW.ro r := by
  rcases x with ((k | s | d) | x) <;>
    simp [WordLay.pl, wLay, wμ, wsd, wsc, sN, CallW.sc, CallW.ro, nlI, qN, q4W, CallW.per, dN]

/-- The wires of the word layout are off the inner label. -/
lemma wLay_pl_ne_li (x : Walsh.WG.Ww (uB l h) (bB l h) (tW l)) (b : Fin (P.Lin (h + 1))) :
    (wLay P hl h hh Lr Lc Li Scc).pl x ≠ CallW.li b := by
  rcases x with ((k | s | d) | x) <;>
    simp [WordLay.pl, wLay, wμ, wsd, wsc, sN, CallW.sc, CallW.li, nlI, qN, q4W, CallW.per, dN]

/-- The wires of the word layout are off the direction. -/
lemma wLay_pl_ne_waW (x : Walsh.WG.Ww (uB l h) (bB l h) (tW l)) :
    (wLay P hl h hh Lr Lc Li Scc).pl x ≠ waW P h Lr Lc Li Scc := by
  rcases x with ((k | s | d) | x) <;>
    simp [WordLay.pl, wLay, wμ, wsd, wsc, sN, CallW.sc, waW, CallW.md, nlI, qN, q4W, CallW.per, dN]

/-- The wires of the word layout are off the combined indicators of the full label. -/
lemma wLay_pl_ne_gW' (x : Walsh.WG.Ww (uB l h) (bB l h) (tW l))
    (p : Bits (Fin Lr) × Bits (Fin (Lch P h Li))) :
    (wLay P hl h hh Lr Lc Li Scc).pl x ≠ gW' P h Lr Lc Li Scc p := by
  rcases x with ((k | s | d) | x) <;>
    simp [WordLay.pl, wLay, wμ, wsd, wsc, gW', sN, CallW.sc, nlI, qN, q4W, CallW.per, dN]

/-- The wires of the word layout are off the read scratch of the seed loads. -/
lemma wLay_pl_ne_swd (x : Walsh.WG.Ww (uB l h) (bB l h) (tW l)) (q : Bits (Fin Lc) × Fin (rS l h)) :
    (wLay P hl h hh Lr Lc Li Scc).pl x ≠ swd P h Lr Lc Li Scc q := by
  rcases x with ((k | s | d) | x) <;>
    simp [WordLay.pl, wLay, wμ, wsd, wsc, swd, sN, CallW.sc, nlI, qN, q4W, CallW.per, dN]

/-- The wires of the word layout are off the auxiliary wire of the seed loads. -/
lemma wLay_pl_ne_sax (x : Walsh.WG.Ww (uB l h) (bB l h) (tW l)) :
    (wLay P hl h hh Lr Lc Li Scc).pl x ≠ sax P h Lr Lc Li Scc := by
  rcases x with ((k | s | d) | x) <;>
    simp [WordLay.pl, wLay, wμ, wsd, wsc, sax, sN, CallW.sc, nlI, qN, q4W, CallW.per, dN]

/-- The wires of the word layout are off the full child label. -/
lemma wLay_pl_ne_yiCh (x : Walsh.WG.Ww (uB l h) (bB l h) (tW l)) (i : Fin (Lch P h Li)) :
    (wLay P hl h hh Lr Lc Li Scc).pl x ≠ yiCh P h Lr Lc Li Scc i := by
  rcases yiCh_wires P h Lr Lc Li Scc i with ⟨a, ha⟩ | ⟨b, hb⟩ | hw
  · rw [ha]; exact wLay_pl_ne_ro P hl h hh Lr Lc Li Scc x _
  · rw [hb]; exact wLay_pl_ne_li P hl h hh Lr Lc Li Scc x b
  · rw [hw]; exact wLay_pl_ne_waW P hl h hh Lr Lc Li Scc x

end Wires

/-! ### The conditions of the word circuits -/

section Good

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc]

/-- **The read conditions of the seed loads**: the column indicators of the column, the combined
indicators of the row and the full child label, clean read scratch of the seed loads. -/
def RdGood (z : Bits (IW P h Lr Lc Li Scc)) : Prop :=
  (∀ c, z (CallW.ro (RoC.iC c)) = decide (z ∘ CallW.ro ∘ RoC.yc = c)) ∧
  (∀ a b, z (gW' P h Lr Lc Li Scc (a, b)) =
     (decide (z ∘ CallW.ro ∘ RoC.yr = a) && decide (z ∘ yiCh P h Lr Lc Li Scc = b))) ∧
  (∀ ck, z (swd P h Lr Lc Li Scc ck) = false) ∧ z (sax P h Lr Lc Li Scc) = false

/-- **The conditions of the word circuits** on an input: the read conditions of the seed loads
(`RdGood`) and clean mode wires, seed register and scratch of the basis words. -/
def WdGood (z : Bits (IW P h Lr Lc Li Scc)) : Prop :=
  (∀ c, z (CallW.ro (RoC.iC c)) = decide (z ∘ CallW.ro ∘ RoC.yc = c)) ∧
  (∀ a b, z (gW' P h Lr Lc Li Scc (a, b)) =
     (decide (z ∘ CallW.ro ∘ RoC.yr = a) && decide (z ∘ yiCh P h Lr Lc Li Scc = b))) ∧
  (∀ ck, z (swd P h Lr Lc Li Scc ck) = false) ∧ z (sax P h Lr Lc Li Scc) = false ∧
  (∀ k, z (wμ P h Lr Lc Li Scc k) = false) ∧ (∀ k, z (wsd P h Lr Lc Li Scc k) = false) ∧
  ∀ x, z (wsc P h Lr Lc Li Scc x) = false

/-- The wires read by `RdGood`: the read-only region, the inner label, the direction, the
combined indicators of the full label and the read scratch of the seed loads. -/
def RdWire (v : IW P h Lr Lc Li Scc) : Prop :=
  (∃ r, v = CallW.ro r) ∨ (∃ b, v = CallW.li b) ∨ v = waW P h Lr Lc Li Scc ∨
    (∃ p, v = gW' P h Lr Lc Li Scc p) ∨ (∃ q, v = swd P h Lr Lc Li Scc q) ∨
    v = sax P h Lr Lc Li Scc

/-- The wires read by `WdGood`: those of `RdGood` and the word registers. -/
def WdWire (v : IW P h Lr Lc Li Scc) : Prop :=
  RdWire P h Lr Lc Li Scc v ∨ (∃ k, v = wμ P h Lr Lc Li Scc k) ∨
    (∃ k, v = wsd P h Lr Lc Li Scc k) ∨ ∃ x, v = wsc P h Lr Lc Li Scc x

variable {P h Lr Lc Li Scc}

lemma rdWire_ro (r : RoC Lr Lc Li (P.kr (h + 1))) : RdWire P h Lr Lc Li Scc (CallW.ro r) :=
  Or.inl ⟨r, rfl⟩

lemma rdWire_yiCh (i : Fin (Lch P h Li)) : RdWire P h Lr Lc Li Scc (yiCh P h Lr Lc Li Scc i) := by
  rcases yiCh_wires P h Lr Lc Li Scc i with ⟨a, ha⟩ | ⟨b, hb⟩ | hw
  · rw [ha]; exact rdWire_ro _
  · rw [hb]; exact Or.inr (Or.inl ⟨b, rfl⟩)
  · rw [hw]; exact Or.inr (Or.inr (Or.inl rfl))

/-- **`RdGood` reads only the wires `RdWire`.** -/
lemma rdGood_congr {z z' : Bits (IW P h Lr Lc Li Scc)}
    (hz : ∀ v, RdWire P h Lr Lc Li Scc v → z v = z' v) :
    RdGood P h Lr Lc Li Scc z = RdGood P h Lr Lc Li Scc z' := by
  have e1 : z ∘ CallW.ro ∘ RoC.yr = z' ∘ CallW.ro ∘ RoC.yr :=
    funext fun k => hz _ (rdWire_ro _)
  have e2 : z ∘ CallW.ro ∘ RoC.yc = z' ∘ CallW.ro ∘ RoC.yc :=
    funext fun k => hz _ (rdWire_ro _)
  have e3 : z ∘ yiCh P h Lr Lc Li Scc = z' ∘ yiCh P h Lr Lc Li Scc :=
    funext fun i => hz _ (rdWire_yiCh i)
  have e4 : ∀ c, z (CallW.ro (RoC.iC c)) = z' (CallW.ro (RoC.iC c)) := fun c => hz _ (rdWire_ro _)
  have e5 : ∀ p, z (gW' P h Lr Lc Li Scc p) = z' (gW' P h Lr Lc Li Scc p) := fun p =>
    hz _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))))
  have e6 : ∀ q, z (swd P h Lr Lc Li Scc q) = z' (swd P h Lr Lc Li Scc q) := fun q =>
    hz _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rfl⟩)))))
  have e7 : z (sax P h Lr Lc Li Scc) = z' (sax P h Lr Lc Li Scc) :=
    hz _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  simp only [RdGood, e1, e2, e3, e4, e5, e6, e7]

/-- **`WdGood` reads only the wires `WdWire`.** -/
lemma wdGood_congr {z z' : Bits (IW P h Lr Lc Li Scc)}
    (hz : ∀ v, WdWire P h Lr Lc Li Scc v → z v = z' v) :
    WdGood P h Lr Lc Li Scc z = WdGood P h Lr Lc Li Scc z' := by
  have hR := rdGood_congr fun v hv => hz v (Or.inl hv)
  have e1 : ∀ k, z (wμ P h Lr Lc Li Scc k) = z' (wμ P h Lr Lc Li Scc k) := fun k =>
    hz _ (Or.inr (Or.inl ⟨k, rfl⟩))
  have e2 : ∀ k, z (wsd P h Lr Lc Li Scc k) = z' (wsd P h Lr Lc Li Scc k) := fun k =>
    hz _ (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)))
  have e3 : ∀ x, z (wsc P h Lr Lc Li Scc x) = z' (wsc P h Lr Lc Li Scc x) := fun x =>
    hz _ (Or.inr (Or.inr (Or.inr ⟨x, rfl⟩)))
  have eW : WdGood P h Lr Lc Li Scc z ↔ RdGood P h Lr Lc Li Scc z ∧
      (∀ k, z (wμ P h Lr Lc Li Scc k) = false) ∧ (∀ k, z (wsd P h Lr Lc Li Scc k) = false) ∧
      ∀ x, z (wsc P h Lr Lc Li Scc x) = false := by
    simp only [WdGood, RdGood, and_assoc]
  have eW' : WdGood P h Lr Lc Li Scc z' ↔ RdGood P h Lr Lc Li Scc z' ∧
      (∀ k, z' (wμ P h Lr Lc Li Scc k) = false) ∧ (∀ k, z' (wsd P h Lr Lc Li Scc k) = false) ∧
      ∀ x, z' (wsc P h Lr Lc Li Scc x) = false := by
    simp only [WdGood, RdGood, and_assoc]
  rw [propext eW, propext eW', hR]
  simp only [e1, e2, e3]

/-- `WdGood` is the read conditions with clean word registers. -/
lemma wdGood_iff (z : Bits (IW P h Lr Lc Li Scc)) :
    WdGood P h Lr Lc Li Scc z ↔ RdGood P h Lr Lc Li Scc z ∧
      (∀ k, z (wμ P h Lr Lc Li Scc k) = false) ∧ (∀ k, z (wsd P h Lr Lc Li Scc k) = false) ∧
      ∀ x, z (wsc P h Lr Lc Li Scc x) = false := by
  simp only [WdGood, RdGood, and_assoc]

variable (P h Lr Lc Li Scc)

/-- **The conditions of the word circuits do not read any wires off `WdWire`.** -/
lemma indep_WdGood_of {U : IW P h Lr Lc Li Scc → Prop}
    (hU : ∀ v, U v → ¬WdWire P h Lr Lc Li Scc v) : Parity.Indep U (WdGood P h Lr Lc Li Scc) :=
  fun _ _ hzz => wdGood_congr fun v hv => hzz v fun hu => hU v hu hv

/-- **The conditions of the word circuits do not read the node's wires.** -/
theorem indep_WdGood : Parity.Indep (nlI P h Lr Lc Li Scc).inQ (WdGood P h Lr Lc Li Scc) := by
  refine indep_WdGood_of P h Lr Lc Li Scc ?_
  rintro v ⟨x, rfl⟩ hv
  simp only [nlI, q4W, WdWire, RdWire, CallW.per, CallW.ro, CallW.li, waW, CallW.md, gW', swd,
    sax, wμ, wsd, wsc, sN, CallW.sc] at hv
  simp at hv

/-- **The selected program does not read the node's wires.** -/
lemma readsOff_nodeD (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) :
    ReadsOff (nlI P h Lr Lc Li Scc).q4 (nodeD P h Lr Lc Li Scc desc) := by
  intro z v
  have hq : ∀ (w : IW P h Lr Lc Li Scc), (∀ c, w ≠ CallW.per c) →
      Function.extend (nlI P h Lr Lc Li Scc).q4 v z w = z w := fun w hw =>
    Ext.extend_apply_off v z fun x hx => hw _ hx.symm
  have e1 : Function.extend (nlI P h Lr Lc Li Scc).q4 v z ∘ CallW.ro ∘ RoC.yr =
      z ∘ CallW.ro ∘ RoC.yr := funext fun k => hq _ fun c => by simp [CallW.ro, CallW.per]
  have e2 : Function.extend (nlI P h Lr Lc Li Scc).q4 v z ∘ CallW.ro ∘ RoC.yc =
      z ∘ CallW.ro ∘ RoC.yc := funext fun k => hq _ fun c => by simp [CallW.ro, CallW.per]
  have e3 : Function.extend (nlI P h Lr Lc Li Scc).q4 v z ∘ CallW.ro ∘ RoC.yi =
      z ∘ CallW.ro ∘ RoC.yi := funext fun k => hq _ fun c => by simp [CallW.ro, CallW.per]
  have e4 : Function.extend (nlI P h Lr Lc Li Scc).q4 v z ∘ CallW.li = z ∘ CallW.li :=
    funext fun k => hq _ fun c => by simp [CallW.li, CallW.per]
  unfold nodeD
  rw [e1, e2, e3, e4]

/-- Every function of the selected program (its seeds, its children) does not read the node's
wires. -/
lemma readsOff_comp_nodeD (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) {β : Type*}
    (f : FDesc (walshFam l) (h + 1) → β) :
    ReadsOff (nlI P h Lr Lc Li Scc).q4 (fun z => f (nodeD P h Lr Lc Li Scc desc z)) := by
  intro z v
  show f _ = f _
  rw [readsOff_nodeD P h Lr Lc Li Scc desc z v]

/-- The conditions of the word circuits are unchanged by every rewrite of the node's wires. -/
lemma readsOff_WdGood : ReadsOff (nlI P h Lr Lc Li Scc).q4 (WdGood P h Lr Lc Li Scc) := by
  intro z v
  exact indep_WdGood P h Lr Lc Li Scc _ _ fun w hw =>
    Ext.extend_apply_off v z fun x hx => hw ⟨x, hx⟩

/-- **The read conditions of the seed loads from the conditions of a table read** (`Ext.ReadGood`)
with the row and column indicators of the read-only region, the full child label, the combined
indicators of the full label and the read scratch of the seed loads, as given by the indicator
preparation (`Ext.readGood_gPrep`). -/
lemma rdGood_of_readGood {z : Bits (IW P h Lr Lc Li Scc)}
    (hz : Ext.ReadGood (CallW.ro ∘ RoC.yr) (CallW.ro ∘ RoC.yc) (yiCh P h Lr Lc Li Scc)
      (fun a => (CallW.ro (RoC.iR a) : IW P h Lr Lc Li Scc)) (fun c => CallW.ro (RoC.iC c))
      (gW' P h Lr Lc Li Scc) (swd P h Lr Lc Li Scc) (sax P h Lr Lc Li Scc) z) :
    RdGood P h Lr Lc Li Scc z := by
  obtain ⟨hR, hC, hg, hw, ha⟩ := hz
  refine ⟨hC, fun a b => ?_, hw, ha⟩
  rw [hg, hR]

/-- **The conditions of the word circuits** from the conditions of a table read and clean word
registers. -/
lemma wdGood_of_readGood {z : Bits (IW P h Lr Lc Li Scc)}
    (hz : Ext.ReadGood (CallW.ro ∘ RoC.yr) (CallW.ro ∘ RoC.yc) (yiCh P h Lr Lc Li Scc)
      (fun a => (CallW.ro (RoC.iR a) : IW P h Lr Lc Li Scc)) (fun c => CallW.ro (RoC.iC c))
      (gW' P h Lr Lc Li Scc) (swd P h Lr Lc Li Scc) (sax P h Lr Lc Li Scc) z)
    (hμ : ∀ k, z (wμ P h Lr Lc Li Scc k) = false) (hsd : ∀ k, z (wsd P h Lr Lc Li Scc k) = false)
    (hsc : ∀ x, z (wsc P h Lr Lc Li Scc x) = false) : WdGood P h Lr Lc Li Scc z :=
  (wdGood_iff z).2 ⟨rdGood_of_readGood P h Lr Lc Li Scc hz, hμ, hsd, hsc⟩

end Good

/-! ### The records of the word circuits -/

section Records

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h : ℕ) (hh : h ≤ kk l) (Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc]

/-- **The seed loaders are valid**: on every input satisfying the read conditions `RdGood`, the
loader of word `i` XORs the seed `sdT desc i` of the row, the column and the full child label into
the seed register and changes no other wire. -/
theorem loadValid_ldI (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2) :
    (wLay P hl h hh Lr Lc Li Scc).LoadValid (ldI P hl h Lr Lc Li Scc desc i)
      (fun z => sdT P hl h Lr Lc Li desc i (z ∘ CallW.ro ∘ RoC.yr) (z ∘ CallW.ro ∘ RoC.yc)
        (z ∘ yiCh P h Lr Lc Li Scc))
      (RdGood P h Lr Lc Li Scc) where
  classical := Ext.extRead_classical _ _ _ _ _ _
  fn := fun z hz => by
    obtain ⟨hC, hg, hw, ha⟩ := hz
    refine Ext.listFn_extRead_core (readOK_ldI P h Lr Lc Li Scc) z
      (z ∘ CallW.ro ∘ RoC.yr, z ∘ yiCh P h Lr Lc Li Scc) (z ∘ CallW.ro ∘ RoC.yc) ?_ ?_ hw ha
    · rintro ⟨a, b⟩
      rw [hg]
      by_cases h1 : z ∘ CallW.ro ∘ RoC.yr = a
      · by_cases h2 : z ∘ yiCh P h Lr Lc Li Scc = b
        · subst h1
          subst h2
          simp
        · have : (a, b) ≠ (z ∘ CallW.ro ∘ RoC.yr, z ∘ yiCh P h Lr Lc Li Scc) := fun e =>
            h2 (congrArg Prod.snd e).symm
          simp [h2, this]
      · have : (a, b) ≠ (z ∘ CallW.ro ∘ RoC.yr, z ∘ yiCh P h Lr Lc Li Scc) := fun e =>
          h1 (congrArg Prod.fst e).symm
        simp [h1, this]
    · intro c
      rw [hC]
      exact decide_eq_decide.2 eq_comm
  readsT := by
    intro z v
    have hoff : ∀ w, (∀ x, (wLay P hl h hh Lr Lc Li Scc).pl x ≠ w) →
        Function.extend (wLay P hl h hh Lr Lc Li Scc).pl v z w = z w := fun w hw =>
      Ext.extend_apply_off v z hw
    have e1 : Function.extend (wLay P hl h hh Lr Lc Li Scc).pl v z ∘ CallW.ro ∘ RoC.yr =
        z ∘ CallW.ro ∘ RoC.yr :=
      funext fun k => hoff _ fun x => wLay_pl_ne_ro P hl h hh Lr Lc Li Scc x _
    have e2 : Function.extend (wLay P hl h hh Lr Lc Li Scc).pl v z ∘ CallW.ro ∘ RoC.yc =
        z ∘ CallW.ro ∘ RoC.yc :=
      funext fun k => hoff _ fun x => wLay_pl_ne_ro P hl h hh Lr Lc Li Scc x _
    have e3 : Function.extend (wLay P hl h hh Lr Lc Li Scc).pl v z ∘ yiCh P h Lr Lc Li Scc =
        z ∘ yiCh P h Lr Lc Li Scc :=
      funext fun k => hoff _ fun x => wLay_pl_ne_yiCh P hl h hh Lr Lc Li Scc x k
    show sdT P hl h Lr Lc Li desc i _ _ _ = sdT P hl h Lr Lc Li desc i _ _ _
    rw [e1, e2, e3]
  readsG := by
    intro z v
    refine rdGood_congr fun w hw => Ext.extend_apply_off v z fun x hx => ?_
    rcases hw with ⟨r, rfl⟩ | ⟨b, rfl⟩ | rfl | ⟨p, rfl⟩ | ⟨q, rfl⟩ | rfl
    · exact wLay_pl_ne_ro P hl h hh Lr Lc Li Scc x r hx
    · exact wLay_pl_ne_li P hl h hh Lr Lc Li Scc x b hx
    · exact wLay_pl_ne_waW P hl h hh Lr Lc Li Scc x hx
    · exact wLay_pl_ne_gW' P hl h hh Lr Lc Li Scc x p hx
    · exact wLay_pl_ne_swd P hl h hh Lr Lc Li Scc x q hx
    · exact wLay_pl_ne_sax P hl h hh Lr Lc Li Scc x hx

/-- **The seed of word `i` read on an input** is the seed of the program `nodeD` chosen by the
direction: for the first word the output seed in the adjoint and the input seed forward, for the
second word the other one. -/
lemma sdT_yiCh (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2)
    (z : Bits (IW P h Lr Lc Li Scc)) :
    sdT P hl h Lr Lc Li desc i (z ∘ CallW.ro ∘ RoC.yr) (z ∘ CallW.ro ∘ RoC.yc)
        (z ∘ yiCh P h Lr Lc Li Scc) =
      if z (waW P h Lr Lc Li Scc) = decide (i = 0) then
        (nodeD P h Lr Lc Li Scc desc z).1.1 ∘ Fin.cast (walshFam_r_eq hl h).symm
      else (nodeD P h Lr Lc Li Scc desc z).1.2 ∘ Fin.cast (walshFam_r_eq hl h).symm := by
  obtain ⟨e1, e2, e3⟩ := chParts_yiCh P h Lr Lc Li Scc z
  unfold sdT nodeD
  rw [e1, e2, e3]
  split_ifs <;> rfl

/-- **The records of word `i`** with the seeds of the selected program `nodeD`: on every input
whose rows satisfy `WdGood`, the word of the seed chosen by the direction on the node's data
wires, in the mode with mode wire `i` set to the enable. -/
lemma records_wordI (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits (IW P h Lr Lc Li Scc)) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → WdGood P h Lr Lc Li Scc z) :
    RecordsAre (wordI P hl h hh Lr Lc Li Scc desc i) E
      (blk ((qN (nlI P h Lr Lc Li Scc).q4 ∘ dN) ∘ eWI hl h hh) (fun z =>
        modeOp (Walsh.walshUB (uB l h) (bB l h) (qW_ne_zero hl (Nat.lt_succ_of_le hh)) (tW l)
          (if z (waW P h Lr Lc Li Scc) = decide (i = 0) then
            (nodeD P h Lr Lc Li Scc desc z).1.1 ∘ Fin.cast (walshFam_r_eq hl h).symm
          else (nodeD P h Lr Lc Li Scc desc z).1.2 ∘ Fin.cast (walshFam_r_eq hl h).symm))
          (WordLay.μv i (z (enW P h Lr Lc Li Scc)))) * E) 1 [1] := by
  have h1 := records_wordNode (qW_ne_zero hl (Nat.lt_succ_of_le hh)) (wLay P hl h hh Lr Lc Li Scc)
    (wLay_OK P hl h hh Lr Lc Li Scc) i (loadValid_ldI P hl h hh Lr Lc Li Scc desc i) E
    (fun z k hz => (wdGood_iff z).1 (hE z k hz))
  rw [wordI_eq]
  refine h1.congr_out ?_
  have hF : (fun z : Bits (IW P h Lr Lc Li Scc) => modeOp (Walsh.walshUB (uB l h) (bB l h)
      (qW_ne_zero hl (Nat.lt_succ_of_le hh)) (tW l)
      (sdT P hl h Lr Lc Li desc i (z ∘ CallW.ro ∘ RoC.yr) (z ∘ CallW.ro ∘ RoC.yc)
        (z ∘ yiCh P h Lr Lc Li Scc)))
      (WordLay.μv i (z (wLay P hl h hh Lr Lc Li Scc).we))) = fun z =>
      modeOp (Walsh.walshUB (uB l h) (bB l h) (qW_ne_zero hl (Nat.lt_succ_of_le hh)) (tW l)
          (if z (waW P h Lr Lc Li Scc) = decide (i = 0) then
            (nodeD P h Lr Lc Li Scc desc z).1.1 ∘ Fin.cast (walshFam_r_eq hl h).symm
          else (nodeD P h Lr Lc Li Scc desc z).1.2 ∘ Fin.cast (walshFam_r_eq hl h).symm))
          (WordLay.μv i (z (enW P h Lr Lc Li Scc))) := by
    funext z
    rw [sdT_yiCh]
    rfl
  rw [hF]
  rfl

/-- **The first word of the node wrapper of an invocation.** On every input whose rows satisfy
`WdGood`, the word circuit of word `0` applies the first word `NodeLay.word₁` of the node wrapper
(`W` forward, `V` in the adjoint, for the seeds of the selected program `nodeD`), in one record
of weight one. -/
theorem records_wordI₁ (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) {Kc : Type}
    [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits (IW P h Lr Lc Li Scc)) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → WdGood P h Lr Lc Li Scc z) :
    RecordsAre (wordI P hl h hh Lr Lc Li Scc desc 0) E
      (blk (qN (nlI P h Lr Lc Li Scc).q4) ((nlI P h Lr Lc Li Scc).word₁
        (fun z => (walshFam l).V h (nodeD P h Lr Lc Li Scc desc z).1.1)
        (fun z => (walshFam l).V h (nodeD P h Lr Lc Li Scc desc z).1.2)) * E) 1 [1] := by
  have hR := records_wordI P hl h hh Lr Lc Li Scc desc 0 E hE
  have hF : (fun z : Bits (IW P h Lr Lc Li Scc) =>
      modeOp (Walsh.walshUB (uB l h) (bB l h) (qW_ne_zero hl (Nat.lt_succ_of_le hh)) (tW l)
          (if z (waW P h Lr Lc Li Scc) = decide ((0 : Fin 2) = 0) then
            (nodeD P h Lr Lc Li Scc desc z).1.1 ∘ Fin.cast (walshFam_r_eq hl h).symm
          else (nodeD P h Lr Lc Li Scc desc z).1.2 ∘ Fin.cast (walshFam_r_eq hl h).symm))
          (WordLay.μv 0 (z (enW P h Lr Lc Li Scc)))) = fun z =>
      modeOp (Walsh.walshUB (uB l h) (bB l h) (qW_ne_zero hl (Nat.lt_succ_of_le hh)) (tW l)
          (if z (waW P h Lr Lc Li Scc) then
            (nodeD P h Lr Lc Li Scc desc z).1.1 ∘ Fin.cast (walshFam_r_eq hl h).symm
          else (nodeD P h Lr Lc Li Scc desc z).1.2 ∘ Fin.cast (walshFam_r_eq hl h).symm))
          (WordLay.μv 0 (z (enW P h Lr Lc Li Scc))) := by
    funext z
    rfl
  rw [hF] at hR
  have e1 : (fun z => (walshFam l).V h (nodeD P h Lr Lc Li Scc desc z).1.1) = fun z =>
      liftOp (eWI hl h hh) (Walsh.walshUB (uB l h) (bB l h)
        (qW_ne_zero hl (Nat.lt_succ_of_le hh)) (tW l)
        ((nodeD P h Lr Lc Li Scc desc z).1.1 ∘ Fin.cast (walshFam_r_eq hl h).symm)) :=
    funext fun z => walshFam_V_eq hl hh _
  have e2 : (fun z => (walshFam l).V h (nodeD P h Lr Lc Li Scc desc z).1.2) = fun z =>
      liftOp (eWI hl h hh) (Walsh.walshUB (uB l h) (bB l h)
        (qW_ne_zero hl (Nat.lt_succ_of_le hh)) (tW l)
        ((nodeD P h Lr Lc Li Scc desc z).1.2 ∘ Fin.cast (walshFam_r_eq hl h).symm)) :=
    funext fun z => walshFam_V_eq hl hh _
  rw [e1, e2, blk_word₁_walsh _ _ _ (nlI_OK P h Lr Lc Li Scc)]
  exact hR

/-- **The second word of the node wrapper of an invocation.** On every input whose rows satisfy
`WdGood`, the word circuit of word `1` applies the second word `NodeLay.word₂` of the node wrapper
(`V†` forward, `W†` in the adjoint, for the seeds of the selected program `nodeD`), in one
record of weight one. -/
theorem records_wordI₂ (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) {Kc : Type}
    [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits (IW P h Lr Lc Li Scc)) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → WdGood P h Lr Lc Li Scc z) :
    RecordsAre (wordI P hl h hh Lr Lc Li Scc desc 1) E
      (blk (qN (nlI P h Lr Lc Li Scc).q4) ((nlI P h Lr Lc Li Scc).word₂
        (fun z => (walshFam l).V h (nodeD P h Lr Lc Li Scc desc z).1.1)
        (fun z => (walshFam l).V h (nodeD P h Lr Lc Li Scc desc z).1.2)) * E) 1 [1] := by
  have hR := records_wordI P hl h hh Lr Lc Li Scc desc 1 E hE
  have hF : (fun z : Bits (IW P h Lr Lc Li Scc) =>
      modeOp (Walsh.walshUB (uB l h) (bB l h) (qW_ne_zero hl (Nat.lt_succ_of_le hh)) (tW l)
          (if z (waW P h Lr Lc Li Scc) = decide ((1 : Fin 2) = 0) then
            (nodeD P h Lr Lc Li Scc desc z).1.1 ∘ Fin.cast (walshFam_r_eq hl h).symm
          else (nodeD P h Lr Lc Li Scc desc z).1.2 ∘ Fin.cast (walshFam_r_eq hl h).symm))
          (WordLay.μv 1 (z (enW P h Lr Lc Li Scc)))) = fun z =>
      modeOp (Walsh.walshUB (uB l h) (bB l h) (qW_ne_zero hl (Nat.lt_succ_of_le hh)) (tW l)
          (if z (waW P h Lr Lc Li Scc) then
            (nodeD P h Lr Lc Li Scc desc z).1.2 ∘ Fin.cast (walshFam_r_eq hl h).symm
          else (nodeD P h Lr Lc Li Scc desc z).1.1 ∘ Fin.cast (walshFam_r_eq hl h).symm))
          (WordLay.μv 1 (z (enW P h Lr Lc Li Scc))) := by
    funext z
    cases z (waW P h Lr Lc Li Scc) <;> rfl
  rw [hF] at hR
  have e1 : (fun z => (walshFam l).V h (nodeD P h Lr Lc Li Scc desc z).1.1) = fun z =>
      liftOp (eWI hl h hh) (Walsh.walshUB (uB l h) (bB l h)
        (qW_ne_zero hl (Nat.lt_succ_of_le hh)) (tW l)
        ((nodeD P h Lr Lc Li Scc desc z).1.1 ∘ Fin.cast (walshFam_r_eq hl h).symm)) :=
    funext fun z => walshFam_V_eq hl hh _
  have e2 : (fun z => (walshFam l).V h (nodeD P h Lr Lc Li Scc desc z).1.2) = fun z =>
      liftOp (eWI hl h hh) (Walsh.walshUB (uB l h) (bB l h)
        (qW_ne_zero hl (Nat.lt_succ_of_le hh)) (tW l)
        ((nodeD P h Lr Lc Li Scc desc z).1.2 ∘ Fin.cast (walshFam_r_eq hl h).symm)) :=
    funext fun z => walshFam_V_eq hl hh _
  rw [e1, e2, blk_word₂_walsh _ _ _ (nlI_OK P h Lr Lc Li Scc)]
  exact hR

/-- **The word circuits have no `T` or `T†` gates**: the seed loads are classical, the copies of
the enable are CNOT gates and the coherent circuit of the word (A4) has no `T` gates. -/
theorem noT_wordI (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2) :
    (wordI P hl h hh Lr Lc Li Scc desc i).NoT := by
  rw [wordI_eq]
  apply Circ.noT_ofList
  intro g hg
  simp only [WordLay.wordG, List.mem_append, List.mem_singleton, List.mem_map] at hg
  rcases hg with (((hg | rfl) | ⟨g', hg', rfl⟩) | rfl) | hg
  · exact (Ext.extRead_classical _ _ _ _ _ _ g hg).noT
  · trivial
  · exact (Walsh.WG.fullW_noT _ _ _ _ g' hg').map _
  · trivial
  · exact (Ext.extRead_classical _ _ _ _ _ _ g hg).noT

/-- The word circuits rewritten in the elementary gate set (`Circ.legal`, with the same records,
`RecordsAre.legal_iff`) are elementary. -/
theorem elem_legal_wordI (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2) :
    (Circ.legal (wordI P hl h hh Lr Lc Li Scc desc i)).Elem :=
  Circ.elem_legal (noT_wordI P hl h hh Lr Lc Li Scc desc i)

end Records

end Level

end Graded
