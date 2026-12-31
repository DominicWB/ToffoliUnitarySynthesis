import GradedSynthesis.Level.Inv
import GradedSynthesis.Level.ERootCnt
import GradedSynthesis.Level.Word

/-!
# The root of the recursion: the coherent selection among complete programs (Section 7.5)

The selection of Proposition 3.1 among `2^{L_r + L_c}` complete programs is one call at the
root height `h` whose outer label is the external label `y = (i, j)`: the row `i` (the first
`L_r` bits) and the column `j` (the last `L_c` bits), with an empty internal label. Around the
call (Section 7.5):

1. the row and column parts are decoded into the one-hot row indicators `R a = [i = a]` and
   column indicators `C c = [j = c]` (`Circ.decoder`), and the combined indicators
   `g (a, b) = [i = a][y_int = b]` of Eq. (220) are copied from the row indicators (the internal
   label is empty, so `[y_int = b] = 1`);
2. the root phase state `|φ_{F i j}⟩` is prepared on the call's clean resource register by the
   block matrix of Eq. (219) (`Ext.rootPrep`), for the matrices `F a c = Ψ` of the program of the
   label `(a, c)`;
3. the call consumes it and applies the selected program in the mode of the mode wires;
4. the indicators are erased by the reversed decoders.

Main results:

* `place`, `place_injective`: the placement of the wires of a root call on the wires
  `PW ⊕ TW` of the root (persistent: mode wires, external label, program wires; temporaries:
  indicators, read scratch, inner label, resource registers, scratch and the root registers).
* `listFn_decs`: the indicator circuit.
* `liftOp_pendAll`, `liftOp_callOp`: the placed pending input of the root call is the phase state
  prepared by Eq. (219), and its placed selected operator is the coherent selection with modes on
  the persistent wires of the root.
* `rootCirc`, `records_rootCirc`, `implements_rootCirc`: **the root circuit implements the
  coherent selection with modes** `modeSelect (fun y => decU hl h (xs y))` on the clean embedding
  of its temporaries, with the record weights of the call.
* `tofCount_rootCirc`, `opCount_rootCirc`, `opCount_prep_le`, `card_AW`: its Toffolis
  (`2 (2^{L_r} − 1 + 2^{L_c} − 1) + 2 (2^{L_r} w + 2^{L_c} w)` beyond the call), its operations
  and its wires (`2^{L_r} w + 2^{L_c} w + 1` beyond those of the call).
* `rootSel`, `rootSel_spec`: **the root of the recursion**: the legalised root circuit with its
  temporaries numbered, on `(Fin 2 ⊕ (Fin (L_r + L_c) ⊕ CXh l h)) ⊕ Fin t`, is elementary and
  implements the coherent selection with modes, with these counts.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Level

namespace RtSel

open Prog Round Colour

/-! ### The wires of the root -/

/-- The persistent wires of the root: two mode wires, the external label of `L` bits and the
persistent wires of a program at height `h`. -/
abbrev PW (l h L : ℕ) : Type := Fin 2 ⊕ (Fin L ⊕ CXh l h)

/-- The read-only wires of a root call other than its outer label: row, column and combined
indicators (the internal label is empty), the words, the target word and the auxiliary wire of
its reads. -/
abbrev RoX (Lr Lc Kr : ℕ) : Type :=
  (Bits (Fin Lr) ⊕ (Bits (Fin Lc) ⊕ (Bits (Fin Lr) × Bits (Fin 0)))) ⊕
    ((Bits (Fin Lc) × Fin Kr) ⊕ (Fin Kr ⊕ Unit))

/-- The registers of the root phase preparation (Eq. (219)): row copies `a_l = [i = l] a`, column
copies `b_h = [j = h] b`, and the auxiliary wire of the linear map. -/
abbrev RR (Lr Lc w : ℕ) : Type := (Bits (Fin Lr) × Fin w) ⊕ ((Bits (Fin Lc) × Fin w) ⊕ Unit)

/-- **The temporaries of the root**: the read-only wires of the call other than the label, its
inner label, its resource registers and scratch, and the root registers. -/
abbrev TW {l : ℕ} (P : Plan l) (h Lr Lc : ℕ) (Sc : Type) : Type :=
  (RoX Lr Lc (P.kr h) ⊕ Fin (P.Lin h)) ⊕
    (((Fin (nbOf h) × Fin (P.wid h + P.wid h)) ⊕ Sc) ⊕ RR Lr Lc (P.wid h))

/-- **All wires of the root**: persistent wires, then temporaries. -/
abbrev AW {l : ℕ} (P : Plan l) (h Lr Lc : ℕ) (Sc : Type) : Type :=
  PW l h (Lr + Lc) ⊕ TW P h Lr Lc Sc

section Place

variable {l : ℕ} (P : Plan l) (h Lr Lc : ℕ) (Sc : Type)

/-- **The placement of the wires of a root call**: the row and column parts of its outer label on
the external label (row first), its mode wires and persistent wires on those of the root, and all
its other wires on temporaries. The internal part of the outer label is empty. -/
def place : P.CW h Lr Lc 0 Sc → AW P h Lr Lc Sc
  | .inl (.inl (.inl (.inl i))) => .inl (.inr (.inl (Fin.castAdd Lc i)))
  | .inl (.inl (.inl (.inr (.inl i)))) => .inl (.inr (.inl (Fin.natAdd Lr i)))
  | .inl (.inl (.inl (.inr (.inr i)))) => i.elim0
  | .inl (.inl (.inr r)) => .inr (.inl (.inl r))
  | .inl (.inr i) => .inr (.inl (.inr i))
  | .inr (.inl i) => .inl (.inl i)
  | .inr (.inr (.inl x)) => .inl (.inr (.inr x))
  | .inr (.inr (.inr r)) => .inr (.inr (.inl r))

/-- Distinct wires of the root call are placed on distinct wires of the root. -/
lemma place_injective : Function.Injective (place P h Lr Lc Sc) := by
  rintro ((((i | i | i) | r) | i) | (i | x | r)) ((((j | j | j) | s) | j) | (j | y | s)) hab <;>
    first
    | exact i.elim0
    | exact j.elim0
    | (simp only [place, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hab)
  all_goals first
    | (subst hab; rfl)
    | (simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hab
       first | omega | (congr 5; exact Fin.ext (by omega)))

/-- The external label wires of the root. -/
def labW (i : Fin (Lr + Lc)) : AW P h Lr Lc Sc := .inl (.inr (.inl i))

/-- The mode wires of the root. -/
def mdW (i : Fin 2) : AW P h Lr Lc Sc := .inl (.inl i)

/-- The register of the root's first resource. -/
def b0 : Fin (nbOf h) := ⟨0, nbOf_pos h⟩

/-- The row copies of the root preparation. -/
def cpA (p : Bits (Fin Lr) × Fin (P.wid h)) : AW P h Lr Lc Sc := .inr (.inr (.inr (.inl p)))

/-- The column copies of the root preparation. -/
def cpB (q : Bits (Fin Lc) × Fin (P.wid h)) : AW P h Lr Lc Sc :=
  .inr (.inr (.inr (.inr (.inl q))))

/-- The auxiliary wire of the root preparation. -/
def auxW : AW P h Lr Lc Sc := .inr (.inr (.inr (.inr (.inr ()))))

@[simp] lemma place_yr (i : Fin Lr) :
    place P h Lr Lc Sc (CallW.ro (RoC.yr i)) = labW P h Lr Lc Sc (Fin.castAdd Lc i) := rfl
@[simp] lemma place_yc (i : Fin Lc) :
    place P h Lr Lc Sc (CallW.ro (RoC.yc i)) = labW P h Lr Lc Sc (Fin.natAdd Lr i) := rfl
@[simp] lemma place_iR (a : Bits (Fin Lr)) :
    place P h Lr Lc Sc (CallW.ro (RoC.iR a)) = .inr (.inl (.inl (.inl (.inl a)))) := rfl
@[simp] lemma place_iC (c : Bits (Fin Lc)) :
    place P h Lr Lc Sc (CallW.ro (RoC.iC c)) = .inr (.inl (.inl (.inl (.inr (.inl c))))) := rfl
@[simp] lemma place_iG (p : Bits (Fin Lr) × Bits (Fin 0)) :
    place P h Lr Lc Sc (CallW.ro (RoC.iG p)) = .inr (.inl (.inl (.inl (.inr (.inr p))))) := rfl
@[simp] lemma place_wd (ck : Bits (Fin Lc) × Fin (P.kr h)) :
    place P h Lr Lc Sc (CallW.ro (RoC.wd ck)) = .inr (.inl (.inl (.inr (.inl ck)))) := rfl
@[simp] lemma place_tw (k : Fin (P.kr h)) :
    place P h Lr Lc Sc (CallW.ro (RoC.tw k)) = .inr (.inl (.inl (.inr (.inr (.inl k))))) := rfl
@[simp] lemma place_ax :
    place P h Lr Lc Sc (CallW.ro RoC.ax) = .inr (.inl (.inl (.inr (.inr (.inr ()))))) := rfl
@[simp] lemma place_res (b : Fin (nbOf h)) (i : Fin (P.wid h + P.wid h)) :
    place P h Lr Lc Sc (CallW.res b i) = .inr (.inr (.inl (.inl (b, i)))) := rfl
@[simp] lemma place_sc (s : Sc) :
    place P h Lr Lc Sc (CallW.sc s) = .inr (.inr (.inl (.inr s))) := rfl
@[simp] lemma place_md (i : Fin 2) :
    place P h Lr Lc Sc (CallW.md i) = mdW P h Lr Lc Sc i := rfl
@[simp] lemma place_per (x : CXh l h) :
    place P h Lr Lc Sc (CallW.per x) = .inl (.inr (.inr x)) := rfl

end Place

/-! ### The indicators of the external label -/

section Decs

variable {l : ℕ} (P : Plan l) (h Lr Lc : ℕ) (Sc : Type) [Fintype Sc] [DecidableEq Sc]

/-- **The indicators of the external label**: the one-hot decoders of the row part and of the
column part into the row and column indicators, then the combined indicators
`g (a, b) = [i = a][y_int = b]` of Eq. (220) as CNOT copies of the row indicators (the internal
label `y_int` is empty). -/
noncomputable def decs : List (Gate (AW P h Lr Lc Sc)) :=
  Circ.decoder Lr (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yr)
      (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.iR) ++
    Circ.decoder Lc (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yc)
      (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.iC) ++
    ((Ext.univL (Bits (Fin Lr) × Bits (Fin 0))).map fun p =>
      (place P h Lr Lc Sc (CallW.ro (RoC.iR p.1)), place P h Lr Lc Sc (CallW.ro (RoC.iG p)))).map
      Circ.cnotOf

/-- The indicator circuit is classical (`X`, CNOT and Toffoli gates). -/
lemma decs_classical : ∀ g ∈ decs P h Lr Lc Sc, Circ.Classical g := by
  intro g hg
  simp only [decs, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact Circ.decoder_classical _ _ _ g hg
  · exact Circ.decoder_classical _ _ _ g hg
  · exact Circ.cnotLayer_classical _ g hg

/-- **The indicator circuit.** On clean indicators, `decs` writes the row indicators
`R a = [i = a]`, the column indicators `C c = [j = c]` and the combined indicators
`g (a, b) = [i = a]`, and changes no other wire. -/
lemma listFn_decs (z : Bits (AW P h Lr Lc Sc))
    (hR : ∀ a, z (place P h Lr Lc Sc (CallW.ro (RoC.iR a))) = false)
    (hC : ∀ c, z (place P h Lr Lc Sc (CallW.ro (RoC.iC c))) = false)
    (hG : ∀ p, z (place P h Lr Lc Sc (CallW.ro (RoC.iG p))) = false) :
    (∀ a, Circ.listFn (decs P h Lr Lc Sc) z (place P h Lr Lc Sc (CallW.ro (RoC.iR a))) =
        decide (z ∘ (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yr) = a)) ∧
      (∀ c, Circ.listFn (decs P h Lr Lc Sc) z (place P h Lr Lc Sc (CallW.ro (RoC.iC c))) =
        decide (z ∘ (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yc) = c)) ∧
      (∀ p, Circ.listFn (decs P h Lr Lc Sc) z (place P h Lr Lc Sc (CallW.ro (RoC.iG p))) =
        decide (z ∘ (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yr) = p.1)) ∧
      ∀ v, (∀ a, place P h Lr Lc Sc (CallW.ro (RoC.iR a)) ≠ v) →
        (∀ c, place P h Lr Lc Sc (CallW.ro (RoC.iC c)) ≠ v) →
        (∀ p, place P h Lr Lc Sc (CallW.ro (RoC.iG p)) ≠ v) →
        Circ.listFn (decs P h Lr Lc Sc) z v = z v := by
  set pl := place P h Lr Lc Sc with hpl
  -- the first decoder
  obtain ⟨d1, d1o⟩ := Circ.listFn_decoder Lr (pl ∘ CallW.ro ∘ RoC.yr) (pl ∘ CallW.ro ∘ RoC.iR)
    (fun a b e => by simpa [hpl] using e) (fun i a => by simp [hpl, labW]) z hR
  set z₁ := Circ.listFn (Circ.decoder Lr (pl ∘ CallW.ro ∘ RoC.yr) (pl ∘ CallW.ro ∘ RoC.iR)) z
    with hz₁
  have hC₁ : ∀ c, z₁ (pl (CallW.ro (RoC.iC c))) = false := fun c => by
    rw [d1o _ (fun a => by simp [hpl])]; exact hC c
  obtain ⟨d2, d2o⟩ := Circ.listFn_decoder Lc (pl ∘ CallW.ro ∘ RoC.yc) (pl ∘ CallW.ro ∘ RoC.iC)
    (fun a b e => by simpa [hpl] using e) (fun i a => by simp [hpl, labW]) z₁ hC₁
  set z₂ := Circ.listFn (Circ.decoder Lc (pl ∘ CallW.ro ∘ RoC.yc) (pl ∘ CallW.ro ∘ RoC.iC)) z₁
    with hz₂
  set ps : List (AW P h Lr Lc Sc × AW P h Lr Lc Sc) :=
    (Ext.univL (Bits (Fin Lr) × Bits (Fin 0))).map fun p =>
      (pl (CallW.ro (RoC.iR p.1)), pl (CallW.ro (RoC.iG p))) with hps
  have hct : ∀ p ∈ ps, ∀ q ∈ ps, p.1 ≠ q.2 := by
    intro p hp q hq
    simp only [hps, List.mem_map] at hp hq
    obtain ⟨a, -, rfl⟩ := hp
    obtain ⟨b, -, rfl⟩ := hq
    simp [hpl]
  have hnd : (ps.map Prod.snd).Nodup := by
    rw [hps, List.map_map]
    exact (Ext.nodup_univL _).map (fun a b e => by simpa [hpl] using e)
  have h3 := Circ.listFn_cnotLayer ps hct hnd z₂
  have hfn : Circ.listFn (decs P h Lr Lc Sc) z = Circ.cxApply ps z₂ := by
    rw [← h3]
    simp only [decs, Circ.listFn_append, Function.comp_apply]
    rfl
  -- values after the two decoders
  have eyr : z₂ ∘ (pl ∘ CallW.ro ∘ RoC.yr) = z ∘ (pl ∘ CallW.ro ∘ RoC.yr) := by
    funext i
    simp only [Function.comp_apply]
    rw [d2o _ (fun c => by simp [hpl, labW]), d1o _ (fun a => by simp [hpl, labW])]
  have eyc : z₁ ∘ (pl ∘ CallW.ro ∘ RoC.yc) = z ∘ (pl ∘ CallW.ro ∘ RoC.yc) := by
    funext i
    simp only [Function.comp_apply]
    rw [d1o _ (fun a => by simp [hpl, labW])]
  have tR : ∀ a, z₂ (pl (CallW.ro (RoC.iR a))) = decide (z ∘ (pl ∘ CallW.ro ∘ RoC.yr) = a) :=
    fun a => by rw [d2o _ (fun c => by simp [hpl])]; exact d1 a
  have tC : ∀ c, z₂ (pl (CallW.ro (RoC.iC c))) = decide (z ∘ (pl ∘ CallW.ro ∘ RoC.yc) = c) :=
    fun c => by rw [← eyc]; exact d2 c
  have tG : ∀ p, z₂ (pl (CallW.ro (RoC.iG p))) = false := fun p => by
    rw [d2o _ (fun c => by simp [hpl]), d1o _ (fun a => by simp [hpl])]; exact hG p
  have hnt : ∀ v, (∀ p, pl (CallW.ro (RoC.iG p)) ≠ v) → Circ.cxApply ps z₂ v = z₂ v := by
    intro v hv
    apply Circ.cxApply_of_not_target
    intro q hq
    simp only [hps, List.mem_map] at hq
    obtain ⟨p, -, rfl⟩ := hq
    exact hv p
  refine ⟨fun a => ?_, fun c => ?_, fun p => ?_, fun v hvR hvC hvG => ?_⟩
  · rw [hfn, hnt _ (fun p => by simp [hpl]), tR]
  · rw [hfn, hnt _ (fun p => by simp [hpl]), tC]
  · rw [hfn]
    have := Circ.cxApply_of_target ps z₂ (pl (CallW.ro (RoC.iR p.1)), pl (CallW.ro (RoC.iG p)))
      (List.mem_map.2 ⟨p, Ext.mem_univL p, rfl⟩) hnd
    simp only at this
    rw [this, tG, tR, Bool.false_xor]
  · rw [hfn, hnt v hvG, d2o v hvC, d1o v hvR]

end Decs

/-! ### Pending inputs, modes and selections -/

section General

/-- With one resource register, the pending inputs are the pending input of that register. -/
lemma pendAll_eq_pendOf {ι : Type} [Fintype ι] [DecidableEq ι] {Lo nb w : ℕ} (hnb : nb = 1)
    (lab : Fin Lo → ι) (res : Fin nb → Fin (w + w) → ι)
    (F : Fin nb → Bits (Fin Lo) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin nb) :
    pendAll lab res F = pendOf lab (res b) (F b) := by
  subst hnb
  obtain rfl : b = 0 := Fin.fin_one_eq_zero b
  simp [pendAll, List.finRange_succ]

/-- A lifted pending input is the pending input on the placed wires. -/
lemma liftOp_pendOf {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {f : ι → κ} (hf : Function.Injective f) {Lo w : ℕ} (lab : Fin Lo → ι)
    (res : Fin (w + w) → ι) (F : Bits (Fin Lo) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    liftOp f (pendOf lab res F) = pendOf (f ∘ lab) (f ∘ res) F := by
  unfold pendOf
  rw [liftOp_mul hf, liftOp_selQ hf, liftOp_hReg hf]

/-- **The coherent selection with modes is register-local** on the target wires, with the modes
and the label as controls. -/
lemma modeSelect_eq_blk {L : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (W : Bits (Fin L) → Op R) :
    modeSelect W = blk (Sum.inr ∘ Sum.inr : R → Fin 2 ⊕ (Fin L ⊕ R))
      (fun y => modeOp (W (y ∘ Sum.inr ∘ Sum.inl)) (y ∘ Sum.inl)) := by
  rw [Walsh.modeSelect_eq_msBlk, msBlk_eq_blk]

end General

section Circuit

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc : ℕ) (Sc : Type)
  [Fintype Sc] [DecidableEq Sc]

/-- **The programs selected at the root**: the outer label of the root call is the external
label `(row, column)`; its internal label is empty and its inner label is ignored. -/
def rootDesc (xs : Bits (Fin (Lr + Lc)) → FDesc F h) : P.DescF (F := F) h Lr Lc 0 :=
  fun r c _ _ => xs (Fin.append r c)

/-- **The matrices of the root phase states** as functions of the row and the column: the
matrix `Ψ` of the call at the outer label `(row, column)` (Eq. (219)). -/
noncomputable def rootFm (desc : P.DescF (F := F) h Lr Lc 0) :
    Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin (P.wid h)) (Fin (P.wid h)) (ZMod 2) :=
  fun r c => P.callF hl desc (b0 h) (RoC.joinL r c fun i => i.elim0)

/-- **The root phase preparation** (Eq. (219)) on the wires of the root: controlled copies of the
resource into the row and column copies, the block phase of the matrices `rootFm`, the copies
undone. -/
noncomputable def prep (desc : P.DescF (F := F) h Lr Lc 0) : List (Gate (AW P h Lr Lc Sc)) :=
  Ext.rootPrep (rootFm P hl h Lr Lc desc) (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.iR)
    (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.iC) (place P h Lr Lc Sc ∘ CallW.res (b0 h))
    (cpA P h Lr Lc Sc) (cpB P h Lr Lc Sc) (auxW P h Lr Lc Sc)

/-- **The root circuit**: the indicators of the external label, the root phase preparation, the
root call, and the indicators erased. -/
noncomputable def rootCirc (desc : P.DescF (F := F) h Lr Lc 0) (c : Circ (P.CW h Lr Lc 0 Sc)) :
    Circ (AW P h Lr Lc Sc) :=
  (Circ.ofList (decs P h Lr Lc Sc ++ prep P hl h Lr Lc Sc desc)).seq
    ((c.map (place P h Lr Lc Sc)).seq (Circ.ofList (decs P h Lr Lc Sc).reverse))

/-- The wire conditions of the root preparation hold for the root's registers. -/
lemma rootOK :
    Ext.RootOK (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yr) (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yc)
      (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.iR) (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.iC)
      (place P h Lr Lc Sc ∘ CallW.res (b0 h)) (cpA P h Lr Lc Sc) (cpB P h Lr Lc Sc)
      (auxW P h Lr Lc Sc) where
  A_inj := fun a b e => by simpa [cpA] using e
  B_inj := fun a b e => by simpa [cpB] using e
  yr_res := fun i k => by simp [labW]
  yc_res := fun i k => by simp [labW]
  R_res := fun a k => by simp
  C_res := fun a k => by simp
  A_res := fun p k => by simp [cpA]
  B_res := fun q k => by simp [cpB]
  aux_res := fun k => by simp [auxW]
  R_A := fun a p => by simp [cpA]
  C_A := fun a p => by simp [cpA]
  C_B := fun a p => by simp [cpB]
  A_B := fun p q => by simp [cpA, cpB]
  A_aux := fun p => by simp [cpA, auxW]
  B_aux := fun q => by simp [cpB, auxW]

/-- The condition of the records of a call on its wires. -/
def CallCond (u : Bits (P.CW h Lr Lc 0 Sc)) : Prop :=
  RoC.Good (u ∘ CallW.ro) ∧ (∀ b i, u (CallW.res b i) = false) ∧ ∀ s, u (CallW.sc s) = false

/-- **After the indicators**, every input with clean temporaries satisfies the conditions of the
call (on its placed wires) and of the root preparation. -/
lemma good_decs (z₀ : Bits (AW P h Lr Lc Sc)) (hz₀ : ∀ t, z₀ (Sum.inr t) = false) :
    CallCond P h Lr Lc Sc (Circ.listFn (decs P h Lr Lc Sc) z₀ ∘ place P h Lr Lc Sc) ∧
      Ext.RootGood (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yr)
        (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yc) (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.iR)
        (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.iC) (cpA P h Lr Lc Sc) (cpB P h Lr Lc Sc)
        (auxW P h Lr Lc Sc) (Circ.listFn (decs P h Lr Lc Sc) z₀) := by
  obtain ⟨d1, d2, d3, d4⟩ := listFn_decs P h Lr Lc Sc z₀ (fun a => hz₀ _) (fun c => hz₀ _)
    (fun p => hz₀ _)
  set z := Circ.listFn (decs P h Lr Lc Sc) z₀ with hz
  -- wires off the indicators
  have off : ∀ t, (∀ a, place P h Lr Lc Sc (CallW.ro (RoC.iR a)) ≠ Sum.inr t) →
      (∀ c, place P h Lr Lc Sc (CallW.ro (RoC.iC c)) ≠ Sum.inr t) →
      (∀ p, place P h Lr Lc Sc (CallW.ro (RoC.iG p)) ≠ Sum.inr t) → z (Sum.inr t) = false :=
    fun t h1 h2 h3 => by rw [d4 _ h1 h2 h3]; exact hz₀ t
  have eyr : z ∘ (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yr) =
      z₀ ∘ (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yr) :=
    funext fun i => d4 _ (fun a => by simp [labW]) (fun c => by simp [labW])
      (fun p => by simp [labW])
  have eyc : z ∘ (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yc) =
      z₀ ∘ (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yc) :=
    funext fun i => d4 _ (fun a => by simp [labW]) (fun c => by simp [labW])
      (fun p => by simp [labW])
  refine ⟨⟨⟨fun a => ?_, fun c => ?_, fun a b => ?_, fun ck => ?_, fun k => ?_, ?_⟩,
    fun b i => ?_, fun s => ?_⟩, fun a => ?_, fun c => ?_, fun p => ?_, fun q => ?_, ?_⟩
  · show z (place P h Lr Lc Sc (CallW.ro (RoC.iR a))) =
      decide (z ∘ (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yr) = a)
    rw [eyr]; exact d1 a
  · show z (place P h Lr Lc Sc (CallW.ro (RoC.iC c))) =
      decide (z ∘ (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yc) = c)
    rw [eyc]; exact d2 c
  · show z (place P h Lr Lc Sc (CallW.ro (RoC.iG (a, b)))) =
      (decide (z ∘ (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yr) = a) &&
        decide (z ∘ (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yi) = b))
    have hb : z ∘ (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yi) = b := funext fun i => i.elim0
    rw [eyr, hb, d3 (a, b)]
    simp
  · exact off _ (fun a => by simp) (fun c => by simp) (fun p => by simp)
  · exact off _ (fun a => by simp) (fun c => by simp) (fun p => by simp)
  · exact off _ (fun a => by simp) (fun c => by simp) (fun p => by simp)
  · exact off _ (fun a => by simp) (fun c => by simp) (fun p => by simp)
  · exact off _ (fun a => by simp) (fun c => by simp) (fun p => by simp)
  · rw [eyr]; exact d1 a
  · rw [eyc]; exact d2 c
  · exact off _ (fun a => by simp) (fun c => by simp) (fun p => by simp)
  · exact off _ (fun a => by simp) (fun c => by simp) (fun p => by simp)
  · exact off _ (fun a => by simp) (fun c => by simp) (fun p => by simp)

/-- The indicator circuit acts only on the external label and on temporaries. -/
lemma frame_decs : Circ.Frame (decs P h Lr Lc Sc)
    (fun w => (∃ i, labW P h Lr Lc Sc i = w) ∨ ∃ t, Sum.inr t = w) := by
  refine Circ.Frame.append (Circ.Frame.append ?_ ?_) ?_
  · refine (Circ.decoder_frame _ _ _).mono fun w hw => ?_
    rcases hw with ⟨i, rfl⟩ | ⟨a, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · refine (Circ.decoder_frame _ _ _).mono fun w hw => ?_
    rcases hw with ⟨i, rfl⟩ | ⟨a, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · intro g hg w hw
    simp only [List.mem_map] at hg
    obtain ⟨_, ⟨p, -, rfl⟩, rfl⟩ := hg
    simp only [Circ.cnotOf, Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

/-- The indicator circuit writes only temporaries. -/
lemma targets_decs : ∀ g ∈ decs P h Lr Lc Sc, ∀ w ∈ g.targets, ∃ t, Sum.inr t = w := by
  intro g hg w hw
  simp only [decs, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · obtain ⟨a, rfl⟩ := Circ.decoder_targets _ _ _ g hg w hw
    exact ⟨_, rfl⟩
  · obtain ⟨a, rfl⟩ := Circ.decoder_targets _ _ _ g hg w hw
    exact ⟨_, rfl⟩
  · simp only [List.mem_map] at hg
    obtain ⟨_, ⟨p, -, rfl⟩, rfl⟩ := hg
    simp only [Circ.cnotOf, Gate.targets, List.mem_singleton] at hw
    exact ⟨_, hw.symm⟩

/-- The indicator circuit keeps the persistent wires. -/
lemma listFn_decs_inl (z : Bits (AW P h Lr Lc Sc)) :
    Circ.listFn (decs P h Lr Lc Sc) z ∘ Sum.inl = z ∘ Sum.inl := by
  funext p
  exact Circ.listFn_apply_of_not_target z _ fun g hg hw => by
    obtain ⟨t, ht⟩ := targets_decs P h Lr Lc Sc g hg _ hw
    cases ht

/-- The outer label of the root call is the external label. -/
lemma place_labO (k : Fin (Lr + Lc + 0)) :
    place P h Lr Lc Sc (CallW.ro (RoC.labO k)) = labW P h Lr Lc Sc k := by
  refine Fin.addCases (fun k' => ?_) (fun k' => k'.elim0) k
  refine Fin.addCases (fun k'' => ?_) (fun k'' => ?_) k'
  · simp only [RoC.labO, RoC.eLab, Function.comp_apply, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl]
    rfl
  · simp only [RoC.labO, RoC.eLab, Function.comp_apply, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
      Sum.map_inl]
    rfl

/-- The row and column wires of the root call, concatenated, are the external label. -/
lemma append_yr_yc :
    Fin.append (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yr) (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yc) =
      labW P h Lr Lc Sc :=
  Fin.append_castAdd_natAdd (f := labW P h Lr Lc Sc)

/-- An outer label with empty internal part is the concatenation of its row and column parts. -/
lemma joinL_root (y : Bits (Fin (Lr + Lc + 0))) :
    RoC.joinL (y ∘ Fin.castAdd Lc) (y ∘ Fin.natAdd Lr) (fun i => i.elim0) = y := by
  funext k
  refine Fin.addCases (fun k' => ?_) (fun k' => k'.elim0) k
  rw [RoC.joinL, Fin.append_left]
  refine Fin.addCases (fun k'' => ?_) (fun k'' => ?_) k'
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

/-- **The placed pending input of the root call** is the pending input prepared by the root
preparation: the phase state of `rootFm` selected by the external label. -/
lemma liftOp_pendAll (hnb : nbOf h = 1) (desc : P.DescF (F := F) h Lr Lc 0) :
    liftOp (place P h Lr Lc Sc)
        (pendAll (CallW.ro ∘ RoC.labO) CallW.res (P.callF hl desc) : Op (P.CW h Lr Lc 0 Sc)) =
      pendOf (Fin.append (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yr)
          (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yc))
        (place P h Lr Lc Sc ∘ CallW.res (b0 h))
        (fun y => rootFm P hl h Lr Lc desc (y ∘ Fin.castAdd Lc) (y ∘ Fin.natAdd Lr)) := by
  rw [pendAll_eq_pendOf hnb _ _ _ (b0 h), liftOp_pendOf (place_injective P h Lr Lc Sc),
    append_yr_yc]
  have e1 : place P h Lr Lc Sc ∘ (CallW.ro ∘ RoC.labO) = labW P h Lr Lc Sc :=
    funext fun k => place_labO P h Lr Lc Sc k
  have e2 : P.callF hl desc (b0 h) =
      fun y => rootFm P hl h Lr Lc desc (y ∘ Fin.castAdd Lc) (y ∘ Fin.natAdd Lr) := by
    funext y
    rw [rootFm, joinL_root]
  rw [e1, e2]

/-- **The placed selected operator of the root call** is the coherent selection with modes of
the programs of the external label, on the persistent wires of the root. -/
lemma liftOp_callOp (xs : Bits (Fin (Lr + Lc)) → FDesc F h) :
    liftOp (place P h Lr Lc Sc)
        (callOp (P.callUd hl (rootDesc P h Lr Lc xs)) : Op (P.CW h Lr Lc 0 Sc)) =
      liftOp (Sum.inl : PW l h (Lr + Lc) → AW P h Lr Lc Sc)
        (modeSelect fun y => decU hl h (xs y)) := by
  rw [callOp, liftOp_blk (place_injective P h Lr Lc Sc), modeSelect_eq_blk,
    liftOp_blk Sum.inl_injective]
  have e1 : place P h Lr Lc Sc ∘ CallW.per =
      (Sum.inl : PW l h (Lr + Lc) → AW P h Lr Lc Sc) ∘ (Sum.inr ∘ Sum.inr) := rfl
  rw [e1]
  congr 1
  funext z
  have e2 : Fin.append (z ∘ (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yr))
      (z ∘ (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yc)) = z ∘ labW P h Lr Lc Sc :=
    Fin.append_castAdd_natAdd (f := z ∘ labW P h Lr Lc Sc)
  show modeOp (decU hl h (xs (Fin.append (z ∘ (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yr))
      (z ∘ (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yc))))) _ = _
  rw [e2]
  rfl

/-- **The records of the root circuit** (Section 7.5): every record of the root call, preceded by
the indicators and the root preparation and followed by the erasure of the indicators, maps the
clean embedding of the root's temporaries to its weight times the coherent selection with modes
of the programs `xs y` of the external label `y`. -/
theorem records_rootCirc (hnb : nbOf h = 1) (xs : Bits (Fin (Lr + Lc)) → FDesc F h)
    (c : Circ (P.CW h Lr Lc 0 Sc)) {γ : List ℝ}
    (hc : P.CallRec hl (rootDesc P h Lr Lc xs) c γ) :
    RecordsAre (rootCirc P hl h Lr Lc Sc (rootDesc P h Lr Lc xs) c)
      (cleanEmb (PW l h (Lr + Lc)) (TW P h Lr Lc Sc))
      (cleanEmb (PW l h (Lr + Lc)) (TW P h Lr Lc Sc))
      (modeSelect fun y => decU hl h (xs y)) γ := by
  set E := cleanEmb (PW l h (Lr + Lc)) (TW P h Lr Lc Sc) with hE
  have hE' : E = bemb (zeroExt Sum.inl) := cleanEmb_eq _ _
  set X := Circ.listOp (decs P h Lr Lc Sc) * E with hX
  have hXm : X = mono (fun k => Circ.listFn (decs P h Lr Lc Sc) (zeroExt Sum.inl k))
      (fun _ => 1) := by
    rw [hX, hE', Circ.listOp_classical _ (decs_classical P h Lr Lc Sc), bemb, mono_mul_mono]
    simp only [mul_one]
    rfl
  have hrows : ∀ z k, X z k ≠ 0 → z = Circ.listFn (decs P h Lr Lc Sc) (zeroExt Sum.inl k) := by
    intro z k hz
    rw [hXm, mono_apply] at hz
    by_contra hne
    exact hz (if_neg hne)
  have hz₀ : ∀ (k : Bits (PW l h (Lr + Lc))) (t : TW P h Lr Lc Sc),
      zeroExt Sum.inl k (Sum.inr t) = false := fun k t =>
    zeroExt_apply_of_not_mem _ _ (by rintro ⟨a, ha⟩; cases ha)
  have hgood := fun k => good_decs P h Lr Lc Sc (zeroExt Sum.inl k) (hz₀ k)
  -- the root call on its placed wires
  have h1 := RecordsAre.map_of (place_injective P h Lr Lc Sc) (P := CallCond P h Lr Lc Sc)
    (fun E' hE'' => hc E' hE'') X (fun z k hz => by rw [hrows z k hz]; exact (hgood k).1)
  have h2 := Parity.RecordsAre.seq_ofList (gs := (decs P h Lr Lc Sc).reverse) h1
  apply RecordsAre.ofList_seq
  refine (h2.congr_in ?_).congr_out ?_
  · -- the indicators and the root preparation give the pending input of the call
    rw [liftOp_pendAll P hl h Lr Lc Sc hnb, Circ.listOp_append, Matrix.mul_assoc, ← hX, prep]
    exact (Ext.rootPrep_pend (rootOK P h Lr Lc Sc) _ X
      (fun z k hz => by rw [hrows z k hz]; exact (hgood k).2)).symm
  · -- the selected operator commutes with the indicators, which are then erased
    rw [Matrix.mul_one, liftOp_callOp P hl h Lr Lc Sc xs, hX,
      Circ.listOp_classical _ (decs_classical P h Lr Lc Sc)]
    have hqi : Function.Injective
        ((Sum.inl : PW l h (Lr + Lc) → AW P h Lr Lc Sc) ∘ (Sum.inr ∘ Sum.inr)) :=
      Sum.inl_injective.comp (Sum.inr_injective.comp Sum.inr_injective)
    have hMb : liftOp (Sum.inl : PW l h (Lr + Lc) → AW P h Lr Lc Sc)
        (modeSelect fun y => decU hl h (xs y)) =
        blk ((Sum.inl : PW l h (Lr + Lc) → AW P h Lr Lc Sc) ∘ (Sum.inr ∘ Sum.inr))
          (fun z => modeOp (decU hl h (xs ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inl)))
            ((z ∘ Sum.inl) ∘ Sum.inl)) := by
      rw [modeSelect_eq_blk, liftOp_blk Sum.inl_injective]
    have hoff : OffQ ((Sum.inl : PW l h (Lr + Lc) → AW P h Lr Lc Sc) ∘ (Sum.inr ∘ Sum.inr))
        (Circ.listFn (decs P h Lr Lc Sc)) := by
      refine offQ_listFn _ ((frame_decs P h Lr Lc Sc).mono fun w hw => ?_)
      rintro ⟨a, rfl⟩
      rcases hw with ⟨i, hi⟩ | ⟨t, ht⟩
      · simp [labW] at hi
      · cases ht
    have hinv : Circ.listOp (decs P h Lr Lc Sc).reverse *
        mono (Circ.listFn (decs P h Lr Lc Sc)) (fun _ => (1 : ℂ)) = 1 := by
      rw [Circ.listOp_classical _ (Circ.classical_reverse (decs_classical P h Lr Lc Sc)),
        mono_mul_mono, Circ.listFn_reverse_comp]
      simp only [mul_one]
      exact mono_id_one
    rw [hMb, ← Matrix.mul_assoc (blk _ _), blk_mul_mono hqi hoff (readsOff_const 1)]
    simp only [listFn_decs_inl]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Circ.listOp _), hinv, Matrix.one_mul, ← hMb, hE',
      liftOp_mul_bemb_zeroExt Sum.inl_injective]

/-- **The root circuit implements the coherent selection with modes** (Proposition 3.1,
Eqs. (38) and (40), for the programs `xs y` of the external label `y = (row, column)`), on the
clean embedding of its temporaries. -/
theorem implements_rootCirc (hnb : nbOf h = 1) (xs : Bits (Fin (Lr + Lc)) → FDesc F h)
    (c : Circ (P.CW h Lr Lc 0 Sc)) {γ : List ℝ} (hγ : Weights γ 1)
    (hc : P.CallRec hl (rootDesc P h Lr Lc xs) c γ) :
    Implements (rootCirc P hl h Lr Lc Sc (rootDesc P h Lr Lc xs) c)
      (cleanEmb (PW l h (Lr + Lc)) (TW P h Lr Lc Sc)) (modeSelect fun y => decU hl h (xs y)) :=
  ⟨γ, hγ.1, hγ.2, records_rootCirc P hl h Lr Lc Sc hnb xs c hc⟩

/-! ### Resources of the root circuit -/

omit [Fintype Sc] [DecidableEq Sc] in
/-- A layer of CNOT gates has no Toffoli gate. -/
lemma tof_cnotLayer {ι : Type*} (ps : List (ι × ι)) :
    ((ps.map Circ.cnotOf).map Gate.tof).sum = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simpa [Circ.cnotOf, Gate.tof] using ih

/-- The Toffolis of the indicator circuit: those of the two decoders. -/
lemma tof_decs : ((decs P h Lr Lc Sc).map Gate.tof).sum = (2 ^ Lr - 1) + (2 ^ Lc - 1) := by
  simp only [decs, List.map_append, List.sum_append, XorLk.tof_decoder, tof_cnotLayer,
    Nat.add_zero]

/-- The gates of the indicator circuit: the two decoders and `2^{L_r}` CNOT copies. -/
lemma length_decs :
    (decs P h Lr Lc Sc).length = (2 ^ (Lr + 1) - 1) + (2 ^ (Lc + 1) - 1) + 2 ^ Lr := by
  simp only [decs, List.length_append, XorLk.length_decoder, List.length_map, Ext.length_univL,
    Ext.card_pair, pow_zero, mul_one]

/-- **The root circuit has no `T` gates** when the root call has none. -/
lemma noT_rootCirc (desc : P.DescF (F := F) h Lr Lc 0) {c : Circ (P.CW h Lr Lc 0 Sc)}
    (hc : c.NoT) : (rootCirc P hl h Lr Lc Sc desc c).NoT := by
  unfold rootCirc
  refine Circ.NoT.seq ?_ (Circ.NoT.seq (hc.map _) ?_)
  · rw [Circ.ofList_append]
    exact Circ.NoT.seq
      (Circ.noT_ofList fun g hg => (decs_classical P h Lr Lc Sc g hg).noT)
      (Ext.elem_rootPrep _ _ _ _ _ _ _ (rootOK P h Lr Lc Sc)).noT
  · exact Circ.noT_ofList fun g hg =>
      (Circ.classical_reverse (decs_classical P h Lr Lc Sc) g hg).noT

/-- **Toffoli count of the root circuit**: the call, the two decoders twice
(`2^{L_r} − 1` and `2^{L_c} − 1` Toffolis each, the combined indicators are CNOT copies), and the
root preparation (`2 (2^{L_r} w + 2^{L_c} w)` Toffolis). -/
lemma tofCount_rootCirc (desc : P.DescF (F := F) h Lr Lc 0) (c : Circ (P.CW h Lr Lc 0 Sc)) :
    (rootCirc P hl h Lr Lc Sc desc c).tofCount = c.tofCount +
      2 * ((2 ^ Lr - 1) + (2 ^ Lc - 1)) + 2 * (2 ^ Lr * P.wid h + 2 ^ Lc * P.wid h) := by
  unfold rootCirc
  rw [Circ.tofCount_seq, Circ.tofCount_seq, Circ.tofCount_map, Circ.ofList_append,
    Circ.tofCount_seq, prep, Ext.tofCount_rootPrep, Circ.tofCount_ofList, Circ.tofCount_ofList,
    List.map_reverse, List.sum_reverse, tof_decs]
  ring

/-- **Operation count of the root circuit**: the call, the indicator circuit twice and the root
preparation. -/
lemma opCount_rootCirc (desc : P.DescF (F := F) h Lr Lc 0) (c : Circ (P.CW h Lr Lc 0 Sc)) :
    (rootCirc P hl h Lr Lc Sc desc c).opCount = c.opCount +
      2 * ((2 ^ (Lr + 1) - 1) + (2 ^ (Lc + 1) - 1) + 2 ^ Lr) +
        (Circ.ofList (prep P hl h Lr Lc Sc desc)).opCount := by
  unfold rootCirc
  rw [Circ.opCount_seq, Circ.opCount_seq, Circ.opCount_map, Circ.opCount_ofList,
    Circ.opCount_ofList, Circ.opCount_ofList, List.length_append, List.length_reverse,
    length_decs]
  ring

/-- The operations of the root preparation (Eq. (227) for its linear map with
`a = 2^{L_r} w` inputs and `b = 2^{L_c} w` outputs). -/
lemma opCount_prep_le (desc : P.DescF (F := F) h Lr Lc 0) :
    ((Circ.ofList (prep P hl h Lr Lc Sc desc)).opCount : ℝ) ≤
      ((P.wid h + P.wid h + 2 * (2 ^ Lr * P.wid h + 2 ^ Lc * P.wid h) +
          2 * (2 ^ Lc * P.wid h) : ℕ) : ℝ) +
        9 * (((2 ^ Lr * P.wid h : ℕ) : ℝ) * ((2 ^ Lc * P.wid h : ℕ) : ℝ) /
          Real.logb 2 (2 + ((2 ^ Lc * P.wid h : ℕ) : ℝ)) + ((2 ^ Lc * P.wid h : ℕ) : ℝ)) :=
  Ext.opCount_rootPrep_le _ _ _ _ _ _ _

/-- **The wires of the root**: those of the root call and the root registers
(`2^{L_r} w + 2^{L_c} w + 1` wires). -/
lemma card_AW : Fintype.card (AW P h Lr Lc Sc) =
    Fintype.card (P.CW h Lr Lc 0 Sc) + (2 ^ Lr * P.wid h + 2 ^ Lc * P.wid h + 1) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    Fintype.card_fun, Fintype.card_bool]
  ring

end Circuit

/-! ### The root circuit with temporaries numbered -/

/-- Renumbering the temporaries keeps an implementation. -/
lemma implements_mapT {Pw T T' : Type} [Fintype Pw] [DecidableEq Pw] [Fintype T]
    [DecidableEq T] [Fintype T'] [DecidableEq T'] (e : T ≃ T') {c : Circ (Pw ⊕ T)} {V : Op Pw}
    (hc : Implements c (cleanEmb Pw T) V) :
    Implements (c.map (Sum.map id e)) (cleanEmb Pw T') V := by
  have hw : WireCompat (Sum.map id e : Pw ⊕ T → Pw ⊕ T') Sum.inl Sum.inl id :=
    { inj_f := Sum.map_injective.2 ⟨Function.injective_id, e.injective⟩
      inj_i₁ := Sum.inl_injective
      inj_i₂ := Sum.inl_injective
      inj_h := Function.injective_id
      comm := fun _ => rfl
      temp := by
        intro a ha
        rcases a with p | i
        · exact absurd ⟨p, rfl⟩ ha
        · rintro ⟨q, hq⟩; cases hq }
  rw [cleanEmb_eq] at hc ⊢
  have := Implements.map hw hc
  rwa [liftOp_id] at this

section Final

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc : ℕ) (Sc : Type)
  [Fintype Sc] [DecidableEq Sc]

/-- **The root circuit, legalised, with its temporaries numbered.** -/
noncomputable def rootSel (desc : P.DescF (F := F) h Lr Lc 0) (c : Circ (P.CW h Lr Lc 0 Sc)) :
    Circ (PW l h (Lr + Lc) ⊕ Fin (Fintype.card (TW P h Lr Lc Sc))) :=
  (Circ.legal (rootCirc P hl h Lr Lc Sc desc c)).map
    (Sum.map id (Fintype.equivFin (TW P h Lr Lc Sc)))

/-- **The root of the recursion** (Section 7.5, Eqs. (219)–(220)). Let `c` be a root call at height
`h` (one resource register, `nbOf h = 1`) without `T` gates whose records, with the weights `γ`,
apply the programs `xs (row, column)` selected by its outer label `(row, column)` (empty internal
label, inner label ignored). Then the elementary circuit `rootSel` on the mode wires, the external
label of `L_r + L_c` bits, the persistent wires of a program at height `h` and
`t = |TW|` temporaries implements the coherent selection with modes
`modeSelect (fun y => decU hl h (xs y))` (Proposition 3.1, Eqs. (38) and (40)), with

* Toffoli count at most that of `c` plus `2 (2^{L_r} − 1 + 2^{L_c} − 1)` (the decoders and their
  inverses) plus `2 (2^{L_r} w + 2^{L_c} w)` (the root preparation of Eq. (219));
* at most three times the operations of `c`, of the indicator circuit twice
  (`2^{L_r + 1} − 1 + 2^{L_c + 1} − 1 + 2^{L_r}` gates) and of the root preparation;
* the wires of `c` and `2^{L_r} w + 2^{L_c} w + 1` root registers. -/
theorem rootSel_spec (hnb : nbOf h = 1) (xs : Bits (Fin (Lr + Lc)) → FDesc F h)
    (c : Circ (P.CW h Lr Lc 0 Sc)) {γ : List ℝ} (hcT : c.NoT) (hγ : Weights γ 1)
    (hc : P.CallRec hl (rootDesc P h Lr Lc xs) c γ) :
    (rootSel P hl h Lr Lc Sc (rootDesc P h Lr Lc xs) c).Elem ∧
      Implements (rootSel P hl h Lr Lc Sc (rootDesc P h Lr Lc xs) c)
        (cleanEmb (PW l h (Lr + Lc)) (Fin (Fintype.card (TW P h Lr Lc Sc))))
        (modeSelect fun y => decU hl h (xs y)) ∧
      (rootSel P hl h Lr Lc Sc (rootDesc P h Lr Lc xs) c).tofCount ≤ c.tofCount +
        2 * ((2 ^ Lr - 1) + (2 ^ Lc - 1)) + 2 * (2 ^ Lr * P.wid h + 2 ^ Lc * P.wid h) ∧
      (rootSel P hl h Lr Lc Sc (rootDesc P h Lr Lc xs) c).opCount ≤ 3 * (c.opCount +
        2 * ((2 ^ (Lr + 1) - 1) + (2 ^ (Lc + 1) - 1) + 2 ^ Lr) +
          (Circ.ofList (prep P hl h Lr Lc Sc (rootDesc P h Lr Lc xs))).opCount) ∧
      Fintype.card (PW l h (Lr + Lc) ⊕ Fin (Fintype.card (TW P h Lr Lc Sc))) =
        Fintype.card (P.CW h Lr Lc 0 Sc) + (2 ^ Lr * P.wid h + 2 ^ Lc * P.wid h + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (Circ.elem_legal (noT_rootCirc P hl h Lr Lc Sc _ hcT)).map
      (Sum.map_injective.2 ⟨Function.injective_id, (Fintype.equivFin _).injective⟩)
  · exact implements_mapT _ (Circ.implements_legal
      (implements_rootCirc P hl h Lr Lc Sc hnb xs c hγ hc))
  · rw [rootSel, Circ.tofCount_map, ← tofCount_rootCirc P hl h Lr Lc Sc]
    exact Circ.tofCount_legal_le _
  · rw [rootSel, Circ.opCount_map, ← opCount_rootCirc P hl h Lr Lc Sc]
    exact Circ.opCount_legal_le _
  · rw [Fintype.card_sum, Fintype.card_fin, ← Fintype.card_sum]
    exact card_AW P h Lr Lc Sc

end Final


end RtSel

end Level

end Graded
