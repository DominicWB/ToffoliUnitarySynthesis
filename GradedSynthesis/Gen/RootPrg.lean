import GradedSynthesis.Gen.RootPlace
import GradedSynthesis.Gen.PrgAmp
import GradedSynthesis.Gen.CallRec
import Mathlib.Tactic.Zify

/-!
# The compact description of the root circuit (Section 7.5; Theorem 2.2)

The root circuit `Level.RtSel.rootCirc` of Section 7.5 is the indicator circuit of the external
label and the root phase preparation of Eq. (220) (one gate list), then the root call placed on the
root's wires, then the indicator circuit reversed. Its compact description (`Gen.Prg CRule ℕ`) is

  `gates (decs ++ prep) ; cP ; gates decs.reverse`

for a description `cP` of the root call. This file generates it on numbered wires:

* `decsR`, **`decsR_val`**: the indicators of the external label (`RtSel.decs`): the two one-hot
  decoders of the row and column parts (`decoderR`) and the combined indicators as CNOT copies
  of the row indicators, over all pairs in the order of `Ext.univL` (`Ext.pairTofR`);
* `prepR`, **`prepR_val`**: the root phase preparation (`RtSel.prep`, `Ext.rootPrepR`), the
  matrices `rootFm` of Eq. (220) entering as a counted data family `fmR`
  (`fmR (rk a) (rk b) i j` computes `decide (rootFm … a b i j = 1)`); `prepR_val_gen`: the same
  for any matrices computed by `fmR`;
* **`rootPrgR`**, **`rootPrgR_val`**: the description of the root circuit relabelled by a
  numbering `g` of the root's wires computed by `gR` on their ranks, from a description `cP` of the
  root call relabelled by `g ∘ place`; `rootPrgR_feedOK`: its consumptions satisfy `FeedOK` when
  those of `cP` do; `rootPrgR_wireBound`: its wires are below `B` when those of `cP` are and `g`
  is below `B`;
* **`rootGenR`**, **`describes_rootGenR`**: the description of the root from a generator `cG` of
  descriptions of the root call (`CallRec.Describes`), fed with the numbering `placedR` of the
  root call's wires: it describes the root circuit (`CallRec.Describes`);
* `rtLen`, `rootPrgR_size_le`, `rootPrgR_work_le`, `rootPrgR_nGates_le`: the size, the work and
  the number of gates of the description, beyond those of `cP`;
* `decsR_cost_le`, `prepR_cost_le`, `rootPrgR_cost_le`, `rootGenR_cost_le`: the costs of the
  generators (`decsCost`, `prepBound`, `rtCost`), for numbers below `2^Z`, a numbering of cost
  at most `c_g` and matrix entries of cost at most `c_f`; `rtCost_le`, `rtLen_le`: simple
  bounds, `200 (2^{L_r} + 1)(2^{L_c} + 1)(w + 1)² (Z + 1)(cB Z + c_g + c_f + 1)` and
  `16 (2^{L_r} + 1)(2^{L_c} + 1)(w + 1)²`; `rootGenR_size_le`,
  `rootGenR_work_le`, `rootGenR_nGates_le`: the description from a generator of the root call.
-/

set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace Root

open Exec Graded.Level Graded.Level.RtSel

/-! ### The generators -/

/-- **The counted indicators of the external label** (`RtSel.decs`): the one-hot decoders of the
row part (ranks `2 + i`) into the row indicators (ranks `nPW + rk a`) and of the column part
(ranks `oYc + i`) into the column indicators (ranks `oC + rk c`), then for every pair `p` of a row
value and the empty internal label, of rank `r`, the CNOT from the row indicator of `p.1` to the
combined indicator `oG + r` (`cnotOfR`); the wires are numbered by `gR`. -/
def decsR (N : RtN) (O : RtO) (gR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let d₁ ← decoderR N.Lr (fun i => do let r ← addN 2 i; gR r)
    (fun a => do let r ← addN O.nPW a; gR r)
  let d₂ ← decoderR N.Lc (fun i => do let r ← addN O.oYc i; gR r)
    (fun c => do let r ← addN O.oC c; gR r)
  let d₃ ← Gen.Ext.pairTofR O.pr 1 fun a _ r => do
    let s ← addN O.nPW a
    let x ← gR s
    let t ← addN O.oG r
    let y ← gR t
    cnotOfR (x, y)
  let d ← appendC d₁ d₂
  appendC d d₃

/-- **The counted root phase preparation** (`RtSel.prep`, Eq. (220)): `Ext.rootPrepR` with the row
and column indicators, the first resource register (ranks `oRes + k`), the row and column copies
(ranks `oA + rk p`, `oB + rk q`) and the auxiliary wire (rank `oAux`) numbered by `gR`, and the
matrices given by the counted family `fmR`. -/
def prepR (N : RtN) (O : RtO) (gR : ℕ → Cnt ℕ) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    Cnt (List (Gate ℕ)) := do
  let ax ← gR O.oAux
  Gen.Ext.rootPrepR N.Lr N.Lc N.w fmR (fun a => do let r ← addN O.nPW a; gR r)
    (fun c => do let r ← addN O.oC c; gR r) (fun k => do let r ← addN O.oRes k; gR r)
    (fun p => do let r ← addN O.oA p; gR r) (fun q => do let r ← addN O.oB q; gR r) ax

/-- **The generator of the description of the root circuit**: the indicators and the root
preparation, the description `cP` of the root call, the indicators reversed. -/
def rootPrgR (N : RtN) (gR : ℕ → Cnt ℕ) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (cP : Prg CRule ℕ) : Cnt (Prg CRule ℕ) := do
  let O ← offR N
  let d ← decsR N O gR
  let p ← prepR N O gR fmR
  let l₁ ← appendC d p
  let l₂ ← reverseC d
  let a ← Amp.gatesN l₁
  let b ← Amp.gatesN l₂
  let s ← Amp.seqN cP b
  Amp.seqN a s

/-- **The generator of the description of the root from a generator of descriptions of the root
call**: the root call is described on the numbers `placedR` of its placed wires. -/
def rootGenR (N : RtN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen) : CallRec.NGen :=
  fun gR => do
    let O ← offR N
    let cP ← cG (placedR O gR)
    rootPrgR N gR fmR cP

/-! ### Values -/

section Values

variable {l : ℕ} (P : Plan l) {F : Round.SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc : ℕ) (Sc : Type)
  [Fintype Sc] [DecidableEq Sc] [Rk Sc]

/-- The offsets of the root. -/
local notation "𝒪" => rtOff (RtN.of P h Lr Lc Sc)

/-- The relabelled CNOT layer of the combined indicators. -/
lemma cnotLayer_val (g : AW P h Lr Lc Sc → ℕ) (gR : ℕ → Cnt ℕ)
    (hg : ∀ v : AW P h Lr Lc Sc, (gR (Rk.rk v)).val = g v) :
    (Gen.Ext.pairTofR (𝒪).pr 1 fun a _ r => do
      let s ← addN (𝒪).nPW a
      let x ← gR s
      let t ← addN (𝒪).oG r
      let y ← gR t
      cnotOfR (x, y)).val =
    (((Graded.Ext.univL (Bits (Fin Lr) × Bits (Fin 0))).map fun p =>
      (place P h Lr Lc Sc (CallW.ro (RoC.iR p.1)), place P h Lr Lc Sc (CallW.ro (RoC.iG p)))).map
        Circ.cnotOf).map (Gate.map g) := by
  have hpr : (𝒪).pr = Rk.card (Bits (Fin Lr)) := rtOff_pr _
  have h1 : (1 : ℕ) = Rk.card (Bits (Fin 0)) := rfl
  rw [hpr, h1, Gen.Ext.pairTofR_val, List.map_map, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  have eR := rk_iR P h Lr Lc Sc p.1
  have eG := rk_iG P h Lr Lc Sc p
  have hR := hg (place P h Lr Lc Sc (CallW.ro (RoC.iR p.1)))
  have hG := hg (place P h Lr Lc Sc (CallW.ro (RoC.iG p)))
  rw [eR] at hR
  rw [eG] at hG
  simp only [val_bind, addN_val, cnotOfR, val_pure, Function.comp_apply, Circ.cnotOf, Gate.map,
    hR, hG]

/-- **The counted indicators are the indicator circuit relabelled by `g`.** -/
theorem decsR_val (g : AW P h Lr Lc Sc → ℕ) (gR : ℕ → Cnt ℕ)
    (hg : ∀ v : AW P h Lr Lc Sc, (gR (Rk.rk v)).val = g v) :
    (decsR (RtN.of P h Lr Lc Sc) (𝒪) gR).val = (decs P h Lr Lc Sc).map (Gate.map g) := by
  have h1 := decoderR_val g Lr (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yr)
    (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.iR) (fun i => do let r ← addN 2 i; gR r)
    (fun a => do let r ← addN (𝒪).nPW a; gR r)
    (fun i => by
      have e := hg (place P h Lr Lc Sc (CallW.ro (RoC.yr i)))
      rw [rk_yr] at e
      simpa only [val_bind, addN_val, Function.comp_apply] using e)
    (fun a => by
      have e := hg (place P h Lr Lc Sc (CallW.ro (RoC.iR a)))
      rw [rk_iR] at e
      simpa only [val_bind, addN_val, Function.comp_apply] using e)
  have h2 := decoderR_val g Lc (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.yc)
    (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.iC) (fun i => do let r ← addN (𝒪).oYc i; gR r)
    (fun c => do let r ← addN (𝒪).oC c; gR r)
    (fun i => by
      have e := hg (place P h Lr Lc Sc (CallW.ro (RoC.yc i)))
      rw [rk_yc] at e
      simpa only [val_bind, addN_val, Function.comp_apply] using e)
    (fun c => by
      have e := hg (place P h Lr Lc Sc (CallW.ro (RoC.iC c)))
      rw [rk_iC] at e
      simpa only [val_bind, addN_val, Function.comp_apply] using e)
  have h3 := cnotLayer_val P h Lr Lc Sc g gR hg
  simp only [decsR, val_bind, appendC_val, decs, List.map_append]
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) h1 h2) h3

/-- **The counted root preparation is the root preparation relabelled by `g`**, for any matrices
`Fm` computed by the family `fmR` on the ranks of the row and the column. -/
theorem prepR_val_gen
    (Fm : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin (P.wid h)) (Fin (P.wid h)) (ZMod 2))
    (g : AW P h Lr Lc Sc → ℕ) (gR : ℕ → Cnt ℕ)
    (hg : ∀ v : AW P h Lr Lc Sc, (gR (Rk.rk v)).val = g v) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hF : ∀ (a : Bits (Fin Lr)) (b : Bits (Fin Lc)) (k k' : Fin (P.wid h)),
      (fmR (Rk.rk a) (Rk.rk b) k k').val = decide (Fm a b k k' = 1)) :
    (prepR (RtN.of P h Lr Lc Sc) (𝒪) gR fmR).val =
      (Graded.Ext.rootPrep Fm (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.iR)
        (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.iC) (place P h Lr Lc Sc ∘ CallW.res (b0 h))
        (cpA P h Lr Lc Sc) (cpB P h Lr Lc Sc) (auxW P h Lr Lc Sc)).map (Gate.map g) := by
  have hax : (gR (𝒪).oAux).val = g (auxW P h Lr Lc Sc) := by
    rw [← rk_auxW P h Lr Lc Sc, hg]
  simp only [prepR, val_bind]
  rw [hax]
  exact Gen.Ext.rootPrepR_val g Fm
    (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.iR) (place P h Lr Lc Sc ∘ CallW.ro ∘ RoC.iC)
    (place P h Lr Lc Sc ∘ CallW.res (b0 h)) (cpA P h Lr Lc Sc) (cpB P h Lr Lc Sc)
    (auxW P h Lr Lc Sc) fmR _ _ _ _ _ hF
    (fun a => by
      have e := hg (place P h Lr Lc Sc (CallW.ro (RoC.iR a)))
      rw [rk_iR] at e
      simpa only [val_bind, addN_val, Function.comp_apply] using e)
    (fun c => by
      have e := hg (place P h Lr Lc Sc (CallW.ro (RoC.iC c)))
      rw [rk_iC] at e
      simpa only [val_bind, addN_val, Function.comp_apply] using e)
    (fun k => by
      have e := hg (place P h Lr Lc Sc (CallW.res (b0 h) k))
      rw [rk_res] at e
      have e0 : ((b0 h : Fin (nbOf h)) : ℕ) = 0 := rfl
      rw [e0, Nat.mul_zero, Nat.add_zero] at e
      simpa only [val_bind, addN_val, Function.comp_apply] using e)
    (fun p => by
      have e := hg (cpA P h Lr Lc Sc p)
      rw [rk_cpA] at e
      simpa only [val_bind, addN_val, Function.comp_apply] using e)
    (fun q => by
      have e := hg (cpB P h Lr Lc Sc q)
      rw [rk_cpB] at e
      simpa only [val_bind, addN_val, Function.comp_apply] using e)

/-- **The counted root preparation is the root preparation relabelled by `g`**, for a family `fmR`
computing the matrices `rootFm` on the ranks of the row and the column. -/
theorem prepR_val (desc : P.DescF (F := F) h Lr Lc 0) (g : AW P h Lr Lc Sc → ℕ)
    (gR : ℕ → Cnt ℕ) (hg : ∀ v : AW P h Lr Lc Sc, (gR (Rk.rk v)).val = g v)
    (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hfm : ∀ (a : Bits (Fin Lr)) (b : Bits (Fin Lc)) (k k' : Fin (P.wid h)),
      (fmR (Rk.rk a) (Rk.rk b) k k').val = decide (rootFm P hl h Lr Lc desc a b k k' = 1)) :
    (prepR (RtN.of P h Lr Lc Sc) (𝒪) gR fmR).val =
      (prep P hl h Lr Lc Sc desc).map (Gate.map g) :=
  prepR_val_gen P h Lr Lc Sc (rootFm P hl h Lr Lc desc) g gR hg fmR hfm

/-- **The description of the root circuit**: for a numbering `g` of the root's wires computed by
`gR` on their ranks, a family `fmR` computing the matrices `rootFm` and a description `cP` of the
root call relabelled by `g ∘ place`, the description expands to the root circuit relabelled by
`g`. -/
theorem rootPrgR_val (desc : P.DescF (F := F) h Lr Lc 0) (c : Circ (P.CW h Lr Lc 0 Sc))
    (g : AW P h Lr Lc Sc → ℕ) (gR : ℕ → Cnt ℕ)
    (hg : ∀ v : AW P h Lr Lc Sc, (gR (Rk.rk v)).val = g v) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hfm : ∀ (a : Bits (Fin Lr)) (b : Bits (Fin Lc)) (k k' : Fin (P.wid h)),
      (fmR (Rk.rk a) (Rk.rk b) k k').val = decide (rootFm P hl h Lr Lc desc a b k k' = 1))
    (cP : Prg CRule ℕ) (hcP : Prg.circ CRule.sem cP = c.map (g ∘ place P h Lr Lc Sc)) :
    Prg.circ CRule.sem (rootPrgR (RtN.of P h Lr Lc Sc) gR fmR cP).val =
      (rootCirc P hl h Lr Lc Sc desc c).map g := by
  have hd := decsR_val P h Lr Lc Sc g gR hg
  have hp := prepR_val P hl h Lr Lc Sc desc g gR hg fmR hfm
  have hO : (offR (RtN.of P h Lr Lc Sc)).val = 𝒪 := rfl
  simp only [rootPrgR, val_bind, Amp.gatesN_val, Amp.seqN_val, appendC_val, reverseC_val, hO,
    hd, hp, Amp.circ_seq, Amp.circ_gates, hcP]
  rw [rootCirc, Amp.circ_map_seq, Amp.circ_map_seq, Amp.circ_map_ofList, Amp.circ_map_ofList,
    Circ.map_map, List.map_append, List.map_reverse]

/-- **The consumptions of the description of the root** are those of `cP`. -/
theorem rootPrgR_feedOK (N : RtN) (gR : ℕ → Cnt ℕ) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (cP : Prg CRule ℕ) (hcP : Prg.FeedOK cP) : Prg.FeedOK (rootPrgR N gR fmR cP).val := by
  simp only [rootPrgR, val_bind, Amp.gatesN_val, Amp.seqN_val]
  exact ⟨trivial, hcP, trivial⟩

/-- **The generator of the root describes the root circuit** (`CallRec.Describes`), when `cG`
describes the root call and `fmR` computes the matrices `rootFm`. -/
theorem describes_rootGenR (desc : P.DescF (F := F) h Lr Lc 0) (c : Circ (P.CW h Lr Lc 0 Sc))
    (cG : CallRec.NGen) (hcG : CallRec.Describes cG c) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hfm : ∀ (a : Bits (Fin Lr)) (b : Bits (Fin Lc)) (k k' : Fin (P.wid h)),
      (fmR (Rk.rk a) (Rk.rk b) k k').val = decide (rootFm P hl h Lr Lc desc a b k k' = 1)) :
    CallRec.Describes (rootGenR (RtN.of P h Lr Lc Sc) fmR cG)
      (rootCirc P hl h Lr Lc Sc desc c) := by
  intro g hg gR hgR
  have hpl : ∀ w : P.CW h Lr Lc 0 Sc,
      (gR' : ℕ → Cnt ℕ) → gR' = placedR (𝒪) gR →
        (gR' (Rk.rk w)).val = (g ∘ place P h Lr Lc Sc) w := by
    rintro w gR' rfl
    exact placedR_val P h Lr Lc Sc g gR hgR w
  obtain ⟨h1, h2⟩ := hcG (g ∘ place P h Lr Lc Sc) (hg.comp (place_injective P h Lr Lc Sc))
    (placedR (𝒪) gR) fun w => hpl w _ rfl
  have hO : (offR (RtN.of P h Lr Lc Sc)).val = 𝒪 := rfl
  simp only [rootGenR, val_bind, hO]
  exact ⟨rootPrgR_val P hl h Lr Lc Sc desc c g gR hgR fmR hfm _ h1,
    rootPrgR_feedOK _ gR fmR _ h2⟩

end Values


/-! ### Wires -/

/-- The wires of a relabelled gate. -/
lemma wires_map_eq {ι κ : Type*} (f : ι → κ) (x : Gate ι) : (x.map f).wires = x.wires.map f := by
  cases x <;> rfl

/-- The wires of a relabelled gate list are values of the relabelling. -/
lemma wires_lt_of_map {ι : Type*} (g : ι → ℕ) (B : ℕ) (hgB : ∀ v, g v < B)
    (l : List (Gate ι)) : ∀ x ∈ l.map (Gate.map g), ∀ v ∈ x.wires, v < B := by
  intro x hx v hv
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  rw [wires_map_eq] at hv
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
  exact hgB u

section WireBound

variable {l : ℕ} (P : Plan l) (h Lr Lc : ℕ) (Sc : Type) [Fintype Sc] [DecidableEq Sc] [Rk Sc]

/-- **The wires of the description of the root are below `B`** when those of `cP` are and the
numbering `g` of the root's wires is below `B` (for any family `fmR`). -/
theorem rootPrgR_wireBound (g : AW P h Lr Lc Sc → ℕ) (gR : ℕ → Cnt ℕ)
    (hg : ∀ v : AW P h Lr Lc Sc, (gR (Rk.rk v)).val = g v) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (cP : Prg CRule ℕ) (B : ℕ) (hgB : ∀ v, g v < B) (hcP : Prg.WireBound B cP) :
    Prg.WireBound B (rootPrgR (RtN.of P h Lr Lc Sc) gR fmR cP).val := by
  let Fm : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin (P.wid h)) (Fin (P.wid h)) (ZMod 2) :=
    fun a b i j => if (fmR (Rk.rk a) (Rk.rk b) i j).val then 1 else 0
  have hF : ∀ (a : Bits (Fin Lr)) (b : Bits (Fin Lc)) (i j : Fin (P.wid h)),
      (fmR (Rk.rk a) (Rk.rk b) i j).val = decide (Fm a b i j = 1) := by
    intro a b i j
    show _ = decide ((if (fmR (Rk.rk a) (Rk.rk b) i j).val then 1 else 0 : ZMod 2) = 1)
    generalize (fmR (Rk.rk a) (Rk.rk b) i j).val = x
    cases x <;> decide
  have hd := decsR_val P h Lr Lc Sc g gR hg
  have hp := prepR_val_gen P h Lr Lc Sc Fm g gR hg fmR hF
  have hO : (offR (RtN.of P h Lr Lc Sc)).val = rtOff (RtN.of P h Lr Lc Sc) := rfl
  simp only [rootPrgR, val_bind, Amp.gatesN_val, Amp.seqN_val, appendC_val, reverseC_val, hO,
    hd, hp, Prg.WireBound]
  refine ⟨?_, hcP, ?_⟩
  · rw [← List.map_append]
    exact wires_lt_of_map g B hgB _
  · rw [← List.map_reverse]
    exact wires_lt_of_map g B hgB _

end WireBound

/-! ### Lengths, size and work -/

/-- The number of gates of the counted decoder. -/
lemma decoderR_length (k : ℕ) (xR eR : ℕ → Cnt ℕ) :
    (decoderR k xR eR).val.length = 2 ^ (k + 1) - 1 := by
  rw [decoderR_val id k (fun i => (xR i).val) (fun a => (eR (Rk.rk a)).val) xR eR
    (fun _ => rfl) (fun _ => rfl), List.length_map, length_decoder]

/-- The number of gates of the counted Hadamard layer. -/
lemma hRegR_length (m : ℕ) (rR : ℕ → Cnt ℕ) : (hRegR m rR).val.length = m :=
  length_forC_val m _

/-- The number of gates of the indicators. -/
lemma length_decsR (N : RtN) (O : RtO) (gR : ℕ → Cnt ℕ) :
    (decsR N O gR).val.length = (2 ^ (N.Lr + 1) - 1) + (2 ^ (N.Lc + 1) - 1) + O.pr * 1 := by
  simp only [decsR, val_bind, appendC_val, List.length_append, decoderR_length,
    Gen.Ext.length_pairTofR]

/-- The number of gates of the root preparation. -/
lemma length_prepR_le (N : RtN) (O : RtO) (gR : ℕ → Cnt ℕ) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    (prepR N O gR fmR).val.length ≤ 2 * N.w + 2 * (2 ^ N.Lr * N.w) + 4 * (2 ^ N.Lc * N.w) +
      3 * (2 ^ N.Lr * N.w * (2 ^ N.Lc * N.w)) := by
  simp only [prepR, Gen.Ext.rootPrepR, val_bind, addN_val, pow2C_val, mulC_val, appendC_val,
    reverseC_val, List.length_append, List.length_reverse, hRegR_length,
    Gen.Ext.length_rootCopiesR]
  have := Gen.Ext.length_rootMapR N.Lr N.Lc N.w fmR (fun p => do let r ← addN O.oA p; gR r)
    (fun q => do let r ← addN O.oB q; gR r) (gR O.oAux).val
  omega

/-- **The number of gates of the root description outside the root call**: the indicators twice
and the root preparation. -/
def rtLen (N : RtN) : ℕ :=
  2 * (2 ^ (N.Lr + 1) + 2 ^ (N.Lc + 1) + 2 ^ N.Lr) +
    (2 * N.w + 2 * (2 ^ N.Lr * N.w) + 4 * (2 ^ N.Lc * N.w) +
      3 * (2 ^ N.Lr * N.w * (2 ^ N.Lc * N.w)))

/-- The gates of the root outside the root call are at most `rtLen N`. -/
lemma length_rootLists_le (N : RtN) (gR : ℕ → Cnt ℕ) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    ((decsR N (rtOff N) gR).val ++ (prepR N (rtOff N) gR fmR).val).length +
      (decsR N (rtOff N) gR).val.reverse.length ≤ rtLen N := by
  have h1 := length_decsR N (rtOff N) gR
  have h2 := length_prepR_le N (rtOff N) gR fmR
  rw [rtOff_pr] at h1
  rw [List.length_append, List.length_reverse, h1]
  unfold rtLen
  generalize 2 ^ (N.Lr + 1) = a at *
  generalize 2 ^ (N.Lc + 1) = b at *
  generalize 2 ^ N.Lr = c at *
  omega

/-- **The size of the description of the root**: that of `cP` and `rtLen N + 4`. -/
theorem rootPrgR_size_le (N : RtN) (gR : ℕ → Cnt ℕ) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (cP : Prg CRule ℕ) :
    Prg.size CRule.sem (rootPrgR N gR fmR cP).val ≤ Prg.size CRule.sem cP + rtLen N + 4 := by
  have h := length_rootLists_le N gR fmR
  have hO : (offR N).val = rtOff N := rfl
  simp only [rootPrgR, val_bind, Amp.gatesN_val, Amp.seqN_val, appendC_val, reverseC_val, hO,
    Prg.size]
  omega

/-- **The work of the controller on the description of the root**: that on `cP` and
`wc (rtLen N) + 4`. -/
theorem rootPrgR_work_le (wc : ℕ) (N : RtN) (gR : ℕ → Cnt ℕ) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (cP : Prg CRule ℕ) :
    Prg.work CRule.sem wc (rootPrgR N gR fmR cP).val ≤
      Prg.work CRule.sem wc cP + wc * rtLen N + 4 := by
  have h := Nat.mul_le_mul_left wc (length_rootLists_le N gR fmR)
  have hO : (offR N).val = rtOff N := rfl
  simp only [rootPrgR, val_bind, Amp.gatesN_val, Amp.seqN_val, appendC_val, reverseC_val, hO,
    Prg.work]
  rw [Nat.mul_add] at h
  omega

/-- The number of gates of the description of the root. -/
theorem rootPrgR_nGates_le (N : RtN) (gR : ℕ → Cnt ℕ) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (cP : Prg CRule ℕ) :
    Prg.nGates (rootPrgR N gR fmR cP).val ≤ Prg.nGates cP + rtLen N := by
  have h := length_rootLists_le N gR fmR
  have hO : (offR N).val = rtOff N := rfl
  simp only [rootPrgR, val_bind, Amp.gatesN_val, Amp.seqN_val, appendC_val, reverseC_val, hO,
    Prg.nGates]
  omega


/-! ### Costs -/

section Costs

/-- **The ranks named by the generators of the root are ranks of the root's wires** (at most
`oAux`), and the numbers they use are at most `oAux`. -/
lemma rtOff_le_oAux (N : RtN) :
    (∀ i, i < N.Lr → 2 + i ≤ (rtOff N).oAux) ∧
    (∀ a, a < 2 ^ N.Lr → (rtOff N).nPW + a ≤ (rtOff N).oAux) ∧
    (∀ i, i < N.Lc → (rtOff N).oYc + i ≤ (rtOff N).oAux) ∧
    (∀ c, c < 2 ^ N.Lc → (rtOff N).oC + c ≤ (rtOff N).oAux) ∧
    (∀ r, r < 2 ^ N.Lr → (rtOff N).oG + r ≤ (rtOff N).oAux) ∧
    (∀ k, k < N.w + N.w → (rtOff N).oRes + k ≤ (rtOff N).oAux) ∧
    (∀ p, p < 2 ^ N.Lr * N.w → (rtOff N).oA + p ≤ (rtOff N).oAux) ∧
    (∀ q, q < 2 ^ N.Lc * N.w → (rtOff N).oB + q ≤ (rtOff N).oAux) ∧
    2 ^ N.Lr ≤ (rtOff N).oAux ∧ 2 ^ N.Lc ≤ (rtOff N).oAux ∧ 2 ≤ (rtOff N).oAux ∧
    N.w + N.w ≤ (rtOff N).oAux ∧ 2 ^ N.Lr * N.w ≤ (rtOff N).oAux ∧
    2 ^ N.Lc * N.w ≤ (rtOff N).oAux ∧ (rtOff N).oAux < N.sz := by
  have e1 := rtOff_nPW N
  have e2 := rtOff_oYc N
  have e3 := rtOff_oC N
  have e4 := rtOff_oG N
  have e5 := rtOff_oRes N
  have e6 := rtOff_oA N
  have e7 := rtOff_oB N
  have e8 := rtOff_oAux N
  have e9 := rtOff_nX N
  have w1 : N.w ≤ 2 ^ N.Lr * N.w := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have w2 : N.w ≤ 2 ^ N.Lc * N.w := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  unfold RtN.sz
  generalize 2 ^ N.Lr * N.w = A at *
  generalize 2 ^ N.Lc * N.w = B at *
  generalize 2 ^ N.Lc * (N.w + N.w + 1) = C at *
  generalize 2 ^ N.Lr = pr at *
  generalize 2 ^ N.Lc = pc at *
  refine ⟨fun i hi => ?_, fun a ha => ?_, fun i hi => ?_, fun c hc => ?_, fun r hr => ?_,
    fun k hk => ?_, fun p hp => ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The widths of the label parts are below `Z` when `sz < 2^Z`. -/
lemma lt_of_sz {Z : ℕ} (N : RtN) (hZ : N.sz < 2 ^ Z) : N.Lr + 1 ≤ Z ∧ N.Lc + 1 ≤ Z ∧ 2 ≤ Z := by
  obtain ⟨-, -, -, -, -, -, -, -, b1, b2, b3, -, -, -, b4⟩ := rtOff_le_oAux N
  have hr : 2 ^ N.Lr < 2 ^ Z := by omega
  have hc : 2 ^ N.Lc < 2 ^ Z := by omega
  have h2 : 2 ^ 1 < 2 ^ Z := by omega
  have hr' := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hr
  have hc' := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hc
  have h2' := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
  omega

/-- The cost bound of the indicators. -/
def decsCost (N : RtN) (Z cg : ℕ) : ℕ :=
  2 ^ (N.Lr + 1) * (cB Z + cg + (cB Z + cg) + (N.Lr + 1) * (8 * cB Z + 8)) +
    2 ^ (N.Lc + 1) * (cB Z + cg + (cB Z + cg) + (N.Lc + 1) * (8 * cB Z + 8)) +
    (cB Z + 2 ^ N.Lr * 1 * (3 * cB Z + (2 * cB Z + 2 * cg) + 1)) +
    (2 * 2 ^ (N.Lr + 1) + 2 ^ (N.Lc + 1) + 2)

/-- **The cost of the indicators**, for `sz < 2^Z` and a numbering of cost at most `c_g` on the
ranks of the root's wires. -/
theorem decsR_cost_le {Z cg : ℕ} (N : RtN) (gR : ℕ → Cnt ℕ) (hZ : N.sz < 2 ^ Z)
    (hg : ∀ a, a ≤ (rtOff N).oAux → (gR a).cost ≤ cg) :
    (decsR N (rtOff N) gR).cost ≤ decsCost N Z cg := by
  obtain ⟨r1, r2, r3, r4, r5, -, -, -, b1, b2, b3, -, -, -, b4⟩ := rtOff_le_oAux N
  obtain ⟨hLr, hLc, -⟩ := lt_of_sz N hZ
  have hlt : ∀ x, x ≤ (rtOff N).oAux → x < 2 ^ Z := fun x hx => by omega
  have hpr : (rtOff N).pr = 2 ^ N.Lr := rtOff_pr N
  have eP := rtOff_nPW N
  have eY := rtOff_oYc N
  have d1 := decoderR_cost_le (Z := Z) N.Lr (fun i => do let r ← addN 2 i; gR r)
    (fun a => do let r ← addN (rtOff N).nPW a; gR r) (cB Z + cg) (cB Z + cg) hLr
    (fun i hi => by
      have c1 := cN_le_cB (hlt 2 b3) (hlt i (by have := r1 i hi; omega))
      have c2 := hg _ (r1 i hi)
      simp only [cost_bind, addN_cost, addN_val]
      omega)
    (fun a ha => by
      have c1 := cN_le_cB (hlt (rtOff N).nPW (by have := r2 a ha; omega)) (hlt a (by omega))
      have c2 := hg _ (r2 a ha)
      simp only [cost_bind, addN_cost, addN_val]
      omega)
  have d2 := decoderR_cost_le (Z := Z) N.Lc (fun i => do let r ← addN (rtOff N).oYc i; gR r)
    (fun c => do let r ← addN (rtOff N).oC c; gR r) (cB Z + cg) (cB Z + cg) hLc
    (fun i hi => by
      have c1 := cN_le_cB (hlt (rtOff N).oYc (by have := r3 i hi; omega))
        (hlt i (by have := r3 i hi; omega))
      have c2 := hg _ (r3 i hi)
      simp only [cost_bind, addN_cost, addN_val]
      omega)
    (fun c hc => by
      have c1 := cN_le_cB (hlt (rtOff N).oC (by have := r4 c hc; omega)) (hlt c (by omega))
      have c2 := hg _ (r4 c hc)
      simp only [cost_bind, addN_cost, addN_val]
      omega)
  have d3 := Gen.Ext.pairTofR_cost_le (Z := Z) (2 ^ N.Lr) 1 (fun a _ r => do
      let s ← addN (rtOff N).nPW a
      let x ← gR s
      let t ← addN (rtOff N).oG r
      let y ← gR t
      cnotOfR (x, y)) (cg := 2 * cB Z + 2 * cg) (hlt _ b1) (hlt 1 (by omega))
    (by rw [Nat.mul_one]; exact hlt _ b1)
    (fun r hr => by
      rw [Nat.mul_one] at hr
      have c1 := cN_le_cB (hlt (rtOff N).nPW (by have := r2 r hr; omega)) (hlt r (by omega))
      have c2 := cN_le_cB (hlt (rtOff N).oG (by have := r5 r hr; omega)) (hlt r (by omega))
      have c3 := hg _ (r2 r hr)
      have c4 := hg _ (r5 r hr)
      simp only [Nat.div_one, cost_bind, addN_cost, addN_val, cnotOfR_cost]
      omega)
  have l1 := decoderR_length N.Lr (fun i => do let r ← addN 2 i; gR r)
    (fun a => do let r ← addN (rtOff N).nPW a; gR r)
  have l2 := decoderR_length N.Lc (fun i => do let r ← addN (rtOff N).oYc i; gR r)
    (fun c => do let r ← addN (rtOff N).oC c; gR r)
  simp only [decsR, cost_bind, appendC_cost, appendC_val, List.length_append, l1, l2, hpr]
  unfold decsCost
  have m1 : 2 ^ (N.Lr + 1) - 1 ≤ 2 ^ (N.Lr + 1) := Nat.sub_le _ _
  have m2 : 2 ^ (N.Lc + 1) - 1 ≤ 2 ^ (N.Lc + 1) := Nat.sub_le _ _
  generalize 2 ^ (N.Lr + 1) - 1 = u at *
  generalize 2 ^ (N.Lc + 1) - 1 = v at *
  omega

/-- The cost bound of `Ext.rootPrepR` (`Gen.Ext.rootPrepR_cost_le`) with matrix entries of cost
at most `cf` and all wire families of cost at most `c`. -/
def prepBound (Lr Lc w Z cf c : ℕ) : ℕ :=
  cB Z + (w + w) * (cB Z + c + 1) +
    ((Lr + 1) * cB Z + 2 ^ Lr * w * (3 * cB Z + c + c + c + 1) +
      ((Lc + 1) * cB Z + 2 ^ Lc * w * (4 * cB Z + c + c + c + 1)) + (2 ^ Lr * w + 1)) +
    (Lc + 1) * cB Z + 2 ^ Lc * w * (cB Z + c + 1) +
    ((5 * Z + 3) * cB Z + ((2 ^ Lr * w + 2 ^ Lc * w) * cB Z + 2 ^ Lr * w * (2 * Z + 1) +
      2 ^ Lr * w * (2 ^ Lc * w * (Z * (2 * (4 * cB Z + cf) + 3) + c + 2) +
        (2 * (2 ^ Lc * w) + 4) * (c + 5) + Z * (4 * (2 ^ Lc * w) + 8) + 1))) +
    (6 * (w + w + (2 ^ Lr * w + 2 ^ Lc * w) + 2 ^ Lc * w) +
      3 * (3 * (2 ^ Lr * w * (2 ^ Lc * w))) + 5)

/-- **The cost of the root preparation**, for `sz < 2^Z`, a numbering of cost at most `c_g` on
the ranks of the root's wires and matrix entries of cost at most `c_f`. -/
theorem prepR_cost_le {Z cg cf : ℕ} (N : RtN) (gR : ℕ → Cnt ℕ)
    (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (hZ : N.sz < 2 ^ Z)
    (hg : ∀ a, a ≤ (rtOff N).oAux → (gR a).cost ≤ cg)
    (hf : ∀ a b k k', a < 2 ^ N.Lr → b < 2 ^ N.Lc → k < N.w → k' < N.w →
      (fmR a b k k').cost ≤ cf) :
    (prepR N (rtOff N) gR fmR).cost ≤ cg + prepBound N.Lr N.Lc N.w Z cf (cB Z + cg) := by
  obtain ⟨-, r2, -, r4, -, r6, r7, r8, b1, b2, b3, b5, b6, b7, b4⟩ := rtOff_le_oAux N
  obtain ⟨hLr, hLc, hZ2⟩ := lt_of_sz N hZ
  have hlt : ∀ x, x ≤ (rtOff N).oAux → x < 2 ^ Z := fun x hx => by omega
  have fam : ∀ (o x : ℕ), o + x ≤ (rtOff N).oAux →
      (do let r ← addN o x; gR r : Cnt ℕ).cost ≤ cB Z + cg := by
    intro o x hox
    have c1 := cN_le_cB (hlt o (by omega)) (hlt x (by omega))
    have c2 := hg _ hox
    simp only [cost_bind, addN_cost, addN_val]
    omega
  have hax := hg _ (le_refl _)
  have hp := Gen.Ext.rootPrepR_cost_le (Z := Z) N.Lr N.Lc N.w fmR
    (fun a => do let r ← addN (rtOff N).nPW a; gR r)
    (fun c => do let r ← addN (rtOff N).oC c; gR r)
    (fun k => do let r ← addN (rtOff N).oRes k; gR r)
    (fun p => do let r ← addN (rtOff N).oA p; gR r)
    (fun q => do let r ← addN (rtOff N).oB q; gR r) (gR (rtOff N).oAux).val
    (cf := cf) (cr := cB Z + cg) (cc := cB Z + cg) (cres := cB Z + cg) (ca := cB Z + cg)
    (cb := cB Z + cg) hZ2 hLr hLc (hlt _ b6) (hlt _ b7) (hlt _ b5) hf
    (fun a ha => fam _ _ (r2 a ha)) (fun c hc => fam _ _ (r4 c hc))
    (fun k hk => fam _ _ (r6 k hk)) (fun p hp => fam _ _ (r7 p hp))
    (fun q hq => fam _ _ (r8 q hq))
  simp only [prepR, cost_bind]
  exact Nat.add_le_add hax hp

/-- **The cost bound of the description of the root** beyond the root call: the offsets, the
indicators, the root preparation and the assembly. -/
def rtCost (N : RtN) (Z cg cf : ℕ) : ℕ :=
  (N.Lr + N.Lc + 27) * cB Z + decsCost N Z cg + (cg + prepBound N.Lr N.Lc N.w Z cf (cB Z + cg)) +
    rtLen N + 5

/-- The cost bound `rtCost` as a polynomial in its variables: the label widths `x`, `y`, the
powers `a = 2^x`, `b = 2^y`, the width `w`, `Z`, `c = cB Z` and the family costs `g`, `f`. -/
def rtE (x y a b w Z c g f : ℕ) : ℕ :=
  (x + y + 27) * c +
    (2 * a * (c + g + (c + g) + (x + 1) * (8 * c + 8)) +
      2 * b * (c + g + (c + g) + (y + 1) * (8 * c + 8)) +
      (c + a * 1 * (3 * c + (2 * c + 2 * g) + 1)) + (2 * (2 * a) + 2 * b + 2)) +
    (g + (c + (w + w) * (c + (c + g) + 1) +
      ((x + 1) * c + a * w * (3 * c + (c + g) + (c + g) + (c + g) + 1) +
        ((y + 1) * c + b * w * (4 * c + (c + g) + (c + g) + (c + g) + 1)) + (a * w + 1)) +
      (y + 1) * c + b * w * (c + (c + g) + 1) +
      ((5 * Z + 3) * c + ((a * w + b * w) * c + a * w * (2 * Z + 1) +
        a * w * (b * w * (Z * (2 * (4 * c + f) + 3) + (c + g) + 2) +
          (2 * (b * w) + 4) * ((c + g) + 5) + Z * (4 * (b * w) + 8) + 1))) +
      (6 * (w + w + (a * w + b * w) + b * w) + 3 * (3 * (a * w * (b * w))) + 5))) +
    (2 * (2 * a + 2 * b + a) + (2 * w + 2 * (a * w) + 4 * (b * w) + 3 * (a * w * (b * w)))) + 5

/-- `rtCost` is the polynomial `rtE` at the parameters of the root. -/
lemma rtCost_eq (N : RtN) (Z cg cf : ℕ) :
    rtCost N Z cg cf = rtE N.Lr N.Lc (2 ^ N.Lr) (2 ^ N.Lc) N.w Z (cB Z) cg cf := by
  unfold rtCost decsCost prepBound rtLen rtE
  rw [pow_succ 2 N.Lr, pow_succ 2 N.Lc]
  ring

/-- `rtE` is monotone in the label widths and in the costs. -/
lemma rtE_mono {x y a b w Z c g f x' y' c' g' f' : ℕ} (hx : x ≤ x') (hy : y ≤ y') (hc : c ≤ c')
    (hg : g ≤ g') (hf : f ≤ f') : rtE x y a b w Z c g f ≤ rtE x' y' a b w Z c' g' f' := by
  unfold rtE
  gcongr

/-- The polynomial `rtE` at `x = y = Z` and costs `K + 1` is dominated coefficientwise. -/
lemma rtE_le (a b w Z K : ℕ) :
    rtE Z Z a b w Z (K + 1) (K + 1) (K + 1) ≤
      200 * ((a + 1) * (b + 1) * (w + 1) ^ 2) * ((Z + 1) * (K + 1)) := by
  unfold rtE
  zify
  rw [← sub_nonneg]
  ring_nf
  positivity

/-- **A simple bound for the cost of the description of the root**: for `L_r + 1 ≤ Z` and
`L_c + 1 ≤ Z`, `rtCost` is at most `200 (2^{L_r} + 1)(2^{L_c} + 1)(w + 1)² (Z + 1)` times
`cB Z + c_g + c_f + 1`. -/
theorem rtCost_le (N : RtN) {Z cg cf : ℕ} (hLr : N.Lr + 1 ≤ Z) (hLc : N.Lc + 1 ≤ Z) :
    rtCost N Z cg cf ≤ 200 * ((2 ^ N.Lr + 1) * (2 ^ N.Lc + 1) * (N.w + 1) ^ 2) *
      ((Z + 1) * (cB Z + cg + cf + 1)) := by
  rw [rtCost_eq]
  calc rtE N.Lr N.Lc (2 ^ N.Lr) (2 ^ N.Lc) N.w Z (cB Z) cg cf
      ≤ rtE Z Z (2 ^ N.Lr) (2 ^ N.Lc) N.w Z (cB Z + cg + cf + 1) (cB Z + cg + cf + 1)
          (cB Z + cg + cf + 1) := rtE_mono (by omega) (by omega) (by omega) (by omega) (by omega)
    _ ≤ _ := rtE_le (2 ^ N.Lr) (2 ^ N.Lc) N.w Z (cB Z + cg + cf)

/-- **A simple bound for the number of gates of the root outside the root call.** -/
theorem rtLen_le (N : RtN) : rtLen N ≤ 16 * ((2 ^ N.Lr + 1) * (2 ^ N.Lc + 1) * (N.w + 1) ^ 2) := by
  unfold rtLen
  rw [pow_succ 2 N.Lr, pow_succ 2 N.Lc]
  generalize 2 ^ N.Lr = a
  generalize 2 ^ N.Lc = b
  zify
  rw [← sub_nonneg]
  ring_nf
  positivity

/-- **The cost of the generator of the description of the root**, for `sz < 2^Z`, a numbering
of cost at most `c_g` on the ranks of the root's wires and matrix entries of cost at most
`c_f`. -/
theorem rootPrgR_cost_le {Z cg cf : ℕ} (N : RtN) (gR : ℕ → Cnt ℕ)
    (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cP : Prg CRule ℕ) (hZ : N.sz < 2 ^ Z)
    (hg : ∀ a, a ≤ (rtOff N).oAux → (gR a).cost ≤ cg)
    (hf : ∀ a b k k', a < 2 ^ N.Lr → b < 2 ^ N.Lc → k < N.w → k' < N.w →
      (fmR a b k k').cost ≤ cf) :
    (rootPrgR N gR fmR cP).cost ≤ rtCost N Z cg cf := by
  have c0 := offR_cost_le N hZ
  have c1 := decsR_cost_le N gR hZ hg
  have c2 := prepR_cost_le N gR fmR hZ hg hf
  have l := length_rootLists_le N gR fmR
  have hO : (offR N).val = rtOff N := rfl
  rw [List.length_append, List.length_reverse] at l
  simp only [rootPrgR, cost_bind, hO, appendC_cost, reverseC_cost, Amp.gatesN_cost,
    Amp.seqN_cost, appendC_val]
  unfold rtCost
  omega

/-- **The cost of the generator of the root from a generator of the root call**: the offsets,
the description of the root call on the numbering `placedR`, and `rtCost`. -/
theorem rootGenR_cost_le {Z cg cf : ℕ} (N : RtN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (cG : CallRec.NGen) (gR : ℕ → Cnt ℕ) (hZ : N.sz < 2 ^ Z)
    (hg : ∀ a, a ≤ (rtOff N).oAux → (gR a).cost ≤ cg)
    (hf : ∀ a b k k', a < 2 ^ N.Lr → b < 2 ^ N.Lc → k < N.w → k' < N.w →
      (fmR a b k k').cost ≤ cf) :
    (rootGenR N fmR cG gR).cost ≤
      (N.Lr + N.Lc + 27) * cB Z + (cG (placedR (rtOff N) gR)).cost + rtCost N Z cg cf := by
  have c0 := offR_cost_le N hZ
  have hO : (offR N).val = rtOff N := rfl
  simp only [rootGenR, cost_bind, hO]
  have c1 := rootPrgR_cost_le N gR fmR (cG (placedR (rtOff N) gR)).val hZ hg hf
  omega

/-- The size of the description of the root from a generator of the root call. -/
theorem rootGenR_size_le (N : RtN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen)
    (gR : ℕ → Cnt ℕ) :
    Prg.size CRule.sem (rootGenR N fmR cG gR).val ≤
      Prg.size CRule.sem (cG (placedR (rtOff N) gR)).val + rtLen N + 4 := by
  have hO : (offR N).val = rtOff N := rfl
  simp only [rootGenR, val_bind, hO]
  exact rootPrgR_size_le N gR fmR _

/-- The work of the controller on the description of the root from a generator of the root
call. -/
theorem rootGenR_work_le (wc : ℕ) (N : RtN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (cG : CallRec.NGen) (gR : ℕ → Cnt ℕ) :
    Prg.work CRule.sem wc (rootGenR N fmR cG gR).val ≤
      Prg.work CRule.sem wc (cG (placedR (rtOff N) gR)).val + wc * rtLen N + 4 := by
  have hO : (offR N).val = rtOff N := rfl
  simp only [rootGenR, val_bind, hO]
  exact rootPrgR_work_le wc N gR fmR _

/-- The number of gates of the description of the root from a generator of the root call. -/
theorem rootGenR_nGates_le (N : RtN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen)
    (gR : ℕ → Cnt ℕ) :
    Prg.nGates (rootGenR N fmR cG gR).val ≤
      Prg.nGates (cG (placedR (rtOff N) gR)).val + rtLen N := by
  have hO : (offR N).val = rtOff N := rfl
  simp only [rootGenR, val_bind, hO]
  exact rootPrgR_nGates_le N gR fmR _

end Costs

end Root

end Gen

end Graded
