import GradedSynthesis.Gen.PrgLeafRule

/-!
# The generator of the compact description of a leaf-level call (Section 7.1; Theorem 2.2)

The leaf-level call `Level.Plan.leafC desc` is the selected leaf call of Section 7.1 placed on the
canonical wires of a call (`Lf.circ`, `Lf.circ_eq`): the gates of the first lookup, the
consumption of the first phase state with the corrections `Lf.corr D false` (Eq. (160) with the
reads of Eq. (221)), the gates after it, the interpreter of the leaf code and the gates of the
second lookup, the consumption of the second phase state with `Lf.corr D true`, and the gates
after it (`SelLeaf.call_eq`). This file generates its compact description (`Gen.Prg CRule ℕ`):

* `placeR`, **`placeR_val`**: the placement `Lf.place` of the wires of the selected leaf call on
  the canonical wires, on ranks (a piecewise translation of the ranks);
* `leafCallR`, **`leafCallR_val`**: the description of the selected leaf call with the two
  consumptions and their correction rules `lfRuleR`, for a counted numbering of its wires on
  their ranks; `lfRuleR_val_place`: the rules with the wires numbered through the placement;
* `leafCR`, **`leafCR_val`**: the description of the placed call `Lf.circ (Micro.decPB B …) D`
  from a counted numbering `wR` of the canonical wires on their ranks (through `placeR`) and a
  counted family `dR` of the bits of the leaf strings;
* **`leafCR_val_leafC`**: for the layout `l`, the description of the leaf-level call
  `Plan.leafC desc` (interpreter `Micro.decP7`).
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Gen

open Exec

namespace PrgLeaf

open _root_.Graded.LeafCall (wd)

/-! ### The placement on ranks -/

/-- **The placement of the selected leaf call on the canonical wires on ranks** (`Lf.place`): the
interpreter's modes, program register, persistent wires and temporaries, the workspace, the
label, the address, the ports and low indicators and the resources are translated blockwise. -/
def placeR (o : LfOff) (r : ℕ) : Cnt ℕ := do
  let c₁ ← ltC r o.np
  if c₁ then do
    let c₂ ← ltC r 2
    if c₂ then addN o.bMd r
    else do
      let c₃ ← ltC r o.sPer
      if c₃ then do
        let d ← subC r 2
        addN o.bSc d
      else do
        let c₄ ← ltC r o.sTmp
        if c₄ then do
          let d ← subC r o.sPer
          addN o.bPer d
        else do
          let d ← subC r o.sTmp
          addN o.bTmp d
  else do
    let c₅ ← ltC r o.s0
    if c₅ then do
      let d ← subC r o.np
      addN o.L d
    else do
      let c₆ ← ltC r o.sLi
      if c₆ then subC r o.s0
      else do
        let c₇ ← ltC r o.sLk
        if c₇ then do
          let d ← subC r o.sLi
          addN o.R d
        else do
          let c₈ ← ltC r o.sRes
          if c₈ then do
            let d ← subC r o.sLk
            addN o.bLk d
          else do
            let d ← subC r o.sRes
            addN o.bRes d

/-- The rank of the outer label bit `i` in the read-only region is `i`. -/
lemma rk_eLab {Lr Lc Li : ℕ} (i : Fin (Lr + Lc + Li)) :
    ((Rk.rk (_root_.Graded.Level.RoC.eLab i : Fin Lr ⊕ (Fin Lc ⊕ Fin Li)) :
      Fin (Rk.card (Fin Lr ⊕ (Fin Lc ⊕ Fin Li)))) : ℕ) = i := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k
    · have e : _root_.Graded.Level.RoC.eLab (Fin.castAdd Li (Fin.castAdd Lc k')) =
          (Sum.inl k' : Fin Lr ⊕ (Fin Lc ⊕ Fin Li)) := by
        simp [_root_.Graded.Level.RoC.eLab]
      rw [e]; rfl
    · have e : _root_.Graded.Level.RoC.eLab (Fin.castAdd Li (Fin.natAdd Lr k')) =
          (Sum.inr (Sum.inl k') : Fin Lr ⊕ (Fin Lc ⊕ Fin Li)) := by
        simp [_root_.Graded.Level.RoC.eLab]
      rw [e]; rfl
  · have e : _root_.Graded.Level.RoC.eLab (Fin.natAdd (Lr + Lc) k) =
        (Sum.inr (Sum.inr k) : Fin Lr ⊕ (Fin Lc ⊕ Fin Li)) := by
      simp [_root_.Graded.Level.RoC.eLab]
    rw [e]
    show Lr + (Lc + (k : ℕ)) = Lr + Lc + k
    omega

section PlFields

variable (bexp m K Lr Lc Li ah al : ℕ)

/-- The number of the interpreter's temporaries. -/
local notation "TL" => _root_.Graded.Micro.tL bexp m K

/-- The number of wires of the read-only workspace. -/
local notation "RX" =>
  Rk.card (_root_.Graded.Level.Lf.RoX Lr Lc Li (_root_.Graded.Level.Lf.kw ah al K))

/-- The number of the interpreter's wires: modes, program, leaf data, temporaries. -/
lemma np_eq : (Micro.iwOff bexp m K).card + 5 = 2 + (K + (m + 1 + bexp)) + TL := by
  rw [← Micro.card_PLT]; rfl

lemma lfOff_np' : (lfOff bexp m K Lr Lc Li ah al).np = 2 + (K + (m + 1 + bexp)) + TL := by
  rw [lfOff_np]; rfl

lemma lfOff_s0' : (lfOff bexp m K Lr Lc Li ah al).s0 = 2 + (K + (m + 1 + bexp)) + TL + RX := by
  rw [lfOff_s0]; rfl

lemma lfOff_sPer : (lfOff bexp m K Lr Lc Li ah al).sPer = 2 + K := by lf_offsets

lemma lfOff_sTmp : (lfOff bexp m K Lr Lc Li ah al).sTmp = 2 + K + (m + 1 + bexp) := by lf_offsets

lemma lfOff_sLi : (lfOff bexp m K Lr Lc Li ah al).sLi =
    2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li) := by
  have := np_eq bexp m K
  have := Nat.two_pow_pos Lr
  have := Nat.two_pow_pos Lc
  have := Nat.two_pow_pos al
  rw [card_RoX]; lf_offsets; omega

lemma lfOff_sLk : (lfOff bexp m K Lr Lc Li ah al).sLk =
    2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li) + (ah + al) := by
  have := np_eq bexp m K
  have := Nat.two_pow_pos Lr
  have := Nat.two_pow_pos Lc
  have := Nat.two_pow_pos al
  rw [card_RoX]; lf_offsets; omega

lemma lfOff_sRes : (lfOff bexp m K Lr Lc Li ah al).sRes =
    2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li) + (ah + al) +
      (wd ah al K + (wd ah al K + 2 ^ al)) := by
  have := np_eq bexp m K
  have := Nat.two_pow_pos Lr
  have := Nat.two_pow_pos Lc
  have := Nat.two_pow_pos al
  rw [card_RoX]; lf_offsets; omega

lemma lfOff_R : (lfOff bexp m K Lr Lc Li ah al).R = Lr + Lc + Li + RX := by
  have := np_eq bexp m K
  have := Nat.two_pow_pos Lr
  have := Nat.two_pow_pos Lc
  have := Nat.two_pow_pos al
  rw [card_RoX]; lf_offsets; omega

lemma lfOff_bMd : (lfOff bexp m K Lr Lc Li ah al).bMd = Lr + Lc + Li + RX + (ah + al) := by
  have := np_eq bexp m K
  have := Nat.two_pow_pos Lr
  have := Nat.two_pow_pos Lc
  have := Nat.two_pow_pos al
  rw [card_RoX]; lf_offsets; omega

lemma lfOff_bPer : (lfOff bexp m K Lr Lc Li ah al).bPer =
    Lr + Lc + Li + RX + (ah + al) + 2 := by
  have := np_eq bexp m K
  have := Nat.two_pow_pos Lr
  have := Nat.two_pow_pos Lc
  have := Nat.two_pow_pos al
  rw [card_RoX]; lf_offsets; omega

lemma lfOff_bRes : (lfOff bexp m K Lr Lc Li ah al).bRes =
    Lr + Lc + Li + RX + (ah + al) + 2 + (m + 1 + bexp) := by
  have := np_eq bexp m K
  have := Nat.two_pow_pos Lr
  have := Nat.two_pow_pos Lc
  have := Nat.two_pow_pos al
  rw [card_RoX]; lf_offsets; omega

lemma lfOff_bSc : (lfOff bexp m K Lr Lc Li ah al).bSc =
    Lr + Lc + Li + RX + (ah + al) + 2 + (m + 1 + bexp) +
      (wd ah al K + wd ah al K + (wd ah al K + wd ah al K)) := by
  have := np_eq bexp m K
  have := Nat.two_pow_pos Lr
  have := Nat.two_pow_pos Lc
  have := Nat.two_pow_pos al
  rw [card_RoX]; lf_offsets; omega

lemma lfOff_bTmp : (lfOff bexp m K Lr Lc Li ah al).bTmp =
    Lr + Lc + Li + RX + (ah + al) + 2 + (m + 1 + bexp) +
      (wd ah al K + wd ah al K + (wd ah al K + wd ah al K)) + K := by
  have := np_eq bexp m K
  have := Nat.two_pow_pos Lr
  have := Nat.two_pow_pos Lc
  have := Nat.two_pow_pos al
  rw [card_RoX]; lf_offsets; omega

lemma lfOff_bLk : (lfOff bexp m K Lr Lc Li ah al).bLk =
    Lr + Lc + Li + RX + (ah + al) + 2 + (m + 1 + bexp) +
      (wd ah al K + wd ah al K + (wd ah al K + wd ah al K)) + K + TL := by
  have := np_eq bexp m K
  have := Nat.two_pow_pos Lr
  have := Nat.two_pow_pos Lc
  have := Nat.two_pow_pos al
  rw [card_RoX]; lf_offsets; omega

end PlFields

section Place

variable {bexp m K Lr Lc Li ah al : ℕ}

/-- The wires of the selected leaf call of a leaf-level call. -/
local notation "LW" => _root_.Graded.Level.Lf.LfW bexp m K Lr Lc Li ah al

/-- The canonical wires of a leaf-level call. -/
local notation "LC" => _root_.Graded.Level.Lf.LfCW bexp m K Lr Lc Li ah al

/-- The rank of a wire of the selected leaf call, as a number. -/
local notation "rkW" v:max => ((Rk.rk (v : LW) : Fin (Rk.card LW)) : ℕ)

/-- The rank of a canonical wire, as a number. -/
local notation "rkC" v:max => ((Rk.rk (v : LC) : Fin (Rk.card LC)) : ℕ)

/-- The number of the interpreter's temporaries. -/
local notation "TL" => _root_.Graded.Micro.tL bexp m K

/-- The number of wires of the read-only workspace. -/
local notation "RX" =>
  Rk.card (_root_.Graded.Level.Lf.RoX Lr Lc Li (_root_.Graded.Level.Lf.kw ah al K))

/-- The offsets. -/
local notation "𝒪" => lfOff bexp m K Lr Lc Li ah al

/-- The placement on ranks: a mode wire. -/
lemma placeR_md (μ : Fin 2) :
    (placeR 𝒪 (rkW (Sum.inl (Sum.inl (Sum.inl (Sum.inl μ))) : LW))).val =
      rkC (_root_.Graded.Level.Lf.place (Sum.inl (Sum.inl (Sum.inl (Sum.inl μ))) : LW)) := by
  have hnp := lfOff_np' bexp m K Lr Lc Li ah al
  have hs0 := lfOff_s0' bexp m K Lr Lc Li ah al
  have hsPer := lfOff_sPer bexp m K Lr Lc Li ah al
  have hsTmp := lfOff_sTmp bexp m K Lr Lc Li ah al
  have hsLi := lfOff_sLi bexp m K Lr Lc Li ah al
  have hsLk := lfOff_sLk bexp m K Lr Lc Li ah al
  have hsRes := lfOff_sRes bexp m K Lr Lc Li ah al
  have hR := lfOff_R bexp m K Lr Lc Li ah al
  have hbMd := lfOff_bMd bexp m K Lr Lc Li ah al
  have hbPer := lfOff_bPer bexp m K Lr Lc Li ah al
  have hbRes := lfOff_bRes bexp m K Lr Lc Li ah al
  have hbSc := lfOff_bSc bexp m K Lr Lc Li ah al
  have hbTmp := lfOff_bTmp bexp m K Lr Lc Li ah al
  have hbLk := lfOff_bLk bexp m K Lr Lc Li ah al
  have hL := lfOff_L bexp m K Lr Lc Li ah al
  have hpl : 0 < 2 ^ al := Nat.two_pow_pos al
  have e1 : (rkW (Sum.inl (Sum.inl (Sum.inl (Sum.inl μ))) : LW)) = (μ : ℕ) := rfl
  have e2 : (rkC (_root_.Graded.Level.Lf.place (Sum.inl (Sum.inl (Sum.inl (Sum.inl μ))) : LW))) =
      Lr + (Lc + Li) + RX + (ah + al) + (μ : ℕ) := rfl
  have hμ := μ.isLt
  have c1 : decide ((μ : ℕ) < (𝒪).np) = true := decide_eq_true (by omega)
  have c2 : decide ((μ : ℕ) < 2) = true := decide_eq_true hμ
  rw [e1, e2]
  simp only [placeR, val_bind, ltC_val, c1, c2, ↓reduceIte, addN_val]
  omega

/-- The placement on ranks: a bit of the program register. -/
lemma placeR_prog (p : Fin K) :
    (placeR 𝒪 (rkW (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl p)))) : LW))).val =
      rkC (_root_.Graded.Level.Lf.place (
        Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl p)))) : LW)) := by
  have hnp := lfOff_np' bexp m K Lr Lc Li ah al
  have hs0 := lfOff_s0' bexp m K Lr Lc Li ah al
  have hsPer := lfOff_sPer bexp m K Lr Lc Li ah al
  have hsTmp := lfOff_sTmp bexp m K Lr Lc Li ah al
  have hsLi := lfOff_sLi bexp m K Lr Lc Li ah al
  have hsLk := lfOff_sLk bexp m K Lr Lc Li ah al
  have hsRes := lfOff_sRes bexp m K Lr Lc Li ah al
  have hR := lfOff_R bexp m K Lr Lc Li ah al
  have hbMd := lfOff_bMd bexp m K Lr Lc Li ah al
  have hbPer := lfOff_bPer bexp m K Lr Lc Li ah al
  have hbRes := lfOff_bRes bexp m K Lr Lc Li ah al
  have hbSc := lfOff_bSc bexp m K Lr Lc Li ah al
  have hbTmp := lfOff_bTmp bexp m K Lr Lc Li ah al
  have hbLk := lfOff_bLk bexp m K Lr Lc Li ah al
  have hL := lfOff_L bexp m K Lr Lc Li ah al
  have hpl : 0 < 2 ^ al := Nat.two_pow_pos al
  have e1 : (rkW (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl p)))) : LW)) = 2 + (p : ℕ) := rfl
  have e2 : (rkC (_root_.Graded.Level.Lf.place
      (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl p)))) : LW))) =
      Lr + (Lc + Li) + RX + (ah + al) +
        (2 + (m + 1 + bexp + (2 * (wd ah al K + wd ah al K) + (p : ℕ)))) := rfl
  have hp := p.isLt
  have c1 : decide (2 + (p : ℕ) < (𝒪).np) = true := decide_eq_true (by omega)
  have c2 : decide (2 + (p : ℕ) < 2) = false := decide_eq_false (by omega)
  have c3 : decide (2 + (p : ℕ) < (𝒪).sPer) = true := decide_eq_true (by omega)
  rw [e1, e2]
  simp only [placeR, val_bind, ltC_val, c1, c2, c3, ↓reduceIte, Bool.false_eq_true, subC_val,
    addN_val]
  omega

/-- The placement on ranks: a leaf data wire. -/
lemma placeR_per (q : _root_.Graded.Micro.QL bexp m) :
    (placeR 𝒪 (rkW (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr q)))) : LW))).val =
      rkC (_root_.Graded.Level.Lf.place (
        Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr q)))) : LW)) := by
  have hnp := lfOff_np' bexp m K Lr Lc Li ah al
  have hs0 := lfOff_s0' bexp m K Lr Lc Li ah al
  have hsPer := lfOff_sPer bexp m K Lr Lc Li ah al
  have hsTmp := lfOff_sTmp bexp m K Lr Lc Li ah al
  have hsLi := lfOff_sLi bexp m K Lr Lc Li ah al
  have hsLk := lfOff_sLk bexp m K Lr Lc Li ah al
  have hsRes := lfOff_sRes bexp m K Lr Lc Li ah al
  have hR := lfOff_R bexp m K Lr Lc Li ah al
  have hbMd := lfOff_bMd bexp m K Lr Lc Li ah al
  have hbPer := lfOff_bPer bexp m K Lr Lc Li ah al
  have hbRes := lfOff_bRes bexp m K Lr Lc Li ah al
  have hbSc := lfOff_bSc bexp m K Lr Lc Li ah al
  have hbTmp := lfOff_bTmp bexp m K Lr Lc Li ah al
  have hbLk := lfOff_bLk bexp m K Lr Lc Li ah al
  have hL := lfOff_L bexp m K Lr Lc Li ah al
  have hpl : 0 < 2 ^ al := Nat.two_pow_pos al
  have e1 : (rkW (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr q)))) : LW)) =
      2 + (K + (Rk.rk q : ℕ)) := rfl
  have e2 : (rkC (_root_.Graded.Level.Lf.place
      (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr q)))) : LW))) =
      Lr + (Lc + Li) + RX + (ah + al) + (2 + (Rk.rk q : ℕ)) := rfl
  have hq : (Rk.rk q : ℕ) < m + 1 + bexp := (Rk.rk q).isLt
  have c1 : decide (2 + (K + (Rk.rk q : ℕ)) < (𝒪).np) = true := decide_eq_true (by omega)
  have c2 : decide (2 + (K + (Rk.rk q : ℕ)) < 2) = false := decide_eq_false (by omega)
  have c3 : decide (2 + (K + (Rk.rk q : ℕ)) < (𝒪).sPer) = false := decide_eq_false (by omega)
  have c4 : decide (2 + (K + (Rk.rk q : ℕ)) < (𝒪).sTmp) = true := decide_eq_true (by omega)
  rw [e1, e2]
  simp only [placeR, val_bind, ltC_val, c1, c2, c3, c4, ↓reduceIte, Bool.false_eq_true, subC_val,
    addN_val]
  omega

/-- The placement on ranks: a temporary of the interpreter. -/
lemma placeR_tmp (τ : Fin TL) :
    (placeR 𝒪 (rkW (Sum.inl (Sum.inl (Sum.inr τ)) : LW))).val =
      rkC (_root_.Graded.Level.Lf.place (Sum.inl (Sum.inl (Sum.inr τ)) : LW)) := by
  have hnp := lfOff_np' bexp m K Lr Lc Li ah al
  have hs0 := lfOff_s0' bexp m K Lr Lc Li ah al
  have hsPer := lfOff_sPer bexp m K Lr Lc Li ah al
  have hsTmp := lfOff_sTmp bexp m K Lr Lc Li ah al
  have hsLi := lfOff_sLi bexp m K Lr Lc Li ah al
  have hsLk := lfOff_sLk bexp m K Lr Lc Li ah al
  have hsRes := lfOff_sRes bexp m K Lr Lc Li ah al
  have hR := lfOff_R bexp m K Lr Lc Li ah al
  have hbMd := lfOff_bMd bexp m K Lr Lc Li ah al
  have hbPer := lfOff_bPer bexp m K Lr Lc Li ah al
  have hbRes := lfOff_bRes bexp m K Lr Lc Li ah al
  have hbSc := lfOff_bSc bexp m K Lr Lc Li ah al
  have hbTmp := lfOff_bTmp bexp m K Lr Lc Li ah al
  have hbLk := lfOff_bLk bexp m K Lr Lc Li ah al
  have hL := lfOff_L bexp m K Lr Lc Li ah al
  have hpl : 0 < 2 ^ al := Nat.two_pow_pos al
  have e1 : (rkW (Sum.inl (Sum.inl (Sum.inr τ)) : LW)) = 2 + (K + (m + 1 + bexp)) + (τ : ℕ) :=
    rfl
  have e2 : (rkC (_root_.Graded.Level.Lf.place (Sum.inl (Sum.inl (Sum.inr τ)) : LW))) =
      Lr + (Lc + Li) + RX + (ah + al) +
        (2 + (m + 1 + bexp + (2 * (wd ah al K + wd ah al K) + (K + (τ : ℕ))))) := rfl
  have hτ := τ.isLt
  have c1 : decide (2 + (K + (m + 1 + bexp)) + (τ : ℕ) < (𝒪).np) = true :=
    decide_eq_true (by omega)
  have c2 : decide (2 + (K + (m + 1 + bexp)) + (τ : ℕ) < 2) = false :=
    decide_eq_false (by omega)
  have c3 : decide (2 + (K + (m + 1 + bexp)) + (τ : ℕ) < (𝒪).sPer) = false :=
    decide_eq_false (by omega)
  have c4 : decide (2 + (K + (m + 1 + bexp)) + (τ : ℕ) < (𝒪).sTmp) = false :=
    decide_eq_false (by omega)
  rw [e1, e2]
  simp only [placeR, val_bind, ltC_val, c1, c2, c3, c4, ↓reduceIte, Bool.false_eq_true, subC_val,
    addN_val]
  omega

/-- The placement on ranks: a wire of the read-only workspace. -/
lemma placeR_ws (c : _root_.Graded.Level.Lf.RoX Lr Lc Li (_root_.Graded.Level.Lf.kw ah al K)) :
    (placeR 𝒪 (rkW (Sum.inl (Sum.inr c) : LW))).val =
      rkC (_root_.Graded.Level.Lf.place (Sum.inl (Sum.inr c) : LW)) := by
  have hnp := lfOff_np' bexp m K Lr Lc Li ah al
  have hs0 := lfOff_s0' bexp m K Lr Lc Li ah al
  have hsPer := lfOff_sPer bexp m K Lr Lc Li ah al
  have hsTmp := lfOff_sTmp bexp m K Lr Lc Li ah al
  have hsLi := lfOff_sLi bexp m K Lr Lc Li ah al
  have hsLk := lfOff_sLk bexp m K Lr Lc Li ah al
  have hsRes := lfOff_sRes bexp m K Lr Lc Li ah al
  have hR := lfOff_R bexp m K Lr Lc Li ah al
  have hbMd := lfOff_bMd bexp m K Lr Lc Li ah al
  have hbPer := lfOff_bPer bexp m K Lr Lc Li ah al
  have hbRes := lfOff_bRes bexp m K Lr Lc Li ah al
  have hbSc := lfOff_bSc bexp m K Lr Lc Li ah al
  have hbTmp := lfOff_bTmp bexp m K Lr Lc Li ah al
  have hbLk := lfOff_bLk bexp m K Lr Lc Li ah al
  have hL := lfOff_L bexp m K Lr Lc Li ah al
  have hpl : 0 < 2 ^ al := Nat.two_pow_pos al
  have e1 : (rkW (Sum.inl (Sum.inr c) : LW)) = 2 + (K + (m + 1 + bexp)) + TL + (Rk.rk c : ℕ) :=
    rfl
  have e2 : (rkC (_root_.Graded.Level.Lf.place (Sum.inl (Sum.inr c) : LW))) =
      Lr + (Lc + Li) + (Rk.rk c : ℕ) := rfl
  have hc : (Rk.rk c : ℕ) < RX := (Rk.rk c).isLt
  have c1 : decide (2 + (K + (m + 1 + bexp)) + TL + (Rk.rk c : ℕ) < (𝒪).np) = false :=
    decide_eq_false (by omega)
  have c5 : decide (2 + (K + (m + 1 + bexp)) + TL + (Rk.rk c : ℕ) < (𝒪).s0) = true :=
    decide_eq_true (by omega)
  rw [e1, e2]
  simp only [placeR, val_bind, ltC_val, c1, c5, ↓reduceIte, Bool.false_eq_true, subC_val,
    addN_val]
  omega

/-- The placement on ranks: a bit of the outer label. -/
lemma placeR_lab (i : Fin (Lr + Lc + Li)) :
    (placeR 𝒪 (rkW (Sum.inr (Sum.inl i) : LW))).val =
      rkC (_root_.Graded.Level.Lf.place (Sum.inr (Sum.inl i) : LW)) := by
  have hnp := lfOff_np' bexp m K Lr Lc Li ah al
  have hs0 := lfOff_s0' bexp m K Lr Lc Li ah al
  have hsPer := lfOff_sPer bexp m K Lr Lc Li ah al
  have hsTmp := lfOff_sTmp bexp m K Lr Lc Li ah al
  have hsLi := lfOff_sLi bexp m K Lr Lc Li ah al
  have hsLk := lfOff_sLk bexp m K Lr Lc Li ah al
  have hsRes := lfOff_sRes bexp m K Lr Lc Li ah al
  have hR := lfOff_R bexp m K Lr Lc Li ah al
  have hbMd := lfOff_bMd bexp m K Lr Lc Li ah al
  have hbPer := lfOff_bPer bexp m K Lr Lc Li ah al
  have hbRes := lfOff_bRes bexp m K Lr Lc Li ah al
  have hbSc := lfOff_bSc bexp m K Lr Lc Li ah al
  have hbTmp := lfOff_bTmp bexp m K Lr Lc Li ah al
  have hbLk := lfOff_bLk bexp m K Lr Lc Li ah al
  have hL := lfOff_L bexp m K Lr Lc Li ah al
  have hpl : 0 < 2 ^ al := Nat.two_pow_pos al
  have e1 : (rkW (Sum.inr (Sum.inl i) : LW)) = 2 + (K + (m + 1 + bexp)) + TL + RX + (i : ℕ) :=
    rfl
  have e2 : (rkC (_root_.Graded.Level.Lf.place (Sum.inr (Sum.inl i) : LW))) =
      ((Rk.rk (_root_.Graded.Level.RoC.eLab i : Fin Lr ⊕ (Fin Lc ⊕ Fin Li)) :
        Fin (Rk.card (Fin Lr ⊕ (Fin Lc ⊕ Fin Li)))) : ℕ) := rfl
  have hi := i.isLt
  have c1 : decide (2 + (K + (m + 1 + bexp)) + TL + RX + (i : ℕ) < (𝒪).np) = false :=
    decide_eq_false (by omega)
  have c5 : decide (2 + (K + (m + 1 + bexp)) + TL + RX + (i : ℕ) < (𝒪).s0) = false :=
    decide_eq_false (by omega)
  have c6 : decide (2 + (K + (m + 1 + bexp)) + TL + RX + (i : ℕ) < (𝒪).sLi) = true :=
    decide_eq_true (by omega)
  rw [e1, e2, rk_eLab]
  simp only [placeR, val_bind, ltC_val, c1, c5, c6, ↓reduceIte, Bool.false_eq_true, subC_val]
  omega

/-- The placement on ranks: a bit of the high address. -/
lemma placeR_hi (a : Fin ah) :
    (placeR 𝒪 (rkW (Sum.inr (Sum.inr (Sum.inl a)) : LW))).val =
      rkC (_root_.Graded.Level.Lf.place (Sum.inr (Sum.inr (Sum.inl a)) : LW)) := by
  have hnp := lfOff_np' bexp m K Lr Lc Li ah al
  have hs0 := lfOff_s0' bexp m K Lr Lc Li ah al
  have hsPer := lfOff_sPer bexp m K Lr Lc Li ah al
  have hsTmp := lfOff_sTmp bexp m K Lr Lc Li ah al
  have hsLi := lfOff_sLi bexp m K Lr Lc Li ah al
  have hsLk := lfOff_sLk bexp m K Lr Lc Li ah al
  have hsRes := lfOff_sRes bexp m K Lr Lc Li ah al
  have hR := lfOff_R bexp m K Lr Lc Li ah al
  have hbMd := lfOff_bMd bexp m K Lr Lc Li ah al
  have hbPer := lfOff_bPer bexp m K Lr Lc Li ah al
  have hbRes := lfOff_bRes bexp m K Lr Lc Li ah al
  have hbSc := lfOff_bSc bexp m K Lr Lc Li ah al
  have hbTmp := lfOff_bTmp bexp m K Lr Lc Li ah al
  have hbLk := lfOff_bLk bexp m K Lr Lc Li ah al
  have hL := lfOff_L bexp m K Lr Lc Li ah al
  have hpl : 0 < 2 ^ al := Nat.two_pow_pos al
  have e1 : (rkW (Sum.inr (Sum.inr (Sum.inl a)) : LW)) =
      2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (a : ℕ)) := rfl
  have e2 : (rkC (_root_.Graded.Level.Lf.place (Sum.inr (Sum.inr (Sum.inl a)) : LW))) =
      Lr + (Lc + Li) + RX + (a : ℕ) := rfl
  have ha := a.isLt
  have c1 : decide (2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (a : ℕ)) < (𝒪).np) =
      false := decide_eq_false (by omega)
  have c5 : decide (2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (a : ℕ)) < (𝒪).s0) =
      false := decide_eq_false (by omega)
  have c6 : decide (2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (a : ℕ)) < (𝒪).sLi) =
      false := decide_eq_false (by omega)
  have c7 : decide (2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (a : ℕ)) < (𝒪).sLk) =
      true := decide_eq_true (by omega)
  rw [e1, e2]
  simp only [placeR, val_bind, ltC_val, c1, c5, c6, c7, ↓reduceIte, Bool.false_eq_true,
    subC_val, addN_val]
  omega

/-- The placement on ranks: a bit of the low address. -/
lemma placeR_lo (b : Fin al) :
    (placeR 𝒪 (rkW (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : LW))).val =
      rkC (_root_.Graded.Level.Lf.place (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : LW)) := by
  have hnp := lfOff_np' bexp m K Lr Lc Li ah al
  have hs0 := lfOff_s0' bexp m K Lr Lc Li ah al
  have hsPer := lfOff_sPer bexp m K Lr Lc Li ah al
  have hsTmp := lfOff_sTmp bexp m K Lr Lc Li ah al
  have hsLi := lfOff_sLi bexp m K Lr Lc Li ah al
  have hsLk := lfOff_sLk bexp m K Lr Lc Li ah al
  have hsRes := lfOff_sRes bexp m K Lr Lc Li ah al
  have hR := lfOff_R bexp m K Lr Lc Li ah al
  have hbMd := lfOff_bMd bexp m K Lr Lc Li ah al
  have hbPer := lfOff_bPer bexp m K Lr Lc Li ah al
  have hbRes := lfOff_bRes bexp m K Lr Lc Li ah al
  have hbSc := lfOff_bSc bexp m K Lr Lc Li ah al
  have hbTmp := lfOff_bTmp bexp m K Lr Lc Li ah al
  have hbLk := lfOff_bLk bexp m K Lr Lc Li ah al
  have hL := lfOff_L bexp m K Lr Lc Li ah al
  have hpl : 0 < 2 ^ al := Nat.two_pow_pos al
  have e1 : (rkW (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : LW)) =
      2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (ah + (b : ℕ))) := rfl
  have e2 : (rkC (_root_.Graded.Level.Lf.place (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : LW))) =
      Lr + (Lc + Li) + RX + (ah + (b : ℕ)) := rfl
  have hb := b.isLt
  have c1 : decide (2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (ah + (b : ℕ))) <
      (𝒪).np) = false := decide_eq_false (by omega)
  have c5 : decide (2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (ah + (b : ℕ))) <
      (𝒪).s0) = false := decide_eq_false (by omega)
  have c6 : decide (2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (ah + (b : ℕ))) <
      (𝒪).sLi) = false := decide_eq_false (by omega)
  have c7 : decide (2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (ah + (b : ℕ))) <
      (𝒪).sLk) = true := decide_eq_true (by omega)
  rw [e1, e2]
  simp only [placeR, val_bind, ltC_val, c1, c5, c6, c7, ↓reduceIte, Bool.false_eq_true,
    subC_val, addN_val]
  omega

/-- The placement on ranks: a wire of the first port. -/
lemma placeR_pa (t : Fin (wd ah al K)) :
    (placeR 𝒪 (rkW (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) : LW))).val =
      rkC (_root_.Graded.Level.Lf.place (
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) : LW)) := by
  have hnp := lfOff_np' bexp m K Lr Lc Li ah al
  have hs0 := lfOff_s0' bexp m K Lr Lc Li ah al
  have hsPer := lfOff_sPer bexp m K Lr Lc Li ah al
  have hsTmp := lfOff_sTmp bexp m K Lr Lc Li ah al
  have hsLi := lfOff_sLi bexp m K Lr Lc Li ah al
  have hsLk := lfOff_sLk bexp m K Lr Lc Li ah al
  have hsRes := lfOff_sRes bexp m K Lr Lc Li ah al
  have hR := lfOff_R bexp m K Lr Lc Li ah al
  have hbMd := lfOff_bMd bexp m K Lr Lc Li ah al
  have hbPer := lfOff_bPer bexp m K Lr Lc Li ah al
  have hbRes := lfOff_bRes bexp m K Lr Lc Li ah al
  have hbSc := lfOff_bSc bexp m K Lr Lc Li ah al
  have hbTmp := lfOff_bTmp bexp m K Lr Lc Li ah al
  have hbLk := lfOff_bLk bexp m K Lr Lc Li ah al
  have hL := lfOff_L bexp m K Lr Lc Li ah al
  have hpl : 0 < 2 ^ al := Nat.two_pow_pos al
  have e1 : (rkW (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) : LW)) =
      2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (ah + (al + (t : ℕ)))) := rfl
  have e2 : (rkC (_root_.Graded.Level.Lf.place
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) : LW))) =
      Lr + (Lc + Li) + RX + (ah + al) +
        (2 + (m + 1 + bexp + (2 * (wd ah al K + wd ah al K) + (K + TL + (t : ℕ))))) := rfl
  have ht := t.isLt
  have c1 : decide (2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (ah + (al + (t : ℕ))))
      < (𝒪).np) = false := decide_eq_false (by omega)
  have c5 : decide (2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (ah + (al + (t : ℕ))))
      < (𝒪).s0) = false := decide_eq_false (by omega)
  have c6 : decide (2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (ah + (al + (t : ℕ))))
      < (𝒪).sLi) = false := decide_eq_false (by omega)
  have c7 : decide (2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (ah + (al + (t : ℕ))))
      < (𝒪).sLk) = false := decide_eq_false (by omega)
  have c8 : decide (2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (ah + (al + (t : ℕ))))
      < (𝒪).sRes) = true := decide_eq_true (by omega)
  rw [e1, e2]
  simp only [placeR, val_bind, ltC_val, c1, c5, c6, c7, c8, ↓reduceIte, Bool.false_eq_true,
    subC_val, addN_val]
  omega

/-- The placement on ranks: a wire of the second port. -/
lemma placeR_pb (t : Fin (wd ah al K)) :
    (placeR 𝒪 (rkW (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))) : LW))).val =
      rkC (_root_.Graded.Level.Lf.place (
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))) : LW)) := by
  have hnp := lfOff_np' bexp m K Lr Lc Li ah al
  have hs0 := lfOff_s0' bexp m K Lr Lc Li ah al
  have hsPer := lfOff_sPer bexp m K Lr Lc Li ah al
  have hsTmp := lfOff_sTmp bexp m K Lr Lc Li ah al
  have hsLi := lfOff_sLi bexp m K Lr Lc Li ah al
  have hsLk := lfOff_sLk bexp m K Lr Lc Li ah al
  have hsRes := lfOff_sRes bexp m K Lr Lc Li ah al
  have hR := lfOff_R bexp m K Lr Lc Li ah al
  have hbMd := lfOff_bMd bexp m K Lr Lc Li ah al
  have hbPer := lfOff_bPer bexp m K Lr Lc Li ah al
  have hbRes := lfOff_bRes bexp m K Lr Lc Li ah al
  have hbSc := lfOff_bSc bexp m K Lr Lc Li ah al
  have hbTmp := lfOff_bTmp bexp m K Lr Lc Li ah al
  have hbLk := lfOff_bLk bexp m K Lr Lc Li ah al
  have hL := lfOff_L bexp m K Lr Lc Li ah al
  have hpl : 0 < 2 ^ al := Nat.two_pow_pos al
  have e1 : (rkW (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))) : LW)) =
      2 + (K + (m + 1 + bexp)) + TL + RX +
        (Lr + Lc + Li + (ah + (al + (wd ah al K + (t : ℕ))))) := rfl
  have e2 : (rkC (_root_.Graded.Level.Lf.place
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))) : LW))) =
      Lr + (Lc + Li) + RX + (ah + al) +
        (2 + (m + 1 + bexp + (2 * (wd ah al K + wd ah al K) +
          (K + TL + (wd ah al K + (t : ℕ)))))) := rfl
  have ht := t.isLt
  have c1 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (t : ℕ))))) < (𝒪).np) = false :=
    decide_eq_false (by omega)
  have c5 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (t : ℕ))))) < (𝒪).s0) = false :=
    decide_eq_false (by omega)
  have c6 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (t : ℕ))))) < (𝒪).sLi) = false :=
    decide_eq_false (by omega)
  have c7 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (t : ℕ))))) < (𝒪).sLk) = false :=
    decide_eq_false (by omega)
  have c8 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (t : ℕ))))) < (𝒪).sRes) = true :=
    decide_eq_true (by omega)
  rw [e1, e2]
  simp only [placeR, val_bind, ltC_val, c1, c5, c6, c7, c8, ↓reduceIte, Bool.false_eq_true,
    subC_val, addN_val]
  omega

/-- The placement on ranks: a low indicator. -/
lemma placeR_ind (β : Bits (Fin al)) :
    (placeR 𝒪 (rkW (
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl β)))))) : LW))).val =
      rkC (_root_.Graded.Level.Lf.place (
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl β)))))) : LW)) := by
  have hnp := lfOff_np' bexp m K Lr Lc Li ah al
  have hs0 := lfOff_s0' bexp m K Lr Lc Li ah al
  have hsPer := lfOff_sPer bexp m K Lr Lc Li ah al
  have hsTmp := lfOff_sTmp bexp m K Lr Lc Li ah al
  have hsLi := lfOff_sLi bexp m K Lr Lc Li ah al
  have hsLk := lfOff_sLk bexp m K Lr Lc Li ah al
  have hsRes := lfOff_sRes bexp m K Lr Lc Li ah al
  have hR := lfOff_R bexp m K Lr Lc Li ah al
  have hbMd := lfOff_bMd bexp m K Lr Lc Li ah al
  have hbPer := lfOff_bPer bexp m K Lr Lc Li ah al
  have hbRes := lfOff_bRes bexp m K Lr Lc Li ah al
  have hbSc := lfOff_bSc bexp m K Lr Lc Li ah al
  have hbTmp := lfOff_bTmp bexp m K Lr Lc Li ah al
  have hbLk := lfOff_bLk bexp m K Lr Lc Li ah al
  have hL := lfOff_L bexp m K Lr Lc Li ah al
  have hpl : 0 < 2 ^ al := Nat.two_pow_pos al
  have e1 : (rkW (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl β)))))) : LW)) =
      2 + (K + (m + 1 + bexp)) + TL + RX +
        (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (Rk.rk β : ℕ)))))) := rfl
  have e2 : (rkC (_root_.Graded.Level.Lf.place
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl β)))))) : LW))) =
      Lr + (Lc + Li) + RX + (ah + al) +
        (2 + (m + 1 + bexp + (2 * (wd ah al K + wd ah al K) +
          (K + TL + (wd ah al K + (wd ah al K + (Rk.rk β : ℕ))))))) := rfl
  have hβ : (Rk.rk β : ℕ) < 2 ^ al := (Rk.rk β).isLt
  have c1 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (Rk.rk β : ℕ)))))) < (𝒪).np) =
      false := decide_eq_false (by omega)
  have c5 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (Rk.rk β : ℕ)))))) < (𝒪).s0) =
      false := decide_eq_false (by omega)
  have c6 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (Rk.rk β : ℕ)))))) < (𝒪).sLi) =
      false := decide_eq_false (by omega)
  have c7 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (Rk.rk β : ℕ)))))) < (𝒪).sLk) =
      false := decide_eq_false (by omega)
  have c8 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (Rk.rk β : ℕ)))))) < (𝒪).sRes) =
      true := decide_eq_true (by omega)
  rw [e1, e2]
  simp only [placeR, val_bind, ltC_val, c1, c5, c6, c7, c8, ↓reduceIte, Bool.false_eq_true,
    subC_val, addN_val]
  omega

/-- The placement on ranks: a wire of the first resource. -/
lemma placeR_res0 (k : Fin (wd ah al K + wd ah al K)) :
    (placeR 𝒪 (rkW (
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))))) : LW))).val =
      rkC (_root_.Graded.Level.Lf.place (
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))))) : LW)) := by
  have hnp := lfOff_np' bexp m K Lr Lc Li ah al
  have hs0 := lfOff_s0' bexp m K Lr Lc Li ah al
  have hsPer := lfOff_sPer bexp m K Lr Lc Li ah al
  have hsTmp := lfOff_sTmp bexp m K Lr Lc Li ah al
  have hsLi := lfOff_sLi bexp m K Lr Lc Li ah al
  have hsLk := lfOff_sLk bexp m K Lr Lc Li ah al
  have hsRes := lfOff_sRes bexp m K Lr Lc Li ah al
  have hR := lfOff_R bexp m K Lr Lc Li ah al
  have hbMd := lfOff_bMd bexp m K Lr Lc Li ah al
  have hbPer := lfOff_bPer bexp m K Lr Lc Li ah al
  have hbRes := lfOff_bRes bexp m K Lr Lc Li ah al
  have hbSc := lfOff_bSc bexp m K Lr Lc Li ah al
  have hbTmp := lfOff_bTmp bexp m K Lr Lc Li ah al
  have hbLk := lfOff_bLk bexp m K Lr Lc Li ah al
  have hL := lfOff_L bexp m K Lr Lc Li ah al
  have hpl : 0 < 2 ^ al := Nat.two_pow_pos al
  have e1 : (rkW (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl k))))))) : LW)) =
      2 + (K + (m + 1 + bexp)) + TL + RX +
        (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (2 ^ al + (k : ℕ))))))) := rfl
  have e2 : (rkC (_root_.Graded.Level.Lf.place
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inl k))))))) : LW))) =
      Lr + (Lc + Li) + RX + (ah + al) +
        (2 + (m + 1 + bexp + ((k : ℕ) + (wd ah al K + wd ah al K) * 0))) := rfl
  have hk := k.isLt
  have c1 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (2 ^ al + (k : ℕ))))))) <
        (𝒪).np) = false := decide_eq_false (by omega)
  have c5 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (2 ^ al + (k : ℕ))))))) <
        (𝒪).s0) = false := decide_eq_false (by omega)
  have c6 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (2 ^ al + (k : ℕ))))))) <
        (𝒪).sLi) = false := decide_eq_false (by omega)
  have c7 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (2 ^ al + (k : ℕ))))))) <
        (𝒪).sLk) = false := decide_eq_false (by omega)
  have c8 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (2 ^ al + (k : ℕ))))))) <
        (𝒪).sRes) = false := decide_eq_false (by omega)
  rw [e1, e2]
  simp only [placeR, val_bind, ltC_val, c1, c5, c6, c7, c8, ↓reduceIte, Bool.false_eq_true,
    subC_val, addN_val]
  omega

/-- The placement on ranks: a wire of the second resource. -/
lemma placeR_res1 (k : Fin (wd ah al K + wd ah al K)) :
    (placeR 𝒪 (rkW (
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))))) : LW))).val =
      rkC (_root_.Graded.Level.Lf.place (
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))))) : LW)) := by
  have hnp := lfOff_np' bexp m K Lr Lc Li ah al
  have hs0 := lfOff_s0' bexp m K Lr Lc Li ah al
  have hsPer := lfOff_sPer bexp m K Lr Lc Li ah al
  have hsTmp := lfOff_sTmp bexp m K Lr Lc Li ah al
  have hsLi := lfOff_sLi bexp m K Lr Lc Li ah al
  have hsLk := lfOff_sLk bexp m K Lr Lc Li ah al
  have hsRes := lfOff_sRes bexp m K Lr Lc Li ah al
  have hR := lfOff_R bexp m K Lr Lc Li ah al
  have hbMd := lfOff_bMd bexp m K Lr Lc Li ah al
  have hbPer := lfOff_bPer bexp m K Lr Lc Li ah al
  have hbRes := lfOff_bRes bexp m K Lr Lc Li ah al
  have hbSc := lfOff_bSc bexp m K Lr Lc Li ah al
  have hbTmp := lfOff_bTmp bexp m K Lr Lc Li ah al
  have hbLk := lfOff_bLk bexp m K Lr Lc Li ah al
  have hL := lfOff_L bexp m K Lr Lc Li ah al
  have hpl : 0 < 2 ^ al := Nat.two_pow_pos al
  have e1 : (rkW (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr k))))))) : LW)) =
      2 + (K + (m + 1 + bexp)) + TL + RX +
        (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (2 ^ al +
          (wd ah al K + wd ah al K + (k : ℕ)))))))) := rfl
  have e2 : (rkC (_root_.Graded.Level.Lf.place
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr k))))))) : LW))) =
      Lr + (Lc + Li) + RX + (ah + al) +
        (2 + (m + 1 + bexp + ((k : ℕ) + (wd ah al K + wd ah al K) * 1))) := rfl
  have hk := k.isLt
  have c1 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (2 ^ al +
        (wd ah al K + wd ah al K + (k : ℕ)))))))) < (𝒪).np) = false :=
    decide_eq_false (by omega)
  have c5 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (2 ^ al +
        (wd ah al K + wd ah al K + (k : ℕ)))))))) < (𝒪).s0) = false :=
    decide_eq_false (by omega)
  have c6 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (2 ^ al +
        (wd ah al K + wd ah al K + (k : ℕ)))))))) < (𝒪).sLi) = false :=
    decide_eq_false (by omega)
  have c7 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (2 ^ al +
        (wd ah al K + wd ah al K + (k : ℕ)))))))) < (𝒪).sLk) = false :=
    decide_eq_false (by omega)
  have c8 : decide (2 + (K + (m + 1 + bexp)) + TL + RX +
      (Lr + Lc + Li + (ah + (al + (wd ah al K + (wd ah al K + (2 ^ al +
        (wd ah al K + wd ah al K + (k : ℕ)))))))) < (𝒪).sRes) = false :=
    decide_eq_false (by omega)
  rw [e1, e2]
  simp only [placeR, val_bind, ltC_val, c1, c5, c6, c7, c8, ↓reduceIte, Bool.false_eq_true,
    subC_val, addN_val]
  omega

/-- **The placement on ranks**: `placeR` maps the rank of every wire of the selected leaf call to
the rank of its place among the canonical wires of the leaf-level call. -/
theorem placeR_val (v : LW) : (placeR 𝒪 (rkW v)).val = rkC (_root_.Graded.Level.Lf.place v) := by
  rcases v with (((μ | p | q) | τ) | c) | i | a | b | t | t | β | k | k
  · exact placeR_md μ
  · exact placeR_prog p
  · exact placeR_per q
  · exact placeR_tmp τ
  · exact placeR_ws c
  · exact placeR_lab i
  · exact placeR_hi a
  · exact placeR_lo b
  · exact placeR_pa t
  · exact placeR_pb t
  · exact placeR_ind β
  · exact placeR_res0 k
  · exact placeR_res1 k

end Place

/-! ### The selected leaf call and the leaf-level call -/

/-- **The description of the selected leaf call** with its wires numbered by `sR` on their ranks:
the gates before the first consumption, the first consumption (resource, port, rule
`lfRuleR false`), the gates between the consumptions (the first lookup's uncomputation, the
interpreter `Micro.decPB B`, the second lookup's computation), the second consumption, and the
gates after it; `o` the offsets `lfOff`. -/
def leafCallR (B bexp m K Lr Lc Li ah al : ℕ) (o : LfOff) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (sR : ℕ → Cnt ℕ) : Cnt (Prg CRule ℕ) := do
  let pre ← SelLeaf.callPreR o.L ah al K o.s0 sR
  let r₁ ← SelLeaf.callRegsR false o.L ah al K o.s0 sR
  let x₁ ← lfRuleR false Lr Lc Li ah al K o dR sR
  let mid ← SelLeaf.callMidR B bexp m K o.L ah al o.s0 sR
  let r₂ ← SelLeaf.callRegsR true o.L ah al K o.s0 sR
  let x₂ ← lfRuleR true Lr Lc Li ah al K o dR sR
  let post ← SelLeaf.callPostR o.L ah al K o.s0 sR
  pure (.seq (.gates pre) (.seq (.feed r₁.1 r₁.2 x₁) (.seq (.gates mid)
    (.seq (.feed r₂.1 r₂.2 x₂) (.gates post)))))

/-- **The description of a leaf-level call** (`Lf.circ (Micro.decPB B bexp m K) D`): the offsets,
then the selected leaf call with its wires numbered through the placement `placeR` and the
numbering `wR` of the canonical wires on their ranks; `dR` the bits of the leaf strings of the
description on ranks. -/
def leafCR (B bexp m K Lr Lc Li ah al : ℕ) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (wR : ℕ → Cnt ℕ) : Cnt (Prg CRule ℕ) := do
  let o ← lfOffR bexp m K Lr Lc Li ah al
  leafCallR B bexp m K Lr Lc Li ah al o dR (Micro.thenR (placeR o) wR)

/-- The expansion of a sequence of descriptions. -/
lemma circ_seq {ρ ι : Type*} [DecidableEq ι] (S : RuleSem ρ ι) (a b : Prg ρ ι) :
    Prg.circ S (Prg.seq a b) = (Prg.circ S a).seq (Prg.circ S b) := rfl

/-- The expansion of a gate list. -/
lemma circ_gates {ρ ι : Type*} [DecidableEq ι] (S : RuleSem ρ ι) (l : List (Gate ι)) :
    Prg.circ S (Prg.gates l) = Circ.ofList l := rfl

section Call

variable {bexp m K Lr Lc Li ah al : ℕ}

/-- The wires of the selected leaf call of a leaf-level call. -/
local notation "LW" => _root_.Graded.Level.Lf.LfW bexp m K Lr Lc Li ah al

/-- The canonical wires of a leaf-level call. -/
local notation "LC" => _root_.Graded.Level.Lf.LfCW bexp m K Lr Lc Li ah al

/-- The rank of a wire of the selected leaf call, as a number. -/
local notation "rkW" v:max => ((Rk.rk (v : LW) : Fin (Rk.card LW)) : ℕ)

/-- The rank of a canonical wire, as a number. -/
local notation "rkC" v:max => ((Rk.rk (v : LC) : Fin (Rk.card LC)) : ℕ)

/-- **The rule of lookup `b` of a leaf-level call through the placement**: with the wires of the
selected leaf call numbered by a numbering `f` of the canonical wires composed with `Lf.place`
(the rank family `wR` of `f` composed with `placeR`) and the bits `dR` of the leaf strings of `D`
on ranks, the counted rule is the rule `CRule.ofAbs (f ∘ Lf.place) …` of the corrections
`Lf.corr D b`. -/
theorem lfRuleR_val_place (b : Bool) (f : LC → ℕ) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : LC, (wR (rkC v)).val = f v)
    (D : _root_.Graded.Level.Lf.DescL Lr Lc Li ah al K) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hd : ∀ (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (i : Bits (Fin Li)) (a : Bits (Fin (ah + al)))
      (k : Fin K), (dR (Rk.rk r : Fin (Rk.card (Bits (Fin Lr))))
        (Rk.rk c : Fin (Rk.card (Bits (Fin Lc)))) (Rk.rk i : Fin (Rk.card (Bits (Fin Li))))
        (Rk.rk a : Fin (Rk.card (Bits (Fin (ah + al))))) k).val = D r c i a k) :
    (lfRuleR b Lr Lc Li ah al K (lfOff bexp m K Lr Lc Li ah al) dR
      (Micro.thenR (placeR (lfOff bexp m K Lr Lc Li ah al)) wR)).val =
      CRule.ofAbs (f ∘ _root_.Graded.Level.Lf.place) Lr Lc Li (wd ah al K + wd ah al K)
        (_root_.Graded.Level.Lf.lkQr D) _root_.Graded.Level.Lf.iGW _root_.Graded.Level.Lf.iCW
        _root_.Graded.Level.Lf.wdW _root_.Graded.Level.Lf.axW _root_.Graded.Level.Lf.cR
        _root_.Graded.Level.Lf.c0R (_root_.Graded.SelLeaf.W b).port :=
  lfRuleR_val b _ _ (fun v => by rw [Micro.thenR_val, placeR_val, hw]; rfl) D dR hd

/-- **The description of the selected leaf call expands to the call relabelled**: for an injective
numbering `f` of the wires of the selected leaf call computed by `sR` on their ranks and the bits
`dR` of the leaf strings of `D` on ranks, the description expands to the selected leaf call with
the interpreter `Micro.decPB B` and the corrections `Lf.corr D false`, `Lf.corr D true`, its wires
numbered by `f`. -/
theorem leafCallR_val (B : ℕ) (f : LW → ℕ) (hf : Function.Injective f) (sR : ℕ → Cnt ℕ)
    (hs : ∀ v : LW, (sR (rkW v)).val = f v)
    (D : _root_.Graded.Level.Lf.DescL Lr Lc Li ah al K) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hd : ∀ (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (i : Bits (Fin Li)) (a : Bits (Fin (ah + al)))
      (k : Fin K), (dR (Rk.rk r : Fin (Rk.card (Bits (Fin Lr))))
        (Rk.rk c : Fin (Rk.card (Bits (Fin Lc)))) (Rk.rk i : Fin (Rk.card (Bits (Fin Li))))
        (Rk.rk a : Fin (Rk.card (Bits (Fin (ah + al))))) k).val = D r c i a k) :
    Prg.circ CRule.sem (leafCallR B bexp m K Lr Lc Li ah al (lfOff bexp m K Lr Lc Li ah al) dR
      sR).val =
      (_root_.Graded.SelLeaf.call (_root_.Graded.Micro.decPB B bexp m K)
        (_root_.Graded.Level.Lf.corr D false) (_root_.Graded.Level.Lf.corr D true)).map f := by
  simp only [leafCallR, val_bind, val_pure]
  rw [lfOff_L, lfOff_s0, SelLeaf.callPreR_val f sR hs, SelLeaf.callRegsR_val false f sR hs,
    SelLeaf.callMidR_val B f hf sR hs, SelLeaf.callRegsR_val true f sR hs,
    SelLeaf.callPostR_val f sR hs, lfRuleR_val false f sR hs D dR hd,
    lfRuleR_val true f sR hs D dR hd, SelLeaf.call_eq]
  simp only [circ_seq, circ_gates, List.map_ofFn, Circ.map_seq, Circ.map_ofList]
  rw [CRule.circ_feed_ofAbs, CRule.circ_feed_ofAbs]
  rfl

/-- **The description of a leaf-level call expands to the call relabelled**: for an injective
numbering `f` of the canonical wires computed by `wR` on their ranks and the bits `dR` of the
leaf strings of `D` on ranks, the description `leafCR` expands to the leaf-level call
`Lf.circ (Micro.decPB B bexp m K) D` with its wires numbered by `f`. -/
theorem leafCR_val (B : ℕ) (f : LC → ℕ) (hf : Function.Injective f) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : LC, (wR (rkC v)).val = f v)
    (D : _root_.Graded.Level.Lf.DescL Lr Lc Li ah al K) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hd : ∀ (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (i : Bits (Fin Li)) (a : Bits (Fin (ah + al)))
      (k : Fin K), (dR (Rk.rk r : Fin (Rk.card (Bits (Fin Lr))))
        (Rk.rk c : Fin (Rk.card (Bits (Fin Lc)))) (Rk.rk i : Fin (Rk.card (Bits (Fin Li))))
        (Rk.rk a : Fin (Rk.card (Bits (Fin (ah + al))))) k).val = D r c i a k) :
    Prg.circ CRule.sem (leafCR B bexp m K Lr Lc Li ah al dR wR).val =
      (_root_.Graded.Level.Lf.circ (_root_.Graded.Micro.decPB B bexp m K) D).map f := by
  have hs : ∀ v : LW, (Micro.thenR (placeR (lfOff bexp m K Lr Lc Li ah al)) wR (rkW v)).val =
      (f ∘ _root_.Graded.Level.Lf.place) v := by
    intro v
    rw [Micro.thenR_val, placeR_val, hw]
    rfl
  have h := leafCallR_val B (f ∘ _root_.Graded.Level.Lf.place)
    (hf.comp _root_.Graded.Level.Lf.place_injective) _ hs D dR hd
  rw [_root_.Graded.Level.Lf.circ_eq, Circ.map_map, ← h]
  rfl

end Call

/-! ### The leaf-level call of the layout -/

/-- **The description of the leaf-level call** `Plan.leafC desc` at the layout `l` (Section 7.1,
the interpreter `Micro.decP7`): for an injective numbering `f` of the canonical wires
`P.CW 0 Lr Lc Li P.LfSc` computed by `wR` on their ranks and the bits `dR` of the leaf strings of
`desc` on ranks, the description `leafCR 7 …` expands to the leaf-level call with its wires
numbered by `f`. -/
theorem leafCR_val_leafC {l : ℕ} (P : _root_.Graded.Level.Plan l)
    {F : _root_.Graded.Round.SeedFamily l} {Lr Lc Li : ℕ}
    (desc : P.DescF (F := F) 0 Lr Lc Li) (f : P.CW 0 Lr Lc Li P.LfSc → ℕ)
    (hf : Function.Injective f) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : P.CW 0 Lr Lc Li P.LfSc,
      (wR (Rk.rk v : Fin (Rk.card (P.CW 0 Lr Lc Li P.LfSc)))).val = f v)
    (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hd : ∀ (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (i : Bits (Fin Li))
      (a : Bits (Fin (P.Lin 0))) (k : Fin (_root_.Graded.Round.KL l)),
      (dR (Rk.rk r : Fin (Rk.card (Bits (Fin Lr)))) (Rk.rk c : Fin (Rk.card (Bits (Fin Lc))))
        (Rk.rk i : Fin (Rk.card (Bits (Fin Li))))
        (Rk.rk a : Fin (Rk.card (Bits (Fin (P.Lin 0))))) k).val = desc r c i a k) :
    Prg.circ CRule.sem (leafCR 7 (_root_.Graded.Depth.bexp l) (_root_.Graded.Round.gridExp l)
      (_root_.Graded.Round.KL l) Lr Lc Li P.ah P.al dR wR).val = (P.leafC desc).map f :=
  leafCR_val 7 f hf wR hw desc dR hd

end PrgLeaf

end Gen

end Graded
