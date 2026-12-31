import GradedSynthesis.Level.RtSel
import GradedSynthesis.Gen.LvlLay

/-!
# Counted ranks of the wires of the root (Section 7.5; Theorem 2.2)

The root circuit `Level.RtSel.rootCirc` of Section 7.5 acts on the wires `AW = PW ⊕ TW` of the
root: the persistent wires `PW` (two mode wires, the external label of `L = L_r + L_c` bits, the
persistent wires `CXh l h` of a program) and the temporaries `TW` (the read-only workspace of the
root call, its inner label, its resource registers and scratch, the row and column copies and the
auxiliary wire of the root phase preparation of Eq. (220)). The root call acts on its canonical
wires `CW` and is placed on the root's wires by `RtSel.place`. With the explicit rankings (`Rk`)
all these are blocks of consecutive ranks; this file computes their offsets and the placement on
ranks by counted arithmetic.

* `RtN`, `RtN.of`: the sizes of the root: the label widths `L_r`, `L_c`, the width `w` of the
  root phase state, the width of the inner label, the number of persistent wires of a program,
  the number of resource registers and the number of scratch wires. The widths of the plan and
  the number `Rk.card Sc` of scratch wires enter as numbers (`RtN.of` gives their values).
* `RtO`, `offR`, `rtOff`: the offsets of the blocks of wires, computed once by counted
  arithmetic (`rtOff_L`, …); `RtN.sz`: the number of wires of the root and of resource
  registers, a bound for all numbers used;
* `rk_yr`, `rk_yc`, `rk_iR`, `rk_iC`, `rk_iG`, `rk_res`, `rk_cpA`, `rk_cpB`, `rk_auxW`,
  `card_AW_eq`, `card_CW_oA`: the ranks of the named wires of the root and the numbers of wires
  of the root and of the root call;
* **`placeR`**, **`placeR_val`**: the placement `RtSel.place` on ranks. The outer label moves to
  the external label (`+ 2`), the read-only workspace and the inner label move behind the
  persistent wires (`+ (2 + |CXh l h|)`), the mode wires and the persistent wires of the program
  move to the front, and the resources and the scratch keep their ranks;
* `placedR`, `placedR_val`: the numbering of the root call's wires on their ranks through a
  counted numbering of the root's wires on their ranks (the numbering `g ∘ place`);
* `offR_cost_le`, `placeR_cost_le`, `placedR_cost_le`: the costs, for numbers below `2^Z`.
-/

set_option synthInstance.maxSize 4096

namespace Graded

namespace Gen

namespace Root

open Exec Graded.Level Graded.Level.RtSel

/-! ### Sizes and offsets -/

/-- **The sizes of the root** (Section 7.5). -/
structure RtN where
  /-- The width `L_r` of the row part of the external label. -/
  Lr : ℕ
  /-- The width `L_c` of the column part of the external label. -/
  Lc : ℕ
  /-- The width `w` of the root phase state. -/
  w : ℕ
  /-- The width of the inner label of the root call. -/
  nLi : ℕ
  /-- The number of persistent wires of a program. -/
  nCX : ℕ
  /-- The number of resource registers of the root call. -/
  nb : ℕ
  /-- The number of scratch wires of the root call. -/
  nSc : ℕ

/-- The sizes of the root of the plan `P` at height `h` with label widths `L_r`, `L_c` and the
scratch `Sc` of the root call. -/
noncomputable def RtN.of {l : ℕ} (P : Plan l) (h Lr Lc : ℕ) (Sc : Type) [Rk Sc] : RtN :=
  ⟨Lr, Lc, P.wid h, P.Lin h, Rk.card (CXh l h), nbOf h, Rk.card Sc⟩

/-- **The offsets of the blocks of wires of the root.** Among the ranks of the root's wires
`AW`: the mode wires `0, 1`, the external label from `2` (its column part from `oYc`), the
persistent wires of the program from `2 + L`; the temporaries from `nPW`: the row indicators,
the column indicators from `oC`, the combined indicators from `oG`, the read scratch, the inner
label, the resource registers from `oRes`, the scratch, the row copies from `oA`, the column
copies from `oB` and the auxiliary wire `oAux`. Among the ranks of the root call's wires `CW`: the
outer label from `0`, the read-only workspace from `L`, the inner label, the mode wires from
`sMd`, the persistent wires of the program, the resource registers and the scratch from
`sRS`; `sh = 2 + |CXh l h|` is the shift of the read-only workspace and of the inner label. -/
structure RtO where
  /-- `L = L_r + L_c`. -/
  L : ℕ
  /-- `2^{L_r}`. -/
  pr : ℕ
  /-- `2^{L_c}`. -/
  pc : ℕ
  /-- `2 w`, the width of a resource register. -/
  ww : ℕ
  /-- `2 w + 1`, the read width. -/
  kr : ℕ
  /-- The number of wires of the read-only workspace other than the label. -/
  nX : ℕ
  /-- The number of persistent wires of the root. -/
  nPW : ℕ
  /-- The first column bit of the external label. -/
  oYc : ℕ
  /-- The first column indicator. -/
  oC : ℕ
  /-- The first combined indicator. -/
  oG : ℕ
  /-- The first wire of the resource registers. -/
  oRes : ℕ
  /-- The first row copy. -/
  oA : ℕ
  /-- The first column copy. -/
  oB : ℕ
  /-- The auxiliary wire of the root preparation. -/
  oAux : ℕ
  /-- The first mode wire of the root call. -/
  sMd : ℕ
  /-- The shift of the read-only workspace and of the inner label. -/
  sh : ℕ
  /-- The first resource wire of the root call. -/
  sRS : ℕ

/-- **The counted offsets** of the sizes `N`. -/
def offR (N : RtN) : Cnt RtO := do
  let L ← addN N.Lr N.Lc
  let pr ← pow2C N.Lr
  let pc ← pow2C N.Lc
  let ww ← addN N.w N.w
  let kr ← addN ww 1
  let a₁ ← addN pc pr
  let a₂ ← addN pr a₁
  let a₃ ← mulC pc kr
  let a₄ ← addN kr 1
  let a₅ ← addN a₃ a₄
  let nX ← addN a₂ a₅
  let b₁ ← addN L N.nCX
  let nPW ← addN 2 b₁
  let oYc ← addN 2 N.Lr
  let oC ← addN nPW pr
  let oG ← addN oC pc
  let c₁ ← addN nPW nX
  let oRes ← addN c₁ N.nLi
  let c₂ ← mulC N.nb ww
  let c₃ ← addN oRes c₂
  let oA ← addN c₃ N.nSc
  let c₄ ← mulC pr N.w
  let oB ← addN oA c₄
  let c₅ ← mulC pc N.w
  let oAux ← addN oB c₅
  let d₁ ← addN L nX
  let sMd ← addN d₁ N.nLi
  let sh ← addN 2 N.nCX
  let sRS ← addN sMd sh
  pure ⟨L, pr, pc, ww, kr, nX, nPW, oYc, oC, oG, oRes, oA, oB, oAux, sMd, sh, sRS⟩

/-- **The offsets of the sizes `N`** (the value of `offR`). -/
def rtOff (N : RtN) : RtO := (offR N).val

/-- Evaluates the offsets. -/
macro "rto" : tactic => `(tactic| simp only [rtOff, offR, val_bind, addN_val, mulC_val,
  pow2C_val, val_pure])

section Fields

variable (N : RtN)

lemma rtOff_L : (rtOff N).L = N.Lr + N.Lc := by rto
lemma rtOff_pr : (rtOff N).pr = 2 ^ N.Lr := by rto
lemma rtOff_pc : (rtOff N).pc = 2 ^ N.Lc := by rto
lemma rtOff_ww : (rtOff N).ww = N.w + N.w := by rto
lemma rtOff_kr : (rtOff N).kr = N.w + N.w + 1 := by rto
lemma rtOff_nX : (rtOff N).nX =
    2 ^ N.Lr + (2 ^ N.Lc + 2 ^ N.Lr) + (2 ^ N.Lc * (N.w + N.w + 1) + (N.w + N.w + 1 + 1)) := by
  rto
lemma rtOff_nPW : (rtOff N).nPW = 2 + (N.Lr + N.Lc + N.nCX) := by rto
lemma rtOff_oYc : (rtOff N).oYc = 2 + N.Lr := by rto
lemma rtOff_oC : (rtOff N).oC = 2 + (N.Lr + N.Lc + N.nCX) + 2 ^ N.Lr := by rto
lemma rtOff_oG : (rtOff N).oG = 2 + (N.Lr + N.Lc + N.nCX) + 2 ^ N.Lr + 2 ^ N.Lc := by rto
lemma rtOff_oRes : (rtOff N).oRes = 2 + (N.Lr + N.Lc + N.nCX) + (rtOff N).nX + N.nLi := by rto
lemma rtOff_oA : (rtOff N).oA = (rtOff N).oRes + N.nb * (N.w + N.w) + N.nSc := by rto
lemma rtOff_oB : (rtOff N).oB = (rtOff N).oA + 2 ^ N.Lr * N.w := by rto
lemma rtOff_oAux : (rtOff N).oAux = (rtOff N).oB + 2 ^ N.Lc * N.w := by rto
lemma rtOff_sMd : (rtOff N).sMd = N.Lr + N.Lc + (rtOff N).nX + N.nLi := by rto
lemma rtOff_sh : (rtOff N).sh = 2 + N.nCX := by rto
lemma rtOff_sRS : (rtOff N).sRS = (rtOff N).sMd + (2 + N.nCX) := by rto

/-- **The number of wires of the root and of resource registers**, a bound for the numbers of
the rank functions. -/
def RtN.sz : ℕ := (rtOff N).oAux + 1 + N.nb

lemma RtN.sz_eq : N.sz = 2 + (N.Lr + N.Lc + N.nCX) + (2 ^ N.Lr + (2 ^ N.Lc + 2 ^ N.Lr) +
    (2 ^ N.Lc * (N.w + N.w + 1) + (N.w + N.w + 1 + 1))) + N.nLi + N.nb * (N.w + N.w) + N.nSc +
    2 ^ N.Lr * N.w + 2 ^ N.Lc * N.w + 1 + N.nb := by
  simp only [RtN.sz, rtOff_oAux, rtOff_oB, rtOff_oA, rtOff_oRes, rtOff_nX]

/-- The offsets used by the placement are below `sz`. -/
lemma rtOff_lt_sz : (rtOff N).L < N.sz ∧ (rtOff N).sMd < N.sz ∧ (rtOff N).sRS < N.sz ∧
    (rtOff N).sh < N.sz ∧ 2 < N.sz ∧ (rtOff N).oA < N.sz := by
  have e1 := rtOff_L N
  have e2 := rtOff_sMd N
  have e3 := rtOff_sRS N
  have e4 := rtOff_sh N
  have e5 := rtOff_oAux N
  have e6 := rtOff_oB N
  have e7 := rtOff_oA N
  have e8 := rtOff_oRes N
  unfold RtN.sz
  omega

end Fields

/-! ### The ranks of the named wires -/

section Ranks

variable {l : ℕ} (P : Plan l) (h Lr Lc : ℕ) (Sc : Type) [Rk Sc]

/-- The rank of a wire of the root, as a number. -/
local notation "ρ" v => ((Rk.rk (v : AW P h Lr Lc Sc) : Fin (Rk.card (AW P h Lr Lc Sc))) : ℕ)

/-- The rank of a wire of the root call, as a number. -/
local notation "κ" v =>
  ((Rk.rk (v : P.CW h Lr Lc 0 Sc) : Fin (Rk.card (P.CW h Lr Lc 0 Sc))) : ℕ)

/-- The offsets of the root. -/
local notation "𝒪" => rtOff (RtN.of P h Lr Lc Sc)

/-- The number of wires of the read-only workspace other than the label. -/
lemma card_RoX : Rk.card (RoX Lr Lc (P.kr h)) = (𝒪).nX := by
  rw [rtOff_nX]
  show 2 ^ Lr + (2 ^ Lc + 2 ^ Lr * 2 ^ 0) + (2 ^ Lc * P.kr h + (P.kr h + 1)) = _
  simp only [pow_zero, mul_one, Plan.kr, RtN.of]

/-- The number of persistent wires of the root. -/
lemma card_PW : Rk.card (PW l h (Lr + Lc)) = (𝒪).nPW := by
  rw [rtOff_nPW]
  rfl

/-- **The number of wires of the root.** -/
lemma card_AW_eq : Rk.card (AW P h Lr Lc Sc) = (𝒪).oAux + 1 := by
  have h1 := card_RoX P h Lr Lc Sc
  have h2 := card_PW P h Lr Lc Sc
  rw [rtOff_oAux, rtOff_oB, rtOff_oA, rtOff_oRes]
  rw [← rtOff_nPW] at *
  show Rk.card (PW l h (Lr + Lc)) + ((Rk.card (RoX Lr Lc (P.kr h)) + P.Lin h) +
    ((nbOf h * (P.wid h + P.wid h) + Rk.card Sc) +
      (2 ^ Lr * P.wid h + (2 ^ Lc * P.wid h + 1)))) = _
  rw [h1, h2]
  simp only [RtN.of]
  omega

/-- **The number of wires of the root call.** -/
lemma card_CW_eq : Rk.card (P.CW h Lr Lc 0 Sc) = (𝒪).sRS + Rk.card ((Fin (nbOf h) ×
    Fin (P.wid h + P.wid h)) ⊕ Sc) := by
  have h1 := card_RoX P h Lr Lc Sc
  rw [rtOff_sRS, rtOff_sMd]
  show (Lr + (Lc + 0) + Rk.card (RoX Lr Lc (P.kr h)) + P.Lin h) + (2 + (Rk.card (CXh l h) +
    Rk.card ((Fin (nbOf h) × Fin (P.wid h + P.wid h)) ⊕ Sc))) = _
  rw [h1]
  simp only [RtN.of]
  omega

/-- The number of wires of the root call: the wires of the root before the row copies. -/
lemma card_CW_oA : Rk.card (P.CW h Lr Lc 0 Sc) = (𝒪).oA := by
  rw [card_CW_eq, rtOff_oA, rtOff_oRes, rtOff_sRS, rtOff_sMd]
  show _ + (nbOf h * (P.wid h + P.wid h) + Rk.card Sc) = _
  simp only [RtN.of]
  omega

lemma rk_yr (i : Fin Lr) : (ρ (place P h Lr Lc Sc (CallW.ro (RoC.yr i)))) = 2 + i := rfl

lemma rk_yc (i : Fin Lc) : (ρ (place P h Lr Lc Sc (CallW.ro (RoC.yc i)))) = (𝒪).oYc + i := by
  rw [rtOff_oYc]
  show 2 + (Lr + (i : ℕ)) = _
  simp only [RtN.of]
  omega

lemma rk_iR (a : Bits (Fin Lr)) :
    (ρ (place P h Lr Lc Sc (CallW.ro (RoC.iR a)))) = (𝒪).nPW + (Rk.rk a : ℕ) := by
  rw [← card_PW P h Lr Lc Sc]
  rfl

lemma rk_iC (c : Bits (Fin Lc)) :
    (ρ (place P h Lr Lc Sc (CallW.ro (RoC.iC c)))) = (𝒪).oC + (Rk.rk c : ℕ) := by
  rw [rtOff_oC, ← rtOff_nPW, ← card_PW P h Lr Lc Sc]
  show Rk.card (PW l h (Lr + Lc)) + (2 ^ Lr + (Rk.rk c : ℕ)) = _
  simp only [RtN.of]
  omega

lemma rk_iG (p : Bits (Fin Lr) × Bits (Fin 0)) :
    (ρ (place P h Lr Lc Sc (CallW.ro (RoC.iG p)))) = (𝒪).oG + (Rk.rk p : ℕ) := by
  rw [rtOff_oG, ← rtOff_nPW, ← card_PW P h Lr Lc Sc]
  show Rk.card (PW l h (Lr + Lc)) + (2 ^ Lr + (2 ^ Lc + (Rk.rk p : ℕ))) = _
  simp only [RtN.of]
  omega

lemma rk_res (b : Fin (nbOf h)) (i : Fin (P.wid h + P.wid h)) :
    (ρ (place P h Lr Lc Sc (CallW.res b i))) =
      (𝒪).oRes + ((i : ℕ) + (P.wid h + P.wid h) * (b : ℕ)) := by
  have h1 := card_RoX P h Lr Lc Sc
  rw [rtOff_oRes, ← rtOff_nPW, ← card_PW P h Lr Lc Sc]
  show Rk.card (PW l h (Lr + Lc)) + (Rk.card (RoX Lr Lc (P.kr h)) + P.Lin h +
    (Rk.rk ((b, i) : Fin (nbOf h) × Fin (P.wid h + P.wid h)) : ℕ)) = _
  rw [Rk.rk_pair, h1]
  simp only [RtN.of, Rk.rk_fin, Rk.card_fin]
  omega

lemma rk_cpA (p : Bits (Fin Lr) × Fin (P.wid h)) :
    (ρ (cpA P h Lr Lc Sc p)) = (𝒪).oA + (Rk.rk p : ℕ) := by
  have h1 := card_RoX P h Lr Lc Sc
  rw [rtOff_oA, rtOff_oRes, ← rtOff_nPW, ← card_PW P h Lr Lc Sc]
  show Rk.card (PW l h (Lr + Lc)) + (Rk.card (RoX Lr Lc (P.kr h)) + P.Lin h +
    (nbOf h * (P.wid h + P.wid h) + Rk.card Sc + (Rk.rk p : ℕ))) = _
  rw [h1]
  simp only [RtN.of]
  omega

lemma rk_cpB (q : Bits (Fin Lc) × Fin (P.wid h)) :
    (ρ (cpB P h Lr Lc Sc q)) = (𝒪).oB + (Rk.rk q : ℕ) := by
  have h1 := card_RoX P h Lr Lc Sc
  rw [rtOff_oB, rtOff_oA, rtOff_oRes, ← rtOff_nPW, ← card_PW P h Lr Lc Sc]
  show Rk.card (PW l h (Lr + Lc)) + (Rk.card (RoX Lr Lc (P.kr h)) + P.Lin h +
    (nbOf h * (P.wid h + P.wid h) + Rk.card Sc + (2 ^ Lr * P.wid h + (Rk.rk q : ℕ)))) = _
  rw [h1]
  simp only [RtN.of]
  omega

lemma rk_auxW : (ρ (auxW P h Lr Lc Sc)) = (𝒪).oAux := by
  have h1 := card_RoX P h Lr Lc Sc
  rw [rtOff_oAux, rtOff_oB, rtOff_oA, rtOff_oRes, ← rtOff_nPW, ← card_PW P h Lr Lc Sc]
  show Rk.card (PW l h (Lr + Lc)) + (Rk.card (RoX Lr Lc (P.kr h)) + P.Lin h +
    (nbOf h * (P.wid h + P.wid h) + Rk.card Sc + (2 ^ Lr * P.wid h + (2 ^ Lc * P.wid h + 0)))) =
      _
  rw [h1]
  simp only [RtN.of]
  omega

end Ranks

/-! ### The placement of the root call on ranks -/

/-- **The placement of the root call on ranks** (`RtSel.place`): the outer label (ranks below `L`)
moves to the external label, the read-only workspace and the inner label (below `sMd`) move by
`sh`, the mode wires go to `0, 1`, the persistent wires of the program behind the external label,
and the resources and the scratch (from `sRS`) keep their ranks. -/
def placeR (O : RtO) (r : ℕ) : Cnt ℕ := do
  let c₁ ← ltC r O.L
  if c₁ then addN 2 r
  else do
    let c₂ ← ltC r O.sMd
    if c₂ then addN r O.sh
    else do
      let c₃ ← ltC r O.sRS
      if c₃ then do
        let d ← subC r O.sMd
        let c₄ ← ltC d 2
        if c₄ then pure d else addN O.L d
      else pure r

section PlaceVal

variable (O : RtO) {r : ℕ}

lemma placeR_lab (hr : r < O.L) : (placeR O r).val = 2 + r := by
  simp [placeR, hr]

lemma placeR_mid (h1 : O.L ≤ r) (h2 : r < O.sMd) : (placeR O r).val = r + O.sh := by
  have c1 : ¬ r < O.L := by omega
  simp [placeR, c1, h2]

lemma placeR_md (h1 : O.L ≤ O.sMd) (h2 : O.sMd ≤ r) (h3 : r < O.sMd + 2) (h4 : r < O.sRS) :
    (placeR O r).val = r - O.sMd := by
  have c1 : ¬ r < O.L := by omega
  have c2 : ¬ r < O.sMd := by omega
  have c4 : r - O.sMd < 2 := by omega
  simp [placeR, c1, c2, h4, c4]

lemma placeR_per (h1 : O.L ≤ O.sMd) (h2 : O.sMd + 2 ≤ r) (h4 : r < O.sRS) :
    (placeR O r).val = O.L + (r - O.sMd) := by
  have c1 : ¬ r < O.L := by omega
  have c2 : ¬ r < O.sMd := by omega
  have c4 : ¬ r - O.sMd < 2 := by omega
  simp [placeR, c1, c2, h4, c4]

lemma placeR_hi (h1 : O.L ≤ O.sRS) (h2 : O.sMd ≤ O.sRS) (h4 : O.sRS ≤ r) :
    (placeR O r).val = r := by
  have c1 : ¬ r < O.L := by omega
  have c2 : ¬ r < O.sMd := by omega
  have c3 : ¬ r < O.sRS := by omega
  simp [placeR, c1, c2, c3]

end PlaceVal

section Place

variable {l : ℕ} (P : Plan l) (h Lr Lc : ℕ) (Sc : Type) [Rk Sc]

/-- The rank of a wire of the root, as a number. -/
local notation "ρ" v => ((Rk.rk (v : AW P h Lr Lc Sc) : Fin (Rk.card (AW P h Lr Lc Sc))) : ℕ)

/-- The rank of a wire of the root call, as a number. -/
local notation "κ" v =>
  ((Rk.rk (v : P.CW h Lr Lc 0 Sc) : Fin (Rk.card (P.CW h Lr Lc 0 Sc))) : ℕ)

/-- The offsets of the root. -/
local notation "𝒪" => rtOff (RtN.of P h Lr Lc Sc)

/-- **The placement on ranks is the placement of the root call** (`RtSel.place`). -/
theorem placeR_val (v : P.CW h Lr Lc 0 Sc) :
    (placeR 𝒪 (κ v)).val = ρ (place P h Lr Lc Sc v) := by
  have hX := card_RoX P h Lr Lc Sc
  have hPW := card_PW P h Lr Lc Sc
  have eL : (𝒪).L = Lr + Lc := rtOff_L _
  have eMd : (𝒪).sMd = Lr + Lc + (𝒪).nX + P.Lin h := rtOff_sMd _
  have eRS : (𝒪).sRS = (𝒪).sMd + (2 + Rk.card (CXh l h)) := rtOff_sRS _
  have esh : (𝒪).sh = 2 + Rk.card (CXh l h) := rtOff_sh _
  have eP : (𝒪).nPW = 2 + (Lr + Lc + Rk.card (CXh l h)) := rtOff_nPW _
  rcases v with ((((i | i | i) | x) | i) | (i | y | x))
  · -- a row bit of the outer label
    have e1 : (κ (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) : P.CW h Lr Lc 0 Sc)) = i := rfl
    have e2 : (ρ (place P h Lr Lc Sc (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))))) = 2 + i := rfl
    rw [e1, e2, placeR_lab _ (by have := i.isLt; omega)]
  · -- a column bit of the outer label
    have e1 : (κ (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl i)))) : P.CW h Lr Lc 0 Sc)) =
        Lr + i := rfl
    have e2 : (ρ (place P h Lr Lc Sc (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl i))))))) =
        2 + (Lr + i) := rfl
    rw [e1, e2, placeR_lab _ (by have := i.isLt; omega)]
  · exact i.elim0
  · -- the read-only workspace
    have hx : (Rk.rk x : ℕ) < (𝒪).nX := by rw [← hX]; exact (Rk.rk x).isLt
    have e1 : (κ (Sum.inl (Sum.inl (Sum.inr x)) : P.CW h Lr Lc 0 Sc)) =
        Lr + (Lc + 0) + (Rk.rk x : ℕ) := rfl
    have e2 : (ρ (place P h Lr Lc Sc (Sum.inl (Sum.inl (Sum.inr x))))) =
        Rk.card (PW l h (Lr + Lc)) + (Rk.rk x : ℕ) := rfl
    rw [e1, e2, placeR_mid _ (by omega) (by omega), hPW]
    omega
  · -- the inner label
    have e1 : (κ (Sum.inl (Sum.inr i) : P.CW h Lr Lc 0 Sc)) =
        Lr + (Lc + 0) + Rk.card (RoX Lr Lc (P.kr h)) + (i : ℕ) := rfl
    have e2 : (ρ (place P h Lr Lc Sc (Sum.inl (Sum.inr i)))) =
        Rk.card (PW l h (Lr + Lc)) + (Rk.card (RoX Lr Lc (P.kr h)) + (i : ℕ)) := rfl
    have hi := i.isLt
    rw [e1, e2, hX, placeR_mid _ (by omega) (by omega), hPW]
    omega
  · -- a mode wire
    have e1 : (κ (Sum.inr (Sum.inl i) : P.CW h Lr Lc 0 Sc)) =
        Lr + (Lc + 0) + Rk.card (RoX Lr Lc (P.kr h)) + P.Lin h + (i : ℕ) := rfl
    have e2 : (ρ (place P h Lr Lc Sc (Sum.inr (Sum.inl i)))) = i := rfl
    have hi := i.isLt
    rw [e1, e2, hX, placeR_md _ (by omega) (by omega) (by omega) (by omega)]
    omega
  · -- a persistent wire of the program
    have e1 : (κ (Sum.inr (Sum.inr (Sum.inl y)) : P.CW h Lr Lc 0 Sc)) =
        Lr + (Lc + 0) + Rk.card (RoX Lr Lc (P.kr h)) + P.Lin h + (2 + (Rk.rk y : ℕ)) := rfl
    have e2 : (ρ (place P h Lr Lc Sc (Sum.inr (Sum.inr (Sum.inl y))))) =
        2 + (Lr + Lc + (Rk.rk y : ℕ)) := rfl
    have hy : (Rk.rk y : ℕ) < Rk.card (CXh l h) := (Rk.rk y).isLt
    rw [e1, e2, hX, placeR_per _ (by omega) (by omega) (by omega)]
    omega
  · -- a resource wire or a scratch wire
    have e1 : (κ (Sum.inr (Sum.inr (Sum.inr x)) : P.CW h Lr Lc 0 Sc)) =
        Lr + (Lc + 0) + Rk.card (RoX Lr Lc (P.kr h)) + P.Lin h +
          (2 + (Rk.card (CXh l h) + (Rk.rk x : ℕ))) := rfl
    have e2 : (ρ (place P h Lr Lc Sc (Sum.inr (Sum.inr (Sum.inr x))))) =
        Rk.card (PW l h (Lr + Lc)) + (Rk.card (RoX Lr Lc (P.kr h)) + P.Lin h + (Rk.rk x : ℕ)) :=
      rfl
    rw [e1, e2, hX, placeR_hi _ (by omega) (by omega) (by omega), hPW]
    omega

/-- The placement on ranks stays below the number of wires of the root. -/
lemma placeR_lt {r : ℕ} (hr : r < Rk.card (P.CW h Lr Lc 0 Sc)) :
    (placeR 𝒪 r).val < Rk.card (AW P h Lr Lc Sc) := by
  have e : r = κ (Rk.unrk ⟨r, hr⟩ : P.CW h Lr Lc 0 Sc) := by rw [Rk.rk_unrk]
  rw [e, placeR_val]
  exact (Rk.rk _).isLt

end Place

/-! ### The numbering of the root call's wires -/

/-- **The numbering of the root call's wires** on their ranks: the placement on ranks, then the
counted numbering `gR` of the root's wires on their ranks. -/
def placedR (O : RtO) (gR : ℕ → Cnt ℕ) (r : ℕ) : Cnt ℕ := do
  let a ← placeR O r
  gR a

section Placed

variable {l : ℕ} (P : Plan l) (h Lr Lc : ℕ) (Sc : Type) [Rk Sc]

/-- **The numbering of the root call's wires is `g ∘ place`** for a numbering `g` of the root's
wires computed by `gR` on their ranks. -/
theorem placedR_val (g : AW P h Lr Lc Sc → ℕ) (gR : ℕ → Cnt ℕ)
    (hg : ∀ v : AW P h Lr Lc Sc, (gR (Rk.rk v)).val = g v) (v : P.CW h Lr Lc 0 Sc) :
    (placedR (rtOff (RtN.of P h Lr Lc Sc)) gR (Rk.rk v)).val = g (place P h Lr Lc Sc v) := by
  simp only [placedR, val_bind]
  rw [placeR_val, hg]

end Placed

/-! ### Costs -/

section Costs

/-- The cost of the offsets: at most `(L_r + L_c + 27) cB Z` when `sz < 2^Z`. -/
theorem offR_cost_le {Z : ℕ} (N : RtN) (hZ : N.sz < 2 ^ Z) :
    (offR N).cost ≤ (N.Lr + N.Lc + 27) * cB Z := by
  rw [RtN.sz_eq] at hZ
  have hLrw : N.Lr < 2 ^ N.Lr := Nat.lt_two_pow_self
  have hLcw : N.Lc < 2 ^ N.Lc := Nat.lt_two_pow_self
  have hr : 2 ^ N.Lr < 2 ^ Z := by
    generalize 2 ^ N.Lr = a at *
    generalize 2 ^ N.Lc = b at *
    omega
  have hc : 2 ^ N.Lc < 2 ^ Z := by
    generalize 2 ^ N.Lr = a at *
    generalize 2 ^ N.Lc = b at *
    omega
  have hLr : N.Lr < Z := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hr
  have hLc : N.Lc < Z := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hc
  have p1 := pow2C_cost_le N.Lr
  have p2 := pow2C_cost_le N.Lc
  have q1 : N.Lr * cB (N.Lr + 1) ≤ N.Lr * cB Z := Nat.mul_le_mul_left _ (cB_mono (by omega))
  have q2 : N.Lc * cB (N.Lc + 1) ≤ N.Lc * cB Z := Nat.mul_le_mul_left _ (cB_mono (by omega))
  simp only [offR, cost_bind, addN_cost, addN_val, mulC_cost, mulC_val, pow2C_val, cost_pure]
  generalize 2 ^ N.Lr = pr at *
  generalize 2 ^ N.Lc = pc at *
  cn_bounds
  have e : (N.Lr + N.Lc + 27) * cB Z = N.Lr * cB Z + N.Lc * cB Z + 27 * cB Z := by ring
  clear hZ hr hc hLrw hLcw hLr hLc
  linarith

/-- The cost of the placement on ranks, for operands below `2^Z`: at most `6 cB Z`. -/
theorem placeR_cost_le {Z : ℕ} (O : RtO) {r : ℕ} (hr : r < 2 ^ Z) (hL : O.L < 2 ^ Z)
    (hM : O.sMd < 2 ^ Z) (hS : O.sRS < 2 ^ Z) (hsh : O.sh < 2 ^ Z) (h2 : 2 < 2 ^ Z) :
    (placeR O r).cost ≤ 6 * cB Z := by
  have c1 := cN_le_cB hr hL
  have c2 := cN_le_cB h2 hr
  have c3 := cN_le_cB hr hM
  have c4 := cN_le_cB hr hsh
  have c5 := cN_le_cB hr hS
  have hd : r - O.sMd < 2 ^ Z := by omega
  have c6 := cN_le_cB hd h2
  have c7 := cN_le_cB hL hd
  unfold placeR
  by_cases b1 : r < O.L
  · simp [b1]; omega
  · by_cases b2 : r < O.sMd
    · simp [b1, b2]; omega
    · by_cases b3 : r < O.sRS
      · by_cases b4 : r - O.sMd < 2
        · simp [b1, b2, b3, b4]; omega
        · simp [b1, b2, b3, b4]; omega
      · simp [b1, b2, b3]; omega

variable {l : ℕ} (P : Plan l) (h Lr Lc : ℕ) (Sc : Type) [Rk Sc]

/-- **The cost of the numbering of the root call's wires**, on their ranks, for `sz < 2^Z` and a
numbering `gR` of cost at most `c_g` on the ranks of the root's wires. -/
theorem placedR_cost_le {Z : ℕ} (hZ : (RtN.of P h Lr Lc Sc).sz < 2 ^ Z) (gR : ℕ → Cnt ℕ)
    (cg : ℕ) (hg : ∀ a, a < Rk.card (AW P h Lr Lc Sc) → (gR a).cost ≤ cg) {r : ℕ}
    (hr : r < Rk.card (P.CW h Lr Lc 0 Sc)) :
    (placedR (rtOff (RtN.of P h Lr Lc Sc)) gR r).cost ≤ 6 * cB Z + cg := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := rtOff_lt_sz (RtN.of P h Lr Lc Sc)
  have hA := card_CW_oA P h Lr Lc Sc
  have c1 := placeR_cost_le (Z := Z) (rtOff (RtN.of P h Lr Lc Sc)) (r := r) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have c2 := hg _ (placeR_lt P h Lr Lc Sc hr)
  simp only [placedR, cost_bind]
  omega

end Costs

end Root

end Gen

end Graded
