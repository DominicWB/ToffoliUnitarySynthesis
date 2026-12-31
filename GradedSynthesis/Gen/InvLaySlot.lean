import GradedSynthesis.Gen.InvLay
import GradedSynthesis.Gen.InvMain

/-!
# The counted ranks of the time slots of an invocation (Theorem 2.2)

The time slots of an invocation at height `h + 1` run the colour circuits of the child calls
(`Level.CWs`), placed on the invocation's wires by `Level.chPl i`; the read-only region of a child
call is embedded into the read-only region of the colour circuit by `Level.roV`. This file
computes these placements on ranks and assembles the counted rank functions of all the wire
families of an invocation.

* `roVR`, **`roVR_val`**: the embedding `Level.roV` on ranks;
* `roPlR`, **`roPlR_val`**: the read-only region of a colour circuit on the invocation's wires;
* `chPlR`, **`chPlR_val`**: the placement `Level.chPl i` of the colour circuit of slot `i`, with
  the offsets of the colour wires (`CWgO`, from `IWN.cwN`);
* **`irkN N`**: the counted rank functions of an invocation with the sizes `N` (each field
  computes the offsets, then the rank); **`irkN_OK`**: for the sizes `IWN.of P h Lr Lc Li Scc`
  they satisfy the hypotheses `InvG.IRk.OK` of the generator of an invocation.
-/

set_option synthInstance.maxSize 65536

namespace Graded

namespace Gen

namespace IL

open Exec Graded.Level Graded.Round Graded.Prog Graded.Supply Graded.Bank

/-! ### The counted placements of the time slots -/

section Ranks

variable (O : IWO)

/-- **The child call's read-only region in the colour circuit** (`Level.roV`), on ranks: the
labels without the direction stay, the direction goes to the colour's direction wire (rank
`nRoV`, the first wire after `RoV`), the indicators and the read scratch move down by one. -/
def roVR (r : ℕ) : Cnt ℕ := do
  let c₁ ← ltC r O.nLabV
  if c₁ then pure r else do
    let c₂ ← eqN r O.nLabV
    if c₂ then pure O.nRoV else subC r 1

/-- **The read-only region of the colour circuit on the invocation's wires** (`Level.roPl`), on
ranks: the outer label and the internal label stay, the inner label goes to `li`, the row and
column indicators to `iRI`, `iC`, the combined indicators and the read scratch to the scratch
registers `gW'`, `cwd`, `ctw`, `cax`. -/
def roPlR (r : ℕ) : Cnt ℕ := do
  let c₁ ← ltC r O.nLab
  if c₁ then pure r else do
    let c₂ ← ltC r O.nLabV
    if c₂ then do
      let s ← subC r O.nLab
      addN O.li s
    else do
      let c₃ ← ltC r O.nLabVI
      if c₃ then do
        let s ← subC r O.nLabV
        addN O.nLab s
      else do
        let s ← subC r O.nLabVI
        addN O.gW s

/-- **The placement of the colour circuit of time slot `i`** (`Level.chPl i`) on ranks, with the
offsets `O'` of the colour wires (`Level.CWs`): the read-only region through `roPlR`, the selector
and the node's wires on `q4W`, the direction and the enable on `waW` and `enW`, the scratch on
`chW`, the calls' mode wires and the computed bits on `pcW`, the resources of call `d`, bundle `b`
on the supply's destination pair `(trG i b, d)`. -/
def chPlR (O' : CWgO) (i r : ℕ) : Cnt ℕ := do
  let c₁ ← ltC r O'.nRo
  if c₁ then roPlR O r else do
    let c₂ ← ltC r O'.md4
    if c₂ then do
      let s ← subC r O'.nRo
      addN O.per s
    else do
      let c₃ ← ltC r O'.nd
      if c₃ then do
        let c₄ ← eqN r O'.md4
        if c₄ then pure O.wa else pure O.sc
      else do
        let c₅ ← ltC r O'.pp
        if c₅ then do
          let s ← subC r O'.nd
          addN O.nod s
        else do
          let c₆ ← ltC r O'.mu
          if c₆ then do
            let s ← subC r O'.pp
            addN O.ch s
          else do
            let c₇ ← ltC r O'.rs
            if c₇ then do
              let s ← subC r O'.mu
              addN O.pc s
            else do
              let c₈ ← ltC r O'.l1
              if c₈ then do
                let s ← subC r O'.rs
                let d ← divC s O'.blk
                let m ← modC s O'.blk
                let b ← divC m O'.ww
                let k ← modC m O'.ww
                let c ← Level.RRev.trGR O.nb i b
                yIR O c d k
              else do
                let s ← subC r O'.l1
                let t ← addN O.pc 2
                addN t s

end Ranks

section Val

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Rk Scc]

local notation "𝒪" => IWO.ofN (IWN.of P h Lr Lc Li Scc)

/-- The rank of a wire of the invocation, as a natural number. -/
local notation "ρ" x =>
  ((Rk.rk (x : IW P h Lr Lc Li Scc) : Fin (Rk.card (IW P h Lr Lc Li Scc))) : ℕ)

/-- The read-only region of the colour circuits has `nRoV` wires. -/
lemma card_RoV :
    Rk.card (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) = (𝒪).nRoV := by
  show Lr + (Lc + (Li + P.Lin (h + 1))) + ((2 ^ Lr + (2 ^ Lc + 2 ^ Lr * 2 ^ (Lch P h Li))) +
    (2 ^ Lc * P.kr h + (P.kr h + 1))) = _
  show _ = Lr + (Lc + (Li + (P.gI h + P.kI h))) + (2 ^ Lr + 2 ^ Lc) +
    2 ^ Lr * 2 ^ (Li + (P.gI h + P.kI h) + 1) + 2 ^ Lc * (P.wid h + P.wid h + 1) +
    (P.wid h + P.wid h + 1) + 1
  have e1 : P.Lin (h + 1) = P.gI h + P.kI h := rfl
  have e2 : P.kr h = P.wid h + P.wid h + 1 := rfl
  have e3 : Lch P h Li = Li + (P.gI h + P.kI h) + 1 := rfl
  rw [e1, e2, e3]
  omega

/-- **The embedding of the child call's read-only region on ranks.** -/
theorem roVR_val (x : RoC Lr Lc (Li + P.Lin (h + 1) + 1) (P.kr h)) :
    (roVR 𝒪 (Rk.rk x)).val =
      ((Rk.rk (Level.roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) x) : Fin _) : ℕ) := by
  have eV : (𝒪).nLabV = Lr + (Lc + (Li + P.Lin (h + 1))) := rfl
  rcases x with (k | k | k) | y
  · have e : ((Rk.rk (Sum.inl (Sum.inl k) : RoC Lr Lc (Li + P.Lin (h + 1) + 1) (P.kr h)) :
        Fin _) : ℕ) = k := rfl
    have hk : (k : ℕ) < (𝒪).nLabV := by rw [eV]; omega
    simp only [roVR, e, val_bind, ltC_val, hk, decide_true, if_true, val_pure]
    rfl
  · have e : ((Rk.rk (Sum.inl (Sum.inr (Sum.inl k)) :
        RoC Lr Lc (Li + P.Lin (h + 1) + 1) (P.kr h)) : Fin _) : ℕ) = Lr + k := rfl
    have hk : Lr + (k : ℕ) < (𝒪).nLabV := by rw [eV]; omega
    simp only [roVR, e, val_bind, ltC_val, hk, decide_true, if_true, val_pure]
    rfl
  · induction k using Fin.addCases with
    | left k =>
      have e : ((Rk.rk (Sum.inl (Sum.inr (Sum.inr (Fin.castAdd 1 k))) :
          RoC Lr Lc (Li + P.Lin (h + 1) + 1) (P.kr h)) : Fin _) : ℕ) = Lr + (Lc + k) := rfl
      have hk : Lr + (Lc + (k : ℕ)) < (𝒪).nLabV := by rw [eV]; omega
      simp only [roVR, e, val_bind, ltC_val, hk, decide_true, if_true, val_pure]
      simp only [Level.roV, Function.Embedding.coeFn_mk, roVf, Fin.addCases_left]
      rfl
    | right z =>
      have hz : (z : ℕ) = 0 := by omega
      have e : ((Rk.rk (Sum.inl (Sum.inr (Sum.inr (Fin.natAdd (Li + P.Lin (h + 1)) z))) :
          RoC Lr Lc (Li + P.Lin (h + 1) + 1) (P.kr h)) : Fin _) : ℕ) = (𝒪).nLabV := by
        rw [eV]; show Lr + (Lc + (Li + P.Lin (h + 1) + (z : ℕ))) = _; omega
      simp only [roVR, e, val_bind, ltC_val, lt_irrefl, decide_false, Bool.false_eq_true,
        if_false, eqN_val, decide_true, if_true, val_pure]
      simp only [Level.roV, Function.Embedding.coeFn_mk, roVf, Fin.addCases_right]
      rw [← card_RoV P h Lr Lc Li Scc]
      rfl
  · have e : ((Rk.rk (Sum.inr y : RoC Lr Lc (Li + P.Lin (h + 1) + 1) (P.kr h)) : Fin _) : ℕ) =
        Lr + (Lc + (Li + P.Lin (h + 1) + 1)) + Rk.rk y := rfl
    have h1 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1) + 1)) + (Rk.rk y : ℕ) < (𝒪).nLabV) := by
      rw [eV]; omega
    have h2 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1) + 1)) + (Rk.rk y : ℕ) = (𝒪).nLabV) := by
      rw [eV]; omega
    simp only [roVR, e, val_bind, ltC_val, h1, decide_false, Bool.false_eq_true, if_false,
      eqN_val, h2, subC_val]
    show _ = Lr + (Lc + (Li + P.Lin (h + 1))) + (Rk.rk y : ℕ)
    omega

/-- **The read-only region of the colour circuit on ranks.** -/
theorem roPlR_val (x : RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) :
    (roPlR 𝒪 (Rk.rk x)).val = ρ (roPl P h Lr Lc Li Scc x) := by
  have eL : (𝒪).nLab = Lr + (Lc + Li) := rfl
  have eV : (𝒪).nLabV = Lr + (Lc + (Li + P.Lin (h + 1))) := rfl
  have eVI : (𝒪).nLabVI = Lr + (Lc + (Li + P.Lin (h + 1))) + (2 ^ Lr + 2 ^ Lc) := rfl
  have p0 := Nat.two_pow_pos Lr
  have p1 := Nat.two_pow_pos Lc
  rcases x with (k | k | k) | ((a | c | p) | (ck | k | u))
  · have e : ((Rk.rk (Sum.inl (Sum.inl k) :
        RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) : Fin _) : ℕ) = k := rfl
    have h1 : (k : ℕ) < (𝒪).nLab := by rw [eL]; omega
    simp only [roPlR, e, val_bind, ltC_val, h1, decide_true, if_true, val_pure]
    rfl
  · have e : ((Rk.rk (Sum.inl (Sum.inr (Sum.inl k)) :
        RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) : Fin _) : ℕ) = Lr + k := rfl
    have h1 : Lr + (k : ℕ) < (𝒪).nLab := by rw [eL]; omega
    simp only [roPlR, e, val_bind, ltC_val, h1, decide_true, if_true, val_pure]
    rfl
  · induction k using Fin.addCases with
    | left a =>
      have e : ((Rk.rk (Sum.inl (Sum.inr (Sum.inr (Fin.castAdd (P.Lin (h + 1)) a))) :
          RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) : Fin _) : ℕ) =
          Lr + (Lc + a) := rfl
      have h1 : Lr + (Lc + (a : ℕ)) < (𝒪).nLab := by rw [eL]; omega
      simp only [roPlR, e, val_bind, ltC_val, h1, decide_true, if_true, val_pure]
      simp only [roPl, yiM, Fin.addCases_left]
      rfl
    | right b =>
      have e : ((Rk.rk (Sum.inl (Sum.inr (Sum.inr (Fin.natAdd Li b))) :
          RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) : Fin _) : ℕ) =
          Lr + (Lc + (Li + b)) := rfl
      have h1 : ¬ (Lr + (Lc + (Li + (b : ℕ))) < (𝒪).nLab) := by rw [eL]; omega
      have h2 : Lr + (Lc + (Li + (b : ℕ))) < (𝒪).nLabV := by rw [eV]; omega
      simp only [roPlR, e, val_bind, ltC_val, h1, h2, decide_false, decide_true,
        Bool.false_eq_true, if_false, if_true, subC_val, addN_val]
      simp only [roPl, yiM, Fin.addCases_right]
      rw [rk_li P h Lr Lc Li Scc b, eL]
      omega
  · have e : ((Rk.rk (Sum.inr (Sum.inl (Sum.inl a)) :
        RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) : Fin _) : ℕ) =
        Lr + (Lc + (Li + P.Lin (h + 1))) + Rk.rk a := rfl
    have ha := (Rk.rk a).isLt
    have ca : Rk.card (Bits (Fin Lr)) = 2 ^ Lr := rfl
    have h1 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1))) + (Rk.rk a : ℕ) < (𝒪).nLab) := by
      rw [eL]; omega
    have h2 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1))) + (Rk.rk a : ℕ) < (𝒪).nLabV) := by
      rw [eV]; omega
    have h3 : Lr + (Lc + (Li + P.Lin (h + 1))) + (Rk.rk a : ℕ) < (𝒪).nLabVI := by
      rw [eVI]; omega
    simp only [roPlR, e, val_bind, ltC_val, h1, h2, h3, decide_false, decide_true,
      Bool.false_eq_true, if_false, if_true, subC_val, addN_val]
    show _ = ρ (iRI P h Lr Lc Li Scc a)
    rw [← iRIR_val P h Lr Lc Li Scc a]
    show _ = (𝒪).nLab + (Rk.rk a : ℕ)
    rw [eV]
    omega
  · have e : ((Rk.rk (Sum.inr (Sum.inl (Sum.inr (Sum.inl c))) :
        RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) : Fin _) : ℕ) =
        Lr + (Lc + (Li + P.Lin (h + 1))) + (2 ^ Lr + Rk.rk c) := rfl
    have hc := (Rk.rk c).isLt
    have cc : Rk.card (Bits (Fin Lc)) = 2 ^ Lc := rfl
    have h1 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1))) + (2 ^ Lr + (Rk.rk c : ℕ)) < (𝒪).nLab) := by
      rw [eL]; omega
    have h2 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1))) + (2 ^ Lr + (Rk.rk c : ℕ)) < (𝒪).nLabV) := by
      rw [eV]; omega
    have h3 : Lr + (Lc + (Li + P.Lin (h + 1))) + (2 ^ Lr + (Rk.rk c : ℕ)) < (𝒪).nLabVI := by
      rw [eVI]; omega
    simp only [roPlR, e, val_bind, ltC_val, h1, h2, h3, decide_false, decide_true,
      Bool.false_eq_true, if_false, if_true, subC_val, addN_val]
    show _ = ρ (CallW.ro (RoC.iC c))
    rw [← iCR_val P h Lr Lc Li Scc c]
    show _ = (𝒪).iC + (Rk.rk c : ℕ)
    rw [iC_eq, eV]
    omega
  · have e : ((Rk.rk (Sum.inr (Sum.inl (Sum.inr (Sum.inr p))) :
        RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) : Fin _) : ℕ) =
        Lr + (Lc + (Li + P.Lin (h + 1))) + (2 ^ Lr + (2 ^ Lc + Rk.rk p)) := rfl
    have h1 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1))) + (2 ^ Lr + (2 ^ Lc + (Rk.rk p : ℕ))) <
        (𝒪).nLab) := by rw [eL]; omega
    have h2 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1))) + (2 ^ Lr + (2 ^ Lc + (Rk.rk p : ℕ))) <
        (𝒪).nLabV) := by rw [eV]; omega
    have h3 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1))) + (2 ^ Lr + (2 ^ Lc + (Rk.rk p : ℕ))) <
        (𝒪).nLabVI) := by rw [eVI]; omega
    simp only [roPlR, e, val_bind, ltC_val, h1, h2, h3, decide_false, Bool.false_eq_true,
      if_false, subC_val, addN_val]
    show _ = ρ (gW' P h Lr Lc Li Scc p)
    rw [← gWR_val P h Lr Lc Li Scc p]
    show _ = (𝒪).gW + (Rk.rk p : ℕ)
    rw [eVI]
    omega
  · have e : ((Rk.rk (Sum.inr (Sum.inr (Sum.inl ck)) :
        RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) : Fin _) : ℕ) =
        Lr + (Lc + (Li + P.Lin (h + 1))) + ((2 ^ Lr + (2 ^ Lc + 2 ^ Lr * 2 ^ (Lch P h Li))) +
          Rk.rk ck) := rfl
    have h1 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1))) + ((2 ^ Lr + (2 ^ Lc +
        2 ^ Lr * 2 ^ (Lch P h Li))) + (Rk.rk ck : ℕ)) < (𝒪).nLab) := by rw [eL]; omega
    have h2 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1))) + ((2 ^ Lr + (2 ^ Lc +
        2 ^ Lr * 2 ^ (Lch P h Li))) + (Rk.rk ck : ℕ)) < (𝒪).nLabV) := by rw [eV]; omega
    have h3 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1))) + ((2 ^ Lr + (2 ^ Lc +
        2 ^ Lr * 2 ^ (Lch P h Li))) + (Rk.rk ck : ℕ)) < (𝒪).nLabVI) := by rw [eVI]; omega
    simp only [roPlR, e, val_bind, ltC_val, h1, h2, h3, decide_false, Bool.false_eq_true,
      if_false, subC_val, addN_val]
    show _ = ρ (cwd P h Lr Lc Li Scc ck)
    rw [← cwdR_val P h Lr Lc Li Scc ck]
    show _ = (𝒪).cwd + (Rk.rk ck : ℕ)
    have e' : (𝒪).cwd = (𝒪).gW + 2 ^ Lr * 2 ^ (Lch P h Li) := rfl
    rw [e', eVI]
    omega
  · have e : ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) :
        RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) : Fin _) : ℕ) =
        Lr + (Lc + (Li + P.Lin (h + 1))) + ((2 ^ Lr + (2 ^ Lc + 2 ^ Lr * 2 ^ (Lch P h Li))) +
          (2 ^ Lc * P.kr h + k)) := rfl
    have h1 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1))) + ((2 ^ Lr + (2 ^ Lc +
        2 ^ Lr * 2 ^ (Lch P h Li))) + (2 ^ Lc * P.kr h + (k : ℕ))) < (𝒪).nLab) := by
      rw [eL]; omega
    have h2 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1))) + ((2 ^ Lr + (2 ^ Lc +
        2 ^ Lr * 2 ^ (Lch P h Li))) + (2 ^ Lc * P.kr h + (k : ℕ))) < (𝒪).nLabV) := by
      rw [eV]; omega
    have h3 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1))) + ((2 ^ Lr + (2 ^ Lc +
        2 ^ Lr * 2 ^ (Lch P h Li))) + (2 ^ Lc * P.kr h + (k : ℕ))) < (𝒪).nLabVI) := by
      rw [eVI]; omega
    simp only [roPlR, e, val_bind, ltC_val, h1, h2, h3, decide_false, Bool.false_eq_true,
      if_false, subC_val, addN_val]
    show _ = ρ (ctw P h Lr Lc Li Scc k)
    rw [← ctwR_val P h Lr Lc Li Scc k]
    show _ = (𝒪).ctw + (k : ℕ)
    have e' : (𝒪).ctw = (𝒪).gW + 2 ^ Lr * 2 ^ (Lch P h Li) + 2 ^ Lc * P.kr h := rfl
    rw [e', eVI]
    omega
  · have e : ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) :
        RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) : Fin _) : ℕ) =
        Lr + (Lc + (Li + P.Lin (h + 1))) + ((2 ^ Lr + (2 ^ Lc + 2 ^ Lr * 2 ^ (Lch P h Li))) +
          (2 ^ Lc * P.kr h + (P.kr h + 0))) := rfl
    have h1 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1))) + ((2 ^ Lr + (2 ^ Lc +
        2 ^ Lr * 2 ^ (Lch P h Li))) + (2 ^ Lc * P.kr h + (P.kr h + 0))) < (𝒪).nLab) := by
      rw [eL]; omega
    have h2 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1))) + ((2 ^ Lr + (2 ^ Lc +
        2 ^ Lr * 2 ^ (Lch P h Li))) + (2 ^ Lc * P.kr h + (P.kr h + 0))) < (𝒪).nLabV) := by
      rw [eV]; omega
    have h3 : ¬ (Lr + (Lc + (Li + P.Lin (h + 1))) + ((2 ^ Lr + (2 ^ Lc +
        2 ^ Lr * 2 ^ (Lch P h Li))) + (2 ^ Lc * P.kr h + (P.kr h + 0))) < (𝒪).nLabVI) := by
      rw [eVI]; omega
    simp only [roPlR, e, val_bind, ltC_val, h1, h2, h3, decide_false, Bool.false_eq_true,
      if_false, subC_val, addN_val]
    show _ = ρ (cax P h Lr Lc Li Scc)
    rw [← caxR_val P h Lr Lc Li Scc]
    show _ = (𝒪).cax
    have e' : (𝒪).cax = (𝒪).gW + 2 ^ Lr * 2 ^ (Lch P h Li) + 2 ^ Lc * P.kr h + P.kr h := rfl
    rw [e', eVI]
    omega

/-- The read-only region of the colour circuits. -/
local notation "𝒱" => RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)

/-- The offsets of the wires of the colour circuits of the time slots (`Level.CWs`). -/
local notation "𝒪'" => CWgO.ofN (CWgN.of (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h))
  (hcL l h) (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h)
  (nWg (hcL l h) (jcL l h) (CWt l h)))

/-- **The placement of the colour circuit of time slot `i` on ranks.** -/
theorem chPlR_val [Fintype Scc] [DecidableEq Scc] (i : Fin (2 ^ hcL l h))
    (v : CWs P h Lr Lc Li Scc) :
    (chPlR 𝒪 𝒪' i (Rk.rk v)).val = ρ (chPl P h Lr Lc Li Scc i v) := by
  have f1 : (𝒪').nRo = Rk.card 𝒱 := rfl
  have f2 : (𝒪').md4 = Rk.card 𝒱 + 4 := rfl
  have f3 : (𝒪').nd = Rk.card 𝒱 + 6 := rfl
  have f4 : (𝒪').pp = Rk.card 𝒱 + (4 + 2) +
      Rk.card (WN (hcL l h) (jcL l h) (CWt l h) ⊕ DQ (hcL l h) (jcL l h) (CDt l h)) :=
    Level.CWg.pp_eq _ _ _ _ _ _ _ _ _ _ _
  have f5 : (𝒪').mu = (𝒪').pp + Rk.card Scc := rfl
  have f6 : (𝒪').rs = (𝒪').pp + Rk.card Scc + 2 := rfl
  have f7 : (𝒪').l1 = (𝒪').pp + (Rk.card Scc + (2 + 3 * (nbOf h * (P.wid h + P.wid h)))) := rfl
  have f8 : (𝒪').blk = nbOf h * (P.wid h + P.wid h) := rfl
  have f9 : (𝒪').ww = P.wid h + P.wid h := rfl
  have fP : Rk.card (Level.PPg 𝒱 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) = (𝒪').pp := by
    rw [f4]; rfl
  rcases v with ((r | (s | m)) | v) | (s | (m | (⟨d, b, k⟩ | (v | (v | v)))))
  · -- the read-only region
    have e : ((Rk.rk (Sum.inl (Sum.inl (Sum.inl r)) : CWs P h Lr Lc Li Scc) : Fin _) : ℕ) =
        Rk.rk r := rfl
    have h1 : (Rk.rk r : ℕ) < (𝒪').nRo := by rw [f1]; exact (Rk.rk r).isLt
    simp only [chPlR, e, val_bind, ltC_val, h1, decide_true, if_true]
    exact roPlR_val P h Lr Lc Li Scc r
  · -- the selector
    have e : ((Rk.rk (Sum.inl (Sum.inl (Sum.inr (Sum.inl s))) : CWs P h Lr Lc Li Scc) :
        Fin _) : ℕ) = Rk.card 𝒱 + s := rfl
    have hs := s.isLt
    have h1 : ¬ (Rk.card 𝒱 + (s : ℕ) < (𝒪').nRo) := by rw [f1]; omega
    have h2 : Rk.card 𝒱 + (s : ℕ) < (𝒪').md4 := by rw [f2]; omega
    simp only [chPlR, e, val_bind, ltC_val, h1, h2, decide_false, decide_true,
      Bool.false_eq_true, if_false, if_true, subC_val, addN_val]
    show _ = ρ (q4W P h Lr Lc Li Scc (.inl s))
    rw [← q4WR_val P h Lr Lc Li Scc (.inl s), f1]
    show _ = (𝒪).per + (s : ℕ)
    omega
  · -- the direction and the enable
    have e : ((Rk.rk (Sum.inl (Sum.inl (Sum.inr (Sum.inr m))) : CWs P h Lr Lc Li Scc) :
        Fin _) : ℕ) = Rk.card 𝒱 + (4 + m) := rfl
    have hm := m.isLt
    have h1 : ¬ (Rk.card 𝒱 + (4 + (m : ℕ)) < (𝒪').nRo) := by rw [f1]; omega
    have h2 : ¬ (Rk.card 𝒱 + (4 + (m : ℕ)) < (𝒪').md4) := by rw [f2]; omega
    have h3 : Rk.card 𝒱 + (4 + (m : ℕ)) < (𝒪').nd := by rw [f3]; omega
    simp only [chPlR, e, val_bind, ltC_val, h1, h2, h3, decide_false, decide_true,
      Bool.false_eq_true, if_false, if_true, eqN_val]
    match m with
    | 0 =>
      have h4 : Rk.card 𝒱 + (4 + ((0 : Fin 2) : ℕ)) = (𝒪').md4 := by rw [f2]; rfl
      simp only [h4, decide_true, if_true, val_pure]
      exact waWR_val P h Lr Lc Li Scc
    | 1 =>
      have h4 : ¬ (Rk.card 𝒱 + (4 + ((1 : Fin 2) : ℕ)) = (𝒪').md4) := by
        rw [f2]; simp
      simp only [h4, decide_false, Bool.false_eq_true, if_false, val_pure]
      exact enWR_val P h Lr Lc Li Scc
  · -- the node's wires
    have e : ((Rk.rk (Sum.inl (Sum.inr v) : CWs P h Lr Lc Li Scc) : Fin _) : ℕ) =
        Rk.card 𝒱 + (4 + 2) + Rk.rk v := rfl
    have hv := (Rk.rk v).isLt
    have h1 : ¬ (Rk.card 𝒱 + (4 + 2) + (Rk.rk v : ℕ) < (𝒪').nRo) := by rw [f1]; omega
    have h2 : ¬ (Rk.card 𝒱 + (4 + 2) + (Rk.rk v : ℕ) < (𝒪').md4) := by rw [f2]; omega
    have h3 : ¬ (Rk.card 𝒱 + (4 + 2) + (Rk.rk v : ℕ) < (𝒪').nd) := by rw [f3]; omega
    have h4 : Rk.card 𝒱 + (4 + 2) + (Rk.rk v : ℕ) < (𝒪').pp := by rw [f4]; omega
    simp only [chPlR, e, val_bind, ltC_val, h1, h2, h3, h4, decide_false, decide_true,
      Bool.false_eq_true, if_false, if_true, subC_val, addN_val]
    show _ = ρ (q4W P h Lr Lc Li Scc (.inr (.inr (.inr v))))
    rw [← q4WR_val P h Lr Lc Li Scc (.inr (.inr (.inr v))), f3]
    show _ = (𝒪).per + (4 + (1 + ((hcL l h + 1) + (Rk.rk v : ℕ))))
    have e' : (𝒪).nod = (𝒪).per + 5 + (hcL l h + 1) := rfl
    rw [e']
    omega
  · -- the scratch
    have e : ((Rk.rk (Sum.inr (Sum.inl s) : CWs P h Lr Lc Li Scc) : Fin _) : ℕ) =
        Rk.card (Level.PPg 𝒱 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) + Rk.rk s := rfl
    have hs := (Rk.rk s).isLt
    rw [fP] at e
    have h1 : ¬ ((𝒪').pp + (Rk.rk s : ℕ) < (𝒪').nRo) := by rw [f4, f1]; omega
    have h2 : ¬ ((𝒪').pp + (Rk.rk s : ℕ) < (𝒪').md4) := by rw [f4, f2]; omega
    have h3 : ¬ ((𝒪').pp + (Rk.rk s : ℕ) < (𝒪').nd) := by rw [f4, f3]; omega
    have h4 : ¬ ((𝒪').pp + (Rk.rk s : ℕ) < (𝒪').pp) := by omega
    have h5 : (𝒪').pp + (Rk.rk s : ℕ) < (𝒪').mu := by rw [f5]; omega
    simp only [chPlR, e, val_bind, ltC_val, h1, h2, h3, h4, h5, decide_false, decide_true,
      Bool.false_eq_true, if_false, if_true, subC_val, addN_val, Nat.add_sub_cancel_left]
    exact chWR_val P h Lr Lc Li Scc s
  · -- the calls' mode wires
    have e : ((Rk.rk (Sum.inr (Sum.inr (Sum.inl m)) : CWs P h Lr Lc Li Scc) : Fin _) : ℕ) =
        Rk.card (Level.PPg 𝒱 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) + (Rk.card Scc + m) :=
      rfl
    have hm := m.isLt
    rw [fP] at e
    have h1 : ¬ ((𝒪').pp + (Rk.card Scc + (m : ℕ)) < (𝒪').nRo) := by rw [f4, f1]; omega
    have h2 : ¬ ((𝒪').pp + (Rk.card Scc + (m : ℕ)) < (𝒪').md4) := by rw [f4, f2]; omega
    have h3 : ¬ ((𝒪').pp + (Rk.card Scc + (m : ℕ)) < (𝒪').nd) := by rw [f4, f3]; omega
    have h4 : ¬ ((𝒪').pp + (Rk.card Scc + (m : ℕ)) < (𝒪').pp) := by omega
    have h5 : ¬ ((𝒪').pp + (Rk.card Scc + (m : ℕ)) < (𝒪').mu) := by rw [f5]; omega
    have h6 : (𝒪').pp + (Rk.card Scc + (m : ℕ)) < (𝒪').rs := by rw [f6]; omega
    simp only [chPlR, e, val_bind, ltC_val, h1, h2, h3, h4, h5, h6, decide_false, decide_true,
      Bool.false_eq_true, if_false, if_true, subC_val, addN_val]
    show _ = ρ (pcW P h Lr Lc Li Scc (.inl m))
    rw [← pcWR_val P h Lr Lc Li Scc (.inl m), f5]
    show _ = (𝒪).pc + (m : ℕ)
    omega
  · -- the resources
    have hb := b.isLt
    have hk := k.isLt
    have hd := d.isLt
    have hblk : (k : ℕ) + (P.wid h + P.wid h) * b < nbOf h * (P.wid h + P.wid h) := by
      calc (k : ℕ) + (P.wid h + P.wid h) * b < (P.wid h + P.wid h) + (P.wid h + P.wid h) * b :=
            by omega
        _ = (P.wid h + P.wid h) * (b + 1) := by ring
        _ ≤ (P.wid h + P.wid h) * nbOf h := Nat.mul_le_mul_left _ hb
        _ = nbOf h * (P.wid h + P.wid h) := Nat.mul_comm _ _
    have hdb : nbOf h * (P.wid h + P.wid h) * d + nbOf h * (P.wid h + P.wid h) ≤
        3 * (nbOf h * (P.wid h + P.wid h)) := by
      have : (d : ℕ) + 1 ≤ 3 := by omega
      calc nbOf h * (P.wid h + P.wid h) * d + nbOf h * (P.wid h + P.wid h)
          = nbOf h * (P.wid h + P.wid h) * (d + 1) := by ring
        _ ≤ nbOf h * (P.wid h + P.wid h) * 3 := Nat.mul_le_mul_left _ this
        _ = 3 * (nbOf h * (P.wid h + P.wid h)) := Nat.mul_comm _ _
    have e : ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inl (d, b, k)))) :
        CWs P h Lr Lc Li Scc) : Fin _) : ℕ) =
        (𝒪').pp + (Rk.card Scc + (2 + ((k + (P.wid h + P.wid h) * b) +
          nbOf h * (P.wid h + P.wid h) * d))) := by
      have e0 : ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inl (d, b, k)))) :
          CWs P h Lr Lc Li Scc) : Fin _) : ℕ) =
          Rk.card (Level.PPg 𝒱 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) +
          (Rk.card Scc + (2 + ((Rk.rk ((d, b, k) : Fin 3 × (Fin (nbOf h) ×
            Fin (P.wid h + P.wid h))) : Fin _) : ℕ))) := rfl
      rw [e0, fP, Rk.rk_pair, Rk.rk_pair]
      simp only [Rk.rk_fin, Rk.card_prod, Rk.card_fin]
    have h1 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + ((k + (P.wid h + P.wid h) * b) +
        nbOf h * (P.wid h + P.wid h) * d))) < (𝒪').nRo) := by rw [f4, f1]; omega
    have h2 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + ((k + (P.wid h + P.wid h) * b) +
        nbOf h * (P.wid h + P.wid h) * d))) < (𝒪').md4) := by rw [f4, f2]; omega
    have h3 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + ((k + (P.wid h + P.wid h) * b) +
        nbOf h * (P.wid h + P.wid h) * d))) < (𝒪').nd) := by rw [f4, f3]; omega
    have h4 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + ((k + (P.wid h + P.wid h) * b) +
        nbOf h * (P.wid h + P.wid h) * d))) < (𝒪').pp) := by omega
    have h5 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + ((k + (P.wid h + P.wid h) * b) +
        nbOf h * (P.wid h + P.wid h) * d))) < (𝒪').mu) := by rw [f5]; omega
    have h6 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + ((k + (P.wid h + P.wid h) * b) +
        nbOf h * (P.wid h + P.wid h) * d))) < (𝒪').rs) := by rw [f6]; omega
    have h7 : (𝒪').pp + (Rk.card Scc + (2 + ((k + (P.wid h + P.wid h) * b) +
        nbOf h * (P.wid h + P.wid h) * d))) < (𝒪').l1 := by rw [f7]; omega
    have hs : (𝒪').pp + (Rk.card Scc + (2 + ((k + (P.wid h + P.wid h) * b) +
        nbOf h * (P.wid h + P.wid h) * d))) - (𝒪').rs =
        (k + (P.wid h + P.wid h) * b) + nbOf h * (P.wid h + P.wid h) * d := by
      rw [f6]; omega
    have hpos : 0 < nbOf h * (P.wid h + P.wid h) := by omega
    have hw : 0 < P.wid h + P.wid h := by omega
    have q1 : ((k + (P.wid h + P.wid h) * b) + nbOf h * (P.wid h + P.wid h) * d) /
        (nbOf h * (P.wid h + P.wid h)) = d := by
      rw [Nat.mul_comm (nbOf h * (P.wid h + P.wid h)) d, Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt hblk, zero_add]
    have q2 : ((k + (P.wid h + P.wid h) * b) + nbOf h * (P.wid h + P.wid h) * d) %
        (nbOf h * (P.wid h + P.wid h)) = k + (P.wid h + P.wid h) * b := by
      rw [Nat.mul_comm (nbOf h * (P.wid h + P.wid h)) d, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hblk]
    have q3 : ((k : ℕ) + (P.wid h + P.wid h) * b) / (P.wid h + P.wid h) = b := by
      rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hk, zero_add]
    have q4 : ((k : ℕ) + (P.wid h + P.wid h) * b) % (P.wid h + P.wid h) = k := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    simp only [chPlR, e, val_bind, ltC_val, h1, h2, h3, h4, h5, h6, h7, decide_false,
      decide_true, Bool.false_eq_true, if_false, if_true, subC_val, hs, divC_val, modC_val, f8,
      f9, q1, q2, q3, q4]
    show _ = ρ ((ulay P h Lr Lc Li Scc).W.yW (RRev.trG (hHn h) i b) d k)
    rw [← ulayYWR_val P h Lr Lc Li Scc (RRev.trG (hHn h) i b) d k]
    rfl
  · -- the first computed-bit register
    have e : ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl v)))) :
        CWs P h Lr Lc Li Scc) : Fin _) : ℕ) =
        Rk.card (Level.PPg 𝒱 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) + (Rk.card Scc +
          (2 + (3 * (nbOf h * (P.wid h + P.wid h)) + Rk.rk v))) := rfl
    rw [fP] at e
    have h1 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        (Rk.rk v : ℕ)))) < (𝒪').nRo) := by rw [f4, f1]; omega
    have h2 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        (Rk.rk v : ℕ)))) < (𝒪').md4) := by rw [f4, f2]; omega
    have h3 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        (Rk.rk v : ℕ)))) < (𝒪').nd) := by rw [f4, f3]; omega
    have h4 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        (Rk.rk v : ℕ)))) < (𝒪').pp) := by omega
    have h5 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        (Rk.rk v : ℕ)))) < (𝒪').mu) := by rw [f5]; omega
    have h6 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        (Rk.rk v : ℕ)))) < (𝒪').rs) := by rw [f6]; omega
    have h7 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        (Rk.rk v : ℕ)))) < (𝒪').l1) := by rw [f7]; omega
    simp only [chPlR, e, val_bind, ltC_val, h1, h2, h3, h4, h5, h6, h7, decide_false,
      Bool.false_eq_true, if_false, subC_val, addN_val]
    show _ = ρ (pcW P h Lr Lc Li Scc (.inr (.inl v)))
    rw [← pcWR_val P h Lr Lc Li Scc (.inr (.inl v)), f7]
    show _ = (𝒪).pc + (2 + (Rk.rk v : ℕ))
    omega
  · -- the second computed-bit register
    have e : ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl v))))) :
        CWs P h Lr Lc Li Scc) : Fin _) : ℕ) =
        Rk.card (Level.PPg 𝒱 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) + (Rk.card Scc +
          (2 + (3 * (nbOf h * (P.wid h + P.wid h)) + ((6 + 23) + Rk.rk v)))) := rfl
    rw [fP] at e
    have h7 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        ((6 + 23) + (Rk.rk v : ℕ))))) < (𝒪').l1) := by rw [f7]; omega
    have h6 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        ((6 + 23) + (Rk.rk v : ℕ))))) < (𝒪').rs) := by rw [f6]; omega
    have h5 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        ((6 + 23) + (Rk.rk v : ℕ))))) < (𝒪').mu) := by rw [f5]; omega
    have h4 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        ((6 + 23) + (Rk.rk v : ℕ))))) < (𝒪').pp) := by omega
    have h3 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        ((6 + 23) + (Rk.rk v : ℕ))))) < (𝒪').nd) := by rw [f4, f3]; omega
    have h2 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        ((6 + 23) + (Rk.rk v : ℕ))))) < (𝒪').md4) := by rw [f4, f2]; omega
    have h1 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        ((6 + 23) + (Rk.rk v : ℕ))))) < (𝒪').nRo) := by rw [f4, f1]; omega
    simp only [chPlR, e, val_bind, ltC_val, h1, h2, h3, h4, h5, h6, h7, decide_false,
      Bool.false_eq_true, if_false, subC_val, addN_val]
    show _ = ρ (pcW P h Lr Lc Li Scc (.inr (.inr (.inl v))))
    rw [← pcWR_val P h Lr Lc Li Scc (.inr (.inr (.inl v))), f7]
    show _ = (𝒪).pc + (2 + ((6 + 23) + (Rk.rk v : ℕ)))
    omega
  · -- the third computed-bit register
    have e : ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr v))))) :
        CWs P h Lr Lc Li Scc) : Fin _) : ℕ) =
        Rk.card (Level.PPg 𝒱 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) + (Rk.card Scc +
          (2 + (3 * (nbOf h * (P.wid h + P.wid h)) + ((6 + 23) + ((1 + 2 * hcL l h) +
            Rk.rk v))))) := rfl
    rw [fP] at e
    have h7 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        ((6 + 23) + ((1 + 2 * hcL l h) + (Rk.rk v : ℕ)))))) < (𝒪').l1) := by rw [f7]; omega
    have h6 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        ((6 + 23) + ((1 + 2 * hcL l h) + (Rk.rk v : ℕ)))))) < (𝒪').rs) := by rw [f6]; omega
    have h5 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        ((6 + 23) + ((1 + 2 * hcL l h) + (Rk.rk v : ℕ)))))) < (𝒪').mu) := by rw [f5]; omega
    have h4 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        ((6 + 23) + ((1 + 2 * hcL l h) + (Rk.rk v : ℕ)))))) < (𝒪').pp) := by omega
    have h3 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        ((6 + 23) + ((1 + 2 * hcL l h) + (Rk.rk v : ℕ)))))) < (𝒪').nd) := by
      rw [f4, f3]; omega
    have h2 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        ((6 + 23) + ((1 + 2 * hcL l h) + (Rk.rk v : ℕ)))))) < (𝒪').md4) := by
      rw [f4, f2]; omega
    have h1 : ¬ ((𝒪').pp + (Rk.card Scc + (2 + (3 * (nbOf h * (P.wid h + P.wid h)) +
        ((6 + 23) + ((1 + 2 * hcL l h) + (Rk.rk v : ℕ)))))) < (𝒪').nRo) := by
      rw [f4, f1]; omega
    simp only [chPlR, e, val_bind, ltC_val, h1, h2, h3, h4, h5, h6, h7, decide_false,
      Bool.false_eq_true, if_false, subC_val, addN_val]
    show _ = ρ (pcW P h Lr Lc Li Scc (.inr (.inr (.inr v))))
    rw [← pcWR_val P h Lr Lc Li Scc (.inr (.inr (.inr v))), f7]
    show _ = (𝒪).pc + (2 + ((6 + 23) + ((1 + 2 * hcL l h) + (Rk.rk v : ℕ))))
    omega

end Val


/-! ### The counted rank functions of an invocation -/

/-- **The sizes of the wires of the colour circuits** of the time slots (`Level.CWs`), from the
sizes `N` of the invocation and the size `nRo` of the read-only region of the colour circuits. -/
def IWN.cwN (N : IWN) (nRo : ℕ) : CWgN :=
  ⟨nRo, N.pl.hc, N.pl.jc, N.pl.nCW, N.pl.nCD, N.nSc, N.pl.nb, N.pl.w, 23, 2 * N.pl.hc,
    N.pl.nWN⟩

/-- **The counted rank functions of the wires of an invocation** with the sizes `N`: every field
computes the offsets (`offC`; the placements of the time slots also the offsets of their colour
wires, `Level.CWg.offC`) and then the rank of the wire. -/
def irkN (N : IWN) : InvG.IRk where
  md := fun i => do let O ← offC N; mdR O i
  en := do let O ← offC N; enWR O
  yi := fun k => do let O ← offC N; yiChR O k
  iR := fun a => do let O ← offC N; iRIR O a
  e := fun b => do let O ← offC N; eWR O b
  g := fun p => do let O ← offC N; gWR O p
  reg := fun x => do let O ← offC N; ulayER O x
  pks := fun s => do let O ← offC N; ulayFR O s
  r := fun i => do let O ← offC N; rWR O i
  gB := fun j => do let O ← offC N; ulayGBR O j
  eB := fun j => do let O ← offC N; ulayEBR O j
  iG := fun p => do let O ← offC N; iGR O p
  iC := fun c => do let O ← offC N; iCR O c
  wd := fun ck => do let O ← offC N; wdIR O ck
  ax := do let O ← offC N; axR O
  tg := fun k => do let O ← offC N; tgCR O k
  tg0 := do let O ← offC N; tgC₀R O
  q4 := fun x => do let O ← offC N; q4WR O x
  anS := fun k => do let O ← offC N; anSWR O k
  anG := fun k => do let O ← offC N; anGWR O k
  wmu := fun k => do let O ← offC N; wμR O k
  wsd := fun k => do let O ← offC N; wsdR O k
  wsc := fun x => do let O ← offC N; wscR O x
  dat := fun x => do let O ← offC N; datR O x
  swd := fun ck => do let O ← offC N; swdR O ck
  sax := do let O ← offC N; saxR O
  ts := fun k => do let O ← offC N; tsWR O k
  chPl := fun i x => do
    let O ← offC N
    let O' ← Level.CWg.offC (N.cwN O.nRoV)
    chPlR O O' i x
  roV := fun x => do let O ← offC N; roVR O x

section OK

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Rk Scc]

/-- The sizes of the colour wires of the time slots, from the sizes of the invocation. -/
lemma cwN_of : (IWN.of P h Lr Lc Li Scc).cwN (IWO.ofN (IWN.of P h Lr Lc Li Scc)).nRoV =
    CWgN.of (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) (hcL l h) (jcL l h)
      (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h)
      (nWg (hcL l h) (jcL l h) (CWt l h)) := by
  rw [← card_RoV P h Lr Lc Li Scc, nWg_eq]
  show CWgN.mk _ _ _ _ _ _ _ _ _ _ (3 + ((hcL l h + jcL l h) + Rk.card (CWt l h))) =
    CWgN.mk _ _ _ _ _ _ _ _ _ _ (2 + (1 + ((hcL l h + jcL l h) + Rk.card (CWt l h))))
  congr 1
  omega

/-- **The counted rank functions compute the ranks of the wires of the invocation** (the
hypotheses `InvG.IRk.OK` of the generator of an invocation), for the sizes of the invocation. -/
theorem irkN_OK (hl : 4095 ≤ l) (hh : h ≤ Depth.kk l) [Fintype Scc] [DecidableEq Scc] (N : IWN)
    (hN : N = IWN.of P h Lr Lc Li Scc) : (irkN N).OK P hl h hh Lr Lc Li Scc := by
  subst hN
  have hO : (offC (IWN.of P h Lr Lc Li Scc)).val = IWO.ofN (IWN.of P h Lr Lc Li Scc) :=
    offC_val _
  exact {
    md := fun i => by simp only [irkN, val_bind, hO]; exact mdR_val P h Lr Lc Li Scc i
    en := by simp only [irkN, val_bind, hO]; exact enWR_val P h Lr Lc Li Scc
    yi := fun k => by simp only [irkN, val_bind, hO]; exact yiChR_val P h Lr Lc Li Scc k
    iR := fun a => by simp only [irkN, val_bind, hO]; exact iRIR_val P h Lr Lc Li Scc a
    e := fun b => by simp only [irkN, val_bind, hO]; exact eWR_val P h Lr Lc Li Scc b
    g := fun p => by simp only [irkN, val_bind, hO]; exact gWR_val P h Lr Lc Li Scc p
    reg := fun x => by simp only [irkN, val_bind, hO]; exact ulayER_val P h Lr Lc Li Scc x
    pks := fun x => by simp only [irkN, val_bind, hO]; exact ulayFR_val P h Lr Lc Li Scc x
    r := fun i => by simp only [irkN, val_bind, hO]; exact ulayRR_val P h Lr Lc Li Scc i
    gB := fun j => by simp only [irkN, val_bind, hO]; exact ulayGBR_val P h Lr Lc Li Scc j
    eB := fun j => by simp only [irkN, val_bind, hO]; exact ulayEBR_val P h Lr Lc Li Scc j
    iG := fun p => by simp only [irkN, val_bind, hO]; exact iGR_val P h Lr Lc Li Scc p
    iC := fun c => by simp only [irkN, val_bind, hO]; exact iCR_val P h Lr Lc Li Scc c
    wd := fun ck => by simp only [irkN, val_bind, hO]; exact wdIR_val P h Lr Lc Li Scc ck
    ax := by simp only [irkN, val_bind, hO]; exact axR_val P h Lr Lc Li Scc
    tg := fun k => by simp only [irkN, val_bind, hO]; exact tgCR_val P h Lr Lc Li Scc k
    tg0 := by simp only [irkN, val_bind, hO]; exact tgC₀R_val P h Lr Lc Li Scc
    q4 := fun x => by simp only [irkN, val_bind, hO]; exact q4WR_val P h Lr Lc Li Scc x
    anS := fun k => by simp only [irkN, val_bind, hO]; exact anSWR_val P h Lr Lc Li Scc k
    anG := fun k => by simp only [irkN, val_bind, hO]; exact anGWR_val P h Lr Lc Li Scc k
    wmu := fun k => by simp only [irkN, val_bind, hO]; exact wμR_val P h Lr Lc Li Scc k
    wsd := fun k => by simp only [irkN, val_bind, hO]; exact wsdR_val P h Lr Lc Li Scc k
    wsc := fun x => by simp only [irkN, val_bind, hO]; exact wscR_val P h Lr Lc Li Scc x
    dat := fun x => by
      simp only [irkN, val_bind, hO]; exact wLay_datR_val P h Lr Lc Li Scc hl hh x
    swd := fun ck => by simp only [irkN, val_bind, hO]; exact swdR_val P h Lr Lc Li Scc ck
    sax := by simp only [irkN, val_bind, hO]; exact saxR_val P h Lr Lc Li Scc
    ts := fun k => by simp only [irkN, val_bind, hO]; exact tsWR_val P h Lr Lc Li Scc k
    chPl := fun i v => by
      simp only [irkN, val_bind, hO, Level.CWg.offC_val, cwN_of]
      exact chPlR_val P h Lr Lc Li Scc i v
    roV := fun x => by simp only [irkN, val_bind, hO]; exact roVR_val P h Lr Lc Li Scc x }

end OK

end IL

end Gen

end Graded
