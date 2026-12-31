import GradedSynthesis.Gen.BasicReg
import GradedSynthesis.Precision.Circuit

/-!
# Counted wire maps and gate lists of the amplified word (Section 9.3, Theorem 2.2)

The persistent wires of Section 9.2 are `Block.PB D w k = D ⊕ (Fin w ⊕ (Pers k ⊕ (Fin 2 ⊕ Fin 1)))`
(data, program work, index and coins, two mode bits, the failure flag), and all wires of the
amplified word are `Amp.GW D w k t = PB D w k ⊕ (Fin t ⊕ (Tmp k ⊕ Fin |restW|))`. For a ranked
data type `D` (`Rk D`, with `nD = Rk.card D` elements) the ranks (`Rk`) of these wires are
explicit, and this file computes them by counted arithmetic:

* `Block.dWR`, `wWR`, `pWR`, `mWR`, `fWR`, `labWR`, `hSelR`, `cardPBR`: the ranks of the wires
  `Block.dW d`, `wW j`, `pW p`, `mW m`, `fW`, `labW l` and `hSel a` from the ranks of their
  arguments, and the number of persistent wires;
* `Amp.c0R`, `c1R`, `m0R`, `m1R`: the coins `Amp.c0`, `Amp.c1` and the mode bits `Amp.m0`,
  `Amp.m1`;
* `Amp.fSelR`, `fPrepR`, `fReflR`: the layout maps `Amp.fSel`, `Amp.fPrep`, `Amp.fRefl` on ranks.

Each value lemma states `(…R …).val = Rk.rk (…)`. With a counted numbering `wR` of the persistent
wires on their ranks (`(wR (Rk.rk v)).val = f v`), the generators `Amp.orGR`, `Amp.flagGR`,
`Amp.swapGR` produce the gate lists `Amp.orG`, `Amp.flagG`, `Amp.swapG` relabelled by `f`, and
`Amp.restWR` the wire list `Amp.restW` relabelled by `f`.
-/

namespace Graded

namespace Gen

open Exec

/-! ### The persistent wires -/

namespace Block

section Ranks

variable {D : Type} [Rk D] {w k : ℕ}

/-- The rank of the data wire `dW d`, from the rank `r` of `d`: `r`. -/
def dWR (r : ℕ) : Cnt ℕ := pure r

/-- The rank of the work wire `wW j`: `nD + j`. -/
def wWR (nD j : ℕ) : Cnt ℕ := addN nD j

/-- The rank of the index-or-coin wire `pW p`, from the rank `r` of `p : Pers k`:
`nD + (w + r)`. -/
def pWR (nD w r : ℕ) : Cnt ℕ := do
  let s ← addN w r
  addN nD s

/-- The rank of the mode wire `mW m`: `nD + (w + ((k + 2) + m))`. -/
def mWR (nD w k m : ℕ) : Cnt ℕ := do
  let a ← addN k 2
  let b ← addN a m
  pWR nD w b

/-- The rank of the failure flag `fW`: `nD + (w + ((k + 2) + 2))`. -/
def fWR (nD w k : ℕ) : Cnt ℕ := mWR nD w k 2

/-- The number of persistent wires: `nD + (w + ((k + 2) + 3))`. -/
def cardPBR (nD w k : ℕ) : Cnt ℕ := mWR nD w k 3

/-- The rank of the label wire `labW l`: the first coin for `l = 0`, index bit `l − 1`
otherwise. -/
def labWR (nD w k l : ℕ) : Cnt ℕ := do
  let e ← eqN l 0
  if e then pWR nD w k
  else do
    let l' ← subC l 1
    pWR nD w l'

/-- The rank of `hSel a` from the rank `r` of `a : Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))`. -/
def hSelR (nD w k r : ℕ) : Cnt ℕ := do
  let c₁ ← ltC r 2
  if c₁ then mWR nD w k r
  else do
    let r₁ ← subC r 2
    let k₁ ← addN k 1
    let c₂ ← ltC r₁ k₁
    if c₂ then labWR nD w k r₁
    else do
      let r₂ ← subC r₁ k₁
      let c₃ ← ltC r₂ nD
      if c₃ then dWR r₂
      else do
        let r₃ ← subC r₂ nD
        wWR nD r₃

lemma dWR_val (d : D) :
    (dWR (Rk.rk d)).val = (Rk.rk (Graded.Block.dW d : Block.PB D w k) : ℕ) := by
  simp [dWR]

lemma wWR_val (j : Fin w) :
    (wWR (Rk.card D) j).val = (Rk.rk (Graded.Block.wW j : Block.PB D w k) : ℕ) := by
  simp [wWR]

lemma pWR_val (p : Coins.Pers k) :
    (pWR (Rk.card D) w (Rk.rk p)).val = (Rk.rk (Graded.Block.pW p : Block.PB D w k) : ℕ) := by
  simp [pWR]

lemma mWR_val (m : Fin 2) :
    (mWR (Rk.card D) w k m).val = (Rk.rk (Graded.Block.mW m : Block.PB D w k) : ℕ) := by
  simp [mWR, pWR]

lemma fWR_val : (fWR (Rk.card D) w k).val = (Rk.rk (Graded.Block.fW : Block.PB D w k) : ℕ) := by
  simp [fWR, mWR, pWR]

lemma cardPBR_val : (cardPBR (Rk.card D) w k).val = Rk.card (Block.PB D w k) := by
  simp [cardPBR, mWR, pWR]

lemma labWR_val (l : Fin (k + 1)) :
    (labWR (Rk.card D) w k l).val = (Rk.rk (Graded.Block.labW l : Block.PB D w k) : ℕ) := by
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨i, rfl⟩
  · simp [labWR, pWR]
  · simp [labWR, pWR]

lemma hSelR_val (a : Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))) :
    (hSelR (Rk.card D) w k (Rk.rk a)).val =
      (Rk.rk (Graded.Block.hSel a : Block.PB D w k) : ℕ) := by
  rcases a with m | l | d | j
  · have hm : (m : ℕ) < 2 := m.isLt
    have := mWR_val (D := D) (w := w) (k := k) m
    simp only [Rk.rk_inl, Rk.rk_fin] at this ⊢
    simp only [hSelR, val_bind, ltC_val, hm, decide_true, if_true]
    rw [this]
    rfl
  · have h1 : ¬ (2 + (l : ℕ) < 2) := by omega
    have h2 : (l : ℕ) < k + 1 := l.isLt
    have := labWR_val (D := D) (w := w) (k := k) l
    simp only [hSelR, val_bind, ltC_val, subC_val, addN_val, Rk.rk_inr, Rk.rk_inl, Rk.card_fin,
      Rk.rk_fin, h1, decide_false, Bool.false_eq_true, if_false, Nat.add_sub_cancel_left, h2,
      decide_true, if_true]
    rw [this]
    rfl
  · have h1 : ¬ (2 + ((k + 1) + (Rk.rk d : ℕ)) < 2) := by omega
    have h2 : ¬ ((k + 1) + (Rk.rk d : ℕ) < k + 1) := by omega
    have h3 : (Rk.rk d : ℕ) < Rk.card D := (Rk.rk d).isLt
    simp only [hSelR, val_bind, ltC_val, subC_val, addN_val, Rk.rk_inr, Rk.rk_inl, Rk.card_fin,
      Rk.card_sum, h1, h2, decide_false, Bool.false_eq_true, if_false, Nat.add_sub_cancel_left,
      h3, decide_true, if_true, dWR, val_pure]
    rfl
  · have h1 : ¬ (2 + ((k + 1) + (Rk.card D + (j : ℕ))) < 2) := by omega
    have h2 : ¬ ((k + 1) + (Rk.card D + (j : ℕ)) < k + 1) := by omega
    have h3 : ¬ (Rk.card D + (j : ℕ) < Rk.card D) := by omega
    simp only [hSelR, val_bind, ltC_val, subC_val, addN_val, Rk.rk_inr, Rk.card_fin,
      Rk.card_sum, Rk.rk_fin, h1, h2, h3, decide_false, Bool.false_eq_true, if_false,
      Nat.add_sub_cancel_left, wWR]
    rfl

/-! Costs of the persistent-wire ranks, for operands below `2^Z`. -/

@[simp] lemma dWR_cost (r : ℕ) : (dWR r).cost = 0 := rfl

lemma wWR_cost_le {Z : ℕ} (nD j : ℕ) (hZ : nD + j < 2 ^ Z) : (wWR nD j).cost ≤ cB Z :=
  cN_le_cB (by omega) (by omega)

lemma pWR_cost_le {Z : ℕ} (nD w r : ℕ) (hZ : nD + w + r < 2 ^ Z) :
    (pWR nD w r).cost ≤ 2 * cB Z := by
  have h1 : cN w r ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 : cN nD (w + r) ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [pWR, cost_bind, addN_cost, addN_val]
  omega

lemma mWR_cost_le {Z : ℕ} (nD w k m : ℕ) (hm : m ≤ 3) (hZ : nD + w + k + 8 < 2 ^ Z) :
    (mWR nD w k m).cost ≤ 4 * cB Z := by
  have h1 : cN k 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 : cN (k + 2) m ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 := pWR_cost_le (Z := Z) nD w (k + 2 + m) (by omega)
  simp only [mWR, cost_bind, addN_cost, addN_val]
  omega

lemma fWR_cost_le {Z : ℕ} (nD w k : ℕ) (hZ : nD + w + k + 8 < 2 ^ Z) :
    (fWR nD w k).cost ≤ 4 * cB Z :=
  mWR_cost_le nD w k 2 (by omega) hZ

lemma cardPBR_cost_le {Z : ℕ} (nD w k : ℕ) (hZ : nD + w + k + 8 < 2 ^ Z) :
    (cardPBR nD w k).cost ≤ 4 * cB Z :=
  mWR_cost_le nD w k 3 (by omega) hZ

lemma labWR_cost_le {Z : ℕ} (nD w k l : ℕ) (hl : l < k + 1) (hZ : nD + w + k + 8 < 2 ^ Z) :
    (labWR nD w k l).cost ≤ 4 * cB Z := by
  have h1 : cN l 0 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 : cN l 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 := pWR_cost_le (Z := Z) nD w k (by omega)
  have h4 := pWR_cost_le (Z := Z) nD w (l - 1) (by omega)
  simp only [labWR, cost_bind, eqN_cost, eqN_val]
  split_ifs
  · omega
  · simp only [cost_bind, subC_cost, subC_val]
    omega

/-- The rank of `hSel a` costs at most `10 cB Z`, for ranks `r` of the domain. -/
lemma hSelR_cost_le {Z : ℕ} (nD w k r : ℕ) (hr : r < 2 + ((k + 1) + (nD + w)))
    (hZ : nD + w + k + 8 < 2 ^ Z) : (hSelR nD w k r).cost ≤ 10 * cB Z := by
  have c₁ : cN r 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c₂ : cN r 2 ≤ cB Z := c₁
  have c₃ : cN k 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c₄ : cN (r - 2) (k + 1) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c₅ : cN (r - 2 - (k + 1)) nD ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c₆ : cN nD (r - 2 - (k + 1) - nD) ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [hSelR, cost_bind, ltC_cost, ltC_val]
  split_ifs with h₁
  · have := mWR_cost_le (Z := Z) nD w k r (by simp at h₁; omega) hZ
    omega
  · simp only [cost_bind, subC_cost, subC_val, addN_cost, addN_val, ltC_cost, ltC_val]
    split_ifs with h₂
    · have := labWR_cost_le (Z := Z) nD w k (r - 2) (by simp at h₂; omega) hZ
      omega
    · simp only [cost_bind, subC_cost, subC_val, ltC_cost, ltC_val]
      split_ifs with h₃
      · simp only [dWR, cost_pure]
        omega
      · simp only [cost_bind, subC_cost, subC_val, wWR, addN_cost]
        omega

end Ranks

end Block

/-! ### The amplified word -/

namespace Amp

section Pers

variable {D : Type} [Rk D] {w k : ℕ}

/-- The rank of the first coin `Amp.c0 = pW (inr 0)`: `nD + (w + k)`. -/
def c0R (nD w k : ℕ) : Cnt ℕ := Block.pWR nD w k

/-- The rank of the second coin `Amp.c1 = pW (inr 1)`: `nD + (w + (k + 1))`. -/
def c1R (nD w k : ℕ) : Cnt ℕ := do
  let r ← addN k 1
  Block.pWR nD w r

/-- The rank of the forward mode bit `Amp.m0 = mW 0`. -/
abbrev m0R (nD w k : ℕ) : Cnt ℕ := Block.mWR nD w k 0

/-- The rank of the adjoint mode bit `Amp.m1 = mW 1`. -/
abbrev m1R (nD w k : ℕ) : Cnt ℕ := Block.mWR nD w k 1

lemma c0R_val : (c0R (Rk.card D) w k).val = (Rk.rk (Graded.Amp.c0 : Block.PB D w k) : ℕ) := by
  simp [c0R, Block.pWR]

lemma c1R_val : (c1R (Rk.card D) w k).val = (Rk.rk (Graded.Amp.c1 : Block.PB D w k) : ℕ) := by
  simp [c1R, Block.pWR]

lemma m0R_val : (m0R (Rk.card D) w k).val = (Rk.rk (Graded.Amp.m0 : Block.PB D w k) : ℕ) :=
  Block.mWR_val 0

lemma m1R_val : (m1R (Rk.card D) w k).val = (Rk.rk (Graded.Amp.m1 : Block.PB D w k) : ℕ) :=
  Block.mWR_val 1

lemma c0R_cost_le {Z : ℕ} (nD w k : ℕ) (hZ : nD + w + k + 8 < 2 ^ Z) :
    (c0R nD w k).cost ≤ 4 * cB Z := by
  have := Block.pWR_cost_le (Z := Z) nD w k (by omega)
  rw [c0R]
  omega

lemma c1R_cost_le {Z : ℕ} (nD w k : ℕ) (hZ : nD + w + k + 8 < 2 ^ Z) :
    (c1R nD w k).cost ≤ 4 * cB Z := by
  have h1 : cN k 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have := Block.pWR_cost_le (Z := Z) nD w (k + 1) (by omega)
  simp only [c1R, cost_bind, addN_cost, addN_val]
  omega

/-- **The counted mode-bit toggle** (`Amp.orG`): toggle `m0` by `z₀ ∨ z₁`. -/
def orGR (nD w k : ℕ) (wR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let a ← numC wR (c0R nD w k)
  let b ← numC wR (c1R nD w k)
  let m ← numC wR (m0R nD w k)
  litC [Gate.x a, Gate.x b, Gate.toffoli a b m, Gate.x m, Gate.x a, Gate.x b]

/-- **The counted flag toggle** (`Amp.flagG`): toggle `fW` by `¬z₀ ∧ ¬z₁`. -/
def flagGR (nD w k : ℕ) (wR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let a ← numC wR (c0R nD w k)
  let b ← numC wR (c1R nD w k)
  let fl ← numC wR (Block.fWR nD w k)
  litC [Gate.x a, Gate.x b, Gate.toffoli a b fl, Gate.x a, Gate.x b]

/-- **The counted exchange of the mode bits** (`Amp.swapG`). -/
def swapGR (nD w k : ℕ) (wR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let m₀ ← numC wR (m0R nD w k)
  let m₁ ← numC wR (m1R nD w k)
  litC [Gate.cnot m₀ m₁, Gate.cnot m₁ m₀, Gate.cnot m₀ m₁]

theorem orGR_val (f : Block.PB D w k → ℕ) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : Block.PB D w k, (wR (Rk.rk v)).val = f v) :
    (orGR (Rk.card D) w k wR).val = (Graded.Amp.orG : List (Gate (Block.PB D w k))).map
      (Gate.map f) := by
  simp only [orGR, val_bind, litC_val, numC_val hw c0R_val, numC_val hw c1R_val,
    numC_val hw m0R_val, Graded.Amp.orG]
  simp [Gate.map]

theorem flagGR_val (f : Block.PB D w k → ℕ) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : Block.PB D w k, (wR (Rk.rk v)).val = f v) :
    (flagGR (Rk.card D) w k wR).val = (Graded.Amp.flagG : List (Gate (Block.PB D w k))).map
      (Gate.map f) := by
  simp only [flagGR, val_bind, litC_val, numC_val hw c0R_val, numC_val hw c1R_val,
    numC_val hw Block.fWR_val, Graded.Amp.flagG]
  simp [Gate.map]

theorem swapGR_val (f : Block.PB D w k → ℕ) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : Block.PB D w k, (wR (Rk.rk v)).val = f v) :
    (swapGR (Rk.card D) w k wR).val = (Graded.Amp.swapG : List (Gate (Block.PB D w k))).map
      (Gate.map f) := by
  simp only [swapGR, val_bind, litC_val, numC_val hw m0R_val, numC_val hw m1R_val,
    Graded.Amp.swapG]
  simp [Gate.map]

/-- The persistent wires have ranks below `nD + w + k + 5`. -/
lemma rk_lt_cardPB (v : Block.PB D w k) :
    (Rk.rk v : ℕ) < Rk.card D + w + k + 5 := by
  have := (Rk.rk v).isLt
  simp only [Rk.card_sum, Rk.card_fin] at this
  omega

theorem orGR_cost_le {Z cw : ℕ} (nD w k : ℕ) (wR : ℕ → Cnt ℕ) (hZ : nD + w + k + 8 < 2 ^ Z)
    (hw : ∀ r, r < nD + w + k + 5 → (wR r).cost ≤ cw) :
    (orGR nD w k wR).cost ≤ 3 * (4 * cB Z + cw) + 6 := by
  have a₁ := c0R_cost_le nD w k hZ
  have a₂ := c1R_cost_le nD w k hZ
  have a₃ : (m0R nD w k).cost ≤ 4 * cB Z := Block.mWR_cost_le nD w k 0 (by omega) hZ
  have b₁ := hw (c0R nD w k).val (by simp [c0R, Block.pWR]; omega)
  have b₂ := hw (c1R nD w k).val (by simp [c1R, Block.pWR]; omega)
  have b₃ := hw (m0R nD w k).val (by simp [m0R, Block.mWR, Block.pWR]; omega)
  simp only [orGR, cost_bind, numC_cost, litC_cost, List.length_cons, List.length_nil]
  omega

theorem flagGR_cost_le {Z cw : ℕ} (nD w k : ℕ) (wR : ℕ → Cnt ℕ) (hZ : nD + w + k + 8 < 2 ^ Z)
    (hw : ∀ r, r < nD + w + k + 5 → (wR r).cost ≤ cw) :
    (flagGR nD w k wR).cost ≤ 3 * (4 * cB Z + cw) + 5 := by
  have a₁ := c0R_cost_le nD w k hZ
  have a₂ := c1R_cost_le nD w k hZ
  have a₃ := Block.mWR_cost_le nD w k 2 (by omega) hZ
  have b₁ := hw (c0R nD w k).val (by simp [c0R, Block.pWR]; omega)
  have b₂ := hw (c1R nD w k).val (by simp [c1R, Block.pWR]; omega)
  have b₃ := hw (Block.fWR nD w k).val (by simp [Block.fWR, Block.mWR, Block.pWR]; omega)
  simp only [flagGR, cost_bind, numC_cost, litC_cost, List.length_cons, List.length_nil,
    Block.fWR] at b₃ ⊢
  omega

theorem swapGR_cost_le {Z cw : ℕ} (nD w k : ℕ) (wR : ℕ → Cnt ℕ) (hZ : nD + w + k + 8 < 2 ^ Z)
    (hw : ∀ r, r < nD + w + k + 5 → (wR r).cost ≤ cw) :
    (swapGR nD w k wR).cost ≤ 2 * (4 * cB Z + cw) + 3 := by
  have a₁ : (m0R nD w k).cost ≤ 4 * cB Z := Block.mWR_cost_le nD w k 0 (by omega) hZ
  have a₂ : (m1R nD w k).cost ≤ 4 * cB Z := Block.mWR_cost_le nD w k 1 (by omega) hZ
  have b₁ := hw (m0R nD w k).val (by simp [m0R, Block.mWR, Block.pWR]; omega)
  have b₂ := hw (m1R nD w k).val (by simp [m1R, Block.mWR, Block.pWR]; omega)
  simp only [swapGR, cost_bind, numC_cost, litC_cost, List.length_cons, List.length_nil]
  omega

/-- **The counted tested wires of the reflection** (`Amp.restW`): the numbers of the work wires,
the index bits, the two coins and the two mode bits. -/
def restWR (nD w k : ℕ) (wR : ℕ → Cnt ℕ) : Cnt (List ℕ) := do
  let ws ← forC w fun j => numC wR (Block.wWR nD j)
  let ps ← forC k fun i => numC wR (Block.pWR nD w i)
  let a ← numC wR (c0R nD w k)
  let b ← numC wR (c1R nD w k)
  let c ← numC wR (m0R nD w k)
  let d ← numC wR (m1R nD w k)
  let tl ← litC [a, b, c, d]
  let x ← appendC ws ps
  appendC x tl

/-- **The tested wires relabelled by `f`.** -/
theorem restWR_val (f : Block.PB D w k → ℕ) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : Block.PB D w k, (wR (Rk.rk v)).val = f v) :
    (restWR (Rk.card D) w k wR).val = (Graded.Amp.restW : List (Block.PB D w k)).map f := by
  have hp : ∀ i : Fin k, (Block.pWR (Rk.card D) w i).val =
      (Rk.rk (Graded.Block.pW (Sum.inl i) : Block.PB D w k) : ℕ) := fun i => by
    simp [Block.pWR]
  simp only [restWR, val_bind, appendC_val, litC_val, forC_val, numC_val hw c0R_val,
    numC_val hw c1R_val, numC_val hw m0R_val, numC_val hw m1R_val, Graded.Amp.restW,
    List.map_append, List.map_map, List.map_cons, List.map_nil]
  congr 2
  · exact List.map_congr_left fun j _ => numC_val hw (Block.wWR_val j)
  · exact List.map_congr_left fun i _ => numC_val hw (hp i)

lemma length_restWR (nD w k : ℕ) (wR : ℕ → Cnt ℕ) :
    (restWR nD w k wR).val.length = w + k + 4 := by
  simp only [restWR, val_bind, appendC_val, litC_val, List.length_append, length_forC_val,
    List.length_cons, List.length_nil]

theorem restWR_cost_le {Z cw : ℕ} (nD w k : ℕ) (wR : ℕ → Cnt ℕ) (hZ : nD + w + k + 8 < 2 ^ Z)
    (hw : ∀ r, r < nD + w + k + 5 → (wR r).cost ≤ cw) :
    (restWR nD w k wR).cost ≤ (w + k + 4) * (6 * cB Z + cw + 3) := by
  have hW := forC_cost_le (Z := Z) (B := cB Z + cw) w (fun j => numC wR (Block.wWR nD j))
    (by omega) fun j hj => by
      have h1 : cN nD j ≤ cB Z := cN_le_cB (by omega) (by omega)
      have h2 := hw (nD + j) (by omega)
      simp only [numC_cost, Block.wWR, addN_cost, addN_val]
      omega
  have hP := forC_cost_le (Z := Z) (B := 2 * cB Z + cw) k
    (fun i => numC wR (Block.pWR nD w i)) (by omega) fun i hi => by
      have h1 := Block.pWR_cost_le (Z := Z) nD w i (by omega)
      have h2 := hw (Block.pWR nD w i).val (by simp [Block.pWR]; omega)
      rw [numC_cost]
      omega
  have a₁ := c0R_cost_le nD w k hZ
  have a₂ := c1R_cost_le nD w k hZ
  have a₃ : (m0R nD w k).cost ≤ 4 * cB Z := Block.mWR_cost_le nD w k 0 (by omega) hZ
  have a₄ : (m1R nD w k).cost ≤ 4 * cB Z := Block.mWR_cost_le nD w k 1 (by omega) hZ
  have b₁ := hw (c0R nD w k).val (by simp [c0R, Block.pWR]; omega)
  have b₂ := hw (c1R nD w k).val (by simp [c1R, Block.pWR]; omega)
  have b₃ := hw (m0R nD w k).val (by simp [m0R, Block.mWR, Block.pWR]; omega)
  have b₄ := hw (m1R nD w k).val (by simp [m1R, Block.mWR, Block.pWR]; omega)
  simp only [restWR, cost_bind, numC_cost, litC_cost, appendC_cost, appendC_val,
    List.length_append, length_forC_val, List.length_cons, List.length_nil]
  nlinarith

end Pers

/-! ### The layout maps -/

section Layout

variable {D : Type} [Rk D] {w k t : ℕ}

/-- **The counted layout of the selection circuit** (`Amp.fSel`) on ranks: the persistent wires
of the selection through `hSel`, then its `t` temporaries after the persistent wires. -/
def fSelR (nD w k r : ℕ) : Cnt ℕ := do
  let k₁ ← addN k 1
  let a ← addN nD w
  let b ← addN k₁ a
  let nS ← addN 2 b
  let c ← ltC r nS
  if c then Block.hSelR nD w k r
  else do
    let j ← subC r nS
    let n ← Block.cardPBR nD w k
    addN n j

/-- **The counted layout of the two-coin preparation** (`Amp.fPrep`) on ranks: the index and
coins as persistent wires, the temporaries of the preparation after the selection
temporaries. -/
def fPrepR (nD w k t r : ℕ) : Cnt ℕ := do
  let k₂ ← addN k 2
  let c ← ltC r k₂
  if c then Block.pWR nD w r
  else do
    let j ← subC r k₂
    let n ← Block.cardPBR nD w k
    let s ← addN t j
    addN n s

/-- **The counted layout of the reflection gadget** (`Amp.fRefl`) on ranks: the persistent wires
in place, the ladder ancillas last. -/
def fReflR (nD w k t r : ℕ) : Cnt ℕ := do
  let n ← Block.cardPBR nD w k
  let c ← ltC r n
  if c then pure r
  else do
    let j ← subC r n
    let k₄ ← addN k 4
    let s ← addN k₄ j
    let s' ← addN t s
    addN n s'

theorem fSelR_val (a : (Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))) ⊕ Fin t) :
    (fSelR (Rk.card D) w k (Rk.rk a)).val =
      (Rk.rk (Graded.Amp.fSel a : Graded.Amp.GW D w k t) : ℕ) := by
  rcases a with p | j
  · have hp : (Rk.rk p : ℕ) < 2 + ((k + 1) + (Rk.card D + w)) := by
      have := (Rk.rk p).isLt
      simpa only [Rk.card_sum, Rk.card_fin] using this
    simp only [fSelR, val_bind, addN_val, ltC_val, Rk.rk_inl, hp, decide_true, if_true]
    rw [Block.hSelR_val p]
    rfl
  · have hc : Rk.card (Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))) =
        2 + ((k + 1) + (Rk.card D + w)) := rfl
    simp only [fSelR, val_bind, addN_val, ltC_val, Rk.rk_inr, hc]
    rw [if_neg (by simp only [decide_eq_true_eq]; omega)]
    simp only [val_bind, subC_val, addN_val, Block.cardPBR_val, Nat.add_sub_cancel_left]
    rfl

theorem fPrepR_val (v : Coins.CW k) :
    (fPrepR (Rk.card D) w k t (Rk.rk v)).val =
      (Rk.rk (Graded.Amp.fPrep v : Graded.Amp.GW D w k t) : ℕ) := by
  rcases v with p | j
  · have hp : (Rk.rk p : ℕ) < k + 2 := by
      have := (Rk.rk p).isLt
      simpa only [Rk.card_sum, Rk.card_fin] using this
    simp only [fPrepR, val_bind, addN_val, ltC_val, Rk.rk_inl, hp, decide_true, if_true]
    rw [Block.pWR_val p]
    rfl
  · have hc : Rk.card (Coins.Pers k) = k + 2 := rfl
    simp only [fPrepR, val_bind, addN_val, ltC_val, Rk.rk_inr, hc]
    rw [if_neg (by simp only [decide_eq_true_eq]; omega)]
    simp only [val_bind, subC_val, addN_val, Block.cardPBR_val, Nat.add_sub_cancel_left]
    rfl

theorem fReflR_val
    (v : Block.PB D w k ⊕ Fin (Graded.Amp.restW (D := D) (w := w) (k := k)).length) :
    (fReflR (Rk.card D) w k t (Rk.rk v)).val =
      (Rk.rk (Graded.Amp.fRefl v : Graded.Amp.GW D w k t) : ℕ) := by
  rcases v with p | j
  · have hp : (Rk.rk p : ℕ) < Rk.card (Block.PB D w k) := (Rk.rk p).isLt
    simp only [fReflR, val_bind, Block.cardPBR_val, ltC_val, Rk.rk_inl, hp, decide_true,
      if_true, val_pure]
    rfl
  · have hj : ¬ (Rk.card (Block.PB D w k) + (j : ℕ) < Rk.card (Block.PB D w k)) := by omega
    simp only [fReflR, val_bind, Block.cardPBR_val, ltC_val, Rk.rk_inr, Rk.rk_fin, hj,
      decide_false, Bool.false_eq_true, if_false, subC_val, addN_val,
      Nat.add_sub_cancel_left]
    simp only [Graded.Amp.fRefl, Sum.elim_inr, Rk.rk_inr, Rk.card_sum, Rk.card_fin, Rk.rk_fin]

/-- The costs of the layout maps, for ranks of their domains and operands below `2^Z`. -/
theorem fSelR_cost_le {Z : ℕ} (nD w k t r : ℕ) (hr : r < 2 + ((k + 1) + (nD + w)) + t)
    (hZ : nD + w + k + t + 8 < 2 ^ Z) : (fSelR nD w k r).cost ≤ 18 * cB Z := by
  have c₁ : cN k 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c₂ : cN nD w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c₃ : cN (k + 1) (nD + w) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c₄ : cN 2 (k + 1 + (nD + w)) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c₅ : cN r (2 + (k + 1 + (nD + w))) ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [fSelR, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val]
  split_ifs with h
  · have := Block.hSelR_cost_le (Z := Z) nD w k r (by simp at h; omega) (by omega)
    omega
  · have c₇ : (Block.cardPBR nD w k).cost ≤ 4 * cB Z :=
      Block.mWR_cost_le (Z := Z) nD w k 3 (by omega) (by omega)
    have c₈ : cN (Block.cardPBR nD w k).val (r - (2 + (k + 1 + (nD + w)))) ≤ cB Z := by
      refine cN_le_cB ?_ (by omega)
      simp only [Block.cardPBR, Block.mWR, Block.pWR, val_bind, addN_val]
      omega
    simp only [cost_bind, subC_cost, subC_val, addN_cost]
    omega

theorem fPrepR_cost_le {Z : ℕ} (nD w k t r : ℕ) (hr : r < (k + 2) + (k + 4))
    (hZ : nD + w + 2 * k + t + 16 < 2 ^ Z) : (fPrepR nD w k t r).cost ≤ 10 * cB Z := by
  have c₁ : cN k 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c₂ : cN r (k + 2) ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [fPrepR, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val]
  split_ifs with h
  · have := Block.pWR_cost_le (Z := Z) nD w r (by omega)
    omega
  · have c₄ : (Block.cardPBR nD w k).cost ≤ 4 * cB Z :=
      Block.mWR_cost_le (Z := Z) nD w k 3 (by omega) (by omega)
    have c₅ : cN t (r - (k + 2)) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have c₆ : cN (Block.cardPBR nD w k).val (t + (r - (k + 2))) ≤ cB Z := by
      refine cN_le_cB ?_ (by omega)
      simp only [Block.cardPBR, Block.mWR, Block.pWR, val_bind, addN_val]
      omega
    simp only [cost_bind, subC_cost, subC_val, addN_cost, addN_val]
    omega

theorem fReflR_cost_le {Z : ℕ} (nD w k t r : ℕ) (hr : r < nD + w + k + 5 + (w + k + 4))
    (hZ : nD + 2 * w + 3 * k + t + 16 < 2 ^ Z) : (fReflR nD w k t r).cost ≤ 10 * cB Z := by
  have c₀ : (Block.cardPBR nD w k).cost ≤ 4 * cB Z :=
    Block.mWR_cost_le (Z := Z) nD w k 3 (by omega) (by omega)
  have hn : (Block.cardPBR nD w k).val = nD + (w + (k + 2 + 3)) := by
    simp [Block.cardPBR, Block.mWR, Block.pWR]
  have c₁ : cN r (Block.cardPBR nD w k).val ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [fReflR, cost_bind, ltC_cost, ltC_val]
  split_ifs with h
  · simp only [cost_pure]
    omega
  · have c₃ : cN k 4 ≤ cB Z := cN_le_cB (by omega) (by omega)
    have c₄ : cN (k + 4) (r - (Block.cardPBR nD w k).val) ≤ cB Z :=
      cN_le_cB (by omega) (by omega)
    have c₅ : cN t (k + 4 + (r - (Block.cardPBR nD w k).val)) ≤ cB Z :=
      cN_le_cB (by omega) (by omega)
    have c₆ : cN (Block.cardPBR nD w k).val
        (t + (k + 4 + (r - (Block.cardPBR nD w k).val))) ≤ cB Z :=
      cN_le_cB (by omega) (by omega)
    simp only [cost_bind, subC_cost, subC_val, addN_cost, addN_val]
    omega

end Layout

end Amp

end Gen

end Graded
