import GradedSynthesis.Gen.BasicReg
import GradedSynthesis.Precision.Coins

/-!
# Counted generation of the two-coin preparation (Section 9.2, Theorem 2.2)

The two-coin preparation `Coins.prep k` (Eq. (268)) is a gate list on the concrete wire type
`Coins.CW k = (Fin k ⊕ Fin 2) ⊕ (Fin k ⊕ Fin 4)` (index bits and coins; enable stack, top enable,
zero-test qubit and Bell pair). Its generators work on the ranks (`Rk`) of these wires:

* counted ranks of the named wires: `ixR i = i`, `z0R k = k`, `z1R k = k + 1`,
  `skR k i = (k + 2) + i`, and `tmpR k j = (k + 2) + (k + j)` for the top enable `eT` (`eTR`,
  `j = 0`), the zero-test qubit `t0` (`t0R`, `j = 1`) and the Bell pair `b0, b1` (`b0R`, `b1R`,
  `j = 2, 3`); their value lemmas state `(…).val = Rk.rk (…)`;
* the gadget generators take a counted numbering `wR` of the wires on their ranks
  (`(wR (Rk.rk v)).val = f v` for all `v : CW k`) and the numbers of their wire arguments:
  `cswapR`, `cswapsR`, `leafR`, `zeroTestR`, `zflipR`, `enabR`, `treeR` (the subtree of height
  `h`, by the same recursion), `bellPrepR` and `prepR`. Each value lemma states that the
  generated list is the gate list relabelled by `f`.

The cost bounds assume `2k + 6 < 2^Z` (every rank and every operand is below `2^Z`) and a bound
`cw` on the cost of the numbering on the ranks; each named wire number then costs at most
`W = 3 cB Z + cw`, and the preparation costs `O(2^k (W + k))` (`prepR_cost_le`).
-/

namespace Graded

namespace Gen

open Exec

namespace Coins

open Graded.Coins (CW)

/-! ### Ranks of the wires -/

section Ranks

variable {k : ℕ}

/-- The rank of the index bit `ix i`: `i`. -/
def ixR (i : ℕ) : Cnt ℕ := pure i

/-- The rank of the first coin `z0`: `k`. -/
def z0R (k : ℕ) : Cnt ℕ := pure k

/-- The rank of the second coin `z1`: `k + 1`. -/
def z1R (k : ℕ) : Cnt ℕ := addN k 1

/-- The rank of the enable-stack qubit `sk i`: `(k + 2) + i`. -/
def skR (k i : ℕ) : Cnt ℕ := do
  let p ← addN k 2
  addN p i

/-- The rank of the temporary `j` of `Fin 4` (top enable, zero-test qubit, Bell pair):
`(k + 2) + (k + j)`. -/
def tmpR (k j : ℕ) : Cnt ℕ := do
  let p ← addN k 2
  let q ← addN k j
  addN p q

/-- The rank of the top enable `eT`. -/
abbrev eTR (k : ℕ) : Cnt ℕ := tmpR k 0
/-- The rank of the zero-test qubit `t0`. -/
abbrev t0R (k : ℕ) : Cnt ℕ := tmpR k 1
/-- The rank of the first qubit `b0` of the Bell pair. -/
abbrev b0R (k : ℕ) : Cnt ℕ := tmpR k 2
/-- The rank of the second qubit `b1` of the Bell pair. -/
abbrev b1R (k : ℕ) : Cnt ℕ := tmpR k 3

lemma ixR_val (i : Fin k) : (ixR i).val = (Rk.rk (Graded.Coins.ix i : CW k) : ℕ) := by
  simp [ixR]

lemma z0R_val : (z0R k).val = (Rk.rk (Graded.Coins.z0 : CW k) : ℕ) := by simp [z0R]

lemma z1R_val : (z1R k).val = (Rk.rk (Graded.Coins.z1 : CW k) : ℕ) := by simp [z1R]

lemma skR_val (i : Fin k) : (skR k i).val = (Rk.rk (Graded.Coins.sk i : CW k) : ℕ) := by
  simp [skR]

lemma eTR_val : (eTR k).val = (Rk.rk (Graded.Coins.eT : CW k) : ℕ) := by simp [tmpR]

lemma t0R_val : (t0R k).val = (Rk.rk (Graded.Coins.t0 : CW k) : ℕ) := by simp [tmpR]

lemma b0R_val : (b0R k).val = (Rk.rk (Graded.Coins.b0 : CW k) : ℕ) := by simp [tmpR]

lemma b1R_val : (b1R k).val = (Rk.rk (Graded.Coins.b1 : CW k) : ℕ) := by simp [tmpR]

@[simp] lemma ixR_cost (i : ℕ) : (ixR i).cost = 0 := rfl

@[simp] lemma z0R_cost (k : ℕ) : (z0R k).cost = 0 := rfl

/-- The rank of every named wire is below `2k + 6`, and computing it costs at most `3 cB Z`. -/
lemma tmpR_cost_le {Z : ℕ} (k j : ℕ) (hj : j ≤ 3) (hZ : 2 * k + 6 < 2 ^ Z) :
    (tmpR k j).cost ≤ 3 * cB Z := by
  have h1 : cN k 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 : cN k j ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : cN (k + 2) (k + j) ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [tmpR, cost_bind, addN_cost, addN_val]
  omega

lemma skR_cost_le {Z : ℕ} (k i : ℕ) (hi : i < k) (hZ : 2 * k + 6 < 2 ^ Z) :
    (skR k i).cost ≤ 3 * cB Z := by
  have h1 : cN k 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 : cN (k + 2) i ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [skR, cost_bind, addN_cost, addN_val]
  omega

lemma z1R_cost_le {Z : ℕ} (k : ℕ) (hZ : 2 * k + 6 < 2 ^ Z) : (z1R k).cost ≤ 3 * cB Z := by
  have h1 : cN k 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [z1R, addN_cost]
  omega

/-- The cost of a named wire number: the rank and the numbering. -/
lemma numC_cost_le {Z cw : ℕ} {wR : ℕ → Cnt ℕ} {rR : Cnt ℕ} (k : ℕ)
    (hw : ∀ r, r < 2 * k + 6 → (wR r).cost ≤ cw) (hr : rR.cost ≤ 3 * cB Z)
    (hlt : rR.val < 2 * k + 6) : (numC wR rR).cost ≤ 3 * cB Z + cw := by
  have := hw _ hlt
  rw [numC_cost]
  omega

end Ranks

/-! ### The gadgets -/

section Gadgets

variable {k : ℕ}

/-- **The counted controlled swap** (`Coins.cswap c a b`): one Toffoli and two CNOTs. -/
def cswapR (c a b : ℕ) : Cnt (List (Gate ℕ)) :=
  litC [Gate.cnot b a, Gate.toffoli c a b, Gate.cnot b a]

theorem cswapR_val (f : CW k → ℕ) (c a b : CW k) :
    (cswapR (f c) (f a) (f b)).val = (Graded.Coins.cswap c a b).map (Gate.map f) := by
  simp [cswapR, Graded.Coins.cswap, Gate.map]

@[simp] lemma cswapR_cost (c a b : ℕ) : (cswapR c a b).cost = 3 := by simp [cswapR]

@[simp] lemma length_cswapR (c a b : ℕ) : (cswapR c a b).val.length = 3 := by simp [cswapR]

/-- **The counted swaps of the coins with the Bell pair** (`Coins.cswaps w`), controlled by the
wire number `w`. -/
def cswapsR (k : ℕ) (wR : ℕ → Cnt ℕ) (w : ℕ) : Cnt (List (Gate ℕ)) := do
  let n₀ ← numC wR (z0R k)
  let m₀ ← numC wR (b0R k)
  let n₁ ← numC wR (z1R k)
  let m₁ ← numC wR (b1R k)
  let s₀ ← cswapR w n₀ m₀
  let s₁ ← cswapR w n₁ m₁
  appendC s₀ s₁

theorem cswapsR_val (f : CW k → ℕ) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : CW k, (wR (Rk.rk v)).val = f v) (w : CW k) :
    (cswapsR k wR (f w)).val = (Graded.Coins.cswaps w).map (Gate.map f) := by
  simp only [cswapsR, val_bind, appendC_val, numC_val hw z0R_val, numC_val hw z1R_val,
    numC_val hw b0R_val, numC_val hw b1R_val, cswapR_val, Graded.Coins.cswaps, List.map_append]

@[simp] lemma length_cswapsR (k : ℕ) (wR : ℕ → Cnt ℕ) (w : ℕ) :
    (cswapsR k wR w).val.length = 6 := by
  simp [cswapsR]

/-- The four named wires of the swaps cost at most `W = 3 cB Z + cw` each. -/
theorem cswapsR_cost_le {Z cw : ℕ} (k : ℕ) (wR : ℕ → Cnt ℕ) (w : ℕ) (hZ : 2 * k + 6 < 2 ^ Z)
    (hw : ∀ r, r < 2 * k + 6 → (wR r).cost ≤ cw) :
    (cswapsR k wR w).cost ≤ 4 * (3 * cB Z + cw) + 10 := by
  have a₀ := numC_cost_le (rR := z0R k) (Z := Z) k hw (by simp [z0R]) (by simp [z0R]; omega)
  have a₁ := numC_cost_le (rR := z1R k) k hw (z1R_cost_le k hZ) (by simp [z1R]; omega)
  have a₂ := numC_cost_le (rR := b0R k) k hw (tmpR_cost_le k 2 (by omega) hZ)
    (by simp [b0R, tmpR]; omega)
  have a₃ := numC_cost_le (rR := b1R k) k hw (tmpR_cost_le k 3 (by omega) hZ)
    (by simp [b1R, tmpR]; omega)
  simp only [cswapsR, cost_bind, cswapR_cost, appendC_cost, length_cswapR]
  omega

/-- **The counted leaf** (`Coins.leaf w`): the swaps, `H ⊗ H` on the Bell pair, the swaps. -/
def leafR (k : ℕ) (wR : ℕ → Cnt ℕ) (w : ℕ) : Cnt (List (Gate ℕ)) := do
  let s ← cswapsR k wR w
  let m₀ ← numC wR (b0R k)
  let m₁ ← numC wR (b1R k)
  let hl ← hLayerR [m₀, m₁]
  let a ← appendC s hl
  appendC a s

theorem leafR_val (f : CW k → ℕ) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : CW k, (wR (Rk.rk v)).val = f v) (w : CW k) :
    (leafR k wR (f w)).val = (Graded.Coins.leaf w).map (Gate.map f) := by
  have hl := hLayerR_val f [Graded.Coins.b0, Graded.Coins.b1]
  simp only [List.map_cons, List.map_nil] at hl
  simp only [leafR, val_bind, appendC_val, cswapsR_val f wR hw, numC_val hw b0R_val,
    numC_val hw b1R_val, hl, Graded.Coins.leaf, List.map_append]

@[simp] lemma length_leafR (k : ℕ) (wR : ℕ → Cnt ℕ) (w : ℕ) :
    (leafR k wR w).val.length = 14 := by
  simp [leafR, length_hLayerR]

theorem leafR_cost_le {Z cw : ℕ} (k : ℕ) (wR : ℕ → Cnt ℕ) (w : ℕ) (hZ : 2 * k + 6 < 2 ^ Z)
    (hw : ∀ r, r < 2 * k + 6 → (wR r).cost ≤ cw) :
    (leafR k wR w).cost ≤ 6 * (3 * cB Z + cw) + 28 := by
  have hs := cswapsR_cost_le k wR w hZ hw
  have a₂ := numC_cost_le (rR := b0R k) k hw (tmpR_cost_le k 2 (by omega) hZ)
    (by simp [b0R, tmpR]; omega)
  have a₃ := numC_cost_le (rR := b1R k) k hw (tmpR_cost_le k 3 (by omega) hZ)
    (by simp [b1R, tmpR]; omega)
  simp only [leafR, cost_bind, appendC_cost, hLayerR_cost, appendC_val, List.length_append,
    length_cswapsR, length_hLayerR, List.length_cons, List.length_nil]
  omega

/-- **The counted zero test** (`Coins.zeroTest`): flip `t0` if both coins are zero. -/
def zeroTestR (k : ℕ) (wR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let n₀ ← numC wR (z0R k)
  let n₁ ← numC wR (z1R k)
  let t ← numC wR (t0R k)
  litC [Gate.x n₀, Gate.x n₁, Gate.toffoli n₀ n₁ t, Gate.x n₀, Gate.x n₁]

theorem zeroTestR_val (f : CW k → ℕ) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : CW k, (wR (Rk.rk v)).val = f v) :
    (zeroTestR k wR).val = (Graded.Coins.zeroTest : List (Gate (CW k))).map (Gate.map f) := by
  simp only [zeroTestR, val_bind, litC_val, numC_val hw z0R_val, numC_val hw z1R_val,
    numC_val hw t0R_val, Graded.Coins.zeroTest]
  simp [Gate.map]

@[simp] lemma length_zeroTestR (k : ℕ) (wR : ℕ → Cnt ℕ) : (zeroTestR k wR).val.length = 5 := by
  simp [zeroTestR]

theorem zeroTestR_cost_le {Z cw : ℕ} (k : ℕ) (wR : ℕ → Cnt ℕ) (hZ : 2 * k + 6 < 2 ^ Z)
    (hw : ∀ r, r < 2 * k + 6 → (wR r).cost ≤ cw) :
    (zeroTestR k wR).cost ≤ 3 * (3 * cB Z + cw) + 5 := by
  have a₀ := numC_cost_le (rR := z0R k) (Z := Z) k hw (by simp [z0R]) (by simp [z0R]; omega)
  have a₁ := numC_cost_le (rR := z1R k) k hw (z1R_cost_le k hZ) (by simp [z1R]; omega)
  have a₂ := numC_cost_le (rR := t0R k) k hw (tmpR_cost_le k 1 (by omega) hZ)
    (by simp [t0R, tmpR]; omega)
  simp only [zeroTestR, cost_bind, litC_cost, List.length_cons, List.length_nil]
  omega

/-- **The counted conditional flip** (`Coins.zflip w i`): flip index bit `i` if the enable `w`
is set and both coins are zero. -/
def zflipR (k : ℕ) (wR : ℕ → Cnt ℕ) (w i : ℕ) : Cnt (List (Gate ℕ)) := do
  let zt ← zeroTestR k wR
  let t ← numC wR (t0R k)
  let b ← numC wR (ixR i)
  let g ← litC [Gate.toffoli w t b]
  let a ← appendC zt g
  appendC a zt

theorem zflipR_val (f : CW k → ℕ) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : CW k, (wR (Rk.rk v)).val = f v) (w : CW k) (i : Fin k) :
    (zflipR k wR (f w) i).val = (Graded.Coins.zflip w i).map (Gate.map f) := by
  simp only [zflipR, val_bind, litC_val, appendC_val, zeroTestR_val f wR hw,
    numC_val hw t0R_val, numC_val hw (ixR_val i), Graded.Coins.zflip, List.map_append]
  simp [Gate.map]

@[simp] lemma length_zflipR (k : ℕ) (wR : ℕ → Cnt ℕ) (w i : ℕ) :
    (zflipR k wR w i).val.length = 11 := by
  simp [zflipR]

theorem zflipR_cost_le {Z cw : ℕ} (k : ℕ) (wR : ℕ → Cnt ℕ) (w i : ℕ) (hi : i < k)
    (hZ : 2 * k + 6 < 2 ^ Z) (hw : ∀ r, r < 2 * k + 6 → (wR r).cost ≤ cw) :
    (zflipR k wR w i).cost ≤ 5 * (3 * cB Z + cw) + 19 := by
  have hz := zeroTestR_cost_le k wR hZ hw
  have a₁ := numC_cost_le (rR := t0R k) k hw (tmpR_cost_le k 1 (by omega) hZ)
    (by simp [t0R, tmpR]; omega)
  have a₂ := numC_cost_le (rR := ixR i) (Z := Z) k hw (by simp [ixR]) (by simp [ixR]; omega)
  simp only [zflipR, cost_bind, litC_cost, appendC_cost, appendC_val, List.length_append,
    length_zeroTestR, litC_val, List.length_cons, List.length_nil]
  omega

/-- **The counted enable Toffoli** (`Coins.enab w i`): `w ∧ b_i` into `sk i`. -/
def enabR (k : ℕ) (wR : ℕ → Cnt ℕ) (w i : ℕ) : Cnt (Gate ℕ) := do
  let b ← numC wR (ixR i)
  let s ← numC wR (skR k i)
  pure (Gate.toffoli w b s)

theorem enabR_val (f : CW k → ℕ) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : CW k, (wR (Rk.rk v)).val = f v) (w : CW k) (i : Fin k) :
    (enabR k wR (f w) i).val = (Graded.Coins.enab w i).map f := by
  simp only [enabR, val_bind, val_pure, numC_val hw (ixR_val i), numC_val hw (skR_val i),
    Graded.Coins.enab, Gate.map]

theorem enabR_cost_le {Z cw : ℕ} (k : ℕ) (wR : ℕ → Cnt ℕ) (w i : ℕ) (hi : i < k)
    (hZ : 2 * k + 6 < 2 ^ Z) (hw : ∀ r, r < 2 * k + 6 → (wR r).cost ≤ cw) :
    (enabR k wR w i).cost ≤ 2 * (3 * cB Z + cw) := by
  have a₁ := numC_cost_le (rR := ixR i) (Z := Z) k hw (by simp [ixR]) (by simp [ixR]; omega)
  have a₂ := numC_cost_le (rR := skR k i) k hw (skR_cost_le k i hi hZ) (by simp [skR]; omega)
  simp only [enabR, cost_bind, cost_pure]
  omega

/-- **The counted subtree of height `h`** (`Coins.tree h _ w`) with enable wire number `w`: the
left subtree, the conditional flip of index bit `h`, the enable Toffoli, the right subtree with
enable `sk h`, the enable Toffoli and the conditional flip. -/
def treeR (k : ℕ) (wR : ℕ → Cnt ℕ) : ℕ → ℕ → Cnt (List (Gate ℕ))
  | 0, w => leafR k wR w
  | h + 1, w => do
    let t₁ ← treeR k wR h w
    let z ← zflipR k wR w h
    let e ← enabR k wR w h
    let s ← numC wR (skR k h)
    let t₂ ← treeR k wR h s
    let a₁ ← appendC [e] z
    let a₂ ← appendC t₂ a₁
    let a₃ ← appendC [e] a₂
    let a₄ ← appendC z a₃
    appendC t₁ a₄

/-- **The subtree relabelled by `f`.** -/
theorem treeR_val (f : CW k → ℕ) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : CW k, (wR (Rk.rk v)).val = f v) :
    ∀ (h : ℕ) (hh : h ≤ k) (w : CW k),
      (treeR k wR h (f w)).val = (Graded.Coins.tree h hh w).map (Gate.map f)
  | 0, _, w => leafR_val f wR hw w
  | h + 1, hh, w => by
    have hk : h < k := Nat.lt_of_succ_le hh
    have hz := zflipR_val f wR hw w ⟨h, hk⟩
    have he := enabR_val f wR hw w ⟨h, hk⟩
    have hs := numC_val hw (skR_val (k := k) ⟨h, hk⟩)
    simp only at hz he hs
    simp only [treeR, val_bind, appendC_val, hz, he, hs,
      treeR_val f wR hw h (Nat.le_of_succ_le hh) w,
      treeR_val f wR hw h (Nat.le_of_succ_le hh) (Graded.Coins.sk ⟨h, hk⟩),
      Graded.Coins.tree, List.map_append, List.map_cons, List.append_assoc,
      List.cons_append, List.nil_append]

lemma length_treeR (k : ℕ) (wR : ℕ → Cnt ℕ) :
    ∀ (h w : ℕ), (treeR k wR h w).val.length + 24 = 38 * 2 ^ h
  | 0, w => by simp [treeR]
  | h + 1, w => by
    have h₁ := length_treeR k wR h w
    have h₂ := length_treeR k wR h (numC wR (skR k h)).val
    simp only [treeR, val_bind, appendC_val, List.length_append, List.length_cons,
      List.length_nil, length_zflipR, pow_succ] at h₁ h₂ ⊢
    omega

/-- **The cost of the counted subtree** of height `h ≤ k`, with `W = 3 cB Z + cw`: the bound
plus `8W + 39` is at most `2^h (14W + 67) + 76 h 2^h`. -/
theorem treeR_cost_add_le {Z cw : ℕ} (k : ℕ) (wR : ℕ → Cnt ℕ) (hZ : 2 * k + 6 < 2 ^ Z)
    (hw : ∀ r, r < 2 * k + 6 → (wR r).cost ≤ cw) :
    ∀ (h w : ℕ), h ≤ k → (treeR k wR h w).cost + (8 * (3 * cB Z + cw) + 39) ≤
      2 ^ h * (14 * (3 * cB Z + cw) + 67) + 76 * h * 2 ^ h
  | 0, w, _ => by
    have := leafR_cost_le k wR w hZ hw
    simp only [treeR, pow_zero, one_mul, mul_zero, zero_mul, add_zero]
    omega
  | h + 1, w, hh => by
    have hk : h < k := Nat.lt_of_succ_le hh
    have ih₁ := treeR_cost_add_le k wR hZ hw h w (by omega)
    have ih₂ := treeR_cost_add_le k wR hZ hw h (numC wR (skR k h)).val (by omega)
    have hz := zflipR_cost_le k wR w h hk hZ hw
    have he := enabR_cost_le k wR w h hk hZ hw
    have hs := numC_cost_le (rR := skR k h) k hw (skR_cost_le k h hk hZ)
      (by simp [skR]; omega)
    have hl₁ := length_treeR k wR h w
    have hl₂ := length_treeR k wR h (numC wR (skR k h)).val
    simp only [treeR, cost_bind, appendC_cost, appendC_val, List.length_cons, List.length_nil,
      length_zflipR]
    have e1 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    rw [e1]
    generalize 3 * cB Z + cw = W at *
    generalize 2 ^ h = P at *
    nlinarith

/-- **The cost of the counted subtree** (see `treeR_cost_add_le`). -/
theorem treeR_cost_le {Z cw : ℕ} (k : ℕ) (wR : ℕ → Cnt ℕ) (hZ : 2 * k + 6 < 2 ^ Z)
    (hw : ∀ r, r < 2 * k + 6 → (wR r).cost ≤ cw) (h w : ℕ) (hh : h ≤ k) :
    (treeR k wR h w).cost ≤ 2 ^ h * (14 * (3 * cB Z + cw) + 67) + 76 * h * 2 ^ h := by
  have := treeR_cost_add_le k wR hZ hw h w hh
  omega

/-- **The counted Bell-pair preparation** (`Coins.bellPrep`). -/
def bellPrepR (k : ℕ) (wR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let m₀ ← numC wR (b0R k)
  let m₁ ← numC wR (b1R k)
  litC [Gate.h m₀, Gate.cnot m₀ m₁]

theorem bellPrepR_val (f : CW k → ℕ) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : CW k, (wR (Rk.rk v)).val = f v) :
    (bellPrepR k wR).val = (Graded.Coins.bellPrep : List (Gate (CW k))).map (Gate.map f) := by
  simp only [bellPrepR, val_bind, litC_val, numC_val hw b0R_val, numC_val hw b1R_val,
    Graded.Coins.bellPrep]
  simp [Gate.map]

@[simp] lemma length_bellPrepR (k : ℕ) (wR : ℕ → Cnt ℕ) : (bellPrepR k wR).val.length = 2 := by
  simp [bellPrepR]

theorem bellPrepR_cost_le {Z cw : ℕ} (k : ℕ) (wR : ℕ → Cnt ℕ) (hZ : 2 * k + 6 < 2 ^ Z)
    (hw : ∀ r, r < 2 * k + 6 → (wR r).cost ≤ cw) :
    (bellPrepR k wR).cost ≤ 2 * (3 * cB Z + cw) + 2 := by
  have a₂ := numC_cost_le (rR := b0R k) k hw (tmpR_cost_le k 2 (by omega) hZ)
    (by simp [b0R, tmpR]; omega)
  have a₃ := numC_cost_le (rR := b1R k) k hw (tmpR_cost_le k 3 (by omega) hZ)
    (by simp [b1R, tmpR]; omega)
  simp only [bellPrepR, cost_bind, litC_cost, List.length_cons, List.length_nil]
  omega

/-- **The counted two-coin preparation** (`Coins.prep k`): set the top enable, prepare the Bell
pair, the tree of height `k`, unprepare the Bell pair, reset the top enable. -/
def prepR (k : ℕ) (wR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let e ← numC wR (eTR k)
  let x₁ ← litC [Gate.x e]
  let bp ← bellPrepR k wR
  let t ← treeR k wR k e
  let bpr ← reverseC bp
  let a₁ ← appendC bpr x₁
  let a₂ ← appendC t a₁
  let a₃ ← appendC bp a₂
  appendC x₁ a₃

/-- **The two-coin preparation relabelled by `f`.** -/
theorem prepR_val (f : CW k → ℕ) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : CW k, (wR (Rk.rk v)).val = f v) :
    (prepR k wR).val = (Graded.Coins.prep k).map (Gate.map f) := by
  have he := numC_val hw (eTR_val (k := k))
  simp only [prepR, val_bind, litC_val, appendC_val, reverseC_val, he, bellPrepR_val f wR hw,
    treeR_val f wR hw k le_rfl, Graded.Coins.prep, List.map_append, List.map_reverse,
    List.append_assoc]
  simp [Gate.map]

/-- **The cost of the counted two-coin preparation**, with `W = 3 cB Z + cw`. -/
theorem prepR_cost_le {Z cw : ℕ} (k : ℕ) (wR : ℕ → Cnt ℕ) (hZ : 2 * k + 6 < 2 ^ Z)
    (hw : ∀ r, r < 2 * k + 6 → (wR r).cost ≤ cw) :
    (prepR k wR).cost ≤ 2 ^ k * (14 * (3 * cB Z + cw) + 67) + 76 * k * 2 ^ k +
      3 * (3 * cB Z + cw) + 80 * 2 ^ k := by
  have a₀ := numC_cost_le (rR := eTR k) k hw (tmpR_cost_le k 0 (by omega) hZ)
    (by simp [eTR, tmpR]; omega)
  have hb := bellPrepR_cost_le k wR hZ hw
  have ht := treeR_cost_le k wR hZ hw k (numC wR (eTR k)).val le_rfl
  have hl := length_treeR k wR k (numC wR (eTR k)).val
  have hP : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  simp only [prepR, cost_bind, litC_cost, litC_val, reverseC_cost, appendC_cost, appendC_val,
    reverseC_val, List.length_reverse, length_bellPrepR, List.length_cons, List.length_nil]
  omega

end Gadgets

end Coins

end Gen

end Graded
