import GradedSynthesis.Gen.WalField
import GradedSynthesis.Walsh.WordGates

/-!
# Counted generation of the coherent circuit of the word (A4) (Lemma 5.2, Appendix A)

The coherent circuit `Walsh.WG.fullW` of the basis word (A4) acts on the wires
`Ww u β t = Pw ⊕ Sw`: the persistent wires `Pw = Fin 2 ⊕ (Fin r ⊕ (Fin u ⊕ Fin β))` (two mode
bits, the seed of `r = (8t + 1) 2t (u + β)` bits, the data) and the scratch
`Sw = Fin 2 ⊕ ((Fin (2t + 1) × Fin (u + β)) ⊕ (Fin (2t) × Fin (2(u + β))))` (two enables, the
value registers and the convolution registers of Horner evaluation). The explicit rankings of these
types (`Rk`: sums left part first, products row-major) are inferred from their structure.

The generator of the circuit (Theorem 2.2) works on wire numbers (`Gen/Reg.lean`): the
numbering `f` of the wires is a counted function `wR` on their ranks
(`∀ v, (wR (Rk.rk v)).val = f v`), and every gate list is produced with the wires replaced by
their numbers.

* The wire maps as counted ranks: `muWR`, `seedWR`, `dataPR`, `dataWR`, `enWR`, `hWR`, `cWR`
  (`*_val`: the value is the rank of the wire), the bit `bit0R`, the seed length `rWR` and the
  numbers of wires `cardPR`, `cardSR`, `cardWR`.
* `Walsh.zigCR`: the alternating concatenation `Walsh.zigC`.
* The gate lists `evWR` (Horner evaluation of a layer), `sgWR` (a controlled sign layer),
  `stepWR` (one step), `bodyWR` (the steps between Walsh–Hadamard layers), `encWR` (the
  enables) and `fullWR` (**the coherent circuit of the word (A4)**), each with its relational
  value lemma: `fullWR_val` identifies the generated list with `fullW` relabelled by `f`, for the
  field mask `M = Field.irrMask (u + β)` of the counted search `Field.irrC`.
* Cost: with `16 (t + 1)² (u + β + 1) < 2^Z`, `2(u + β) ≤ Z`, `M < 2^Z` and a numbering of cost
  at most `cw` on the ranks, `fullWR_cost_le` bounds the cost by
  `(8t + 1)(2t + 1)(2(u + β) + 1)(Z + 1)(380 cB(Z + 1) + 20 cw + 110)`.
* `fullWSR`: the counted search `Field.irrC` for the field mask followed by `fullWR`
  (`fullWSR_val`, `fullWSR_cost_le`, with the cost of the search from `Field.irrC_cost_le`).
-/

namespace Graded

namespace Gen

open Exec

/-! ### Alternating concatenation -/

namespace Walsh

/-- **The counted alternating concatenation** (`Walsh.zigC`):
`g₀ ++ hs ++ g₁ ++ hs ++ ⋯ ++ hs ++ g_N`. -/
def zigCR (hs : List (Gate ℕ)) : List (List (Gate ℕ)) → Cnt (List (Gate ℕ))
  | [] => pure []
  | [g] => do
    tick 1
    pure g
  | g :: g' :: l => do
    let r ← zigCR hs (g' :: l)
    let s ← appendC hs r
    appendC g s

/-- The alternating concatenation relabelled by `f`. -/
theorem zigCR_val {ι : Type*} (f : ι → ℕ) (hs : List (Gate ι)) :
    ∀ gs : List (List (Gate ι)),
      (zigCR (hs.map (Gate.map f)) (gs.map fun g => g.map (Gate.map f))).val =
        (Graded.Walsh.zigC hs gs).map (Gate.map f)
  | [] => rfl
  | [_] => rfl
  | g :: g' :: l => by
    have ih := zigCR_val f hs (g' :: l)
    simp only [List.map_cons] at ih ⊢
    simp only [zigCR, val_bind, appendC_val, Graded.Walsh.zigC, List.map_append, ih]

lemma length_zigCR_le (hs : List (Gate ℕ)) (L : ℕ) :
    ∀ gs : List (List (Gate ℕ)), (∀ g ∈ gs, g.length ≤ L) →
      (zigCR hs gs).val.length ≤ gs.length * (L + hs.length)
  | [], _ => by simp [zigCR]
  | [g], h => by
    have := h g (by simp)
    simp only [zigCR, val_bind, val_pure, List.length_cons, List.length_nil]
    nlinarith
  | g :: g' :: l, h => by
    have ih := length_zigCR_le hs L (g' :: l) fun g'' hg'' => h g'' (List.mem_cons_of_mem _ hg'')
    have hg := h g List.mem_cons_self
    simp only [zigCR, val_bind, appendC_val, List.length_append, List.length_cons] at ih ⊢
    nlinarith

/-- The cost of the alternating concatenation: per piece of length at most `L`, at most
`L + |hs| + 2`. -/
theorem zigCR_cost_le (hs : List (Gate ℕ)) (L : ℕ) :
    ∀ gs : List (List (Gate ℕ)), (∀ g ∈ gs, g.length ≤ L) →
      (zigCR hs gs).cost ≤ gs.length * (L + hs.length + 2)
  | [], _ => by simp [zigCR]
  | [g], _ => by
    simp only [zigCR, cost_bind, cost_tick, cost_pure, List.length_cons, List.length_nil]
    omega
  | g :: g' :: l, h => by
    have ih := zigCR_cost_le hs L (g' :: l) fun g'' hg'' => h g'' (List.mem_cons_of_mem _ hg'')
    have hl := length_zigCR_le hs L (g' :: l) fun g'' hg'' => h g'' (List.mem_cons_of_mem _ hg'')
    have hg := h g List.mem_cons_self
    simp only [zigCR, cost_bind, appendC_cost, List.length_cons] at ih hl ⊢
    nlinarith

end Walsh

/-! ### The wires as counted ranks -/

namespace Walsh.WG

open Graded.Walsh.WG

variable (u β t : ℕ)

/-- **The counted seed length** `rW = (8t + 1)(2t(u + β))`. -/
def rWR : Cnt ℕ := do
  let n ← addN u β
  let a ← mulC 8 t
  let a₁ ← addN a 1
  let b ← mulC 2 t
  let c ← mulC b n
  mulC a₁ c

/-- The counted number of persistent wires `2 + (r + (u + β))`. -/
def cardPR : Cnt ℕ := do
  let r ← rWR u β t
  let n ← addN u β
  let s ← addN r n
  addN 2 s

/-- The counted number of scratch wires `2 + ((2t + 1)(u + β) + 2t (2(u + β)))`. -/
def cardSR : Cnt ℕ := do
  let n ← addN u β
  let m ← mulC 2 t
  let m₁ ← addN m 1
  let a ← mulC m₁ n
  let nn ← addN n n
  let b ← mulC m nn
  let s ← addN a b
  addN 2 s

/-- The counted number of wires. -/
def cardWR : Cnt ℕ := do
  let p ← cardPR u β t
  let s ← cardSR u β t
  addN p s

/-- The counted rank of mode wire `k`. -/
def muWR (k : ℕ) : Cnt ℕ := pure k

/-- The counted rank of seed bit `b` of coefficient `j` of layer `ℓ`:
`2 + (ℓ (2t (u + β)) + j (u + β) + b)`. -/
def seedWR (ℓ j b : ℕ) : Cnt ℕ := do
  let n ← addN u β
  let m ← mulC 2 t
  let mn ← mulC m n
  let x ← mulC ℓ mn
  let y ← mulC j n
  let s ← addN x y
  let s' ← addN s b
  addN 2 s'

/-- The counted rank of data bit `b` among the persistent wires: `2 + (r + b)`. -/
def dataPR (b : ℕ) : Cnt ℕ := do
  let r ← rWR u β t
  let s ← addN r b
  addN 2 s

/-- The counted rank of data bit `b` (the same as among the persistent wires). -/
def dataWR (b : ℕ) : Cnt ℕ := dataPR u β t b

/-- The counted rank of enable `k`: `|Pw| + k`. -/
def enWR (k : ℕ) : Cnt ℕ := do
  let p ← cardPR u β t
  addN p k

/-- The counted rank of bit `b` of value register `i`: `|Pw| + (2 + (b + (u + β) i))`. -/
def hWR (i b : ℕ) : Cnt ℕ := do
  let p ← cardPR u β t
  let n ← addN u β
  let x ← mulC n i
  let y ← addN b x
  let z ← addN 2 y
  addN p z

/-- The counted rank of bit `k` of convolution register `j`:
`|Pw| + (2 + ((2t + 1)(u + β) + (k + 2(u + β) j)))`. -/
def cWR (j k : ℕ) : Cnt ℕ := do
  let p ← cardPR u β t
  let n ← addN u β
  let m ← mulC 2 t
  let m₁ ← addN m 1
  let a ← mulC m₁ n
  let nn ← addN n n
  let x ← mulC nn j
  let y ← addN k x
  let z ← addN a y
  let w ← addN 2 z
  addN p w

/-- The counted output bit `bit0 = 0` of the value register. -/
def bit0R : Cnt ℕ := pure 0

/-! #### Value lemmas of the ranks -/

lemma rWR_val : (rWR u β t).val = rW u β t := by
  simp only [rWR, val_bind, addN_val, mulC_val, rW, Graded.Walsh.seedLen]

lemma card_Dw : Rk.card (Dw u β) = u + β := rfl

lemma card_Pw : Rk.card (Pw u β t) = 2 + (rW u β t + (u + β)) := rfl

lemma card_Sw : Rk.card (Sw u β t) =
    2 + ((2 * t + 1) * (u + β) + 2 * t * ((u + β) + (u + β))) := rfl

lemma card_Ww : Rk.card (Ww u β t) = Rk.card (Pw u β t) + Rk.card (Sw u β t) := rfl

lemma cardPR_val : (cardPR u β t).val = Rk.card (Pw u β t) := by
  simp only [cardPR, val_bind, addN_val, rWR_val, card_Pw]

lemma cardSR_val : (cardSR u β t).val = Rk.card (Sw u β t) := by
  simp only [cardSR, val_bind, addN_val, mulC_val, card_Sw]

lemma cardWR_val : (cardWR u β t).val = Rk.card (Ww u β t) := by
  simp only [cardWR, val_bind, addN_val, cardPR_val, cardSR_val, card_Ww]

lemma muWR_val (k : Fin 2) : (muWR k).val = (Rk.rk (muW u β t k) : ℕ) := by
  simp [muWR, muW]

lemma seedWR_val (ℓ : Fin (8 * t + 1)) (j : Fin (2 * t)) (b : Fin (u + β)) :
    (seedWR u β t ℓ j b).val = (Rk.rk (seedW u β t ℓ j b) : ℕ) := by
  simp only [seedWR, val_bind, addN_val, mulC_val, seedW, Rk.rk_inl, Rk.rk_inr, Rk.rk_fin,
    Rk.card_fin, Graded.Walsh.seedIdx_val]

/-- The rank of a bit of `Fin u ⊕ Fin β` is its index in `Fin (u + β)`. -/
lemma rk_finSumFinEquiv_symm {u β : ℕ} (b : Fin (u + β)) :
    ((Rk.rk (finSumFinEquiv.symm b : Fin u ⊕ Fin β) : Fin (Rk.card (Fin u ⊕ Fin β))) : ℕ) =
      b := by
  have key : ∀ x : Fin u ⊕ Fin β,
      ((Rk.rk x : Fin (Rk.card (Fin u ⊕ Fin β))) : ℕ) = (finSumFinEquiv x : ℕ) := by
    rintro (a | c)
    · simp
    · simp
  rw [key, Equiv.apply_symm_apply]

lemma dataPR_val (b : Fin (u + β)) : (dataPR u β t b).val = (Rk.rk (dataP u β t b) : ℕ) := by
  simp only [dataPR, val_bind, addN_val, rWR_val, dataP, Rk.rk_inr, Rk.card_fin,
    rk_finSumFinEquiv_symm]

lemma dataWR_val (b : Fin (u + β)) : (dataWR u β t b).val = (Rk.rk (dataW u β t b) : ℕ) := by
  rw [dataWR, dataPR_val]
  rfl

lemma enWR_val (k : Fin 2) : (enWR u β t k).val = (Rk.rk (enW u β t k) : ℕ) := by
  simp only [enWR, val_bind, addN_val, cardPR_val, enW, Rk.rk_inr, Rk.rk_inl, Rk.rk_fin]

lemma hWR_val (i : Fin (2 * t + 1)) (b : Fin (u + β)) :
    (hWR u β t i b).val = (Rk.rk (hW u β t i b) : ℕ) := by
  simp only [hWR, val_bind, addN_val, mulC_val, cardPR_val, hW, Rk.rk_inr, Rk.rk_inl,
    Rk.rk_pair, Rk.rk_fin, Rk.card_fin]

lemma cWR_val (j : Fin (2 * t)) (k : Fin ((u + β) + (u + β))) :
    (cWR u β t j k).val = (Rk.rk (cW u β t j k) : ℕ) := by
  simp only [cWR, val_bind, addN_val, mulC_val, cardPR_val, cW, Rk.rk_inr, Rk.rk_pair,
    Rk.rk_fin, Rk.card_fin, Rk.card_prod]

lemma bit0R_val (hq : u + β ≠ 0) : (bit0R).val = (bit0 u β hq : ℕ) := rfl

@[simp] lemma bit0R_cost : (bit0R).cost = 0 := rfl

@[simp] lemma muWR_cost (k : ℕ) : (muWR k).cost = 0 := rfl

/-! ### The gate lists -/

/-- **Counted Horner evaluation of layer `ℓ`** (`Walsh.WG.evW`) at the data, with the field mask
`M`: the families of the data, seed, value and convolution wires are the counted ranks numbered
by `wR`. -/
def evWR (M : ℕ) (wR : ℕ → Cnt ℕ) (ℓ : ℕ) : Cnt (List (Gate ℕ)) := do
  let n ← addN u β
  let m ← mulC 2 t
  Walsh.evLR n M (fun b => numC wR (dataWR u β t b)) m
    (fun j b => numC wR (seedWR u β t ℓ j b)) (fun i b => numC wR (hWR u β t i b))
    (fun j k => numC wR (cWR u β t j k))

/-- **The counted sign layer `ℓ` controlled by enable `k`** (`Walsh.WG.sgW`): Horner
evaluation, the `CZ` of the enable with the output bit, the reversed evaluation. -/
def sgWR (M : ℕ) (wR : ℕ → Cnt ℕ) (ℓ k : ℕ) : Cnt (List (Gate ℕ)) := do
  let e ← evWR u β t M wR ℓ
  let z ← bit0R
  let a ← numC wR (enWR u β t k)
  let b ← numC wR (hWR u β t 0 z)
  let c ← litC [Gate.cz a b]
  let er ← reverseC e
  let l ← appendC e c
  appendC l er

/-- **Counted step `i`** (`Walsh.WG.stepW`): the forward layer `i` and the adjoint layer
`8t − i`. -/
def stepWR (M : ℕ) (wR : ℕ → Cnt ℕ) (i : ℕ) : Cnt (List (Gate ℕ)) := do
  let a ← sgWR u β t M wR i 0
  let N ← mulC 8 t
  let i' ← subC N i
  let b ← sgWR u β t M wR i' 1
  appendC a b

/-- **The counted body** (`Walsh.WG.bodyW`): the steps `i = 0, …, 8t` with the Walsh–Hadamard
layer on the data between consecutive steps. -/
def bodyWR (M : ℕ) (wR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let n ← addN u β
  let hs ← hRegR n (fun b => numC wR (dataWR u β t b))
  let N ← mulC 8 t
  let N₁ ← addN N 1
  let ss ← forC N₁ (stepWR u β t M wR)
  Walsh.zigCR hs ss

/-- **The counted enables** (`Walsh.WG.encW`). -/
def encWR (wR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let m₀ ← numC wR (muWR 0)
  let m₁ ← numC wR (muWR 1)
  let e₀ ← numC wR (enWR u β t 0)
  let e₁ ← numC wR (enWR u β t 1)
  litC [Gate.cnot m₀ e₀, Gate.toffoli m₀ m₁ e₀, Gate.cnot m₁ e₁, Gate.toffoli m₀ m₁ e₁]

/-- **The counted coherent circuit of the word (A4)** (`Walsh.WG.fullW`): the enables, the
body, the enables reversed. -/
def fullWR (M : ℕ) (wR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let e ← encWR u β t wR
  let b ← bodyWR u β t M wR
  let er ← reverseC e
  let l ← appendC e b
  appendC l er

/-! #### Value lemmas of the gate lists -/

section Val

variable {u β t} (f : Ww u β t → ℕ) (wR : ℕ → Cnt ℕ)
  (hw : ∀ v : Ww u β t, (wR (Rk.rk v)).val = f v)
include hw

/-- **Horner evaluation of layer `ℓ` relabelled by `f`.** -/
theorem evWR_val (hq : u + β ≠ 0) {M : ℕ} (hM : M = Graded.Field.irrMask (u + β))
    (ℓ : Fin (8 * t + 1)) :
    (evWR u β t M wR ℓ).val = (evW u β t hq ℓ).map (Gate.map f) := by
  simp only [evWR, val_bind, addN_val, mulC_val]
  exact Walsh.evLR_val f hq hM (dataW u β t) (2 * t) (seedW u β t ℓ) (hW u β t) (cW u β t)
    _ _ _ _ (fun b => numC_val hw (dataWR_val u β t b))
    (fun j b => numC_val hw (seedWR_val u β t ℓ j b)) (fun i b => numC_val hw (hWR_val u β t i b))
    (fun j k => numC_val hw (cWR_val u β t j k))

/-- **The sign layer `ℓ` controlled by enable `k`, relabelled by `f`.** -/
theorem sgWR_val (hq : u + β ≠ 0) {M : ℕ} (hM : M = Graded.Field.irrMask (u + β))
    (ℓ : Fin (8 * t + 1)) (k : Fin 2) :
    (sgWR u β t M wR ℓ k).val = (sgW u β t hq ℓ k).map (Gate.map f) := by
  have h1 := numC_val hw (enWR_val u β t k)
  have h2 := numC_val hw (hWR_val u β t 0 (bit0 u β hq))
  have e0 : ((0 : Fin (2 * t + 1)) : ℕ) = 0 := rfl
  rw [e0, ← bit0R_val u β hq] at h2
  simp only [sgWR, val_bind, litC_val, reverseC_val, appendC_val, sgW, List.map_append,
    List.map_reverse, evWR_val f wR hw hq hM ℓ, h1, h2, List.map_cons, List.map_nil, Gate.map]

/-- **Step `i` relabelled by `f`.** -/
theorem stepWR_val (hq : u + β ≠ 0) {M : ℕ} (hM : M = Graded.Field.irrMask (u + β))
    (i : Fin (8 * t + 1)) :
    (stepWR u β t M wR i).val = (stepW u β t hq i).map (Gate.map f) := by
  have hrev : 8 * t - (i : ℕ) = (Fin.rev i : ℕ) := by
    rw [Fin.val_rev]
    omega
  have a := sgWR_val f wR hw hq hM i 0
  have b := sgWR_val f wR hw hq hM (Fin.rev i) 1
  simp only [Fin.val_zero, Fin.val_one] at a b
  simp only [stepWR, val_bind, mulC_val, subC_val, appendC_val, stepW, List.map_append]
  rw [hrev, a, b]

/-- **The body relabelled by `f`.** -/
theorem bodyWR_val (hq : u + β ≠ 0) {M : ℕ} (hM : M = Graded.Field.irrMask (u + β)) :
    (bodyWR u β t M wR).val = (bodyW u β t hq).map (Gate.map f) := by
  have hh := hRegR_val f (dataW u β t) (fun b => numC wR (dataWR u β t b))
    (fun b => numC_val hw (dataWR_val u β t b))
  have hs : ((List.finRange (8 * t + 1)).map fun i : Fin (8 * t + 1) =>
      (stepWR u β t M wR i).val) =
      ((List.finRange (8 * t + 1)).map (stepW u β t hq)).map fun g => g.map (Gate.map f) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => stepWR_val f wR hw hq hM i
  simp only [bodyWR, val_bind, addN_val, mulC_val, forC_val]
  rw [hh, hs, Walsh.zigCR_val, bodyW]

/-- **The enables relabelled by `f`.** -/
theorem encWR_val : (encWR u β t wR).val = (encW u β t).map (Gate.map f) := by
  have h0 := numC_val hw (muWR_val u β t 0)
  have h1 := numC_val hw (muWR_val u β t 1)
  have e0 := numC_val hw (enWR_val u β t 0)
  have e1 := numC_val hw (enWR_val u β t 1)
  simp only [Fin.val_zero, Fin.val_one] at h0 h1 e0 e1
  simp only [encWR, val_bind, litC_val, encW, List.map_cons, List.map_nil, Gate.map, h0, h1, e0,
    e1]

/-- **The coherent circuit of the word (A4) relabelled by `f`**, for the field mask
`M = Field.irrMask (u + β)` (computed by the counted search `Field.irrC`, `Field.irrC_val`). -/
theorem fullWR_val (hq : u + β ≠ 0) {M : ℕ} (hM : M = Graded.Field.irrMask (u + β)) :
    (fullWR u β t M wR).val = (fullW u β t hq).map (Gate.map f) := by
  simp only [fullWR, val_bind, reverseC_val, appendC_val, fullW, List.map_append,
    List.map_reverse, encWR_val f wR hw, bodyWR_val f wR hw hq hM]

end Val

/-! ### Costs of the ranks -/

section RankCost

/-! The size condition of the word circuit is `16 (t + 1)² (u + β + 1) < 2^Z`: every number met
by the counted ranks is at most `16 (t + 1)² (u + β + 1)` (the number of wires is
`4 + (16t² + 8t + 2)(u + β)`). -/

lemma szT (t n : ℕ) : 8 * t + 16 ≤ 16 * (t + 1) * (t + 1) * (n + 1) := by
  have h : 16 * (t + 1) * 1 * 1 ≤ 16 * (t + 1) * (t + 1) * (n + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  omega

lemma szN (t n : ℕ) : 16 * n + 16 ≤ 16 * (t + 1) * (t + 1) * (n + 1) := by
  have h : 16 * 1 * 1 * (n + 1) ≤ 16 * (t + 1) * (t + 1) * (n + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
  omega

/-- The number of wires, and eight more, within the size condition. -/
lemma szW (t n : ℕ) : 2 + ((8 * t + 1) * (2 * t * n) + n) +
    (2 + ((2 * t + 1) * n + 2 * t * (n + n))) + 2 * t * n + 8 ≤
      16 * (t + 1) * (t + 1) * (n + 1) := by
  linarith only [Nat.zero_le (t * n), Nat.zero_le (t * t), Nat.zero_le t, Nat.zero_le n]

lemma szH {t n i b : ℕ} (hi : i < 2 * t + 1) (hb : b < n) :
    2 + ((8 * t + 1) * (2 * t * n) + n) + (2 + (b + n * i)) ≤
      16 * (t + 1) * (t + 1) * (n + 1) := by
  have h1 : n * i ≤ n * (2 * t) := Nat.mul_le_mul_left _ (by omega)
  linarith only [h1, hb, Nat.zero_le (t * n), Nat.zero_le (t * t), Nat.zero_le t, Nat.zero_le n]

lemma szC {t n j k : ℕ} (hj : j < 2 * t) (hk : k < n + n) :
    2 + ((8 * t + 1) * (2 * t * n) + n) + (2 + ((2 * t + 1) * n + (k + (n + n) * j))) ≤
      16 * (t + 1) * (t + 1) * (n + 1) := by
  have h1 : (n + n) * j ≤ (n + n) * (2 * t) := Nat.mul_le_mul_left _ hj.le
  linarith only [h1, hk, Nat.zero_le (t * n), Nat.zero_le (t * t), Nat.zero_le t, Nat.zero_le n]

lemma szS {t n ℓ j b : ℕ} (hℓ : ℓ ≤ 8 * t) (hj : j < 2 * t) (hb : b < n) :
    2 + (ℓ * (2 * t * n) + j * n + b) + 2 * t * n ≤ 16 * (t + 1) * (t + 1) * (n + 1) := by
  have h1 : ℓ * (2 * t * n) ≤ 8 * t * (2 * t * n) := Nat.mul_le_mul_right _ hℓ
  have h2 : j * n ≤ 2 * t * n := Nat.mul_le_mul_right _ hj.le
  linarith only [h1, h2, hb, Nat.zero_le (t * n), Nat.zero_le (t * t), Nat.zero_le t,
    Nat.zero_le n]

/-- The quadratic gate count of a layer, `3n² + n`, within the size bound `(2n + 1)(Z + 1)`. -/
lemma sqP {n Z : ℕ} (h : n + n ≤ Z) : 3 * n * n + n ≤ 3 * ((n + n + 1) * (Z + 1)) := by
  have h1 : (n + n + 1) * (n + 1) ≤ (n + n + 1) * (Z + 1) := Nat.mul_le_mul_left _ (by omega)
  linarith only [h1, Nat.zero_le (n * n), Nat.zero_le n]

variable {u β t Z : ℕ}

lemma wlt (hZ : 16 * (t + 1) * (t + 1) * (u + β + 1) < 2 ^ Z) {v : ℕ}
    (hv : v ≤ 16 * (t + 1) * (t + 1) * (u + β + 1)) : v < 2 ^ Z :=
  lt_of_le_of_lt hv hZ

lemma rW_eq : rW u β t = (8 * t + 1) * (2 * t * (u + β)) := rfl

lemma rWR_cost_le (hZ : 16 * (t + 1) * (t + 1) * (u + β + 1) < 2 ^ Z) :
    (rWR u β t).cost ≤ 6 * cB Z := by
  have ht := szT t (u + β)
  have hn := szN t (u + β)
  have hW := szW t (u + β)
  simp only [rWR, cost_bind, addN_cost, mulC_cost, addN_val, mulC_val]
  have c1 : cN u β ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c2 : cN 8 t ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c3 : cN (8 * t) 1 ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c4 : cN 2 t ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c5 : cN (2 * t) (u + β) ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c6 : cN (8 * t + 1) (2 * t * (u + β)) ≤ cB Z :=
    cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  omega

lemma cardPR_cost_le (hZ : 16 * (t + 1) * (t + 1) * (u + β + 1) < 2 ^ Z) :
    (cardPR u β t).cost ≤ 9 * cB Z := by
  have hW := szW t (u + β)
  have h0 := rWR_cost_le hZ
  simp only [cardPR, cost_bind, addN_cost, addN_val, rWR_val, rW_eq]
  have c1 : cN u β ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c2 : cN ((8 * t + 1) * (2 * t * (u + β))) (u + β) ≤ cB Z :=
    cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c3 : cN 2 ((8 * t + 1) * (2 * t * (u + β)) + (u + β)) ≤ cB Z :=
    cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  omega

lemma cardSR_cost_le (hZ : 16 * (t + 1) * (t + 1) * (u + β + 1) < 2 ^ Z) :
    (cardSR u β t).cost ≤ 8 * cB Z := by
  have ht := szT t (u + β)
  have hn := szN t (u + β)
  have hW := szW t (u + β)
  simp only [cardSR, cost_bind, addN_cost, mulC_cost, addN_val, mulC_val]
  have c1 : cN u β ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c2 : cN 2 t ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c3 : cN (2 * t) 1 ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c4 : cN (2 * t + 1) (u + β) ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c5 : cN (u + β) (u + β) ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c6 : cN (2 * t) (u + β + (u + β)) ≤ cB Z :=
    cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c7 : cN ((2 * t + 1) * (u + β)) (2 * t * (u + β + (u + β))) ≤ cB Z :=
    cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c8 : cN 2 ((2 * t + 1) * (u + β) + 2 * t * (u + β + (u + β))) ≤ cB Z :=
    cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  omega

lemma cardWR_cost_le (hZ : 16 * (t + 1) * (t + 1) * (u + β + 1) < 2 ^ Z) :
    (cardWR u β t).cost ≤ 18 * cB Z := by
  have h1 := cardPR_cost_le hZ
  have h2 := cardSR_cost_le hZ
  have hW := szW t (u + β)
  simp only [cardWR, cost_bind, addN_cost, cardPR_val, cardSR_val, card_Pw, card_Sw, rW_eq]
  have c1 : cN (2 + ((8 * t + 1) * (2 * t * (u + β)) + (u + β)))
      (2 + ((2 * t + 1) * (u + β) + 2 * t * (u + β + (u + β)))) ≤ cB Z :=
    cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  omega

lemma seedWR_cost_le (hZ : 16 * (t + 1) * (t + 1) * (u + β + 1) < 2 ^ Z) {ℓ j b : ℕ}
    (hℓ : ℓ ≤ 8 * t) (hj : j < 2 * t) (hb : b < u + β) :
    (seedWR u β t ℓ j b).cost ≤ 8 * cB Z := by
  have ht := szT t (u + β)
  have hn := szN t (u + β)
  have hS := szS hℓ hj hb
  simp only [seedWR, cost_bind, addN_cost, mulC_cost, addN_val, mulC_val]
  have c1 : cN u β ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c2 : cN 2 t ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c3 : cN (2 * t) (u + β) ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c4 : cN ℓ (2 * t * (u + β)) ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c5 : cN j (u + β) ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c6 : cN (ℓ * (2 * t * (u + β))) (j * (u + β)) ≤ cB Z :=
    cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c7 : cN (ℓ * (2 * t * (u + β)) + j * (u + β)) b ≤ cB Z :=
    cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c8 : cN 2 (ℓ * (2 * t * (u + β)) + j * (u + β) + b) ≤ cB Z :=
    cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  omega

lemma dataPR_cost_le (hZ : 16 * (t + 1) * (t + 1) * (u + β + 1) < 2 ^ Z) {b : ℕ}
    (hb : b < u + β) : (dataPR u β t b).cost ≤ 8 * cB Z := by
  have hW := szW t (u + β)
  have h0 := rWR_cost_le hZ
  simp only [dataPR, cost_bind, addN_cost, addN_val, rWR_val, rW_eq]
  have c1 : cN ((8 * t + 1) * (2 * t * (u + β))) b ≤ cB Z :=
    cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c2 : cN 2 ((8 * t + 1) * (2 * t * (u + β)) + b) ≤ cB Z :=
    cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  omega

lemma dataWR_cost_le (hZ : 16 * (t + 1) * (t + 1) * (u + β + 1) < 2 ^ Z) {b : ℕ}
    (hb : b < u + β) : (dataWR u β t b).cost ≤ 8 * cB Z :=
  dataPR_cost_le hZ hb

lemma enWR_cost_le (hZ : 16 * (t + 1) * (t + 1) * (u + β + 1) < 2 ^ Z) {k : ℕ} (hk : k < 2) :
    (enWR u β t k).cost ≤ 10 * cB Z := by
  have hW := szW t (u + β)
  have h0 := cardPR_cost_le hZ
  simp only [enWR, cost_bind, addN_cost, cardPR_val, card_Pw, rW_eq]
  have c1 : cN (2 + ((8 * t + 1) * (2 * t * (u + β)) + (u + β))) k ≤ cB Z :=
    cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  omega

lemma hWR_cost_le (hZ : 16 * (t + 1) * (t + 1) * (u + β + 1) < 2 ^ Z) {i b : ℕ}
    (hi : i < 2 * t + 1) (hb : b < u + β) : (hWR u β t i b).cost ≤ 20 * cB Z := by
  have ht := szT t (u + β)
  have hS := szH hi hb
  have h0 := cardPR_cost_le hZ
  simp only [hWR, cost_bind, addN_cost, mulC_cost, addN_val, mulC_val, cardPR_val, card_Pw,
    rW_eq]
  have c1 : cN u β ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c2 : cN (u + β) i ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c3 : cN b ((u + β) * i) ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c4 : cN 2 (b + (u + β) * i) ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c5 : cN (2 + ((8 * t + 1) * (2 * t * (u + β)) + (u + β))) (2 + (b + (u + β) * i)) ≤
      cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  omega

lemma cWR_cost_le (hZ : 16 * (t + 1) * (t + 1) * (u + β + 1) < 2 ^ Z) {j k : ℕ}
    (hj : j < 2 * t) (hk : k < u + β + (u + β)) : (cWR u β t j k).cost ≤ 20 * cB Z := by
  have ht := szT t (u + β)
  have hn := szN t (u + β)
  have hS := szC hj hk
  have h0 := cardPR_cost_le hZ
  simp only [cWR, cost_bind, addN_cost, mulC_cost, addN_val, mulC_val, cardPR_val, card_Pw,
    rW_eq]
  have c1 : cN u β ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c2 : cN 2 t ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c3 : cN (2 * t) 1 ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c4 : cN (2 * t + 1) (u + β) ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c5 : cN (u + β) (u + β) ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c6 : cN (u + β + (u + β)) j ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c7 : cN k ((u + β + (u + β)) * j) ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c8 : cN ((2 * t + 1) * (u + β)) (k + (u + β + (u + β)) * j) ≤ cB Z :=
    cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c9 : cN 2 ((2 * t + 1) * (u + β) + (k + (u + β + (u + β)) * j)) ≤ cB Z :=
    cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c10 : cN (2 + ((8 * t + 1) * (2 * t * (u + β)) + (u + β)))
      (2 + ((2 * t + 1) * (u + β) + (k + (u + β + (u + β)) * j))) ≤ cB Z :=
    cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  omega

end RankCost

/-! ### Costs of the gate lists -/

section GateCost

variable {u β t Z cw : ℕ} {wR : ℕ → Cnt ℕ}

/-- A wire family: the counted rank and the numbering on the ranks below `N`. -/
lemma numC_cost_le' {N cr : ℕ} {rR : Cnt ℕ} (hw : ∀ r, r < N → (wR r).cost ≤ cw)
    (hr : rR.cost ≤ cr) (hv : rR.val < N) : (numC wR rR).cost ≤ cr + cw := by
  rw [numC_cost]
  have := hw _ hv
  omega

variable (hZ : 16 * (t + 1) * (t + 1) * (u + β + 1) < 2 ^ Z)
  (hw : ∀ r, r < Rk.card (Ww u β t) → (wR r).cost ≤ cw)
include hZ hw

lemma dataW_fam_cost {b : ℕ} (hb : b < u + β) :
    (numC wR (dataWR u β t b)).cost ≤ 20 * cB Z + cw :=
  numC_cost_le' hw ((dataPR_cost_le hZ hb).trans (by omega))
    ((dataWR_val u β t ⟨b, hb⟩).trans_lt (Rk.rk _).isLt)

lemma seedW_fam_cost {ℓ j b : ℕ} (hℓ : ℓ < 8 * t + 1) (hj : j < 2 * t) (hb : b < u + β) :
    (numC wR (seedWR u β t ℓ j b)).cost ≤ 20 * cB Z + cw :=
  numC_cost_le' hw ((seedWR_cost_le hZ (by omega) hj hb).trans (by omega))
    ((seedWR_val u β t ⟨ℓ, hℓ⟩ ⟨j, hj⟩ ⟨b, hb⟩).trans_lt (Rk.rk _).isLt)

lemma hW_fam_cost {i b : ℕ} (hi : i < 2 * t + 1) (hb : b < u + β) :
    (numC wR (hWR u β t i b)).cost ≤ 20 * cB Z + cw :=
  numC_cost_le' hw (hWR_cost_le hZ hi hb)
    ((hWR_val u β t ⟨i, hi⟩ ⟨b, hb⟩).trans_lt (Rk.rk _).isLt)

lemma cW_fam_cost {j k : ℕ} (hj : j < 2 * t) (hk : k < u + β + (u + β)) :
    (numC wR (cWR u β t j k)).cost ≤ 20 * cB Z + cw :=
  numC_cost_le' hw (cWR_cost_le hZ hj hk)
    ((cWR_val u β t ⟨j, hj⟩ ⟨k, hk⟩).trans_lt (Rk.rk _).isLt)

lemma enW_fam_cost {k : ℕ} (hk : k < 2) : (numC wR (enWR u β t k)).cost ≤ 20 * cB Z + cw :=
  numC_cost_le' hw ((enWR_cost_le hZ hk).trans (by omega))
    ((enWR_val u β t ⟨k, hk⟩).trans_lt (Rk.rk _).isLt)

omit hZ in
lemma muW_fam_cost {k : ℕ} (hk : k < 2) : (numC wR (muWR k)).cost ≤ cw :=
  (numC_cost_le' (cr := 0) hw (by simp [muWR])
    ((muWR_val u β t ⟨k, hk⟩).trans_lt (Rk.rk _).isLt)).trans (by omega)

omit hZ hw in
/-- Gate count of the counted Horner evaluation of a layer. -/
lemma length_evWR_le (M : ℕ) (wR : ℕ → Cnt ℕ) (ℓ : ℕ) :
    (evWR u β t M wR ℓ).val.length ≤ 2 * t * (3 * (u + β) * (u + β) + (u + β)) := by
  simp only [evWR, val_bind, addN_val, mulC_val]
  exact Walsh.length_evLR_le _ _ _ _ _ _ _

/-- **The cost of the counted Horner evaluation of a layer**: with `2(u + β) ≤ Z` and the field
mask below `2^Z`, at most `2t (2(u + β) + 1)(Z + 1)(155 cB(Z + 1) + 7 cw + 12) + 2 cB Z`. -/
theorem evWR_cost_le (hnZ : u + β + (u + β) ≤ Z) {M : ℕ} (hMZ : M < 2 ^ Z) {ℓ : ℕ}
    (hℓ : ℓ < 8 * t + 1) :
    (evWR u β t M wR ℓ).cost ≤
      2 * t * ((u + β + (u + β) + 1) * (Z + 1) * (155 * cB (Z + 1) + 7 * cw + 12)) +
        2 * cB Z := by
  have ht := szT t (u + β)
  have hn := szN t (u + β)
  have hm : 2 * t + 1 < 2 ^ Z := wlt hZ (by omega)
  have h := Walsh.evLR_cost_le (u + β) M (fun b => numC wR (dataWR u β t b)) (2 * t)
    (fun j b => numC wR (seedWR u β t ℓ j b)) (fun i b => numC wR (hWR u β t i b))
    (fun j k => numC wR (cWR u β t j k)) (20 * cB Z + cw) hnZ hMZ hm
    (fun i hi => dataW_fam_cost hZ hw hi) (fun j hj b hb => seedW_fam_cost hZ hw hℓ hj hb)
    (fun i hi b hb => hW_fam_cost hZ hw hi hb) (fun j hj k hk => cW_fam_cost hZ hw hj hk)
  have c1 : cN u β ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c2 : cN 2 t ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have hB : cB Z ≤ cB (Z + 1) := cB_mono (by omega)
  have e : 15 * cB (Z + 1) + 7 * (20 * cB Z + cw) + 12 ≤ 155 * cB (Z + 1) + 7 * cw + 12 := by
    omega
  have h' := Nat.mul_le_mul_left (2 * t)
    (Nat.mul_le_mul_left ((u + β + (u + β) + 1) * (Z + 1)) e)
  simp only [evWR, cost_bind, addN_cost, mulC_cost, addN_val, mulC_val]
  omega

omit hZ hw in
/-- The quadratic gate count of a layer within the size bound `(2(u + β) + 1)(Z + 1)`. -/
lemma sq_le_P (hnZ : u + β + (u + β) ≤ Z) :
    3 * (u + β) * (u + β) + (u + β) ≤ 3 * ((u + β + (u + β) + 1) * (Z + 1)) :=
  sqP hnZ

omit hZ hw in
lemma length_sgWR_le (M : ℕ) (wR : ℕ → Cnt ℕ) (ℓ k : ℕ) :
    (sgWR u β t M wR ℓ k).val.length ≤ 2 * (2 * t * (3 * (u + β) * (u + β) + (u + β))) + 1 := by
  have h := length_evWR_le (u := u) (β := β) (t := t) M wR ℓ
  simp only [sgWR, val_bind, appendC_val, litC_val, reverseC_val, List.length_append,
    List.length_reverse, List.length_cons, List.length_nil]
  omega

/-- **The cost of a counted sign layer**: at most
`(2t + 1)(2(u + β) + 1)(Z + 1)(155 cB(Z + 1) + 7 cw + 21)`. -/
theorem sgWR_cost_le (hq : u + β ≠ 0) (hnZ : u + β + (u + β) ≤ Z) {M : ℕ} (hMZ : M < 2 ^ Z)
    {ℓ k : ℕ} (hℓ : ℓ < 8 * t + 1) (hk : k < 2) :
    (sgWR u β t M wR ℓ k).cost ≤
      (2 * t + 1) * ((u + β + (u + β) + 1) * (Z + 1)) * (155 * cB (Z + 1) + 7 * cw + 21) := by
  have he := evWR_cost_le hZ hw hnZ hMZ hℓ
  have hl := length_evWR_le (u := u) (β := β) (t := t) M wR ℓ
  have f1 := enW_fam_cost hZ hw (u := u) (β := β) (t := t) hk
  have f2 := hW_fam_cost hZ hw (u := u) (β := β) (t := t) (i := 0) (b := 0) (by omega)
    (Nat.pos_of_ne_zero hq)
  have hsq := sq_le_P hnZ
  have hB : cB Z ≤ cB (Z + 1) := cB_mono (by omega)
  have hP1 : 1 ≤ (u + β + (u + β) + 1) * (Z + 1) := Nat.mul_pos (by omega) (by omega)
  simp only [sgWR, cost_bind, litC_cost, litC_val, reverseC_cost, reverseC_val,
    appendC_cost, appendC_val, List.length_append, List.length_cons, List.length_nil, bit0R,
    val_pure, cost_pure]
  generalize (u + β + (u + β) + 1) * (Z + 1) = P at *
  generalize (evWR u β t M wR ℓ).val.length = L at *
  generalize 3 * (u + β) * (u + β) + (u + β) = R at *
  generalize cB (Z + 1) = B1 at *
  have h3L : 3 * L ≤ 2 * t * (9 * P) := by
    have h1 := Nat.mul_le_mul_left (2 * t) hsq
    have e : 2 * t * (9 * P) = 3 * (2 * t * (3 * P)) := by ring
    omega
  have a3 : B1 ≤ P * B1 := Nat.le_mul_of_pos_left _ hP1
  have a4 : cw ≤ P * cw := Nat.le_mul_of_pos_left _ hP1
  have k1 : 42 * cB Z + 2 * cw + 4 ≤ P * (155 * B1 + 7 * cw + 21) := by
    linarith only [hB, a3, a4, hP1]
  calc _ ≤ 2 * t * (P * (155 * B1 + 7 * cw + 12)) + 2 * t * (9 * P) +
        (42 * cB Z + 2 * cw + 4) := by omega
    _ ≤ 2 * t * (P * (155 * B1 + 7 * cw + 12)) + 2 * t * (9 * P) +
        P * (155 * B1 + 7 * cw + 21) := by omega
    _ = (2 * t + 1) * P * (155 * B1 + 7 * cw + 21) := by ring

/-- **The cost of a counted step**: at most
`(2t + 1)(2(u + β) + 1)(Z + 1)(312 cB(Z + 1) + 14 cw + 50)`. -/
theorem stepWR_cost_le (hq : u + β ≠ 0) (hnZ : u + β + (u + β) ≤ Z) {M : ℕ} (hMZ : M < 2 ^ Z)
    {i : ℕ} (hi : i < 8 * t + 1) :
    (stepWR u β t M wR i).cost ≤
      (2 * t + 1) * ((u + β + (u + β) + 1) * (Z + 1)) * (312 * cB (Z + 1) + 14 * cw + 50) := by
  have ht := szT t (u + β)
  have h1 := sgWR_cost_le hZ hw hq hnZ hMZ hi (k := 0) (by omega)
  have h2 := sgWR_cost_le hZ hw hq hnZ hMZ (ℓ := 8 * t - i) (k := 1) (by omega) (by omega)
  have hl := length_sgWR_le (u := u) (β := β) (t := t) M wR i 0
  have c1 : cN 8 t ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c2 : cN (8 * t) i ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have hsq := sq_le_P hnZ
  have hB : cB Z ≤ cB (Z + 1) := cB_mono (by omega)
  have hP1 : 1 ≤ (u + β + (u + β) + 1) * (Z + 1) := Nat.mul_pos (by omega) (by omega)
  simp only [stepWR, cost_bind, mulC_cost, mulC_val, subC_cost, subC_val, appendC_cost]
  generalize (u + β + (u + β) + 1) * (Z + 1) = P at *
  generalize 3 * (u + β) * (u + β) + (u + β) = R at *
  generalize cB (Z + 1) = B1 at *
  have h4 : 2 * (2 * t * R) ≤ 2 * t * (6 * P) := by
    have h1 := Nat.mul_le_mul_left (2 * t) hsq
    have e : 2 * t * (6 * P) = 2 * (2 * t * (3 * P)) := by ring
    omega
  have a3 : B1 ≤ P * B1 := Nat.le_mul_of_pos_left _ hP1
  have k1 : 2 * cB Z + 2 ≤ P * (2 * B1 + 2) := by linarith only [hB, a3, hP1]
  have k2 : P * (2 * B1 + 2) ≤ (2 * t + 1) * (P * (2 * B1 + 2)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have k3 : 2 * t * (6 * P) ≤ (2 * t + 1) * (6 * P) := Nat.mul_le_mul_right _ (by omega)
  calc _ ≤ (2 * t + 1) * P * (155 * B1 + 7 * cw + 21) +
        (2 * t + 1) * P * (155 * B1 + 7 * cw + 21) + 2 * t * (6 * P) + (2 * cB Z + 2) := by
        omega
    _ ≤ (2 * t + 1) * P * (155 * B1 + 7 * cw + 21) +
        (2 * t + 1) * P * (155 * B1 + 7 * cw + 21) + (2 * t + 1) * (6 * P) +
        (2 * t + 1) * (P * (2 * B1 + 2)) := by omega
    _ = (2 * t + 1) * P * (312 * B1 + 14 * cw + 50) := by ring

omit hZ hw in
lemma length_stepWR_le (M : ℕ) (wR : ℕ → Cnt ℕ) (i : ℕ) :
    (stepWR u β t M wR i).val.length ≤
      2 * (2 * (2 * t * (3 * (u + β) * (u + β) + (u + β))) + 1) := by
  have h1 := length_sgWR_le (u := u) (β := β) (t := t) M wR i 0
  have h2 := length_sgWR_le (u := u) (β := β) (t := t) M wR (8 * t - i) 1
  simp only [stepWR, val_bind, mulC_val, subC_val, appendC_val, List.length_append]
  omega

omit hZ hw in
lemma length_hRegR (m : ℕ) (rR : ℕ → Cnt ℕ) : (hRegR m rR).val.length = m := by
  unfold hRegR
  exact length_forC_val _ _

omit hZ hw in
lemma length_bodyWR_le (M : ℕ) (wR : ℕ → Cnt ℕ) :
    (bodyWR u β t M wR).val.length ≤
      (8 * t + 1) * (2 * (2 * (2 * t * (3 * (u + β) * (u + β) + (u + β))) + 1) + (u + β)) := by
  simp only [bodyWR, val_bind, addN_val, mulC_val]
  have h := Walsh.length_zigCR_le (hRegR (u + β) fun b => numC wR (dataWR u β t b)).val
    (2 * (2 * (2 * t * (3 * (u + β) * (u + β) + (u + β))) + 1))
    (forC (8 * t + 1) (stepWR u β t M wR)).val (fun g hg => by
      rw [forC_val] at hg
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
      exact length_stepWR_le M wR i)
  rwa [length_forC_val, length_hRegR] at h

/-- **The cost of the counted body**: at most
`(8t + 1)(2t + 1)(2(u + β) + 1)(Z + 1)(337 cB(Z + 1) + 15 cw + 69)`. -/
theorem bodyWR_cost_le (hq : u + β ≠ 0) (hnZ : u + β + (u + β) ≤ Z) {M : ℕ} (hMZ : M < 2 ^ Z) :
    (bodyWR u β t M wR).cost ≤ (8 * t + 1) * (2 * t + 1) *
      ((u + β + (u + β) + 1) * (Z + 1)) * (337 * cB (Z + 1) + 15 * cw + 69) := by
  have ht := szT t (u + β)
  have hn := szN t (u + β)
  have hh := hRegR_cost_le (Z := Z) (u + β) (fun b => numC wR (dataWR u β t b))
    (20 * cB Z + cw) (wlt hZ (by omega)) fun b hb => dataW_fam_cost hZ hw hb
  have hs := forC_cost_le (Z := Z) (B := (2 * t + 1) * ((u + β + (u + β) + 1) * (Z + 1)) *
    (312 * cB (Z + 1) + 14 * cw + 50)) (8 * t + 1) (stepWR u β t M wR) (wlt hZ (by omega))
    fun i hi => stepWR_cost_le hZ hw hq hnZ hMZ hi
  have hz := Walsh.zigCR_cost_le (hRegR (u + β) fun b => numC wR (dataWR u β t b)).val
    (2 * (2 * (2 * t * (3 * (u + β) * (u + β) + (u + β))) + 1))
    (forC (8 * t + 1) (stepWR u β t M wR)).val (fun g hg => by
      rw [forC_val] at hg
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
      exact length_stepWR_le M wR i)
  rw [length_forC_val, length_hRegR] at hz
  have c1 : cN u β ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c2 : cN 8 t ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have c3 : cN (8 * t) 1 ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  have hsq := sq_le_P hnZ
  have hB : cB Z ≤ cB (Z + 1) := cB_mono (by omega)
  have hP1 : 1 ≤ (u + β + (u + β) + 1) * (Z + 1) := Nat.mul_pos (by omega) (by omega)
  have hnP : u + β + 1 ≤ (u + β + (u + β) + 1) * (Z + 1) := by
    have := Nat.le_mul_of_pos_right (u + β + (u + β) + 1) (show 0 < Z + 1 by omega)
    omega
  rw [show (8 * t + 1) * (2 * t + 1) * ((u + β + (u + β) + 1) * (Z + 1)) *
      (337 * cB (Z + 1) + 15 * cw + 69) = (8 * t + 1) * ((2 * t + 1) *
      ((u + β + (u + β) + 1) * (Z + 1)) * (337 * cB (Z + 1) + 15 * cw + 69)) by ring]
  simp only [bodyWR, cost_bind, addN_cost, addN_val, mulC_cost, mulC_val]
  generalize (u + β + (u + β) + 1) * (Z + 1) = P at *
  generalize 3 * (u + β) * (u + β) + (u + β) = R at *
  have hRQ : 4 * (2 * t * R) ≤ 12 * ((2 * t + 1) * P) := by
    have h1 := Nat.mul_le_mul_left (2 * t) hsq
    have e : 12 * ((2 * t + 1) * P) = 4 * (2 * t * (3 * P)) + 12 * P := by ring
    omega
  have hnQ : u + β + 1 ≤ (2 * t + 1) * P := by
    have := Nat.le_mul_of_pos_left P (show 0 < 2 * t + 1 by omega)
    omega
  generalize (2 * t + 1) * P = Q at *
  generalize cB (Z + 1) = B1 at *
  have a1 : (u + β) * cB Z ≤ Q * B1 := Nat.mul_le_mul (by omega) hB
  have a2 : (u + β) * cw ≤ Q * cw := Nat.mul_le_mul_right _ (by omega)
  have a3 : B1 ≤ Q * B1 := Nat.le_mul_of_pos_left _ (by omega)
  have h_i : 3 * cB Z + (u + β) * (cB Z + (20 * cB Z + cw) + 1) ≤ Q * (24 * B1 + cw + 1) := by
    linarith only [hB, a1, a2, a3, hnQ]
  have h_ii : cB Z + Q * (312 * B1 + 14 * cw + 50) + 1 ≤
      Q * (312 * B1 + 14 * cw + 50) + Q * (B1 + 1) := by
    linarith only [hB, a3, hnQ]
  have h_iii : 2 * (2 * (2 * t * R) + 1) + (u + β) + 2 ≤ Q * 17 := by omega
  have hT : Q * (24 * B1 + cw + 1) ≤ (8 * t + 1) * (Q * (24 * B1 + cw + 1)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have m2 := Nat.mul_le_mul_left (8 * t + 1) h_ii
  have m3 := Nat.mul_le_mul_left (8 * t + 1) h_iii
  calc _ ≤ (3 * cB Z + (u + β) * (cB Z + (20 * cB Z + cw) + 1)) +
        (8 * t + 1) * (cB Z + Q * (312 * B1 + 14 * cw + 50) + 1) +
        (8 * t + 1) * (2 * (2 * (2 * t * R) + 1) + (u + β) + 2) := by omega
    _ ≤ (8 * t + 1) * (Q * (24 * B1 + cw + 1)) +
        (8 * t + 1) * (Q * (312 * B1 + 14 * cw + 50) + Q * (B1 + 1)) +
        (8 * t + 1) * (Q * 17) := by omega
    _ = (8 * t + 1) * (Q * (337 * B1 + 15 * cw + 69)) := by ring

/-- The cost of the counted enables. -/
theorem encWR_cost_le : (encWR u β t wR).cost ≤ 40 * cB Z + 4 * cw + 4 := by
  have m0 := muW_fam_cost hw (u := u) (β := β) (t := t) (k := 0) (by omega)
  have m1 := muW_fam_cost hw (u := u) (β := β) (t := t) (k := 1) (by omega)
  have e0 := enW_fam_cost hZ hw (u := u) (β := β) (t := t) (k := 0) (by omega)
  have e1 := enW_fam_cost hZ hw (u := u) (β := β) (t := t) (k := 1) (by omega)
  simp only [encWR, cost_bind, litC_cost, List.length_cons, List.length_nil]
  omega

omit hZ hw in
lemma length_encWR (wR : ℕ → Cnt ℕ) : (encWR u β t wR).val.length = 4 := by
  simp [encWR]

omit hZ hw in
/-- Gate count of the counted coherent circuit. -/
lemma length_fullWR_le (M : ℕ) (wR : ℕ → Cnt ℕ) :
    (fullWR u β t M wR).val.length ≤
      (8 * t + 1) * (2 * (2 * (2 * t * (3 * (u + β) * (u + β) + (u + β))) + 1) + (u + β)) + 8 := by
  have h1 := length_bodyWR_le (u := u) (β := β) (t := t) M wR
  have h2 := length_encWR (u := u) (β := β) (t := t) wR
  simp only [fullWR, val_bind, reverseC_val, appendC_val, List.length_append, List.length_reverse]
  omega

/-- **The cost of the counted coherent circuit of the word (A4)**: with the size condition
`16 (t + 1)² (u + β + 1) < 2^Z`, `2(u + β) ≤ Z`, the field mask below `2^Z` and a numbering of
cost at most `cw` on the ranks of the wires, at most
`(8t + 1)(2t + 1)(2(u + β) + 1)(Z + 1)(380 cB(Z + 1) + 20 cw + 110)`. -/
theorem fullWR_cost_le (hq : u + β ≠ 0) (hnZ : u + β + (u + β) ≤ Z) {M : ℕ}
    (hMZ : M < 2 ^ Z) :
    (fullWR u β t M wR).cost ≤ (8 * t + 1) * (2 * t + 1) * ((u + β + (u + β) + 1) * (Z + 1)) *
      (380 * cB (Z + 1) + 20 * cw + 110) := by
  have he := encWR_cost_le hZ hw
  have hb := bodyWR_cost_le hZ hw hq hnZ hMZ
  have hl := length_bodyWR_le (u := u) (β := β) (t := t) M wR
  have hle := length_encWR (u := u) (β := β) (t := t) wR
  have hsq := sq_le_P hnZ
  have hB : cB Z ≤ cB (Z + 1) := cB_mono (by omega)
  have hP1 : 1 ≤ (u + β + (u + β) + 1) * (Z + 1) := Nat.mul_pos (by omega) (by omega)
  have hnP : u + β + 1 ≤ (u + β + (u + β) + 1) * (Z + 1) := by
    have := Nat.le_mul_of_pos_right (u + β + (u + β) + 1) (show 0 < Z + 1 by omega)
    omega
  rw [show (8 * t + 1) * (2 * t + 1) * ((u + β + (u + β) + 1) * (Z + 1)) *
      (380 * cB (Z + 1) + 20 * cw + 110) = (8 * t + 1) * ((2 * t + 1) *
      ((u + β + (u + β) + 1) * (Z + 1)) * (380 * cB (Z + 1) + 20 * cw + 110)) by ring]
  rw [show (8 * t + 1) * (2 * t + 1) * ((u + β + (u + β) + 1) * (Z + 1)) *
      (337 * cB (Z + 1) + 15 * cw + 69) = (8 * t + 1) * ((2 * t + 1) *
      ((u + β + (u + β) + 1) * (Z + 1)) * (337 * cB (Z + 1) + 15 * cw + 69)) by ring] at hb
  simp only [fullWR, cost_bind, reverseC_cost, appendC_cost, appendC_val, List.length_append,
    hle]
  generalize (u + β + (u + β) + 1) * (Z + 1) = P at *
  generalize 3 * (u + β) * (u + β) + (u + β) = R at *
  have hRQ : 4 * (2 * t * R) ≤ 12 * ((2 * t + 1) * P) := by
    have h1 := Nat.mul_le_mul_left (2 * t) hsq
    have e : 12 * ((2 * t + 1) * P) = 4 * (2 * t * (3 * P)) + 12 * P := by ring
    omega
  have hnQ : u + β + 1 ≤ (2 * t + 1) * P := by
    have := Nat.le_mul_of_pos_left P (show 0 < 2 * t + 1 by omega)
    omega
  generalize (2 * t + 1) * P = Q at *
  generalize cB (Z + 1) = B1 at *
  have h1 : 2 * (2 * (2 * t * R) + 1) + (u + β) ≤ Q * 14 := by omega
  have m1 := Nat.mul_le_mul_left (8 * t + 1) h1
  have a3 : B1 ≤ Q * B1 := Nat.le_mul_of_pos_left _ (by omega)
  have a4 : cw ≤ Q * cw := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : 40 * cB Z + 4 * cw + 18 ≤ Q * (40 * B1 + 4 * cw + 18) := by
    linarith only [hB, a3, a4, hnQ]
  have hT : Q * (40 * B1 + 4 * cw + 18) ≤ (8 * t + 1) * (Q * (40 * B1 + 4 * cw + 18)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  calc _ ≤ (8 * t + 1) * (Q * (337 * B1 + 15 * cw + 69)) + (8 * t + 1) * (Q * 14) +
        (40 * cB Z + 4 * cw + 18) := by omega
    _ ≤ (8 * t + 1) * (Q * (337 * B1 + 15 * cw + 69)) + (8 * t + 1) * (Q * 14) +
        (8 * t + 1) * (Q * (40 * B1 + 4 * cw + 18)) := by omega
    _ = (8 * t + 1) * (Q * (377 * B1 + 19 * cw + 101)) := by ring
    _ ≤ (8 * t + 1) * (Q * (380 * B1 + 20 * cw + 110)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

end GateCost

/-! ### The circuit with its field -/

/-- **The counted coherent circuit of the word (A4) with its field**: the counted search
`Field.irrC` for the mask of the least irreducible binary polynomial of degree `u + β` (the field
`GF(2^(u+β))` of the coefficients, Appendix A), then the circuit `fullWR`. -/
def fullWSR (wR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let q ← addN u β
  let M ← Graded.Field.irrC q
  fullWR u β t M wR

/-- **The coherent circuit of the word (A4) relabelled by `f`**, with the field found by the
counted search. -/
theorem fullWSR_val {u β t : ℕ} (f : Ww u β t → ℕ) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : Ww u β t, (wR (Rk.rk v)).val = f v) (hq : u + β ≠ 0) :
    (fullWSR u β t wR).val = (fullW u β t hq).map (Gate.map f) := by
  simp only [fullWSR, val_bind, addN_val, Graded.Field.irrC_val]
  exact fullWR_val f wR hw hq rfl

/-- **The cost of the counted coherent circuit with its field**: the search
(`Field.irrC_cost_le`) and the circuit (`fullWR_cost_le`). -/
theorem fullWSR_cost_le {u β t Z cw : ℕ} {wR : ℕ → Cnt ℕ}
    (hZ : 16 * (t + 1) * (t + 1) * (u + β + 1) < 2 ^ Z)
    (hw : ∀ r, r < Rk.card (Ww u β t) → (wR r).cost ≤ cw) (hq : u + β ≠ 0)
    (hnZ : u + β + (u + β) ≤ Z) :
    (fullWSR u β t wR).cost ≤ cB Z + 2 ^ (2 * (u + β) + 2) * 64 * (u + β + 3) ^ 3 +
      (8 * t + 1) * (2 * t + 1) * ((u + β + (u + β) + 1) * (Z + 1)) *
        (380 * cB (Z + 1) + 20 * cw + 110) := by
  have hn := szN t (u + β)
  have hM : Graded.Field.irrMask (u + β) < 2 ^ Z :=
    (Graded.Field.irrMask_lt (u + β)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 := Graded.Field.irrC_cost_le (u + β)
  have h2 := fullWR_cost_le hZ hw hq hnZ hM
  have c1 : cN u β ≤ cB Z := cN_le_cB (wlt hZ (by omega)) (wlt hZ (by omega))
  simp only [fullWSR, cost_bind, addN_cost, addN_val, Graded.Field.irrC_val]
  omega

end Walsh.WG

end Gen

end Graded
