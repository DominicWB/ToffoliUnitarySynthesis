import GradedSynthesis.Gen.LvlExt
import GradedSynthesis.Level.Mode
import GradedSynthesis.Level.RRev

/-!
# Counted generation of the mode gates and of the coherent reversal (Section 7.2)

Generators on wire numbers (`Gen/Reg.lean`) for

* `Level.enGR`: the two CNOTs `Level.enG` computing the enable `μ 0 ⊕ μ 1` of an invocation. The
  invocation `Level.modeC md en body` is the circuit `enG md en`, then `body`, then `enG md en`
  again: its gate lists around the body are both `enGR`.
* `Node.cswapRL`, `Node.cswapLRL`: the controlled swap `Node.cswap` (three gates) and the
  controlled swaps of a list of pairs `Node.cswapL`.
* The coherent reversal of Section 7.2 (`Level.RRev`): the slot bit of a rank of
  `SBit H w = Fin H × Fin 3 × Fin (2w)` (rank `β + 2w d + 6w c` of the bit `(c, d, β)`):
  `ySlR` (its wire, from a counted slot placement `yR c d β`), `rvXR` (the rank of its partner
  `(ρ c, d, β)`, from a counted involution `ρR`); `pairsGR`, the exchanged pairs `RRev.pairsG`
  (the bits of the triples `c < ρ c` in the order of the enumeration of the subtype `LowG`, a
  filter of the enumeration of `SBit H w`); `revGR`, the reversal `RRev.revG`.
* The bundles of the colours: `trGR` (`B i + b`), `colGR` (`⌊c / B⌋`), `eltGR` (`c mod B`) and
  `revTGR` (`B (s − 1 − ⌊c / B⌋) + c mod B`), the counted versions of `RRev.trG`, `RRev.colG`,
  `RRev.eltG`, `RRev.revTG` on the values of the `Fin` indices.
-/

namespace Graded

namespace Gen

open Exec

/-! ### Enumerations of subtypes -/

lemma map_val_list_subtype {α : Type} [Enum α] (p : α → Prop) [DecidablePred p] :
    (Enum.list : List {a // p a}).map Subtype.val =
      (Enum.list : List α).filter fun a => decide (p a) := by
  show ((Enum.list : List α).attach.filterMap fun a =>
      if h : p a.1 then some ⟨a.1, h⟩ else none).map Subtype.val = _
  rw [List.map_filterMap]
  have e : (fun a : {x // x ∈ (Enum.list : List α)} =>
      Option.map Subtype.val (if h : p a.1 then some (⟨a.1, h⟩ : {a // p a}) else none)) =
      (fun a : α => if p a then some a else none) ∘ Subtype.val := by
    funext a
    by_cases h : p a.1 <;> simp [h]
  rw [e, ← List.filterMap_map, List.attach_map_subtype_val]
  induction (Enum.list : List α) with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a <;> simp [h, ih]

/-! ### The enable of an invocation -/

namespace Level

section Enable

variable {ι : Type}

/-- **The counted enable gates** (`Level.enG`): CNOTs from the mode wires `mdR 0`, `mdR 1` into
`en`. -/
def enGR (mdR : ℕ → Cnt ℕ) (en : ℕ) : Cnt (List (Gate ℕ)) := do
  let a ← mdR 0
  let b ← mdR 1
  litC [Gate.cnot a en, Gate.cnot b en]

/-- The enable gates relabelled by `f`. -/
theorem enGR_val (f : ι → ℕ) (md : Fin 2 → ι) (en : ι) (mdR : ℕ → Cnt ℕ)
    (hmd : ∀ i : Fin 2, (mdR i).val = f (md i)) :
    (enGR mdR (f en)).val = (Graded.Level.enG md en).map (Gate.map f) := by
  have h0 := hmd 0
  have h1 := hmd 1
  simp only [Fin.val_zero, Fin.val_one] at h0 h1
  simp [enGR, Graded.Level.enG, h0, h1, Gate.map]

lemma length_enGR (mdR : ℕ → Cnt ℕ) (en : ℕ) : (enGR mdR en).val.length = 2 := by
  simp [enGR]

/-- The cost of the enable gates: the two mode wires and the two cells. -/
theorem enGR_cost_le (mdR : ℕ → Cnt ℕ) (en : ℕ) {cm : ℕ}
    (hmd : ∀ i, i < 2 → (mdR i).cost ≤ cm) : (enGR mdR en).cost ≤ 2 * cm + 2 := by
  simp only [enGR, cost_bind, litC_cost, List.length_cons, List.length_nil]
  have := hmd 0 (by norm_num)
  have := hmd 1 (by norm_num)
  omega

end Enable

end Level

/-! ### Controlled swaps -/

namespace Node

section Swap

variable {ι : Type}

/-- **The counted controlled swap** (`Node.cswap`): three gates. -/
def cswapRL (c u v : ℕ) : Cnt (List (Gate ℕ)) :=
  litC [Gate.cnot v u, Gate.toffoli c u v, Gate.cnot v u]

theorem cswapRL_val (f : ι → ℕ) (c u v : ι) :
    (cswapRL (f c) (f u) (f v)).val = (Graded.Node.cswap c u v).map (Gate.map f) := by
  simp [cswapRL, Graded.Node.cswap, Gate.map]

@[simp] lemma cswapRL_cost (c u v : ℕ) : (cswapRL c u v).cost = 3 := by simp [cswapRL]

@[simp] lemma length_cswapRL (c u v : ℕ) : (cswapRL c u v).val.length = 3 := by simp [cswapRL]

/-- **The counted controlled swaps of a list of pairs** (`Node.cswapL`). -/
def cswapLRL (c : ℕ) (l : List (ℕ × ℕ)) : Cnt (List (Gate ℕ)) :=
  flatMapC (fun p => cswapRL c p.1 p.2) l

theorem cswapLRL_val (f : ι → ℕ) (c : ι) (l : List (ι × ι)) :
    (cswapLRL (f c) (l.map fun p => (f p.1, f p.2))).val =
      (Graded.Node.cswapL c l).map (Gate.map f) := by
  simp only [cswapLRL, flatMapC_val, List.flatMap_map, Graded.Node.cswapL, List.map_flatMap]
  exact List.flatMap_congr fun p _ => cswapRL_val f c p.1 p.2

lemma length_cswapLRL (c : ℕ) (l : List (ℕ × ℕ)) : (cswapLRL c l).val.length = 3 * l.length := by
  rw [cswapLRL, length_flatMapC_val]
  simp only [length_cswapRL, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

/-- The cost of the controlled swaps: seven per pair. -/
theorem cswapLRL_cost (c : ℕ) (l : List (ℕ × ℕ)) : (cswapLRL c l).cost = 7 * l.length := by
  rw [cswapLRL, flatMapC_cost]
  simp only [cswapRL_cost, length_cswapRL, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

end Swap

end Node

/-! ### The coherent reversal (Section 7.2) -/

namespace Level

namespace RRev

open Graded.Level.RRev (SBit ySl rvX LowG)

section Slots

variable {ι : Type} {H w : ℕ}

lemma card_sbit (H w : ℕ) : Rk.card (SBit H w) = H * (3 * (w + w)) := rfl

lemma rk_sbit (x : SBit H w) :
    (Rk.rk x : ℕ) = ((x.2.2 : ℕ) + (w + w) * x.2.1) + 3 * (w + w) * x.1 := by
  obtain ⟨c, d, β⟩ := x
  rw [Rk.rk_pair, Rk.rk_pair]
  simp only [Rk.rk_fin, Rk.card_prod, Rk.card_fin]

lemma rk_sbit_div (x : SBit H w) : (Rk.rk x : ℕ) / (3 * (w + w)) = x.1 := by
  have := rk_pair_div x
  simpa using this

lemma rk_sbit_mod (x : SBit H w) :
    (Rk.rk x : ℕ) % (3 * (w + w)) = (x.2.2 : ℕ) + (w + w) * x.2.1 := by
  have := rk_pair_mod x
  simp only [Rk.card_prod, Rk.card_fin] at this
  rw [this, Rk.rk_pair]
  simp only [Rk.rk_fin, Rk.card_fin]

lemma rk_sbit_mod_div (x : SBit H w) : (Rk.rk x : ℕ) % (3 * (w + w)) / (w + w) = x.2.1 := by
  rw [rk_sbit_mod]
  have hβ := x.2.2.isLt
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hβ, zero_add]

lemma rk_sbit_mod_mod (x : SBit H w) : (Rk.rk x : ℕ) % (3 * (w + w)) % (w + w) = x.2.2 := by
  rw [rk_sbit_mod]
  have hβ := x.2.2.isLt
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ]

/-- **The counted wire of a slot bit** (`RRev.ySl`) of rank `r`: the slot placement `yR c d β` at
`c = r / 6w`, `d = (r mod 6w) / 2w`, `β = r mod 2w`. -/
def ySlR (w : ℕ) (yR : ℕ → ℕ → ℕ → Cnt ℕ) (r : ℕ) : Cnt ℕ := do
  let ww ← addN w w
  let n ← mulC 3 ww
  let c ← divC r n
  let e ← modC r n
  let d ← divC e ww
  let β ← modC e ww
  yR c d β

theorem ySlR_val (f : ι → ℕ) (y : Fin H → Fin 3 → Fin (w + w) → ι) (yR : ℕ → ℕ → ℕ → Cnt ℕ)
    (hy : ∀ (c : Fin H) (d : Fin 3) (β : Fin (w + w)), (yR c d β).val = f (y c d β))
    (x : SBit H w) :
    (ySlR w yR (Rk.rk x)).val = f (ySl y x) := by
  simp only [ySlR, val_bind, addN_val, mulC_val, divC_val, modC_val]
  rw [rk_sbit_div, rk_sbit_mod_div, rk_sbit_mod_mod, hy]
  rfl

theorem ySlR_cost_le {Z : ℕ} (w : ℕ) (yR : ℕ → ℕ → ℕ → Cnt ℕ) (r : ℕ) {cy : ℕ} (hZ : 2 ≤ Z)
    (h6 : 3 * (w + w) < 2 ^ Z) (hr : r < 2 ^ Z)
    (hy : (yR (r / (3 * (w + w))) (r % (3 * (w + w)) / (w + w)) (r % (3 * (w + w)) % (w + w))).cost
      ≤ cy) : (ySlR w yR r).cost ≤ 6 * cB Z + cy := by
  simp only [ySlR, cost_bind, addN_cost, addN_val, mulC_cost, mulC_val, divC_cost, divC_val,
    modC_cost, modC_val]
  have h4Z : 4 ≤ 2 ^ Z := by
    have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
    omega
  have h1 := cN_le_cB (show w < 2 ^ Z by omega) (show w < 2 ^ Z by omega)
  have h2 := cN_le_cB (show 3 < 2 ^ Z by omega) (show w + w < 2 ^ Z by omega)
  have h3 := cN_le_cB hr h6
  have h4 := cN_le_cB (show r % (3 * (w + w)) < 2 ^ Z from lt_of_le_of_lt (Nat.mod_le r _) hr)
    (show w + w < 2 ^ Z by omega)
  omega

/-- **The counted partner of a slot bit** (`RRev.rvX`) on ranks: the rank `(r mod 6w) + 6w ρ(c)`
of `(ρ c, d, β)`, for `c = r / 6w`. -/
def rvXR (w : ℕ) (ρR : ℕ → Cnt ℕ) (r : ℕ) : Cnt ℕ := do
  let ww ← addN w w
  let n ← mulC 3 ww
  let c ← divC r n
  let e ← modC r n
  let c' ← ρR c
  let t ← mulC n c'
  addN e t

theorem rvXR_val (ρ : Fin H → Fin H) (ρR : ℕ → Cnt ℕ) (hρ : ∀ c : Fin H, (ρR c).val = ρ c)
    (x : SBit H w) : (rvXR w ρR (Rk.rk x)).val = Rk.rk (rvX ρ x) := by
  simp only [rvXR, val_bind, addN_val, mulC_val, divC_val, modC_val]
  rw [rk_sbit_div, rk_sbit_mod, hρ, rk_sbit]
  rfl

theorem rvXR_cost_le {Z : ℕ} (H w : ℕ) (ρR : ℕ → Cnt ℕ) (r : ℕ) {cr : ℕ} (hZ : 2 ≤ Z)
    (hH : H < 2 ^ Z) (hN : H * (3 * (w + w)) < 2 ^ Z) (hr : r < 2 ^ Z)
    (hρ : (ρR (r / (3 * (w + w)))).cost ≤ cr) (hρv : (ρR (r / (3 * (w + w)))).val < H) :
    (rvXR w ρR r).cost ≤ 6 * cB Z + cr := by
  simp only [rvXR, cost_bind, addN_cost, addN_val, mulC_cost, mulC_val, divC_cost, divC_val,
    modC_cost, modC_val]
  have hH0 : 0 < H := lt_of_le_of_lt (Nat.zero_le _) hρv
  have h6 : 3 * (w + w) < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hH0) hN
  have h4Z : 4 ≤ 2 ^ Z := by
    have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
    omega
  have h1 := cN_le_cB (show w < 2 ^ Z by omega) (show w < 2 ^ Z by omega)
  have h2 := cN_le_cB (show 3 < 2 ^ Z by omega) (show w + w < 2 ^ Z by omega)
  have h3 := cN_le_cB hr h6
  have hc : 3 * (w + w) * (ρR (r / (3 * (w + w)))).val < 2 ^ Z := by
    have : 3 * (w + w) * (ρR (r / (3 * (w + w)))).val ≤ H * (3 * (w + w)) :=
      calc 3 * (w + w) * (ρR (r / (3 * (w + w)))).val ≤ 3 * (w + w) * H :=
            Nat.mul_le_mul_left _ hρv.le
        _ = H * (3 * (w + w)) := Nat.mul_comm _ _
    exact lt_of_le_of_lt this hN
  have h5 := cN_le_cB h6 (show (ρR (r / (3 * (w + w)))).val < 2 ^ Z by omega)
  have h7 := cN_le_cB (show r % (3 * (w + w)) < 2 ^ Z from lt_of_le_of_lt (Nat.mod_le r _) hr)
    hc
  omega

/-- **The counted exchanged pairs** (`RRev.pairsG`): the ranks `0, …, 6wH − 1` of the slot bits,
filtered by `c < ρ c` (the enumeration of `LowG`), each with its partner. -/
def pairsGR (H w : ℕ) (yR : ℕ → ℕ → ℕ → Cnt ℕ) (ρR : ℕ → Cnt ℕ) : Cnt (List (ℕ × ℕ)) := do
  let ww ← addN w w
  let n ← mulC 3 ww
  let N ← mulC H n
  let rs ← Gen.rangeC N
  let low ← filterC (fun r => do
    let c ← divC r n
    let c' ← ρR c
    ltC c c') rs
  mapC (fun r => do
    let a ← ySlR w yR r
    let r' ← rvXR w ρR r
    let b ← ySlR w yR r'
    pure (a, b)) low

theorem pairsGR_val (f : ι → ℕ) (y : Fin H → Fin 3 → Fin (w + w) → ι) (ρ : Fin H → Fin H)
    (yR : ℕ → ℕ → ℕ → Cnt ℕ) (ρR : ℕ → Cnt ℕ)
    (hy : ∀ (c : Fin H) (d : Fin 3) (β : Fin (w + w)), (yR c d β).val = f (y c d β))
    (hρ : ∀ c : Fin H, (ρR c).val = ρ c) :
    (pairsGR H w yR ρR).val = (Graded.Level.RRev.pairsG y ρ).map fun p => (f p.1, f p.2) := by
  simp only [pairsGR, val_bind, addN_val, mulC_val, mapC_val, filterC_val, rangeC_val', ltC_val,
    divC_val]
  rw [← card_sbit, ← map_rk_univL, Ext.univL, Graded.Level.RRev.pairsG, Enum.elems_eq,
    Enum.elems_eq, List.filter_map, List.map_map, List.map_map]
  have hsub := map_val_list_subtype (α := SBit H w) (fun x => x.1 < ρ x.1)
  have hR : ((fun p : ι × ι => (f p.1, f p.2)) ∘
      fun x : LowG ρ w => (ySl y x.1, ySl y (rvX ρ x.1))) =
      (fun x : SBit H w => (f (ySl y x), f (ySl y (rvX ρ x)))) ∘ Subtype.val := rfl
  have hRHS : List.map ((fun p : ι × ι => (f p.1, f p.2)) ∘
      fun x : LowG ρ w => (ySl y x.1, ySl y (rvX ρ x.1))) Enum.list =
      List.map (fun x : SBit H w => (f (ySl y x), f (ySl y (rvX ρ x))))
        (List.filter (fun a => decide (a.1 < ρ a.1)) Enum.list) := by
    rw [← hsub, List.map_map, hR]
  rw [hRHS]
  have hP : List.filter ((fun r => decide (r / (3 * (w + w)) < (ρR (r / (3 * (w + w)))).val)) ∘
      fun a : SBit H w => (Rk.rk a : ℕ)) Enum.list =
      List.filter (fun a : SBit H w => decide (a.1 < ρ a.1)) Enum.list :=
    List.filter_congr fun x _ => by
      simp only [Function.comp_apply, rk_sbit_div, hρ]
      exact decide_eq_decide.2 Fin.lt_def.symm
  rw [hP]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, val_pure, ySlR_val f y yR hy, rvXR_val ρ ρR hρ]

lemma length_pairsGR_le (H w : ℕ) (yR : ℕ → ℕ → ℕ → Cnt ℕ) (ρR : ℕ → Cnt ℕ) :
    (pairsGR H w yR ρR).val.length ≤ H * (3 * (w + w)) := by
  simp only [pairsGR, val_bind, addN_val, mulC_val, mapC_val, List.length_map, rangeC_val']
  rw [filterC_val]
  exact (List.length_filter_le _ _).trans (by simp)

/-- The cost of the exchanged pairs, for slot placements of cost at most `cy` and an involution
of cost at most `cr` with values below `H`. -/
theorem pairsGR_cost_le {Z : ℕ} (H w : ℕ) (yR : ℕ → ℕ → ℕ → Cnt ℕ) (ρR : ℕ → Cnt ℕ)
    {cy cr : ℕ} (hZ : 2 ≤ Z) (hH : H < 2 ^ Z) (h6 : 3 * (w + w) < 2 ^ Z)
    (hN : H * (3 * (w + w)) < 2 ^ Z)
    (hy : ∀ c d β, c < H → d < 3 → β < w + w → (yR c d β).cost ≤ cy)
    (hρ : ∀ c, c < H → (ρR c).cost ≤ cr) (hρv : ∀ c, c < H → (ρR c).val < H) :
    (pairsGR H w yR ρR).cost ≤ 3 * cB Z +
      H * (3 * (w + w)) * (cB Z + (2 * cB Z + cr + 1) + (18 * cB Z + 2 * cy + cr + 1)) := by
  have h4Z : 4 ≤ 2 ^ Z := by
    have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
    omega
  simp only [pairsGR, cost_bind, addN_cost, addN_val, mulC_cost, mulC_val]
  have h1 := cN_le_cB (show w < 2 ^ Z by omega) (show w < 2 ^ Z by omega)
  have h2 := cN_le_cB (show 3 < 2 ^ Z by omega) (show w + w < 2 ^ Z by omega)
  have h3 := cN_le_cB hH h6
  have h4 := rangeC_cost_le' hN
  have hdiv : ∀ r, r < H * (3 * (w + w)) → r / (3 * (w + w)) < H := fun r hr =>
    div_lt_of_lt_mul' hr
  have h5 := filterC_cost_le (fun r => do
    let c ← divC r (3 * (w + w))
    let c' ← ρR c
    ltC c c') (Gen.rangeC (H * (3 * (w + w)))).val (B := 2 * cB Z + cr) fun r hr => by
      rw [rangeC_val', List.mem_range] at hr
      simp only [cost_bind, divC_cost, divC_val, ltC_cost]
      have e1 := cN_le_cB (lt_trans hr hN) h6
      have e2 := hρ _ (hdiv r hr)
      have e3 := cN_le_cB (show r / (3 * (w + w)) < 2 ^ Z by have := hdiv r hr; omega)
        (show (ρR (r / (3 * (w + w)))).val < 2 ^ Z by have := hρv _ (hdiv r hr); omega)
      omega
  have hmem : ∀ r ∈ (filterC (fun r => do
      let c ← divC r (3 * (w + w))
      let c' ← ρR c
      ltC c c') (Gen.rangeC (H * (3 * (w + w)))).val).val, r < H * (3 * (w + w)) := by
    intro r hr
    rw [filterC_val, rangeC_val'] at hr
    exact List.mem_range.1 (List.mem_of_mem_filter hr)
  have hlen : (filterC (fun r => do
      let c ← divC r (3 * (w + w))
      let c' ← ρR c
      ltC c c') (Gen.rangeC (H * (3 * (w + w)))).val).val.length ≤ H * (3 * (w + w)) := by
    rw [filterC_val, rangeC_val']
    exact (List.length_filter_le _ _).trans (by simp)
  have hysl : ∀ r, r < H * (3 * (w + w)) → (ySlR w yR r).cost ≤ 6 * cB Z + cy := fun r hr =>
    ySlR_cost_le w yR r hZ h6 (lt_trans hr hN) (hy _ _ _ (hdiv r hr)
      (by
        have h1 : r % (3 * (w + w)) < 3 * (w + w) := Nat.mod_lt _ (by
          rcases Nat.eq_zero_or_pos (3 * (w + w)) with h0 | h0
          · rw [h0] at hr; simp at hr
          · exact h0)
        exact Nat.div_lt_of_lt_mul (by omega))
      (Nat.mod_lt _ (by
        rcases Nat.eq_zero_or_pos (w + w) with h0 | h0
        · rw [h0] at hr; simp at hr
        · exact h0)))
  have h7 := mapC_cost_le (fun r => do
    let a ← ySlR w yR r
    let r' ← rvXR w ρR r
    let b ← ySlR w yR r'
    pure (a, b)) _ (B := 18 * cB Z + 2 * cy + cr) fun r hr => by
      have hr' := hmem r hr
      simp only [cost_bind, cost_pure, add_zero]
      have e1 := hysl r hr'
      have e2 := rvXR_cost_le H w ρR r hZ hH hN (lt_trans hr' hN) (hρ _ (hdiv r hr'))
        (hρv _ (hdiv r hr'))
      have hr2 : (rvXR w ρR r).val < H * (3 * (w + w)) := by
        obtain ⟨x, rfl⟩ : ∃ x : SBit H w, (Rk.rk x : ℕ) = r :=
          ⟨Rk.unrk ⟨r, hr'⟩, by rw [Rk.rk_unrk]⟩
        rw [rvXR_val (fun c : Fin H => ⟨(ρR c).val, hρv c c.2⟩) ρR (fun _ => rfl)]
        exact (Rk.rk _).isLt
      have e3 := hysl _ hr2
      omega
  have m1 : (filterC (fun r => do
      let c ← divC r (3 * (w + w))
      let c' ← ρR c
      ltC c c') (Gen.rangeC (H * (3 * (w + w)))).val).val.length * (18 * cB Z + 2 * cy + cr + 1)
      ≤ H * (3 * (w + w)) * (18 * cB Z + 2 * cy + cr + 1) := Nat.mul_le_mul_right _ hlen
  rw [rangeC_val', List.length_range] at h5
  have e : H * (3 * (w + w)) * (cB Z + (2 * cB Z + cr + 1) + (18 * cB Z + 2 * cy + cr + 1)) =
      H * (3 * (w + w)) * cB Z + H * (3 * (w + w)) * (2 * cB Z + cr + 1) +
        H * (3 * (w + w)) * (18 * cB Z + 2 * cy + cr + 1) := by ring
  rw [rangeC_val'] at hmem m1 h7 ⊢
  omega

/-- **The counted coherent reversal** (`RRev.revG`): the controlled swaps of the exchanged
pairs, controlled by the wire `cw`. -/
def revGR (H w : ℕ) (yR : ℕ → ℕ → ℕ → Cnt ℕ) (ρR : ℕ → Cnt ℕ) (cw : ℕ) :
    Cnt (List (Gate ℕ)) := do
  let ps ← pairsGR H w yR ρR
  Node.cswapLRL cw ps

/-- **The coherent reversal relabelled by `f`.** -/
theorem revGR_val (f : ι → ℕ) (y : Fin H → Fin 3 → Fin (w + w) → ι) (ρ : Fin H → Fin H)
    (cw : ι) (yR : ℕ → ℕ → ℕ → Cnt ℕ) (ρR : ℕ → Cnt ℕ)
    (hy : ∀ (c : Fin H) (d : Fin 3) (β : Fin (w + w)), (yR c d β).val = f (y c d β))
    (hρ : ∀ c : Fin H, (ρR c).val = ρ c) :
    (revGR H w yR ρR (f cw)).val = (Graded.Level.RRev.revG y ρ cw).map (Gate.map f) := by
  simp only [revGR, val_bind]
  rw [pairsGR_val f y ρ yR ρR hy hρ, Node.cswapLRL_val]
  rfl

lemma length_revGR_le (H w : ℕ) (yR : ℕ → ℕ → ℕ → Cnt ℕ) (ρR : ℕ → Cnt ℕ) (cw : ℕ) :
    (revGR H w yR ρR cw).val.length ≤ 3 * (H * (3 * (w + w))) := by
  simp only [revGR, val_bind, Node.length_cswapLRL]
  have := length_pairsGR_le H w yR ρR
  omega

/-- The cost of the coherent reversal. -/
theorem revGR_cost_le {Z : ℕ} (H w : ℕ) (yR : ℕ → ℕ → ℕ → Cnt ℕ) (ρR : ℕ → Cnt ℕ) (cw : ℕ)
    {cy cr : ℕ} (hZ : 2 ≤ Z) (hH : H < 2 ^ Z) (h6 : 3 * (w + w) < 2 ^ Z)
    (hN : H * (3 * (w + w)) < 2 ^ Z)
    (hy : ∀ c d β, c < H → d < 3 → β < w + w → (yR c d β).cost ≤ cy)
    (hρ : ∀ c, c < H → (ρR c).cost ≤ cr) (hρv : ∀ c, c < H → (ρR c).val < H) :
    (revGR H w yR ρR cw).cost ≤ 3 * cB Z +
      H * (3 * (w + w)) * (cB Z + (2 * cB Z + cr + 1) + (18 * cB Z + 2 * cy + cr + 1) + 7) := by
  simp only [revGR, cost_bind, Node.cswapLRL_cost]
  have h1 := pairsGR_cost_le H w yR ρR hZ hH h6 hN hy hρ hρv
  have h2 := length_pairsGR_le H w yR ρR
  have e : H * (3 * (w + w)) * (cB Z + (2 * cB Z + cr + 1) + (18 * cB Z + 2 * cy + cr + 1) + 7) =
      H * (3 * (w + w)) * (cB Z + (2 * cB Z + cr + 1) + (18 * cB Z + 2 * cy + cr + 1)) +
        7 * (H * (3 * (w + w))) := by ring
  omega

end Slots

/-! ### The bundles of the colours -/

section Bundle

variable {H B s : ℕ}

/-- **The counted triple of element `b` of the bundle of colour `i`** (`RRev.trG`): `B i + b`. -/
def trGR (B i b : ℕ) : Cnt ℕ := do
  let t ← mulC B i
  addN t b

/-- **The counted colour of a triple** (`RRev.colG`): `⌊c / B⌋`. -/
def colGR (B c : ℕ) : Cnt ℕ := divC c B

/-- **The counted element of a triple in its bundle** (`RRev.eltG`): `c mod B`. -/
def eltGR (B c : ℕ) : Cnt ℕ := modC c B

/-- **The counted reversal of the bundles** (`RRev.revTG`): `B (s − (⌊c / B⌋ + 1)) + c mod B`. -/
def revTGR (B s c : ℕ) : Cnt ℕ := do
  let i ← colGR B c
  let b ← eltGR B c
  let i₁ ← addN i 1
  let i' ← subC s i₁
  trGR B i' b

theorem trGR_val (hH : H = B * s) (i : Fin s) (b : Fin B) :
    (trGR B i b).val = (Graded.Level.RRev.trG hH i b : ℕ) := rfl

theorem colGR_val (hH : H = B * s) (c : Fin H) :
    (colGR B c).val = (Graded.Level.RRev.colG hH c : ℕ) := rfl

theorem eltGR_val (hH : H = B * s) (c : Fin H) :
    (eltGR B c).val = (Graded.Level.RRev.eltG hH c : ℕ) := rfl

theorem revTGR_val (hH : H = B * s) (c : Fin H) :
    (revTGR B s c).val = (Graded.Level.RRev.revTG hH c : ℕ) := by
  simp only [revTGR, trGR, colGR, eltGR, val_bind, divC_val, modC_val, addN_val, subC_val,
    mulC_val, Graded.Level.RRev.revTG, Graded.Level.RRev.trG, Graded.Level.RRev.colG,
    Graded.Level.RRev.eltG, Fin.val_rev]

theorem trGR_cost_le {Z : ℕ} (B i b : ℕ) (hB : B < 2 ^ Z) (hi : i < 2 ^ Z) (hb : b < 2 ^ Z)
    (hBi : B * i < 2 ^ Z) : (trGR B i b).cost ≤ 2 * cB Z := by
  simp only [trGR, cost_bind, mulC_cost, mulC_val, addN_cost]
  have := cN_le_cB hB hi
  have := cN_le_cB hBi hb
  omega

theorem colGR_cost_le {Z : ℕ} (B c : ℕ) (hB : B < 2 ^ Z) (hc : c < 2 ^ Z) :
    (colGR B c).cost ≤ cB Z := cN_le_cB hc hB

theorem eltGR_cost_le {Z : ℕ} (B c : ℕ) (hB : B < 2 ^ Z) (hc : c < 2 ^ Z) :
    (eltGR B c).cost ≤ cB Z := cN_le_cB hc hB

/-- The cost of the counted reversal of the bundles on a triple `c < H = B s < 2^Z`. -/
theorem revTGR_cost_le {Z : ℕ} (hH : H = B * s) (c : ℕ) (hc : c < H) (hHZ : H < 2 ^ Z) :
    (revTGR B s c).cost ≤ 6 * cB Z := by
  subst hH
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hc
    · exact h
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hc
    · exact h
  have hBZ : B < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hs) hHZ
  have hsZ : s < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hB) hHZ
  have hcZ : c < 2 ^ Z := lt_trans hc hHZ
  have hcs : c / B < s := Nat.div_lt_of_lt_mul hc
  have hcB : c / B ≤ c := Nat.div_le_self c B
  simp only [revTGR, trGR, colGR, eltGR, cost_bind, divC_cost, divC_val, modC_cost, modC_val,
    addN_cost, addN_val, subC_cost, subC_val, mulC_cost, mulC_val]
  have h1 := cN_le_cB hcZ hBZ
  have h2 := cN_le_cB hcZ hBZ
  have h3 := cN_le_cB (lt_of_le_of_lt hcB hcZ) (show 1 < 2 ^ Z by omega)
  have h4 := cN_le_cB hsZ (show c / B + 1 < 2 ^ Z from lt_of_le_of_lt (Nat.succ_le_of_lt hcs) hsZ)
  have hle : s - (c / B + 1) < s := Nat.sub_lt hs (Nat.succ_pos _)
  have hBi : B * (s - (c / B + 1)) < 2 ^ Z :=
    lt_trans (Nat.mul_lt_mul_of_pos_left hle hB) hHZ
  have h5 := cN_le_cB hBZ (show s - (c / B + 1) < 2 ^ Z from lt_of_le_of_lt (Nat.sub_le _ _) hsZ)
  have h6 := cN_le_cB hBi (show c % B < 2 ^ Z by
    have := Nat.mod_lt c hB
    omega)
  omega

end Bundle

end RRev

end Level

end Gen

end Graded
