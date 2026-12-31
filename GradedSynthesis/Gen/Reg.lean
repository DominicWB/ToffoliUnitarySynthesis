import GradedSynthesis.Gen.Core
import GradedSynthesis.Semantics.Decoder
import GradedSynthesis.Semantics.RegGates

/-!
# Counted generation of the basic gate lists (Theorem 2.2)

The generator of the circuit description works on **wire numbers**: a wire of an abstract wire
type is represented by a natural number, and a family of wires `x : A → ι` by a counted function
`xR : ℕ → Cnt ℕ` on the ranks of `A` (`Rk`). A gate list `G x …` of the construction is generated
by a counted function `GR xR …` whose value is **the gate list relabelled by any numbering `f`
computed by the counted families**:

  `(∀ a, (xR (rk a)).val = f (x a)) → (GR xR …).val = (G x …).map (Gate.map f)`.

This is how every generator of `Gen/` is stated (`*_val`); the cost lemmas (`*_cost_le`) bound
the charge from bounds on the charges of the families. This file treats

* `allBitsC m`: the ranks of the bit strings `allBits m` in their order (`allBitsC_val`);
* `decoderR`: the one-hot decoder `Circ.decoder` (`decoderR_val`, `decoderR_cost_le`);
* `cxRegR`, `xRegR`, `zRegR`: the register gates `Circ.cxReg`, `Circ.xReg`, `Circ.zReg`.
-/

namespace Graded

namespace Gen

open Exec

/-! ### Ranks of bit strings -/

lemma rk_cons_bool {n : ℕ} (b : Bool) (a : Bits (Fin n)) :
    ((Rk.rk (Fin.cons b a : Bits (Fin (n + 1))) : Fin (Rk.card (Bits (Fin (n + 1))))) : ℕ) =
      (if b then 1 else 0) + 2 * (Rk.rk a : ℕ) := by
  rw [RkOrd.rk_cons, Rk.rk_bool]
  rfl

lemma rk_bits_lt {n : ℕ} (a : Bits (Fin n)) :
    ((Rk.rk a : Fin (Rk.card (Bits (Fin n)))) : ℕ) < 2 ^ n := by
  have h := (Rk.rk a : Fin (Rk.card (Bits (Fin n)))).isLt
  have e : Rk.card (Bits (Fin n)) = 2 ^ n := by simp
  omega

lemma rk_bits_zero (a : Bits (Fin 0)) :
    ((Rk.rk a : Fin (Rk.card (Bits (Fin 0)))) : ℕ) = 0 := by
  have := rk_bits_lt a
  simp only [pow_zero] at this
  omega

/-- **The ranks of `allBits m`**, in its order: `r ↦ 2r` on the first half, `r ↦ 2r + 1` on the
second. -/
def allBitsC : ℕ → Cnt (List ℕ)
  | 0 => do tick 1; pure [0]
  | m + 1 => do
    let l ← allBitsC m
    let l₀ ← mapC (fun r => mulC 2 r) l
    let l₁ ← mapC (fun r => do let s ← mulC 2 r; addN s 1) l
    appendC l₀ l₁

lemma allBitsC_val : ∀ m : ℕ,
    (allBitsC m).val = (allBits m).map fun a => ((Rk.rk a : Fin (Rk.card (Bits (Fin m)))) : ℕ)
  | 0 => by
    simp only [allBitsC, val_bind, val_pure, allBits, List.map_cons, List.map_nil]
    rw [rk_bits_zero]
  | m + 1 => by
    simp only [allBitsC, val_bind, mapC_val, mulC_val, addN_val, appendC_val, allBitsC_val m,
      allBits, List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun a _ => ?_
      simp only [Function.comp_apply, rk_cons_bool]
      simp
    · refine List.map_congr_left fun a _ => ?_
      simp only [Function.comp_apply, rk_cons_bool]
      simp only [if_true]
      ring

lemma length_allBitsC (m : ℕ) : (allBitsC m).val.length = 2 ^ m := by
  rw [allBitsC_val, List.length_map, length_allBits]

lemma mem_allBitsC_lt {m r : ℕ} (h : r ∈ (allBitsC m).val) : r < 2 ^ m := by
  rw [allBitsC_val] at h
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 h
  exact rk_bits_lt a

/-- The cost of `allBitsC m`: at most `2^{m+1} (3 cB (m + 1) + 3)`. -/
lemma allBitsC_cost_le : ∀ m : ℕ, (allBitsC m).cost ≤ 2 ^ (m + 1) * (3 * cB (m + 1) + 3)
  | 0 => by
    simp only [allBitsC, cost_bind, cost_tick, cost_pure]
    have : 1 ≤ cB 1 := by simp [cB]
    omega
  | m + 1 => by
    simp only [allBitsC, cost_bind, appendC_cost, mapC_val, List.length_map]
    have ih := allBitsC_cost_le m
    have hlen := length_allBitsC m
    have hlt : ∀ r ∈ (allBitsC m).val, r < 2 ^ m := fun r hr => mem_allBitsC_lt hr
    have hp1 : 2 ^ m < 2 ^ (m + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hp2 : 2 < 2 ^ (m + 2) := by
      have : 2 ^ 2 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hZ : ∀ r ∈ (allBitsC m).val, cN 2 r ≤ cB (m + 2) := fun r hr =>
      cN_le_cB hp2 ((hlt r hr).trans hp1)
    have hZ' : ∀ r ∈ (allBitsC m).val, cN (2 * r) 1 ≤ cB (m + 2) := fun r hr =>
      cN_le_cB (by have := hlt r hr; rw [pow_succ, pow_succ]; omega) (by omega)
    have h₀ := mapC_cost_le (fun r => mulC 2 r) (allBitsC m).val (B := cB (m + 2))
      fun r hr => by simpa using hZ r hr
    have h₁ := mapC_cost_le (fun r => do let s ← mulC 2 r; addN s 1) (allBitsC m).val
      (B := 2 * cB (m + 2)) fun r hr => by
        simp only [cost_bind, mulC_cost, mulC_val, addN_cost]
        have := hZ r hr
        have := hZ' r hr
        omega
    rw [hlen] at h₀ h₁
    have hm : cB (m + 1) ≤ cB (m + 2) := cB_mono (by omega)
    have e : 2 ^ (m + 1 + 1) = 4 * 2 ^ m := by ring
    have e' : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [e]
    rw [e'] at ih
    have hcost : ((allBitsC m).val.map fun r => 2 * r).length = 2 ^ m := by
      rw [List.length_map, hlen]
    simp only [hlen]
    nlinarith

/-! ### The one-hot decoder -/

section Decoder

variable {ι : Type*}

/-- **The counted one-hot decoder** (`Circ.decoder`), on wire numbers: address wires `xR`,
indicator wires `eR` indexed by the ranks of the addresses. -/
def decoderR : (k : ℕ) → (ℕ → Cnt ℕ) → (ℕ → Cnt ℕ) → Cnt (List (Gate ℕ))
  | 0, _, eR => do
    let w ← eR 0
    pure [Gate.x w]
  | k + 1, xR, eR => do
    let l₁ ← decoderR k (fun i => do let j ← addN i 1; xR j) (fun r => do let s ← mulC 2 r; eR s)
    let bs ← allBitsC k
    let l₂ ← flatMapC (fun r => do
        let s₀ ← mulC 2 r
        let s₁ ← addN s₀ 1
        let a ← eR s₀
        let b ← xR 0
        let c ← eR s₁
        pure [Gate.toffoli a b c, Gate.cnot c a]) bs
    appendC l₁ l₂

/-- **The decoder relabelled by `f`.** -/
theorem decoderR_val (f : ι → ℕ) : ∀ (k : ℕ) (x : Fin k → ι) (e : Bits (Fin k) → ι)
    (xR eR : ℕ → Cnt ℕ), (∀ i : Fin k, (xR i).val = f (x i)) →
    (∀ a : Bits (Fin k), (eR (Rk.rk a : Fin (Rk.card (Bits (Fin k))))).val = f (e a)) →
    (decoderR k xR eR).val = (Circ.decoder k x e).map (Gate.map f)
  | 0, x, e, xR, eR, _, he => by
    simp only [decoderR, val_bind, val_pure, Circ.decoder, List.map_cons, List.map_nil,
      Gate.map]
    have := he (fun i => i.elim0)
    rw [rk_bits_zero] at this
    rw [this]
  | k + 1, x, e, xR, eR, hx, he => by
    simp only [decoderR, val_bind, appendC_val, flatMapC_val, val_pure, Circ.decoder,
      List.map_append, allBitsC_val, List.flatMap_map, mulC_val, addN_val]
    congr 1
    · refine decoderR_val f k (fun i => x i.succ) (fun a => e (Fin.cons false a)) _ _
        (fun i => ?_) (fun a => ?_)
      · simp only [val_bind, addN_val]
        rw [show (i : ℕ) + 1 = (i.succ : Fin (k + 1)) from rfl, hx]
      · simp only [val_bind, mulC_val]
        have := he (Fin.cons false a)
        rw [rk_cons_bool] at this
        simpa using this
    · rw [List.map_flatMap]
      refine List.flatMap_congr fun a _ => ?_
      have h0 := he (Fin.cons false a)
      have h1 := he (Fin.cons true a)
      rw [rk_cons_bool] at h0 h1
      simp only [Bool.false_eq_true, if_false, zero_add, if_true] at h0 h1
      have hx0 := hx 0
      simp only [Fin.val_zero] at hx0
      have h1' : (eR (2 * ↑(Rk.rk a : Fin (Rk.card (Bits (Fin k)))) + 1)).val =
          f (e (Fin.cons true a)) := by rw [add_comm]; exact h1
      simp only [List.map_cons, List.map_nil, Gate.map, h0, hx0, h1']

lemma length_decoder : ∀ (k : ℕ) (x : Fin k → ι) (e : Bits (Fin k) → ι),
    (Circ.decoder k x e).length = 2 ^ (k + 1) - 1
  | 0, _, _ => rfl
  | k + 1, x, e => by
    simp only [Circ.decoder, List.length_append, length_decoder k, List.length_flatMap,
      List.length_cons, List.length_nil]
    rw [List.map_const', List.sum_replicate, length_allBits]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    simp only [smul_eq_mul]
    rw [pow_succ 2 (k + 1)]
    omega

/-- **The cost of the counted decoder**: with address families of cost at most `cx` (on
`i < k`) and indicator families of cost at most `ce` (on ranks `< 2^k`), at most
`2^{k+1} (cx + ce + (k + 1)(8 cB Z + 8))` for `k + 1 ≤ Z`. -/
theorem decoderR_cost_le {Z : ℕ} : ∀ (k : ℕ) (xR eR : ℕ → Cnt ℕ) (cx ce : ℕ), k + 1 ≤ Z →
    (∀ i, i < k → (xR i).cost ≤ cx) → (∀ r, r < 2 ^ k → (eR r).cost ≤ ce) →
    (decoderR k xR eR).cost ≤ 2 ^ (k + 1) * (cx + ce + (k + 1) * (8 * cB Z + 8))
  | 0, xR, eR, cx, ce, _, _, he => by
    simp only [decoderR, cost_bind, cost_pure]
    have := he 0 (by norm_num)
    have : 0 ≤ cx := Nat.zero_le _
    simp only [pow_one, zero_add, one_mul]
    omega
  | k + 1, xR, eR, cx, ce, hZ, hx, he => by
    have hpk : 2 ^ (k + 1) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 4 ≤ 2 ^ Z := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
    have hk1 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    -- the recursive call
    have ih := decoderR_cost_le (Z := Z) k (fun i => do let j ← addN i 1; xR j)
      (fun r => do let s ← mulC 2 r; eR s) (cx + cB Z) (ce + cB Z) (by omega)
      (fun i hi => by
        simp only [cost_bind, addN_cost, addN_val]
        have h1 : cN i 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
        have h2 := hx (i + 1) (by omega)
        omega)
      (fun r hr => by
        simp only [cost_bind, mulC_cost, mulC_val]
        have h1 : cN 2 r ≤ cB Z := cN_le_cB (by omega) (by omega)
        have h2 := he (2 * r) (by rw [pow_succ]; omega)
        omega)
    -- the new layer
    have hbits := allBitsC_cost_le k
    have hcB : cB (k + 1) ≤ cB Z := cB_mono (by omega)
    have hlen := length_allBitsC k
    have hlay : (flatMapC (fun r => do
        let s₀ ← mulC 2 r
        let s₁ ← addN s₀ 1
        let a ← eR s₀
        let b ← xR 0
        let c ← eR s₁
        pure [Gate.toffoli a b c, Gate.cnot c a]) (allBitsC k).val).cost ≤
        2 ^ k * (cx + 2 * ce + 2 * cB Z + 3) := by
      rw [flatMapC_cost]
      have hle : ∀ r ∈ (allBitsC k).val, (fun r => (do
          let s₀ ← mulC 2 r
          let s₁ ← addN s₀ 1
          let a ← eR s₀
          let b ← xR 0
          let c ← eR s₁
          pure [Gate.toffoli a b c, Gate.cnot c a] : Cnt (List (Gate ℕ))).cost +
          ((do
          let s₀ ← mulC 2 r
          let s₁ ← addN s₀ 1
          let a ← eR s₀
          let b ← xR 0
          let c ← eR s₁
          pure [Gate.toffoli a b c, Gate.cnot c a] : Cnt (List (Gate ℕ))).val.length + 1)) r ≤
          cx + 2 * ce + 2 * cB Z + 3 := by
        intro r hr
        have hr' := mem_allBitsC_lt hr
        simp only [cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, cost_pure, val_bind,
          val_pure, List.length_cons, List.length_nil]
        have h1 : cN 2 r ≤ cB Z := cN_le_cB (by omega) (by omega)
        have h2 : cN (2 * r) 1 ≤ cB Z := cN_le_cB (by rw [pow_succ] at hpk; omega) (by omega)
        have h3 := he (2 * r) (by rw [pow_succ]; omega)
        have h4 := he (2 * r + 1) (by rw [pow_succ]; omega)
        have h5 := hx 0 (by omega)
        omega
      have := List.sum_le_card_nsmul _ _ (by
        intro y hy
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
        exact hle r hr)
      simpa [hlen] using this
    have hl₁ : (decoderR k (fun i => do let j ← addN i 1; xR j)
        (fun r => do let s ← mulC 2 r; eR s)).val.length ≤ 2 ^ (k + 1) := by
      rw [decoderR_val id k (fun i : Fin k => ((xR (i + 1)).val)) (fun a => (eR (2 * Rk.rk a)).val)
        _ _ (fun i => by simp) (fun a => by simp)]
      simp only [List.length_map, length_decoder]
      omega
    simp only [decoderR, cost_bind, appendC_cost]
    have e1 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [e1]
    rw [e2] at ih hbits hl₁ ⊢
    have hb2 : 2 * 2 ^ k * (3 * cB (k + 1) + 3) ≤ 2 * 2 ^ k * (3 * cB Z + 3) := by gcongr
    have hP : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    generalize 2 ^ k = P at *
    generalize cB Z = B at *
    nlinarith [Nat.zero_le (P * cx), Nat.zero_le (P * ce), Nat.zero_le (P * B),
      Nat.zero_le (P * k * B), Nat.zero_le (P * k)]

end Decoder

end Gen

end Graded
