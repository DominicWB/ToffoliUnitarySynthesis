import GradedSynthesis.Gen.BankBase
import GradedSynthesis.Bank.Benes

/-!
# Counted generation of the switch network of Lemma C.1

The rearrangeable network `Bank.net k` on the `2^k` positions `Fin k → Bool` (Lemma C.1
and its proof) is a list of switches `(index, position, position)`: an input layer of pair switches
(`Bank.layer SwI.inp`), the networks of the two halves (side bit `false`, then `true`), and an
output layer (`Bank.layer SwI.out`). Its generator works on ranks:

* a position `x : Fin k → Bool` is numbered by `Rk.rk x = Σᵢ xᵢ 2^i`; the position `pr v c` of
  side bit `c` in pair `v` has rank `c + 2 rk v` (`rk_pr`, counted `prR`);
* a switch `s : SwI k` is numbered by `Rk.rk s`; the switch indices of level `k + 1` are, in
  increasing rank, the `2^k` input switches, the `k 2^k` switches of each half, and the `2^k`
  output switches (`rk_inp`, `rk_top`, `rk_bot`, `rk_out`; `card_rk_SwI : |SwI k| = k 2^k`).

For numberings `fs` of the switch indices and `fp` of the positions, computed by counted
families `sR`, `pR` on the ranks, `netR k sR pR` computes the list `net k` relabelled by
`(fs, fp, fp)` (**`netR_val`**), with `k 2^k` entries (`length_netR`), and costs at most
`k 2^k (c_s + 2 c_p + 6 (k + 1)(cB Z + 1))` for `2k ≤ Z` (**`netR_cost_le`**). The same holds for
one layer (`layerR_val`, `layerR_cost_le`). `tabE_SwI` splits the table of a function on the
switches of level `k + 1` along the four parts.
-/

namespace Graded

namespace Gen

namespace Bank

open Exec Graded.Bank

/-! ### Ranks of positions and switches -/

/-- The rank of the position `pr v c`: `c + 2 rk v`. -/
lemma rk_pr {k : ℕ} (v : Fin k → Bool) (c : Bool) :
    ((Rk.rk (pr v c) : Fin (Rk.card (Fin (k + 1) → Bool))) : ℕ) =
      (if c then 1 else 0) + 2 * (Rk.rk v : ℕ) :=
  rk_cons_bool c v

/-- **The counted rank of a position** `pr v c` from the rank of `v`. -/
def prR (r : ℕ) (c : Bool) : Cnt ℕ := do
  let s ← mulC 2 r
  if c then addN s 1 else pure s

lemma prR_val (r : ℕ) (c : Bool) : (prR r c).val = (if c then 1 else 0) + 2 * r := by
  cases c <;> simp [prR, add_comm]

lemma prR_val_rk {k : ℕ} (v : Fin k → Bool) (c : Bool) :
    (prR (Rk.rk v) c).val = (Rk.rk (pr v c) : ℕ) := by
  rw [prR_val, rk_pr]

lemma prR_cost_le {r Z : ℕ} (c : Bool) (h2 : 2 < 2 ^ Z) (h : 2 * r + 1 < 2 ^ Z) :
    (prR r c).cost ≤ 2 * cB Z := by
  have h1 : cN 2 r ≤ cB Z := cN_le_cB h2 (by omega)
  have h3 : cN (2 * r) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  cases c <;> simp only [prR, cost_bind, mulC_cost, mulC_val, addN_cost, cost_pure, if_true,
    Bool.false_eq_true, if_false] <;> omega

/-- The number of switches of level `k`: `k 2^k`. -/
lemma card_rk_SwI : ∀ k : ℕ, Rk.card (SwI k) = k * 2 ^ k
  | 0 => rfl
  | k + 1 => by
    show 2 ^ k + ((Rk.card (SwI k) + Rk.card (SwI k)) + 2 ^ k) = _
    rw [card_rk_SwI k]
    ring

lemma rk_inp {k : ℕ} (v : Fin k → Bool) :
    ((Rk.rk (SwI.inp v : SwI (k + 1)) : Fin (Rk.card (SwI (k + 1)))) : ℕ) = Rk.rk v := rfl

lemma rk_top {k : ℕ} (s : SwI k) :
    ((Rk.rk (SwI.top s : SwI (k + 1)) : Fin (Rk.card (SwI (k + 1)))) : ℕ) = 2 ^ k + Rk.rk s :=
  rfl

lemma rk_bot {k : ℕ} (s : SwI k) :
    ((Rk.rk (SwI.bot s : SwI (k + 1)) : Fin (Rk.card (SwI (k + 1)))) : ℕ) =
      2 ^ k + k * 2 ^ k + Rk.rk s := by
  show 2 ^ k + (Rk.card (SwI k) + Rk.rk s) = _
  linarith [card_rk_SwI k]

lemma rk_out {k : ℕ} (v : Fin k → Bool) :
    ((Rk.rk (SwI.out v : SwI (k + 1)) : Fin (Rk.card (SwI (k + 1)))) : ℕ) =
      2 ^ k + k * 2 ^ k + k * 2 ^ k + Rk.rk v := by
  show 2 ^ k + ((Rk.card (SwI k) + Rk.card (SwI k)) + Rk.rk v) = _
  linarith [card_rk_SwI k]

lemma rk_SwI_lt {k : ℕ} (s : SwI k) :
    ((Rk.rk s : Fin (Rk.card (SwI k))) : ℕ) < k * 2 ^ k := by
  exact lt_of_lt_of_eq (Rk.rk s).isLt (card_rk_SwI k)

lemma rk_pos_lt {k : ℕ} (v : Fin k → Bool) :
    ((Rk.rk v : Fin (Rk.card (Fin k → Bool))) : ℕ) < 2 ^ k :=
  rk_bits_lt v

/-- **The table of a function on the switches of level `k + 1`**: input switches, the two
halves, output switches. -/
lemma tabE_SwI {β : Type} (k : ℕ) (g : SwI (k + 1) → β) :
    tabE (SwI (k + 1)) g = tabE (Fin k → Bool) (fun v => g (SwI.inp v)) ++
      ((tabE (SwI k) (fun s => g (SwI.top s)) ++ tabE (SwI k) (fun s => g (SwI.bot s))) ++
        tabE (Fin k → Bool) (fun v => g (SwI.out v))) := by
  show tabE ((Fin k → Bool) ⊕ (SwI k ⊕ SwI k) ⊕ (Fin k → Bool)) g = _
  rw [tabE_sum, tabE_sum, tabE_sum]
  rfl

/-- The ranks of the positions along their enumeration are `0, …, 2^k − 1`. -/
lemma map_rk_elems (k : ℕ) :
    (Enum.elems : List (Fin k → Bool)).map (fun v => (Rk.rk v : ℕ)) = List.range (2 ^ k) := by
  rw [Enum.elems_eq, RkOrd.ranks]
  rfl

/-! ### One layer -/

/-- **The counted layer** `Bank.layer sid`: for every pair `v` (in increasing rank) the switch
`sidR (rk v)` on the positions of ranks `2 rk v` and `2 rk v + 1`. -/
def layerR (k : ℕ) (sidR pR : ℕ → Cnt ℕ) : Cnt (List (ℕ × ℕ × ℕ)) := do
  let n ← pow2C k
  let rs ← Gen.rangeC n
  mapC (fun r => do
    let a ← sidR r
    let r₀ ← mulC 2 r
    let r₁ ← addN r₀ 1
    let x ← pR r₀
    let y ← pR r₁
    pure (a, x, y)) rs

/-- **The layer relabelled**: by `fs` on the switch indices and `fp` on the positions. -/
theorem layerR_val {κ : Type*} (k : ℕ) (sid : (Fin k → Bool) → κ) (fs : κ → ℕ)
    (fp : (Fin (k + 1) → Bool) → ℕ) (sidR pR : ℕ → Cnt ℕ)
    (hs : ∀ v : Fin k → Bool, (sidR (Rk.rk v)).val = fs (sid v))
    (hp : ∀ x : Fin (k + 1) → Bool, (pR (Rk.rk x)).val = fp x) :
    (layerR k sidR pR).val = (layer sid).map fun s => (fs s.1, fp s.2.1, fp s.2.2) := by
  simp only [layerR, val_bind, mapC_val, pow2C_val, rangeC_val', layer, List.map_map]
  rw [← map_rk_elems, List.map_map]
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp_apply, mulC_val, addN_val, val_pure]
  have h0 := hp (pr v false)
  have h1 := hp (pr v true)
  rw [rk_pr] at h0 h1
  simp only [Bool.false_eq_true, if_false, zero_add, if_true] at h0 h1
  rw [hs v, h0, add_comm, h1]

lemma length_layerR (k : ℕ) (sidR pR : ℕ → Cnt ℕ) : (layerR k sidR pR).val.length = 2 ^ k := by
  simp [layerR, rangeC_val', pow2C_val]

/-- **The cost of a counted layer**: with switch families of cost at most `cs` on ranks
`< 2^k` and position families of cost at most `cp` on ranks `< 2^{k+1}`, for `k + 2 ≤ Z`. -/
theorem layerR_cost_le {Z : ℕ} (k : ℕ) (sidR pR : ℕ → Cnt ℕ) (cs cp : ℕ) (hZ : k + 2 ≤ Z)
    (hs : ∀ r, r < 2 ^ k → (sidR r).cost ≤ cs) (hp : ∀ r, r < 2 ^ (k + 1) → (pR r).cost ≤ cp) :
    (layerR k sidR pR).cost ≤ 2 ^ k * (cs + 2 * cp + 4 * cB Z + 1) := by
  have hk1 : 2 ^ (k + 2) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  have e4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have hP1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hk : 2 ^ k < 2 ^ Z := by omega
  have hkk : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hcB : cB (k + 1) ≤ cB Z := cB_mono (by omega)
  simp only [layerR, cost_bind, pow2C_val, rangeC_val']
  have hpow := pow2C_cost_le k
  have hrange := rangeC_cost_le' hk
  have hmap := mapC_cost_le (fun r => do
      let a ← sidR r
      let r₀ ← mulC 2 r
      let r₁ ← addN r₀ 1
      let x ← pR r₀
      let y ← pR r₁
      pure (a, x, y) : ℕ → Cnt (ℕ × ℕ × ℕ)) (Gen.rangeC (2 ^ k)).val
      (B := cs + 2 * cp + 2 * cB Z) (fun r hr => by
        rw [rangeC_val', List.mem_range] at hr
        have hr2 : 2 * r + 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
        have e1 : cN 2 r ≤ cB Z := cN_le_cB (by omega) (by omega)
        have e2 : cN (2 * r) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
        have e3 := hs r hr
        have e4 := hp (2 * r) (by omega)
        have e5 := hp (2 * r + 1) hr2
        simp only [cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, cost_pure]
        omega)
  rw [rangeC_val', List.length_range] at hmap
  have : k * cB (k + 1) ≤ 2 ^ k * cB Z := Nat.mul_le_mul hkk hcB
  linarith

/-! ### The network -/

/-- **The counted network** `Bank.net k`, by the recursion of the network: input layer, the
half of side `false` (switch ranks shifted by `2^k`, position ranks doubled), the half of side
`true` (switch ranks shifted by `2^k + k 2^k`, position ranks doubled plus one), output layer
(switch ranks shifted by `2^k + 2k 2^k`). -/
def netR : ℕ → (ℕ → Cnt ℕ) → (ℕ → Cnt ℕ) → Cnt (List (ℕ × ℕ × ℕ))
  | 0, _, _ => pure []
  | k + 1, sR, pR => do
    let n ← pow2C k
    let c ← mulC k n
    let o₁ ← addN n c
    let o₂ ← addN o₁ c
    let l₁ ← layerR k sR pR
    let l₂ ← netR k (fun r => do let s ← addN n r; sR s) (fun r => do let s ← mulC 2 r; pR s)
    let l₃ ← netR k (fun r => do let s ← addN o₁ r; sR s)
      (fun r => do let s ← mulC 2 r; let s' ← addN s 1; pR s')
    let l₄ ← layerR k (fun r => do let s ← addN o₂ r; sR s) pR
    let a ← appendC l₁ l₂
    let b ← appendC a l₃
    appendC b l₄

/-- **The network relabelled**: by `fs` on the switch indices and `fp` on the positions,
computed by the counted families `sR`, `pR` on the ranks. -/
theorem netR_val : ∀ (k : ℕ) (fs : SwI k → ℕ) (fp : (Fin k → Bool) → ℕ) (sR pR : ℕ → Cnt ℕ),
    (∀ s : SwI k, (sR (Rk.rk s)).val = fs s) →
    (∀ x : Fin k → Bool, (pR (Rk.rk x)).val = fp x) →
    (netR k sR pR).val = (net k).map fun s => (fs s.1, fp s.2.1, fp s.2.2)
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, fs, fp, sR, pR, hs, hp => by
    simp only [netR, val_bind, appendC_val, pow2C_val, mulC_val, addN_val]
    simp only [net, List.map_append, List.map_map]
    congr 1
    congr 1
    congr 1
    · exact layerR_val k SwI.inp fs fp sR pR (fun v => hs (SwI.inp v)) hp
    · rw [netR_val k (fun s => fs (SwI.top s)) (fun x => fp (pr x false)) _ _ (fun s => ?_)
        (fun x => ?_)]
      · rfl
      · simp only [val_bind, addN_val]
        rw [← rk_top]
        exact hs _
      · simp only [val_bind, mulC_val]
        have := hp (pr x false)
        rw [rk_pr] at this
        simpa using this
    · rw [netR_val k (fun s => fs (SwI.bot s)) (fun x => fp (pr x true)) _ _ (fun s => ?_)
        (fun x => ?_)]
      · rfl
      · simp only [val_bind, addN_val]
        rw [← rk_bot]
        exact hs _
      · simp only [val_bind, mulC_val, addN_val]
        have := hp (pr x true)
        rw [rk_pr, if_pos rfl, add_comm] at this
        exact this
    · refine layerR_val k SwI.out fs fp _ pR (fun v => ?_) hp
      simp only [val_bind, addN_val]
      rw [← rk_out]
      exact hs _

lemma length_netR : ∀ (k : ℕ) (sR pR : ℕ → Cnt ℕ), (netR k sR pR).val.length = k * 2 ^ k
  | 0, _, _ => rfl
  | k + 1, sR, pR => by
    simp only [netR, val_bind, appendC_val, List.length_append, length_layerR, length_netR k]
    ring

/-- **The cost of the counted network**: with switch families of cost at most `cs` on ranks
`< k 2^k` and position families of cost at most `cp` on ranks `< 2^k`, for `2k ≤ Z`, at most
`k 2^k (cs + 2 cp + 6 (k + 1)(cB Z + 1))`. -/
theorem netR_cost_le {Z : ℕ} : ∀ (k : ℕ) (sR pR : ℕ → Cnt ℕ) (cs cp : ℕ), 2 * k ≤ Z →
    (∀ r, r < k * 2 ^ k → (sR r).cost ≤ cs) → (∀ r, r < 2 ^ k → (pR r).cost ≤ cp) →
    (netR k sR pR).cost ≤ k * 2 ^ k * (cs + 2 * cp + 6 * (k + 1) * (cB Z + 1))
  | 0, _, _, _, _, _, _, _ => by simp [netR]
  | k + 1, sR, pR, cs, cp, hZ, hs, hp => by
    -- sizes: every number handled is at most `(k + 1) 2^{k+1} = 2 k 2^k + 2 · 2^k`
    have hP : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hkP : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have e2k : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hcard : (k + 1) * 2 ^ (k + 1) = 2 * (k * 2 ^ k) + 2 * 2 ^ k := by ring
    have hbig : 2 * (k * 2 ^ k) + 2 * 2 ^ k < 2 ^ Z := by
      have e1 : (k + 1) * 2 ^ (k + 1) < 2 ^ (k + 1) * 2 ^ (k + 1) :=
        Nat.mul_lt_mul_of_pos_right hkP (by positivity)
      have e2 : 2 ^ (k + 1) * 2 ^ (k + 1) ≤ 2 ^ Z := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [hcard] at hs
    rw [e2k] at hp
    have hcB : cB (k + 1) ≤ cB Z := cB_mono (by omega)
    have lt1 : ∀ x, x ≤ 2 * (k * 2 ^ k) + 2 * 2 ^ k → x < 2 ^ Z := fun x hx =>
      lt_of_le_of_lt hx hbig
    have hkle : k ≤ k * 2 ^ k := Nat.le_mul_of_pos_right _ hP
    -- the four parts
    have hL1 := layerR_cost_le (Z := Z) k sR pR cs cp (by omega)
      (fun r hr => hs r (by omega)) (fun r hr => hp r (by rw [e2k] at hr; omega))
    have hL4 := layerR_cost_le (Z := Z) k
      (fun r => do let s ← addN (2 ^ k + k * 2 ^ k + k * 2 ^ k) r; sR s)
      pR (cs + cB Z) cp (by omega)
      (fun r hr => by
        simp only [cost_bind, addN_cost, addN_val]
        have := cN_le_cB (lt1 (2 ^ k + k * 2 ^ k + k * 2 ^ k) (by omega)) (lt1 r (by omega))
        have := hs (2 ^ k + k * 2 ^ k + k * 2 ^ k + r) (by omega)
        omega)
      (fun r hr => hp r (by rw [e2k] at hr; omega))
    have hN1 := netR_cost_le (Z := Z) k (fun r => do let s ← addN (2 ^ k) r; sR s)
      (fun r => do let s ← mulC 2 r; pR s) (cs + cB Z) (cp + cB Z) (by omega)
      (fun r hr => by
        simp only [cost_bind, addN_cost, addN_val]
        have := cN_le_cB (lt1 (2 ^ k) (by omega)) (lt1 r (by omega))
        have := hs (2 ^ k + r) (by omega)
        omega)
      (fun r hr => by
        simp only [cost_bind, mulC_cost, mulC_val]
        have := cN_le_cB (lt1 2 (by omega)) (lt1 r (by omega))
        have := hp (2 * r) (by omega)
        omega)
    have hN2 := netR_cost_le (Z := Z) k (fun r => do let s ← addN (2 ^ k + k * 2 ^ k) r; sR s)
      (fun r => do let s ← mulC 2 r; let s' ← addN s 1; pR s') (cs + cB Z) (cp + 2 * cB Z)
      (by omega)
      (fun r hr => by
        simp only [cost_bind, addN_cost, addN_val]
        have := cN_le_cB (lt1 (2 ^ k + k * 2 ^ k) (by omega)) (lt1 r (by omega))
        have := hs (2 ^ k + k * 2 ^ k + r) (by omega)
        omega)
      (fun r hr => by
        simp only [cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
        have := cN_le_cB (lt1 2 (by omega)) (lt1 r (by omega))
        have := cN_le_cB (lt1 (2 * r) (by omega)) (lt1 1 (by omega))
        have := hp (2 * r + 1) (by omega)
        omega)
    -- the offsets
    have hpow := pow2C_cost_le k
    have c1 : cN k (2 ^ k) ≤ cB Z := cN_le_cB (lt1 k (by omega)) (lt1 (2 ^ k) (by omega))
    have c2 : cN (2 ^ k) (k * 2 ^ k) ≤ cB Z :=
      cN_le_cB (lt1 (2 ^ k) (by omega)) (lt1 (k * 2 ^ k) (by omega))
    have c3 : cN (2 ^ k + k * 2 ^ k) (k * 2 ^ k) ≤ cB Z :=
      cN_le_cB (lt1 _ (by omega)) (lt1 (k * 2 ^ k) (by omega))
    have hpow' : k * cB (k + 1) ≤ k * cB Z := Nat.mul_le_mul_left _ hcB
    simp only [netR, cost_bind, pow2C_val, mulC_cost, mulC_val, addN_cost, addN_val, appendC_cost,
      appendC_val, List.length_append, length_layerR, length_netR]
    -- collect the bounds
    have htot := add_le_add (add_le_add (add_le_add hL1 hN1) hN2) hL4
    rw [e2k, show (k + 1 + 1) = k + 2 by ring]
    generalize 2 ^ k = P at *
    generalize cB Z = B at *
    have hkPB : k * B ≤ k * P * B := by
      have := Nat.mul_le_mul_left (k * B) hP
      linarith
    have hPB : B ≤ P * B := by nlinarith
    nlinarith [hkPB, hPB, hP, htot, hpow, hpow', c1, c2, c3]

end Bank

end Gen

end Graded
