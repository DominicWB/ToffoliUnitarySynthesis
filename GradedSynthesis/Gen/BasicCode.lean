import GradedSynthesis.Gen.BasicReg
import GradedSynthesis.Parity.Code
import GradedSynthesis.Sec2.Words

/-!
# Counted enumerations: the square parity code and the colours (Theorem 2.2)

Lists of indices of the construction are generated as the lists of their ranks (`Rk`), in the
same order:

* `Parity.encListR q`: the ranks of the encoded resources `Parity.encList q` of the square
  parity code of Section 6.3 (members row-major, row sums, column sums), indexed by
  `Parity.Enc q = (Fin q × Fin q) ⊕ (Fin q ⊕ Fin q)`;
* `Sec2.colListR h`: the ranks of the colours `Sec2.colList h` of Lemma 4.1, from the highest
  binary value to the lowest. The rank of a colour `t : Fin h → Bool` is its binary value
  `Sec2.cval t` (`Sec2.rk_col`), so the ranks are `2^h − 1, …, 1, 0`.
-/

namespace Graded

namespace Gen

open Exec

/-! ### The square parity code -/

namespace Parity

section Enc

/-- **The counted ranks of the encoded resources** (`Parity.encList q`): the members `(i, j)`
(rank `j + q i`) row by row, the row sums (rank `q² + i`) and the column sums
(rank `q² + q + j`). -/
def encListR (q : ℕ) : Cnt (List ℕ) := do
  let qq ← mulC q q
  let mem ← forFlatC q fun i => do
    let qi ← mulC q i
    forC q fun j => addN j qi
  let rows ← forC q fun i => addN qq i
  let cols ← forC q fun j => do
    let s ← addN q j
    addN qq s
  let a ← appendC mem rows
  appendC a cols

/-- **The ranks of the encoded resources**, in the order of `Parity.encList`. -/
theorem encListR_val (q : ℕ) :
    (encListR q).val = (Parity.encList q).map fun k => (Rk.rk k : ℕ) := by
  simp only [encListR, val_bind, mulC_val, forFlatC_val, forC_val, addN_val, appendC_val,
    Parity.encList, List.map_append, List.map_flatMap, List.map_map]
  rfl

lemma length_encListR (q : ℕ) : (encListR q).val.length = q * q + 2 * q := by
  rw [encListR_val, List.length_map, Parity.length_encList]

/-- **The cost of the ranks of the encoded resources**, for `q² + 2q < 2^Z`. -/
theorem encListR_cost_le {Z : ℕ} (q : ℕ) (hZ : q * q + 2 * q < 2 ^ Z) :
    (encListR q).cost ≤ (q + 1) * (q + 1) * (7 * cB Z + 4) := by
  have hq : q < 2 ^ Z := by nlinarith
  have hqq : q * q < 2 ^ Z := by omega
  have hmem := forFlatC_cost_le (Z := Z) (B := cB Z + q * (2 * cB Z + 1) + q + 1) q
    (fun i => do
      let qi ← mulC q i
      forC q fun j => addN j qi) hq fun i hi => by
        have h1 : cN q i ≤ cB Z := cN_le_cB hq (by omega)
        have h2 := forC_cost_le (Z := Z) (B := cB Z) q (fun j => addN j (q * i)) hq
          fun j hj => by
            simp only [addN_cost]
            exact cN_le_cB (by omega) (by nlinarith)
        simp only [cost_bind, mulC_cost, mulC_val, val_bind, length_forC_val]
        calc cN q i + (forC q fun j => addN j (q * i)).cost + (q + 1) ≤
              cB Z + q * (cB Z + cB Z + 1) + (q + 1) := by omega
          _ = cB Z + q * (2 * cB Z + 1) + q + 1 := by ring
  have hrows := forC_cost_le (Z := Z) (B := cB Z) q (fun i => addN (q * q) i) hq fun i hi => by
    simp only [addN_cost]
    exact cN_le_cB hqq (by omega)
  have hcols := forC_cost_le (Z := Z) (B := 2 * cB Z) q
    (fun j => do
      let s ← addN q j
      addN (q * q) s) hq fun j hj => by
      simp only [cost_bind, addN_cost, addN_val]
      have h1 : cN q j ≤ cB Z := cN_le_cB hq (by omega)
      have h2 : cN (q * q) (q + j) ≤ cB Z := cN_le_cB hqq (by omega)
      omega
  have hlm : (forFlatC q fun i => do
      let qi ← mulC q i
      forC q fun j => addN j qi).val.length = q * q := by
    rw [forFlatC_val, List.length_flatMap]
    simp only [val_bind, mulC_val, length_forC_val, List.map_const', List.length_finRange,
      List.sum_replicate, smul_eq_mul]
  have h0 : cN q q ≤ cB Z := cN_le_cB hq hq
  simp only [encListR, cost_bind, mulC_cost, mulC_val, appendC_cost, appendC_val,
    List.length_append, length_forC_val, hlm]
  nlinarith

end Enc

end Parity

/-! ### The colours -/

namespace Sec2

section Col

/-- The rank of a colour is its binary value. -/
lemma rk_col {h : ℕ} (t : Sec2.Col h) :
    ((Rk.rk t : Fin (Rk.card (Sec2.Col h))) : ℕ) = Sec2.cval t := by
  rw [Rk.rk_fun, Sec2.cval]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Rk.rk_bool]
  split_ifs <;> simp

/-- **The counted ranks of the colours** (`Sec2.colList h`), by the same recursion: the colours
with top bit one (rank `2^h + r`), then those with top bit zero (rank `r`). -/
def colListR : ℕ → Cnt (List ℕ)
  | 0 => litC [0]
  | h + 1 => do
    let l ← colListR h
    let p ← pow2C h
    let l₁ ← mapC (fun r => addN p r) l
    let l₀ ← litC l
    appendC l₁ l₀

/-- **The ranks of the colours**, in the order of `Sec2.colList`. -/
theorem colListR_val : ∀ h : ℕ,
    (colListR h).val = (Sec2.colList h).map fun t => (Rk.rk t : ℕ)
  | 0 => by
    simp only [colListR, litC_val, Sec2.colList, List.map_cons, List.map_nil, rk_col]
    simp [Sec2.cval]
  | h + 1 => by
    simp only [colListR, val_bind, mapC_val, addN_val, litC_val, appendC_val, pow2C_val,
      colListR_val h, Sec2.colList, List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, rk_col, Sec2.cval_csnoc, if_true]
      ring
    · refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, rk_col, Sec2.cval_csnoc]
      simp

lemma length_colListR (h : ℕ) : (colListR h).val.length = 2 ^ h := by
  rw [colListR_val, List.length_map]
  have := congrArg List.length (Sec2.colList_cval h)
  rw [List.length_map, List.length_reverse, List.length_range] at this
  exact this

lemma mem_colListR_lt {h r : ℕ} (hr : r ∈ (colListR h).val) : r < 2 ^ h := by
  rw [colListR_val] at hr
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hr
  have h1 := (Rk.rk t : Fin (Rk.card (Sec2.Col h))).isLt
  have e : Rk.card (Sec2.Col h) = 2 ^ h := by simp
  omega

/-- **The cost of the ranks of the colours**, for `h ≤ Z`. -/
theorem colListR_cost_le {Z : ℕ} : ∀ h : ℕ, h ≤ Z →
    (colListR h).cost ≤ 2 ^ (h + 1) * (cB Z + 3) + h * h * cB Z + h + 1
  | 0, _ => by simp [colListR]
  | h + 1, hZ => by
    have ih := colListR_cost_le (Z := Z) h (by omega)
    have hp := pow2C_cost_le h
    have hcB : cB (h + 1) ≤ cB Z := cB_mono hZ
    have hlen := length_colListR h
    have hmap := mapC_cost_le (fun r => addN (2 ^ h) r) (colListR h).val (B := cB Z)
      fun r hr => by
        simp only [addN_cost]
        have h1 : 2 ^ h < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
        exact cN_le_cB h1 ((mem_colListR_lt hr).trans h1)
    rw [hlen] at hmap
    simp only [colListR, cost_bind, pow2C_val, litC_cost, appendC_cost, mapC_val,
      List.length_map, hlen]
    have hm : h * cB (h + 1) ≤ h * cB Z := Nat.mul_le_mul_left _ hcB
    have e1 : 2 ^ (h + 1 + 1) = 2 * 2 ^ (h + 1) := by ring
    have e2 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    rw [e1, e2]
    rw [e2] at ih
    nlinarith [Nat.zero_le (2 ^ h * cB Z), Nat.zero_le (h * cB Z)]

end Col

end Sec2

end Gen

end Graded
