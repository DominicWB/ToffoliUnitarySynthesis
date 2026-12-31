import GradedSynthesis.Algo.XNode
import GradedSynthesis.Algo.Poly

/-!
# The executed node test within the charge `tcC` (Section 8)

The executed node test of `Algo/XNode.lean` costs at most the explicit arithmetic `nodeArithX`
plus the charges `Psd.psdCost` of the exact operator-norm tests of the cell targets. At the
exponents and widths of the compiler (a target at the exponent `e = Et l E (h + 1)` of width
`e + 1`, as for every admissible target, `Adm`) this arithmetic is at most the charge `nodeArith`
of `Algo/Compile.lean`, so **the executed test costs at most the charge `tcC` of one draw**
(`nodeTestC_cost_le_tcC`, `nodeTestC_cost_le_tcC_adm`).

The comparison uses the cost model of both: an operation on numbers below `2^Z` costs
`cB Z = 4 (2Z + 1)²` in the executed test and `nodeArith` charges `cQ S = 16 (S + 1)³` per
operation, `S = Et + wT + EW`, with `S ≥ 5 EW = 40 (l + 1)²`:

* the words: every width is at most `wZ ≤ 70 (l + 1)³`, so `12 cB(wZ) ≤ cQ S`, and the
  operation count of a word is at most `3072 t (2^l)³`, `t = tW l`: one word costs at most
  `wordOps l · cQ S` (`word_arith`, with `nodeWordC_cost_le`);
* the products and alignment: all widths are at most `10 S`, `cB(10 S) (S + 1) ≤ 100 cQ S`, at most
  `n³ cQ S` with `n = dim (h + 1)` (`prod_arith`);
* the cells: the test matrices and the Frobenius sums of the `R²` cells, widths at most `10 S`
  (`zH`, `zF`), at most `3 n³ cQ S` (`cell_arith`).
-/

open Matrix
open scoped BigOperators

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

namespace X

open Exec

/-! ### Units of cost -/

lemma cB_mul_le_cQ {Z S : ℕ} (h : Z ≤ 10 * S) : cB Z * (S + 1) ≤ 100 * Psd.cQ S := by
  unfold cB Psd.cQ
  have h1 : 2 * Z + 1 ≤ 20 * (S + 1) := by omega
  calc 4 * (2 * Z + 1) ^ 2 * (S + 1) ≤ 4 * (20 * (S + 1)) ^ 2 * (S + 1) := by gcongr
    _ = 100 * (16 * (S + 1) ^ 3) := by ring

lemma cB_wZ_le {Z S L : ℕ} (hL : 1 ≤ L) (hZ : Z ≤ 70 * L ^ 3) (hS : 40 * L ^ 2 ≤ S) :
    12 * cB Z ≤ Psd.cQ S := by
  unfold cB Psd.cQ
  have hL3 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ hL
  have h1 : 2 * Z + 1 ≤ 141 * L ^ 3 := by omega
  have h2 : 40 * L ^ 2 ≤ S + 1 := by omega
  calc 12 * (4 * (2 * Z + 1) ^ 2) ≤ 12 * (4 * (141 * L ^ 3) ^ 2) := by gcongr
    _ ≤ 16 * (40 * L ^ 2) ^ 3 := by ring_nf; nlinarith [Nat.zero_le (L ^ 6)]
    _ ≤ 16 * (S + 1) ^ 3 := by gcongr

/-! ### Pure arithmetic -/

lemma word_arith (n N t q h C c1 : ℕ) (hn1 : 1 ≤ n) (hnN : n ≤ N) (ht1 : 1 ≤ t) (htN : t ≤ N)
    (hqN : q ≤ N) (hhN : h + 1 ≤ N) (hC : 1 ≤ C) (hc1 : c1 ≤ C) :
    n * (n * ((2 * q + 1) * C + 1) + 1) + (8 * t + 1) * (n * (n * (8 * n * C + 1) + 1) +
      n * (n * (2 * C + 1) + 1) + (2 * C + 2 * t * ((3 * q + 2) * C + 1)) +
      n * (2 * t * (10 * q * C) + C + 1)) + n * ((4 * (h + 1) + 1) * c1 + 1) + n * (n + 1) ≤
      3072 * t * N ^ 3 * C := by
  have hN1 : 1 ≤ N := le_trans hn1 hnN
  have h2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by norm_num)
  have h1 : N ≤ N ^ 3 := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by norm_num)
  have h0 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ hN1
  have s1 : n * (n * ((2 * q + 1) * C + 1) + 1) ≤ N * (N * ((2 * N + 1) * C + C) + C) := by
    gcongr
  have s2 : n * (n * (8 * n * C + 1) + 1) + n * (n * (2 * C + 1) + 1) +
      (2 * C + 2 * t * ((3 * q + 2) * C + 1)) + n * (2 * t * (10 * q * C) + C + 1) ≤
      N * (N * (8 * N * C + C) + C) + N * (N * (2 * C + C) + C) +
      (2 * C + 2 * N * ((3 * N + 2) * C + C)) + N * (2 * N * (10 * N * C) + C + C) := by
    gcongr
  have s3 : n * ((4 * (h + 1) + 1) * c1 + 1) + n * (n + 1) ≤
      N * (5 * N * C + C) + N * (N + N) * C := by
    have : n * (n + 1) ≤ N * (N + N) * C := by
      calc n * (n + 1) ≤ N * (N + N) := by gcongr
        _ ≤ N * (N + N) * C := Nat.le_mul_of_pos_right _ (by omega)
    have : n * ((4 * (h + 1) + 1) * c1 + 1) ≤ N * (5 * N * C + C) := by
      calc n * ((4 * (h + 1) + 1) * c1 + 1) ≤ N * ((4 * N + N) * C + C) := by
            gcongr
        _ = N * (5 * N * C + C) := by ring
    omega
  have hb : N * (N * (8 * N * C + C) + C) + N * (N * (2 * C + C) + C) +
      (2 * C + 2 * N * ((3 * N + 2) * C + C)) + N * (2 * N * (10 * N * C) + C + C) ≤
        50 * N ^ 3 * C := by
    have e : N * (N * (8 * N * C + C) + C) + N * (N * (2 * C + C) + C) +
      (2 * C + 2 * N * ((3 * N + 2) * C + C)) + N * (2 * N * (10 * N * C) + C + C) =
        28 * N ^ 3 * C + 10 * N ^ 2 * C + 10 * N * C + 2 * C := by ring
    rw [e]
    have := Nat.mul_le_mul_right C h2
    have := Nat.mul_le_mul_right C h1
    have := Nat.mul_le_mul_right C h0
    nlinarith
  have s4 : (8 * t + 1) * (n * (n * (8 * n * C + 1) + 1) +
      n * (n * (2 * C + 1) + 1) + (2 * C + 2 * t * ((3 * q + 2) * C + 1)) +
      n * (2 * t * (10 * q * C) + C + 1)) ≤ 9 * t * (50 * N ^ 3 * C) := by
    calc _ ≤ 9 * t * (n * (n * (8 * n * C + 1) + 1) + n * (n * (2 * C + 1) + 1) +
          (2 * C + 2 * t * ((3 * q + 2) * C + 1)) + n * (2 * t * (10 * q * C) + C + 1)) := by
          gcongr; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (s2.trans hb)
  have s5 : N * (N * ((2 * N + 1) * C + C) + C) + (N * (5 * N * C + C) + N * (N + N) * C) ≤
      13 * N ^ 3 * C := by
    have e : N * (N * ((2 * N + 1) * C + C) + C) + (N * (5 * N * C + C) + N * (N + N) * C) =
      2 * N ^ 3 * C + 9 * N ^ 2 * C + 2 * N * C := by ring
    rw [e]
    have := Nat.mul_le_mul_right C h2
    have := Nat.mul_le_mul_right C h1
    nlinarith
  have s6 : 13 * N ^ 3 * C ≤ 13 * t * N ^ 3 * C := by
    have : 13 * N ^ 3 * C * 1 ≤ 13 * N ^ 3 * C * t := Nat.mul_le_mul_left _ ht1
    nlinarith
  have s7 : 9 * t * (50 * N ^ 3 * C) = 450 * t * N ^ 3 * C := by ring
  have s9 : 450 * t * N ^ 3 * C + 13 * t * N ^ 3 * C ≤ 3072 * t * N ^ 3 * C := by
    have : 0 ≤ t * N ^ 3 * C := Nat.zero_le _
    nlinarith
  omega

lemma prod_arith (n c Q S a1 a2 a3 a4 : ℕ) (hn : 1 ≤ n) (hc : 1 ≤ c)
    (hcQ : c * (S + 1) ≤ 100 * Q) (hS : 20000 ≤ S + 1) (h1 : a1 ≤ c) (h2 : a2 ≤ c) (h3 : a3 ≤ c)
    (h4 : a4 ≤ c) :
    n * (n * (8 * n * a1 + 1) + 1) + n * (n * (a2 + 1) + 1) + n * (n * (8 * n * a3 + 1) + 1) +
      n * (n * (2 * a4 + 1) + 1) ≤ n ^ 3 * Q := by
  have s1 : n * (n * (8 * n * a1 + 1) + 1) + n * (n * (a2 + 1) + 1) +
      n * (n * (8 * n * a3 + 1) + 1) + n * (n * (2 * a4 + 1) + 1) ≤
      n * (n * (8 * n * c + c) + c) + n * (n * (c + c) + c) + n * (n * (8 * n * c + c) + c) +
      n * (n * (2 * c + c) + c) := by gcongr
  have e : n * (n * (8 * n * c + c) + c) + n * (n * (c + c) + c) + n * (n * (8 * n * c + c) + c) +
      n * (n * (2 * c + c) + c) = 16 * n ^ 3 * c + 7 * n ^ 2 * c + 4 * n * c := by ring
  have hn2 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
  have hn1 : n ≤ n ^ 3 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
  have s2 : 16 * n ^ 3 * c + 7 * n ^ 2 * c + 4 * n * c ≤ 27 * n ^ 3 * c := by
    have := Nat.mul_le_mul_right c hn2
    have := Nat.mul_le_mul_right c hn1
    nlinarith
  have s3 : 27 * c ≤ Q := by
    have := Nat.mul_le_mul_left c (show 2700 ≤ S + 1 by omega)
    have : 27 * c * 100 ≤ c * (S + 1) := by linarith
    omega
  have s4 : 27 * n ^ 3 * c ≤ n ^ 3 * Q := by
    have := Nat.mul_le_mul_left (n ^ 3) s3
    nlinarith
  omega

lemma cell_arith (R D E' S c Q a b d : ℕ) (hD : 1000 ≤ D) (hR : 1 ≤ R) (hE : E' ≤ S)
    (hc : 1 ≤ c) (hcQ : c * (S + 1) ≤ 100 * Q) (hS : 20000 ≤ S + 1) (ha : a ≤ c) (hb : b ≤ c)
    (hd : d ≤ c) :
    R * R * (2 * (D * (3 * a + 1)) + D * (D + 1) + (16 * (D + 1) ^ 3 + 2 * E') * b +
      (4 * (D + 1) ^ 2 + 2 * E' + 1) * d) ≤ 3 * (R * D) ^ 3 * Q := by
  have hD1 : D + 1 ≤ 2 * D := by omega
  have s1 : 2 * (D * (3 * a + 1)) + D * (D + 1) + (16 * (D + 1) ^ 3 + 2 * E') * b +
      (4 * (D + 1) ^ 2 + 2 * E' + 1) * d ≤
      2 * (D * (3 * c + c)) + D * (2 * D) * c + (16 * (2 * D) ^ 3 + 2 * S) * c +
      (4 * (2 * D) ^ 2 + 2 * S + 1) * c := by
    have : D * (D + 1) ≤ D * (2 * D) * c := by
      calc D * (D + 1) ≤ D * (2 * D) := by gcongr
        _ ≤ D * (2 * D) * c := Nat.le_mul_of_pos_right _ (by omega)
    have h1 : 2 * (D * (3 * a + 1)) ≤ 2 * (D * (3 * c + c)) := by gcongr
    have h2 : (16 * (D + 1) ^ 3 + 2 * E') * b ≤ (16 * (2 * D) ^ 3 + 2 * S) * c := by gcongr
    have h3 : (4 * (D + 1) ^ 2 + 2 * E' + 1) * d ≤ (4 * (2 * D) ^ 2 + 2 * S + 1) * c := by
      gcongr
    omega
  have hD2 : D ≤ D ^ 3 := by
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hD3 : D ^ 2 ≤ D ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hD4 : 1000 ≤ D ^ 3 := le_trans hD hD2
  have s2 : 2 * (D * (3 * c + c)) + D * (2 * D) * c + (16 * (2 * D) ^ 3 + 2 * S) * c +
      (4 * (2 * D) ^ 2 + 2 * S + 1) * c ≤ 200 * D ^ 3 * c + 4 * S * c := by
    have e : 2 * (D * (3 * c + c)) + D * (2 * D) * c + (16 * (2 * D) ^ 3 + 2 * S) * c +
      (4 * (2 * D) ^ 2 + 2 * S + 1) * c = 8 * D * c + 18 * D ^ 2 * c + 128 * D ^ 3 * c +
        4 * S * c + c := by ring
    rw [e]
    have := Nat.mul_le_mul_right c hD2
    have := Nat.mul_le_mul_right c hD3
    have := Nat.mul_le_mul_right c (le_trans (by norm_num) hD4 : 1 ≤ D ^ 3)
    nlinarith
  have s3 : 200 * c ≤ Q := by
    have := Nat.mul_le_mul_left c (show 20000 ≤ S + 1 by omega)
    have : 200 * c * 100 ≤ c * (S + 1) := by linarith
    omega
  have s4 : 4 * S * c ≤ 400 * Q := by
    have : S * c ≤ c * (S + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left c (by omega)
    linarith
  have s5 : 200 * D ^ 3 * c + 4 * S * c ≤ 2 * D ^ 3 * Q := by
    have h1 : 200 * D ^ 3 * c ≤ D ^ 3 * Q := by
      have := Nat.mul_le_mul_left (D ^ 3) s3
      nlinarith
    have h2 : 400 * Q ≤ D ^ 3 * Q := by
      have := Nat.mul_le_mul_right Q (le_trans (by norm_num) hD4 : 400 ≤ D ^ 3)
      linarith
    linarith
  have s6 : R * R * (2 * D ^ 3 * Q) ≤ 3 * (R * D) ^ 3 * Q := by
    have hR3 : R * R ≤ R ^ 3 := by
      calc R * R = R ^ 2 := (sq R).symm
        _ ≤ R ^ 3 := Nat.pow_le_pow_right hR (by norm_num)
    have : R * R * (2 * D ^ 3 * Q) ≤ R ^ 3 * (2 * D ^ 3 * Q) := Nat.mul_le_mul_right _ hR3
    have e : 3 * (R * D) ^ 3 * Q = R ^ 3 * (3 * D ^ 3 * Q) := by ring
    rw [e]
    calc R * R * (2 * D ^ 3 * Q) ≤ R ^ 3 * (2 * D ^ 3 * Q) := this
      _ ≤ R ^ 3 * (3 * D ^ 3 * Q) := by gcongr; omega
  calc R * R * (2 * (D * (3 * a + 1)) + D * (D + 1) + (16 * (D + 1) ^ 3 + 2 * E') * b +
      (4 * (D + 1) ^ 2 + 2 * E' + 1) * d) ≤ R * R * (2 * D ^ 3 * Q) :=
        Nat.mul_le_mul_left _ ((s1.trans s2).trans s5)
    _ ≤ _ := s6


/-! ### Sizes at the layout -/

section Layout

open Round Prog Sec5 Depth

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

lemma size_aNum (h : ℕ) : Nat.size (aNum l h) ≤ 13 * l + 1 := by
  unfold aNum
  rw [Nat.size_pow]
  have h1 := sumU_le hl (j := kk l + 1 - h) (by omega)
  have h2 := kk_le hl
  omega

lemma size_aDen (h : ℕ) : Nat.size (aDen l h) ≤ 2 * l + 21 := by
  unfold aDen
  rw [Nat.size_pow]
  have h1 := sumU_le hl (j := kk l + 1 - h) (by omega)
  have h3 := sumF_le_sumU hl (j := kk l + 1 - h) (by omega)
  omega

lemma size_tNum (h : ℕ) : Nat.size (tNum l h) ≤ 2 * l * (l + 2) + 5 * l + 1 := by
  apply Nat.size_le.2
  unfold tNum
  have hm : kk l + 1 - h ≤ l := by have := kk_le hl; omega
  have hU : sumU l (kk l + 1 - h) ≤ l := sumU_le hl (by omega)
  have h1 : (l + 2) ^ (2 * (kk l + 1 - h)) ≤ 2 ^ ((l + 2) * (2 * (kk l + 1 - h))) := by
    calc (l + 2) ^ (2 * (kk l + 1 - h)) ≤ (2 ^ (l + 2)) ^ (2 * (kk l + 1 - h)) :=
          Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((l + 2) * (2 * (kk l + 1 - h))) := (pow_mul _ _ _).symm
  have h2 : (l + 2) * (2 * (kk l + 1 - h)) ≤ 2 * l * (l + 2) := by
    calc (l + 2) * (2 * (kk l + 1 - h)) ≤ (l + 2) * (2 * l) := by gcongr
      _ = 2 * l * (l + 2) := by ring
  calc (l + 2) ^ (2 * (kk l + 1 - h)) * 2 ^ (4 * (kk l + 1 - h) + sumU l (kk l + 1 - h)) ≤
        2 ^ ((l + 2) * (2 * (kk l + 1 - h))) * 2 ^ (4 * (kk l + 1 - h) + sumU l (kk l + 1 - h)) :=
        Nat.mul_le_mul_right _ h1
    _ = 2 ^ ((l + 2) * (2 * (kk l + 1 - h)) + (4 * (kk l + 1 - h) + sumU l (kk l + 1 - h))) :=
        (pow_add _ _ _).symm
    _ < 2 ^ (2 * l * (l + 2) + 5 * l + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

lemma size_tDen (h : ℕ) : Nat.size (tDen l h) ≤ 2 * l * (l + 1) + 2 * l + 21 := by
  apply Nat.size_le.2
  unfold tDen
  have hm : kk l + 1 - h ≤ l := by have := kk_le hl; omega
  have hU : sumU l (kk l + 1 - h) ≤ l := sumU_le hl (by omega)
  have hF := sumF_le_sumU hl (j := kk l + 1 - h) (by omega)
  have h1 : (l + 1) ^ (2 * (kk l + 1 - h)) ≤ 2 ^ ((l + 1) * (2 * (kk l + 1 - h))) := by
    calc (l + 1) ^ (2 * (kk l + 1 - h)) ≤ (2 ^ (l + 1)) ^ (2 * (kk l + 1 - h)) :=
          Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((l + 1) * (2 * (kk l + 1 - h))) := (pow_mul _ _ _).symm
  have h2 : (l + 1) * (2 * (kk l + 1 - h)) ≤ 2 * l * (l + 1) := by
    calc (l + 1) * (2 * (kk l + 1 - h)) ≤ (l + 1) * (2 * l) := by gcongr
      _ = 2 * l * (l + 1) := by ring
  calc (l + 1) ^ (2 * (kk l + 1 - h)) * 2 ^ (20 + 2 * sumF l (kk l + 1 - h)) ≤
        2 ^ ((l + 1) * (2 * (kk l + 1 - h))) * 2 ^ (20 + 2 * sumF l (kk l + 1 - h)) :=
        Nat.mul_le_mul_right _ h1
    _ = 2 ^ ((l + 1) * (2 * (kk l + 1 - h)) + (20 + 2 * sumF l (kk l + 1 - h))) :=
        (pow_add _ _ _).symm
    _ < 2 ^ (2 * l * (l + 1) + 2 * l + 21) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- **The charged arithmetic covers the executed arithmetic**: at the exponent `Et l E (h + 1)`
and width `Et l E (h + 1) + 1` of the targets of the compiler, `nodeArithX ≤ nodeArith`. -/
theorem nodeArithX_le {E h : ℕ} (hh : h < kk l + 1) :
    nodeArithX l h (Et l E (h + 1)) (Et l E (h + 1) + 1) ≤ nodeArith l E h := by
  have hEt : Et l E h = Et l E (h + 1) + 2 * EW l := (Et_succ hh).symm
  have hq := (bal_conds hl hh).2.2
  have hβ := (bal_conds hl hh).1
  have hkk := kk_le hl
  have hP5 := pow5_le hl
  have hjc := jcL_le hl h
  have hcn : Nat.clog 2 ((shp l).dim (h + 1)) ≤ l := clog_dim_le hl (by omega)
  have hcD : Nat.clog 2 ((shp l).dim h) ≤ l := clog_dim_le hl (by omega)
  have hc2D : Nat.clog 2 (2 * (shp l).dim h) ≤ l + 1 := clog_two_dim_le hl (by omega)
  have hsD : Nat.size ((shp l).dim h) ≤ l + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt (dim_le hl (by omega)) (Nat.pow_lt_pow_right (by norm_num)
      (by omega)))
  have haN := size_aNum hl h
  have haD := size_aDen hl h
  have htN := size_tNum hl h
  have htD := size_tDen hl h
  have hEW : EW l = 8 * (l + 1) ^ 2 := rfl
  have htW : tW l = 2 * (l + 1) := rfl
  have haI : aI l h = jcL l h + 2 := rfl
  have hD5 : (shp l).dim h = 2 ^ bB l h := dim_shp hl h (by omega)
  have hl2 : 4096 * 4096 ≤ (l + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hll : 2 * l * (l + 2) + 2 * l * (l + 1) ≤ 4 * (l + 1) ^ 2 := by nlinarith
  have hlsq : l + 1 ≤ (l + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  -- widths of the words and the products
  have hwWd : wWd l h ≤ 4 * EW l + 1 := by
    unfold wWd
    rw [hEW, htW]
    have : (uB l h + bB l h + 2) * (8 * (2 * (l + 1))) ≤ (l + 2) * (16 * (l + 1)) := by
      rw [show 8 * (2 * (l + 1)) = 16 * (l + 1) by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hkAl : kAl l h ≤ 2 * EW l + aI l h := by unfold kAl; omega
  -- the unit of `nodeArith`
  have hS : Et l E h + wT l E h + EW l =
      2 * Et l E (h + 1) + 5 * EW l + aI l h + 2 * Nat.clog 2 ((shp l).dim (h + 1)) + 7 := by
    unfold wT tgtW; rw [hEt]; ring
  unfold nodeArithX nodeArith
  rw [← hEt]
  generalize hSg : Et l E h + wT l E h + EW l = S at hS ⊢
  have hE' : Et l E h ≤ S := by rw [hEt]; omega
  have hL2 : 40 * (l + 1) ^ 2 ≤ S := by rw [hS, hEW]; omega
  have hS1 : 20000 ≤ S + 1 := by omega
  have hwCl : wCl l h (Et l E (h + 1) + 1) ≤ 3 * S := by
    have e1 : wCl l h (Et l E (h + 1) + 1) = 2 * wWd l h + Et l E (h + 1) + 3 +
        2 * Nat.clog 2 ((shp l).dim (h + 1)) + kAl l h := by
      unfold wCl wPr wPr₁; ring
    rw [e1, hS]
    omega
  have hwPr₁ : wPr₁ l h (Et l E (h + 1) + 1) ≤ 10 * S := by
    unfold wCl wPr at hwCl; omega
  have hwPr : wPr l h (Et l E (h + 1) + 1) ≤ 10 * S := by
    unfold wCl at hwCl; omega
  have hzH : zH ((shp l).dim h) (Et l E h) (wCl l h (Et l E (h + 1) + 1)) (aNum l h)
      (aDen l h) ≤ 10 * S := by
    unfold zH; omega
  have hzF : zF ((shp l).dim h) (Et l E h) (wCl l h (Et l E (h + 1) + 1)) ((shp l).dim h)
      (tNum l h) (tDen l h) ≤ 10 * S := by
    unfold zF; omega
  -- the units
  have hc1 : 1 ≤ cB (10 * S) := one_le_cB _
  have hcQ : cB (10 * S) * (S + 1) ≤ 100 * Psd.cQ S := cB_mul_le_cQ le_rfl
  -- the words
  have hwZ : wZ (uB l h + bB l h) (tW l) ≤ 70 * (l + 1) ^ 3 := by
    rw [wZ_eq, htW]
    have h1 : (8 * (2 * (l + 1)) + 1) * (2 * (2 * (l + 1)) * (uB l h + bB l h)) ≤
        (17 * (l + 1)) * (4 * (l + 1) * (l + 1)) := by
      have : 8 * (2 * (l + 1)) + 1 ≤ 17 * (l + 1) := by omega
      have : 2 * (2 * (l + 1)) * (uB l h + bB l h) ≤ 4 * (l + 1) * (l + 1) := by
        rw [show 2 * (2 * (l + 1)) = 4 * (l + 1) by ring]
        exact Nat.mul_le_mul_left _ (by omega)
      exact Nat.mul_le_mul (by omega) this
    have h2 : (uB l h + bB l h + 2) * (8 * (2 * (l + 1))) ≤ (l + 2) * (16 * (l + 1)) := by
      rw [show 8 * (2 * (l + 1)) = 16 * (l + 1) by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have h3a : 16 * (l + 2) ≤ (l + 1) * (l + 1) :=
      calc 16 * (l + 2) ≤ 17 * (l + 1) := by omega
        _ ≤ (l + 1) * (l + 1) := Nat.mul_le_mul_right _ (by omega)
    have h3b : (l + 2) * (16 * (l + 1)) ≤ (l + 1) * (l + 1) * (l + 1) :=
      calc (l + 2) * (16 * (l + 1)) = 16 * (l + 2) * (l + 1) := by ring
        _ ≤ (l + 1) * (l + 1) * (l + 1) := Nat.mul_le_mul_right _ h3a
    have h3c : 2 * l + 2 ≤ (l + 1) * (l + 1) * (l + 1) :=
      calc 2 * l + 2 = 2 * 1 * (l + 1) := by ring
        _ ≤ (l + 1) * (l + 1) * (l + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    have h4 : (17 * (l + 1)) * (4 * (l + 1) * (l + 1)) = 68 * ((l + 1) * (l + 1) * (l + 1)) := by
      ring
    have h5 : (l + 1) ^ 3 = (l + 1) * (l + 1) * (l + 1) := by ring
    omega
  have hCW : 12 * cB (wZ (uB l h + bB l h) (tW l)) ≤ Psd.cQ S :=
    cB_wZ_le (L := l + 1) (by omega) hwZ hL2
  have hword : nodeWordB l h ≤ wordOps l * Psd.cQ S := by
    have htN' : tW l ≤ 2 ^ l := by
      rw [htW]
      have : 2 * (l + 1) ≤ (l + 1) ^ 5 := by
        calc 2 * (l + 1) ≤ (l + 1) * (l + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = (l + 1) ^ 2 := (sq _).symm
          _ ≤ (l + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hlt := lt_D hl
    have h1 := word_arith (2 ^ (uB l h + bB l h)) (2 ^ l) (tW l) (uB l h + bB l h) h
      (cB (wZ (uB l h + bB l h) (tW l))) (cB (uB l h + bB l h + 1)) Nat.one_le_two_pow
      (Nat.pow_le_pow_right (by norm_num) hq) (by rw [htW]; omega) htN' (by omega) (by omega)
      (one_le_cB _) (cB_mono (by rw [wZ_eq]; omega))
    have h2 : 3072 * tW l * (2 ^ l) ^ 3 * cB (wZ (uB l h + bB l h) (tW l)) ≤
        wordOps l * Psd.cQ S := by
      unfold wordOps
      have e1 : 3072 * tW l * (2 ^ l) ^ 3 * cB (wZ (uB l h + bB l h) (tW l)) =
          256 * tW l * (2 ^ l) ^ 3 * (12 * cB (wZ (uB l h + bB l h) (tW l))) := by ring
      have e2 : 32 * tW l * (2 ^ (l + 1)) ^ 3 * Psd.cQ S =
          256 * tW l * (2 ^ l) ^ 3 * Psd.cQ S := by rw [pow_succ]; ring
      rw [e1, e2]
      exact Nat.mul_le_mul_left _ hCW
    unfold nodeWordB layerB
    exact h1.trans h2
  -- the products
  have hprod := prod_arith ((shp l).dim (h + 1)) (cB (10 * S)) (Psd.cQ S) S
    (cB (wPr₁ l h (Et l E (h + 1) + 1))) (cB (wWd l h)) (cB (wPr l h (Et l E (h + 1) + 1)))
    (cB (wCl l h (Et l E (h + 1) + 1) + 1)) (dim_pos _ _) hc1 hcQ hS1
    (cB_mono hwPr₁) (cB_mono (by omega)) (cB_mono hwPr) (cB_mono (by omega))
  -- the cells
  have hD : 1000 ≤ (shp l).dim h := by
    rw [hD5]
    have : 1000 ≤ (l + 1) ^ 5 := by
      calc 1000 ≤ (l + 1) ^ 1 := by rw [pow_one]; omega
        _ ≤ (l + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hcell := cell_arith ((shp l).R h) ((shp l).dim h) (Et l E h) S (cB (10 * S)) (Psd.cQ S)
    (cB (Nat.clog 2 ((shp l).dim (h + 1)) + 1)) (cB (zH ((shp l).dim h) (Et l E h)
      (wCl l h (Et l E (h + 1) + 1)) (aNum l h) (aDen l h)))
    (cB (zF ((shp l).dim h) (Et l E h) (wCl l h (Et l E (h + 1) + 1)) ((shp l).dim h)
      (tNum l h) (tDen l h))) hD ((shp l).hR h) hE' hc1 hcQ hS1
    (cB_mono (by omega)) (cB_mono hzH) (cB_mono hzF)
  have hRD : (shp l).R h * (shp l).dim h = (shp l).dim (h + 1) := rfl
  rw [hRD] at hcell
  unfold nodeProdB cellArithB
  have e3 : (2 * wordOps l + 4 * (shp l).dim (h + 1) ^ 3) * Psd.cQ S =
      2 * (wordOps l * Psd.cQ S) + (shp l).dim (h + 1) ^ 3 * Psd.cQ S +
        3 * (shp l).dim (h + 1) ^ 3 * Psd.cQ S := by ring
  rw [e3]
  omega

/-- **The executed node test costs at most the charge `tcC`** of one draw, for an explicit target
of width `Et l E (h + 1) + 1` at the exponent `Et l E (h + 1)`. -/
theorem nodeTestC_cost_le_tcC {E h : ℕ} (hh : h < kk l + 1) (sd : SeedPair (walshFam l) h)
    {X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))} {A : Mat (shp l) (h + 1)}
    (hX : (toC (Et l E (h + 1)) X).submatrix (rkIx (shp l) (h + 1)) (rkIx (shp l) (h + 1)) = A)
    (hw : Bnd (Et l E (h + 1) + 1) X) :
    (nodeTestC l h (Et l E (h + 1)) sd X).cost ≤ tcC hl E h A sd := by
  have h1 := nodeTestC_cost_le_tcC_psd hl hh sd hX hw
  have h2 := nodeArithX_le hl (E := E) hh
  have h3 : nodeArith l E h ≤ tcC hl E h A sd := by unfold tcC; omega
  omega

end Layout

/-- **The numerators of a represented Gaussian dyadic matrix** have the width of the matrix. -/
lemma bnd_of_rep {n : ℕ} {ι : Type*} (ρ : ι ≃ Fin n) {e w : ℕ} {X : DM n n}
    {A : Matrix ι ι ℂ} (hX : (toC e X).submatrix ρ ρ = A) (hA : MGD e w A) : Bnd w X := by
  intro i j
  have hY : gdv e (X i j) = A (ρ.symm i) (ρ.symm j) := by
    rw [← hX]; simp
  obtain ⟨a, ha, haw⟩ := (hA (ρ.symm i) (ρ.symm j)).re_mul
  obtain ⟨b, hb, hbw⟩ := (hA (ρ.symm i) (ρ.symm j)).im_mul
  have h1 := gdv_re e (X i j)
  have h2 := gdv_im e (X i j)
  rw [hY, ha] at h1
  rw [hY, hb] at h2
  have e1 : (X i j).1 = a := by exact_mod_cast h1.symm
  have e2 : (X i j).2 = b := by exact_mod_cast h2.symm
  exact ⟨e1 ▸ haw, e2 ▸ hbw⟩

section Adm

open Round Sec5 Depth

/-- **For every admissible target** (`Adm`, the invariant of the basis search) represented at the
exponent `Et l E (h + 1)`, the executed node test costs at most `tcC`. -/
theorem nodeTestC_cost_le_tcC_adm {l : ℕ} (hl : 4095 ≤ l) {E h : ℕ} (hh : h < kk l + 1)
    (sd : SeedPair (walshFam l) h) {X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))}
    {A : Mat (shp l) (h + 1)}
    (hX : (toC (Et l E (h + 1)) X).submatrix (rkIx (shp l) (h + 1)) (rkIx (shp l) (h + 1)) = A)
    (hA : Adm E (h + 1) A) :
    (nodeTestC l h (Et l E (h + 1)) sd X).cost ≤ tcC hl E h A sd :=
  nodeTestC_cost_le_tcC hl hh sd hX (bnd_of_rep _ hX hA.2.2.2)

end Adm

end X

end Algo

end Graded
