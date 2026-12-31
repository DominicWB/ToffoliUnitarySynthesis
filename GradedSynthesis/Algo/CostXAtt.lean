import GradedSynthesis.Algo.StageX
import GradedSynthesis.Algo.CostXTree
import GradedSynthesis.Algo.CostXRes

/-!
# The executed attempt of the compiler within its charge (Section 8, Theorem 2.2)

The executed compiler of Theorem 2.2 charges one attempt (a leaf draw at a searched tree) the
count of the executed attempt `postX` (`Algo/StageX.lean`) at the canonical explicit tree and the
canonical numerators of the target (`acO`, `Algo/SimX.lean`): the leaf strings and rounded leaf
matrices (`postTree`), the actual block of Eq. (105) (`blockX`), its alignment to the exponent
`E + 1` (`alignD`) and the exact root test `‖B − A‖ ≤ c/4` (`rootTestC`). The compiler `compile`
charges `acC`, bounded by `Bac l E = attArith l E + psdBR l E` (`Algo.ac_le`).

* `sig_mono`, `sig_lower`, `sig_mul16`: the bit bound `σ(N, M) = 2 size(N! M^N)` of the exact
  operator-norm test is monotone, at least `2 (k N + 1)` for `M ≥ 2^k`, and grows by at most
  `8 N + 2` when `M` is multiplied by `16`.
* `hint_succ_le`: the entries of the test matrix at the exponent `E + 1` and width `w + 2` are at
  most sixteen times those at `E` and `w`.
* `root_part_le`: the alignment and the executed root test at the exponent `E + 1` cost at most
  `131 psdBR l E` (the elimination at most `125 psdBR`, the rest at most `6 psdBR`).
* **`acO_le`**: for every target of the invariant `Inv E`, every tree of seeds whose internal
  targets pass the operator envelopes (`Fixed`) and whose leaf targets pass the leaf Frobenius
  envelope `τ_b ≤ 2λ` (both hold for every tree returned by the basis search,
  `Algo.search_sound`), and every leaf draw, the charge of the executed attempt is at most
  `300 Bac l E`. The leaf Frobenius envelope bounds the unary parts of the executed leaf codes
  (`Round.tot_le_384`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

namespace X

open Exec Round Sec5 Depth Prog

/-! ### The bit bound of the exact test -/

lemma sig_mono {N M M' : ℕ} (h : M ≤ M') : Psd.sig N M ≤ Psd.sig N M' := by
  unfold Psd.sig
  have h1 : N.factorial * max M 1 ^ N ≤ N.factorial * max M' 1 ^ N :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le_max h le_rfl) N)
  have := Nat.size_le_size h1
  omega

lemma sig_lower {N H k : ℕ} (hH : 2 ^ k ≤ H) : 2 * (k * N + 1) ≤ Psd.sig N H := by
  unfold Psd.sig
  have h1 : 2 ^ (k * N) ≤ N.factorial * max H 1 ^ N := by
    calc 2 ^ (k * N) = (2 ^ k) ^ N := by rw [pow_mul]
      _ ≤ max H 1 ^ N := Nat.pow_le_pow_left (hH.trans (le_max_left _ _)) N
      _ ≤ N.factorial * max H 1 ^ N := Nat.le_mul_of_pos_left _ (Nat.factorial_pos N)
  have h2 := Nat.lt_size.2 h1
  omega

lemma sig_mul16 {N H : ℕ} (hH : 1 ≤ H) : Psd.sig N (16 * H) ≤ Psd.sig N H + 8 * N + 2 := by
  unfold Psd.sig
  have e1 : max (16 * H) 1 = 16 * H := max_eq_left (by omega)
  have e2 : max H 1 = H := max_eq_left hH
  rw [e1, e2]
  have e3 : N.factorial * (16 * H) ^ N = N.factorial * H ^ N * 2 ^ (4 * N) := by
    rw [mul_pow, pow_mul]; ring
  rw [e3]
  have h1 := Psd.size_mul_le (N.factorial * H ^ N) (2 ^ (4 * N))
  rw [Nat.size_pow] at h1
  omega

lemma hint_succ_le {n E W w : ℕ} (hW : W ≤ w + 2) :
    hintBound n (E + 1) W 1 (2 ^ 24) ≤ 16 * hintBound n E w 1 (2 ^ 24) := by
  unfold hintBound
  have h1 : 4 ^ W ≤ 16 * 4 ^ w := by
    calc 4 ^ W ≤ 4 ^ (w + 2) := Nat.pow_le_pow_right (by norm_num) hW
      _ = 16 * 4 ^ w := by rw [pow_add]; ring
  have h2 : 2 ^ 24 * (2 * n) * 4 ^ W ≤ 16 * (2 ^ 24 * (2 * n) * 4 ^ w) :=
    calc 2 ^ 24 * (2 * n) * 4 ^ W ≤ 2 ^ 24 * (2 * n) * (16 * 4 ^ w) := Nat.mul_le_mul_left _ h1
      _ = 16 * (2 ^ 24 * (2 * n) * 4 ^ w) := by ring
  have h3 : 4 ^ (E + 1) = 4 * 4 ^ E := by rw [pow_succ]; ring
  omega

lemma cB_mul_succ_le_cQ {x T : ℕ} (h : x ≤ T) : cB x * (T + 1) ≤ Psd.cQ T := by
  have h1 : cB x ≤ 4 * (2 * (T + 1)) ^ 2 := by
    refine (cB_mono h).trans ?_
    unfold cB
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  calc cB x * (T + 1) ≤ 4 * (2 * (T + 1)) ^ 2 * (T + 1) := Nat.mul_le_mul_right _ h1
    _ = Psd.cQ T := by unfold Psd.cQ; ring

/-! ### The root test -/

section Layout

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

omit hl in
lemma two_EW_le_eB : 2 * EW l ≤ eB l (kk l + 1) := by
  show 2 * EW l ≤ eStep l (kk l) (eB l (kk l))
  unfold eStep
  omega

/-- **The alignment of the block and the executed root test at the exponent `E + 1` cost at most
`131 psdBR l E`.** -/
theorem root_part_le {E : ℕ} (hE : eB l (kk l + 1) ≤ E) {B : BXX l}
    (hB : Bnd (wB l E (kk l + 1)) B) {X : TX l (kk l + 1)} (hX : Bnd (E + 1) X) :
    (alignD (eB l (kk l + 1)) (E + 1) B).cost +
      (rootTestC (Ix (shp l) (kk l + 1)) (E + 1) E (alignD (eB l (kk l + 1)) (E + 1) B).val
        (castD (rkcard_Ix (shp l) (kk l + 1)) X)).cost ≤ 131 * psdBR l E := by
  have hB' := bnd_alignD (eB l (kk l + 1)) (E + 1) hB
  have hX' := bnd_castD (rkcard_Ix (shp l) (kk l + 1)) hX
  have c_al := alignD_cost_le (eB l (kk l + 1)) (E + 1) hB
  have c_rt := rootTestC_cost_le_poly (ι := Ix (shp l) (kk l + 1)) (eb := E + 1) (E := E) hB' hX'
  rw [max_eq_left (by omega : E ≤ E + 1), min_eq_right (by omega : E ≤ E + 1)] at c_rt
  generalize (alignD (eB l (kk l + 1)) (E + 1) B).cost = cal at c_al ⊢
  generalize (rootTestC (Ix (shp l) (kk l + 1)) (E + 1) E
    (alignD (eB l (kk l + 1)) (E + 1) B).val (castD (rkcard_Ix (shp l) (kk l + 1)) X)).cost =
    crt at c_rt ⊢
  -- the bound of the charge
  have hcI : Fintype.card (Ix (shp l) (kk l + 1)) = Rk.card (Ix (shp l) (kk l + 1)) :=
    Rk.card_eq_fintypeCard.symm
  have hpsd : psdBR l E = 5 * (2 * Rk.card (Ix (shp l) (kk l + 1))) ^ 3 *
      Psd.cQ (4 * Psd.sig (2 * Rk.card (Ix (shp l) (kk l + 1)))
        (hintBound (Rk.card (Ix (shp l) (kk l + 1))) E (wR l E) 1 (2 ^ 24))) := by
    unfold psdBR
    rw [Fintype.card_sum, hcI, ← two_mul]
  have hn1 : 1 ≤ Rk.card (Ix (shp l) (kk l + 1)) := by
    rw [rk_card_Ix]; exact dim_pos _ _
  have hclog : Nat.clog 2 (2 * Rk.card (Ix (shp l) (kk l + 1))) ≤ l + 1 := by
    rw [rk_card_Ix]; exact clog_two_dim_le hl le_rfl
  have hlE : l + 1 ≤ E := by
    have h1 := two_EW_le_eB (l := l)
    have h2 : EW l = 8 * (l + 1) ^ 2 := rfl
    nlinarith
  have hwR : E + 2 ≤ wR l E := by unfold wR; omega
  have hW : max (wB l E (kk l + 1) + (E + 1 - eB l (kk l + 1))) (E + 1) + (E + 1 - E) + 1 ≤
      wR l E + 2 := by unfold wR; omega
  have hWa : wB l E (kk l + 1) + (E + 1 - eB l (kk l + 1)) + 1 ≤
      max (wB l E (kk l + 1) + (E + 1 - eB l (kk l + 1))) (E + 1) + (E + 1 - E) + 1 := by
    omega
  have hWE : E + 2 ≤
      max (wB l E (kk l + 1) + (E + 1 - eB l (kk l + 1))) (E + 1) + (E + 1 - E) + 1 := by
    omega
  rw [hpsd]
  generalize max (wB l E (kk l + 1) + (E + 1 - eB l (kk l + 1))) (E + 1) + (E + 1 - E) + 1 =
    W at c_rt hW hWa hWE
  generalize Rk.card (Ix (shp l) (kk l + 1)) = n at c_al c_rt hn1 hclog ⊢
  generalize wR l E = w at hwR hW ⊢
  -- the entries of the test matrix
  have hH1 : 1 ≤ hintBound n E w 1 (2 ^ 24) := by
    unfold hintBound; have := Nat.one_le_pow E 4 (by norm_num); omega
  have hHk : ∀ k, k ≤ 24 + 2 * w → 2 ^ k ≤ hintBound n E w 1 (2 ^ 24) := by
    intro k hk
    unfold hintBound
    have h1 : 2 ^ k ≤ 2 ^ 24 * 4 ^ w := by
      calc 2 ^ k ≤ 2 ^ (24 + 2 * w) := Nat.pow_le_pow_right (by norm_num) hk
        _ = 2 ^ 24 * 4 ^ w := by rw [pow_add, pow_mul]; norm_num
    have h2 : 2 ^ 24 * 4 ^ w ≤ 2 ^ 24 * (2 * n) * 4 ^ w := by
      have : 2 ^ 24 * 4 ^ w * 1 ≤ 2 ^ 24 * 4 ^ w * (2 * n) := Nat.mul_le_mul_left _ (by omega)
      linarith [mul_comm (2 ^ 24 * 4 ^ w) (2 * n), mul_assoc (2 ^ 24) (2 * n) (4 ^ w),
        mul_assoc (2 ^ 24) (4 ^ w) (2 * n), mul_comm (4 ^ w) (2 * n)]
    omega
  generalize hσ : Psd.sig (2 * n) (hintBound n E w 1 (2 ^ 24)) = σ
  have hσ1 := sig_lower (N := 2 * n) (k := 24) (hHk 24 (by omega))
  have hσ2 := sig_lower (N := 2 * n) (k := 2 * w) (hHk (2 * w) (by omega))
  rw [hσ] at hσ1 hσ2
  have hσ3 : 2 * w * 2 ≤ 2 * w * (2 * n) := Nat.mul_le_mul_left _ (by omega)
  have hσ4 : 24 * 2 ≤ 24 * (2 * n) := Nat.mul_le_mul_left _ (by omega)
  -- the elimination
  have hsig : Psd.sig (2 * n) (hintBound n (E + 1) W 1 (2 ^ 24)) ≤ 5 * σ := by
    have h1 := (sig_mono (N := 2 * n) (hint_succ_le (n := n) (E := E) hW)).trans
      (sig_mul16 hH1)
    rw [hσ] at h1
    omega
  have hcQ : Psd.cQ (4 * Psd.sig (2 * n) (hintBound n (E + 1) W 1 (2 ^ 24))) ≤
      125 * Psd.cQ (4 * σ) := by
    calc _ ≤ Psd.cQ (5 * (4 * σ)) := Psd.cQ_mono (by omega)
      _ ≤ 5 ^ 3 * Psd.cQ (4 * σ) := cQ_mul_le (by norm_num)
      _ = 125 * Psd.cQ (4 * σ) := by norm_num
  have hR3 : 5 * (2 * n) ^ 3 * Psd.cQ (4 * Psd.sig (2 * n) (hintBound n (E + 1) W 1 (2 ^ 24)))
      ≤ 125 * (5 * (2 * n) ^ 3 * Psd.cQ (4 * σ)) :=
    calc _ ≤ 5 * (2 * n) ^ 3 * (125 * Psd.cQ (4 * σ)) := Nat.mul_le_mul_left _ hcQ
      _ = _ := by ring
  -- the unit
  have hU : 5 * (2 * n) ^ 3 * Psd.cQ (4 * σ) = 40 * (n ^ 3 * Psd.cQ (4 * σ)) := by ring
  have hn23 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn1 (by norm_num)
  have hcq1 : 1 ≤ Psd.cQ (4 * σ) := le_trans (by norm_num) (sixteen_le_cQ (4 * σ))
  -- the test matrix
  have hzH : zH n (E + 1) W 1 (2 ^ 24) ≤ 4 * σ := by
    unfold zH
    rw [Nat.size_pow, Nat.size_one]
    omega
  have hR2 : (16 * (n + 1) ^ 3 + 2 * (E + 1)) * cB (zH n (E + 1) W 1 (2 ^ 24)) ≤
      160 * (n ^ 3 * Psd.cQ (4 * σ)) := by
    have k1 : 16 * (n + 1) ^ 3 ≤ 128 * n ^ 3 := by
      have := Nat.pow_le_pow_left (show n + 1 ≤ 2 * n by omega) 3
      have e : (2 * n) ^ 3 = 8 * n ^ 3 := by ring
      omega
    have k2 : cB (zH n (E + 1) W 1 (2 ^ 24)) ≤ Psd.cQ (4 * σ) :=
      (cB_mono hzH).trans (cB_le_cQ _)
    have k3 : cB (zH n (E + 1) W 1 (2 ^ 24)) * (4 * σ + 1) ≤ Psd.cQ (4 * σ) :=
      cB_mul_succ_le_cQ hzH
    have k4 : 2 * (E + 1) * cB (zH n (E + 1) W 1 (2 ^ 24)) ≤ Psd.cQ (4 * σ) := by
      have : 2 * (E + 1) * cB (zH n (E + 1) W 1 (2 ^ 24)) ≤
          (4 * σ + 1) * cB (zH n (E + 1) W 1 (2 ^ 24)) := Nat.mul_le_mul_right _ (by omega)
      linarith [mul_comm (4 * σ + 1) (cB (zH n (E + 1) W 1 (2 ^ 24)))]
    have k5 : 16 * (n + 1) ^ 3 * cB (zH n (E + 1) W 1 (2 ^ 24)) ≤
        128 * (n ^ 3 * Psd.cQ (4 * σ)) :=
      calc _ ≤ 128 * n ^ 3 * Psd.cQ (4 * σ) := Nat.mul_le_mul k1 k2
        _ = _ := by ring
    have k6 : Psd.cQ (4 * σ) ≤ n ^ 3 * Psd.cQ (4 * σ) :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    have e : (16 * (n + 1) ^ 3 + 2 * (E + 1)) * cB (zH n (E + 1) W 1 (2 ^ 24)) =
        16 * (n + 1) ^ 3 * cB (zH n (E + 1) W 1 (2 ^ 24)) +
          2 * (E + 1) * cB (zH n (E + 1) W 1 (2 ^ 24)) := by ring
    omega
  -- the difference and the alignment
  have hcW : cB W ≤ Psd.cQ (4 * σ) := (cB_mono (by omega)).trans (cB_le_cQ _)
  have hcA : cB (wB l E (kk l + 1) + (E + 1 - eB l (kk l + 1)) + 1) ≤ Psd.cQ (4 * σ) :=
    (cB_mono (by omega)).trans (cB_le_cQ _)
  have hsq : ∀ c, c ≤ Psd.cQ (4 * σ) →
      n * (n * (2 * c + 1) + 1) ≤ 4 * (n ^ 3 * Psd.cQ (4 * σ)) := by
    intro c hc
    calc n * (n * (2 * c + 1) + 1) ≤ n ^ 2 * (2 * c + 2) := sq_cell_le le_rfl
      _ ≤ n ^ 3 * (4 * Psd.cQ (4 * σ)) := Nat.mul_le_mul hn23 (by omega)
      _ = 4 * (n ^ 3 * Psd.cQ (4 * σ)) := by ring
  have hR1 := hsq _ hcW
  have hA1 := hsq _ hcA
  -- the comparison of the exponents
  have hW2 : W < 2 ^ W := Nat.lt_two_pow_self
  have hcN : Exec.cN (E + 1) E ≤ n ^ 3 * Psd.cQ (4 * σ) :=
    ((Exec.cN_le_cB (by omega) (by omega)).trans hcW).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  omega

/-! ### The attempt -/

/-- **The charge of an attempt in the executed compiler is at most `300 Bac l E`**: for every
target `A` of the invariant `Inv E`, every tree of seeds `S` passing the operator envelopes
(`Fixed`) and the leaf Frobenius envelope `τ_b ≤ 2λ` below `A`, and every leaf draw, the count of
the executed attempt (leaf strings, rounded matrices, actual block, alignment and exact root
test) at the canonical data is at most three hundred times the bound `Bac` of the charge `acC`
of `compile`. -/
theorem acO_le {E : ℕ} (hE : eB l (kk l + 1) ≤ E) (A : Mat (shp l) (kk l + 1)) (hA : Inv E A)
    (S : STree (walshFam l) (kk l + 1))
    (hF : Fixed (alS l) (aS l) (kk l + 1) (basesT hl _ S) A)
    (hτ : LeafTau (alS l) (2 * lamS l 0) (kk l + 1) (basesT hl _ S) A)
    (ω : Om (shp l) (kk l + 1)) :
    acO (stageOps (hl := hl) hE) S A ω ≤ 300 * Bac l E := by
  show (postX (canonTree (searchOps hl E) _ S A) (canonX E _ A) ω).cost ≤ _
  have hAw := root_wT hA.2
  simp only [postX, cost_bind, cost_pure, add_zero]
  -- the leaf strings and rounded matrices
  have h1 := postTree_cost_le hl E (kk l + 1) le_rfl S A ω hF hτ hAw
  -- the actual block
  have h2 := blockX_cost_le hl E S A ω hF hAw
  -- the width of the actual block
  have hTR := treeRep_canonTree hl E (kk l + 1) le_rfl S A hF hAw
  have hrep := repX_blkC_eB hl (g := gS l) (kk l + 1) _ _ A ω (colOK_basesT hl _ _)
    (postTree_rep (kk l + 1) le_rfl _ A ω hTR)
  rw [forget_canonTree hl E] at hrep
  have hmgd := blk_gd hl E (kk l + 1) le_rfl S A hF hAw ω
  have hBw : Bnd (wB l E (kk l + 1)) (blockX (postTree (kk l + 1)
      (canonTree (searchOps hl E) (kk l + 1) S A) ω).val.2).val := by
    have he := hrep.eq_ofMat hmgd
    show Bnd (wB l E (kk l + 1)) (blkC l (gridExp l) (fun _ => EW l) (fun _ => EW l)
      (kk l + 1) (postTree (kk l + 1) (canonTree (searchOps hl E) (kk l + 1) S A) ω).val.2).val
    rw [he]
    exact bnd_ofM (hmgd.submatrix _ _)
  -- the target
  have hXw : Bnd (E + 1) (canonX E (kk l + 1) A) :=
    (repI_ofI (l := l) (MGD.cast (Et_root E).symm le_rfl hA.2)).2
  have h3 := root_part_le hl hE hBw hXw
  -- the comparison with `Bac`
  have hBac : Bac l E = nodes l (kk l + 1) * nodeAtt l E + leaves l (kk l + 1) *
      Fintype.card (Sec5.LQ (shp l)) * Psd.cQ (wT l E 0 + gridExp l + 1) + psdBR l E := by
    unfold Bac; rw [attArith_eq]
  have k0 := two_sq_le_nodeAtt (l := l) E
  have k1 : nodes l (kk l + 1) * (2 * (2 ^ l) ^ 2) ≤ nodes l (kk l + 1) * nodeAtt l E :=
    Nat.mul_le_mul_left _ k0
  have k2 : nodes l (kk l + 1) * (216 * nodeAtt l E + 2 * (2 ^ l) ^ 2) ≤
      217 * (nodes l (kk l + 1) * nodeAtt l E) := by
    have : nodes l (kk l + 1) * (216 * nodeAtt l E + 2 * (2 ^ l) ^ 2) ≤
        nodes l (kk l + 1) * (217 * nodeAtt l E) := Nat.mul_le_mul_left _ (by omega)
    linarith [mul_comm (nodes l (kk l + 1)) (217 * nodeAtt l E),
      mul_assoc 217 (nodeAtt l E) (nodes l (kk l + 1)),
      mul_comm (nodeAtt l E) (nodes l (kk l + 1))]
  have k3 : leaves l (kk l + 1) * (300 * (Fintype.card (Sec5.LQ (shp l)) *
      Psd.cQ (wT l E 0 + gridExp l + 1))) = 300 * (leaves l (kk l + 1) *
        Fintype.card (Sec5.LQ (shp l)) * Psd.cQ (wT l E 0 + gridExp l + 1)) := by ring
  omega

end Layout

end X

end Algo

end Graded
