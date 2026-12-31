import GradedSynthesis.Lower.StabiliserBranch.CliffordTBranch
import GradedSynthesis.Lower.StabiliserBranch.LowerProposition
import GradedSynthesis.Lower.CliffordT

/-!
# Lower bounds for Clifford and `T` circuits

Sections 10.3 and 10.5 of the paper and Proposition 10.4, through the injection of the `T` gates. Let
`t_max` be the maximal number of `T` and `T†` gates and `W` the maximal width.

* `description_count_cliffordT`: an entire branch takes `O((2 ⌈log₂ N⌉ + t_max)²)` bits, so
  `t_max = Ω(N √(log (1/ε)))` (`t_main_term`).
* `exists_partsT`, `width_main_term_cliffordT`: a branch divided into parts with at most `W` gates
  `T` or `T†` each takes `O(W² + W t_max)` bits, with stabiliser states on at most `3W` qubits.
* `width_lower_cliffordT`: `W t_max = Ω(N² log (1/ε))`.
* `lower_proposition_cliffordT`: all the lower bounds for Clifford and `T` circuits, for every
  dimension `N` and large `N² log (1/ε)`. `lower_uniform_cliffordT` removes the last condition.

The dimension `N` is arbitrary: the data are held in `⌈log₂ N⌉` qubits.
-/

open Matrix

namespace Graded.Paper.Stabiliser

open Lower hiding Gate24
open GenModel DynCircGen Branch

variable {N : ℕ}

/-! ### The description of an entire branch -/

/-- The compressed map of a branch, `(i, j) ↦ K (bin i) j`, as the map of a portion of a
branch. -/
lemma portionT_compress {p : PaperCircuitGen24 N} {K : Matrix (Bits (Fin p.n)) (Fin N) ℂ}
    {P : PortionT (Nat.clog 2 N) (Nat.clog 2 N)}
    (h : ∀ (x : Bits (Fin (Nat.clog 2 N))) (j : Fin N),
      P.map x (binEnc (Nat.clog 2 N) j) = K (extB x) j) :
    (Matrix.of fun i j : Fin N => P.map (binEnc (Nat.clog 2 N) i) (binEnc (Nat.clog 2 N) j)) =
      compressK K := by
  ext i j
  rw [of_apply, h, extB_binEnc (i.2.trans_le (Nat.le_pow_clog (by norm_num) N))]
  rfl

/-- The descriptions of the branches with at most `T` gates `T` or `T†`. -/
abbrev BranchCodeT (k T : ℕ) :=
  Σ t : Fin (T + 1), Fin ((k + k + t.1) * (2 * (k + k + t.1) + 1) + t.1) → Bool

lemma card_branchCodeT {k : ℕ} (hk : 1 ≤ k) (T : ℕ) :
    Fintype.card (BranchCodeT k T) ≤ 2 ^ (4 * (2 * k + T) ^ 2) := by
  rw [Fintype.card_sigma]
  have h1 : ∀ t : Fin (T + 1), Fintype.card
      (Fin ((k + k + t.1) * (2 * (k + k + t.1) + 1) + t.1) → Bool) ≤
      2 ^ ((2 * k + T) * (2 * (2 * k + T) + 1) + T) := by
    intro t
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have ht := t.2
    exact Nat.pow_le_pow_right (by norm_num)
      (Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega))
  refine (Finset.sum_le_sum fun t _ => h1 t).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h2 : T + 1 ≤ 2 ^ T := Nat.lt_two_pow_self
  refine (Nat.mul_le_mul_right _ h2).trans ?_
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * k + T := ⟨_, rfl⟩
  have h3 : T + 2 ≤ M := by omega
  rw [← hM]
  nlinarith

section Family

variable (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
  (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N)
  (hF : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
include hN hε0 hε1 hF

/-- **The bits of a branch with `T` gates against the number of output states** (Section 10.3): if
circuits without Toffoli gates and with at most `T` gates `T` or `T†` approximate every unitary of
dimension `N` to diamond error `ε` and `N² log₂ (1/ε) ≥ 2^21`, then
`(2 ⌈log₂ N⌉ + T)² ≥ N² log₂ (1/ε) / 2^20`. -/
theorem description_count_cliffordT (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (T : ℕ) (hT : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).tcount ≤ T) :
    (N : ℝ) ^ 2 * ell ε / 2 ^ 20 ≤ (2 * (Nat.clog 2 N : ℝ) + T) ^ 2 := by
  have hk1 : 1 ≤ Nat.clog 2 N := Nat.clog_pos (by norm_num) hN
  set k := Nat.clog 2 N with hk
  choose dec hdec using branch_description_cliffordT k k
  let val : BranchCodeT k T → Matrix (Fin N) (Fin N) ℂ := fun d =>
    Matrix.of fun i j => dec d.1 d.2 (binEnc k i) (binEnc k j)
  have hvol := volume_of_desc hN hε0 hε1 hL val fun U hU => by
    obtain ⟨hw, he, ha⟩ := hF U hU
    obtain ⟨K, hK, hK0, hgood⟩ := exists_good_branch_bell (by omega) (F U) hw hU
      (by linarith) ha
    obtain ⟨P, hP, -, hPK⟩ := exists_portionT_of_kraus (F U) hw he hK
    have hc := portionT_compress hPK
    have hP0 : P.map ≠ 0 := by
      intro h0
      refine hK0 (hc.symm.trans (Matrix.ext fun i j => ?_))
      rw [of_apply, h0]; rfl
    obtain ⟨s, c, hc0, hs⟩ := hdec P.tCount P rfl hP0
    have hv : val ⟨⟨P.tCount, Nat.lt_succ_of_le (hP.trans (hT U hU))⟩, s⟩ =
        c • compressK K := by
      rw [← hc]
      ext i j
      change dec P.tCount s _ _ = c • P.map _ _
      rw [hs]; rfl
    refine ⟨⟨⟨P.tCount, Nat.lt_succ_of_le (hP.trans (hT U hU))⟩, s⟩, ?_⟩
    rw [hv]
    exact ⟨smul_ne_zero hc0 hK0, serves_smul hgood c⟩
  have hcard : (Fintype.card (BranchCodeT k T) : ℝ) ≤
      (2 : ℝ) ^ ((4 * (2 * k + T) ^ 2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast card_branchCodeT hk1 T
  have h := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 (hvol.trans hcard)
  push_cast at h
  linarith

/-- **The number of `T` gates** (Section 10.3, Eq. (305)) for `N² log₂ (1/ε) ≥ 2^100`:
`t_max ≥ N √(log₂ (1/ε)) / 2^13`. -/
theorem t_main_term (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (T : ℕ) (hT : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).tcount ≤ T) :
    (N : ℝ) * Real.sqrt (ell ε) / 2 ^ 13 ≤ T := by
  refine main_of_square (k := Nat.clog 2 N) (one_le_ell hε0 hε1) (clog_le_four_sqrt hN) hL
    ((description_count_cliffordT hN hε0 hε1 F hF (le_trans (by norm_num) hL) T hT).trans ?_)
  have h0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  gcongr
  linarith

end Family

/-! ### The parts of a branch -/

/-- The operator of a part with at most `W` inputs, `W` outputs and `W` gates `T` or `T†`. -/
def IsPartT (W : ℕ) (M : Op (Fin W)) : Prop :=
  ∃ (a b : ℕ) (P : PortionT a b), a ≤ W ∧ b ≤ W ∧ P.tCount ≤ W ∧ M = padM W P.map

/-- The parts of a portion whose operations are cut into the given lists. -/
lemma partsT_of_lists {W : ℕ} (qs : List (List BranchOp)) (hqs : qs ≠ [])
    (hcnt : ∀ q ∈ qs, phaseCount q ≤ W) : ∀ {a b : ℕ} (P : PortionT a b), P.ops = qs.flatten →
    a ≤ W → b ≤ W → peakOps P.live P.ops ≤ W →
    ∃ Ms : List (Op (Fin W)), Ms.length = qs.length ∧ (∀ M ∈ Ms, IsPartT W M) ∧
      padM W P.map = Ms.prod := by
  induction qs with
  | nil => exact absurd rfl hqs
  | cons q qs ih =>
    intro a b P hP ha hb hpk
    by_cases hq : qs = []
    · subst hq
      refine ⟨[padM W P.map], rfl, fun M hM => ?_, by simp⟩
      rw [List.mem_singleton] at hM
      refine ⟨a, b, P, ha, hb, ?_, hM⟩
      have h1 : P.ops = q := by simpa using hP
      rw [PortionT.tCount, h1]
      exact hcnt q List.mem_cons_self
    · rw [List.flatten_cons] at hP
      obtain ⟨P₁, P₂, h1, h2, h3, -, hmap⟩ := exists_cutT P q qs.flatten hP
      have hm : peakOps (after P.live q) qs.flatten ≤ W := by
        rw [hP] at hpk
        exact (peakOps_after_le _ _ _).trans hpk
      have hc : (after P.live q).card ≤ W := (card_le_peakOps _ _).trans hm
      obtain ⟨Ms, hlen, hMs, hprod⟩ := ih hq (fun q' hq' => hcnt q' (List.mem_cons_of_mem _ hq'))
        P₂ h2 hc hb (by rw [h2, h3]; exact hm)
      refine ⟨Ms ++ [padM W P₁.map], by simp [hlen], fun M hM => ?_, ?_⟩
      · rcases List.mem_append.1 hM with hM | hM
        · exact hMs M hM
        · rw [List.mem_singleton] at hM
          refine ⟨a, _, P₁, ha, hc, ?_, hM⟩
          rw [PortionT.tCount, h1]
          exact hcnt q List.mem_cons_self
      · rw [hmap, padM_mul W hc, hprod, List.prod_append, List.prod_singleton]

/-- **The parts of a branch with `T` gates** (Section 10.5): a portion of a branch of width at most
`W ≥ 1` with `t` gates `T` or `T†` is a product of at most `1 + t/W` parts, each with at most `W`
inputs, `W` outputs and `W` such gates. -/
theorem exists_partsT {W : ℕ} (hW : 1 ≤ W) {a b : ℕ} (P : PortionT a b) (ha : a ≤ W) (hb : b ≤ W)
    (hpk : peakOps P.live P.ops ≤ W) :
    ∃ Ms : List (Op (Fin W)), Ms.length ≤ P.tCount / W + 1 ∧ (∀ M ∈ Ms, IsPartT W M) ∧
      padM W P.map = Ms.prod := by
  obtain ⟨qs, hflat, hseg, hlen⟩ := exists_segments BranchOp.phase BranchOp.phase_le_one W hW P.ops
  by_cases hq : qs = []
  · have h0 : P.ops = [] := by rw [← hflat, hq]; rfl
    obtain ⟨Ms, h1, h2, h3⟩ := partsT_of_lists (W := W) [[]] (by simp)
      (fun q hq' => by rw [List.mem_singleton.1 hq']; exact Nat.zero_le W) P (by rw [h0]; rfl)
      ha hb hpk
    exact ⟨Ms, by rw [h1]; simp, h2, h3⟩
  · obtain ⟨Ms, h1, h2, h3⟩ := partsT_of_lists qs hq hseg P hflat.symm ha hb hpk
    exact ⟨Ms, by rw [h1]; exact hlen, h2, h3⟩

/-- The description of a part: the numbers of inputs, outputs and gates `T` or `T†`, the bits of
the stabiliser generators on at most `3W` qubits, and the signs of the gates. -/
abbrev PartCodeT (W : ℕ) :=
  Fin (W + 1) × Fin (W + 1) × Fin (W + 1) × Bits (Fin (3 * W * (6 * W + 1) + W))

lemma card_partCodeT {W : ℕ} (hW : 1 ≤ W) : Fintype.card (PartCodeT W) ≤ 2 ^ (25 * W ^ 2) := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
  have h1 : W + 1 ≤ 2 ^ W := Nat.lt_two_pow_self
  calc (W + 1) * ((W + 1) * ((W + 1) * 2 ^ (3 * W * (6 * W + 1) + W)))
      ≤ 2 ^ W * (2 ^ W * (2 ^ W * 2 ^ (3 * W * (6 * W + 1) + W))) := by gcongr
    _ = 2 ^ (W + (W + (W + (3 * W * (6 * W + 1) + W)))) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ (25 * W ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- **One decoder for all parts**: up to a nonzero scalar, the operator of every nonzero part is
the value of the decoder at some description. -/
theorem exists_partDecoderT (W : ℕ) : ∃ dec : PartCodeT W → Op (Fin W),
    ∀ M, IsPartT W M → M ≠ 0 → ∃ s, ∃ c : ℂ, c ≠ 0 ∧ dec s = c • M := by
  choose dec hdec using branch_description_cliffordT
  refine ⟨fun s => padM W (dec s.1 s.2.1 s.2.2.1 (extB s.2.2.2)), ?_⟩
  rintro M ⟨a, b, P, ha, hb, ht, rfl⟩ hM
  have hP0 : P.map ≠ 0 := by
    intro h0
    apply hM
    rw [h0, padM, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨s, c, hc, hs⟩ := hdec a b P.tCount P rfl hP0
  have hlen : (a + b + P.tCount) * (2 * (a + b + P.tCount) + 1) + P.tCount ≤
      3 * W * (6 * W + 1) + W :=
    Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) ht
  refine ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨P.tCount, by omega⟩, extB s), c, hc, ?_⟩
  have hext : (extB (extB s : Bits (Fin (3 * W * (6 * W + 1) + W))) :
      Bits (Fin ((a + b + P.tCount) * (2 * (a + b + P.tCount) + 1) + P.tCount))) = s := by
    funext i
    simp only [extB, i.2.trans_le hlen, i.2, dif_pos]
  change padM W (dec a b P.tCount (extB (extB s))) = _
  rw [hext, hs, padM_smul]

/-- The descriptions of the parts of a product of nonzero parts. -/
lemma exists_partCodesT {W : ℕ} {dec : PartCodeT W → Op (Fin W)}
    (hdec : ∀ M, IsPartT W M → M ≠ 0 → ∃ s, ∃ c : ℂ, c ≠ 0 ∧ dec s = c • M)
    (Ms : List (Op (Fin W))) (hMs : ∀ M ∈ Ms, IsPartT W M) (h0 : Ms.prod ≠ 0) :
    ∃ cs : List (PartCodeT W), cs.length = Ms.length ∧ ∃ c : ℂ, c ≠ 0 ∧
      (cs.map dec).prod = c • Ms.prod := by
  induction Ms with
  | nil => exact ⟨[], rfl, 1, one_ne_zero, by simp⟩
  | cons M Ms ih =>
    rw [List.prod_cons] at h0
    obtain ⟨cs, hlen, c, hc, hcs⟩ := ih (fun M' hM' => hMs M' (List.mem_cons_of_mem _ hM'))
      (right_ne_zero_of_mul h0)
    obtain ⟨s, d, hd, hs⟩ := hdec M (hMs M List.mem_cons_self) (left_ne_zero_of_mul h0)
    refine ⟨s :: cs, by simp [hlen], d * c, mul_ne_zero hd hc, ?_⟩
    rw [List.map_cons, List.prod_cons, List.prod_cons, hs, hcs, smul_mul_smul_comm]

/-- The number of descriptions of a branch by its parts: `O(W² + W t)` bits. -/
lemma card_partsT_le {W : ℕ} (hW : 1 ≤ W) (T : ℕ) :
    Fintype.card (BList (PartCodeT W) (T / W + 1)) ≤ 2 ^ (26 * (W ^ 2 + W * T) + 1) := by
  have h1 : 1 ≤ Fintype.card (PartCodeT W) := Fintype.card_pos
  set G := T / W + 1 with hG
  have hGW : W ^ 2 * G ≤ W ^ 2 + W * T := by
    have h2 : W * (T / W) ≤ T := Nat.mul_div_le T W
    calc W ^ 2 * G = W ^ 2 + W * (W * (T / W)) := by rw [hG]; ring
      _ ≤ W ^ 2 + W * T := by gcongr
  have hG1 : G ≤ W ^ 2 * G := Nat.le_mul_of_pos_left _ (by positivity)
  calc Fintype.card (BList (PartCodeT W) G) ≤ (G + 1) * Fintype.card (PartCodeT W) ^ G :=
        BList.card_le h1
    _ ≤ 2 ^ G * (2 ^ (25 * W ^ 2)) ^ G := by
        gcongr
        · exact Nat.lt_two_pow_self
        · exact card_partCodeT hW
    _ = 2 ^ (G + 25 * (W ^ 2 * G)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ (26 * (W ^ 2 + W * T) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The width and the number of `T` gates** (Section 10.5): if circuits without Toffoli gates, of
width at most `W` and with at most `T` gates `T` or `T†`, approximate every unitary of dimension
`N` to diamond error `ε` and `N² log₂ (1/ε) ≥ 2^21`, then `W² + W T ≥ N² log₂ (1/ε) / 2^24`. -/
theorem width_main_term_cliffordT (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N)
    (hF : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
    (W T : ℕ) (hW : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).peakWidth ≤ W)
    (hT : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).tcount ≤ T) :
    (N : ℝ) ^ 2 * ell ε / 2 ^ 24 ≤ (W : ℝ) ^ 2 + W * T := by
  have hk1 : 1 ≤ Nat.clog 2 N := Nat.clog_pos (by norm_num) hN
  have hnW : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).n ≤ W := fun U hU => by
    have h1 := GenModel.peak_ge_n (F U).toGen
    rw [(F U).toGen_peakWidth] at h1
    exact h1.trans (hW U hU)
  have hkn : ∀ U, Nat.clog 2 N ≤ (F U).n := fun U => Nat.clog_le_of_le_pow (F U).dim_le
  have hkW : Nat.clog 2 N ≤ W := (hkn 1).trans (hnW 1 (one_mem _))
  have hW1 : 1 ≤ W := hk1.trans hkW
  obtain ⟨dec, hdec⟩ := exists_partDecoderT W
  let val : BList (PartCodeT W) (T / W + 1) → Matrix (Fin N) (Fin N) ℂ := fun d =>
    Matrix.of fun i j => (d.toList.map dec).prod (binEnc W i) (binEnc W j)
  have hvol := volume_of_desc hN hε0 hε1 hL val fun U hU => by
    obtain ⟨hw, he, ha⟩ := hF U hU
    obtain ⟨K, hK, hK0, hgood⟩ := exists_good_branch_bell (by omega) (F U) hw hU
      (by linarith) ha
    obtain ⟨P, hP, ⟨ops, out, hb, hPL, hPo⟩, hPK⟩ := exists_portionT_of_kraus (F U) hw he hK
    have hc := portionT_compress hPK
    have hP0 : P.map ≠ 0 := by
      intro h0
      refine hK0 (hc.symm.trans (Matrix.ext fun i j => ?_))
      rw [of_apply, h0]; rfl
    have hpk : peakOps P.live P.ops ≤ W := by
      rw [hPL, hPo]
      refine (peakOps_prep_le _ _ _).trans ?_
      rw [after_extra (hkn U)]
      exact (peakOps_le_peakG hb).trans (hW U hU)
    obtain ⟨Ms, hlen, hMs, hprod⟩ := exists_partsT hW1 P hkW hkW hpk
    have hprod0 : Ms.prod ≠ 0 := by
      rw [← hprod]
      intro h0
      refine hP0 (Matrix.ext fun x y => ?_)
      rw [← padM_apply hkW hkW P.map x y, h0]; rfl
    obtain ⟨cs, hcs, c, hc0, hval⟩ := exists_partCodesT hdec Ms hMs hprod0
    obtain ⟨d, hd⟩ := BList.exists_of_length_le (G := T / W + 1) cs (by
      rw [hcs]
      exact hlen.trans (Nat.add_le_add_right (Nat.div_le_div_right (hP.trans (hT U hU))) 1))
    have hv : val d = c • compressK K := by
      rw [← hc]
      ext i j
      have hi : (i : ℕ) < 2 ^ Nat.clog 2 N := i.2.trans_le (Nat.le_pow_clog (by norm_num) N)
      have hj : (j : ℕ) < 2 ^ Nat.clog 2 N := j.2.trans_le (Nat.le_pow_clog (by norm_num) N)
      change (d.toList.map dec).prod _ _ = c • P.map _ _
      rw [hd, hval, ← hprod, Matrix.smul_apply, ← extB_binEnc hi, ← extB_binEnc hj,
        padM_apply hkW hkW]
    refine ⟨d, ?_⟩
    rw [hv]
    exact ⟨smul_ne_zero hc0 hK0, serves_smul hgood c⟩
  have hcard : (Fintype.card (BList (PartCodeT W) (T / W + 1)) : ℝ) ≤
      (2 : ℝ) ^ ((26 * (W ^ 2 + W * T) + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast card_partsT_le hW1 T
  have h := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 (hvol.trans hcard)
  push_cast at h
  have hW1' : (1 : ℝ) ≤ W := by exact_mod_cast hW1
  have hWT : (0 : ℝ) ≤ (W : ℝ) * T := by positivity
  nlinarith

end Graded.Paper.Stabiliser

namespace Graded.Paper.LowerBounds

open Lower hiding Gate24
open GenModel DynCircGen Branch Stabiliser

variable {N : ℕ}

section Family

variable (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
  (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
  (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N)
  (hF : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
include hN hε0 hε1 hL hF

/-- The first term of the `T` count, for a real bound. -/
lemma t_main_real {Tb : ℝ} (hT : ∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).tcount : ℝ) ≤ Tb) :
    (N : ℝ) * Real.sqrt (ell ε) / 2 ^ 13 ≤ Tb := by
  have h0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hT 1 (one_mem _))
  exact (t_main_term hN hε0 hε1 F hF hL ⌊Tb⌋₊ fun U hU => Nat.le_floor (hT U hU)).trans
    (Nat.floor_le h0)

/-- **The number of `T` gates** for `N² log (1/ε) ≥ 2^100`:
`t_max ≥ 2^{-14} (N √(log (1/ε)) + log (1/ε))`. The first term is
the bound of Section 10.3; the additive term is `Lower.tof_ell_cliffordT`. -/
theorem t_count_lower {Tb : ℝ}
    (hT : ∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).tcount : ℝ) ≤ Tb) :
    1 / 2 ^ 14 * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb := by
  have hmain := t_main_real hN hε0 hε1 hL F hF hT
  have hTb0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hT 1 (one_mem _))
  have hℓ := one_le_ell hε0 hε1
  set S := (N : ℝ) * Real.sqrt (ell ε) with hS
  have hS0 : 0 ≤ S := by positivity
  have hS2 : S ^ 2 = (N : ℝ) ^ 2 * ell ε := by rw [hS, mul_pow, Real.sq_sqrt (by linarith)]
  have h50 : (2 : ℝ) ^ 50 ≤ S := by
    refine le_of_sq_le_sq ?_ hS0
    rw [hS2]
    exact le_trans (by norm_num) hL
  rw [div_le_iff₀ (by positivity)] at hmain
  have hadd : ell ε ≤ 2 ^ 13 * Tb := by
    rcases le_or_gt (ell ε) 12 with h12 | h12
    · have h1 : (12 : ℝ) ≤ S := le_trans (by norm_num) h50
      linarith
    · have hε64 : ε ≤ 1 / 64 := by
        rw [eps_eq_rpow hε0]
        calc (2 : ℝ) ^ (-ell ε) ≤ (2 : ℝ) ^ (-6 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 64 := by rw [Real.rpow_neg (by norm_num)]; norm_num
      have h1 := tof_ell_cliffordT hN hε0 hε64 (fun U => (F U).toGen.compile)
        (fun U hU => ⟨compile_noToffoli _ ((F U).toGen_wf (hF U hU).1)
          ((F U).toGen_noToffoli (hF U hU).2.1),
          (compile_approximates_iff _ ((F U).toGen_wf (hF U hU).1) U ε).2
            (((F U).toGen_approximates_iff (hF U hU).1 U ε).2 (hF U hU).2.2)⟩)
        ⌊Tb⌋₊ fun U hU => by
          rw [compile_tcount _ ((F U).toGen_wf (hF U hU).1), (F U).toGen_tcount]
          exact Nat.le_floor (hT U hU)
      have h2 := Nat.floor_le hTb0
      linarith
  linarith

/-- **The gate count of Clifford and `T` circuits**: the first term is the listing argument of
Section 10.2 (`Lower.gate_main`), and the additive term follows since every `T` gate is a gate. -/
theorem gate_count_lower_cliffordT {Gb : ℝ}
    (hG : ∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) :
    1 / 2 ^ 48 * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb := by
  have hℓ := one_le_ell hε0 hε1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hT := t_count_lower hN hε0 hε1 hL F hF fun U hU =>
    le_trans (by exact_mod_cast tcount_le_gateCount24 (F U)) (hG U hU)
  have hs : 1 ≤ Real.sqrt (ell ε) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hℓ
  have hNS : (N : ℝ) ≤ N * Real.sqrt (ell ε) := le_mul_of_one_le_right hN0 hs
  have hGb0 : 0 ≤ Gb := (Nat.cast_nonneg _).trans (hG 1 (one_mem _))
  have hcomp : ∀ U ∈ unitaryGroup (Fin N) ℂ,
      (((F U).toGen.compile).gateCount : ℝ) ≤ (9 + 5 * 2 ^ 19) * (5 * Gb) := by
    intro U hU
    refine compiled_gate_le _ ((F U).toGen_wf (hF U hU).1) ?_ (by linarith)
    have h1 : ((F U).toGen.gateCount : ℝ) ≤ 5 * (F U).gateCount := by
      exact_mod_cast (F U).toGen_gateCount_le
    exact h1.trans (mul_le_mul_of_nonneg_left (hG U hU) (by norm_num))
  have h := gate_main hN hε0 hε1 hL (fun U => (F U).toGen.compile)
    (fun U hU => (compile_approximates_iff _ ((F U).toGen_wf (hF U hU).1) U ε).2
      (((F U).toGen_approximates_iff (hF U hU).1 U ε).2 (hF U hU).2.2))
    ⌊(9 + 5 * 2 ^ 19) * (5 * Gb)⌋₊ fun U hU => Nat.le_floor (hcomp U hU)
  have h' := h.trans (Nat.floor_le (by positivity))
  linarith

/-- **The width of Clifford and `T` circuits** (Section 10.5) for `N² log (1/ε) ≥ 2^100`:
`W² + W t_max ≥ 2^{-24} N² log (1/ε)`
and `W t_max ≥ 2^{-26} N² log (1/ε)`. If `W ≤ t_max` then `W² ≤ W t_max`; otherwise
`W t_max ≥ t_max²`. -/
theorem width_lower_cliffordT {Tb Wb : ℝ} (hB : ∀ U ∈ unitaryGroup (Fin N) ℂ,
    ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) :
    1 / 2 ^ 24 * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb ∧
    1 / 2 ^ 26 * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb := by
  have hT0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 (one_mem _)).1
  have hW0 : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 (one_mem _)).2
  have h1 := width_main_term_cliffordT hN hε0 hε1 (le_trans (by norm_num) hL) F hF ⌊Wb⌋₊ ⌊Tb⌋₊
    (fun U hU => Nat.le_floor (hB U hU).2) fun U hU => Nat.le_floor (hB U hU).1
  have hWf := Nat.floor_le hW0
  have hTf := Nat.floor_le hT0
  have hsum : 1 / 2 ^ 24 * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb := by
    have h2 : ((⌊Wb⌋₊ : ℕ) : ℝ) ^ 2 + (⌊Wb⌋₊ : ℕ) * (⌊Tb⌋₊ : ℕ) ≤ Wb ^ 2 + Wb * Tb := by gcongr
    linarith
  refine ⟨hsum, ?_⟩
  have hmain := t_main_real hN hε0 hε1 hL F hF fun U hU => (hB U hU).1
  have hprod := product_of_bounds_gen (N := N) (c₁ := 1 / 2 ^ 13) (c₂ := 1 / 2 ^ 24)
    (one_le_ell hε0 hε1) hW0 hT0 (by positivity) (by linarith) hsum
  have hmin : min ((1 : ℝ) / 2 ^ 24 / 2) ((1 / 2 ^ 13) ^ 2) = 1 / 2 ^ 26 := by norm_num
  rwa [hmin] at hprod

end Family

/-- **Lower bounds for Clifford and `T` circuits** (Proposition 10.4), through the injection of the `T`
gates. There are absolute constants `c > 0` and `L₀` such that for `N ≥ 2`, `0 < ε ≤ 1/2` and
`N² log (1/ε) ≥ L₀` every family of circuits without Toffoli gates that approximates all unitaries
of dimension `N` to diamond error `ε` has maximal number of `T` and `T†` gates
`t_max ≥ c (N √(log (1/ε)) + log (1/ε))`, maximal gate count
`G ≥ c (N² log (1/ε) / log (2 + N log (1/ε)) + log (1/ε))` and maximal width `W` with
`W t_max ≥ c N² log (1/ε)`. -/
theorem lower_proposition_cliffordT : LowerStatementGenModel24CliffordT := by
  refine ⟨1 / 2 ^ 48, 2 ^ 100, by positivity, fun N hN ε hε0 hε1 hL F hF Tb Gb Wb =>
    ⟨fun hT => ?_, fun hG => gate_count_lower_cliffordT hN hε0 hε1 hL F hF hG, fun hB => ?_⟩⟩
  · have h := t_count_lower hN hε0 hε1 hL F hF hT
    have hℓ := one_le_ell hε0 hε1
    have h0 : 0 ≤ (N : ℝ) * Real.sqrt (ell ε) + ell ε := by positivity
    linarith
  · obtain ⟨h1, h2⟩ := width_lower_cliffordT hN hε0 hε1 hL F hF hB
    have hℓ := one_le_ell hε0 hε1
    have h0 : 0 ≤ (N : ℝ) ^ 2 * ell ε := by positivity
    constructor <;> linarith

end Graded.Paper.LowerBounds
