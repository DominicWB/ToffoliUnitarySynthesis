import GradedSynthesis.Sec3.Numeric
import GradedSynthesis.Prob.Accept

/-!
# The two-sided block balancing lemma

This is the balancing lemma of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md), for Clifford+T words; the balancing lemma of the paper, for
Walsh–Hadamard words, is Lemma 5.2.

**Statement** (`two_sided_balancing`). There are absolute constants `C_op` (operator-norm constant)
and `C_w` (word length). For every `c₁ > 0` there is `n₀` with the following property. Let
`n ≥ n₀`, and let the data index be `Fin D × Y` with `|Y| = b ≥ n⁵`. Identify it with the basis
of `q'+2` qubits, where `c₁ (n − 1) ≤ q'+2 ≤ n` (with `n = 1 + log₂ d` this is
`d^{c₁} ≤ z ≤ 2d`). Then every complex matrix `A` has physical Clifford+T words `V, W` of length
at most `C_w (n+1)^{C_w}` whose actual matrices satisfy, for every cell of `B = V A Wᴴ`, the
**balancing bounds**

`‖B_{il}‖ ≤ C_op ‖A‖ / √D` and `τ_b(B_{il}) ≤ (1 + 1/n) τ_z(A) / √D`.

**Proof.** The random circuits of the published input `bhh_design` (through `ct_design`, with
the alphabet density from `bmprv_universal`) form a relative design of order `t = 100 n²` and
precision `2^{−(400 n³ + 16 n)}`. Their length `walkLen n` is polynomial in `n`. Each test fails
with probability at most `8 e^{−10 n}` (`vec_fail_le`, `sub_fail_le`, `vec_num`, `sub_num`). The
union bound over at most `2 z³` tests bounds the failure of the tests for `W` (`P_not_WTests`),
and, for every fixed `W`, of the tests for `V` (`P_not_VTests`). The words' matrices differ from
the random-circuit unitaries by unimodular scalars (`rcOp_eq_listOp`), which the tests do not
see. `block_bounds` then gives the balancing bounds. The phases of `V, W` are those of the actual
words, as in the statement of the lemma.

**Probability form** (`two_sided_balancing_prob`). Two *independent* words from the walk
(`pairLaw`) violate the balancing bounds for a fixed candidate with probability at most
`2 · 2 z³ · 8 e^{−10n} ≤ 1/2` (`P_not_tests_pair`: the bound for `W`, plus the bound for `V`
averaged over the first draw). In the form of the lemma (`two_sided_balancing_prob_d`) this is at
most `C_bal z³ d^{−9}` with `C_bal = 1/16` and `d = 2^{n−1}` (`Cbal`, `pair_num_d`). The
existence statements (`two_sided_balancing_words`, `two_sided_balancing_explicit`,
`two_sided_balancing`) are proved from the same bounds.
-/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option linter.unusedSectionVars false

namespace Graded.Sec3

open BP

/-! ### Words -/

lemma listOp_mem' {ι : Type} [Fintype ι] [DecidableEq ι] (w : List (Gate ι)) :
    Circ.listOp w ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
  induction w with
  | nil => exact one_mem _
  | cons g gs ih => exact mul_mem ih g.op_mem_unitaryGroup

lemma ctWord_length_le (j : Fin 11) : (ctWord j).2.length ≤ 1 := by
  fin_cases j <;> simp [ctWord]

lemma rcWord_length_le {q' L : ℕ} (ω : RCSamp q' 10 L) : (rcWord ω).length ≤ L := by
  rw [rcWord, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  calc ∑ i : Fin L, ((List.length ∘ fun s : Fin L =>
        (ctWord (ω s).2).2.map (Gate.map ![(ω s).1.castSucc, (ω s).1.succ])) i)
      ≤ ∑ _i : Fin L, 1 := Finset.sum_le_sum fun i _ => by
        simp only [Function.comp, List.length_map]; exact ctWord_length_le _
    _ = L := by simp

lemma rcOp_mem {q' L : ℕ} (ω : RCSamp q' 10 L) :
    rcOp ctGate ω ∈ Matrix.unitaryGroup (Bits (Fin (q' + 2))) ℂ := by
  obtain ⟨c, hc, he⟩ := rcOp_eq_listOp ω
  rw [he]
  exact CTAlph.smul_mem_unitaryGroup' hc (listOp_mem' _)

/-! ### Phase invariance of the tests -/

variable {X : Type} [Fintype X] [DecidableEq X]

lemma vstat_smul (S : Finset X) (x : X → ℂ) {c : ℂ} (hc : ‖c‖ = 1) (V : Matrix X X ℂ) :
    vstat S x (c • V) = vstat S x V := by
  unfold vstat
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]

lemma norm_dproj_smul (S : Finset X) (P : Matrix X X ℂ) {c : ℂ} (hc : ‖c‖ = 1)
    (V : Matrix X X ℂ) : ‖dproj S * (c • V) * P‖ = ‖dproj S * V * P‖ := by
  rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, hc, one_mul]

variable {D : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

lemma wtests_smul_iff (A W : Matrix (Fin D × Y) (Fin D × Y) ℂ) (γ : ℝ) {c : ℂ} (hc : ‖c‖ = 1) :
    WTests A (c • W) γ ↔ WTests A W γ := by
  simp only [WTests, vstat_smul _ _ hc]

lemma vtests_smul_iff (A W V : Matrix (Fin D × Y) (Fin D × Y) ℂ) (γ K : ℝ) {c : ℂ}
    (hc : ‖c‖ = 1) : VTests A W (c • V) γ K ↔ VTests A W V γ K := by
  simp only [VTests, vstat_smul _ _ hc, norm_dproj_smul _ _ hc]

lemma reindex_smul' {I J : Type} (σ : J ≃ I) (c : ℂ) (M : Matrix J J ℂ) :
    Matrix.reindex σ σ (c • M) = c • Matrix.reindex σ σ M := by
  ext a b; simp [Matrix.reindex_apply]

/-! ### Entries of a contraction -/

lemma norm_entry_le_one {M : Matrix X X ℂ} (hM : ‖M‖ ≤ 1) (a c : X) : ‖M a c‖ ≤ 1 := by
  have h := sumSq_mulVec_le M (Pi.single c 1)
  have e1 : ∑ j, ‖(Pi.single c (1 : ℂ) : X → ℂ) j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  rw [e1, mul_one] at h
  have h2 : ‖(M *ᵥ Pi.single c 1) a‖ ^ 2 ≤ ‖M‖ ^ 2 :=
    (Finset.single_le_sum (f := fun j => ‖(M *ᵥ Pi.single c 1) j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans h
  rw [Matrix.mulVec_single_one] at h2
  have h3 : ‖M a c‖ ^ 2 ≤ 1 := h2.trans (by nlinarith [norm_nonneg M])
  nlinarith [norm_nonneg (M a c)]

lemma sum_entries_le {M : Matrix X X ℂ} (hM : ‖M‖ ≤ 1) :
    ∑ k, ∑ m, ‖M k m‖ ≤ (Fintype.card X : ℝ) ^ 2 := by
  calc ∑ k, ∑ m, ‖M k m‖ ≤ ∑ _k : X, ∑ _m : X, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun m _ => norm_entry_le_one hM k m
    _ = (Fintype.card X : ℝ) ^ 2 := by simp [sq]

lemma norm_dproj_le (T : Finset X) : ‖dproj T‖ ≤ 1 := by
  apply opNorm_le_of_sumSq zero_le_one
  intro v
  rw [one_pow, one_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [dproj, Matrix.mulVec_diagonal]
  split_ifs <;> simp

lemma norm_conj_dproj_le {U : Matrix X X ℂ} (hU : U ∈ Matrix.unitaryGroup X ℂ) (T : Finset X) :
    ‖U * dproj T * Uᴴ‖ ≤ 1 := by
  have h1 := opNorm_le_one_of_unitary hU
  have h2 : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact h1
  calc ‖U * dproj T * Uᴴ‖ ≤ ‖U‖ * ‖dproj T‖ * ‖Uᴴ‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
          (norm_nonneg _))
    _ ≤ 1 * 1 * 1 := by gcongr; exact norm_dproj_le T
    _ = 1 := by ring

/-! ### The two choices -/

section Choice

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {Ω : Type} [Fintype Ω]

/-- The design parameters of the balancing lemma. -/
noncomputable def tdeg (n : ℕ) : ℕ := 100 * n ^ 2

noncomputable def eps (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n)

lemma card_prod_eq : (Fintype.card (Fin D × Y) : ℝ) = D * Fintype.card Y := by
  rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring

/-- The common numerical hypotheses. -/
structure NumHyp (n : ℕ) (D : ℕ) (Y : Type) [Fintype Y] (J : Type) [Fintype J] : Prop where
  hn : 307200 ≤ n
  hJ : Fintype.card J = Fintype.card (Fin D × Y)
  hz : (Fintype.card J : ℝ) ≤ 2 ^ n
  hb : (n : ℝ) ^ 5 ≤ Fintype.card Y

lemma NumHyp.pos {n : ℕ} (h : NumHyp n D Y J) : 1 ≤ Fintype.card Y := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ (by have := h.hn; exact_mod_cast (by omega : 1 ≤ n))
  exact_mod_cast h1.trans h.hb

lemma NumHyp.b_le_z {n : ℕ} (h : NumHyp n D Y J) :
    (Fintype.card Y : ℝ) ≤ Fintype.card (Fin D × Y) := by
  have hb := h.pos
  have hJ1 : 1 ≤ Fintype.card J := Fintype.card_pos
  rw [h.hJ, Fintype.card_prod, Fintype.card_fin] at hJ1
  have hD : 1 ≤ D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · subst h0; simp at hJ1
    · exact h0
  rw [card_prod_eq]
  have : (1 : ℝ) ≤ D := by exact_mod_cast hD
  nlinarith [(by exact_mod_cast hb : (1 : ℝ) ≤ Fintype.card Y)]

lemma NumHyp.z_ge_four {n : ℕ} (h : NumHyp n D Y J) : 4 ≤ Fintype.card (Fin D × Y) := by
  have h1 := h.b_le_z
  have h2 : (4 : ℝ) ≤ (n : ℝ) ^ 5 := by
    have : (4 : ℝ) ≤ n := by have := h.hn; exact_mod_cast (by omega : 4 ≤ n)
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) this 5]
  have : (4 : ℝ) ≤ Fintype.card (Fin D × Y) := by linarith [h.hb]
  exact_mod_cast this

/-- **One vector test** fails with probability at most `5 e^{−10n}`, for a relative design `ν` of
order `tdeg n` and precision `eps n` of unitaries (Haar `μH`), `NumHyp n` and a unit vector `x`. -/
lemma vec_test_fail (ν : FinLaw Ω) (Wr : Ω → Matrix J J ℂ)
    (hW : ∀ ω, Wr ω ∈ Matrix.unitaryGroup J ℂ) (σ : J ≃ Fin D × Y) (μH : Measure (UGrp J))
    (hμH : IsHaarProb μH) {n : ℕ} (hN : NumHyp n D Y J)
    (hD : RelDesign ν Wr μH (tdeg n) (eps n)) (l : Fin D) (x : Fin D × Y → ℂ)
    (hx : ∑ j, ‖x j‖ ^ 2 = 1) :
    ν.P {ω | (1 + 1 / (n : ℝ)) * (Fintype.card Y / (D * Fintype.card Y)) <
      vstat (bset l) x (Matrix.reindex σ σ (Wr ω))} ≤ 5 * Real.exp (-(10 * n)) := by
  have hz4 := hN.z_ge_four
  have hS1 : 1 ≤ (bset (Y := Y) l).card := by rw [card_bset]; exact hN.pos
  have hθ : (0 : ℝ) < 1 / (3 * n) := by
    have : (0 : ℝ) < n := by have := hN.hn; exact_mod_cast (by omega : 0 < n)
    positivity
  have hm : 1 ≤ 100 * n ^ 2 := by have := hN.hn; nlinarith
  have h := vec_fail_le ν Wr hW σ μH hμH (by unfold eps; positivity) hD hz4 (bset l) hS1 x hx
    hθ (by positivity : (0 : ℝ) ≤ 1 / n) hm le_rfl
  rw [card_bset, card_prod_eq] at h
  rw [hN.hJ, card_prod_eq] at h
  refine h.trans ?_
  have hz : ((D : ℝ) * Fintype.card Y) ≤ 2 ^ n := by rw [← card_prod_eq, ← hN.hJ]; exact hN.hz
  have hz1 : (1 : ℝ) ≤ D * Fintype.card Y := by
    have := hN.b_le_z; rw [card_prod_eq] at this
    linarith [(by exact_mod_cast hN.pos : (1 : ℝ) ≤ Fintype.card Y)]
  have hBv : ((Fintype.card Y : ℝ) * (∑ j, ‖x j‖) ^ 2) ^ (100 * n ^ 2) ≤
      ((Fintype.card Y : ℝ) * (D * Fintype.card Y)) ^ (100 * n ^ 2) := by
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := sum_norm_sq_le x hx
    rwa [card_prod_eq] at this
  have := vec_num hN.hn hz1 hz hN.hb (by positivity) hBv
  unfold eps
  exact this

/-- **One subspace test** fails with probability at most `8 e^{−10n}`, for a relative design `ν` of
order `tdeg n` and precision `eps n` of unitaries (Haar `μH`), `NumHyp n`, `|T| ≤ |Y|` and a
unitary `U`. -/
lemma sub_test_fail (ν : FinLaw Ω) (Wr : Ω → Matrix J J ℂ)
    (hW : ∀ ω, Wr ω ∈ Matrix.unitaryGroup J ℂ) (σ : J ≃ Fin D × Y) (μH : Measure (UGrp J))
    (hμH : IsHaarProb μH) {n : ℕ} (hN : NumHyp n D Y J)
    (hD : RelDesign ν Wr μH (tdeg n) (eps n)) (i : Fin D) (T : Finset (Fin D × Y))
    (hT : T.card ≤ Fintype.card Y) (U : Matrix (Fin D × Y) (Fin D × Y) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin D × Y) ℂ) :
    ν.P {ω | 2 * Real.sqrt Net.Cnet * Real.sqrt (Fintype.card Y / (D * Fintype.card Y)) <
      ‖dproj (bset i) * Matrix.reindex σ σ (Wr ω) * (U * dproj T * Uᴴ)‖} ≤
        8 * Real.exp (-(10 * n)) := by
  have hz4 := hN.z_ge_four
  have hn1 : 1 ≤ n := by have := hN.hn; omega
  set e := Nat.log 2 n + 4 with he
  have hlog1 := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hl1 : 16 * n ≤ 2 ^ (e + 1) := by
    rw [he, show Nat.log 2 n + 4 + 1 = (Nat.log 2 n).succ + 4 by omega, pow_add]; omega
  have hl2 : 2 ^ (e + 1) ≤ 32 * n := by
    rw [he, show Nat.log 2 n + 4 + 1 = Nat.log 2 n + 5 by omega, pow_add]; omega
  have hlt : 2 ^ e + 2 ^ e ≤ tdeg n := by
    unfold tdeg
    have : 2 ^ e + 2 ^ e = 2 ^ (e + 1) := by ring
    rw [this]
    nlinarith
  have hK : (0 : ℝ) < 2 * Real.sqrt Net.Cnet := by
    have : (0 : ℝ) < Net.Cnet := by unfold Net.Cnet; norm_num
    positivity
  have h := sub_fail_le ν Wr hW σ μH hμH (by unfold eps; positivity) hD hz4 (bset i) T
    hN.pos (card_bset i) hT U hU e hlt hK
  rw [hN.hJ, card_prod_eq] at h
  refine h.trans ?_
  have hz : ((D : ℝ) * Fintype.card Y) ≤ 2 ^ n := by rw [← card_prod_eq, ← hN.hJ]; exact hN.hz
  have hz1 : (1 : ℝ) ≤ D * Fintype.card Y := by
    have := hN.b_le_z; rw [card_prod_eq] at this
    linarith [(by exact_mod_cast hN.pos : (1 : ℝ) ≤ Fintype.card Y)]
  have hbz : (Fintype.card Y : ℝ) ≤ D * Fintype.card Y := by
    have := hN.b_le_z; rwa [card_prod_eq] at this
  have hPr : ‖U * dproj T * Uᴴ‖ ≤ 1 := norm_conj_dproj_le hU T
  have hs := sum_entries_le hPr
  rw [card_prod_eq] at hs
  have hBs : (D * (Fintype.card Y : ℝ)) * ((D * Fintype.card Y) *
      ∑ k, ∑ m, ‖(U * dproj T * Uᴴ) k m‖) ^ (2 * 2 ^ e) ≤
      (D * (Fintype.card Y : ℝ)) * ((D * Fintype.card Y) * (D * Fintype.card Y) ^ 2) ^
        (2 * 2 ^ e) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have := sub_num (by have := hN.hn; omega : 3 ≤ n) hz1 hz hN.hb hbz hl1 hl2 (by positivity) hBs
  unfold eps tdeg
  convert this using 3

/-- **The tests on `W` fail with probability at most `2 z³ · 8 e^{−10n}`** (a union bound over at
most `2 z³` tests), for a relative design `ν` of order `tdeg n` and precision `eps n` of unitaries
(Haar `μH`) and `NumHyp n`. -/
theorem P_not_WTests (ν : FinLaw Ω) (Wr : Ω → Matrix J J ℂ)
    (hW : ∀ ω, Wr ω ∈ Matrix.unitaryGroup J ℂ) (σ : J ≃ Fin D × Y) (μH : Measure (UGrp J))
    (hμH : IsHaarProb μH) {n : ℕ} (hN : NumHyp n D Y J)
    (hD : RelDesign ν Wr μH (tdeg n) (eps n)) (A : Matrix (Fin D × Y) (Fin D × Y) ℂ) :
    ν.P {ω | ¬ WTests A (Matrix.reindex σ σ (Wr ω)) (1 / n)} ≤
      2 * (Fintype.card J : ℝ) ^ 3 * (8 * Real.exp (-(10 * n))) := by
  set bad : (Fin D × Y) × Fin D → Set Ω := fun p =>
    {ω | (1 + 1 / (n : ℝ)) * (Fintype.card Y / (D * Fintype.card Y)) <
      vstat (bset p.2) (eV (herm_conjT_mul_self A) p.1) (Matrix.reindex σ σ (Wr ω))} with hbad
  have hsub : {ω | ¬ WTests A (Matrix.reindex σ σ (Wr ω)) (1 / n)} ⊆ ⋃ p, bad p := by
    intro ω hω
    simp only [Set.mem_setOf_eq, WTests, not_forall, not_le] at hω
    obtain ⟨ν', l, h⟩ := hω
    exact Set.mem_iUnion.2 ⟨(ν', l), h⟩
  refine (ν.P_mono hsub).trans ((ν.P_union_le bad).trans ?_)
  have h1 : ∀ p, ν.P (bad p) ≤ 5 * Real.exp (-(10 * n)) := fun p =>
    vec_test_fail ν Wr hW σ μH hμH hN hD p.2 _ (sumSq_eV _ p.1)
  calc ∑ p, ν.P (bad p) ≤ ∑ _p : (Fin D × Y) × Fin D, 5 * Real.exp (-(10 * n)) :=
        Finset.sum_le_sum fun p _ => h1 p
    _ = (Fintype.card ((Fin D × Y) × Fin D) : ℝ) * (5 * Real.exp (-(10 * n))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (Fintype.card J : ℝ) ^ 3 * (8 * Real.exp (-(10 * n))) := by
        have hc : (Fintype.card ((Fin D × Y) × Fin D) : ℝ) ≤ (Fintype.card J : ℝ) ^ 3 := by
          rw [Fintype.card_prod, hN.hJ, Fintype.card_fin]
          push_cast
          have hb := hN.b_le_z
          have hD : (D : ℝ) ≤ Fintype.card (Fin D × Y) := by
            rw [card_prod_eq]
            nlinarith [(by exact_mod_cast hN.pos : (1 : ℝ) ≤ Fintype.card Y),
              (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
          have hz1 : (1 : ℝ) ≤ Fintype.card (Fin D × Y) := by
            linarith [(by exact_mod_cast hN.pos : (1 : ℝ) ≤ Fintype.card Y)]
          calc (Fintype.card (Fin D × Y) : ℝ) * D ≤ (Fintype.card (Fin D × Y) : ℝ) *
                Fintype.card (Fin D × Y) := mul_le_mul_of_nonneg_left hD (by positivity)
            _ ≤ (Fintype.card (Fin D × Y) : ℝ) ^ 3 := by nlinarith
        have he : 0 ≤ Real.exp (-(10 * n)) := (Real.exp_pos _).le
        nlinarith [pow_nonneg (Nat.cast_nonneg (Fintype.card J) : (0 : ℝ) ≤ _) 3]

/-- **The choice of `W`.** -/
theorem exists_W (ν : FinLaw Ω) (Wr : Ω → Matrix J J ℂ)
    (hW : ∀ ω, Wr ω ∈ Matrix.unitaryGroup J ℂ) (σ : J ≃ Fin D × Y) (μH : Measure (UGrp J))
    (hμH : IsHaarProb μH) {n : ℕ} (hN : NumHyp n D Y J)
    (hD : RelDesign ν Wr μH (tdeg n) (eps n)) (A : Matrix (Fin D × Y) (Fin D × Y) ℂ) :
    ∃ ω, ν.w ω ≠ 0 ∧ WTests A (Matrix.reindex σ σ (Wr ω)) (1 / n) := by
  have hP := (P_not_WTests ν Wr hW σ μH hμH hN hD A).trans_lt
    (union_num (by have := hN.hn; omega) (Nat.cast_nonneg _) hN.hz)
  obtain ⟨ω, hω, hgood⟩ := ν.exists_good _ hP
  simp only [Set.mem_setOf_eq, not_not] at hgood
  exact ⟨ω, hω, hgood⟩

/-- **The tests on `V` fail with probability at most `2 z³ · 8 e^{−10n}`**, for every fixed `W`,
for a relative design `ν` of order `tdeg n` and precision `eps n` of unitaries (Haar `μH`) and
`NumHyp n`. -/
theorem P_not_VTests (ν : FinLaw Ω) (Wr : Ω → Matrix J J ℂ)
    (hW : ∀ ω, Wr ω ∈ Matrix.unitaryGroup J ℂ) (σ : J ≃ Fin D × Y) (μH : Measure (UGrp J))
    (hμH : IsHaarProb μH) {n : ℕ} (hN : NumHyp n D Y J)
    (hD : RelDesign ν Wr μH (tdeg n) (eps n)) (A W : Matrix (Fin D × Y) (Fin D × Y) ℂ) :
    ν.P {ω | ¬ VTests A W (Matrix.reindex σ σ (Wr ω)) (1 / n) (2 * Real.sqrt Net.Cnet)} ≤
      2 * (Fintype.card J : ℝ) ^ 3 * (8 * Real.exp (-(10 * n))) := by
  set badv : Fin D × ((Fin D × Y) × Fin D) → Set Ω := fun p =>
    {ω | (1 + 1 / (n : ℝ)) * (Fintype.card Y / (D * Fintype.card Y)) <
      vstat (bset p.2.2) (eV (herm_Acol A W p.1) p.2.1) (Matrix.reindex σ σ (Wr ω))} with hbadv
  set bads : Fin D × Fin D → Set Ω := fun p =>
    {ω | 2 * Real.sqrt Net.Cnet * Real.sqrt (Fintype.card Y / (D * Fintype.card Y)) <
      ‖dproj (bset p.2) * Matrix.reindex σ σ (Wr ω) * rproj (herm_Acol A W p.1)‖} with hbads
  have hT : ∀ l : Fin D, (esupp (herm_Acol A W l)).card ≤ Fintype.card Y := by
    intro l
    refine (card_esupp_le _ rfl).trans ?_
    rw [Acol, ← card_bset (Y := Y) l]
    exact rank_mul_dproj_le _ _
  have hz1 : (1 : ℝ) ≤ Fintype.card (Fin D × Y) := by
    have := hN.b_le_z
    linarith [(by exact_mod_cast hN.pos : (1 : ℝ) ≤ Fintype.card Y)]
  have hDz : (D : ℝ) ≤ Fintype.card (Fin D × Y) := by
    rw [card_prod_eq]
    nlinarith [(by exact_mod_cast hN.pos : (1 : ℝ) ≤ Fintype.card Y),
      (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have hsub : {ω | ¬ VTests A W (Matrix.reindex σ σ (Wr ω)) (1 / n) (2 * Real.sqrt Net.Cnet)} ⊆
      (⋃ p, badv p) ∪ ⋃ p, bads p := by
    intro ω hω
    simp only [Set.mem_setOf_eq, VTests, not_forall, not_and_or, not_le] at hω
    obtain ⟨l, h | h⟩ := hω
    · obtain ⟨ν', i, h⟩ := h
      exact Or.inl (Set.mem_iUnion.2 ⟨(l, (ν', i)), h⟩)
    · obtain ⟨i, h⟩ := h
      exact Or.inr (Set.mem_iUnion.2 ⟨(l, i), h⟩)
  refine (ν.P_mono hsub).trans ((ν.P_union_two _ _).trans ?_)
  have h1 : ν.P (⋃ p, badv p) ≤
      (Fintype.card (Fin D × ((Fin D × Y) × Fin D)) : ℝ) * (8 * Real.exp (-(10 * n))) := by
    refine (ν.P_union_le badv).trans ?_
    calc ∑ p, ν.P (badv p) ≤ ∑ _p : Fin D × ((Fin D × Y) × Fin D), 8 * Real.exp (-(10 * n)) :=
          Finset.sum_le_sum fun p _ => (vec_test_fail ν Wr hW σ μH hμH hN hD p.2.2 _
            (sumSq_eV _ p.2.1)).trans (by linarith [Real.exp_pos (-(10 * (n : ℝ)))])
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ν.P (⋃ p, bads p) ≤
      (Fintype.card (Fin D × Fin D) : ℝ) * (8 * Real.exp (-(10 * n))) := by
    refine (ν.P_union_le bads).trans ?_
    calc ∑ p, ν.P (bads p) ≤ ∑ _p : Fin D × Fin D, 8 * Real.exp (-(10 * n)) :=
          Finset.sum_le_sum fun p _ => by
            simp only [hbads, rproj]
            exact sub_test_fail ν Wr hW σ μH hμH hN hD p.2 _ (hT p.1) _ (eU_mem _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Fin D × ((Fin D × Y) × Fin D)) : ℝ) +
      (Fintype.card (Fin D × Fin D) : ℝ) ≤ 2 * (Fintype.card J : ℝ) ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [hN.hJ]
    set z : ℝ := (Fintype.card (Fin D × Y) : ℝ) with hzdef
    have hz0 : 0 ≤ z := by positivity
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have e2 : (D : ℝ) * (Fintype.card Y : ℝ) = z := by rw [hzdef, card_prod_eq]
    have h3 : (D : ℝ) * ((D : ℝ) * (Fintype.card Y : ℝ) * D) ≤ z ^ 3 := by
      rw [show (D : ℝ) * ((D : ℝ) * (Fintype.card Y : ℝ) * D) = D * D * (D * Fintype.card Y) by
        ring, e2]
      have : (D : ℝ) * D ≤ z * z := mul_le_mul hDz hDz hD0 hz0
      nlinarith
    have h4 : (D : ℝ) * D ≤ z ^ 3 := by nlinarith
    nlinarith
  have he : 0 ≤ Real.exp (-(10 * n)) := (Real.exp_pos _).le
  calc ν.P (⋃ p, badv p) + ν.P (⋃ p, bads p)
      ≤ ((Fintype.card (Fin D × ((Fin D × Y) × Fin D)) : ℝ) +
          (Fintype.card (Fin D × Fin D) : ℝ)) * (8 * Real.exp (-(10 * n))) := by
        nlinarith
    _ ≤ 2 * (Fintype.card J : ℝ) ^ 3 * (8 * Real.exp (-(10 * n))) :=
        mul_le_mul_of_nonneg_right hc (by positivity)

/-- **The choice of `V`.** -/
theorem exists_V (ν : FinLaw Ω) (Wr : Ω → Matrix J J ℂ)
    (hW : ∀ ω, Wr ω ∈ Matrix.unitaryGroup J ℂ) (σ : J ≃ Fin D × Y) (μH : Measure (UGrp J))
    (hμH : IsHaarProb μH) {n : ℕ} (hN : NumHyp n D Y J)
    (hD : RelDesign ν Wr μH (tdeg n) (eps n)) (A W : Matrix (Fin D × Y) (Fin D × Y) ℂ) :
    ∃ ω, ν.w ω ≠ 0 ∧
      VTests A W (Matrix.reindex σ σ (Wr ω)) (1 / n) (2 * Real.sqrt Net.Cnet) := by
  have hP := (P_not_VTests ν Wr hW σ μH hμH hN hD A W).trans_lt
    (union_num (by have := hN.hn; omega) (Nat.cast_nonneg _) hN.hz)
  obtain ⟨ω, hω, hgood⟩ := ν.exists_good _ hP
  simp only [Set.mem_setOf_eq, not_not] at hgood
  exact ⟨ω, hω, hgood⟩

/-- **The joint failure probability of two independent draws.** The first draw gives `W` and the
second `V`; the tests of `V` are taken with any matrix `Wf` determined by the first draw. All
tests pass except with probability at most `2 · 2 z³ · 8 e^{−10n}`, for a relative design `ν` of
order `tdeg n` and precision `eps n` of unitaries (Haar `μH`) and `NumHyp n`. -/
theorem P_not_tests_pair (ν : FinLaw Ω) (Wr : Ω → Matrix J J ℂ)
    (hW : ∀ ω, Wr ω ∈ Matrix.unitaryGroup J ℂ) (σ : J ≃ Fin D × Y) (μH : Measure (UGrp J))
    (hμH : IsHaarProb μH) {n : ℕ} (hN : NumHyp n D Y J)
    (hD : RelDesign ν Wr μH (tdeg n) (eps n)) (A : Matrix (Fin D × Y) (Fin D × Y) ℂ)
    (Wf : Ω → Matrix (Fin D × Y) (Fin D × Y) ℂ) :
    (FinLaw.bind ν (fun _ => ν)).P {p | ¬ (WTests A (Matrix.reindex σ σ (Wr p.1)) (1 / n) ∧
      VTests A (Wf p.1) (Matrix.reindex σ σ (Wr p.2)) (1 / n) (2 * Real.sqrt Net.Cnet))} ≤
      2 * (2 * (Fintype.card J : ℝ) ^ 3 * (8 * Real.exp (-(10 * n)))) := by
  have hsub : {p : Ω × Ω | ¬ (WTests A (Matrix.reindex σ σ (Wr p.1)) (1 / n) ∧
      VTests A (Wf p.1) (Matrix.reindex σ σ (Wr p.2)) (1 / n) (2 * Real.sqrt Net.Cnet))} ⊆
      {p | ¬ WTests A (Matrix.reindex σ σ (Wr p.1)) (1 / n)} ∪
      {p | ¬ VTests A (Wf p.1) (Matrix.reindex σ σ (Wr p.2)) (1 / n)
        (2 * Real.sqrt Net.Cnet)} := by
    intro p hp
    by_cases h1 : WTests A (Matrix.reindex σ σ (Wr p.1)) (1 / n)
    · exact Or.inr fun h2 => hp ⟨h1, h2⟩
    · exact Or.inl h1
  refine (FinLaw.P_mono _ hsub).trans ((FinLaw.P_union_two _ _ _).trans ?_)
  have h1 := P_not_WTests ν Wr hW σ μH hμH hN hD A
  have h2 : (FinLaw.bind ν (fun _ => ν)).P {p : Ω × Ω | ¬ VTests A (Wf p.1)
      (Matrix.reindex σ σ (Wr p.2)) (1 / n) (2 * Real.sqrt Net.Cnet)} ≤
      2 * (Fintype.card J : ℝ) ^ 3 * (8 * Real.exp (-(10 * n))) :=
    FinLaw.P_bind_le _ _ _ fun a _ => P_not_VTests ν Wr hW σ μH hμH hN hD A (Wf a)
  have h3 : (FinLaw.bind ν (fun _ => ν)).P
      {p : Ω × Ω | ¬ WTests A (Matrix.reindex σ σ (Wr p.1)) (1 / n)} =
      ν.P {ω | ¬ WTests A (Matrix.reindex σ σ (Wr ω)) (1 / n)} :=
    FinLaw.P_fst ν (fun _ => ν) (fun a => ¬ WTests A (Matrix.reindex σ σ (Wr a)) (1 / n))
  rw [h3]
  linarith

end Choice

/-! ### The design parameters -/

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h1
  linarith

/-- **The qubit range of the design.** For `t = 100 n²`, `A (log₂(4t) + 1) ≤ c₁ (n − 1)` once
`1 ≤ A`, `0 < c₁`, `n ≥ 400` and `n ≥ (26 A / c₁)²`. -/
lemma range_le {A c₁ : ℝ} (hA : 1 ≤ A) (hc : 0 < c₁) {n : ℕ} (hn : 400 ≤ n)
    (hn2 : (26 * A / c₁) ^ 2 ≤ n) :
    A * (Real.logb 2 (4 * (tdeg n : ℝ)) + 1) ≤ c₁ * ((n : ℝ) - 1) := by
  have hx400 : (400 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0 : ℝ) < n := by linarith
  have ht : 4 * (tdeg n : ℝ) = 400 * (n : ℝ) ^ 2 := by unfold tdeg; push_cast; ring
  have hcube : 400 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
  have hlog : Real.log (400 * (n : ℝ) ^ 2) ≤ 3 * Real.log n := by
    have e := Real.log_pow (n : ℝ) 3
    push_cast at e
    rw [← e]
    exact Real.log_le_log (by positivity) hcube
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hsx : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hlogb : Real.logb 2 (400 * (n : ℝ) ^ 2) ≤ 12 * Real.sqrt n := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have := log_le_two_sqrt hx0
    nlinarith
  have hs1 : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hsA : 26 * A / c₁ ≤ Real.sqrt n := by
    have := Real.sqrt_le_sqrt hn2
    rwa [Real.sqrt_sq (by positivity)] at this
  have hsA' : 26 * A ≤ c₁ * Real.sqrt n := by
    rw [div_le_iff₀ hc] at hsA; linarith
  have hxx : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hx0.le
  rw [ht]
  calc A * (Real.logb 2 (400 * (n : ℝ) ^ 2) + 1) ≤ A * (12 * Real.sqrt n + 1) := by
        gcongr
    _ ≤ 13 * A * Real.sqrt n := by nlinarith
    _ ≤ c₁ * (n : ℝ) / 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hsA') hsx]
    _ ≤ c₁ * ((n : ℝ) - 1) := by nlinarith

/-- The circuit length used for order `t = 100 n²` and precision `2^{−(400 n³ + 16 n)}`. -/
noncomputable def dlen (C A : ℝ) (n : ℕ) : ℕ := ⌈C⌉₊ * 41700 ^ ⌈A⌉₊ * (n + 1) ^ (6 * ⌈A⌉₊)

/-- The word-length constant of the balancing lemma. -/
noncomputable def wconst (C A : ℝ) : ℕ := ⌈C⌉₊ * 41700 ^ ⌈A⌉₊ + 6 * ⌈A⌉₊

lemma dlen_le (C A : ℝ) (n : ℕ) : dlen C A n ≤ wconst C A * (n + 1) ^ wconst C A := by
  unfold dlen wconst
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

/-- **The design length.** One length, polynomial in `n`, meets the length condition of the design
for `1 ≤ A`, `0 < C`, `1 ≤ n` and every `q' + 2 ≤ n`. -/
lemma length_le {C A : ℝ} (hA : 1 ≤ A) {n q' : ℕ} (hn : 1 ≤ n) (hq : q' + 2 ≤ n) (hC : 0 < C) :
    C * (((q' : ℝ) + 2) * (tdeg n : ℝ) * (1 + Real.log (1 / eps n))) ^ A ≤ dlen C A n := by
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (q' : ℝ) + 2 ≤ n := by exact_mod_cast hq
  have e1 : 1 / eps n = 2 ^ (400 * n ^ 3 + 16 * n) := by
    unfold eps; rw [_root_.one_div_pow, one_div_one_div]
  have hk : Real.log (1 / eps n) ≤ 416 * (n : ℝ) ^ 3 := by
    rw [e1, Real.log_pow]
    have hl := Real.log_two_lt_d9
    have hl0 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    push_cast
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hx1
    have hnn : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left (one_le_pow₀ hx1 : (1 : ℝ) ≤ (n : ℝ) ^ 2)
        (by positivity : (0 : ℝ) ≤ n)
      nlinarith
    have : (400 * (n : ℝ) ^ 3 + 16 * n) ≤ 416 * (n : ℝ) ^ 3 := by nlinarith
    have h0 : 0 ≤ 400 * (n : ℝ) ^ 3 + 16 * n := by positivity
    norm_num at hl
    nlinarith
  have hk0 : 0 ≤ Real.log (1 / eps n) := by
    apply Real.log_nonneg
    rw [e1]; exact one_le_pow₀ (by norm_num)
  have ht : (tdeg n : ℝ) = 100 * (n : ℝ) ^ 2 := by unfold tdeg; push_cast; ring
  have hX0 : 0 ≤ ((q' : ℝ) + 2) * (tdeg n : ℝ) * (1 + Real.log (1 / eps n)) := by positivity
  have hXle : ((q' : ℝ) + 2) * (tdeg n : ℝ) * (1 + Real.log (1 / eps n)) ≤
      41700 * ((n : ℝ) + 1) ^ 6 := by
    rw [ht]
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hx1
    calc ((q' : ℝ) + 2) * (100 * (n : ℝ) ^ 2) * (1 + Real.log (1 / eps n))
        ≤ (n : ℝ) * (100 * (n : ℝ) ^ 2) * (417 * (n : ℝ) ^ 3) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hq' (by positivity)) (by linarith)
            (by positivity) (by positivity)
      _ = 41700 * (n : ℝ) ^ 6 := by ring
      _ ≤ 41700 * ((n : ℝ) + 1) ^ 6 := by gcongr; linarith
  have hY1 : (1 : ℝ) ≤ 41700 * ((n : ℝ) + 1) ^ 6 := by
    have := one_le_pow₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (n := 6)
    linarith
  have h1 := Real.rpow_le_rpow hX0 hXle (by linarith : (0 : ℝ) ≤ A)
  have h2 : (41700 * ((n : ℝ) + 1) ^ 6) ^ A ≤ (41700 * ((n : ℝ) + 1) ^ 6) ^ ((⌈A⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (Nat.le_ceil A)
  rw [Real.rpow_natCast] at h2
  have h3 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  unfold dlen
  push_cast
  calc C * (((q' : ℝ) + 2) * (tdeg n : ℝ) * (1 + Real.log (1 / eps n))) ^ A
      ≤ C * (41700 * ((n : ℝ) + 1) ^ 6) ^ ⌈A⌉₊ :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hC.le
    _ ≤ (⌈C⌉₊ : ℝ) * (41700 * ((n : ℝ) + 1) ^ 6) ^ ⌈A⌉₊ :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (⌈C⌉₊ : ℝ) * 41700 ^ ⌈A⌉₊ * ((n : ℝ) + 1) ^ (6 * ⌈A⌉₊) := by
        rw [mul_pow, ← pow_mul]; ring

/-! ### The balancing lemma -/

/-- **The balancing bounds** for the words `wV, wW` and the identification `σ`:
every cell of `B = V A Wᴴ` has `‖B_{il}‖ ≤ C_op ‖A‖/√D` and `τ_b(B_{il}) ≤ (1 + 1/n) τ_z(A)/√D`. -/
def Flat (n : ℕ) {q' D : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (σ : Bits (Fin (q' + 2)) ≃ Fin D × Y) (A : Matrix (Fin D × Y) (Fin D × Y) ℂ)
    (wV wW : List (Gate (Fin (q' + 2)))) : Prop :=
  ∀ i l : Fin D,
    ‖cell (Matrix.reindex σ σ (Circ.listOp wV) * A *
        (Matrix.reindex σ σ (Circ.listOp wW))ᴴ) i l‖ ≤
      2 * Real.sqrt Net.Cnet * ‖A‖ / Real.sqrt D ∧
    fnorm (cell (Matrix.reindex σ σ (Circ.listOp wV) * A *
        (Matrix.reindex σ σ (Circ.listOp wW))ᴴ) i l) / Real.sqrt (Fintype.card Y) ≤
      (1 + 1 / (n : ℝ)) * (fnorm A / Real.sqrt (D * Fintype.card Y)) / Real.sqrt D

/-- The constants of the design input `ct_design`. -/
noncomputable def ctC : ℝ := Classical.choose ct_design

/-- The exponent of the design input `ct_design`. -/
noncomputable def ctA : ℝ := Classical.choose (Classical.choose_spec ct_design)

lemma ct_spec : 0 < ctC ∧ 1 ≤ ctA ∧ ∀ (q' t L : ℕ) (ε : ℝ), 1 ≤ t → 0 < ε → ε ≤ 1 →
    ctA * (Real.logb 2 (4 * t) + 1) ≤ (q' : ℝ) + 2 →
    ctC * (((q' : ℝ) + 2) * t * (1 + Real.log (1 / ε))) ^ ctA ≤ L →
    ∀ μH : Measure (UGrp (Bits (Fin (q' + 2)))), IsHaarProb μH →
      RelDesign (rcLaw q' 10 L) (rcOp ctGate) μH t ε :=
  Classical.choose_spec (Classical.choose_spec ct_design)

/-- **The length of the design walk** of the balancing lemma (`dlen`, polynomial in `n`). -/
noncomputable def walkLen (n : ℕ) : ℕ := dlen ctC ctA n

/-- **The word-length constant** of the balancing lemma: words have length at most
`C_w (n + 1)^{C_w}`. -/
noncomputable def CwW : ℕ := wconst ctC ctA

lemma walkLen_le (n : ℕ) : walkLen n ≤ CwW * (n + 1) ^ CwW := dlen_le ctC ctA n

/-- **The proposal law of a pair of words**: two independent random circuits of length `L` (the
first gives `W`, the second `V`). -/
noncomputable def pairLaw (q' L : ℕ) : FinLaw (RCSamp q' 10 L × RCSamp q' 10 L) :=
  FinLaw.bind (rcLaw q' 10 L) (fun _ => rcLaw q' 10 L)

/-- The threshold of the balancing lemma. -/
noncomputable def nBal (c₁ : ℝ) : ℕ := max 307200 ⌈(26 * ctA / c₁) ^ 2⌉₊

/-- For `0 < c₁`, `n ≥ nBal c₁`, `c₁ (n − 1) ≤ q' + 2 ≤ n` and `n⁵ ≤ |Y|`, the design walk is a
relative design of the order and precision of the balancing lemma, and the numerical hypotheses
hold. -/
lemma design_setup {c₁ : ℝ} (hc₁ : 0 < c₁) {n : ℕ} (hn : nBal c₁ ≤ n) {q' D : ℕ} {Y : Type}
    [Fintype Y] [DecidableEq Y] (σ : Bits (Fin (q' + 2)) ≃ Fin D × Y)
    (hlo : c₁ * ((n : ℝ) - 1) ≤ (q' : ℝ) + 2) (hhi : q' + 2 ≤ n)
    (hb : (n : ℝ) ^ 5 ≤ Fintype.card Y) :
    ∃ μH : Measure (UGrp (Bits (Fin (q' + 2)))), IsHaarProb μH ∧
      RelDesign (rcLaw q' 10 (walkLen n)) (rcOp ctGate) μH (tdeg n) (eps n) ∧
      NumHyp n D Y (Bits (Fin (q' + 2))) := by
  obtain ⟨hC, hA, hdes⟩ := ct_spec
  have hn1 : 307200 ≤ n := le_of_max_le_left hn
  have hn2 : (26 * ctA / c₁) ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  obtain ⟨μH, hμH⟩ := haar_exists (Bits (Fin (q' + 2)))
  refine ⟨μH, hμH, ?_, ?_⟩
  · refine hdes q' (tdeg n) (walkLen n) (eps n) ?_ (by unfold eps; positivity)
      (by unfold eps; exact pow_le_one₀ (by norm_num) (by norm_num)) ?_ ?_ μH hμH
    · unfold tdeg; have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega); omega
    · exact (range_le hA hc₁ (by omega) hn2).trans hlo
    · exact length_le hA (by omega) hhi hC
  · exact
      { hn := hn1
        hJ := Fintype.card_congr σ
        hz := by
          have : Fintype.card (Bits (Fin (q' + 2))) = 2 ^ (q' + 2) := by simp [Bits]
          rw [this]; push_cast
          exact pow_le_pow_right₀ (by norm_num) hhi
        hb := hb }

/-- **Passing words are flat.** For `1 ≤ n` and `n⁵ ≤ |Y|`: if the tests on `W` hold for the
random circuit `ω_W` and the tests on `V` hold for `ω_V` (taken with the actual word matrix of
`ω_W`), the actual words satisfy the balancing bounds. The tests do not see the unimodular
scalars of the random circuits. -/
lemma flat_of_tests {n q' D L : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (σ : Bits (Fin (q' + 2)) ≃ Fin D × Y) (hn : 1 ≤ n) (hb : (n : ℝ) ^ 5 ≤ Fintype.card Y)
    (A : Matrix (Fin D × Y) (Fin D × Y) ℂ) (ωW ωV : RCSamp q' 10 L)
    (hWt : WTests A (Matrix.reindex σ σ (rcOp ctGate ωW)) (1 / n))
    (hVt : VTests A (Matrix.reindex σ σ (Circ.listOp (rcWord ωW)))
      (Matrix.reindex σ σ (rcOp ctGate ωV)) (1 / n) (2 * Real.sqrt Net.Cnet)) :
    Flat n σ A (rcWord ωV) (rcWord ωW) := by
  obtain ⟨cW, hcW, heW⟩ := rcOp_eq_listOp ωW
  rw [heW, reindex_smul', wtests_smul_iff _ _ _ hcW] at hWt
  obtain ⟨cV, hcV, heV⟩ := rcOp_eq_listOp ωV
  rw [heV, reindex_smul', vtests_smul_iff _ _ _ _ _ hcV] at hVt
  intro i l
  have hK : (0 : ℝ) < 2 * Real.sqrt Net.Cnet := by
    have : (0 : ℝ) < Net.Cnet := by unfold Net.Cnet; norm_num
    positivity
  have hWu : Matrix.reindex σ σ (Circ.listOp (rcWord ωW)) ∈ Matrix.unitaryGroup (Fin D × Y) ℂ :=
    Tr.reindex_mem_unitaryGroup σ (listOp_mem' _)
  obtain ⟨h1, h2⟩ := block_bounds A _ _ (by positivity) hWt hVt hWu i l
  have hDr : (0 : ℝ) < D := by exact_mod_cast (σ fun _ => false).1.pos
  have hbr : (0 : ℝ) < Fintype.card Y := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hn)
    linarith
  have hsD := Real.sqrt_pos.2 hDr
  have hsb := Real.sqrt_pos.2 hbr
  have hDD : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hDr.le
  have e1 : (Fintype.card Y : ℝ) / (D * Fintype.card Y) = 1 / D := by
    field_simp
  constructor
  · rw [e1, Real.sqrt_div' 1 hDr.le, Real.sqrt_one] at h1
    calc _ ≤ _ := h1
      _ = 2 * Real.sqrt Net.Cnet * ‖A‖ / Real.sqrt D := by ring
  · rw [e1] at h2
    have hγ : 0 ≤ 1 + 1 / (n : ℝ) := by positivity
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (fnorm_nonneg _), ← mul_pow,
      Real.sqrt_sq (mul_nonneg (by positivity) (fnorm_nonneg A) :
        (0 : ℝ) ≤ (1 + 1 / (n : ℝ)) * (1 / D) * fnorm A)] at h3
    rw [Real.sqrt_mul hDr.le, div_le_iff₀ hsb]
    calc _ ≤ (1 + 1 / (n : ℝ)) * (1 / D) * fnorm A := h3
      _ = (1 + 1 / (n : ℝ)) * (fnorm A / (Real.sqrt D * Real.sqrt (Fintype.card Y))) /
            Real.sqrt D * Real.sqrt (Fintype.card Y) := by
          have hsD' : Real.sqrt D ≠ 0 := hsD.ne'
          have hsb' : Real.sqrt (Fintype.card Y) ≠ 0 := hsb.ne'
          conv_lhs => rw [← hDD]
          field_simp
          try ring

/-- **The balancing lemma with explicit constants**. For `0 < c₁`, `n ≥ nBal c₁`,
`c₁ (n − 1) ≤ q' + 2 ≤ n` and `n⁵ ≤ |Y|`, every complex matrix `A` has physical Clifford+T words
`wV, wW` of length at most `C_w (n+1)^{C_w}` satisfying the balancing bounds. -/
theorem two_sided_balancing_words : ∀ c₁ : ℝ, 0 < c₁ →
    ∀ n ≥ nBal c₁, ∀ (q' D : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y]
      (σ : Bits (Fin (q' + 2)) ≃ Fin D × Y),
      c₁ * ((n : ℝ) - 1) ≤ (q' : ℝ) + 2 → q' + 2 ≤ n → (n : ℝ) ^ 5 ≤ Fintype.card Y →
      ∀ A : Matrix (Fin D × Y) (Fin D × Y) ℂ, ∃ wV wW : List (Gate (Fin (q' + 2))),
        wV.length ≤ CwW * (n + 1) ^ CwW ∧ wW.length ≤ CwW * (n + 1) ^ CwW ∧ Flat n σ A wV wW := by
  intro c₁ hc₁ n hn q' D Y _ _ σ hlo hhi hb A
  obtain ⟨μH, hμH, hdesn, hN⟩ := design_setup hc₁ hn σ hlo hhi hb
  obtain ⟨ωW, -, hWt⟩ := exists_W (rcLaw q' 10 (walkLen n)) (rcOp ctGate) rcOp_mem σ μH hμH
    hN hdesn A
  obtain ⟨ωV, -, hVt⟩ := exists_V (rcLaw q' 10 (walkLen n)) (rcOp ctGate) rcOp_mem σ μH hμH
    hN hdesn A (Matrix.reindex σ σ (Circ.listOp (rcWord ωW)))
  exact ⟨rcWord ωV, rcWord ωW, (rcWord_length_le ωV).trans (walkLen_le n),
    (rcWord_length_le ωW).trans (walkLen_le n),
    flat_of_tests σ (by have := hN.hn; omega) hb A ωW ωV hWt hVt⟩

/-- **The two-sided block balancing lemma.** There are absolute constants `C_op`
and `C_w`. For every `c₁ > 0` there is `n₀` such that, for `n ≥ n₀`, `b = |Y| ≥ n⁵`, a data index
`Fin D × Y` identified with `q' + 2` qubits (`z = D b = 2^{q'+2}`) and `c₁ (n − 1) ≤ q' + 2 ≤ n`
(that is, `d^{c₁} ≤ z ≤ 2d` with `n = 1 + log₂ d`), every complex `z`-by-`z` matrix `A` has
physical Clifford+T words `wV, wW` of length at most `C_w (n+1)^{C_w}` whose actual matrices
`V, W` satisfy the balancing bounds for every cell of `B = V A W†`:
`‖B_{il}‖ ≤ C_op ‖A‖/√D` and `τ_b(B_{il}) ≤ (1 + 1/n) τ_z(A)/√D`, with `τ_k(M) = ‖M‖_F/√k`. -/
theorem two_sided_balancing_explicit : ∃ Cw : ℕ, ∀ c₁ : ℝ, 0 < c₁ →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (q' D : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y]
      (σ : Bits (Fin (q' + 2)) ≃ Fin D × Y),
      c₁ * ((n : ℝ) - 1) ≤ (q' : ℝ) + 2 → q' + 2 ≤ n → (n : ℝ) ^ 5 ≤ Fintype.card Y →
      ∀ A : Matrix (Fin D × Y) (Fin D × Y) ℂ, ∃ wV wW : List (Gate (Fin (q' + 2))),
        wV.length ≤ Cw * (n + 1) ^ Cw ∧ wW.length ≤ Cw * (n + 1) ^ Cw ∧
        ∀ i l : Fin D,
          ‖cell (Matrix.reindex σ σ (Circ.listOp wV) * A *
              (Matrix.reindex σ σ (Circ.listOp wW))ᴴ) i l‖ ≤
            2 * Real.sqrt Net.Cnet * ‖A‖ / Real.sqrt D ∧
          fnorm (cell (Matrix.reindex σ σ (Circ.listOp wV) * A *
              (Matrix.reindex σ σ (Circ.listOp wW))ᴴ) i l) / Real.sqrt (Fintype.card Y) ≤
            (1 + 1 / (n : ℝ)) * (fnorm A / Real.sqrt (D * Fintype.card Y)) / Real.sqrt D :=
  ⟨CwW, fun c₁ hc₁ => ⟨nBal c₁, two_sided_balancing_words c₁ hc₁⟩⟩

/-- `2 · 2 z³ · 8 e^{−10n} ≤ 1/2` for `0 ≤ z ≤ 2^n` and `n ≥ 2`. -/
lemma pair_num {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 2 ^ n) :
    2 * (2 * z ^ 3 * (8 * Real.exp (-(10 * n)))) ≤ 1 / 2 := by
  have h1 : z ^ 3 ≤ (8 : ℝ) ^ n := by
    calc z ^ 3 ≤ ((2 : ℝ) ^ n) ^ 3 := pow_le_pow_left₀ hz0 hz 3
      _ = (8 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : Real.exp (-(10 * n)) = (Real.exp (-10)) ^ n := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h3 : Real.exp (-10) < 1 / 128 := by
    have := Real.exp_one_gt_d9
    have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    have : (128 : ℝ) < Real.exp 10 := by
      rw [h10]
      calc (128 : ℝ) < 2.7182818283 ^ 10 := by norm_num
        _ < Real.exp 1 ^ 10 := by gcongr
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith
  have h4 : (8 : ℝ) ^ n * Real.exp (-10) ^ n ≤ (1 / 16) ^ n := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [Real.exp_pos (-10)]
  have h5 : (1 / 16 : ℝ) ^ n ≤ 1 / 256 := by
    calc (1 / 16 : ℝ) ^ n ≤ (1 / 16) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ = 1 / 256 := by norm_num
  rw [h2]
  have : z ^ 3 * Real.exp (-10) ^ n ≤ 1 / 256 := by
    calc z ^ 3 * Real.exp (-10) ^ n ≤ (8 : ℝ) ^ n * Real.exp (-10) ^ n :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 1 / 256 := h4.trans h5
  nlinarith

/-- **The constant `C_bal` of the balancing lemma, made explicit**: `C_bal = 1/16`. The lemma
leaves it unspecified (failure probability at most `C_bal z³ d^{−9}`); with this value the
failure bound `2·(2z³·8e^{−10n})` of `two_sided_balancing_prob` is at most `C_bal z³ d^{−9}`,
`d = 2^{n−1}` (`pair_num_d`), which is the failure bound of the lemma in its stated form
(`two_sided_balancing_prob_d`). -/
noncomputable def Cbal : ℝ := 1 / 16

/-- `2 · 2 z³ · 8 e^{−10n} ≤ C_bal z³ d^{−9}` with `d = 2^{n−1}` and `C_bal = 1/16`, for `n ≥ 1`
and `z ≥ 0` (since `e^{10} ≥ 2^9`, `32 e^{−10n} ≤ 32 · 2^{−9n} = 2^{−4} · 2^{−9(n−1)}`). -/
lemma pair_num_d {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz0 : 0 ≤ z) :
    2 * (2 * z ^ 3 * (8 * Real.exp (-(10 * n)))) ≤ Cbal * z ^ 3 / ((2 : ℝ) ^ (n - 1)) ^ 9 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 : Real.exp (-(10 * ((m + 1 : ℕ) : ℝ))) = (Real.exp (-10)) ^ (m + 1) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h3 : Real.exp (-10) ≤ 1 / 512 := by
    have := Real.exp_one_gt_d9
    have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    have : (512 : ℝ) < Real.exp 10 := by
      rw [h10]
      calc (512 : ℝ) < 2.7182818283 ^ 10 := by norm_num
        _ < Real.exp 1 ^ 10 := by gcongr
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith
  have h4 : Real.exp (-10) ^ (m + 1) ≤ (1 / 512) ^ (m + 1) :=
    pow_le_pow_left₀ (Real.exp_pos _).le h3 _
  have h5 : ((2 : ℝ) ^ (m + 1 - 1)) ^ 9 = 512 ^ m := by
    rw [Nat.add_sub_cancel, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h2, h5, Cbal]
  have h6 : (1 / 16 : ℝ) * z ^ 3 / 512 ^ m = 32 * z ^ 3 * (1 / 512) ^ (m + 1) := by
    rw [div_pow, one_pow]; field_simp; rw [pow_succ]; ring
  rw [h6]
  have hz3 : 0 ≤ z ^ 3 := by positivity
  linarith [mul_le_mul_of_nonneg_left h4 hz3]

/-- **The balancing lemma as a probability statement.** For `0 < c₁`, `n ≥ nBal c₁`,
`c₁ (n − 1) ≤ q' + 2 ≤ n`, `n⁵ ≤ |Y|` and every candidate `A`, two independent words from the
design walk of length `walkLen n` (`pairLaw`; the first gives `W`, the second `V`) violate
the balancing bounds with probability at most `2 · 2 z³ · 8 e^{−10n}` (`z = 2^{q'+2}`), which is
at most `1/2`. -/
theorem two_sided_balancing_prob : ∀ c₁ : ℝ, 0 < c₁ →
    ∀ n ≥ nBal c₁, ∀ (q' D : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y]
      (σ : Bits (Fin (q' + 2)) ≃ Fin D × Y),
      c₁ * ((n : ℝ) - 1) ≤ (q' : ℝ) + 2 → q' + 2 ≤ n → (n : ℝ) ^ 5 ≤ Fintype.card Y →
      ∀ A : Matrix (Fin D × Y) (Fin D × Y) ℂ,
        (pairLaw q' (walkLen n)).P {p | ¬ Flat n σ A (rcWord p.2) (rcWord p.1)} ≤
          2 * (2 * ((2 : ℝ) ^ (q' + 2)) ^ 3 * (8 * Real.exp (-(10 * n)))) ∧
        2 * (2 * ((2 : ℝ) ^ (q' + 2)) ^ 3 * (8 * Real.exp (-(10 * n)))) ≤ 1 / 2 := by
  intro c₁ hc₁ n hn q' D Y _ _ σ hlo hhi hb A
  obtain ⟨μH, hμH, hdesn, hN⟩ := design_setup hc₁ hn σ hlo hhi hb
  have hn1 : 1 ≤ n := by have := hN.hn; omega
  have hcard : (Fintype.card (Bits (Fin (q' + 2))) : ℝ) = (2 : ℝ) ^ (q' + 2) := by
    have : Fintype.card (Bits (Fin (q' + 2))) = 2 ^ (q' + 2) := by simp [Bits]
    rw [this]; push_cast; ring
  have hsub : {p : RCSamp q' 10 (walkLen n) × RCSamp q' 10 (walkLen n) |
      ¬ Flat n σ A (rcWord p.2) (rcWord p.1)} ⊆
      {p | ¬ (WTests A (Matrix.reindex σ σ (rcOp ctGate p.1)) (1 / n) ∧
        VTests A ((fun ωW => Matrix.reindex σ σ (Circ.listOp (rcWord ωW))) p.1)
          (Matrix.reindex σ σ (rcOp ctGate p.2)) (1 / n) (2 * Real.sqrt Net.Cnet))} := by
    intro p hp hgood
    exact hp (flat_of_tests σ hn1 hb A p.1 p.2 hgood.1 hgood.2)
  refine ⟨(FinLaw.P_mono _ hsub).trans ?_, ?_⟩
  · have := P_not_tests_pair (rcLaw q' 10 (walkLen n)) (rcOp ctGate) rcOp_mem σ μH hμH hN hdesn A
      (fun ωW => Matrix.reindex σ σ (Circ.listOp (rcWord ωW)))
    rw [hcard] at this
    exact this
  · have hz : (2 : ℝ) ^ (q' + 2) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hhi
    exact pair_num (by have := hN.hn; omega) (by positivity) hz

/-- **The balancing lemma in probability form.** Under the premises of
`two_sided_balancing_prob`, for each fixed candidate, two independent words from the design walk
violate the balancing bounds with probability at most `C_bal z³ d^{−9}`, with
`C_bal = Cbal = 1/16`, `z = 2^{q'+2}` and
`d = 2^{n−1}`, i.e. `n = 1 + log₂ d` (the bound `2·(2z³·8e^{−10n})` of
`two_sided_balancing_prob`, then `pair_num_d`). -/
theorem two_sided_balancing_prob_d : ∀ c₁ : ℝ, 0 < c₁ →
    ∀ n ≥ nBal c₁, ∀ (q' D : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y]
      (σ : Bits (Fin (q' + 2)) ≃ Fin D × Y),
      c₁ * ((n : ℝ) - 1) ≤ (q' : ℝ) + 2 → q' + 2 ≤ n → (n : ℝ) ^ 5 ≤ Fintype.card Y →
      ∀ A : Matrix (Fin D × Y) (Fin D × Y) ℂ,
        (pairLaw q' (walkLen n)).P {p | ¬ Flat n σ A (rcWord p.2) (rcWord p.1)} ≤
          Cbal * ((2 : ℝ) ^ (q' + 2)) ^ 3 / ((2 : ℝ) ^ (n - 1)) ^ 9 := by
  intro c₁ hc₁ n hn q' D Y _ _ σ hlo hhi hb A
  have hn1 : 1 ≤ n := by
    have : 307200 ≤ nBal c₁ := le_max_left _ _
    omega
  exact (two_sided_balancing_prob c₁ hc₁ n hn q' D Y σ hlo hhi hb A).1.trans
    (pair_num_d hn1 (by positivity))

/-- `C_op = 2√C_net = 2·10⁶`. -/
lemma two_sqrt_Cnet : 2 * Real.sqrt Net.Cnet = 2 * 10 ^ 6 := by
  unfold Net.Cnet
  rw [show (10 : ℝ) ^ 12 = (10 ^ 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **The balancing lemma**, existence form: some absolute `C_op` works (the probability form of
the lemma is `two_sided_balancing_prob_d`). -/
theorem two_sided_balancing : ∃ (Cop : ℝ) (Cw : ℕ), 0 < Cop ∧ ∀ c₁ : ℝ, 0 < c₁ →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (q' D : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y]
      (σ : Bits (Fin (q' + 2)) ≃ Fin D × Y),
      c₁ * ((n : ℝ) - 1) ≤ (q' : ℝ) + 2 → q' + 2 ≤ n → (n : ℝ) ^ 5 ≤ Fintype.card Y →
      ∀ A : Matrix (Fin D × Y) (Fin D × Y) ℂ, ∃ wV wW : List (Gate (Fin (q' + 2))),
        wV.length ≤ Cw * (n + 1) ^ Cw ∧ wW.length ≤ Cw * (n + 1) ^ Cw ∧
        ∀ i l : Fin D,
          ‖cell (Matrix.reindex σ σ (Circ.listOp wV) * A *
              (Matrix.reindex σ σ (Circ.listOp wW))ᴴ) i l‖ ≤ Cop * ‖A‖ / Real.sqrt D ∧
          fnorm (cell (Matrix.reindex σ σ (Circ.listOp wV) * A *
              (Matrix.reindex σ σ (Circ.listOp wW))ᴴ) i l) / Real.sqrt (Fintype.card Y) ≤
            (1 + 1 / (n : ℝ)) * (fnorm A / Real.sqrt (D * Fintype.card Y)) / Real.sqrt D := by
  obtain ⟨Cw, h⟩ := two_sided_balancing_explicit
  refine ⟨2 * Real.sqrt Net.Cnet, Cw, by rw [two_sqrt_Cnet]; norm_num, h⟩

end Graded.Sec3
