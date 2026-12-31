import GradedSynthesis.Exact.Tree
import GradedSynthesis.Exact.Sign
import GradedSynthesis.Sec4.Discharge

/-!
# Exact arithmetic and bit lengths for the description's schedule (the compiler, "Bit lengths")

For a schedule `S` with `S.OK`, a root amplitude `0 < c ≤ 1` and an admissible word choice `θ`
(`S.WordsOK σf θ c`: the canonical words or the words of a table of accepted pairs, when
admissible), the quantities of the sampler's tree below lie in `ℤ[ζ, 1/2]` with **public** exponents
and widths, fixed before the trials (blocks, remainders and corrections at admissible targets;
targets in the tree of an admissible root target of ring sizes `e₀, w₀`):

* the basis words padded to the public exponent `ℓ = nbW n` (`Ev`, `Wv`; `vwP_mem`);
* the leaves: exponent `m = gexp c` (the grid `g = 2^{−m}`), width `m + 2` (`rnd_mem`: entries are
  multiples of `g` of modulus at most two, whatever the bit length of the target);
* the actual blocks by height (`Eb`, `Wb`): the recursion of the description
  `b_{j} ≤ 3 s_j (b_{j+1} + O(n)) + poly(n)`, from `𝓕` of degree `3s` (`Exact.Fmap_mem`) and the
  two words;
* the local remainders and corrections (`Er = Eb ∘ succ`, `Wr`; the multiplier `2` adds a bit);
* the targets: from a root target of exponent `e₀` and width `w₀`, by the rules `tgtE`, `tgtW`
  (`TE`, `TW`).

`sizeHyp`, `tgtHyp` discharge the hypotheses of `Exact/Tree.lean`, so `Exact.blk_mem`,
`Exact.rem_mem`, `Exact.shift_mem`, `Exact.tgt_tree` hold for the schedule (`blocks_exact`,
`targets_exact`). The description's bounds are `Wb_step_sharp` (one level of the recursion),
`Wb_le_BndS` (block sizes at most `(m + 2 + LK) ∏_j 3s_j`, unrolling the weaker `Wb_step`),
`Gs_sq_sched`, `gexp_sched_le`, `leaf_sizes_sched` and `BndS_sched_le` (`m = O(log n)` and
`b_0 ≤ √d poly(n)` for the explicit schedule, for `e₀ ≥ 179`, all large `n` and `2^{−M} ≤ c`) and
`targets_le_abs` (target sizes: the root sizes with the factor one, as in the description).
`bitLengths` collects the block, remainder and target bounds; the step and the schedule estimates
are separate theorems. With the exact sizes these bounds are `blocks_exact_sharp` and
`targets_exact_sharp`. They imply (mathematically; Lean proves these separately) the cruder
`Wb_le_Bnd`, `Er_le_Bnd`, `Wr_le_Bnd` and `targets_le` (`BndS_le_Bnd`), which `Exact/Cost.lean`
uses.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded.Exact

open Sec4 Sec4.Sched Sec5

variable (S : Sched)

/-! ### Public sizes -/

/-- `⌈log₂⌉` of the order of the blocks at height `k`. -/
def clz (k : ℕ) : ℕ := Nat.clog 2 (Fintype.card (Ix S.shape k))

/-- `⌈log₂⌉` of the order of the dilation at height `k + 1`. -/
def cl2 (k : ℕ) : ℕ := Nat.clog 2 (2 * Fintype.card (Ix S.shape (k + 1)))

/-- `⌈log₂⌉` of the order of the word matrices at height `k + 1`. -/
def clw (k : ℕ) : ℕ := Nat.clog 2 (Fintype.card (Bits (Fin (S.qk k + 2))))

/-- The public exponent of the basis words (their public length). -/
noncomputable def Ev (_k : ℕ) : ℕ := nbW S.n

/-- The public width of the basis words at height `k + 1`. -/
noncomputable def Wv (k : ℕ) : ℕ := nbW S.n * (clw S k + 5) + 1

/-- The weight `ς (k+1) = 2^{pς k}/2^{qς k}` for `k < L` (`ςh_dyadic`). -/
def pς (k : ℕ) : ℕ := S.f (S.L - 1 - k)

def qς (k : ℕ) : ℕ := S.e (S.L - 1 - k) + 1

/-- **The public exponent of the actual blocks** at height `k`. -/
noncomputable def Eb (c : ℝ) : ℕ → ℕ
  | 0 => S.gexp c
  | k + 1 => Ev S k + 2 ^ S.hc k * (3 * (Eb c k + qς S k) + 1) + Ev S k

/-- **The public width of the actual blocks** at height `k`. -/
noncomputable def Wb (c : ℝ) : ℕ → ℕ
  | 0 => S.gexp c + 2
  | k + 1 => Wv S k + (2 ^ S.hc k * (3 * (Wb c k + pς S k + qς S k) + 3 * cl2 S k + 11) + 4) +
      2 + clz S (k + 1) + Wv S k + 2 + clz S (k + 1)

/-- The exponent of `B̂` at height `k + 1`. -/
noncomputable def EB (c : ℝ) (k : ℕ) : ℕ := Eb S c k + qς S k

/-- The exponent of `𝓕(B̂)` at height `k + 1`. -/
noncomputable def EF (c : ℝ) (k : ℕ) : ℕ := 2 ^ S.hc k * (3 * EB S c k + 1)

/-- The width of `𝓕(B̂)` at height `k + 1`. -/
noncomputable def WF (c : ℝ) (k : ℕ) : ℕ :=
  2 ^ S.hc k * (3 * (Wb S c k + pς S k + qς S k) + 3 * cl2 S k + 11) + 4

/-- **The public exponent of the local remainders** of trials at height `k + 1`. -/
noncomputable def Er (c : ℝ) (k : ℕ) : ℕ := Eb S c (k + 1)

/-- **The public width of the local remainders** of trials at height `k + 1`. -/
noncomputable def Wr (c : ℝ) (k : ℕ) : ℕ :=
  Wv S k + (max (WF S c k) (Wb S c k + pς S k + (EF S c k - EB S c k)) + 1) + 2 + clz S (k + 1) +
    Wv S k + 2 + clz S (k + 1)

lemma Eb_succ (c : ℝ) (k : ℕ) : Eb S c (k + 1) = Ev S k + EF S c k + Ev S k := by
  rw [Eb]; rfl

lemma Wb_succ (c : ℝ) (k : ℕ) :
    Wb S c (k + 1) = Wv S k + WF S c k + 2 + clz S (k + 1) + Wv S k + 2 + clz S (k + 1) := by
  rw [Wb]; rfl

/-! ### The words, the weights and the leaves -/

/-- **The basis words padded to the public exponent `ℓ = nbW n`.** -/
lemma vwP_mem (σf : S.SigmaF) (k : ℕ) (p : S.BW k × S.BW k) :
    MatRE (Ev S k) (Wv S k) (S.vwP σf k p).1 ∧ MatRE (Ev S k) (Wv S k) (S.vwP σf k p).2 := by
  classical
  unfold vwP
  split_ifs with h
  · exact ⟨(listOp_mem_pad p.1.2).reindex _ _, (listOp_mem_pad p.2.2).reindex _ _⟩
  · have h1 : MatRE (Ev S k) (1 + (Ev S k - 0)) (1 : Mat S.shape (k + 1)) :=
      MatRE.one.lift_le (Nat.zero_le _)
    have h2 : 1 + (Ev S k - 0) ≤ Wv S k := by
      unfold Ev Wv
      have : nbW S.n ≤ nbW S.n * (clw S k + 5) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    exact ⟨h1.mono h2, h1.mono h2⟩

lemma ςh_dyadic {k : ℕ} (hk : k < S.L) : S.ςh (k + 1) = 2 ^ pς S k / 2 ^ qς S k := by
  rw [S.ςh_succ hk]; rfl

/-- **A rounded leaf** of a target with entries of modulus at most one: exponent `m`, width
`m + 2`. -/
lemma rnd_mem {c : ℝ} {A : Mat S.shape 0} (hA : ∀ a a', ‖A a a'‖ ≤ 1)
    (ω : LQ S.shape → Bool) : MatRE (S.gexp c) (S.gexp c + 2) (rnd (S.grid c) A ω) := by
  set m := S.gexp c
  have hg : S.grid c = (1 / 2 : ℝ) ^ m := rfl
  have hm : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  -- one coordinate
  have key : ∀ (x : ℝ) (b : Bool), |x| ≤ 1 →
      ∃ p : ℤ, |p| < 2 ^ (m + 2) ∧ rv (S.grid c) x b = p / 2 ^ m := by
    intro x b hx
    have e1 : x / S.grid c = x * 2 ^ m := by rw [hg, one_div, inv_pow, div_inv_eq_mul]
    have h1 := Int.floor_le (x * 2 ^ m)
    have h2 := Int.lt_floor_add_one (x * 2 ^ m)
    have hx2 := abs_le.1 hx
    have hx' : -(2 : ℝ) ^ m ≤ x * 2 ^ m ∧ x * 2 ^ m ≤ 2 ^ m := by
      constructor <;> nlinarith
    have h4 : (2 : ℝ) ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; norm_num; ring
    refine ⟨⌊x * 2 ^ m⌋ + (if b then 1 else 0), ?_, ?_⟩
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have : |((⌊x * 2 ^ m⌋ : ℤ) : ℝ)| < 2 ^ (m + 2) := by
          rw [abs_lt, h4]; constructor <;> nlinarith
        exact_mod_cast this
      · simp only [↓reduceIte]
        have : |((⌊x * 2 ^ m⌋ + 1 : ℤ) : ℝ)| < 2 ^ (m + 2) := by
          rw [abs_lt, h4]; push_cast; constructor <;> nlinarith
        exact_mod_cast this
    · unfold rv
      rw [e1, hg, one_div, inv_pow]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [div_eq_mul_inv]
      · simp only [↓reduceIte]
        push_cast
        rw [div_eq_mul_inv]
  intro a a'
  have hre : |(A a a').re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hA a a')
  have him : |(A a a').im| ≤ 1 := (Complex.abs_im_le_norm _).trans (hA a a')
  obtain ⟨p, hp, hpv⟩ := key _ (ω (a, a', false)) hre
  obtain ⟨q, hq, hqv⟩ := key _ (ω (a, a', true)) him
  have h := InRE.gauss p q (e := m) hp hq
  convert h using 1
  apply Complex.ext
  · simp only [rnd, Matrix.of_apply]
    rw [hpv]
    have : ((2 : ℂ) ^ m) = (((2 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.div_ofReal_re]
    simp
  · simp only [rnd, Matrix.of_apply]
    rw [hqv]
    have : ((2 : ℂ) ^ m) = (((2 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.div_ofReal_im]
    simp

/-! ### The node computations -/

variable {S}

lemma Ev_le_Wv (k : ℕ) : Ev S k ≤ Wv S k := by
  unfold Ev Wv
  have : nbW S.n ≤ nbW S.n * (clw S k + 5) := Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma EB_le_EF (c : ℝ) (k : ℕ) : EB S c k ≤ EF S c k := by
  unfold EF
  have h : 1 ≤ 2 ^ S.hc k := Nat.one_le_two_pow
  nlinarith

/-- **The exponent of a block is at most its width** (so `𝓕`'s bound applies). -/
lemma Eb_le_Wb (c : ℝ) : ∀ k, Eb S c k ≤ Wb S c k
  | 0 => by simp only [Eb, Wb]; omega
  | k + 1 => by
    rw [Eb_succ, Wb_succ]
    have ih := Eb_le_Wb c k
    have h1 := Ev_le_Wv (S := S) k
    have h2 : EF S c k ≤ WF S c k := by
      unfold EF WF EB
      have : 3 * (Eb S c k + qς S k) + 1 ≤ 3 * (Wb S c k + pς S k + qς S k) + 3 * cl2 S k + 11 := by
        omega
      have := Nat.mul_le_mul_left (2 ^ S.hc k) this
      omega
    omega

/-- **`B̂ = ς [C_c]`**: the weight is dyadic. -/
lemma bhat_mem {σf : S.SigmaF} {θ : S.WC} {c : ℝ} {k : ℕ} (hk : k < S.L)
    {C : Cell S.shape k → Mat S.shape k} (hC : ∀ cc, MatRE (Eb S c k) (Wb S c k) (C cc)) :
    MatRE (EB S c k) (Wb S c k + pς S k) (bhat (S.dataW σf θ c) k C) := by
  unfold bhat
  rw [show (S.dataW σf θ c).ς (k + 1) = 2 ^ pς S k / 2 ^ qς S k from ςh_dyadic S hk]
  exact (asm_mem hC).smul_dyadic _ _

/-- **`𝓕(B̂)`** at height `k + 1`. -/
lemma F_mem {σf : S.SigmaF} {θ : S.WC} {c : ℝ} {k : ℕ} (hk : k < S.L)
    {C : Cell S.shape k → Mat S.shape k} (hC : ∀ cc, MatRE (Eb S c k) (Wb S c k) (C cc)) :
    MatRE (EF S c k) (WF S c k) ((S.dataW σf θ c).F k (bhat (S.dataW σf θ c) k C)) := by
  have hB := (bhat_mem (σf := σf) (θ := θ) hk hC).mono (w' := Wb S c k + pς S k + qς S k)
    (by omega)
  have hew : EB S c k ≤ Wb S c k + pς S k + qς S k := by
    unfold EB; have := Eb_le_Wb (S := S) c k; omega
  exact Fmap_mem (Sec2.nodeCol (S.grp k)) hB hew

/-- **The actual block of a node**: `Vᴴ 𝓕(B̂) W`. -/
lemma node_mem {σf : S.SigmaF} {θ : S.WC} {c : ℝ} {k : ℕ} (hk : k < S.L)
    (A' : Mat S.shape (k + 1)) {C : Cell S.shape k → Mat S.shape k}
    (hC : ∀ cc, MatRE (Eb S c k) (Wb S c k) (C cc)) :
    MatRE (Eb S c (k + 1)) (Wb S c (k + 1))
      (((S.dataW σf θ c).V k A')ᴴ * (S.dataW σf θ c).F k (bhat (S.dataW σf θ c) k C) *
        (S.dataW σf θ c).W k A') := by
  have hV := (vwP_mem S σf k (θ k A')).1.conjTranspose
  have h1 := hV.mul (F_mem (σf := σf) (θ := θ) hk hC)
  have h2 := h1.mul (vwP_mem S σf k (θ k A')).2
  rw [Eb_succ, Wb_succ]
  exact h2

/-- **The local remainder of a trial**: `Vᴴ (𝓕(B̂) − B̂) W`. -/
lemma remC_mem' {σf : S.SigmaF} {θ : S.WC} {c : ℝ} {k : ℕ} (hk : k < S.L)
    (A' : Mat S.shape (k + 1)) {C : Cell S.shape k → Mat S.shape k}
    (hC : ∀ cc, MatRE (Eb S c k) (Wb S c k) (C cc)) :
    MatRE (Er S c k) (Wr S c k) (remC (S.dataW σf θ c) k A' C) := by
  have hF := F_mem (σf := σf) (θ := θ) hk hC
  have hB := (bhat_mem (σf := σf) (θ := θ) hk hC).lift_le (EB_le_EF (S := S) c k)
  have hD := hF.sub hB
  have hV := (vwP_mem S σf k (θ k A')).1.conjTranspose
  have h1 := hV.mul hD
  have h2 := h1.mul (vwP_mem S σf k (θ k A')).2
  unfold Er Wr
  rw [Eb_succ]
  exact h2

/-- **The clipping rule keeps the sizes**: it returns the remainder or zero. -/
lemma clp_mem {σf : S.SigmaF} {θ : S.WC} {c : ℝ} (k : ℕ) {e w : ℕ} {R : Mat S.shape (k + 1)}
    (hR : MatRE e w R) : MatRE e w ((S.dataW σf θ c).clp k R) := by
  rw [data_clp]
  unfold tpClip
  split_ifs
  · exact hR
  · exact MatRE.zero

/-- **The size hypotheses of the sampler's tree hold for the schedule**, for every admissible word
choice. -/
theorem sizeHyp (hS : S.OK) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {σf : S.SigmaF} {θ : S.WC}
    (hW : S.WordsOK σf θ c) :
    SizeHyp (S.dataW σf θ c) (S.par c).Adm S.L (Eb S c) (Wb S c) (Er S c) (Wr S c) where
  leaf A hA ω := by
    have h1 : ‖A‖ ≤ 1 := hA.1.trans ((amp_le_c hS hc _ (by omega)).trans hc1)
    exact rnd_mem S (fun a a' => Sec3.norm_entry_le_one h1 a a') ω
  node k hk A' C hC := node_mem hk A' hC
  rem k hk A' C hC := remC_mem' hk A' hC
  clip_mem k e w R hR := clp_mem k hR
  clip_le k R := S.norm_data_clp_le hc k R
  δ_nonneg k := (S.data_δ_pos hc _).le
  child k hk A hA S' hS' cc := by
    rw [S.data_δ (by omega) (by omega)] at hS'
    exact hW k hk A hA (A + S') (by rwa [add_sub_cancel_left]) cc

/-- **The target hypotheses hold for the schedule**: the words padded to `ℓ`, and the dyadic
weights. -/
theorem tgtHyp (σf : S.SigmaF) (θ : S.WC) (c : ℝ) :
    TgtHyp (S.dataW σf θ c) S.L (Ev S) (Wv S) (pς S) (qς S) where
  V k _ A' := (vwP_mem S σf k (θ k A')).1
  W k _ A' := (vwP_mem S σf k (θ k A')).2
  ς k hk := ςh_dyadic S hk

/-! ### The polynomial bounds -/

/-- The bound `ℓ (n + 5) + 1` of the word widths. -/
noncomputable def Vbar (S : Sched) : ℕ := nbW S.n * (S.n + 5) + 1

/-- The additive constant of the block recursion. -/
noncomputable def Kc (S : Sched) : ℕ := 2 * Vbar S + 5 * S.n + 12

/-- **The bound of all block sizes**: `2^{3n} (m + 2 + n K) = 8 d³ (m + 2 + n K)` with
`d = 2^{n−1}`, `m = gexp c` and `K = 2ℓ(n + 5) + 5n + 14`; for `S.OK`, polynomial in `d` for fixed
`c > 0` (`Prog.gexp_le`). -/
noncomputable def Bnd (S : Sched) (c : ℝ) : ℕ := 2 ^ (3 * S.n) * (S.gexp c + 2 + S.n * Kc S)

lemma e_le (hS : S.OK) {j : ℕ} (hj : j < S.L) : S.e j ≤ S.n - 1 := by
  have h := hS.sum_e
  have : S.e j ≤ ∑ i ∈ range S.L, S.e i :=
    Finset.single_le_sum (f := S.e) (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
  omega

lemma clz_le (hS : S.OK) {j : ℕ} (hj : j ≤ S.L) : clz S j ≤ S.n := by
  unfold clz
  apply Nat.clog_le_of_le_pow
  rw [card_Ix, S.dim_eq j hj]
  exact Nat.pow_le_pow_right (by norm_num) (by have := S.hexp_le hS hj; omega)

lemma cl2_le (hS : S.OK) {k : ℕ} (hk : k < S.L) : cl2 S k ≤ S.n := by
  unfold cl2
  apply Nat.clog_le_of_le_pow
  rw [card_Ix, S.dim_eq (k + 1) hk, ← pow_succ']
  have h1 := S.hexp_le hS (H := k + 1) hk
  have h2 := hS.n_ge
  have h3 : S.hexp (k + 1) + 1 ≤ S.n := by omega
  exact Nat.pow_le_pow_right (by norm_num) h3

lemma clw_le (hS : S.OK) {k : ℕ} (hk : k < S.L) : clw S k ≤ S.n := by
  unfold clw
  apply Nat.clog_le_of_le_pow
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have h1 := S.hexp_le hS (H := k + 1) hk
  have h2 := hS.n_ge
  unfold qk
  omega

lemma pς_le (hS : S.OK) {k : ℕ} (hk : k < S.L) : pς S k ≤ S.n := by
  unfold pς
  have := S.f_le_e hS (S.L - 1 - k) (by omega)
  have := e_le hS (j := S.L - 1 - k) (by omega)
  omega

lemma qς_le (hS : S.OK) {k : ℕ} (hk : k < S.L) : qς S k ≤ S.n := by
  unfold qς
  have := e_le hS (j := S.L - 1 - k) (by omega)
  have := hS.n_ge
  omega

lemma Wv_le (hS : S.OK) {k : ℕ} (hk : k < S.L) : Wv S k ≤ Vbar S := by
  unfold Wv Vbar
  have := clw_le hS hk
  have : nbW S.n * (clw S k + 5) ≤ nbW S.n * (S.n + 5) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **One level of the block recursion**, for `S.OK` and `k < L`:
`W_{k+1} ≤ 3 · 2^{h_k} (W_k + K)` (`b_j ≤ 3 s_j (b_{j+1} +
O(n)) + poly(n)` in a weaker form: `K` is polynomial in `n` and sits inside the factor; the
description's form, with `poly(n)` outside the factor, is `Wb_step_sharp`). -/
lemma Wb_step (hS : S.OK) (c : ℝ) {k : ℕ} (hk : k < S.L) :
    Wb S c (k + 1) ≤ 3 * 2 ^ S.hc k * (Wb S c k + Kc S) := by
  rw [Wb_succ]
  unfold WF Kc
  set h := 2 ^ S.hc k
  have h1 : 1 ≤ h := Nat.one_le_two_pow
  have hv := Wv_le hS hk
  have hp := pς_le hS hk
  have hq := qς_le hS hk
  have hc2 := cl2_le hS hk
  have hz := clz_le hS (j := k + 1) hk
  have a1 : h * pς S k ≤ h * S.n := Nat.mul_le_mul_left _ hp
  have a2 : h * qς S k ≤ h * S.n := Nat.mul_le_mul_left _ hq
  have a3 : h * cl2 S k ≤ h * S.n := Nat.mul_le_mul_left _ hc2
  have a4 : Vbar S ≤ h * Vbar S := Nat.le_mul_of_pos_left _ h1
  have a5 : S.n ≤ h * S.n := Nat.le_mul_of_pos_left _ h1
  nlinarith

/-- **The unrolled recursion**, for `S.OK` and `k ≤ L`:
`W_k ≤ 3^k 2^{h_0 + ⋯ + h_{k−1}} (W_0 + k K)`. -/
lemma Wb_unroll (hS : S.OK) (c : ℝ) : ∀ k, k ≤ S.L →
    Wb S c k ≤ 3 ^ k * 2 ^ (∑ i ∈ range k, S.hc i) * (Wb S c 0 + k * Kc S)
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := Wb_unroll hS c k (by omega)
    have hs := Wb_step hS c (k := k) (by omega)
    set P := 3 ^ k * 2 ^ (∑ i ∈ range k, S.hc i)
    set h := 2 ^ S.hc k
    have hP : 1 ≤ P := Nat.one_le_iff_ne_zero.2 (by positivity)
    have e1 : 3 ^ (k + 1) * 2 ^ (∑ i ∈ range (k + 1), S.hc i) = 3 * P * h := by
      rw [sum_range_succ, pow_add, pow_succ]; ring
    rw [e1]
    have h3 : 3 * h * (Wb S c k + Kc S) ≤ 3 * h * (P * (Wb S c 0 + k * Kc S) + Kc S) :=
      Nat.mul_le_mul_left _ (by omega)
    have h4 : 3 * h * (P * (Wb S c 0 + k * Kc S) + Kc S) ≤
        3 * P * h * (Wb S c 0 + (k + 1) * Kc S) := by
      have : Kc S ≤ P * Kc S := Nat.le_mul_of_pos_left _ hP
      have : 3 * h * Kc S ≤ 3 * h * (P * Kc S) := Nat.mul_le_mul_left _ this
      nlinarith
    linarith

lemma sum_hc_le (hS : S.OK) : ∑ i ∈ range S.L, S.hc i ≤ S.n - 1 := by
  have e1 : ∑ i ∈ range S.L, S.hc i = ∑ i ∈ range S.L, S.f (S.L - 1 - i) :=
    sum_congr rfl fun i hi => by unfold hc; rw [if_pos (mem_range.1 hi)]
  rw [e1, sum_range_reflect (fun j => S.f j) S.L]
  have h1 : ∑ j ∈ range S.L, S.f j ≤ ∑ j ∈ range S.L, S.e j :=
    sum_le_sum fun j hj => S.f_le_e hS j (mem_range.1 hj)
  have h2 := hS.sum_e
  omega

/-- **All block sizes are at most `Bnd = 2^{3n} (m + 2 + nK)`** (`m = gexp c`), for `S.OK` and
every height `k ≤ L`. For fixed `c > 0` this is polynomial in `d = 2^{n−1}` (`Prog.gexp_le`:
`m ≤ 2n + 8 + M` when `2^{−M} ≤ c`); already at height zero the width is `m + 2`. -/
theorem Wb_le_Bnd (hS : S.OK) (c : ℝ) {k : ℕ} (hk : k ≤ S.L) : Wb S c k ≤ Bnd S c := by
  have h1 := Wb_unroll hS c k hk
  have hH : ∑ i ∈ range k, S.hc i ≤ S.n :=
    (sum_le_sum_of_subset (range_subset_range.2 hk)).trans ((sum_hc_le hS).trans (Nat.sub_le _ _))
  have hL := S.L_le_n hS
  have h3 : 3 ^ k ≤ 2 ^ (2 * S.n) := by
    calc 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ (2 * S.n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (∑ i ∈ range k, S.hc i) ≤ 2 ^ S.n := Nat.pow_le_pow_right (by norm_num) hH
  have h5 : Wb S c 0 + k * Kc S ≤ S.gexp c + 2 + S.n * Kc S := by
    have : k * Kc S ≤ S.n * Kc S := Nat.mul_le_mul_right _ (by omega)
    simp only [Wb]; omega
  unfold Bnd
  calc Wb S c k ≤ 3 ^ k * 2 ^ (∑ i ∈ range k, S.hc i) * (Wb S c 0 + k * Kc S) := h1
    _ ≤ 2 ^ (2 * S.n) * 2 ^ S.n * (S.gexp c + 2 + S.n * Kc S) := by gcongr
    _ = 2 ^ (3 * S.n) * (S.gexp c + 2 + S.n * Kc S) := by rw [← pow_add]; ring_nf

/-- **The remainders**: `W^r_k ≤ 3 W_{k+1} + 1`. -/
lemma Wr_le (c : ℝ) (k : ℕ) : Wr S c k ≤ 3 * Wb S c (k + 1) + 1 := by
  have hE := Eb_le_Wb (S := S) c k
  have h2 : EF S c k ≤ WF S c k := by
    unfold EF WF EB
    have : 3 * (Eb S c k + qς S k) + 1 ≤ 3 * (Wb S c k + pς S k + qς S k) + 3 * cl2 S k + 11 := by
      omega
    have := Nat.mul_le_mul_left (2 ^ S.hc k) this
    omega
  have h3 : Wb S c k + pς S k ≤ WF S c k := by
    unfold WF
    have h1 : 1 ≤ 2 ^ S.hc k := Nat.one_le_two_pow
    have : Wb S c k + pς S k ≤ 3 * (Wb S c k + pς S k + qς S k) + 3 * cl2 S k + 11 := by omega
    have := Nat.le_mul_of_pos_left (3 * (Wb S c k + pς S k + qς S k) + 3 * cl2 S k + 11) h1
    omega
  rw [Wb_succ]
  unfold Wr
  omega

/-! ### The sizes of the targets -/

/-- Target exponents by depth `j` below the root (root exponent `e₀`). -/
noncomputable def TEd (S : Sched) (c : ℝ) (e₀ : ℕ) : ℕ → ℕ
  | 0 => e₀
  | j + 1 => tgtE (Ev S) (Er S c) (pς S) (S.L - 1 - j) (TEd S c e₀ j)

/-- Target widths by depth `j` below the root (root exponent `e₀`, width `w₀`). -/
noncomputable def TWd (S : Sched) (c : ℝ) (e₀ w₀ : ℕ) : ℕ → ℕ
  | 0 => w₀
  | j + 1 => tgtW S.shape (Ev S) (Wv S) (Er S c) (Wr S c) (qς S) (S.L - 1 - j) (TEd S c e₀ j)
      (TWd S c e₀ w₀ j)

/-- **The public exponent of the targets** at height `k`. -/
noncomputable def TE (S : Sched) (c : ℝ) (e₀ : ℕ) (k : ℕ) : ℕ := TEd S c e₀ (S.L - k)

/-- **The public width of the targets** at height `k`. -/
noncomputable def TW (S : Sched) (c : ℝ) (e₀ w₀ : ℕ) (k : ℕ) : ℕ := TWd S c e₀ w₀ (S.L - k)

lemma TE_step (c : ℝ) (e₀ : ℕ) {k : ℕ} (hk : k < S.L) :
    TE S c e₀ k = tgtE (Ev S) (Er S c) (pς S) k (TE S c e₀ (k + 1)) := by
  unfold TE
  have h : S.L - k = (S.L - (k + 1)) + 1 := by omega
  rw [h, TEd]
  congr 1
  omega

lemma TW_step (c : ℝ) (e₀ w₀ : ℕ) {k : ℕ} (hk : k < S.L) :
    tgtW S.shape (Ev S) (Wv S) (Er S c) (Wr S c) (qς S) k (TE S c e₀ (k + 1))
      (TW S c e₀ w₀ (k + 1)) ≤ TW S c e₀ w₀ k := by
  unfold TE TW
  have h : S.L - k = (S.L - (k + 1)) + 1 := by omega
  rw [h, TWd]
  have h2 : S.L - 1 - (S.L - (k + 1)) = k := by omega
  rw [h2]

/-- The increment of the target exponents per level. -/
noncomputable def dE (S : Sched) (c : ℝ) : ℕ := Bnd S c + 2 * nbW S.n + S.n

/-- The increment of the target widths per level. -/
noncomputable def dW (S : Sched) (c : ℝ) (e₀ : ℕ) : ℕ :=
  e₀ + S.n * dE S c + 4 * Bnd S c + 2 * Vbar S + 3 * S.n + 7

lemma Er_le_Bnd (hS : S.OK) (c : ℝ) {k : ℕ} (hk : k < S.L) : Er S c k ≤ Bnd S c :=
  (Eb_le_Wb (S := S) c (k + 1)).trans (Wb_le_Bnd hS c hk)

lemma Wr_le_Bnd (hS : S.OK) (c : ℝ) {k : ℕ} (hk : k < S.L) : Wr S c k ≤ 3 * Bnd S c + 1 :=
  (Wr_le c k).trans (by have := Wb_le_Bnd hS c (k := k + 1) hk; omega)

lemma TEd_le (hS : S.OK) (c : ℝ) (e₀ : ℕ) : ∀ j, j ≤ S.L → TEd S c e₀ j ≤ e₀ + j * dE S c
  | 0, _ => by simp [TEd]
  | j + 1, hj => by
    have ih := TEd_le hS c e₀ j (by omega)
    have hk : S.L - 1 - j < S.L := by omega
    have h1 := Er_le_Bnd hS c hk
    have h2 := pς_le hS hk
    have hdE : dE S c = Bnd S c + 2 * nbW S.n + S.n := rfl
    have hm : (j + 1) * dE S c = j * dE S c + dE S c := by ring
    rw [TEd, hm]
    unfold tgtE Ev
    omega

lemma TWd_le (hS : S.OK) (c : ℝ) (e₀ w₀ : ℕ) :
    ∀ j, j ≤ S.L → TWd S c e₀ w₀ j ≤ w₀ + j * dW S c e₀
  | 0, _ => by simp [TWd]
  | j + 1, hj => by
    have ih := TWd_le hS c e₀ w₀ j (by omega)
    have hk : S.L - 1 - j < S.L := by omega
    have hE := TEd_le hS c e₀ j (by omega)
    have hE' : j * dE S c ≤ S.n * dE S c :=
      Nat.mul_le_mul_right _ (by have := S.L_le_n hS; omega)
    have h1 := Er_le_Bnd hS c hk
    have h2 := Wr_le_Bnd hS c hk
    have h3 := Wv_le hS hk
    have h4 := qς_le hS hk
    have h5 : Nat.clog 2 (Fintype.card (Ix S.shape (S.L - 1 - j + 1))) ≤ S.n :=
      clz_le hS (j := S.L - 1 - j + 1) (by omega)
    have hdW : dW S c e₀ = e₀ + S.n * dE S c + 4 * Bnd S c + 2 * Vbar S + 3 * S.n + 7 := rfl
    have hm : (j + 1) * dW S c e₀ = j * dW S c e₀ + dW S c e₀ := by ring
    rw [TWd, hm]
    unfold tgtW
    omega

/-- **The bounds of the target sizes**, for `S.OK` and every height `k ≤ L`: the root sizes plus
`n` increments. -/
lemma targets_le (hS : S.OK) (c : ℝ) (e₀ w₀ : ℕ) {k : ℕ} (hk : k ≤ S.L) :
    TE S c e₀ k ≤ e₀ + S.n * dE S c ∧ TW S c e₀ w₀ k ≤ w₀ + S.n * dW S c e₀ := by
  have hL := S.L_le_n hS
  constructor
  · unfold TE
    refine (TEd_le hS c e₀ _ (Nat.sub_le _ _)).trans ?_
    have : (S.L - k) * dE S c ≤ S.n * dE S c := Nat.mul_le_mul_right _ (by omega)
    omega
  · unfold TW
    refine (TWd_le hS c e₀ w₀ _ (Nat.sub_le _ _)).trans ?_
    have : (S.L - k) * dW S c e₀ ≤ S.n * dW S c e₀ := Nat.mul_le_mul_right _ (by omega)
    omega

/-! ### The description's bounds `b_0 ≤ poly(n) ∏_j 3s_j = √d poly(n)` (the compiler, "Bit lengths")

The block recursion `Wb_step` unrolled (`Wb_unroll`) with the factor `∏_j 3s_j` kept (`Wb_le_BndS`),
the product bounded by `√d` times a power of `n` for the explicit schedule with `e₀ ≥ 179`, for all
large `n` (`Gs_sq_le`, `Gs_sq_sched`), and the target sizes with the root sizes entering with the
factor one (`targets_le_abs`). `BndS ≤ Bnd` (`BndS_le_Bnd`), so these bounds imply those of
`Wb_le_Bnd` and `targets_le` (which Lean proves separately). Then one level of the recursion in the
description's form (`Wb_step_sharp`), the leaf grid exponent `m = O(log n)` at fixed `c`
(`gexp_le_sharp`, `gexp_sched_le`; the leaves: `leaf_sizes_sched`) and the block bound
`b_0 ≤ √d poly(n)` itself (`BndS_sched_le`); `gexp_sched_le`, `leaf_sizes_sched` and `BndS_sched_le`
hold for the explicit schedule with `e₀ ≥ 179`, all large `n` and `2^{−M} ≤ c`. -/

/-- **`∏_j 3 s_j`**, with `s_j = 2^{f_j}` the number of colours at depth `j` (`j < L`). -/
def Gs (S : Sched) : ℕ := 3 ^ S.L * 2 ^ (∑ j ∈ range S.L, S.f j)

/-- **The description's bound of the block sizes**: `(m + 2 + L K) ∏_j 3 s_j`, with `m = gexp c`
the leaf grid exponent (`m + 2` the leaf size), `L` the number of levels and `K = Kc S` the
additive constant of the block recursion (polynomial in `n`). -/
noncomputable def BndS (S : Sched) (c : ℝ) : ℕ := Gs S * (S.gexp c + 2 + S.L * Kc S)

/-- **All block sizes are at most `(m + 2 + L K) ∏_j 3 s_j`** (the first inequality of
`b_0 ≤ poly(n) ∏_j 3 s_j = √d poly(n)`), for `S.OK` and every height `k ≤ L`. Unrolled from the
weaker step `Wb_step` (`Wb_unroll`, `K` inside the factor); unrolling the description's step
`Wb_step_sharp` gives the same form, and Lean does not need it. -/
theorem Wb_le_BndS (hS : S.OK) (c : ℝ) {k : ℕ} (hk : k ≤ S.L) : Wb S c k ≤ BndS S c := by
  have h1 := Wb_unroll hS c k hk
  have e1 : ∑ i ∈ range S.L, S.hc i = ∑ j ∈ range S.L, S.f j := by
    rw [← sum_range_reflect (fun j => S.f j) S.L]
    exact sum_congr rfl fun i hi => by unfold hc; rw [if_pos (mem_range.1 hi)]
  have hH : ∑ i ∈ range k, S.hc i ≤ ∑ j ∈ range S.L, S.f j :=
    e1 ▸ sum_le_sum_of_subset (range_subset_range.2 hk)
  have h3 : 3 ^ k ≤ 3 ^ S.L := Nat.pow_le_pow_right (by norm_num) hk
  have h4 : 2 ^ (∑ i ∈ range k, S.hc i) ≤ 2 ^ (∑ j ∈ range S.L, S.f j) :=
    Nat.pow_le_pow_right (by norm_num) hH
  have h5 : Wb S c 0 + k * Kc S ≤ S.gexp c + 2 + S.L * Kc S := by
    have : k * Kc S ≤ S.L * Kc S := Nat.mul_le_mul_right _ hk
    simp only [Wb]; omega
  unfold BndS Gs
  calc Wb S c k ≤ 3 ^ k * 2 ^ (∑ i ∈ range k, S.hc i) * (Wb S c 0 + k * Kc S) := h1
    _ ≤ 3 ^ S.L * 2 ^ (∑ j ∈ range S.L, S.f j) * (S.gexp c + 2 + S.L * Kc S) := by gcongr

/-- The exponents of the local remainders: `E^r_k ≤ BndS`, for `S.OK` and `k < L`. -/
lemma Er_le_BndS (hS : S.OK) (c : ℝ) {k : ℕ} (hk : k < S.L) : Er S c k ≤ BndS S c :=
  (Eb_le_Wb (S := S) c (k + 1)).trans (Wb_le_BndS hS c hk)

/-- The widths of the local remainders: `W^r_k ≤ 3 BndS + 1`, for `S.OK` and `k < L`. -/
lemma Wr_le_BndS (hS : S.OK) (c : ℝ) {k : ℕ} (hk : k < S.L) : Wr S c k ≤ 3 * BndS S c + 1 :=
  (Wr_le c k).trans (by have := Wb_le_BndS hS c (k := k + 1) hk; omega)

/-- **The sharp bound implies the crude one**: `BndS ≤ Bnd = 2^{3n}(m + 2 + nK)` for `S.OK`. -/
theorem BndS_le_Bnd (hS : S.OK) (c : ℝ) : BndS S c ≤ Bnd S c := by
  have hL := S.L_le_n hS
  have hF : ∑ j ∈ range S.L, S.f j ≤ S.n := by
    have h1 : ∑ j ∈ range S.L, S.f j ≤ ∑ j ∈ range S.L, S.e j :=
      sum_le_sum fun j hj => S.f_le_e hS j (mem_range.1 hj)
    have h2 := hS.sum_e
    omega
  have h3 : 3 ^ S.L ≤ 2 ^ (2 * S.n) := by
    calc 3 ^ S.L ≤ 4 ^ S.L := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * S.L) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ (2 * S.n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (∑ j ∈ range S.L, S.f j) ≤ 2 ^ S.n := Nat.pow_le_pow_right (by norm_num) hF
  have h5 : S.L * Kc S ≤ S.n * Kc S := Nat.mul_le_mul_right _ (by omega)
  unfold BndS Gs Bnd
  calc 3 ^ S.L * 2 ^ (∑ j ∈ range S.L, S.f j) * (S.gexp c + 2 + S.L * Kc S)
      ≤ 2 ^ (2 * S.n) * 2 ^ S.n * (S.gexp c + 2 + S.n * Kc S) := by gcongr
    _ = 2 ^ (3 * S.n) * (S.gexp c + 2 + S.n * Kc S) := by rw [← pow_add]; ring_nf

/-- The colour exponents summed: `2 ∑_{j<L} f_j ≤ 82 L + (n − 1) + ∑_{j ≤ J} e_j` (per level
`2 f_j ≤ 81 + e_j` after the prefix, `f_late`, and `2 f_j ≤ 82 + 2 e_j` in it, `f_pre`;
`∑_{j<L} e_j ≤ n − 1`, `sum_e`; `J + 1 < L`, `JL`). -/
lemma two_sum_f_le (hS : S.OK) :
    2 * ∑ j ∈ range S.L, S.f j ≤ 82 * S.L + (S.n - 1) + ∑ j ∈ range (S.J + 1), S.e j := by
  have hL := hS.JL
  have hterm : ∀ j ∈ range S.L, 2 * S.f j ≤
      82 + S.e j + (if j ≤ S.J then S.e j else 0) := by
    intro j _
    by_cases hjJ : j ≤ S.J
    · rw [if_pos hjJ, hS.f_pre j hjJ]; unfold pσ; omega
    · rw [if_neg hjJ, hS.f_late j (by omega)]; unfold pσ; omega
  have h1 : 2 * ∑ j ∈ range S.L, S.f j ≤
      ∑ j ∈ range S.L, 82 + ∑ j ∈ range S.L, S.e j +
        ∑ j ∈ range S.L, (if j ≤ S.J then S.e j else 0) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum hterm
  have hfil : ∑ j ∈ range S.L, (if j ≤ S.J then S.e j else 0) =
      ∑ j ∈ range (S.J + 1), S.e j := by
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · intro h; omega
    · intro h; omega
  rw [hfil, sum_const, card_range, smul_eq_mul] at h1
  have hse := hS.sum_e
  omega

/-- **`∏_j s_j = ∏_j σ_j √D_j`** in squared form, for `S.OK` alone:
`(∏_j 3 s_j)² ≤ d · 2^{86 L} · 2^{e_0 + ⋯ + e_J}` with `d = 2^{n−1}` (`∏_j D_j ≤ d`; the
multipliers `σ_j² = s_j²/D_j` are at most `2^{82}` after the prefix and `2^{82} D_j` in it; `9^L ≤
2^{4L}`). -/
theorem Gs_sq_le (hS : S.OK) :
    Gs S ^ 2 ≤ 2 ^ (S.n - 1) * 2 ^ (86 * S.L) * 2 ^ (∑ j ∈ range (S.J + 1), S.e j) := by
  have h := two_sum_f_le hS
  have h9 : (3 ^ S.L) ^ 2 ≤ 2 ^ (4 * S.L) :=
    calc (3 ^ S.L) ^ 2 = 9 ^ S.L := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ 16 ^ S.L := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (4 * S.L) := by rw [pow_mul]; norm_num
  have h2 : (2 ^ (∑ j ∈ range S.L, S.f j)) ^ 2 ≤
      2 ^ (82 * S.L + (S.n - 1) + ∑ j ∈ range (S.J + 1), S.e j) := by
    rw [← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right (by norm_num) h
  unfold Gs
  calc (3 ^ S.L * 2 ^ (∑ j ∈ range S.L, S.f j)) ^ 2
      = (3 ^ S.L) ^ 2 * (2 ^ (∑ j ∈ range S.L, S.f j)) ^ 2 := mul_pow _ _ _
    _ ≤ 2 ^ (4 * S.L) * 2 ^ (82 * S.L + (S.n - 1) + ∑ j ∈ range (S.J + 1), S.e j) :=
        Nat.mul_le_mul h9 h2
    _ = 2 ^ (S.n - 1) * 2 ^ (86 * S.L) * 2 ^ (∑ j ∈ range (S.J + 1), S.e j) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring

/-- The end of the prefix of the explicit schedule: for `e₀ ≥ 179`, `2^{e_J} ≤ n³` for all
large `n` (for
`J ≥ 1`, `2 e_J ≤ 3 e_{J−1}`, `pre_up`, and `2^{e_{J−1}} < n²`, `Jn_min`; for `J = 0`,
`2^{e₀} ≤ n³` once `n ≥ 2^{e₀}`). -/
lemma pow_pre_Jn_le {e₀ : ℕ} (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in Filter.atTop, 2 ^ pre e₀ (Jn e₀ n) ≤ n ^ 3 := by
  filter_upwards [Filter.eventually_ge_atTop (2 ^ e₀ + 1)] with n hn
  have he2 : 2 ≤ e₀ := by omega
  have hn2 : 2 ^ e₀ < n ^ 2 := lt_of_lt_of_le (by omega) (Nat.le_self_pow two_ne_zero n)
  have hJ : 1 ≤ Jn e₀ n := by
    by_contra h
    have hs := Jn_spec e₀ n he2
    rw [Nat.lt_one_iff.1 (not_le.1 h), pre_zero] at hs
    omega
  have hmin := Jn_min e₀ n he2 hJ
  have hup := pre_up e₀ (Jn e₀ n - 1)
  rw [Nat.sub_add_cancel hJ] at hup
  have hsq : (2 ^ pre e₀ (Jn e₀ n)) ^ 2 < (n ^ 3) ^ 2 := calc
    (2 ^ pre e₀ (Jn e₀ n)) ^ 2 = 2 ^ (2 * pre e₀ (Jn e₀ n)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (3 * pre e₀ (Jn e₀ n - 1)) := Nat.pow_le_pow_right two_pos hup
    _ = (2 ^ pre e₀ (Jn e₀ n - 1)) ^ 3 := by rw [mul_comm, pow_mul]
    _ < (n ^ 2) ^ 3 := Nat.pow_lt_pow_left hmin (by norm_num)
    _ = (n ^ 3) ^ 2 := by ring
  exact ((Nat.pow_lt_pow_iff_left two_ne_zero).1 hsq).le

/-- The prefix sum of the explicit schedule: for `e₀ ≥ 179`, `2^{e_0 + ⋯ + e_J} ≤ n^{12}` for
all large `n`
(`e_j = pre e₀ j` for `j ≤ J`, `eC_pre`; `∑_{j ≤ J} e_j ≤ 4 e_J`, `pre_sum_le`; `2^{e_J} ≤ n³`,
`pow_pre_Jn_le`). -/
lemma pow_prefix_sched_le {e₀ : ℕ} (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in Filter.atTop,
      2 ^ (∑ j ∈ range ((sched e₀ n).J + 1), (sched e₀ n).e j) ≤ n ^ 12 := by
  filter_upwards [pow_pre_Jn_le he] with n hn
  change 2 ^ (∑ j ∈ range (Jn e₀ n + 1), eC e₀ n j) ≤ n ^ 12
  have hsum : ∑ j ∈ range (Jn e₀ n + 1), eC e₀ n j = ∑ j ∈ range (Jn e₀ n + 1), pre e₀ j :=
    sum_congr rfl fun j hj => eC_pre (by have := mem_range.mp hj; omega)
  rw [hsum]
  calc 2 ^ (∑ j ∈ range (Jn e₀ n + 1), pre e₀ j) ≤ 2 ^ (4 * pre e₀ (Jn e₀ n)) :=
        Nat.pow_le_pow_right (by norm_num) (pre_sum_le e₀ (by omega) _)
    _ = (2 ^ pre e₀ (Jn e₀ n)) ^ 4 := by rw [mul_comm, pow_mul]
    _ ≤ (n ^ 3) ^ 4 := Nat.pow_le_pow_left hn 4
    _ = n ^ 12 := by rw [← pow_mul]

/-- The number of levels of the explicit schedule: for `e₀ ≥ 179`, `2^L ≤ n⁵` for all large `n`
(`L = J + 3 + k`; `2^J ≤ 2^{e_J} ≤ n³`, `pre_lin`, `pow_pre_Jn_le`; `2^k ≤ (8/3)^k ≤ n`,
`FitSpec.count_hi` of `sched_OK`; `8 n⁴ ≤ n⁵` for `n ≥ 8`). -/
lemma pow_L_sched_le {e₀ : ℕ} (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in Filter.atTop, 2 ^ (sched e₀ n).L ≤ n ^ 5 := by
  filter_upwards [sched_OK e₀ he, pow_pre_Jn_le he, Filter.eventually_ge_atTop 8] with
    n hOK hpre hn8
  have hL : (sched e₀ n).L = Jn e₀ n + 3 + (kt e₀ n).1 := rfl
  have hJ : 2 ^ Jn e₀ n ≤ n ^ 3 :=
    le_trans (Nat.pow_le_pow_right (by norm_num)
      (by have := pre_lin e₀ (by omega) (Jn e₀ n); omega)) hpre
  have hk : 2 ^ (kt e₀ n).1 ≤ n := by
    have h1 := hOK.2.count_hi
    have h2 : (2 : ℝ) ^ (kt e₀ n).1 ≤ (8 / 3 : ℝ) ^ (kt e₀ n).1 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    exact_mod_cast h2.trans h1
  rw [hL, pow_add, pow_add]
  calc 2 ^ Jn e₀ n * 2 ^ 3 * 2 ^ (kt e₀ n).1 ≤ n ^ 3 * 8 * n :=
        Nat.mul_le_mul (Nat.mul_le_mul hJ (by norm_num)) hk
    _ = 8 * n ^ 4 := by ring
    _ ≤ n * n ^ 4 := Nat.mul_le_mul_right _ hn8
    _ = n ^ 5 := by ring

/-- **`∏_j 3 s_j = √d poly(n)` for the explicit schedule**: for `e₀ ≥ 179` and all large `n`,
`(∏_j 3 s_j)² ≤ d n^{442}` with `d = 2^{n−1}` (the prefix sum `∑_{j ≤ J} e_j = O(ln n)` and
`L = O(ln n)`: `2^{∑_{j ≤ J} e_j} ≤ n^{12}`, `2^L ≤ n^5`). -/
theorem Gs_sq_sched {e₀ : ℕ} (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in Filter.atTop, (sched e₀ n).OK ∧ Gs (sched e₀ n) ^ 2 ≤ 2 ^ (n - 1) * n ^ 442 := by
  filter_upwards [sched_OK e₀ he, pow_prefix_sched_le he, pow_L_sched_le he] with n hOK hP hL
  refine ⟨hOK.1, ?_⟩
  have h1 := Gs_sq_le hOK.1
  have h86 : 2 ^ (86 * (sched e₀ n).L) ≤ n ^ 430 := by
    rw [mul_comm, pow_mul, show 430 = 5 * 86 by norm_num, pow_mul]
    exact Nat.pow_le_pow_left hL _
  calc Gs (sched e₀ n) ^ 2
      ≤ 2 ^ ((sched e₀ n).n - 1) * 2 ^ (86 * (sched e₀ n).L) *
          2 ^ (∑ j ∈ range ((sched e₀ n).J + 1), (sched e₀ n).e j) := h1
    _ ≤ 2 ^ (n - 1) * n ^ 430 * n ^ 12 := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h86) hP
    _ = 2 ^ (n - 1) * n ^ 442 := by ring

/-- **`BndS² ≤ d n^{442} (m + 2 + L K)²` for the explicit schedule**: for `e₀ ≥ 179`, all
large `n` and every `c`, with `d = 2^{n−1}` and the leaf grid exponent `m = gexp c` left free.
With `m ≤ M + 9 + 214⌈log₂ n⌉` for `2^{−M} ≤ c` (`gexp_sched_le`, so `m = O(log n)` at fixed
`c > 0`) this gives the description's `b_0 ≤ √d poly(n)`, a polynomial in `n` and `M` for
`2^{−M} ≤ c`: `BndS_sched_le`. -/
theorem BndS_sq_sched {e₀ : ℕ} (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in Filter.atTop, (sched e₀ n).OK ∧ ∀ c : ℝ,
      BndS (sched e₀ n) c ^ 2 ≤
        2 ^ (n - 1) * n ^ 442 * ((sched e₀ n).gexp c + 2 + (sched e₀ n).L * Kc (sched e₀ n)) ^ 2 := by
  filter_upwards [Gs_sq_sched he] with n hn
  exact ⟨hn.1, fun c => by unfold BndS; rw [mul_pow]; exact Nat.mul_le_mul_right _ hn.2⟩

/-! ### Evaluating `E_j` at every level (the resource recurrence of the tower counts)

`E_j = ∏_{i<j} 3 s_i` is the product of the description's recursion `E_0 = 1`, `E_{j+1} = 3 s_j E_j`
(`Es_zero`, `Es_succ`; at full depth `Es S S.L = Gs S`, `Es_L`). Its evaluation
`E_j = 3^j (∏_{i<j} σ_i) √(d/z_j) = √(d/z_j) poly(n)`, with `d = 2^{n−1}` and the level dimension
`z_j = 2^{hexp (L − j)}` (`dim_eq` at height `L − j`): the identity (`Es_eq`), the squared bound
for `S.OK` (`Es_sq_le`; the case `j = L` strengthens `Gs_sq_le` by the factor `z_L` on the
left) and, for the explicit schedule with `e₀ ≥ 179` and all large `n`,
`E_j² z_j ≤ d n^{442}` at every level `j ≤ L` (`Es_sq_sched`). These are statements about the
schedule's numbers: no declaration states that a tower invokes level `j` `E_j` times. -/

/-- **`E_j = ∏_{i<j} 3 s_i`**, with `s_i = 2^{f_i}` the number of colours at depth `i`. -/
def Es (S : Sched) (j : ℕ) : ℕ := 3 ^ j * 2 ^ (∑ i ∈ range j, S.f i)

/-- `E_0 = 1`. -/
lemma Es_zero : Es S 0 = 1 := by simp [Es]

/-- `E_{j+1} = 3 s_j E_j`. -/
lemma Es_succ (j : ℕ) : Es S (j + 1) = 3 * 2 ^ S.f j * Es S j := by
  unfold Es; rw [sum_range_succ, pow_succ, pow_add]; ring

/-- At full depth `E_L = ∏_j 3 s_j = Gs`. -/
lemma Es_L : Es S S.L = Gs S := rfl

/-- The colour exponents summed over a prefix: for `S.OK` and every `j`,
`2 ∑_{i<j} f_i ≤ 82 j + ∑_{i<j} e_i + ∑_{i ≤ J} e_i` (termwise as in `two_sum_f_le`). -/
lemma two_sum_f_le_pre (hS : S.OK) (j : ℕ) :
    2 * ∑ i ∈ range j, S.f i ≤
      82 * j + ∑ i ∈ range j, S.e i + ∑ i ∈ range (S.J + 1), S.e i := by
  have hterm : ∀ i ∈ range j, 2 * S.f i ≤
      82 + S.e i + (if i ≤ S.J then S.e i else 0) := by
    intro i _
    by_cases hiJ : i ≤ S.J
    · rw [if_pos hiJ, hS.f_pre i hiJ]; unfold pσ; omega
    · rw [if_neg hiJ, hS.f_late i (by omega)]; unfold pσ; omega
  have h1 : 2 * ∑ i ∈ range j, S.f i ≤
      ∑ i ∈ range j, 82 + ∑ i ∈ range j, S.e i +
        ∑ i ∈ range j, (if i ≤ S.J then S.e i else 0) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum hterm
  have hfil : ∑ i ∈ range j, (if i ≤ S.J then S.e i else 0) ≤
      ∑ i ∈ range (S.J + 1), S.e i := by
    rw [← sum_filter]
    refine sum_le_sum_of_subset fun i hi => ?_
    simp only [mem_filter, mem_range] at hi ⊢
    omega
  rw [sum_const, card_range, smul_eq_mul] at h1
  omega

/-- `∏_{i<j} σ_i = 2^{f_0 + ⋯ + f_{j−1}} / √(2^{e_0 + ⋯ + e_{j−1}})`. -/
lemma prod_σ_eq (j : ℕ) :
    ∏ i ∈ range j, S.σ i =
      (2 : ℝ) ^ (∑ i ∈ range j, S.f i) / Real.sqrt ((2 : ℝ) ^ (∑ i ∈ range j, S.e i)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, ih, sum_range_succ, sum_range_succ, pow_add, pow_add,
      Real.sqrt_mul (by positivity), σ]
    have h1 := Real.sqrt_pos.2 (show (0 : ℝ) < 2 ^ (∑ i ∈ range j, S.e i) by positivity)
    have h2 := S.sqrtD_pos j
    field_simp

/-- **The first equality of the evaluation of `E_j`**: for `S.OK` and `j ≤ L`,
`E_j = 3^j (∏_{i<j} σ_i) √(d/z_j)` with `d = 2^{n−1}`, `z_j = 2^{hexp (L − j)}`. -/
theorem Es_eq (hS : S.OK) {j : ℕ} (hj : j ≤ S.L) :
    (Es S j : ℝ) = 3 ^ j * (∏ i ∈ range j, S.σ i) *
      Real.sqrt ((2 : ℝ) ^ (S.n - 1) / 2 ^ S.hexp (S.L - j)) := by
  have hx := S.hexp_add hS (H := S.L - j) (by omega)
  rw [show S.L - (S.L - j) = j by omega] at hx
  have hq : (2 : ℝ) ^ (S.n - 1) / 2 ^ S.hexp (S.L - j) = 2 ^ (∑ i ∈ range j, S.e i) := by
    rw [← hx, pow_add]; field_simp
  have h1 := Real.sqrt_pos.2 (show (0 : ℝ) < 2 ^ (∑ i ∈ range j, S.e i) by positivity)
  rw [hq, prod_σ_eq]
  unfold Es
  push_cast
  field_simp

/-- **The evaluation of `E_j` in squared form, for `S.OK` alone**: for every level `j ≤ L`,
`E_j² z_j ≤ d · 2^{86 j} · 2^{e_0 + ⋯ + e_J}` with `d = 2^{n−1}` and `z_j = 2^{hexp (L − j)}` (at
`j = L`, where `z_L = b = 2^{bexp}`, this is `Gs_sq_le` with the extra factor `z_L` on the left). -/
theorem Es_sq_le (hS : S.OK) {j : ℕ} (hj : j ≤ S.L) :
    Es S j ^ 2 * 2 ^ S.hexp (S.L - j) ≤
      2 ^ (S.n - 1) * 2 ^ (86 * j) * 2 ^ (∑ i ∈ range (S.J + 1), S.e i) := by
  have h := two_sum_f_le_pre hS j
  have hx := S.hexp_add hS (H := S.L - j) (by omega)
  rw [show S.L - (S.L - j) = j by omega] at hx
  have h9 : (3 ^ j) ^ 2 ≤ 2 ^ (4 * j) :=
    calc (3 ^ j) ^ 2 = 9 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ 16 ^ j := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (4 * j) := by rw [pow_mul]; norm_num
  unfold Es
  calc (3 ^ j * 2 ^ (∑ i ∈ range j, S.f i)) ^ 2 * 2 ^ S.hexp (S.L - j)
      = (3 ^ j) ^ 2 * 2 ^ (2 * ∑ i ∈ range j, S.f i + S.hexp (S.L - j)) := by
        rw [pow_add, pow_mul', mul_pow, mul_assoc]
    _ ≤ 2 ^ (4 * j) * 2 ^ ((S.n - 1) + 82 * j + ∑ i ∈ range (S.J + 1), S.e i) :=
        Nat.mul_le_mul h9 (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = 2 ^ (S.n - 1) * 2 ^ (86 * j) * 2 ^ (∑ i ∈ range (S.J + 1), S.e i) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring

/-- **The evaluation of `E_j` for the explicit schedule**: for `e₀ ≥ 179` and all large `n`, at
every level `j ≤ L`, `E_j² z_j ≤ d n^{442}`, that is `E_j ≤ √(d/z_j) n^{221}`, with `d = 2^{n−1}`
and `z_j = 2^{hexp (L − j)}`. -/
theorem Es_sq_sched {e₀ : ℕ} (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in Filter.atTop, (sched e₀ n).OK ∧ ∀ j ≤ (sched e₀ n).L,
      Es (sched e₀ n) j ^ 2 * 2 ^ (sched e₀ n).hexp ((sched e₀ n).L - j) ≤
        2 ^ (n - 1) * n ^ 442 := by
  filter_upwards [sched_OK e₀ he, pow_prefix_sched_le he, pow_L_sched_le he] with n hOK hP hL
  refine ⟨hOK.1, fun j hj => ?_⟩
  have h1 := Es_sq_le hOK.1 hj
  have h86 : 2 ^ (86 * j) ≤ n ^ 430 := by
    have : 2 ^ (86 * j) ≤ 2 ^ (86 * (sched e₀ n).L) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hj)
    refine this.trans ?_
    rw [mul_comm, pow_mul, show 430 = 5 * 86 by norm_num, pow_mul]
    exact Nat.pow_le_pow_left hL _
  calc Es (sched e₀ n) j ^ 2 * 2 ^ (sched e₀ n).hexp ((sched e₀ n).L - j)
      ≤ 2 ^ ((sched e₀ n).n - 1) * 2 ^ (86 * j) *
          2 ^ (∑ i ∈ range ((sched e₀ n).J + 1), (sched e₀ n).e i) := h1
    _ ≤ 2 ^ (n - 1) * n ^ 430 * n ^ 12 := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h86) hP
    _ = 2 ^ (n - 1) * n ^ 442 := by ring

/-- The target exponents by depth `j ≤ L`, for `S.OK`: at most `max e₀ BndS` plus `2ℓ + n` per
level (`tgtE`;
`Er_le_BndS`, `pς_le`; induction as in `TEd_le`). -/
lemma TEd_le_abs (hS : S.OK) (c : ℝ) (e₀ : ℕ) :
    ∀ j, j ≤ S.L → TEd S c e₀ j ≤ max e₀ (BndS S c) + j * (2 * nbW S.n + S.n)
  | 0, _ => by simp [TEd]
  | j + 1, hj => by
    have ih := TEd_le_abs hS c e₀ j (by omega)
    have hk : S.L - 1 - j < S.L := by omega
    have h1 := Er_le_BndS hS c hk
    have h2 := pς_le hS hk
    have hm : (j + 1) * (2 * nbW S.n + S.n) = j * (2 * nbW S.n + S.n) + (2 * nbW S.n + S.n) := by
      ring
    rw [TEd, hm]
    unfold tgtE Ev
    omega

/-- The target widths by depth `j ≤ L`, for `S.OK`, against the exponent at the same depth:
at most `max w₀ (3 BndS + 2)` plus `2V̄ + 3n + 5` per level (`tgtW`; the alignment
`max e Er − e` is
absorbed by the next exponent `tgtE ≥ max e Er`; `Wr_le_BndS`, `Wv_le`, `qς_le`, `clz_le`;
induction as in `TWd_le`). -/
lemma TWd_le_abs (hS : S.OK) (c : ℝ) (e₀ w₀ : ℕ) :
    ∀ j, j ≤ S.L → TWd S c e₀ w₀ j ≤
      TEd S c e₀ j + max w₀ (3 * BndS S c + 2) + j * (2 * Vbar S + 3 * S.n + 5)
  | 0, _ => by simp only [TWd, TEd]; omega
  | j + 1, hj => by
    have ih := TWd_le_abs hS c e₀ w₀ j (by omega)
    have hk : S.L - 1 - j < S.L := by omega
    have h2 := Wr_le_BndS hS c hk
    have h3 := Wv_le hS hk
    have h4 := qς_le hS hk
    have h5 : Nat.clog 2 (Fintype.card (Ix S.shape (S.L - 1 - j + 1))) ≤ S.n :=
      clz_le hS (j := S.L - 1 - j + 1) (by omega)
    have hm : (j + 1) * (2 * Vbar S + 3 * S.n + 5) =
        j * (2 * Vbar S + 3 * S.n + 5) + (2 * Vbar S + 3 * S.n + 5) := by ring
    rw [TWd, TEd, hm]
    unfold tgtW tgtE Ev
    omega

/-- **The target sizes along a path** (the compiler, "Bit lengths"), for `S.OK` and every height
`k ≤ L`, with `B = BndS` the block bound: the exponent is at most `max e₀ B` plus `2ℓ + n` per
level, and the width at most the exponent plus `max w₀ (3B + 2)` plus `2V̄ + 3n + 5` per level
(`ℓ = nbW n`, `V̄ = Vbar S`). So `TE k ≤ e₀ + B + n poly(n)` and
`TW k ≤ e₀ + w₀ + 4B + 2 + n poly(n)`: the root sizes enter with the factor one. -/
theorem targets_le_abs (hS : S.OK) (c : ℝ) (e₀ w₀ : ℕ) {k : ℕ} (hk : k ≤ S.L) :
    TE S c e₀ k ≤ max e₀ (BndS S c) + (S.L - k) * (2 * nbW S.n + S.n) ∧
    TW S c e₀ w₀ k ≤
      TE S c e₀ k + max w₀ (3 * BndS S c + 2) + (S.L - k) * (2 * Vbar S + 3 * S.n + 5) := by
  unfold TE TW
  exact ⟨TEd_le_abs hS c e₀ _ (Nat.sub_le _ _), TWd_le_abs hS c e₀ w₀ _ (Nat.sub_le _ _)⟩

/-- **One level of the block recursion in the description's form**:
`W_{k+1} ≤ 3·2^{h_k}(W_k + 3n + 4) + 2V̄ + 2n + 8`, that is
`b_j ≤ 3 s_j (b_{j+1} + O(n)) + poly(n)` with `s_j = 2^{h_k}` (`j = L − 1 − k`), `O(n) = 3n + 4`
inside the factor and `poly(n) = 2V̄ + 2n + 8 = 2ℓ(n + 5) + 2n + 10` outside it (`ℓ = nbW n`),
for `S.OK` and `k < L`. -/
lemma Wb_step_sharp (hS : S.OK) (c : ℝ) {k : ℕ} (hk : k < S.L) :
    Wb S c (k + 1) ≤ 3 * 2 ^ S.hc k * (Wb S c k + (3 * S.n + 4)) + (2 * Vbar S + 2 * S.n + 8) := by
  rw [Wb_succ]
  unfold WF
  set h := 2 ^ S.hc k
  have hv := Wv_le hS hk
  have hp := pς_le hS hk
  have hq := qς_le hS hk
  have hc2 := cl2_le hS hk
  have hz := clz_le hS (j := k + 1) hk
  have a1 : h * pς S k ≤ h * S.n := Nat.mul_le_mul_left _ hp
  have a2 : h * qς S k ≤ h * S.n := Nat.mul_le_mul_left _ hq
  have a3 : h * cl2 S k ≤ h * S.n := Nat.mul_le_mul_left _ hc2
  nlinarith

/-- The colour exponents summed against the dimension exponents:
`2 ∑_{j<L} f_j ≤ 82 L + ∑_{j<L} e_j + ∑_{j ≤ J} e_j` (per level `2 f_j ≤ 82 + e_j + [j ≤ J] e_j`,
`f_pre`, `f_late`). -/
lemma two_sum_f_le_sharp (hS : S.OK) :
    2 * ∑ j ∈ range S.L, S.f j ≤
      82 * S.L + ∑ j ∈ range S.L, S.e j + ∑ j ∈ range (S.J + 1), S.e j := by
  have hL := hS.JL
  have hterm : ∀ j ∈ range S.L, 2 * S.f j ≤
      82 + S.e j + (if j ≤ S.J then S.e j else 0) := by
    intro j _
    by_cases hjJ : j ≤ S.J
    · rw [if_pos hjJ, hS.f_pre j hjJ]; unfold pσ; omega
    · rw [if_neg hjJ, hS.f_late j (by omega)]; unfold pσ; omega
  have h1 : 2 * ∑ j ∈ range S.L, S.f j ≤
      ∑ j ∈ range S.L, 82 + ∑ j ∈ range S.L, S.e j +
        ∑ j ∈ range S.L, (if j ≤ S.J then S.e j else 0) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum hterm
  have hfil : ∑ j ∈ range S.L, (if j ≤ S.J then S.e j else 0) =
      ∑ j ∈ range (S.J + 1), S.e j := by
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · intro h; omega
    · intro h; omega
  rw [hfil, sum_const, card_range, smul_eq_mul] at h1
  omega

/-- **The multipliers** `σ_j = s_j/√D_j`: `∏_{j<L} σ_j² ≤ 2^{82 L} · 2^{e_0 + ⋯ + e_J}` for `S.OK`
(`σ_j² = 2^{2f_j − e_j}`, `two_sum_f_le_sharp`). -/
lemma prod_σ_sq_le (hS : S.OK) :
    ∏ j ∈ range S.L, S.σ j ^ 2 ≤ (2 : ℝ) ^ (82 * S.L + ∑ j ∈ range (S.J + 1), S.e j) := by
  have h1 : ∏ j ∈ range S.L, S.σ j ^ 2 =
      (2 : ℝ) ^ (2 * ∑ j ∈ range S.L, S.f j) / 2 ^ (∑ j ∈ range S.L, S.e j) := by
    rw [prod_congr rfl fun j _ => S.σ_sq j, prod_div_distrib, prod_pow_eq_pow_sum,
      prod_pow_eq_pow_sum, mul_sum]
  rw [h1, div_le_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := two_sum_f_le_sharp hS; omega)

/-- **The leaf grid exponent** for `S.OK`: whenever `2^{−M} ≤ c`,
`2m ≤ 2M + 17 + log₂ b + 82 L + (e_0 + ⋯ + e_J)` with `m = gexp c` (`m` is the least `m ∈ ℕ` with
`2^{−m} ≤ βλ_L/√b`, so `g = 2^{−m}` is the largest such power of two;
`λ_L = c ∏_{j<L} 2/σ_j ≥ c/∏_j σ_j`, `prod_σ_sq_le`; `β = 2^{−8}`). -/
theorem gexp_le_sharp (hS : S.OK) {c : ℝ} {M : ℕ} (hM : (1 / 2 : ℝ) ^ M ≤ c) :
    2 * S.gexp c ≤ 2 * M + 17 + S.bexp + 82 * S.L + ∑ j ∈ range (S.J + 1), S.e j := by
  classical
  have hc : 0 < c := lt_of_lt_of_le (by positivity) hM
  set P := ∑ j ∈ range (S.J + 1), S.e j with hPdef
  set A := S.bexp + (82 * S.L + P) with hAdef
  set m₀ := M + 8 + (A + 1) / 2 with hm₀def
  set Q := ∏ j ∈ range S.L, S.σ j with hQdef
  set s := Real.sqrt ((2 : ℝ) ^ S.bexp) with hsdef
  have hQ0 : 0 < Q := prod_pos fun j _ => S.σ_pos j
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s ^ 2 = (2 : ℝ) ^ S.bexp := Real.sq_sqrt (by positivity)
  -- `λ_L ∏_j σ_j = c 2^L ≥ c`
  have hlam : c ≤ S.lam c S.L * Q := by
    have e1 : S.lam c S.L * Q = c * 2 ^ S.L := by
      unfold lam
      rw [hQdef, mul_assoc, ← prod_mul_distrib,
        prod_congr rfl fun j _ => div_mul_cancel₀ (2 : ℝ) (S.σ_pos j).ne', prod_const, card_range]
    rw [e1]
    have : (1 : ℝ) ≤ 2 ^ S.L := one_le_pow₀ (by norm_num)
    nlinarith
  -- `(2^{−m₀})² 2^A ≤ (2^{−M})² 2^{−16}`
  have hx2 : ((1 / 2 : ℝ) ^ m₀) ^ 2 * 2 ^ A ≤ ((1 / 2 : ℝ) ^ M) ^ 2 * (1 / 2) ^ 16 := by
    rw [← pow_mul, ← pow_mul]
    have h1 : (1 / 2 : ℝ) ^ (m₀ * 2) ≤ (1 / 2) ^ (A + (M * 2 + 16)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (1 / 2 : ℝ) ^ (A + (M * 2 + 16)) * 2 ^ A = (1 / 2) ^ (M * 2) * (1 / 2) ^ 16 := by
      have h3 : (1 / 2 : ℝ) ^ A * 2 ^ A = 1 := by rw [← mul_pow]; norm_num
      calc (1 / 2 : ℝ) ^ (A + (M * 2 + 16)) * 2 ^ A
          = ((1 / 2 : ℝ) ^ A * 2 ^ A) * ((1 / 2) ^ (M * 2) * (1 / 2) ^ 16) := by
            rw [pow_add, pow_add]; ring
        _ = (1 / 2) ^ (M * 2) * (1 / 2) ^ 16 := by rw [h3, one_mul]
    calc (1 / 2 : ℝ) ^ (m₀ * 2) * 2 ^ A ≤ (1 / 2) ^ (A + (M * 2 + 16)) * 2 ^ A := by gcongr
      _ = (1 / 2) ^ (M * 2) * (1 / 2) ^ 16 := h2
  -- `2^{−m₀} √b ∏_j σ_j ≤ β c`, squared
  have hβ : β = (1 / 2 : ℝ) ^ 8 := by unfold β; norm_num
  have hQ2 : Q ^ 2 ≤ (2 : ℝ) ^ (82 * S.L + P) := by
    rw [hQdef, ← prod_pow]; exact prod_σ_sq_le hS
  have hsq : ((1 / 2 : ℝ) ^ m₀ * s * Q) ^ 2 ≤ (β * c) ^ 2 := by
    rw [mul_pow, mul_pow, hss, mul_pow, hβ]
    calc ((1 / 2 : ℝ) ^ m₀) ^ 2 * 2 ^ S.bexp * Q ^ 2
        ≤ ((1 / 2 : ℝ) ^ m₀) ^ 2 * 2 ^ S.bexp * 2 ^ (82 * S.L + P) := by gcongr
      _ = ((1 / 2 : ℝ) ^ m₀) ^ 2 * 2 ^ A := by rw [mul_assoc, ← pow_add]
      _ ≤ ((1 / 2 : ℝ) ^ M) ^ 2 * (1 / 2) ^ 16 := hx2
      _ ≤ c ^ 2 * (1 / 2) ^ 16 := by gcongr
      _ = ((1 / 2) ^ 8) ^ 2 * c ^ 2 := by ring
  have hle : (1 / 2 : ℝ) ^ m₀ * s * Q ≤ β * c :=
    (pow_le_pow_iff_left₀ (by positivity) (by have := β_pos; positivity) two_ne_zero).1 hsq
  have key : (1 / 2 : ℝ) ^ m₀ ≤ β * S.lam c S.L / s := by
    rw [le_div_iff₀ hs0]
    have h1 : (1 / 2 : ℝ) ^ m₀ * s * Q ≤ β * S.lam c S.L * Q := by
      have := β_pos
      calc (1 / 2 : ℝ) ^ m₀ * s * Q ≤ β * c := hle
        _ ≤ β * (S.lam c S.L * Q) := by gcongr
        _ = β * S.lam c S.L * Q := by ring
    exact le_of_mul_le_mul_right h1 hQ0
  have hg : S.gexp c ≤ m₀ := by
    unfold Sched.gexp
    rw [dif_pos ⟨_, key⟩]
    exact Nat.find_min' _ key
  omega

/-- A power of two below a power of `n`: `2^a ≤ n^k` gives `a ≤ k ⌈log₂ n⌉`. -/
lemma le_mul_clog_of_two_pow_le {a k n : ℕ} (h : 2 ^ a ≤ n ^ k) : a ≤ k * Nat.clog 2 n := by
  have h1 : n ^ k ≤ 2 ^ (k * Nat.clog 2 n) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) n) k
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (h.trans h1)

/-- **`m = O(log n)` for the explicit schedule**: for `e₀ ≥ 179` and all large `n`, the leaf
grid exponent is `m = gexp c ≤ M + 9 + 214 ⌈log₂ n⌉` for every `c` and `M` with `2^{−M} ≤ c`
(`gexp_le_sharp` with `b ≤ 2n⁵`, `2^L ≤ n⁵` and `2^{e_0 + ⋯ + e_J} ≤ n^{12}`). The threshold in
`n` depends on `e₀` only. -/
theorem gexp_sched_le {e₀ : ℕ} (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (c : ℝ) (M : ℕ), (1 / 2 : ℝ) ^ M ≤ c →
      (sched e₀ n).gexp c ≤ M + 9 + 214 * Nat.clog 2 n := by
  filter_upwards [sched_OK e₀ he, pow_prefix_sched_le he, pow_L_sched_le he] with n hOK hP hL
  intro c M hM
  have hg := gexp_le_sharp hOK.1 hM
  have hLC := le_mul_clog_of_two_pow_le hL
  have hPC := le_mul_clog_of_two_pow_le hP
  have hb : (sched e₀ n).bexp ≤ 5 * Nat.clog 2 n + 1 := by
    have h1 : n ^ 5 ≤ 2 ^ (5 * Nat.clog 2 n) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) n) 5
    have h2 : 2 ^ (sched e₀ n).bexp ≤ 2 ^ (5 * Nat.clog 2 n + 1) := by
      have h3 : 2 ^ (sched e₀ n).bexp ≤ 2 * n ^ 5 := hOK.1.b_hi
      rw [pow_succ]
      omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
  omega

/-- **The rounded leaves have `b_L = O(log n)`** for the explicit schedule: for `e₀ ≥ 179`, all
large `n` and every `c`, `M` with `2^{−M} ≤ c`, the leaf exponent `Eb 0 = m` and width
`Wb 0 = m + 2` are at most `M + 9 + 214 ⌈log₂ n⌉` and `M + 11 + 214 ⌈log₂ n⌉`. -/
theorem leaf_sizes_sched {e₀ : ℕ} (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (c : ℝ) (M : ℕ), (1 / 2 : ℝ) ^ M ≤ c →
      Eb (sched e₀ n) c 0 ≤ M + 9 + 214 * Nat.clog 2 n ∧
        Wb (sched e₀ n) c 0 ≤ M + 11 + 214 * Nat.clog 2 n := by
  filter_upwards [gexp_sched_le he] with n hn
  intro c M hM
  have h := hn c M hM
  simp only [Eb, Wb]
  omega

/-- **`b_0 ≤ √d poly(n)` for the explicit schedule**: for `e₀ ≥ 179` and all large `n`, every
`c` and `M` with `2^{−M} ≤ c` and every height `k ≤ L`, `Eb k ≤ Wb k ≤ BndS` and
`BndS² ≤ d n^{442} (M + 11 + 214 ⌈log₂ n⌉ + 5 ⌈log₂ n⌉ K)²` with `d = 2^{n−1}` and
`K = 2ℓ(n + 5) + 5n + 14` (`ℓ = nbW n`): the block sizes are at most `√d` times a polynomial in
`n` and `M` (`Gs_sq_sched`, `gexp_sched_le`, `L ≤ 5 ⌈log₂ n⌉`). The threshold in `n` depends on
`e₀` only. -/
theorem BndS_sched_le {e₀ : ℕ} (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in Filter.atTop, (sched e₀ n).OK ∧ ∀ (c : ℝ) (M : ℕ), (1 / 2 : ℝ) ^ M ≤ c →
      (∀ k, k ≤ (sched e₀ n).L →
        Eb (sched e₀ n) c k ≤ Wb (sched e₀ n) c k ∧ Wb (sched e₀ n) c k ≤ BndS (sched e₀ n) c) ∧
      BndS (sched e₀ n) c ^ 2 ≤ 2 ^ (n - 1) * n ^ 442 *
        (M + 11 + 214 * Nat.clog 2 n + 5 * Nat.clog 2 n * (2 * nbW n * (n + 5) + 5 * n + 14)) ^ 2 := by
  filter_upwards [Gs_sq_sched he, gexp_sched_le he, pow_L_sched_le he] with n hG hg hL
  refine ⟨hG.1, fun c M hM => ⟨fun k hk => ⟨Eb_le_Wb c k, Wb_le_BndS hG.1 c hk⟩, ?_⟩⟩
  have h1 := hg c M hM
  have hLC := le_mul_clog_of_two_pow_le hL
  have hK : Kc (sched e₀ n) = 2 * nbW n * (n + 5) + 5 * n + 14 := by
    show 2 * (nbW n * (n + 5) + 1) + 5 * n + 12 = _
    ring
  have h2 : (sched e₀ n).gexp c + 2 + (sched e₀ n).L * Kc (sched e₀ n) ≤
      M + 11 + 214 * Nat.clog 2 n + 5 * Nat.clog 2 n * (2 * nbW n * (n + 5) + 5 * n + 14) := by
    rw [hK]
    have := Nat.mul_le_mul_right (2 * nbW n * (n + 5) + 5 * n + 14) hLC
    omega
  unfold BndS
  rw [mul_pow]
  exact Nat.mul_le_mul hG.2 (Nat.pow_le_pow_left h2 2)

/-! ### The headline statements -/

/-- **Exact arithmetic in the tree of the schedule** (the compiler, "Arithmetic" and
"Bit lengths"). For `S.OK`, `0 < c ≤ 1`, every admissible word choice (`S.WordsOK σf θ c`) and every
sample (of any weight):

* every actual block of an admissible target at height `k` lies in `ℤ[ζ, 1/2]` with the public
  exponent `Eb k` and width `Wb k`;
* every local remainder of the kept trial and every correction, with `(Er k, Wr k)` (one more bit
  for a correction);
* `Eb k ≤ Wb k ≤ Bnd = 2^{3n} (m + 2 + nK)` and `Er k ≤ Bnd`, `Wr k ≤ 3 Bnd + 1`: polynomial in `d`
  for fixed `c`. The same with the description's sharper `BndS = (m + 2 + LK) ∏_j 3s_j` in place of
  `Bnd`, at most `√d` times a polynomial in `n` and `M` for the explicit schedule (`e₀ ≥ 179`, all
  large `n`, `2^{−M} ≤ c`; `BndS_sched_le`), is `blocks_exact_sharp`. -/
theorem blocks_exact (hS : S.OK) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {σf : S.SigmaF} {θ : S.WC}
    (hW : S.WordsOK σf θ c) :
    (∀ k, k ≤ S.L → ∀ A, (S.par c).Adm k A → ∀ ω,
      MatRE (Eb S c k) (Wb S c k) (blk (S.dataW σf θ c) k A ω)) ∧
    (∀ k, k < S.L → ∀ A, (S.par c).Adm (k + 1) A → ∀ κ ω,
      MatRE (Er S c k) (Wr S c k) (Sec5.rem (S.dataW σf θ c) k A κ ω) ∧
      MatRE (Er S c k) (Wr S c k + 1) (shift (S.dataW σf θ c) k A κ)) ∧
    (∀ k, k ≤ S.L → Eb S c k ≤ Wb S c k ∧ Wb S c k ≤ Bnd S c) ∧
    (∀ k, k < S.L → Er S c k ≤ Bnd S c ∧ Wr S c k ≤ 3 * Bnd S c + 1) := by
  have hH := sizeHyp hS hc hc1 hW
  exact ⟨fun k hk A hA ω => blk_mem hH k hk A hA ω,
    fun k hk A hA κ ω => ⟨rem_mem hH hk hA κ ω, shift_mem hH hk hA κ⟩,
    fun k hk => ⟨Eb_le_Wb c k, Wb_le_Bnd hS c hk⟩,
    fun k hk => ⟨Er_le_Bnd hS c hk, Wr_le_Bnd hS c hk⟩⟩

/-- **Exact arithmetic for the targets** (the compiler, "Bit lengths"). For `S.OK`, `0 < c ≤ 1`,
admissible words (`S.WordsOK σf θ c`) and an admissible root target (`(S.par c).Adm S.L A`) over
`ℤ[ζ, 1/2]` with exponent `e₀` and width `w₀`, every target of the tree (kept trials and pilots, for
every sample) at height `k` has the public exponent `TE k ≤ e₀ + n ΔE` and width `TW k ≤ w₀ + n ΔW`
(`ΔE = dE`, `ΔW = dW`): for fixed `c` a polynomial in `d` plus `e₀` in the exponent and `w₀ + n e₀`
in the width (`dW` contains `e₀`). The same with the bounds of the description, the root sizes
entering with the factor one, is `targets_exact_sharp` (`targets_le_abs`):
`TE k ≤ e₀ + BndS + n poly(n)`, `TW k ≤ e₀ + w₀ + 4 BndS + 2 + n poly(n)`. -/
theorem targets_exact (hS : S.OK) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {σf : S.SigmaF} {θ : S.WC}
    (hW : S.WordsOK σf θ c) (e₀ w₀ : ℕ) :
    (∀ A, (S.par c).Adm S.L A → MatRE e₀ w₀ A → ∀ ω,
      TgtOK (S.dataW σf θ c) (TE S c e₀) (TW S c e₀ w₀) S.L A ω) ∧
    ∀ k, k ≤ S.L → TE S c e₀ k ≤ e₀ + S.n * dE S c ∧ TW S c e₀ w₀ k ≤ w₀ + S.n * dW S c e₀ := by
  have hH := sizeHyp hS hc hc1 hW
  have hT := tgtHyp σf θ c (S := S)
  have hL := S.L_le_n hS
  refine ⟨fun A hA hA0 ω => ?_, fun k hk => targets_le hS c e₀ w₀ hk⟩
  refine tgt_tree hH hT (fun k hk => TE_step c e₀ hk) (fun k hk => TW_step c e₀ w₀ hk) S.L le_rfl
    A hA ?_ ω
  unfold TE TW
  rw [Nat.sub_self]
  exact hA0

/-- **The bit lengths of the compiler** with the description's bounds, for `S.OK`, every `c` and
root sizes `e₀, w₀` (the public sizes of `blocks_exact` and `targets_exact`): blocks
`Eb k ≤ Wb k ≤ BndS = (m + 2 + LK) ∏_j 3 s_j`, remainders `Er k ≤ BndS`, `Wr k ≤ 3 BndS + 1`, and
targets as in `targets_le_abs`. For the explicit schedule with `e₀ ≥ 179`, all large `n` and
`2^{−M} ≤ c`, `BndS ≤ √d` times a polynomial in `n` and `M` (`BndS_sched_le`; with `m` left free,
`BndS_sq_sched`). The same bounds together with the exact sizes are `blocks_exact_sharp` and
`targets_exact_sharp`. -/
theorem bitLengths (hS : S.OK) (c : ℝ) (e₀ w₀ : ℕ) :
    (∀ k, k ≤ S.L → Eb S c k ≤ Wb S c k ∧ Wb S c k ≤ BndS S c) ∧
    (∀ k, k < S.L → Er S c k ≤ BndS S c ∧ Wr S c k ≤ 3 * BndS S c + 1) ∧
    ∀ k, k ≤ S.L →
      TE S c e₀ k ≤ max e₀ (BndS S c) + (S.L - k) * (2 * nbW S.n + S.n) ∧
      TW S c e₀ w₀ k ≤
        TE S c e₀ k + max w₀ (3 * BndS S c + 2) + (S.L - k) * (2 * Vbar S + 3 * S.n + 5) :=
  ⟨fun k hk => ⟨Eb_le_Wb c k, Wb_le_BndS hS c hk⟩,
    fun _ hk => ⟨Er_le_BndS hS c hk, Wr_le_BndS hS c hk⟩,
    fun _ hk => targets_le_abs hS c e₀ w₀ hk⟩

/-- **Exact arithmetic in the tree with the description's block bound** (the compiler,
"Bit lengths"): `blocks_exact` with `BndS = (m + 2 + LK) ∏_j 3 s_j` in place of `Bnd`. For `S.OK`,
`0 < c ≤ 1`, every admissible word choice and every sample: the actual blocks at height `k` lie in
`ℤ[ζ, 1/2]` with the public exponent `Eb k` and width `Wb k`, the local remainders with
`(Er k, Wr k)` and the corrections with `(Er k, Wr k + 1)`, and `Eb k ≤ Wb k ≤ BndS`,
`Er k ≤ BndS`, `Wr k ≤ 3 BndS + 1`, so a correction has width at most `3 BndS + 2`. -/
theorem blocks_exact_sharp (hS : S.OK) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {σf : S.SigmaF}
    {θ : S.WC} (hW : S.WordsOK σf θ c) :
    (∀ k, k ≤ S.L → ∀ A, (S.par c).Adm k A → ∀ ω,
      MatRE (Eb S c k) (Wb S c k) (blk (S.dataW σf θ c) k A ω)) ∧
    (∀ k, k < S.L → ∀ A, (S.par c).Adm (k + 1) A → ∀ κ ω,
      MatRE (Er S c k) (Wr S c k) (Sec5.rem (S.dataW σf θ c) k A κ ω) ∧
      MatRE (Er S c k) (Wr S c k + 1) (shift (S.dataW σf θ c) k A κ)) ∧
    (∀ k, k ≤ S.L → Eb S c k ≤ Wb S c k ∧ Wb S c k ≤ BndS S c) ∧
    (∀ k, k < S.L →
      Er S c k ≤ BndS S c ∧ Wr S c k ≤ 3 * BndS S c + 1 ∧ Wr S c k + 1 ≤ 3 * BndS S c + 2) := by
  obtain ⟨h1, h2, -, -⟩ := blocks_exact hS hc hc1 hW
  exact ⟨h1, h2, fun k hk => ⟨Eb_le_Wb c k, Wb_le_BndS hS c hk⟩, fun k hk =>
    ⟨Er_le_BndS hS c hk, Wr_le_BndS hS c hk, by have := Wr_le_BndS hS c hk; omega⟩⟩

/-- **Exact arithmetic for the targets with the description's bounds** (the compiler,
"Bit lengths"): `targets_exact` with the bounds of `targets_le_abs`. For `S.OK`, `0 < c ≤ 1`,
admissible words and an admissible root target over `ℤ[ζ, 1/2]` with exponent `e₀` and width `w₀`
(the description's `e_root`, `w_root`), every target of the tree at height `k` has the public
exponent `TE k ≤ max e₀ BndS + (L − k)(2ℓ + n)` and width
`TW k ≤ TE k + max w₀ (3 BndS + 2) + (L − k)(2V̄ + 3n + 5)`: the root sizes enter with the factor
one. -/
theorem targets_exact_sharp (hS : S.OK) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {σf : S.SigmaF}
    {θ : S.WC} (hW : S.WordsOK σf θ c) (e₀ w₀ : ℕ) :
    (∀ A, (S.par c).Adm S.L A → MatRE e₀ w₀ A → ∀ ω,
      TgtOK (S.dataW σf θ c) (TE S c e₀) (TW S c e₀ w₀) S.L A ω) ∧
    ∀ k, k ≤ S.L →
      TE S c e₀ k ≤ max e₀ (BndS S c) + (S.L - k) * (2 * nbW S.n + S.n) ∧
      TW S c e₀ w₀ k ≤
        TE S c e₀ k + max w₀ (3 * BndS S c + 2) + (S.L - k) * (2 * Vbar S + 3 * S.n + 5) :=
  ⟨(targets_exact hS hc hc1 hW e₀ w₀).1, fun _ hk => targets_le_abs hS c e₀ w₀ hk⟩

/-- **The error matrix of the root test** `Y = C − A` for `S.OK`, `0 < c ≤ 1`, admissible words
(`S.WordsOK σf θ c`) and an admissible root target `A` (`(S.par c).Adm S.L A`) of exponent `e₀` and
width `w₀`: at the common exponent `max (Eb L) e₀`. With `tpow_le_dyadic_iff` the root test with a
dyadic threshold is an exact comparison of integers of polynomial width. -/
theorem rootErr_exact (hS : S.OK) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {σf : S.SigmaF} {θ : S.WC}
    (hW : S.WordsOK σf θ c) {e₀ w₀ : ℕ} {A : Mat S.shape S.L} (hA : (S.par c).Adm S.L A)
    (hA0 : MatRE e₀ w₀ A) (ω : Samp S.shape S.L) :
    MatRE (max (Eb S c S.L) e₀)
      (max (Wb S c S.L + (max (Eb S c S.L) e₀ - Eb S c S.L)) (w₀ + (max (Eb S c S.L) e₀ - e₀)) + 1)
      (blk (S.dataW σf θ c) S.L A ω - A) := by
  have hB := ((blocks_exact hS hc hc1 hW).1 S.L le_rfl A hA ω).lift_le
    (le_max_left (Eb S c S.L) e₀)
  exact hB.sub (hA0.lift_le (le_max_right _ _))

end Graded.Exact
