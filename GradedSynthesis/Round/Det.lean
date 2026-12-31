import GradedSynthesis.Round.Tree

/-!
# The deterministic part of the rounding estimate (Section 5.5)

Under `Scales` at heights up to `K`, for a fixed tree with unitary bases and the operator envelope `‖A‖ ≤ a` at every internal node,
and for **every** leaf draw on which the leaf contribution satisfies `‖X‖ ≤ λ/8` at every
internal node, the remainder `R = C - A - X` satisfies `‖R‖ ≤ 2tλ` at every internal node
(`det_rem`), so `‖C - A‖ ≤ λ/4` (`det_block`). At the root this is Eq. (42) with the scheduled root scale `c`.

The induction follows Eq. (107): with `Â = α [C_c]`,
`C - A - X = V† (𝒢(2Â) - Â) W + V† α [R_c] W`. The children remainders contribute at most
`2√D t' λ ≤ tλ` (Eq. (129), `Scales.tt_succ`), or nothing at the last internal level;
`‖Â‖ ≤ 5a/4` follows; and Lemma 4.1 (`Sec2.norm_Gmap_sub_le`) adds at most `δ = tλ`.

The scale relations are collected in `Scales` (in height form; `Round/Schedule.lean`
instantiates them with the schedule of Section 5.3).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Round

open Sec5

variable {sh : Shape} {cb : ℕ → ℕ}

/-- The scale relations at the internal heights `h + 1 ≤ K` (Sections 5.1–5.3 in height form):
`al h = α`, `lamH h = λ`, `aH h = a` and `tH h = t` at the node of height `h + 1` or `h`. -/
structure Scales (sh : Shape) (cb : ℕ → ℕ) (al lamH aH tH : ℕ → ℝ) (K : ℕ) : Prop where
  al_pos : ∀ h < K, 0 < al h
  lam_pos : ∀ h ≤ K, 0 < lamH h
  al_mul : ∀ h < K, al h * Real.sqrt (sh.R h) * lamH h = lamH (h + 1)
  tt_succ : ∀ h < K, 0 < h → Real.sqrt (sh.R h) * tH h ≤ tH (h + 1) / 2
  tt_le : ∀ h < K, 2 * tH (h + 1) ≤ 1 / 8
  del_le : ∀ h < K, 256 / 105 * ((cb h : ℝ) + 1) ^ 4 * (5 / 2 * aH (h + 1)) ^ 5 ≤
    tH (h + 1) * lamH (h + 1)
  rr_aa : ∀ h < K, 5 * ((cb h : ℝ) + 1) * aH (h + 1) ≤ 1 / 2
  lam_le : ∀ h < K, lamH (h + 1) ≤ aH (h + 1)

/-- The remainder allowance: `0` at a leaf and `2tλ` at an internal node. -/
noncomputable def rem (lamH tH : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | h + 1 => 2 * tH (h + 1) * lamH (h + 1)

lemma norm_conj_le' {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {V W : Matrix n n ℂ}
    (hV : V ∈ unitaryGroup n ℂ) (hW : W ∈ unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    ‖V * M * Wᴴ‖ ≤ ‖M‖ := by
  have hV' : Vᴴ ∈ unitaryGroup n ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV
  have hW' : Wᴴ ∈ unitaryGroup n ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hW
  have := norm_conj_le hV' hW' M
  rwa [conjTranspose_conjTranspose] at this

variable {al lamH aH tH : ℕ → ℝ} {K : ℕ} {g : ℝ}

lemma Scales.tH_nonneg (hS : Scales sh cb al lamH aH tH K) {h : ℕ} (hh : h < K) :
    0 ≤ tH (h + 1) := by
  have h1 := hS.del_le h hh
  have h2 := hS.lam_pos (h + 1) hh
  have ha : 0 ≤ aH (h + 1) := h2.le.trans (hS.lam_le h hh)
  have h3 : 0 ≤ 256 / 105 * ((cb h : ℝ) + 1) ^ 4 * (5 / 2 * aH (h + 1)) ^ 5 := by positivity
  by_contra hneg
  have : tH (h + 1) * lamH (h + 1) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) h2
  linarith

lemma rem_nonneg (hS : Scales sh cb al lamH aH tH K) {h : ℕ} (hh : h ≤ K) :
    0 ≤ rem lamH tH h := by
  cases h with
  | zero => exact le_rfl
  | succ h =>
    have := hS.tH_nonneg (by omega : h < K)
    have := hS.lam_pos (h + 1) hh
    simp only [rem]
    positivity

/-- The children remainders: `α R (2t'λ') ≤ tλ` (Eq. (129)), and `0` at the last internal
level. -/
lemma rem_child (hS : Scales sh cb al lamH aH tH K) {h : ℕ} (hh : h < K) :
    al h * ((sh.R h : ℝ) * rem lamH tH h) ≤ tH (h + 1) * lamH (h + 1) := by
  cases h with
  | zero =>
    simp only [rem, mul_zero]
    exact mul_nonneg (hS.tH_nonneg hh) (hS.lam_pos 1 hh).le
  | succ h' =>
    have h1 := hS.al_mul (h' + 1) hh
    have h2 := hS.tt_succ (h' + 1) hh (by omega)
    have hR0 : (0 : ℝ) ≤ sh.R (h' + 1) := Nat.cast_nonneg _
    have hsq : Real.sqrt (sh.R (h' + 1)) * Real.sqrt (sh.R (h' + 1)) = sh.R (h' + 1) :=
      Real.mul_self_sqrt hR0
    have hl : 0 < lamH (h' + 1 + 1) := hS.lam_pos _ hh
    have e : al (h' + 1) * ((sh.R (h' + 1) : ℝ) * rem lamH tH (h' + 1)) =
        2 * (Real.sqrt (sh.R (h' + 1)) * tH (h' + 1)) *
          (al (h' + 1) * Real.sqrt (sh.R (h' + 1)) * lamH (h' + 1)) := by
      simp only [rem]
      linear_combination (-(2 * al (h' + 1) * tH (h' + 1) * lamH (h' + 1))) * hsq
    rw [e, h1]
    have := mul_le_mul_of_nonneg_right h2 hl.le
    linarith

/-- The algebra of the decomposition `C - A - X = V† (𝒢(2Â) - Â) W + V† α [R_c] W`. -/
lemma conj_decomp {n : Type*} [Fintype n] [DecidableEq n] (V W G P Q S ahat : Matrix n n ℂ)
    (hs : ahat = P + Q + S) :
    Vᴴ * G * W - Vᴴ * P * W - Vᴴ * Q * W = Vᴴ * (G - ahat) * W + Vᴴ * S * W := by
  subst hs
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
  abel

lemma ix_nonempty (k : ℕ) : Nonempty (Ix sh k) := by
  rw [← Fintype.card_pos_iff, card_Ix]; exact dim_pos sh k

/-- Under `Scales` with `h ≤ K` and `Fixed`, on every draw satisfying `Good`, the remainder
`C - A - X` is at most `2tλ` at every internal node. -/
theorem det_rem (hS : Scales sh cb al lamH aH tH K) :
    ∀ h ≤ K, ∀ (B : Bases sh cb h) (A : Mat sh h) (ω : Om sh h),
      Fixed al aH h B A → Good g al lamH h B A ω →
      ‖blk g al h B A ω - A - lx g al h B A ω‖ ≤ rem lamH tH h := by
  intro h
  induction h with
  | zero =>
    intro _ B A ω _ _
    simp only [blk, lx, rem]
    rw [show rnd g A ω - A - (rnd g A ω - A) = 0 by abel, norm_zero]
  | succ h ih =>
    intro hK B A ω hF hG
    obtain ⟨hV, hW, hA, hFk⟩ := hF
    obtain ⟨hX, hGk⟩ := hG
    have hhK : h < K := by omega
    haveI : Nonempty (Ix sh (h + 1)) := ix_nonempty (h + 1)
    have hα0 : 0 < al h := hS.al_pos h hhK
    obtain ⟨T, hT⟩ : ∃ T : Cell sh h → Mat sh h, T = fun c => tgt al B.1 A c := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C : Cell sh h → Mat sh h,
        C = fun c => blk g al h (B.2 c) (tgt al B.1 A c) (ω c) := ⟨_, rfl⟩
    obtain ⟨X, hXd⟩ : ∃ X : Cell sh h → Mat sh h,
        X = fun c => lx g al h (B.2 c) (tgt al B.1 A c) (ω c) := ⟨_, rfl⟩
    have hRb : ∀ c, ‖C c - T c - X c‖ ≤ rem lamH tH h := by
      intro c
      rw [hC, hXd, hT]
      exact ih (by omega) (B.2 c) _ (ω c) (hFk c) (hGk c)
    have hblk : blk g al (h + 1) B A ω =
        (B.1.V)ᴴ * Sec2.Gmap B.1.γ ((2 : ℂ) • ((al h : ℂ) • asm C)) * B.1.W := by
      rw [hC]; rfl
    have hlx : lx g al (h + 1) B A ω = (B.1.V)ᴴ * ((al h : ℂ) • asm X) * B.1.W := by
      rw [hXd]; rfl
    have hAeq : (B.1.V)ᴴ * ((al h : ℂ) • asm T) * B.1.W = A := by
      rw [hT]; exact conj_asm_tgt al (ne_of_gt hα0) B.1 hV hW A
    rw [hblk, hlx]
    rw [hlx] at hX
    clear hblk hlx hC hXd hT hFk hGk ih
    obtain ⟨R, hR⟩ : ∃ R : Cell sh h → Mat sh h, R = fun c => C c - T c - X c := ⟨_, rfl⟩
    have hsplit : (al h : ℂ) • asm C =
        (al h : ℂ) • asm T + (al h : ℂ) • asm X + (al h : ℂ) • asm R := by
      rw [← smul_add, ← smul_add, ← asm_add, ← asm_add, hR]
      congr 2
      funext c
      show C c = T c + X c + (C c - T c - X c)
      abel
    have hRb' : ∀ c, ‖R c‖ ≤ rem lamH tH h := by rw [hR]; exact hRb
    -- the children remainders
    have hRsum : ‖(al h : ℂ) • asm R‖ ≤ tH (h + 1) * lamH (h + 1) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα0.le]
      have hasm := norm_asm_le R (rem_nonneg hS (by omega : h ≤ K)) hRb'
      exact (mul_le_mul_of_nonneg_left hasm hα0.le).trans (rem_child hS hhK)
    -- the size of the assembled input
    have hT1 : ‖(al h : ℂ) • asm T‖ ≤ aH (h + 1) := by
      have e : (al h : ℂ) • asm T = B.1.V * A * (B.1.W)ᴴ := by
        rw [← hAeq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_right hV, Matrix.one_mul,
          Matrix.mul_assoc, unitary_right hW, Matrix.mul_one]
      rw [e]
      exact (norm_conj_le' hV hW A).trans hA
    have hX1 : ‖(al h : ℂ) • asm X‖ ≤ lamH (h + 1) / 8 := by
      have e : (al h : ℂ) • asm X = B.1.V * ((B.1.V)ᴴ * ((al h : ℂ) • asm X) * B.1.W) *
          (B.1.W)ᴴ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_right hV, Matrix.one_mul,
          Matrix.mul_assoc, unitary_right hW, Matrix.mul_one]
      rw [e]
      exact (norm_conj_le' hV hW _).trans hX
    have htl := hS.tt_le h hhK
    have hl := hS.lam_pos (h + 1) hK
    have hla := hS.lam_le h hhK
    have h5 : tH (h + 1) * lamH (h + 1) ≤ lamH (h + 1) / 16 := by
      have := mul_le_mul_of_nonneg_right htl hl.le
      linarith
    have hahat_le : ‖(al h : ℂ) • asm C‖ ≤ 5 / 4 * aH (h + 1) := by
      rw [hsplit]
      have h3 := norm_add_le ((al h : ℂ) • asm T + (al h : ℂ) • asm X) ((al h : ℂ) • asm R)
      have h4 := norm_add_le ((al h : ℂ) • asm T) ((al h : ℂ) • asm X)
      linarith
    -- Lemma 4.1
    generalize hah : (al h : ℂ) • asm C = ahat at hsplit hahat_le
    have hB2 : ‖(2 : ℂ) • ahat‖ ≤ 5 / 2 * aH (h + 1) := by
      rw [norm_smul]
      have : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [this]
      linarith
    have hsmall : 2 * ((cb h : ℝ) + 1) * ‖(2 : ℂ) • ahat‖ ≤ 1 / 2 := by
      have := hS.rr_aa h hhK
      have hcb : (0 : ℝ) ≤ (cb h : ℝ) + 1 := by positivity
      calc 2 * ((cb h : ℝ) + 1) * ‖(2 : ℂ) • ahat‖
          ≤ 2 * ((cb h : ℝ) + 1) * (5 / 2 * aH (h + 1)) := by gcongr
        _ = 5 * ((cb h : ℝ) + 1) * aH (h + 1) := by ring
        _ ≤ 1 / 2 := this
    have hG5 := Sec2.norm_Gmap_sub_le B.1.γ ((2 : ℂ) • ahat) hsmall
    have hhalf : (1 / 2 : ℂ) • ((2 : ℂ) • ahat) = ahat := by
      rw [smul_smul]; norm_num
    rw [hhalf] at hG5
    have hloc : ‖Sec2.Gmap B.1.γ ((2 : ℂ) • ahat) - ahat‖ ≤ tH (h + 1) * lamH (h + 1) := by
      calc ‖Sec2.Gmap B.1.γ ((2 : ℂ) • ahat) - ahat‖
          ≤ 256 / 105 * ((cb h : ℝ) + 1) ^ 4 * ‖(2 : ℂ) • ahat‖ ^ 5 := hG5
        _ ≤ 256 / 105 * ((cb h : ℝ) + 1) ^ 4 * (5 / 2 * aH (h + 1)) ^ 5 := by gcongr
        _ ≤ tH (h + 1) * lamH (h + 1) := hS.del_le h hhK
    -- the decomposition
    generalize Sec2.Gmap B.1.γ ((2 : ℂ) • ahat) = G at hloc ⊢
    conv_lhs => rw [← hAeq]
    rw [conj_decomp _ _ G _ _ _ ahat hsplit]
    calc ‖(B.1.V)ᴴ * (G - ahat) * B.1.W + (B.1.V)ᴴ * ((al h : ℂ) • asm R) * B.1.W‖
        ≤ ‖(B.1.V)ᴴ * (G - ahat) * B.1.W‖ + ‖(B.1.V)ᴴ * ((al h : ℂ) • asm R) * B.1.W‖ :=
          norm_add_le _ _
      _ ≤ ‖G - ahat‖ + ‖(al h : ℂ) • asm R‖ :=
          add_le_add (norm_conj_le hV hW _) (norm_conj_le hV hW _)
      _ ≤ tH (h + 1) * lamH (h + 1) + tH (h + 1) * lamH (h + 1) := add_le_add hloc hRsum
      _ = rem lamH tH (h + 1) := by simp only [rem]; ring

/-- Under `Scales` with `h + 1 ≤ K` and `Fixed`, **`‖C - A‖ ≤ λ/4` at every internal node** of a fixed tree, on every draw satisfying
`Good`. -/
theorem det_block (hS : Scales sh cb al lamH aH tH K) {h : ℕ} (hK : h + 1 ≤ K)
    (B : Bases sh cb (h + 1)) (A : Mat sh (h + 1)) (ω : Om sh (h + 1))
    (hF : Fixed al aH (h + 1) B A) (hG : Good g al lamH (h + 1) B A ω) :
    ‖blk g al (h + 1) B A ω - A‖ ≤ lamH (h + 1) / 4 := by
  have h1 := det_rem hS (h + 1) hK B A ω hF hG
  have h2 := hG.1
  have h3 := hS.tt_le h (by omega)
  have h4 := hS.lam_pos (h + 1) hK
  simp only [rem] at h1
  have e : blk g al (h + 1) B A ω - A =
      (blk g al (h + 1) B A ω - A - lx g al (h + 1) B A ω) + lx g al (h + 1) B A ω := by abel
  rw [e]
  calc ‖(blk g al (h + 1) B A ω - A - lx g al (h + 1) B A ω) + lx g al (h + 1) B A ω‖
      ≤ ‖blk g al (h + 1) B A ω - A - lx g al (h + 1) B A ω‖ + ‖lx g al (h + 1) B A ω‖ :=
        norm_add_le _ _
    _ ≤ 2 * tH (h + 1) * lamH (h + 1) + lamH (h + 1) / 8 := add_le_add h1 h2
    _ ≤ lamH (h + 1) / 4 := by
        have := mul_le_mul_of_nonneg_right h3 h4.le
        linarith

end Round

end Graded
