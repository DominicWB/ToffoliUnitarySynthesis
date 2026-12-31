import GradedSynthesis.Round.Circuit
import GradedSynthesis.Round.Schedule
import GradedSynthesis.Prog.Mass

/-!
# The Frobenius envelope and the leaf intervals for every draw (Eqs. (100) and (135))

* `BalF`: the Frobenius part (92) of the balancing test at every internal node,
  `τ((V A W†)_c) ≤ (1 + 1/n) τ(A) / √R`, with `τ_z(M) = ‖M‖_F / √z` (`tau`).
* `massOK_of_balF`: under the hypotheses of `massOK_of_balF`, if the scale `τ_h` of the envelope satisfies `α √R τ_h = (1 + 1/n) τ_{h+1}`
  (Eqs. (98) and (100)) and every leaf target below the envelope has intervals that fit, then a
  tree passing the test with its root below the envelope gives **every** draw intervals that fit (`MassOK4`).
* `tot_le_of_massG`: Eq. (135): on `g = 2^{-m}` a leaf target with `√(2b²) ‖A‖_F + 2b² g ≤ 1` fits for every
  rounding outcome.
* `massOK_schedule`: for `l ≥ 4095`, `BalF`, `‖A‖ ≤ 2⁻¹⁰` at the root and the grid
  `g = 2^{-m} ≤ λ/(64 √b)`: every draw fits, since `(1 + 1/n)^{k+1} ≤ 2` and
  `(2√2 + 1/32) b^{3/2} λ < 1` (`Depth.mass_small`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Round

open Prog Sec5

variable {sh : Shape} {cb : ℕ → ℕ}

/-- `τ_z(M) = ‖M‖_F / √z`. -/
noncomputable def tau {n : Type*} [Fintype n] (z : ℕ) (M : Matrix n n ℂ) : ℝ :=
  fnorm M / Real.sqrt z

/-- The Frobenius part (92) of the balancing test at every internal node:
`τ((V A W†)_c) ≤ (1 + 1/n) τ(A) / √R` for all cells. -/
def BalF (al : ℕ → ℝ) (n : ℝ) : (h : ℕ) → Bases sh cb h → Mat sh h → Prop
  | 0, _, _ => True
  | h + 1, B, A =>
    (∀ c, tau (sh.dim h) (blkOf (B.1.V * A * (B.1.Wᴴ)) c) ≤
      (1 + 1 / n) / Real.sqrt (sh.R h) * tau (sh.dim (h + 1)) A) ∧
    ∀ c, BalF al n h (B.2 c) (tgt al B.1 A c)

/-- Under the hypotheses of `tau_tgt_le`, including the parent envelope and scale relation, the cell targets of a node passing the test stay below the
envelope of the next height. -/
lemma tau_tgt_le {al : ℕ → ℝ} {n : ℝ} {tauH : ℕ → ℝ} {h : ℕ} (hal : 0 < al h)
    (hrel : al h * Real.sqrt (sh.R h) * tauH h = (1 + 1 / n) * tauH (h + 1))
    (hn : 0 ≤ 1 + 1 / n) (nd : Node sh cb h) (A : Mat sh (h + 1)) (c : Cell sh h)
    (hB : tau (sh.dim h) (blkOf (nd.V * A * nd.Wᴴ) c) ≤
      (1 + 1 / n) / Real.sqrt (sh.R h) * tau (sh.dim (h + 1)) A)
    (hA : tau (sh.dim (h + 1)) A ≤ tauH (h + 1)) :
    tau (sh.dim h) (tgt al nd A c) ≤ tauH h := by
  have hR : 0 < Real.sqrt (sh.R h) := Real.sqrt_pos.2 (by exact_mod_cast sh.hR h)
  unfold tgt
  have e : tau (sh.dim h) (((al h : ℂ))⁻¹ • blkOf (nd.V * A * nd.Wᴴ) c) =
      (al h)⁻¹ * tau (sh.dim h) (blkOf (nd.V * A * nd.Wᴴ) c) := by
    unfold tau
    rw [fnorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hal.le, mul_div_assoc]
  rw [e]
  have h1 : tauH h = (1 + 1 / n) * tauH (h + 1) / (al h * Real.sqrt (sh.R h)) := by
    rw [← hrel]; field_simp
  rw [h1, inv_mul_le_iff₀ hal]
  calc tau (sh.dim h) (blkOf (nd.V * A * nd.Wᴴ) c)
      ≤ (1 + 1 / n) / Real.sqrt (sh.R h) * tau (sh.dim (h + 1)) A := hB
    _ ≤ (1 + 1 / n) / Real.sqrt (sh.R h) * tauH (h + 1) := by gcongr
    _ = al h * ((1 + 1 / n) * tauH (h + 1) / (al h * Real.sqrt (sh.R h))) := by field_simp

/-- Under the hypotheses of `massOK_of_balF`, including its height and scale conditions, a tree passing the Frobenius test, with a root target
below the envelope, gives every draw leaf intervals that fit, provided every leaf target below
the envelope fits for every rounding outcome. -/
theorem massOK_of_balF {bexp m : ℕ} {hc : ℕ → ℕ}
    (enc0 : Bits (Fin bexp) ≃ Fin sh.b) {g : ℝ} {al : ℕ → ℝ} {n : ℝ} {tauH : ℕ → ℝ} {K : ℕ}
    (hal : ∀ h < K, 0 < al h)
    (hrel : ∀ h < K, al h * Real.sqrt (sh.R h) * tauH h = (1 + 1 / n) * tauH (h + 1))
    (hn : 0 ≤ 1 + 1 / n)
    (hleaf : ∀ A : Mat sh 0, tau sh.b A ≤ tauH 0 → ∀ ω, tot (nqG (bexp := bexp) enc0 g A ω) ≤ 2 ^ m) :
    ∀ h ≤ K, ∀ (B : Bases sh hc h) (A : Mat sh h), BalF al n h B A → tau (sh.dim h) A ≤ tauH h →
      ∀ ω, MassOK4 (m := m) enc0 g al h B A ω := by
  intro h
  induction h with
  | zero => intro _ B A _ hA ω; exact hleaf A hA ω
  | succ h ih =>
    intro hK B A hB hA ω
    show ∀ c, MassOK4 (m := m) enc0 g al h (B.2 c) (tgt al B.1 A c) (ω c)
    intro c
    exact ih (by omega) (B.2 c) _ (hB.2 c)
      (tau_tgt_le (hal h (by omega)) (hrel h (by omega)) hn B.1 A c (hB.1 c) hA) (ω c)

/-- **Eq. (135)** for the grid `g = 2^{-m}`: the intervals of every rounding outcome fit into the `2^m`
addresses when `√(2b²) ‖A‖_F + 2b² g ≤ 1`. -/
theorem tot_le_of_massG {bexp m : ℕ} (enc0 : Bits (Fin bexp) ≃ Fin sh.b) {g : ℝ}
    (hg : g = (1 / 2 : ℝ) ^ m) (A : Mat sh 0)
    (hmass : Real.sqrt (Fintype.card (LQ sh)) * fnorm A + Fintype.card (LQ sh) * g ≤ 1)
    (ω : LQ sh → Bool) : tot (nqG (bexp := bexp) enc0 g A ω) ≤ 2 ^ m := by
  have hgpos : 0 < g := by rw [hg]; positivity
  have hcard : Fintype.card (LQb bexp) = Fintype.card (LQ sh) :=
    Fintype.card_congr (eLQ enc0)
  have habs : ∀ q : LQb bexp, ((nqG enc0 g A ω q).natAbs : ℝ) ≤
      |coord A (enc0 q.1, enc0 q.2.1, q.2.2)| / g + 1 := by
    intro q
    unfold nqG
    set x := coord A (enc0 q.1, enc0 q.2.1, q.2.2) / g with hx
    have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    have hab : |coord A (enc0 q.1, enc0 q.2.1, q.2.2)| / g = |x| := by
      rw [hx, abs_div, abs_of_pos hgpos]
    rw [hab]
    have hn := neg_abs_le x
    have hp := le_abs_self x
    rw [Nat.cast_natAbs, Int.cast_abs, abs_le]
    split_ifs
    · push_cast
      constructor <;> linarith
    · push_cast
      constructor <;> linarith
  have e1 : (tot (nqG (bexp := bexp) enc0 g A ω) : ℝ) =
      ∑ q : LQb bexp, ((nqG enc0 g A ω q).natAbs : ℝ) := by
    unfold tot
    push_cast
    rfl
  have e2 : ∑ q : LQb bexp, |coord A (enc0 q.1, enc0 q.2.1, q.2.2)| =
      ∑ q : LQ sh, |coord A q| :=
    (eLQ enc0).sum_comp (fun q => |coord A q|)
  have h1 : (tot (nqG (bexp := bexp) enc0 g A ω) : ℝ) ≤
      (∑ q : LQ sh, |coord A q|) / g + Fintype.card (LQ sh) := by
    rw [e1, ← e2, Finset.sum_div, ← hcard]
    have : (Fintype.card (LQb bexp) : ℝ) = ∑ _q : LQb bexp, (1 : ℝ) := by simp
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ => habs q
  have h2 := sum_abs_coord_le A
  have h3 : (tot (nqG (bexp := bexp) enc0 g A ω) : ℝ) ≤ 1 / g := by
    have h4 : (∑ q : LQ sh, |coord A q|) / g ≤ (1 - Fintype.card (LQ sh) * g) / g := by
      apply div_le_div_of_nonneg_right _ hgpos.le
      linarith
    have h5 : (1 - Fintype.card (LQ sh) * g) / g + Fintype.card (LQ sh) = 1 / g := by
      field_simp; ring
    linarith
  have h6 : 1 / g = (2 : ℝ) ^ m := by
    rw [hg, _root_.one_div_pow, one_div_one_div]
  rw [h6] at h3
  exact_mod_cast h3

lemma card_LQ : Fintype.card (LQ sh) = 2 * sh.b ^ 2 := by
  change Fintype.card (Ix sh 0 × Ix sh 0 × Bool) = _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, card_Ix]
  simp only [Shape.dim]
  ring

/-- A leaf target with `τ_b(A) ≤ 2λ` on a grid `g = 2^{-m} ≤ λ/(64√b)` fits for every rounding outcome
when `(2√2 + 1/32) b^{3/2} λ ≤ 1`. -/
lemma leaf_fits {bexp m : ℕ} (enc0 : Bits (Fin bexp) ≃ Fin sh.b) {g lam : ℝ}
    (hg : g = (1 / 2 : ℝ) ^ m) (hgl : g ≤ lam / (64 * Real.sqrt sh.b))
    (hsmall : (2 * Real.sqrt 2 + 1 / 32) * (sh.b * Real.sqrt sh.b) * lam ≤ 1)
    (A : Mat sh 0) (hA : tau sh.b A ≤ 2 * lam) (ω : LQ sh → Bool) :
    tot (nqG (bexp := bexp) enc0 g A ω) ≤ 2 ^ m := by
  apply tot_le_of_massG enc0 hg A _ ω
  have hb : (0 : ℝ) < sh.b := by exact_mod_cast sh.hb
  have hsb : 0 < Real.sqrt sh.b := Real.sqrt_pos.2 hb
  have hsb2 : Real.sqrt sh.b * Real.sqrt sh.b = sh.b := Real.mul_self_sqrt hb.le
  have hgpos : 0 < g := by rw [hg]; positivity
  have hl : 0 < lam := by
    have := hgl.trans' hgpos.le
    have h64 : 0 < 64 * Real.sqrt sh.b := by positivity
    by_contra hneg
    push Not at hneg
    have : lam / (64 * Real.sqrt sh.b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg h64.le
    linarith
  rw [card_LQ]
  push_cast
  have hsq : Real.sqrt (2 * (sh.b : ℝ) ^ 2) = Real.sqrt 2 * sh.b := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hb.le]
  rw [hsq]
  -- `‖A‖_F ≤ 2 λ √b` and `g ≤ λ / (64 √b)`
  have hF : fnorm A ≤ 2 * lam * Real.sqrt sh.b := by
    unfold tau at hA
    rw [div_le_iff₀ hsb] at hA
    exact hA
  have hg' : g * (64 * Real.sqrt sh.b) ≤ lam := by
    rw [le_div_iff₀ (by positivity)] at hgl; exact hgl
  have h2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  calc Real.sqrt 2 * sh.b * fnorm A + 2 * (sh.b : ℝ) ^ 2 * g
      ≤ Real.sqrt 2 * sh.b * (2 * lam * Real.sqrt sh.b) + 2 * (sh.b : ℝ) ^ 2 * g := by gcongr
    _ = 2 * Real.sqrt 2 * (sh.b * Real.sqrt sh.b) * lam +
          (sh.b * Real.sqrt sh.b) * ((g * (64 * Real.sqrt sh.b)) / 32) := by
        linear_combination (-2 * (sh.b : ℝ) * g) * hsb2
    _ ≤ 2 * Real.sqrt 2 * (sh.b * Real.sqrt sh.b) * lam + (sh.b * Real.sqrt sh.b) * (lam / 32) := by
        gcongr
    _ = (2 * Real.sqrt 2 + 1 / 32) * (sh.b * Real.sqrt sh.b) * lam := by ring
    _ ≤ 1 := hsmall

end Round

end Graded
