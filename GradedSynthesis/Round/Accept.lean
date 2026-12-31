import GradedSynthesis.Round.Seeds

/-!
# The compiler's acceptance tests and the success bound (Sections 5.5 and 8.1)

The search tests both absolute child envelopes. The success proofs use `Fixed` (unitary bases
and the operator envelope at internal nodes) and `LeafTau` (leaf Frobenius bound `2λ₀`).
Here `λ₀` is the leaf scale in height notation. For `l ≥ 4095`, `Uni` and root norm at most
`c = 2⁻¹⁰`, (92)–(93) imply this evidence by `fixed_leafTau_of_bal`.

* `tot_le_est`: `Σ_q |n_q| ≤ √(2b²) ‖A‖_F / g + 2b²` for `g > 0` and every draw;
* `tot_le_384`, `lenOK_of_leafTau`: for `l ≥ 4095`, on the grid of the schedule (`g > λ/(128 √b)`) and with
  `τ_b ≤ 2λ` every leaf has `Σ_q |n_q| ≤ (256√2 + 2) b² ≤ 384 b²`, so its code fits into
  `21 b²` bits (`LenOK`), **for every draw**, including draws rejected by the root test;
* `massOK_of_leafTau` gives interval fit for `l ≥ 4095`, `LeafTau` at `2λ₀` and `g = 2^{-m} ≤ λ₀/(64√b)`.
* With that layout and dyadic grid, `Fixed`, `ColL` and `LeafTau` at `2λ₀`,
  `progBlock_within_abs` gives block error at most `c/4` with probability at least `1/2`.
* For `l ≥ 4095` and a seed tree, `decBlock_genD` uses the scheduled grid and `LeafTau` at
  `2λ₀`. With `Fixed` also, `decBlock_within` gives decoded root error at most `c/4` with
  probability at least `1/2` over a fresh draw.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Round

open Prog Logical Sec5 Depth

variable {sh : Shape} {cb : ℕ → ℕ}

/-- The Frobenius envelope at the leaves: `τ_b(T) ≤ t₀` for every leaf target. -/
def LeafTau (al : ℕ → ℝ) (t0 : ℝ) : (h : ℕ) → Bases sh cb h → Mat sh h → Prop
  | 0, _, A => tau sh.b A ≤ t0
  | h + 1, B, A => ∀ c, LeafTau al t0 h (B.2 c) (tgt al B.1 A c)

/-! ### The leaf estimates -/

/-- For `g > 0`, **the intermediate estimate of Eq. (136)**: `Σ_q |n_q| ≤ √(2b²) ‖A‖_F / g + 2b²` for every
rounding outcome. -/
lemma tot_le_est {bexp : ℕ} (enc0 : Bits (Fin bexp) ≃ Fin sh.b) {g : ℝ} (hg : 0 < g)
    (A : Mat sh 0) (ω : LQ sh → Bool) :
    (tot (nqG (bexp := bexp) enc0 g A ω) : ℝ) ≤
      Real.sqrt (Fintype.card (LQ sh)) * fnorm A / g + Fintype.card (LQ sh) := by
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
      rw [hx, abs_div, abs_of_pos hg]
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
  have h3 : (∑ q : LQ sh, |coord A q|) / g ≤
      Real.sqrt (Fintype.card (LQ sh)) * fnorm A / g :=
    div_le_div_of_nonneg_right h2 hg.le
  linarith

/-- **The leaf code length bound on the schedule**: with `τ_b(A) ≤ 2λ` and the grid
`g = 2^{-gridExp l} > λ/(128 √b)`, every rounding outcome has `Σ_q |n_q| ≤ 384 b²`. -/
lemma tot_le_384 {l : ℕ} (A : Mat (shp l) 0) (hA : tau (shp l).b A ≤ 2 * lamS l 0)
    (ω : LQ (shp l) → Bool) :
    tot (nqG (bexp := bexp l) (enc0L l) ((1 / 2 : ℝ) ^ gridExp l) A ω) ≤
      384 * (2 ^ bexp l) ^ 2 := by
  set g : ℝ := (1 / 2 : ℝ) ^ gridExp l with hgdef
  have hg : 0 < g := by positivity
  have hb : ((shp l).b : ℝ) = 2 ^ bexp l := by simp [shp]
  have hb0 : (0 : ℝ) < (shp l).b := by exact_mod_cast (shp l).hb
  have hsb : 0 < Real.sqrt (shp l).b := Real.sqrt_pos.2 hb0
  have hsb2 : Real.sqrt (shp l).b * Real.sqrt (shp l).b = (shp l).b := Real.mul_self_sqrt hb0.le
  have hlam : 0 < lamS l 0 := Depth.lam_pos _ _
  -- the grid window
  have hgw : lamS l 0 < 128 * Real.sqrt (shp l).b * g := by
    have h1 := (grid_spec l).1
    rw [← one_div] at h1
    have h2 : gridX l = lamS l 0 / (64 * Real.sqrt (shp l).b) := rfl
    rw [h2] at h1
    have h3 : lamS l 0 / (64 * Real.sqrt (shp l).b) < 2 * g := by
      rw [hgdef]; linarith
    rw [div_lt_iff₀ (by positivity)] at h3
    linarith
  -- the Frobenius norm
  have hF : fnorm A ≤ 2 * lamS l 0 * Real.sqrt (shp l).b := by
    unfold tau at hA
    rw [div_le_iff₀ hsb] at hA
    exact hA
  have hest := tot_le_est (enc0L l) hg A ω
  rw [card_LQ] at hest
  push_cast at hest
  have hsq : Real.sqrt (2 * ((shp l).b : ℝ) ^ 2) = Real.sqrt 2 * (shp l).b := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hb0.le]
  rw [hsq] at hest
  have hs2 : Real.sqrt 2 ≤ 1.42 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  -- √2 b ‖A‖_F / g ≤ 256 √2 b²
  have hmain : Real.sqrt 2 * (shp l).b * fnorm A / g ≤ 256 * Real.sqrt 2 * ((shp l).b) ^ 2 := by
    rw [div_le_iff₀ hg]
    calc Real.sqrt 2 * (shp l).b * fnorm A
        ≤ Real.sqrt 2 * (shp l).b * (2 * lamS l 0 * Real.sqrt (shp l).b) := by gcongr
      _ ≤ Real.sqrt 2 * (shp l).b *
            (2 * (128 * Real.sqrt (shp l).b * g) * Real.sqrt (shp l).b) := by gcongr
      _ = 256 * Real.sqrt 2 * ((shp l).b) ^ 2 * g := by
          rw [show 2 * (128 * Real.sqrt (shp l).b * g) * Real.sqrt (shp l).b =
            256 * (Real.sqrt (shp l).b * Real.sqrt (shp l).b) * g by ring, hsb2]
          ring
  have htot : (tot (nqG (bexp := bexp l) (enc0L l) g A ω) : ℝ) ≤ 384 * ((shp l).b) ^ 2 := by
    have hb2 : 0 ≤ ((shp l).b : ℝ) ^ 2 := by positivity
    nlinarith
  rw [hb] at htot
  exact_mod_cast htot

/-! ### Every draw fits -/

/-- For `l ≥ 4095` on the scheduled grid, `LeafTau` at `2 * lamS l 0` gives every draw leaf codes that fit their `21 b²` bits. -/
theorem lenOK_of_leafTau {l : ℕ} (hl : 4095 ≤ l) {F : SeedFamily l} :
    ∀ (h : ℕ) (S : STree F h) (A : Mat (shp l) h),
      LeafTau (alS l) (2 * lamS l 0) h (basesT hl h S) A →
      ∀ ω, LenOK hl ((1 / 2 : ℝ) ^ gridExp l) h S A ω
  | 0, _, _, hA, ω => Micro.length_encListB_le _ _ (tot_le_384 _ hA ω)
  | h + 1, S, _, hA, ω => fun c => lenOK_of_leafTau hl h (S.2 c) _ (hA c) (ω c)

/-- For `l ≥ 4095`, `g = 2^{-m} ≤ λ₀/(64√b)` and `LeafTau` at `2λ₀`, every draw fits its intervals. -/
theorem massOK_of_leafTau {l : ℕ} (hl : 4095 ≤ l) {m : ℕ} {g : ℝ} (hg : g = (1 / 2 : ℝ) ^ m)
    (hgl : g ≤ lamS l 0 / (64 * Real.sqrt (shp l).b)) :
    ∀ (h : ℕ) (B : Bases (shp l) (cbS l) h) (A : Mat (shp l) h),
      LeafTau (alS l) (2 * lamS l 0) h B A →
      ∀ ω, MassOK4 (m := m) (enc0L l) g (alS l) h B A ω
  | 0, _, A, hA, ω => by
    refine leaf_fits (enc0L l) hg hgl ?_ A hA ω
    have := mass_small hl
    simp only [shp]
    push_cast
    simp only [lamS, Nat.sub_zero] at this ⊢
    linarith
  | h + 1, B, A, hA, ω => fun c => massOK_of_leafTau hl hg hgl h (B.2 c) _ (hA c) (ω c)

lemma LeafTau.mono {al : ℕ → ℝ} {t0 t1 : ℝ} (ht : t0 ≤ t1) :
    ∀ {h : ℕ} {B : Bases sh cb h} {A : Mat sh h}, LeafTau al t0 h B A → LeafTau al t1 h B A
  | 0, _, _, hA => hA.trans ht
  | _ + 1, _, _, hA => fun c => LeafTau.mono ht (hA c)

/-! ### The success bound under the compiler's tests -/

/-- For `l ≥ 4095` and `g = 2^{-m} ≤ lamS l 0 / (64√b)`, for a fixed tree with unitary bases,
`‖A‖ ≤ a` at every internal node (`Fixed`, the absolute operator envelopes (100)), `τ_b ≤ 2λ` at
the leaves and the public colouring `ColL`, a fresh leaf draw gives an actual program with clean block within `c/4` of
the target with probability at least `1/2`. -/
theorem progBlock_within_abs {l : ℕ} (hl : 4095 ≤ l) {m : ℕ} {g : ℝ} (hg : g = (1 / 2 : ℝ) ^ m)
    (hgl : g ≤ lamS l 0 / (64 * Real.sqrt (shp l).b))
    (B : Bases (shp l) (cbS l) (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (hF : Fixed (alS l) (aS l) (kk l + 1) B A) (hcol : ColL hl B)
    (hτ : LeafTau (alS l) (2 * lamS l 0) (kk l + 1) B A) :
    1 / 2 ≤ (law g (alS l) (kk l + 1) B A).P
      {ω | ‖progBlock hl m g B A ω - A‖ ≤ 2⁻¹ ^ 10 / 4} := by
  have hgpos : 0 < g := by rw [hg]; positivity
  have h1 := root_within (scales hl) hgpos hgl le_rfl B A hF
  have h2 := fl_schedule hl
  rw [lamS_root] at h1
  have e : {ω | ‖progBlock hl m g B A ω - A‖ ≤ 2⁻¹ ^ 10 / 4} =
      {ω | ‖blk g (alS l) (kk l + 1) B A ω - A‖ ≤ 2⁻¹ ^ 10 / 4} := by
    ext ω
    have hb : progBlock hl m g B A ω = blk g (alS l) (kk l + 1) B A ω :=
      progU4_block (enc0L l) (encBL hl) (kk l + 1) (grpL hl) (fun k _ p => grpL_encBL hl k p) hg
        (fun k _ => alS_eq hl k) (kk l + 1) le_rfl B A ω hF.uni hcol
        (massOK_of_leafTau hl hg hgl _ B A hτ ω)
    simp only [Set.mem_setOf_eq, hb]
  rw [e]
  linarith

/-! ### The decoded finite program -/

section Decoded

variable {l : ℕ} {F : SeedFamily l}

/-- The grid of the schedule. -/
noncomputable abbrev gS (l : ℕ) : ℝ := (1 / 2 : ℝ) ^ gridExp l

lemma gS_le (l : ℕ) : gS l ≤ lamS l 0 / (64 * Real.sqrt (shp l).b) := by
  have := (grid_spec l).2
  unfold gS
  rw [one_div]
  exact this

/-- The transported clean block of the unitary decoded from a description of the root. -/
noncomputable def decBlock (hl : 4095 ≤ l) (x : FDesc F (kk l + 1)) : Mat (shp l) (kk l + 1) :=
  toIx (enc0L l) (encBL hl) (kk l + 1)
    ((Jw (WWL l) (DWL l))ᴴ * decU hl (kk l + 1) x * Jw (WWL l) (DWL l))

/-- For `l ≥ 4095` on the scheduled grid, **the decoded root block of a generated description is the actual block of Eq. (105)**, for
every draw, when the tree satisfies the leaf Frobenius envelope. -/
theorem decBlock_genD (hl : 4095 ≤ l) (S : STree F (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (hτ : LeafTau (alS l) (2 * lamS l 0) (kk l + 1) (basesT hl _ S) A)
    (ω : Om (shp l) (kk l + 1)) :
    decBlock hl (genD hl (gS l) (kk l + 1) S A ω) =
      blk (gS l) (alS l) (kk l + 1) (basesT hl _ S) A ω := by
  unfold decBlock
  rw [decU_genD hl (gS l) (kk l + 1) S A ω (lenOK_of_leafTau hl _ S A hτ ω)]
  exact progU4_block (enc0L l) (encBL hl) (kk l + 1) (grpL hl) (fun k _ p => grpL_encBL hl k p)
    rfl (fun k _ => alS_eq hl k) (kk l + 1) le_rfl _ A ω (uni_basesT hl _ S)
    (colOK_basesT hl _ S) (massOK_of_leafTau hl rfl (gS_le l) _ _ A hτ ω)

/-- For `l ≥ 4095` fix a seed tree satisfying `Fixed` (unitary bases and the internal
operator envelope) and `LeafTau` at `2 * lamS l 0`. On the scheduled grid,
the decoded root block of the generated description lies within `c/4` of the target with
probability at least `1/2` over the leaf draw. The tree is kept when the leaves are redrawn. -/
theorem decBlock_within (hl : 4095 ≤ l) (S : STree F (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (hF : Fixed (alS l) (aS l) (kk l + 1) (basesT hl _ S) A)
    (hτ : LeafTau (alS l) (2 * lamS l 0) (kk l + 1) (basesT hl _ S) A) :
    1 / 2 ≤ (law (gS l) (alS l) (kk l + 1) (basesT hl _ S) A).P
      {ω | ‖decBlock hl (genD hl (gS l) (kk l + 1) S A ω) - A‖ ≤ 2⁻¹ ^ 10 / 4} := by
  have hgpos : 0 < gS l := by unfold gS; positivity
  have h1 := root_within (scales hl) hgpos (gS_le l) le_rfl _ A hF
  have h2 := fl_schedule hl
  rw [lamS_root] at h1
  have e : {ω | ‖decBlock hl (genD hl (gS l) (kk l + 1) S A ω) - A‖ ≤ 2⁻¹ ^ 10 / 4} =
      {ω | ‖blk (gS l) (alS l) (kk l + 1) (basesT hl _ S) A ω - A‖ ≤ 2⁻¹ ^ 10 / 4} := by
    ext ω
    simp only [Set.mem_setOf_eq, decBlock_genD hl S A hτ ω]
  rw [e]
  linarith

end Decoded

/-! ### The relative tests imply the compiler's tests -/

/-- For `l ≥ 4095` and `h ≤ kk l + 1`, (93) and the parent envelope at `h` give `LeafTau` at `tauS l 0`. -/
theorem leafTau_of_balF {l : ℕ} (hl : 4095 ≤ l) :
    ∀ h ≤ kk l + 1, ∀ (B : Bases (shp l) (cbS l) h) (A : Mat (shp l) h),
      BalF (alS l) ((l + 1 : ℕ) : ℝ) h B A → tau ((shp l).dim h) A ≤ tauS l h →
      LeafTau (alS l) (tauS l 0) h B A := by
  intro h
  induction h with
  | zero => intro _ B A _ hA; exact hA
  | succ h ih =>
    intro hK B A hB hA c
    have hn : (0 : ℝ) ≤ 1 + 1 / ((l + 1 : ℕ) : ℝ) := by positivity
    exact ih (by omega) (B.2 c) _ (hB.2 c)
      (tau_tgt_le (Depth.al_pos _ _) (tauS_rel hl (by omega)) hn B.1 A c (hB.1 c) hA)

lemma tauS_zero_le {l : ℕ} (hl : 4095 ≤ l) : tauS l 0 ≤ 2 * lamS l 0 := by
  unfold tauS
  rw [Nat.sub_zero]
  have h1 := envelope_factor_le hl (le_refl (kk l + 1))
  have h2 : 0 ≤ lamS l 0 := (Depth.lam_pos _ _).le
  gcongr

/-- For `l ≥ 4095`, a tree of unitary bases passing
both tests at every node, with `‖A‖ ≤ c` at the root, satisfies the absolute operator envelopes at
the internal nodes and the leaf Frobenius envelope. -/
theorem fixed_leafTau_of_bal {l : ℕ} (hl : 4095 ≤ l) (B : Bases (shp l) (cbS l) (kk l + 1))
    (A : Mat (shp l) (kk l + 1)) (hU : Uni (kk l + 1) B) (hbal : Bal (alS l) (kk l + 1) B A)
    (hbalF : BalF (alS l) ((l + 1 : ℕ) : ℝ) (kk l + 1) B A) (hA : ‖A‖ ≤ 2⁻¹ ^ 10) :
    Fixed (alS l) (aS l) (kk l + 1) B A ∧ LeafTau (alS l) (2 * lamS l 0) (kk l + 1) B A := by
  refine ⟨fixed_of_bal (fun h _ => Depth.al_pos _ _) (fun h hh => aS_rel hh) (kk l + 1) le_rfl B A
    hU hbal (by rw [aS_root]; exact hA), ?_⟩
  refine LeafTau.mono (tauS_zero_le hl) (leafTau_of_balF hl (kk l + 1) le_rfl B A hbalF ?_)
  refine (tau_le_opNorm A).trans (hA.trans ?_)
  unfold tauS
  rw [Nat.sub_self, pow_zero, one_mul, lamS_root]

end Round

end Graded
