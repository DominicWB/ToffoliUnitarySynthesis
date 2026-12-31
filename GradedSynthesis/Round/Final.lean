import GradedSynthesis.Round.Mass

/-!
# The actual program of a fixed passing tree for the schedule (first deliverable)

For `d = 2^l` with `l ≥ 4095` and the qubit layout of the schedule (`hcL`, `jcL`, `encBL`,
`grpL`: at height `h + 1`, `log s` group bits and `u - log s` intra-group bits of the block
index):

* `alS_eq`: `α_j = s_j/(4D_j) = 2^{-(jc + 2)}`;
* `massOK_schedule`: for a tree passing the Frobenius test (93) and a root target with
  `‖A‖ ≤ c`, **every** draw on a grid `g = 2^{-m} ≤ λ/(64 √b)` fits its leaf intervals;
* `progBlock_eq` assumes `Uni`, `ColL`, `BalF`, `‖A‖ ≤ c` and `g = 2^{-m} ≤ lamS l 0 / (64√b)`.
  For every draw the transported clean block of `progU4` equals the actual block
  `Round.blk` of Eq. (105).
* `progBlock_within` adds `Bal` to those hypotheses. For each fixed tree and target
  satisfying them, a fresh leaf draw gives clean-block error at most `c/4` with probability
  at least `1/2`, where `c = 2^{-10}`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Round

open Prog Logical Sec5 Depth

/-! ### The qubit layout of the schedule -/

/-- Group bits `log s_j` at height `h + 1` (depth `j = k - h`). -/
abbrev hcL (l : ℕ) : ℕ → ℕ := cbS l

/-- Intra-group bits `u_j - log s_j` at height `h + 1`. -/
def jcL (l h : ℕ) : ℕ := uu l (kk l - h) - ff (uu l (kk l - h))

lemma ff_le_uu {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) : ff (uu l (kk l - h)) ≤ uu l (kk l - h) :=
  ff_le ((ratios hl).le _ (by omega))

lemma hc_add_jc {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) : hcL l h + jcL l h = uu l (kk l - h) := by
  have := ff_le_uu hl h
  simp only [hcL, cbS, jcL]
  omega

lemma card_FW_L {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) :
    Fintype.card (Bits (FW (hcL l h) (jcL l h))) = Fintype.card (Fin ((shp l).R h)) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, hc_add_jc hl]
  rfl

/-- **The encoding of the block index**: the explicit ranking of the bit strings on the block
wires (`Rk`, base two, least significant bit first). -/
def encBL {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) :
    Bits (FW (hcL l h) (jcL l h)) ≃ Fin ((shp l).R h) :=
  Rk.eqvOfCard (Rk.card_eq_fintypeCard.trans ((card_FW_L hl h).trans (Fintype.card_fin _)))

/-- The encoding of the leaf index. -/
def enc0L (l : ℕ) : Bits (Fin (bexp l)) ≃ Fin (shp l).b := addrEqv (bexp l)

/-- The group of a block index: its group bits. -/
noncomputable def grpL {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) : Fin ((shp l).R h) → Sec2.Col (hcL l h) :=
  fun i => grpB ((encBL hl h).symm i)

lemma grpL_encBL {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) (p : Bits (FW (hcL l h) (jcL l h))) :
    grpL hl h (encBL hl h p) = grpB p := by
  simp [grpL]

/-- For `l ≥ 4095`, `α_j = s_j/(4D_j) = 2^{-(jc + 2)}`. -/
lemma alS_eq {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) : alS l h = (1 / 2 : ℝ) ^ (jcL l h + 2) := by
  have hle := ff_le_uu hl h
  unfold alS Depth.al Depth.ss Depth.Dd jcL
  set u := uu l (kk l - h)
  set f := ff u
  obtain ⟨e, he⟩ : ∃ e, u = f + e := ⟨u - f, by omega⟩
  rw [he, show f + e - f = e by omega, pow_add]
  rw [pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, _root_.one_div_pow, _root_.one_div_pow]
  field_simp

/-! ### Frobenius norms at the root -/

lemma fnorm_le_sqrt_card {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    fnorm M ≤ Real.sqrt (Fintype.card ι) * ‖M‖ := by
  have h := fnorm_mul_le_left M 1
  rw [Matrix.mul_one] at h
  have h1 : fnorm (1 : Matrix ι ι ℂ) = Real.sqrt (Fintype.card ι) := by
    unfold fnorm
    congr 1
    rw [show (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) by simp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [h1] at h
  linarith

lemma tau_le_opNorm {sh : Shape} {h : ℕ} (A : Mat sh h) : tau (sh.dim h) A ≤ ‖A‖ := by
  unfold tau
  have hd : (0 : ℝ) < sh.dim h := by exact_mod_cast dim_pos sh h
  rw [div_le_iff₀ (Real.sqrt_pos.2 hd)]
  have := fnorm_le_sqrt_card A
  rw [card_Ix] at this
  linarith

/-! ### The leaf intervals for the schedule -/

/-- The Frobenius envelope `τ_h = (1 + 1/n)^{K - h} λ_h` in height form. -/
noncomputable def tauS (l h : ℕ) : ℝ := (1 + 1 / ((l + 1 : ℕ) : ℝ)) ^ (kk l + 1 - h) * lamS l h

lemma tauS_rel {l : ℕ} (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1) :
    alS l h * Real.sqrt ((shp l).R h) * tauS l h =
      (1 + 1 / ((l + 1 : ℕ) : ℝ)) * tauS l (h + 1) := by
  have hm := (scales hl).al_mul h hh
  unfold tauS
  have e : kk l + 1 - h = (kk l + 1 - (h + 1)) + 1 := by omega
  rw [e, pow_succ, ← hm]
  ring

/-- **Every draw fits its leaf intervals**: for `l ≥ 4095`, a tree passing the Frobenius test, a root target with
`‖A‖ ≤ c` and the grid `g = 2^{-m} ≤ λ/(64 √b)`. -/
theorem massOK_schedule {l : ℕ} (hl : 4095 ≤ l) {m : ℕ} {g : ℝ} (hg : g = (1 / 2 : ℝ) ^ m)
    (hgl : g ≤ lamS l 0 / (64 * Real.sqrt (shp l).b))
    (B : Bases (shp l) (cbS l) (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (hbalF : BalF (alS l) ((l + 1 : ℕ) : ℝ) (kk l + 1) B A) (hA : ‖A‖ ≤ 2⁻¹ ^ 10)
    (ω : Om (shp l) (kk l + 1)) :
    MassOK4 (m := m) (enc0L l) g (alS l) (kk l + 1) B A ω := by
  have hn : (0 : ℝ) ≤ 1 + 1 / ((l + 1 : ℕ) : ℝ) := by positivity
  refine massOK_of_balF (enc0L l) (tauH := tauS l) (K := kk l + 1)
    (fun h _ => Depth.al_pos _ _) (fun h hh => tauS_rel hl hh) hn ?_ (kk l + 1) le_rfl B A hbalF
    ?_ ω
  · intro A0 hA0 ω0
    refine leaf_fits (enc0L l) hg hgl ?_ A0 ?_ ω0
    · have := mass_small hl
      simp only [shp]
      push_cast
      simp only [lamS, Nat.sub_zero] at this ⊢
      linarith
    · refine hA0.trans ?_
      unfold tauS
      rw [Nat.sub_zero]
      have h1 := envelope_factor_le hl (le_refl (kk l + 1))
      have h2 : 0 ≤ lamS l 0 := (Depth.lam_pos _ _).le
      calc (1 + 1 / ((l + 1 : ℕ) : ℝ)) ^ (kk l + 1) * lamS l 0 ≤ 2 * lamS l 0 := by gcongr
        _ = 2 * lamS l 0 := rfl
  · refine (tau_le_opNorm A).trans (hA.trans ?_)
    unfold tauS
    rw [Nat.sub_self, pow_zero, one_mul, lamS_root]

/-! ### The actual program -/

/-- The colourings of the tree read the group bits of the layout. -/
abbrev ColL {l : ℕ} (hl : 4095 ≤ l) (B : Bases (shp l) (cbS l) (kk l + 1)) : Prop :=
  ColOK (grpL hl) (kk l + 1) B

/-- The clean block of the actual program of the tree `B` and the draw `ω`, transported to the
data index. -/
noncomputable def progBlock {l : ℕ} (hl : 4095 ≤ l) (m : ℕ) (g : ℝ)
    (B : Bases (shp l) (cbS l) (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (ω : Om (shp l) (kk l + 1)) : Mat (shp l) (kk l + 1) :=
  toIx (enc0L l) (encBL hl) (kk l + 1)
    ((Jw (WW4 m (hcL l) (jcL l) (kk l + 1)) (DW (bexp l) (hcL l) (jcL l) (kk l + 1)))ᴴ *
      progU4 (enc0L l) (encBL hl) g (alS l) (kk l + 1) B A ω *
      Jw (WW4 m (hcL l) (jcL l) (kk l + 1)) (DW (bexp l) (hcL l) (jcL l) (kk l + 1)))

/-- For `l ≥ 4095`, `g = 2^{-m} ≤ lamS l 0 / (64√b)`, `Uni`, `ColL`, `BalF` and `‖A‖ ≤ 2⁻¹⁰`,
the transported clean block equals the actual block of Eq. (105) on every draw. -/
theorem progBlock_eq {l : ℕ} (hl : 4095 ≤ l) {m : ℕ} {g : ℝ} (hg : g = (1 / 2 : ℝ) ^ m)
    (hgl : g ≤ lamS l 0 / (64 * Real.sqrt (shp l).b))
    (B : Bases (shp l) (cbS l) (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (hU : Uni (kk l + 1) B) (hcol : ColL hl B)
    (hbalF : BalF (alS l) ((l + 1 : ℕ) : ℝ) (kk l + 1) B A) (hA : ‖A‖ ≤ 2⁻¹ ^ 10)
    (ω : Om (shp l) (kk l + 1)) :
    progBlock hl m g B A ω = blk g (alS l) (kk l + 1) B A ω :=
  progU4_block (enc0L l) (encBL hl) (kk l + 1) (grpL hl) (fun k _ p => grpL_encBL hl k p) hg
    (fun k _ => alS_eq hl k) (kk l + 1) le_rfl B A ω hU hcol
    (massOK_schedule hl hg hgl B A hbalF hA ω)

/-- For `l ≥ 4095`, for every fixed tree of unitary bases passing both balancing tests
(92)–(93), whose colourings read the group bits, and every root target with `‖A‖ ≤ c = 2^{-10}`, a
fresh independent leaf draw on a grid `g = 2^{-m} ≤ lamS l 0/(64 √b)` gives an actual program
whose clean block is within `c/4` of the target with probability at least `1/2`. -/
theorem progBlock_within {l : ℕ} (hl : 4095 ≤ l) {m : ℕ} {g : ℝ} (hg : g = (1 / 2 : ℝ) ^ m)
    (hgl : g ≤ lamS l 0 / (64 * Real.sqrt (shp l).b))
    (B : Bases (shp l) (cbS l) (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (hU : Uni (kk l + 1) B) (hcol : ColL hl B) (hbal : Bal (alS l) (kk l + 1) B A)
    (hbalF : BalF (alS l) ((l + 1 : ℕ) : ℝ) (kk l + 1) B A) (hA : ‖A‖ ≤ 2⁻¹ ^ 10) :
    1 / 2 ≤ (law g (alS l) (kk l + 1) B A).P
      {ω | ‖progBlock hl m g B A ω - A‖ ≤ 2⁻¹ ^ 10 / 4} := by
  have hgpos : 0 < g := by rw [hg]; positivity
  have h := round_root hl hgpos hgl B A hU hbal hA
  have e : {ω | ‖progBlock hl m g B A ω - A‖ ≤ 2⁻¹ ^ 10 / 4} =
      {ω | ‖blk g (alS l) (kk l + 1) B A ω - A‖ ≤ 2⁻¹ ^ 10 / 4} := by
    ext ω
    simp only [Set.mem_setOf_eq, progBlock_eq hl hg hgl B A hU hcol hbalF hA ω]
  rw [e]
  exact h

end Round

end Graded
