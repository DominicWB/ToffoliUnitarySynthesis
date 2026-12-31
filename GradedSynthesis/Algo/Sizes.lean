import GradedSynthesis.Algo.Dyadic
import GradedSynthesis.Algo.Stage

/-!
# Bit lengths along the recursion (Section 8, Eq. (247))

All numbers the compiler handles are Gaussian dyadics (`GD`, `MGD`), and their exponents and
widths are bounded by explicit public recursions.

* **Basis words** (`word_gd`): every entry of a word of the family (A4) is `c/2^{4tq}` with
  `|c| ≤ 2^{4tq}` (an entry of a unitary), so the words have exponent and width at most
  `EW = 8 (l + 1)²`.
* **Targets** (`tgt_gd`): a cell target `α⁻¹ (V A W†)_c` gains `2 EW` in the exponent (`1/α` is a
  power of two) and `tgtW` bits of width.
* **Leaf coins** (`dyL_of_gd`): all leaf coordinates of every tree below a target at exponent `e`
  are dyadic with exponent `e + 2 EW h`, so the leaf rounding uses finitely many fair bits.
* **Actual blocks** (`blk_gd`): for every tree passing the compiler's tests and **every** leaf
  draw (accepted or rejected), the actual block at height `h` has exponent `eB h` and width
  `wB h`, where `eB (h + 1) = 2 EW + s (3 (eB h + j + 1) + 1) + 4` with `s = 2^{cb}` the number of
  colours (the degree `3 s` of Eq. (247)); the exponent `eB` does not depend on the target.
* **The residual chain** (`inv_next`, `Algo/Bounds.lean`): aligned at a common exponent
  `Er ≥ eB (k + 1)`, every residual target `2 (A − B)` of an accepted description again has
  exponent `Er` and width `Er + 1`: the bit lengths do not grow along the `P` stages.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

open Round Sec5 Depth Prog

lemma MGD.cast {α β : Type*} {e e' w w' : ℕ} {M : Matrix α β ℂ} (he : e = e') (hw : w ≤ w')
    (h : MGD e w M) : MGD e' w' M := he ▸ h.mono hw

lemma GD.natAbs {e : ℕ} (c : ℤ) : GD e c.natAbs ((c : ℂ) / 2 ^ e) := by
  refine GD.ofInt_div c ?_
  have h1 : (c.natAbs : ℤ) < 2 ^ c.natAbs := by exact_mod_cast Nat.lt_two_pow_self
  rw [Int.abs_eq_natAbs]; exact h1

lemma MGD.of_norm {α : Type*} [Fintype α] [DecidableEq α] {e w : ℕ} {M : Matrix α α ℂ}
    (hM : MGD e w M) (hn : ‖M‖ ≤ 1) : MGD e (e + 1) M := fun i j => by
  have := (hM i j).of_norm (k := 0) (by rw [pow_zero]; exact (norm_entry_le M i j).trans hn)
  simpa using this

/-! ### Basis words -/

/-- The exponent bound of the basis words: `8 (l + 1)² ≥ 4 t q`. -/
def EW (l : ℕ) : ℕ := 8 * (l + 1) ^ 2

section Words

variable {l : ℕ} (hl : 4095 ≤ l)

lemma walshFamily_entry {h : ℕ} (hh : h < kk l + 1) (s : Bits (Fin ((walshFamily hl).r h)))
    (x y : Bits (DW (bexp l) (hcL l) (jcL l) (h + 1))) :
    ∃ c : ℤ, (walshFamily hl).V h s x y = (c : ℂ) / 2 ^ (4 * tW l * (uB l h + bB l h)) := by
  rw [walshFamily_V hl hh s, liftOp_apply (eW hl hh.le).injective]
  split_ifs
  · simp only [Walsh.walshUB, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    exact Walsh.walshWord_dyadic _ _ _ _ _
  · exact ⟨0, by simp⟩

include hl in
lemma walshFam_entry {h : ℕ} (hh : h < kk l + 1) :
    ∀ (s : Bits (Fin ((walshFam l).r h))) (x y : Bits (DW (bexp l) (hcL l) (jcL l) (h + 1))),
    ∃ c : ℤ, (walshFam l).V h s x y = (c : ℂ) / 2 ^ (4 * tW l * (uB l h + bB l h)) := by
  rw [walshFam_eq hl]
  exact walshFamily_entry hl hh

/-- **The basis words are Gaussian dyadic** with exponent and width at most `EW`. -/
lemma word_gd {h : ℕ} (hh : h < kk l + 1) (s : Bits (Fin ((walshFam l).r h))) :
    MGD (EW l) (EW l + 1) (toIx (enc0L l) (encBL hl) (h + 1) ((walshFam l).V h s)) := by
  intro a b
  have hU := toIx_unitary' hl ((walshFam l).V_mem h s)
  have hn : ‖toIx (enc0L l) (encBL hl) (h + 1) ((walshFam l).V h s) a b‖ ≤ 2 ^ 0 := by
    rw [pow_zero]; exact (norm_entry_le _ a b).trans (opNorm_le_one_of_unitary hU)
  obtain ⟨c, hc⟩ := walshFam_entry hl hh s ((encI (enc0L l) (encBL hl) (h + 1)).symm a)
    ((encI (enc0L l) (encBL hl) (h + 1)).symm b)
  have he : 4 * tW l * (uB l h + bB l h) ≤ EW l := by
    have hq := (bal_conds hl hh).2.2
    unfold EW tW
    calc 4 * (2 * (l + 1)) * (uB l h + bB l h) ≤ 4 * (2 * (l + 1)) * (l + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 8 * (l + 1) ^ 2 := by ring
  have h1 : GD (4 * tW l * (uB l h + bB l h)) c.natAbs
      (toIx (enc0L l) (encBL hl) (h + 1) ((walshFam l).V h s) a b) := by
    show GD _ _ ((walshFam l).V h s _ _)
    rw [hc]; exact GD.natAbs c
  have h2 := (h1.of_norm hn).lift_le he
  refine h2.mono ?_
  omega

end Words

/-! ### Targets -/

/-- The exponent `j + 2` of `1/α` (`Round.alS_eq`). -/
def aI (l h : ℕ) : ℕ := jcL l h + 2

/-- The width gained by a cell target at height `h`. -/
def tgtW (l h : ℕ) : ℕ := aI l h + 2 * EW l + 2 * Nat.clog 2 ((shp l).dim (h + 1)) + 6

lemma alS_inv {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) : ((alS l h : ℂ))⁻¹ = (2 : ℂ) ^ aI l h := by
  rw [alS_eq hl h, aI]
  push_cast
  rw [one_div, inv_pow, inv_inv]

lemma two_alS {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) (x : ℂ) :
    (2 : ℂ) * ((alS l h : ℂ) * x) = x / 2 ^ (jcL l h + 1) := by
  rw [alS_eq hl h]
  push_cast
  rw [div_pow, one_pow]
  field_simp
  ring

section Targets

variable {l : ℕ} (hl : 4095 ≤ l)

/-- **A cell target gains `2 EW` in the exponent and `tgtW` bits of width.** -/
lemma tgt_gd {h : ℕ} (hh : h < kk l + 1) (sd : SeedPair (walshFam l) h) {e w : ℕ}
    {A : Mat (shp l) (h + 1)} (hA : MGD e w A) (c : Cell (shp l) h) :
    MGD (e + 2 * EW l) (w + tgtW l h) (Round.tgt (alS l) (nodeT hl sd) A c) := by
  have hV := word_gd hl hh sd.1
  have hW := (word_gd hl hh sd.2).conjTranspose
  have h1 := (hV.mul hA).mul hW
  have h2 := blkOf_gd h1 c
  have hs : GD 0 (aI l h + 1) ((alS l h : ℂ))⁻¹ := by
    rw [alS_inv hl h]
    have : (2 : ℂ) ^ aI l h = (((2 : ℤ) ^ aI l h : ℤ) : ℂ) := by push_cast; ring
    rw [this]
    exact GD.intCast _ (by
      rw [abs_of_pos (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) (by omega))
  have h3 := MGD.smul hs h2
  rw [card_Ix] at h3
  unfold Round.tgt
  refine MGD.cast (by ring) ?_ h3
  unfold tgtW
  omega

/-- The exponent of the targets at height `h` below a root target at exponent `Er`. -/
def Et (l Er h : ℕ) : ℕ := Er + 2 * EW l * (kk l + 1 - h)

lemma Et_succ {l Er h : ℕ} (hh : h < kk l + 1) : Et l Er (h + 1) + 2 * EW l = Et l Er h := by
  unfold Et
  obtain ⟨t, ht⟩ : ∃ t, kk l + 1 - h = t + 1 := ⟨kk l - h, by omega⟩
  have : kk l + 1 - (h + 1) = t := by omega
  rw [ht, this]; ring

/-- **The leaf coordinates of every tree are dyadic**: below a target at exponent `e`, with
exponent `e + 2 EW h`. -/
theorem dyL_of_gd : ∀ (h : ℕ), h ≤ kk l + 1 → ∀ (S : STree (walshFam l) h) (A : Mat (shp l) h)
    (e w : ℕ), MGD e w A → DyL (gS l) (e + 2 * EW l * h) h (basesT hl h S) A
  | 0, _, _, A, e, w, hA => by
    intro q
    obtain ⟨a, ha, -⟩ := (hA q.1 q.2.1).re_mul
    obtain ⟨b, hb, -⟩ := (hA q.1 q.2.1).im_mul
    simp only [mul_zero, add_zero]
    unfold coord gS
    split_ifs
    · refine ⟨b * 2 ^ gridExp l, ?_⟩
      push_cast
      rw [← hb, one_div, inv_pow, div_inv_eq_mul]
      ring
    · refine ⟨a * 2 ^ gridExp l, ?_⟩
      push_cast
      rw [← ha, one_div, inv_pow, div_inv_eq_mul]
      ring
  | h + 1, hh, S, A, e, w, hA => by
    intro c
    have := dyL_of_gd h (by omega) (S.2 c) _ _ _ (tgt_gd hl (by omega) S.1 hA c)
    refine (congrArg (fun t => DyL (gS l) t h (basesT hl h (S.2 c)) _) ?_).mp this
    ring

end Targets

/-! ### Leaves and actual blocks -/

/-- **Rounding on the grid `2^{−G}`** gives exponent `G` and at most `G + 1` more bits than the
input width. -/
lemma rnd_gd {sh : Shape} (G : ℕ) {A : Mat sh 0} {e w : ℕ} (hA : MGD e w A)
    (ω : LQ sh → Bool) : MGD G (w + G + 1) (rnd ((1 / 2 : ℝ) ^ G) A ω) := by
  intro i j
  have hG : (0 : ℝ) < 2 ^ G := by positivity
  have hg : ((1 / 2 : ℝ) ^ G) = 1 / 2 ^ G := by rw [div_pow, one_pow]
  -- one real coordinate
  have key : ∀ (x : ℝ) (up : Bool), |x| < 2 ^ w →
      ∃ n : ℤ, Sec5.rv ((1 / 2 : ℝ) ^ G) x up = n / 2 ^ G ∧ |n| < 2 ^ (w + G + 1) := by
    intro x up hx
    set y := x / ((1 / 2 : ℝ) ^ G) with hy
    set δ : ℤ := if up then 1 else 0 with hδ
    have hδ0 : (0 : ℝ) ≤ δ := by rw [hδ]; split_ifs <;> norm_num
    have hδ1 : (δ : ℝ) ≤ 1 := by rw [hδ]; split_ifs <;> norm_num
    refine ⟨⌊y⌋ + δ, ?_, ?_⟩
    · unfold Sec5.rv
      rw [← hy, hg, hδ]
      split_ifs <;> push_cast <;> ring
    · have hy' : y = x * 2 ^ G := by rw [hy, hg]; field_simp
      have hfl1 := Int.floor_le y
      have hfl2 := Int.lt_floor_add_one y
      have hyb : |y| < 2 ^ (w + G) := by
        rw [hy', abs_mul, abs_of_pos hG, pow_add]
        exact mul_lt_mul_of_pos_right hx hG
      have h1 : |((⌊y⌋ + δ : ℤ) : ℝ)| < 2 ^ (w + G) + 1 := by
        push_cast
        rw [abs_lt] at hyb ⊢
        constructor <;> linarith
      have h2 : |(⌊y⌋ + δ : ℤ)| < (2 : ℤ) ^ (w + G) + 1 := by
        have : ((|(⌊y⌋ + δ : ℤ)| : ℤ) : ℝ) < (((2 : ℤ) ^ (w + G) + 1 : ℤ) : ℝ) := by
          push_cast; rw [← Int.cast_abs] at h1; push_cast at h1; exact h1
        exact_mod_cast this
      have h3 : (2 : ℤ) ^ (w + G) + 1 ≤ 2 ^ (w + G + 1) := by
        rw [pow_succ]; have : (1 : ℤ) ≤ 2 ^ (w + G) := one_le_pow₀ (by norm_num); linarith
      omega
  obtain ⟨a, b, hz, ha, hb⟩ := hA i j
  have h2e : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have hre : (A i j).re = a / 2 ^ e := by
    rw [hz]
    have : ((2 : ℂ) ^ e) = ((2 ^ e : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.div_ofReal_re]; simp
  have him : (A i j).im = b / 2 ^ e := by
    rw [hz]
    have : ((2 : ℂ) ^ e) = ((2 ^ e : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.div_ofReal_im]; simp
  have hxa : |(A i j).re| < 2 ^ w := by
    rw [hre, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
    have : |(a : ℝ)| < 2 ^ w := by rw [← Int.cast_abs]; exact_mod_cast ha
    calc |(a : ℝ)| / 2 ^ e ≤ |(a : ℝ)| := div_le_self (abs_nonneg _) h2e
      _ < 2 ^ w := this
  have hxb : |(A i j).im| < 2 ^ w := by
    rw [him, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
    have : |(b : ℝ)| < 2 ^ w := by rw [← Int.cast_abs]; exact_mod_cast hb
    calc |(b : ℝ)| / 2 ^ e ≤ |(b : ℝ)| := div_le_self (abs_nonneg _) h2e
      _ < 2 ^ w := this
  obtain ⟨n1, hn1, hn1'⟩ := key _ (ω (i, j, false)) hxa
  obtain ⟨n2, hn2, hn2'⟩ := key _ (ω (i, j, true)) hxb
  refine ⟨n1, n2, ?_, hn1', hn2'⟩
  apply Complex.ext
  · simp only [rnd, Matrix.of_apply]
    rw [hn1]
    have : ((2 : ℂ) ^ G) = ((2 ^ G : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.div_ofReal_re]; simp
  · simp only [rnd, Matrix.of_apply]
    rw [hn2]
    have : ((2 : ℂ) ^ G) = ((2 ^ G : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.div_ofReal_im]; simp

/-- The exponent of an actual block after one node (Eq. (247)). -/
def eStep (l h e : ℕ) : ℕ := 2 * EW l + (2 ^ cbS l h * (3 * (e + (jcL l h + 1)) + 1) + 4)

/-- The width of an actual block after one node (Eq. (247)). -/
def wStep (l h e w : ℕ) : ℕ :=
  2 * EW l + (2 ^ cbS l h * (3 * max w (e + (jcL l h + 1)) +
    3 * Nat.clog 2 (2 * (shp l).dim (h + 1)) + 17) + 11) + 4 + 2 * Nat.clog 2 ((shp l).dim (h + 1))

/-- **One node of the actual block** (Eq. (105)): `V† 𝒢(2 α [C]) W`. -/
lemma blk_step_gd {l : ℕ} (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1) (sd : SeedPair (walshFam l) h)
    {C : Cell (shp l) h → Mat (shp l) h} {e w : ℕ} (hC : ∀ c, MGD e w (C c)) :
    MGD (eStep l h e) (wStep l h e w) ((nodeT hl sd).Vᴴ *
      Sec2.Gmap (nodeT hl sd).γ ((2 : ℂ) • ((alS l h : ℂ) • asm C)) * (nodeT hl sd).W) := by
  have hV := (word_gd hl hh sd.1).conjTranspose
  have hW := word_gd hl hh sd.2
  have hA : MGD (e + (jcL l h + 1)) (max w (e + (jcL l h + 1)))
      ((2 : ℂ) • ((alS l h : ℂ) • asm C)) := by
    intro i j
    have := ((asm_gd hC i j).div_two_pow (jcL l h + 1)).mono (le_max_left w (e + (jcL l h + 1)))
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, two_alS hl h]
    exact this
  have hG := Gmap_gd (nodeT hl sd).γ hA (le_max_right _ _)
  have h1 := (hV.mul hG).mul hW
  rw [card_Ix] at h1
  refine MGD.cast ?_ ?_ h1
  · unfold eStep; ring
  · unfold wStep; omega

/-- The exponents of the actual blocks: `eB 0 = G`, `eB (h + 1) = eStep (eB h)`. -/
noncomputable def eB (l : ℕ) : ℕ → ℕ
  | 0 => gridExp l
  | h + 1 => eStep l h (eB l h)

/-- The width of the targets at height `h` (computed from the parent, of norm at most `1`). -/
def wT (l Er h : ℕ) : ℕ := Et l Er (h + 1) + 1 + tgtW l h

/-- The widths of the actual blocks below a root target at exponent `Er`. -/
noncomputable def wB (l Er : ℕ) : ℕ → ℕ
  | 0 => wT l Er 0 + gridExp l + 1
  | h + 1 => wStep l h (eB l h) (wB l Er h)

lemma aS_le_one (l h : ℕ) : aS l h ≤ 1 := by
  have := Depth.aa_le (uu l) (kk l + 1 - h)
  unfold aS
  refine this.trans ?_
  norm_num

/-- **The actual blocks have the sizes `eB`, `wB` for every leaf draw** (Eq. (247)), for trees
passing the operator envelopes; the exponent does not depend on the target. -/
theorem blk_gd {l : ℕ} (hl : 4095 ≤ l) (Er : ℕ) : ∀ (h : ℕ), h ≤ kk l + 1 →
    ∀ (S : STree (walshFam l) h) (A : Mat (shp l) h),
    Fixed (alS l) (aS l) h (basesT hl h S) A → MGD (Et l Er h) (wT l Er h) A →
    ∀ ω, MGD (eB l h) (wB l Er h) (blk (gS l) (alS l) h (basesT hl h S) A ω)
  | 0, _, _, A, _, hA, ω => by
    show MGD (gridExp l) (wT l Er 0 + gridExp l + 1) (rnd (gS l) A ω)
    exact rnd_gd (gridExp l) hA ω
  | h + 1, hh, S, A, hF, hA, ω => by
    obtain ⟨-, -, hn, hch⟩ := hF
    have hA1 : MGD (Et l Er (h + 1)) (Et l Er (h + 1) + 1) A :=
      hA.of_norm (hn.trans (aS_le_one l (h + 1)))
    have hc : ∀ c, MGD (eB l h) (wB l Er h) (blk (gS l) (alS l) h (basesT hl h (S.2 c))
        (Round.tgt (alS l) (nodeT hl S.1) A c) (ω c)) := by
      intro c
      refine blk_gd hl Er h (by omega) (S.2 c) _ (hch c) ?_ (ω c)
      have := tgt_gd hl (by omega) S.1 hA1 c
      rw [Et_succ (by omega)] at this
      exact this
    exact blk_step_gd hl (by omega) S.1 hc

end Algo

end Graded
