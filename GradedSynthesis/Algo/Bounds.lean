import GradedSynthesis.Algo.Compile

/-!
# Failure probability and expected cost of the compiler (Section 8)

* `inv_init`, `inv_next`: the initial target and every residual target of an accepted
  description are within the envelope `c` and aligned at the common exponent `Er` (with
  width `Er + 1`); the actual blocks are bounded for **every** leaf draw, so this holds whatever
  the rejected roundings were.
* `adm_root`, `adm_child`: the targets of the basis search keep their envelopes and sizes;
  `tc_le`: the charge of a draw (arithmetic and the **actual cost of the exact tests**) is at
  most `Tn h`; `ac_le`: the charge of an attempt is at most `Bac`.
* `compile_fail`: **the probability of returning nothing is at most `P (nodes + 1) 2^{−m}`**;
* `compile_ecost`: **the expected cost is at most** the public charges plus
  `P (Bst + resArith)`, where `Bst` is the bound of one stage (`Algo/Stage.lean`); the bound holds
  for every cap and conditionally on every target (no independence between stages is used).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

open Round Sec5 Depth Prog Precision Upper

/-! ### Bounds of the charges -/

/-- The bound of the actual cost of one exact operator-norm test at height `h`. -/
noncomputable def psdB (l E h : ℕ) : ℕ :=
  5 * (Fintype.card (Ix (shp l) h ⊕ Ix (shp l) h)) ^ 3 *
    Psd.cQ (4 * Psd.sig (Fintype.card (Ix (shp l) h ⊕ Ix (shp l) h))
      (hintBound (Fintype.card (Ix (shp l) h)) (Et l E h) (wT l E h) (aNum l h) (aDen l h)))

/-- The bound of the charge of one draw at height `h + 1`. -/
noncomputable def Tn (l E h : ℕ) : ℕ :=
  nodeArith l E h + Fintype.card (Cell (shp l) h) * psdB l E h

/-- The width of the root test matrix `B − A`. -/
noncomputable def wR (l E : ℕ) : ℕ := max (wB l E (kk l + 1) + (E - eB l (kk l + 1))) (E + 1) + 1

/-- The bound of the actual cost of the exact root test. -/
noncomputable def psdBR (l E : ℕ) : ℕ :=
  5 * (Fintype.card (Ix (shp l) (kk l + 1) ⊕ Ix (shp l) (kk l + 1))) ^ 3 *
    Psd.cQ (4 * Psd.sig (Fintype.card (Ix (shp l) (kk l + 1) ⊕ Ix (shp l) (kk l + 1)))
      (hintBound (Fintype.card (Ix (shp l) (kk l + 1))) E (wR l E) 1 (2 ^ 24)))

/-- The bound of the charge of one attempt. -/
noncomputable def Bac (l E : ℕ) : ℕ := attArith l E + psdBR l E

/-- The exponent of the leaf coordinates (the number of fair bits per coordinate). -/
def tauL (l E : ℕ) : ℕ := E + 2 * EW l * (kk l + 1)

/-- **The bound of the expected cost of one stage.** -/
noncomputable def Bst (l E : ℕ) : ℝ :=
  searchB l (walshFam l).r (fun h => (Tn l E h : ℝ)) (kk l + 1) +
    2 * ((leaves l (kk l + 1) * Fintype.card (LQ (shp l)) : ℕ) * (tauL l E : ℝ) + Bac l E)

section Layout

variable {l : ℕ} (hl : 4095 ≤ l)

lemma outs_stage_gen (F : SeedFamily l) (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ)
    (ac : STree F (kk l + 1) → Mat (shp l) (kk l + 1) → Om (shp l) (kk l + 1) → ℕ) (m : ℕ)
    {A : Mat (shp l) (kk l + 1)} {x : FDesc F (kk l + 1)}
    (hx : Rnd.Outs (stage hl F tc ac m A) (some x)) :
    ∃ S ω, Rnd.Outs (search hl F tc m (kk l + 1) A) (some S) ∧
      x = genD hl (gS l) (kk l + 1) S A ω := by
  simp only [stage] at hx
  rw [Rnd.outs_bind] at hx
  obtain ⟨o, ho, h2⟩ := hx
  cases o with
  | none => simp at h2
  | some S =>
    simp only at h2
    rw [Rnd.outs_bind] at h2
    obtain ⟨o', -, h3⟩ := h2
    cases o' with
    | none => simp at h3
    | some ω =>
      simp only [Rnd.outs_ret, Option.some.injEq] at h3
      exact ⟨S, ω, ho, h3⟩

lemma env_root {A : Mat (shp l) (kk l + 1)} (hA : ‖A‖ ≤ 2⁻¹ ^ 10) :
    ‖A‖ ≤ aS l (kk l + 1) ∧ tau ((shp l).dim (kk l + 1)) A ≤ tauS l (kk l + 1) := by
  refine ⟨by rw [aS_root]; exact hA, (tau_le_opNorm A).trans (hA.trans ?_)⟩
  unfold tauS
  rw [Nat.sub_self, pow_zero, one_mul, lamS_root]

lemma Et_root (E : ℕ) : Et l E (kk l + 1) = E := by simp [Et]

lemma root_wT {E : ℕ} {A : Mat (shp l) (kk l + 1)} (hA : MGD E (E + 1) A) :
    MGD (Et l E (kk l + 1)) (wT l E (kk l + 1)) A := by
  refine MGD.cast (Et_root E).symm ?_ hA
  unfold wT Et
  omega

lemma adm_root {E : ℕ} {A : Mat (shp l) (kk l + 1)} (hA : Inv E A) : Adm E (kk l + 1) A := by
  obtain ⟨h1, h2⟩ := env_root hA.1
  exact ⟨le_rfl, h1, h2, (Et_root E).symm ▸ hA.2⟩

lemma adm_child (E : ℕ) : ∀ (h : ℕ) (A : Mat (shp l) (h + 1)) (sd : SeedPair (walshFam l) h),
    Adm E (h + 1) A → NodeOK hl (walshFam l) A sd →
      ∀ c, Adm E h (Round.tgt (alS l) (nodeT hl sd) A c) := by
  intro h A sd hA hok c
  obtain ⟨hh, -, -, hA⟩ := hA
  refine ⟨by omega, (hok c).1, (hok c).2, ?_⟩
  have := tgt_gd hl (by omega) sd hA c
  rw [Et_succ (by omega)] at this
  exact this.of_norm ((hok c).1.trans (aS_le_one l h))

/-- **The charge of a draw is at most `Tn h`.** -/
lemma tc_le (E : ℕ) (h : ℕ) (A : Mat (shp l) (h + 1)) (sd : SeedPair (walshFam l) h)
    (hA : Adm E (h + 1) A) : tcC hl E h A sd ≤ Tn l E h := by
  obtain ⟨hh, -, -, hA⟩ := hA
  have hc : ∀ c : Cell (shp l) h, Psd.psdCost _ (Psd.ofInt (hintF
      (Round.tgt (alS l) (nodeT hl sd) A c) (Et l E h) (aNum l h) (aDen l h))) ≤ psdB l E h := by
    intro c
    have hY := tgt_gd hl (by omega) sd hA c
    rw [Et_succ (by omega)] at hY
    exact normTest_cost _ hY _ _
  have hs := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hc c)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
  unfold tcC Tn
  omega

/-- **The charge of an attempt is at most `Bac`**, for every tree passing the operator envelopes
and every leaf draw. -/
lemma ac_le {E : ℕ} (hE : eB l (kk l + 1) ≤ E) {A : Mat (shp l) (kk l + 1)} (hA : Inv E A)
    (S : STree (walshFam l) (kk l + 1))
    (hF : Fixed (alS l) (aS l) (kk l + 1) (basesT hl _ S) A) (ω : Om (shp l) (kk l + 1)) :
    acC hl E S A ω ≤ Bac l E := by
  have hB := blk_gd hl E (kk l + 1) le_rfl S A hF (root_wT hA.2) ω
  have hY := (hB.lift_le hE).sub hA.2
  have := normTest_cost _ hY 1 (2 ^ 24)
  unfold acC Bac psdBR wR
  omega

/-- **The leaf coordinates below a root target are dyadic.** -/
lemma dyl_root {E : ℕ} {A : Mat (shp l) (kk l + 1)} (hA : Inv E A)
    (S : STree (walshFam l) (kk l + 1)) :
    DyL (gS l) (tauL l E) (kk l + 1) (basesT hl _ S) A :=
  dyL_of_gd hl _ le_rfl S A E (E + 1) hA.2

/-- **The residual targets stay within the envelope and aligned at `Er`** (Eq. (249) with the
actual blocks), whatever the rejected roundings were. -/
lemma inv_next {E : ℕ} (hE : eB l (kk l + 1) ≤ E)
    (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair (walshFam l) h → ℕ)
    (ac : STree (walshFam l) (kk l + 1) → Mat (shp l) (kk l + 1) → Om (shp l) (kk l + 1) → ℕ)
    (m : ℕ) {A : Mat (shp l) (kk l + 1)} {x : FDesc (walshFam l) (kk l + 1)} (hA : Inv E A)
    (hx : Rnd.Outs (stage hl (walshFam l) tc ac m A) (some x)) :
    Inv E (nextT hl (walshFam l) A x) := by
  have hroot := outs_stage hl _ tc ac m hx
  obtain ⟨S, ω, hS, rfl⟩ := outs_stage_gen hl _ tc ac m hx
  obtain ⟨hn, hτ⟩ := env_root hA.1
  obtain ⟨hF, hLT⟩ := search_sound hl _ tc m _ A S hn hτ hS
  have hLT' := LeafTau.mono (tauS_zero_le hl) hLT
  have hdec := decBlock_genD hl S A hLT' ω
  have hB := blk_gd hl E (kk l + 1) le_rfl S A hF (root_wT hA.2) ω
  rw [← hdec] at hB
  have hY := hA.2.sub (hB.lift_le hE)
  have h2 := MGD.smul (GD.intCast 2 (w := 2) (by norm_num)) hY
  rw [zero_add] at h2
  have hn' : ‖nextT hl (walshFam l) A (genD hl (gS l) (kk l + 1) S A ω)‖ ≤ 2⁻¹ ^ 10 / 2 := by
    unfold nextT
    rw [norm_smul, norm_sub_rev]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this]
    linarith
  refine ⟨hn'.trans (by norm_num), ?_⟩
  exact h2.of_norm (hn'.trans (by norm_num))

/-- **One stage fails with probability at most `(nodes + 1) 2^{−m}`.** -/
lemma stage_fail' {E : ℕ} (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair (walshFam l) h → ℕ)
    (ac : STree (walshFam l) (kk l + 1) → Mat (shp l) (kk l + 1) → Om (shp l) (kk l + 1) → ℕ)
    (m : ℕ) {A : Mat (shp l) (kk l + 1)} (hA : Inv E A) :
    Rnd.prob (stage hl (walshFam l) tc ac m A) (fun o => o = none) ≤
      (nodes l (kk l + 1) + 1 : ℕ) * (1 / 2) ^ m := by
  have hP : SeedProb (walshFam l) hl := walshFam_eq hl ▸ seedProb_walsh hl
  exact stage_fail hl _ tc ac m hP (tauL l E) A hA.1 fun S _ => dyl_root hl hA S

/-- **The expected cost of one stage is at most `Bst`.** -/
lemma stage_ecost' {E : ℕ} (hE : eB l (kk l + 1) ≤ E) (rc : Mat (shp l) (kk l + 1) →
    FDesc (walshFam l) (kk l + 1) → ℕ) (m : ℕ) {A : Mat (shp l) (kk l + 1)} (hA : Inv E A) :
    Rnd.ecost (stage hl (walshFam l) (tcC hl E) (acC hl E) m A) ≤ Bst l E := by
  have hP : SeedProb (walshFam l) hl := walshFam_eq hl ▸ seedProb_walsh hl
  have := stage_ecost hl _ (tcC hl E) (acC hl E) m hP (Adm E)
    (fun h A hA => ⟨hA.2.1, hA.2.2.1⟩) (adm_child hl E) (fun h => (Tn l E h : ℝ))
    (fun h => Nat.cast_nonneg _) (fun h A sd hA => by exact_mod_cast tc_le hl E h A sd hA)
    (tauL l E) (Bac l E) A (adm_root hA) (fun S _ => dyl_root hl hA S) (Nat.cast_nonneg _)
    (fun S hF ω => by exact_mod_cast ac_le hl hE hA S hF ω)
  exact this

end Layout

/-! ### The initial target -/

lemma dy_num (x : Dy) {S : ℕ} (hx : x.size ≤ S) :
    ∃ a : ℤ, x.val = a / 2 ^ S ∧ |a| < 2 ^ (2 * S) := by
  have he : x.exp + 1 ≤ S := (le_max_right _ _).trans hx
  have hn : Nat.size x.num.natAbs ≤ S := (le_max_left _ _).trans hx
  refine ⟨x.num * 2 ^ (S - x.exp), ?_, ?_⟩
  · unfold Dy.val
    have : (2 : ℝ) ^ S = 2 ^ x.exp * 2 ^ (S - x.exp) := by rw [← pow_add]; congr 1; omega
    rw [this]; push_cast; field_simp
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (S - x.exp))]
    have h1 : |x.num| < 2 ^ S := by
      have := Nat.lt_size_self x.num.natAbs
      have h2 : x.num.natAbs < 2 ^ S := this.trans_le (Nat.pow_le_pow_right (by norm_num) hn)
      rw [Int.abs_eq_natAbs]; exact_mod_cast h2
    calc |x.num| * 2 ^ (S - x.exp) < 2 ^ S * 2 ^ (S - x.exp) :=
          mul_lt_mul_of_pos_right h1 (by positivity)
      _ ≤ 2 ^ S * 2 ^ S := by gcongr <;> omega
      _ = 2 ^ (2 * S) := by rw [← pow_add]; ring_nf

lemma inMat_gd {N : ℕ} (M : InMat N) : MGD M.size (2 * M.size) M.val := by
  intro i j
  obtain ⟨a, ha, ha'⟩ := dy_num (M i j).re ((le_max_left _ _).trans (M.size_le i j))
  obtain ⟨b, hb, hb'⟩ := dy_num (M i j).im ((le_max_right _ _).trans (M.size_le i j))
  refine ⟨a, b, ?_, ha', hb'⟩
  have e2 : ((2 : ℂ) ^ M.size) = ((2 ^ M.size : ℝ) : ℂ) := by push_cast; ring
  apply Complex.ext
  · simp only [InMat.val, Matrix.of_apply, DyC.val]
    rw [ha, e2, Complex.div_ofReal_re]; simp
  · simp only [InMat.val, Matrix.of_apply, DyC.val]
    rw [hb, e2, Complex.div_ofReal_im]; simp

lemma padIso_gd (N k : ℕ) : MGD 0 1 (padIso N k) := by
  intro i j
  simp only [padIso, bemb, mono_apply]
  split_ifs
  · exact GD.one
  · exact GD.zero 0 1

lemma padUnit_gd {N k e w : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : MGD e w M) :
    MGD e (w + 2 * Nat.clog 2 N + 2 * e + 6) (padUnit k M) := by
  have h1 := ((padIso_gd N k).mul hM).mul (padIso_gd N k).conjTranspose
  have h2 := ((MGD.one (α := Bits (Fin k))).sub ((padIso_gd N k).mul (padIso_gd N k).conjTranspose))
  have h2' := h2.lift_le (Nat.zero_le e)
  have h1' := MGD.cast (show 0 + e + 0 = e by ring) le_rfl h1
  have h3 := h1'.add h2'
  unfold padUnit
  refine MGD.cast rfl ?_ h3
  simp only [Fintype.card_fin, Nat.sub_zero]
  omega

lemma ctil_num (p : ℕ) : ∃ a : ℤ, ((ctil p * (1 - (2⁻¹ : ℝ) ^ (p + 6)) : ℝ) : ℂ) =
    (a : ℂ) / 2 ^ (2 * p + 23) ∧ |a| < 2 ^ (2 * p + 14) := by
  set k : ℤ := ⌊2 * sAmp * 2 ^ (p + 17)⌋ with hk
  have hs := amp_choice
  unfold cRad at hs
  have hs0 := sAmp_pos
  have hk0 : 0 ≤ k := Int.floor_nonneg.2 (by positivity)
  have hk1 : (k : ℝ) ≤ 2 ^ (p + 7) := by
    have := Int.floor_le (2 * sAmp * 2 ^ (p + 17))
    rw [← hk] at this
    have e : (2 : ℝ) ^ (p + 17) = 2 ^ (p + 7) * 2 ^ 10 := by rw [← pow_add]
    calc (k : ℝ) ≤ 2 * sAmp * 2 ^ (p + 17) := this
      _ ≤ 2⁻¹ ^ 10 * 2 ^ (p + 17) := by gcongr; exact hs.2
      _ = 2 ^ (p + 7) := by rw [e]; field_simp
  refine ⟨k * (2 ^ (p + 6) - 1), ?_, ?_⟩
  · unfold ctil
    rw [← hk]
    push_cast
    have e1 : (2 : ℂ) ^ (2 * p + 23) = 2 ^ (p + 17) * 2 ^ (p + 6) := by rw [← pow_add]; ring_nf
    rw [e1, inv_pow]
    field_simp
  · have h6 : (1 : ℤ) ≤ 2 ^ (p + 6) := one_le_pow₀ (by norm_num)
    rw [abs_of_nonneg (mul_nonneg hk0 (by linarith))]
    have hk1' : k ≤ 2 ^ (p + 7) := by exact_mod_cast hk1
    calc k * (2 ^ (p + 6) - 1) ≤ 2 ^ (p + 7) * (2 ^ (p + 6) - 1) :=
          mul_le_mul_of_nonneg_right hk1' (by linarith)
      _ < 2 ^ (p + 7) * 2 ^ (p + 6) := by
          have : (0 : ℤ) < 2 ^ (p + 7) := by positivity
          nlinarith
      _ ≤ 2 ^ (2 * p + 14) := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- **The initial target is within the envelope and aligned at `Er`.** -/
lemma inv_init {N p : ℕ} (M : InMat N) {E : ℕ} (hE : E0 p M.size ≤ E)
    {U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) :
    Inv E (trI (Fin (qOf N)) (hlN N) (initT p (ctil p) M.val)) := by
  obtain ⟨h1, h2⟩ := ctil_spec p
  have hn : ‖trI (Fin (qOf N)) (hlN N) (initT p (ctil p) M.val)‖ ≤ 2⁻¹ ^ 10 := by
    rw [norm_trI]
    have := (initT_spec p h1 h2 hU₀ hM).1
    have hs := amp_choice.2
    unfold cRad at hs
    linarith
  refine ⟨hn, ?_⟩
  obtain ⟨a, ha, ha'⟩ := ctil_num p
  have hsc : GD (2 * p + 23) (2 * p + 14) ((ctil p * (1 - (2⁻¹ : ℝ) ^ (p + 6)) : ℝ) : ℂ) := by
    rw [ha]; exact GD.ofInt_div a ha'
  have hP := padUnit_gd (k := qOf N) (inMat_gd M)
  have h3 := MGD.smul hsc hP
  have h4 : MGD (2 * p + 23 + M.size) _ (trI (Fin (qOf N)) (hlN N) (initT p (ctil p) M.val)) :=
    fun i j => h3 _ _
  have h5 := (h4.of_norm (hn.trans (by norm_num))).lift_le hE
  refine MGD.cast rfl ?_ h5
  unfold E0 at hE ⊢
  omega

/-! ### The compiler -/

lemma prob_map_none {α β : Type} (r : Rnd (Option α)) (g : α → β) (c : ℕ) :
    Rnd.prob (Rnd.tick c (Rnd.bind r fun o => Rnd.ret (o.map g))) (fun o => o = none) =
      Rnd.prob r (fun o => o = none) := by
  unfold Rnd.prob
  rw [Rnd.ex_tick, Rnd.ex_bind]
  refine Rnd.ex_congr _ fun o _ => ?_
  cases o <;> simp

lemma ecost_map {α β : Type} (r : Rnd (Option α)) (g : α → β) (c : ℕ) :
    Rnd.ecost (Rnd.tick c (Rnd.bind r fun o => Rnd.ret (o.map g))) = c + Rnd.ecost r := by
  rw [Rnd.ecost_tick, Rnd.ecost_bind]
  simp only [Rnd.ecost_ret, Rnd.ex_const, add_zero]

/-- **The compiler returns nothing with probability at most `P (nodes + 1) 2^{−m}`.** -/
theorem compile_fail {N p : ℕ} (M : InMat N) {U₀ : Matrix (Fin N) (Fin N) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ) (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6))
    (m : ℕ) :
    Rnd.prob (compile N p M m) (fun o => o = none) ≤
      ((2 ^ (kOf p + 1) : ℕ) : ℝ) * ((nodes (Fintype.card (Fin (qOf N)))
        (kk (Fintype.card (Fin (qOf N))) + 1) + 1 : ℕ) * (1 / 2) ^ m) := by
  have hEB : eB (Fintype.card (Fin (qOf N))) (kk (Fintype.card (Fin (qOf N))) + 1) ≤
      Er (Fintype.card (Fin (qOf N))) p M.size := le_max_right _ _
  have hinv := inv_init M (le_max_left _ _ : E0 p M.size ≤ Er (Fintype.card (Fin (qOf N))) p M.size)
    hU₀ hM
  unfold compile
  rw [prob_map_none]
  exact stages_fail (hlN N) (walshFam _) _ _ _ m (Inv (Er (Fintype.card (Fin (qOf N))) p M.size))
    (by positivity) (fun A hA => stage_fail' (hlN N) _ _ m hA)
    (fun A x hA hx => inv_next (hlN N) hEB _ _ m hA hx) _ _ hinv

/-- **The expected cost of the compiler**: the public charges plus `P (Bst + resArith)`. -/
theorem compile_ecost {N p : ℕ} (M : InMat N) {U₀ : Matrix (Fin N) (Fin N) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ) (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6))
    (m : ℕ) :
    Rnd.ecost (compile N p M m) ≤
      ((pubC (Fintype.card (Fin (qOf N))) + ctC p + initC (Fintype.card (Fin (qOf N))) p M.size
        : ℕ) : ℝ) + ((2 ^ (kOf p + 1) : ℕ) : ℝ) *
        (Bst (Fintype.card (Fin (qOf N))) (Er (Fintype.card (Fin (qOf N))) p M.size) +
          (resArith (Fintype.card (Fin (qOf N))) (Er (Fintype.card (Fin (qOf N))) p M.size) : ℝ)) := by
  have hEB : eB (Fintype.card (Fin (qOf N))) (kk (Fintype.card (Fin (qOf N))) + 1) ≤
      Er (Fintype.card (Fin (qOf N))) p M.size := le_max_right _ _
  have hinv := inv_init M (le_max_left _ _ : E0 p M.size ≤ Er (Fintype.card (Fin (qOf N))) p M.size)
    hU₀ hM
  unfold compile
  rw [ecost_map]
  refine (add_le_add_iff_left (_ : ℝ)).2 ?_
  exact stages_ecost (hlN N) (walshFam _) _ _ (rcC (Er (Fintype.card (Fin (qOf N))) p M.size)) m
    (Inv (Er (Fintype.card (Fin (qOf N))) p M.size)) (Nat.cast_nonneg _)
    (fun A hA => stage_ecost' (hlN N) hEB (rcC (Er (Fintype.card (Fin (qOf N))) p M.size)) m hA)
    (fun A x _ _ => le_rfl) (fun A x hA hx => inv_next (hlN N) hEB _ _ m hA hx) _ _ hinv

end Algo

end Graded
