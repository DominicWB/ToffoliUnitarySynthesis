import GradedSynthesis.Algo.TrialX
import GradedSynthesis.Algo.OneX
import GradedSynthesis.Algo.CostXAtt

/-!
# The expected cost of the executed compiler (Theorem 2.2, Proposition 3.1(iii))

The executed compiler `compileXR` of Theorem 2.2 is the compiler `compileG` with the charges of
the executed computations (`compileXR_eq`); those are at most constant multiples of the charges of
`compile` (`tcO_le`: `7 Tn`, `acO_le`: `300 Bac`, `rcO_le`: `4 resArith`). The bound on the
attempts holds for the trees returned by the basis search, which pass the leaf Frobenius
envelope; the expected cost of one stage is therefore bounded with the attempt charge required
only on such trees (`stage_ecostL`).

* `searchB_mono`, `searchB_smul`: the bound `searchB` of the basis search is monotone in the
  charges and `searchB (K T) ≤ K searchB T` for `K ≥ 1`.
* `stage_ecostL`, `compileXR_ecostL`, `oneX_ecostL`: the expected cost of one stage, of the
  executed compiler and of the single-target procedure, from charge bounds with the attempt bound
  required for trees passing both envelopes.
* **`compileXR_ecost_poly`**: at the root exponent `E_r` of `compile`, the expected cost of one run
  of the executed compiler is at most `pc + 300 c_N^{350} (N + p + |M| + 2)^{420}`,
  `c_N = 2^{4095}`, for every cap `m`; **`trialX_ecost_poly`**: the same bound (with `pc = 0`) for
  one capped trial `trialX` of the implemented compiler under the promise.
* **`prop21X_oneTarget`** (Proposition 3.1(iii), first sentence): for every dyadic target `A` with
  `‖A‖ ≤ c = 2^{−10}` aligned at a common exponent `E ≥ eB (k + 1)` and given by its numerators,
  the single-target procedure `oneX` (one executed stage restarted with fresh coins) with the cap
  `m⋆ = 1 + ⌈log₂ (nodes + 1)⌉` returns, except with probability at most `2^{−r}`, a program
  `x` with `‖B − A‖ ≤ c/4` for its clean block `B = decBlock x`, together with the exact
  numerators of `B` at the exponent `E + 1`; its expected bit cost is at most
  `602 ((2^l)^5 (E + 2))^{63}`, for every number `r` of trials.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

namespace X

open Rnd Exec Sec5 Round Depth Prog Upper

/-! ### The bound of the basis search -/

/-- **`searchB` is monotone in the charges.** -/
lemma searchB_mono (l : ℕ) (r : ℕ → ℕ) {T T' : ℕ → ℝ} (hT : ∀ h, T h ≤ T' h) :
    ∀ h, searchB l r T h ≤ searchB l r T' h
  | 0 => le_rfl
  | h + 1 => by
    simp only [searchB]
    have ih := searchB_mono l r hT h
    have h1 := hT h
    have hR : (0 : ℝ) ≤ (((shp l).R h * (shp l).R h : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 := mul_le_mul_of_nonneg_left ih hR
    linarith

/-- **`searchB (K T) ≤ K searchB T`** for `K ≥ 1` and nonnegative charges. -/
lemma searchB_smul (l : ℕ) (r : ℕ → ℕ) {T : ℕ → ℝ} (hT : ∀ h, 0 ≤ T h) {K : ℝ} (hK : 1 ≤ K) :
    ∀ h, searchB l r (fun h => K * T h) h ≤ K * searchB l r T h
  | 0 => by simp [searchB]
  | h + 1 => by
    simp only [searchB]
    have ih := searchB_smul l r hT hK h
    have hR : (0 : ℝ) ≤ (((shp l).R h * (shp l).R h : ℕ) : ℝ) := Nat.cast_nonneg _
    have hr : (0 : ℝ) ≤ (r h : ℝ) := Nat.cast_nonneg _
    have h2 := mul_le_mul_of_nonneg_left ih hR
    have h3 : 4 * (r h : ℝ) ≤ K * (4 * (r h : ℝ)) := by nlinarith
    nlinarith

/-! ### One stage with the attempt bound on searched trees -/

/-- **The expected cost of one stage** when the attempts are bounded on the trees passing the
operator envelopes and the leaf Frobenius envelope `τ_b ≤ 2λ` (every tree returned by the
search, `search_sound`). -/
theorem stage_ecostL {l : ℕ} (hl : 4095 ≤ l) (F : SeedFamily l)
    (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ)
    (ac : STree F (kk l + 1) → Mat (shp l) (kk l + 1) → Om (shp l) (kk l + 1) → ℕ) (m : ℕ)
    (hP : SeedProb F hl) (Adm : ∀ h, Mat (shp l) h → Prop)
    (hAenv : ∀ h A, Adm h A → ‖A‖ ≤ aS l h ∧ tau ((shp l).dim h) A ≤ tauS l h)
    (hAch : ∀ h (A : Mat (shp l) (h + 1)) (sd : SeedPair F h), Adm (h + 1) A →
      NodeOK hl F A sd → ∀ c, Adm h (tgt (alS l) (nodeT hl sd) A c))
    (T : ℕ → ℝ) (hT0 : ∀ h, 0 ≤ T h)
    (hT : ∀ h (A : Mat (shp l) (h + 1)) (sd : SeedPair F h), Adm (h + 1) A →
      (tc h A sd : ℝ) ≤ T h)
    (τ : ℕ) (Bac : ℝ) (A : Mat (shp l) (kk l + 1)) (hA : Adm (kk l + 1) A)
    (hD : ∀ S : STree F (kk l + 1),
      Fixed (alS l) (aS l) (kk l + 1) (basesT hl _ S) A →
      DyL (gS l) τ (kk l + 1) (basesT hl _ S) A)
    (hBac0 : 0 ≤ Bac) (hac : ∀ S : STree F (kk l + 1),
      Fixed (alS l) (aS l) (kk l + 1) (basesT hl _ S) A →
      LeafTau (alS l) (2 * lamS l 0) (kk l + 1) (basesT hl _ S) A →
      ∀ ω, (ac S A ω : ℝ) ≤ Bac) :
    Rnd.ecost (stage hl F tc ac m A) ≤ searchB l F.r T (kk l + 1) +
      2 * ((leaves l (kk l + 1) * Fintype.card (Sec5.LQ (shp l)) : ℕ) * (τ : ℝ) + Bac) := by
  classical
  obtain ⟨hAn, hAτ⟩ := hAenv _ A hA
  simp only [stage]
  rw [Rnd.ecost_bind]
  have h1 := search_ecost hl F tc m hP Adm hAenv hAch T hT0 hT (kk l + 1) le_rfl A hA
  have hL0 : (0 : ℝ) ≤ ((leaves l (kk l + 1) * Fintype.card (Sec5.LQ (shp l)) : ℕ) : ℝ) *
      (τ : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine add_le_add h1 (Rnd.ex_le_of_outs _ fun o ho => ?_)
  cases o with
  | none => simp only [Rnd.ecost_ret]; linarith
  | some S =>
    simp only
    obtain ⟨hFx, hLT⟩ := search_sound hl F tc m _ A S hAn hAτ ho
    have hLT' := LeafTau.mono (tauS_zero_le hl) hLT
    rw [Rnd.ecost_bind]
    have h4 := rootLoop_ecost hl F ac hFx hLT' (hD S hFx) (hac S hFx hLT') m
    calc _ ≤ 2 * (((leaves l (kk l + 1) * Fintype.card (Sec5.LQ (shp l)) : ℕ) : ℝ) *
          (τ : ℝ) + Bac) + 0 :=
          add_le_add h4 (Rnd.ex_le_of_outs _ fun o' _ => by cases o' <;> simp)
      _ = _ := add_zero _

/-! ### The executed compiler -/

/-- **The expected cost of one run of the executed compiler** from bounds on the three charges,
the attempt bound required only for trees passing the operator and leaf Frobenius envelopes. -/
theorem compileXR_ecostL {N p E : ℕ} (hE : eB (lN N) (kk (lN N) + 1) ≤ E) (M : InMat N)
    {X₀ : TX (lN N) (kk (lN N) + 1)}
    (hX₀ : (searchOps (hlN N) E).rep (kk (lN N) + 1) X₀ (trX N p M))
    (hQ : Inv E (trX N p M)) (pc : ℕ)
    (Tb : ℕ → ℝ) (hTb0 : ∀ h, 0 ≤ Tb h)
    (htc : ∀ h A sd, Adm E (h + 1) A → ((tcO (searchOps (hlN N) E)) h A sd : ℝ) ≤ Tb h)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hac : ∀ A, Inv E A → ∀ S, Fixed (alS (lN N)) (aS (lN N)) (kk (lN N) + 1)
      (basesT (hlN N) _ S) A → LeafTau (alS (lN N)) (2 * lamS (lN N) 0) (kk (lN N) + 1)
      (basesT (hlN N) _ S) A → ∀ ω, ((acO (stageOps (hl := hlN N) hE)) S A ω : ℝ) ≤ Bb)
    {Brc : ℝ} (hBrc : 0 ≤ Brc)
    (hrc : ∀ A x, Inv E A → ((rcO (stageOps (hl := hlN N) hE)) A x : ℝ) ≤ Brc) (m : ℕ) :
    Rnd.ecost (compileXR N p E hE X₀ pc m) ≤
      (pc : ℝ) + ((2 ^ (kOf p + 1) : ℕ) : ℝ) *
        ((searchB (lN N) (walshFam (lN N)).r Tb (kk (lN N) + 1) +
          2 * ((leaves (lN N) (kk (lN N) + 1) * Fintype.card (Sec5.LQ (shp (lN N))) : ℕ) *
              (tauL (lN N) E : ℝ) + Bb)) + Brc) := by
  rw [compileXR_eq hE M hX₀ hQ]
  unfold compileG
  rw [ecost_map]
  refine (add_le_add_iff_left (_ : ℝ)).2 ?_
  have hP : SeedProb (walshFam (lN N)) (hlN N) := walshFam_eq (hlN N) ▸ seedProb_walsh (hlN N)
  exact stages_ecost (hlN N) (walshFam _) _ _ _ m (Inv E) hBrc
    (fun A hA => stage_ecostL (hlN N) _ _ _ m hP (Adm E)
      (fun h A hA => ⟨hA.2.1, hA.2.2.1⟩) (adm_child (hlN N) E) Tb hTb0
      (fun h A sd hA => htc h A sd hA) (tauL _ E) Bb A (adm_root hA)
      (fun S _ => dyl_root (hlN N) hA S) hBb0 (fun S hF hL ω => hac A hA S hF hL ω))
    (fun A x hA _ => hrc A x hA) (fun A x hA hx => inv_next (hlN N) hE _ _ m hA hx) _ _ hQ

/-- **The executed charges of one stage against the charges of `compile`**: at most
`300 Bst`. -/
lemma stage_charges_le {l : ℕ} (E : ℕ) (r : ℕ → ℕ) :
    searchB l r (fun h => 7 * (Tn l E h : ℝ)) (kk l + 1) +
      2 * ((leaves l (kk l + 1) * Fintype.card (Sec5.LQ (shp l)) : ℕ) * (tauL l E : ℝ) +
        ((300 * Bac l E : ℕ) : ℝ)) ≤
      300 * (searchB l r (fun h => (Tn l E h : ℝ)) (kk l + 1) +
        2 * ((leaves l (kk l + 1) * Fintype.card (Sec5.LQ (shp l)) : ℕ) * (tauL l E : ℝ) +
          (Bac l E : ℝ))) := by
  have h1 := searchB_smul l r (T := fun h => (Tn l E h : ℝ)) (fun h => Nat.cast_nonneg _)
    (K := 7) (by norm_num) (kk l + 1)
  have h0 := searchB_nonneg l r (T := fun h => (Tn l E h : ℝ)) (fun h => Nat.cast_nonneg _)
    (kk l + 1)
  have hL : (0 : ℝ) ≤ ((leaves l (kk l + 1) * Fintype.card (Sec5.LQ (shp l)) : ℕ) : ℝ) *
      (tauL l E : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hB : (0 : ℝ) ≤ (Bac l E : ℝ) := Nat.cast_nonneg _
  have e : (((300 * Bac l E : ℕ) : ℝ)) = 300 * (Bac l E : ℝ) := by push_cast; ring
  rw [e]
  linarith

/-- **The executed charges against the charges of `compile`**: one stage with the executed
charges and one residual update cost at most `300 (Bst + resArith)`. -/
lemma charges_le {l : ℕ} (E : ℕ) (r : ℕ → ℕ) :
    searchB l r (fun h => 7 * (Tn l E h : ℝ)) (kk l + 1) +
      2 * ((leaves l (kk l + 1) * Fintype.card (Sec5.LQ (shp l)) : ℕ) * (tauL l E : ℝ) +
        ((300 * Bac l E : ℕ) : ℝ)) + ((4 * resArith l E : ℕ) : ℝ) ≤
      300 * ((searchB l r (fun h => (Tn l E h : ℝ)) (kk l + 1) +
        2 * ((leaves l (kk l + 1) * Fintype.card (Sec5.LQ (shp l)) : ℕ) * (tauL l E : ℝ) +
          (Bac l E : ℝ))) + (resArith l E : ℝ)) := by
  have h1 := stage_charges_le (l := l) E r
  have hR : (0 : ℝ) ≤ (resArith l E : ℝ) := Nat.cast_nonneg _
  have e : (((4 * resArith l E : ℕ) : ℝ)) = 4 * (resArith l E : ℝ) := by push_cast; ring
  rw [e]
  linarith

/-- **The expected cost of one run of the executed compiler is polynomial**: at the root exponent
`E_r` of `compile`, for every public charge `pc` and every cap `m`, at most
`pc + 300 c_N^{350} (N + p + |M| + 2)^{420}`, `c_N = 2^{4095}`, whenever `X₀` represents the
initial target and the initial target satisfies the invariant `Inv E_r`. -/
theorem compileXR_ecost_poly {N p : ℕ} (M : InMat N) (hN : 1 ≤ N) (hp : 1 ≤ p)
    {X₀ : TX (lN N) (kk (lN N) + 1)}
    (hX₀ : (searchOps (hlN N) (Er (lN N) p M.size)).rep (kk (lN N) + 1) X₀ (trX N p M))
    (hQ : Inv (Er (lN N) p M.size) (trX N p M)) (pc m : ℕ) :
    Rnd.ecost (compileXR N p (Er (lN N) p M.size) (le_max_right _ _) X₀ pc m) ≤
      (pc : ℝ) + 300 * (cN : ℝ) ^ 350 * ((N + p + M.size + 2 : ℕ) : ℝ) ^ 420 := by
  have hl := hlN N
  have hE : eB (lN N) (kk (lN N) + 1) ≤ Er (lN N) p M.size := le_max_right _ _
  have h := compileXR_ecostL hE M hX₀ hQ pc
    (fun h => 7 * (Tn (lN N) (Er (lN N) p M.size) h : ℝ))
    (fun h => mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (fun h A sd hA => by exact_mod_cast tcO_le hl (Er (lN N) p M.size) h A sd hA)
    (Bb := ((300 * Bac (lN N) (Er (lN N) p M.size) : ℕ) : ℝ)) (Nat.cast_nonneg _)
    (fun A hA S hF hL ω => by exact_mod_cast acO_le hl hE A hA S hF hL ω)
    (Brc := ((4 * resArith (lN N) (Er (lN N) p M.size) : ℕ) : ℝ)) (Nat.cast_nonneg _)
    (fun A x hA => by exact_mod_cast rcO_le hl hE A x hA) m
  have hc := charges_le (l := lN N) (Er (lN N) p M.size) (walshFam (lN N)).r
  -- the polynomial bound
  have hZ := hZ2 hl p M.size
  have h3 := Bst_le hl p M.size
  have h4 : resArith (lN N) (Er (lN N) p M.size) ≤ Zb (lN N) p M.size ^ 63 :=
    Pb.mono (hZ1 hl p M.size) (pRes hl p M.size) (by norm_num)
  have hP : 2 ^ (kOf p + 1) ≤ Zb (lN N) p M.size := by
    have h8 := two_pow_kOf_le hp
    have h8' : 8 ≤ (2 ^ lN N) ^ 5 :=
      (small_le hl (by norm_num)).trans (Nat.le_self_pow (by norm_num) _)
    have : 8 * p ≤ Zb (lN N) p M.size := by
      unfold Zb
      calc 8 * p ≤ 8 * (p + M.size + 2) := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ h8'
    omega
  have hZb := Zb_le (N := N) (p := p) (S := M.size) hN
  have hnat := Zpow_le hZ
  have h70 : Zb (lN N) p M.size ^ 70 ≤ cN ^ 350 * (N + p + M.size + 2) ^ 420 := by
    calc Zb (lN N) p M.size ^ 70 ≤ (cN ^ 5 * (N + p + M.size + 2) ^ 6) ^ 70 :=
          Nat.pow_le_pow_left hZb 70
      _ = cN ^ 350 * (N + p + M.size + 2) ^ 420 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have hB0 := Bst_nonneg (lN N) (Er (lN N) p M.size)
  unfold Bst at h3 hB0
  generalize searchB (lN N) (walshFam (lN N)).r (fun h => (Tn (lN N) (Er (lN N) p M.size) h : ℝ))
    (kk (lN N) + 1) + 2 * (((leaves (lN N) (kk (lN N) + 1) *
      Fintype.card (Sec5.LQ (shp (lN N))) : ℕ) : ℝ) * (tauL (lN N) (Er (lN N) p M.size) : ℝ) +
        (Bac (lN N) (Er (lN N) p M.size) : ℝ)) =
    B at h3 hB0 hc
  generalize searchB (lN N) (walshFam (lN N)).r
    (fun h => 7 * (Tn (lN N) (Er (lN N) p M.size) h : ℝ)) (kk (lN N) + 1) +
      2 * (((leaves (lN N) (kk (lN N) + 1) * Fintype.card (Sec5.LQ (shp (lN N))) : ℕ) : ℝ) *
        (tauL (lN N) (Er (lN N) p M.size) : ℝ) +
          ((300 * Bac (lN N) (Er (lN N) p M.size) : ℕ) : ℝ)) +
      ((4 * resArith (lN N) (Er (lN N) p M.size) : ℕ) : ℝ) = Y at h hc
  generalize Zb (lN N) p M.size = Z at *
  generalize resArith (lN N) (Er (lN N) p M.size) = R at *
  generalize 2 ^ (kOf p + 1) = P at *
  have hZr : ((Z ^ 70 : ℕ) : ℝ) ≤ (cN : ℝ) ^ 350 * ((N + p + M.size + 2 : ℕ) : ℝ) ^ 420 := by
    exact_mod_cast h70
  have h4' : (R : ℝ) ≤ ((Z ^ 63 : ℕ) : ℝ) := by exact_mod_cast h4
  have hP' : (P : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hP
  have hnat' : ((Z ^ 21 + Z * (Z ^ 63 + Z ^ 63) : ℕ) : ℝ) ≤ ((Z ^ 70 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hBR : B + (R : ℝ) ≤ ((Z ^ 63 : ℕ) : ℝ) + ((Z ^ 63 : ℕ) : ℝ) := by linarith
  have hPY : (P : ℝ) * Y ≤ 300 * ((Z : ℝ) * (((Z ^ 63 : ℕ) : ℝ) + ((Z ^ 63 : ℕ) : ℝ))) := by
    have k1 : (P : ℝ) * Y ≤ (P : ℝ) * (300 * (B + R)) := mul_le_mul_of_nonneg_left hc hP0
    have k2 : (P : ℝ) * (B + R) ≤ (Z : ℝ) * (((Z ^ 63 : ℕ) : ℝ) + ((Z ^ 63 : ℕ) : ℝ)) :=
      mul_le_mul hP' hBR (by linarith) hZ0
    calc (P : ℝ) * Y ≤ (P : ℝ) * (300 * (B + R)) := k1
      _ = 300 * ((P : ℝ) * (B + R)) := by ring
      _ ≤ 300 * ((Z : ℝ) * (((Z ^ 63 : ℕ) : ℝ) + ((Z ^ 63 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left k2 (by norm_num)
  have hsum : (Z : ℝ) * (((Z ^ 63 : ℕ) : ℝ) + ((Z ^ 63 : ℕ) : ℝ)) ≤ ((Z ^ 70 : ℕ) : ℝ) := by
    have : ((Z ^ 21 + Z * (Z ^ 63 + Z ^ 63) : ℕ) : ℝ) =
        ((Z ^ 21 : ℕ) : ℝ) + (Z : ℝ) * (((Z ^ 63 : ℕ) : ℝ) + ((Z ^ 63 : ℕ) : ℝ)) := by
      push_cast; ring
    have h21 : (0 : ℝ) ≤ ((Z ^ 21 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  linarith

/-- Assume `N ≥ 1`, `p ≥ 1` and `‖M.val − U₀‖ ≤ 2^{−p−6}` for a unitary `U₀`.
One capped trial has expected cost at most `300 c_N^{350} (N + p + |M| + 2)^{420}`. -/
theorem trialX_ecost_poly {N p : ℕ} (M : InMat N) (hN : 1 ≤ N) (hp : 1 ≤ p)
    {U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) :
    Rnd.ecost (trialX N p M) ≤ 300 * (cN : ℝ) ^ 350 * ((N + p + M.size + 2 : ℕ) : ℝ) ^ 420 := by
  have h := compileXR_ecost_poly M hN hp (setupXC_rep N p M) (inv_trX M hU₀ hM) 0 (capX N p)
  unfold trialX
  simpa using h

/-! ### Proposition 3.1(iii), first sentence -/

section One

variable {l : ℕ} {hl : 4095 ≤ l}

/-- **The expected cost of the single-target procedure** from charge bounds, the attempt bound
required only for trees passing the operator and leaf Frobenius envelopes. -/
theorem oneX_ecostL {O : XSearch hl (walshFam l)} (G : XStage O) {E m : ℕ}
    {X : O.T (kk l + 1)} {A : Mat (shp l) (kk l + 1)} (hX : O.rep _ X A) (hA : Inv E A)
    (hm : ((nodes l (kk l + 1) + 1 : ℕ) : ℝ) * (1 / 2) ^ m ≤ 1 / 2)
    (Tb : ℕ → ℝ) (hTb0 : ∀ h, 0 ≤ Tb h)
    (htc : ∀ h A sd, Adm E (h + 1) A → (tcO O h A sd : ℝ) ≤ Tb h)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hac : ∀ S, Fixed (alS l) (aS l) (kk l + 1) (basesT hl _ S) A →
      LeafTau (alS l) (2 * lamS l 0) (kk l + 1) (basesT hl _ S) A → ∀ ω,
      (acO G S A ω : ℝ) ≤ Bb) (r : ℕ) :
    ecost (oneX G m X r) ≤ 2 * (searchB l (walshFam l).r Tb (kk l + 1) +
      2 * ((leaves l (kk l + 1) * Fintype.card (Sec5.LQ (shp l)) : ℕ) * (tauL l E : ℝ) + Bb) +
        1) := by
  have hP : SeedProb (walshFam l) hl := walshFam_eq hl ▸ seedProb_walsh hl
  have hst := stage_ecostL hl _ (tcO O) (acO G) m hP (Adm E)
    (fun h A hA => ⟨hA.2.1, hA.2.2.1⟩) (adm_child hl E) Tb hTb0
    (fun h A sd hA => htc h A sd hA) (tauL l E) Bb A (adm_root hA)
    (fun S _ => dyl_root hl hA S) hBb0 (fun S hF hL ω => hac S hF hL ω)
  have h := oneX_ecost_of G m hX hA.1 (stage_fail_half G hA hm) r
  linarith

end One

/-- **The cap of one stage** in the single-target procedure: `m⋆ = 1 + ⌈log₂ (nodes + 1)⌉`. -/
def mStarX (l : ℕ) : ℕ := 1 + Nat.clog 2 (nodes l (kk l + 1) + 1)

/-- With the cap `m⋆` one stage fails with probability at most `1/2` (`stage_fail'`). -/
lemma mStarX_spec (l : ℕ) : ((nodes l (kk l + 1) + 1 : ℕ) : ℝ) * (1 / 2) ^ mStarX l ≤ 1 / 2 := by
  unfold mStarX
  have h1 : nodes l (kk l + 1) + 1 ≤ 2 ^ Nat.clog 2 (nodes l (kk l + 1) + 1) :=
    Nat.le_pow_clog (by norm_num) _
  have h2 : ((nodes l (kk l + 1) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (nodes l (kk l + 1) + 1) :=
    by exact_mod_cast h1
  have h3 : (2 : ℝ) ^ Nat.clog 2 (nodes l (kk l + 1) + 1) *
      (1 / 2) ^ Nat.clog 2 (nodes l (kk l + 1) + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have h4 : (0 : ℝ) ≤ (1 / 2) ^ Nat.clog 2 (nodes l (kk l + 1) + 1) := by positivity
  rw [pow_add, pow_one]
  nlinarith

/-- **The clean block of a description whose residual is aligned at `E`** is represented exactly
by its numerators at the exponent `E + 1`. -/
lemma repX_canonBE {l : ℕ} {hl : 4095 ≤ l} {E : ℕ} {X : TX l (kk l + 1)}
    {A : Mat (shp l) (kk l + 1)} {x : FDesc (walshFam l) (kk l + 1)}
    (hX : (searchOps hl E).rep (kk l + 1) X A) (hQ : Inv E (nextT hl (walshFam l) A x)) :
    RepX (E + 1) (canonBE (hl := hl) (E := E) x) (decBlock hl x) := by
  have hA := rep_root hX
  have hM : MGD E (E + 1) ((2 : ℂ) • (A - decBlock hl x)) := hQ.2
  have hN : RepX E (ofMat E ((2 : ℂ) • (A - decBlock hl x))) ((2 : ℂ) • (A - decBlock hl x)) :=
    repX_ofMat hM
  have h2B := (hA.shl 1).sub hN
  have e1 : (2 : ℂ) ^ 1 • A - (2 : ℂ) • (A - decBlock hl x) = ((2 : ℂ) ^ 1) • decBlock hl x := by
    rw [pow_one, smul_sub]; abel
  rw [e1] at h2B
  have hB1 := h2B.exp 1
  rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul] at hB1
  obtain ⟨w, hw⟩ := exists_bnd (subD (shlD 1 (castD (rkcard_Ix (shp l) (kk l + 1)) X)).val
    (ofMat E ((2 : ℂ) • (A - decBlock hl x)))).val
  have hcan : canonBE (hl := hl) (E := E) x =
      (subD (shlD 1 (castD (rkcard_Ix (shp l) (kk l + 1)) X)).val
        (ofMat E ((2 : ℂ) • (A - decBlock hl x)))).val :=
    (hB1.eq_ofMat (hB1.mgd hw)).symm
  rw [hcan]
  exact hB1

/-- **Proposition 3.1(iii), first sentence: a program and its exact block for one dyadic target
in expected polynomial time.** Let `E ≥ eB (k + 1)` be a common exponent and `A` a target with
`‖A‖ ≤ c = 2^{−10}` whose entries lie in `2^{−E} ℤ[i]` with numerators below `2^{E + 1}`
(`Inv E A`), given by its numerators `X` at `E`. The single-target procedure `oneX` (one executed
stage, restarted with fresh coins, at most `r` trials) with the cap `m⋆` of `mStarX`:
* returns only pairs `(x, B)` of a program `x` with `‖decBlock x − A‖ ≤ c/4` and the numerators
  `B = canonBE x` of its clean block at the exponent `E + 1`, which represent the clean block
  exactly;
* returns nothing with probability at most `2^{−r}`;
* has expected bit cost at most `602 ((2^l)^5 (E + 2))^{63}`, for every `r`. -/
theorem prop21X_oneTarget {l : ℕ} (hl : 4095 ≤ l) {E : ℕ} (hE : eB l (kk l + 1) ≤ E)
    {A : Mat (shp l) (kk l + 1)} (hA : Inv E A) {X : TX l (kk l + 1)}
    (hX : (searchOps hl E).rep (kk l + 1) X A) (r : ℕ) :
    (∀ (x : FDesc (walshFam l) (kk l + 1)) (B : BXX l),
      Rnd.Outs (oneX (stageOps (hl := hl) hE) (mStarX l) X r) (some (x, B)) →
        ‖decBlock hl x - A‖ ≤ 2⁻¹ ^ 10 / 4 ∧ B = canonBE (hl := hl) (E := E) x ∧
          RepX (E + 1) B (decBlock hl x)) ∧
    Rnd.prob (oneX (stageOps (hl := hl) hE) (mStarX l) X r) (fun o => o = none) ≤ (1 / 2) ^ r ∧
    Rnd.ecost (oneX (stageOps (hl := hl) hE) (mStarX l) X r) ≤
      602 * ((((2 ^ l) ^ 5 * (E + 2)) ^ 63 : ℕ) : ℝ) := by
  refine ⟨fun x B hxB => ?_, oneX_fail _ hX hA (mStarX_spec l) r, ?_⟩
  · -- the returned pairs
    obtain ⟨h1, h2⟩ := oneX_outs (stageOps (hl := hl) hE) (mStarX l) hX hA.1 hxB
    refine ⟨h1, h2, ?_⟩
    have hs := Rnd.outs_lvTrunc _ _ _ _ hxB
    have hst : Rnd.Outs (stage hl (walshFam l) (tcO (searchOps hl E))
        (acO (stageOps (hl := hl) hE)) (mStarX l) A) (some x) := by
      rw [← sim_stage (stageOps (hl := hl) hE) (mStarX l) hX hA.1]
      exact outs_map_of hs
    have hQ := inv_next hl hE _ _ (mStarX l) hA hst
    have h2' : B = canonBE (hl := hl) (E := E) x := h2
    rw [h2']
    exact repX_canonBE hX hQ
  · -- the expected cost
    have hEW := two_EW_le_eB (l := l)
    have h23 : 23 ≤ E := by
      have : EW l = 8 * (l + 1) ^ 2 := rfl
      nlinarith
    have hEr : Er l 0 (E - 23) = E := by
      unfold Er E0
      omega
    have h := oneX_ecostL (stageOps (hl := hl) hE) hX hA (mStarX_spec l)
      (fun h => 7 * (Tn l E h : ℝ)) (fun h => mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (fun h A sd hA => by exact_mod_cast tcO_le hl E h A sd hA)
      (Bb := ((300 * Bac l E : ℕ) : ℝ)) (Nat.cast_nonneg _)
      (fun S hF hL ω => by exact_mod_cast acO_le hl hE A hA S hF hL ω) r
    have h3 := Bst_le hl 0 (E - 23)
    rw [hEr] at h3
    have hZ : Zb l 0 (E - 23) ≤ (2 ^ l) ^ 5 * (E + 2) := by
      unfold Zb
      exact Nat.mul_le_mul_left _ (by omega)
    have hZ' : ((Zb l 0 (E - 23) ^ 63 : ℕ) : ℝ) ≤ ((((2 ^ l) ^ 5 * (E + 2)) ^ 63 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_left hZ 63
    have hR0 : (0 : ℝ) ≤ ((4 * resArith l E : ℕ) : ℝ) := Nat.cast_nonneg _
    have hR0' : (0 : ℝ) ≤ (resArith l E : ℝ) := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ ((((2 ^ l) ^ 5 * (E + 2)) ^ 63 : ℕ) : ℝ) := by
      have : 1 ≤ ((2 ^ l) ^ 5 * (E + 2)) ^ 63 :=
        Nat.one_le_pow _ _ (Nat.mul_pos (by positivity) (by omega))
      exact_mod_cast this
    unfold Bst at h3
    have hR4 : (resArith l E : ℝ) ≤ ((4 * resArith l E : ℕ) : ℝ) := by push_cast; linarith
    have hc' := stage_charges_le (l := l) E (walshFam l).r
    linarith

end X

end Algo

end Graded
