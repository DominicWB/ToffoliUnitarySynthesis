import GradedSynthesis.Algo.Search

/-!
# Leaf rounding with fair coins, the root test and the stages (Section 8)

**Leaf rounding with fair coins.** A real coordinate `x` of a leaf target is rounded on the grid
`g = 2^{−m}` up with probability `frac(x/g)` (Section 5.4). For a dyadic `x/g` this probability
is `j/2^t` with `t` at most the dyadic exponent of `x/g`, and the coin is realised exactly by `t`
fair bits (`Rnd.bernR`). `drawOm` draws all leaf coordinates of a tree independently;
`hasLaw_drawOm`: **its output has exactly the leaf law of Section 5** (`Round.law`), when all leaf
coordinates are dyadic with exponent `τ` (`DyL`); `ecost_drawOm`: it costs at most `τ` coins per
real coordinate.

**The root test and local re-rounding.** For a fixed tree of bases and targets, an attempt
draws the leaves and computes the actual block, charged `ac S A ω`. The exact root test
`‖B − A‖ ≤ c/4`, **with equality accepted** (`RootOK`), decides acceptance; after a rejection
the tree is kept and all leaf coordinates are redrawn independently (`rootLoop`). For a tree
passing the compiler's tests a fresh draw is accepted with probability at least `1/2`
(`Round.decBlock_within`), so the expected cost is at most twice that of one attempt
(`rootLoop_ecost`) and the cap is reached with probability at most `2^{−m}` (`rootLoop_fail`).

**The stages.** `stage` runs the basis search and then the root loop on one target and returns
the generated description of Section 5 (`Round.genD`); `stages` runs `P` stages, the target of
each being `2 (A − B)` for the **actual** block `B` of the accepted description (Eq. (249)),
charged `rc A x`. `outs_stages`: every returned list of descriptions satisfies the root test
along the residual chain (`ChainOK`); `stages_fail`, `stages_ecost`: the failure probability and
the expected cost add up over the stages, conditionally on each target (no independence between
the stages is used).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

open Round Sec5

/-! ### Dyadic coins for the leaf rounding -/

/-- `y` is a dyadic rational with exponent `τ`: `2^τ y` is an integer. -/
def IsDy (τ : ℕ) (y : ℝ) : Prop := ∃ z : ℤ, y * 2 ^ τ = z

/-- The fractional part of a dyadic rational with exponent `τ` is `j / 2^τ` with `j < 2^τ`. -/
lemma fract_of_isDy {τ : ℕ} {y : ℝ} (h : IsDy τ y) :
    ∃ j : ℕ, j < 2 ^ τ ∧ Int.fract y = j / 2 ^ τ := by
  obtain ⟨z, hz⟩ := h
  have hy : y = (z : ℝ) / ((2 ^ τ : ℕ) : ℝ) := by
    rw [eq_div_iff (by positivity)]; push_cast; exact hz
  have h0 : 0 ≤ z % ((2 ^ τ : ℕ) : ℤ) := Int.emod_nonneg _ (by positivity)
  have h1 : z % ((2 ^ τ : ℕ) : ℤ) < ((2 ^ τ : ℕ) : ℤ) := Int.emod_lt_of_pos _ (by positivity)
  refine ⟨(z % ((2 ^ τ : ℕ) : ℤ)).toNat, ?_, ?_⟩
  · have := Int.toNat_lt_toNat (show (0 : ℤ) < ((2 ^ τ : ℕ) : ℤ) by positivity) |>.2 h1
    simpa using this
  · rw [hy, Int.fract_div_intCast_eq_div_intCast_mod]
    have : ((z % ((2 ^ τ : ℕ) : ℤ)).toNat : ℝ) = ((z % ((2 ^ τ : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rw [this]
    push_cast
    rfl

/-- The least exponent of the fractional part (`0` if there is none). -/
noncomputable def fracT (y : ℝ) : ℕ := by
  classical exact
    if h : ∃ t : ℕ, ∃ j : ℕ, j < 2 ^ t ∧ Int.fract y = j / 2 ^ t then Nat.find h else 0

/-- Its numerator. -/
noncomputable def fracJ (y : ℝ) : ℕ := ⌊Int.fract y * 2 ^ fracT y⌋₊

lemma fracT_spec {τ : ℕ} {y : ℝ} (h : IsDy τ y) :
    fracT y ≤ τ ∧ fracJ y < 2 ^ fracT y ∧ Int.fract y = fracJ y / 2 ^ fracT y := by
  classical
  have hex : ∃ t : ℕ, ∃ j : ℕ, j < 2 ^ t ∧ Int.fract y = j / 2 ^ t :=
    let ⟨j, hj, he⟩ := fract_of_isDy h; ⟨τ, j, hj, he⟩
  have hT : fracT y = Nat.find hex := by unfold fracT; rw [dif_pos hex]
  obtain ⟨j, hj, he⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ τ := Nat.find_min' hex (fract_of_isDy h)
  obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t := ⟨_, rfl⟩
  rw [ht] at hT hj he hle
  have hJ : fracJ y = j := by
    unfold fracJ
    rw [hT, he, div_mul_cancel₀ _ (by positivity), Nat.floor_natCast]
  refine ⟨hT ▸ hle, ?_, ?_⟩
  · rw [hJ, hT]; exact hj
  · rw [hJ, hT]; exact he

/-! ### The leaf draws -/

section Draws

variable {l : ℕ}

/-- **All leaf coordinates of the tree are dyadic** with exponent `τ` on the grid `g`. -/
def DyL (g : ℝ) (τ : ℕ) : (h : ℕ) → Bases (shp l) (cbS l) h → Mat (shp l) h → Prop
  | 0, _, A => ∀ q : LQ (shp l), IsDy τ (coord A q / g)
  | h + 1, B, A => ∀ c, DyL g τ h (B.2 c) (tgt (alS l) B.1 A c)

/-- **Independent rounding of all leaf coordinates with fair coins.** -/
noncomputable def drawOm (g : ℝ) : (h : ℕ) → Bases (shp l) (cbS l) h → Mat (shp l) h →
    Rnd (Om (shp l) h)
  | 0, _, A => Rnd.piR fun q : LQ (shp l) =>
      Rnd.bernR (fracT (coord A q / g)) (fracJ (coord A q / g))
  | h + 1, B, A => Rnd.piR fun c => drawOm g h (B.2 c) (tgt (alS l) B.1 A c)

/-- **The leaf draws have the law of Section 5.** -/
theorem hasLaw_drawOm (g : ℝ) (τ : ℕ) : ∀ (h : ℕ) (B : Bases (shp l) (cbS l) h)
    (A : Mat (shp l) h), DyL g τ h B A → Rnd.HasLaw (drawOm g h B A) (law g (alS l) h B A)
  | 0, B, A, hD => by
    show Rnd.HasLaw _ (FinLaw.pi fun q => bern (Int.fract (coord A q / g)))
    refine Rnd.hasLaw_piR _ _ fun q => ?_
    obtain ⟨-, hj, he⟩ := fracT_spec (hD q)
    rw [he]
    exact Rnd.hasLaw_bernR _ _ hj.le
  | h + 1, B, A, hD => Rnd.hasLaw_piR _ _ fun c => hasLaw_drawOm g τ h _ _ (hD c)

/-- The number of leaves below height `h`. -/
def leaves (l : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => (shp l).R h * (shp l).R h * leaves l h

/-- **The leaf draws cost at most `τ` coins per real coordinate.** -/
theorem ecost_drawOm (g : ℝ) (τ : ℕ) : ∀ (h : ℕ) (B : Bases (shp l) (cbS l) h)
    (A : Mat (shp l) h), DyL g τ h B A →
    Rnd.ecost (drawOm g h B A) ≤ (leaves l h * Fintype.card (LQ (shp l)) : ℕ) * (τ : ℝ)
  | 0, B, A, hD => by
    simp only [drawOm, leaves, one_mul]
    refine Rnd.ecost_piR_le _ fun q => ?_
    rw [Rnd.ecost_bernR]
    exact_mod_cast (fracT_spec (hD q)).1
  | h + 1, B, A, hD => by
    simp only [drawOm, leaves]
    refine (Rnd.ecost_piR_le _ fun c => ecost_drawOm g τ h _ _ (hD c)).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring

end Draws

/-! ### The root loop -/

section Root

variable {l : ℕ} (hl : 4095 ≤ l) (F : SeedFamily l)

/-- **The exact root test** `‖B − A‖ ≤ c/4` for the actual block `B` of the generated description,
equality accepted. -/
def RootOK (S : STree F (Depth.kk l + 1)) (A : Mat (shp l) (Depth.kk l + 1))
    (ω : Om (shp l) (Depth.kk l + 1)) : Prop :=
  ‖decBlock hl (genD hl (gS l) (Depth.kk l + 1) S A ω) - A‖ ≤ 2⁻¹ ^ 10 / 4

/-- One attempt: a fresh draw of all leaf coordinates, charged `ac S A ω` for the actual block,
the leaf strings and the root test. -/
noncomputable def attempt (ac : STree F (Depth.kk l + 1) → Mat (shp l) (Depth.kk l + 1) →
    Om (shp l) (Depth.kk l + 1) → ℕ) (S : STree F (Depth.kk l + 1))
    (A : Mat (shp l) (Depth.kk l + 1)) : Rnd (Om (shp l) (Depth.kk l + 1)) :=
  Rnd.bind (drawOm (gS l) (Depth.kk l + 1) (basesT hl _ S) A) fun ω =>
    Rnd.tick (ac S A ω) (Rnd.ret ω)

/-- **Local re-rounding**: at most `m` attempts with the same tree, until the root test passes. -/
noncomputable def rootLoop (ac : STree F (Depth.kk l + 1) → Mat (shp l) (Depth.kk l + 1) →
    Om (shp l) (Depth.kk l + 1) → ℕ) (m : ℕ) (S : STree F (Depth.kk l + 1))
    (A : Mat (shp l) (Depth.kk l + 1)) : Rnd (Option (Om (shp l) (Depth.kk l + 1))) :=
  Rnd.retry (attempt hl F ac S A) (fun ω => bdec (RootOK hl F S A ω)) m

variable (ac : STree F (Depth.kk l + 1) → Mat (shp l) (Depth.kk l + 1) →
    Om (shp l) (Depth.kk l + 1) → ℕ)

/-- **A fresh attempt is rejected with probability at most `1/2`** for a tree passing the
compiler's tests whose leaf coordinates are dyadic. -/
lemma attempt_reject {S : STree F (Depth.kk l + 1)} {A : Mat (shp l) (Depth.kk l + 1)} {τ : ℕ}
    (hF : Fixed (alS l) (aS l) (Depth.kk l + 1) (basesT hl _ S) A)
    (hτ : LeafTau (alS l) (2 * lamS l 0) (Depth.kk l + 1) (basesT hl _ S) A)
    (hD : DyL (gS l) τ (Depth.kk l + 1) (basesT hl _ S) A) :
    Rnd.prob (attempt hl F ac S A) (fun ω => bdec (RootOK hl F S A ω) = false) ≤ 1 / 2 := by
  classical
  have hlaw := hasLaw_drawOm (gS l) τ (Depth.kk l + 1) _ A hD
  have e1 : Rnd.prob (attempt hl F ac S A) (fun ω => bdec (RootOK hl F S A ω) = false) =
      Rnd.prob (drawOm (gS l) (Depth.kk l + 1) (basesT hl _ S) A)
        (fun ω => ¬ RootOK hl F S A ω) := by
    unfold attempt
    rw [Rnd.prob_bind, Rnd.prob_eq]
    congr 1
    funext ω
    rw [Rnd.prob_eq]
    simp only [Rnd.ex_tick, Rnd.ex_ret, bdec_eq_false]
  rw [e1, hlaw.prob]
  have hp := decBlock_within hl S A hF hτ
  have hc := P_add_compl (law (gS l) (alS l) (Depth.kk l + 1) (basesT hl _ S) A)
    {ω | ‖decBlock hl (genD hl (gS l) (Depth.kk l + 1) S A ω) - A‖ ≤ 2⁻¹ ^ 10 / 4}
  have e2 : {ω : Om (shp l) (Depth.kk l + 1) | ¬ RootOK hl F S A ω} =
      {ω | ‖decBlock hl (genD hl (gS l) (Depth.kk l + 1) S A ω) - A‖ ≤ 2⁻¹ ^ 10 / 4}ᶜ := by
    ext ω; simp [RootOK]
  rw [e2]
  linarith

lemma rootLoop_fail {S : STree F (Depth.kk l + 1)} {A : Mat (shp l) (Depth.kk l + 1)} {τ : ℕ}
    (hF : Fixed (alS l) (aS l) (Depth.kk l + 1) (basesT hl _ S) A)
    (hτ : LeafTau (alS l) (2 * lamS l 0) (Depth.kk l + 1) (basesT hl _ S) A)
    (hD : DyL (gS l) τ (Depth.kk l + 1) (basesT hl _ S) A) (m : ℕ) :
    Rnd.prob (rootLoop hl F ac m S A) (fun o => o = none) ≤ (1 / 2) ^ m :=
  Rnd.prob_retry_none _ _ (attempt_reject hl F ac hF hτ hD) m

/-- **The expected cost of local re-rounding** is at most twice the bound on one attempt. -/
lemma rootLoop_ecost {S : STree F (Depth.kk l + 1)} {A : Mat (shp l) (Depth.kk l + 1)} {τ : ℕ}
    (hF : Fixed (alS l) (aS l) (Depth.kk l + 1) (basesT hl _ S) A)
    (hτ : LeafTau (alS l) (2 * lamS l 0) (Depth.kk l + 1) (basesT hl _ S) A)
    (hD : DyL (gS l) τ (Depth.kk l + 1) (basesT hl _ S) A) {Bac : ℝ}
    (hac : ∀ ω, (ac S A ω : ℝ) ≤ Bac) (m : ℕ) :
    Rnd.ecost (rootLoop hl F ac m S A) ≤
      2 * ((leaves l (Depth.kk l + 1) * Fintype.card (LQ (shp l)) : ℕ) * (τ : ℝ) + Bac) := by
  refine (Rnd.ecost_retry _ _ (attempt_reject hl F ac hF hτ hD) m).trans ?_
  have h1 : Rnd.ecost (attempt hl F ac S A) ≤
      (leaves l (Depth.kk l + 1) * Fintype.card (LQ (shp l)) : ℕ) * (τ : ℝ) + Bac := by
    unfold attempt
    rw [Rnd.ecost_bind]
    have h2 := ecost_drawOm (gS l) τ (Depth.kk l + 1) _ A hD
    have h3 : Rnd.ex (drawOm (gS l) (Depth.kk l + 1) (basesT hl _ S) A)
        (fun ω => Rnd.ecost (Rnd.tick (ac S A ω) (Rnd.ret ω))) ≤ Bac := by
      refine Rnd.ex_le_of_outs _ fun ω _ => ?_
      simp only [Rnd.ecost_tick, Rnd.ecost_ret, add_zero]
      exact hac ω
    linarith
  linarith

end Root

/-! ### One stage and the `P` stages -/

section Stages

variable {l : ℕ} (hl : 4095 ≤ l) (F : SeedFamily l)
  (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ)
  (ac : STree F (Depth.kk l + 1) → Mat (shp l) (Depth.kk l + 1) → Om (shp l) (Depth.kk l + 1) → ℕ)
  (rc : Mat (shp l) (Depth.kk l + 1) → FDesc F (Depth.kk l + 1) → ℕ)

/-- **One stage**: the basis search, then local re-rounding until the root test passes; the
returned description is generated from the accepted tree and leaf draw (`Round.genD`). -/
noncomputable def stage (m : ℕ) (A : Mat (shp l) (Depth.kk l + 1)) :
    Rnd (Option (FDesc F (Depth.kk l + 1))) :=
  Rnd.bind (search hl F tc m (Depth.kk l + 1) A) fun o => match o with
  | none => Rnd.ret none
  | some S => Rnd.bind (rootLoop hl F ac m S A) fun o' => match o' with
    | none => Rnd.ret none
    | some ω => Rnd.ret (some (genD hl (gS l) (Depth.kk l + 1) S A ω))

/-- The next residual target `2 (A − B)` (Eq. (249)) for the actual block `B` of `x`. -/
noncomputable def nextT (A : Mat (shp l) (Depth.kk l + 1)) (x : FDesc F (Depth.kk l + 1)) :
    Mat (shp l) (Depth.kk l + 1) :=
  (2 : ℂ) • (A - decBlock hl x)

/-- **The `P` stages**: each target is the residual of the actual block of the previous accepted
description; the residual update is charged `rc A x`. -/
noncomputable def stages (m : ℕ) : (P : ℕ) → Mat (shp l) (Depth.kk l + 1) →
    Rnd (Option (List (FDesc F (Depth.kk l + 1))))
  | 0, _ => Rnd.ret (some [])
  | P + 1, A => Rnd.bind (stage hl F tc ac m A) fun o => match o with
    | none => Rnd.ret none
    | some x => Rnd.tick (rc A x) (Rnd.bind (stages m P (nextT hl F A x)) fun r =>
        Rnd.ret (r.map (x :: ·)))

/-- The root tests along the residual chain started at `A`. -/
def ChainOK : Mat (shp l) (Depth.kk l + 1) → List (FDesc F (Depth.kk l + 1)) → Prop
  | _, [] => True
  | A, x :: xs => ‖decBlock hl x - A‖ ≤ 2⁻¹ ^ 10 / 4 ∧ ChainOK (nextT hl F A x) xs

variable (m : ℕ)

/-- **Every description returned by a stage passes the exact root test.** -/
lemma outs_stage {A : Mat (shp l) (Depth.kk l + 1)} {x : FDesc F (Depth.kk l + 1)}
    (hx : Rnd.Outs (stage hl F tc ac m A) (some x)) : ‖decBlock hl x - A‖ ≤ 2⁻¹ ^ 10 / 4 := by
  simp only [stage] at hx
  rw [Rnd.outs_bind] at hx
  obtain ⟨o, -, h2⟩ := hx
  cases o with
  | none => simp at h2
  | some S =>
    simp only at h2
    rw [Rnd.outs_bind] at h2
    obtain ⟨o', ho', h3⟩ := h2
    cases o' with
    | none => simp at h3
    | some ω =>
      simp only [Rnd.outs_ret, Option.some.injEq] at h3
      subst h3
      have := (Rnd.outs_retry_some _ _ m ω ho').2
      rw [bdec_eq_true] at this
      exact this

/-- **Every returned list passes the root tests along the residual chain**, and has `P`
entries. -/
theorem outs_stages : ∀ (P : ℕ) (A : Mat (shp l) (Depth.kk l + 1))
    (xs : List (FDesc F (Depth.kk l + 1))),
    Rnd.Outs (stages hl F tc ac rc m P A) (some xs) → xs.length = P ∧ ChainOK hl F A xs
  | 0, A, xs, h => by
    simp only [stages, Rnd.outs_ret, Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial⟩
  | P + 1, A, xs, h => by
    simp only [stages] at h
    rw [Rnd.outs_bind] at h
    obtain ⟨o, ho, h2⟩ := h
    cases o with
    | none => simp at h2
    | some x =>
      simp only [Rnd.outs_tick] at h2
      rw [Rnd.outs_bind] at h2
      obtain ⟨r, hr, h3⟩ := h2
      rw [Rnd.outs_ret] at h3
      cases r with
      | none => simp at h3
      | some ys =>
        simp only [Option.map_some, Option.some.injEq] at h3
        subst h3
        obtain ⟨hlen, hch⟩ := outs_stages P _ ys hr
        exact ⟨by simp [hlen], outs_stage hl F tc ac m ho, hch⟩

/-- **The root targets within the envelopes**: the targets of the stages have norm at most `c`
and their dyadic sizes are controlled by an invariant `Adm`. A stage fails with probability at
most `(nodes + 1) 2^{−m}`. -/
theorem stage_fail (hP : SeedProb F hl) (τ : ℕ) (A : Mat (shp l) (Depth.kk l + 1))
    (hA : ‖A‖ ≤ 2⁻¹ ^ 10)
    (hD : ∀ S : STree F (Depth.kk l + 1),
      Fixed (alS l) (aS l) (Depth.kk l + 1) (basesT hl _ S) A →
      DyL (gS l) τ (Depth.kk l + 1) (basesT hl _ S) A) :
    Rnd.prob (stage hl F tc ac m A) (fun o => o = none) ≤
      (nodes l (Depth.kk l + 1) + 1 : ℕ) * (1 / 2) ^ m := by
  classical
  have hτ : tau ((shp l).dim (Depth.kk l + 1)) A ≤ tauS l (Depth.kk l + 1) := by
    refine (tau_le_opNorm A).trans (hA.trans ?_)
    unfold tauS
    rw [Nat.sub_self, pow_zero, one_mul, lamS_root]
  have hA' : ‖A‖ ≤ aS l (Depth.kk l + 1) := by rw [aS_root]; exact hA
  simp only [stage]
  have hpos : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  refine (Rnd.prob_bind_le _ _ _ (fun o => o = none) hpos
    (search_fail hl F tc m hP (Depth.kk l + 1) le_rfl A hA' hτ) ?_).trans (le_of_eq ?_)
  · intro o ho hne
    cases o with
    | none => exact absurd rfl hne
    | some S =>
      simp only
      obtain ⟨hFx, hLT⟩ := search_sound hl F tc m _ A S hA' hτ ho
      have hLT' := LeafTau.mono (tauS_zero_le hl) hLT
      refine (Rnd.prob_bind_le _ _ _ (fun o => o = none) (le_refl (0 : ℝ))
        (rootLoop_fail hl F ac hFx hLT' (hD S hFx) m) ?_).trans (by simp)
      intro o' _ hne'
      cases o' with
      | none => exact absurd rfl hne'
      | some ω =>
        simp only
        rw [Rnd.prob_eq_zero_of]
        intro a ha
        rw [Rnd.outs_ret] at ha
        subst ha
        simp
  · push_cast
    ring

/-- **The expected cost of one stage**: the search bound plus twice the bound on one attempt. -/
theorem stage_ecost (hP : SeedProb F hl) (Adm : ∀ h, Mat (shp l) h → Prop)
    (hAenv : ∀ h A, Adm h A → ‖A‖ ≤ aS l h ∧ tau ((shp l).dim h) A ≤ tauS l h)
    (hAch : ∀ h (A : Mat (shp l) (h + 1)) (sd : SeedPair F h), Adm (h + 1) A →
      NodeOK hl F A sd → ∀ c, Adm h (tgt (alS l) (nodeT hl sd) A c))
    (T : ℕ → ℝ) (hT0 : ∀ h, 0 ≤ T h)
    (hT : ∀ h (A : Mat (shp l) (h + 1)) (sd : SeedPair F h), Adm (h + 1) A → (tc h A sd : ℝ) ≤ T h)
    (τ : ℕ) (Bac : ℝ) (A : Mat (shp l) (Depth.kk l + 1)) (hA : Adm (Depth.kk l + 1) A)
    (hD : ∀ S : STree F (Depth.kk l + 1),
      Fixed (alS l) (aS l) (Depth.kk l + 1) (basesT hl _ S) A →
      DyL (gS l) τ (Depth.kk l + 1) (basesT hl _ S) A)
    (hBac0 : 0 ≤ Bac) (hac : ∀ S : STree F (Depth.kk l + 1),
      Fixed (alS l) (aS l) (Depth.kk l + 1) (basesT hl _ S) A →
      ∀ ω, (ac S A ω : ℝ) ≤ Bac) :
    Rnd.ecost (stage hl F tc ac m A) ≤ searchB l F.r T (Depth.kk l + 1) +
      2 * ((leaves l (Depth.kk l + 1) * Fintype.card (LQ (shp l)) : ℕ) * (τ : ℝ) + Bac) := by
  classical
  obtain ⟨hAn, hAτ⟩ := hAenv _ A hA
  simp only [stage]
  rw [Rnd.ecost_bind]
  have h1 := search_ecost hl F tc m hP Adm hAenv hAch T hT0 hT (Depth.kk l + 1) le_rfl A hA
  have hL0 : (0 : ℝ) ≤ (leaves l (Depth.kk l + 1) * Fintype.card (LQ (shp l)) : ℕ) * (τ : ℝ) := by
    positivity
  have h2 : Rnd.ex (search hl F tc m (Depth.kk l + 1) A) (fun o => Rnd.ecost (match o with
      | none => Rnd.ret none
      | some S => Rnd.bind (rootLoop hl F ac m S A) fun o' => match o' with
        | none => Rnd.ret none
        | some ω => Rnd.ret (some (genD hl (gS l) (Depth.kk l + 1) S A ω)))) ≤
      2 * ((leaves l (Depth.kk l + 1) * Fintype.card (LQ (shp l)) : ℕ) * (τ : ℝ) + Bac) := by
    refine Rnd.ex_le_of_outs _ fun o ho => ?_
    cases o with
    | none => simp only [Rnd.ecost_ret]; linarith
    | some S =>
      simp only
      obtain ⟨hFx, hLT⟩ := search_sound hl F tc m _ A S hAn hAτ ho
      have hLT' := LeafTau.mono (tauS_zero_le hl) hLT
      rw [Rnd.ecost_bind]
      have h3 : Rnd.ex (rootLoop hl F ac m S A) (fun o' => Rnd.ecost (match o' with
          | none => Rnd.ret none
          | some ω => Rnd.ret (some (genD hl (gS l) (Depth.kk l + 1) S A ω)))) ≤ 0 := by
        refine Rnd.ex_le_of_outs _ fun o' _ => ?_
        cases o' <;> simp
      have h4 := rootLoop_ecost hl F ac hFx hLT' (hD S hFx) (hac S hFx) m
      linarith
  linarith

end Stages

end Algo

end Graded
