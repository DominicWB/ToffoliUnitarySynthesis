import GradedSynthesis.Sec4.LazyRoot

/-!
# Lazy stages and runs

The stages and the run of the compiler with **lazy root attempts** (`Sec4/LazyRoot.lean`), in
continuation form. An attempt is the reader of the program sampler with its words drawn at the
first query of each key, from the **empty cache**: the pilots and descendants of an attempt share
its cache, independent attempts share nothing, and no table or set of keys enters.

* `stgL Y m G`: at most `m` lazy attempts at the target `Y`, stopped at the first one whose
  returned block passes the root test; the continuation gets the accepted record `LRec` (target,
  sample, block, final cache), or `none`, and the total cost of the attempts (`cst ω q` for an
  attempt with sample `ω` and `q` queries).
* `runL m P Y G`: `P` stages, the next target `2 (Y − B / c)` after an accepted block; the
  continuation gets the accepted records, whether every stage returned, and the total cost.
* For every target of norm at most one, if an attempt is rejected with probability at most `1/2`
  and costs at most `A` in expectation:
  - **`runL_fail`**: the run fails to return with probability at most `P 2^{−m}`;
  - **`runL_cost`**: its expected cost is at most `P · 2A`;
  - **`runL_supp`**: every outcome (of positive weight) is a chain of good records (`GoodL`): each
    target is a contraction, each record is accepted on its target and satisfies the property
    `Good` that holds on every outcome of a lazy attempt (`LAll`), each target is the residual
    of the previous record; it has at most `P` records, and exactly `P` if the run returned.

The construction with a cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Compile

open Sec4 Sec4.Sched Sec5 Exec Exec.RT

/-- The caches of the words of a schedule. -/
abbrev LCache (S : Sched) := Cache S.Key (fun v => S.BW v.1 × S.BW v.1)

/-- **An accepted lazy attempt**: the target, the sample, the returned block and the final
cache. -/
structure LRec (S : Sched) where
  Y : Mat S.shape S.L
  ω : Samp S.shape S.L
  B : Mat S.shape S.L
  cache : LCache S

/-- The next target after an accepted block. -/
noncomputable def nxtL (S : Sched) (c : ℝ) (Y B : Mat S.shape S.L) : Mat S.shape S.L :=
  (((2 / c : ℝ)) : ℂ) • (((c : ℝ) : ℂ) • Y - B)

section LazyStages

variable (S : Sched) {c : ℝ} (wt : S.WordTests c) (σf : S.SigmaF)
  (accM : Mat S.shape S.L → Prop) [DecidablePred accM] (cst : Samp S.shape S.L → ℕ → ℝ)

/-- **A stage of at most `m` lazy attempts** at the target `Y`, each from the empty cache. -/
noncomputable def stgL (Y : Mat S.shape S.L) : ℕ → (Option (LRec S) → ℝ → ℝ) → ℝ
  | 0, G => G none 0
  | m + 1, G => S.lzE wt σf (((c : ℝ) : ℂ) • Y) fun x c' q =>
      if accM (x.2 - ((c : ℝ) : ℂ) • Y) then G (some ⟨Y, x.1, x.2, c'⟩) (cst x.1 q)
      else stgL Y m fun r t => G r (cst x.1 q + t)

/-- **A lazy run** of `P` stages from the target `Y`. -/
noncomputable def runL (m : ℕ) : ℕ → Mat S.shape S.L → (List (LRec S) → Bool → ℝ → ℝ) → ℝ
  | 0, _, G => G [] true 0
  | P + 1, Y, G => stgL S wt σf accM cst Y m fun r t =>
      match r with
      | none => G [] false t
      | some R => runL m P (nxtL S c R.Y R.B) fun l ok t' => G (R :: l) ok (t + t')

variable {S wt σf accM cst}

/-! ### Linearity and monotonicity -/

lemma lzE_add (A : Mat S.shape S.L) (G₁ G₂ : Samp S.shape S.L × Mat S.shape S.L → LCache S → ℕ → ℝ) :
    S.lzE wt σf A (fun x c' q => G₁ x c' q + G₂ x c' q) = S.lzE wt σf A G₁ + S.lzE wt σf A G₂ := by
  unfold lzE; exact lazyE_add _ _ _ _ _

lemma lzE_const (A : Mat S.shape S.L) (b : ℝ) : S.lzE wt σf A (fun _ _ _ => b) = b := by
  unfold lzE; exact lazyE_const _ _ _ _

lemma lzE_const_mul (A : Mat S.shape S.L) (b : ℝ)
    (G : Samp S.shape S.L × Mat S.shape S.L → LCache S → ℕ → ℝ) :
    S.lzE wt σf A (fun x c' q => b * G x c' q) = b * S.lzE wt σf A G := by
  unfold lzE; exact lazyE_const_mul _ _ _ _ _

lemma lzE_mono (A : Mat S.shape S.L) {G₁ G₂ : Samp S.shape S.L × Mat S.shape S.L → LCache S → ℕ → ℝ}
    (h : ∀ x c' q, G₁ x c' q ≤ G₂ x c' q) : S.lzE wt σf A G₁ ≤ S.lzE wt σf A G₂ := by
  unfold lzE; exact lazyE_mono _ _ _ h

theorem stgL_add (Y : Mat S.shape S.L) :
    ∀ (m : ℕ) (G₁ G₂ : Option (LRec S) → ℝ → ℝ),
      stgL S wt σf accM cst Y m (fun r t => G₁ r t + G₂ r t) =
        stgL S wt σf accM cst Y m G₁ + stgL S wt σf accM cst Y m G₂
  | 0, G₁, G₂ => rfl
  | m + 1, G₁, G₂ => by
    simp only [stgL]
    rw [← lzE_add]
    congr 1; funext x c' q
    rw [stgL_add Y m]
    split_ifs <;> rfl

theorem stgL_const (Y : Mat S.shape S.L) : ∀ (m : ℕ) (b : ℝ),
    stgL S wt σf accM cst Y m (fun _ _ => b) = b
  | 0, b => rfl
  | m + 1, b => by
    simp only [stgL]
    calc S.lzE wt σf (((c : ℝ) : ℂ) • Y) (fun x c' q => if accM (x.2 - ((c : ℝ) : ℂ) • Y) then b
          else stgL S wt σf accM cst Y m (fun _ _ => b)) =
        S.lzE wt σf (((c : ℝ) : ℂ) • Y) (fun _ _ _ => b) := by
          congr 1; funext x c' q; rw [stgL_const Y m b]; split_ifs <;> rfl
      _ = b := lzE_const _ b

lemma stgL_add_const (Y : Mat S.shape S.L) (m : ℕ) (b : ℝ) (G : Option (LRec S) → ℝ → ℝ) :
    stgL S wt σf accM cst Y m (fun r t => b + G r t) = b + stgL S wt σf accM cst Y m G := by
  rw [stgL_add Y m (fun _ _ => b) G, stgL_const]

/-- **Monotonicity on the reachable outcomes of a stage**: only `none` and accepted records on
the stage's target are passed to the continuation. -/
theorem stgL_mono (Y : Mat S.shape S.L) :
    ∀ (m : ℕ) {G₁ G₂ : Option (LRec S) → ℝ → ℝ}, (∀ t, G₁ none t ≤ G₂ none t) →
      (∀ (R : LRec S) t, R.Y = Y → accM (R.B - ((c : ℝ) : ℂ) • Y) → G₁ (some R) t ≤ G₂ (some R) t) →
      stgL S wt σf accM cst Y m G₁ ≤ stgL S wt σf accM cst Y m G₂
  | 0, G₁, G₂, h0, _ => h0 0
  | m + 1, G₁, G₂, h0, h1 => by
    simp only [stgL]
    refine lzE_mono _ fun x c' q => ?_
    split_ifs with hacc
    · exact h1 _ _ rfl hacc
    · exact stgL_mono Y m (fun t => h0 _) (fun R t hR hacc => h1 R _ hR hacc)

theorem runL_add_const (m : ℕ) : ∀ (P : ℕ) (Y : Mat S.shape S.L) (b : ℝ)
    (G : List (LRec S) → Bool → ℝ → ℝ),
    runL S wt σf accM cst m P Y (fun l ok t => b + G l ok t) = b + runL S wt σf accM cst m P Y G
  | 0, Y, b, G => rfl
  | P + 1, Y, b, G => by
    simp only [runL]
    rw [← stgL_add_const]
    congr 1; funext r t
    cases r with
    | none => rfl
    | some R =>
      simp only
      rw [← runL_add_const m P _ b]

theorem stgL_const_mul (Y : Mat S.shape S.L) :
    ∀ (m : ℕ) (b : ℝ) (G : Option (LRec S) → ℝ → ℝ),
      stgL S wt σf accM cst Y m (fun r t => b * G r t) = b * stgL S wt σf accM cst Y m G
  | 0, b, G => rfl
  | m + 1, b, G => by
    simp only [stgL]
    rw [← lzE_const_mul]
    congr 1; funext x c' q
    rw [stgL_const_mul Y m b]
    split_ifs <;> rfl

theorem runL_add (m : ℕ) : ∀ (P : ℕ) (Y : Mat S.shape S.L) (G₁ G₂ : List (LRec S) → Bool → ℝ → ℝ),
    runL S wt σf accM cst m P Y (fun l ok t => G₁ l ok t + G₂ l ok t) =
      runL S wt σf accM cst m P Y G₁ + runL S wt σf accM cst m P Y G₂
  | 0, Y, G₁, G₂ => rfl
  | P + 1, Y, G₁, G₂ => by
    simp only [runL]
    rw [← stgL_add]
    congr 1; funext r t
    cases r with
    | none => rfl
    | some R =>
      simp only
      rw [← runL_add m P]

theorem runL_const_mul (m : ℕ) : ∀ (P : ℕ) (Y : Mat S.shape S.L) (b : ℝ)
    (G : List (LRec S) → Bool → ℝ → ℝ),
    runL S wt σf accM cst m P Y (fun l ok t => b * G l ok t) = b * runL S wt σf accM cst m P Y G
  | 0, Y, b, G => rfl
  | P + 1, Y, b, G => by
    simp only [runL]
    rw [← stgL_const_mul]
    congr 1; funext r t
    cases r with
    | none => rfl
    | some R =>
      simp only
      rw [← runL_const_mul m P _ b]

theorem runL_const (m : ℕ) : ∀ (P : ℕ) (Y : Mat S.shape S.L) (b : ℝ),
    runL S wt σf accM cst m P Y (fun _ _ _ => b) = b
  | 0, Y, b => rfl
  | P + 1, Y, b => by
    simp only [runL]
    rw [show (fun r t => match r with
        | none => b
        | some R => runL S wt σf accM cst m P (nxtL S c R.Y R.B) fun _ _ _ => b) =
      fun (_ : Option (LRec S)) (_ : ℝ) => b from by
        funext r t; cases r with
        | none => rfl
        | some R => exact runL_const m P _ b]
    exact stgL_const Y m b

theorem runL_mono (m : ℕ) : ∀ (P : ℕ) (Y : Mat S.shape S.L) {G₁ G₂ : List (LRec S) → Bool → ℝ → ℝ},
    (∀ l ok t, G₁ l ok t ≤ G₂ l ok t) →
    runL S wt σf accM cst m P Y G₁ ≤ runL S wt σf accM cst m P Y G₂
  | 0, Y, G₁, G₂, h => h _ _ _
  | P + 1, Y, G₁, G₂, h => by
    simp only [runL]
    refine stgL_mono Y m (fun t => h _ _ _) (fun R t _ _ => ?_)
    exact runL_mono m P _ fun l ok t' => h _ _ _

/-! ### The analysis of a run -/

variable (hc : 0 < c)
  (hsound : ∀ Y B : Mat S.shape S.L, accM (B - ((c : ℝ) : ℂ) • Y) → ‖B - ((c : ℝ) : ℂ) • Y‖ ≤ c / 4)

omit [DecidablePred accM] in
include hc hsound in
/-- The residual of an accepted block on a contraction is a contraction. -/
lemma norm_nxtL_le {Y B : Mat S.shape S.L} (hacc : accM (B - ((c : ℝ) : ℂ) • Y)) :
    ‖nxtL S c Y B‖ ≤ 1 := by
  have hb := hsound Y B hacc
  have h2 : ‖((2 / c : ℝ) : ℂ)‖ = 2 / c := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  unfold nxtL
  rw [norm_smul, h2, norm_sub_rev]
  calc 2 / c * ‖B - ((c : ℝ) : ℂ) • Y‖ ≤ 2 / c * (c / 4) := by gcongr
    _ = 1 / 2 := by field_simp; ring
    _ ≤ 1 := by norm_num

variable (hrej : ∀ Y : Mat S.shape S.L, ‖Y‖ ≤ 1 →
  S.lzE wt σf (((c : ℝ) : ℂ) • Y) (fun x _ _ => if accM (x.2 - ((c : ℝ) : ℂ) • Y) then 0 else 1) ≤
    1 / 2)

include hrej in
/-- **A stage fails with probability at most `2^{−m}`.** -/
theorem stgL_fail {Y : Mat S.shape S.L} (hY : ‖Y‖ ≤ 1) : ∀ m : ℕ,
    stgL S wt σf accM cst Y m (fun r _ => if r.isNone then 1 else 0) ≤ (1 / 2) ^ m
  | 0 => by simp [stgL]
  | m + 1 => by
    simp only [stgL]
    have ih := stgL_fail hY m
    have h1 : S.lzE wt σf (((c : ℝ) : ℂ) • Y) (fun x c' q =>
        if accM (x.2 - ((c : ℝ) : ℂ) • Y) then
          (if (some (⟨Y, x.1, x.2, c'⟩ : LRec S)).isNone then (1 : ℝ) else 0)
        else stgL S wt σf accM cst Y m (fun r _ => if r.isNone then 1 else 0)) ≤
        S.lzE wt σf (((c : ℝ) : ℂ) • Y) (fun x _ _ =>
          (1 / 2) ^ m * (if accM (x.2 - ((c : ℝ) : ℂ) • Y) then 0 else 1)) := by
      refine lzE_mono _ fun x c' q => ?_
      by_cases hacc : accM (x.2 - ((c : ℝ) : ℂ) • Y)
      · rw [if_pos hacc, if_pos hacc]; simp
      · rw [if_neg hacc, if_neg hacc, mul_one]; exact ih
    refine h1.trans ?_
    rw [lzE_const_mul, pow_succ]
    have := hrej Y hY
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
    exact mul_le_mul_of_nonneg_left this h0

include hc hsound hrej in
/-- **A lazy run fails to return with probability at most `P 2^{−m}`.** -/
theorem runL_fail (m : ℕ) : ∀ (P : ℕ) {Y : Mat S.shape S.L}, ‖Y‖ ≤ 1 →
    runL S wt σf accM cst m P Y (fun _ ok _ => if ok then 0 else 1) ≤ P * (1 / 2) ^ m
  | 0, Y, _ => by simp [runL]
  | P + 1, Y, hY => by
    simp only [runL]
    have h1 : stgL S wt σf accM cst Y m (fun r t => match r with
        | none => if false = true then (0 : ℝ) else 1
        | some R => runL S wt σf accM cst m P (nxtL S c R.Y R.B) fun l ok t' =>
            if ok then 0 else 1) ≤
        stgL S wt σf accM cst Y m (fun r _ => P * (1 / 2) ^ m + if r.isNone then 1 else 0) := by
      refine stgL_mono Y m (fun t => by simp) (fun R t hR hacc => ?_)
      simp only [Option.isNone_some, Bool.false_eq_true, if_false, add_zero]
      have hY' : ‖nxtL S c R.Y R.B‖ ≤ 1 := by
        rw [hR]; exact norm_nxtL_le hc hsound hacc
      exact runL_fail m P hY'
    refine h1.trans ?_
    rw [stgL_add_const]
    have := stgL_fail hrej hY (cst := cst) m
    push_cast
    linarith

variable {A : ℝ}
  (hcost : ∀ Y : Mat S.shape S.L, ‖Y‖ ≤ 1 → S.lzE wt σf (((c : ℝ) : ℂ) • Y) (fun x _ q => cst x.1 q) ≤ A)

include hrej hcost in
/-- **A stage costs at most `2A` in expectation.** -/
theorem stgL_cost (hA : 0 ≤ A) {Y : Mat S.shape S.L} (hY : ‖Y‖ ≤ 1) : ∀ m : ℕ,
    stgL S wt σf accM cst Y m (fun _ t => t) ≤ 2 * A
  | 0 => by simp [stgL]; linarith
  | m + 1 => by
    simp only [stgL]
    have ih := stgL_cost hA hY m
    have h1 : S.lzE wt σf (((c : ℝ) : ℂ) • Y) (fun x c' q =>
        if accM (x.2 - ((c : ℝ) : ℂ) • Y) then cst x.1 q
        else stgL S wt σf accM cst Y m (fun _ t => cst x.1 q + t)) ≤
        S.lzE wt σf (((c : ℝ) : ℂ) • Y) (fun x _ q => cst x.1 q +
          2 * A * (if accM (x.2 - ((c : ℝ) : ℂ) • Y) then 0 else 1)) := by
      refine lzE_mono _ fun x c' q => ?_
      split_ifs
      · simp
      · rw [stgL_add_const Y m (cst x.1 q) (fun _ t => t)]
        simp only [mul_one]
        linarith
    refine h1.trans ?_
    rw [lzE_add, lzE_const_mul]
    have h2 := hcost Y hY
    have h3 := hrej Y hY
    nlinarith

include hc hsound hrej hcost in
/-- **A lazy run costs at most `P · 2A` in expectation.** -/
theorem runL_cost (hA : 0 ≤ A) (m : ℕ) : ∀ (P : ℕ) {Y : Mat S.shape S.L}, ‖Y‖ ≤ 1 →
    runL S wt σf accM cst m P Y (fun _ _ t => t) ≤ P * (2 * A)
  | 0, Y, _ => by simp [runL]
  | P + 1, Y, hY => by
    simp only [runL]
    have h1 : stgL S wt σf accM cst Y m (fun r t => match r with
        | none => t
        | some R => runL S wt σf accM cst m P (nxtL S c R.Y R.B) fun _ _ t' => t + t') ≤
        stgL S wt σf accM cst Y m (fun _ t => P * (2 * A) + t) := by
      refine stgL_mono Y m (fun t => by simp; positivity) (fun R t hR hacc => ?_)
      simp only
      rw [runL_add_const m P _ t (fun _ _ t' => t')]
      have hY' : ‖nxtL S c R.Y R.B‖ ≤ 1 := by
        rw [hR]; exact norm_nxtL_le hc hsound hacc
      have := runL_cost hA m P hY'
      linarith
    refine h1.trans ?_
    rw [stgL_add_const]
    have := stgL_cost hrej hcost hA hY (m := m)
    push_cast
    linarith

/-! ### The outcomes of a run -/

variable (Good : Mat S.shape S.L → LRec S → Prop)

/-- **A good record** on the target `Y`: on `Y`, accepted, and good. -/
def GoodR (Y : Mat S.shape S.L) (R : LRec S) : Prop :=
  R.Y = Y ∧ accM (R.B - ((c : ℝ) : ℂ) • Y) ∧ Good Y R

/-- **A good chain** of records from the target `Y`: each target a contraction, each record good
on its target, each target the residual of the previous record. -/
def GoodL : Mat S.shape S.L → List (LRec S) → Prop
  | _, [] => True
  | Y, R :: l => ‖Y‖ ≤ 1 ∧ GoodR (c := c) (accM := accM) Good Y R ∧ GoodL (nxtL S c Y R.B) l

variable (hsupp : ∀ Y : Mat S.shape S.L, ‖Y‖ ≤ 1 →
  LAll (S.wordLaw wt σf) ((S.wdata σf c).lawR S.L (((c : ℝ) : ℂ) • Y)) (fun _ => none)
    (fun x c' => Good Y ⟨Y, x.1, x.2, c'⟩))

include hsupp in
/-- **A stage vanishes on a continuation that vanishes on its reachable outcomes**: `none` and
good records. -/
theorem stgL_supp {Y : Mat S.shape S.L} (hY : ‖Y‖ ≤ 1) :
    ∀ (m : ℕ) {G : Option (LRec S) → ℝ → ℝ}, (∀ t, G none t = 0) →
      (∀ (R : LRec S) t, GoodR (c := c) (accM := accM) Good Y R → G (some R) t = 0) →
      stgL S wt σf accM cst Y m G = 0
  | 0, G, h0, _ => h0 0
  | m + 1, G, h0, h1 => by
    simp only [stgL]
    unfold lzE
    refine lazyE_eq_zero _ (LAll.mono _ (fun x c' hx q => ?_) (hsupp Y hY))
    split_ifs with hacc
    · exact h1 _ _ ⟨rfl, hacc, hx⟩
    · exact stgL_supp hY m (fun t => h0 _) (fun R t hR => h1 R _ hR)

include hc hsound hsupp in
/-- **Every outcome of a lazy run is a good chain**, of `P` records if the run returned: the run
vanishes on every continuation that vanishes on the good chains. -/
theorem runL_supp (m : ℕ) : ∀ (P : ℕ) {Y : Mat S.shape S.L}, ‖Y‖ ≤ 1 →
    ∀ {G : List (LRec S) → Bool → ℝ → ℝ},
      (∀ l ok t, GoodL (c := c) (accM := accM) Good Y l → l.length ≤ P →
        (ok = true → l.length = P) → G l ok t = 0) →
      runL S wt σf accM cst m P Y G = 0
  | 0, Y, _, G, h => h [] true 0 trivial le_rfl (fun _ => rfl)
  | P + 1, Y, hY, G, h => by
    simp only [runL]
    refine stgL_supp Good hsupp hY m
      (fun t => h [] false t trivial (Nat.zero_le _) (fun h => by cases h)) (fun R t hR => ?_)
    simp only
    obtain ⟨hRY, hacc, hg⟩ := hR
    have hY' : ‖nxtL S c R.Y R.B‖ ≤ 1 := by
      rw [hRY]; exact norm_nxtL_le hc hsound hacc
    refine runL_supp m P hY' fun l ok t' hl hlen hok =>
      h _ ok _ ⟨hY, ⟨hRY, hacc, hg⟩, ?_⟩ (by simpa using hlen) ?_
    · rw [← hRY]; exact hl
    · intro hok'
      simp [hok hok']

end LazyStages

/-! ### Restarts -/

section Restart

variable {R : Type} (run : (List R → Bool → ℝ → ℝ) → ℝ)

/-- **Up to `n` independent runs**, stopped at the first one that returns; the continuation gets
the returned run's records (or none), whether some run returned, and the total cost of all
runs. -/
noncomputable def restartL : ℕ → (List R → Bool → ℝ → ℝ) → ℝ
  | 0, G => G [] false 0
  | n + 1, G => run fun l ok t =>
      if ok then G l true t else restartL n fun l' ok' t' => G l' ok' (t + t')

variable {run}
  (hadd : ∀ G₁ G₂ : List R → Bool → ℝ → ℝ, run (fun l ok t => G₁ l ok t + G₂ l ok t) = run G₁ + run G₂)
  (hmul : ∀ (b : ℝ) (G : List R → Bool → ℝ → ℝ), run (fun l ok t => b * G l ok t) = b * run G)
  (hconst : ∀ b : ℝ, run (fun _ _ _ => b) = b)
  (hmono : ∀ G₁ G₂ : List R → Bool → ℝ → ℝ, (∀ l ok t, G₁ l ok t ≤ G₂ l ok t) → run G₁ ≤ run G₂)

include hconst in
theorem restartL_const : ∀ (n : ℕ) (b : ℝ), restartL run n (fun _ _ _ => b) = b
  | 0, b => rfl
  | n + 1, b => by
    simp only [restartL]
    rw [show (fun l ok t => if ok = true then b else restartL run n fun _ _ _ => b) =
      fun (_ : List R) (_ : Bool) (_ : ℝ) => b from by
        funext l ok t; rw [restartL_const n b]; split_ifs <;> rfl]
    exact hconst b

include hadd hconst in
theorem restartL_add_const : ∀ (n : ℕ) (b : ℝ) (G : List R → Bool → ℝ → ℝ),
    restartL run n (fun l ok t => b + G l ok t) = b + restartL run n G
  | 0, b, G => rfl
  | n + 1, b, G => by
    simp only [restartL]
    rw [← hconst b, ← hadd, hconst b]
    congr 1; funext l ok t
    rw [restartL_add_const n b]
    split_ifs <;> rfl

include hmono in
theorem restartL_mono : ∀ (n : ℕ) {G₁ G₂ : List R → Bool → ℝ → ℝ},
    (∀ l ok t, G₁ l ok t ≤ G₂ l ok t) → restartL run n G₁ ≤ restartL run n G₂
  | 0, G₁, G₂, h => h _ _ _
  | n + 1, G₁, G₂, h => by
    simp only [restartL]
    refine hmono _ _ fun l ok t => ?_
    split_ifs
    · exact h _ _ _
    · exact restartL_mono n fun l' ok' t' => h _ _ _

include hmul hmono in
/-- **No run returns within `n` runs with probability at most `2^{−n}`**, if a run fails with
probability at most `1/2`. -/
theorem restartL_fail (hf : run (fun _ ok _ => if ok then 0 else 1) ≤ 1 / 2) :
    ∀ n : ℕ, restartL run n (fun _ ok _ => if ok then 0 else 1) ≤ (1 / 2) ^ n
  | 0 => by simp [restartL]
  | n + 1 => by
    simp only [restartL]
    have ih := restartL_fail hf n
    have h1 : run (fun l ok t => if ok = true then (if true = true then (0 : ℝ) else 1)
        else restartL run n fun _ ok' _ => if ok' = true then 0 else 1) ≤
        run (fun _ ok _ => (1 / 2) ^ n * (if ok = true then 0 else 1)) := by
      refine hmono _ _ fun l ok t => ?_
      cases ok with
      | true => simp
      | false => simp only [Bool.false_eq_true, if_false, mul_one]; exact ih
    refine h1.trans ?_
    rw [hmul, pow_succ]
    exact mul_le_mul_of_nonneg_left hf (by positivity)

include hadd hmul hconst hmono in
/-- **The expected total cost of the restarts is at most twice that of one run**, if a run fails
with probability at most `1/2` and costs at most `B` in expectation. -/
theorem restartL_cost (hf : run (fun _ ok _ => if ok then 0 else 1) ≤ 1 / 2) {B : ℝ} (hB : 0 ≤ B)
    (hc : run (fun _ _ t => t) ≤ B) : ∀ n : ℕ, restartL run n (fun _ _ t => t) ≤ 2 * B
  | 0 => by simp [restartL]; linarith
  | n + 1 => by
    simp only [restartL]
    have ih := restartL_cost hf hB hc n
    have h1 : run (fun l ok t => if ok = true then t else restartL run n fun _ _ t' => t + t') ≤
        run (fun _ ok t => t + 2 * B * (if ok = true then 0 else 1)) := by
      refine hmono _ _ fun l ok t => ?_
      split_ifs
      · simp
      · rw [restartL_add_const hadd hconst n t (fun _ _ t' => t')]
        simp only [mul_one]
        linarith
    refine h1.trans ?_
    rw [hadd, hmul]
    nlinarith

/-- **The outcomes of the restarts**: a continuation that vanishes on the returned outcomes of a
run satisfying `Φ`, and on the empty failed outcome, vanishes, if every run vanishes on every
continuation that vanishes on the outcomes satisfying `Φ`. -/
theorem restartL_supp (Φ : List R → Bool → Prop)
    (hs : ∀ G : List R → Bool → ℝ → ℝ, (∀ l ok t, Φ l ok → G l ok t = 0) → run G = 0) :
    ∀ (n : ℕ) {G : List R → Bool → ℝ → ℝ}, (∀ t, G [] false t = 0) →
      (∀ l t, Φ l true → G l true t = 0) → restartL run n G = 0
  | 0, G, h0, _ => h0 0
  | n + 1, G, h0, h1 => by
    simp only [restartL]
    refine hs _ fun l ok t hΦ => ?_
    cases ok with
    | true => simp only [if_true]; exact h1 l t hΦ
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact restartL_supp Φ hs n (fun t' => h0 _) (fun l' t' h => h1 l' _ h)

end Restart

end Graded.Compile
