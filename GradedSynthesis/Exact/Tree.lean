import GradedSynthesis.Exact.Matrix
import GradedSynthesis.Sec5.Tree

/-!
# Exactness and sizes in the sampler's tree (the compiler, "Arithmetic" and "Bit lengths")

For node data `D` of the fixed-error analysis and an admissibility predicate `Adm`, the hypotheses
`SizeHyp` give public sizes: actual blocks at height `k` have exponent `Eb k` and width `Wb k`
(`MatRE`), local remainders of trials at height `k + 1` have `(Er k, Wr k)` whenever the children's
blocks have the sizes of height `k`; the clipping rule keeps sizes; and the children of a trial at a
correction of norm at most `2δ` are admissible. Then, for every sample (of any weight):

* **every actual block** of an admissible target has the public sizes of its height (`blk_mem`);
  the sizes do not depend on the target (a rounded leaf has the sizes of the grid, whatever the
  bit length of its target);
* **every remainder** of every trial, kept or pilot, and its clipped value (`rem_mem`,
  `remW_mem`), and **every correction** (`shiftSeq_mem`, `shift_mem`: one more bit for the
  multiplier `2`);
* **every target** (`TgtOK`, `tgt_tree`): with `TgtHyp` (basis words of public sizes, dyadic
  weights `ς = 2^p/2^q`), a target of exponent `e` and width `w` has child targets of exponent
  `tgtE k e` and width `tgtW k e w` (`tgt_mem`), for the kept trial and for every pilot; so all
  targets of the tree, pilots included, have the sizes of any size functions `TE, TW` that
  follow these rules from the root down.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded.Exact

open Sec5

/-! ### Pilot histories -/

/-- A property of every pilot of a history: the `t`-th pilot, at the correction
`shiftSeq rem H t`, with its samples. -/
def chainAll {m n : Type*} {Tr : Type} [Fintype Tr] (rem : Matrix m n ℂ → Tr → Matrix m n ℂ) (H : ℕ)
    (P : Matrix m n ℂ → Tr → Prop) : (t : ℕ) → Chain Tr t → Prop
  | 0, _ => True
  | t + 1, π => chainAll rem H P t π.1 ∧ P (shiftSeq rem H t π.1) π.2

lemma chainAll_of {m n : Type*} {Tr : Type} [Fintype Tr] (rem : Matrix m n ℂ → Tr → Matrix m n ℂ)
    (H : ℕ) {P : Matrix m n ℂ → Tr → Prop}
    (hP : ∀ (t : ℕ) (π : Chain Tr t) (τ : Tr), P (shiftSeq rem H t π) τ) :
    ∀ (t : ℕ) (π : Chain Tr t), chainAll rem H P t π
  | 0, _ => trivial
  | t + 1, π => ⟨chainAll_of rem H hP t π.1, hP t π.1 π.2⟩

variable {sh : Shape} (D : Data sh) (Adm : ∀ k, Mat sh k → Prop)

/-! ### Blocks, remainders and corrections -/

/-- **Size hypotheses on the node data**, with public sizes by height. -/
structure SizeHyp (L : ℕ) (Eb Wb Er Wr : ℕ → ℕ) : Prop where
  leaf : ∀ A, Adm 0 A → ∀ ω, MatRE (Eb 0) (Wb 0) (rnd D.g A ω)
  node : ∀ k < L, ∀ (A' : Mat sh (k + 1)) (C : Cell sh k → Mat sh k),
    (∀ c, MatRE (Eb k) (Wb k) (C c)) →
      MatRE (Eb (k + 1)) (Wb (k + 1)) ((D.V k A')ᴴ * D.F k (bhat D k C) * D.W k A')
  rem : ∀ k < L, ∀ (A' : Mat sh (k + 1)) (C : Cell sh k → Mat sh k),
    (∀ c, MatRE (Eb k) (Wb k) (C c)) → MatRE (Er k) (Wr k) (remC D k A' C)
  clip_mem : ∀ k (e w : ℕ) (R : Mat sh (k + 1)), MatRE e w R → MatRE e w (D.clp k R)
  clip_le : ∀ k (R : Mat sh (k + 1)), ‖D.clp k R‖ ≤ D.δ (k + 1)
  δ_nonneg : ∀ k, 0 ≤ D.δ (k + 1)
  child : ∀ k < L, ∀ A, Adm (k + 1) A → ∀ S : Mat sh (k + 1), ‖S‖ ≤ 2 * D.δ (k + 1) →
    ∀ c, Adm k (tgtC D k (A + S) c)

variable {D Adm} {L : ℕ} {Eb Wb Er Wr : ℕ → ℕ}

/-- **Every actual block** of every sample of an admissible target has the public sizes. -/
theorem blk_mem (hH : SizeHyp D Adm L Eb Wb Er Wr) :
    ∀ k, k ≤ L → ∀ A, Adm k A → ∀ ω, MatRE (Eb k) (Wb k) (blk D k A ω)
  | 0, _, A, hA, ω => hH.leaf A hA ω
  | k + 1, hk, A, hA, ⟨κ, ω⟩ => by
    rw [blk_succ]
    have hS := norm_shift_le D (hH.δ_nonneg k) (hH.clip_le k) A κ
    exact hH.node k (by omega) _ _ fun c =>
      blk_mem hH k (by omega) _ (hH.child k (by omega) A hA _ hS c) _

/-- **Every local remainder** of a trial at a correction of norm at most `2δ` (kept or pilot). -/
theorem remC_mem (hH : SizeHyp D Adm L Eb Wb Er Wr) {k : ℕ} (hk : k < L) {A : Mat sh (k + 1)}
    (hA : Adm (k + 1) A) {S : Mat sh (k + 1)} (hS : ‖S‖ ≤ 2 * D.δ (k + 1))
    (τ : Cell sh k → Samp sh k) :
    MatRE (Er k) (Wr k) (remC D k (A + S) (fun c => blk D k (tgtC D k (A + S) c) (τ c))) :=
  hH.rem k hk (A + S) _ fun c => blk_mem hH k hk.le _ (hH.child k hk A hA S hS c) (τ c)

/-- **Every clipped remainder** of a trial at a correction of norm at most `2δ`. -/
theorem remW_mem (hH : SizeHyp D Adm L Eb Wb Er Wr) {k : ℕ} (hk : k < L) {A : Mat sh (k + 1)}
    (hA : Adm (k + 1) A) {S : Mat sh (k + 1)} (hS : ‖S‖ ≤ 2 * D.δ (k + 1))
    (τ : Cell sh k → Samp sh k) : MatRE (Er k) (Wr k) (remW D k (blk D k) A S τ) :=
  hH.clip_mem k _ _ _ (remC_mem hH hk hA hS τ)

/-- **The remainder of the kept trial.** -/
theorem rem_mem (hH : SizeHyp D Adm L Eb Wb Er Wr) {k : ℕ} (hk : k < L) {A : Mat sh (k + 1)}
    (hA : Adm (k + 1) A) (κ : PIx sh k) (ω : Cell sh k → Samp sh k) :
    MatRE (Er k) (Wr k) (Sec5.rem D k A κ ω) :=
  remC_mem hH hk hA (norm_shift_le D (hH.δ_nonneg k) (hH.clip_le k) A κ) ω

/-- **Every correction** of the sampler: the multiplier `2` adds one bit. -/
theorem shiftSeq_mem (hH : SizeHyp D Adm L Eb Wb Er Wr) {k : ℕ} (hk : k < L)
    {A : Mat sh (k + 1)} (hA : Adm (k + 1) A) :
    ∀ (t : ℕ) (π : Chain (Cell sh k → Samp sh k) t),
      MatRE (Er k) (Wr k + 1) (shiftSeq (remW D k (blk D k) A) (sh.H k) t π)
  | 0, _ => MatRE.zero
  | t + 1, π => by
    have hS := norm_shiftSeq_le (remW D k (blk D k) A) (sh.H k) (hH.δ_nonneg k)
      (fun S τ => hH.clip_le k _) t π.1
    have h := remW_mem hH hk hA hS π.2
    show MatRE _ _ (-(((gr (sh.H k) t : ℝ) : ℂ) •
      remW D k (blk D k) A (shiftSeq (remW D k (blk D k) A) (sh.H k) t π.1) π.2))
    refine MatRE.neg ?_
    unfold gr
    split_ifs
    · have h2 := h.smul_dyadic 1 0
      have e1 : (((2 : ℝ) ^ 1 / 2 ^ 0 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [e1] at h2
      exact h2
    · have e1 : (((1 : ℝ) : ℂ)) • remW D k (blk D k) A
          (shiftSeq (remW D k (blk D k) A) (sh.H k) t π.1) π.2 =
          remW D k (blk D k) A (shiftSeq (remW D k (blk D k) A) (sh.H k) t π.1) π.2 := by
        rw [Complex.ofReal_one, one_smul]
      rw [e1]
      exact h.mono (Nat.le_succ _)

/-- **The correction of the kept trial.** -/
theorem shift_mem (hH : SizeHyp D Adm L Eb Wb Er Wr) {k : ℕ} (hk : k < L) {A : Mat sh (k + 1)}
    (hA : Adm (k + 1) A) (κ : PIx sh k) : MatRE (Er k) (Wr k + 1) (shift D k A κ) :=
  shiftSeq_mem hH hk hA κ.1 κ.2

/-! ### Targets -/

/-- **Size hypotheses for targets**: basis words of public sizes `(Ev k, Wv k)` (identity when no
words exist), and dyadic weights `ς (k+1) = 2^{p k}/2^{q k}`. -/
structure TgtHyp (D : Data sh) (L : ℕ) (Ev Wv p q : ℕ → ℕ) : Prop where
  V : ∀ k < L, ∀ A' : Mat sh (k + 1), MatRE (Ev k) (Wv k) (D.V k A')
  W : ∀ k < L, ∀ A' : Mat sh (k + 1), MatRE (Ev k) (Wv k) (D.W k A')
  ς : ∀ k < L, D.ς (k + 1) = 2 ^ p k / 2 ^ q k

/-- The exponent of the child targets of a target of exponent `e` at height `k + 1`, for
corrections of exponent `Er k`. -/
def tgtE (Ev Er p : ℕ → ℕ) (k e : ℕ) : ℕ := Ev k + max e (Er k) + Ev k + p k

/-- The width of the child targets of a target of exponent `e` and width `w` at height `k + 1`,
for corrections of exponent `Er k` and width `Wr k + 1`. -/
def tgtW (sh : Shape) (Ev Wv Er Wr q : ℕ → ℕ) (k e w : ℕ) : ℕ :=
  Wv k + (max (w + (max e (Er k) - e)) (Wr k + 1 + (max e (Er k) - Er k)) + 1) + 2 +
    Nat.clog 2 (Fintype.card (Ix sh (k + 1))) + Wv k + 2 +
    Nat.clog 2 (Fintype.card (Ix sh (k + 1))) + q k

variable {Ev Wv p q : ℕ → ℕ}

/-- **One step down**: the child targets of a trial at a correction of the sizes of the compiler. -/
theorem tgtC_mem (hT : TgtHyp D L Ev Wv p q) {k : ℕ} (hk : k < L) {A S : Mat sh (k + 1)}
    {e w : ℕ} (hA : MatRE e w A) (hS : MatRE (Er k) (Wr k + 1) S) (c : Cell sh k) :
    MatRE (tgtE Ev Er p k e) (tgtW sh Ev Wv Er Wr q k e w) (tgtC D k (A + S) c) := by
  have hA' := hA.lift_le (le_max_left e (Er k))
  have hS' := hS.lift_le (le_max_right e (Er k))
  have hC := hA'.add hS'
  have hV := (hT.V k hk (A + S)).mul hC
  have hVW := hV.mul (hT.W k hk (A + S)).conjTranspose
  have hb := blkOf_mem hVW c
  have hd := hb.smul_dyadic (q k) (p k)
  have hς : ((D.ς (k + 1))⁻¹ : ℝ) = 2 ^ q k / 2 ^ p k := by rw [hT.ς k hk, inv_div]
  unfold tgtC
  rw [hς]
  exact hd

/-- **Every target of the tree** (kept trials and pilots) has the sizes `TE, TW` of its height. -/
def TgtOK (D : Data sh) (TE TW : ℕ → ℕ) : (k : ℕ) → Mat sh k → Samp sh k → Prop
  | 0, A, _ => MatRE (TE 0) (TW 0) A
  | k + 1, A, ω => MatRE (TE (k + 1)) (TW (k + 1)) A ∧
      (∀ c, TgtOK D TE TW k (tgt D k A ω.1 c) (ω.2 c)) ∧
      chainAll (remW D k (blk D k) A) (sh.H k)
        (fun S τ => ∀ c, TgtOK D TE TW k (tgtC D k (A + S) c) (τ c)) (ω.1.1 : ℕ) ω.1.2

/-- **The sizes of all targets.** If the size functions `TE, TW` follow the rules from the root
down (`TE k = tgtE k (TE (k+1))`, `tgtW k … ≤ TW k`), then every admissible target of those sizes
has all targets of its subtree, pilots included, of the sizes of their heights. -/
theorem tgt_tree (hH : SizeHyp D Adm L Eb Wb Er Wr) (hT : TgtHyp D L Ev Wv p q)
    {TE TW : ℕ → ℕ} (hE : ∀ k < L, TE k = tgtE Ev Er p k (TE (k + 1)))
    (hW : ∀ k < L, tgtW sh Ev Wv Er Wr q k (TE (k + 1)) (TW (k + 1)) ≤ TW k) :
    ∀ k, k ≤ L → ∀ A, Adm k A → MatRE (TE k) (TW k) A → ∀ ω, TgtOK D TE TW k A ω
  | 0, _, A, _, hA, _ => hA
  | k + 1, hk, A, hAdm, hA, ⟨κ, ω⟩ => by
    have step : ∀ S : Mat sh (k + 1), ‖S‖ ≤ 2 * D.δ (k + 1) →
        MatRE (Er k) (Wr k + 1) S → ∀ (τ : Cell sh k → Samp sh k) (c : Cell sh k),
          TgtOK D TE TW k (tgtC D k (A + S) c) (τ c) := by
      intro S hSn hS τ c
      have hm := tgtC_mem hT (by omega) hA hS c
      rw [← hE k (by omega)] at hm
      exact tgt_tree hH hT hE hW k (by omega) _ (hH.child k (by omega) A hAdm S hSn c)
        (hm.mono (hW k (by omega))) (τ c)
    refine ⟨hA, fun c => ?_, ?_⟩
    · exact step _ (norm_shift_le D (hH.δ_nonneg k) (hH.clip_le k) A κ)
        (shift_mem hH (by omega) hAdm κ) ω c
    · refine chainAll_of _ _ (fun t π τ c => ?_) κ.1 κ.2
      exact step _ (norm_shiftSeq_le (remW D k (blk D k) A) (sh.H k) (hH.δ_nonneg k)
        (fun S τ => hH.clip_le k _) t π) (shiftSeq_mem hH (by omega) hAdm t π) τ c

end Graded.Exact
