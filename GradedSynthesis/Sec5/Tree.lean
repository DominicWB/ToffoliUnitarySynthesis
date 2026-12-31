import GradedSynthesis.Sec5.Blocks
import GradedSynthesis.Prob.Hoeffding
import GradedSynthesis.Prob.Sampler

/-!
# The random program tree: the sampler, actual blocks and finite laws

This file sets up the objects of the fixed-error analysis of the construction with a cubic
amplification step (docs/CUBIC_CONSTRUCTION.md) on a public `Shape`, with the node data as
parameters (`Data`):

* **Leaves** (height `0`): stochastic rounding of the `2b²` real coordinates of the leaf target on
  the common dyadic grid `g` (Section 5.4). A leaf sample is the
  vector of rounding directions; `rnd g A ω` is the rounded matrix, which is *exactly* the clean
  block of the leaf circuit (Section 5.4). The leaf law
  `leafLaw g A` is the product of the coordinate Bernoulli laws.
* **Trials and pilots**: at a node of height `k + 1` with prescribed target `A`, a *trial* at the
  correction `S` uses the candidate `A' = A + S`, the basis words `D.V k A'`, `D.W k A'` of the
  balancing lemma for the candidate, the child targets `T_c = (V A' Wᴴ)_c / ς` (as in Eq. (94)) and
  one independent child sample per ordered cell. Its *local remainder* is `R = Vᴴ (F(B̂) - B̂) W`
  (`remC`), computed from the children's actual blocks, and clipped by the rule `D.clp` at the
  radius `δ`. The sampler of `Prob/Sampler.lean` runs trials at this node: a discarded trial (a
  *pilot*) determines the correction of the next one, `S ← -2 clip_δ(R)` (multiplier `1` for the
  last allowed trial); the kept trial is chosen by fair coins, with at most `sh.H k` pilots.
* **Samples**: `Samp (k+1) = PIx k × (Cell k → Samp k)`: the pilot data `⟨K, pilots⟩` of the kept
  trial (the pilots are complete samples of the children, drawn and then discarded) and one sample
  per ordered cell for the kept trial, drawn *once* (the three appearances of a cell in the
  three-call circuit use the same classical choice).
* **Actual block**: `blk` follows the one-node decomposition (`blk_sub_eq`): on the original data
  the output block of a node is `Vᴴ F(B̂) W` with `B̂ = ς [C_c]` assembled from the kept children's
  actual blocks; `D.F k` is the graded polynomial map of Section 4.2 (Eq. (60)), whose properties
  enter the analysis only through the hypotheses collected in `Sec5/Hyp.lean`.
* **Laws** (`law`): first the pilot data (`wts`, the law `pilLaw` of the sampler), then the kept
  children, independently, from the laws of their targets (`FinLaw.bind`, `FinLaw.pi`). No
  expectation enters the definition of the law, and no sample is rejected.
* **Virtual birth** (`vbirth`): the correction of the kept trial plus its clipped remainder (the
  remainder is omitted when the kept trial is the last allowed one). Its mean is exactly zero
  (`E_vbirth`, the cancellation of `Prob/Sampler.lean`), its norm is at most `3δ`
  (`norm_vbirth_le`), and it equals the birth term `Y_v = (A' - A) + R` of `blk_sub_eq` whenever
  the kept trial is not the last allowed one and `‖R‖ ≤ δ` (`vbirth_eq_birth`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec5

variable (sh : Shape)

/-! ### Leaf rounding -/

/-- Leaf coordinates: an entry and its real (`false`) or imaginary (`true`) part. -/
abbrev LQ := Ix sh 0 × Ix sh 0 × Bool

variable {sh}

/-- Rounded value of `x` on the grid `g`, rounding down (`false`) or up (`true`). -/
noncomputable def rv (g x : ℝ) (up : Bool) : ℝ := ((⌊x / g⌋ : ℝ) + if up then 1 else 0) * g

/-- The real coordinate `q` of a leaf matrix. -/
def coord (A : Mat sh 0) (q : LQ sh) : ℝ :=
  if q.2.2 then (A q.1 q.2.1).im else (A q.1 q.2.1).re

/-- The rounded matrix of a rounding outcome. -/
noncomputable def rnd (g : ℝ) (A : Mat sh 0) (ω : LQ sh → Bool) : Mat sh 0 :=
  Matrix.of fun a a' => ⟨rv g (A a a').re (ω (a, a', false)), rv g (A a a').im (ω (a, a', true))⟩

/-- The leaf law: independent coordinates, rounded up with probability equal to the fractional
part. -/
noncomputable def leafLaw (g : ℝ) (A : Mat sh 0) : FinLaw (LQ sh → Bool) :=
  FinLaw.pi fun q => bern (Int.fract (coord A q / g))

lemma floor_add_fract_mul {g : ℝ} (hg : 0 < g) (x : ℝ) :
    ((⌊x / g⌋ : ℝ) + Int.fract (x / g)) * g = x := by
  rw [Int.floor_add_fract]; field_simp

lemma rv_sub_eq {g : ℝ} (hg : 0 < g) (x : ℝ) (b : Bool) :
    rv g x b - x = ((if b then 1 else 0) - Int.fract (x / g)) * g := by
  have hx := floor_add_fract_mul hg x
  unfold rv
  linear_combination hx

lemma abs_rv_sub_le {g : ℝ} (hg : 0 < g) (x : ℝ) (b : Bool) : |rv g x b - x| ≤ g := by
  rw [rv_sub_eq hg, abs_mul, abs_of_pos hg]
  have h0 := Int.fract_nonneg (x / g)
  have h1 := Int.fract_lt_one (x / g)
  refine mul_le_of_le_one_left hg.le ?_
  have : -1 ≤ (if b then (1 : ℝ) else 0) - Int.fract (x / g) ∧
      (if b then (1 : ℝ) else 0) - Int.fract (x / g) ≤ 1 := by
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> constructor <;> linarith
  exact abs_le.2 this

/-- Rounding is unbiased. -/
lemma bern_E_rv {g : ℝ} (hg : 0 < g) (x : ℝ) : (bern (Int.fract (x / g))).E (rv g x) = x := by
  rw [bern_E (Int.fract_nonneg _) (Int.fract_lt_one _).le]
  have hx := floor_add_fract_mul hg x
  unfold rv
  simp only [Bool.false_eq_true, if_false, if_true, add_zero]
  linear_combination hx

lemma bern_E_rv_sub {g : ℝ} (hg : 0 < g) (x : ℝ) :
    (bern (Int.fract (x / g))).E (fun b => rv g x b - x) = 0 := by
  rw [FinLaw.E_sub', bern_E_rv hg, FinLaw.E_const, sub_self]

/-- The rounded matrix has the target as its mean. -/
lemma leafLaw_mean {g : ℝ} (hg : 0 < g) (A : Mat sh 0) : (leafLaw g A).EM (rnd g A) = A := by
  ext a a'
  rw [FinLaw.EM_apply]
  apply Complex.ext
  · rw [FinLaw.EC_re]
    simp only [rnd, Matrix.of_apply]
    unfold leafLaw
    rw [FinLaw.E_pi_apply (fun q : LQ sh => bern (Int.fract (coord A q / g))) (a, a', false)
      (rv g (A a a').re)]
    simp only [coord, Bool.false_eq_true, if_false]
    exact bern_E_rv hg _
  · rw [FinLaw.EC_im]
    simp only [rnd, Matrix.of_apply]
    unfold leafLaw
    rw [FinLaw.E_pi_apply (fun q : LQ sh => bern (Int.fract (coord A q / g))) (a, a', true)
      (rv g (A a a').im)]
    simp only [coord, if_true]
    exact bern_E_rv hg _

/-! ### Node data and samples -/

variable (sh)

/-- The node data used by the fixed-error analysis: for a node at height `k + 1`, its weight
`ς (k+1) = s/(2D)`, the clipping radius `δ (k+1)`, the graded polynomial map `F k`, the basis
words `V k A'`, `W k A'` of a candidate `A'`, and the clipping rule `clp k` applied to the local
remainder of a trial; and the common leaf grid `g`. The analysis uses only two properties of the
clipping rule (`Hyp.clip_le`, `Hyp.clip_eq`): its values have norm at most `δ`, and it is the
identity on remainders of norm at most `δ/2`. The exact rule (`Graded.clip`) and the trace-power
rule of the compiler (`Graded.tpClip`) are two instances. -/
structure Data where
  ς : ℕ → ℝ
  δ : ℕ → ℝ
  g : ℝ
  F : (k : ℕ) → Mat sh (k + 1) → Mat sh (k + 1)
  V : (k : ℕ) → Mat sh (k + 1) → Mat sh (k + 1)
  W : (k : ℕ) → Mat sh (k + 1) → Mat sh (k + 1)
  clp : (k : ℕ) → Mat sh (k + 1) → Mat sh (k + 1)

/-- All random choices of a subtree of height `k`: at a leaf the rounding directions, at a node
the pilot data of its kept trial and one sample for each ordered cell of the kept trial. -/
abbrev Samp : ℕ → Type
  | 0 => LQ sh → Bool
  | k + 1 => Pil (Cell sh k → Samp k) (sh.H k) × (Cell sh k → Samp k)

/-- `Fintype` instance for samples. -/
@[reducible] noncomputable def Samp.instFintype : (k : ℕ) → Fintype (Samp sh k)
  | 0 => inferInstanceAs (Fintype (LQ sh → Bool))
  | k + 1 =>
    letI := Samp.instFintype k
    inferInstanceAs (Fintype (Pil (Cell sh k → Samp sh k) (sh.H k) × (Cell sh k → Samp sh k)))

noncomputable instance (k : ℕ) : Fintype (Samp sh k) := Samp.instFintype sh k

/-- The pilot data of the kept trial of a node at height `k + 1`: its index `K ≤ sh.H k` and the
`K` discarded trials (each a sample of all the children). -/
abbrev PIx (k : ℕ) := Pil (Cell sh k → Samp sh k) (sh.H k)

variable {sh} (D : Data sh)

/-! ### One trial -/

/-- The child targets of a candidate `A'`: `T_c = (V A' Wᴴ)_c / ς` (as in Eq. (94)). -/
noncomputable def tgtC (k : ℕ) (A' : Mat sh (k + 1)) (c : Cell sh k) : Mat sh k :=
  (((D.ς (k + 1))⁻¹ : ℝ) : ℂ) • blkOf (D.V k A' * A' * (D.W k A')ᴴ) c

/-- The assembled sweep input `B̂ = ς [C_c]`. -/
noncomputable def bhat (k : ℕ) (C : Cell sh k → Mat sh k) : Mat sh (k + 1) :=
  ((D.ς (k + 1) : ℝ) : ℂ) • asm C

/-- The local remainder `R = Vᴴ (F(B̂) - B̂) W` of a trial at the candidate `A'` with children
blocks `C`. -/
noncomputable def remC (k : ℕ) (A' : Mat sh (k + 1)) (C : Cell sh k → Mat sh k) :
    Mat sh (k + 1) :=
  (D.V k A')ᴴ * (D.F k (bhat D k C) - bhat D k C) * D.W k A'

/-- The clipped remainder of the trial at correction `S` with children samples `τ`, for the lower
block function `bk`. -/
noncomputable def remW (k : ℕ) (bk : Mat sh k → Samp sh k → Mat sh k) (A S : Mat sh (k + 1))
    (τ : Cell sh k → Samp sh k) : Mat sh (k + 1) :=
  D.clp k (remC D k (A + S) (fun c => bk (tgtC D k (A + S) c) (τ c)))

/-- The correction of the kept trial with pilot data `κ`, for the lower block function `bk`. -/
noncomputable def shiftW (k : ℕ) (bk : Mat sh k → Samp sh k → Mat sh k) (A : Mat sh (k + 1))
    (κ : PIx sh k) : Mat sh (k + 1) :=
  shiftSeq (remW D k bk A) (sh.H k) κ.1 κ.2

/-! ### The actual blocks -/

/-- **The actual clean block** of the program `ω` for the prescribed target `A`. -/
noncomputable def blk : (k : ℕ) → Mat sh k → Samp sh k → Mat sh k
  | 0, A, ω => rnd D.g A ω
  | k + 1, A, ω =>
    (D.V k (A + shiftW D k (blk k) A ω.1))ᴴ *
      D.F k (bhat D k (fun c => blk k (tgtC D k (A + shiftW D k (blk k) A ω.1) c) (ω.2 c))) *
        D.W k (A + shiftW D k (blk k) A ω.1)

/-- The correction `S` of the kept trial of a node at height `k + 1`. -/
noncomputable def shift (k : ℕ) (A : Mat sh (k + 1)) (κ : PIx sh k) : Mat sh (k + 1) :=
  shiftW D k (blk D k) A κ

/-- The candidate `A' = A + S` of the kept trial. -/
noncomputable def cand (k : ℕ) (A : Mat sh (k + 1)) (κ : PIx sh k) : Mat sh (k + 1) :=
  A + shift D k A κ

/-- The basis-changed candidate `B = V A' Wᴴ`. -/
noncomputable def bmat (k : ℕ) (A : Mat sh (k + 1)) (κ : PIx sh k) : Mat sh (k + 1) :=
  D.V k (cand D k A κ) * cand D k A κ * (D.W k (cand D k A κ))ᴴ

/-- The child targets `T_c = (V A' Wᴴ)_c / ς` of the kept trial (as in Eq. (94)). -/
noncomputable def tgt (k : ℕ) (A : Mat sh (k + 1)) (κ : PIx sh k) (c : Cell sh k) :
    Mat sh k :=
  (((D.ς (k + 1))⁻¹ : ℝ) : ℂ) • blkOf (bmat D k A κ) c

/-- The actual block of a node with given children blocks: `Vᴴ F(B̂) W`. -/
noncomputable def nodeBlk (k : ℕ) (A : Mat sh (k + 1)) (κ : PIx sh k)
    (C : Cell sh k → Mat sh k) : Mat sh (k + 1) :=
  (D.V k (cand D k A κ))ᴴ * D.F k (bhat D k C) * D.W k (cand D k A κ)

lemma blk_succ (k : ℕ) (A : Mat sh (k + 1)) (κ : PIx sh k) (ω : Cell sh k → Samp sh k) :
    blk D (k + 1) A (κ, ω) = nodeBlk D k A κ (fun c => blk D k (tgt D k A κ c) (ω c)) := rfl

lemma tgt_eq (k : ℕ) (A : Mat sh (k + 1)) (κ : PIx sh k) (c : Cell sh k) :
    tgt D k A κ c = tgtC D k (cand D k A κ) c := rfl

/-- The local remainder `R = Vᴴ (F(B̂) - B̂) W` of the kept trial. -/
noncomputable def rem (k : ℕ) (A : Mat sh (k + 1)) (κ : PIx sh k)
    (ω : Cell sh k → Samp sh k) : Mat sh (k + 1) :=
  remC D k (cand D k A κ) (fun c => blk D k (tgt D k A κ c) (ω c))

/-! ### The finite laws -/

/-- The law of the children of a trial at correction `S`, for the lower laws `NL`. -/
noncomputable def kernW (k : ℕ) (NL : Mat sh k → FinLaw (Samp sh k)) (A S : Mat sh (k + 1)) :
    FinLaw (Cell sh k → Samp sh k) :=
  FinLaw.pi fun c => NL (tgtC D k (A + S) c)

/-- **The law of the program** for a prescribed target, defined by recursion on the height:
first the pilot data of the kept trial (the sampler), then its children, independently. -/
noncomputable def law : (k : ℕ) → Mat sh k → FinLaw (Samp sh k)
  | 0, A => leafLaw D.g A
  | k + 1, A => FinLaw.bind (pilLaw (kernW D k (law k) A) (remW D k (blk D k) A) (sh.H k))
      (fun κ => kernW D k (law k) A (shiftW D k (blk D k) A κ))

/-- The law of the children's samples for child targets `T`. -/
noncomputable def kidsLaw (k : ℕ) (T : Cell sh k → Mat sh k) : FinLaw (Cell sh k → Samp sh k) :=
  FinLaw.pi fun c => law D k (T c)

/-- The law of the pilot data of the kept trial. -/
noncomputable def wts (k : ℕ) (A : Mat sh (k + 1)) : FinLaw (PIx sh k) :=
  pilLaw (kernW D k (law D k) A) (remW D k (blk D k) A) (sh.H k)

lemma law_zero (A : Mat sh 0) : law D 0 A = leafLaw D.g A := rfl

lemma law_succ (k : ℕ) (A : Mat sh (k + 1)) :
    law D (k + 1) A = FinLaw.bind (wts D k A) (fun κ => kidsLaw D k (tgt D k A κ)) := rfl

/-! ### Errors and births -/

/-- The input error of a node with pilot data `κ`: `B̂ - B = ς [C_c - T_c]`. -/
noncomputable def inErr (k : ℕ) (A : Mat sh (k + 1)) (κ : PIx sh k)
    (ω : Cell sh k → Samp sh k) : Mat sh (k + 1) :=
  ((D.ς (k + 1) : ℝ) : ℂ) • asm (fun c => blk D k (tgt D k A κ c) (ω c) - tgt D k A κ c)

/-- **Birth terms**: at a leaf the rounding error; at a node of height `k + 1` the term
`Y_v = (A' - A) + Vᴴ (F(B̂) - B̂) W` of `blk_sub_eq`. -/
noncomputable def birth : (k : ℕ) → Mat sh k → Samp sh k → Mat sh k
  | 0, A, ω => rnd D.g A ω - A
  | k + 1, A, ω =>
    (cand D k A ω.1 - A) +
      (D.V k (cand D k A ω.1))ᴴ *
        (D.F k (bhat D k (fun c => blk D k (tgt D k A ω.1 c) (ω.2 c))) -
          bhat D k (fun c => blk D k (tgt D k A ω.1 c) (ω.2 c))) * D.W k (cand D k A ω.1)

lemma birth_succ (k : ℕ) (A : Mat sh (k + 1)) (κ : PIx sh k) (ω : Cell sh k → Samp sh k) :
    birth D (k + 1) A (κ, ω) = shift D k A κ + rem D k A κ ω := by
  show (cand D k A κ - A) + rem D k A κ ω = _
  unfold cand
  rw [add_sub_cancel_left]

variable (sh) in
/-- The kept trial of the root of a subtree sample is not the last allowed one (always true at a
leaf). -/
def FreeS : (h : ℕ) → Samp sh h → Prop
  | 0, _ => True
  | k + 1, ω => (ω.1.1 : ℕ) < sh.H k

/-- **Virtual births**: the correction of the kept trial plus its clipped remainder, the latter
omitted when the kept trial is the last allowed one (zero at a leaf). -/
noncomputable def vbirth : (k : ℕ) → Mat sh k → Samp sh k → Mat sh k
  | 0, _, _ => 0
  | k + 1, A, ω => vterm (remW D k (blk D k) A) (sh.H k) ω

/-- **Cancellation**: the virtual birth is centred given the prescribed target. -/
theorem E_vbirth : ∀ (h : ℕ) (A : Mat sh h), (law D h A).EM (vbirth D h A) = 0
  | 0, A => by
    have : vbirth D 0 A = fun _ => (0 : Mat sh 0) := by funext ω; rfl
    rw [this, FinLaw.EM_const]
  | k + 1, A => EM_vterm (kernW D k (law D k) A) (remW D k (blk D k) A) (sh.H k)

lemma norm_remW_le {k : ℕ} (hc : ∀ R, ‖D.clp k R‖ ≤ D.δ (k + 1))
    (bk : Mat sh k → Samp sh k → Mat sh k) (A S : Mat sh (k + 1)) (τ : Cell sh k → Samp sh k) :
    ‖remW D k bk A S τ‖ ≤ D.δ (k + 1) :=
  hc _

/-- Every correction has norm at most `2δ`. -/
lemma norm_shift_le {k : ℕ} (hδ : 0 ≤ D.δ (k + 1)) (hc : ∀ R, ‖D.clp k R‖ ≤ D.δ (k + 1))
    (A : Mat sh (k + 1)) (κ : PIx sh k) : ‖shift D k A κ‖ ≤ 2 * D.δ (k + 1) :=
  norm_shiftSeq_le (remW D k (blk D k) A) (sh.H k) hδ (norm_remW_le D hc _ A) κ.1 κ.2

/-- Every candidate is `A + 4δ Z` with `‖Z‖ ≤ 1` (indeed with `‖Z‖ ≤ 1/2`). -/
lemma exists_cand_eq' {k : ℕ} (hδ : 0 < D.δ (k + 1)) (hc : ∀ R, ‖D.clp k R‖ ≤ D.δ (k + 1))
    (A : Mat sh (k + 1)) (κ : PIx sh k) :
    ∃ Z : Mat sh (k + 1), ‖Z‖ ≤ 1 ∧ cand D k A κ = A + ((4 * D.δ (k + 1) : ℝ) : ℂ) • Z := by
  have h4 : (0 : ℝ) < 4 * D.δ (k + 1) := by linarith
  refine ⟨(((4 * D.δ (k + 1))⁻¹ : ℝ) : ℂ) • shift D k A κ, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h4),
      inv_mul_le_iff₀ h4, mul_one]
    exact (norm_shift_le D hδ.le hc A κ).trans (by linarith)
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h4.ne', Complex.ofReal_one, one_smul]
    rfl

/-- Every virtual birth has norm at most `3δ`. -/
lemma norm_vbirth_le {k : ℕ} (hδ : 0 ≤ D.δ (k + 1)) (hc : ∀ R, ‖D.clp k R‖ ≤ D.δ (k + 1))
    (A : Mat sh (k + 1)) (ω : Samp sh (k + 1)) : ‖vbirth D (k + 1) A ω‖ ≤ 3 * D.δ (k + 1) :=
  norm_vterm_le (remW D k (blk D k) A) (sh.H k) hδ (norm_remW_le D hc _ A) ω

/-- The virtual birth is the birth term when the kept trial is not the last allowed one and its
remainder is not clipped. -/
lemma vbirth_eq_birth {k : ℕ} (A : Mat sh (k + 1)) (κ : PIx sh k) (ω : Cell sh k → Samp sh k)
    (hK : (κ.1 : ℕ) < sh.H k) (hR : D.clp k (rem D k A κ ω) = rem D k A κ ω) :
    vbirth D (k + 1) A (κ, ω) = birth D (k + 1) A (κ, ω) := by
  rw [birth_succ]
  show shift D k A κ + (if (κ.1 : ℕ) < sh.H k then D.clp k (rem D k A κ ω) else 0) = _
  rw [if_pos hK, hR]

end Graded.Sec5
