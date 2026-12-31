import GradedSynthesis.Sec5.LeafSharp
import GradedSynthesis.Prob.NetSharp
import GradedSynthesis.Sec2.Fifth

/-!
# A fixed tree of bases and one independent leaf rounding (Section 5.5)

Heights count from the leaves: a node at height `h + 1` has `R h × R h` ordered cells, each a
matrix at height `h` (`Sec5.Shape`, `Sec5.Ix`, `Sec5.Mat`), and height `0` is the leaf level.

* `Bases sh cb h`: the fixed data of a subtree of height `h`. An internal node at height `h + 1`
  carries its output and input bases `V`, `W` (the manuscript's `Q_L` and `Q_R`), the colouring
  `γ` of its index by `cb h` colour bits used in the four-scale map `Sec2.Gmap` of Eq. (68), and
  one subtree per cell.
* `tgt al nd A c = α⁻¹ (V A W†)_c`: the prescribed target of cell `c` (Eq. (94)), `α = al h`.
* `Om sh h`: the leaf draws of a subtree (rounding directions of every real coordinate of every
  leaf); `law g al h B A`: the independent rounding law on the grid `g` (the product over the
  leaves of `Sec5.leafLaw`).
* `blk g al h B A ω`: **the actual block** of Eq. (104): a leaf block is the rounded target, and an
  internal block is `V† 𝒢(2Â) W` with `Â = α [C_c]` assembled from the actual blocks of the
  cells.
* `lx g al h B A ω`: the leaf contribution `X` (Eq. (109)): `C - A` at a leaf and
  `V† α [X_c] W` at an internal node.
* `Uni h B`: unitary bases at every internal node;
* `Fixed al aH h B A`: unitary bases and the operator envelope `‖A‖ ≤ a` at every internal node;
  `Good g al lamH h B A ω`: `‖X‖ ≤ λ/8` at every internal node.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Round

open Sec5

variable (sh : Shape) (cb : ℕ → ℕ)

/-- The fixed data of an internal node at height `h + 1`: output basis `V`, input basis `W` and the
colouring of its index used by the four-scale map. -/
structure Node (h : ℕ) where
  V : Mat sh (h + 1)
  W : Mat sh (h + 1)
  γ : Ix sh (h + 1) → Sec2.Col (cb h)

/-- The fixed data of a subtree of height `h`. -/
abbrev Bases : ℕ → Type
  | 0 => Unit
  | h + 1 => Node sh cb h × (Cell sh h → Bases h)

/-- The leaf draws of a subtree of height `h`. -/
abbrev Om : ℕ → Type
  | 0 => LQ sh → Bool
  | h + 1 => Cell sh h → Om h

/-- `Fintype` instance for the draws (by recursion on the height). -/
@[reducible] def Om.instFintype : (h : ℕ) → Fintype (Om sh h)
  | 0 => inferInstanceAs (Fintype (LQ sh → Bool))
  | h + 1 =>
    letI := Om.instFintype h
    inferInstanceAs (Fintype (Cell sh h → Om sh h))

instance (h : ℕ) : Fintype (Om sh h) := Om.instFintype sh h

variable {sh cb}

/-- The prescribed target of cell `c`: `α⁻¹ (V A W†)_c` (Eq. (94)). -/
noncomputable def tgt (al : ℕ → ℝ) {h : ℕ} (nd : Node sh cb h) (A : Mat sh (h + 1))
    (c : Cell sh h) : Mat sh h :=
  ((al h : ℂ)⁻¹) • blkOf (nd.V * A * nd.Wᴴ) c

/-- The independent leaf rounding law of a subtree on the grid `g`. -/
noncomputable def law (g : ℝ) (al : ℕ → ℝ) : (h : ℕ) → Bases sh cb h → Mat sh h → FinLaw (Om sh h)
  | 0, _, A => leafLaw g A
  | h + 1, B, A => FinLaw.pi fun c : Cell sh h => law g al h (B.2 c) (tgt al B.1 A c)

/-- **The actual block** (Eq. (104)): the rounded target at a leaf, and `V† 𝒢(2Â) W` with
`Â = α [C_c]` at an internal node. -/
noncomputable def blk (g : ℝ) (al : ℕ → ℝ) :
    (h : ℕ) → Bases sh cb h → Mat sh h → Om sh h → Mat sh h
  | 0, _, A, ω => rnd g A ω
  | h + 1, B, A, ω =>
    (B.1.V)ᴴ * Sec2.Gmap B.1.γ
      ((2 : ℂ) • ((al h : ℂ) • asm fun c => blk g al h (B.2 c) (tgt al B.1 A c) (ω c))) * B.1.W

/-- The leaf contribution (Eq. (109)): `C - A` at a leaf and `V† α [X_c] W` at an internal
node. -/
noncomputable def lx (g : ℝ) (al : ℕ → ℝ) :
    (h : ℕ) → Bases sh cb h → Mat sh h → Om sh h → Mat sh h
  | 0, _, A, ω => rnd g A ω - A
  | h + 1, B, A, ω =>
    (B.1.V)ᴴ * ((al h : ℂ) • asm fun c => lx g al h (B.2 c) (tgt al B.1 A c) (ω c)) * B.1.W

/-- Unitary bases and the operator envelope `‖A‖ ≤ a` at every internal node of the subtree. -/
def Fixed (al aH : ℕ → ℝ) : (h : ℕ) → Bases sh cb h → Mat sh h → Prop
  | 0, _, _ => True
  | h + 1, B, A => B.1.V ∈ unitaryGroup (Ix sh (h + 1)) ℂ ∧ B.1.W ∈ unitaryGroup (Ix sh (h + 1)) ℂ ∧
      ‖A‖ ≤ aH (h + 1) ∧ ∀ c, Fixed al aH h (B.2 c) (tgt al B.1 A c)

/-- The rounding event: `‖X‖ ≤ λ/8` at every internal node of the subtree. -/
def Good (g : ℝ) (al lamH : ℕ → ℝ) : (h : ℕ) → Bases sh cb h → Mat sh h → Om sh h → Prop
  | 0, _, _, _ => True
  | h + 1, B, A, ω => ‖lx g al (h + 1) B A ω‖ ≤ lamH (h + 1) / 8 ∧
      ∀ c, Good g al lamH h (B.2 c) (tgt al B.1 A c) (ω c)

/-- Unitary bases at every internal node. -/
def Uni : (h : ℕ) → Bases sh cb h → Prop
  | 0, _ => True
  | h + 1, B => B.1.V ∈ unitaryGroup (Ix sh (h + 1)) ℂ ∧ B.1.W ∈ unitaryGroup (Ix sh (h + 1)) ℂ ∧
      ∀ c, Uni h (B.2 c)

lemma Fixed.uni {al aH : ℕ → ℝ} : ∀ {h : ℕ} {B : Bases sh cb h} {A : Mat sh h},
    Fixed al aH h B A → Uni h B
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨hV, hW, _, hk⟩ => ⟨hV, hW, fun c => Fixed.uni (hk c)⟩

/-! ### Unitary conjugation -/

lemma norm_conj_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {V W : Matrix n n ℂ}
    (hV : V ∈ unitaryGroup n ℂ) (hW : W ∈ unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    ‖Vᴴ * M * W‖ ≤ ‖M‖ := by
  have h1 : ‖Vᴴ‖ = 1 := by
    rw [← star_eq_conjTranspose]
    exact CStarRing.norm_of_mem_unitary (Unitary.star_mem hV)
  have h2 : ‖W‖ = 1 := CStarRing.norm_of_mem_unitary hW
  calc ‖Vᴴ * M * W‖ ≤ ‖Vᴴ * M‖ * ‖W‖ := norm_mul_le _ _
    _ ≤ ‖Vᴴ‖ * ‖M‖ * ‖W‖ := by gcongr; exact norm_mul_le _ _
    _ = ‖M‖ := by rw [h1, h2, one_mul, mul_one]

lemma unitary_left {n : Type*} [Fintype n] [DecidableEq n] {V : Matrix n n ℂ}
    (hV : V ∈ unitaryGroup n ℂ) : Vᴴ * V = 1 := by
  have := (Matrix.mem_unitaryGroup_iff').1 hV
  rwa [star_eq_conjTranspose] at this

lemma unitary_right {n : Type*} [Fintype n] [DecidableEq n] {V : Matrix n n ℂ}
    (hV : V ∈ unitaryGroup n ℂ) : V * Vᴴ = 1 := by
  have := (Matrix.mem_unitaryGroup_iff).1 hV
  rwa [star_eq_conjTranspose] at this

/-- The prescribed target is the linear assembly of the cell targets: `A = V† α [T_c] W`. -/
lemma conj_asm_tgt (al : ℕ → ℝ) {h : ℕ} (hal : al h ≠ 0) (nd : Node sh cb h)
    (hV : nd.V ∈ unitaryGroup (Ix sh (h + 1)) ℂ) (hW : nd.W ∈ unitaryGroup (Ix sh (h + 1)) ℂ)
    (A : Mat sh (h + 1)) :
    (nd.V)ᴴ * ((al h : ℂ) • asm fun c => tgt al nd A c) * nd.W = A := by
  have hal' : (al h : ℂ) ≠ 0 := by exact_mod_cast hal
  have e : ((al h : ℂ) • asm fun c => tgt al nd A c) = nd.V * A * nd.Wᴴ := by
    unfold tgt
    rw [asm_smul, smul_smul, mul_inv_cancel₀ hal', one_smul, asm_blkOf]
  rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_left hV, Matrix.one_mul,
    Matrix.mul_assoc, unitary_left hW, Matrix.mul_one]

end Round

end Graded
