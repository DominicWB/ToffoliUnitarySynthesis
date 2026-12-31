import GradedSynthesis.Round.Final

/-!
# Existence of an accepted program from a supply of passing bases

`BasesSupply l`: at each internal height `h + 1 ≤ kk l + 1` and for every target, some pair of unitary bases
passes both balancing tests (92)–(93). This is the deterministic consequence of Lemma 5.2 used by
Proposition 3.1 (positive probability gives a passing pair); `Round/Lemma41.lean` derives it from
`BalancingStatement` (`supply_of_balancing`).

* `exists_tree`: for `l ≥ 4095` with `BasesSupply`, each `h ≤ kk l + 1` and target admit a tree of
  unitary bases passing both tests at every node, with colourings that read the group bits.
* `exists_accepted`: for `l ≥ 4095`, **for every target `A` with `‖A‖ ≤ c`, some tree and some leaf draw give an
  actual program whose clean block is within `c/4` of `A`** (the `exists_desc` field of
  Proposition 3.1 on the data index, conditional on `BasesSupply`).
* `gridExp`, `grid_spec`: the grid exponent of the schedule, `g = 2^{-m}` in the window
  `(X/2, X]` with `X = lamS l 0/(64 √b)` (Eq. (133)).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Round

open Prog Logical Sec5 Depth

/-- **A supply of passing bases**: at every internal height `h + 1 ≤ k + 1` and for every
target, a pair of unitary bases passing both balancing tests (92)–(93). -/
def BasesSupply (l : ℕ) : Prop :=
  ∀ h < kk l + 1, ∀ A : Mat (shp l) (h + 1), ∃ V W : Mat (shp l) (h + 1),
    V ∈ unitaryGroup (Ix (shp l) (h + 1)) ℂ ∧ W ∈ unitaryGroup (Ix (shp l) (h + 1)) ℂ ∧
    (∀ c, ‖blkOf (V * A * Wᴴ) c‖ ≤ 16 / Real.sqrt ((shp l).R h) * ‖A‖) ∧
    (∀ c, tau ((shp l).dim h) (blkOf (V * A * Wᴴ) c) ≤
      (1 + 1 / ((l + 1 : ℕ) : ℝ)) / Real.sqrt ((shp l).R h) * tau ((shp l).dim (h + 1)) A)

/-- With `l ≥ 4095` and `BasesSupply`, each `h ≤ kk l + 1` and target admit a passing tree. -/
theorem exists_tree {l : ℕ} (hl : 4095 ≤ l) (hS : BasesSupply l) :
    ∀ h ≤ kk l + 1, ∀ A : Mat (shp l) h, ∃ B : Bases (shp l) (cbS l) h,
      Uni h B ∧ ColOK (grpL hl) h B ∧ Bal (alS l) h B A ∧
        BalF (alS l) ((l + 1 : ℕ) : ℝ) h B A := by
  intro h
  induction h with
  | zero => intro _ A; exact ⟨(), trivial, trivial, trivial, trivial⟩
  | succ h ih =>
    intro hK A
    obtain ⟨V, W, hV, hW, h1, h2⟩ := hS h (by omega) A
    let nd : Node (shp l) (cbS l) h := ⟨V, W, Sec2.nodeCol (grpL hl h)⟩
    have hk := fun c => ih (by omega) (tgt (alS l) nd A c)
    choose Bk hU hC hB hF using hk
    exact ⟨(nd, Bk), ⟨hV, hW, hU⟩, ⟨rfl, hC⟩, ⟨h1, hB⟩, ⟨h2, hF⟩⟩

/-- The grid window of the schedule: `X = lamS l 0/(64 √b)`. -/
noncomputable def gridX (l : ℕ) : ℝ := lamS l 0 / (64 * Real.sqrt (shp l).b)

lemma gridX_pos (l : ℕ) : 0 < gridX l := by
  unfold gridX
  have := Depth.lam_pos (uu l) (kk l + 1 - 0)
  have hb : (0 : ℝ) < (shp l).b := by exact_mod_cast (shp l).hb
  unfold lamS
  positivity

lemma gridX_le_one (l : ℕ) : gridX l ≤ 1 := by
  unfold gridX
  have h1 := Depth.lam_le (uu l) (kk l + 1 - 0)
  have hl0 := Depth.lam_pos (uu l) (kk l + 1 - 0)
  have hb : (1 : ℝ) ≤ (shp l).b := by exact_mod_cast (shp l).hb
  have hsb : 1 ≤ Real.sqrt (shp l).b := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hb
  unfold lamS
  rw [div_le_one (by positivity)]
  have : (2⁻¹ : ℝ) ^ 10 ≤ 1 := by norm_num
  nlinarith

/-- The grid exponent of the schedule (Eq. (133)). -/
noncomputable def gridExp (l : ℕ) : ℕ :=
  Classical.choose (exists_grid (gridX_pos l) (gridX_le_one l))

lemma grid_spec (l : ℕ) :
    gridX l / 2 < (2⁻¹ : ℝ) ^ gridExp l ∧ (2⁻¹ : ℝ) ^ gridExp l ≤ gridX l :=
  Classical.choose_spec (exists_grid (gridX_pos l) (gridX_le_one l))

/-- For `l ≥ 4095`, each root target with `‖A‖ ≤ c = 2⁻¹⁰` has an accepted program (the `exists_desc` field of Proposition 3.1 on
the data index, conditional on a supply of passing bases): some tree of unitary bases and some
leaf draw on the grid `2^{-gridExp l}` give an actual program whose clean block is within
`c/4` of the target. -/
theorem exists_accepted {l : ℕ} (hl : 4095 ≤ l) (hS : BasesSupply l)
    (A : Mat (shp l) (kk l + 1)) (hA : ‖A‖ ≤ 2⁻¹ ^ 10) :
    ∃ (B : Bases (shp l) (cbS l) (kk l + 1)) (ω : Om (shp l) (kk l + 1)),
      Uni (kk l + 1) B ∧
      ‖progBlock hl (gridExp l) ((1 / 2 : ℝ) ^ gridExp l) B A ω - A‖ ≤ 2⁻¹ ^ 10 / 4 := by
  obtain ⟨B, hU, hC, hB, hF⟩ := exists_tree hl hS (kk l + 1) le_rfl A
  have hgl : (1 / 2 : ℝ) ^ gridExp l ≤ lamS l 0 / (64 * Real.sqrt (shp l).b) := by
    have := (grid_spec l).2
    rw [one_div]
    exact this
  have hP := progBlock_within hl rfl hgl B A hU hC hB hF hA
  have hlt : (law ((1 / 2 : ℝ) ^ gridExp l) (alS l) (kk l + 1) B A).P
      {ω | ‖progBlock hl (gridExp l) ((1 / 2 : ℝ) ^ gridExp l) B A ω - A‖ ≤ 2⁻¹ ^ 10 / 4}ᶜ < 1 := by
    have hc := P_add_compl (law ((1 / 2 : ℝ) ^ gridExp l) (alS l) (kk l + 1) B A)
      {ω | ‖progBlock hl (gridExp l) ((1 / 2 : ℝ) ^ gridExp l) B A ω - A‖ ≤ 2⁻¹ ^ 10 / 4}
    linarith
  obtain ⟨ω, -, hω⟩ := FinLaw.exists_good _ _ hlt
  refine ⟨B, ω, hU, ?_⟩
  simpa using hω

end Round

end Graded
