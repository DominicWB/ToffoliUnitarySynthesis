import GradedSynthesis.Algo.NormTest
import GradedSynthesis.Sec2.Fifth
import GradedSynthesis.Round.Tree

/-!
# Sizes of Gaussian dyadic numbers and matrices (Section 8.2)

`GD e w z`: `z = (a + b i)/2^e` with `|a|, |b| < 2^w` (`Algo/NormTest.lean`); `MGD e w M`: every
entry of `M` satisfies `GD e w`. A representation at a fixed exponent is unique, so these are the
widths of the public representations the compiler keeps.

Closure with explicit growth: sums (one bit), products (exponents add, one bit plus `⌈log₂ z⌉`
for the inner dimension), conjugation, dyadic scaling, blocks, and lists of products; then
**Section 4**: the dilation `H(B)`, the colour parts, `P(Y) = (I + iY)(I − Y²/2)` (`Pp_gd`), the
ordered product over the `s = 2^h` colours (`oProd_gd`), the graded map `𝓕` (`Fmap_gd`) and the
four-scale map `𝒢` (`Gmap_gd`): for an input at exponent `e` and width `w ≥ e`, `𝒢(B)` has
exponent `s(3e + 1) + 4` and width `s(3w + 3⌈log₂ 2z⌉ + 13) + 8` — **the degree bound `3s` of
Eq. (246)**; **Section 5**: cells and assembled arrays (`blkOf_gd`, `asm_gd`).
-/

set_option linter.unusedSectionVars false

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace Graded

namespace Algo

namespace GD

variable {e e' w w' : ℕ} {z z' : ℂ}

lemma two_pow_pos' (w : ℕ) : (0 : ℤ) < 2 ^ w := pow_pos two_pos w

lemma zero (e w : ℕ) : GD e w 0 := ⟨0, 0, by simp, by simp, by simp⟩

lemma mono (h : w ≤ w') (hz : GD e w z) : GD e w' z := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hz
  have hw : (2 : ℤ) ^ w ≤ 2 ^ w' := pow_le_pow_right₀ (by norm_num) h
  exact ⟨a, b, rfl, ha.trans_le hw, hb.trans_le hw⟩

lemma abs_mul_two_pow_lt {a : ℤ} {w : ℕ} (h : |a| < 2 ^ w) (t : ℕ) :
    |a * 2 ^ t| < 2 ^ (w + t) := by
  have ht : (0 : ℤ) < 2 ^ t := pow_pos (by norm_num) t
  rw [abs_mul, abs_of_pos ht, pow_add]
  exact mul_lt_mul_of_pos_right h ht

lemma lift (t : ℕ) (hz : GD e w z) : GD (e + t) (w + t) z := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hz
  refine ⟨a * 2 ^ t, b * 2 ^ t, ?_, abs_mul_two_pow_lt ha t, abs_mul_two_pow_lt hb t⟩
  rw [pow_add]; push_cast; field_simp

lemma lift_le (h : e ≤ e') (hz : GD e w z) : GD e' (w + (e' - e)) z := by
  have := lift (e' - e) hz
  rwa [Nat.add_sub_cancel' h] at this

lemma abs_add_lt {a b : ℤ} {w w' : ℕ} (ha : |a| < 2 ^ w) (hb : |b| < 2 ^ w') :
    |a + b| < 2 ^ (max w w' + 1) := by
  have h1 : (2 : ℤ) ^ w ≤ 2 ^ max w w' := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have h2 : (2 : ℤ) ^ w' ≤ 2 ^ max w w' := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  calc |a + b| ≤ |a| + |b| := abs_add_le _ _
    _ < 2 ^ max w w' + 2 ^ max w w' := by linarith
    _ = 2 ^ (max w w' + 1) := by rw [pow_succ]; ring

lemma add (hz : GD e w z) (hz' : GD e w' z') : GD e (max w w' + 1) (z + z') := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hz
  obtain ⟨c, d, rfl, hc, hd⟩ := hz'
  refine ⟨a + c, b + d, ?_, abs_add_lt ha hc, abs_add_lt hb hd⟩
  push_cast; ring

lemma neg (hz : GD e w z) : GD e w (-z) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hz
  exact ⟨-a, -b, by push_cast; ring, by rwa [abs_neg], by rwa [abs_neg]⟩

lemma sub (hz : GD e w z) (hz' : GD e w' z') : GD e (max w w' + 1) (z - z') := by
  rw [sub_eq_add_neg]; exact add hz hz'.neg

lemma star (hz : GD e w z) : GD e w (star z) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hz
  refine ⟨a, -b, ?_, ha, by rwa [abs_neg]⟩
  rw [star_div₀, star_pow]
  simp

lemma mul (hz : GD e w z) (hz' : GD e' w' z') : GD (e + e') (w + w' + 1) (z * z') := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hz
  obtain ⟨c, d, rfl, hc, hd⟩ := hz'
  have P : ∀ {x y : ℤ}, |x| < 2 ^ w → |y| < 2 ^ w' → |x * y| < 2 ^ (w + w') := by
    intro x y hx hy
    rw [abs_mul, pow_add]
    exact mul_lt_mul'' hx hy (abs_nonneg _) (abs_nonneg _)
  have e2 : (2 : ℤ) ^ (w + w' + 1) = 2 ^ (w + w') + 2 ^ (w + w') := by rw [pow_succ]; ring
  refine ⟨a * c - b * d, a * d + b * c, ?_, ?_, ?_⟩
  · rw [pow_add]; push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
  · rw [e2]
    calc |a * c - b * d| ≤ |a * c| + |b * d| := abs_sub _ _
      _ < _ := by have := P ha hc; have := P hb hd; linarith
  · rw [e2]
    calc |a * d + b * c| ≤ |a * d| + |b * c| := abs_add_le _ _
      _ < _ := by have := P ha hd; have := P hb hc; linarith

lemma sum_univ {ι : Type*} [Fintype ι] {f : ι → ℂ} (hf : ∀ i, GD e w (f i)) :
    GD e (w + Nat.clog 2 (Fintype.card ι)) (∑ i, f i) := by
  classical
  choose a b hab ha hb using hf
  have hN : (Fintype.card ι : ℤ) ≤ 2 ^ Nat.clog 2 (Fintype.card ι) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) _
  have key : ∀ g : ι → ℤ, (∀ i, |g i| < 2 ^ w) →
      |∑ i, g i| < 2 ^ (w + Nat.clog 2 (Fintype.card ι)) := by
    intro g hg
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero]
      exact pow_pos two_pos _
    · have h1 : |∑ i, g i| ≤ ∑ i, |g i| := Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ i, |g i| < ∑ _i : ι, (2 : ℤ) ^ w :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hg i
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
      rw [pow_add]
      calc |∑ i, g i| < (Fintype.card ι : ℤ) * 2 ^ w := h1.trans_lt h2
        _ ≤ 2 ^ Nat.clog 2 (Fintype.card ι) * 2 ^ w :=
          mul_le_mul_of_nonneg_right hN (pow_pos two_pos w).le
        _ = 2 ^ w * 2 ^ Nat.clog 2 (Fintype.card ι) := mul_comm _ _
  refine ⟨∑ i, a i, ∑ i, b i, ?_, key _ ha, key _ hb⟩
  rw [Finset.sum_congr rfl fun i _ => hab i, ← Finset.sum_div]
  push_cast
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]

lemma one : GD 0 1 1 := ⟨1, 0, by simp, by norm_num, by norm_num⟩

lemma I_mem : GD 0 1 Complex.I := ⟨0, 1, by simp, by norm_num, by norm_num⟩

lemma intCast (k : ℤ) {w : ℕ} (hk : |k| < 2 ^ w) : GD 0 w k :=
  ⟨k, 0, by simp, hk, by simp⟩

lemma div_two_pow (t : ℕ) (hz : GD e w z) : GD (e + t) w (z / 2 ^ t) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hz
  exact ⟨a, b, by rw [pow_add]; field_simp, ha, hb⟩

lemma mul_two_pow (t : ℕ) (hz : GD e w z) : GD e (w + t) (z * 2 ^ t) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hz
  refine ⟨a * 2 ^ t, b * 2 ^ t, ?_, abs_mul_two_pow_lt ha t, abs_mul_two_pow_lt hb t⟩
  push_cast; ring

/-- A real dyadic `c/2^e` with `|c| < 2^w`. -/
lemma ofInt_div (c : ℤ) {e w : ℕ} (hc : |c| < 2 ^ w) : GD e w ((c : ℂ) / 2 ^ e) :=
  ⟨c, 0, by simp, hc, by simp⟩

end GD

/-! ### Matrices -/

/-- Every entry is a Gaussian dyadic of exponent `e` and width `w`. -/
def MGD {α β : Type*} (e w : ℕ) (M : Matrix α β ℂ) : Prop := ∀ i j, GD e w (M i j)

namespace MGD

variable {α β γ : Type*} {e e' w w' : ℕ}

lemma zero : MGD e w (0 : Matrix α β ℂ) := fun _ _ => GD.zero e w

lemma mono {M : Matrix α β ℂ} (h : w ≤ w') (hM : MGD e w M) : MGD e w' M :=
  fun i j => (hM i j).mono h

lemma lift_le {M : Matrix α β ℂ} (h : e ≤ e') (hM : MGD e w M) : MGD e' (w + (e' - e)) M :=
  fun i j => (hM i j).lift_le h

lemma add {M N : Matrix α β ℂ} (hM : MGD e w M) (hN : MGD e w' N) :
    MGD e (max w w' + 1) (M + N) := fun i j => (hM i j).add (hN i j)

lemma neg {M : Matrix α β ℂ} (hM : MGD e w M) : MGD e w (-M) := fun i j => (hM i j).neg

lemma sub {M N : Matrix α β ℂ} (hM : MGD e w M) (hN : MGD e w' N) :
    MGD e (max w w' + 1) (M - N) := fun i j => (hM i j).sub (hN i j)

lemma smul {M : Matrix α β ℂ} {c : ℂ} (hc : GD e w c) (hM : MGD e' w' M) :
    MGD (e + e') (w + w' + 1) (c • M) := fun i j => hc.mul (hM i j)

lemma conjTranspose {M : Matrix α β ℂ} (hM : MGD e w M) : MGD e w Mᴴ :=
  fun i j => (hM j i).star

lemma submatrix {M : Matrix α β ℂ} (hM : MGD e w M) {α' β' : Type*} (f : α' → α) (g : β' → β) :
    MGD e w (M.submatrix f g) := fun i j => hM (f i) (g j)

lemma mul [Fintype β] {M : Matrix α β ℂ} {N : Matrix β γ ℂ} (hM : MGD e w M)
    (hN : MGD e' w' N) :
    MGD (e + e') (w + w' + 1 + Nat.clog 2 (Fintype.card β)) (M * N) := by
  intro i k
  rw [Matrix.mul_apply]
  exact GD.sum_univ fun j => (hM i j).mul (hN j k)

lemma one [DecidableEq α] : MGD 0 1 (1 : Matrix α α ℂ) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs
  · exact GD.one
  · exact GD.zero 0 1

lemma fromBlocks {α₁ α₂ β₁ β₂ : Type*} {A : Matrix α₁ β₁ ℂ} {B : Matrix α₁ β₂ ℂ}
    {C : Matrix α₂ β₁ ℂ} {D : Matrix α₂ β₂ ℂ} (hA : MGD e w A) (hB : MGD e w B)
    (hC : MGD e w C) (hD : MGD e w D) : MGD e w (Matrix.fromBlocks A B C D) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j

lemma toBlocks₁₂ {α₁ α₂ β₁ β₂ : Type*} {M : Matrix (α₁ ⊕ α₂) (β₁ ⊕ β₂) ℂ} (hM : MGD e w M) :
    MGD e w M.toBlocks₁₂ := fun i j => hM (Sum.inl i) (Sum.inr j)

/-- **Products of lists** of matrices of one size. -/
lemma listProd [Fintype α] [DecidableEq α] {l : List (Matrix α α ℂ)}
    (hl : ∀ M ∈ l, MGD e w M) :
    MGD (l.length * e) (l.length * (w + 1 + Nat.clog 2 (Fintype.card α)) + 1) l.prod := by
  induction l with
  | nil =>
    simp only [List.length_nil, zero_mul, zero_add, List.prod_nil]
    exact one
  | cons M l ih =>
    rw [List.prod_cons]
    have h1 := hl M (List.mem_cons_self ..)
    have h2 := ih fun N hN => hl N (List.mem_cons_of_mem _ hN)
    have h3 := h1.mul h2
    simp only [List.length_cons]
    convert h3 using 1 <;> ring

end MGD

/-! ### Section 4: the graded and four-scale maps -/

section Sec3

open Sec2

variable {α : Type*} [Fintype α] [DecidableEq α] {e w : ℕ}

lemma Hd_gd {B : Matrix α α ℂ} (hB : MGD e w B) : MGD e w (Hd B) :=
  MGD.fromBlocks MGD.zero hB hB.conjTranspose MGD.zero

lemma cpart_gd {h : ℕ} (γ : α → Col h) (t : Col h) {M : Matrix α α ℂ} (hM : MGD e w M) :
    MGD e w (cpart γ t M) := by
  intro i j
  rw [cpart_apply]
  split_ifs
  · exact hM i j
  · exact GD.zero e w

/-- **`P(Y) = (I + iY)(I − Y²/2)`** at exponent `3e + 1` and width `3w + 2⌈log₂ z⌉ + 7`
(for `e ≤ w`). -/
lemma Pp_gd {Y : Matrix α α ℂ} (hY : MGD e w Y) (hew : e ≤ w) :
    MGD (3 * e + 1) (3 * w + 2 * Nat.clog 2 (Fintype.card α) + 7) (Pp Y) := by
  set cl := Nat.clog 2 (Fintype.card α)
  have hYY := hY.mul hY
  have hhalf : MGD (e + e + 1) (w + w + 1 + cl) ((1 / 2 : ℂ) • (Y * Y)) := by
    intro i j
    have := (hYY i j).div_two_pow 1
    rw [Matrix.smul_apply, smul_eq_mul]
    convert this using 1
    ring
  have h1 : MGD (e + e + 1) (1 + (e + e + 1 - 0)) (1 : Matrix α α ℂ) :=
    MGD.one.lift_le (by omega)
  have hR := h1.sub hhalf
  have hIY : MGD (0 + e) (1 + w + 1) (Complex.I • Y) := MGD.smul GD.I_mem hY
  have h1' : MGD (0 + e) (1 + (0 + e - 0)) (1 : Matrix α α ℂ) := MGD.one.lift_le (by omega)
  have hL := h1'.add hIY
  have hP := hL.mul hR
  have hP' := hP.mono (w' := 3 * w + 2 * cl + 7) (by omega)
  rw [show 0 + e + (e + e + 1) = 3 * e + 1 by ring] at hP'
  exact hP'

/-- **The ordered product over the `2^h` colours.** -/
lemma colList_length' : ∀ h : ℕ, (colList h).length = 2 ^ h
  | 0 => rfl
  | h + 1 => by
    simp only [colList, List.length_append, List.length_map, colList_length' h, pow_succ]
    ring

lemma oProd_gd {h : ℕ} (γ : α → Col h) {Y : Matrix α α ℂ} (hY : MGD e w Y) (hew : e ≤ w) :
    MGD (2 ^ h * (3 * e + 1))
      (2 ^ h * (3 * w + 3 * Nat.clog 2 (Fintype.card α) + 8) + 1) (oProd h γ Y) := by
  unfold oProd
  have hl : ∀ M ∈ (colList h).map (fun t => Pp (cpart γ t Y)),
      MGD (3 * e + 1) (3 * w + 2 * Nat.clog 2 (Fintype.card α) + 7) M := by
    intro M hM
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hM
    exact Pp_gd (cpart_gd γ t hY) hew
  have := MGD.listProd hl
  rw [List.length_map, colList_length'] at this
  convert this using 2
  ring

/-- **The graded map `𝓕`**: degree `3s` in `B`. -/
lemma Fmap_gd {h : ℕ} (γ : α → Col h) {B : Matrix α α ℂ} (hB : MGD e w B) (hew : e ≤ w) :
    MGD (2 ^ h * (3 * e + 1))
      (2 ^ h * (3 * w + 3 * Nat.clog 2 (2 * Fintype.card α) + 8) + 3) (Fmap γ B) := by
  have h1 := oProd_gd (gcol γ) (Hd_gd hB) hew
  rw [Fintype.card_sum, ← two_mul] at h1
  have h2 := MGD.smul GD.I_mem.neg (MGD.toBlocks₁₂ h1)
  unfold Fmap blk01
  rw [zero_add] at h2
  convert h2 using 1
  ring

/-- **The four-scale map `𝒢`** of Eq. (68): exponent `s(3e + 1) + 4`. -/
lemma Gmap_gd {h : ℕ} (γ : α → Col h) {B : Matrix α α ℂ} (hB : MGD e w B) (hew : e ≤ w) :
    MGD (2 ^ h * (3 * e + 1) + 4)
      (2 ^ h * (3 * w + 3 * Nat.clog 2 (2 * Fintype.card α) + 17) + 11) (Gmap γ B) := by
  set W := 2 ^ h * (3 * w + 3 * Nat.clog 2 (2 * Fintype.card α) + 17)
  have hB2 : MGD e (w + 3) ((2 : ℂ) • B) := by
    have := MGD.smul (GD.intCast 2 (w := 2) (by norm_num)) hB
    rw [zero_add] at this; exact this.mono (by omega)
  have hBp : MGD e (w + 3) ((1 + Complex.I) • B) := by
    have h1 : GD 0 1 (1 + Complex.I) := ⟨1, 1, by simp, by norm_num, by norm_num⟩
    have := MGD.smul h1 hB
    rw [zero_add] at this; exact this.mono (by omega)
  have hBm : MGD e (w + 3) ((1 - Complex.I) • B) := by
    have h1 : GD 0 1 (1 - Complex.I) := ⟨1, -1, by simp; ring, by norm_num, by norm_num⟩
    have := MGD.smul h1 hB
    rw [zero_add] at this; exact this.mono (by omega)
  have hF : ∀ C : Matrix α α ℂ, MGD e (w + 3) C → MGD (2 ^ h * (3 * e + 1)) (W + 3) (Fmap γ C) := by
    intro C hC
    refine (Fmap_gd γ hC (by omega)).mono ?_
    have : 2 ^ h * (3 * (w + 3) + 3 * Nat.clog 2 (2 * Fintype.card α) + 8) = W := by
      simp only [W]; ring
    omega
  have hF0 := hF B (hB.mono (by omega))
  have h12 : MGD (0 + 2 ^ h * (3 * e + 1)) (4 + (W + 3) + 1) ((12 : ℂ) • Fmap γ B) :=
    MGD.smul (GD.intCast 12 (w := 4) (by norm_num)) hF0
  rw [zero_add] at h12
  have hS := ((h12.sub (hF _ hB2)).sub (hF _ hBp)).sub (hF _ hBm)
  have hS' := hS.mono (w' := W + 11) (by omega)
  unfold Gmap
  intro i j
  have := (hS' i j).div_two_pow 4
  rw [Matrix.smul_apply, smul_eq_mul]
  convert this using 1
  ring

end Sec3

/-! ### Section 5: cells and assembled arrays -/

section Sec4

variable {sh : Sec5.Shape} {e w : ℕ}

lemma blkOf_gd {k : ℕ} {M : Sec5.Mat sh (k + 1)} (hM : MGD e w M) (c : Sec5.Cell sh k) :
    MGD e w (Sec5.blkOf M c) := fun x y => hM (c.1, x) (c.2, y)

lemma asm_gd {k : ℕ} {C : Sec5.Cell sh k → Sec5.Mat sh k} (hC : ∀ c, MGD e w (C c)) :
    MGD e w (Sec5.asm C) := fun p q => hC (p.1, q.1) p.2 q.2

end Sec4

/-- **The entries of a matrix are bounded by its operator norm.** -/
lemma norm_entry_le {X : Type*} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) (a c : X) :
    ‖M a c‖ ≤ ‖M‖ := by
  have h := sumSq_mulVec_le M (Pi.single c 1)
  have e1 : ∑ j, ‖(Pi.single c (1 : ℂ) : X → ℂ) j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [e1, mul_one] at h
  have h2 : ‖(M *ᵥ Pi.single c 1) a‖ ^ 2 ≤ ‖M‖ ^ 2 :=
    (Finset.single_le_sum (f := fun j => ‖(M *ᵥ Pi.single c 1) j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans h
  rw [Matrix.mulVec_single_one] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- **A Gaussian dyadic at exponent `e` of modulus at most `2^k` has width `e + k + 1`.** -/
lemma GD.of_norm {e w k : ℕ} {z : ℂ} (hz : GD e w z) (hn : ‖z‖ ≤ 2 ^ k) : GD e (e + k + 1) z := by
  obtain ⟨a, b, rfl, -, -⟩ := hz
  have h2 : (0 : ℝ) < 2 ^ e := by positivity
  have hre : |((a : ℝ))| ≤ 2 ^ (e + k) := by
    have h := Complex.abs_re_le_norm (((a : ℂ) + (b : ℂ) * Complex.I) / 2 ^ e)
    have hr : (((a : ℂ) + (b : ℂ) * Complex.I) / 2 ^ e).re = (a : ℝ) / 2 ^ e := by
      have : ((2 : ℂ) ^ e) = ((2 ^ e : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.div_ofReal_re]; simp
    rw [hr, abs_div, abs_of_pos h2, div_le_iff₀ h2] at h
    calc |(a : ℝ)| ≤ 2 ^ k * 2 ^ e := h.trans (by gcongr)
      _ = 2 ^ (e + k) := by rw [pow_add]; ring
  have him : |((b : ℝ))| ≤ 2 ^ (e + k) := by
    have h := Complex.abs_im_le_norm (((a : ℂ) + (b : ℂ) * Complex.I) / 2 ^ e)
    have hr : (((a : ℂ) + (b : ℂ) * Complex.I) / 2 ^ e).im = (b : ℝ) / 2 ^ e := by
      have : ((2 : ℂ) ^ e) = ((2 ^ e : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.div_ofReal_im]; simp
    rw [hr, abs_div, abs_of_pos h2, div_le_iff₀ h2] at h
    calc |(b : ℝ)| ≤ 2 ^ k * 2 ^ e := h.trans (by gcongr)
      _ = 2 ^ (e + k) := by rw [pow_add]; ring
  have hlt : (2 : ℝ) ^ (e + k) < 2 ^ (e + k + 1) := by
    rw [pow_succ]; have : (0 : ℝ) < 2 ^ (e + k) := by positivity
    linarith
  refine ⟨a, b, rfl, ?_, ?_⟩
  · have : ((|a| : ℤ) : ℝ) < 2 ^ (e + k + 1) := by rw [Int.cast_abs]; linarith
    exact_mod_cast this
  · have : ((|b| : ℤ) : ℝ) < 2 ^ (e + k + 1) := by rw [Int.cast_abs]; linarith
    exact_mod_cast this

end Algo

end Graded
