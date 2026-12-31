import GradedSynthesis.Exact.Ring
import GradedSynthesis.Sec2.Node

/-!
# Matrices over `ℤ[ζ, 1/2]` and their sizes (the compiler, "Arithmetic" and "Bit lengths")

`MatRE e w M`: every entry of `M` has a representation at the common exponent `e` with
coordinates of bit length at most `w` (`InRE`). Closure, with the growth of the exponent and of the
width:

* sums and differences (`+1` bit), products (`MatRE.mul`: exponents add, widths add
  `2 + ⌈log₂ z⌉` for the inner dimension `z`), scalar multiples, dyadic scaling, conjugate
  transposes, reindexing, blocks (`fromBlocks`, `toBlocks₁₂`), masks (colour parts), the identity,
  and products of lists (`MatRE.listProd`);
* **Section 4 of the paper**: the dilation `H(B)`, `P(Y) = (I + iY)(I − Y²/2)` (`Pp_mem`), the
  ordered product over the `2^h` colours (`oProd_mem`) and the graded map `𝓕` (`Fmap_mem`): for `B̂`
  at exponent `e` and width `w ≥ e`, `𝓕(B̂)` has exponent `2^h (3e + 1)` and width
  `2^h (3w + 3⌈log₂ 2z⌉ + 11) + 4` — the degree bound `3s` of the description;
* **the fixed-error analysis**: cells and assembled arrays (`blkOf_mem`, `asm_mem`);
* **gate words** (`gateOp_mem`, `listOp_mem`, `listOp_mem_pad`): every gate of the library has
  entries in `{0, ±1, ±i, ζ, ζ̄, ±1/√2}`, so a word of length at most `ℓ` padded to the public
  exponent `ℓ` has width at most `ℓ (⌈log₂ z⌉ + 5) + 1`.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded.Exact

variable {α β γ : Type*}

/-- **Every entry of `M` has a representation at exponent `e` with width `w`.** -/
def MatRE (e w : ℕ) (M : Matrix α β ℂ) : Prop := ∀ i j, InRE e w (M i j)

namespace MatRE

variable {e e' w w' : ℕ}

lemma zero : MatRE e w (0 : Matrix α β ℂ) := fun _ _ => InRE.zero e w

lemma mono {M : Matrix α β ℂ} (h : w ≤ w') (hM : MatRE e w M) : MatRE e w' M :=
  fun i j => (hM i j).mono h

lemma lift {M : Matrix α β ℂ} (t : ℕ) (hM : MatRE e w M) : MatRE (e + t) (w + t) M :=
  fun i j => (hM i j).lift t

lemma lift_le {M : Matrix α β ℂ} (h : e ≤ e') (hM : MatRE e w M) : MatRE e' (w + (e' - e)) M :=
  fun i j => (hM i j).lift_le h

lemma add {M N : Matrix α β ℂ} (hM : MatRE e w M) (hN : MatRE e w' N) :
    MatRE e (max w w' + 1) (M + N) :=
  fun i j => (hM i j).add (hN i j)

lemma neg {M : Matrix α β ℂ} (hM : MatRE e w M) : MatRE e w (-M) := fun i j => (hM i j).neg

lemma sub {M N : Matrix α β ℂ} (hM : MatRE e w M) (hN : MatRE e w' N) :
    MatRE e (max w w' + 1) (M - N) :=
  fun i j => (hM i j).sub (hN i j)

lemma smul {M : Matrix α β ℂ} {z : ℂ} (hz : InRE e w z) (hM : MatRE e' w' M) :
    MatRE (e + e') (w + w' + 2) (z • M) :=
  fun i j => hz.mul (hM i j)

/-- Scaling by a dyadic `2^p / 2^q`. -/
lemma smul_dyadic {M : Matrix α β ℂ} (p q : ℕ) (hM : MatRE e w M) :
    MatRE (e + q) (w + p) ((((2 : ℝ) ^ p / 2 ^ q : ℝ) : ℂ) • M) := by
  intro i j
  have h := ((hM i j).mul_two_pow p).div_two_pow q
  convert h using 1
  simp only [Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma conjTranspose {M : Matrix α β ℂ} (hM : MatRE e w M) : MatRE e w Mᴴ :=
  fun i j => (hM j i).star

lemma submatrix {M : Matrix α β ℂ} (hM : MatRE e w M) {α' β' : Type*} (f : α' → α)
    (g : β' → β) : MatRE e w (M.submatrix f g) :=
  fun i j => hM (f i) (g j)

lemma reindex {M : Matrix α β ℂ} (hM : MatRE e w M) {α' β' : Type*} (f : α ≃ α')
    (g : β ≃ β') : MatRE e w (Matrix.reindex f g M) :=
  fun i j => hM (f.symm i) (g.symm j)

/-- **Products**: exponents add, widths add `2 + ⌈log₂ z⌉`. -/
lemma mul [Fintype β] {M : Matrix α β ℂ} {N : Matrix β γ ℂ} (hM : MatRE e w M)
    (hN : MatRE e' w' N) :
    MatRE (e + e') (w + w' + 2 + Nat.clog 2 (Fintype.card β)) (M * N) := by
  intro i k
  rw [Matrix.mul_apply]
  exact InRE.sum_univ fun j => (hM i j).mul (hN j k)

lemma one [DecidableEq α] : MatRE 0 1 (1 : Matrix α α ℂ) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs
  · exact InRE.one
  · exact InRE.zero 0 1

/-- A matrix whose entries are each either `0` or of the given size. -/
lemma of_ite {M : Matrix α β ℂ} (h : ∀ i j, M i j = 0 ∨ InRE e w (M i j)) : MatRE e w M := by
  intro i j
  rcases h i j with h0 | h1
  · rw [h0]; exact InRE.zero e w
  · exact h1

lemma fromBlocks {α₁ α₂ β₁ β₂ : Type*} {A : Matrix α₁ β₁ ℂ} {B : Matrix α₁ β₂ ℂ}
    {C : Matrix α₂ β₁ ℂ} {D : Matrix α₂ β₂ ℂ} (hA : MatRE e w A) (hB : MatRE e w B)
    (hC : MatRE e w C) (hD : MatRE e w D) : MatRE e w (Matrix.fromBlocks A B C D) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j

lemma toBlocks₁₂ {α₁ α₂ β₁ β₂ : Type*} {M : Matrix (α₁ ⊕ α₂) (β₁ ⊕ β₂) ℂ} (hM : MatRE e w M) :
    MatRE e w M.toBlocks₁₂ :=
  fun i j => hM (Sum.inl i) (Sum.inr j)

/-- **Products of lists** of matrices of one size. -/
lemma listProd [Fintype α] [DecidableEq α] {l : List (Matrix α α ℂ)}
    (hl : ∀ M ∈ l, MatRE e w M) :
    MatRE (l.length * e) (l.length * (w + 2 + Nat.clog 2 (Fintype.card α)) + 1) l.prod := by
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

end MatRE

/-! ### Section 4 of the paper: the graded map -/

section Sec2

open Sec2

variable [Fintype α] [DecidableEq α] {e w : ℕ}

lemma Hd_mem {B : Matrix α α ℂ} (hB : MatRE e w B) : MatRE e w (Hd B) :=
  MatRE.fromBlocks MatRE.zero hB hB.conjTranspose MatRE.zero

lemma cpart_mem {h : ℕ} (γ : α → Col h) (t : Col h) {M : Matrix α α ℂ} (hM : MatRE e w M) :
    MatRE e w (cpart γ t M) := by
  intro i j
  rw [cpart_apply]
  split_ifs
  · exact hM i j
  · exact InRE.zero e w

lemma blk01_mem {M : Matrix (α ⊕ α) (α ⊕ α) ℂ} (hM : MatRE e w M) : MatRE e w (blk01 M) :=
  MatRE.toBlocks₁₂ hM

/-- **`P(Y) = (I + iY)(I − Y²/2)`** at exponent `3e + 1` and width `3w + 2⌈log₂ z⌉ + 9`
(for `e ≤ w`). -/
lemma Pp_mem {Y : Matrix α α ℂ} (hY : MatRE e w Y) (hew : e ≤ w) :
    MatRE (3 * e + 1) (3 * w + 2 * Nat.clog 2 (Fintype.card α) + 9) (Pp Y) := by
  set cl := Nat.clog 2 (Fintype.card α)
  -- `1 - Y²/2`
  have hYY := hY.mul hY
  have hhalf : MatRE (e + e + 1) (w + w + 2 + cl) ((1 / 2 : ℂ) • (Y * Y)) := by
    have h := hYY.smul_dyadic 0 1
    have e1 : ((((2 : ℝ) ^ 0 / 2 ^ 1 : ℝ) : ℂ)) = 1 / 2 := by norm_num
    rw [e1, Nat.add_zero] at h
    exact h
  have h1 : MatRE (e + e + 1) (1 + (e + e + 1 - 0)) (1 : Matrix α α ℂ) :=
    MatRE.one.lift_le (by omega)
  have hR := h1.sub hhalf
  -- `1 + iY`
  have hIY := MatRE.smul InRE.I_mem hY
  have h1' : MatRE (0 + e) (1 + (0 + e - 0)) (1 : Matrix α α ℂ) := MatRE.one.lift_le (by omega)
  have hL := h1'.add hIY
  -- the product
  have hP := hL.mul hR
  have hP' := hP.mono (w' := 3 * w + 2 * cl + 9) (by omega)
  rw [show 0 + e + (e + e + 1) = 3 * e + 1 by ring] at hP'
  exact hP'

lemma colList_length : ∀ h : ℕ, (colList h).length = 2 ^ h
  | 0 => rfl
  | h + 1 => by
    simp only [colList, List.length_append, List.length_map, colList_length h, pow_succ]
    ring

/-- **The ordered product over the `2^h` colours.** -/
lemma oProd_mem {h : ℕ} (γ : α → Col h) {Y : Matrix α α ℂ} (hY : MatRE e w Y) (hew : e ≤ w) :
    MatRE (2 ^ h * (3 * e + 1))
      (2 ^ h * (3 * w + 3 * Nat.clog 2 (Fintype.card α) + 11) + 1) (oProd h γ Y) := by
  unfold oProd
  have hl : ∀ M ∈ (colList h).map (fun t => Pp (cpart γ t Y)),
      MatRE (3 * e + 1) (3 * w + 2 * Nat.clog 2 (Fintype.card α) + 9) M := by
    intro M hM
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hM
    exact Pp_mem (cpart_mem γ t hY) hew
  have := MatRE.listProd hl
  rw [List.length_map, colList_length] at this
  convert this using 2
  ring

/-- **The graded map `𝓕(B) = −i [P(H(B)_{s−1}) ⋯ P(H(B)_0)]₀₁`** (Eq. (60) of the paper):
degree `3s` in `B`. -/
lemma Fmap_mem {h : ℕ} (γ : α → Col h) {B : Matrix α α ℂ} (hB : MatRE e w B) (hew : e ≤ w) :
    MatRE (2 ^ h * (3 * e + 1))
      (2 ^ h * (3 * w + 3 * Nat.clog 2 (2 * Fintype.card α) + 11) + 4) (Fmap γ B) := by
  have h1 := oProd_mem (gcol γ) (Hd_mem hB) hew
  rw [Fintype.card_sum, ← two_mul] at h1
  have h2 := MatRE.smul InRE.I_mem.neg (blk01_mem h1)
  unfold Fmap
  rw [zero_add] at h2
  convert h2 using 1
  ring

end Sec2

/-! ### Cells and assembled arrays of the fixed-error analysis -/

section Sec5

variable {sh : Sec5.Shape} {e w : ℕ}

lemma blkOf_mem {k : ℕ} {M : Sec5.Mat sh (k + 1)} (hM : MatRE e w M) (c : Sec5.Cell sh k) :
    MatRE e w (Sec5.blkOf M c) :=
  fun x y => hM (c.1, x) (c.2, y)

lemma asm_mem {k : ℕ} {C : Sec5.Cell sh k → Sec5.Mat sh k} (hC : ∀ c, MatRE e w (C c)) :
    MatRE e w (Sec5.asm C) :=
  fun p q => hC (p.1, q.1) p.2 q.2

end Sec5

/-! ### Gates and words -/

section Gates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma omega8inv_eq_star : omega8inv = star ζ₈ := by
  rw [omega8inv_eq, ζ₈_eq, star_mul', star_invSqrt2]
  simp [Complex.conj_I, sub_eq_add_neg]

lemma omega8inv_mem : InRE 0 1 omega8inv := by
  rw [omega8inv_eq_star]; exact InRE.ζ₈_mem.star

/-- Every phase of a monomial gate is `±1`, `±i`, `ζ` or `ζ̄`. -/
lemma ph_mem (g : Gate ι) (x : Bits ι) : InRE 0 1 (g.ph x) := by
  have h1 : InRE 0 1 1 := InRE.one
  have hφ : ∀ (i : ι) (ω : ℂ), InRE 0 1 ω → InRE 0 1 (phaseOn i ω x) := by
    intro i ω hω; unfold phaseOn; split_ifs
    · exact hω
    · exact h1
  cases g with
  | h i => exact h1
  | x i => exact h1
  | z i => exact hφ i _ h1.neg
  | s i => exact hφ i _ InRE.I_mem
  | sdg i => exact hφ i _ InRE.I_mem.neg
  | cnot c t => exact h1
  | cz a b =>
    show InRE 0 1 (czPhase a b x)
    unfold czPhase; split_ifs
    · exact h1.neg
    · exact h1
  | t i => exact hφ i _ InRE.ζ₈_mem
  | tdg i => exact hφ i _ omega8inv_mem
  | toffoli a b c => exact h1

lemma mono_mem {φ : Bits ι → Bits ι} {θ : Bits ι → ℂ} (hθ : ∀ b, InRE 0 1 (θ b)) :
    MatRE 1 2 (mono φ θ) := by
  intro a b
  rw [mono_apply]
  split_ifs
  · exact (hθ b).lift 1
  · exact InRE.zero 1 2

/-- **Every gate matrix has entries in `{0, ±1, ±i, ζ, ζ̄, ±1/√2}`**: exponent `1`, width `2`. -/
lemma gateOp_mem (g : Gate ι) : MatRE 1 2 g.op := by
  cases hg : g.isH
  · rw [Gate.op_eq_mono g hg]; exact mono_mem (ph_mem g)
  · obtain ⟨i, rfl⟩ : ∃ i, g = Gate.h i := by
      cases g <;> first | exact ⟨_, rfl⟩ | simp [Gate.isH] at hg
    intro z z'
    show InRE 1 2 (oneQ i hadamardMat z z')
    rw [oneQ_apply_sum]
    have hs := InRE.sum_univ (e := 1) (w := 1) (f := fun b : Bool =>
      if z = Function.update z' i b then hadamardMat b (z' i) else 0) (by
        intro b
        split_ifs
        · unfold hadamardMat
          rw [Matrix.of_apply]
          split_ifs
          · exact InRE.invSqrt2_mem.neg
          · exact InRE.invSqrt2_mem
        · exact InRE.zero 1 1)
    have hc : Nat.clog 2 (Fintype.card Bool) = 1 := by
      rw [Fintype.card_bool]; rfl
    rw [hc] at hs
    exact hs

/-- **A gate word**: exponent its length `l`, width `l (⌈log₂ z⌉ + 4) + 1`. -/
lemma listOp_mem : ∀ l : List (Gate ι),
    MatRE l.length (l.length * (Nat.clog 2 (Fintype.card (Bits ι)) + 4) + 1) (Circ.listOp l)
  | [] => by simpa [Circ.listOp] using (MatRE.one : MatRE 0 1 (1 : Op ι))
  | g :: l => by
    have h := (listOp_mem l).mul (gateOp_mem g)
    show MatRE (l.length + 1) ((l.length + 1) * (Nat.clog 2 (Fintype.card (Bits ι)) + 4) + 1)
      (Circ.listOp l * g.op)
    convert h using 1 <;> ring

/-- **A gate word padded to the public exponent `ℓ`** (any word of length at most `ℓ`). -/
lemma listOp_mem_pad {ℓ : ℕ} {l : List (Gate ι)} (hl : l.length ≤ ℓ) :
    MatRE ℓ (ℓ * (Nat.clog 2 (Fintype.card (Bits ι)) + 5) + 1) (Circ.listOp l) := by
  set cl := Nat.clog 2 (Fintype.card (Bits ι))
  have h := (listOp_mem l).lift_le hl
  refine h.mono ?_
  have h1 : l.length * (cl + 4) ≤ ℓ * (cl + 4) := Nat.mul_le_mul_right _ hl
  calc l.length * (cl + 4) + 1 + (ℓ - l.length) ≤ ℓ * (cl + 4) + 1 + ℓ := by
        have := Nat.sub_le ℓ l.length; omega
    _ = ℓ * (cl + 5) + 1 := by ring

end Gates

end Graded.Exact
