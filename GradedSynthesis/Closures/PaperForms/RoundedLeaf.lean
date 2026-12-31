import GradedSynthesis.Micro.LeafCirc
import GradedSynthesis.Round.Accept
import GradedSynthesis.Algo.Poly

/-!
# Block encoding of a rounded leaf matrix (Lemma 5.4)

Let `d = 2^l` with `l ≥ 4095` and `n_d = l + 1`. The matrices at the leaves act on `bexp l` data
qubits, so they have dimension `b = 2^{bexp l}`. Let `λ = λ_{k+1}`.

* `IsGrid l m`: the choice of the grid spacing `g = 2^{-m}` in Eq. (132) with `β = 1/64`. For
  every `l` exactly one `m` satisfies it (`isGrid_iff`), so `m` depends only on `d`.
* `RoundsTo`, `IsRounding`: the possible outcomes of the rounding of Eq. (134), for a real number
  and for the real and imaginary parts of the entries of a matrix.
* `rounded_leaf`: **Lemma 5.4.** One circuit, chosen before the matrices, block encodes every
  rounded matrix `C` exactly when it is given a description of `C` by `21 b²` bits.
-/

open Matrix

namespace Graded.Paper.RoundedLeaf

open Depth Prog Logical Round

variable {l m : ℕ}

/-! ### The grid -/

/-- **Eq. (132)** with `β = 1/64`: the spacing `g = 2^{-m}` satisfies
`β λ / (2 √b) < g ≤ β λ / √b`, where `λ = λ_{k+1}` and `b = 2^{bexp l}`. -/
def IsGrid (l m : ℕ) : Prop :=
  1 / 64 * lam (uu l) (kk l + 1) / (2 * Real.sqrt (2 ^ bexp l)) < (1 / 2 : ℝ) ^ m ∧
    (1 / 2 : ℝ) ^ m ≤ 1 / 64 * lam (uu l) (kk l + 1) / Real.sqrt (2 ^ bexp l)

/-- Eq. (132) determines `m`: it holds for the grid exponent of the schedule and for no other
natural number. -/
theorem isGrid_iff : IsGrid l m ↔ m = gridExp l := by
  have hb : ((shp l).b : ℝ) = 2 ^ bexp l := by simp [shp]
  have hX : gridX l = 1 / 64 * lam (uu l) (kk l + 1) / Real.sqrt (2 ^ bexp l) := by
    unfold gridX lamS
    rw [Nat.sub_zero, hb]
    field_simp
  have hX2 : 1 / 64 * lam (uu l) (kk l + 1) / (2 * Real.sqrt (2 ^ bexp l)) = gridX l / 2 := by
    rw [hX]
    field_simp
  have hs := grid_spec l
  rw [← one_div] at hs
  unfold IsGrid
  rw [hX2, ← hX]
  refine ⟨fun h => ?_, fun h => h ▸ hs⟩
  have key : ∀ {i j : ℕ}, gridX l / 2 < (1 / 2 : ℝ) ^ j → (1 / 2 : ℝ) ^ i ≤ gridX l → j ≤ i := by
    intro i j hj hi
    by_contra hij
    have h1 : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ (i + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_succ] at h1
    linarith
  exact le_antisymm (key h.1 hs.2) (key hs.1 h.2)

/-! ### The outcomes of the rounding -/

/-- **Eq. (134)**: for `x = (ξ + ν) g` with an integer `ξ` and `0 ≤ ν < 1`, `y` is one of the two
neighbouring multiples `(ξ + 1) g` and `ξ g` of `g`. Both are admitted also for `ν = 0`, where the
rounding of the paper always gives `ξ g`; results for all such `y` cover those of the paper. -/
def RoundsTo (g x y : ℝ) : Prop :=
  ∃ (ξ : ℤ) (ν : ℝ), 0 ≤ ν ∧ ν < 1 ∧ x = (ξ + ν) * g ∧ (y = (ξ + 1) * g ∨ y = ξ * g)

/-- `C` is obtained from `A` by rounding the real and imaginary parts of every entry as in
Eq. (134). -/
def IsRounding {β : ℕ} (g : ℝ) (A C : Op (Fin β)) : Prop :=
  ∀ i j, RoundsTo g (A i j).re (C i j).re ∧ RoundsTo g (A i j).im (C i j).im

lemma RoundsTo.exists_rv {g x y : ℝ} (hg : 0 < g) (h : RoundsTo g x y) :
    ∃ up : Bool, Sec5.rv g x up = y := by
  obtain ⟨ξ, ν, h0, h1, rfl, hy⟩ := h
  have hf : ⌊(ξ + ν) * g / g⌋ = ξ := by
    rw [mul_div_cancel_right₀ _ hg.ne', Int.floor_eq_iff]
    constructor <;> linarith
  rcases hy with rfl | rfl
  · exact ⟨true, by simp [Sec5.rv, hf]⟩
  · exact ⟨false, by simp [Sec5.rv, hf]⟩

/-! ### The clean block of a rounded matrix -/

/-- **The description and the clean block.** With the grid of the schedule every matrix obtained
by rounding a matrix with `‖A‖_F ≤ 2 √b λ` is the clean block of the leaf operator decoded from
some string of `21 b²` bits. -/
theorem exists_description (hl : 4095 ≤ l) (A C : Op (Fin (bexp l)))
    (hA : fnorm A ≤ 2 * Real.sqrt (2 ^ bexp l) * lam (uu l) (kk l + 1))
    (hC : IsRounding ((1 / 2 : ℝ) ^ gridExp l) A C) :
    ∃ x : Bits (Fin (21 * (2 ^ bexp l) ^ 2)),
      (Jw (LW (gridExp l)) (Fin (bexp l)))ᴴ * Micro.csemLB 7 (bexp l) (gridExp l) _ x *
        Jw (LW (gridExp l)) (Fin (bexp l)) = C := by
  have hg : (0 : ℝ) < (1 / 2) ^ gridExp l := by positivity
  choose ur hur using fun i j => (hC i j).1.exists_rv hg
  choose ui hui using fun i j => (hC i j).2.exists_rv hg
  let e := enc0L l
  let A' : Sec5.Mat (shp l) 0 := Matrix.reindex e e A
  let ω : Sec5.LQ (shp l) → Bool := fun q =>
    if q.2.2 then ui (e.symm q.1) (e.symm q.2.1) else ur (e.symm q.1) (e.symm q.2.1)
  have hfn : fnorm A' = fnorm A := fnorm_reindex e A
  have hb : ((shp l).b : ℝ) = 2 ^ bexp l := by simp [shp]
  have hτ : tau (shp l).b A' ≤ 2 * lamS l 0 := by
    unfold tau lamS
    rw [hfn, hb, div_le_iff₀ (by positivity), Nat.sub_zero]
    linarith
  have hlen := Micro.length_encListB_le _ _ (tot_le_384 A' hτ ω)
  have hmass := massOK_of_leafTau hl rfl (gS_le l) 0 () A' hτ ω
  refine ⟨Micro.encLB 7 (bexp l) _ (nqG (enc0L l) (gS l) A' ω), ?_⟩
  rw [Micro.csemLB_encLB 7 _ _ _ _ hlen, leafU_block _ hmass]
  apply (toIx (enc0L l) (encBL hl) 0).injective
  rw [toIx_roundMat_G (enc0L l) (encBL hl) rfl]
  ext a a'
  rw [toIx_apply]
  exact Complex.ext (hur (e.symm a) (e.symm a')) (hui (e.symm a) (e.symm a'))

/-! ### The number of gates and qubits -/

/-- The scan of the `21 b²` bits takes at most `1260 n_d^{11}` steps. -/
lemma scan_le (hl : 4095 ≤ l) :
    (17 + 7 * gridExp l + 8 * bexp l) * (21 * (2 ^ bexp l) ^ 2) ≤ 1260 * (l + 1) ^ 11 := by
  have h1 := Algo.gridExp_le hl
  have h2 := bexp_small hl
  have h3 : (2 ^ bexp l) ^ 2 ≤ 4 * (l + 1) ^ 10 := by
    calc (2 ^ bexp l) ^ 2 ≤ (2 * (l + 1) ^ 5) ^ 2 := Nat.pow_le_pow_left (pow_bexp_le l) 2
      _ = 4 * (l + 1) ^ 10 := by ring
  calc (17 + 7 * gridExp l + 8 * bexp l) * (21 * (2 ^ bexp l) ^ 2)
      ≤ (15 * (l + 1)) * (21 * (4 * (l + 1) ^ 10)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ h3)
    _ = 1260 * (l + 1) ^ 11 := by ring

/-! ### The leaf circuit is a list of gates -/

/-- Rewriting the gates of a gate list as elementary gates gives a gate list. -/
lemma exists_legal_ofList {ι : Type*} [DecidableEq ι] (gs : List (Gate ι)) :
    ∃ hs, Circ.legal (Circ.ofList gs) = Circ.ofList hs := by
  refine ⟨gs.flatMap Gate.legal, ?_⟩
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [List.flatMap_cons, Circ.ofList_append, ← ih]; rfl

/-- The leaf circuit contains no measurements: it is a list of gates. -/
lemma leafCircB_ofList (b m K : ℕ) : ∃ gs, Micro.leafCircB b m K = Circ.ofList gs := by
  classical
  unfold Micro.leafCircB Micro.leafCirc
  obtain ⟨hs, h⟩ := @exists_legal_ofList _ (_) (Micro.leafG (Micro.decP7 b m K))
  exact ⟨hs.map (Gate.map Micro.outX), by rw [← Circ.map_ofList]; exact congrArg _ h⟩

/-- **Lemma 5.4 (block encoding a rounded leaf matrix).** Let `d = 2^l` with `l ≥ 4095`, let
`b = 2^{bexp l}` and `λ = λ_{k+1}`, and fix `g = 2^{-m}` as in Eq. (132). There are a number `T` of
temporary qubits, **one list `gs` of elementary gates**, without measurements, and unitaries `U x`,
one for each string `x` of `K = 21 b²` bits, all chosen before the matrices, such that:

* on two mode qubits, a register of `K` bits, the persistent work register (an index register of
  `m` qubits and a signal qubit) and the data, for **every** input state of these qubits, `gs`
  applies `U x` in the forward mode, `(U x)†` in the adjoint mode and the identity in the two
  disabled modes, where `x` is the content of the register; it leaves `x` unchanged and returns all
  `T` temporary qubits to `|0⟩`;
* for every `b × b` matrix `A` with `‖A‖_F ≤ 2 √b λ`, every matrix `C` obtained by rounding `A` as
  in Eq. (134) has a description `x` of `K` bits for which the clean block of `U x` is
  **exactly** `C`;
* `gs` has at most `2^{16} n_d^{11}` elementary gates and acts on at most `2^{11} n_d^{11}` qubits,
  with `n_d = l + 1`. -/
theorem rounded_leaf (hl : 4095 ≤ l) (hm : IsGrid l m) :
    ∃ (T : ℕ)
      (gs : List (Gate ((Fin 2 ⊕ (Fin (21 * (2 ^ bexp l) ^ 2) ⊕ ((Fin m ⊕ Unit) ⊕ Fin (bexp l)))) ⊕
        Fin T)))
      (U : Bits (Fin (21 * (2 ^ bexp l) ^ 2)) → Op ((Fin m ⊕ Unit) ⊕ Fin (bexp l))),
      (Circ.ofList gs).Elem ∧
      (∀ x, U x ∈ Matrix.unitaryGroup _ ℂ) ∧
      Implements (Circ.ofList gs) (cleanEmb _ (Fin T)) (modeSelect U) ∧
      (∀ A C : Op (Fin (bexp l)),
        fnorm A ≤ 2 * Real.sqrt (2 ^ bexp l) * lam (uu l) (kk l + 1) →
        IsRounding ((1 / 2 : ℝ) ^ m) A C →
        ∃ x, (Jw (Fin m ⊕ Unit) (Fin (bexp l)))ᴴ * U x * Jw (Fin m ⊕ Unit) (Fin (bexp l)) = C) ∧
      gs.length ≤ 2 ^ 16 * (l + 1) ^ 11 ∧
      Fintype.card ((Fin 2 ⊕ (Fin (21 * (2 ^ bexp l) ^ 2) ⊕ ((Fin m ⊕ Unit) ⊕ Fin (bexp l)))) ⊕
        Fin T) ≤ 2 ^ 11 * (l + 1) ^ 11 := by
  obtain rfl := isGrid_iff.1 hm
  obtain ⟨-, hO, hT⟩ := Micro.counts_leafCircB (bexp l) (gridExp l) (21 * (2 ^ bexp l) ^ 2)
  have h1 := Algo.gridExp_le hl
  have h2 := bexp_small hl
  have h3 := scan_le hl
  have h4 : 17 * (21 * (2 ^ bexp l) ^ 2) ≤
      (17 + 7 * gridExp l + 8 * bexp l) * (21 * (2 ^ bexp l) ^ 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have h5 : l + 1 ≤ (l + 1) ^ 11 := Nat.le_self_pow (by norm_num) _
  obtain ⟨gs, hgs⟩ := leafCircB_ofList (bexp l) (gridExp l) (21 * (2 ^ bexp l) ^ 2)
  rw [hgs, Circ.opCount_ofList] at hO
  refine ⟨_, gs, Micro.csemLB 7 (bexp l) (gridExp l) _,
    hgs ▸ Micro.elem_leafCircB _ _ _, Micro.csemLB_mem_unitaryGroup 7 _ _ _,
    hgs ▸ Micro.implements_leafCircB _ _ _, exists_description hl, hO.trans ?_, ?_⟩
  · omega
  · rw [Fintype.card_sum, Fintype.card_fin, hT]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega

end Graded.Paper.RoundedLeaf
