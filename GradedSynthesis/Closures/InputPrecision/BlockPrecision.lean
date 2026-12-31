import GradedSynthesis.Closures.InputPrecision.WordLayouts
import GradedSynthesis.Closures.InputPrecision.RecordedBlocks

/-!
# Precision of the clean blocks (part (ii))

Given the bases and the rounded matrices of a program we calculate the clean block at every
subdivision from those of its blocks by Eq. (240),
`C = Q_L† 𝒢(2α [C_{ij}]) Q_R`. A `Program` consists of the choice of bases at every subdivision
and of the numerators of the rounded matrices at the leaves, over the denominator `1/g`.

* `cleanBlock`: the clean block of a program, by Eq. (240); `blockCalc`: its recorded
  calculation.
* `denExp`: the number of fractional bits of the entries at every height, which does not depend on
  the program, and `bitBound C`: the recursion Eq. (246)
  `b_ℓ = 3 s_ℓ (b_{ℓ+1} + C n_d) + C n_d²`, `b_{k+1} = log (1/g)`.
* `blockCalc_spec`: the calculation is exact, every clean block is a contraction, and every binary
  number formed at height `h` has at most `bitBound 80` bits (plus two), for **every** program whose
  rounded matrices are contractions.
* `bitBound_le`: the bound `d^{9/14} poly(n_d)` of Eq. (247).
-/

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded.Paper.BlockPrecision

local notation "ℤ[i]" => GaussianInt

open Round Depth Sec5

variable {l : ℕ} {P : ℕ → Type} (W : WordBases l P)

/-! ### Programs and their clean blocks -/

/-- **A program**: the bases at every subdivision and the numerators of the rounded matrices at the
leaves, over the denominator `1/g = 2^{gridExp l}`. -/
abbrev Program (l : ℕ) (P : ℕ → Type) : ℕ → Type
  | 0 => GMat (Ix (shp l) 0) (Ix (shp l) 0)
  | h + 1 => P h × (Cell (shp l) h → Program l P h)

/-- **The clean block of a program**, Eq. (240): at a leaf the rounded matrix, and at a
subdivision `Q_L† 𝒢(2α [C_{ij}]) Q_R`. -/
noncomputable def cleanBlock : (h : ℕ) → Program l P h → Mat (shp l) h
  | 0, x => val (gridExp l) x
  | h + 1, x => (W.node h x.1).Vᴴ * Sec2.Gmap (W.node h x.1).γ
      ((2 : ℂ) • ((alS l h : ℂ) • asm fun c => cleanBlock h (x.2 c))) * (W.node h x.1).W

/-- The rounded matrices at the leaves are contractions, as they are clean blocks of unitaries
(Lemma 5.4). -/
def LeafContractions : (h : ℕ) → Program l P h → Prop
  | 0, x => ‖val (gridExp l) x‖ ≤ 1
  | h + 1, x => ∀ c, LeafContractions h (x.2 c)

/-- The number of fractional bits of the argument of `𝒢` at height `h + 1`, from that of the
blocks: the factor `2α = 2^{-(jc+1)}`. -/
def argExp (l h e : ℕ) : ℕ := e + (jcL l h + 1)

/-- The number of fractional bits after the four-scale map at height `h + 1`. -/
def mapExp (l h e : ℕ) : ℕ := 2 ^ hcL l h * (3 * argExp l h e + 1) + 4

/-- **The number of fractional bits of a clean block at height `h`.** It is the same for every
program. -/
noncomputable def denExp (l : ℕ) : ℕ → ℕ
  | 0 => gridExp l
  | h + 1 => mapExp l h (denExp l h) + 8 * tW l * (uB l h + bB l h)

/-- **The recorded calculation of the clean block of a program**: at a subdivision the array of
the blocks, the four-scale map, and the two changes of basis. -/
noncomputable def blockCalc : (h : ℕ) → h ≤ kk l + 1 → Program l P h →
    Calc (GMat (Ix (shp l) h) (Ix (shp l) h))
  | 0, _, x => emit (gridExp l) x
  | h + 1, hh, x => do
      let C ← Calc.pi fun c => blockCalc h (Nat.le_of_succ_le hh) (x.2 c)
      let B ← emit (argExp l h (denExp l h))
        (Matrix.of fun p q => C (p.1, q.1) p.2 q.2 :
          GMat (Ix (shp l) (h + 1)) (Ix (shp l) (h + 1)))
      let G ← fourScaleC (argExp l h (denExp l h)) (Sec2.nodeCol (W.grp h)) B
      unchangeC (mapExp l h (denExp l h)) (W.layers h hh x.1).enc (8 * tW l)
        (W.layers h hh x.1).left (W.layers h hh x.1).right G

/-- **The recursion Eq. (246)** for the number of bits, `b_ℓ = 3 s_ℓ (b_{ℓ+1} + C n_d) + C n_d²`
with `b_{k+1} = log (1/g)`, in terms of the height. -/
noncomputable def bitBound (C l : ℕ) : ℕ → ℕ
  | 0 => gridExp l
  | h + 1 => 3 * 2 ^ hcL l h * (bitBound C l h + C * (l + 1)) + C * (l + 1) ^ 2

lemma bitBound_mono (C l : ℕ) : Monotone (bitBound C l) := by
  refine monotone_nat_of_le_succ fun h => ?_
  have h1 : 1 ≤ 2 ^ hcL l h := Nat.one_le_two_pow
  change _ ≤ 3 * 2 ^ hcL l h * (bitBound C l h + C * (l + 1)) + C * (l + 1) ^ 2
  nlinarith [Nat.zero_le (C * (l + 1)), Nat.zero_le (C * (l + 1) ^ 2), Nat.zero_le (bitBound C l h)]

/-- **Eq. (247)**: on iterating Eq. (246), `b₀ ≤ d^{9/14} poly(n_d)`. -/
theorem bitBound_le (C : ℕ) (hl : 4095 ≤ l) :
    (bitBound C l (kk l + 1) : ℝ) ≤
      (1536 * (126 + C + C) : ℝ) * ((2 : ℝ) ^ l) ^ ((9 : ℝ) / 14) * ((l + 1 : ℕ) : ℝ) ^ 16 := by
  have h : ∀ h, bitBound C l h ≤ CompilerMath.bBot C C l h := by
    intro h
    induction h with
    | zero => exact le_rfl
    | succ h ih =>
      have h1 : C * (l + 1) ^ 2 ≤ C * (l + 1) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right ih _)) h1
  exact (Nat.cast_le.2 (h _)).trans (CompilerMath.bBot_le_rpow hl)

/-! ### The calculation at one subdivision -/

/-- The colour parts of the array `2α [C_{ij}]` have norm at most `1/2` when the blocks are
contractions. -/
lemma norm_colour_part_le (hl : 4095 ≤ l) (h : ℕ) {C : Cell (shp l) h → Mat (shp l) h}
    (hC : ∀ c, ‖C c‖ ≤ 1) (t : Sec2.Col (hcL l h)) :
    ‖Sec2.cpart (Sec2.nodeCol (W.grp h)) t ((2 : ℂ) • ((alS l h : ℂ) • asm C))‖ ≤ 1 / 2 := by
  have ha : ‖(alS l h : ℂ)‖ = (1 / 2 : ℝ) ^ (jcL l h + 2) := by
    rw [Complex.norm_real, alS_eq hl h, Real.norm_of_nonneg (by positivity)]
  have hp := Sec2.norm_cpart_asm_le (W.grp h) (W.grp_card h) C zero_le_one hC t
  rw [Sec2.cpart_smul, Sec2.cpart_smul, norm_smul, norm_smul, ha, show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc 2 * ((1 / 2 : ℝ) ^ (jcL l h + 2) * ‖Sec2.cpart (Sec2.nodeCol (W.grp h)) t (asm C)‖)
      ≤ 2 * ((1 / 2 : ℝ) ^ (jcL l h + 2) * ((2 ^ jcL l h : ℕ) * 1)) := by gcongr
    _ = 1 / 2 := by
        have h2 : (2 : ℝ) ^ jcL l h ≠ 0 := by positivity
        push_cast
        rw [pow_add, _root_.one_div_pow]
        field_simp

/-- `b_ℓ` bounds everything formed at one subdivision. -/
lemma step_bits (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1)
    (ih : denExp l h ≤ bitBound 80 l h) :
    2 * (8 * tW l * (uB l h + bB l h)) + mapExp l h (denExp l h) +
      (2 * (uB l h + bB l h + 2) + 7) ≤ bitBound 80 l (h + 1) := by
  have h1 := CompileV3.uB_add_bB_le_l hl hh
  have h2 : jcL l h ≤ l := by
    have := hc_add_jc hl h
    have h3 : uu l (kk l - h) = uB l h := rfl
    omega
  have hN : 2 * (8 * tW l * (uB l h + bB l h)) ≤ 32 * (l + 1) ^ 2 := by
    unfold tW
    calc 2 * (8 * (2 * (l + 1)) * (uB l h + bB l h)) ≤ 2 * (8 * (2 * (l + 1)) * (l + 1)) := by
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 32 * (l + 1) ^ 2 := by ring
  have hm : mapExp l h (denExp l h) ≤ 3 * 2 ^ hcL l h * (bitBound 80 l h + 80 * (l + 1)) + 4 := by
    unfold mapExp argExp
    have : 3 * (denExp l h + (jcL l h + 1)) + 1 ≤ 3 * (bitBound 80 l h + 80 * (l + 1)) := by omega
    calc 2 ^ hcL l h * (3 * (denExp l h + (jcL l h + 1)) + 1) + 4
        ≤ 2 ^ hcL l h * (3 * (bitBound 80 l h + 80 * (l + 1))) + 4 := by gcongr
      _ = _ := by ring
  change _ ≤ 3 * 2 ^ hcL l h * (bitBound 80 l h + 80 * (l + 1)) + 80 * (l + 1) ^ 2
  nlinarith

/-- **The recorded calculation of the clean blocks.** For every program whose rounded matrices are
contractions, the result is exact, the clean block at every height is a contraction, and all the
binary numbers formed below height `h` fit in `b` bits, `b` the bound of Eq. (246). -/
theorem blockCalc_spec (hl : 4095 ≤ l) : ∀ (h : ℕ) (hh : h ≤ kk l + 1) (x : Program l P h),
    LeafContractions h x →
      val (denExp l h) (blockCalc W h hh x).out = cleanBlock W h x ∧
      ‖cleanBlock W h x‖ ≤ 1 ∧ denExp l h ≤ bitBound 80 l h ∧
      (blockCalc W h hh x).Fits (bitBound 80 l h)
  | 0, _, x, hx => ⟨rfl, hx, le_rfl, emit_fits le_rfl (bd_of_norm hx)⟩
  | h + 1, hh, x, hx => by
    have ih := fun c => blockCalc_spec hl h (Nat.le_of_succ_le hh) (x.2 c) (hx c)
    have hne : Nonempty (Cell (shp l) h) := ⟨(⟨0, (shp l).hR h⟩, ⟨0, (shp l).hR h⟩)⟩
    have hdb : denExp l h ≤ bitBound 80 l h := (ih hne.some).2.2.1
    have hs := step_bits hl hh hdb
    set C := fun c => (blockCalc W h (Nat.le_of_succ_le hh) (x.2 c)).out with hC
    set e := argExp l h (denExp l h) with he
    set E := mapExp l h (denExp l h) with hE
    set N := 8 * tW l * (uB l h + bB l h) with hN
    set B : GMat (Ix (shp l) (h + 1)) (Ix (shp l) (h + 1)) :=
      Matrix.of fun p q => C (p.1, q.1) p.2 q.2 with hBdef
    have hEe : e ≤ E := by
      have h1 : 1 ≤ 2 ^ hcL l h := Nat.one_le_two_pow
      rw [hE, mapExp, ← he]; nlinarith
    -- the argument of the four-scale map
    have hB1 : Bd (2 ^ denExp l h) B := fun p q => by
      have := (ih (p.1, q.1)).1
      exact (bd_of_norm (by rw [this]; exact (ih (p.1, q.1)).2.1)) p.2 q.2
    have hB2 : Bd (2 ^ e) B := hB1.mono (pow_le_pow_right₀ (by norm_num) (by rw [he, argExp]; omega))
    have hBv : val e B = (2 : ℂ) • ((alS l h : ℂ) • asm fun c => cleanBlock W h (x.2 c)) := by
      have h1 : val (denExp l h) B = asm fun c => cleanBlock W h (x.2 c) := by
        ext p q
        rw [asm_apply, ← (ih (p.1, q.1)).1]; rfl
      rw [he, argExp, val_shift, h1, smul_smul, alS_eq hl h]
      congr 1
      push_cast
      rw [_root_.one_div_pow, pow_add, pow_add]
      have h2 : (2 : ℂ) ^ jcL l h ≠ 0 := pow_ne_zero _ two_ne_zero
      field_simp
    have hBc : ∀ t, ‖Sec2.cpart (Sec2.nodeCol (W.grp h)) t (val e B)‖ ≤ 1 / 2 := fun t => by
      rw [hBv]; exact norm_colour_part_le W hl h (fun c => (ih c).2.1) t
    -- the four-scale map
    have hcard : 4 * Fintype.card (Ix (shp l) (h + 1)) ≤ 2 ^ (uB l h + bB l h + 2) := by
      rw [Fintype.card_congr (W.layers h hh x.1).enc]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [pow_add 2 (uB l h + bB l h) 2]; omega
    obtain ⟨v1, n1, f1⟩ := fourScaleC_spec (Sec2.nodeCol (W.grp h)) hB2 hBc hcard (by omega)
    -- the two changes of basis
    set G := (fourScaleC e (Sec2.nodeCol (W.grp h)) B).out with hG
    have v1' : val E G = Sec2.Gmap (Sec2.nodeCol (W.grp h)) (val e B) := v1
    have hGb : Bd (2 ^ E) G := bd_of_norm (by rw [v1']; exact n1)
    obtain ⟨v2, f2, _⟩ := unchangeC_spec (e := E) (b := bitBound 80 l (h + 1))
      (W.layers h hh x.1).enc (8 * tW l) (W.layers h hh x.1).left (W.layers h hh x.1).right hGb
      (by rw [← hN]; omega) (by rw [← hN]; omega)
    have hval : val (denExp l (h + 1)) (blockCalc W (h + 1) hh x).out = cleanBlock W (h + 1) x := by
      change val (E + N) (unchangeC E _ (8 * tW l) _ _ G).out = _
      rw [v2, v1', hBv, cleanBlock, W.node_V h hh, W.node_W h hh, W.node_γ]
    refine ⟨hval, ?_, by change E + N ≤ _; omega, ?_⟩
    · rw [cleanBlock, W.node_V h hh, W.node_W h hh, W.node_γ, ← hBv]
      have hU := l2_opNorm_le_one_of_unitary (layered_unitary (W.layers h hh x.1).enc (8 * tW l)
        (W.layers h hh x.1).left)
      have hU' := l2_opNorm_le_one_of_unitary (layered_unitary (W.layers h hh x.1).enc (8 * tW l)
        (W.layers h hh x.1).right)
      rw [← Matrix.l2_opNorm_conjTranspose] at hU
      calc _ ≤ ‖(layered (W.layers h hh x.1).enc (8 * tW l) (W.layers h hh x.1).left)ᴴ‖ *
              ‖Sec2.Gmap (Sec2.nodeCol (W.grp h)) (val e B)‖ *
              ‖layered (W.layers h hh x.1).enc (8 * tW l) (W.layers h hh x.1).right‖ :=
            (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    · have hmono : bitBound 80 l h ≤ bitBound 80 l (h + 1) := bitBound_mono 80 l (Nat.le_succ h)
      refine ((Calc.fits_pi fun c => (ih c).2.2.2).mono hmono).bind
        ((emit_fits (by omega) (hB2.mono (pow_le_pow_right₀ (by norm_num) (by omega)))).bind
        ((f1.mono ?_).bind f2))
      have : 2 ^ hcL l h * (3 * e + 1) + 4 = E := rfl
      omega

end Graded.Paper.BlockPrecision
