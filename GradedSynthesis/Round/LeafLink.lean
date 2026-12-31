import GradedSynthesis.Micro.LeafCirc
import GradedSynthesis.Round.FinCore

/-!
# The leaf circuit in the finite program, and the sizes of the leaf lookup (Section 7.1)

* `implements_leafCircL_decU`: at the layout `l ≥ 4095` the elementary leaf circuit
  (`Micro.leafCircB` with `bexp l`, the grid exponent and `K = 21 b²`) implements the mode
  selection of the **height-zero branch of `Round.decU`**, i.e. of the decoded leaf operator of
  every leaf string of a finite description.
* `sq_21b3_le`: `(21 b³)² ≤ d`, i.e. `21 b³ ≤ √d` for `l ≥ 4095`.
* `KL_le_Mk`: for `l ≥ 4095`, at the last internal level each colour has `M_k = D_k²/s_k = 2^{MkExp l}`
  alternatives, and `K = 21 b² ≤ M_k`; also `D_k ≤ M_k` and `√d ≤ b D_k` (`Dk_le_Mk`,
  `sqrt_d_le_b_Dk`).
* `lookup_split`: **the exact split (186)**. For `M = 2^r` strings of `1 ≤ K ≤ M` bits, the least `a`
  with `M ≤ 2K·4^a` gives `μ = 2^a` low indices; both widths `M/μ` and `μK` have square at most
  `2MK`, so `w = max (M/μ, μK) ≤ √(2MK)`.
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace Round

open Prog Logical Sec5 Depth Precision

variable {l : ℕ}

/-! ### The leaf circuit and the finite descriptions -/

/-- The elementary leaf circuit of the layout at `l`. -/
noncomputable abbrev leafCircL (l : ℕ) :
    Circ (Micro.PL (bexp l) (gridExp l) (KL l) ⊕ Fin (Micro.tL (bexp l) (gridExp l) (KL l))) :=
  Micro.leafCircB (bexp l) (gridExp l) (KL l)

/-- For `l ≥ 4095`, **the leaf circuit implements the height-zero branch of the decoding**: forward, adjoint and
disabled modes of `Round.decU hl 0 x` for every leaf string `x` of a finite description. -/
theorem implements_leafCircL_decU (F : SeedFamily l) (hl : 4095 ≤ l) :
    Implements (leafCircL l)
      (cleanEmb (Micro.PL (bexp l) (gridExp l) (KL l)) (Fin (Micro.tL (bexp l) (gridExp l) (KL l))))
      (modeSelect fun x : Bits (Fin (KL l)) => decU (F := F) hl 0 x) :=
  Micro.implements_leafCircB (bexp l) (gridExp l) (KL l)

theorem elem_leafCircL (l : ℕ) : (leafCircL l).Elem := Micro.elem_leafCircB _ _ _

/-! ### The sizes at the last internal level -/

/-- **`21 b³ ≤ √d`**: `(21 b³)² ≤ 2^l` for `l ≥ 4095`. -/
theorem sq_21b3_le (hl : 4095 ≤ l) : (21 * (2 ^ bexp l) ^ 3) ^ 2 ≤ 2 ^ l := by
  have h1 := bexp_small hl
  have h2 : 10 + 6 * bexp l ≤ l := by omega
  calc (21 * (2 ^ bexp l) ^ 3) ^ 2 = 441 * 2 ^ (6 * bexp l) := by ring
    _ ≤ 2 ^ 10 * 2 ^ (6 * bexp l) := by gcongr; norm_num
    _ = 2 ^ (10 + 6 * bexp l) := by rw [pow_add]
    _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) h2

/-- The exponent of the number of alternatives per colour at the last internal level,
`M_k = D_k² / s_k = 2^{2 u_k − log s_k}`. -/
def MkExp (l : ℕ) : ℕ := 2 * uu l (kk l) - ff (uu l (kk l))

lemma uu_kk_eq (l : ℕ) : uu l (kk l) = l - LL l - bexp l := by
  unfold uu
  rw [if_neg (lt_irrefl _)]

lemma uu_kk_ge (hl : 4095 ≤ l) : 36 ≤ uu l (kk l) :=
  (ratios hl).le _ le_rfl

/-- **`D_k ≤ M_k`**: the colour exponent is at most the split exponent. -/
theorem Dk_le_Mk (hl : 4095 ≤ l) : uu l (kk l) ≤ MkExp l := by
  have := ff_le (uu_kk_ge hl)
  unfold MkExp
  omega

/-- **`√d ≤ b D_k`**: `2^l ≤ (b D_k)²`. -/
theorem sqrt_d_le_b_Dk (hl : 4095 ≤ l) : 2 ^ l ≤ (2 ^ bexp l * 2 ^ uu l (kk l)) ^ 2 := by
  rw [uu_kk_eq l]
  have h1 := LL_le l
  have h2 := bexp_lt hl
  rw [← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **`K ≤ M_k`**: the leaf strings of `21 b²` bits are at most as many as the alternatives per
colour at the last internal level. -/
theorem KL_le_Mk (hl : 4095 ≤ l) : KL l ≤ 2 ^ MkExp l := by
  have h1 := bexp_small hl
  have h2 := LL_le l
  have h3 := Dk_le_Mk hl
  have h4 : 5 + 2 * bexp l ≤ uu l (kk l) := by rw [uu_kk_eq l]; omega
  unfold KL
  calc 21 * (2 ^ bexp l) ^ 2 ≤ 2 ^ 5 * 2 ^ (2 * bexp l) := by rw [← pow_mul, mul_comm (bexp l)]; gcongr; norm_num
    _ = 2 ^ (5 + 2 * bexp l) := by rw [pow_add]
    _ ≤ 2 ^ MkExp l := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ### The exact split (186) -/

/-- **The exact split (186).** For `M = 2^r` strings of `K` bits with `1 ≤ K ≤ M`, the least `a`
with `M ≤ 2K·4^a` (`μ = 2^a` low indices) gives high width `M/μ = 2^{r-a}` and low width `μK`,
both with square at most `2MK`. -/
theorem lookup_split (r K : ℕ) (hK : 1 ≤ K) (hKM : K ≤ 2 ^ r) :
    ∃ a ≤ r, 2 ^ r ≤ 2 * K * 4 ^ a ∧ (∀ a' < a, 2 * K * 4 ^ a' < 2 ^ r) ∧
      (2 ^ (r - a)) ^ 2 ≤ 2 * 2 ^ r * K ∧ (2 ^ a * K) ^ 2 ≤ 2 * 2 ^ r * K := by
  have hex : ∃ a, 2 ^ r ≤ 2 * K * 4 ^ a := by
    refine ⟨r, ?_⟩
    have : 2 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by norm_num) r
    calc 2 ^ r ≤ 4 ^ r := this
      _ ≤ 2 * K * 4 ^ r := Nat.le_mul_of_pos_left _ (by omega)
  classical
  set a := Nat.find hex with ha
  have hP : 2 ^ r ≤ 2 * K * 4 ^ a := Nat.find_spec hex
  have hmin : ∀ a' < a, 2 * K * 4 ^ a' < 2 ^ r := fun a' h' => by
    have := Nat.find_min hex h'
    omega
  have har : a ≤ r := Nat.find_min' hex (by
    have : 2 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by norm_num) r
    calc 2 ^ r ≤ 4 ^ r := this
      _ ≤ 2 * K * 4 ^ r := Nat.le_mul_of_pos_left _ (by omega))
  have h4 : ∀ n, (4 : ℕ) ^ n = 2 ^ n * 2 ^ n := fun n => by
    rw [← mul_pow]; norm_num
  refine ⟨a, har, hP, hmin, ?_, ?_⟩
  · -- `(2^{r-a})² · 4^a = 4^r ≤ 2K 4^a 2^r`
    have e : 2 ^ r = 2 ^ (r - a) * 2 ^ a := by rw [← pow_add, Nat.sub_add_cancel har]
    have h1 : 2 ^ (r - a) * 2 ^ (r - a) * (2 ^ a * 2 ^ a) ≤ 2 * K * (2 ^ a * 2 ^ a) * 2 ^ r := by
      calc 2 ^ (r - a) * 2 ^ (r - a) * (2 ^ a * 2 ^ a) = 2 ^ r * 2 ^ r := by rw [e]; ring
        _ ≤ 2 * K * 4 ^ a * 2 ^ r := Nat.mul_le_mul_right _ hP
        _ = 2 * K * (2 ^ a * 2 ^ a) * 2 ^ r := by rw [h4]
    have hpos : 0 < 2 ^ a * 2 ^ a := by positivity
    have h2 : 2 ^ (r - a) * 2 ^ (r - a) ≤ 2 * K * 2 ^ r := by
      have : 2 ^ (r - a) * 2 ^ (r - a) * (2 ^ a * 2 ^ a) ≤ 2 * K * 2 ^ r * (2 ^ a * 2 ^ a) := by
        calc _ ≤ 2 * K * (2 ^ a * 2 ^ a) * 2 ^ r := h1
          _ = 2 * K * 2 ^ r * (2 ^ a * 2 ^ a) := by ring
      exact Nat.le_of_mul_le_mul_right this hpos
    calc (2 ^ (r - a)) ^ 2 = 2 ^ (r - a) * 2 ^ (r - a) := by ring
      _ ≤ 2 * K * 2 ^ r := h2
      _ = 2 * 2 ^ r * K := by ring
  · rcases Nat.eq_zero_or_pos a with h0 | hpos
    · rw [h0]
      calc (2 ^ 0 * K) ^ 2 = K * K := by ring
        _ ≤ 2 * 2 ^ r * K := Nat.mul_le_mul_right _ (by omega)
    · have hlt := hmin (a - 1) (by omega)
      have e : 4 ^ a = 4 * 4 ^ (a - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h1 : K * 4 ^ a < 2 * 2 ^ r := by
        calc K * 4 ^ a = 2 * (2 * K * 4 ^ (a - 1)) := by rw [e]; ring
          _ < 2 * 2 ^ r := (Nat.mul_lt_mul_left (by norm_num : 0 < 2)).2 hlt
      calc (2 ^ a * K) ^ 2 = K * (4 ^ a * K) := by rw [h4]; ring
        _ = K * (K * 4 ^ a) := by ring
        _ ≤ K * (2 * 2 ^ r) := Nat.mul_le_mul_left _ h1.le
        _ = 2 * 2 ^ r * K := by ring

end Round

end Graded
