import GradedSynthesis.BankD.Groups
import GradedSynthesis.Bank.Batch

/-!
# The router of the bins

The positions `0, …, R − 1` of each side are split into `binsOf R = 2^{kB R}` bins of
`binSz R` consecutive positions (`bin`). If the `h` tiles of every group of a bank lie in distinct
bins on both sides (`BinsDistinct`), the tiles are routed by sending each tile to the intermediate
position of its bin:

* `bin_lt`: a bin is a number below `binsOf R`; `binCode p`: the `kB R`-bit binary encoding of the
  bin of `p` (`posIdx`; `binCode_apply`: bit `i` is `Nat.testBit (bin R p) i`);
* `binRouter R h hh`: `k = kB R`, and every link of position `p` leads to `binCode p`;
  **`tests_binRouter`**: it passes the routing tests (`BatchW.Tests`) of a bank with distinct
  bins, with link `0` on every list; **`binRouter_cost`**: `k 2^k ≤ R`;
* **`h_le_binsOf`**: a bank with distinct bins and `M ≥ 1` has `h ≤ binsOf R`;
* **`binSz_le`**: `binSz R ≤ 2 kB R + 4` (in fact `≤ 2 kB R + 2`, `binSz_le_two_mul_kB`), and
  `binSz_le_log`: `binSz R ≤ 2 log₂ R + 4`.
-/

namespace Graded

namespace BankD

open Finset Bank

/-! ### Bins -/

theorem binsOf_pos (R : ℕ) : 0 < binsOf R := by
  unfold binsOf
  positivity

theorem le_binSz_mul (R : ℕ) : R ≤ binSz R * binsOf R := by
  unfold binSz
  have hB := binsOf_pos R
  have := Nat.lt_div_mul_add (a := R + binsOf R - 1) hB
  omega

/-- **A bin is a number below `binsOf R`.** -/
theorem bin_lt {R : ℕ} (p : Fin R) : bin R p < binsOf R := by
  unfold bin
  have hs : 0 < binSz R := binSz_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) p.2)
  rw [Nat.div_lt_iff_lt_mul hs]
  calc (p : ℕ) < R := p.2
    _ ≤ binSz R * binsOf R := le_binSz_mul R
    _ = binsOf R * binSz R := mul_comm _ _

/-- `kB R 2^{kB R} ≤ R`. -/
theorem kB_mul_two_pow_le (R : ℕ) : kB R * 2 ^ kB R ≤ R :=
  Nat.findGreatest_spec (P := fun k => k * 2 ^ k ≤ R) (Nat.zero_le R) (by simp)

theorem kB_lt {R : ℕ} (hR : 1 ≤ R) : kB R < R := by
  have h1 : kB R ≤ R := Nat.findGreatest_le R
  rcases Nat.lt_or_ge (kB R) R with h | h
  · exact h
  · have he : kB R = R := le_antisymm h1 h
    have h2 := kB_mul_two_pow_le R
    rw [he] at h2
    have h3 : 2 ≤ 2 ^ R := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
    nlinarith

/-- **The bin size is at most `2 kB R + 2`.** -/
theorem binSz_le_two_mul_kB (R : ℕ) : binSz R ≤ 2 * kB R + 2 := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [binSz, binsOf, kB]
  have hlt : R < (kB R + 1) * 2 ^ (kB R + 1) :=
    not_le.1 (Nat.findGreatest_is_greatest (P := fun k => k * 2 ^ k ≤ R) (Nat.lt_succ_self _)
      (kB_lt hR))
  have hB := binsOf_pos R
  unfold binSz
  have e : (kB R + 1) * 2 ^ (kB R + 1) = (2 * kB R + 2) * binsOf R := by
    unfold binsOf
    ring
  rw [e] at hlt
  have : (R + binsOf R - 1) / binsOf R < 2 * kB R + 3 := by
    rw [Nat.div_lt_iff_lt_mul hB]
    have : (2 * kB R + 3) * binsOf R = (2 * kB R + 2) * binsOf R + binsOf R := by ring
    omega
  omega

/-- **The bin size is `O(log R)`**: `binSz R ≤ 2 kB R + 4`. -/
theorem binSz_le (R : ℕ) : binSz R ≤ 2 * kB R + 4 :=
  le_trans (binSz_le_two_mul_kB R) (by omega)

theorem kB_le_natLog (R : ℕ) : kB R ≤ Nat.log 2 R := by
  rcases Nat.eq_zero_or_pos (kB R) with h0 | hk
  · rw [h0]
    exact Nat.zero_le _
  · apply Nat.le_log_of_pow_le (by norm_num)
    calc 2 ^ kB R ≤ kB R * 2 ^ kB R := Nat.le_mul_of_pos_left _ hk
      _ ≤ R := kB_mul_two_pow_le R

/-- **The bin size in terms of `log₂ R`**: `binSz R ≤ 2 log₂ R + 4`. -/
theorem binSz_le_log (R : ℕ) : binSz R ≤ 2 * Nat.log 2 R + 4 :=
  le_trans (binSz_le R) (by have := kB_le_natLog R; omega)

/-! ### The router -/

/-- **The binary encoding of the bin of a position**: `kB R` bits, bit `i` the coefficient of
`2^i` (`posIdx`). -/
def binCode {R : ℕ} (p : Fin R) : Fin (kB R) → Bool := (posIdx (kB R)).symm ⟨bin R p, bin_lt p⟩

/-- `posIdx` numbers the positions by their binary value: bit `i` of the position numbered `v` is
`Nat.testBit v i`. -/
theorem posIdx_symm_apply (k v : ℕ) (hv : v < 2 ^ k) (i : Fin k) :
    (posIdx k).symm ⟨v, hv⟩ i = Nat.testBit v i := by
  have h := finFunctionFinEquiv_symm_apply_val (m := 2) (n := k) ⟨v, hv⟩ i
  simp only [posIdx, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.symm_symm,
    Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id] at *
  rw [Nat.testBit_eq_decide_div_mod_eq]
  generalize finFunctionFinEquiv.symm (⟨v, hv⟩ : Fin (2 ^ k)) i = w at h ⊢
  have hlt : v / 2 ^ (i : ℕ) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rcases w with ⟨w, hw2⟩
  simp only at h
  subst h
  have hc : v / 2 ^ (i : ℕ) % 2 = 0 ∨ v / 2 ^ (i : ℕ) % 2 = 1 := by omega
  rcases hc with h0 | h1
  · simp only [h0]
    rfl
  · simp only [h1]
    rfl

/-- **The bits of the code of a bin**: bit `i` of `binCode p` is bit `i` of `bin R p`. -/
theorem binCode_apply {R : ℕ} (p : Fin R) (i : Fin (kB R)) :
    binCode p i = Nat.testBit (bin R p) i :=
  posIdx_symm_apply _ _ _ i

theorem binCode_inj {R : ℕ} {p p' : Fin R} (h : binCode p = binCode p') : bin R p = bin R p' := by
  have := congrArg (posIdx (kB R)) h
  simp only [binCode, Equiv.apply_symm_apply, Fin.mk.injEq] at this
  exact this

/-- **The router of the bins**: `2^{kB R}` intermediate positions, and every link of position `p`
leads to the binary encoding of its bin (`binCode`). -/
def binRouter (R h : ℕ) (hh : h ≤ binsOf R) : Router R h where
  k := kB R
  nbr p _ := binCode p
  hh := hh

theorem binRouter_nbr (R h : ℕ) (hh : h ≤ binsOf R) (p : Fin R) (l : Fin 3) :
    (binRouter R h hh).nbr p l = binCode p := rfl

/-- **The router of the bins passes the tests** of a bank whose groups have their tiles in
distinct bins on both sides, with link `0` on every list. -/
theorem tests_binRouter {R M h : ℕ} {m : Fin M → Fin h → Fin R × Fin R} (hh : h ≤ binsOf R)
    (_hm : IsBank m) (hb : BinsDistinct m) : BatchW.Tests m (binRouter R h hh) := by
  intro a
  refine ⟨⟨fun _ => 0, fun j j' e => ?_⟩, ⟨fun _ => 0, fun j j' e => ?_⟩⟩
  · exact (hb a).1 (binCode_inj e)
  · exact (hb a).2 (binCode_inj e)

/-- **The cost of the router of the bins**: `k 2^k ≤ R`. -/
theorem binRouter_cost (R h : ℕ) (hh : h ≤ binsOf R) :
    (binRouter R h hh).k * 2 ^ (binRouter R h hh).k ≤ R :=
  kB_mul_two_pow_le R

/-- **A bank with distinct bins has at most `binsOf R` tiles per group**: the `h` tiles of a
group lie in `h` distinct bins among `binsOf R`. -/
theorem h_le_binsOf {R M h : ℕ} {m : Fin M → Fin h → Fin R × Fin R} (_hm : IsBank m)
    (hb : BinsDistinct m) (hM : 0 < M) : h ≤ binsOf R := by
  have hinj : Function.Injective fun k : Fin h =>
      (⟨bin R (m ⟨0, hM⟩ k).1, bin_lt _⟩ : Fin (binsOf R)) := by
    intro k k' hkk'
    exact (hb ⟨0, hM⟩).1 (congrArg Fin.val hkk')
  simpa using Fintype.card_le_of_injective _ hinj

end BankD

end Graded
