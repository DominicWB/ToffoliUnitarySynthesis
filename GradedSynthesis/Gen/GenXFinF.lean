import GradedSynthesis.Gen.GenXFinE

/-!
# Two operand bounds of the invocations of the implemented algorithm

The placement of the child calls of an invocation reads the call wires of the children, at the
child label width `Lch = Li + Lin (h + 1) + 1`, and the compact addresses of the inner labels from
the plan data. This file shows that the number of these call wires fits the bit length `ZF N p`
(`DW_Lch_lt`) and that the address reads cost at most `cAt l (ZF N p)` (`plIX_eIn_cost`).
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

open Exec Graded.Level Graded.Level.Pub Graded.Depth Graded.Upper Graded.Round Graded.Algo

namespace GX

/-- **The call wires of the children of an invocation fit the bit length.** -/
lemma DW_Lch_lt (N p : ℕ) {h Li : ℕ} (hh : h ≤ kk (Algo.X.lN N)) (hLi : Li ≤ Algo.X.lN N + 1) :
    DW (Algo.X.lN N) h (LrX p) (LcX p) (Lch (plan (Algo.X.lN N)) h Li) < 2 ^ ZF N p := by
  have hl : 4095 ≤ Algo.X.lN N := Algo.hlN N
  apply lt_ZF
  have h1 := Crude.card_CW_le hl (h := h) (by omega) (LrX p) (LcX p)
    (Lch (plan (Algo.X.lN N)) h Li)
  have h2 := Crude.Lin_le hl (h + 1)
  have hL : LrX p + LcX p = kOf p + 1 := by unfold LrX LcX; omega
  set d : ℕ := 2 ^ Algo.X.lN N with hd
  set e : ℕ := 2 ^ (kOf p + 1) with he
  have hd1 : 1 ≤ d := Nat.one_le_two_pow
  have he1 : 1 ≤ e := Nat.one_le_two_pow
  have hC : 1 ≤ Crude.C₀ := Crude.one_le_C₀
  have e3 : 4 * d ^ 3 * e = 2 ^ (2 + Algo.X.lN N * 3 + (kOf p + 1)) := by
    rw [hd, he, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
  have h3 : 2 ^ (LrX p + LcX p + Lch (plan (Algo.X.lN N)) h Li) ≤ 4 * d ^ 3 * e := by
    rw [e3]
    exact Nat.pow_le_pow_right (by norm_num) (by unfold Lch; omega)
  have h5 : Rk.card ((plan (Algo.X.lN N)).CW h (LrX p) (LcX p) (Lch (plan (Algo.X.lN N)) h Li)
      (ScX (plan (Algo.X.lN N)) h (LrX p) (LcX p) (Lch (plan (Algo.X.lN N)) h Li))) ≤
      2 ^ 8 * Crude.C₀ ^ 2 * d ^ 5 * (4 * d ^ 3 * e) :=
    h1.trans (Nat.mul_le_mul_left _ h3)
  have h6 : 2 ^ 8 * Crude.C₀ ^ 2 * d ^ 5 * (4 * d ^ 3 * e) ≤
      Crude.XB (Algo.X.lN N) (kOf p + 1) * d ^ 2 := by
    calc 2 ^ 8 * Crude.C₀ ^ 2 * d ^ 5 * (4 * d ^ 3 * e) = 1024 * (Crude.C₀ ^ 2 * d ^ 8 * e) := by
          ring
      _ ≤ 16384 * (Crude.C₀ ^ 2 * d ^ 8 * e) := Nat.mul_le_mul_right _ (by norm_num)
      _ = Crude.XB (Algo.X.lN N) (kOf p + 1) * d ^ 2 := by unfold Crude.XB; rw [← hd, ← he]; ring
  have h7 : d ^ 2 ≤ Crude.XB (Algo.X.lN N) (kOf p + 1) := by
    have a1 : d ^ 2 ≤ d ^ 6 := Nat.pow_le_pow_right hd1 (by norm_num)
    have a2 : d ^ 6 ≤ Crude.C₀ ^ 2 * d ^ 6 * e := by
      have : 1 ≤ Crude.C₀ ^ 2 := Nat.one_le_pow _ _ hC
      calc d ^ 6 = 1 * d ^ 6 * 1 := by ring
        _ ≤ Crude.C₀ ^ 2 * d ^ 6 * e := Nat.mul_le_mul (Nat.mul_le_mul_right _ this) he1
    unfold Crude.XB
    rw [← hd, ← he]
    omega
  have h8 : Crude.XB (Algo.X.lN N) (kOf p + 1) * d ^ 2 ≤
      Crude.XB (Algo.X.lN N) (kOf p + 1) ^ 4 := by
    have hX : 1 ≤ Crude.XB (Algo.X.lN N) (kOf p + 1) := le_trans (Nat.one_le_pow _ _ (by omega)) h7
    calc Crude.XB (Algo.X.lN N) (kOf p + 1) * d ^ 2 ≤
        Crude.XB (Algo.X.lN N) (kOf p + 1) * Crude.XB (Algo.X.lN N) (kOf p + 1) :=
          Nat.mul_le_mul_left _ h7
      _ = Crude.XB (Algo.X.lN N) (kOf p + 1) ^ 2 := by ring
      _ ≤ Crude.XB (Algo.X.lN N) (kOf p + 1) ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  unfold DW
  exact h5.trans (h6.trans h8)

/-- **The reads of the compact addresses of the inner labels** cost at most `cAt l (ZF N p)`. -/
lemma plIX_eIn_cost (N p h : ℕ) (hh : h ≤ kk (Algo.X.lN N)) (i : ℕ) :
    ((plIX N h).eIn i).cost ≤ Plan.cAt (Algo.X.lN N) (ZF N p) := by
  have hl : 4095 ≤ Algo.X.lN N := Algo.hlN N
  have hT := Plan.top_eq_kk (l := Algo.X.lN N) hl
  exact (Plan.planI_costAt (l := Algo.X.lN N) hl (Zpl_le_ZF N p) (h := h)
    (by rw [hT]; exact hh)).eIn i

end GX

end Gen

end Graded
