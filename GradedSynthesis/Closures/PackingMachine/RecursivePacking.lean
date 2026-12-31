import GradedSynthesis.Closures.InducedMatchings.Main
import GradedSynthesis.Closures.PackingMachine.Table
import GradedSynthesis.Closures.PackingMachine.DisjointBlocks
import GradedSynthesis.Level.WLevel

/-!
# Packing the matrices for one colour on the bit machine (Lemma 7.2)

At a depth `j < k` of the schedule for `d = 2 ^ l` the `M_j = D_j² / s_j` cells of one colour are
divided into `M = M_j / q_j²` groups of `q_j²` cells, and each group needs
`h = (q_j² + 2 q_j) L_{j+1}` matrices. In the notation of the package `D_j = 2 ^ uu l j`,
`M_j = 2 ^ ae l j`, `q_j = qq l j`, `L_j = HH l j`, `M = 2 ^ ge l j` and `h = hv l j`.

`recursive_packing_machine` is Lemma 7.2 with the last sentence proved on the finite bit machine
`Graded.BitWhile`: one deterministic program, fixed before `d` and the depth, reads `M` and `h` and
writes the graph, the ordering of the edges in each matching and the routing settings, with bit
cost polynomial in `M h`. The packing bound and the routing hold for the graph that it writes.

For large `D_j` the graph is that of Lemma 6.2 with `θ = 1 / 1000`, found by the program of
`InducedMatchings.packing_and_routing`. Only finitely many pairs `(M, h)` lie below the threshold.
For these the program contains a table of graphs with disjoint blocks (`blockBank`), whose loss is
at most a constant.
-/

namespace Graded.Paper.PackingMachine

open Finset Depth Level.Pub Graded.BankDet Graded.BitWhile Graded.Paper.InducedMatchings

/-- `D_j² ≤ Q² = M h`. -/
private lemma split_sq_le {l j : ℕ} (hl : 4095 ≤ l) (hj : j < kk l) :
    ((2 : ℝ) ^ uu l j) ^ 2 ≤ (2 : ℝ) ^ ge l j * hv l j := by
  rw [← pow_mul, mul_comm (uu l j)]
  exact_mod_cast two_pow_le_Gh hl hj

/-- For each bound on `D_j` only finitely many pairs `(M, h)` occur in the schedule. -/
private lemma groups_le {l j U : ℕ} (hl : 4095 ≤ l) (hj : j < kk l) (hu : uu l j < U) :
    2 ^ ge l j ≤ 2 ^ (5 * U + 2) ∧ hv l j ≤ 2 ^ (5 * U + 2) := by
  have h2 := ee_le_ae hl hj.le
  have h3 := fc_le hl (j := j + 1) (by omega)
  have h4 := (ratios hl).hi j hj
  have h5 : ae l j ≤ 2 * uu l j := by unfold ae; omega
  have h6 : ge l j ≤ ae l j := by unfold ge; omega
  exact ⟨Nat.pow_le_pow_right (by norm_num) (by omega),
    (hv_le hl hj).trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

/-- The length of the input is polynomial in `M h`. -/
private lemma bitLen_pairVal_le {M h : ℕ} (hM : 0 < M) (hh : 0 < h) :
    (pairVal M h).bitLen ≤ (M * h + 2) ^ 3 := by
  have h1 : (pairVal M h).bitLen = M.size + h.size + 7 := by
    simp [pairVal, valOfPair, valOfNat]
    omega
  have h2 := nat_size_le_self' M
  have h3 := nat_size_le_self' h
  have h4 : M + h ≤ M * h + 1 := by nlinarith
  have h5 : 9 ≤ (M * h + 2) ^ 2 := by nlinarith [Nat.mul_pos hM hh]
  calc (pairVal M h).bitLen ≤ (M * h + 2) * 9 := by omega
    _ ≤ (M * h + 2) * (M * h + 2) ^ 2 := Nat.mul_le_mul_left _ h5
    _ = _ := by ring

/-- The cost of the table and of the program is polynomial in `M h`. -/
private lemma cost_le {M h : ℕ} (hM : 0 < M) (hh : 0 < h) (c d : ℕ) :
    c * (pairVal M h).bitLen + polyBd d (M * h) ≤ polyBd (d + c + 4) (M * h) := by
  unfold polyBd
  set X := M * h + 2 with hX
  have hX2 : 2 ≤ X := by omega
  have h1 : c ≤ X ^ c := (Nat.lt_pow_self (by omega)).le
  have h2 : c * (pairVal M h).bitLen ≤ X ^ (d + c + 3) :=
    calc c * (pairVal M h).bitLen ≤ X ^ c * X ^ 3 :=
          Nat.mul_le_mul h1 (bitLen_pairVal_le hM hh)
      _ = X ^ (c + 3) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : X ^ d ≤ X ^ (d + c + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : X ^ (d + c + 3) * 2 ≤ X ^ (d + c + 4) := by
    rw [pow_succ X (d + c + 3)]
    exact Nat.mul_le_mul_left _ hX2
  omega

/-- **Lemma 7.2 (packing the matrices for one colour), on the bit machine.** There are one
deterministic program `prog` for the bit machine and constants `C_*, γ' > 0`, `e` and `K` such that
for every `d = 2 ^ l` with `l ≥ 4095` and every depth `0 ≤ j < k`:

* `q_j²` divides `M_j`; the number of groups is `M = M_j / q_j²` and the number of matrices per
  group is `h = (q_j² + 2 q_j) L_{j+1}`;
* on the input `(M, h)` the program halts after at most `(M h + 2) ^ e` bit operations, which
  include reading the input and writing the output, and returns a graph `b` with `R` vertices on
  each side, the ordering `b.m` of the edges in each matching and the routing settings;
* the matchings `b.m` are `M` edge-disjoint induced matchings of size `h`;
* `1 ≤ R² / Q² ≤ 1 + C_* D_j ^ (-γ')` with `Q² = M h`;
* for every register width `w > 0` the settings route `h` ordered pairs of `w`-qubit registers to
  the endpoints of the selected matching and erase the copies after a diagonal phase, with at most
  `K w R` elementary operations and qubits and at most `K R` control bits (`Routes`).

The program and the constants depend on neither `d` nor the depth. -/
theorem recursive_packing_machine :
    ∃ (prog : DetProg) (e K : ℕ) (Cstar γ' : ℝ), 0 < Cstar ∧ 0 < γ' ∧
      ∀ l j : ℕ, 4095 ≤ l → j < kk l →
        qq l j ^ 2 ∣ 2 ^ ae l j ∧
        2 ^ ge l j = 2 ^ ae l j / qq l j ^ 2 ∧
        hv l j = (qq l j ^ 2 + 2 * qq l j) * HH l (j + 1) ∧
        ∃ b : PackedBank (2 ^ ge l j) (hv l j),
          Runs prog (pairVal (2 ^ ge l j) (hv l j)) (outVal (some b))
            (polyBd e (2 ^ ge l j * hv l j)) ∧
          Bank.IsBank b.m ∧
          (∃ G : InducedMatchings b.R (2 ^ ge l j) (hv l j),
            ∀ a i, b.m a i = (G.left a i, G.right a i)) ∧
          1 ≤ (b.R : ℝ) ^ 2 / ((2 : ℝ) ^ ge l j * hv l j) ∧
          (b.R : ℝ) ^ 2 / ((2 : ℝ) ^ ge l j * hv l j) ≤
            1 + Cstar * ((2 : ℝ) ^ uu l j) ^ (-γ') ∧
          ∀ w, 0 < w → Routes b w K := by
  obtain ⟨P, d, K₁, Q₀, γ, A, hγ, hP⟩ :=
    packing_and_routing (1 / 1000) (by norm_num) (by norm_num)
  set U : ℕ := max U₀ ⌈Q₀⌉₊ with hU
  set W : ℕ := 2 ^ (5 * U + 2) with hW
  have hW1 : 1 ≤ W := Nat.one_le_two_pow
  obtain ⟨prog, c, hin, hout⟩ := exists_prog_with_table P
    (fun p : ℕ × ℕ => outVal (some (blockBank p.1 p.2))) pairVal_inj
    (range (W + 1) ×ˢ range (W + 1)).toList
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW1
  have hB0 : 0 < ((W : ℝ) * 2 ^ W) ^ 2 * ((W : ℝ) * W) ^ γ := by positivity
  have hA0 : 0 ≤ 2 * |A| + A ^ 2 := by positivity
  refine ⟨prog, d + c + 4, max K₁ (37 * (W + 1) + 8),
    2 * |A| + A ^ 2 + ((W : ℝ) * 2 ^ W) ^ 2 * ((W : ℝ) * W) ^ γ, γ, by linarith, hγ,
    fun l j hl hj => ⟨qq_sq_dvd hl hj.le, ?_, by rw [hv_eq]; ring, ?_⟩⟩
  · rw [← G_mul_qq_sq hl hj.le, Nat.mul_div_cancel _ (pow_pos (qq_pos l j) 2)]
  have hD := split_sq_le hl hj
  have hgr := fun hu => groups_le (U := U) hl hj hu
  have hh0 := hv_pos l j
  have hM0 : 0 < 2 ^ ge l j := Nat.two_pow_pos _
  have hlarge : U₀ ≤ uu l j → (hv l j : ℝ) ≤
      Real.sqrt (((2 ^ ge l j : ℕ) : ℝ) * hv l j) ^ (1 - (((1 / 1000 : ℚ)) : ℝ)) := fun hu => by
    have h1 := le_rpow_of_theta (by positivity : (0 : ℝ) < 2 ^ ge l j)
      (by exact_mod_cast hh0) (sharpHyp_of_large hl hj hu).2.2
    have h2 : (((1 / 1000 : ℚ)) : ℝ) = θp := by norm_num [θp]
    rw [h2]
    push_cast
    exact h1
  have hMcast : ((2 ^ ge l j : ℕ) : ℝ) = (2 : ℝ) ^ ge l j := by push_cast; rfl
  generalize hv l j = h at *
  rw [← hMcast] at hD ⊢
  generalize 2 ^ ge l j = M at *
  have hD1 : (1 : ℝ) ≤ 2 ^ uu l j := one_le_pow₀ (by norm_num)
  have huD : (uu l j : ℝ) ≤ 2 ^ uu l j := by exact_mod_cast (Nat.lt_two_pow_self (n := uu l j)).le
  generalize (2 : ℝ) ^ uu l j = D at *
  have hD0 : 0 < D := by linarith
  have hX0 : (0 : ℝ) < M * h := by positivity
  have hX1 : (1 : ℝ) ≤ M * h := by exact_mod_cast Nat.mul_pos hM0 hh0
  set y : ℝ := D ^ (-γ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hD0 _
  have hy1 : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD1 (by linarith)
  by_cases hS : (M, h) ∈ (range (W + 1) ×ˢ range (W + 1)).toList
  · -- the table of graphs with disjoint blocks
    have hMh := hS
    simp only [Finset.mem_toList, Finset.mem_product, Finset.mem_range] at hMh
    have hMW : M ≤ W := by omega
    have hhW : h ≤ W := by omega
    refine ⟨blockBank M h, (hin _ hS).mono ?_, blockBank_isBank M h,
      ⟨(blockBank_isBank M h).toInduced, fun _ _ => rfl⟩, ?_, ?_,
      fun w hw => routes_mono (blockBank_routes hM0 hhW hw) (le_max_right _ _)⟩
    · exact (Nat.le_add_right _ _).trans (cost_le hM0 hh0 c d)
    · rw [one_le_div hX0, blockBank_R]
      have h1 : M * h ≤ (M * 2 ^ h) ^ 2 := by
        have h2 : h ≤ 2 ^ h := Nat.lt_two_pow_self.le
        have h3 : M * h ≤ M * 2 ^ h := Nat.mul_le_mul_left _ h2
        exact h3.trans (Nat.le_self_pow (by norm_num) _)
      exact_mod_cast h1
    · have h1 : (((blockBank M h).R : ℝ)) ≤ (W : ℝ) * 2 ^ W := by
        rw [blockBank_R]
        exact_mod_cast Nat.mul_le_mul hMW (Nat.pow_le_pow_right (by norm_num) hhW)
      have h2 : ((blockBank M h).R : ℝ) ^ 2 / (M * h) ≤ ((W : ℝ) * 2 ^ W) ^ 2 :=
        (div_le_self (sq_nonneg _) hX1).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2)
      have h3 : D ≤ (W : ℝ) * W := by
        have h4 : (M : ℝ) * h ≤ (W : ℝ) * W := by exact_mod_cast Nat.mul_le_mul hMW hhW
        nlinarith
      have h5 : 1 ≤ ((W : ℝ) * W) ^ γ * y := by
        have h6 : D ^ γ * y = 1 := by
          rw [hy, ← Real.rpow_add hD0, add_neg_cancel, Real.rpow_zero]
        rw [← h6]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hD0.le h3 hγ.le) hy0.le
      have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg ((W : ℝ) * 2 ^ W))
      have h8 := mul_nonneg hA0 hy0.le
      calc ((blockBank M h).R : ℝ) ^ 2 / (M * h) ≤ ((W : ℝ) * 2 ^ W) ^ 2 * 1 := by linarith
        _ ≤ 1 + ((2 * |A| + A ^ 2) * y +
            ((W : ℝ) * 2 ^ W) ^ 2 * (((W : ℝ) * W) ^ γ * y)) := by linarith
        _ = _ := by ring
  · -- the graph of Lemma 6.2
    have hu : U ≤ uu l j := by
      by_contra hlt
      have h1 := hgr (not_le.1 hlt)
      refine hS ?_
      simp only [Finset.mem_toList, Finset.mem_product, Finset.mem_range]
      omega
    have hDQ : D ≤ Real.sqrt ((M : ℝ) * h) := Real.le_sqrt_of_sq_le hD
    have hQ₀ : Q₀ ≤ Real.sqrt ((M : ℝ) * h) := by
      have h1 : (⌈Q₀⌉₊ : ℝ) ≤ uu l j := by exact_mod_cast (le_max_right _ _).trans hu
      linarith [Nat.le_ceil Q₀]
    obtain ⟨b, hR1, hR2, hbank, -, hrt, hrun⟩ := hP M h hM0 hh0 hQ₀
      (hlarge ((le_max_left _ _).trans hu))
    have hsX : Real.sqrt ((M : ℝ) * h) ^ 2 = M * h := Real.sq_sqrt hX0.le
    refine ⟨b, (hout _ hS _ _ hrun).mono (cost_le hM0 hh0 c d), hbank,
      ⟨hbank.toInduced, fun _ _ => rfl⟩, ?_, ?_,
      fun w hw => routes_mono (hrt w hw) (le_max_left _ _)⟩
    · rw [one_le_div hX0, ← hsX]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hR1 2
    · have hyQ : Real.sqrt ((M : ℝ) * h) ^ (-γ) ≤ y :=
        Real.rpow_le_rpow_of_nonpos hD0 hDQ (by linarith)
      have hz0 : 0 ≤ Real.sqrt ((M : ℝ) * h) ^ (-γ) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
      have hAy : A * Real.sqrt ((M : ℝ) * h) ^ (-γ) ≤ |A| * y :=
        (mul_le_mul_of_nonneg_right (le_abs_self A) hz0).trans
          (mul_le_mul_of_nonneg_left hyQ (abs_nonneg A))
      have hRy : (b.R : ℝ) ≤ (1 + |A| * y) * Real.sqrt ((M : ℝ) * h) :=
        hR2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
      rw [div_le_iff₀ hX0]
      calc (b.R : ℝ) ^ 2 ≤ ((1 + |A| * y) * Real.sqrt ((M : ℝ) * h)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hRy 2
        _ = (1 + |A| * y) ^ 2 * (M * h) := by rw [mul_pow, hsX]
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hX0.le
          have h1 : A ^ 2 * (y * y) ≤ A ^ 2 * y :=
            mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
          have h2 := mul_nonneg hB0.le hy0.le
          calc (1 + |A| * y) ^ 2 = 1 + 2 * |A| * y + |A| ^ 2 * (y * y) := by ring
            _ = 1 + 2 * |A| * y + A ^ 2 * (y * y) := by rw [sq_abs]
            _ ≤ 1 + 2 * |A| * y + A ^ 2 * y +
                ((W : ℝ) * 2 ^ W) ^ 2 * ((W : ℝ) * W) ^ γ * y := by linarith
            _ = _ := by ring

end Graded.Paper.PackingMachine
