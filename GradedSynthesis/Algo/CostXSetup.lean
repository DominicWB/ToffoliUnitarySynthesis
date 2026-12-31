import GradedSynthesis.Algo.TrialX
import GradedSynthesis.Algo.CostXTree

/-!
# The setup and the cap of the implemented compiler cost polynomially (Theorem 2.2)

The implemented compiler of Theorem 2.2 first computes, by counted operations, the layout
`q(N)`, the common exponent `E_r` of the root targets and the numerators of the initial target
(`setupXC`, `Algo/TrialX.lean`), and the cap `capX N p = kOf p + 3 q(N) + 3` of one trial
(`capXC`). Their counts are bounded by `qOfC_cost_le`, `ErC_cost_le` (`Algo/XPub.lean`),
`initXC_cost_le` (`Algo/XInit.lean`) and `kOfC_cost_le`; every quantity in these bounds is at most
a power of `Z = d⁵ (p + |M| + 2)`, `d = 2^{q(N)} ≤ 2^{4095} N` (`Algo/Final.lean`).

* `setupXC_cost_le_Z`, **`setupXC_cost_le_poly`**: the setup costs at most `Z^{32}`, hence at most
  `c_N^{160} (N + p + |M| + 2)^{192}`, `c_N = 2^{4095}`.
* `capXC_cost_le_Z`, **`capXC_cost_le_poly`**: the cap costs at most `Z^{20}` at `|M| = 0`, hence
  at most `c_N^{100} (N + p + 2)^{120}`.
-/

namespace Graded

namespace Algo

namespace X

open Exec Round Depth Upper

section Pb

variable {l : ℕ} (hl : 4095 ≤ l) (p S : ℕ)
include hl

/-- One operation on numbers below `2^a` is at most a power of `Z`. -/
lemma pB {a i : ℕ} (ha : Pb (Zb l p S) a i) : Pb (Zb l p S) (cB a) (3 * i + 7) :=
  Pb.le (cB_le_cQ a) (ha.cQ (hZ2 hl p S))

omit hl in
lemma pS : Pb (Zb l p S) S 1 := by
  unfold Pb Zb; rw [pow_one]
  calc S ≤ 1 * (p + S + 2) := by omega
    _ ≤ (2 ^ l) ^ 5 * (p + S + 2) := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by positivity))

lemma p2l : Pb (Zb l p S) (2 ^ l) 1 := by
  have := pD hl p S 1 (by norm_num); rwa [pow_one] at this

lemma pzS2 : Pb (Zb l p S) (zS l + 2) 4 := by
  unfold zS
  exact Pb.mono (hZ1 hl p S) ((((pc hl p S (c := 6) (by norm_num)).mul (pl hl p S)).add
    (hZ2 hl p S) (pc hl p S (c := 64) (by norm_num))).add (hZ2 hl p S)
    (pc hl p S (c := 2) (by norm_num))) (by norm_num)

lemma pcS : Pb (Zb l p S) (cS l) 19 := by
  unfold cS; exact pB hl p S (pzS2 hl p S)

lemma pwS : Pb (Zb l p S) (wS l) 23 := by
  unfold wS; exact (pzS2 hl p S).mul (pcS hl p S)

lemma pvS : Pb (Zb l p S) (vS l) 27 := by
  unfold vS; exact (pzS2 hl p S).mul (pwS hl p S)

lemma pzE : Pb (Zb l p S) (zE l (l + 1)) 5 := by
  unfold zE zS
  have h1 : Pb (Zb l p S) (6 * l + 64) 3 :=
    Pb.mono (hZ1 hl p S) (((pc hl p S (c := 6) (by norm_num)).mul (pl hl p S)).add
      (hZ2 hl p S) (pc hl p S (c := 64) (by norm_num))) (by norm_num)
  have h2 : Pb (Zb l p S) ((l + 1) * (l + 14)) 4 :=
    Pb.mono (hZ1 hl p S) (((pl hl p S).add (hZ2 hl p S) (pc hl p S (c := 1) (by norm_num))).mul
      ((pl hl p S).add (hZ2 hl p S) (pc hl p S (c := 14) (by norm_num)))) (by norm_num)
  exact Pb.mono (hZ1 hl p S) (h1.add (hZ2 hl p S) h2) (by norm_num)

lemma pctC : Pb (Zb l p S) (ctC p) 19 := by
  have hZ := hZ2 hl p S
  have a := ((pp hl p S).add hZ (pc hl p S (c := 18) (by norm_num))).mul
    (pc hl p S (c := 3217) (by norm_num))
  have b := ((pc hl p S (c := 3217) (by norm_num)).mul
    ((pp hl p S).add hZ (pc hl p S (c := 20) (by norm_num)))).cQ hZ
  exact Pb.mono (hZ1 hl p S) (a.mul b) (by norm_num)

end Pb

/-! ### The setup -/

lemma Zb_qOf {N p S : ℕ} (hN : 1 ≤ N) : Zb (qOf N) p S ≤ cN ^ 5 * (N + p + S + 2) ^ 6 := by
  have h := Zb_le (N := N) (p := p) (S := S) hN
  rwa [Fintype.card_fin] at h

/-- **The count of the setup is at most `Z^{32}`**, `Z = Zb q(N) p |M|`. -/
theorem setupXC_cost_le_Z (N p : ℕ) (M : InMat N) :
    (setupXC N p M).cost ≤ Zb (qOf N) p M.size ^ 32 := by
  have hl : 4095 ≤ qOf N := le_max_left _ _
  have hZ := hZ2 hl p M.size
  have hZ1' := hZ1 hl p M.size
  have h1 := qOfC_cost_le N
  have h2 := ErC_cost_le (qOf N) p M.size
  have h3 := initXC_cost_le N p M (Er (qOf N) p M.size)
  -- the elementary quantities
  have pN : Pb (Zb (qOf N) p M.size) N 1 := Pb.le (le_two_pow_qOf N) (p2l hl p M.size)
  have pq := pl hl p M.size
  have pp' := pp hl p M.size
  have pS' := pS (l := qOf N) p M.size
  have pE' := pE hl p M.size
  have pc' : ∀ c, c ≤ 4096 → Pb (Zb (qOf N) p M.size) c 1 := fun c hc => pc hl p M.size hc
  -- the terms of the three bounds
  have t1 : Pb (Zb (qOf N) p M.size) (3 * (N + 2) * cB (N + 13)) 31 :=
    Pb.mono hZ1' (((pc' 3 (by norm_num)).mul (pN.add hZ (pc' 2 (by norm_num)))).mul
      (pB hl p M.size (pN.add hZ (pc' 13 (by norm_num))))) (by norm_num)
  have hpS6 : Pb (Zb (qOf N) p M.size) (p + M.size + 6) 3 :=
    Pb.mono hZ1' ((pp'.add hZ pS').add hZ (pc' 6 (by norm_num))) (by norm_num)
  have t2 : Pb (Zb (qOf N) p M.size) (3 * cB (p + M.size + 6)) 31 :=
    Pb.mono hZ1' ((pc' 3 (by norm_num)).mul (pB hl p M.size hpS6)) (by norm_num)
  have t3 : Pb (Zb (qOf N) p M.size) (90 * vS (qOf N)) 31 :=
    Pb.mono hZ1' ((pc' 90 (by norm_num)).mul (pvS hl p M.size)) (by norm_num)
  have t4 : Pb (Zb (qOf N) p M.size) ((qOf N + 1) * (120 * wS (qOf N) +
      8 * cB (zE (qOf N) (qOf N + 1)))) 31 :=
    Pb.mono hZ1' ((pq.add hZ (pc' 1 (by norm_num))).mul
      (((pc' 120 (by norm_num)).mul (pwS hl p M.size)).add hZ
        ((pc' 8 (by norm_num)).mul (pB hl p M.size (pzE hl p M.size))))) (by norm_num)
  have t5 : Pb (Zb (qOf N) p M.size) (cB (p + M.size + 6 + zE (qOf N) (qOf N + 1))) 31 :=
    Pb.mono hZ1' (pB hl p M.size (hpS6.add hZ (pzE hl p M.size))) (by norm_num)
  have t6 : Pb (Zb (qOf N) p M.size) (7 * wS (qOf N)) 31 :=
    Pb.mono hZ1' ((pc' 7 (by norm_num)).mul (pwS hl p M.size)) (by norm_num)
  have t7 : Pb (Zb (qOf N) p M.size) (cS (qOf N)) 31 :=
    Pb.mono hZ1' (pcS hl p M.size) (by norm_num)
  have t8 : Pb (Zb (qOf N) p M.size) ((qOf N + 1) * (50 * vS (qOf N) +
      qOf N * cB (qOf N + 1))) 31 :=
    Pb.mono hZ1' ((pq.add hZ (pc' 1 (by norm_num))).mul
      (((pc' 50 (by norm_num)).mul (pvS hl p M.size)).add hZ
        (pq.mul (pB hl p M.size (pq.add hZ (pc' 1 (by norm_num))))))) (by norm_num)
  have t9 : Pb (Zb (qOf N) p M.size) (ctC p) 31 :=
    Pb.mono hZ1' (pctC hl p M.size) (by norm_num)
  have hzI : Pb (Zb (qOf N) p M.size) (zI N p M.size (Er (qOf N) p M.size)) 6 := by
    unfold zI
    exact Pb.mono hZ1' ((((pE'.add hZ ((pc' 2 (by norm_num)).mul pp')).add hZ pS').add hZ
      pq).add hZ (pc' 20 (by norm_num))) (by norm_num)
  have t10 : Pb (Zb (qOf N) p M.size) ((p + 12) * cB (zI N p M.size (Er (qOf N) p M.size)))
      31 :=
    Pb.mono hZ1' ((pp'.add hZ (pc' 12 (by norm_num))).mul (pB hl p M.size hzI)) (by norm_num)
  have t11 : Pb (Zb (qOf N) p M.size) (2 ^ qOf N * (4 * (qOf N + 1) *
      cB (zI N p M.size (Er (qOf N) p M.size)) + 1)) 31 :=
    Pb.mono hZ1' ((p2l hl p M.size).mul ((((pc' 4 (by norm_num)).mul
      (pq.add hZ (pc' 1 (by norm_num)))).mul (pB hl p M.size hzI)).add hZ
        (pc' 1 (by norm_num)))) (by norm_num)
  have t12 : Pb (Zb (qOf N) p M.size) (2 ^ qOf N * (2 ^ qOf N *
      (9 * cB (zI N p M.size (Er (qOf N) p M.size)) + 1) + 1)) 31 :=
    Pb.mono hZ1' ((p2l hl p M.size).mul (((p2l hl p M.size).mul
      (((pc' 9 (by norm_num)).mul (pB hl p M.size hzI)).add hZ (pc' 1 (by norm_num)))).add hZ
        (pc' 1 (by norm_num)))) (by norm_num)
  unfold Pb at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  have h16 : 16 ≤ Zb (qOf N) p M.size :=
    (small_le hl (by norm_num)).trans (D_le_Z hl p M.size)
  have hpow : 16 * Zb (qOf N) p M.size ^ 31 ≤ Zb (qOf N) p M.size ^ 32 := by
    rw [pow_succ]; exact Nat.mul_le_mul_right _ h16 |>.trans (le_of_eq (by ring))
  simp only [setupXC, cost_bind, cost_pure, add_zero, qOfC_val, ErC_val]
  omega

/-- **The count of the setup is polynomial**: at most `c_N^{160} (N + p + |M| + 2)^{192}`,
`c_N = 2^{4095}`. -/
theorem setupXC_cost_le_poly (N p : ℕ) (M : InMat N) (hN : 1 ≤ N) :
    (setupXC N p M).cost ≤ cN ^ 160 * (N + p + M.size + 2) ^ 192 := by
  refine (setupXC_cost_le_Z N p M).trans ?_
  calc Zb (qOf N) p M.size ^ 32 ≤ (cN ^ 5 * (N + p + M.size + 2) ^ 6) ^ 32 :=
        Nat.pow_le_pow_left (Zb_qOf hN) 32
    _ = cN ^ 160 * (N + p + M.size + 2) ^ 192 := by rw [mul_pow, ← pow_mul, ← pow_mul]

/-! ### The cap -/

/-- **The count of the cap is at most `Z^{20}`**, `Z = Zb q(N) p 0`. -/
theorem capXC_cost_le_Z (N p : ℕ) : (capXC N p).cost ≤ Zb (qOf N) p 0 ^ 20 := by
  have hl : 4095 ≤ qOf N := le_max_left _ _
  have hZ := hZ2 hl p 0
  have hZ1' := hZ1 hl p 0
  have h1 := kOfC_cost_le p
  have h2 := qOfC_cost_le N
  have pN : Pb (Zb (qOf N) p 0) N 1 := Pb.le (le_two_pow_qOf N) (p2l hl p 0)
  have pq := pl hl p 0
  have pp' := pp hl p 0
  have pc' : ∀ c, c ≤ 4096 → Pb (Zb (qOf N) p 0) c 1 := fun c hc => pc hl p 0 hc
  have hk : kOf p ≤ p + 3 := by
    unfold kOf
    have := clog_le_self (p + 3)
    omega
  have t1 : Pb (Zb (qOf N) p 0) (3 * (p + 6) * cB (p + 4)) 19 :=
    Pb.mono hZ1' (((pc' 3 (by norm_num)).mul (pp'.add hZ (pc' 6 (by norm_num)))).mul
      (pB hl p 0 (pp'.add hZ (pc' 4 (by norm_num))))) (by norm_num)
  have t2 : Pb (Zb (qOf N) p 0) (3 * (N + 2) * cB (N + 13)) 19 :=
    Pb.mono hZ1' (((pc' 3 (by norm_num)).mul (pN.add hZ (pc' 2 (by norm_num)))).mul
      (pB hl p 0 (pN.add hZ (pc' 13 (by norm_num))))) (by norm_num)
  have hS : Pb (Zb (qOf N) p 0) (kOf p + 3 * qOf N + 3) 4 := by
    have hk' : Pb (Zb (qOf N) p 0) (kOf p) 2 := Pb.le hk (pp'.add hZ (pc' 3 (by norm_num)))
    exact Pb.mono hZ1' ((hk'.add hZ ((pc' 3 (by norm_num)).mul pq)).add hZ
      (pc' 3 (by norm_num))) (by norm_num)
  have t3 : Pb (Zb (qOf N) p 0) (Psd.cQ (kOf p + 3 * qOf N + 3)) 19 := hS.cQ hZ
  have c1 : Exec.cN 3 (qOf N) ≤ Psd.cQ (kOf p + 3 * qOf N + 3) := cN_le_cQ (by omega) (by omega)
  have c2 : Exec.cN (kOf p) (3 * qOf N) ≤ Psd.cQ (kOf p + 3 * qOf N + 3) :=
    cN_le_cQ (by omega) (by omega)
  have c3 : Exec.cN (kOf p + 3 * qOf N) 3 ≤ Psd.cQ (kOf p + 3 * qOf N + 3) :=
    cN_le_cQ (by omega) (by omega)
  unfold Pb at t1 t2 t3
  have h16 : 16 ≤ Zb (qOf N) p 0 := (small_le hl (by norm_num)).trans (D_le_Z hl p 0)
  have hpow : 16 * Zb (qOf N) p 0 ^ 19 ≤ Zb (qOf N) p 0 ^ 20 := by
    rw [pow_succ]; exact Nat.mul_le_mul_right _ h16 |>.trans (le_of_eq (by ring))
  simp only [capXC, cost_bind, kOfC_val, qOfC_val, Gen.mulC_cost, Gen.mulC_val, addN_cost,
    addN_val]
  omega

/-- **The count of the cap is polynomial**: at most `c_N^{100} (N + p + 2)^{120}`. -/
theorem capXC_cost_le_poly (N p : ℕ) (hN : 1 ≤ N) :
    (capXC N p).cost ≤ cN ^ 100 * (N + p + 2) ^ 120 := by
  refine (capXC_cost_le_Z N p).trans ?_
  calc Zb (qOf N) p 0 ^ 20 ≤ (cN ^ 5 * (N + p + 0 + 2) ^ 6) ^ 20 :=
        Nat.pow_le_pow_left (Zb_qOf hN) 20
    _ = cN ^ 100 * (N + p + 2) ^ 120 := by rw [mul_pow, ← pow_mul, ← pow_mul, add_zero]

end X

end Algo

end Graded
