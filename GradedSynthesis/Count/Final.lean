import GradedSynthesis.Count.Tower
import GradedSynthesis.Count.Size
import GradedSynthesis.Root.Assemble

/-!
# Resource bounds for the tower (the tower counts) and the proof of Theorem 1.1

* `PolyN Mc n = 10¹² (Mc + 100) (nbW n + 3) (n + 1)¹²` bounds every polynomial local term of the
  concrete tower (`poly_coded`, `poly_leaf`; `Mc` is any exponent with `2^{−Mc} ≤ c`, so that the
  leaf grid exponent is `m ≤ 2n + 8 + Mc`), and `PolyN⁴ ≤ 2^n` for all large `n` (`ev_polyN`).
* `Bs_le_hexp`: for `S.OK` and `SchedRatios S e₀`, the indicator exponent of the root is at most
  `n − 1`, so `2^B ≤ 2^{n−1} = d` (with `b + 3 ≤ 41 · 2^B`, the `O(d)` indicator bound that the
  endpoint uses; the description's `d^{15/16} poly(n)` is `Count/IndSharp`), from
  `2 Σ_{j ≤ L−2} (f_j + 2e_j + 6) ≤ 5 (n − 1 − zexp n) + 93 L + Σ_{j ≤ J} e_j`, given
  `Σ_{j ≤ J} e_j ≤ P` and `744 L + 8 P + 1 ≤ n` (under the full hypotheses of
  `towerBound_sched` and `towerSched_root`, their proofs derive the last from `2 (8P + 1) ≤ n` and
  `10⁹ L ≤ n`).
* `root_bound`: the invariant `LInv` at the root with `T ≤ 2 · 2^F` triples (`3T` events), `B ≤ Z`
  and `4 Kγ ≤ e` gives the bounds of `TowerBound` (`Z` for `q`) with the constant `Croot F`;
  the concrete tower takes `F = Froot`.
* `towerBound_sched`: the concrete tower of one large schedule satisfies them (for `S.OK`,
  `SchedRatios S eStart`, `S.e 0 = eStart` and the size premises listed there).
* **`towerCounts : TowerCounts`** (the area bound and the resource recurrence of the tower
  counts; in place of their record bounds, which are not stated as record sums, the coefficient
  bounds of `LInv`).
* **`towerVolumes`** (`TowerVolumes`): the count display and the split-label clause of the
  fixed-accuracy proposition for a tower, with the coefficients of `towerAffT` and `towerAffW` in
  `[0, C d]`; the record display of that proposition is not stated. `towerVolumes_exists`: the same
  with the six numbers only asserted to exist. `TowerVolumes.towerBound` gives `TowerBoundRes`
  (constant `2C`, for `0 ≤ C`).
* **`graded_uniform : GradedUniformStatement`**: the graded uniform synthesis theorem
  (Theorem 1.1), with the counted graded circuit as witness. No hypotheses; its axioms are the
  foundational ones and four published theorems (`checks/Axioms.lean`).
* `selInterface`, `graded_uniform_selector`: the same through the programs of any selector whose
  word choices are admissible and whose samples pass the root test (`Prog.Selector.Passes`) (the
  certified output of the sampler).

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Finset Filter

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Count

open Node Call Prog LeafCall Tower Sec4 Sec4.Sched Root

/-! ### Polynomial terms -/

/-- The common bound of the polynomial local terms. -/
noncomputable def PolyN (Mc n : ℕ) : ℝ := 10 ^ 12 * (Mc + 100) * (nbW n + 3) * ((n : ℝ) + 1) ^ 12

lemma PolyN_pos (Mc n : ℕ) : 0 < PolyN Mc n := by unfold PolyN; positivity

/-- `PolyN⁴ ≤ 2^n` for all large `n`. -/
lemma ev_polyN (Mc : ℕ) : ∀ᶠ n : ℕ in atTop, PolyN Mc n ^ 4 ≤ 2 ^ n := by
  set A : ℝ := 10 ^ 12 * (Mc + 100) * (Cw0 + 3) * 2 ^ (12 + Cw0) with hA
  have hA0 : 0 < A := by rw [hA]; positivity
  filter_upwards [ev_log_le (4 * (12 + Cw0 : ℕ)) (4 * Real.log A) (by norm_num : (0 : ℝ) < 69 / 100),
    eventually_ge_atTop 1] with n hn hn1
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  -- `PolyN ≤ A n^{12 + Cw0}`
  have h1 : PolyN Mc n ≤ A * (n : ℝ) ^ (12 + Cw0) := by
    unfold PolyN nbW
    have hn2 : (n : ℝ) + 1 ≤ 2 * n := by linarith
    have hb : ((Cw0 * (n + 1) ^ Cw0 : ℕ) : ℝ) + 3 ≤ (Cw0 + 3) * (2 * n) ^ Cw0 := by
      push_cast
      have h3 : ((n : ℝ) + 1) ^ Cw0 ≤ (2 * n) ^ Cw0 := pow_le_pow_left₀ (by positivity) hn2 _
      have h4 : (1 : ℝ) ≤ (2 * n) ^ Cw0 := one_le_pow₀ (by linarith)
      have h5 : (0 : ℝ) ≤ Cw0 := Nat.cast_nonneg _
      nlinarith
    have hc : ((n : ℝ) + 1) ^ 12 ≤ (2 * n) ^ 12 := pow_le_pow_left₀ (by positivity) hn2 _
    calc (10 : ℝ) ^ 12 * (Mc + 100) * (((Cw0 * (n + 1) ^ Cw0 : ℕ) : ℝ) + 3) * ((n : ℝ) + 1) ^ 12
        ≤ 10 ^ 12 * (Mc + 100) * ((Cw0 + 3) * (2 * n) ^ Cw0) * (2 * n) ^ 12 := by
          gcongr
      _ = A * (n : ℝ) ^ (12 + Cw0) := by rw [hA, mul_pow, mul_pow, pow_add, pow_add]; ring
  have h2 : (A * (n : ℝ) ^ (12 + Cw0)) ^ 4 ≤ 2 ^ n := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_mul
      hA0.ne' (by positivity), Real.log_pow, Real.log_pow]
    have := log_two_lo
    push_cast at hn ⊢
    nlinarith
  calc PolyN Mc n ^ 4 ≤ (A * (n : ℝ) ^ (12 + Cw0)) ^ 4 :=
        pow_le_pow_left₀ (PolyN_pos Mc n).le h1 4
    _ ≤ 2 ^ n := h2

/-- From `PolyN⁴ ≤ 2^n` and `n ≤ 4a`: `PolyN ≤ 2^a`. -/
lemma polyN_le_two_pow {Mc n a : ℕ} (h : PolyN Mc n ^ 4 ≤ 2 ^ n) (ha : n ≤ 4 * a) :
    PolyN Mc n ≤ 2 ^ a := by
  have h1 : (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ a) ^ 4 := by
    rw [← pow_mul, mul_comm]; exact pow_le_pow_right₀ (by norm_num) ha
  exact (pow_le_pow_iff_left₀ (PolyN_pos Mc n).le (by positivity) (by norm_num)).1 (h.trans h1)

variable {S : Sched}

/-- The library constant of a node, polynomially: `libK ≤ 80 (nbW N + 3) (N + 1)³` when
`1 + (h + j) + |CD| ≤ 2N + 2`. -/
lemma libK_le_poly (h j : ℕ) (CD : Type) [Fintype CD] [DecidableEq CD] {N : ℕ}
    (hN : 1 + (h + j) + Fintype.card CD ≤ 2 * N + 2) :
    libK h j CD (nbW N) ≤ 80 * ((nbW N : ℝ) + 3) * ((N : ℝ) + 1) ^ 3 := by
  refine (libK_le h j CD (nbW N)).trans ?_
  have hN' : ((1 + (h + j) + Fintype.card CD : ℕ) : ℝ) ≤ 2 * ((N : ℝ) + 1) := by
    have : ((1 + (h + j) + Fintype.card CD : ℕ) : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ) := by
      exact_mod_cast hN
    push_cast at this ⊢; linarith
  set x : ℝ := ((1 + (h + j) + Fintype.card CD : ℕ) : ℝ) with hx
  have hx1 : 1 ≤ x := by rw [hx]; push_cast; have : (0 : ℝ) ≤ Fintype.card CD := Nat.cast_nonneg _
                         have : (0 : ℝ) ≤ h + j := by positivity
                         linarith
  have hpoly : 7 * x + 2 * x ^ 2 + x ^ 3 ≤ 10 * x ^ 3 := by nlinarith
  have hx3 : x ^ 3 ≤ (2 * ((N : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ (by linarith) hN' 3
  push_cast
  have h0 : (0 : ℝ) ≤ (nbW N : ℝ) + 3 := by positivity
  calc ((nbW N : ℝ) + 3) * (7 * x + 2 * x ^ 2 + x ^ 3) ≤ ((nbW N : ℝ) + 3) * (10 * x ^ 3) :=
        mul_le_mul_of_nonneg_left hpoly h0
    _ ≤ ((nbW N : ℝ) + 3) * (10 * (2 * ((N : ℝ) + 1)) ^ 3) := by gcongr
    _ = 80 * ((nbW N : ℝ) + 3) * ((N : ℝ) + 1) ^ 3 := by ring

/-- **The polynomial terms of a coded level** `H` (`1 ≤ H`, `H + 1 ≤ L`) are at most `PolyN`,
for `S.OK` and `m ≤ 2n + 8 + Mc`. -/
lemma poly_coded (hS : S.OK) {m Mc : ℕ} (hm : m ≤ 2 * S.n + 8 + Mc) {H : ℕ} (h1 : 1 ≤ H)
    (h2 : H + 1 ≤ S.L) :
    10 ^ 5 * (((S.hc H + jcS S H : ℕ) : ℝ) + Fintype.card (WW m S.hc (jcS S) H) +
      libK (S.hc H) (jcS S H) (DW S.bexp S.hc (jcS S) H) (nbW S.n) + 10) ≤ PolyN Mc S.n := by
  have hcj := hc_jc hS (H := H) (by omega)
  have he := S.e_le_n hS (j := S.L - 1 - H) (by omega)
  have hW := card_WW_le hS m H (by omega)
  have hx := S.hexp_le hS (H := H) (by omega)
  have hL := L_le_n hS
  have hDW := card_DW hS H (by omega)
  have hlib := libK_le_poly (S.hc H) (jcS S H) (DW S.bexp S.hc (jcS S) H) (N := S.n)
    (by rw [hDW, hcj]; omega)
  have hn2 := hS.n_ge
  -- natural-number bounds
  have hA : S.hc H + jcS S H + Fintype.card (WW m S.hc (jcS S) H) + 10 ≤ (Mc + 30) * (S.n + 1) := by
    rw [hcj]
    have : 5 * H ≤ S.n := by omega
    have e : (Mc + 30) * (S.n + 1) = Mc * S.n + Mc + 30 * S.n + 30 := by ring
    rw [e]
    omega
  have hA' : (((S.hc H + jcS S H : ℕ) : ℝ) + Fintype.card (WW m S.hc (jcS S) H) + 10) ≤
      ((Mc : ℝ) + 30) * ((S.n : ℝ) + 1) := by
    have := (show ((S.hc H + jcS S H + Fintype.card (WW m S.hc (jcS S) H) + 10 : ℕ) : ℝ) ≤
      (((Mc + 30) * (S.n + 1) : ℕ) : ℝ) by exact_mod_cast hA)
    push_cast at this ⊢; linarith
  -- the real bound
  unfold PolyN
  set N1 : ℝ := (S.n : ℝ) + 1 with hN1def
  set B : ℝ := (nbW S.n : ℝ) + 3 with hB
  have hN1 : 1 ≤ N1 := by rw [hN1def]; have : (0 : ℝ) ≤ S.n := Nat.cast_nonneg _; linarith
  have hB3 : 3 ≤ B := by rw [hB]; have : (0 : ℝ) ≤ nbW S.n := Nat.cast_nonneg _; linarith
  have hMc0 : (0 : ℝ) ≤ Mc := Nat.cast_nonneg _
  have p1 : N1 ≤ N1 ^ 12 := le_self_pow₀ hN1 (by norm_num)
  have p3 : N1 ^ 3 ≤ N1 ^ 12 := pow_le_pow_right₀ hN1 (by norm_num)
  have q1 : ((Mc : ℝ) + 30) * N1 ≤ ((Mc : ℝ) + 100) * B * N1 ^ 12 := by
    have : ((Mc : ℝ) + 30) * N1 ≤ ((Mc : ℝ) + 100) * 1 * N1 ^ 12 := by
      have := mul_le_mul (show (Mc : ℝ) + 30 ≤ Mc + 100 by linarith) p1 (by linarith)
        (by linarith)
      linarith
    have h0 : (0 : ℝ) ≤ ((Mc : ℝ) + 100) * N1 ^ 12 := by positivity
    nlinarith
  have q2 : 80 * B * N1 ^ 3 ≤ 80 * (((Mc : ℝ) + 100) * B * N1 ^ 12) := by
    have h0 : (0 : ℝ) ≤ B := by linarith
    have : B * N1 ^ 3 ≤ ((Mc : ℝ) + 100) * B * N1 ^ 12 := by
      have h3 : B * N1 ^ 3 ≤ B * N1 ^ 12 := mul_le_mul_of_nonneg_left p3 h0
      have h4 : B * N1 ^ 12 ≤ ((Mc : ℝ) + 100) * (B * N1 ^ 12) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    linarith
  have hlib' : libK (S.hc H) (jcS S H) (DW S.bexp S.hc (jcS S) H) (nbW S.n) ≤ 80 * B * N1 ^ 3 :=
    hlib
  have hpos : (0 : ℝ) ≤ ((Mc : ℝ) + 100) * B * N1 ^ 12 := by positivity
  nlinarith

/-- The decoder size of the microleaf interpreter, polynomially: `nD ≤ 10⁶ (Mc + 100) N1¹¹` for
`1 ≤ N1`, `m ≤ (Mc + 10) N1`, `bexp ≤ N1` and `K ≤ 16384 N1¹⁰`. -/
lemma nD_le {bexp m K Mc : ℕ} {N1 : ℝ} (hN1 : 1 ≤ N1) (hm : (m : ℝ) ≤ ((Mc : ℝ) + 10) * N1)
    (hb : (bexp : ℝ) ≤ N1) (hK : (K : ℝ) ≤ 16384 * N1 ^ 10) :
    (Micro.nD bexp m K : ℝ) ≤ 10 ^ 6 * ((Mc : ℝ) + 100) * N1 ^ 11 := by
  have hnD : Micro.nD bexp m K = 2 + (13 + 7 * m + 4 * (2 * bexp + 1)) * K := by
    show (Micro.decGates bexp m K).length = _
    rw [Micro.length_decGates]; simp [Micro.SLP.lookLen, Micro.SLP.stepLen, Prog.k2]
  rw [hnD]
  push_cast
  have hMc0 : (0 : ℝ) ≤ Mc := Nat.cast_nonneg _
  have hc : (13 : ℝ) + 7 * m + 4 * (2 * bexp + 1) ≤ 30 * ((Mc : ℝ) + 10) * N1 := by
    have : (17 : ℝ) ≤ 17 * N1 := by linarith
    have : (8 : ℝ) * bexp ≤ 8 * N1 := by linarith
    have : (10 : ℝ) * N1 ≤ ((Mc : ℝ) + 10) * N1 := by nlinarith
    linarith
  have h0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hcpos : (0 : ℝ) ≤ 30 * ((Mc : ℝ) + 10) * N1 := by
    have := mul_nonneg (show (0:ℝ) ≤ (Mc : ℝ) + 10 by linarith) (show (0 : ℝ) ≤ N1 by linarith)
    linarith
  have h1 : ((13 : ℝ) + 7 * m + 4 * (2 * bexp + 1)) * (K : ℝ) ≤
      (30 * ((Mc : ℝ) + 10) * N1) * (16384 * N1 ^ 10) :=
    mul_le_mul hc hK h0 hcpos
  have h2 : (30 * ((Mc : ℝ) + 10) * N1) * (16384 * N1 ^ 10) =
      491520 * ((Mc : ℝ) * N1 ^ 11) + 4915200 * N1 ^ 11 := by ring
  have hP : (0 : ℝ) ≤ (Mc : ℝ) * N1 ^ 11 := mul_nonneg hMc0 (pow_nonneg (by linarith) _)
  have hQ : (1 : ℝ) ≤ N1 ^ 11 := one_le_pow₀ hN1
  have h3 : 10 ^ 6 * ((Mc : ℝ) + 100) * N1 ^ 11 = 10 ^ 6 * ((Mc : ℝ) * N1 ^ 11) + 10 ^ 8 * N1 ^ 11 := by
    ring
  rw [h2] at h1
  rw [h3]
  linarith only [h1, hP, hQ]

set_option maxHeartbeats 2000000 in
/-- **The polynomial terms of the large leaf** are at most `PolyN`, for `S.OK`,
`m ≤ 2n + 8 + Mc`, `1 ≤ L` and `K ≤ 2^{2 bexp + 12}`. -/
lemma poly_leaf (hS : S.OK) {m Mc K : ℕ} (hm : m ≤ 2 * S.n + 8 + Mc) (hL1 : 1 ≤ S.L)
    (hKle : K ≤ 2 ^ (2 * S.bexp + 12)) :
    10 ^ 5 * (((S.hc 0 + jcS S 0 : ℕ) : ℝ) + (Micro.ipL S.bexp m K).length +
        Fintype.card (Micro.ScrM S.bexp m K) + K + Fintype.card (Prog.LW m) +
        libK (S.hc 0) (jcS S 0) (Fin S.bexp) (nbW S.n) + 10) ≤ PolyN Mc S.n := by
  have hcj := hc_jc hS (H := 0) (by omega)
  have he := S.e_le_n hS (j := S.L - 1 - 0) (by omega)
  have hn2 := hS.n_ge
  have hbn : S.bexp ≤ S.n := by have := hS.sum_e; omega
  have hlib := libK_le_poly (S.hc 0) (jcS S 0) (Fin S.bexp) (N := S.n)
    (by rw [Fintype.card_fin, hcj]; omega)
  have hipL := Micro.length_ipL (bexp := S.bexp) (m := m) (K := K)
  have hnF : Micro.nF S.bexp = 2 * S.bexp := Micro.length_flagGates S.bexp
  have hScr : Fintype.card (Micro.ScrM S.bexp m K) =
      Micro.nD S.bexp m K + (2 * S.bexp + 3 + Micro.nF S.bexp) := by
    simp [Micro.ScrM, Micro.DecO, Fintype.card_sum, Prog.k2]; ring
  have hLW : Fintype.card (Prog.LW m) = m + 1 := by simp [Prog.LW]
  -- `K ≤ 16384 (n + 1)^{10}`
  obtain ⟨N1, hN1def⟩ : ∃ N1 : ℝ, N1 = (S.n : ℝ) + 1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N1 := by rw [hN1def]; have : (0 : ℝ) ≤ S.n := Nat.cast_nonneg _; linarith
  have hK : (K : ℝ) ≤ 16384 * N1 ^ 10 := by
    have h2 := hS.b_hi
    have h3 : ((2 ^ (2 * S.bexp + 12) : ℕ) : ℝ) = 4096 * ((2 : ℝ) ^ S.bexp) ^ 2 := by
      push_cast; ring
    have h4 : ((2 : ℝ) ^ S.bexp) ≤ 2 * N1 ^ 5 := by
      have : ((2 ^ S.bexp : ℕ) : ℝ) ≤ ((2 * S.n ^ 5 : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this
      have : (S.n : ℝ) ^ 5 ≤ N1 ^ 5 := by
        rw [hN1def]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 5
      linarith
    have h5 : ((K : ℕ) : ℝ) ≤ ((2 ^ (2 * S.bexp + 12) : ℕ) : ℝ) := by exact_mod_cast hKle
    rw [h3] at h5
    calc (K : ℝ) ≤ 4096 * ((2 : ℝ) ^ S.bexp) ^ 2 := h5
      _ ≤ 4096 * (2 * N1 ^ 5) ^ 2 := by gcongr
      _ = 16384 * N1 ^ 10 := by ring
  have hMc0 : (0 : ℝ) ≤ Mc := Nat.cast_nonneg _
  have hmr : (m : ℝ) ≤ ((Mc : ℝ) + 10) * N1 := by
    have : (m : ℝ) ≤ 2 * S.n + 8 + Mc := by exact_mod_cast hm
    have : (10 : ℝ) ≤ 10 * N1 := by linarith
    have : (Mc : ℝ) ≤ Mc * N1 := le_mul_of_one_le_right hMc0 hN1
    rw [hN1def] at *; nlinarith
  have hbr : (S.bexp : ℝ) ≤ N1 := by
    rw [hN1def]; have : (S.bexp : ℝ) ≤ S.n := by exact_mod_cast hbn
    linarith
  have her : ((S.hc 0 + jcS S 0 : ℕ) : ℝ) ≤ N1 := by
    rw [hcj, hN1def]; have : (S.e (S.L - 1 - 0) : ℝ) ≤ S.n := by exact_mod_cast (by omega)
    linarith
  have hnDr := nD_le (Mc := Mc) hN1 hmr hbr hK
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = ((Mc : ℝ) + 100) * N1 ^ 11 := ⟨_, rfl⟩
  rw [mul_assoc, ← hXdef] at hnDr
  have hX1 : 1 ≤ X := by
    rw [hXdef]; have : (1 : ℝ) ≤ N1 ^ 11 := one_le_pow₀ hN1
    have : (1 : ℝ) ≤ (Mc : ℝ) + 100 := by linarith
    nlinarith
  have hN1X : N1 ≤ X := by
    rw [hXdef]
    have h1 : N1 ≤ N1 ^ 11 := le_self_pow₀ hN1 (by norm_num)
    have h2 : N1 ^ 11 ≤ ((Mc : ℝ) + 100) * N1 ^ 11 :=
      le_mul_of_one_le_left (pow_nonneg (by linarith) _) (by linarith)
    linarith
  have hMN : ((Mc : ℝ) + 10) * N1 ≤ X := by
    rw [hXdef]
    have h1 : N1 ≤ N1 ^ 11 := le_self_pow₀ hN1 (by norm_num)
    exact mul_le_mul (by linarith) h1 (by linarith) (by linarith)
  have hN10 : 16384 * N1 ^ 10 ≤ 16384 * X := by
    rw [hXdef]
    have h1 : N1 ^ 10 ≤ N1 ^ 11 := pow_le_pow_right₀ hN1 (by norm_num)
    have h2 : N1 ^ 11 ≤ ((Mc : ℝ) + 100) * N1 ^ 11 :=
      le_mul_of_one_le_left (pow_nonneg (by linarith) _) (by linarith)
    linarith
  have hipLr : ((Micro.ipL S.bexp m K).length : ℝ) ≤ 16 * (10 ^ 6 * X) + 40 * X := by
    have h1 : ((Micro.ipL S.bexp m K).length : ℝ) ≤ 2 * m + 16 * (Micro.nD S.bexp m K : ℕ) +
        8 * (Micro.nF S.bexp : ℕ) + 6 * S.bexp + 12 := by exact_mod_cast hipL
    rw [hnF] at h1
    push_cast at h1
    have : (2 : ℝ) * m ≤ 2 * X := by linarith
    have : (22 : ℝ) * S.bexp + 12 ≤ 34 * X := by linarith
    linarith
  have hScrr : (Fintype.card (Micro.ScrM S.bexp m K) : ℝ) ≤ 10 ^ 6 * X + 10 * X := by
    rw [hScr, hnF]; push_cast; linarith
  have hLWr : (Fintype.card (Prog.LW m) : ℝ) ≤ X + 1 := by
    rw [hLW]; push_cast; linarith
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (nbW S.n : ℝ) + 3 := ⟨_, rfl⟩
  have hB3 : 3 ≤ B := by rw [hBdef]; have : (0 : ℝ) ≤ nbW S.n := Nat.cast_nonneg _; linarith
  rw [← hBdef, ← hN1def] at hlib
  have hlibX : libK (S.hc 0) (jcS S 0) (Fin S.bexp) (nbW S.n) ≤ 80 * (B * X) := by
    have h1 : N1 ^ 3 ≤ X := by
      rw [hXdef]
      have h1 : N1 ^ 3 ≤ N1 ^ 11 := pow_le_pow_right₀ hN1 (by norm_num)
      have h2 : N1 ^ 11 ≤ ((Mc : ℝ) + 100) * N1 ^ 11 :=
        le_mul_of_one_le_left (pow_nonneg (by linarith) _) (by linarith)
      linarith
    have h2 : B * N1 ^ 3 ≤ B * X := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have hBX : 3 * X ≤ B * X := mul_le_mul_of_nonneg_right hB3 (by linarith)
  have htot : ((S.hc 0 + jcS S 0 : ℕ) : ℝ) + (Micro.ipL S.bexp m K).length +
      Fintype.card (Micro.ScrM S.bexp m K) + K + Fintype.card (Prog.LW m) +
      libK (S.hc 0) (jcS S 0) (Fin S.bexp) (nbW S.n) + 10 ≤ 10 ^ 7 * (B * X) := by
    linarith
  -- `PolyN = 10¹² B X N1 ≥ 10¹² B X`
  have hP : PolyN Mc S.n = 10 ^ 12 * (B * X) * N1 := by
    unfold PolyN; rw [hBdef, hXdef, hN1def]; ring
  rw [hP]
  have hBX0 : 0 ≤ B * X := by positivity
  have : 10 ^ 12 * (B * X) ≤ 10 ^ 12 * (B * X) * N1 := le_mul_of_one_le_right (by positivity) hN1
  linarith

/-! ### The indicator exponent of the root -/

/-- `e₀ L ≤ n`, for `S.OK` and `SchedRatios S e₀`. -/
lemma L_le_n' (hS : S.OK) {e₀ : ℕ} (hR : SchedRatios S e₀) : e₀ * S.L ≤ S.n := by
  have h := hS.sum_e
  have hge : ∑ j ∈ range S.L, e₀ ≤ ∑ j ∈ range S.L, S.e j :=
    sum_le_sum fun j hj => hR.e_ge j (mem_range.1 hj)
  rw [sum_const, card_range, smul_eq_mul] at hge
  have := hS.n_ge
  rw [mul_comm]; omega

/-- **The indicator exponent of the root** is at most `n − 1`, for `S.OK`, `SchedRatios S e₀`,
`Σ_{j ≤ J} e_j ≤ P` and `744 L + 8 P + 1 ≤ n` (the sharper
`16 B ≤ 15 (n − 1) + 744 L + 8 Σ_{j ≤ J} e_j` is `Bs_le_sharp`):
`2 Σ_{j ≤ L−2} (f_j + 2e_j + 6) ≤ 5 (n − 1 − zexp n) + 93 L + Σ_{j ≤ J} e_j`. -/
lemma Bs_le_hexp (hS : S.OK) {e₀ : ℕ} (hR : SchedRatios S e₀) {P : ℕ}
    (hP : ∑ j ∈ range (S.J + 1), S.e j ≤ P) (hsmall : 744 * S.L + 8 * P + 1 ≤ S.n) :
    Bs S S.L ≤ S.hexp S.L := by
  have hL := hS.JL
  rw [S.hexp_L hS]
  have hterm : ∀ j ∈ range (S.L - 1), 2 * (S.f j + 2 * S.e j + 6) ≤
      5 * S.e j + 93 + (if j ≤ S.J then S.e j else 0) := by
    intro j hj
    rw [mem_range] at hj
    by_cases hjJ : j ≤ S.J
    · rw [if_pos hjJ]; have := S.f_le_e hS j (by omega); omega
    · rw [if_neg hjJ, hS.f_late j (by omega)]; unfold pσ; omega
  have h1 : 2 * ∑ j ∈ range (S.L - 1), (S.f j + 2 * S.e j + 6) ≤
      5 * ∑ j ∈ range (S.L - 1), S.e j + 93 * (S.L - 1) +
        ∑ j ∈ range (S.L - 1), (if j ≤ S.J then S.e j else 0) := by
    have h93 : 93 * (S.L - 1) = ∑ j ∈ range (S.L - 1), 93 := by
      rw [sum_const, card_range, smul_eq_mul, mul_comm]
    rw [mul_sum, mul_sum, h93, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum hterm
  have hfil : ∑ j ∈ range (S.L - 1), (if j ≤ S.J then S.e j else 0) =
      ∑ j ∈ range (S.J + 1), S.e j := by
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · intro h; omega
    · intro h; omega
  rw [hfil] at h1
  have hsplit : ∑ j ∈ range S.L, S.e j = ∑ j ∈ range (S.L - 1), S.e j + S.e (S.L - 1) := by
    conv_lhs => rw [show S.L = S.L - 1 + 1 by omega]
    rw [sum_range_succ]
  have hse := hS.sum_e
  have hle := hR.leaf_e
  have hz := zexp_lo S.n (by have := hS.n_ge; omega)
  have hBs : Bs S S.L = ∑ j ∈ range (S.L - 1), (S.f j + 2 * S.e j + 6) := by
    unfold Bs; rw [Nat.sub_self, range_eq_Ico]
  rw [hBs]
  omega

/-! ### The root -/

/-- The root constant (from the invariant at the root, with `T ≤ 2 · 2^F`). -/
noncomputable def Croot (F : ℕ) : ℝ := KC * (6 * 2 ^ F * CA) + 41 + 6 * 2 ^ F + 9 * CA

lemma CA_ge : (1 : ℝ) ≤ CA := by unfold CA; norm_num

lemma Croot_ge (F : ℕ) : KC * (6 * 2 ^ F * CA) + 41 ≤ Croot F ∧ 6 * 2 ^ F ≤ Croot F ∧
    9 * CA ≤ Croot F ∧ 41 ≤ Croot F := by
  have hKC := KC_pos
  have hCA := CA_ge
  have h2 : (0 : ℝ) ≤ 2 ^ F := by positivity
  have h3 : 0 ≤ KC * (6 * 2 ^ F * CA) := by positivity
  unfold Croot
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma Croot_nonneg (F : ℕ) : 0 ≤ Croot F := by linarith [(Croot_ge F).2.2.2]

/-- One affine form at the root. -/
lemma ev_le_root {f : Aff} {T w Z B F : ℕ} (hb : 0 ≤ f.b) (hc : 0 ≤ f.c)
    (hac : f.a + f.c ≤ KC * T * w) (hind : f.b + 3 ≤ 41 * 2 ^ B) (hBZ : B ≤ Z)
    (hTw : (T : ℝ) * w ≤ (6 * 2 ^ F * CA) * 2 ^ Z) (lz lw : ℕ) :
    f.ev lz lw ≤ Croot F * 2 ^ Z * (2 ^ lz + 2 ^ lw) := by
  unfold Aff.ev
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 ^ lz := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 2 ^ lw := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2 ^ Z := ⟨_, rfl⟩
  have hB : (2 : ℝ) ^ B ≤ y := by rw [hy]; exact pow_le_pow_right₀ (by norm_num) hBZ
  rw [← hu, ← hv, ← hy]
  rw [← hy] at hTw
  have hu1 : 1 ≤ u := by rw [hu]; exact one_le_pow₀ (by norm_num)
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hKC := KC_pos
  have hK1 : f.a + f.c ≤ KC * ((6 * 2 ^ F * CA) * y) := by
    calc f.a + f.c ≤ KC * T * w := hac
      _ = KC * (T * w) := by ring
      _ ≤ KC * ((6 * 2 ^ F * CA) * y) := mul_le_mul_of_nonneg_left hTw hKC.le
  have hb' : f.b ≤ 41 * y := by linarith
  have h0 : f.c ≤ f.c * u := le_mul_of_one_le_right hc hu1
  have h1 : f.a * u + f.c ≤ (f.a + f.c) * u := by
    have : (f.a + f.c) * u = f.a * u + f.c * u := by ring
    linarith
  have h2 : (f.a + f.c) * u ≤ KC * ((6 * 2 ^ F * CA) * y) * u :=
    mul_le_mul_of_nonneg_right hK1 (by linarith)
  have h3 : f.b * v ≤ 41 * y * v := mul_le_mul_of_nonneg_right hb' hv0
  obtain ⟨hC1, -, -, hC2⟩ := Croot_ge F
  have h4 : KC * ((6 * 2 ^ F * CA) * y) * u ≤ Croot F * y * u := by
    have e1 : KC * ((6 * 2 ^ F * CA) * y) * u = (KC * (6 * 2 ^ F * CA)) * (y * u) := by ring
    have e2 : Croot F * y * u = Croot F * (y * u) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : 41 * y * v ≤ Croot F * y * v := by
    have e1 : 41 * y * v = 41 * (y * v) := by ring
    have e2 : Croot F * y * v = Croot F * (y * v) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hC2 (by positivity)
  have h6 : Croot F * y * (u + v) = Croot F * y * u + Croot F * y * v := by ring
  rw [h6]
  linarith

/-- **The bounds at the root** from the invariant, for `T ≤ 2 · 2^F`, `B ≤ Z` and `4 Kγ ≤ e`. -/
lemma root_bound {fT fW : Aff} {T w Z e B F : ℕ} (hI : LInv fT fW T w Z e B)
    (hT : T ≤ 2 * 2 ^ F) (hBZ : B ≤ Z) (he : 4 * Kγ ≤ (e : ℝ)) :
    (∀ lz lw, fT.ev lz lw ≤ Croot F * 2 ^ Z * (2 ^ lz + 2 ^ lw)) ∧
    (∀ lz lw, fW.ev lz lw ≤ Croot F * 2 ^ Z * (2 ^ lz + 2 ^ lw)) ∧
    ((T * 3 : ℕ) : ℝ) ≤ Croot F ∧ ((T * 3 : ℕ) : ℝ) * (w : ℝ) ^ 2 ≤ Croot F * 4 ^ Z := by
  have hKγ := Kγ_pos
  have he0 : (0 : ℝ) < e := by linarith
  have hex : Real.exp (4 * Kγ / e) ≤ 3 := by
    have h1 : 4 * Kγ / e ≤ 1 := (div_le_one he0).2 he
    have h2 := Real.exp_le_exp.2 h1
    have h3 := Real.exp_one_lt_d9
    linarith
  have hCA := CA_ge
  have h4Z : (0 : ℝ) ≤ 4 ^ Z := by positivity
  have harea : (T : ℝ) * (w : ℝ) ^ 2 ≤ 3 * CA * 4 ^ Z := by
    have h1 := hI.area_hi
    have h2 : CA * 4 ^ Z * Real.exp (4 * Kγ / e) ≤ CA * 4 ^ Z * 3 :=
      mul_le_mul_of_nonneg_left hex (by positivity)
    linarith
  have hT' : (T : ℝ) ≤ 2 * 2 ^ F := by exact_mod_cast hT
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hF0 : (0 : ℝ) ≤ 2 ^ F := by positivity
  have hM1 : (1 : ℝ) ≤ 6 * 2 ^ F * CA := by
    have : (1 : ℝ) ≤ 2 ^ F := one_le_pow₀ (by norm_num)
    nlinarith
  have hTw : (T : ℝ) * w ≤ (6 * 2 ^ F * CA) * 2 ^ Z := by
    have hsq : ((T : ℝ) * w) ^ 2 = T * (T * w ^ 2) := by ring
    have h1 : (T : ℝ) * (T * w ^ 2) ≤ (2 * 2 ^ F) * (3 * CA * 4 ^ Z) :=
      mul_le_mul hT' harea (by positivity) (by positivity)
    have h4 : (4 : ℝ) ^ Z = (2 ^ Z) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2 : (2 * 2 ^ F) * (3 * CA * 4 ^ Z) = (6 * 2 ^ F * CA) * (2 ^ Z) ^ 2 := by
      rw [h4]; ring
    have h3 : (6 * 2 ^ F * CA) * ((2 : ℝ) ^ Z) ^ 2 ≤ ((6 * 2 ^ F * CA) * 2 ^ Z) ^ 2 := by
      have hY : (0 : ℝ) ≤ ((2 : ℝ) ^ Z) ^ 2 := by positivity
      have e1 : ((6 * 2 ^ F * CA) * (2 : ℝ) ^ Z) ^ 2 = (6 * 2 ^ F * CA) ^ 2 * ((2 : ℝ) ^ Z) ^ 2 := by
        ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hY
    exact le_of_sq_le (by positivity) (by positivity) (by rw [hsq]; linarith) h3
  obtain ⟨-, hC6, hC9, -⟩ := Croot_ge F
  refine ⟨ev_le_root hI.bT hI.cT hI.costT hI.indT hBZ hTw,
    ev_le_root hI.bW hI.cW hI.costW hI.indW hBZ hTw, ?_, ?_⟩
  · push_cast; linarith
  · push_cast
    have : (T : ℝ) * 3 * (w : ℝ) ^ 2 = 3 * ((T : ℝ) * (w : ℝ) ^ 2) := by ring
    rw [this]
    have h9 : 9 * CA * 4 ^ Z ≤ Croot F * 4 ^ Z := mul_le_mul_of_nonneg_right hC9 h4Z
    linarith

/-- `T w ≤ 6 · 2^F · CA · 2^Z` at the root (from the area bound and `T ≤ 2 · 2^F`). -/
lemma root_Tw {fT fW : Aff} {T w Z e B F : ℕ} (hI : LInv fT fW T w Z e B)
    (hT : T ≤ 2 * 2 ^ F) (he : 4 * Kγ ≤ (e : ℝ)) :
    (T : ℝ) * w ≤ (6 * 2 ^ F * CA) * 2 ^ Z := by
  have hKγ := Kγ_pos
  have he0 : (0 : ℝ) < e := by linarith
  have hex : Real.exp (4 * Kγ / e) ≤ 3 := by
    have h1 : 4 * Kγ / e ≤ 1 := (div_le_one he0).2 he
    have h2 := Real.exp_le_exp.2 h1
    have h3 := Real.exp_one_lt_d9
    linarith
  have hCA := CA_ge
  have harea : (T : ℝ) * (w : ℝ) ^ 2 ≤ 3 * CA * 4 ^ Z := by
    have h1 := hI.area_hi
    have h2 : CA * 4 ^ Z * Real.exp (4 * Kγ / e) ≤ CA * 4 ^ Z * 3 :=
      mul_le_mul_of_nonneg_left hex (by positivity)
    linarith
  have hT' : (T : ℝ) ≤ 2 * 2 ^ F := by exact_mod_cast hT
  have hF0 : (0 : ℝ) ≤ 2 ^ F := by positivity
  have hM1 : (1 : ℝ) ≤ 6 * 2 ^ F * CA := by
    have : (1 : ℝ) ≤ 2 ^ F := one_le_pow₀ (by norm_num)
    nlinarith
  have hsq : ((T : ℝ) * w) ^ 2 = T * (T * w ^ 2) := by ring
  have h1 : (T : ℝ) * (T * w ^ 2) ≤ (2 * 2 ^ F) * (3 * CA * 4 ^ Z) :=
    mul_le_mul hT' harea (by positivity) (by positivity)
  have h4 : (4 : ℝ) ^ Z = (2 ^ Z) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : (2 * 2 ^ F) * (3 * CA * 4 ^ Z) = (6 * 2 ^ F * CA) * (2 ^ Z) ^ 2 := by
    rw [h4]; ring
  have h3 : (6 * 2 ^ F * CA) * ((2 : ℝ) ^ Z) ^ 2 ≤ ((6 * 2 ^ F * CA) * 2 ^ Z) ^ 2 := by
    have hY : (0 : ℝ) ≤ ((2 : ℝ) ^ Z) ^ 2 := by positivity
    have e1 : ((6 * 2 ^ F * CA) * (2 : ℝ) ^ Z) ^ 2 = (6 * 2 ^ F * CA) ^ 2 * ((2 : ℝ) ^ Z) ^ 2 := by
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hY
  exact le_of_sq_le (by positivity) (by positivity) (by rw [hsq]; linarith) h3

/-- The description-size constant at the root. -/
noncomputable def Cs (F : ℕ) : ℝ := 41000 * (2 * KC * (6 * 2 ^ F * CA) + 1) ^ 3

lemma Cs_nonneg (F : ℕ) : 0 ≤ Cs F := by
  have := KC_pos; have := CA_ge; unfold Cs; positivity

/-- **The description size at the root** from the invariant: `Cs F · (2^Z)⁴ · 2^lz · 2^lw`. -/
lemma root_size {bexp m nb K : ℕ} {hc jc : ℕ → ℕ} {H T w Z e B F : ℕ}
    (D : TD K hc jc H T w) (hI : LInv (towerAffT bexp m nb D) (towerAffW bexp m nb D) T w Z e B)
    (hT : T ≤ 2 * 2 ^ F) (hBZ : B ≤ Z) (he : 4 * Kγ ≤ (e : ℝ)) (lz lw : ℕ) :
    (tower bexp m nb D).scost lz lw ≤ Cs F * (2 ^ Z) ^ 4 * (2 ^ lz * 2 ^ lw) := by
  have h1 := tower_scost_le bexp m nb D lz lw
  have h2 := towerAffS_le bexp m nb D
  have hTw := root_Tw hI hT he
  have hKC := KC_pos
  have hCA := CA_ge
  set M0 : ℝ := 6 * 2 ^ F * CA with hM0
  set y : ℝ := 2 ^ Z with hy
  have hy1 : 1 ≤ y := one_le_pow₀ (by norm_num)
  have hX0 := towerX_nonneg bexp m nb D
  have hX : towerX bexp m nb D ≤ 2 * KC * M0 * y := by
    unfold towerX
    have a1 := hI.costT
    have a2 := hI.costW
    have a3 := hI.aW
    have a4 : KC * T * w ≤ KC * (M0 * y) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hTw hKC.le
    nlinarith
  have hb : (towerAffT bexp m nb D).b ≤ 41 * y := by
    have h1 := hI.indT
    have h2 : (2 : ℝ) ^ B ≤ y := by rw [hy]; exact pow_le_pow_right₀ (by norm_num) hBZ
    linarith
  have hb0 := towerAffT_b_nonneg bexp m nb D
  have hΦ : Φs (towerX bexp m nb D) ≤ 1000 * (2 * KC * M0 + 1) ^ 3 * y ^ 3 := by
    unfold Φs
    have h3 : towerX bexp m nb D + 1 ≤ (2 * KC * M0 + 1) * y := by nlinarith
    have h4 := pow_le_pow_left₀ (by linarith) h3 3
    have e1 : ((2 * KC * M0 + 1) * y) ^ 3 = (2 * KC * M0 + 1) ^ 3 * y ^ 3 := by ring
    rw [e1] at h4
    linarith
  have hΦ0 := Φs_nonneg hX0
  have hU : (0 : ℝ) ≤ 2 ^ lz * 2 ^ lw := by positivity
  have h5 : Φs (towerX bexp m nb D) * (towerAffT bexp m nb D).b ≤
      1000 * (2 * KC * M0 + 1) ^ 3 * y ^ 3 * (41 * y) :=
    mul_le_mul hΦ hb hb0 (by positivity)
  have h6 : towerAffS bexp m nb D * (2 ^ lz * 2 ^ lw) ≤ Cs F * y ^ 4 * (2 ^ lz * 2 ^ lw) := by
    apply mul_le_mul_of_nonneg_right _ hU
    have : 1000 * (2 * KC * M0 + 1) ^ 3 * y ^ 3 * (41 * y) = Cs F * y ^ 4 := by
      unfold Cs; rw [← hM0]; ring
    linarith
  linarith

/-- The colour exponent of the root's children, `f₀ = pσ + ⌈77 e₀/100⌉`. -/
noncomputable def Froot : ℕ := pσ + (77 * eStart + 99) / 100

set_option maxHeartbeats 4000000 in
/-- **The bounds of the concrete tower** for one large schedule: for `S.OK`,
`SchedRatios S eStart`, `S.e 0 = eStart`, `gexp ≤ 2n + 8 + Mc`, `PolyN⁴ ≤ 2^n`, `1000 ≤ n`,
`10 bexp ≤ n` and `Σ_{j ≤ J} e_j ≤ P` with `2 (8P + 1) ≤ n`. -/
theorem towerBound_sched (hS : S.OK) (hR : SchedRatios S eStart) {Mc : ℕ}
    (hm : S.gexp cC ≤ 2 * S.n + 8 + Mc) (hpoly : PolyN Mc S.n ^ 4 ≤ 2 ^ S.n)
    (hn : 1000 ≤ S.n) (hb : 10 * S.bexp ≤ S.n) {P : ℕ}
    (hP : ∑ j ∈ range (S.J + 1), S.e j ≤ P) (hPn : 2 * (8 * P + 1) ≤ S.n)
    (he0 : S.e 0 = eStart) :
    ∃ (T w : ℕ) (D : TD (KS S) S.hc (jcS S) S.L T w),
      (∀ lz lw, (tower S.bexp (S.gexp cC) (nbW S.n) D).tcost lz lw ≤
        Croot Froot * 2 ^ (S.n - 1) * (2 ^ lz + 2 ^ lw)) ∧
      (∀ lz lw, (tower S.bexp (S.gexp cC) (nbW S.n) D).wcost lz lw ≤
        Croot Froot * 2 ^ (S.n - 1) * (2 ^ lz + 2 ^ lw)) ∧
      ((T * 3 : ℕ) : ℝ) ≤ Croot Froot ∧
      ((T * 3 : ℕ) : ℝ) * (w : ℝ) ^ 2 ≤ Croot Froot * 4 ^ (S.n - 1) ∧
      (∀ lz lw, (tower S.bexp (S.gexp cC) (nbW S.n) D).scost lz lw ≤
        Cs Froot * (2 ^ (S.n - 1)) ^ 4 * (2 ^ lz * 2 ^ lw)) := by
  have hL := hS.JL
  have he9 : 1000000000 ≤ eStart :=
    le_trans (le_trans (by norm_num) (bigE_of_ge le_rfl).1) eBig_le_eStart
  have hz := zexp_lo S.n (by omega)
  have hle := hR.leaf_e
  have hL9 : 1000000000 * S.L ≤ S.n := le_trans (Nat.mul_le_mul_right _ he9) (L_le_n' hS hR)
  have hf0 : S.hc 0 = S.f (S.L - 1) := by
    unfold Sched.hc; rw [if_pos (by omega), Nat.sub_zero]
  have hj0 : jcS S 0 = S.e (S.L - 1) - S.f (S.L - 1) := by
    unfold jcS; rw [if_pos (by omega), Nat.sub_zero]
  have hfe := S.f_le_e hS (S.L - 1) (by omega)
  have hfl := hS.f_late (S.L - 1) (by omega)
  have heL := hR.e_ge (S.L - 1) (by omega)
  -- the polynomial terms
  have hpc : ∀ H, 1 ≤ H → H + 1 ≤ S.L →
      10 ^ 5 * (((S.hc H + jcS S H : ℕ) : ℝ) + Fintype.card (WW (S.gexp cC) S.hc (jcS S) H) +
        libK (S.hc H) (jcS S H) (DW S.bexp S.hc (jcS S) H) (nbW S.n) + 10) ≤
        (2 : ℝ) ^ S.hexp H := fun H h1 h2 =>
    (poly_coded hS hm h1 h2).trans (polyN_le_two_pow hpoly
      (by have := S.zexp_le_hexp hS h1 (by omega); omega))
  have hl1 : 2 * S.bexp + 12 ≤ S.hc 0 + 2 * jcS S 0 := by rw [hf0, hj0]; omega
  have hl2 : S.hc 0 + 4 ≤ 2 * jcS S 0 + 2 * S.bexp := by
    rw [hf0, hj0, hfl]; rw [hfl] at hfe; unfold pσ at hfe ⊢; omega
  have hpl : 10 ^ 5 * (((S.hc 0 + jcS S 0 : ℕ) : ℝ) + (Micro.ipL S.bexp (S.gexp cC) (KS S)).length +
        Fintype.card (Micro.ScrM S.bexp (S.gexp cC) (KS S)) + KS S +
        Fintype.card (Prog.LW (S.gexp cC)) +
        libK (S.hc 0) (jcS S 0) (Fin S.bexp) (nbW S.n) + 10) ≤ (2 : ℝ) ^ ahL S :=
    (poly_leaf hS hm (by omega) (KS_le S)).trans (polyN_le_two_pow hpoly
      (by unfold ahL alL; rw [hf0, hj0]; omega))
  obtain ⟨T, w, D, hT, hI⟩ :=
    tower_levels (S.gexp cC) (nbW S.n) hS hR hpc hl1 hl2 hpl S.L (by omega) le_rfl
  have hhc : S.hc (S.L - 1) = Froot := by
    unfold Sched.hc Froot; rw [if_pos (by omega), Nat.sub_self, hS.f_pre 0 (Nat.zero_le _), he0]
  rw [hhc] at hT
  have hBZ := Bs_le_hexp hS hR hP (by omega)
  have hZ : S.hexp S.L = S.n - 1 := S.hexp_L hS
  rw [hZ] at hI hBZ
  have he' : 4 * Kγ ≤ ((S.e (S.L - S.L) : ℕ) : ℝ) := by
    rw [Nat.sub_self, he0]; exact (bigE_of_ge eBig_le_eStart).2.2.2
  obtain ⟨h1, h2, h3, h4⟩ := root_bound hI hT hBZ he'
  exact ⟨T, w, D, fun lz lw => (tower_tcost_le S.bexp (S.gexp cC) (nbW S.n) D lz lw).trans (h1 lz lw),
    fun lz lw => (tower_wcost_le S.bexp (S.gexp cC) (nbW S.n) D lz lw).trans (h2 lz lw), h3, h4,
    fun lz lw => root_size D hI hT hBZ he' lz lw⟩

/-! ### The tower counts for the concrete towers -/

/-- **The tower counts** (the area bound and the resource recurrence; in place of their record
bounds, which are not stated as record sums, the coefficient bounds of `LInv`): the concrete towers
of all large schedules `Sq q` satisfy the bounds of `TowerBound`, with one constant. -/
theorem towerCounts : TowerCounts := by
  obtain ⟨Mc, hMc⟩ := exists_pow_lt_of_lt_one (cAmp_pos kStart) (by norm_num : (1 / 2 : ℝ) < 1)
  have hcC : 0 < cC := cAmp_pos kStart
  have he3 : 3 ≤ eStart := le_trans (by norm_num) eStart_ge
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((sched_ratios eStart eStart_ge).and
    ((prefix_bounds eStart he3).and ((ev_log_le 224 1 (by norm_num : (0 : ℝ) < 1 / 2)).and
    ((ev_log_le 8 0 (by norm_num : (0 : ℝ) < 1 / 10)).and ((ev_log_ge 2).and
    ((ev_polyN Mc).and (eventually_ge_atTop 1000)))))))
  unfold TowerCounts
  refine ⟨N, Croot Froot + Cs Froot, add_nonneg (Croot_nonneg _) (Cs_nonneg _), fun q hq _ => ?_⟩
  obtain ⟨⟨hS, hR⟩, ⟨hPn, -, -⟩, hl224, hl8, hl2, hpoly, hn⟩ := hN (q + 1) (by omega)
  have hn2 : 2 ≤ q + 1 := by omega
  have hbx := bexpn_log (q + 1) hn2 hl2
  have hb : 10 * (Sq q).bexp ≤ (Sq q).n := by
    have h1 : ((10 * bexpn (q + 1) : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      push_cast at hl8 hbx ⊢; linarith
    exact_mod_cast h1
  have hP : ∑ j ∈ range ((Sq q).J + 1), (Sq q).e j ≤ Pn eStart (q + 1) := by
    show ∑ j ∈ range (Jn eStart (q + 1) + 1), eC eStart (q + 1) j ≤
      ∑ j ∈ range (Jn eStart (q + 1) + 2), pre eStart j
    have hc : ∀ j ∈ range (Jn eStart (q + 1) + 1), eC eStart (q + 1) j = pre eStart j :=
      fun j hj => eC_pre (by rw [mem_range] at hj; omega)
    rw [sum_congr rfl hc]
    exact sum_le_sum_of_subset (range_subset_range.2 (by omega))
  have hPn' : 2 * (8 * Pn eStart (q + 1) + 1) ≤ (Sq q).n := by
    have h1 : ((2 * (8 * Pn eStart (q + 1) + 1) : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      push_cast at hl224 hPn ⊢; linarith
    exact_mod_cast h1
  have he0 : (Sq q).e 0 = eStart := by
    show eC eStart (q + 1) 0 = eStart
    rw [eC_pre (by omega), pre_zero]
  obtain ⟨T, w, D, h1, h2, h3, h4, h5⟩ := towerBound_sched (S := Sq q) hS hR
    (gexp_le hS hcC hMc.le) hpoly hn hb hP hPn' he0
  have hq1 : (Sq q).n - 1 = q := by show q + 1 - 1 = q; omega
  rw [hq1] at h1 h2 h4 h5
  unfold TowerBound
  have hC1 := Croot_nonneg Froot
  have hC2 := Cs_nonneg Froot
  have hq0 : (0 : ℝ) ≤ 2 ^ q := by positivity
  refine ⟨T, w, D, fun lz lw => ?_, fun lz lw => ?_, ?_, ?_, fun lz lw => ?_⟩
  · have hp : (0 : ℝ) ≤ 2 ^ lz + 2 ^ lw := by positivity
    have := h1 lz lw
    have : Croot Froot * 2 ^ q * (2 ^ lz + 2 ^ lw) ≤
        (Croot Froot + Cs Froot) * 2 ^ q * (2 ^ lz + 2 ^ lw) := by
      apply mul_le_mul_of_nonneg_right _ hp
      exact mul_le_mul_of_nonneg_right (by linarith) hq0
    linarith
  · have hp : (0 : ℝ) ≤ 2 ^ lz + 2 ^ lw := by positivity
    have := h2 lz lw
    have : Croot Froot * 2 ^ q * (2 ^ lz + 2 ^ lw) ≤
        (Croot Froot + Cs Froot) * 2 ^ q * (2 ^ lz + 2 ^ lw) := by
      apply mul_le_mul_of_nonneg_right _ hp
      exact mul_le_mul_of_nonneg_right (by linarith) hq0
    linarith
  · linarith
  · have : Croot Froot * 4 ^ q ≤ (Croot Froot + Cs Froot) * 4 ^ q :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · have hp : (0 : ℝ) ≤ 2 ^ lz * 2 ^ lw := by positivity
    have := h5 lz lw
    have : Cs Froot * (2 ^ q) ^ 4 * (2 ^ lz * 2 ^ lw) ≤
        (Croot Froot + Cs Froot) * (2 ^ q) ^ 4 * (2 ^ lz * 2 ^ lw) := by
      apply mul_le_mul_of_nonneg_right _ hp
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

/-! ### The count display and the split-label clause of the fixed-accuracy proposition -/

/-- The three coefficients of the affine form `f` lie in `[0, B]`. -/
def Aff.CoeffLe (f : Aff) (B : ℝ) : Prop :=
  0 ≤ f.a ∧ f.a ≤ B ∧ 0 ≤ f.b ∧ f.b ≤ B ∧ 0 ≤ f.c ∧ f.c ≤ B

/-- **The count display and the split-label clause of the fixed-accuracy proposition for a tower**
(a clause of the description; constant `C`, `d = 2^q`; the record display is not stated). A tower of
the schedule `Sq q` whose top level has at most `C` outer events, all of the width `w`
(`towerTriple`), of total area `∑ₑ wₑ² ≤ C d²`, and whose one invocation with a label split into
`lz` undecoded and `lw` decoded wires costs, for all `lz lw` and apart from the preparation and
storage of the top-level resources, at most `a 2^lz + b 2^lw + c` non-Clifford gates (`towerAffT`)
and `a' 2^lz + b' 2^lw + c'` temporaries (`towerAffW`), with all six coefficients in `[0, C d]`. In
both forms the first coefficient is the part paid once per value of the undecoded part, the second
the part paid once per value of the decoded part, the third the rest; in the gate form the first
includes the split loads of instruction bits and, at the large leaf, the bilinear correction loads,
the second the decoded indicators (`Count/Affine`). -/
def TowerVolumes (q : ℕ) (C : ℝ) : Prop :=
  ∃ (T w : ℕ) (D : TDq q T w),
    AffLe (towq D).tcost (towerAffT (Sq q).bexp ((Sq q).gexp cC) (nbW (Sq q).n) D) ∧
    AffLe (towq D).wcost (towerAffW (Sq q).bexp ((Sq q).gexp cC) (nbW (Sq q).n) D) ∧
    (towerAffT (Sq q).bexp ((Sq q).gexp cC) (nbW (Sq q).n) D).CoeffLe (C * 2 ^ q) ∧
    (towerAffW (Sq q).bexp ((Sq q).gexp cC) (nbW (Sq q).n) D).CoeffLe (C * 2 ^ q) ∧
    (Fintype.card (towq D).Ev : ℝ) ≤ C ∧ (towq D).area ≤ C * 4 ^ q

/-- The three coefficients of one affine form at the root lie in `[0, Croot F · 2^Z]`, for
nonnegative `a, b, c`, `a + c ≤ KC T w`, `b + 3 ≤ 41 · 2^B`, `B ≤ Z` and
`T w ≤ 6 · 2^F · CA · 2^Z`. -/
lemma Aff.coeffLe_root {f : Aff} {T w Z B F : ℕ} (ha : 0 ≤ f.a) (hb : 0 ≤ f.b) (hc : 0 ≤ f.c)
    (hac : f.a + f.c ≤ KC * T * w) (hind : f.b + 3 ≤ 41 * 2 ^ B) (hBZ : B ≤ Z)
    (hTw : (T : ℝ) * w ≤ (6 * 2 ^ F * CA) * 2 ^ Z) :
    f.CoeffLe (Croot F * 2 ^ Z) := by
  have hKC := KC_pos
  obtain ⟨hC1, -, -, hC2⟩ := Croot_ge F
  have hy0 : (0 : ℝ) ≤ 2 ^ Z := by positivity
  have hB : (2 : ℝ) ^ B ≤ 2 ^ Z := pow_le_pow_right₀ (by norm_num) hBZ
  have hK1 : f.a + f.c ≤ KC * (6 * 2 ^ F * CA) * 2 ^ Z := by
    calc f.a + f.c ≤ KC * T * w := hac
      _ = KC * (T * w) := by ring
      _ ≤ KC * ((6 * 2 ^ F * CA) * 2 ^ Z) := mul_le_mul_of_nonneg_left hTw hKC.le
      _ = KC * (6 * 2 ^ F * CA) * 2 ^ Z := by ring
  have hK2 : KC * (6 * 2 ^ F * CA) * 2 ^ Z ≤ Croot F * 2 ^ Z :=
    mul_le_mul_of_nonneg_right (by linarith) hy0
  have hb2 : 41 * (2 : ℝ) ^ Z ≤ Croot F * 2 ^ Z := mul_le_mul_of_nonneg_right hC2 hy0
  unfold Aff.CoeffLe
  refine ⟨ha, by linarith, hb, by linarith, hc, by linarith⟩

/-- **The concrete tower of one large schedule at its root**: the invariant `LInv` of its
affine forms at the root, with `T ≤ 2 · 2^Froot` and `Bs S S.L ≤ S.n - 1` (the facts that
`towerBound_sched` passes to `root_bound`), under the nine premises of `towerBound_sched`
(`S.OK`, `SchedRatios S eStart`, `S.e 0 = eStart` and its size bounds). -/
lemma towerSched_root (hS : S.OK) (hR : SchedRatios S eStart) {Mc : ℕ}
    (hm : S.gexp cC ≤ 2 * S.n + 8 + Mc) (hpoly : PolyN Mc S.n ^ 4 ≤ 2 ^ S.n)
    (hn : 1000 ≤ S.n) (hb : 10 * S.bexp ≤ S.n) {P : ℕ}
    (hP : ∑ j ∈ range (S.J + 1), S.e j ≤ P) (hPn : 2 * (8 * P + 1) ≤ S.n)
    (he0 : S.e 0 = eStart) :
    ∃ (T w : ℕ) (D : TD (KS S) S.hc (jcS S) S.L T w), T ≤ 2 * 2 ^ Froot ∧
      LInv (towerAffT S.bexp (S.gexp cC) (nbW S.n) D) (towerAffW S.bexp (S.gexp cC) (nbW S.n) D)
        T w (S.n - 1) (S.e (S.L - S.L)) (Bs S S.L) ∧ Bs S S.L ≤ S.n - 1 := by
  have hL := hS.JL
  have he9 : 1000000000 ≤ eStart :=
    le_trans (le_trans (by norm_num) (bigE_of_ge le_rfl).1) eBig_le_eStart
  have hz := zexp_lo S.n (by omega)
  have hle := hR.leaf_e
  have hL9 : 1000000000 * S.L ≤ S.n := le_trans (Nat.mul_le_mul_right _ he9) (L_le_n' hS hR)
  have hf0 : S.hc 0 = S.f (S.L - 1) := by
    unfold Sched.hc; rw [if_pos (by omega), Nat.sub_zero]
  have hj0 : jcS S 0 = S.e (S.L - 1) - S.f (S.L - 1) := by
    unfold jcS; rw [if_pos (by omega), Nat.sub_zero]
  have hfe := S.f_le_e hS (S.L - 1) (by omega)
  have hfl := hS.f_late (S.L - 1) (by omega)
  have heL := hR.e_ge (S.L - 1) (by omega)
  -- the polynomial terms
  have hpc : ∀ H, 1 ≤ H → H + 1 ≤ S.L →
      10 ^ 5 * (((S.hc H + jcS S H : ℕ) : ℝ) + Fintype.card (WW (S.gexp cC) S.hc (jcS S) H) +
        libK (S.hc H) (jcS S H) (DW S.bexp S.hc (jcS S) H) (nbW S.n) + 10) ≤
        (2 : ℝ) ^ S.hexp H := fun H h1 h2 =>
    (poly_coded hS hm h1 h2).trans (polyN_le_two_pow hpoly
      (by have := S.zexp_le_hexp hS h1 (by omega); omega))
  have hl1 : 2 * S.bexp + 12 ≤ S.hc 0 + 2 * jcS S 0 := by rw [hf0, hj0]; omega
  have hl2 : S.hc 0 + 4 ≤ 2 * jcS S 0 + 2 * S.bexp := by
    rw [hf0, hj0, hfl]; rw [hfl] at hfe; unfold pσ at hfe ⊢; omega
  have hpl : 10 ^ 5 * (((S.hc 0 + jcS S 0 : ℕ) : ℝ) + (Micro.ipL S.bexp (S.gexp cC) (KS S)).length +
        Fintype.card (Micro.ScrM S.bexp (S.gexp cC) (KS S)) + KS S +
        Fintype.card (Prog.LW (S.gexp cC)) +
        libK (S.hc 0) (jcS S 0) (Fin S.bexp) (nbW S.n) + 10) ≤ (2 : ℝ) ^ ahL S :=
    (poly_leaf hS hm (by omega) (KS_le S)).trans (polyN_le_two_pow hpoly
      (by unfold ahL alL; rw [hf0, hj0]; omega))
  obtain ⟨T, w, D, hT, hI⟩ :=
    tower_levels (S.gexp cC) (nbW S.n) hS hR hpc hl1 hl2 hpl S.L (by omega) le_rfl
  have hhc : S.hc (S.L - 1) = Froot := by
    unfold Sched.hc Froot; rw [if_pos (by omega), Nat.sub_self, hS.f_pre 0 (Nat.zero_le _), he0]
  rw [hhc] at hT
  have hBZ := Bs_le_hexp hS hR hP (by omega)
  have hZ : S.hexp S.L = S.n - 1 := S.hexp_L hS
  rw [hZ] at hI hBZ
  exact ⟨T, w, D, hT, hI, hBZ⟩

/-- **The count display and the split-label clause of the fixed-accuracy proposition** (the area
bound and the resource recurrence of the tower counts; in place of their record bounds the
coefficient bounds of `LInv`; the record displays are not stated): for one constant
`C` and every `q ≥ q₀`, with no schedule premise, some tower of `Sq q` satisfies the bounds of
`TowerVolumes q C` (in the proof, the concrete tower). -/
theorem towerVolumes : ∃ (q₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q, q₀ ≤ q → TowerVolumes q C := by
  obtain ⟨Mc, hMc⟩ := exists_pow_lt_of_lt_one (cAmp_pos kStart) (by norm_num : (1 / 2 : ℝ) < 1)
  have hcC : 0 < cC := cAmp_pos kStart
  have he3 : 3 ≤ eStart := le_trans (by norm_num) eStart_ge
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((sched_ratios eStart eStart_ge).and
    ((prefix_bounds eStart he3).and ((ev_log_le 224 1 (by norm_num : (0 : ℝ) < 1 / 2)).and
    ((ev_log_le 8 0 (by norm_num : (0 : ℝ) < 1 / 10)).and ((ev_log_ge 2).and
    ((ev_polyN Mc).and (eventually_ge_atTop 1000)))))))
  refine ⟨N, Croot Froot, Croot_nonneg _, fun q hq => ?_⟩
  obtain ⟨⟨hS, hR⟩, ⟨hPn, -, -⟩, hl224, hl8, hl2, hpoly, hn⟩ := hN (q + 1) (by omega)
  have hn2 : 2 ≤ q + 1 := by omega
  have hbx := bexpn_log (q + 1) hn2 hl2
  have hb : 10 * (Sq q).bexp ≤ (Sq q).n := by
    have h1 : ((10 * bexpn (q + 1) : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      push_cast at hl8 hbx ⊢; linarith
    exact_mod_cast h1
  have hP : ∑ j ∈ range ((Sq q).J + 1), (Sq q).e j ≤ Pn eStart (q + 1) := by
    show ∑ j ∈ range (Jn eStart (q + 1) + 1), eC eStart (q + 1) j ≤
      ∑ j ∈ range (Jn eStart (q + 1) + 2), pre eStart j
    have hc : ∀ j ∈ range (Jn eStart (q + 1) + 1), eC eStart (q + 1) j = pre eStart j :=
      fun j hj => eC_pre (by rw [mem_range] at hj; omega)
    rw [sum_congr rfl hc]
    exact sum_le_sum_of_subset (range_subset_range.2 (by omega))
  have hPn' : 2 * (8 * Pn eStart (q + 1) + 1) ≤ (Sq q).n := by
    have h1 : ((2 * (8 * Pn eStart (q + 1) + 1) : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      push_cast at hl224 hPn ⊢; linarith
    exact_mod_cast h1
  have he0 : (Sq q).e 0 = eStart := by
    show eC eStart (q + 1) 0 = eStart
    rw [eC_pre (by omega), pre_zero]
  obtain ⟨T, w, D, hT, hI, hBZ⟩ := towerSched_root (S := Sq q) hS hR (gexp_le hS hcC hMc.le)
    hpoly hn hb hP hPn' he0
  have he' : 4 * Kγ ≤ (((Sq q).e ((Sq q).L - (Sq q).L) : ℕ) : ℝ) := by
    rw [Nat.sub_self, he0]; exact (bigE_of_ge eBig_le_eStart).2.2.2
  obtain ⟨-, -, h3, h4⟩ := root_bound hI hT hBZ he'
  have hTw := root_Tw hI hT he'
  have cT := Aff.coeffLe_root hI.aT hI.bT hI.cT hI.costT hI.indT hBZ hTw
  have cW := Aff.coeffLe_root hI.aW hI.bW hI.cW hI.costW hI.indW hBZ hTw
  have hq1 : (Sq q).n - 1 = q := by show q + 1 - 1 = q; omega
  rw [hq1] at cT cW h4
  have hcE : Fintype.card (towq D).Ev = T * 3 := (towerTriple _ _ _ D).card_Ev
  have hA : (towq D).area = ((T * 3 : ℕ) : ℝ) * (w : ℝ) ^ 2 := (towerTriple _ _ _ D).area_eq
  refine ⟨T, w, D, tower_tcost_le _ _ _ D, tower_wcost_le _ _ _ D, cT, cW, ?_, ?_⟩
  · rw [hcE]; exact h3
  · rw [hA]; exact h4

/-- The count display and the split-label clause of the fixed-accuracy proposition with the six
numbers only asserted to exist (the form of the description); from `towerVolumes`, taking the
coefficients of `towerAffT` and `towerAffW` as the numbers. -/
theorem towerVolumes_exists : ∃ (q₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q, q₀ ≤ q →
    ∃ (T w : ℕ) (D : TDq q T w) (f f' : Aff),
      AffLe (towq D).tcost f ∧ AffLe (towq D).wcost f' ∧
      f.CoeffLe (C * 2 ^ q) ∧ f'.CoeffLe (C * 2 ^ q) ∧
      (Fintype.card (towq D).Ev : ℝ) ≤ C ∧ (towq D).area ≤ C * 4 ^ q := by
  obtain ⟨q₀, C, hC, h⟩ := towerVolumes
  refine ⟨q₀, C, hC, fun q hq => ?_⟩
  obtain ⟨T, w, D, hT, hW, cT, cW, hE, hA⟩ := h q hq
  exact ⟨T, w, D, _, _, hT, hW, cT, cW, hE, hA⟩

/-- **The resource part of `TowerBound`**: the counts, the number of triples and the area of one
tower of `Sq q`, without the additional description-size clause of `TowerBound`. -/
def TowerBoundRes (q : ℕ) (C : ℝ) : Prop :=
  ∃ (T w : ℕ) (D : TDq q T w),
    (∀ lz lw, (towq D).tcost lz lw ≤ C * 2 ^ q * (2 ^ lz + 2 ^ lw)) ∧
    (∀ lz lw, (towq D).wcost lz lw ≤ C * 2 ^ q * (2 ^ lz + 2 ^ lw)) ∧
    ((T * 3 : ℕ) : ℝ) ≤ C ∧ ((T * 3 : ℕ) : ℝ) * (w : ℝ) ^ 2 ≤ C * 4 ^ q

/-- **The resource part of `TowerCounts`**. -/
def TowerCountsRes : Prop :=
  ∃ (q₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q, q₀ ≤ q → (Sq q).OK → TowerBoundRes q C

/-- `TowerBound` contains its resource part. -/
lemma TowerBound.res {q : ℕ} {C : ℝ} (h : TowerBound q C) : TowerBoundRes q C := by
  obtain ⟨T, w, D, h1, h2, h3, h4, -⟩ := h
  exact ⟨T, w, D, h1, h2, h3, h4⟩

/-- `TowerCounts` contains its resource part. -/
lemma TowerCounts.res (h : TowerCounts) : TowerCountsRes := by
  obtain ⟨q₀, C, hC, hq⟩ := h
  exact ⟨q₀, C, hC, fun q h1 h2 => TowerBound.res (hq q h1 h2)⟩

/-- For `0 ≤ C`, `TowerVolumes` gives the bounds of `TowerBoundRes`,
with the constant `2C`. -/
theorem TowerVolumes.towerBound {q : ℕ} {C : ℝ} (hC : 0 ≤ C) (h : TowerVolumes q C) :
    TowerBoundRes q (2 * C) := by
  obtain ⟨T, w, D, hT, hW, ⟨-, ha, -, hb, -, hc⟩, ⟨-, ha', -, hb', -, hc'⟩,
    hcard, harea⟩ := h
  have hd : (0 : ℝ) ≤ C * 2 ^ q := by positivity
  have key : ∀ (f : Aff) (lz lw : ℕ), f.a ≤ C * 2 ^ q → f.b ≤ C * 2 ^ q → f.c ≤ C * 2 ^ q →
      f.ev lz lw ≤ 2 * C * 2 ^ q * (2 ^ lz + 2 ^ lw) := by
    intro f lz lw h1 h2 h3
    unfold Aff.ev
    have hu : (1 : ℝ) ≤ 2 ^ lz := one_le_pow₀ (by norm_num)
    have hv : (1 : ℝ) ≤ 2 ^ lw := one_le_pow₀ (by norm_num)
    have e1 : f.a * 2 ^ lz ≤ C * 2 ^ q * 2 ^ lz := mul_le_mul_of_nonneg_right h1 (by positivity)
    have e2 : f.b * 2 ^ lw ≤ C * 2 ^ q * 2 ^ lw := mul_le_mul_of_nonneg_right h2 (by positivity)
    have e3 : C * 2 ^ q ≤ C * 2 ^ q * 2 ^ lz := le_mul_of_one_le_right hd hu
    have e4 : 0 ≤ C * 2 ^ q * 2 ^ lw := by positivity
    nlinarith
  have hcE : Fintype.card (towq D).Ev = T * 3 := (towerTriple _ _ _ D).card_Ev
  have hA : (towq D).area = ((T * 3 : ℕ) : ℝ) * (w : ℝ) ^ 2 := (towerTriple _ _ _ D).area_eq
  have h4 : (0 : ℝ) ≤ C * 4 ^ q := by positivity
  refine ⟨T, w, D, fun lz lw => (hT lz lw).trans (key _ lz lw ha hb hc),
    fun lz lw => (hW lz lw).trans (key _ lz lw ha' hb' hc'), ?_, ?_⟩
  · rw [hcE] at hcard; push_cast at hcard ⊢; linarith
  · rw [hA] at harea; linarith

/-- `TowerCountsRes` from `towerVolumes`' form (constant `2C`; the
premise `(Sq q).OK` is not used). The `TowerCounts` also bounds the description sizes;
`towerCounts` proves it. -/
theorem towerCounts_of_volumes
    (h : ∃ (q₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q, q₀ ≤ q → TowerVolumes q C) : TowerCountsRes := by
  obtain ⟨q₀, C, hC, hq⟩ := h
  exact ⟨q₀, 2 * C, by linarith, fun q hq' _ => (hq q hq').towerBound hC⟩

/-! ### The endpoint -/

/-- **The graded uniform synthesis theorem** (Theorem 1.1 in graded form, by the graded endgame):
for one constant `C`, every `U ∈ U(N)` (`N ≥ 2`) at every error `0 < ε ≤ 1/2` has a graded witness
(a finite adaptive circuit with its corrected action on every measurement record and full-output
diamond error at most `ε`) whose worst-record non-Clifford count and peak live width are at most
`C (N √ℓ + ℓ)`, `ℓ = log₂ (1/ε)`. Proved through the graded compiler (`concCompiler`), the concrete
family (`concFamily_of_counts`) and the tower counts (`towerCounts`). The count charges `T`, `T†`
and Toffoli one unit each (`Gate.cost`); Theorem 1.1 for Clifford+T circuits, with a witness whose
circuit has no Toffoli gate, is `graded_uniform_cliffordT` (`Count/CliffordT.lean`). -/
theorem graded_uniform : GradedUniformStatement := graded_uniform_of_counts towerCounts

/-! ### Certified output of the sampler -/

/-- **The interface of the graded endgame for sampled programs.** For any selector of programs
whose word choices are admissible and whose samples pass the root test `‖blk − cX'‖ ≤ c/4` (a test
on the classically computed actual block; `Prog.sampProg_block` identifies it with the circuit's
clean block, and `Prog.sampProg_fail` shows that the sampler passes it with probability at least
`1 − e^{−(q+1)²}`), the selected programs satisfy everything the graded endgame uses, with the
tower counts. The correctness of the output therefore depends on the random choices of the compiler
only through the tests that it performs. The norm need not be computed: by `Prog.sampProg_roottest`
every sample accepted by a sound computable test passes (for instance the exact trace-power
comparison of `Prog.sampProg_tptest`), and such a test still accepts a drawn sample with probability
at least `1 − e^{−(q+1)²}`. **Sampled basis words** (the compiler): the words read from any table of
accepted pairs are admissible (`Prog.wordsOK_tab_Sq`, `Prog.Selector.passes_of_tables`), and with
the table drawn first the same root test accepts an attempt with probability at least
`1 − e^{−(q+1)²}` (`Prog.tabProg_roottest`). A selector also fixes the public thresholds of the
trace-power clipping rule inside the tree; they are arbitrary. -/
noncomputable def selInterface (sel : Prog.Selector) {q₁ : ℕ} (hsel : sel.Passes q₁) :
    FixedAccuracyCompiler :=
  Prog.selCompiler sel hsel (selFamily_of_counts towerCounts sel hsel)

lemma selInterface_prog (sel : Prog.Selector) {q₁ : ℕ} (hsel : sel.Passes q₁) :
    (selInterface sel hsel).prog = Prog.selProg sel := rfl

lemma selInterface_k (sel : Prog.Selector) {q₁ : ℕ} (hsel : sel.Passes q₁) :
    (selInterface sel hsel).k = kStart := rfl

/-- The graded uniform synthesis theorem through the programs of an arbitrary selector with
admissible words passing the root test (`Selector.Passes`; the same statement as `graded_uniform`,
Theorem 1.1, the premise belonging to this route only; the witness is built from the selected
programs by `graded_uniform_of_compiler`). -/
theorem graded_uniform_selector (sel : Prog.Selector) {q₁ : ℕ} (hsel : sel.Passes q₁) :
    GradedUniformStatement :=
  graded_uniform_of_compiler (selInterface sel hsel)

end Count

end Graded
