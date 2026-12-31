import GradedSynthesis.Sec5.Transport

/-!
# The inputs of the fixed-error analysis

The fixed-error proposition of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md) is proved for any node data `D` and public parameters `P` satisfying
the hypotheses collected in `Hyp D P`. Each field is a statement proved elsewhere for the actual
construction, and those proofs discharge them.
None of them is an axiom. Heights count from the leaves (`H = L - j` for depth `j`).

Node maps (the graded map and the choice of `K₁`):
* `F_contr`: the actual block `F(B̂)` of a node is a contraction whenever all children blocks are
  (the clean block of a unitary);
* `F_rem`: on `‖B̂‖ ≤ 3a`, the odd remainder `‖F(B̂) - B̂‖` is at most `δ/2`
  (the cubic remainder bound of `Sec2/Graded.lean` with `δ = K₁ r² a³`, `3ra ≤ 1/2`).

Basis words (the balancing lemma) and admissibility: `unit` (the basis words are unitary), and the
admissibility envelope `adm_norm`, `adm_child` (every child target of an admissible target and of
any candidate of the sampler is admissible). Leaves (Section 5.4): `leaf_contr`, every rounded
admissible leaf target is a contraction (it is the exact block of the leaf circuit).

Schedule (the scales, the grid `g`, `min λ ≥ n^{-C₃}` and a sufficiently large `d`): `g_le`
(`g p_{wL} ≤ βλ_w/√z_w`, as in Eq. (144)), `early_sum` and `late_sum` (the two sums of the error
budget of that construction's schedule, in units of `βλ_w`), `pil_small` (at a late height the pilot
allowance `H` satisfies `2^{-H} ≤ e^{-2n²}`: the last allowed trial is kept with negligible
probability), `pf_small` (`p_h ≤ e^{-n²}`), and the root budget `root_budget` (`5δ₀ + C₇βλ₀ ≤ 7c/40`
at the root, Lean height `L`; the margin below `c/4` is what a computable root test needs).
The absolute constants of the proof are fixed here: `C₅ = 40` (leaf tail), `C₆ = 6` (late tail),
`K = 5` (early bound), `C₇ = 41` (`C₅` plus `1` for the early and late sums, `sum_gapB_le`).
These differ from the proof in that construction's description, which takes `C₇ > C₅ + 2` and
`C₇β ≤ 1/8` and splits the root budget as `c/8 + c/20`. For the schedule, `β = 1/256` gives
`C₇β = 41/256 > 1/8`, while `λ₀ = c` and `t₀ ≤ β/10` give `5δ₀ = 5t₀c ≤ c/512`, so
`5δ₀ + 41βc ≤ 83c/512 ≤ 7c/40` (`Sec4.Sched.hyp_root_budget`).

Clipping (the clipping rule of that construction): `clip_le`, `clip_eq` — the clipping rule of the
data returns matrices of norm at most `δ` and is the identity on remainders of norm at most `δ/2`.
Nothing else about the rule is used, so that it may be decided by an exactly computable test.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec5

variable (sh : Shape)

/-- Public parameters of the fixed-error analysis: root height `L`, `n = 1 + log₂ d`, the operator
and Frobenius scales `a`, `λ` (indexed by height), the rounding constant `β`, the height `hE` from
which on the levels belong to the prefix (depths `j ≤ J`), the root amplitude `c`, and the
admissibility predicate (`‖A‖ ≤ a` and `τ(A) ≤ μλ`, as in Eqs. (100) and (101)). -/
structure Par where
  L : ℕ
  n : ℕ
  a : ℕ → ℝ
  lam : ℕ → ℝ
  β : ℝ
  hE : ℕ
  c : ℝ
  Adm : (k : ℕ) → Mat sh k → Prop

variable {sh}

/-- The path scalar from height `H` down to height `h`: `∏_{h < i ≤ H} ς_i` (Eq. (143)). -/
noncomputable def scal (D : Data sh) (H h : ℕ) : ℝ := ∏ i ∈ Finset.Ioc h H, D.ς i

variable (sh) in
/-- The multiplicity from height `H` down to height `h`: `∏_{h ≤ i < H} R_i = z_H / z_h`. -/
def mult (H h : ℕ) : ℕ := ∏ i ∈ Finset.Ico h H, sh.R i

/-- **The hypotheses of the fixed-error proposition** (statements proved for the construction). -/
structure Hyp (D : Data sh) (P : Par sh) : Prop where
  L_pos : 1 ≤ P.L
  unit : Unitaries D
  ς_pos : ∀ k, 0 < D.ς (k + 1)
  ς_le_one : ∀ k < P.L, D.ς (k + 1) ≤ 1
  ςR_le : ∀ k < P.L, D.ς (k + 1) * sh.R k ≤ sh.dim P.L
  F_contr : ∀ k < P.L, ∀ C : Cell sh k → Mat sh k, (∀ c, ‖C c‖ ≤ 1) → ‖D.F k (bhat D k C)‖ ≤ 1
  F_rem : ∀ k < P.L, ∀ B : Mat sh (k + 1), ‖B‖ ≤ 3 * P.a (k + 1) →
    ‖D.F k B - B‖ ≤ D.δ (k + 1) / 2
  δ_pos : ∀ k < P.L, 0 < D.δ (k + 1)
  clip_le : ∀ k < P.L, ∀ R : Mat sh (k + 1), ‖D.clp k R‖ ≤ D.δ (k + 1)
  clip_eq : ∀ k < P.L, ∀ R : Mat sh (k + 1), ‖R‖ ≤ D.δ (k + 1) / 2 → D.clp k R = R
  δ_le : ∀ k < P.L, 4 * D.δ (k + 1) ≤ P.a (k + 1)
  a_le_one : ∀ k < P.L, P.a (k + 1) ≤ 1
  lam_le : ∀ k < P.L, 41 * P.β * P.lam (k + 1) ≤ P.a (k + 1)
  β_pos : 0 < P.β
  lam_pos : ∀ k ≤ P.L, 0 < P.lam k
  adm_norm : ∀ k < P.L, ∀ A, P.Adm (k + 1) A → ‖A‖ ≤ P.a (k + 1)
  adm_child : ∀ k < P.L, ∀ A, P.Adm (k + 1) A → ∀ κ c, P.Adm k (tgt D k A κ c)
  leaf_contr : ∀ A, P.Adm 0 A → ∀ ω, ‖rnd D.g A ω‖ ≤ 1
  g_pos : 0 < D.g
  g_le : ∀ H, 1 ≤ H → H ≤ P.L → D.g * scal D H 0 ≤ P.β * P.lam H / Real.sqrt (sh.dim H)
  n_ge : 2 ≤ P.n
  dim_le : sh.dim P.L ≤ 2 ^ P.n
  dim_ge : ∀ H, 1 ≤ H → H ≤ P.L → P.n ^ 2 ≤ sh.dim H
  L_le : P.L ≤ sh.dim P.L
  early_sum : ∀ H, 1 ≤ H → H ≤ P.L →
    ∑ h ∈ Finset.Ico (max P.hE 1) H, scal D H h * mult sh H h * (5 * D.δ h) ≤
      P.β * P.lam H / 2
  late_sum : ∀ H, 1 ≤ H → H ≤ P.L →
    ∑ h ∈ Finset.Ico 1 (min P.hE H), 60 * P.n * (scal D H h * Real.sqrt (mult sh H h) * D.δ h) ≤
      P.β * P.lam H / 4
  pil_small : ∀ k, k + 1 < P.hE → (1 / 2 : ℝ) ^ sh.H k ≤ Real.exp (-2 * (P.n : ℝ) ^ 2)
  pf_small : (2 * P.L * (sh.dim P.L : ℝ) ^ 2 + 2) ^ P.L * Real.exp (-2 * (P.n : ℝ) ^ 2) ≤
    Real.exp (-(P.n : ℝ) ^ 2)
  root_adm : ∀ X : Mat sh P.L, ‖X‖ ≤ 1 → P.Adm P.L (((P.c : ℝ) : ℂ) • X)
  root_budget : 5 * D.δ P.L + 41 * P.β * P.lam P.L ≤ 7 * P.c / 40

/-! ### Closed forms of the path scalars and multiplicities -/

variable {D : Data sh}

lemma sc_eq_scal : ∀ (g k : ℕ), g ≤ k → sc D g k = scal D (k + 1) (bh g k)
  | 0, k, _ => by
    simp only [sc, scal, bh]
    rw [Nat.Ioc_succ_singleton, Finset.prod_singleton]
  | _ + 1, 0, h => absurd h (by omega)
  | g + 1, k + 1, h => by
    rw [sc, sc_eq_scal g k (by omega)]
    simp only [scal, bh]
    have hb : bh g k ≤ k + 1 := by rw [bh_eq]; omega
    rw [Finset.prod_Ioc_succ_top hb]
    ring

lemma m0_eq_mult : ∀ (g k : ℕ), g ≤ k → m0 sh g k = mult sh (k + 1) (bh g k)
  | 0, k, _ => by
    simp only [m0, mult, bh]
    rw [Nat.Ico_succ_singleton, Finset.prod_singleton]
  | _ + 1, 0, h => absurd h (by omega)
  | g + 1, k + 1, h => by
    rw [m0, m0_eq_mult g k (by omega)]
    simp only [mult, bh]
    have hb : bh g k ≤ k + 1 := by rw [bh_eq]; omega
    rw [Finset.prod_Ico_succ_top hb]
    ring

lemma dim_eq_m0_mul : ∀ (g k : ℕ), g ≤ k → sh.dim (k + 1) = m0 sh g k * sh.dim (bh g k)
  | 0, k, _ => rfl
  | _ + 1, 0, h => absurd h (by omega)
  | g + 1, k + 1, h => by
    rw [m0]
    change sh.R (k + 1) * sh.dim (k + 1) = _
    rw [dim_eq_m0_mul g k (by omega)]
    simp only [bh]
    ring

lemma m0_le_dim (g k : ℕ) (h : g ≤ k) : m0 sh g k ≤ sh.dim (k + 1) := by
  rw [dim_eq_m0_mul g k h]
  exact Nat.le_mul_of_pos_right _ (dim_pos sh _)

lemma card_Pos : ∀ (g k : ℕ), g ≤ k → Fintype.card (Pos sh g k) = m0 sh g k ^ 2
  | 0, k, _ => by
    change Fintype.card (Fin (sh.R k) × Fin (sh.R k)) = _
    rw [Fintype.card_prod, Fintype.card_fin, m0, sq]
  | _ + 1, 0, h => absurd h (by omega)
  | g + 1, k + 1, h => by
    change Fintype.card ((Fin (sh.R (k + 1)) × Fin (sh.R (k + 1))) × Pos sh g k) = _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, card_Pos g k (by omega), m0]
    ring

lemma card_Pos_le (g k : ℕ) (h : g ≤ k) : (Fintype.card (Pos sh g k) : ℝ) ≤ (sh.dim (k + 1)) ^ 2 := by
  rw [card_Pos g k h]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast m0_le_dim g k h) 2

lemma sc_pos (hς : ∀ k, 0 < D.ς (k + 1)) : ∀ g k, 0 < sc D g k
  | 0, k => hς k
  | _ + 1, 0 => one_pos
  | g + 1, k + 1 => mul_pos (hς (k + 1)) (sc_pos hς g k)

lemma sc_le_one (hς : ∀ k, 0 < D.ς (k + 1)) {L : ℕ} (h1 : ∀ k < L, D.ς (k + 1) ≤ 1) :
    ∀ g k, k < L → sc D g k ≤ 1
  | 0, k, hk => h1 k hk
  | _ + 1, 0, _ => le_rfl
  | g + 1, k + 1, hk => by
    rw [sc]
    have := sc_le_one hς h1 g k (by omega)
    have h2 := h1 (k + 1) hk
    have h3 := (sc_pos hς g k).le
    nlinarith

/-! ### The failure bounds `p_h` -/

/-- The failure bound for a node of height `H` (that construction's `p_{H-1}`, here with base
`2Ld² + 2` in place of `3d⁴`): `p(H) = (2Ld² + 2)^H e^{-2n²}`. -/
noncomputable def pf (P : Par sh) (H : ℕ) : ℝ :=
  (2 * P.L * (sh.dim P.L : ℝ) ^ 2 + 2) ^ H * Real.exp (-2 * (P.n : ℝ) ^ 2)

lemma pf_nonneg (P : Par sh) (H : ℕ) : 0 ≤ pf P H := by
  unfold pf; positivity

lemma pf_mono (P : Par sh) {H H' : ℕ} (h : H ≤ H') : pf P H ≤ pf P H' := by
  unfold pf
  gcongr
  · nlinarith [sq_nonneg (sh.dim P.L : ℝ), (Nat.cast_nonneg P.L : (0 : ℝ) ≤ P.L)]

lemma pf_le_exp {P : Par sh} (hP : Hyp D P) {H : ℕ} (h : H ≤ P.L) :
    pf P H ≤ Real.exp (-(P.n : ℝ) ^ 2) :=
  (pf_mono P h).trans hP.pf_small

end Graded.Sec5
