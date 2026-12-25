import GradedSynthesis.Compile.LasVegas
import GradedSynthesis.Exec.Poly

/-!
# The stage bound of a run is polynomial

**`stageB_poly`**: for every `ε₀`, the bound `stageB ε₀ N eM wM` of the expected bit cost of the
`P + 1` stages of a run (`one_run_graphs`, `las_vegas`) is at most `C_{ε₀} (1 + N + eM + wM)^k`
for constants `C_{ε₀}` and `k` (`k` does not depend on `ε₀`; only the constant does, through
`P = PofG kStart ε₀` and the input exponent `sExp ε₀`).

Every size of the cost model (`Exact/Cost.lean`, `Exact/Sched.lean`) is tracked through the
closure rules of `PolyB` (`Exec/Poly.lean`), in the input size `N + eM + wM`:

* `Z = 2^n = 2^{qRun N + 1} ≤ 4N + 2 + 2^{Qrun + 1}` (`2^{⌈log₂ N⌉} ≤ 2N + 1`), and `n ≤ Z`;
* the leaf address width `m = gexp cC ≤ 2n + 8 + M` for the fixed `M` with `2^{−M} ≤ cC`;
* `nbW n = C_w (n + 1)^{C_w}`, `V̄`, `K`, `Bnd = Z³ (m + 2 + nK)`, `ΔE`, `ΔW`;
* the root sizes `runE ≤ sExp + eM + Bnd` and `runW ≤ … + 2 (P + 1)`;
* `TB`, `WB`, `cOp`, `Ω_T`, `Ω_P`, the leaf costs (`b ≤ Z`, `leafW ≤ TB + m + 4`), `BitsMax`;
* `stageB = (P + 1) · 8n (n + 1) 4^n · BitsMax` with `4^n = Z²`.
-/

open Matrix Filter

namespace Graded

namespace Compile

open Prog Root Count Sec4 Sec4.Sched Sec5 Exact Exec

/-- The size of the declared input parameters `(N, eM, wM)`. -/
def inSz (p : ℕ × ℕ × ℕ) : ℕ := p.1 + p.2.1 + p.2.2

local notation "𝕊" N:max => Sq (Fintype.card (Fin (qRun N)))

lemma two_pow_clog_le (N : ℕ) : 2 ^ Nat.clog 2 N ≤ 2 * N + 1 := by
  rcases Nat.lt_or_ge N 2 with h | h
  · rw [Nat.clog_of_right_le_one (by omega)]; simp
  · have := (Params.clog_facts h).2.1; omega

lemma clog_le_two_mul (N : ℕ) : Nat.clog 2 N ≤ 2 * N + 1 :=
  Nat.lt_two_pow_self.le.trans (two_pow_clog_le N)

lemma n_run (N : ℕ) : (𝕊 N).n = qRun N + 1 := by
  show Fintype.card (Fin (qRun N)) + 1 = _
  rw [Fintype.card_fin]

lemma Zn_run_le (N : ℕ) : Zn (𝕊 N) ≤ 4 * N + 2 + 2 * 2 ^ Qrun := by
  unfold Zn
  rw [n_run, pow_succ]
  unfold qRun
  have h1 := two_pow_clog_le N
  have h2 : 2 ^ Max.max (Nat.clog 2 N) Qrun ≤ 2 ^ Nat.clog 2 N + 2 ^ Qrun := by
    rcases le_total (Nat.clog 2 N) Qrun with h | h
    · rw [max_eq_right h]; exact Nat.le_add_left _ _
    · rw [max_eq_left h]; exact Nat.le_add_right _ _
  omega

lemma n_le_Zn (S : Sched) : S.n ≤ Zn S := Nat.lt_two_pow_self.le

lemma b_le_Zn {S : Sched} (hS : S.OK) : S.shape.b ≤ Zn S := by
  show 2 ^ S.bexp ≤ 2 ^ S.n
  exact Nat.pow_le_pow_right (by norm_num) (by have := hS.sum_e; omega)

lemma four_pow_run (N : ℕ) : 4 ^ (Fintype.card (Fin (qRun N)) + 1) = Zn (𝕊 N) ^ 2 := by
  show 4 ^ (Fintype.card (Fin (qRun N)) + 1) = (2 ^ (Fintype.card (Fin (qRun N)) + 1)) ^ 2
  rw [← pow_mul, pow_mul']
  norm_num

/-- A fixed `M` with `2^{−M} ≤ cC`. -/
noncomputable def McC : ℕ :=
  (exists_pow_lt_of_lt_one (cAmp_pos kStart) (by norm_num : (1 / 2 : ℝ) < 1)).choose

lemma McC_spec : (1 / 2 : ℝ) ^ McC ≤ cC :=
  (exists_pow_lt_of_lt_one (cAmp_pos kStart) (by norm_num : (1 / 2 : ℝ) < 1)).choose_spec.le

/-! ### The sizes of the cost model at the schedule of a run -/

lemma pb_N : PolyB inSz fun p => p.1 := PolyB.self.mono fun p => by unfold inSz; omega
lemma pb_eM : PolyB inSz fun p => p.2.1 := PolyB.self.mono fun p => by unfold inSz; omega
lemma pb_wM : PolyB inSz fun p => p.2.2 := PolyB.self.mono fun p => by unfold inSz; omega

lemma pb_Z : PolyB inSz fun p => Zn (𝕊 p.1) := by
  refine ⟨6 + 2 * 2 ^ Qrun, 1, fun p => ?_⟩
  have h := Zn_run_le p.1
  have h1 : p.1 ≤ inSz p := by unfold inSz; omega
  have h2 : 0 ≤ 2 ^ Qrun * inSz p := Nat.zero_le _
  rw [pow_one]
  nlinarith

lemma pb_n : PolyB inSz fun p => (𝕊 p.1).n := pb_Z.mono fun _ => n_le_Zn _

lemma pb_nbW : PolyB inSz fun p => nbW (𝕊 p.1).n := by
  have := pb_n
  refine PolyB.mono (g := fun p => Cw0 * ((𝕊 p.1).n + 1) ^ Cw0) (by polyb) fun p => ?_
  unfold nbW; exact le_rfl

lemma pb_gexp : PolyB inSz fun p => (𝕊 p.1).gexp cC := by
  have := pb_n
  refine PolyB.mono (g := fun p => 2 * (𝕊 p.1).n + (8 + McC)) (by polyb) fun p => ?_
  have := Prog.gexp_le (hSrun p.1) (c := cC) (cAmp_pos kStart) McC_spec
  omega

lemma pb_Vbar : PolyB inSz fun p => Vbar (𝕊 p.1) := by
  have := pb_n; have := pb_nbW
  refine PolyB.mono (g := fun p => nbW (𝕊 p.1).n * ((𝕊 p.1).n + 5) + 1) (by polyb) fun p => ?_
  unfold Vbar; exact le_rfl

lemma pb_Kc : PolyB inSz fun p => Kc (𝕊 p.1) := by
  have := pb_n; have := pb_Vbar
  refine PolyB.mono (g := fun p => 2 * Vbar (𝕊 p.1) + 5 * (𝕊 p.1).n + 12) (by polyb) fun p => ?_
  unfold Kc; exact le_rfl

lemma pb_Bnd : PolyB inSz fun p => Bnd (𝕊 p.1) cC := by
  have := pb_n; have := pb_Z; have := pb_Kc; have := pb_gexp
  refine PolyB.mono (g := fun p => Zn (𝕊 p.1) ^ 3 *
    ((𝕊 p.1).gexp cC + 2 + (𝕊 p.1).n * Kc (𝕊 p.1))) (by polyb) fun p => ?_
  unfold Bnd Zn
  have e : (2 : ℕ) ^ (3 * (𝕊 p.1).n) = (2 ^ (𝕊 p.1).n) ^ 3 := by rw [← pow_mul, mul_comm]
  rw [e]

lemma pb_dE : PolyB inSz fun p => dE (𝕊 p.1) cC := by
  have := pb_n; have := pb_nbW; have := pb_Bnd
  refine PolyB.mono (g := fun p => Bnd (𝕊 p.1) cC + 2 * nbW (𝕊 p.1).n + (𝕊 p.1).n) (by polyb)
    fun p => ?_
  unfold dE; exact le_rfl

section RootSizes

variable (ε₀ : ℝ)

lemma runE_le (N eM : ℕ) : runE ε₀ (N := N) eM ≤ sExp ε₀ + eM + Bnd (𝕊 N) cC := by
  unfold runE
  have h1 := Eb_le_Wb (S := 𝕊 N) cC (𝕊 N).L
  have h2 := Wb_le_Bnd (hSrun N) cC (le_refl (𝕊 N).L)
  omega

lemma runW_le (N eM wM : ℕ) : runW ε₀ (N := N) eM wM ≤
    (sExp ε₀ + wM + eM + 2 * (2 * N + 1) + 9 + runE ε₀ (N := N) eM) +
      (Bnd (𝕊 N) cC + runE ε₀ (N := N) eM) + 2 * (PofG kStart ε₀ + 1) := by
  unfold runW runW0
  have h1 := Wb_le_Bnd (hSrun N) cC (le_refl (𝕊 N).L)
  have h2 := clog_le_two_mul N
  omega

lemma pb_runE : PolyB inSz fun p => runE ε₀ (N := p.1) p.2.1 := by
  have := pb_eM; have := pb_Bnd
  exact PolyB.mono (g := fun p => sExp ε₀ + p.2.1 + Bnd (𝕊 p.1) cC) (by polyb)
    fun p => runE_le ε₀ p.1 p.2.1

lemma pb_runW : PolyB inSz fun p => runW ε₀ (N := p.1) p.2.1 p.2.2 := by
  have := pb_N; have := pb_eM; have := pb_wM; have := pb_Bnd; have := pb_runE ε₀
  exact PolyB.mono (g := fun p => (sExp ε₀ + p.2.2 + p.2.1 + 2 * (2 * p.1 + 1) + 9 +
      runE ε₀ (N := p.1) p.2.1) + (Bnd (𝕊 p.1) cC + runE ε₀ (N := p.1) p.2.1) +
      2 * (PofG kStart ε₀ + 1)) (by polyb) fun p => runW_le ε₀ p.1 p.2.1 p.2.2

lemma pb_dW : PolyB inSz fun p => dW (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1) := by
  have := pb_n; have := pb_dE; have := pb_Bnd; have := pb_Vbar; have := pb_runE ε₀
  refine PolyB.mono (g := fun p => runE ε₀ (N := p.1) p.2.1 + (𝕊 p.1).n * dE (𝕊 p.1) cC +
    4 * Bnd (𝕊 p.1) cC + 2 * Vbar (𝕊 p.1) + 3 * (𝕊 p.1).n + 7) (by polyb) fun p => ?_
  unfold dW; exact le_rfl

lemma pb_TB : PolyB inSz fun p => TB (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1)
    (runW ε₀ (N := p.1) p.2.1 p.2.2) := by
  have := pb_n; have := pb_dE; have := pb_dW ε₀; have := pb_runE ε₀; have := pb_runW ε₀
  refine PolyB.mono (g := fun p => runE ε₀ (N := p.1) p.2.1 + (𝕊 p.1).n * dE (𝕊 p.1) cC +
    (runW ε₀ (N := p.1) p.2.1 p.2.2 + (𝕊 p.1).n * dW (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1)))
    (by polyb) fun p => ?_
  unfold TB; exact le_rfl

lemma pb_WB : PolyB inSz fun p => WB (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1)
    (runW ε₀ (N := p.1) p.2.1 p.2.2) := by
  have := pb_n; have := pb_Z; have := pb_nbW; have := pb_Bnd; have := pb_Vbar
  have := pb_TB ε₀
  refine PolyB.mono (g := fun p =>
    2 * TB (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1) (runW ε₀ (N := p.1) p.2.1 p.2.2) +
      6 * Bnd (𝕊 p.1) cC + 2 + Vbar (𝕊 p.1) + nbW (𝕊 p.1).n +
      2 * Zn (𝕊 p.1) * (TB (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1)
        (runW ε₀ (N := p.1) p.2.1 p.2.2) + 4 * Bnd (𝕊 p.1) cC + (𝕊 p.1).n + 5))
    (by polyb) fun p => ?_
  unfold WB; exact le_rfl

lemma PolyB.cOp' {f : ℕ × ℕ × ℕ → ℕ} (hf : PolyB inSz f) : PolyB inSz fun p => cOp (f p) := by
  refine PolyB.mono (g := fun p => 16 * (2 * f p + 1) ^ 2 + 64 * (f p + 1)) (by polyb)
    fun p => ?_
  unfold cOp; exact le_rfl

/-- The bound of `leafW` at the root sizes of a run. -/
noncomputable def leafWB (S : Sched) (c : ℝ) (eR wR : ℕ) : ℕ :=
  (eR + S.n * dE S c) + (wR + S.n * dW S c eR) + S.gexp c + 4

lemma leafW_le {S : Sched} (hS : S.OK) (c : ℝ) (eR wR : ℕ) :
    leafW S c eR wR ≤ leafWB S c eR wR := by
  unfold leafW leafWB TE TW
  have hL : S.L - 0 ≤ S.n := by have := S.L_le_n hS; omega
  have h1 := TEd_le hS c eR (S.L - 0) (by omega)
  have h2 := TWd_le hS c eR wR (S.L - 0) (by omega)
  have h3 : (S.L - 0) * dE S c ≤ S.n * dE S c := Nat.mul_le_mul_right _ hL
  have h4 : (S.L - 0) * dW S c eR ≤ S.n * dW S c eR := Nat.mul_le_mul_right _ hL
  omega

lemma pb_leafWB : PolyB inSz fun p => leafWB (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1)
    (runW ε₀ (N := p.1) p.2.1 p.2.2) := by
  have := pb_n; have := pb_dE; have := pb_dW ε₀; have := pb_runE ε₀; have := pb_runW ε₀
  have := pb_gexp
  refine PolyB.mono (g := fun p => (runE ε₀ (N := p.1) p.2.1 + (𝕊 p.1).n * dE (𝕊 p.1) cC) +
    (runW ε₀ (N := p.1) p.2.1 p.2.2 + (𝕊 p.1).n * dW (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1)) +
    (𝕊 p.1).gexp cC + 4) (by polyb) fun p => ?_
  unfold leafWB; exact le_rfl

lemma pb_leafDet : PolyB inSz fun p => leafDetBits (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1)
    (runW ε₀ (N := p.1) p.2.1 p.2.2) := by
  have := pb_Z; have := pb_gexp
  have := PolyB.cOp' (pb_leafWB ε₀)
  refine PolyB.mono (g := fun p => 2 * Zn (𝕊 p.1) ^ 2 * ((𝕊 p.1).gexp cC + 4) *
    cOp (leafWB (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1) (runW ε₀ (N := p.1) p.2.1 p.2.2)))
    (by polyb) fun p => ?_
  unfold leafDetBits
  have hb := b_le_Zn (hSrun p.1)
  have hW := cOp_mono (leafW_le (hSrun p.1) cC (runE ε₀ (N := p.1) p.2.1)
    (runW ε₀ (N := p.1) p.2.1 p.2.2))
  gcongr

lemma pb_leafDigit : PolyB inSz fun p => leafDigitBits (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1)
    (runW ε₀ (N := p.1) p.2.1 p.2.2) := by
  have := pb_Z; have := pb_leafWB ε₀
  refine PolyB.mono (g := fun p => 2 * Zn (𝕊 p.1) ^ 2 *
    (256 * (2 * (leafWB (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1)
      (runW ε₀ (N := p.1) p.2.1 p.2.2) + 1) ^ 2 +
      4 * (leafWB (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1) (runW ε₀ (N := p.1) p.2.1 p.2.2) + 1) +
        6))) (by polyb) fun p => ?_
  unfold leafDigitBits
  have hb := b_le_Zn (hSrun p.1)
  have hW := leafW_le (hSrun p.1) cC (runE ε₀ (N := p.1) p.2.1) (runW ε₀ (N := p.1) p.2.1 p.2.2)
  gcongr

lemma pb_BitsMax : PolyB inSz fun p => BitsMax (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1)
    (runW ε₀ (N := p.1) p.2.1 p.2.2) := by
  have := pb_n; have := pb_Z; have := pb_nbW
  have := PolyB.cOp' (pb_WB ε₀)
  have := pb_leafDet ε₀; have := pb_leafDigit ε₀
  refine PolyB.mono (g := fun p =>
    ((2 * nbW (𝕊 p.1).n + (𝕊 p.1).n + 5 * Zn (𝕊 p.1) + 12) * (2 * Zn (𝕊 p.1) ^ 3)) *
        cOp (WB (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1) (runW ε₀ (N := p.1) p.2.1 p.2.2)) +
      2 * (((2 * nbW (𝕊 p.1).n + 2 * (𝕊 p.1).n + 13) * (2 * Zn (𝕊 p.1) ^ 3)) *
        cOp (WB (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1) (runW ε₀ (N := p.1) p.2.1 p.2.2))) +
      (leafDetBits (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1) (runW ε₀ (N := p.1) p.2.1 p.2.2) +
        leafDigitBits (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1) (runW ε₀ (N := p.1) p.2.1 p.2.2)))
    (by polyb) fun p => ?_
  unfold BitsMax OmegaT OmegaP; exact le_rfl

end RootSizes

/-! ### The stage bound -/

/-- `stageB` as a natural number. -/
noncomputable def stageBN (ε₀ : ℝ) (N eM wM : ℕ) : ℕ :=
  (PofG kStart ε₀ + 1) * (8 * (Fintype.card (Fin (qRun N)) + 1) *
    ((Fintype.card (Fin (qRun N)) + 1) + 1) * 4 ^ (Fintype.card (Fin (qRun N)) + 1) *
    BitsMax (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM))

lemma stageB_eq (ε₀ : ℝ) (N eM wM : ℕ) : stageB ε₀ N eM wM = (stageBN ε₀ N eM wM : ℝ) := by
  unfold stageB stageBN
  push_cast
  ring

lemma pb_stageBN (ε₀ : ℝ) : PolyB inSz fun p => stageBN ε₀ p.1 p.2.1 p.2.2 := by
  have := pb_Z; have := pb_BitsMax ε₀
  refine PolyB.mono (g := fun p => (PofG kStart ε₀ + 1) * (8 * Zn (𝕊 p.1) *
    (Zn (𝕊 p.1) + 1) * Zn (𝕊 p.1) ^ 2 *
    BitsMax (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1) (runW ε₀ (N := p.1) p.2.1 p.2.2)))
    (by polyb) fun p => ?_
  unfold stageBN
  rw [four_pow_run]
  have hn : Fintype.card (Fin (qRun p.1)) + 1 ≤ Zn (𝕊 p.1) := n_le_Zn (𝕊 p.1)
  gcongr

/-- **The stage bound of a run is polynomial in the declared input parameters**: for every
`ε₀` there are constants `C` and `k` with `stageB ε₀ N eM wM ≤ C (1 + N + eM + wM)^k` for all
`N, eM, wM`. -/
theorem stageB_poly (ε₀ : ℝ) : ∃ C k : ℕ, ∀ N eM wM : ℕ,
    stageB ε₀ N eM wM ≤ C * (1 + (N : ℝ) + eM + wM) ^ k := by
  obtain ⟨C, k, h⟩ := (pb_stageBN ε₀).real
  refine ⟨C, k, fun N eM wM => ?_⟩
  have := h (N, eM, wM)
  rw [stageB_eq]
  refine this.trans (le_of_eq ?_)
  unfold inSz
  push_cast
  ring

end Compile

end Graded
