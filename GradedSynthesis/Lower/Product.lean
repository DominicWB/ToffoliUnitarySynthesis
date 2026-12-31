import GradedSynthesis.Lower.Statement
import GradedSynthesis.Lower.CliffordT
import GradedSynthesis.Lower.Model

/-!
# The product of the width and the non-Clifford count (Proposition 10.4)

The width bound of Section 10, `W² + W T ≥ c N² ℓ` (Eq. (320)), together with the Toffoli-count
bound `T ≥ c (N √ℓ + ℓ)` (Eq. (316)) gives the product bound `W T ≥ c' N² ℓ` (Eq. (318)): if
`W ≤ T`, then `W² ≤ W T`, so `2 W T ≥ c N² ℓ`; if `W > T`, then `W T ≥ T² ≥ c² N² ℓ`. Hence
`c' = min (c/2) c²` (`product_of_sum`, a statement about real numbers).

* `LowerProductStatement`, **`lowerProductStatement`** (Eq. (318) for the Toffoli count): for `N ≥ 2` and `0 < ε ≤ 1/2`, static five-generator elementary
  circuits approximating every unitary of dimension `N` to diamond error `ε ≤ 1/2`, with common
  bounds `T` on the Toffoli count and `W` on the width, `W T ≥ c N² ℓ` for `N² ℓ ≥ L₀`, with
  `c = 2^{−56}` and `L₀ = 2^{100}`. No bound on the number of operations is needed: the proof
  uses `tofLower` and `width_main` only.
* `LowerProductStatementCliffordT`, **`lowerProductStatementCliffordT`** (Eq. (318) of the paper, for the `T` count): the same
  for adaptive circuits without Toffoli gates, with the worst-record number of `T` and `T†` gates
  in place of the Toffoli count (`tLower_cliffordT`, `width_main_cliffordT`).
* **The fixed-output dynamic model with five one-qubit Cliffords** (preparation, discard, reset and reuse of work qubits,
  peak width). `DynCirc.NoToffoli` excludes Toffoli gates. `DynCirc.tcount` counts `T`, `T†`
  and Toffoli gates together on the worst record. Compilation onto reused temporaries
  keeps both (`noToffoli_alloc`, `tcount_alloc`, the counterparts of `elem_alloc` and
  `tofCount_alloc`; `compile_noToffoli`, `compile_tcount`). Hence
  `lowerStatementCliffordTPaperModel` (the joint bounds with all three uniform caps for Clifford+`T`
  programs with the peak width), `lowerProductStatementPaperModel` (Eq. (318) for the Toffoli count with the
  peak width) and `lowerProductStatementCliffordTPaperModel` (Eq. (318) for the `T` count with the peak width).
-/

open Matrix

namespace Graded

/-! ### Clifford+`T` programs in the fixed-output dynamic model with five one-qubit Cliffords -/

namespace DynCirc

variable {n : ℕ}

/-- **No gate of the program is a Toffoli gate**, on any branch: a program over the Clifford+`T`
library `{H, X, Z, S, S†, CNOT, CZ, T, T†}` with preparations, measurements, resets and
discards. -/
def NoToffoli : DynCirc n → Prop
  | stop => True
  | prep _ c => NoToffoli c
  | gate g c => g.isToffoli = false ∧ NoToffoli c
  | meas _ c₀ c₁ => NoToffoli c₀ ∧ NoToffoli c₁
  | reset _ c => NoToffoli c
  | discard _ c => NoToffoli c

/-- **The worst-record non-Clifford count** of a program: the largest number of gates `T`, `T†`
(and Toffoli) on a record (`Gate.cost`). -/
def tcount : DynCirc n → ℕ
  | stop => 0
  | prep _ c => tcount c
  | gate g c => g.cost + tcount c
  | meas _ c₀ c₁ => max (tcount c₀) (tcount c₁)
  | reset _ c => tcount c
  | discard _ c => tcount c

end DynCirc

namespace PaperCircuit

variable {N : ℕ} (p : PaperCircuit N)

/-- The program uses no Toffoli gate. -/
def NoToffoli : Prop := p.prog.NoToffoli

/-- The maximum over records of the combined count of `T`, `T†` and Toffoli gates.
A single Toffoli followed by stop has count one. Under `NoToffoli` only `T` and `T†` contribute. -/
def tcount : ℕ := p.prog.tcount

end PaperCircuit

namespace Lower

open DynCirc

/-! ### The product from the sum -/

/-- **The product bound from the sum bound** (the case distinction in the proof of
Proposition 10.4). If `c (N √ℓ + ℓ) ≤ T` and `c N² ℓ ≤ W² + W T` with `c > 0`, `N, ℓ, W ≥ 0`,
then `min (c/2) c² · N² ℓ ≤ W T`: for `W ≤ T`, `W² ≤ W T`; for `W > T`,
`W T ≥ T² ≥ c² N² ℓ`. -/
theorem product_of_sum {c N ℓ W T : ℝ} (hc : 0 < c) (hN : 0 ≤ N) (hℓ : 0 ≤ ℓ) (hW : 0 ≤ W)
    (hT : c * (N * Real.sqrt ℓ + ℓ) ≤ T) (hWT : c * (N ^ 2 * ℓ) ≤ W ^ 2 + W * T) :
    min (c / 2) (c ^ 2) * (N ^ 2 * ℓ) ≤ W * T := by
  have hs : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt hℓ
  have hx0 : 0 ≤ N * Real.sqrt ℓ := mul_nonneg hN (Real.sqrt_nonneg _)
  have hT1 : c * (N * Real.sqrt ℓ) ≤ T := by nlinarith [mul_nonneg hc.le hℓ]
  have hT0 : 0 ≤ T := le_trans (mul_nonneg hc.le hx0) hT1
  have hX0 : 0 ≤ N ^ 2 * ℓ := by positivity
  rcases le_or_gt W T with h | h
  · have h1 : W ^ 2 ≤ W * T := by nlinarith
    have h2 : c / 2 * (N ^ 2 * ℓ) ≤ W * T := by nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hX0) h2
  · have h1 : T * T ≤ W * T := mul_le_mul_of_nonneg_right h.le hT0
    have h2 : (c * (N * Real.sqrt ℓ)) ^ 2 ≤ T ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc.le hx0) hT1 2
    have h3 : (c * (N * Real.sqrt ℓ)) ^ 2 = c ^ 2 * (N ^ 2 * ℓ) := by
      rw [mul_pow, mul_pow, hs]
    have h4 : c ^ 2 * (N ^ 2 * ℓ) ≤ W * T := by nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hX0) h4

/-- The constant of the product bounds: `2^{−56} ≤ min (2^{−28}/2) (2^{−28})²`. -/
lemma productConst_le : (1 : ℝ) / 2 ^ 56 ≤ min (1 / 2 ^ 28 / 2) ((1 / 2 ^ 28) ^ 2) :=
  le_min (by norm_num) (by norm_num)

/-- The width bound for natural bounds `W ≥ ⌊Wb⌋`-style: from `N² ℓ / 2^{27} ≤ W² + W T` with
`W ≤ Wb` and `T ≤ Tb`, `2^{−28} N² ℓ ≤ Wb² + Wb Tb`. -/
lemma sum_of_floor {X Tb Wb : ℝ} {T W : ℕ} (hX : 0 ≤ X) (hTT : (T : ℝ) ≤ Tb)
    (hWW : (W : ℝ) ≤ Wb) (h : X / 2 ^ 27 ≤ (W : ℝ) ^ 2 + W * T) :
    1 / 2 ^ 28 * X ≤ Wb ^ 2 + Wb * Tb := by
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hWb0 : 0 ≤ Wb := hW0.trans hWW
  have h1 : 1 / 2 ^ 28 * X ≤ X / 2 ^ 27 := by
    rw [show 1 / (2 : ℝ) ^ 28 * X = X / 2 ^ 28 by ring]
    exact div_le_div_of_nonneg_left hX (by norm_num) (by norm_num)
  have e1 : (W : ℝ) ^ 2 ≤ Wb ^ 2 := pow_le_pow_left₀ hW0 hWW 2
  have e2 : (W : ℝ) * T ≤ Wb * Tb := mul_le_mul hWW hTT hT0 hWb0
  linarith

end Lower

/-! ### Elementary adaptive circuits (Eq. (318)) -/

/-- **The product of the width and the Toffoli count (Eq. (318) for circuits of Clifford and Toffoli gates).** Under the hypotheses of `Graded.LowerProductStatement`, if static elementary
circuits approximate every unitary of dimension `N` to diamond error `ε ≤ 1/2`, with common bounds
`T` on the Toffoli count and `W` on the width, then `W T ≥ c N² ℓ` for `N² ℓ ≥ L₀`. -/
def LowerProductStatement : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).width : ℝ) ≤ Wb) →
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb

/-- **The product of the width and the `T` count for Clifford+`T` circuits (Eq. (318)).** Under the hypotheses of `Graded.LowerProductStatementCliffordT`, if
static circuits without Toffoli gates approximate every unitary of dimension `N` to diamond
error `ε ≤ 1/2`, with common bounds `t` on the worst-record number of `T` and `T†` gates and `W`
on the width, then `W t ≥ c N² ℓ` for `N² ℓ ≥ L₀`. -/
def LowerProductStatementCliffordT : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).circ.tcount : ℝ) ≤ Tb ∧ ((F U).width : ℝ) ≤ Wb) →
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb

/-! ### The fixed-output dynamic model with five one-qubit Cliffords -/

/-- **The lower bounds of Proposition 10.4 for Clifford+`T` programs in the fixed-output dynamic model with five one-qubit Cliffords**:
well-formed `NoToffoli` families approximating every unitary for `N ≥ 2`, `0 < ε ≤ 1/2`, respecting the live discipline, with common bounds `t` on the
worst-record number of `T` and `T†` gates, `G` on the number of operations and `W` on the
**peak** width: `t ≥ c (N √ℓ + ℓ)`, `G ≥ c (N² ℓ / log₂ (2 + N ℓ) + ℓ)` and `W² + W t ≥ c N² ℓ`,
for `N² ℓ ≥ L₀`. -/
def LowerStatementCliffordTPaperModel : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).gateCount : ℝ) ≤ Gb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb ∧
      c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb ∧
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb

/-- **Eq. (318) for the Toffoli count in the fixed-output dynamic model with five one-qubit Cliffords**: elementary families under the hypotheses of `Graded.LowerProductStatementPaperModel` respecting the live discipline,
with common bounds `T` on the Toffoli count and `W` on the peak width: `W T ≥ c N² ℓ` for
`N² ℓ ≥ L₀`. -/
def LowerProductStatementPaperModel : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb

/-- **Eq. (318) for the `T` count in the fixed-output dynamic model with five one-qubit Cliffords**: `NoToffoli` families under the hypotheses of `Graded.LowerProductStatementCliffordTPaperModel` respecting the live
discipline, with common bounds `t` on the worst-record number of `T` and `T†` gates and `W` on
the peak width: `W t ≥ c N² ℓ` for `N² ℓ ≥ L₀`. -/
def LowerProductStatementCliffordTPaperModel : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb

namespace Lower

open DynCirc

/-! ### Proofs for adaptive circuits -/

/-- **Eq. (318) for the Toffoli count** (`LowerProductStatement`), with `c = 2^{−56}` and `L₀ = 2^{100}`: the
Toffoli-count bound `tofLower` and the width bound `width_main`, combined by `product_of_sum`. -/
theorem lowerProductStatement : LowerProductStatement := by
  refine ⟨1 / 2 ^ 56, 2 ^ 100, by positivity, ?_⟩
  intro N hN ε hε0 hε1 hL F hF Tb Wb hB
  have hU1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := one_mem _
  have hℓ1 : 1 ≤ ell ε := one_le_ell hε0 hε1
  have hTof := tofLower hN hε0 hε1 hL F hF (fun U hU => (hB U hU).1)
  have hTb0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 hU1).1
  have hWb0 : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 hU1).2
  have hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tofCount ≤ ⌊Tb⌋₊ :=
    fun U hU => Nat.le_floor (hB U hU).1
  have hW : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, Circuit.nW (F U) ≤ ⌊Wb⌋₊ := by
    intro U hU
    rw [← width_eq_nW]
    exact Nat.le_floor (hB U hU).2
  have hW1 : 1 ≤ ⌊Wb⌋₊ := (one_le_n hN (F 1)).trans
    ((by unfold Circuit.nW; omega : (F 1).n ≤ Circuit.nW (F 1)).trans (hW 1 hU1))
  have hWidth := width_main hN hε0 hε1 (le_trans (by norm_num) hL) F hF _ _ hW1 hW hT
  have hX0 : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ell ε := by positivity
  have hsum := sum_of_floor hX0 (Nat.floor_le hTb0) (Nat.floor_le hWb0) hWidth
  have htof : 1 / 2 ^ 28 * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb := by
    have hY : (0 : ℝ) ≤ N * Real.sqrt (ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 28 ≤ 1 / 2 ^ 19) hY).trans
      hTof
  exact (mul_le_mul_of_nonneg_right productConst_le hX0).trans
    (product_of_sum (by positivity) (Nat.cast_nonneg N) (by linarith) hWb0 htof hsum)

/-- **Eq. (318) for the `T` count** (`LowerProductStatementCliffordT`), with `c = 2^{−56}` and `L₀ = 2^{100}`:
`tLower_cliffordT` and `width_main_cliffordT`, combined by `product_of_sum`. -/
theorem lowerProductStatementCliffordT : LowerProductStatementCliffordT := by
  refine ⟨1 / 2 ^ 56, 2 ^ 100, by positivity, ?_⟩
  intro N hN ε hε0 hε1 hL F hF Tb Wb hB
  have hU1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := one_mem _
  have hℓ1 : 1 ≤ ell ε := one_le_ell hε0 hε1
  have hTc := tLower_cliffordT hN hε0 hε1 hL F hF (fun U hU => (hB U hU).1)
  have hTb0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 hU1).1
  have hWb0 : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 hU1).2
  have hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tcount ≤ ⌊Tb⌋₊ :=
    fun U hU => Nat.le_floor (hB U hU).1
  have hW : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, Circuit.nW (F U) ≤ ⌊Wb⌋₊ := by
    intro U hU
    rw [← width_eq_nW]
    exact Nat.le_floor (hB U hU).2
  have hW1 : 1 ≤ ⌊Wb⌋₊ := (one_le_n hN (F 1)).trans
    ((by unfold Circuit.nW; omega : (F 1).n ≤ Circuit.nW (F 1)).trans (hW 1 hU1))
  have hWidth := width_main_cliffordT hN hε0 hε1 (le_trans (by norm_num) hL) F hF _ _ hW1 hW hT
  have hX0 : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ell ε := by positivity
  have hsum := sum_of_floor hX0 (Nat.floor_le hTb0) (Nat.floor_le hWb0) hWidth
  have htof : 1 / 2 ^ 28 * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb := by
    have hY : (0 : ℝ) ≤ N * Real.sqrt (ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 28 ≤ 1 / 2 ^ 19) hY).trans
      hTc
  exact (mul_le_mul_of_nonneg_right productConst_le hX0).trans
    (product_of_sum (by positivity) (Nat.cast_nonneg N) (by linarith) hWb0 htof hsum)

/-! ### Compilation keeps the absence of Toffoli gates and the `T` count -/

section Counts

variable {n m : ℕ}

/-- **Compilation adds no `T` gate**: the compiled circuit has the worst-record `T` count of the
program. -/
theorem tcount_alloc (c : DynCirc n) : ∀ (L : Finset ℕ) (σ : {w // w ∈ L} → Fin m),
    WF L c → peakWork L c ≤ m → (alloc m L σ c).tcount = c.tcount := by
  induction c with
  | stop => intro L σ _ _; rfl
  | prep w c ih =>
    intro L σ hwf hpk
    obtain ⟨q, -, e1⟩ := alloc_prep_eq σ hwf.1 hpk
    rw [e1, ih _ _ hwf.2 (le_trans (le_max_right _ _) hpk)]
    rfl
  | gate g c ih =>
    intro L σ hwf hpk
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : alloc m L σ (gate g c) = .gate (g'.map (place σ)) (alloc m L σ c) := by
      simp only [alloc, hg]
    rw [e1, Circ.tcount, ih L σ hwf.2 (le_trans (le_max_right _ _) hpk), Gate.cost_map,
      DynCirc.tcount, ← map_name_of_gateLive hg, Gate.cost_map]
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L σ hwf hpk
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : alloc m L σ (meas w c₀ c₁) =
        .meas (place σ u) (alloc m L σ c₀) (alloc m L σ c₁) := by
      simp only [alloc, hu]
    rw [e1, Circ.tcount,
      ih₀ L σ hwf.2.1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpk),
      ih₁ L σ hwf.2.2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpk)]
    rfl
  | reset w c ih =>
    intro L σ hwf hpk
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : alloc m L σ (reset w c) = .meas (place σ u) (alloc m L σ c)
        (.gate (.x (place σ u)) (alloc m L σ c)) := by
      simp only [alloc, hu]
    rw [e1, Circ.tcount, Circ.tcount, ih L σ hwf.2 (le_trans (le_max_right _ _) hpk)]
    simp [Gate.cost, DynCirc.tcount]
  | discard w c ih =>
    intro L σ hwf hpk
    have e1 : alloc m L σ (discard w c) = .meas (place σ (.inr ⟨w, hwf.1⟩))
        (alloc m (L.erase w) (assignErase σ w) c)
        (.gate (.x (place σ (.inr ⟨w, hwf.1⟩))) (alloc m (L.erase w) (assignErase σ w) c)) := by
      simp only [alloc, liveWire_inr_of_mem hwf.1]
    rw [e1, Circ.tcount, Circ.tcount, ih _ _ hwf.2 (le_trans (le_max_right _ _) hpk)]
    simp [Gate.cost, DynCirc.tcount]

/-- Relabelling the wires keeps the test for a Toffoli gate. -/
@[simp] lemma isToffoli_map {ι κ : Type*} (f : ι → κ) (g : Gate ι) :
    (g.map f).isToffoli = g.isToffoli := by
  cases g <;> rfl

/-- **The compiled circuit of a program without Toffoli gates has no Toffoli gate**: the
counterpart of `elem_alloc`. -/
theorem noToffoli_alloc (c : DynCirc n) : ∀ (L : Finset ℕ) (σ : {w // w ∈ L} → Fin m),
    WF L c → peakWork L c ≤ m → c.NoToffoli → (alloc m L σ c).NoToffoli := by
  induction c with
  | stop => intro L σ _ _ _; trivial
  | prep w c ih =>
    intro L σ hwf hpk he
    obtain ⟨q, -, e1⟩ := alloc_prep_eq σ hwf.1 hpk
    rw [e1]
    exact ih _ _ hwf.2 (le_trans (le_max_right _ _) hpk) he
  | gate g c ih =>
    intro L σ hwf hpk he
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : alloc m L σ (gate g c) = .gate (g'.map (place σ)) (alloc m L σ c) := by
      simp only [alloc, hg]
    rw [e1]
    have hg' : (g'.map (place σ)).isToffoli = false := by
      rw [isToffoli_map, ← isToffoli_map name g', map_name_of_gateLive hg]
      exact he.1
    exact ⟨hg', ih L σ hwf.2 (le_trans (le_max_right _ _) hpk) he.2⟩
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L σ hwf hpk he
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : alloc m L σ (meas w c₀ c₁) =
        .meas (place σ u) (alloc m L σ c₀) (alloc m L σ c₁) := by
      simp only [alloc, hu]
    rw [e1]
    exact ⟨ih₀ L σ hwf.2.1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpk) he.1,
      ih₁ L σ hwf.2.2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpk) he.2⟩
  | reset w c ih =>
    intro L σ hwf hpk he
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hwf.1
    have e1 : alloc m L σ (reset w c) = .meas (place σ u) (alloc m L σ c)
        (.gate (.x (place σ u)) (alloc m L σ c)) := by
      simp only [alloc, hu]
    have h1 := ih L σ hwf.2 (le_trans (le_max_right _ _) hpk) he
    rw [e1]
    exact ⟨h1, rfl, h1⟩
  | discard w c ih =>
    intro L σ hwf hpk he
    have e1 : alloc m L σ (discard w c) = .meas (place σ (.inr ⟨w, hwf.1⟩))
        (alloc m (L.erase w) (assignErase σ w) c)
        (.gate (.x (place σ (.inr ⟨w, hwf.1⟩))) (alloc m (L.erase w) (assignErase σ w) c)) := by
      simp only [alloc, liveWire_inr_of_mem hwf.1]
    have h1 := ih _ (assignErase σ w) hwf.2 (le_trans (le_max_right _ _) hpk) he
    rw [e1]
    exact ⟨h1, rfl, h1⟩

end Counts

section Paper

variable {N : ℕ}

/-- The compiled circuit of a program without Toffoli gates has no Toffoli gate. -/
theorem compile_noToffoli (p : PaperCircuit N) (hp : p.WF) (h : p.NoToffoli) :
    p.compile.circ.NoToffoli :=
  noToffoli_alloc p.prog ∅ _ hp le_rfl h

/-- The compiled circuit has the same worst-record `T` count. -/
theorem compile_tcount (p : PaperCircuit N) (hp : p.WF) : p.compile.circ.tcount = p.tcount :=
  tcount_alloc p.prog ∅ _ hp le_rfl

end Paper

/-! ### Proofs in the fixed-output dynamic model with five one-qubit Cliffords -/

/-- **Joint lower bounds for fixed-output `NoToffoli` families with all three caps**
(`LowerStatementCliffordTPaperModel`), from `lowerStatementCliffordT` through the compilation onto
reused temporaries, with `c = 2^{−28}/3` and `L₀ = 2^{100}`. -/
theorem lowerStatementCliffordTPaperModel : LowerStatementCliffordTPaperModel := by
  obtain ⟨c, L₀, hc, h⟩ := lowerStatementCliffordT
  refine ⟨c / 3, L₀, by positivity, fun N hN ε h0 h1 hL F hF Tb Gb Wb hB => ?_⟩
  obtain ⟨hT, hG, hW⟩ := h N hN ε h0 h1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_noToffoli _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    Tb (3 * Gb) Wb (fun U hU => by
      obtain ⟨hT, hG, hW⟩ := hB U hU
      refine ⟨?_, ?_, ?_⟩
      · rw [compile_tcount _ (hF U hU).1]; exact hT
      · have h3 : ((F U).compile.gateCount : ℝ) ≤ 3 * (F U).gateCount := by
          exact_mod_cast compile_gateCount_le _ (hF U hU).1
        linarith
      · rw [compile_width]; exact hW)
  have hℓ := one_le_ell h0 h1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hX1 : 0 ≤ (N : ℝ) * Real.sqrt (ell ε) + ell ε :=
    add_nonneg (mul_nonneg hN0 (Real.sqrt_nonneg _)) (by linarith)
  have hlog : 0 ≤ Real.logb 2 (2 + N * ell ε) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hX2 : 0 ≤ (N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε :=
    add_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hlog) (by linarith)
  have hX3 : 0 ≤ (N : ℝ) ^ 2 * ell ε := mul_nonneg (sq_nonneg _) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hc.le hX1]
  · nlinarith [mul_nonneg hc.le hX2]
  · nlinarith [mul_nonneg hc.le hX3]

/-- **Eq. (318) for the Toffoli count with the peak width** (`LowerProductStatementPaperModel`), from
`lowerProductStatement` through the compilation onto reused temporaries, with the same
constants. -/
theorem lowerProductStatementPaperModel : LowerProductStatementPaperModel := by
  obtain ⟨c, L₀, hc, h⟩ := lowerProductStatement
  refine ⟨c, L₀, hc, fun N hN ε h0 h1 hL F hF Tb Wb hB => ?_⟩
  exact h N hN ε h0 h1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_elem _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    Tb Wb (fun U hU => ⟨by rw [compile_tofCount _ (hF U hU).1]; exact (hB U hU).1,
      by rw [compile_width]; exact (hB U hU).2⟩)

/-- **Eq. (318) for the `T` count with the peak width** (`LowerProductStatementCliffordTPaperModel`), from
`lowerProductStatementCliffordT` through the compilation onto reused temporaries, with the same
constants. -/
theorem lowerProductStatementCliffordTPaperModel : LowerProductStatementCliffordTPaperModel := by
  obtain ⟨c, L₀, hc, h⟩ := lowerProductStatementCliffordT
  refine ⟨c, L₀, hc, fun N hN ε h0 h1 hL F hF Tb Wb hB => ?_⟩
  exact h N hN ε h0 h1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_noToffoli _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    Tb Wb (fun U hU => ⟨by rw [compile_tcount _ (hF U hU).1]; exact (hB U hU).1,
      by rw [compile_width]; exact (hB U hU).2⟩)

/-! ### Regression cases -/

/-- `c = 1`, `N = 2`, `ℓ = 4`: `T ≥ 8` and `W² + W T ≥ 16`, with `W ≤ T`, give `W T ≥ 8`. -/
example (W T : ℝ) (hW : 0 ≤ W) (hT : 1 * (2 * Real.sqrt 4 + 4) ≤ T)
    (hWT : 1 * ((2 : ℝ) ^ 2 * 4) ≤ W ^ 2 + W * T) : 8 ≤ W * T := by
  have h := product_of_sum one_pos (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 4) hW
    hT hWT
  have e : min ((1 : ℝ) / 2) (1 ^ 2) = 1 / 2 := by norm_num
  rw [e] at h
  linarith

/-- A wide circuit with few Toffoli gates: `W = 100`, `T = 8`, `c = 1`, `N = 2`, `ℓ = 4`
(`W > T`): the bound `W T ≥ min (1/2) 1 · 16 = 8` holds. -/
example : min ((1 : ℝ) / 2) (1 ^ 2) * ((2 : ℝ) ^ 2 * 4) ≤ 100 * 8 := by
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact product_of_sum one_pos (by norm_num) (by norm_num) (by norm_num)
    (by rw [hs]; norm_num) (by norm_num)

/-- A program preparing a work qubit, applying `T` to it, measuring it and applying `T†` to the
data on one branch: worst-record `T` count two, and no Toffoli gate. -/
example : (DynCirc.prep (n := 1) 0 (.gate (.t (.inr 0))
    (.meas (.inr 0) (.gate (.tdg (.inl 0)) (.discard 0 .stop)) (.discard 0 .stop)))).tcount =
    2 := by decide

example : (DynCirc.prep (n := 1) 0 (.gate (.t (.inr 0))
    (.meas (.inr 0) (.gate (.tdg (.inl 0)) (.discard 0 .stop)) (.discard 0 .stop)))).NoToffoli :=
  ⟨rfl, ⟨rfl, trivial⟩, trivial⟩

end Lower

end Graded
