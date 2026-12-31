import GradedSynthesis.Precision.Circuit
import GradedSynthesis.Endpoint.Counts

/-!
# Theorem 2.1 at integer precision from the fixed-accuracy interface (Section 9)

This file assembles the precision reduction of Section 9 into one elementary circuit and proves the
upper bounds of Eqs. (5)–(7), **conditional on** the fixed-accuracy program interface
`Precision.ProgScheme` (equivalently `FixedAccuracyStatement`, `scheme_of_fixedAccuracy`).

* `padIso`, `padUnit`: for `N ≤ 2^q` and unitary inputs, the data embedding of `ℂ^N` into `q` qubits and the padded unitary.
* `pick`, `chainTgt`, `chainProg`: for at least 4095 data wires and `‖A₀‖ ≤ c`, the residual targets `A_{j+1} = 2(A_j − B_j)` of Eq. (30).
  `chainProg j : S.Realised D` is the realisation of the residual target `A_j` chosen by classical
  choice from `exists_desc` (`pick`); `B_j` is its actual block.
* `exists_witness_near`: for every `p` and every `N × N` matrix `M` within `ρ = 2^{−p−6}` of a
  unitary, one elementary circuit, for the fixed scheme, precision and input, whose channel on the first `N` inputs is
  within `2^{−p}` of every unitary `U` with `‖M − U‖ ≤ ρ`: `q = max(4095, ⌈log₂ N⌉)` data qubits,
  the initial target `A₀ = 2s (1 − ρ) M̄` of Eq. (261), `P = 2^{k+1}` the least power of two at
  least `p + 3`, the two-coin preparation, the selection of the `P` realised programs, and the
  amplified word with `3217` selection calls and `3216` reflections, with its exact Toffoli and
  operation counts (`CostData`). `exists_witness` is the case `M = U`.
* `simBounds_of_costs`: for `N ≥ 2` and `p ≥ 1`, the three bounds from `Elem` and `CostData`, with the constant
  `Kup S`.
* `upper_of_scheme` assumes `ProgScheme`. The fixed-accuracy implication `upper_of_fixedAccuracy`
  has real-error and `NoToffoli` variants `upperReal_of_fixedAccuracy` and `cliffordT_of_fixedAccuracy`.
* `compilerOutput_of_scheme` assumes `ProgScheme` and `compilerOutput_of_fixedAccuracy` assumes
  `FixedAccuracyStatement`. For `N ≥ 2`, `p ≥ 1` and `M` within `2^{−p−6}` of some unitary,
  `CompilerOutputStatement` gives one circuit with all three bounds and full-output error at most
  `2^{−p}` for every compatible unitary. The construction uses the chosen realisations `chainProg`.
  The algorithm and its expected bit cost are separate results.

The batching of Appendix E, Eqs. (E15)–(E17) (`TradeStatement`) is not treated here.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace Graded

namespace Upper

open Coins Block Amp Precision

/-! ### Padding -/

lemma binEnc_inj {n N : ℕ} (hN : N ≤ 2 ^ n) :
    Function.Injective (fun i : Fin N => binEnc n i) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < n
  · have := congrFun h ⟨m, hm⟩
    simpa [binEnc] using this
  · have hmn : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hi : (i : ℕ) < 2 ^ m := lt_of_lt_of_le (lt_of_lt_of_le i.2 hN) hmn
    have hj : (j : ℕ) < 2 ^ m := lt_of_lt_of_le (lt_of_lt_of_le j.2 hN) hmn
    rw [Nat.testBit_lt_two_pow hi, Nat.testBit_lt_two_pow hj]

section Padding

variable {N k : ℕ}

/-- For `N ≤ 2^k`, the isometry `|i⟩ ↦ |bin(i)⟩` of `ℂ^N` into `k` qubits. -/
noncomputable def padIso (N k : ℕ) : Matrix (Bits (Fin k)) (Fin N) ℂ :=
  bemb fun i : Fin N => binEnc k i

lemma padIso_isometry (hN : N ≤ 2 ^ k) : (padIso N k)ᴴ * padIso N k = 1 :=
  conjTranspose_bemb_mul_bemb (binEnc_inj hN)

/-- For `N ≤ 2^k` and unitary `U`, the padded unitary `Ū = Pad U Pad† + (1 − Pad Pad†)`. -/
noncomputable def padUnit (k : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) : Op (Fin k) :=
  padIso N k * U * (padIso N k)ᴴ + (1 - padIso N k * (padIso N k)ᴴ)

lemma padUnit_mul_padIso (hN : N ≤ 2 ^ k) (U : Matrix (Fin N) (Fin N) ℂ) :
    padUnit k U * padIso N k = padIso N k * U := by
  have hP := padIso_isometry hN
  have e1 : padIso N k * U * (padIso N k)ᴴ * padIso N k = padIso N k * U := by
    rw [Matrix.mul_assoc _ (padIso N k)ᴴ, hP, Matrix.mul_one]
  have e2 : padIso N k * (padIso N k)ᴴ * padIso N k = padIso N k := by
    rw [Matrix.mul_assoc, hP, Matrix.mul_one]
  rw [padUnit, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, e1, e2, sub_self, add_zero]

lemma padUnit_mem_unitaryGroup (hN : N ≤ 2 ^ k) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    padUnit k U ∈ Matrix.unitaryGroup (Bits (Fin k)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  have hP := padIso_isometry (k := k) hN
  have hUU : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hU
    rwa [star_eq_conjTranspose] at this
  set Pd := padIso N k with hPd
  set B : Op (Fin k) := 1 - Pd * Pdᴴ with hB
  have hBs : Bᴴ = B := by
    rw [hB, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hBP : B * Pd = 0 := by
    rw [hB, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hP, Matrix.mul_one, sub_self]
  have hPB : Pdᴴ * B = 0 := by
    rw [hB, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hP, Matrix.one_mul, sub_self]
  have hBB : B * B = B := by
    nth_rewrite 2 [hB]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hBP, Matrix.zero_mul, sub_zero]
  have hpad : padUnit k U = Pd * U * Pdᴴ + B := rfl
  rw [hpad, conjTranspose_add, hBs, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hBB]
  have t1 : Pd * (Uᴴ * Pdᴴ) * (Pd * U * Pdᴴ) = Pd * Pdᴴ := by
    calc Pd * (Uᴴ * Pdᴴ) * (Pd * U * Pdᴴ) = Pd * (Uᴴ * (Pdᴴ * Pd) * U) * Pdᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Pd * Pdᴴ := by rw [hP, Matrix.mul_one, hUU, Matrix.mul_one]
  have t2 : Pd * (Uᴴ * Pdᴴ) * B = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hPB, Matrix.mul_zero, Matrix.mul_zero]
  have t3 : B * (Pd * U * Pdᴴ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBP, Matrix.zero_mul, Matrix.zero_mul]
  rw [t1, t2, t3, add_zero, zero_add, hB]
  abel

end Padding

/-! ### The residual chain of realised programs -/

section Chain

variable (S : ProgScheme) {D : Type} [Fintype D] [DecidableEq D] (hD : 4095 ≤ Fintype.card D)

/-- On at least 4095 data wires, a program realised for a target of norm at most `c`, chosen by classical choice from the
`exists_desc` field of the interface. -/
noncomputable def pick (A : {A : Op D // ‖A‖ ≤ cRad}) : S.Realised D where
  desc := Classical.choose (S.exists_desc D hD A.1 A.2)
  target := A.1
  accepted := Classical.choose_spec (S.exists_desc D hD A.1 A.2)

lemma next_norm (A : {A : Op D // ‖A‖ ≤ cRad}) :
    ‖(2 : ℂ) • (A.1 - S.block (pick S hD A).desc)‖ ≤ cRad := by
  have h := (pick S hD A).accepted
  have hc := cRad_pos
  rw [norm_smul, norm_sub_rev]
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]
  have h' : ‖S.block (pick S hD A).desc - A.1‖ ≤ cRad / 4 := h
  linarith

/-- For at least 4095 data wires and `‖A₀‖ ≤ c`, **the residual targets** `A_0 = A₀`, `A_{j+1} = 2(A_j − B_j)` (Eq. (30)), with `B_j` the actual
block of the program realised for `A_j`. -/
noncomputable def chainTgt (A₀ : Op D) (h₀ : ‖A₀‖ ≤ cRad) : ℕ → {A : Op D // ‖A‖ ≤ cRad}
  | 0 => ⟨A₀, h₀⟩
  | j + 1 => ⟨(2 : ℂ) • ((chainTgt A₀ h₀ j).1 - S.block (pick S hD (chainTgt A₀ h₀ j)).desc),
      next_norm S hD _⟩

/-- For at least 4095 data wires and `‖A₀‖ ≤ c`, **the realised programs**: program `j` is the chosen realisation (`pick`) of the
residual target `A_j`. -/
noncomputable def chainProg (A₀ : Op D) (h₀ : ‖A₀‖ ≤ cRad) (j : ℕ) : S.Realised D :=
  pick S hD (chainTgt S hD A₀ h₀ j)

lemma resid_chain (A₀ : Op D) (h₀ : ‖A₀‖ ≤ cRad) (j : ℕ) :
    resid A₀ (fun i => S.block (chainProg S hD A₀ h₀ i).desc) j = (chainTgt S hD A₀ h₀ j).1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [resid, ih]
    rfl

lemma chain_accepted (A₀ : Op D) (h₀ : ‖A₀‖ ≤ cRad) (j : ℕ) :
    ‖S.block (chainProg S hD A₀ h₀ j).desc -
      resid A₀ (fun i => S.block (chainProg S hD A₀ h₀ i).desc) j‖ ≤ cRad / 4 := by
  rw [resid_chain]
  exact (chainProg S hD A₀ h₀ j).accepted

end Chain

/-! ### The construction for one target -/

/-- The data qubits: at least `4095` and at least `⌈log₂ N⌉`. -/
def qOf (N : ℕ) : ℕ := max 4095 (Nat.clog 2 N)

/-- The index width: `P = 2^{k+1}` is the least power of two at least `p + 3`. -/
def kOf (p : ℕ) : ℕ := Nat.clog 2 (p + 3) - 1

lemma kOf_succ (p : ℕ) : kOf p + 1 = Nat.clog 2 (p + 3) := by
  have : 1 ≤ Nat.clog 2 (p + 3) := Nat.clog_pos (by norm_num) (by omega)
  rw [kOf]
  omega

lemma le_two_pow_kOf (p : ℕ) : p + 3 ≤ 2 ^ (kOf p + 1) := by
  rw [kOf_succ]
  exact Nat.le_pow_clog (by norm_num) _

lemma two_pow_kOf_lt (p : ℕ) : 2 ^ (kOf p + 1) < 2 * (p + 3) := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := p + 3) (by omega)
  rw [kOf_succ, ← Nat.succ_pred_eq_of_pos (Nat.clog_pos (by norm_num) (by omega : 1 < p + 3)),
    pow_succ]
  omega

lemma le_two_pow_qOf (N : ℕ) : N ≤ 2 ^ qOf N :=
  le_trans (Nat.le_pow_clog (by norm_num) N) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))

lemma jt_tz_injective {D : Type} {w k : ℕ} : Function.Injective (jt (D := D) (w := w) (k := k) tz) := by
  intro a a' h
  funext d
  exact congrFun h (Sum.inl d)

lemma dataEmb_eq (N q w k : ℕ) :
    dataEmb N q (Fin w ⊕ (Pers k ⊕ (Fin 2 ⊕ Fin 1))) =
      Jt (D := Fin q) (w := w) (tz (k := k)) * padIso N q := by
  rw [Jt, padIso, bemb_mul_bemb, dataEmb]
  congr 1
  funext i
  simp only [Function.comp_apply, jt]
  congr 1
  funext x
  rcases x with j | p | m <;> rfl

/-- For `N ≤ 2^k`, the padded difference is `Pad (M − U) Pad†` and its norm is at most `‖M − U‖`. -/
lemma norm_padUnit_sub_le {N k : ℕ} (hN : N ≤ 2 ^ k) (M U : Matrix (Fin N) (Fin N) ℂ) :
    ‖padUnit k M - padUnit k U‖ ≤ ‖M - U‖ := by
  have e : padUnit k M - padUnit k U = padIso N k * (M - U) * (padIso N k)ᴴ := by
    rw [padUnit, padUnit, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hP : ‖padIso N k‖ ≤ 1 := norm_bemb_le_one (binEnc_inj hN)
  have hPh : ‖(padIso N k)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hP
  rw [e]
  calc ‖padIso N k * (M - U) * (padIso N k)ᴴ‖
      ≤ ‖padIso N k * (M - U)‖ * ‖(padIso N k)ᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖padIso N k‖ * ‖M - U‖) * 1 :=
        mul_le_mul (Matrix.l2_opNorm_mul _ _) hPh (norm_nonneg _) (by positivity)
    _ ≤ (1 * ‖M - U‖) * 1 := by gcongr
    _ = ‖M - U‖ := by ring

/-- **The resource data of the circuit** of `exists_witness_near`: the label width `k + 1` with
`P = 2^{k+1}` the least power of two at least `p + 3`, the selection circuit `cs` given by the
interface with its three bounds (Eqs. (42)–(43)), the exact counts of the amplified word built
on it, and the width of the whole circuit. -/
def CostData (S : ProgScheme) (N p : ℕ) {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}
    (wit : GradedWitness N U ε) : Prop :=
  ∃ (k t : ℕ) (cs : Circ ((Fin 2 ⊕ (Fin (k + 1) ⊕ (Fin (qOf N) ⊕
      Fin (S.work (Fintype.card (Fin (qOf N))))))) ⊕ Fin t)),
    k = kOf p ∧ wit.tofCount = (cAmp cs).tofCount ∧ wit.circ.opCount = (cAmp cs).opCount ∧
    (cs.tofCount : ℝ) ≤ S.C * (2 ^ Fintype.card (Fin (qOf N)) * Real.sqrt (2 ^ (k + 1))) ∧
    (Fintype.card ((Fin 2 ⊕ (Fin (k + 1) ⊕ (Fin (qOf N) ⊕
      Fin (S.work (Fintype.card (Fin (qOf N))))))) ⊕ Fin t) : ℝ) ≤
      S.C * (2 ^ Fintype.card (Fin (qOf N)) * Real.sqrt (2 ^ (k + 1))) ∧
    ((t + cs.opCount : ℕ) : ℝ) ≤
      S.C * (((2 : ℝ) ^ Fintype.card (Fin (qOf N))) ^ 2 * 2 ^ (k + 1) /
        Real.logb 2 (2 + 2 ^ Fintype.card (Fin (qOf N)) * 2 ^ (k + 1))) ∧
    wit.width = qOf N + (S.work (Fintype.card (Fin (qOf N))) + (k + 2 + 3)) +
      (t + (k + 4 + (S.work (Fintype.card (Fin (qOf N))) + k + 4))) ∧
    wit.prepCount ≤ wit.width

/-- **The circuit for a matrix `M` from any selection circuits.** Assume `M` is within `2^{−p−6}` of a unitary. For every array of
descriptions over the label width `k + 1` of the precision `p`, `sel` provides an elementary
selection circuit with a resource property `Bnd`. The circuit built on it (two-coin preparation,
selection with failure flag, amplified word) works for all compatible unitaries; restricted to the first `N`
inputs its channel is within `2^{−p}` of every unitary `U` with `‖M − U‖ ≤ 2^{−p−6}`. -/
theorem exists_witness_sel (S : ProgScheme) {N : ℕ} (p : ℕ)
    (Bnd : ∀ t : ℕ, Circ ((Fin 2 ⊕ (Fin (kOf p + 1) ⊕ (Fin (qOf N) ⊕
      Fin (S.work (Fintype.card (Fin (qOf N))))))) ⊕ Fin t) → Prop)
    (sel : ∀ xs : Bits (Fin (kOf p + 1)) → S.Desc (Fin (qOf N)),
      ∃ (t : ℕ) (cs : Circ ((Fin 2 ⊕ (Fin (kOf p + 1) ⊕ (Fin (qOf N) ⊕
          Fin (S.work (Fintype.card (Fin (qOf N))))))) ⊕ Fin t)),
        cs.Elem ∧ Implements cs (cleanEmb (Fin 2 ⊕ (Fin (kOf p + 1) ⊕ (Fin (qOf N) ⊕
          Fin (S.work (Fintype.card (Fin (qOf N))))))) (Fin t))
          (modeSelect fun y => S.unit (xs y)) ∧ Bnd t cs)
    {M U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM₀ : ‖M - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) :
    ∃ wit : GradedWitness N U₀ ((1 / 2 : ℝ) ^ p), wit.circ.Elem ∧
      (∃ (t : ℕ) (cs : Circ ((Fin 2 ⊕ (Fin (kOf p + 1) ⊕ (Fin (qOf N) ⊕
          Fin (S.work (Fintype.card (Fin (qOf N))))))) ⊕ Fin t)),
        Bnd t cs ∧ wit.tofCount = (cAmp cs).tofCount ∧ wit.circ.opCount = (cAmp cs).opCount ∧
        wit.width = qOf N + (S.work (Fintype.card (Fin (qOf N))) + (kOf p + 2 + 3)) +
          (t + (kOf p + 4 + (S.work (Fintype.card (Fin (qOf N))) + kOf p + 4))) ∧
        wit.prepCount ≤ wit.width) ∧
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
        DiamondLE (wit.V * dataEmb N wit.n wit.A) (dataEmb N wit.n wit.A * U)
          ((1 / 2 : ℝ) ^ p) := by
  set q := qOf N with hq
  have hD : 4095 ≤ Fintype.card (Fin q) := by
    rw [Fintype.card_fin, hq, qOf]
    exact le_max_left _ _
  have hNq : N ≤ 2 ^ q := le_two_pow_qOf N
  set k := kOf p with hk
  have hP : p + 3 ≤ 2 ^ (k + 1) := le_two_pow_kOf p
  set w := S.work (Fintype.card (Fin q)) with hw
  have hs := sAmp_pos
  have hρ' : (1 / 2 : ℝ) ^ (p + 6) = (2⁻¹ : ℝ) ^ (p + 6) := by norm_num
  have hρ0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (p + 6) := by positivity
  have hρ1 : (2⁻¹ : ℝ) ^ (p + 6) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set A₀ : Op (Fin q) := (((2 * sAmp) * (1 - (2⁻¹ : ℝ) ^ (p + 6)) : ℝ) : ℂ) • padUnit q M
    with hA₀
  have hinit : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
      ‖A₀‖ ≤ 2 * sAmp ∧
        ‖A₀ - ((2 * sAmp : ℝ) : ℂ) • padUnit q U‖ ≤ 2 * sAmp * (4 * (2⁻¹ : ℝ) ^ (p + 6)) := by
    intro U hU hMU
    have hUbu := padUnit_mem_unitaryGroup (k := q) hNq hU
    have hUb1 : (padUnit q U)ᴴ * padUnit q U = 1 := by
      have := (Matrix.mem_unitaryGroup_iff').1 hUbu
      rwa [star_eq_conjTranspose] at this
    have hclose : ‖padUnit q M - padUnit q U‖ ≤ (2⁻¹ : ℝ) ^ (p + 6) :=
      (norm_padUnit_sub_le hNq M U).trans (hρ' ▸ hMU)
    exact init_target hUb1 hρ0 hρ1 hs (by nlinarith) le_rfl hclose
  have h₀ : ‖A₀‖ ≤ cRad := (hinit U₀ hU₀ hM₀).1.trans amp_choice.2
  set prog := chainProg S hD A₀ h₀ with hprog
  set xs : Bits (Fin (k + 1)) → S.Desc (Fin q) := fun y => (prog (progIdx y)).desc with hxs
  obtain ⟨t, cs, hel, himp, hB⟩ := sel xs
  set W : Bits (Fin (k + 1)) → Op (Fin q ⊕ Fin w) := fun y => S.unit (xs y) with hW
  have hV := implements_cV (t := t) himp
  have hVu : Vop W ∈ Matrix.unitaryGroup _ ℂ := hV.mem_unitaryGroup (cleanEmb_isometry _ _)
  have hV1 : (Vop W)ᴴ * Vop W = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hVu
    rwa [star_eq_conjTranspose] at this
  have hV2 : Vop W * (Vop W)ᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).1 hVu
    rwa [star_eq_conjTranspose] at this
  set J := Jt (D := Fin q) (w := w) (tz (k := k)) with hJdef
  have hJ : Jᴴ * J = 1 := conjTranspose_bemb_mul_bemb jt_tz_injective
  have hblk : Jᴴ * Vop W * J =
      ∑ j ∈ Finset.range (2 ^ (k + 1)), ((2⁻¹ : ℂ) ^ (j + 1)) •
        S.block (prog j).desc :=
    clean_block (fun j => S.unit (prog j).desc)
  have hPn : ‖padIso N q‖ ≤ 1 := norm_bemb_le_one (binEnc_inj hNq)
  have hdiam : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
      DiamondLE (OddAmp.oddAmp 1608 (Vop W) J *
        dataEmb N q (Fin w ⊕ (Pers k ⊕ (Fin 2 ⊕ Fin 1))))
        (dataEmb N q (Fin w ⊕ (Pers k ⊕ (Fin 2 ⊕ Fin 1))) * U) ((1 / 2 : ℝ) ^ p) := by
    intro U hU hMU
    have hUbu := padUnit_mem_unitaryGroup (k := q) hNq hU
    have hUb1 : (padUnit q U)ᴴ * padUnit q U = 1 := by
      have := (Matrix.mem_unitaryGroup_iff').1 hUbu
      rwa [star_eq_conjTranspose] at this
    have hUb2 : padUnit q U * (padUnit q U)ᴴ = 1 := by
      have := (Matrix.mem_unitaryGroup_iff).1 hUbu
      rwa [star_eq_conjTranspose] at this
    have hdia := precision_diamond hV1 hV2 hJ hUb1 hUb2 hP (hinit U hU hMU).2
      (fun j _ => chain_accepted S hD A₀ h₀ j) hblk
    have hdia2 := Precision.DiamondLE.mul_right hdia hPn
    rw [dataEmb_eq]
    have e1 : OddAmp.oddAmp 1608 (Vop W) J * J * padIso N q =
        OddAmp.oddAmp 1608 (Vop W) J * (J * padIso N q) := by
      rw [Matrix.mul_assoc]
    have e2 : J * padUnit q U * padIso N q = J * padIso N q * U := by
      rw [Matrix.mul_assoc, padUnit_mul_padIso hNq, ← Matrix.mul_assoc]
    rw [e1, e2] at hdia2
    exact hdia2.mono (by
      have : (1 / 2 : ℝ) ^ p = (2⁻¹ : ℝ) ^ p := by norm_num
      rw [this]
      have : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ p := by positivity
      linarith)
  refine ⟨⟨q, Fin w ⊕ (Pers k ⊕ (Fin 2 ⊕ Fin 1)), TG (Fin q) w k t, cAmp cs,
    OddAmp.oddAmp 1608 (Vop W) J, hNq, implements_cAmp himp, hdiam U₀ hU₀ hM₀⟩,
    elem_cAmp hel, ⟨t, cs, hB, rfl, rfl, ?_, ?_⟩, hdiam⟩
  · simp only [GradedWitness.width, Fintype.card_sum, Fintype.card_fin, length_restW, hw, hq,
      hk]
  · exact GradedWitness.prepCount_le_width _

/-- **One elementary circuit for a matrix `M` at error `2^{−p}`** (the circuit returned in
Theorem 2.2), from the fixed-accuracy interface, for `M` within `2^{−p−6}` of a unitary `U₀`. The input is padded by the identity to
`q = max(4095, ⌈log₂ N⌉)` qubits and scaled to `A₀ = 2s (1 − ρ) M̄` with `ρ = 2^{−p−6}` (Eq. (261)).
Use one circuit for all compatible unitaries. Its channel, restricted to the first `N` inputs, is within
`2^{−p}` of **every** unitary `U` with `‖M − U‖ ≤ ρ`; the witness is stated for one of them,
`U₀`. -/
theorem exists_witness_near (S : ProgScheme) {N : ℕ} (p : ℕ)
    {M U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM₀ : ‖M - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) :
    ∃ wit : GradedWitness N U₀ ((1 / 2 : ℝ) ^ p), wit.circ.Elem ∧ CostData S N p wit ∧
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
        DiamondLE (wit.V * dataEmb N wit.n wit.A) (dataEmb N wit.n wit.A * U)
          ((1 / 2 : ℝ) ^ p) := by
  have hD : 4095 ≤ Fintype.card (Fin (qOf N)) := by
    rw [Fintype.card_fin, qOf]
    exact le_max_left _ _
  obtain ⟨wit, hel, ⟨t, cs, hB, h1, h2, h3, h4⟩, hall⟩ := exists_witness_sel S p
    (fun t cs => (cs.tofCount : ℝ) ≤
        S.C * (2 ^ Fintype.card (Fin (qOf N)) * Real.sqrt (2 ^ (kOf p + 1))) ∧
      (Fintype.card ((Fin 2 ⊕ (Fin (kOf p + 1) ⊕ (Fin (qOf N) ⊕
        Fin (S.work (Fintype.card (Fin (qOf N))))))) ⊕ Fin t) : ℝ) ≤
        S.C * (2 ^ Fintype.card (Fin (qOf N)) * Real.sqrt (2 ^ (kOf p + 1))) ∧
      ((t + cs.opCount : ℕ) : ℝ) ≤
        S.C * (((2 : ℝ) ^ Fintype.card (Fin (qOf N))) ^ 2 * 2 ^ (kOf p + 1) /
          Real.logb 2 (2 + 2 ^ Fintype.card (Fin (qOf N)) * 2 ^ (kOf p + 1))))
    (fun xs => by
      obtain ⟨t, cs, hel, himp, htof, hwid, hops⟩ := S.select (Fin (qOf N)) hD (kOf p + 1) xs
      exact ⟨t, cs, hel, himp, htof, hwid, hops⟩) hU₀ hM₀
  exact ⟨wit, hel, ⟨kOf p, t, cs, rfl, h1, h2, hB.1, hB.2.1, hB.2.2, h3, h4⟩, hall⟩

/-- **One elementary circuit for a unitary `U` at error `2^{−p}`** from the fixed-accuracy
interface (`exists_witness_near` with `M = U`), with its resource data. -/
theorem exists_witness (S : ProgScheme) {N : ℕ} (p : ℕ)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ wit : GradedWitness N U ((1 / 2 : ℝ) ^ p), wit.circ.Elem ∧ CostData S N p wit := by
  obtain ⟨wit, hel, hc, -⟩ := exists_witness_near S p (M := U) hU
    (by rw [sub_self, norm_zero]; positivity)
  exact ⟨wit, hel, hc⟩

/-! ### Arithmetic for the three bounds -/

lemma two_le_two_pow {m : ℕ} (hm : 1 ≤ m) : 2 ≤ 2 ^ m :=
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm

lemma two_pow_qOf_le {N : ℕ} (hN : 1 ≤ N) : 2 ^ qOf N ≤ 2 ^ 4095 * N := by
  rw [qOf]
  rcases le_total (Nat.clog 2 N) 4095 with h | h
  · rw [max_eq_left h]
    exact Nat.le_mul_of_pos_right _ hN
  · rw [max_eq_right h]
    rcases Nat.lt_or_ge N 2 with h2 | h2
    · have h1 : N = 1 := by omega
      subst h1
      simp at h
    · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := N) (by omega)
      have hpos : 0 < Nat.clog 2 N := by omega
      have h3 : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N).pred := by
        rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos]
      have h4 : 2 ≤ 2 ^ 4095 := two_le_two_pow (by norm_num)
      calc 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N).pred := h3
        _ ≤ 2 * N := by omega
        _ ≤ 2 ^ 4095 * N := Nat.mul_le_mul_right N h4

/-- `2^4095`: for `N ≥ 1` the padded data dimension `2^q` is at most `aConst · N`. -/
noncomputable def aConst : ℝ := 2 ^ 4095

lemma one_le_aConst : 1 ≤ aConst := one_le_pow₀ (by norm_num)

lemma two_pow_qOf_le_aConst {N : ℕ} (hN : 1 ≤ N) : (2 : ℝ) ^ qOf N ≤ aConst * N := by
  rw [aConst]
  exact_mod_cast two_pow_qOf_le hN

lemma two_pow_kOf_le {p : ℕ} (hp : 1 ≤ p) : 2 ^ (kOf p + 1) ≤ 8 * p := by
  have := two_pow_kOf_lt p
  omega

/-- `log₂ (2 + y) ≤ 8 √y` for `y ≥ 1`. -/
lemma logb_two_add_le {y : ℝ} (hy : 1 ≤ y) : Real.logb 2 (2 + y) ≤ 8 * Real.sqrt y := by
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [one_div, Real.log_inv] at h
    linarith
  have h1 : Real.log (2 + y) ≤ (2 + y) ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div (by linarith) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h1
  have h2 : Real.sqrt (2 + y) ≤ 2 * Real.sqrt y := by
    have e : (2 : ℝ) * Real.sqrt y = Real.sqrt (4 * y) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [e]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [Real.logb, div_le_iff₀ (by linarith)]
  have hs : 0 ≤ Real.sqrt y := Real.sqrt_nonneg _
  nlinarith [mul_nonneg hs (sub_nonneg.2 hl2)]

/-- `N √p ≤ 8 N² p / log₂ (2 + N p)` for `N, p ≥ 1`. -/
lemma sqrt_le_div_logb {N p : ℝ} (hN : 1 ≤ N) (hp : 1 ≤ p) :
    N * Real.sqrt p ≤ 8 * (N ^ 2 * p / Real.logb 2 (2 + N * p)) := by
  have hy : 1 ≤ N * p := by nlinarith
  have hL := logb_two_add_le hy
  have hLpos : 0 < Real.logb 2 (2 + N * p) := Real.logb_pos (by norm_num) (by linarith)
  have hs : Real.sqrt (N * p) ≤ N * Real.sqrt p := by
    rw [Real.sqrt_mul (by linarith)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)
      (Real.sqrt_nonneg _)
  rw [mul_div_assoc', le_div_iff₀ hLpos]
  have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have h0 : 0 ≤ N * Real.sqrt p := by positivity
  calc N * Real.sqrt p * Real.logb 2 (2 + N * p) ≤ N * Real.sqrt p * (8 * (N * Real.sqrt p)) :=
        mul_le_mul_of_nonneg_left (hL.trans (by linarith)) h0
    _ = 8 * N ^ 2 * Real.sqrt p ^ 2 := by ring
    _ = 8 * (N ^ 2 * p) := by rw [hsp]; ring

/-- The constant of the upper bounds, in terms of the constant of the selection interface. -/
noncomputable def Kup (S : ProgScheme) : ℝ := 10 ^ 7 * (aConst ^ 2 * S.C)

lemma Kup_pos (S : ProgScheme) : 0 < Kup S := by
  have := S.C_pos
  have := one_le_aConst
  unfold Kup
  positivity

/-- The scalar estimates behind the three bounds, for `N,p ≥ 1` and `k = kOf p`. -/
lemma scalar_bounds (S : ProgScheme) {N p k : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p) (hk : k = kOf p) :
    1 ≤ S.C * ((2 : ℝ) ^ qOf N * Real.sqrt (2 ^ (k + 1))) ∧
    S.C * ((2 : ℝ) ^ qOf N * Real.sqrt (2 ^ (k + 1))) ≤
      3 * (aConst * S.C) * (N * Real.sqrt p) ∧
    S.C * (((2 : ℝ) ^ qOf N) ^ 2 * 2 ^ (k + 1) / Real.logb 2 (2 + 2 ^ qOf N * 2 ^ (k + 1))) ≤
      8 * (aConst ^ 2 * S.C) * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N * p)) ∧
    (N : ℝ) * Real.sqrt p ≤ 8 * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N * p)) ∧
    (2 : ℝ) ^ (k + 1) ≤ 8 * p := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hC1 : 1 ≤ S.C := S.one_le_C
  have ha1 : 1 ≤ aConst := one_le_aConst
  have hdN : (2 : ℝ) ^ qOf N ≤ aConst * N := two_pow_qOf_le_aConst hN
  have hNd : (N : ℝ) ≤ (2 : ℝ) ^ qOf N := by exact_mod_cast le_two_pow_qOf N
  have hd1 : (1 : ℝ) ≤ (2 : ℝ) ^ qOf N := one_le_pow₀ (by norm_num)
  have hPp : (2 : ℝ) ^ (k + 1) ≤ 8 * p := by
    rw [hk]
    exact_mod_cast two_pow_kOf_le hp
  have hpP : (p : ℝ) + 3 ≤ (2 : ℝ) ^ (k + 1) := by
    rw [hk]
    exact_mod_cast le_two_pow_kOf p
  have hP1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hsP1 : 1 ≤ Real.sqrt ((2 : ℝ) ^ (k + 1)) := Real.one_le_sqrt.2 hP1
  have hsPp : Real.sqrt ((2 : ℝ) ^ (k + 1)) ≤ 3 * Real.sqrt p := by
    have e : (3 : ℝ) * Real.sqrt p = Real.sqrt (9 * p) := by
      rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [e]
    exact Real.sqrt_le_sqrt (by linarith)
  refine ⟨?_, ?_, ?_, sqrt_le_div_logb hN1 hp1, hPp⟩
  · have : 1 ≤ (2 : ℝ) ^ qOf N * Real.sqrt (2 ^ (k + 1)) :=
      one_le_mul_of_one_le_of_one_le hd1 hsP1
    nlinarith
  · have h1 : (2 : ℝ) ^ qOf N * Real.sqrt (2 ^ (k + 1)) ≤ (aConst * N) * (3 * Real.sqrt p) :=
      mul_le_mul hdN hsPp (by positivity) (by positivity)
    calc S.C * ((2 : ℝ) ^ qOf N * Real.sqrt (2 ^ (k + 1)))
        ≤ S.C * ((aConst * N) * (3 * Real.sqrt p)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 3 * (aConst * S.C) * (N * Real.sqrt p) := by ring
  · have hLpos : 0 < Real.logb 2 (2 + N * p) := Real.logb_pos (by norm_num) (by nlinarith)
    have hLL : Real.logb 2 (2 + N * p) ≤ Real.logb 2 (2 + 2 ^ qOf N * 2 ^ (k + 1)) :=
      Real.logb_le_logb_of_le (by norm_num) (by nlinarith) (by nlinarith)
    have hnum : ((2 : ℝ) ^ qOf N) ^ 2 * 2 ^ (k + 1) ≤ (aConst * N) ^ 2 * (8 * p) :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) hdN 2) hPp (by positivity) (by positivity)
    have h2 : ((2 : ℝ) ^ qOf N) ^ 2 * 2 ^ (k + 1) / Real.logb 2 (2 + 2 ^ qOf N * 2 ^ (k + 1)) ≤
        (aConst * N) ^ 2 * (8 * p) / Real.logb 2 (2 + N * p) :=
      div_le_div₀ (by positivity) hnum hLpos hLL
    calc S.C * (((2 : ℝ) ^ qOf N) ^ 2 * 2 ^ (k + 1) / Real.logb 2 (2 + 2 ^ qOf N * 2 ^ (k + 1)))
        ≤ S.C * ((aConst * N) ^ 2 * (8 * p) / Real.logb 2 (2 + N * p)) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = 8 * (aConst ^ 2 * S.C) * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N * p)) := by ring

/-- **The three bounds of Eqs. (5)–(7) from the resource data**: for `N ≥ 2` and `p ≥ 1`, an elementary witness
with the resource data of `exists_witness_near` satisfies `SimBounds (Kup S) p`. -/
theorem simBounds_of_costs (S : ProgScheme) {N : ℕ} (hN : 2 ≤ N) {p : ℕ} (hp : 1 ≤ p)
    {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ} (wit : GradedWitness N U ε) (hel : wit.circ.Elem)
    (hcost : CostData S N p wit) : SimBounds (Kup S) p wit := by
  obtain ⟨k, t, cs, hk, htc, hoc, htof, hwid, hops, hwidth, hprep⟩ := hcost
  obtain ⟨hX1, hXN, hYM, hZ, hPp⟩ := scalar_bounds S (N := N) (by omega) hp hk
  simp only [Fintype.card_sum, Fintype.card_fin] at htof hwid hops
  rw [tofCount_cAmp] at htc
  rw [opCount_cAmp] at hoc
  simp only [Fintype.card_fin] at htc hoc
  have hT1 := tofCount_prep (k := k)
  have hO1 := opCount_prep (k := k)
  rw [Circ.opCount_ofList] at hO1
  simp only [Fintype.card_fin] at hwidth
  have hq1 : 1 ≤ qOf N := le_trans (by norm_num) (le_max_left 4095 (Nat.clog 2 N))
  -- the data in the reals
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hC1 : 1 ≤ S.C := S.one_le_C
  have ha1 : 1 ≤ aConst := one_le_aConst
  have hwR : (2 : ℝ) + ((k : ℝ) + 1 + ((qOf N : ℝ) + (S.work (qOf N) : ℝ))) + (t : ℝ) ≤
      S.C * ((2 : ℝ) ^ qOf N * Real.sqrt (2 ^ (k + 1))) := by
    have := hwid
    push_cast at this
    linarith
  have hopsR : (t : ℝ) + (cs.opCount : ℝ) ≤ S.C * (((2 : ℝ) ^ qOf N) ^ 2 * 2 ^ (k + 1) /
      Real.logb 2 (2 + 2 ^ qOf N * 2 ^ (k + 1))) := by
    have := hops
    push_cast at this
    linarith
  have htcR : (wit.tofCount : ℝ) = 3217 * (2 * ((Circ.ofList (prep k)).tofCount : ℝ) +
      (cs.tofCount : ℝ) + 3) + 3216 * (2 * ((S.work (qOf N) : ℝ) + k + 4)) := by
    rw [htc]
    push_cast
    ring
  have hocR : (wit.circ.opCount : ℝ) = 3217 * (2 * ((prep k).length : ℝ) + (cs.opCount : ℝ)) +
      1608 * (8 * ((S.work (qOf N) : ℝ) + k + 4) + 50) + 17 := by
    rw [hoc]
    push_cast
    ring
  have hwidthR : (wit.width : ℝ) = (qOf N : ℝ) + ((S.work (qOf N) : ℝ) + (k + 2 + 3)) +
      ((t : ℝ) + (k + 4 + ((S.work (qOf N) : ℝ) + k + 4))) := by
    rw [hwidth]
    push_cast
    ring
  have hprepR : (wit.prepCount : ℝ) ≤ wit.width := by exact_mod_cast hprep
  have hgR : (wit.gateCount : ℝ) = wit.prepCount + wit.circ.opCount := by
    rw [GradedWitness.gateCount]
    push_cast
    ring
  have hT1R : ((Circ.ofList (prep k)).tofCount : ℝ) + 8 = 12 * (2 : ℝ) ^ k := by
    exact_mod_cast hT1
  have hO1R : ((prep k).length : ℝ) + 18 = 38 * (2 : ℝ) ^ k := by exact_mod_cast hO1
  have hPk : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hq1R : (1 : ℝ) ≤ qOf N := by exact_mod_cast hq1
  have hK : Kup S = 10 ^ 7 * (aConst ^ 2 * S.C) := rfl
  have hLpos : 0 < Real.logb 2 (2 + N * p) := by
    have : (0 : ℝ) ≤ N * p := by positivity
    exact Real.logb_pos (by norm_num) (by linarith)
  have hM0 : 0 ≤ (N : ℝ) ^ 2 * p / Real.logb 2 (2 + N * p) :=
    div_nonneg (by positivity) hLpos.le
  have hns : 0 ≤ (N : ℝ) * Real.sqrt p := by positivity
  have hu1 : 1 ≤ aConst * S.C := one_le_mul_of_one_le_of_one_le ha1 hC1
  have haa : aConst ≤ aConst ^ 2 :=
    calc aConst = aConst * 1 := (mul_one _).symm
      _ ≤ aConst * aConst := mul_le_mul_of_nonneg_left ha1 (by linarith)
      _ = aConst ^ 2 := (sq _).symm
  have huv : aConst * S.C ≤ aConst ^ 2 * S.C :=
    mul_le_mul_of_nonneg_right haa (by linarith)
  have hW0 : (0 : ℝ) ≤ S.work (qOf N) := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hP1 := mul_nonneg (sub_nonneg.2 huv) hns
  have hP2 := mul_nonneg (sub_nonneg.2 (le_trans hu1 huv)) (by linarith : (0 : ℝ) ≤ p)
  have hP3 := mul_nonneg (by linarith : (0 : ℝ) ≤ aConst * S.C) (sub_nonneg.2 hZ)
  have hP4 := mul_nonneg (sub_nonneg.2 huv) hM0
  have hP5 := mul_nonneg (by linarith : (0 : ℝ) ≤ aConst * S.C) hns
  have hP6 := mul_nonneg (by linarith : (0 : ℝ) ≤ aConst ^ 2 * S.C) hM0
  -- opaque atoms
  generalize S.C * ((2 : ℝ) ^ qOf N * Real.sqrt (2 ^ (k + 1))) = X at hX1 hXN htof hwR
  generalize S.C * (((2 : ℝ) ^ qOf N) ^ 2 * 2 ^ (k + 1) /
    Real.logb 2 (2 + 2 ^ qOf N * 2 ^ (k + 1))) = Y at hYM hopsR
  refine ⟨hel, ?_, ?_, ?_⟩
  · rw [hK, htcR]
    linarith
  · rw [hK, hwidthR]
    linarith
  · rw [hK, hgR, hocR]
    linarith

/-- **The integer-precision upper bounds of Theorem 2.1, conditional on the fixed-accuracy
selection interface** (`ProgScheme`, equivalently `FixedAccuracyStatement`): for every `N ≥ 2`,
`p ≥ 1` and unitary `U` there is one elementary circuit with diamond error at most `2^{−p}` whose
Toffoli count, width and number of elementary operations obey the bounds of Eqs. (5)–(7), with the
constant `Kup S`. -/
theorem upper_of_scheme (S : ProgScheme) : UpperStatement := by
  refine ⟨Kup S, Kup_pos S, fun N hN p hp U hU => ?_⟩
  obtain ⟨wit, hel, hc⟩ := exists_witness S p hU
  exact ⟨wit, simBounds_of_costs S hN hp wit hel hc⟩

/-- **The circuit returned in Theorem 2.2, conditional on the fixed-accuracy selection
interface**: for `N ≥ 2`, `p ≥ 1` and every `N × N` matrix `M` within `ρ = 2^{−p−6}` of a unitary `U₀`, there exists one
elementary circuit with the bounds of Eqs. (5)–(7) whose channel is within `2^{−p}` of every
unitary `U` with `‖M − U‖ ≤ ρ`. This is a conditional existence statement: the circuit uses the
chosen realisations `chainProg`; it does not describe a run of an independent compiler. -/
theorem compilerOutput_of_scheme (S : ProgScheme) : CompilerOutputStatement := by
  refine ⟨Kup S, Kup_pos S, fun N hN p hp M U₀ hU₀ hM₀ => ?_⟩
  obtain ⟨wit, hel, hc, hall⟩ := exists_witness_near S p hU₀ hM₀
  exact ⟨wit, simBounds_of_costs S hN hp wit hel hc, hall⟩

/-- **The circuit of Theorem 2.2, conditional on `FixedAccuracyStatement`**:
For `N ≥ 2`, `p ≥ 1` and `M` within `2^{−p−6}` of a unitary, `CompilerOutputStatement` gives
one circuit with simultaneous bounds and error at most `2^{−p}` for every compatible unitary.
The algorithm and its expected bit cost are separate results. -/
theorem compilerOutput_of_fixedAccuracy (h : FixedAccuracyStatement) : CompilerOutputStatement := by
  obtain ⟨S⟩ := scheme_of_fixedAccuracy h
  exact compilerOutput_of_scheme S

/-- **Upper bounds for unitary targets with `N ≥ 2` and `p ≥ 1`**:
`FixedAccuracyStatement → UpperStatement`. -/
theorem upper_of_fixedAccuracy (h : FixedAccuracyStatement) : UpperStatement := by
  obtain ⟨S⟩ := scheme_of_fixedAccuracy h
  exact upper_of_scheme S

/-- **Upper bounds for unitary targets with `N ≥ 2` and `0 < ε ≤ 1/2`, conditional on `FixedAccuracyStatement`.** -/
theorem upperReal_of_fixedAccuracy (h : FixedAccuracyStatement) : UpperStatementReal :=
  upperReal_of_upper (upper_of_fixedAccuracy h)

/-- `FixedAccuracyStatement` implies `UpperStatementCliffordT` (`NoToffoli`). For `ElemCT` see `Graded.upperStatementCliffordTElem`. -/
theorem cliffordT_of_fixedAccuracy (h : FixedAccuracyStatement) : UpperStatementCliffordT :=
  cliffordT_of_upperReal (upperReal_of_fixedAccuracy h)

end Upper

end Graded
