import GradedSynthesis.Sec11.Uni.Main
import GradedSynthesis.Sec11.Uni.Size

/-!
# Theorem 2.2: the programs of the circuit for an approximate input

This variant of the proof of Theorem 2.2 (Section 9) uses a fixed selector and a zero-matrix
terminal target.
The sampled compiler in `Compile/Run.lean` uses a dyadic initial scale and the full residual.
The description of the construction with a cubic amplification step uses a dyadic initial scale
and half the residual.

The input of the compiler is an
`N × N` matrix `M` with `‖M − U₀‖ ≤ ρ₀` for some unitary `U₀`; the compiler never sees a unitary.
It pads `M` by the identity (`padU`), scales it to the contraction `X₀ = (1 − ρ₀) M̄`, compiles a
program for `X₀` and for the residuals `X_{q+1} = 2 (X_q − B_q / c)` of the *actual* blocks
(Eq. (31) for `R_q = c X_q`), and assembles the selection of these `P` programs (Section 9.2)
and the `k` cubic amplification rounds. The circuit is therefore determined by `M` (and by
the programs); **one circuit serves every unitary `U` with `‖M − U‖ ≤ ρ₀`**:

`‖F − (c/2) Ū‖ ≤ ‖F − (c/2) X₀‖ + (c/2) ‖X₀ − Ū‖ ≤ (c/2) (2^{−P} + 2 ρ₀)`,

because `‖M̄ − Ū‖ ≤ ‖M − U‖ ≤ ρ₀` (the padding is an isometric conjugation), and the amplifier
turns this into the diamond bound `ε₀` (`amp_close`, `endpoint_transfer`).

* `rho0 k ε₀ = ε₀ 16^{−k} / 4` and `P = ⌈log₂(2/ε₀)⌉ + 4k` depend only on `ε₀` and `k`;
* **`compile_construction`**: for every fixed-accuracy compiler `F` (in particular the programs
  of any selector of samples passing the root test, `Count.selInterface`), every `N ≥ 2` and
  every `M` within `ρ₀` of a unitary, there is one circuit with worst-record non-Clifford count
  and width at most `Cfix F ε₀ · N` whose full-output channel is `ε₀`-close to the ideal clean
  output of **every** unitary `U` with `‖M − U‖ ≤ ρ₀`.

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

open Layout

/-- **The input radius** of the fixed-error compiler: `ρ₀ = ε₀ 16^{−k} / 4`. -/
noncomputable def rho0 (k : ℕ) (ε₀ : ℝ) : ℝ := ε₀ * (1 / 16) ^ k / 4

lemma rho0_pos (k : ℕ) {ε₀ : ℝ} (h : 0 < ε₀) : 0 < rho0 k ε₀ := by unfold rho0; positivity

/-- **The constant of the fixed-error construction** (`T, W ≤ Cfix F ε₀ · N`). -/
noncomputable def Cfix (F : FixedAccuracyCompiler) (ε₀ : ℝ) : ℝ :=
  Cunif F * (Real.sqrt (ell (ε₀ / 2)) + ell (ε₀ / 2))

lemma Cfix_pos (F : FixedAccuracyCompiler) {ε₀ : ℝ} (h0 : 0 < ε₀) (h1 : ε₀ ≤ 1 / 2) :
    0 < Cfix F ε₀ := by
  unfold Cfix
  have := Params.one_le_ell (ε := ε₀ / 2) (by positivity) (by linarith)
  have := Cunif_pos F
  positivity

/-- The padding is an isometric conjugation: `‖M̄ − Ū‖ ≤ ‖M − U‖`. -/
lemma norm_padU_sub_le {N k : ℕ} (hN : N ≤ 2 ^ k) (M U : Matrix (Fin N) (Fin N) ℂ) :
    ‖padU k M - padU k U‖ ≤ ‖M - U‖ := by
  have e : padU k M - padU k U = Pad N k * (M - U) * (Pad N k)ᴴ := by
    unfold padU
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [e]
  have hP : ‖Pad N k‖ ≤ 1 := l2_opNorm_le_one_of_isometry (Pad_isometry hN)
  have hPh : ‖(Pad N k)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hP
  calc ‖Pad N k * (M - U) * (Pad N k)ᴴ‖ ≤ ‖Pad N k * (M - U)‖ * ‖(Pad N k)ᴴ‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Pad N k‖ * ‖M - U‖) * 1 := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖M - U‖) * 1 := by gcongr
    _ = ‖M - U‖ := by ring

/-- The scaled padded input `X₀ = (1 − ρ) M̄`. -/
noncomputable def Xin {N : ℕ} (k : ℕ) (ρ : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) : Op (Fin k) :=
  (((1 - ρ : ℝ)) : ℂ) • padU k M

/-- **The scaled input is a contraction**, and within `2ρ` of every padded unitary within `ρ`
of `M`. -/
lemma Xin_facts {N k : ℕ} (hN : N ≤ 2 ^ k) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {M : Matrix (Fin N) (Fin N) ℂ} :
    (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ ρ → ‖Xin k ρ M‖ ≤ 1) ∧
    (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ ρ → ‖Xin k ρ M - padU k U‖ ≤ 2 * ρ) := by
  have hc : ‖(((1 - ρ : ℝ)) : ℂ)‖ = 1 - ρ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have key : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ ρ →
      ‖padU k M - padU k U‖ ≤ ρ ∧ ‖padU k U‖ ≤ 1 := by
    intro U hU hMU
    exact ⟨(norm_padU_sub_le hN M U).trans hMU,
      l2_opNorm_le_one_of_unitary (padU_mem_unitaryGroup hN hU)⟩
  refine ⟨fun U hU hMU => ?_, fun U hU hMU => ?_⟩
  · obtain ⟨h1, h2⟩ := key U hU hMU
    have hM : ‖padU k M‖ ≤ 1 + ρ := by
      calc ‖padU k M‖ = ‖(padU k M - padU k U) + padU k U‖ := by rw [sub_add_cancel]
        _ ≤ ‖padU k M - padU k U‖ + ‖padU k U‖ := norm_add_le _ _
        _ ≤ ρ + 1 := add_le_add h1 h2
        _ = 1 + ρ := by ring
    unfold Xin
    rw [norm_smul, hc]
    calc (1 - ρ) * ‖padU k M‖ ≤ (1 - ρ) * (1 + ρ) := by
          exact mul_le_mul_of_nonneg_left hM (by linarith)
      _ ≤ 1 := by nlinarith
  · obtain ⟨h1, h2⟩ := key U hU hMU
    have e : Xin k ρ M - padU k U =
        (((1 - ρ : ℝ)) : ℂ) • (padU k M - padU k U) - ((ρ : ℝ) : ℂ) • padU k U := by
      unfold Xin
      rw [smul_sub]
      have : (((1 - ρ : ℝ)) : ℂ) • padU k U = padU k U - ((ρ : ℝ) : ℂ) • padU k U := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [this]
      abel
    rw [e]
    have hr : ‖((ρ : ℝ) : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ0]
    calc ‖(((1 - ρ : ℝ)) : ℂ) • (padU k M - padU k U) - ((ρ : ℝ) : ℂ) • padU k U‖
        ≤ ‖(((1 - ρ : ℝ)) : ℂ) • (padU k M - padU k U)‖ + ‖((ρ : ℝ) : ℂ) • padU k U‖ :=
          norm_sub_le _ _
      _ = (1 - ρ) * ‖padU k M - padU k U‖ + ρ * ‖padU k U‖ := by
          rw [norm_smul, norm_smul, hc, hr]
      _ ≤ (1 - ρ) * ρ + ρ * 1 := by
          gcongr
      _ ≤ 2 * ρ := by nlinarith

/-- **Proposition 7.6 with descriptions** for a fixed-accuracy compiler: family circuits of its
programs with the bounds of `family` and descriptions (`Desc/Lang.lean`) of size
`Cd · d⁴ · 2^L` (`d = 2^q` the data dimension, `L` the label width). -/
def FixedAccuracyCompiler.FamilyDesc (F : FixedAccuracyCompiler) (Cd : ℝ) : Prop :=
  ∀ (D : Type) [Fintype D] [DecidableEq D], F.q₀ ≤ Fintype.card D →
    ∀ (L : ℕ) (tgt : Bits (Fin L) → Matrix (Bits D) (Bits D) ℂ), (∀ x, ‖tgt x‖ ≤ 1) →
    ∃ (t : ℕ) (cf ca : Circ ((Fin L ⊕ (D ⊕ Fin (F.work (Fintype.card D)))) ⊕ Fin t)),
      Implements cf (cleanEmb (Fin L ⊕ (D ⊕ Fin (F.work (Fintype.card D)))) (Fin t))
        (selectOp fun x => F.prog D (tgt x)) ∧
      Implements ca (cleanEmb (Fin L ⊕ (D ⊕ Fin (F.work (Fintype.card D)))) (Fin t))
        (selectOp fun x => F.prog D (tgt x))ᴴ ∧
      (cf.tcount : ℝ) ≤ F.C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
      (ca.tcount : ℝ) ≤ F.C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
      (Fintype.card ((Fin L ⊕ (D ⊕ Fin (F.work (Fintype.card D)))) ⊕ Fin t) : ℝ) ≤
        F.C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
      Nonempty (Describes cf (Cd * (2 ^ Fintype.card D) ^ 4 * 2 ^ L)) ∧
      Nonempty (Describes ca (Cd * (2 ^ Fintype.card D) ^ 4 * 2 ^ L))

/-- The number of coins of the fixed-error construction. -/
noncomputable def Pof (F : FixedAccuracyCompiler) (ε₀ : ℝ) : ℕ := ⌈ell (ε₀ / 2)⌉₊ + 4 * F.k

/-- The label width of the fixed-error construction. -/
noncomputable def Lof (F : FixedAccuracyCompiler) (ε₀ : ℝ) : ℕ := Nat.clog 2 (Pof F ε₀ + 1)

/-- **The description constant of the fixed-error construction.** -/
noncomputable def Cdesc (F : FixedAccuracyCompiler) (ε₀ Cd : ℝ) : ℝ :=
  3 ^ F.k * (Cd * (2 + 2 ^ F.q₀) ^ 4 * (2 * Pof F ε₀) +
    (2 * Pof F ε₀ + 2 * (2 * (3 * Pof F ε₀ + 1) + 2 * Lof F ε₀ * (Pof F ε₀ + 1)) +
      4 * Pof F ε₀ + 7 : ℕ) +
    4 * max F.C₀ 1 * (2 + 2 ^ F.q₀) * Real.sqrt (ell (ε₀ / 2)))

set_option maxHeartbeats 2000000 in
/-- **The fixed-error construction from an approximate input** (Theorem 2.2; its proof in
Section 9). For every fixed-accuracy compiler `F`, every `N ≥ 2` and every `M` within
`ρ₀ = rho0 F.k ε₀` of a unitary, the circuit assembled from the residual programs of the scaled
padded input `X₀ = (1 − ρ₀) M̄` has worst-record non-Clifford count and width at most
`Cfix F ε₀ · N`, and its full-output channel is `ε₀`-close to the ideal clean output of **every**
unitary `U` with `‖M − U‖ ≤ ρ₀`. -/
theorem compile_construction (F : FixedAccuracyCompiler) {Cd : ℝ} (hFD : F.FamilyDesc Cd)
    {ε₀ : ℝ} (hε0 : 0 < ε₀)
    (hε : ε₀ ≤ 1 / 2) {N : ℕ} (hN : 2 ≤ N) (M : Matrix (Fin N) (Fin N) ℂ)
    (hM : ∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ rho0 F.k ε₀) :
    ∃ (n : ℕ) (A T : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype T)
      (_ : DecidableEq T) (circ : Circ ((Fin n ⊕ A) ⊕ T)) (V : Op (Fin n ⊕ A)),
      N ≤ 2 ^ n ∧ Implements circ (cleanEmb (Fin n ⊕ A) T) V ∧
      (circ.tcount : ℝ) ≤ Cfix F ε₀ * N ∧
      (Fintype.card ((Fin n ⊕ A) ⊕ T) : ℝ) ≤ Cfix F ε₀ * N ∧
      Nonempty (Describes circ (Cdesc F ε₀ Cd * N ^ 4)) ∧
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ rho0 F.k ε₀ →
        DiamondLE (V * dataEmb N n A) (dataEmb N n A * U) ε₀ := by
  obtain ⟨hNk, hkN, -⟩ := Params.clog_facts hN
  set ε := ε₀ / 2 with hεdef
  have hε0' : 0 < ε := by positivity
  have hε' : ε ≤ 1 / 2 := by linarith
  have hℓ1 : 1 ≤ ell ε := Params.one_le_ell hε0' hε'
  have hk1 := F.one_le_k
  set ρ := rho0 F.k ε₀ with hρdef
  have hρ0 : 0 ≤ ρ := (rho0_pos F.k hε0).le
  have hρ1 : ρ ≤ 1 := by
    rw [hρdef, rho0]
    have : (1 / 16 : ℝ) ^ F.k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : ε₀ * (1 / 16 : ℝ) ^ F.k ≤ 1 / 2 := by nlinarith
    linarith
  -- data qubits: `d = 2^q ≥ max(N, d₀)`
  set q := max (Nat.clog 2 N) F.q₀ with hq
  have hNq : N ≤ 2 ^ q := hNk.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hq₀ : F.q₀ ≤ Fintype.card (Fin q) := by rw [Fintype.card_fin]; exact le_max_right _ _
  have h2q : 2 ^ q ≤ 2 * N + 2 ^ F.q₀ := by
    have hg : 0 < 2 ^ F.q₀ := pow_pos (by norm_num) _
    rcases le_total (Nat.clog 2 N) F.q₀ with h | h
    · rw [hq, max_eq_right h]; omega
    · rw [hq, max_eq_left h]; omega
  -- coins and labels: `P = ⌈log₂(2/ε₀)⌉ + 4k`, `L = ⌈log₂ (P + 1)⌉`
  set ℓ := ell ε with hℓ
  set P := ⌈ℓ⌉₊ + 4 * F.k with hPdef
  have hceil : 0 < ⌈ℓ⌉₊ := Nat.ceil_pos.2 (by linarith)
  have hP2 : 2 ≤ P := by omega
  have hP1 : 1 ≤ P := by omega
  obtain ⟨hPL, hLP⟩ := Params.label_facts hP1
  set L := Nat.clog 2 (P + 1) with hLdef
  -- the input of the compiler: the scaled padded matrix
  set a := F.work (Fintype.card (Fin q)) with ha
  obtain ⟨U₀, hU₀, hMU₀⟩ := hM
  obtain ⟨hXs1', hXsU⟩ := Xin_facts (k := q) hNq hρ0 hρ1 (M := M)
  set Xs := Xin q ρ M with hXsdef
  have hXs1 : ‖Xs‖ ≤ 1 := hXs1' U₀ hU₀ hMU₀
  set c := cAmp F.k with hcdef
  have hc : 0 < c := cAmp_pos F.k
  have hprog : ∀ X : Op (Fin q), ‖X‖ ≤ 1 →
      ‖blk (F.prog (Fin q)) X - ((c : ℝ) : ℂ) • X‖ ≤ c / 4 :=
    fun X hX => F.prog_close (Fin q) hq₀ X hX
  -- Proposition 7.6: coherent selection of the residual programs of the input
  obtain ⟨t, cf, ca, hcf, hca, htf, hta, hw, ⟨hdf⟩, ⟨hda⟩⟩ :=
    hFD (Fin q) hq₀ L (tgt (F.prog (Fin q)) c Xs P L)
      (fun x => norm_tgt_le hc hprog hXs1 x)
  have hV' := implements_cV (k := q) (P := P) (t := t) (a := a) hcf
  have hVA' := implements_cVA (k := q) (P := P) (t := t) (a := a) hcf hca
  obtain ⟨V₀, hV₀⟩ : ∃ V : Op (Pers q P a),
      V = Hc * selectOp (Ms (F.prog (Fin q)) c Xs P L) * Hc := ⟨_, rfl⟩
  have hV : Implements (cV (P := P) cf : Circ (G q P L t a)) Eg V₀ := by rw [hV₀]; exact hV'
  have hVA : Implements (cV (P := P) ca : Circ (G q P L t a)) Eg V₀ᴴ := by rw [hV₀]; exact hVA'
  have hV₀u : V₀ ∈ Matrix.unitaryGroup _ ℂ := hV.mem_unitaryGroup Eg_isometry
  have hAmp := (implements_ampC hP2 hV hVA F.k).1
  have hAu : Vn V₀ F.k ∈ Matrix.unitaryGroup _ ℂ := Vn_mem_unitaryGroup hV₀u F.k
  -- the block of the selection is close to `(c/2) X₀`
  have h0s : ‖Bn V₀ 0 - ((c / 2 : ℝ) : ℂ) • Xs‖ ≤ c / 2 * (1 / 2) ^ P := by
    show ‖Jdᴴ * V₀ * Jd - ((c / 2 : ℝ) : ℂ) • Xs‖ ≤ c / 2 * (1 / 2) ^ P
    rw [hV₀, block_V]
    exact block_close hc hprog hXs1 hP1 hPL
  have hc2 : c / 2 ≤ 1 := by
    rw [hcdef]
    unfold cAmp
    have := Real.sin_le_one (Real.pi / (2 * 3 ^ F.k))
    linarith
  have hhalf : (1 / 2 : ℝ) ^ P ≤ ε * (1 / 16) ^ F.k := by
    rw [hPdef, pow_add, pow_mul]
    have h1 := Params.half_pow_le hε0' (Nat.le_ceil ℓ)
    have e : ((1 / 2 : ℝ) ^ 4) ^ F.k = (1 / 16) ^ F.k := by norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h15 : (15 : ℝ) ^ (F.k - 1) * (1 / 16) ^ F.k ≤ 1 / 16 := by
    obtain ⟨m, hm⟩ : ∃ m, F.k = m + 1 := ⟨F.k - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]
    have e : (15 : ℝ) ^ m * ((1 / 16) ^ m * (1 / 16)) = (15 / 16) ^ m * (1 / 16) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    rw [e]
    have : (15 / 16 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  -- the error budget for every admissible unitary
  set η := c / 2 * ((1 / 2) ^ P + 2 * ρ) with hηdef
  have hη : (15 : ℝ) ^ (F.k - 1) * η ≤ ε₀ / 16 := by
    have h2ρ : 2 * ρ = ε * (1 / 16) ^ F.k := by rw [hρdef, rho0, hεdef]; ring
    have hc0 : 0 ≤ c / 2 := by linarith
    have hsum : (1 / 2 : ℝ) ^ P + 2 * ρ ≤ 2 * (ε * (1 / 16) ^ F.k) := by rw [h2ρ]; linarith
    have h15' : (0 : ℝ) ≤ 15 ^ (F.k - 1) := by positivity
    calc (15 : ℝ) ^ (F.k - 1) * η = 15 ^ (F.k - 1) * (c / 2 * ((1 / 2) ^ P + 2 * ρ)) := rfl
      _ ≤ 15 ^ (F.k - 1) * (1 * (2 * (ε * (1 / 16) ^ F.k))) := by gcongr
      _ = ε₀ * (15 ^ (F.k - 1) * (1 / 16) ^ F.k) := by rw [hεdef]; ring
      _ ≤ ε₀ * (1 / 16) := by gcongr
      _ = ε₀ / 16 := by ring
  have he : (15 : ℝ) ^ (F.k - 1) * η ≤ 1 := by linarith
  -- the records of the relabelled circuit
  have himpl : Implements ((ampC hP2 cf ca F.k).1.map (Sum.map relabel id))
      (cleanEmb (Fin q ⊕ Anc P a) (Tmp P L t a)) (liftOp relabel (Vn V₀ F.k)) := by
    rw [cleanEmb_eq]
    exact hAmp.map wireCompat_relabel
  -- accuracy for every unitary within `ρ₀` of the input
  have hacc : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ ρ →
      DiamondLE (liftOp relabel (Vn V₀ F.k) * dataEmb N q (Anc P a))
        (dataEmb N q (Anc P a) * U) ε₀ := by
    intro U hU hMU
    have hUb : padU q U ∈ Matrix.unitaryGroup (Bits (Fin q)) ℂ := padU_mem_unitaryGroup hNq hU
    have h0 : ‖Bn V₀ 0 - ((c / 2 : ℝ) : ℂ) • padU q U‖ ≤ η := by
      have hd := hXsU U hU hMU
      have e : Bn V₀ 0 - ((c / 2 : ℝ) : ℂ) • padU q U =
          (Bn V₀ 0 - ((c / 2 : ℝ) : ℂ) • Xs) + ((c / 2 : ℝ) : ℂ) • (Xs - padU q U) := by
        rw [smul_sub]; abel
      rw [e]
      have hc2' : ‖((c / 2 : ℝ) : ℂ)‖ = c / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc ‖(Bn V₀ 0 - ((c / 2 : ℝ) : ℂ) • Xs) + ((c / 2 : ℝ) : ℂ) • (Xs - padU q U)‖
          ≤ ‖Bn V₀ 0 - ((c / 2 : ℝ) : ℂ) • Xs‖ + ‖((c / 2 : ℝ) : ℂ) • (Xs - padU q U)‖ :=
            norm_add_le _ _
        _ ≤ c / 2 * (1 / 2) ^ P + c / 2 * (2 * ρ) := by
            rw [norm_smul, hc2']
            gcongr
        _ = η := by rw [hηdef]; ring
    have hclose := amp_close F.one_le_k hV₀u hUb h0 he
    have hdiam := endpoint_transfer hNq hU hAu hclose
    exact hdiam.mono (by linarith)
  -- real-number bounds (as in `uniform_construction`, with `ε = ε₀ / 2`)
  have hsqrtℓ : 1 ≤ Real.sqrt ℓ := Real.one_le_sqrt.2 hℓ1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNL0 : 0 ≤ (N : ℝ) * Real.sqrt ℓ := mul_nonneg hN0 (Real.sqrt_nonneg _)
  have hS1 : 1 ≤ (N : ℝ) * Real.sqrt ℓ + ℓ := by linarith
  have hNLS : (N : ℝ) * Real.sqrt ℓ ≤ (N : ℝ) * Real.sqrt ℓ + ℓ := by linarith
  have hPℓ : (P : ℝ) ≤ (2 + 4 * (F.k : ℝ)) * ℓ := by
    have h1 : ((⌈ℓ⌉₊ : ℕ) : ℝ) < ℓ + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : (P : ℝ) = ⌈ℓ⌉₊ + 4 * F.k := by exact_mod_cast hPdef
    have h3 : (4 * F.k : ℝ) ≤ 4 * F.k * ℓ := le_mul_of_one_le_right (by positivity) hℓ1
    have h5 : (2 + 4 * (F.k : ℝ)) * ℓ = 2 * ℓ + 4 * F.k * ℓ := by ring
    linarith
  have hPS : (P : ℝ) ≤ (2 + 4 * (F.k : ℝ)) * ((N : ℝ) * Real.sqrt ℓ + ℓ) := by
    have : (2 + 4 * (F.k : ℝ)) * ℓ ≤ (2 + 4 * (F.k : ℝ)) * ((N : ℝ) * Real.sqrt ℓ + ℓ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hy1 : (1 : ℝ) ≤ 2 * (2 + 4 * (F.k : ℝ)) := by linarith
  have h2L : (2 : ℝ) ^ L ≤ (2 * (2 + 4 * (F.k : ℝ))) ^ 2 * ℓ := by
    have h1 : ((2 ^ L : ℕ) : ℝ) ≤ ((2 * P : ℕ) : ℝ) := by exact_mod_cast hLP
    push_cast at h1
    have h2 : (2 * (2 + 4 * (F.k : ℝ))) * ℓ ≤ (2 * (2 + 4 * (F.k : ℝ))) ^ 2 * ℓ := by
      have h := le_mul_of_one_le_left
        (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (2 + 4 * (F.k : ℝ))) (by linarith : (0 : ℝ) ≤ ℓ))
        hy1
      calc (2 * (2 + 4 * (F.k : ℝ))) * ℓ
          ≤ 2 * (2 + 4 * (F.k : ℝ)) * (2 * (2 + 4 * (F.k : ℝ)) * ℓ) := h
        _ = (2 * (2 + 4 * (F.k : ℝ))) ^ 2 * ℓ := by ring
    linarith
  have hsq : Real.sqrt (2 ^ L) ≤ 2 * (2 + 4 * (F.k : ℝ)) * Real.sqrt ℓ := by
    calc Real.sqrt (2 ^ L) ≤ Real.sqrt ((2 * (2 + 4 * (F.k : ℝ))) ^ 2 * ℓ) :=
          Real.sqrt_le_sqrt h2L
      _ = 2 * (2 + 4 * (F.k : ℝ)) * Real.sqrt ℓ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have h2qr : (2 : ℝ) ^ q ≤ (2 + 2 ^ F.q₀) * N := by
    have h1 : ((2 ^ q : ℕ) : ℝ) ≤ ((2 * N + 2 ^ F.q₀ : ℕ) : ℝ) := by exact_mod_cast h2q
    push_cast at h1
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have h2 : (2 : ℝ) ^ F.q₀ ≤ 2 ^ F.q₀ * N := le_mul_of_one_le_right (by positivity) hN1
    linarith
  have hX0 : (0 : ℝ) ≤ 2 ^ q * Real.sqrt (2 ^ L) := by positivity
  have hX : (2 : ℝ) ^ q * Real.sqrt (2 ^ L) ≤
      2 * (2 + 2 ^ F.q₀) * (2 + 4 * (F.k : ℝ)) * ((N : ℝ) * Real.sqrt ℓ) := by
    calc (2 : ℝ) ^ q * Real.sqrt (2 ^ L)
        ≤ ((2 + 2 ^ F.q₀) * N) * (2 * (2 + 4 * (F.k : ℝ)) * Real.sqrt ℓ) :=
          mul_le_mul h2qr hsq (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * (2 + 2 ^ F.q₀) * (2 + 4 * (F.k : ℝ)) * ((N : ℝ) * Real.sqrt ℓ) := by ring
  have hC1 : (1 : ℝ) ≤ max F.C₀ 1 := le_max_right _ _
  have har : (a : ℝ) ≤ max F.C₀ 1 * (2 + 2 ^ F.q₀) * ((N : ℝ) * Real.sqrt ℓ) := by
    have h1 : (a : ℝ) ≤ F.C₀ * 2 ^ q := by
      have h := F.work_le (Fintype.card (Fin q))
      have hcd : (2 : ℝ) ^ Fintype.card (Fin q) = 2 ^ q := by rw [Fintype.card_fin]
      rw [hcd] at h
      exact h
    have h2 : F.C₀ * (2 : ℝ) ^ q ≤ max F.C₀ 1 * ((2 + 2 ^ F.q₀) * N) :=
      mul_le_mul (le_max_left _ _) h2qr (by positivity) (by linarith)
    have hm : 0 ≤ max F.C₀ 1 * (2 + 2 ^ F.q₀) * (N : ℝ) :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) hN0
    have h3 : max F.C₀ 1 * ((2 + 2 ^ F.q₀) * N) ≤
        max F.C₀ 1 * (2 + 2 ^ F.q₀) * ((N : ℝ) * Real.sqrt ℓ) := by
      calc max F.C₀ 1 * ((2 + 2 ^ F.q₀) * N) = (max F.C₀ 1 * (2 + 2 ^ F.q₀) * N) * 1 := by ring
        _ ≤ (max F.C₀ 1 * (2 + 2 ^ F.q₀) * N) * Real.sqrt ℓ :=
            mul_le_mul_of_nonneg_left hsqrtℓ hm
        _ = max F.C₀ 1 * (2 + 2 ^ F.q₀) * ((N : ℝ) * Real.sqrt ℓ) := by ring
    linarith
  have hcard : (2 : ℝ) ^ Fintype.card (Fin q) = 2 ^ q := by rw [Fintype.card_fin]
  rw [hcard] at htf hta hw
  have hTf : (cf.tcount : ℝ) ≤ max F.C₀ 1 * (2 ^ q * Real.sqrt (2 ^ L)) :=
    htf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0)
  have hTa : (ca.tcount : ℝ) ≤ max F.C₀ 1 * (2 ^ q * Real.sqrt (2 ^ L)) :=
    hta.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0)
  have hW : ((L + (q + a) + t : ℕ) : ℝ) ≤ max F.C₀ 1 * (2 ^ q * Real.sqrt (2 ^ L)) := by
    have e : Fintype.card ((Fin L ⊕ (Fin q ⊕ Fin a)) ⊕ Fin t) = L + (q + a) + t := by
      simp only [Fintype.card_sum, Fintype.card_fin]
    rw [← e]
    exact hw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0)
  have hD1 : (1 : ℝ) ≤ 2 + 2 ^ F.q₀ := by
    have : (0 : ℝ) ≤ 2 ^ F.q₀ := by positivity
    linarith
  have hP1' : (1 : ℝ) ≤ 2 + 4 * (F.k : ℝ) := by linarith
  have hK3 : (1 : ℝ) ≤ 3 ^ F.k := one_le_pow₀ (by norm_num)
  obtain ⟨hcount, hwidth⟩ := count_arith hK3 hC1 hD1 hP1' hS1 hNLS hPS hX har hTf hTa
  have hCS : 31 * 3 ^ F.k * max F.C₀ 1 * (2 + 2 ^ F.q₀) * (2 + 4 * (F.k : ℝ)) *
      ((N : ℝ) * Real.sqrt ℓ + ℓ) = Cunif F * ((N : ℝ) * Real.sqrt ℓ + ℓ) := by
    unfold Cunif; ring
  -- `N √ℓ + ℓ ≤ (√ℓ + ℓ) N`
  have hfix : Cunif F * ((N : ℝ) * Real.sqrt ℓ + ℓ) ≤ Cfix F ε₀ * N := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have h1 : (N : ℝ) * Real.sqrt ℓ + ℓ ≤ (Real.sqrt ℓ + ℓ) * N := by
      have : ℓ ≤ ℓ * N := le_mul_of_one_le_right (by linarith) hN1
      nlinarith
    have hCu := (Cunif_pos F).le
    calc Cunif F * ((N : ℝ) * Real.sqrt ℓ + ℓ) ≤ Cunif F * ((Real.sqrt ℓ + ℓ) * N) :=
          mul_le_mul_of_nonneg_left h1 hCu
      _ = Cfix F ε₀ * N := by rw [Cfix, ← hεdef, ← hℓ]; ring
  refine ⟨q, Anc P a, Tmp P L t a, inferInstance, inferInstance, inferInstance, inferInstance,
    (ampC hP2 cf ca F.k).1.map (Sum.map relabel id), liftOp relabel (Vn V₀ F.k), hNq, himpl, ?_,
    ?_, ?_, hacc⟩
  · -- the worst-record non-Clifford count
    rw [Circ.tcount_map]
    have hM1 := tcount_cV (P := P) (k := q) (L := L) (t := t) (a := a) cf
    have hM2 := tcount_cV (P := P) (k := q) (L := L) (t := t) (a := a) ca
    have hR := tcount_cR (k := q) (L := L) (t := t) (a := a) hP2
    obtain ⟨hT, -⟩ := tcount_ampC hP2 cf ca (2 * (6 * P + 2) + cf.tcount + ca.tcount)
      (by omega) (by omega) F.k
    have h1 : 2 * (6 * P + 2) + cf.tcount + ca.tcount + (cR q P L t a hP2).tcount ≤
        16 * P + 7 + cf.tcount + ca.tcount + 4 * a := by omega
    have hTn : (ampC hP2 cf ca F.k).1.tcount ≤
        3 ^ F.k * (16 * P + 7 + cf.tcount + ca.tcount + 4 * a) :=
      (Nat.le_add_right _ _).trans (hT.trans (mul_le_mul_left' h1 _))
    have hTr : (((ampC hP2 cf ca F.k).1.tcount : ℕ) : ℝ) ≤
        (3 : ℝ) ^ F.k * (16 * P + 7 + cf.tcount + ca.tcount + 4 * a) := by
      exact_mod_cast hTn
    exact (hTr.trans (hcount.trans_eq hCS)).trans hfix
  · -- the width
    have e : Fintype.card ((Fin q ⊕ Anc P a) ⊕ Tmp P L t a) =
        (L + (q + a) + t) + (P + (P + 1) + (P - 1 + a)) := by
      simp only [Anc, Tmp, Fintype.card_sum, Fintype.card_fin]
      omega
    have hle : Fintype.card ((Fin q ⊕ Anc P a) ⊕ Tmp P L t a) ≤
        (L + (q + a) + t) + 3 * P + 1 + a := by
      rw [e]; omega
    have hler : ((Fintype.card ((Fin q ⊕ Anc P a) ⊕ Tmp P L t a) : ℕ) : ℝ) ≤
        ((L + (q + a) + t : ℕ) : ℝ) + 3 * P + 1 + a := by
      exact_mod_cast hle
    exact (hler.trans ((hwidth _ hW).trans_eq hCS)).trans hfix
  · -- the description
    have e4 : Cd * ((2 : ℝ) ^ Fintype.card (Fin q)) ^ 4 * 2 ^ L = Cd * (2 ^ q) ^ 4 * 2 ^ L := by
      rw [Fintype.card_fin]
    obtain ⟨hD1, -⟩ := describes_ampC hP2 (hdf.mono (le_of_eq e4)) (hda.mono (le_of_eq e4)) F.k
    refine ⟨(hD1.map _).mono ?_⟩
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hN4 : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
      have := pow_le_pow_right₀ hN1 (show 1 ≤ 4 by norm_num); simpa using this
    have hX0 : (0 : ℝ) < (2 ^ q) ^ 4 * 2 ^ L := by positivity
    have hCd : 0 ≤ Cd := by
      have h0 := (hdf.mono (le_of_eq e4)).nonneg
      by_contra hneg
      push_neg at hneg
      have : Cd * (2 ^ q) ^ 4 * 2 ^ L < 0 := by
        rw [mul_assoc]; exact mul_neg_of_neg_of_pos hneg hX0
      linarith
    have hq4 : ((2 : ℝ) ^ q) ^ 4 ≤ ((2 + 2 ^ F.q₀) * N) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h2qr 4
    have hL2 : (2 : ℝ) ^ L ≤ 2 * P := by
      have h1 : ((2 ^ L : ℕ) : ℝ) ≤ ((2 * P : ℕ) : ℝ) := by exact_mod_cast hLP
      push_cast at h1; exact h1
    have hPd : Pof F ε₀ = P := rfl
    have hLd : Lof F ε₀ = L := rfl
    have hg : (gadSz P L a : ℝ) ≤
        (2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * P + 7 : ℕ) + 4 * (a : ℝ) := by
      unfold gadSz
      have : 2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * (P - 1 + a) + 7 ≤
          (2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * P + 7) + 4 * a := by omega
      exact_mod_cast this
    have ha4 : (a : ℝ) ≤ max F.C₀ 1 * (2 + 2 ^ F.q₀) * Real.sqrt ℓ * (N : ℝ) ^ 4 := by
      have h1 := har
      have h2 : (N : ℝ) * Real.sqrt ℓ ≤ Real.sqrt ℓ * (N : ℝ) ^ 4 := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hN4 (Real.sqrt_nonneg _)
      have h3 : (0 : ℝ) ≤ max F.C₀ 1 * (2 + 2 ^ F.q₀) := by
        have : (0 : ℝ) ≤ 2 ^ F.q₀ := by positivity
        have : (1 : ℝ) ≤ max F.C₀ 1 := le_max_right _ _
        positivity
      calc (a : ℝ) ≤ max F.C₀ 1 * (2 + 2 ^ F.q₀) * ((N : ℝ) * Real.sqrt ℓ) := h1
        _ ≤ max F.C₀ 1 * (2 + 2 ^ F.q₀) * (Real.sqrt ℓ * (N : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left h2 h3
        _ = _ := by ring
    have hs1 : Cd * (2 ^ q) ^ 4 * 2 ^ L ≤ Cd * (2 + 2 ^ F.q₀) ^ 4 * (2 * P) * (N : ℝ) ^ 4 := by
      have h1 : Cd * (2 ^ q) ^ 4 * 2 ^ L ≤ Cd * ((2 + 2 ^ F.q₀) * N) ^ 4 * (2 * P) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hq4 hCd) hL2 (by positivity)
        positivity
      have e : Cd * ((2 + 2 ^ F.q₀) * (N : ℝ)) ^ 4 * (2 * P) =
          Cd * (2 + 2 ^ F.q₀) ^ 4 * (2 * P) * (N : ℝ) ^ 4 := by ring
      linarith
    have hG : (((2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * P + 7 : ℕ)) : ℝ) ≤
        ((2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * P + 7 : ℕ) : ℝ) * (N : ℝ) ^ 4 :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (hN1.trans hN4)
    unfold Cdesc
    rw [hPd, hLd]
    have hk3 : (0 : ℝ) ≤ 3 ^ F.k := by positivity
    have hsum : Cd * (2 ^ q) ^ 4 * 2 ^ L + gadSz P L a ≤
        (Cd * (2 + 2 ^ F.q₀) ^ 4 * (2 * P) +
          ((2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * P + 7 : ℕ) : ℝ) +
          4 * max F.C₀ 1 * (2 + 2 ^ F.q₀) * Real.sqrt ℓ) * (N : ℝ) ^ 4 := by
      have e : (Cd * (2 + 2 ^ F.q₀) ^ 4 * (2 * P) +
          ((2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * P + 7 : ℕ) : ℝ) +
          4 * max F.C₀ 1 * (2 + 2 ^ F.q₀) * Real.sqrt ℓ) * (N : ℝ) ^ 4 =
          Cd * (2 + 2 ^ F.q₀) ^ 4 * (2 * P) * (N : ℝ) ^ 4 +
          ((2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * P + 7 : ℕ) : ℝ) * (N : ℝ) ^ 4 +
          4 * (max F.C₀ 1 * (2 + 2 ^ F.q₀) * Real.sqrt ℓ * (N : ℝ) ^ 4) := by ring
      rw [e]
      linarith only [hs1, hg, hG, ha4]
    have := mul_le_mul_of_nonneg_left hsum hk3
    linarith only [this]

end Graded
