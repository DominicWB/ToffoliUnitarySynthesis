import GradedSynthesis.Compile.Endgame

/-!
# Theorem 2.2: the assembly of the fixed-error circuit from its family circuits

The last step of the proof of Theorem 2.2 (Section 9), separated from the choice of the
programs: from forward and adjoint family circuits for a label selection `W` of programs on
`q` data qubits, whose coin selection has clean block within `(c/2) 2^{−P}` of `(c/2) X₀`, and an
input `X₀` within `δ ≤ (ε₀/2) 16^{−k}` of every padded unitary within `ρ` of `M`:

* **`assemble_fixed`**: the relabelled amplified circuit implements the **explicit** logical
  unitary `liftOp relabel (Vn V₀ k)`, `V₀ = Hc · select(W ∘ coins) · Hc` (Section 9.2), with
  worst-record non-Clifford count and width at most `CfixG · N`, a description of size at most
  `CdescG · N⁴`, and full-output channel `ε₀`-close to the ideal clean output of every unitary
  `U` with `‖M − U‖ ≤ ρ`.

`Compile.compile_construction` is the same assembly for the programs of a fixed-accuracy
compiler (a function of the target); `Compile/Run.lean` uses this one for the programs of one
run of the compiler (a sequence of stages).

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

open Layout

/-- The count constant of the assembly (`Cunif` for explicit `k, C₀, q₀`). -/
noncomputable def CunifG (kk : ℕ) (C₀ : ℝ) (q₀ : ℕ) : ℝ :=
  31 * 3 ^ kk * max C₀ 1 * (2 + 2 ^ q₀) * (2 + 4 * (kk : ℝ))

lemma CunifG_pos (kk : ℕ) (C₀ : ℝ) (q₀ : ℕ) : 0 < CunifG kk C₀ q₀ := by
  unfold CunifG
  have : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
  positivity

/-- **The count constant of the fixed-error circuit**: `T, W ≤ CfixG · N`. -/
noncomputable def CfixG (kk : ℕ) (C₀ : ℝ) (q₀ : ℕ) (ε₀ : ℝ) : ℝ :=
  CunifG kk C₀ q₀ * (Real.sqrt (ell (ε₀ / 2)) + ell (ε₀ / 2))

lemma CfixG_pos (kk : ℕ) (C₀ : ℝ) (q₀ : ℕ) {ε₀ : ℝ} (h0 : 0 < ε₀) (h1 : ε₀ ≤ 1 / 2) :
    0 < CfixG kk C₀ q₀ ε₀ := by
  unfold CfixG
  have := Params.one_le_ell (ε := ε₀ / 2) (by positivity) (by linarith)
  have := CunifG_pos kk C₀ q₀
  positivity

/-- The number of coins. -/
noncomputable def PofG (kk : ℕ) (ε₀ : ℝ) : ℕ := ⌈ell (ε₀ / 2)⌉₊ + 4 * kk

/-- The label width. -/
noncomputable def LofG (kk : ℕ) (ε₀ : ℝ) : ℕ := Nat.clog 2 (PofG kk ε₀ + 1)

/-- **The description constant of the fixed-error circuit**: size at most `CdescG · N⁴`. -/
noncomputable def CdescG (kk : ℕ) (C₀ Cd : ℝ) (q₀ : ℕ) (ε₀ : ℝ) : ℝ :=
  3 ^ kk * (Cd * (2 + 2 ^ q₀) ^ 4 * (2 * PofG kk ε₀) +
    (2 * PofG kk ε₀ + 2 * (2 * (3 * PofG kk ε₀ + 1) + 2 * LofG kk ε₀ * (PofG kk ε₀ + 1)) +
      4 * PofG kk ε₀ + 7 : ℕ) +
    4 * max C₀ 1 * (2 + 2 ^ q₀) * Real.sqrt (ell (ε₀ / 2)))

set_option maxHeartbeats 2000000 in
/-- **The assembly of the fixed-error circuit, explicit** (Theorem 2.2; its proof in Section 9):
the circuit is `(ampC hP2 cf ca k).1` relabelled, the `k`-fold cubic amplification of
the combination circuits of the two family circuits; its logical unitary is the `k`-fold
amplification of `Hc · select(W ∘ coins) · Hc`, relabelled. -/
theorem assemble_fixedC {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) {kk : ℕ} (hk1 : 1 ≤ kk)
    {C₀ Cd : ℝ} {q₀ N q a P L t : ℕ} (hN : 2 ≤ N) (hNq : N ≤ 2 ^ q)
    (h2q : 2 ^ q ≤ 2 * N + 2 ^ q₀) (har0 : (a : ℝ) ≤ C₀ * 2 ^ q)
    (hPdef : P = ⌈ell (ε₀ / 2)⌉₊ + 4 * kk) (hP2 : 2 ≤ P) (hLdef : L = Nat.clog 2 (P + 1))
    {W : Bits (Fin L) → Op (Q q a)} {cf ca : Circ ((Fin L ⊕ Q q a) ⊕ Fin t)}
    (hcf : Implements cf (cleanEmb (Fin L ⊕ Q q a) (Fin t)) (selectOp W))
    (hca : Implements ca (cleanEmb (Fin L ⊕ Q q a) (Fin t)) (selectOp W)ᴴ)
    (htf : (cf.tcount : ℝ) ≤ C₀ * (2 ^ q * Real.sqrt (2 ^ L)))
    (hta : (ca.tcount : ℝ) ≤ C₀ * (2 ^ q * Real.sqrt (2 ^ L)))
    (hw : (Fintype.card ((Fin L ⊕ (Fin q ⊕ Fin a)) ⊕ Fin t) : ℝ) ≤
      C₀ * (2 ^ q * Real.sqrt (2 ^ L)))
    (hdf : Describes cf (Cd * (2 ^ q) ^ 4 * 2 ^ L)) (hda : Describes ca (Cd * (2 ^ q) ^ 4 * 2 ^ L))
    {ρ δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε₀ / 2 * (1 / 16) ^ kk) {X₀ : Op (Fin q)}
    {M : Matrix (Fin N) (Fin N) ℂ}
    (hX₀U : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ ρ → ‖X₀ - padU q U‖ ≤ δ)
    (hblock : ‖Bn (Hc * selectOp (fun s : Bits (Fin P) => W (binEnc L (firstOne P s))) * Hc) 0 -
        ((cAmp kk / 2 : ℝ) : ℂ) • X₀‖ ≤ cAmp kk / 2 * (1 / 2) ^ P) :
    Implements ((ampC hP2 cf ca kk).1.map (Sum.map relabel id)) (cleanEmb (Fin q ⊕ Anc P a) (Tmp P L t a))
        (liftOp relabel (Vn (Hc * selectOp (fun s : Bits (Fin P) => W (binEnc L (firstOne P s))) *
          Hc) kk)) ∧
      (((ampC hP2 cf ca kk).1.map (Sum.map relabel id)).tcount : ℝ) ≤ CfixG kk C₀ q₀ ε₀ * N ∧
      (Fintype.card ((Fin q ⊕ Anc P a) ⊕ Tmp P L t a) : ℝ) ≤ CfixG kk C₀ q₀ ε₀ * N ∧
      ((((describes_ampC hP2 hdf hda kk).1.map (Sum.map relabel id)).D.size : ℕ) : ℝ) ≤
        CdescG kk C₀ Cd q₀ ε₀ * N ^ 4 ∧
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ ρ →
        DiamondLE (liftOp relabel (Vn (Hc * selectOp (fun s : Bits (Fin P) =>
          W (binEnc L (firstOne P s))) * Hc) kk) * dataEmb N q (Anc P a))
          (dataEmb N q (Anc P a) * U) ε₀ := by
  set ε := ε₀ / 2 with hεdef
  have hε0' : 0 < ε := by positivity
  have hε' : ε ≤ 1 / 2 := by linarith
  have hℓ1 : 1 ≤ ell ε := Params.one_le_ell hε0' hε'
  set ℓ := ell ε with hℓ
  have hceil : 0 < ⌈ℓ⌉₊ := Nat.ceil_pos.2 (by linarith)
  have hP1 : 1 ≤ P := by omega
  obtain ⟨hPL, hLP⟩ := Params.label_facts hP1
  rw [← hLdef] at hPL hLP
  set c := cAmp kk with hcdef
  have hc : 0 < c := cAmp_pos kk
  have hV' := implements_cV (k := q) (P := P) (t := t) (a := a) hcf
  have hVA' := implements_cVA (k := q) (P := P) (t := t) (a := a) hcf hca
  obtain ⟨V₀, hV₀⟩ : ∃ V : Op (Pers q P a),
      V = Hc * selectOp (fun s : Bits (Fin P) => W (binEnc L (firstOne P s))) * Hc := ⟨_, rfl⟩
  rw [← hV₀]
  have hV : Implements (cV (P := P) cf : Circ (G q P L t a)) Eg V₀ := by rw [hV₀]; exact hV'
  have hVA : Implements (cV (P := P) ca : Circ (G q P L t a)) Eg V₀ᴴ := by rw [hV₀]; exact hVA'
  have hV₀u : V₀ ∈ Matrix.unitaryGroup _ ℂ := hV.mem_unitaryGroup Eg_isometry
  have hAmp := (implements_ampC hP2 hV hVA kk).1
  have hAu : Vn V₀ kk ∈ Matrix.unitaryGroup _ ℂ := Vn_mem_unitaryGroup hV₀u kk
  set Xs := X₀ with hXsdef
  -- the block of the selection is close to `(c/2) X₀`
  have h0s : ‖Bn V₀ 0 - ((c / 2 : ℝ) : ℂ) • Xs‖ ≤ c / 2 * (1 / 2) ^ P := by
    rw [hV₀]; exact hblock
  have hc2 : c / 2 ≤ 1 := by
    rw [hcdef]
    unfold cAmp
    have := Real.sin_le_one (Real.pi / (2 * 3 ^ kk))
    linarith
  have hhalf : (1 / 2 : ℝ) ^ P ≤ ε * (1 / 16) ^ kk := by
    rw [hPdef, pow_add, pow_mul]
    have h1 := Params.half_pow_le hε0' (Nat.le_ceil ℓ)
    have e : ((1 / 2 : ℝ) ^ 4) ^ kk = (1 / 16) ^ kk := by norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h15 : (15 : ℝ) ^ (kk - 1) * (1 / 16) ^ kk ≤ 1 / 16 := by
    obtain ⟨m, hm⟩ : ∃ m, kk = m + 1 := ⟨kk - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]
    have e : (15 : ℝ) ^ m * ((1 / 16) ^ m * (1 / 16)) = (15 / 16) ^ m * (1 / 16) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    rw [e]
    have : (15 / 16 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  -- the error budget for every admissible unitary
  set η := c / 2 * ((1 / 2) ^ P + δ) with hηdef
  have hη : (15 : ℝ) ^ (kk - 1) * η ≤ ε₀ / 16 := by
    have h2ρ : δ ≤ ε * (1 / 16) ^ kk := by rw [hεdef]; exact hδ
    have hc0 : 0 ≤ c / 2 := by linarith
    have hsum : (1 / 2 : ℝ) ^ P + δ ≤ 2 * (ε * (1 / 16) ^ kk) := by linarith
    have h15' : (0 : ℝ) ≤ 15 ^ (kk - 1) := by positivity
    calc (15 : ℝ) ^ (kk - 1) * η = 15 ^ (kk - 1) * (c / 2 * ((1 / 2) ^ P + δ)) := rfl
      _ ≤ 15 ^ (kk - 1) * (1 * (2 * (ε * (1 / 16) ^ kk))) := by gcongr
      _ = ε₀ * (15 ^ (kk - 1) * (1 / 16) ^ kk) := by rw [hεdef]; ring
      _ ≤ ε₀ * (1 / 16) := by gcongr
      _ = ε₀ / 16 := by ring
  have he : (15 : ℝ) ^ (kk - 1) * η ≤ 1 := by linarith
  -- the records of the relabelled circuit
  have himpl : Implements ((ampC hP2 cf ca kk).1.map (Sum.map relabel id))
      (cleanEmb (Fin q ⊕ Anc P a) (Tmp P L t a)) (liftOp relabel (Vn V₀ kk)) := by
    rw [cleanEmb_eq]
    exact hAmp.map wireCompat_relabel
  -- accuracy for every unitary within `ρ₀` of the input
  have hacc : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ ρ →
      DiamondLE (liftOp relabel (Vn V₀ kk) * dataEmb N q (Anc P a))
        (dataEmb N q (Anc P a) * U) ε₀ := by
    intro U hU hMU
    have hUb : padU q U ∈ Matrix.unitaryGroup (Bits (Fin q)) ℂ := padU_mem_unitaryGroup hNq hU
    have h0 : ‖Bn V₀ 0 - ((c / 2 : ℝ) : ℂ) • padU q U‖ ≤ η := by
      have hd := hX₀U U hU hMU
      have e : Bn V₀ 0 - ((c / 2 : ℝ) : ℂ) • padU q U =
          (Bn V₀ 0 - ((c / 2 : ℝ) : ℂ) • Xs) + ((c / 2 : ℝ) : ℂ) • (Xs - padU q U) := by
        rw [smul_sub]; abel
      rw [e]
      have hc2' : ‖((c / 2 : ℝ) : ℂ)‖ = c / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc ‖(Bn V₀ 0 - ((c / 2 : ℝ) : ℂ) • Xs) + ((c / 2 : ℝ) : ℂ) • (Xs - padU q U)‖
          ≤ ‖Bn V₀ 0 - ((c / 2 : ℝ) : ℂ) • Xs‖ + ‖((c / 2 : ℝ) : ℂ) • (Xs - padU q U)‖ :=
            norm_add_le _ _
        _ ≤ c / 2 * (1 / 2) ^ P + c / 2 * δ := by
            rw [norm_smul, hc2']
            gcongr
        _ = η := by rw [hηdef]; ring
    have hclose := amp_close hk1 hV₀u hUb h0 he
    have hdiam := endpoint_transfer hNq hU hAu hclose
    exact hdiam.mono (by linarith)
  -- real-number bounds (as in `uniform_construction`, with `ε = ε₀ / 2`)
  have hsqrtℓ : 1 ≤ Real.sqrt ℓ := Real.one_le_sqrt.2 hℓ1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNL0 : 0 ≤ (N : ℝ) * Real.sqrt ℓ := mul_nonneg hN0 (Real.sqrt_nonneg _)
  have hS1 : 1 ≤ (N : ℝ) * Real.sqrt ℓ + ℓ := by linarith
  have hNLS : (N : ℝ) * Real.sqrt ℓ ≤ (N : ℝ) * Real.sqrt ℓ + ℓ := by linarith
  have hPℓ : (P : ℝ) ≤ (2 + 4 * (kk : ℝ)) * ℓ := by
    have h1 : ((⌈ℓ⌉₊ : ℕ) : ℝ) < ℓ + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : (P : ℝ) = ⌈ℓ⌉₊ + 4 * kk := by exact_mod_cast hPdef
    have h3 : (4 * kk : ℝ) ≤ 4 * kk * ℓ := le_mul_of_one_le_right (by positivity) hℓ1
    have h5 : (2 + 4 * (kk : ℝ)) * ℓ = 2 * ℓ + 4 * kk * ℓ := by ring
    linarith
  have hPS : (P : ℝ) ≤ (2 + 4 * (kk : ℝ)) * ((N : ℝ) * Real.sqrt ℓ + ℓ) := by
    have : (2 + 4 * (kk : ℝ)) * ℓ ≤ (2 + 4 * (kk : ℝ)) * ((N : ℝ) * Real.sqrt ℓ + ℓ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hy1 : (1 : ℝ) ≤ 2 * (2 + 4 * (kk : ℝ)) := by linarith
  have h2L : (2 : ℝ) ^ L ≤ (2 * (2 + 4 * (kk : ℝ))) ^ 2 * ℓ := by
    have h1 : ((2 ^ L : ℕ) : ℝ) ≤ ((2 * P : ℕ) : ℝ) := by exact_mod_cast hLP
    push_cast at h1
    have h2 : (2 * (2 + 4 * (kk : ℝ))) * ℓ ≤ (2 * (2 + 4 * (kk : ℝ))) ^ 2 * ℓ := by
      have h := le_mul_of_one_le_left
        (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (2 + 4 * (kk : ℝ))) (by linarith : (0 : ℝ) ≤ ℓ))
        hy1
      calc (2 * (2 + 4 * (kk : ℝ))) * ℓ
          ≤ 2 * (2 + 4 * (kk : ℝ)) * (2 * (2 + 4 * (kk : ℝ)) * ℓ) := h
        _ = (2 * (2 + 4 * (kk : ℝ))) ^ 2 * ℓ := by ring
    linarith
  have hsq : Real.sqrt (2 ^ L) ≤ 2 * (2 + 4 * (kk : ℝ)) * Real.sqrt ℓ := by
    calc Real.sqrt (2 ^ L) ≤ Real.sqrt ((2 * (2 + 4 * (kk : ℝ))) ^ 2 * ℓ) :=
          Real.sqrt_le_sqrt h2L
      _ = 2 * (2 + 4 * (kk : ℝ)) * Real.sqrt ℓ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have h2qr : (2 : ℝ) ^ q ≤ (2 + 2 ^ q₀) * N := by
    have h1 : ((2 ^ q : ℕ) : ℝ) ≤ ((2 * N + 2 ^ q₀ : ℕ) : ℝ) := by exact_mod_cast h2q
    push_cast at h1
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have h2 : (2 : ℝ) ^ q₀ ≤ 2 ^ q₀ * N := le_mul_of_one_le_right (by positivity) hN1
    linarith
  have hX0 : (0 : ℝ) ≤ 2 ^ q * Real.sqrt (2 ^ L) := by positivity
  have hX : (2 : ℝ) ^ q * Real.sqrt (2 ^ L) ≤
      2 * (2 + 2 ^ q₀) * (2 + 4 * (kk : ℝ)) * ((N : ℝ) * Real.sqrt ℓ) := by
    calc (2 : ℝ) ^ q * Real.sqrt (2 ^ L)
        ≤ ((2 + 2 ^ q₀) * N) * (2 * (2 + 4 * (kk : ℝ)) * Real.sqrt ℓ) :=
          mul_le_mul h2qr hsq (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * (2 + 2 ^ q₀) * (2 + 4 * (kk : ℝ)) * ((N : ℝ) * Real.sqrt ℓ) := by ring
  have hC1 : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
  have har : (a : ℝ) ≤ max C₀ 1 * (2 + 2 ^ q₀) * ((N : ℝ) * Real.sqrt ℓ) := by
    have h1 : (a : ℝ) ≤ C₀ * 2 ^ q := har0
    have h2 : C₀ * (2 : ℝ) ^ q ≤ max C₀ 1 * ((2 + 2 ^ q₀) * N) :=
      mul_le_mul (le_max_left _ _) h2qr (by positivity) (by linarith)
    have hm : 0 ≤ max C₀ 1 * (2 + 2 ^ q₀) * (N : ℝ) :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) hN0
    have h3 : max C₀ 1 * ((2 + 2 ^ q₀) * N) ≤
        max C₀ 1 * (2 + 2 ^ q₀) * ((N : ℝ) * Real.sqrt ℓ) := by
      calc max C₀ 1 * ((2 + 2 ^ q₀) * N) = (max C₀ 1 * (2 + 2 ^ q₀) * N) * 1 := by ring
        _ ≤ (max C₀ 1 * (2 + 2 ^ q₀) * N) * Real.sqrt ℓ :=
            mul_le_mul_of_nonneg_left hsqrtℓ hm
        _ = max C₀ 1 * (2 + 2 ^ q₀) * ((N : ℝ) * Real.sqrt ℓ) := by ring
    linarith
  have hTf : (cf.tcount : ℝ) ≤ max C₀ 1 * (2 ^ q * Real.sqrt (2 ^ L)) :=
    htf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0)
  have hTa : (ca.tcount : ℝ) ≤ max C₀ 1 * (2 ^ q * Real.sqrt (2 ^ L)) :=
    hta.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0)
  have hW : ((L + (q + a) + t : ℕ) : ℝ) ≤ max C₀ 1 * (2 ^ q * Real.sqrt (2 ^ L)) := by
    have e : Fintype.card ((Fin L ⊕ (Fin q ⊕ Fin a)) ⊕ Fin t) = L + (q + a) + t := by
      simp only [Fintype.card_sum, Fintype.card_fin]
    rw [← e]
    exact hw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0)
  have hD1 : (1 : ℝ) ≤ 2 + 2 ^ q₀ := by
    have : (0 : ℝ) ≤ 2 ^ q₀ := by positivity
    linarith
  have hP1' : (1 : ℝ) ≤ 2 + 4 * (kk : ℝ) := by linarith
  have hK3 : (1 : ℝ) ≤ 3 ^ kk := one_le_pow₀ (by norm_num)
  obtain ⟨hcount, hwidth⟩ := count_arith hK3 hC1 hD1 hP1' hS1 hNLS hPS hX har hTf hTa
  have hCS : 31 * 3 ^ kk * max C₀ 1 * (2 + 2 ^ q₀) * (2 + 4 * (kk : ℝ)) *
      ((N : ℝ) * Real.sqrt ℓ + ℓ) = CunifG kk C₀ q₀ * ((N : ℝ) * Real.sqrt ℓ + ℓ) := by
    unfold CunifG; ring
  -- `N √ℓ + ℓ ≤ (√ℓ + ℓ) N`
  have hfix : CunifG kk C₀ q₀ * ((N : ℝ) * Real.sqrt ℓ + ℓ) ≤ CfixG kk C₀ q₀ ε₀ * N := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have h1 : (N : ℝ) * Real.sqrt ℓ + ℓ ≤ (Real.sqrt ℓ + ℓ) * N := by
      have : ℓ ≤ ℓ * N := le_mul_of_one_le_right (by linarith) hN1
      nlinarith
    have hCu := (CunifG_pos kk C₀ q₀).le
    calc CunifG kk C₀ q₀ * ((N : ℝ) * Real.sqrt ℓ + ℓ) ≤ CunifG kk C₀ q₀ * ((Real.sqrt ℓ + ℓ) * N) :=
          mul_le_mul_of_nonneg_left h1 hCu
      _ = CfixG kk C₀ q₀ ε₀ * N := by rw [CfixG, ← hεdef, ← hℓ]; ring
  refine ⟨himpl, ?_, ?_, ?_, hacc⟩
  · -- the worst-record non-Clifford count
    rw [Circ.tcount_map]
    have hM1 := tcount_cV (P := P) (k := q) (L := L) (t := t) (a := a) cf
    have hM2 := tcount_cV (P := P) (k := q) (L := L) (t := t) (a := a) ca
    have hR := tcount_cR (k := q) (L := L) (t := t) (a := a) hP2
    obtain ⟨hT, -⟩ := tcount_ampC hP2 cf ca (2 * (6 * P + 2) + cf.tcount + ca.tcount)
      (by omega) (by omega) kk
    have h1 : 2 * (6 * P + 2) + cf.tcount + ca.tcount + (cR q P L t a hP2).tcount ≤
        16 * P + 7 + cf.tcount + ca.tcount + 4 * a := by omega
    have hTn : (ampC hP2 cf ca kk).1.tcount ≤
        3 ^ kk * (16 * P + 7 + cf.tcount + ca.tcount + 4 * a) :=
      (Nat.le_add_right _ _).trans (hT.trans (Nat.mul_le_mul_left _ h1))
    have hTr : (((ampC hP2 cf ca kk).1.tcount : ℕ) : ℝ) ≤
        (3 : ℝ) ^ kk * (16 * P + 7 + cf.tcount + ca.tcount + 4 * a) := by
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
    refine le_trans ((describes_ampC hP2 hdf hda kk).1.map (Sum.map relabel id)).size_le ?_
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hN4 : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
      have := pow_le_pow_right₀ hN1 (show 1 ≤ 4 by norm_num); simpa using this
    have hX0 : (0 : ℝ) < (2 ^ q) ^ 4 * 2 ^ L := by positivity
    have hCd : 0 ≤ Cd := by
      have h0 := hdf.nonneg
      by_contra hneg'
      have hneg : Cd < 0 := lt_of_not_ge hneg'
      have : Cd * (2 ^ q) ^ 4 * 2 ^ L < 0 := by
        rw [mul_assoc]; exact mul_neg_of_neg_of_pos hneg hX0
      linarith
    have hq4 : ((2 : ℝ) ^ q) ^ 4 ≤ ((2 + 2 ^ q₀) * N) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h2qr 4
    have hL2 : (2 : ℝ) ^ L ≤ 2 * P := by
      have h1 : ((2 ^ L : ℕ) : ℝ) ≤ ((2 * P : ℕ) : ℝ) := by exact_mod_cast hLP
      push_cast at h1; exact h1
    have hPd : PofG kk ε₀ = P := by rw [hPdef]; rfl
    have hLd : LofG kk ε₀ = L := by rw [hLdef, ← hPd]; rfl
    have hg : (gadSz P L a : ℝ) ≤
        (2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * P + 7 : ℕ) + 4 * (a : ℝ) := by
      unfold gadSz
      have : 2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * (P - 1 + a) + 7 ≤
          (2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * P + 7) + 4 * a := by omega
      exact_mod_cast this
    have ha4 : (a : ℝ) ≤ max C₀ 1 * (2 + 2 ^ q₀) * Real.sqrt ℓ * (N : ℝ) ^ 4 := by
      have h1 := har
      have h2 : (N : ℝ) * Real.sqrt ℓ ≤ Real.sqrt ℓ * (N : ℝ) ^ 4 := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hN4 (Real.sqrt_nonneg _)
      have h3 : (0 : ℝ) ≤ max C₀ 1 * (2 + 2 ^ q₀) := by
        have : (0 : ℝ) ≤ 2 ^ q₀ := by positivity
        have : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
        positivity
      calc (a : ℝ) ≤ max C₀ 1 * (2 + 2 ^ q₀) * ((N : ℝ) * Real.sqrt ℓ) := h1
        _ ≤ max C₀ 1 * (2 + 2 ^ q₀) * (Real.sqrt ℓ * (N : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left h2 h3
        _ = _ := by ring
    have hs1 : Cd * (2 ^ q) ^ 4 * 2 ^ L ≤ Cd * (2 + 2 ^ q₀) ^ 4 * (2 * P) * (N : ℝ) ^ 4 := by
      have h1 : Cd * (2 ^ q) ^ 4 * 2 ^ L ≤ Cd * ((2 + 2 ^ q₀) * N) ^ 4 * (2 * P) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hq4 hCd) hL2 (by positivity)
        positivity
      have e : Cd * ((2 + 2 ^ q₀) * (N : ℝ)) ^ 4 * (2 * P) =
          Cd * (2 + 2 ^ q₀) ^ 4 * (2 * P) * (N : ℝ) ^ 4 := by ring
      linarith
    have hG : (((2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * P + 7 : ℕ)) : ℝ) ≤
        ((2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * P + 7 : ℕ) : ℝ) * (N : ℝ) ^ 4 :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (hN1.trans hN4)
    unfold CdescG
    rw [hPd, hLd]
    have hk3 : (0 : ℝ) ≤ 3 ^ kk := by positivity
    have hsum : Cd * (2 ^ q) ^ 4 * 2 ^ L + gadSz P L a ≤
        (Cd * (2 + 2 ^ q₀) ^ 4 * (2 * P) +
          ((2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * P + 7 : ℕ) : ℝ) +
          4 * max C₀ 1 * (2 + 2 ^ q₀) * Real.sqrt ℓ) * (N : ℝ) ^ 4 := by
      have e : (Cd * (2 + 2 ^ q₀) ^ 4 * (2 * P) +
          ((2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * P + 7 : ℕ) : ℝ) +
          4 * max C₀ 1 * (2 + 2 ^ q₀) * Real.sqrt ℓ) * (N : ℝ) ^ 4 =
          Cd * (2 + 2 ^ q₀) ^ 4 * (2 * P) * (N : ℝ) ^ 4 +
          ((2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * P + 7 : ℕ) : ℝ) * (N : ℝ) ^ 4 +
          4 * (max C₀ 1 * (2 + 2 ^ q₀) * Real.sqrt ℓ * (N : ℝ) ^ 4) := by ring
      rw [e]
      linarith only [hs1, hg, hG, ha4]
    have := mul_le_mul_of_nonneg_left hsum hk3
    linarith only [this]

/-- **The assembly of the fixed-error circuit** (Theorem 2.2; its proof in Section 9).
The logical unitary is explicit: the `k`-fold amplification of `Hc · select(W ∘ coins) · Hc`,
relabelled. -/
theorem assemble_fixed {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) {kk : ℕ} (hk1 : 1 ≤ kk)
    {C₀ Cd : ℝ} {q₀ N q a P L t : ℕ} (hN : 2 ≤ N) (hNq : N ≤ 2 ^ q)
    (h2q : 2 ^ q ≤ 2 * N + 2 ^ q₀) (har0 : (a : ℝ) ≤ C₀ * 2 ^ q)
    (hPdef : P = ⌈ell (ε₀ / 2)⌉₊ + 4 * kk) (hLdef : L = Nat.clog 2 (P + 1))
    {W : Bits (Fin L) → Op (Q q a)} {cf ca : Circ ((Fin L ⊕ Q q a) ⊕ Fin t)}
    (hcf : Implements cf (cleanEmb (Fin L ⊕ Q q a) (Fin t)) (selectOp W))
    (hca : Implements ca (cleanEmb (Fin L ⊕ Q q a) (Fin t)) (selectOp W)ᴴ)
    (htf : (cf.tcount : ℝ) ≤ C₀ * (2 ^ q * Real.sqrt (2 ^ L)))
    (hta : (ca.tcount : ℝ) ≤ C₀ * (2 ^ q * Real.sqrt (2 ^ L)))
    (hw : (Fintype.card ((Fin L ⊕ (Fin q ⊕ Fin a)) ⊕ Fin t) : ℝ) ≤
      C₀ * (2 ^ q * Real.sqrt (2 ^ L)))
    (hdf : Describes cf (Cd * (2 ^ q) ^ 4 * 2 ^ L)) (hda : Describes ca (Cd * (2 ^ q) ^ 4 * 2 ^ L))
    {ρ δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε₀ / 2 * (1 / 16) ^ kk) {X₀ : Op (Fin q)}
    {M : Matrix (Fin N) (Fin N) ℂ}
    (hX₀U : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ ρ → ‖X₀ - padU q U‖ ≤ δ)
    (hblock : ‖Bn (Hc * selectOp (fun s : Bits (Fin P) => W (binEnc L (firstOne P s))) * Hc) 0 -
        ((cAmp kk / 2 : ℝ) : ℂ) • X₀‖ ≤ cAmp kk / 2 * (1 / 2) ^ P) :
    ∃ circ : Circ ((Fin q ⊕ Anc P a) ⊕ Tmp P L t a),
      Implements circ (cleanEmb (Fin q ⊕ Anc P a) (Tmp P L t a))
        (liftOp relabel (Vn (Hc * selectOp (fun s : Bits (Fin P) => W (binEnc L (firstOne P s))) *
          Hc) kk)) ∧
      (circ.tcount : ℝ) ≤ CfixG kk C₀ q₀ ε₀ * N ∧
      (Fintype.card ((Fin q ⊕ Anc P a) ⊕ Tmp P L t a) : ℝ) ≤ CfixG kk C₀ q₀ ε₀ * N ∧
      Nonempty (Describes circ (CdescG kk C₀ Cd q₀ ε₀ * N ^ 4)) ∧
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ ρ →
        DiamondLE (liftOp relabel (Vn (Hc * selectOp (fun s : Bits (Fin P) =>
          W (binEnc L (firstOne P s))) * Hc) kk) * dataEmb N q (Anc P a))
          (dataEmb N q (Anc P a) * U) ε₀ :=
  by
    have hP2 : 2 ≤ P := by rw [hPdef]; omega
    obtain ⟨h1, h2, h3, h4, h5⟩ := assemble_fixedC hε0 hε hk1 hN hNq h2q har0 hPdef hP2 hLdef hcf
      hca htf hta hw hdf hda hδ0 hδ hX₀U hblock
    exact ⟨_, h1, h2, h3,
      ⟨⟨_, ((describes_ampC hP2 hdf hda kk).1.map (Sum.map relabel id)).circ_eq, h4⟩⟩, h5⟩

end Graded
