import GradedSynthesis.Sec11.Uni.Endgame
import GradedSynthesis.Sec11.Uni.Params

/-!
# Theorem 1.1 for the graded construction, from the fixed-accuracy compiler

`graded_uniform_of_compiler F` proves `GradedUniformStatement` from a
`F : FixedAccuracyCompiler` (the accuracy and work clauses of the fixed-accuracy proposition of the
construction with a cubic amplification step, docs/CUBIC_CONSTRUCTION.md, and the forward and
actual-adjoint modes of its coherent selection). The witness is the circuit assembled in this
directory, following that construction's proof of Theorem 1.1 (the graded endgame):

* data: `q = max ⌈log₂ N⌉ q₀` qubits, so `d = 2^q ≥ max(N, d₀)`; the target is extended by the
  identity on the extra basis states (`padU`);
* coins: `P = ⌈ℓ⌉ + q_*` with `q_* = 4k`, so that `16 · 15^{k-1} (c/2) 2^{-q_*} ≤ 1`;
* labels: `L = ⌈log₂ (P + 1)⌉` bits; label `q < P` selects the program for the residual
  `X_q` of the actual blocks (as in Eq. (30)), the other labels select a **terminal program**. The
  endgame is proved once, for every terminal choice `T : Layout.Terminal` (a label-to-target
  map, its contraction proof and its block-error estimate `(c/2) 2^{−P}`):
  `uniform_construction_of T`. The construction `uniform_construction` takes the zero
  matrix (`Layout.zeroTerminal`; see `Block.lean` for this deviation on the all-zero coin
  string); the description's `X_P/2` is `Layout.HalfResidual.terminal`
  (`Sec11/Uni/HalfResidualMain.lean`);
* `k` rounds of the cubic amplifier: `3^k` calls of the combination unitary or its adjoint, and
  reflections about the clean subspace.

The witness carries the relabelled circuit `(ampC … k).1`, its logical unitary, its corrected
action on every record (`Implements`) and the full-output diamond bound `ε`. Its worst-record
non-Clifford count and its width are at most `Cunif F · (N √ℓ + ℓ)`, where `Cunif F` depends
only on `F` (on `k`, `q₀` and `C₀`).

There is no regime split: the label gadget costs `O(P)` (`Sec11/Uni/LabelGadget.lean`), so
`P = O(ℓ)` is admissible for every `ε`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

open Layout

/-- The constant of the uniform-precision construction, explicit in the compiler's data. -/
noncomputable def Cunif (F : FixedAccuracyCompiler) : ℝ :=
  31 * 3 ^ F.k * max F.C₀ 1 * (2 + 2 ^ F.q₀) * (2 + 4 * (F.k : ℝ))

lemma Cunif_pos (F : FixedAccuracyCompiler) : 0 < Cunif F := by
  unfold Cunif
  have h1 : 0 < max F.C₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h2 : (0 : ℝ) < 2 + 4 * (F.k : ℝ) := by positivity
  have h3 : (0 : ℝ) < 2 + 2 ^ F.q₀ := by positivity
  have h4 : (0 : ℝ) < 31 * 3 ^ F.k := by positivity
  exact mul_pos (mul_pos (mul_pos h4 h1) h3) h2

lemma wireCompat_relabel {k P L t a : ℕ} :
    WireCompat (Sum.map (relabel (k := k) (P := P) (a := a)) (id : Tmp P L t a → Tmp P L t a))
      Sum.inl Sum.inl relabel where
  inj_f := Sum.map_injective.2 ⟨relabel.injective, Function.injective_id⟩
  inj_i₁ := Sum.inl_injective
  inj_i₂ := Sum.inl_injective
  inj_h := relabel.injective
  comm := fun _ => rfl
  temp := by
    intro x hx
    rcases x with p | τ
    · exact absurd ⟨p, rfl⟩ hx
    · rintro ⟨q, hq⟩; cases hq

/-- The arithmetic of the final resource count. -/
lemma count_arith {K3 C cD cP S NL P a Tf Ta X : ℝ} (hK3 : 1 ≤ K3) (hC : 1 ≤ C) (hcD : 1 ≤ cD)
    (hcP : 1 ≤ cP) (hS : 1 ≤ S) (hNL : NL ≤ S) (hP : P ≤ cP * S)
    (hX : X ≤ 2 * cD * cP * NL) (ha : a ≤ C * cD * NL) (hTf : Tf ≤ C * X) (hTa : Ta ≤ C * X) :
    K3 * (16 * P + 7 + Tf + Ta + 4 * a) ≤ 31 * K3 * C * cD * cP * S ∧
      ∀ W : ℝ, W ≤ C * X → W + 3 * P + 1 + a ≤ 31 * K3 * C * cD * cP * S := by
  have h1 : 1 ≤ C * cD := one_le_mul_of_one_le_of_one_le hC hcD
  have h2 : 1 ≤ C * cD * cP := one_le_mul_of_one_le_of_one_le h1 hcP
  have hS0 : 0 ≤ S := by linarith
  have hZS : S ≤ C * cD * cP * S := le_mul_of_one_le_left hS0 h2
  have hZP : cP * S ≤ C * cD * cP * S := by
    have e : C * cD * cP * S = (C * cD) * (cP * S) := by ring
    rw [e]
    exact le_mul_of_one_le_left (mul_nonneg (by linarith) hS0) h1
  have hZa : C * cD * S ≤ C * cD * cP * S := by
    have e : C * cD * cP * S = (C * cD * S) * cP := by ring
    rw [e]
    exact le_mul_of_one_le_right (mul_nonneg (by linarith) hS0) hcP
  have hCX : C * X ≤ 2 * (C * cD * cP * S) := by
    have h3 : C * X ≤ C * (2 * cD * cP * NL) := mul_le_mul_of_nonneg_left hX (by linarith)
    have h4 : C * (2 * cD * cP * NL) ≤ C * (2 * cD * cP * S) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply mul_le_mul_of_nonneg_left hNL
      have : 0 ≤ cD * cP := mul_nonneg (by linarith) (by linarith)
      linarith
    have h5 : C * (2 * cD * cP * S) = 2 * (C * cD * cP * S) := by ring
    linarith
  have ha' : a ≤ C * cD * cP * S := by
    have h3 : C * cD * NL ≤ C * cD * S := mul_le_mul_of_nonneg_left hNL (by linarith)
    linarith
  have hP' : P ≤ C * cD * cP * S := le_trans hP hZP
  have hsum : 16 * P + 7 + Tf + Ta + 4 * a ≤ 31 * (C * cD * cP * S) := by linarith
  have hZ0 : 0 ≤ C * cD * cP * S := by linarith
  have e : 31 * K3 * C * cD * cP * S = K3 * (31 * (C * cD * cP * S)) := by ring
  refine ⟨?_, ?_⟩
  · rw [e]
    exact mul_le_mul_of_nonneg_left hsum (by linarith)
  · intro W hW
    have : 31 * (C * cD * cP * S) ≤ K3 * (31 * (C * cD * cP * S)) :=
      le_mul_of_one_le_left (by linarith) hK3
    rw [e]
    linarith

/-- Packaging a relabelled circuit on data, coins, work and temporaries as a graded witness. -/
noncomputable def mkWitness {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ} {k P L t a : ℕ}
    (circ : Circ ((Fin k ⊕ Anc P a) ⊕ Tmp P L t a)) (V : Op (Fin k ⊕ Anc P a))
    (hN : N ≤ 2 ^ k) (hrec : Implements circ (cleanEmb (Fin k ⊕ Anc P a) (Tmp P L t a)) V)
    (hd : DiamondLE (V * dataEmb N k (Anc P a)) (dataEmb N k (Anc P a) * U) ε) :
    GradedWitness N U ε :=
  ⟨k, Anc P a, Tmp P L t a, circ, V, hN, hrec, hd⟩

namespace Layout

/-- **A terminal choice for the first-one selector** (the combination unitary of the graded
endgame): the target `tgt prog c Ū P L x` of every label `x` (in the constructions, `X_q` for the
labels `q < P`, and the terminal target for the others), for every program family `prog`, accuracy
`c`, padded target `Ū`, coin number `P` and label width `L`. Under the hypotheses of the
endgame (`0 < c`, programs with `‖blk X − c X‖ ≤ c/4` on contractions, `‖Ū‖ ≤ 1`):
* `norm_tgt_le`: every target is a contraction (so that the fixed-accuracy compiler's family
  selects their programs coherently);
* `block_close`: for `1 ≤ P < 2^L`, the clean block of the selection
  `2^{−P} ∑_s prog (tgt (binEnc L (firstOne P s)))` is within `(c/2) 2^{−P}` of `(c/2) Ū`.
The two choices are `zeroTerminal` (zero matrix) and `HalfResidual.terminal` (`X_P/2`). -/
structure Terminal where
  tgt : ∀ {k a : ℕ}, (Op (Fin k) → Op (Q k a)) → ℝ → Op (Fin k) → (P L : ℕ) → Bits (Fin L) →
    Op (Fin k)
  norm_tgt_le : ∀ {k a : ℕ} {prog : Op (Fin k) → Op (Q k a)} {c : ℝ} {Ub : Op (Fin k)}
    {P L : ℕ}, 0 < c → (∀ X : Op (Fin k), ‖X‖ ≤ 1 → ‖blk prog X - ((c : ℝ) : ℂ) • X‖ ≤ c / 4) →
    ‖Ub‖ ≤ 1 → ∀ x : Bits (Fin L), ‖tgt prog c Ub P L x‖ ≤ 1
  block_close : ∀ {k a : ℕ} {prog : Op (Fin k) → Op (Q k a)} {c : ℝ} {Ub : Op (Fin k)}
    {P L : ℕ}, 0 < c → (∀ X : Op (Fin k), ‖X‖ ≤ 1 → ‖blk prog X - ((c : ℝ) : ℂ) • X‖ ≤ c / 4) →
    ‖Ub‖ ≤ 1 → 1 ≤ P → P < 2 ^ L →
    ‖((1 / 2 : ℂ) ^ P) • (ιQᴴ * (∑ s : Bits (Fin P),
        prog (tgt prog c Ub P L (binEnc L (firstOne P s)))) * ιQ) - ((c / 2 : ℝ) : ℂ) • Ub‖ ≤
      c / 2 * (1 / 2) ^ P

/-- **The terminal**: the labels `q ≥ P` select the program for the zero matrix
(`Layout.tgt`; contraction `norm_tgt_le`, block error `block_close`). -/
noncomputable def zeroTerminal : Terminal where
  tgt prog c Ub P L := tgt prog c Ub P L
  norm_tgt_le hc hprog hUb := norm_tgt_le hc hprog hUb
  block_close hc hprog hUb hP hPL := block_close hc hprog hUb hP hPL

end Layout

/-- **The uniform-precision construction for a terminal choice `T`**: the graded witness with its
counted resources. The circuit is the one described at the top of this file, with the programs
of the labels selected by `T.tgt`; its accuracy uses only `T.block_close`, and the family of
programs only `T.norm_tgt_le`. -/
theorem uniform_construction_of (T : Layout.Terminal) (F : FixedAccuracyCompiler) {N : ℕ}
    (hN : 2 ≤ N) {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    ∃ w : GradedWitness N U ε,
      (w.tcount : ℝ) ≤ Cunif F * (N * Real.sqrt (ell ε) + ell ε) ∧
      (w.width : ℝ) ≤ Cunif F * (N * Real.sqrt (ell ε) + ell ε) := by
  obtain ⟨hNk, hkN, -⟩ := Params.clog_facts hN
  have hℓ1 : 1 ≤ ell ε := Params.one_le_ell hε0 hε
  have hk1 := F.one_le_k
  -- data qubits: `d = 2^q ≥ max(N, d₀)`
  set q := max (Nat.clog 2 N) F.q₀ with hq
  have hNq : N ≤ 2 ^ q := hNk.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hq₀ : F.q₀ ≤ Fintype.card (Fin q) := by rw [Fintype.card_fin]; exact le_max_right _ _
  have h2q : 2 ^ q ≤ 2 * N + 2 ^ F.q₀ := by
    have hg : 0 < 2 ^ F.q₀ := pow_pos (by norm_num) _
    rcases le_total (Nat.clog 2 N) F.q₀ with h | h
    · rw [hq, max_eq_right h]; omega
    · rw [hq, max_eq_left h]; omega
  -- coins and labels: `P = ⌈ℓ⌉ + 4k`, `L = ⌈log₂ (P + 1)⌉`
  set ℓ := ell ε with hℓ
  set P := ⌈ℓ⌉₊ + 4 * F.k with hPdef
  have hceil : 0 < ⌈ℓ⌉₊ := Nat.ceil_pos.2 (by linarith)
  have hP2 : 2 ≤ P := by omega
  have hP1 : 1 ≤ P := by omega
  obtain ⟨hPL, hLP⟩ := Params.label_facts hP1
  set L := Nat.clog 2 (P + 1) with hLdef
  -- the programs of the fixed-accuracy compiler
  set a := F.work (Fintype.card (Fin q)) with ha
  set Ub := padU q U with hUbdef
  have hUb : Ub ∈ Matrix.unitaryGroup (Bits (Fin q)) ℂ := padU_mem_unitaryGroup hNq hU
  have hUb1 : ‖Ub‖ ≤ 1 := l2_opNorm_le_one_of_unitary hUb
  set c := cAmp F.k with hcdef
  have hc : 0 < c := cAmp_pos F.k
  have hprog : ∀ X : Op (Fin q), ‖X‖ ≤ 1 →
      ‖blk (F.prog (Fin q)) X - ((c : ℝ) : ℂ) • X‖ ≤ c / 4 :=
    fun X hX => F.prog_close (Fin q) hq₀ X hX
  -- the coherent selection of the interface: the residual programs
  obtain ⟨t, cf, ca, hcf, hca, htf, hta, hw⟩ :=
    F.family (Fin q) hq₀ L (T.tgt (F.prog (Fin q)) c Ub P L)
      (fun x => T.norm_tgt_le hc hprog hUb1 x)
  -- the combination unitary and the amplified circuit
  have hV' := implements_cV (k := q) (P := P) (t := t) (a := a) hcf
  have hVA' := implements_cVA (k := q) (P := P) (t := t) (a := a) hcf hca
  obtain ⟨V₀, hV₀⟩ : ∃ V : Op (Pers q P a), V = Hc * selectOp (fun s : Bits (Fin P) =>
      F.prog (Fin q) (T.tgt (F.prog (Fin q)) c Ub P L (binEnc L (firstOne P s)))) * Hc :=
    ⟨_, rfl⟩
  have hV : Implements (cV (P := P) cf : Circ (G q P L t a)) Eg V₀ := by rw [hV₀]; exact hV'
  have hVA : Implements (cV (P := P) ca : Circ (G q P L t a)) Eg V₀ᴴ := by rw [hV₀]; exact hVA'
  have hV₀u : V₀ ∈ Matrix.unitaryGroup _ ℂ := hV.mem_unitaryGroup Eg_isometry
  have hAmp := (implements_ampC hP2 hV hVA F.k).1
  have hAu : Vn V₀ F.k ∈ Matrix.unitaryGroup _ ℂ := Vn_mem_unitaryGroup hV₀u F.k
  -- accuracy
  have h0 : ‖Bn V₀ 0 - ((c / 2 : ℝ) : ℂ) • Ub‖ ≤ c / 2 * (1 / 2) ^ P := by
    show ‖Jdᴴ * V₀ * Jd - ((c / 2 : ℝ) : ℂ) • Ub‖ ≤ c / 2 * (1 / 2) ^ P
    rw [hV₀, block_V]
    exact T.block_close hc hprog hUb1 hP1 hPL
  have hc2 : c / 2 ≤ 1 := by
    rw [hcdef]
    unfold cAmp
    have := Real.sin_le_one (Real.pi / (2 * 3 ^ F.k))
    linarith
  have hhalf : (1 / 2 : ℝ) ^ P ≤ ε * (1 / 16) ^ F.k := by
    rw [hPdef, pow_add, pow_mul]
    have h1 := Params.half_pow_le hε0 (Nat.le_ceil ℓ)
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
  have hη : (15 : ℝ) ^ (F.k - 1) * (c / 2 * (1 / 2) ^ P) ≤ ε / 16 := by
    have hc0 : 0 ≤ c / 2 := by linarith
    calc (15 : ℝ) ^ (F.k - 1) * (c / 2 * (1 / 2) ^ P)
        ≤ 15 ^ (F.k - 1) * (1 * (ε * (1 / 16) ^ F.k)) := by gcongr
      _ = ε * (15 ^ (F.k - 1) * (1 / 16) ^ F.k) := by ring
      _ ≤ ε * (1 / 16) := by gcongr
      _ = ε / 16 := by ring
  have he : (15 : ℝ) ^ (F.k - 1) * (c / 2 * (1 / 2) ^ P) ≤ 1 := by linarith
  have hclose := amp_close F.one_le_k hV₀u hUb h0 he
  have hdiam := endpoint_transfer hNq hU hAu hclose
  have hεP : 2 * (8 * ((15 : ℝ) ^ (F.k - 1) * (c / 2 * (1 / 2) ^ P))) ≤ ε := by linarith
  -- the records of the relabelled circuit
  have himpl : Implements ((ampC hP2 cf ca F.k).1.map (Sum.map relabel id))
      (cleanEmb (Fin q ⊕ Anc P a) (Tmp P L t a)) (liftOp relabel (Vn V₀ F.k)) := by
    rw [cleanEmb_eq]
    exact hAmp.map wireCompat_relabel
  -- real-number bounds
  have hsqrtℓ : 1 ≤ Real.sqrt ℓ := Real.one_le_sqrt.2 hℓ1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNL0 : 0 ≤ (N : ℝ) * Real.sqrt ℓ := mul_nonneg hN0 (Real.sqrt_nonneg _)
  have hS1 : 1 ≤ (N : ℝ) * Real.sqrt ℓ + ℓ := by linarith
  have hNLS : (N : ℝ) * Real.sqrt ℓ ≤ (N : ℝ) * Real.sqrt ℓ + ℓ := by linarith
  have hkr : (0 : ℝ) ≤ F.k := Nat.cast_nonneg _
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
  refine ⟨mkWitness ((ampC hP2 cf ca F.k).1.map (Sum.map relabel id))
    (liftOp relabel (Vn V₀ F.k)) hNq himpl (hdiam.mono hεP), ?_, ?_⟩
  · -- the worst-record non-Clifford count
    show ((((ampC hP2 cf ca F.k).1.map (Sum.map relabel id)).tcount : ℕ) : ℝ) ≤ _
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
    unfold Cunif
    linarith
  · -- the width
    show ((Fintype.card ((Fin q ⊕ Anc P a) ⊕ Tmp P L t a) : ℕ) : ℝ) ≤ _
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
    have := hwidth _ hW
    unfold Cunif
    linarith

/-- **The uniform-precision construction**: the graded witness with its counted resources, for
the terminal (the zero matrix, `Layout.zeroTerminal`). -/
theorem uniform_construction (F : FixedAccuracyCompiler) {N : ℕ} (hN : 2 ≤ N)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    ∃ w : GradedWitness N U ε,
      (w.tcount : ℝ) ≤ Cunif F * (N * Real.sqrt (ell ε) + ell ε) ∧
      (w.width : ℝ) ≤ Cunif F * (N * Real.sqrt (ell ε) + ell ε) :=
  uniform_construction_of Layout.zeroTerminal F hN hU hε0 hε

/-- **Theorem 1.1 for the graded construction**, from the fixed-accuracy compiler. -/
theorem graded_uniform_of_compiler (F : FixedAccuracyCompiler) : GradedUniformStatement :=
  ⟨Cunif F, Cunif_pos F, fun _ hN _ hU _ hε0 hε => uniform_construction F hN hU hε0 hε⟩

/-- **Theorem 1.1**, from the fixed-accuracy compiler
via the graded witness. -/
theorem uniform_of_compiler (F : FixedAccuracyCompiler) : UniformSynthesisStatement :=
  uniform_of_graded (graded_uniform_of_compiler F)

end Graded
