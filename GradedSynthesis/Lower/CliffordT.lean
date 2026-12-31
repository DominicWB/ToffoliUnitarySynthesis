import GradedSynthesis.Lower.Statement

/-!
# The lower bounds of Section 10 for Clifford+`T` circuits

The static counterpart of `UpperStatementCliffordT` uses five primitive one-qubit Cliffords on fixed wires
without Toffoli gates (`Circ.NoToffoli`, circuits over `{H, X, Z, S, S†, CNOT, CZ, T, T†}` with
computational-basis measurements and feed-forward, the form produced by `Circ.expandTof`), with
the worst-record number `Circ.tcount` of `T` and `T†` gates in place of the Toffoli count. If such
circuits for `N ≥ 2` and `0 < ε ≤ 1/2` approximate every unitary of dimension `N` to diamond error `ε ≤ 1/2`, with common bounds
`T, G, W` on the `T` count, the number of operations and the width, then `T ≥ c (N √ℓ + ℓ)`,
`G ≥ c (N² ℓ / log₂ (2 + N ℓ) + ℓ)` and `W² + W T ≥ c N² ℓ` for `N² ℓ ≥ L₀`
(`LowerStatementCliffordT`, proved with `c = 2^{−28}` and `L₀ = 2^{100}` by
`lowerStatementCliffordT`).

The proofs are those of the Toffoli case, with a `T` or `T†` gate in the role of a Toffoli gate.
In the contraction theorem (`core_basic`) each `T` or `T†` gate opens one copy wire, where a
Toffoli gate, expanded into its seven-`T` circuit, opens at most seven. Hence a record with at most
`T` gates `T` or `T†` is a contraction over at most `T ≤ 7 T` copy wires, and the descriptions of
the Toffoli case apply unchanged:

* every compressed branch is, up to a scalar, the value of a description in `TofDesc k T`
  (`exists_tofDesc_cliffordT`); with the count of descriptions and the volume bound,
  `T ≥ N √ℓ / 2^{15}` (`tof_main_cliffordT`), and from the eighth-root sum bound `ℓ ≤ 28 T + 6`
  for `ε ≤ 1/64` (`tof_ell_cliffordT`); together `T ≥ 2^{−19} (N √ℓ + ℓ)` (`tLower_cliffordT`);
* a segment with at most `W` gates `T` or `T†` has a description in `SegDesc W`
  (`exists_segDesc_cliffordT`), so a compressed branch has one in `WDesc W T`
  (`exists_wdesc_cliffordT`) and `N² ℓ / 2^{27} ≤ W² + W T` (`width_main_cliffordT`);
* the number of operations: the main term (`gate_main`) holds for all adaptive circuits, and the
  additive term follows from the `T`-count bound, since every `T` gate is an operation
  (`tcount_le_opCount`); `gateLower_cliffordT`.
-/

open Matrix

namespace Graded

namespace Lower

/-! ### Records of circuits without Toffoli gates -/

/-- Every gate of the library costs at most one. -/
lemma gate_cost_le_one {ι : Type*} (g : Gate ι) : g.cost ≤ 1 := by
  cases g <;> simp [Gate.cost]

/-- Every step costs at most one. -/
lemma Step.cost_le_one {ι : Type} (s : Step ι) : s.cost ≤ 1 := by
  cases s with
  | gate g => exact gate_cost_le_one g
  | meas _ _ => exact Nat.zero_le 1

/-- Relabelling the wires keeps the cost of a step. -/
@[simp] lemma Step.cost_map {ι κ : Type} (f : ι → κ) (s : Step ι) : (s.map f).cost = s.cost := by
  cases s with
  | gate g => cases g <;> rfl
  | meas i b => rfl

/-- Relabelling the wires keeps a step that is not a Toffoli gate. -/
lemma Step.NoTof.map {ι κ : Type} {s : Step ι} (h : s.NoTof) (f : ι → κ) : (s.map f).NoTof := by
  cases s with
  | gate g =>
    cases g with
    | toffoli c₁ c₂ t => exact absurd h (by simp [Step.NoTof, Gate.isToffoli])
    | _ => rfl
  | meas i b => trivial

/-- **Every `T` gate is an operation**: the non-Clifford count is at most the number of
operations. -/
lemma tcount_le_opCount {ι : Type*} (c : Circ ι) : c.tcount ≤ c.opCount := by
  induction c with
  | stop => exact le_rfl
  | gate g c ih =>
    have := gate_cost_le_one g
    simp only [Circ.tcount, Circ.opCount]
    omega
  | meas i c₀ c₁ ih₀ ih₁ =>
    simp only [Circ.tcount, Circ.opCount]
    omega

/-- A path has at most `tcount` gates `T`, `T†` or Toffoli. -/
theorem cost_le_tcount {ι : Type} (c : Circ ι) :
    ∀ p ∈ cpaths c, (p.map Step.cost).sum ≤ c.tcount := by
  induction c with
  | stop => intro p hp; simp [cpaths] at hp; subst hp; simp
  | gate g c ih =>
    intro p hp
    simp only [cpaths, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp only [List.map_cons, List.sum_cons, Circ.tcount, Step.cost]
    have := ih q hq
    omega
  | meas i c₀ c₁ ih₀ ih₁ =>
    intro p hp
    simp only [cpaths, List.mem_append, List.mem_map] at hp
    simp only [Circ.tcount]
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have := ih₀ q hq; simp only [List.map_cons, List.sum_cons, Step.cost]; omega
    · have := ih₁ q hq; simp only [List.map_cons, List.sum_cons, Step.cost]; omega

/-- The steps of a circuit without Toffoli gates are not Toffoli gates. -/
theorem noTof_of_mem_cpaths {ι : Type} {c : Circ ι} (hc : c.NoToffoli) :
    ∀ p ∈ cpaths c, ∀ s ∈ p, s.NoTof := by
  induction c with
  | stop => intro p hp; simp [cpaths] at hp; subst hp; simp
  | gate g c ih =>
    intro p hp s hs
    simp only [cpaths, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rcases List.mem_cons.1 hs with rfl | hs'
    · exact hc.1
    · exact ih hc.2 q hq s hs'
  | meas i c₀ c₁ ih₀ ih₁ =>
    intro p hp s hs
    simp only [cpaths, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rcases List.mem_cons.1 hs with rfl | hs'
      · trivial
      · exact ih₀ hc.1 q hq s hs'
    · rcases List.mem_cons.1 hs with rfl | hs'
      · trivial
      · exact ih₁ hc.2 q hq s hs'

/-- The relabelled path of a record of a circuit without Toffoli gates: no step is a Toffoli gate,
and at most `tcount` steps are `T` or `T†` gates. -/
lemma relabel_cliffordT {N : ℕ} (a : AdaptiveCircuit N) (hNT : a.circ.NoToffoli) {W T : ℕ}
    (hW : Circuit.nW a ≤ W) (hT : a.circ.tcount ≤ T) (i : Fin a.circ.recs.length) :
    (∀ s ∈ (Circuit.pathOf a i).map (Step.map (Circuit.wireEmb a W hW)), s.NoTof) ∧
      (((Circuit.pathOf a i).map (Step.map (Circuit.wireEmb a W hW))).map Step.cost).sum ≤ T := by
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
    exact (noTof_of_mem_cpaths hNT _ (Circuit.pathOf_mem a i) s₀ hs₀).map _
  · have : ((Circuit.pathOf a i).map (Step.map (Circuit.wireEmb a W hW))).map Step.cost =
        (Circuit.pathOf a i).map Step.cost := by
      simp only [List.map_map]
      congr 1
      funext s
      exact Step.cost_map _ s
    rw [this]
    exact (cost_le_tcount a.circ _ (Circuit.pathOf_mem a i)).trans hT

/-! ### The `T` count -/

/-- **Every compressed branch of a Clifford+`T` circuit has a description**, up to a scalar: with
at most `T` gates `T` or `T†` per record, a description in `TofDesc k T` (at most `T ≤ 7 T` copy
wires). -/
theorem exists_tofDesc_cliffordT {N : ℕ} (a : AdaptiveCircuit N) (hNT : a.circ.NoToffoli)
    {T : ℕ} (hT : a.circ.tcount ≤ T) (i : Fin a.circ.recs.length) (v : Bits (a.A ⊕ a.T)) :
    ∃ (d : TofDesc (Nat.clog 2 N) T) (c : ℂ), compressK (a.branch i v) = c • d.eval N ∧
      ∀ z, decode d.2.1 z = 0 ∨ ∃ s, decode d.2.1 z = ipow s := by
  classical
  set k := Nat.clog 2 N
  set W := Circuit.nW a
  have hW : Circuit.nW a ≤ W := le_rfl
  set n := a.n
  have hkn : k ≤ n := clog_le_n a
  have hkW : k ≤ W := le_trans hkn (by simp only [W, Circuit.nW]; omega)
  have hNk : N ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) N
  obtain ⟨hp, hcost⟩ := relabel_cliffordT a hNT hW hT i
  set p := (Circuit.pathOf a i).map (Step.map (Circuit.wireEmb a W hW))
  obtain ⟨τ, _, _, σ, Ψ, hcard, hΨ, hrel⟩ := core_basic p hp (choiIn W k) (isPS_choiIn W k)
  -- fix the output wires other than the first `k`
  set v' := Circuit.outV a W hW v
  set jmap : Fin k ⊕ (Fin k ⊕ τ) → Fin W ⊕ (Fin k ⊕ τ) := Sum.map (Fin.castLE hkW) id
  have hj : Function.Injective jmap :=
    Function.Injective.sumMap (Fin.castLE_injective hkW) Function.injective_id
  set vfix : Bits (Fin W ⊕ (Fin k ⊕ τ)) := Sum.elim (outBits W n v' 0) fun _ => false
  have hext : ∀ x : Fin N, ∀ rest : Bits (Fin k ⊕ τ),
      Function.extend jmap (Sum.elim (binK k x) rest) vfix =
        Sum.elim (outBits W n v' x) rest := by
    intro x rest
    funext q
    rcases q with w | q
    · by_cases hw : (w : ℕ) < k
      · have e : (Sum.inl w : Fin W ⊕ (Fin k ⊕ τ)) = jmap (Sum.inl ⟨w, hw⟩) := by
          simp [jmap, Fin.castLE]
        rw [e, hj.extend_apply]
        simp only [Sum.elim_inl, jmap, Sum.map_inl, binK, outBits, Fin.val_castLE]
        rw [if_pos (lt_of_lt_of_le hw hkn)]
      · rw [Function.extend_apply' _ _ _ (by
          rintro ⟨q', hq'⟩
          rcases q' with l | q'
          · simp only [jmap, Sum.map_inl, Sum.inl.injEq] at hq'
            exact hw (by rw [← hq']; simp)
          · simp [jmap] at hq')]
        simp only [vfix, Sum.elim_inl, outBits]
        split_ifs
        · rw [Nat.testBit_lt_two_pow (by positivity : 0 < 2 ^ (w : ℕ)),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_lt_of_le x.2 hNk)
              (Nat.pow_le_pow_right (by norm_num) (by omega)))]
        · rfl
    · have e : (Sum.inr q : Fin W ⊕ (Fin k ⊕ τ)) = jmap (Sum.inr q) := rfl
      rw [e, hj.extend_apply]
      rfl
  have hΨs := hΨ.restrict jmap hj vfix
  obtain ⟨σ', Ψ', hΨ', htr⟩ := transport_fin (κ₁ := Fin k) (κ₂ := Fin k) _ hΨs σ
  obtain ⟨d, c, hd, hvals⟩ := hΨ'.exists_code
  have ht : Fintype.card τ < 7 * T + 1 := by omega
  refine ⟨⟨⟨Fintype.card τ, ht⟩, d, σ'⟩, c, ?_, hvals⟩
  ext x j
  have hxj : compressK (a.branch i v) x j = evalPath p (outBits W n v' x) (embK (binK k j)) := by
    rw [Circuit.compressK_branch_eq a W hW i v, evalD, Matrix.of_apply,
      inBitsW_eq_embK hkn (lt_of_lt_of_le j.2 hNk)]
  rw [hxj, ← actL_choiIn (evalPath p) (outBits W n v' x) (binK k j), hrel, Matrix.smul_apply,
    smul_eq_mul, TofDesc.eval, Matrix.of_apply]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [Finset.mul_sum]
  have e1 : ∀ m : Bits τ, Ψ (Sum.elim (outBits W n v' x) (Sum.elim (binK k j) m)) =
      Ψ (Function.extend jmap (Sum.elim (binK k x) (Sum.elim (binK k j) m)) vfix) := by
    intro m; rw [hext]
  simp_rw [e1]
  rw [htr]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hd]
  ring

/-- **The count of descriptions** is at least the volume bound (Clifford+`T` circuits). -/
theorem tof_card_bound_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε) (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε)
    (T : ℕ) (hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tcount ≤ T) :
    (2 : ℝ) ^ (1 / 2 ^ 18 * (N : ℝ) ^ 2 * ell ε) ≤
      (((7 * T + 1) * (2 ^ (4 * (2 * Nat.clog 2 N + 7 * T + 1) ^ 2) * 2 ^ (7 * T)) : ℕ) : ℝ) := by
  refine (volume_of_desc hN hε0 hε1 hL (TofDesc.eval (k := Nat.clog 2 N) (T := T) N)
    fun U hU => ?_).trans (by exact_mod_cast card_tofDesc_le _ _)
  obtain ⟨hNT, hApprox⟩ := hF U hU
  obtain ⟨i, v, hK0, hK⟩ := exists_serving_branch (by omega) (by linarith) (F U) hU hApprox
  obtain ⟨d, c, hd, -⟩ := exists_tofDesc_cliffordT (F U) hNT (hT U hU) i v
  have hc : c ≠ 0 := by
    intro h0; apply hK0; rw [hd, h0, zero_smul]
  refine ⟨d, fun h0 => hK0 (by rw [hd, h0, smul_zero]), ?_⟩
  have e : d.eval N = c⁻¹ • compressK ((F U).branch i v) := by
    rw [hd, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [e]
  exact serves_smul hK c⁻¹

/-- **The `T`-count lower bound, main term**: `T ≥ N √ℓ / 2^{15}`. -/
theorem tof_main_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε) (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε)
    (T : ℕ) (hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tcount ≤ T) :
    (N : ℝ) * Real.sqrt (ell ε) / 2 ^ 15 ≤ T :=
  tof_arith hN (one_le_ell hε0 hε1) (clog_le_four_sqrt hN) hL
    (tof_card_bound_cliffordT hN hε0 hε1 (le_trans (by norm_num) hL) F hF T hT)

/-- **The additive `ℓ` term of the `T` count**: `ℓ ≤ 28 T + 6` for `ε ≤ 1/64` (the eighth-root sum
bound `eighth_sum_bound`). -/
theorem tof_ell_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε' : ε ≤ 1 / 64)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε)
    (T : ℕ) (hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tcount ≤ T) :
    ell ε ≤ 28 * T + 6 := by
  obtain ⟨U, hU, i, v, hB0, hBA⟩ := exists_ratio_branch hN hε0 hε' F fun U hU => (hF U hU).2
  obtain ⟨d, c, hd, hvals⟩ := exists_tofDesc_cliffordT (F U) (hF U hU).1 (hT U hU) i v
  set A := compressK ((F U).branch i v) ⟨0, by omega⟩ ⟨0, by omega⟩
  set B := compressK ((F U).branch i v) ⟨1, by omega⟩ ⟨0, by omega⟩
  have hA : A = c * d.eval N ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    simp only [A, hd, Matrix.smul_apply, smul_eq_mul]
  have hB : B = c * d.eval N ⟨1, by omega⟩ ⟨0, by omega⟩ := by
    simp only [B, hd, Matrix.smul_apply, smul_eq_mul]
  have ht : (d.1 : ℕ) ≤ 7 * T := by have := d.1.2; omega
  obtain ⟨esA, hlenA, hsA⟩ := sum_eighth d.2.2 _ fun m => hvals (Sum.elim (binK _ 0)
    (Sum.elim (binK _ 0) m))
  obtain ⟨esB, hlenB, hsB⟩ := sum_eighth d.2.2 _ fun m => hvals (Sum.elim (binK _ 1)
    (Sum.elim (binK _ 0) m))
  have hA' : d.eval N ⟨0, by omega⟩ ⟨0, by omega⟩ = (esA.map (zeta ^ ·)).sum := by
    rw [TofDesc.eval, Matrix.of_apply, ← hsA]
  have hB' : d.eval N ⟨1, by omega⟩ ⟨0, by omega⟩ = (esB.map (zeta ^ ·)).sum := by
    rw [TofDesc.eval, Matrix.of_apply, ← hsB]
  -- the nonzero amplitudes
  have hc : c ≠ 0 := by intro h0; apply hB0; rw [hB, h0, zero_mul]
  have hBs : (esB.map (zeta ^ ·)).sum ≠ 0 := by
    intro h0; apply hB0; rw [hB, hB', h0, mul_zero]
  have hAs : (esA.map (zeta ^ ·)).sum ≠ 0 := by
    intro h0
    apply hB0
    have : ‖B‖ ≤ 0 := by rw [hA, hA', h0, mul_zero, norm_zero, mul_zero] at hBA; exact hBA
    exact norm_le_zero_iff.1 this
  obtain ⟨hBlow, -⟩ := eighth_sum_bound d.1 esB hlenB hBs
  obtain ⟨-, hAup⟩ := eighth_sum_bound d.1 esA hlenA hAs
  -- the ratio
  set t := (d.1 : ℕ)
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hratio : (2⁻¹ : ℝ) ^ t ≤ 6 * Real.sqrt ε * 2 ^ t := by
    have h1 : ‖c‖ * (2⁻¹ : ℝ) ^ t ≤ ‖B‖ := by
      rw [hB, hB', norm_mul]; exact mul_le_mul_of_nonneg_left hBlow hc0.le
    have h2 : ‖A‖ ≤ ‖c‖ * 2 ^ t := by
      rw [hA, hA', norm_mul]; exact mul_le_mul_of_nonneg_left hAup hc0.le
    have h3 : ‖c‖ * (2⁻¹ : ℝ) ^ t ≤ ‖c‖ * (6 * Real.sqrt ε * 2 ^ t) := by
      calc ‖c‖ * (2⁻¹ : ℝ) ^ t ≤ ‖B‖ := h1
        _ ≤ 6 * Real.sqrt ε * ‖A‖ := hBA
        _ ≤ 6 * Real.sqrt ε * (‖c‖ * 2 ^ t) := by gcongr
        _ = ‖c‖ * (6 * Real.sqrt ε * 2 ^ t) := by ring
    exact le_of_mul_le_mul_left h3 hc0
  -- hence `1/ε ≤ 36 · 2^{4t} ≤ 2^{4t + 6}`
  have h2t : (0 : ℝ) < 2 ^ t := by positivity
  have hprod : (2 : ℝ) ^ t * (2⁻¹ : ℝ) ^ t = 1 := by rw [← mul_pow]; norm_num
  have hsq : 1 ≤ 6 * Real.sqrt ε * (2 ^ t) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hratio h2t.le
    rw [hprod] at this
    nlinarith
  have hs2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0.le
  have hinv : 1 / ε ≤ (2 : ℝ) ^ ((4 * t + 6 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, div_le_iff₀ hε0]
    have h4 : (1 : ℝ) ≤ 36 * ε * ((2 : ℝ) ^ t) ^ 4 := by
      have := mul_le_mul hsq hsq (by norm_num) (by positivity)
      nlinarith
    calc (1 : ℝ) ≤ 36 * ε * ((2 : ℝ) ^ t) ^ 4 := h4
      _ ≤ 64 * ε * ((2 : ℝ) ^ t) ^ 4 := by gcongr; norm_num
      _ = (2 : ℝ) ^ (4 * t + 6) * ε := by rw [← pow_mul, pow_add]; ring
  have hℓ : ell ε ≤ ((4 * t + 6 : ℕ) : ℝ) := by
    rw [← two_rpow_ell hε0] at hinv
    exact (Real.rpow_le_rpow_left_iff (by norm_num)).1 hinv
  have ht' : (t : ℝ) ≤ 7 * T := by exact_mod_cast ht
  push_cast at hℓ
  linarith

/-- **The `T`-count lower bound** for Clifford+`T` circuits (the first conjunct of
`LowerStatementCliffordT`), with `c = 2^{−19}` and `L₀ = 2^{100}`. -/
theorem tLower_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε) (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε)
    {Tb : ℝ} (hTb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).circ.tcount : ℝ) ≤ Tb) :
    1 / 2 ^ 19 * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb := by
  have hTb0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hTb 1 (one_mem _))
  set T := ⌊Tb⌋₊
  have hTT : (T : ℝ) ≤ Tb := Nat.floor_le hTb0
  have hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tcount ≤ T :=
    fun U hU => Nat.le_floor (hTb U hU)
  have hmain := tof_main_cliffordT hN hε0 hε1 hL F hF T hT
  set ℓ := ell ε with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_ell hε0 hε1
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hs1 : 1 ≤ Real.sqrt ℓ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hℓ1
  have hNs : 2 ≤ (N : ℝ) * Real.sqrt ℓ := by nlinarith
  refine le_trans ?_ hTT
  by_cases h12 : 12 ≤ ℓ
  · have hε64 : ε ≤ 1 / 64 := by
      rw [eps_eq_rpow hε0]
      have : (2 : ℝ) ^ (-ℓ) ≤ (2 : ℝ) ^ (-(12 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have e : (2 : ℝ) ^ (-(12 : ℝ)) = 1 / 4096 := by
        rw [Real.rpow_neg (by norm_num)]; norm_num
      rw [e] at this
      linarith
    have hell := tof_ell_cliffordT hN hε0 hε64 F hF T hT
    have h1 : 1 / 2 ^ 19 * ((N : ℝ) * Real.sqrt ℓ) ≤ T / 2 := by
      have : (N : ℝ) * Real.sqrt ℓ ≤ 2 ^ 15 * T := by
        rw [div_le_iff₀ (by norm_num)] at hmain; linarith
      linarith
    have h2 : 1 / 2 ^ 19 * ℓ ≤ T / 2 := by linarith
    linarith
  · push Not at h12
    have : (N : ℝ) * Real.sqrt ℓ ≤ 2 ^ 15 * T := by
      rw [div_le_iff₀ (by norm_num)] at hmain; linarith
    linarith

/-! ### The width -/

/-- **Every Clifford+`T` segment has a description**, up to a scalar: with at most `W` gates `T`
or `T†`, a description in `SegDesc W` (at most `W ≤ 7 W` copy wires). -/
theorem exists_segDesc_cliffordT {W : ℕ} (q : List (Step (Fin W))) (hq : ∀ s ∈ q, s.NoTof)
    (hcost : (q.map Step.cost).sum ≤ W) :
    ∃ (sd : SegDesc W) (c : ℂ), evalPath q = c • segMat sd := by
  obtain ⟨τ, _, _, σ, Ψ, hcard, hΨ, hrel⟩ := core_basic q hq (choiIn W W) (isPS_choiIn W W)
  obtain ⟨σ', Ψ', hΨ', htr⟩ := transport_fin (κ₁ := Fin W) (κ₂ := Fin W) Ψ hΨ σ
  obtain ⟨d, c, hd, -⟩ := hΨ'.exists_code
  have ht : Fintype.card τ < 7 * W + 1 := by omega
  refine ⟨⟨⟨Fintype.card τ, ht⟩, d, σ'⟩, c, ?_⟩
  ext y y'
  rw [Matrix.smul_apply, smul_eq_mul, segMat, Matrix.of_apply]
  have h1 : evalPath q y y' = actL (evalPath q) (choiIn W W) (Sum.elim y y') := by
    rw [actL_choiIn, embK_self]
  rw [h1, hrel]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [htr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hd]
  ring

/-- **Composition of Clifford+`T` segments.** -/
theorem exists_listMat_cliffordT {W : ℕ} : ∀ (L : List (List (Step (Fin W)))),
    (∀ q ∈ L, ∀ s ∈ q, s.NoTof) → (∀ q ∈ L, (q.map Step.cost).sum ≤ W) →
    ∃ (ds : List (SegDesc W)) (c : ℂ), ds.length = L.length ∧
      evalPath L.flatten = c • listMat ds
  | [], _, _ => ⟨[], 1, rfl, by simp [evalPath, listMat]⟩
  | q :: L, h1, h2 => by
    obtain ⟨sd, c₁, hq⟩ := exists_segDesc_cliffordT q (h1 q List.mem_cons_self)
      (h2 q List.mem_cons_self)
    obtain ⟨ds, c₂, hlen, hL⟩ := exists_listMat_cliffordT L
      (fun q' hq' => h1 q' (List.mem_cons_of_mem _ hq'))
      (fun q' hq' => h2 q' (List.mem_cons_of_mem _ hq'))
    refine ⟨sd :: ds, c₂ * c₁, by simp [hlen], ?_⟩
    rw [List.flatten_cons, evalPath_append, hL, hq, listMat, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]

/-- **Every compressed branch of a Clifford+`T` circuit has a width description**, up to a
scalar: on at most `W` wires with at most `T` gates `T` or `T†` per record, a description in
`WDesc W T`. -/
theorem exists_wdesc_cliffordT {N : ℕ} (a : AdaptiveCircuit N) (hNT : a.circ.NoToffoli)
    {W T : ℕ} (hW : Circuit.nW a ≤ W) (hW1 : 1 ≤ W) (hT : a.circ.tcount ≤ T)
    (i : Fin a.circ.recs.length) (v : Bits (a.A ⊕ a.T)) :
    ∃ (d : WDesc W T) (c : ℂ), compressK (a.branch i v) = c • d.eval N := by
  obtain ⟨hp, hcost⟩ := relabel_cliffordT a hNT hW hT i
  set p := (Circuit.pathOf a i).map (Step.map (Circuit.wireEmb a W hW))
  obtain ⟨L, hflat, hseg, hlen⟩ := exists_segments Step.cost Step.cost_le_one W hW1 p
  have hLe : ∀ q ∈ L, ∀ s ∈ q, s.NoTof := fun q hq s hs =>
    hp s (by rw [← hflat]; exact List.mem_flatten.2 ⟨q, hq, hs⟩)
  obtain ⟨ds, c, hds, hev⟩ := exists_listMat_cliffordT L hLe hseg
  have hdlen : ds.length ≤ T / W + 1 := by
    rw [hds]
    exact hlen.trans (Nat.add_le_add_right (Nat.div_le_div_right hcost) 1)
  obtain ⟨l, hl⟩ := BList.exists_of_length_le ds hdlen
  have hn : a.n < W + 1 := by unfold Circuit.nW at hW; omega
  refine ⟨(⟨a.n, hn⟩, Circuit.outV a W hW v, l), c, ?_⟩
  rw [Circuit.compressK_branch_eq a W hW i v]
  ext x j
  rw [evalD, Matrix.of_apply, Matrix.smul_apply, WDesc.eval, Matrix.of_apply, hl]
  show evalPath p _ _ = _
  rw [← hflat, hev, Matrix.smul_apply]

/-- **The width lower bound** for Clifford+`T` circuits: `N² ℓ / 2^{27} ≤ W² + W T`. -/
theorem width_main_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε) (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε)
    (W T : ℕ) (hW1 : 1 ≤ W) (hW : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, Circuit.nW (F U) ≤ W)
    (hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tcount ≤ T) :
    (N : ℝ) ^ 2 * ell ε / 2 ^ 27 ≤ (W : ℝ) ^ 2 + W * T := by
  have hvol := volume_of_desc hN hε0 hε1 hL (WDesc.eval (W := W) (T := T) N) fun U hU => by
    obtain ⟨hNT, hApprox⟩ := hF U hU
    obtain ⟨i, v, hK0, hK⟩ := exists_serving_branch (by omega) (by linarith) (F U) hU hApprox
    obtain ⟨d, c, hd⟩ := exists_wdesc_cliffordT (F U) hNT (hW U hU) hW1 (hT U hU) i v
    have hc : c ≠ 0 := by
      intro h0; apply hK0; rw [hd, h0, zero_smul]
    refine ⟨d, fun h0 => hK0 (by rw [hd, h0, smul_zero]), ?_⟩
    have e : d.eval N = c⁻¹ • compressK ((F U).branch i v) := by
      rw [hd, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [e]
    exact serves_smul hK c⁻¹
  have hcard : (Fintype.card (WDesc W T) : ℝ) ≤ (2 : ℝ) ^ ((418 * (W ^ 2 + W * T) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast card_wdesc_le W T hW1
  have hexp := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 (hvol.trans hcard)
  push_cast at hexp
  rw [div_le_iff₀ (by norm_num)]
  have h0 : (0 : ℝ) ≤ (W : ℝ) ^ 2 + W * T := by positivity
  nlinarith

/-! ### The number of operations -/

/-- **The gate-count lower bound** for Clifford+`T` circuits (the second conjunct of
`LowerStatementCliffordT`), with `c = 2^{−18}/44` and `L₀ = 2^{100}`: the main term is
`gate_main`, and the additive term is the one of the `T` count, since every `T` gate is an
operation. -/
theorem gateLower_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε) (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε)
    {Gb : ℝ} (hG : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) :
    1 / 2 ^ 18 / 44 * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb := by
  have hGb0 : 0 ≤ Gb := (Nat.cast_nonneg _).trans (hG 1 (one_mem _))
  set G := ⌊Gb⌋₊
  have hGG : (G : ℝ) ≤ Gb := Nat.floor_le hGb0
  have hGnat : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).gateCount ≤ G :=
    fun U hU => Nat.le_floor (hG U hU)
  have hmain := gate_main hN hε0 hε1 hL F (fun U hU => (hF U hU).2) G hGnat
  -- every `T` gate is an operation, so `Gb` also bounds the `T` count
  have hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).circ.tcount : ℝ) ≤ Gb := by
    intro U hU
    refine le_trans ?_ (hG U hU)
    have h1 := tcount_le_opCount (F U).circ
    have h2 : (F U).circ.opCount ≤ (F U).gateCount := by
      unfold AdaptiveCircuit.gateCount; omega
    exact_mod_cast h1.trans h2
  have htl := tLower_cliffordT hN hε0 hε1 hL F hF hT
  set ℓ := ell ε with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_ell hε0 hε1
  have hNs : 0 ≤ (N : ℝ) * Real.sqrt ℓ := by positivity
  set X := (N : ℝ) ^ 2 * ℓ / Real.logb 2 (2 + N * ℓ) with hX
  have h1 : 1 / 2 ^ 18 / 22 * X ≤ Gb := hmain.trans hGG
  have h2 : 1 / 2 ^ 19 * ℓ ≤ Gb := by linarith
  linarith

end Lower

/-! ### The statement -/

/-- Static bounds for `N ≥ 2` and `0 < ε ≤ 1/2` with five primitive one-qubit Cliffords, corresponding to the `NoToffoli` conclusion of
`UpperStatementCliffordT`. If fixed-wire adaptive circuits without Toffoli gates approximate every unitary of
dimension `N` to diamond error `ε ≤ 1/2`, with common bounds `T, G, W` on the worst-record number
of `T` and `T†` gates, the number of operations and the width, then `T ≥ c (N √ℓ + ℓ)`,
`G ≥ c (N² ℓ / log₂ (2 + N ℓ) + ℓ)` and `W² + W T ≥ c N² ℓ`, for `N² ℓ ≥ L₀`. -/
def LowerStatementCliffordT : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).circ.tcount : ℝ) ≤ Tb ∧ ((F U).gateCount : ℝ) ≤ Gb ∧ ((F U).width : ℝ) ≤ Wb) →
      c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb ∧
      c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb ∧
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb

/-- **The lower bounds of Section 10 for fixed-wire `NoToffoli` families with all three caps** (`LowerStatementCliffordT`), with
`c = 2^{−28}` and `L₀ = 2^{100}`. -/
theorem lowerStatementCliffordT : LowerStatementCliffordT := by
  refine ⟨1 / 2 ^ 28, 2 ^ 100, by positivity, ?_⟩
  intro N hN ε hε0 hε1 hL F hF Tb Gb Wb hB
  have hU1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := one_mem _
  set ℓ := ell ε with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_ell hε0 hε1
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  -- the `T` count
  have hTc := Lower.tLower_cliffordT hN hε0 hε1 hL F hF (fun U hU => (hB U hU).1)
  -- the number of operations
  have hGate := Lower.gateLower_cliffordT hN hε0 hε1 hL F hF (fun U hU => (hB U hU).2.1)
  -- the width
  have hTb0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 hU1).1
  have hWb0 : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 hU1).2.2
  set T := ⌊Tb⌋₊
  set W := ⌊Wb⌋₊
  have hTT : (T : ℝ) ≤ Tb := Nat.floor_le hTb0
  have hWW : (W : ℝ) ≤ Wb := Nat.floor_le hWb0
  have hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tcount ≤ T :=
    fun U hU => Nat.le_floor (hB U hU).1
  have hW : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, Lower.Circuit.nW (F U) ≤ W := by
    intro U hU
    rw [← Lower.width_eq_nW]
    exact Nat.le_floor (hB U hU).2.2
  have hW1 : 1 ≤ W := (Lower.one_le_n hN (F 1)).trans
    ((by unfold Lower.Circuit.nW; omega : (F 1).n ≤ Lower.Circuit.nW (F 1)).trans (hW 1 hU1))
  have hWidth := Lower.width_main_cliffordT hN hε0 hε1 (le_trans (by norm_num) hL) F hF W T hW1
    hW hT
  have hL0 : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ℓ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hX : (0 : ℝ) ≤ N * Real.sqrt ℓ + ℓ := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 28 ≤ 1 / 2 ^ 19) hX).trans
      hTc
  · have hlog : 0 ≤ Real.logb 2 (2 + N * ℓ) := Real.logb_nonneg (by norm_num) (by nlinarith)
    have hX : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ℓ / Real.logb 2 (2 + N * ℓ) + ℓ := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 28 ≤ 1 / 2 ^ 18 / 44)
      hX).trans hGate
  · have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have h1 : 1 / 2 ^ 28 * ((N : ℝ) ^ 2 * ℓ) ≤ (N : ℝ) ^ 2 * ℓ / 2 ^ 27 := by
      rw [show 1 / (2 : ℝ) ^ 28 * ((N : ℝ) ^ 2 * ℓ) = (N : ℝ) ^ 2 * ℓ / 2 ^ 28 by ring]
      exact div_le_div_of_nonneg_left hL0 (by norm_num) (by norm_num)
    have h2 : (W : ℝ) ^ 2 + W * T ≤ Wb ^ 2 + Wb * Tb := by
      have e1 : (W : ℝ) ^ 2 ≤ Wb ^ 2 := pow_le_pow_left₀ hW0 hWW 2
      have e2 : (W : ℝ) * T ≤ Wb * Tb := mul_le_mul hWW hTT hT0 hWb0
      linarith
    exact h1.trans (hWidth.trans h2)

end Graded
