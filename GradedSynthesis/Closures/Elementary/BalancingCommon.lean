import GradedSynthesis.Walsh.Lemma41

/-!
# Strengthened Lemma 5.2: common purely unitary layout, 16 n_d WHT layers, and z^{-8 n_d} entries

This file states and proves `BalancingStatementCommon` and `BalancingStatementFull`, strengthening
`BalancingStatement` so that it matches Lemma 5.2 verbatim:

1. **Common layout:** one circuit gate list `gs` (independent of the random seed `ω`) takes the
   two mode wires and the `r`-bit seed on persistent wires alongside the data and `t` clean
   temporary qubits, implementing `modeSelect V` coherently in `ω`.
2. **Purely unitary circuit and combined preparation cost:** the circuit is a measurement-free
   elementary gate list (`Circ.ofList gs`, `(Circ.ofList gs).Elem`) acting as `modeSelect V` on
   the clean temporary subspace with every temporary restored, and its combined temporary
   preparation and elementary gate count satisfies `t + (Circ.ofList gs).opCount ≤ C (l + 1)⁴`.
3. **Interleaved Walsh--Hadamard and diagonal sign structure:** each basis matrix `V ω` consists
   of `16 n_d` Walsh--Hadamard transforms (`Walsh.walshH`) interleaved with `16 n_d + 1` diagonal
   sign matrices (`Walsh.alternatingWHT`).
4. **Exact common denominator:** every entry of `V ω` is an integer multiple of
   `z^{-8 n_d} = (2^{u + β})^{-8 (l + 1)}`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Walsh

/-- Alternating product of `N` Walsh--Hadamard transforms on `q` qubits interleaved with
`N + 1` diagonal sign matrices `S_N H S_{N-1} H ⋯ H S_0`. -/
noncomputable def alternatingWHT (q : ℕ) :
    (N : ℕ) → (Fin (N + 1) → Bits (Fin q) → Bool) → Op (Fin q)
  | 0, s => Matrix.diagonal fun x => if s 0 x then -1 else 1
  | N + 1, s =>
      (Matrix.diagonal fun x => if s (Fin.last (N + 1)) x then -1 else 1) *
        walshH q * alternatingWHT q N (Fin.init s)

lemma sgn_eq_ite_bool (a : ZMod 2) : sgn a = if decide (a = 1) then (-1 : ℂ) else 1 := by
  unfold sgn
  have hiff : ∀ x : ZMod 2, (x = 0) ↔ (x ≠ 1) := by decide
  by_cases h : a = 1
  · rw [if_neg (fun h0 => (hiff a).1 h0 h), decide_eq_true h, if_pos rfl]
  · rw [if_pos ((hiff a).2 h), decide_eq_false h]; rfl

lemma alternatingWHT_cast {q N M : ℕ} (h : N = M) (s : Fin (N + 1) → Bits (Fin q) → Bool) :
    alternatingWHT q N s = alternatingWHT q M (fun i => s (Fin.cast (by omega) i)) := by
  subst h; rfl

lemma signMat_eq_diag_bool {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q m : ℕ}
    (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) (a : Fin m → K) :
    signMat φ lam a =
      Matrix.diagonal fun x => if decide (lam (polyEval a (φ x)) = 1) then (-1 : ℂ) else 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [signMat, Matrix.diagonal_apply_eq, sgnL, sgn_eq_ite_bool]
  · simp [signMat, Matrix.diagonal_apply_ne _ hxy]

/-- Every basis word `word φ lam N a` is an alternating product of `N` Walsh--Hadamard transforms
interleaved with `N + 1` diagonal sign matrices. -/
theorem word_eq_alternatingWHT {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q m : ℕ}
    (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) :
    ∀ (N : ℕ) (a : Fin (N + 1) → Fin m → K),
      word φ lam N a =
        alternatingWHT q N (fun ℓ x => decide (lam (polyEval (a ℓ) (φ x)) = 1))
  | 0, a => signMat_eq_diag_bool φ lam (a 0)
  | N + 1, a => by
    rw [word, alternatingWHT, signMat_eq_diag_bool φ lam (a (Fin.last (N + 1))),
      word_eq_alternatingWHT φ lam N (Fin.init a)]
    rfl

/-- `walshWord q hq t ω` is an alternating product of `8 t` Walsh--Hadamard transforms
interleaved with `8 t + 1` diagonal sign matrices. -/
theorem walshWord_eq_alternatingWHT {q : ℕ} (hq : q ≠ 0) (t : ℕ)
    (ω : Bits (Fin (seedLen (8 * t) (2 * t) q))) :
    ∃ s : Fin (8 * t + 1) → Bits (Fin q) → Bool,
      walshWord q hq t ω = alternatingWHT q (8 * t) s :=
  ⟨fun ℓ x => decide (gfBit q hq (polyEval (seedEquiv (gfPhi q hq) (8 * t) (2 * t) ω ℓ)
      (gfPhi q hq x)) = 1),
    word_eq_alternatingWHT (gfPhi q hq) (gfBit q hq) (8 * t) _⟩

/-- On the wires `Fin u ⊕ Fin β` at `t = Round.tW l = 2 (l + 1)`, every basis matrix `walshUB` is
an alternating product of `16 (l + 1)` Walsh--Hadamard transforms interleaved with
`16 (l + 1) + 1` diagonal sign matrices. -/
theorem walshUB_eq_alternatingWHT {l u β : ℕ} (hq : u + β ≠ 0)
    (ω : Bits (Fin (seedLen (8 * Round.tW l) (2 * Round.tW l) (u + β)))) :
    ∃ s : Fin (16 * (l + 1) + 1) → Bits (Fin (u + β)) → Bool,
      walshUB u β hq (Round.tW l) ω =
        Matrix.reindex (wireBits u β).symm (wireBits u β).symm
          (alternatingWHT (u + β) (16 * (l + 1)) s) := by
  have h8 : 8 * Round.tW l = 16 * (l + 1) := by unfold Round.tW; ring
  obtain ⟨s, hs⟩ := walshWord_eq_alternatingWHT hq (Round.tW l) ω
  refine ⟨fun i => s (Fin.cast (by omega) i), ?_⟩
  unfold walshUB
  rw [hs, alternatingWHT_cast h8 s]

/-- Every entry of `walshUB u β hq (Round.tW l) ω` is an integer multiple of
`z^{-8 n_d} = (2^{u + β})^{-8 (l + 1)}`. -/
theorem walshUB_dyadic_denom {l u β : ℕ} (hq : u + β ≠ 0)
    (ω : Bits (Fin (seedLen (8 * Round.tW l) (2 * Round.tW l) (u + β))))
    (x y : Bits (Fin u ⊕ Fin β)) :
    ∃ c : ℤ, walshUB u β hq (Round.tW l) ω x y =
      (c : ℂ) / ((2 : ℂ) ^ (u + β)) ^ (8 * (l + 1)) := by
  obtain ⟨c, hc⟩ := walshWord_dyadic hq (Round.tW l) ω ((wireBits u β) x) ((wireBits u β) y)
  refine ⟨c, ?_⟩
  change walshWord (u + β) hq (Round.tW l) ω ((wireBits u β) x) ((wireBits u β) y) = _
  rw [hc, ← pow_mul]
  congr 2
  unfold Round.tW
  ring

end Walsh

/-- **Lemma 5.2 (common purely unitary layout with preparation cost charged).** For
`d = 2^l ≥ 2^{4095}`, `n = l + 1`, and `z = D b` with `D = 2^u`, `b = 2^β ≥ n⁵` and
`d^{1/2} ≤ z ≤ d`, there are `r ≤ C n³` random bits, `t ≤ n^K` clean temporary qubits, a family
`V : Bits (Fin r) → Op (Fin u ⊕ Fin β)` of real orthogonal dyadic matrices, and **one common
measurement-free elementary gate list** `gs` taking the two mode wires and the `r`-bit seed on
persistent wires such that:

* `gs` acts on the clean temporary subspace as `modeSelect V` (forward `V ω`, adjoint `(V ω)ᴴ`,
  and identity on unused modes, restoring every temporary exactly);
* the combined temporary preparation and gate count satisfies `t + (Circ.ofList gs).opCount ≤ C n⁴`;
* for every complex matrix `A` of order `z`, two independent samples satisfy the cell bounds of
  Lemma 5.2 with probability at least `1/2`. -/
def BalancingStatementCommon : Prop :=
  ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ l u β : ℕ, 4095 ≤ l → (l + 1) ^ 5 ≤ 2 ^ β →
    l ≤ 2 * (u + β) → u + β ≤ l →
    ∃ (r t : ℕ) (V : Bits (Fin r) → Op (Fin u ⊕ Fin β))
      (gs : List (Gate ((Fin 2 ⊕ (Fin r ⊕ (Fin u ⊕ Fin β))) ⊕ Fin t))),
      (r : ℝ) ≤ C * (l + 1) ^ 3 ∧ t ≤ (l + 1) ^ K ∧
      (∀ ω, V ω ∈ Matrix.unitaryGroup (Bits (Fin u ⊕ Fin β)) ℂ ∧
        (∀ x y, (V ω x y).im = 0) ∧ IsDyadicMat (V ω)) ∧
      (Circ.ofList gs).Elem ∧
      Circ.listOp gs *
          cleanEmb (Fin 2 ⊕ (Fin r ⊕ (Fin u ⊕ Fin β))) (Fin t) =
        cleanEmb (Fin 2 ⊕ (Fin r ⊕ (Fin u ⊕ Fin β))) (Fin t) * modeSelect V ∧
      ((t + (Circ.ofList gs).opCount : ℕ) : ℝ) ≤ C * (l + 1) ^ 4 ∧
      ∀ A : Op (Fin u ⊕ Fin β),
        (1 / 2 : ℝ) ≤ ((bitsLaw r).prod (bitsLaw r)).P
          {ω | ∀ i h : Bits (Fin u),
            ‖cell (V ω.1 * A * (V ω.2)ᴴ) i h‖ ≤ 16 / Real.sqrt (2 ^ u) * ‖A‖ ∧
            tauNorm (cell (V ω.1 * A * (V ω.2)ᴴ) i h) ≤
              (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt (2 ^ u) * tauNorm A}

/-- **Full Lemma 5.2**: strengthens `BalancingStatementCommon` by additionally asserting that
each basis matrix `V ω` consists of `16 (l + 1)` Walsh--Hadamard transforms interleaved with
diagonal sign matrices (`Walsh.alternatingWHT`) and that every entry is an integer multiple of
`z^{-8 (l + 1)} = (2^{u + β})^{-8 (l + 1)}`. -/
def BalancingStatementFull : Prop :=
  ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ l u β : ℕ, 4095 ≤ l → (l + 1) ^ 5 ≤ 2 ^ β →
    l ≤ 2 * (u + β) → u + β ≤ l →
    ∃ (r t : ℕ) (V : Bits (Fin r) → Op (Fin u ⊕ Fin β))
      (gs : List (Gate ((Fin 2 ⊕ (Fin r ⊕ (Fin u ⊕ Fin β))) ⊕ Fin t))),
      (r : ℝ) ≤ C * (l + 1) ^ 3 ∧ t ≤ (l + 1) ^ K ∧
      (∀ ω, V ω ∈ Matrix.unitaryGroup (Bits (Fin u ⊕ Fin β)) ℂ ∧
        (∀ x y, (V ω x y).im = 0) ∧
        (∃ s : Fin (16 * (l + 1) + 1) → Bits (Fin (u + β)) → Bool,
          V ω = Matrix.reindex (Walsh.wireBits u β).symm (Walsh.wireBits u β).symm
            (Walsh.alternatingWHT (u + β) (16 * (l + 1)) s)) ∧
        (∀ x y, ∃ c : ℤ, V ω x y = (c : ℂ) / ((2 : ℂ) ^ (u + β)) ^ (8 * (l + 1)))) ∧
      (Circ.ofList gs).Elem ∧
      Circ.listOp gs *
          cleanEmb (Fin 2 ⊕ (Fin r ⊕ (Fin u ⊕ Fin β))) (Fin t) =
        cleanEmb (Fin 2 ⊕ (Fin r ⊕ (Fin u ⊕ Fin β))) (Fin t) * modeSelect V ∧
      ((t + (Circ.ofList gs).opCount : ℕ) : ℝ) ≤ C * (l + 1) ^ 4 ∧
      ∀ A : Op (Fin u ⊕ Fin β),
        (1 / 2 : ℝ) ≤ ((bitsLaw r).prod (bitsLaw r)).P
          {ω | ∀ i h : Bits (Fin u),
            ‖cell (V ω.1 * A * (V ω.2)ᴴ) i h‖ ≤ 16 / Real.sqrt (2 ^ u) * ‖A‖ ∧
            tauNorm (cell (V ω.1 * A * (V ω.2)ᴴ) i h) ≤
              (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt (2 ^ u) * tauNorm A}

namespace Round

open Walsh

private lemma listOp_flatMap_legal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gs : List (Gate ι)) :
    Circ.listOp (gs.flatMap Gate.legal) = Circ.listOp gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, Circ.listOp_append, ih, Gate.listOp_legal, Circ.listOp]

private lemma length_flatMap_legal_le {ι : Type*} [DecidableEq ι] (gs : List (Gate ι)) :
    (gs.flatMap Gate.legal).length ≤ 3 * gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hg := Gate.length_legal_le g
    omega

private lemma elem_ofList_flatMap_legal {ι : Type*} [DecidableEq ι]
    {gs : List (Gate ι)} (h : ∀ g ∈ gs, g.NoT) :
    (Circ.ofList (gs.flatMap Gate.legal)).Elem := by
  apply Circ.elem_ofList
  intro g' hg'
  simp only [List.mem_flatMap] at hg'
  obtain ⟨g, hg, hg'⟩ := hg'
  exact Gate.elem_of_mem_legal (h g hg) hg'

/-- Concrete purely unitary elementary gate list for `modeSelect (walshUB u β hq t)` with
exact temporary count `(6 * t + 1) * (u + β) + 2` and length at most `3 * WG.opW t (u + β)`. -/
theorem walsh_coherent_unitary_gates (u β t : ℕ) (hq : u + β ≠ 0) :
    ∃ gs : List (Gate ((Fin 2 ⊕ (Fin (seedLen (8 * t) (2 * t) (u + β)) ⊕ (Fin u ⊕ Fin β))) ⊕
        Fin ((6 * t + 1) * (u + β) + 2))),
      (Circ.ofList gs).Elem ∧
      Circ.listOp gs *
          cleanEmb (Fin 2 ⊕ (Fin (seedLen (8 * t) (2 * t) (u + β)) ⊕ (Fin u ⊕ Fin β)))
            (Fin ((6 * t + 1) * (u + β) + 2)) =
        cleanEmb (Fin 2 ⊕ (Fin (seedLen (8 * t) (2 * t) (u + β)) ⊕ (Fin u ⊕ Fin β)))
          (Fin ((6 * t + 1) * (u + β) + 2)) * modeSelect (walshUB u β hq t) ∧
      gs.length ≤ 3 * WG.opW t (u + β) := by
  let e : WG.Sw u β t ≃ Fin ((6 * t + 1) * (u + β) + 2) :=
    Fintype.equivFinOfCardEq (WG.card_Sw u β t)
  let eqW : WG.Ww u β t ≃
      (Fin 2 ⊕ (Fin (seedLen (8 * t) (2 * t) (u + β)) ⊕ (Fin u ⊕ Fin β))) ⊕
        Fin ((6 * t + 1) * (u + β) + 2) :=
    Equiv.sumCongr (Equiv.refl _) e
  let gsL := (WG.fullW u β t hq).flatMap Gate.legal
  refine ⟨gsL.map (Gate.map eqW), ?_, ?_, ?_⟩
  · have h1 : (Circ.ofList gsL).Elem := elem_ofList_flatMap_legal (WG.fullW_noT u β t hq)
    simpa [Circ.map_ofList] using h1.map eqW.injective
  · have hmul : Circ.listOp gsL * cleanEmb (WG.Pw u β t) (WG.Sw u β t) =
        cleanEmb (WG.Pw u β t) (WG.Sw u β t) * modeSelect (walshUB u β hq t) := by
      rw [listOp_flatMap_legal]
      exact WG.listOp_fullW_mul u β t hq
    have hmap := listOp_map_equiv_mul_bemb eqW gsL
      (fun x : Bits (WG.Pw u β t) => Sum.elim x fun _ : WG.Sw u β t => false)
      (modeSelect (walshUB u β hq t)) hmul
    have hemb :
        bemb (fun x : Bits (WG.Pw u β t) =>
          (Sum.elim x fun _ : WG.Sw u β t => false) ∘ eqW.symm) =
        cleanEmb (Fin 2 ⊕ (Fin (seedLen (8 * t) (2 * t) (u + β)) ⊕ (Fin u ⊕ Fin β)))
          (Fin ((6 * t + 1) * (u + β) + 2)) := by
      unfold cleanEmb
      congr 1
      funext x v
      cases v <;> rfl
    simpa only [hemb] using hmap
  · rw [List.length_map]
    exact (length_flatMap_legal_le _).trans (Nat.mul_le_mul_left 3 (WG.length_fullW u β t hq))

/-- Combined temporary preparation and elementary gate count of the coherent circuit at
`t = 2 * n`. -/
lemma coherent_prep_add_ops_le {n q : ℕ} (hn : 4096 ≤ n) (hq : q ≤ n) :
    ((6 * (2 * n) + 1) * q + 2) + 3 * WG.opW (2 * n) q ≤ 4096 * n ^ 4 := by
  have h1 : (6 * (2 * n) + 1) * q + 2 ≤ 13 * (n * n) := by nlinarith
  have hq2 : q * q ≤ n * n := Nat.mul_le_mul hq hq
  have hn1 : 1 ≤ n := by omega
  have h3 : 3 * q * q + q ≤ 4 * (n * n) := by nlinarith
  have h4 : 8 * (2 * n) * (3 * q * q + q) + 2 ≤ 66 * (n * n * n) := by nlinarith
  have h5 : 8 * (2 * n) + 1 ≤ 17 * n := by omega
  have h6 : (8 * (2 * n) + 1) * (8 * (2 * n) * (3 * q * q + q) + 2) ≤ 1122 * (n * n * n * n) := by
    calc (8 * (2 * n) + 1) * (8 * (2 * n) * (3 * q * q + q) + 2)
        ≤ (17 * n) * (66 * (n * n * n)) := Nat.mul_le_mul h5 h4
      _ = 1122 * (n * n * n * n) := by ring
  have h7 : 8 * (2 * n) * q ≤ 16 * (n * n * n * n) := by nlinarith
  have hn2 : n * n ≤ n * n * n * n := by nlinarith
  have e4 : n ^ 4 = n * n * n * n := by ring
  rw [e4]
  unfold WG.opW
  nlinarith

/-- Full Lemma 5.2 in the form `BalancingStatementFull`. The proof chooses `C = 4096` and `K = 3`. -/
theorem balancingStatementFull : BalancingStatementFull := by
  refine ⟨4096, 3, by norm_num, ?_⟩
  intro l u β hl hb hlo hhi
  have hq : u + β ≠ 0 := by omega
  obtain ⟨gs, hElem, hMul, hLen⟩ := walsh_coherent_unitary_gates u β (tW l) hq
  refine ⟨seedLen (8 * tW l) (2 * tW l) (u + β), (6 * tW l + 1) * (u + β) + 2,
    walshUB u β hq (tW l), gs, ?_, ?_, ?_, hElem, hMul, ?_, ?_⟩
  · have hr := seedLen_le (n := l + 1) (q := u + β) (by omega)
    have hr' : ((seedLen (8 * tW l) (2 * tW l) (u + β) : ℕ) : ℝ) ≤ 68 * ((l : ℝ) + 1) ^ 3 := by
      unfold tW
      exact_mod_cast hr
    have hnn : (0 : ℝ) ≤ ((l : ℝ) + 1) ^ 3 := by positivity
    linarith
  · unfold tW
    set n := l + 1
    have hn : 4096 ≤ n := by omega
    have hq' : u + β ≤ n := by omega
    have h1 : (6 * (2 * n) + 1) * (u + β) + 2 ≤ 13 * (n * n) := by nlinarith
    have h2 : 13 * (n * n) ≤ n * (n * n) := by nlinarith
    have e3 : n ^ 3 = n * (n * n) := by ring
    omega
  · exact fun ω =>
      ⟨walshUB_mem_unitary hq _ ω, walshUB_real hq _ ω,
        walshUB_eq_alternatingWHT hq ω, walshUB_dyadic_denom hq ω⟩
  · rw [Circ.opCount_ofList]
    have hnat : ((6 * tW l + 1) * (u + β) + 2) + gs.length ≤ 4096 * (l + 1) ^ 4 := by
      unfold tW
      exact (Nat.add_le_add_left hLen _).trans
        (coherent_prep_add_ops_le (n := l + 1) (q := u + β) (by omega) (by omega))
    exact_mod_cast hnat
  · intro A
    have hb' : ((l + 1 : ℕ) : ℝ) ^ 5 ≤ (2 : ℝ) ^ β := by exact_mod_cast hb
    have hp := walshUB_cells_prob (u := u) (β := β) hq (n := l + 1)
      (by omega) (walsh_numeric_dim hl hlo) hb' (by omega) A
    have e : (1 + 1 / ((l : ℝ) + 1)) = 1 + 1 / ((l + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e]
    exact hp

/-- `BalancingStatementFull` strictly strengthens `BalancingStatementCommon`. -/
theorem balancingStatementCommon_of_full (h : BalancingStatementFull) :
    BalancingStatementCommon := by
  obtain ⟨C, K, hC, h⟩ := h
  refine ⟨C, K, hC, fun l u β hl hb hlo hhi => ?_⟩
  obtain ⟨r, t, V, gs, hr, ht, hV, hElem, hMul, hOps, hProb⟩ := h l u β hl hb hlo hhi
  refine ⟨r, t, V, gs, hr, ht, fun ω => ?_, hElem, hMul, hOps, hProb⟩
  obtain ⟨hU, hR, -, hD⟩ := hV ω
  refine ⟨hU, hR, fun x y => ?_⟩
  obtain ⟨c, hc⟩ := hD x y
  refine ⟨c, 0, (u + β) * (8 * (l + 1)), ?_⟩
  rw [hc, ← pow_mul]
  simp

/-- The common-layout statement `BalancingStatementCommon` follows from `balancingStatementFull`. -/
theorem balancingStatementCommon : BalancingStatementCommon :=
  balancingStatementCommon_of_full balancingStatementFull

/-- The measurement-free gate list of `BalancingStatementCommon` also satisfies `Implements`. -/
lemma implements_of_listOp_cleanEmb {P T : Type*} [Fintype P] [DecidableEq P]
    [Fintype T] [DecidableEq T] {gs : List (Gate (P ⊕ T))} {V : Op P}
    (h : Circ.listOp gs * cleanEmb P T = cleanEmb P T * V) :
    Implements (Circ.ofList gs) (cleanEmb P T) V :=
  implements_of_recs (Circ.recs_ofList gs) h

private def eFix (r u β t : ℕ) :
    ((Fin 2 ⊕ (Fin r ⊕ (Fin u ⊕ Fin β))) ⊕ Fin t) ≃
      ((Fin u ⊕ Fin β) ⊕ ((Fin 2 ⊕ Fin r) ⊕ Fin t)) where
  toFun
    | Sum.inl (Sum.inl k) => Sum.inr (Sum.inl (Sum.inl k))
    | Sum.inl (Sum.inr (Sum.inl s)) => Sum.inr (Sum.inl (Sum.inr s))
    | Sum.inl (Sum.inr (Sum.inr d)) => Sum.inl d
    | Sum.inr w => Sum.inr (Sum.inr w)
  invFun
    | Sum.inl d => Sum.inl (Sum.inr (Sum.inr d))
    | Sum.inr (Sum.inl (Sum.inl k)) => Sum.inl (Sum.inl k)
    | Sum.inr (Sum.inl (Sum.inr s)) => Sum.inl (Sum.inr (Sum.inl s))
    | Sum.inr (Sum.inr w) => Sum.inr w
  left_inv := by rintro ((k | s | d) | w) <;> rfl
  right_inv := by rintro (d | (k | s) | w) <;> rfl

/-- `BalancingStatementCommon` strictly strengthens `BalancingStatement`. -/
theorem balancingStatement_of_common (h : BalancingStatementCommon) : BalancingStatement := by
  obtain ⟨C, K, hC, h⟩ := h
  refine ⟨3 * C + 2, max K 3 + (⌈C⌉₊ + 3), by linarith, ?_⟩
  intro l u β hl hb hlo hhi
  obtain ⟨r, t, V, gs, hr, ht, hV, hElem, hMul, hOps, hProb⟩ := h l u β hl hb hlo hhi
  refine ⟨r, 2 + r + t, V, ?_, ?_, hV, ?_, hProb⟩
  · have hnn : (0 : ℝ) ≤ ((l : ℝ) + 1) ^ 3 := by positivity
    linarith
  · have hn2 : 2 ≤ l + 1 := by omega
    have hpow : (⌈C⌉₊ + 3 : ℕ) ≤ (l + 1) ^ (⌈C⌉₊ + 3) := by
      calc ⌈C⌉₊ + 3 ≤ 2 ^ (⌈C⌉₊ + 3) := Nat.le_of_lt (Nat.lt_two_pow_self)
        _ ≤ (l + 1) ^ (⌈C⌉₊ + 3) := Nat.pow_le_pow_left hn2 _
    set X : ℝ := ((l + 1 : ℕ) : ℝ) ^ max K 3
    have h1 : ((l + 1 : ℕ) : ℝ) ^ 3 ≤ X :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ l + 1 by omega)) (le_max_right K 3)
    have h2 : ((l + 1 : ℕ) : ℝ) ^ K ≤ X :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ l + 1 by omega)) (le_max_left K 3)
    have h1le : (1 : ℝ) ≤ X :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ l + 1 by omega))
    have hCceil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
    have hr' : (r : ℝ) ≤ (⌈C⌉₊ : ℝ) * X := by
      calc (r : ℝ) ≤ C * ((l : ℝ) + 1) ^ 3 := hr
        _ = C * ((l + 1 : ℕ) : ℝ) ^ 3 := by push_cast; rfl
        _ ≤ (⌈C⌉₊ : ℝ) * X :=
          mul_le_mul hCceil h1 (by positivity) (Nat.cast_nonneg _)
    have ht' : (t : ℝ) ≤ X :=
      (show (t : ℝ) ≤ ((l + 1 : ℕ) : ℝ) ^ K by exact_mod_cast ht).trans h2
    have hsumR : ((2 + r + t : ℕ) : ℝ) ≤ (((⌈C⌉₊ + 3) * (l + 1) ^ max K 3 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add,
        Nat.cast_ofNat, Nat.cast_pow]
      change (2 : ℝ) + (r : ℝ) + (t : ℝ) ≤ ((⌈C⌉₊ : ℝ) + 3) * X
      linarith
    have hsumNat : 2 + r + t ≤ (⌈C⌉₊ + 3) * (l + 1) ^ max K 3 := by exact_mod_cast hsumR
    calc 2 + r + t ≤ (⌈C⌉₊ + 3) * (l + 1) ^ max K 3 := hsumNat
      _ ≤ (l + 1) ^ (⌈C⌉₊ + 3) * (l + 1) ^ max K 3 := Nat.mul_le_mul_right _ hpow
      _ = (l + 1) ^ (max K 3 + (⌈C⌉₊ + 3)) := by rw [← pow_add, add_comm (⌈C⌉₊ + 3)]
  · intro ω
    let pWires : List ((Fin u ⊕ Fin β) ⊕ ((Fin 2 ⊕ Fin r) ⊕ Fin t)) :=
      Sum.inr (Sum.inl (Sum.inl 0)) ::
        ((List.finRange r).filter fun s => ω s).map fun s => Sum.inr (Sum.inl (Sum.inr s))
    let pL : List (Gate ((Fin u ⊕ Fin β) ⊕ ((Fin 2 ⊕ Fin r) ⊕ Fin t))) := pWires.map Gate.x
    let gsω : List (Gate ((Fin u ⊕ Fin β) ⊕ ((Fin 2 ⊕ Fin r) ⊕ Fin t))) :=
      pL ++ gs.map (Gate.map (eFix r u β t)) ++ pL.reverse
    have hpNodup : pWires.Nodup := by
      rw [List.nodup_cons]
      refine ⟨by simp, List.Nodup.map (fun s s' h => by simpa using h) ?_⟩
      exact (List.nodup_finRange _).filter _
    have hpClass : ∀ g ∈ pL, Circ.Classical g := by
      intro g hg
      simp only [pL, List.mem_map] at hg
      obtain ⟨w, _, rfl⟩ := hg
      trivial
    have hpLen : pL.length ≤ r + 1 := by
      simp only [pL, pWires, List.length_map, List.length_cons]
      have := List.length_filter_le (fun s => ω s) (List.finRange r)
      simp only [List.length_finRange] at this
      omega
    have hcard : Fintype.card ((Fin 2 ⊕ Fin r) ⊕ Fin t) = 2 + r + t := by
      simp [Fintype.card_sum, Fintype.card_fin]
    let eT : ((Fin 2 ⊕ Fin r) ⊕ Fin t) ≃ Fin (2 + r + t) := Fintype.equivFinOfCardEq hcard
    refine ⟨(Circ.ofList gsω).map (Sum.map id eT), ?_, ?_, ?_⟩
    · have hpElem : (Circ.ofList pL).Elem := Circ.elem_ofList fun g hg => by
        simp only [pL, List.mem_map] at hg
        obtain ⟨w, _, rfl⟩ := hg
        trivial
      have hpRevElem : (Circ.ofList pL.reverse).Elem := Circ.elem_ofList fun g hg => by
        simp only [List.mem_reverse, pL, List.mem_map] at hg
        obtain ⟨w, _, rfl⟩ := hg
        trivial
      have hgsElem : (Circ.ofList (gs.map (Gate.map (eFix r u β t)))).Elem := by
        simpa [Circ.map_ofList] using hElem.map (eFix r u β t).injective
      have hAll : (Circ.ofList gsω).Elem := by
        simpa only [gsω, Circ.ofList_append] using (hpElem.seq hgsElem).seq hpRevElem
      exact hAll.map (Sum.map_injective.2 ⟨Function.injective_id, eT.injective⟩)
    · set G : Bits (Fin u ⊕ Fin β) → Bits ((Fin 2 ⊕ (Fin r ⊕ (Fin u ⊕ Fin β))) ⊕ Fin t) :=
        fun y => Sum.elim (Sum.elim WG.fwdμ (Sum.elim ω y)) fun _ => false
      have hJ : Circ.listOp gs * bemb G = bemb G * V ω := by
        have e1 : bemb G =
            cleanEmb (Fin 2 ⊕ (Fin r ⊕ (Fin u ⊕ Fin β))) (Fin t) *
              bemb (fun y : Bits (Fin u ⊕ Fin β) =>
                (Sum.elim WG.fwdμ (Sum.elim ω y) : Bits (Fin 2 ⊕ (Fin r ⊕ (Fin u ⊕ Fin β))))) := by
          rw [cleanEmb, bemb_mul_bemb]
          rfl
        rw [e1, ← Matrix.mul_assoc, hMul, Matrix.mul_assoc, modeSelect_eq_msBlk,
          WG.msBlk_mul_bemb_fix, WG.modeOp_fwd, ← Matrix.mul_assoc]
      have hR := listOp_map_equiv_mul_bemb (eFix r u β t) gs G _ hJ
      have hP : Circ.listOp pL * cleanEmb (Fin u ⊕ Fin β) ((Fin 2 ⊕ Fin r) ⊕ Fin t) =
          bemb fun y => G y ∘ (eFix r u β t).symm := by
        rw [Circ.listOp_classical _ hpClass, cleanEmb, mono_one_mul_bemb']
        congr 1
        funext y v
        dsimp only [Function.comp_apply, pL]
        rw [WG.listFn_xs pWires hpNodup]
        rcases v with d | (k | s) | w
        · simp [pWires, G, eFix]
        · simp only [pWires, G, eFix, List.mem_cons, List.mem_map, List.mem_filter,
            List.mem_finRange, true_and]
          simp [WG.fwdμ]
        · simp only [pWires, G, eFix, List.mem_cons, List.mem_map, List.mem_filter,
            List.mem_finRange, true_and]
          simp
        · simp [pWires, G, eFix]
      have hMulω : Circ.listOp gsω * cleanEmb (Fin u ⊕ Fin β) ((Fin 2 ⊕ Fin r) ⊕ Fin t) =
          cleanEmb (Fin u ⊕ Fin β) ((Fin 2 ⊕ Fin r) ⊕ Fin t) * V ω := by
        rw [Circ.listOp_append, Circ.listOp_append, Matrix.mul_assoc, Matrix.mul_assoc, hP, hR,
          ← Matrix.mul_assoc, ← hP, ← Matrix.mul_assoc, listOp_reverse_mul_self hpClass,
          Matrix.one_mul]
      exact Batch.implements_mapT (implements_of_listOp_cleanEmb hMulω) eT.injective
    · rw [Circ.opCount_map, Circ.opCount_ofList]
      simp only [gsω, List.length_append, List.length_map, List.length_reverse]
      rw [Circ.opCount_ofList] at hOps
      have hlen : (pL.length + gs.length + pL.length : ℕ) ≤ 2 * (r + 1) + gs.length := by omega
      have hlenR : ((pL.length + gs.length + pL.length : ℕ) : ℝ) ≤
          2 * ((r : ℝ) + 1) + (gs.length : ℝ) := by exact_mod_cast hlen
      have hgsR : (gs.length : ℝ) ≤ C * ((l : ℝ) + 1) ^ 4 := by
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        have hOps' : (t : ℝ) + (gs.length : ℝ) ≤ C * ((l : ℝ) + 1) ^ 4 := by
          simpa [Nat.cast_add] using hOps
        linarith
      have h34 : ((l : ℝ) + 1) ^ 3 ≤ ((l : ℝ) + 1) ^ 4 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have h14 : (1 : ℝ) ≤ ((l : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith

/-- `BalancingStatementFull` strictly strengthens `BalancingStatement`. -/
theorem balancingStatement_of_full (h : BalancingStatementFull) : BalancingStatement :=
  balancingStatement_of_common (balancingStatementCommon_of_full h)

end Round

end Graded
