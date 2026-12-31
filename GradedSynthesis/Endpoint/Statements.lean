import GradedSynthesis.Endpoint.Counts
import GradedSynthesis.Prob.FinLaw
import GradedSynthesis.Haar.Fnorm

/-!
# Statements of the results

The endpoints collect the proved forms in `Endpoint/Results.lean` and `Endpoint/Implemented.lean`.
Under the approximation and size hypotheses of `VolumeStatement`, `VolumeStatement` bounds the number of refined branch rays by a lower bound
`2^(c N² ℓ)` above a threshold. The proof uses `c = 1/8` and threshold `64`. The paper gives
the log bound `N² ℓ / 4 − N` for a serving set.

* `CompilerOutputStatement` (**Theorem 2.2**, the returned circuit): for `N ≥ 2`, `p ≥ 1` and every matrix `M` within
  `ρ = 2^{−p−6}` of a unitary, one elementary circuit with the bounds of Eqs. (5)–(7) at `ℓ = p`
  has full-output error at most `2^{−p}` for **every** unitary within `ρ` of `M`.
  `upper_of_compilerOutput` deduces `UpperStatement`. Proved as `compilerOutputStatement`; the
  classical algorithm, its dyadic inputs and its cost are the subject of `Algo.X.ImplSpec` and
  `Algo.X.ImplSpecNP` (`implementedCompilerStatement`, `implementedCompilerStatementNP`).
* `FixedAccuracyStatement` (**approximation and global modes in Proposition 3.1**): `d₀ = 2^{4095}`, `c = 2^{−10}`, for at least 4095 data wires and targets of norm at most `c`, actual blocks
  within `c/4` (Eq. (42)), and the coherent selection of `m = 2^L` programs with forward,
  adjoint and disabled modes (`modeSelect`) satisfying the record property (39) with the counts of
  Eqs. (43)–(44). For at least 4095 data wires, `Precision.BinSelectStatement`
  covers `m ≥ 1` targets of norm at most `c` and arbitrary mode tables (Eq. (41)).
* For `l ≥ 4095`, `(l+1)^5 ≤ 2^β` and `l ≤ 2(u+β) ≤ 2l`, `BalancingStatement`
  (Lemma 5.2) gives both cell bounds (92)–(93) jointly with probability at least
  `1/2` for two independent samples. See `Round.balancingStatement`.
* `PackingStatement` (Lemma 6.2) assumes rational `0 < θ < 1`, sufficiently large `Q = √(Mh)`
  and `h ≤ Q^{1−θ}`. Then `Bank.packingStatement` gives `M` edge-disjoint induced
  matchings of size `h` with `R ≤ (1 + O(Q^{−γ})) Q` vertices on each side.
  Routing and successful search have their own hypotheses in `Bank.exists_routed_bank`
  and `BankD.searchBank_spec`.
* `VolumeStatement` gives a thresholded variant of Lemma 10.1 for static adaptive circuits.
  `LowerStatement` assumes static `Circ.Elem` with five primitive one-qubit Cliffords and simultaneous `Tb, Gb, Wb` caps.
  Both use the data channel (`AdaptiveCircuit.Approximates`). The corresponding theorems are
  `volumeStatement` and `lowerStatement`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace Graded

/-! ### Theorem 2.2 -/

/-- **The circuit of Theorem 2.2.** One constant `C` such that for all `N ≥ 2`, `p ≥ 1` and every
`N × N` matrix `M` within `ρ = 2^{−p−6}` of a unitary `U₀`, there is a witness for `U₀` with the
bounds of Eqs. (5)–(7) at `ℓ = p` whose channel is within `2^{−p}` of every unitary `U` with
`‖M − U‖ ≤ ρ`.

The count here is that of the Toffoli instructions; `Graded.compilerOutputStatementCliffordT` gives
the bounds for the `T` count of the paper. -/
def CompilerOutputStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ p : ℕ, 1 ≤ p → ∀ M : Matrix (Fin N) (Fin N) ℂ,
    ∀ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
      ∃ w : GradedWitness N U₀ ((1 / 2 : ℝ) ^ p), SimBounds C p w ∧
        ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
          DiamondLE (w.V * dataEmb N w.n w.A) (dataEmb N w.n w.A * U) ((1 / 2 : ℝ) ^ p)

/-- Theorem 2.2 gives the upper bounds of Theorem 2.1 at integer precision (take `M = U`). -/
theorem upper_of_compilerOutput (h : CompilerOutputStatement) : UpperStatement := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun N hN p hp U hU => ?_⟩
  obtain ⟨w, hw, -⟩ := h N hN p hp U U hU (by rw [sub_self, norm_zero]; positivity)
  exact ⟨w, hw⟩

/-! ### Proposition 3.1 -/

/-- One mode of a program: on the two mode wires, `(true, false)` is the forward mode,
`(false, true)` the adjoint mode, and the other two values disable the program. -/
noncomputable def modeOp {R : Type*} [Fintype R] [DecidableEq R] (W : Op R) (μ : Bits (Fin 2)) :
    Op R :=
  if μ 0 = true ∧ μ 1 = false then W else if μ 0 = false ∧ μ 1 = true then Wᴴ else 1

/-- **The coherent selection with modes** of the family `W`: mode wires, label wires `Fin L`,
target wires `R`. -/
noncomputable def modeSelect {L : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (W : Bits (Fin L) → Op R) : Op (Fin 2 ⊕ (Fin L ⊕ R)) :=
  selectOp (L := 2) fun μ => modeOp (selectOp W) μ

/-- **Approximation and global modes in Proposition 3.1.** There are a constant `C`, a persistent work size `work q ≤ C 2^q` for
`q` data qubits, and a program `prog D A` (a unitary on the data wires `D` and the work) for
every target, such that, for `d = 2^{|D|} ≥ 2^{4095}`:

* every target with `‖A‖ ≤ c = 2^{−10}` has actual block within `c/4` (Eq. (42));
* for every label width `L` (`m = 2^L` programs) and targets of norm at most `c`, one elementary
  circuit implements the selection with forward, adjoint and disabled modes in the sense of
  Eq. (39), with at most `C d √m` Toffolis on every record, at most `C d √m` qubits, and at most
  `C d² m / log₂ (2 + d m)` operations, counting the preparation of its temporary qubits
  (Eqs. (43)–(44)). -/
def FixedAccuracyStatement : Prop :=
  ∃ (C : ℝ) (work : ℕ → ℕ)
    (prog : ∀ (D : Type) [Fintype D] [DecidableEq D],
      Matrix (Bits D) (Bits D) ℂ → Op (D ⊕ Fin (work (Fintype.card D)))),
    0 < C ∧
    (∀ q, (work q : ℝ) ≤ C * 2 ^ q) ∧
    (∀ (D : Type) [Fintype D] [DecidableEq D] (A : Matrix (Bits D) (Bits D) ℂ),
      prog D A ∈ Matrix.unitaryGroup (Bits (D ⊕ Fin (work (Fintype.card D)))) ℂ) ∧
    (∀ (D : Type) [Fintype D] [DecidableEq D], 4095 ≤ Fintype.card D →
      ∀ A : Matrix (Bits D) (Bits D) ℂ, ‖A‖ ≤ (2⁻¹ : ℝ) ^ 10 →
        ‖(cleanEmb D (Fin (work (Fintype.card D))))ᴴ * prog D A *
            cleanEmb D (Fin (work (Fintype.card D))) - A‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4) ∧
    (∀ (D : Type) [Fintype D] [DecidableEq D], 4095 ≤ Fintype.card D →
      ∀ (L : ℕ) (tgt : Bits (Fin L) → Matrix (Bits D) (Bits D) ℂ),
        (∀ x, ‖tgt x‖ ≤ (2⁻¹ : ℝ) ^ 10) →
        ∃ (t : ℕ) (cs : Circ ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (work (Fintype.card D))))) ⊕ Fin t)),
          cs.Elem ∧
          Implements cs
            (cleanEmb (Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (work (Fintype.card D))))) (Fin t))
            (modeSelect fun x => prog D (tgt x)) ∧
          (cs.tofCount : ℝ) ≤ C * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
          (Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (work (Fintype.card D))))) ⊕ Fin t) : ℝ) ≤
            C * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
          ((t + cs.opCount : ℕ) : ℝ) ≤
            C * (((2 : ℝ) ^ Fintype.card D) ^ 2 * 2 ^ L /
              Real.logb 2 (2 + 2 ^ Fintype.card D * 2 ^ L)))

/-! ### Lemma 5.2 -/

/-- The uniform law on `r` random bits. -/
noncomputable def bitsLaw (r : ℕ) : FinLaw (Bits (Fin r)) where
  w _ := 1 / 2 ^ r
  nonneg _ := by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp

/-- Cell `(i, h)` of a matrix on `u + β` qubits: the block on the last `β` qubits between the
values `i, h` of the first `u` qubits. -/
def cell {u β : ℕ} (M : Op (Fin u ⊕ Fin β)) (i h : Bits (Fin u)) : Op (Fin β) :=
  Matrix.of fun y y' => M (Sum.elim i y) (Sum.elim h y')

/-- `τ_z(A) = ‖A‖_F / √z` for a matrix of order `z`. -/
noncomputable def tauNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  fnorm A / Real.sqrt (Fintype.card ι)

/-- A complex dyadic matrix: every entry is `(a + b i) / 2^k` with integers `a, b`. -/
def IsDyadicMat {ι : Type*} (M : Matrix ι ι ℂ) : Prop :=
  ∀ x y, ∃ (a b : ℤ) (k : ℕ), M x y = ((a : ℂ) + b * Complex.I) / 2 ^ k

/-- **Lemma 5.2.** For `d = 2^l ≥ 2^{4095}`, `n = l + 1`, and `z = D b` with `D = 2^u`,
`b = 2^β ≥ n⁵` and `d^{1/2} ≤ z ≤ d`, there is a random real orthogonal matrix `V ω` with dyadic
entries, drawn with `r ≤ C n³` random bits and implemented by an elementary circuit with at most
`C n⁴` operations and at most `n^K` temporary qubits, such that for every complex matrix `A` of
order `z` two independent samples satisfy the cell bounds of Eqs. (92)–(93) with probability at
least `1/2`. -/
def BalancingStatement : Prop :=
  ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ l u β : ℕ, 4095 ≤ l → (l + 1) ^ 5 ≤ 2 ^ β →
    l ≤ 2 * (u + β) → u + β ≤ l →
    ∃ (r t : ℕ) (V : Bits (Fin r) → Op (Fin u ⊕ Fin β)),
      (r : ℝ) ≤ C * (l + 1) ^ 3 ∧ t ≤ (l + 1) ^ K ∧
      (∀ ω, V ω ∈ Matrix.unitaryGroup (Bits (Fin u ⊕ Fin β)) ℂ ∧
        (∀ x y, (V ω x y).im = 0) ∧ IsDyadicMat (V ω)) ∧
      (∀ ω, ∃ c : Circ ((Fin u ⊕ Fin β) ⊕ Fin t), c.Elem ∧
        Implements c (cleanEmb (Fin u ⊕ Fin β) (Fin t)) (V ω) ∧
        (c.opCount : ℝ) ≤ C * (l + 1) ^ 4) ∧
      ∀ A : Op (Fin u ⊕ Fin β),
        (1 / 2 : ℝ) ≤ ((bitsLaw r).prod (bitsLaw r)).P
          {ω | ∀ i h : Bits (Fin u),
            ‖cell (V ω.1 * A * (V ω.2)ᴴ) i h‖ ≤ 16 / Real.sqrt (2 ^ u) * ‖A‖ ∧
            tauNorm (cell (V ω.1 * A * (V ω.2)ᴴ) i h) ≤
              (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt (2 ^ u) * tauNorm A}

/-! ### Lemma 6.2 -/

/-- `M` matchings of size `h` between two sides of `R` vertices, given by their endpoints: each
is a matching, distinct matchings share no edge, and each is induced in the union of all of them
(no edge of the union joins a left endpoint of a matching to a right endpoint of another of its
edges). -/
structure InducedMatchings (R M h : ℕ) where
  left : Fin M → Fin h → Fin R
  right : Fin M → Fin h → Fin R
  left_inj : ∀ a, Function.Injective (left a)
  right_inj : ∀ a, Function.Injective (right a)
  disjoint : ∀ a b i j, left a i = left b j → right a i = right b j → a = b ∧ i = j
  induced : ∀ a b i j k, left b k = left a i → right b k = right a j → i = j

/-- **Lemma 6.2, the graph.** For every rational `0 < θ < 1` there are `γ > 0`, `C` and `Q₀` such
that whenever `Q = √(M h) ≥ Q₀` and `h ≤ Q^{1−θ}`, some `R` with `Q ≤ R ≤ (1 + C Q^{−γ}) Q` carries
`M` edge-disjoint induced matchings of size `h` (Eq. (176)). -/
def PackingStatement : Prop :=
  ∀ θ : ℚ, 0 < θ → θ < 1 → ∃ γ C Q₀ : ℝ, 0 < γ ∧ ∀ M h : ℕ,
    Q₀ ≤ Real.sqrt (M * h) → (h : ℝ) ≤ Real.sqrt (M * h) ^ (1 - (θ : ℝ)) →
    ∃ R : ℕ, Real.sqrt (M * h) ≤ R ∧
      (R : ℝ) ≤ (1 + C * Real.sqrt (M * h) ^ (-γ)) * Real.sqrt (M * h) ∧
      Nonempty (InducedMatchings R M h)

/-! ### Section 10 -/

/-- An adaptive circuit for `N`-dimensional inputs: data qubits `Fin n` carrying the input in
binary, and further wires `A` (persistent work) and `T` (temporaries) starting in `|0⟩`. -/
structure AdaptiveCircuit (N : ℕ) where
  n : ℕ
  A : Type
  T : Type
  [instFA : Fintype A]
  [instDA : DecidableEq A]
  [instFT : Fintype T]
  [instDT : DecidableEq T]
  circ : Circ ((Fin n ⊕ A) ⊕ T)
  dim_le : N ≤ 2 ^ n

attribute [instance] AdaptiveCircuit.instFA AdaptiveCircuit.instDA AdaptiveCircuit.instFT
  AdaptiveCircuit.instDT

namespace AdaptiveCircuit

variable {N : ℕ} (a : AdaptiveCircuit N)

/-- The input embedding: the index in binary on the data qubits, all other wires zero. -/
noncomputable def inEmb : Matrix (Bits ((Fin a.n ⊕ a.A) ⊕ a.T)) (Fin N) ℂ :=
  cleanEmb (Fin a.n ⊕ a.A) a.T * dataEmb N a.n a.A

/-- The basis state with data `x` and value `v` on the other wires. -/
def joinBits (x : Bits (Fin a.n)) (v : Bits (a.A ⊕ a.T)) : Bits ((Fin a.n ⊕ a.A) ⊕ a.T) :=
  Sum.elim (Sum.elim x (v ∘ Sum.inl)) (v ∘ Sum.inr)

/-- **The refined branches**: for each complete record and each value of the wires other than
the data (measured in the computational basis before they are discarded), the map from the input
to the unnormalised data output. -/
noncomputable def branch (i : Fin a.circ.recs.length) (v : Bits (a.A ⊕ a.T)) :
    Matrix (Bits (Fin a.n)) (Fin N) ℂ :=
  Matrix.of fun x j => (a.circ.recs.get i * a.inEmb) (a.joinBits x v) j

/-- The ideal data output `ρ ↦ (J_N U) ρ (J_N U)ᴴ`. -/
noncomputable def ideal (U : Matrix (Fin N) (Fin N) ℂ) : Matrix (Bits (Fin a.n)) (Fin N) ℂ :=
  bemb (fun i : Fin N => binEnc a.n i) * U

/-- **The data output channel is within `ε` of `U` in diamond norm**, with an arbitrary finite
reference. The channel has the refined branches as Kraus operators. -/
def Approximates (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin N × Fin k) (Fin N × Fin k) ℂ), TraceNormLE X 1 →
    TraceNormLE ((∑ i, ∑ v, (a.branch i v ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X *
        (a.branch i v ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ) -
      (a.ideal U ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X *
        (a.ideal U ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ) ε

/-- The projector onto the normalised output state of a branch on the maximally entangled input,
with the second register as reference; it determines the state up to phase. -/
noncomputable def rayOf {n : ℕ} (K : Matrix (Bits (Fin n)) (Fin N) ℂ) :
    Matrix (Bits (Fin n) × Fin N) (Bits (Fin n) × Fin N) ℂ :=
  Matrix.of fun p q => K p.1 p.2 * star (K q.1 q.2) / ((∑ x, ∑ j, ‖K x j‖ ^ 2 : ℝ) : ℂ)

/-- The normalised branch states, up to phase, of the nonzero refined branches. -/
def rays : Set (Σ n : ℕ, Matrix (Bits (Fin n) × Fin N) (Bits (Fin n) × Fin N) ℂ) :=
  {s | ∃ i v, a.branch i v ≠ 0 ∧ s = ⟨a.n, rayOf (a.branch i v)⟩}

/-- Toffolis on the most expensive record. -/
def tofCount : ℕ := a.circ.tofCount

/-- Allocated qubits. -/
def width : ℕ := Fintype.card ((Fin a.n ⊕ a.A) ⊕ a.T)

/-- Elementary operations: preparations of the qubits not carrying the input, and the gates and
measurements on the most expensive record. -/
def gateCount : ℕ := (a.n - Nat.clog 2 N) + Fintype.card a.A + Fintype.card a.T + a.circ.opCount

end AdaptiveCircuit

/-- **Thresholded variant of Lemma 10.1** for `N ≥ 2` and `0 < ε ≤ 1/2`. If adaptive circuits approximate every unitary of dimension `N` to diamond
error `ε ≤ 1/2`, the normalised refined branch states (up to phase) number at least
`2^{c N² ℓ}`: every finite set containing them all is that large. Stated for `N² ℓ ≥ L₀`. -/
def VolumeStatement : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).Approximates U ε) →
      ∀ S : Finset (Σ n : ℕ, Matrix (Bits (Fin n) × Fin N) (Bits (Fin n) × Fin N) ℂ),
        (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).rays ⊆ ↑S) →
        (2 : ℝ) ^ (c * (N : ℝ) ^ 2 * ell ε) ≤ S.card

/-- Static five-generator `Circ.Elem` variant for `N ≥ 2` and `0 < ε ≤ 1/2`. If these fixed-wire
circuits approximate every unitary of dimension `N` to diamond error `ε ≤ 1/2`, with common bounds
`T, G, W` on the Toffoli count, the number of operations and the width, then `T ≥ c (N √ℓ + ℓ)`
(Eq. (317)), `G ≥ c (N² ℓ / log₂ (2 + N ℓ) + ℓ)` (Eq. (318)) and `W² + W T ≥ c N² ℓ`
(Eq. (321)), for `N² ℓ ≥ L₀`. These are the bounds of Proposition 10.4 for circuits of Clifford and
Toffoli gates; `Graded.LowerStatementCliffordT` has the `T` count of the paper. -/
def LowerStatement : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).gateCount : ℝ) ≤ Gb ∧ ((F U).width : ℝ) ≤ Wb) →
      c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb ∧
      c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb ∧
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb

end Graded
