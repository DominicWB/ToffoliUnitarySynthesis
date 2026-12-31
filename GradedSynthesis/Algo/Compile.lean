import GradedSynthesis.Algo.Sizes
import GradedSynthesis.Algo.Chain
import GradedSynthesis.Algo.Statement

/-!
# The compiler (Section 8)

**Charges.** Every step of the compiler is charged in bit operations:

* the coins (one operation each, `Algo/Rnd.lean`);
* the **exact tests** at their actual cost: the PSD test `Psd.psdQ` of the integer matrix
  `hintF` (`Algo/NormTest.lean`) is charged `Psd.psdCost` of that matrix, the operation count of
  the elimination weighted by the bit lengths of the rationals it produces (`Algo/PsdSize.lean`);
* the remaining arithmetic in the cost model "one arithmetic operation on integers of at most
  `s` bits costs `cQ s = 16 (s + 1)³`", with explicit operation counts and with sizes given by the
  bounds of Eq. (246) (`Algo/Sizes.lean`): the basis words and the products `V A W†` at a node
  (`nodeArith`), all internal blocks and leaf strings of an attempt (`attArith`), the residual
  update (`resArith`), the initial target (`initC`), the enclosure `c̃` (`ctC`) and the public data
  (`pubC`).

**The algorithm** (`compile`). On input `N, p, M` and a cap `m` (on the rounds of every search
loop) with `l = q(N)`: charge the public data, `c̃` and the initial target
`A₀ = c̃ (1 − 2^{−p−6}) Pad(M)`; then run the `P = 2^{k+1}` stages of `Algo/Stage.lean` on the
relabelled target, with the charges above; return the list of descriptions.

**The root exponent** `Er = max(2p + 23 + |M|, eB (k + 1))`: the initial target and all
residual targets are aligned to the common denominator `2^{Er}` (`inv_init`, `inv_next`).

* `outs_compile`, `compile_sound`: soundness of every returned description;
* `compile_fail`: the probability of returning nothing is at most `P (nodes + 1) 2^{−m}`;
* `compile_ecost`: the expected cost is at most the public charges plus `P` times the stage bound
  `Bst` and one residual update (`resArith`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

open Round Sec5 Depth Prog Precision Upper

/-! ### Thresholds and charges -/

/-- `∑_{i<j} u_i`. -/
def sumU (l j : ℕ) : ℕ := ∑ i ∈ Finset.range j, uu l i

/-- `∑_{i<j} f(u_i)`. -/
def sumF (l j : ℕ) : ℕ := ∑ i ∈ Finset.range j, ff (uu l i)

/-- Numerator of `a²` at height `h` (`a_j² = 2^{12 j + Σ u_i} / 2^{20 + 2 Σ f_i}`). -/
def aNum (l h : ℕ) : ℕ := 2 ^ (12 * (kk l + 1 - h) + sumU l (kk l + 1 - h))

/-- Denominator of `a²` at height `h`. -/
def aDen (l h : ℕ) : ℕ := 2 ^ (20 + 2 * sumF l (kk l + 1 - h))

/-- Operations for evaluating one basis word: `16 t` layers, each a product of matrices of order
at most `2^{l+1}`, counted generously. -/
def wordOps (l : ℕ) : ℕ := 32 * tW l * (2 ^ (l + 1)) ^ 3

/-- **The arithmetic of one draw at a node** at height `h + 1`: two words, the products `V A W†`,
the cell scalings and the Frobenius sums, on numbers of at most `Et + wT + EW` bits. -/
noncomputable def nodeArith (l Er h : ℕ) : ℕ :=
  (2 * wordOps l + 4 * ((shp l).dim (h + 1)) ^ 3) * Psd.cQ (Et l Er h + wT l Er h + EW l)

/-- **The arithmetic of one attempt**: at every internal node the at most `12 s + 16` products
of the map `𝒢` and the two basis changes on matrices of order at most `2d`, and the rounding
and encoding of every leaf coordinate. -/
noncomputable def attArith (l Er : ℕ) : ℕ :=
  nodes l (kk l + 1) * (12 * 2 ^ l + 16) * (2 * 2 ^ l) ^ 3 *
      Psd.cQ (eB l (kk l + 1) + wB l Er (kk l + 1) + 2 * EW l) +
    leaves l (kk l + 1) * Fintype.card (LQ (shp l)) * Psd.cQ (wT l Er 0 + gridExp l + 1)

/-- **The residual update** `2 (A − B)` at the common exponent. -/
noncomputable def resArith (l Er : ℕ) : ℕ :=
  (2 ^ l) ^ 2 * Psd.cQ (Er + wB l Er (kk l + 1) + 4)

/-- The public data of the layout: dimensions, colours, the field (enumeration of binary
polynomials with trial division), the graphs and the thresholds. -/
def pubC (l : ℕ) : ℕ := (2 ^ l) ^ 4

/-- The enclosure of `2s` to `p + 17` bits by bisection, each step evaluating a fixed integer
polynomial of degree `3216` at a dyadic of `p + 18` bits. -/
def ctC (p : ℕ) : ℕ := (p + 18) * 3217 * Psd.cQ (3217 * (p + 20))

/-- The initial target: `4^l` products of entries of at most `p + |M| + 30` bits. -/
def initC (l p S : ℕ) : ℕ := (2 ^ l) ^ 2 * Psd.cQ (4 * (p + S + 30))

/-- The exponent of the initial target. -/
def E0 (p S : ℕ) : ℕ := 2 * p + 23 + S

/-- **The common exponent of all root targets.** -/
noncomputable def Er (l p S : ℕ) : ℕ := max (E0 p S) (eB l (kk l + 1))

section Layout

variable {l : ℕ} (hl : 4095 ≤ l)

/-- **The charge of one draw at a node**: the arithmetic and the actual cost of the exact
operator-norm tests of all cell targets. -/
noncomputable def tcC (E : ℕ) (h : ℕ) (A : Mat (shp l) (h + 1)) (sd : SeedPair (walshFam l) h) : ℕ :=
  nodeArith l E h + ∑ c : Cell (shp l) h, Psd.psdCost _
    (Psd.ofInt (hintF (Round.tgt (alS l) (nodeT hl sd) A c) (Et l E h) (aNum l h) (aDen l h)))

/-- **The charge of one attempt**: the arithmetic and the actual cost of the exact root test
`‖B − A‖ ≤ c/4` (`(c/4)² = 1/2^{24}`) on the actual block. -/
noncomputable def acC (E : ℕ) (S : STree (walshFam l) (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (ω : Om (shp l) (kk l + 1)) : ℕ :=
  attArith l E + Psd.psdCost _ (Psd.ofInt (hintF
    (blk (gS l) (alS l) (kk l + 1) (basesT hl _ S) A ω - A) E 1 (2 ^ 24)))

/-- The charge of one residual update. -/
noncomputable def rcC (E : ℕ) (_A : Mat (shp l) (kk l + 1)) (_x : FDesc (walshFam l) (kk l + 1)) :
    ℕ := resArith l E

/-- A default description (never returned at an index in use). -/
def dfltD (F : SeedFamily l) : (h : ℕ) → FDesc F h
  | 0 => fun _ => false
  | h + 1 => ((fun _ => false, fun _ => false), fun _ => dfltD F h)

/-- The invariant of the root targets: within the envelope `c` and aligned at exponent `E`. -/
def Inv (E : ℕ) (A : Mat (shp l) (kk l + 1)) : Prop := ‖A‖ ≤ 2⁻¹ ^ 10 ∧ MGD E (E + 1) A

/-- The invariant of the targets of the basis search. -/
def Adm (E : ℕ) (h : ℕ) (A : Mat (shp l) h) : Prop :=
  h ≤ kk l + 1 ∧ ‖A‖ ≤ aS l h ∧ tau ((shp l).dim h) A ≤ tauS l h ∧ MGD (Et l E h) (Et l E h + 1) A

end Layout

/-- The layout of the interface. -/
lemma hlN (N : ℕ) : 4095 ≤ Fintype.card (Fin (qOf N)) := by
  rw [Fintype.card_fin, qOf]; exact le_max_left _ _

/-- **The enclosure `c̃`** of `2s = 2 sin(π/6434)` at `p + 17` bits, from below. -/
noncomputable def ctil (p : ℕ) : ℝ := (⌊2 * sAmp * 2 ^ (p + 17)⌋ : ℝ) / 2 ^ (p + 17)

/-- **The compiler.** -/
noncomputable def compile : Alg := fun N p M m =>
  Rnd.tick (pubC (Fintype.card (Fin (qOf N))) + ctC p + initC (Fintype.card (Fin (qOf N))) p M.size)
    (Rnd.bind (stages (hlN N) (walshFam _)
      (tcC (hlN N) (Er (Fintype.card (Fin (qOf N))) p M.size))
      (acC (hlN N) (Er (Fintype.card (Fin (qOf N))) p M.size))
      (rcC (Er (Fintype.card (Fin (qOf N))) p M.size)) m (2 ^ (kOf p + 1))
      (trI (Fin (qOf N)) (hlN N) (initT p (ctil p) M.val)))
      fun o => Rnd.ret (o.map fun xs => fun j => xs.getD j (dfltD (walshFam _) _)))

/-! ### Soundness -/

lemma ctil_spec (p : ℕ) :
    (1 - (2⁻¹ : ℝ) ^ (p + 6)) * (2 * sAmp) ≤ ctil p ∧ ctil p ≤ 2 * sAmp := by
  have hs := amp_choice
  unfold cRad at hs
  have h2 : (0 : ℝ) < 2 ^ (p + 17) := by positivity
  have hfl1 := Int.floor_le (2 * sAmp * 2 ^ (p + 17))
  have hfl2 := Int.lt_floor_add_one (2 * sAmp * 2 ^ (p + 17))
  unfold ctil
  constructor
  · rw [le_div_iff₀ h2]
    have e1 : (2⁻¹ : ℝ) ^ (p + 6) * 2 ^ (p + 17) = 2 ^ 11 := by
      rw [show p + 17 = (p + 6) + 11 by ring, pow_add (2 : ℝ) (p + 6) 11, ← mul_assoc, ← mul_pow]
      norm_num
    have e2 : (2 : ℝ) ^ 11 * (2⁻¹ ^ 10 / 2) = 1 := by norm_num
    nlinarith
  · rw [div_le_iff₀ h2]; exact hfl1

lemma outs_compile {N p : ℕ} {M : InMat N} {m : ℕ} {o : Out N}
    (h : Rnd.Outs (compile N p M m) (some o)) :
    ∃ xs, xs.length = 2 ^ (kOf p + 1) ∧
      ChainOK (hlN N) (walshFam _) (trI (Fin (qOf N)) (hlN N) (initT p (ctil p) M.val)) xs ∧
      o = fun j => xs.getD j (dfltD (walshFam _) _) := by
  simp only [compile, Rnd.outs_tick] at h
  rw [Rnd.outs_bind] at h
  obtain ⟨r, hr, h2⟩ := h
  rw [Rnd.outs_ret] at h2
  cases r with
  | none => simp at h2
  | some xs =>
    simp only [Option.map_some, Option.some.injEq] at h2
    obtain ⟨hlen, hch⟩ := outs_stages _ _ _ _ _ _ _ _ _ hr
    exact ⟨xs, hlen, hch, h2⟩

lemma accepted_raise (K : SchemeCore) (C' : ℝ) (hC : K.C ≤ C') {N p : ℕ} {A₀ : Op (Fin (qOf N))}
    {xs : ℕ → K.Desc (Fin (qOf N))} (h : Accepted K N p A₀ xs) :
    Accepted (K.raise C' hC) N p A₀ xs := h

lemma sound_raise (K : SchemeCore) (C' : ℝ) (hC : K.C ≤ C') {Cw : ℝ} {N p : ℕ}
    {M U₀ : Matrix (Fin N) (Fin N) ℂ} {xs : ℕ → K.Desc (Fin (qOf N))}
    (h : Sound (K.raise C' hC) Cw p M U₀ xs) : Sound K Cw p M U₀ xs := h

/-- **Every returned description is sound**, given the selection of Proposition 3.1(ii). -/
theorem compile_sound (Csel : ℝ) (hsel : SelectWith KW Csel) {N p : ℕ} (M : InMat N)
    (hN : 2 ≤ N) (hp : 1 ≤ p) {U₀ : Matrix (Fin N) (Fin N) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ) (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6))
    (m : ℕ) (o : Out N) (ho : Rnd.Outs (compile N p M m) (some o)) :
    Sound KW (Kup ((KW.raise (max KW.C Csel) (le_max_left _ _)).toScheme
      (selectFor_raise KW Csel hsel))) p M.val U₀ o := by
  obtain ⟨xs, hlen, hch, rfl⟩ := outs_compile ho
  have hacc := accepted_of_chainOK _ (hlN N) (dfltD (walshFam _) _) xs hlen hch
  have hacc' := accepted_raise KW (max KW.C Csel) (le_max_left _ _) hacc
  obtain ⟨h1, h2⟩ := ctil_spec p
  exact sound_raise KW (max KW.C Csel) (le_max_left _ _)
    (sound_of_accepted (KW.raise (max KW.C Csel) (le_max_left _ _))
      (selectFor_raise KW Csel hsel) hN hp h1 h2 hU₀ hM _ hacc')

end Algo

end Graded
