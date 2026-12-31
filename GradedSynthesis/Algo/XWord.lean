import GradedSynthesis.Algo.XField
import GradedSynthesis.Algo.XMat
import GradedSynthesis.Walsh.Balance
import GradedSynthesis.Algo.XRank

/-!
# The basis words (A4), executed (Appendix A, Section 8)

The basis word (A4) at moment order `2t` on `q` qubits is `V = S_N H S_{N-1} H ⋯ H S_0` with
`N = 8t` normalised Walsh–Hadamard layers `H = 2^{-q/2} W` and `N + 1` sign layers `S_ℓ`, the
diagonals `(-1)^{λ(P_ℓ(x))}` of a polynomial with `m = 2t` coefficients in `GF q` read from the
seed (`Walsh.walshWord`). Since `N` is even, `V = 2^{-4tq} V_W` with the integer word `V_W`
(`Walsh.word_eq_smul`), so `V` is computed exactly as a Gaussian dyadic matrix
(`Algo/XMat.lean`) at the exponent `4tq`.

* **Masks.** The rows of a word on `q` qubits are indexed by the masks `Fin (2^q)` of the bit
  strings (`Prog.addrEqv`, least significant bit first): `addrEqv_val`, `addrEqv_symm_apply`.
* **Seeds.** `seedMaskC` reads `q` consecutive seed bits as a mask; `layerC` the `m` coefficient
  masks of layer `ℓ` (positions `ℓ m q + j q + b`, `Walsh.seedIdx`); their elements are the
  coefficients `Walsh.seedEquiv` (`gfOf_layerC`).
* **Layers.** `signsC`: the signs of a layer at all `2^q` points (Horner's rule and the output
  bit, `Algo/XField.lean`; `sgn_signsC`); `rowSgnD`: the product with a sign diagonal (one
  negation per entry of a negated row, `toC_rowSgnD`); `walshD`: the integer Walsh matrix
  `W_{xy} = (-1)^{x·y}` (a conjunction and a parity per entry, `toC_walshD`).
* **The word.** `wordLoopC`: `M_0 = S_0`, `M_{ℓ+1} = S_{ℓ+1} (W M_ℓ)` (`toC_wordLoopC`: the
  integer word `Walsh.wordW` of the first layers); **`toC_wordC`**: `wordC q t s` at the exponent
  `4tq` is the word `Walsh.walshWord q hq t s`.
* **The node index.** At the node of height `h + 1` of the layout, the word acts on the qubits of
  Lemma 5.2 (`Round.eW`, `Round.phiW`, `Walsh.wireBits`). In the order of the ranks of the data
  index `Ix (shp l) (h + 1)` (`rkIx`), the row of rank `r` is the mask `gRk (h + 1) r`, where
  `gRk (k + 1) r = r / D_k + R_k · gRk k (r mod D_k)` moves the block field of each level below
  the child field; `gRkC` computes it with four counted operations per level (`gRkC_val`).
  **`toC_nodeWordC`**: the counted word `nodeWordC l h s`, reindexed by the counted ranks, is at
  the exponent `4 t q` the transported word `toIx ((walshFam l).V h s)` of the node (`nodeT`).

The costs: `wordC_cost_le`, `nodeWordC_cost_le` (all operands below `2^{wZ}`,
`wZ = r + 2q + (q + 2) N + 2`, `r` the number of seed bits); compare `wordOps` of
`Algo/Compile.lean`.
-/

open Matrix
open scoped BigOperators

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

namespace X

open Exec

/-! ### Masks of bit strings -/

/-- The value of a bit string as a mask (`addrEqv`, least significant bit first). -/
lemma addrEqv_val (m : ℕ) (x : Bits (Fin m)) :
    ((Prog.addrEqv m x : Fin (2 ^ m)) : ℕ) = ∑ i : Fin m, (x i).toNat * 2 ^ (i : ℕ) := by
  simp only [Prog.addrEqv, Equiv.trans_apply, finFunctionFinEquiv_apply, Equiv.arrowCongr_apply,
    Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> rfl

lemma bv_eq_sum (b : ℕ → Bool) : ∀ m, Micro.bv m b = ∑ i : Fin m, (b i).toNat * 2 ^ (i : ℕ)
  | 0 => rfl
  | m + 1 => by
    rw [Micro.bv_succ, Fin.sum_univ_castSucc, bv_eq_sum b m]
    simp

/-- **The bits of a mask**: the bit string of the mask `x` has the bits of `x`. -/
lemma addrEqv_symm_apply (m : ℕ) (x : Fin (2 ^ m)) (i : Fin m) :
    (Prog.addrEqv m).symm x i = (x : ℕ).testBit i := by
  have h : Prog.addrEqv m (fun i => (x : ℕ).testBit i) = x := by
    ext
    rw [addrEqv_val, ← bv_eq_sum (fun i => (x : ℕ).testBit i), Micro.bv_testBit x.isLt]
  have h2 : (Prog.addrEqv m).symm x = fun i : Fin m => (x : ℕ).testBit i :=
    (Equiv.symm_apply_eq _).2 h.symm
  rw [h2]

/-! ### Seeds -/

/-- The seed bit at position `k` (`false` beyond the length of the seed). -/
def getBit {r : ℕ} (s : Bits (Fin r)) (k : ℕ) : Bool := if hk : k < r then s ⟨k, hk⟩ else false

/-- **The counted mask of `k` seed bits** from position `base`, `Σ_{b<k} s_{base+b} 2^b`: per bit
an index sum, a shift and a sum. -/
def seedMaskC {r : ℕ} (s : Bits (Fin r)) (base : ℕ) : ℕ → Cnt ℕ
  | 0 => pure 0
  | k + 1 => do
    let v ← seedMaskC s base k
    let i ← addN base k
    let p ← mshlC (getBit s i).toNat k
    addN p v

lemma seedMaskC_val {r : ℕ} (s : Bits (Fin r)) (base : ℕ) :
    ∀ k, (seedMaskC s base k).val = Micro.bv k (fun b => getBit s (base + b))
  | 0 => rfl
  | k + 1 => by
    simp only [seedMaskC, val_bind, seedMaskC_val s base k, addN_val, mshlC_val, Micro.bv_succ,
      Nat.shiftLeft_eq]
    ring

/-- **The counted coefficient masks of layer `ℓ`** for `m` coefficients of `q` bits per layer:
coefficient `j` is read from the seed bits `ℓ m q + j q + b`, `b < q`. -/
def layerC (q m : ℕ) {r : ℕ} (s : Bits (Fin r)) (ℓ : ℕ) : Cnt (Fin m → ℕ) := do
  let mq ← Gen.mulC m q
  let b ← Gen.mulC ℓ mq
  tabC m fun j => do
    let jq ← Gen.mulC j q
    let base ← addN b jq
    seedMaskC s base q

lemma layerC_val (q m : ℕ) {r : ℕ} (s : Bits (Fin r)) (ℓ : ℕ) (j : Fin m) :
    (layerC q m s ℓ).val j = Micro.bv q (fun b => getBit s (ℓ * (m * q) + j * q + b)) := by
  simp [layerC, seedMaskC_val]

lemma layerC_lt (q m : ℕ) {r : ℕ} (s : Bits (Fin r)) (ℓ : ℕ) (j : Fin m) :
    (layerC q m s ℓ).val j < 2 ^ q := by
  rw [layerC_val]; exact Micro.bv_lt _ _

variable {K : Type*}

/-- **The coefficient masks of a layer are the coefficients of the seed**: their elements are the
coefficients `seedEquiv (gfPhi q hq)` of layer `ℓ`. -/
theorem gfOf_layerC {q : ℕ} (hq : q ≠ 0) {N m : ℕ} (s : Bits (Fin (Walsh.seedLen N m q)))
    (ℓ : Fin (N + 1)) (j : Fin m) :
    gfOf q ((layerC q m s ℓ).val j) = Walsh.seedEquiv (Walsh.gfPhi q hq) N m s ℓ j := by
  rw [gfOf_eq_gfPhi hq (layerC_lt q m s ℓ j), Walsh.seedEquiv_apply, layerC_val]
  congr 1
  funext b
  rw [Micro.testBit_bv]
  simp only [b.isLt, decide_true, Bool.true_and]
  have hlt : (ℓ : ℕ) * (m * q) + j * q + b < Walsh.seedLen N m q := by
    rw [← Walsh.seedIdx_val ℓ j b]; exact (Walsh.seedIdx ℓ j b).isLt
  rw [getBit, dif_pos hlt]
  congr 1
  ext
  rw [Walsh.seedIdx_val]

/-! ### Sign layers -/

/-- The sign `±1` of a bit: `-1` for `true`. -/
def sgnZ (b : Bool) : ℤ := if b then -1 else 1

lemma sgn_bv (b : Bool) : sgn (bv b) = ((sgnZ b : ℤ) : ℂ) := by
  cases b <;> simp [sgnZ, sgn]

/-- **The counted signs of a layer** with the coefficient masks `c` at all `2^q` masks: Horner's
rule and the output bit (`true` for the sign `-1`). -/
def signsC (q mk : ℕ) {m : ℕ} (c : Fin m → ℕ) : Cnt (Fin (2 ^ q) → Bool) :=
  tabC (2 ^ q) fun x => do
    let y ← hornerC q mk x m c
    gfBitC y

lemma signsC_val (q mk : ℕ) {m : ℕ} (c : Fin m → ℕ) (x : Fin (2 ^ q)) :
    (signsC q mk c).val x = (hornerC q mk x m c).val.testBit 0 := by
  simp [signsC, gfBitC_val]

/-- **The counted signs are the signs of the layer** at the bit string of each mask. -/
theorem sgn_signsC {q : ℕ} (hq : q ≠ 0) {m : ℕ} (c : Fin m → ℕ) (hc : ∀ j, c j < 2 ^ q)
    (x : Fin (2 ^ q)) :
    ((sgnZ ((signsC q (Field.irrMask q) c).val x) : ℤ) : ℂ) =
      Walsh.sgnL (Walsh.gfBit q hq) (fun j => gfOf q (c j))
        (Walsh.gfPhi q hq ((Prog.addrEqv q).symm x)) := by
  have hx : (Prog.addrEqv q).symm x = fun i : Fin q => (x : ℕ).testBit i := by
    funext i; exact addrEqv_symm_apply q x i
  have hy := hornerC_lt (q := q) x m c hc
  rw [hx, ← gfOf_eq_gfPhi hq x.isLt, Walsh.sgnL, ← gfOf_hornerC hq x.isLt, gfBit_gfOf hq hy,
    signsC_val, sgn_bv]

/-- **Counted rows with signs**: row `i` is negated when `g i` holds. -/
def rowSgnD {n : ℕ} (g : Fin n → Bool) (M : DM n n) : Cnt (DM n n) :=
  tab2C n n fun i j => if g i then do
      let a ← negZ (M i j).1
      let b ← negZ (M i j).2
      pure (a, b)
    else pure (M i j)

lemma rowSgnD_val {n : ℕ} (g : Fin n → Bool) (M : DM n n) :
    (rowSgnD g M).val = fun i j => if g i then (-(M i j).1, -(M i j).2) else M i j := by
  funext i j
  simp only [rowSgnD, tab2C_val]
  split_ifs <;> rfl

/-- **The product with a sign diagonal.** -/
@[simp] lemma toC_rowSgnD {n : ℕ} (e : ℕ) (g : Fin n → Bool) (M : DM n n) :
    toC e (rowSgnD g M).val = Matrix.diagonal (fun i => ((sgnZ (g i) : ℤ) : ℂ)) * toC e M := by
  ext i j
  rw [Matrix.diagonal_mul, toC_apply, toC_apply, rowSgnD_val]
  simp only [sgnZ]
  split_ifs
  · rw [gdv_neg]; simp
  · simp

lemma bnd_rowSgnD {n w : ℕ} (g : Fin n → Bool) {M : DM n n} (hM : Bnd w M) :
    Bnd w (rowSgnD g M).val := fun i j => by
  rw [rowSgnD_val]
  dsimp only
  split_ifs
  · simp only [abs_neg]; exact hM i j
  · exact hM i j

lemma rowSgnD_cost_le {n w : ℕ} (g : Fin n → Bool) {M : DM n n} (hM : Bnd w M) :
    (rowSgnD g M).cost ≤ n * (n * (2 * cB w + 1) + 1) := by
  refine tab2C_cost_le _ fun i j => ?_
  split_ifs
  · simp only [cost_bind, negZ_cost, cost_pure, add_zero]
    have h1 := cZ0_le (hM i j).1
    have h2 := cZ0_le (hM i j).2
    omega
  · simp

/-! ### The Walsh matrix -/

/-- A counted conjunction of masks. -/
def mandC (a b : ℕ) : Cnt ℕ := ⟨a &&& b, cN a b⟩

/-- **The counted parity of the lowest `k` bits**: a bit test and one step per bit. -/
def parityC (z : ℕ) : ℕ → Cnt Bool
  | 0 => pure false
  | k + 1 => do
    let p ← parityC z k
    let b ← Gen.testBitC z k
    tick 1
    pure (xor p b)

lemma bv_parityC (z : ℕ) : ∀ k, bv (parityC z k).val = ∑ i : Fin k, bv (z.testBit i)
  | 0 => by simp [parityC]
  | k + 1 => by
    simp only [parityC, val_bind, Gen.testBitC_val, val_pure, bv_xor, bv_parityC z k,
      Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

lemma parityC_cost_le {z Z : ℕ} (hz : z < 2 ^ Z) : ∀ k, k ≤ Z → (parityC z k).cost ≤ 2 * k * cB Z
  | 0, _ => by simp [parityC]
  | k + 1, hk => by
    have ih := parityC_cost_le hz k (by omega)
    have h1 : cN z k ≤ cB Z := cN_le_cB hz (lt_two_pow_mono Nat.lt_two_pow_self (by omega))
    have h2 := one_le_cB Z
    simp only [parityC, cost_bind, Gen.testBitC_cost, cost_tick, cost_pure]
    nlinarith

/-- **The counted integer Walsh matrix** `W_{xy} = (-1)^{x·y}` on masks: a conjunction and the
parity of its bits per entry. -/
def walshD (q : ℕ) : Cnt (DM (2 ^ q) (2 ^ q)) :=
  tab2C (2 ^ q) (2 ^ q) fun x y => do
    let z ← mandC x y
    let p ← parityC z q
    pure (sgnZ p, 0)

/-- **The counted Walsh matrix is `walshW`** at the bit strings of the masks. -/
theorem toC_walshD (q : ℕ) :
    (toC 0 (walshD q).val).submatrix (Prog.addrEqv q) (Prog.addrEqv q) = Walsh.walshW q := by
  ext x y
  simp only [Matrix.submatrix_apply, toC_apply, walshD, tab2C_val, val_bind, val_pure, mandC,
    Walsh.walshW, Matrix.of_apply]
  have hz : zdot x y = bv (parityC ((Prog.addrEqv q x : ℕ) &&& (Prog.addrEqv q y : ℕ)) q).val := by
    rw [bv_parityC, zdot]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.testBit_land, bv_and]
    congr 2
    · rw [← addrEqv_symm_apply, Equiv.symm_apply_apply]
    · rw [← addrEqv_symm_apply, Equiv.symm_apply_apply]
  rw [hz, sgn_bv]
  simp [gdv]

lemma bnd_walshD (q : ℕ) : Bnd 1 (walshD q).val := fun i j => by
  simp only [walshD, tab2C_val, val_bind, val_pure, sgnZ]
  constructor
  · split_ifs <;> norm_num
  · norm_num

lemma walshD_cost_le {q Z : ℕ} (hq : q ≤ Z) :
    (walshD q).cost ≤ 2 ^ q * (2 ^ q * ((2 * q + 1) * cB Z + 1) + 1) := by
  refine tab2C_cost_le _ fun x y => ?_
  have hx : (x : ℕ) < 2 ^ Z := lt_two_pow_mono x.isLt hq
  have hy : (y : ℕ) < 2 ^ Z := lt_two_pow_mono y.isLt hq
  have h1 : cN x y ≤ cB Z := cN_le_cB hx hy
  have h2 := parityC_cost_le (Nat.and_lt_two_pow (x : ℕ) hy) q hq
  simp only [cost_bind, cost_pure, add_zero, mandC]
  nlinarith

/-! ### The word -/

/-- The signs of layer `ℓ` read from the seed. -/
def layerSgnC (q m : ℕ) {r : ℕ} (s : Bits (Fin r)) (ℓ : ℕ) : Cnt (Fin (2 ^ q) → Bool) := do
  let c ← layerC q m s ℓ
  signsC q (Field.irrMask q) c

/-- **The counted integer word of the layers `0, …, ℓ`**: `M_0 = S_0`, `M_{ℓ+1} = S_{ℓ+1} (W M_ℓ)`
with the counted Walsh matrix `WD`. -/
def wordLoopC (q m : ℕ) {r : ℕ} (s : Bits (Fin r)) (WD : DM (2 ^ q) (2 ^ q)) :
    ℕ → Cnt (DM (2 ^ q) (2 ^ q))
  | 0 => do
    let g ← layerSgnC q m s 0
    let I ← oneD (2 ^ q)
    rowSgnD g I
  | ℓ + 1 => do
    let M ← wordLoopC q m s WD ℓ
    let P ← mulD WD M
    let g ← layerSgnC q m s (ℓ + 1)
    rowSgnD g P

/-- **The counted word (A4)** at moment order `2t` on `q` qubits: the integer word with `8t` Walsh
layers and `8t + 1` sign layers of `2t` coefficients. -/
def wordC (q t : ℕ) {r : ℕ} (s : Bits (Fin r)) : Cnt (DM (2 ^ q) (2 ^ q)) := do
  let WD ← walshD q
  wordLoopC q (2 * t) s WD (8 * t)

/-- The coefficients of the first `ℓ + 1` layers. -/
def restr {N m : ℕ} (A : Fin (N + 1) → Fin m → K) (ℓ : ℕ) (hℓ : ℓ ≤ N) :
    Fin (ℓ + 1) → Fin m → K :=
  fun i => A ⟨i, by omega⟩

/-- **The sign diagonal of a layer** in the order of the masks. -/
theorem signMat_layerSgnC {q : ℕ} (hq : q ≠ 0) {N m : ℕ} (s : Bits (Fin (Walsh.seedLen N m q)))
    (ℓ : Fin (N + 1)) :
    (Matrix.diagonal (fun i => ((sgnZ ((layerSgnC q m s ℓ).val i) : ℤ) : ℂ))).submatrix
        (Prog.addrEqv q) (Prog.addrEqv q) =
      Walsh.signMat (Walsh.gfPhi q hq) (Walsh.gfBit q hq)
        (Walsh.seedEquiv (Walsh.gfPhi q hq) N m s ℓ) := by
  rw [Matrix.submatrix_diagonal_equiv, Walsh.signMat]
  congr 1
  funext x
  simp only [Function.comp_apply, layerSgnC, val_bind]
  rw [sgn_signsC hq _ (layerC_lt q m s ℓ), Equiv.symm_apply_apply]
  congr 1
  funext j
  exact gfOf_layerC hq s ℓ j

variable [Field K]

lemma wordW_restr_succ {q : ℕ} (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {N m : ℕ}
    (A : Fin (N + 1) → Fin m → K) (ℓ : ℕ) (hℓ : ℓ + 1 ≤ N) :
    Walsh.wordW φ lam (ℓ + 1) (restr A (ℓ + 1) hℓ) =
      Walsh.signMat φ lam (A ⟨ℓ + 1, by omega⟩) * Walsh.walshW q *
        Walsh.wordW φ lam ℓ (restr A ℓ (by omega)) := by
  rfl

/-- **The counted integer word of the first layers is `wordW`** in the order of the masks. -/
theorem toC_wordLoopC {q : ℕ} (hq : q ≠ 0) {N m : ℕ} (s : Bits (Fin (Walsh.seedLen N m q)))
    {WD : DM (2 ^ q) (2 ^ q)}
    (hWD : (toC 0 WD).submatrix (Prog.addrEqv q) (Prog.addrEqv q) = Walsh.walshW q) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ N),
      (toC 0 (wordLoopC q m s WD ℓ).val).submatrix (Prog.addrEqv q) (Prog.addrEqv q) =
        Walsh.wordW (Walsh.gfPhi q hq) (Walsh.gfBit q hq) ℓ
          (restr (Walsh.seedEquiv (Walsh.gfPhi q hq) N m s) ℓ hℓ)
  | 0, hℓ => by
    simp only [wordLoopC, val_bind, toC_rowSgnD, toC_oneD, Matrix.mul_one]
    rw [signMat_layerSgnC hq s ⟨0, by omega⟩]
    rfl
  | ℓ + 1, hℓ => by
    have ih := toC_wordLoopC hq s hWD ℓ (by omega)
    have hm := toC_mulD 0 0 WD (wordLoopC q m s WD ℓ).val
    rw [Nat.add_zero] at hm
    simp only [wordLoopC, val_bind, toC_rowSgnD]
    rw [hm, ← Matrix.submatrix_mul_equiv _ _ _ (Prog.addrEqv q),
      ← Matrix.submatrix_mul_equiv _ _ _ (Prog.addrEqv q), hWD, ih,
      signMat_layerSgnC hq s ⟨ℓ + 1, by omega⟩, wordW_restr_succ _ _ _ ℓ hℓ, Matrix.mul_assoc]

/-- The scale `2^{-Nq/2}` of the word with `N = 8t` Walsh layers is `2^{-4tq}`. -/
lemma word_scale (q t : ℕ) :
    ((((Real.sqrt (2 ^ q))⁻¹ : ℝ) : ℂ) ^ (8 * t)) = ((2 : ℂ) ^ (4 * t * q))⁻¹ := by
  have h2 : (0 : ℝ) ≤ 2 ^ q := by positivity
  rw [show 8 * t = 2 * (4 * t) by ring, ← Complex.ofReal_pow, pow_mul, inv_pow, Real.sq_sqrt h2]
  push_cast
  rw [inv_pow, ← pow_mul, mul_comm q (4 * t)]

/-- **The counted word is the word (A4)** at the exponent `4tq`, in the order of the masks. -/
theorem toC_wordC {q : ℕ} (hq : q ≠ 0) (t : ℕ) (s : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) :
    (toC (4 * t * q) (wordC q t s).val).submatrix (Prog.addrEqv q) (Prog.addrEqv q) =
      Walsh.walshWord q hq t s := by
  have h1 := toC_exp 0 (4 * t * q) (wordC q t s).val
  rw [Nat.zero_add] at h1
  have hl := toC_wordLoopC hq s (toC_walshD q) (8 * t) le_rfl
  have h2 : (toC (4 * t * q) (wordC q t s).val).submatrix (Prog.addrEqv q) (Prog.addrEqv q) =
      ((2 : ℂ) ^ (4 * t * q))⁻¹ •
        (toC 0 (wordC q t s).val).submatrix (Prog.addrEqv q) (Prog.addrEqv q) := by
    rw [h1]; rfl
  rw [h2]
  simp only [wordC, val_bind] at hl ⊢
  rw [hl, Walsh.walshWord, Walsh.seedWord, Walsh.word_eq_smul, word_scale]
  rfl

/-! ### The node index -/

/-- **The relabelling of ranks into masks**, by recursion on the height: the block field of rank
`r / D_k` moves below the child field `gRk k (r mod D_k)`. -/
def gRk (D R : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => r / D k + R k * gRk D R k (r % D k)

/-- **The counted relabelling**: a quotient, a remainder, a product and a sum per level. -/
def gRkC (D R : ℕ → ℕ) : ℕ → ℕ → Cnt ℕ
  | 0, r => pure r
  | k + 1, r => do
    let i ← Gen.divC r (D k)
    let r' ← Gen.modC r (D k)
    let g ← gRkC D R k r'
    let p ← Gen.mulC (R k) g
    addN i p

@[simp] lemma gRkC_val (D R : ℕ → ℕ) : ∀ k r, (gRkC D R k r).val = gRk D R k r
  | 0, _ => rfl
  | k + 1, r => by
    simp only [gRkC, val_bind, Gen.divC_val, Gen.modC_val, gRkC_val D R k, Gen.mulC_val,
      addN_val, gRk]

/-- The number of ranks of the data index is its dimension. -/
lemma rkcard_Ix (sh : Sec5.Shape) : ∀ k, Rk.card (Sec5.Ix sh k) = sh.dim k
  | 0 => rfl
  | k + 1 => by
    show Rk.card (Fin (sh.R k)) * Rk.card (Sec5.Ix sh k) = sh.R k * sh.dim k
    rw [rkcard_Ix sh k]; rfl

/-- **The ranking of the data index** `Ix sh k ≃ Fin (dim k)`: block index most significant. -/
def rkIx (sh : Sec5.Shape) (k : ℕ) : Sec5.Ix sh k ≃ Fin (sh.dim k) := Rk.eqvOfCard (rkcard_Ix sh k)

lemma rkIx_val (sh : Sec5.Shape) (k : ℕ) (y : Sec5.Ix sh k) :
    ((rkIx sh k y : Fin (sh.dim k)) : ℕ) = Rk.rk y := rfl

lemma rkIx_succ (sh : Sec5.Shape) (k : ℕ) (i : Fin (sh.R k)) (y : Sec5.Ix sh k) :
    ((rkIx sh (k + 1) (i, y) : Fin (sh.dim (k + 1))) : ℕ) = rkIx sh k y + sh.dim k * i := by
  rw [rkIx_val, rkIx_val, ← rkcard_Ix sh k]
  exact Rk.rk_pair i y

section Layout

open Round Prog Depth

variable {l : ℕ} (hl : 4095 ≤ l)

/-- The value of a bit string on the data wires, by the ranks of the wires. -/
def wv (k : ℕ) (f : Bits (DW (bexp l) (hcL l) (jcL l) k)) : ℕ :=
  ∑ j : Fin (Rk.card (DW (bexp l) (hcL l) (jcL l) k)), (f (Rk.unrk j)).toNat * 2 ^ (j : ℕ)

/-- The rank of a bit string on the block wires. -/
lemma rk_bitsFW {a b : ℕ} (p : Bits (FW a b)) :
    ((Rk.rk p : Fin (Rk.card (Bits (FW a b)))) : ℕ) =
      ∑ k : Fin (a + b), (p (Rk.unrk k)).toNat * 2 ^ (k : ℕ) := by
  show ((Rk.rk (fun k => p (Rk.unrk k)) : Fin (Rk.card (Fin (Rk.card (FW a b)) → Bool))) : ℕ) = _
  rw [Rk.rk_fun]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Rk.rk_bool]
  cases p (Rk.unrk k) <;> rfl

lemma encBL_val {h : ℕ} (p : Bits (FW (hcL l h) (jcL l h))) :
    ((encBL hl h p : Fin ((shp l).R h)) : ℕ) =
      ∑ k : Fin (hcL l h + jcL l h), (p (Rk.unrk k)).toNat * 2 ^ (k : ℕ) := by
  rw [encBL, Rk.eqvOfCard_apply]
  exact rk_bitsFW p

/-- The two parts of a bit string on the data wires at height `k + 1`. -/
lemma wv_succ (k : ℕ) (f : Bits (DW (bexp l) (hcL l) (jcL l) (k + 1))) :
    wv (k + 1) f = ∑ j : Fin (hcL l k + jcL l k), (f (Sum.inl (Rk.unrk j))).toNat * 2 ^ (j : ℕ) +
      2 ^ (hcL l k + jcL l k) * wv k (f ∘ Sum.inr) := by
  unfold wv
  show ∑ j : Fin (Rk.card (FW (hcL l k) (jcL l k)) + Rk.card (DW (bexp l) (hcL l) (jcL l) k)),
      (f (Fin.addCases (fun i => Sum.inl (Rk.unrk i)) (fun i => Sum.inr (Rk.unrk i)) j)).toNat *
        2 ^ (j : ℕ) = _
  rw [Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.addCases_left]; rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.addCases_right, Fin.val_natAdd]
    have hc : Rk.card (FW (hcL l k) (jcL l k)) = hcL l k + jcL l k := rfl
    rw [hc, pow_add]
    simp only [Function.comp_apply]
    ring

/-- **The ranks of the data index in the order of the wires**: the value of the encoded bit
string, read by the ranks of the wires, is `gRk` of the rank. -/
theorem wv_encI : ∀ (k : ℕ) (y : Sec5.Ix (shp l) k),
    wv k ((encI (enc0L l) (encBL hl) k).symm y) =
      gRk (shp l).dim (shp l).R k (Rk.rk y : ℕ)
  | 0, y => by
    show ∑ j : Fin (bexp l), ((addrEqv (bexp l)).symm y j).toNat * 2 ^ (j : ℕ) = (y : ℕ)
    rw [← addrEqv_val, Equiv.apply_symm_apply]
  | k + 1, (i, y) => by
    rw [wv_succ]
    have e1 : (encI (enc0L l) (encBL hl) (k + 1)).symm (i, y) =
        Sum.elim ((encBL hl k).symm i) ((encI (enc0L l) (encBL hl) k).symm y) := rfl
    have e2 : ∑ j : Fin (hcL l k + jcL l k),
        ((encI (enc0L l) (encBL hl) (k + 1)).symm (i, y) (Sum.inl (Rk.unrk j))).toNat *
          2 ^ (j : ℕ) = i := by
      rw [e1]
      simp only [Sum.elim_inl]
      rw [← encBL_val hl ((encBL hl k).symm i), Equiv.apply_symm_apply]
    have e3 : (encI (enc0L l) (encBL hl) (k + 1)).symm (i, y) ∘ Sum.inr =
        (encI (enc0L l) (encBL hl) k).symm y := by
      rw [e1]; rfl
    rw [e2, e3, wv_encI k y, hc_add_jc hl k]
    have hr : ((Rk.rk ((i, y) : Sec5.Ix (shp l) (k + 1)) : Fin _) : ℕ) =
        (Rk.rk y : ℕ) + (shp l).dim k * i := by
      rw [← rkcard_Ix (shp l) k]; exact Rk.rk_pair i y
    have hy : (Rk.rk y : ℕ) < (shp l).dim k := by
      have h1 := (Rk.rk y).isLt
      have h2 := rkcard_Ix (shp l) k
      omega
    rw [hr, gRk]
    have hd : 0 < (shp l).dim k := Sec5.dim_pos _ k
    rw [show (Rk.rk y : ℕ) + (shp l).dim k * i = (Rk.rk y : ℕ) + (shp l).dim k * i from rfl,
      Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hy, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hy, zero_add]
    rfl

/-- **The mask of a node index on the qubits of Lemma 5.2** is `gRk` of its rank. -/
theorem addrEqv_wire {h : ℕ} (hh : h ≤ kk l + 1) (a : Sec5.Ix (shp l) (h + 1)) :
    ((addrEqv (uB l h + bB l h) (Walsh.wireBits (uB l h) (bB l h) (phiW hl hh a)) : Fin _) : ℕ) =
      gRk (shp l).dim (shp l).R (h + 1) (Rk.rk a : ℕ) := by
  rw [← wv_encI hl (h + 1) a, wv_succ, addrEqv_val, Fin.sum_univ_add]
  set f := (encI (enc0L l) (encBL hl) (h + 1)).symm a
  have hu : uB l h = hcL l h + jcL l h := (hc_add_jc hl h).symm
  have hb : bB l h = Rk.card (DW (bexp l) (hcL l) (jcL l) h) :=
    ((Rk.card_eq_fintypeCard).trans (card_DW_L hl hh)).symm
  congr 1
  · have e : ∀ i : Fin (uB l h), Walsh.wireBits (uB l h) (bB l h) (phiW hl hh a)
        (Fin.castAdd (bB l h) i) = f (Sum.inl (Rk.unrk (Fin.cast hu i))) := by
      intro i
      show (phiW hl hh a) (finSumFinEquiv.symm (Fin.castAdd (bB l h) i)) = _
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl
    refine Fintype.sum_equiv (finCongr hu) _ _ fun i => ?_
    rw [e]
    simp only [finCongr_apply, Fin.val_castAdd, Fin.val_cast]
  · have e : ∀ j : Fin (bB l h), Walsh.wireBits (uB l h) (bB l h) (phiW hl hh a)
        (Fin.natAdd (uB l h) j) = (f ∘ Sum.inr) (Rk.unrk (Fin.cast hb j)) := by
      intro j
      show (phiW hl hh a) (finSumFinEquiv.symm (Fin.natAdd (uB l h) j)) = _
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
    rw [← hu, wv, Finset.mul_sum]
    refine Fintype.sum_equiv (finCongr hb) _ _ fun j => ?_
    rw [e]
    simp only [finCongr_apply, Fin.val_natAdd, Fin.val_cast, pow_add]
    ring

/-! ### The word at the node -/

/-- **A counted index**: the remainder of `v` by `m > 0`, read in `Fin m` (one operation). -/
def finC (m : ℕ) (hm : 0 < m) (v : ℕ) : Cnt (Fin m) := ⟨⟨v % m, Nat.mod_lt _ hm⟩, cN v m⟩

@[simp] lemma finC_val (m : ℕ) (hm : 0 < m) (v : ℕ) : ((finC m hm v).val : ℕ) = v % m := rfl
@[simp] lemma finC_cost (m : ℕ) (hm : 0 < m) (v : ℕ) : (finC m hm v).cost = cN v m := rfl

/-- **The counted mask of a rank** of the node index at height `h + 1`: `gRkC`, read in
`Fin (2^q)`, `q = u + β`. -/
def nodeIdxC (l h : ℕ) (i : Fin ((shp l).dim (h + 1))) : Cnt (Fin (2 ^ (uB l h + bB l h))) := do
  let g ← gRkC (shp l).dim (shp l).R (h + 1) i
  finC (2 ^ (uB l h + bB l h)) (Nat.two_pow_pos _) g

/-- **The counted word of a seed at the node of height `h + 1`**, in the order of the ranks of the
node index: the word (A4) with `t = tW l` on the `u + β` qubits of Lemma 5.2, its rows and columns
relabelled by the counted masks of the ranks (one operation per entry). -/
def nodeWordC (l h : ℕ) {r : ℕ} (s : Bits (Fin r)) :
    Cnt (DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))) := do
  let WX ← wordC (uB l h + bB l h) (tW l) s
  let T ← tabC ((shp l).dim (h + 1)) (nodeIdxC l h)
  subMD T T WX

/-- The exponent `4 t q` of the words at the node of height `h + 1`. -/
def eWd (l h : ℕ) : ℕ := 4 * tW l * (uB l h + bB l h)

lemma nodeIdxC_val {h : ℕ} (hh : h ≤ kk l + 1) (a : Sec5.Ix (shp l) (h + 1)) :
    (nodeIdxC l h (rkIx (shp l) (h + 1) a)).val =
      addrEqv (uB l h + bB l h) (Walsh.wireBits (uB l h) (bB l h) (phiW hl hh a)) := by
  ext
  simp only [nodeIdxC, val_bind, gRkC_val, finC_val]
  rw [show ((rkIx (shp l) (h + 1) a : Fin _) : ℕ) = (Rk.rk a : ℕ) from rfl,
    ← addrEqv_wire hl hh a, Nat.mod_eq_of_lt (Fin.isLt _)]

/-- **The counted word at the node is the word of the node basis**: reindexed by the ranks of the
node index, the counted word of a seed at the exponent `eWd = 4 t q` is the transported word
`toIx ((walshFam l).V h s)` of `nodeT`. -/
theorem toC_nodeWordC {h : ℕ} (hh : h < kk l + 1) :
    ∀ s : Bits (Fin ((walshFam l).r h)),
      (toC (eWd l h) (nodeWordC l h s).val).submatrix (rkIx (shp l) (h + 1))
          (rkIx (shp l) (h + 1)) =
        toIx (enc0L l) (encBL hl) (h + 1) ((walshFam l).V h s) := by
  rw [walshFam_eq hl]
  intro s
  rw [walshFamily_V hl hh, toIx_liftOp_eW]
  have hw := toC_wordC (qW_ne_zero hl hh) (tW l) s
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.reindex_apply, Equiv.symm_symm, nodeWordC, val_bind,
    subMD_val, tabC_val, toC_apply]
  rw [nodeIdxC_val hl hh.le a, nodeIdxC_val hl hh.le b]
  have := congrFun (congrFun hw (Walsh.wireBits _ _ (phiW hl hh.le a)))
    (Walsh.wireBits _ _ (phiW hl hh.le b))
  simp only [Matrix.submatrix_apply, toC_apply] at this
  exact this

end Layout

/-! ### Costs -/

/-- The bit bound of the word: seed positions, field masks and the integer layers. -/
def wZ (q t : ℕ) : ℕ := Walsh.seedLen (8 * t) (2 * t) q + 2 * q + (q + 2) * (8 * t) + 2

lemma seedMaskC_cost_le {r base Z : ℕ} (s : Bits (Fin r)) :
    ∀ k, base + k < 2 ^ Z → k < Z → (seedMaskC s base k).cost ≤ 3 * k * cB Z
  | 0, _, _ => by simp [seedMaskC]
  | k + 1, hb, hk => by
    have ih := seedMaskC_cost_le (base := base) (Z := Z) s k (by omega) (by omega)
    have hkZ : 2 ^ k < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h1 : cN base k ≤ cB Z := cN_le_cB (by omega) (by omega)
    have ht : (getBit s (base + k)).toNat ≤ 1 := Bool.toNat_le _
    have h2 : cN (getBit s (base + k)).toNat (2 ^ k) ≤ cB Z := cN_le_cB (by omega) hkZ
    have hp : (getBit s (base + k)).toNat <<< k < 2 ^ Z := by
      rw [Nat.shiftLeft_eq]
      calc (getBit s (base + k)).toNat * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ ht
        _ < 2 ^ Z := by omega
    have hv : Micro.bv k (fun b => getBit s (base + b)) < 2 ^ Z :=
      (Micro.bv_lt _ _).trans hkZ
    have h3 := cN_le_cB hp hv
    simp only [seedMaskC, cost_bind, addN_cost, mshlC_cost, addN_val, mshlC_val, seedMaskC_val]
    nlinarith

lemma lt_two_pow_wZ {q t x : ℕ} (hx : x ≤ wZ q t) : x < 2 ^ wZ q t :=
  lt_of_le_of_lt hx Nat.lt_two_pow_self

lemma wZ_eq (q t : ℕ) : wZ q t = (8 * t + 1) * (2 * t * q) + 2 * q + (q + 2) * (8 * t) + 2 := rfl

/-- The cost of the coefficient masks of a layer. -/
lemma layerC_cost_le {q t ℓ : ℕ} (hℓ : ℓ ≤ 8 * t) {r : ℕ} (s : Bits (Fin r)) :
    (layerC q (2 * t) s ℓ).cost ≤
      2 * cB (wZ q t) + 2 * t * ((3 * q + 2) * cB (wZ q t) + 1) := by
  have hW := wZ_eq q t
  set A := (8 * t + 1) * (2 * t * q) with hA
  set B := (q + 2) * (8 * t) with hB
  have hB1 : 2 * (8 * t) ≤ B := Nat.mul_le_mul_right (8 * t) (by omega)
  have hA1 : ℓ * (2 * t * q) + 2 * t * q ≤ A := by
    have := Nat.mul_le_mul_right (2 * t * q) (show ℓ + 1 ≤ 8 * t + 1 by omega)
    rw [hA]; linarith
  have hc1 : cN (2 * t) q ≤ cB (wZ q t) :=
    cN_le_cB (lt_two_pow_wZ (by omega)) (lt_two_pow_wZ (by omega))
  have hc2 : cN ℓ (2 * t * q) ≤ cB (wZ q t) :=
    cN_le_cB (lt_two_pow_wZ (by omega)) (lt_two_pow_wZ (by linarith))
  have hrow : ∀ j : Fin (2 * t), (do
      let jq ← Gen.mulC j q
      let base ← addN (ℓ * (2 * t * q)) jq
      seedMaskC s base q).cost ≤ (3 * q + 2) * cB (wZ q t) := by
    intro j
    have hj : (j : ℕ) * q + q ≤ 2 * t * q := by
      have := Nat.mul_le_mul_right q (show (j : ℕ) + 1 ≤ 2 * t by omega)
      linarith
    have h1 : cN j q ≤ cB (wZ q t) :=
      cN_le_cB (lt_two_pow_wZ (by omega)) (lt_two_pow_wZ (by omega))
    have h2 : cN (ℓ * (2 * t * q)) (j * q) ≤ cB (wZ q t) :=
      cN_le_cB (lt_two_pow_wZ (by linarith)) (lt_two_pow_wZ (by linarith))
    have h3 := seedMaskC_cost_le (base := ℓ * (2 * t * q) + j * q) (Z := wZ q t) s q
      (lt_two_pow_wZ (by linarith)) (by omega)
    simp only [cost_bind, Gen.mulC_cost, addN_cost, Gen.mulC_val, addN_val]
    nlinarith
  have htab := tabC_cost_le _ hrow
  simp only [layerC, cost_bind, Gen.mulC_cost, Gen.mulC_val]
  nlinarith

/-- The cost of the signs of a layer at all masks. -/
lemma signsC_cost_le {q : ℕ} (hq : 1 ≤ q) {m : ℕ} (c : Fin m → ℕ) (hc : ∀ j, c j < 2 ^ q) :
    (signsC q (Field.irrMask q) c).cost ≤ 2 ^ q * (m * (10 * q * cB (2 * q)) + cB (2 * q) + 1) := by
  refine tabC_cost_le _ fun x => ?_
  have h1 := hornerC_cost_le hq x.isLt m c hc
  have hy := hornerC_lt (q := q) x m c hc
  have h2 : cN (hornerC q (Field.irrMask q) x m c).val 0 ≤ cB (2 * q) :=
    cN_le_cB (lt_two_pow_mono hy (by omega)) (Nat.two_pow_pos _)
  simp only [cost_bind, gfBitC_cost]
  omega

/-- The bound on one layer of the word: the product with the Walsh matrix, the sign rows, the
coefficient masks and the signs. -/
def layerB (q t : ℕ) : ℕ :=
  2 ^ q * (2 ^ q * (8 * 2 ^ q * cB (wZ q t) + 1) + 1) +
    2 ^ q * (2 ^ q * (2 * cB (wZ q t) + 1) + 1) +
    (2 * cB (wZ q t) + 2 * t * ((3 * q + 2) * cB (wZ q t) + 1)) +
    2 ^ q * (2 * t * (10 * q * cB (wZ q t)) + cB (wZ q t) + 1)

lemma layerSgnC_cost_le {q t ℓ : ℕ} (hq : 1 ≤ q) (hℓ : ℓ ≤ 8 * t) {r : ℕ} (s : Bits (Fin r)) :
    (layerSgnC q (2 * t) s ℓ).cost ≤
      (2 * cB (wZ q t) + 2 * t * ((3 * q + 2) * cB (wZ q t) + 1)) +
        2 ^ q * (2 * t * (10 * q * cB (wZ q t)) + cB (wZ q t) + 1) := by
  have h1 := layerC_cost_le (q := q) (t := t) hℓ s
  have h2 := signsC_cost_le hq _ (layerC_lt q (2 * t) s ℓ)
  have h3 : cB (2 * q) ≤ cB (wZ q t) := cB_mono (by unfold wZ; omega)
  have h4 : 2 ^ q * (2 * t * (10 * q * cB (2 * q)) + cB (2 * q) + 1) ≤
      2 ^ q * (2 * t * (10 * q * cB (wZ q t)) + cB (wZ q t) + 1) := by gcongr
  simp only [layerSgnC, cost_bind]
  omega

/-- The widths of the integer word: `1 + (q + 2) ℓ` bits after `ℓ` Walsh layers. -/
lemma bnd_wordLoopC {q m : ℕ} {r : ℕ} (s : Bits (Fin r)) {WD : DM (2 ^ q) (2 ^ q)}
    (hWD : Bnd 1 WD) : ∀ ℓ, Bnd (1 + (q + 2) * ℓ) (wordLoopC q m s WD ℓ).val
  | 0 => by
    simp only [wordLoopC, val_bind, mul_zero, add_zero]
    exact bnd_rowSgnD _ (bnd_oneD _)
  | ℓ + 1 => by
    simp only [wordLoopC, val_bind]
    refine bnd_rowSgnD _ ?_
    have h := bnd_mulD hWD (bnd_wordLoopC (m := m) s hWD ℓ)
    rw [Nat.clog_pow 2 q (by norm_num)] at h
    exact h.mono (by ring_nf; omega)

/-- **The cost of the integer word of the first `ℓ + 1` layers.** -/
lemma wordLoopC_cost_le {q t : ℕ} (hq : 1 ≤ q) {r : ℕ} (s : Bits (Fin r))
    {WD : DM (2 ^ q) (2 ^ q)} (hWD : Bnd 1 WD) :
    ∀ ℓ, ℓ ≤ 8 * t → (wordLoopC q (2 * t) s WD ℓ).cost ≤ (ℓ + 1) * layerB q t
  | 0, _ => by
    have h1 := layerSgnC_cost_le hq (Nat.zero_le _) s (t := t)
    have h2 := oneD_cost_le (2 ^ q)
    have h3 := rowSgnD_cost_le (layerSgnC q (2 * t) s 0).val (bnd_oneD (2 ^ q))
    have hn : cN (2 ^ q) (2 ^ q) ≤ cB (wZ q t) :=
      cN_le_cB (Nat.pow_lt_pow_right (by norm_num) (by unfold wZ; omega))
        (Nat.pow_lt_pow_right (by norm_num) (by unfold wZ; omega))
    have h1' : cB 1 ≤ cB (wZ q t) := cB_mono (by unfold wZ; omega)
    have h4 : 2 ^ q * (2 ^ q * (cN (2 ^ q) (2 ^ q) + 1) + 1) ≤
        2 ^ q * (2 ^ q * (8 * 2 ^ q * cB (wZ q t) + 1) + 1) := by
      have : cN (2 ^ q) (2 ^ q) ≤ 8 * 2 ^ q * cB (wZ q t) := by
        have := Nat.one_le_two_pow (n := q)
        nlinarith
      gcongr
    have h5 : 2 ^ q * (2 ^ q * (2 * cB 1 + 1) + 1) ≤
        2 ^ q * (2 ^ q * (2 * cB (wZ q t) + 1) + 1) := by
      gcongr
    simp only [wordLoopC, cost_bind, zero_add, one_mul, layerB]
    omega
  | ℓ + 1, hℓ => by
    have ih := wordLoopC_cost_le (t := t) hq s hWD ℓ (by omega)
    have hM := bnd_wordLoopC s (m := 2 * t) hWD ℓ
    have h1 := mulD_cost_le hWD hM
    rw [Nat.clog_pow 2 q (by norm_num)] at h1
    have hP := bnd_mulD hWD hM
    rw [Nat.clog_pow 2 q (by norm_num)] at hP
    have h2 := layerSgnC_cost_le hq hℓ s
    have h3 := rowSgnD_cost_le (layerSgnC q (2 * t) s (ℓ + 1)).val hP
    have hc1 : cB (1 + (1 + (q + 2) * ℓ) + 1 + q) ≤ cB (wZ q t) :=
      cB_mono (by unfold wZ; nlinarith)
    have h1' : 2 ^ q * (2 ^ q * (8 * 2 ^ q * cB (1 + (1 + (q + 2) * ℓ) + 1 + q) + 1) + 1) ≤
        2 ^ q * (2 ^ q * (8 * 2 ^ q * cB (wZ q t) + 1) + 1) := by gcongr
    have h3' : 2 ^ q * (2 ^ q * (2 * cB (1 + (1 + (q + 2) * ℓ) + 1 + q) + 1) + 1) ≤
        2 ^ q * (2 ^ q * (2 * cB (wZ q t) + 1) + 1) := by gcongr
    simp only [wordLoopC, cost_bind]
    have e : (ℓ + 1 + 1) * layerB q t = (ℓ + 1) * layerB q t + layerB q t := by ring
    rw [e]
    unfold layerB at ih ⊢
    omega

/-- **The cost of the counted word (A4)**: the Walsh matrix and `8t + 1` layers, every operation
on numbers below `2^{wZ}`. -/
theorem wordC_cost_le {q t : ℕ} (hq : 1 ≤ q) {r : ℕ} (s : Bits (Fin r)) :
    (wordC q t s).cost ≤
      2 ^ q * (2 ^ q * ((2 * q + 1) * cB (wZ q t) + 1) + 1) + (8 * t + 1) * layerB q t := by
  have h1 := walshD_cost_le (Z := wZ q t) (q := q) (by unfold wZ; omega)
  have h2 := wordLoopC_cost_le hq s (bnd_walshD q) (8 * t) le_rfl
  simp only [wordC, cost_bind]
  omega

/-- The values of `gRk` stay below the dimension. -/
lemma gRk_lt (sh : Sec5.Shape) : ∀ k r, r < sh.dim k → gRk sh.dim sh.R k r < sh.dim k
  | 0, _, hr => hr
  | k + 1, r, hr => by
    have hd := Sec5.dim_pos sh k
    have hR := sh.hR k
    have hrd : r / sh.dim k < sh.R k := by
      rw [Nat.div_lt_iff_lt_mul hd]
      have : sh.dim (k + 1) = sh.R k * sh.dim k := rfl
      rw [this] at hr; linarith
    have hg := gRk_lt sh k (r % sh.dim k) (Nat.mod_lt _ hd)
    show r / sh.dim k + sh.R k * gRk sh.dim sh.R k (r % sh.dim k) < sh.R k * sh.dim k
    nlinarith

lemma dim_mono (sh : Sec5.Shape) {k k' : ℕ} (h : k ≤ k') : sh.dim k ≤ sh.dim k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (Nat.le_mul_of_pos_left _ (sh.hR _))

/-- **The cost of the counted relabelling**: four operations per level on numbers at most the
dimension. -/
lemma gRkC_cost_le (sh : Sec5.Shape) {Z : ℕ} :
    ∀ k r, r < sh.dim k → sh.dim k < 2 ^ Z → (gRkC sh.dim sh.R k r).cost ≤ 4 * k * cB Z
  | 0, _, _, _ => by simp [gRkC]
  | k + 1, r, hr, hZ => by
    have hd := Sec5.dim_pos sh k
    have hdk : sh.dim (k + 1) = sh.R k * sh.dim k := rfl
    have hkk : sh.dim k ≤ sh.dim (k + 1) := dim_mono sh (Nat.le_succ k)
    have hRk : sh.R k ≤ sh.dim (k + 1) := by rw [hdk]; exact Nat.le_mul_of_pos_right _ hd
    have ih := gRkC_cost_le sh (Z := Z) k (r % sh.dim k) (Nat.mod_lt _ hd) (by omega)
    have hg := gRk_lt sh k (r % sh.dim k) (Nat.mod_lt _ hd)
    have hrd : r / sh.dim k < sh.R k := by
      rw [Nat.div_lt_iff_lt_mul hd]; rw [hdk] at hr; linarith
    have h1 : cN r (sh.dim k) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have h3 : cN (sh.R k) (gRk sh.dim sh.R k (r % sh.dim k)) ≤ cB Z :=
      cN_le_cB (by omega) (by omega)
    have hp : sh.R k * gRk sh.dim sh.R k (r % sh.dim k) < 2 ^ Z := by
      have : sh.R k * gRk sh.dim sh.R k (r % sh.dim k) < sh.R k * sh.dim k :=
        Nat.mul_lt_mul_of_pos_left hg (sh.hR k)
      omega
    have h4 : cN (r / sh.dim k) (sh.R k * gRk sh.dim sh.R k (r % sh.dim k)) ≤ cB Z :=
      cN_le_cB (by omega) hp
    simp only [gRkC, cost_bind, Gen.divC_cost, Gen.modC_cost, Gen.mulC_cost, addN_cost,
      Gen.divC_val, Gen.modC_val, Gen.mulC_val, gRkC_val]
    nlinarith

section Layout

open Round

/-- **The cost of the counted word at the node** of height `h + 1` (`q = u + β`, `2^q` the
dimension): the word, the counted masks of the ranks and the relabelling. -/
theorem nodeWordC_cost_le {l h : ℕ} (hq : 1 ≤ uB l h + bB l h)
    (hdim : (shp l).dim (h + 1) = 2 ^ (uB l h + bB l h)) {r : ℕ} (s : Bits (Fin r)) :
    (nodeWordC l h s).cost ≤
      2 ^ (uB l h + bB l h) * (2 ^ (uB l h + bB l h) *
          ((2 * (uB l h + bB l h) + 1) * cB (wZ (uB l h + bB l h) (tW l)) + 1) + 1) +
        (8 * tW l + 1) * layerB (uB l h + bB l h) (tW l) +
        2 ^ (uB l h + bB l h) * ((4 * (h + 1) + 1) * cB (uB l h + bB l h + 1) + 1) +
        2 ^ (uB l h + bB l h) * (2 ^ (uB l h + bB l h) + 1) := by
  simp only [nodeWordC, cost_bind]
  have h1 := wordC_cost_le hq s (t := tW l)
  have h2 := tabC_cost_le (nodeIdxC l h) (B := (4 * (h + 1) + 1) * cB (uB l h + bB l h + 1))
    fun i => by
      have hZ : (shp l).dim (h + 1) < 2 ^ (uB l h + bB l h + 1) := by
        rw [hdim]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      have h1 := gRkC_cost_le (shp l) (Z := uB l h + bB l h + 1) (h + 1) i i.isLt hZ
      have hg := gRk_lt (shp l) (h + 1) i i.isLt
      have h2 : cN (gRk (shp l).dim (shp l).R (h + 1) i) (2 ^ (uB l h + bB l h)) ≤
          cB (uB l h + bB l h + 1) :=
        cN_le_cB (by omega) (Nat.pow_lt_pow_right (by norm_num) (by omega))
      simp only [nodeIdxC, cost_bind, gRkC_val, finC_cost]
      nlinarith
  have h3 := subMD_cost_le (tabC ((shp l).dim (h + 1)) (nodeIdxC l h)).val
    (tabC ((shp l).dim (h + 1)) (nodeIdxC l h)).val (wordC (uB l h + bB l h) (tW l) s).val
  have h2' : (tabC ((shp l).dim (h + 1)) (nodeIdxC l h)).cost ≤
      2 ^ (uB l h + bB l h) * ((4 * (h + 1) + 1) * cB (uB l h + bB l h + 1) + 1) := by
    calc _ ≤ (shp l).dim (h + 1) * ((4 * (h + 1) + 1) * cB (uB l h + bB l h + 1) + 1) := h2
      _ = _ := by rw [hdim]
  have h3' : (subMD (tabC ((shp l).dim (h + 1)) (nodeIdxC l h)).val
      (tabC ((shp l).dim (h + 1)) (nodeIdxC l h)).val (wordC (uB l h + bB l h) (tW l) s).val).cost ≤
      2 ^ (uB l h + bB l h) * (2 ^ (uB l h + bB l h) + 1) := by
    calc _ ≤ (shp l).dim (h + 1) * ((shp l).dim (h + 1) + 1) := h3
      _ = _ := by rw [hdim]
  omega

end Layout

end X

end Algo

end Graded
