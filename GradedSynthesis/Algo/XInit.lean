import GradedSynthesis.Algo.XPub
import GradedSynthesis.Algo.XRep
import GradedSynthesis.Algo.XWord
import GradedSynthesis.Algo.CompileK
import GradedSynthesis.Algo.ScaleInt

/-!
# The initial target, executed (Section 9, Eq. (262))

The compiler of Theorem 2.2 starts from the initial target `A₀ = c̃ (1 − 2^{−p−6}) Pad(M)` of
Eq. (262), relabelled to the data index `I = Ix (shp l) (k + 1)` of the layout at `l = q(N)`
through the explicit interface (`Algo.trX`: the numbering `eDataX = σXF` of the data wires by
their ranks, `Round.eDataX_fin`). This file computes its numerators at any exponent
`E ≥ E₀ = 2p + 23 + S` in the order of the ranks of `I`.

* **The data numbers.** The index of rank `r` is the bit string on the data wires whose value,
  read through `σXF` (the wire of rank `d` carries bit `d`), is `gRk dim R (k + 1) r`
  (`bitsVal_ixES`, from `wv_encI` of `Algo/XWord.lean`): the block field of each level moved
  below the child field. `dimsC` computes the dimensions and ratios `dim h = 2^{dimE l h}`,
  `R h = 2^{u}` (`dimsC_val`), `gRkL` the relabelling (`gRkL_val`).
* **The padding.** `Pad(M) = P M P† + (1 − P P†)` has the entry `M (u, v)` at the bit strings of
  values `u, v < N` and the identity elsewhere (`padUnit_apply`).
* **The scale.** `c̃ (1 − 2^{−p−6}) = A / 2^{2p+23}` with the integer
  `A = ctilNum p · (2^{p+6} − 1)` (`initScale_eq`), `ctilNum p` computed by `ctilC`
  (`Algo/ScaleInt.lean`).
* **`initXC N p M E`**: the public data, `A`, the data numbers of all ranks and the entries
  (`entryC`: the input entry times `A` shifted to the exponent `E`, the scale on the diagonal
  outside the input, `0` elsewhere). **`initXC_rep`**: it represents `trX N p M` at `E`
  (`RepX`); `initXC_eq_ofMat`: under the promise it is the canonical representation, of width
  `E + 1`; **`initXC_bnd`**: its numerators are below `2^{E + 2p + S + 14}`;
  **`initXC_cost_le`**: its cost is polynomial in `2^{q(N)}`, `N`, `p`, `S` and `E`
  (`card_IxN`: `|I| = 2^{q(N)}`).
-/

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace Graded

namespace Algo

namespace X

open Exec Round Depth Upper Prog Precision

/-- The value of the explicit data numbering: `σ⁻¹ d` is the data wire of rank `d`. -/
lemma σXF_symm_apply {q : ℕ} (hl : 4095 ≤ Fintype.card (Fin q)) (d : Fin q) :
    ((Rk.rk ((σXF hl).symm d) : Fin (Rk.card (DWL (Fintype.card (Fin q))))) : ℕ) = d := by
  have h := (σXF hl).apply_symm_apply d
  have e : ∀ w, (((σXF hl) w : Fin q) : ℕ) = (Rk.rk w : ℕ) := fun w => rfl
  have := congrArg Fin.val h
  rw [e] at this
  exact this

/-- `bitsVal` is the sum of the bits. -/
lemma bitsVal_eq_sum {k : ℕ} (y : Bits (Fin k)) :
    bitsVal y = ∑ d : Fin k, (y d).toNat * 2 ^ (d : ℕ) := by
  unfold bitsVal
  rw [finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  cases y d <;> rfl

/-- **The data number of an index**: the value of the bit string of the index of rank `r`
on the data qubits, through the explicit interface, is `gRk dim R (k + 1) r`. -/
lemma bitsVal_ixES {q : ℕ} (hl : 4095 ≤ Fintype.card (Fin q))
    (i : Sec5.Ix (shp (Fintype.card (Fin q))) (kk (Fintype.card (Fin q)) + 1)) :
    bitsVal ((ixES (Fin q) hl (eDataX (Fin q) hl)).symm i) =
      gRk (shp (Fintype.card (Fin q))).dim (shp (Fintype.card (Fin q))).R
        (kk (Fintype.card (Fin q)) + 1) (Rk.rk i : ℕ) := by
  rw [← wv_encI hl (kk (Fintype.card (Fin q)) + 1) i, eDataX_fin, bitsVal_eq_sum, wv]
  set f := (encI (enc0L (Fintype.card (Fin q))) (encBL hl) (kk (Fintype.card (Fin q)) + 1)).symm i
  have hc : Rk.card (DWL (Fintype.card (Fin q))) = q :=
    (Rk.card_eq_fintypeCard.trans (card_DWL hl)).trans (Fintype.card_fin q)
  have hx : ∀ d : Fin q, (ixES (Fin q) hl (σXF hl)).symm i d = f ((σXF hl).symm d) := fun d => rfl
  refine Fintype.sum_equiv (finCongr hc.symm) _ _ fun d => ?_
  rw [hx]
  have hr : (σXF hl).symm d = Rk.unrk (finCongr hc.symm d) := by
    rw [← Rk.unrk_rk ((σXF hl).symm d)]
    congr 1
    ext
    rw [σXF_symm_apply]
    simp
  rw [hr]
  simp

/-- Sums over the encodings of `Fin N` in `k` qubits. -/
lemma sum_enc {N k : ℕ} (hN : N ≤ 2 ^ k) (x : Bits (Fin k)) (f : Fin N → ℂ) :
    ∑ a : Fin N, (if x = binEnc k a then f a else 0) =
      if h : bitsVal x < N then f ⟨bitsVal x, h⟩ else 0 := by
  by_cases h : bitsVal x < N
  · rw [dif_pos h, Finset.sum_eq_single ⟨bitsVal x, h⟩]
    · rw [if_pos (binEnc_bitsVal x).symm]
    · intro a _ ha
      rw [if_neg]
      intro hx
      apply ha
      ext
      show (a : ℕ) = bitsVal x
      rw [hx, bitsVal_binEnc (lt_of_lt_of_le a.isLt hN)]
    · simp
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]
    intro hx
    apply h
    rw [hx, bitsVal_binEnc (lt_of_lt_of_le a.isLt hN)]
    exact a.isLt

/-- **The entries of the padded matrix**: `M` at the encodings of `Fin N`, the identity
elsewhere. -/
lemma padUnit_apply {N k : ℕ} (hN : N ≤ 2 ^ k) (U : Matrix (Fin N) (Fin N) ℂ)
    (x y : Bits (Fin k)) :
    padUnit k U x y = if h : bitsVal x < N ∧ bitsVal y < N then
      U ⟨bitsVal x, h.1⟩ ⟨bitsVal y, h.2⟩ else if x = y then 1 else 0 := by
  have hP : ∀ (z : Bits (Fin k)) (a : Fin N),
      padIso N k z a = if z = binEnc k a then 1 else 0 := fun z a => by
    simp [padIso, bemb_apply]
  have h1 : (padIso N k * U * (padIso N k)ᴴ) x y =
      if hy : bitsVal y < N then (if hx : bitsVal x < N then
        U ⟨bitsVal x, hx⟩ ⟨bitsVal y, hy⟩ else 0) else 0 := by
    rw [Matrix.mul_apply]
    have e : ∀ b : Fin N, (padIso N k * U) x b * (padIso N k)ᴴ b y =
        if y = binEnc k b then (∑ a : Fin N, if x = binEnc k a then U a b else 0) else 0 := by
      intro b
      rw [Matrix.conjTranspose_apply, hP, Matrix.mul_apply]
      simp only [hP, ite_mul, one_mul, zero_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun b _ => e b, sum_enc hN y]
    by_cases hy : bitsVal y < N
    · rw [dif_pos hy, dif_pos hy, sum_enc hN x]
    · rw [dif_neg hy, dif_neg hy]
  have h2 : (padIso N k * (padIso N k)ᴴ) x y =
      if bitsVal x < N ∧ x = y then 1 else 0 := by
    rw [Matrix.mul_apply]
    have e : ∀ a : Fin N, padIso N k x a * (padIso N k)ᴴ a y =
        if x = binEnc k a then (if y = binEnc k a then 1 else 0) else 0 := by
      intro a
      rw [Matrix.conjTranspose_apply, hP, hP]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun a _ => e a, sum_enc hN x]
    by_cases hx : bitsVal x < N
    · rw [dif_pos hx]
      have : (y = binEnc k (bitsVal x)) ↔ x = y := by
        rw [binEnc_bitsVal]; exact eq_comm
      simp only [this, hx, true_and]
    · rw [dif_neg hx]; simp [hx]
  rw [padUnit, Matrix.add_apply, Matrix.sub_apply, h1, h2, Matrix.one_apply]
  by_cases hx : bitsVal x < N <;> by_cases hy : bitsVal y < N
  · simp only [hx, hy, and_self, dif_pos, true_and]
    split_ifs <;> ring
  · have hne : x ≠ y := fun e => hy (e ▸ hx)
    simp [hx, hy, hne]
  · have hne : x ≠ y := fun e => hx (e ▸ hy)
    simp [hx, hy, hne]
  · simp only [hx, hy, and_false, dif_neg, not_false_eq_true, false_and, if_false, zero_add,
      sub_zero]

/-! ### The scale -/

/-- **The scale of the initial target**: `c̃ (1 − 2^{−p−6}) = A/2^{2p+23}` with the integer
`A = ctilNum p · (2^{p+6} − 1)`. -/
lemma initScale_eq (p : ℕ) : ((ctil p * (1 - (2⁻¹ : ℝ) ^ (p + 6)) : ℝ) : ℂ) =
    ((ctilNum p * (2 ^ (p + 6) - 1) : ℕ) : ℂ) / 2 ^ (2 * p + 23) := by
  rw [← ctilNum_div]
  have h1 : (1 : ℕ) ≤ 2 ^ (p + 6) := Nat.one_le_two_pow
  have e1 : ((2 ^ (p + 6) - 1 : ℕ) : ℂ) = 2 ^ (p + 6) - 1 := by
    rw [Nat.cast_sub h1]; push_cast; ring
  have e2 : (((ctilNum p : ℝ) / 2 ^ (p + 17) * (1 - (2⁻¹ : ℝ) ^ (p + 6)) : ℝ) : ℂ) =
      (ctilNum p : ℂ) / 2 ^ (p + 17) * (1 - (2⁻¹ : ℂ) ^ (p + 6)) := by
    push_cast; ring
  rw [Nat.cast_mul, e1, e2, show 2 * p + 23 = (p + 17) + (p + 6) by ring,
    pow_add (2 : ℂ) (p + 17) (p + 6), inv_pow]
  have ha : (2 : ℂ) ^ (p + 17) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hb : (2 : ℂ) ^ (p + 6) ≠ 0 := pow_ne_zero _ two_ne_zero
  generalize (2 : ℂ) ^ (p + 17) = a at ha ⊢
  generalize (2 : ℂ) ^ (p + 6) = b at hb ⊢
  generalize (ctilNum p : ℂ) = c
  field_simp

/-! ### Entries -/

/-- The entry `(u, v)` of the input, and `0` outside its range (a read of the input). -/
def readM {N : ℕ} (M : InMat N) (u v : ℕ) : DyC :=
  if h : u < N ∧ v < N then M ⟨u, h.1⟩ ⟨v, h.2⟩ else ⟨⟨0, 0⟩, ⟨0, 0⟩⟩

/-- **The counted numerators of `(A/2^{e₀}) z`** at the exponent `e₀ + k`: a product and a shift
per part. -/
def scaleC (A k : ℕ) (z : DyC) : Cnt (ℤ × ℤ) := do
  let kr ← Gen.subC k z.re.exp
  let x ← X.mulZ (A : ℤ) z.re.num
  let x' ← shlZ x kr
  let ki ← Gen.subC k z.im.exp
  let y ← X.mulZ (A : ℤ) z.im.num
  let y' ← shlZ y ki
  pure (x', y')

/-- The numerators of `scaleC`. -/
lemma scaleC_val (A k : ℕ) (z : DyC) : (scaleC A k z).val =
    ((A : ℤ) * z.re.num * 2 ^ (k - z.re.exp), (A : ℤ) * z.im.num * 2 ^ (k - z.im.exp)) := by
  simp [scaleC]

/-- `2^{k − e} = 2^k / 2^e` for `e ≤ k`. -/
lemma pow_sub_eq {e k : ℕ} (h : e ≤ k) : (2 : ℂ) ^ (k - e) = 2 ^ k / 2 ^ e := by
  rw [eq_div_iff (pow_ne_zero _ two_ne_zero), ← pow_add, Nat.sub_add_cancel h]

/-- **The scaled entry**: at the exponent `e₀ + k` the numerators represent `(A/2^{e₀}) z`, for
dyadic parts with exponents at most `k`. -/
lemma gdv_scaleC {A k e0 : ℕ} {z : DyC} (hre : z.re.exp ≤ k) (him : z.im.exp ≤ k) :
    gdv (e0 + k) (scaleC A k z).val = ((A : ℂ) / 2 ^ e0) * z.val := by
  rw [scaleC_val, gdv, DyC.val, Complex.mk_eq_add_mul_I, Dy.val, Dy.val]
  push_cast
  rw [pow_sub_eq hre, pow_sub_eq him, pow_add]
  field_simp

/-- **The counted entry of the initial target** at the ranks `a, b` with the data numbers
`u, v`: the scaled input entry if `u, v < N`, the scale on the diagonal, `0` elsewhere. -/
def entryC {N : ℕ} (M : InMat N) (A k u v a b : ℕ) : Cnt (ℤ × ℤ) := do
  let cu ← Gen.ltC u N
  let cv ← Gen.ltC v N
  let d ← eqN a b
  if cu && cv then scaleC A k (readM M u v)
  else if d then do
    let s ← shlZ (A : ℤ) k
    pure (s, 0)
  else pure (0, 0)

/-- **The value of a counted entry.** -/
lemma entryC_val {N : ℕ} (M : InMat N) (A k u v a b : ℕ) : (entryC M A k u v a b).val =
    if u < N ∧ v < N then (scaleC A k (readM M u v)).val
    else if a = b then ((A : ℤ) * 2 ^ k, 0) else (0, 0) := by
  by_cases h1 : u < N ∧ v < N
  · simp [entryC, h1.1, h1.2]
  · by_cases h2 : a = b
    · simp [entryC, h2, h1]
    · simp [entryC, h2, h1]

/-! ### The data numbers of the ranks -/

/-- The dimensions and splitting ratios of the heights below `k`, the highest first. -/
def dimsL (l k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).reverse.map fun i => ((shp l).dim i, (shp l).R i)

/-- **The counted dimensions and splitting ratios** of the heights below `k`: `dim i = 2^{dimE}`
and `R i = 2^{u}` by doublings. -/
def dimsC (l : ℕ) : ℕ → Cnt (List (ℕ × ℕ))
  | 0 => pure []
  | k + 1 => do
    let rest ← dimsC l k
    let z ← dimEC l k
    let D ← Gen.pow2C z
    let kk' ← kkC l
    let j ← Gen.subC kk' k
    let u ← uuC l j
    let R ← Gen.pow2C u
    pure ((D, R) :: rest)

/-- **The counted dimensions and ratios are `dimsL`.** -/
lemma dimsC_val (l : ℕ) : ∀ k, (dimsC l k).val = dimsL l k
  | 0 => rfl
  | k + 1 => by
    simp only [dimsC, val_bind, dimsC_val l k, dimEC_val, Gen.pow2C_val, kkC_val, Gen.subC_val,
      uuC_val, val_pure, dimsL, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, dim_shp_pow]
    rfl

/-- **The counted relabelling of a rank into a data number**, level by level from the root
(`gRk`): a quotient, a remainder, a product and a sum per level. -/
def gRkL : List (ℕ × ℕ) → ℕ → Cnt ℕ
  | [], r => pure r
  | (D, R) :: rest, r => do
    let i ← Gen.divC r D
    let r' ← Gen.modC r D
    let g ← gRkL rest r'
    let p ← Gen.mulC R g
    addN i p

/-- **The counted relabelling computes `gRk`.** -/
lemma gRkL_val (D R : ℕ → ℕ) : ∀ k r,
    (gRkL ((List.range k).reverse.map fun i => (D i, R i)) r).val = gRk D R k r
  | 0, r => rfl
  | k + 1, r => by
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, gRkL, val_bind, Gen.divC_val, Gen.modC_val,
      gRkL_val D R k, Gen.mulC_val, addN_val, gRk]

/-! ### The initial target -/

/-- The data index of the layout of the input. -/
abbrev IxN (N : ℕ) : Type :=
  Sec5.Ix (shp (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1)

/-- **The counted initial target** at the exponent `E`: the public data, the numerator `A` of
the scale, the data numbers of all ranks and the entries. -/
def initXC (N p : ℕ) (M : InMat N) (E : ℕ) : Cnt (DM (Rk.card (IxN N)) (Rk.card (IxN N))) := do
  let q ← qOfC N
  let K ← kkC q
  let K1 ← addN K 1
  let ds ← dimsC q K1
  let c ← ctilC p
  let p6 ← addN p 6
  let t ← Gen.pow2C p6
  let t1 ← Gen.subC t 1
  let A ← Gen.mulC c t1
  let p2 ← Gen.mulC 2 p
  let e0 ← addN p2 23
  let k ← Gen.subC E e0
  let ns ← tabC _ fun a => gRkL ds a
  tab2C _ _ fun a b => entryC M A k (ns a) (ns b) a b

/-- Two indices have the same bit string iff they have the same rank. -/
lemma ixES_symm_inj {q : ℕ} (hl : 4095 ≤ Fintype.card (Fin q))
    (i j : Sec5.Ix (shp (Fintype.card (Fin q))) (kk (Fintype.card (Fin q)) + 1)) :
    (ixES (Fin q) hl (eDataX (Fin q) hl)).symm i = (ixES (Fin q) hl (eDataX (Fin q) hl)).symm j ↔
      ((Rk.rk i : Fin _) : ℕ) = (Rk.rk j : ℕ) := by
  rw [(ixES (Fin q) hl (eDataX (Fin q) hl)).symm.injective.eq_iff, ← Fin.ext_iff, Rk.rk_inj]

/-- The exponents of the input entries are at most `E − (2p + 23)` for `E ≥ E₀`. -/
lemma exp_le_of_size {N : ℕ} (M : InMat N) {E p : ℕ} (hE : E0 p M.size ≤ E) (u v : Fin N) :
    (M u v).re.exp ≤ E - (2 * p + 23) ∧ (M u v).im.exp ≤ E - (2 * p + 23) := by
  have h := M.size_le u v
  have h1 : (M u v).re.exp + 1 ≤ (M u v).size :=
    (le_max_right _ _).trans (le_max_left (M u v).re.size (M u v).im.size)
  have h2 : (M u v).im.exp + 1 ≤ (M u v).size :=
    (le_max_right _ _).trans (le_max_right (M u v).re.size (M u v).im.size)
  unfold E0 at hE
  constructor <;> omega

/-- **The counted initial target represents `trX N p M`** at every exponent `E ≥ E₀`: the
initial target `c̃ (1 − 2^{−p−6}) Pad(M)` relabelled through the explicit interface. -/
theorem initXC_rep (N p : ℕ) (M : InMat N) {E : ℕ} (hE : E0 p M.size ≤ E) :
    RepX E (initXC N p M E).val (trX N p M) := by
  intro i j
  have hq : (qOfC N).val = Fintype.card (Fin (qOf N)) := by rw [qOfC_val, Fintype.card_fin]
  obtain ⟨k, rfl⟩ : ∃ k, E = 2 * p + 23 + k := ⟨E - (2 * p + 23), by unfold E0 at hE; omega⟩
  simp only [initXC, val_bind, hq, kkC_val, addN_val, dimsC_val, ctilC_val, Gen.pow2C_val,
    Gen.subC_val, Gen.mulC_val, tab2C_val, tabC_val, toC_apply, dimsL, gRkL_val, entryC_val,
    Nat.add_sub_cancel_left]
  rw [← bitsVal_ixES (hlN N) i, ← bitsVal_ixES (hlN N) j]
  have hR : trX N p M i j = initT p (ctil p) M.val
      ((ixES (Fin (qOf N)) (hlN N) (eDataX (Fin (qOf N)) (hlN N))).symm i)
      ((ixES (Fin (qOf N)) (hlN N) (eDataX (Fin (qOf N)) (hlN N))).symm j) := rfl
  rw [hR]
  have hxy := ixES_symm_inj (hlN N) i j
  set x := (ixES (Fin (qOf N)) (hlN N) (eDataX (Fin (qOf N)) (hlN N))).symm i
  set y := (ixES (Fin (qOf N)) (hlN N) (eDataX (Fin (qOf N)) (hlN N))).symm j
  rw [initT, Matrix.smul_apply, smul_eq_mul, padUnit_apply (le_two_pow_qOf N), initScale_eq]
  generalize ctilNum p * (2 ^ (p + 6) - 1) = A
  by_cases h : bitsVal x < N ∧ bitsVal y < N
  · rw [if_pos h, dif_pos h, readM, dif_pos h]
    obtain ⟨h1, h2⟩ := exp_le_of_size M hE ⟨bitsVal x, h.1⟩ ⟨bitsVal y, h.2⟩
    rw [Nat.add_sub_cancel_left] at h1 h2
    rw [gdv_scaleC h1 h2]
    rfl
  · rw [if_neg h, dif_neg h]
    by_cases he : x = y
    · rw [if_pos (hxy.1 he), if_pos he, gdv]
      push_cast
      rw [pow_add (2 : ℂ) (2 * p + 23) k]
      have ha : (2 : ℂ) ^ (2 * p + 23) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hb : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
      generalize (2 : ℂ) ^ (2 * p + 23) = a at ha ⊢
      generalize (2 : ℂ) ^ k = b at hb ⊢
      rw [zero_mul, add_zero]
      field_simp
    · rw [if_neg (fun h' => he (hxy.2 h')), if_neg he, gdv]
      simp only [Int.cast_zero, zero_mul, add_zero, zero_div, mul_zero]

/-! ### Widths -/

/-- The numerator of `c̃` is below `2^{p+7}` (`2s < 2^{−10}`). -/
lemma ctilNum_lt (p : ℕ) : ctilNum p < 2 ^ (p + 7) := by
  rw [ctilNum_eq]
  have hs := sAmp_pos
  have h := two_sAmp_lt
  have e : (2⁻¹ : ℝ) ^ 10 * 2 ^ (p + 17) = 2 ^ (p + 7) := by
    rw [show p + 17 = (p + 7) + 10 by ring, pow_add]; field_simp
  rw [Nat.floor_lt (by positivity)]
  push_cast
  calc 2 * sAmp * 2 ^ (p + 17) < 2⁻¹ ^ 10 * 2 ^ (p + 17) := by gcongr
    _ = 2 ^ (p + 7) := e

/-- The numerator `A = ctilNum p · (2^{p+6} − 1)` of the scale is below `2^{2p+13}`. -/
lemma initNum_lt (p : ℕ) : ctilNum p * (2 ^ (p + 6) - 1) < 2 ^ (2 * p + 13) := by
  have h1 := ctilNum_lt p
  have h2 : 2 ^ (p + 6) - 1 < 2 ^ (p + 6) := by have := Nat.one_le_two_pow (n := p + 6); omega
  calc ctilNum p * (2 ^ (p + 6) - 1) < 2 ^ (p + 7) * 2 ^ (p + 6) :=
        Nat.mul_lt_mul'' h1 h2
    _ = 2 ^ (2 * p + 13) := by rw [← pow_add]; ring_nf

/-- The numerators of the input entries are below `2^S`. -/
lemma natAbs_num_lt {N : ℕ} (M : InMat N) (u v : Fin N) :
    (M u v).re.num.natAbs < 2 ^ M.size ∧ (M u v).im.num.natAbs < 2 ^ M.size := by
  have h := M.size_le u v
  have h1 : Nat.size (M u v).re.num.natAbs ≤ (M u v).size :=
    (le_max_left _ _).trans (le_max_left (M u v).re.size (M u v).im.size)
  have h2 : Nat.size (M u v).im.num.natAbs ≤ (M u v).size :=
    (le_max_left _ _).trans (le_max_right (M u v).re.size (M u v).im.size)
  exact ⟨(Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)),
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

/-- A scaled numerator is below `2^Z` when `A 2^{S + k} < 2^Z`. -/
lemma abs_scale_lt {A : ℕ} {num : ℤ} {S k e Z : ℕ} (hA : A * 2 ^ (S + k) < 2 ^ Z)
    (hn : num.natAbs < 2 ^ S) : |(A : ℤ) * num * 2 ^ (k - e)| < 2 ^ Z := by
  have h1 : ((A : ℤ) * num * 2 ^ (k - e)).natAbs ≤ A * 2 ^ S * 2 ^ k := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
    simp only [Int.reduceAbs]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hn.le)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : A * 2 ^ S * 2 ^ k = A * 2 ^ (S + k) := by rw [pow_add]; ring
  have h3 : ((A : ℤ) * num * 2 ^ (k - e)).natAbs < 2 ^ Z := by omega
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h3

/-- **The width of the initial target**: all numerators are below `2^{E + 2p + S + 14}`. -/
theorem initXC_bnd (N p : ℕ) (M : InMat N) (E : ℕ) :
    Bnd (E + 2 * p + M.size + 14) (initXC N p M E).val := by
  intro a b
  simp only [initXC, val_bind, tab2C_val, tabC_val, entryC_val, Gen.subC_val, Gen.mulC_val,
    addN_val, Gen.pow2C_val, ctilC_val]
  have hA := initNum_lt p
  generalize ctilNum p * (2 ^ (p + 6) - 1) = A at hA ⊢
  have hk : E - (2 * p + 23) ≤ E := Nat.sub_le _ _
  generalize E - (2 * p + 23) = k at hk ⊢
  have hA' : A * 2 ^ (M.size + k) < 2 ^ (E + 2 * p + M.size + 14) := by
    calc A * 2 ^ (M.size + k) < 2 ^ (2 * p + 13) * 2 ^ (M.size + k) :=
          Nat.mul_lt_mul_of_pos_right hA (by positivity)
      _ = 2 ^ (2 * p + 13 + (M.size + k)) := by rw [← pow_add]
      _ ≤ 2 ^ (E + 2 * p + M.size + 14) := Nat.pow_le_pow_right (by norm_num) (by omega)
  split_ifs with h1 h2
  · rw [readM, dif_pos h1, scaleC_val]
    obtain ⟨n1, n2⟩ := natAbs_num_lt M ⟨_, h1.1⟩ ⟨_, h1.2⟩
    exact ⟨abs_scale_lt hA' n1, abs_scale_lt hA' n2⟩
  · refine ⟨?_, by simp⟩
    have h3 : A * 2 ^ k ≤ A * 2 ^ (M.size + k) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4 : ((A : ℤ) * 2 ^ k).natAbs = A * 2 ^ k := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]; rfl
    rw [Int.abs_eq_natAbs, h4]
    exact_mod_cast h3.trans_lt hA'
  · exact ⟨by simp, by simp⟩

/-! ### Costs -/

/-- The dimension exponents of the layout are at most `l`. -/
lemma dimE_le_self {l k : ℕ} (hl : 4095 ≤ l) (hk : k ≤ kk l + 1) : dimE l k ≤ l := by
  have h := dim_shp hl k hk
  rw [dim_shp_pow] at h
  rw [Nat.pow_right_injective (le_refl 2) h]
  exact zexp_le l _ hl

/-- The dimensions of the layout are at most `2^l`. -/
lemma dim_le_pow {l k : ℕ} (hl : 4095 ≤ l) (hk : k ≤ kk l + 1) : (shp l).dim k ≤ 2 ^ l := by
  rw [dim_shp_pow]
  exact Nat.pow_le_pow_right (by norm_num) (dimE_le_self hl hk)

/-- The root dimension of the layout is `2^l`. -/
lemma dim_root {l : ℕ} (hl : 4095 ≤ l) : (shp l).dim (kk l + 1) = 2 ^ l := by
  rw [dim_shp hl _ le_rfl, Nat.sub_self, zexp_zero]

/-- **The data index of the input has `2^{q(N)}` elements.** -/
lemma card_IxN (N : ℕ) : Rk.card (IxN N) = 2 ^ qOf N :=
  (rkcard_Ix _ _).trans (by rw [dim_root (hlN N), Fintype.card_fin])

/-- The relabelling maps the ranks below `dim k` to numbers below `dim k`. -/
lemma gRk_lt_dim (l : ℕ) : ∀ k r, r < (shp l).dim k →
    gRk (shp l).dim (shp l).R k r < (shp l).dim k
  | 0, r, h => h
  | k + 1, r, h => by
    have hD := Sec5.dim_pos (shp l) k
    have hd : (shp l).dim (k + 1) = (shp l).R k * (shp l).dim k := rfl
    have hq : r / (shp l).dim k < (shp l).R k :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hd]; omega)
    have hg := gRk_lt_dim l k (r % (shp l).dim k) (Nat.mod_lt _ hD)
    rw [gRk, hd]
    calc r / (shp l).dim k + (shp l).R k * gRk (shp l).dim (shp l).R k (r % (shp l).dim k)
        < (shp l).R k + (shp l).R k * gRk (shp l).dim (shp l).R k (r % (shp l).dim k) := by
          omega
      _ = (shp l).R k * (gRk (shp l).dim (shp l).R k (r % (shp l).dim k) + 1) := by ring
      _ ≤ (shp l).R k * (shp l).dim k := Nat.mul_le_mul_left _ hg

/-- The dimensions and ratios below `k + 1`: height `k` first. -/
lemma dimsL_succ (l k : ℕ) :
    dimsL l (k + 1) = ((shp l).dim k, (shp l).R k) :: dimsL l k := by
  simp [dimsL, List.range_succ]

/-- The counted relabelling along the dimensions of the layout. -/
lemma gRkL_dimsL_val (l k r : ℕ) :
    (gRkL (dimsL l k) r).val = gRk (shp l).dim (shp l).R k r :=
  gRkL_val (shp l).dim (shp l).R k r

/-- **The cost of the relabelling of a rank**: four operations per level on numbers below
`2^{l+1}`. -/
lemma gRkL_cost_le {l : ℕ} (hl : 4095 ≤ l) : ∀ k, k ≤ kk l + 1 → ∀ r, r < (shp l).dim k →
    (gRkL (dimsL l k) r).cost ≤ k * (4 * cB (l + 1))
  | 0, _, r, _ => by simp [dimsL, gRkL]
  | k + 1, hk, r, hr => by
    have hD := Sec5.dim_pos (shp l) k
    have hd : (shp l).dim (k + 1) = (shp l).R k * (shp l).dim k := rfl
    have hdk := dim_le_pow hl (k := k) (by omega)
    have hdk1 := dim_le_pow hl (k := k + 1) hk
    have hR : (shp l).R k ≤ (shp l).dim (k + 1) := by rw [hd]; exact Nat.le_mul_of_pos_right _ hD
    have hmod : r % (shp l).dim k < (shp l).dim k := Nat.mod_lt _ hD
    have ih := gRkL_cost_le hl k (by omega) (r % (shp l).dim k) hmod
    have hg := gRk_lt_dim l k (r % (shp l).dim k) hmod
    have hq : r / (shp l).dim k < (shp l).R k :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hd]; omega)
    have hp : (shp l).R k * gRk (shp l).dim (shp l).R k (r % (shp l).dim k) <
        (shp l).dim (k + 1) := by
      rw [hd]; exact Nat.mul_lt_mul_of_pos_left hg (by have := (shp l).hR k; omega)
    have hZ : 2 ^ l < 2 ^ (l + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have c1 : cN r ((shp l).dim k) ≤ cB (l + 1) := cN_le_cB (by omega) (by omega)
    have c3 : cN ((shp l).R k) (gRk (shp l).dim (shp l).R k (r % (shp l).dim k)) ≤ cB (l + 1) :=
      cN_le_cB (by omega) (by omega)
    have c4 : cN (r / (shp l).dim k)
        ((shp l).R k * gRk (shp l).dim (shp l).R k (r % (shp l).dim k)) ≤ cB (l + 1) :=
      cN_le_cB (by omega) (by omega)
    rw [dimsL_succ]
    simp only [gRkL, cost_bind, Gen.divC_cost, Gen.divC_val, Gen.modC_cost, Gen.modC_val,
      gRkL_dimsL_val, Gen.mulC_cost, Gen.mulC_val, addN_cost]
    rw [add_one_mul k]
    omega

/-- **The cost of the dimensions and splitting ratios** of the heights below `k ≤ k_l + 1`. -/
lemma dimsC_cost_le {l : ℕ} (hl : 4095 ≤ l) : ∀ k, k ≤ kk l + 1 →
    (dimsC l k).cost ≤ k * (50 * vS l + l * cB (l + 1))
  | 0, _ => by simp [dimsC]
  | k + 1, hk => by
    have ih := dimsC_cost_le hl k (by omega)
    have hkk := kk_le_self l
    have c1 := dimEC_cost_le l k (by omega)
    have c1' : (k + 2) * (50 * wS l) ≤ 50 * vS l := mul50_le (by omega)
    have e1 : (k + 2) * (50 * wS l) = (k + 1) * (50 * wS l) + 50 * wS l := by ring
    have hz := dimE_le_self hl (k := k) (by omega)
    have c2 : (Gen.pow2C (dimE l k)).cost ≤ l * cB (l + 1) :=
      (Gen.pow2C_cost_le _).trans (Nat.mul_le_mul hz (cB_mono (by omega)))
    have c3 := kkC_cost_le l
    have c4 : cN (kk l) k ≤ cS l := cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
    have c5 := uuC_cost_le (l := l) (j := kk l - k) (by omega)
    have c6 := pow2C_le_wS (l := l) (j := uu l (kk l - k))
      (by have := uu_le_self l (kk l - k); omega)
    have w1 := cS_le_wS l
    simp only [dimsC, cost_bind, dimsC_val, dimEC_val, Gen.pow2C_val, kkC_val, Gen.subC_cost,
      Gen.subC_val, uuC_val, cost_pure, add_zero]
    rw [add_one_mul k]
    omega

/-- **The cost of an entry**: at most nine operations on numbers below `2^Z`. -/
lemma entryC_cost_le {N : ℕ} (M : InMat N) {A k u v a b Z : ℕ}
    (hA : A * 2 ^ (M.size + k) < 2 ^ Z) (hk : k < Z) (hS : M.size ≤ Z) (hu : u < 2 ^ Z)
    (hv : v < 2 ^ Z) (hN : N < 2 ^ Z) (ha : a < 2 ^ Z) (hb : b < 2 ^ Z) :
    (entryC M A k u v a b).cost ≤ 9 * cB Z := by
  have h2k : 2 ^ k < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) hk
  have hkZ : k < 2 ^ Z := hk.trans Nat.lt_two_pow_self
  have hAk : A * 2 ^ k ≤ A * 2 ^ (M.size + k) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hA1 : A ≤ A * 2 ^ k := Nat.le_mul_of_pos_right _ (by omega)
  have c1 : cN u N ≤ cB Z := cN_le_cB hu hN
  have c2 : cN v N ≤ cB Z := cN_le_cB hv hN
  have c3 : cN a b ≤ cB Z := cN_le_cB ha hb
  have one : 1 ≤ cB Z := one_le_cB Z
  by_cases h : u < N ∧ v < N
  · have hS' : ∀ (z : DyC), z = M ⟨u, h.1⟩ ⟨v, h.2⟩ → (scaleC A k z).cost ≤ 6 * cB Z := by
      rintro z rfl
      obtain ⟨n1, n2⟩ := natAbs_num_lt M ⟨u, h.1⟩ ⟨v, h.2⟩
      have hsz := M.size_le ⟨u, h.1⟩ ⟨v, h.2⟩
      have e1 : (M ⟨u, h.1⟩ ⟨v, h.2⟩).re.exp + 1 ≤ (M ⟨u, h.1⟩ ⟨v, h.2⟩).size :=
        (le_max_right _ _).trans (le_max_left _ _)
      have e2 : (M ⟨u, h.1⟩ ⟨v, h.2⟩).im.exp + 1 ≤ (M ⟨u, h.1⟩ ⟨v, h.2⟩).size :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hSZ : 2 ^ M.size ≤ A * 2 ^ (M.size + k) ∨ A = 0 := by
        rcases Nat.eq_zero_or_pos A with h0 | h0
        · exact Or.inr h0
        · left
          calc 2 ^ M.size ≤ 2 ^ (M.size + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ ≤ A * 2 ^ (M.size + k) := Nat.le_mul_of_pos_left _ h0
      have hn1 : (M ⟨u, h.1⟩ ⟨v, h.2⟩).re.num.natAbs < 2 ^ Z := by
        have : 2 ^ M.size ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hS
        omega
      have hn2 : (M ⟨u, h.1⟩ ⟨v, h.2⟩).im.num.natAbs < 2 ^ Z := by
        have : 2 ^ M.size ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hS
        omega
      have hx1 : A * (M ⟨u, h.1⟩ ⟨v, h.2⟩).re.num.natAbs < 2 ^ Z := by
        calc A * _ ≤ A * 2 ^ M.size := Nat.mul_le_mul_left _ n1.le
          _ ≤ A * 2 ^ (M.size + k) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
          _ < 2 ^ Z := hA
      have hx2 : A * (M ⟨u, h.1⟩ ⟨v, h.2⟩).im.num.natAbs < 2 ^ Z := by
        calc A * _ ≤ A * 2 ^ M.size := Nat.mul_le_mul_left _ n2.le
          _ ≤ A * 2 ^ (M.size + k) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
          _ < 2 ^ Z := hA
      have p1 : 2 ^ (k - (M ⟨u, h.1⟩ ⟨v, h.2⟩).re.exp) < 2 ^ Z :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) h2k
      have p2 : 2 ^ (k - (M ⟨u, h.1⟩ ⟨v, h.2⟩).im.exp) < 2 ^ Z :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) h2k
      have d1 : cN k (M ⟨u, h.1⟩ ⟨v, h.2⟩).re.exp ≤ cB Z := cN_le_cB hkZ (by
        have := Nat.lt_two_pow_self (n := (M ⟨u, h.1⟩ ⟨v, h.2⟩).re.exp)
        have : 2 ^ (M ⟨u, h.1⟩ ⟨v, h.2⟩).re.exp ≤ 2 ^ Z :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
      have d2 : cN k (M ⟨u, h.1⟩ ⟨v, h.2⟩).im.exp ≤ cB Z := cN_le_cB hkZ (by
        have := Nat.lt_two_pow_self (n := (M ⟨u, h.1⟩ ⟨v, h.2⟩).im.exp)
        have : 2 ^ (M ⟨u, h.1⟩ ⟨v, h.2⟩).im.exp ≤ 2 ^ Z :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
      have d3 : cN A (M ⟨u, h.1⟩ ⟨v, h.2⟩).re.num.natAbs ≤ cB Z := cN_le_cB (by omega) hn1
      have d4 : cN A (M ⟨u, h.1⟩ ⟨v, h.2⟩).im.num.natAbs ≤ cB Z := cN_le_cB (by omega) hn2
      have d5 : cN (A * (M ⟨u, h.1⟩ ⟨v, h.2⟩).re.num.natAbs)
          (2 ^ (k - (M ⟨u, h.1⟩ ⟨v, h.2⟩).re.exp)) ≤ cB Z := cN_le_cB hx1 p1
      have d6 : cN (A * (M ⟨u, h.1⟩ ⟨v, h.2⟩).im.num.natAbs)
          (2 ^ (k - (M ⟨u, h.1⟩ ⟨v, h.2⟩).im.exp)) ≤ cB Z := cN_le_cB hx2 p2
      simp only [scaleC, cost_bind, Gen.subC_cost, Gen.subC_val, mulZ_cost, mulZ_val, shlZ_cost,
        cost_pure, add_zero, Int.natAbs_mul, Int.natAbs_natCast]
      omega
    have hs := hS' _ rfl
    have e : (entryC M A k u v a b).cost = cN u N + (cN v N + (cN a b +
        (scaleC A k (M ⟨u, h.1⟩ ⟨v, h.2⟩)).cost)) := by
      simp [entryC, h.1, h.2, readM]
    omega
  · have e : (entryC M A k u v a b).cost ≤ cN u N + (cN v N + (cN a b + cN A (2 ^ k))) := by
      by_cases hab : a = b
      · simp [entryC, hab, h]
      · simp [entryC, hab, h]
    have c4 : cN A (2 ^ k) ≤ cB Z := cN_le_cB (by omega) h2k
    omega

/-- The bit bound of the entries, ranks and data numbers of the initial target. -/
def zI (N p S E : ℕ) : ℕ := E + 2 * p + S + qOf N + 20

/-- **The cost of the initial target**: the public data, the scale `c̃` (`ctC`), the data numbers
of the `2^{q(N)}` ranks and the `4^{q(N)}` entries, every operation on numbers below
`2^{zI}`, `zI = E + 2p + S + q(N) + 20`. -/
theorem initXC_cost_le (N p : ℕ) (M : InMat N) (E : ℕ) :
    (initXC N p M E).cost ≤ 3 * (N + 2) * cB (N + 13) + 7 * wS (qOf N) + cS (qOf N) +
      (qOf N + 1) * (50 * vS (qOf N) + qOf N * cB (qOf N + 1)) + ctC p +
      (p + 12) * cB (zI N p M.size E) +
      2 ^ qOf N * (4 * (qOf N + 1) * cB (zI N p M.size E) + 1) +
      2 ^ qOf N * (2 ^ qOf N * (9 * cB (zI N p M.size E) + 1) + 1) := by
  have hl : 4095 ≤ qOf N := le_max_left _ _
  have hkk := kk_le_self (qOf N)
  have hZ : qOf N + 20 + E + 2 * p + M.size = zI N p M.size E := by unfold zI; ring
  have pZ : ∀ {a x : ℕ}, a < 2 ^ x → x ≤ zI N p M.size E → a < 2 ^ zI N p M.size E :=
    fun ha hx => lt_pow_mono ha hx
  -- the public data
  have c1 := qOfC_cost_le N
  have c2 := kkC_cost_le (qOf N)
  have c3 : cN (kk (qOf N)) 1 ≤ cS (qOf N) :=
    cN_le_cS (le_pow5' (by omega)) (const_le (by norm_num))
  have c4 := dimsC_cost_le hl (kk (qOf N) + 1) le_rfl
  have c4' : (kk (qOf N) + 1) * (50 * vS (qOf N) + qOf N * cB (qOf N + 1)) ≤
      (qOf N + 1) * (50 * vS (qOf N) + qOf N * cB (qOf N + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  have c5 := ctilC_cost p
  -- the scale
  have hc := ctilNum_lt p
  have hA := initNum_lt p
  have h6 : 2 ^ (p + 6) < 2 ^ (p + 7) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hp7 : p + 7 < 2 ^ (p + 7) := Nat.lt_two_pow_self
  have h23 : 2 * p + 23 < 2 ^ (2 * p + 23) := Nat.lt_two_pow_self
  have hE : E < 2 ^ E := Nat.lt_two_pow_self
  have s64 : 64 ≤ 2 ^ (p + 7) := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (p + 7) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have c6 : cN p 6 ≤ cB (zI N p M.size E) := cN_le_cB (pZ (x := p + 7) (by omega) (by omega))
    (pZ (x := p + 7) (by omega) (by omega))
  have c7 : (Gen.pow2C (p + 6)).cost ≤ (p + 6) * cB (zI N p M.size E) :=
    (Gen.pow2C_cost_le _).trans (Nat.mul_le_mul_left _ (cB_mono (by omega)))
  have c8 : cN (2 ^ (p + 6)) 1 ≤ cB (zI N p M.size E) :=
    cN_le_cB (pZ (x := p + 7) h6 (by omega)) (pZ (x := p + 7) (by omega) (by omega))
  have c9 : cN (ctilNum p) (2 ^ (p + 6) - 1) ≤ cB (zI N p M.size E) :=
    cN_le_cB (pZ hc (by omega)) (pZ (x := p + 7) (by omega) (by omega))
  have c10 : cN 2 p ≤ cB (zI N p M.size E) :=
    cN_le_cB (pZ (x := p + 7) (by omega) (by omega)) (pZ (x := p + 7) (by omega) (by omega))
  have c11 : cN (2 * p) 23 ≤ cB (zI N p M.size E) :=
    cN_le_cB (pZ (x := 2 * p + 23) (by omega) (by omega))
      (pZ (x := 2 * p + 23) (by omega) (by omega))
  have c12 : cN E (2 * p + 23) ≤ cB (zI N p M.size E) :=
    cN_le_cB (pZ hE (by omega)) (pZ h23 (by omega))
  have e12 : (p + 12) * cB (zI N p M.size E) =
      (p + 6) * cB (zI N p M.size E) + 6 * cB (zI N p M.size E) := by ring
  -- the data numbers of the ranks
  have hn := card_IxN N
  have hroot := dim_root hl
  have hqZ : qOf N + 1 ≤ zI N p M.size E := by omega
  have c13 : (tabC (Rk.card (IxN N)) fun a => gRkL (dimsL (qOf N) (kk (qOf N) + 1)) ↑a).cost ≤
      2 ^ qOf N * (4 * (qOf N + 1) * cB (zI N p M.size E) + 1) := by
    refine (tabC_cost_le _ fun a => gRkL_cost_le hl (kk (qOf N) + 1) le_rfl a (by
      have := a.isLt; omega)).trans ?_
    rw [hn]
    refine Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ 1)
    calc (kk (qOf N) + 1) * (4 * cB (qOf N + 1)) ≤ (qOf N + 1) * (4 * cB (zI N p M.size E)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (cB_mono hqZ))
      _ = 4 * (qOf N + 1) * cB (zI N p M.size E) := by ring
  -- the entries
  have hN : N < 2 ^ zI N p M.size E := pZ (x := qOf N + 1)
    (lt_of_le_of_lt (le_two_pow_qOf N) (Nat.pow_lt_pow_right (by norm_num) (by omega))) hqZ
  have hAZ : ctilNum p * (2 ^ (p + 6) - 1) * 2 ^ (M.size + (E - (2 * p + 23))) <
      2 ^ zI N p M.size E := by
    calc ctilNum p * (2 ^ (p + 6) - 1) * 2 ^ (M.size + (E - (2 * p + 23))) <
          2 ^ (2 * p + 13) * 2 ^ (M.size + (E - (2 * p + 23))) :=
          Nat.mul_lt_mul_of_pos_right hA (by positivity)
      _ = 2 ^ (2 * p + 13 + (M.size + (E - (2 * p + 23)))) := by rw [← pow_add]
      _ ≤ 2 ^ zI N p M.size E := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq2 : 2 ^ qOf N < 2 ^ zI N p M.size E := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hrk : ∀ a : Fin (Rk.card (IxN N)), (a : ℕ) < 2 ^ zI N p M.size E := fun a =>
    (lt_of_lt_of_eq a.isLt hn).trans hq2
  have hns : ∀ a : Fin (Rk.card (IxN N)),
      (gRkL (dimsL (qOf N) (kk (qOf N) + 1)) a).val < 2 ^ zI N p M.size E := fun a => by
    rw [gRkL_dimsL_val]
    have h1 := gRk_lt_dim (qOf N) (kk (qOf N) + 1) a
      (by rw [hroot]; exact lt_of_lt_of_eq a.isLt hn)
    rw [hroot] at h1
    exact h1.trans hq2
  have c14 : (tab2C (Rk.card (IxN N)) (Rk.card (IxN N)) fun a b =>
      entryC M (ctilNum p * (2 ^ (p + 6) - 1)) (E - (2 * p + 23))
        (gRkL (dimsL (qOf N) (kk (qOf N) + 1)) ↑a).val
        (gRkL (dimsL (qOf N) (kk (qOf N) + 1)) ↑b).val ↑a ↑b).cost ≤
      2 ^ qOf N * (2 ^ qOf N * (9 * cB (zI N p M.size E) + 1) + 1) := by
    refine (tab2C_cost_le (B := 9 * cB (zI N p M.size E)) (m := Rk.card (IxN N))
      (n := Rk.card (IxN N)) _ fun a b => entryC_cost_le M hAZ (by omega) (by omega)
        (hns a) (hns b) hN (hrk a) (hrk b)).trans (le_of_eq ?_)
    rw [hn]
  simp only [initXC, cost_bind, qOfC_val, kkC_val, addN_val, dimsC_val, ctilC_val,
    Gen.pow2C_val, Gen.subC_val, Gen.mulC_val, addN_cost, Gen.subC_cost, Gen.mulC_cost, tabC_val]
  clear pZ hrk hns hAZ hN hq2
  omega

/-- **At the root exponent** `E_r = max(E₀, eB (k + 1))` of the compiler the counted initial
target represents `trX N p M`. -/
theorem initXC_rep_Er (N p : ℕ) (M : InMat N) :
    RepX (Er (Fintype.card (Fin (qOf N))) p M.size)
      (initXC N p M (Er (Fintype.card (Fin (qOf N))) p M.size)).val (trX N p M) :=
  initXC_rep N p M (le_max_left _ _)

/-- **Under the promise the counted initial target is the canonical representation** of
`trX N p M` at `E ≥ E₀`, of width `E + 1` (`inv_initX`). -/
theorem initXC_eq_ofMat {N p : ℕ} (M : InMat N) {E : ℕ} (hE : E0 p M.size ≤ E)
    {U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) :
    (initXC N p M E).val = ofMat E (trX N p M) ∧ Bnd (E + 1) (initXC N p M E).val := by
  have hinv := (inv_initX M hE hU₀ hM).2
  have he := (initXC_rep N p M hE).eq_ofMat hinv
  refine ⟨he, ?_⟩
  rw [he]
  exact bnd_ofM (hinv.submatrix _ _)

end X

end Algo

end Graded
