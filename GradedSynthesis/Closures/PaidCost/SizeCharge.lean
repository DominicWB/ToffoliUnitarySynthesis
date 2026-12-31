import GradedSynthesis.Algo.ImplementedX
import GradedSynthesis.Algo.AlignX
import GradedSynthesis.Closures.BatchTrade.BatchSetup

/-!
# Counted input size, arbitrary-input corrections and trade-off setup

These algorithms use the Cnt and Rnd cost models. The maximum
over all matrix entries is computed inside the setup before ErC. Theorems
For `N ≥ 2`, `p ≥ 1` and dyadic input within `2^{-p-6}` of a unitary, `implXS_specNP` and `implTS_spec`
bound the size and controller work of each returned description in `N,p` alone.
`prop72XS` includes payment for the returned list spine. The batch generator
consumes both counted size records and the shared range from `batchSetupC`.

Pure projections, proof casts and structural operations without a tick remain
free in this model. The additional final emission charge is treated separately.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Algo

namespace X

namespace SizeCount

open Exec Sec5 Round Depth Prog Upper Gen Level.Pub

/-! ### Counted bit lengths -/

/-- A counted maximum of two natural numbers (one comparison). -/
def maxC (a b : ℕ) : Cnt ℕ := ⟨max a b, Exec.cN a b⟩

@[simp] lemma maxC_val (a b : ℕ) : (maxC a b).val = max a b := rfl
@[simp] lemma maxC_cost (a b : ℕ) : (maxC a b).cost = Exec.cN a b := rfl

/-- **The counted bit length of a dyadic number**: one bit operation per bit of the numerator
read, then the denominator's bit length `exp + 1` and the maximum by counted arithmetic. -/
def dySizeC (x : Dy) : Cnt ℕ := do
  let _ ← tick (Nat.size x.num.natAbs + 1)
  let e ← addN x.exp 1
  maxC (Nat.size x.num.natAbs) e

/-- The counted bit length of a complex dyadic number. -/
def dyCSizeC (z : DyC) : Cnt ℕ := do
  let a ← dySizeC z.re
  let b ← dySizeC z.im
  maxC a b

/-- A counted running maximum of `f` over a list, from the accumulator `acc`. -/
def supC {α : Type} (f : α → Cnt ℕ) : List α → ℕ → Cnt ℕ
  | [], acc => pure acc
  | a :: as, acc => do
    let s ← f a
    let acc' ← maxC acc s
    supC f as acc'

/-- **The counted input size**: the running maximum of the bit lengths over all `N²` entries. -/
def inMatSizeC {N : ℕ} (M : InMat N) : Cnt ℕ :=
  supC (fun ij : Fin N × Fin N => dyCSizeC (M ij.1 ij.2))
    (List.finRange N ×ˢ List.finRange N) 0

@[simp] lemma dySizeC_val (x : Dy) : (dySizeC x).val = x.size := by
  simp [dySizeC, Dy.size]

@[simp] lemma dyCSizeC_val (z : DyC) : (dyCSizeC z).val = z.size := by
  simp [dyCSizeC, DyC.size]

lemma supC_val {α : Type} (f : α → Cnt ℕ) (l : List α) :
    ∀ acc, (supC f l acc).val = l.foldl (fun a x => max a (f x).val) acc := by
  induction l with
  | nil => intro acc; rfl
  | cons a as ih => intro acc; simp only [supC, val_bind, maxC_val, ih, List.foldl_cons]

lemma foldl_max_ge {α : Type} (g : α → ℕ) (l : List α) :
    ∀ acc, acc ≤ l.foldl (fun a x => max a (g x)) acc ∧
      ∀ x ∈ l, g x ≤ l.foldl (fun a x => max a (g x)) acc := by
  induction l with
  | nil => intro acc; simp
  | cons a as ih =>
    intro acc
    obtain ⟨h1, h2⟩ := ih (max acc (g a))
    refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx

lemma foldl_max_le {α : Type} (g : α → ℕ) (l : List α) (B : ℕ) (hl : ∀ x ∈ l, g x ≤ B) :
    ∀ acc, acc ≤ B → l.foldl (fun a x => max a (g x)) acc ≤ B := by
  induction l with
  | nil => intro acc h; exact h
  | cons a as ih =>
    intro acc h
    exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _
      (max_le h (hl a List.mem_cons_self))

/-- **The counted input size is `M.size`.** -/
theorem inMatSizeC_val {N : ℕ} (M : InMat N) : (inMatSizeC M).val = M.size := by
  rw [inMatSizeC, supC_val]
  simp only [dyCSizeC_val]
  apply le_antisymm
  · refine foldl_max_le _ _ _ (fun ij _ => InMat.size_le M ij.1 ij.2) 0 (Nat.zero_le _)
  · refine Finset.sup_le fun ij _ => ?_
    refine (foldl_max_ge (fun ij : Fin N × Fin N => (M ij.1 ij.2).size) _ 0).2 ij ?_
    exact List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩

/-! ### The charge -/

/-- `(2k + 1)² ≤ 7 · 2^k`. -/
lemma sq_le_pow (k : ℕ) : (2 * k + 1) ^ 2 ≤ 7 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> norm_num
    · have h1 : (2 * (k + 1) + 1) ^ 2 ≤ 2 * (2 * k + 1) ^ 2 := by nlinarith
      calc (2 * (k + 1) + 1) ^ 2 ≤ 2 * (2 * k + 1) ^ 2 := h1
        _ ≤ 2 * (7 * 2 ^ k) := by omega
        _ = 7 * 2 ^ (k + 1) := by ring

/-- One counted operation on two numbers at most `S` costs at most `56 (S + 1)`. -/
lemma cN_le_lin {a b S : ℕ} (ha : a ≤ S) (hb : b ≤ S) : Exec.cN a b ≤ 56 * (S + 1) := by
  have h1 := Nat.size_le_size ha
  have h2 := Nat.size_le_size hb
  have h3 : Exec.cN a b ≤ 4 * (2 * Nat.size S + 1) ^ 2 := by
    unfold Exec.cN
    have : a.size + b.size + 1 ≤ 2 * Nat.size S + 1 := by omega
    have := Nat.pow_le_pow_left this 2
    omega
  have h4 := sq_le_pow (Nat.size S)
  rcases Nat.eq_zero_or_pos (Nat.size S) with h0 | hpos
  · rw [h0] at h3
    omega
  · have h5 : 2 ^ (Nat.size S - 1) ≤ S := Nat.lt_size.1 (by omega)
    have h6 : 2 ^ Nat.size S = 2 * 2 ^ (Nat.size S - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega

lemma dySizeC_cost_le (x : Dy) {S : ℕ} (hS : x.size ≤ S) :
    (dySizeC x).cost ≤ (S + 1) + 2 * (56 * (S + 1)) := by
  have hn : Nat.size x.num.natAbs ≤ S := (le_max_left _ _).trans hS
  have he : x.exp + 1 ≤ S := (le_max_right _ _).trans hS
  have c1 : Exec.cN x.exp 1 ≤ 56 * (S + 1) := cN_le_lin (by omega) (by omega)
  have c2 : Exec.cN (Nat.size x.num.natAbs) (x.exp + 1) ≤ 56 * (S + 1) := cN_le_lin hn he
  simp only [dySizeC, cost_bind, cost_tick, addN_cost, addN_val, maxC_cost]
  omega

lemma dyCSizeC_cost_le (z : DyC) {S : ℕ} (hS : z.size ≤ S) :
    (dyCSizeC z).cost ≤ 2 * (S + 1) + 5 * (56 * (S + 1)) := by
  have hr : z.re.size ≤ S := (le_max_left _ _).trans hS
  have hi : z.im.size ≤ S := (le_max_right _ _).trans hS
  have c1 := dySizeC_cost_le z.re hr
  have c2 := dySizeC_cost_le z.im hi
  have c3 : Exec.cN z.re.size z.im.size ≤ 56 * (S + 1) := cN_le_lin hr hi
  simp only [dyCSizeC, cost_bind, maxC_cost, dySizeC_val]
  omega

lemma supC_cost_le {α : Type} (f : α → Cnt ℕ) (S B : ℕ) (l : List α)
    (hf : ∀ x ∈ l, (f x).cost ≤ B ∧ (f x).val ≤ S) :
    ∀ acc, acc ≤ S → (supC f l acc).cost ≤ l.length * (B + 56 * (S + 1)) := by
  induction l with
  | nil => intro acc _; simp [supC]
  | cons a as ih =>
    intro acc hacc
    obtain ⟨ha1, ha2⟩ := hf a List.mem_cons_self
    have h1 := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (max acc (f a).val)
      (max_le hacc ha2)
    have h2 : Exec.cN acc (f a).val ≤ 56 * (S + 1) := cN_le_lin hacc ha2
    simp only [supC, cost_bind, maxC_cost, maxC_val, List.length_cons]
    nlinarith

/-- **The charge of the counted input size** is at most `338 N² (M.size + 1)`. -/
theorem inMatSizeC_cost_le {N : ℕ} (M : InMat N) :
    (inMatSizeC M).cost ≤ 338 * N ^ 2 * (M.size + 1) := by
  have h := supC_cost_le (fun ij : Fin N × Fin N => dyCSizeC (M ij.1 ij.2)) M.size
    (2 * (M.size + 1) + 5 * (56 * (M.size + 1)))
    (List.finRange N ×ˢ List.finRange N)
    (fun ij _ => ⟨dyCSizeC_cost_le _ (InMat.size_le M ij.1 ij.2),
      by rw [dyCSizeC_val]; exact InMat.size_le M ij.1 ij.2⟩) 0 (Nat.zero_le _)
  rw [List.length_product, List.length_finRange] at h
  rw [inMatSizeC]
  calc _ ≤ N * N * (2 * (M.size + 1) + 5 * (56 * (M.size + 1)) + 56 * (M.size + 1)) := h
    _ = 338 * N ^ 2 * (M.size + 1) := by ring

lemma dySizeC_cost_ge (x : Dy) : 1 ≤ (dySizeC x).cost := by
  simp only [dySizeC, cost_bind, cost_tick]
  omega

lemma supC_cost_ge {α : Type} (f : α → Cnt ℕ) (l : List α) (hf : ∀ x ∈ l, 1 ≤ (f x).cost) :
    ∀ acc, l.length ≤ (supC f l acc).cost := by
  induction l with
  | nil => intro acc; simp
  | cons a as ih =>
    intro acc
    have h1 := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (max acc (f a).val)
    have h2 := hf a List.mem_cons_self
    simp only [supC, cost_bind, maxC_cost, maxC_val, List.length_cons]
    omega

/-- The input size is genuinely charged: at least one bit operation per entry. -/
theorem inMatSizeC_cost_ge {N : ℕ} (M : InMat N) : N ^ 2 ≤ (inMatSizeC M).cost := by
  have h := supC_cost_ge (fun ij : Fin N × Fin N => dyCSizeC (M ij.1 ij.2))
    (List.finRange N ×ˢ List.finRange N)
    (fun ij _ => by
      have := dySizeC_cost_ge (M ij.1 ij.2).re
      simp only [dyCSizeC, cost_bind]
      omega) 0
  rw [List.length_product, List.length_finRange] at h
  rw [inMatSizeC]
  calc N ^ 2 = N * N := by ring
    _ ≤ _ := h

/-! ### The setup with the input size charged -/

/-- **The counted setup with the input size computed and charged**: `M.size` by `inMatSizeC`,
then the layout, the root exponent and the initial target as in `setupXC`. -/
def setupDataC (N p : ℕ) (M : InMat N) : Cnt (ℕ × TX (lN N) (kk (lN N) + 1)) := do
  let S ← inMatSizeC M
  let q ← qOfC N
  let E ← ErC q p S
  let X ← initXC N p M E
  pure (E, castD (rkcard_Ix (shp (lN N)) (kk (lN N) + 1)).symm X)

theorem setupDataC_exp (N p : ℕ) (M : InMat N) :
    (setupDataC N p M).val.1 = Er (lN N) p M.size := by
  have hq : qOf N = lN N := (Fintype.card_fin _).symm
  simp only [setupDataC, val_bind, val_pure, inMatSizeC_val, qOfC_val, ErC_val, hq]

/-- Projection retaining the initial setup interface and the whole charge. -/
def setupXCS (N p : ℕ) (M : InMat N) : Cnt (TX (lN N) (kk (lN N) + 1)) :=
  let d := setupDataC N p M
  ⟨d.val.2, d.cost⟩

/-- The counted setup returns the value of `setupXC`. -/
theorem setupXCS_val (N p : ℕ) (M : InMat N) : (setupXCS N p M).val = (setupXC N p M).val := by
  simp only [setupXCS, val_mk, setupDataC, setupXC, val_bind, val_pure, inMatSizeC_val]

/-- Its charge is the charge of `setupXC` plus the charge of computing `M.size`. -/
theorem setupXCS_cost (N p : ℕ) (M : InMat N) :
    (setupXCS N p M).cost = (inMatSizeC M).cost + (setupXC N p M).cost := by
  simp only [setupXCS, cost_mk, setupDataC, setupXC, cost_bind, cost_pure, inMatSizeC_val]

/-- **The public setup charge with `M.size` charged.** -/
noncomputable def setupXS (N p : ℕ) (M : InMat N) : ℕ :=
  (setupXCS N p M).cost + (capXC N p).cost +
    ((Gen.Plan.planSetupC (lN N)).cost + (Gen.Plan.leafParC (lN N)).cost + (sizesXC N p).cost)

/-- The setup charge with `M.size` charged is `setupX` plus the charge of `inMatSizeC`. -/
theorem setupXS_eq (N p : ℕ) (M : InMat N) :
    setupXS N p M = setupX N p M + (inMatSizeC M).cost := by
  rw [setupXS, setupX, setupXCS_cost]
  ring

/-- This result holds under the hypotheses of `Graded.Algo.X.SizeCount.setupXS_poly`. The setup charge with `M.size` charged is polynomial in `N + p + |M|`. -/
theorem setupXS_poly : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ N p (M : InMat N), 2 ≤ N → 1 ≤ p →
    (setupXS N p M : ℝ) ≤ C * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k := by
  obtain ⟨C₀, k₀, hC₀, h₀⟩ := setupX_poly
  refine ⟨C₀ + 338, k₀ + 3, by positivity, fun N p M hN hp => ?_⟩
  set X : ℝ := ((N + p + M.size + 2 : ℕ) : ℝ) with hX
  have hX1 : (1 : ℝ) ≤ X := by rw [hX]; exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
  have a1 := h₀ N p M hN hp
  have a2 : ((inMatSizeC M).cost : ℝ) ≤ 338 * X ^ 3 := by
    have h1 : ((inMatSizeC M).cost : ℝ) ≤ ((338 * N ^ 2 * (M.size + 1) : ℕ) : ℝ) :=
      Nat.cast_le.2 (inMatSizeC_cost_le M)
    have h2 : ((338 * N ^ 2 * (M.size + 1) : ℕ) : ℝ) ≤ 338 * X ^ 3 := by
      have hN' : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast (by omega : N ≤ N + p + M.size + 2)
      have hS' : (M.size + 1 : ℝ) ≤ X := by
        rw [hX]; exact_mod_cast (by omega : M.size + 1 ≤ N + p + M.size + 2)
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      push_cast
      have e1 : (N : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hN0 hN' 2
      have e2 : (N : ℝ) ^ 2 * (M.size + 1 : ℝ) ≤ X ^ 2 * X :=
        mul_le_mul e1 hS' (by positivity) (by positivity)
      have e3 : X ^ 2 * X = X ^ 3 := by ring
      nlinarith
    exact h1.trans h2
  have e1 : X ^ k₀ ≤ X ^ (k₀ + 3) := pow_le_pow_right₀ hX1 (by omega)
  have e2 : X ^ 3 ≤ X ^ (k₀ + 3) := pow_le_pow_right₀ hX1 (by omega)
  have hS : (setupXS N p M : ℝ) = (setupX N p M : ℝ) + ((inMatSizeC M).cost : ℝ) := by
    rw [setupXS_eq]; push_cast; ring
  rw [hS]
  nlinarith [mul_le_mul_of_nonneg_left e1 hC₀]

/-- A trial reads the scale and target from the same paid setup result. -/
noncomputable def trialXS (N p : ℕ) (M : InMat N) : Rnd (Option (Out N)) :=
  let d := (setupDataC N p M).val
  compileXR N p d.1 (by dsimp only [d]; rw [setupDataC_exp]; exact le_max_right _ _)
    d.2 0 (capXC N p).val

theorem trialXS_eq : trialXS = trialX := by
  funext N p M
  have ht : (setupDataC N p M).val.2 = (setupXC N p M).val := setupXCS_val N p M
  simp only [trialXS, trialX, setupDataC_exp, ht, capXC_val]

/-- **The implemented compiler with `M.size` charged**: the public setup charge `setupXS`, then
trials with restarts, then the emission of the description. -/
noncomputable def implXS (rkI : ℕ → ℕ → ℕ → ℕ → ℕ → Gen.InvG.IRk) : ImplAlg :=
  fun N p M r => Rnd.lvGen (setupXS N p M) (trialXS N p M) (genF rkI N p M) r

/-- This result holds under the hypotheses of `Graded.Algo.X.SizeCount.implXS_specNP_of`. The input scan changes only setup. Keep the controller and size envelopes at input size zero. -/
theorem implXS_specNP_of (rkI : ℕ → ℕ → ℕ → ℕ → ℕ → Gen.InvG.IRk)
    {cR cr QAi Qni QSi : ℕ → ℕ → ℕ}
    (hInv : ∀ N p, 2 ≤ N → 1 ≤ p →
      Gen.GX.InvHyp N p (rkI N) (cR N p) (cr N p) (QAi N p) (Qni N p) (QSi N p))
    (hA : PolyNP QAi) (hn : PolyNP Qni) (hS : PolyNP QSi) (hr : PolyNP cr) :
    ImplSpecNP (implXS rkI) wcX := by
  unfold implXS
  rw [trialXS_eq]
  obtain ⟨C₀', k₀, hC₀, h₀⟩ := setupXS_poly
  obtain ⟨Ce, ke, hCe, he⟩ := (Gen.GX.ECX_poly hA hn hS hr).real
  obtain ⟨Cs, ks, hCs, hs⟩ := (Gen.GX.ESX_poly hS).real
  obtain ⟨Cw, kw, hCw, hw⟩ := (Gen.GX.EWX_poly hS wcX_poly).real
  set C₁ : ℝ := C₀' + Ce + Cs + Cw with hC₁
  set k₁ : ℕ := k₀ + ke + ks + kw with hk₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have up : ∀ {C : ℝ} {k : ℕ} {X : ℝ}, 1 ≤ X → 0 ≤ C → C ≤ C₁ → k ≤ k₁ →
      C * X ^ k ≤ C₁ * X ^ k₁ := fun hX hC hCC hk =>
    mul_le_mul hCC (pow_le_pow_right₀ hX hk) (by positivity) hC₁0
  refine implSpecNP_of_gen setupXS (genF rkI) wcX C₁ k₁ hC₁0 (fun N p M hN hp => ?_)
    (fun N p M hN hp U₀ hU₀ hM o ho => ?_)
  · have hX1 : (1 : ℝ) ≤ ((N + p + M.size + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
    exact (h₀ N p M hN hp).trans (up hX1 hC₀ (by rw [hC₁]; linarith) (by omega))
  · have hX1 : (1 : ℝ) ≤ ((N + p + M.size + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
    have hY1 : (1 : ℝ) ≤ ((N + p + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N + p + 2)
    have H := hInv N p hN hp
    refine ⟨?_, ?_, fun ω => ?_, ?_⟩
    · have h1 : ((genF rkI N p M o).cost : ℝ) ≤
          (Gen.GX.ECX N p (QAi N p) (Qni N p) (QSi N p) (cr N p) : ℝ) := by
        exact_mod_cast Gen.GX.genX_cost_le N p o H
      exact h1.trans ((he N p M.size hN hp).trans
        (up hX1 hCe (by rw [hC₁]; linarith) (by omega)))
    · have h1 : (Prg.size LRule.sem (genF rkI N p M o).val : ℝ) ≤
          (Gen.GX.ESX N p (QSi N p) : ℝ) := by
        exact_mod_cast Gen.GX.genX_size_le N p o H
      have h2 := hs N p 0 hN hp
      simp only [Nat.add_zero] at h2
      exact h1.trans (h2.trans (up hY1 hCs (by rw [hC₁]; linarith) (by omega)))
    · have h1 := Prg.exec_cost_le LRule.sem (wcX N p) (genF rkI N p M o).val ω
      have h2 := Gen.GX.genX_work_le (wcX N p) N p o H
      have h3 : ((Prg.exec LRule.sem (wcX N p) (genF rkI N p M o).val ω).cost : ℝ) ≤
          (Gen.GX.EWX (wcX N p) N p (QSi N p) : ℝ) := by
        exact_mod_cast h1.trans h2
      have h4 := hw N p 0 hN hp
      simp only [Nat.add_zero] at h4
      exact h3.trans (h4.trans (up hY1 hCw (by rw [hC₁]; linarith) (by omega)))
    · exact Gen.GX.genX_val N p o (Gen.GX.RX_OK N) H.ok (Gen.GX.plIX_OK N)

theorem implXS_specNP : ImplSpecNP (implXS rkIX) wcX :=
  implXS_specNP_of rkIX invHyp_X poly_QAiX poly_QniX poly_QSiX poly_crX

/-- This result holds under the hypotheses of `Graded.Algo.X.SizeCount.implXS_spec_of`. The original specification follows for all admissible rank families. -/
theorem implXS_spec_of (rkI : ℕ → ℕ → ℕ → ℕ → ℕ → Gen.InvG.IRk)
    {cR cr QAi Qni QSi : ℕ → ℕ → ℕ}
    (hInv : ∀ N p, 2 ≤ N → 1 ≤ p →
      Gen.GX.InvHyp N p (rkI N) (cR N p) (cr N p) (QAi N p) (Qni N p) (QSi N p))
    (hA : PolyNP QAi) (hn : PolyNP Qni) (hS : PolyNP QSi) (hr : PolyNP cr) :
    ImplSpec (implXS rkI) wcX :=
  (implXS_specNP_of rkI hInv hA hn hS hr).implSpec

/-- On the promised domain of `Graded.Algo.X.ImplSpecNP`, **Theorem 2.2 for the implemented compiler `implXS rkIX`**, whose setup charge includes the
computation of the input size `M.size`. -/
theorem implXS_spec : ImplSpec (implXS rkIX) wcX :=
  implXS_spec_of rkIX invHyp_X poly_QAiX poly_QniX poly_QSiX poly_crX

/-- **The input size is charged**: `inMatSizeC` computes `M.size` with between `N²` and
`338 N² (M.size + 1)` bit operations, and the setup charge of `implXS` is the setup charge of
`implX` plus exactly this charge. -/
theorem size_charged (N p : ℕ) (M : InMat N) :
    (inMatSizeC M).val = M.size ∧ N ^ 2 ≤ (inMatSizeC M).cost ∧
      (inMatSizeC M).cost ≤ 338 * N ^ 2 * (M.size + 1) ∧
      setupXS N p M = setupX N p M + (inMatSizeC M).cost ∧
      (setupXCS N p M).val = (setupXC N p M).val :=
  ⟨inMatSizeC_val M, inMatSizeC_cost_ge M, inMatSizeC_cost_le M, setupXS_eq N p M,
    setupXCS_val N p M⟩

/-! ### Arbitrary inputs and the returned list

Each successful return pays one unit per cons cell. A failed recursive tail propagates
`none` through `Option.map`, so no cons cell is returned on that path. -/

section Alignment

variable {l : ℕ}

def alignDataC (l : ℕ) (M : InMat ((shp l).dim (kk l + 1))) : Cnt (ℕ × TX l (kk l + 1)) := do
  let s ← inMatSizeC M
  let E ← ErC l 0 s
  let X ← tab2C _ _ fun a b => dyNumC E (M a b)
  pure (E, X)

theorem alignDataC_exp (l : ℕ) (M : InMat ((shp l).dim (kk l + 1))) :
    (alignDataC l M).val.1 = Er l 0 M.size := by
  simp only [alignDataC, val_bind, val_pure, inMatSizeC_val, ErC_val]

def alignXCS (l : ℕ) (M : InMat ((shp l).dim (kk l + 1))) : Cnt (TX l (kk l + 1)) :=
  let d := alignDataC l M
  ⟨d.val.2, d.cost⟩

theorem alignXCS_val (l : ℕ) (M : InMat ((shp l).dim (kk l + 1))) :
    (alignXCS l M).val = (alignXC l M).val := by
  simp only [alignXCS, val_mk, alignDataC, alignXC, val_bind, val_pure, inMatSizeC_val]

theorem alignXCS_cost (l : ℕ) (M : InMat ((shp l).dim (kk l + 1))) :
    (alignXCS l M).cost = (inMatSizeC M).cost + (alignXC l M).cost := by
  simp only [alignXCS, cost_mk, alignDataC, alignXC, cost_bind, cost_pure, Nat.add_zero, inMatSizeC_val]

def cells {α : Type} : Option (List α) → ℕ
  | none => 0
  | some zs => zs.length

def payCells {α : Type} (x : Rnd (Option (List α))) : Rnd (Option (List α)) :=
  Rnd.bind x fun z => Rnd.tick (cells z) (Rnd.ret z)

theorem payCells_outs {α : Type} (x : Rnd (Option (List α))) (z : Option (List α)) :
    Rnd.Outs (payCells x) z ↔ Rnd.Outs x z := by
  simp [payCells, Rnd.outs_bind]

theorem payCells_prob {α : Type} (x : Rnd (Option (List α))) (p : Option (List α) → Prop) :
    Rnd.prob (payCells x) p = Rnd.prob x p := by
  unfold payCells Rnd.prob
  rw [Rnd.ex_bind]
  rfl

theorem payCells_ecost {α : Type} (x : Rnd (Option (List α))) :
    Rnd.ecost (payCells x) = Rnd.ecost x + Rnd.ex x (fun z => (cells z : ℝ)) := by
  simp only [payCells, Rnd.ecost_bind, Rnd.ecost_tick, Rnd.ecost_ret, add_zero]

/-- Pay for one scan, the alignment, the cap, and the spine of the successful return. -/
noncomputable def corrInS (hl : 4095 ≤ l) (P : ℕ) (M : InMat ((shp l).dim (kk l + 1))) (r : ℕ) :
    Rnd (Option (List (FDesc (walshFam l) (kk l + 1) × BXX l × TX l (kk l + 1)))) :=
  let d := alignDataC l M
  Rnd.tick (d.cost + (capLC l P).cost)
    (payCells (corrX hl (E := d.val.1)
      (by dsimp only [d]; rw [alignDataC_exp]; exact le_max_right _ _) P d.val.2 r))

theorem corrInS_eq (hl : 4095 ≤ l) (P : ℕ) (M : InMat ((shp l).dim (kk l + 1))) (r : ℕ) :
    corrInS hl P M r = Rnd.tick ((alignXCS l M).cost + (capLC l P).cost)
      (payCells (corrX hl (E := Er l 0 M.size) (le_max_right _ _) P (alignXC l M).val r)) := by
  have ht : (alignDataC l M).val.2 = (alignXC l M).val := alignXCS_val l M
  simp only [corrInS, alignDataC_exp, ht]
  rfl

theorem corrInS_cost (hl : 4095 ≤ l) (P : ℕ) (M : InMat ((shp l).dim (kk l + 1))) (r : ℕ) :
    Rnd.ecost (corrInS hl P M r) = Rnd.ecost (corrIn hl P M r) + (inMatSizeC M).cost +
      Rnd.ex (corrIn hl P M r) (fun z => (cells z : ℝ)) := by
  simp only [corrInS_eq, corrIn, alignXCS_cost, Rnd.ecost_tick,
    payCells_ecost, Rnd.ex_tick, Nat.cast_add]
  ring

/-- This result holds under the hypotheses of `Graded.Algo.X.SizeCount.alignment_budget`. Setup and the output cells fit within the original setup allowance. -/
lemma alignment_budget (hl : 4095 ≤ l) (P : ℕ) (M : InMat ((shp l).dim (kk l + 1))) :
    (alignXCS l M).cost + (capLC l P).cost + P ≤ Zb l P M.size ^ 190 := by
  have hz := hZ2 hl P M.size
  have hz1 := hZ1 hl P M.size
  have hZZ : Zb l 0 M.size ≤ Zb l P M.size :=
    Nat.mul_le_mul_left _ (by omega : 0 + M.size + 2 ≤ P + M.size + 2)
  have a : Pb (Zb l P M.size) (alignXC l M).cost 32 :=
    (alignXC_cost_le_Z hl M).trans (Nat.pow_le_pow_left hZZ 32)
  have b : Pb (Zb l P M.size) (capLC l P).cost 32 := capLC_cost_le_Z hl P M.size
  have c : Pb (Zb l P M.size) (inMatSizeC M).cost 5 := by
    apply Pb.le (inMatSizeC_cost_le M)
    exact ((pc hl P M.size (c := 338) (by decide)).mul ((pdim hl P M.size le_rfl).pow 2)).mul
      ((pS (l := l) P M.size).add hz (pc hl P M.size (c := 1) (by decide)))
  rw [alignXCS_cost]
  exact Pb.mono hz1 (((c.add hz a).add hz b).add hz (pp hl P M.size)) (by decide)

/-- This result holds under the hypotheses of `Graded.Algo.X.SizeCount.prop72XS`. Proposition 8.2(i) with the same constants and degrees after both charges. -/
theorem prop72XS (hl : 4095 ≤ l) (M : InMat ((shp l).dim (kk l + 1)))
    (hM : ‖M.val‖ ≤ 2⁻¹ ^ 10) {P : ℕ} (hP : 1 ≤ P) (r : ℕ) :
    (∀ zs, Rnd.Outs (corrInS hl P M r) (some zs) →
      zs.length = P ∧ CorrW hl (Er l 0 M.size) (tgtIn M) zs) ∧
    Rnd.prob (corrInS hl P M r) (fun o => o = none) ≤ (1 / 2) ^ r ∧
    Rnd.ecost (corrInS hl P M r) ≤ 1204 * ((Zb l P M.size ^ 190 : ℕ) : ℝ) ∧
    Rnd.ecost (corrInS hl P M r) ≤ 1204 * ((2 ^ l + P + M.size + 2 : ℕ) : ℝ) ^ 1140 := by
  have hE : eB l (kk l + 1) ≤ Er l 0 M.size := le_max_right _ _
  obtain ⟨hout, hfail, hcost, -⟩ := prop72X_list hl hE (inv_tgtIn M hM) (alignXC_rep hl M) hP r
  -- the cost in powers of `Z = (2^l)^5 (P + |M| + 2)`
  have hZ := hZ2 hl P M.size
  have hEP : Er l 0 M.size ≤ Er l P M.size := max_le_max (by unfold E0; omega) le_rfl
  have pE' : Pb (Zb l P M.size) (Er l 0 M.size) 1 := Pb.le hEP (pE hl P M.size)
  have hW : Pb (Zb l P M.size) (P * ((2 ^ l) ^ 5 * (Er l 0 M.size + 2)) ^ 63) 190 :=
    (pp hl P M.size).mul (((pD hl P M.size 5 le_rfl).mul
      (pE'.add hZ (pc hl P M.size (c := 2) (by norm_num)))).pow 63)
  unfold Pb at hW
  have hcells : Rnd.ex (corrX hl hE P (alignXC l M).val r) (fun z => (cells z : ℝ)) ≤ P := by
    refine Rnd.ex_le_of_outs _ ?_
    rintro (_ | zs) hz
    · exact Nat.cast_le.mpr (Nat.zero_le _)
    · exact Nat.cast_le.mpr (hout zs hz).1.le
  have eq := corrInS_eq hl P M r
  have hcost' : Rnd.ecost (corrInS hl P M r) ≤ 1204 * ((Zb l P M.size ^ 190 : ℕ) : ℝ) := by
    have e1 : (((alignXCS l M).cost + (capLC l P).cost : ℕ) : ℝ) + (P : ℝ) ≤
        ((Zb l P M.size ^ 190 : ℕ) : ℝ) := by exact_mod_cast alignment_budget hl P M
    have e2 : (P : ℝ) * ((((2 ^ l) ^ 5 * (Er l 0 M.size + 2)) ^ 63 : ℕ) : ℝ) ≤
        ((Zb l P M.size ^ 190 : ℕ) : ℝ) := by
      have : ((P * ((2 ^ l) ^ 5 * (Er l 0 M.size + 2)) ^ 63 : ℕ) : ℝ) ≤
          ((Zb l P M.size ^ 190 : ℕ) : ℝ) := by exact_mod_cast hW
      rwa [Nat.cast_mul] at this
    rw [eq, Rnd.ecost_tick, payCells_ecost]
    linarith [Nat.cast_nonneg (α := ℝ) (Zb l P M.size ^ 190)]
  refine ⟨?_, ?_, hcost', hcost'.trans ?_⟩
  · rw [eq]
    exact fun zs hz => hout zs ((payCells_outs _ _).mp hz)
  · rw [eq, Rnd.prob_tick, payCells_prob]
    exact hfail
  · have hT : Zb l P M.size ^ 190 ≤ (2 ^ l + P + M.size + 2) ^ 1140 := by
      calc Zb l P M.size ^ 190 ≤ ((2 ^ l + P + M.size + 2) ^ 6) ^ 190 :=
            Nat.pow_le_pow_left (Zb_le_pow l P M.size) 190
        _ = (2 ^ l + P + M.size + 2) ^ 1140 := by rw [← pow_mul]
    have hT' : ((Zb l P M.size ^ 190 : ℕ) : ℝ) ≤ ((2 ^ l + P + M.size + 2 : ℕ) : ℝ) ^ 1140 := by
      exact_mod_cast hT
    linarith

end Alignment

/-! ### Batched trade-off at all precisions -/

/-- Replace the ordinary size pass by the two linked passes and the counted offset range. -/
noncomputable def setupTS (N p : ℕ) (M : InMat N) : ℕ :=
  (setupXCS N p M).cost + (capXC N p).cost +
    ((Gen.Plan.planSetupC (lN N)).cost + (Gen.Plan.leafParC (lN N)).cost + (batchSetupC N p).cost)

theorem setupTS_eq (N p : ℕ) (M : InMat N) :
    setupTS N p M = setupT N p M + (inMatSizeC M).cost + (groupC (kOf p) (qOf N)).cost := by
  rw [setupTS, setupT, setupX, setupXCS_cost, batchSetupC_cost]
  omega

theorem setupTS_poly : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ N p (M : InMat N), 2 ≤ N → 1 ≤ p →
    (setupTS N p M : ℝ) ≤ C * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k := by
  obtain ⟨C₀, k₀, hC₀, h₀⟩ := setupT_poly
  obtain ⟨C₁, k₁, hC₁, h₁⟩ := setupXS_poly
  obtain ⟨C₂, k₂, hC₂, h₂⟩ := groupC_poly.real
  refine ⟨C₀ + C₁ + C₂, k₀ + k₁ + k₂, by positivity, fun N p M hN hp => ?_⟩
  let X : ℝ := ((N + p + M.size + 2 : ℕ) : ℝ)
  have hX : 1 ≤ X := by unfold X; exact_mod_cast (show 1 ≤ N + p + M.size + 2 by omega)
  have up {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hk : k ≤ k₀ + k₁ + k₂) :
      C * X ^ k ≤ C * X ^ (k₀ + k₁ + k₂) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX hk) hC
  have hscan : ((inMatSizeC M).cost : ℝ) ≤ (setupXS N p M : ℝ) := by
    rw [setupXS_eq]
    exact Nat.cast_le.mpr (Nat.le_add_left _ _)
  rw [setupTS_eq, Nat.cast_add, Nat.cast_add, add_mul, add_mul]
  exact add_le_add (add_le_add ((h₀ N p M hN hp).trans (up hC₀ (by omega)))
    (hscan.trans ((h₁ N p M hN hp).trans (up hC₁ (by omega)))))
    ((h₂ N p M.size hN hp).trans (up hC₂ (by omega)))

noncomputable def implTS (rkI : ℕ → ℕ → ℕ → ℕ → ℕ → Gen.InvG.IRk) : ImplAlg :=
  fun N p M r => Rnd.lvGen (setupTS N p M) (trialXS N p M) (genFTS rkI N p M) r

/-- This result holds under the hypotheses of `Graded.Algo.X.SizeCount.implTS_spec_of`. The extra public work affects only the setup term in the restart theorem. -/
theorem implTS_spec_of (rkI : ℕ → ℕ → ℕ → ℕ → ℕ → Gen.InvG.IRk)
    {cR cr QAi Qni QSi : ℕ → ℕ → ℕ}
    (hInv : ∀ N p, 2 ≤ N → 1 ≤ p →
      Gen.GX.InvHyp N p (rkI N) (cR N p) (cr N p) (QAi N p) (Qni N p) (QSi N p))
    (hA : PolyNP QAi) (hn : PolyNP Qni) (hS : PolyNP QSi) (hr : PolyNP cr) :
    ImplTradeSpec (implTS rkI) Gen.BatchD.wcT tBat batX Gen.BatchD.numBat := by
  unfold implTS
  rw [trialXS_eq, genFTS_eq]
  obtain ⟨C₀', k₀, hC₀, h₀⟩ := setupTS_poly
  obtain ⟨Ce, ke, hCe, he⟩ := (Gen.BatchD.ECT_poly hA hn hS hr).real
  obtain ⟨Cs, ks, hCs, hs⟩ := (Gen.BatchD.EST_poly hS).real
  obtain ⟨Cw, kw, hCw, hw⟩ := (Gen.BatchD.EWT_poly hS Gen.BatchD.poly_wcT).real
  set C₁ : ℝ := C₀' + Ce + Cs + Cw with hC₁
  set k₁ : ℕ := k₀ + ke + ks + kw with hk₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have up : ∀ {C : ℝ} {k : ℕ} {X : ℝ}, 1 ≤ X → 0 ≤ C → C ≤ C₁ → k ≤ k₁ →
      C * X ^ k ≤ C₁ * X ^ k₁ := fun hX hC hCC hk =>
    mul_le_mul hCC (pow_le_pow_right₀ hX hk) (by positivity) hC₁0
  refine implTradeSpec_of_gen setupTS (genFT rkI) Gen.BatchD.wcT C₁ k₁ hC₁0
    (fun N p M hN hp => ?_) (fun N p M hN hp o => ?_)
  · have hX1 : (1 : ℝ) ≤ ((N + p + M.size + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
    exact (h₀ N p M hN hp).trans (up hX1 hC₀ (by rw [hC₁]; linarith) (by omega))
  · have hX1 : (1 : ℝ) ≤ ((N + p + M.size + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
    have hY1 : (1 : ℝ) ≤ ((N + p + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N + p + 2)
    have H := hInv N (Gen.BatchD.pG N p) hN (Gen.BatchD.one_le_pG N p)
    refine ⟨?_, ?_, fun ω => ?_, ?_⟩
    · have h1 : ((genFT rkI N p M o).cost : ℝ) ≤
          (Gen.BatchD.ECT N p (QAi N (Gen.BatchD.pG N p)) (Qni N (Gen.BatchD.pG N p))
            (QSi N (Gen.BatchD.pG N p)) (cr N (Gen.BatchD.pG N p)) : ℝ) := by
        exact_mod_cast Gen.BatchD.genT_cost_X N p o H
      exact h1.trans ((he N p M.size hN hp).trans
        (up hX1 hCe (by rw [hC₁]; linarith) (by omega)))
    · have h1 : (Prg.size LRule.sem (genFT rkI N p M o).val : ℝ) ≤
          (Gen.BatchD.EST N p (QSi N (Gen.BatchD.pG N p)) : ℝ) := by
        exact_mod_cast Gen.BatchD.genT_size_X N p o H
      have h2 := hs N p 0 hN hp
      simp only [Nat.add_zero] at h2
      exact h1.trans (h2.trans (up hY1 hCs (by rw [hC₁]; linarith) (by omega)))
    · have h3 : ((Prg.exec LRule.sem (Gen.BatchD.wcT N p) (genFT rkI N p M o).val ω).cost :
          ℝ) ≤ (Gen.BatchD.EWT (Gen.BatchD.wcT N p) N p (QSi N (Gen.BatchD.pG N p)) : ℝ) := by
        exact_mod_cast Gen.BatchD.genT_exec_X (Gen.BatchD.wcT N p) N p o H ω
      have h4 := hw N p 0 hN hp
      simp only [Nat.add_zero] at h4
      exact h3.trans (h4.trans (up hY1 hCw (by rw [hC₁]; linarith) (by omega)))
    · exact Gen.BatchD.genT_val N p o (Gen.GX.RX_OK N) H.ok (Gen.GX.plIX_OK N)

/-- On the promised inputs of `Graded.Algo.X.ImplTradeSpec`, **Proposition E.1 for the implemented compiler at every precision**: the implemented
trade-off compiler `implTS rkIX` with the controller charge `wcT` satisfies `ImplTradeSpec` with
the batched selection circuits `batX`, their temporaries `tBat` and the injective numbering
`numBat`. -/
theorem implTS_spec : ImplTradeSpec (implTS rkIX) Gen.BatchD.wcT tBat batX Gen.BatchD.numBat :=
  implTS_spec_of rkIX invHyp_X poly_QAiX poly_QniX poly_QSiX poly_crX

end SizeCount

end X

end Algo

end Graded
