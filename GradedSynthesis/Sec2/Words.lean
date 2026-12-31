import GradedSynthesis.Sec2.Multi
import GradedSynthesis.Sec2.Poly

/-!
# Colour words and the odd remainder (Lemma 4.1)

**Colours and their order.** `Col h = 𝔽₂^h`. `colList h` lists the colours from the highest
binary value to the lowest (`colList_cval`: the values are `2^h − 1, …, 1, 0`), each exactly
once (`mem_colList`, `colList_nodup`). Bits are added at the top: the colours with top bit one
come first (they are the later factors, i.e. further to the left in the product).

**The ordered product.** `oProd h γ Y = P(Y_{s−1}) ⋯ P(Y_0)`, with `Y_t = cpart γ t Y` and the
colours in increasing binary order from right to left (Eq. (60)). Splitting the top bit gives
`oProd (h+1) γ Y = oProd h γ' (Y^{(1)}) · oProd h γ' (Y^{(0)})` (`oProd_succ`). Here `γ'` is the
colouring by the lower bits, and `Y^{(v)}` keeps the entries whose top bits differ by `v`.

**The degree-`p` parts.** `ML h γ p (A_0, …, A_{p−1})` is the multilinear degree-`p` part of the
product with the `j`-th factor taken from `A_j` (`A_0` rightmost). It is defined by the same
recursion. At `h = 0` it is `κ_p A_{p−1} ⋯ A_0`, with the run coefficients `κ = (1, i, −1/2,
−i/2, 0, …)` of `P`. At `h + 1`, `k` is the position where the top bit of the colour word first
becomes one:

`ML (h+1) γ p A = ∑_k ML h γ' (p−k) (A_{≥k}^{(1)}) · ML h γ' k (A_{<k}^{(0)})`.

* `oProd_eq_sum`: `oProd h γ Y = ∑_{p < 2^{h+2}} ML h γ p (Y, …, Y)`.
* **`ML_norm`**: `‖ML h γ p A‖ ≤ (h+1)^{p−1} ∏ ‖A_j‖`. This is the bound `r^{p−1}‖B‖^p` of the
  proof of Lemma 4.1, with `r = 1 + h = 1 + log₂ s`. In a degree-`p` word read from right to
  left, each adjacency is either an equality or a strict increase with a specified highest
  differing bit. The recursion produces these patterns bit by bit. The terms `k = 0` and `k = p`
  are the words whose top bits are all equal. That affine restriction is bounded by the
  character average (`pinch`), with no loss. A switch at `0 < k < p` fixes the top bit at one
  adjacency. Hence `(h+1)^{p−1} + (p−1)(h+1)^{p−2} ≤ (h+2)^{p−1}`.
* `ML_one`: the degree-one part is `iA_0`. `ML_smul`: the degree-`p` part is homogeneous of
  degree `p` (used to discard the even parts).

This is the proof of Lemma 4.1 organised by the highest differing bit; the paper's sets of ordered
colour sequences and its character-average bound for each set appear as the recursion and `pinch`.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec2

/-! ### Colours by bits -/

/-- Appending the top bit `v` to a colour. -/
def csnoc {h : ℕ} (t : Col h) (v : Bool) : Col (h + 1) := Fin.snoc (α := fun _ => Bool) t v

@[simp] lemma csnoc_castSucc {h : ℕ} (t : Col h) (v : Bool) (i : Fin h) :
    csnoc t v i.castSucc = t i := by
  simp [csnoc]

@[simp] lemma csnoc_last {h : ℕ} (t : Col h) (v : Bool) : csnoc t v (Fin.last h) = v := by
  simp [csnoc]

lemma csnoc_init_last {h : ℕ} (t : Col (h + 1)) :
    csnoc (fun i => t i.castSucc) (t (Fin.last h)) = t :=
  Fin.snoc_init_self (α := fun _ => Bool) t

/-- The binary value `∑_i t_i 2^i` of a colour. -/
def cval {h : ℕ} (t : Col h) : ℕ := ∑ i : Fin h, if t i then 2 ^ (i : ℕ) else 0

lemma cval_csnoc {h : ℕ} (t : Col h) (v : Bool) :
    cval (csnoc t v) = cval t + if v then 2 ^ h else 0 := by
  rw [cval, Fin.sum_univ_castSucc]
  simp [cval]

/-- The colours from the highest binary value to the lowest. -/
def colList : (h : ℕ) → List (Col h)
  | 0 => [fun i => i.elim0]
  | h + 1 => (colList h).map (fun t => csnoc t true) ++ (colList h).map (fun t => csnoc t false)

/-- **The colour order**: the binary values along `colList h` are `2^h − 1, …, 1, 0`. -/
theorem colList_cval : ∀ h : ℕ, (colList h).map cval = (List.range (2 ^ h)).reverse
  | 0 => by simp [colList, cval]
  | h + 1 => by
    rw [colList, List.map_append, List.map_map, List.map_map]
    have e1 : (cval ∘ fun t : Col h => csnoc t true) = fun t => 2 ^ h + cval t := by
      funext t; simp [cval_csnoc, add_comm]
    have e0 : (cval ∘ fun t : Col h => csnoc t false) = cval := by
      funext t; simp [cval_csnoc]
    rw [e1, e0, pow_succ, mul_two, List.range_add, List.reverse_append, ← List.map_reverse,
      ← colList_cval h, List.map_map]
    rfl

/-- Every colour occurs in `colList h`. -/
theorem mem_colList : ∀ (h : ℕ) (t : Col h), t ∈ colList h
  | 0, t => by
    simp only [colList, List.mem_singleton]
    funext i; exact i.elim0
  | h + 1, t => by
    rw [← csnoc_init_last t, colList, List.mem_append, List.mem_map, List.mem_map]
    cases t (Fin.last h)
    · exact Or.inr ⟨_, mem_colList h _, rfl⟩
    · exact Or.inl ⟨_, mem_colList h _, rfl⟩

/-- Every colour occurs only once in `colList h`. -/
theorem colList_nodup (h : ℕ) : (colList h).Nodup := by
  have : ((colList h).map cval).Nodup := by
    rw [colList_cval]; exact List.nodup_reverse.2 List.nodup_range
  exact this.of_map cval

/-! ### Colourings by bits -/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The colouring by the lower `h` bits. -/
def lo {h : ℕ} (γ : α → Col (h + 1)) : α → Col h := fun a i => γ a i.castSucc

/-- The top bit of the colouring. -/
def top {h : ℕ} (γ : α → Col (h + 1)) : α → Bool := fun a => γ a (Fin.last h)

/-- The colour part of colour `(t, v)` = the colour-`t` part (lower bits) of `M^{(v)}`. -/
lemma cpart_csnoc {h : ℕ} (γ : α → Col (h + 1)) (t : Col h) (v : Bool) (M : Matrix α α ℂ) :
    cpart γ (csnoc t v) M = cpart (lo γ) t (tpB (top γ) v M) := by
  ext a b
  simp only [cpart_apply, tpB_apply]
  have key : cxor (γ a) (γ b) = csnoc t v ↔
      cxor (lo γ a) (lo γ b) = t ∧ xor (top γ a) (top γ b) = v := by
    constructor
    · intro heq
      refine ⟨funext fun i => ?_, ?_⟩
      · have := congrFun heq i.castSucc; simpa [lo] using this
      · have := congrFun heq (Fin.last h); simpa [top] using this
    · rintro ⟨h1, h2⟩
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [top] using h2
      · have := congrFun h1 i; simpa [lo] using this
  by_cases h1 : cxor (lo γ a) (lo γ b) = t <;> by_cases h2 : xor (top γ a) (top γ b) = v <;>
    simp [key, h1, h2]

/-- With no colour bits, the colour part is everything. -/
lemma cpart_col0 (γ : α → Col 0) (t : Col 0) (M : Matrix α α ℂ) : cpart γ t M = M := by
  ext a b
  simp only [cpart_apply]
  rw [if_pos (Subsingleton.elim _ _)]

/-! ### The ordered product -/

/-- **The ordered product** `P(Y_{s−1}) ⋯ P(Y_0)` (Eq. (60)). -/
noncomputable def oProd (h : ℕ) (γ : α → Col h) (Y : Matrix α α ℂ) : Matrix α α ℂ :=
  ((colList h).map fun t => Pp (cpart γ t Y)).prod

lemma oProd_zero (γ : α → Col 0) (Y : Matrix α α ℂ) : oProd 0 γ Y = Pp Y := by
  simp [oProd, colList, cpart_col0]

lemma oProd_succ {h : ℕ} (γ : α → Col (h + 1)) (Y : Matrix α α ℂ) :
    oProd (h + 1) γ Y =
      oProd h (lo γ) (tpB (top γ) true Y) * oProd h (lo γ) (tpB (top γ) false Y) := by
  simp only [oProd, colList, List.map_append, List.map_map, List.prod_append]
  congr 3 <;> (funext t; simp [Function.comp, cpart_csnoc])

/-! ### The degree-`p` parts -/

/-- The run coefficients of `P(Y) = 1 + iY − Y²/2 − iY³/2`. -/
noncomputable def kap : ℕ → ℂ
  | 0 => 1
  | 1 => Complex.I
  | 2 => -(1 / 2)
  | 3 => -(Complex.I / 2)
  | _ + 4 => 0

lemma norm_kap_le (p : ℕ) : ‖kap p‖ ≤ 1 := by
  match p with
  | 0 => simp [kap]
  | 1 => simp [kap]
  | 2 => norm_num [kap]
  | 3 => simp [kap]; norm_num
  | _ + 4 => simp [kap]

/-- **The multilinear degree-`p` part** of the ordered product. -/
noncomputable def ML : (h : ℕ) → (α → Col h) → (p : ℕ) → (Fin p → Matrix α α ℂ) → Matrix α α ℂ
  | 0, _, p, A => kap p • oprod p A
  | h + 1, γ, p, A => ∑ k : Fin (p + 1),
      ML h (lo γ) (p - k) (fun j => tpB (top γ) true (A (sh k j))) *
        ML h (lo γ) k (fun j => tpB (top γ) false (A (il k j)))

lemma ML_zero_h (γ : α → Col 0) (p : ℕ) (A : Fin p → Matrix α α ℂ) :
    ML 0 γ p A = kap p • oprod p A := rfl

lemma ML_succ_h {h : ℕ} (γ : α → Col (h + 1)) (p : ℕ) (A : Fin p → Matrix α α ℂ) :
    ML (h + 1) γ p A = ∑ k : Fin (p + 1),
      ML h (lo γ) (p - k) (fun j => tpB (top γ) true (A (sh k j))) *
        ML h (lo γ) k (fun j => tpB (top γ) false (A (il k j))) := rfl

theorem ML_isML : ∀ (h : ℕ) (γ : α → Col h) (p : ℕ), IsML p (ML h γ p)
  | 0, _, p => (isML_oprod p).const_smul (kap p)
  | h + 1, γ, p => by
    have e : ML (h + 1) γ p = fun A => ∑ k : Fin (p + 1),
        (fun B => ML h (lo γ) (p - k) (fun j => tpL (top γ) true (B j))) (fun j => A (sh k j)) *
          (fun B => ML h (lo γ) k (fun j => tpL (top γ) false (B j))) (fun j => A (il k j)) := by
      funext A; rw [ML_succ_h]; simp only [tpL_apply]
    rw [e]
    exact IsML.sum (κ := Fin (p + 1)) (fun k => IsML.mul_split k
      (Φ₁ := fun B => ML h (lo γ) (p - k) (fun j => tpL (top γ) true (B j)))
      (Φ₂ := fun B => ML h (lo γ) k (fun j => tpL (top γ) false (B j)))
      ((ML_isML h (lo γ) (p - k)).comp_lin (tpL (top γ) true))
      ((ML_isML h (lo γ) k).comp_lin (tpL (top γ) false)))

/-- Changing the arity along an equality. -/
lemma ML_congr (h : ℕ) (γ : α → Col h) {q q' : ℕ} (hq : q = q') (B : Fin q → Matrix α α ℂ)
    (B' : Fin q' → Matrix α α ℂ) (hB : ∀ j, B j = B' (Fin.cast hq j)) :
    ML h γ q B = ML h γ q' B' := by
  subst hq
  congr 1
  funext j
  simpa using hB j

/-- The degree-zero part is the identity. -/
lemma ML_arity0 : ∀ (h : ℕ) (γ : α → Col h) (q : ℕ) (_ : q = 0) (A : Fin q → Matrix α α ℂ),
    ML h γ q A = 1
  | 0, _, q, hq, A => by subst hq; simp [ML, kap, oprod]
  | h + 1, γ, q, hq, A => by
    subst hq
    rw [ML_succ_h, Fin.sum_univ_one, ML_arity0 h _ (0 - ((0 : Fin (0 + 1)) : ℕ)) (by simp),
      ML_arity0 h _ ((0 : Fin (0 + 1)) : ℕ) (by simp), one_mul]

/-- The parts of degree at least `2^{h+2}` vanish. -/
lemma ML_vanish : ∀ (h : ℕ) (γ : α → Col h) (p : ℕ) (A : Fin p → Matrix α α ℂ),
    2 ^ (h + 2) ≤ p → ML h γ p A = 0
  | 0, _, p, A, hp => by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 4 := ⟨p - 4, by norm_num at hp; omega⟩
    simp [ML, kap]
  | h + 1, γ, p, A, hp => by
    rw [ML_succ_h]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h2 : 2 ^ (h + 1 + 2) = 2 * 2 ^ (h + 2) := by ring
    rw [h2] at hp
    by_cases hk : 2 ^ (h + 2) ≤ (k : ℕ)
    · rw [ML_vanish h _ k _ hk, mul_zero]
    · have : 2 ^ (h + 2) ≤ p - k := by
        generalize 2 ^ (h + 2) = N at hp hk; omega
      rw [ML_vanish h _ (p - k) _ this, zero_mul]

/-- Splitting off the two end terms `k = 0` and `k = p` (the words with all top bits equal). -/
lemma ML_succ_split {h : ℕ} (γ : α → Col (h + 1)) (q : ℕ) (A : Fin (q + 1) → Matrix α α ℂ) :
    ML (h + 1) γ (q + 1) A =
      ML h (lo γ) (q + 1) (fun j => tpB (top γ) true (A j)) +
        ML h (lo γ) (q + 1) (fun j => tpB (top γ) false (A j)) +
      ∑ k : Fin q, ML h (lo γ) (q + 1 - (k.castSucc.succ : ℕ))
          (fun j => tpB (top γ) true (A (sh k.castSucc.succ j))) *
        ML h (lo γ) (k.castSucc.succ : ℕ)
          (fun j => tpB (top γ) false (A (il k.castSucc.succ j))) := by
  rw [ML_succ_h, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : ML h (lo γ) (q + 1 - ((0 : Fin (q + 1 + 1)) : ℕ))
      (fun j => tpB (top γ) true (A (sh 0 j))) *
      ML h (lo γ) ((0 : Fin (q + 1 + 1)) : ℕ) (fun j => tpB (top γ) false (A (il 0 j))) =
      ML h (lo γ) (q + 1) (fun j => tpB (top γ) true (A j)) := by
    rw [ML_arity0 h _ ((0 : Fin (q + 1 + 1)) : ℕ) (by simp), mul_one]
    exact ML_congr h _ (by simp) _ _ (fun j => by congr 2; ext; simp)
  have hl : ML h (lo γ) (q + 1 - ((Fin.last q).succ : ℕ))
      (fun j => tpB (top γ) true (A (sh (Fin.last q).succ j))) *
      ML h (lo γ) ((Fin.last q).succ : ℕ)
        (fun j => tpB (top γ) false (A (il (Fin.last q).succ j))) =
      ML h (lo γ) (q + 1) (fun j => tpB (top γ) false (A j)) := by
    rw [ML_arity0 h _ (q + 1 - ((Fin.last q).succ : ℕ)) (by simp), one_mul]
    exact ML_congr h _ (by simp) _ _ (fun j => by congr 2)
  rw [h0, hl]
  abel

/-- The degree-one part is `i A_0`. -/
lemma ML_one : ∀ (h : ℕ) (γ : α → Col h) (A : Fin 1 → Matrix α α ℂ),
    ML h γ 1 A = Complex.I • A 0
  | 0, _, A => by simp [ML, kap, oprod]
  | h + 1, γ, A => by
    rw [ML_succ_split γ 0 A, ML_one h, ML_one h]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← smul_add, tpB_add_tpB]

/-- The degree-`p` part is homogeneous of degree `p`. -/
lemma ML_smul (h : ℕ) (γ : α → Col h) (p : ℕ) (z : ℂ) (A : Fin p → Matrix α α ℂ) :
    ML h γ p (fun j => z • A j) = z ^ p • ML h γ p A := by
  have := ML_isML h γ p Unit (fun _ _ => z) (fun j _ => A j)
  simp only [Finset.univ_unique, Finset.sum_singleton, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at this
  exact this

/-- `r^q + q r^{q−1} ≤ (r+1)^q`. -/
lemma pow_add_mul_pow_le {r : ℝ} (hr : 0 ≤ r) : ∀ q : ℕ, r ^ q + q * r ^ (q - 1) ≤ (r + 1) ^ q
  | 0 => by simp
  | q + 1 => by
    have ih := pow_add_mul_pow_le hr q
    have e : (q : ℝ) * r ^ (q - 1) * r = q * r ^ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp
      · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hq]
    have hq0 : 0 ≤ (q : ℝ) * r ^ (q - 1) := by positivity
    rw [pow_succ (r + 1), Nat.add_sub_cancel]
    push_cast
    have h1 : (r ^ q + q * r ^ (q - 1)) * (r + 1) ≤ (r + 1) ^ q * (r + 1) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : (r ^ q + q * r ^ (q - 1)) * (r + 1) =
        r ^ (q + 1) + (q + 1) * r ^ q + q * r ^ (q - 1) := by
      have : (r ^ q + q * r ^ (q - 1)) * (r + 1) =
          r ^ q * r + r ^ q + (q * r ^ (q - 1) * r) + q * r ^ (q - 1) := by ring
      rw [this, e, ← pow_succ]; ring
    linarith

/-- **The degree-`p` bound** `‖ML h γ p A‖ ≤ (h+1)^{p−1} ∏ ‖A_j‖`. -/
theorem ML_norm : ∀ (h : ℕ) (γ : α → Col h) (p : ℕ) (A : Fin p → Matrix α α ℂ),
    ‖ML h γ p A‖ ≤ ((h : ℝ) + 1) ^ (p - 1) * ∏ j, ‖A j‖
  | 0, _, p, A => by
    rw [ML_zero_h, norm_smul]
    simp only [CharP.cast_eq_zero, zero_add, one_pow, one_mul]
    calc ‖kap p‖ * ‖oprod p A‖ ≤ 1 * ∏ j, ‖A j‖ :=
          mul_le_mul (norm_kap_le p) (norm_oprod_le p A) (norm_nonneg _) zero_le_one
      _ = ∏ j, ‖A j‖ := one_mul _
  | h + 1, γ, p, A => by
    set r : ℝ := (h : ℝ) + 1 with hr
    have hr0 : 0 ≤ r := by positivity
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [ML_arity0 _ _ _ rfl]
      simpa using opNorm_one_le
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hcast : ((h + 1 : ℕ) : ℝ) + 1 = r + 1 := by push_cast; ring
    rw [hcast, Nat.add_sub_cancel, ML_succ_split]
    set PA := ∏ j, ‖A j‖ with hPA
    have hPA0 : 0 ≤ PA := Finset.prod_nonneg fun _ _ => norm_nonneg _
    -- the two end terms
    have hend : ‖ML h (lo γ) (q + 1) (fun j => tpB (top γ) true (A j)) +
        ML h (lo γ) (q + 1) (fun j => tpB (top γ) false (A j))‖ ≤ r ^ q * PA := by
      have := pinch (by omega) (ML_isML h (lo γ) (q + 1)) (pow_nonneg hr0 q)
        (fun B => by simpa using ML_norm h (lo γ) (q + 1) B) (top γ) A
      exact this
    -- a switch at `k + 1`
    have hmid : ∀ k : Fin q, ‖ML h (lo γ) (q + 1 - (k.castSucc.succ : ℕ))
          (fun j => tpB (top γ) true (A (sh k.castSucc.succ j))) *
        ML h (lo γ) (k.castSucc.succ : ℕ)
          (fun j => tpB (top γ) false (A (il k.castSucc.succ j)))‖ ≤ r ^ (q - 1) * PA := by
      intro k
      set κ := k.castSucc.succ with hκ
      have hκv : (κ : ℕ) = k + 1 := by simp [hκ]
      have hk := k.2
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      have h1 := ML_norm h (lo γ) (q + 1 - κ) (fun j => tpB (top γ) true (A (sh κ j)))
      have h2 := ML_norm h (lo γ) κ (fun j => tpB (top γ) false (A (il κ j)))
      have hp1 : ∏ j, ‖tpB (top γ) true (A (sh κ j))‖ ≤ ∏ j, ‖A (sh κ j)‖ :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => norm_tpB_le _ _ _)
      have hp2 : ∏ j, ‖tpB (top γ) false (A (il κ j))‖ ≤ ∏ j, ‖A (il κ j)‖ :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => norm_tpB_le _ _ _)
      have hsplit : PA = (∏ j : Fin κ, ‖A (il κ j)‖) * ∏ j : Fin (q + 1 - κ), ‖A (sh κ j)‖ :=
        prod_split κ (fun j => ‖A j‖)
      have hexp : r ^ (q + 1 - κ - 1) * r ^ ((κ : ℕ) - 1) = r ^ (q - 1) := by
        rw [← pow_add]; congr 1; rw [hκv]; omega
      calc ‖ML h (lo γ) (q + 1 - κ) (fun j => tpB (top γ) true (A (sh κ j)))‖ *
            ‖ML h (lo γ) κ (fun j => tpB (top γ) false (A (il κ j)))‖
          ≤ (r ^ (q + 1 - κ - 1) * ∏ j, ‖A (sh κ j)‖) *
              (r ^ ((κ : ℕ) - 1) * ∏ j, ‖A (il κ j)‖) := by
            gcongr
            · exact h1.trans (mul_le_mul_of_nonneg_left hp1 (pow_nonneg hr0 _))
            · exact h2.trans (mul_le_mul_of_nonneg_left hp2 (pow_nonneg hr0 _))
        _ = r ^ (q - 1) * PA := by rw [hsplit, ← hexp]; ring
    calc ‖ML h (lo γ) (q + 1) (fun j => tpB (top γ) true (A j)) +
          ML h (lo γ) (q + 1) (fun j => tpB (top γ) false (A j)) +
        ∑ k : Fin q, ML h (lo γ) (q + 1 - (k.castSucc.succ : ℕ))
            (fun j => tpB (top γ) true (A (sh k.castSucc.succ j))) *
          ML h (lo γ) (k.castSucc.succ : ℕ)
            (fun j => tpB (top γ) false (A (il k.castSucc.succ j)))‖
        ≤ r ^ q * PA + ∑ _k : Fin q, r ^ (q - 1) * PA :=
          (norm_add_le _ _).trans (add_le_add hend ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ => hmid k)))
      _ = (r ^ q + q * r ^ (q - 1)) * PA := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (r + 1) ^ q * PA :=
          mul_le_mul_of_nonneg_right (pow_add_mul_pow_le hr0 q) hPA0

/-! ### The expansion of the ordered product -/

/-- Cauchy product of two truncated sums. -/
lemma cauchy_range {R : Type*} [NonUnitalNonAssocSemiring R] (G H : ℕ → R) (N : ℕ)
    (hG : ∀ q, N ≤ q → G q = 0) (hH : ∀ k, N ≤ k → H k = 0) :
    (∑ q ∈ range N, G q) * (∑ k ∈ range N, H k) =
      ∑ p ∈ range (2 * N), ∑ k ∈ range (p + 1), G (p - k) * H k := by
  rw [Finset.sum_range_diag_flip (2 * N) (fun k m => G m * H k)]
  have hsplit : ∀ m ∈ range (2 * N), ∑ k ∈ range (2 * N - m), G k * H m =
      if m < N then (∑ q ∈ range N, G q) * H m else 0 := by
    intro m hm
    split_ifs with hmN
    · rw [← Finset.sum_mul]
      congr 1
      symm
      refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_
      intro k hk hk'
      simp only [Finset.mem_range, not_lt] at hk hk'
      exact hG k hk'
    · rw [hH m (by omega)]; simp
  rw [Finset.sum_congr rfl hsplit, Finset.mul_sum]
  symm
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : N ≤ 2 * N))
    (fun m _ hm => by simp only [Finset.mem_range] at hm; simp [hm])]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finset.mem_range] at hm
  simp [hm]

/-- **The expansion** `oProd h γ Y = ∑_{p < 2^{h+2}} ML h γ p (Y, …, Y)`. -/
theorem oProd_eq_sum : ∀ (h : ℕ) (γ : α → Col h) (Y : Matrix α α ℂ),
    oProd h γ Y = ∑ p ∈ range (2 ^ (h + 2)), ML h γ p (fun _ => Y)
  | 0, γ, Y => by
    rw [oProd_zero]
    simp only [ML_zero_h, zero_add, show (2 : ℕ) ^ 2 = 4 from rfl, Finset.sum_range_succ,
      Finset.sum_range_zero, kap, oprod, Pp, zero_add, Matrix.mul_one, one_smul]
    simp only [add_mul, mul_sub, one_mul, Matrix.mul_one, smul_mul_assoc, Matrix.mul_smul,
      smul_smul, smul_sub]
    module
  | h + 1, γ, Y => by
    rw [oProd_succ, oProd_eq_sum h, oProd_eq_sum h,
      cauchy_range _ _ _ (fun q hq => ML_vanish h _ q _ hq) (fun k hk => ML_vanish h _ k _ hk)]
    have e2 : 2 ^ (h + 1 + 2) = 2 * 2 ^ (h + 2) := by ring
    rw [e2]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ML_succ_h]
    exact (Fin.sum_univ_eq_sum_range (fun k => ML h (lo γ) (p - k)
      (fun _ => tpB (top γ) true Y) * ML h (lo γ) k (fun _ => tpB (top γ) false Y)) (p + 1)).symm

/-! ### Conjugation by a sign matrix -/

lemma list_prod_conj (Z : Matrix α α ℂ) (hZ : Z * Z = 1) (l : List (Matrix α α ℂ)) :
    (l.map fun X => Z * X * Z).prod = Z * l.prod * Z := by
  induction l with
  | nil => simp [hZ]
  | cons X l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.prod_cons]
    calc Z * X * Z * (Z * l.prod * Z) = Z * X * (Z * Z) * l.prod * Z := by
          simp only [Matrix.mul_assoc]
      _ = Z * (X * l.prod) * Z := by rw [hZ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma Pp_conj (Z M : Matrix α α ℂ) (hZ : Z * Z = 1) : Pp (Z * M * Z) = Z * Pp M * Z := by
  have e1 : 1 + Complex.I • (Z * M * Z) = Z * (1 + Complex.I • M) * Z := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hZ, Matrix.mul_smul, Matrix.smul_mul]
  have e2 : (1 : Matrix α α ℂ) - (1 / 2 : ℂ) • ((Z * M * Z) * (Z * M * Z)) =
      Z * (1 - (1 / 2 : ℂ) • (M * M)) * Z := by
    have : (Z * M * Z) * (Z * M * Z) = Z * (M * M) * Z := by
      calc (Z * M * Z) * (Z * M * Z) = Z * M * (Z * Z) * M * Z := by simp only [Matrix.mul_assoc]
        _ = Z * (M * M) * Z := by rw [hZ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hZ, Matrix.mul_smul, Matrix.smul_mul]
  rw [Pp, Pp, e1, e2]
  calc Z * (1 + Complex.I • M) * Z * (Z * (1 - (1 / 2 : ℂ) • (M * M)) * Z)
      = Z * (1 + Complex.I • M) * (Z * Z) * (1 - (1 / 2 : ℂ) • (M * M)) * Z := by
        simp only [Matrix.mul_assoc]
    _ = Z * ((1 + Complex.I • M) * (1 - (1 / 2 : ℂ) • (M * M))) * Z := by
        rw [hZ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma cpart_sgnM_conj {h : ℕ} (γ : α → Col h) (z : α → Bool) (t : Col h) (M : Matrix α α ℂ) :
    cpart γ t (sgnM z * M * sgnM z) = sgnM z * cpart γ t M * sgnM z := by
  ext a b
  simp only [cpart_apply, sgnM_conj_apply]
  split_ifs <;> simp

/-- The ordered product commutes with a sign conjugation. -/
theorem oProd_sgnM_conj (h : ℕ) (γ : α → Col h) (z : α → Bool) (Y : Matrix α α ℂ) :
    oProd h γ (sgnM z * Y * sgnM z) = sgnM z * oProd h γ Y * sgnM z := by
  rw [oProd, oProd, ← list_prod_conj _ (sgnM_mul_self z), List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp, cpart_sgnM_conj, Pp_conj _ _ (sgnM_mul_self z)]

end Graded.Sec2
