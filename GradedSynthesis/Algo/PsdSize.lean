import GradedSynthesis.Algo.Psd
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Size

/-!
# The bit cost of the exact test (Section 8)

**The cost model.** A rational number is kept in lowest terms; its size is the bit length of its
numerator plus that of its denominator (`qsize`). One rational operation (sum, difference,
product or quotient, followed by the reduction with Euclid's algorithm) on operands of total size
`s` is charged `cQ s = 16 (s + 1)³` bit operations. `psdCost n H` charges the test `psdQ` of
`Algo/Psd.lean` along its run: one comparison of the pivot, and either a scan of the pivot row or
the `n²` entries `S_ij = C_ij − b_i b_j / a` of the Schur complement, each by three operations
whose operands are among `a, b_i, b_j, C_ij` and the intermediate `b_i b_j` and `b_i b_j / a`,
of size at most the sum of the sizes of the four entries (`qsize_mul_le`, `qsize_div_le`).

**Sizes of the intermediate entries.** Starting from an integer matrix `H`, every entry of the
matrix reached after the pivots `P` is a ratio of two minors of `H`:
`S_ij · det H[P, P] = det H[P ∪ i, P ∪ j]` (`MInv`), preserved by an elimination step through the
**Desnanot–Jacobi identity** (`dj`, proved from the Schur determinant formula) and trivially by
dropping a zero row. Hadamard's bound for the minors (`Matrix.det_le`) then bounds every entry
size by `σ = 2 · size(N! · M^N)` for entries bounded by `M ≥ 1`.

**`psdCost_le`**: for every symmetric integer matrix of order `N` with entries bounded by `M`,
the test costs at most `5 N³ cQ(4σ)` bit operations, a polynomial in `N` and `log M`.
-/

open Matrix
open scoped BigOperators Nat

namespace Graded

namespace Algo

namespace Psd

/-! ### The cost model -/

/-- The bit size of a rational number in lowest terms. -/
def qsize (q : ℚ) : ℕ := Nat.size q.num.natAbs + Nat.size q.den

/-- One rational operation with reduction on operands of total size `s`. -/
def cQ (s : ℕ) : ℕ := 16 * (s + 1) ^ 3

lemma cQ_mono {s t : ℕ} (h : s ≤ t) : cQ s ≤ cQ t := by
  unfold cQ; gcongr

/-- **The bit cost of the test** along its run. -/
def psdCost : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → ℕ
  | 0, _ => 0
  | n + 1, H =>
    cQ (qsize (H 0 0)) +
      if H 0 0 < 0 then 0
      else if H 0 0 = 0 then (∑ j : Fin n, cQ (qsize (H 0 j.succ))) + psdCost n (low H)
      else (∑ i : Fin n, ∑ j : Fin n, 3 * cQ (qsize (H 0 0) + qsize (H i.succ 0) +
        qsize (H 0 j.succ) + qsize (H i.succ j.succ))) + psdCost n (schur H)

lemma size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [Nat.size_le]
  have h1 := Nat.lt_size_self a
  have h2 := Nat.lt_size_self b
  calc a * b < 2 ^ Nat.size a * 2 ^ Nat.size b := Nat.mul_lt_mul'' h1 h2
    _ = 2 ^ (Nat.size a + Nat.size b) := by rw [pow_add]

lemma size_le_of_le {a b : ℕ} (h : a ≤ b) : Nat.size a ≤ Nat.size b := Nat.size_le_size h

/-- The size of a quotient of integers is at most the sum of their sizes. -/
lemma qsize_div_int_le (u v : ℤ) (hv : v ≠ 0) :
    qsize ((u : ℚ) / (v : ℚ)) ≤ Nat.size u.natAbs + Nat.size v.natAbs := by
  rw [← Rat.divInt_eq_div]
  unfold qsize
  have h1 : (Rat.divInt u v).num.natAbs ≤ u.natAbs := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    exact Nat.le_of_dvd (Int.natAbs_pos.2 hu)
      (Int.natAbs_dvd_natAbs.2 (Rat.num_dvd u hv))
  have h2 : (Rat.divInt u v).den ≤ v.natAbs := by
    have := Rat.den_dvd u v
    exact Nat.le_of_dvd (Int.natAbs_pos.2 hv) (by
      rw [← Int.natCast_dvd_natCast]
      exact Int.dvd_natAbs.2 this)
  exact add_le_add (size_le_of_le h1) (size_le_of_le h2)

lemma qsize_mul_le (a b : ℚ) : qsize (a * b) ≤ qsize a + qsize b := by
  have e : a * b = ((a.num * b.num : ℤ) : ℚ) / ((a.den * b.den : ℕ) : ℤ) := by
    push_cast
    rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den]
  rw [e]
  refine (qsize_div_int_le _ _ (by positivity)).trans ?_
  unfold qsize
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have := size_mul_le a.num.natAbs b.num.natAbs
  have := size_mul_le a.den b.den
  omega

lemma qsize_div_le (a b : ℚ) : qsize (a / b) ≤ qsize a + qsize b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [qsize]
  have hn : b.num ≠ 0 := Rat.num_ne_zero.2 hb
  have hinv : b⁻¹ = ((b.den : ℤ) : ℚ) / ((b.num : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den b]
    rw [inv_div]
    push_cast
    rfl
  have h1 : qsize b⁻¹ ≤ qsize b := by
    rw [hinv]
    refine (qsize_div_int_le _ _ hn).trans ?_
    unfold qsize
    rw [Int.natAbs_natCast]
    omega
  rw [div_eq_mul_inv]
  have := qsize_mul_le a b⁻¹
  omega

/-! ### The Desnanot–Jacobi identity -/

lemma snoc_castAdd {α : Type*} {p : ℕ} (f : Fin p → α) (x : α) (i : Fin p) :
    (Fin.snoc f x : Fin (p + 1) → α) (Fin.castAdd 1 i) = f i :=
  Fin.snoc_castSucc (α := fun _ => α) _ _ _

lemma natAdd_zero_eq_last (p : ℕ) : Fin.natAdd p (0 : Fin 1) = Fin.last p := Fin.ext (by simp)

lemma snoc_natAdd {α : Type*} {p : ℕ} (f : Fin p → α) (x : α) :
    (Fin.snoc f x : Fin (p + 1) → α) (Fin.natAdd p 0) = x := by
  rw [natAdd_zero_eq_last]; exact Fin.snoc_last (α := fun _ => α) _ _

/-- The leading indices. -/
def ι₀ (p : ℕ) : Fin p → Fin (p + 2) := fun a => Fin.castAdd 2 a

/-- A minor of order `p + 1`: leading rows and columns, then row `u` and column `v`. -/
noncomputable def mm {p : ℕ} (M : Matrix (Fin (p + 2)) (Fin (p + 2)) ℚ) (u v : Fin (p + 2)) : ℚ :=
  (M.submatrix (Fin.snoc (ι₀ p) u : Fin (p + 1) → Fin (p + 2))
    (Fin.snoc (ι₀ p) v : Fin (p + 1) → Fin (p + 2))).det

/-- The Schur complement entry of the leading block. -/
noncomputable def schurE {p : ℕ} (M : Matrix (Fin (p + 2)) (Fin (p + 2)) ℚ)
    [Invertible (M.submatrix (ι₀ p) (ι₀ p))] (u v : Fin (p + 2)) : ℚ :=
  M u v - (fun b => M u (ι₀ p b)) ⬝ᵥ ((⅟(M.submatrix (ι₀ p) (ι₀ p))) *ᵥ fun a => M (ι₀ p a) v)

lemma mm_eq {p : ℕ} (M : Matrix (Fin (p + 2)) (Fin (p + 2)) ℚ)
    [Invertible (M.submatrix (ι₀ p) (ι₀ p))] (u v : Fin (p + 2)) :
    mm M u v = (M.submatrix (ι₀ p) (ι₀ p)).det * schurE M u v := by
  set e1 : Fin p ⊕ Fin 1 ≃ Fin (p + 1) := finSumFinEquiv
  unfold mm
  rw [← Matrix.det_submatrix_equiv_self e1]
  have hblk : (M.submatrix (Fin.snoc (ι₀ p) u : Fin (p + 1) → Fin (p + 2))
      (Fin.snoc (ι₀ p) v : Fin (p + 1) → Fin (p + 2))).submatrix e1 e1 =
      Matrix.fromBlocks (M.submatrix (ι₀ p) (ι₀ p))
        (Matrix.of fun a (_ : Fin 1) => M (ι₀ p a) v)
        (Matrix.of fun (_ : Fin 1) b => M u (ι₀ p b))
        (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => M u v) := by
    ext (i | i) (j | j)
    · simp [e1, snoc_castAdd]
    · fin_cases j; simp [e1, snoc_castAdd, snoc_natAdd]
    · fin_cases i; simp [e1, snoc_castAdd, snoc_natAdd]
    · fin_cases i; fin_cases j; simp [e1, snoc_natAdd]
  rw [hblk, Matrix.det_fromBlocks₁₁, Matrix.det_unique (n := Fin 1)]
  congr 1
  simp only [schurE, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1
  rw [Finset.sum_comm]

/-- **The Desnanot–Jacobi identity** for the leading block. -/
theorem dj {p : ℕ} (M : Matrix (Fin (p + 2)) (Fin (p + 2)) ℚ)
    [Invertible (M.submatrix (ι₀ p) (ι₀ p))] :
    M.det * (M.submatrix (ι₀ p) (ι₀ p)).det =
      mm M (Fin.natAdd p 0) (Fin.natAdd p 0) * mm M (Fin.natAdd p 1) (Fin.natAdd p 1) -
      mm M (Fin.natAdd p 0) (Fin.natAdd p 1) * mm M (Fin.natAdd p 1) (Fin.natAdd p 0) := by
  set e2 : Fin p ⊕ Fin 2 ≃ Fin (p + 2) := finSumFinEquiv
  have hblk : M.submatrix e2 e2 = Matrix.fromBlocks (M.submatrix (ι₀ p) (ι₀ p))
      (Matrix.of fun a (k : Fin 2) => M (ι₀ p a) (Fin.natAdd p k))
      (Matrix.of fun (k : Fin 2) b => M (Fin.natAdd p k) (ι₀ p b))
      (Matrix.of fun (k l : Fin 2) => M (Fin.natAdd p k) (Fin.natAdd p l)) := by
    ext (i | i) (j | j) <;> rfl
  have hdet : M.det = (M.submatrix (ι₀ p) (ι₀ p)).det *
      (schurE M (Fin.natAdd p 0) (Fin.natAdd p 0) * schurE M (Fin.natAdd p 1) (Fin.natAdd p 1) -
        schurE M (Fin.natAdd p 0) (Fin.natAdd p 1) * schurE M (Fin.natAdd p 1) (Fin.natAdd p 0)) := by
    rw [← Matrix.det_submatrix_equiv_self e2, hblk, Matrix.det_fromBlocks₁₁, Matrix.det_fin_two]
    congr 1
    have key : ∀ k l : Fin 2, ((Matrix.of fun (k l : Fin 2) => M (Fin.natAdd p k) (Fin.natAdd p l)) -
        (Matrix.of fun (k : Fin 2) b => M (Fin.natAdd p k) (ι₀ p b)) *
          ⅟(M.submatrix (ι₀ p) (ι₀ p)) *
          (Matrix.of fun a (k : Fin 2) => M (ι₀ p a) (Fin.natAdd p k))) k l =
        schurE M (Fin.natAdd p k) (Fin.natAdd p l) := by
      intro k l
      simp only [schurE, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, dotProduct, mulVec,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      congr 1
      rw [Finset.sum_comm]
    rw [key, key, key, key]
  rw [hdet, mm_eq, mm_eq, mm_eq, mm_eq]
  ring

/-! ### Minors along the elimination -/

section Minors

variable {N : ℕ} (H : Matrix (Fin N) (Fin N) ℚ)

/-- The principal minor on the pivots `P`. -/
noncomputable def pm {p : ℕ} (P : Fin p → Fin N) : ℚ := (H.submatrix P P).det

/-- The bordered minor: pivots `P`, then row `x` and column `y`. -/
noncomputable def bm {p : ℕ} (P : Fin p → Fin N) (x y : Fin N) : ℚ :=
  (H.submatrix (Fin.snoc P x : Fin (p + 1) → Fin N) (Fin.snoc P y : Fin (p + 1) → Fin N)).det

lemma natAdd_two_zero (p : ℕ) : Fin.natAdd p (0 : Fin 2) = (Fin.last p).castSucc :=
  Fin.ext (by simp)

lemma natAdd_two_one (p : ℕ) : Fin.natAdd p (1 : Fin 2) = Fin.last (p + 1) :=
  Fin.ext (by simp)

lemma castAdd_two (p : ℕ) (a : Fin p) : Fin.castAdd 2 a = a.castSucc.castSucc := Fin.ext rfl

lemma snoc2_ι₀ {p : ℕ} (P : Fin p → Fin N) (r x : Fin N) (a : Fin p) :
    (Fin.snoc (Fin.snoc P r : Fin (p + 1) → Fin N) x : Fin (p + 2) → Fin N) (ι₀ p a) = P a := by
  simp only [ι₀, castAdd_two]
  rw [Fin.snoc_castSucc (α := fun _ => Fin N), Fin.snoc_castSucc (α := fun _ => Fin N)]

lemma snoc2_zero {p : ℕ} (P : Fin p → Fin N) (r x : Fin N) :
    (Fin.snoc (Fin.snoc P r : Fin (p + 1) → Fin N) x : Fin (p + 2) → Fin N)
      (Fin.natAdd p (0 : Fin 2)) = r := by
  rw [natAdd_two_zero, Fin.snoc_castSucc (α := fun _ => Fin N), Fin.snoc_last (α := fun _ => Fin N)]

lemma snoc2_one {p : ℕ} (P : Fin p → Fin N) (r x : Fin N) :
    (Fin.snoc (Fin.snoc P r : Fin (p + 1) → Fin N) x : Fin (p + 2) → Fin N)
      (Fin.natAdd p (1 : Fin 2)) = x := by
  rw [natAdd_two_one, Fin.snoc_last (α := fun _ => Fin N)]

lemma comp_snoc_ι₀ {p : ℕ} (P : Fin p → Fin N) (r x u : Fin N) (k : Fin 2)
    (hu : (Fin.snoc (Fin.snoc P r : Fin (p + 1) → Fin N) x : Fin (p + 2) → Fin N)
      (Fin.natAdd p k) = u) :
    (fun i => (Fin.snoc (Fin.snoc P r : Fin (p + 1) → Fin N) x : Fin (p + 2) → Fin N)
      ((Fin.snoc (ι₀ p) (Fin.natAdd p k) : Fin (p + 1) → Fin (p + 2)) i)) =
      (Fin.snoc P u : Fin (p + 1) → Fin N) := by
  funext i
  refine Fin.lastCases ?_ (fun a => ?_) i
  · rw [Fin.snoc_last (α := fun _ => Fin (p + 2)), hu, Fin.snoc_last (α := fun _ => Fin N)]
  · rw [Fin.snoc_castSucc (α := fun _ => Fin (p + 2)), snoc2_ι₀,
      Fin.snoc_castSucc (α := fun _ => Fin N)]

/-- **One elimination step on the minors** (Desnanot–Jacobi on `H[P ∪ r ∪ x, P ∪ r ∪ y]`). -/
lemma bm_snoc {p : ℕ} (P : Fin p → Fin N) (r x y : Fin N) (hP : pm H P ≠ 0) :
    bm H (Fin.snoc P r : Fin (p + 1) → Fin N) x y * pm H P =
      bm H P r r * bm H P x y - bm H P r y * bm H P x r := by
  set M := H.submatrix (Fin.snoc (Fin.snoc P r : Fin (p + 1) → Fin N) x : Fin (p + 2) → Fin N)
    (Fin.snoc (Fin.snoc P r : Fin (p + 1) → Fin N) y : Fin (p + 2) → Fin N) with hM
  have hA : M.submatrix (ι₀ p) (ι₀ p) = H.submatrix P P := by
    ext a b; simp only [hM, Matrix.submatrix_apply, snoc2_ι₀]
  haveI : Invertible (M.submatrix (ι₀ p) (ι₀ p)) :=
    invertibleOfIsUnitDet _ (by rw [hA]; exact isUnit_iff_ne_zero.2 hP)
  have h := dj M
  have hmm : ∀ (k l : Fin 2) (u v : Fin N),
      (Fin.snoc (Fin.snoc P r : Fin (p + 1) → Fin N) x : Fin (p + 2) → Fin N) (Fin.natAdd p k) = u →
      (Fin.snoc (Fin.snoc P r : Fin (p + 1) → Fin N) y : Fin (p + 2) → Fin N) (Fin.natAdd p l) = v →
      mm M (Fin.natAdd p k) (Fin.natAdd p l) = bm H P u v := by
    intro k l u v hu hv
    unfold mm bm
    congr 1
    rw [hM, Matrix.submatrix_submatrix]
    congr 1
    · exact comp_snoc_ι₀ P r x u k hu
    · exact comp_snoc_ι₀ P r y v l hv
  rw [hmm 0 0 r r (snoc2_zero P r x) (snoc2_zero P r y),
    hmm 1 1 x y (snoc2_one P r x) (snoc2_one P r y),
    hmm 0 1 r y (snoc2_zero P r x) (snoc2_one P r y),
    hmm 1 0 x r (snoc2_one P r x) (snoc2_zero P r y), hA] at h
  unfold pm
  rw [← h]
  rfl

/-- **The minor invariant**: every entry of the current matrix is a bordered minor divided by the
pivot minor, which is positive; `n + p ≤ N`. -/
def MInv {n p : ℕ} (S : Matrix (Fin n) (Fin n) ℚ) (P : Fin p → Fin N) (ρ : Fin n → Fin N) : Prop :=
  n + p ≤ N ∧ 0 < pm H P ∧ ∀ i j, S i j * pm H P = bm H P (ρ i) (ρ j)

lemma minv_init : MInv H H (Fin.elim0 : Fin 0 → Fin N) id := by
  refine ⟨le_refl _, by simp [pm], fun i j => ?_⟩
  simp only [pm, Matrix.det_isEmpty, mul_one, bm, id]
  rw [Matrix.det_unique (n := Fin 1)]
  simp only [Matrix.submatrix_apply]
  have e : (default : Fin 1) = Fin.last 0 := rfl
  rw [e, Fin.snoc_last (α := fun _ => Fin N), Fin.snoc_last (α := fun _ => Fin N)]

lemma minv_low {n p : ℕ} {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ} {P : Fin p → Fin N}
    {ρ : Fin (n + 1) → Fin N} (h : MInv H S P ρ) : MInv H (low S) P (ρ ∘ Fin.succ) :=
  ⟨by have := h.1; omega, h.2.1, fun i j => h.2.2 i.succ j.succ⟩

lemma minv_schur {n p : ℕ} {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ} {P : Fin p → Fin N}
    {ρ : Fin (n + 1) → Fin N} (h : MInv H S P ρ) (hpos : 0 < S 0 0) :
    MInv H (schur S) (Fin.snoc P (ρ 0) : Fin (p + 1) → Fin N) (ρ ∘ Fin.succ) := by
  obtain ⟨hnp, hP, hS⟩ := h
  have hPne : pm H P ≠ 0 := hP.ne'
  have hpm : pm H (Fin.snoc P (ρ 0) : Fin (p + 1) → Fin N) = S 0 0 * pm H P := by
    rw [hS 0 0]; rfl
  refine ⟨by omega, by rw [hpm]; positivity, fun i j => ?_⟩
  have hdj := bm_snoc H P (ρ 0) (ρ i.succ) (ρ j.succ) hPne
  rw [← hS 0 0, ← hS i.succ j.succ, ← hS 0 j.succ, ← hS i.succ 0] at hdj
  have e : bm H (Fin.snoc P (ρ 0) : Fin (p + 1) → Fin N) (ρ i.succ) (ρ j.succ) =
      (S 0 0 * S i.succ j.succ - S 0 j.succ * S i.succ 0) * pm H P := by
    have := mul_right_cancel₀ hPne (hdj.trans (by ring :
      S 0 0 * pm H P * (S i.succ j.succ * pm H P) - S 0 j.succ * pm H P * (S i.succ 0 * pm H P) =
        (S 0 0 * S i.succ j.succ - S 0 j.succ * S i.succ 0) * pm H P * pm H P))
    exact this
  simp only [Function.comp_apply]
  rw [e, hpm]
  simp only [schur, Matrix.of_apply]
  field_simp

end Minors

/-! ### Sizes and the cost bound -/

section Bound

variable {N : ℕ}

/-- The integer matrix as a rational matrix. -/
def ofInt (G : Matrix (Fin N) (Fin N) ℤ) : Matrix (Fin N) (Fin N) ℚ := G.map (Int.cast)

lemma det_ofInt_sub {k : ℕ} (G : Matrix (Fin N) (Fin N) ℤ) (f g : Fin k → Fin N) :
    ((ofInt G).submatrix f g).det = ((G.submatrix f g).det : ℚ) := by
  rw [show (ofInt G).submatrix f g = (Int.castRingHom ℚ).mapMatrix (G.submatrix f g) from rfl,
    ← RingHom.map_det]
  rfl

/-- **Hadamard's bound** for the minors of an integer matrix with entries bounded by `M`. -/
lemma abs_det_sub_le {k : ℕ} (G : Matrix (Fin N) (Fin N) ℤ) {M : ℕ}
    (hG : ∀ i j, |G i j| ≤ M) (f g : Fin k → Fin N) :
    |(G.submatrix f g).det| ≤ (k ! * M ^ k : ℕ) := by
  have := Matrix.det_le (A := G.submatrix f g) (abv := AbsoluteValue.abs) (x := (M : ℤ))
    (fun i j => hG _ _)
  simpa [Fintype.card_fin] using this

/-- The bound on the sizes of all intermediate entries. -/
def sig (N M : ℕ) : ℕ := 2 * Nat.size (N ! * (max M 1) ^ N)

lemma fact_pow_le {k N M : ℕ} (hk : k ≤ N) : k ! * M ^ k ≤ N ! * (max M 1) ^ N := by
  have h1 : k ! ≤ N ! := Nat.factorial_le hk
  have h2 : M ^ k ≤ (max M 1) ^ k := Nat.pow_le_pow_left (le_max_left _ _) k
  have h3 : (max M 1) ^ k ≤ (max M 1) ^ N :=
    Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.one_pos (le_max_right M 1)) hk
  exact Nat.mul_le_mul h1 (h2.trans h3)

lemma qsize_le_of_minv {n p : ℕ} (G : Matrix (Fin N) (Fin N) ℤ) {M : ℕ}
    (hG : ∀ i j, |G i j| ≤ M) {S : Matrix (Fin n) (Fin n) ℚ} {P : Fin p → Fin N}
    {ρ : Fin n → Fin N} (h : MInv (ofInt G) S P ρ) (i j : Fin n) : qsize (S i j) ≤ sig N M := by
  obtain ⟨hnp, hP, hS⟩ := h
  have hp1 : p + 1 ≤ N := by have := i.isLt; omega
  set u := (G.submatrix (Fin.snoc P (ρ i) : Fin (p + 1) → Fin N)
    (Fin.snoc P (ρ j) : Fin (p + 1) → Fin N)).det
  set v := (G.submatrix P P).det
  have hv : (pm (ofInt G) P) = (v : ℚ) := det_ofInt_sub G P P
  have hu : bm (ofInt G) P (ρ i) (ρ j) = (u : ℚ) := det_ofInt_sub G _ _
  have hv0 : v ≠ 0 := by
    intro h0; rw [hv, h0] at hP; simp at hP
  have hSij : S i j = (u : ℚ) / (v : ℚ) := by
    rw [eq_div_iff (by exact_mod_cast hv0), ← hv, ← hu, hS]
  rw [hSij]
  refine (qsize_div_int_le u v hv0).trans ?_
  have hu' : u.natAbs ≤ N ! * (max M 1) ^ N := by
    have := abs_det_sub_le G hG (Fin.snoc P (ρ i) : Fin (p + 1) → Fin N)
      (Fin.snoc P (ρ j) : Fin (p + 1) → Fin N)
    have h2 : u.natAbs ≤ (p + 1)! * M ^ (p + 1) := by
      have : (u.natAbs : ℤ) ≤ ((p + 1)! * M ^ (p + 1) : ℕ) := by
        rw [Int.natCast_natAbs]; exact this
      exact_mod_cast this
    exact h2.trans (fact_pow_le hp1)
  have hv' : v.natAbs ≤ N ! * (max M 1) ^ N := by
    have := abs_det_sub_le G hG P P
    have h2 : v.natAbs ≤ p ! * M ^ p := by
      have : (v.natAbs : ℤ) ≤ (p ! * M ^ p : ℕ) := by
        rw [Int.natCast_natAbs]; exact this
      exact_mod_cast this
    exact h2.trans (fact_pow_le (by omega))
  unfold sig
  have := size_le_of_le hu'
  have := size_le_of_le hv'
  omega

/-- The cost bound along the run, from the minor invariant. -/
lemma psdCost_le_aux (G : Matrix (Fin N) (Fin N) ℤ) {M : ℕ} (hG : ∀ i j, |G i j| ≤ M) :
    ∀ (n p : ℕ) (S : Matrix (Fin n) (Fin n) ℚ) (P : Fin p → Fin N) (ρ : Fin n → Fin N),
      MInv (ofInt G) S P ρ → psdCost n S ≤ 5 * n ^ 3 * cQ (4 * sig N M)
  | 0, _, _, _, _, _ => by simp [psdCost]
  | n + 1, p, S, P, ρ, h => by
    have hq := qsize_le_of_minv G hG h
    have hc1 : cQ (qsize (S 0 0)) ≤ cQ (4 * sig N M) := cQ_mono (by have := hq 0 0; omega)
    have hlow := psdCost_le_aux G hG n p (low S) P (ρ ∘ Fin.succ) (minv_low _ h)
    simp only [psdCost]
    by_cases hneg : S 0 0 < 0
    · rw [if_pos hneg, add_zero]
      calc cQ (qsize (S 0 0)) ≤ 1 * cQ (4 * sig N M) := by rw [one_mul]; exact hc1
        _ ≤ 5 * (n + 1) ^ 3 * cQ (4 * sig N M) :=
          Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.2 (by positivity))
    · rw [if_neg hneg]
      by_cases hz : S 0 0 = 0
      · rw [if_pos hz]
        have hsum : ∑ j : Fin n, cQ (qsize (S 0 j.succ)) ≤ n * cQ (4 * sig N M) := by
          calc ∑ j : Fin n, cQ (qsize (S 0 j.succ)) ≤ ∑ _j : Fin n, cQ (4 * sig N M) :=
                Finset.sum_le_sum fun j _ => cQ_mono (by have := hq 0 j.succ; omega)
            _ = n * cQ (4 * sig N M) := by simp
        calc cQ (qsize (S 0 0)) + (∑ j : Fin n, cQ (qsize (S 0 j.succ)) + psdCost n (low S))
            ≤ cQ (4 * sig N M) + (n * cQ (4 * sig N M) + 5 * n ^ 3 * cQ (4 * sig N M)) :=
              Nat.add_le_add hc1 (Nat.add_le_add hsum hlow)
          _ = (1 + n + 5 * n ^ 3) * cQ (4 * sig N M) := by ring
          _ ≤ 5 * (n + 1) ^ 3 * cQ (4 * sig N M) := Nat.mul_le_mul_right _ (by
              have e : 5 * (n + 1) ^ 3 = 5 * n ^ 3 + 15 * n ^ 2 + 15 * n + 5 := by ring
              rw [e]; omega)
      · rw [if_neg hz]
        have hpos : 0 < S 0 0 := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hz)
        have hsch := psdCost_le_aux G hG n (p + 1) (schur S) _ (ρ ∘ Fin.succ) (minv_schur _ h hpos)
        have hsum : ∑ i : Fin n, ∑ j : Fin n, 3 * cQ (qsize (S 0 0) + qsize (S i.succ 0) +
            qsize (S 0 j.succ) + qsize (S i.succ j.succ)) ≤ 3 * n ^ 2 * cQ (4 * sig N M) := by
          calc ∑ i : Fin n, ∑ j : Fin n, 3 * cQ (qsize (S 0 0) + qsize (S i.succ 0) +
                qsize (S 0 j.succ) + qsize (S i.succ j.succ))
              ≤ ∑ _i : Fin n, ∑ _j : Fin n, 3 * cQ (4 * sig N M) := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                have := hq 0 0; have := hq i.succ 0; have := hq 0 j.succ
                have := hq i.succ j.succ
                exact Nat.mul_le_mul_left _ (cQ_mono (by omega))
            _ = 3 * n ^ 2 * cQ (4 * sig N M) := by simp; ring
        calc cQ (qsize (S 0 0)) + (∑ i : Fin n, ∑ j : Fin n, 3 * cQ (qsize (S 0 0) +
              qsize (S i.succ 0) + qsize (S 0 j.succ) + qsize (S i.succ j.succ)) +
              psdCost n (schur S))
            ≤ cQ (4 * sig N M) + (3 * n ^ 2 * cQ (4 * sig N M) + 5 * n ^ 3 * cQ (4 * sig N M)) :=
              Nat.add_le_add hc1 (Nat.add_le_add hsum hsch)
          _ = (1 + 3 * n ^ 2 + 5 * n ^ 3) * cQ (4 * sig N M) := by ring
          _ ≤ 5 * (n + 1) ^ 3 * cQ (4 * sig N M) := Nat.mul_le_mul_right _ (by
              have e : 5 * (n + 1) ^ 3 = 5 * n ^ 3 + 15 * n ^ 2 + 15 * n + 5 := by ring
              rw [e]; omega)

/-- **The bit cost of the exact test is polynomial**: for every integer matrix of order `N` with
entries bounded by `M`, the test costs at most `5 N³ cQ(4σ)` with `σ = 2 · size(N! · max(M,1)^N)`. -/
theorem psdCost_le (G : Matrix (Fin N) (Fin N) ℤ) {M : ℕ} (hG : ∀ i j, |G i j| ≤ M) :
    psdCost N (ofInt G) ≤ 5 * N ^ 3 * cQ (4 * sig N M) :=
  psdCost_le_aux G hG N 0 (ofInt G) Fin.elim0 id (minv_init (ofInt G))

end Bound

end Psd

end Algo

end Graded
