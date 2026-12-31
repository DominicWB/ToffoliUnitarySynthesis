import GradedSynthesis.Semantics.RegGates
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Chebyshev

/-!
# Exact tiling (construction with a cubic amplification step, docs/CUBIC_CONSTRUCTION.md)

Rows and columns of a binary `w × w` matrix are split into `⌈w/q⌉` consecutive blocks of length
`q`, the last one padded with zeros (`blockBits`, `tileMat`).

* **Exactness** (`zbil_tiles`): for `q ≥ 1`, `Σ_{I,J} blk_I(a)ᵀ F_{IJ} blk_J(b) = aᵀ F b` over `𝔽₂`.
* **Bounds** (`tiling_bounds`): for widths `w_e ≥ 1` (`H ≥ 1` events), area `A = Σ w_e²`,
  `0 < η`, `q = max 1 ⌊η √(A/H)⌋` and `h = Σ_e ⌈w_e/q⌉²`:
  `q² h ≤ (1+η)² A`, `h ≤ 4(1+η)² H / η²`, and `Σ_e w_e ≤ q h`.
* **Slack `u⁻²`** (`tile_slack`): on the template
  `tileCopies k w` of `k ≥ 1` copies of each of `T ≥ 1` events of widths `w_e ≥ 1`, with
  `h' = k Σ_e ⌈w_e/q_t⌉²`
  (`tileCount_tileCopies`), `q_t² h' ≤ (1+u⁻²)² k Σ_e w_e²` and
  `h' ≤ 4(1+u⁻²)² u⁴ k T ≤ 16 u⁴ k T` for `u ≥ 1`. Taking `u = u_j = ln D_j` gives the slack
  bounds of that construction. The tower in `Count.exists_levelSpec` uses `q = e_j` and
  `q_t = ⌈w/e_j⌉` and does not require this estimate.
-/

open Finset

namespace Graded.Bank

open Circ

/-! ### Blocks -/

/-- Number of length-`q` blocks covering `w` positions, `⌈w / q⌉`. -/
def nblk (w q : ℕ) : ℕ := (w + q - 1) / q

lemma le_mul_nblk {w q : ℕ} (hq : 0 < q) : w ≤ q * nblk w q := by
  unfold nblk
  have h1 := Nat.div_add_mod (w + q - 1) q
  have h2 := Nat.mod_lt (w + q - 1) hq
  omega

lemma mul_nblk_le (w q : ℕ) : q * nblk w q ≤ w + q - 1 := Nat.mul_div_le _ _

/-- For `0 < q`, `nblk w q ≤ n` whenever `w ≤ q n`; with `le_mul_nblk`, `nblk w q` is the least
such `n`, i.e. `⌈w / q⌉`. -/
lemma nblk_le_of_le {w q n : ℕ} (hq : 0 < q) (h : w ≤ q * n) : nblk w q ≤ n := by
  unfold nblk
  have h1 : (w + q - 1) / q < n + 1 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    have h2 : (n + 1) * q = q * n + q := by ring
    rw [h2]
    omega
  omega

@[simp] lemma nblk_one (w : ℕ) : nblk w 1 = w := by simp [nblk]

/-- Block `I` (length `q`) of a bit string, padded with zeros. -/
def blockBits (q : ℕ) {w : ℕ} (x : Bits (Fin w)) (I : ℕ) : Bits (Fin q) :=
  fun i => if hI : I * q + i < w then x ⟨I * q + i, hI⟩ else false

/-- Tile `(I, J)` (size `q × q`) of a binary matrix, padded with zeros. -/
def tileMat (q : ℕ) {w : ℕ} (F : Matrix (Fin w) (Fin w) (ZMod 2)) (I J : ℕ) :
    Matrix (Fin q) (Fin q) (ZMod 2) :=
  fun i j => if h : I * q + i < w ∧ J * q + j < w then F ⟨I * q + i, h.1⟩ ⟨J * q + j, h.2⟩ else 0

lemma sum_range_blocks {M : Type*} [AddCommMonoid M] (nb q : ℕ) (f : ℕ → M) :
    ∑ I ∈ range nb, ∑ i ∈ range q, f (I * q + i) = ∑ n ∈ range (nb * q), f n := by
  induction nb with
  | zero => simp
  | succ nb ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

lemma sum_fin_blocks {M : Type*} [AddCommMonoid M] (nb q : ℕ) (f : ℕ → M) :
    ∑ I : Fin nb, ∑ i : Fin q, f (I * q + i) = ∑ n ∈ range (nb * q), f n := by
  rw [← sum_range_blocks]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro I _
  rw [Finset.sum_range]

lemma sum_range_trunc {M : Type*} [AddCommMonoid M] {w N : ℕ} (hwN : w ≤ N) (f : ℕ → M)
    (hf : ∀ n, w ≤ n → f n = 0) : ∑ n ∈ range N, f n = ∑ n ∈ range w, f n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hwN
  rw [Finset.sum_range_add, Finset.sum_eq_zero (fun k _ => hf _ (Nat.le_add_right _ _)), add_zero]

/-- **Exactness of the tiling.** -/
theorem zbil_tiles {w q : ℕ} (hq : 0 < q) (F : Matrix (Fin w) (Fin w) (ZMod 2))
    (x y : Bits (Fin w)) :
    ∑ I : Fin (nblk w q), ∑ J : Fin (nblk w q),
        zbil (tileMat q F I J) (blockBits q x I) (blockBits q y J) =
      zbil F x y := by
  set G : ℕ → ℕ → ZMod 2 := fun r c =>
    if h : r < w ∧ c < w then F ⟨r, h.1⟩ ⟨c, h.2⟩ * bv (x ⟨r, h.1⟩) * bv (y ⟨c, h.2⟩) else 0
    with hG
  have hterm : ∀ (I J : ℕ) (i j : Fin q),
      tileMat q F I J i j * bv (blockBits q x I i) * bv (blockBits q y J j) =
        G (I * q + i) (J * q + j) := by
    intro I J i j
    simp only [tileMat, blockBits, hG]
    by_cases h1 : I * q + i < w <;> by_cases h2 : J * q + j < w <;> simp [h1, h2]
  have h1 : ∀ I J : Fin (nblk w q), zbil (tileMat q F I J) (blockBits q x I) (blockBits q y J) =
      ∑ i : Fin q, ∑ j : Fin q, G (I * q + i) (J * q + j) := by
    intro I J
    unfold zbil
    simp only [hterm]
  simp only [h1]
  have hswap : ∀ I : Fin (nblk w q), ∑ J : Fin (nblk w q), ∑ i : Fin q, ∑ j : Fin q,
      G (I * q + i) (J * q + j) = ∑ i : Fin q, ∑ J : Fin (nblk w q), ∑ j : Fin q,
      G (I * q + i) (J * q + j) := fun I => Finset.sum_comm
  simp only [hswap]
  have hle : w ≤ nblk w q * q := by rw [Nat.mul_comm]; exact le_mul_nblk hq
  have hin : ∀ r : ℕ, ∑ J : Fin (nblk w q), ∑ j : Fin q, G r (J * q + j) =
      ∑ c ∈ range w, G r c := by
    intro r
    rw [sum_fin_blocks (nblk w q) q (G r)]
    apply sum_range_trunc hle
    intro n hn
    simp only [hG]
    rw [dif_neg (fun h => absurd h.2 (by omega))]
  simp only [hin]
  rw [sum_fin_blocks (nblk w q) q (fun r => ∑ c ∈ range w, G r c)]
  rw [sum_range_trunc hle]
  · unfold zbil
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro c _
    simp only [hG]
    rw [dif_pos ⟨r.2, c.2⟩]
  · intro n hn
    apply Finset.sum_eq_zero
    intro c _
    simp only [hG]
    rw [dif_neg (fun h => absurd h.1 (by omega))]

/-! ### Tile size and tile count -/

/-- The area `A = Σ_e w_e²` of a template. -/
def tileArea {H : ℕ} (w : Fin H → ℕ) : ℕ := ∑ e, w e ^ 2

/-- The tile size `q = max 1 ⌊η √(A / H)⌋`. -/
noncomputable def tileQ (η : ℝ) (A H : ℕ) : ℕ := max 1 ⌊η * Real.sqrt ((A : ℝ) / H)⌋₊

/-- The number of tiles `h = Σ_e ⌈w_e / q⌉²`. -/
def tileCount {H : ℕ} (w : Fin H → ℕ) (q : ℕ) : ℕ := ∑ e, nblk (w e) q ^ 2

lemma one_le_tileQ (η : ℝ) (A H : ℕ) : 1 ≤ tileQ η A H := le_max_left _ _

/-- For `0 < q`, `Σ_e w_e ≤ q h` (`h = tileCount w q`). -/
lemma sum_le_mul_tileCount {H : ℕ} (w : Fin H → ℕ) {q : ℕ} (hq : 0 < q) :
    ∑ e, w e ≤ q * tileCount w q := by
  unfold tileCount
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  calc w e ≤ q * nblk (w e) q := le_mul_nblk hq
    _ ≤ q * nblk (w e) q ^ 2 := by
      gcongr
      exact Nat.le_self_pow two_ne_zero _

/-- **The tiling loss, bounds.** -/
theorem tiling_bounds {H : ℕ} (hH : 1 ≤ H) (w : Fin H → ℕ) (hw : ∀ e, 1 ≤ w e) {η : ℝ}
    (hη : 0 < η) :
    ((tileQ η (tileArea w) H : ℕ) : ℝ) ^ 2 * tileCount w (tileQ η (tileArea w) H) ≤
        (1 + η) ^ 2 * tileArea w ∧
      (tileCount w (tileQ η (tileArea w) H) : ℝ) ≤ 4 * (1 + η) ^ 2 * H / η ^ 2 ∧
      ∑ e, w e ≤ tileQ η (tileArea w) H * tileCount w (tileQ η (tileArea w) H) := by
  set A := tileArea w with hAdef
  set q := tileQ η A H with hqdef
  set x : ℝ := η * Real.sqrt ((A : ℝ) / H) with hxdef
  have hA1 : 1 ≤ A := by
    have e0 : Fin H := ⟨0, hH⟩
    calc 1 ≤ w e0 ^ 2 := Nat.one_le_pow _ _ (hw e0)
      _ ≤ A := by
        rw [hAdef, tileArea]
        exact Finset.single_le_sum (f := fun e => w e ^ 2) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ e0)
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA1
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ^ 2 = η ^ 2 * A / H := by
    rw [hxdef, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hq1 : 1 ≤ q := one_le_tileQ η A H
  have hAcast : (A : ℝ) = ∑ e, (w e : ℝ) ^ 2 := by
    rw [hAdef, tileArea]
    push_cast
    rfl
  suffices hbc : (q : ℝ) ^ 2 * tileCount w q ≤ (1 + η) ^ 2 * A ∧
      (tileCount w q : ℝ) ≤ 4 * (1 + η) ^ 2 * H / η ^ 2 from
    ⟨hbc.1, hbc.2, sum_le_mul_tileCount w hq1⟩
  rcases Nat.lt_or_ge ⌊x⌋₊ 2 with hfl | hfl
  · -- `q = 1`: no padding
    have hq : q = 1 := by
      rw [hqdef, tileQ, ← hxdef]
      omega
    have hcount : tileCount w q = A := by
      rw [hq, hAdef]
      simp [tileCount, tileArea]
    have hx2' : x < 2 := (Nat.floor_lt hx0).1 hfl
    rw [hcount, hq]
    push_cast
    refine ⟨by nlinarith, ?_⟩
    have h4 : η ^ 2 * A < 4 * H := by
      have h1 : x ^ 2 < 4 := by nlinarith
      rw [hx2, div_lt_iff₀ hHr] at h1
      linarith
    have h5 : 4 * (H : ℝ) ≤ 4 * (1 + η) ^ 2 * H := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    linarith
  · -- `q = ⌊x⌋ ≥ 2`
    have hq : q = ⌊x⌋₊ := by
      rw [hqdef, tileQ, ← hxdef]
      exact max_eq_right (by omega)
    have hqx : (q : ℝ) ≤ x := by rw [hq]; exact Nat.floor_le hx0
    have hxq : x < q + 1 := by rw [hq]; exact Nat.lt_floor_add_one x
    have hq2 : (2 : ℝ) ≤ q := by rw [hq]; exact_mod_cast hfl
    have hper : ∀ e, (q : ℝ) * nblk (w e) q ≤ w e + q := by
      intro e
      have h2 : q * nblk (w e) q ≤ w e + q := le_trans (mul_nblk_le (w e) q) (Nat.sub_le _ _)
      exact_mod_cast h2
    have hqh : (q : ℝ) ^ 2 * tileCount w q ≤ ∑ e, ((w e : ℝ) + q) ^ 2 := by
      unfold tileCount
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      have h0 : (0 : ℝ) ≤ q * nblk (w e) q := by positivity
      calc (q : ℝ) ^ 2 * (nblk (w e) q : ℝ) ^ 2 = ((q : ℝ) * nblk (w e) q) ^ 2 := by ring
        _ ≤ ((w e : ℝ) + q) ^ 2 := by gcongr; exact hper e
    set S : ℝ := ∑ e, (w e : ℝ) with hS
    have hexp : ∑ e, ((w e : ℝ) + q) ^ 2 = A + 2 * q * S + H * q ^ 2 := by
      rw [hAcast, hS, Finset.mul_sum]
      rw [show (H : ℝ) * q ^ 2 = ∑ _e : Fin H, (q : ℝ) ^ 2 by simp]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      ring
    have hCS : S ^ 2 ≤ H * A := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin H => (1 : ℝ))
        (fun e => (w e : ℝ))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at this
      rw [hS, hAcast]
      exact this
    have hqH : (q : ℝ) ^ 2 * H ≤ η ^ 2 * A := by
      have h1 : (q : ℝ) ^ 2 ≤ x ^ 2 := by gcongr
      rw [hx2, le_div_iff₀ hHr] at h1
      exact h1
    have hqS : (q : ℝ) * S ≤ η * A := by
      have hS0 : 0 ≤ S := by positivity
      have h1 : ((q : ℝ) * S) ^ 2 ≤ (η * A) ^ 2 := by
        calc ((q : ℝ) * S) ^ 2 = (q : ℝ) ^ 2 * S ^ 2 := by ring
          _ ≤ (q : ℝ) ^ 2 * ((H : ℝ) * A) := by gcongr
          _ = ((q : ℝ) ^ 2 * H) * A := by ring
          _ ≤ (η ^ 2 * A) * A := by gcongr
          _ = (η * A) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
    have hb : (q : ℝ) ^ 2 * tileCount w q ≤ (1 + η) ^ 2 * A := by
      calc (q : ℝ) ^ 2 * tileCount w q ≤ (A : ℝ) + 2 * q * S + H * (q : ℝ) ^ 2 :=
            hqh.trans hexp.le
        _ ≤ (A : ℝ) + 2 * (η * A) + η ^ 2 * A := by nlinarith
        _ = (1 + η) ^ 2 * A := by ring
    refine ⟨hb, ?_⟩
    have hx2q : x ≤ 2 * q := by linarith
    have hηA : η ^ 2 * A ≤ 4 * q ^ 2 * H := by
      have h1 : x ^ 2 ≤ (2 * q) ^ 2 := by gcongr
      rw [hx2, div_le_iff₀ hHr] at h1
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    have key : (tileCount w q : ℝ) * η ^ 2 * A ≤ 4 * (1 + η) ^ 2 * H * A := by
      calc (tileCount w q : ℝ) * η ^ 2 * A = (tileCount w q : ℝ) * (η ^ 2 * A) := by ring
        _ ≤ (tileCount w q : ℝ) * (4 * (q : ℝ) ^ 2 * H) := by gcongr
        _ = 4 * (H : ℝ) * ((q : ℝ) ^ 2 * tileCount w q) := by ring
        _ ≤ 4 * (H : ℝ) * ((1 + η) ^ 2 * A) := by gcongr
        _ = 4 * (1 + η) ^ 2 * H * A := by ring
    exact le_of_mul_le_mul_right key hAr

/-! ### The grouped template at slack `u⁻²` -/

/-- The template of `k` copies of each event of `w`: event `i` of `Fin (k * T)` is the copy
`(finProdFinEquiv.symm i).1` of event `(finProdFinEquiv.symm i).2`. -/
def tileCopies (k : ℕ) {T : ℕ} (w : Fin T → ℕ) : Fin (k * T) → ℕ :=
  fun i => w (finProdFinEquiv.symm i).2

lemma sum_tileCopies {M : Type*} [AddCommMonoid M] (k : ℕ) {T : ℕ} (w : Fin T → ℕ)
    (f : ℕ → M) : ∑ i, f (tileCopies k w i) = k • ∑ e, f (w e) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [tileCopies, Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]

lemma tileArea_tileCopies (k : ℕ) {T : ℕ} (w : Fin T → ℕ) :
    tileArea (tileCopies k w) = k * tileArea w := by
  unfold tileArea
  rw [sum_tileCopies k w (fun x => x ^ 2), smul_eq_mul]

lemma tileCount_tileCopies (k : ℕ) {T : ℕ} (w : Fin T → ℕ) (q : ℕ) :
    tileCount (tileCopies k w) q = k * tileCount w q := by
  unfold tileCount
  rw [sum_tileCopies k w (fun x => nblk x q ^ 2), smul_eq_mul]

/-- **The slack bounds**: the tiling bounds at slack `η = u⁻²` on the grouped
template of `k ≥ 1` copies of each of `T ≥ 1` events of widths `w_e ≥ 1`, for `u ≥ 1` (as in
Eq. (188), `k = q² + 2q`).
With `A = k Σ_e w_e²`, `H = k T`, `q_t = max 1 ⌊u⁻² √(A/H)⌋` and
`h' = k Σ_e ⌈w_e/q_t⌉²` (`tileCount_tileCopies`):
`q_t² h' ≤ (1 + u⁻²)² k Σ_e w_e²` and `h' ≤ 4 (1 + u⁻²)² u⁴ k T ≤ 16 u⁴ k T`.
The tower does not use this instance: it takes `q = e_j` and `q_t = ⌈w/e_j⌉`
(`Count.exists_levelSpec`). -/
theorem tile_slack {T k : ℕ} (hT : 1 ≤ T) (hk : 1 ≤ k) (w : Fin T → ℕ) (hw : ∀ e, 1 ≤ w e)
    {u : ℝ} (hu : 1 ≤ u) :
    ((tileQ (1 / u ^ 2) (tileArea (tileCopies k w)) (k * T) : ℕ) : ℝ) ^ 2 *
        tileCount (tileCopies k w) (tileQ (1 / u ^ 2) (tileArea (tileCopies k w)) (k * T)) ≤
        (1 + 1 / u ^ 2) ^ 2 * (k * tileArea w) ∧
      (tileCount (tileCopies k w) (tileQ (1 / u ^ 2) (tileArea (tileCopies k w)) (k * T)) : ℝ) ≤
        4 * (1 + 1 / u ^ 2) ^ 2 * u ^ 4 * (k * T) ∧
      (tileCount (tileCopies k w) (tileQ (1 / u ^ 2) (tileArea (tileCopies k w)) (k * T)) : ℝ) ≤
        16 * u ^ 4 * (k * T) := by
  have hH : 1 ≤ k * T := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hu0 : 0 < u := by linarith
  have hη : 0 < 1 / u ^ 2 := by positivity
  obtain ⟨h1, h2, -⟩ := tiling_bounds hH (tileCopies k w) (fun i => hw _) hη
  have hA : ((tileArea (tileCopies k w) : ℕ) : ℝ) = k * tileArea w := by
    rw [tileArea_tileCopies]; push_cast; rfl
  have h2' : (tileCount (tileCopies k w) (tileQ (1 / u ^ 2) (tileArea (tileCopies k w)) (k * T))
      : ℝ) ≤ 4 * (1 + 1 / u ^ 2) ^ 2 * u ^ 4 * (k * T) := by
    refine h2.trans_eq ?_
    push_cast
    field_simp
  refine ⟨h1.trans_eq (by rw [hA]), h2', h2'.trans ?_⟩
  have hη1 : 1 / u ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h4 : 4 * (1 + 1 / u ^ 2) ^ 2 ≤ 16 := by nlinarith
  have hkT : (0 : ℝ) ≤ u ^ 4 * (k * T) := by positivity
  calc 4 * (1 + 1 / u ^ 2) ^ 2 * u ^ 4 * (k * T) = 4 * (1 + 1 / u ^ 2) ^ 2 * (u ^ 4 * (k * T)) := by
        ring
    _ ≤ 16 * (u ^ 4 * (k * T)) := mul_le_mul_of_nonneg_right h4 hkT
    _ = 16 * u ^ 4 * (k * T) := by ring

end Graded.Bank
