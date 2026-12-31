import GradedSynthesis.Algo.Poly

/-!
# Growth of the bit lengths (Section 8, Eqs. (247)–(248))

The size recursions multiply by at most `4 s_j` (exponents) and `8 s_j` (exponents and widths)
per level, with `s_j = 2^{cb}` the number of colours; since `∏_j 8 s_j ≤ d²`, the sizes of all
actual blocks are polynomial in `d` (`eB_le`, `U_le`). Then every charge of the compiler is
bounded by a power of `Z = d⁵ (p + |M| + 2)` (`Pb`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator Nat

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

open Round Sec5 Depth Prog Precision Upper

/-- **Growth of a recursion** `x (i + 1) ≤ c_i (x_i + Y)`. -/
lemma growth (x c : ℕ → ℕ) (Y H : ℕ) (hc : ∀ i, 1 ≤ c i)
    (hx : ∀ i < H, x (i + 1) ≤ c i * (x i + Y)) :
    ∀ h ≤ H, x h ≤ (∏ i ∈ Finset.range h, c i) * (x 0 + h * Y)
  | 0, _ => by simp
  | h + 1, hh => by
    have ih := growth x c Y H hc hx h (by omega)
    have hP : 1 ≤ ∏ i ∈ Finset.range h, c i := Finset.one_le_prod' fun i _ => hc i
    rw [Finset.prod_range_succ]
    calc x (h + 1) ≤ c h * (x h + Y) := hx h (by omega)
      _ ≤ c h * ((∏ i ∈ Finset.range h, c i) * (x 0 + h * Y) +
            (∏ i ∈ Finset.range h, c i) * Y) := by
          gcongr
          exact Nat.le_mul_of_pos_left Y hP
      _ = (∏ i ∈ Finset.range h, c i) * c h * (x 0 + (h + 1) * Y) := by ring

section Sizes

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

lemma lin_le : 64 * (l + 1) ≤ 2 ^ l := by
  have := pow5_le hl
  calc 64 * (l + 1) ≤ (l + 1) ^ 4 * (l + 1) := by
        gcongr
        calc 64 ≤ 4096 ^ 4 := by norm_num
          _ ≤ (l + 1) ^ 4 := by gcongr; omega
    _ = (l + 1) ^ 5 := by ring
    _ ≤ 2 ^ l := this

lemma EW_le : 4 * EW l ≤ 2 ^ l := by
  have := pow5_le hl
  unfold EW
  calc 4 * (8 * (l + 1) ^ 2) = 32 * (l + 1) ^ 2 := by ring
    _ ≤ (l + 1) ^ 3 * (l + 1) ^ 2 := by
        gcongr
        calc 32 ≤ 4096 ^ 3 := by norm_num
          _ ≤ (l + 1) ^ 3 := by gcongr; omega
    _ = (l + 1) ^ 5 := by ring
    _ ≤ 2 ^ l := this

lemma prod_cb_le (a : ℕ) (ha : a ≤ 8) :
    ∏ i ∈ Finset.range (kk l + 1), (a * 2 ^ cbS l i) ≤ (2 ^ l) ^ 2 := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
    sq]
  have h1 : a ^ (kk l + 1) ≤ 2 ^ l :=
    (Nat.pow_le_pow_left ha _).trans (pow_kk_le hl)
  have h2 : 2 ^ (∑ i ∈ Finset.range (kk l + 1), cbS l i) ≤ 2 ^ l :=
    Nat.pow_le_pow_right (by norm_num) (sum_cb_le hl)
  exact Nat.mul_le_mul h1 h2

lemma eB_step {h : ℕ} (hh : h < kk l + 1) :
    eB l (h + 1) ≤ (4 * 2 ^ cbS l h) * (eB l h + 2 ^ l) := by
  have hj := jcL_le hl h
  have hE := EW_le hl
  have hL := lin_le hl
  have hX : 1 ≤ 2 ^ cbS l h := Nat.one_le_two_pow
  show 2 * EW l + (2 ^ cbS l h * (3 * (eB l h + (jcL l h + 1)) + 1) + 4) ≤ _
  set X := 2 ^ cbS l h
  set e := eB l h
  have h1 : X * (3 * (e + (jcL l h + 1)) + 1) ≤ X * (3 * e + 2 ^ l) :=
    Nat.mul_le_mul_left X (by omega)
  have h2 : 2 * EW l + 4 ≤ X * (3 * 2 ^ l) :=
    (show 2 * EW l + 4 ≤ 1 * (3 * 2 ^ l) by omega).trans (Nat.mul_le_mul_right _ hX)
  have h3 : X * (3 * e + 4 * 2 ^ l) ≤ X * (4 * e + 4 * 2 ^ l) := Nat.mul_le_mul_left X (by omega)
  calc 2 * EW l + (X * (3 * (e + (jcL l h + 1)) + 1) + 4)
      ≤ X * (3 * e + 2 ^ l) + X * (3 * 2 ^ l) := by omega
    _ = X * (3 * e + 4 * 2 ^ l) := by ring
    _ ≤ X * (4 * e + 4 * 2 ^ l) := h3
    _ = 4 * X * (e + 2 ^ l) := by ring

/-- **The exponents of the actual blocks are polynomial in `d`.** -/
lemma eB_le : eB l (kk l + 1) ≤ (2 ^ l) ^ 2 * (gridExp l + (kk l + 1) * 2 ^ l) := by
  have := growth (eB l) (fun i => 4 * 2 ^ cbS l i) (2 ^ l) (kk l + 1)
    (fun i => by have : 1 ≤ 2 ^ cbS l i := Nat.one_le_two_pow; omega)
    (fun i hi => eB_step hl hi) (kk l + 1) le_rfl
  refine this.trans ?_
  have hp := prod_cb_le hl 4 (by norm_num)
  calc (∏ i ∈ Finset.range (kk l + 1), 4 * 2 ^ cbS l i) * (eB l 0 + (kk l + 1) * 2 ^ l)
      ≤ (2 ^ l) ^ 2 * (eB l 0 + (kk l + 1) * 2 ^ l) := Nat.mul_le_mul_right _ hp
    _ = (2 ^ l) ^ 2 * (gridExp l + (kk l + 1) * 2 ^ l) := rfl

lemma U_step (E : ℕ) {h : ℕ} (hh : h < kk l + 1) :
    eB l (h + 1) + wB l E (h + 1) ≤ (8 * 2 ^ cbS l h) * ((eB l h + wB l E h) + 2 ^ l) := by
  have hj := jcL_le hl h
  have hE := EW_le hl
  have hL := lin_le hl
  have hc1 := clog_dim_le hl (h := h + 1) (by omega)
  have hc2 := clog_two_dim_le hl (h := h + 1) (by omega)
  have hX : 1 ≤ 2 ^ cbS l h := Nat.one_le_two_pow
  show 2 * EW l + (2 ^ cbS l h * (3 * (eB l h + (jcL l h + 1)) + 1) + 4) +
    (2 * EW l + (2 ^ cbS l h * (3 * max (wB l E h) (eB l h + (jcL l h + 1)) +
      3 * Nat.clog 2 (2 * (shp l).dim (h + 1)) + 17) + 11) + 4 +
      2 * Nat.clog 2 ((shp l).dim (h + 1))) ≤ _
  generalize 2 ^ cbS l h = X at hX ⊢
  generalize eB l h = e
  generalize wB l E h = w
  generalize 2 ^ l = D at hL hE ⊢
  have hm : max w (e + (jcL l h + 1)) ≤ e + w + l + 1 := max_le (by omega) (by omega)
  have h1 : X * (3 * (e + (jcL l h + 1)) + 1) ≤ X * (3 * (e + w) + 3 * l + 4) :=
    Nat.mul_le_mul_left X (by omega)
  have hm3 : 3 * max w (e + (jcL l h + 1)) ≤ 3 * (e + w + l + 1) := Nat.mul_le_mul_left 3 hm
  have h2 : X * (3 * max w (e + (jcL l h + 1)) + 3 * Nat.clog 2 (2 * (shp l).dim (h + 1)) + 17) ≤
      X * (3 * (e + w) + 6 * l + 23) := Nat.mul_le_mul_left X (by omega)
  have h3 : 4 * EW l + 2 * Nat.clog 2 ((shp l).dim (h + 1)) + 19 ≤ X * (4 * D) :=
    (show 4 * EW l + 2 * Nat.clog 2 ((shp l).dim (h + 1)) + 19 ≤ 1 * (4 * D) by omega).trans
      (Nat.mul_le_mul_right _ hX)
  have h4 : X * (6 * (e + w) + 9 * l + 27 + 4 * D) ≤ X * (8 * (e + w) + 8 * D) :=
    Nat.mul_le_mul_left X (by omega)
  calc _ ≤ X * (3 * (e + w) + 3 * l + 4) + X * (3 * (e + w) + 6 * l + 23) + X * (4 * D) := by
        omega
    _ = X * (6 * (e + w) + 9 * l + 27 + 4 * D) := by ring
    _ ≤ X * (8 * (e + w) + 8 * D) := h4
    _ = 8 * X * ((e + w) + D) := by ring

/-- **The exponents and widths of the actual blocks are polynomial in `d` and `Er`.** -/
lemma U_le (E : ℕ) : eB l (kk l + 1) + wB l E (kk l + 1) ≤
    (2 ^ l) ^ 2 * ((eB l 0 + wB l E 0) + (kk l + 1) * 2 ^ l) := by
  have := growth (fun h => eB l h + wB l E h) (fun i => 8 * 2 ^ cbS l i) (2 ^ l) (kk l + 1)
    (fun i => by have : 1 ≤ 2 ^ cbS l i := Nat.one_le_two_pow; omega)
    (fun i hi => U_step hl E hi) (kk l + 1) le_rfl
  exact this.trans (Nat.mul_le_mul_right _ (prod_cb_le hl 8 le_rfl))

lemma Et_le (E h : ℕ) : Et l E h ≤ E + 2 * (2 ^ l) ^ 2 := by
  have hE := EW_le hl
  have hk := kk_le hl
  have hL := lin_le hl
  unfold Et
  have : 2 * EW l * (kk l + 1 - h) ≤ 2 * (2 ^ l) ^ 2 := by
    rw [sq]
    calc 2 * EW l * (kk l + 1 - h) ≤ 2 * 2 ^ l * 2 ^ l :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
      _ = 2 * (2 ^ l * 2 ^ l) := by ring
  omega

lemma tgtW_le {h : ℕ} (hh : h < kk l + 1) : tgtW l h ≤ 3 * 2 ^ l := by
  have hj := jcL_le hl h
  have hE := EW_le hl
  have hL := lin_le hl
  have hc := clog_dim_le hl (h := h + 1) (by omega)
  unfold tgtW aI
  omega

lemma wT_le (E : ℕ) {h : ℕ} (hh : h < kk l + 1) : wT l E h ≤ E + 3 * (2 ^ l) ^ 2 := by
  have h1 := Et_le hl E (h + 1)
  have h2 := tgtW_le hl hh
  have h3 : 3 * 2 ^ l + 1 ≤ (2 ^ l) ^ 2 := by
    have := lin_le hl
    rw [sq]
    calc 3 * 2 ^ l + 1 ≤ 4 * 2 ^ l := by omega
      _ ≤ 2 ^ l * 2 ^ l := by gcongr; omega
  unfold wT
  omega

end Sizes

/-! ### Powers of a common bound -/

/-- `a ≤ Z^k`. -/
def Pb (Z a k : ℕ) : Prop := a ≤ Z ^ k

namespace Pb

variable {Z a b i j : ℕ}

lemma add (hZ : 2 ≤ Z) (ha : Pb Z a i) (hb : Pb Z b j) : Pb Z (a + b) (max i j + 1) := by
  have h1 : Z ^ i ≤ Z ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : Z ^ j ≤ Z ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  unfold Pb at *
  rw [pow_succ]
  calc a + b ≤ Z ^ max i j + Z ^ max i j := by omega
    _ = Z ^ max i j * 2 := by ring
    _ ≤ Z ^ max i j * Z := Nat.mul_le_mul_left _ hZ

lemma mul (ha : Pb Z a i) (hb : Pb Z b j) : Pb Z (a * b) (i + j) := by
  unfold Pb at *; rw [pow_add]; exact Nat.mul_le_mul ha hb

lemma le (h : a ≤ b) (hb : Pb Z b i) : Pb Z a i := h.trans hb

lemma mono (hZ : 1 ≤ Z) (ha : Pb Z a i) (h : i ≤ j) : Pb Z a j :=
  ha.trans (Nat.pow_le_pow_right hZ h)

lemma pow (ha : Pb Z a i) (n : ℕ) : Pb Z (a ^ n) (i * n) := by
  unfold Pb at *; rw [pow_mul]; exact Nat.pow_le_pow_left ha n

lemma cQ (hZ : 2 ≤ Z) (ha : Pb Z a i) : Pb Z (Psd.cQ a) (3 * i + 7) := by
  unfold Pb Psd.cQ at *
  have h1 : 1 ≤ Z ^ i := Nat.one_le_pow _ _ (by omega)
  have h7 : 128 ≤ Z ^ 7 := by
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ Z ^ 7 := Nat.pow_le_pow_left hZ 7
  calc 16 * (a + 1) ^ 3 ≤ 16 * (2 * Z ^ i) ^ 3 := by gcongr; omega
    _ = 128 * Z ^ (3 * i) := by ring
    _ ≤ Z ^ 7 * Z ^ (3 * i) := Nat.mul_le_mul_right _ h7
    _ = Z ^ (3 * i + 7) := by ring

lemma sig {n M H : ℕ} (hZ : 2 ≤ Z) (hn : Pb Z n i) (hM : M ≤ 2 ^ H) (hH : Pb Z H j) :
    Pb Z (Psd.sig n M) (2 * i + j + 3) := by
  have hs : Nat.size (n ! * (max M 1) ^ n) ≤ n * n + H * n + 1 := by
    rw [Nat.size_le]
    have h1 : n ! ≤ 2 ^ (n * n) := by
      calc n ! ≤ n ^ n := Nat.factorial_le_pow n
        _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
        _ = 2 ^ (n * n) := by rw [← pow_mul]
    have h2 : (max M 1) ^ n ≤ 2 ^ (H * n) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (max_le hM Nat.one_le_two_pow) n
    calc n ! * (max M 1) ^ n ≤ 2 ^ (n * n) * 2 ^ (H * n) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (n * n + H * n) := by rw [← pow_add]
      _ < 2 ^ (n * n + H * n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold Pb at *
  have hZ1 : 1 ≤ Z := by omega
  have e1 : n * n ≤ Z ^ (2 * i + j) := by
    calc n * n ≤ Z ^ i * Z ^ i := Nat.mul_le_mul hn hn
      _ = Z ^ (2 * i) := by ring
      _ ≤ Z ^ (2 * i + j) := Nat.pow_le_pow_right hZ1 (by omega)
  have e2 : H * n ≤ Z ^ (2 * i + j) := by
    calc H * n ≤ Z ^ j * Z ^ i := Nat.mul_le_mul hH hn
      _ = Z ^ (i + j) := by ring
      _ ≤ Z ^ (2 * i + j) := Nat.pow_le_pow_right hZ1 (by omega)
  have e3 : 1 ≤ Z ^ (2 * i + j) := Nat.one_le_pow _ _ (by omega)
  have h8 : 8 ≤ Z ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ Z ^ 3 := Nat.pow_le_pow_left hZ 3
  unfold Psd.sig
  calc 2 * Nat.size (n ! * (max M 1) ^ n) ≤ 2 * (n * n + H * n + 1) := by omega
    _ ≤ 8 * Z ^ (2 * i + j) := by omega
    _ ≤ Z ^ 3 * Z ^ (2 * i + j) := Nat.mul_le_mul_right _ h8
    _ = Z ^ (2 * i + j + 3) := by ring

end Pb

/-- The entries of the integer test matrix are at most `2^H`. -/
lemma hint_le {n e w num den a b : ℕ} (ha : num ≤ 2 ^ a) (hb : den ≤ 2 ^ b) :
    hintBound n e w num den ≤ 2 ^ (a + b + 2 * e + 2 * w + n + 2) := by
  unfold hintBound
  have hn : 2 * n ≤ 2 ^ (n + 1) := by rw [pow_succ]; have := @Nat.lt_two_pow_self n; omega
  have h1 : num * 4 ^ e ≤ 2 ^ (a + b + 2 * e + 2 * w + n + 1) := by
    calc num * 4 ^ e ≤ 2 ^ a * 2 ^ (2 * e) := by
          rw [pow_mul]; exact Nat.mul_le_mul ha (le_of_eq (by norm_num))
      _ = 2 ^ (a + 2 * e) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : den * (2 * n) * 4 ^ w ≤ 2 ^ (a + b + 2 * e + 2 * w + n + 1) := by
    calc den * (2 * n) * 4 ^ w ≤ 2 ^ b * 2 ^ (n + 1) * 2 ^ (2 * w) := by
          rw [pow_mul]; exact Nat.mul_le_mul (Nat.mul_le_mul hb hn) (le_of_eq (by norm_num))
      _ = 2 ^ (b + (n + 1) + 2 * w) := by rw [← pow_add, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc _ ≤ 2 ^ (a + b + 2 * e + 2 * w + n + 1) + 2 ^ (a + b + 2 * e + 2 * w + n + 1) :=
        Nat.add_le_add h1 h2
    _ = 2 ^ (a + b + 2 * e + 2 * w + n + 2) := by rw [pow_succ 2 (a + b + 2 * e + 2 * w + n + 1)]; ring

/-- The search bound: two draws of cost at most `X` per node. -/
lemma searchB_le (l : ℕ) (r : ℕ → ℕ) (T : ℕ → ℝ) (X : ℝ) (H : ℕ)
    (hX : ∀ h < H, 2 * (r h : ℝ) + T h ≤ X) :
    ∀ h ≤ H, searchB l r T h ≤ 2 * (nodes l h : ℝ) * X
  | 0, _ => by simp [searchB, nodes]
  | h + 1, hh => by
    have ih := searchB_le l r T X H hX h (by omega)
    have h1 := hX h (by omega)
    simp only [searchB, nodes]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) ((shp l).R h * (shp l).R h)]

end Algo

end Graded
