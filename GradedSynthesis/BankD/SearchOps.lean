import GradedSynthesis.BankD.Search
import GradedSynthesis.BankD.Ops

/-!
# The operations of the bank search

The search `searchBank q M h` is the first success of `bankD` over the list `candL q M h` of
parameters `(R, d, T)`, in the order in which they are tried (`searchBank_eq_find`). Counting one
step and the operations of `bankD` (`bankOps`) for every candidate bounds its work, as the search
stops at the first success:

* `searchOps q M h`: the operations of all candidates;
* `searchOps_le`: at most `(⌈√n⌉ + 1) D (D q² + 1) (300 X⁶ (D + 1)² + 1)` with `n = M h`,
  `D = ⌊log₂ n⌋ + 1` and `X = (2q + 1)^D + 2⌈√n⌉ + n + 1`;
* `searchOps_poly`: **a polynomial bound**, `searchOps q M h ≤ C_q (n + 1)^{6c + 11}` with
  `c = ⌈log₂(2q + 1)⌉` and `C_q = 4 (q² + 1)(1200 (2q + 5)^6 + 1)`.
-/

namespace Graded

namespace BankD

/-- The parameters `(R, d, T)` of the search, in the order in which they are tried. -/
def candL (q M h : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (ceilSqrt (M * h) + 1)).flatMap fun i =>
    (List.range (Nat.log 2 (M * h) + 1)).flatMap fun j =>
      (List.range ((j + 1) * q ^ 2 + 1)).map fun t => (ceilSqrt (M * h) + i, j + 1, t)

lemma findSome?_map_option {α β γ : Type*} (l : List α) (f : α → Option β) (g : β → γ) :
    (l.findSome? f).map g = l.findSome? (fun a => (f a).map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.findSome?_cons]
    cases f a <;> simp [ih]

lemma findSome?_flatMap' {α β γ : Type*} (l : List α) (f : α → List β) (g : β → Option γ) :
    (l.flatMap f).findSome? g = l.findSome? (fun a => (f a).findSome? g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.findSome?_append, ih, List.findSome?_cons]
    cases (f a).findSome? g <;> rfl

/-- **The search is the first success over the candidates.** -/
theorem searchBank_eq_find (q M h : ℕ) :
    searchBank q M h = (candL q M h).findSome? (fun c =>
      (bankD q c.2.1 (c.2.2 : ℤ) c.1 M h).map fun m => (⟨c.1, m⟩ : Σ R, Fin M → Fin h → Fin R × Fin R)) := by
  unfold searchBank firstR atR firstNat candL
  rw [findSome?_flatMap']
  congr 1
  funext i
  rw [findSome?_flatMap', findSome?_map_option]
  congr 1
  funext j
  rw [List.findSome?_map, findSome?_map_option]
  rfl

/-- **The operations of the search**: one step and the operations of `bankD` per candidate. -/
def searchOps (q M h : ℕ) : ℕ :=
  ((candL q M h).map fun c => bankOps q c.2.1 (c.2.2 : ℤ) c.1 M h + 1).sum

lemma length_candL (q M h : ℕ) :
    (candL q M h).length ≤ (ceilSqrt (M * h) + 1) * (Nat.log 2 (M * h) + 1) *
      ((Nat.log 2 (M * h) + 1) * q ^ 2 + 1) := by
  unfold candL
  rw [List.length_flatMap]
  have h1 : ∀ i ∈ List.range (ceilSqrt (M * h) + 1),
      ((List.range (Nat.log 2 (M * h) + 1)).flatMap fun j =>
        (List.range ((j + 1) * q ^ 2 + 1)).map fun t => (ceilSqrt (M * h) + i, j + 1, t)).length ≤
      (Nat.log 2 (M * h) + 1) * ((Nat.log 2 (M * h) + 1) * q ^ 2 + 1) := by
    intro i _
    rw [List.length_flatMap]
    calc ((List.range (Nat.log 2 (M * h) + 1)).map fun j =>
          ((List.range ((j + 1) * q ^ 2 + 1)).map fun t => (ceilSqrt (M * h) + i, j + 1, t)).length).sum
        ≤ ((List.range (Nat.log 2 (M * h) + 1)).map fun _ =>
            (Nat.log 2 (M * h) + 1) * q ^ 2 + 1).sum := by
          apply List.sum_le_sum
          intro j hj
          simp only [List.length_map, List.length_range]
          have := List.mem_range.mp hj
          have : (j + 1) * q ^ 2 ≤ (Nat.log 2 (M * h) + 1) * q ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      _ = (Nat.log 2 (M * h) + 1) * ((Nat.log 2 (M * h) + 1) * q ^ 2 + 1) := by
          simp [List.sum_replicate]
  calc ((List.range (ceilSqrt (M * h) + 1)).map fun i => _).sum
      ≤ ((List.range (ceilSqrt (M * h) + 1)).map fun _ =>
          (Nat.log 2 (M * h) + 1) * ((Nat.log 2 (M * h) + 1) * q ^ 2 + 1)).sum :=
        List.sum_le_sum fun i hi => h1 i hi
    _ = _ := by simp [List.sum_replicate]; ring

/-- **The operations of the search, bounded.** -/
theorem searchOps_le (q M h : ℕ) :
    searchOps q M h ≤ (ceilSqrt (M * h) + 1) * (Nat.log 2 (M * h) + 1) *
      ((Nat.log 2 (M * h) + 1) * q ^ 2 + 1) *
      (300 * ((2 * q + 1) ^ (Nat.log 2 (M * h) + 1) + 2 * ceilSqrt (M * h) + M * h + 1) ^ 6 *
        (Nat.log 2 (M * h) + 2) ^ 2 + 1) := by
  set D := Nat.log 2 (M * h) + 1
  set B := 300 * ((2 * q + 1) ^ D + 2 * ceilSqrt (M * h) + M * h + 1) ^ 6 * (D + 1) ^ 2 + 1
  have hterm : ∀ c ∈ candL q M h, bankOps q c.2.1 (c.2.2 : ℤ) c.1 M h + 1 ≤ B := by
    intro c hc
    simp only [candL, List.mem_flatMap, List.mem_range, List.mem_map] at hc
    obtain ⟨i, hi, j, hj, t, -, rfl⟩ := hc
    dsimp only
    refine Nat.succ_le_succ ((bankOps_le _ _ _ _ _ _).trans ?_)
    apply Nat.mul_le_mul
    · apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      have : (2 * q + 1) ^ (j + 1) ≤ (2 * q + 1) ^ D := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · exact Nat.pow_le_pow_left (by omega) 2
  calc searchOps q M h ≤ ((candL q M h).map fun _ => B).sum :=
        List.sum_le_sum fun c hc => hterm c hc
    _ = (candL q M h).length * B := by simp [List.sum_replicate]
    _ ≤ (ceilSqrt (M * h) + 1) * D * (D * q ^ 2 + 1) * B :=
        Nat.mul_le_mul_right _ (length_candL q M h)

lemma ceilSqrt_le_succ (n : ℕ) : ceilSqrt n ≤ n + 1 := by
  unfold ceilSqrt
  have := Nat.sqrt_le_self n
  split_ifs <;> omega

lemma log_le_self_succ (n : ℕ) : Nat.log 2 n + 1 ≤ n + 1 := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  · have := Nat.log_lt_self 2 hpos.ne'; omega

/-- `(2q + 1)^{⌊log₂ n⌋} ≤ (n + 1)^c` with `c = ⌈log₂(2q + 1)⌉`. -/
lemma pow_log_le (q n : ℕ) : (2 * q + 1) ^ Nat.log 2 n ≤ (n + 1) ^ Nat.clog 2 (2 * q + 1) := by
  have h1 : 2 * q + 1 ≤ 2 ^ Nat.clog 2 (2 * q + 1) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Nat.log 2 n ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · exact (Nat.pow_log_le_self 2 hpos.ne').trans (Nat.le_succ n)
  calc (2 * q + 1) ^ Nat.log 2 n ≤ (2 ^ Nat.clog 2 (2 * q + 1)) ^ Nat.log 2 n :=
        Nat.pow_le_pow_left h1 _
    _ = (2 ^ Nat.log 2 n) ^ Nat.clog 2 (2 * q + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (n + 1) ^ Nat.clog 2 (2 * q + 1) := Nat.pow_le_pow_left h2 _

/-- `X ≤ (2q + 5)(n + 1)^{c + 1}` for the size parameter `X` of the bound of `searchOps_le`. -/
lemma sizeX_le (q n : ℕ) :
    (2 * q + 1) ^ (Nat.log 2 n + 1) + 2 * ceilSqrt n + n + 1 ≤
      (2 * q + 5) * (n + 1) ^ (Nat.clog 2 (2 * q + 1) + 1) := by
  set c := Nat.clog 2 (2 * q + 1)
  have hs : ceilSqrt n ≤ n + 1 := ceilSqrt_le_succ n
  have h1 : (2 * q + 1) ^ (Nat.log 2 n + 1) ≤ (2 * q + 1) * (n + 1) ^ c := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (pow_log_le q n)
  have h2 : (n + 1) ^ c ≤ (n + 1) ^ (c + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : n + 1 ≤ (n + 1) ^ (c + 1) := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ (c + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : (2 * q + 1) * (n + 1) ^ c ≤ (2 * q + 1) * (n + 1) ^ (c + 1) := Nat.mul_le_mul_left _ h2
  have e : (2 * q + 5) * (n + 1) ^ (c + 1) =
      (2 * q + 1) * (n + 1) ^ (c + 1) + 4 * (n + 1) ^ (c + 1) := by ring
  rw [e]
  omega

/-- **The bank search takes polynomially many operations**: `searchOps q M h ≤ C_q (M h + 1)^K`
with `K = 6 ⌈log₂(2q + 1)⌉ + 11`. -/
theorem searchOps_poly (q M h : ℕ) :
    searchOps q M h ≤ 4 * (q ^ 2 + 1) * (1200 * (2 * q + 5) ^ 6 + 1) *
      (M * h + 1) ^ (6 * Nat.clog 2 (2 * q + 1) + 11) := by
  have key : ∀ n : ℕ, (ceilSqrt n + 1) * (Nat.log 2 n + 1) * ((Nat.log 2 n + 1) * q ^ 2 + 1) *
      (300 * ((2 * q + 1) ^ (Nat.log 2 n + 1) + 2 * ceilSqrt n + n + 1) ^ 6 *
        (Nat.log 2 n + 2) ^ 2 + 1) ≤ 4 * (q ^ 2 + 1) * (1200 * (2 * q + 5) ^ 6 + 1) *
      (n + 1) ^ (6 * Nat.clog 2 (2 * q + 1) + 11) := by
    intro n
    generalize hc : Nat.clog 2 (2 * q + 1) = c
    have hX := sizeX_le q n
    rw [hc] at hX
    generalize hX' : (2 * q + 1) ^ (Nat.log 2 n + 1) + 2 * ceilSqrt n + n + 1 = X at hX
    have hD : Nat.log 2 n + 1 ≤ n + 1 := log_le_self_succ n
    have hs : ceilSqrt n ≤ n + 1 := ceilSqrt_le_succ n
    generalize hL : Nat.log 2 n = L at hD
    generalize hS : ceilSqrt n = S at hs
    generalize hN : n + 1 = N at hD hs hX
    have hN1 : 1 ≤ N := by omega
    generalize hP : N ^ (c + 1) = P at hX
    have hX6 : X ^ 6 ≤ (2 * q + 5) ^ 6 * P ^ 6 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hX 6
    have hP6 : P ^ 6 = N ^ (6 * c + 6) := by rw [← hP, ← pow_mul]; ring_nf
    have hLL : (L + 2) ^ 2 ≤ 4 * N ^ 2 := by
      have : L + 2 ≤ 2 * N := by omega
      calc (L + 2) ^ 2 ≤ (2 * N) ^ 2 := Nat.pow_le_pow_left this 2
        _ = 4 * N ^ 2 := by ring
    have hB : 300 * X ^ 6 * (L + 2) ^ 2 + 1 ≤ (1200 * (2 * q + 5) ^ 6 + 1) * N ^ (6 * c + 8) := by
      have h1 : N ^ (6 * c + 8) = N ^ (6 * c + 6) * N ^ 2 := by rw [← pow_add]
      have h2 : 1 ≤ N ^ (6 * c + 8) := Nat.one_le_pow _ _ hN1
      have h3 : 300 * X ^ 6 * (L + 2) ^ 2 ≤ 1200 * (2 * q + 5) ^ 6 * N ^ (6 * c + 8) := by
        calc 300 * X ^ 6 * (L + 2) ^ 2 ≤ 300 * ((2 * q + 5) ^ 6 * P ^ 6) * (4 * N ^ 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hX6) hLL
          _ = 1200 * (2 * q + 5) ^ 6 * (P ^ 6 * N ^ 2) := by ring
          _ = 1200 * (2 * q + 5) ^ 6 * N ^ (6 * c + 8) := by rw [hP6, h1]
      calc 300 * X ^ 6 * (L + 2) ^ 2 + 1 ≤ 1200 * (2 * q + 5) ^ 6 * N ^ (6 * c + 8) + N ^ (6 * c + 8) :=
            Nat.add_le_add h3 h2
        _ = (1200 * (2 * q + 5) ^ 6 + 1) * N ^ (6 * c + 8) := by ring
    have hLen : (S + 1) * (L + 1) * ((L + 1) * q ^ 2 + 1) ≤ 4 * (q ^ 2 + 1) * N ^ 3 := by
      have h1 : S + 1 ≤ 2 * N := by omega
      have h2 : (L + 1) * q ^ 2 + 1 ≤ (q ^ 2 + 1) * N := by
        have : (L + 1) * q ^ 2 ≤ N * q ^ 2 := Nat.mul_le_mul_right _ hD
        nlinarith
      calc (S + 1) * (L + 1) * ((L + 1) * q ^ 2 + 1) ≤ (2 * N) * N * ((q ^ 2 + 1) * N) :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 hD) h2
        _ = 2 * (q ^ 2 + 1) * N ^ 3 := by ring
        _ ≤ 4 * (q ^ 2 + 1) * N ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    have hpow : N ^ 3 * N ^ (6 * c + 8) = N ^ (6 * c + 11) := by rw [← pow_add]; congr 1; omega
    calc (S + 1) * (L + 1) * ((L + 1) * q ^ 2 + 1) * (300 * X ^ 6 * (L + 2) ^ 2 + 1)
        ≤ (4 * (q ^ 2 + 1) * N ^ 3) * ((1200 * (2 * q + 5) ^ 6 + 1) * N ^ (6 * c + 8)) :=
          Nat.mul_le_mul hLen hB
      _ = 4 * (q ^ 2 + 1) * (1200 * (2 * q + 5) ^ 6 + 1) * (N ^ 3 * N ^ (6 * c + 8)) := by ring
      _ = 4 * (q ^ 2 + 1) * (1200 * (2 * q + 5) ^ 6 + 1) * N ^ (6 * c + 11) := by rw [hpow]
  exact (searchOps_le q M h).trans (key (M * h))

end BankD

end Graded
