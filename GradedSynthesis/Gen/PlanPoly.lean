import GradedSynthesis.Gen.PlanSetup

/-!
# The computation of the public data is polynomial in `2^l` (Theorem 2.2)

With the size parameter `Z = Zpl q₀ K₀ l` and `w = cB Z + 1`, every number of the bound
`setupB q₀ l Z w` of the computation of the public data (`planC_cost_le`) is at most a power of
`PB q₀ K₀ l = 2^{20} (q₀ + K₀ + 2) 2^l`. Hence, for `l ≥ 4095` (**`planC_cost_poly`**),

  `cost (planC q₀ K₀ l) ≤ (2^{20} (q₀ + K₀ + 2))^{kP q₀} · (2^l)^{kP q₀}`,

with `kP q₀ = 9 sKq q₀ + 20` and `sKq q₀ = 6 ⌈log₂ (2 q₀ + 1)⌉ + 11` the exponent of the bank
search of Lemma 6.2 (`BankD.searchOps_poly`); `q₀`, `K₀` are the constants of Lemma 6.2. One read
of the public data at a height `h ≤ top` costs at most `cAt l Z ≤ PB q₀ K₀ l ^ 7`
(`cAt_poly`).
-/

namespace Graded

namespace Gen

namespace Plan

open Exec Depth Level.Pub

/-- The base `2^{20} (q₀ + K₀ + 2) 2^l` of the polynomial bounds. -/
def PB (q₀ K₀ l : ℕ) : ℕ := 2 ^ 20 * (q₀ + K₀ + 2) * 2 ^ l

/-- **The exponent of the polynomial bound** on the computation of the public data:
`9 sKq q₀ + 20`. -/
def kP (q₀ : ℕ) : ℕ := 9 * sKq q₀ + 20

lemma pow_mono_of {B a b : ℕ} (hB : 1 ≤ B) (h : a ≤ b) : B ^ a ≤ B ^ b :=
  Nat.pow_le_pow_right hB h

lemma two_pow_le_pow_succ {B e : ℕ} (hB : 2 ≤ B) {a b : ℕ} (ha : a ≤ B ^ e) (hb : b ≤ B ^ e) :
    a + b ≤ B ^ (e + 1) := by
  rw [pow_succ]
  nlinarith

lemma le_pow_succ_of {B e c a : ℕ} (hc : c ≤ B) (ha : a ≤ B ^ e) : c * a ≤ B ^ (e + 1) := by
  rw [pow_succ, mul_comm (B ^ e)]
  exact Nat.mul_le_mul hc ha

lemma sKq_ge (q : ℕ) : 11 ≤ sKq q := by unfold sKq; omega

section Poly

variable {q₀ K₀ l : ℕ}

lemma PB_ge_cx : 2 ^ 20 * 2 ^ l ≤ PB q₀ K₀ l := by
  unfold PB
  have : 1 ≤ q₀ + K₀ + 2 := by omega
  calc 2 ^ 20 * 2 ^ l = 2 ^ 20 * 1 * 2 ^ l := by ring
    _ ≤ 2 ^ 20 * (q₀ + K₀ + 2) * 2 ^ l := by gcongr

lemma PB_ge_x : 2 ^ l ≤ PB q₀ K₀ l := by
  have := PB_ge_cx (q₀ := q₀) (K₀ := K₀) (l := l)
  omega

lemma PB_ge : 2 ^ 20 ≤ PB q₀ K₀ l := by
  have := PB_ge_cx (q₀ := q₀) (K₀ := K₀) (l := l)
  have : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  nlinarith

lemma PB_ge_Q : 2 ^ 20 * (q₀ + K₀ + 2) ≤ PB q₀ K₀ l := by
  unfold PB
  exact Nat.le_mul_of_pos_right _ Nat.one_le_two_pow

/-- Linear numbers in `l` are below the base. -/
lemma lin_le_PB {a b : ℕ} (hab : a + b ≤ 2 ^ 20) : a * l + b ≤ PB q₀ K₀ l := by
  have h1 : l ≤ 2 ^ l := self_le_two_pow l
  have h2 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have h3 := PB_ge_cx (q₀ := q₀) (K₀ := K₀) (l := l)
  have h4 : a * l ≤ a * 2 ^ l := Nat.mul_le_mul_left _ h1
  have h5 : b ≤ b * 2 ^ l := Nat.le_mul_of_pos_right _ h2
  have h6 : (a + b) * 2 ^ l ≤ 2 ^ 20 * 2 ^ l := Nat.mul_le_mul_right _ hab
  rw [Nat.add_mul] at h6
  omega

/-- **The size parameter is below `PB²`.** -/
lemma Zpl_le_PB : Zpl q₀ K₀ l ≤ PB q₀ K₀ l ^ 2 := by
  have hx : l ≤ 2 ^ l := self_le_two_pow l
  have hx1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hy1 : 2 ^ l ≤ (q₀ + K₀ + 2) * 2 ^ l := Nat.le_mul_of_pos_left _ (by omega)
  have hq : q₀ + K₀ + 2 ≤ (q₀ + K₀ + 2) * 2 ^ l := Nat.le_mul_of_pos_right _ hx1
  have h1 : q₀ * l ≤ (q₀ + K₀ + 2) * 2 ^ l * ((q₀ + K₀ + 2) * 2 ^ l) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : l * l ≤ (q₀ + K₀ + 2) * 2 ^ l * ((q₀ + K₀ + 2) * 2 ^ l) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : (q₀ + K₀ + 2) * 2 ^ l ≤ (q₀ + K₀ + 2) * 2 ^ l * ((q₀ + K₀ + 2) * 2 ^ l) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have e : PB q₀ K₀ l ^ 2 = 2 ^ 40 * ((q₀ + K₀ + 2) * 2 ^ l * ((q₀ + K₀ + 2) * 2 ^ l)) := by
    unfold PB; ring
  rw [e]
  unfold Zpl Zp
  omega

section Base

variable (hB : 2 ^ 20 ≤ PB q₀ K₀ l)
include hB

lemma cB_le_PB {Z : ℕ} (hZ : Z ≤ PB q₀ K₀ l ^ 2) : cB Z ≤ PB q₀ K₀ l ^ 5 := by
  unfold cB
  have h0 : 1 ≤ PB q₀ K₀ l ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 * Z + 1 ≤ 3 * PB q₀ K₀ l ^ 2 := by omega
  calc 4 * (2 * Z + 1) ^ 2 ≤ 4 * (3 * PB q₀ K₀ l ^ 2) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
    _ = 36 * PB q₀ K₀ l ^ 4 := by ring
    _ ≤ PB q₀ K₀ l * PB q₀ K₀ l ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = PB q₀ K₀ l ^ 5 := by ring

lemma succ_le_PB_pow {a e : ℕ} (ha : a ≤ PB q₀ K₀ l ^ e) : a + 1 ≤ PB q₀ K₀ l ^ (e + 1) := by
  have h1 : 1 ≤ PB q₀ K₀ l ^ e := Nat.one_le_pow _ _ (by omega)
  exact two_pow_le_pow_succ (by omega) ha h1

lemma U_le_PB {Z : ℕ} (hl1 : l + 1 ≤ PB q₀ K₀ l) (hZ : Z ≤ PB q₀ K₀ l ^ 2) :
    U l Z ≤ PB q₀ K₀ l ^ 11 := by
  have c1 := cB_le_PB hB hZ
  have p1 : (l + 1) ^ 5 ≤ PB q₀ K₀ l ^ 5 := Nat.pow_le_pow_left hl1 5
  have p2 : Z ≤ PB q₀ K₀ l ^ 5 := le_trans hZ (pow_mono_of (by omega) (by norm_num))
  have p3 : (l + 1) ^ 5 + Z ≤ PB q₀ K₀ l ^ 6 := two_pow_le_pow_succ (by omega) p1 p2
  unfold U
  calc ((l + 1) ^ 5 + Z) * cB Z ≤ PB q₀ K₀ l ^ 6 * PB q₀ K₀ l ^ 5 := Nat.mul_le_mul p3 c1
    _ = PB q₀ K₀ l ^ 11 := by rw [← pow_add]

lemma NL_le_PB : NL l ≤ PB q₀ K₀ l ^ 8 := by
  have hx := PB_ge_x (q₀ := q₀) (K₀ := K₀) (l := l)
  have e : NL l = 2 ^ 12 * (2 ^ l) ^ 7 := by
    unfold NL
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [e]
  calc 2 ^ 12 * (2 ^ l) ^ 7 ≤ PB q₀ K₀ l * PB q₀ K₀ l ^ 7 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hx 7)
    _ = PB q₀ K₀ l ^ 8 := by ring

lemma sCq_le_PB : sCq q₀ ≤ PB q₀ K₀ l ^ 10 := by
  have hQ := PB_ge_Q (q₀ := q₀) (K₀ := K₀) (l := l)
  have h1 : q₀ + 1 ≤ PB q₀ K₀ l := by nlinarith
  have h2 : 2 * q₀ + 5 ≤ PB q₀ K₀ l := by nlinarith
  have p1 : q₀ ^ 2 + 1 ≤ PB q₀ K₀ l ^ 2 :=
    le_trans (by nlinarith) (Nat.pow_le_pow_left h1 2)
  have p2 : (2 * q₀ + 5) ^ 6 ≤ PB q₀ K₀ l ^ 6 := Nat.pow_le_pow_left h2 6
  have p3 : 1200 * (2 * q₀ + 5) ^ 6 + 1 ≤ PB q₀ K₀ l ^ 7 := by
    have a1 : 1200 * (2 * q₀ + 5) ^ 6 ≤ 1200 * PB q₀ K₀ l ^ 6 := Nat.mul_le_mul_left _ p2
    have a2 : 1 ≤ PB q₀ K₀ l ^ 6 := Nat.one_le_pow _ _ (by omega)
    have a3 : 1201 * PB q₀ K₀ l ^ 6 ≤ PB q₀ K₀ l * PB q₀ K₀ l ^ 6 :=
      Nat.mul_le_mul_right _ (by omega)
    have a4 : PB q₀ K₀ l * PB q₀ K₀ l ^ 6 = PB q₀ K₀ l ^ 7 := by ring
    omega
  unfold sCq
  calc 4 * (q₀ ^ 2 + 1) * (1200 * (2 * q₀ + 5) ^ 6 + 1)
      ≤ PB q₀ K₀ l * PB q₀ K₀ l ^ 2 * PB q₀ K₀ l ^ 7 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) p1) p3
    _ = PB q₀ K₀ l ^ 10 := by ring

lemma NL_pow_le_PB : (NL l + 1) ^ sKq q₀ ≤ PB q₀ K₀ l ^ (9 * sKq q₀) := by
  have h := succ_le_PB_pow hB (NL_le_PB hB)
  calc (NL l + 1) ^ sKq q₀ ≤ (PB q₀ K₀ l ^ 9) ^ sKq q₀ := Nat.pow_le_pow_left h _
    _ = PB q₀ K₀ l ^ (9 * sKq q₀) := by rw [← pow_mul]

/-- **The bound on the cost of one supply is a power of the base.** -/
lemma spB_le_PB {Z w : ℕ} (hl1 : 2004 * l + 1006 ≤ PB q₀ K₀ l) (hZ : Z ≤ PB q₀ K₀ l ^ 2)
    (hw : w ≤ PB q₀ K₀ l ^ 6) : spB q₀ l Z w ≤ PB q₀ K₀ l ^ (9 * sKq q₀ + 17) := by
  have hB1 : 1 ≤ PB q₀ K₀ l := by omega
  have hk := sKq_ge q₀
  have hl2 : l + 1 ≤ PB q₀ K₀ l := by omega
  have cU := U_le_PB hB hl2 hZ
  have cC := cB_le_PB hB hZ
  have cN' := NL_le_PB (q₀ := q₀) (K₀ := K₀) hB
  have cS := sCq_le_PB (q₀ := q₀) (K₀ := K₀) hB
  have cP := NL_pow_le_PB (q₀ := q₀) (K₀ := K₀) hB
  set B := PB q₀ K₀ l with hBdef
  set E := 9 * sKq q₀ + 16 with hE
  -- the four terms
  have t1 : 400 * U l Z ≤ B ^ E := by
    have := le_pow_succ_of (show 400 ≤ B by omega) cU
    exact le_trans this (pow_mono_of hB1 (by omega))
  have t2 : (2004 * l + 1006) * cB Z ≤ B ^ E := by
    have := le_pow_succ_of hl1 cC
    exact le_trans this (pow_mono_of hB1 (by omega))
  have t3 : sCq q₀ * (NL l + 1) ^ sKq q₀ * w ≤ B ^ E := by
    calc sCq q₀ * (NL l + 1) ^ sKq q₀ * w ≤ B ^ 10 * B ^ (9 * sKq q₀) * B ^ 6 :=
          Nat.mul_le_mul (Nat.mul_le_mul cS cP) hw
      _ = B ^ E := by rw [← pow_add, ← pow_add, hE]; congr 1; ring
  have t4 : ((NL l + 2) * (6 * NL l + 9) + 3 * (NL l + Z + 6) + 24 * (NL l + 1) + 20 * NL l +
      8 * l + 30) * w ≤ B ^ E := by
    have b1 : NL l + 2 ≤ B ^ 9 := by
      have := le_pow_succ_of (show 3 ≤ B by omega) cN'
      have : 1 ≤ B ^ 8 := Nat.one_le_pow _ _ hB1
      nlinarith
    have b2 : 6 * NL l + 9 ≤ B ^ 9 := by
      have := le_pow_succ_of (show 15 ≤ B by omega) cN'
      have : 1 ≤ B ^ 8 := Nat.one_le_pow _ _ hB1
      nlinarith
    have b3 : (NL l + 2) * (6 * NL l + 9) ≤ B ^ 18 := by
      calc (NL l + 2) * (6 * NL l + 9) ≤ B ^ 9 * B ^ 9 := Nat.mul_le_mul b1 b2
        _ = B ^ 18 := by rw [← pow_add]
    have b4 : 3 * (NL l + Z + 6) + 24 * (NL l + 1) + 20 * NL l + 8 * l + 30 ≤ B ^ 18 := by
      have z1 : Z ≤ B ^ 8 := le_trans hZ (pow_mono_of hB1 (by norm_num))
      have z2 : 2 ≤ B ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) B)
      have z3 : l ≤ B ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) B)
      have z4 : 100 * B ^ 8 ≤ B ^ 9 := by
        have := le_pow_succ_of (show 100 ≤ B by omega) (le_refl (B ^ 8))
        exact this
      have z5 : B ^ 9 ≤ B ^ 18 := pow_mono_of hB1 (by norm_num)
      omega
    have b5' : (NL l + 2) * (6 * NL l + 9) + (3 * (NL l + Z + 6) + 24 * (NL l + 1) + 20 * NL l +
        8 * l + 30) ≤ B ^ 19 := two_pow_le_pow_succ (show 2 ≤ B by omega) b3 b4
    have b5 : (NL l + 2) * (6 * NL l + 9) + 3 * (NL l + Z + 6) + 24 * (NL l + 1) + 20 * NL l +
        8 * l + 30 ≤ B ^ 19 := by omega
    calc ((NL l + 2) * (6 * NL l + 9) + 3 * (NL l + Z + 6) + 24 * (NL l + 1) + 20 * NL l +
        8 * l + 30) * w ≤ B ^ 19 * B ^ 6 := Nat.mul_le_mul b5 hw
      _ = B ^ 25 := by rw [← pow_add]
      _ ≤ B ^ E := pow_mono_of hB1 (by omega)
  unfold spB
  have e : 9 * sKq q₀ + 17 = E + 1 := by omega
  rw [e]
  have s6 : 400 * U l Z + (2004 * l + 1006) * cB Z + sCq q₀ * (NL l + 1) ^ sKq q₀ * w +
      ((NL l + 2) * (6 * NL l + 9) + 3 * (NL l + Z + 6) + 24 * (NL l + 1) + 20 * NL l +
        8 * l + 30) * w ≤ 4 * B ^ E := by omega
  calc _ ≤ 4 * B ^ E := s6
    _ ≤ B * B ^ E := Nat.mul_le_mul_right _ (by omega)
    _ = B ^ (E + 1) := by ring

lemma trB_le_PB {Z : ℕ} (hl1 : 7 * l + 16 ≤ PB q₀ K₀ l) (hZ : Z ≤ PB q₀ K₀ l ^ 2) :
    trB l Z ≤ PB q₀ K₀ l ^ 16 := by
  have hB1 : 1 ≤ PB q₀ K₀ l := by omega
  have cC := cB_le_PB hB hZ
  have cN' := NL_le_PB (q₀ := q₀) (K₀ := K₀) hB
  have b1 : 3 * NL l + 2 ≤ PB q₀ K₀ l ^ 9 := by
    have := le_pow_succ_of (show 5 ≤ PB q₀ K₀ l by omega) cN'
    have : 1 ≤ PB q₀ K₀ l ^ 8 := Nat.one_le_pow _ _ hB1
    nlinarith
  have b2 : 2 * cB Z + 2 ≤ PB q₀ K₀ l ^ 6 := by
    have := le_pow_succ_of (show 4 ≤ PB q₀ K₀ l by omega) cC
    have : 1 ≤ PB q₀ K₀ l ^ 5 := Nat.one_le_pow _ _ hB1
    nlinarith
  unfold trB
  calc (3 * NL l + 2) * ((7 * l + 16) * (2 * cB Z + 2))
      ≤ PB q₀ K₀ l ^ 9 * (PB q₀ K₀ l * PB q₀ K₀ l ^ 6) :=
        Nat.mul_le_mul b1 (Nat.mul_le_mul hl1 b2)
    _ = PB q₀ K₀ l ^ 16 := by ring

end Base

/-- **The computation of the public data is polynomial in `2^l`** (`l ≥ 4095`): at most
`(2^{20} (q₀ + K₀ + 2))^{kP q₀} · (2^l)^{kP q₀}` bit operations, `kP q₀ = 9 sKq q₀ + 20`. -/
theorem planC_cost_poly (hl : 4095 ≤ l) :
    (planC q₀ K₀ l).cost ≤ (2 ^ 20 * (q₀ + K₀ + 2)) ^ kP q₀ * (2 ^ l) ^ kP q₀ := by
  have hB := PB_ge (q₀ := q₀) (K₀ := K₀) (l := l)
  have hB1 : 1 ≤ PB q₀ K₀ l := by omega
  have hZ := Zpl_le_PB (q₀ := q₀) (K₀ := K₀) (l := l)
  have hcB := cB_le_PB hB hZ
  have hw : cB (Zpl q₀ K₀ l) + 1 ≤ PB q₀ K₀ l ^ 6 := succ_le_PB_pow hB hcB
  have c1 := planC_cost_le hl (le_refl (Zpl q₀ K₀ l)) (le_refl (cB (Zpl q₀ K₀ l) + 1))
  have hk := sKq_ge q₀
  have l1 : 2004 * l + 1006 ≤ PB q₀ K₀ l := lin_le_PB (by norm_num)
  have l2 : 7 * l + 16 ≤ PB q₀ K₀ l := lin_le_PB (by norm_num)
  have l3 : l + 3 ≤ PB q₀ K₀ l := by
    have := lin_le_PB (q₀ := q₀) (K₀ := K₀) (l := l) (a := 1) (b := 3) (by norm_num)
    omega
  have hl2 : l + 1 ≤ PB q₀ K₀ l := by omega
  have s1 := spB_le_PB hB l1 hZ hw
  have s2 := U_le_PB hB hl2 hZ
  have s3 := trB_le_PB hB l2 hZ
  set B := PB q₀ K₀ l with hBdef
  set E := 9 * sKq q₀ + 17 with hE
  have t2 : 400 * U l (Zpl q₀ K₀ l) ≤ B ^ E := by
    have := le_pow_succ_of (show 400 ≤ B by omega) s2
    exact le_trans this (pow_mono_of hB1 (by omega))
  have t3 : trB l (Zpl q₀ K₀ l) ≤ B ^ E := le_trans s3 (pow_mono_of hB1 (by omega))
  have t4 : 4 * (cB (Zpl q₀ K₀ l) + 1) ≤ B ^ E := by
    have := le_pow_succ_of (show 4 ≤ B by omega) hw
    exact le_trans this (pow_mono_of hB1 (by omega))
  have u1 := two_pow_le_pow_succ (show 2 ≤ B by omega) s1 t2
  have u2 := two_pow_le_pow_succ (show 2 ≤ B by omega) t3 t4
  have u3 := two_pow_le_pow_succ (show 2 ≤ B by omega) u1 u2
  have v : setupB q₀ l (Zpl q₀ K₀ l) (cB (Zpl q₀ K₀ l) + 1) ≤ B ^ kP q₀ := by
    unfold setupB
    calc (l + 3) * (spB q₀ l (Zpl q₀ K₀ l) (cB (Zpl q₀ K₀ l) + 1) + 400 * U l (Zpl q₀ K₀ l) +
        trB l (Zpl q₀ K₀ l) + 4 * (cB (Zpl q₀ K₀ l) + 1)) ≤ B * B ^ (E + 1 + 1) :=
          Nat.mul_le_mul l3 (by omega)
      _ = B ^ kP q₀ := by
        have hkP : kP q₀ = E + 1 + 1 + 1 := by
          unfold kP
          try omega
        rw [hkP, pow_succ' B (E + 1 + 1)]
  have e : B ^ kP q₀ = (2 ^ 20 * (q₀ + K₀ + 2)) ^ kP q₀ * (2 ^ l) ^ kP q₀ := by
    rw [hBdef, PB, mul_pow]
  rw [← e]
  exact le_trans c1 v

/-- **One read of the public data is polynomial**: `cAt l (Zpl q₀ K₀ l) ≤ PB q₀ K₀ l ^ 7`. -/
theorem cAt_poly : cAt l (Zpl q₀ K₀ l) ≤ PB q₀ K₀ l ^ 7 := by
  have hB := PB_ge (q₀ := q₀) (K₀ := K₀) (l := l)
  have hB1 : 1 ≤ PB q₀ K₀ l := by omega
  have hcB := cB_le_PB hB (Zpl_le_PB (q₀ := q₀) (K₀ := K₀) (l := l))
  have l2 : 7 * l + 20 ≤ PB q₀ K₀ l := lin_le_PB (by norm_num)
  have b2 : 2 * cB (Zpl q₀ K₀ l) + 2 ≤ PB q₀ K₀ l ^ 6 := by
    have := le_pow_succ_of (show 4 ≤ PB q₀ K₀ l by omega) hcB
    have : 1 ≤ PB q₀ K₀ l ^ 5 := Nat.one_le_pow _ _ hB1
    nlinarith
  unfold cAt
  calc (7 * l + 20) * (2 * cB (Zpl q₀ K₀ l) + 2) ≤ PB q₀ K₀ l * PB q₀ K₀ l ^ 6 :=
        Nat.mul_le_mul l2 b2
    _ = PB q₀ K₀ l ^ 7 := by ring

end Poly

end Plan

end Gen

end Graded
