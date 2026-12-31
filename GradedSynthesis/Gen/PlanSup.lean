import GradedSynthesis.Gen.PlanLev
import GradedSynthesis.Gen.PlanNum

/-!
# Counted supplies of the plan (Sections 6.3, 7.1, 7.3)

The supply `planSp l h` of the invocation at height `h + 1` (`Level/WPlan.lean`) is computed by
counted operations (Theorem 2.2): below the top height `k` its inner label is the compact address
of the caller at depth `j = k − h − 1`, with `2^{g_j}` groups, squares of side `q_j` and the data
of Lemma 6.2 for the `nEv q_j H` events (`levData`); at the top height one group, `q = 1` and the
elementary data. The constants `sc.q` and `sharpK` of Lemma 6.2 enter as given numbers.

* `SupVal`, `SupSpec S P`: the computed supply (groups, side, events, data of the packed call) and
  its agreement with the public supply `P`;
* `planSpC`: the counted supply; **`planSpC_spec`**: for `l ≥ 4095` it is the supply
  `(plan l).sp h` at every height;
* the counted families read by the generators: `encGR`, `encR` (the encodings of the group and
  entry bits are the identity on ranks: `encGR_val`, `encR_val`), `mR` (the bank, `mR_val`),
  `nbrR` (the router, `nbrR_val`), `eInR` (the inner labels as compact addresses, the identity on
  ranks: `eInR_val`);
* `planSpC_cost_le`: the cost of one supply, at most `spB q₀ l Z w` for `l ≥ 4095` when `Z` is
  at least the size parameter `Zp q₀ K₀ l` of the plan.
-/

namespace Graded

namespace Gen

namespace Plan

open Exec Depth Level.Pub

/-! ### The computed supplies -/

/-- **The computed supply of one invocation**: the number of groups, the square side, the number
of events and the data of the packed call. -/
structure SupVal where
  /-- The number of groups. -/
  M : ℕ
  /-- The side of the squares. -/
  q : ℕ
  /-- The number of events `nEv q H` of the bank. -/
  nE : ℕ
  /-- The bank and its router. -/
  lev : LevVal

/-- A default supply (for out-of-range reads). -/
def SupVal.dflt : SupVal := ⟨0, 0, 0, ⟨0, [], 0, []⟩⟩

/-- **The computed supply is the public supply `P`.** -/
structure SupSpec {g k H : ℕ} (S : SupVal) (P : Level.SupPub g k H) : Prop where
  M_eq : S.M = P.M
  q_eq : S.q = P.q
  nE_eq : S.nE = Supply.nEv P.q H
  Rb_eq : S.lev.R = P.Rb
  tab_eq : S.lev.tab = bankTab P.m'
  k_eq : S.lev.k = P.rt.k
  nbr_eq : ∀ (r : Fin P.Rb) (l : Fin 3), S.lev.nbr.getD r 0 = (Rk.rk (P.rt.nbr r l) : ℕ)

/-- **The counted supply of the invocation at height `h + 1`** (`Level.Pub.planSp`) with the
constants `q₀`, `K₀` of Lemma 6.2. -/
def planSpC (q₀ K₀ l h : ℕ) : Cnt SupVal := do
  let k ← kkC l
  let H ← HnC l h
  let c ← ltC h k
  if c then do
    let a ← subC k h
    let j ← subC a 1
    let g ← geC l j
    let q ← qqC l j
    let nE ← nEvC q H
    let M ← pow2C g
    let d ← levDataC q₀ K₀ g nE
    pure ⟨M, q, nE, d⟩
  else do
    let nE ← nEvC 1 H
    let d ← elemDataC 0 nE
    pure ⟨1, 1, nE, d⟩

/-- **The counted supply is the supply of the plan** at every height (`l ≥ 4095`), with the
constants `sc.q` and `sharpK` of Lemma 6.2. -/
theorem planSpC_spec {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) :
    SupSpec (planSpC sc.q sharpK l h).val ((plan l).sp h) := by
  rw [plan_eq hl]
  show SupSpec _ (planSp l h)
  by_cases hh : h < kk l
  · rw [planSp_of_lt hh]
    have hc : decide (h < kk l) = true := decide_eq_true hh
    simp only [planSpC, val_bind, kkC_val, HnC_val, ltC_val, hc, if_true, subC_val, geC_val,
      qqC_val, nEvC_val, pow2C_val, val_pure]
    have hs := levDataC_spec (ge l (kk l - h - 1)) (Supply.nEv (qq l (kk l - h - 1)) (Level.Hn l h))
    exact ⟨rfl, rfl, rfl, hs.R_eq, hs.tab_eq, hs.k_eq, hs.nbr_eq⟩
  · rw [planSp_of_le (not_lt.1 hh)]
    have hc : decide (h < kk l) = false := decide_eq_false hh
    simp only [planSpC, val_bind, kkC_val, HnC_val, ltC_val, hc, Bool.false_eq_true, if_false,
      nEvC_val, val_pure]
    have hs := elemDataC_spec 0 (Supply.nEv 1 (Level.Hn l h))
    exact ⟨rfl, rfl, rfl, hs.R_eq, hs.tab_eq, hs.k_eq, hs.nbr_eq⟩

/-! ### The counted families of a supply -/

/-- **The counted group encoding** on ranks: the identity. -/
def encGR (r : ℕ) : Cnt ℕ := pure r

/-- **The counted entry encoding** on ranks: the identity (the rank of the pair `(r / q, r mod q)`
of a square of side `q` is `r`). -/
def encR (r : ℕ) : Cnt ℕ := pure r

/-- **The counted bank of a supply**: the pair of positions of tile `t` of group `a`. -/
def mR (S : SupVal) (a t : ℕ) : Cnt (ℕ × ℕ) := mRC S.lev.tab S.nE a t

/-- **The counted neighbours of the router of a supply.** -/
def nbrR (S : SupVal) (r k : ℕ) : Cnt ℕ := nbrRC S.lev.nbr r k

/-- **The counted inner label** of a call as a compact address, on ranks: the identity. -/
def eInR (i : ℕ) : Cnt ℕ := pure i

@[simp] lemma encGR_cost (r : ℕ) : (encGR r).cost = 0 := rfl
@[simp] lemma encR_cost (r : ℕ) : (encR r).cost = 0 := rfl
@[simp] lemma eInR_cost (i : ℕ) : (eInR i).cost = 0 := rfl

theorem mR_val {g k H : ℕ} {S : SupVal} {P : Level.SupPub g k H} (hS : SupSpec S P)
    (a : Fin P.M) (t : Fin (Supply.nEv P.q H)) :
    (mR S a t).val = (((P.m' a t).1 : ℕ), ((P.m' a t).2 : ℕ)) := by
  simp only [mR, mRC, val_bind, mulC_val, addN_val, Gen.Bank.nthC_val, hS.tab_eq, hS.nE_eq]
  exact getD_bankTab P.m' a t

theorem nbrR_val {g k H : ℕ} {S : SupVal} {P : Level.SupPub g k H} (hS : SupSpec S P)
    (r : Fin P.Rb) (l : Fin 3) : (nbrR S r l).val = (Rk.rk (P.rt.nbr r l) : ℕ) := by
  simp only [nbrR, nbrRC, Gen.Bank.nthC_val]
  exact hS.nbr_eq r l

lemma mR_cost_le {Z : ℕ} (S : SupVal) (a t : ℕ) (hZ : a * S.nE + t < 2 ^ Z) (ha : a < 2 ^ Z)
    (hn : S.nE < 2 ^ Z) : (mR S a t).cost ≤ 2 * cB Z + (a * S.nE + t + 1) :=
  mRC_cost_le S.lev.tab S.nE a t hZ ha hn

lemma nbrR_cost_le (S : SupVal) (r k : ℕ) : (nbrR S r k).cost ≤ r + 1 :=
  nbrRC_cost_le S.lev.nbr r k

/-- The rank of the group encoding of a supply built from public data is the rank of the
bits. -/
lemma rk_supOfData_encG {g e q H g' : ℕ} (hg : g = g') (hq : q * q = 2 ^ e)
    (d : LevelData g' (Supply.nEv q H)) (a : Bits (Fin g)) :
    (((supOfData (H := H) hg hq d).encG a : Fin _) : ℕ) = (Rk.rk a : ℕ) := by
  show ((Prog.addrEqv g a : Fin (2 ^ g)) : ℕ) = _
  exact Gen.Bank.posIdx_val g a

/-- The rank of the entry encoding of a supply built from public data is the rank of the
bits. -/
lemma rk_supOfData_enc {g e q H g' : ℕ} (hg : g = g') (hq : q * q = 2 ^ e)
    (d : LevelData g' (Supply.nEv q H)) (a : Bits (Fin e)) :
    ((Rk.rk ((supOfData (H := H) hg hq d).enc a) : Fin _) : ℕ) = (Rk.rk a : ℕ) := by
  show ((Rk.rk (finProdFinEquiv.symm (Fin.cast hq.symm (Prog.addrEqv e a))) : Fin _) : ℕ) = _
  rw [finProdFinEquiv_symm_apply, Rk.rk_pair]
  simp only [Rk.rk_fin, Fin.coe_divNat, Fin.coe_modNat, Fin.val_cast, Rk.card_fin]
  rw [show ((Prog.addrEqv e a : Fin (2 ^ e)) : ℕ) = (Rk.rk a : ℕ) from Gen.Bank.posIdx_val e a]
  exact Nat.mod_add_div _ _

/-- **The counted group encoding of the supplies of the plan** (`l ≥ 4095`). -/
theorem encGR_val {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) :
    ∀ a : Bits (Fin ((plan l).gI h)),
      (encGR (Rk.rk a)).val = ((((plan l).sp h).encG a : Fin _) : ℕ) := by
  rw [plan_eq hl]
  intro a
  show (Rk.rk a : ℕ) = (((planSp l h).encG a : Fin _) : ℕ)
  by_cases hh : h < kk l
  · rw [planSp_of_lt hh, rk_supOfData_encG]; rfl
  · rw [planSp_of_le (not_lt.1 hh), rk_supOfData_encG]; rfl

/-- **The counted entry encoding of the supplies of the plan** (`l ≥ 4095`). -/
theorem encR_val {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) :
    ∀ a : Bits (Fin ((plan l).kI h)),
      (encR (Rk.rk a)).val = ((Rk.rk (((plan l).sp h).enc a) : Fin _) : ℕ) := by
  rw [plan_eq hl]
  intro a
  show (Rk.rk a : ℕ) = ((Rk.rk ((planSp l h).enc a) : Fin _) : ℕ)
  by_cases hh : h < kk l
  · rw [planSp_of_lt hh, rk_supOfData_enc]; rfl
  · rw [planSp_of_le (not_lt.1 hh), rk_supOfData_enc]; rfl

/-! ### The inner labels -/

/-- **The placement of the compact address on the inner label is the identity on ranks.** -/
lemma rk_eAd (h j : ℕ) (i : Fin (h + 2 * j)) :
    ((Rk.rk (Level.eAd h j i) : Fin (Rk.card (LeafCall.AdG h j))) : ℕ) = i := by
  unfold Level.eAd
  simp only [Equiv.trans_apply, finCongr_apply]
  have key : ∀ c : Fin ((h + j) + j),
      ((Rk.rk ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin j)))
        (finSumFinEquiv.symm c)) : Fin (Rk.card (LeafCall.AdG h j))) : ℕ) = c := by
    intro c
    induction c using Fin.addCases with
    | left a =>
      rw [finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl]
      induction a using Fin.addCases with
      | left b =>
        rw [finSumFinEquiv_symm_apply_castAdd]
        simp only [Rk.rk_inl, Rk.rk_fin, Fin.val_castAdd]
      | right b =>
        rw [finSumFinEquiv_symm_apply_natAdd]
        simp only [Rk.rk_inl, Rk.rk_inr, Rk.rk_fin, Fin.val_castAdd, Fin.val_natAdd]
        rfl
    | right b =>
      rw [finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr]
      simp only [Rk.rk_inr, Rk.rk_fin, Equiv.refl_apply, Fin.val_natAdd]
      rfl
  rw [key]
  rfl

/-- **The counted inner labels of the plan** (`l ≥ 4095`): the inner label of a call at height
`h ≤ k` is placed on the compact address of its caller by the identity on ranks. -/
theorem eInR_val {l : ℕ} (hl : 4095 ≤ l) :
    ∀ (h : ℕ) (hT : h ≤ (plan l).top) (i : Fin ((plan l).Lin h)),
      (eInR i).val = ((Rk.rk (((plan l).eIn h hT) i) : Fin _) : ℕ) := by
  rw [plan_eq hl]
  intro h hT i
  rcases h with _ | h
  · show (i : ℕ) = ((Rk.rk ((finCongr (plan_leaf_card hl)).trans (Level.eAd _ _) i) : Fin _) : ℕ)
    rw [Equiv.trans_apply, rk_eAd]
    rfl
  · show (i : ℕ) = ((Rk.rk ((finCongr (plan_node_card hl (by
      show h < kk l
      have : h + 1 ≤ kk l := hT
      omega))).trans (Level.eAd _ _) i) : Fin _) : ℕ)
    rw [Equiv.trans_apply, rk_eAd]
    rfl

/-! ### Sizes and costs -/

/-- **The size parameter of the plan**: every number of the computation of the plan at `l ≥ 4095`
is below `2^{Zp}` (`q₀`, `K₀`: the constants of Lemma 6.2). -/
def Zp (q₀ K₀ l : ℕ) : ℕ := 28 * (q₀ * l) + 560 * q₀ + 7100 * l + 142000 + K₀

/-- `2^{7 l + 12}`, a bound on the number `2^{g_j} h_j` of tiles of a bank. -/
def NL (l : ℕ) : ℕ := 2 ^ (7 * l + 12)

/-- The constant of the polynomial bound of the bank search (`BankD.searchOps_poly`). -/
def sCq (q : ℕ) : ℕ := 4 * (q ^ 2 + 1) * (1200 * (2 * q + 5) ^ 6 + 1)

/-- The exponent of the polynomial bound of the bank search (`BankD.searchOps_poly`). -/
def sKq (q : ℕ) : ℕ := 6 * Nat.clog 2 (2 * q + 1) + 11

lemma two_pow_add_le {a b Z : ℕ} (ha : a + 1 ≤ Z) (hb : b + 1 ≤ Z) : 2 ^ a + 2 ^ b ≤ 2 ^ Z := by
  have h1 : 2 ^ a ≤ 2 ^ (Z - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ b ≤ 2 ^ (Z - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ Z = 2 * 2 ^ (Z - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

/-- The numbers of the test of the hypotheses of Lemma 6.2 stay below `2^Z` (with a general
exponent `E`). -/
lemma size_hS_gen {E g n l K₀ Z : ℕ} (hg : g ≤ 2 * l) (hn1 : n + 1 ≤ 2 ^ (5 * l + 13))
    (hZ : 2 * l * E + 1 + (5 * l + 13) * (E + 1) + 1 ≤ Z) (hK : K₀ + E + 1 ≤ Z) :
    2 ^ (E * g + 1) * (n + 1) ^ (E + 1) + K₀ + E < 2 ^ Z := by
  have a1 : 2 ^ (E * g + 1) ≤ 2 ^ (2 * l * E + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have a3 : (n + 1) ^ (E + 1) ≤ 2 ^ ((5 * l + 13) * (E + 1)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hn1 _
  have a4 : 2 ^ (E * g + 1) * (n + 1) ^ (E + 1) ≤
      2 ^ (2 * l * E + 1 + (5 * l + 13) * (E + 1)) := by
    rw [pow_add 2 (2 * l * E + 1) ((5 * l + 13) * (E + 1))]
    exact Nat.mul_le_mul a1 a3
  have a5 : K₀ + E < 2 ^ (K₀ + E) := Nat.lt_two_pow_self
  have a6 := two_pow_add_le (a := 2 * l * E + 1 + (5 * l + 13) * (E + 1)) (b := K₀ + E)
    (Z := Z) (by omega) hK
  omega

section Sizes

variable {q₀ K₀ l g n Z : ℕ} (hg : g ≤ 2 * l) (hn : n ≤ 2 ^ (5 * l + 12))
include hg hn

lemma gn_le : 2 ^ g * n ≤ NL l := by
  unfold NL
  calc 2 ^ g * n ≤ 2 ^ (2 * l) * 2 ^ (5 * l + 12) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hg) hn
    _ = 2 ^ (7 * l + 12) := by rw [← pow_add]; ring_nf

lemma log_gn_le : Nat.log 2 (2 ^ g * n) ≤ 7 * l + 12 :=
  (Nat.log_mono_right (gn_le hg hn)).trans (Nat.log_pow (by norm_num) _).le

variable (hZ : Zp q₀ K₀ l ≤ Z)
include hZ

lemma size_hS : 2 ^ (1000 * g + 1) * (n + 1) ^ (1000 + 1) + K₀ + 1000 < 2 ^ Z := by
  unfold Zp at hZ
  have a2 : n + 1 ≤ 2 ^ (5 * l + 13) := by
    have : 2 ^ (5 * l + 13) = 2 * 2 ^ (5 * l + 12) := by rw [pow_succ]; ring
    have : 1 ≤ 2 ^ (5 * l + 12) := Nat.one_le_two_pow
    omega
  exact size_hS_gen (E := 1000) hg a2 (by omega) (by omega)

lemma size_hE : 2 ^ g * (n + 1) + 2 * n + g + 2 < 2 ^ Z := by
  unfold Zp at hZ
  have a1 := gn_le hg hn
  unfold NL at a1
  have a2 : 2 ^ g ≤ 2 ^ (2 * l) := Nat.pow_le_pow_right (by norm_num) hg
  have a3 : 2 ^ (2 * l) ≤ 2 ^ (7 * l + 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a4 : 2 ^ (5 * l + 12) ≤ 2 ^ (7 * l + 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a5 : g ≤ 2 ^ (7 * l + 12) := le_trans (self_le_two_pow g)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have a6 : 2 ^ (7 * l + 16) = 16 * 2 ^ (7 * l + 12) := by rw [pow_add]; ring
  have a7 : 2 ^ (7 * l + 16) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have e : 2 ^ g * (n + 1) = 2 ^ g * n + 2 ^ g := by ring
  have : 1 ≤ 2 ^ (7 * l + 12) := Nat.one_le_two_pow
  omega

lemma size_hV : vecZ q₀ (Nat.log 2 (2 ^ g * n) + 1) Z := by
  unfold vecZ
  unfold Zp at hZ
  have a1 := log_gn_le hg hn
  have a2 : (q₀ + 1) ^ 2 ≤ 2 ^ (2 * q₀ + 2) := by
    calc (q₀ + 1) ^ 2 ≤ (2 ^ (q₀ + 1)) ^ 2 := Nat.pow_le_pow_left (self_le_two_pow _) 2
      _ = 2 ^ (2 * q₀ + 2) := by rw [← pow_mul]; ring_nf
  have a3 : 4 * (Nat.log 2 (2 ^ g * n) + 1 + 1) ≤ 2 ^ (7 * l + 16) := by
    have : 7 * l + 14 ≤ 2 ^ (7 * l + 14) := self_le_two_pow _
    have : 2 ^ (7 * l + 16) = 4 * 2 ^ (7 * l + 14) := by rw [pow_add]; ring
    omega
  calc 4 * (Nat.log 2 (2 ^ g * n) + 1 + 1) * (q₀ + 1) ^ 2
      ≤ 2 ^ (7 * l + 16) * 2 ^ (2 * q₀ + 2) := Nat.mul_le_mul a3 a2
    _ = 2 ^ (7 * l + 16 + (2 * q₀ + 2)) := by rw [← pow_add]
    _ < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)

lemma size_hX : 4 * ((2 * q₀ + 1) ^ (Nat.log 2 (2 ^ g * n) + 1) +
    2 * BankD.ceilSqrt (2 ^ g * n) + 2 ^ g * n + 1) ^ 2 < 2 ^ Z := by
  unfold Zp at hZ
  have a1 := log_gn_le hg hn
  have a0 := gn_le hg hn
  unfold NL at a0
  set A := (2 * q₀ + 1) * (7 * l + 13) with hA
  have hA1 : 7 * l + 13 ≤ A := by rw [hA]; nlinarith
  have b1 : (2 * q₀ + 1) ^ (Nat.log 2 (2 ^ g * n) + 1) ≤ 2 ^ A := by
    calc (2 * q₀ + 1) ^ (Nat.log 2 (2 ^ g * n) + 1) ≤ (2 * q₀ + 1) ^ (7 * l + 13) :=
          Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ (2 ^ (2 * q₀ + 1)) ^ (7 * l + 13) := Nat.pow_le_pow_left (self_le_two_pow _) _
      _ = 2 ^ A := by rw [← pow_mul]
  have b2 := BankD.ceilSqrt_le_succ (2 ^ g * n)
  have b3 : 2 ^ (7 * l + 12) ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have b4 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  have b5 : (2 * q₀ + 1) ^ (Nat.log 2 (2 ^ g * n) + 1) + 2 * BankD.ceilSqrt (2 ^ g * n) +
      2 ^ g * n + 1 ≤ 2 ^ (A + 3) := by
    have : 2 ^ (A + 3) = 8 * 2 ^ A := by rw [pow_add]; ring
    omega
  have b6 : 4 * (2 ^ (A + 3)) ^ 2 = 2 ^ (2 * A + 8) := by
    rw [← pow_mul, show 4 = 2 ^ 2 by norm_num, ← pow_add]; ring_nf
  have hA2 : 2 * A + 8 < Z := by rw [hA]; nlinarith
  calc 4 * ((2 * q₀ + 1) ^ (Nat.log 2 (2 ^ g * n) + 1) + 2 * BankD.ceilSqrt (2 ^ g * n) +
        2 ^ g * n + 1) ^ 2 ≤ 4 * (2 ^ (A + 3)) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b5 2)
    _ = 2 ^ (2 * A + 8) := b6
    _ < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) hA2

end Sizes

/-- **The cost bound of the counted supply of one height**: the exponents, the test of the
hypotheses of Lemma 6.2, the bank search (`searchOps ≤ C_q (G h + 1)^{K_q}`), the router and
the elementary data, for banks with `G h ≤ 2^{7 l + 12}` tiles. -/
def spB (q₀ l Z w : ℕ) : ℕ :=
  400 * U l Z + (2004 * l + 1006) * cB Z + sCq q₀ * (NL l + 1) ^ sKq q₀ * w +
    ((NL l + 2) * (6 * NL l + 9) + 3 * (NL l + Z + 6) + 24 * (NL l + 1) + 20 * NL l + 8 * l +
      30) * w

lemma Hn_le' {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) : Level.Hn l h ≤ 2 ^ (l + 10) := by
  have hc := Level.hcL_le hl h
  have h1 : 2 ^ Round.hcL l h ≤ 2 ^ (l + 9) := Nat.pow_le_pow_right (by norm_num) hc
  unfold Level.Hn
  rcases h with _ | h
  · simp only [Level.nbOf]; rw [pow_succ]; omega
  · simp only [Level.nbOf, one_mul]
    exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma one_le_Hn (l h : ℕ) : 1 ≤ Level.Hn l h := by
  unfold Level.Hn
  have := Level.nbOf_pos h
  have : 1 ≤ 2 ^ Round.hcL l h := Nat.one_le_two_pow
  nlinarith

theorem planSpC_cost_le {q₀ K₀ l h Z w : ℕ} (hl : 4095 ≤ l) (hh : h ≤ kk l)
    (hw : cB Z + 1 ≤ w) (hZ : Zp q₀ K₀ l ≤ Z) : (planSpC q₀ K₀ l h).cost ≤ spB q₀ l Z w := by
  have hZ16 : 16 * (l + 16) ≤ Z := by unfold Zp at hZ; omega
  have hk := Level.Pub.kk_le l
  have c1 := kkC_cost_le hl hZ16
  have c2 := HnC_cost_le hl hZ16 (h := h) (by omega)
  have c3 := cN_le_U (a := h) (b := kk l) hZ16 (nb_small (by omega)) (nb_small (by omega))
  have u1 := cB_le_U l Z
  have hH := Hn_le' hl h
  have hH1 := one_le_Hn l h
  have hNL1 : 1 ≤ NL l := Nat.one_le_two_pow
  have hw1 : 1 ≤ w := by omega
  unfold planSpC
  simp only [cost_bind, kkC_val, HnC_val, ltC_cost, ltC_val]
  unfold spB
  split
  · rename_i hc
    have hlt : h < kk l := by simpa using hc
    set j := kk l - h - 1 with hj
    simp only [cost_bind, subC_cost, subC_val, geC_val, qqC_val, nEvC_val, pow2C_val, cost_pure]
    rw [← hj]
    have d1 := cN_le_U (a := kk l) (b := h) hZ16 (nb_small (by omega)) (nb_small (by omega))
    have d2 := cN_le_U (a := kk l - h) (b := 1) hZ16 (nb_small (by omega)) (nb_small (by omega))
    have d3 := geC_cost_le hl hZ16 (j := j) (by omega)
    have d4 := qqC_cost_le hl hZ16 (j := j) (by omega)
    have hq := qq_le' hl j
    have d5 := nEvC_cost_le hl hZ16 hq hH
    have hg : ge l j ≤ 2 * l := le_trans (Nat.sub_le _ _) (ae_le' hl j)
    have d6 := pow2C_cost_le' (Z := Z) (ge l j) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have d6' : ge l j * cB Z ≤ U l Z := le_U_of_le (by omega)
    set nE := Supply.nEv (qq l j) (Level.Hn l h) with hnE
    have hn : nE ≤ 2 ^ (5 * l + 12) := by
      have := nEv_le hq hH
      exact le_trans this (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hn1 : 1 ≤ nE := by
      rw [hnE]; unfold Supply.nEv
      have : 1 ≤ qq l j := qq_pos l j
      nlinarith
    have d7 := levDataC_cost_le (q₀ := q₀) (K₀ := K₀) hw hn1 (size_hS hg hn hZ)
      (size_hE hg hn hZ) (size_hV hg hn hZ) (size_hX hg hn hZ)
    have hgn := gn_le hg hn
    -- the search
    have s1 := BankD.searchOps_poly q₀ (2 ^ ge l j) nE
    have s2 : BankD.searchOps q₀ (2 ^ ge l j) nE ≤ sCq q₀ * (NL l + 1) ^ sKq q₀ := by
      refine le_trans s1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have s3 : BankD.ceilSqrt (2 ^ ge l j * nE) + 1 ≤ NL l + 2 := by
      have := BankD.ceilSqrt_le_succ (2 ^ ge l j * nE); omega
    have s4 : 6 * (Nat.log 2 (2 ^ ge l j * nE) + 1) + 3 ≤ 6 * NL l + 9 := by
      have := Nat.log_le_self 2 (2 ^ ge l j * nE); omega
    have s5 : searchCost q₀ (ge l j) nE Z w ≤ sCq q₀ * (NL l + 1) ^ sKq q₀ * w +
        (NL l + 2) * (6 * NL l + 9) * w + 3 * (NL l + Z + 6) * w := by
      unfold searchCost
      have a1 := Nat.mul_le_mul_right w s2
      have a2 := Nat.mul_le_mul_right w (Nat.mul_le_mul s3 s4)
      have a3 : (2 ^ ge l j * nE + Z + 6) * (3 * w) ≤ 3 * (NL l + Z + 6) * w := by
        have := Nat.mul_le_mul_right (3 * w) (show 2 ^ ge l j * nE + Z + 6 ≤ NL l + Z + 6 by
          omega)
        calc (2 ^ ge l j * nE + Z + 6) * (3 * w) ≤ (NL l + Z + 6) * (3 * w) := this
          _ = 3 * (NL l + Z + 6) * w := by ring
      omega
    have s6 : (24 * BankD.ceilSqrt (2 ^ ge l j * nE) + 9) * w ≤ (24 * (NL l + 1) + 9) * w :=
      Nat.mul_le_mul_right _ (by omega)
    have s7 : (2 ^ ge l j * (3 * nE + 6) + 4 * (2 ^ ge l j * nE) + 6 * nE + 4 * ge l j + 12) * w
        ≤ (20 * NL l + 8 * l + 12) * w := by
      apply Nat.mul_le_mul_right
      have e1 : 2 ^ ge l j * (3 * nE + 6) = 3 * (2 ^ ge l j * nE) + 6 * 2 ^ ge l j := by ring
      have e2 : 2 ^ ge l j ≤ NL l := le_trans (Nat.le_mul_of_pos_right _ hn1) hgn
      have e3 : nE ≤ NL l := le_trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow) hgn
      omega
    have s8 : ((1000 + 1) * ge l j + 1000 + 6) * cB Z + ge l j * cB Z ≤
        (2004 * l + 1006) * cB Z := by
      have : ((1000 + 1) * ge l j + 1000 + 6) * cB Z + ge l j * cB Z =
          (1002 * ge l j + 1006) * cB Z := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)
    have e : ((NL l + 2) * (6 * NL l + 9) + 3 * (NL l + Z + 6) + 24 * (NL l + 1) + 20 * NL l +
        8 * l + 30) * w = (NL l + 2) * (6 * NL l + 9) * w + 3 * (NL l + Z + 6) * w +
        (24 * (NL l + 1) + 9) * w + (20 * NL l + 8 * l + 12) * w + 9 * w := by ring
    rw [e]
    omega
  · rename_i hc
    simp only [cost_bind, nEvC_val, cost_pure]
    have d5 := nEvC_cost_le hl hZ16 (q := 1) (le_trans (by norm_num) Nat.one_le_two_pow) hH
    set nE := Supply.nEv 1 (Level.Hn l h) with hnE
    have hn : nE ≤ 3 * 2 ^ (l + 10) := by
      rw [hnE]; unfold Supply.nEv; omega
    have hnNL : 3 * 2 ^ (l + 10) ≤ NL l := by
      unfold NL
      have a1 : 2 ^ (l + 12) ≤ 2 ^ (7 * l + 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have a2 : l + 12 = 2 + (l + 10) := by ring
      have a3 : 2 ^ (l + 12) = 4 * 2 ^ (l + 10) := by rw [a2, pow_add]; norm_num
      omega
    have b1 : 2 ^ (7 * l + 14) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by
      unfold Zp at hZ; omega)
    have b2 : 7 * l + 14 = 2 + (7 * l + 12) := by ring
    have b3 : 2 ^ (7 * l + 14) = 4 * NL l := by unfold NL; rw [b2, pow_add]; norm_num
    have d8 := elemDataC_cost_le hw 0 nE (by simp only [pow_zero, one_mul]; omega)
    simp only [pow_zero, one_mul, Nat.mul_zero, Nat.add_zero] at d8
    have s7 : (3 * nE + 6 + 4 * nE + 6 * nE + 12) * w ≤
        (20 * NL l + 8 * l + 30) * w := Nat.mul_le_mul_right _ (by omega)
    have e : ((NL l + 2) * (6 * NL l + 9) + 3 * (NL l + Z + 6) + 24 * (NL l + 1) + 20 * NL l +
        8 * l + 30) * w ≥ (20 * NL l + 8 * l + 30) * w := Nat.mul_le_mul_right _ (by omega)
    omega

end Plan

end Gen

end Graded
