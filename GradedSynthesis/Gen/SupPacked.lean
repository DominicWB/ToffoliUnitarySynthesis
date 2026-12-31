import GradedSynthesis.Gen.SupJoint
import GradedSynthesis.Gen.BankBatch
import GradedSynthesis.Supply.PackedLayout
import GradedSynthesis.Supply.Terminal

/-!
# Counted data and wires of the supply with the packed parent (Section 6.3, Lemma 6.2)

The supply consumes one pending phase state of the dense bank matrix `F̂_x` of the packed bank
(`Supply/Packed.lean`, `Supply/PackedLayout.lean`). This file gives the counted versions of the
data, wire maps and gate lists of that construction (Theorem 2.2):

* `Bank.oneTileR`: the tile enumeration `Bank.oneTile` (one tile per event, blocks `0`), in the
  form used by the bank generators (`Gen/BankBatch.lean`);
* `Supply.nEvR`, `encFin_val`, `rk_evE`, `Supply.evER`: the number of stored matrices `nEv`, the
  numbering `encFin` (the rank in `Enc q`) and the events `evE` (the event `e` is the pair of rank
  `e`; `evER` gives the triple and the rank of the stored matrix);
* `Supply.bankDataR`: the bank data `Supply.bankData evE G x` as a counted data family (the
  matrices `G` read through a counted bit family `GR`; row and column sums are counted parities),
  with `bv_bankDataR`;
* `Supply.packedQR`: the entries of the pending matrix `Supply.packedQ` (the block matrix of the
  dense bank matrix of the outer label), with `bv_packedQR`, from the counted dense bank matrix
  `Gen.Bank.FhatR`;
* `Supply.indGR`: the group indicator wires `Supply.Wires.indG`;
* `packedPre_val`, `packedPreRevR`: the gate-list parts of `Supply.packedFeed`, the
  mapped bank preparation and its reversal (`Gen.Bank.preR`); the middle part is the consumption
  `Circ.feedWith r (bankReg f) corr` of the pending state;
* the wire types: an explicit ranking of the packed bank `PkB` (`instRkPkB`, constructor by
  constructor in the order of its enumeration, `rk_pkb_portA`, `rk_pkb_portB`, `rk_pkb_ind`);
  `Reg`, `RegNL`, `PkS` and `PkW` are rankings of sums and products of `Fin` types and bit
  strings, found by instance search.
-/

namespace Graded

namespace Gen

open Exec

/-! ### One tile per event -/

namespace Bank

/-- **The counted tile of event `t`** (`Bank.oneTile`): the event itself, row and column
block `0`. -/
def oneTileR (t : ℕ) : Cnt (ℕ × ℕ × ℕ) := pure (t, 0, 0)

theorem oneTileR_val (H w : ℕ) (hw : 0 < w) (t : Fin H) :
    (oneTileR t).val = (((Graded.Bank.oneTile H w hw t).1 : ℕ),
      ((Graded.Bank.oneTile H w hw t).2.1 : ℕ), ((Graded.Bank.oneTile H w hw t).2.2 : ℕ)) := rfl

@[simp] lemma oneTileR_cost (t : ℕ) : (oneTileR t).cost = 0 := rfl

end Bank

namespace Supply

/-! ### The events -/

section Events

/-- **The counted number of stored matrices** `nEv q H = H (q² + 2q)`. -/
def nEvR (q H : ℕ) : Cnt ℕ := do
  let qq ← mulC q q
  let q2 ← addN q q
  let nE ← addN qq q2
  mulC H nE

@[simp] lemma nEvR_val (q H : ℕ) : (nEvR q H).val = Graded.Supply.nEv q H := rfl

lemma nEvR_cost_le {Z : ℕ} (q H : ℕ) (hZ : q * q + (q + q) + H < 2 ^ Z) :
    (nEvR q H).cost ≤ 4 * cB Z := by
  have hq : q ≤ q * q + (q + q) := by omega
  simp only [nEvR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
  have e1 : cN q q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN (q * q) (q + q) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 : cN H (q * q + (q + q)) ≤ cB Z := cN_le_cB (by omega) (by omega)
  omega

/-- **The numbering of the stored matrices is the rank**: `encFin q k = rk k`. -/
lemma encFin_val (q : ℕ) (k : Parity.Enc q) :
    ((Graded.Supply.encFin q k : Fin (q * q + (q + q))) : ℕ) = (Rk.rk k : ℕ) := by
  rcases k with ⟨a, b⟩ | a | b
  · simp only [Graded.Supply.encFin, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, Fin.val_castAdd, finProdFinEquiv_apply_val, Rk.rk_inl,
      Rk.rk_pair, Rk.rk_fin, Rk.card_fin]
  · rfl
  · rfl

/-- **The counted numbering of the stored matrices**: the identity on ranks. -/
def encFinR (r : ℕ) : Cnt ℕ := pure r

lemma encFinR_val (q : ℕ) (k : Parity.Enc q) :
    (encFinR (Rk.rk k)).val = ((Graded.Supply.encFin q k : Fin (q * q + (q + q))) : ℕ) :=
  (encFin_val q k).symm

@[simp] lemma encFinR_cost (r : ℕ) : (encFinR r).cost = 0 := rfl

/-- **The event `e` is the pair of rank `e`**: `rk (evE e) = e`. -/
lemma rk_evE (q H : ℕ) (e : Fin (Graded.Supply.nEv q H)) :
    (Rk.rk (Graded.Supply.evE q H e) : ℕ) = e := by
  have h1 := Bank.finProdFinEquiv_symm_val (a := H) (b := q * q + (q + q)) e
  have hk : (Rk.rk ((Graded.Supply.encFin q).symm (finProdFinEquiv.symm e).2) : ℕ) =
      ((finProdFinEquiv.symm e).2 : ℕ) := by
    rw [← encFin_val, Equiv.apply_symm_apply]
  show (Rk.rk (((finProdFinEquiv.symm e).1,
    (Graded.Supply.encFin q).symm (finProdFinEquiv.symm e).2) : Fin H × Parity.Enc q) : ℕ) = e
  rw [Rk.rk_pair, hk, Rk.rk_fin, h1.1, h1.2]
  show (e : ℕ) % (q * q + (q + q)) + (q * q + (q + q)) * ((e : ℕ) / (q * q + (q + q))) = e
  exact Nat.mod_add_div _ _

/-- **The counted components of an event**: the triple `e / (q² + 2q)` and the rank
`e % (q² + 2q)` of the stored matrix. -/
def evER (q e : ℕ) : Cnt (ℕ × ℕ) := do
  let qq ← mulC q q
  let q2 ← addN q q
  let nE ← addN qq q2
  let c ← divC e nE
  let k ← modC e nE
  pure (c, k)

theorem evER_val (q H : ℕ) (e : Fin (Graded.Supply.nEv q H)) :
    (evER q e).val = (((Graded.Supply.evE q H e).1 : ℕ),
      (Rk.rk (Graded.Supply.evE q H e).2 : ℕ)) := by
  have h1 := Bank.finProdFinEquiv_symm_val (a := H) (b := q * q + (q + q)) e
  have hk : (Rk.rk ((Graded.Supply.encFin q).symm (finProdFinEquiv.symm e).2) : ℕ) =
      ((finProdFinEquiv.symm e).2 : ℕ) := by
    rw [← encFin_val, Equiv.apply_symm_apply]
  simp only [evER, val_bind, mulC_val, addN_val, divC_val, modC_val, val_pure]
  show _ = (((finProdFinEquiv.symm e).1 : ℕ),
    (Rk.rk ((Graded.Supply.encFin q).symm (finProdFinEquiv.symm e).2) : ℕ))
  rw [hk, h1.1, h1.2]

lemma evER_cost_le {Z : ℕ} (q e : ℕ) (hZ : q * q + (q + q) + e < 2 ^ Z) :
    (evER q e).cost ≤ 5 * cB Z := by
  have hq : q ≤ q * q + (q + q) := by omega
  simp only [evER, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, divC_cost, divC_val,
    modC_cost, cost_pure]
  have e1 : cN q q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN (q * q) (q + q) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 : cN e (q * q + (q + q)) ≤ cB Z := cN_le_cB (by omega) (by omega)
  omega

lemma evER_lt (q e : ℕ) : (evER q e).val.2 < q * q + (q + q) ∨ q * q + (q + q) = 0 := by
  simp only [evER, val_bind, mulC_val, addN_val, divC_val, modC_val, val_pure]
  rcases Nat.eq_zero_or_pos (q * q + (q + q)) with h | h
  · exact Or.inr h
  · exact Or.inl (Nat.mod_lt _ h)

end Events

/-! ### The bank data -/

section BankData

/-- **The counted bank data** (`Supply.bankData evE G x`): bit `(i, j)` of the stored matrix of
event `e` of group `a`, for the outer label of rank `xr`. `evR e` gives the triple and the rank
of the stored matrix of event `e`; `GR xr a p c i j` gives bit `(i, j)` of `G x a p c` for the
entry of rank `p`. Members are read directly, row and column sums are counted parities. -/
def bankDataR (q : ℕ) (evR : ℕ → Cnt (ℕ × ℕ)) (GR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (xr a e i j : ℕ) : Cnt Bool := do
  let ck ← evR e
  let qq ← mulC q q
  let c₁ ← ltC ck.2 qq
  if c₁ then GR xr a ck.2 ck.1 i j
  else do
    let s ← subC ck.2 qq
    let c₂ ← ltC s q
    let js ← Gen.rangeC q
    if c₂ then
      Bank.parityC (fun j' => do
        let qs ← mulC q s
        let p ← addN j' qs
        GR xr a p ck.1 i j) js
    else do
      let s' ← subC s q
      Bank.parityC (fun i' => do
        let qi ← mulC q i'
        let p ← addN s' qi
        GR xr a p ck.1 i j) js

/-- A parity over the ranks `0, …, q − 1` is the sum over `Fin q`. -/
lemma parity_range_eq {q : ℕ} (p : ℕ → Cnt Bool) (g : Fin q → ZMod 2)
    (hp : ∀ i : Fin q, bv (p i).val = g i) :
    bv (Bank.parityC p (List.range q)).val = ∑ i, g i := by
  rw [Bank.bv_parityC, ← RkOrd.map_val_finRange, List.map_map, Fin.sum_univ_def]
  congr 1
  exact List.map_congr_left fun i _ => hp i

/-- **The counted bank data is the bank data.** -/
theorem bv_bankDataR {Lx M q H H' w : ℕ} (evE : Fin H' ≃ Fin H × Parity.Enc q)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (evR : ℕ → Cnt (ℕ × ℕ)) (GR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hev : ∀ e : Fin H', (evR e).val = (((evE e).1 : ℕ), (Rk.rk (evE e).2 : ℕ)))
    (hG : ∀ (x : Bits (Fin Lx)) (a : Fin M) (p : Fin q × Fin q) (c : Fin H) (i j : Fin w),
      bv (GR (Rk.rk x) a (Rk.rk p) c i j).val = G x a p c i j)
    (x : Bits (Fin Lx)) (a : Fin M) (e : Fin H') (i j : Fin w) :
    bv (bankDataR q evR GR (Rk.rk x) a e i j).val =
      Graded.Supply.bankData evE G x a e i j := by
  unfold Graded.Supply.bankData
  simp only [bankDataR, val_bind, hev e, mulC_val, ltC_val]
  generalize (evE e).1 = c
  generalize (evE e).2 = k
  rcases k with p | r | s
  · have hr : ((Rk.rk (Sum.inl p : Parity.Enc q) : Fin _) : ℕ) = Rk.rk p := rfl
    rw [hr, if_pos (decide_eq_true (Supply.rk_pair_lt p))]
    exact hG x a p c i j
  · have hr : ((Rk.rk (Sum.inr (Sum.inl r) : Parity.Enc q) : Fin _) : ℕ) = q * q + r := rfl
    rw [hr, if_neg (by simp)]
    simp only [val_bind, subC_val, Nat.add_sub_cancel_left, rangeC_val', ltC_val]
    rw [if_pos (decide_eq_true r.isLt)]
    simp only [Parity.encVal, Matrix.sum_apply]
    refine parity_range_eq _ _ fun j' => ?_
    simp only [val_bind, mulC_val, addN_val]
    have := hG x a (r, j') c i j
    rwa [Supply.rk_pair_val] at this
  · have hr : ((Rk.rk (Sum.inr (Sum.inr s) : Parity.Enc q) : Fin _) : ℕ) = q * q + (q + s) := rfl
    have h1 : ¬ (q * q + (q + (s : ℕ)) < q * q) := by omega
    have h2 : ¬ (q + (s : ℕ) < q) := by omega
    rw [hr, if_neg (by simp only [decide_eq_true_eq]; exact h1)]
    simp only [val_bind, subC_val, Nat.add_sub_cancel_left, rangeC_val', ltC_val]
    rw [if_neg (by simp only [decide_eq_true_eq]; exact h2)]
    simp only [val_bind, subC_val, Nat.add_sub_cancel_left]
    simp only [Parity.encVal, Matrix.sum_apply]
    refine parity_range_eq _ _ fun i' => ?_
    simp only [val_bind, mulC_val, addN_val]
    have := hG x a (i', s) c i j
    rwa [Supply.rk_pair_val] at this

/-- **The cost of a bank-data bit**: an event lookup costing at most `cv` with values below
`2^Z`, `q² + 2q < 2^Z`, and `GR` costing at most `cG` on the entries of rank `< q²`. -/
lemma bankDataR_cost_le {Z : ℕ} (q : ℕ) (evR : ℕ → Cnt (ℕ × ℕ))
    (GR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (xr a e i j cv cG : ℕ)
    (hZ : q * q + (q + q) < 2 ^ Z) (hv : (evR e).cost ≤ cv)
    (hk : (evR e).val.2 < q * q + (q + q))
    (hG : ∀ p, p < q * q → (GR xr a p (evR e).val.1 i j).cost ≤ cG) :
    (bankDataR q evR GR xr a e i j).cost ≤ cv + (q + 1) * (6 * cB Z + cG + 2) := by
  have hq : q ≤ q * q := Nat.le_mul_self q
  have c0 : cN q q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c1 : cN (evR e).val.2 (q * q) ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [bankDataR, cost_bind, mulC_cost, mulC_val, ltC_cost, ltC_val]
  by_cases hc : (evR e).val.2 < q * q
  · rw [if_pos (decide_eq_true hc)]
    have := hG _ hc
    nlinarith
  · rw [if_neg (by simpa using hc)]
    have hs : (evR e).val.2 - q * q < q + q := by omega
    have c2 : cN (evR e).val.2 (q * q) ≤ cB Z := c1
    have c3 : cN ((evR e).val.2 - q * q) q ≤ cB Z := cN_le_cB (by omega) (by omega)
    have hr := rangeC_cost_le' (n := q) (Z := Z) (by omega)
    simp only [cost_bind, subC_cost, subC_val, ltC_cost, ltC_val, rangeC_val']
    by_cases hc' : (evR e).val.2 - q * q < q
    · rw [if_pos (decide_eq_true hc')]
      have hp := Bank.parityC_cost_le (fun j' => do
          let qs ← mulC q ((evR e).val.2 - q * q)
          let p ← addN j' qs
          GR xr a p (evR e).val.1 i j) (List.range q) (B := 2 * cB Z + cG) fun j' hj' => by
        rw [List.mem_range] at hj'
        have hqs : q * ((evR e).val.2 - q * q) + q ≤ q * q := by
          have : q * ((evR e).val.2 - q * q + 1) ≤ q * q := Nat.mul_le_mul_left _ (by omega)
          nlinarith
        simp only [cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
        have d1 : cN q ((evR e).val.2 - q * q) ≤ cB Z := cN_le_cB (by omega) (by omega)
        have d2 : cN j' (q * ((evR e).val.2 - q * q)) ≤ cB Z := cN_le_cB (by omega) (by omega)
        have d3 := hG (j' + q * ((evR e).val.2 - q * q)) (by omega)
        omega
      rw [List.length_range] at hp
      nlinarith
    · rw [if_neg (by simpa using hc')]
      simp only [cost_bind, subC_cost, subC_val]
      have c4 : cN ((evR e).val.2 - q * q) q ≤ cB Z := c3
      have hp := Bank.parityC_cost_le (fun i' => do
          let qi ← mulC q i'
          let p ← addN ((evR e).val.2 - q * q - q) qi
          GR xr a p (evR e).val.1 i j) (List.range q) (B := 2 * cB Z + cG) fun i' hi' => by
        rw [List.mem_range] at hi'
        have hqi : q * i' + q ≤ q * q := by
          have : q * (i' + 1) ≤ q * q := Nat.mul_le_mul_left _ (by omega)
          nlinarith
        simp only [cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
        have d1 : cN q i' ≤ cB Z := cN_le_cB (by omega) (by omega)
        have d2 : cN ((evR e).val.2 - q * q - q) (q * i') ≤ cB Z :=
          cN_le_cB (by omega) (by omega)
        have d3 := hG ((evR e).val.2 - q * q - q + q * i') (by omega)
        omega
      rw [List.length_range] at hp
      nlinarith

end BankData

/-! ### The pending matrix of the packed parent -/

section PackedQ

/-- An entry of the block matrix `[[0, M], [0, 0]]`. -/
lemma blockQ_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin (n + n)) :
    Parity.blockQ M i j = if hi : (i : ℕ) < n then
      (if hj : (j : ℕ) < n then 0 else M ⟨i, hi⟩ ⟨j - n, by omega⟩) else 0 := by
  unfold Parity.blockQ
  simp only [Matrix.of_apply]
  induction i using Fin.addCases with
  | left a =>
    rw [Fin.addCases_left, dif_pos (by simp)]
    induction j using Fin.addCases with
    | left b => rw [Fin.addCases_left, dif_pos (by simp)]
    | right b =>
      rw [Fin.addCases_right, dif_neg (by simp)]
      congr 1
      ext
      simp
  | right b =>
    rw [Fin.addCases_right, dif_neg (by simp)]

/-- **The counted entries of the pending matrix of the packed parent** (`Supply.packedQ`): the
block matrix of the dense bank matrix `F̂` (`Gen.Bank.FhatR`) of the outer label of rank `ur`,
with one tile per event of width `w`, the bank `mR` and the data `GR`. -/
def packedQR (M Rb w q H : ℕ) (mR : ℕ → ℕ → Cnt (ℕ × ℕ))
    (GR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (ur i j : ℕ) : Cnt Bool := do
  let n ← mulC Rb w
  let c₁ ← ltC i n
  if c₁ then do
    let c₂ ← ltC j n
    if c₂ then pure false else do
      let j' ← subC j n
      let nev ← nEvR q H
      Bank.FhatR M nev w mR Bank.oneTileR (fun _ => pure w)
        (fun a e x y => bankDataR q (evER q) GR ur a e x y) i j'
  else pure false

/-- **The counted pending matrix is the pending matrix.** -/
theorem bv_packedQR {Lx M q H w Rb : ℕ} (hw : 0 < w)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (m : Fin M → Fin (Graded.Supply.nEv q H) → Fin Rb × Fin Rb) (mR : ℕ → ℕ → Cnt (ℕ × ℕ))
    (GR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hm : ∀ (a : Fin M) (t : Fin (Graded.Supply.nEv q H)),
      (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (hG : ∀ (x : Bits (Fin Lx)) (a : Fin M) (p : Fin q × Fin q) (c : Fin H) (i j : Fin w),
      bv (GR (Rk.rk x) a (Rk.rk p) c i j).val = G x a p c i j)
    (u : Bits (Fin Lx)) (i j : Fin (Rb * w + Rb * w)) :
    bv (packedQR M Rb w q H mR GR (Rk.rk u) i j).val = Graded.Supply.packedQ hw G m u i j := by
  unfold Graded.Supply.packedQ
  rw [blockQ_apply]
  simp only [packedQR, val_bind, mulC_val, ltC_val]
  by_cases hi : (i : ℕ) < Rb * w
  · rw [if_pos (decide_eq_true hi), dif_pos hi]
    simp only [val_bind, ltC_val]
    by_cases hj : (j : ℕ) < Rb * w
    · rw [if_pos (decide_eq_true hj), dif_pos hj]
      rfl
    · rw [if_neg (by simpa using hj), dif_neg hj]
      simp only [val_bind, subC_val, nEvR_val]
      exact Bank.bv_FhatR (Graded.Bank.oneTile (Graded.Supply.nEv q H) w hw) m _ mR
        Bank.oneTileR (fun _ => pure w) _ hm (fun t => Bank.oneTileR_val _ w hw t)
        (fun _ => rfl) (fun a e x y => bv_bankDataR (Graded.Supply.evE q H) G (evER q) GR
          (fun e => evER_val q H e) hG u a e x y) ⟨i, hi⟩ ⟨(j : ℕ) - Rb * w, by omega⟩
  · rw [if_neg (by simpa using hi), dif_neg hi]
    rfl

/-- **The cost of an entry of the dense bank matrix with one tile per event** (`Gen.Bank.FhatR`
with `Bank.oneTileR` and constant widths `w`), from bounds on the bank lookups and on the data
at the arguments actually read. -/
theorem FhatR_one_cost_le {Z : ℕ} (M nev w Rb : ℕ) (mR : ℕ → ℕ → Cnt (ℕ × ℕ))
    (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (c cF : ℕ) (hZ : Rb * w + M + nev + Rb + w < 2 ^ Z)
    (hmc : ∀ a t, a < M → t < nev →
      (mR a t).cost ≤ c ∧ (mR a t).val.1 < Rb ∧ (mR a t).val.2 < Rb)
    (hFc : ∀ a e x y, a < M → e < nev → x < w → y < w → (FR a e x y).cost ≤ cF)
    {p p' : ℕ} (hp : p < Rb * w) (hp' : p' < Rb * w) :
    (Bank.FhatR M nev w mR Bank.oneTileR (fun _ => pure w) FR p p').cost ≤
      4 * cB Z + (M * cB Z + nev * cB Z + M * (nev * (c + 8 * cB Z + cF + 1) + 1)) := by
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hp
    · exact h
  have hRw : Rb ≤ Rb * w := Nat.le_mul_of_pos_right _ hw0
  have d1 : p / w < Rb := (Nat.div_lt_iff_lt_mul hw0).2 hp
  have d2 : p' / w < Rb := (Nat.div_lt_iff_lt_mul hw0).2 hp'
  have m1 : p % w < w := Nat.mod_lt _ hw0
  have m2 : p' % w < w := Nat.mod_lt _ hw0
  have c1 : cN p w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c2 : cN p' w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have r1 := rangeC_cost_le' (n := M) (Z := Z) (by omega)
  have r2 := rangeC_cost_le' (n := nev) (Z := Z) (by omega)
  have hpar := Bank.parityC_cost_le (fun a => Bank.parityC (fun t => do
      let pr ← mR a t
      let c₁ ← eqN pr.1 (p / w)
      let c₂ ← eqN pr.2 (p' / w)
      if c₁ && c₂ then Bank.tileOfR w Bank.oneTileR (fun _ => pure w) FR a t (p % w) (p' % w)
      else pure false) (Gen.rangeC nev).val) (Gen.rangeC M).val
    (B := nev * (c + 8 * cB Z + cF + 1)) fun a ha => by
      rw [rangeC_val', List.mem_range] at ha
      have h2 := Bank.parityC_cost_le (fun t => do
        let pr ← mR a t
        let c₁ ← eqN pr.1 (p / w)
        let c₂ ← eqN pr.2 (p' / w)
        if c₁ && c₂ then Bank.tileOfR w Bank.oneTileR (fun _ => pure w) FR a t (p % w) (p' % w)
        else pure false) (Gen.rangeC nev).val (B := c + 8 * cB Z + cF) fun t ht => by
          rw [rangeC_val', List.mem_range] at ht
          obtain ⟨e0, ev1, ev2⟩ := hmc a t ha ht
          have e1 : cN (mR a t).val.1 (p / w) ≤ cB Z := cN_le_cB (by omega) (by omega)
          have e2 : cN (mR a t).val.2 (p' / w) ≤ cB Z := cN_le_cB (by omega) (by omega)
          simp only [cost_bind, eqN_cost]
          split_ifs
          · simp only [Bank.tileOfR, Bank.oneTileR, Bank.tileMatR, cost_bind, val_pure,
              cost_pure, mulC_cost, mulC_val, addN_cost, addN_val, ltC_cost, ltC_val,
              Nat.zero_mul, Nat.zero_add]
            have f1 : cN 0 w ≤ cB Z := cN_le_cB (by omega) (by omega)
            have f2 : cN 0 (p % w) ≤ cB Z := cN_le_cB (by omega) (by omega)
            have f3 : cN 0 (p' % w) ≤ cB Z := cN_le_cB (by omega) (by omega)
            have f4 : cN (p % w) w ≤ cB Z := cN_le_cB (by omega) (by omega)
            have f5 : cN (p' % w) w ≤ cB Z := cN_le_cB (by omega) (by omega)
            have f6 := hFc a t (p % w) (p' % w) ha ht m1 m2
            split_ifs <;> (try simp only [cost_pure]) <;> omega
          · simp only [cost_pure]; omega
      have hl : (Gen.rangeC nev).val.length = nev := by rw [rangeC_val', List.length_range]
      rw [hl] at h2
      exact h2
  have hl : (Gen.rangeC M).val.length = M := by rw [rangeC_val', List.length_range]
  rw [hl] at hpar
  simp only [Bank.FhatR, Bank.Fhat0R, cost_bind, divC_cost, divC_val, modC_cost, modC_val]
  omega

/-- **The cost of an entry of the pending matrix**: for `2 Rb w`, `nEv`, `M`, `Rb`, `w`, `H`
and `q² + 2q` below `2^Z`, the bank lookups costing at most `c` (with entries below `Rb`) and the
data at most `cG` on the arguments read. -/
theorem packedQR_cost_le {Z : ℕ} (M Rb w q H : ℕ) (mR : ℕ → ℕ → Cnt (ℕ × ℕ))
    (GR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (ur i j c cG : ℕ)
    (hZ : Rb * w + Rb * w + (q * q + (q + q)) + Graded.Supply.nEv q H + M + Rb + w + H <
      2 ^ Z)
    (hmc : ∀ a t, a < M → t < Graded.Supply.nEv q H →
      (mR a t).cost ≤ c ∧ (mR a t).val.1 < Rb ∧ (mR a t).val.2 < Rb)
    (hGc : ∀ a p e x y, a < M → p < q * q → e < H → x < w → y < w → (GR ur a p e x y).cost ≤ cG)
    (hi : i < Rb * w + Rb * w) (hj : j < Rb * w + Rb * w) :
    (packedQR M Rb w q H mR GR ur i j).cost ≤
      12 * cB Z + (M * cB Z + Graded.Supply.nEv q H * cB Z +
        M * (Graded.Supply.nEv q H * (c + 8 * cB Z +
          (5 * cB Z + (q + 1) * (6 * cB Z + cG + 2)) + 1) + 1)) := by
  have hnev : Graded.Supply.nEv q H = H * (q * q + (q + q)) := rfl
  have c0 : cN Rb w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c1 : cN i (Rb * w) ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [packedQR, cost_bind, mulC_cost, mulC_val, ltC_cost, ltC_val]
  by_cases hc : i < Rb * w
  · rw [if_pos (decide_eq_true hc)]
    simp only [cost_bind, ltC_cost, ltC_val]
    have c2 : cN j (Rb * w) ≤ cB Z := cN_le_cB (by omega) (by omega)
    by_cases hc' : j < Rb * w
    · rw [if_pos (decide_eq_true hc')]
      simp only [cost_pure]
      omega
    · rw [if_neg (by simpa using hc')]
      simp only [cost_bind, subC_cost, subC_val, nEvR_val]
      have c3 : cN j (Rb * w) ≤ cB Z := c2
      have c4 := nEvR_cost_le (Z := Z) q H (by omega)
      have c5 := FhatR_one_cost_le (Z := Z) M (Graded.Supply.nEv q H) w Rb mR
        (fun a e x y => bankDataR q (evER q) GR ur a e x y) c
        (5 * cB Z + (q + 1) * (6 * cB Z + cG + 2)) (by omega) hmc
        (fun a e x y ha he hx hy => by
          have hE : 0 < q * q + (q + q) := by
            rcases Nat.eq_zero_or_pos (q * q + (q + q)) with h | h
            · rw [hnev, h, Nat.mul_zero] at he; omega
            · exact h
          have hk : (evER q e).val.2 < q * q + (q + q) := by
            simp only [evER, val_bind, mulC_val, addN_val, divC_val, modC_val, val_pure]
            exact Nat.mod_lt _ hE
          have hc' : (evER q e).val.1 < H := by
            simp only [evER, val_bind, mulC_val, addN_val, divC_val, modC_val, val_pure]
            exact (Nat.div_lt_iff_lt_mul hE).2 (by rw [hnev] at he; exact he)
          exact bankDataR_cost_le (Z := Z) q (evER q) GR ur a e x y (5 * cB Z) cG (by omega)
            (evER_cost_le q e (by omega)) hk (fun p hp => hGc a p _ x y ha hp hc' hx hy))
        (p := i) (p' := j - Rb * w) hc (by omega)
      omega
  · rw [if_neg (by simpa using hc)]
    simp only [cost_pure]
    omega

end PackedQ

/-! ### The group indicators -/

section Ind

variable {ι : Type*} {Lx M q H w : ℕ}

/-- **The counted group indicator** `indG a` (`Supply.Wires.indG`): the label wire of rank
`Lx + a`. -/
def indGR (Lx : ℕ) (eR : ℕ → Cnt ℕ) (a : ℕ) : Cnt ℕ := do
  let r ← addN Lx a
  eR r

theorem indGR_val (W : Graded.Supply.Wires ι (Lx + M) q H w) (f : ι → ℕ) (eR : ℕ → Cnt ℕ)
    (he : ∀ v : Graded.Supply.Reg (Lx + M) q H w, (eR (Rk.rk v)).val = f (W.e v)) (a : Fin M) :
    (indGR Lx eR a).val = f (W.indG a) := by
  simp only [indGR, val_bind, addN_val]
  exact labR_val W f eR he (Fin.natAdd Lx a)

lemma indGR_cost_le {Z ce : ℕ} (eR : ℕ → Cnt ℕ) {a : ℕ} (ha : a < M) (hZ : Lx + M < 2 ^ Z)
    (he : ∀ r, r < Lx + M → (eR r).cost ≤ ce) : (indGR Lx eR a).cost ≤ cB Z + ce := by
  simp only [indGR, cost_bind, addN_cost, addN_val]
  have h1 : cN Lx a ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 := he (Lx + a) (by omega)
  omega

end Ind

/-! ### The gate-list parts of the packed consumption -/

section Feed

open Graded.Bank Graded.Bank.BatchW

variable {H : ℕ} {w : Fin H → ℕ} {M R q h K : ℕ} {ι : Type*}

/-- **The first gate-list part of the packed consumption** (`Supply.packedFeed`): the bank
preparation `pre τ m rt` mapped by the placement `f` and relabelled by `g`, generated by
`Gen.Bank.preR` with the families of the composite numbering `g ∘ f`. -/
theorem packedPre_val (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (rt : Router R h) (f : BatchW H w M R q h K (ancN rt.k R) → ι) (g : ι → ℕ)
    (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ) (mR : ℕ → ℕ → Cnt (ℕ × ℕ))
    (nbrR pAR pBR tAR tBR bLR bRR : ℕ → ℕ → Cnt ℕ) (indR ancR : ℕ → Cnt ℕ)
    (hτ : ∀ t : Fin h, (τR t).val = (((τ t).1 : ℕ), ((τ t).2.1 : ℕ), ((τ t).2.2 : ℕ)))
    (hw : ∀ e : Fin H, (wR e).val = w e)
    (hm : ∀ (a : Fin M) (t : Fin h), (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (hpA : ∀ (e : Fin H) (i : Fin (w e)), (pAR e i).val = g (f (portA e i)))
    (hpB : ∀ (e : Fin H) (i : Fin (w e)), (pBR e i).val = g (f (portB e i)))
    (htA : ∀ (t : Fin h) (i : Fin q), (tAR t i).val = g (f (tA t i)))
    (htB : ∀ (t : Fin h) (i : Fin q), (tBR t i).val = g (f (tB t i)))
    (hbL : ∀ (r : Fin R) (i : Fin q), (bLR r i).val = g (f (bL r i)))
    (hbR : ∀ (r : Fin R) (i : Fin q), (bRR r i).val = g (f (bR r i)))
    (hind : ∀ a : Fin M, (indR a).val = g (f (ind a)))
    (hanc : ∀ a : Fin (ancN rt.k R), (ancR a).val = g (f (anc a))) :
    (Gen.Bank.preR M R h q rt.k τR wR mR nbrR pAR pBR tAR tBR bLR bRR indR ancR).val =
      ((pre (K := K) τ m rt).map (Gate.map f)).map (Gate.map g) := by
  rw [Gen.Bank.map_map_gate]
  exact Gen.Bank.preR_val τ m rt (g ∘ f) τR wR mR nbrR pAR pBR tAR tBR bLR bRR indR ancR hτ hw
    hm hnbr hpA hpB htA htB hbL hbR hind hanc

/-- **The counted last gate-list part of the packed consumption**: the reversed preparation. -/
def packedPreRevR (M R h q k : ℕ) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ)
    (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (nbrR pAR pBR tAR tBR bLR bRR : ℕ → ℕ → Cnt ℕ)
    (indR ancR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let l ← Gen.Bank.preR M R h q k τR wR mR nbrR pAR pBR tAR tBR bLR bRR indR ancR
  reverseC l

theorem packedPreRevR_val (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (rt : Router R h) (f : BatchW H w M R q h K (ancN rt.k R) → ι) (g : ι → ℕ)
    (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ) (mR : ℕ → ℕ → Cnt (ℕ × ℕ))
    (nbrR pAR pBR tAR tBR bLR bRR : ℕ → ℕ → Cnt ℕ) (indR ancR : ℕ → Cnt ℕ)
    (hτ : ∀ t : Fin h, (τR t).val = (((τ t).1 : ℕ), ((τ t).2.1 : ℕ), ((τ t).2.2 : ℕ)))
    (hw : ∀ e : Fin H, (wR e).val = w e)
    (hm : ∀ (a : Fin M) (t : Fin h), (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (hpA : ∀ (e : Fin H) (i : Fin (w e)), (pAR e i).val = g (f (portA e i)))
    (hpB : ∀ (e : Fin H) (i : Fin (w e)), (pBR e i).val = g (f (portB e i)))
    (htA : ∀ (t : Fin h) (i : Fin q), (tAR t i).val = g (f (tA t i)))
    (htB : ∀ (t : Fin h) (i : Fin q), (tBR t i).val = g (f (tB t i)))
    (hbL : ∀ (r : Fin R) (i : Fin q), (bLR r i).val = g (f (bL r i)))
    (hbR : ∀ (r : Fin R) (i : Fin q), (bRR r i).val = g (f (bR r i)))
    (hind : ∀ a : Fin M, (indR a).val = g (f (ind a)))
    (hanc : ∀ a : Fin (ancN rt.k R), (ancR a).val = g (f (anc a))) :
    (packedPreRevR M R h q rt.k τR wR mR nbrR pAR pBR tAR tBR bLR bRR indR ancR).val =
      ((pre (K := K) τ m rt).reverse.map (Gate.map f)).map (Gate.map g) := by
  simp only [packedPreRevR, val_bind, reverseC_val]
  rw [packedPre_val τ m rt f g τR wR mR nbrR pAR pBR tAR tBR bLR bRR indR ancR hτ hw hm hnbr hpA
    hpB htA htB hbL hbR hind hanc, List.map_reverse, List.map_reverse]

/-- The cost of the reversed preparation: the preparation and one operation per gate. -/
lemma packedPreRevR_cost (M R h q k : ℕ) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ)
    (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (nbrR pAR pBR tAR tBR bLR bRR : ℕ → ℕ → Cnt ℕ)
    (indR ancR : ℕ → Cnt ℕ) :
    (packedPreRevR M R h q k τR wR mR nbrR pAR pBR tAR tBR bLR bRR indR ancR).cost =
      (Gen.Bank.preR M R h q k τR wR mR nbrR pAR pBR tAR tBR bLR bRR indR ancR).cost +
        (Gen.Bank.preR M R h q k τR wR mR nbrR pAR pBR tAR tBR bLR bRR indR ancR).val.length := by
  simp only [packedPreRevR, cost_bind, reverseC_cost]

end Feed

/-! ### The ranking of the packed bank -/

section PkB

variable (M q H w Rb nA : ℕ)

/-- **The wires of the packed bank as a sum of products of `Fin` types**, constructor by
constructor (`BatchW.proxyE`, the events of the common width `w`). -/
def pkbE : Graded.Supply.PkB M q H w Rb nA ≃
    (Fin (Graded.Supply.nEv q H) × Fin w) ⊕ ((Fin (Graded.Supply.nEv q H) × Fin w) ⊕
      (Fin M ⊕ ((Fin (Graded.Supply.nEv q H) × Fin w) ⊕ ((Fin (Graded.Supply.nEv q H) × Fin w) ⊕
        ((Fin (Graded.Supply.nEv q H) × Fin 0) ⊕ ((Fin (Graded.Supply.nEv q H) × Fin 0) ⊕
          ((Fin Rb × Fin w) ⊕ ((Fin Rb × Fin w) ⊕ Fin nA)))))))) :=
  Graded.Bank.BatchW.proxyE.trans (Equiv.sumCongr (Equiv.sigmaEquivProd _ _)
    (Equiv.sumCongr (Equiv.sigmaEquivProd _ _) (Equiv.refl _)))

/-- **The explicit ranking of the packed bank**: the constructors in order (event ports `A`, `B`,
group indicators, tile ports `A`, `B`, index registers, banks, shared ancillas), each row-major
in its arguments. -/
instance instRkPkB : Rk (Graded.Supply.PkB M q H w Rb nA) := Rk.ofEquiv (pkbE M q H w Rb nA)

variable {M q H w Rb nA}

lemma rk_pkb_portA (e : Fin (Graded.Supply.nEv q H)) (i : Fin w) :
    ((Rk.rk (Graded.Bank.BatchW.portA e i : Graded.Supply.PkB M q H w Rb nA) :
      Fin (Rk.card (Graded.Supply.PkB M q H w Rb nA))) : ℕ) = (i : ℕ) + w * e := by
  show ((Rk.rk (pkbE M q H w Rb nA (Graded.Bank.BatchW.portA e i))) : ℕ) = _
  have h : pkbE M q H w Rb nA (Graded.Bank.BatchW.portA e i) = Sum.inl (e, i) := rfl
  rw [h]
  simp only [Rk.rk_inl, Rk.rk_pair, Rk.rk_fin, Rk.card_fin]

lemma rk_pkb_portB (e : Fin (Graded.Supply.nEv q H)) (i : Fin w) :
    ((Rk.rk (Graded.Bank.BatchW.portB e i : Graded.Supply.PkB M q H w Rb nA) :
      Fin (Rk.card (Graded.Supply.PkB M q H w Rb nA))) : ℕ) =
      Graded.Supply.nEv q H * w + ((i : ℕ) + w * e) := by
  show ((Rk.rk (pkbE M q H w Rb nA (Graded.Bank.BatchW.portB e i))) : ℕ) = _
  have h : pkbE M q H w Rb nA (Graded.Bank.BatchW.portB e i) = Sum.inr (Sum.inl (e, i)) := rfl
  rw [h]
  simp only [Rk.rk_inr, Rk.rk_inl, Rk.rk_pair, Rk.rk_fin, Rk.card_fin, Rk.card_prod]

lemma rk_pkb_ind (a : Fin M) :
    ((Rk.rk (Graded.Bank.BatchW.ind a : Graded.Supply.PkB M q H w Rb nA) :
      Fin (Rk.card (Graded.Supply.PkB M q H w Rb nA))) : ℕ) =
      Graded.Supply.nEv q H * w + (Graded.Supply.nEv q H * w + a) := by
  show ((Rk.rk (pkbE M q H w Rb nA (Graded.Bank.BatchW.ind a))) : ℕ) = _
  have h : pkbE M q H w Rb nA (Graded.Bank.BatchW.ind a) = Sum.inr (Sum.inr (Sum.inl a)) := rfl
  rw [h]
  simp only [Rk.rk_inr, Rk.rk_inl, Rk.rk_fin, Rk.card_fin, Rk.card_prod]

end PkB

/-! The other wire types of the supply are rankings of sums and products of `Fin` types and of
bit strings, found by instance search: the registers `Reg`, the registers `RegNL` other than the
outer label (`Supply/Terminal.lean`), the bank's own wires `PkS` and all wires `PkW` of the
layout. -/

example (L q H w : ℕ) : Rk (Graded.Supply.Reg L q H w) := inferInstance
example (q H w : ℕ) : Rk (Graded.Supply.RegNL q H w) := inferInstance
example (q H w Rb nA : ℕ) : Rk (Graded.Supply.PkS q H w Rb nA) := inferInstance
example (Lx M q H w Rb nA : ℕ) : Rk (Graded.Supply.PkW Lx M q H w Rb nA) := inferInstance

end Supply

end Gen

end Graded
