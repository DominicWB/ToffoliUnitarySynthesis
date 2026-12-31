import GradedSynthesis.Algo.ImplTrade
import GradedSynthesis.Algo.ImplementedX

/-! Shared immutable loop indices. Charge each increment and the storage of every index. -/
namespace Graded.Algo.X.Bridge
open Exec Round Depth Upper Gen

def indices (n : ℕ) : Cnt (List ℕ) := do
  let is ← Gen.rangeC n
  tick n
  pure is

theorem indices_val (n : ℕ) : (indices n).val = List.range n := by
  simp only [indices, val_bind, rangeC_val', val_pure]

theorem indices_cost (n : ℕ) : (indices n).cost = (Gen.rangeC n).cost + n := by
  simp only [indices, cost_bind, cost_tick, cost_pure, Nat.add_zero]

lemma indices_poly {f : ℕ → ℕ → ℕ} (hf : PolyNP f) :
    PolyNP fun N p => (indices (f N p)).cost := by
  refine PolyNP.mono (PolyNP.add (PolyNP.mul hf (PolyNP.cB hf)) hf) fun N p _ _ => ?_
  rw [indices_cost]
  exact Nat.add_le_add_right (rangeC_cost_le' Nat.lt_two_pow_self) _

/-- Materialize the inner indices once even when there is more than one height. -/
noncomputable def table (N p : ℕ) (hs is : List ℕ) :
    Cnt (Root.SelN × List (List InvG.ISz)) := do
  let s ← Root.selNC (GX.pubX N) (gEX N) (lN N) (kOf p)
  let t ← mapC (fun h => mapC (fun i => IL.iszC (GX.pubX N) (gEX N) (lN N) h
    (GX.LrX p) (GX.LcX p) i) is) hs
  pure (s, t)

theorem table_eq (N p : ℕ) :
    table N p (indices (kk (lN N) + 1)).val (indices (lN N + 2)).val = sizesXC N p := by
  rw [indices_val, indices_val]
  rfl

/-- A single implementation serves the ordinary and binary paths. -/
noncomputable def annotations (R : Dsc.PlanR) (N l : ℕ) (o : Out N) (is : List ℕ) :
    Cnt (GX.ATrN N × List (GX.ATrN N)) := do
  let a ← GX.annX R N o 0
  let _ ← pow2C (l+1)
  let t ← mapC (GX.annX R N o) is
  pure (a,t)

theorem annotations_binary (R : Dsc.PlanR) (N l : ℕ) (o : Out N) :
    annotations R N l o (indices (2 ^ (l + 1))).val = BinSel.annLB R N l o := by
  rw [indices_val]
  unfold annotations BinSel.annLB
  have eq {α : Type} {x y : Cnt α} (hv : x.val = y.val) (hc : x.cost = y.cost) : x = y := by
    cases x; cases y; congr
  apply eq <;> simp only [cost_bind, val_bind, pow2C_val]

theorem annotations_ordinary (R : Dsc.PlanR) (N p : ℕ) (o : Out N) :
    annotations R N (kOf p) o (indices (2 ^ (kOf p + 1))).val = GX.annLX R N p o :=
  annotations_binary R N (kOf p) o

noncomputable def batch (R : Dsc.PlanR) (N l : ℕ) (o : Out N) (G : ℕ) (is : List ℕ) :
    Cnt (GX.ATrN N × List (GX.ATrN N)) := do
  let a ← GX.annX R N o G
  let _ ← pow2C (l+1)
  let js ← mapC (fun j => addN G j) is
  let t ← mapC (GX.annX R N o) js
  pure (a,t)

/-- Every offset uses the same paid range. This includes the sole batch at offset zero. -/
theorem annotations_batch (R : Dsc.PlanR) (N l : ℕ) (o : Out N) (G : ℕ) :
    batch R N l o G (indices (2 ^ (l + 1))).val = BatchD.annLG R N l o G := by
  rw [indices_val]
  unfold batch BatchD.annLG
  have eq {α : Type} {x y : Cnt α} (hv : x.val = y.val) (hc : x.cost = y.cost) : x = y := by
    cases x; cases y; congr
  apply eq <;> simp only [cost_bind, val_bind, pow2C_val]

def tableFee (N : ℕ) :=
  (indices (kk (lN N) + 1)).cost + (indices (lN N + 2)).cost

def ordinaryFee (N p : ℕ) := tableFee N + (indices (2 ^ (kOf p + 1))).cost

def tradeFee (N p : ℕ) := tableFee N + (indices (2 ^ Batch.bOf N p)).cost

lemma table_poly : PolyNP fun N _ => tableFee N :=
  PolyNP.add (indices_poly (PolyNP.add GX.poly_kk (PolyNP.const 1)))
    (indices_poly (PolyNP.add PolyNP.lN (PolyNP.const 2)))

theorem ordinary_poly : PolyNP ordinaryFee :=
  PolyNP.add table_poly (indices_poly PolyNP.two_pow_L)

theorem trade_poly : PolyNP tradeFee :=
  PolyNP.add table_poly (indices_poly (f := fun N p => 2 ^ Batch.bOf N p)
    (PolyNP.mono PolyNP.two_pow_L fun N p _ _ => BatchD.two_pow_bOf_le N p))

theorem standalone_indices (m : ℕ) :
    (indices (2 ^ (BinSel.labB m + 1))).cost ≤ (2*m+4) * cB (2*m+4) + (2*m+4) := by
  have h := BinSel.two_pow_labB_le m
  rw [indices_cost]
  exact Nat.add_le_add ((rangeC_cost_le' (h.trans_lt Nat.lt_two_pow_self)).trans
    (Nat.mul_le_mul_right _ h)) h

/-- The additional fee is paid once, before trials begin, even on a failed truncation. -/
def charge (f : ℕ → ℕ → ℕ) (a : ImplAlg) : ImplAlg :=
  fun N p M r => Rnd.tick (f N p) (a N p M r)

theorem ordinary_with_ranges {alg : ImplAlg} {wc : ℕ → ℕ → ℕ}
    (ha : ImplSpecNP alg wc) {f : ℕ → ℕ → ℕ} (hf : PolyNP f) :
    ImplSpecNP (charge f alg) wc := by
  obtain ⟨C, W, k, hc, hw, H⟩ := ha
  obtain ⟨D, j, hd, J⟩ := hf.real
  refine ⟨C+D, W, k+j, by positivity, hw, fun N p M hn hp U hu hm => ?_⟩
  obtain ⟨he, hfail, ⟨K,hK⟩, hout⟩ := H N p M hn hp U hu hm
  refine ⟨fun r => ?_, hfail, ⟨K, fun r => ?_⟩, fun r d h => ?_⟩
  · rw [charge, Rnd.ecost_tick]
    have h1 : (1 : ℝ) ≤ ((N+p+M.size+2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N+p+M.size+2)
    rw [add_mul]
    have a := (he r).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1 (Nat.le_add_right k j)) hc.le)
    have b := (J N p M.size hn hp).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1 (Nat.le_add_left j k)) hd)
    linarith
  · rw [charge, charge, Rnd.bind_tick, hK]
  · obtain ⟨hs, he', hsem⟩ := hout r d h
    have h1 : (1 : ℝ) ≤ ((N+p+2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N+p+2)
    have up := mul_le_mul (show C ≤ C+D by linarith)
      (pow_le_pow_right₀ h1 (Nat.le_add_right k j)) (by positivity) (by positivity)
    exact ⟨hs.trans up, fun ω => (he' ω).trans up, hsem⟩

theorem trade_with_ranges {alg : ImplAlg} {wc : ℕ → ℕ → ℕ}
    (ha : ImplTradeSpec alg wc tBat batX BatchD.numBat) {f : ℕ → ℕ → ℕ} (hf : PolyNP f) :
    ImplTradeSpec (charge f alg) wc tBat batX BatchD.numBat := by
  refine ⟨ha.1, ?_⟩
  obtain ⟨C, W, k, hc, hw, H⟩ := ha.2
  obtain ⟨D, j, hd, J⟩ := hf.real
  refine ⟨C+D, W, k+j, by positivity, hw, fun N p M hn hp U hu hm => ?_⟩
  obtain ⟨he, hfail, ⟨K,hK⟩, hout⟩ := H N p M hn hp U hu hm
  refine ⟨fun r => ?_, hfail, ⟨K, fun r => ?_⟩, fun r d h => ?_⟩
  · rw [charge, Rnd.ecost_tick]
    have h1 : (1 : ℝ) ≤ ((N+p+M.size+2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N+p+M.size+2)
    rw [add_mul]
    have a := (he r).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1 (Nat.le_add_right k j)) hc.le)
    have b := (J N p M.size hn hp).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1 (Nat.le_add_left j k)) hd)
    linarith
  · rw [charge, charge, Rnd.bind_tick, hK]
  · obtain ⟨hs, he', hsem⟩ := hout r d h
    have h1 : (1 : ℝ) ≤ ((N+p+2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N+p+2)
    have up := mul_le_mul (show C ≤ C+D by linarith)
      (pow_le_pow_right₀ h1 (Nat.le_add_right k j)) (by positivity) (by positivity)
    exact ⟨hs.trans up, fun ω => (he' ω).trans up, hsem⟩

theorem ordinary_spec : ImplSpecNP (charge ordinaryFee (implX rkIX)) wcX :=
  ordinary_with_ranges implX_specNP ordinary_poly

theorem trade_spec :
    ImplTradeSpec (charge tradeFee (implT rkIX)) BatchD.wcT tBat batX BatchD.numBat :=
  trade_with_ranges implT_spec trade_poly

end Graded.Algo.X.Bridge
