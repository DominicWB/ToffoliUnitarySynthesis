import GradedSynthesis.Algo.SuppliedCounts
import GradedSynthesis.Algo.AlignX

/-! Public plan, ranks, placements and sizes at the label width of a finite list. -/

set_option synthInstance.maxSize 65536

namespace Graded.Algo.X.Paid

open Exec Round Depth Gen Gen.BinSel Upper Level.Pub

/-- This parameter is used only in proofs, to reuse the public size estimates. -/
def param (m : ℕ) := BinSel.pB (labB m)

lemma param_pos (m : ℕ) : 1 ≤ param m := one_le_pB (one_le_labB m)

lemma param_width (m : ℕ) : kOf (param m) = labB m := kOf_pB (one_le_labB m)

def labelC (m : ℕ) : Cnt ℕ := do
  let n ← clogC m
  let l ← subC n 1
  maxC 1 l

theorem labelC_val (m : ℕ) : (labelC m).val = labB m := by
  simp only [labelC, val_bind, clogC_val, subC_val, maxC_val, labB, labL]

/-- A convenient uniform bit bound for input conversion. -/
def base (N k m : ℕ) := 2 ^ qOf N + m + 2 ^ k + 2
def width (N k m : ℕ) := 2 * base N k m + 16

lemma width_spec (N k m : ℕ) :
    N + 13 ≤ width N k m ∧ m + 2 ≤ width N k m ∧ k + 1 ≤ width N k m ∧
    2 ^ k ≤ width N k m ∧ lN N + 2 ≤ width N k m ∧
    2 ^ (labB m + 1) + 2 ≤ width N k m ∧ labB m + 2 ≤ width N k m := by
  have := Upper.le_two_pow_qOf N
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have hq : qOf N < 2 ^ qOf N := Nat.lt_two_pow_self
  have hl : labB m + 1 < 2 ^ (labB m + 1) := Nat.lt_two_pow_self
  have ht := two_pow_labB_le m
  rw [Crude.lN_eq]
  unfold width base
  omega

lemma labelC_cost {m W : ℕ} (h : m + 2 ≤ W) :
    (labelC m).cost ≤ 3 * W * cB W + 2 * cB W := by
  have hc := clogC_cost_le (n := m) (Z := m) Nat.lt_two_pow_self
  have he : Nat.clog 2 m ≤ m := (Nat.clog_le_iff_le_pow (by norm_num)).2 Nat.lt_two_pow_self.le
  have hw : W < 2 ^ W := Nat.lt_two_pow_self
  have h1 := cN_le_cB (show Nat.clog 2 m < 2 ^ W by omega) (show 1 < 2 ^ W by omega)
  have h2 := cN_le_cB (show 1 < 2 ^ W by omega) (show Nat.clog 2 m - 1 < 2 ^ W by omega)
  have h3 : (m + 1) * (3 * cB (m + 1)) ≤ 3 * W * cB W := by
    rw [← mul_assoc, mul_comm (m+1)]
    exact Nat.mul_le_mul (by omega) (cB_mono (by omega))
  simp only [labelC, cost_bind, clogC_val, subC_cost, subC_val, maxC_cost]
  omega

structure Layout where
  reader : Dsc.PlanR
  rank : ℕ → ℕ → ℕ → ℕ → InvG.IRk
  place : ℕ → InvG.IPl
  root : Root.SelN
  sizes : List (List InvG.ISz)

/-- Compute both index ranges once and share the inner range across heights.
The three closures capture the paid plan and grid. Each actual invocation of
the rank closure includes its own iwnC charge, as in rkIX. -/
noncomputable def layoutAt (q l : ℕ) : Cnt Layout := do
  let D ← Plan.planSetupC q
  let leaf ← Plan.leafParC q
  let g := leaf.2.1
  let L ← addN l 1
  let c ← divC L 2
  let r ← subC L c
  let nh ← addN D.top 1
  let ni ← addN q 2
  let hs ← Gen.rangeC nh
  let inner ← Gen.rangeC ni
  let S ← Root.selNC D g q l
  let T ← mapC (fun h => mapC (fun i => IL.iszC D g q h r c i) inner) hs
  tick 3
  pure ⟨Plan.planR D, fun h a b i => InvG.IRk.pre (IL.iwnC D g q h a b i) IL.irkN,
    Plan.planI D, S, T⟩

noncomputable def layout (N l : ℕ) : Cnt Layout := do
  let q ← qOfC N
  layoutAt q l

noncomputable def reference (N p : ℕ) : Layout :=
  ⟨GX.RX N, rkIX N, GX.plIX N, (sizesXC N p).val.1, (sizesXC N p).val.2⟩

lemma pub_top (N : ℕ) : (GX.pubX N).top = kk (lN N) := by
  rw [GX.pubX, Plan.planSetupC_val]
  rfl

theorem layout_val (N p : ℕ) : (layout N (kOf p)).val = reference N p := by
  rw [layout, val_bind, qOfC_val, ← Crude.lN_eq]
  have e : (Plan.planSetupC (lN N)).val.top = kk (lN N) := pub_top N
  simp only [layoutAt, val_bind, addN_val, divC_val, subC_val,
    Gen.rangeC_val', val_pure, e]
  rfl

/-- Identify the actual closures and both kinds of size records with the indexed
objects used by the package generator at this specific label width. -/
theorem layout_spec (N m : ℕ) :
    (layout N (labelC m).val).val.reader = GX.RX N ∧
    (layout N (labelC m).val).val.rank = rkIX N ∧
    (layout N (labelC m).val).val.place = GX.plIX N ∧
    (layout N (labelC m).val).val.root = Root.SelN.of (qOf N) (labB m) ∧
    (layout N (labelC m).val).val.sizes = (sizesXC N (param m)).val.2 := by
  rw [labelC_val, ← param_width m, layout_val, reference, sizesXC_val]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The three public setup charges in setupX, without a target or a search. -/
noncomputable def publicCost (N p : ℕ) :=
  (Plan.planSetupC (lN N)).cost + (Plan.leafParC (lN N)).cost + (sizesXC N p).cost

theorem public_poly : PolyNP publicCost := by
  have hP0 : PolyNP fun N _ => (Gen.Plan.planSetupC (lN N)).cost := by
    refine PolyNP.mono (PolyNP.mul (PolyNP.const ((2 ^ 20 * (sc.q + sharpK + 2)) ^
      Gen.Plan.kP sc.q)) (PolyNP.pow PolyNP.two_pow_lN (Gen.Plan.kP sc.q))) fun N _ _ _ => ?_
    exact Gen.Plan.planSetupC_cost_le (hlN N)
  exact PolyNP.add (PolyNP.add hP0 leafPar_poly) sizesX_poly

theorem layout_cost_eq (N p : ℕ) :
    (layout N (kOf p)).cost = publicCost N p + (qOfC N).cost +
      Exec.cN (kOf p) 1 + Exec.cN (kOf p + 1) 2 + Exec.cN (kOf p + 1) ((kOf p + 1) / 2) +
      Exec.cN (kk (lN N)) 1 + Exec.cN (lN N) 2 +
      (Gen.rangeC (kk (lN N) + 1)).cost + (Gen.rangeC (lN N + 2)).cost + 3 := by
  rw [layout, cost_bind, qOfC_val, ← Crude.lN_eq]
  simp only [layoutAt, cost_bind, addN_val, divC_val, subC_val, addN_cost,
    divC_cost, subC_cost, Gen.rangeC_val', cost_tick, cost_pure,
    publicCost, sizesXC, GX.LrX, GX.LcX, gEX, GX.pubX, Plan.planSetupC_val, Plan.planV_top]
  omega

theorem layout_cost {N m W : ℕ} (hn : N + 13 ≤ W) (hq : lN N + 2 ≤ W)
    (hl : labB m + 2 ≤ W) :
    (layout N (labB m)).cost ≤ publicCost N (param m) + 5 * W * cB W + 5 * cB W + 3 := by
  have h := layout_cost_eq N (param m)
  rw [param_width] at h
  rw [h]
  have hw : W < 2 ^ W := Nat.lt_two_pow_self
  have ht := kk_le_self (lN N)
  have h1 := cN_le_cB (show labB m < 2 ^ W by omega) (show 1 < 2 ^ W by omega)
  have h2 := cN_le_cB (show labB m + 1 < 2 ^ W by omega) (show 2 < 2 ^ W by omega)
  have h3 := cN_le_cB (show labB m + 1 < 2 ^ W by omega)
    (show (labB m + 1) / 2 < 2 ^ W by omega)
  have h4 := cN_le_cB (show kk (lN N) < 2 ^ W by omega) (show 1 < 2 ^ W by omega)
  have h5 := cN_le_cB (show lN N < 2 ^ W by omega) (show 2 < 2 ^ W by omega)
  have h6 := (Gen.rangeC_cost_le' (show kk (lN N) + 1 < 2 ^ W by omega)).trans
    (Nat.mul_le_mul_right (cB W) (show kk (lN N) + 1 ≤ W by omega))
  have h7 := (Gen.rangeC_cost_le' (show lN N + 2 < 2 ^ W by omega)).trans
    (Nat.mul_le_mul_right (cB W) hq)
  have h8 : (qOfC N).cost ≤ 3 * W * cB W :=
    (qOfC_cost_le N).trans (Nat.mul_le_mul (by omega) (cB_mono hn))
  rw [mul_assoc 5 W]
  rw [mul_assoc 3 W] at h8
  omega

end Graded.Algo.X.Paid
