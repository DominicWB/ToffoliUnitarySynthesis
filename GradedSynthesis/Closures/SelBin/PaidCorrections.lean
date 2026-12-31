import GradedSynthesis.Algo.AlignX

/-! Input size reduction and reservation of the returned list spine. -/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Algo.X.Paid

open Exec Round Depth

variable {l : ℕ}

/-- Scan a signed numerator, increment the exponent and compare the lengths. -/
def dyWidth (x : Dy) : Cnt ℕ := do
  let w ← (⟨x.num.natAbs.size, Exec.cN x.num.natAbs 0⟩ : Cnt ℕ)
  let e ← addN x.exp 1
  maxC w e

def entryWidth (x : DyC) : Cnt ℕ := do
  let a ← dyWidth x.re
  let b ← dyWidth x.im
  maxC a b

lemma dyWidth_val (x : Dy) : (dyWidth x).val = x.size := by
  simp only [dyWidth, val_bind, addN_val, maxC_val, Dy.size]

lemma entryWidth_val (x : DyC) : (entryWidth x).val = x.size := by
  simp only [entryWidth, val_bind, dyWidth_val, maxC_val, DyC.size]

lemma dyWidth_cost {x : Dy} {S : ℕ} (h : x.size ≤ S) :
    (dyWidth x).cost ≤ 3 * cB S := by
  unfold Dy.size at h
  have hs : S < 2 ^ S := Nat.lt_two_pow_self
  have hn : x.num.natAbs < 2 ^ S := Nat.size_le.mp (by omega)
  have h1 := cN_le_cB hn (show 0 < 2 ^ S by omega)
  have h2 := cN_le_cB (show x.exp < 2 ^ S by omega) (show 1 < 2 ^ S by omega)
  have h3 := cN_le_cB (show x.num.natAbs.size < 2 ^ S by omega)
    (show x.exp + 1 < 2 ^ S by omega)
  simp only [dyWidth, cost_bind, addN_cost, addN_val, maxC_cost]
  omega

lemma entryWidth_cost {x : DyC} {S : ℕ} (h : x.size ≤ S) :
    (entryWidth x).cost ≤ 7 * cB S := by
  unfold DyC.size at h
  have hs : S < 2 ^ S := Nat.lt_two_pow_self
  have a := dyWidth_cost (show x.re.size ≤ S by omega)
  have b := dyWidth_cost (show x.im.size ≤ S by omega)
  have c := cN_le_cB (show x.re.size < 2 ^ S by omega) (show x.im.size < 2 ^ S by omega)
  simp only [entryWidth, cost_bind, dyWidth_val, maxC_cost]
  omega

/-- One loop step and one counted comparison for every element, including the first. -/
def scan : (n : ℕ) → (Fin n → Cnt ℕ) → Cnt ℕ
  | 0, _ => pure 0
  | n+1, f => do
    let x ← f 0
    let y ← scan n (fun i => f i.succ)
    tick 1
    maxC x y

lemma scan_le {S : ℕ} : ∀ n (f : Fin n → Cnt ℕ),
    (scan n f).val ≤ S ↔ ∀ i, (f i).val ≤ S
  | 0, _ => by simp [scan]
  | n+1, f => by
    simp only [scan, val_bind, maxC_val, max_le_iff, scan_le n]
    exact ⟨fun h i => Fin.cases h.1 h.2 i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

lemma scan_cost {S B : ℕ} : ∀ n (f : Fin n → Cnt ℕ),
    (∀ i, (f i).val ≤ S) → (∀ i, (f i).cost ≤ B) →
    (scan n f).cost ≤ n * (B + cB S + 1)
  | 0, _, _, _ => by simp [scan]
  | n+1, f, hs, hb => by
    have t := scan_cost n (fun i => f i.succ) (fun i => hs i.succ) (fun i => hb i.succ)
    have hS : S < 2 ^ S := Nat.lt_two_pow_self
    have hc := cN_le_cB ((hs 0).trans_lt hS)
      (((scan_le n (fun i => f i.succ)).2 (fun i => hs i.succ)).trans_lt hS)
    simp only [scan, cost_bind, cost_tick, maxC_cost, Nat.succ_mul]
    have := hb 0
    omega

def inputWidth {n : ℕ} (M : InMat n) : Cnt ℕ :=
  scan n fun i => scan n fun j => entryWidth (M i j)

theorem inputWidth_val {n : ℕ} (M : InMat n) : (inputWidth M).val = M.size := by
  have h : ∀ S, (inputWidth M).val ≤ S ↔ M.size ≤ S := by
    intro S
    simp only [inputWidth, scan_le, entryWidth_val, InMat.size, Finset.sup_le_iff,
      Finset.mem_univ, forall_const, Prod.forall]
  exact le_antisymm ((h _).2 le_rfl) ((h _).1 le_rfl)

theorem inputWidth_cost {n : ℕ} (M : InMat n) :
    (inputWidth M).cost ≤ n * (n * (7 * cB M.size + cB M.size + 1) + cB M.size + 1) := by
  refine scan_cost _ _ (fun i => (scan_le _ _).2 fun j => ?_) (fun i => ?_)
  · rw [entryWidth_val]
    exact M.size_le i j
  · refine scan_cost _ _ (fun j => ?_) (fun j => entryWidth_cost (M.size_le i j))
    rw [entryWidth_val]
    exact M.size_le i j

/-- The output consists of references to the already computed triples. Reserve one
cell per stage and a terminator once. In stagesXL a failed tail returns none and
Option.map allocates no cons on any failed trial. -/
def extra (P : ℕ) {n : ℕ} (M : InMat n) := (inputWidth M).cost + (P + 1)

theorem extra_le (hl : 4095 ≤ l) (P : ℕ) (M : InMat ((shp l).dim (kk l + 1))) :
    extra P M ≤ Zb l P M.size ^ 190 := by
  have h := inputWidth_cost M
  have hZ := hZ2 hl P M.size
  have hd : Pb (Zb l P M.size) ((shp l).dim (kk l + 1)) 1 :=
    Pb.le (dim_root hl).le (p2l hl P M.size)
  have hc := pB hl P M.size (pS (l := l) P M.size)
  have h1 := pc hl P M.size (c := 1) (by norm_num)
  have h7 := pc hl P M.size (c := 7) (by norm_num)
  have row := hd.mul ((((h7.mul hc).add hZ hc).add hZ h1))
  have mat := hd.mul ((row.add hZ hc).add hZ h1)
  exact (Nat.add_le_add_right h (P + 1)).trans
    (Pb.mono (hZ1 hl P M.size) (mat.add hZ ((pp hl P M.size).add hZ h1)) (by norm_num))

noncomputable def runAt (hl : 4095 ≤ l) (P : ℕ)
    (M : InMat ((shp l).dim (kk l + 1))) (S r : ℕ) :=
  let A : Cnt (TX l (kk l + 1)) := do
    let E ← ErC l 0 S
    tab2C _ _ fun a b => dyNumC E (M a b)
  Rnd.tick (A.cost + (capLC l P).cost)
    (corrX hl (E := Er l 0 S) (le_max_right _ _) P A.val r)

noncomputable def corrections (hl : 4095 ≤ l) (P : ℕ)
    (M : InMat ((shp l).dim (kk l + 1))) (r : ℕ) :=
  Rnd.tick (extra P M) (runAt hl P M (inputWidth M).val r)

theorem corrections_eq (hl : 4095 ≤ l) (P : ℕ)
    (M : InMat ((shp l).dim (kk l + 1))) (r : ℕ) :
    corrections hl P M r = Rnd.tick (extra P M) (corrIn hl P M r) := by
  rw [corrections, inputWidth_val]
  rfl

/-- For `l ≥ 4095`, `‖M.val‖ ≤ 2⁻¹⁰` and any positive number of corrections.
The failure bound is geometric. Both cost estimates hold uniformly in the truncation. -/
theorem corrections_spec (hl : 4095 ≤ l) (M : InMat ((shp l).dim (kk l + 1)))
    (hM : ‖M.val‖ ≤ 2⁻¹ ^ 10) {P : ℕ} (hP : 1 ≤ P) (r : ℕ) :
    (∀ zs, Rnd.Outs (corrections hl P M r) (some zs) →
      zs.length = P ∧ CorrW hl (Er l 0 M.size) (tgtIn M) zs) ∧
    Rnd.prob (corrections hl P M r) (fun o => o = none) ≤ (1 / 2) ^ r ∧
    Rnd.ecost (corrections hl P M r) ≤ 1205 * ((Zb l P M.size ^ 190 : ℕ) : ℝ) ∧
    Rnd.ecost (corrections hl P M r) ≤ 1205 * ((2 ^ l + P + M.size + 2 : ℕ) : ℝ) ^ 1140 := by
  rw [corrections_eq]
  obtain ⟨ho, hf, hc, -⟩ := prop72X hl M hM hP r
  have h : (extra P M : ℝ) ≤ ((Zb l P M.size ^ 190 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (extra_le hl P M)
  have hcost' : Rnd.ecost (Rnd.tick (extra P M) (corrIn hl P M r)) ≤
      1205 * ((Zb l P M.size ^ 190 : ℕ) : ℝ) := by
    rw [Rnd.ecost_tick]
    linarith
  refine ⟨ho, hf, hcost', hcost'.trans ?_⟩
  have hT : Zb l P M.size ^ 190 ≤ (2 ^ l + P + M.size + 2) ^ 1140 := by
    calc Zb l P M.size ^ 190 ≤ ((2 ^ l + P + M.size + 2) ^ 6) ^ 190 :=
          Nat.pow_le_pow_left (Zb_le_pow l P M.size) 190
      _ = (2 ^ l + P + M.size + 2) ^ 1140 := by rw [← pow_mul]
  have hT' : ((Zb l P M.size ^ 190 : ℕ) : ℝ) ≤ ((2 ^ l + P + M.size + 2 : ℕ) : ℝ) ^ 1140 := by
    exact_mod_cast hT
  linarith

/-- This result holds under the hypotheses of `Graded.Algo.X.Paid.oneTarget`. The single-target case, with the exact dyadic clean block and next target. -/
theorem oneTarget (hl : 4095 ≤ l) (M : InMat ((shp l).dim (kk l + 1)))
    (hM : ‖M.val‖ ≤ 2⁻¹ ^ 10) (r : ℕ) :
    (∀ zs, Rnd.Outs (corrections hl 1 M r) (some zs) →
      ∃ z, zs = [z] ∧ CorrW hl (Er l 0 M.size) (tgtIn M) [z]) ∧
    Rnd.prob (corrections hl 1 M r) (fun o => o = none) ≤ (1 / 2) ^ r ∧
    Rnd.ecost (corrections hl 1 M r) ≤ 1205 * ((2 ^ l + 1 + M.size + 2 : ℕ) : ℝ) ^ 1140 := by
  obtain ⟨ho, hf, -, hc⟩ := corrections_spec hl M hM (P := 1) le_rfl r
  refine ⟨fun zs h => ?_, hf, hc⟩
  obtain ⟨hlen, hw⟩ := ho zs h
  match zs with
  | [] => simp at hlen
  | [z] => exact ⟨z, rfl, hw⟩
  | _ :: _ :: _ => simp at hlen

/-- The charged reservation exactly covers a counted cons for every returned
triple and one terminator, with no copying of the referenced matrices. -/
theorem spine_paid (hl : 4095 ≤ l) (M : InMat ((shp l).dim (kk l + 1)))
    (hM : ‖M.val‖ ≤ 2⁻¹ ^ 10) {P : ℕ} (hP : 1 ≤ P) (r : ℕ)
    (zs : List (FDesc (walshFam l) (kk l + 1) × BXX l × TX l (kk l + 1)))
    (h : Rnd.Outs (corrections hl P M r) (some zs)) :
    (Gen.mapC (fun z => pure z) zs).val = zs ∧
    extra P M = (inputWidth M).cost + ((Gen.mapC (fun z => pure z) zs).cost + 1) := by
  have hlen := ((corrections_spec hl M hM hP r).1 zs h).1
  simp [Gen.mapC_val, Gen.mapC_cost, extra, hlen]

/-- This result holds under the hypotheses of `Graded.Algo.X.Paid.corrections_indexed`. Every stage of every successful run, indexed by its position in the actual output. -/
theorem corrections_indexed (hl : 4095 ≤ l) (M : InMat ((shp l).dim (kk l + 1)))
    (hM : ‖M.val‖ ≤ 2⁻¹ ^ 10) {P : ℕ} (hP : 1 ≤ P) (r : ℕ)
    (zs : List (FDesc (walshFam l) (kk l + 1) × BXX l × TX l (kk l + 1)))
    (h : Rnd.Outs (corrections hl P M r) (some zs)) (j : ℕ) (hj : j < P)
    (d : FDesc (walshFam l) (kk l + 1) × BXX l × TX l (kk l + 1)) :
    let E := Er l 0 M.size
    let R := Precision.resid (tgtIn M) (fun i => decBlock hl (zs.getD i d).1)
    let z := zs.getD j d
    ‖decBlock hl z.1 - R j‖ ≤ 2⁻¹ ^ 10 / 4 ∧
      z.2.1 = canonBE (hl := hl) (E := E) z.1 ∧
      RepX (E + 1) z.2.1 (decBlock hl z.1) ∧
      (searchOps hl E).rep (kk l + 1) z.2.2 (R (j + 1)) ∧ Inv E (R (j + 1)) := by
  obtain ⟨hlen, hw⟩ := (corrections_spec hl M hM hP r).1 zs h
  exact corrW_resid d zs _ hw j (hlen.symm ▸ hj)

end Graded.Algo.X.Paid
