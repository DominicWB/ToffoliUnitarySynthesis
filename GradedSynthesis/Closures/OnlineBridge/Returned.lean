import GradedSynthesis.Closures.OnlineBridge.Regression
import GradedSynthesis.Closures.SelBin.PaidSelGen

open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
namespace Graded.Algo.X.Bridge
open Exec Gen Gen.BinSel Upper Round Depth Sec5 Paid SizeCount

theorem paid_aligned {l : ℕ} (hl : 4095 ≤ l) {E : ℕ} (he : eB l (kk l + 1) ≤ E)
    {A : Mat (shp l) (kk l + 1)} (ha : Inv E A) {X : TX l (kk l + 1)}
    (hx : (searchOps hl E).rep (kk l + 1) X A) {P : ℕ} (hp : 1 ≤ P) (r : ℕ) :
    let run := payCells (corrX hl he P X r)
    (∀ zs, Rnd.Outs run (some zs) → zs.length = P ∧ CorrW hl E A zs ∧
      ∀ x ∈ zs.map Prod.fst, WFDesc (kk l + 1) x) ∧
    Rnd.prob run (fun o => o = none) ≤ (1 / 2) ^ r ∧
    Rnd.ecost run ≤ 1202 * ((2 ^ l + P + E + 2 : ℕ) : ℝ) ^ 379 + P := by
  obtain ⟨ho,hf,_,hc⟩ := prop72X_list hl he ha hx hp r
  dsimp only
  refine ⟨fun zs hz => ?_, by rw [payCells_prob]; exact hf, ?_⟩
  · rw [payCells_outs] at hz
    exact ⟨(ho zs hz).1, (ho zs hz).2, listX_wf (stageOps (hl := hl) he)
      (capL l P) P hx ha (zs := zs) (r := r) hz⟩
  · rw [payCells_ecost]
    refine add_le_add hc (Rnd.ex_le_of_outs _ ?_)
    rintro (_ | zs) hz
    · exact Nat.cast_le.mpr (Nat.zero_le _)
    · exact Nat.cast_le.mpr (ho zs hz).1.le

set_option maxHeartbeats 1500000 in
/-- The actual finite list from the paid procedure, in order, for every positive
stage count. The nonempty proof, all leaf validity proofs and block semantics
are conclusions of the composition. -/
theorem returned_supplied :
    ∃ C K : ℕ, ∀ (N k P r : ℕ) (M : InMat ((shp (lN N)).dim (kk (lN N) + 1)))
      (zs : List (Entry (lN N))) (t : List Bool),
      2 ≤ N → 1 ≤ P → ‖M.val‖ ≤ 2⁻¹ ^ 10 →
      Rnd.Outs (corrections (hlN N) P M r) (some zs) → t.length = P * 2 ^ k * 2 →
      let xs : List (Program N) := zs.map Prod.fst
      zs.length = P ∧ CorrW (hlN N) (Er (lN N) 0 M.size) (tgtIn M) zs ∧
      (∀ x ∈ xs, WFDesc (kk (lN N) + 1) x) ∧ ∃ hx : xs ≠ [],
    let m := xs.length
    let μ := modes k m t
    let c := binCircL N k m μ (asOut N xs (xs.head hx))
    let a := compileList N k xs hx t
    a.val.1 = xs.map (canonBX (hl := hlN N)) ∧
    List.Forall₂ (fun B x => RepX (eB (lN N) (kk (lN N) + 1)) B
      (trIS (Fin (qOf N)) (hlN N) (eDataX _ (hlN N))
        (Precision.progBlock (Level.KX.unit x)))) a.val.1 xs ∧
    (decodeList (lN N) xs).cost ≤ m * ((2 ^ qOf N) ^ 296 + 1) ∧
    m ≤ 2 ^ Nat.clog 2 m ∧
    Prg.circ LRule.sem a.val.2 = c.map (numL N k m) ∧ Function.Injective (numL N k m) ∧
    c.Elem ∧ Implements c (cleanEmb (Fin k ⊕ (Fin (Nat.clog 2 m) ⊕ RL N)) (TL N k m))
      (Precision.binSel (fun j : Fin xs.length => Level.KX.unit xs[j.val]) μ) ∧
    ∀ ω : List Bool,
      (controller (wcBL N k m) a.val.2 ω).val = (c.map (numL N k m)).run ω ∧
      a.cost + Prg.size LRule.sem a.val.2 + (controller (wcBL N k m) a.val.2 ω).cost ≤
        C * (2 ^ qOf N + m + 2 ^ k + 2) ^ K := by
  obtain ⟨C, K, H⟩ := Paid.supplied_spec
  refine ⟨C, K, fun N k P r M zs t hn hp hm h ht => ?_⟩
  obtain ⟨hlen, hc, hw⟩ := paid_admissible (hlN N) M hm hp r zs h
  let xs : List (Program N) := zs.map Prod.fst
  have hmapped : (zs.map Prod.fst).length = P := by rw [List.length_map, hlen]
  have he : xs.length = P := hmapped
  have hx : xs ≠ [] := List.ne_nil_of_length_pos (he.symm ▸ hp)
  exact ⟨hlen, hc, hw, hx, H N k xs hx t hn (by rw [he]; exact ht) hw⟩

end Graded.Algo.X.Bridge
