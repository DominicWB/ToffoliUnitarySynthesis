import GradedSynthesis.Gen.GenXRoot
import GradedSynthesis.Gen.GenXSum
import GradedSynthesis.Gen.DscAnnCost
import GradedSynthesis.Gen.DscFamCost

/-!
# The cost of the annotation and of the lookups of the emitted description (Theorem 2.2)

The emitted description `GX.genX` first annotates the returned programs (`GX.annLX`: one
annotation `Dsc.annC` per program and the default) and reads them by label (`GX.xsRX`: the
program index `progIdx` of the label's rank, then a lookup in the list):

* `progIdxR_cost_le`: the program index of a rank below `2^Z` costs at most `5 cB Z`;
* `xsRX_cost_le`: a lookup costs at most `5 cB Z + r + 2` at the rank `r`;
* **`annLX_cost_le`**: the annotation of the `2^{k+1}` programs and of the default costs at most
  `B + (k + 1) cB (k + 2) + 2^{k+1} (B + 1)` when every annotation costs at most `B`;
* `FamCostOK`: the invariant of the families of the recursion: the label widths, the inner label
  `λ` of the depth and a bound `G h` on the cost of every evaluation at the height `h`;
  **`famCostOK_child`**: the child families inherit it when `G` grows by the overhead `childB`
  of a level (`Dsc.childF_cost_le`); **`famCostOK_root`**: the family of the root call has it.
-/

namespace Graded

namespace Gen

open Exec Graded.Level Graded.Level.Pub Graded.Depth Graded.Upper Graded.Round

namespace GX

/-- **The program index of a rank below `2^Z`** costs at most `5 cB Z`. -/
lemma progIdxR_cost_le {Z r : ℕ} (hr : r + 2 < 2 ^ Z) : (progIdxR r).cost ≤ 5 * cB Z := by
  have hr' : r < 2 ^ Z := by omega
  have h2 : 2 < 2 ^ Z := by omega
  have ht : r / 2 < 2 ^ Z := lt_of_le_of_lt (Nat.div_le_self _ _) hr'
  have hb : r % 2 < 2 ^ Z := lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by omega)
  have ht2 : 2 * (r / 2) < 2 ^ Z := lt_of_le_of_lt (Nat.mul_div_le r 2) hr'
  have c1 : cN r 2 ≤ cB Z := cN_le_cB hr' h2
  have c2 : cN 2 (r / 2) ≤ cB Z := cN_le_cB h2 ht
  have c3 : cN (r % 2) 0 ≤ cB Z := cN_le_cB hb (by positivity)
  have c4 : cN (2 * (r / 2)) 1 ≤ cB Z := cN_le_cB ht2 (by omega)
  unfold progIdxR
  simp only [cost_bind, modC_cost, divC_cost, mulC_cost, eqN_cost, modC_val, divC_val, mulC_val]
  split
  · simp only [addN_cost]; omega
  · simp only [cost_pure]; omega

/-- **A lookup of an annotated program by the rank of its label** costs at most
`5 cB Z + r + 2`. -/
lemma xsRX_cost_le {N Z r : ℕ} (A : ATrN N × List (ATrN N)) (hr : r + 2 < 2 ^ Z) :
    (xsRX A r).cost ≤ 5 * cB Z + (r + 2) := by
  have h1 := progIdxR_cost_le hr
  have h2 := Bank.nthC_cost_le A.1 A.2 (progIdxR r).val
  have h3 : (progIdxR r).val ≤ r + 1 := by rw [progIdxR_val]; omega
  simp only [xsRX, cost_bind]
  omega

/-- **The cost of the annotation of the returned programs**: every annotation at most `B`. -/
lemma annLX_cost_le (R : Dsc.PlanR) (N p : ℕ) (o : Algo.Out N) {B : ℕ}
    (hB : ∀ j, (annX R N o j).cost ≤ B) :
    (annLX R N p o).cost ≤ B + (kOf p + 1) * cB (kOf p + 2) + 2 ^ (kOf p + 1) * (B + 1) := by
  have h1 := hB 0
  have h2 : (pow2C (kOf p + 1)).cost ≤ (kOf p + 1) * cB (kOf p + 2) := pow2C_cost_le _
  have h3 := mapC_cost_le (annX R N o) (List.range (2 ^ (kOf p + 1))) (B := B)
    (fun a _ => hB a)
  rw [List.length_range] at h3
  simp only [annLX, cost_bind, pow2C_val, cost_pure]
  omega

section Fam

variable {l : ℕ} (F : SeedFamily l)

/-- **The cost invariant of the families of the recursion**: at the height `h` the label widths
are the root's, the inner label width is `λ_{k+1-h}`, and every evaluation of the family on
valid ranks costs at most `G h`. -/
def FamCostOK (Lr Lc : ℕ) (G : ℕ → ℕ) (h Lr' Lc' Li : ℕ) (d : Dsc.Fam F h) : Prop :=
  Lr' = Lr ∧ Lc' = Lc ∧ h ≤ kk l + 1 ∧ Li = unL (dLab (plan l)) (kk l) 0 (kk l + 1 - h) ∧
    ∀ r c i v, r < 2 ^ Lr → c < 2 ^ Lc → i < 2 ^ Li → v < 2 ^ (plan l).Lin h →
      (d r c i v).cost ≤ G h

/-- The inner labels of the recursion grow by `Lin (h + 1) + 1` per level. -/
lemma unL_succ_level {h : ℕ} (hh : h ≤ kk l) :
    unL (dLab (plan l)) (kk l) 0 (kk l + 1 - h) =
      Lch (plan l) h (unL (dLab (plan l)) (kk l) 0 (kk l + 1 - (h + 1))) := by
  have e1 : kk l + 1 - h = (kk l - h) + 1 := by omega
  have e2 : kk l + 1 - (h + 1) = kk l - h := by omega
  have e3 : kk l - (kk l - h) = h := by omega
  rw [e1, e2, unL, e3, CallRec.Lch_eq]

/-- **The child families inherit the cost invariant** when the bound grows by the overhead of a
level. -/
theorem famCostOK_child (hl : 4095 ≤ l) {R : Dsc.PlanR} (hR : R.OK (plan l)) {Z c : ℕ}
    {G : ℕ → ℕ} {Lr Lc : ℕ}
    (hG : ∀ h Li, h ≤ kk l → Li ≤ l + 1 →
      G (h + 1) + Dsc.childB Li ((plan l).Lin (h + 1)) (hcL l h) (hcL l h + jcL l h) c (cB Z) ≤
        G h)
    (hC : ∀ h, h ≤ kk l → R.CostAt (plan l) c h)
    (hC1 : ∀ h, h ≤ kk l → (R.LinR (h + 1)).cost ≤ c)
    (hZ : ∀ h, h ≤ kk l → Dsc.cellN (plan l) h < 2 ^ Z)
    (hL : ∀ h Li, h ≤ kk l → Li ≤ l + 1 → Li + (plan l).Lin (h + 1) + 1 < Z)
    (h Lr' Lc' Li : ℕ) (d : Dsc.Fam F (h + 1)) (i : Fin (2 ^ hcL l h))
    (hd : FamCostOK F Lr Lc G (h + 1) Lr' Lc' Li d) :
    FamCostOK F Lr Lc G h Lr' Lc' (Lch (plan l) h Li) (Dsc.childF F R h Lr' Lc' Li d i) := by
  obtain ⟨e1, e2, hh, hLi, hcost⟩ := hd
  have hh' : h ≤ kk l := by omega
  have hLi' : Li ≤ l + 1 := hLi ▸ CallRec.unL_le hl (by omega)
  refine ⟨e1, e2, by omega, ?_, fun r cc y v hr hc hy hv => ?_⟩
  · rw [unL_succ_level hh', hLi]
  · have h1 := Dsc.childF_cost_le F hR (Z := Z) h Lr' Lc' Li d i r cc y v (hC h hh') (hC1 h hh')
      (hZ h hh') (hL h Li hh' hLi') hy hv
      (fun i' v' hi hv' => hcost r cc i' v' hr hc hi hv')
    exact h1.trans (hG h Li hh' hLi')

/-- **The family of the root call has the cost invariant** with the bound
`(L + 4) cB Z + 5 cB Z + 2^L + 1` at the root. -/
theorem famCostOK_root {N : ℕ} (p : ℕ) (A : ATrN N × List (ATrN N)) {Z : ℕ} {G : ℕ → ℕ}
    (hZ : kOf p + 1 + 1 < Z)
    (hG : (kOf p + 1 + 4) * cB Z + (5 * cB Z + (2 ^ (kOf p + 1) + 1)) ≤
      G (kk (Algo.X.lN N) + 1)) :
    FamCostOK (walshFam (Algo.X.lN N)) ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) G
      (kk (Algo.X.lN N) + 1) ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) 0
      (famX p A) := by
  refine ⟨rfl, rfl, le_rfl, by simp [unL], fun r c i v hr hc _ _ => ?_⟩
  have hLZ : 2 ^ (kOf p + 1) + 1 < 2 ^ Z := by
    have h1 : 2 ^ (kOf p + 1 + 1) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (kOf p + 1 + 1) = 2 * 2 ^ (kOf p + 1) := by rw [pow_succ]; ring
    have h3 := Nat.one_le_two_pow (n := kOf p + 1)
    omega
  have h := Dsc.rootF_cost_le (walshFam (Algo.X.lN N)) (Z := Z)
    (cx := 5 * cB Z + (2 ^ (kOf p + 1) + 1)) (kOf p + 1) (xsRX A) r c i v hZ hr hc
    (fun y hy => (xsRX_cost_le (Z := Z) A (by omega)).trans (by omega))
  exact h.trans hG

end Fam

end GX

end Gen

end Graded
