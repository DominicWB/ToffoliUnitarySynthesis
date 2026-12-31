import GradedSynthesis.Gen.DscFam
import GradedSynthesis.Gen.DscAnnCost

/-!
# The cost of the counted families of annotated programs (Theorem 2.2)

Cost lemmas for the families of `Gen/DscFam.lean`:

* `chLabC_cost_le`: the parts of a child label of `Li + Ln + 1` bits, `(Li + Ln + 4)` operations;
* `rootF_cost_le`: the root family costs the counted program of the label and
  `(L + 4)` operations;
* `childB`, **`childF_cost_le`**: the child family of a time slot costs **the parent family's cost
  plus the explicit overhead** `childB` (the inner label width, the parts of the child label, the
  direction and the colour, and the counted child of the compact table);
* `leafDR_cost`: one bit of a leaf string costs the family and one operation.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Gen

namespace Dsc

open Exec Graded.Round Graded.Level Graded.Sec5 Graded.Prog

/-- The parts of a child label as numbers: the remainder, the middle digits, the quotient. -/
lemma chLabC_val' (Li Ln y : ℕ) :
    (chLabC Li Ln y).val = (y % 2 ^ Li, y / 2 ^ Li % 2 ^ Ln, y / 2 ^ Li / 2 ^ Ln) := by
  simp only [chLabC, val_bind, pow2C_val, modC_val, divC_val, val_pure]

/-- **The cost of the parts of a child label**: two powers and four operations. -/
lemma chLabC_cost_le {Z : ℕ} (Li Ln y : ℕ) (hZ : Li + Ln + 1 < Z) (hy : y < 2 ^ Z) :
    (chLabC Li Ln y).cost ≤ (Li + Ln + 4) * cB Z := by
  have p1 := pow2C_cost_le' (Z := Z) (k := Li) (by omega)
  have p2 := pow2C_cost_le' (Z := Z) (k := Ln) (by omega)
  have hI : 2 ^ Li < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hN : 2 ^ Ln < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have c1 : cN y (2 ^ Li) ≤ cB Z := cN_le_cB hy hI
  have c2 : cN (y / 2 ^ Li) (2 ^ Ln) ≤ cB Z :=
    cN_le_cB (lt_of_le_of_lt (Nat.div_le_self _ _) hy) hN
  simp only [chLabC, cost_bind, pow2C_val, modC_cost, divC_cost, divC_val, cost_pure]
  have e : (Li + Ln + 4) * cB Z = Li * cB Z + Ln * cB Z + 4 * cB Z := by ring
  omega

section FamCost

variable {l : ℕ} (F : SeedFamily l)

/-- **The cost of the root family**: the label of rank `r + 2^{L − ⌊L/2⌋} c` and the counted
program of the label (at most `cx` on the labels of `L` bits). -/
theorem rootF_cost_le {Z cx h : ℕ} (L : ℕ) (xsR : ℕ → Cnt (ATr F h)) (r c i v : ℕ)
    (hZ : L + 1 < Z) (hr : r < 2 ^ (L - L / 2)) (hc : c < 2 ^ (L / 2))
    (hx : ∀ y, y < 2 ^ L → (xsR y).cost ≤ cx) :
    (rootF F L xsR r c i v).cost ≤ (L + 4) * cB Z + cx := by
  have hL : L < 2 ^ Z :=
    lt_trans (Nat.lt_two_pow_self) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hLL : 2 ^ (L - L / 2) * 2 ^ (L / 2) = 2 ^ L := by
    rw [← pow_add]; congr 1; omega
  have hLZ : 2 ^ L < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hrZ : 2 ^ (L - L / 2) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcZ : 2 ^ (L / 2) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hy : r + 2 ^ (L - L / 2) * c < 2 ^ L := by
    have := Nat.mul_le_mul_left (2 ^ (L - L / 2)) (show c + 1 ≤ 2 ^ (L / 2) by omega)
    rw [Nat.mul_add, Nat.mul_one, hLL] at this
    omega
  have h2 : (2 : ℕ) < 2 ^ Z := by
    have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have c1 : cN L 2 ≤ cB Z := cN_le_cB hL h2
  have c2 : cN L (L / 2) ≤ cB Z := cN_le_cB hL (lt_of_le_of_lt (Nat.div_le_self _ _) hL)
  have p1 := pow2C_cost_le' (Z := Z) (k := L - L / 2) (by omega)
  have c3 : cN (2 ^ (L - L / 2)) c ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c4 : cN r (2 ^ (L - L / 2) * c) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have hx' := hx _ hy
  have hm : (L - L / 2) * cB Z ≤ L * cB Z := Nat.mul_le_mul_right _ (by omega)
  simp only [rootF, cost_bind, divC_cost, divC_val, subC_cost, subC_val, pow2C_val, mulC_cost,
    mulC_val, addN_cost, addN_val]
  have e : (L + 4) * cB Z = L * cB Z + 4 * cB Z := by ring
  omega

/-- **The overhead of a child family** over its parent family: the inner label width `c`, the
parts of the child label of `Li + Ln + 1` bits, the direction, the colour (`hc` bits) and the
counted child of the compact table (`n` cell bits). -/
def childB (Li Ln hc n c cb : ℕ) : ℕ :=
  c + (Li + Ln + 4) * cb + cb + (hc * cb + 2 * cb) + kidB n c cb

variable {R : PlanR} {P : Plan l}

/-- **The cost of the child family of a time slot** (Eq. (222)): the cost of the parent family at
the parts of the child label (at most `cd`) **plus the overhead** `childB`. -/
theorem childF_cost_le (hR : R.OK P) {Z c cd : ℕ} (h Lr Lc Li : ℕ) (d : Fam F (h + 1))
    (i : Fin (2 ^ hcL l h)) (r cc y v : ℕ) (hC : R.CostAt P c h)
    (hC1 : (R.LinR (h + 1)).cost ≤ c) (hZ : cellN P h < 2 ^ Z)
    (hL : Li + P.Lin (h + 1) + 1 < Z) (hy : y < 2 ^ (Li + P.Lin (h + 1) + 1))
    (hv : v < 2 ^ P.Lin h)
    (hd : ∀ i' v', i' < 2 ^ Li → v' < 2 ^ P.Lin (h + 1) → (d r cc i' v').cost ≤ cd) :
    (childF F R h Lr Lc Li d i r cc y v).cost ≤
      cd + childB Li (P.Lin (h + 1)) (hcL l h) (hcL l h + jcL l h) c (cB Z) := by
  obtain ⟨hZ2, hn, htop, hh, hLh, hE⟩ := cell_conds (Z := Z) hR hC hZ
  have hyZ : y < 2 ^ Z := lt_trans hy (Nat.pow_lt_pow_right (by norm_num) hL)
  have hch := chLabC_cost_le (Li := Li) (Ln := P.Lin (h + 1)) (y := y) hL hyZ
  have hz := chLabC_val' Li (P.Lin (h + 1)) y
  have hz1 : (chLabC Li (P.Lin (h + 1)) y).val.1 = y % 2 ^ Li := by rw [hz]
  have hz2 : (chLabC Li (P.Lin (h + 1)) y).val.2.1 = y / 2 ^ Li % 2 ^ P.Lin (h + 1) := by rw [hz]
  have hz3 : (chLabC Li (P.Lin (h + 1)) y).val.2.2 = y / 2 ^ Li / 2 ^ P.Lin (h + 1) := by rw [hz]
  have hI := Nat.two_pow_pos Li
  have hN := Nat.two_pow_pos (P.Lin (h + 1))
  have hct : 2 ^ hcL l h < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hi := i.isLt
  have p1 := pow2C_cost_le' (Z := Z) (k := hcL l h) (by omega)
  have c1 : cN (2 ^ hcL l h) 1 ≤ cB Z := cN_le_cB hct (by omega)
  have c2 : cN (2 ^ hcL l h - 1) i ≤ cB Z := cN_le_cB (by omega) (by omega)
  have hvZ : v < 2 ^ Z := by omega
  have hk1 := kidC_cost_le F R (Z := Z) (cE := c) h
    (d r cc (chLabC Li (P.Lin (h + 1)) y).val.1 (chLabC Li (P.Lin (h + 1)) y).val.2.1).val.2.2
    (2 ^ hcL l h - 1 - i) v hZ2 hn htop hh hvZ (by omega) hE
  have hk2 := kidC_cost_le F R (Z := Z) (cE := c) h
    (d r cc (chLabC Li (P.Lin (h + 1)) y).val.1 (chLabC Li (P.Lin (h + 1)) y).val.2.1).val.2.2
    i v hZ2 hn htop hh hvZ (by omega) hE
  have hdc := hd (chLabC Li (P.Lin (h + 1)) y).val.1 (chLabC Li (P.Lin (h + 1)) y).val.2.1
    (by rw [hz1]; exact Nat.mod_lt _ hI) (by rw [hz2]; exact Nat.mod_lt _ hN)
  have c3 : cN (chLabC Li (P.Lin (h + 1)) y).val.2.2 1 ≤ cB Z := cN_le_cB (by
    rw [hz3]; exact lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)) hyZ)
    (by omega)
  simp only [childF, cost_bind, hR.Lin, eqN_cost, eqN_val]
  split_ifs
  · simp only [cost_bind, val_bind, pow2C_val, subC_cost, subC_val]
    unfold childB kidB at *
    omega
  · simp only [cost_bind, cost_pure, val_pure, zero_add]
    unfold childB kidB at *
    omega

/-- The cost of the leaf data: the family and one bit. -/
lemma leafDR_cost (d : Fam F 0) (r c i a k : ℕ) :
    (leafDR F d r c i a k).cost = (d r c i a).cost + 1 := by
  simp only [leafDR, cost_bind, leafBitC_cost]

end FamCost

end Dsc

end Gen

end Graded
