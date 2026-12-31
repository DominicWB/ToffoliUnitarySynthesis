import GradedSynthesis.Gen.DscTab
import GradedSynthesis.Gen.DscFamCost

/-!
# The cost of the description tables (Theorem 2.2)

Cost lemmas for the tables of `Gen/DscTab.lean`, from a bound `cd` on the cost of the family at
the labels read and the bound `c` on the plan families (`PlanR.CostAt`), with the size conditions
`bankN`, `sizeN` of `Gen/DscAnnCost.lean`:

* `sdTR_cost_le`: a bit of a seed table costs the family and `Li + Lin + 6` operations;
* `supDB`: a bit of a triple matrix read from a family; `QIR_cost_le`: an entry of `QI`, the
  bound `8 cB + bankB` of the packed matrix of the supply; `QIloopB`, `QIloopC_cost_le`: the loops
  of the table, `2^{Lr} 2^{Lc} 2^{Li} m²` entries (`m = 2 Rb w`); `QItabB`, `QItabR_cost_le`: the
  table of the correction rule, the loops and the numbers;
* `rootFR_cost_le`: an entry of the root matrices, the numbers of the supply and `bankB`;
* `callF0R_cost_le`: an entry of the lookup matrix of a leaf-level call.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Gen

namespace Dsc

open Exec Graded.Round Graded.Level Graded.Sec5 Graded.Prog

/-- The cost bound of a bit of a triple matrix read from a family (`supGR` with the programs of
a family of cost at most `cd`): the label, the program, the slot and the entry. -/
def supDB (c cd cb H w : ℕ) : ℕ := 2 * c + 2 * cb + cd + 2 * cb + (H + w + w + 3)

/-- The cost of five nested loops over the ranks. -/
lemma mapC5_cost_le {α : Type} (f : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt α) (n₁ n₂ n₃ n₄ B : ℕ)
    (h : ∀ a b c i j, a < n₁ → b < n₂ → c < n₃ → i < n₄ → j < n₄ → (f a b c i j).cost ≤ B) :
    (mapC (fun a => mapC (fun b => mapC (fun c => mapC (fun i => mapC (fun j => f a b c i j)
      (Gen.rangeC n₄).val) (Gen.rangeC n₄).val) (Gen.rangeC n₃).val) (Gen.rangeC n₂).val)
      (Gen.rangeC n₁).val).cost ≤ n₁ * (n₂ * (n₃ * (n₄ * (n₄ * (B + 1) + 1) + 1) + 1) + 1) :=
  mapC_range_cost_le _ n₁ _ fun a ha => mapC_range_cost_le _ n₂ _ fun b hb =>
    mapC_range_cost_le _ n₃ _ fun c hc => mapC_range_cost_le _ n₄ _ fun i hi =>
      mapC_range_cost_le _ n₄ _ fun j hj => h a b c i j ha hb hc hi hj

section TabCost

variable {l : ℕ} (F : SeedFamily l) {R : PlanR} {P : Plan l}

/-- **The cost of a bit of a seed table**: the parts of the child label, the program of the
family, two comparisons and the bit. -/
theorem sdTR_cost_le (hR : R.OK P) {Z c cd : ℕ} (h Li : ℕ) (d : Fam F (h + 1)) (i r cc y k : ℕ)
    (hC1 : (R.LinR (h + 1)).cost ≤ c) (hL : Li + P.Lin (h + 1) + 1 < Z)
    (hy : y < 2 ^ (Li + P.Lin (h + 1) + 1)) (hi : i < 2 ^ Z)
    (hd : ∀ i' v', i' < 2 ^ Li → v' < 2 ^ P.Lin (h + 1) → (d r cc i' v').cost ≤ cd) :
    (sdTR F R h Li d i r cc y k).cost ≤ cd + c + (Li + P.Lin (h + 1) + 6) * cB Z + 1 := by
  have hyZ : y < 2 ^ Z := lt_trans hy (Nat.pow_lt_pow_right (by norm_num) hL)
  have hch := chLabC_cost_le (Li := Li) (Ln := P.Lin (h + 1)) (y := y) hL hyZ
  have hz := chLabC_val' Li (P.Lin (h + 1)) y
  have hz1 : (chLabC Li (P.Lin (h + 1)) y).val.1 = y % 2 ^ Li := by rw [hz]
  have hz2 : (chLabC Li (P.Lin (h + 1)) y).val.2.1 = y / 2 ^ Li % 2 ^ P.Lin (h + 1) := by rw [hz]
  have hz3 : (chLabC Li (P.Lin (h + 1)) y).val.2.2 = y / 2 ^ Li / 2 ^ P.Lin (h + 1) := by rw [hz]
  have hI := Nat.two_pow_pos Li
  have hN := Nat.two_pow_pos (P.Lin (h + 1))
  have hdc := hd (chLabC Li (P.Lin (h + 1)) y).val.1 (chLabC Li (P.Lin (h + 1)) y).val.2.1
    (by rw [hz1]; exact Nat.mod_lt _ hI) (by rw [hz2]; exact Nat.mod_lt _ hN)
  have c3 : cN (chLabC Li (P.Lin (h + 1)) y).val.2.2 1 ≤ cB Z := cN_le_cB (by
    rw [hz3]; exact lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)) hyZ)
    (by have : (2 : ℕ) ^ 1 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega); omega)
  have c4 : cN i 0 ≤ cB Z := cN_le_cB hi (Nat.two_pow_pos Z)
  simp only [sdTR, cost_bind, hR.Lin, eqN_cost, cost_tick, cost_pure]
  have e : (Li + P.Lin (h + 1) + 6) * cB Z = (Li + P.Lin (h + 1) + 4) * cB Z + 2 * cB Z := by
    ring
  omega

/-- **The cost of a bit of a triple matrix read from a family.** -/
lemma supGR_fam_cost_le (hR : R.OK P) {Z c cd : ℕ} (h : ℕ) (nodeR : ℕ → Cnt (ATr F (h + 1)))
    (hC : R.CostAt P c h) (hZ : bankN P h < 2 ^ Z)
    (hd : ∀ v, v < 2 ^ P.Lin (h + 1) → (nodeR v).cost ≤ cd) {a p e x y : ℕ}
    (ha : a < (P.sp h).M) (hp : p < (P.sp h).q * (P.sp h).q) (he : e < Hn l h)
    (hx : x < P.wid h) (hy : y < P.wid h) :
    (supGR F R h (2 ^ P.gI h) nodeR a p e x y).cost ≤ supDB c cd (cB Z) (Hn l h) (P.wid h) := by
  unfold bankN at hZ
  have q2 := Nat.two_pow_pos (P.Lin (h + 1))
  have q3 := Nat.two_pow_pos (hcL l h)
  have hgL : 2 ^ P.gI h ≤ 2 ^ P.Lin (h + 1) := Nat.pow_le_pow_right (by norm_num)
    (show P.gI h ≤ P.gI h + P.kI h by omega)
  have hL1 : 2 ^ P.Lin (h + 1) = 2 ^ P.gI h * 2 ^ P.kI h := by rw [← pow_add]; rfl
  have h2 : (2 : ℕ) < 2 ^ Z := by omega
  have hg := hC.encG a ha
  have hen := hC.enc p hp
  have hgv : (R.encGR h a).val < 2 ^ P.gI h := by
    rw [show (R.encGR h a).val = (R.encGR h (⟨a, ha⟩ : Fin (P.sp h).M)).val from rfl,
      hR.encG h ⟨a, ha⟩]
    exact rk_bits_lt _
  have hkv : (R.encR h p).val < 2 ^ P.kI h := by
    have e := hR.enc h (Rk.unrk ⟨p, hp⟩)
    rw [Rk.rk_unrk] at e
    rw [show (R.encR h p).val = (R.encR h (⟨p, hp⟩ : Fin (Rk.card
      (Fin (P.sp h).q × Fin (P.sp h).q)))).val from rfl, e]
    exact rk_bits_lt _
  have hkL : 2 ^ P.kI h ≤ 2 ^ P.Lin (h + 1) := Nat.pow_le_pow_right (by norm_num)
    (show P.kI h ≤ P.gI h + P.kI h by omega)
  have hsum : (R.encGR h a).val + 2 ^ P.gI h * (R.encR h p).val < 2 ^ P.Lin (h + 1) := by
    have := Nat.mul_le_mul_left (2 ^ P.gI h) (show (R.encR h p).val + 1 ≤ 2 ^ P.kI h by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have hl := labC_cost_le R (Z := Z) (cP := c) h (2 ^ P.gI h) a p hg hen (by omega) (by omega)
    (by omega)
  have hv := labC_val_lt hR h a p ha hp
  have hs := supGR_cost_le F R (Z := Z) h (2 ^ P.gI h) nodeR a p e x y hl (hd _ hv) (by omega)
    (by omega) h2
  unfold supDB
  omega

/-- **The cost of an entry of the matrix of the consumed phase state of an invocation**
(`ISup.QI`): the packed matrix of the supply (`Supply.packedQR_cost_le`) whose triple bits are
read from the family (at most `cd` at the inner labels of the alternatives). -/
theorem QIR_cost_le (hR : R.OK P) {Z c cd : ℕ} (h : ℕ) (d : Fam F (h + 1)) (r cc i p p' : ℕ)
    (hC : R.CostAt P c h) (hZ : bankN P h < 2 ^ Z)
    (hd : ∀ v, v < 2 ^ P.Lin (h + 1) → (d r cc i v).cost ≤ cd)
    (hp : p < (P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)
    (hp' : p' < (P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h) :
    (QIR F R h d r cc i (P.sp h).M (P.sp h).Rb (P.wid h) (P.sp h).q (Hn l h) (2 ^ P.gI h) p
      p').cost ≤ 8 * cB Z + bankB (P.sp h).M (Supply.nEv (P.sp h).q (Hn l h)) (P.sp h).q c
        (supDB c cd (cB Z) (Hn l h) (P.wid h)) (cB Z) := by
  have hZ' := hZ
  unfold bankN at hZ'
  have q2 := Nat.two_pow_pos (P.Lin (h + 1))
  have q3 := Nat.two_pow_pos (hcL l h)
  unfold QIR bankB
  refine (Supply.packedQR_cost_le (Z := Z) (P.sp h).M (P.sp h).Rb (P.wid h) (P.sp h).q (Hn l h)
    (R.mR h) _ 0 p p' c (supDB c cd (cB Z) (Hn l h) (P.wid h)) (by omega)
    (fun a t ha ht => ?_) (fun a s e x y ha hs he hx hy => ?_) hp hp').trans (by omega)
  · have e := hR.m h ⟨a, ha⟩ ⟨t, ht⟩
    simp only at e
    rw [e]
    exact ⟨hC.m a t ha ht, Fin.isLt _, Fin.isLt _⟩
  · exact supGR_fam_cost_le F hR h (d r cc i) hC hZ hd ha hs he hx hy

/-- The cost bound of the loops of the table of the correction rule: `2^{Lr} 2^{Lc} 2^{Li} m²`
entries of cost at most `E`, and the ranges. -/
def QIloopB (Lr Lc Li m E cb : ℕ) : ℕ :=
  2 ^ Lr * cb + 2 ^ Lc * cb + 2 ^ Li * cb + m * cb +
    2 ^ Lr * (2 ^ Lc * (2 ^ Li * (m * (m * (E + 1) + 1) + 1) + 1) + 1)

/-- The cost bound of the table of the correction rule of an invocation: the numbers of the
supply, the powers and the loops (`m = 2 Rb w`). -/
def QItabB (Lr Lc Li hc g m E c cb : ℕ) : ℕ :=
  5 * c + (hc + 2) * cb + g * cb + 2 * cb + Lr * cb + Lc * cb + Li * cb +
    QIloopB Lr Lc Li m E cb

/-- The cost of the loops of the table of the correction rule. -/
theorem QIloopC_cost_le (hR : R.OK P) {Z c cd : ℕ} (h Lr Lc Li : ℕ) (d : Fam F (h + 1))
    (hC : R.CostAt P c h) (hZ : bankN P h < 2 ^ Z) (hL : Lr + Lc + Li + 1 < Z)
    (hd : ∀ r cc i v, r < 2 ^ Lr → cc < 2 ^ Lc → i < 2 ^ Li → v < 2 ^ P.Lin (h + 1) →
      (d r cc i v).cost ≤ cd) :
    (QIloopC F R h d (P.sp h).M (P.sp h).Rb (P.wid h) (P.sp h).q (Hn l h) (2 ^ P.gI h) (2 ^ Lr)
      (2 ^ Lc) (2 ^ Li) ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)).cost ≤
      QIloopB Lr Lc Li ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)
        (8 * cB Z + bankB (P.sp h).M (Supply.nEv (P.sp h).q (Hn l h)) (P.sp h).q c
          (supDB c cd (cB Z) (Hn l h) (P.wid h)) (cB Z)) (cB Z) := by
  have hZ' := hZ
  unfold bankN at hZ'
  have q2 := Nat.two_pow_pos (P.Lin (h + 1))
  have q3 := Nat.two_pow_pos (hcL l h)
  have hpr : 2 ^ Lr < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpc : 2 ^ Lc < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpi : 2 ^ Li < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have r1 := rangeC_cost_le' (n := 2 ^ Lr) (Z := Z) hpr
  have r2 := rangeC_cost_le' (n := 2 ^ Lc) (Z := Z) hpc
  have r3 := rangeC_cost_le' (n := 2 ^ Li) (Z := Z) hpi
  have r4 := rangeC_cost_le' (n := (P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h) (Z := Z)
    (by omega)
  have hm := mapC5_cost_le (fun a b cc i j => QIR F R h d a b cc (P.sp h).M (P.sp h).Rb
    (P.wid h) (P.sp h).q (Hn l h) (2 ^ P.gI h) i j) (2 ^ Lr) (2 ^ Lc) (2 ^ Li)
    ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h) _
    (fun a b cc i j ha hb hc hi hj => QIR_cost_le F hR h d a b cc i j hC hZ
      (fun v hv => hd a b cc v ha hb hc hv) hi hj)
  simp only [QIloopC, cost_bind]
  unfold QIloopB
  omega

/-- **The cost of the table of the correction rule of an invocation** (`CRule.ofAbs` layout). -/
theorem QItabR_cost_le (hR : R.OK P) {Z c cd : ℕ} (h Lr Lc Li : ℕ) (d : Fam F (h + 1))
    (hC : R.CostAt P c h) (hZ : bankN P h < 2 ^ Z) (hL : Lr + Lc + Li + 1 < Z)
    (hd : ∀ r cc i v, r < 2 ^ Lr → cc < 2 ^ Lc → i < 2 ^ Li → v < 2 ^ P.Lin (h + 1) →
      (d r cc i v).cost ≤ cd) :
    (QItabR F R h Lr Lc Li d).cost ≤ QItabB Lr Lc Li (hcL l h) (P.gI h)
      ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)
      (8 * cB Z + bankB (P.sp h).M (Supply.nEv (P.sp h).q (Hn l h)) (P.sp h).q c
        (supDB c cd (cB Z) (Hn l h) (P.wid h)) (cB Z)) c (cB Z) := by
  have hZ' := hZ
  unfold bankN at hZ'
  have q2 := Nat.two_pow_pos (P.Lin (h + 1))
  have q3 := Nat.two_pow_pos (hcL l h)
  have hhc : hcL l h + 1 < Z := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1
    (show 2 ^ (hcL l h + 1) < 2 ^ Z from by rw [pow_succ]; omega)
  have hg : P.gI h < Z := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1
    (show 2 ^ P.gI h < 2 ^ Z from by
      have : 2 ^ P.gI h ≤ 2 ^ P.Lin (h + 1) := Nat.pow_le_pow_right (by norm_num)
        (show P.gI h ≤ P.gI h + P.kI h by omega)
      omega)
  have p1 := pow2C_cost_le' (Z := Z) (k := P.gI h) (by omega)
  have p2 := pow2C_cost_le' (Z := Z) (k := Lr) (by omega)
  have p3 := pow2C_cost_le' (Z := Z) (k := Lc) (by omega)
  have p4 := pow2C_cost_le' (Z := Z) (k := Li) (by omega)
  have hH := Gen.Level.HnR_cost_le (Z := Z) h (hcL l h) (by omega) (by omega) (by omega)
  have hHv := Gen.Level.HnR_val l h
  have c1 : cN (P.sp h).Rb (P.wid h) ≤ cB Z := cN_le_cB (by
    have := Nat.le_mul_of_pos_right (P.sp h).Rb (P.wid_pos h); omega) (by
    have := Nat.le_mul_of_pos_left (P.wid h) (P.Rb_pos h); omega)
  have c2 : cN ((P.sp h).Rb * P.wid h) ((P.sp h).Rb * P.wid h) ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have hlp := QIloopC_cost_le F hR h Lr Lc Li d hC hZ hL hd
  have w1 := hC.wid
  have m1 := hC.M
  have q1 := hC.q
  have g1 := hC.gI
  have b1 := hC.Rb
  simp only [QItabR, cost_bind, pow2C_val, mulC_cost, mulC_val, addN_cost, addN_val, hR.wid,
    hR.M, hR.q, hR.gI, hR.Rb, hHv]
  unfold QItabB
  omega

/-- **The cost of an entry of the matrices of the root phase states** (`RtSel.rootFm`): the
numbers of the supply and an entry of the dense bank matrix whose triple bits are read from the
family (at most `cd` at the inner labels). -/
theorem rootFR_cost_le (hR : R.OK P) {Z c cd : ℕ} (h : ℕ) (d : Fam F (h + 1)) (r cc k k' : ℕ)
    (hC : R.CostAt P c h) (hZ : bankN P h < 2 ^ Z)
    (hd : ∀ v, v < 2 ^ P.Lin (h + 1) → (d r cc 0 v).cost ≤ cd)
    (hk : k < P.wid (h + 1)) (hk' : k' < P.wid (h + 1)) :
    (rootFR F R h d r cc k k').cost ≤ 3 * c + (hcL l h + 2) * cB Z + 4 * cB Z + c +
      P.gI h * cB Z + bankB (P.sp h).M (Supply.nEv (P.sp h).q (Hn l h)) (P.sp h).q c
        (supDB c cd (cB Z) (Hn l h) (P.wid h)) (cB Z) := by
  have hZ' := hZ
  unfold bankN at hZ'
  have q2 := Nat.two_pow_pos (P.Lin (h + 1))
  have q3 := Nat.two_pow_pos (hcL l h)
  have hhc : hcL l h + 1 < Z := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1
    (show 2 ^ (hcL l h + 1) < 2 ^ Z from by rw [pow_succ]; omega)
  have hg : P.gI h < Z := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1
    (show 2 ^ P.gI h < 2 ^ Z from by
      have : 2 ^ P.gI h ≤ 2 ^ P.Lin (h + 1) := Nat.pow_le_pow_right (by norm_num)
        (show P.gI h ≤ P.gI h + P.kI h by omega)
      omega)
  have p1 := pow2C_cost_le' (Z := Z) (k := P.gI h) (by omega)
  have hH := Gen.Level.HnR_cost_le (Z := Z) h (hcL l h) (by omega) (by omega) (by omega)
  have hHv := Gen.Level.HnR_val l h
  have hnv := Supply.nEvR_cost_le (Z := Z) (P.sp h).q (Hn l h) (by omega)
  have hb := bankMatR_cost_le (Z := Z) (P.sp h).M (Supply.nEv (P.sp h).q (Hn l h)) (P.wid h)
    (P.sp h).q (P.sp h).Rb (Hn l h) (R.mR h) (supGR F R h (2 ^ P.gI h) (d r cc 0)) c
    (supDB c cd (cB Z) (Hn l h) (P.wid h)) rfl (by omega)
    (fun a t ha ht => by
      have e := hR.m h ⟨a, ha⟩ ⟨t, ht⟩
      simp only at e
      rw [e]
      exact ⟨hC.m a t ha ht, Fin.isLt _, Fin.isLt _⟩)
    (fun a p e x y ha hp he hx hy => supGR_fam_cost_le F hR h (d r cc 0) hC hZ hd ha hp he hx hy)
    hk hk'
  have w1 := hC.wid
  have m1 := hC.M
  have q1 := hC.q
  have g1 := hC.gI
  simp only [rootFR, cost_bind, pow2C_val, hR.wid, hR.M, hR.q, hR.gI, hHv, Supply.nEvR_val]
  unfold bankB at hb ⊢
  omega

/-- **The cost of an entry of the lookup matrix consumed by a leaf-level call**: the powers, the
padded table and one bit of a leaf string (the family at most `cd` at the addresses). -/
theorem callF0R_cost_le (hR : R.OK P) {Z cd : ℕ} (d : Fam F 0) (r cc i p p' : ℕ)
    (hZ : sizeN P 0 < 2 ^ Z) (hd : ∀ a, a < 2 ^ P.Lin 0 → (d r cc i a).cost ≤ cd)
    (hp : p < P.wid 0) (hp' : p' < P.wid 0) :
    (callF0R F R d r cc i p p').cost ≤
      P.ah * cB Z + P.al * cB Z + cB Z + (4 * cB Z + (2 * cB Z + (cd + 1))) := by
  have hZ' := hZ
  simp only [sizeN, cellN] at hZ'
  have q1 := Nat.two_pow_pos (hcL l 0 + jcL l 0)
  have q2 := Nat.two_pow_pos (P.Lin 0)
  have q4 := Nat.two_pow_pos P.al
  have q5 := Nat.two_pow_pos P.ah
  have hL0 : 2 ^ P.Lin 0 = 2 ^ P.ah * 2 ^ P.al := by rw [← pow_add]; rfl
  have hLZ : P.ah + P.al < Z := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1
    (show 2 ^ (P.ah + P.al) < 2 ^ Z from by
      have : 2 ^ P.Lin 0 = 2 ^ (P.ah + P.al) := rfl
      omega)
  have hah : 2 ^ P.ah ≤ 2 ^ P.Lin 0 :=
    Nat.pow_le_pow_right (by norm_num) (show P.ah ≤ P.ah + P.al by omega)
  have hal : 2 ^ P.al ≤ 2 ^ P.Lin 0 :=
    Nat.pow_le_pow_right (by norm_num) (show P.al ≤ P.ah + P.al by omega)
  have p2 := pow2C_cost_le' (Z := Z) (k := P.ah) (by omega)
  have p3 := pow2C_cost_le' (Z := Z) (k := P.al) (by omega)
  have c1 : cN (2 ^ P.al) (KL l) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have ht := tableMatFR_cost_le' (Z := Z) (2 ^ P.ah) (2 ^ P.al * KL l) (KL l)
    (XorLk.tabZR (callF0F F d r cc i (2 ^ P.ah)) 0) p p' (2 * cB Z + (cd + 1)) (by omega)
    (fun hr' hs' => by
      have hK : 0 < KL l := by
        rcases Nat.eq_zero_or_pos (KL l) with h0 | h0
        · rw [h0, Nat.mul_zero] at hs'; omega
        · exact h0
      have hβ : p' / KL l < 2 ^ P.al := (Nat.div_lt_iff_lt_mul hK).2 hs'
      have hsK := Nat.div_le_self p' (KL l)
      have hpa : 2 ^ P.ah * (p' / KL l) + 2 ^ P.ah ≤ 2 ^ P.ah * 2 ^ P.al := by
        have := Nat.mul_le_mul_left (2 ^ P.ah) (show p' / KL l + 1 ≤ 2 ^ P.al by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        exact this
      have d1 : cN (2 ^ P.ah) (p' / KL l) ≤ cB Z := cN_le_cB (by omega) (by omega)
      have d2 : cN p (2 ^ P.ah * (p' / KL l)) ≤ cB Z := cN_le_cB (by omega) (by omega)
      have d3 := hd (p + 2 ^ P.ah * (p' / KL l)) (by omega)
      simp only [XorLk.tabZR, callF0F, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val,
        leafDR_cost]
      omega)
  simp only [callF0R, cost_bind, pow2C_val, mulC_cost, mulC_val, hR.ah, hR.al]
  unfold XorLk.lkFR
  omega

end TabCost

end Dsc

end Gen

end Graded
