import GradedSynthesis.Gen.DscAnn

/-!
# The cost of the counted annotation (Theorem 2.2)

Cost lemmas for the counted annotation of `Gen/DscAnn.lean`, in the discipline of
`Gen/Core.lean` (operands below `2^Z` cost at most `cB Z` per operation):

* `hornerC_cost_le`, `rkBitsC_cost_le`: Horner's rule, one bit test and two operations per bit;
* `cellC_cost_le`, `kidC_cost_le`: the counted child of a compact table, at most
  `2 cB + n (2 cE + 8 cB) + 1` for `n = hcL + jcL` cell bits and positions `eInR` of cost `cE`;
  `stEntC_cost_le`: an entry of the stored matrices, three lookups;
* `PlanR.CostAt R P c h`: the plan families cost at most `c` at height `h` on the arguments read;
  `cellN`, `bankN`, `sizeN`: **the size conditions**, the numbers handled at a node of height
  `h + 1` (`sizeN P h < 2^Z`);
* `labC_cost_le`, `supGR_cost_le`, `bankMatR_cost_le` (`bankB`: `M nev` placements, each a bank
  lookup and `q + 1` triple bits), `tableMatFR_cost_le'`; `ent1C_cost_le`, `entSC_cost_le`: the
  entries of the stored matrices of a node at height `1` and `h + 2`;
* `matC_zero_cost_le` (`mat0B`), `matC_succ_cost_le` (`matSB`): the stored matrices of a node;
* `nodes l h`: the number of nodes of a description of height `h`; `annC_cost_le`: the
  annotation costs less than `nodes l h · (B + 1)` if every node's matrices cost at most `B`;
* `nodeB S W Mx Nv c Z`: **the per-node polynomial** in the number `S ≥ 2^{hcL}` of slots, the
  widths `W`, the numbers of groups `Mx` and of events `Nv ≥ nEv q (Hn l h)` of the supplies, the
  cost `c` of the plan families and `cB Z` (`matC_cost_le_nodeB`); **`annC_cost_le_unif`**: the
  annotation of a description of height `h` costs less than `nodes l h · (nodeB … + 1)`.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Gen

namespace Dsc

open Exec Graded.Round Graded.Level Graded.Sec5 Graded.Prog

/-! ### Horner's rule -/

/-- **The cost of Horner's rule**: `k` steps, each the test of one bit (at most `cb`) and two
operations, for an accumulator with `2^k (acc + 1) ≤ 2^{Z-1}`. -/
lemma hornerC_cost_le {Z cb : ℕ} (bR : ℕ → Cnt Bool) (hZ : 2 ≤ Z) :
    ∀ (k acc : ℕ), 2 ^ k * (acc + 1) ≤ 2 ^ (Z - 1) → (∀ i, i < k → (bR i).cost ≤ cb) →
      (hornerC bR k acc).cost ≤ k * (cb + 2 * cB Z)
  | 0, acc, _, _ => by simp [hornerC]
  | k + 1, acc, hacc, hb => by
    have hZ1 : 2 ^ (Z - 1) * 2 = 2 ^ Z := by
      rw [← pow_succ]; congr 1; omega
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e1 : 2 ^ (k + 1) * (acc + 1) = 2 ^ k * (2 * acc + 2) := by ring
    have h1 : 2 * acc + 2 ≤ 2 ^ (Z - 1) := by
      rw [e1] at hacc; nlinarith
    have h2 : (2 : ℕ) < 2 ^ Z := by
      have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
      omega
    have c1 : cN 2 acc ≤ cB Z := cN_le_cB h2 (by omega)
    have hbt : ((bR k).val.toNat) ≤ 1 := Bool.toNat_le _
    have c2 : cN (2 * acc) (bR k).val.toNat ≤ cB Z := cN_le_cB (by omega) (by omega)
    have ih := hornerC_cost_le bR hZ k (2 * acc + (bR k).val.toNat)
      (by rw [e1] at hacc; nlinarith) (fun i hi => hb i (by omega))
    have c0 := hb k (by omega)
    simp only [hornerC, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
    nlinarith

/-- **The cost of the counted rank of a bit string** of `n` bits, `n + 1 ≤ Z`. -/
lemma rkBitsC_cost_le {Z cb n : ℕ} (bR : ℕ → Cnt Bool) (hZ : 2 ≤ Z) (hn : n + 1 ≤ Z)
    (hb : ∀ i, i < n → (bR i).cost ≤ cb) : (rkBitsC n bR).cost ≤ n * (cb + 2 * cB Z) :=
  hornerC_cost_le bR hZ n 0 (by
    simp only [zero_add, mul_one]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)) hb

/-! ### The counted child -/

section Child

variable {l : ℕ} (F : SeedFamily l) (R : PlanR)

/-- **The cost of the counted cell of a child**: one comparison above the top height; below it
the two ranks of `hc + jc` bits, each bit one position `eInR` (cost at most `cE`) and at most
three operations. -/
theorem cellC_cost_le {Z cE : ℕ} (hc jc h tr vr : ℕ) (hZ : 2 ≤ Z) (hn : hc + jc + 1 ≤ Z)
    (htop : R.top < 2 ^ Z) (hh : h < 2 ^ Z) (hv : vr < 2 ^ Z) (ht : tr < 2 ^ Z)
    (hE : ¬ R.top < h → ∀ x, x < hc + 2 * jc → (R.eInR h x).cost ≤ cE ∧ (R.eInR h x).val < 2 ^ Z) :
    (cellC R hc jc h tr vr).cost ≤ 2 * cB Z + (hc + jc) * (2 * cE + 8 * cB Z) := by
  have hpn : hc + jc < 2 ^ (hc + jc) := Nat.lt_two_pow_self
  have hpZ : 2 ^ (hc + jc) * 2 ≤ 2 ^ Z := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hn
  have c0 : cN R.top h ≤ cB Z := cN_le_cB htop hh
  simp only [cellC, cost_bind, ltC_cost, ltC_val]
  split_ifs with hc0
  · simp only [cost_pure]
    nlinarith [Nat.zero_le ((hc + jc) * (2 * cE + 8 * cB Z))]
  · have hE := hE (by simpa using hc0)
    have c1 : cN hc jc ≤ cB Z := cN_le_cB (by omega) (by omega)
    have hp := rkBitsC_cost_le (Z := Z) (cb := cE + cB Z) (n := hc + jc) (fun i => do
        let e ← R.eInR h i
        testBitC vr e) hZ hn (fun i hi => by
          obtain ⟨e1, e2⟩ := hE i (by omega)
          simp only [cost_bind, testBitC_cost]
          have := cN_le_cB hv e2
          omega)
    have hq := rkBitsC_cost_le (Z := Z) (cb := cE + 3 * cB Z) (n := hc + jc) (fun i => do
        let c' ← ltC i hc
        if c' then do
          let e ← R.eInR h i
          let b ← testBitC vr e
          let s ← testBitC tr i
          pure (xor b s)
        else do
          let j ← addN jc i
          let e ← R.eInR h j
          testBitC vr e) hZ hn (fun i hi => by
          have d1 : cN i hc ≤ cB Z := cN_le_cB (by omega) (by omega)
          simp only [cost_bind, ltC_cost, ltC_val]
          split_ifs with hi'
          · obtain ⟨e1, e2⟩ := hE i (by omega)
            have d2 := cN_le_cB hv e2
            have d3 : cN tr i ≤ cB Z := cN_le_cB ht (by omega)
            simp only [cost_bind, testBitC_cost, cost_pure]
            omega
          · obtain ⟨e1, e2⟩ := hE (jc + i) (by simp at hi'; omega)
            have d2 := cN_le_cB hv e2
            have d3 : cN jc i ≤ cB Z := cN_le_cB (by omega) (by omega)
            simp only [cost_bind, addN_cost, addN_val, testBitC_cost]
            omega)
    simp only [cost_bind, addN_cost, addN_val, cost_pure]
    nlinarith

lemma childLk_cost {h : ℕ} (ch : Cell (shp l) h → ATr F h) (c : ℕ × ℕ) :
    (childLk F ch c).cost = 1 := rfl

/-- **The cost of the counted child**: the cell and one lookup. -/
theorem kidC_cost_le {Z cE : ℕ} (h : ℕ) (ch : Cell (shp l) h → ATr F h) (tr vr : ℕ)
    (hZ : 2 ≤ Z) (hn : hcL l h + jcL l h + 1 ≤ Z) (htop : R.top < 2 ^ Z) (hh : h < 2 ^ Z)
    (hv : vr < 2 ^ Z) (ht : tr < 2 ^ Z)
    (hE : ¬ R.top < h → ∀ x, x < hcL l h + 2 * jcL l h →
      (R.eInR h x).cost ≤ cE ∧ (R.eInR h x).val < 2 ^ Z) :
    (kidC F R h ch tr vr).cost ≤
      2 * cB Z + (hcL l h + jcL l h) * (2 * cE + 8 * cB Z) + 1 := by
  simp only [kidC, cost_bind, childLk_cost]
  have := cellC_cost_le R (hcL l h) (jcL l h) h tr vr hZ hn htop hh hv ht hE
  omega

lemma leafBitC_cost (x : ATr F 0) (k : ℕ) : (leafBitC F x k).cost = 1 := rfl

end Child

/-- **The cost of an entry of the stored matrices**: three lookups. -/
lemma stEntC_cost_le (ms : List (List (List Bool))) (i r s : ℕ) :
    (stEntC ms i r s).cost ≤ i + r + s + 3 := by
  have h1 := Bank.nthC_cost_le [] ms i
  have h2 := Bank.nthC_cost_le [] (ms.getD i []) r
  have h3 := Bank.nthC_cost_le false ((ms.getD i []).getD r []) s
  simp only [stEntC, cost_bind, Bank.nthC_val]
  omega

/-! ### Cost bounds of the public data and size conditions -/

section Sizes

variable {l : ℕ}

/-- **Cost bounds of the counted public data at height `h`**: every family costs at most `c` at
the arguments read (the positions of the compact addresses only below the top height). -/
structure PlanR.CostAt (R : PlanR) (P : Plan l) (c h : ℕ) : Prop where
  wid : (R.widR h).cost ≤ c
  gI : (R.gIR h).cost ≤ c
  Lin : (R.LinR h).cost ≤ c
  M : (R.MR h).cost ≤ c
  q : (R.qR h).cost ≤ c
  Rb : (R.RbR h).cost ≤ c
  m : ∀ a t, a < (P.sp h).M → t < Supply.nEv (P.sp h).q (Hn l h) → (R.mR h a t).cost ≤ c
  encG : ∀ a, a < (P.sp h).M → (R.encGR h a).cost ≤ c
  enc : ∀ p, p < (P.sp h).q * (P.sp h).q → (R.encR h p).cost ≤ c
  eIn : h ≤ P.top → ∀ x, x < hcL l h + 2 * jcL l h → (R.eInR h x).cost ≤ c

/-- The numbers handled by the counted child of a compact table at height `h`: the cell bits,
the top height, the height, the inner labels. -/
def cellN (P : Plan l) (h : ℕ) : ℕ := 2 ^ (hcL l h + jcL l h + 1) + P.top + h + 2 ^ P.Lin h

/-- The numbers handled by the entries of the dense bank matrices of the supply at height
`h + 1`: the registers, the groups, the events, the bank vertices, the stored matrices of a
square, the triples, the inner labels of the alternatives and the slots. -/
def bankN (P : Plan l) (h : ℕ) : ℕ :=
  (P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h + (P.sp h).M + Supply.nEv (P.sp h).q (Hn l h) +
    (P.sp h).Rb + P.wid h + ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) + Hn l h +
    2 ^ P.Lin (h + 1) + 2 * 2 ^ hcL l h + h

/-- **The size condition of the annotation of a node at height `h + 1`**: the numbers handled
(the counted children at height `h`, the stored matrices of width `wid h`; at height one the
lookup tables of Eq. (186), above it the dense bank matrices of the supply at height `h`). -/
def sizeN (P : Plan l) : ℕ → ℕ
  | 0 => cellN P 0 + 2 * P.wid 0 + 2 ^ P.al * KL l + KL l
  | h + 1 => cellN P (h + 1) + P.wid (h + 1) + bankN P h

variable {R : PlanR} {P : Plan l}

/-- The positions of the compact addresses are below the inner label width. -/
lemma eInR_val_lt (hR : R.OK P) {h : ℕ} (hh : h ≤ P.top) {x : ℕ}
    (hx : x < hcL l h + 2 * jcL l h) : (R.eInR h x).val < P.Lin h := by
  have hx' : x < Rk.card (LeafCall.AdG (hcL l h) (jcL l h)) := by
    show x < hcL l h + jcL l h + jcL l h; omega
  have e := hR.eIn h hh (Rk.unrk ⟨x, hx'⟩)
  rw [Rk.rk_unrk] at e
  rw [e]
  exact Fin.isLt _

/-- The conditions of the counted child at height `h` from the size condition. -/
lemma cell_conds (hR : R.OK P) {Z c h : ℕ} (hC : R.CostAt P c h) (hZ : cellN P h < 2 ^ Z) :
    2 ≤ Z ∧ hcL l h + jcL l h + 1 ≤ Z ∧ R.top < 2 ^ Z ∧ h < 2 ^ Z ∧ 2 ^ P.Lin h ≤ 2 ^ Z ∧
      (¬ R.top < h → ∀ x, x < hcL l h + 2 * jcL l h →
        (R.eInR h x).cost ≤ c ∧ (R.eInR h x).val < 2 ^ Z) := by
  unfold cellN at hZ
  have hlt : 2 ^ (hcL l h + jcL l h + 1) < 2 ^ Z := by
    have := Nat.le_add_right (2 ^ (hcL l h + jcL l h + 1)) (P.top + h + 2 ^ P.Lin h)
    omega
  have h1 : hcL l h + jcL l h + 1 < Z := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hlt
  have hL : P.Lin h < 2 ^ P.Lin h := Nat.lt_two_pow_self
  generalize 2 ^ (hcL l h + jcL l h + 1) = A at hZ hlt
  generalize 2 ^ P.Lin h = B at hZ hL ⊢
  generalize 2 ^ Z = C at hZ hlt ⊢
  refine ⟨by omega, by omega, by rw [hR.top]; omega, by omega, by omega, fun hh x hx => ?_⟩
  rw [hR.top] at hh
  have hh' : h ≤ P.top := by omega
  exact ⟨hC.eIn hh' x hx, by have := eInR_val_lt hR hh' hx; omega⟩

end Sizes

/-! ### The entries of the stored matrices -/

section Entries

variable {l : ℕ} (F : SeedFamily l) (R : PlanR)

/-- The cost of the rank of the inner label of an alternative. -/
lemma labC_cost_le {Z cP : ℕ} (h pg a p : ℕ) (hg : (R.encGR h a).cost ≤ cP)
    (he : (R.encR h p).cost ≤ cP) (hZ : (R.encGR h a).val + pg * (R.encR h p).val < 2 ^ Z)
    (hpg : pg < 2 ^ Z) (hks : (R.encR h p).val < 2 ^ Z) :
    (labC R h pg a p).cost ≤ 2 * cP + 2 * cB Z := by
  have c1 : cN pg (R.encR h p).val ≤ cB Z := cN_le_cB hpg hks
  have c2 : cN (R.encGR h a).val (pg * (R.encR h p).val) ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  simp only [labC, cost_bind, mulC_cost, mulC_val, addN_cost]
  omega

/-- The cost of a bit of a triple matrix: the label, the program, the slot and the entry. -/
lemma supGR_cost_le {Z cL cn : ℕ} (h pg : ℕ) (nodeR : ℕ → Cnt (ATr F (h + 1))) (a p c i j : ℕ)
    (hlab : (labC R h pg a p).cost ≤ cL) (hnode : (nodeR (labC R h pg a p).val).cost ≤ cn)
    (hh : h < 2 ^ Z) (hc : c < 2 ^ Z) (h2 : 2 < 2 ^ Z) :
    (supGR F R h pg nodeR a p c i j).cost ≤ cL + cn + 2 * cB Z + (c + i + j + 3) := by
  have hs := Gen.Level.slotOfR_cost_le h c hh hc h2
  have hsv : (Gen.Level.slotOfR h c).val ≤ c := by
    simp only [Gen.Level.slotOfR, val_bind, divC_val]
    exact Nat.div_le_self _ _
  have he := stEntC_cost_le (nodeR (labC R h pg a p).val).val.2.1
    (Gen.Level.slotOfR h c).val i j
  simp only [supGR, cost_bind]
  omega

/-- **The cost of an entry of the dense bank matrix**: `M nev` placements tested, each with one
bank lookup (cost at most `c`) and one entry of the bank data (an event lookup and `q + 1` bits
of the triple matrices, each at most `cG`). -/
theorem bankMatR_cost_le {Z : ℕ} (M nev w q Rb H : ℕ) (mR : ℕ → ℕ → Cnt (ℕ × ℕ))
    (GR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (c cG : ℕ) (hnev : nev = H * (q * q + (q + q)))
    (hZ : Rb * w + M + nev + Rb + w + (q * q + (q + q)) < 2 ^ Z)
    (hmc : ∀ a t, a < M → t < nev →
      (mR a t).cost ≤ c ∧ (mR a t).val.1 < Rb ∧ (mR a t).val.2 < Rb)
    (hGc : ∀ a p e x y, a < M → p < q * q → e < H → x < w → y < w → (GR a p e x y).cost ≤ cG)
    {p p' : ℕ} (hp : p < Rb * w) (hp' : p' < Rb * w) :
    (bankMatR M nev w q mR GR p p').cost ≤
      4 * cB Z + (M * cB Z + nev * cB Z + M * (nev * (c + 8 * cB Z +
        (5 * cB Z + (q + 1) * (6 * cB Z + cG + 2)) + 1) + 1)) := by
  unfold bankMatR
  refine Supply.FhatR_one_cost_le (Z := Z) M nev w Rb mR _ c _ (by omega) hmc
    (fun a e x y ha he hx hy => ?_) hp hp'
  have hE : 0 < q * q + (q + q) := by
    rcases Nat.eq_zero_or_pos (q * q + (q + q)) with h0 | h0
    · rw [hnev, h0, Nat.mul_zero] at he; omega
    · exact h0
  have hk : (Supply.evER q e).val.2 < q * q + (q + q) := by
    simp only [Supply.evER, val_bind, mulC_val, addN_val, divC_val, modC_val, val_pure]
    exact Nat.mod_lt _ hE
  have hc' : (Supply.evER q e).val.1 < H := by
    simp only [Supply.evER, val_bind, mulC_val, addN_val, divC_val, modC_val, val_pure]
    exact (Nat.div_lt_iff_lt_mul hE).2 (by rw [hnev] at he; exact he)
  exact Supply.bankDataR_cost_le (Z := Z) q (Supply.evER q) _ 0 a e x y (5 * cB Z) cG
    (by omega) (Supply.evER_cost_le q e (by omega)) hk
    (fun p hp => hGc a p _ x y ha hp hc' hx hy)

/-- The cost of an entry of the padded table matrix (`LeafCall.tableMatFR`), from a bound on the
one bit it reads. -/
lemma tableMatFR_cost_le' {Z : ℕ} (P2h P2lK K : ℕ) (tfR : ℕ → ℕ → ℕ → Cnt Bool) (i j ct : ℕ)
    (hZ : i + j + P2h + P2lK + K < 2 ^ Z)
    (ht : i < P2h → j < P2lK → (tfR i (j / K) (j % K)).cost ≤ ct) :
    (LeafCall.tableMatFR P2h P2lK K tfR i j).cost ≤ 4 * cB Z + ct := by
  have e1 : cN i P2h ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN j P2lK ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 := LeafCall.rIdxR_cost_le (Z := Z) K j (by omega)
  unfold LeafCall.tableMatFR
  by_cases h1 : i < P2h
  · by_cases h2 : j < P2lK
    · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_true h1, decide_eq_true h2, ↓reduceIte]
      have hv : (LeafCall.rIdxR K j).val = (j / K, j % K) := by
        simp only [LeafCall.rIdxR, val_bind, divC_val, modC_val, val_pure]
      have := ht h1 h2
      rw [hv]
      dsimp only
      omega
    · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_true h1, decide_eq_false h2,
        ↓reduceIte, Bool.false_eq_true, cost_pure]
      omega
  · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_false h1, ↓reduceIte, Bool.false_eq_true,
      cost_pure]
    omega

end Entries

/-! ### The costs of the entries of the stored matrices -/

/-- The cost bound of a counted child with `n` cell bits: `2 cB + n (2 cE + 8 cB) + 1`. -/
def kidB (n cE cb : ℕ) : ℕ := 2 * cb + n * (2 * cE + 8 * cb) + 1

/-- The cost bound of a bit of a triple matrix (`supGR`) read from a counted child with `n` cell
bits, `H` triples and width `w`. -/
def supB (n c cb H w : ℕ) : ℕ := 2 * c + 2 * cb + kidB n c cb + 2 * cb + (H + w + w + 3)

/-- The cost bound of an entry of the dense bank matrix (`bankMatR`): `M` groups, `nev` events,
side `q`, the triple bits at most `cG`. -/
def bankB (M nev q c cG cb : ℕ) : ℕ :=
  4 * cb + (M * cb + nev * cb + M * (nev * (c + 8 * cb + (5 * cb + (q + 1) * (6 * cb + cG + 2)) +
    1) + 1))

section EntryCosts

variable {l : ℕ} (F : SeedFamily l) {R : PlanR} {P : Plan l}

/-- **The cost of an entry of the stored matrices of a node at height one**: the padded table
and one bit of a leaf string of a counted child. -/
theorem ent1C_cost_le (hR : R.OK P) {Z c : ℕ} (hC : R.CostAt P c 0) (hZ : sizeN P 0 < 2 ^ Z)
    (ch : Cell (shp l) 0 → ATr F 0) {tr r s : ℕ} (ht : tr < 2 ^ hcL l 0) (hr : r < P.wid 0)
    (hs : s < P.wid 0) :
    (ent1C F R ch tr (2 ^ P.ah) (2 ^ P.al * KL l) r s).cost ≤
      4 * cB Z + (2 * cB Z + kidB (hcL l 0 + jcL l 0) c (cB Z) + 1) := by
  simp only [sizeN] at hZ
  have hz : cellN P 0 < 2 ^ Z := by omega
  obtain ⟨hZ2, hn, htop, hh, hL, hE⟩ := cell_conds hR hC hz
  have hL0 : 2 ^ P.Lin 0 = 2 ^ P.ah * 2 ^ P.al := by rw [← pow_add]; rfl
  have hct : 2 ^ hcL l 0 ≤ 2 ^ (hcL l 0 + jcL l 0 + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hah : 2 ^ P.ah ≤ 2 ^ P.Lin 0 :=
    Nat.pow_le_pow_right (by norm_num) (show P.ah ≤ P.ah + P.al by omega)
  unfold cellN at hZ
  refine tableMatFR_cost_le' (Z := Z) _ _ _ _ r s _ (by omega) (fun hr' hs' => ?_)
  have hK : 0 < KL l := by
    rcases Nat.eq_zero_or_pos (KL l) with h0 | h0
    · rw [h0, Nat.mul_zero] at hs'; omega
    · exact h0
  have hβ : s / KL l < 2 ^ P.al := (Nat.div_lt_iff_lt_mul hK).2 hs'
  have hpa : 2 ^ P.ah * (s / KL l) + 2 ^ P.ah ≤ 2 ^ P.ah * 2 ^ P.al := by
    have := Nat.mul_le_mul_left (2 ^ P.ah) (show s / KL l + 1 ≤ 2 ^ P.al by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  have hvr : r + 2 ^ P.ah * (s / KL l) < 2 ^ Z := by omega
  have hsK := Nat.div_le_self s (KL l)
  have c1 : cN (2 ^ P.ah) (s / KL l) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c2 : cN r (2 ^ P.ah * (s / KL l)) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have hk := kidC_cost_le F R (Z := Z) (cE := c) 0 ch tr (r + 2 ^ P.ah * (s / KL l)) hZ2 hn
    htop hh hvr (by omega) hE
  show (ent1F F R ch tr (2 ^ P.ah) 0 r (s / KL l) (s % KL l)).cost ≤ _
  simp only [ent1F, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, leafBitC_cost]
  unfold kidB
  omega

/-- The rank of the inner label of an alternative is below `2^{Lin (h + 1)}`. -/
lemma labC_val_lt (hR : R.OK P) (h a p : ℕ) (ha : a < (P.sp h).M)
    (hp : p < (P.sp h).q * (P.sp h).q) :
    (labC R h (2 ^ P.gI h) a p).val < 2 ^ P.Lin (h + 1) := by
  have e := labC_val hR h ⟨a, ha⟩ (Rk.unrk ⟨p, hp⟩)
  rw [Rk.rk_unrk] at e
  rw [e]
  exact rk_bits_lt _

/-- **The cost of an entry of the stored matrices of a node at height `h + 2`**: an entry of the
dense bank matrix whose triple bits are read from counted children at height `h + 1`. -/
theorem entSC_cost_le (hR : R.OK P) {Z c : ℕ} (h : ℕ) (hC0 : R.CostAt P c h)
    (hC1 : R.CostAt P c (h + 1)) (hZ : cellN P (h + 1) + bankN P h < 2 ^ Z)
    (ch : Cell (shp l) (h + 1) → ATr F (h + 1)) {tr r s : ℕ} (ht : tr < 2 ^ hcL l (h + 1))
    (hr : r < (P.sp h).Rb * P.wid h) (hs : s < (P.sp h).Rb * P.wid h) :
    (entSC F R h ch tr (P.sp h).M (Supply.nEv (P.sp h).q (Hn l h)) (P.wid h) (P.sp h).q
      (2 ^ P.gI h) r s).cost ≤
      bankB (P.sp h).M (Supply.nEv (P.sp h).q (Hn l h)) (P.sp h).q c
        (supB (hcL l (h + 1) + jcL l (h + 1)) c (cB Z) (Hn l h) (P.wid h)) (cB Z) := by
  obtain ⟨hZ2, hn, htop, hh, hL, hE⟩ := cell_conds (Z := Z) hR hC1 (by omega)
  have hct : 2 ^ hcL l (h + 1) ≤ 2 ^ (hcL l (h + 1) + jcL l (h + 1) + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hgL : 2 ^ P.gI h ≤ 2 ^ P.Lin (h + 1) := Nat.pow_le_pow_right (by norm_num)
    (show P.gI h ≤ P.gI h + P.kI h by omega)
  have hkL : 2 ^ P.kI h ≤ 2 ^ P.Lin (h + 1) := Nat.pow_le_pow_right (by norm_num)
    (show P.kI h ≤ P.gI h + P.kI h by omega)
  have hL1 : 2 ^ P.Lin (h + 1) = 2 ^ P.gI h * 2 ^ P.kI h := by rw [← pow_add]; rfl
  unfold cellN bankN at hZ
  have h2 : (2 : ℕ) < 2 ^ Z := by
    have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ2
    omega
  unfold entSC bankB
  refine bankMatR_cost_le (Z := Z) (P.sp h).M (Supply.nEv (P.sp h).q (Hn l h)) (P.wid h)
    (P.sp h).q (P.sp h).Rb (Hn l h) _ _ c _ rfl (by omega)
    (fun a t ha ht' => ?_) (fun a p e x y ha hp he hx hy => ?_) hr hs
  · have e := hR.m h ⟨a, ha⟩ ⟨t, ht'⟩
    simp only at e
    rw [e]
    exact ⟨hC0.m a t ha ht', Fin.isLt _, Fin.isLt _⟩
  · have hg := hC0.encG a ha
    have hen := hC0.enc p hp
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
    have hsum : (R.encGR h a).val + 2 ^ P.gI h * (R.encR h p).val < 2 ^ P.Lin (h + 1) := by
      have := Nat.mul_le_mul_left (2 ^ P.gI h) (show (R.encR h p).val + 1 ≤ 2 ^ P.kI h by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    have hl := labC_cost_le R (Z := Z) (cP := c) h (2 ^ P.gI h) a p hg hen (by omega) (by omega)
      (by omega)
    have hv := labC_val_lt hR h a p ha hp
    have hk := kidC_cost_le F R (Z := Z) (cE := c) (h + 1) ch tr (labC R h (2 ^ P.gI h) a p).val
      hZ2 hn htop hh (by omega) (by omega) hE
    have hsg := supGR_cost_le F R (Z := Z) h (2 ^ P.gI h) (kidC F R (h + 1) ch tr) a p e x y hl hk
      (by omega) (by omega) h2
    unfold supB kidB
    omega

end EntryCosts

/-! ### The costs of the stored matrices of a node and of the annotation -/

/-- The cost bound of an entry of the stored matrices of a node at height one. -/
def ent1B (n c cb : ℕ) : ℕ := 4 * cb + (2 * cb + kidB n c cb + 1)

/-- **The cost bound of the stored matrices of a node at height one**: `S` slots of `w × w`
entries, the powers and the loops. -/
def mat0B (hc ah al S w n c cb : ℕ) : ℕ :=
  hc * cb + ah * cb + al * cb + cb + c + S * cb + w * cb +
    S * (w * (w * (ent1B n c cb + 1) + 1) + 1)

/-- **The cost bound of the stored matrices of a node at height `h + 2`**: `S` slots of `w × w`
entries of the dense bank matrix, the supply's numbers, the powers and the loops. -/
def matSB (hc hc' g S w E c cb : ℕ) : ℕ :=
  hc * cb + 5 * c + (hc' + 2) * cb + 4 * cb + g * cb + S * cb + w * cb +
    S * (w * (w * (E + 1) + 1) + 1)

lemma mapC_range_cost_le {α : Type} (f : ℕ → Cnt α) (n B : ℕ)
    (h : ∀ i, i < n → (f i).cost ≤ B) :
    (mapC f (Gen.rangeC n).val).cost ≤ n * (B + 1) := by
  have := mapC_cost_le f (Gen.rangeC n).val (B := B) (fun a ha => by
    rw [rangeC_val', List.mem_range] at ha; exact h a ha)
  rw [rangeC_val'] at this ⊢
  rwa [List.length_range] at this

/-- The cost of three nested loops over the ranks: `n₁ (n₂ (n₃ (B + 1) + 1) + 1)`. -/
lemma mapC3_cost_le {α : Type} (f : ℕ → ℕ → ℕ → Cnt α) (n₁ n₂ B : ℕ)
    (h : ∀ i r s, i < n₁ → r < n₂ → s < n₂ → (f i r s).cost ≤ B) :
    (mapC (fun i => mapC (fun r => mapC (fun s => f i r s) (Gen.rangeC n₂).val)
      (Gen.rangeC n₂).val) (Gen.rangeC n₁).val).cost ≤ n₁ * (n₂ * (n₂ * (B + 1) + 1) + 1) :=
  mapC_range_cost_le _ n₁ _ fun i hi => mapC_range_cost_le _ n₂ _ fun r hr =>
    mapC_range_cost_le _ n₂ _ fun s hs => h i r s hi hr hs

section MatCosts

variable {l : ℕ} (F : SeedFamily l) {R : PlanR} {P : Plan l}

lemma pow2C_cost_le' {Z k : ℕ} (hk : k + 1 ≤ Z) : (pow2C k).cost ≤ k * cB Z :=
  (pow2C_cost_le k).trans (Nat.mul_le_mul_left _ (cB_mono hk))

/-- **The cost of the stored matrices of a node at height one.** -/
theorem matC_zero_cost_le (hR : R.OK P) {Z c : ℕ} (hC : R.CostAt P c 0) (hZ : sizeN P 0 < 2 ^ Z)
    (ch : Cell (shp l) 0 → ATr F 0) :
    (matC F R 0 ch).cost ≤ mat0B (hcL l 0) P.ah P.al (2 ^ hcL l 0) (P.wid 0)
      (hcL l 0 + jcL l 0) c (cB Z) := by
  have hZ' := hZ
  simp only [sizeN] at hZ'
  have q1 := Nat.two_pow_pos (hcL l 0 + jcL l 0)
  have q2 := Nat.two_pow_pos (P.Lin 0)
  have q3 := Nat.two_pow_pos (hcL l 0)
  have q4 := Nat.two_pow_pos P.al
  have q5 := Nat.two_pow_pos P.ah
  have hcz : cellN P 0 < 2 ^ Z := by unfold cellN at hZ' ⊢; omega
  obtain ⟨hZ2, hn, htop, hh, hL, hE⟩ := cell_conds (Z := Z) hR hC hcz
  unfold cellN at hZ'
  have hL0 : P.ah + P.al < Z := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1
    (show 2 ^ (P.ah + P.al) < 2 ^ Z from by
      have : 2 ^ P.Lin 0 = 2 ^ (P.ah + P.al) := rfl
      omega)
  have hct : 2 ^ hcL l 0 ≤ 2 ^ (hcL l 0 + jcL l 0 + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hal : 2 ^ P.al ≤ 2 ^ P.Lin 0 :=
    Nat.pow_le_pow_right (by norm_num) (show P.al ≤ P.ah + P.al by omega)
  have p1 := pow2C_cost_le' (Z := Z) (k := hcL l 0) (by omega)
  have p2 := pow2C_cost_le' (Z := Z) (k := P.ah) (by omega)
  have p3 := pow2C_cost_le' (Z := Z) (k := P.al) (by omega)
  have c1 : cN (2 ^ P.al) (KL l) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have r1 := rangeC_cost_le' (n := 2 ^ hcL l 0) (Z := Z) (by omega)
  have r2 := rangeC_cost_le' (n := P.wid 0) (Z := Z) (by omega)
  have hm := mapC3_cost_le (fun i r s => ent1C F R ch i (2 ^ P.ah) (2 ^ P.al * KL l) r s)
    (2 ^ hcL l 0) (P.wid 0) _ (fun i r s hi hr hs => ent1C_cost_le F hR hC hZ ch hi hr hs)
  have hw := hC.wid
  simp only [matC, cost_bind, pow2C_val, mulC_cost, mulC_val, hR.wid, hR.ah, hR.al]
  unfold mat0B ent1B
  omega

/-- **The cost of the stored matrices of a node at height `h + 2`.** -/
theorem matC_succ_cost_le (hR : R.OK P) {Z c : ℕ} (h : ℕ) (hC0 : R.CostAt P c h)
    (hC1 : R.CostAt P c (h + 1)) (hZ : sizeN P (h + 1) < 2 ^ Z)
    (ch : Cell (shp l) (h + 1) → ATr F (h + 1)) :
    (matC F R (h + 1) ch).cost ≤ matSB (hcL l (h + 1)) (hcL l h) (P.gI h) (2 ^ hcL l (h + 1))
      (P.wid (h + 1)) (bankB (P.sp h).M (Supply.nEv (P.sp h).q (Hn l h)) (P.sp h).q c
        (supB (hcL l (h + 1) + jcL l (h + 1)) c (cB Z) (Hn l h) (P.wid h)) (cB Z)) c (cB Z) := by
  have hZ' := hZ
  simp only [sizeN] at hZ'
  have hcb : cellN P (h + 1) + bankN P h < 2 ^ Z := by omega
  have q1 := Nat.two_pow_pos (hcL l (h + 1) + jcL l (h + 1))
  have q2 := Nat.two_pow_pos (P.Lin (h + 1))
  have q3 := Nat.two_pow_pos (hcL l (h + 1))
  have q4 := Nat.two_pow_pos (hcL l h)
  have q5 := Nat.two_pow_pos (P.gI h)
  have q6 := Nat.two_pow_pos (P.Lin h)
  have hcz : cellN P (h + 1) < 2 ^ Z := by
    unfold cellN bankN at hZ'
    unfold cellN
    omega
  obtain ⟨hZ2, hn, htop, hh, hL, hE⟩ := cell_conds (Z := Z) hR hC1 hcz
  unfold cellN bankN at hZ'
  have hct : 2 ^ hcL l (h + 1) ≤ 2 ^ (hcL l (h + 1) + jcL l (h + 1) + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hhc : hcL l h + 1 < Z := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1
    (show 2 ^ (hcL l h + 1) < 2 ^ Z from by rw [pow_succ]; omega)
  have hg : P.gI h < Z := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1
    (show 2 ^ P.gI h < 2 ^ Z from by
      have : 2 ^ P.gI h ≤ 2 ^ P.Lin (h + 1) := Nat.pow_le_pow_right (by norm_num)
        (show P.gI h ≤ P.gI h + P.kI h by omega)
      omega)
  have p1 := pow2C_cost_le' (Z := Z) (k := hcL l (h + 1)) (by omega)
  have p2 := pow2C_cost_le' (Z := Z) (k := P.gI h) (by omega)
  have hH := Gen.Level.HnR_cost_le (Z := Z) h (hcL l h) (by omega) (by omega) (by omega)
  have hHv := Gen.Level.HnR_val l h
  have hnv := Supply.nEvR_cost_le (Z := Z) (P.sp h).q (Hn l h) (by omega)
  have r1 := rangeC_cost_le' (n := 2 ^ hcL l (h + 1)) (Z := Z) (by omega)
  have r2 := rangeC_cost_le' (n := P.wid (h + 1)) (Z := Z) (by omega)
  have hm := mapC3_cost_le (fun i r s => entSC F R h ch i (P.sp h).M
    (Supply.nEv (P.sp h).q (Hn l h)) (P.wid h) (P.sp h).q (2 ^ P.gI h) r s)
    (2 ^ hcL l (h + 1)) (P.wid (h + 1)) _
    (fun i r s hi hr hs => entSC_cost_le F hR h hC0 hC1 hcb ch hi hr hs)
  have w1 := hC1.wid
  have w2 := hC0.wid
  have m1 := hC0.M
  have q1 := hC0.q
  have g1 := hC0.gI
  simp only [matC, cost_bind, pow2C_val, hR.wid, hR.M, hR.q, hR.gI, hHv, Supply.nEvR_val]
  unfold matSB
  omega

end MatCosts

/-- **The number of nodes of a description of height `h`**: the root and the subtrees of its
`R_h²` cells. -/
def nodes (l : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => 1 + (shp l).R h * (shp l).R h * nodes l h

section AnnCost

variable {l : ℕ} (F : SeedFamily l) (R : PlanR)

/-- **The cost of the counted annotation**: if the stored matrices of a node cost at most `B`
at every height below `h`, the annotation of a description of height `h` costs less than
`nodes l h · (B + 1)` (every node its matrices, and one operation per child). -/
theorem annC_cost_le (B : ℕ) : ∀ (h : ℕ),
    (∀ h', h' < h → ∀ ch : Cell (shp l) h' → ATr F h', (matC F R h' ch).cost ≤ B) →
    ∀ N : FDesc F h, (annC F R h N).cost + 1 ≤ nodes l h * (B + 1)
  | 0, _, N => by simp [annC, nodes]
  | h + 1, hB, N => by
    have ih : ∀ c, (annC F R h (N.2 c)).cost + 1 ≤ nodes l h * (B + 1) :=
      fun c => annC_cost_le B h (fun h' hh' ch => hB h' (by omega) ch) (N.2 c)
    have hm := hB h (by omega) (fun c => (annC F R h (N.2 c)).val)
    have hsum : (∑ c : Cell (shp l) h, ((annC F R h (N.2 c)).cost + 1)) ≤
        (shp l).R h * (shp l).R h * (nodes l h * (B + 1)) := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Cell (shp l) h))
        (fun c => (annC F R h (N.2 c)).cost + 1) (nodes l h * (B + 1)) (fun c _ => ih c)
      simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using this
    simp only [annC, cost_bind, tabC_cost, cost_pure, tabC_val, nodes]
    nlinarith

end AnnCost

/-! ### The cost of the annotation in uniform bounds -/

/-- The cost bound of an entry of the stored matrices of any node in uniform bounds: `W ≥` the
widths, `Mx ≥` the numbers of groups, `Nv ≥` the numbers of events of the supplies, `c` the cost
of the plan families, `Z` the operand size. -/
def entB (W Mx Nv c Z : ℕ) : ℕ :=
  ent1B Z c (cB Z) + bankB Mx Nv Nv c (supB Z c (cB Z) Nv W) (cB Z)

/-- **The per-node cost bound of the annotation**: `S ≥ 2^{hcL}` stored matrices of at most
`W × W` entries, each entry at most `entB`, and the numbers of the node. -/
def nodeB (S W Mx Nv c Z : ℕ) : ℕ :=
  3 * Z * cB Z + 6 * cB Z + 5 * c + S * cB Z + W * cB Z +
    S * (W * (W * (entB W Mx Nv c Z + 1) + 1) + 1)

section Unif

variable {l : ℕ} (F : SeedFamily l) {R : PlanR} {P : Plan l}

lemma q_pos (h : ℕ) : 0 < (P.sp h).q := Fin.pos ((P.sp h).enc (fun _ => false)).1

lemma Hn_pos (h : ℕ) : 0 < Hn l h := by
  unfold Hn
  have := nbOf_pos h
  positivity

/-- The side of the squares is at most the number of events. -/
lemma q_le_nEv (h : ℕ) : (P.sp h).q ≤ Supply.nEv (P.sp h).q (Hn l h) := by
  have h1 := Hn_pos (l := l) h
  show (P.sp h).q ≤ Hn l h * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q))
  nlinarith

/-- The number of triples is at most the number of events. -/
lemma Hn_le_nEv (h : ℕ) : Hn l h ≤ Supply.nEv (P.sp h).q (Hn l h) := by
  have h1 := q_pos (P := P) h
  show Hn l h ≤ Hn l h * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q))
  nlinarith

lemma sizeN_zero_bits {Z : ℕ} (hZ : sizeN P 0 < 2 ^ Z) :
    hcL l 0 + jcL l 0 + 1 < Z ∧ P.ah + P.al < Z := by
  simp only [sizeN, cellN] at hZ
  have q1 := Nat.two_pow_pos (hcL l 0 + jcL l 0)
  have q2 := Nat.two_pow_pos (P.Lin 0)
  have e : 2 ^ P.Lin 0 = 2 ^ (P.ah + P.al) := rfl
  constructor
  · exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by rw [pow_succ]; omega)
  · exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)

lemma sizeN_succ_bits {Z h : ℕ} (hZ : sizeN P (h + 1) < 2 ^ Z) :
    hcL l (h + 1) + jcL l (h + 1) + 1 < Z ∧ hcL l h + 1 < Z ∧ P.gI h < Z := by
  simp only [sizeN, cellN, bankN] at hZ
  have q1 := Nat.two_pow_pos (hcL l (h + 1) + jcL l (h + 1))
  have q2 := Nat.two_pow_pos (P.Lin (h + 1))
  have q3 := Nat.two_pow_pos (hcL l h)
  have hg : 2 ^ P.gI h ≤ 2 ^ P.Lin (h + 1) :=
    Nat.pow_le_pow_right (by norm_num) (show P.gI h ≤ P.gI h + P.kI h by omega)
  refine ⟨?_, ?_, ?_⟩
  · exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by rw [pow_succ]; omega)
  · exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by rw [pow_succ]; omega)
  · exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)

/-- **The stored matrices of every node cost at most `nodeB`** in uniform bounds. -/
theorem matC_cost_le_nodeB (hR : R.OK P) {Z c S W Mx Nv : ℕ} (h : ℕ)
    (hC : R.CostAt P c h) (hC' : ∀ h', h' + 1 = h → R.CostAt P c h')
    (hZ : sizeN P h < 2 ^ Z) (hS : 2 ^ hcL l h ≤ S) (hW : P.wid h ≤ W)
    (hW' : ∀ h', h' + 1 = h → P.wid h' ≤ W) (hM : ∀ h', h' + 1 = h → (P.sp h').M ≤ Mx)
    (hN : ∀ h', h' + 1 = h → Supply.nEv (P.sp h').q (Hn l h') ≤ Nv)
    (ch : Cell (shp l) h → ATr F h) :
    (matC F R h ch).cost ≤ nodeB S W Mx Nv c Z := by
  cases h with
  | zero =>
    have h0 := matC_zero_cost_le F hR hC hZ ch
    obtain ⟨b1, b2⟩ := sizeN_zero_bits hZ
    have hn : (hcL l 0 + jcL l 0) * (2 * c + 8 * cB Z) ≤ Z * (2 * c + 8 * cB Z) :=
      Nat.mul_le_mul_right _ (by omega)
    have h1 : hcL l 0 * cB Z + P.ah * cB Z + P.al * cB Z ≤ 3 * Z * cB Z := by
      have : hcL l 0 + P.ah + P.al ≤ 3 * Z := by omega
      have := Nat.mul_le_mul_right (cB Z) this
      nlinarith
    have hE : ent1B (hcL l 0 + jcL l 0) c (cB Z) ≤ entB W Mx Nv c Z := by
      unfold entB ent1B kidB
      omega
    have h2 : 2 ^ hcL l 0 * (P.wid 0 * (P.wid 0 * (ent1B (hcL l 0 + jcL l 0) c (cB Z) + 1) + 1) +
        1) ≤ S * (W * (W * (entB W Mx Nv c Z + 1) + 1) + 1) := by gcongr
    have h3 : 2 ^ hcL l 0 * cB Z ≤ S * cB Z := Nat.mul_le_mul_right _ hS
    have h4 : P.wid 0 * cB Z ≤ W * cB Z := Nat.mul_le_mul_right _ hW
    refine h0.trans ?_
    unfold mat0B nodeB
    omega
  | succ h =>
    have h0 := matC_succ_cost_le F hR h (hC' h rfl) hC hZ ch
    obtain ⟨b1, b2, b3⟩ := sizeN_succ_bits hZ
    have hq := q_le_nEv (P := P) h
    have hH := Hn_le_nEv (P := P) h
    have hNv := hN h rfl
    have hE : bankB (P.sp h).M (Supply.nEv (P.sp h).q (Hn l h)) (P.sp h).q c
        (supB (hcL l (h + 1) + jcL l (h + 1)) c (cB Z) (Hn l h) (P.wid h)) (cB Z) ≤
        entB W Mx Nv c Z := by
      have e1 : bankB (P.sp h).M (Supply.nEv (P.sp h).q (Hn l h)) (P.sp h).q c
          (supB (hcL l (h + 1) + jcL l (h + 1)) c (cB Z) (Hn l h) (P.wid h)) (cB Z) ≤
          bankB Mx Nv Nv c (supB Z c (cB Z) Nv W) (cB Z) := by
        unfold bankB supB kidB
        have := hM h rfl
        have := hW' h rfl
        gcongr
        · omega
        · omega
        · omega
      unfold entB
      omega
    have h1 : hcL l (h + 1) * cB Z + (hcL l h + 2) * cB Z + 4 * cB Z + P.gI h * cB Z ≤
        3 * Z * cB Z + 6 * cB Z := by
      have : hcL l (h + 1) + (hcL l h + 2) + 4 + P.gI h ≤ 3 * Z + 6 := by omega
      have := Nat.mul_le_mul_right (cB Z) this
      nlinarith
    have h2 : 2 ^ hcL l (h + 1) * (P.wid (h + 1) * (P.wid (h + 1) * (bankB (P.sp h).M
        (Supply.nEv (P.sp h).q (Hn l h)) (P.sp h).q c
        (supB (hcL l (h + 1) + jcL l (h + 1)) c (cB Z) (Hn l h) (P.wid h)) (cB Z) + 1) + 1) + 1) ≤
        S * (W * (W * (entB W Mx Nv c Z + 1) + 1) + 1) := by gcongr
    have h3 : 2 ^ hcL l (h + 1) * cB Z ≤ S * cB Z := Nat.mul_le_mul_right _ hS
    have h4 : P.wid (h + 1) * cB Z ≤ W * cB Z := Nat.mul_le_mul_right _ hW
    refine h0.trans ?_
    unfold matSB nodeB
    omega

/-- **The cost of the counted annotation** (Theorem 2.2): for a description of height `h`, with
the plan families of cost at most `c` and the size conditions at the heights below `h`, the
annotation costs less than `nodes l h · (nodeB S W Mx Nv c Z + 1)`: the number of nodes times a
polynomial in the number of slots `S ≥ 2^{hcL}`, the widths `W`, the numbers of groups `Mx` and
of events `Nv ≥ nEv q (Hn l h)` of the supplies, `cB Z` and `c`. -/
theorem annC_cost_le_unif (hR : R.OK P) {Z c S W Mx Nv : ℕ} (h : ℕ)
    (hC : ∀ h', h' < h → R.CostAt P c h') (hZ : ∀ h', h' < h → sizeN P h' < 2 ^ Z)
    (hS : ∀ h', h' < h → 2 ^ hcL l h' ≤ S) (hW : ∀ h', h' < h → P.wid h' ≤ W)
    (hM : ∀ h', h' + 1 < h → (P.sp h').M ≤ Mx)
    (hN : ∀ h', h' + 1 < h → Supply.nEv (P.sp h').q (Hn l h') ≤ Nv) (N : FDesc F h) :
    (annC F R h N).cost + 1 ≤ nodes l h * (nodeB S W Mx Nv c Z + 1) :=
  annC_cost_le F R _ h (fun h' hh' ch => matC_cost_le_nodeB F hR h' (hC h' hh')
    (fun h'' e => hC h'' (by omega)) (hZ h' hh') (hS h' hh') (hW h' hh')
    (fun h'' e => hW h'' (by omega)) (fun h'' e => hM h'' (by omega))
    (fun h'' e => hN h'' (by omega)) ch) N

end Unif

end Dsc

end Gen

end Graded
