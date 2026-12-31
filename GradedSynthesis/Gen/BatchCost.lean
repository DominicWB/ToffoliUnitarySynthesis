import GradedSynthesis.Gen.BatchGen

/-!
# The cost of the description of the batched circuit (Proposition E.1)

Bounds for the generator `genT` of the description of the batched circuit
(`Gen/BatchGen.lean`), in terms of the bounds of the generator of the root call on the ranks of
its wires (`CallRec.CostLED`, `SizeLED`, `ShapeOKD`), as for the binary selection
(`Gen/BinSelCost.lean`):

* `leafR_cost_le`, `leafR_size_le`, `leafR_work_le`: a batch: the root (`rtCost`), the root call
  (`A + n · 13 cB Z`) and the legalisation, the legalised description of size at most
  `3 (Sz + rtLen + 4)`;
* `annLG_cost_le`: the annotation of the programs of a batch, the offsets included;
* `nodeR_cost_le`, **`treeR_cost_le`**, **`treeR_size_le`**, **`treeR_work_le`**: the batch tree
  of depth `J` costs at most `2^J` times the bound of a batch plus `(L + 9) cB Z + 7` per internal
  vertex; its description has at most `2^J` times the size of a batch plus `19` per vertex, and
  the controller's work on it at most `2^J` times that on a batch plus `12 wc + 7` per vertex;
* **`genT_cost_le`**, **`genT_size_le`**, **`genT_work_le`**: the amplified word around the tree
  (`Amp.ampR_cost_le` with the counted numbering `θR`, `Amp.ampR_size_le`, `Amp.ampR_work_le`).
-/

set_option synthInstance.maxSize 65536
set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace BatchD

open Exec Graded.Precision Graded.Level Graded.Level.Pub Graded.Level.RtSel Graded.Round
  Graded.Depth Graded.Upper Graded.Batch

/-! ### A batch -/

section Leaf

variable (q : ℕ) (hl : 4095 ≤ Fintype.card (Fin q)) (l : ℕ)

local notation "nq" => Fintype.card (Fin q)

local notation "CWq" => Plan.CW (plan nq) (kk nq + 1) ((l + 1) - (l + 1) / 2)
  ((l + 1) / 2) 0 (ScRt nq (l + 1))

/-- The sizes of the selection at the label width `l + 1`. -/
local notation "SB" => Root.SelN.of q l

include hl

/-- **The cost of the description of a batch**: the root and the root call, and the
legalisation. -/
theorem leafR_cost_le {Z cf A n Sz : ℕ} (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen)
    (hZ : (SB).rt.sz < 2 ^ Z) (hZ' : BinSel.nSB (SB) < 2 ^ Z)
    (hf : ∀ a b i j, a < 2 ^ (SB).rt.Lr → b < 2 ^ (SB).rt.Lc → i < (SB).rt.w → j < (SB).rt.w →
      (fmR a b i j).cost ≤ cf)
    (hG : CallRec.CostLED Z (Rk.card CWq) cG A n) (hS : CallRec.SizeLED Z (Rk.card CWq) cG Sz)
    (hSh : CallRec.ShapeOKD Z (Rk.card CWq) cG) :
    (leafR (SB) fmR cG).cost ≤
      (((SB).rt.Lr + (SB).rt.Lc + 27) * cB Z + (A + n * (13 * cB Z)) +
        Root.rtCost (SB).rt Z (7 * cB Z) cf) +
      ((Sz + Root.rtLen (SB).rt) * (3 * cB Z + 8) + (Sz + Root.rtLen (SB).rt + 4)) := by
  have hr := BinSel.rootB_cost_le q hl l hZ hZ' fmR hf cG
  have hc := BinSel.callB_cost_le q hl l hZ hZ' hG
  have hsz := BinSel.callB_size_le q hl l hZ' hS
  obtain ⟨-, hwb⟩ := BinSel.callB_shape q hl l hZ' hSh
  have hlg := Prg.legalPC_cost_le _ (BinSel.rootB_wireBound q hl l hZ' fmR cG hwb)
  have hn1 := BinSel.rootB_nGates_le (SB) fmR cG
  have hn2 := Root.nGates_le_size CRule.sem (BinSel.callB (SB) cG).val
  have hs1 := BinSel.rootB_size_le (SB) fmR cG
  have hn3 : Prg.nGates (BinSel.rootB (SB) fmR cG).val * (3 * cB Z + 8) ≤
      (Sz + Root.rtLen (SB).rt) * (3 * cB Z + 8) := Nat.mul_le_mul_right _ (by omega)
  simp only [leafR, cost_bind]
  omega

/-- **The size of the description of a batch**: at most three times that of the root. -/
theorem leafR_size_le {Z Sz : ℕ} (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen)
    (hZ' : BinSel.nSB (SB) < 2 ^ Z) (hS : CallRec.SizeLED Z (Rk.card CWq) cG Sz) :
    Prg.size LRule.sem (leafR (SB) fmR cG).val ≤ 3 * (Sz + Root.rtLen (SB).rt + 4) := by
  have hsz := BinSel.callB_size_le q hl l hZ' hS
  have hs1 := BinSel.rootB_size_le (SB) fmR cG
  have hs2 := Prg.size_legalP_le (BinSel.rootB (SB) fmR cG).val
  simp only [leafR, val_bind, Prg.legalPC_val]
  omega

/-- **The work of the controller on the description of a batch.** -/
theorem leafR_work_le (wc : ℕ) {Z Sz : ℕ} (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (cG : CallRec.NGen) (hZ' : BinSel.nSB (SB) < 2 ^ Z)
    (hS : CallRec.SizeLED Z (Rk.card CWq) cG Sz) (hSh : CallRec.ShapeOKD Z (Rk.card CWq) cG) :
    Prg.work LRule.sem wc (leafR (SB) fmR cG).val ≤
      (3 + Root.lExtra (Sz + Root.rtLen (SB).rt + 4)) *
        (Sz * (3 * wc + CRule.cbound Sz + 1) + wc * Root.rtLen (SB).rt + 4) := by
  have hsz := BinSel.callB_size_le q hl l hZ' hS
  obtain ⟨hrf, -⟩ := BinSel.callB_shape q hl l hZ' hSh
  have hs1 := BinSel.rootB_size_le (SB) fmR cG
  have hw1 := BinSel.rootB_work_le wc (SB) fmR cG
  have hw2 := Prg.work_le_size CRule.sem (fun _ _ h => cbound_mono' h) wc
    (BinSel.callB (SB) cG).val hrf
  have hw3 : Prg.size CRule.sem (BinSel.callB (SB) cG).val *
      (3 * wc + CRule.sem.bound (Prg.size CRule.sem (BinSel.callB (SB) cG).val) + 1) ≤
      Sz * (3 * wc + CRule.cbound Sz + 1) :=
    Nat.mul_le_mul hsz (Nat.add_le_add_right (Nat.add_le_add_left (cbound_mono' hsz) _) _)
  have hwl := Root.work_legalP_le wc (Sz + Root.rtLen (SB).rt + 4)
    (BinSel.rootB (SB) fmR cG).val (by omega)
  have hw4 : Prg.work CRule.sem wc (BinSel.rootB (SB) fmR cG).val ≤
      Sz * (3 * wc + CRule.cbound Sz + 1) + wc * Root.rtLen (SB).rt + 4 := by
    omega
  have hw5 := Nat.mul_le_mul_left (3 + Root.lExtra (Sz + Root.rtLen (SB).rt + 4)) hw4
  simp only [leafR, val_bind, Prg.legalPC_val]
  omega

end Leaf

/-- **The cost of the annotation of a batch**: the default, the offsets and the annotations of
the `2^{l+1}` programs, for offsets below `2^{Z_g}`. -/
lemma annLG_cost_le (R : Dsc.PlanR) (N l : ℕ) (o : Algo.Out N) (G : ℕ) {B Zg : ℕ}
    (hB : ∀ j, (GX.annX R N o j).cost ≤ B) (hG : G + 2 ^ (l + 1) ≤ 2 ^ Zg) :
    (annLG R N l o G).cost ≤
      B + (l + 1) * cB (l + 2) + 2 ^ (l + 1) * (cB Zg + 1) + 2 ^ (l + 1) * (B + 1) := by
  have h1 := hB G
  have h2 : (pow2C (l + 1)).cost ≤ (l + 1) * cB (l + 2) := pow2C_cost_le _
  have h3 := mapC_cost_le (fun j => addN G j) (List.range (2 ^ (l + 1))) (B := cB Zg)
    (fun j hj => by
      rw [List.mem_range] at hj
      exact cN_le_cB (by omega) (by omega))
  have h4 := mapC_cost_le (GX.annX R N o) ((List.range (2 ^ (l + 1))).map fun j => G + j)
    (B := B) (fun a _ => hB a)
  rw [List.length_range] at h3
  rw [List.length_map, List.length_range] at h4
  simp only [annLG, cost_bind, pow2C_val, mapC_val, addN_val, cost_pure]
  omega

/-! ### The tree -/

/-- **The cost of a vertex**: seven operations on numbers below `2^Z` and seven nodes. -/
lemma nodeR_cost_le {Z nl J : ℕ} (hZ : nl + 3 * J + 3 < 2 ^ Z) (c₀ c₁ : Prg LRule ℕ) :
    (nodeR nl J c₀ c₁).cost ≤ 7 * cB Z + 7 := by
  have lt : ∀ x, x ≤ nl + 3 * J + 3 → x < 2 ^ Z := fun x hx => by omega
  have a1 := cN_le_cB (lt 3 (by omega)) (lt J (by omega))
  have a2 := cN_le_cB (lt nl (by omega)) (lt (3 * J) (by omega))
  have a3 := cN_le_cB (lt (nl + 3 * J) (by omega)) (lt 1 (by omega))
  have a4 := cN_le_cB (lt (nl + 3 * J) (by omega)) (lt 2 (by omega))
  have a5 := cN_le_cB (lt J (by omega)) (lt 1 (by omega))
  have a6 := cN_le_cB (lt (nl + 3 * J) (by omega)) (lt 3 (by omega))
  by_cases h : J < 1
  · simp only [nodeR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, ltC_cost,
      ltC_val, h, decide_true, if_true, cost_pure, val_pure, Amp.gatesN_cost, Amp.seqN_cost]
    omega
  · simp only [nodeR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, ltC_cost,
      ltC_val, subC_cost, subC_val, h, decide_false, Bool.false_eq_true, if_false,
      Amp.gatesN_cost, Amp.seqN_cost]
    omega

/-- **The cost of the description of the batch tree**: at most `2^J` times the cost `CL` of a
batch, plus `(Lm + 9) cB Z + 7` per internal vertex, for label widths at most `Lm ≤ Z`, offsets
below `Gm ≤ 2^Z` and the numbers of the masks below `2^Z`. -/
theorem treeR_cost_le (lf : ℕ → Cnt (Prg LRule ℕ)) (nl : ℕ) {Z Gm Lm Jm CL : ℕ}
    (hlf : ∀ G, G < Gm → (lf G).cost ≤ CL) (hGm : Gm ≤ 2 ^ Z) (hLm : Lm ≤ Z)
    (hnl : nl + 3 * Jm + 3 < 2 ^ Z) :
    ∀ (J L G : ℕ), J ≤ Jm → J ≤ L → L ≤ Lm → G + 2 ^ L ≤ Gm →
      (treeR lf nl J L G).cost ≤ 2 ^ J * CL + (2 ^ J - 1) * ((Lm + 9) * cB Z + 7)
  | 0, L, G, _, _, _, hG => by
    have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    simp only [treeR, pow_zero, one_mul, Nat.sub_self, zero_mul, add_zero]
    exact hlf G (by omega)
  | J + 1, L, G, hJ, hJL, hL, hG => by
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hP : 2 ^ (L' + 1) = 2 ^ L' + 2 ^ L' := by rw [pow_succ]; ring
    have hp1 : 1 ≤ 2 ^ L' := Nat.one_le_two_pow
    rw [hP] at hG
    have g0 : G + 2 ^ L' ≤ Gm := by omega
    have g1 : G + 2 ^ L' + 2 ^ L' ≤ Gm := by omega
    have ih₀ := treeR_cost_le lf nl hlf hGm hLm hnl J L' G (by omega) (by omega) (by omega) g0
    have ih₁ := treeR_cost_le lf nl hlf hGm hLm hnl J L' (G + 2 ^ L') (by omega) (by omega)
      (by omega) g1
    have hZ2 : 2 ^ (L' + 1) ≤ 2 ^ Z := by rw [hP]; omega
    have c1 := cN_le_cB (show L' + 1 < 2 ^ Z from
      lt_of_lt_of_le Nat.lt_two_pow_self hZ2) (show 1 < 2 ^ Z by
        have : 2 ≤ 2 ^ (L' + 1) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (L' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
    have c2 : (pow2C L').cost ≤ Lm * cB Z := by
      have h := pow2C_cost_le L'
      have h2 : L' * cB (L' + 1) ≤ Lm * cB Z :=
        Nat.mul_le_mul (by omega) (cB_mono (by omega))
      omega
    have hG2 : G < 2 ^ Z := by omega
    have hL2 : 2 ^ L' < 2 ^ Z := by omega
    have c3 := cN_le_cB hG2 hL2
    have c4 := nodeR_cost_le (Z := Z) (nl := nl) (J := J) (by omega)
      (treeR lf nl J L' G).val (treeR lf nl J L' (G + 2 ^ L')).val
    simp only [treeR, cost_bind, subC_cost, subC_val, pow2C_val, addN_cost, addN_val,
      Nat.add_sub_cancel]
    have e1 : 2 ^ (J + 1) = 2 ^ J + 2 ^ J := by rw [pow_succ]; ring
    have e2 : 2 ^ (J + 1) - 1 = (2 ^ J - 1) + (2 ^ J - 1) + 1 := by
      have : 1 ≤ 2 ^ J := Nat.one_le_two_pow
      omega
    rw [e2, e1]
    have e3 : (2 ^ J + 2 ^ J) * CL = 2 ^ J * CL + 2 ^ J * CL := by ring
    have e4 : ((2 ^ J - 1) + (2 ^ J - 1) + 1) * ((Lm + 9) * cB Z + 7) =
        (2 ^ J - 1) * ((Lm + 9) * cB Z + 7) + (2 ^ J - 1) * ((Lm + 9) * cB Z + 7) +
          ((Lm + 9) * cB Z + 7) := by ring
    rw [e3, e4]
    have e5 : (Lm + 9) * cB Z = Lm * cB Z + 9 * cB Z := by ring
    omega

/-- The description of a vertex: the masks (`12` gates), the halves and four nodes. -/
lemma nodeR_size (nl J : ℕ) (c₀ c₁ : Prg LRule ℕ) :
    Prg.size LRule.sem (nodeR nl J c₀ c₁).val =
      Prg.size LRule.sem c₀ + Prg.size LRule.sem c₁ + 19 := by
  rw [nodeR_val]
  simp only [Prg.size, mk0, mk1, List.length_append, List.length_cons, List.length_nil]
  omega

lemma nodeR_work (wc nl J : ℕ) (c₀ c₁ : Prg LRule ℕ) :
    Prg.work LRule.sem wc (nodeR nl J c₀ c₁).val =
      Prg.work LRule.sem wc c₀ + Prg.work LRule.sem wc c₁ + (12 * wc + 7) := by
  rw [nodeR_val]
  simp only [Prg.work, mk0, mk1, List.length_append, List.length_cons, List.length_nil]
  ring

/-- **The size of the description of the batch tree**: at most `2^J` times the size `SL` of a
batch plus `19` per internal vertex. -/
theorem treeR_size_le (lf : ℕ → Cnt (Prg LRule ℕ)) (nl : ℕ) {SL : ℕ}
    (hlf : ∀ G, Prg.size LRule.sem (lf G).val ≤ SL) :
    ∀ (J L G : ℕ), Prg.size LRule.sem (treeR lf nl J L G).val ≤ 2 ^ J * SL + 19 * (2 ^ J - 1)
  | 0, L, G => by simpa [treeR] using hlf G
  | J + 1, L, G => by
    have ih₀ := treeR_size_le lf nl hlf J (L - 1) G
    have ih₁ := treeR_size_le lf nl hlf J (L - 1) (G + 2 ^ (L - 1))
    simp only [treeR, val_bind, subC_val, pow2C_val, addN_val]
    rw [nodeR_size]
    have e1 : 2 ^ (J + 1) = 2 ^ J + 2 ^ J := by rw [pow_succ]; ring
    have : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    rw [e1]
    have e3 : (2 ^ J + 2 ^ J) * SL = 2 ^ J * SL + 2 ^ J * SL := by ring
    rw [e3]
    omega

/-- **The work of the controller on the description of the batch tree**: at most `2^J` times
the work `WL` on a batch plus `12 wc + 7` per internal vertex. -/
theorem treeR_work_le (wc : ℕ) (lf : ℕ → Cnt (Prg LRule ℕ)) (nl : ℕ) {WL : ℕ}
    (hlf : ∀ G, Prg.work LRule.sem wc (lf G).val ≤ WL) :
    ∀ (J L G : ℕ), Prg.work LRule.sem wc (treeR lf nl J L G).val ≤
      2 ^ J * WL + (12 * wc + 7) * (2 ^ J - 1)
  | 0, L, G => by simpa [treeR] using hlf G
  | J + 1, L, G => by
    have ih₀ := treeR_work_le wc lf nl hlf J (L - 1) G
    have ih₁ := treeR_work_le wc lf nl hlf J (L - 1) (G + 2 ^ (L - 1))
    simp only [treeR, val_bind, subC_val, pow2C_val, addN_val]
    rw [nodeR_work]
    have e1 : 2 ^ (J + 1) = 2 ^ J + 2 ^ J := by rw [pow_succ]; ring
    have : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    rw [e1]
    have e3 : (2 ^ J + 2 ^ J) * WL = 2 ^ J * WL + 2 ^ J * WL := by ring
    have e4 : (12 * wc + 7) * (2 ^ J + 2 ^ J - 1) =
        (12 * wc + 7) * (2 ^ J - 1) + (12 * wc + 7) * (2 ^ J - 1) + (12 * wc + 7) := by
      rw [show 2 ^ J + 2 ^ J - 1 = (2 ^ J - 1) + (2 ^ J - 1) + 1 by omega]
      ring
    rw [e3, e4]
    omega

/-! ### The circuit -/

section Main

variable (R : Dsc.PlanR) (rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk) (plI : ℕ → InvG.IPl)

/-- **The cost of the generator of the description of the circuit**: the batch tree and the
amplified word, with the counted numbering `θR` of cost at most `40 cB Z`. -/
theorem genT_cost_le (N p : ℕ) (o : Algo.Out N) {Z : ℕ}
    (hZ : 2 * nlX N p + 9 * Algo.X.jOf N p + 3 * kOf p + 3 * qOf N + 3 * Algo.wN KX N +
      bOf N p + Algo.X.tBat N p +
        2 * (qOf N + 2 * Algo.wN KX N + 3 * kOf p + Algo.X.tBat N p + 13) + 16 < 2 ^ Z) :
    (genT R rkI plI N p o).cost ≤
      (treeR (leafG R rkI plI N (bOf N p - 1) o) (nlX N p) (Algo.X.jOf N p) (kOf p + 1) 0).cost +
        200 * (2 ^ kOf p * (kOf p + 1) + Algo.wN KX N + kOf p + 5) *
          (cB Z + 40 * cB Z + 1) := by
  have ha := Amp.ampR_cost_le (ρ := LRule) (Z := Z) (cg := 40 * cB Z) (qOf N) (Algo.wN KX N)
    (kOf p) (Algo.X.tBat N p)
    (θR (qOf N) (Algo.wN KX N) (kOf p) (bOf N p) (Algo.X.jOf N p) (Algo.X.tBat N p) (nlX N p))
    (treeR (leafG R rkI plI N (bOf N p - 1) o) (nlX N p) (Algo.X.jOf N p) (kOf p + 1) 0).val
    (by omega) (fun r hr => θR_cost_le (by omega))
  simp only [genT, cost_bind]
  omega

/-- **The size of the description of the circuit**: three copies of the description of the
tree and the gates of the amplified word. -/
theorem genT_size_le (N p : ℕ) (o : Algo.Out N) :
    Prg.size LRule.sem (genT R rkI plI N p o).val ≤
      3 * Prg.size LRule.sem
        (treeR (leafG R rkI plI N (bOf N p - 1) o) (nlX N p) (Algo.X.jOf N p) (kOf p + 1)
          0).val + 228 * 2 ^ kOf p + 8 * (Algo.wN KX N + kOf p) + 45 := by
  simp only [genT, val_bind]
  exact Amp.ampR_size_le LRule.sem _ _ _ _ _ _

/-- **The work of the controller on the description of the circuit.** -/
theorem genT_work_le (wc N p : ℕ) (o : Algo.Out N) :
    Prg.work LRule.sem wc (genT R rkI plI N p o).val ≤
      3217 * (Prg.work LRule.sem wc
        (treeR (leafG R rkI plI N (bOf N p - 1) o) (nlX N p) (Algo.X.jOf N p) (kOf p + 1)
          0).val + 1) +
        3217 * (wc * (76 * 2 ^ kOf p + 4 * (Algo.wN KX N + kOf p) + 5) + 15) := by
  simp only [genT, val_bind]
  exact Amp.ampR_work_le LRule.sem wc _ _ _ _ _ _

end Main

end BatchD

end Gen

end Graded
