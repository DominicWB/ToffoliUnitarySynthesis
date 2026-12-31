import GradedSynthesis.Gen.BatchCost
import GradedSynthesis.Gen.BinSelMain

/-!
# The generator of the batched circuit is polynomial (Proposition E.1)

The batches of the circuit of Proposition E.1 have the label width `b = bOf N p`, which is the
label width of the compiler at the **group precision** `pG N p = pB (b − 1) = 2^b − 3`
(`kOf_pG`). Their descriptions are those of the compiler's root at that precision, so the bounds
of the compiler's public data apply to them at `pG N p ≤ 8 p`, while the precision `p` itself
governs the tree and the amplified word.

* `pG`, `two_le_bOf`, `kOf_pG`, `one_le_pG`, `pG_le`: the group precision;
* `ZT N p = ZF N p + ZF N (pG N p)`, `wcT N p = 4 (ZT + 1)`: the bit length of the numbers of the
  description and the charge of the controller per ordinary emission excluding feed corrections;
* `leafG_cost_X`, `leafG_size_X`, `leafG_work_X`: a batch at the public data of the group
  precision (`BinSel.ERB`, the description of the root of size `3 (Sz + rtLen + 4)`);
* `ECT`, `EST`, `EWT`, **`genT_cost_X`**, **`genT_size_X`**, **`genT_work_X`**: the cost of the
  generator, the size of the description and the work of the controller on it, at the public
  data;
* `PolyNP.comp_pG`, **`ECT_poly`**, **`EST_poly`**, **`EWT_poly`**: these bounds are polynomial in
  `N + p`.
-/

set_option synthInstance.maxSize 65536
set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace BatchD

open Exec Graded.Precision Graded.Level Graded.Level.Pub Graded.Level.RtSel Graded.Round
  Graded.Depth Graded.Upper Graded.Batch Graded.Algo

/-! ### The group precision -/

/-- The label width of the compiler is at least two. -/
lemma one_le_kOf (p : ℕ) : 1 ≤ kOf p := by
  have h := kOf_succ p
  have h2 : 2 ≤ Nat.clog 2 (p + 3) := by
    have : 2 ^ 1 < p + 3 := by omega
    exact (Nat.lt_clog_iff_pow_lt (by norm_num)).2 this
  omega

/-- **The batch width is at least two.** -/
lemma two_le_bOf (N p : ℕ) : 2 ≤ bOf N p := by
  have := one_le_kOf p
  unfold bOf qOf
  have : 4095 ≤ max 4095 (Nat.clog 2 N) := le_max_left _ _
  omega

/-- **The group precision**: `pB (b − 1) = 2^b − 3`, whose label width is the batch width. -/
def pG (N p : ℕ) : ℕ := BinSel.pB (bOf N p - 1)

/-- The label width of the group precision is the batch width. -/
lemma kOf_pG (N p : ℕ) : kOf (pG N p) = bOf N p - 1 :=
  BinSel.kOf_pB (by have := two_le_bOf N p; omega)

lemma one_le_pG (N p : ℕ) : 1 ≤ pG N p :=
  BinSel.one_le_pB (by have := two_le_bOf N p; omega)

/-- The batch has at most the `P` programs of the precision. -/
lemma two_pow_bOf_le (N p : ℕ) : 2 ^ bOf N p ≤ 2 ^ (kOf p + 1) :=
  Nat.pow_le_pow_right (by norm_num) (bOf_le N p)

/-- **The group precision is at most `8 p`.** -/
lemma pG_le (N : ℕ) {p : ℕ} (hp : 1 ≤ p) : pG N p ≤ 8 * p := by
  have h1 := two_pow_bOf_le N p
  have h2 := two_pow_kOf_le hp
  have h3 := two_le_bOf N p
  have e : bOf N p - 1 + 1 = bOf N p := by omega
  unfold pG BinSel.pB
  rw [e]
  omega

/-- **A polynomial bound at the group precision is a polynomial bound.** -/
lemma PolyNP.comp_pG {f : ℕ → ℕ → ℕ} (hf : PolyNP f) : PolyNP fun N p => f N (pG N p) := by
  obtain ⟨C, K, h⟩ := hf
  refine ⟨C * 8 ^ K, K, fun N p hN hp => ?_⟩
  have h1 := h N (pG N p) hN (one_le_pG N p)
  have h2 : N + pG N p ≤ 8 * (N + p) := by have := pG_le N hp; omega
  calc f N (pG N p) ≤ C * (N + pG N p) ^ K := h1
    _ ≤ C * (8 * (N + p)) ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 K)
    _ = C * 8 ^ K * (N + p) ^ K := by rw [mul_pow]; ring

/-! ### The bit length -/

/-- **The bit length of the numbers of the description**: those of the compiler at the precision
and at the group precision. -/
noncomputable def ZT (N p : ℕ) : ℕ := GX.ZF N p + GX.ZF N (pG N p)

/-- Each ordinary emission costs four words of `ZT` bits. The counted rule computes
feed corrections and `emit 0` dispatches them at zero additional charge. -/
noncomputable def wcT (N p : ℕ) : ℕ := 4 * (ZT N p + 1)

lemma two_pow_add_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b) := by
  have h1 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have h2 : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  rw [pow_add]
  nlinarith

/-- The work register of the compiler. -/
lemma wN_eq (N : ℕ) : wN KX N = concWork (X.lN N) := rfl

/-- **The numbers of the description are below `2^{ZT}`**: the label width, the numbers of the
masks and the numbers of the numbering of the amplified word. -/
lemma ZT_facts (N p : ℕ) :
    kOf p + 2 ≤ ZT N p ∧
    nlX N p + 3 * X.jOf N p + 3 < 2 ^ ZT N p ∧
    2 * nlX N p + 9 * X.jOf N p + 3 * kOf p + 3 * qOf N + 3 * wN KX N + bOf N p + X.tBat N p +
      2 * (qOf N + 2 * wN KX N + 3 * kOf p + X.tBat N p + 13) + 16 < 2 ^ ZT N p ∧
    qOf N + 2 * wN KX N + 3 * kOf p + X.tBat N p + 16 < 2 ^ ZT N p := by
  have hb := two_le_bOf N p
  have hbk := bOf_le N p
  have hj := X.bOf_add_jOf N p
  have ht := X.tBat_eq N p
  have hk' := kOf_pG N p
  -- the compiler's bounds at the precision and at the group precision
  have A1 : 2 ^ 10 * (qOf N + 2 * wN KX N + 3 * kOf p + X.t0X N (kOf p + 1) + 16) <
      2 ^ GX.ZF N p :=
    lt_of_lt_of_le (Crude.selN_sum_lt_ZX N p)
      (Nat.pow_le_pow_right (by norm_num) (GX.ZX_le_ZF N p))
  have B1 : 2 ^ 10 * (qOf N + 2 * wN KX N + 3 * kOf (pG N p) + X.t0X N (kOf (pG N p) + 1) +
      16) < 2 ^ GX.ZF N (pG N p) :=
    lt_of_lt_of_le (Crude.selN_sum_lt_ZX N (pG N p))
      (Nat.pow_le_pow_right (by norm_num) (GX.ZX_le_ZF N (pG N p)))
  rw [hk', show bOf N p - 1 + 1 = bOf N p by omega] at B1
  have hZ1 : kOf p + 1 ≤ GX.ZF N p := by
    have := GX.ZX_le_ZF N p
    unfold Crude.ZX at this
    omega
  have hZ2 : 1 ≤ GX.ZF N (pG N p) := by
    have := GX.ZX_le_ZF N (pG N p)
    unfold Crude.ZX at this
    omega
  have hsum := two_pow_add_le (show 1 ≤ GX.ZF N p by omega) hZ2
  have e : 2 ^ ZT N p = 2 ^ (GX.ZF N p + GX.ZF N (pG N p)) := rfl
  unfold nlX
  refine ⟨by unfold ZT; omega, ?_, ?_, ?_⟩ <;> omega

/-! ### A batch at the public data -/

section Public

variable {rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk}

/-- **The cost of the description of a batch at the public data of the precision `p`**: the
part `ERB` of the binary selection (annotation, root, root call, legalisation) and the offsets. -/
theorem leafG_cost_X (N p : ℕ) (o : Algo.Out N) (G : ℕ) {Zg : ℕ}
    (hG : G + 2 ^ (kOf p + 1) ≤ 2 ^ Zg) {cR cr QAi Qni QSi : ℕ}
    (H : GX.InvHyp N p rkI cR cr QAi Qni QSi) :
    (leafG (GX.RX N) rkI (GX.plIX N) N (kOf p) o G).cost ≤
      BinSel.ERB N p QAi Qni QSi cr + 2 ^ (kOf p + 1) * (cB Zg + 1) := by
  set o' : Algo.Out N := fun j => o (G + j) with ho'
  obtain ⟨hC, hS, hSh⟩ := GX.callGX_bounds N p o' H
  have hann := annLG_cost_le (GX.RX N) N (kOf p) o G (B := GX.Bann N p)
    (fun j => GX.annX_cost_le N p o j) hG
  have hA : (annLG (GX.RX N) N (kOf p) o G).val = (GX.annLX (GX.RX N) N p o').val :=
    annLG_val _ _ _ _ _
  have he := leafR_cost_le (qOf N) (Algo.hlN N) (kOf p) (Z := GX.ZF N p) (cf := GX.cfX N p)
    (BinSel.fmB (GX.RX N) (kOf p) (GX.annLX (GX.RX N) N p o').val)
    (BinSel.callGB (GX.RX N) rkI (GX.plIX N) N (kOf p)
      (BinSel.famB (kOf p) (GX.annLX (GX.RX N) N p o').val))
    (BinSel.sz_SelX_lt N p) (BinSel.nSB_SelX_lt N p)
    (fun a b i j ha hb hi hj => GX.rootFR_cost_le_cfX N p o' a b i j ha hb hi hj) hC hS hSh
  have e : (leafG (GX.RX N) rkI (GX.plIX N) N (kOf p) o G).cost =
      (annLG (GX.RX N) N (kOf p) o G).cost +
        (leafR (Root.SelN.of (qOf N) (kOf p))
          (BinSel.fmB (GX.RX N) (kOf p) (annLG (GX.RX N) N (kOf p) o G).val)
          (BinSel.callGB (GX.RX N) rkI (GX.plIX N) N (kOf p)
            (BinSel.famB (kOf p) (annLG (GX.RX N) N (kOf p) o G).val))).cost :=
    cost_bind _ _
  rw [e, hA]
  unfold BinSel.ERB
  simp only [GX.SelX]
  omega

/-- **The size of the description of a batch at the public data.** -/
theorem leafG_size_X (N p : ℕ) (o : Algo.Out N) (G : ℕ) {cR cr QAi Qni QSi : ℕ}
    (H : GX.InvHyp N p rkI cR cr QAi Qni QSi) :
    Prg.size LRule.sem (leafG (GX.RX N) rkI (GX.plIX N) N (kOf p) o G).val ≤
      3 * (GX.SzX N p QSi + Root.rtLen (GX.SelX N p).rt + 4) := by
  set o' : Algo.Out N := fun j => o (G + j) with ho'
  obtain ⟨-, hS, -⟩ := GX.callGX_bounds N p o' H
  have hA : (annLG (GX.RX N) N (kOf p) o G).val = (GX.annLX (GX.RX N) N p o').val :=
    annLG_val _ _ _ _ _
  have h := leafR_size_le (qOf N) (Algo.hlN N) (kOf p) (Z := GX.ZF N p)
    (BinSel.fmB (GX.RX N) (kOf p) (GX.annLX (GX.RX N) N p o').val)
    (BinSel.callGB (GX.RX N) rkI (GX.plIX N) N (kOf p)
      (BinSel.famB (kOf p) (GX.annLX (GX.RX N) N p o').val))
    (BinSel.nSB_SelX_lt N p) hS
  simp only [leafG, val_bind]
  rw [hA]
  exact h

/-- The work bound of the controller on the description of a batch. -/
noncomputable def WLX (wc N p QSi : ℕ) : ℕ :=
  (3 + Root.lExtra (GX.SzX N p QSi + Root.rtLen (GX.SelX N p).rt + 4)) *
    (GX.SzX N p QSi * (3 * wc + CRule.cbound (GX.SzX N p QSi) + 1) +
      wc * Root.rtLen (GX.SelX N p).rt + 4)

/-- **The work of the controller on the description of a batch at the public data.** -/
theorem leafG_work_X (wc N p : ℕ) (o : Algo.Out N) (G : ℕ) {cR cr QAi Qni QSi : ℕ}
    (H : GX.InvHyp N p rkI cR cr QAi Qni QSi) :
    Prg.work LRule.sem wc (leafG (GX.RX N) rkI (GX.plIX N) N (kOf p) o G).val ≤
      WLX wc N p QSi := by
  set o' : Algo.Out N := fun j => o (G + j) with ho'
  obtain ⟨-, hS, hSh⟩ := GX.callGX_bounds N p o' H
  have hA : (annLG (GX.RX N) N (kOf p) o G).val = (GX.annLX (GX.RX N) N p o').val :=
    annLG_val _ _ _ _ _
  have h := leafR_work_le (qOf N) (Algo.hlN N) (kOf p) wc (Z := GX.ZF N p)
    (BinSel.fmB (GX.RX N) (kOf p) (GX.annLX (GX.RX N) N p o').val)
    (BinSel.callGB (GX.RX N) rkI (GX.plIX N) N (kOf p)
      (BinSel.famB (kOf p) (GX.annLX (GX.RX N) N p o').val))
    (BinSel.nSB_SelX_lt N p) hS hSh
  simp only [leafG, val_bind]
  rw [hA]
  exact h

/-! ### The circuit at the public data -/

/-- **The cost bound of the generator of the description of the circuit**: `2^{k+1}` batches at
the group precision and their offsets, the vertices of the tree, the amplified word. -/
noncomputable def ECT (N p QAi Qni QSi cr : ℕ) : ℕ :=
  2 ^ (kOf p + 1) * (BinSel.ERB N (pG N p) QAi Qni QSi cr +
      2 ^ (kOf p + 1) * (cB (ZT N p) + 1)) +
    2 ^ (kOf p + 1) * ((kOf p + 10) * cB (ZT N p) + 7) +
    200 * (2 ^ kOf p * (kOf p + 1) + wN KX N + kOf p + 5) * (cB (ZT N p) + 40 * cB (ZT N p) + 1)

/-- **The size bound of the description of the circuit.** -/
noncomputable def EST (N p QSi : ℕ) : ℕ :=
  3 * (2 ^ (kOf p + 1) *
      (3 * (GX.SzX N (pG N p) QSi + Root.rtLen (GX.SelX N (pG N p)).rt + 4)) +
    19 * 2 ^ (kOf p + 1)) + 228 * 2 ^ kOf p + 8 * (wN KX N + kOf p) + 45

/-- **The bound of the work of the controller on the description of the circuit.** -/
noncomputable def EWT (wc N p QSi : ℕ) : ℕ :=
  3217 * (2 ^ (kOf p + 1) * WLX wc N (pG N p) QSi + (12 * wc + 7) * 2 ^ (kOf p + 1) + 1) +
    3217 * (wc * (76 * 2 ^ kOf p + 4 * (wN KX N + kOf p) + 5) + 15)

lemma two_pow_jOf_le (N p : ℕ) : 2 ^ X.jOf N p ≤ 2 ^ (kOf p + 1) :=
  Nat.pow_le_pow_right (by norm_num) (by unfold X.jOf; omega)

/-- **The cost of the generator of the description of the circuit at the public data**, with
the hypotheses `GX.InvHyp` of the rank families at the group precision. -/
theorem genT_cost_X (N p : ℕ) (o : Algo.Out N) {cR cr QAi Qni QSi : ℕ}
    (H : GX.InvHyp N (pG N p) rkI cR cr QAi Qni QSi) :
    (genT (GX.RX N) rkI (GX.plIX N) N p o).cost ≤ ECT N p QAi Qni QSi cr := by
  obtain ⟨hZk, hZn, hZa, -⟩ := ZT_facts N p
  have hb := two_le_bOf N p
  have hk' := kOf_pG N p
  have hj := X.bOf_add_jOf N p
  have hbP := two_pow_bOf_le N p
  have hJP := two_pow_jOf_le N p
  have hkZ : 2 ^ (kOf p + 1) + 2 ^ (kOf p + 1) ≤ 2 ^ ZT N p := by
    have e : 2 ^ (kOf p + 1) + 2 ^ (kOf p + 1) = 2 ^ (kOf p + 2) := by rw [pow_succ]; ring
    rw [e]
    exact Nat.pow_le_pow_right (by norm_num) hZk
  -- a batch
  have hleaf : ∀ G, G < 2 ^ (kOf p + 1) →
      (leafG (GX.RX N) rkI (GX.plIX N) N (bOf N p - 1) o G).cost ≤
        BinSel.ERB N (pG N p) QAi Qni QSi cr + 2 ^ (kOf p + 1) * (cB (ZT N p) + 1) := by
    intro G hG
    have h := leafG_cost_X (rkI := rkI) N (pG N p) o G (Zg := ZT N p)
      (by rw [hk', show bOf N p - 1 + 1 = bOf N p by omega]; omega) H
    rw [hk'] at h
    have h2 : 2 ^ (bOf N p - 1 + 1) * (cB (ZT N p) + 1) ≤
        2 ^ (kOf p + 1) * (cB (ZT N p) + 1) :=
      Nat.mul_le_mul_right _ (by rw [show bOf N p - 1 + 1 = bOf N p by omega]; exact hbP)
    omega
  -- the tree
  have ht := treeR_cost_le (leafG (GX.RX N) rkI (GX.plIX N) N (bOf N p - 1) o) (nlX N p)
    (Z := ZT N p) (Gm := 2 ^ (kOf p + 1)) (Lm := kOf p + 1) (Jm := X.jOf N p) hleaf
    (Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega) hZn (X.jOf N p) (kOf p + 1) 0
    le_rfl (by omega) le_rfl (by omega)
  have ha := genT_cost_le (GX.RX N) rkI (GX.plIX N) N p o (Z := ZT N p) hZa
  have h1 : 2 ^ X.jOf N p * (BinSel.ERB N (pG N p) QAi Qni QSi cr +
      2 ^ (kOf p + 1) * (cB (ZT N p) + 1)) ≤ 2 ^ (kOf p + 1) * (BinSel.ERB N (pG N p) QAi Qni
        QSi cr + 2 ^ (kOf p + 1) * (cB (ZT N p) + 1)) := Nat.mul_le_mul_right _ hJP
  have h2 : (2 ^ X.jOf N p - 1) * ((kOf p + 1 + 9) * cB (ZT N p) + 7) ≤
      2 ^ (kOf p + 1) * ((kOf p + 10) * cB (ZT N p) + 7) :=
    Nat.mul_le_mul (le_trans (Nat.sub_le _ _) hJP)
      (by rw [show kOf p + 1 + 9 = kOf p + 10 by omega])
  calc (genT (GX.RX N) rkI (GX.plIX N) N p o).cost
      ≤ (treeR (leafG (GX.RX N) rkI (GX.plIX N) N (bOf N p - 1) o) (nlX N p) (X.jOf N p)
          (kOf p + 1) 0).cost +
        200 * (2 ^ kOf p * (kOf p + 1) + wN KX N + kOf p + 5) *
          (cB (ZT N p) + 40 * cB (ZT N p) + 1) := ha
    _ ≤ (2 ^ X.jOf N p * (BinSel.ERB N (pG N p) QAi Qni QSi cr +
          2 ^ (kOf p + 1) * (cB (ZT N p) + 1)) +
          (2 ^ X.jOf N p - 1) * ((kOf p + 1 + 9) * cB (ZT N p) + 7)) +
        200 * (2 ^ kOf p * (kOf p + 1) + wN KX N + kOf p + 5) *
          (cB (ZT N p) + 40 * cB (ZT N p) + 1) := Nat.add_le_add_right ht _
    _ ≤ ECT N p QAi Qni QSi cr := Nat.add_le_add_right (Nat.add_le_add h1 h2) _

/-- **The size of the description of the circuit at the public data.** -/
theorem genT_size_X (N p : ℕ) (o : Algo.Out N) {cR cr QAi Qni QSi : ℕ}
    (H : GX.InvHyp N (pG N p) rkI cR cr QAi Qni QSi) :
    Prg.size LRule.sem (genT (GX.RX N) rkI (GX.plIX N) N p o).val ≤ EST N p QSi := by
  have hk' := kOf_pG N p
  have hJP := two_pow_jOf_le N p
  have hleaf : ∀ G, Prg.size LRule.sem
      (leafG (GX.RX N) rkI (GX.plIX N) N (bOf N p - 1) o G).val ≤
        3 * (GX.SzX N (pG N p) QSi + Root.rtLen (GX.SelX N (pG N p)).rt + 4) := by
    intro G
    have h := leafG_size_X (rkI := rkI) N (pG N p) o G H
    rw [hk'] at h
    exact h
  have ht := treeR_size_le (leafG (GX.RX N) rkI (GX.plIX N) N (bOf N p - 1) o) (nlX N p) hleaf
    (X.jOf N p) (kOf p + 1) 0
  have hs := genT_size_le (GX.RX N) rkI (GX.plIX N) N p o
  have h1 := Nat.mul_le_mul_right
    (3 * (GX.SzX N (pG N p) QSi + Root.rtLen (GX.SelX N (pG N p)).rt + 4)) hJP
  have h2 : 19 * (2 ^ X.jOf N p - 1) ≤ 19 * 2 ^ (kOf p + 1) :=
    Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) hJP)
  calc Prg.size LRule.sem (genT (GX.RX N) rkI (GX.plIX N) N p o).val
      ≤ 3 * Prg.size LRule.sem (treeR (leafG (GX.RX N) rkI (GX.plIX N) N (bOf N p - 1) o)
          (nlX N p) (X.jOf N p) (kOf p + 1) 0).val + 228 * 2 ^ kOf p +
          8 * (wN KX N + kOf p) + 45 := hs
    _ ≤ 3 * (2 ^ (kOf p + 1) *
          (3 * (GX.SzX N (pG N p) QSi + Root.rtLen (GX.SelX N (pG N p)).rt + 4)) +
        19 * 2 ^ (kOf p + 1)) + 228 * 2 ^ kOf p + 8 * (wN KX N + kOf p) + 45 := by
      have := Nat.add_le_add h1 h2
      have := Nat.mul_le_mul_left 3 (ht.trans this)
      omega
    _ = EST N p QSi := rfl

/-- **The work of the controller on the description of the circuit at the public data.** -/
theorem genT_work_X (wc N p : ℕ) (o : Algo.Out N) {cR cr QAi Qni QSi : ℕ}
    (H : GX.InvHyp N (pG N p) rkI cR cr QAi Qni QSi) :
    Prg.work LRule.sem wc (genT (GX.RX N) rkI (GX.plIX N) N p o).val ≤ EWT wc N p QSi := by
  have hk' := kOf_pG N p
  have hJP := two_pow_jOf_le N p
  have hleaf : ∀ G, Prg.work LRule.sem wc
      (leafG (GX.RX N) rkI (GX.plIX N) N (bOf N p - 1) o G).val ≤ WLX wc N (pG N p) QSi := by
    intro G
    have h := leafG_work_X (rkI := rkI) wc N (pG N p) o G H
    rw [hk'] at h
    exact h
  have ht := treeR_work_le wc (leafG (GX.RX N) rkI (GX.plIX N) N (bOf N p - 1) o) (nlX N p)
    hleaf (X.jOf N p) (kOf p + 1) 0
  have hw := genT_work_le (GX.RX N) rkI (GX.plIX N) wc N p o
  have h1 := Nat.mul_le_mul_right (WLX wc N (pG N p) QSi) hJP
  have h2 : (12 * wc + 7) * (2 ^ X.jOf N p - 1) ≤ (12 * wc + 7) * 2 ^ (kOf p + 1) :=
    Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) hJP)
  calc Prg.work LRule.sem wc (genT (GX.RX N) rkI (GX.plIX N) N p o).val
      ≤ 3217 * (Prg.work LRule.sem wc (treeR (leafG (GX.RX N) rkI (GX.plIX N) N (bOf N p - 1) o)
          (nlX N p) (X.jOf N p) (kOf p + 1) 0).val + 1) +
        3217 * (wc * (76 * 2 ^ kOf p + 4 * (wN KX N + kOf p) + 5) + 15) := hw
    _ ≤ 3217 * (2 ^ (kOf p + 1) * WLX wc N (pG N p) QSi + (12 * wc + 7) * 2 ^ (kOf p + 1) + 1) +
        3217 * (wc * (76 * 2 ^ kOf p + 4 * (wN KX N + kOf p) + 5) + 15) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 3217
        (Nat.add_le_add_right (ht.trans (Nat.add_le_add h1 h2)) 1)) _
    _ = EWT wc N p QSi := rfl

/-- **The cost of the controller on every record of outcomes** is at most the work bound. -/
theorem genT_exec_X (wc N p : ℕ) (o : Algo.Out N) {cR cr QAi Qni QSi : ℕ}
    (H : GX.InvHyp N (pG N p) rkI cR cr QAi Qni QSi) (ω : List Bool) :
    (Prg.exec LRule.sem wc (genT (GX.RX N) rkI (GX.plIX N) N p o).val ω).cost ≤
      EWT wc N p QSi :=
  (Prg.exec_cost_le LRule.sem wc _ ω).trans (genT_work_X wc N p o H)

end Public

/-! ### Polynomial bounds -/

section Q

variable {QAi Qni QSi cr : ℕ → ℕ → ℕ} (hA : PolyNP QAi) (hn : PolyNP Qni) (hS : PolyNP QSi)
  (hr : PolyNP cr)

lemma poly_ZT : PolyNP ZT := PolyNP.add GX.ZF_poly (PolyNP.comp_pG GX.ZF_poly)

lemma poly_wcT : PolyNP wcT := by
  unfold wcT
  exact PolyNP.smul 4 (PolyNP.add poly_ZT (PolyNP.const 1))

lemma poly_wN : PolyNP fun N _ => wN KX N := GX.poly_concWork

include hA hn hS hr in
/-- **The cost bound of the generator is polynomial.** -/
theorem ECT_poly : PolyNP fun N p =>
    ECT N p (QAi N (pG N p)) (Qni N (pG N p)) (QSi N (pG N p)) (cr N (pG N p)) := by
  have h1 := PolyNP.comp_pG (BinSel.ERB_poly hA hn hS hr)
  have h2 := PolyNP.cB poly_ZT
  have h3 := poly_wN
  have h4 := GX.poly_e
  have h5 := GX.poly_e'
  have h6 := GX.poly_k
  unfold ECT
  poly

include hS in
/-- **The size bound of the description is polynomial.** -/
theorem EST_poly : PolyNP fun N p => EST N p (QSi N (pG N p)) := by
  have h1 := PolyNP.comp_pG (GX.poly_SzX hS)
  have h2 := PolyNP.comp_pG GX.poly_rtLen
  have h3 := poly_wN
  have h4 := GX.poly_e
  have h5 := GX.poly_e'
  have h6 := GX.poly_k
  unfold EST
  poly

include hS in
/-- **The work bound of the controller is polynomial**, for a polynomial charge `wc`. -/
theorem EWT_poly {wc : ℕ → ℕ → ℕ} (hw : PolyNP wc) :
    PolyNP fun N p => EWT (wc N p) N p (QSi N (pG N p)) := by
  have hSz := PolyNP.comp_pG (GX.poly_SzX hS)
  have hrt := PolyNP.comp_pG GX.poly_rtLen
  have hL : PolyNP fun N p => Root.lExtra
      (GX.SzX N (pG N p) (QSi N (pG N p)) + Root.rtLen (GX.SelX N (pG N p)).rt + 4) := by
    unfold Root.lExtra
    have h1 : PolyNP fun N p => GX.SzX N (pG N p) (QSi N (pG N p)) +
        Root.rtLen (GX.SelX N (pG N p)).rt + 4 := by poly
    have h2 := PolyNP.cB h1
    poly
  have hc : PolyNP fun N p => CRule.cbound (GX.SzX N (pG N p) (QSi N (pG N p))) :=
    PolyNP.mono (PolyNP.smul (2 ^ 16) (PolyNP.pow (PolyNP.add hSz (PolyNP.const 1)) 7))
      fun N p _ _ => PrgLeaf.cbound_le_pow _
  have h3 := poly_wN
  have h4 := GX.poly_e
  have h5 := GX.poly_e'
  have h6 := GX.poly_k
  unfold EWT WLX
  poly

end Q

end BatchD

end Gen

end Graded
