import GradedSynthesis.Gen.GenXFinA

/-!
# The emitted description with the public data: leaf and family bounds (Theorem 2.2)

With `d = 2^l` (`l = lN N`), `e = 2^{k+1}` and the bit length `Z = ZF N p`:

* `wX`, `KX`, `bmX`: crude bounds of the width `wd` of the leaf tables (`≤ 21 d⁴`), of the length
  of the leaf strings (`≤ 21 d²`) and of the leaf exponents (`bexp + m + 1 ≤ 3 l + 17`);
* `GF h = G_root + (k + 1 − h) B_ch`: the cost bound of the evaluations of the families at the
  height `h` (`G_root` at the root call, `B_ch` per level, `Dsc.childB` with crude arguments);
  `GF_step` (the hypothesis `hG` of the recursion) and `GF_le`: `GF h ≤ GFmax`;
* `QAleaf`, `QnLeaf`, `QSleaf`: the fixed cost, the numbering evaluations and the size of the
  description of a leaf-level call are at most `Q · 2^{Li}` (`leafA_le_X`, `leafN_le_X`,
  `leafSize_le_X`); `lfZ_X`: the operand bound of the leaf-level calls holds at `Z`.
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

open Exec Graded.Level Graded.Level.Pub Graded.Depth Graded.Upper Graded.Round

namespace GX

/-! ### Crude bounds of the leaf parameters -/

/-- The bound `21 d⁴` of the width of the leaf tables. -/
noncomputable def wX (N : ℕ) : ℕ := 21 * (2 ^ Algo.X.lN N) ^ 4

/-- The bound `21 d²` of the length of the leaf strings. -/
noncomputable def KX (N : ℕ) : ℕ := 21 * (2 ^ Algo.X.lN N) ^ 2

/-- The bound `3 l + 17` of the leaf exponents. -/
noncomputable def bmX (N : ℕ) : ℕ := 3 * Algo.X.lN N + 17

lemma wd_le_wX (N : ℕ) :
    LeafCall.wd (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al (KL (Algo.X.lN N)) ≤ wX N := by
  have hl := Algo.hlN N
  have ha := Crude.ah_le (l := Algo.X.lN N) hl
  have hb := Crude.al_le (l := Algo.X.lN N) hl
  have hK := Crude.KL_le (l := Algo.X.lN N) hl
  have e2 : (2 : ℕ) ^ (2 * Algo.X.lN N) = (2 ^ Algo.X.lN N) ^ 2 := by rw [pow_mul']
  have h1 : 2 ^ (plan (Algo.X.lN N)).ah ≤ (2 ^ Algo.X.lN N) ^ 2 :=
    e2 ▸ Nat.pow_le_pow_right (by norm_num) ha
  have h2 : 2 ^ (plan (Algo.X.lN N)).al ≤ (2 ^ Algo.X.lN N) ^ 2 :=
    e2 ▸ Nat.pow_le_pow_right (by norm_num) hb
  have hd : 1 ≤ (2 ^ Algo.X.lN N) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  unfold LeafCall.wd wX
  refine max_le ?_ ?_
  · calc 2 ^ (plan (Algo.X.lN N)).ah ≤ (2 ^ Algo.X.lN N) ^ 2 := h1
      _ ≤ 21 * ((2 ^ Algo.X.lN N) ^ 2 * (2 ^ Algo.X.lN N) ^ 2) := by nlinarith
      _ = 21 * (2 ^ Algo.X.lN N) ^ 4 := by ring
  · calc 2 ^ (plan (Algo.X.lN N)).al * KL (Algo.X.lN N)
        ≤ (2 ^ Algo.X.lN N) ^ 2 * (21 * (2 ^ Algo.X.lN N) ^ 2) := Nat.mul_le_mul h2 hK
      _ = 21 * (2 ^ Algo.X.lN N) ^ 4 := by ring

lemma KL_le_KX (N : ℕ) : KL (Algo.X.lN N) ≤ KX N := Crude.KL_le (l := Algo.X.lN N) (Algo.hlN N)

lemma bm_le_bmX (N : ℕ) : bexp (Algo.X.lN N) + gridExp (Algo.X.lN N) + 1 ≤ bmX N := by
  have h1 := Crude.bexp_le (l := Algo.X.lN N) (Algo.hlN N)
  have h2 := Crude.gridExp_le (l := Algo.X.lN N) (Algo.hlN N)
  unfold bmX; omega

/-- The two halves of the label: `2^{Lr} 2^{Lc} = 2^{k+1}`. -/
lemma two_pow_split (p : ℕ) :
    2 ^ ((kOf p + 1) - (kOf p + 1) / 2) * 2 ^ ((kOf p + 1) / 2) = 2 ^ (kOf p + 1) := by
  rw [← pow_add]; congr 1; omega

/-! ### The leaf-level calls -/

/-- The fixed cost of a leaf-level call per inner label, for data of cost at most `cd`. -/
noncomputable def QAleaf (N p cd : ℕ) : ℕ :=
  200000 * 8 * 2 ^ (kOf p + 1) * (wX N + 1) ^ 2 * (KX N + 1) * bmX N * (cB (ZF N p) + cd + 1)

/-- The numbering evaluations of a leaf-level call per inner label. -/
noncomputable def QnLeaf (N p : ℕ) : ℕ :=
  21100 * 2 ^ (kOf p + 1) * (wX N + 1) * (KX N + 1) * bmX N

/-- The size of the description of a leaf-level call per inner label. -/
noncomputable def QSleaf (N p : ℕ) : ℕ :=
  2000 * 2 ^ (kOf p + 1) * (wX N + 1) ^ 2 * (KX N + 1) * bmX N * (ZF N p + 1)

theorem leafA_le_X (N p Li cd : ℕ) :
    PrgLeaf.leafA 7 (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N)) (KL (Algo.X.lN N))
      ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li (plan (Algo.X.lN N)).ah
      (plan (Algo.X.lN N)).al (ZF N p) cd ≤ QAleaf N p cd * 2 ^ Li := by
  have h := PrgLeaf.leafA_le_poly (B := 7) (bexp := bexp (Algo.X.lN N))
    (m := gridExp (Algo.X.lN N)) (Lr := (kOf p + 1) - (kOf p + 1) / 2)
    (Lc := (kOf p + 1) / 2) (Li := Li) (ah := (plan (Algo.X.lN N)).ah)
    (al := (plan (Algo.X.lN N)).al) (KL_pos (Algo.X.lN N)) (ZF N p) cd
  refine h.trans ?_
  have hw := wd_le_wX N
  have hK := KL_le_KX N
  have hb := bm_le_bmX N
  have hs := two_pow_split p
  calc 200000 * (7 + 1) * 2 ^ ((kOf p + 1) - (kOf p + 1) / 2) * 2 ^ ((kOf p + 1) / 2) *
        (LeafCall.wd (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al (KL (Algo.X.lN N)) + 1) ^ 2 *
        (KL (Algo.X.lN N) + 1) * (bexp (Algo.X.lN N) + gridExp (Algo.X.lN N) + 1) *
        (cB (ZF N p) + cd + 1) * 2 ^ Li
      = 200000 * 8 * (2 ^ ((kOf p + 1) - (kOf p + 1) / 2) * 2 ^ ((kOf p + 1) / 2)) *
        (LeafCall.wd (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al (KL (Algo.X.lN N)) + 1) ^ 2 *
        (KL (Algo.X.lN N) + 1) * (bexp (Algo.X.lN N) + gridExp (Algo.X.lN N) + 1) *
        (cB (ZF N p) + cd + 1) * 2 ^ Li := by ring
    _ ≤ 200000 * 8 * 2 ^ (kOf p + 1) * (wX N + 1) ^ 2 * (KX N + 1) * bmX N *
        (cB (ZF N p) + cd + 1) * 2 ^ Li := by rw [hs]; gcongr
    _ = QAleaf N p cd * 2 ^ Li := by unfold QAleaf; ring

theorem leafN_le_X (N p Li : ℕ) :
    PrgLeaf.leafN (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N)) (KL (Algo.X.lN N))
      ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li (plan (Algo.X.lN N)).ah
      (plan (Algo.X.lN N)).al ≤ QnLeaf N p * 2 ^ Li := by
  have h := PrgLeaf.leafN_le_poly (bexp := bexp (Algo.X.lN N))
    (m := gridExp (Algo.X.lN N)) (Lr := (kOf p + 1) - (kOf p + 1) / 2)
    (Lc := (kOf p + 1) / 2) (Li := Li) (ah := (plan (Algo.X.lN N)).ah)
    (al := (plan (Algo.X.lN N)).al) (KL_pos (Algo.X.lN N))
  refine h.trans ?_
  have hw := wd_le_wX N
  have hK := KL_le_KX N
  have hb := bm_le_bmX N
  have hs := two_pow_split p
  calc 21100 * 2 ^ ((kOf p + 1) - (kOf p + 1) / 2) * 2 ^ ((kOf p + 1) / 2) *
        (LeafCall.wd (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al (KL (Algo.X.lN N)) + 1) *
        (KL (Algo.X.lN N) + 1) * (bexp (Algo.X.lN N) + gridExp (Algo.X.lN N) + 1) * 2 ^ Li
      = 21100 * (2 ^ ((kOf p + 1) - (kOf p + 1) / 2) * 2 ^ ((kOf p + 1) / 2)) *
        (LeafCall.wd (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al (KL (Algo.X.lN N)) + 1) *
        (KL (Algo.X.lN N) + 1) * (bexp (Algo.X.lN N) + gridExp (Algo.X.lN N) + 1) * 2 ^ Li := by
        ring
    _ ≤ 21100 * 2 ^ (kOf p + 1) * (wX N + 1) * (KX N + 1) * bmX N * 2 ^ Li := by rw [hs]; gcongr
    _ = QnLeaf N p * 2 ^ Li := by unfold QnLeaf; ring

theorem leafSize_le_X (N p Li : ℕ) :
    PrgLeaf.leafSize (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N)) (KL (Algo.X.lN N))
      ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li (plan (Algo.X.lN N)).ah
      (plan (Algo.X.lN N)).al (ZF N p) ≤ QSleaf N p * 2 ^ Li := by
  have h := PrgLeaf.leafSize_le_poly (bexp := bexp (Algo.X.lN N))
    (m := gridExp (Algo.X.lN N)) (Lr := (kOf p + 1) - (kOf p + 1) / 2)
    (Lc := (kOf p + 1) / 2) (Li := Li) (ah := (plan (Algo.X.lN N)).ah)
    (al := (plan (Algo.X.lN N)).al) (KL_pos (Algo.X.lN N)) (ZF N p)
  refine h.trans ?_
  have hw := wd_le_wX N
  have hK := KL_le_KX N
  have hb := bm_le_bmX N
  have hs := two_pow_split p
  calc 2000 * 2 ^ ((kOf p + 1) - (kOf p + 1) / 2) * 2 ^ ((kOf p + 1) / 2) *
        (LeafCall.wd (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al (KL (Algo.X.lN N)) + 1) ^ 2 *
        (KL (Algo.X.lN N) + 1) * (bexp (Algo.X.lN N) + gridExp (Algo.X.lN N) + 1) *
        (ZF N p + 1) * 2 ^ Li
      = 2000 * (2 ^ ((kOf p + 1) - (kOf p + 1) / 2) * 2 ^ ((kOf p + 1) / 2)) *
        (LeafCall.wd (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al (KL (Algo.X.lN N)) + 1) ^ 2 *
        (KL (Algo.X.lN N) + 1) * (bexp (Algo.X.lN N) + gridExp (Algo.X.lN N) + 1) *
        (ZF N p + 1) * 2 ^ Li := by ring
    _ ≤ 2000 * 2 ^ (kOf p + 1) * (wX N + 1) ^ 2 * (KX N + 1) * bmX N * (ZF N p + 1) * 2 ^ Li := by
        rw [hs]; gcongr
    _ = QSleaf N p * 2 ^ Li := by unfold QSleaf; ring

/-! ### The cost bounds of the families -/

/-- The cost bound of the evaluations of the family of the root call. -/
noncomputable def Groot (N p : ℕ) : ℕ :=
  (kOf p + 1 + 4) * cB (ZF N p) + (5 * cB (ZF N p) + (2 ^ (kOf p + 1) + 1))

/-- The overhead per level of the families (`Dsc.childB` at crude arguments). -/
noncomputable def Bch (N p : ℕ) : ℕ :=
  Dsc.childB (Algo.X.lN N + 1) (2 * Algo.X.lN N) (Algo.X.lN N + 9) (2 * Algo.X.lN N + 9)
    (Plan.cAt (Algo.X.lN N) (ZF N p)) (cB (ZF N p))

/-- **The cost bound of the evaluations of the families at the height `h`.** -/
noncomputable def GF (N p : ℕ) (h : ℕ) : ℕ := Groot N p + (kk (Algo.X.lN N) + 1 - h) * Bch N p

/-- The largest of the cost bounds of the families. -/
noncomputable def GFmax (N p : ℕ) : ℕ := Groot N p + (Algo.X.lN N + 2) * Bch N p

lemma childB_mono {Li Ln hc n Li' Ln' hc' n' c cb : ℕ} (h1 : Li ≤ Li') (h2 : Ln ≤ Ln')
    (h3 : hc ≤ hc') (h4 : n ≤ n') :
    Dsc.childB Li Ln hc n c cb ≤ Dsc.childB Li' Ln' hc' n' c cb := by
  unfold Dsc.childB Dsc.kidB
  gcongr

/-- **The family bound grows by the overhead of a level** (the hypothesis of the recursion). -/
theorem GF_step (N p : ℕ) (h Li : ℕ) (hh : h ≤ kk (Algo.X.lN N)) (hLi : Li ≤ Algo.X.lN N + 1) :
    GF N p (h + 1) + Dsc.childB Li ((plan (Algo.X.lN N)).Lin (h + 1)) (hcL (Algo.X.lN N) h)
      (hcL (Algo.X.lN N) h + jcL (Algo.X.lN N) h) (Plan.cAt (Algo.X.lN N) (ZF N p))
      (cB (ZF N p)) ≤ GF N p h := by
  have hl : 4095 ≤ Algo.X.lN N := Algo.hlN N
  have a1 := Crude.Lin_le (l := Algo.X.lN N) hl (h + 1)
  have a2 := hcL_le (l := Algo.X.lN N) hl h
  have a3 := jcL_le (l := Algo.X.lN N) hl h
  have hB := childB_mono (c := Plan.cAt (Algo.X.lN N) (ZF N p)) (cb := cB (ZF N p)) hLi a1 a2
    (show hcL (Algo.X.lN N) h + jcL (Algo.X.lN N) h ≤ 2 * Algo.X.lN N + 9 by omega)
  have e : kk (Algo.X.lN N) + 1 - h = (kk (Algo.X.lN N) + 1 - (h + 1)) + 1 := by omega
  unfold GF
  rw [e, add_mul, one_mul]
  unfold Bch at *
  omega

theorem GF_le (N p h : ℕ) : GF N p h ≤ GFmax N p := by
  have := Crude.kk_add_two_le (l := Algo.X.lN N) (Algo.hlN N)
  have h1 : kk (Algo.X.lN N) + 1 - h ≤ Algo.X.lN N + 2 := by
    have := Pub.kk_le (Algo.X.lN N); omega
  unfold GF GFmax
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) _

/-! ### The annotation -/

/-- The cost bound of one annotation: `d³ (nodeB + 1)` with crude sizes. -/
noncomputable def Bann (N p : ℕ) : ℕ :=
  (2 ^ Algo.X.lN N) ^ 3 * (Dsc.nodeB (2 ^ 9 * 2 ^ Algo.X.lN N) (Crude.C₀ * 2 ^ Algo.X.lN N)
    (2 ^ Algo.X.lN N) (Crude.C₀ * 2 ^ Algo.X.lN N) (Plan.cAt (Algo.X.lN N) (ZF N p)) (ZF N p) + 1)

/-- **The cost of one annotation of a returned program.** -/
theorem annX_cost_le (N p : ℕ) (o : Algo.Out N) (j : ℕ) : (annX (RX N) N o j).cost ≤ Bann N p := by
  have hl : 4095 ≤ Algo.X.lN N := Algo.hlN N
  have hT := Plan.top_eq_kk (l := Algo.X.lN N) hl
  have h := Dsc.annC_cost_le_unif (walshFam (Algo.X.lN N)) (RX_OK N) (Z := ZF N p)
    (c := Plan.cAt (Algo.X.lN N) (ZF N p)) (S := 2 ^ 9 * 2 ^ Algo.X.lN N)
    (W := Crude.C₀ * 2 ^ Algo.X.lN N) (Mx := 2 ^ Algo.X.lN N) (Nv := Crude.C₀ * 2 ^ Algo.X.lN N)
    (kk (Algo.X.lN N) + 1)
    (fun h' hh' => Plan.planR_costAt hl (Zpl_le_ZF N p) (by rw [hT]; omega))
    (fun h' hh' => lt_ZF_of_ZX (Crude.sizeN_lt_ZX (l := Algo.X.lN N) hl (kOf p + 1) (by omega)))
    (fun h' _ => Crude.two_pow_hcL_le (l := Algo.X.lN N) hl h')
    (fun h' hh' => Crude.wid_le (l := Algo.X.lN N) hl (by omega))
    (fun h' _ => Crude.M_le (l := Algo.X.lN N) hl h')
    (fun h' hh' => Crude.nEv_le (l := Algo.X.lN N) hl (by omega)) (o j)
  have hn := Crude.nodes_le (l := Algo.X.lN N) hl (le_refl (kk (Algo.X.lN N) + 1))
  have h2 := Nat.mul_le_mul_right (Dsc.nodeB (2 ^ 9 * 2 ^ Algo.X.lN N)
    (Crude.C₀ * 2 ^ Algo.X.lN N) (2 ^ Algo.X.lN N) (Crude.C₀ * 2 ^ Algo.X.lN N)
    (Plan.cAt (Algo.X.lN N) (ZF N p)) (ZF N p) + 1) hn
  unfold annX Bann
  omega

/-! ### The root matrices -/

/-- The cost bound of an evaluation of the root matrices. -/
noncomputable def cfX (N p : ℕ) : ℕ :=
  3 * Plan.cAt (Algo.X.lN N) (ZF N p) + (Algo.X.lN N + 11) * cB (ZF N p) + 4 * cB (ZF N p) +
    Plan.cAt (Algo.X.lN N) (ZF N p) + 2 * Algo.X.lN N * cB (ZF N p) +
    Dsc.bankB (2 ^ Algo.X.lN N) (Crude.C₀ * 2 ^ Algo.X.lN N) ((2 ^ Algo.X.lN N) ^ 2)
      (Plan.cAt (Algo.X.lN N) (ZF N p))
      (Dsc.supDB (Plan.cAt (Algo.X.lN N) (ZF N p)) (Groot N p) (cB (ZF N p))
        (2 ^ 10 * 2 ^ Algo.X.lN N) (Crude.C₀ * 2 ^ Algo.X.lN N)) (cB (ZF N p))

lemma bankB_mono {M nev q c cG cb M' nev' q' cG' : ℕ} (h1 : M ≤ M') (h2 : nev ≤ nev')
    (h3 : q ≤ q') (h4 : cG ≤ cG') : Dsc.bankB M nev q c cG cb ≤ Dsc.bankB M' nev' q' c cG' cb := by
  unfold Dsc.bankB
  gcongr

lemma supDB_mono {c cd cb H w cd' H' w' : ℕ} (h1 : cd ≤ cd') (h2 : H ≤ H') (h3 : w ≤ w') :
    Dsc.supDB c cd cb H w ≤ Dsc.supDB c cd' cb H' w' := by
  unfold Dsc.supDB
  omega

/-- **The cost of the root matrices of the emitted description.** -/
theorem rootFR_cost_le_cfX (N p : ℕ) (o : Algo.Out N) (a b i j : ℕ)
    (ha : a < 2 ^ ((kOf p + 1) - (kOf p + 1) / 2)) (hb : b < 2 ^ ((kOf p + 1) / 2))
    (hi : i < (plan (Algo.X.lN N)).wid (kk (Algo.X.lN N) + 1))
    (hj : j < (plan (Algo.X.lN N)).wid (kk (Algo.X.lN N) + 1)) :
    (Dsc.rootFR (walshFam (Algo.X.lN N)) (RX N) (kk (Algo.X.lN N))
      (famX p (annLX (RX N) N p o).val) a b i j).cost ≤ cfX N p := by
  have hl : 4095 ≤ Algo.X.lN N := Algo.hlN N
  have hT := Plan.top_eq_kk (l := Algo.X.lN N) hl
  have hroot := famCostOK_root (N := N) p (annLX (RX N) N p o).val (Z := ZF N p)
    (G := GF N p) (by have := lin_le_ZF N p; omega) (by unfold GF; simp [Groot])
  obtain ⟨-, -, -, -, hcost⟩ := hroot
  have h := rootFR_famX_cost_le N p (annLX (RX N) N p o).val (RX_OK N) (Z := ZF N p)
    (c := Plan.cAt (Algo.X.lN N) (ZF N p)) (cd := GF N p (kk (Algo.X.lN N) + 1))
    (Plan.planR_costAt hl (Zpl_le_ZF N p) (by rw [hT]))
    (lt_ZF_of_ZX (Crude.bankN_lt_ZX (l := Algo.X.lN N) hl (kOf p + 1) le_rfl))
    (fun r cc v hr hc hv => hcost r cc 0 v hr hc (by simp) hv) a b i j ha hb hi hj
  refine h.trans ?_
  have g1 : GF N p (kk (Algo.X.lN N) + 1) = Groot N p := by unfold GF; simp
  rw [g1]
  have a1 := hcL_le (l := Algo.X.lN N) hl (kk (Algo.X.lN N))
  have a2 := Crude.gI_le (l := Algo.X.lN N) hl (kk (Algo.X.lN N))
  have a3 := Crude.M_le (l := Algo.X.lN N) hl (kk (Algo.X.lN N))
  have a4 := Crude.nEv_le (l := Algo.X.lN N) hl (le_refl (kk (Algo.X.lN N)))
  have a5 := Crude.q_le (l := Algo.X.lN N) hl (kk (Algo.X.lN N))
  have a6 := Crude.Hn_le (l := Algo.X.lN N) hl (kk (Algo.X.lN N))
  have a7 := Crude.wid_le (l := Algo.X.lN N) hl (show kk (Algo.X.lN N) ≤ kk (Algo.X.lN N) + 1 by
    omega)
  have hB := bankB_mono (c := Plan.cAt (Algo.X.lN N) (ZF N p)) (cb := cB (ZF N p)) a3 a4 a5
    (supDB_mono (c := Plan.cAt (Algo.X.lN N) (ZF N p)) (cb := cB (ZF N p)) (le_refl (Groot N p))
      a6 a7)
  have hc1 : (hcL (Algo.X.lN N) (kk (Algo.X.lN N)) + 2) * cB (ZF N p) ≤
      (Algo.X.lN N + 11) * cB (ZF N p) := Nat.mul_le_mul_right _ (by omega)
  have hc2 : (plan (Algo.X.lN N)).gI (kk (Algo.X.lN N)) * cB (ZF N p) ≤
      2 * Algo.X.lN N * cB (ZF N p) := Nat.mul_le_mul_right _ a2
  unfold cfX
  omega

/-! ### The operand bound of the leaf-level calls -/

/-- **The operand bound of the leaf-level calls holds at the bit length `ZF`.** -/
theorem lfZ_X (N p Li : ℕ) (hLi : Li ≤ Algo.X.lN N + 1) :
    PrgLeaf.LfZ 7 (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N)) (KL (Algo.X.lN N))
      ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li (plan (Algo.X.lN N)).ah
      (plan (Algo.X.lN N)).al (ZF N p) := by
  refine PrgLeaf.lfZ_of_lt (KL_pos (Algo.X.lN N)) (lt_ZF ?_)
  have hl : 4095 ≤ Algo.X.lN N := Algo.hlN N
  have hw0 := wd_le_wX N
  have hK0 := KL_le_KX N
  have hb0 := bm_le_bmX N
  unfold wX at hw0
  unfold KX at hK0
  unfold bmX at hb0
  set d := 2 ^ Algo.X.lN N with hd
  set e := 2 ^ (kOf p + 1) with he
  have hd1 : 1 ≤ d := Nat.one_le_two_pow
  have he1 : 1 ≤ e := Nat.one_le_two_pow
  have hC := Crude.one_le_C₀
  have hld : Algo.X.lN N + 1 ≤ d := Nat.lt_two_pow_self
  have h1 : 2 ^ ((kOf p + 1) - (kOf p + 1) / 2 + (kOf p + 1) / 2 + Li) ≤ 2 * e * d := by
    have e1 : (kOf p + 1) - (kOf p + 1) / 2 + (kOf p + 1) / 2 + Li = (kOf p + 1) + Li := by
      omega
    rw [e1, pow_add]
    have : 2 ^ Li ≤ 2 * d := by
      calc 2 ^ Li ≤ 2 ^ (Algo.X.lN N + 1) := Nat.pow_le_pow_right (by norm_num) hLi
        _ = 2 * d := by rw [hd, pow_succ]; ring
    calc e * 2 ^ Li ≤ e * (2 * d) := Nat.mul_le_mul_left _ this
      _ = 2 * e * d := by ring
  have h2 : LeafCall.wd (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al (KL (Algo.X.lN N)) + 1 ≤
      22 * d ^ 4 := by
    have : 1 ≤ d ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  have h3 : KL (Algo.X.lN N) + 1 ≤ 22 * d ^ 2 := by
    have : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have h4 : bexp (Algo.X.lN N) + gridExp (Algo.X.lN N) + 7 + 1 ≤ 4 * d := by
    omega
  have hXB : Crude.XB (Algo.X.lN N) (kOf p + 1) = 2 ^ 14 * (Crude.C₀ ^ 2 * d ^ 6 * e) := rfl
  calc PrgLeaf.lfZX 7 (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N)) (KL (Algo.X.lN N))
        ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li (plan (Algo.X.lN N)).ah
        (plan (Algo.X.lN N)).al
      ≤ 1000 * (2 * e * d) * (22 * d ^ 4) ^ 2 * (22 * d ^ 2) * (4 * d) := by
        unfold PrgLeaf.lfZX
        gcongr
    _ = 85184000 * e * d ^ 12 := by ring
    _ ≤ 2 ^ 28 * Crude.C₀ ^ 4 * d ^ 12 * e ^ 2 := by
        have c1 : 85184000 ≤ 2 ^ 28 * Crude.C₀ ^ 4 := by
          have : 1 ≤ Crude.C₀ ^ 4 := Nat.one_le_pow _ _ (by omega)
          calc 85184000 ≤ 2 ^ 28 := by norm_num
            _ ≤ 2 ^ 28 * Crude.C₀ ^ 4 := Nat.le_mul_of_pos_right _ (by omega)
        have c2 : e ≤ e ^ 2 := Nat.le_self_pow (by norm_num) e
        calc 85184000 * e * d ^ 12 = 85184000 * d ^ 12 * e := by ring
          _ ≤ 2 ^ 28 * Crude.C₀ ^ 4 * d ^ 12 * e ^ 2 := by gcongr
    _ = Crude.XB (Algo.X.lN N) (kOf p + 1) ^ 2 := by rw [hXB]; ring
    _ ≤ Crude.XB (Algo.X.lN N) (kOf p + 1) ^ 4 := by
        have : 1 ≤ Crude.XB (Algo.X.lN N) (kOf p + 1) := by
          rw [hXB]
          have : 0 < Crude.C₀ ^ 2 * d ^ 6 * e :=
            Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hC) (Nat.pow_pos hd1)) he1
          omega
        exact Nat.pow_le_pow_right this (by norm_num)

end GX

end Gen

end Graded
