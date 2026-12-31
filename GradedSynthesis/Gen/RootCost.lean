import GradedSynthesis.Gen.RootSel

/-!
# Size, work and cost of the description of the returned circuit (Theorem 2.2)

Bounds for the generator `selAmpR` of the description of the circuit `Amp.cAmp (selX N p xs)`
returned by the compiler of Theorem 2.2 (`Gen/RootSel.lean`), in terms of the description of the
root call (`callP`: the generator `cG` on the numbering of the root call's wires):

* `selAmpR_size_le`: the size of the description, at most `9 (size + rtLen + 4)` for the
  description of the root call and the gates of the root (`rtLen`), and `228 · 2^k + 8 (w + k) + 45`
  for the amplified word (Lemma 9.2);
* `selAmpR_work_le`: the work of the controller, `3217` runs of the legalised description of the
  root (`work_legalP_le`) and the gates of the amplified word;
* `card_AWq`, `card_GWq`, `gX_lt`: the numbers of wires of the root and of the amplified word,
  and the numbering below the latter;
* `placedSel_val`, `placedSel_lt`, `placedSel_cost_le`: the numbering of the root call's wires
  fed to the call generator: `gX ∘ place` on their ranks, below the number of wires of the
  amplified word, of cost at most `33 cB Z`;
* `selAmpR_cost_le`, `selAmpR_cost_le'`: the cost of the generator, for operands below `2^Z`
  (with the explicit bound `rtCost` of the root, and with the simple bound of `rtCost_le`).
-/

set_option synthInstance.maxSize 65536
set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace Root

open Exec Graded.Level Graded.Level.RtSel Graded.Level.Pub Graded.Round Graded.Algo
  Graded.Upper

/-! ### Size, work and cost of the description -/

/-- The description of the root call inside `selAmpR`: the generator `cG` on the numbering of the
root call's wires through `selNumR`. -/
def callP (S : SelN) (cG : CallRec.NGen) : Cnt (Prg CRule ℕ) :=
  cG (placedR (rtOff S.rt) (selNumR S.q S.nW S.k))

/-- The description of the root inside `selAmpR` is `rootPrgR` on the description `callP` of the
root call. -/
lemma selAmpR_root (S : SelN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen) :
    (rootGenR S.rt fmR cG (selNumR S.q S.nW S.k)).val =
      (rootPrgR S.rt (selNumR S.q S.nW S.k) fmR (callP S cG).val).val := rfl

/-- **The size of the description of the returned circuit**: three copies of the legalised
description of the root, the mode logic, the preparations and the reflections (Lemma 9.2). -/
theorem selAmpR_size_le (S : SelN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen) :
    Prg.size LRule.sem (selAmpR S fmR cG).val ≤
      9 * (Prg.size CRule.sem (callP S cG).val + rtLen S.rt + 4) + 228 * 2 ^ S.k +
        8 * (S.nW + S.k) + 45 := by
  have a1 := Gen.Amp.ampR_size_le LRule.sem S.q S.nW S.k S.t pure
    (Prg.legalP (rootGenR S.rt fmR cG (selNumR S.q S.nW S.k)).val)
  have a2 := size_legalP_le (rootGenR S.rt fmR cG (selNumR S.q S.nW S.k)).val
  have a3 := rootPrgR_size_le S.rt (selNumR S.q S.nW S.k) fmR (callP S cG).val
  rw [← selAmpR_root] at a3
  simp only [selAmpR, val_bind, Prg.legalPC_val]
  omega

/-- **The work of the controller on the description of the returned circuit**: `3217` runs of
the legalised description of the root (Lemma 9.2), whose work is at most `3 + lExtra S'` times
the work on the description of the root (`S'` its size). -/
theorem selAmpR_work_le (wc : ℕ) (S : SelN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (cG : CallRec.NGen) :
    Prg.work LRule.sem wc (selAmpR S fmR cG).val ≤
      3217 * ((3 + lExtra (Prg.size CRule.sem (callP S cG).val + rtLen S.rt + 4)) *
        (Prg.work CRule.sem wc (callP S cG).val + wc * rtLen S.rt + 4) + 1) +
      3217 * (wc * (76 * 2 ^ S.k + 4 * (S.nW + S.k) + 5) + 15) := by
  set d := (rootGenR S.rt fmR cG (selNumR S.q S.nW S.k)).val with hd
  have a1 := Gen.Amp.ampR_work_le LRule.sem wc S.q S.nW S.k S.t pure (Prg.legalP d)
  have s3 := rootPrgR_size_le S.rt (selNumR S.q S.nW S.k) fmR (callP S cG).val
  have w3 := rootPrgR_work_le wc S.rt (selNumR S.q S.nW S.k) fmR (callP S cG).val
  rw [← selAmpR_root, ← hd] at s3 w3
  have a2 := work_legalP_le wc _ d s3
  have a4 := Nat.mul_le_mul_left
    (3 + lExtra (Prg.size CRule.sem (callP S cG).val + rtLen S.rt + 4)) w3
  have e : Prg.work LRule.sem wc (selAmpR S fmR cG).val =
      Prg.work LRule.sem wc (Gen.Amp.ampR S.q S.nW S.k S.t pure (Prg.legalP d)).val := by
    simp only [selAmpR, val_bind, Prg.legalPC_val]
    rfl
  rw [e]
  exact a1.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 3217 (Nat.add_le_add_right (a2.trans a4) 1)) _)

section CostMain

variable (q : ℕ) (hl : 4095 ≤ Fintype.card (Fin q)) (k : ℕ)

include hl

/-- The number of data wires of the layout. -/
local notation "nq" => Fintype.card (Fin q)

/-- The wires of the root of the selection circuit. -/
local notation "AWq" => AW (plan nq) (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2)
  (ScRt nq (k + 1))

/-- The wires of the amplified word. -/
local notation "GWq" => Graded.Amp.GW (Fin q) (concWork nq) k (Fintype.card (TWRt nq (k + 1)))

/-- **The number of wires of the root of the selection circuit.** -/
lemma card_AWq : Rk.card AWq =
    2 + ((k + 1) + (concWork nq + q)) + Fintype.card (TWRt nq (k + 1)) := by
  have hW := card_WWL_eq q hl
  have hD := card_DWL_eq q hl
  have hT : Rk.card (TWRt nq (k + 1)) = Fintype.card (TWRt nq (k + 1)) := Rk.card_eq_fintypeCard
  show 2 + (((k + 1) - (k + 1) / 2 + (k + 1) / 2) + (Rk.card (WWL nq) + Rk.card (DWL nq))) +
    Rk.card (TWRt nq (k + 1)) = _
  rw [hW, hD, hT]
  omega

omit hl in
/-- **The number of wires of the amplified word**: `q + 2 w + 3 k + t + 13`. -/
lemma card_GWq : Rk.card GWq =
    q + 2 * concWork nq + 3 * k + Fintype.card (TWRt nq (k + 1)) + 13 := by
  show q + (concWork nq + ((k + 2) + (2 + 1))) + (Fintype.card (TWRt nq (k + 1)) +
    ((k + 4) + (Graded.Amp.restW (D := Fin q) (w := concWork nq) (k := k)).length)) = _
  rw [Graded.Amp.length_restW]
  omega

lemma gX_lt (v : AWq) :
    gX q hl k v < q + 2 * concWork nq + 3 * k + Fintype.card (TWRt nq (k + 1)) + 13 := by
  exact lt_of_lt_of_eq (Rk.rk (Graded.Amp.fSel (Sum.map (ePWS (Fin q) (eDataX _ hl) (ωX hl)
    (k + 1)) id (Sum.map id (eTX nq (k + 1)) v)) : GWq)).isLt (card_GWq q k)

/-- The wires of the root call of the selection circuit. -/
local notation "CWq" => Plan.CW (plan nq) (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2)
  ((k + 1) / 2) 0 (ScRt nq (k + 1))

/-- **The numbering of the root call's wires** fed to the call generator (`placedR` through
`selNumR`) is `gX ∘ place` on their ranks. -/
lemma placedSel_val (v : CWq) :
    (placedR (rtOff (SelN.of q k).rt) (selNumR q (concWork nq) k) (Rk.rk v)).val =
      gX q hl k (place (plan nq) (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2)
        (ScRt nq (k + 1)) v) :=
  placedR_val (plan nq) (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2)
    (ScRt nq (k + 1)) (gX q hl k) (selNumR q (concWork nq) k) (selNumR_val q hl k) v

/-- The numbers of the root call's wires are below the number of wires of the amplified word. -/
lemma placedSel_lt {r : ℕ} (hr : r < Rk.card CWq) :
    (placedR (rtOff (SelN.of q k).rt) (selNumR q (concWork nq) k) r).val <
      q + 2 * concWork nq + 3 * k + Fintype.card (TWRt nq (k + 1)) + 13 := by
  have e : r = ((Rk.rk (Rk.unrk ⟨r, hr⟩ : CWq) : Fin (Rk.card CWq)) : ℕ) := by
    rw [Rk.rk_unrk]
  rw [e, placedSel_val]
  exact gX_lt q hl k _

/-- **The cost of the numbering of the root call's wires** fed to the call generator: at most
`33 cB Z` on their ranks. -/
lemma placedSel_cost_le {Z : ℕ} (hZ : (SelN.of q k).rt.sz < 2 ^ Z)
    (hZ' : q + 2 * concWork nq + 3 * k + Fintype.card (TWRt nq (k + 1)) + 16 < 2 ^ Z) {r : ℕ}
    (hr : r < Rk.card CWq) :
    (placedR (rtOff (SelN.of q k).rt) (selNumR q (concWork nq) k) r).cost ≤ 33 * cB Z := by
  have hcard2 := card_AWq q hl k
  have h := placedR_cost_le (plan nq) (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2)
    (ScRt nq (k + 1)) hZ (selNumR q (concWork nq) k) (27 * cB Z)
    (fun a ha => selNumR_cost_le (t := Fintype.card (TWRt nq (k + 1))) (by omega) hZ') hr
  exact le_trans h (by omega)

/-- **The cost of the generator of the description of the returned circuit**, for `sz < 2^Z`
and `q + 2 w + 3 k + t + 16 < 2^Z`, matrix entries of cost at most `c_f` and a description of
the root call with wires below `2^Z`: the offsets and the description of the root call, the
description of the root (`rtCost` with the numbering of cost `27 cB Z`), the legalisation, and
the amplified word (`Amp.ampR_cost_le_rk`). -/
theorem selAmpR_cost_le {Z cf : ℕ} (S : SelN) (hS : S = SelN.of q k)
    (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen) (hZ : S.rt.sz < 2 ^ Z)
    (hZ' : S.q + 2 * S.nW + 3 * S.k + S.t + 16 < 2 ^ Z)
    (hf : ∀ a b i j, a < 2 ^ S.rt.Lr → b < 2 ^ S.rt.Lc → i < S.rt.w → j < S.rt.w →
      (fmR a b i j).cost ≤ cf)
    (hwb : Prg.WireBound (2 ^ Z) (callP S cG).val) :
    (selAmpR S fmR cG).cost ≤
      (S.rt.Lr + S.rt.Lc + 27) * cB Z + (callP S cG).cost + rtCost S.rt Z (27 * cB Z) cf +
        (Prg.nGates (callP S cG).val + rtLen S.rt) * (3 * cB Z + 8) +
        (Prg.size CRule.sem (callP S cG).val + rtLen S.rt + 4) +
        200 * (2 ^ S.k * (S.k + 1) + S.nW + S.k + 5) * (cB Z + 1) := by
  have hg : ∀ a, a ≤ (rtOff S.rt).oAux → (selNumR S.q S.nW S.k a).cost ≤ 27 * cB Z := by
    subst hS
    intro a ha
    have hcard := card_AW_eq (plan nq) (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2)
      ((k + 1) / 2) (ScRt nq (k + 1))
    have hcard2 := card_AWq q hl k
    simp only [SelN.of_q, SelN.of_nW, SelN.of_k, SelN.of_t, SelN.of_rt] at ha hZ' ⊢
    exact selNumR_cost_le (t := Fintype.card (TWRt nq (k + 1))) (by omega) hZ'
  have hwbd : Prg.WireBound (2 ^ Z) (rootGenR S.rt fmR cG (selNumR S.q S.nW S.k)).val := by
    subst hS
    have hgB : ∀ v, gX q hl k v < 2 ^ Z := fun v => by
      have := gX_lt q hl k v
      simp only [SelN.of_q, SelN.of_nW, SelN.of_k, SelN.of_t] at hZ'
      omega
    exact rootPrgR_wireBound (plan nq) (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2)
      ((k + 1) / 2) (ScRt nq (k + 1)) (gX q hl k) (selNumR q (concWork nq) k)
      (selNumR_val q hl k) fmR (callP (SelN.of q k) cG).val (2 ^ Z) hgB hwb
  have c1 : (rootGenR S.rt fmR cG (selNumR S.q S.nW S.k)).cost ≤
      (S.rt.Lr + S.rt.Lc + 27) * cB Z + (callP S cG).cost + rtCost S.rt Z (27 * cB Z) cf :=
    rootGenR_cost_le S.rt fmR cG _ hZ hg hf
  have c2 := Prg.legalPC_cost_le _ hwbd
  have n1 := rootPrgR_nGates_le S.rt (selNumR S.q S.nW S.k) fmR (callP S cG).val
  have s1 := rootPrgR_size_le S.rt (selNumR S.q S.nW S.k) fmR (callP S cG).val
  rw [← selAmpR_root] at n1 s1
  have n2 := Nat.mul_le_mul_right (3 * cB Z + 8) n1
  have c3 := Gen.Amp.ampR_cost_le_rk (ρ := LRule) (Z := Z) S.q S.nW S.k S.t
    (Prg.legalPC (rootGenR S.rt fmR cG (selNumR S.q S.nW S.k)).val).val hZ'
  have hc : (selAmpR S fmR cG).cost = (rootGenR S.rt fmR cG (selNumR S.q S.nW S.k)).cost +
      ((Prg.legalPC (rootGenR S.rt fmR cG (selNumR S.q S.nW S.k)).val).cost +
        (Gen.Amp.ampR S.q S.nW S.k S.t pure
          (Prg.legalPC (rootGenR S.rt fmR cG (selNumR S.q S.nW S.k)).val).val).cost) := rfl
  rw [hc]
  generalize (rootGenR S.rt fmR cG (selNumR S.q S.nW S.k)).cost = A at *
  generalize (Prg.legalPC (rootGenR S.rt fmR cG (selNumR S.q S.nW S.k)).val).cost = B at *
  generalize (Gen.Amp.ampR S.q S.nW S.k S.t pure
    (Prg.legalPC (rootGenR S.rt fmR cG (selNumR S.q S.nW S.k)).val).val).cost = C at *
  generalize Prg.nGates (rootGenR S.rt fmR cG (selNumR S.q S.nW S.k)).val * (3 * cB Z + 8) =
    D at *
  generalize Prg.size CRule.sem (rootGenR S.rt fmR cG (selNumR S.q S.nW S.k)).val = E at *
  omega


/-- **A simple bound for the cost of the generator of the description of the returned circuit**
(`selAmpR_cost_le` with `rtCost_le` and `rtLen_le`): the description of the root call, its
legalisation, `300 (2^{L_r} + 1)(2^{L_c} + 1)(w + 1)² (Z + 1)(28 cB Z + c_f + 1)` for the root and
the amplified word. -/
theorem selAmpR_cost_le' {Z cf : ℕ} (S : SelN) (hS : S = SelN.of q k)
    (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen) (hZ : S.rt.sz < 2 ^ Z)
    (hZ' : S.q + 2 * S.nW + 3 * S.k + S.t + 16 < 2 ^ Z)
    (hf : ∀ a b i j, a < 2 ^ S.rt.Lr → b < 2 ^ S.rt.Lc → i < S.rt.w → j < S.rt.w →
      (fmR a b i j).cost ≤ cf)
    (hwb : Prg.WireBound (2 ^ Z) (callP S cG).val) :
    (selAmpR S fmR cG).cost ≤ (callP S cG).cost +
      (Prg.nGates (callP S cG).val + Prg.size CRule.sem (callP S cG).val + 1) * (3 * cB Z + 8) +
      300 * ((2 ^ S.rt.Lr + 1) * (2 ^ S.rt.Lc + 1) * (S.rt.w + 1) ^ 2) *
        ((Z + 1) * (28 * cB Z + cf + 1)) +
      200 * (2 ^ S.k * (S.k + 1) + S.nW + S.k + 5) * (cB Z + 1) := by
  have h0 := selAmpR_cost_le q hl k S hS fmR cG hZ hZ' hf hwb
  obtain ⟨hLr, hLc, -⟩ := lt_of_sz S.rt hZ
  have h1 := rtCost_le S.rt (Z := Z) (cg := 27 * cB Z) (cf := cf) hLr hLc
  have h2 := rtLen_le S.rt
  have eQ : (Z + 1) * (cB Z + 27 * cB Z + cf + 1) = (Z + 1) * (28 * cB Z + cf + 1) := by ring
  rw [eQ] at h1
  have hcB : 4 ≤ cB Z := by
    unfold cB
    have : 1 ≤ (2 * Z + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  set P := (2 ^ S.rt.Lr + 1) * (2 ^ S.rt.Lc + 1) * (S.rt.w + 1) ^ 2 with hPdef
  set Q := (Z + 1) * (28 * cB Z + cf + 1) with hQdef
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hQ0 : 28 * cB Z ≤ Q := by
    rw [hQdef]
    nlinarith
  have hQ1 : 3 * cB Z + 8 ≤ Q := by omega
  have hQ2 : (S.rt.Lr + S.rt.Lc + 27) * cB Z ≤ Q := by
    rw [hQdef]
    nlinarith
  have f1 : (S.rt.Lr + S.rt.Lc + 27) * cB Z ≤ P * Q := le_trans hQ2 (Nat.le_mul_of_pos_left Q hP1)
  have f4 : rtLen S.rt * (3 * cB Z + 8) ≤ 16 * P * Q := Nat.mul_le_mul h2 hQ1
  have f5 : rtLen S.rt + 4 ≤ 20 * P * Q := by
    have a1 : 16 * P ≤ 16 * P * Q := Nat.le_mul_of_pos_right _ (by omega)
    have a2 : 4 * 1 ≤ 4 * (P * Q) := Nat.mul_le_mul_left 4 (Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by omega) (by omega)))
    have e : 20 * P * Q = 16 * P * Q + 4 * (P * Q) := by ring
    omega
  have g1 : Prg.size CRule.sem (callP S cG).val ≤
      Prg.size CRule.sem (callP S cG).val * (3 * cB Z + 8) := Nat.le_mul_of_pos_right _ (by omega)
  have e1 := Nat.add_mul (Prg.nGates (callP S cG).val) (rtLen S.rt) (3 * cB Z + 8)
  have e2 : (Prg.nGates (callP S cG).val + Prg.size CRule.sem (callP S cG).val + 1) *
      (3 * cB Z + 8) = Prg.nGates (callP S cG).val * (3 * cB Z + 8) +
        Prg.size CRule.sem (callP S cG).val * (3 * cB Z + 8) + (3 * cB Z + 8) := by ring
  have e3 : 300 * P * Q = 200 * P * Q + 16 * P * Q + 20 * P * Q + P * Q + 63 * (P * Q) := by
    ring
  rw [e1] at h0
  rw [e2, e3]
  clear_value P Q
  generalize (selAmpR S fmR cG).cost = C at *
  generalize (callP S cG).cost = CP at *
  generalize rtCost S.rt Z (27 * cB Z) cf = R at *
  generalize Prg.nGates (callP S cG).val * (3 * cB Z + 8) = NG at *
  generalize rtLen S.rt * (3 * cB Z + 8) = RL at *
  generalize Prg.size CRule.sem (callP S cG).val * (3 * cB Z + 8) = SX at *
  generalize Prg.size CRule.sem (callP S cG).val = SZ at *
  generalize rtLen S.rt = LEN at *
  generalize (S.rt.Lr + S.rt.Lc + 27) * cB Z = O at *
  generalize 200 * (2 ^ S.k * (S.k + 1) + S.nW + S.k + 5) * (cB Z + 1) = AMP at *
  generalize 200 * P * Q = A1 at *
  generalize 16 * P * Q = A2 at *
  generalize 20 * P * Q = A3 at *
  generalize P * Q = A4 at *
  omega

end CostMain

end Root

end Gen

end Graded
