import GradedSynthesis.Gen.InvLayNumSz

/-!
# The counted numbers of an invocation (Theorem 2.2)

The generator of the description of an invocation at height `h + 1` (`InvG.invR`,
`Gen/InvMain.lean`) takes the numbers `InvG.ISz.of (plan l) h Lr Lc Li Scc` of the invocation
as a parameter, with the scratch `Scc = ScX (plan l) h Lr Lc (Lch (plan l) h Li)` of the child
calls (Section 8). They are computed here by counted operations from the public data of the
recursion computed once (`Plan.planSetupC l`) and the grid exponent `gridExp l` (Eq. (132)):

* **`iszC`**: the sizes of the wires of the invocation (`iwnC`, `Gen/InvLayNum.lean`), their
  offsets (`offC`), the inner label bits `Lin (h + 1)`, `Lin h`, the router levels `rt.k` of the
  supply, the data bits of the basis words and the sizes of the colour wires (`CWgN`);
* `isz_card_RoV`, `isz_card_RoC`, `isz_nWN`: the read-only region of the colour circuits has
  `nRoV` wires, that of the child calls `nRoV + 1`, the signal wires of the node are `nWN`;
* **`iszC_val`**: the value is `InvG.ISz.of (plan l) h Lr Lc Li (ScX …)`;
* **`iszC_cost_le`**: for `h ≤ k`, `Z ≥ Zpl` and `Z ≥ zIW l (Lr + Lc + Li + l + 1)` the cost is at
  most `(h + 1) (7 cAt l Z + (110 h + 150) U l Z) + 3 cAt l Z + 60 U l Z`.
-/

namespace Graded

namespace Gen

namespace IL

open Exec Graded.Level Graded.Level.Pub Graded.Round Graded.Prog Graded.Supply Graded.Bank

/-- **The counted numbers of an invocation** at height `h + 1` with label widths `Lr`, `Lc`,
`Li` (`InvG.ISz.of`): the sizes of its wires (`iwnC`) and their offsets (`offC`), the inner label
bits of the invocation and of its children, the router levels of the supply (read in the public
data `D`), the data bits of the basis words (`bBC`), the sizes of the colour wires (`CWgN`, with
the read-only region `nRoV` of the colour circuits) and the rank count `nRoV + 1` of the read-only
region of the child calls. -/
def iszC (D : Plan.PubData) (gE l h Lr Lc Li : ℕ) : Cnt InvG.ISz := do
  let N ← iwnC D gE l h Lr Lc Li
  let O ← offC N
  let Lin0 ← Plan.LinAtC D h
  let rk ← Plan.rkAtC D h
  let Lin1 ← addN N.pl.g N.pl.k
  let u ← addN N.pl.hc N.pl.jc
  let β ← bBC D l h
  let l1 ← addN l 1
  let t ← mulC 2 l1
  let n2 ← mulC 2 N.pl.hc
  let nRc ← addN O.nRoV 1
  pure ⟨Lr, Lc, Li, Lin1, Lin0, N.pl.hc, N.pl.jc, N.pl.nCW, O.nWN, u, β, t, N.pl.nrS, N.pl.M,
    N.pl.q, N.pl.nb, N.pl.w, N.pl.Rb, rk, N.pl.g, N.pl.k,
    ⟨O.nRoV, N.pl.hc, N.pl.jc, N.pl.nCW, N.pl.nCD, N.nSc, N.pl.nb, N.pl.w, 23, n2, O.nWN⟩, nRc⟩

section Cards

variable {l : ℕ} (P : Level.Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Rk Scc]

/-- The read-only region of the colour circuits of an invocation (Section 8) has `nRoV` wires. -/
lemma isz_card_RoV :
    Rk.card (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) =
      (IWO.ofN (IWN.of P h Lr Lc Li Scc)).nRoV := by
  show Lr + (Lc + (Li + P.Lin (h + 1))) + ((2 ^ Lr + (2 ^ Lc + 2 ^ Lr * 2 ^ (Lch P h Li))) +
    (2 ^ Lc * P.kr h + (P.kr h + 1))) = _
  show _ = Lr + (Lc + (Li + (P.gI h + P.kI h))) + (2 ^ Lr + 2 ^ Lc) +
    2 ^ Lr * 2 ^ (Li + (P.gI h + P.kI h) + 1) + 2 ^ Lc * (P.wid h + P.wid h + 1) +
    (P.wid h + P.wid h + 1) + 1
  have e1 : P.Lin (h + 1) = P.gI h + P.kI h := rfl
  have e2 : P.kr h = P.wid h + P.wid h + 1 := rfl
  have e3 : Lch P h Li = Li + (P.gI h + P.kI h) + 1 := rfl
  rw [e1, e2, e3]
  omega

/-- The read-only region of the child calls of an invocation has `nRoV + 1` wires. -/
lemma isz_card_RoC :
    Rk.card (RoC Lr Lc (Lch P h Li) (P.kr h)) = (IWO.ofN (IWN.of P h Lr Lc Li Scc)).nRoV + 1 := by
  rw [← isz_card_RoV P h Lr Lc Li Scc]
  show Lr + (Lc + (Li + P.Lin (h + 1) + 1)) + _ = Lr + (Lc + (Li + P.Lin (h + 1))) + _ + 1
  omega

/-- The signal wires of the node of an invocation are `nWN`. -/
lemma isz_nWN : (IWO.ofN (IWN.of P h Lr Lc Li Scc)).nWN =
    Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)) := by
  have e := nWg_eq (l := l) h
  show 3 + ((hcL l h + jcL l h) + Rk.card (CWt l h)) = _
  rw [show Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)) =
    2 + (1 + ((hcL l h + jcL l h) + Rk.card (CWt l h))) from e]
  omega

end Cards

/-- **The counted numbers of an invocation are `InvG.ISz.of (plan l) h Lr Lc Li (ScX …)`**
(`l ≥ 4095`, every height), on the public data computed by `Plan.planSetupC l` and the grid
exponent `gridExp l`. -/
theorem iszC_val {l : ℕ} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) :
    (iszC (Plan.planSetupC l).val (gridExp l) l h Lr Lc Li).val =
      InvG.ISz.of (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li)) := by
  obtain ⟨-, -, -, hLin, -, -, -, -, hrk⟩ := Plan.planNum_val hl h
  simp only [iszC, val_bind, val_pure, iwnC_val hl, offC_val, hLin, hrk, addN_val, mulC_val,
    bBC_val hl]
  rw [isz_nWN (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li)),
    ← isz_card_RoC (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li)),
    ← isz_card_RoV (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li))]
  have eu : (PlN.of (plan l) h).hc + (PlN.of (plan l) h).jc = uB l h := hc_add_jc hl h
  simp only [IWN.of]
  rw [eu]
  rfl

/-- The arithmetic of the cost bound of `iszC`. -/
private lemma isz_arith {a o r1 r2 n1 n2 b n3 n4 n5 n6 X cA U cb W : ℕ}
    (ha : a ≤ X + (cA + 30 * U)) (ho : o ≤ W) (hr1 : r1 ≤ cA) (hr2 : r2 ≤ cA) (hn1 : n1 ≤ cb)
    (hn2 : n2 ≤ cb) (hb : b ≤ 18 * U) (hn3 : n3 ≤ cb) (hn4 : n4 ≤ cb) (hn5 : n5 ≤ cb)
    (hn6 : n6 ≤ cb) (hW : W + 6 * cb ≤ 11 * U) :
    a + (o + (r1 + (r2 + (n1 + (n2 + (b + (n3 + (n4 + (n5 + (n6 + 0)))))))))) ≤
      X + (3 * cA + 60 * U) := by
  linarith

/-- The offsets and six operations are within `11 U l Z`. -/
private lemma offC_U' {l Z : ℕ} (hl : 4095 ≤ l) :
    (4 * Z + 97) * cB Z + 6 * cB Z ≤ 11 * Plan.U l Z := by
  unfold Plan.U
  have h2 : 4 * Z + 103 ≤ 11 * ((l + 1) ^ 5 + Z) := by
    have : 4095 ≤ (l + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (l + 1))
    omega
  calc (4 * Z + 97) * cB Z + 6 * cB Z = (4 * Z + 103) * cB Z := by ring
    _ ≤ (11 * ((l + 1) ^ 5 + Z)) * cB Z := Nat.mul_le_mul_right _ h2
    _ = 11 * (((l + 1) ^ 5 + Z) * cB Z) := by ring

/-- **The cost of the numbers of an invocation** at height `h + 1 ≤ k + 1`: at most
`(h + 1) (7 cAt l Z + (110 h + 150) U l Z) + 3 cAt l Z + 60 U l Z` when `Z ≥ Zpl` and
`Z ≥ zIW l (Lr + Lc + Li + l + 1)` (the hypotheses of `iwnC_cost_le'`). -/
theorem iszC_cost_le {l Z : ℕ} (hl : 4095 ≤ l)
    (hZ : Plan.Zpl Level.Pub.sc.q Level.Pub.sharpK l ≤ Z) {h : ℕ} (hh : h ≤ Depth.kk l)
    (Lr Lc Li : ℕ) (hX : zIW l (Lr + Lc + Li + l + 1) ≤ Z) :
    (iszC (Plan.planSetupC l).val (gridExp l) l h Lr Lc Li).cost ≤
      (h + 1) * (7 * Plan.cAt l Z + (110 * h + 150) * Plan.U l Z) +
        (3 * Plan.cAt l Z + 60 * Plan.U l Z) := by
  have hT : h ≤ (plan l).top := by rw [Plan.top_eq_kk hl]; exact hh
  obtain ⟨-, -, -, cLin, -, -, -, -, crk⟩ := Plan.planNum_cost hl hZ hT
  obtain ⟨-, -, -, vLin, -, -, -, -, vrk⟩ := Plan.planNum_val hl h
  simp only [iszC, cost_bind, cost_pure, iwnC_val hl, offC_val, vLin, vrk, addN_val, addN_cost,
    mulC_val, mulC_cost, bBC_val hl]
  have c1 := iwnC_cost_le' hl hZ hh Lr Lc Li hX
  have hsz := iwn_sz_lt hl hh Lr Lc Li (Z := Z) (by unfold zIW at hX ⊢; omega)
  have c2 := offC_cost_le hsz
  obtain ⟨hgk, -⟩ := lab_lt_of_sz hsz
  have hc : (IWN.of (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li))).pl.hc ≤
      l + 9 := hcL_le hl h
  have hj : (IWN.of (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li))).pl.jc ≤ l :=
    jcL_le hl h
  have n1 : cN (IWN.of (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li))).pl.g
      (IWN.of (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li))).pl.k ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have n2 : cN (IWN.of (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li))).pl.hc
      (IWN.of (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li))).pl.jc ≤ cB Z :=
    cN_le_cB (Plan.Zpl_lt hl hZ (by omega)) (Plan.Zpl_lt hl hZ (by omega))
  have c3 := bBC_cost_le hl hZ h hh
  have n3 : cN l 1 ≤ cB Z := cN_le_cB (Plan.Zpl_lt hl hZ (by omega)) (Plan.Zpl_lt hl hZ (by omega))
  have n4 : cN 2 (l + 1) ≤ cB Z :=
    cN_le_cB (Plan.Zpl_lt hl hZ (by omega)) (Plan.Zpl_lt hl hZ (by omega))
  have n5 : cN 2 (IWN.of (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li))).pl.hc ≤
      cB Z := cN_le_cB (Plan.Zpl_lt hl hZ (by omega)) (Plan.Zpl_lt hl hZ (by omega))
  have hcard := (szFacts hsz).1
  have hR := (le_thr (IWN.of (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li)))).2
  have n6 : cN (IWO.ofN (IWN.of (plan l) h Lr Lc Li
      (ScX (plan l) h Lr Lc (Lch (plan l) h Li)))).nRoV 1 ≤ cB Z :=
    cN_le_cB (by omega) (Plan.Zpl_lt hl hZ (by omega))
  exact isz_arith c1 c2 cLin crk n1 n2 c3 n3 n4 n5 n6 (offC_U' hl)

end IL

end Gen

end Graded
