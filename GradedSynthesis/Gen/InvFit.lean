import GradedSynthesis.Gen.InvBound
import GradedSynthesis.Gen.GenXFinA

/-!
# The size conditions of the invocations of the emitted description (Theorem 2.2)

The description of an invocation (Section 7) is charged per operation on numbers below `2^Z`
under the size conditions `IFit S Z`, and its size and cost are bounded crudely under one bound
`IBase S Z B` of its numbers (`sizeI_le`, `invA_le`, `invN_le`). Both hold for the invocations of
the emitted description: at the layout `l = lN N` (`d = 2^l`), for the label width
`L = kOf p + 1` with `L_r + L_c = L`, internal labels `L_i ≤ l + 1`, heights `h ≤ k` and the
explicit scratch of the child calls.

* `XAt S V`: every number of an invocation is at most a small multiple of `V` (the scratch of the
  child calls at most `2^{10} V²`); `at_reg`, …, `at_q4`: then every number of a size condition
  is at most `2^{56} V⁴`; `XLin S Z`: the linear size conditions;
* **`IFit_of_at`**: `IFit S Z` from `XAt S V`, `2^{56} V⁴ < 2^Z` and `XLin S Z`;
  **`IBase_of_at`**: `IBase S Z B` from `XAt S V`, `2^{14} V ≤ B` and `Z ≤ B`;
* `XAt_of`, `XLin_of`: these bounds for `V = C₀² d⁶ 2^L`, from the crude bounds of the plan
  (`Gen/Crude.lean`, `Gen/CrudeW.lean`, `Gen/CrudeZ.lean`), and for `Z ≥ 4 ZX l L`;
* **`IFit_X`**: the size conditions hold for the bit length `ZF N p` (as `2^{56} V⁴ = XB⁴`);
  **`IBase_X`**: `IBase` holds for `ZF N p` with the bound `BX N p = XB⁴ + ZF N p`.
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace InvG

open Exec Graded.Level Graded.Level.Pub Graded.Round Graded.Depth Graded.Prog Graded.Supply
  Graded.Bank

/-- **Crude bounds of the numbers of an invocation** by one number `V`, up to small constants:
the numbers that enter the size conditions `IFit` and the crude bound `IBase`. -/
structure XAt (S : ISz) (V : ℕ) : Prop where
  two : 2 ≤ V
  Lr : S.Lr ≤ V
  Lc : S.Lc ≤ V
  Li : S.Li ≤ V
  Lin1 : S.Lin1 ≤ V
  M : S.M ≤ V
  q : S.q ≤ V
  nb : S.nb ≤ 2
  w : S.w ≤ V
  Rb : S.Rb ≤ V
  rk : S.rk ≤ V
  g : S.g ≤ V
  k : S.k ≤ V
  hc : S.hc ≤ V
  jc : S.jc ≤ V
  nCW : S.nCW ≤ V
  nw : S.nw ≤ V
  rS : S.rS ≤ V
  t : S.t + 1 ≤ V
  uβ : S.u + S.β + 1 ≤ V
  pLr : 2 ^ S.Lr ≤ V
  pLc : 2 ^ S.Lc ≤ V
  pLi : 2 ^ S.Li ≤ 2 * V
  pLab : 2 ^ (S.Li + S.Lin1 + 1) ≤ 4 * V
  pLin1 : 2 ^ S.Lin1 ≤ V
  phc : 2 ^ S.hc ≤ 512 * V
  pg : 2 ^ S.g ≤ V
  pk : 2 ^ S.k ≤ V
  prk : 2 ^ S.rk ≤ V
  pW : 2 ^ (2 * (S.u + S.β)) ≤ V
  nEv : Supply.nEv S.q (S.nb * 2 ^ S.hc) ≤ V
  anc : BatchW.ancN S.rk S.Rb ≤ 10 * V
  nRo : S.cw.nRo ≤ 16 * V
  ch : S.cw.h ≤ V
  cj : S.cw.j ≤ V
  cCW : S.cw.nCW ≤ V
  nCD : S.cw.nCD ≤ V
  nSc : S.cw.nSc ≤ 1024 * (V * V)
  cnb : S.cw.nb ≤ 2
  wr : S.cw.wr ≤ V
  n1 : S.cw.n1 ≤ V
  n2 : S.cw.n2 ≤ V
  n3 : S.cw.n3 ≤ V

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `reg`. -/
theorem at_reg (S : ISz) (V : ℕ) (hA : XAt S V) :
    Gen.Supply.regCard (S.Lr + S.Lc + S.Li + S.M) S.q (S.nb * 2 ^ S.hc) S.w ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  simp only [Gen.Supply.regCard]
  refine le_trans (b :=
    V + V + V + V + (V * V + (V + (V + (V * V + (V * V + (2 * (512 * V) * (3 * (V + V)) + 2 * (512
      * V) * ((V * V + (V + V)) * (V + V))))))))) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `hw`. -/
theorem at_hw (S : ISz) (V : ℕ) (hA : XAt S V) :
    S.nb * 2 ^ S.hc + (S.w + S.w) + 3 ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  refine le_trans (b :=
    2 * (512 * V) + (V + V) + 3) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `ev`. -/
theorem at_ev (S : ISz) (V : ℕ) (hA : XAt S V) :
    S.q * S.q + (S.q + S.q) + S.nb * 2 ^ S.hc ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  refine le_trans (b :=
    V * V + (V + V) + 2 * (512 * V)) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `bk`. -/
theorem at_bk (S : ISz) (V : ℕ) (hA : XAt S V) :
    Level.USup.bkBound (S.Lr + S.Lc + S.Li + S.M) S.q (S.nb * 2 ^ S.hc) S.w + 2 * (4 * (Supply.nEv
      S.q (S.nb * 2 ^ S.hc) * S.w) + S.M + 2 * (S.Rb * S.w) + BatchW.ancN S.rk S.Rb + S.w) ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  simp only [Level.USup.bkBound]
  refine le_trans (b :=
    V + V + V + V + (V * V + (V + (V + (V * V + (V * V + (2 * (512 * V) * (3 * (V + V)) + 2 * (512
      * V) * ((V * V + (V + V)) * (V + V)))))))) + (2 * (512 * V) * (V * V + (V + V)) + 2 * (512 *
      V) + 4 * (V + V) + 3) + 2 * (4 * (V * V) + V + 2 * (V * V) + (10 * V) + V)) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `ev1`. -/
theorem at_ev1 (S : ISz) (V : ℕ) (hA : XAt S V) :
    Supply.nEv S.q (S.nb * 2 ^ S.hc) + 1 ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  refine le_trans (b :=
    V + 1) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `Rb`. -/
theorem at_Rb (S : ISz) (V : ℕ) (hA : XAt S V) :
    3 * S.Rb + 3 ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  refine le_trans (b :=
    3 * V + 3) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `G`. -/
theorem at_G (S : ISz) (V : ℕ) (hA : XAt S V) :
    2 ^ S.Lr * 2 ^ S.Li ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  refine le_trans (b :=
    V * (2 * V)) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `W`. -/
theorem at_W (S : ISz) (V : ℕ) (hA : XAt S V) :
    2 ^ S.Lc * (S.Rb * S.w + S.Rb * S.w + 1) ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  refine le_trans (b :=
    V * (V * V + V * V + 1)) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `T`. -/
theorem at_T (S : ISz) (V : ℕ) (hA : XAt S V) :
    S.nb * 2 ^ S.hc * (3 * (S.w + S.w)) ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  refine le_trans (b :=
    2 * (512 * V) * (3 * (V + V))) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `w6`. -/
theorem at_w6 (S : ISz) (V : ℕ) (hA : XAt S V) :
    3 * (S.w + S.w) ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  refine le_trans (b :=
    3 * (V + V)) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `Bs`. -/
theorem at_Bs (S : ISz) (V : ℕ) (hA : XAt S V) :
    S.nb + 2 ^ S.hc ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  refine le_trans (b :=
    2 + (512 * V)) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `labZ`. -/
theorem at_labZ (S : ISz) (V : ℕ) (hA : XAt S V) :
    S.Li + S.Lin1 + 1 ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  refine le_trans (b :=
    V + V + 1) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `labG`. -/
theorem at_labG (S : ISz) (V : ℕ) (hA : XAt S V) :
    2 ^ S.Lr * 2 ^ (S.Li + S.Lin1 + 1) ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  refine le_trans (b :=
    V * (4 * V)) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `cw`. -/
theorem at_cw (S : ISz) (V : ℕ) (hA : XAt S V) :
    S.cw.sz ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq]
  refine le_trans (b :=
    (16 * V) + 6 + (3 + (V + V + V) + (1 + (V + V + V))) + ((1024 * (V * V)) + (2 + 3 * (2 * (V +
      V)))) + (6 + V + (1 + V + (1 + V))) + 2 + (V + V) + 8) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `read`. -/
theorem at_read (S : ISz) (V : ℕ) (hA : XAt S V) :
    2 ^ S.Lc * S.rS ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  refine le_trans (b :=
    V * V) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `word`. -/
theorem at_word (S : ISz) (V : ℕ) (hA : XAt S V) :
    16 * (S.t + 1) * (S.t + 1) * (S.u + S.β + 1) ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  refine le_trans (b :=
    16 * V * V * V) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `node`. -/
theorem at_node (S : ISz) (V : ℕ) (hA : XAt S V) :
    2 * S.hc + S.jc + S.nCW + 10 ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  refine le_trans (b :=
    2 * V + V + V + 10) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `ts`. -/
theorem at_ts (S : ISz) (V : ℕ) (hA : XAt S V) :
    S.hc + S.nw + 2 ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  refine le_trans (b :=
    V + V + 2) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- A number of the size conditions `IFit` from the crude bounds `XAt`: `q4`. -/
theorem at_q4 (S : ISz) (V : ℕ) (hA : XAt S V) :
    S.hc + 6 + S.nw ≤
      2 ^ 56 * V ^ 4 := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  refine le_trans (b :=
    V + 6 + V) ?_ ?_
  · gcongr
  · have f0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    have f1 : V ≤ V ^ 4 := Nat.le_self_pow (by norm_num) V
    have f2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have f3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    ring_nf
    linarith

/-- **The linear size conditions of an invocation**: the label sizes, the colour bits and the
seed bits of the words against the bit length `Z`. -/
structure XLin (S : ISz) (Z : ℕ) : Prop where
  two : 2 ≤ Z
  g : S.g + 1 ≤ Z
  k : S.k + 1 ≤ Z
  rk : 2 * S.rk + 2 ≤ Z
  Lr : S.Lr + 1 ≤ Z
  Lc : S.Lc + 1 ≤ Z
  lab : S.Li + S.Lin1 + 1 + 1 ≤ Z
  hc : S.hc + 2 ≤ Z
  wordZ : S.u + S.β + (S.u + S.β) ≤ Z
  uβ : S.u + S.β ≠ 0

/-- **The size conditions of an invocation from crude bounds**: if the numbers of `S` are
bounded by `V` (`XAt S V`), `2^{56} V^4 < 2^Z` and the linear conditions hold, then every size
condition of `IFit S Z` holds. -/
theorem IFit_of_at (S : ISz) (Z V : ℕ) (hA : XAt S V) (hV : 2 ^ 56 * V ^ 4 < 2 ^ Z)
    (hL : XLin S Z) : IFit S Z := by
  have lt : ∀ x, x ≤ 2 ^ 56 * V ^ 4 → x < 2 ^ Z := fun x hx => lt_of_le_of_lt hx hV
  obtain ⟨two, g, k, rk, Lr, Lc, lab, hc, wordZ, uβ⟩ := hL
  exact ⟨⟨two, g, k, rk, Lr, Lc, show S.Li + 1 ≤ Z by omega, lt _ (at_reg S V hA),
    lt _ (at_hw S V hA), lt _ (at_ev S V hA), lt _ (at_bk S V hA), lt _ (at_ev1 S V hA),
    lt _ (at_Rb S V hA), lt _ (at_G S V hA), lt _ (at_W S V hA), lt _ (at_T S V hA),
    lt _ (at_w6 S V hA), lt _ (at_Bs S V hA)⟩, lt _ (at_labZ S V hA), lab,
    lt _ (at_labG S V hA), hc, lt _ (at_cw S V hA), lt _ (at_read S V hA), lt _ (at_word S V hA),
    wordZ, uβ, lt _ (at_node S V hA), lt _ (at_ts S V hA), lt _ (at_q4 S V hA)⟩

/-- **The crude bound `IBase` from crude bounds by `V`**: every number of `IBase` is at most
`2^{14} V` (`XAt S V`), and `Z` is a further summand. -/
theorem IBase_of_at (S : ISz) (Z V B : ℕ) (hA : XAt S V) (hB : 2 ^ 14 * V ≤ B) (hZ : Z ≤ B) :
    IBase S Z B := by
  obtain ⟨htwo, hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS,
    ht, huβ, hpLr, hpLc, hpLi, hpLab, hpLin1, hphc, hpg, hpk, hprk, hpW, hnEv, hanc, hnRo, hch,
    hcj, hcCW, hnCD, hnSc, hcnb, hwr, hn1, hn2, hn3⟩ := hA
  have hwn : S.cw.wn ≤ B := by
    simp only [CWgN.wn, CWgN.wq]
    omega
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, hwn, hZ, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ### The invocations of the emitted description -/

section Concrete

open Graded.Upper Crude

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- The routers of the supplies: `rk ≤ 2 C₀ + l` (from `rk 2^{rk} ≤ C₀² d`). -/
lemma rk_le_lin {h : ℕ} (hh : h ≤ kk l) : ((plan l).sp h).rt.k ≤ 2 * C₀ + l := by
  have h0 := rt_le hl hh
  refine Nat.le_of_not_lt fun hk => ?_
  have h1 : C₀ < 2 ^ C₀ := Nat.lt_two_pow_self
  have h2 : C₀ * C₀ < 2 ^ C₀ * 2 ^ C₀ := Nat.mul_self_lt_mul_self h1
  have h3 : 2 ^ (2 * C₀ + l) ≤ 2 ^ ((plan l).sp h).rt.k :=
    Nat.pow_le_pow_right (by norm_num) hk.le
  have h4 : 2 ^ ((plan l).sp h).rt.k ≤ ((plan l).sp h).rt.k * 2 ^ ((plan l).sp h).rt.k :=
    Nat.le_mul_of_pos_left _ (by omega)
  have e : 2 ^ (2 * C₀ + l) = 2 ^ C₀ * 2 ^ C₀ * 2 ^ l := by rw [two_mul, pow_add, pow_add]
  have h5 : C₀ * (C₀ * 2 ^ l) < 2 ^ C₀ * 2 ^ C₀ * 2 ^ l := by
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos l)
  omega

/-- **The linear size conditions of an invocation** of the plan at the layout `l`, with
`L_r + L_c = L` and `L_i ≤ l + 1`, for a bit length `Z ≥ 4 ZX l L`. -/
theorem XLin_of {h Li Lr Lc L Z : ℕ} (hh : h ≤ kk l) (hLi : Li ≤ l + 1) (hLrc : Lr + Lc = L)
    (hZ : 4 * ZX l L ≤ Z) (Scc : Type) [Rk Scc] :
    XLin (ISz.of (plan l) h Lr Lc Li Scc) Z := by
  have hZ' : 24 * l + 4 * L + 8 * C₀ + 100 ≤ Z := by unfold ZX at hZ; omega
  have hrk := rk_le_lin hl hh
  have hg := gI_le hl h
  have hk := kI_le hl h
  have hLin := Lin_le hl (h + 1)
  have hhc := Level.hcL_le hl h
  have hbal := Round.bal_conds hl (h := h) (by omega)
  exact ⟨by omega, (by omega : (plan l).gI h + 1 ≤ Z), (by omega : (plan l).kI h + 1 ≤ Z),
    (by omega : 2 * ((plan l).sp h).rt.k + 2 ≤ Z), (by omega : Lr + 1 ≤ Z),
    (by omega : Lc + 1 ≤ Z), (by omega : Li + (plan l).Lin (h + 1) + 1 + 1 ≤ Z),
    (by omega : hcL l h + 2 ≤ Z), (by omega : uB l h + bB l h + (uB l h + bB l h) ≤ Z),
    (by omega : uB l h + bB l h ≠ 0)⟩

/-- **Crude bounds of the numbers of an invocation** of the plan at the layout `l` with the
explicit scratch of its child calls, `L_r + L_c = L` and `L_i ≤ l + 1`: all at most a small
multiple of `V = C₀² d⁶ 2^L` (the scratch at most `2^{10} V²`). -/
theorem XAt_of {h Li Lr Lc L : ℕ} (hh : h ≤ kk l) (hLi : Li ≤ l + 1) (hLrc : Lr + Lc = L) :
    XAt (ISz.of (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li)))
      (C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L) := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := monoXB (l := l) L
  have hc2 : 0 < C₀ ^ 2 := pow_pos one_le_C₀ 2
  have hY : 2 ^ L ≤ C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos hc2 (pow_pos (Nat.two_pow_pos l) 6))
  have hD35 : (2 ^ l) ^ 3 ≤ (2 ^ l) ^ 5 := Nat.pow_le_pow_right (Nat.two_pow_pos l) (by norm_num)
  have hD15 : 2 ^ l ≤ (2 ^ l) ^ 5 := Nat.le_self_pow (by norm_num) _
  have hcc : C₀ ≤ C₀ ^ 2 := Nat.le_self_pow (by norm_num) _
  have hDY3 : (2 ^ l) ^ 3 * 2 ^ L ≤ C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L :=
    le_trans (Nat.mul_le_mul_right _ (hD35.trans (Nat.le_mul_of_pos_left _ hc2))) m8
  have hcDY : C₀ * 2 ^ l * 2 ^ L ≤ C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hcc hD15)) m8
  generalize C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L = V at m1 m2 m3 m4 m5 m6 m7 m8 m9 hY hDY3 hcDY ⊢
  have hLY : L < 2 ^ L := Nat.lt_two_pow_self
  have hd := lin_le_d hl
  have hsq := sq_le_d hl
  have hLin := Lin_le hl (h + 1)
  have hM := M_le hl h
  have hq := q_le hl h
  have hnb := nbOf_le h
  have hw := wid_le hl (h := h) (by omega)
  have hRb := Rb_le hl hh
  have hrt := rt_le hl hh
  have hkk : ((plan l).sp h).rt.k ≤ ((plan l).sp h).rt.k * 2 ^ ((plan l).sp h).rt.k :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hgI := gI_le hl h
  have hkI := kI_le hl h
  have hhc := Level.hcL_le hl h
  have hjc := Level.jcL_le hl h
  have hCX : Rk.card (CWt l h) + Rk.card (CDt l h) ≤ 2 ^ l := card_CXh_le hl (h := h) (by omega)
  have hnw : Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)) ≤ 32 * (l + 1) ^ 2 :=
    Level.nWg_le hl (h := h) (by omega)
  have hbal := Round.bal_conds hl (h := h) (by omega)
  have hrS : Level.rS l h ≤ 2 ^ l := by
    show (8 * Round.tW l + 1) * (2 * Round.tW l * (uB l h + bB l h)) ≤ 2 ^ l
    have h1 : (8 * Round.tW l + 1) * (2 * Round.tW l * (uB l h + bB l h)) ≤
        (17 * (l + 1)) * (4 * (l + 1) * (l + 1)) :=
      Nat.mul_le_mul (by unfold Round.tW; omega)
        (Nat.mul_le_mul (by unfold Round.tW; omega) (by omega))
    have h2 : (17 * (l + 1)) * (4 * (l + 1) * (l + 1)) = 68 * (l + 1) ^ 3 := by ring
    have h3 := cube_le_d hl
    omega
  have hpLr : 2 ^ Lr ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpLc : 2 ^ Lc ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpLi : 2 ^ Li ≤ 2 * 2 ^ l := by
    calc 2 ^ Li ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) hLi
      _ = 2 * 2 ^ l := by rw [pow_succ]; ring
  have hpLab : 2 ^ (Li + (plan l).Lin (h + 1) + 1) ≤ 4 * (2 ^ l) ^ 3 := by
    calc 2 ^ (Li + (plan l).Lin (h + 1) + 1) ≤ 2 ^ (l + l + l + 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 * (2 ^ l) ^ 3 := by ring
  have hpLin1 := two_pow_Lin_le hl (h + 1)
  have hphc := two_pow_hcL_le hl h
  have hpg := two_pow_gI_le hl h
  have hpk := two_pow_kI_le hl h
  have hprk : 2 ^ ((plan l).sp h).rt.k ≤ C₀ * (C₀ * 2 ^ l) := by
    rcases Nat.eq_zero_or_pos ((plan l).sp h).rt.k with h0 | h0
    · rw [h0, pow_zero]
      exact Nat.mul_pos one_le_C₀ (Nat.mul_pos one_le_C₀ (Nat.two_pow_pos l))
    · exact (Nat.le_mul_of_pos_left _ h0).trans hrt
  have hpW : 2 ^ (2 * (uB l h + bB l h)) ≤ (2 ^ l) ^ 2 := by
    rw [← pow_mul, mul_comm l 2]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnEv : Supply.nEv ((plan l).sp h).q (nbOf h * 2 ^ hcL l h) ≤ C₀ * 2 ^ l := nEv_le hl hh
  have hanc := ancN_le hl hh
  have hkr := kr_le hl (h := h) (by omega)
  have hnRo :
      Rk.card (RoV Lr Lc (Li + (plan l).Lin (h + 1)) (Lch (plan l) h Li) ((plan l).kr h)) ≤
        16 * V := by
    simp only [RoV, Lch, Rk.card_sum, Rk.card_prod, Rk.card_fun, Rk.card_bool, Rk.card_fin,
      Rk.card_unit]
    have a1 : 2 ^ Lr * 2 ^ (Li + (plan l).Lin (h + 1) + 1) ≤ 4 * V := by
      calc 2 ^ Lr * 2 ^ (Li + (plan l).Lin (h + 1) + 1) ≤ 2 ^ L * (4 * (2 ^ l) ^ 3) :=
            Nat.mul_le_mul hpLr hpLab
        _ = 4 * ((2 ^ l) ^ 3 * 2 ^ L) := by ring
        _ ≤ 4 * V := Nat.mul_le_mul_left _ hDY3
    have a2 : 2 ^ Lc * (plan l).kr h ≤ 3 * V := by
      calc 2 ^ Lc * (plan l).kr h ≤ 2 ^ L * (3 * (C₀ * 2 ^ l)) := Nat.mul_le_mul hpLc hkr
        _ = 3 * (C₀ * 2 ^ l * 2 ^ L) := by ring
        _ ≤ 3 * V := Nat.mul_le_mul_left _ hcDY
    omega
  have hnSc : Rk.card (ScX (plan l) h Lr Lc (Lch (plan l) h Li)) ≤ 1024 * (V * V) := by
    have h1 := card_ScX_le hl (h := h) (by omega) Lr Lc (Lch (plan l) h Li)
    have h2 : 2 ^ (Lr + Lc + Lch (plan l) h Li) =
        2 ^ L * 2 ^ (Li + (plan l).Lin (h + 1) + 1) := by
      rw [← pow_add, ← hLrc]
    calc Rk.card (ScX (plan l) h Lr Lc (Lch (plan l) h Li))
        ≤ 2 ^ 8 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ (Lr + Lc + Lch (plan l) h Li) := h1
      _ = 2 ^ 8 * (C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L) * 2 ^ (Li + (plan l).Lin (h + 1) + 1) := by
        rw [h2]; ring
      _ ≤ 2 ^ 8 * V * (4 * (2 ^ l) ^ 3) := by gcongr
      _ ≤ 2 ^ 8 * V * (4 * V) := by gcongr
      _ = 1024 * (V * V) := by ring
  exact
    { two := (by omega : 2 ≤ V)
      Lr := (by omega : Lr ≤ V)
      Lc := (by omega : Lc ≤ V)
      Li := (by omega : Li ≤ V)
      Lin1 := (by omega : (plan l).Lin (h + 1) ≤ V)
      M := (by omega : ((plan l).sp h).M ≤ V)
      q := (by omega : ((plan l).sp h).q ≤ V)
      nb := (by omega : nbOf h ≤ 2)
      w := (by omega : (plan l).wid h ≤ V)
      Rb := (by omega : ((plan l).sp h).Rb ≤ V)
      rk := (by omega : ((plan l).sp h).rt.k ≤ V)
      g := (by omega : (plan l).gI h ≤ V)
      k := (by omega : (plan l).kI h ≤ V)
      hc := (by omega : hcL l h ≤ V)
      jc := (by omega : jcL l h ≤ V)
      nCW := (by omega : Rk.card (CWt l h) ≤ V)
      nw := (by omega : Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)) ≤ V)
      rS := (by omega : Level.rS l h ≤ V)
      t := (by unfold Round.tW; omega : Round.tW l + 1 ≤ V)
      uβ := (by omega : uB l h + bB l h + 1 ≤ V)
      pLr := (by omega : 2 ^ Lr ≤ V)
      pLc := (by omega : 2 ^ Lc ≤ V)
      pLi := (by omega : 2 ^ Li ≤ 2 * V)
      pLab := (by omega : 2 ^ (Li + (plan l).Lin (h + 1) + 1) ≤ 4 * V)
      pLin1 := (by omega : 2 ^ (plan l).Lin (h + 1) ≤ V)
      phc := (by omega : 2 ^ hcL l h ≤ 512 * V)
      pg := (by omega : 2 ^ (plan l).gI h ≤ V)
      pk := (by omega : 2 ^ (plan l).kI h ≤ V)
      prk := (by omega : 2 ^ ((plan l).sp h).rt.k ≤ V)
      pW := (by omega : 2 ^ (2 * (uB l h + bB l h)) ≤ V)
      nEv := (by omega : Supply.nEv ((plan l).sp h).q (nbOf h * 2 ^ hcL l h) ≤ V)
      anc := (by omega : BatchW.ancN ((plan l).sp h).rt.k ((plan l).sp h).Rb ≤ 10 * V)
      nRo := hnRo
      ch := (by omega : hcL l h ≤ V)
      cj := (by omega : jcL l h ≤ V)
      cCW := (by omega : Rk.card (CWt l h) ≤ V)
      nCD := (by omega : Rk.card (CDt l h) ≤ V)
      nSc := hnSc
      cnb := (by omega : nbOf h ≤ 2)
      wr := (by omega : (plan l).wid h ≤ V)
      n1 := (by omega : 23 ≤ V)
      n2 := (by omega : 2 * hcL l h ≤ V)
      n3 := (by omega : Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)) ≤ V) }

end Concrete

/-- **The crude bound of the numbers of an invocation of the emitted description**:
`XB^4 + ZF` at the layout `lN N` and the label width `kOf p + 1`. -/
noncomputable def BX (N p : ℕ) : ℕ :=
  Crude.XB (Algo.X.lN N) (Upper.kOf p + 1) ^ 4 + GX.ZF N p

/-- **The size conditions of the invocations of the emitted description** (Theorem 2.2): at
the layout `l = lN N`, for every height `h ≤ k`, internal label `L_i ≤ l + 1` and external
label `L_r + L_c = kOf p + 1`, with the explicit scratch of the child calls, every size condition
holds for the bit length `ZF N p`. -/
theorem IFit_X {N p h Li Lr Lc : ℕ} (hh : h ≤ Depth.kk (Algo.X.lN N))
    (hLi : Li ≤ Algo.X.lN N + 1) (hLrc : Lr + Lc = Upper.kOf p + 1) :
    IFit (ISz.of (plan (Algo.X.lN N)) h Lr Lc Li
      (ScX (plan (Algo.X.lN N)) h Lr Lc (Lch (plan (Algo.X.lN N)) h Li))) (GX.ZF N p) := by
  have hl : 4095 ≤ Algo.X.lN N := Algo.hlN N
  refine IFit_of_at _ _ _ (XAt_of hl hh hLi hLrc) ?_ (XLin_of hl hh hLi hLrc ?_ _)
  · have h1 := GX.lt_ZF (N := N) (p := p)
      (x := Crude.XB (Algo.X.lN N) (Upper.kOf p + 1) ^ 4) le_rfl
    have e : Crude.XB (Algo.X.lN N) (Upper.kOf p + 1) ^ 4 = 2 ^ 56 *
        (Crude.C₀ ^ 2 * (2 ^ Algo.X.lN N) ^ 6 * 2 ^ (Upper.kOf p + 1)) ^ 4 := by
      unfold Crude.XB; ring
    rw [e] at h1
    exact h1
  · unfold GX.ZF
    omega

/-- **The crude bound of the invocations of the emitted description** (Theorem 2.2): under the
hypotheses of `IFit_X`, every number of `IBase` is at most `BX N p`. -/
theorem IBase_X {N p h Li Lr Lc : ℕ} (hh : h ≤ Depth.kk (Algo.X.lN N))
    (hLi : Li ≤ Algo.X.lN N + 1) (hLrc : Lr + Lc = Upper.kOf p + 1) :
    IBase (ISz.of (plan (Algo.X.lN N)) h Lr Lc Li
      (ScX (plan (Algo.X.lN N)) h Lr Lc (Lch (plan (Algo.X.lN N)) h Li))) (GX.ZF N p)
      (BX N p) := by
  have hl : 4095 ≤ Algo.X.lN N := Algo.hlN N
  refine IBase_of_at _ _ _ _ (XAt_of hl hh hLi hLrc) ?_ ?_
  · have e : Crude.XB (Algo.X.lN N) (Upper.kOf p + 1) =
        2 ^ 14 * (Crude.C₀ ^ 2 * (2 ^ Algo.X.lN N) ^ 6 * 2 ^ (Upper.kOf p + 1)) := rfl
    have h1 : Crude.XB (Algo.X.lN N) (Upper.kOf p + 1) ≤
        Crude.XB (Algo.X.lN N) (Upper.kOf p + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    unfold BX
    omega
  · unfold BX
    omega

end InvG

end Gen

end Graded
