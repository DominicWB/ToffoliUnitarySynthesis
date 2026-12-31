import GradedSynthesis.Algo.Implemented
import GradedSynthesis.Gen.GenXFinF
import GradedSynthesis.Gen.InvFit
import GradedSynthesis.Gen.InvLayPre
import GradedSynthesis.Gen.InvLayNumSz

/-!
# Theorem 2.2 for the implemented compiler

The emission generator of the implemented compiler (`Algo.X.implX`) needs, for every invocation,
counted rank functions of the invocation's wires. Here they are built from the public data alone:

* **`rkIX N h Lr Lc Li`**: every rank function first computes the sizes of the invocation's wires
  by the counted computation `Gen.IL.iwnC` from the public data `Gen.GX.pubX N` and the grid
  exponent `gEX N` computed by the setup (`Gen.Plan.leafParC`), then the rank of its argument by
  `Gen.IL.irkN` (`Gen.InvG.IRk.pre`).
* **`invHyp_X`**: these rank functions satisfy the hypotheses `Gen.GX.InvHyp` of the generator at
  explicit per-call charges `cRX`, `crX` and with explicit per-label bounds `QAiX`, `QniX`,
  `QSiX` of the descriptions of the invocations: correctness (`Gen.IL.irkN_OK`), the per-call
  costs (`Gen.IL.irkN_cost`, `Gen.IL.iwnC_cost_le'`), the operand bounds (`Gen.InvG.IFit_X`), the
  placement of the child calls (`Gen.IL.irkN_hcr_pre`) and the crude bounds of the fixed cost, the
  numbering evaluations and the size of an invocation's description (`Gen.InvG.invA_le`,
  `Gen.InvG.invN_le`, `Gen.InvG.sizeI_le` at `Gen.InvG.IBase_X`).
* The charges and bounds are polynomial in `N + p` (`poly_cRX`, `poly_crX`, `poly_QAiX`, …).
* For `N ≥ 2`, `p ≥ 1` and a dyadic matrix `M` within `2^{−p−6}` of some unitary,
  `implX_spec` gives the `ImplSpec` guarantees for `implX rkIX` with controller charge
  `wcX` (Theorem 2.2). After `r` trials the Las Vegas procedure fails with probability
  at most `2^{−r}`. Its expected bit cost, including setup, failed trials, restarts
  and emission, is at most `C (N + p + |M| + 2)^k`. The same bound holds for each
  returned description's size and the controller cost on each record. The description
  expands to the amplified selection circuit with all three bounds of Eqs. (5)–(7)
  at `ℓ = p` and full-output error at most `2^{−p}` for every compatible unitary.
* On the same promised inputs (`N ≥ 2`, `p ≥ 1` and `M` within `2^{−p−6}` of a unitary),
  `implX_specNP` gives `ImplSpecNP`. The returned size and controller cost on every
  record are bounded by `C (N + p + 2)^k` independently of input bit length.
  The expected construction cost can still depend on bit length.
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace Algo

namespace X

open Exec Round Depth Prog Upper Gen Level Level.Pub

/-! ### The rank functions -/

/-- **The rank functions of the invocations**: the counted sizes of the invocation's wires from
the public data and the grid exponent, then the counted rank of the wire. -/
noncomputable def rkIX (N h Lr Lc Li : ℕ) : Gen.InvG.IRk :=
  Gen.InvG.IRk.pre (Gen.IL.iwnC (Gen.GX.pubX N) (gEX N) (lN N) h Lr Lc Li) Gen.IL.irkN

/-- The counted sizes are the sizes of the invocation's wires. -/
lemma iwnX_val (N h Lr Lc Li : ℕ) :
    (Gen.IL.iwnC (Gen.GX.pubX N) (gEX N) (lN N) h Lr Lc Li).val =
      Gen.IL.IWN.of (plan (lN N)) h Lr Lc Li
        (ScX (plan (lN N)) h Lr Lc (Lch (plan (lN N)) h Li)) := by
  rw [gEX_eq]
  exact Gen.IL.iwnC_val (hlN N) h Lr Lc Li

/-! ### The charges -/

/-- The charge of the counted sizes of one invocation. -/
noncomputable def cIWX (N p : ℕ) : ℕ :=
  (kk (lN N) + 1) * (7 * Gen.Plan.cAt (lN N) (Gen.GX.ZF N p) +
      (110 * kk (lN N) + 150) * Gen.Plan.U (lN N) (Gen.GX.ZF N p)) +
    (Gen.Plan.cAt (lN N) (Gen.GX.ZF N p) + 30 * Gen.Plan.U (lN N) (Gen.GX.ZF N p))

/-- The per-call charge of the rank functions. -/
noncomputable def cRX (N p : ℕ) : ℕ :=
  cIWX N p + (4 * Gen.GX.ZF N p + 142) * cB (Gen.GX.ZF N p)

/-- The charge of the placement of one child call. -/
noncomputable def crX (N p : ℕ) : ℕ :=
  16 * cB (Gen.GX.ZF N p) + ((4 * Gen.GX.ZF N p + 97) * cB (Gen.GX.ZF N p) +
    3 * cB (Gen.GX.ZF N p)) + Gen.Plan.cAt (lN N) (Gen.GX.ZF N p) +
    ((4 * Gen.GX.ZF N p + 97) * cB (Gen.GX.ZF N p) + (26 * cB (Gen.GX.ZF N p) +
      19 * cB (Gen.GX.ZF N p))) + 2 * cIWX N p

/-- The per-label bound of the fixed cost of an invocation's description. -/
noncomputable def QAiX (N p : ℕ) : ℕ :=
  3300000 * (Gen.InvG.BX N p + 1) ^ 7 * (cRX N p + Gen.Plan.cAt (lN N) (Gen.GX.ZF N p) +
    Gen.GX.cTXB N p + Gen.GX.cQXB N p + cB (Gen.GX.ZF N p) + 1)

/-- The per-label bound of the numbering evaluations of an invocation's description. -/
noncomputable def QniX (N p : ℕ) : ℕ :=
  6600000 * (Gen.InvG.BX N p + 1) ^ 7 * (Gen.Plan.cAt (lN N) (Gen.GX.ZF N p) +
    Gen.GX.cTXB N p + Gen.GX.cQXB N p + cB (Gen.GX.ZF N p) + 1)

/-- The per-label bound of the size of an invocation's description. -/
noncomputable def QSiX (N p : ℕ) : ℕ := 7000 * (Gen.InvG.BX N p + 1) ^ 6

/-! ### The bounds -/

/-- The bit lengths of the sizes of the invocations fit the word size `ZF N p`. -/
lemma zIW_le_ZF (N p : ℕ) {Li : ℕ} (hLi : Li ≤ lN N + 1) :
    Gen.IL.zIW (lN N) (Gen.GX.LrX p + Gen.GX.LcX p + Li + lN N + 1) ≤ Gen.GX.ZF N p := by
  have hs := size_CWroot_le
  have hL : Gen.GX.LrX p + Gen.GX.LcX p = kOf p + 1 := by
    unfold Gen.GX.LrX Gen.GX.LcX; omega
  unfold Gen.IL.zIW Gen.GX.ZF Gen.Crude.ZX
  omega

/-- The counted sizes of an invocation cost at most `cIWX`. -/
lemma iwnX_cost_le (N p : ℕ) {h Li : ℕ} (hh : h ≤ kk (lN N)) (hLi : Li ≤ lN N + 1) :
    (Gen.IL.iwnC (Gen.GX.pubX N) (gEX N) (lN N) h (Gen.GX.LrX p) (Gen.GX.LcX p) Li).cost ≤
      cIWX N p := by
  rw [gEX_eq]
  have H := Gen.IL.iwnC_cost_le' (hlN N : 4095 ≤ lN N) (Gen.GX.Zpl_le_ZF N p) hh
    (Gen.GX.LrX p) (Gen.GX.LcX p) Li (zIW_le_ZF N p hLi)
  refine H.trans ?_
  unfold cIWX
  have h1 : 110 * h + 150 ≤ 110 * kk (lN N) + 150 := by omega
  have h2 : (110 * h + 150) * Gen.Plan.U (lN N) (Gen.GX.ZF N p) ≤
      (110 * kk (lN N) + 150) * Gen.Plan.U (lN N) (Gen.GX.ZF N p) :=
    Nat.mul_le_mul_right _ h1
  have h3 : (h + 1) * (7 * Gen.Plan.cAt (lN N) (Gen.GX.ZF N p) +
      (110 * h + 150) * Gen.Plan.U (lN N) (Gen.GX.ZF N p)) ≤
      (kk (lN N) + 1) * (7 * Gen.Plan.cAt (lN N) (Gen.GX.ZF N p) +
      (110 * kk (lN N) + 150) * Gen.Plan.U (lN N) (Gen.GX.ZF N p)) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact Nat.add_le_add_right h3 _

/-- The sizes of an invocation lie below `2^{ZF N p}`. -/
lemma iwnX_sz_lt (N p : ℕ) {h Li : ℕ} (hh : h ≤ kk (lN N)) (hLi : Li ≤ lN N + 1) :
    (Gen.IL.iwnC (Gen.GX.pubX N) (gEX N) (lN N) h (Gen.GX.LrX p) (Gen.GX.LcX p) Li).val.sz <
      2 ^ Gen.GX.ZF N p := by
  rw [iwnX_val]
  have h1 := zIW_le_ZF N p hLi
  exact Gen.IL.iwn_sz_lt (hlN N : 4095 ≤ lN N) hh (Gen.GX.LrX p) (Gen.GX.LcX p) Li
    (by unfold Gen.IL.zIW at h1 ⊢; simp only [lN] at h1 ⊢; omega)

/-- **The rank functions of the implemented compiler satisfy the hypotheses of the generator.** -/
theorem invHyp_X (N p : ℕ) (_hN : 2 ≤ N) (_hp : 1 ≤ p) :
    Gen.GX.InvHyp N p (rkIX N) (cRX N p) (crX N p) (QAiX N p) (QniX N p) (QSiX N p) := by
  have hl : 4095 ≤ lN N := hlN N
  have hLrc : Gen.GX.LrX p + Gen.GX.LcX p = kOf p + 1 := by
    unfold Gen.GX.LrX Gen.GX.LcX; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh Lr Lc Li
    exact Gen.InvG.IRk.pre_ok (plan (lN N)) hl h hh Lr Lc Li _ _ Gen.IL.irkN
      (Gen.IL.irkN_OK (plan (lN N)) h Lr Lc Li _ hl hh _ (iwnX_val N h Lr Lc Li))
  · intro h Li hh hLi
    have hc := iwnX_val N h (Gen.GX.LrX p) (Gen.GX.LcX p) Li
    have hP := iwnX_sz_lt N p hh hLi
    have H := Gen.InvG.IRk.pre_cost (plan (lN N)) h (Gen.GX.LrX p) (Gen.GX.LcX p) Li _
      (Gen.IL.iwnC (Gen.GX.pubX N) (gEX N) (lN N) h (Gen.GX.LrX p) (Gen.GX.LcX p) Li)
      Gen.IL.irkN (Gen.IL.irkN_cost (plan (lN N)) h (Gen.GX.LrX p) (Gen.GX.LcX p) Li _ hl hh _
        hc hP)
    refine Gen.InvG.IRk.Cost.mono (plan (lN N)) h (Gen.GX.LrX p) (Gen.GX.LcX p) Li _ H ?_
    have := iwnX_cost_le N p hh hLi
    unfold cRX
    omega
  · intro h Li hh hLi
    exact Gen.InvG.IFit_X hh hLi hLrc
  · intro h Li hh hLi i d x hx
    have hT : h ≤ (plan (lN N)).top := by rw [Gen.Plan.top_eq_kk hl]; exact hh
    have hc := iwnX_val N h (Gen.GX.LrX p) (Gen.GX.LcX p) Li
    have hP := iwnX_sz_lt N p hh hLi
    have H := Gen.IL.irkN_hcr_pre (plan (lN N)) h (Gen.GX.LrX p) (Gen.GX.LcX p) Li _ hl hh hT
      (Gen.IL.iwnC (Gen.GX.pubX N) (gEX N) (lN N) h (Gen.GX.LrX p) (Gen.GX.LcX p) Li) hc hP
      (Gen.GX.plIX_OK N h hT) (fun j _ => Gen.GX.plIX_eIn_cost N p h hh j)
      (Gen.GX.DW_Lch_lt N p hh hLi) i d x hx
    refine H.trans ?_
    have := iwnX_cost_le N p hh hLi
    unfold crX
    omega
  · intro h L hh hL
    have hB := Gen.InvG.IBase_X (N := N) (p := p) hh hL hLrc
    have H := Gen.InvG.invA_le _ (Gen.GX.ZF N p) (cRX N p) (Gen.Plan.cAt (lN N) (Gen.GX.ZF N p))
      (Gen.GX.cTX (lN N) (Gen.GX.GF N p) (Gen.Plan.cAt (lN N) (Gen.GX.ZF N p)) (Gen.GX.ZF N p) h L)
      (Gen.GX.cQX (lN N) (Gen.GX.GF N p) (Gen.Plan.cAt (lN N) (Gen.GX.ZF N p)) (Gen.GX.ZF N p) h
        (Gen.GX.LrX p) (Gen.GX.LcX p) L) _ hB
    have hT := Gen.GX.cTX_le N p (h := h) hL
    have hQ := Gen.GX.cQX_le N p hh hL
    unfold Gen.GX.AIX
    refine H.trans ?_
    unfold QAiX
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
    omega
  · intro h L hh hL
    have hB := Gen.InvG.IBase_X (N := N) (p := p) hh hL hLrc
    have H := Gen.InvG.invN_le _ (Gen.GX.ZF N p) (Gen.Plan.cAt (lN N) (Gen.GX.ZF N p))
      (Gen.GX.cTX (lN N) (Gen.GX.GF N p) (Gen.Plan.cAt (lN N) (Gen.GX.ZF N p)) (Gen.GX.ZF N p) h L)
      (Gen.GX.cQX (lN N) (Gen.GX.GF N p) (Gen.Plan.cAt (lN N) (Gen.GX.ZF N p)) (Gen.GX.ZF N p) h
        (Gen.GX.LrX p) (Gen.GX.LcX p) L) _ hB
    have hT := Gen.GX.cTX_le N p (h := h) hL
    have hQ := Gen.GX.cQX_le N p hh hL
    unfold Gen.GX.nIX
    refine H.trans ?_
    unfold QniX
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
    omega
  · intro h L hh hL
    have hB := Gen.InvG.IBase_X (N := N) (p := p) hh hL hLrc
    exact Gen.InvG.sizeI_le _ (Gen.GX.ZF N p) _ hB

/-! ### The charges and bounds are polynomial -/

lemma poly_BX : PolyNP Gen.InvG.BX := by
  have := Gen.GX.poly_d
  have := Gen.GX.poly_e
  have := Gen.GX.poly_Z
  unfold Gen.InvG.BX Gen.Crude.XB
  poly

lemma poly_cIWX : PolyNP cIWX := by
  have := Gen.GX.poly_l
  have := Gen.GX.poly_kk
  have := Gen.GX.poly_Z
  have := Gen.GX.poly_cBZ
  have := Gen.GX.poly_cAt
  unfold cIWX Gen.Plan.U
  poly

lemma poly_cRX : PolyNP cRX := by
  have := poly_cIWX
  unfold cRX
  poly

lemma poly_crX : PolyNP crX := by
  have := poly_cIWX
  unfold crX
  poly

lemma poly_QAiX : PolyNP QAiX := by
  have := poly_BX
  have := poly_cRX
  have := Gen.GX.poly_cTXB
  have := Gen.GX.poly_cQXB
  unfold QAiX
  poly

lemma poly_QniX : PolyNP QniX := by
  have := poly_BX
  have := Gen.GX.poly_cTXB
  have := Gen.GX.poly_cQXB
  unfold QniX
  poly

lemma poly_QSiX : PolyNP QSiX := by
  have := poly_BX
  unfold QSiX
  poly

/-! ### Theorem 2.2 -/

/-- Theorem 2.2 for `implX rkIX`. Assume `N ≥ 2`, `p ≥ 1` and a dyadic matrix `M` within
`2^{−p−6}` of a unitary. After `r` trials failure has probability at most `2^{−r}`.
Expected bit cost (including setup, failed trials, restarts and emission), description size
and controller cost on every record are polynomial in `N + p + |M|`. Each returned
description expands to the amplified selection circuit with the bounds of Eqs. (5)–(7)
and error at most `2^{−p}` for every compatible unitary. -/
theorem implX_spec : ImplSpec (implX rkIX) wcX :=
  implX_spec_of rkIX invHyp_X poly_QAiX poly_QniX poly_QSiX poly_crX

/-- For `N ≥ 2`, `p ≥ 1` and a dyadic matrix `M` within `2^{−p−6}` of a unitary,
`ImplSpecNP` strengthens `implX_spec`. For every trial limit the size of each returned
description and the controller charge on every record are at most `C (N + p + 2)^k`,
uniformly over input bit lengths. Expected compilation cost may depend on bit length. -/
theorem implX_specNP : ImplSpecNP (implX rkIX) wcX :=
  implX_specNP_of rkIX invHyp_X poly_QAiX poly_QniX poly_QSiX poly_crX

end X

end Algo

end Graded
