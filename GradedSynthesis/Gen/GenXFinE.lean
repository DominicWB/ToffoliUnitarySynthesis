import GradedSynthesis.Gen.GenXFinD

/-!
# The table charges of the invocations of the implemented algorithm

The fixed cost of the description of an invocation (`AIX`) and its count of numbering
evaluations (`nIX`) are charged with the cost bound `cTX` of the seed tables of the two words and
the cost bound `cQX` of the correction table. This file bounds both uniformly in the height and
the inner label width of the invocation, by `cTXB N p` and `cQXB N p`, and shows that these bounds
are polynomial in `N + p` (`poly_cTXB`, `poly_cQXB`). It also records that the per-call cost bounds
of the counted rank functions of an invocation are monotone in the bound (`IRk.Cost.mono`).
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

open Exec Graded.Level Graded.Level.Pub Graded.Depth Graded.Upper Graded.Round Graded.Algo

namespace InvG

section Mono

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc]
  [Rk Scc]

/-- **The per-call cost bounds are monotone in the bound.** -/
theorem IRk.Cost.mono {R : IRk} {a b : ℕ} (hR : R.Cost P h Lr Lc Li Scc a) (hab : a ≤ b) :
    R.Cost P h Lr Lc Li Scc b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28⟩ := hR
  exact ⟨fun i => (h1 i).trans hab, h2.trans hab, fun i => (h3 i).trans hab,
    fun i => (h4 i).trans hab, fun i => (h5 i).trans hab, fun i => (h6 i).trans hab,
    fun i => (h7 i).trans hab, fun i => (h8 i).trans hab, fun i => (h9 i).trans hab,
    fun i => (h10 i).trans hab, fun i => (h11 i).trans hab, fun i => (h12 i).trans hab,
    fun i => (h13 i).trans hab, fun i => (h14 i).trans hab, h15.trans hab,
    fun i => (h16 i).trans hab, h17.trans hab, fun i => (h18 i).trans hab,
    fun i => (h19 i).trans hab, fun i => (h20 i).trans hab, fun i => (h21 i).trans hab,
    fun i => (h22 i).trans hab, fun i => (h23 i).trans hab, fun i => (h24 i).trans hab,
    fun i => (h25 i).trans hab, h26.trans hab, fun i => (h27 i).trans hab,
    fun i x => (h28 i x).trans hab⟩

end Mono

end InvG

namespace GX

/-! ### The seed tables -/

/-- A bound on the cost of the seed tables of the invocations, uniform in the height and the
inner label width. -/
noncomputable def cTXB (N p : ℕ) : ℕ :=
  GFmax N p + Plan.cAt (Algo.X.lN N) (ZF N p) + (3 * Algo.X.lN N + 7) * cB (ZF N p) + 1

lemma cTX_le (N p : ℕ) {h Li : ℕ} (hLi : Li ≤ Algo.X.lN N + 1) :
    cTX (Algo.X.lN N) (GF N p) (Plan.cAt (Algo.X.lN N) (ZF N p)) (ZF N p) h Li ≤ cTXB N p := by
  have hl : 4095 ≤ Algo.X.lN N := Algo.hlN N
  have h1 := GF_le N p (h + 1)
  have h2 := Crude.Lin_le hl (h + 1)
  have h3 : (Li + (plan (Algo.X.lN N)).Lin (h + 1) + 6) * cB (ZF N p) ≤
      (3 * Algo.X.lN N + 7) * cB (ZF N p) := Nat.mul_le_mul_right _ (by omega)
  unfold cTX cTXB
  omega

/-! ### The correction tables -/

lemma QIloopB_mono {Lr Lc Li m E cb Li' m' E' : ℕ} (h1 : Li ≤ Li') (h2 : m ≤ m') (h3 : E ≤ E') :
    Dsc.QIloopB Lr Lc Li m E cb ≤ Dsc.QIloopB Lr Lc Li' m' E' cb := by
  have e : 2 ^ Li ≤ 2 ^ Li' := Nat.pow_le_pow_right (by norm_num) h1
  unfold Dsc.QIloopB
  gcongr

lemma QItabB_mono {Lr Lc Li hc g m E c cb Li' hc' g' m' E' : ℕ} (h1 : Li ≤ Li') (h2 : hc ≤ hc')
    (h3 : g ≤ g') (h4 : m ≤ m') (h5 : E ≤ E') :
    Dsc.QItabB Lr Lc Li hc g m E c cb ≤ Dsc.QItabB Lr Lc Li' hc' g' m' E' c cb := by
  have e := QIloopB_mono (Lr := Lr) (Lc := Lc) (cb := cb) h1 h4 h5
  unfold Dsc.QItabB
  gcongr

/-- A bound on the cost of the correction tables of the invocations, uniform in the height and
the inner label width. -/
noncomputable def cQXB (N p : ℕ) : ℕ :=
  Dsc.QItabB (LrX p) (LcX p) (Algo.X.lN N + 1) (Algo.X.lN N + 9) (2 * Algo.X.lN N)
    (Crude.C₀ * 2 ^ Algo.X.lN N * (Crude.C₀ * 2 ^ Algo.X.lN N) +
      Crude.C₀ * 2 ^ Algo.X.lN N * (Crude.C₀ * 2 ^ Algo.X.lN N))
    (8 * cB (ZF N p) + Dsc.bankB (2 ^ Algo.X.lN N) (Crude.C₀ * 2 ^ Algo.X.lN N)
      ((2 ^ Algo.X.lN N) ^ 2) (Plan.cAt (Algo.X.lN N) (ZF N p))
      (Dsc.supDB (Plan.cAt (Algo.X.lN N) (ZF N p)) (GFmax N p) (cB (ZF N p))
        (2 ^ 10 * 2 ^ Algo.X.lN N) (Crude.C₀ * 2 ^ Algo.X.lN N)) (cB (ZF N p)))
    (Plan.cAt (Algo.X.lN N) (ZF N p)) (cB (ZF N p))

lemma cQX_le (N p : ℕ) {h Li : ℕ} (hh : h ≤ kk (Algo.X.lN N)) (hLi : Li ≤ Algo.X.lN N + 1) :
    cQX (Algo.X.lN N) (GF N p) (Plan.cAt (Algo.X.lN N) (ZF N p)) (ZF N p) h (LrX p) (LcX p) Li ≤
      cQXB N p := by
  have hl : 4095 ≤ Algo.X.lN N := Algo.hlN N
  have hw := Crude.wid_le hl (h := h) (by omega)
  have hRb := Crude.Rb_le hl hh
  have hm : ((plan (Algo.X.lN N)).sp h).Rb * (plan (Algo.X.lN N)).wid h +
      ((plan (Algo.X.lN N)).sp h).Rb * (plan (Algo.X.lN N)).wid h ≤
      Crude.C₀ * 2 ^ Algo.X.lN N * (Crude.C₀ * 2 ^ Algo.X.lN N) +
        Crude.C₀ * 2 ^ Algo.X.lN N * (Crude.C₀ * 2 ^ Algo.X.lN N) := by
    have := Nat.mul_le_mul hRb hw
    omega
  have hE : Dsc.bankB ((plan (Algo.X.lN N)).sp h).M
      (Supply.nEv ((plan (Algo.X.lN N)).sp h).q (Hn (Algo.X.lN N) h))
      ((plan (Algo.X.lN N)).sp h).q (Plan.cAt (Algo.X.lN N) (ZF N p))
      (Dsc.supDB (Plan.cAt (Algo.X.lN N) (ZF N p)) (GF N p (h + 1)) (cB (ZF N p))
        (Hn (Algo.X.lN N) h) ((plan (Algo.X.lN N)).wid h)) (cB (ZF N p)) ≤
      Dsc.bankB (2 ^ Algo.X.lN N) (Crude.C₀ * 2 ^ Algo.X.lN N) ((2 ^ Algo.X.lN N) ^ 2)
        (Plan.cAt (Algo.X.lN N) (ZF N p))
        (Dsc.supDB (Plan.cAt (Algo.X.lN N) (ZF N p)) (GFmax N p) (cB (ZF N p))
          (2 ^ 10 * 2 ^ Algo.X.lN N) (Crude.C₀ * 2 ^ Algo.X.lN N)) (cB (ZF N p)) :=
    bankB_mono (Crude.M_le hl h) (Crude.nEv_le hl hh) (Crude.q_le hl h)
      (supDB_mono (GF_le N p (h + 1)) (Crude.Hn_le hl h) hw)
  unfold cQX cQXB
  exact QItabB_mono hLi (Level.hcL_le hl h) (Crude.gI_le hl h) hm (by omega)

/-! ### The bounds are polynomial -/

lemma poly_LrX : PolyNP fun _ p => LrX p :=
  PolyNP.mono (PolyNP.add poly_k (PolyNP.const 1)) fun _ _ _ _ => by unfold LrX; omega

lemma poly_LcX : PolyNP fun _ p => LcX p :=
  PolyNP.mono (PolyNP.add poly_k (PolyNP.const 1)) fun _ _ _ _ => by unfold LcX; omega

lemma poly_two_pow_LrX : PolyNP fun _ p => 2 ^ LrX p :=
  PolyNP.mono poly_e fun _ _ _ _ => Nat.pow_le_pow_right (by norm_num) (by unfold LrX; omega)

lemma poly_two_pow_LcX : PolyNP fun _ p => 2 ^ LcX p :=
  PolyNP.mono poly_e fun _ _ _ _ => Nat.pow_le_pow_right (by norm_num) (by unfold LcX; omega)

lemma poly_d1 : PolyNP fun N _ => 2 ^ (Algo.X.lN N + 1) :=
  PolyNP.mono (PolyNP.smul 2 poly_d) fun _ _ _ _ => le_of_eq (by rw [pow_succ]; ring)

lemma poly_cTXB : PolyNP cTXB := by
  have := poly_GFmax
  unfold cTXB
  poly

lemma poly_cQXB : PolyNP cQXB := by
  have := poly_GFmax
  have := poly_LrX
  have := poly_LcX
  have := poly_two_pow_LrX
  have := poly_two_pow_LcX
  have := poly_d1
  unfold cQXB Dsc.QItabB Dsc.QIloopB Dsc.bankB Dsc.supDB
  poly

end GX

end Gen

end Graded
