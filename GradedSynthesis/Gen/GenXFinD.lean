import GradedSynthesis.Gen.GenXFinC

/-!
# The bounds of the emitted description are polynomial (Theorem 2.2)

The cost, size and work bounds `ECX`, `ESX`, `EWX` of the emitted description are explicit
expressions in the layout `d = 2^l`, the number `2^{k+1} ≤ 8p` of programs, the bit length
`ZF` and the per-label bounds of the invocations. They are polynomial in `N + p`
(`Algo.PolyNP`) when the per-label bounds are: **`ECX_poly`**, **`ESX_poly`**, **`EWX_poly`**.
The tactic `poly` decomposes an expression built by sums, products and powers into the basic
polynomial quantities (`Algo.PolyNP.add`, `.mul`, `.pow`, the constants and the atoms).
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

open Exec Graded.Level Graded.Level.Pub Graded.Depth Graded.Upper Graded.Round Graded.Algo

namespace GX

/-! ### Basic polynomial quantities -/

lemma poly_d : PolyNP fun N _ => 2 ^ Algo.X.lN N := PolyNP.two_pow_lN

lemma poly_e : PolyNP fun _ p => 2 ^ (kOf p + 1) := PolyNP.two_pow_L

lemma poly_e' : PolyNP fun _ p => 2 ^ kOf p :=
  PolyNP.mono poly_e fun _ _ _ _ => Nat.pow_le_pow_right (by norm_num) (by omega)

lemma poly_l : PolyNP fun N _ => Algo.X.lN N := PolyNP.lN

lemma poly_k : PolyNP fun _ p => kOf p :=
  PolyNP.mono PolyNP.kOf fun _ _ _ _ => by omega

lemma poly_kk : PolyNP fun N _ => kk (Algo.X.lN N) :=
  PolyNP.mono (PolyNP.add poly_l (PolyNP.const 1)) fun _ _ _ _ => kk_le _

lemma poly_Z : PolyNP ZF := ZF_poly

lemma poly_cBZ : PolyNP fun N p => cB (ZF N p) := PolyNP.cB ZF_poly

lemma poly_cBk : PolyNP fun _ p => cB (kOf p + 2) :=
  PolyNP.cB (PolyNP.add poly_k (PolyNP.const 2))

lemma poly_cAt : PolyNP fun N p => Plan.cAt (Algo.X.lN N) (ZF N p) := by
  unfold Plan.cAt
  exact PolyNP.mul (PolyNP.add (PolyNP.smul 7 poly_l) (PolyNP.const 20))
    (PolyNP.add (PolyNP.smul 2 poly_cBZ) (PolyNP.const 2))

lemma poly_concWork : PolyNP fun N _ => concWork (Algo.X.lN N) :=
  PolyNP.mono poly_d fun N _ _ _ => Crude.concWork_le (Algo.hlN N)

lemma poly_rtLen : PolyNP fun N p => Root.rtLen (SelX N p).rt :=
  PolyNP.mono (PolyNP.mul (PolyNP.mul (PolyNP.const (2 ^ 5 * Crude.C₀ ^ 2)) (PolyNP.pow poly_d 2))
    poly_e) fun N p _ _ => (Crude.selN_rtLen_le N p).trans (le_of_eq (by ring))

lemma poly_rtw : PolyNP fun N p => (SelX N p).rt.w :=
  PolyNP.mono (PolyNP.smul Crude.C₀ poly_d) fun N p _ _ => (Crude.selN_fields N p).2.2.2.2.2.1

lemma poly_rtLr : PolyNP fun N p => 2 ^ (SelX N p).rt.Lr :=
  PolyNP.mono poly_e fun N p _ _ => Nat.pow_le_pow_right (by norm_num)
    (by have := (Crude.selN_fields N p).2.2.2.2.1; unfold SelX; omega)

lemma poly_rtLc : PolyNP fun N p => 2 ^ (SelX N p).rt.Lc :=
  PolyNP.mono poly_e fun N p _ _ => Nat.pow_le_pow_right (by norm_num)
    (by have := (Crude.selN_fields N p).2.2.2.2.1; unfold SelX; omega)

/-- **Decomposition into the basic polynomial quantities.** -/
syntax "poly" : tactic

macro_rules
  | `(tactic| poly) => `(tactic| first
    | ((with_reducible apply PolyNP.add) <;> poly)
    | ((with_reducible apply PolyNP.mul) <;> poly)
    | ((with_reducible apply PolyNP.pow) <;> poly)
    | with_reducible exact PolyNP.const _
    | with_reducible exact poly_d | with_reducible exact poly_e | with_reducible exact poly_e'
    | with_reducible exact poly_l | with_reducible exact poly_k | with_reducible exact poly_kk
    | with_reducible exact poly_Z | with_reducible exact poly_cBZ | with_reducible exact poly_cBk
    | with_reducible exact poly_cAt | with_reducible exact poly_concWork
    | with_reducible exact poly_rtLen | with_reducible exact poly_rtw
    | with_reducible exact poly_rtLr | with_reducible exact poly_rtLc
    | with_reducible assumption)

/-! ### The bounds -/

lemma poly_Groot : PolyNP fun N p => Groot N p := by unfold Groot; poly

lemma poly_Bch : PolyNP fun N p => Bch N p := by unfold Bch Dsc.childB Dsc.kidB; poly

lemma poly_GFmax : PolyNP fun N p => GFmax N p := by
  unfold GFmax
  exact PolyNP.add poly_Groot (PolyNP.mul (PolyNP.add poly_l (PolyNP.const 2)) poly_Bch)

lemma poly_wX : PolyNP fun N _ => wX N := by unfold wX; poly

lemma poly_KX : PolyNP fun N _ => KX N := by unfold KX; poly

lemma poly_bmX : PolyNP fun N _ => bmX N := by unfold bmX; poly

lemma poly_Bann : PolyNP fun N p => Bann N p := by
  unfold Bann Dsc.nodeB Dsc.entB Dsc.ent1B Dsc.bankB Dsc.supB Dsc.kidB
  poly

lemma poly_cfX : PolyNP fun N p => cfX N p := by
  have := poly_Groot
  unfold cfX Dsc.bankB Dsc.supDB
  poly

section Q

variable {QAi Qni QSi cr : ℕ → ℕ → ℕ} (hA : PolyNP QAi) (hn : PolyNP Qni) (hS : PolyNP QSi)
  (hr : PolyNP cr)

include hA in
lemma poly_QAX : PolyNP fun N p => QAX N p (QAi N p) := by
  have := poly_GFmax
  have := poly_wX
  have := poly_KX
  have := poly_bmX
  unfold QAX QAleaf
  poly

include hn in
lemma poly_QnX : PolyNP fun N p => QnX N p (Qni N p) := by
  have := poly_wX
  have := poly_KX
  have := poly_bmX
  unfold QnX QnLeaf
  poly

include hS in
lemma poly_QSX : PolyNP fun N p => QSX N p (QSi N p) := by
  have := poly_wX
  have := poly_KX
  have := poly_bmX
  unfold QSX QSleaf
  poly

include hS in
lemma poly_SzX : PolyNP fun N p => SzX N p (QSi N p) := by
  have := poly_QSX hS
  unfold SzX
  poly

include hn in
lemma poly_ncX : PolyNP fun N p => ncX N p (Qni N p) := by
  have := poly_QnX hn
  unfold ncX
  poly

include hA hn hr in
lemma poly_AcX : PolyNP fun N p => AcX N p (QAi N p) (Qni N p) (cr N p) := by
  have := poly_QAX hA
  have := poly_ncX hn
  unfold AcX
  poly

include hA hn hS hr in
/-- **The cost bound of the emitted description is polynomial.** -/
theorem ECX_poly : PolyNP fun N p => ECX N p (QAi N p) (Qni N p) (QSi N p) (cr N p) := by
  have := poly_Bann
  have := poly_AcX hA hn hr
  have := poly_ncX hn
  have := poly_SzX hS
  have := poly_cfX
  unfold ECX
  poly

include hS in
/-- **The size bound of the emitted description is polynomial.** -/
theorem ESX_poly : PolyNP fun N p => ESX N p (QSi N p) := by
  have := poly_SzX hS
  unfold ESX
  poly

include hS in
/-- **The work bound of the controller is polynomial** for a polynomial cost `wc` per gate. -/
theorem EWX_poly {wc : ℕ → ℕ → ℕ} (hw : PolyNP wc) :
    PolyNP fun N p => EWX (wc N p) N p (QSi N p) := by
  have hSz := poly_SzX hS
  have hL : PolyNP fun N p => Root.lExtra (SzX N p (QSi N p) + Root.rtLen (SelX N p).rt + 4) := by
    unfold Root.lExtra
    have h1 : PolyNP fun N p => SzX N p (QSi N p) + Root.rtLen (SelX N p).rt + 4 := by poly
    have h2 := PolyNP.cB h1
    poly
  have hc : PolyNP fun N p => CRule.cbound (SzX N p (QSi N p)) :=
    PolyNP.mono (PolyNP.smul (2 ^ 16) (PolyNP.pow (PolyNP.add hSz (PolyNP.const 1)) 7))
      fun N p _ _ => PrgLeaf.cbound_le_pow _
  unfold EWX
  poly

end Q

end GX

end Gen

end Graded
