import GradedSynthesis.Gen.GenX
import GradedSynthesis.Gen.RootCost
import GradedSynthesis.Gen.PrgLegalSize

/-!
# The root layer of the emitted description: bounds from the call generator (Theorem 2.2)

The description `Root.selAmpR S fmR cG` runs the call generator `cG` on the numbering `placedR`
of the root call's wires (`Root.callP`), which is bounded only on the ranks of these wires
(`Root.placedSel_lt`, `Root.placedSel_cost_le`). With the bounds of the call generator on these
ranks (`CallRec.CostLED`, `SizeLED`, `ShapeOKD`):

* `callP_cost_le`, `callP_size_le`, `callP_shape`: the description of the root call;
* `nGates_le_size`: the gate count of a description is at most its size;
* **`selAmpR_cost_le_gen`**, **`selAmpR_size_le_gen`**, **`selAmpR_work_le_gen`**: the cost of the
  emission of the returned description, its size, and the work of the controller on it.
-/

set_option synthInstance.maxSize 65536
set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

open Exec Graded.Level Graded.Level.RtSel Graded.Level.Pub Graded.Round Graded.Algo

namespace Root

/-- The gate count of a description is at most its size. -/
lemma nGates_le_size {ρ : Type} (S : RuleSem ρ ℕ) : ∀ d : Prg ρ ℕ, Prg.nGates d ≤ Prg.size S d
  | .gates l => by simp [Prg.nGates, Prg.size]
  | .feed _ _ _ => by simp [Prg.nGates, Prg.size]
  | .seq a b => by
    have := nGates_le_size S a
    have := nGates_le_size S b
    simp only [Prg.nGates, Prg.size]
    omega
  | .rep n a => by
    have := nGates_le_size S a
    simp only [Prg.nGates, Prg.size]
    omega

section CallP

variable (q : ℕ) (hl : 4095 ≤ Fintype.card (Fin q)) (k : ℕ)

local notation "nq" => Fintype.card (Fin q)

/-- The wires of the root call of the selection circuit. -/
local notation "CWq" => Plan.CW (plan nq) (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2)
  ((k + 1) / 2) 0 (ScRt nq (k + 1))

include hl

/-- **The cost of the description of the root call** from the cost of the call generator on the
ranks of the root call's wires. -/
theorem callP_cost_le {Z : ℕ} (hZ : (SelN.of q k).rt.sz < 2 ^ Z)
    (hZ' : q + 2 * concWork nq + 3 * k + Fintype.card (TWRt nq (k + 1)) + 16 < 2 ^ Z)
    {cG : CallRec.NGen} {A n : ℕ} (hG : CallRec.CostLED Z (Rk.card CWq) cG A n) :
    (callP (SelN.of q k) cG).cost ≤ A + n * (33 * cB Z) :=
  hG _ _ (fun r hr => lt_of_lt_of_le (placedSel_lt q hl k hr) (by omega))
    (fun r hr => placedSel_cost_le q hl k hZ hZ' hr)

/-- **The size of the description of the root call.** -/
theorem callP_size_le {Z : ℕ}
    (hZ' : q + 2 * concWork nq + 3 * k + Fintype.card (TWRt nq (k + 1)) + 16 < 2 ^ Z)
    {cG : CallRec.NGen} {Sz : ℕ} (hG : CallRec.SizeLED Z (Rk.card CWq) cG Sz) :
    Prg.size CRule.sem (callP (SelN.of q k) cG).val ≤ Sz :=
  hG _ (fun r hr => lt_of_lt_of_le (placedSel_lt q hl k hr) (by omega))

/-- **The shape of the description of the root call.** -/
theorem callP_shape {Z : ℕ}
    (hZ' : q + 2 * concWork nq + 3 * k + Fintype.card (TWRt nq (k + 1)) + 16 < 2 ^ Z)
    {cG : CallRec.NGen} (hG : CallRec.ShapeOKD Z (Rk.card CWq) cG) :
    Prg.RepFree (callP (SelN.of q k) cG).val ∧ Prg.WireBound (2 ^ Z) (callP (SelN.of q k) cG).val :=
  hG _ (fun r hr => lt_of_lt_of_le (placedSel_lt q hl k hr) (by omega))

/-- **The cost of the emission of the returned description**, from the bounds of the call
generator on the ranks of the root call's wires: `A + n · 33 cB Z` for the root call, the
gates and the size of its description, the root and the amplified word. -/
theorem selAmpR_cost_le_gen {Z cf : ℕ} (hZ : (SelN.of q k).rt.sz < 2 ^ Z)
    (hZ' : q + 2 * concWork nq + 3 * k + Fintype.card (TWRt nq (k + 1)) + 16 < 2 ^ Z)
    (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hf : ∀ a b i j, a < 2 ^ (SelN.of q k).rt.Lr → b < 2 ^ (SelN.of q k).rt.Lc →
      i < (SelN.of q k).rt.w → j < (SelN.of q k).rt.w → (fmR a b i j).cost ≤ cf)
    {cG : CallRec.NGen} {A n Sz : ℕ} (hG : CallRec.CostLED Z (Rk.card CWq) cG A n)
    (hS : CallRec.SizeLED Z (Rk.card CWq) cG Sz) (hSh : CallRec.ShapeOKD Z (Rk.card CWq) cG) :
    (selAmpR (SelN.of q k) fmR cG).cost ≤ A + n * (33 * cB Z) +
      (Sz + Sz + 1) * (3 * cB Z + 8) +
      300 * ((2 ^ (SelN.of q k).rt.Lr + 1) * (2 ^ (SelN.of q k).rt.Lc + 1) *
        ((SelN.of q k).rt.w + 1) ^ 2) * ((Z + 1) * (28 * cB Z + cf + 1)) +
      200 * (2 ^ k * (k + 1) + concWork nq + k + 5) * (cB Z + 1) := by
  have hwb := (callP_shape q hl k hZ' hSh).2
  have h0 := selAmpR_cost_le' q hl k (SelN.of q k) rfl fmR cG hZ hZ' hf hwb
  have h1 := callP_cost_le q hl k hZ hZ' hG
  have h2 := callP_size_le q hl k hZ' hS
  have h3 := (nGates_le_size CRule.sem (callP (SelN.of q k) cG).val).trans h2
  simp only [SelN.of_nW, SelN.of_k] at h0
  have h4 : (Prg.nGates (callP (SelN.of q k) cG).val +
      Prg.size CRule.sem (callP (SelN.of q k) cG).val + 1) * (3 * cB Z + 8) ≤
      (Sz + Sz + 1) * (3 * cB Z + 8) := Nat.mul_le_mul_right _ (by omega)
  exact h0.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h1 h4) _) _)

end CallP

/-- **The size of the returned description** from the size of the description of the root
call. -/
theorem selAmpR_size_le_gen (S : SelN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen)
    {Sz : ℕ} (hS : Prg.size CRule.sem (callP S cG).val ≤ Sz) :
    Prg.size LRule.sem (selAmpR S fmR cG).val ≤
      9 * (Sz + rtLen S.rt + 4) + 228 * 2 ^ S.k + 8 * (S.nW + S.k) + 45 :=
  (selAmpR_size_le S fmR cG).trans (by omega)

/-- **The work of the controller on the returned description** from the size of the description
of the root call, when it has no repetition node: every operation of the controller costs at most
`wc`, or the bound of the corrections. -/
theorem selAmpR_work_le_gen (wc : ℕ) (S : SelN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (cG : CallRec.NGen) {Sz : ℕ} (hS : Prg.size CRule.sem (callP S cG).val ≤ Sz)
    (hR : Prg.RepFree (callP S cG).val) :
    Prg.work LRule.sem wc (selAmpR S fmR cG).val ≤
      3217 * ((3 + lExtra (Sz + rtLen S.rt + 4)) *
        (Sz * (3 * wc + CRule.cbound Sz + 1) + wc * rtLen S.rt + 4) + 1) +
      3217 * (wc * (76 * 2 ^ S.k + 4 * (S.nW + S.k) + 5) + 15) := by
  have h0 := selAmpR_work_le wc S fmR cG
  have h1 := Prg.work_le_size CRule.sem (fun _ _ h => cbound_mono' h) wc (callP S cG).val hR
  have h2 : Prg.size CRule.sem (callP S cG).val *
      (3 * wc + CRule.sem.bound (Prg.size CRule.sem (callP S cG).val) + 1) ≤
      Sz * (3 * wc + CRule.cbound Sz + 1) :=
    Nat.mul_le_mul hS (Nat.add_le_add_right (Nat.add_le_add_left (cbound_mono' hS) _) _)
  have h3 := lExtra_mono (show Prg.size CRule.sem (callP S cG).val + rtLen S.rt + 4 ≤
    Sz + rtLen S.rt + 4 by omega)
  refine h0.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _)) _)
  exact Nat.mul_le_mul (by omega) (by omega)

end Root

end Gen

end Graded
