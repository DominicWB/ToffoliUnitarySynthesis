import GradedSynthesis.Closures.BitMachine.Language.BitWhile
import GradedSynthesis.Closures.BitMachine.Language.Codecs
import GradedSynthesis.Closures.BitMachine.Select.BankChoice
import GradedSynthesis.Closures.BitMachine.Select.ExtRead
import GradedSynthesis.Closures.BitMachine.BankDet.DistGraphMath
import GradedSynthesis.Closures.BitMachine.BankDet.BinRouteCirc
import GradedSynthesis.Closures.BitMachine.BankDet.BenesMach
import GradedSynthesis.Closures.BitMachine.BankDet.BankConstruction
import GradedSynthesis.Closures.BitMachine.Compiler.PolyWalsh
import GradedSynthesis.Closures.BitMachine.Compiler.PolyWalshSel
import GradedSynthesis.Closures.BitMachine.Compiler.CircuitDesc
import GradedSynthesis.Closures.BitMachine.Compiler.CanonLayout

/-!
# Shared Constructive Selection Compiler Interface (`CompiledSelect`)

Defines the shared interface between the selection circuit emitter and the Theorem 2.2 Las Vegas
compiler on `CompileV3.finUnitC`:

* `PublicLevelData` and `PublicLevelData.Valid`: per-level irreducible polynomial masks
  `CompilerMath.minIrredMask` and a matching `some b` of type `Option (BankDet.PackedBank _ _)`
  at and above `U0_det`. Below it `CompiledSelect.spec` additionally requires `none`.
* `selWireIdx` (`selWireIdx_inr_concWork`, `selWireIdx_injective`): canonical linear wire index
  map on `(Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) ⊕ Fin t`.
* `pubVal` (`pubVal_inj`) and `selInputVal` (`selInputVal_inj`): injective `BitWhile.Val` codecs
  for the selection emitter input.
* Under the hypotheses of `Graded.CompileV3.CompiledSelect.spec`, one deterministic emitter returns a compact
  `CircuitDesc` meeting the bounds of Proposition 3.1(ii), Eqs. (42)–(43), for `2^L` programs with global modes and implementing
  `modeSelect (fun y => finUnitC (xs y))`.
-/

open Matrix
open Graded.BitWhile

namespace Graded.CompileV3

/-- Fields for selection at qubit count `q`. Under `PublicLevelData.Valid` the masks and banks satisfy
* `irredMasks h` (`h < kk q + 1`): irreducible mask `CompilerMath.minIrredMask (uB q h + bB q h)`;
* `banks j` (`j < kk q`): `some b` for `U0_det ≤ Depth.uu q j` matching `distBank (1/1000)` +
  valid Beneš switch settings + enable flags. Validity alone leaves lower levels free.
  The input to `CompiledSelect.spec` must have `none` at those levels. -/
structure PublicLevelData (q : ℕ) where
  irredMasks : (h : ℕ) → h < Depth.kk q + 1 → ℕ
  banks : (j : ℕ) → j < Depth.kk q → Option (BankDet.PackedBank (Prop21.Mgrp q j) (Prop21.hEv q j))

/-- Validity predicate for `PublicLevelData q` at `4095 ≤ q`. -/
def PublicLevelData.Valid {q : ℕ} (hq : 4095 ≤ q) (pub : PublicLevelData q) : Prop :=
  (∀ (h : ℕ) (hh : h < Depth.kk q + 1),
    pub.irredMasks h hh = CompilerMath.minIrredMask (Round.uB q h + Round.bB q h)) ∧
  (∀ (j : ℕ) (hj : j < Depth.kk q) (hu : U0_det ≤ Depth.uu q j),
    ∃ (b : BankDet.PackedBank (Prop21.Mgrp q j) (Prop21.hEv q j))
      (hh : Prop21.hEv q j ≤ 2 ^ b.k),
      pub.banks j hj = some b ∧
      b.R = (detScheduleBanks.bank hq j hj).Rb ∧
      b.k = (detScheduleBanks.bank hq j hj).rt.k ∧
      (∀ a e, (b.m a e).1.1 = ((detScheduleBanks.bank hq j hj).m a e).1.1 ∧
              (b.m a e).2.1 = ((detScheduleBanks.bank hq j hj).m a e).2.1) ∧
      (∀ a, ∃ σL : Equiv.Perm (Fin b.k → Bool),
        (∀ e, σL (BankDet.binSrc0 hh e) = BankDet.binPos b.k (b.m a e).1.1) ∧
        ∀ u : (Fin b.k → Bool) → Bool, Bank.runSw (b.swL a) (Bank.net b.k) u = u ∘ σL.symm) ∧
      (∀ a, ∃ σR : Equiv.Perm (Fin b.k → Bool),
        (∀ e, σR (BankDet.binSrc0 hh e) = BankDet.binPos b.k (b.m a e).2.1) ∧
        ∀ u : (Fin b.k → Bool) → Bool, Bank.runSw (b.swR a) (Bank.net b.k) u = u ∘ σR.symm) ∧
      (∀ a r, b.enL a r = decide (∃ e, (b.m a e).1 = r)) ∧
      (∀ a r, b.enR a r = decide (∃ e, (b.m a e).2 = r)))

/-- Linear wire index map for persistent and temporary wires:
`0..1` (`Fin 2`), `2..2+L-1` (`Fin L`), `2+L..2+L+q-1` (`Fin q`),
`2+L+q..2+L+q+concWork q - 1` (`Fin (Round.concWork q)`),
`2+L+q+concWork q .. 2+L+q+concWork q + t - 1` (`Fin t`).
Uses `concWorkC q` (which equals `Round.concWork q` via `concWorkC_eq`) so it is computable. -/
def selWireIdx (q L t : ℕ) :
    ((Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) ⊕ Fin t) → ℕ
  | .inl (.inl b) => b.1
  | .inl (.inr (.inl i)) => 2 + i.1
  | .inl (.inr (.inr (.inl j))) => 2 + L + j.1
  | .inl (.inr (.inr (.inr w))) => 2 + L + q + w.1
  | .inr s => 2 + L + q + concWorkC q + s.1

@[simp] lemma selWireIdx_inr_concWork (q L t : ℕ) (s : Fin t) :
    selWireIdx q L t (.inr s) = 2 + L + q + Round.concWork q + s.1 := by
  simp [selWireIdx, concWorkC_eq]

theorem selWireIdx_injective (q L t : ℕ) : Function.Injective (selWireIdx q L t) := by
  have hcw : concWorkC q = Round.concWork q := concWorkC_eq q
  rintro ((b₁ | (i₁ | (j₁ | w₁))) | s₁) ((b₂ | (i₂ | (j₂ | w₂))) | s₂) h <;>
    simp only [selWireIdx] at h
  all_goals first
    | (apply congrArg (fun x => Sum.inl (Sum.inl x)); exact Fin.ext (by omega))
    | (apply congrArg (fun x => Sum.inl (Sum.inr (Sum.inl x))); exact Fin.ext (by omega))
    | (apply congrArg (fun x => Sum.inl (Sum.inr (Sum.inr (Sum.inl x)))); exact Fin.ext (by omega))
    | (apply congrArg (fun x => Sum.inl (Sum.inr (Sum.inr (Sum.inr x)))); exact Fin.ext (by omega))
    | (apply congrArg Sum.inr; exact Fin.ext (by omega))
    | omega

/-- Encode an optional `PackedBank` as `0` (`none`) or `[1, bankVal b]` (`some b`). -/
def optBankVal {M h : ℕ} : Option (BankDet.PackedBank M h) → BitWhile.Val
  | none => valOfNat 0
  | some b => valOfPair (valOfNat 1) (BankDet.bankVal b)

theorem optBankVal_inj {M h : ℕ} : Function.Injective (optBankVal (M := M) (h := h)) := by
  rintro (_ | b₁) (_ | b₂) hEq
  · rfl
  · simp [optBankVal, valOfNat, valOfPair] at hEq
  · simp [optBankVal, valOfNat, valOfPair] at hEq
  · obtain ⟨_, hb⟩ := valOfPair_inj' hEq
    exact congrArg some (BankDet.bankVal_inj hb)

/-- Injective `BitWhile.Val` encoding of `PublicLevelData q`. -/
def pubVal {q : ℕ} (pub : PublicLevelData q) : BitWhile.Val :=
  valOfPair
    (valOfFinVec (fun h : Fin (Depth.kk q + 1) => valOfNat (pub.irredMasks h.1 h.2)) id)
    (valOfFinVec (fun j : Fin (Depth.kk q) => optBankVal (pub.banks j.1 j.2)) id)

theorem pubVal_inj {q : ℕ} : Function.Injective (pubVal (q := q)) := by
  rintro ⟨m₁, b₁⟩ ⟨m₂, b₂⟩ hEq
  obtain ⟨hm, hb⟩ := valOfPair_inj' hEq
  have hm_eq :
      (fun h : Fin (Depth.kk q + 1) => valOfNat (m₁ h.1 h.2)) =
      (fun h : Fin (Depth.kk q + 1) => valOfNat (m₂ h.1 h.2)) := by
    apply List.ofFn_injective
    have hm' := Val.arr.inj hm
    simp only [valOfFinVec, valOfList, List.map_ofFn] at hm'
    exact hm'
  have hb_eq :
      (fun j : Fin (Depth.kk q) => optBankVal (b₁ j.1 j.2)) =
      (fun j : Fin (Depth.kk q) => optBankVal (b₂ j.1 j.2)) := by
    apply List.ofFn_injective
    have hb' := Val.arr.inj hb
    simp only [valOfFinVec, valOfList, List.map_ofFn] at hb'
    exact hb'
  have hmFun : m₁ = m₂ := by
    funext h hh
    exact valOfNat_inj (congrFun hm_eq ⟨h, hh⟩)
  have hbFun : b₁ = b₂ := by
    funext j hj
    exact optBankVal_inj (congrFun hb_eq ⟨j, hj⟩)
  subst hmFun
  subst hbFun
  rfl

/-- Injective `BitWhile.Val` encoding of the selection emitter input `(q, L, xs, pub)`. -/
noncomputable def selInputVal (q L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) : BitWhile.Val :=
  valOfPair
    (valOfPair (valOfNat q) (valOfNat L))
    (valOfPair
      (valOfFinVec (valOfFDesc (Depth.kk q + 1)) (xs ∘ Prop21.bitsEquivFin L))
      (pubVal pub))

theorem selInputVal_inj (q L : ℕ) :
    Function.Injective
      (fun p : (Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) ×
          PublicLevelData q =>
        selInputVal q L p.1 p.2) := by
  rintro ⟨xs₁, pub₁⟩ ⟨xs₂, pub₂⟩ hEq
  obtain ⟨_, h2⟩ := valOfPair_inj' hEq
  obtain ⟨hxs, hpub⟩ := valOfPair_inj' h2
  have hxs' : xs₁ ∘ Prop21.bitsEquivFin L = xs₂ ∘ Prop21.bitsEquivFin L :=
    valOfFinVec_inj (valOfFDesc_inj (Depth.kk q + 1)) hxs
  have hxsFun : xs₁ = xs₂ := by
    funext y
    have hy := congrFun hxs' ((Prop21.bitsEquivFin L).symm y)
    simpa using hy
  exact Prod.ext hxsFun (pubVal_inj hpub)

/-- Constructive selection-circuit compiler interface for the canonical computable Walsh seed
family `polyWalshFamC` and `finUnitC`. One finite deterministic `BitWhile.DetProg` `emit`
quantified before `(q, L, xs, pub)` takes `q ≥ 4095`, valid public data and `none` below the cutoff.
It returns the encoded temporary count and a `CircuitDesc` satisfying `NoCrossDep` whose elementary circuit implements
`modeSelect (fun y => finUnitC (xs y))` and meets the bounds of Proposition 3.1(ii), Eqs. (42)–(43), for `2^L` programs with global modes. -/
structure CompiledSelect where
  emit : BitWhile.DetProg
  C_sel : ℝ
  one_le_C_sel : 1 ≤ C_sel
  k_emit : ℕ
  spec : ∀ (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q), pub.Valid hq →
    (∀ (j : ℕ) (hj : j < Depth.kk q), Depth.uu q j < U0_det → pub.banks j hj = none) →
    ∃ (t : ℕ) (D : CircuitDesc ((Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) ⊕ Fin t)),
      D.NoCrossDep ∧
      BitWhile.Runs emit (selInputVal q L xs pub)
        (valOfPair (valOfNat t) (descValOf (selWireIdx q L t) D))
        (polyBd k_emit (2 ^ q + 2 ^ L)) ∧
      D.circ.Elem ∧
      Implements D.circ (cleanEmb (Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) (Fin t))
        (modeSelect fun y => finUnitC (xs y)) ∧
      (D.circ.tofCount : ℝ) ≤ C_sel * (2 ^ q * Real.sqrt (2 ^ L)) ∧
      (Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) ⊕ Fin t) : ℝ) ≤
        C_sel * (2 ^ q * Real.sqrt (2 ^ L)) ∧
      ((t + D.circ.opCount : ℕ) : ℝ) ≤
        C_sel * (((2 : ℝ) ^ q) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ q * 2 ^ L))

end Graded.CompileV3
