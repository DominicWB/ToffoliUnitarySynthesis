import GradedSynthesis.Closures.BitMachine.Select.ExtRead
import GradedSynthesis.Closures.BitMachine.Select.Weights
import GradedSynthesis.Closures.BitMachine.Select.SwapPend
import GradedSynthesis.Closures.BitMachine.Select.BankChoice
import GradedSynthesis.Closures.BitMachine.Select.AreaBound
import GradedSynthesis.Closures.BitMachine.Select.ColourCore
import GradedSynthesis.Closures.BitMachine.Select.ElemLevel
import GradedSynthesis.Supply.SlotsAll
import GradedSynthesis.Semantics.Decoder

/-!
# Single packed child-call wrapper (Sections 6.3–6.4 and 7.1–7.5)

Implements the packed child-call infrastructure at height `H + 1` (`1 ≤ H ≤ kk l`, depth
`j = kk l - H < kk l`) over an arbitrary ambient wire type `ι` (`RecordsAre.map_of`-ready):

1. **Reduced-address split & decoders (`eAddrSplit`, `addrDecoders`):** wire-level equivalence
   splitting `(FW (hcL l H) (jcL l H) ⊕ Fin (jcL l H))` into `(group, entry)` registers
   `Fin (gExp l j) ⊕ (Fin (aExp l j) ⊕ Fin (aExp l j))` via `finCongr` and `finSumFinEquiv`,
   with elementary one-hot group and entry decoders (`Circ.decoder`) into `indG` and `pI`.
2. **Packed supply prefix (`packedSupplyCirc`):** instantiates `Supply.Wires.records_packed_slots`
   with `SB.bank hl j hj`, `Select.ExtRead.extCorr` reading from the caller's retained indicators,
   and local `Circ.legal` applied ONLY to the supply prefix (never to the child), bridging output
   slots to `Select.SwapPend.pendAll` with exact weights `teleWeights (wLevH SB.bank hl (H + 1))`
   and explicit resource bounds exposing `2 * Bank.BatchW.ancN B.rt.k B.Rb * Mgrp l j`.
3. **Child indicator update (`gChildBuild`):** computes
   `gChild (r, y) = gP (r, x) ∧ indG a ∧ pI s` using one clean scalar ancilla `tmp` (`3` Toffolis
   per output wire, `0` extra buffer wires, `gP`, `indG`, `pI` strictly read-only).
4. **Combined packed child call (`packedChildWrap`, `PackCallWires`, `packedChildCall`):**
   connects the generic wrapper to `ElemLevel CSF SB hl H` and `ColourCore.CallSpec` with
   direct `Circ.Elem`, coefficient `1` on child `tofCount`/`opCount`, exact record weights
   `teleWeights (wLevH SB.bank hl (H + 1) + tauRec SB hl H)`, and explicit resource bounds.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded.Prop21

/-! ### Section 1: Reduced-address split into `(group, entry)` and decoders -/

section AddrSplit

/-- Number of reduced-address bits at height `H + 1`: `hcL l H + 2 * jcL l H`. -/
def addrExp (l H : ℕ) : ℕ := Round.hcL l H + 2 * Round.jcL l H

lemma gExp_add_two_aExp_eq_addrExp {l H : ℕ} (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l) :
    gExp l (Depth.kk l - H) + 2 * aExp l (Depth.kk l - H) = addrExp l H := by
  have h1 := gExp_add_entry_eq_hc_jc hl (Nat.sub_le (Depth.kk l) H)
  rwa [Nat.sub_sub_self hH] at h1

/-- Explicit wire-level equivalence flattening the reduced address `(p, r_intra)` into
`Fin (addrExp l H)`. -/
def eAddrFin (l H : ℕ) :
    (Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H)) ≃ Fin (addrExp l H) :=
  ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (Round.jcL l H)))).trans finSumFinEquiv).trans
    (finCongr (by unfold addrExp; omega))

/-- Explicit wire-level equivalence splitting the reduced address `(p, r_intra)` at height `H + 1`
(`j = kk l - H`) into group bits `Fin (gExp l j)` and paired entry bits
`Fin (aExp l j) ⊕ Fin (aExp l j)` via `finCongr` and `finSumFinEquiv`. -/
def eAddrSplit {l H : ℕ} (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l) :
    (Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H)) ≃
      Fin (gExp l (Depth.kk l - H)) ⊕
        (Fin (aExp l (Depth.kk l - H)) ⊕ Fin (aExp l (Depth.kk l - H))) :=
  ((eAddrFin l H).trans
      (finCongr (by
        have h := gExp_add_two_aExp_eq_addrExp hl hH
        omega))).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))

/-- Wire-level equivalence splitting the reduced address into group bits `Fin (gExp l j)` and
flat entry bits `Fin (2 * aExp l j)`. -/
def eAddrGE {l H : ℕ} (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l) :
    (Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H)) ≃
      Fin (gExp l (Depth.kk l - H)) ⊕ Fin (2 * aExp l (Depth.kk l - H)) :=
  (eAddrSplit hl hH).trans
    (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.trans (finCongr (two_mul _).symm)))

/-- Explicit encoding of group bitstrings `Bits (Fin (gExp l j))` as `Fin (Mgrp l j)`. -/
def encGrp (l j : ℕ) : Bits (Fin (gExp l j)) ≃ Fin (Mgrp l j) :=
  (bitsEquivFin (gExp l j)).symm

/-- Explicit encoding of `2 * aExp l j` entry bits as `Fin (qSz l j) × Fin (qSz l j)`. -/
def encEnt (l j : ℕ) : Bits (Fin (2 * aExp l j)) ≃ Fin (qSz l j) × Fin (qSz l j) :=
  let e : Fin (2 * aExp l j) ≃ Fin (aExp l j) ⊕ Fin (aExp l j) :=
    (finCongr (two_mul (aExp l j))).trans finSumFinEquiv.symm
  ((Equiv.arrowCongr e (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (bitsEquivFin (aExp l j)).symm (bitsEquivFin (aExp l j)).symm)

/-- Equivalence between `Node.AltG (hcL l H) (jcL l H)` and flat reduced-address bitstrings
`Bits (Fin (addrExp l H))`. -/
def altToBits (l H : ℕ) :
    Node.AltG (Round.hcL l H) (Round.jcL l H) ≃ Bits (Fin (addrExp l H)) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (Equiv.arrowCongr (eAddrFin l H) (Equiv.refl Bool))

/-- Equivalence between flat reduced-address bitstrings `Bits (Fin (addrExp l H))` and
`(group, entry) : Fin (Mgrp l j) × (Fin (qSz l j) × Fin (qSz l j))`. -/
def bitsToGE {l H : ℕ} (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l) :
    Bits (Fin (addrExp l H)) ≃
      Fin (Mgrp l (Depth.kk l - H)) ×
        (Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H))) :=
  ((Equiv.arrowCongr ((eAddrFin l H).symm.trans (eAddrGE hl hH)) (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (encGrp l (Depth.kk l - H)) (encEnt l (Depth.kk l - H)))

/-- Equivalence between `Node.AltG (hcL l H) (jcL l H)` and `(group, entry)`. -/
def altToGE {l H : ℕ} (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l) :
    Node.AltG (Round.hcL l H) (Round.jcL l H) ≃
      Fin (Mgrp l (Depth.kk l - H)) ×
        (Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H))) :=
  (altToBits l H).trans (bitsToGE hl hH)

/-- Flat reduced-address register of `addrExp l H` wires from `addrW`. -/
def addrReg {ι : Type*} (l H : ℕ)
    (addrW : Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H) → ι) :
    Fin (addrExp l H) → ι :=
  fun i => addrW ((eAddrFin l H).symm i)

/-- Binary group register of `gExp l (kk l - H)` wires from `addrW`. -/
def grpReg {ι : Type*} {l H : ℕ} (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l)
    (addrW : Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H) → ι) :
    Fin (gExp l (Depth.kk l - H)) → ι :=
  fun i => addrW ((eAddrGE hl hH).symm (.inl i))

/-- Binary entry register of `2 * aExp l (kk l - H)` wires from `addrW`. -/
def entReg {ι : Type*} {l H : ℕ} (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l)
    (addrW : Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H) → ι) :
    Fin (2 * aExp l (Depth.kk l - H)) → ι :=
  fun i => addrW ((eAddrGE hl hH).symm (.inr i))

lemma bitsToGE_addrReg {ι : Type*} {l H : ℕ} (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l)
    (addrW : Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H) → ι)
    (z : Bits ι) :
    bitsToGE hl hH (z ∘ addrReg l H addrW) =
      (encGrp l (Depth.kk l - H) (z ∘ grpReg hl hH addrW),
       encEnt l (Depth.kk l - H) (z ∘ entReg hl hH addrW)) := by
  apply Prod.ext
  · simp only [bitsToGE, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.arrowCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.sumArrowEquivProdArrow_apply_fst, Prod.map_fst]
    congr 1
    funext i
    simp [addrReg, grpReg]
  · simp only [bitsToGE, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.arrowCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.sumArrowEquivProdArrow_apply_snd, Prod.map_snd]
    congr 1
    funext i
    simp [addrReg, entReg]

lemma altToBits_symm_addrReg {ι : Type*} (l H : ℕ)
    (p : Prog.FW (Round.hcL l H) (Round.jcL l H) → ι)
    (r : Prog.FW (Round.hcL l H) (Round.jcL l H) → ι) (z : Bits ι) :
    (altToBits l H).symm (z ∘ addrReg l H (Sum.elim p (r ∘ Sum.inr))) =
      Node.altG (z ∘ p) (z ∘ r) := by
  apply Prod.ext
  · funext v
    simp [altToBits, addrReg, Node.altG]
  · funext v
    simp [altToBits, addrReg, Node.altG]

end AddrSplit

section Decoders

variable {ι : Type*} {l H : ℕ}

/-- Group and entry one-hot decoders from the split reduced-address register `addrW` into
`indG : Fin (Mgrp l j) → ι` and `pI : Fin (qSz l j) × Fin (qSz l j) → ι`. -/
def addrDecoders (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l)
    (addrW : Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H) → ι)
    (indG : Fin (Mgrp l (Depth.kk l - H)) → ι)
    (pI : Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) → ι) : List (Gate ι) :=
  Circ.decoder (gExp l (Depth.kk l - H)) (grpReg hl hH addrW)
      (indG ∘ encGrp l (Depth.kk l - H)) ++
    Circ.decoder (2 * aExp l (Depth.kk l - H)) (entReg hl hH addrW)
      (pI ∘ encEnt l (Depth.kk l - H))

lemma addrDecoders_classical [Fintype ι] [DecidableEq ι] (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l)
    (addrW : Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H) → ι)
    (indG : Fin (Mgrp l (Depth.kk l - H)) → ι)
    (pI : Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) → ι) :
    ∀ g ∈ addrDecoders hl hH addrW indG pI, Circ.Classical g := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact Circ.decoder_classical _ _ _ g hg
  · exact Circ.decoder_classical _ _ _ g hg

lemma addrDecoders_elem (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l)
    {addrW : Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H) → ι}
    {indG : Fin (Mgrp l (Depth.kk l - H)) → ι}
    {pI : Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) → ι}
    (hindG : Function.Injective indG) (hpI : Function.Injective pI)
    (hAG : ∀ v a, addrW v ≠ indG a) (hAP : ∀ v s, addrW v ≠ pI s) :
    ∀ g ∈ addrDecoders hl hH addrW indG pI, g.Elem := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact decoder_elem _ _ _ (hindG.comp (encGrp _ _).injective)
      (fun i a => hAG _ _) g hg
  · exact decoder_elem _ _ _ (hpI.comp (encEnt _ _).injective)
      (fun i s => hAP _ _) g hg

lemma addrDecoders_frame [Fintype ι] [DecidableEq ι] (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l)
    (addrW : Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H) → ι)
    (indG : Fin (Mgrp l (Depth.kk l - H)) → ι)
    (pI : Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) → ι) :
    Circ.Frame (addrDecoders hl hH addrW indG pI)
      (fun w => (∃ v, addrW v = w) ∨ (∃ a, indG a = w) ∨ ∃ s, pI s = w) := by
  refine Circ.Frame.append ((Circ.decoder_frame _ _ _).mono ?_)
    ((Circ.decoder_frame _ _ _).mono ?_)
  · rintro w (⟨i, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · rintro w (⟨i, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr ⟨_, rfl⟩)

lemma listFn_addrDecoders_not [Fintype ι] [DecidableEq ι] (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l)
    (addrW : Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H) → ι)
    (indG : Fin (Mgrp l (Depth.kk l - H)) → ι)
    (pI : Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) → ι)
    (z : Bits ι) (v : ι) (hG : ∀ a, indG a ≠ v) (hP : ∀ s, pI s ≠ v) :
    Circ.listFn (addrDecoders hl hH addrW indG pI) z v = z v := by
  simp only [addrDecoders, Circ.listFn_append, Function.comp_apply]
  rw [Supply.listFn_decoder_of_not (e := pI ∘ encEnt l (Depth.kk l - H)) _ _ _ (fun s => hP _),
    Supply.listFn_decoder_of_not (e := indG ∘ encGrp l (Depth.kk l - H)) _ _ _ (fun a => hG _)]

lemma listFn_addrDecoders_rev_not [Fintype ι] [DecidableEq ι] (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l)
    (addrW : Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H) → ι)
    (indG : Fin (Mgrp l (Depth.kk l - H)) → ι)
    (pI : Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) → ι)
    (z : Bits ι) (v : ι) (hG : ∀ a, indG a ≠ v) (hP : ∀ s, pI s ≠ v) :
    Circ.listFn (addrDecoders hl hH addrW indG pI).reverse z v = z v := by
  simp only [addrDecoders, List.reverse_append, Circ.listFn_append, Function.comp_apply]
  rw [Supply.listFn_decoder_rev_of_not (e := indG ∘ encGrp l (Depth.kk l - H)) _ _ _
      (fun a => hG _),
    Supply.listFn_decoder_rev_of_not (e := pI ∘ encEnt l (Depth.kk l - H)) _ _ _
      (fun s => hP _)]

/-- **Action of `addrDecoders`**: on clean `indG` and `pI`, produces exact one-hot group and entry
indicators and leaves every other wire unchanged. -/
theorem listFn_addrDecoders [Fintype ι] [DecidableEq ι] (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l)
    {addrW : Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H) → ι}
    {indG : Fin (Mgrp l (Depth.kk l - H)) → ι}
    {pI : Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) → ι}
    (hindG : Function.Injective indG) (hpI : Function.Injective pI)
    (hAG : ∀ v a, addrW v ≠ indG a) (hAP : ∀ v s, addrW v ≠ pI s)
    (hGP : ∀ a s, indG a ≠ pI s)
    (z : Bits ι) (hzG : ∀ a, z (indG a) = false) (hzP : ∀ s, z (pI s) = false) :
    (∀ a, Circ.listFn (addrDecoders hl hH addrW indG pI) z (indG a) =
        decide (a = encGrp l (Depth.kk l - H) (z ∘ grpReg hl hH addrW))) ∧
    (∀ s, Circ.listFn (addrDecoders hl hH addrW indG pI) z (pI s) =
        decide (s = encEnt l (Depth.kk l - H) (z ∘ entReg hl hH addrW))) ∧
    (∀ v, (∀ a, indG a ≠ v) → (∀ s, pI s ≠ v) →
        Circ.listFn (addrDecoders hl hH addrW indG pI) z v = z v) := by
  obtain ⟨g1, g2⟩ := Supply.decoder_onehot_gen (encGrp l (Depth.kk l - H))
    (grpReg hl hH addrW) indG hindG (fun i a => hAG _ a) z hzG
  set z₁ := Circ.listFn (Circ.decoder (gExp l (Depth.kk l - H)) (grpReg hl hH addrW)
    (indG ∘ encGrp l (Depth.kk l - H))) z with hz₁
  have hz₁P : ∀ s, z₁ (pI s) = false := fun s => by
    rw [g2 _ (fun a => hGP a s), hzP s]
  have hz₁e : z₁ ∘ entReg hl hH addrW = z ∘ entReg hl hH addrW :=
    funext fun i => g2 _ (fun a h => hAG _ a h.symm)
  obtain ⟨e1, e2⟩ := Supply.decoder_onehot_gen (encEnt l (Depth.kk l - H))
    (entReg hl hH addrW) pI hpI (fun i s => hAP _ s) z₁ hz₁P
  refine ⟨fun a => ?_, fun s => ?_, fun v hG hP =>
    listFn_addrDecoders_not hl hH addrW indG pI z v hG hP⟩
  · simp only [addrDecoders, Circ.listFn_append, Function.comp_apply, ← hz₁]
    rw [e2 _ (fun s h => hGP a s h.symm), g1 a]
  · simp only [addrDecoders, Circ.listFn_append, Function.comp_apply, ← hz₁]
    rw [e1 s, hz₁e]

lemma tof_addrDecoders_le (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l)
    (addrW : Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H) → ι)
    (indG : Fin (Mgrp l (Depth.kk l - H)) → ι)
    (pI : Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) → ι) :
    ((addrDecoders hl hH addrW indG pI).map Gate.tof).sum ≤
      Mgrp l (Depth.kk l - H) + qSz l (Depth.kk l - H) ^ 2 := by
  simp only [addrDecoders, List.map_append, List.sum_append, tof_decoder]
  have h1 : 2 ^ gExp l (Depth.kk l - H) = Mgrp l (Depth.kk l - H) := rfl
  have h2 : 2 ^ (2 * aExp l (Depth.kk l - H)) = qSz l (Depth.kk l - H) ^ 2 := by
    unfold qSz; rw [pow_mul', sq]
  omega

lemma length_addrDecoders_le (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l)
    (addrW : Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H) → ι)
    (indG : Fin (Mgrp l (Depth.kk l - H)) → ι)
    (pI : Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) → ι) :
    (addrDecoders hl hH addrW indG pI).length ≤
      2 * Mgrp l (Depth.kk l - H) + 2 * qSz l (Depth.kk l - H) ^ 2 := by
  simp only [addrDecoders, List.length_append, length_decoder]
  have h1 : 2 ^ gExp l (Depth.kk l - H) = Mgrp l (Depth.kk l - H) := rfl
  have h2 : 2 ^ (2 * aExp l (Depth.kk l - H)) = qSz l (Depth.kk l - H) ^ 2 := by
    unfold qSz; rw [pow_mul', sq]
  omega

end Decoders

/-! ### Section 3: Packed supply prefix (`Supply.Wires.records_packed_slots` + `extCorr`) -/

section PackedSupply

/-- Event enumeration matching `hEv l (kk l - H)` to `Fin (nTrH hl H) × Parity.Enc (qSz l j)`. -/
def evEH {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l) :
    Fin (hEv l (Depth.kk l - H)) ≃ Fin (nTrH hl H) × Parity.Enc (qSz l (Depth.kk l - H)) :=
  (Supply.evE (qSz l (Depth.kk l - H)) (Htr l (Depth.kk l - H))).trans
    (Equiv.prodCongr (finCongr (nTrH_eq_Htr hl hH1 hH).symm) (Equiv.refl _))

lemma evEH_inj {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l)
    {e e' : Fin (hEv l (Depth.kk l - H))}
    (h1 : (evEH hl hH1 hH e).1 = (evEH hl hH1 hH e').1)
    (h2 : (evEH hl hH1 hH e).2 = (evEH hl hH1 hH e').2) : e = e' :=
  (evEH hl hH1 hH).injective (Prod.ext h1 h2)

/-- Width transport helper for `pendOne` along a propositional width equality `w₁ = w₂`. -/
lemma pendOne_cast {ι : Type} [Fintype ι] [DecidableEq ι] {L w₁ w₂ : ℕ} (hw : w₁ = w₂)
    (lab : Fin L → ι) (r : Fin (w₂ + w₂) → ι)
    (M : Bits (Fin L) → Matrix (Fin w₁) (Fin w₁) (ZMod 2)) :
    selQ lab (r ∘ finCongr (congrArg₂ (· + ·) hw hw)) (fun u => Parity.blockQ (M u)) *
      Circ.listOp (Circ.hReg (r ∘ finCongr (congrArg₂ (· + ·) hw hw))) =
    pendOne lab r
      (fun u => Parity.blockQ (Matrix.reindex (finCongr hw) (finCongr hw) (M u))) := by
  subst hw
  rfl

/-- Bank scratch wires for a packed supply at height `H + 1`. -/
abbrev PackBankScr (l j w Rb nA : ℕ) : Type :=
  (Fin (hEv l j) × Fin w) ⊕ (Fin (hEv l j) × Fin w) ⊕
    (Fin Rb × Fin w) ⊕ (Fin Rb × Fin w) ⊕ Fin nA

/-- `extCorr` scratch wires for a packed supply of correction width `mP`. -/
abbrev PackCorrScr (Lc mP : ℕ) : Type :=
  Bits (Fin Lc) ⊕ (Bits (Fin Lc) × Fin (mP + 1)) ⊕ Unit ⊕ Fin mP ⊕ Unit

/-- All local clean scratch wires of the packed supply prefix plus `gChildBuild`:
supply non-label registers (`RegNL`), group indicators (`Fin Mgrp`), bank scratch,
`extCorr` workspace, child indicator wires (`gChild`), and `1` scalar ancilla (`tmp`). -/
abbrev PackSupScr (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) (H : ℕ) (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk l) (Lr Lc LinP : ℕ) : Type :=
  let j := Depth.kk l - H
  let B := SB.bank hl j (by omega)
  let w := wLevH SB.bank hl H
  let mP := B.Rb * w + B.Rb * w
  Supply.RegNL (qSz l j) (nTrH hl H) w ⊕
    Fin (Mgrp l j) ⊕
    PackBankScr l j w B.Rb (Bank.BatchW.ancN B.rt.k B.Rb) ⊕
    PackCorrScr Lc mP ⊕
    (Bits (Fin Lr) × Bits (Fin (LinP + addrExp l H))) ⊕
    Unit

instance instFintypePackBankScr (l j w Rb nA : ℕ) : Fintype (PackBankScr l j w Rb nA) :=
  @instFintypeSum _ _ inferInstance
    (@instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ inferInstance (@instFintypeSum _ _ inferInstance inferInstance)))

instance instFintypePackCorrScr (Lc mP : ℕ) : Fintype (PackCorrScr Lc mP) :=
  @instFintypeSum _ _ inferInstance
    (@instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ inferInstance (@instFintypeSum _ _ inferInstance inferInstance)))

noncomputable instance instFintypePackSupScr (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) (H : ℕ)
    (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l) (Lr Lc LinP : ℕ) :
    Fintype (PackSupScr SB hl H hH1 hH Lr Lc LinP) :=
  @instFintypeSum _ _ inferInstance
    (@instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ inferInstance
        (@instFintypeSum _ _ inferInstance (@instFintypeSum _ _ inferInstance inferInstance))))

/-- External (read-only / parent-resource) wires of the packed supply prefix:
caller split labels `(labR, labC, labInP)`, retained indicators `gP`, reduced address `addr`,
and parent pending-state register `rParent`. -/
abbrev PackSupExt (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) (H : ℕ)
    (Lr Lc LinP : ℕ) : Type :=
  (Fin Lr ⊕ Fin Lc ⊕ Fin LinP) ⊕
    (Bits (Fin Lr) × Bits (Fin LinP)) ⊕
    (Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H)) ⊕
    Fin (wLevH SB.bank hl (H + 1) + wLevH SB.bank hl (H + 1))

/-- Full wire domain of the packed supply prefix (external wires ⊕ local clean scratch). -/
abbrev PackSupDom (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) (H : ℕ) (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk l) (Lr Lc LinP : ℕ) : Type :=
  PackSupExt SB hl H Lr Lc LinP ⊕ PackSupScr SB hl H hH1 hH Lr Lc LinP

/-- Injective wire placement for the packed supply prefix and `gChildBuild` inside an arbitrary
ambient wire type `ι`. -/
structure PackSupWires (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) (H : ℕ) (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk l) (Lr Lc LinP : ℕ) (ι : Type) where
  e : PackSupDom SB hl H hH1 hH Lr Lc LinP → ι
  inj : Function.Injective e

/-- Dense bank matrix `F̂` of group data `G` at outer label `u`, before reindexing to `wLevH (H+1)`. -/
noncomputable def packBankMat (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) {H : ℕ}
    (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l) {Lr Lc LinP : ℕ}
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Mgrp l (Depth.kk l - H)) →
      Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) →
      Fin (nTrH hl H) → Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2))
    (u : Bits (Fin (Lr + Lc + LinP))) :
    Matrix (Fin ((SB.bank hl (Depth.kk l - H) (by omega)).Rb * wLevH SB.bank hl H))
      (Fin ((SB.bank hl (Depth.kk l - H) (by omega)).Rb * wLevH SB.bank hl H)) (ZMod 2) :=
  Bank.BatchW.Fhat
    (Bank.oneTile (hEv l (Depth.kk l - H)) (wLevH SB.bank hl H) (wLevH_pos SB.bank hl H))
    (SB.bank hl (Depth.kk l - H) (by omega)).m
    (Supply.bankData (evEH hl hH1 hH) G u)

/-- Compact child matrix extracted from `G` via the child label. -/
def packChildMat (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) {H : ℕ}
    (hH : H ≤ Depth.kk l) {Lr Lc LinP : ℕ}
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Mgrp l (Depth.kk l - H)) →
      Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) →
      Fin (nTrH hl H) → Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2))
    (c : Fin (nTrH hl H)) (u : Bits (Fin (Lr + Lc + (LinP + addrExp l H)))) :
    Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2) :=
  let ux : Bits (Fin (Lr + Lc + LinP)) :=
    joinRCI (labR u) (labC u) (fun i => labIn u (Fin.castAdd (addrExp l H) i))
  let as := bitsToGE hl hH (fun i => labIn u (Fin.natAdd LinP i))
  G ux as.1 as.2 c

/-- Parent pending-state matrix reindexed to `Fin (wLevH SB.bank hl (H + 1))`. -/
noncomputable def packParentMat (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) {H : ℕ}
    (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l) {Lr Lc LinP : ℕ}
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Mgrp l (Depth.kk l - H)) →
      Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) →
      Fin (nTrH hl H) → Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2))
    (u : Bits (Fin (Lr + Lc + LinP))) :
    Matrix (Fin (wLevH SB.bank hl (H + 1))) (Fin (wLevH SB.bank hl (H + 1))) (ZMod 2) :=
  Matrix.reindex (finCongr (wLevH_succ SB.bank hl hH1 hH).symm)
    (finCongr (wLevH_succ SB.bank hl hH1 hH).symm) (packBankMat SB hl hH1 hH G u)

/-! ### Explicit resource accounting helpers for the packed supply prefix -/

/-- Exposes `2 * Bank.BatchW.ancN B.rt.k B.Rb * Mgrp l j ≤ 2 * SB.C_anc * B.Rb * Mgrp l j`
directly from `SB.anc_le`. -/
lemma ancN_mul_Mgrp_le (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l) :
    2 * (Bank.BatchW.ancN (SB.bank hl j hj).rt.k (SB.bank hl j hj).Rb * Mgrp l j) ≤
      2 * SB.C_anc * (SB.bank hl j hj).Rb * Mgrp l j := by
  have h := SB.anc_le hl j hj
  calc 2 * (Bank.BatchW.ancN (SB.bank hl j hj).rt.k (SB.bank hl j hj).Rb * Mgrp l j)
      ≤ 2 * (SB.C_anc * (SB.bank hl j hj).Rb * Mgrp l j) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h)
    _ = 2 * SB.C_anc * (SB.bank hl j hj).Rb * Mgrp l j := by ring

/-- Exposes `rt.k * 2^rt.k ≤ ancN ≤ SB.C_anc * Rb` and scatter work bounds. -/
lemma route_k_pow_le_ancN (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) (j : ℕ)
    (hj : j < Depth.kk l) :
    (SB.bank hl j hj).rt.k * 2 ^ (SB.bank hl j hj).rt.k ≤
      Bank.BatchW.ancN (SB.bank hl j hj).rt.k (SB.bank hl j hj).Rb ∧
    Bank.BatchW.ancN (SB.bank hl j hj).rt.k (SB.bank hl j hj).Rb ≤
      SB.C_anc * (SB.bank hl j hj).Rb := by
  refine ⟨?_, SB.anc_le hl j hj⟩
  unfold Bank.BatchW.ancN
  exact (fun a b c : ℕ => (by omega : a ≤ b + 2 * (a + 3 * c))) _ _ _

lemma hEv_mul_w_le_wP (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) {H : ℕ}
    (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l) :
    hEv l (Depth.kk l - H) * wLevH SB.bank hl H ≤ wLevH SB.bank hl (H + 1) := by
  rw [wLevH_succ SB.bank hl hH1 hH]
  exact Nat.mul_le_mul_right _ (SB.bank hl (Depth.kk l - H) (by omega)).h_le_Rb

lemma nTrH_mul_w_le_wP (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) {H : ℕ}
    (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l) :
    nTrH hl H * wLevH SB.bank hl H ≤ wLevH SB.bank hl (H + 1) := by
  have h1 : nTrH hl H ≤ hEv l (Depth.kk l - H) := by
    rw [nTrH_eq_Htr hl hH1 hH]
    unfold hEv
    have hq := qSz_pos l (Depth.kk l - H)
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact (Nat.mul_le_mul_right _ h1).trans (hEv_mul_w_le_wP SB hl hH1 hH)

lemma copy_tof_le_wP (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) {H : ℕ}
    (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l) :
    2 * (nTrH hl H * (wLevH SB.bank hl H + wLevH SB.bank hl H) *
      (3 * (qSz l (Depth.kk l - H) * qSz l (Depth.kk l - H)) + 2 * qSz l (Depth.kk l - H))) ≤
    12 * wLevH SB.bank hl (H + 1) := by
  set j := Depth.kk l - H
  set q := qSz l j
  have h3 : 3 * (q * q) + 2 * q ≤ 3 * (q * q + (q + q)) := by omega
  have h4 : nTrH hl H * (3 * (q * q) + 2 * q) ≤ 3 * hEv l j := by
    rw [nTrH_eq_Htr hl hH1 hH]
    unfold hEv
    calc Htr l j * (3 * (q * q) + 2 * q)
        ≤ Htr l j * (3 * (q * q + (q + q))) := Nat.mul_le_mul_left _ h3
      _ = 3 * (Htr l j * (q * q + (q + q))) := by ring
  have hw := hEv_mul_w_le_wP SB hl hH1 hH
  calc 2 * (nTrH hl H * (wLevH SB.bank hl H + wLevH SB.bank hl H) * (3 * (q * q) + 2 * q))
      = 4 * (nTrH hl H * (3 * (q * q) + 2 * q)) * wLevH SB.bank hl H := by ring
    _ ≤ 4 * (3 * hEv l j) * wLevH SB.bank hl H :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h4)
    _ = 12 * (hEv l j * wLevH SB.bank hl H) := by ring
    _ ≤ 12 * wLevH SB.bank hl (H + 1) := Nat.mul_le_mul_left 12 hw

private lemma packSupply_op_arith
    {op q w wP Rb M ancN k2k hEv nTr C_anc Bcorr Lr Lc LinP : ℕ}
    (hwP : wP = Rb * w)
    (hOp : op ≤ 3 * (nTr * 3 * (w + w) + 2 * (6 * (q * q) + nTr * (w + w) * (3 * (q * q) + 2 * q)) +
        (2 * (2 * (hEv * w) + 2 * (w * (2 * hEv + 6 * k2k + 3 * Rb))) +
          2 * (ancN * M) + (3 * (Rb * w + Rb * w) + Bcorr))))
    (hrt : 2 * k2k + 3 * Rb ≤ C_anc * Rb)
    (hancM : 2 * (ancN * M) ≤ 2 * C_anc * Rb * M)
    (hEvW : hEv * w ≤ wP)
    (hTrW : nTr * w ≤ wP)
    (hCopy : 2 * (nTr * (w + w) * (3 * (q * q) + 2 * q)) ≤ 12 * wP)
    (hBcorr : (Bcorr : ℝ) ≤
      2 * (48 * (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) *
          ((2 : ℝ) ^ LinP * (2 * (wP : ℝ) + 1)) + (2 : ℝ) ^ Lc * (2 * (wP : ℝ) + 1)) +
        10 * (2 : ℝ) ^ Lc * ((2 * (wP : ℝ) + 1) + 1)) +
      3 * (2 * (wP : ℝ) + 1)) :
    (op : ℝ) ≤
      (36 * (q : ℝ) ^ 2 + (126 + 36 * (C_anc : ℝ)) * (wP : ℝ) +
        6 * (C_anc : ℝ) * (Rb : ℝ) * (M : ℝ) + 9) +
      120 * ((6 * wP + 4 : ℕ) : ℝ) * (2 : ℝ) ^ Lc +
      96 * ((3 * (2 * wP + 1) : ℕ) : ℝ) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ LinP) := by
  have hscat_op : 2 * (2 * (w * (2 * hEv + 6 * k2k + 3 * Rb))) ≤ (8 + 12 * C_anc) * wP := by
    have h63 : 6 * k2k + 3 * Rb ≤ 3 * (C_anc * Rb) := by
      have : 6 * k2k + 3 * Rb ≤ 3 * (2 * k2k + 3 * Rb) := by omega
      exact this.trans (Nat.mul_le_mul_left 3 hrt)
    calc 2 * (2 * (w * (2 * hEv + 6 * k2k + 3 * Rb)))
        = 8 * (hEv * w) + 4 * (w * (6 * k2k + 3 * Rb)) := by ring
      _ ≤ 8 * wP + 4 * (w * (3 * (C_anc * Rb))) :=
          Nat.add_le_add (Nat.mul_le_mul_left 8 hEvW)
            (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left w h63))
      _ = 8 * wP + 12 * C_anc * (Rb * w) := by ring
      _ = (8 + 12 * C_anc) * wP := by rw [← hwP]; ring
  have hnat_inner :
      nTr * 3 * (w + w) + 2 * (6 * (q * q) + nTr * (w + w) * (3 * (q * q) + 2 * q)) +
        (2 * (2 * (hEv * w) + 2 * (w * (2 * hEv + 6 * k2k + 3 * Rb))) +
          2 * (ancN * M) + (3 * (Rb * w + Rb * w) + Bcorr)) ≤
      12 * q ^ 2 + (36 + 12 * C_anc) * wP + 2 * C_anc * Rb * M + Bcorr := by
    have h1 : nTr * 3 * (w + w) ≤ 6 * wP := by
      calc nTr * 3 * (w + w) = 6 * (nTr * w) := by ring
        _ ≤ 6 * wP := Nat.mul_le_mul_left 6 hTrW
    have h2 : 2 * (6 * (q * q) + nTr * (w + w) * (3 * (q * q) + 2 * q)) ≤
        12 * q ^ 2 + 12 * wP := by
      have hq : q * q = q ^ 2 := (sq q).symm
      calc 2 * (6 * (q * q) + nTr * (w + w) * (3 * (q * q) + 2 * q))
          = 12 * q ^ 2 + 2 * (nTr * (w + w) * (3 * (q * q) + 2 * q)) := by rw [hq]; ring
        _ ≤ 12 * q ^ 2 + 12 * wP := Nat.add_le_add_left hCopy _
    have h3 : 2 * (2 * (hEv * w)) ≤ 4 * wP := by
      calc 2 * (2 * (hEv * w)) = 4 * (hEv * w) := by ring
        _ ≤ 4 * wP := Nat.mul_le_mul_left 4 hEvW
    have h4 : 3 * (Rb * w + Rb * w) = 6 * wP := by rw [← hwP]; ring
    have h5 : 2 * (2 * (hEv * w) + 2 * (w * (2 * hEv + 6 * k2k + 3 * Rb))) ≤
        (12 + 12 * C_anc) * wP := by
      have hsplit : 2 * (2 * (hEv * w) + 2 * (w * (2 * hEv + 6 * k2k + 3 * Rb))) =
          2 * (2 * (hEv * w)) + 2 * (2 * (w * (2 * hEv + 6 * k2k + 3 * Rb))) := by ring
      rw [hsplit]
      have h6 := Nat.add_le_add h3 hscat_op
      have h7 : 4 * wP + (8 + 12 * C_anc) * wP = (12 + 12 * C_anc) * wP := by ring
      omega
    have hsum : 6 * wP + (12 * q ^ 2 + 12 * wP) + (12 + 12 * C_anc) * wP + 6 * wP =
        12 * q ^ 2 + (36 + 12 * C_anc) * wP := by ring
    omega
  have hOp_nat : op ≤ 3 * (12 * q ^ 2 + (36 + 12 * C_anc) * wP + 2 * C_anc * Rb * M + Bcorr) :=
    hOp.trans (Nat.mul_le_mul_left 3 hnat_inner)
  have hOp_real : (op : ℝ) ≤
      3 * (12 * (q : ℝ) ^ 2 + (36 + 12 * (C_anc : ℝ)) * (wP : ℝ) +
        2 * (C_anc : ℝ) * (Rb : ℝ) * (M : ℝ) + (Bcorr : ℝ)) := by
    exact_mod_cast hOp_nat
  have hB_eq :
      3 * (2 * (48 * (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) *
          ((2 : ℝ) ^ LinP * (2 * (wP : ℝ) + 1)) + (2 : ℝ) ^ Lc * (2 * (wP : ℝ) + 1)) +
        10 * (2 : ℝ) ^ Lc * ((2 * (wP : ℝ) + 1) + 1)) +
      3 * (2 * (wP : ℝ) + 1)) =
      (18 * (wP : ℝ) + 9) +
      (696 * (wP : ℝ) + 408) * (2 : ℝ) ^ Lc +
      96 * (3 * (2 * (wP : ℝ) + 1)) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ LinP) := by
    ring
  have hLc_bound : (696 * (wP : ℝ) + 408) * (2 : ℝ) ^ Lc ≤
      120 * (6 * (wP : ℝ) + 4) * (2 : ℝ) ^ Lc :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) wP]) (by positivity)
  push_cast
  linarith

/-- Exact wire count of `PackSupScr` and clean upper bound in `Mgrp`, `qSz`, `wLevH (H + 1)`,
`2^Lc`, and `2^Lr * 2^(LinP + addrExp l H)`. -/
theorem card_PackSupScr_le (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) {H : ℕ}
    (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l) (Lr Lc LinP : ℕ) :
    Fintype.card (PackSupScr SB hl H hH1 hH Lr Lc LinP) ≤
      (Mgrp l (Depth.kk l - H) + 5 * qSz l (Depth.kk l - H) ^ 2 +
        (14 + SB.C_anc) * wLevH SB.bank hl (H + 1) + 3) +
      2 ^ Lr * 2 ^ (LinP + addrExp l H) +
      (2 * wLevH SB.bank hl (H + 1) + 2) * 2 ^ Lc := by
  set j := Depth.kk l - H
  have hj : j < Depth.kk l := by omega
  set B := SB.bank hl j hj
  set w := wLevH SB.bank hl H
  set wP := wLevH SB.bank hl (H + 1)
  have hwP : wP = B.Rb * w := wLevH_succ SB.bank hl hH1 hH
  have hcard : Fintype.card (PackSupScr SB hl H hH1 hH Lr Lc LinP) =
      (3 * (qSz l j * qSz l j) + 2 * qSz l j + nTrH hl H * 3 * (w + w) +
        nTrH hl H * (qSz l j * qSz l j + (qSz l j + qSz l j)) * (w + w)) +
      Mgrp l j +
      (2 * (hEv l j * w) + 2 * (B.Rb * w) + Bank.BatchW.ancN B.rt.k B.Rb) +
      (2 ^ Lc + 2 ^ Lc * (B.Rb * w + B.Rb * w + 1) + 1 + (B.Rb * w + B.Rb * w) + 1) +
      2 ^ Lr * 2 ^ (LinP + addrExp l H) + 1 := by
    simp only [PackSupScr, Supply.RegNL, Parity.Enc, PackBankScr, PackCorrScr,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
      Fintype.card_fun, Fintype.card_bool]
    ring
  rw [hcard]
  have hEv_eq : nTrH hl H * (qSz l j * qSz l j + (qSz l j + qSz l j)) = hEv l j := by
    rw [nTrH_eq_Htr hl hH1 hH]; rfl
  rw [hEv_eq]
  have hq : qSz l j ≤ qSz l j * qSz l j := Nat.le_mul_self _
  have hqsq : qSz l j * qSz l j = qSz l j ^ 2 := (sq _).symm
  have hEvW := hEv_mul_w_le_wP SB hl hH1 hH
  have hTrW := nTrH_mul_w_le_wP SB hl hH1 hH
  have hanc : Bank.BatchW.ancN B.rt.k B.Rb ≤ SB.C_anc * wP := by
    have h1 := SB.anc_le hl j hj
    have h2 : B.Rb ≤ wP := by
      rw [hwP]
      exact Nat.le_mul_of_pos_right _ (wLevH_pos SB.bank hl H)
    exact h1.trans (Nat.mul_le_mul_left SB.C_anc h2)
  have h1 : nTrH hl H * 3 * (w + w) = 6 * (nTrH hl H * w) := by ring
  have h2 : hEv l j * (w + w) = 2 * (hEv l j * w) := by ring
  have h3 : 2 * (B.Rb * w) = 2 * wP := by rw [← hwP]
  have h4 : B.Rb * w + B.Rb * w = 2 * wP := by rw [← hwP]; ring
  have hEvW' : hEv l j * w ≤ wP := hEvW
  have hTrW' : nTrH hl H * w ≤ wP := hTrW
  have hq2 : 3 * (qSz l j * qSz l j) + 2 * qSz l j ≤ 5 * qSz l j ^ 2 := by
    rw [← hqsq]; omega
  calc (3 * (qSz l j * qSz l j) + 2 * qSz l j + nTrH hl H * 3 * (w + w) + hEv l j * (w + w)) +
        Mgrp l j + (2 * (hEv l j * w) + 2 * (B.Rb * w) + Bank.BatchW.ancN B.rt.k B.Rb) +
        (2 ^ Lc + 2 ^ Lc * (B.Rb * w + B.Rb * w + 1) + 1 + (B.Rb * w + B.Rb * w) + 1) +
        2 ^ Lr * 2 ^ (LinP + addrExp l H) + 1
      = Mgrp l j + (3 * (qSz l j * qSz l j) + 2 * qSz l j) +
        (6 * (nTrH hl H * w) + 4 * (hEv l j * w) + 4 * wP + Bank.BatchW.ancN B.rt.k B.Rb) + 3 +
        2 ^ Lr * 2 ^ (LinP + addrExp l H) + (2 * wP + 2) * 2 ^ Lc := by
          rw [h1, h2, h3, h4]; ring
    _ ≤ Mgrp l j + 5 * qSz l j ^ 2 +
        (6 * wP + 4 * wP + 4 * wP + SB.C_anc * wP) + 3 +
        2 ^ Lr * 2 ^ (LinP + addrExp l H) + (2 * wP + 2) * 2 ^ Lc := by
          gcongr
    _ = (Mgrp l j + 5 * qSz l j ^ 2 + (14 + SB.C_anc) * wP + 3) +
        2 ^ Lr * 2 ^ (LinP + addrExp l H) + (2 * wP + 2) * 2 ^ Lc := by ring

namespace PackSupWires

variable {SB : ScheduleBanks} {l : ℕ} {hl : 4095 ≤ l} {H : ℕ} {hH1 : 1 ≤ H}
  {hH : H ≤ Depth.kk l} {Lr Lc LinP : ℕ} {ι : Type}
variable (W : PackSupWires SB hl H hH1 hH Lr Lc LinP ι)

lemma ne_of {a b : PackSupDom SB hl H hH1 hH Lr Lc LinP} (hab : a ≠ b) : W.e a ≠ W.e b :=
  fun h => hab (W.inj h)

/-- Row label wires (read-only). -/
def labR (i : Fin Lr) : ι := W.e (.inl (.inl (.inl i)))
/-- Column label wires (read-only). -/
def labC (i : Fin Lc) : ι := W.e (.inl (.inl (.inr (.inl i))))
/-- Internal caller label wires (read-only). -/
def labInP (i : Fin LinP) : ι := W.e (.inl (.inl (.inr (.inr i))))
/-- Retained caller indicators `gP` (read-only). -/
def gP (p : Bits (Fin Lr) × Bits (Fin LinP)) : ι := W.e (.inl (.inr (.inl p)))
/-- Reduced address `(p, r_intra)` (read-only). -/
def addr (v : Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H)) : ι :=
  W.e (.inl (.inr (.inr (.inl v))))
/-- Parent pending-state register `rParent` of width `2 * wLevH (H + 1)`. -/
def rParent (i : Fin (wLevH SB.bank hl (H + 1) + wLevH SB.bank hl (H + 1))) : ι :=
  W.e (.inl (.inr (.inr (.inr i))))
/-- Local clean scratch wires. -/
def scr (s : PackSupScr SB hl H hH1 hH Lr Lc LinP) : ι := W.e (.inr s)
/-- Non-label registers of `Supply.Wires`. -/
def regNL (r : Supply.RegNL (qSz l (Depth.kk l - H)) (nTrH hl H) (wLevH SB.bank hl H)) : ι :=
  W.scr (.inl r)
/-- Group indicator wires `indG`. -/
def indG (a : Fin (Mgrp l (Depth.kk l - H))) : ι := W.scr (.inr (.inl a))
/-- Bank tile-A scratch. -/
def bankTA (p : Fin (hEv l (Depth.kk l - H)) × Fin (wLevH SB.bank hl H)) : ι :=
  W.scr (.inr (.inr (.inl (.inl p))))
/-- Bank tile-B scratch. -/
def bankTB (p : Fin (hEv l (Depth.kk l - H)) × Fin (wLevH SB.bank hl H)) : ι :=
  W.scr (.inr (.inr (.inl (.inr (.inl p)))))
/-- Bank left register. -/
def bankBL (p : Fin (SB.bank hl (Depth.kk l - H) (by omega)).Rb × Fin (wLevH SB.bank hl H)) : ι :=
  W.scr (.inr (.inr (.inl (.inr (.inr (.inl p))))))
/-- Bank right register. -/
def bankBR (p : Fin (SB.bank hl (Depth.kk l - H) (by omega)).Rb × Fin (wLevH SB.bank hl H)) : ι :=
  W.scr (.inr (.inr (.inl (.inr (.inr (.inr (.inl p)))))))
/-- Bank shared routing ancillas. -/
def bankAnc
    (g : Fin (Bank.BatchW.ancN (SB.bank hl (Depth.kk l - H) (by omega)).rt.k
      (SB.bank hl (Depth.kk l - H) (by omega)).Rb)) : ι :=
  W.scr (.inr (.inr (.inl (.inr (.inr (.inr (.inr g)))))))
/-- `extCorr` column indicators `ec`. -/
def corrEC (c : Bits (Fin Lc)) : ι := W.scr (.inr (.inr (.inr (.inl (.inl c)))))
/-- `extCorr` candidate table workspace `W`. -/
def corrW
    (q : Bits (Fin Lc) ×
      Fin ((SB.bank hl (Depth.kk l - H) (by omega)).Rb * wLevH SB.bank hl H +
           (SB.bank hl (Depth.kk l - H) (by omega)).Rb * wLevH SB.bank hl H + 1)) : ι :=
  W.scr (.inr (.inr (.inr (.inl (.inr (.inl q))))))
/-- `extCorr` DFS accumulator `acc`. -/
def corrAcc : ι := W.scr (.inr (.inr (.inr (.inl (.inr (.inr (.inl ())))))))
/-- `extCorr` mask word `c`. -/
def corrC
    (k : Fin ((SB.bank hl (Depth.kk l - H) (by omega)).Rb * wLevH SB.bank hl H +
              (SB.bank hl (Depth.kk l - H) (by omega)).Rb * wLevH SB.bank hl H)) : ι :=
  W.scr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl k))))))))
/-- `extCorr` scalar correction bit `c₀`. -/
def corrC0 : ι := W.scr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr ()))))))))
/-- Child retained indicator wires `gChild`. -/
def gChild (ry : Bits (Fin Lr) × Bits (Fin (LinP + addrExp l H))) : ι :=
  W.scr (.inr (.inr (.inr (.inr (.inl ry)))))
/-- Single scalar ancilla `tmp` for `gChildBuild`. -/
def tmp : ι := W.scr (.inr (.inr (.inr (.inr (.inr ())))))

/-- Combined outer label `labX : Fin (Lr + Lc + LinP) → ι` matching `ExtRead.{labR,labC,labIn}`. -/
def labX (i : Fin (Lr + Lc + LinP)) : ι :=
  Fin.addCases (Fin.addCases W.labR W.labC) W.labInP i

/-- Combined child internal label `Fin (LinP + addrExp l H) → ι`. -/
def labInCh (i : Fin (LinP + addrExp l H)) : ι :=
  Fin.append W.labInP (addrReg l H W.addr) i

/-- Combined child label `Fin (Lr + Lc + (LinP + addrExp l H)) → ι`. -/
def labChild (i : Fin (Lr + Lc + (LinP + addrExp l H))) : ι :=
  Fin.addCases (Fin.addCases W.labR W.labC) W.labInCh i

/-- Parent register reindexed to `B.Rb * w + B.Rb * w` via `wLevH_succ`. -/
noncomputable def rParentB
    (i : Fin ((SB.bank hl (Depth.kk l - H) (by omega)).Rb * wLevH SB.bank hl H +
              (SB.bank hl (Depth.kk l - H) (by omega)).Rb * wLevH SB.bank hl H)) : ι :=
  W.rParent (finCongr
    (congrArg₂ (· + ·) (wLevH_succ SB.bank hl hH1 hH).symm (wLevH_succ SB.bank hl hH1 hH).symm) i)

lemma labX_injective : Function.Injective W.labX := by
  intro i j hij
  revert hij
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i <;>
    refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j <;> intro hij
  · simp only [labX, Fin.addCases_left] at hij
    revert hij
    refine Fin.addCases (fun ir => ?_) (fun ic => ?_) i1 <;>
      refine Fin.addCases (fun jr => ?_) (fun jc => ?_) j1 <;> intro hij
    · simp only [Fin.addCases_left] at hij
      have := W.inj hij; simp only [labR, Sum.inl.injEq] at this; subst this; rfl
    · simp only [Fin.addCases_left, Fin.addCases_right] at hij
      exact absurd hij (W.ne_of (by simp))
    · simp only [Fin.addCases_left, Fin.addCases_right] at hij
      exact absurd hij (W.ne_of (by simp))
    · simp only [Fin.addCases_right] at hij
      have := W.inj hij; simp only [labC, Sum.inl.injEq, Sum.inr.injEq] at this; subst this; rfl
  · simp only [labX, Fin.addCases_left, Fin.addCases_right] at hij
    revert hij
    refine Fin.addCases (fun ir => ?_) (fun ic => ?_) i1 <;> intro hij
    · simp only [Fin.addCases_left] at hij; exact absurd hij (W.ne_of (by simp))
    · simp only [Fin.addCases_right] at hij; exact absurd hij (W.ne_of (by simp))
  · simp only [labX, Fin.addCases_left, Fin.addCases_right] at hij
    revert hij
    refine Fin.addCases (fun jr => ?_) (fun jc => ?_) j1 <;> intro hij
    · simp only [Fin.addCases_left] at hij; exact absurd hij (W.ne_of (by simp))
    · simp only [Fin.addCases_right] at hij; exact absurd hij (W.ne_of (by simp))
  · simp only [labX, Fin.addCases_right] at hij
    have := W.inj hij; simp only [labInP, Sum.inl.injEq, Sum.inr.injEq] at this; subst this; rfl

lemma labX_mem_ext (i : Fin (Lr + Lc + LinP)) :
    ∃ x : Fin Lr ⊕ Fin Lc ⊕ Fin LinP, W.labX i = W.e (.inl (.inl x)) := by
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
  · refine Fin.addCases (fun ir => ⟨.inl ir, ?_⟩) (fun ic => ⟨.inr (.inl ic), ?_⟩) i1
    · simp [labX, labR]
    · simp [labX, labC]
  · exact ⟨.inr (.inr i2), by simp [labX, labInP]⟩

lemma labX_ne_of_not_lbl {d : PackSupDom SB hl H hH1 hH Lr Lc LinP}
    (hd : ∀ x, d ≠ .inl (.inl x)) (i : Fin (Lr + Lc + LinP)) : W.labX i ≠ W.e d := by
  obtain ⟨x, hx⟩ := W.labX_mem_ext i
  rw [hx]
  exact W.ne_of (fun h => hd x h.symm)

lemma labR_comp_labX (z : Bits ι) : Prop21.labR (z ∘ W.labX) = z ∘ W.labR := by
  funext i; simp [Prop21.labR, labX]

lemma labC_comp_labX (z : Bits ι) : Prop21.labC (z ∘ W.labX) = z ∘ W.labC := by
  funext i; simp [Prop21.labC, labX]

lemma labIn_comp_labX (z : Bits ι) : Prop21.labIn (z ∘ W.labX) = z ∘ W.labInP := by
  funext i; simp [Prop21.labIn, labX]

lemma labColReg_labX : labColReg W.labX = W.labC := by
  funext i; simp [labColReg, labX]

lemma labR_comp_labChild (z : Bits ι) : Prop21.labR (z ∘ W.labChild) = z ∘ W.labR := by
  funext i; simp [Prop21.labR, labChild]

lemma labC_comp_labChild (z : Bits ι) : Prop21.labC (z ∘ W.labChild) = z ∘ W.labC := by
  funext i; simp [Prop21.labC, labChild]

lemma labIn_comp_labChild (z : Bits ι) :
    Prop21.labIn (z ∘ W.labChild) = Fin.append (z ∘ W.labInP) (z ∘ addrReg l H W.addr) := by
  funext i
  simp only [Prop21.labIn, labChild, Function.comp_apply, Fin.addCases_right, labInCh]
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- Placement of `Supply.Wires` inside `W`. -/
def supW :
    Supply.Wires ι ((Lr + Lc + LinP) + Mgrp l (Depth.kk l - H))
      (qSz l (Depth.kk l - H)) (nTrH hl H) (wLevH SB.bank hl H) where
  e
    | .inl i => Fin.addCases W.labX W.indG i
    | .inr r => W.regNL r
  inj := by
    rintro (i | r) (i' | r') h
    · revert h
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
        refine Fin.addCases (fun b => ?_) (fun b => ?_) i' <;> intro h
      · simp only [Fin.addCases_left] at h; rw [W.labX_injective h]
      · simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h (W.labX_ne_of_not_lbl (by simp) a)
      · simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h.symm (W.labX_ne_of_not_lbl (by simp) b)
      · simp only [Fin.addCases_right] at h
        have := W.inj h; simp only [indG, scr, Sum.inr.injEq, Sum.inl.injEq] at this
        rw [this]
    · revert h
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> intro h
      · simp only [Fin.addCases_left] at h
        exact absurd h (W.labX_ne_of_not_lbl (by simp) a)
      · simp only [Fin.addCases_right] at h
        exact absurd h (W.ne_of (by simp))
    · revert h
      refine Fin.addCases (fun b => ?_) (fun b => ?_) i' <;> intro h
      · simp only [Fin.addCases_left] at h
        exact absurd h.symm (W.labX_ne_of_not_lbl (by simp) b)
      · simp only [Fin.addCases_right] at h
        exact absurd h (W.ne_of (by simp))
    · have := W.inj h; simp only [regNL, scr, Sum.inr.injEq, Sum.inl.injEq] at this
      rw [this]

@[simp] lemma supW_labX [Fintype ι] [DecidableEq ι] (i : Fin (Lr + Lc + LinP)) :
    W.supW.labX i = W.labX i := by
  simp [Supply.Wires.labX, Supply.Wires.lab, supW]

@[simp] lemma supW_indG [Fintype ι] [DecidableEq ι] (a : Fin (Mgrp l (Depth.kk l - H))) :
    W.supW.indG a = W.indG a := by
  simp [Supply.Wires.indG, Supply.Wires.lab, supW]

@[simp] lemma supW_e_inr
    (r : Supply.RegNL (qSz l (Depth.kk l - H)) (nTrH hl H) (wLevH SB.bank hl H)) :
    W.supW.e (.inr r) = W.regNL r := rfl

/-- Placement of the bank gadget `Bank.BatchW` inside `W`. -/
noncomputable def bankMap :
    Bank.BatchW (hEv l (Depth.kk l - H)) (fun _ => wLevH SB.bank hl H)
      (Mgrp l (Depth.kk l - H)) (SB.bank hl (Depth.kk l - H) (by omega)).Rb
      (wLevH SB.bank hl H) (hEv l (Depth.kk l - H)) 0
      (Bank.BatchW.ancN (SB.bank hl (Depth.kk l - H) (by omega)).rt.k
        (SB.bank hl (Depth.kk l - H) (by omega)).Rb) → ι
  | .portA e i => W.regNL (.inr (.inr (.inr (.inr (.inr (.inr
      ((evEH hl hH1 hH e).1, (evEH hl hH1 hH e).2, Fin.castAdd (wLevH SB.bank hl H) i)))))))
  | .portB e i => W.regNL (.inr (.inr (.inr (.inr (.inr (.inr
      ((evEH hl hH1 hH e).1, (evEH hl hH1 hH e).2, Fin.natAdd (wLevH SB.bank hl H) i)))))))
  | .ind a => W.indG a
  | .tA t i => W.bankTA (t, i)
  | .tB t i => W.bankTB (t, i)
  | .iL _ k => k.elim0
  | .iR _ k => k.elim0
  | .bL r i => W.bankBL (r, i)
  | .bR r i => W.bankBR (r, i)
  | .anc g => W.bankAnc g

lemma bankMap_injective : Function.Injective W.bankMap := by
  intro x y hxy
  cases x with
  | iL _ k => exact k.elim0
  | iR _ k => exact k.elim0
  | portA e i =>
    cases y with
    | iL _ k => exact k.elim0
    | iR _ k => exact k.elim0
    | portA e' i' =>
      have h := W.inj hxy
      simp only [bankMap, regNL, scr, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      obtain rfl := evEH_inj hl hH1 hH h1 h2
      obtain rfl : i = i' := Fin.ext (by simpa using congrArg Fin.val h3)
      rfl
    | portB e' i' =>
      have h := W.inj hxy
      simp only [bankMap, regNL, scr, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      exact absurd h.2.2 (Supply.castAdd_ne_natAdd _ _)
    | _ =>
      have h := W.inj hxy
      simp [bankMap, regNL, indG, bankTA, bankTB, bankBL, bankBR, bankAnc, scr] at h
  | portB e i =>
    cases y with
    | iL _ k => exact k.elim0
    | iR _ k => exact k.elim0
    | portA e' i' =>
      have h := W.inj hxy
      simp only [bankMap, regNL, scr, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      exact absurd h.2.2.symm (Supply.castAdd_ne_natAdd _ _)
    | portB e' i' =>
      have h := W.inj hxy
      simp only [bankMap, regNL, scr, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      obtain rfl := evEH_inj hl hH1 hH h1 h2
      obtain rfl : i = i' := Fin.ext (by simpa using congrArg Fin.val h3)
      rfl
    | _ =>
      have h := W.inj hxy
      simp [bankMap, regNL, indG, bankTA, bankTB, bankBL, bankBR, bankAnc, scr] at h
  | _ =>
    cases y with
    | iL _ k => exact k.elim0
    | iR _ k => exact k.elim0
    | _ =>
      have h := W.inj hxy
      simp_all [bankMap, regNL, indG, bankTA, bankTB, bankBL, bankBR, bankAnc, scr]

lemma bankMap_scr (b) (hA : ∀ e i, b ≠ Bank.BatchW.portA e i)
    (hB : ∀ e i, b ≠ Bank.BatchW.portB e i) (hI : ∀ a, b ≠ Bank.BatchW.ind a)
    (x) : W.bankMap b ≠ W.supW.e x := by
  cases b with
  | portA e i => exact absurd rfl (hA e i)
  | portB e i => exact absurd rfl (hB e i)
  | ind a => exact absurd rfl (hI a)
  | iL _ k => exact k.elim0
  | iR _ k => exact k.elim0
  | tA t i | tB t i | bL r i | bR r i | anc g =>
    rcases x with idx | r
    · refine Fin.addCases (fun j => ?_) (fun a => ?_) idx
      · simp only [supW, Fin.addCases_left, bankMap]
        exact (W.labX_ne_of_not_lbl (by simp) j).symm
      · simp only [supW, Fin.addCases_right, bankMap]
        exact W.ne_of (by simp)
    · simp only [supW, bankMap]
      exact W.ne_of (by simp)

lemma bankMap_ne_ext (b) {d : PackSupExt SB hl H Lr Lc LinP} : W.bankMap b ≠ W.e (.inl d) := by
  cases b with
  | iL _ k => exact k.elim0
  | iR _ k => exact k.elim0
  | _ => simp only [bankMap]; exact W.ne_of (by simp)

lemma bankMap_ne_corr (b) {c} :
    W.bankMap b ≠ W.scr (.inr (.inr (.inr c))) := by
  cases b with
  | iL _ k => exact k.elim0
  | iR _ k => exact k.elim0
  | _ => simp only [bankMap]; exact W.ne_of (by simp)

lemma bankMap_ne_rParentB (b) (i) : W.bankMap b ≠ W.rParentB i := W.bankMap_ne_ext b

lemma rParentB_outside [Fintype ι] [DecidableEq ι] : W.supW.Outside W.rParentB :=
  fun _ _ => W.ne_of (by simp)

lemma feedWires [Fintype ι] [DecidableEq ι] :
    FeedWires W.rParentB (Bank.BatchW.bankReg W.bankMap) W.supW.labX where
  hr := fun i j h => by
    have h1 := W.inj h
    simp only [rParentB, rParent, Sum.inl.injEq, Sum.inr.injEq] at h1
    exact (finCongr (congrArg₂ (· + ·) (wLevH_succ SB.bank hl hH1 hH).symm
      (wLevH_succ SB.bank hl hH1 hH).symm)).injective h1
  hro := fun i j h => by
    obtain ⟨b, hb⟩ := Supply.bankReg_mem W.bankMap j
    exact W.bankMap_ne_rParentB b i (hb.symm.trans h.symm)
  hlr := fun i j => by
    rw [W.supW_labX]
    exact W.labX_ne_of_not_lbl (by simp) i

lemma extReadWires :
    ExtReadWires W.gP (labColReg W.labX) W.corrEC W.corrW W.corrAcc
      (wordDst W.corrC W.corrC0) where
  hec := fun _ _ h => by have := W.inj h; simpa [corrEC, scr] using this
  hW := fun _ _ h => by have := W.inj h; simpa [corrW, scr] using this
  hdst := fun i j h => by
    revert h
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro h
    · rfl
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · have h1 := W.inj h
      simp only [wordDst, Fin.cons_succ, corrC, scr, Sum.inr.injEq, Sum.inl.injEq] at h1
      exact congrArg Fin.succ (Fin.ext (congrArg Fin.val h1))
  hlc_ec := fun _ _ => by rw [W.labColReg_labX]; exact W.ne_of (by simp)
  hg_ec := fun _ _ => W.ne_of (by simp)
  hg_W := fun _ _ => W.ne_of (by simp)
  hg_acc := fun _ => W.ne_of (by simp)
  hg_dst := fun _ k => by refine Fin.cases (W.ne_of (by simp)) (fun _ => W.ne_of (by simp)) k
  hlc_dst := fun _ k => by
    rw [W.labColReg_labX]
    exact Fin.cases (W.ne_of (by simp)) (fun _ => W.ne_of (by simp)) k
  hec_W := fun _ _ => W.ne_of (by simp)
  hec_acc := fun _ => W.ne_of (by simp)
  hec_dst := fun _ k => Fin.cases (W.ne_of (by simp)) (fun _ => W.ne_of (by simp)) k
  hW_acc := fun _ => W.ne_of (by simp)
  hW_dst := fun _ k => Fin.cases (W.ne_of (by simp)) (fun _ => W.ne_of (by simp)) k
  hacc_dst := fun k => Fin.cases (W.ne_of (by simp)) (fun _ => W.ne_of (by simp)) k

lemma indep_goodExt_bank :
    Parity.Indep (fun v => ∃ x, W.bankMap x = v)
      (GoodExt W.labX W.gP W.corrEC W.corrW W.corrAcc W.corrC W.corrC0) := by
  intro z z' hzz
  have hl : z ∘ W.labX = z' ∘ W.labX := funext fun i => hzz _ fun ⟨b, hb⟩ => by
    obtain ⟨x, hx⟩ := W.labX_mem_ext i
    rw [hx] at hb; exact W.bankMap_ne_ext b hb
  have hg : ∀ p, z (W.gP p) = z' (W.gP p) := fun p => hzz _ fun ⟨b, hb⟩ => W.bankMap_ne_ext b hb
  have hec : ∀ c, z (W.corrEC c) = z' (W.corrEC c) := fun c =>
    hzz _ fun ⟨b, hb⟩ => W.bankMap_ne_corr b hb
  have hW : ∀ q, z (W.corrW q) = z' (W.corrW q) := fun q =>
    hzz _ fun ⟨b, hb⟩ => W.bankMap_ne_corr b hb
  have hacc : z W.corrAcc = z' W.corrAcc := hzz _ fun ⟨b, hb⟩ => W.bankMap_ne_corr b hb
  have hc : ∀ k, z (W.corrC k) = z' (W.corrC k) := fun k =>
    hzz _ fun ⟨b, hb⟩ => W.bankMap_ne_corr b hb
  have hc0 : z W.corrC0 = z' W.corrC0 := hzz _ fun ⟨b, hb⟩ => W.bankMap_ne_corr b hb
  simp only [GoodExt, hl, hg, hec, hW, hacc, hc, hc0]

lemma indep_goodExt_own [Fintype ι] [DecidableEq ι] :
    Parity.Indep W.supW.Own
      (GoodExt W.labX W.gP W.corrEC W.corrW W.corrAcc W.corrC W.corrC0) := by
  intro z z' hzz
  have hl : z ∘ W.labX = z' ∘ W.labX := funext fun i => hzz _ fun ⟨a, ha⟩ =>
    W.labX_ne_of_not_lbl (by simp) i ha.symm
  have hg : ∀ p, z (W.gP p) = z' (W.gP p) := fun p => hzz _ fun ⟨a, ha⟩ => W.ne_of (by simp) ha
  have hec : ∀ c, z (W.corrEC c) = z' (W.corrEC c) := fun c =>
    hzz _ fun ⟨a, ha⟩ => W.ne_of (by simp) ha
  have hW : ∀ q, z (W.corrW q) = z' (W.corrW q) := fun q =>
    hzz _ fun ⟨a, ha⟩ => W.ne_of (by simp) ha
  have hacc : z W.corrAcc = z' W.corrAcc := hzz _ fun ⟨a, ha⟩ => W.ne_of (by simp) ha
  have hc : ∀ k, z (W.corrC k) = z' (W.corrC k) := fun k =>
    hzz _ fun ⟨a, ha⟩ => W.ne_of (by simp) ha
  have hc0 : z W.corrC0 = z' W.corrC0 := hzz _ fun ⟨a, ha⟩ => W.ne_of (by simp) ha
  simp only [GoodExt, hl, hg, hec, hW, hacc, hc, hc0]

lemma labChild_ne_yW [Fintype ι] [DecidableEq ι] (i : Fin (Lr + Lc + (LinP + addrExp l H)))
    (c : Fin (nTrH hl H)) (d : Fin 3) (β : Fin (wLevH SB.bank hl H + wLevH SB.bank hl H)) :
    W.labChild i ≠ W.supW.yW c d β := by
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
  · simp only [labChild, Fin.addCases_left]
    refine Fin.addCases (fun ir => ?_) (fun ic => ?_) i1 <;>
      simp only [Fin.addCases_left, Fin.addCases_right] <;> exact W.ne_of (by simp)
  · simp only [labChild, Fin.addCases_right, labInCh]
    refine Fin.addCases (fun i3 => ?_) (fun i4 => ?_) i2 <;>
      simp only [Fin.append_left, Fin.append_right, addrReg] <;> exact W.ne_of (by simp)

/-- Clean condition on all local scratch wires of `PackSupWires`. -/
def CleanScr (z : Bits ι) : Prop :=
  ∀ s : PackSupScr SB hl H hH1 hH Lr Lc LinP, z (W.scr s) = false

lemma cleanScr_supClean [Fintype ι] [DecidableEq ι] {z : Bits ι} (hz : W.CleanScr z) :
    W.supW.Clean z :=
  ⟨fun _ => hz _, fun _ => hz _, fun _ => hz _, fun _ => hz _, fun _ _ _ => hz _⟩

lemma cleanScr_bankClean {z : Bits ι} (hz : W.CleanScr z) :
    Bank.BatchW.Clean (z ∘ W.bankMap) :=
  ⟨fun _ _ => hz _, fun _ _ => hz _, fun _ k => k.elim0, fun _ k => k.elim0,
   fun _ _ => hz _, fun _ _ => hz _, fun _ => hz _⟩

lemma cleanScr_yW [Fintype ι] [DecidableEq ι] {z : Bits ι} (hz : W.CleanScr z) (c d β) :
    z (W.supW.yW c d β) = false := hz _

lemma cleanScr_pI [Fintype ι] [DecidableEq ι] {z : Bits ι} (hz : W.CleanScr z) (s) :
    z (W.supW.pI s) = false := hz _

lemma cleanScr_indG {z : Bits ι} (hz : W.CleanScr z) (a) : z (W.indG a) = false := hz _

lemma cleanScr_gChild {z : Bits ι} (hz : W.CleanScr z) (ry) : z (W.gChild ry) = false := hz _

lemma cleanScr_tmp {z : Bits ι} (hz : W.CleanScr z) : z W.tmp = false := hz _

lemma cleanScr_goodExt {z : Bits ι} (hz : W.CleanScr z)
    (hg : ∀ r a, z (W.gP (r, a)) = decide (z ∘ W.labR = r ∧ z ∘ W.labInP = a)) :
    GoodExt W.labX W.gP W.corrEC W.corrW W.corrAcc W.corrC W.corrC0 z :=
  ⟨fun r a => by rw [W.labR_comp_labX, W.labIn_comp_labX]; exact hg r a,
   fun _ => hz _, fun _ => hz _, hz _, fun _ => hz _, hz _⟩

lemma packChildMat_eq
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Mgrp l (Depth.kk l - H)) →
      Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) →
      Fin (nTrH hl H) → Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2))
    (z : Bits ι) (c : Fin (nTrH hl H)) :
    packChildMat SB hl hH G c (z ∘ W.labChild) =
      G (z ∘ W.labX) (encGrp l (Depth.kk l - H) (z ∘ grpReg hl hH W.addr))
        (encEnt l (Depth.kk l - H) (z ∘ entReg hl hH W.addr)) c := by
  unfold packChildMat
  have hux : joinRCI (Prop21.labR (z ∘ W.labChild)) (Prop21.labC (z ∘ W.labChild))
      (fun i => Prop21.labIn (z ∘ W.labChild) (Fin.castAdd (addrExp l H) i)) = z ∘ W.labX := by
    rw [W.labR_comp_labChild, W.labC_comp_labChild, W.labIn_comp_labChild]
    have hpre : (fun i => Fin.append (z ∘ W.labInP) (z ∘ addrReg l H W.addr)
        (Fin.castAdd (addrExp l H) i)) = z ∘ W.labInP := by
      funext i; simp [Fin.append_left]
    rw [hpre, ← W.labR_comp_labX, ← W.labC_comp_labX, ← W.labIn_comp_labX, joinRCI_lab]
  have hsuf : (fun i => Prop21.labIn (z ∘ W.labChild) (Fin.natAdd LinP i)) =
      z ∘ addrReg l H W.addr := by
    rw [W.labIn_comp_labChild]
    funext i; simp [Fin.append_right]
  dsimp only
  rw [hux, hsuf, bitsToGE_addrReg hl hH W.addr z]

/-- Elementary `extCorr` correction for the packed parent bank consumption. -/
noncomputable def packCorr [DecidableEq ι]
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Mgrp l (Depth.kk l - H)) →
      Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) →
      Fin (nTrH hl H) → Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2)) :
    Bits (Fin ((SB.bank hl (Depth.kk l - H) (by omega)).Rb * wLevH SB.bank hl H +
               (SB.bank hl (Depth.kk l - H) (by omega)).Rb * wLevH SB.bank hl H)) →
      List (Gate ι) :=
  extCorr W.gP W.labX W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
    (Bank.BatchW.bankReg W.bankMap) (fun u => Parity.blockQ (packBankMat SB hl hH1 hH G u))

/-- Raw (unlegalized) packed supply prefix: Hadamards on all `3 * nTrH hl H` child slots followed
by `Supply.Wires.circ` with `Supply.packedFeed` and `extCorr`. -/
noncomputable def packedSupplyRaw [Fintype ι] [DecidableEq ι]
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Mgrp l (Depth.kk l - H)) →
      Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) →
      Fin (nTrH hl H) → Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2)) :
    Circ ι :=
  (Circ.ofList W.supW.hY).seq
    (W.supW.circ
      (Supply.packedFeed
        (Bank.oneTile (hEv l (Depth.kk l - H)) (wLevH SB.bank hl H) (wLevH_pos SB.bank hl H))
        (SB.bank hl (Depth.kk l - H) (by omega)).m
        (SB.bank hl (Depth.kk l - H) (by omega)).rt
        W.bankMap W.rParentB (W.packCorr G)))

/-- **Locally legalized packed supply prefix** (`Circ.legal` applied ONLY here, NEVER on the
child!). -/
noncomputable def packedSupplyCirc [Fintype ι] [DecidableEq ι]
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Mgrp l (Depth.kk l - H)) →
      Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) →
      Fin (nTrH hl H) → Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2)) :
    Circ ι :=
  Circ.legal (W.packedSupplyRaw G)

/-- **Records of the locally legalized packed supply prefix:** consumes one parent pending phase
state on `W.rParent` of width `wLevH SB.bank hl (H + 1)` and produces `Select.SwapPend.pendAll`
on all `3 * nTrH hl H` child slots `W.supW.yW`, with exact record weights
`teleWeights (wLevH SB.bank hl (H + 1))`. -/
theorem records_packedSupplyCirc [Fintype ι] [DecidableEq ι]
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Mgrp l (Depth.kk l - H)) →
      Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) →
      Fin (nTrH hl H) → Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      W.supW.Clean z ∧
      Bank.BatchW.Clean (z ∘ W.bankMap) ∧
      (∀ i, z (W.indG i) = decide (i = encGrp l (Depth.kk l - H) (z ∘ grpReg hl hH W.addr))) ∧
      (∀ s, z (W.supW.pI s) = decide (s = encEnt l (Depth.kk l - H) (z ∘ entReg hl hH W.addr))) ∧
      z ∘ W.rParent = bzero ∧
      GoodExt W.labX W.gP W.corrEC W.corrW W.corrAcc W.corrC W.corrC0 z) :
    RecordsAre (W.packedSupplyCirc G)
      (pendOne W.labX W.rParent (fun u => Parity.blockQ (packParentMat SB hl hH1 hH G u)) * E)
      (pendAll W.labChild W.supW.yW
        (fun u c _ => Parity.blockQ (packChildMat SB hl hH G c u)) * E)
      1 (teleWeights (wLevH SB.bank hl (H + 1))) := by
  have hcorr : CorrValid (W.packCorr G) W.supW.labX (Bank.BatchW.bankReg W.bankMap)
      (fun u => Parity.blockQ (packBankMat SB hl hH1 hH G u))
      (GoodExt W.labX W.gP W.corrEC W.corrW W.corrAcc W.corrC W.corrC0) := by
    have hlab : W.supW.labX = W.labX := funext W.supW_labX
    rw [hlab]
    exact extRead_corrValid W.extReadWires
      (fun i j => by
        obtain ⟨b, hb⟩ := Supply.bankReg_mem W.bankMap j
        rw [hb]; exact (W.bankMap_ne_corr b).symm)
      (fun j => by
        obtain ⟨b, hb⟩ := Supply.bankReg_mem W.bankMap j
        rw [hb]; exact (W.bankMap_ne_corr b).symm)
      (fun u => Parity.blockQ (packBankMat SB hl hH1 hH G u))
  have hrec := W.supW.records_packed_slots (evEH hl hH1 hH) G
    (Bank.oneTile (hEv l (Depth.kk l - H)) (wLevH SB.bank hl H) (wLevH_pos SB.bank hl H))
    (SB.bank hl (Depth.kk l - H) (by omega)).m
    (SB.bank hl (Depth.kk l - H) (by omega)).hm
    (SB.bank hl (Depth.kk l - H) (by omega)).rt
    (SB.bank hl (Depth.kk l - H) (by omega)).hrt
    (wLevH_pos SB.bank hl H)
    W.bankMap_injective (fun _ _ => rfl) (fun _ _ => rfl) (fun a => (W.supW_indG a).symm)
    W.bankMap_scr W.bankMap_ne_rParentB W.rParentB_outside W.feedWires
    hcorr W.indep_goodExt_bank W.indep_goodExt_own
    (packChildMat SB hl hH G) (fun _ => W.labChild) (fun _ i c' d β => W.labChild_ne_yW i c' d β)
    (List.Perm.refl (Supply.Wires.allSlots (nTrH hl H))) (E := E)
    (fun z k hz => by
      obtain ⟨hClean, hBclean, hG, hP, hr0, hExt⟩ := hE z k hz
      have hr0B : z ∘ W.rParentB = bzero := by
        funext i; exact congrFun hr0 _
      have hBG : Bank.BatchW.Good (z ∘ W.bankMap) :=
        ⟨hBclean, encGrp l (Depth.kk l - H) (z ∘ grpReg hl hH W.addr), fun a => hG a⟩
      refine ⟨⟨⟨hClean, _, hP⟩, hr0B, hExt, hBG⟩,
        encGrp l (Depth.kk l - H) (z ∘ grpReg hl hH W.addr),
        encEnt l (Depth.kk l - H) (z ∘ entReg hl hH W.addr),
        fun a => by rw [W.supW_indG]; exact hG a, hP,
        fun c => by
          have hlab : z ∘ W.supW.labX = z ∘ W.labX := funext fun i => congrArg z (W.supW_labX i)
          rw [hlab, W.packChildMat_eq G z c]⟩)
  have hrecL := RecordsAre.legal_iff.2 hrec
  have hw := wLevH_succ SB.bank hl hH1 hH
  have htele : teleWeights ((SB.bank hl (Depth.kk l - H) (by omega)).Rb * wLevH SB.bank hl H) =
      teleWeights (wLevH SB.bank hl (H + 1)) := congrArg teleWeights hw.symm
  have hin : selQ W.supW.labX W.rParentB
      (fun u => Parity.blockQ (Bank.BatchW.Fhat
        (Bank.oneTile (hEv l (Depth.kk l - H)) (wLevH SB.bank hl H) (wLevH_pos SB.bank hl H))
        (SB.bank hl (Depth.kk l - H) (by omega)).m
        (Supply.bankData (evEH hl hH1 hH) G u))) *
      Circ.listOp (Circ.hReg W.rParentB) =
      pendOne W.labX W.rParent (fun u => Parity.blockQ (packParentMat SB hl hH1 hH G u)) := by
    have hlab : W.supW.labX = W.labX := funext W.supW_labX
    rw [hlab]
    exact pendOne_cast hw.symm W.labX W.rParent (packBankMat SB hl hH1 hH G)
  have hout : ((Supply.Wires.allSlots (nTrH hl H)).map fun cd =>
      W.supW.pendC (packChildMat SB hl hH G cd.1) W.labChild cd).prod =
      pendAll W.labChild W.supW.yW (fun u c _ => Parity.blockQ (packChildMat SB hl hH G c u)) := by
    refine pendAll_eq_perm
      (fun c₁ d₁ β₁ c₂ d₂ β₂ h => by
        have h' := W.supW.inj h
        simp only [Supply.Wires.yW, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h'
        exact ⟨h'.1, h'.2.1, h'.2.2⟩)
      (fun i c d β => W.labChild_ne_yW i c d β)
      (fun u c _ => Parity.blockQ (packChildMat SB hl hH G c u))
      (List.Perm.refl (Supply.Wires.allSlots (nTrH hl H)))
  rw [hin, hout, htele] at hrecL
  exact hrecL

/-- Elementary status, exact Toffoli count, and operation count of `packedSupplyCirc`. -/
theorem counts_packedSupplyCirc [Fintype ι] [DecidableEq ι]
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Mgrp l (Depth.kk l - H)) →
      Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) →
      Fin (nTrH hl H) → Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2)) :
    (W.packedSupplyCirc G).Elem ∧
    (W.packedSupplyCirc G).tofCount ≤
      (12 + 4 * SB.C_anc) * wLevH SB.bank hl (H + 1) +
        (4 * wLevH SB.bank hl (H + 1) + 6) * 2 ^ Lc ∧
    ((W.packedSupplyCirc G).opCount : ℝ) ≤
      (36 * (qSz l (Depth.kk l - H) : ℝ) ^ 2 +
        (126 + 36 * (SB.C_anc : ℝ)) * (wLevH SB.bank hl (H + 1) : ℝ) +
        6 * (SB.C_anc : ℝ) * ((SB.bank hl (Depth.kk l - H) (by omega)).Rb : ℝ) *
          (Mgrp l (Depth.kk l - H) : ℝ) + 9) +
      120 * ((6 * wLevH SB.bank hl (H + 1) + 4 : ℕ) : ℝ) * (2 : ℝ) ^ Lc +
      96 * ((3 * (2 * wLevH SB.bank hl (H + 1) + 1) : ℕ) : ℝ) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ LinP) := by
  let j := Depth.kk l - H
  have hj : j < Depth.kk l := by omega
  let B := SB.bank hl j hj
  let w := wLevH SB.bank hl H
  let wP := wLevH SB.bank hl (H + 1)
  have hwP : wP = B.Rb * w := wLevH_succ SB.bank hl hH1 hH
  let mP := B.Rb * w + B.Rb * w
  have hmP : mP = 2 * wP := by omega
  let Bcorr : ℕ := Finset.univ.sup (fun s => (W.packCorr G s).length)
  have hBcorr : ∀ s, (W.packCorr G s).length ≤ Bcorr :=
    fun s => Finset.le_sup (f := fun s => (W.packCorr G s).length) (Finset.mem_univ s)
  have hTcorr : ∀ s, ((W.packCorr G s).map Gate.tof).sum ≤ 2 * (2 ^ Lc * (mP + 1) + 2 * 2 ^ Lc) :=
    fun s => tof_extCorr_le W.gP W.labX W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
      (Bank.BatchW.bankReg W.bankMap) (fun u => Parity.blockQ (packBankMat SB hl hH1 hH G u)) s
  have hNcorr : ∀ s, ∀ g ∈ W.packCorr G s, g.NoT :=
    fun s g hg => (extCorr_elem _ W.extReadWires _ s g hg).noT
  obtain ⟨-, -, hElem, hTof, hOp⟩ := W.supW.counts_states_packed
    (Bank.oneTile (hEv l j) w (wLevH_pos SB.bank hl H))
    B.m B.rt W.bankMap W.rParentB (W.packCorr G) hBcorr hTcorr hNcorr
  have hBcorr_real : (Bcorr : ℝ) ≤
      2 * (48 * (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) *
          ((2 : ℝ) ^ LinP * (2 * (wP : ℝ) + 1)) + (2 : ℝ) ^ Lc * (2 * (wP : ℝ) + 1)) +
        10 * (2 : ℝ) ^ Lc * ((2 * (wP : ℝ) + 1) + 1)) +
      3 * (2 * (wP : ℝ) + 1) := by
    have hne : (Finset.univ : Finset (Bits (Fin mP))).Nonempty := ⟨bzero, Finset.mem_univ _⟩
    obtain ⟨s₀, -, hs₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun s => (W.packCorr G s).length)
    have hBeq : Bcorr = (W.packCorr G s₀).length := hs₀
    have hmP_real : ((mP + 1 : ℕ) : ℝ) = 2 * (wP : ℝ) + 1 := by
      exact_mod_cast (show mP + 1 = 2 * wP + 1 by omega)
    rw [hBeq, ← hmP_real]
    exact length_extCorr_le W.gP W.labX W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
      (Bank.BatchW.bankReg W.bankMap) (fun u => Parity.blockQ (packBankMat SB hl hH1 hH G u)) s₀
  have hrt := SB.route_work_le hl j hj
  have hancM := ancN_mul_Mgrp_le SB hl j hj
  have hEvW := hEv_mul_w_le_wP SB hl hH1 hH
  have hTrW := nTrH_mul_w_le_wP SB hl hH1 hH
  have hCopy := copy_tof_le_wP SB hl hH1 hH
  refine ⟨hElem, ?_,
    packSupply_op_arith hwP hOp hrt hancM hEvW hTrW hCopy hBcorr_real⟩
  have hscat : 2 * (2 * (w * (2 * (B.rt.k * 2 ^ B.rt.k) + 3 * B.Rb))) ≤
      4 * SB.C_anc * wP := by
    calc 2 * (2 * (w * (2 * (B.rt.k * 2 ^ B.rt.k) + 3 * B.Rb)))
        ≤ 2 * (2 * (w * (SB.C_anc * B.Rb))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left w hrt))
      _ = 4 * SB.C_anc * (B.Rb * w) := by ring
      _ = 4 * SB.C_anc * wP := by rw [← hwP]
  have htc : 2 * (2 ^ Lc * (mP + 1) + 2 * 2 ^ Lc) = (4 * wP + 6) * 2 ^ Lc := by
    rw [hmP]; ring
  calc (W.packedSupplyCirc G).tofCount
      ≤ 2 * (nTrH hl H * (w + w) * (3 * (qSz l j * qSz l j) + 2 * qSz l j)) +
          (2 * (2 * (w * (2 * (B.rt.k * 2 ^ B.rt.k) + 3 * B.Rb))) +
            2 * (2 ^ Lc * (mP + 1) + 2 * 2 ^ Lc)) := hTof
    _ ≤ 12 * wP + (4 * SB.C_anc * wP + (4 * wP + 6) * 2 ^ Lc) := by
          rw [← htc]
          exact Nat.add_le_add hCopy (Nat.add_le_add_right hscat _)
    _ = (12 + 4 * SB.C_anc) * wP + (4 * wP + 6) * 2 ^ Lc := by ring

end PackSupWires

end PackedSupply

/-! ### Section 4: Child indicator update (`gChildBuild`, 1 clean scalar ancilla `tmp`) -/

section GChildBuild

variable {ι : Type*} {Lr LinP K_addr M q : ℕ}

/-- Wire distinctness assumptions for `gChildBuild`. -/
structure GChildWires (gP : Bits (Fin Lr) × Bits (Fin LinP) → ι)
    (indG : Fin M → ι) (pI : Fin q × Fin q → ι)
    (gChild : Bits (Fin Lr) × Bits (Fin (LinP + K_addr)) → ι) (tmp : ι) : Prop where
  hgChild_inj : Function.Injective gChild
  hgP_indG : ∀ p a, gP p ≠ indG a
  hgP_tmp : ∀ p, gP p ≠ tmp
  hgP_gChild : ∀ p ry, gP p ≠ gChild ry
  hindG_tmp : ∀ a, indG a ≠ tmp
  hindG_gChild : ∀ a ry, indG a ≠ gChild ry
  hpI_tmp : ∀ s, pI s ≠ tmp
  hpI_gChild : ∀ s ry, pI s ≠ gChild ry
  htmp_gChild : ∀ ry, tmp ≠ gChild ry

/-- 3-Toffoli block computing `gChild ry ← gChild ry ⊕ (gP (r, x) ∧ indG a ∧ pI s)` via one
clean scalar ancilla `tmp`, immediately restoring `tmp` to `false`. -/
def gChildBlock (gP : Bits (Fin Lr) × Bits (Fin LinP) → ι)
    (indG : Fin M → ι) (pI : Fin q × Fin q → ι)
    (gChild : Bits (Fin Lr) × Bits (Fin (LinP + K_addr)) → ι) (tmp : ι)
    (eAddr : Bits (Fin K_addr) ≃ Fin M × (Fin q × Fin q))
    (ry : Bits (Fin Lr) × Bits (Fin (LinP + K_addr))) : List (Gate ι) :=
  let x : Bits (Fin LinP) := fun i => ry.2 (Fin.castAdd K_addr i)
  let as := eAddr (fun i => ry.2 (Fin.natAdd LinP i))
  [Gate.toffoli (gP (ry.1, x)) (indG as.1) tmp,
   Gate.toffoli tmp (pI as.2) (gChild ry),
   Gate.toffoli (gP (ry.1, x)) (indG as.1) tmp]

/-- **Child indicator update circuit**: computes `gChild (r, y) = gP (r, x) ∧ indG a ∧ pI s`
for every `(r, y)` using `1` clean scalar ancilla `tmp` (`3` Toffolis per output wire,
`0` extra buffer wires, `gP`, `indG`, `pI` strictly read-only). -/
def gChildBuild (gP : Bits (Fin Lr) × Bits (Fin LinP) → ι)
    (indG : Fin M → ι) (pI : Fin q × Fin q → ι)
    (gChild : Bits (Fin Lr) × Bits (Fin (LinP + K_addr)) → ι) (tmp : ι)
    (eAddr : Bits (Fin K_addr) ≃ Fin M × (Fin q × Fin q)) : List (Gate ι) :=
  (allBits Lr ×ˢ allBits (LinP + K_addr)).flatMap
    (gChildBlock gP indG pI gChild tmp eAddr)

lemma gChildBlock_classical (gP : Bits (Fin Lr) × Bits (Fin LinP) → ι)
    (indG : Fin M → ι) (pI : Fin q × Fin q → ι)
    (gChild : Bits (Fin Lr) × Bits (Fin (LinP + K_addr)) → ι) (tmp : ι)
    (eAddr : Bits (Fin K_addr) ≃ Fin M × (Fin q × Fin q))
    (ry : Bits (Fin Lr) × Bits (Fin (LinP + K_addr))) :
    ∀ g ∈ gChildBlock gP indG pI gChild tmp eAddr ry, Circ.Classical g := by
  intro g hg
  simp only [gChildBlock, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> trivial

lemma gChildBuild_classical (gP : Bits (Fin Lr) × Bits (Fin LinP) → ι)
    (indG : Fin M → ι) (pI : Fin q × Fin q → ι)
    (gChild : Bits (Fin Lr) × Bits (Fin (LinP + K_addr)) → ι) (tmp : ι)
    (eAddr : Bits (Fin K_addr) ≃ Fin M × (Fin q × Fin q)) :
    ∀ g ∈ gChildBuild gP indG pI gChild tmp eAddr, Circ.Classical g := by
  intro g hg
  obtain ⟨ry, -, hgry⟩ := List.mem_flatMap.1 hg
  exact gChildBlock_classical gP indG pI gChild tmp eAddr ry g hgry

lemma gChildBuild_elem {gP : Bits (Fin Lr) × Bits (Fin LinP) → ι}
    {indG : Fin M → ι} {pI : Fin q × Fin q → ι}
    {gChild : Bits (Fin Lr) × Bits (Fin (LinP + K_addr)) → ι} {tmp : ι}
    (hw : GChildWires gP indG pI gChild tmp)
    (eAddr : Bits (Fin K_addr) ≃ Fin M × (Fin q × Fin q)) :
    ∀ g ∈ gChildBuild gP indG pI gChild tmp eAddr, g.Elem := by
  intro g hg
  obtain ⟨ry, -, hgry⟩ := List.mem_flatMap.1 hg
  simp only [gChildBlock, List.mem_cons, List.not_mem_nil, or_false] at hgry
  rcases hgry with rfl | rfl | rfl
  · exact ⟨hw.hgP_indG _ _, hw.hgP_tmp _, hw.hindG_tmp _⟩
  · exact ⟨(hw.hpI_tmp _).symm, hw.htmp_gChild _, hw.hpI_gChild _ _⟩
  · exact ⟨hw.hgP_indG _ _, hw.hgP_tmp _, hw.hindG_tmp _⟩

lemma gChildBuild_frame (gP : Bits (Fin Lr) × Bits (Fin LinP) → ι)
    (indG : Fin M → ι) (pI : Fin q × Fin q → ι)
    (gChild : Bits (Fin Lr) × Bits (Fin (LinP + K_addr)) → ι) (tmp : ι)
    (eAddr : Bits (Fin K_addr) ≃ Fin M × (Fin q × Fin q)) :
    Circ.Frame (gChildBuild gP indG pI gChild tmp eAddr)
      (fun w => (∃ p, gP p = w) ∨ (∃ a, indG a = w) ∨ (∃ s, pI s = w) ∨
        (∃ ry, gChild ry = w) ∨ w = tmp) := by
  intro g hg w hw'
  obtain ⟨ry, -, hgry⟩ := List.mem_flatMap.1 hg
  simp only [gChildBlock, List.mem_cons, List.not_mem_nil, or_false] at hgry
  rcases hgry with rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw'
  · rcases hw' with rfl | rfl | rfl
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rcases hw' with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
  · rcases hw' with rfl | rfl | rfl
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

lemma gChildBuild_targets (gP : Bits (Fin Lr) × Bits (Fin LinP) → ι)
    (indG : Fin M → ι) (pI : Fin q × Fin q → ι)
    (gChild : Bits (Fin Lr) × Bits (Fin (LinP + K_addr)) → ι) (tmp : ι)
    (eAddr : Bits (Fin K_addr) ≃ Fin M × (Fin q × Fin q)) :
    ∀ g ∈ gChildBuild gP indG pI gChild tmp eAddr, ∀ w ∈ g.targets,
      (∃ ry, gChild ry = w) ∨ w = tmp := by
  intro g hg w hw'
  obtain ⟨ry, -, hgry⟩ := List.mem_flatMap.1 hg
  simp only [gChildBlock, List.mem_cons, List.not_mem_nil, or_false] at hgry
  rcases hgry with rfl | rfl | rfl <;>
    simp only [Gate.targets, List.mem_singleton] at hw'
  · exact Or.inr hw'
  · exact Or.inl ⟨ry, hw'.symm⟩
  · exact Or.inr hw'

lemma listFn_gChildBuild_not [Fintype ι] [DecidableEq ι]
    (gP : Bits (Fin Lr) × Bits (Fin LinP) → ι) (indG : Fin M → ι) (pI : Fin q × Fin q → ι)
    (gChild : Bits (Fin Lr) × Bits (Fin (LinP + K_addr)) → ι) (tmp : ι)
    (eAddr : Bits (Fin K_addr) ≃ Fin M × (Fin q × Fin q))
    (z : Bits ι) (v : ι) (hC : ∀ ry, gChild ry ≠ v) (hT : tmp ≠ v) :
    Circ.listFn (gChildBuild gP indG pI gChild tmp eAddr) z v = z v :=
  Circ.listFn_apply_of_not_target z v fun g hg hvt => by
    rcases gChildBuild_targets gP indG pI gChild tmp eAddr g hg v hvt with ⟨ry, h⟩ | h
    · exact hC ry h
    · exact hT h.symm

lemma listFn_gChildBuild_rev_not [Fintype ι] [DecidableEq ι]
    (gP : Bits (Fin Lr) × Bits (Fin LinP) → ι) (indG : Fin M → ι) (pI : Fin q × Fin q → ι)
    (gChild : Bits (Fin Lr) × Bits (Fin (LinP + K_addr)) → ι) (tmp : ι)
    (eAddr : Bits (Fin K_addr) ≃ Fin M × (Fin q × Fin q))
    (z : Bits ι) (v : ι) (hC : ∀ ry, gChild ry ≠ v) (hT : tmp ≠ v) :
    Circ.listFn (gChildBuild gP indG pI gChild tmp eAddr).reverse z v = z v :=
  Circ.listFn_apply_of_not_target z v fun g hg hvt => by
    rcases gChildBuild_targets gP indG pI gChild tmp eAddr g (List.mem_reverse.1 hg) v hvt with
      ⟨ry, h⟩ | h
    · exact hC ry h
    · exact hT h.symm

lemma listFn_gChildBlock [Fintype ι] [DecidableEq ι]
    {gP : Bits (Fin Lr) × Bits (Fin LinP) → ι} {indG : Fin M → ι} {pI : Fin q × Fin q → ι}
    {gChild : Bits (Fin Lr) × Bits (Fin (LinP + K_addr)) → ι} {tmp : ι}
    (hw : GChildWires gP indG pI gChild tmp)
    (eAddr : Bits (Fin K_addr) ≃ Fin M × (Fin q × Fin q))
    (ry : Bits (Fin Lr) × Bits (Fin (LinP + K_addr))) (z : Bits ι) (htmp : z tmp = false) :
    Circ.listFn (gChildBlock gP indG pI gChild tmp eAddr ry) z =
      Function.update z (gChild ry)
        (xor (z (gChild ry))
          (z (gP (ry.1, fun i => ry.2 (Fin.castAdd K_addr i))) &&
           z (indG (eAddr (fun i => ry.2 (Fin.natAdd LinP i))).1) &&
           z (pI (eAddr (fun i => ry.2 (Fin.natAdd LinP i))).2))) := by
  unfold gChildBlock
  dsimp only
  set u := gP (ry.1, fun i => ry.2 (Fin.castAdd K_addr i))
  set v := indG (eAddr (fun i => ry.2 (Fin.natAdd LinP i))).1
  set w := pI (eAddr (fun i => ry.2 (Fin.natAdd LinP i))).2
  set t := gChild ry
  have hut : u ≠ tmp := hw.hgP_tmp _
  have hvt : v ≠ tmp := hw.hindG_tmp _
  have hwt : w ≠ tmp := hw.hpI_tmp _
  have huT : u ≠ t := hw.hgP_gChild _ _
  have hvT : v ≠ t := hw.hindG_gChild _ _
  have hwT : w ≠ t := hw.hpI_gChild _ _
  have htT : tmp ≠ t := hw.htmp_gChild _
  have c1 : ¬(u = tmp ∨ v = tmp) := fun h => h.elim hut hvt
  have c2 : ¬(tmp = t ∨ w = t) := fun h => h.elim htT hwT
  funext y
  simp only [Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id,
    Gate.fn, tofFun, c1, c2, if_false]
  by_cases hyt : y = t
  · subst hyt
    simp only [Function.update_self, Function.update_of_ne htT.symm, Function.update_of_ne hwt,
      Function.update_of_ne hut, Function.update_of_ne hvt, htmp, Bool.false_xor]
  · by_cases hy0 : y = tmp
    · subst hy0
      simp only [Function.update_self, Function.update_of_ne htT, Function.update_of_ne huT,
        Function.update_of_ne hvT, Function.update_of_ne hut, Function.update_of_ne hvt,
        htmp, Bool.false_xor, Bool.xor_self]
    · simp only [Function.update_of_ne hy0, Function.update_of_ne hyt]

private lemma listFn_gChildBuild_list [Fintype ι] [DecidableEq ι]
    {gP : Bits (Fin Lr) × Bits (Fin LinP) → ι} {indG : Fin M → ι} {pI : Fin q × Fin q → ι}
    {gChild : Bits (Fin Lr) × Bits (Fin (LinP + K_addr)) → ι} {tmp : ι}
    (hw : GChildWires gP indG pI gChild tmp)
    (eAddr : Bits (Fin K_addr) ≃ Fin M × (Fin q × Fin q)) :
    ∀ (l : List (Bits (Fin Lr) × Bits (Fin (LinP + K_addr)))), l.Nodup →
      ∀ (z : Bits ι), z tmp = false →
        (∀ ry ∈ l,
          Circ.listFn (l.flatMap (gChildBlock gP indG pI gChild tmp eAddr)) z (gChild ry) =
            xor (z (gChild ry))
              (z (gP (ry.1, fun i => ry.2 (Fin.castAdd K_addr i))) &&
               z (indG (eAddr (fun i => ry.2 (Fin.natAdd LinP i))).1) &&
               z (pI (eAddr (fun i => ry.2 (Fin.natAdd LinP i))).2))) ∧
        (∀ v, (∀ ry ∈ l, gChild ry ≠ v) →
          Circ.listFn (l.flatMap (gChildBlock gP indG pI gChild tmp eAddr)) z v = z v)
  | [], _, _, _ => by simp
  | a :: l, hnd, z, htmp => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hnd
    set z₁ := Circ.listFn (gChildBlock gP indG pI gChild tmp eAddr a) z with hz₁
    have hz₁_eq := listFn_gChildBlock hw eAddr a z htmp
    have hz₁_tmp : z₁ tmp = false := by
      rw [hz₁, hz₁_eq, Function.update_of_ne (hw.htmp_gChild a), htmp]
    obtain ⟨ih1, ih2⟩ := listFn_gChildBuild_list hw eAddr l hl z₁ hz₁_tmp
    simp only [List.flatMap_cons, Circ.listFn_append, Function.comp_apply, ← hz₁]
    refine ⟨fun ry hry => ?_, fun v hv => ?_⟩
    · rcases List.mem_cons.1 hry with rfl | hry'
      · rw [ih2 (gChild ry) (fun b hb h => ha ((hw.hgChild_inj h) ▸ hb)), hz₁, hz₁_eq,
          Function.update_self]
      · have hne : ry ≠ a := fun h => ha (h ▸ hry')
        have hneG : gChild ry ≠ gChild a := fun h => hne (hw.hgChild_inj h)
        rw [ih1 ry hry', hz₁, hz₁_eq, Function.update_of_ne hneG,
          Function.update_of_ne (hw.hgP_gChild _ _),
          Function.update_of_ne (hw.hindG_gChild _ _),
          Function.update_of_ne (hw.hpI_gChild _ _)]
    · rw [ih2 v (fun b hb => hv b (List.mem_cons_of_mem _ hb)), hz₁, hz₁_eq,
        Function.update_of_ne (Ne.symm (hv a List.mem_cons_self))]

/-- **Semantics of `gChildBuild`**: on clean `gChild` and `tmp`, writes
`gChild (r, y) = gP (r, x) ∧ indG a ∧ pI s` and preserves every other wire (including `tmp = 0`
and strictly read-only `gP`, `indG`, `pI`). -/
theorem listFn_gChildBuild [Fintype ι] [DecidableEq ι]
    {gP : Bits (Fin Lr) × Bits (Fin LinP) → ι} {indG : Fin M → ι} {pI : Fin q × Fin q → ι}
    {gChild : Bits (Fin Lr) × Bits (Fin (LinP + K_addr)) → ι} {tmp : ι}
    (hw : GChildWires gP indG pI gChild tmp)
    (eAddr : Bits (Fin K_addr) ≃ Fin M × (Fin q × Fin q))
    (z : Bits ι) (htmp : z tmp = false) (hgC : ∀ ry, z (gChild ry) = false) :
    (∀ ry, Circ.listFn (gChildBuild gP indG pI gChild tmp eAddr) z (gChild ry) =
        (z (gP (ry.1, fun i => ry.2 (Fin.castAdd K_addr i))) &&
         z (indG (eAddr (fun i => ry.2 (Fin.natAdd LinP i))).1) &&
         z (pI (eAddr (fun i => ry.2 (Fin.natAdd LinP i))).2))) ∧
    (∀ v, (∀ ry, gChild ry ≠ v) →
        Circ.listFn (gChildBuild gP indG pI gChild tmp eAddr) z v = z v) := by
  have hnd : (allBits Lr ×ˢ allBits (LinP + K_addr)).Nodup :=
    (nodup_allBits Lr).product (nodup_allBits (LinP + K_addr))
  obtain ⟨h1, h2⟩ := listFn_gChildBuild_list hw eAddr _ hnd z htmp
  refine ⟨fun ry => ?_, fun v hv => h2 v (fun ry _ => hv ry)⟩
  have hmem : ry ∈ allBits Lr ×ˢ allBits (LinP + K_addr) :=
    List.mem_product.2 ⟨mem_allBits Lr ry.1, mem_allBits (LinP + K_addr) ry.2⟩
  rw [gChildBuild, h1 ry hmem, hgC ry, Bool.false_xor]

/-- Reversing `gChildBuild` cleanly restores `gChild`, `tmp`, and every other wire. -/
theorem listFn_gChildBuild_rev [Fintype ι] [DecidableEq ι]
    (gP : Bits (Fin Lr) × Bits (Fin LinP) → ι) (indG : Fin M → ι) (pI : Fin q × Fin q → ι)
    (gChild : Bits (Fin Lr) × Bits (Fin (LinP + K_addr)) → ι) (tmp : ι)
    (eAddr : Bits (Fin K_addr) ≃ Fin M × (Fin q × Fin q)) (z : Bits ι) :
    Circ.listFn (gChildBuild gP indG pI gChild tmp eAddr).reverse
      (Circ.listFn (gChildBuild gP indG pI gChild tmp eAddr) z) = z :=
  Circ.listFn_reverse_apply _ z

/-- Exact gate count of `gChildBuild`: `3 * (2^Lr * 2^(LinP + K_addr))`. -/
lemma length_gChildBuild (gP : Bits (Fin Lr) × Bits (Fin LinP) → ι)
    (indG : Fin M → ι) (pI : Fin q × Fin q → ι)
    (gChild : Bits (Fin Lr) × Bits (Fin (LinP + K_addr)) → ι) (tmp : ι)
    (eAddr : Bits (Fin K_addr) ≃ Fin M × (Fin q × Fin q)) :
    (gChildBuild gP indG pI gChild tmp eAddr).length = 3 * (2 ^ Lr * 2 ^ (LinP + K_addr)) := by
  unfold gChildBuild
  rw [Supply.length_flatMap_const _ _ 3 (fun _ _ => rfl), List.length_product,
    length_allBits, length_allBits]
  ring

/-- Exact Toffoli count of `gChildBuild`: `3 * (2^Lr * 2^(LinP + K_addr))`. -/
lemma tof_gChildBuild (gP : Bits (Fin Lr) × Bits (Fin LinP) → ι)
    (indG : Fin M → ι) (pI : Fin q × Fin q → ι)
    (gChild : Bits (Fin Lr) × Bits (Fin (LinP + K_addr)) → ι) (tmp : ι)
    (eAddr : Bits (Fin K_addr) ≃ Fin M × (Fin q × Fin q)) :
    ((gChildBuild gP indG pI gChild tmp eAddr).map Gate.tof).sum =
      3 * (2 ^ Lr * 2 ^ (LinP + K_addr)) := by
  have h1 : ∀ g ∈ gChildBuild gP indG pI gChild tmp eAddr, g.tof = 1 := by
    intro g hg
    obtain ⟨ry, -, hgry⟩ := List.mem_flatMap.1 hg
    simp only [gChildBlock, List.mem_cons, List.not_mem_nil, or_false] at hgry
    rcases hgry with rfl | rfl | rfl <;> rfl
  rw [Supply.sum_map_eq_length _ _ h1, length_gChildBuild]

/-- Instantiation of `GChildWires` on `PackSupWires`. -/
lemma PackSupWires.gChildWires {SB : ScheduleBanks} {l : ℕ} {hl : 4095 ≤ l} {H : ℕ}
    {hH1 : 1 ≤ H} {hH : H ≤ Depth.kk l} {Lr Lc LinP : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : PackSupWires SB hl H hH1 hH Lr Lc LinP ι) :
    GChildWires W.gP W.indG W.supW.pI W.gChild W.tmp where
  hgChild_inj := fun _ _ h => by have := W.inj h; simpa [PackSupWires.gChild, PackSupWires.scr] using this
  hgP_indG := fun _ _ => W.ne_of (by simp)
  hgP_tmp := fun _ => W.ne_of (by simp)
  hgP_gChild := fun _ _ => W.ne_of (by simp)
  hindG_tmp := fun _ => W.ne_of (by simp)
  hindG_gChild := fun _ _ => W.ne_of (by simp)
  hpI_tmp := fun _ => W.ne_of (by simp)
  hpI_gChild := fun _ _ => W.ne_of (by simp)
  htmp_gChild := fun _ => W.ne_of (by simp)

/-- On one-hot `gP`, `indG`, `pI`, `gChildBuild` writes the exact child one-hot indicators
`GoodG` for `(W.labR, W.labInCh)`. -/
theorem PackSupWires.listFn_gChildBuild_good {SB : ScheduleBanks} {l : ℕ} {hl : 4095 ≤ l} {H : ℕ}
    {hH1 : 1 ≤ H} {hH : H ≤ Depth.kk l} {Lr Lc LinP : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : PackSupWires SB hl H hH1 hH Lr Lc LinP ι) (z : Bits ι)
    (htmp : z W.tmp = false) (hgC : ∀ ry, z (W.gChild ry) = false)
    (hgP : ∀ r x, z (W.gP (r, x)) = decide (z ∘ W.labR = r ∧ z ∘ W.labInP = x))
    (hG : ∀ a, z (W.indG a) = decide (a = encGrp l (Depth.kk l - H) (z ∘ grpReg hl hH W.addr)))
    (hP : ∀ s, z (W.supW.pI s) = decide (s = encEnt l (Depth.kk l - H) (z ∘ entReg hl hH W.addr))) :
    ∀ r y,
      Circ.listFn (gChildBuild W.gP W.indG W.supW.pI W.gChild W.tmp (bitsToGE hl hH)) z
          (W.gChild (r, y)) =
        decide (z ∘ W.labR = r ∧ z ∘ W.labInCh = y) := by
  intro r y
  obtain ⟨h1, -⟩ := listFn_gChildBuild W.gChildWires (bitsToGE hl hH) z htmp hgC
  rw [h1 (r, y), hgP, hG, hP]
  simp only [← Bool.decide_and]
  congr 1
  apply propext
  constructor
  · rintro ⟨⟨⟨hr, hx⟩, ha⟩, hs⟩
    refine ⟨hr, ?_⟩
    have hge : bitsToGE hl hH (fun i => y (Fin.natAdd LinP i)) =
        bitsToGE hl hH (z ∘ addrReg l H W.addr) := by
      rw [bitsToGE_addrReg hl hH W.addr z]
      exact Prod.ext ha hs
    have hsuf : (fun i => y (Fin.natAdd LinP i)) = z ∘ addrReg l H W.addr :=
      (bitsToGE hl hH).injective hge
    funext i
    refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
    · have := congrFun hx i1
      simpa [PackSupWires.labInCh, Fin.append_left] using this
    · have := congrFun hsuf i2
      simpa [PackSupWires.labInCh, Fin.append_right] using this.symm
  · rintro ⟨hr, hy⟩
    have hx : z ∘ W.labInP = fun i => y (Fin.castAdd (addrExp l H) i) := by
      funext i
      have := congrFun hy (Fin.castAdd (addrExp l H) i)
      simpa [PackSupWires.labInCh, Fin.append_left] using this
    have hsuf : z ∘ addrReg l H W.addr = fun i => y (Fin.natAdd LinP i) := by
      funext i
      have := congrFun hy (Fin.natAdd LinP i)
      simpa [PackSupWires.labInCh, Fin.append_right] using this
    have hge := congrArg (bitsToGE hl hH) hsuf.symm
    rw [bitsToGE_addrReg hl hH W.addr z] at hge
    exact ⟨⟨⟨hr, hx⟩, congrArg Prod.fst hge⟩, congrArg Prod.snd hge⟩

end GChildBuild

/-! ### Section 5a: Commutation and generic packed child-call wrapper -/

section GenericWrap

/-- A classical gate list with frame `S ∪ T` that modifies only `T` commutes with `Colour.blk q A`
when `q` avoids `S ∪ T` and `A` does not read `T`. -/
private lemma comm_classical_blk_pack {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q]
    [DecidableEq Q] {gs : List (Gate ι)} (hcl : ∀ g ∈ gs, Circ.Classical g)
    {S T : ι → Prop} (hfr : Circ.Frame gs (fun v => S v ∨ T v))
    (hT : ∀ z v, ¬T v → Circ.listFn gs z v = z v)
    {q : Q → ι} (hSq : ∀ v, S v → ∀ a, q a ≠ v) (hTq : ∀ v, T v → ∀ a, q a ≠ v)
    {A : Bits ι → Op Q} (hA : ∀ x x', (∀ v, ¬T v → x v = x' v) → A x = A x') :
    Circ.listOp gs * Colour.blk q A = Colour.blk q A * Circ.listOp gs := by
  classical
  refine Supply.comm_classical_of_inv hcl ?_
  refine Supply.inv_of_local (S := S) (T := T) (U := fun v => ∃ a, q a = v) hfr hT
    (fun v hv ⟨a, ha⟩ => hSq v hv a ha) (fun v hv ⟨a, ha⟩ => hTq v hv a ha)
    (B := fun y x => A x (y ∘ q) (x ∘ q)) (fun y x => ?_) (fun y x y' x' hy hx => ?_)
  · rw [Colour.blk_apply]; rfl
  · have hAx : A x = A x' := hA x x' hx
    have hyq : y ∘ q = y' ∘ q := funext fun a => hy (q a) (fun h => hTq _ h a rfl)
    have hxq : x ∘ q = x' ∘ q := funext fun a => hx (q a) (fun h => hTq _ h a rfl)
    rw [hAx, hyq, hxq]

namespace PackSupWires

variable {SB : ScheduleBanks} {l : ℕ} {hl : 4095 ≤ l} {H : ℕ} {hH1 : 1 ≤ H}
  {hH : H ≤ Depth.kk l} {Lr Lc LinP : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (W : PackSupWires SB hl H hH1 hH Lr Lc LinP ι)

/-- `addrDecoders` commutes with the parent pending phase state `pendOne W.labX W.rParent Q`. -/
lemma comm_addrDecoders_pendOne
    (Q : Bits (Fin (Lr + Lc + LinP)) →
      Matrix (Fin (wLevH SB.bank hl (H + 1) + wLevH SB.bank hl (H + 1)))
        (Fin (wLevH SB.bank hl (H + 1) + wLevH SB.bank hl (H + 1))) (ZMod 2)) :
    Circ.listOp (addrDecoders hl hH W.addr W.indG W.supW.pI) * pendOne W.labX W.rParent Q =
      pendOne W.labX W.rParent Q *
        Circ.listOp (addrDecoders hl hH W.addr W.indG W.supW.pI) := by
  set decs := addrDecoders hl hH W.addr W.indG W.supW.pI
  have hcl : ∀ g ∈ decs, Circ.Classical g := addrDecoders_classical hl hH _ _ _
  have hsel : selQ W.labX W.rParent Q * Circ.listOp decs =
      Circ.listOp decs * selQ W.labX W.rParent Q := by
    unfold selQ
    apply Supply.comm_mono_id_classical hcl
    intro z
    have h1 : Circ.listFn decs z ∘ W.labX = z ∘ W.labX := funext fun i =>
      listFn_addrDecoders_not hl hH _ _ _ z _
        (fun a h => W.labX_ne_of_not_lbl (by simp) i h.symm)
        (fun s h => W.labX_ne_of_not_lbl (by simp) i h.symm)
    have h2 : Circ.listFn decs z ∘ W.rParent = z ∘ W.rParent := funext fun i =>
      listFn_addrDecoders_not hl hH _ _ _ z _
        (fun a => W.ne_of (by simp)) (fun s => W.ne_of (by simp))
    simp only [h1, h2]
  have hh : Circ.listOp (Circ.hReg W.rParent) * Circ.listOp decs =
      Circ.listOp decs * Circ.listOp (Circ.hReg W.rParent) :=
    Parity.listOp_comm_of_disjoint (Parity.frame_hReg W.rParent) (addrDecoders_frame hl hH _ _ _)
      fun v ⟨i, hi⟩ h => by
        rcases h with ⟨u, hu⟩ | ⟨a, ha⟩ | ⟨s, hs⟩
        · exact W.ne_of (by simp) (hi.trans hu.symm)
        · exact W.ne_of (by simp) (hi.trans ha.symm)
        · exact W.ne_of (by simp) (hi.trans hs.symm)
  unfold pendOne
  rw [← Matrix.mul_assoc, ← hsel, Matrix.mul_assoc, ← hh, ← Matrix.mul_assoc]

/-- `gChildBuild` commutes with the child pending phase states `pendAll W.labChild W.supW.yW Q`. -/
lemma comm_gChildBuild_pendAll
    (Q : Bits (Fin (Lr + Lc + (LinP + addrExp l H))) → Fin (nTrH hl H) → Fin 3 →
      Matrix (Fin (wLevH SB.bank hl H + wLevH SB.bank hl H))
        (Fin (wLevH SB.bank hl H + wLevH SB.bank hl H)) (ZMod 2)) :
    Circ.listOp (gChildBuild W.gP W.indG W.supW.pI W.gChild W.tmp (bitsToGE hl hH)) *
        pendAll W.labChild W.supW.yW Q =
      pendAll W.labChild W.supW.yW Q *
        Circ.listOp (gChildBuild W.gP W.indG W.supW.pI W.gChild W.tmp (bitsToGE hl hH)) := by
  set gBld := gChildBuild W.gP W.indG W.supW.pI W.gChild W.tmp (bitsToGE hl hH)
  have hcl : ∀ g ∈ gBld, Circ.Classical g := gChildBuild_classical _ _ _ _ _ _
  have hlab_ne : ∀ i, (∀ ry, W.gChild ry ≠ W.labChild i) ∧ W.tmp ≠ W.labChild i := by
    intro i
    refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
    · simp only [labChild, Fin.addCases_left]
      refine Fin.addCases (fun ir => ?_) (fun ic => ?_) i1 <;>
        simp only [Fin.addCases_left, Fin.addCases_right] <;>
        exact ⟨fun _ => W.ne_of (by simp), W.ne_of (by simp)⟩
    · simp only [labChild, Fin.addCases_right, labInCh]
      refine Fin.addCases (fun i3 => ?_) (fun i4 => ?_) i2 <;>
        simp only [Fin.append_left, Fin.append_right, addrReg] <;>
        exact ⟨fun _ => W.ne_of (by simp), W.ne_of (by simp)⟩
  have hcomm_one : ∀ cd : Fin (nTrH hl H) × Fin 3,
      Commute (Circ.listOp gBld) (pendOne W.labChild (W.supW.yW cd.1 cd.2) (fun x => Q x cd.1 cd.2)) := by
    intro cd
    have hsel : selQ W.labChild (W.supW.yW cd.1 cd.2) (fun x => Q x cd.1 cd.2) *
          Circ.listOp gBld =
        Circ.listOp gBld * selQ W.labChild (W.supW.yW cd.1 cd.2) (fun x => Q x cd.1 cd.2) := by
      unfold selQ
      apply Supply.comm_mono_id_classical hcl
      intro z
      have h1 : Circ.listFn gBld z ∘ W.labChild = z ∘ W.labChild := funext fun i =>
        listFn_gChildBuild_not _ _ _ _ _ _ z _ (hlab_ne i).1 (hlab_ne i).2
      have h2 : Circ.listFn gBld z ∘ W.supW.yW cd.1 cd.2 = z ∘ W.supW.yW cd.1 cd.2 :=
        funext fun β =>
          listFn_gChildBuild_not _ _ _ _ _ _ z _
            (fun _ => W.ne_of (by simp)) (W.ne_of (by simp))
      simp only [h1, h2]
    have hh : Circ.listOp (Circ.hReg (W.supW.yW cd.1 cd.2)) * Circ.listOp gBld =
        Circ.listOp gBld * Circ.listOp (Circ.hReg (W.supW.yW cd.1 cd.2)) :=
      Parity.listOp_comm_of_disjoint (Parity.frame_hReg _) (gChildBuild_frame _ _ _ _ _ _)
        fun v ⟨β, hβ⟩ h => by
          rcases h with ⟨p, hp⟩ | ⟨a, ha⟩ | ⟨s, hs⟩ | ⟨ry, hry⟩ | rfl
          · exact W.ne_of (by simp) (hβ.trans hp.symm)
          · exact W.ne_of (by simp) (hβ.trans ha.symm)
          · exact W.ne_of (by simp) (hβ.trans hs.symm)
          · exact W.ne_of (by simp) (hβ.trans hry.symm)
          · exact W.ne_of (by simp) hβ
    show Circ.listOp gBld * (selQ _ _ _ * Circ.listOp _) =
      (selQ _ _ _ * Circ.listOp _) * Circ.listOp gBld
    rw [← Matrix.mul_assoc, ← hsel, Matrix.mul_assoc, ← hh, ← Matrix.mul_assoc]
  unfold pendAll
  exact (Commute.list_prod_right _ _ fun x hx => by
    obtain ⟨cd, -, rfl⟩ := List.mem_map.1 hx
    exact hcomm_one cd).eq

/-- **Generic packed child-call wrapper**: sequences
`addrDecoders → packedSupplyCirc → gChildBuild → cChild → gChildBuild.reverse → addrDecoders.reverse`,
with `Circ.legal` applied ONLY inside `packedSupplyCirc` (NEVER on `cChild`, so `cChild.opCount`
and `cChild.tofCount` enter with coefficient `1`!). -/
noncomputable def packedChildWrap
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Mgrp l (Depth.kk l - H)) →
      Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) →
      Fin (nTrH hl H) → Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2))
    (cChild : Circ ι) : Circ ι :=
  let decs := addrDecoders hl hH W.addr W.indG W.supW.pI
  let gBld := gChildBuild W.gP W.indG W.supW.pI W.gChild W.tmp (bitsToGE hl hH)
  (Circ.ofList decs).seq
    ((W.packedSupplyCirc G).seq
      ((Circ.ofList gBld).seq
        (cChild.seq
          ((Circ.ofList gBld.reverse).seq
            (Circ.ofList decs.reverse)))))

/-- `packedChildWrap` is directly `Circ.Elem` whenever `cChild` is `Circ.Elem` (no `Circ.legal`
on `cChild`!). -/
theorem elem_packedChildWrap
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Mgrp l (Depth.kk l - H)) →
      Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) →
      Fin (nTrH hl H) → Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2))
    {cChild : Circ ι} (hCh : cChild.Elem) :
    (W.packedChildWrap G cChild).Elem := by
  have hdec : ∀ g ∈ addrDecoders hl hH W.addr W.indG W.supW.pI, g.Elem :=
    addrDecoders_elem hl hH
      (fun _ _ h => by have := W.inj h; simpa [indG, scr] using this)
      (fun _ _ h => by have := W.inj h; simpa [Supply.Wires.pI, supW, regNL, scr] using this)
      (fun _ _ => W.ne_of (by simp))
      (fun _ _ => W.ne_of (by simp))
  have hgB : ∀ g ∈ gChildBuild W.gP W.indG W.supW.pI W.gChild W.tmp (bitsToGE hl hH), g.Elem :=
    gChildBuild_elem W.gChildWires (bitsToGE hl hH)
  have hsup : (W.packedSupplyCirc G).Elem := (W.counts_packedSupplyCirc G).1
  unfold packedChildWrap
  exact (Circ.elem_ofList hdec).seq
    (hsup.seq
      ((Circ.elem_ofList hgB).seq
        (hCh.seq
          ((Circ.elem_ofList fun g hg => hgB g (List.mem_reverse.1 hg)).seq
            (Circ.elem_ofList fun g hg => hdec g (List.mem_reverse.1 hg))))))

/-- Toffoli count of `packedChildWrap`: exact coefficient `1` on `cChild.tofCount`. -/
theorem tofCount_packedChildWrap_le
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Mgrp l (Depth.kk l - H)) →
      Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) →
      Fin (nTrH hl H) → Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2))
    (cChild : Circ ι) :
    (W.packedChildWrap G cChild).tofCount ≤
      cChild.tofCount +
        (2 * Mgrp l (Depth.kk l - H) + 2 * qSz l (Depth.kk l - H) ^ 2 +
          (12 + 4 * SB.C_anc) * wLevH SB.bank hl (H + 1)) +
        6 * (2 ^ Lr * 2 ^ (LinP + addrExp l H)) +
        (4 * wLevH SB.bank hl (H + 1) + 6) * 2 ^ Lc := by
  have hdec := tof_addrDecoders_le hl hH W.addr W.indG W.supW.pI
  have hsup := (W.counts_packedSupplyCirc G).2.1
  have hgB := tof_gChildBuild W.gP W.indG W.supW.pI W.gChild W.tmp (bitsToGE hl hH)
  unfold packedChildWrap
  simp only [Circ.tofCount_seq, Circ.tofCount_ofList, List.map_reverse, List.sum_reverse, hgB]
  omega

/-- Operation count of `packedChildWrap`: exact coefficient `1` on `cChild.opCount`! -/
theorem opCount_packedChildWrap_le
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Mgrp l (Depth.kk l - H)) →
      Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) →
      Fin (nTrH hl H) → Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2))
    (cChild : Circ ι) :
    ((W.packedChildWrap G cChild).opCount : ℝ) ≤
      (cChild.opCount : ℝ) +
        (4 * (Mgrp l (Depth.kk l - H) : ℝ) + 40 * (qSz l (Depth.kk l - H) : ℝ) ^ 2 +
          (126 + 36 * (SB.C_anc : ℝ)) * (wLevH SB.bank hl (H + 1) : ℝ) +
          6 * (SB.C_anc : ℝ) * ((SB.bank hl (Depth.kk l - H) (by omega)).Rb : ℝ) *
            (Mgrp l (Depth.kk l - H) : ℝ) + 9) +
        6 * ((2 : ℝ) ^ Lr * (2 : ℝ) ^ (LinP + addrExp l H)) +
        120 * ((6 * wLevH SB.bank hl (H + 1) + 4 : ℕ) : ℝ) * (2 : ℝ) ^ Lc +
        96 * ((3 * (2 * wLevH SB.bank hl (H + 1) + 1) : ℕ) : ℝ) *
          (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ LinP) := by
  have hdec : ((addrDecoders hl hH W.addr W.indG W.supW.pI).length : ℝ) ≤
      2 * (Mgrp l (Depth.kk l - H) : ℝ) + 2 * (qSz l (Depth.kk l - H) : ℝ) ^ 2 := by
    exact_mod_cast length_addrDecoders_le hl hH W.addr W.indG W.supW.pI
  have hsup := (W.counts_packedSupplyCirc G).2.2
  have hgB : ((gChildBuild W.gP W.indG W.supW.pI W.gChild W.tmp (bitsToGE hl hH)).length : ℝ) =
      3 * ((2 : ℝ) ^ Lr * (2 : ℝ) ^ (LinP + addrExp l H)) := by
    exact_mod_cast length_gChildBuild W.gP W.indG W.supW.pI W.gChild W.tmp (bitsToGE hl hH)
  have hexact : ((W.packedChildWrap G cChild).opCount : ℝ) =
      2 * ((addrDecoders hl hH W.addr W.indG W.supW.pI).length : ℝ) +
      ((W.packedSupplyCirc G).opCount : ℝ) +
      2 * ((gChildBuild W.gP W.indG W.supW.pI W.gChild W.tmp (bitsToGE hl hH)).length : ℝ) +
      (cChild.opCount : ℝ) := by
    have hnat : (W.packedChildWrap G cChild).opCount =
        2 * (addrDecoders hl hH W.addr W.indG W.supW.pI).length +
        (W.packedSupplyCirc G).opCount +
        2 * (gChildBuild W.gP W.indG W.supW.pI W.gChild W.tmp (bitsToGE hl hH)).length +
        cChild.opCount := by
      unfold packedChildWrap
      simp only [Circ.opCount_seq, Circ.opCount_ofList, List.length_reverse]
      omega
    exact_mod_cast hnat
  linarith

/-- **Records of `packedChildWrap`**: consumes one parent pending phase state of width
`wLevH SB.bank hl (H + 1)` and applies `Colour.blk qCh A` with exact record weights
`teleWeights (wLevH SB.bank hl (H + 1) + tauCh)`. -/
theorem records_packedChildWrap
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Mgrp l (Depth.kk l - H)) →
      Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)) →
      Fin (nTrH hl H) → Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2))
    {cChild : Circ ι} {tauCh : ℕ}
    {Q : Type*} [Fintype Q] [DecidableEq Q] {qCh : Q → ι} {A : Bits ι → Op Q}
    (hq_ext : ∀ a d, qCh a ≠ W.e d)
    (hA_ind : ∀ x x',
      (∀ v, (∀ a, W.indG a ≠ v) → (∀ s, W.supW.pI s ≠ v) → (∀ ry, W.gChild ry ≠ v) →
        W.tmp ≠ v → x v = x' v) → A x = A x')
    {ChildExtra : Bits ι → Prop}
    (hExtra_ind : ∀ x x',
      (∀ v, (∀ a, W.indG a ≠ v) → (∀ s, W.supW.pI s ≠ v) → (∀ ry, W.gChild ry ≠ v) →
        W.tmp ≠ v → x v = x' v) → (ChildExtra x ↔ ChildExtra x'))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (hChild : ∀ (X : Matrix (Bits ι) Kc ℂ),
      (∀ z k, X z k ≠ 0 →
        (∀ r y, z (W.gChild (r, y)) = decide (z ∘ W.labR = r ∧ z ∘ W.labInCh = y)) ∧
        (∀ c d β, z (W.supW.yW c d β) = false) ∧ ChildExtra z) →
      RecordsAre cChild
        (pendAll W.labChild W.supW.yW
          (fun u c _ => Parity.blockQ (packChildMat SB hl hH G c u)) * X)
        (Colour.blk qCh A * X) 1 (teleWeights tauCh))
    {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      W.CleanScr z ∧ z ∘ W.rParent = bzero ∧
      (∀ r x, z (W.gP (r, x)) = decide (z ∘ W.labR = r ∧ z ∘ W.labInP = x)) ∧
      ChildExtra z) :
    RecordsAre (W.packedChildWrap G cChild)
      (pendOne W.labX W.rParent (fun u => Parity.blockQ (packParentMat SB hl hH1 hH G u)) * E)
      (Colour.blk qCh A * E) 1 (teleWeights (wLevH SB.bank hl (H + 1) + tauCh)) := by
  set decs := addrDecoders hl hH W.addr W.indG W.supW.pI
  set gBld := gChildBuild W.gP W.indG W.supW.pI W.gChild W.tmp (bitsToGE hl hH)
  have hclD : ∀ g ∈ decs, Circ.Classical g := addrDecoders_classical hl hH _ _ _
  have hclG : ∀ g ∈ gBld, Circ.Classical g := gChildBuild_classical _ _ _ _ _ _
  have hclDr : ∀ g ∈ decs.reverse, Circ.Classical g := Circ.classical_reverse hclD
  have hclGr : ∀ g ∈ gBld.reverse, Circ.Classical g := Circ.classical_reverse hclG
  -- Commutation of `decs.reverse` and `gBld.reverse` with `Colour.blk qCh A`
  have hcomm_Dr_blk : Circ.listOp decs.reverse * Colour.blk qCh A =
      Colour.blk qCh A * Circ.listOp decs.reverse :=
    comm_classical_blk_pack hclDr
      (S := fun v => ∃ u, W.addr u = v)
      (T := fun v => (∃ a, W.indG a = v) ∨ ∃ s, W.supW.pI s = v)
      (fun g hg => addrDecoders_frame hl hH _ _ _ g (List.mem_reverse.1 hg))
      (fun z v hv => listFn_addrDecoders_rev_not hl hH _ _ _ z v
        (fun a h => hv (Or.inl ⟨a, h⟩)) (fun s h => hv (Or.inr ⟨s, h⟩)))
      (fun v ⟨u, hu⟩ a => hu ▸ hq_ext a _)
      (fun v hv a => by
        rcases hv with ⟨b, hb⟩ | ⟨s, hs⟩
        · exact hb ▸ hq_ext a _
        · exact hs ▸ hq_ext a _)
      (fun x x' h => hA_ind x x' fun v hG hP _ _ => h v fun hv =>
        hv.elim (fun ⟨a, ha⟩ => hG a ha) (fun ⟨s, hs⟩ => hP s hs))
  have hcomm_Gr_blk : Circ.listOp gBld.reverse * Colour.blk qCh A =
      Colour.blk qCh A * Circ.listOp gBld.reverse :=
    comm_classical_blk_pack hclGr
      (S := fun v => (∃ p, W.gP p = v) ∨ (∃ a, W.indG a = v) ∨ ∃ s, W.supW.pI s = v)
      (T := fun v => (∃ ry, W.gChild ry = v) ∨ v = W.tmp)
      (fun g hg v hv => by
        rcases gChildBuild_frame _ _ _ _ _ _ g (List.mem_reverse.1 hg) v hv with
          h | h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))
      (fun z v hv => listFn_gChildBuild_rev_not _ _ _ _ _ _ z v
        (fun ry h => hv (Or.inl ⟨ry, h⟩)) (fun h => hv (Or.inr h.symm)))
      (fun v hv a => by
        rcases hv with ⟨p, hp⟩ | ⟨b, hb⟩ | ⟨s, hs⟩
        · exact hp ▸ hq_ext a _
        · exact hb ▸ hq_ext a _
        · exact hs ▸ hq_ext a _)
      (fun v hv a => by
        rcases hv with ⟨ry, hry⟩ | rfl
        · exact hry ▸ hq_ext a _
        · exact hq_ext a _)
      (fun x x' h => hA_ind x x' fun v _ _ hC hT => h v fun hv =>
        hv.elim (fun ⟨ry, hry⟩ => hC ry hry) (fun ht => hT ht.symm))
  -- Step 1: Decoded state `X₁ = listOp decs * E`
  set X₁ := Circ.listOp decs * E with hX₁
  have hX₁_supp : ∀ z k, X₁ z k ≠ 0 →
      W.supW.Clean z ∧
      Bank.BatchW.Clean (z ∘ W.bankMap) ∧
      (∀ i, z (W.indG i) = decide (i = encGrp l (Depth.kk l - H) (z ∘ grpReg hl hH W.addr))) ∧
      (∀ s, z (W.supW.pI s) = decide (s = encEnt l (Depth.kk l - H) (z ∘ entReg hl hH W.addr))) ∧
      z ∘ W.rParent = bzero ∧
      GoodExt W.labX W.gP W.corrEC W.corrW W.corrAcc W.corrC W.corrC0 z ∧
      (∀ c d β, z (W.supW.yW c d β) = false) ∧
      (∀ ry, z (W.gChild ry) = false) ∧
      z W.tmp = false ∧
      (∀ r x, z (W.gP (r, x)) = decide (z ∘ W.labR = r ∧ z ∘ W.labInP = x)) ∧
      ChildExtra z := by
    intro z k hz
    obtain ⟨z₀, rfl, hz₀⟩ := Supply.supp_classical hclD hz
    obtain ⟨hScr, hr0, hgP, hEx⟩ := hE z₀ k hz₀
    have hindG_inj : Function.Injective W.indG :=
      fun _ _ h => by have := W.inj h; simpa [indG, scr] using this
    have hpI_inj : Function.Injective W.supW.pI :=
      fun _ _ h => by have := W.inj h; simpa [Supply.Wires.pI, supW, regNL, scr] using this
    obtain ⟨hdG, hdP, hdO⟩ := listFn_addrDecoders hl hH (addrW := W.addr) hindG_inj hpI_inj
      (fun _ _ => W.ne_of (by simp)) (fun _ _ => W.ne_of (by simp))
      (fun _ _ => W.ne_of (by simp)) z₀ (W.cleanScr_indG hScr) (W.cleanScr_pI hScr)
    have hlabR : Circ.listFn decs z₀ ∘ W.labR = z₀ ∘ W.labR :=
      funext fun i => hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))
    have hlabInP : Circ.listFn decs z₀ ∘ W.labInP = z₀ ∘ W.labInP :=
      funext fun i => hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))
    have haddr : Circ.listFn decs z₀ ∘ W.addr = z₀ ∘ W.addr :=
      funext fun v => hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))
    have hgrp : Circ.listFn decs z₀ ∘ grpReg hl hH W.addr = z₀ ∘ grpReg hl hH W.addr :=
      funext fun i => congrFun haddr _
    have hent : Circ.listFn decs z₀ ∘ entReg hl hH W.addr = z₀ ∘ entReg hl hH W.addr :=
      funext fun i => congrFun haddr _
    have hClean : W.supW.Clean (Circ.listFn decs z₀) :=
      ⟨fun a => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
       fun b => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
       fun p => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
       fun p => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
       fun c k' β => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _)⟩
    have hBclean : Bank.BatchW.Clean (Circ.listFn decs z₀ ∘ W.bankMap) :=
      ⟨fun t i => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
       fun t i => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
       fun _ k' => k'.elim0, fun _ k' => k'.elim0,
       fun r i => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
       fun r i => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
       fun g => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _)⟩
    have hgP' : ∀ r x, Circ.listFn decs z₀ (W.gP (r, x)) =
        decide (Circ.listFn decs z₀ ∘ W.labR = r ∧ Circ.listFn decs z₀ ∘ W.labInP = x) := by
      intro r x
      have hval : Circ.listFn decs z₀ (W.gP (r, x)) = z₀ (W.gP (r, x)) :=
        hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))
      rw [hval, hlabR, hlabInP]
      exact hgP r x
    have hExt : GoodExt W.labX W.gP W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
        (Circ.listFn decs z₀) :=
      ⟨fun r a => by rw [W.labR_comp_labX, W.labIn_comp_labX]; exact hgP' r a,
       fun _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
       fun _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
       (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
       fun _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
       (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _)⟩
    refine ⟨hClean, hBclean, fun i => by rw [hgrp]; exact hdG i, fun s => by rw [hent]; exact hdP s,
      funext fun i => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans
        (congrFun hr0 i),
      hExt,
      fun c d β => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
      fun ry => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
      (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
      hgP',
      (hExtra_ind _ _ fun v hG hP _ _ => hdO v hG hP).2 hEx⟩
  -- Step 2: Packed supply on `X₁`
  have hSup := W.records_packedSupplyCirc G (E := X₁) fun z k hz => by
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hX₁_supp z k hz
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  -- Step 3: Child indicators `X₂ = listOp gBld * X₁`
  set X₂ := Circ.listOp gBld * X₁ with hX₂
  have hX₂_supp : ∀ z k, X₂ z k ≠ 0 →
      (∀ r y, z (W.gChild (r, y)) = decide (z ∘ W.labR = r ∧ z ∘ W.labInCh = y)) ∧
      (∀ c d β, z (W.supW.yW c d β) = false) ∧ ChildExtra z := by
    intro z k hz
    obtain ⟨z₁, rfl, hz₁⟩ := Supply.supp_classical hclG hz
    obtain ⟨-, -, hG, hP, -, -, hyW, hgC, htmp, hgP, hEx⟩ := hX₁_supp z₁ k hz₁
    have hO := fun v hC hT => listFn_gChildBuild_not W.gP W.indG W.supW.pI W.gChild W.tmp
      (bitsToGE hl hH) z₁ v hC hT
    have hlabR : Circ.listFn gBld z₁ ∘ W.labR = z₁ ∘ W.labR :=
      funext fun i => hO _ (fun _ => W.ne_of (by simp)) (W.ne_of (by simp))
    have hlabInCh : Circ.listFn gBld z₁ ∘ W.labInCh = z₁ ∘ W.labInCh := by
      funext i
      refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i <;>
        simp only [Function.comp_apply, labInCh, Fin.append_left, Fin.append_right, addrReg] <;>
        exact hO _ (fun _ => W.ne_of (by simp)) (W.ne_of (by simp))
    refine ⟨fun r y => ?_, fun c d β => ?_, (hExtra_ind _ _ fun v _ _ hC hT => hO v hC hT).2 hEx⟩
    · rw [hlabR, hlabInCh]
      exact W.listFn_gChildBuild_good z₁ htmp hgC hgP hG hP r y
    · exact (hO _ (fun _ => W.ne_of (by simp)) (W.ne_of (by simp))).trans (hyW c d β)
  -- Step 4: Uncompute suffix `gBld.reverse` followed by `decs.reverse` (singleton weight `[1]`)
  have hUnG : RecordsAre (Circ.ofList gBld.reverse)
      (Colour.blk qCh A * X₂) (Colour.blk qCh A * X₁) 1 [1] :=
    recordsAre_ofList_one <| by
      rw [← Matrix.mul_assoc, hcomm_Gr_blk, Matrix.mul_assoc, hX₂,
        ← Matrix.mul_assoc (Circ.listOp gBld.reverse), Supply.listOp_rev_mul_self hclG,
        Matrix.one_mul]
  have hUnD : RecordsAre (Circ.ofList decs.reverse)
      (Colour.blk qCh A * X₁) (Colour.blk qCh A * E) 1 [1] :=
    recordsAre_ofList_one <| by
      rw [← Matrix.mul_assoc, hcomm_Dr_blk, Matrix.mul_assoc, hX₁,
        ← Matrix.mul_assoc (Circ.listOp decs.reverse), Supply.listOp_rev_mul_self hclD,
        Matrix.one_mul]
  have hUn : RecordsAre ((Circ.ofList gBld.reverse).seq (Circ.ofList decs.reverse))
      (Colour.blk qCh A * X₂) (Colour.blk qCh A * E) 1 [1] :=
    recordsAre_seq_one_left hUnG hUnD
  -- Step 5: Compose child circuit with uncompute suffix, prepend `gBld`, `packedSupplyCirc`, `decs`
  have hTail : RecordsAre (cChild.seq ((Circ.ofList gBld.reverse).seq (Circ.ofList decs.reverse)))
      (pendAll W.labChild W.supW.yW
          (fun u c _ => Parity.blockQ (packChildMat SB hl hH G c u)) * X₂)
      (Colour.blk qCh A * E) 1 (teleWeights tauCh) :=
    recordsAre_seq_one_right (hChild X₂ hX₂_supp) hUn
  have hGTail : RecordsAre
      ((Circ.ofList gBld).seq
        (cChild.seq ((Circ.ofList gBld.reverse).seq (Circ.ofList decs.reverse))))
      (pendAll W.labChild W.supW.yW
          (fun u c _ => Parity.blockQ (packChildMat SB hl hH G c u)) * X₁)
      (Colour.blk qCh A * E) 1 (teleWeights tauCh) := by
    refine RecordsAre.ofList_seq ?_
    rw [← Matrix.mul_assoc, W.comm_gChildBuild_pendAll, Matrix.mul_assoc]
    exact hTail
  have hSupTail : RecordsAre
      ((W.packedSupplyCirc G).seq
        ((Circ.ofList gBld).seq
          (cChild.seq ((Circ.ofList gBld.reverse).seq (Circ.ofList decs.reverse)))))
      (pendOne W.labX W.rParent (fun u => Parity.blockQ (packParentMat SB hl hH1 hH G u)) * X₁)
      (Colour.blk qCh A * E) 1 (teleWeights (wLevH SB.bank hl (H + 1) + tauCh)) :=
    recordsAre_teleWeights_seq hSup hGTail
  unfold packedChildWrap
  refine RecordsAre.ofList_seq ?_
  rw [← Matrix.mul_assoc, W.comm_addrDecoders_pendOne, Matrix.mul_assoc]
  exact hSupTail

end PackSupWires

end GenericWrap

/-! ### Section 5b: Packed child call connecting to `ElemLevel` and `ColourCore.CallSpec` -/

section PackedChildCall

/-- `2 ^ addrExp l H = Mgrp l (kk l - H) * qSz l (kk l - H) ^ 2`. -/
lemma two_pow_addrExp_eq {l H : ℕ} (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l) :
    2 ^ addrExp l H = Mgrp l (Depth.kk l - H) * qSz l (Depth.kk l - H) ^ 2 := by
  rw [← gExp_add_two_aExp_eq_addrExp hl hH, pow_add, pow_mul']
  rfl

/-- Appending `(fR, fC, fIn)` then snoc-ing `a` equals appending `(fR, fC)` with `Fin.snoc fIn a`. -/
lemma finSnoc_append_eq {α : Type*} {Lr Lc Lin : ℕ}
    (fR : Fin Lr → α) (fC : Fin Lc → α) (fIn : Fin Lin → α) (a : α) :
    Fin.snoc (Fin.append (Fin.append fR fC) fIn) a =
      Fin.append (Fin.append fR fC) (Fin.snoc fIn a) := by
  funext k
  refine Fin.lastCases ?_ (fun k' => ?_) k
  · have hlast : (Fin.last ((Lr + Lc).add Lin) : Fin (Lr + Lc + (Lin + 1))) =
        Fin.natAdd (Lr + Lc) (Fin.last Lin) := Fin.ext (by simp)
    rw [Fin.snoc_last, hlast, Fin.append_right, Fin.snoc_last]
  · refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) k'
    · have hcast : Fin.castSucc (Fin.castAdd Lin i1) = Fin.castAdd (Lin + 1) i1 :=
        Fin.ext (by simp)
      rw [Fin.snoc_castSucc, Fin.append_left, hcast, Fin.append_left]
    · have hnat : Fin.castSucc (Fin.natAdd (Lr + Lc) i2) =
          Fin.natAdd (Lr + Lc) (Fin.castSucc i2) := Fin.ext (by simp)
      rw [Fin.snoc_castSucc, Fin.append_right, hnat, Fin.append_right, Fin.snoc_castSucc]

lemma labR_finInit {Lr Lc Lin : ℕ} (x : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    Prop21.labR (Fin.init x) = Prop21.labR x := by
  funext i
  exact congrArg x (Fin.ext (by simp))

lemma labC_finInit {Lr Lc Lin : ℕ} (x : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    Prop21.labC (Fin.init x) = Prop21.labC x := by
  funext j
  exact congrArg x (Fin.ext (by simp))

lemma labIn_finInit {Lr Lc Lin : ℕ} (x : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    Prop21.labIn (Fin.init x) = Fin.init (Prop21.labIn x) := by
  funext k
  exact congrArg x (Fin.ext (by simp))

lemma last_eq_labIn_last {Lr Lc Lin : ℕ} (x : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    x (Fin.last (Lr + Lc + Lin)) = Prop21.labIn x (Fin.last Lin) :=
  congrArg x (Fin.ext (by simp))

private lemma fdesc_nonempty {l : ℕ} (F : Round.SeedFamily l) :
    ∀ h, Nonempty (Round.FDesc F h)
  | 0 => ⟨fun _ => false⟩
  | h + 1 =>
    let ⟨d⟩ := fdesc_nonempty F h
    ⟨((fun _ => false, fun _ => false), fun _ => d)⟩

/-- Child descriptor at colour `col` and reduced alternative `alt = (p, r_intra)`. -/
noncomputable def packedChildDesc {CSF : CoherentSeedFam} {l : ℕ} (hl : 4095 ≤ l) {H : ℕ}
    (desc : Round.FDesc (CSF.fam l) (H + 1)) (col : Fin (Round.hcL l H) → Bool)
    (alt : Node.AltG (Round.hcL l H) (Round.jcL l H)) : Round.FDesc (CSF.fam l) H :=
  desc.2 (Round.encBL hl H alt.1, Round.encBL hl H (Prog.nbr col alt.1 alt.2))

/-- Child program table fed into `ch.build` at extended internal label `Lin + 1 + addrExp l H`,
unpacking `(x_in, adj)` from the prefix `Fin (Lin + 1)` and `alt` from `Fin (addrExp l H)`. -/
noncomputable def packedChildProg {CSF : CoherentSeedFam} {l : ℕ} (hl : 4095 ≤ l) {H Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (H + 1))
    (cA : Bool → Fin (Round.hcL l H) → Bool)
    (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (y : Bits (Fin (Lin + 1 + addrExp l H))) :
    Round.FDesc (CSF.fam l) H :=
  let xP : Bits (Fin (Lin + 1)) := fun i => y (Fin.castAdd (addrExp l H) i)
  let yA : Bits (Fin (addrExp l H)) := fun i => y (Fin.natAdd (Lin + 1) i)
  packedChildDesc hl (P r c (Fin.init xP)) (cA (xP (Fin.last Lin))) ((altToBits l H).symm yA)

/-- Group/entry/triple child-matrix table fed into `packedSupplyCirc` for parent program `P` and
coherent colour `cA`. -/
noncomputable def packedSlotG {CSF : CoherentSeedFam} (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l)
    {H : ℕ} (hH : H ≤ Depth.kk l) {Lr Lc Lin : ℕ}
    (chMat : Round.FDesc (CSF.fam l) H → Fin (nTrH hl H) →
      Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2))
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (H + 1))
    (cA : Bool → Fin (Round.hcL l H) → Bool)
    (u : Bits (Fin (Lr + Lc + (Lin + 1))))
    (a : Fin (Mgrp l (Depth.kk l - H)))
    (s : Fin (qSz l (Depth.kk l - H)) × Fin (qSz l (Depth.kk l - H)))
    (i : Fin (nTrH hl H)) :
    Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2) :=
  chMat
    (packedChildDesc hl
      (P (Prop21.labR u) (Prop21.labC u) (Fin.init (Prop21.labIn u)))
      (cA (Prop21.labIn u (Fin.last Lin)))
      ((altToGE hl hH).symm (a, s)))
    i

/-- Single-colour parent pending-state matrix at height `H + 1` (depends only on `desc` and a
single colour `col`, independent of `adj` and outer labels). -/
noncomputable def packedParentMatAt {CSF : CoherentSeedFam} (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l)
    (chMat : Round.FDesc (CSF.fam l) H → Fin (nTrH hl H) →
      Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2))
    (desc : Round.FDesc (CSF.fam l) (H + 1))
    (col : Fin (Round.hcL l H) → Bool) :
    Matrix (Fin (wLevH SB.bank hl (H + 1))) (Fin (wLevH SB.bank hl (H + 1))) (ZMod 2) :=
  packParentMat SB hl hH1 hH
    (fun (_ : Bits (Fin (0 + 0 + 0))) a s i =>
      chMat (packedChildDesc hl desc col ((altToGE hl hH).symm (a, s))) i)
    (fun k => k.elim0)

lemma packParentMat_packedSlotG {CSF : CoherentSeedFam} (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l) {Lr Lc Lin : ℕ}
    (chMat : Round.FDesc (CSF.fam l) H → Fin (nTrH hl H) →
      Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2))
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (H + 1))
    (cA : Bool → Fin (Round.hcL l H) → Bool)
    (u : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    packParentMat SB hl hH1 hH (packedSlotG SB hl hH chMat P cA) u =
      packedParentMatAt SB hl hH1 hH chMat
        (P (Prop21.labR u) (Prop21.labC u) (Fin.init (Prop21.labIn u)))
        (cA (Prop21.labIn u (Fin.last Lin))) := rfl

lemma packChildMat_packedSlotG {CSF : CoherentSeedFam} (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH : H ≤ Depth.kk l) {Lr Lc Lin : ℕ}
    (chMat : Round.FDesc (CSF.fam l) H → Fin (nTrH hl H) →
      Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2))
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (H + 1))
    (cA : Bool → Fin (Round.hcL l H) → Bool)
    (i : Fin (nTrH hl H)) (u : Bits (Fin (Lr + Lc + (Lin + 1 + addrExp l H)))) :
    packChildMat SB hl hH (packedSlotG SB hl hH chMat P cA) i u =
      chMat (packedChildProg hl P cA (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) i := by
  unfold packChildMat packedSlotG packedChildProg
  dsimp only
  have hR : Prop21.labR (joinRCI (Prop21.labR u) (Prop21.labC u)
      (fun k => Prop21.labIn u (Fin.castAdd (addrExp l H) k))) = Prop21.labR u := by
    funext k; simp [Prop21.labR, joinRCI]
  have hC : Prop21.labC (joinRCI (Prop21.labR u) (Prop21.labC u)
      (fun k => Prop21.labIn u (Fin.castAdd (addrExp l H) k))) = Prop21.labC u := by
    funext k; simp [Prop21.labC, joinRCI]
  have hIn : Prop21.labIn (joinRCI (Prop21.labR u) (Prop21.labC u)
      (fun k => Prop21.labIn u (Fin.castAdd (addrExp l H) k))) =
      fun k => Prop21.labIn u (Fin.castAdd (addrExp l H) k) := by
    funext k; simp [Prop21.labIn, joinRCI]
  have hAlt : (altToGE hl hH).symm
      ((bitsToGE hl hH (fun k => Prop21.labIn u (Fin.natAdd (Lin + 1) k))).1,
       (bitsToGE hl hH (fun k => Prop21.labIn u (Fin.natAdd (Lin + 1) k))).2) =
      (altToBits l H).symm (fun k => Prop21.labIn u (Fin.natAdd (Lin + 1) k)) := by
    simp [altToGE]
  rw [hR, hC, hIn, hAlt]

/-- Combined scratch domain for one packed child call: packed-supply scratch ⊕ child-level
scratch. -/
abbrev PackCallScr (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l)
    (H : ℕ) (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l)
    (chScrN : ℕ → ℕ → ℕ → ℕ) (Lr Lc Lin : ℕ) : Type :=
  PackSupScr SB hl H hH1 hH Lr Lc (Lin + 1) ⊕ Fin (chScrN Lr Lc (Lin + 1 + addrExp l H))

/-- Total flat scratch width of one packed child call (depends only on `chScrN` and
`(Lr, Lc, Lin)`). -/
noncomputable def packCallScrN (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l)
    (H : ℕ) (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l)
    (chScrN : ℕ → ℕ → ℕ → ℕ) (Lr Lc Lin : ℕ) : ℕ :=
  Fintype.card (PackCallScr SB hl H hH1 hH chScrN Lr Lc Lin)

/-- Explicit upper bound on `packCallScrN` from `card_PackSupScr_le` and `ch.build_bounds`. -/
theorem packCallScrN_le {CSF : CoherentSeedFam} {SB : ScheduleBanks}
    {l : ℕ} {hl : 4095 ≤ l} {H : ℕ} {hH1 : 1 ≤ H} {hH : H ≤ Depth.kk l}
    (ch : ElemLevel CSF SB hl H hH1 (by omega)) (Lr Lc Lin : ℕ) :
    packCallScrN SB hl H hH1 hH ch.scrN Lr Lc Lin ≤
      (ch.cost.W_loc + Mgrp l (Depth.kk l - H) + 5 * qSz l (Depth.kk l - H) ^ 2 +
        (14 + SB.C_anc) * wLevH SB.bank hl (H + 1) + 3) +
      (4 * ch.cost.indOps + 1) * (2 ^ Lr * 2 ^ (Lin + 1 + addrExp l H)) +
      (4 * ch.cost.readTot + 2 * wLevH SB.bank hl (H + 1) + 2) * 2 ^ Lc := by
  unfold packCallScrN PackCallScr
  rw [Fintype.card_sum, Fintype.card_fin]
  have hSup := card_PackSupScr_le SB hl hH1 hH Lr Lc (Lin + 1)
  obtain ⟨d₀⟩ := fdesc_nonempty (CSF.fam l) H
  let W₀ : LevWires hl SB.bank H Lr Lc (Lin + 1 + addrExp l H)
      (ch.scrN Lr Lc (Lin + 1 + addrExp l H))
      (LevDom hl SB.bank H Lr Lc (Lin + 1 + addrExp l H)
        (ch.scrN Lr Lc (Lin + 1 + addrExp l H))) :=
    ⟨id, Function.injective_id⟩
  have hCh := (ch.build_bounds Lr Lc (Lin + 1 + addrExp l H) (fun _ _ _ => d₀) W₀).1
  have h1 : (4 * ch.cost.indOps + 1) * (2 ^ Lr * 2 ^ (Lin + 1 + addrExp l H)) =
      4 * ch.cost.indOps * (2 ^ Lr * 2 ^ (Lin + 1 + addrExp l H)) +
      2 ^ Lr * 2 ^ (Lin + 1 + addrExp l H) := by ring
  have h2 : (4 * ch.cost.readTot + 2 * wLevH SB.bank hl (H + 1) + 2) * 2 ^ Lc =
      4 * ch.cost.readTot * 2 ^ Lc + (2 * wLevH SB.bank hl (H + 1) + 2) * 2 ^ Lc := by ring
  omega

/-- Complete wire domain for one packed child call at height `H + 1`:
* outer labels `(labR, labC, labIn)` and direction bit `adj`,
* retained combined indicators `gAdj` (for `(labR, Fin.snoc labIn adj)`),
* reduced-address wires `p ⊕ r_intra`,
* child mode `(chAdj, chEn)` and target persistent wires `qCh : PW l H`,
* one parent pending-state register `rParent` of width `2 * wLevH (H + 1)`,
* flat shared scratch slice `Fin (packCallScrN ...)`. -/
abbrev PackCallDom (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l)
    (H : ℕ) (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l)
    (chScrN : ℕ → ℕ → ℕ → ℕ) (Lr Lc Lin : ℕ) : Type :=
  (Fin Lr ⊕ Fin Lc ⊕ Fin Lin ⊕ Unit) ⊕
  (Bits (Fin Lr) × Bits (Fin (Lin + 1))) ⊕
  (Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H)) ⊕
  (Unit ⊕ Unit ⊕ PW l H) ⊕
  Fin (wLevH SB.bank hl (H + 1) + wLevH SB.bank hl (H + 1)) ⊕
  Fin (packCallScrN SB hl H hH1 hH chScrN Lr Lc Lin)

/-- Injective wire placement for one packed child call inside an arbitrary ambient wire type `ι`. -/
structure PackCallWires (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l)
    (H : ℕ) (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l)
    (chScrN : ℕ → ℕ → ℕ → ℕ) (Lr Lc Lin : ℕ) (ι : Type) where
  e : PackCallDom SB hl H hH1 hH chScrN Lr Lc Lin → ι
  inj : Function.Injective e

namespace PackCallWires

variable {SB : ScheduleBanks} {l : ℕ} {hl : 4095 ≤ l} {H : ℕ} {hH1 : 1 ≤ H}
  {hH : H ≤ Depth.kk l} {chScrN : ℕ → ℕ → ℕ → ℕ} {Lr Lc Lin : ℕ} {ι : Type}
variable (W : PackCallWires SB hl H hH1 hH chScrN Lr Lc Lin ι)

lemma ne_of {a b : PackCallDom SB hl H hH1 hH chScrN Lr Lc Lin} (hab : a ≠ b) :
    W.e a ≠ W.e b :=
  fun h => hab (W.inj h)

/-- Row label wires (read-only). -/
def labR (i : Fin Lr) : ι := W.e (.inl (.inl i))
/-- Column label wires (read-only). -/
def labC (j : Fin Lc) : ι := W.e (.inl (.inr (.inl j)))
/-- Internal label wires (read-only). -/
def labIn (k : Fin Lin) : ι := W.e (.inl (.inr (.inr (.inl k))))
/-- Parent direction / adjoint flag wire (read-only). -/
def adj : ι := W.e (.inl (.inr (.inr (.inr ()))))
/-- Retained split indicators `gAdj` for `(labR, Fin.snoc labIn adj)` (read-only). -/
def gAdj (q : Bits (Fin Lr) × Bits (Fin (Lin + 1))) : ι := W.e (.inr (.inl q))
/-- Reduced-address wires `(p, r_intra)` (read-only). -/
def addr (a : Prog.FW (Round.hcL l H) (Round.jcL l H) ⊕ Fin (Round.jcL l H)) : ι :=
  W.e (.inr (.inr (.inl a)))
/-- First address register `p` inside `addr`. -/
def p (v : Prog.FW (Round.hcL l H) (Round.jcL l H)) : ι := W.addr (.inl v)
/-- Intra-group bits `r ∘ Sum.inr` inside `addr`. -/
def rIntra (v : Fin (Round.jcL l H)) : ι := W.addr (.inr v)
/-- Child direction / adjoint flag wire (read-only during child call). -/
def chAdj : ι := W.e (.inr (.inr (.inr (.inl (.inl ())))))
/-- Child enable wire (read-only during child call). -/
def chEn : ι := W.e (.inr (.inr (.inr (.inl (.inr (.inl ()))))))
/-- Child target persistent wires `PW l H`. -/
def qCh (v : PW l H) : ι := W.e (.inr (.inr (.inr (.inl (.inr (.inr v))))))
/-- Consumed parent pending-state register of width `2 * wLevH (H + 1)`. -/
def rParent (β : Fin (wLevH SB.bank hl (H + 1) + wLevH SB.bank hl (H + 1))) : ι :=
  W.e (.inr (.inr (.inr (.inr (.inl β)))))
/-- Flat shared call scratch slice. -/
def scr (s : Fin (packCallScrN SB hl H hH1 hH chScrN Lr Lc Lin)) : ι :=
  W.e (.inr (.inr (.inr (.inr (.inr s)))))

/-- Packed-supply scratch slice inside `W.scr`. -/
noncomputable def supScr (s : PackSupScr SB hl H hH1 hH Lr Lc (Lin + 1)) : ι :=
  W.scr (Fintype.equivFin (PackCallScr SB hl H hH1 hH chScrN Lr Lc Lin) (.inl s))

/-- Child-level scratch slice inside `W.scr`. -/
noncomputable def chScr (s : Fin (chScrN Lr Lc (Lin + 1 + addrExp l H))) : ι :=
  W.scr (Fintype.equivFin (PackCallScr SB hl H hH1 hH chScrN Lr Lc Lin) (.inr s))

/-- Extended internal label `Fin.snoc W.labIn W.adj : Fin (Lin + 1) → ι`. -/
def labInAdj : Fin (Lin + 1) → ι := Fin.snoc W.labIn W.adj

private lemma finSnoc_labIn_adj_inj : Function.Injective W.labInAdj := by
  intro a b hab
  unfold labInAdj at hab
  revert hab
  refine Fin.lastCases ?_ (fun a' => ?_) a
  · refine Fin.lastCases (fun _ => rfl) (fun b' hab => ?_) b
    rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
    exact absurd hab (W.ne_of (by simp))
  · refine Fin.lastCases (fun hab => ?_) (fun b' hab => ?_) b
    · rw [Fin.snoc_castSucc, Fin.snoc_last] at hab
      exact absurd hab (W.ne_of (by simp))
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
      have := W.inj hab
      simp only [labIn, Sum.inl.injEq, Sum.inr.injEq] at this
      exact congrArg Fin.castSucc this

private lemma finSnoc_labIn_adj_mem (k : Fin (Lin + 1)) :
    ∃ x : Fin Lin ⊕ Unit, W.labInAdj k = W.e (.inl (.inr (.inr x))) := by
  unfold labInAdj
  refine Fin.lastCases ?_ (fun k' => ?_) k
  · exact ⟨.inr (), by rw [Fin.snoc_last]; rfl⟩
  · exact ⟨.inl k', by rw [Fin.snoc_castSucc]; rfl⟩

/-- Embedded `PackSupWires` placement at `LinP = Lin + 1` with `labInP = Fin.snoc labIn adj`. -/
noncomputable def toSup : PackSupWires SB hl H hH1 hH Lr Lc (Lin + 1) ι where
  e
    | .inl (.inl (.inl i)) => W.labR i
    | .inl (.inl (.inr (.inl j))) => W.labC j
    | .inl (.inl (.inr (.inr k))) => W.labInAdj k
    | .inl (.inr (.inl q)) => W.gAdj q
    | .inl (.inr (.inr (.inl a))) => W.addr a
    | .inl (.inr (.inr (.inr β))) => W.rParent β
    | .inr s => W.supScr s
  inj := by
    rintro (((i₁ | j₁ | k₁) | q₁ | a₁ | β₁) | s₁) (((i₂ | j₂ | k₂) | q₂ | a₂ | β₂) | s₂) h <;>
      dsimp only at h
    · have := W.inj h; simp only [labR, Sum.inl.injEq] at this; subst this; rfl
    · exact absurd h (W.ne_of (by simp))
    · obtain ⟨x, hx⟩ := W.finSnoc_labIn_adj_mem k₂; rw [hx] at h; exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · have := W.inj h; simp only [labC, Sum.inl.injEq, Sum.inr.injEq] at this; subst this; rfl
    · obtain ⟨x, hx⟩ := W.finSnoc_labIn_adj_mem k₂; rw [hx] at h; exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · obtain ⟨x, hx⟩ := W.finSnoc_labIn_adj_mem k₁; rw [hx] at h; exact absurd h (W.ne_of (by simp))
    · obtain ⟨x, hx⟩ := W.finSnoc_labIn_adj_mem k₁; rw [hx] at h; exact absurd h (W.ne_of (by simp))
    · rw [W.finSnoc_labIn_adj_inj h]
    · obtain ⟨x, hx⟩ := W.finSnoc_labIn_adj_mem k₁; rw [hx] at h; exact absurd h (W.ne_of (by simp))
    · obtain ⟨x, hx⟩ := W.finSnoc_labIn_adj_mem k₁; rw [hx] at h; exact absurd h (W.ne_of (by simp))
    · obtain ⟨x, hx⟩ := W.finSnoc_labIn_adj_mem k₁; rw [hx] at h; exact absurd h (W.ne_of (by simp))
    · obtain ⟨x, hx⟩ := W.finSnoc_labIn_adj_mem k₁; rw [hx] at h; exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · obtain ⟨x, hx⟩ := W.finSnoc_labIn_adj_mem k₂; rw [hx] at h; exact absurd h (W.ne_of (by simp))
    · have := W.inj h; simp only [gAdj, Sum.inr.injEq, Sum.inl.injEq] at this; subst this; rfl
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · obtain ⟨x, hx⟩ := W.finSnoc_labIn_adj_mem k₂; rw [hx] at h; exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · have := W.inj h; simp only [addr, Sum.inr.injEq, Sum.inl.injEq] at this; subst this; rfl
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · obtain ⟨x, hx⟩ := W.finSnoc_labIn_adj_mem k₂; rw [hx] at h; exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · have := W.inj h; simp only [rParent, Sum.inr.injEq, Sum.inl.injEq] at this; subst this; rfl
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · obtain ⟨x, hx⟩ := W.finSnoc_labIn_adj_mem k₂; rw [hx] at h; exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · have h1 := W.inj h
      simp only [supScr, scr, Sum.inr.injEq] at h1
      have h2 := (Fintype.equivFin (PackCallScr SB hl H hH1 hH chScrN Lr Lc Lin)).injective h1
      simp only [Sum.inl.injEq] at h2
      subst h2; rfl

lemma toSup_labR : W.toSup.labR = W.labR := rfl
lemma toSup_labC : W.toSup.labC = W.labC := rfl
lemma toSup_labInP : W.toSup.labInP = W.labInAdj := rfl
lemma toSup_addr : W.toSup.addr = W.addr := rfl
lemma toSup_gP : W.toSup.gP = W.gAdj := rfl
lemma toSup_rParent : W.toSup.rParent = W.rParent := rfl
lemma toSup_scr : W.toSup.scr = W.supScr := rfl

lemma toSup_labX_eq_snoc :
    W.toSup.labX = Fin.snoc (Fin.append (Fin.append W.labR W.labC) W.labIn) W.adj := by
  exact (finSnoc_append_eq W.labR W.labC W.labIn W.adj).symm

lemma qCh_ne_toSup (v : PW l H) (d : PackSupDom SB hl H hH1 hH Lr Lc (Lin + 1)) :
    W.qCh v ≠ W.toSup.e d := by
  rcases d with (((i | j | k) | q | a | β) | s)
  · exact W.ne_of (by simp)
  · exact W.ne_of (by simp)
  · obtain ⟨x, hx⟩ := W.finSnoc_labIn_adj_mem k
    change W.qCh v ≠ W.labInAdj k
    rw [hx]; exact W.ne_of (by simp)
  · exact W.ne_of (by simp)
  · exact W.ne_of (by simp)
  · exact W.ne_of (by simp)
  · exact W.ne_of (by simp)

lemma chScr_ne_toSup_scr (s : Fin (chScrN Lr Lc (Lin + 1 + addrExp l H)))
    (t : PackSupScr SB hl H hH1 hH Lr Lc (Lin + 1)) :
    W.chScr s ≠ W.toSup.scr t := by
  intro h
  have h1 := W.inj h
  simp only [chScr, toSup_scr, supScr, scr, Sum.inr.injEq] at h1
  have h2 := (Fintype.equivFin (PackCallScr SB hl H hH1 hH chScrN Lr Lc Lin)).injective h1
  exact Sum.inr_ne_inl h2

private lemma toSup_labInCh_inj : Function.Injective W.toSup.labInCh := by
  intro a b hab
  revert hab
  refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a <;>
    refine Fin.addCases (fun b1 => ?_) (fun b2 => ?_) b <;> intro hab
  · simp only [PackSupWires.labInCh, Fin.append_left, toSup_labInP] at hab
    rw [W.finSnoc_labIn_adj_inj hab]
  · simp only [PackSupWires.labInCh, Fin.append_left, Fin.append_right, toSup_labInP,
      toSup_addr, addrReg] at hab
    obtain ⟨x, hx⟩ := W.finSnoc_labIn_adj_mem a1
    rw [hx] at hab
    exact absurd hab (W.ne_of (by simp))
  · simp only [PackSupWires.labInCh, Fin.append_left, Fin.append_right, toSup_labInP,
      toSup_addr, addrReg] at hab
    obtain ⟨x, hx⟩ := W.finSnoc_labIn_adj_mem b1
    rw [hx] at hab
    exact absurd hab (W.ne_of (by simp))
  · simp only [PackSupWires.labInCh, Fin.append_right, toSup_addr, addrReg] at hab
    have h1 := W.inj hab
    simp only [addr, Sum.inr.injEq, Sum.inl.injEq] at h1
    rw [(eAddrFin l H).symm.injective h1]

private lemma toSup_labInCh_ne_nonAddr (k : Fin (Lin + 1 + addrExp l H))
    {d : PackCallDom SB hl H hH1 hH chScrN Lr Lc Lin}
    (h1 : ∀ x, d ≠ .inl (.inr (.inr x))) (h2 : ∀ a, d ≠ .inr (.inr (.inl a))) :
    W.toSup.labInCh k ≠ W.e d := by
  refine Fin.addCases (fun k1 => ?_) (fun k2 => ?_) k
  · simp only [PackSupWires.labInCh, Fin.append_left, toSup_labInP]
    obtain ⟨x, hx⟩ := W.finSnoc_labIn_adj_mem k1
    rw [hx]
    exact W.ne_of (fun h => h1 x h.symm)
  · simp only [PackSupWires.labInCh, Fin.append_right, toSup_addr, addrReg]
    exact W.ne_of (fun h => h2 _ h.symm)

/-- Embedded child `LevWires` placement inside `W`, reusing `W.toSup.gChild`, `W.toSup.supW.yW`,
and `W.chScr`. -/
noncomputable def toChildLev [Fintype ι] [DecidableEq ι] :
    LevWires hl SB.bank H Lr Lc (Lin + 1 + addrExp l H)
      (chScrN Lr Lc (Lin + 1 + addrExp l H)) ι where
  e
    | .inl (.inl (.inl i)) => W.labR i
    | .inl (.inl (.inr (.inl j))) => W.labC j
    | .inl (.inl (.inr (.inr k))) => W.toSup.labInCh k
    | .inl (.inr (.inl p)) => W.toSup.gChild p
    | .inl (.inr (.inr (.inl ()))) => W.chAdj
    | .inl (.inr (.inr (.inr ()))) => W.chEn
    | .inr (.inl v) => W.qCh v
    | .inr (.inr (.inl (c, d, β))) => W.toSup.supW.yW c d β
    | .inr (.inr (.inr s)) => W.chScr s
  inj := by
    have hsup_scr_inj : ∀ a b, W.toSup.scr a = W.toSup.scr b → a = b := fun a b h => by
      have := W.toSup.inj h; simpa [PackSupWires.scr] using this
    rintro (((i₁ | j₁ | k₁) | p₁ | (u₁ | u₁)) | (v₁ | ⟨c₁, d₁, β₁⟩ | s₁))
      (((i₂ | j₂ | k₂) | p₂ | (u₂ | u₂)) | (v₂ | ⟨c₂, d₂, β₂⟩ | s₂)) h <;>
      dsimp only at h
    · have := W.inj h; simp only [labR, Sum.inl.injEq] at this; subst this; rfl
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h.symm (W.toSup_labInCh_ne_nonAddr k₂ (by simp) (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · have := W.inj h; simp only [labC, Sum.inl.injEq, Sum.inr.injEq] at this; subst this; rfl
    · exact absurd h.symm (W.toSup_labInCh_ne_nonAddr k₂ (by simp) (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.toSup_labInCh_ne_nonAddr k₁ (by simp) (by simp))
    · exact absurd h (W.toSup_labInCh_ne_nonAddr k₁ (by simp) (by simp))
    · rw [W.toSup_labInCh_inj h]
    · exact absurd h (W.toSup_labInCh_ne_nonAddr k₁ (by simp) (by simp))
    · exact absurd h (W.toSup_labInCh_ne_nonAddr k₁ (by simp) (by simp))
    · exact absurd h (W.toSup_labInCh_ne_nonAddr k₁ (by simp) (by simp))
    · exact absurd h (W.toSup_labInCh_ne_nonAddr k₁ (by simp) (by simp))
    · exact absurd h (W.toSup_labInCh_ne_nonAddr k₁ (by simp) (by simp))
    · exact absurd h (W.toSup_labInCh_ne_nonAddr k₁ (by simp) (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h.symm (W.toSup_labInCh_ne_nonAddr k₂ (by simp) (by simp))
    · have := hsup_scr_inj _ _ h; simp only [Sum.inr.injEq, Sum.inl.injEq] at this; subst this; rfl
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · have := hsup_scr_inj _ _ h; simp at this
    · exact absurd h.symm (W.chScr_ne_toSup_scr s₂ _)
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h.symm (W.toSup_labInCh_ne_nonAddr k₂ (by simp) (by simp))
    · exact absurd h (W.ne_of (by simp))
    · rfl
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h.symm (W.toSup_labInCh_ne_nonAddr k₂ (by simp) (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · rfl
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h.symm (W.toSup_labInCh_ne_nonAddr k₂ (by simp) (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · have := W.inj h; simp only [qCh, Sum.inr.injEq, Sum.inl.injEq] at this; subst this; rfl
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h.symm (W.toSup_labInCh_ne_nonAddr k₂ (by simp) (by simp))
    · have := hsup_scr_inj _ _ h; simp at this
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · have := hsup_scr_inj _ _ h
      simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl, rfl⟩ := this; rfl
    · exact absurd h.symm (W.chScr_ne_toSup_scr s₂ _)
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h.symm (W.toSup_labInCh_ne_nonAddr k₂ (by simp) (by simp))
    · exact absurd h (W.chScr_ne_toSup_scr s₁ _)
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.chScr_ne_toSup_scr s₁ _)
    · have h1 := W.inj h
      simp only [chScr, scr, Sum.inr.injEq] at h1
      have h2 := (Fintype.equivFin (PackCallScr SB hl H hH1 hH chScrN Lr Lc Lin)).injective h1
      simp only [Sum.inr.injEq] at h2
      subst h2; rfl

/-- **Combined elementary packed child call** wrapping an already-`Elem` child `ElemLevel`
circuit with `addrDecoders`, locally-legalized `packedSupplyCirc`, `gChildBuild`, and clean
uncomputation (no `Circ.legal` on the child, exact coefficient `1` on child `tofCount`/`opCount`). -/
noncomputable def packedChildCall [Fintype ι] [DecidableEq ι] {CSF : CoherentSeedFam}
    (ch : ElemLevel CSF SB hl H hH1 (by omega))
    (W : PackCallWires SB hl H hH1 hH ch.scrN Lr Lc Lin ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (H + 1))
    (cA : Bool → Fin (Round.hcL l H) → Bool) : Circ ι :=
  W.toSup.packedChildWrap (packedSlotG SB hl hH ch.mat P cA)
    (ch.build Lr Lc (Lin + 1 + addrExp l H) (packedChildProg hl P cA) W.toChildLev)

/-- `packedChildCall` is directly `Circ.Elem` (no recursive `Circ.legal`). -/
theorem packedChildCall_elem [Fintype ι] [DecidableEq ι] {CSF : CoherentSeedFam}
    (ch : ElemLevel CSF SB hl H hH1 (by omega))
    (W : PackCallWires SB hl H hH1 hH ch.scrN Lr Lc Lin ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (H + 1))
    (cA : Bool → Fin (Round.hcL l H) → Bool) :
    (W.packedChildCall ch P cA).Elem :=
  W.toSup.elem_packedChildWrap _ (ch.build_elem _ _ _ _ _)

/-- Explicit Toffoli-count upper bound of `packedChildCall` (coefficient `1` on child cost). -/
theorem tofCount_packedChildCall_le [Fintype ι] [DecidableEq ι] {CSF : CoherentSeedFam}
    (ch : ElemLevel CSF SB hl H hH1 (by omega))
    (W : PackCallWires SB hl H hH1 hH ch.scrN Lr Lc Lin ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (H + 1))
    (cA : Bool → Fin (Round.hcL l H) → Bool) :
    (W.packedChildCall ch P cA).tofCount ≤
      (ch.cost.T_loc + 2 * Mgrp l (Depth.kk l - H) + 2 * qSz l (Depth.kk l - H) ^ 2 +
        (12 + 4 * SB.C_anc) * wLevH SB.bank hl (H + 1)) +
      (8 * ch.cost.indOps + 6) * (2 ^ Lr * 2 ^ (Lin + 1 + addrExp l H)) +
      (4 * ch.cost.readTot + 4 * wLevH SB.bank hl (H + 1) + 6) * 2 ^ Lc := by
  have hWrap := W.toSup.tofCount_packedChildWrap_le (packedSlotG SB hl hH ch.mat P cA)
    (ch.build Lr Lc (Lin + 1 + addrExp l H) (packedChildProg hl P cA) W.toChildLev)
  have hCh := (ch.build_bounds Lr Lc (Lin + 1 + addrExp l H) (packedChildProg hl P cA) W.toChildLev).2.1
  have h1 : (8 * ch.cost.indOps + 6) * (2 ^ Lr * 2 ^ (Lin + 1 + addrExp l H)) =
      8 * ch.cost.indOps * (2 ^ Lr * 2 ^ (Lin + 1 + addrExp l H)) +
      6 * (2 ^ Lr * 2 ^ (Lin + 1 + addrExp l H)) := by ring
  have h2 : (4 * ch.cost.readTot + 4 * wLevH SB.bank hl (H + 1) + 6) * 2 ^ Lc =
      4 * ch.cost.readTot * 2 ^ Lc + (4 * wLevH SB.bank hl (H + 1) + 6) * 2 ^ Lc := by ring
  unfold packedChildCall
  omega

/-- Explicit operation-count upper bound of `packedChildCall` (coefficient `1` on child cost,
exposing the routing CNOT term `6 * SB.C_anc * B.Rb * Mgrp l j` and scaled `readProd`). -/
theorem opCount_packedChildCall_le [Fintype ι] [DecidableEq ι] {CSF : CoherentSeedFam}
    (ch : ElemLevel CSF SB hl H hH1 (by omega))
    (W : PackCallWires SB hl H hH1 hH ch.scrN Lr Lc Lin ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (H + 1))
    (cA : Bool → Fin (Round.hcL l H) → Bool) :
    ((W.packedChildCall ch P cA).opCount : ℝ) ≤
      ((ch.cost.G_loc : ℝ) +
        4 * (Mgrp l (Depth.kk l - H) : ℝ) + 40 * (qSz l (Depth.kk l - H) : ℝ) ^ 2 +
        (126 + 36 * (SB.C_anc : ℝ)) * (wLevH SB.bank hl (H + 1) : ℝ) +
        6 * (SB.C_anc : ℝ) * ((SB.bank hl (Depth.kk l - H) (by omega)).Rb : ℝ) *
          (Mgrp l (Depth.kk l - H) : ℝ) + 9) +
      (32 * (ch.cost.indOps : ℝ) + 6) *
        ((2 : ℝ) ^ Lr * (2 : ℝ) ^ (Lin + 1 + addrExp l H)) +
      120 * ((ch.cost.readTot + 6 * wLevH SB.bank hl (H + 1) + 4 : ℕ) : ℝ) * (2 : ℝ) ^ Lc +
      96 * ((ch.cost.readProd * 2 ^ (1 + addrExp l H) +
          6 * (2 * wLevH SB.bank hl (H + 1) + 1) : ℕ) : ℝ) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) := by
  have hWrap := W.toSup.opCount_packedChildWrap_le (packedSlotG SB hl hH ch.mat P cA)
    (ch.build Lr Lc (Lin + 1 + addrExp l H) (packedChildProg hl P cA) W.toChildLev)
  have hCh := (ch.build_bounds Lr Lc (Lin + 1 + addrExp l H) (packedChildProg hl P cA) W.toChildLev).2.2
  have hpow1 : (2 : ℝ) ^ (Lin + 1) = 2 * (2 : ℝ) ^ Lin := by rw [pow_succ]; ring
  have hpow2 : (2 : ℝ) ^ (Lin + 1 + addrExp l H) =
      (2 : ℝ) ^ (1 + addrExp l H) * (2 : ℝ) ^ Lin := by
    rw [show Lin + 1 + addrExp l H = (1 + addrExp l H) + Lin by omega, pow_add]
  have hcastRT : ((ch.cost.readTot + 6 * wLevH SB.bank hl (H + 1) + 4 : ℕ) : ℝ) =
      (ch.cost.readTot : ℝ) + ((6 * wLevH SB.bank hl (H + 1) + 4 : ℕ) : ℝ) := by
    push_cast; ring
  have hcastRP : ((ch.cost.readProd * 2 ^ (1 + addrExp l H) +
      6 * (2 * wLevH SB.bank hl (H + 1) + 1) : ℕ) : ℝ) =
      (ch.cost.readProd : ℝ) * (2 : ℝ) ^ (1 + addrExp l H) +
      2 * ((3 * (2 * wLevH SB.bank hl (H + 1) + 1) : ℕ) : ℝ) := by
    push_cast; ring
  unfold packedChildCall
  rw [hcastRT, hcastRP, hpow2]
  rw [hpow1, hpow2] at hWrap
  rw [hpow2] at hCh
  linarith

/-- **Records theorem for `packedChildCall`**: consumes one parent pending phase state of width
`wLevH SB.bank hl (H + 1)` with exact matrix `packedParentMatAt` and applies the child unitary
on `W.qCh` with exact record weights `teleWeights (wLevH SB.bank hl (H + 1) + tauRec SB hl H)`. -/
theorem records_packedChildCall [Fintype ι] [DecidableEq ι] {CSF : CoherentSeedFam}
    (ch : ElemLevel CSF SB hl H hH1 (by omega))
    (W : PackCallWires SB hl H hH1 hH ch.scrN Lr Lc Lin ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (H + 1))
    (cA : Bool → Fin (Round.hcL l H) → Bool)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc]
    (E : Matrix (Bits ι) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 →
      GoodG W.labR (Fin.snoc W.labIn W.adj) W.gAdj z ∧
      (∀ s, z (W.scr s) = false) ∧
      (∀ β, z (W.rParent β) = false)) :
    RecordsAre (W.packedChildCall ch P cA)
      (pendOne (Fin.snoc (Fin.append (Fin.append W.labR W.labC) W.labIn) W.adj) W.rParent
        (fun (x : Bits (Fin (Lr + Lc + (Lin + 1)))) => Parity.blockQ
          (packedParentMatAt SB hl hH1 hH ch.mat
            (P (Prop21.labR (Lin := Lin + 1) x) (Prop21.labC (Lin := Lin + 1) x)
              (Fin.init (Prop21.labIn (Lin := Lin + 1) x)))
            (cA (Prop21.labIn (Lin := Lin + 1) x (Fin.last Lin))))) * E)
      (Colour.blk W.qCh (fun z =>
        execOp
          (Round.decU hl H
            (packedChildProg hl P cA (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.toSup.labInCh)))
          (z W.chAdj) (z W.chEn)) * E)
      (1 : Matrix Kc Kc ℂ)
      (teleWeights (wLevH SB.bank hl (H + 1) + tauRec SB hl H)) := by
  have hPeq :
      pendOne (Fin.snoc (Fin.append (Fin.append W.labR W.labC) W.labIn) W.adj) W.rParent
        (fun (x : Bits (Fin (Lr + Lc + (Lin + 1)))) => Parity.blockQ
          (packedParentMatAt SB hl hH1 hH ch.mat
            (P (Prop21.labR (Lin := Lin + 1) x) (Prop21.labC (Lin := Lin + 1) x)
              (Fin.init (Prop21.labIn (Lin := Lin + 1) x)))
            (cA (Prop21.labIn (Lin := Lin + 1) x (Fin.last Lin))))) =
      pendOne W.toSup.labX W.toSup.rParent
        (fun x => Parity.blockQ (packParentMat SB hl hH1 hH (packedSlotG SB hl hH ch.mat P cA) x)) := by
    rw [W.toSup_labX_eq_snoc]
    rfl
  rw [hPeq]
  unfold packedChildCall
  refine W.toSup.records_packedChildWrap
    (G := packedSlotG SB hl hH ch.mat P cA)
    (cChild := ch.build Lr Lc (Lin + 1 + addrExp l H) (packedChildProg hl P cA) W.toChildLev)
    (tauCh := tauRec SB hl H)
    (qCh := W.qCh)
    (A := fun z => execOp
      (Round.decU hl H
        (packedChildProg hl P cA (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.toSup.labInCh)))
      (z W.chAdj) (z W.chEn))
    W.qCh_ne_toSup
    (fun x x' hxx => ?_)
    (ChildExtra := fun z => ∀ s, z (W.chScr s) = false)
    (fun x x' hxx => ?_)
    (fun X hX => ?_)
    (fun z k hz => ?_)
  · have hR : x ∘ W.labR = x' ∘ W.labR := funext fun i =>
      hxx _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))
        (fun _ => W.ne_of (by simp)) (W.ne_of (by simp))
    have hC : x ∘ W.labC = x' ∘ W.labC := funext fun j =>
      hxx _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))
        (fun _ => W.ne_of (by simp)) (W.ne_of (by simp))
    have hIn : x ∘ W.toSup.labInCh = x' ∘ W.toSup.labInCh := funext fun k =>
      hxx _
        (fun _ h => W.toSup_labInCh_ne_nonAddr k (by simp) (by simp) h.symm)
        (fun _ h => W.toSup_labInCh_ne_nonAddr k (by simp) (by simp) h.symm)
        (fun _ h => W.toSup_labInCh_ne_nonAddr k (by simp) (by simp) h.symm)
        (fun h => W.toSup_labInCh_ne_nonAddr k (by simp) (by simp) h.symm)
    have hAdj : x W.chAdj = x' W.chAdj :=
      hxx _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))
        (fun _ => W.ne_of (by simp)) (W.ne_of (by simp))
    have hEn : x W.chEn = x' W.chEn :=
      hxx _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))
        (fun _ => W.ne_of (by simp)) (W.ne_of (by simp))
    rw [hR, hC, hIn, hAdj, hEn]
  · refine forall_congr' fun s => ?_
    have hs : x (W.chScr s) = x' (W.chScr s) :=
      hxx _
        (fun _ h => W.chScr_ne_toSup_scr s _ h.symm)
        (fun _ h => W.chScr_ne_toSup_scr s _ h.symm)
        (fun _ h => W.chScr_ne_toSup_scr s _ h.symm)
        (fun h => W.chScr_ne_toSup_scr s _ h.symm)
    rw [hs]
  · have hRec := ch.build_records Lr Lc (Lin + 1 + addrExp l H) (packedChildProg hl P cA)
      W.toChildLev X (fun z k hz => by
        obtain ⟨hG, hyW, hScr⟩ := hX z k hz
        exact ⟨hG, ⟨hyW, hScr⟩⟩)
    have hMat : (fun u (c : Fin (nTrH hl H)) (_ : Fin 3) =>
        Parity.blockQ (ch.mat (packedChildProg hl P cA (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) c)) =
      (fun u (c : Fin (nTrH hl H)) (_ : Fin 3) =>
        Parity.blockQ (packChildMat SB hl hH (packedSlotG SB hl hH ch.mat P cA) c u)) := by
      funext u c _
      rw [packChildMat_packedSlotG]
    rw [hMat] at hRec
    exact hRec
  · obtain ⟨hg, hscr, hr⟩ := hE z k hz
    exact ⟨fun s => hscr _, funext hr, hg, fun s => hscr _⟩

/-- **`ColourCore.CallSpec` witness for `packedChildCall`**: directly instantiates `CallSpec`
for any `ColWires` placement sharing `(adj, p, r ∘ Sum.inr, qCh, chAdj, chEn)` with `W`. -/
theorem callSpec_packedChildCall [Fintype ι] [DecidableEq ι] {CSF : CoherentSeedFam}
    (ch : ElemLevel CSF SB hl H hH1 (by omega))
    (W : PackCallWires SB hl H hH1 hH ch.scrN Lr Lc Lin ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (H + 1))
    (cA : Bool → Fin (Round.hcL l H) → Bool)
    {ColAnc : Type}
    (Wcol : ColWires ι (Round.hcL l H) (Round.jcL l H)
      (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)
      (Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) H) ColAnc)
    (hadj : Wcol.adj = W.adj)
    (hp : Wcol.p = W.p)
    (hr : Wcol.r ∘ Sum.inr = W.rIntra)
    (hqCh : Wcol.qCh = W.qCh)
    (hchAdj : Wcol.chAdj = W.chAdj)
    (hchEn : Wcol.chEn = W.chEn)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] :
    CallSpec Wcol
      (fun z p r => Round.decU hl H
        ((P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).2
          (Round.encBL hl H p, Round.encBL hl H r)))
      cA
      (pendOne (Fin.snoc (Fin.append (Fin.append W.labR W.labC) W.labIn) W.adj) W.rParent
        (fun (x : Bits (Fin (Lr + Lc + (Lin + 1)))) => Parity.blockQ
          (packedParentMatAt SB hl hH1 hH ch.mat
            (P (Prop21.labR (Lin := Lin + 1) x) (Prop21.labC (Lin := Lin + 1) x)
              (Fin.init (Prop21.labIn (Lin := Lin + 1) x)))
            (cA (Prop21.labIn (Lin := Lin + 1) x (Fin.last Lin))))))
      (fun z => GoodG W.labR (Fin.snoc W.labIn W.adj) W.gAdj z ∧
        (∀ s, z (W.scr s) = false) ∧
        (∀ β, z (W.rParent β) = false))
      (teleWeights (wLevH SB.bank hl (H + 1) + tauRec SB hl H))
      (W.packedChildCall ch P cA) Kc where
  elem := W.packedChildCall_elem ch P cA
  records X hX := by
    have hrec := W.records_packedChildCall ch P cA X hX
    have hOp : Colour.blk W.qCh (fun z =>
        execOp
          (Round.decU hl H
            (packedChildProg hl P cA (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.toSup.labInCh)))
          (z W.chAdj) (z W.chEn)) =
      childSelOp Wcol
        (fun z p r => Round.decU hl H
          ((P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).2
            (Round.encBL hl H p, Round.encBL hl H r)))
        cA := by
      unfold childSelOp
      rw [hqCh, hadj, hchAdj, hchEn]
      congr 1
      funext z
      congr 2
      unfold packedChildProg packedChildDesc
      dsimp only
      have hinit : Fin.init (fun i => (z ∘ W.toSup.labInCh) (Fin.castAdd (addrExp l H) i)) =
          z ∘ W.labIn := by
        funext i
        simp only [Fin.init, Function.comp_apply, PackSupWires.labInCh, Fin.append_left,
          toSup_labInP, labInAdj]
        rw [Fin.snoc_castSucc]
      have hlast : (z ∘ W.toSup.labInCh) (Fin.castAdd (addrExp l H) (Fin.last Lin)) = z W.adj := by
        simp only [Function.comp_apply, PackSupWires.labInCh, Fin.append_left, toSup_labInP,
          labInAdj]
        rw [Fin.snoc_last]
      have hyA : (fun i => (z ∘ W.toSup.labInCh) (Fin.natAdd (Lin + 1) i)) =
          z ∘ addrReg l H (Sum.elim Wcol.p (Wcol.r ∘ Sum.inr)) := by
        funext i
        have haddrEq : W.addr = Sum.elim Wcol.p (Wcol.r ∘ Sum.inr) := by
          funext a; rcases a with v | v
          · simp [hp, p]
          · simp [hr, rIntra]
        simp [PackSupWires.labInCh, Fin.append_right, toSup_addr, addrReg, haddrEq]
      rw [hinit, hlast, hyA, altToBits_symm_addrReg]
    rwa [hOp] at hrec

end PackCallWires

end PackedChildCall

end Graded.Prop21
