import GradedSynthesis.Gen.PrgLeafRule
import GradedSynthesis.Gen.BankBatch
import GradedSynthesis.Gen.SupPacked
import GradedSynthesis.Gen.LvlSup
import GradedSynthesis.Gen.BasicCode
import GradedSynthesis.Level.IChild
import GradedSynthesis.Level.ISup
import GradedSynthesis.Level.IWord
import GradedSynthesis.Level.RtFin

/-!
# Annotated descriptions and their counted annotation (Theorem 2.2, Section 7)

The circuit of a call at height `h` reads, besides the selected programs (the descriptions
`FDesc F h` of `Round/Seeds.lean`), the matrices `Ψ` of the phase states it consumes
(`Level/Psi.lean`, Sections 6.2–7.1, Lemma 6.2). The matrix of a colour of a node at height `h + 2`
is the dense bank matrix (Lemma 6.2) whose triple matrices are matrices of the colours of the
children of the node; at height `1` it is the lookup matrix of Eq. (187) of the leaf strings of
the children. The compiler computes them once, bottom-up, and stores them in the description.

* `ATr F h`: **annotated descriptions**: leaf strings at the leaves; at a node of height `h + 1`
  the seed pair, the stored matrices of its colours (one per time slot `i`, the matrix of the
  colour `colF l h i` as rows of bits) and the annotated children (`Cell → ATr F h`). `forgetA`
  forgets the annotations; `AnnOK`: every stored matrix is `Ψ h` of the compact table
  (`Plan.childFam`) of its colour, for every bundle position, recursively.
* `PlanR`, `PlanR.OK`: the counted public data of the recursion (`Level.Plan`): counted families
  on ranks, indexed by the height, computing the widths, the label sizes, the supplies' numbers,
  banks and encodings, and the positions of the compact addresses in the inner labels.
* Ranks: `rk_bits_sum`, `testBit_rk`; Horner's rule `hornerC`, `rkBitsC` (`rkBitsC_val`).
* `cellA`, `childFam_eq`: the cell of the child selected by a compact table; `cellC`, `kidC`:
  its counted cell and the counted child (`cellC_val`, `kidC_val`); `leafBitC`: a bit of a leaf
  string; `stEntC`: an entry of the stored matrices (`stEntC_annOK`: of a correctly annotated
  node, the entries of `Ψ`).
* `bankMatR`, **`bv_bankMatR`**: the entries of the dense bank matrix `SupPub.bankMat`
  (Lemma 6.2) from counted triple matrices; `labC`: the rank of the inner label of an alternative;
  `supGR`: the bits of the triple matrices read from stored matrices (`supGR_val`).
* `ent1C`, `entSC`: the entries of the stored matrices of a node at height `1` and `h + 2`
  (`ent1C_val`, `entSC_val`); `matC`: all stored matrices of a node (`matC_val`).
* **`annC`**, **`annC_spec`**: the counted annotation (children first, then the stored matrices
  from the children's annotations) forgets to the description and annotates correctly.

The ranks are those of `Semantics/Enum.lean`: bit strings little-endian, the colour of slot `i`
has rank `i` (`rk_colF`). The costs are in `Gen/DscAnnCost.lean`.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Gen

namespace Dsc

open Exec Graded.Round Graded.Level Graded.Sec5 Graded.Prog

section Types

variable {l : ℕ} (F : SeedFamily l)

/-- **The annotated descriptions** of height `h`: leaf strings at the leaves; at height `h + 1`
the seed pair, the stored matrices of the colours (one per time slot, rows of bits) and the
annotated children. -/
abbrev ATr : ℕ → Type
  | 0 => Bits (Fin (KL l))
  | h + 1 => SeedPair F h × List (List (List Bool)) × (Cell (shp l) h → ATr h)

/-- **The description of an annotated description**: the annotations forgotten. -/
def forgetA : (h : ℕ) → ATr F h → FDesc F h
  | 0, x => x
  | h + 1, x => (x.1, fun c => forgetA h (x.2.2 c))

@[simp] lemma forgetA_zero (x : ATr F 0) : forgetA F 0 x = x := rfl

lemma forgetA_succ (h : ℕ) (x : ATr F (h + 1)) :
    forgetA F (h + 1) x = (x.1, fun c => forgetA F h (x.2.2 c)) := rfl

end Types

/-- **A matrix over `𝔽₂` as rows of bits.** -/
def matL {w : ℕ} (M : Matrix (Fin w) (Fin w) (ZMod 2)) : List (List Bool) :=
  List.ofFn fun r => List.ofFn fun s => decide (M r s = 1)

section Ok

variable {l : ℕ} (F : SeedFamily l) (P : Plan l) (hl : 4095 ≤ l)

/-- **Correct annotations**: at every node of height `h + 1` the stored matrix of time slot `i`
is the matrix `Ψ h` of the compact table of the colour `colF l h i` of the node (for every
bundle position), recursively. -/
def AnnOK : (h : ℕ) → ATr F h → Prop
  | 0, _ => True
  | h + 1, x => (∀ b : Fin (nbOf h), x.2.1 = List.ofFn fun i : Fin (2 ^ hcL l h) =>
      matL (P.Ψ hl h (P.childFam hl h (forgetA F (h + 1) x) (colF l h i)) b)) ∧
      ∀ c, AnnOK h (x.2.2 c)

end Ok

/-! ### Ranks of bit strings -/

section Ranks

/-- The rank of a bit string is the sum of its bits times the powers of two. -/
lemma rk_bits_sum {n : ℕ} (g : Bits (Fin n)) :
    ((Rk.rk g : Fin (Rk.card (Bits (Fin n)))) : ℕ) =
      ∑ i : Fin n, (g i).toNat * 2 ^ (i : ℕ) := by
  rw [Rk.rk_fun]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Rk.rk_bool, Rk.card_bool]
  cases g i <;> rfl

/-- **Bit `e` of the rank of a bit string is its bit `e`.** -/
lemma testBit_rk {n : ℕ} (v : Bits (Fin n)) (e : Fin n) :
    ((Rk.rk v : Fin (Rk.card (Bits (Fin n)))) : ℕ).testBit e = v e := by
  have h1 : ((finFunctionFinEquiv.symm (Rk.rk v) e : Fin 2) : ℕ) =
      (Rk.rk v : ℕ) / 2 ^ (e : ℕ) % 2 := finFunctionFinEquiv_symm_apply_val _ _
  have h2 : finFunctionFinEquiv.symm (Rk.rk v) e = Rk.rk (v e) := by
    show finFunctionFinEquiv.symm (finFunctionFinEquiv fun i => Rk.rk (v i)) e = _
    rw [Equiv.symm_apply_apply]
  rw [Nat.testBit_eq_decide_div_mod_eq, ← h1, h2, Rk.rk_bool]
  cases v e <;> rfl

/-- The rank of a bit string on a ranked type is the rank of its bits in the order of the
ranks. -/
lemma rk_pi_eq {ι : Type} [Rk ι] (p : ι → Bool) :
    ((Rk.rk p : Fin (Rk.card (ι → Bool))) : ℕ) =
      ((Rk.rk (fun i : Fin (Rk.card ι) => p (Rk.unrk i)) :
        Fin (Rk.card (Fin (Rk.card ι) → Bool))) : ℕ) := rfl

/-- **Horner's rule from the top bit**: `hornerC bR k acc = acc 2^k + ∑_{i<k} b_i 2^i`, the bit
`b_i` given by the counted test `bR i`; one doubling and one sum per bit. -/
def hornerC (bR : ℕ → Cnt Bool) : ℕ → ℕ → Cnt ℕ
  | 0, acc => pure acc
  | k + 1, acc => do
    let b ← bR k
    let d ← mulC 2 acc
    let a ← addN d b.toNat
    hornerC bR k a

lemma hornerC_val (bR : ℕ → Cnt Bool) : ∀ (k acc : ℕ),
    (hornerC bR k acc).val = acc * 2 ^ k + ∑ i : Fin k, (bR i).val.toNat * 2 ^ (i : ℕ)
  | 0, acc => by simp [hornerC]
  | k + 1, acc => by
    simp only [hornerC, val_bind, mulC_val, addN_val, hornerC_val bR k, Fin.sum_univ_castSucc,
      Fin.val_castSucc, Fin.val_last, pow_succ]
    ring

/-- **The counted rank of a bit string of length `n`** whose bit `i` is the counted test `bR i`. -/
def rkBitsC (n : ℕ) (bR : ℕ → Cnt Bool) : Cnt ℕ := hornerC bR n 0

lemma rkBitsC_val {n : ℕ} (bR : ℕ → Cnt Bool) (g : Bits (Fin n))
    (hb : ∀ i : Fin n, (bR i).val = g i) :
    (rkBitsC n bR).val = ((Rk.rk g : Fin (Rk.card (Bits (Fin n)))) : ℕ) := by
  rw [rkBitsC, hornerC_val, rk_bits_sum, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb]

end Ranks

/-! ### The counted public data -/

/-- **The counted public data of the recursion** (`Level.Plan`): the leaf address split, the top
height, and counted families on ranks, indexed by the height: the widths `wid`, the group bits
`gI`, the inner label bits `Lin`, the numbers of groups `M`, the sides `q` and the bank vertices
`Rb` of the supplies, their banks `m'`, the ranks of the group and entry encodings `encG.symm`,
`enc.symm`, and the positions `(eIn h).symm` of the compact addresses in the inner labels. -/
structure PlanR where
  /-- The high leaf address bits. -/
  ah : ℕ
  /-- The low leaf address bits. -/
  al : ℕ
  /-- The top height. -/
  top : ℕ
  /-- The widths. -/
  widR : ℕ → Cnt ℕ
  /-- The group bits of the inner labels. -/
  gIR : ℕ → Cnt ℕ
  /-- The inner label bits. -/
  LinR : ℕ → Cnt ℕ
  /-- The numbers of groups of the supplies. -/
  MR : ℕ → Cnt ℕ
  /-- The sides of the squares of the supplies. -/
  qR : ℕ → Cnt ℕ
  /-- The numbers of bank vertices per side of the supplies. -/
  RbR : ℕ → Cnt ℕ
  /-- The banks of the supplies. -/
  mR : ℕ → ℕ → ℕ → Cnt (ℕ × ℕ)
  /-- The ranks of the group encodings. -/
  encGR : ℕ → ℕ → Cnt ℕ
  /-- The ranks of the entry encodings. -/
  encR : ℕ → ℕ → Cnt ℕ
  /-- The positions of the compact addresses in the inner labels. -/
  eInR : ℕ → ℕ → Cnt ℕ

/-- **The counted public data computes the plan `P`.** -/
structure PlanR.OK {l : ℕ} (P : Plan l) (R : PlanR) : Prop where
  ah : R.ah = P.ah
  al : R.al = P.al
  top : R.top = P.top
  wid : ∀ h, (R.widR h).val = P.wid h
  gI : ∀ h, (R.gIR h).val = P.gI h
  Lin : ∀ h, (R.LinR h).val = P.Lin h
  M : ∀ h, (R.MR h).val = (P.sp h).M
  q : ∀ h, (R.qR h).val = (P.sp h).q
  Rb : ∀ h, (R.RbR h).val = (P.sp h).Rb
  m : ∀ h (a : Fin (P.sp h).M) (t : Fin (Supply.nEv (P.sp h).q (Hn l h))),
    (R.mR h a t).val = ((((P.sp h).m' a t).1 : ℕ), (((P.sp h).m' a t).2 : ℕ))
  encG : ∀ h (a : Fin (P.sp h).M),
    (R.encGR h a).val = ((Rk.rk ((P.sp h).encG.symm a) : Fin (Rk.card (Bits (Fin (P.gI h))))) : ℕ)
  enc : ∀ h (s : Fin (P.sp h).q × Fin (P.sp h).q),
    (R.encR h (Rk.rk s : Fin (Rk.card (Fin (P.sp h).q × Fin (P.sp h).q)))).val =
      ((Rk.rk ((P.sp h).enc.symm s) : Fin (Rk.card (Bits (Fin (P.kI h))))) : ℕ)
  eIn : ∀ h (hh : h ≤ P.top) (x : LeafCall.AdG (hcL l h) (jcL l h)),
    (R.eInR h (Rk.rk x : Fin (Rk.card (LeafCall.AdG (hcL l h) (jcL l h))))).val =
      (((P.eIn h hh).symm x : Fin (P.Lin h)) : ℕ)

/-! ### The child of a compact table -/

section Child

variable {l : ℕ} (F : SeedFamily l) (P : Plan l) (hl : 4095 ≤ l)

/-- **The cell of the child** selected by the compact table of colour `t` of a node at height
`h + 1` at the inner label `v` (`Plan.childFam`). -/
def cellA (h : ℕ) (t : Fin (hcL l h) → Bool) (v : Bits (Fin (P.Lin h))) : Cell (shp l) h :=
  if hh : h ≤ P.top then
    (encBL hl h ((fun x => v ((P.eIn h hh).symm x)) ∘ Sum.inl),
      encBL hl h (nbr t ((fun x => v ((P.eIn h hh).symm x)) ∘ Sum.inl)
        ((fun x => v ((P.eIn h hh).symm x)) ∘ Sum.inr)))
  else (encBL hl h (fun _ => false), encBL hl h (fun _ => false))

lemma childFam_eq (h : ℕ) (N : FDesc F (h + 1)) (t : Fin (hcL l h) → Bool)
    (v : Bits (Fin (P.Lin h))) : P.childFam hl h N t v = N.2 (cellA P hl h t v) := by
  unfold Plan.childFam cellA
  split_ifs <;> rfl

end Child

/-! ### The counted child of a compact table -/

section ChildC

variable {l : ℕ} (F : SeedFamily l) (R : PlanR)

/-- **The counted cell of the child** of a node at height `h + 1` selected by the compact table of
the colour of rank `tr` at the inner label of rank `vr` (`cellA`): above the top height the cell
`(0, 0)`; below it, the ranks of the compact address `p` (its bit `x` is the bit
`(eIn h).symm (inl x)` of the label) and of the neighbour `nbr t p u` (group bits of `p` xored
with the bits of the colour, intra-group bits `(eIn h).symm (inr k)` of the label), both by
Horner's rule. -/
def cellC (hc jc h tr vr : ℕ) : Cnt (ℕ × ℕ) := do
  let c ← ltC R.top h
  if c then pure (0, 0) else do
    let n ← addN hc jc
    let p ← rkBitsC n fun i => do
      let e ← R.eInR h i
      testBitC vr e
    let q ← rkBitsC n fun i => do
      let c' ← ltC i hc
      if c' then do
        let e ← R.eInR h i
        let b ← testBitC vr e
        let s ← testBitC tr i
        pure (xor b s)
      else do
        let j ← addN jc i
        let e ← R.eInR h j
        testBitC vr e
    pure (p, q)

/-- **The child at a cell given by the ranks of its parts**, one operation: the children of a
node are stored by cell. -/
def childLk {h : ℕ} (ch : Cell (shp l) h → ATr F h) (c : ℕ × ℕ) : Cnt (ATr F h) := do
  tick 1
  pure (if hc : c.1 < (shp l).R h ∧ c.2 < (shp l).R h then ch (⟨c.1, hc.1⟩, ⟨c.2, hc.2⟩)
    else ch (⟨0, (shp l).hR h⟩, ⟨0, (shp l).hR h⟩))

/-- **The counted child of a compact table** (`Plan.childFam`): the child of the children `ch` of
a node at height `h + 1` selected by the colour of rank `tr` at the inner label of rank `vr`. -/
def kidC (h : ℕ) (ch : Cell (shp l) h → ATr F h) (tr vr : ℕ) : Cnt (ATr F h) := do
  let c ← cellC R (hcL l h) (jcL l h) h tr vr
  childLk F ch c

/-- **A bit of a leaf string**, one operation. -/
def leafBitC (x : ATr F 0) (k : ℕ) : Cnt Bool := do
  tick 1
  pure (if hk : k < KL l then x ⟨k, hk⟩ else false)

end ChildC

/-- **An entry of the stored matrices of a node**: slot `i`, row `r`, column `s`, by three counted
lookups. -/
def stEntC (ms : List (List (List Bool))) (i r s : ℕ) : Cnt Bool := do
  let m ← Bank.nthC [] ms i
  let row ← Bank.nthC [] m r
  Bank.nthC false row s

lemma stEntC_val (ms : List (List (List Bool))) (i r s : ℕ) :
    (stEntC ms i r s).val = ((ms.getD i []).getD r []).getD s false := by
  simp only [stEntC, val_bind, Bank.nthC_val]

section ChildVal

variable {l : ℕ} (F : SeedFamily l) {R : PlanR} {P : Plan l} (hl : 4095 ≤ l)

/-- The rank of a bit string on the block wires is its encoding. -/
lemma encBL_val (h : ℕ) (p : Bits (FW (hcL l h) (jcL l h))) :
    ((encBL hl h p : Fin ((shp l).R h)) : ℕ) =
      ((Rk.rk (fun i : Fin (hcL l h + jcL l h) => p (Rk.unrk i)) :
        Fin (Rk.card (Bits (Fin (hcL l h + jcL l h))))) : ℕ) := by
  rw [encBL, Rk.eqvOfCard_apply]
  rfl

lemma rk_false (n : ℕ) :
    ((Rk.rk (fun _ : Fin n => false) : Fin (Rk.card (Bits (Fin n)))) : ℕ) = 0 := by
  rw [rk_bits_sum]
  simp

/-- **The counted cell is the cell of the child.** -/
theorem cellC_val (hR : R.OK P) (h : ℕ) (t : Fin (hcL l h) → Bool) (v : Bits (Fin (P.Lin h))) :
    (cellC R (hcL l h) (jcL l h) h (Rk.rk t : Fin (Rk.card (Fin (hcL l h) → Bool)))
      (Rk.rk v : Fin (Rk.card (Bits (Fin (P.Lin h)))))).val =
      (((cellA P hl h t v).1 : ℕ), ((cellA P hl h t v).2 : ℕ)) := by
  unfold cellC cellA
  by_cases hh : h ≤ P.top
  · have hc : decide (R.top < h) = false := by rw [hR.top]; simpa using hh
    simp only [val_bind, ltC_val, hc, Bool.false_eq_true, if_false, addN_val, val_pure,
      dif_pos hh]
    rw [encBL_val, encBL_val]
    congr 1
    · refine rkBitsC_val _ _ fun i => ?_
      have e := hR.eIn h hh (Sum.inl (Rk.unrk i))
      rw [Rk.rk_inl, Rk.rk_unrk] at e
      simp only [val_bind, testBitC_val, Function.comp_apply]
      rw [e, testBit_rk]
    · refine rkBitsC_val _ _ fun i => ?_
      have hi := Rk.rk_unrk (α := FW (hcL l h) (jcL l h)) i
      rcases hu : (Rk.unrk i : FW (hcL l h) (jcL l h)) with k | k
      · rw [hu] at hi
        have hik : (i : ℕ) = k := by rw [← hi]; rfl
        have hlt : decide ((i : ℕ) < hcL l h) = true := by rw [hik]; simp
        have e := hR.eIn h hh (Sum.inl (Sum.inl k))
        rw [Rk.rk_inl, Rk.rk_inl, Rk.rk_fin, ← hik] at e
        simp only [val_bind, ltC_val, hlt, if_true, testBitC_val, val_pure, e, testBit_rk, nbr,
          Function.comp_apply, Sum.elim_inl, gx, grpB]
        rw [show (i : ℕ) = ((k : Fin (hcL l h)) : ℕ) from hik, testBit_rk]
      · rw [hu] at hi
        have hik : (i : ℕ) = hcL l h + k := by rw [← hi]; rfl
        have hlt : decide ((i : ℕ) < hcL l h) = false := by rw [hik]; simp
        have e := hR.eIn h hh (Sum.inr k)
        rw [Rk.rk_inr, Rk.rk_fin] at e
        have e2 : Rk.card (FW (hcL l h) (jcL l h)) + (k : ℕ) = jcL l h + i := by
          rw [hik]; show hcL l h + jcL l h + (k : ℕ) = _; ring
        rw [e2] at e
        simp only [val_bind, ltC_val, hlt, Bool.false_eq_true, if_false, addN_val, testBitC_val,
          e, testBit_rk, nbr, Function.comp_apply, Sum.elim_inr]
  · have hc : decide (R.top < h) = true := by rw [hR.top]; simpa using hh
    simp only [val_bind, ltC_val, hc, if_true, val_pure, dif_neg hh]
    rw [encBL_val]
    exact (congrArg₂ Prod.mk (rk_false _) (rk_false _)).symm

lemma childLk_val {h : ℕ} (ch : Cell (shp l) h → ATr F h) (c : Cell (shp l) h) :
    (childLk F ch ((c.1 : ℕ), (c.2 : ℕ))).val = ch c := by
  simp only [childLk, val_bind, val_pure, dif_pos (And.intro c.1.isLt c.2.isLt)]

/-- **The counted child is the child of the compact table.** -/
theorem kidC_val (hR : R.OK P) (h : ℕ) (ch : Cell (shp l) h → ATr F h)
    (t : Fin (hcL l h) → Bool) (v : Bits (Fin (P.Lin h))) :
    (kidC F R h ch (Rk.rk t : Fin (Rk.card (Fin (hcL l h) → Bool)))
      (Rk.rk v : Fin (Rk.card (Bits (Fin (P.Lin h)))))).val = ch (cellA P hl h t v) := by
  simp only [kidC, val_bind]
  rw [cellC_val hl hR h t v, childLk_val]

lemma leafBitC_val (x : ATr F 0) (k : Fin (KL l)) : (leafBitC F x k).val = x k := by
  simp only [leafBitC, val_bind, val_pure, dif_pos k.isLt]

end ChildVal

/-! ### Reading the stored matrices -/

section Read

variable {l : ℕ} (F : SeedFamily l) (P : Plan l) (hl : 4095 ≤ l)

lemma bv_decide_one (z : ZMod 2) : bv (decide (z = 1)) = z := by
  fin_cases z <;> rfl

lemma getD_matL {w : ℕ} (M : Matrix (Fin w) (Fin w) (ZMod 2)) (r s : Fin w) :
    ((matL M).getD r []).getD s false = decide (M r s = 1) := by
  simp only [matL, CRule.getD_ofFn']

/-- **The stored matrices of a correctly annotated node, entrywise.** -/
theorem stEntC_annOK {h : ℕ} {x : ATr F (h + 1)} (hx : AnnOK F P hl (h + 1) x)
    (b : Fin (nbOf h)) (i : Fin (2 ^ hcL l h)) (r s : Fin (P.wid h)) :
    bv (stEntC x.2.1 i r s).val =
      P.Ψ hl h (P.childFam hl h (forgetA F (h + 1) x) (colF l h i)) b r s := by
  rw [stEntC_val, hx.1 b, CRule.getD_ofFn', getD_matL, bv_decide_one]

/-- The rank of the colour of a time slot is the slot. -/
lemma rk_colF (h : ℕ) (i : Fin (2 ^ hcL l h)) :
    ((Rk.rk (colF l h i) : Fin (Rk.card (Fin (hcL l h) → Bool))) : ℕ) = i :=
  (Gen.Level.colFR_val l h i).symm

end Read

/-! ### The entries of the dense bank matrices -/

section Bank

/-- **An entry of the dense bank matrix** of a supply (`Level.SupPub.bankMat`, Lemma 6.2): the
entry of `BatchW.Fhat` with one tile per event (`Gen.Bank.FhatR`) of the bank data on the empty
label (`Supply.bankDataR`) of the triple matrices `G a s c`, whose entry `(i, j)` is the counted
bit `GR a (rk s) c i j`; `nev` events, tiles of width `w`. -/
def bankMatR (M nev w q : ℕ) (mR : ℕ → ℕ → Cnt (ℕ × ℕ))
    (GR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (p p' : ℕ) : Cnt Bool :=
  Bank.FhatR M nev w mR Bank.oneTileR (fun _ => pure w)
    (fun a e x y => Supply.bankDataR q (Supply.evER q) (fun _ a' r c i j => GR a' r c i j) 0 a e
      x y) p p'

/-- **The counted entries of the dense bank matrix.** -/
theorem bv_bankMatR {g k H : ℕ} (S : SupPub g k H) {w : ℕ} (hw : 0 < w)
    (G : Fin S.M → Fin S.q × Fin S.q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (GR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hm : ∀ (a : Fin S.M) (t : Fin (Supply.nEv S.q H)),
      (mR a t).val = (((S.m' a t).1 : ℕ), ((S.m' a t).2 : ℕ)))
    (hG : ∀ (a : Fin S.M) (s : Fin S.q × Fin S.q) (c : Fin H) (i j : Fin w),
      bv (GR a (Rk.rk s : Fin (Rk.card (Fin S.q × Fin S.q))) c i j).val = G a s c i j)
    (p p' : Fin (S.Rb * w)) :
    bv (bankMatR S.M (Supply.nEv S.q H) w S.q mR GR p p').val = S.bankMat hw G p p' := by
  unfold bankMatR SupPub.bankMat
  refine Bank.bv_FhatR (Graded.Bank.oneTile (Supply.nEv S.q H) w hw) S.m' _ mR Bank.oneTileR
    (fun _ => pure w) _ hm (fun t => Bank.oneTileR_val _ w hw t) (fun _ => rfl)
    (fun a e x y => ?_) p p'
  have h0 := Supply.bv_bankDataR (Lx := 0) (Supply.evE S.q H) (fun _ => G) (Supply.evER S.q)
    (fun _ a' r c i j => GR a' r c i j) (fun e => Supply.evER_val S.q H e)
    (fun _ a s c i j => hG a s c i j) (fun i => i.elim0) a e x y
  rw [rk_bits_zero] at h0
  exact h0

end Bank

/-! ### The counted annotation -/

/-- **A counted tabulation of a function on a finite type**: all its values computed, one more
operation per argument (the children of a node are stored by cell). -/
def tabC {α β : Type} [Fintype α] (f : α → Cnt β) : Cnt (α → β) :=
  ⟨fun a => (f a).val, ∑ a, ((f a).cost + 1)⟩

@[simp] lemma tabC_val {α β : Type} [Fintype α] (f : α → Cnt β) :
    (tabC f).val = fun a => (f a).val := rfl

lemma tabC_cost {α β : Type} [Fintype α] (f : α → Cnt β) :
    (tabC f).cost = ∑ a, ((f a).cost + 1) := rfl

section Entries

variable {l : ℕ} (F : SeedFamily l) (R : PlanR)

/-- **The counted rank of the inner label of an alternative** `(a, s)` of the supply at height
`h + 1` (`s` of rank `p`): `Fin.append (encG.symm a) (enc.symm s)` has rank
`encG.symm a + 2^{gI h} enc.symm s`; `pg = 2^{gI h}`. -/
def labC (h pg a p : ℕ) : Cnt ℕ := do
  let ga ← R.encGR h a
  let ks ← R.encR h p
  let t ← mulC pg ks
  addN ga t

/-- **A bit of a triple matrix of the supply at height `h + 1`** from the programs `nodeR vr`
at the inner labels of rank `vr`: entry `(i, j)` of the stored matrix of slot `slotOf c` of the
program of the alternative `(a, s)` (`s` of rank `p`). -/
def supGR (h pg : ℕ) (nodeR : ℕ → Cnt (ATr F (h + 1))) (a p c i j : ℕ) : Cnt Bool := do
  let vr ← labC R h pg a p
  let y ← nodeR vr
  let sl ← Gen.Level.slotOfR h c
  stEntC y.2.1 sl i j

/-- **The bits of the leaf strings read by the lookup matrix of a node at height one**: bit `k`
of the leaf string of the child selected by the compact table of the colour of rank `tr` at the
address of ranks `(h, β)`, whose rank is `h + 2^{ah} β` (`ph = 2^{ah}`); the empty label of the
lookup is not read. -/
def ent1F (ch : Cell (shp l) 0 → ATr F 0) (tr ph : ℕ) (_x hr βr k : ℕ) : Cnt Bool := do
  let t ← mulC ph βr
  let vr ← addN hr t
  let y ← kidC F R 0 ch tr vr
  leafBitC F y k

/-- **An entry of the lookup matrix of a node at height one** (`Ψ 0` of a compact table,
Eq. (187)): the padded table (`XorLk.lkFR`) of the bits `ent1F`; `ph = 2^{ah}`, `plK = 2^{al} K`. -/
def ent1C (ch : Cell (shp l) 0 → ATr F 0) (tr ph plK r s : ℕ) : Cnt Bool :=
  XorLk.lkFR ph plK (KL l) (ent1F F R ch tr ph) 0 r s

/-- **An entry of the dense bank matrix of a node at height `h + 2`** (`Ψ (h + 1)` of a compact
table, Lemma 6.2): the triple `c` of the alternative `(a, s)` is the stored matrix of slot
`slotOf c` of the child selected by the compact table of the colour of rank `tr` at the inner
label of the alternative; `M` groups, `nev` events, width `w`, side `q`, `pg = 2^{gI h}`. -/
def entSC (h : ℕ) (ch : Cell (shp l) (h + 1) → ATr F (h + 1)) (tr M nev w q pg r s : ℕ) :
    Cnt Bool :=
  bankMatR M nev w q (R.mR h) (supGR F R h pg (kidC F R (h + 1) ch tr)) r s

/-- **The stored matrices of a node at height `h + 1`** from its annotated children: for every
time slot `i` the matrix of the colour of slot `i` (whose rank is `i`), row by row. -/
def matC : (h : ℕ) → (Cell (shp l) h → ATr F h) → Cnt (List (List (List Bool)))
  | 0, ch => do
    let hp ← pow2C (hcL l 0)
    let ph ← pow2C R.ah
    let pl ← pow2C R.al
    let plK ← mulC pl (KL l)
    let w ← R.widR 0
    let is ← rangeC hp
    let ws ← rangeC w
    mapC (fun i => mapC (fun r => mapC (fun s => ent1C F R ch i ph plK r s) ws) ws) is
  | h + 1, ch => do
    let hp ← pow2C (hcL l (h + 1))
    let w ← R.widR (h + 1)
    let wc ← R.widR h
    let M ← R.MR h
    let q ← R.qR h
    let H ← Gen.Level.HnR h (hcL l h)
    let nev ← Supply.nEvR q H
    let g ← R.gIR h
    let pg ← pow2C g
    let is ← rangeC hp
    let ws ← rangeC w
    mapC (fun i => mapC (fun r => mapC (fun s => entSC F R h ch i M nev wc q pg r s) ws) ws) is

/-- **The counted annotation of a description**: the children first, then the stored matrices of
the node computed from the children's annotations. -/
def annC : (h : ℕ) → FDesc F h → Cnt (ATr F h)
  | 0, N => pure N
  | h + 1, N => do
    let ch ← tabC (fun c => annC h (N.2 c))
    let ms ← matC F R h ch
    pure (N.1, ms, ch)

end Entries

section EntriesVal

variable {l : ℕ} (F : SeedFamily l) {R : PlanR} {P : Plan l} (hl : 4095 ≤ l)

lemma labC_val (hR : R.OK P) (h : ℕ) (a : Fin (P.sp h).M) (s : Fin (P.sp h).q × Fin (P.sp h).q) :
    (labC R h (2 ^ P.gI h) a (Rk.rk s : Fin (Rk.card (Fin (P.sp h).q × Fin (P.sp h).q)))).val =
      ((Rk.rk (Fin.append ((P.sp h).encG.symm a) ((P.sp h).enc.symm s) :
        Bits (Fin (P.Lin (h + 1)))) : Fin (Rk.card (Bits (Fin (P.Lin (h + 1)))))) : ℕ) := by
  simp only [labC, val_bind, mulC_val, addN_val, hR.encG, hR.enc]
  exact (PrgLeaf.rk_append _ _).symm

/-- **The counted bits of the triple matrices** from correctly annotated programs. -/
theorem supGR_val (hR : R.OK P) (h : ℕ) (nodeR : ℕ → Cnt (ATr F (h + 1)))
    (hnode : ∀ v : Bits (Fin (P.Lin (h + 1))),
      AnnOK F P hl (h + 1) (nodeR (Rk.rk v : Fin (Rk.card (Bits (Fin (P.Lin (h + 1))))))).val)
    (a : Fin (P.sp h).M) (s : Fin (P.sp h).q × Fin (P.sp h).q) (c : Fin (Hn l h))
    (i j : Fin (P.wid h)) :
    bv (supGR F R h (2 ^ P.gI h) nodeR a (Rk.rk s) c i j).val =
      P.Ψ hl h (P.childFam hl h (forgetA F (h + 1) (nodeR (Rk.rk (Fin.append
        ((P.sp h).encG.symm a) ((P.sp h).enc.symm s) : Bits (Fin (P.Lin (h + 1)))) :
        Fin (Rk.card (Bits (Fin (P.Lin (h + 1))))))).val) (colF l h (slotOf l h c)))
        (bunOf l h c) i j := by
  simp only [supGR, val_bind]
  rw [labC_val hR h a s, Gen.Level.slotOfR_val l h c]
  exact stEntC_annOK F P hl (hnode _) (bunOf l h c) (slotOf l h c) i j

/-- **The entries of the lookup matrix of a node at height one.** -/
theorem ent1C_val (hR : R.OK P) (ch : Cell (shp l) 0 → ATr F 0) (t : Fin (hcL l 0) → Bool)
    (b : Fin (nbOf 0)) (r s : Fin (P.wid 0)) :
    bv (ent1C F R ch (Rk.rk t : Fin (Rk.card (Fin (hcL l 0) → Bool))) (2 ^ P.ah)
      (2 ^ P.al * KL l) r s).val = P.Ψ (F := F) hl 0 (fun v => ch (cellA P hl 0 t v)) b r s := by
  have hf : ∀ (x : Bits (Fin 0)) (a : Bits (Fin P.ah)) (β : Bits (Fin P.al)) (k : Fin (KL l)),
      (ent1F F R ch (Rk.rk t : Fin (Rk.card (Fin (hcL l 0) → Bool))) (2 ^ P.ah)
        (Rk.rk x : Fin (Rk.card (Bits (Fin 0)))) (Rk.rk a : Fin (Rk.card (Bits (Fin P.ah))))
        (Rk.rk β : Fin (Rk.card (Bits (Fin P.al)))) k).val =
        ch (cellA P hl 0 t (Fin.append a β)) k := by
    intro x a β k
    have e := kidC_val F hl hR 0 ch t (Fin.append a β)
    have e2 := PrgLeaf.rk_append a β
    simp only [ent1F, val_bind, mulC_val, addN_val]
    rw [← e2]
    exact (congrArg (fun y => (leafBitC F y k).val) e).trans (leafBitC_val F _ k)
  have h0 := XorLk.lkFR_val (L := 0) (ah := P.ah) (al := P.al) (K := KL l)
    (fun _ a c => ch (cellA P hl 0 t (Fin.append a c))) _ hf (fun i => i.elim0) r s
  rw [rk_bits_zero] at h0
  exact h0

/-- A bit whose value in `𝔽₂` is `z` is `decide (z = 1)`. -/
lemma eq_decide_of_bv {x : Bool} {z : ZMod 2} (h : bv x = z) : x = decide (z = 1) := by
  rw [← h, PrgLeaf.decide_bv]

/-- **The entries of the dense bank matrix of a node at height `h + 2`.** -/
theorem entSC_val (hR : R.OK P) (h : ℕ) (ch : Cell (shp l) (h + 1) → ATr F (h + 1))
    (hch : ∀ c, AnnOK F P hl (h + 1) (ch c)) (t : Fin (hcL l (h + 1)) → Bool)
    (b : Fin (nbOf (h + 1))) (r s : Fin (P.wid (h + 1))) :
    bv (entSC F R h ch (Rk.rk t : Fin (Rk.card (Fin (hcL l (h + 1)) → Bool))) (P.sp h).M
      (Supply.nEv (P.sp h).q (Hn l h)) (P.wid h) (P.sp h).q (2 ^ P.gI h) r s).val =
      P.Ψ hl (h + 1) (fun v => forgetA F (h + 1) (ch (cellA P hl (h + 1) t v))) b r s := by
  have hk : ∀ v : Bits (Fin (P.Lin (h + 1))),
      (kidC F R (h + 1) ch (Rk.rk t : Fin (Rk.card (Fin (hcL l (h + 1)) → Bool)))
        (Rk.rk v : Fin (Rk.card (Bits (Fin (P.Lin (h + 1))))))).val =
        ch (cellA P hl (h + 1) t v) := fun v => kidC_val F hl hR (h + 1) ch t v
  refine bv_bankMatR (P.sp h) (P.wid_pos h) _ (R.mR h) _ (hR.m h) (fun a s' c i j => ?_) r s
  rw [supGR_val F hl hR h _ (fun v => by rw [hk]; exact hch _) a s' c i j, hk]

/-- **The counted stored matrices of a node.** -/
theorem matC_val (hR : R.OK P) : ∀ (h : ℕ) (ch : Cell (shp l) h → ATr F h),
    (∀ c, AnnOK F P hl h (ch c)) → ∀ b : Fin (nbOf h),
    (matC F R h ch).val = List.ofFn fun i : Fin (2 ^ hcL l h) =>
      matL (P.Ψ hl h (fun v => forgetA F h (ch (cellA P hl h (colF l h i) v))) b)
  | 0, ch, _, b => by
    simp only [matC, val_bind, pow2C_val, mulC_val, hR.wid, hR.ah, hR.al, rangeC_val', mapC_val]
    refine PrgLeaf.map_range_ofFn _ _ fun i => ?_
    refine PrgLeaf.map_range_ofFn _ _ fun r => ?_
    refine PrgLeaf.map_range_ofFn _ _ fun s => ?_
    refine eq_decide_of_bv ?_
    have e := ent1C_val F hl hR ch (colF l 0 i) b r s
    rw [rk_colF] at e
    exact e
  | h + 1, ch, hch, b => by
    simp only [matC, val_bind, pow2C_val, hR.wid, hR.M, hR.q, hR.gI, Gen.Level.HnR_val,
      Supply.nEvR_val, rangeC_val', mapC_val]
    refine PrgLeaf.map_range_ofFn _ _ fun i => ?_
    refine PrgLeaf.map_range_ofFn _ _ fun r => ?_
    refine PrgLeaf.map_range_ofFn _ _ fun s => ?_
    refine eq_decide_of_bv ?_
    have e := entSC_val F hl hR h ch hch (colF l (h + 1) i) b r s
    rw [rk_colF] at e
    exact e

/-- **The counted annotation annotates correctly**: it forgets to the description, and every
stored matrix is the matrix `Ψ` of the colour of its slot. -/
theorem annC_spec (hR : R.OK P) : ∀ (h : ℕ) (N : FDesc F h),
    forgetA F h (annC F R h N).val = N ∧ AnnOK F P hl h (annC F R h N).val
  | 0, N => ⟨rfl, trivial⟩
  | h + 1, N => by
    have ih := fun c => annC_spec hR h (N.2 c)
    have hf : forgetA F (h + 1) (annC F R (h + 1) N).val = N := by
      show (N.1, fun c => forgetA F h (annC F R h (N.2 c)).val) = N
      exact Prod.ext rfl (funext fun c => (ih c).1)
    refine ⟨hf, fun b => ?_, fun c => (ih c).2⟩
    rw [hf]
    show (matC F R h fun c => (annC F R h (N.2 c)).val).val = _
    rw [matC_val F hl hR h _ (fun c => (ih c).2) b]
    refine congrArg List.ofFn (funext fun i => congrArg matL (congrArg (fun D => P.Ψ hl h D b)
      (funext fun v => ?_)))
    rw [childFam_eq, (ih _).1]

end EntriesVal

end Dsc

end Gen

end Graded
