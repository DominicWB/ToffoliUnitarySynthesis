import GradedSynthesis.Level.Inv
import GradedSynthesis.Level.Mode
import GradedSynthesis.Level.WordNode
import GradedSynthesis.Level.TsChain
import GradedSynthesis.Level.RRev
import GradedSynthesis.Level.PShift
import GradedSynthesis.Level.ELoad
import GradedSynthesis.Level.EPrep
import GradedSynthesis.Walsh.Family

/-!
# The wires of an invocation

An invocation of a node program at height `h + 1` is a call on the canonical wires
`P.CW (h + 1) Lr Lc Li (ScN …)`. Its scratch `ScN` holds, besides the scratch `Scc` shared by its
child calls:

* the enable wire `en` (`μ 0 ⊕ μ 1`);
* the indicators of its full label `(internal, inner, direction)`: the internal indicators `e'`
  and the combined indicators `g'` (rows × internal), passed to the child calls (Eq. (221));
* the read scratch of the child calls (words, target, auxiliary wire) and the read scratch of the
  seed loads;
* the registers of the two basis words (mode wires, seed, scratch);
* the registers of the packed supply other than its label (group indicators, entry indicators and
  flags, the `3H` destination pairs, the stored registers) and the bank's scratch;
* the ancillas of the node wrapper and of the timestamp transpositions;
* the shared registers of the colour slots (the child calls' mode wires and the computed bits).

`IW` is the wire type of the invocation; the named wires below place every component.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

open Prog Round Depth Supply Bank

/-- The supply's registers other than the label (`Supply.Reg L q H w = Fin L ⊕ RegR q H w`). -/
abbrev RegR (q H w : ℕ) : Type :=
  (Fin q × Fin q) ⊕ Fin q ⊕ Fin q ⊕ (Fin q × Fin q) ⊕ (Fin q × Fin q) ⊕
    (Fin H × Fin 3 × Fin (w + w)) ⊕ (Fin H × Parity.Enc q × Fin (w + w))

example (L q H w : ℕ) : Supply.Reg L q H w = (Fin L ⊕ RegR q H w) := rfl

/-- The seed bits of a basis word at height `h + 1`. -/
abbrev rS (l h : ℕ) : ℕ := Walsh.WG.rW (uB l h) (bB l h) (tW l)

/-- The scratch of a basis word at height `h + 1`. -/
abbrev SwT (l h : ℕ) : Type := Walsh.WG.Sw (uB l h) (bB l h) (tW l)

/-- The child work wires of a node at height `h + 1`. -/
abbrev CWt (l h : ℕ) : Type := WW4 (gridExp l) (hcL l) (jcL l) h

/-- The child data wires of a node at height `h + 1`. -/
abbrev CDt (l h : ℕ) : Type := DW (bexp l) (hcL l) (jcL l) h

/-- The internal label bits of the child calls of an invocation at height `h + 1` with `Li`
internal bits: the invocation's own, its inner label, its direction. -/
abbrev Lch {l : ℕ} (P : Plan l) (h Li : ℕ) : ℕ := Li + P.Lin (h + 1) + 1

/-- The registers of the packed supply kept in the scratch: group indicators, the registers
other than the label, the bank's scratch. -/
abbrev SupS {l : ℕ} (P : Plan l) (h : ℕ) : Type :=
  Fin (P.sp h).M ⊕ (RegR (P.sp h).q (Hn l h) (P.wid h) ⊕
    PkS (P.sp h).q (Hn l h) (P.wid h) (P.sp h).Rb (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb))

/-- The shared registers of the colour slots: the child calls' mode wires and the computed bits. -/
abbrev PieceR (l h : ℕ) : Type :=
  Fin 2 ⊕ ((Fin 6 ⊕ Fin 23) ⊕ ((Fin 1 ⊕ Fin (2 * hcL l h)) ⊕
    (Fin 1 ⊕ Fin (nWg (hcL l h) (jcL l h) (CWt l h)))))

/-- The ancillas of the timestamp transpositions. -/
abbrev TsA (l h : ℕ) : Type := Fin (hcL l h + Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)) + 2)

/-- The local registers of an invocation: node ancillas, timestamp ancillas, shared slot
registers, and the child calls' scratch. -/
abbrev ScL (l h : ℕ) (Scc : Type) : Type := (Fin 5 ⊕ Fin 2) ⊕ (TsA l h ⊕ (PieceR l h ⊕ Scc))

/-- The word registers and the supply's registers, then the local registers. -/
abbrev ScW {l : ℕ} (P : Plan l) (h : ℕ) (Scc : Type) : Type :=
  (Fin 2 ⊕ (Fin (rS l h) ⊕ SwT l h)) ⊕ (SupS P h ⊕ ScL l h Scc)

/-- The read scratch of the child calls and of the seed loads, then the registers above. -/
abbrev ScR {l : ℕ} (P : Plan l) (h Lc : ℕ) (Scc : Type) : Type :=
  (((Bits (Fin Lc) × Fin (P.kr h)) ⊕ (Fin (P.kr h) ⊕ Unit))) ⊕
    ((((Bits (Fin Lc) × Fin (rS l h)) ⊕ Unit)) ⊕ ScW P h Scc)

/-- **The scratch of an invocation at height `h + 1`.** -/
abbrev ScN {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) : Type :=
  Unit ⊕ (Bits (Fin (Lch P h Li)) ⊕ ((Bits (Fin Lr) × Bits (Fin (Lch P h Li))) ⊕ ScR P h Lc Scc))

section Inst

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc]

noncomputable instance instDecEqSupS : DecidableEq (SupS P h) := inferInstanceAs (DecidableEq (Fin (P.sp h).M ⊕
  (RegR (P.sp h).q (Hn l h) (P.wid h) ⊕
    PkS (P.sp h).q (Hn l h) (P.wid h) (P.sp h).Rb (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb))))
instance instFintypeSupS : Fintype (SupS P h) := inferInstanceAs (Fintype (Fin (P.sp h).M ⊕
  (RegR (P.sp h).q (Hn l h) (P.wid h) ⊕
    PkS (P.sp h).q (Hn l h) (P.wid h) (P.sp h).Rb (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb))))
noncomputable instance instDecEqScL : DecidableEq (ScL l h Scc) :=
  inferInstanceAs (DecidableEq ((Fin 5 ⊕ Fin 2) ⊕ (TsA l h ⊕ (PieceR l h ⊕ Scc))))
noncomputable instance instFintypeScL : Fintype (ScL l h Scc) :=
  inferInstanceAs (Fintype ((Fin 5 ⊕ Fin 2) ⊕ (TsA l h ⊕ (PieceR l h ⊕ Scc))))
noncomputable instance instDecEqScW : DecidableEq (ScW P h Scc) :=
  inferInstanceAs (DecidableEq ((Fin 2 ⊕ (Fin (rS l h) ⊕ SwT l h)) ⊕ (SupS P h ⊕ ScL l h Scc)))
noncomputable instance instFintypeScW : Fintype (ScW P h Scc) :=
  inferInstanceAs (Fintype ((Fin 2 ⊕ (Fin (rS l h) ⊕ SwT l h)) ⊕ (SupS P h ⊕ ScL l h Scc)))
noncomputable instance instDecEqScR : DecidableEq (ScR P h Lc Scc) :=
  inferInstanceAs (DecidableEq ((((Bits (Fin Lc) × Fin (P.kr h)) ⊕ (Fin (P.kr h) ⊕ Unit))) ⊕
    ((((Bits (Fin Lc) × Fin (rS l h)) ⊕ Unit)) ⊕ ScW P h Scc)))
noncomputable instance instFintypeScR : Fintype (ScR P h Lc Scc) :=
  inferInstanceAs (Fintype ((((Bits (Fin Lc) × Fin (P.kr h)) ⊕ (Fin (P.kr h) ⊕ Unit))) ⊕
    ((((Bits (Fin Lc) × Fin (rS l h)) ⊕ Unit)) ⊕ ScW P h Scc)))
noncomputable instance instDecEqScN : DecidableEq (ScN P h Lr Lc Li Scc) :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bits (Fin (Lch P h Li)) ⊕
    ((Bits (Fin Lr) × Bits (Fin (Lch P h Li))) ⊕ ScR P h Lc Scc))))
noncomputable instance instFintypeScN : Fintype (ScN P h Lr Lc Li Scc) :=
  inferInstanceAs (Fintype (Unit ⊕ (Bits (Fin (Lch P h Li)) ⊕
    ((Bits (Fin Lr) × Bits (Fin (Lch P h Li))) ⊕ ScR P h Lc Scc))))

end Inst

/-- **The wires of an invocation at height `h + 1`.** -/
abbrev IW {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) : Type :=
  P.CW (h + 1) Lr Lc Li (ScN P h Lr Lc Li Scc)

section Inst2

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc]

noncomputable instance instDecEqIW : DecidableEq (IW P h Lr Lc Li Scc) :=
  inferInstanceAs (DecidableEq (P.CW (h + 1) Lr Lc Li (ScN P h Lr Lc Li Scc)))
noncomputable instance instFintypeIW : Fintype (IW P h Lr Lc Li Scc) :=
  inferInstanceAs (Fintype (P.CW (h + 1) Lr Lc Li (ScN P h Lr Lc Li Scc)))

end Inst2

section Names

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type)

/-- A scratch wire. -/
abbrev sN (v : ScN P h Lr Lc Li Scc) : IW P h Lr Lc Li Scc := CallW.sc v

/-- The enable wire. -/
def enW : IW P h Lr Lc Li Scc := sN P h Lr Lc Li Scc (.inl ())
/-- The internal indicators of the full label. -/
def eW' (b : Bits (Fin (Lch P h Li))) : IW P h Lr Lc Li Scc := sN P h Lr Lc Li Scc (.inr (.inl b))
/-- The combined indicators of the full label. -/
def gW' (p : Bits (Fin Lr) × Bits (Fin (Lch P h Li))) : IW P h Lr Lc Li Scc :=
  sN P h Lr Lc Li Scc (.inr (.inr (.inl p)))
/-- The read scratch of the child calls: words. -/
def cwd (ck : Bits (Fin Lc) × Fin (P.kr h)) : IW P h Lr Lc Li Scc :=
  sN P h Lr Lc Li Scc (.inr (.inr (.inr (.inl (.inl ck)))))
/-- The read scratch of the child calls: target. -/
def ctw (k : Fin (P.kr h)) : IW P h Lr Lc Li Scc :=
  sN P h Lr Lc Li Scc (.inr (.inr (.inr (.inl (.inr (.inl k))))))
/-- The read scratch of the child calls: auxiliary wire. -/
def cax : IW P h Lr Lc Li Scc := sN P h Lr Lc Li Scc (.inr (.inr (.inr (.inl (.inr (.inr ()))))))
/-- The read scratch of the seed loads: words. -/
def swd (ck : Bits (Fin Lc) × Fin (rS l h)) : IW P h Lr Lc Li Scc :=
  sN P h Lr Lc Li Scc (.inr (.inr (.inr (.inr (.inl (.inl ck))))))
/-- The read scratch of the seed loads: auxiliary wire. -/
def sax : IW P h Lr Lc Li Scc := sN P h Lr Lc Li Scc (.inr (.inr (.inr (.inr (.inl (.inr ()))))))
/-- The mode wires of the basis words. -/
def wμ (i : Fin 2) : IW P h Lr Lc Li Scc :=
  sN P h Lr Lc Li Scc (.inr (.inr (.inr (.inr (.inr (.inl (.inl i)))))))
/-- The seed register of the basis words. -/
def wsd (k : Fin (rS l h)) : IW P h Lr Lc Li Scc :=
  sN P h Lr Lc Li Scc (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inl k))))))))
/-- The scratch of the basis words. -/
def wsc (x : SwT l h) : IW P h Lr Lc Li Scc :=
  sN P h Lr Lc Li Scc (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr x))))))))
/-- The supply's registers kept in the scratch. -/
def sup (x : SupS P h) : IW P h Lr Lc Li Scc :=
  sN P h Lr Lc Li Scc (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))
/-- The ancillas of the sign and flag step. -/
def anSW (k : Fin 5) : IW P h Lr Lc Li Scc :=
  sN P h Lr Lc Li Scc (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inl k)))))))))
/-- The ancillas of the grade step. -/
def anGW (k : Fin 2) : IW P h Lr Lc Li Scc :=
  sN P h Lr Lc Li Scc (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr k)))))))))
/-- The ancillas of the timestamp transpositions. -/
def tsW (k : TsA l h) : IW P h Lr Lc Li Scc :=
  sN P h Lr Lc Li Scc (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl k)))))))))
/-- The shared registers of the colour slots. -/
def pcW (x : PieceR l h) : IW P h Lr Lc Li Scc :=
  sN P h Lr Lc Li Scc (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))))
/-- The scratch of the child calls. -/
def chW (x : Scc) : IW P h Lr Lc Li Scc :=
  sN P h Lr Lc Li Scc (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x))))))))))

/-- The node's wires: the persistent wires read through the node identification `eN4`. -/
noncomputable def q4W (x : NW4 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) : IW P h Lr Lc Li Scc :=
  CallW.per (eN4 h x)

/-- The direction of the invocation. -/
def waW : IW P h Lr Lc Li Scc := CallW.md 1

end Names

end Level

end Graded

namespace Graded

namespace Level

open Prog Round Depth Supply Bank

section Place

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type)

/-- The resource register of the invocation (its single packed phase state). -/
def rW (i : Fin (P.wid (h + 1) + P.wid (h + 1))) : IW P h Lr Lc Li Scc :=
  CallW.res ⟨0, by simp [nbOf]⟩ i

/-- **The placement of the packed supply's registers**: the outer label on the label of the
read-only region, the group indicators, the other registers and the bank's scratch in the
scratch, the parent register on the resource register, the group and entry registers on the inner
label. -/
def supPl : USup.UReg (Lr + Lc + Li) (P.sp h).M (P.sp h).q (Hn l h) (P.wid h) (P.sp h).Rb
    (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb) (P.gI h) (P.kI h) → IW P h Lr Lc Li Scc
  | .inl (.inl i) => Fin.addCases (fun i' => CallW.ro (RoC.labO i'))
      (fun a => sup P h Lr Lc Li Scc (.inl a)) i
  | .inl (.inr x) => sup P h Lr Lc Li Scc (.inr (.inl x))
  | .inr (.inl s) => sup P h Lr Lc Li Scc (.inr (.inr s))
  | .inr (.inr (.inl i)) => rW P h Lr Lc Li Scc i
  | .inr (.inr (.inr (.inl j))) => CallW.li (Fin.castAdd (P.kI h) j)
  | .inr (.inr (.inr (.inr j))) => CallW.li (Fin.natAdd (P.gI h) j)

lemma supPl_lab (i : Fin (Lr + Lc + Li)) :
    supPl P h Lr Lc Li Scc (.inl (.inl (Fin.castAdd (P.sp h).M i))) = CallW.ro (RoC.labO i) := by
  simp [supPl]

lemma supPl_ind (a : Fin (P.sp h).M) :
    supPl P h Lr Lc Li Scc (.inl (.inl (Fin.natAdd (Lr + Lc + Li) a))) =
      sup P h Lr Lc Li Scc (.inl a) := by
  simp [supPl]

lemma castAdd_ne_natAdd'' {m n : ℕ} (j : Fin m) (j' : Fin n) : Fin.castAdd n j ≠ Fin.natAdd m j' := by
  intro hh
  have := congrArg Fin.val hh
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

lemma supPl_injective : Function.Injective (supPl P h Lr Lc Li Scc) := by
  have hlab := RoC.labO_injective (Lr := Lr) (Lc := Lc) (Li := Li) (Kr := P.kr (h + 1))
  have key : ∀ x y, supPl P h Lr Lc Li Scc x = supPl P h Lr Lc Li Scc y → x = y := by
    rintro ((i | x) | (s | (r | (j | j)))) ((i' | x') | (s' | (r' | (j' | j'))))
    all_goals
      first
      | (induction i using Fin.addCases <;> induction i' using Fin.addCases <;>
          simp [supPl, sup, sN, CallW.sc, CallW.ro] <;>
          intro hh <;> exact hlab hh)
      | (induction i using Fin.addCases <;>
          simp [supPl, sup, sN, rW, CallW.sc, CallW.ro, CallW.res, CallW.li])
      | (induction i' using Fin.addCases <;>
          simp [supPl, sup, sN, rW, CallW.sc, CallW.ro, CallW.res, CallW.li])
      | (simp only [supPl, sup, sN, rW, CallW.sc, CallW.res, CallW.li, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq, true_and, imp_false]
         first
         | exact fun hh => hh
         | exact fun hh => congrArg _ hh
         | exact fun hh => Fin.castAdd_injective _ _ hh
         | exact fun hh => Fin.natAdd_injective _ _ hh
         | exact castAdd_ne_natAdd'' _ _
         | exact fun hh => castAdd_ne_natAdd'' _ _ hh.symm)
  exact key

end Place

end Level

end Graded
