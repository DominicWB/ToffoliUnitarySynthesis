import GradedSynthesis.Level.Ctx
import GradedSynthesis.Level.USupply
import GradedSynthesis.Level.PShift
import GradedSynthesis.Round.Final
import GradedSynthesis.Lookup.Xor

/-!
# The public data of the recursion and the matrices of the phase states

The circuit of every program of a given dimension has the same shape (Section 7); what varies
are the tables. This file fixes the **public data** of the recursion for the layout at `l`
(`Plan l`) and defines, by recursion on the height, the matrix `Ψ h D b` of the `b`-th phase state
consumed by a call at height `h` whose selected programs form the local family `D` (the
program of every value of the call's inner label).

* `SupPub g k H`: the packed supply of an invocation whose inner label has `g + k` bits (group and
  entry of Section 6.4): `M` groups, squares of side `q`, a bank of `M` induced matchings with
  `nEv q H` events on `Rb` vertices (Lemma 6.2) and routing data passing the bank's tests.
* `Plan l`: the leaf address split `ah + al` (Eq. (187)), the top height, the inner label split
  of every node level, the supplies, and the identification of the inner labels with the compact
  addresses of the caller below the top height (`eA`, `eL`).
* `Plan.wid`: the widths: `wid 0 = wd ah al K` (the lookup width), `wid (h + 1) = Rb · wid h`
  (Eq. (191)).
* `Plan.childFam`: the compact table of the children of one colour of a node.
* `Plan.Ψ`: the matrices; at the leaves the lookup matrix of Eq. (187) (both lookups of a call
  use it), at a node the dense bank matrix of Lemma 6.2 whose triple `(i, b)` of alternative
  `(group, entry)` is the matrix of slot `i`, bundle `b` of that alternative (Proposition 6.3).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Level

open Prog Round Depth Supply Bank

/-- **The public data of a packed supply** (Sections 6.3, 6.4): the inner label of `g + k` bits
read as a group (`g` bits) and an entry (`k` bits) of a square of side `q`; a bank of `M` induced
matchings with the `nEv q H` events of `H` triples on `Rb` vertices per side; routing data passing
the bank's tests. -/
structure SupPub (g k H : ℕ) where
  M : ℕ
  q : ℕ
  Rb : ℕ
  encG : Bits (Fin g) ≃ Fin M
  enc : Bits (Fin k) ≃ Fin q × Fin q
  m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb
  hm : IsBank m'
  rt : Router Rb (nEv q H)
  hrt : BatchW.Tests m' rt

/-- **The dense bank matrix** of a supply for the triple matrices `G a s c` of group `a`, entry `s`
and triple `c`, with tiles of width `w`. -/
noncomputable def SupPub.bankMat {g k H : ℕ} (P : SupPub g k H) {w : ℕ} (hw : 0 < w)
    (G : Fin P.M → Fin P.q × Fin P.q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2)) :
    Matrix (Fin (P.Rb * w)) (Fin (P.Rb * w)) (ZMod 2) :=
  BatchW.Fhat (oneTile (nEv P.q H) w hw) P.m'
    (bankData (Lx := 0) (evE P.q H) (fun _ => G) fun i => i.elim0)

/-- **The packed matrix of the supply is the block form of the dense bank matrix** of the triple
matrices at the label. -/
lemma packedQ_eq_bankMat {g k H Lx : ℕ} (P : SupPub g k H) {w : ℕ} (hw : 0 < w)
    (G : Bits (Fin Lx) → Fin P.M → Fin P.q × Fin P.q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (x : Bits (Fin Lx)) :
    packedQ hw G P.m' x = Parity.blockQ (P.bankMat hw (G x)) := rfl

/-- The number of phase states consumed by a call at height `h`: two lookups at a leaf, one
packed phase at a node. -/
def nbOf : ℕ → ℕ
  | 0 => 2
  | _ + 1 => 1

/-- The number of triples of a node at height `h + 1`: one triple per colour, two at the last
internal level (the two lookups of a leaf call). -/
def Hn (l h : ℕ) : ℕ := nbOf h * 2 ^ hcL l h

/-- **The public data of the recursion** for the layout at `l`. The leaf calls' inner label is the
compact address of a node at height `1`, split as `ah + al` for the lookup of Eq. (187); the
invocation at height `h + 1` has an inner label of `gI h + kI h` bits, read as group and entry by
the supply `sp h`. Below the top height `top` this inner label is the compact address of the
caller at height `h + 2` (`eA`); the invocation at the top height has no caller, and its inner
label may be empty. -/
structure Plan (l : ℕ) where
  ah : ℕ
  al : ℕ
  eL : Fin (ah + al) ≃ LeafCall.AdG (hcL l 0) (jcL l 0)
  top : ℕ
  gI : ℕ → ℕ
  kI : ℕ → ℕ
  eA : ∀ h, h < top → (Fin (gI h + kI h) ≃ LeafCall.AdG (hcL l (h + 1)) (jcL l (h + 1)))
  sp : ∀ h, SupPub (gI h) (kI h) (Hn l h)

/-- The colours of a node at height `h + 1` in the order of the time slots. -/
def csL (l h : ℕ) : List (Fin (hcL l h) → Bool) := (Sec2.colList (hcL l h)).reverse

lemma length_colList : ∀ h, (Sec2.colList h).length = 2 ^ h
  | 0 => rfl
  | h + 1 => by
    simp only [Sec2.colList, List.length_append, List.length_map, length_colList h, pow_succ]
    ring

lemma length_csL (l h : ℕ) : (csL l h).length = 2 ^ hcL l h := by
  rw [csL, List.length_reverse, length_colList]

lemma nbOf_pos : ∀ h, 0 < nbOf h
  | 0 => by simp [nbOf]
  | _ + 1 => by simp [nbOf]

/-- The time slot of triple `c` of a node at height `h + 1`. -/
def slotOf (l h : ℕ) (c : Fin (Hn l h)) : Fin (2 ^ hcL l h) :=
  ⟨c / nbOf h, by
    rw [Nat.div_lt_iff_lt_mul (nbOf_pos h)]
    have h1 : (c : ℕ) < nbOf h * 2 ^ hcL l h := c.2
    linarith⟩

/-- The bundle position of triple `c` within its time slot. -/
def bunOf (l h : ℕ) (c : Fin (Hn l h)) : Fin (nbOf h) := ⟨c % nbOf h, Nat.mod_lt _ (nbOf_pos h)⟩

/-- The colour of time slot `i` in the forward direction. -/
def colF (l h : ℕ) (i : Fin (2 ^ hcL l h)) : Fin (hcL l h) → Bool :=
  (csL l h).get ⟨i, by rw [length_csL]; exact i.2⟩

namespace Plan

variable {l : ℕ} (P : Plan l)

/-- **The widths of the phase states** consumed by a call at height `h`: the lookup width at the
leaves, `Rb · wid h` at height `h + 1`. -/
def wid : ℕ → ℕ
  | 0 => LeafCall.wd P.ah P.al (KL l)
  | h + 1 => (P.sp h).Rb * wid h

/-- The inner label bits of a call at height `h`. -/
def Lin : ℕ → ℕ
  | 0 => P.ah + P.al
  | h + 1 => P.gI h + P.kI h

/-- The inner label of a call at height `h` as the compact address of its caller (a node at
height `h + 1`). -/
def eIn : (h : ℕ) → h ≤ P.top → (Fin (P.Lin h) ≃ LeafCall.AdG (hcL l h) (jcL l h))
  | 0, _ => P.eL
  | h + 1, hh => P.eA h (by omega)

variable {F : SeedFamily l} (hl : 4095 ≤ l)

/-- **The compact table of one colour of a node**: at the inner label `v` of a child call,
read as the compact address `(p, r_intra)`, the child at the cell `(p, nbr t p r_intra)`. (Above
the top height, where no node has children, a fixed child.) -/
noncomputable def childFam (h : ℕ) (N : FDesc F (h + 1)) (t : Fin (hcL l h) → Bool)
    (v : Bits (Fin (P.Lin h))) : FDesc F h :=
  if hh : h ≤ P.top then
    let a : Bits (LeafCall.AdG (hcL l h) (jcL l h)) := fun x => v ((P.eIn h hh).symm x)
    N.2 (encBL hl h (a ∘ Sum.inl), encBL hl h (nbr t (a ∘ Sum.inl) (a ∘ Sum.inr)))
  else N.2 (encBL hl h (fun _ => false), encBL hl h (fun _ => false))

lemma childFam_of_le (h : ℕ) (hh : h ≤ P.top) (N : FDesc F (h + 1)) (t : Fin (hcL l h) → Bool)
    (v : Bits (Fin (P.Lin h))) :
    P.childFam hl h N t v =
      N.2 (encBL hl h ((fun x => v ((P.eIn h hh).symm x)) ∘ Sum.inl),
        encBL hl h (nbr t ((fun x => v ((P.eIn h hh).symm x)) ∘ Sum.inl)
          ((fun x => v ((P.eIn h hh).symm x)) ∘ Sum.inr))) := by
  unfold childFam
  rw [dif_pos hh]

/-- The supplies have at least one vertex per side. -/
lemma Rb_pos (h : ℕ) : 0 < (P.sp h).Rb := by
  have hM : 0 < (P.sp h).M := by
    have := (P.sp h).encG.symm.symm (fun _ => false)
    exact Fin.pos this
  have hq : 0 < (P.sp h).q := by
    have := (P.sp h).enc (fun _ => false)
    exact Fin.pos this.1
  have hH : 0 < nEv (P.sp h).q (Hn l h) := by
    unfold nEv Hn
    have h1 := nbOf_pos h
    positivity
  exact Fin.pos ((P.sp h).m' ⟨0, hM⟩ ⟨0, hH⟩).1

/-- The widths are positive. -/
lemma wid_pos : ∀ h, 0 < P.wid h
  | 0 => by
    show 0 < LeafCall.wd P.ah P.al (KL l)
    unfold LeafCall.wd
    exact lt_max_of_lt_left (by positivity)
  | h + 1 => Nat.mul_pos (P.Rb_pos h) (wid_pos h)

/-- **The matrices of the phase states** consumed by a call at height `h` whose selected
programs form the local family `D`: the lookup matrix of Eq. (187) at the leaves (for both
lookups); at a node, the dense bank matrix whose triple `c` of alternative `(a, s)` is the matrix
of the child calls of time slot `slotOf c` (colour `colF`), bundle `bunOf c`, of the program
`D (a, s)`. -/
noncomputable def Ψ : (h : ℕ) → (Bits (Fin (P.Lin h)) → FDesc F h) → Fin (nbOf h) →
    Matrix (Fin (P.wid h)) (Fin (P.wid h)) (ZMod 2)
  | 0, D, _ => XorLk.Wires.lkF (L := 0) (fun _ a c => D (Fin.append a c)) fun i => i.elim0
  | h + 1, D, _ => (P.sp h).bankMat (P.wid_pos h) fun a s c =>
      Ψ h (P.childFam hl h (D (Fin.append ((P.sp h).encG.symm a) ((P.sp h).enc.symm s)))
        (colF l h (slotOf l h c))) (bunOf l h c)

end Plan

end Level

end Graded
