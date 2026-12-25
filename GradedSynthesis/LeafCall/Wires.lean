import GradedSynthesis.LeafCall.Table
import GradedSynthesis.Micro.Interp
import GradedSynthesis.Semantics.BilinLoad
import GradedSynthesis.GNode.SCore

/-!
# Fed large-leaf calls II: wires, registers and the resource layout

One call of the large leaf executes the selection core `sCoreG` (Section 2) with microleaf
children: on the cell label `(k, g, p, r)` it runs the microleaf programme of the alternative
`(p, r_intra)` of the table `tabB y`, forward on grade one, as its actual adjoint on grade zero,
enabled by `k`.

The call reads its caller label `y` (wires `LC`) only through *fed indicator wires*: column
indicators `zi c`, decoded indicators `g a` and one mode wire `wa`. Its table is bilinear in them
(`tabB y = ⊕_{c,a} y(zi c) y(g a) P c a (y wa)`, bitwise XOR of programme strings), so the call is
valid for every label value; at one-hot indicators it is the programme table of the label.

Persistent wires `(LC ⊕ PSG) ⊕ Q` (label, cell label, microleaf wires `Q = (address ⊕ flag) ⊕
data`); temporaries `LTB`: indicators of the two address parts, the table registers and the
padding of the module register, the programme register, the interpreter scratch, the flags
`fw = k ∧ g`, `bw = k ∧ ¬g`, the control ancilla, the three bilinear-load wires and the two
resource events (load, unload). The module register has width `w = max (2^ah) (2^al K)`; of the
`2^al K` wires `padA` and the `2^ah` wires `padB` only the first `w - 2^ah` and `w - 2^al K` are
used (the others stay clean).
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace LeafCall

open Node Prog

/-- The address register of an alternative: the first register and the intra-group bits of the
second register. -/
abbrev AdG (h j : ℕ) := FW h j ⊕ Fin j

/-- The alternative of an address. -/
def altOf {h j : ℕ} (a : Bits (AdG h j)) : AltG h j := (a ∘ Sum.inl, a ∘ Sum.inr)

/-- The temporaries of one fed large-leaf call. -/
inductive LTB (ah al K w : ℕ) (S : Type)
  | eh : Bits (Fin ah) → LTB ah al K w S
  | el : Bits (Fin al) → LTB ah al K w S
  | reg : Bits (Fin al) → Fin K → LTB ah al K w S
  | padA : Fin (2 ^ al * K) → LTB ah al K w S
  | padB : Fin (2 ^ ah) → LTB ah al K w S
  | prog : Fin K → LTB ah al K w S
  | scr : S → LTB ah al K w S
  | fw : LTB ah al K w S
  | bw : LTB ah al K w S
  | cq : LTB ah al K w S
  | ls : LTB ah al K w S
  | ls2 : LTB ah al K w S
  | tl : LTB ah al K w S
  | rR : Fin 2 → Fin (w + w) → LTB ah al K w S
  | rO : Fin 2 → Fin (w + w) → LTB ah al K w S
  deriving DecidableEq

/-- Wire classes of a fed call. -/
inductive LCB
  | lab | en | gr | adr | rin | work | data
  | eh | el | reg | padA | padB | prog | scr | fw | bw | cq | ls | ls2 | tl
  | rR (e : Fin 2) | rO (e : Fin 2)
  deriving DecidableEq

namespace LTB

variable {ah al K w : ℕ} {S : Type}

/-- The class of a temporary. -/
def cls : LTB ah al K w S → LCB
  | .eh _ => .eh
  | .el _ => .el
  | .reg _ _ => .reg
  | .padA _ => .padA
  | .padB _ => .padB
  | .prog _ => .prog
  | .scr _ => .scr
  | .fw => .fw
  | .bw => .bw
  | .cq => .cq
  | .ls => .ls
  | .ls2 => .ls2
  | .tl => .tl
  | .rR e _ => .rR e
  | .rO e _ => .rO e

/-- The temporaries as a sum type (for counting). -/
abbrev SumT (ah al K w : ℕ) (S : Type) :=
  Bits (Fin ah) ⊕ (Bits (Fin al) ⊕ ((Bits (Fin al) × Fin K) ⊕ (Fin (2 ^ al * K) ⊕
    (Fin (2 ^ ah) ⊕ (Fin K ⊕ (S ⊕ (Fin 6 ⊕ ((Fin 2 × Fin (w + w)) ⊕ (Fin 2 × Fin (w + w))))))))))

/-- The temporaries as a sum type. -/
def toSum : LTB ah al K w S → SumT ah al K w S
  | .eh h => .inl h
  | .el b => .inr (.inl b)
  | .reg b j => .inr (.inr (.inl (b, j)))
  | .padA j => .inr (.inr (.inr (.inl j)))
  | .padB i => .inr (.inr (.inr (.inr (.inl i))))
  | .prog j => .inr (.inr (.inr (.inr (.inr (.inl j)))))
  | .scr s => .inr (.inr (.inr (.inr (.inr (.inr (.inl s))))))
  | .fw => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl 0)))))))
  | .bw => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl 1)))))))
  | .cq => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl 2)))))))
  | .ls => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl 3)))))))
  | .ls2 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl 4)))))))
  | .tl => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl 5)))))))
  | .rR e i => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (e, i)))))))))
  | .rO e i => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (e, i)))))))))

/-- The temporaries from the sum type. -/
def ofSum : SumT ah al K w S → LTB ah al K w S
  | .inl h => .eh h
  | .inr (.inl b) => .el b
  | .inr (.inr (.inl (b, j))) => .reg b j
  | .inr (.inr (.inr (.inl j))) => .padA j
  | .inr (.inr (.inr (.inr (.inl i)))) => .padB i
  | .inr (.inr (.inr (.inr (.inr (.inl j))))) => .prog j
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl s)))))) => .scr s
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl k))))))) =>
    if k = 0 then .fw else if k = 1 then .bw else if k = 2 then .cq else if k = 3 then .ls
      else if k = 4 then .ls2 else .tl
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (e, i))))))))) => .rR e i
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (e, i))))))))) => .rO e i

lemma ofSum_toSum (t : LTB ah al K w S) : ofSum (toSum t) = t := by
  cases t <;> rfl

/-- The temporaries are equivalent to the sum type. -/
def equivSum : LTB ah al K w S ≃ SumT ah al K w S where
  toFun := toSum
  invFun := ofSum
  left_inv := ofSum_toSum
  right_inv := by
    intro x
    rcases x with h | b | ⟨b, j⟩ | j | i | j | s | k | ⟨e, i⟩ | ⟨e, i⟩ <;> try rfl
    fin_cases k <;> rfl

instance [Fintype S] : Fintype (LTB ah al K w S) := Fintype.ofEquiv _ equivSum.symm

/-- **Number of temporaries.** -/
theorem card_eq [Fintype S] : Fintype.card (LTB ah al K w S) =
    2 ^ ah + 2 ^ al + 2 ^ al * K + 2 ^ al * K + 2 ^ ah + K + Fintype.card S + 6 + 4 * (w + w) := by
  rw [Fintype.card_congr equivSum]
  simp only [SumT, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool]
  ring

end LTB

/-! ### One family of fed calls -/

/-- **The data of one family of fed large-leaf calls**: the microleaf parameters (data `bexp`,
address `m`, programme length `K`), the node shape `(h, j)`, the address split, the caller label
with its fed indicator and mode wires, and the programme tables `P c a mode`. -/
structure LCallB where
  bexp : ℕ
  m : ℕ
  K : ℕ
  h : ℕ
  j : ℕ
  ah : ℕ
  al : ℕ
  eAd : AdG h j ≃ Fin ah ⊕ Fin al
  LC : Type
  fLC : Fintype LC
  dLC : DecidableEq LC
  Cz : Type
  fCz : Fintype Cz
  dCz : DecidableEq Cz
  Ch : Type
  fCh : Fintype Ch
  dCh : DecidableEq Ch
  zi : Cz → LC
  g : Ch → LC
  wa : LC
  hzi : Function.Injective zi
  hg : Function.Injective g
  hzg : ∀ c a, zi c ≠ g a
  hzw : ∀ c, zi c ≠ wa
  hgw : ∀ a, g a ≠ wa
  P : Cz → Ch → Bool → AltG h j → Bits (Fin K)

attribute [instance] LCallB.fLC LCallB.dLC LCallB.fCz LCallB.dCz LCallB.fCh LCallB.dCh

namespace LCallB

variable (G : LCallB)

/-- Module width. -/
abbrev w : ℕ := wd G.ah G.al G.K
/-- The interpreter scratch. -/
abbrev Scr : Type := Micro.ScrM G.bexp G.m G.K
/-- Temporaries. -/
abbrev Tmp : Type := LTB G.ah G.al G.K G.w G.Scr
/-- The microleaf wires: (address ⊕ flag) ⊕ data. -/
abbrev Q : Type := Micro.QL G.bexp G.m
/-- Selector wires: the caller label and the cell label. -/
abbrev Sel : Type := G.LC ⊕ PSG G.h G.j
/-- Persistent wires. -/
abbrev Pers : Type := G.Sel ⊕ G.Q
/-- All wires. -/
abbrev Wire : Type := G.Pers ⊕ G.Tmp

/-- **The table of a label value**: `⊕_{c,a} y(zi c) y(g a) P c a (y wa)` (bitwise, mod 2). -/
def tabB (y : Bits G.LC) (alt : AltG G.h G.j) : Bits (Fin G.K) := fun k =>
  decide ((∑ c, ∑ a, bv (y (G.zi c)) * bv (y (G.g a)) * bv (G.P c a (y G.wa) alt k)) = 1)

/-- The class of a wire. -/
def wcls : G.Wire → LCB
  | .inl (.inl (.inl _)) => .lab
  | .inl (.inl (.inr (.inl _))) => .en
  | .inl (.inl (.inr (.inr (.inl _)))) => .gr
  | .inl (.inl (.inr (.inr (.inr (.inl _))))) => .adr
  | .inl (.inl (.inr (.inr (.inr (.inr (.inl _)))))) => .rin
  | .inl (.inl (.inr (.inr (.inr (.inr (.inr _)))))) => .adr
  | .inl (.inr (.inl _)) => .work
  | .inl (.inr (.inr _)) => .data
  | .inr t => t.cls

lemma ne_of_wcls {v v' : G.Wire} (h : G.wcls v ≠ G.wcls v') : v ≠ v' :=
  fun h' => h (congrArg G.wcls h')

/-! ### Wires -/

/-- The address selector wires: the first register and the intra-group bits of the second. -/
def adS : AdG G.h G.j → G.Sel
  | .inl f => .inr (.inr (.inr (.inl f)))
  | .inr i => .inr (.inr (.inr (.inr (.inr i))))
/-- The enable selector wire `k`. -/
def enS : G.Sel := .inr (.inl 0)
/-- The grade selector wire. -/
def grS : G.Sel := .inr (.inr (.inl ()))

/-- The caller-label wires. -/
def labW (x : G.LC) : G.Wire := .inl (.inl (.inl x))
/-- The enable wire `k`. -/
def enW : G.Wire := .inl (.inl G.enS)
/-- The grade wire. -/
def grW : G.Wire := .inl (.inl G.grS)
/-- The address wires. -/
def adW (a : AdG G.h G.j) : G.Wire := .inl (.inl (G.adS a))
/-- High address wires. -/
def hiW (i : Fin G.ah) : G.Wire := G.adW (G.eAd.symm (.inl i))
/-- Low address wires. -/
def loW (i : Fin G.al) : G.Wire := G.adW (G.eAd.symm (.inr i))

/-- Temporaries inside all wires. -/
def tW (t : G.Tmp) : G.Wire := .inr t

def ehW (h : Bits (Fin G.ah)) : G.Wire := G.tW (.eh h)
def elW (b : Bits (Fin G.al)) : G.Wire := G.tW (.el b)
def regW (b : Bits (Fin G.al)) (j : Fin G.K) : G.Wire := G.tW (.reg b j)
def progW (j : Fin G.K) : G.Wire := G.tW (.prog j)
def scrW (s : G.Scr) : G.Wire := G.tW (.scr s)
def fwW : G.Wire := G.tW .fw
def bwW : G.Wire := G.tW .bw
def cqW : G.Wire := G.tW .cq
def lsW : G.Wire := G.tW .ls
def ls2W : G.Wire := G.tW .ls2
def tlW : G.Wire := G.tW .tl
/-- Reference half of resource event `e`. -/
def rres (e : Fin 2) (i : Fin (G.w + G.w)) : G.Wire := G.tW (.rR e i)
/-- Output half of resource event `e`. -/
def ores (e : Fin 2) (i : Fin (G.w + G.w)) : G.Wire := G.tW (.rO e i)

/-- The `a`-half of the module register (width `w = max (2^ah) (2^al K)`): the `2^ah` high
indicators, then `w - 2^ah ≤ 2^al K` padding wires (the first of the `padA` wires). -/
noncomputable def apart (i : Fin G.w) : G.Wire :=
  if h : i.val < 2 ^ G.ah then G.tW (.eh (eIdx G.ah ⟨i.val, h⟩))
  else G.tW (.padA ⟨i.val - 2 ^ G.ah,
    (lt_max_iff.1 i.isLt).elim (fun h' => absurd h' h)
      (fun h' => Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (h'.trans_le (Nat.le_add_left _ _)))⟩)

/-- The `b`-half of the module register: the `2^al K` table registers, then
`w - 2^al K ≤ 2^ah` padding wires (the first of the `padB` wires). -/
noncomputable def bpart (i : Fin G.w) : G.Wire :=
  if h : i.val < 2 ^ G.al * G.K then
    G.tW (.reg (rIdx G.al G.K ⟨i.val, h⟩).1 (rIdx G.al G.K ⟨i.val, h⟩).2)
  else G.tW (.padB ⟨i.val - 2 ^ G.al * G.K,
    (lt_max_iff.1 i.isLt).elim
      (fun h' => Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (h'.trans_le (Nat.le_add_left _ _)))
      (fun h' => absurd h' h)⟩)

/-- The module register (teleported through the resources). -/
noncomputable def a0 : Fin (G.w + G.w) → G.Wire := Fin.append G.apart G.bpart

/-- The interpreter wires inside all wires: programme register, microleaf wires, scratch. -/
def ιI : Micro.IWm G.bexp G.m G.K → G.Wire
  | .inl j => .inr (.prog j)
  | .inr (.inl q) => .inl (.inr q)
  | .inr (.inr s) => .inr (.scr s)

/-- The wires of the bilinear corrections: the fed indicators and mode, the load wires. -/
def bW : BWires G.Wire G.Cz G.Ch where
  zi c := G.labW (G.zi c)
  g a := G.labW (G.g a)
  wa := G.labW G.wa
  s := G.lsW
  s2 := G.ls2W
  t := G.tlW

/-- The resource layout: two events (load, unload) of width `w`. -/
def lay : ResLayoutG G.Tmp (Fin 2) (fun _ => G.w) where
  R e i := .rR e i
  O e i := .rO e i
  inj := by
    rintro (⟨e, i⟩ | ⟨e, i⟩) (⟨e', i'⟩ | ⟨e', i'⟩) h <;> simp_all

/-! ### Classes of the registers -/

@[simp] lemma wcls_tW (t : G.Tmp) : G.wcls (G.tW t) = t.cls := rfl
@[simp] lemma wcls_labW (x : G.LC) : G.wcls (G.labW x) = .lab := rfl
@[simp] lemma wcls_enW : G.wcls G.enW = .en := rfl
@[simp] lemma wcls_grW : G.wcls G.grW = .gr := rfl
@[simp] lemma wcls_adW (a : AdG G.h G.j) : G.wcls (G.adW a) = .adr := by
  rcases a with f | i <;> rfl
@[simp] lemma wcls_hiW (i : Fin G.ah) : G.wcls (G.hiW i) = .adr := G.wcls_adW _
@[simp] lemma wcls_loW (i : Fin G.al) : G.wcls (G.loW i) = .adr := G.wcls_adW _
@[simp] lemma wcls_ehW (h : Bits (Fin G.ah)) : G.wcls (G.ehW h) = .eh := rfl
@[simp] lemma wcls_elW (b : Bits (Fin G.al)) : G.wcls (G.elW b) = .el := rfl
@[simp] lemma wcls_regW (b : Bits (Fin G.al)) (j : Fin G.K) : G.wcls (G.regW b j) = .reg := rfl
@[simp] lemma wcls_progW (j : Fin G.K) : G.wcls (G.progW j) = .prog := rfl
@[simp] lemma wcls_scrW (s : G.Scr) : G.wcls (G.scrW s) = .scr := rfl
@[simp] lemma wcls_fwW : G.wcls G.fwW = .fw := rfl
@[simp] lemma wcls_bwW : G.wcls G.bwW = .bw := rfl
@[simp] lemma wcls_cqW : G.wcls G.cqW = .cq := rfl
@[simp] lemma wcls_lsW : G.wcls G.lsW = .ls := rfl
@[simp] lemma wcls_ls2W : G.wcls G.ls2W = .ls2 := rfl
@[simp] lemma wcls_tlW : G.wcls G.tlW = .tl := rfl
@[simp] lemma wcls_rres (e : Fin 2) (i : Fin (G.w + G.w)) : G.wcls (G.rres e i) = .rR e := rfl
@[simp] lemma wcls_ores (e : Fin 2) (i : Fin (G.w + G.w)) : G.wcls (G.ores e i) = .rO e := rfl

/-- Classes of the module register. -/
def LCB.isA : LCB → Bool
  | .eh => true
  | .padA => true
  | .padB => true
  | .reg => true
  | _ => false

lemma wcls_apart (i : Fin G.w) : G.wcls (G.apart i) = .eh ∨ G.wcls (G.apart i) = .padA := by
  unfold apart
  split
  · left; rfl
  · right; rfl

lemma wcls_bpart (i : Fin G.w) : G.wcls (G.bpart i) = .padB ∨ G.wcls (G.bpart i) = .reg := by
  unfold bpart
  split
  · right; rfl
  · left; rfl

lemma isA_a0 (i : Fin (G.w + G.w)) : LCB.isA (G.wcls (G.a0 i)) = true := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [a0, Fin.append_left]
    rcases G.wcls_apart i with h | h <;> rw [h] <;> rfl
  · simp only [a0, Fin.append_right]
    rcases G.wcls_bpart i with h | h <;> rw [h] <;> rfl

lemma a0_ne {i : Fin (G.w + G.w)} {v : G.Wire} (hv : LCB.isA (G.wcls v) = false) :
    G.a0 i ≠ v := by
  intro h
  have := G.isA_a0 i
  rw [h, hv] at this
  exact Bool.false_ne_true this

lemma apart_ne_bpart (i j : Fin G.w) : G.apart i ≠ G.bpart j := by
  apply G.ne_of_wcls
  rcases G.wcls_apart i with h | h <;> rcases G.wcls_bpart j with h' | h' <;> rw [h, h'] <;>
    simp

/-! ### Injectivity -/

lemma labW_injective : Function.Injective G.labW := by
  intro i j h; simpa [labW] using h
lemma adS_injective : Function.Injective G.adS := by
  rintro (f | i) (f' | i') h <;> simp_all [adS]
lemma adW_injective : Function.Injective G.adW := by
  intro a b h
  exact G.adS_injective (by simpa [adW] using h)
lemma hiW_injective : Function.Injective G.hiW := by
  intro i j h
  have := G.eAd.symm.injective (G.adW_injective h)
  simpa using this
lemma loW_injective : Function.Injective G.loW := by
  intro i j h
  have := G.eAd.symm.injective (G.adW_injective h)
  simpa using this
lemma hiW_ne_loW (i : Fin G.ah) (j : Fin G.al) : G.hiW i ≠ G.loW j := by
  intro h
  have := G.eAd.symm.injective (G.adW_injective h)
  simp at this
lemma ehW_injective : Function.Injective G.ehW := by
  intro i j h; simpa [ehW, tW] using h
lemma elW_injective : Function.Injective G.elW := by
  intro i j h; simpa [elW, tW] using h
lemma rres_injective (e : Fin 2) : Function.Injective (G.rres e) := by
  intro i j h; simpa [rres, tW] using h
lemma ores_injective (e : Fin 2) : Function.Injective (G.ores e) := by
  intro i j h; simpa [ores, tW] using h

lemma apart_injective : Function.Injective G.apart := by
  intro i j h
  unfold apart at h
  split at h <;> split at h
  · simp only [tW, Sum.inr.injEq, LTB.eh.injEq] at h
    exact Fin.ext (by simpa using congrArg Fin.val ((eIdx G.ah).injective h))
  · simp [tW] at h
  · simp [tW] at h
  · simp only [tW, Sum.inr.injEq, LTB.padA.injEq, Fin.mk.injEq] at h
    exact Fin.ext (by omega)

lemma bpart_injective : Function.Injective G.bpart := by
  intro i j h
  unfold bpart at h
  split at h <;> split at h
  · simp only [tW, Sum.inr.injEq, LTB.reg.injEq] at h
    exact Fin.ext (by simpa using congrArg Fin.val ((rIdx G.al G.K).injective (Prod.ext h.1 h.2)))
  · simp [tW] at h
  · simp [tW] at h
  · simp only [tW, Sum.inr.injEq, LTB.padB.injEq, Fin.mk.injEq] at h
    exact Fin.ext (by omega)

lemma a0_injective : Function.Injective G.a0 := by
  unfold a0
  rw [Fin.append_injective_iff]
  exact ⟨G.apart_injective, G.bpart_injective, G.apart_ne_bpart⟩

lemma ιI_injective : Function.Injective G.ιI := by
  rintro (i | q | s) (j | q' | s') h <;> simp_all [ιI]

/-! ### Values on the registers -/

lemma apart_hiIx (ie : Fin (2 ^ G.ah)) :
    G.apart (hiIx G.ah G.al G.K ie) = G.ehW (eIdx G.ah ie) := by
  simp [apart, ehW, hiIx]

/-- The `b`-half beyond the table registers is padding. -/
lemma bpart_of_le (i : Fin G.w) (hi : 2 ^ G.al * G.K ≤ i.val) :
    ∃ ib : Fin (2 ^ G.ah), G.bpart i = G.tW (.padB ib) := by
  unfold bpart
  rw [dif_neg (Nat.not_lt.2 hi)]
  exact ⟨_, rfl⟩

lemma bpart_loIx (jr : Fin (2 ^ G.al * G.K)) :
    G.bpart (loIx G.ah G.al G.K jr) = G.regW (rIdx G.al G.K jr).1 (rIdx G.al G.K jr).2 := by
  simp [bpart, regW, loIx]

lemma a0_castAdd (i : Fin G.w) : G.a0 (Fin.castAdd G.w i) = G.apart i := by
  rw [a0, Fin.append_left]

lemma a0_natAdd (i : Fin G.w) : G.a0 (Fin.natAdd G.w i) = G.bpart i := by
  rw [a0, Fin.append_right]

lemma mem_bpart {v : G.Wire} (h : ∃ i, G.bpart i = v) :
    G.wcls v = .padB ∨ G.wcls v = .reg := by
  obtain ⟨i, rfl⟩ := h
  exact G.wcls_bpart i

/-- The bilinear-load wires are distinct. -/
lemma bW_ok : G.bW.Ok where
  zi_s c := G.ne_of_wcls (by simp [bW])
  zi_s2 c := G.ne_of_wcls (by simp [bW])
  zi_t c := G.ne_of_wcls (by simp [bW])
  g_s a := G.ne_of_wcls (by simp [bW])
  g_s2 a := G.ne_of_wcls (by simp [bW])
  g_t a := G.ne_of_wcls (by simp [bW])
  wa_s := G.ne_of_wcls (by simp [bW])
  wa_s2 := G.ne_of_wcls (by simp [bW])
  wa_t := G.ne_of_wcls (by simp [bW])
  s_s2 := G.ne_of_wcls (by simp [bW])
  s_t := G.ne_of_wcls (by simp [bW])
  s2_t := G.ne_of_wcls (by simp [bW])
  zi_g c a := fun h => G.hzg c a (G.labW_injective h)
  zi_wa c := fun h => G.hzw c (G.labW_injective h)

end LCallB

end LeafCall

end Graded
