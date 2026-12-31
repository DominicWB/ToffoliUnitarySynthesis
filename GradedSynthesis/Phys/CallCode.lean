import GradedSynthesis.Phys.CallWires

/-!
# The coded child call: template, data and wire layout

**Encoded group template.** For a child with triple template (`C.Triple`: triples `c : Fin T`
of width `tw c`, three equal events per triple) and parity side `q`, the alternatives
`α : Fin M` are grouped in groups of `q²` (`nGrp M q = ⌈M / q²⌉` groups; `α ↦ (α / q², member
(α mod q²) = (i, j))`, missing members of the last group are zero matrices). A group's encoded
template has the events `(c, k)` for every triple `c` and code position `k : Parity.Enc q`
(`q²` members, `q` row sums, `q` column sums), of width `tw c`; they are enumerated by
`encEv : Fin (encH hT q) ≃ Fin T × Enc q`. The matrix of event `(c, k)` of group `g` is
`encVal (members' triple-c matrices) k` (`encMats`). The parent's event matrix is the dense bank
matrix `F̂` of these encoded matrices of all groups (`CodedSpec.Fhat`).

**Data.** `CodedSpec C hT` bundles the parity side, the tiling of the encoded template, the bank
graph and the routing data of the scatter. `CodedCall C hT` adds the parent label `Lz ⊕ Lx` (`Lz` is
the undecoded part: the external label's column index, read only by split loads), the slot label
`Ly`, the programs `progs x α`, the selected alternative `alt y`, the adjoint and enable flags,
and the child's consumption layout `lay` (on temporaries `Tc`).

**Wires** (`CodedCall.Wire`): persistent `(Lz ⊕ (Lx ⊕ Ly)) ⊕ (W ⊕ Dw)`, the child's temporaries
`Tc`,
the bank-event wires `BankTW` and the extra wires `XW`. The triple decoder's destination pairs
are the child's resource registers (`fD`); the bank's event ports are the output halves of the
encoded resources (`fB`).
-/

open Matrix

namespace Graded

namespace Call

/-! ### The encoded group template -/

/-- The code positions of one group, enumerated. -/
def encEquiv (q : ℕ) : Parity.Enc q ≃ Fin (q * q + (q + q)) :=
  (Equiv.sumCongr finProdFinEquiv finSumFinEquiv).trans finSumFinEquiv

variable {C : LevelImpl}

/-- Number of events of the encoded group template. -/
def encH (hT : C.Triple) (q : ℕ) : ℕ := hT.T * (q * q + (q + q))

/-- Events of the encoded group template: (child triple, code position). -/
def encEv (hT : C.Triple) (q : ℕ) : Fin (encH hT q) ≃ Fin hT.T × Parity.Enc q :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (encEquiv q).symm)

/-- Widths of the encoded group template. -/
def encW (hT : C.Triple) (q : ℕ) (e : Fin (encH hT q)) : ℕ := hT.tw (encEv hT q e).1

/-- The triple-`c` matrix of member `p` of group `g` (zero for a missing member). -/
def memberMat (hT : C.Triple) {M : ℕ} {q : ℕ} (progs : Fin M → C.Prog) (g : ℕ)
    (p : Fin q × Fin q) (c : Fin hT.T) : Matrix (Fin (hT.tw c)) (Fin (hT.tw c)) (ZMod 2) :=
  if h : altIdx q g p < M then hT.coeffT (progs ⟨_, h⟩) c else 0

lemma memberMat_sel (hT : C.Triple) {M q : ℕ} (hq : 0 < q) (progs : Fin M → C.Prog)
    (α : Fin M) (c : Fin hT.T) :
    memberMat hT progs (grpOf hq α) (memOf hq α) c = hT.coeffT (progs α) c := by
  unfold memberMat
  have h := altIdx_grpOf_memOf hq α
  rw [dif_pos (by rw [h]; exact α.isLt)]
  congr 3

/-- The encoded matrices of every group, as the bank's alternatives. -/
def encMats (hT : C.Triple) (q : ℕ) {M : ℕ} (progs : Fin M → C.Prog) (g : Fin (nGrp M q))
    (e : Fin (encH hT q)) : Matrix (Fin (encW hT q e)) (Fin (encW hT q e)) (ZMod 2) :=
  Parity.encVal (fun p => memberMat hT progs g p (encEv hT q e).1) (encEv hT q e).2

/-- Parameters of a coded child call: parity side `q`, tile size `qt`, alternatives `M`, a tiling
of the encoded group template into `h` tiles, a bank of side `R` for the `⌈M/q²⌉` groups and
routing data for the coherent scatter (Lemma 6.2) that has passed the tests of the bank's lists. -/
structure CodedSpec (C : LevelImpl) (hT : C.Triple) where
  q : ℕ
  qt : ℕ
  M : ℕ
  R : ℕ
  h : ℕ
  hq : 0 < q
  hqt : 0 < qt
  τ : Fin h ≃ Bank.TileIdx (encW hT q) qt
  m : Fin (nGrp M q) → Fin h → Fin R × Fin R
  hm : Bank.IsBank m
  rt : Bank.Router R h
  hrt : Bank.BatchW.Tests m rt

/-- The number of shared ancillas of the bank event. -/
abbrev CodedSpec.ng {hT : C.Triple} (S : CodedSpec C hT) : ℕ := Bank.BatchW.ancN S.rt.k S.R

/-- **The parent's event matrix** of a coded child call: the dense bank matrix of the encoded
matrices of all groups of the programs `progs`. -/
def CodedSpec.Fhat {hT : C.Triple} (S : CodedSpec C hT) (progs : Fin S.M → C.Prog) :
    Matrix (Fin (S.R * S.qt)) (Fin (S.R * S.qt)) (ZMod 2) :=
  Bank.BatchW.Fhat S.τ S.m (encMats hT S.q progs)

/-- One coded child call: the bank parameters, the labels, the selected programs, flags, and the
child's consumption layout. -/
structure CodedCall (C : LevelImpl) (hT : C.Triple) extends CodedSpec C hT where
  Lz : Type
  Lx : Type
  Ly : Type
  fLz : Fintype Lz
  dLz : DecidableEq Lz
  fLx : Fintype Lx
  dLx : DecidableEq Lx
  fLy : Fintype Ly
  dLy : DecidableEq Ly
  progs : Bits (Lz ⊕ Lx) → Fin M → C.Prog
  alt : Bits Ly → Fin M
  adj : Bits Ly → Bool
  en : Bits Ly → Bool
  Tc : Type
  fTc : Fintype Tc
  dTc : DecidableEq Tc
  lay : ResLayoutG Tc C.Ev C.width

attribute [instance] CodedCall.fLz CodedCall.dLz CodedCall.fLx CodedCall.dLx CodedCall.fLy
  CodedCall.dLy CodedCall.fTc CodedCall.dTc

lemma hw2 (hT : C.Triple) (c : Fin hT.T) (d : Fin 3) :
    hT.tw c + hT.tw c = C.width (hT.equiv.symm (c, d)) + C.width (hT.equiv.symm (c, d)) := by
  rw [hT.width_eq, Equiv.apply_symm_apply]

namespace CodedCall

variable {hT : C.Triple} (G : CodedCall C hT)

/-- The number of shared ancillas of the bank event. -/
abbrev ng : ℕ := G.toCodedSpec.ng

/-! ### Wires and registers -/

/-- Persistent wires: labels (undecoded part `Lz`, caller label `Lx`, slot label `Ly`), child
work and data. -/
abbrev Pers := (G.Lz ⊕ (G.Lx ⊕ G.Ly)) ⊕ (C.W ⊕ C.Dw)

/-- Number of undecoded label wires. -/
abbrev nZ : ℕ := Fintype.card G.Lz

/-- Number of decoded label wires. -/
abbrev nH : ℕ := Fintype.card (G.Lx ⊕ G.Ly)

/-- Bank-event wires. -/
abbrev BT := BankTW G.nZ G.nH (Fintype.card G.Ly) G.R G.qt G.h
  (Nat.clog 2 G.R) G.ng (nGrp G.M G.q)

/-- Extra wires of the coded gadget. -/
abbrev XT := XW (Fintype.card G.Ly) G.q hT.T hT.tw

/-- Temporary wires. -/
abbrev Tmp := G.Tc ⊕ (G.BT ⊕ G.XT)

/-- All wires. -/
abbrev Wire := G.Pers ⊕ G.Tmp

/-- The class of a wire. -/
def wcls : G.Wire → WC
  | .inl _ => .pers
  | .inr (.inl _) => .tc
  | .inr (.inr (.inl b)) => b.cls
  | .inr (.inr (.inr x)) => x.cls

/-- Bank-event wires inside all wires. -/
def wB (b : G.BT) : G.Wire := .inr (.inr (.inl b))

/-- Extra wires inside all wires. -/
def wX (x : G.XT) : G.Wire := .inr (.inr (.inr x))

/-- The child's temporaries inside all wires. -/
def wC (t : G.Tc) : G.Wire := .inr (.inl t)

/-- Enumeration of the undecoded label wires. -/
noncomputable def eqZ : G.Lz ≃ Fin G.nZ := Fintype.equivFin _

/-- Enumeration of the decoded joint label wires. -/
noncomputable def eqXY : (G.Lx ⊕ G.Ly) ≃ Fin G.nH := Fintype.equivFin _

/-- Enumeration of the slot label wires. -/
noncomputable def eqY : G.Ly ≃ Fin (Fintype.card G.Ly) := Fintype.equivFin _

/-- The joint label `(z, x, y)` as a register of persistent wires: the undecoded part first,
then `(x, y)`. -/
noncomputable def labP : Fin (G.nZ + G.nH) → G.Pers :=
  Fin.append (fun i => .inl (.inl (G.eqZ.symm i))) (fun i => .inl (.inr (G.eqXY.symm i)))

lemma labP_injective : Function.Injective G.labP := by
  intro i j h
  revert h
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro h <;>
    simp only [labP, Fin.append_left, Fin.append_right, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, EmbeddingLike.apply_eq_iff_eq] at h <;> rw [h]

/-- The joint label `(z, x, y)` as a register. -/
noncomputable def labXY (i : Fin (G.nZ + G.nH)) : G.Wire := .inl (G.labP i)

/-- The slot label `y` as a register. -/
noncomputable def labY (i : Fin (Fintype.card G.Ly)) : G.Wire :=
  .inl (.inl (.inr (.inr (G.eqY.symm i))))

/-- The copy of the slot label (the decoder's selection label). -/
def ycpR (i : Fin (Fintype.card G.Ly)) : G.Wire := G.wX (.ycp i)

/-- Indicators of the decoded part `(x, y)` of the joint label. -/
def teR (a : Bits (Fin G.nH)) : G.Wire := G.wB (.te a)

/-- Indicators of the undecoded part `z` of the joint label. -/
def tzR (c : Bits (Fin G.nZ)) : G.Wire := G.wB (.tz c)

/-- Scratch wire of the split loads. -/
def scR : G.Wire := G.wB .sc

/-- Indicators of the slot label (copy). -/
def eyR (a : Bits (Fin (Fintype.card G.Ly))) : G.Wire := G.wB (.ey a)

/-- Group indicators. -/
def indR (a : Fin (nGrp G.M G.q)) : G.Wire := G.wB (.ind a)

/-- Correction-load wire of the parent teleportation. -/
def ptW : G.Wire := G.wB .pt

/-- Reference half of the parent resource. -/
def rP (i : Fin (G.R * G.qt + G.R * G.qt)) : G.Wire := G.wB (.pR i)

/-- Output half of the parent resource. -/
def oP (i : Fin (G.R * G.qt + G.R * G.qt)) : G.Wire := G.wB (.pO i)

/-- The parent's resource layout (one event of width `R qt`). -/
def parLay : ResLayoutG G.Tmp Unit (fun _ => G.R * G.qt) where
  R _ i := .inr (.inl (.pR i))
  O _ i := .inr (.inl (.pO i))
  inj := by
    rintro (⟨⟨⟩, i⟩ | ⟨⟨⟩, i⟩) (⟨⟨⟩, j⟩ | ⟨⟨⟩, j⟩) h <;> simp_all

/-! ### Labels -/

/-- The undecoded label part read from a joint label value. -/
noncomputable def decZ (u : Bits (Fin (G.nZ + G.nH))) : Bits G.Lz :=
  fun z => u (Fin.castAdd G.nH (G.eqZ z))

/-- The parent label read from a joint label value. -/
noncomputable def decX (u : Bits (Fin (G.nZ + G.nH))) : Bits G.Lx :=
  fun x => u (Fin.natAdd G.nZ (G.eqXY (.inl x)))

/-- The slot label read from a joint label value. -/
noncomputable def decY (u : Bits (Fin (G.nZ + G.nH))) : Bits G.Ly :=
  fun y => u (Fin.natAdd G.nZ (G.eqXY (.inr y)))

/-- The whole caller label `(z, x)` read from a joint label value. -/
noncomputable def decZX (u : Bits (Fin (G.nZ + G.nH))) : Bits (G.Lz ⊕ G.Lx) :=
  Sum.elim (G.decZ u) (G.decX u)

/-- The slot label read from a value of its enumerated register. -/
noncomputable def decS (s : Bits (Fin (Fintype.card G.Ly))) : Bits G.Ly := fun y => s (G.eqY y)

lemma decZ_labXY (z : Bits G.Wire) : G.decZ (z ∘ G.labXY) = z ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl := by
  funext x
  simp [decZ, labXY, labP]

lemma decX_labXY (z : Bits G.Wire) :
    G.decX (z ∘ G.labXY) = z ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl := by
  funext x
  simp [decX, labXY, labP]

lemma decY_labXY (z : Bits G.Wire) :
    G.decY (z ∘ G.labXY) = z ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr := by
  funext y
  simp [decY, labXY, labP]

/-- The caller-label wires inside the persistent wires. -/
def callLab : G.Lz ⊕ G.Lx → G.Pers :=
  Sum.elim (fun z => .inl (.inl z)) (fun x => .inl (.inr (.inl x)))

lemma decZX_labXY (z : Bits G.Wire) : G.decZX (z ∘ G.labXY) = z ∘ Sum.inl ∘ G.callLab := by
  funext x
  rcases x with x | x
  · exact congrFun (G.decZ_labXY z) x
  · exact congrFun (G.decX_labXY z) x

lemma decS_labY (z : Bits G.Wire) :
    G.decS (z ∘ G.labY) = z ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr := by
  funext y
  simp [decS, labY]

/-- The call target of a joint label value: program, adjoint flag, enable flag. -/
def tgt (x : Bits (G.Lz ⊕ (G.Lx ⊕ G.Ly))) : C.Prog × Bool × Bool :=
  (G.progs (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl)) (G.alt (x ∘ Sum.inr ∘ Sum.inr)),
    G.adj (x ∘ Sum.inr ∘ Sum.inr), G.en (x ∘ Sum.inr ∘ Sum.inr))

/-! ### Data of the bank event and of the decoder -/

/-- The bank data at a joint label value: the encoded matrices of the parent label's programs. -/
noncomputable def bankData (u : Bits (Fin (G.nZ + G.nH))) :
    Fin (nGrp G.M G.q) → (e : Fin (encH hT G.q)) →
      Matrix (Fin (encW hT G.q e)) (Fin (encW hT G.q e)) (ZMod 2) :=
  encMats hT G.q (G.progs (G.decZX u))

/-- The decoder's data: member matrices of the selected group, at a joint label value. -/
noncomputable def decF : Parity.TData (G.nZ + G.nH) G.q hT.T hT.tw :=
  fun u p c => memberMat hT (G.progs (G.decZX u)) (grpOf G.hq (G.alt (G.decY u))) p c

/-- The decoder's selection: the member of the selected alternative. -/
noncomputable def decSel : Bits (Fin (Fintype.card G.Ly)) → Fin G.q × Fin G.q :=
  fun s => memOf G.hq (G.alt (G.decS s))

/-! ### The gadget maps -/

/-- The triple decoder's wires: labels and indicators, destination pairs = the child's resource
registers, encoded resources, feed registers, flags and load wire. -/
noncomputable def fD : Parity.PW G.nZ G.nH (Fintype.card G.Ly) G.q hT.T hT.tw → G.Wire
  | .lx i => G.labXY i
  | .ez c => G.tzR c
  | .ex a => G.teR a
  | .sc => G.scR
  | .ls i => G.ycpR i
  | .es a => G.eyR a
  | .dr c d i => G.wC (G.lay.R (hT.equiv.symm (c, d)) (Fin.cast (hw2 hT c d) i))
  | .dout c d i => G.wC (G.lay.O (hT.equiv.symm (c, d)) (Fin.cast (hw2 hT c d) i))
  | .rr c k i => G.wX (.rr c k i)
  | .ro c k i => G.wX (.ro c k i)
  | .feed c i => G.wX (.feed c i)
  | .flag d => G.wX (.flag d)
  | .ld => G.wX .ld

/-- The bank's wires: event ports = output halves of the encoded resources, group indicators,
bank scratch. -/
def fB : Bank.BatchW (encH hT G.q) (encW hT G.q) (nGrp G.M G.q) G.R G.qt G.h (Nat.clog 2 G.R)
    G.ng → G.Wire
  | .portA e i => G.wX (.ro (encEv hT G.q e).1 (encEv hT G.q e).2 (Fin.castAdd _ i))
  | .portB e i => G.wX (.ro (encEv hT G.q e).1 (encEv hT G.q e).2 (Fin.natAdd _ i))
  | .ind a => G.indR a
  | .tA t i => G.wB (.tA t i)
  | .tB t i => G.wB (.tB t i)
  | .iL t k => G.wB (.iL t k)
  | .iR t k => G.wB (.iR t k)
  | .bL r i => G.wB (.bL r i)
  | .bR r i => G.wB (.bR r i)
  | .anc g => G.wB (.anc g)

/-! ### Injectivity -/

lemma fD_dr_inj {c c' : Fin hT.T} {d d' : Fin 3} {i : Fin (hT.tw c + hT.tw c)}
    {i' : Fin (hT.tw c' + hT.tw c')}
    (h : G.lay.R (hT.equiv.symm (c, d)) (Fin.cast (hw2 hT c d) i) =
      G.lay.R (hT.equiv.symm (c', d')) (Fin.cast (hw2 hT c' d') i')) :
    c = c' ∧ d = d' ∧ HEq i i' := by
  obtain ⟨h1, h2⟩ := G.lay.R_inj h
  have h3 : (c, d) = (c', d') := hT.equiv.symm.injective h1
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  refine ⟨rfl, rfl, heq_of_eq (Fin.cast_injective _ (eq_of_heq h2))⟩

lemma fD_dout_inj {c c' : Fin hT.T} {d d' : Fin 3} {i : Fin (hT.tw c + hT.tw c)}
    {i' : Fin (hT.tw c' + hT.tw c')}
    (h : G.lay.O (hT.equiv.symm (c, d)) (Fin.cast (hw2 hT c d) i) =
      G.lay.O (hT.equiv.symm (c', d')) (Fin.cast (hw2 hT c' d') i')) :
    c = c' ∧ d = d' ∧ HEq i i' := by
  obtain ⟨h1, h2⟩ := G.lay.O_inj h
  have h3 : (c, d) = (c', d') := hT.equiv.symm.injective h1
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  refine ⟨rfl, rfl, heq_of_eq (Fin.cast_injective _ (eq_of_heq h2))⟩

lemma fD_injective : Function.Injective G.fD := by
  intro x y hxy
  cases x <;> cases y <;>
    simp only [fD, labXY, teR, tzR, scR, ycpR, eyR, wB, wX, wC, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, BankTW.te.injEq, BankTW.tz.injEq, BankTW.ey.injEq, XW.ycp.injEq,
      XW.rr.injEq, XW.ro.injEq,
      XW.feed.injEq, XW.flag.injEq, EmbeddingLike.apply_eq_iff_eq,
      Parity.PW.lx.injEq, Parity.PW.ez.injEq, Parity.PW.ex.injEq, Parity.PW.ls.injEq,
      Parity.PW.es.injEq,
      Parity.PW.dr.injEq, Parity.PW.dout.injEq, Parity.PW.rr.injEq, Parity.PW.ro.injEq,
      Parity.PW.feed.injEq, Parity.PW.flag.injEq] at hxy ⊢
  all_goals first
    | exact hxy
    | exact G.labP_injective hxy
    | exact G.fD_dr_inj hxy
    | exact G.fD_dout_inj hxy
    | exact absurd hxy (G.lay.R_ne_O _ _ _ _)
    | exact absurd hxy.symm (G.lay.R_ne_O _ _ _ _)

omit G in
lemma castAdd_heq_natAdd_false {n : ℕ} {i j : Fin n} (h : HEq (Fin.castAdd n i) (Fin.natAdd n j)) :
    False := by
  have := congrArg Fin.val (eq_of_heq h)
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

lemma fB_injective : Function.Injective G.fB := by
  intro x y hxy
  cases x <;> cases y <;>
    simp only [fB, indR, wB, wX, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, XW.ro.injEq,
      BankTW.ind.injEq, BankTW.tA.injEq, BankTW.tB.injEq, BankTW.iL.injEq, BankTW.iR.injEq,
      BankTW.bL.injEq, BankTW.bR.injEq, BankTW.anc.injEq,
      Bank.BatchW.portA.injEq, Bank.BatchW.portB.injEq, Bank.BatchW.ind.injEq,
      Bank.BatchW.tA.injEq, Bank.BatchW.tB.injEq, Bank.BatchW.iL.injEq, Bank.BatchW.iR.injEq,
      Bank.BatchW.bL.injEq, Bank.BatchW.bR.injEq, Bank.BatchW.anc.injEq] at hxy ⊢
  all_goals first
    | exact hxy
    | (obtain ⟨h1, h2, h3⟩ := hxy
       obtain rfl : _ = _ := (encEv hT G.q).injective (Prod.ext h1 h2)
       first
         | exact ⟨rfl, heq_of_eq (Fin.castAdd_injective _ _ (eq_of_heq h3))⟩
         | exact ⟨rfl, heq_of_eq (Fin.natAdd_injective _ _ (eq_of_heq h3))⟩
         | exact (castAdd_heq_natAdd_false h3).elim
         | exact (castAdd_heq_natAdd_false h3.symm).elim)

end CodedCall

end Call

end Graded
