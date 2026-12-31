import GradedSynthesis.Supply.Wrap

/-!
# One terminal example on one layout: the supply with its parent and three selected calls

The layout `TW` extends the three-call layout of `Supply.twin_three_calls_layout` by an actual
parent register of `2n_S` qubits and the correction workspaces, and merges the compact label of
the calls with the outer label and the binary entry index:

* the supply's registers, whose outer label is the first `Ls` wires of the call label (`wT`);
* the call label of `Ls + k` wires: the outer label followed by the binary entry index (`labT`,
  `tX`);
* the wires shared by the three calls (`ShW`), with the calls' correction workspace: the
  `2^{Ls+k}` indicators of the call label and a load wire (`eC`, `tC`);
* the modes and addresses of each call;
* the parent register (`tR`) and the parent's correction workspace: the `2^{Ls}` indicators of
  the outer label and a load wire (`tEO`, `tTO`).

The supply's data is the lookup matrix of the calls' table at the call label
(`tData tab enc`), so the label correspondence holds on every input (`tData_label`).

* `records_termT_gen`: **the terminal circuit** (`termT`): the decoders of the outer label and of
  the call label into their indicators, the entry indicators decoded from the binary entry index,
  the supply consuming the pending parent state with the indicator-loaded correction, the entry
  indicators erased, the three selected calls with their indicator-loaded lookup corrections, and
  the two decoders reversed. On inputs with clean routing work, stored registers, indicators, load
  wires and parent register, and good calls, it applies `S₂ S₁ S₀` with the records
  `teleWeights (n_S + 6w)`. The reversed decoders pass the calls because the placed selected leaf
  operators are invariant under them (`Supply.inv_of_local`).
* `counts_termT_gen`, `card_TW`: Toffoli and operation counts of the same circuit, both
  directions of every decoder and all correction reads included, and the number of wires.
* `terminal_endpoint`: at the layout `l`, with the interpreter of the height-zero decoding
  `Round.decU hl 0`: records, elementary gates, the worst-record Toffoli count, the operation
  count and the number of wires of one elementary circuit (`termCirc`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Supply

open Parity SelLeaf

section Layout

variable (Ls k q bexp m K ah al : ℕ)

/-- The supply's registers other than the outer label. -/
abbrev RegNL (q H w : ℕ) : Type :=
  (Fin q × Fin q) ⊕ Fin q ⊕ Fin q ⊕ (Fin q × Fin q) ⊕ (Fin q × Fin q) ⊕
    (Fin H × Fin 3 × Fin (w + w)) ⊕ (Fin H × Enc q × Fin (w + w))

/-- The calls' correction workspace: the indicators of the call label and a load wire. -/
abbrev Cc : Type := Bits (Fin (Ls + k)) ⊕ Unit

/-- The parent register and the parent's correction workspace. -/
abbrev XtW : Type :=
  Fin (nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K)) ⊕ (Bits (Fin Ls) ⊕ Unit)

/-- **The wires of the terminal example.** -/
abbrev TW : Type :=
  RegNL q 2 (LeafCall.wd ah al K) ⊕ (Fin (Ls + k) ⊕ (ShW bexp m K ah al (Cc Ls k) ⊕
    ((Fin 3 × OwnW ah al) ⊕ XtW Ls q K ah al)))

instance instDecidableEqRegNL (q H w : ℕ) : DecidableEq (RegNL q H w) :=
  @instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance
        (@instDecidableEqSum _ _ inferInstance
          (@instDecidableEqSum _ _ inferInstance
            (@instDecidableEqSum _ _ inferInstance inferInstance)))))
instance instFintypeRegNL (q H w : ℕ) : Fintype (RegNL q H w) :=
  @instFintypeSum _ _ inferInstance
    (@instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ inferInstance
        (@instFintypeSum _ _ inferInstance
          (@instFintypeSum _ _ inferInstance
            (@instFintypeSum _ _ inferInstance inferInstance)))))
instance : DecidableEq (TW Ls k q bexp m K ah al) :=
  @instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance
        (@instDecidableEqSum _ _ inferInstance inferInstance)))
instance : Fintype (TW Ls k q bexp m K ah al) :=
  @instFintypeSum _ _ inferInstance
    (@instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ inferInstance
        (@instFintypeSum _ _ inferInstance inferInstance)))

/-- The placement of the supply's registers: the outer label on the first wires of the call
label. -/
def tE : Reg Ls q 2 (LeafCall.wd ah al K) → TW Ls k q bexp m K ah al
  | .inl j => .inr (.inl (Fin.castAdd k j))
  | .inr r => .inl r

lemma tE_injective : Function.Injective (tE Ls k q bexp m K ah al) := by
  intro x y h
  rcases x with j | r <;> rcases y with j' | r' <;> simp_all [tE]

/-- The supply's registers on the layout. -/
def wT : Wires (TW Ls k q bexp m K ah al) Ls q 2 (LeafCall.wd ah al K) :=
  ⟨tE Ls k q bexp m K ah al, tE_injective Ls k q bexp m K ah al⟩

/-- The call label: the outer label followed by the binary entry index. -/
def labT (i : Fin (Ls + k)) : TW Ls k q bexp m K ah al := .inr (.inl i)

/-- The binary entry index. -/
def tX (i : Fin k) : TW Ls k q bexp m K ah al := .inr (.inl (Fin.natAdd Ls i))

/-- The parent register. -/
def tR (i : Fin (nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K))) :
    TW Ls k q bexp m K ah al := .inr (.inr (.inr (.inr (.inl i))))

/-- The indicators of the outer label (the parent's corrections). -/
def tEO (a : Bits (Fin Ls)) : TW Ls k q bexp m K ah al := .inr (.inr (.inr (.inr (.inr (.inl a)))))

/-- The load wire of the parent's corrections. -/
def tTO : TW Ls k q bexp m K ah al := .inr (.inr (.inr (.inr (.inr (.inr ())))))

/-- **The placement of call `d`**: its label on the call label, its resources on the slots
`(0, d)` and `(1, d)`, its modes and addresses on its own wires, everything else on the shared
wires. -/
def placeT (d : Fin 3) : SW bexp m K (Ls + k) ah al (Cc Ls k) → TW Ls k q bexp m K ah al
  | .inl (.inl (.inl (.inl i))) => .inr (.inr (.inr (.inl (d, .inl i))))
  | .inl (.inl (.inl (.inr (.inl k)))) => .inr (.inr (.inl (.inl k)))
  | .inl (.inl (.inl (.inr (.inr x)))) => .inr (.inr (.inl (.inr (.inl x))))
  | .inl (.inl (.inr τ)) => .inr (.inr (.inl (.inr (.inr (.inl τ)))))
  | .inl (.inr c) => .inr (.inr (.inl (.inr (.inr (.inr (.inl c))))))
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr (.inl i)) => .inr (.inr (.inr (.inl (d, .inr (.inl i)))))
  | .inr (.inr (.inr (.inl i))) => .inr (.inr (.inr (.inl (d, .inr (.inr i)))))
  | .inr (.inr (.inr (.inr (.inl t)))) => .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inl t)))))))
  | .inr (.inr (.inr (.inr (.inr (.inl t))))) =>
      .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl t))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl β)))))) =>
      .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr β))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl k))))))) =>
      .inl (.inr (.inr (.inr (.inr (.inr (.inl (0, d, k)))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))) =>
      .inl (.inr (.inr (.inr (.inr (.inr (.inl (1, d, k)))))))

/-- The indicators of the call label, shared by the three calls. -/
def eC (a : Bits (Fin (Ls + k))) : TW Ls k q bexp m K ah al :=
  .inr (.inr (.inl (.inr (.inr (.inr (.inl (.inl a)))))))

/-- The load wire of the calls' corrections. -/
def tC : TW Ls k q bexp m K ah al := .inr (.inr (.inl (.inr (.inr (.inr (.inl (.inr ())))))))

end Layout

section Wiring

variable {Ls k q bexp m K ah al : ℕ}

lemma placeT_injective (d : Fin 3) : Function.Injective (placeT Ls k q bexp m K ah al d) := by
  intro x y h
  rcases x with ((((i | k | x) | τ) | c) | i | i | i | t | t | β | k | k) <;>
  rcases y with ((((i' | k' | x') | τ') | c') | i' | i' | i' | t' | t' | β' | k' | k') <;>
  simp_all [placeT]

lemma placeT_lab (d : Fin 3) (i : Fin (Ls + k)) :
    placeT Ls k q bexp m K ah al d (labW i) = labT Ls k q bexp m K ah al i := rfl

lemma placeT_res₀ (d : Fin 3) (β : Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)) :
    placeT Ls k q bexp m K ah al d ((SelLeaf.W false).res β) =
      (wT Ls k q bexp m K ah al).yW 0 d β := rfl

lemma placeT_res₁ (d : Fin 3) (β : Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)) :
    placeT Ls k q bexp m K ah al d ((SelLeaf.W true).res β) =
      (wT Ls k q bexp m K ah al).yW 1 d β := rfl

lemma placeT_slot (d d' : Fin 3) (hdd : d ≠ d') (v : SW bexp m K (Ls + k) ah al (Cc Ls k))
    (c : Fin 2) (β : Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)) :
    placeT Ls k q bexp m K ah al d v ≠ (wT Ls k q bexp m K ah al).yW c d' β := by
  rcases v with ((((i | k | x) | τ) | c) | i | i | i | t | t | β | k | k) <;>
    simp [placeT, wT, tE, Wires.yW, hdd]

lemma placeT_data (d d' : Fin 3) (x : Micro.QL bexp m) (v : SW bexp m K (Ls + k) ah al (Cc Ls k))
    (hv : ∀ y, qW y ≠ v) :
    placeT Ls k q bexp m K ah al d' (qW x) ≠ placeT Ls k q bexp m K ah al d v := by
  rcases v with ((((i | k | y) | τ) | c) | i | i | i | t | t | β | k | k) <;>
    simp [placeT, qW, gP]
  exact fun h => hv y (by subst h; rfl)

lemma placeT_ne_pI (d : Fin 3) (v : SW bexp m K (Ls + k) ah al (Cc Ls k)) (p : Fin q × Fin q) :
    placeT Ls k q bexp m K ah al d v ≠ (wT Ls k q bexp m K ah al).pI p := by
  rcases v with ((((i | k | x) | τ) | c) | i | i | i | t | t | β | k | k) <;>
    simp [placeT, wT, tE, Wires.pI]

lemma placeT_eInd (d : Fin 3) (a : Bits (Fin (Ls + k))) :
    placeT Ls k q bexp m K ah al d (eInd a) = eC Ls k q bexp m K ah al a := rfl

lemma placeT_tInd (d : Fin 3) :
    placeT Ls k q bexp m K ah al d tInd = tC Ls k q bexp m K ah al := rfl

end Wiring

/-! ### The good-input condition of a call does not read its correction workspace -/

section GoodC

variable {bexp m K L ah al : ℕ} {C : Type} [Fintype C] [DecidableEq C]

lemma good_congr_C {y y' : Bits (SW bexp m K L ah al C)}
    (h : ∀ v, (∀ c, cW c ≠ v) → y v = y' v) : SelLeaf.Good y ↔ SelLeaf.Good y' := by
  have h1 : ∀ k, y ((SelLeaf.W false).dst k) = y' ((SelLeaf.W false).dst k) :=
    fun k => h _ fun c => by wires2
  have h2 : ∀ τ, y (tmpW τ) = y' (tmpW τ) := fun τ => h _ fun c => by wires2
  have h3 : ∀ t, y ((SelLeaf.W false).pa t) = y' ((SelLeaf.W false).pa t) :=
    fun t => h _ fun c => by wires2
  have h4 : ∀ t, y ((SelLeaf.W false).pb t) = y' ((SelLeaf.W false).pb t) :=
    fun t => h _ fun c => by wires2
  have h5 : ∀ β, y ((SelLeaf.W false).ind β) = y' ((SelLeaf.W false).ind β) :=
    fun β => h _ fun c => by wires2
  have h6 : y ∘ (SelLeaf.W false).res = y' ∘ (SelLeaf.W false).res :=
    funext fun k => h _ fun c => by wires2
  have h7 : y ∘ (SelLeaf.W true).res = y' ∘ (SelLeaf.W true).res :=
    funext fun k => h _ fun c => by wires2
  simp only [SelLeaf.Good, XorLk.Wires.Clean, h1, h2, h3, h4, h5, h6, h7]

end GoodC

/-! ### The data and the label correspondence -/

section Data

variable {Ls k q bexp m K ah al : ℕ}

/-- **The supply's data**: the lookup matrix of the calls' table at the outer label followed by
the entry. -/
noncomputable def tData (tab : Bits (Fin (Ls + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (enc : Bits (Fin k) ≃ Fin q × Fin q) (u : Bits (Fin Ls)) (p : Fin q × Fin q) :
    Matrix (Fin (LeafCall.wd ah al K)) (Fin (LeafCall.wd ah al K)) (ZMod 2) :=
  XorLk.Wires.lkF tab (Fin.append u (enc.symm p))

lemma labT_append (z : Bits (TW Ls k q bexp m K ah al)) :
    z ∘ labT Ls k q bexp m K ah al =
      Fin.append (z ∘ (wT Ls k q bexp m K ah al).lab) (z ∘ tX Ls k q bexp m K ah al) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.append_left]
    rfl
  · simp only [Function.comp_apply, Fin.append_right]
    rfl

/-- **The label correspondence**: the matrix of the supplied entry is the lookup matrix of the
calls' table at the call label, on every input. -/
lemma tData_label (tab : Bits (Fin (Ls + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (enc : Bits (Fin k) ≃ Fin q × Fin q) (z : Bits (TW Ls k q bexp m K ah al)) :
    tData tab enc (z ∘ (wT Ls k q bexp m K ah al).lab) (enc (z ∘ tX Ls k q bexp m K ah al)) =
      XorLk.Wires.lkF tab (z ∘ labT Ls k q bexp m K ah al) := by
  rw [labT_append, tData, Equiv.symm_apply_apply]

end Data

/-! ### More wiring -/

section Wiring2

variable {Ls k q bexp m K ah al : ℕ}

lemma eC_ne_placeT (d : Fin 3) (a : Bits (Fin (Ls + k))) (v : SW bexp m K (Ls + k) ah al (Cc Ls k))
    (hv : ∀ c, cW c ≠ v) : eC Ls k q bexp m K ah al a ≠ placeT Ls k q bexp m K ah al d v :=
  fun h => hv _ (placeT_injective d ((placeT_eInd d a).trans h))

lemma tC_ne_placeT (d : Fin 3) (v : SW bexp m K (Ls + k) ah al (Cc Ls k))
    (hv : ∀ c, cW c ≠ v) : tC Ls k q bexp m K ah al ≠ placeT Ls k q bexp m K ah al d v :=
  fun h => hv _ (placeT_injective d ((placeT_tInd d).trans h))

lemma tEO_ne_placeT (d : Fin 3) (a : Bits (Fin Ls)) (v : SW bexp m K (Ls + k) ah al (Cc Ls k)) :
    tEO Ls k q bexp m K ah al a ≠ placeT Ls k q bexp m K ah al d v := by
  rcases v with ((((i | k | x) | τ) | c) | i | i | i | t | t | β | k | k) <;> simp [placeT, tEO]

lemma tTO_ne_placeT (d : Fin 3) (v : SW bexp m K (Ls + k) ah al (Cc Ls k)) :
    tTO Ls k q bexp m K ah al ≠ placeT Ls k q bexp m K ah al d v := by
  rcases v with ((((i | k | x) | τ) | c) | i | i | i | t | t | β | k | k) <;> simp [placeT, tTO]

lemma tR_ne_placeT (d : Fin 3) (j : Fin (nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K)))
    (v : SW bexp m K (Ls + k) ah al (Cc Ls k)) :
    tR Ls k q bexp m K ah al j ≠ placeT Ls k q bexp m K ah al d v := by
  rcases v with ((((i | k | x) | τ) | c) | i | i | i | t | t | β | k | k) <;> simp [placeT, tR]

lemma eC_injective : Function.Injective (eC Ls k q bexp m K ah al) := fun a b h => by
  simpa [eC] using h

lemma tEO_injective : Function.Injective (tEO Ls k q bexp m K ah al) := fun a b h => by
  simpa [tEO] using h

lemma tW_e_ne_eC (x : Reg Ls q 2 (LeafCall.wd ah al K)) (a : Bits (Fin (Ls + k))) :
    (wT Ls k q bexp m K ah al).e x ≠ eC Ls k q bexp m K ah al a := by
  rcases x with j | r <;> simp [wT, tE, eC]

lemma tW_e_ne_tEO (x : Reg Ls q 2 (LeafCall.wd ah al K)) (a : Bits (Fin Ls)) :
    (wT Ls k q bexp m K ah al).e x ≠ tEO Ls k q bexp m K ah al a := by
  rcases x with j | r <;> simp [wT, tE, tEO]

end Wiring2

/-! ### The records of the terminal example -/

section Records

variable {Ls k q bexp m K ah al : ℕ}
variable {P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)}
  {Lk : Bits (Fin K) → Bits (Fin m) → Micro.LSt}

/-- The parent's correction, loaded from the indicators of the outer label. -/
noncomputable def corrT (tab : Bits (Fin (Ls + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (enc : Bits (Fin k) ≃ Fin q × Fin q) :
    Bits (Fin (nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K))) →
      List (Gate (TW Ls k q bexp m K ah al)) :=
  Circ.feedCorr (tEO Ls k q bexp m K ah al) (tTO Ls k q bexp m K ah al)
    (wT Ls k q bexp m K ah al).oS (Wires.jointQ (twin (tData tab enc)))

/-- The decoder of the outer label into the parent's correction indicators. -/
def decO (Ls k q bexp m K ah al : ℕ) : List (Gate (TW Ls k q bexp m K ah al)) :=
  Circ.decoder Ls (wT Ls k q bexp m K ah al).lab (tEO Ls k q bexp m K ah al)

/-- The decoder of the call label into the calls' correction indicators. -/
def decC (Ls k q bexp m K ah al : ℕ) : List (Gate (TW Ls k q bexp m K ah al)) :=
  Circ.decoder (Ls + k) (labT Ls k q bexp m K ah al) (eC Ls k q bexp m K ah al)

variable (P) in
/-- **The core of the terminal example**: the entry indicators decoded from the binary entry
index, the supply with the consumption of its parent, the entry indicators erased, and the three
selected calls with indicator-loaded corrections. -/
noncomputable def coreT (tab : Bits (Fin (Ls + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (enc : Bits (Fin k) ≃ Fin q × Fin q) : Circ (TW Ls k q bexp m K ah al) :=
  ((((Circ.ofList (Circ.decoder k (tX Ls k q bexp m K ah al)
      ((wT Ls k q bexp m K ah al).pI ∘ enc))).seq
    (((Circ.ofList (wT Ls k q bexp m K ah al).hY).seq ((wT Ls k q bexp m K ah al).circ
      (Circ.feedWith (tR Ls k q bexp m K ah al) (wT Ls k q bexp m K ah al).oS
        (corrT tab enc)))).seq
      (Circ.ofList (Circ.decoder k (tX Ls k q bexp m K ah al)
        ((wT Ls k q bexp m K ah al).pI ∘ enc)).reverse))).seq
    ((call P (corrInd tab false) (corrInd tab true)).map (placeT Ls k q bexp m K ah al 0))).seq
    ((call P (corrInd tab false) (corrInd tab true)).map (placeT Ls k q bexp m K ah al 1))).seq
    ((call P (corrInd tab false) (corrInd tab true)).map (placeT Ls k q bexp m K ah al 2))

variable (P) in
/-- **The terminal circuit**: the decoders of the outer label and of the call label, the core,
and both decoders reversed. -/
noncomputable def termT (tab : Bits (Fin (Ls + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (enc : Bits (Fin k) ≃ Fin q × Fin q) : Circ (TW Ls k q bexp m K ah al) :=
  (Circ.ofList (decO Ls k q bexp m K ah al)).seq
    (((Circ.ofList (decC Ls k q bexp m K ah al)).seq ((coreT P tab enc).seq
      (Circ.ofList (decC Ls k q bexp m K ah al).reverse))).seq
      (Circ.ofList (decO Ls k q bexp m K ah al).reverse))

/-- The three placed selected leaf operators commute with a reversed decoder that changes only
wires `T` outside their placements' leaf data and kernels, as a function of wires outside their
leaf data. -/
lemma comm_leafS_rev {gs : List (Gate (TW Ls k q bexp m K ah al))}
    (hcl : ∀ g ∈ gs, Circ.Classical g) {S T : TW Ls k q bexp m K ah al → Prop}
    (hfr : Circ.Frame gs.reverse (fun v => S v ∨ T v))
    (hT : ∀ z v, ¬ T v → Circ.listFn gs.reverse z v = z v)
    (hSU : ∀ d v (o : Micro.QL bexp m), S v → placeT Ls k q bexp m K ah al d (qW o) ≠ v)
    (hTU : ∀ d v, T v → ∀ w, (∀ c, cW c ≠ w) → placeT Ls k q bexp m K ah al d w ≠ v)
    (tab : Bits (Fin (Ls + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) :
    Circ.listOp gs.reverse * (leafS (placeT Ls k q bexp m K ah al) tab Lk 2 *
      leafS (placeT Ls k q bexp m K ah al) tab Lk 1 * leafS (placeT Ls k q bexp m K ah al) tab Lk 0) =
      (leafS (placeT Ls k q bexp m K ah al) tab Lk 2 *
        leafS (placeT Ls k q bexp m K ah al) tab Lk 1 *
          leafS (placeT Ls k q bexp m K ah al) tab Lk 0) * Circ.listOp gs.reverse := by
  have hinv : ∀ d, ∀ y x,
      leafS (placeT Ls k q bexp m K ah al) tab Lk d (Circ.listFn gs.reverse y)
        (Circ.listFn gs.reverse x) = leafS (placeT Ls k q bexp m K ah al) tab Lk d y x := by
    intro d
    refine inv_of_local (U := fun v => ∃ o, placeT Ls k q bexp m K ah al d (qW o) = v) hfr hT
      (fun v hv ⟨o, ho⟩ => hSU d v o hv ho)
      (fun v hv ⟨o, ho⟩ => hTU d v hv _ (fun c => by wires2) ho)
      (fun y x => liftOp_selOp_eq (placeT_injective d) tab _ y x) ?_
    intro y x y' x' hy hx
    have hw : ∀ (z z' : Bits (TW Ls k q bexp m K ah al)), (∀ v, ¬ T v → z v = z' v) →
        ∀ w, (∀ c, cW c ≠ w) → z (placeT Ls k q bexp m K ah al d w) =
          z' (placeT Ls k q bexp m K ah al d w) :=
      fun z z' h w hw => h _ fun hTw => hTU d _ hTw w hw rfl
    unfold selKer
    have e1 : x ∘ placeT Ls k q bexp m K ah al d ∘ (SelLeaf.W false).lab =
        x' ∘ placeT Ls k q bexp m K ah al d ∘ (SelLeaf.W false).lab :=
      funext fun i => hw x x' hx _ fun c => by wires2
    have e2 : x ∘ placeT Ls k q bexp m K ah al d ∘ (SelLeaf.W false).hi =
        x' ∘ placeT Ls k q bexp m K ah al d ∘ (SelLeaf.W false).hi :=
      funext fun i => hw x x' hx _ fun c => by wires2
    have e3 : x ∘ placeT Ls k q bexp m K ah al d ∘ (SelLeaf.W false).lo =
        x' ∘ placeT Ls k q bexp m K ah al d ∘ (SelLeaf.W false).lo :=
      funext fun i => hw x x' hx _ fun c => by wires2
    have e4 : x ∘ placeT Ls k q bexp m K ah al d ∘ modeW =
        x' ∘ placeT Ls k q bexp m K ah al d ∘ modeW :=
      funext fun i => hw x x' hx _ fun c => by wires2
    have e5 : y ∘ placeT Ls k q bexp m K ah al d ∘ qW = y' ∘ placeT Ls k q bexp m K ah al d ∘ qW :=
      funext fun i => hw y y' hy _ fun c => by wires2
    have e6 : x ∘ placeT Ls k q bexp m K ah al d ∘ qW = x' ∘ placeT Ls k q bexp m K ah al d ∘ qW :=
      funext fun i => hw x x' hx _ fun c => by wires2
    rw [e1, e2, e3, e4, e5, e6]
  exact comm_classical_of_inv (Circ.classical_reverse hcl)
    (inv_mul (inv_mul (hinv 2) (hinv 1)) (hinv 0))

/-- **The records of the terminal example.** On inputs with clean routing work, stored
registers and entry indicators, a clean parent register, clean correction workspaces and good
calls (clean program register, temporaries, lookup scratch and resources), and otherwise
arbitrary (coherent outer labels, entry indices, modes, addresses, leaf data and spectators): the
decoders, the supply consuming the pending parent state of `n_S` pairs, and the three selected
calls apply `S₂ S₁ S₀` with the records `teleWeights (n_S + 6w)`, every decoded indicator erased.
-/
theorem records_termT_gen (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (tab : Bits (Fin (Ls + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (enc : Bits (Fin k) ≃ Fin q × Fin q) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (TW Ls k q bexp m K ah al)) Kc ℂ}
    (hE : ∀ z k', E₀ z k' ≠ 0 →
      ((wT Ls k q bexp m K ah al).Clean z ∧ ∀ p, z ((wT Ls k q bexp m K ah al).pI p) = false) ∧
        z ∘ tR Ls k q bexp m K ah al = bzero ∧
        ((∀ a, z (tEO Ls k q bexp m K ah al a) = false) ∧ z (tTO Ls k q bexp m K ah al) = false) ∧
        ((∀ a, z (eC Ls k q bexp m K ah al a) = false) ∧ z (tC Ls k q bexp m K ah al) = false) ∧
        ∀ d, SelLeaf.Good (z ∘ placeT Ls k q bexp m K ah al d)) :
    RecordsAre (termT P tab enc)
      (selQ (wT Ls k q bexp m K ah al).lab (tR Ls k q bexp m K ah al)
          (Wires.jointQ (twin (tData tab enc))) *
        Circ.listOp (Circ.hReg (tR Ls k q bexp m K ah al)) * E₀)
      (leafS (placeT Ls k q bexp m K ah al) tab Lk 2 *
        leafS (placeT Ls k q bexp m K ah al) tab Lk 1 *
          leafS (placeT Ls k q bexp m K ah al) tab Lk 0 * E₀)
      1 (teleWeights (nS q 2 (LeafCall.wd ah al K) +
        (LeafCall.wd ah al K + LeafCall.wd ah al K) + (LeafCall.wd ah al K + LeafCall.wd ah al K) +
        (LeafCall.wd ah al K + LeafCall.wd ah al K))) := by
  -- the wires
  have hxI : ∀ i p, tX Ls k q bexp m K ah al i ≠ (wT Ls k q bexp m K ah al).pI p := fun i p => by
    simp [tX, wT, tE, Wires.pI]
  have hxs : ∀ i c d β, tX Ls k q bexp m K ah al i ≠ (wT Ls k q bexp m K ah al).yW c d β :=
    fun i c d β => by simp [tX, wT, tE, Wires.yW]
  have hxr : ∀ i j, tX Ls k q bexp m K ah al i ≠ tR Ls k q bexp m K ah al j := fun i j => by
    simp [tX, tR]
  have hoS : ∀ j, ∃ r, (wT Ls k q bexp m K ah al).oS j = Sum.inl r := fun j => ⟨_, rfl⟩
  have hFW : FeedWires (tR Ls k q bexp m K ah al) (wT Ls k q bexp m K ah al).oS
      (wT Ls k q bexp m K ah al).lab :=
    { hr := fun i j h => by simpa [tR] using h
      hro := fun i j h => by
        obtain ⟨r, hr⟩ := hoS j
        rw [hr] at h
        simp [tR] at h
      hlr := fun i j h => by simp [wT, tE, Wires.lab, tR] at h }
  have hRout : (wT Ls k q bexp m K ah al).Outside (tR Ls k q bexp m K ah al) := fun i a h => by
    simp [wT, tE, tR] at h
  have hot : ∀ j, (wT Ls k q bexp m K ah al).oS j ≠ tTO Ls k q bexp m K ah al := fun j h => by
    obtain ⟨r, hr⟩ := hoS j
    rw [hr] at h
    simp [tTO] at h
  have het : ∀ a, tEO Ls k q bexp m K ah al a ≠ tTO Ls k q bexp m K ah al := fun a => by
    simp [tEO, tTO]
  have hGs : Indep (wT Ls k q bexp m K ah al).Own
      (GoodInd (wT Ls k q bexp m K ah al).lab (tEO Ls k q bexp m K ah al)
        (tTO Ls k q bexp m K ah al)) := by
    intro z z' hzz
    have hl : z ∘ (wT Ls k q bexp m K ah al).lab = z' ∘ (wT Ls k q bexp m K ah al).lab :=
      funext fun i => hzz _ fun ⟨a, ha⟩ => by simp [wT, tE, Wires.lab] at ha
    have he : ∀ a, z (tEO Ls k q bexp m K ah al a) = z' (tEO Ls k q bexp m K ah al a) :=
      fun a => hzz _ fun ⟨b, hb⟩ => by simp [wT, tE, tEO] at hb
    have ht : z (tTO Ls k q bexp m K ah al) = z' (tTO Ls k q bexp m K ah al) :=
      hzz _ fun ⟨b, hb⟩ => by simp [wT, tE, tTO] at hb
    simp only [GoodInd, hl, he, ht]
  -- the core
  set Pin := selQ (wT Ls k q bexp m K ah al).lab (tR Ls k q bexp m K ah al)
      (Wires.jointQ (twin (tData tab enc))) *
    Circ.listOp (Circ.hReg (tR Ls k q bexp m K ah al)) with hPin
  set Out := leafS (placeT Ls k q bexp m K ah al) tab Lk 2 *
      leafS (placeT Ls k q bexp m K ah al) tab Lk 1 *
        leafS (placeT Ls k q bexp m K ah al) tab Lk 0 with hOut
  have hcore : ∀ E : Matrix (Bits (TW Ls k q bexp m K ah al)) Kc ℂ, (∀ z k', E z k' ≠ 0 →
      ((wT Ls k q bexp m K ah al).Clean z ∧ ∀ p, z ((wT Ls k q bexp m K ah al).pI p) = false) ∧
        z ∘ tR Ls k q bexp m K ah al = bzero ∧
        GoodInd (wT Ls k q bexp m K ah al).lab (tEO Ls k q bexp m K ah al)
          (tTO Ls k q bexp m K ah al) z ∧
        ∀ d, SelLeaf.Good (z ∘ placeT Ls k q bexp m K ah al d) ∧
          GoodInd labW eInd tInd (z ∘ placeT Ls k q bexp m K ah al d)) →
      RecordsAre (coreT P tab enc) (Pin * E) (Out * E) 1
        (teleWeights (nS q 2 (LeafCall.wd ah al K) +
          (LeafCall.wd ah al K + LeafCall.wd ah al K) +
          (LeafCall.wd ah al K + LeafCall.wd ah al K) +
          (LeafCall.wd ah al K + LeafCall.wd ah al K))) := by
    intro E hE'
    have h := decoded_three_calls hP (wT Ls k q bexp m K ah al) (tData tab enc) tab
      (labT Ls k q bexp m K ah al) (placeT Ls k q bexp m K ah al) placeT_injective placeT_lab
      placeT_res₀ placeT_res₁ placeT_slot placeT_data placeT_ne_pI enc
      (tX Ls k q bexp m K ah al) hxI hxs hxr hFW hRout (feedCorr_valid hot het) hGs
      (fun _ => corrInd tab false) (fun _ => corrInd tab true)
      (fun _ => GoodInd labW eInd tInd)
      (fun _ => feedCorr_valid (port_ne_tInd false) eInd_ne_tInd)
      (fun _ => feedCorr_valid (port_ne_tInd true) eInd_ne_tInd)
      (fun _ => readsLC_goodInd)
      (fun z k' hz => ⟨(hE' z k' hz).1, (hE' z k' hz).2.1, (hE' z k' hz).2.2.1,
        tData_label tab enc z⟩)
      (fun z k' hz => (hE' z k' hz).2.2.2)
    refine h.congr_out ?_
    simp only [hOut, Matrix.mul_one, Matrix.mul_assoc]
  -- the decoder of the call label around the core
  have hclC : ∀ g ∈ decC Ls k q bexp m K ah al, Circ.Classical g := Circ.decoder_classical _ _ _
  have hfrC := Circ.decoder_frame (Ls + k) (labT Ls k q bexp m K ah al) (eC Ls k q bexp m K ah al)
  have hnotC : ∀ z v, (∀ a, eC Ls k q bexp m K ah al a ≠ v) →
      Circ.listFn (decC Ls k q bexp m K ah al) z v = z v :=
    fun z v hv => listFn_decoder_of_not _ _ z v hv
  have hnotCr : ∀ z v, (∀ a, eC Ls k q bexp m K ah al a ≠ v) →
      Circ.listFn (decC Ls k q bexp m K ah al).reverse z v = z v :=
    fun z v hv => listFn_decoder_rev_of_not _ _ z v hv
  have hPinC : Circ.listOp (decC Ls k q bexp m K ah al) * Pin =
      Pin * Circ.listOp (decC Ls k q bexp m K ah al) := by
    have h1 : selQ (wT Ls k q bexp m K ah al).lab (tR Ls k q bexp m K ah al)
        (Wires.jointQ (twin (tData tab enc))) * Circ.listOp (decC Ls k q bexp m K ah al) =
        Circ.listOp (decC Ls k q bexp m K ah al) *
          selQ (wT Ls k q bexp m K ah al).lab (tR Ls k q bexp m K ah al)
            (Wires.jointQ (twin (tData tab enc))) := by
      unfold selQ
      apply comm_mono_id_classical hclC
      intro z
      have e1 : Circ.listFn (decC Ls k q bexp m K ah al) z ∘ (wT Ls k q bexp m K ah al).lab =
          z ∘ (wT Ls k q bexp m K ah al).lab :=
        funext fun i => hnotC z _ fun a h => tW_e_ne_eC _ a h.symm
      have e2 : Circ.listFn (decC Ls k q bexp m K ah al) z ∘ tR Ls k q bexp m K ah al =
          z ∘ tR Ls k q bexp m K ah al :=
        funext fun j => hnotC z _ fun a h => by simp [eC, tR] at h
      simp only [e1, e2]
    have h2 : Circ.listOp (Circ.hReg (tR Ls k q bexp m K ah al)) *
        Circ.listOp (decC Ls k q bexp m K ah al) =
        Circ.listOp (decC Ls k q bexp m K ah al) *
          Circ.listOp (Circ.hReg (tR Ls k q bexp m K ah al)) :=
      listOp_comm_of_disjoint (frame_hReg _) hfrC fun v ⟨j, hj⟩ h => by
        rcases h with ⟨i, hi⟩ | ⟨a, ha⟩
        · rw [← hj] at hi
          simp [labT, tR] at hi
        · rw [← hj] at ha
          simp [eC, tR] at ha
    rw [hPin, ← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc]
  have hOutC : Circ.listOp (decC Ls k q bexp m K ah al).reverse * Out =
      Out * Circ.listOp (decC Ls k q bexp m K ah al).reverse :=
    comm_leafS_rev hclC (S := fun v => ∃ i, labT Ls k q bexp m K ah al i = v)
      (T := fun v => ∃ a, eC Ls k q bexp m K ah al a = v)
      (fun g hg => hfrC g (List.mem_reverse.1 hg))
      (fun z v hv => hnotCr z v fun a h => hv ⟨a, h⟩)
      (fun d v o ⟨i, hi⟩ h => by
        rw [← hi, ← placeT_lab d i] at h
        exact absurd (placeT_injective d h) (by wires2))
      (fun d v ⟨a, ha⟩ w hw h => eC_ne_placeT d a w hw (ha.trans h.symm)) tab
  have hinner : ∀ E : Matrix (Bits (TW Ls k q bexp m K ah al)) Kc ℂ, (∀ z k', E z k' ≠ 0 →
      ((wT Ls k q bexp m K ah al).Clean z ∧ ∀ p, z ((wT Ls k q bexp m K ah al).pI p) = false) ∧
        z ∘ tR Ls k q bexp m K ah al = bzero ∧
        GoodInd (wT Ls k q bexp m K ah al).lab (tEO Ls k q bexp m K ah al)
          (tTO Ls k q bexp m K ah al) z ∧
        ((∀ a, z (eC Ls k q bexp m K ah al a) = false) ∧ z (tC Ls k q bexp m K ah al) = false) ∧
        ∀ d, SelLeaf.Good (z ∘ placeT Ls k q bexp m K ah al d)) →
      RecordsAre ((Circ.ofList (decC Ls k q bexp m K ah al)).seq ((coreT P tab enc).seq
          (Circ.ofList (decC Ls k q bexp m K ah al).reverse))) (Pin * E) (Out * E) 1
        (teleWeights (nS q 2 (LeafCall.wd ah al K) +
          (LeafCall.wd ah al K + LeafCall.wd ah al K) +
          (LeafCall.wd ah al K + LeafCall.wd ah al K) +
          (LeafCall.wd ah al K + LeafCall.wd ah al K))) := by
    intro E hE1
    refine records_around hclC _ hPinC hOutC ?_ hcore hE1
    rintro z ⟨⟨hCl, hI⟩, hr0, hGo, ⟨he0, ht0⟩, hG⟩
    have hW : ∀ x, Circ.listFn (decC Ls k q bexp m K ah al) z ((wT Ls k q bexp m K ah al).e x) =
        z ((wT Ls k q bexp m K ah al).e x) := fun x => hnotC z _ fun a h => tW_e_ne_eC x a h.symm
    obtain ⟨hd0, -⟩ := Circ.listFn_decoder (Ls + k) (labT Ls k q bexp m K ah al)
      (eC Ls k q bexp m K ah al) eC_injective (fun i a => by simp [labT, eC]) z he0
    have hd1 : ∀ a, Circ.listFn (decC Ls k q bexp m K ah al) z (eC Ls k q bexp m K ah al a) =
        decide (z ∘ labT Ls k q bexp m K ah al = a) := hd0
    have hlabT : Circ.listFn (decC Ls k q bexp m K ah al) z ∘ labT Ls k q bexp m K ah al =
        z ∘ labT Ls k q bexp m K ah al :=
      funext fun i => hnotC z _ fun a h => by simp [labT, eC] at h
    refine ⟨⟨?_, fun p => (hW _).trans (hI p)⟩, ?_, ?_, fun d => ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨c1, c2, c3, c4, c5⟩ := hCl
      exact ⟨fun a => (hW _).trans (c1 a), fun b => (hW _).trans (c2 b),
        fun p => (hW _).trans (c3 p), fun p => (hW _).trans (c4 p),
        fun c k' β => (hW _).trans (c5 c k' β)⟩
    · funext j
      rw [Function.comp_apply, hnotC z _ fun a h => by simp [eC, tR] at h]
      exact congrFun hr0 j
    · obtain ⟨g1, g2⟩ := hGo
      have hl : Circ.listFn (decC Ls k q bexp m K ah al) z ∘ (wT Ls k q bexp m K ah al).lab =
          z ∘ (wT Ls k q bexp m K ah al).lab := funext fun i => hW _
      refine ⟨fun a => ?_, ?_⟩
      · rw [hnotC z _ fun b h => by simp [eC, tEO] at h, hl]
        exact g1 a
      · rw [hnotC z _ fun b h => by simp [eC, tTO] at h]
        exact g2
    · refine (good_congr_C (y := z ∘ placeT Ls k q bexp m K ah al d) fun v hv => ?_).1 (hG d)
      exact (hnotC z _ fun a h => eC_ne_placeT d a v hv h).symm
    · intro a
      show Circ.listFn (decC Ls k q bexp m K ah al) z (eC Ls k q bexp m K ah al a) = _
      rw [hd1 a]
      congr 2
      exact hlabT.symm
    · show Circ.listFn (decC Ls k q bexp m K ah al) z (tC Ls k q bexp m K ah al) = false
      rw [hnotC z _ fun a h => by simp [eC, tC] at h]
      exact ht0
  -- the decoder of the outer label around everything
  have hclO : ∀ g ∈ decO Ls k q bexp m K ah al, Circ.Classical g := Circ.decoder_classical _ _ _
  have hfrO := Circ.decoder_frame Ls (wT Ls k q bexp m K ah al).lab (tEO Ls k q bexp m K ah al)
  have hnotO : ∀ z v, (∀ a, tEO Ls k q bexp m K ah al a ≠ v) →
      Circ.listFn (decO Ls k q bexp m K ah al) z v = z v :=
    fun z v hv => listFn_decoder_of_not _ _ z v hv
  have hnotOr : ∀ z v, (∀ a, tEO Ls k q bexp m K ah al a ≠ v) →
      Circ.listFn (decO Ls k q bexp m K ah al).reverse z v = z v :=
    fun z v hv => listFn_decoder_rev_of_not _ _ z v hv
  have hPinO : Circ.listOp (decO Ls k q bexp m K ah al) * Pin =
      Pin * Circ.listOp (decO Ls k q bexp m K ah al) := by
    have h1 : selQ (wT Ls k q bexp m K ah al).lab (tR Ls k q bexp m K ah al)
        (Wires.jointQ (twin (tData tab enc))) * Circ.listOp (decO Ls k q bexp m K ah al) =
        Circ.listOp (decO Ls k q bexp m K ah al) *
          selQ (wT Ls k q bexp m K ah al).lab (tR Ls k q bexp m K ah al)
            (Wires.jointQ (twin (tData tab enc))) := by
      unfold selQ
      apply comm_mono_id_classical hclO
      intro z
      have e1 : Circ.listFn (decO Ls k q bexp m K ah al) z ∘ (wT Ls k q bexp m K ah al).lab =
          z ∘ (wT Ls k q bexp m K ah al).lab :=
        funext fun i => hnotO z _ fun a h => tW_e_ne_tEO _ a h.symm
      have e2 : Circ.listFn (decO Ls k q bexp m K ah al) z ∘ tR Ls k q bexp m K ah al =
          z ∘ tR Ls k q bexp m K ah al :=
        funext fun j => hnotO z _ fun a h => by simp [tEO, tR] at h
      simp only [e1, e2]
    have h2 : Circ.listOp (Circ.hReg (tR Ls k q bexp m K ah al)) *
        Circ.listOp (decO Ls k q bexp m K ah al) =
        Circ.listOp (decO Ls k q bexp m K ah al) *
          Circ.listOp (Circ.hReg (tR Ls k q bexp m K ah al)) :=
      listOp_comm_of_disjoint (frame_hReg _) hfrO fun v ⟨j, hj⟩ h => by
        rcases h with ⟨i, hi⟩ | ⟨a, ha⟩
        · rw [← hj] at hi
          simp [wT, tE, Wires.lab, tR] at hi
        · rw [← hj] at ha
          simp [tEO, tR] at ha
    rw [hPin, ← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc]
  have hOutO : Circ.listOp (decO Ls k q bexp m K ah al).reverse * Out =
      Out * Circ.listOp (decO Ls k q bexp m K ah al).reverse :=
    comm_leafS_rev hclO (S := fun v => ∃ i, (wT Ls k q bexp m K ah al).lab i = v)
      (T := fun v => ∃ a, tEO Ls k q bexp m K ah al a = v)
      (fun g hg => hfrO g (List.mem_reverse.1 hg))
      (fun z v hv => hnotOr z v fun a h => hv ⟨a, h⟩)
      (fun d v o ⟨i, hi⟩ h => by
        have e : (wT Ls k q bexp m K ah al).lab i =
            placeT Ls k q bexp m K ah al d (labW (Fin.castAdd k i)) := rfl
        rw [← hi, e] at h
        exact absurd (placeT_injective d h) (by wires2))
      (fun d v ⟨a, ha⟩ w _ h => tEO_ne_placeT d a w (ha.trans h.symm)) tab
  refine records_around hclO _ hPinO hOutO ?_ hinner hE
  rintro z ⟨⟨hCl, hI⟩, hr0, ⟨he0, ht0⟩, ⟨hc0, htc⟩, hG⟩
  have hW : ∀ x, Circ.listFn (decO Ls k q bexp m K ah al) z ((wT Ls k q bexp m K ah al).e x) =
      z ((wT Ls k q bexp m K ah al).e x) := fun x => hnotO z _ fun a h => tW_e_ne_tEO x a h.symm
  obtain ⟨hd0, -⟩ := Circ.listFn_decoder Ls (wT Ls k q bexp m K ah al).lab
    (tEO Ls k q bexp m K ah al) tEO_injective (fun i a => tW_e_ne_tEO _ a) z he0
  have hd1 : ∀ a, Circ.listFn (decO Ls k q bexp m K ah al) z (tEO Ls k q bexp m K ah al a) =
      decide (z ∘ (wT Ls k q bexp m K ah al).lab = a) := hd0
  refine ⟨⟨?_, fun p => (hW _).trans (hI p)⟩, ?_, ⟨fun a => ?_, ?_⟩, ⟨fun a => ?_, ?_⟩,
    fun d => ?_⟩
  · obtain ⟨c1, c2, c3, c4, c5⟩ := hCl
    exact ⟨fun a => (hW _).trans (c1 a), fun b => (hW _).trans (c2 b),
      fun p => (hW _).trans (c3 p), fun p => (hW _).trans (c4 p),
      fun c k' β => (hW _).trans (c5 c k' β)⟩
  · funext j
    rw [Function.comp_apply, hnotO z _ fun a h => by simp [tEO, tR] at h]
    exact congrFun hr0 j
  · rw [hd1 a]
    congr 2
    exact (funext fun i => hW _).symm
  · rw [hnotO z _ fun a h => by simp [tEO, tTO] at h]
    exact ht0
  · rw [hnotO z _ fun b h => by simp [tEO, eC] at h]
    exact hc0 a
  · rw [hnotO z _ fun b h => by simp [tEO, tC] at h]
    exact htc
  · have hf : Circ.listFn (decO Ls k q bexp m K ah al) z ∘ placeT Ls k q bexp m K ah al d =
        z ∘ placeT Ls k q bexp m K ah al d :=
      funext fun v => hnotO z _ fun a h => tEO_ne_placeT d a v h
    rw [hf]
    exact hG d

/-! ### Counts of the same circuit -/

/-- **Counts of the terminal circuit**, for the interpreter of `P`: Toffoli gates of the decoders
in both directions (`2(2^{Ls} - 1)`, `2(2^{Ls+k} - 1)`, `2(2^k - 1)`), of the copies of the supply
in both directions (`2 · 2(2w)(3q² + 2q)`) and of the three calls (two lookups of `6w` each and the
interpreter); operations of the decoders, the Hadamards on the six slots, the flags and copies,
the consumption of the `2n_S` parent qubits with the reads of its correction
(`(2n_S + 1)(2 · 2^{Ls} + 1)`), and the three calls, each with two lookups of `18w` operations
and the reads of their corrections (`(2w + 1)(2 · 2^{Ls+k} + 1)` each), and the interpreter. The
circuit has no `T` gates. -/
theorem counts_termT_gen (hK : 1 ≤ K)
    (tab : Bits (Fin (Ls + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (enc : Bits (Fin k) ≃ Fin q × Fin q) :
    (termT P tab enc).tofCount ≤
        2 * (2 ^ Ls - 1) + 2 * (2 ^ (Ls + k) - 1) + 2 * (2 ^ k - 1) +
          2 * (2 * (LeafCall.wd ah al K + LeafCall.wd ah al K) * (3 * (q * q) + 2 * q)) +
          3 * (2 * (6 * LeafCall.wd ah al K) + (Micro.leafCirc P).tofCount) ∧
      (termT P tab enc).opCount ≤
        2 * (2 ^ (Ls + 1) - 1) + 2 * (2 ^ (Ls + k + 1) - 1) + 2 * (2 ^ (k + 1) - 1) +
          2 * 3 * (LeafCall.wd ah al K + LeafCall.wd ah al K) +
          2 * (6 * (q * q) + 2 * (LeafCall.wd ah al K + LeafCall.wd ah al K) *
            (3 * (q * q) + 2 * q)) +
          (3 * (nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K)) +
            (nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K) + 1) *
              (2 * 2 ^ Ls + 1)) +
          3 * (2 * (18 * LeafCall.wd ah al K + (LeafCall.wd ah al K + LeafCall.wd ah al K + 1) *
            (2 * 2 ^ (Ls + k) + 1)) + (Micro.leafCirc P).opCount) ∧
      (termT P tab enc).NoT := by
  have hdOt : ((decO Ls k q bexp m K ah al).map Gate.tof).sum = 2 ^ Ls - 1 :=
    XorLk.tof_decoder _ _ _
  have hdCt : ((decC Ls k q bexp m K ah al).map Gate.tof).sum = 2 ^ (Ls + k) - 1 :=
    XorLk.tof_decoder _ _ _
  have hdEt : ((Circ.decoder k (tX Ls k q bexp m K ah al)
      ((wT Ls k q bexp m K ah al).pI ∘ enc)).map Gate.tof).sum = 2 ^ k - 1 :=
    XorLk.tof_decoder _ _ _
  have hdOl : (decO Ls k q bexp m K ah al).length = 2 ^ (Ls + 1) - 1 := Circ.length_decoder _ _ _
  have hdCl : (decC Ls k q bexp m K ah al).length = 2 ^ (Ls + k + 1) - 1 :=
    Circ.length_decoder _ _ _
  have hdEl : (Circ.decoder k (tX Ls k q bexp m K ah al)
      ((wT Ls k q bexp m K ah al).pI ∘ enc)).length = 2 ^ (k + 1) - 1 :=
    Circ.length_decoder _ _ _
  obtain ⟨hst, hso, -⟩ := (wT Ls k q bexp m K ah al).counts
    (Circ.feedWith (tR Ls k q bexp m K ah al) (wT Ls k q bexp m K ah al).oS (corrT tab enc))
  have hft : (Circ.feedWith (tR Ls k q bexp m K ah al) (wT Ls k q bexp m K ah al).oS
      (corrT tab enc)).tofCount = 0 :=
    tofCount_feedWith _ _ _ fun s => feedCorr_noT s
  have hfo := opCount_feedWith_le (tR Ls k q bexp m K ah al) (wT Ls k q bexp m K ah al).oS
    (corrT tab enc) _ fun s => length_feedCorr_le _ _ s
  have hYt := (wT Ls k q bexp m K ah al).tof_hY
  have hYl := (wT Ls k q bexp m K ah al).length_hY
  have hT0 : ∀ b s, ((corrInd (bexp := bexp) (m := m) (ah := ah) (al := al) (K := K) tab b s).map
      Gate.tof).sum ≤ 0 := by
    intro b s
    rw [Nat.le_zero]
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
    exact feedCorr_noT s g hg
  have hB : ∀ b s, (corrInd (bexp := bexp) (m := m) (ah := ah) (al := al) (K := K) tab b s).length ≤
      (LeafCall.wd ah al K + LeafCall.wd ah al K + 1) * (2 * 2 ^ (Ls + k) + 1) := fun b s =>
    length_feedCorr_le (SelLeaf.W b).port (XorLk.Wires.lkQ tab) s
  obtain ⟨c1t, c1o⟩ := (SelLeaf.W (bexp := bexp) (m := m) (C := Cc Ls k) false).counts_circ_le hK
    (corrInd tab false) 0 _ (hT0 false) (hB false)
  obtain ⟨c2t, c2o⟩ := (SelLeaf.W (bexp := bexp) (m := m) (C := Cc Ls k) true).counts_circ_le hK
    (corrInd tab true) 0 _ (hT0 true) (hB true)
  have hct : (call P (corrInd tab false) (corrInd tab true)).tofCount ≤
      2 * (6 * LeafCall.wd ah al K) + (Micro.leafCirc P).tofCount := by
    simp only [call, Circ.tofCount_seq, cI, Circ.tofCount_map]
    omega
  have hco : (call P (corrInd tab false) (corrInd tab true)).opCount ≤
      2 * (18 * LeafCall.wd ah al K + (LeafCall.wd ah al K + LeafCall.wd ah al K + 1) *
        (2 * 2 ^ (Ls + k) + 1)) + (Micro.leafCirc P).opCount := by
    simp only [call, Circ.opCount_seq, cI, Circ.opCount_map]
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [termT, coreT, Circ.tofCount_seq, Circ.tofCount_ofList, Circ.tofCount_map,
      List.map_reverse, List.sum_reverse]
    omega
  · simp only [termT, coreT, Circ.opCount_seq, Circ.opCount_ofList, Circ.opCount_map,
      List.length_reverse]
    omega
  · have hdN : ∀ (n : ℕ) (x : Fin n → TW Ls k q bexp m K ah al)
        (e : Bits (Fin n) → TW Ls k q bexp m K ah al),
        (Circ.ofList (Circ.decoder n x e)).NoT ∧ (Circ.ofList (Circ.decoder n x e).reverse).NoT :=
      fun n x e => ⟨Circ.noT_ofList fun g hg => (Circ.decoder_classical n x e g hg).noT,
        Circ.noT_ofList fun g hg => (Circ.decoder_classical n x e g (List.mem_reverse.1 hg)).noT⟩
    have hcN : (call P (corrInd tab false) (corrInd tab true)).NoT :=
      ((SelLeaf.W false).noT_circ _ (noT_corrInd tab false)).seq
        (((Micro.elem_leafCirc P).map gI_injective).noT.seq
          ((SelLeaf.W true).noT_circ _ (noT_corrInd tab true)))
    have hsN : ((Circ.ofList (wT Ls k q bexp m K ah al).hY).seq ((wT Ls k q bexp m K ah al).circ
        (Circ.feedWith (tR Ls k q bexp m K ah al) (wT Ls k q bexp m K ah al).oS
          (corrT tab enc)))).NoT := by
      refine (Circ.noT_ofList fun g hg => ?_).seq ((Circ.noT_ofList fun g hg =>
        ((wT Ls k q bexp m K ah al).fwd_elem g hg).noT).seq
          ((noT_feedWith _ _ _ fun s => Wires.feedCorr_noT' _ _ _ _ s).seq
            (Circ.noT_ofList fun g hg =>
              ((wT Ls k q bexp m K ah al).fwd_elem g (List.mem_reverse.1 hg)).noT)))
      obtain ⟨v, rfl⟩ := (wT Ls k q bexp m K ah al).hY_gates g hg
      trivial
    unfold termT coreT
    exact (hdN _ _ _).1.seq ((((hdN _ _ _).1.seq ((((((hdN _ _ _).1.seq
      (hsN.seq (hdN _ _ _).2)).seq (hcN.map _)).seq (hcN.map _)).seq (hcN.map _)).seq
        (hdN _ _ _).2))).seq (hdN _ _ _).2)

end Records

/-! ### The number of wires -/

/-- **The number of wires of the terminal layout**: the supply's registers other than the outer
label (entry indicators, flags, six destination pairs and the stored registers), the call label,
the shared wires of the calls (program register, leaf data, temporaries, the `2^{Ls+k} + 1`
wires of their correction workspace, two ports and the low indicators), the modes and addresses
of the three calls, the parent register and the `2^{Ls} + 1` wires of the parent's correction
workspace. -/
theorem card_TW (Ls k q bexp m K ah al : ℕ) :
    Fintype.card (TW Ls k q bexp m K ah al) =
      (3 * (q * q) + 2 * q + 2 * 3 * (LeafCall.wd ah al K + LeafCall.wd ah al K) +
          2 * (q * q + (q + q)) * (LeafCall.wd ah al K + LeafCall.wd ah al K)) +
        (Ls + k) +
        (K + Fintype.card (Micro.QL bexp m) + Micro.tL bexp m K + (2 ^ (Ls + k) + 1) +
          LeafCall.wd ah al K + LeafCall.wd ah al K + 2 ^ al) +
        3 * (2 + ah + al) +
        ((nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K)) + (2 ^ Ls + 1)) := by
  simp only [TW, RegNL, ShW, OwnW, Cc, XtW, Enc, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_unit]
  ring

/-! ### The terminal example at the layout `l`: the height-zero decoding -/

section Layout_l

open Round

variable {l Ls k q ah al : ℕ}

/-- The placed selected leaf operator of call `d` at the layout `l`: the selected mode of the
height-zero decoding `Round.decU hl 0` of the word read from the table. -/
noncomputable def leafU (F : SeedFamily l) (hl : 4095 ≤ l)
    (tab : Bits (Fin (Ls + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin (KL l))) (d : Fin 3) :
    Op (TW Ls k q (Depth.bexp l) (gridExp l) (KL l) ah al) :=
  liftOp (placeT Ls k q (Depth.bexp l) (gridExp l) (KL l) ah al d)
    (SelLeaf.selOp (Ls + k) ah al (Cc Ls k) tab (fun x => decU (F := F) hl 0 x) :
      Op (SW (Depth.bexp l) (gridExp l) (KL l) (Ls + k) ah al (Cc Ls k)))

/-- The elementary terminal circuit at the layout `l`. -/
noncomputable def termCirc (tab : Bits (Fin (Ls + k)) → Bits (Fin ah) → Bits (Fin al) →
    Bits (Fin (KL l))) (enc : Bits (Fin k) ≃ Fin q × Fin q) :
    Circ (TW Ls k q (Depth.bexp l) (gridExp l) (KL l) ah al) :=
  Circ.legal (termT (Micro.decP7 (Depth.bexp l) (gridExp l) (KL l)) tab enc)

/-- **The terminal example at the layout `l`, as one elementary circuit.** The three calls apply
the selected modes of the height-zero decodings of their words, for arbitrary coherent outer
labels, entry indices, modes (forward, adjoint and disabled), addresses, leaf data and spectators,
with the records `teleWeights (n_S + 6w)` of the parent's consumption and the six lookups; every
decoded indicator is erased. The circuit is elementary, with the stated worst-record Toffoli count
and operation count. -/
theorem terminal_endpoint (F : SeedFamily l) (hl : 4095 ≤ l)
    (tab : Bits (Fin (Ls + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin (KL l)))
    (enc : Bits (Fin k) ≃ Fin q × Fin q) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (TW Ls k q (Depth.bexp l) (gridExp l) (KL l) ah al)) Kc ℂ}
    (hE : ∀ z k', E₀ z k' ≠ 0 →
      ((wT Ls k q (Depth.bexp l) (gridExp l) (KL l) ah al).Clean z ∧
          ∀ p, z ((wT Ls k q (Depth.bexp l) (gridExp l) (KL l) ah al).pI p) = false) ∧
        z ∘ tR Ls k q (Depth.bexp l) (gridExp l) (KL l) ah al = bzero ∧
        ((∀ a, z (tEO Ls k q (Depth.bexp l) (gridExp l) (KL l) ah al a) = false) ∧
          z (tTO Ls k q (Depth.bexp l) (gridExp l) (KL l) ah al) = false) ∧
        ((∀ a, z (eC Ls k q (Depth.bexp l) (gridExp l) (KL l) ah al a) = false) ∧
          z (tC Ls k q (Depth.bexp l) (gridExp l) (KL l) ah al) = false) ∧
        ∀ d, SelLeaf.Good (z ∘ placeT Ls k q (Depth.bexp l) (gridExp l) (KL l) ah al d)) :
    RecordsAre (termCirc tab enc)
      (selQ (wT Ls k q (Depth.bexp l) (gridExp l) (KL l) ah al).lab
          (tR Ls k q (Depth.bexp l) (gridExp l) (KL l) ah al)
          (Wires.jointQ (twin (tData tab enc))) *
        Circ.listOp (Circ.hReg (tR Ls k q (Depth.bexp l) (gridExp l) (KL l) ah al)) * E₀)
      (leafU F hl tab 2 * leafU F hl tab 1 * leafU F hl tab 0 * E₀)
      1 (teleWeights (nS q 2 (LeafCall.wd ah al (KL l)) +
        (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l)) +
        (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l)) +
        (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l)))) ∧
    (termCirc (q := q) tab enc).Elem ∧
    (termCirc (q := q) tab enc).tofCount ≤
      2 * (2 ^ Ls - 1) + 2 * (2 ^ (Ls + k) - 1) + 2 * (2 ^ k - 1) +
        2 * (2 * (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l)) * (3 * (q * q) + 2 * q)) +
        3 * (2 * (6 * LeafCall.wd ah al (KL l)) + (50 + 2 * gridExp l +
          16 * (2 + (17 + 7 * gridExp l + 8 * Depth.bexp l) * KL l) + 48 * Depth.bexp l)) ∧
    (termCirc (q := q) tab enc).opCount ≤
      3 * (2 * (2 ^ (Ls + 1) - 1) + 2 * (2 ^ (Ls + k + 1) - 1) + 2 * (2 ^ (k + 1) - 1) +
        2 * 3 * (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l)) +
        2 * (6 * (q * q) + 2 * (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l)) *
          (3 * (q * q) + 2 * q)) +
        (3 * (nS q 2 (LeafCall.wd ah al (KL l)) + nS q 2 (LeafCall.wd ah al (KL l))) +
          (nS q 2 (LeafCall.wd ah al (KL l)) + nS q 2 (LeafCall.wd ah al (KL l)) + 1) *
            (2 * 2 ^ Ls + 1)) +
        3 * (2 * (18 * LeafCall.wd ah al (KL l) +
          (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l) + 1) * (2 * 2 ^ (Ls + k) + 1)) +
          3 * (50 + 2 * gridExp l + 16 * (2 + (17 + 7 * gridExp l + 8 * Depth.bexp l) * KL l) +
            48 * Depth.bexp l))) ∧
    Fintype.card (TW Ls k q (Depth.bexp l) (gridExp l) (KL l) ah al) =
      (3 * (q * q) + 2 * q + 2 * 3 * (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l)) +
          2 * (q * q + (q + q)) * (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l))) +
        (Ls + k) +
        (KL l + Fintype.card (Micro.QL (Depth.bexp l) (gridExp l)) +
          Micro.tL (Depth.bexp l) (gridExp l) (KL l) + (2 ^ (Ls + k) + 1) +
          LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l) + 2 ^ al) +
        3 * (2 + ah + al) +
        ((nS q 2 (LeafCall.wd ah al (KL l)) + nS q 2 (LeafCall.wd ah al (KL l))) +
          (2 ^ Ls + 1)) := by
  obtain ⟨ht, ho, hN⟩ := counts_termT_gen (P := Micro.decP7 (Depth.bexp l) (gridExp l) (KL l))
    (one_le_KL l) tab enc
  have hL := Micro.counts_leafCircB (Depth.bexp l) (gridExp l) (KL l)
  refine ⟨RecordsAre.legal_iff.2 (records_termT_gen (Micro.decPB_eval 7 _ _ _) tab enc hE),
    Circ.elem_legal hN, (Circ.tofCount_legal_le _).trans ?_,
    (Circ.opCount_legal_le _).trans (Nat.mul_le_mul_left 3 ?_), card_TW _ _ _ _ _ _ _ _⟩
  · refine ht.trans ?_
    have := hL.1
    unfold Micro.leafCircB at this
    omega
  · refine ho.trans ?_
    have := hL.2.1
    unfold Micro.leafCircB at this
    omega

end Layout_l

end Supply

end Graded
