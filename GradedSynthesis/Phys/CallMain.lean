import GradedSynthesis.Phys.CallSize

/-!
# The coded child call: cost, width and the main theorem

* `tcount_circ` bounds the cost of a coded call by the cost of the child's consumption circuit
  plus bank preparation and unpreparation, split loads for the bank corrections, the selected
  triple decoder of Lemma 6.1 including its split loads, and computation and erasure of three
  sets of one-hot indicators. These indicators decode the wires `Lx ⊕ Ly`, the wires `Lz` and
  the copied slot label `ycp` separately. Each split load contributes a factor `2 · 2^nZ`.
* `codedCall` packages the parent-side gadget for every coded spec, label and programme
  family with the record identity, cost bound and width bound.
* `Phys/CallRoute.lean` gives the routing data and the bound `ng ≤ 8R`.
-/

open Matrix

namespace Graded

namespace Call

/-! ### Costs of Clifford layers -/

lemma cost_map_gates {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (f : ι → κ)
    (gs : List (Gate ι)) :
    ((gs.map (Gate.map f)).map Gate.cost).sum = (gs.map Gate.cost).sum := by
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  exact Gate.cost_map f g

lemma cost_bellGates {P T Ev : Type*} [Fintype P] [DecidableEq P] [Fintype T] [DecidableEq T]
    [Fintype Ev] {w : Ev → ℕ} (lay : ResLayoutG T Ev w) :
    ((lay.bellGates (P := P)).map Gate.cost).sum = 0 := by
  unfold ResLayoutG.bellGates
  rw [Circ.sum_map_flatMap]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
  rw [List.map_append, List.sum_append, Parity.cost_hReg, Parity.cost_cxReg]
  rfl

lemma cost_bellL {Lz Lh Ls q H : ℕ} {w : Fin H → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Parity.PW Lz Lh Ls q H w → ι) (l : List (Fin H × Parity.Enc q)) :
    ((Parity.bellL f l).map Gate.cost).sum = 0 := by
  unfold Parity.bellL
  rw [Circ.sum_map_flatMap]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  unfold Parity.encBell Parity.bellPair
  rw [List.map_append, List.sum_append, Parity.cost_hReg, Parity.cost_cxReg]
  rfl

/-- Cost of one parent bank event: two preparations and the split loads of the corrections. -/
lemma tcount_bankCirc {H : ℕ} {w : Fin H → ℕ} {M R q h K : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (τ : Fin h ≃ Bank.TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (rt : Bank.Router R h) (f : Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R) → ι)
    {Lz Lh : ℕ} (r o : Fin (R * q + R * q) → ι) (ez : Bits (Fin Lz) → ι)
    (eh : Bits (Fin Lh) → ι) (s t : ι)
    (G : Bits (Fin (Lz + Lh)) → Fin M → (e : Fin H) → Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    (Bank.BatchW.bankCirc τ m rt f r o ez eh s t G).tcount ≤
      8 * q * Bank.BatchW.ancN rt.k R + (R * q + R * q + 1) * (2 * 2 ^ Lz) := by
  unfold Bank.BatchW.bankCirc
  rw [Circ.tcount_seq, Circ.tcount_seq, Circ.tcount_ofList, Circ.tcount_ofList, cost_map_gates,
    cost_map_gates, List.map_reverse, List.sum_reverse]
  have h0 := Parity.tcount_teleport_le (Bank.BatchW.bankReg f) r o
    (Circ.selCorrS ez eh s t o (fun u => Parity.blockQ (Bank.BatchW.Fhat τ m (G u))))
    ((R * q + R * q + 1) * (2 * 2 ^ Lz)) (fun u v => (Circ.cost_selCorrS _ _ _ _ _ _ u v).le)
  have h1 := Bank.BatchW.cost_pre_le (K := K) τ m rt
  have h2 : 8 * q * Bank.BatchW.ancN rt.k R =
      4 * q * Bank.BatchW.ancN rt.k R + 4 * q * Bank.BatchW.ancN rt.k R := by ring
  omega

namespace CodedCall

variable {C : LevelImpl} {hT : C.Triple} (G : CodedCall C hT)

lemma cost_gInd : (G.gInd.map Gate.cost).sum =
    ((2 ^ G.nH - 1) + (2 ^ G.nZ - 1)) + (2 ^ Fintype.card G.Ly - 1) := by
  simp only [gInd, gCopy, gDecXY, gDecY, gLoad, List.map_append, List.sum_append,
    Parity.cost_cxReg, Circ.cost_decoder, cost_loads]
  omega

lemma cost_gZero : (G.gZero.map Gate.cost).sum =
    ((2 ^ G.nH - 1) + (2 ^ G.nZ - 1)) + (2 ^ Fintype.card G.Ly - 1) := by
  simp only [gZero, gCons, gEnc, List.map_append, List.sum_append, cost_gInd, cost_map_gates,
    cost_bellGates, cost_bellL]
  omega

/-- **Non-Clifford count of the coded call.** -/
theorem tcount_circ (cC : Circ (G.Pers ⊕ G.Tc)) :
    (G.circ cC).tcount ≤ cC.tcount + (8 * G.qt * G.ng + (G.R * G.qt + G.R * G.qt + 1) *
        (2 * 2 ^ G.nZ)) +
      (G.q * G.q + 2 * G.q) * ∑ c, (12 * hT.tw c + (hT.tw c + hT.tw c + 1) * (2 * 2 ^ G.nZ)) +
      2 * (((2 ^ G.nH - 1) + (2 ^ G.nZ - 1)) + (2 ^ Fintype.card G.Ly - 1)) := by
  unfold circ
  rw [Circ.tcount_seq, Circ.tcount_seq, Circ.tcount_seq, Circ.tcount_seq, Circ.tcount_ofList,
    Circ.tcount_ofList, Circ.tcount_map, cost_gZero, List.map_reverse, List.sum_reverse,
    cost_gInd]
  have h1 : (Bank.BatchW.bankCirc G.τ G.m G.rt G.fB G.rP G.oP G.tzR G.teR G.scR G.ptW
      G.bankData).tcount ≤ 8 * G.qt * G.ng + (G.R * G.qt + G.R * G.qt + 1) * (2 * 2 ^ G.nZ) :=
    tcount_bankCirc G.τ G.m G.rt G.fB G.rP G.oP G.tzR G.teR G.scR G.ptW G.bankData
  have h2 := Parity.tcount_tripleDecoder (f := G.fD) G.decF G.decSel
  omega

/-- **Width of the coded call** (temporaries besides the child's). -/
theorem card_tmp : Fintype.card G.Tmp = Fintype.card G.Tc +
    ((6 * (G.R * G.qt) + 2 + 2 ^ G.nZ + 2 ^ G.nH + 2 ^ Fintype.card G.Ly +
      nGrp G.M G.q + 2 * (G.h * G.qt) + 2 * (G.h * Nat.clog 2 G.R) + G.ng) +
    (Fintype.card G.Ly + (4 * (G.q * G.q + 2 * G.q) + 2) * ∑ c, hT.tw c + 4)) := by
  rw [Fintype.card_sum, Fintype.card_sum, BankTW.card_eq, XW.card_eq]

end CodedCall

/-! ### The main theorem -/

end Call

/-- The caller-label wires `Lz ⊕ Lx` inside the persistent wires `(Lz ⊕ (Lx ⊕ Ly)) ⊕ X` of one
call. -/
def callLabP (Lz Lx Ly X : Type) : Lz ⊕ Lx → (Lz ⊕ (Lx ⊕ Ly)) ⊕ X :=
  Sum.elim (fun z => .inl (.inl z)) (fun x => .inl (.inr (.inl x)))

lemma callLabP_injective (Lz Lx Ly X : Type) : Function.Injective (callLabP Lz Lx Ly X) := by
  rintro (a | a) (b | b) h <;> simp_all [callLabP]

/-- **One selected child call as data**: temporaries, a resource layout for the
events `Ev` selected by the caller label `Lz ⊕ Lx` (read through `callLabP`), the circuit on the
persistent wires `(Lz ⊕ (Lx ⊕ Ly)) ⊕ X` and the temporaries, the operator `selOpG M`, the
non-Clifford count `≤ tc`, the width `≤ wc` and a description of size `≤ sc`. -/
structure CallCons (Lz Lx Ly X : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lx] [DecidableEq Lx]
    [Fintype Ly] [DecidableEq Ly] [Fintype X] [DecidableEq X] (Ev : Type) [Fintype Ev]
    [DecidableEq Ev] (w : Ev → ℕ) (F : Bits (Lz ⊕ Lx) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    (M : Bits (Lz ⊕ (Lx ⊕ Ly)) → Op X) (tc wc sc : ℝ) : Type 1 where
  T : Type
  fT : Fintype T
  dT : DecidableEq T
  lay : ResLayoutG T Ev w
  c : Circ (((Lz ⊕ (Lx ⊕ Ly)) ⊕ X) ⊕ T)
  tr : Transfers c (lay.resEmb (callLabP Lz Lx Ly X) F) (cleanEmb ((Lz ⊕ (Lx ⊕ Ly)) ⊕ X) T)
    (selOpG M)
  ht : (c.tcount : ℝ) ≤ tc
  hw : (Fintype.card T : ℝ) ≤ wc
  hd : Describes c sc

attribute [instance] CallCons.fT CallCons.dT

namespace Call

/-- Non-Clifford count of a coded call with `lz` undecoded caller-label wires, `lx` decoded
caller-label wires and `ly` slot-label wires. -/
noncomputable def codedTcost (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT)
    (lz lx ly : ℕ) : ℝ :=
  C.tcost lz (lx + ly) + (8 * S.qt * S.ng + (2 * S.R * S.qt + 1) * (2 * 2 ^ lz)) +
    (S.q * S.q + 2 * S.q) * ∑ t, (12 * (hT.tw t : ℝ) + (2 * hT.tw t + 1) * (2 * 2 ^ lz)) +
    2 * (2 ^ lx * 2 ^ ly + 2 ^ lz + 2 ^ ly)

/-- Width of a coded call (temporaries besides the parent resource). -/
noncomputable def codedWcost (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT)
    (lz lx ly : ℕ) : ℝ :=
  C.wcost lz (lx + ly) + ∑ e, (4 * C.width e : ℝ) +
    (6 * S.R * S.qt + 2 * S.h * (S.qt + Nat.clog 2 S.R) + S.ng + nGrp S.M S.q +
      2 ^ lx * 2 ^ ly + 2 ^ lz + 2 ^ ly + ly + (4 * (S.q * S.q + 2 * S.q) + 2) *
        ∑ t, (hT.tw t : ℝ) + 6)

/-- **Coded child call (one parent bank event → one selected child call).** For a child level
`C` with triple template `hT`, a coded spec `S` (parity side `q ≥ 1`, tile size `qt ≥ 1`, `M`
alternatives in `⌈M/q²⌉` groups, a tiling of the encoded group template, a bank and routing
data), a split parent label `Lz ⊕ Lx`, a slot label `Ly`, programs
`progs x α`, the selected alternative `alt y` and flags `adj y`, `en y`, there are temporaries
`T`, a one-event parent resource layout of width `R qt` and a circuit that transfers the parent's
selected resource `D_{F̂(progs x)}` to the clean output while applying
`Σ_{x,y} |x,y⟩⟨x,y| ⊗ execOp (sem (progs x (alt y))) (adj y) (en y)` (nonnegative,
label-independent record weights). Only `(Lx, Ly)` is decoded jointly; every correction bit is
loaded by a split load over `Lz` (`2^{|Lz|+1}` Toffolis). -/
@[irreducible] noncomputable def codedCall (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT)
    (Lz Lx Ly : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lx] [DecidableEq Lx] [Fintype Ly]
    [DecidableEq Ly]
    (progs : Bits (Lz ⊕ Lx) → Fin S.M → C.Prog) (alt : Bits Ly → Fin S.M)
    (adj en : Bits Ly → Bool) :
    CallCons Lz Lx Ly (C.W ⊕ C.Dw) Unit (fun _ => S.R * S.qt) (fun x _ => S.Fhat (progs x))
      (fun z : Bits (Lz ⊕ (Lx ⊕ Ly)) =>
          execOp (C.sem (progs (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl))
            (alt (z ∘ Sum.inr ∘ Sum.inr))))
          (adj (z ∘ Sum.inr ∘ Sum.inr)) (en (z ∘ Sum.inr ∘ Sum.inr)))
      (codedTcost C hT S (Fintype.card Lz) (Fintype.card Lx) (Fintype.card Ly))
      (codedWcost C hT S (Fintype.card Lz) (Fintype.card Lx) (Fintype.card Ly))
      (codedScost C hT S (Fintype.card Lz) (Fintype.card Lx) (Fintype.card Ly)) := by
  obtain ⟨Tc, fTc, dTc, lay, cC, hc, hcost, hwid, hd⟩ := C.consume Lz (Lx ⊕ Ly) fun x =>
    (progs (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl)) (alt (x ∘ Sum.inr ∘ Sum.inr)),
      adj (x ∘ Sum.inr ∘ Sum.inr), en (x ∘ Sum.inr ∘ Sum.inr))
  let G : CodedCall C hT :=
    { toCodedSpec := S, Lz := Lz, Lx := Lx, Ly := Ly, fLz := inferInstance,
      dLz := inferInstance, fLx := inferInstance, dLx := inferInstance,
      fLy := inferInstance, dLy := inferInstance, progs := progs, alt := alt, adj := adj,
      en := en, Tc := Tc, fTc := fTc, dTc := dTc, lay := lay }
  refine ⟨G.Tmp, inferInstance, inferInstance, G.parLay, G.circ cC, G.transfers cC hc, ?_, ?_, ?_⟩
  · have h1 := G.tcount_circ cC
    have h2 : (2 : ℕ) ^ G.nH = 2 ^ Fintype.card Lx * 2 ^ Fintype.card Ly := by
      show 2 ^ Fintype.card (Lx ⊕ Ly) = _
      rw [Fintype.card_sum, pow_add]
    rw [h2] at h1
    have hz : G.nZ = Fintype.card Lz := rfl
    have hy : Fintype.card G.Ly = Fintype.card Ly := rfl
    rw [hz, hy] at h1
    have h4 := Nat.sub_le (2 ^ Fintype.card Lx * 2 ^ Fintype.card Ly) 1
    have h5 := Nat.sub_le (2 ^ Fintype.card Lz) 1
    have h6 := Nat.sub_le (2 ^ Fintype.card Ly) 1
    have h7 : ((G.circ cC).tcount : ℝ) ≤ cC.tcount + (8 * S.qt * S.ng +
        (S.R * S.qt + S.R * S.qt + 1) * (2 * 2 ^ Fintype.card Lz)) +
        (S.q * S.q + 2 * S.q) * ∑ t, (12 * hT.tw t + (hT.tw t + hT.tw t + 1) *
          (2 * 2 ^ Fintype.card Lz)) +
        2 * ((2 ^ Fintype.card Lx * 2 ^ Fintype.card Ly) + 2 ^ Fintype.card Lz +
          2 ^ Fintype.card Ly) := by
      have h8 : (G.circ cC).tcount ≤ cC.tcount + (8 * S.qt * S.ng +
          (S.R * S.qt + S.R * S.qt + 1) * (2 * 2 ^ Fintype.card Lz)) +
          (S.q * S.q + 2 * S.q) * ∑ t, (12 * hT.tw t + (hT.tw t + hT.tw t + 1) *
            (2 * 2 ^ Fintype.card Lz)) +
          2 * ((2 ^ Fintype.card Lx * 2 ^ Fintype.card Ly) + 2 ^ Fintype.card Lz +
            2 ^ Fintype.card Ly) := by
        refine h1.trans ?_
        simp only [G, CodedCall.ng] at *
        omega
      exact_mod_cast h8
    unfold codedTcost
    rw [Fintype.card_sum] at hcost
    have e1 : ∑ t, (12 * (hT.tw t : ℝ) + ((hT.tw t : ℝ) + hT.tw t + 1) *
        (2 * 2 ^ Fintype.card Lz)) =
        ∑ t, (12 * (hT.tw t : ℝ) + (2 * hT.tw t + 1) * (2 * 2 ^ Fintype.card Lz)) :=
      Finset.sum_congr rfl (fun t _ => by ring)
    push_cast at h7
    rw [e1] at h7
    linarith
  · have h1 := G.card_tmp
    have h2 : (2 : ℕ) ^ G.nH = 2 ^ Fintype.card Lx * 2 ^ Fintype.card Ly := by
      show 2 ^ Fintype.card (Lx ⊕ Ly) = _
      rw [Fintype.card_sum, pow_add]
    rw [h2] at h1
    have h3 : (Fintype.card G.Tmp : ℝ) = Fintype.card Tc +
        ((6 * (S.R * S.qt) + 2 + 2 ^ Fintype.card Lz + 2 ^ Fintype.card Lx * 2 ^ Fintype.card Ly +
          2 ^ Fintype.card Ly + nGrp S.M S.q + 2 * (S.h * S.qt) + 2 * (S.h * Nat.clog 2 S.R) +
          S.ng) + (Fintype.card Ly + (4 * (S.q * S.q + 2 * S.q) + 2) * ∑ t, (hT.tw t : ℝ) + 4)) := by
      rw [h1]
      push_cast
      ring
    rw [h3]
    have h5 : (Fintype.card Tc : ℝ) ≤ C.wcost (Fintype.card Lz) (Fintype.card (Lx ⊕ Ly)) +
        ∑ e, (4 * C.width e : ℝ) := hwid
    rw [Fintype.card_sum] at h5
    unfold codedWcost
    nlinarith
  · have h := G.describes_circ cC hd
    unfold codedScost
    rw [Fintype.card_sum] at h
    exact h

end Call

end Graded
