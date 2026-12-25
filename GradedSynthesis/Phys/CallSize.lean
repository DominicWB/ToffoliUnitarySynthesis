import GradedSynthesis.Phys.CallGadget
import GradedSynthesis.Desc.Corr

/-!
# Description size of the coded child call

Gate-list lengths of the parent bank event (the loads and the two routing scatters of
`Bank.BatchW.pre`), of the selected triple decoder (`Parity.routeGates`, `Parity.stepCirc`,
`Parity.tripleDecoder`) and of the indicator and Bell layers of the coded call, and the
description of the whole gadget (`CodedCall.describes_circ`): the child's description plus at
most `codedSextra`, a polynomial in the bank and code parameters times `2^{|Lz|} 2^{|Lx|+|Ly|}`
(the corrections of every teleportation are binary polynomials, `Desc/Corr.lean`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

/-! ### Register layers and sequences -/

section Regs

variable {ι : Type*}

@[simp] lemma Circ.length_cxReg {m : ℕ} (c t : Fin m → ι) : (Circ.cxReg c t).length = m := by
  simp [Circ.cxReg]

@[simp] lemma Circ.length_hReg {m : ℕ} (r : Fin m → ι) : (Circ.hReg r).length = m := by
  simp [Circ.hReg, Circ.hLayer]

@[irreducible] noncomputable def Describes.seqAll_map [DecidableEq ι] {α : Type*} (l : List α) (c : α → Circ ι) (s : α → ℝ)
    (h : ∀ a ∈ l, Describes (c a) (s a)) :
    Describes (Parity.seqAll (l.map c)) (l.map s).sum := by
  induction l with
  | nil => simpa [Parity.seqAll] using (Describes.stop : Describes (Circ.stop : Circ ι) 0)
  | cons a l ih =>
    simp only [List.map_cons, Parity.seqAll, List.sum_cons]
    exact (h a (List.mem_cons_self ..)).seq (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

end Regs

/-! ### The routing scatter and the bank preparation -/

namespace Bank

lemma length_fred {ι : Type*} (c x y : ι) : (fred c x y).length = 3 := rfl

namespace Router

variable {R h q : ℕ} (rt : Router R h)

lemma length_netG : (rt.netG (q := q)).length = 3 * (rt.k * 2 ^ rt.k) := by
  unfold netG
  rw [List.length_flatMap]
  simp only [fred, List.length_cons, List.length_nil]
  rw [List.map_const', List.sum_replicate, length_net, smul_eq_mul]
  ring

lemma length_cpG (b : Fin q) : (rt.cpG b).length = h := by
  simp [cpG]

lemma length_lkT (b : Fin q) : (rt.lkT (q := q) b).length = 3 * R := by
  rw [lkT, List.length_flatMap]
  simp only [List.length_map, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, List.length_finRange, smul_eq_mul]
  ring

lemma length_planeG (b : Fin q) :
    (rt.planeG b).length = 2 * h + 6 * (rt.k * 2 ^ rt.k) + 3 * R := by
  simp only [planeG, List.length_append, List.length_reverse, List.length_map, length_cpG,
    length_netG, length_lkT]
  ring

lemma length_route : (rt.route (q := q)).length = q * (2 * h + 6 * (rt.k * 2 ^ rt.k) + 3 * R) := by
  rw [route, List.length_flatMap]
  simp only [length_planeG]
  rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]

end Router

namespace BatchW

variable {H : ℕ} {w : Fin H → ℕ} {M R q h K : ℕ} (τ : Fin h ≃ TileIdx w q)
  (m : Fin M → Fin h → Fin R × Fin R) (rt : Router R h)

/-- The number of controls of a CNOT fan-in target (at most). -/
def nCtl {ng : ℕ} : BatchW H w M R q h K ng → ℕ
  | tA _ _ => 1
  | tB _ _ => 1
  | anc _ => M
  | _ => 0

/-- The fan-in targets with controls. -/
def ctlEmb {ng : ℕ} : ((Fin h × Fin q) ⊕ (Fin h × Fin q)) ⊕ Fin ng → BatchW H w M R q h K ng
  | .inl (.inl p) => tA p.1 p.2
  | .inl (.inr p) => tB p.1 p.2
  | .inr g => anc g

lemma ctlEmb_injective {ng : ℕ} :
    Function.Injective (ctlEmb (H := H) (w := w) (M := M) (R := R) (q := q) (h := h) (K := K)
      (ng := ng)) := by
  rintro ((⟨a, b⟩ | ⟨a, b⟩) | a) ((⟨c, d⟩ | ⟨c, d⟩) | c) hab <;> simp_all [ctlEmb]

lemma sum_nCtl {ng : ℕ} :
    ∑ v : BatchW H w M R q h K ng, nCtl v = 2 * (h * q) + ng * M := by
  rw [← Fintype.sum_of_injective ctlEmb ctlEmb_injective (fun a => nCtl (ctlEmb a)) nCtl
    (fun v hv => ?_) (fun _ => rfl)]
  · simp only [Fintype.sum_sum_type, ctlEmb, nCtl, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one]
    ring
  · cases v with
    | tA t i => exact absurd ⟨.inl (.inl (t, i)), rfl⟩ hv
    | tB t i => exact absurd ⟨.inl (.inr (t, i)), rfl⟩ hv
    | anc g => exact absurd ⟨.inr g, rfl⟩ hv
    | _ => rfl

lemma length_ctrls_le (v : BatchW H w M R q h K (ancN rt.k R)) :
    (ctrls τ m rt v).length ≤ nCtl v := by
  cases v with
  | tA t i =>
    show (srcA τ t i).length ≤ 1
    unfold srcA; split_ifs <;> simp
  | tB t j =>
    show (srcB τ t j).length ≤ 1
    unfold srcB; split_ifs <;> simp
  | anc g =>
    show (srcAnc m rt g).length ≤ M
    unfold srcAnc
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (List.length_finRange).le
  | _ => exact Nat.zero_le _

lemma length_loads_le : (loads (K := K) τ m rt).length ≤ 2 * (h * q) + ancN rt.k R * M := by
  unfold loads Circ.xorInto
  rw [List.length_flatMap]
  simp only [List.length_map]
  rw [Finset.sum_map_toList, ← sum_nCtl (H := H) (w := w) (M := M) (R := R) (q := q) (h := h)
    (K := K) (ng := ancN rt.k R)]
  exact Finset.sum_le_sum fun v _ => length_ctrls_le τ m rt v

/-- **The length of the bank preparation.** -/
lemma length_pre_le : (pre (K := K) τ m rt).length ≤
    2 * (h * q) + ancN rt.k R * M + 2 * (q * (2 * h + 6 * (rt.k * 2 ^ rt.k) + 3 * R)) := by
  unfold pre
  simp only [List.length_append, List.length_map, Router.length_route]
  have := length_loads_le (K := K) τ m rt
  omega

/-- `6 k 2^k + 3 R ≤ 3 · ancN k R`. -/
lemma route_le_ancN (k R : ℕ) : 6 * (k * 2 ^ k) + 3 * R ≤ 3 * ancN k R := by
  unfold ancN; nlinarith [Nat.one_le_two_pow (n := k)]

/-- **One parent bank event is described**: two preparations and one teleportation with
split-loaded corrections. -/
@[irreducible] noncomputable def describes_bankCirc {ι : Type*} [Fintype ι] [DecidableEq ι] (f : BatchW H w M R q h K
    (ancN rt.k R) → ι) {Lz Lh : ℕ} (r o : Fin (R * q + R * q) → ι) (ez : Bits (Fin Lz) → ι)
    (eh : Bits (Fin Lh) → ι) (s t : ι)
    (G : Bits (Fin (Lz + Lh)) → Fin M → (e : Fin H) → Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    Describes (bankCirc τ m rt f r o ez eh s t G)
      (2 * (2 * (h * q) + ancN rt.k R * M + 2 * (q * (2 * h + 3 * ancN rt.k R))) +
        (3 * (2 * (R * q)) + 16 * (2 * (R * q) + 1) ^ 3 * 2 ^ Lz * 2 ^ Lh)) := by
  unfold bankCirc
  have h1 := Describes.teleport_selCorrS (bankReg f) r o ez eh s t
    (fun u => Parity.blockQ (Fhat τ m (G u)))
  refine ((Describes.ofList _).seq (h1.seq (Describes.ofList _))).mono ?_
  simp only [List.length_map, List.length_reverse]
  have hp := length_pre_le (K := K) τ m rt
  have hr := route_le_ancN rt.k R
  have hp' : ((pre (K := K) τ m rt).length : ℝ) ≤
      2 * (h * q) + ancN rt.k R * M + 2 * (q * (2 * h + 3 * ancN rt.k R)) := by
    have : (pre (K := K) τ m rt).length ≤
        2 * (h * q) + ancN rt.k R * M + 2 * (q * (2 * h + 3 * ancN rt.k R)) := by
      refine hp.trans ?_
      have := Nat.mul_le_mul_left q hr
      nlinarith
    exact_mod_cast this
  have e1 : ((R * q + R * q : ℕ) : ℝ) = 2 * (R * q) := by push_cast; ring
  rw [e1]
  linarith

end BatchW

end Bank

/-! ### The selected triple decoder -/

namespace Parity

variable {Lz Lh Ls q H : ℕ} {w : Fin H → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (f : PW Lz Lh Ls q H w → ι)

lemma length_ccxReg {m : ℕ} (ctl : ι) (src tgt : Fin m → ι) : (ccxReg ctl src tgt).length = m := by
  simp [ccxReg]

lemma length_flagLoad_le (sel : Bits (Fin Ls) → Fin q × Fin q) (k : Enc q) (d : Fin 3) :
    (flagLoad f sel k d).length ≤ 2 ^ Ls :=
  Circ.length_parityLoad_le _ _ _

lemma length_routeGates_le (sel : Bits (Fin Ls) → Fin q × Fin q) (c : Fin H) (k : Enc q) :
    (routeGates f sel c k).length ≤ 3 * 2 ^ Ls + 6 * w c := by
  simp only [routeGates, List.length_append, length_ccxReg]
  have := length_flagLoad_le f sel k 0
  have := length_flagLoad_le f sel k 1
  have := length_flagLoad_le f sel k 2
  omega

/-- The description size of one decoder step. -/
noncomputable def stepSz (Lz Lh Ls : ℕ) (wc : ℕ) : ℝ :=
  6 * 2 ^ Ls + 18 * (wc : ℝ) + 16 * (2 * wc + 1) ^ 3 * 2 ^ Lz * 2 ^ Lh

@[irreducible] noncomputable def describes_stepCirc (F : TData (Lz + Lh) q H w) (sel : Bits (Fin Ls) → Fin q × Fin q)
    (c : Fin H) (k : Enc q) : Describes (stepCirc f F sel c k) (stepSz Lz Lh Ls (w c)) := by
  unfold stepCirc
  have h1 := Describes.teleport_selCorrS (feedR f c) (rRef f c k) (rOut f c k) (indZ f)
    (indX f) (scW f) (ldW f) (encQ F c k)
  refine ((Describes.ofList _).seq (h1.seq (Describes.ofList _))).mono ?_
  simp only [List.length_reverse]
  have hl : ((routeGates f sel c k).length : ℝ) ≤ 3 * 2 ^ Ls + 6 * w c := by
    exact_mod_cast length_routeGates_le f sel c k
  have e1 : ((w c + w c : ℕ) : ℝ) = 2 * w c := by push_cast; ring
  rw [e1]
  unfold stepSz
  linarith

lemma card_Enc (q : ℕ) : Fintype.card (Enc q) = q * q + 2 * q := by
  simp only [Enc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- **The selected triple decoder is described.** -/
@[irreducible] noncomputable def describes_tripleDecoder (F : TData (Lz + Lh) q H w) (sel : Bits (Fin Ls) → Fin q × Fin q) :
    Describes (tripleDecoder f F sel) ((q * q + 2 * q) * ∑ c, stepSz Lz Lh Ls (w c)) := by
  unfold tripleDecoder runCirc
  refine (Describes.seqAll_map (resList q H) (fun p => stepCirc f F sel p.1 p.2)
    (fun p => stepSz Lz Lh Ls (w p.1)) (fun p _ => describes_stepCirc f F sel p.1 p.2)).mono
    (le_of_eq ?_)
  rw [sum_resList]
  simp only [Finset.sum_const, Finset.card_univ, card_Enc, nsmul_eq_mul, Finset.mul_sum]
  push_cast
  ring_nf

/-- Bell pairs of encoded resources. -/
lemma length_bellL (l : List (Fin H × Enc q)) :
    (bellL f l).length = (l.map fun p => 4 * w p.1).sum := by
  unfold bellL
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [encBell, bellPair, List.length_append, Circ.length_hReg, Circ.length_cxReg]
  ring

end Parity

/-! ### Bell layers of a resource layout -/

lemma ResLayoutG.length_bellGates {P T Ev : Type*} [Fintype P] [DecidableEq P] [Fintype T]
    [DecidableEq T] [Fintype Ev] {w : Ev → ℕ} (lay : ResLayoutG T Ev w) :
    (lay.bellGates (P := P)).length = ∑ e, 4 * w e := by
  unfold ResLayoutG.bellGates
  rw [List.length_flatMap]
  simp only [List.length_append, Circ.length_hReg, Circ.length_cxReg]
  rw [Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun e _ => by ring

/-! ### The coded call -/

namespace Call

/-- **The description size of a coded call besides the child's consumption**: the indicator
layers (twice), the child's and the encoded Bell pairs, the parent bank event and the triple
decoder. -/
noncomputable def codedSextra (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT)
    (lz lx ly : ℕ) : ℝ :=
  2 * (ly + 2 * (2 ^ lx * 2 ^ ly) + 2 * 2 ^ lz + 2 * 2 ^ ly + nGrp S.M S.q * 2 ^ ly) +
    ∑ e, (4 * C.width e : ℝ) + (S.q * S.q + 2 * S.q) * ∑ t, (4 * (hT.tw t : ℝ)) +
    (2 * (2 * (S.h * S.qt) + S.ng * nGrp S.M S.q + 2 * (S.qt * (2 * S.h + 3 * S.ng))) +
      (3 * (2 * (S.R * S.qt)) + 16 * (2 * (S.R * S.qt) + 1) ^ 3 * 2 ^ lz * (2 ^ lx * 2 ^ ly))) +
    (S.q * S.q + 2 * S.q) * ∑ t, Parity.stepSz lz (lx + ly) ly (hT.tw t)

/-- **Description size of a coded call** with `lz` undecoded caller-label wires, `lx` decoded
caller-label wires and `ly` slot-label wires. -/
noncomputable def codedScost (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT)
    (lz lx ly : ℕ) : ℝ :=
  C.scost lz (lx + ly) + codedSextra C hT S lz lx ly

namespace CodedCall

variable {C : LevelImpl} {hT : C.Triple} (G : CodedCall C hT)

lemma length_gInd_le : (G.gInd.length : ℝ) ≤
    Fintype.card G.Ly + 2 * 2 ^ G.nH + 2 * 2 ^ G.nZ + 2 * 2 ^ Fintype.card G.Ly +
      nGrp G.M G.q * 2 ^ Fintype.card G.Ly := by
  have hL : G.gLoad.length ≤ nGrp G.M G.q * 2 ^ Fintype.card G.Ly := by
    unfold gLoad
    rw [List.length_flatMap]
    have h := List.sum_le_card_nsmul ((List.finRange (nGrp G.M G.q)).map fun a =>
      (Circ.parityLoad G.eyR (fun s => decide (grpOf G.hq (G.alt (G.decS s)) = a))
        (G.indR a)).length) (2 ^ Fintype.card G.Ly) (by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨a, -, rfl⟩ := hx
        exact Circ.length_parityLoad_le _ _ _)
    simpa using h
  have h1 : G.gInd.length ≤ Fintype.card G.Ly + 2 * 2 ^ G.nH + 2 * 2 ^ G.nZ +
      2 * 2 ^ Fintype.card G.Ly + nGrp G.M G.q * 2 ^ Fintype.card G.Ly := by
    simp only [gInd, gCopy, gDecXY, gDecY, List.length_append, Circ.length_cxReg,
      Circ.length_decoder]
    have a1 : 2 ^ (G.nH + 1) - 1 ≤ 2 * 2 ^ G.nH := by rw [pow_succ]; omega
    have a2 : 2 ^ (G.nZ + 1) - 1 ≤ 2 * 2 ^ G.nZ := by rw [pow_succ]; omega
    have a3 : 2 ^ (Fintype.card G.Ly + 1) - 1 ≤ 2 * 2 ^ Fintype.card G.Ly := by
      rw [pow_succ]; omega
    omega
  exact_mod_cast h1

lemma length_gCons : G.gCons.length = ∑ e, 4 * C.width e := by
  unfold gCons
  rw [List.length_map, ResLayoutG.length_bellGates]

lemma length_gEnc : (G.gEnc.length : ℝ) = (G.q * G.q + 2 * G.q) * ∑ t, (4 * (hT.tw t : ℝ)) := by
  unfold gEnc
  rw [Parity.length_bellL, List.map_reverse, List.sum_reverse, Parity.sum_resList]
  simp only [Finset.sum_const, Finset.card_univ, Parity.card_Enc, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum]

/-- **The coded call is described**, given a description of the child's consumption. -/
@[irreducible] noncomputable def describes_circ (cC : Circ (G.Pers ⊕ G.Tc)) {sC : ℝ} (hd : Describes cC sC) :
    Describes (G.circ cC) (sC + codedSextra C hT G.toCodedSpec G.nZ (Fintype.card G.Lx)
      (Fintype.card G.Ly)) := by
  unfold circ
  have hB := Bank.BatchW.describes_bankCirc G.τ G.m G.rt G.fB G.rP G.oP G.tzR G.teR G.scR G.ptW
    G.bankData
  have hD := Parity.describes_tripleDecoder G.fD G.decF G.decSel
  refine ((Describes.ofList _).seq (hB.seq (hD.seq ((Describes.ofList _).seq
    (hd.map _))))).mono ?_
  have hI := G.length_gInd_le
  have hC := G.length_gCons
  have hE := G.length_gEnc
  have hZ : (G.gZero.length : ℝ) = G.gInd.length + (G.gCons.length + G.gEnc.length) := by
    simp only [gZero, List.length_append]; push_cast; ring
  have hnH : (2 : ℝ) ^ G.nH = 2 ^ Fintype.card G.Lx * 2 ^ Fintype.card G.Ly := by
    show (2 : ℝ) ^ Fintype.card (G.Lx ⊕ G.Ly) = _
    rw [Fintype.card_sum, pow_add]
  have hnH' : G.nH = Fintype.card G.Lx + Fintype.card G.Ly := Fintype.card_sum
  rw [List.length_reverse, hZ, hE, hC]
  rw [hnH] at hI
  unfold codedSextra
  rw [← hnH', hnH]
  push_cast
  have hng : (G.toCodedSpec.ng : ℝ) = (Bank.BatchW.ancN G.rt.k G.R : ℕ) := rfl
  rw [hng]
  linarith

end CodedCall

end Call

end Graded
