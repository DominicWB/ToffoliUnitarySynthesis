import GradedSynthesis.Tower.Reroute
import GradedSynthesis.GNode.SpineD

/-!
# The tower with its consumption circuits as data

Every level of a tower description `D` has its consumption circuits as **data**, an explicit
function of the tower description (`towerCons D`):

* `Call.codedCallsD C hT S cons`: the coded child calls of a level with coded call spec `S` over a
  child level `C` whose consumption data are `cons`. The circuit of one call is `CodedCall.circ`
  of the call (the bank event of the spec, whose routing network is that of the spec's graph
  `S.rt`, then teleportation and corrections) around the child's consumption circuit
  (`codedCallsD_c`, by `rfl`). It is correct because the spec's graph passes its tests
  (`CodedSpec.hrt`, through `CodedCall.transfers`).
* **`towerCons D`**: the consumption data of the level of `D`: for the large leaf, chosen from its
  `consume` statement (the leaf has no routing graph); for a coded node level, the node consumer
  of `GNode/SpineD.lean` over the coded calls of its spec and the consumption data of the level
  below (`towerCons_node`, by `rfl`).

So the circuit of every level of `D.reroute ρ` is built from the routing graphs `ρ`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Call

open Node

/-- The coded call of a spec at one call, with the child's temporaries and layout. -/
noncomputable def codedCallOf (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT)
    (Lz Lx Ly : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lx] [DecidableEq Lx] [Fintype Ly]
    [DecidableEq Ly] (progs : Bits (Lz ⊕ Lx) → Fin S.M → C.Prog) (alt : Bits Ly → Fin S.M)
    (adj en : Bits Ly → Bool) (Tc : Type) [Fintype Tc] [DecidableEq Tc]
    (lay : ResLayoutG Tc C.Ev C.width) : CodedCall C hT :=
  { toCodedSpec := S, Lz := Lz, Lx := Lx, Ly := Ly, fLz := inferInstance,
    dLz := inferInstance, fLx := inferInstance, dLx := inferInstance,
    fLy := inferInstance, dLy := inferInstance, progs := progs, alt := alt, adj := adj,
    en := en, Tc := Tc, fTc := inferInstance, dTc := inferInstance, lay := lay }

/-- The child's target at one call. -/
def callTgt (C : LevelImpl) {M : ℕ} {Lz Lx Ly : Type} (progs : Bits (Lz ⊕ Lx) → Fin M → C.Prog)
    (alt : Bits Ly → Fin M) (adj en : Bits Ly → Bool) :
    Bits (Lz ⊕ (Lx ⊕ Ly)) → C.Prog × Bool × Bool := fun x =>
  (progs (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl)) (alt (x ∘ Sum.inr ∘ Sum.inr)),
    adj (x ∘ Sum.inr ∘ Sum.inr), en (x ∘ Sum.inr ∘ Sum.inr))

set_option maxHeartbeats 400000 in
/-- **The coded child calls as data**: the circuit of one call is `CodedCall.circ` (the bank
event with the spec's routing graph, teleportation and corrections) around the child level's
consumption circuit `cons` (the construction of `codedCall`). -/
noncomputable def codedCallsD (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT)
    (cons : ConsFam C) : CallsD (CallProvider.ofCoded C hT S) := by
  intro Lz Lx Ly _ _ _ _ _ _ progs alt adj en
  obtain ⟨Tc, fTc, dTc, lay, cC, hc, hcost, hwid, hd⟩ := cons Lz (Lx ⊕ Ly) (callTgt C progs alt adj en)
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
    show ((G.circ cC).tcount : ℝ) ≤ codedTcost C hT S (Fintype.card Lz) (Fintype.card Lx)
      (Fintype.card Ly)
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
    show (Fintype.card G.Tmp : ℝ) ≤ codedWcost C hT S (Fintype.card Lz) (Fintype.card Lx)
      (Fintype.card Ly) + ∑ _e : Unit, (4 * (S.R * S.qt : ℕ) : ℝ)
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))
    rw [h3]
    have h5 : (Fintype.card Tc : ℝ) ≤ C.wcost (Fintype.card Lz) (Fintype.card (Lx ⊕ Ly)) +
        ∑ e, (4 * C.width e : ℝ) := hwid
    rw [Fintype.card_sum] at h5
    unfold codedWcost
    nlinarith
  · have h := G.describes_circ cC hd
    show Describes (G.circ cC) (codedScost C hT S (Fintype.card Lz) (Fintype.card Lx)
      (Fintype.card Ly))
    unfold codedScost
    rw [Fintype.card_sum] at h
    exact h

/-- **The circuit of a coded call** is `CodedCall.circ` of the call around the child's
consumption circuit. -/
lemma codedCallsD_c (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT) (cons : ConsFam C)
    (Lz Lx Ly : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lx] [DecidableEq Lx] [Fintype Ly]
    [DecidableEq Ly] (progs : Bits (Lz ⊕ Lx) → Fin S.M → C.Prog) (alt : Bits Ly → Fin S.M)
    (adj en : Bits Ly → Bool) :
    (codedCallsD C hT S cons Lz Lx Ly progs alt adj en).c =
      (codedCallOf C hT S Lz Lx Ly progs alt adj en
        (cons Lz (Lx ⊕ Ly) (callTgt C progs alt adj en)).T
        (cons Lz (Lx ⊕ Ly) (callTgt C progs alt adj en)).lay).circ
        (cons Lz (Lx ⊕ Ly) (callTgt C progs alt adj en)).c := rfl

end Call

namespace Tower

open Node Call

variable (bexp m nb : ℕ) {K : ℕ} {hc jc : ℕ → ℕ}

/-- **The consumption data of the level of a tower description**: chosen for the large leaf
(no routing graph); for a coded node level, the node consumer over the coded calls of its spec
(whose circuits use the spec's routing graph) and the consumption data of the level below. -/
noncomputable def towerCons : {H T w : ℕ} → (D : TD K hc jc H T w) → ConsFam (tower bexp m nb D)
  | _, _, _, .leaf _ _ _ => ConsFam.ofLevel _
  | _, _, _, .node (H := H) D S hM =>
    gnodeConsD (tower bexp m nb D) (hc H) (jc H) (Sec2.colList (hc H)).reverse
      (CallProvider.ofCoded (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
        (S.toCoded (towerTriple bexp m nb D)))
      (codedCallsD (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
        (S.toCoded (towerTriple bexp m nb D)) (towerCons D))
      (eAltG hM) nb

/-- The consumption data of a coded node level. -/
lemma towerCons_node {H Tc wc : ℕ} (D : TD K hc jc H Tc wc) (S : SpecW Tc wc)
    (hM : S.M = Fintype.card (AltG (hc H) (jc H))) :
    towerCons bexp m nb (TD.node D S hM) =
      gnodeConsD (tower bexp m nb D) (hc H) (jc H) (Sec2.colList (hc H)).reverse
        (CallProvider.ofCoded (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
          (S.toCoded (towerTriple bexp m nb D)))
        (codedCallsD (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
          (S.toCoded (towerTriple bexp m nb D)) (towerCons bexp m nb D))
        (eAltG hM) nb := rfl

/-- **The consumption data of a rerouted coded node level**: the coded calls use the spec with
the chosen graph `ρ.2` (`SpecW.reroute`), over the consumption data of the rerouted level below.
-/
lemma towerCons_reroute_node {H Tc wc : ℕ} (D : TD K hc jc H Tc wc) (S : SpecW Tc wc)
    (hM : S.M = Fintype.card (AltG (hc H) (jc H))) (ρ : RouteChoice (TD.node D S hM)) :
    towerCons bexp m nb ((TD.node D S hM).reroute ρ) =
      gnodeConsD (tower bexp m nb (D.reroute ρ.1)) (hc H) (jc H) (Sec2.colList (hc H)).reverse
        (CallProvider.ofCoded (tower bexp m nb (D.reroute ρ.1))
          (towerTriple bexp m nb (D.reroute ρ.1)).toTriple
          ((S.reroute ρ.2).toCoded (towerTriple bexp m nb (D.reroute ρ.1))))
        (codedCallsD (tower bexp m nb (D.reroute ρ.1))
          (towerTriple bexp m nb (D.reroute ρ.1)).toTriple
          ((S.reroute ρ.2).toCoded (towerTriple bexp m nb (D.reroute ρ.1)))
          (towerCons bexp m nb (D.reroute ρ.1)))
        (eAltG hM) nb := rfl

/-- **The routing network of a rerouted coded call** is that of the chosen graph. -/
lemma reroute_toCoded_rt {Tc wc : ℕ} (S : SpecW Tc wc) (g : S.Graph) {C : LevelImpl}
    (t : TripleW C Tc wc) : ((S.reroute g).toCoded t).rt = Bank.Router.ofGraph S.rt.hh g.1 := rfl

end Tower

end Graded
