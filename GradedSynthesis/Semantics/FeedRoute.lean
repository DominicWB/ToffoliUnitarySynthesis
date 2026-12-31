import GradedSynthesis.Semantics.MaskedPort
import GradedSynthesis.GNode.Route

/-!
# The coherent forward/reverse choice of Section 7.2 with resources prepared in advance

Section 7.2 lets the resources of a sequence of selected feeds, all prepared before the
computation, be consumed in a coherent choice between the fixed order and the exchange of the
modules of mirrored slots, the gate lists `pre` and the registers staying in slot order (the
reverse module order when at most one feed is unpaired). The
events are paired: a pair `SelPair` holds two feeds of a common width `m`, in slots `i` and
`n + 1 - i` of the fixed order `pairList ps mid = firsts ++ mid ++ seconds.reverse` (`mid` holds
the unpaired feeds, the middle slot of an odd sequence). A measurement-free routing gate list
`R`, specified by its operator, acts, controlled by the label wire `lab i₀`, as the wire
permutation `τ` that exchanges the resource registers (reference and output halves) of the two
feeds of every pair and fixes every other wire (`Routeτ`). The controlled swaps
`routeGates (lab i₀) ps` (`Node.cswapL` of both halves of the two resources of every pair) are,
when the exchanged wires are distinct and off the label wire (`RouteIdxWires`), such a list for
the permutation `routeτ ps` (`listOp_routeGates`, `routeτ_spec`) and use
`2 Σ m` Toffoli gates (`cost_routeGates`).

* `selResAll_eq`: for pairwise `SelFeed.Disj` feeds (resources disjoint and off the other feeds'
  ports) with no label wire among their resource wires, the prepared resources are one diagonal
  phase times one Bell layer.
* `route_selResAll`: for a routing permutation `τ` (`Routeτ`), feeds with `SelTeleWires` that are
  pairwise `SelFeed.Disj`, and an input `E` with zero resource registers (`zeroProj`), routing the
  prepared resources on `E` gives the prepared resources of the routed
  feeds `pairList (ps.map (SelPair.route i₀)) mid`, whose slot modules on the branch
  `x i₀ = 1` are those of the partner slots.
* `RecordsAre.feedSelSeq_route`: for a routing list acting as `τ` (`Routeτ`), the feed premises
  on the fixed order (`SelTeleWires`, `SelFeed.Disj`, gate lists `pre` off the label, indicators,
  load and resource wires) and an `E` with zero resource registers (`zeroProj`) and good
  indicators (`GoodInd`) on its support, every record of the routing followed by the routed feeds
  implements the routed sequence of gate lists and modules with the same positive amplitude
  `2^{-Σ_e m_e}` as the fixed order, independent of the label and of the input-reference state.
* `RecordsAre.feedSelSeq_cswap`: the same with the routing by the controlled swaps
  `routeGates`, whose wire conditions follow from those of the feeds (`routeIdxWires`).
* Unequal widths: a feed padded by `k` extra teleported wires with identity Bell pairs
  (`SelFeed.pad`, module `padQ`) has the same module on its original wires and the identity on
  the extra ones (`selQ_pad`; for the padded feed's registers `SelFeed.selQ_pad_p`,
  `SelFeed.selQ_pad_o`), so the extra Bell pairs on `(rq, oq)` never enter a coefficient module.
* `RecordsAre.feedSelSeq_cswap_pad`: for pairs `SelUPair` of a narrow feed of width `m`, padded
  by `k` wires, and a wide feed of width `m + k`, in either slot order, with the feeds' own
  premises on the padded registers, the routed theorem holds with weight `2^{-Σ m}` over the
  padded widths, and the padded total width and the routing's Toffoli count are at most twice
  the original total width (`SelUPair.width_pairList`). In the fixed order the padded sequence
  has the original gate lists and modules (`SelUPair.selModAll_pad`). Routed
  (`SelUPair.route_pair`): where the label wire is zero each slot has its original module on its
  original register; where it is one the wide slot has the narrow module on its first `m` wires
  (`SelUPair.selQ_route_wide`) and the narrow slot has the wide module on its padded register,
  the padding wires `q` included (`SelUPair.selQ_route_narrow`).

The tower does not use this file: its routing is `Node.LCons.route` (`GNode/Route.lean`).
-/

open Matrix

namespace Graded

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}

namespace SelFeed

/-- The phase of the selected module of a feed on its output register. -/
noncomputable def θo (lab : Fin L → ι) (f : SelFeed ι L) (z : Bits ι) : ℂ :=
  sgn (zquad (f.Q (z ∘ lab)) (z ∘ f.o))

/-- The Bell-pair preparation of a feed's resource. -/
def bell (f : SelFeed ι L) : List (Gate ι) := Circ.hReg f.r ++ Circ.cxReg f.r f.o

end SelFeed

/-- The phases of all prepared resources. -/
noncomputable def selTheta (lab : Fin L → ι) (l : List (SelFeed ι L)) (z : Bits ι) : ℂ :=
  (l.map fun f => f.θo lab z).prod

/-- The Bell-pair preparations of all resources. -/
def bellAll (l : List (SelFeed ι L)) : List (Gate ι) := l.flatMap SelFeed.bell

/-- **Normal form of the prepared resources**: for pairwise `SelFeed.Disj` feeds (resources
disjoint and off the other feeds' ports) with no label wire among their resource wires, one
diagonal phase after one Bell layer. -/
lemma selResAll_eq (lab : Fin L → ι) (l : List (SelFeed ι L)) (hD : l.Pairwise SelFeed.Disj)
    (hl : ∀ f ∈ l, ∀ i, ¬f.ResW (lab i)) :
    selResAll lab l = mono id (selTheta lab l) * Circ.listOp (bellAll l) := by
  induction l with
  | nil =>
    have h1 : selTheta lab ([] : List (SelFeed ι L)) = fun _ => 1 := by
      funext z; simp [selTheta]
    simp [selResAll, bellAll, h1, mono_id_one, Circ.listOp]
  | cons f l ih =>
    obtain ⟨hDf, hDs⟩ := List.pairwise_cons.1 hD
    rw [selResAll, ih hDs fun g hg => hl g (List.mem_cons_of_mem _ hg)]
    have hind : Parity.Indep f.ResW (selTheta lab l) := by
      intro z z' hz
      unfold selTheta
      congr 1
      refine List.map_congr_left fun g hg => ?_
      have h1 : z ∘ lab = z' ∘ lab :=
        funext fun i => hz _ (hl f List.mem_cons_self i)
      have h2 : z ∘ g.o = z' ∘ g.o :=
        funext fun k => hz _ fun hf => (hDf g hg).1 _ hf (Or.inr ⟨k, rfl⟩)
      simp only [SelFeed.θo, h1, h2]
    have hc1 := Parity.mono_id_comm_listOp f.frame_prep hind
    have hfr : Circ.Frame (bellAll l) fun v => ∃ g ∈ l, g.ResW v :=
      Parity.frame_flatMap l _ _ fun g hg =>
        g.frame_prep.mono fun v hv => ⟨g, hg, hv⟩
    have hc2 := Parity.listOp_comm_of_disjoint f.frame_prep hfr
      fun v hv ⟨g, hg, hgv⟩ => (hDf g hg).1 v hv hgv
    have hth : selTheta lab (f :: l) = fun z => f.θo lab z * selTheta lab l z := by
      funext z; simp [selTheta]
    have hb : bellAll (f :: l) = f.bell ++ bellAll l := rfl
    change mono id (selTheta lab l) * Circ.listOp f.bell =
      Circ.listOp f.bell * mono id (selTheta lab l) at hc1
    change Circ.listOp f.bell * Circ.listOp (bellAll l) =
      Circ.listOp (bellAll l) * Circ.listOp f.bell at hc2
    show selQ lab f.o f.Q * Circ.listOp f.bell * _ = _
    rw [hb, Circ.listOp_append, ← hc2, hth, Matrix.mul_assoc, ← Matrix.mul_assoc (Circ.listOp f.bell),
      ← hc1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, selQ, mono_mul_mono, Matrix.mul_assoc]
    rfl

/-- Two feeds of a common width, in mirrored slots of the fixed order. -/
structure SelPair (ι : Type*) (L : ℕ) where
  /-- The common number of teleported wires. -/
  m : ℕ
  /-- The gates before the first feed. -/
  pre₁ : List (Gate ι)
  /-- The gates before the second feed. -/
  pre₂ : List (Gate ι)
  /-- The register of the first feed. -/
  p₁ : Fin m → ι
  /-- The reference half of the first resource. -/
  r₁ : Fin m → ι
  /-- The output half of the first resource. -/
  o₁ : Fin m → ι
  /-- The register of the second feed. -/
  p₂ : Fin m → ι
  /-- The reference half of the second resource. -/
  r₂ : Fin m → ι
  /-- The output half of the second resource. -/
  o₂ : Fin m → ι
  /-- The module of the first feed. -/
  Q₁ : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)
  /-- The module of the second feed. -/
  Q₂ : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)

namespace SelPair

/-- The first feed of a pair. -/
def fst (P : SelPair ι L) : SelFeed ι L := ⟨P.pre₁, P.m, P.p₁, P.r₁, P.o₁, P.Q₁⟩

/-- The second feed of a pair. -/
def snd (P : SelPair ι L) : SelFeed ι L := ⟨P.pre₂, P.m, P.p₂, P.r₂, P.o₂, P.Q₂⟩

/-- The routed pair: on the branch `x i₀ = 1` each slot carries the partner's module. -/
def route (i₀ : Fin L) (P : SelPair ι L) : SelPair ι L :=
  { P with
    Q₁ := fun x => if x i₀ then P.Q₂ x else P.Q₁ x
    Q₂ := fun x => if x i₀ then P.Q₁ x else P.Q₂ x }

end SelPair

/-- The fixed order: the first feeds of the pairs, the unpaired feeds, then the second feeds in
reverse, so that the two feeds of a pair sit in mirrored slots. -/
def pairList (ps : List (SelPair ι L)) (mid : List (SelFeed ι L)) : List (SelFeed ι L) :=
  ps.map SelPair.fst ++ mid ++ (ps.map SelPair.snd).reverse

/-- The resource wires of the pairs. -/
def PairResW (ps : List (SelPair ι L)) (v : ι) : Prop :=
  ∃ P ∈ ps, P.fst.ResW v ∨ P.snd.ResW v

/-- The routing permutation `τ` of the wires: it exchanges the resource registers of the two
feeds of every pair and fixes every other wire. -/
structure Routeτ (ps : List (SelPair ι L)) (τ : ι → ι) : Prop where
  invol : Function.Involutive τ
  r₁ : ∀ P ∈ ps, τ ∘ P.r₁ = P.r₂
  o₁ : ∀ P ∈ ps, τ ∘ P.o₁ = P.o₂
  fix : ∀ v, ¬PairResW ps v → τ v = v

/-- The label-controlled routing map of basis states. -/
def routeFn (d : ι) (τ : ι → ι) (z : Bits ι) : Bits ι := if z d then z ∘ τ else z

omit [Fintype ι] [DecidableEq ι] in
lemma SelFeed.Disj.symm {f g : SelFeed ι L} (h : f.Disj g) : g.Disj f :=
  ⟨fun v hg hf => h.1 v hf hg, h.2.2, h.2.1⟩

/-- A feed with its module forgotten: the data every wire condition reads. -/
def SelFeed.w (f : SelFeed ι L) : SelFeed ι L := { f with Q := fun _ => 0 }

omit [Fintype ι] [DecidableEq ι] in
lemma pairList_route_w (i₀ : Fin L) (ps : List (SelPair ι L)) (mid : List (SelFeed ι L)) :
    (pairList (ps.map (SelPair.route i₀)) mid).map SelFeed.w = (pairList ps mid).map SelFeed.w := by
  simp only [pairList, List.map_append, List.map_reverse, List.map_map]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma bellAll_w (l : List (SelFeed ι L)) : bellAll (l.map SelFeed.w) = bellAll l := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    show (SelFeed.w f).bell ++ bellAll (l.map SelFeed.w) = f.bell ++ bellAll l
    rw [ih]; rfl

omit [Fintype ι] [DecidableEq ι] in
lemma bellAll_route (i₀ : Fin L) (ps : List (SelPair ι L)) (mid : List (SelFeed ι L)) :
    bellAll (pairList (ps.map (SelPair.route i₀)) mid) = bellAll (pairList ps mid) := by
  rw [← bellAll_w, pairList_route_w, bellAll_w]

/-- The two feeds of a pair exchanged. -/
def SelPair.swap (P : SelPair ι L) : SelPair ι L :=
  ⟨P.m, P.pre₂, P.pre₁, P.p₂, P.r₂, P.o₂, P.p₁, P.r₁, P.o₁, P.Q₂, P.Q₁⟩

lemma listOp_bellAll_perm {l l' : List (SelFeed ι L)} (hp : l.Perm l')
    (hD : l.Pairwise SelFeed.Disj) : Circ.listOp (bellAll l) = Circ.listOp (bellAll l') := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    show Circ.listOp (x.bell ++ bellAll _) = Circ.listOp (x.bell ++ bellAll _)
    rw [Circ.listOp_append, Circ.listOp_append, ih (List.pairwise_cons.1 hD).2]
  | swap x y l =>
    show Circ.listOp (y.bell ++ (x.bell ++ bellAll l)) = Circ.listOp (x.bell ++ (y.bell ++ bellAll l))
    have hyx : y.Disj x := (List.pairwise_cons.1 hD).1 x List.mem_cons_self
    have hc := Parity.listOp_comm_of_disjoint x.frame_prep y.frame_prep
      fun v hx hy => hyx.1 v hy hx
    change Circ.listOp x.bell * Circ.listOp y.bell = Circ.listOp y.bell * Circ.listOp x.bell at hc
    simp only [Circ.listOp_append, Matrix.mul_assoc]
    change Circ.listOp (bellAll l) * (Circ.listOp x.bell * Circ.listOp y.bell) =
      Circ.listOp (bellAll l) * (Circ.listOp y.bell * Circ.listOp x.bell)
    rw [hc]
  | trans p₁ _ ih₁ ih₂ => exact (ih₁ hD).trans (ih₂ ((p₁.pairwise_iff fun h => SelFeed.Disj.symm h).1 hD))

omit [Fintype ι] [DecidableEq ι] in
lemma pairList_perm_swap (ps : List (SelPair ι L)) (mid : List (SelFeed ι L)) :
    (pairList ps mid).Perm (pairList (ps.map SelPair.swap) mid) := by
  have hf : (ps.map SelPair.swap).map SelPair.fst = ps.map SelPair.snd := by
    simp only [List.map_map]; rfl
  have hs : (ps.map SelPair.swap).map SelPair.snd = ps.map SelPair.fst := by
    simp only [List.map_map]; rfl
  unfold pairList
  rw [hf, hs]
  set A := ps.map SelPair.fst
  set C := ps.map SelPair.snd
  exact (((List.reverse_perm C).append_left _).trans List.perm_append_comm).trans
    ((List.perm_append_comm.append_left C).trans (by
      rw [← List.append_assoc]; exact ((List.reverse_perm A).append_left _).symm))

omit [Fintype ι] [DecidableEq ι] in
/-- The Bell preparation of a feed transported along a wire map. -/
lemma bell_map (τ : ι → ι) (f : SelFeed ι L) :
    f.bell.map (Gate.map τ) = Circ.hReg (τ ∘ f.r) ++ Circ.cxReg (τ ∘ f.r) (τ ∘ f.o) := by
  simp [SelFeed.bell, Circ.hReg, Circ.hLayer, Circ.cxReg, Circ.cnotOf, List.map_ofFn,
    Function.comp_def, Gate.map]

omit [Fintype ι] [DecidableEq ι] in
/-- Facts about the routing permutation. -/
lemma Routeτ.r₂ {ps : List (SelPair ι L)} {τ : ι → ι} (hτ : Routeτ ps τ) {P : SelPair ι L}
    (hP : P ∈ ps) : τ ∘ P.r₂ = P.r₁ := by
  rw [← hτ.r₁ P hP]; funext k; exact hτ.invol _

omit [Fintype ι] [DecidableEq ι] in
lemma Routeτ.o₂ {ps : List (SelPair ι L)} {τ : ι → ι} (hτ : Routeτ ps τ) {P : SelPair ι L}
    (hP : P ∈ ps) : τ ∘ P.o₂ = P.o₁ := by
  rw [← hτ.o₁ P hP]; funext k; exact hτ.invol _

/-- For pairwise `SelFeed.Disj` feeds of the fixed order whose unpaired feeds' resource wires `τ`
fixes, the Bell layer is invariant under the routing permutation `τ`. -/
lemma bellAll_τ {ps : List (SelPair ι L)} {mid : List (SelFeed ι L)} {τ : ι → ι}
    (hτ : Routeτ ps τ) (hD : (pairList ps mid).Pairwise SelFeed.Disj)
    (hmid : ∀ f ∈ mid, τ ∘ f.r = f.r ∧ τ ∘ f.o = f.o) (u v : Bits ι) :
    Circ.listOp (bellAll (pairList ps mid)) (u ∘ τ) (v ∘ τ) =
      Circ.listOp (bellAll (pairList ps mid)) u v := by
  have hinj : Function.Injective τ := hτ.invol.injective
  have h1 := congrFun (congrFun (Circ.listOp_map hinj (bellAll (pairList ps mid))) u) v
  rw [liftOp_apply hinj, if_pos (show AgreeOff τ u v from
    fun k hk => absurd ⟨τ k, hτ.invol k⟩ hk)] at h1
  rw [← h1, listOp_bellAll_perm (pairList_perm_swap ps mid) hD]
  congr 1
  have e1 : ∀ l : List (SelFeed ι L),
      (bellAll l).map (Gate.map τ) = (l.map fun f => f.bell.map (Gate.map τ)).flatten := by
    intro l; simp only [bellAll, List.flatMap_def, List.map_flatten, List.map_map]; rfl
  have e2 : ∀ l : List (SelFeed ι L), bellAll l = (l.map SelFeed.bell).flatten := by
    intro l; simp only [bellAll, List.flatMap_def]
  rw [e1, e2]
  congr 1
  unfold pairList
  simp only [List.map_append, List.map_reverse, List.map_map]
  congr 2
  · refine List.map_congr_left fun P hP => ?_
    simp only [Function.comp_apply, bell_map]
    show Circ.hReg (τ ∘ P.r₁) ++ Circ.cxReg (τ ∘ P.r₁) (τ ∘ P.o₁) = Circ.hReg P.r₂ ++ Circ.cxReg P.r₂ P.o₂
    rw [hτ.r₁ P hP, hτ.o₁ P hP]
  · refine List.map_congr_left fun f hf => ?_
    rw [bell_map, (hmid f hf).1, (hmid f hf).2]; rfl
  · refine List.map_congr_left fun P hP => ?_
    simp only [Function.comp_apply, bell_map]
    show Circ.hReg (τ ∘ P.r₂) ++ Circ.cxReg (τ ∘ P.r₂) (τ ∘ P.o₂) = Circ.hReg P.r₁ ++ Circ.cxReg P.r₁ P.o₁
    rw [hτ.r₂ hP, hτ.o₂ hP]

omit [Fintype ι] [DecidableEq ι] in
lemma selTheta_pairList (lab : Fin L → ι) (ps : List (SelPair ι L)) (mid : List (SelFeed ι L))
    (z : Bits ι) : selTheta lab (pairList ps mid) z =
      (ps.map fun P => P.fst.θo lab z * P.snd.θo lab z).prod * selTheta lab mid z := by
  simp only [selTheta, pairList, List.map_append, List.prod_append, List.map_reverse,
    List.prod_reverse, List.map_map, List.prod_map_mul, Function.comp_def]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma mem_pairList {ps : List (SelPair ι L)} {mid : List (SelFeed ι L)} {f : SelFeed ι L} :
    f ∈ pairList ps mid ↔ (∃ P ∈ ps, P.fst = f) ∨ f ∈ mid ∨ ∃ P ∈ ps, P.snd = f := by
  simp only [pairList, List.mem_append, List.mem_map, List.mem_reverse, or_assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- Wire conditions transfer from the fixed order to the routed feeds. -/
lemma mem_pairList_route {i₀ : Fin L} {ps : List (SelPair ι L)} {mid : List (SelFeed ι L)}
    {f : SelFeed ι L} (hf : f ∈ pairList (ps.map (SelPair.route i₀)) mid) :
    ∃ g ∈ pairList ps mid, g.w = f.w := by
  have h : f.w ∈ (pairList ps mid).map SelFeed.w := by
    rw [← pairList_route_w i₀]; exact List.mem_map_of_mem hf
  simpa using h

/-- **Routing the prepared resources.** For feeds with the wire conditions `SelTeleWires` that are
pairwise `SelFeed.Disj` (resources disjoint and off the other feeds' ports), on an
input-reference state `E` with zero resource registers (`zeroProj`), controlled by the label wire
`lab i₀`, exchange the
resource registers of the two feeds of every pair (`τ`): the prepared resources of the fixed
order become the prepared resources of the routed feeds. -/
lemma route_selResAll {lab : Fin L → ι} {e : Bits (Fin L) → ι} {t : ι} (i₀ : Fin L)
    (ps : List (SelPair ι L)) (mid : List (SelFeed ι L)) {τ : ι → ι} (hτ : Routeτ ps τ)
    (hW : ∀ f ∈ pairList ps mid, SelTeleWires f.p f.r f.o lab e t)
    (hD : (pairList ps mid).Pairwise SelFeed.Disj)
    {K : Type*} [Fintype K] [DecidableEq K] {E : Matrix (Bits ι) K ℂ}
    (hE : ∀ f ∈ pairList ps mid, zeroProj f.r f.o * E = E) :
    mono (routeFn (lab i₀) τ) (fun _ => 1) * (selResAll lab (pairList ps mid) * E) =
      selResAll lab (pairList (ps.map (SelPair.route i₀)) mid) * E := by
  set l := pairList ps mid with hl
  set l' := pairList (ps.map (SelPair.route i₀)) mid with hl'
  set d := lab i₀ with hd
  -- wire facts
  have hlabR : ∀ f ∈ l, ∀ i, ¬f.ResW (lab i) := fun f hf i =>
    SelFeed.not_resW ((hW f hf).hlr i) ((hW f hf).hlo i)
  have hfst : ∀ P ∈ ps, P.fst ∈ l := fun P hP => mem_pairList.2 (Or.inl ⟨P, hP, rfl⟩)
  have hsnd : ∀ P ∈ ps, P.snd ∈ l := fun P hP => mem_pairList.2 (Or.inr (Or.inr ⟨P, hP, rfl⟩))
  have hτlab : ∀ i, τ (lab i) = lab i := fun i => hτ.fix _ fun ⟨P, hP, h⟩ =>
    h.elim (hlabR _ (hfst P hP) i) (hlabR _ (hsnd P hP) i)
  have hmidfix : ∀ f ∈ mid, ∀ v, f.ResW v → ¬PairResW ps v := by
    intro f hf v hv ⟨P, hP, h⟩
    have hD2 := hD
    rw [hl, pairList, List.pairwise_append, List.pairwise_append] at hD2
    obtain ⟨⟨-, -, h1⟩, -, h2⟩ := hD2
    rcases h with h | h
    · exact (h1 P.fst (List.mem_map_of_mem hP) f hf).1 v h hv
    · exact (h2 f (List.mem_append_right _ hf) P.snd
        (List.mem_reverse.2 (List.mem_map_of_mem hP))).1 v hv h
  have hmid : ∀ f ∈ mid, τ ∘ f.r = f.r ∧ τ ∘ f.o = f.o := fun f hf =>
    ⟨funext fun k => hτ.fix _ (hmidfix f hf _ (Or.inl ⟨k, rfl⟩)),
      funext fun k => hτ.fix _ (hmidfix f hf _ (Or.inr ⟨k, rfl⟩))⟩
  have hD' : l'.Pairwise SelFeed.Disj := by
    have h : ((l.map SelFeed.w)).Pairwise SelFeed.Disj := List.pairwise_map.2 hD
    rw [hl, ← pairList_route_w i₀] at h
    exact (List.pairwise_map (f := SelFeed.w)).1 h
  have hlabR' : ∀ f ∈ l', ∀ i, ¬f.ResW (lab i) := by
    intro f hf i
    obtain ⟨g, hg, hgw⟩ := mem_pairList_route hf
    have h : ¬(SelFeed.w g).ResW (lab i) := hlabR g hg i
    rw [hgw] at h
    exact h
  -- the routing map
  have hσ : ∀ z, routeFn d τ (routeFn d τ z) = z := by
    intro z
    unfold routeFn
    by_cases hz : z d
    · rw [if_pos hz, if_pos (show (z ∘ τ) d = true by
        simp only [Function.comp_apply, hd, hτlab]; exact hz)]
      funext v; simp [hτ.invol v]
    · rw [if_neg hz, if_neg hz]
  -- (1) the selected phases
  have hθ : ∀ z, selTheta lab l (routeFn d τ z) = selTheta lab l' z := by
    intro z
    rw [hl, hl', selTheta_pairList, selTheta_pairList, List.map_map]
    unfold routeFn
    by_cases hz : z d
    · rw [if_pos hz]
      have hlab : (z ∘ τ) ∘ lab = z ∘ lab := funext fun i => by simp [hτlab]
      have hx : z (lab i₀) = true := hz
      congr 1
      · congr 1
        refine List.map_congr_left fun P hP => ?_
        have ho1 : (z ∘ τ) ∘ P.o₁ = z ∘ P.o₂ := by rw [Function.comp_assoc, hτ.o₁ P hP]
        have ho2 : (z ∘ τ) ∘ P.o₂ = z ∘ P.o₁ := by rw [Function.comp_assoc, hτ.o₂ hP]
        simp only [Function.comp_apply, SelFeed.θo, SelPair.route, SelPair.fst, SelPair.snd,
          hlab, ho1, ho2, hx, if_true]
        ring
      · unfold selTheta
        congr 1
        refine List.map_congr_left fun f hf => ?_
        have ho : (z ∘ τ) ∘ f.o = z ∘ f.o := by rw [Function.comp_assoc, (hmid f hf).2]
        simp only [SelFeed.θo, hlab, ho]
    · rw [if_neg hz]
      have hx : z (lab i₀) = false := by simpa using hz
      congr 2
      refine List.map_congr_left fun P _ => ?_
      simp only [Function.comp_apply, SelFeed.θo, SelPair.route, SelPair.fst, SelPair.snd, hx,
        Bool.false_eq_true, if_false]
  have h1 : (mono (routeFn d τ) (fun _ => 1) : Op ι) * mono id (selTheta lab l) =
      mono id (selTheta lab l') * mono (routeFn d τ) (fun _ => 1) := by
    rw [mono_mul_mono, mono_mul_mono]
    apply mono_congr
    · intro z
      simp only [one_mul, mul_one]
      rw [← hθ, hσ]
    · intro z _; rfl
  -- (2) the Bell layer commutes with the routing
  set B := Circ.listOp (bellAll l) with hB
  have hsupp : ∀ z z', B z z' ≠ 0 → z d = z' d := by
    intro z z' hz
    have hfr : Circ.Frame (bellAll l) fun v => ∃ g ∈ l, g.ResW v :=
      Parity.frame_flatMap l _ _ fun g hg => g.frame_prep.mono fun v hv => ⟨g, hg, hv⟩
    have := Parity.supp_listOp_mul hfr (P := fun y => y d = z' d)
      (fun y y' hy => by
        simp only
        rw [hy d fun ⟨g, hg, hgv⟩ => hlabR g hg i₀ hgv])
      (Y := mono id fun k => if k d = z' d then 1 else 0) (fun y k hy => by
        rw [mono_apply] at hy
        by_cases h : y = k
        · subst h
          by_contra h'
          exact hy (by simp [h'])
        · exact absurd (by simp [h]) hy) z z'
    apply this
    rwa [mul_mono_apply, if_pos rfl, mul_one]
  have h2 : (mono (routeFn d τ) (fun _ => 1) : Op ι) * B = B * mono (routeFn d τ) (fun _ => 1) := by
    ext z z'
    have hm := equiv_mono_mul_apply (⟨routeFn d τ, routeFn d τ, hσ, hσ⟩ : Bits ι ≃ Bits ι)
      (fun _ => 1) B z z'
    simp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, one_mul] at hm
    rw [hm, mul_mono_apply, mul_one]
    have hτd : ∀ y : Bits ι, (y ∘ τ) d = y d := fun y => by
      simp only [Function.comp_apply, hd, hτlab]
    have hzero : ∀ y y', y d ≠ y' d → B y y' = 0 := fun y y' h =>
      by_contra fun h' => h (hsupp y y' h')
    unfold routeFn
    by_cases hz : z d <;> by_cases hz' : z' d
    · rw [if_pos hz, if_pos hz']
      have := bellAll_τ hτ hD hmid z (z' ∘ τ)
      rw [show (z' ∘ τ) ∘ τ = z' from funext fun v => by simp [hτ.invol v]] at this
      exact this
    · rw [if_pos hz, if_neg hz', hzero (z ∘ τ) z' (by rw [hτd, hz]; simpa using hz'),
        hzero z z' (by rw [hz]; simpa using hz')]
    · rw [if_neg hz, if_pos hz', hzero z (z' ∘ τ) (by rw [hτd, hz']; simpa using hz),
        hzero z z' (by rw [hz']; simpa using hz)]
    · rw [if_neg hz, if_neg hz']
  -- (3) the clean input is invariant
  have hzr : ∀ f ∈ l, ∀ y k, E y k ≠ 0 → y ∘ f.r = bzero ∧ y ∘ f.o = bzero := by
    intro f hf y k hy
    have h := congrFun (congrFun (hE f hf) y) k
    have hm := equiv_mono_mul_apply (Equiv.refl (Bits ι))
      (fun z => if z ∘ f.r = bzero ∧ z ∘ f.o = bzero then (1 : ℂ) else 0) E y k
    simp only [Equiv.coe_refl, Equiv.refl_symm, Equiv.refl_apply] at hm
    rw [zeroProj, hm] at h
    by_contra hc
    rw [if_neg hc, zero_mul] at h
    exact hy h.symm
  have hfix : ∀ y k, E y k ≠ 0 → y ∘ τ = y := by
    intro y k hy
    funext v
    simp only [Function.comp_apply]
    by_cases hv : PairResW ps v
    · obtain ⟨P, hP, h | h⟩ := hv
      · have h0 := hzr _ (hfst P hP) y k hy
        have h1 := hzr _ (hsnd P hP) y k hy
        rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [show τ (P.fst.r j) = P.r₂ j from congrFun (hτ.r₁ P hP) j]
          exact (congrFun h1.1 j).trans (congrFun h0.1 j).symm
        · rw [show τ (P.fst.o j) = P.o₂ j from congrFun (hτ.o₁ P hP) j]
          exact (congrFun h1.2 j).trans (congrFun h0.2 j).symm
      · have h0 := hzr _ (hfst P hP) y k hy
        have h1 := hzr _ (hsnd P hP) y k hy
        rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [show τ (P.snd.r j) = P.r₁ j from congrFun (hτ.r₂ hP) j]
          exact (congrFun h0.1 j).trans (congrFun h1.1 j).symm
        · rw [show τ (P.snd.o j) = P.o₁ j from congrFun (hτ.o₂ hP) j]
          exact (congrFun h0.2 j).trans (congrFun h1.2 j).symm
    · rw [hτ.fix v hv]
  have h3 : (mono (routeFn d τ) (fun _ => 1) : Op ι) * E = E := by
    ext z k
    have hm := equiv_mono_mul_apply (⟨routeFn d τ, routeFn d τ, hσ, hσ⟩ : Bits ι ≃ Bits ι)
      (fun _ => 1) E z k
    simp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, one_mul] at hm
    rw [hm]
    unfold routeFn
    split_ifs
    · by_cases h0 : E z k = 0
      · by_contra hne
        rw [h0] at hne
        have := hfix _ k hne
        rw [show (z ∘ τ) ∘ τ = z from funext fun v => by simp [hτ.invol v]] at this
        rw [← this, h0] at hne
        exact hne rfl
      · rw [hfix z k h0]
    · rfl
  rw [selResAll_eq lab l hD hlabR, selResAll_eq lab l' hD' hlabR', hl', bellAll_route i₀ ps mid,
    ← hl, ← hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc _ (mono _ _) B, h2]
  simp only [Matrix.mul_assoc]
  rw [h3]

/-- **Section 7.2, the coherent choice between the fixed order and the exchange of the modules of
mirrored slots** (the reverse module order when at most one feed is unpaired; the gate lists
`pre` and the registers stay in slot order). Prepare the
resources of all feeds in the fixed order `pairList ps mid` before the computation
(`selResAll`); route them by a measurement-free gate list `R` that acts, controlled by the label
wire `lab i₀`, as the exchange `τ` of the resource registers of the two feeds of every pair; then
consume them in slot order with the corrections of the routed modules
(`Circ.feedList e t (pairList (ps.map (SelPair.route i₀)) mid)`), each feed possibly preceded by
a fixed measurement-free gate list, the same on every record, off the label, the indicators,
the load wire and every resource wire. For feeds with the wire conditions `SelTeleWires`,
pairwise `SelFeed.Disj` (resources disjoint and off the other feeds' ports), and an `E` with zero
resource registers (`zeroProj`) and good indicators (`GoodInd`) on its support, every record
implements the routed sequence of gate
lists and selected modules (on the branch `x i₀ = 1` the modules of mirrored slots exchanged)
with the same positive amplitude `2^{-Σ_e m_e}` as the fixed order, independent of the label
and of the input-reference state `E`. -/
theorem RecordsAre.feedSelSeq_route {lab : Fin L → ι} {e : Bits (Fin L) → ι} {t : ι}
    (i₀ : Fin L) (ps : List (SelPair ι L)) (mid : List (SelFeed ι L)) {τ : ι → ι}
    (hτ : Routeτ ps τ) (R : List (Gate ι))
    (hR : Circ.listOp R = mono (routeFn (lab i₀) τ) (fun _ => 1))
    (hW : ∀ f ∈ pairList ps mid, SelTeleWires f.p f.r f.o lab e t)
    (hD : (pairList ps mid).Pairwise SelFeed.Disj)
    (hG : ∀ f ∈ pairList ps mid, ∀ v, f.PreW v →
      (∀ i, lab i ≠ v) ∧ (∀ x, e x ≠ v) ∧ t ≠ v ∧ ∀ f' ∈ pairList ps mid, ¬f'.ResW v)
    {K : Type*} [Fintype K] [DecidableEq K]
    {E : Matrix (Bits ι) K ℂ} (hE : ∀ f ∈ pairList ps mid, zeroProj f.r f.o * E = E)
    (hgood : ∀ z k, E z k ≠ 0 → GoodInd lab e t z) :
    ∃ ε : List ℝ, RecordsAre
        ((Circ.ofList R).seq (Circ.feedList e t (pairList (ps.map (SelPair.route i₀)) mid)))
        (selResAll lab (pairList ps mid) * E)
        (selModAll lab (pairList (ps.map (SelPair.route i₀)) mid) * E) 1 ε ∧
      ∀ g ∈ ε, g = (1 / 2 : ℝ) ^ ((pairList ps mid).map SelFeed.m).sum ∧ 0 < g := by
  set l := pairList ps mid with hl
  set l' := pairList (ps.map (SelPair.route i₀)) mid with hl'
  have tr : ∀ {Pr : SelFeed ι L → Prop}, (∀ f, Pr f ↔ Pr f.w) → (∀ g ∈ l, Pr g) →
      ∀ f ∈ l', Pr f := by
    intro Pr hPr h f hf
    obtain ⟨g, hg, hgw⟩ := mem_pairList_route hf
    rw [hPr, ← hgw, ← hPr]
    exact h g hg
  have hW' : ∀ f ∈ l', SelTeleWires f.p f.r f.o lab e t := tr (fun _ => Iff.rfl) hW
  have hD' : l'.Pairwise SelFeed.Disj := by
    have h : ((l.map SelFeed.w)).Pairwise SelFeed.Disj := List.pairwise_map.2 hD
    rw [hl, ← pairList_route_w i₀] at h
    exact (List.pairwise_map (f := SelFeed.w)).1 h
  have hR' : ∀ v, (∀ f' ∈ l, ¬f'.ResW v) → ∀ f' ∈ l', ¬f'.ResW v :=
    fun v h => tr (Pr := fun f => ¬f.ResW v) (fun _ => Iff.rfl) h
  have hG' : ∀ f ∈ l', ∀ v, f.PreW v →
      (∀ i, lab i ≠ v) ∧ (∀ x, e x ≠ v) ∧ t ≠ v ∧ ∀ f' ∈ l', ¬f'.ResW v := by
    intro f hf v hv
    have h := tr (Pr := fun f => f.PreW v →
      (∀ i, lab i ≠ v) ∧ (∀ x, e x ≠ v) ∧ t ≠ v ∧ ∀ f' ∈ l, ¬f'.ResW v)
      (fun _ => Iff.rfl) (fun g hg => hG g hg v) f hf hv
    exact ⟨h.1, h.2.1, h.2.2.1, hR' v h.2.2.2⟩
  have hE' : ∀ f ∈ l', zeroProj f.r f.o * E = E := tr (fun _ => Iff.rfl) hE
  obtain ⟨ε, hε, hεg⟩ := RecordsAre.feedSelSeq l' hW' hD' hG' hE' hgood
  have hm : l'.map SelFeed.m = l.map SelFeed.m := by
    have h := congrArg (List.map SelFeed.m) (pairList_route_w i₀ ps mid)
    simp only [List.map_map] at h
    exact h
  refine ⟨ε, RecordsAre.ofList_seq ?_, fun g hg => ?_⟩
  · rw [hR, route_selResAll i₀ ps mid hτ hW hD hE]
    exact hε
  · rw [← hm]
    exact hεg g hg

/-! ### Padding -/

/-- A module padded with zero rows and columns on `k` extra wires. -/
def padQ {m : ℕ} (k : ℕ) (Q : Matrix (Fin m) (Fin m) (ZMod 2)) :
    Matrix (Fin (m + k)) (Fin (m + k)) (ZMod 2) :=
  fun i j => if h : (i : ℕ) < m ∧ (j : ℕ) < m then Q ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- A feed padded by `k` extra teleported wires `q` with identity Bell pairs on `(rq, oq)`. -/
def SelFeed.pad (f : SelFeed ι L) {k : ℕ} (q rq oq : Fin k → ι) : SelFeed ι L :=
  ⟨f.pre, f.m + k, Fin.append f.p q, Fin.append f.r rq, Fin.append f.o oq,
    fun x => padQ k (f.Q x)⟩

lemma zquad_padQ {m k : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (x : Bits (Fin (m + k))) :
    zquad (padQ k Q) x = zquad Q (x ∘ Fin.castAdd k) := by
  unfold zquad Circ.zbil padQ
  simp [Fin.sum_univ_add]

omit [DecidableEq ι] in
/-- **Padding**: the padded module acts as the original module on the original wires and as the
identity on the extra wires. -/
lemma selQ_pad (lab : Fin L → ι) {m k : ℕ} (p : Fin m → ι) (q : Fin k → ι)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    selQ lab (Fin.append p q) (fun x => padQ k (Q x)) = selQ lab p Q := by
  unfold selQ
  congr 1
  funext z
  rw [zquad_padQ]
  congr 2
  funext i
  simp

omit [DecidableEq ι] in
/-- The padded feed's module on its register is the original module. -/
lemma SelFeed.selQ_pad_p (lab : Fin L → ι) (f : SelFeed ι L) {k : ℕ} (q rq oq : Fin k → ι) :
    selQ lab (f.pad q rq oq).p (f.pad q rq oq).Q = selQ lab f.p f.Q :=
  selQ_pad lab f.p q f.Q

omit [DecidableEq ι] in
/-- The padded feed's module on its output register is the original module, so its prepared
resource carries the original module, the extra Bell pairs on `(rq, oq)` entering none. -/
lemma SelFeed.selQ_pad_o (lab : Fin L → ι) (f : SelFeed ι L) {k : ℕ} (q rq oq : Fin k → ι) :
    selQ lab (f.pad q rq oq).o (f.pad q rq oq).Q = selQ lab f.o f.Q :=
  selQ_pad lab f.o oq f.Q

/-! ### Pairs of unequal widths -/

/-- A pair of feeds of possibly unequal widths in mirrored slots: a narrow feed `f` of width
`f.m`, padded by `k` extra teleported wires `q` with identity Bell pairs on `(rq, oq)`, and a
wide feed of width `f.m + k` (gates `pre'`, register `p'`, resource `(r', o')`, module `Q'`).
`narrowFirst` says whether the narrow feed sits in the first slot. -/
structure SelUPair (ι : Type*) (L : ℕ) where
  /-- The narrow feed. -/
  f : SelFeed ι L
  /-- The number of padding wires. -/
  k : ℕ
  /-- The extra teleported wires of the padded narrow feed. -/
  q : Fin k → ι
  /-- The reference halves of the identity Bell pairs of the padding. -/
  rq : Fin k → ι
  /-- The output halves of the identity Bell pairs of the padding. -/
  oq : Fin k → ι
  /-- The gates before the wide feed. -/
  pre' : List (Gate ι)
  /-- The register of the wide feed. -/
  p' : Fin (f.m + k) → ι
  /-- The reference half of the wide resource. -/
  r' : Fin (f.m + k) → ι
  /-- The output half of the wide resource. -/
  o' : Fin (f.m + k) → ι
  /-- The module of the wide feed. -/
  Q' : Bits (Fin L) → Matrix (Fin (f.m + k)) (Fin (f.m + k)) (ZMod 2)
  /-- Whether the narrow feed sits in the first slot. -/
  narrowFirst : Bool

omit [Fintype ι] [DecidableEq ι] in
/-- The total teleportation width of the fixed order: each pair counts twice. -/
lemma sum_m_pairList (ps : List (SelPair ι L)) (mid : List (SelFeed ι L)) :
    ((pairList ps mid).map SelFeed.m).sum =
      2 * (ps.map SelPair.m).sum + (mid.map SelFeed.m).sum := by
  have h1 : (ps.map SelPair.fst).map SelFeed.m = ps.map SelPair.m := by
    simp only [List.map_map]; rfl
  have h2 : (ps.map SelPair.snd).map SelFeed.m = ps.map SelPair.m := by
    simp only [List.map_map]; rfl
  simp only [pairList, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse, h1,
    h2]
  omega

namespace SelUPair

/-- The wide feed. -/
def wide (u : SelUPair ι L) : SelFeed ι L := ⟨u.pre', u.f.m + u.k, u.p', u.r', u.o', u.Q'⟩

/-- The padded narrow feed and the wide feed, narrow first. -/
def base (u : SelUPair ι L) : SelPair ι L :=
  ⟨u.f.m + u.k, u.f.pre, u.pre', Fin.append u.f.p u.q, Fin.append u.f.r u.rq,
    Fin.append u.f.o u.oq, u.p', u.r', u.o', fun x => padQ u.k (u.f.Q x), u.Q'⟩

/-- The pair of common width `f.m + k`, in the slots of the sequence. -/
def pair (u : SelUPair ι L) : SelPair ι L := if u.narrowFirst then u.base else u.base.swap

/-- The original (unpadded) feed of the first slot. -/
def fst₀ (u : SelUPair ι L) : SelFeed ι L := if u.narrowFirst then u.f else u.wide

/-- The original (unpadded) feed of the second slot. -/
def snd₀ (u : SelUPair ι L) : SelFeed ι L := if u.narrowFirst then u.wide else u.f

/-- The original sequence of feeds, in the fixed order of `pairList`. -/
def origList (us : List (SelUPair ι L)) (mid : List (SelFeed ι L)) : List (SelFeed ι L) :=
  us.map fst₀ ++ mid ++ (us.map snd₀).reverse

omit [Fintype ι] [DecidableEq ι] in
lemma pair_m (u : SelUPair ι L) : u.pair.m = u.f.m + u.k := by
  unfold pair; split <;> rfl

omit [Fintype ι] [DecidableEq ι] in
lemma m_fst₀_snd₀ (u : SelUPair ι L) : u.fst₀.m + u.snd₀.m = u.f.m + (u.f.m + u.k) := by
  unfold fst₀ snd₀; split <;> simp [wide, Nat.add_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- **Padding at most doubles the total teleportation width.** -/
lemma width_pairList (us : List (SelUPair ι L)) (mid : List (SelFeed ι L)) :
    ((pairList (us.map pair) mid).map SelFeed.m).sum ≤
      2 * ((origList us mid).map SelFeed.m).sum := by
  have h : ∀ us : List (SelUPair ι L), ((us.map pair).map SelPair.m).sum ≤
      ((us.map fst₀).map SelFeed.m).sum + ((us.map snd₀).map SelFeed.m).sum := by
    intro us
    induction us with
    | nil => simp
    | cons u us ih =>
      have h1 := m_fst₀_snd₀ u
      have h2 := pair_m u
      simp only [List.map_cons, List.sum_cons]
      omega
  have h1 := h us
  rw [sum_m_pairList]
  simp only [origList, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse]
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- The routed pair: the routed narrow-first pair, its two slots exchanged when the wide feed
comes first. -/
lemma route_pair (i₀ : Fin L) (u : SelUPair ι L) :
    u.pair.route i₀ = if u.narrowFirst then u.base.route i₀ else (u.base.route i₀).swap := by
  unfold pair; split <;> rfl

omit [DecidableEq ι] in
/-- **The narrow slot, routed**: on the branch where the label wire is zero, the narrow feed's
original module on its original register; on the branch where it is one, the wide module on the
padded register `Fin.append f.p q`. -/
lemma selQ_route_narrow (lab : Fin L → ι) (i₀ : Fin L) (u : SelUPair ι L) :
    selQ lab (u.base.route i₀).p₁ (u.base.route i₀).Q₁ =
      mono id fun z => if z (lab i₀) then sgn (zquad (u.Q' (z ∘ lab)) (z ∘ Fin.append u.f.p u.q))
        else sgn (zquad (u.f.Q (z ∘ lab)) (z ∘ u.f.p)) := by
  unfold selQ
  congr 1
  funext z
  by_cases hz : z (lab i₀) = true
  · simp only [SelPair.route, base, Function.comp_apply, hz, if_true]
  · simp only [SelPair.route, base, Function.comp_apply, hz, Bool.false_eq_true, if_false]
    rw [zquad_padQ]
    congr 2
    funext i
    simp

omit [DecidableEq ι] in
/-- **The wide slot, routed**: on the branch where the label wire is zero, the wide module on
its register `p'`; on the branch where it is one, the narrow feed's original module on the first
`f.m` wires of `p'`, the identity on the other `k`. -/
lemma selQ_route_wide (lab : Fin L → ι) (i₀ : Fin L) (u : SelUPair ι L) :
    selQ lab (u.base.route i₀).p₂ (u.base.route i₀).Q₂ =
      mono id fun z => if z (lab i₀) then sgn (zquad (u.f.Q (z ∘ lab)) (z ∘ u.p' ∘ Fin.castAdd u.k))
        else sgn (zquad (u.Q' (z ∘ lab)) (z ∘ u.p')) := by
  unfold selQ
  congr 1
  funext z
  by_cases hz : z (lab i₀) = true
  · simp only [SelPair.route, base, Function.comp_apply, hz, if_true]
    rw [zquad_padQ]
    rfl
  · simp only [SelPair.route, base, Function.comp_apply, hz, Bool.false_eq_true, if_false]

end SelUPair

/-- The sequence of a list of feeds depends only on their gate lists and selected modules. -/
lemma selModAll_congr (lab : Fin L → ι) {l₁ l₂ : List (SelFeed ι L)}
    (h : List.Forall₂ (fun f g => f.pre = g.pre ∧ selQ lab f.p f.Q = selQ lab g.p g.Q) l₁ l₂) :
    selModAll lab l₁ = selModAll lab l₂ := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [selModAll, ih, h.1, h.2]

/-- **Padding, fixed order**: the padded sequence has the original gate lists and modules. -/
lemma SelUPair.selModAll_pad (lab : Fin L → ι) (us : List (SelUPair ι L))
    (mid : List (SelFeed ι L)) :
    selModAll lab (pairList (us.map SelUPair.pair) mid) =
      selModAll lab (SelUPair.origList us mid) := by
  have hf : ∀ u : SelUPair ι L, u.pair.fst.pre = u.fst₀.pre ∧
      selQ lab u.pair.fst.p u.pair.fst.Q = selQ lab u.fst₀.p u.fst₀.Q := by
    intro u
    unfold SelUPair.pair SelUPair.fst₀
    cases u.narrowFirst
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, SelFeed.selQ_pad_p lab u.f u.q u.rq u.oq⟩
  have hs : ∀ u : SelUPair ι L, u.pair.snd.pre = u.snd₀.pre ∧
      selQ lab u.pair.snd.p u.pair.snd.Q = selQ lab u.snd₀.p u.snd₀.Q := by
    intro u
    unfold SelUPair.pair SelUPair.snd₀
    cases u.narrowFirst
    · exact ⟨rfl, SelFeed.selQ_pad_p lab u.f u.q u.rq u.oq⟩
    · exact ⟨rfl, rfl⟩
  apply selModAll_congr
  unfold pairList SelUPair.origList
  refine List.rel_append (List.rel_append ?_ (List.forall₂_same.2 fun _ _ => ⟨rfl, rfl⟩)) ?_
  · simp only [List.map_map]
    exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun u _ => hf u))
  · refine List.forall₂_reverse_iff.2 ?_
    simp only [List.map_map]
    exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun u _ => hs u))

/-! ### The routing by controlled swaps -/

section CSwapRoute

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℕ}

/-- The index of an exchanged wire pair: a pair, a half (reference or output) and a position. -/
abbrev RouteIdx (ps : List (SelPair ι L)) := Σ j : Fin ps.length, Bool × Fin (ps.get j).m

/-- The wire of the first feed of an exchanged wire pair. -/
def rIdx (ps : List (SelPair ι L)) (v : RouteIdx ps) : ι :=
  if v.2.1 then (ps.get v.1).r₁ v.2.2 else (ps.get v.1).o₁ v.2.2

/-- The wire of the second feed of an exchanged wire pair. -/
def cIdx (ps : List (SelPair ι L)) (v : RouteIdx ps) : ι :=
  if v.2.1 then (ps.get v.1).r₂ v.2.2 else (ps.get v.1).o₂ v.2.2

/-- The exchanged wire pairs: both halves of the two resources of every pair. -/
noncomputable def routePairs (ps : List (SelPair ι L)) : List (ι × ι) :=
  (Finset.univ.toList : List (RouteIdx ps)).map fun v => (rIdx ps v, cIdx ps v)

/-- **The routing gates**: controlled swaps of the exchanged wire pairs, controlled by `d`. -/
noncomputable def routeGates (d : ι) (ps : List (SelPair ι L)) : List (Gate ι) :=
  Node.cswapL d (routePairs ps)

/-- The routing gates use `2 Σ m` Toffoli gates, one for each exchanged wire pair. -/
lemma cost_routeGates (d : ι) (ps : List (SelPair ι L)) :
    ((routeGates d ps).map Gate.cost).sum = 2 * (ps.map SelPair.m).sum := by
  rw [routeGates, Node.cost_cswapL, routePairs, List.length_map, Finset.length_toList,
    Finset.card_univ, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  rw [← Finset.mul_sum]
  congr 1
  rw [← List.sum_ofFn]
  simp

/-- The induced permutation of the wires. -/
noncomputable def routeτ (ps : List (SelPair ι L)) (w : ι) : ι :=
  if h : ∃ v, rIdx ps v = w then cIdx ps h.choose
  else if h : ∃ v, cIdx ps v = w then rIdx ps h.choose else w

/-- The wire facts of the exchanged pairs. -/
structure RouteIdxWires (ps : List (SelPair ι L)) (d : ι) : Prop where
  r_inj : Function.Injective (rIdx ps)
  c_inj : Function.Injective (cIdx ps)
  rc : ∀ v v', rIdx ps v ≠ cIdx ps v'
  dr : ∀ v, d ≠ rIdx ps v
  dc : ∀ v, d ≠ cIdx ps v

omit [Fintype ι] [DecidableEq ι] in
lemma routeIdxWires {lab : Fin L → ι} {e : Bits (Fin L) → ι} {t : ι} (i₀ : Fin L)
    (ps : List (SelPair ι L)) (mid : List (SelFeed ι L))
    (hW : ∀ f ∈ pairList ps mid, SelTeleWires f.p f.r f.o lab e t)
    (hD : (pairList ps mid).Pairwise SelFeed.Disj) : RouteIdxWires ps (lab i₀) := by
  have hmem : ∀ j : Fin ps.length, ps.get j ∈ ps := fun j => List.mem_iff_get.2 ⟨j, rfl⟩
  have hWf : ∀ j : Fin ps.length, SelTeleWires (ps.get j).p₁ (ps.get j).r₁ (ps.get j).o₁ lab e t :=
    fun j => hW _ (mem_pairList.2 (Or.inl ⟨_, hmem j, rfl⟩))
  have hWs : ∀ j : Fin ps.length, SelTeleWires (ps.get j).p₂ (ps.get j).r₂ (ps.get j).o₂ lab e t :=
    fun j => hW _ (mem_pairList.2 (Or.inr (Or.inr ⟨_, hmem j, rfl⟩)))
  rw [pairList, List.pairwise_append, List.pairwise_append] at hD
  obtain ⟨⟨hA, -, -⟩, hC, hAC⟩ := hD
  have hA' : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).fst.Disj (ps.get j).fst := by
    have h := List.pairwise_iff_get.1 (List.pairwise_map.1 hA)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact h i j hl
    · exact (h j i hl).symm
  have hC' : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).snd.Disj (ps.get j).snd := by
    have h := List.pairwise_iff_get.1 (List.pairwise_map.1 (List.pairwise_reverse.1 hC))
    intro i j hij
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact (h i j hl).symm
    · exact h j i hl
  have hr : ∀ v : RouteIdx ps, (ps.get v.1).fst.ResW (rIdx ps v) := by
    rintro ⟨j, b, k⟩
    cases b
    · exact Or.inr ⟨k, rfl⟩
    · exact Or.inl ⟨k, rfl⟩
  have hc : ∀ v : RouteIdx ps, (ps.get v.1).snd.ResW (cIdx ps v) := by
    rintro ⟨j, b, k⟩
    cases b
    · exact Or.inr ⟨k, rfl⟩
    · exact Or.inl ⟨k, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j, b, k⟩ ⟨j', b', k'⟩ h
    by_cases hj : j = j'
    · subst hj
      cases b <;> cases b' <;> simp only [rIdx, Bool.false_eq_true, if_false, if_true] at h
      · rw [(hWf j).ho h]
      · exact absurd h.symm ((hWf j).hro k' k)
      · exact absurd h ((hWf j).hro k k')
      · rw [(hWf j).hr h]
    · exact absurd (hr ⟨j', b', k'⟩) ((hA' j j' hj).1 _ (h ▸ hr ⟨j, b, k⟩))
  · rintro ⟨j, b, k⟩ ⟨j', b', k'⟩ h
    by_cases hj : j = j'
    · subst hj
      cases b <;> cases b' <;> simp only [cIdx, Bool.false_eq_true, if_false, if_true] at h
      · rw [(hWs j).ho h]
      · exact absurd h.symm ((hWs j).hro k' k)
      · exact absurd h ((hWs j).hro k k')
      · rw [(hWs j).hr h]
    · exact absurd (hc ⟨j', b', k'⟩) ((hC' j j' hj).1 _ (h ▸ hc ⟨j, b, k⟩))
  · intro v v' h
    exact (hAC _ (List.mem_append_left _ (List.mem_map_of_mem (hmem v.1))) _
      (List.mem_reverse.2 (List.mem_map_of_mem (hmem v'.1)))).1 _ (hr v) (h ▸ hc v')
  · rintro ⟨j, b, k⟩
    cases b
    · exact (hWf j).hlo i₀ k
    · exact (hWf j).hlr i₀ k
  · rintro ⟨j, b, k⟩
    cases b
    · exact (hWs j).hlo i₀ k
    · exact (hWs j).hlr i₀ k

omit [Fintype ι] [DecidableEq ι] in
lemma rIdx_resW (ps : List (SelPair ι L)) (v : RouteIdx ps) :
    (ps.get v.1).fst.ResW (rIdx ps v) := by
  obtain ⟨j, b, k⟩ := v
  cases b
  · exact Or.inr ⟨k, rfl⟩
  · exact Or.inl ⟨k, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
lemma cIdx_resW (ps : List (SelPair ι L)) (v : RouteIdx ps) :
    (ps.get v.1).snd.ResW (cIdx ps v) := by
  obtain ⟨j, b, k⟩ := v
  cases b
  · exact Or.inr ⟨k, rfl⟩
  · exact Or.inl ⟨k, rfl⟩

omit [Fintype ι] in
lemma routeτ_r {ps : List (SelPair ι L)} {d : ι} (H : RouteIdxWires ps d) (v : RouteIdx ps) :
    routeτ ps (rIdx ps v) = cIdx ps v := by
  have h : ∃ v', rIdx ps v' = rIdx ps v := ⟨v, rfl⟩
  unfold routeτ
  rw [dif_pos h, H.r_inj h.choose_spec]

omit [Fintype ι] in
lemma routeτ_c {ps : List (SelPair ι L)} {d : ι} (H : RouteIdxWires ps d) (v : RouteIdx ps) :
    routeτ ps (cIdx ps v) = rIdx ps v := by
  have h : ∃ v', cIdx ps v' = cIdx ps v := ⟨v, rfl⟩
  unfold routeτ
  rw [dif_neg (fun ⟨v', hv'⟩ => H.rc v' v hv'), dif_pos h, H.c_inj h.choose_spec]

omit [Fintype ι] in
lemma routeτ_other {ps : List (SelPair ι L)} {w : ι} (hw : ∀ v, rIdx ps v ≠ w ∧ cIdx ps v ≠ w) :
    routeτ ps w = w := by
  unfold routeτ
  rw [dif_neg (fun ⟨v, hv⟩ => (hw v).1 hv), dif_neg (fun ⟨v, hv⟩ => (hw v).2 hv)]

omit [Fintype ι] in
lemma routeτ_spec {ps : List (SelPair ι L)} {d : ι} (H : RouteIdxWires ps d) :
    Routeτ ps (routeτ ps) := by
  refine ⟨fun w => ?_, fun P hP => ?_, fun P hP => ?_, fun w hw => ?_⟩
  · by_cases h1 : ∃ v, rIdx ps v = w
    · obtain ⟨v, rfl⟩ := h1
      rw [routeτ_r H, routeτ_c H]
    · by_cases h2 : ∃ v, cIdx ps v = w
      · obtain ⟨v, rfl⟩ := h2
        rw [routeτ_c H, routeτ_r H]
      · have hw : ∀ v, rIdx ps v ≠ w ∧ cIdx ps v ≠ w :=
          fun v => ⟨fun h => h1 ⟨v, h⟩, fun h => h2 ⟨v, h⟩⟩
        rw [routeτ_other hw, routeτ_other hw]
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hP
    funext k
    exact routeτ_r H ⟨j, true, k⟩
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hP
    funext k
    exact routeτ_r H ⟨j, false, k⟩
  · apply routeτ_other
    intro v
    have hmem : ps.get v.1 ∈ ps := List.mem_iff_get.2 ⟨v.1, rfl⟩
    exact ⟨fun h => hw ⟨_, hmem, Or.inl (h ▸ rIdx_resW ps v)⟩,
      fun h => hw ⟨_, hmem, Or.inr (h ▸ cIdx_resW ps v)⟩⟩

/-- **The controlled swaps realise the routing**, when the exchanged wires are distinct and off
the control `d` (`RouteIdxWires`). -/
lemma listOp_routeGates {ps : List (SelPair ι L)} {d : ι} (H : RouteIdxWires ps d) :
    Circ.listOp (routeGates d ps) = mono (routeFn d (routeτ ps)) (fun _ => 1) := by
  have hdist : ∀ p ∈ routePairs ps, p.1 ≠ p.2 ∧ d ≠ p.1 ∧ d ≠ p.2 := by
    intro p hp
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨H.rc v v, H.dr v, H.dc v⟩
  rw [routeGates, Circ.listOp_classical _ (Node.classical_cswapL _ _)]
  congr 1
  funext z
  rw [Node.listFn_cswapL d _ hdist z]
  unfold routeFn
  split_ifs
  · obtain ⟨h1, h2, h3⟩ := Node.listFn_swapL H.r_inj H.c_inj H.rc
      (Finset.univ.toList : List (RouteIdx ps)) (Finset.nodup_toList _) z
    funext w
    simp only [Function.comp_apply]
    by_cases hw1 : ∃ v, rIdx ps v = w
    · obtain ⟨v, rfl⟩ := hw1
      rw [routeτ_r H]
      exact h1 v (Finset.mem_toList.2 (Finset.mem_univ _))
    · by_cases hw2 : ∃ v, cIdx ps v = w
      · obtain ⟨v, rfl⟩ := hw2
        rw [routeτ_c H]
        exact h2 v (Finset.mem_toList.2 (Finset.mem_univ _))
      · have hw : ∀ v, rIdx ps v ≠ w ∧ cIdx ps v ≠ w :=
          fun v => ⟨fun h => hw1 ⟨v, h⟩, fun h => hw2 ⟨v, h⟩⟩
        rw [routeτ_other hw]
        exact h3 w fun v _ => hw v
  · rfl

/-- **Section 7.2, the coherent choice between the fixed order and the exchange of the modules of
mirrored slots, by controlled swaps** (the reverse module order when at most one feed is
unpaired). As `RecordsAre.feedSelSeq_route`, with the routing gate list the controlled swaps
`routeGates (lab i₀) ps` of both halves of the two resources of every pair (`2 Σ m` Toffoli
gates, `cost_routeGates`). -/
theorem RecordsAre.feedSelSeq_cswap {lab : Fin L → ι} {e : Bits (Fin L) → ι} {t : ι}
    (i₀ : Fin L) (ps : List (SelPair ι L)) (mid : List (SelFeed ι L))
    (hW : ∀ f ∈ pairList ps mid, SelTeleWires f.p f.r f.o lab e t)
    (hD : (pairList ps mid).Pairwise SelFeed.Disj)
    (hG : ∀ f ∈ pairList ps mid, ∀ v, f.PreW v →
      (∀ i, lab i ≠ v) ∧ (∀ x, e x ≠ v) ∧ t ≠ v ∧ ∀ f' ∈ pairList ps mid, ¬f'.ResW v)
    {K : Type*} [Fintype K] [DecidableEq K]
    {E : Matrix (Bits ι) K ℂ} (hE : ∀ f ∈ pairList ps mid, zeroProj f.r f.o * E = E)
    (hgood : ∀ z k, E z k ≠ 0 → GoodInd lab e t z) :
    ∃ ε : List ℝ, RecordsAre
        ((Circ.ofList (routeGates (lab i₀) ps)).seq
          (Circ.feedList e t (pairList (ps.map (SelPair.route i₀)) mid)))
        (selResAll lab (pairList ps mid) * E)
        (selModAll lab (pairList (ps.map (SelPair.route i₀)) mid) * E) 1 ε ∧
      ∀ g ∈ ε, g = (1 / 2 : ℝ) ^ ((pairList ps mid).map SelFeed.m).sum ∧ 0 < g := by
  have H := routeIdxWires i₀ ps mid hW hD
  exact RecordsAre.feedSelSeq_route i₀ ps mid (routeτ_spec H) _ (listOp_routeGates H) hW hD hG
    hE hgood

/-- **Section 7.2, the coherent choice between the fixed order and the exchange of the modules of
mirrored slots, for paired events of unequal widths** (the reverse module order when at most
one feed is unpaired). Each pair `u : SelUPair` pads its narrow feed by `k` extra teleported wires with
identity Bell pairs to the width `f.m + k` of its wide feed (`SelUPair.pair`). With the feeds'
own premises on the padded registers, the controlled swaps `routeGates (lab i₀)` followed by the
routed feeds give every record the same positive amplitude `2^{-Σ m}` (padded widths),
independent of the label and of the input-reference state (`RecordsAre.feedSelSeq_cswap`); the
routed slot modules are given by `SelUPair.route_pair`, `SelUPair.selQ_route_narrow` and
`SelUPair.selQ_route_wide` (fixed order: `SelUPair.selModAll_pad`). The padded total width and
the routing's Toffoli count are at most twice the original total width. -/
theorem RecordsAre.feedSelSeq_cswap_pad {lab : Fin L → ι} {e : Bits (Fin L) → ι} {t : ι}
    (i₀ : Fin L) (us : List (SelUPair ι L)) (mid : List (SelFeed ι L))
    (hW : ∀ f ∈ pairList (us.map SelUPair.pair) mid, SelTeleWires f.p f.r f.o lab e t)
    (hD : (pairList (us.map SelUPair.pair) mid).Pairwise SelFeed.Disj)
    (hG : ∀ f ∈ pairList (us.map SelUPair.pair) mid, ∀ v, f.PreW v →
      (∀ i, lab i ≠ v) ∧ (∀ x, e x ≠ v) ∧ t ≠ v ∧
        ∀ f' ∈ pairList (us.map SelUPair.pair) mid, ¬f'.ResW v)
    {K : Type*} [Fintype K] [DecidableEq K]
    {E : Matrix (Bits ι) K ℂ}
    (hE : ∀ f ∈ pairList (us.map SelUPair.pair) mid, zeroProj f.r f.o * E = E)
    (hgood : ∀ z k, E z k ≠ 0 → GoodInd lab e t z) :
    (∃ ε : List ℝ, RecordsAre
        ((Circ.ofList (routeGates (lab i₀) (us.map SelUPair.pair))).seq
          (Circ.feedList e t (pairList ((us.map SelUPair.pair).map (SelPair.route i₀)) mid)))
        (selResAll lab (pairList (us.map SelUPair.pair) mid) * E)
        (selModAll lab (pairList ((us.map SelUPair.pair).map (SelPair.route i₀)) mid) * E) 1 ε ∧
      ∀ g ∈ ε, g = (1 / 2 : ℝ) ^ ((pairList (us.map SelUPair.pair) mid).map SelFeed.m).sum ∧
        0 < g) ∧
    ((pairList (us.map SelUPair.pair) mid).map SelFeed.m).sum ≤
      2 * ((SelUPair.origList us mid).map SelFeed.m).sum ∧
    ((routeGates (lab i₀) (us.map SelUPair.pair)).map Gate.cost).sum ≤
      2 * ((SelUPair.origList us mid).map SelFeed.m).sum := by
  have hw := SelUPair.width_pairList us mid
  refine ⟨RecordsAre.feedSelSeq_cswap i₀ _ mid hW hD hG hE hgood, hw, ?_⟩
  rw [cost_routeGates]
  rw [sum_m_pairList] at hw
  omega

end CSwapRoute

end Graded
