import GradedSynthesis.Closures.BitMachine.Language.BitWhile
import GradedSynthesis.Closures.BitMachine.Language.Codecs
import GradedSynthesis.Closures.BitMachine.Select.DfsLin
import GradedSynthesis.Closures.BitMachine.Select.ExtRead
import GradedSynthesis.Desc.Lang
import GradedSynthesis.Semantics.PhaseFeed
import GradedSynthesis.Precision.Circuit

/-!
# Compact adaptive circuit descriptions and polynomial-time correction evaluation

Provides the compact adaptive circuit description language (`FeedRule`, `CircuitDesc`),
exact cross-site measurement-history CPS semantics (`CircuitDesc.circFrom`, `CircuitDesc.circ`),
the amplification wrapper `wrapAmpDesc` matching `Amp.cAmp`, full measurement records
(`FullRecord`, `FullRecord.allActions`), injective `BitWhile.Val` codecs (`gateVal`, `gateListVal`,
`gateListsVal`, `descVal`, `outputVal`, `fullReqVal`), and one finite deterministic `BitWhile`
program `evalFullRecordProg` evaluating every measurement site's correction gate list in
polynomial bit cost.
-/

open Matrix
open Graded.BitWhile

set_option synthInstance.maxSize 1024

namespace Graded.CompileV3

/-! ## Section 1: Compact adaptive circuit descriptions and CPS semantics -/

/-- Convert a list of booleans of exact length `m` into `Bits (Fin m)`, falling back to `s`
when the list length differs from `m`. -/
def bitsOfListD (m : ℕ) (bs : List Bool) (s : Bits (Fin m)) : Bits (Fin m) :=
  if h : bs.length = m then fun i => bs[i.1]'(h.symm ▸ i.2) else s

/-- Select the effective `m`-bit measurement outcome for a feed rule: local outcome `s` when
`depSite = none`, or prior site outcome `hist[j]` when `depSite = some j` and `hist[j]` exists
with width `m` (falling back to `s` otherwise). -/
def selectOutcome {m : ℕ} (depSite : Option ℕ) (hist : List (List Bool))
    (s : Bits (Fin m)) : Bits (Fin m) :=
  match depSite with
  | none => s
  | some j =>
      match hist[j]? with
      | some bs => bitsOfListD m bs s
      | none => s

@[simp] lemma selectOutcome_none {m : ℕ} (hist : List (List Bool)) (s : Bits (Fin m)) :
    selectOutcome none hist s = s := rfl

lemma bitsOfListD_ofFn {m : ℕ} (s fallback : Bits (Fin m)) :
    bitsOfListD m (List.ofFn s) fallback = s := by
  unfold bitsOfListD
  have hlen : (List.ofFn s).length = m := List.length_ofFn
  rw [dif_pos hlen]
  funext i
  simp

/-- Compact measurement-site correction rule on an `m`-qubit resource register:
- `form cs depSite`: degree-≤2 binary polynomial conditional gates (`Desc.Lang.CGate`);
- `extCorr ... depSite`: exact external-grid table-read correction matching
  `Graded.Prop21.extCorr` (Section 7.5–7.6). -/
inductive FeedRule (ι : Type*) (m : ℕ) : Type _
  | form (cs : List (CGate ι (Fin m))) (depSite : Option ℕ)
  | extCorr (Lr Lc Lin : ℕ)
      (g : Bits (Fin Lr) × Bits (Fin Lin) → ι)
      (lab : Fin (Lr + Lc + Lin) → ι)
      (ec : Bits (Fin Lc) → ι)
      (W : Bits (Fin Lc) × Fin (m + 1) → ι)
      (acc : ι)
      (c : Fin m → ι)
      (c₀ : ι)
      (o : Fin m → ι)
      (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
      (depSite : Option ℕ)

namespace FeedRule

/-- Whether a feed rule depends only on its own local measurement outcome (`depSite = none`). -/
def NoCrossDep {ι : Type*} {m : ℕ} : FeedRule ι m → Prop
  | .form _ dep => dep = none
  | .extCorr _ _ _ _ _ _ _ _ _ _ _ _ dep => dep = none

/-- Wire renaming for a feed rule. -/
def map {ι ι' : Type*} {m : ℕ} (f : ι → ι') : FeedRule ι m → FeedRule ι' m
  | .form cs dep => .form (cs.map fun c => (c.1, c.2.map f)) dep
  | .extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep =>
      .extCorr Lr Lc Lin (f ∘ g) (f ∘ lab) (f ∘ ec) (f ∘ W) (f acc) (f ∘ c) (f c₀) (f ∘ o) Q dep

lemma noCrossDep_map {ι ι' : Type*} {m : ℕ} (f : ι → ι') (rule : FeedRule ι m) :
    (rule.map f).NoCrossDep ↔ rule.NoCrossDep := by
  cases rule <;> rfl

/-- Evaluate a feed rule given the prior measurement history `hist` and local outcome `s`. -/
def eval {ι : Type*} [DecidableEq ι] {m : ℕ} (rule : FeedRule ι m)
    (hist : List (List Bool)) (s : Bits (Fin m)) : List (Gate ι) :=
  match rule with
  | .form cs dep => selG cs (selectOutcome dep hist s)
  | .extCorr _ _ _ g lab ec W acc c c₀ o Q dep =>
      Prop21.extCorr g lab ec W acc c c₀ o Q (selectOutcome dep hist s)

lemma eval_eq_of_noCrossDep {ι : Type*} [DecidableEq ι] {m : ℕ} {rule : FeedRule ι m}
    (h : rule.NoCrossDep) (hist₁ hist₂ : List (List Bool)) (s : Bits (Fin m)) :
    rule.eval hist₁ s = rule.eval hist₂ s := by
  cases rule with
  | form cs dep =>
      cases h
      rfl
  | extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep =>
      cases h
      rfl

end FeedRule

/-! ### Wire-map commutativity lemmas for `Prop21.extCorr` -/

section MapExtCorr

variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']

private lemma map_decoder (f : ι → ι') :
    ∀ (k : ℕ) (x : Fin k → ι) (e : Bits (Fin k) → ι),
      (Circ.decoder k x e).map (Gate.map f) = Circ.decoder k (f ∘ x) (f ∘ e)
  | 0, _, _ => rfl
  | k + 1, x, e => by
      simp only [Circ.decoder, List.map_append, List.map_flatMap, map_decoder f k,
        List.map_cons, List.map_nil, Gate.map]
      rfl

private lemma map_dfsBlock (f : ι → ι') :
    ∀ (k : ℕ) {b : ℕ} (u : Fin k → ι) (y : Fin b → ι) (acc : ι)
      (B : Matrix (Fin b) (Fin k) (ZMod 2)) (rows : List (Fin b)),
      (Prop21.dfsBlock k u y acc B rows).map (Gate.map f) =
        Prop21.dfsBlock k (f ∘ u) (f ∘ y) (f acc) B rows
  | 0, _, _, _, _, _, rows => by
      simp [Prop21.dfsBlock, Gate.map]
  | k + 1, _, u, y, acc, B, rows => by
      simp only [Prop21.dfsBlock, List.map_append, List.map_cons, List.map_nil, Gate.map]
      rw [map_dfsBlock f k, map_dfsBlock f k]
      rfl

private lemma map_dfsBlocks (f : ι → ι') (s : ℕ) (hs : 1 ≤ s) {b : ℕ}
    (y : Fin b → ι) (acc : ι) :
    ∀ {a : ℕ} (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2)),
      (Prop21.dfsBlocks s hs y acc x M).map (Gate.map f) =
        Prop21.dfsBlocks s hs (f ∘ y) (f acc) (f ∘ x) M := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
      intro x M
      cases a with
      | zero => simp [Prop21.dfsBlocks]
      | succ a =>
          rw [Prop21.dfsBlocks, Prop21.dfsBlocks]
          split_ifs with hle
          · exact map_dfsBlock f (a + 1) x y acc M (List.finRange b)
          · rw [List.map_append, map_dfsBlock f s]
            congr 1
            exact ih (a + 1 - s) (by omega) _ _

private lemma map_dfsLinMap (f : ι → ι') {a b : ℕ} (x : Fin a → ι) (y : Fin b → ι)
    (acc : ι) (M : Matrix (Fin b) (Fin a) (ZMod 2)) :
    (Prop21.dfsLinMap x y acc M).map (Gate.map f) =
      Prop21.dfsLinMap (f ∘ x) (f ∘ y) (f acc) M := by
  unfold Prop21.dfsLinMap
  split_ifs
  · rfl
  · exact map_dfsBlocks f _ _ y acc x M

private lemma map_ctrlXor (f : ι → ι') {Lc K : ℕ} (ec : Bits (Fin Lc) → ι)
    (W : Bits (Fin Lc) × Fin K → ι) (dst : Fin K → ι) :
    (Prop21.ctrlXor ec W dst).map (Gate.map f) =
      Prop21.ctrlXor (f ∘ ec) (f ∘ W) (f ∘ dst) := by
  simp only [Prop21.ctrlXor, Prop21.ctrlXorTriples, List.map_map, List.map_flatMap]
  rfl

private lemma map_extReadFwd (f : ι → ι') {Lr Lc Lin K : ℕ}
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lc : Fin Lc → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin K → ι) (acc : ι)
    (tbl : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Bits (Fin K)) :
    (Prop21.extReadFwd g lc ec W acc tbl).map (Gate.map f) =
      Prop21.extReadFwd (f ∘ g) (f ∘ lc) (f ∘ ec) (f ∘ W) (f acc) tbl := by
  simp only [Prop21.extReadFwd, List.map_append, map_decoder, map_dfsLinMap]
  rfl

private lemma map_extRead (f : ι → ι') {Lr Lc Lin K : ℕ}
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lc : Fin Lc → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin K → ι) (acc : ι) (dst : Fin K → ι)
    (tbl : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Bits (Fin K)) :
    (Prop21.extRead g lc ec W acc dst tbl).map (Gate.map f) =
      Prop21.extRead (f ∘ g) (f ∘ lc) (f ∘ ec) (f ∘ W) (f acc) (f ∘ dst) tbl := by
  simp only [Prop21.extRead, List.map_append, List.map_reverse, map_extReadFwd, map_ctrlXor]

private lemma map_wordApply (f : ι → ι') {m : ℕ} (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι) :
    (Circ.wordApply c c₀ o).map (Gate.map f) = Circ.wordApply (f ∘ c) (f c₀) (f ∘ o) := by
  simp [Circ.wordApply, List.map_map, Function.comp_def, Gate.map]

private lemma map_gate_legal {f : ι → ι'} (hf : Function.Injective f) (g : Gate ι) :
    g.legal.map (Gate.map f) = (g.map f).legal := by
  cases g with
  | cz a b =>
      simp only [Gate.legal, Gate.map, hf.eq_iff]
      split_ifs <;> rfl
  | cnot c tg =>
      simp only [Gate.legal, Gate.map, hf.eq_iff]
      split_ifs <;> rfl
  | toffoli c₁ c₂ tg =>
      simp only [Gate.legal, Gate.map, hf.eq_iff]
      split_ifs <;> rfl
  | _ => rfl

private lemma map_legalList {f : ι → ι'} (hf : Function.Injective f) (gs : List (Gate ι)) :
    (Prop21.legalList gs).map (Gate.map f) = Prop21.legalList (gs.map (Gate.map f)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      simp only [Prop21.legalList, List.flatMap_cons, List.map_append, List.map_cons,
        map_gate_legal hf g]
      exact congrArg (_ ++ ·) ih

private lemma map_extCorr {f : ι → ι'} (hf : Function.Injective f) {Lr Lc Lin m : ℕ}
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin (m + 1) → ι) (acc : ι)
    (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) :
    (Prop21.extCorr g lab ec W acc c c₀ o Q s).map (Gate.map f) =
      Prop21.extCorr (f ∘ g) (f ∘ lab) (f ∘ ec) (f ∘ W) (f acc) (f ∘ c) (f c₀) (f ∘ o) Q s := by
  have hcol : Prop21.labColReg (f ∘ lab) = f ∘ Prop21.labColReg lab := rfl
  have hdst : Prop21.wordDst (f ∘ c) (f c₀) = f ∘ Prop21.wordDst c c₀ := by
    funext k; refine Fin.cases rfl (fun _ => rfl) k
  simp only [Prop21.extCorr, Prop21.extCorrLoad, List.map_append, List.map_reverse,
    map_extRead, map_legalList hf, map_wordApply, hcol, hdst]

lemma FeedRule.eval_map {f : ι → ι'} (hf : Function.Injective f) {m : ℕ}
    (rule : FeedRule ι m) (hist : List (List Bool)) (s : Bits (Fin m)) :
    (rule.map f).eval hist s = (rule.eval hist s).map (Gate.map f) := by
  cases rule with
  | form cs dep =>
      simp only [FeedRule.map, FeedRule.eval]
      exact selG_map_gate f cs _
  | extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep =>
      simp only [FeedRule.map, FeedRule.eval]
      exact (map_extCorr hf g lab ec W acc c c₀ o Q _).symm

end MapExtCorr

/-! ### `CircuitDesc`, combinators, and exact CPS semantics -/

/-- Compact straight-line description of an adaptive Clifford+Toffoli circuit. -/
inductive CircuitDesc (ι : Type*) : Type _
  | gates (l : List (Gate ι)) : CircuitDesc ι
  | feed (m : ℕ) (r o : Fin m → ι) (rule : FeedRule ι m) : CircuitDesc ι
  | tele (m : ℕ) (a r o : Fin m → ι) (cs : List (CGate ι (Fin m ⊕ Fin m))) : CircuitDesc ι
  | seq (D₁ D₂ : CircuitDesc ι) : CircuitDesc ι

namespace CircuitDesc

/-- Whether every feed rule in `D` depends only on its own local measurement outcome. -/
def NoCrossDep {ι : Type*} : CircuitDesc ι → Prop
  | .gates _ => True
  | .feed _ _ _ rule => rule.NoCrossDep
  | .tele _ _ _ _ _ => True
  | .seq D₁ D₂ => D₁.NoCrossDep ∧ D₂.NoCrossDep

/-- Wire renaming of a circuit description. -/
def map {ι ι' : Type*} (f : ι → ι') : CircuitDesc ι → CircuitDesc ι'
  | .gates l => .gates (l.map (Gate.map f))
  | .feed m r o rule => .feed m (f ∘ r) (f ∘ o) (rule.map f)
  | .tele m a r o cs => .tele m (f ∘ a) (f ∘ r) (f ∘ o) (cs.map fun c => (c.1, c.2.map f))
  | .seq D₁ D₂ => .seq (D₁.map f) (D₂.map f)

/-- Repeat a circuit description `n` times in sequence. -/
def loop {ι : Type*} (D : CircuitDesc ι) : ℕ → CircuitDesc ι
  | 0 => .gates []
  | n + 1 => .seq D (D.loop n)

/-- Number of measurement sites (`feed` and `tele` nodes) in a circuit description. -/
def numSites {ι : Type*} : CircuitDesc ι → ℕ
  | .gates _ => 0
  | .feed _ _ _ _ => 1
  | .tele _ _ _ _ _ => 1
  | .seq D₁ D₂ => D₁.numSites + D₂.numSites

/-- List of measurement-record bit widths across all sites in chronological order
(`m` bits for `feed m`, `2 * m` bits for `tele m`). -/
def siteWidths {ι : Type*} : CircuitDesc ι → List ℕ
  | .gates _ => []
  | .feed m _ _ _ => [m]
  | .tele m _ _ _ _ => [2 * m]
  | .seq D₁ D₂ => D₁.siteWidths ++ D₂.siteWidths

/-- Total number of AST nodes in a circuit description. -/
def treeSize {ι : Type*} : CircuitDesc ι → ℕ
  | .gates _ => 1
  | .feed _ _ _ _ => 1
  | .tele _ _ _ _ _ => 1
  | .seq D₁ D₂ => 1 + D₁.treeSize + D₂.treeSize

lemma length_siteWidths {ι : Type*} (D : CircuitDesc ι) :
    D.siteWidths.length = D.numSites := by
  induction D with
  | gates _ => rfl
  | feed _ _ _ _ => rfl
  | tele _ _ _ _ _ => rfl
  | seq D₁ D₂ ih₁ ih₂ => simp [siteWidths, numSites, ih₁, ih₂]

lemma numSites_le_treeSize {ι : Type*} (D : CircuitDesc ι) : D.numSites ≤ D.treeSize := by
  induction D with
  | gates _ => simp [numSites, treeSize]
  | feed _ _ _ _ => simp [numSites, treeSize]
  | tele _ _ _ _ _ => simp [numSites, treeSize]
  | seq D₁ D₂ ih₁ ih₂ => simp [numSites, treeSize]; omega

lemma treeSize_pos {ι : Type*} (D : CircuitDesc ι) : 1 ≤ D.treeSize := by
  cases D <;> simp [treeSize] <;> omega

lemma numSites_map {ι ι' : Type*} (f : ι → ι') (D : CircuitDesc ι) :
    (D.map f).numSites = D.numSites := by
  induction D with
  | gates _ => rfl
  | feed _ _ _ _ => rfl
  | tele _ _ _ _ _ => rfl
  | seq D₁ D₂ ih₁ ih₂ => simp [map, numSites, ih₁, ih₂]

lemma siteWidths_map {ι ι' : Type*} (f : ι → ι') (D : CircuitDesc ι) :
    (D.map f).siteWidths = D.siteWidths := by
  induction D with
  | gates _ => rfl
  | feed _ _ _ _ => rfl
  | tele _ _ _ _ _ => rfl
  | seq D₁ D₂ ih₁ ih₂ => simp [map, siteWidths, ih₁, ih₂]

lemma numSites_loop {ι : Type*} (D : CircuitDesc ι) :
    ∀ n, (D.loop n).numSites = n * D.numSites
  | 0 => by simp [loop, numSites]
  | n + 1 => by rw [loop, numSites, numSites_loop D n]; ring

lemma noCrossDep_map {ι ι' : Type*} (f : ι → ι') {D : CircuitDesc ι} (h : D.NoCrossDep) :
    (D.map f).NoCrossDep := by
  induction D with
  | gates _ => trivial
  | feed _ _ _ rule => exact (FeedRule.noCrossDep_map f rule).mpr h
  | tele _ _ _ _ _ => trivial
  | seq D₁ D₂ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

lemma noCrossDep_loop {ι : Type*} {D : CircuitDesc ι} (h : D.NoCrossDep) :
    ∀ n, (D.loop n).NoCrossDep
  | 0 => trivial
  | n + 1 => ⟨h, noCrossDep_loop h n⟩

/-! ### Exact CPS semantics `circFrom` and `circ` -/

private lemma circ_seq_stop {ι : Type*} (c : Circ ι) : c.seq Circ.stop = c := by
  induction c with
  | stop => rfl
  | gate g c ih => simp [Circ.seq, ih]
  | meas i c₀ c₁ ih₀ ih₁ => simp [Circ.seq, ih₀, ih₁]

private lemma circ_measRegReset_seq {ι : Type*} :
    ∀ (m : ℕ) (r : Fin m → ι) (k : Bits (Fin m) → Circ ι) (c : Circ ι),
      (Circ.measRegReset m r k).seq c = Circ.measRegReset m r fun s => (k s).seq c
  | 0, _, _, _ => rfl
  | m + 1, r, k, c => by
      simp only [Circ.measRegReset, Circ.seq]
      rw [circ_measRegReset_seq m, circ_measRegReset_seq m]

private lemma circ_bellMeasure_seq {ι : Type*} [DecidableEq ι] {m : ℕ} (a r : Fin m → ι)
    (k : Bits (Fin m) → Bits (Fin m) → Circ ι) (c : Circ ι) :
    (Circ.bellMeasure a r k).seq c = Circ.bellMeasure a r fun u v => (k u v).seq c := by
  unfold Circ.bellMeasure
  rw [Circ.seq_assoc, circ_measRegReset_seq]
  congr 2
  funext v
  exact circ_measRegReset_seq m r _ c

private lemma circ_bellMeasure_map {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] {m : ℕ}
    (f : ι → ι') (a r : Fin m → ι) (k : Bits (Fin m) → Bits (Fin m) → Circ ι) :
    (Circ.bellMeasure a r k).map f =
      Circ.bellMeasure (f ∘ a) (f ∘ r) fun u v => (k u v).map f := by
  unfold Circ.bellMeasure
  rw [Circ.map_seq, Circ.map_ofList, List.map_append, Circ.map_cxReg, Circ.map_hReg,
    Circ.map_measRegReset]
  congr 2
  funext v
  exact Circ.map_measRegReset f m r _

/-- Exact cross-site measurement-history CPS semantics of `D`, starting with prior history `hist`
and passing the extended history to continuation `k`. -/
noncomputable def circFrom {ι : Type*} [DecidableEq ι] :
    CircuitDesc ι → List (List Bool) → (List (List Bool) → Circ ι) → Circ ι
  | .gates l, hist, k => (Circ.ofList l).seq (k hist)
  | .feed m r o rule, hist, k =>
      (Circ.ofList (Circ.cxReg o r)).seq
        (Circ.measRegReset m r fun s =>
          (Circ.ofList (rule.eval hist s)).seq (k (hist ++ [List.ofFn s])))
  | .tele m a r o cs, hist, k =>
      Circ.bellMeasure a r fun u v =>
        (Circ.ofList (selG cs (teleRec u v) ++ Circ.moveReg o a)).seq
          (k (hist ++ [List.ofFn u ++ List.ofFn v]))
  | .seq D₁ D₂, hist, k =>
      D₁.circFrom hist fun hist' => D₂.circFrom hist' k

/-- Adaptive circuit semantics of a `CircuitDesc`. -/
noncomputable def circ {ι : Type*} [DecidableEq ι] (D : CircuitDesc ι) : Circ ι :=
  D.circFrom [] (fun _ => Circ.stop)

lemma circFrom_seq {ι : Type*} [DecidableEq ι] (D : CircuitDesc ι)
    (hist : List (List Bool)) (k : List (List Bool) → Circ ι) (c : Circ ι) :
    (D.circFrom hist k).seq c = D.circFrom hist fun h => (k h).seq c := by
  induction D generalizing hist k with
  | gates l =>
      simp only [circFrom, Circ.seq_assoc]
  | feed m r o rule =>
      simp only [circFrom, Circ.seq_assoc, circ_measRegReset_seq]
  | tele m a r o cs =>
      simp only [circFrom, circ_bellMeasure_seq, Circ.seq_assoc]
  | seq D₁ D₂ ih₁ ih₂ =>
      simp only [circFrom, ih₁]
      congr 1
      funext hist'
      exact ih₂ hist' k

lemma circFrom_const_of_noCrossDep {ι : Type*} [DecidableEq ι] {D : CircuitDesc ι}
    (hD : D.NoCrossDep) (hist : List (List Bool)) (c : Circ ι) :
    D.circFrom hist (fun _ => c) = D.circ.seq c := by
  induction D generalizing hist c with
  | gates l =>
      simp [circ, circFrom, circ_seq_stop]
  | feed m r o rule =>
      simp only [circ, circFrom, circ_seq_stop, Circ.seq_assoc, circ_measRegReset_seq]
      congr 2
      funext s
      rw [FeedRule.eval_eq_of_noCrossDep hD hist [] s]
  | tele m a r o cs =>
      simp [circ, circFrom, circ_seq_stop, circ_bellMeasure_seq]
  | seq D₁ D₂ ih₁ ih₂ =>
      simp only [circ, circFrom]
      have h2 : ∀ hist', D₂.circFrom hist' (fun _ => c) = D₂.circ.seq c :=
        fun hist' => ih₂ hD.2 hist' c
      have h2stop : ∀ hist', D₂.circFrom hist' (fun _ => Circ.stop) = D₂.circ := by
        intro hist'
        rw [ih₂ hD.2 hist' Circ.stop, circ_seq_stop]
      simp_rw [h2, h2stop]
      rw [ih₁ hD.1 hist (D₂.circ.seq c), ih₁ hD.1 [] D₂.circ, Circ.seq_assoc]

@[simp] lemma circ_gates {ι : Type*} [DecidableEq ι] (gs : List (Gate ι)) :
    (CircuitDesc.gates gs).circ = Circ.ofList gs := by
  simp [circ, circFrom, circ_seq_stop]

lemma circ_seq {ι : Type*} [DecidableEq ι] (D₁ D₂ : CircuitDesc ι) (h₂ : D₂.NoCrossDep) :
    (CircuitDesc.seq D₁ D₂).circ = D₁.circ.seq D₂.circ := by
  simp only [circ, circFrom]
  have hstop : ∀ hist', D₂.circFrom hist' (fun _ => Circ.stop) = D₂.circ := fun hist' => by
    rw [circFrom_const_of_noCrossDep h₂ hist' Circ.stop, circ_seq_stop]
  simp_rw [hstop]
  have h1 := circFrom_seq D₁ [] (fun _ => Circ.stop) D₂.circ
  simpa [Circ.seq] using h1.symm

lemma circ_feed {ι : Type*} [DecidableEq ι] (m : ℕ) (r o : Fin m → ι) (rule : FeedRule ι m) :
    (CircuitDesc.feed m r o rule).circ = Circ.feedWith r o (rule.eval []) := by
  simp [circ, circFrom, Circ.feedWith, circ_seq_stop]

lemma circ_feed_extCorr {ι : Type*} [DecidableEq ι] (m Lr Lc Lin : ℕ)
    (r o : Fin m → ι)
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι)
    (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι)
    (W : Bits (Fin Lc) × Fin (m + 1) → ι)
    (acc : ι) (c : Fin m → ι) (c₀ : ι) (o' : Fin m → ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    (CircuitDesc.feed m r o
      (FeedRule.extCorr Lr Lc Lin g lab ec W acc c c₀ o' Q none)).circ =
      Circ.feedWith r o (Prop21.extCorr g lab ec W acc c c₀ o' Q) := by
  rw [circ_feed]
  rfl

lemma circ_tele {ι : Type*} [DecidableEq ι] (m : ℕ) (a r o : Fin m → ι)
    (cs : List (CGate ι (Fin m ⊕ Fin m))) :
    (CircuitDesc.tele m a r o cs).circ =
      Circ.teleport a r o (fun u v => selG cs (Sum.elim u v)) := by
  simp [circ, circFrom, Circ.teleport, teleRec, circ_seq_stop]

lemma circFrom_map {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    {f : ι → ι'} (hf : Function.Injective f) (D : CircuitDesc ι)
    (hist : List (List Bool)) (k : List (List Bool) → Circ ι) :
    (D.map f).circFrom hist (fun h => (k h).map f) = (D.circFrom hist k).map f := by
  induction D generalizing hist k with
  | gates l =>
      simp [map, circFrom, Circ.map_seq, Circ.map_ofList]
  | feed m r o rule =>
      simp only [map, circFrom, Circ.map_seq, Circ.map_ofList, Circ.map_cxReg,
        Circ.map_measRegReset]
      congr 2
      funext s
      rw [FeedRule.eval_map hf]
  | tele m a r o cs =>
      simp only [map, circFrom, circ_bellMeasure_map, Circ.map_seq, Circ.map_ofList,
        List.map_append, selG_map_gate, Circ.map_moveReg]
  | seq D₁ D₂ ih₁ ih₂ =>
      simp only [map, circFrom]
      rw [← ih₁ hist (fun hist' => D₂.circFrom hist' k)]
      congr 1
      funext hist'
      exact ih₂ hist' k

lemma circ_map {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    {f : ι → ι'} (hf : Function.Injective f) (D : CircuitDesc ι) :
    (D.map f).circ = D.circ.map f := by
  simpa [circ, Circ.map] using circFrom_map hf D [] (fun _ => Circ.stop)

lemma circ_loop {ι : Type*} [DecidableEq ι] {D : CircuitDesc ι} (hD : D.NoCrossDep) :
    ∀ n, (D.loop n).circ = Amp.loop D.circ n
  | 0 => by simp [loop, Amp.loop, Circ.ofList]
  | n + 1 => by
      rw [loop, circ_seq _ _ (noCrossDep_loop hD n), circ_loop hD n, Amp.loop]

end CircuitDesc

/-! ## Section 3: `wrapAmpDesc` matching `Amp.cAmp` -/

/-- Selection wire type matching `Amp.cAmp` (`Precision/Circuit.lean`). -/
abbrev AmpSW (D : Type) (w k t : ℕ) :=
  (Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))) ⊕ Fin t

section WrapAmp

variable {D : Type} {w k t : ℕ}

/-- Persistent gate list wrapped as a `CircuitDesc` on global wires. -/
def persDesc (gs : List (Gate (Block.PB D w k))) : CircuitDesc (Amp.GW D w k t) :=
  .gates (gs.map (Gate.map Sum.inl))

/-- Description of the forward selection `Amp.cS`. -/
def cSDesc (D_sel : CircuitDesc (AmpSW D w k t)) : CircuitDesc (Amp.GW D w k t) :=
  .seq (persDesc Amp.orG)
    (.seq (D_sel.map Amp.fSel)
      (.seq (persDesc Amp.orG) (persDesc Amp.flagG)))

/-- Description of the adjoint selection `Amp.cSA`. -/
def cSADesc (D_sel : CircuitDesc (AmpSW D w k t)) : CircuitDesc (Amp.GW D w k t) :=
  .seq (persDesc Amp.flagG)
    (.seq (persDesc Amp.orG)
      (.seq (persDesc Amp.swapG)
        (.seq (D_sel.map Amp.fSel)
          (.seq (persDesc Amp.swapG) (persDesc Amp.orG)))))

/-- Description of the two-coin preparation `Amp.cPrep`. -/
def cPrepDesc : CircuitDesc (Amp.GW D w k t) :=
  .gates ((Coins.prep k).map (Gate.map Amp.fPrep))

/-- Description of the reversed two-coin preparation `Amp.cPrepA`. -/
def cPrepADesc : CircuitDesc (Amp.GW D w k t) :=
  .gates ((Coins.prep k).reverse.map (Gate.map Amp.fPrep))

/-- Description of `Amp.cV`. -/
def cVDesc (D_sel : CircuitDesc (AmpSW D w k t)) : CircuitDesc (Amp.GW D w k t) :=
  .seq cPrepDesc (.seq (cSDesc D_sel) cPrepADesc)

/-- Description of `Amp.cVA`. -/
def cVADesc (D_sel : CircuitDesc (AmpSW D w k t)) : CircuitDesc (Amp.GW D w k t) :=
  .seq cPrepDesc (.seq (cSADesc D_sel) cPrepADesc)

/-- Description of the clean-work reflection `Amp.cRefl`. -/
def cReflDesc : CircuitDesc (Amp.GW D w k t) :=
  .gates ((ReflGadget.gadget Block.fW Amp.restW Amp.restW_ne_nil).map (Gate.map Amp.fRefl))

/-- Description of the global sign `Amp.cNeg`. -/
def cNegDesc : CircuitDesc (Amp.GW D w k t) :=
  .gates (negGadget (Sum.inl Block.fW))

/-- Description of one amplification round `Amp.body`. -/
def bodyDesc (D_sel : CircuitDesc (AmpSW D w k t)) : CircuitDesc (Amp.GW D w k t) :=
  .seq cReflDesc (.seq (cVADesc D_sel) (.seq cReflDesc (.seq (cVDesc D_sel) cNegDesc)))

/-- Description of the amplified circuit `Amp.cAmp` (`3217` selection calls). -/
def wrapAmpDesc (D_sel : CircuitDesc (AmpSW D w k t)) : CircuitDesc (Amp.GW D w k t) :=
  .seq (cVDesc D_sel) ((bodyDesc D_sel).loop 1608)

lemma cSDesc_noCrossDep {D_sel : CircuitDesc (AmpSW D w k t)} (h : D_sel.NoCrossDep) :
    (cSDesc D_sel).NoCrossDep :=
  ⟨trivial, D_sel.noCrossDep_map Amp.fSel h, trivial, trivial⟩

lemma cSADesc_noCrossDep {D_sel : CircuitDesc (AmpSW D w k t)} (h : D_sel.NoCrossDep) :
    (cSADesc D_sel).NoCrossDep :=
  ⟨trivial, trivial, trivial, D_sel.noCrossDep_map Amp.fSel h, trivial, trivial⟩

lemma cVDesc_noCrossDep {D_sel : CircuitDesc (AmpSW D w k t)} (h : D_sel.NoCrossDep) :
    (cVDesc D_sel).NoCrossDep :=
  ⟨trivial, cSDesc_noCrossDep h, trivial⟩

lemma cVADesc_noCrossDep {D_sel : CircuitDesc (AmpSW D w k t)} (h : D_sel.NoCrossDep) :
    (cVADesc D_sel).NoCrossDep :=
  ⟨trivial, cSADesc_noCrossDep h, trivial⟩

lemma bodyDesc_noCrossDep {D_sel : CircuitDesc (AmpSW D w k t)} (h : D_sel.NoCrossDep) :
    (bodyDesc D_sel).NoCrossDep :=
  ⟨trivial, cVADesc_noCrossDep h, trivial, cVDesc_noCrossDep h, trivial⟩

lemma wrapAmpDesc_noCrossDep {D_sel : CircuitDesc (AmpSW D w k t)} (h : D_sel.NoCrossDep) :
    (wrapAmpDesc D_sel).NoCrossDep :=
  ⟨cVDesc_noCrossDep h, CircuitDesc.noCrossDep_loop (bodyDesc_noCrossDep h) 1608⟩

lemma wrapAmpDesc_numSites (D_sel : CircuitDesc (AmpSW D w k t)) :
    (wrapAmpDesc D_sel).numSites = 3217 * D_sel.numSites := by
  simp only [wrapAmpDesc, bodyDesc, cVDesc, cVADesc, cSDesc, cSADesc, cPrepDesc, cPrepADesc,
    cReflDesc, cNegDesc, persDesc, CircuitDesc.numSites, CircuitDesc.numSites_loop,
    CircuitDesc.numSites_map]
  ring

theorem wrapAmpDesc_circ [DecidableEq D] {D_sel : CircuitDesc (AmpSW D w k t)}
    (h : D_sel.NoCrossDep) :
    (wrapAmpDesc D_sel).circ = Amp.cAmp D_sel.circ := by
  have hpers : ∀ gs : List (Gate (Block.PB D w k)),
      (persDesc (t := t) gs).circ = Amp.pers gs := fun gs => by
    simp [persDesc, Amp.pers, Circ.map_ofList]
  have hprep : (cPrepDesc (D := D) (w := w) (k := k) (t := t)).circ = Amp.cPrep := by
    simp [cPrepDesc, Amp.cPrep, Circ.map_ofList]
  have hprepA : (cPrepADesc (D := D) (w := w) (k := k) (t := t)).circ = Amp.cPrepA := by
    simp [cPrepADesc, Amp.cPrepA, Circ.map_ofList]
  have hrefl : (cReflDesc (D := D) (w := w) (k := k) (t := t)).circ = Amp.cRefl := by
    simp [cReflDesc, Amp.cRefl, Circ.map_ofList]
  have hneg : (cNegDesc (D := D) (w := w) (k := k) (t := t)).circ = Amp.cNeg := by
    simp [cNegDesc, Amp.cNeg]
  have hsel : (D_sel.map Amp.fSel).circ = D_sel.circ.map Amp.fSel :=
    CircuitDesc.circ_map Amp.wc_sel.inj_f D_sel
  have hS : (cSDesc D_sel).circ = Amp.cS D_sel.circ := by
    unfold cSDesc Amp.cS
    rw [CircuitDesc.circ_seq _ _ (by exact ⟨D_sel.noCrossDep_map Amp.fSel h, trivial, trivial⟩),
      CircuitDesc.circ_seq _ _ (by exact ⟨trivial, trivial⟩),
      CircuitDesc.circ_seq _ _ (by exact trivial)]
    simp only [hpers, hsel]
  have hSA : (cSADesc D_sel).circ = Amp.cSA D_sel.circ := by
    unfold cSADesc Amp.cSA
    rw [CircuitDesc.circ_seq _ _ (by exact ⟨trivial, trivial, D_sel.noCrossDep_map Amp.fSel h, trivial, trivial⟩),
      CircuitDesc.circ_seq _ _ (by exact ⟨trivial, D_sel.noCrossDep_map Amp.fSel h, trivial, trivial⟩),
      CircuitDesc.circ_seq _ _ (by exact ⟨D_sel.noCrossDep_map Amp.fSel h, trivial, trivial⟩),
      CircuitDesc.circ_seq _ _ (by exact ⟨trivial, trivial⟩),
      CircuitDesc.circ_seq _ _ (by exact trivial)]
    simp only [hpers, hsel]
  have hV : (cVDesc D_sel).circ = Amp.cV D_sel.circ := by
    unfold cVDesc Amp.cV
    rw [CircuitDesc.circ_seq _ _ (by exact ⟨cSDesc_noCrossDep h, trivial⟩),
      CircuitDesc.circ_seq _ _ (by exact trivial), hprep, hS, hprepA]
  have hVA : (cVADesc D_sel).circ = Amp.cVA D_sel.circ := by
    unfold cVADesc Amp.cVA
    rw [CircuitDesc.circ_seq _ _ (by exact ⟨cSADesc_noCrossDep h, trivial⟩),
      CircuitDesc.circ_seq _ _ (by exact trivial), hprep, hSA, hprepA]
  have hbody : (bodyDesc D_sel).circ = Amp.body D_sel.circ := by
    unfold bodyDesc Amp.body
    rw [CircuitDesc.circ_seq _ _ (by exact ⟨cVADesc_noCrossDep h, trivial, cVDesc_noCrossDep h, trivial⟩),
      CircuitDesc.circ_seq _ _ (by exact ⟨trivial, cVDesc_noCrossDep h, trivial⟩),
      CircuitDesc.circ_seq _ _ (by exact ⟨cVDesc_noCrossDep h, trivial⟩),
      CircuitDesc.circ_seq _ _ (by exact trivial),
      hrefl, hVA, hV, hneg]
  unfold wrapAmpDesc Amp.cAmp
  rw [CircuitDesc.circ_seq _ _ (CircuitDesc.noCrossDep_loop (bodyDesc_noCrossDep h) 1608),
    CircuitDesc.circ_loop (bodyDesc_noCrossDep h) 1608, hV, hbody]

end WrapAmp

/-! ## Section 4: Full measurement records, `allActions`, and injective `Val` codecs -/

/-- Canonical flat index on teleportation record coordinates `Fin m ⊕ Fin m → ℕ`:
`inl i ↦ i`, `inr j ↦ m + j`. -/
def sumFinIdx (m : ℕ) : Fin m ⊕ Fin m → ℕ
  | .inl i => i.1
  | .inr j => m + j.1

lemma sumFinIdx_inj (m : ℕ) : Function.Injective (sumFinIdx m) := by
  rintro (i | i) (j | j) h <;> simp only [sumFinIdx] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

lemma sumFinIdx_lt {m : ℕ} (x : Fin m ⊕ Fin m) : sumFinIdx m x < 2 * m := by
  cases x with
  | inl i => simp [sumFinIdx]; omega
  | inr j => simp [sumFinIdx]; omega

/-- Syntactically valid full measurement record for `D`: carries ONLY the observed bit-lists
across all measurement sites in order, never any precomputed correction actions. -/
structure FullRecord {ι : Type*} (D : CircuitDesc ι) where
  hist : List (List Bool)
  valid : hist.map List.length = D.siteWidths

lemma FullRecord.length_hist {ι : Type*} {D : CircuitDesc ι} (fr : FullRecord D) :
    fr.hist.length = D.numSites := by
  have h := congrArg List.length fr.valid
  simp only [List.length_map, CircuitDesc.length_siteWidths] at h
  exact h

/-- Evaluate all measurement sites of `D` in chronological order against the full history
`fullHist`, starting at site index `offset`. Each site `offset` sees only the causal prefix
`fullHist.take offset`, matching `CircuitDesc.circFrom`. -/
def CircuitDesc.evalActionsAux {ι : Type*} [DecidableEq ι] :
    CircuitDesc ι → List (List Bool) → ℕ → List (List (Gate ι))
  | .gates _, _, _ => []
  | .feed m _ _ rule, fullHist, offset =>
      let bs := fullHist.getD offset []
      let s : Bits (Fin m) := bitsOfListD m bs (fun _ => false)
      [rule.eval (fullHist.take offset) s]
  | .tele m _ _ _ cs, fullHist, offset =>
      let bs := fullHist.getD offset []
      let r : Bits (Fin m ⊕ Fin m) := fun x => bs.getD (sumFinIdx m x) false
      [selG cs r]
  | .seq D₁ D₂, fullHist, offset =>
      D₁.evalActionsAux fullHist offset ++
        D₂.evalActionsAux fullHist (offset + D₁.numSites)

/-- The exact list of correction gate lists applied by `D.circ` across all `D.numSites`
measurement sites in chronological order. -/
def FullRecord.allActions {ι : Type*} [DecidableEq ι] {D : CircuitDesc ι}
    (fr : FullRecord D) : List (List (Gate ι)) :=
  D.evalActionsAux fr.hist 0

lemma CircuitDesc.length_evalActionsAux {ι : Type*} [DecidableEq ι] (D : CircuitDesc ι)
    (fullHist : List (List Bool)) (offset : ℕ) :
    (D.evalActionsAux fullHist offset).length = D.numSites := by
  induction D generalizing offset with
  | gates _ => rfl
  | feed _ _ _ _ => rfl
  | tele _ _ _ _ _ => rfl
  | seq D₁ D₂ ih₁ ih₂ =>
      simp [evalActionsAux, numSites, ih₁, ih₂]

lemma FullRecord.length_allActions {ι : Type*} [DecidableEq ι] {D : CircuitDesc ι}
    (fr : FullRecord D) : fr.allActions.length = D.numSites :=
  D.length_evalActionsAux fr.hist 0

lemma FullRecord.ext {ι : Type*} {D : CircuitDesc ι} {fr₁ fr₂ : FullRecord D}
    (h : fr₁.hist = fr₂.hist) : fr₁ = fr₂ := by
  cases fr₁; cases fr₂; simp only [mk.injEq]; exact h

/-! ### Wire indexing and `CompilerOutput` -/

/-- Canonical wire type of a compiled circuit output. -/
abbrev OutputWire (n A_sz T_sz : ℕ) := (Fin n ⊕ Fin A_sz) ⊕ Fin T_sz

/-- Canonical wire indexing `((Fin n ⊕ Fin A_sz) ⊕ Fin T_sz) → Fin (n + A_sz + T_sz)`. -/
def wireIdx {n A_sz T_sz : ℕ} : OutputWire n A_sz T_sz → Fin (n + A_sz + T_sz)
  | .inl (.inl i) => ⟨i.1, by omega⟩
  | .inl (.inr j) => ⟨n + j.1, by omega⟩
  | .inr k => ⟨n + A_sz + k.1, by omega⟩

lemma wireIdx_inj {n A_sz T_sz : ℕ} :
    Function.Injective (wireIdx (n := n) (A_sz := A_sz) (T_sz := T_sz)) := by
  rintro ((i | j) | k) ((i' | j') | k') h <;> simp only [wireIdx, Fin.mk.injEq] at h
  · exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext h)
  · omega
  · omega
  · omega
  · exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by omega))
  · omega
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

lemma wireIdx_val_inj {n A_sz T_sz : ℕ} :
    Function.Injective (fun w : OutputWire n A_sz T_sz => (wireIdx w).1) :=
  Fin.val_injective.comp wireIdx_inj

/-- Decoded compiler output for dimension `N`: wire dimensions and compact circuit description. -/
structure CompilerOutput (N : ℕ) where
  n : ℕ
  A_sz : ℕ
  T_sz : ℕ
  dim_le : N ≤ 2 ^ n
  desc : CircuitDesc (OutputWire n A_sz T_sz)

/-! ### Injective `BitWhile.Val` codecs -/

/-- Encode `Option ℕ` injectively: `none ↦ 0`, `some j ↦ j + 1`. -/
def optNatVal : Option ℕ → Val
  | none => valOfNat 0
  | some j => valOfNat (j + 1)

lemma optNatVal_inj : Function.Injective optNatVal := by
  rintro (_ | j) (_ | j') h
  · rfl
  · exfalso; have := valOfNat_inj h; omega
  · exfalso; have := valOfNat_inj h; omega
  · have := valOfNat_inj h; exact congrArg some (by omega)

/-- Encode `ZMod 2` injectively as `0` or `1`. -/
def valOfZMod2 (x : ZMod 2) : Val := valOfNat x.val

lemma valOfZMod2_inj : Function.Injective valOfZMod2 := by
  intro x y h
  have hv := valOfNat_inj h
  exact ZMod.val_injective 2 hv

/-- Encode a binary `m × m` matrix over `ZMod 2` as an `m × m` array of `0`/`1` integers. -/
def valOfZMod2Mat {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) : Val :=
  valOfFinVec (fun i : Fin m => valOfFinVec (fun j : Fin m => valOfZMod2 (M i j)) id) id

lemma valOfZMod2Mat_inj {m : ℕ} : Function.Injective (valOfZMod2Mat (m := m)) := by
  intro M₁ M₂ h
  have hrows : ∀ i : Fin m,
      valOfFinVec (fun j : Fin m => valOfZMod2 (M₁ i j)) id =
        valOfFinVec (fun j : Fin m => valOfZMod2 (M₂ i j)) id := by
    have hf := congrFun (List.ofFn_injective (valOfList_inj Function.injective_id (by
      simpa [valOfZMod2Mat, valOfFinVec, valOfList, List.map_ofFn] using h)))
    intro i
    simpa [valOfFinVec, valOfList] using hf i
  funext i j
  have hrow := hrows i
  unfold valOfFinVec valOfList at hrow
  injection hrow with hl
  have hfn := congrFun (List.ofFn_injective (by simpa [List.map_ofFn] using hl)) j
  exact valOfZMod2_inj hfn

/-- Encode a gate into `Val` using wire encoder `w : ι → ℕ`. -/
def gateValOf {ι : Type*} (w : ι → ℕ) : Gate ι → Val
  | .h i => .arr [.int 0, valOfNat (w i)]
  | .x i => .arr [.int 1, valOfNat (w i)]
  | .z i => .arr [.int 2, valOfNat (w i)]
  | .s i => .arr [.int 3, valOfNat (w i)]
  | .sdg i => .arr [.int 4, valOfNat (w i)]
  | .cnot c tg => .arr [.int 5, valOfNat (w c), valOfNat (w tg)]
  | .cz a b => .arr [.int 6, valOfNat (w a), valOfNat (w b)]
  | .t i => .arr [.int 7, valOfNat (w i)]
  | .tdg i => .arr [.int 8, valOfNat (w i)]
  | .toffoli c₁ c₂ tg => .arr [.int 9, valOfNat (w c₁), valOfNat (w c₂), valOfNat (w tg)]

lemma gateValOf_inj {ι : Type*} {w : ι → ℕ} (hw : Function.Injective w) :
    Function.Injective (gateValOf w) := by
  intro g₁ g₂ h
  cases g₁ <;> cases g₂ <;> simp only [gateValOf, Val.arr.injEq, List.cons.injEq,
    Val.int.injEq, and_true, reduceCtorEq] at h
  all_goals first
    | omega
    | (rcases h with ⟨-, h1⟩; exact congrArg _ (hw (valOfNat_inj h1)))
    | (rcases h with ⟨-, h1, h2⟩;
        exact congrArg₂ _ (hw (valOfNat_inj h1)) (hw (valOfNat_inj h2)))
    | (rcases h with ⟨-, h1, h2, h3⟩;
        rw [hw (valOfNat_inj h1), hw (valOfNat_inj h2), hw (valOfNat_inj h3)])

lemma gateValOf_map {ι ι' : Type*} (w : ι' → ℕ) (f : ι → ι') (g : Gate ι) :
    gateValOf w (g.map f) = gateValOf (w ∘ f) g := by
  cases g <;> rfl

/-- Encode a list of gates into `Val` using wire encoder `w`. -/
def gateListValOf {ι : Type*} (w : ι → ℕ) (gs : List (Gate ι)) : Val :=
  valOfList (gateValOf w) gs

lemma gateListValOf_inj {ι : Type*} {w : ι → ℕ} (hw : Function.Injective w) :
    Function.Injective (gateListValOf w) :=
  valOfList_inj (gateValOf_inj hw)

/-- Encode a list of gate lists into `Val` using wire encoder `w`. -/
def gateListsValOf {ι : Type*} (w : ι → ℕ) (gss : List (List (Gate ι))) : Val :=
  valOfList (gateListValOf w) gss

lemma gateListsValOf_inj {ι : Type*} {w : ι → ℕ} (hw : Function.Injective w) :
    Function.Injective (gateListsValOf w) :=
  valOfList_inj (gateListValOf_inj hw)

/-- Encode a degree-≤2 binary polynomial `Form R` using index map `rIdx : R → ℕ`. -/
def formValOf {R : Type*} (rIdx : R → ℕ) (f : Form R) : Val :=
  .arr [
    valOfBool f.const,
    valOfList (fun i => valOfNat (rIdx i)) f.lin,
    valOfList (fun p => valOfPair (valOfNat (rIdx p.1)) (valOfNat (rIdx p.2))) f.quad
  ]

lemma formValOf_inj {R : Type*} {rIdx : R → ℕ} (hr : Function.Injective rIdx) :
    Function.Injective (formValOf rIdx) := by
  rintro ⟨c₁, l₁, q₁⟩ ⟨c₂, l₂, q₂⟩ h
  simp only [formValOf, Val.arr.injEq, List.cons.injEq, and_true] at h
  rcases h with ⟨hc, hl, hq⟩
  have hc' := valOfBool_inj hc
  have hl' := valOfList_inj (valOfNat_inj.comp hr) hl
  have hq' := valOfList_inj (by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hp
    obtain ⟨ha, hb⟩ := valOfPair_inj' hp
    exact Prod.ext (hr (valOfNat_inj ha)) (hr (valOfNat_inj hb))) hq
  rw [hc', hl', hq']

/-- Encode a conditional gate `CGate ι R`. -/
def cgateValOf {ι R : Type*} (w : ι → ℕ) (rIdx : R → ℕ) (c : CGate ι R) : Val :=
  valOfPair (formValOf rIdx c.1) (gateValOf w c.2)

lemma cgateValOf_inj {ι R : Type*} {w : ι → ℕ} {rIdx : R → ℕ}
    (hw : Function.Injective w) (hr : Function.Injective rIdx) :
    Function.Injective (cgateValOf w rIdx) := by
  rintro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ h
  obtain ⟨hf, hg⟩ := valOfPair_inj' h
  exact Prod.ext (formValOf_inj hr hf) (gateValOf_inj hw hg)

/-- Encode a `FeedRule ι m` into `Val` using wire encoder `w : ι → ℕ`. -/
def feedRuleValOf {ι : Type*} (w : ι → ℕ) {m : ℕ} : FeedRule ι m → Val
  | .form cs dep =>
      .arr [.int 0, valOfList (cgateValOf w Fin.val) cs, optNatVal dep]
  | .extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep =>
      .arr [
        .int 1,
        valOfNat Lr,
        valOfNat Lc,
        valOfNat Lin,
        optNatVal dep,
        valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id,
        valOfFinVec (fun i => valOfNat (w (lab i))) id,
        valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id,
        valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id,
        valOfNat (w acc),
        valOfFinVec (fun k => valOfNat (w (c k))) id,
        valOfNat (w c₀),
        valOfFinVec (fun k => valOfNat (w (o k))) id,
        valOfFinVec (fun idx => valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx))) id
      ]

private lemma valOfFinVec_id_inj {α : Type*} {n : ℕ} {enc : α → Val}
    (henc : Function.Injective enc) {f₁ f₂ : Fin n → α}
    (h : valOfFinVec (fun i => enc (f₁ i)) id = valOfFinVec (fun i => enc (f₂ i)) id) :
    f₁ = f₂ := by
  unfold valOfFinVec valOfList at h
  injection h with hl
  have hfn := List.ofFn_injective (by simpa [List.map_ofFn] using hl)
  funext i
  exact henc (congrFun hfn i)

lemma feedRuleValOf_inj {ι : Type*} {w : ι → ℕ} (hw : Function.Injective w) {m : ℕ} :
    Function.Injective (feedRuleValOf w (m := m)) := by
  intro r₁ r₂ h
  cases r₁ with
  | form cs₁ dep₁ =>
      cases r₂ with
      | form cs₂ dep₂ =>
          simp only [feedRuleValOf, Val.arr.injEq, List.cons.injEq, and_true] at h
          rcases h with ⟨-, hcs, hdep⟩
          rw [valOfList_inj (cgateValOf_inj hw Fin.val_injective) hcs, optNatVal_inj hdep]
      | extCorr =>
          simp [feedRuleValOf] at h
  | extCorr Lr₁ Lc₁ Lin₁ g₁ lab₁ ec₁ W₁ acc₁ c₁ c₀₁ o₁ Q₁ dep₁ =>
      cases r₂ with
      | form =>
          simp [feedRuleValOf] at h
      | extCorr Lr₂ Lc₂ Lin₂ g₂ lab₂ ec₂ W₂ acc₂ c₂ c₀₂ o₂ Q₂ dep₂ =>
          simp only [feedRuleValOf, Val.arr.injEq, List.cons.injEq, and_true] at h
          rcases h with ⟨-, hLr, hLc, hLin, hdep, hg, hlab, hec, hW, hacc, hc, hc₀, ho, hQ⟩
          have hLr' := valOfNat_inj hLr
          have hLc' := valOfNat_inj hLc
          have hLin' := valOfNat_inj hLin
          subst hLr'; subst hLc'; subst hLin'
          have hdep' := optNatVal_inj hdep
          have hg' : g₁ = g₂ := by
            have := valOfFinVec_id_inj (valOfNat_inj.comp hw) hg
            funext p
            have hp := congrFun this ((Prop21.eIn Lr₁ Lin₁).symm p)
            simpa using hp
          have hlab' : lab₁ = lab₂ := valOfFinVec_id_inj (valOfNat_inj.comp hw) hlab
          have hec' : ec₁ = ec₂ := by
            have := valOfFinVec_id_inj (valOfNat_inj.comp hw) hec
            funext a
            have ha := congrFun this ((Prop21.bitsEquivFin Lc₁).symm a)
            simpa using ha
          have hW' : W₁ = W₂ := by
            have := valOfFinVec_id_inj (valOfNat_inj.comp hw) hW
            funext p
            have hp := congrFun this ((Prop21.eOut Lc₁ (m + 1)).symm p)
            simpa using hp
          have hacc' : acc₁ = acc₂ := hw (valOfNat_inj hacc)
          have hc' : c₁ = c₂ := valOfFinVec_id_inj (valOfNat_inj.comp hw) hc
          have hc₀' : c₀₁ = c₀₂ := hw (valOfNat_inj hc₀)
          have ho' : o₁ = o₂ := valOfFinVec_id_inj (valOfNat_inj.comp hw) ho
          have hQ' : Q₁ = Q₂ := by
            have := valOfFinVec_id_inj valOfZMod2Mat_inj hQ
            funext x
            have hx := congrFun this ((Prop21.bitsEquivFin (Lr₁ + Lc₁ + Lin₁)).symm x)
            simpa using hx
          subst hdep'; subst hg'; subst hlab'; subst hec'; subst hW'
          subst hacc'; subst hc'; subst hc₀'; subst ho'; subst hQ'
          rfl

lemma feedRuleValOf_map {ι ι' : Type*} (w : ι' → ℕ) (f : ι → ι') {m : ℕ} (rule : FeedRule ι m) :
    feedRuleValOf w (rule.map f) = feedRuleValOf (w ∘ f) rule := by
  cases rule with
  | form cs dep =>
      simp only [FeedRule.map, feedRuleValOf, valOfList, List.map_map, Function.comp_def,
        cgateValOf, gateValOf_map]
      rfl
  | extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep =>
      rfl

/-- Encode a `CircuitDesc ι` into `Val` using wire encoder `w : ι → ℕ`. -/
def descValOf {ι : Type*} (w : ι → ℕ) : CircuitDesc ι → Val
  | .gates l => .arr [.int 0, gateListValOf w l]
  | .feed m r o rule =>
      .arr [
        .int 1,
        valOfNat m,
        valOfFinVec (fun i => valOfNat (w (r i))) id,
        valOfFinVec (fun i => valOfNat (w (o i))) id,
        feedRuleValOf w rule
      ]
  | .tele m a r o cs =>
      .arr [
        .int 2,
        valOfNat m,
        valOfFinVec (fun i => valOfNat (w (a i))) id,
        valOfFinVec (fun i => valOfNat (w (r i))) id,
        valOfFinVec (fun i => valOfNat (w (o i))) id,
        valOfList (cgateValOf w (sumFinIdx m)) cs
      ]
  | .seq D₁ D₂ => .arr [.int 3, descValOf w D₁, descValOf w D₂]

lemma descValOf_inj {ι : Type*} {w : ι → ℕ} (hw : Function.Injective w) :
    Function.Injective (descValOf w) := by
  intro D₁
  induction D₁ with
  | gates l₁ =>
      intro D₂ h
      cases D₂ with
      | gates l₂ =>
          simp only [descValOf, Val.arr.injEq, List.cons.injEq, and_true] at h
          rw [gateListValOf_inj hw h.2]
      | _ => simp [descValOf] at h
  | feed m₁ r₁ o₁ rule₁ =>
      intro D₂ h
      cases D₂ with
      | feed m₂ r₂ o₂ rule₂ =>
          simp only [descValOf, Val.arr.injEq, List.cons.injEq, and_true] at h
          rcases h with ⟨-, hm, hr, ho, hrule⟩
          have hm' := valOfNat_inj hm
          subst hm'
          rw [valOfFinVec_id_inj (valOfNat_inj.comp hw) hr,
            valOfFinVec_id_inj (valOfNat_inj.comp hw) ho,
            feedRuleValOf_inj hw hrule]
      | _ => simp [descValOf] at h
  | tele m₁ a₁ r₁ o₁ cs₁ =>
      intro D₂ h
      cases D₂ with
      | tele m₂ a₂ r₂ o₂ cs₂ =>
          simp only [descValOf, Val.arr.injEq, List.cons.injEq, and_true] at h
          rcases h with ⟨-, hm, ha, hr, ho, hcs⟩
          have hm' := valOfNat_inj hm
          subst hm'
          rw [valOfFinVec_id_inj (valOfNat_inj.comp hw) ha,
            valOfFinVec_id_inj (valOfNat_inj.comp hw) hr,
            valOfFinVec_id_inj (valOfNat_inj.comp hw) ho,
            valOfList_inj (cgateValOf_inj hw (sumFinIdx_inj m₁)) hcs]
      | _ => simp [descValOf] at h
  | seq D₁ D₂ ih₁ ih₂ =>
      intro D₃ h
      cases D₃ with
      | seq E₁ E₂ =>
          simp only [descValOf, Val.arr.injEq, List.cons.injEq, and_true] at h
          rw [ih₁ h.2.1, ih₂ h.2.2]
      | _ => simp [descValOf] at h

lemma descValOf_map {ι ι' : Type*} (w : ι' → ℕ) (f : ι → ι') (D : CircuitDesc ι) :
    descValOf w (D.map f) = descValOf (w ∘ f) D := by
  induction D with
  | gates l =>
      simp only [CircuitDesc.map, descValOf, gateListValOf, valOfList, List.map_map,
        Function.comp_def, gateValOf_map]
  | feed m r o rule =>
      simp [CircuitDesc.map, descValOf, feedRuleValOf_map]
  | tele m a r o cs =>
      simp only [CircuitDesc.map, descValOf, valOfList, List.map_map, Function.comp_def,
        cgateValOf, gateValOf_map]
      rfl
  | seq D₁ D₂ ih₁ ih₂ =>
      simp [CircuitDesc.map, descValOf, ih₁, ih₂]

/-! ### Specialized codecs on `OutputWire` and `CompilerOutput N` -/

/-- Canonical `Val` encoding of a gate on `OutputWire n A_sz T_sz`. -/
def gateVal {n A_sz T_sz : ℕ} : Gate (OutputWire n A_sz T_sz) → Val :=
  gateValOf (fun w => (wireIdx w).1)

theorem gateVal_inj {n A_sz T_sz : ℕ} :
    Function.Injective (gateVal (n := n) (A_sz := A_sz) (T_sz := T_sz)) :=
  gateValOf_inj wireIdx_val_inj

/-- Canonical `Val` encoding of a gate list on `OutputWire n A_sz T_sz`. -/
def gateListVal {n A_sz T_sz : ℕ} : List (Gate (OutputWire n A_sz T_sz)) → Val :=
  gateListValOf (fun w => (wireIdx w).1)

theorem gateListVal_inj {n A_sz T_sz : ℕ} :
    Function.Injective (gateListVal (n := n) (A_sz := A_sz) (T_sz := T_sz)) :=
  gateListValOf_inj wireIdx_val_inj

/-- Canonical `Val` encoding of a list of gate lists on `OutputWire n A_sz T_sz`. -/
def gateListsVal {n A_sz T_sz : ℕ} : List (List (Gate (OutputWire n A_sz T_sz))) → Val :=
  gateListsValOf (fun w => (wireIdx w).1)

theorem gateListsVal_inj {n A_sz T_sz : ℕ} :
    Function.Injective (gateListsVal (n := n) (A_sz := A_sz) (T_sz := T_sz)) :=
  gateListsValOf_inj wireIdx_val_inj

/-- Canonical `Val` encoding of a `CircuitDesc` on `OutputWire n A_sz T_sz`. -/
def descVal {n A_sz T_sz : ℕ} : CircuitDesc (OutputWire n A_sz T_sz) → Val :=
  descValOf (fun w => (wireIdx w).1)

theorem descVal_inj {n A_sz T_sz : ℕ} :
    Function.Injective (descVal (n := n) (A_sz := A_sz) (T_sz := T_sz)) :=
  descValOf_inj wireIdx_val_inj

/-- Canonical `Val` encoding of a `CompilerOutput N` as `[n, A_sz, T_sz, descVal desc]`. -/
def outputVal {N : ℕ} (d : CompilerOutput N) : Val :=
  .arr [valOfNat d.n, valOfNat d.A_sz, valOfNat d.T_sz, descVal d.desc]

theorem outputVal_inj {N : ℕ} : Function.Injective (outputVal (N := N)) := by
  rintro ⟨n₁, A₁, T₁, h₁, D₁⟩ ⟨n₂, A₂, T₂, h₂, D₂⟩ h
  simp only [outputVal, Val.arr.injEq, List.cons.injEq, and_true] at h
  rcases h with ⟨hn, hA, hT, hD⟩
  have hn' := valOfNat_inj hn
  have hA' := valOfNat_inj hA
  have hT' := valOfNat_inj hT
  subst hn'; subst hA'; subst hT'
  have hD' := descVal_inj hD
  subst hD'
  rfl

/-- Encode a measurement history `List (List Bool)` into `Val`. -/
def valOfHist (hist : List (List Bool)) : Val :=
  valOfList valOfBitList hist

theorem valOfHist_inj : Function.Injective valOfHist :=
  valOfList_inj valOfBitList_inj

/-- Full-record request value: encodes ONLY the compiler output `y` and the observed bit-lists
`fr.hist` (zero leakage of `allActions`). -/
def fullReqVal {ι : Type*} {D : CircuitDesc ι} (y : Val) (fr : FullRecord D) : Val :=
  valOfPair y (valOfHist fr.hist)

theorem fullReqVal_inj {ι : Type*} {D : CircuitDesc ι} (y : Val) :
    Function.Injective (fullReqVal (D := D) y) := by
  intro fr₁ fr₂ h
  obtain ⟨_, hhist⟩ := valOfPair_inj' h
  exact FullRecord.ext (valOfHist_inj hhist)

theorem fullReqVal_sigma_inj {N : ℕ} :
    Function.Injective (fun p : (d : CompilerOutput N) × FullRecord d.desc =>
      fullReqVal (outputVal p.1) p.2) := by
  rintro ⟨d₁, fr₁⟩ ⟨d₂, fr₂⟩ h
  obtain ⟨hy, hhist⟩ := valOfPair_inj' h
  have hd := outputVal_inj hy
  subst hd
  have hfr := FullRecord.ext (valOfHist_inj hhist)
  subst hfr
  rfl

/-! ## Section 5: `bitLen` bounds for `CircuitDesc`, `wrapAmpDesc`, and `FullRecord` -/

lemma bitLen_descValOf_pos {ι : Type*} (w : ι → ℕ) (D : CircuitDesc ι) :
    4 ≤ (descValOf w D).bitLen := by
  cases D <;> simp [descValOf, Val.bitLen_arr] <;> omega

lemma treeSize_le_bitLen_descValOf {ι : Type*} (w : ι → ℕ) (D : CircuitDesc ι) :
    D.treeSize ≤ (descValOf w D).bitLen := by
  induction D with
  | gates l =>
      simp only [CircuitDesc.treeSize, descValOf, Val.bitLen_arr, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      omega
  | feed m r o rule =>
      simp only [CircuitDesc.treeSize, descValOf, Val.bitLen_arr, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      omega
  | tele m a r o cs =>
      simp only [CircuitDesc.treeSize, descValOf, Val.bitLen_arr, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      omega
  | seq D₁ D₂ ih₁ ih₂ =>
      simp only [CircuitDesc.treeSize, descValOf, Val.bitLen_arr, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      omega

lemma numSites_le_bitLen_descValOf {ι : Type*} (w : ι → ℕ) (D : CircuitDesc ι) :
    D.numSites ≤ (descValOf w D).bitLen :=
  le_trans D.numSites_le_treeSize (treeSize_le_bitLen_descValOf w D)

lemma bitLen_descVal_le_outputVal {N : ℕ} (d : CompilerOutput N) :
    (descVal d.desc).bitLen ≤ (outputVal d).bitLen := by
  simp only [outputVal, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

private lemma list_sum_map_le_sum {α : Type*} (xs : List α) (f g : α → ℕ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx := h x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega

lemma bitLen_valOfHist_le {ι : Type*} (w : ι → ℕ) {D : CircuitDesc ι} (fr : FullRecord D) :
    (valOfHist fr.hist).bitLen ≤ 4 * (descValOf w D).bitLen := by
  have hsum : ∀ (D : CircuitDesc ι) (hist : List (List Bool)),
      hist.map List.length = D.siteWidths →
      (hist.map fun bs => 1 + (valOfBitList bs).bitLen).sum ≤ 4 * (descValOf w D).bitLen - 1 := by
    intro D
    induction D with
    | gates l =>
        intro hist hv
        cases hist with
        | nil => simp
        | cons _ _ => simp [CircuitDesc.siteWidths] at hv
    | feed m r o rule =>
        intro hist hv
        rcases hist with _ | ⟨bs, _ | _⟩ <;> simp [CircuitDesc.siteWidths] at hv
        have hbs := bitLen_valOfBitList_le bs
        rw [hv] at hbs
        have hrlen : 2 * m + 1 ≤ (valOfFinVec (fun i => valOfNat (w (r i))) id).bitLen := by
          have := Val.two_mul_length_add_one_le_bitLen
            ((List.ofFn (id : Fin m → Fin m)).map fun i => valOfNat (w (r i)))
          simpa [valOfFinVec, valOfList] using this
        have holen : 1 ≤ (valOfFinVec (fun i => valOfNat (w (o i))) id).bitLen :=
          one_le_bitLen _
        have hrule : 1 ≤ (feedRuleValOf w rule).bitLen := one_le_bitLen _
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          descValOf, Val.bitLen_arr]
        omega
    | tele m a r o cs =>
        intro hist hv
        rcases hist with _ | ⟨bs, _ | _⟩ <;> simp [CircuitDesc.siteWidths] at hv
        have hbs := bitLen_valOfBitList_le bs
        rw [hv] at hbs
        have halen : 2 * m + 1 ≤ (valOfFinVec (fun i => valOfNat (w (a i))) id).bitLen := by
          have := Val.two_mul_length_add_one_le_bitLen
            ((List.ofFn (id : Fin m → Fin m)).map fun i => valOfNat (w (a i)))
          simpa [valOfFinVec, valOfList] using this
        have hrlen : 2 * m + 1 ≤ (valOfFinVec (fun i => valOfNat (w (r i))) id).bitLen := by
          have := Val.two_mul_length_add_one_le_bitLen
            ((List.ofFn (id : Fin m → Fin m)).map fun i => valOfNat (w (r i)))
          simpa [valOfFinVec, valOfList] using this
        have holen : 1 ≤ (valOfFinVec (fun i => valOfNat (w (o i))) id).bitLen :=
          one_le_bitLen _
        have hcs : 1 ≤ (valOfList (cgateValOf w (sumFinIdx m)) cs).bitLen := one_le_bitLen _
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          descValOf, Val.bitLen_arr]
        omega
    | seq D₁ D₂ ih₁ ih₂ =>
        intro hist hv
        simp only [CircuitDesc.siteWidths] at hv
        have htake : (hist.take D₁.numSites).map List.length = D₁.siteWidths := by
          rw [List.map_take, hv, ← D₁.length_siteWidths, List.take_left]
        have hdrop : (hist.drop D₁.numSites).map List.length = D₂.siteWidths := by
          rw [List.map_drop, hv, ← D₁.length_siteWidths, List.drop_left]
        have h1 := ih₁ (hist.take D₁.numSites) htake
        have h2 := ih₂ (hist.drop D₁.numSites) hdrop
        have hsplit : (hist.map fun bs => 1 + (valOfBitList bs).bitLen).sum =
            ((hist.take D₁.numSites).map fun bs => 1 + (valOfBitList bs).bitLen).sum +
            ((hist.drop D₁.numSites).map fun bs => 1 + (valOfBitList bs).bitLen).sum := by
          conv_lhs => rw [← List.take_append_drop D₁.numSites hist]
          simp [List.map_append, List.sum_append]
        have hd1 := bitLen_descValOf_pos w D₁
        have hd2 := bitLen_descValOf_pos w D₂
        rw [hsplit]
        simp only [descValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil]
        omega
  have h := hsum D fr.hist fr.valid
  have hpos := bitLen_descValOf_pos w D
  rw [valOfHist, bitLen_valOfList]
  omega

/-- Explicit linear `bitLen` bound for `gateValOf` given a wire bit-length bound `B_w`. -/
lemma bitLen_gateValOf_le {ι : Type*} {w : ι → ℕ} {B_w : ℕ}
    (hw : ∀ v, (valOfNat (w v)).bitLen ≤ B_w) (g : Gate ι) :
    (gateValOf w g).bitLen ≤ 11 + 3 * B_w := by
  have h0 : (Val.int 0).bitLen ≤ 6 := by decide
  have h1 : (Val.int 1).bitLen ≤ 6 := by decide
  have h2 : (Val.int 2).bitLen ≤ 6 := by decide
  have h3 : (Val.int 3).bitLen ≤ 6 := by decide
  have h4 : (Val.int 4).bitLen ≤ 6 := by decide
  have h5 : (Val.int 5).bitLen ≤ 6 := by decide
  have h6 : (Val.int 6).bitLen ≤ 6 := by decide
  have h7 : (Val.int 7).bitLen ≤ 6 := by decide
  have h8 : (Val.int 8).bitLen ≤ 6 := by decide
  have h9 : (Val.int 9).bitLen ≤ 6 := by decide
  cases g with
  | h i =>
      have := hw i
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; omega
  | x i =>
      have := hw i
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; omega
  | z i =>
      have := hw i
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; omega
  | s i =>
      have := hw i
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; omega
  | sdg i =>
      have := hw i
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; omega
  | cnot c tg =>
      have := hw c; have := hw tg
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; omega
  | cz a b =>
      have := hw a; have := hw b
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; omega
  | t i =>
      have := hw i
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; omega
  | tdg i =>
      have := hw i
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; omega
  | toffoli c₁ c₂ tg =>
      have := hw c₁; have := hw c₂; have := hw tg
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; omega

lemma bitLen_descValOf_gates_le {ι : Type*} {w : ι → ℕ} {B_w : ℕ}
    (hw : ∀ v, (valOfNat (w v)).bitLen ≤ B_w) (gs : List (Gate ι)) :
    (descValOf w (.gates gs)).bitLen ≤ 6 + gs.length * (12 + 3 * B_w) := by
  have hgl : (gateListValOf w gs).bitLen ≤ 1 + gs.length * (12 + 3 * B_w) := by
    have h := bitLen_valOfList_le (enc := gateValOf w) (xs := gs) (B := 11 + 3 * B_w)
      (fun g _ => bitLen_gateValOf_le hw g)
    have hadd : 1 + (11 + 3 * B_w) = 12 + 3 * B_w := by omega
    rw [hadd] at h
    exact h
  simp only [descValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Val.bitLen_int, Int.natAbs_zero, Nat.size_zero]
  omega

lemma bitLen_descValOf_seq {ι : Type*} (w : ι → ℕ) (D₁ D₂ : CircuitDesc ι) :
    (descValOf w (.seq D₁ D₂)).bitLen =
      8 + (descValOf w D₁).bitLen + (descValOf w D₂).bitLen := by
  have h3 : (Val.int 3).bitLen = 4 := by decide
  simp only [descValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h3]
  omega

lemma bitLen_descValOf_loop {ι : Type*} (w : ι → ℕ) (D : CircuitDesc ι) :
    ∀ n, (descValOf w (D.loop n)).bitLen =
      6 + n * (8 + (descValOf w D).bitLen)
  | 0 => by
      simp [CircuitDesc.loop, descValOf, gateListValOf, valOfList]
  | n + 1 => by
      rw [CircuitDesc.loop, bitLen_descValOf_seq, bitLen_descValOf_loop w D n]
      ring

/-- Explicit linear `bitLen` bound for `wrapAmpDesc D_sel`: linear in
`(descValOf (enc ∘ Amp.fSel) D_sel).bitLen`, `2 ^ k`, and `(w + k)` (times wire bit-width `B_w`). -/
theorem bitLen_wrapAmpDesc_le {D : Type} [Fintype D] [DecidableEq D] {w k t : ℕ}
    (enc : Amp.GW D w k t → ℕ) {B_w : ℕ}
    (hB : ∀ v, (valOfNat (enc v)).bitLen ≤ B_w)
    (D_sel : CircuitDesc (AmpSW D w k t)) :
    (descValOf enc (wrapAmpDesc D_sel)).bitLen ≤
      3217 * (descValOf (enc ∘ Amp.fSel) D_sel).bitLen +
      300000 * (2 ^ k + w + k + 1) * (12 + 3 * B_w) + 500000 := by
  set C := 12 + 3 * B_w
  set S := (descValOf (enc ∘ Amp.fSel) D_sel).bitLen
  have hsel : (descValOf enc (D_sel.map Amp.fSel)).bitLen = S := by
    rw [descValOf_map]
  have hpers : ∀ gs : List (Gate (Block.PB D w k)),
      (descValOf enc (persDesc (t := t) gs)).bitLen ≤ 6 + gs.length * C := fun gs => by
    simpa [persDesc, List.length_map] using bitLen_descValOf_gates_le hB (gs.map (Gate.map Sum.inl))
  have horG : (descValOf enc (persDesc (D := D) (w := w) (k := k) (t := t) Amp.orG)).bitLen ≤
      6 + 6 * C := by simpa [Amp.orG] using hpers Amp.orG
  have hflagG : (descValOf enc (persDesc (D := D) (w := w) (k := k) (t := t) Amp.flagG)).bitLen ≤
      6 + 5 * C := by simpa [Amp.flagG] using hpers Amp.flagG
  have hswapG : (descValOf enc (persDesc (D := D) (w := w) (k := k) (t := t) Amp.swapG)).bitLen ≤
      6 + 3 * C := by simpa [Amp.swapG] using hpers Amp.swapG
  have hprep_len : (Coins.prep k).length ≤ 38 * 2 ^ k := by
    have h := Coins.opCount_prep (k := k)
    rw [Circ.opCount_ofList] at h
    omega
  have hprep : (descValOf enc (cPrepDesc (D := D) (w := w) (k := k) (t := t))).bitLen ≤
      6 + 38 * 2 ^ k * C := by
    have h1 := bitLen_descValOf_gates_le hB ((Coins.prep k).map (Gate.map (Amp.fPrep (D := D) (w := w) (t := t))))
    rw [List.length_map] at h1
    exact le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_right C hprep_len) 6)
  have hprepA : (descValOf enc (cPrepADesc (D := D) (w := w) (k := k) (t := t))).bitLen ≤
      6 + 38 * 2 ^ k * C := by
    have h1 := bitLen_descValOf_gates_le hB
      ((Coins.prep k).reverse.map (Gate.map (Amp.fPrep (D := D) (w := w) (t := t))))
    rw [List.length_map, List.length_reverse] at h1
    exact le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_right C hprep_len) 6)
  have hrefl_len : (ReflGadget.gadget (Block.fW : Block.PB D w k) Amp.restW Amp.restW_ne_nil).length =
      4 * (w + k + 4) + 3 := Amp.length_gadget
  have hrefl : (descValOf enc (cReflDesc (D := D) (w := w) (k := k) (t := t))).bitLen ≤
      6 + (4 * (w + k + 4) + 3) * C := by
    have h1 := bitLen_descValOf_gates_le hB
      ((ReflGadget.gadget (Block.fW : Block.PB D w k) Amp.restW Amp.restW_ne_nil).map
        (Gate.map (Amp.fRefl (D := D) (w := w) (k := k) (t := t))))
    rw [List.length_map, hrefl_len] at h1
    exact h1
  have hneg : (descValOf enc (cNegDesc (D := D) (w := w) (k := k) (t := t))).bitLen ≤
      6 + 4 * C := by
    simpa [cNegDesc, negGadget] using
      bitLen_descValOf_gates_le hB (negGadget (Sum.inl (Block.fW : Block.PB D w k)))
  have hS_desc : (descValOf enc (cSDesc D_sel)).bitLen ≤ S + 17 * C + 42 := by
    simp only [cSDesc, bitLen_descValOf_seq, hsel]
    omega
  have hSA_desc : (descValOf enc (cSADesc D_sel)).bitLen ≤ S + 23 * C + 70 := by
    simp only [cSADesc, bitLen_descValOf_seq, hsel]
    omega
  have hV_desc : (descValOf enc (cVDesc D_sel)).bitLen ≤ S + (76 * 2 ^ k + 17) * C + 70 := by
    simp only [cVDesc, bitLen_descValOf_seq]
    nlinarith
  have hVA_desc : (descValOf enc (cVADesc D_sel)).bitLen ≤ S + (76 * 2 ^ k + 23) * C + 98 := by
    simp only [cVADesc, bitLen_descValOf_seq]
    nlinarith
  have hbody_desc : (descValOf enc (bodyDesc D_sel)).bitLen ≤
      2 * S + (152 * 2 ^ k + 8 * (w + k) + 82) * C + 218 := by
    simp only [bodyDesc, bitLen_descValOf_seq]
    nlinarith
  have hwrap : (descValOf enc (wrapAmpDesc D_sel)).bitLen =
      8 + (descValOf enc (cVDesc D_sel)).bitLen +
      (6 + 1608 * (8 + (descValOf enc (bodyDesc D_sel)).bitLen)) := by
    simp only [wrapAmpDesc, bitLen_descValOf_seq, bitLen_descValOf_loop]
  rw [hwrap]
  nlinarith

private lemma bitLen_valOfList_scale {α : Type*} (k : ℕ) (f₁ f₂ : α → Val) (xs : List α)
    (hxs : ∀ x ∈ xs, (f₂ x).bitLen ≤ (k + 1) * (f₁ x).bitLen) :
    (valOfList f₂ xs).bitLen ≤ (k + 1) * (valOfList f₁ xs).bitLen := by
  rw [bitLen_valOfList, bitLen_valOfList]
  have hs : (xs.map fun x => 1 + (f₂ x).bitLen).sum ≤
      (k + 1) * (xs.map fun x => 1 + (f₁ x).bitLen).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        have hx := hxs x (List.mem_cons_self ..)
        have ht := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        nlinarith
  nlinarith

private lemma nat_scale_self (k a : ℕ) : a ≤ (k + 1) * a :=
  Nat.le_mul_of_pos_left a (Nat.succ_pos k)

private lemma nat_scale_add (k a₁ a₂ b₁ b₂ : ℕ)
    (h₁ : a₂ ≤ (k + 1) * a₁) (h₂ : b₂ ≤ (k + 1) * b₁) :
    a₂ + b₂ ≤ (k + 1) * (a₁ + b₁) := by
  rw [mul_add]; omega

private lemma nat_scale_one_add (k a₁ a₂ : ℕ) (h : a₂ ≤ (k + 1) * a₁) :
    1 + a₂ ≤ (k + 1) * (1 + a₁) :=
  nat_scale_add k 1 1 a₁ a₂ (nat_scale_self k 1) h

private lemma bitLen_gateValOf_scale {ι : Type*} (w₁ w₂ : ι → ℕ) {B_w : ℕ}
    (hw : ∀ v, (valOfNat (w₂ v)).bitLen ≤ B_w) (g : Gate ι) :
    (gateValOf w₂ g).bitLen ≤ (B_w + 1) * (gateValOf w₁ g).bitLen := by
  have hwire : ∀ v, (valOfNat (w₂ v)).bitLen ≤ (B_w + 1) * (valOfNat (w₁ v)).bitLen := by
    intro v
    have h1 : 1 ≤ (valOfNat (w₁ v)).bitLen := one_le_bitLen _
    calc (valOfNat (w₂ v)).bitLen ≤ B_w := hw v
      _ ≤ (B_w + 1) * 1 := by omega
      _ ≤ (B_w + 1) * (valOfNat (w₁ v)).bitLen := Nat.mul_le_mul_left _ h1
  have hstep : ∀ {a₁ a₂ b₁ b₂ : ℕ},
      a₂ ≤ (B_w + 1) * a₁ → b₂ ≤ (B_w + 1) * b₁ →
      (1 + a₂) + b₂ ≤ (B_w + 1) * ((1 + a₁) + b₁) :=
    fun h₁ h₂ => nat_scale_add B_w _ _ _ _ (nat_scale_one_add B_w _ _ h₁) h₂
  cases g with
  | h i | x i | z i | s i | sdg i | t i | tdg i =>
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      exact nat_scale_one_add B_w _ _ (hstep (nat_scale_self B_w _) (nat_scale_one_add B_w _ _ (hwire i)))
  | cnot a b | cz a b =>
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      exact nat_scale_one_add B_w _ _
        (hstep (nat_scale_self B_w _) (hstep (hwire a) (nat_scale_one_add B_w _ _ (hwire b))))
  | toffoli a b c =>
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      exact nat_scale_one_add B_w _ _
        (hstep (nat_scale_self B_w _) (hstep (hwire a) (hstep (hwire b) (nat_scale_one_add B_w _ _ (hwire c)))))

private lemma bitLen_cgateValOf_scale {ι R : Type*} (w₁ w₂ : ι → ℕ) (rIdx : R → ℕ) {B_w : ℕ}
    (hw : ∀ v, (valOfNat (w₂ v)).bitLen ≤ B_w) (c : CGate ι R) :
    (cgateValOf w₂ rIdx c).bitLen ≤ (B_w + 1) * (cgateValOf w₁ rIdx c).bitLen := by
  rcases c with ⟨f, g⟩
  simp only [cgateValOf, bitLen_valOfPair]
  exact nat_scale_add B_w _ _ _ _
    (nat_scale_add B_w _ _ _ _ (nat_scale_self B_w _) (bitLen_gateValOf_scale w₁ w₂ hw g))
    (nat_scale_self B_w 3)

/-- Re-encoding a `CircuitDesc` under a new wire map `w₂` with wire bit-length bound `B_w`
scales `descValOf.bitLen` by at most `B_w + 1`. -/
lemma bitLen_descValOf_reencode_le {ι : Type*} (w₁ w₂ : ι → ℕ) {B_w : ℕ}
    (hw : ∀ v, (valOfNat (w₂ v)).bitLen ≤ B_w) (D : CircuitDesc ι) :
    (descValOf w₂ D).bitLen ≤ (B_w + 1) * (descValOf w₁ D).bitLen := by
  have hwire : ∀ v, (valOfNat (w₂ v)).bitLen ≤ (B_w + 1) * (valOfNat (w₁ v)).bitLen := by
    intro v
    have h1 : 1 ≤ (valOfNat (w₁ v)).bitLen := one_le_bitLen _
    calc (valOfNat (w₂ v)).bitLen ≤ B_w := hw v
      _ ≤ (B_w + 1) * 1 := by omega
      _ ≤ (B_w + 1) * (valOfNat (w₁ v)).bitLen := Nat.mul_le_mul_left _ h1
  have hfin : ∀ {n : ℕ} (r : Fin n → ι),
      (valOfFinVec (fun i => valOfNat (w₂ (r i))) id).bitLen ≤
        (B_w + 1) * (valOfFinVec (fun i => valOfNat (w₁ (r i))) id).bitLen := fun r =>
    bitLen_valOfList_scale B_w (fun i => valOfNat (w₁ (r i))) (fun i => valOfNat (w₂ (r i)))
      (List.ofFn id) (fun i _ => hwire (r i))
  have hstep : ∀ {a₁ a₂ b₁ b₂ : ℕ},
      a₂ ≤ (B_w + 1) * a₁ → b₂ ≤ (B_w + 1) * b₁ →
      (1 + a₂) + b₂ ≤ (B_w + 1) * ((1 + a₁) + b₁) :=
    fun h₁ h₂ => nat_scale_add B_w _ _ _ _ (nat_scale_one_add B_w _ _ h₁) h₂
  have hrule : ∀ {m : ℕ} (rule : FeedRule ι m),
      (feedRuleValOf w₂ rule).bitLen ≤ (B_w + 1) * (feedRuleValOf w₁ rule).bitLen := by
    intro m rule
    cases rule with
    | form cs dep =>
        simp only [feedRuleValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        have hcs := bitLen_valOfList_scale B_w (cgateValOf w₁ Fin.val) (cgateValOf w₂ Fin.val) cs
          (fun c _ => bitLen_cgateValOf_scale w₁ w₂ Fin.val hw c)
        exact nat_scale_one_add B_w _ _
          (hstep (nat_scale_self B_w _) (hstep hcs (nat_scale_one_add B_w _ _ (nat_scale_self B_w _))))
    | extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep =>
        simp only [feedRuleValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        exact nat_scale_one_add B_w _ _
          (hstep (nat_scale_self B_w _)
          (hstep (nat_scale_self B_w _)
          (hstep (nat_scale_self B_w _)
          (hstep (nat_scale_self B_w _)
          (hstep (nat_scale_self B_w _)
          (hstep (hfin (fun idx => g (Prop21.eIn Lr Lin idx)))
          (hstep (hfin lab)
          (hstep (hfin (fun idx => ec (Prop21.bitsEquivFin Lc idx)))
          (hstep (hfin (fun idx => W (Prop21.eOut Lc (m + 1) idx)))
          (hstep (hwire acc)
          (hstep (hfin c)
          (hstep (hwire c₀)
          (hstep (hfin o)
            (nat_scale_one_add B_w _ _ (nat_scale_self B_w _)))))))))))))))
  induction D with
  | gates l =>
      simp only [descValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      have hl := bitLen_valOfList_scale B_w (gateValOf w₁) (gateValOf w₂) l
        (fun g _ => bitLen_gateValOf_scale w₁ w₂ hw g)
      exact nat_scale_one_add B_w _ _
        (hstep (nat_scale_self B_w _) (nat_scale_one_add B_w _ _ hl))
  | feed m r o rule =>
      simp only [descValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      exact nat_scale_one_add B_w _ _
        (hstep (nat_scale_self B_w _)
        (hstep (nat_scale_self B_w _)
        (hstep (hfin r)
        (hstep (hfin o)
          (nat_scale_one_add B_w _ _ (hrule rule))))))
  | tele m a r o cs =>
      simp only [descValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      have hcs := bitLen_valOfList_scale B_w (cgateValOf w₁ (sumFinIdx m))
        (cgateValOf w₂ (sumFinIdx m)) cs
        (fun c _ => bitLen_cgateValOf_scale w₁ w₂ (sumFinIdx m) hw c)
      exact nat_scale_one_add B_w _ _
        (hstep (nat_scale_self B_w _)
        (hstep (nat_scale_self B_w _)
        (hstep (hfin a)
        (hstep (hfin r)
        (hstep (hfin o)
          (nat_scale_one_add B_w _ _ hcs))))))
  | seq D₁ D₂ ih₁ ih₂ =>
      simp only [descValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      exact nat_scale_one_add B_w _ _
        (hstep (nat_scale_self B_w _) (hstep ih₁ (nat_scale_one_add B_w _ _ ih₂)))

/-! ## Section 6: Pure index-arithmetic & iterative equivalence lemmas for `extCorr` -/

lemma bitsEquivFin_apply :
    ∀ (k : ℕ) (idx : Fin (2 ^ k)) (i : Fin k),
      Prop21.bitsEquivFin k idx i = idx.1.testBit (k - 1 - i.1)
  | 0, _, i => i.elim0
  | k + 1, idx, i => by
      have hlt2 : idx.1 / 2 ^ k < 2 := by
        have h1 : idx.1 < 2 ^ k * 2 := by simpa [pow_succ] using idx.2
        exact Nat.div_lt_of_lt_mul (by linarith)
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Prop21.bitsEquivFin, Equiv.trans_apply, finCongr_apply,
          Equiv.prodCongr_apply, Fin.consEquiv_apply, Fin.cons_zero, Prop21.finTwoEquivBool,
          Equiv.coe_fn_mk, Prod.map_apply, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
        change decide (idx.1 / 2 ^ k = 1) = idx.1.testBit k
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt hlt2]
      · simp only [Prop21.bitsEquivFin, Equiv.trans_apply, finCongr_apply,
          Equiv.prodCongr_apply, Fin.consEquiv_apply, Fin.cons_succ, Prod.map_apply,
          Fin.val_succ]
        have hsub : k + 1 - 1 - (j.1 + 1) = k - 1 - j.1 := by omega
        rw [hsub]
        have hrec := bitsEquivFin_apply k ⟨idx.1 % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ j
        change Prop21.bitsEquivFin k ⟨idx.1 % 2 ^ k, _⟩ j = idx.1.testBit (k - 1 - j.1)
        rw [hrec, Nat.testBit_mod_two_pow]
        have hjk : k - 1 - j.1 < k := by omega
        simp [hjk]

lemma bitsEquivFin_cons_false (k : ℕ) (j : Fin (2 ^ k)) :
    Prop21.bitsEquivFin (k + 1) ⟨j.1, by have := j.2; rw [pow_succ]; omega⟩ =
      Fin.cons false (Prop21.bitsEquivFin k j) := by
  funext i
  rw [bitsEquivFin_apply]
  refine Fin.cases ?_ (fun r => ?_) i
  · simp only [Fin.cons_zero, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
    exact Nat.testBit_lt_two_pow j.2
  · simp only [Fin.cons_succ, Fin.val_succ, bitsEquivFin_apply]
    have : k + 1 - 1 - (r.1 + 1) = k - 1 - r.1 := by omega
    rw [this]

lemma bitsEquivFin_cons_true (k : ℕ) (j : Fin (2 ^ k)) :
    Prop21.bitsEquivFin (k + 1) ⟨2 ^ k + j.1, by have := j.2; rw [pow_succ]; omega⟩ =
      Fin.cons true (Prop21.bitsEquivFin k j) := by
  funext i
  rw [bitsEquivFin_apply]
  refine Fin.cases ?_ (fun r => ?_) i
  · simp only [Fin.cons_zero, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel,
      Nat.testBit_eq_decide_div_mod_eq]
    rw [Nat.add_comm, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt j.2]
    decide
  · simp only [Fin.cons_succ, Fin.val_succ, bitsEquivFin_apply]
    have hsub : k + 1 - 1 - (r.1 + 1) = k - 1 - r.1 := by omega
    rw [hsub]
    have hlt : k - 1 - r.1 < k := by omega
    have hpow : 2 ^ k = 2 ^ (k - 1 - r.1) * (2 * 2 ^ (k - 1 - (k - 1 - r.1))) := by
      rw [← pow_succ', ← pow_add]
      congr 1; omega
    have hdiv : (2 ^ k + j.1) / 2 ^ (k - 1 - r.1) % 2 = j.1 / 2 ^ (k - 1 - r.1) % 2 := by
      set m := j.1
      rw [hpow, Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]

lemma allBits_eq_ofFn_bitsEquivFin :
    ∀ k : ℕ, allBits k = List.ofFn (Prop21.bitsEquivFin k)
  | 0 => by
      simp only [allBits]
      apply List.ext_getElem (by simp)
      intro i hi _
      have hi0 : i = 0 := by simp at hi; exact hi
      subst hi0
      funext j; exact j.elim0
  | k + 1 => by
      rw [allBits, allBits_eq_ofFn_bitsEquivFin k, List.map_ofFn, List.map_ofFn]
      apply List.ext_getElem
      · simp [pow_succ]; omega
      · intro i hi₁ hi₂
        simp only [List.length_ofFn] at hi₂
        simp only [List.getElem_ofFn]
        by_cases hlt : i < 2 ^ k
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
          exact (bitsEquivFin_cons_false k ⟨i, hlt⟩).symm
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn, List.getElem_ofFn, Function.comp_apply]
          have hsub : i - 2 ^ k < 2 ^ k := by rw [pow_succ] at hi₂; omega
          have heq : 2 ^ k + (i - 2 ^ k) = i := by omega
          simpa [heq] using (bitsEquivFin_cons_true k ⟨i - 2 ^ k, hsub⟩).symm

private lemma testBit_mul_two_pow_add (a b c m : ℕ) (hc : c < 2 ^ b) :
    (a * 2 ^ b + c).testBit m = if m < b then c.testBit m else a.testBit (m - b) := by
  split_ifs with hlt
  · have h1 := Nat.testBit_mod_two_pow (a * 2 ^ b + c) b m
    have h2 : (a * 2 ^ b + c) % 2 ^ b = c := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
    rw [h2] at h1
    simp only [hlt, decide_true, Bool.true_and] at h1
    exact h1.symm
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ m = 2 ^ b * 2 ^ (m - b) := by
      rw [← pow_add, Nat.add_sub_of_le (not_lt.mp hlt)]
    have hdiv : (a * 2 ^ b + c) / 2 ^ b = a := by
      rw [mul_comm a (2 ^ b), Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt hc, add_zero]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv]

lemma bitsEquivFin_append (a b : ℕ) (ia : Fin (2 ^ a)) (ib : Fin (2 ^ b)) :
    Prop21.bitsEquivFin (a + b)
      ⟨ia.1 * 2 ^ b + ib.1, by
        rw [pow_add]
        have h1 := ia.2; have h2 := ib.2
        have h3 : (ia.1 + 1) * 2 ^ b ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_right _ h1
        rw [Nat.add_mul, one_mul] at h3; omega⟩ =
      Fin.append (Prop21.bitsEquivFin a ia) (Prop21.bitsEquivFin b ib) := by
  funext i
  rw [bitsEquivFin_apply, testBit_mul_two_pow_add _ _ _ _ ib.2]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, Fin.val_castAdd, bitsEquivFin_apply]
    have hge : ¬ (a + b - 1 - j.1 < b) := by omega
    have hsub : a + b - 1 - j.1 - b = a - 1 - j.1 := by omega
    rw [if_neg hge, hsub]
  · simp only [Fin.append_right, Fin.val_natAdd, bitsEquivFin_apply]
    have hlt : a + b - 1 - (a + j.1) < b := by omega
    have hsub : a + b - 1 - (a + j.1) = b - 1 - j.1 := by omega
    rw [if_pos hlt, hsub]

lemma joinRCI_bitsEquivFin (Lr Lc Lin : ℕ) (ir : Fin (2 ^ Lr)) (ic : Fin (2 ^ Lc))
    (ia : Fin (2 ^ Lin)) :
    Prop21.joinRCI (Prop21.bitsEquivFin Lr ir) (Prop21.bitsEquivFin Lc ic)
      (Prop21.bitsEquivFin Lin ia) =
      Prop21.bitsEquivFin (Lr + Lc + Lin)
        ⟨(ir.1 * 2 ^ Lc + ic.1) * 2 ^ Lin + ia.1, by
          have h1 : ir.1 * 2 ^ Lc + ic.1 < 2 ^ (Lr + Lc) := by
            rw [pow_add]
            have hir : ir.1 + 1 ≤ 2 ^ Lr := ir.2
            have hm := Nat.mul_le_mul_right (2 ^ Lc) hir
            rw [Nat.add_mul, one_mul] at hm; have := ic.2; omega
          rw [pow_add]
          have h1' : ir.1 * 2 ^ Lc + ic.1 + 1 ≤ 2 ^ (Lr + Lc) := h1
          have hm := Nat.mul_le_mul_right (2 ^ Lin) h1'
          rw [Nat.add_mul, one_mul] at hm; have := ia.2; omega⟩ := by
  unfold Prop21.joinRCI
  rw [← bitsEquivFin_append Lr Lc ir ic, ← bitsEquivFin_append (Lr + Lc) Lin _ ia]

lemma eIn_eq_div_mod (Lr Lin : ℕ) (idx : Fin (2 ^ Lr * 2 ^ Lin)) :
    Prop21.eIn Lr Lin idx =
      (Prop21.bitsEquivFin Lr ⟨idx.1 / 2 ^ Lin,
          Nat.div_lt_of_lt_mul (by have h := idx.2; linarith [mul_comm (2 ^ Lr) (2 ^ Lin)])⟩,
       Prop21.bitsEquivFin Lin ⟨idx.1 % 2 ^ Lin, Nat.mod_lt _ (by positivity)⟩) := by
  rfl

lemma eOut_eq_div_mod (Lc K : ℕ) (hK : 0 < K) (idx : Fin (2 ^ Lc * K)) :
    Prop21.eOut Lc K idx =
      (Prop21.bitsEquivFin Lc ⟨idx.1 / K,
          Nat.div_lt_of_lt_mul (by have h := idx.2; linarith [mul_comm (2 ^ Lc) K])⟩,
       ⟨idx.1 % K, Nat.mod_lt _ hK⟩) := by
  rfl

/-- One iterative stage of `Circ.decoder`. -/
def decoderStep {ι : Type*} (xWire : ι) (ec : ℕ → ι) (pow : ℕ) : List (Gate ι) :=
  (List.range pow).flatMap fun idx =>
    [Gate.toffoli (ec idx) xWire (ec (pow + idx)), Gate.cnot (ec (pow + idx)) (ec idx)]

/-- Iterative formulation of `Circ.decoder` matching it gate-for-gate. -/
def iterDecoder {ι : Type*} (Lc : ℕ) (lc : Fin Lc → ι) (ec : ℕ → ι) : List (Gate ι) :=
  [Gate.x (ec 0)] ++
    (List.range Lc).flatMap fun step =>
      if h : step < Lc then
        decoderStep (lc ⟨Lc - 1 - step, by omega⟩) ec (2 ^ step)
      else []

lemma iterDecoder_eq_decoder {ι : Type*} :
    ∀ (Lc : ℕ) (lc : Fin Lc → ι) (ec : Bits (Fin Lc) → ι) (ecN : ℕ → ι),
      (∀ (j : ℕ) (hj : j < 2 ^ Lc), ecN j = ec (Prop21.bitsEquivFin Lc ⟨j, hj⟩)) →
      iterDecoder Lc lc ecN = Circ.decoder Lc lc ec
  | 0, lc, ec, ecN, hec => by
      simp only [iterDecoder, List.range_zero, List.flatMap_nil, List.append_nil, Circ.decoder]
      rw [hec 0 (by decide)]
      rfl
  | Lc + 1, lc, ec, ecN, hec => by
      have hih := iterDecoder_eq_decoder Lc (fun i => lc i.succ)
        (fun a => ec (Fin.cons false a)) ecN (fun j hj => by
          rw [hec j (by rw [pow_succ]; omega), bitsEquivFin_cons_false Lc ⟨j, hj⟩])
      unfold iterDecoder at hih ⊢
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ← List.append_assoc, Circ.decoder]
      congr 1
      · rw [← hih]
        congr 1
        apply List.flatMap_congr
        intro step hstep
        rw [List.mem_range] at hstep
        have hs1 : step < Lc + 1 := by omega
        rw [dif_pos hs1, dif_pos hstep]
        have hidx : (⟨Lc + 1 - 1 - step, by omega⟩ : Fin (Lc + 1)) =
            (⟨Lc - 1 - step, by omega⟩ : Fin Lc).succ := by
          apply Fin.ext; simp; omega
        rw [hidx]
      · rw [dif_pos (Nat.lt_succ_self Lc)]
        have h0 : (⟨Lc + 1 - 1 - Lc, by omega⟩ : Fin (Lc + 1)) = 0 := by
          apply Fin.ext; simp
        rw [h0, allBits_eq_ofFn_bitsEquivFin, decoderStep, List.ofFn_eq_map,
          List.flatMap_map, List.finRange_eq_pmap_range]
        have hpmap : ∀ (l : List ℕ) (hl : ∀ j ∈ l, j < 2 ^ Lc),
            (l.pmap (fun j (hj : j < 2 ^ Lc) => (⟨j, hj⟩ : Fin (2 ^ Lc))) hl).flatMap
              (fun j => [Gate.toffoli (ec (Fin.cons false (Prop21.bitsEquivFin Lc j))) (lc 0)
                  (ec (Fin.cons true (Prop21.bitsEquivFin Lc j))),
                Gate.cnot (ec (Fin.cons true (Prop21.bitsEquivFin Lc j)))
                  (ec (Fin.cons false (Prop21.bitsEquivFin Lc j)))]) =
            l.flatMap fun idx =>
              [Gate.toffoli (ecN idx) (lc 0) (ecN (2 ^ Lc + idx)),
                Gate.cnot (ecN (2 ^ Lc + idx)) (ecN idx)] := by
          intro l hl
          induction l with
          | nil => rfl
          | cons j js ih =>
              have hj := hl j List.mem_cons_self
              simp only [List.pmap, List.flatMap_cons]
              rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
              rw [hec j (by rw [pow_succ]; omega),
                hec (2 ^ Lc + j) (by rw [pow_succ]; omega),
                bitsEquivFin_cons_false Lc ⟨j, hj⟩,
                bitsEquivFin_cons_true Lc ⟨j, hj⟩]
        exact (hpmap (List.range (2 ^ Lc)) (fun j hj => List.mem_range.mp hj)).symm

/-- Explicit work-stack frame for `Prop21.dfsBlock`. -/
inductive DfsFrame (a b : ℕ) (ι : Type*)
  | gate (g : Gate ι)
  | block (colIdx k : ℕ) (hle : colIdx + k ≤ a) (rows : List (Fin b))

/-- Exact gate list denoted by a `DfsFrame`. -/
def DfsFrame.emit {a b : ℕ} {ι : Type*} (x : Fin a → ι) (y : Fin b → ι) (acc : ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) : DfsFrame a b ι → List (Gate ι)
  | .gate g => [g]
  | .block colIdx k hle rows =>
      Prop21.dfsBlock k (fun j => x ⟨colIdx + j.1, by omega⟩) y acc
        (Matrix.of fun r j => M r ⟨colIdx + j.1, by omega⟩) rows

/-- Exact number of stack pops required to completely drain a `DfsFrame`. -/
def DfsFrame.pops {a b : ℕ} {ι : Type*} : DfsFrame a b ι → ℕ
  | .gate _ => 1
  | .block _ k _ _ => 4 * 2 ^ k - 3

lemma DfsFrame.pops_pos {a b : ℕ} {ι : Type*} (f : DfsFrame a b ι) : 1 ≤ f.pops := by
  cases f with
  | gate _ => simp [pops]
  | block _ k _ _ =>
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      simp only [pops]; omega

lemma DfsFrame.emit_block_zero {a b : ℕ} {ι : Type*} (x : Fin a → ι) (y : Fin b → ι) (acc : ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) (colIdx : ℕ) (hle : colIdx + 0 ≤ a)
    (rows : List (Fin b)) :
    DfsFrame.emit x y acc M (.block colIdx 0 hle rows) =
      rows.map fun r => Gate.cnot acc (y r) := rfl

lemma DfsFrame.emit_block_succ {a b : ℕ} {ι : Type*} (x : Fin a → ι) (y : Fin b → ι) (acc : ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) (colIdx k : ℕ) (hle : colIdx + (k + 1) ≤ a)
    (rows : List (Fin b)) :
    let rows0 := rows.filter fun r => !decide (M r ⟨colIdx, by omega⟩ = 1)
    let rows1 := rows.filter fun r => decide (M r ⟨colIdx, by omega⟩ = 1)
    let g := Gate.cnot (x ⟨colIdx, by omega⟩) acc
    DfsFrame.emit x y acc M (.block colIdx (k + 1) hle rows) =
      DfsFrame.emit x y acc M (.block (colIdx + 1) k (by omega) rows0) ++
      DfsFrame.emit x y acc M (.gate g) ++
      DfsFrame.emit x y acc M (.block (colIdx + 1) k (by omega) rows1) ++
      DfsFrame.emit x y acc M (.gate g) := by
  simp only [DfsFrame.emit, Prop21.dfsBlock, Fin.val_zero, Nat.add_zero, Matrix.of_apply,
    Fin.val_succ]
  have h1 : ∀ j : Fin k, colIdx + (j.1 + 1) = colIdx + 1 + j.1 := fun j => by omega
  have hu : (fun j : Fin k => x ⟨colIdx + (j.1 + 1), by omega⟩) =
      (fun j : Fin k => x ⟨colIdx + 1 + j.1, by omega⟩) := by
    funext j; congr 1; apply Fin.ext; exact h1 j
  have hM : (Matrix.of fun (r : Fin b) (j : Fin k) => M r ⟨colIdx + (j.1 + 1), by omega⟩) =
      (Matrix.of fun (r : Fin b) (j : Fin k) => M r ⟨colIdx + 1 + j.1, by omega⟩) := by
    ext r j; simp only [Matrix.of_apply]; congr 1; apply Fin.ext; exact h1 j
  rw [hu, hM]
  rfl

/-- Exact tail of `Prop21.dfsBlocks` starting at column offset `colOff ≤ a`. -/
def dfsBlocksFrom {ι : Type*} (s : ℕ) (hs : 1 ≤ s) {a b : ℕ} (y : Fin b → ι) (acc : ι)
    (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2)) (colOff : ℕ) (hoff : colOff ≤ a) :
    List (Gate ι) :=
  Prop21.dfsBlocks s hs y acc
    (fun j : Fin (a - colOff) => x ⟨colOff + j.1, by omega⟩)
    (Matrix.of fun r (j : Fin (a - colOff)) => M r ⟨colOff + j.1, by omega⟩)

lemma dfsBlocksFrom_zero {ι : Type*} (s : ℕ) (hs : 1 ≤ s) {a b : ℕ} (y : Fin b → ι) (acc : ι)
    (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2)) :
    dfsBlocksFrom s hs y acc x M 0 (Nat.zero_le a) = Prop21.dfsBlocks s hs y acc x M := by
  unfold dfsBlocksFrom
  simp only [Nat.sub_zero, Nat.zero_add]
  rfl

private lemma dfsBlocks_of_zero {ι : Type*} (s : ℕ) (hs : 1 ≤ s) {b a : ℕ} (ha : a = 0)
    (y : Fin b → ι) (acc : ι) (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2)) :
    Prop21.dfsBlocks s hs y acc x M = [] := by
  subst ha; simp [Prop21.dfsBlocks]

lemma dfsBlocksFrom_eq_nil {ι : Type*} (s : ℕ) (hs : 1 ≤ s) {a b : ℕ} (y : Fin b → ι) (acc : ι)
    (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2)) :
    dfsBlocksFrom s hs y acc x M a le_rfl = [] :=
  dfsBlocks_of_zero s hs (Nat.sub_self a) y acc _ _

private lemma dfsBlocksFrom_eq_nil_of_eq {ι : Type*} (s : ℕ) (hs : 1 ≤ s) {a b : ℕ}
    (y : Fin b → ι) (acc : ι) (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2))
    {colOff : ℕ} (hoff : colOff ≤ a) (heq : colOff = a) :
    dfsBlocksFrom s hs y acc x M colOff hoff = [] := by
  subst heq; exact dfsBlocksFrom_eq_nil s hs y acc x M

private lemma dfsFrame_block_eq_of_eq {a b : ℕ} {ι : Type*} (x : Fin a → ι) (y : Fin b → ι)
    (acc : ι) (M : Matrix (Fin b) (Fin a) (ZMod 2)) (colOff k₁ k₂ : ℕ)
    (h₁ : colOff + k₁ ≤ a) (h₂ : colOff + k₂ ≤ a) (hk : k₁ = k₂) (rows : List (Fin b)) :
    DfsFrame.emit x y acc M (.block colOff k₁ h₁ rows) =
      DfsFrame.emit x y acc M (.block colOff k₂ h₂ rows) := by
  subst hk; rfl

private lemma dfsBlocksFrom_congr {ι : Type*} (s : ℕ) (hs : 1 ≤ s) {a b : ℕ}
    (y : Fin b → ι) (acc : ι) (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2))
    {c₁ c₂ : ℕ} (h₁ : c₁ ≤ a) (h₂ : c₂ ≤ a) (hc : c₁ = c₂) :
    dfsBlocksFrom s hs y acc x M c₁ h₁ = dfsBlocksFrom s hs y acc x M c₂ h₂ := by
  subst hc; rfl

lemma dfsBlocksFrom_step {ι : Type*} (s : ℕ) (hs : 1 ≤ s) {a b : ℕ} (y : Fin b → ι) (acc : ι)
    (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2)) (colOff : ℕ) (hlt : colOff < a) :
    let k := min s (a - colOff)
    dfsBlocksFrom s hs y acc x M colOff (le_of_lt hlt) =
      DfsFrame.emit x y acc M (.block colOff k (by omega) (List.finRange b)) ++
        dfsBlocksFrom s hs y acc x M (colOff + k) (by omega) := by
  dsimp only
  unfold dfsBlocksFrom
  have hconv : ∀ (n : ℕ) (hn : n = a - colOff)
      (xn : Fin n → ι) (Mn : Matrix (Fin b) (Fin n) (ZMod 2)),
      (∀ j : Fin n, xn j = x ⟨colOff + j.1, by omega⟩) →
      (∀ r j, Mn r j = M r ⟨colOff + j.1, by omega⟩) →
      Prop21.dfsBlocks s hs y acc xn Mn =
        DfsFrame.emit x y acc M (.block colOff (min s (a - colOff)) (by omega) (List.finRange b)) ++
          dfsBlocksFrom s hs y acc x M (colOff + min s (a - colOff)) (by omega) := by
    intro n hn xn Mn hxn hMn
    cases n with
    | zero => omega
    | succ m =>
        rw [Prop21.dfsBlocks]
        split_ifs with hle
        · have hmin : min s (a - colOff) = m + 1 := by omega
          have htail : colOff + min s (a - colOff) = a := by omega
          rw [dfsBlocksFrom_eq_nil_of_eq s hs y acc x M _ htail, List.append_nil,
            dfsFrame_block_eq_of_eq x y acc M colOff (min s (a - colOff)) (m + 1) _ (by omega) hmin]
          unfold DfsFrame.emit
          have hx : xn = fun j : Fin (m + 1) => x ⟨colOff + j.1, by omega⟩ := funext hxn
          have hm : Mn = Matrix.of fun r (j : Fin (m + 1)) => M r ⟨colOff + j.1, by omega⟩ := by
            ext r j; exact hMn r j
          rw [hx, hm]
        · have hmin : min s (a - colOff) = s := by omega
          rw [dfsFrame_block_eq_of_eq x y acc M colOff (min s (a - colOff)) s _ (by omega) hmin,
            dfsBlocksFrom_congr s hs y acc x M (c₂ := colOff + s) _ (by omega) (by omega)]
          dsimp only [DfsFrame.emit]
          congr 1
          · have hx : (fun j : Fin s => xn ⟨j.1, by omega⟩) =
                (fun j : Fin s => x ⟨colOff + j.1, by omega⟩) := by
              funext j; exact hxn ⟨j.1, by omega⟩
            have hm : (Matrix.of fun r (j : Fin s) => Mn r ⟨j.1, by omega⟩) =
                (Matrix.of fun r (j : Fin s) => M r ⟨colOff + j.1, by omega⟩) := by
              ext r j; simp only [Matrix.of_apply]; exact hMn r ⟨j.1, by omega⟩
            rw [hx, hm]
          · unfold dfsBlocksFrom
            have heq : m + 1 - s = a - (colOff + s) := by omega
            have hstep : ∀ (d : ℕ) (hd : m + 1 - s = d)
                (xd : Fin d → ι) (Md : Matrix (Fin b) (Fin d) (ZMod 2)),
                (∀ j : Fin d, xd j = x ⟨colOff + s + j.1, by omega⟩) →
                (∀ r j, Md r j = M r ⟨colOff + s + j.1, by omega⟩) →
                Prop21.dfsBlocks s hs y acc
                  (fun j : Fin (m + 1 - s) => xn ⟨s + j.1, by omega⟩)
                  (Matrix.of fun r (j : Fin (m + 1 - s)) => Mn r ⟨s + j.1, by omega⟩) =
                Prop21.dfsBlocks s hs y acc xd Md := by
              intro d hd xd Md hxd hMd
              subst hd
              have hx : (fun j : Fin (m + 1 - s) => xn ⟨s + j.1, by omega⟩) = xd := by
                funext j; rw [hxn ⟨s + j.1, by omega⟩, hxd j]; congr 1; apply Fin.ext; simp; omega
              have hm : (Matrix.of fun r (j : Fin (m + 1 - s)) => Mn r ⟨s + j.1, by omega⟩) = Md := by
                ext r j; simp only [Matrix.of_apply]; rw [hMn r ⟨s + j.1, by omega⟩, hMd r j]
                congr 1; apply Fin.ext; simp; omega
              rw [hx, hm]
            exact hstep (a - (colOff + s)) heq _ _ (fun _ => rfl) (fun _ _ => rfl)
  exact hconv (a - colOff) rfl _ _ (fun _ => rfl) (fun _ _ => rfl)

/-- Direct elementary expansion of `legalList (Circ.wordApply c c₀ o)`. -/
def legalWordApply {ι : Type*} [DecidableEq ι] {m : ℕ}
    (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι) : List (Gate ι) :=
  ((List.finRange m).flatMap fun k =>
    if c k = o k then [Gate.z (c k)]
    else [Gate.h (o k), Gate.cnot (c k) (o k), Gate.h (o k)]) ++ [Gate.z c₀]

lemma legalWordApply_eq {ι : Type*} [DecidableEq ι] {m : ℕ}
    (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι) :
    legalWordApply c c₀ o = Prop21.legalList (Circ.wordApply c c₀ o) := by
  simp only [legalWordApply, Prop21.legalList, Circ.wordApply, List.flatMap_append,
    List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil, Gate.legal]

/-! ## Section 7: `BitWhile` compositional primitives (`DetSpecC`, stacks, `pow2`, `log2`, reverse) -/

/-- Constant-bound deterministic Hoare+cost+frame specification. -/
def DetSpecC (P : DetProg) (Pre : (ℕ → Val) → Prop)
    (Post : (ℕ → Val) → (ℕ → Val) → Prop) (B : ℕ) : Prop :=
  DetSpec P Pre Post (fun _ => B)

/-- Sequential composition of a list of deterministic statements. -/
def seqL : List DetProg → DetProg
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (seqL rest)

/-- Strict less-than expression `a + 1 ≤ b`. -/
def eLt (a b : Expr) : Expr := .le (.add a (.const 1)) b

lemma detSpecC_skip (Pre : (ℕ → Val) → Prop) :
    DetSpecC .skip Pre (fun env env' => env' = env) 1 :=
  detSpec_skip Pre

lemma detSpecC_weaken {P : DetProg} {Pre Pre' : (ℕ → Val) → Prop}
    {Post Post' : (ℕ → Val) → (ℕ → Val) → Prop} {B B' : ℕ}
    (h : DetSpecC P Pre Post B)
    (hPre : ∀ env, Pre' env → Pre env)
    (hPost : ∀ env env', Pre' env → Post env env' → (∀ r ∉ P.mods, env' r = env r) →
      Post' env env')
    (hB : B ≤ B') : DetSpecC P Pre' Post' B' :=
  detSpec_weaken h hPre hPost (fun _ _ => hB)

lemma detSpecC_assign (dst : ℕ) (e : Expr) (Pre : (ℕ → Val) → Prop) (B : ℕ)
    (hB : ∀ env, Pre env → (evalExpr env e).2 ≤ B) :
    DetSpecC (.assign dst e) Pre
      (fun env env' => env' = envSet env dst (evalExpr env e).1) B :=
  detSpec_weaken (detSpec_assign dst e Pre) (fun _ h => h) (fun _ _ _ hp _ => hp) hB

lemma detSpecC_seq {s₁ s₂ : DetProg}
    {Pre₁ Pre₂ : (ℕ → Val) → Prop}
    {Post₁ Post₂ Post : (ℕ → Val) → (ℕ → Val) → Prop}
    {B₁ B₂ : ℕ}
    (h₁ : DetSpecC s₁ Pre₁ Post₁ B₁)
    (h₂ : DetSpecC s₂ Pre₂ Post₂ B₂)
    (hMid : ∀ env env₁, Pre₁ env → Post₁ env env₁ → (∀ r ∉ s₁.mods, env₁ r = env r) → Pre₂ env₁)
    (hPost : ∀ env env₁ env₂, Pre₁ env → Post₁ env env₁ → Post₂ env₁ env₂ →
      (∀ r ∉ s₁.mods, env₁ r = env r) → (∀ r ∉ s₂.mods, env₂ r = env₁ r) → Post env env₂) :
    DetSpecC (.seq s₁ s₂) Pre₁ Post (1 + B₁ + B₂) :=
  detSpec_seq h₁ h₂ hMid hPost (fun _ _ _ _ _ => le_rfl)

lemma detSpecC_ite {cond : Expr} {t f : DetProg}
    {Pre : (ℕ → Val) → Prop} {Post : (ℕ → Val) → (ℕ → Val) → Prop}
    {Cg Bt Bf : ℕ}
    (hCg : ∀ env, Pre env → (evalExpr env cond).2 ≤ Cg)
    (ht : DetSpecC t (fun env => Pre env ∧ (evalExpr env cond).1.toBool = true) Post Bt)
    (hf : DetSpecC f (fun env => Pre env ∧ (evalExpr env cond).1.toBool = false) Post Bf) :
    DetSpecC (.ite cond t f) Pre Post (Cg + max Bt Bf) :=
  detSpec_weaken (detSpec_ite ht hf) (fun _ h => h) (fun _ _ _ hp _ => hp) (fun env hP => by
    have h1 := hCg env hP
    split_ifs
    · exact Nat.add_le_add h1 (le_max_left _ _)
    · exact Nat.add_le_add h1 (le_max_right _ _))

lemma detSpecC_while (cond : Expr) (body : DetProg)
    (Inv : (ℕ → Val) → Prop) (V : (ℕ → Val) → ℕ)
    (Vmax B_body C_enter C_exit : ℕ)
    (hV : ∀ env, Inv env → V env ≤ Vmax)
    (hBody : DetSpecC body (fun env => Inv env ∧ (evalExpr env cond).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env) B_body)
    (hEnter : ∀ env, Inv env → (evalExpr env cond).1.toBool = true →
      (evalExpr env cond).2 ≤ C_enter)
    (hExit : ∀ env, Inv env → (evalExpr env cond).1.toBool = false →
      (evalExpr env cond).2 ≤ C_exit) :
    DetSpecC (.while cond body) Inv
      (fun _ env' => Inv env' ∧ (evalExpr env' cond).1.toBool = false)
      (Vmax * (C_enter + B_body) + C_exit) :=
  detSpec_weaken
    (detSpec_while_uniform cond body Inv V (fun _ => B_body) (C_enter + B_body) C_exit
      hBody (fun env hI ht => Nat.add_le_add_right (hEnter env hI ht) B_body) hExit)
    (fun _ h => h) (fun _ _ _ hp _ => hp)
    (fun env hI => Nat.add_le_add_right (Nat.mul_le_mul_right _ (hV env hI)) C_exit)

/-! ### Reusable `Val` and `evalExpr` helpers -/

lemma bitLen_int_nat_le {n M : ℕ} (h : n ≤ M) : (Val.int (n : ℤ)).bitLen ≤ M + 2 := by
  simp only [Val.bitLen_int, Int.natAbs_natCast]
  have h1 : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

lemma bitLen_int_two_pow_le (k : ℕ) : (Val.int ((2 ^ k : ℕ) : ℤ)).bitLen ≤ k + 3 := by
  simp only [Val.bitLen_int, Int.natAbs_natCast]
  have h1 : (2 ^ k).size ≤ k + 1 := Nat.size_le.mpr (by
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega)
  omega

lemma evalExpr_eLt_nat (env : ℕ → Val) (r₁ r₂ : ℕ) (a b : ℕ)
    (h₁ : env r₁ = .int (a : ℤ)) (h₂ : env r₂ = .int (b : ℤ)) :
    (evalExpr env (eLt (.var r₁) (.var r₂))).1.toBool = decide (a < b) ∧
    (evalExpr env (eLt (.var r₁) (.var r₂))).2 ≤
      4 * (Val.int (a : ℤ)).bitLen + 2 * (Val.int (b : ℤ)).bitLen + 10 := by
  have h1s : (Val.int 1).bitLen = 3 := by decide
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have hadd : (Val.int ((a : ℤ) + 1)).bitLen ≤ (Val.int (a : ℤ)).bitLen + 1 := by
    have hna : ((a : ℤ) + 1).natAbs = a + 1 := by omega
    simp only [Val.bitLen_int, hna, Int.natAbs_natCast]
    have ha : a < 2 ^ a.size := Nat.size_le.mp le_rfl
    have hpow : 1 ≤ 2 ^ a.size := Nat.one_le_two_pow
    have hle : a + 1 < 2 ^ (a.size + 1) := by rw [pow_succ]; omega
    exact Nat.add_le_add_right (Nat.size_le.mpr hle) 2
  simp only [eLt, evalExpr, h₁, h₂, h1s, h1c]
  constructor
  · split_ifs with hle
    · have : a < b := by omega
      simp [this]
    · have : ¬ (a < b) := by omega
      simp [this]
  · omega

lemma evalExpr_eq_nat (env : ℕ → Val) (r₁ r₂ : ℕ) (a b : ℕ)
    (h₁ : env r₁ = .int (a : ℤ)) (h₂ : env r₂ = .int (b : ℤ)) :
    (evalExpr env (.eq (.var r₁) (.var r₂))).1.toBool = decide (a = b) ∧
    (evalExpr env (.eq (.var r₁) (.var r₂))).2 =
      2 * (Val.int (a : ℤ)).bitLen + 2 * (Val.int (b : ℤ)).bitLen := by
  simp only [evalExpr, h₁, h₂]
  constructor
  · split_ifs with h
    · have : a = b := by injection h with h'; omega
      simp [this]
    · have : a ≠ b := fun heq => h (by simp [heq])
      simp [this]
  · omega

lemma val_arr_bitLen_take_drop (xs : List Val) (sp : ℕ) :
    (Val.arr xs).bitLen =
      1 + ((xs.take sp).map fun x => 1 + x.bitLen).sum +
        ((xs.drop sp).map fun x => 1 + x.bitLen).sum := by
  conv_lhs => rw [← List.take_append_drop sp xs]
  simp only [Val.bitLen_arr, List.map_append, List.sum_append]
  omega

/-! ### Reusable bounded-size stack (`StackInv`, `pushStkProg`, `popStkProg`) -/

/-- Bounded-size array stack invariant: `stkVal = .arr xs` with `sp` live items `xs.take sp = live`,
allocated capacity `xs.length ≤ cap`, and all dead slots `j ≥ sp` cleared to `.int 0`. -/
def StackInv (stkVal : Val) (sp : ℕ) (live : List Val) (cap : ℕ) : Prop :=
  ∃ xs : List Val,
    stkVal = .arr xs ∧ sp ≤ xs.length ∧ xs.length ≤ cap ∧
    xs.take sp = live ∧
    ∀ j, sp ≤ j → j < xs.length → xs[j]? = some (.int 0)

lemma StackInv.bitLen_le {stkVal : Val} {sp : ℕ} {live : List Val} {cap : ℕ}
    (h : StackInv stkVal sp live cap) :
    stkVal.bitLen ≤ 1 + (live.map fun x => 1 + x.bitLen).sum + 3 * cap := by
  rcases h with ⟨xs, rfl, hsp, hcap, htake, hzero⟩
  rw [val_arr_bitLen_take_drop xs sp, htake]
  have hdrop : ((xs.drop sp).map fun x => 1 + x.bitLen).sum ≤ 3 * (xs.drop sp).length := by
    have hall : ∀ y ∈ xs.drop sp, 1 + y.bitLen ≤ 3 := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      have hlt : sp + k < xs.length := by simp at hk; omega
      have hget : (xs.drop sp)[k]'hk = xs[sp + k]'hlt := List.getElem_drop
      have hz := hzero (sp + k) (by omega) hlt
      rw [List.getElem?_eq_getElem hlt] at hz
      have hy0 : xs[sp + k]'hlt = .int 0 := Option.some.inj hz
      rw [hget, hy0]
      decide
    have hall' : ∀ l : List Val, (∀ y ∈ l, 1 + y.bitLen ≤ 3) →
        (l.map fun x => 1 + x.bitLen).sum ≤ 3 * l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons y ys ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hl y List.mem_cons_self
          have h2 := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
          omega
    exact hall' (xs.drop sp) hall
  have hdl : (xs.drop sp).length ≤ cap := by simp; omega
  omega

/-- Push `rVal` onto stack `(rStk, rSp)`, reusing a cleared slot when `rSp < len(rStk)`. -/
def pushStkProg (rStk rSp rVal : ℕ) : DetProg :=
  .seq
    (.ite (.eq (.var rSp) (.len (.var rStk)))
      (.assign rStk (.push (.var rStk) (.var rVal)))
      (.assign rStk (.set (.var rStk) (.var rSp) (.var rVal))))
    (.assign rSp (.add (.var rSp) (.const 1)))

lemma pushStkProg_mods (rStk rSp rVal : ℕ) :
    (pushStkProg rStk rSp rVal).mods ⊆ {rStk, rSp} := by
  intro r hr
  simp only [pushStkProg, Stmt.mods, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hr ⊢
  tauto

lemma pushStkProg_spec {rStk rSp rVal : ℕ} (h12 : rStk ≠ rSp) (h13 : rStk ≠ rVal)
    (h23 : rSp ≠ rVal) (live : List Val) (v : Val) (cap Smax : ℕ)
    (hS : ∀ stkVal, StackInv stkVal live.length live cap → stkVal.bitLen ≤ Smax) :
    DetSpecC (pushStkProg rStk rSp rVal)
      (fun env => StackInv (env rStk) live.length live cap ∧
        env rSp = .int live.length ∧ env rVal = v)
      (fun _ env' => StackInv (env' rStk) (live.length + 1) (live ++ [v]) (max cap (live.length + 1)) ∧
        env' rSp = .int (live.length + 1))
      (6 * Smax + 4 * v.bitLen + 6 * (live.length + 2) + 30) := by
  have hspB : (Val.int live.length).bitLen ≤ live.length + 2 := bitLen_int_nat_le le_rfl
  have hite : DetSpecC
      (.ite (.eq (.var rSp) (.len (.var rStk)))
        (.assign rStk (.push (.var rStk) (.var rVal)))
        (.assign rStk (.set (.var rStk) (.var rSp) (.var rVal))))
      (fun env => StackInv (env rStk) live.length live cap ∧
        env rSp = .int live.length ∧ env rVal = v)
      (fun env env' =>
        StackInv (env' rStk) (live.length + 1) (live ++ [v]) (max cap (live.length + 1)) ∧
        env' rSp = .int live.length)
      (5 * Smax + 3 * v.bitLen + 4 * (live.length + 2) + 10) := by
    refine detSpecC_weaken (detSpecC_ite
      (Cg := 3 * Smax + 2 * (live.length + 2) + 4)
      (Bt := 2 * Smax + 2 * v.bitLen)
      (Bf := 2 * Smax + 2 * v.bitLen + 2 * (live.length + 2))
      (fun env ⟨hInv, hsp, _⟩ => by
        have hsb := hS _ hInv
        rcases hInv with ⟨xs, hstk, _, _, _, _⟩
        rw [hstk] at hsb
        have hlenB := Val.bitLen_length_le xs
        simp only [evalExpr, hsp, hstk]
        omega)
      (detSpecC_weaken (detSpecC_assign rStk (.push (.var rStk) (.var rVal))
        (fun env => (StackInv (env rStk) live.length live cap ∧
          env rSp = .int live.length ∧ env rVal = v) ∧
          (evalExpr env (.eq (.var rSp) (.len (.var rStk)))).1.toBool = true)
        (2 * Smax + 2 * v.bitLen) (fun env ⟨⟨hInv, _, hv⟩, _⟩ => by
          have hsb := hS _ hInv
          rcases hInv with ⟨xs, hstk, _, _, _, _⟩
          rw [hstk] at hsb
          simp only [evalExpr, hstk, hv]; omega))
        (fun _ h => h)
        (fun env env' ⟨⟨hInv, hsp, hv⟩, hcond⟩ heq _ => by
          rcases hInv with ⟨xs, hstk, hle, hcap, htake, _⟩
          have hxs_len : live.length = xs.length := by
            simp only [evalExpr, hsp, hstk] at hcond
            split_ifs at hcond with he
            · injection he with hi; omega
            · simp at hcond
          have htake_all : xs = live := by
            rw [← htake, hxs_len, List.take_length]
          subst heq
          refine ⟨⟨xs ++ [v], ?_, by simp; omega, by simp; omega, by simp [htake_all], ?_⟩, ?_⟩
          · simp [envSet_self, evalExpr, hstk, hv]
          · intro j hj1 hj2; simp at hj2; omega
          · rw [envSet_ne _ h12.symm, hsp])
        le_rfl)
      (detSpecC_weaken (detSpecC_assign rStk (.set (.var rStk) (.var rSp) (.var rVal))
        (fun env => (StackInv (env rStk) live.length live cap ∧
          env rSp = .int live.length ∧ env rVal = v) ∧
          (evalExpr env (.eq (.var rSp) (.len (.var rStk)))).1.toBool = false)
        (2 * Smax + 2 * v.bitLen + 2 * (live.length + 2)) (fun env ⟨⟨hInv, hsp, hv⟩, _⟩ => by
          have hsb := hS _ hInv
          rcases hInv with ⟨xs, hstk, _, _, _, _⟩
          rw [hstk] at hsb
          simp only [evalExpr, hstk, hsp, hv]; omega))
        (fun _ h => h)
        (fun env env' ⟨⟨hInv, hsp, hv⟩, hcond⟩ heq _ => by
          rcases hInv with ⟨xs, hstk, hle, hcap, htake, hzero⟩
          have hlt : live.length < xs.length := by
            simp only [evalExpr, hsp, hstk] at hcond
            split_ifs at hcond with he
            · simp at hcond
            · have : live.length ≠ xs.length := fun h => he (by simp [h])
              omega
          subst heq
          refine ⟨⟨xs.set live.length v, ?_, by simp; omega, by simp; omega, ?_, ?_⟩, ?_⟩
          · simp [envSet_self, evalExpr, hstk, hsp, hv]
          · apply List.ext_getElem
            · simp; omega
            · intro i hi1 hi2
              simp only [List.length_take, List.length_set] at hi1
              rw [List.getElem_take, List.getElem_set]
              by_cases hil : i = live.length
              · subst hil
                simp only [↓reduceIte]
                rw [List.getElem_append_right le_rfl]
                simp
              · have hilt : i < live.length := by omega
                rw [if_neg (Ne.symm hil), List.getElem_append_left hilt]
                have hget : (xs.take live.length)[i]'(by simp; omega) = live[i]'hilt := by
                  simp [htake]
                simpa [List.getElem_take] using hget
          · intro j hj1 hj2
            simp only [List.length_set] at hj2
            rw [List.getElem?_set_ne (by omega)]
            exact hzero j (by omega) hj2
          · rw [envSet_ne _ h12.symm, hsp])
        le_rfl))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
  have hinc : DetSpecC (.assign rSp (.add (.var rSp) (.const 1)))
      (fun env => StackInv (env rStk) (live.length + 1) (live ++ [v]) (max cap (live.length + 1)) ∧
        env rSp = .int live.length)
      (fun _ env' =>
        StackInv (env' rStk) (live.length + 1) (live ++ [v]) (max cap (live.length + 1)) ∧
        env' rSp = .int (live.length + 1))
      (2 * (live.length + 2) + 8) := by
    refine detSpecC_weaken (detSpecC_assign rSp (.add (.var rSp) (.const 1)) _
      (2 * (live.length + 2) + 8) (fun env ⟨_, hsp⟩ => by
        have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
        have h1b : (Val.int 1).bitLen = 3 := by decide
        simp only [evalExpr, hsp, h1c, h1b]; omega))
      (fun _ h => h)
      (fun env env' ⟨hInv, hsp⟩ heq _ => by
        subst heq
        refine ⟨by rwa [envSet_ne _ h12], ?_⟩
        simp [envSet_self, evalExpr, hsp])
      le_rfl
  exact detSpecC_weaken (detSpecC_seq hite hinc
    (fun _ _ _ hp _ => hp)
    (fun _ _ _ _ _ hp2 _ _ => hp2))
    (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)

/-- Pop top item from stack `(rStk, rSp)` into `rDst`, clearing the popped slot to `0`. -/
def popStkProg (rStk rSp rDst : ℕ) : DetProg :=
  seqL [
    .assign rSp (.sub (.var rSp) (.const 1)),
    .assign rDst (.get (.var rStk) (.var rSp)),
    .assign rStk (.set (.var rStk) (.var rSp) (.const 0))
  ]

lemma popStkProg_mods (rStk rSp rDst : ℕ) :
    (popStkProg rStk rSp rDst).mods ⊆ {rStk, rSp, rDst} := by
  intro r hr
  simp only [popStkProg, seqL, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert] at hr ⊢
  tauto

lemma popStkProg_spec {rStk rSp rDst : ℕ} (h12 : rStk ≠ rSp) (h13 : rStk ≠ rDst)
    (h23 : rSp ≠ rDst) (rest : List Val) (v : Val) (cap Smax : ℕ)
    (hS : ∀ stkVal, StackInv stkVal (rest.length + 1) (rest ++ [v]) cap → stkVal.bitLen ≤ Smax) :
    DetSpecC (popStkProg rStk rSp rDst)
      (fun env => StackInv (env rStk) (rest.length + 1) (rest ++ [v]) cap ∧
        env rSp = .int (rest.length + 1))
      (fun _ env' => StackInv (env' rStk) rest.length rest cap ∧
        env' rSp = .int rest.length ∧ env' rDst = v)
      (5 * Smax + 6 * (rest.length + 3) + 30) := by
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h0b : (Val.int 0).bitLen = 2 := by decide
  have hsp1 : (Val.int (rest.length + 1 : ℕ)).bitLen ≤ rest.length + 3 :=
    bitLen_int_nat_le le_rfl
  have hsp0 : (Val.int rest.length).bitLen ≤ rest.length + 3 :=
    le_trans (bitLen_int_nat_le le_rfl) (by omega)
  have hs1 : DetSpecC (.assign rSp (.sub (.var rSp) (.const 1)))
      (fun env => StackInv (env rStk) (rest.length + 1) (rest ++ [v]) cap ∧
        env rSp = .int (rest.length + 1))
      (fun _ env' => StackInv (env' rStk) (rest.length + 1) (rest ++ [v]) cap ∧
        env' rSp = .int rest.length)
      (2 * (rest.length + 3) + 6) := by
    refine detSpecC_weaken (detSpecC_assign rSp (.sub (.var rSp) (.const 1)) _
      (2 * (rest.length + 3) + 6) (fun env ⟨_, hsp⟩ => by
        have hsp' : env rSp = .int ((rest.length + 1 : ℕ) : ℤ) := by simpa using hsp
        simp only [evalExpr, hsp', h1c, h1b]; omega))
      (fun _ h => h)
      (fun env env' ⟨hInv, hsp⟩ heq _ => by
        subst heq
        refine ⟨by rwa [envSet_ne _ h12], ?_⟩
        simp only [envSet_self, evalExpr, hsp]
        congr 1; omega)
      le_rfl
  have hs2 : DetSpecC (.assign rDst (.get (.var rStk) (.var rSp)))
      (fun env => StackInv (env rStk) (rest.length + 1) (rest ++ [v]) cap ∧
        env rSp = .int rest.length)
      (fun _ env' => StackInv (env' rStk) (rest.length + 1) (rest ++ [v]) cap ∧
        env' rSp = .int rest.length ∧ env' rDst = v)
      (2 * Smax + 2 * (rest.length + 3)) := by
    refine detSpecC_weaken (detSpecC_assign rDst (.get (.var rStk) (.var rSp)) _
      (2 * Smax + 2 * (rest.length + 3)) (fun env ⟨hInv, hsp⟩ => by
        have hsb := hS _ hInv
        rcases hInv with ⟨xs, hstk, _, _, _, _⟩
        rw [hstk] at hsb
        simp only [evalExpr, hstk, hsp]; omega))
      (fun _ h => h)
      (fun env env' ⟨hInv, hsp⟩ heq _ => by
        subst heq
        refine ⟨by rwa [envSet_ne _ h13], by rwa [envSet_ne _ h23], ?_⟩
        rcases hInv with ⟨xs, hstk, hle, _, htake, _⟩
        have hlt : rest.length < xs.length := by omega
        have hget : xs[rest.length]'hlt = v := by
          have h1 : (xs.take (rest.length + 1))[rest.length]'(by simp; omega) =
              (rest ++ [v])[rest.length]'(by simp) := by simp [htake]
          rw [List.getElem_take, List.getElem_append_right le_rfl] at h1
          simpa using h1
        simp only [envSet_self, evalExpr, hstk, hsp, Int.toNat_natCast, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some, hget])
      le_rfl
  have hs3 : DetSpecC (.assign rStk (.set (.var rStk) (.var rSp) (.const 0)))
      (fun env => StackInv (env rStk) (rest.length + 1) (rest ++ [v]) cap ∧
        env rSp = .int rest.length ∧ env rDst = v)
      (fun _ env' => StackInv (env' rStk) rest.length rest cap ∧
        env' rSp = .int rest.length ∧ env' rDst = v)
      (2 * Smax + 2 * (rest.length + 3) + 4) := by
    refine detSpecC_weaken (detSpecC_assign rStk (.set (.var rStk) (.var rSp) (.const 0)) _
      (2 * Smax + 2 * (rest.length + 3) + 4) (fun env ⟨hInv, hsp, _⟩ => by
        have hsb := hS _ hInv
        rcases hInv with ⟨xs, hstk, _, _, _, _⟩
        rw [hstk] at hsb
        simp only [evalExpr, hstk, hsp, h0c, h0b]; omega))
      (fun _ h => h)
      (fun env env' ⟨hInv, hsp, hdst⟩ heq _ => by
        subst heq
        refine ⟨?_, by rwa [envSet_ne _ h12.symm], by rwa [envSet_ne _ h13.symm]⟩
        rcases hInv with ⟨xs, hstk, hle, hcap, htake, hzero⟩
        refine ⟨xs.set rest.length (.int 0), ?_, by simp; omega, by simp; omega, ?_, ?_⟩
        · simp [envSet_self, evalExpr, hstk, hsp]
        · apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            rw [List.getElem_take, List.getElem_set_ne (by omega)]
            have h1 : (xs.take (rest.length + 1))[i]'(by simp; omega) =
                (rest ++ [v])[i]'(by simp; omega) := by simp [htake]
            rw [List.getElem_take, List.getElem_append_left hi2] at h1
            exact h1
        · intro j hj1 hj2
          simp only [List.length_set] at hj2
          by_cases hjeq : j = rest.length
          · subst hjeq; simp [List.getElem?_set_self (by omega)]
          · rw [List.getElem?_set_ne (Ne.symm hjeq)]
            exact hzero j (by omega) hj2)
      le_rfl
  exact detSpecC_weaken
    (detSpecC_seq hs1 (detSpecC_seq hs2 hs3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp2 _ _ => hp2))
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp2 _ _ => hp2))
    (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)

/-! ### Reusable `pow2Prog`, `log2Prog`, and `appendRevProg` -/

/-- Compute `2 ^ (env rExp)` into `rOut` using loop counter `rI`. -/
def pow2Prog (rExp rOut rI : ℕ) : DetProg :=
  seqL [
    .assign rOut (.const 1),
    .assign rI (.const 0),
    .while (eLt (.var rI) (.var rExp))
      (.seq (.assign rOut (.mul (.var rOut) (.const 2)))
        (.assign rI (.add (.var rI) (.const 1))))
  ]

lemma pow2Prog_mods (rExp rOut rI : ℕ) :
    (pow2Prog rExp rOut rI).mods ⊆ {rOut, rI} := by
  intro r hr
  simp only [pow2Prog, seqL, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert] at hr ⊢
  tauto

lemma pow2Prog_spec {rExp rOut rI : ℕ} (h12 : rExp ≠ rOut) (h13 : rExp ≠ rI) (h23 : rOut ≠ rI)
    (e : ℕ) :
    DetSpecC (pow2Prog rExp rOut rI)
      (fun env => env rExp = .int e)
      (fun _ env' => env' rOut = .int (2 ^ e : ℕ))
      (e * (14 * e + 80) + 12 * e + 40) := by
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h2c : ((2 : ℤ).natAbs.size + 2) = 4 := by decide
  have h2b : (Val.int 2).bitLen = 4 := by decide
  have heB : (Val.int e).bitLen ≤ e + 2 := bitLen_int_nat_le le_rfl
  set Inv : (ℕ → Val) → Prop := fun env =>
    ∃ i, i ≤ e ∧ env rExp = .int e ∧ env rI = .int i ∧ env rOut = .int (2 ^ i : ℕ)
  set V : (ℕ → Val) → ℕ := fun env =>
    match env rI with | .int z => e - z.toNat | _ => 0
  have hloop : DetSpecC (.while (eLt (.var rI) (.var rExp))
      (.seq (.assign rOut (.mul (.var rOut) (.const 2)))
        (.assign rI (.add (.var rI) (.const 1)))))
      Inv (fun _ env' => Inv env' ∧ (evalExpr env' (eLt (.var rI) (.var rExp))).1.toBool = false)
      (e * (14 * e + 75) + 6 * e + 25) := by
    refine detSpecC_weaken (detSpecC_while (eLt (.var rI) (.var rExp)) _ Inv V e
      (7 * e + 40) (6 * e + 25) (6 * e + 25)
      (fun env ⟨i, _, _, hi, _⟩ => by simp [V, hi])
      ?_
      (fun env ⟨i, hie, he, hi, _⟩ _ => by
        have hlt := evalExpr_eLt_nat env rI rExp i e hi he
        have hiB : (Val.int i).bitLen ≤ e + 2 := bitLen_int_nat_le hie
        omega)
      (fun env ⟨i, hie, he, hi, _⟩ _ => by
        have hlt := evalExpr_eLt_nat env rI rExp i e hi he
        have hiB : (Val.int i).bitLen ≤ e + 2 := bitLen_int_nat_le hie
        omega))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by nlinarith)
    -- body
    have hb1 : DetSpecC (.assign rOut (.mul (.var rOut) (.const 2)))
        (fun env => Inv env ∧ (evalExpr env (eLt (.var rI) (.var rExp))).1.toBool = true)
        (fun env env' => ∃ i, i < e ∧ env rI = .int i ∧ env' rExp = .int e ∧
          env' rI = .int i ∧ env' rOut = .int (2 ^ (i + 1) : ℕ))
        (5 * e + 25) := by
      refine detSpecC_weaken (detSpecC_assign rOut (.mul (.var rOut) (.const 2)) _
        (5 * e + 25) (fun env ⟨⟨i, hie, _, _, ho⟩, _⟩ => by
          have hoB := bitLen_int_two_pow_le i
          simp only [evalExpr, ho, h2c, h2b]; omega))
        (fun _ h => h)
        (fun env env' ⟨⟨i, hie, he, hi, ho⟩, hcond⟩ heq _ => by
          have hlt := (evalExpr_eLt_nat env rI rExp i e hi he).1
          rw [hcond] at hlt
          have hilt : i < e := by simpa using hlt.symm
          subst heq
          refine ⟨i, hilt, hi, by rwa [envSet_ne _ h12], by rwa [envSet_ne _ h23.symm], ?_⟩
          simp only [envSet_self, evalExpr, ho, pow_succ, Nat.cast_mul, Nat.cast_ofNat])
        le_rfl
    have hb2 : DetSpecC (.assign rI (.add (.var rI) (.const 1)))
        (fun env => ∃ i, i < e ∧ env rExp = .int e ∧ env rI = .int i ∧
          env rOut = .int (2 ^ (i + 1) : ℕ))
        (fun env env' => Inv env' ∧ V env' < V env)
        (2 * e + 12) := by
      refine detSpecC_weaken (detSpecC_assign rI (.add (.var rI) (.const 1)) _
        (2 * e + 12) (fun env ⟨i, hilt, _, hi, _⟩ => by
          have hiB : (Val.int i).bitLen ≤ e + 2 := bitLen_int_nat_le (le_of_lt hilt)
          simp only [evalExpr, hi, h1c, h1b]; omega))
        (fun _ h => h)
        (fun env env' ⟨i, hilt, he, hi, ho⟩ heq _ => by
          subst heq
          refine ⟨⟨i + 1, by omega, by rwa [envSet_ne _ h13], ?_, by rwa [envSet_ne _ h23]⟩, ?_⟩
          · simp only [envSet_self, evalExpr, hi]; congr 1
          · simp only [V, envSet_self, evalExpr, hi]
            have : ((i : ℤ) + 1).toNat = i + 1 := by omega
            rw [this]; simp; omega)
        le_rfl
    exact detSpecC_weaken
      (detSpecC_seq hb1 hb2
        (fun _ _ _ ⟨i, hilt, _, he', hi', ho'⟩ _ => ⟨i, hilt, he', hi', ho'⟩)
        (fun env env₁ env₂ _ ⟨i, hilt, hi, _, hi', _⟩ ⟨hI', hVlt⟩ _ _ => by
          refine ⟨hI', ?_⟩
          have hVeq : V env₁ = V env := by simp [V, hi, hi']
          omega))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
  have hinit1 : DetSpecC (.assign rOut (.const 1))
      (fun env => env rExp = .int e)
      (fun _ env' => env' rExp = .int e ∧ env' rOut = .int 1) 3 := by
    refine detSpecC_weaken (detSpecC_assign rOut (.const 1) _ 3 (fun _ _ => by simp [evalExpr, h1c]))
      (fun _ h => h)
      (fun env env' he heq _ => by subst heq; exact ⟨by rwa [envSet_ne _ h12], by simp [evalExpr]⟩)
      le_rfl
  have hinit2 : DetSpecC (.assign rI (.const 0))
      (fun env => env rExp = .int e ∧ env rOut = .int 1)
      (fun _ env' => Inv env') 2 := by
    refine detSpecC_weaken (detSpecC_assign rI (.const 0) _ 2 (fun _ _ => by simp [evalExpr, h0c]))
      (fun _ h => h)
      (fun env env' ⟨he, ho⟩ heq _ => by
        subst heq
        exact ⟨0, Nat.zero_le e, by rwa [envSet_ne _ h13], by simp [evalExpr],
          by simpa [envSet_ne _ h23] using ho⟩)
      le_rfl
  refine detSpecC_weaken
    (detSpecC_seq hinit1 (detSpecC_seq hinit2 hloop (fun _ _ _ hp _ => hp)
      (fun _ _ _ _ _ hp2 _ _ => hp2))
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp2 _ _ => hp2))
    (fun _ h => h)
    (fun _ env' _ ⟨⟨i, hie, he, hi, ho⟩, hcond⟩ _ => by
      have hlt := (evalExpr_eLt_nat env' rI rExp i e hi he).1
      rw [hcond] at hlt
      have hne : ¬ (i < e) := by simpa using hlt.symm
      have heq : i = e := by omega
      rwa [heq] at ho)
    (by nlinarith)

/-- Compute `Nat.log 2 (env rVal)` into `rOut` (for `env rVal ≥ 1`) using scratch `rTmp`. -/
def log2Prog (rVal rOut rTmp : ℕ) : DetProg :=
  seqL [
    .assign rOut (.const 0),
    .assign rTmp (.var rVal),
    .while (.le (.const 2) (.var rTmp))
      (.seq (.assign rTmp (.div (.var rTmp) (.const 2)))
        (.assign rOut (.add (.var rOut) (.const 1))))
  ]

lemma log2Prog_mods (rVal rOut rTmp : ℕ) :
    (log2Prog rVal rOut rTmp).mods ⊆ {rOut, rTmp} := by
  intro r hr
  simp only [log2Prog, seqL, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert] at hr ⊢
  tauto

lemma log2Prog_spec {rVal rOut rTmp : ℕ} (h12 : rVal ≠ rOut) (h13 : rVal ≠ rTmp)
    (h23 : rOut ≠ rTmp) (n : ℕ) (hn : 1 ≤ n) :
    DetSpecC (log2Prog rVal rOut rTmp)
      (fun env => env rVal = .int n)
      (fun _ env' => env' rOut = .int (Nat.log 2 n))
      (n * (10 * n + 60) + 5 * n + 40) := by
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have h2c : ((2 : ℤ).natAbs.size + 2) = 4 := by decide
  have h2b : (Val.int 2).bitLen = 4 := by decide
  have hnB : (Val.int n).bitLen ≤ n + 2 := bitLen_int_nat_le le_rfl
  set Inv : (ℕ → Val) → Prop := fun env =>
    ∃ k m : ℕ, 1 ≤ m ∧ m ≤ n ∧ k ≤ n ∧ k + Nat.log 2 m = Nat.log 2 n ∧
      env rOut = .int k ∧ env rTmp = .int m
  set V : (ℕ → Val) → ℕ := fun env =>
    match env rTmp with | .int z => z.toNat | _ => 0
  have hcond_eval : ∀ (env : ℕ → Val) (m : ℕ), env rTmp = .int m →
      (evalExpr env (.le (.const 2) (.var rTmp))).1.toBool = decide (2 ≤ m) ∧
      (evalExpr env (.le (.const 2) (.var rTmp))).2 = 2 * (Val.int m).bitLen + 8 := by
    intro env m hm
    simp only [evalExpr, hm, h2c, h2b]
    constructor
    · split_ifs with h
      · have : 2 ≤ m := by omega
        simp [this]
      · have : ¬ (2 ≤ m) := by omega
        simp [this]
    · omega
  have hloop : DetSpecC (.while (.le (.const 2) (.var rTmp))
      (.seq (.assign rTmp (.div (.var rTmp) (.const 2)))
        (.assign rOut (.add (.var rOut) (.const 1)))))
      Inv (fun _ env' => Inv env' ∧ (evalExpr env' (.le (.const 2) (.var rTmp))).1.toBool = false)
      (n * (10 * n + 55) + 2 * n + 15) := by
    refine detSpecC_weaken (detSpecC_while (.le (.const 2) (.var rTmp)) _ Inv V n
      (8 * n + 40) (2 * n + 15) (2 * n + 15)
      (fun env ⟨_, m, _, hmn, _, _, _, hm⟩ => by simp [V, hm]; exact hmn)
      ?_
      (fun env ⟨_, m, _, hmn, _, _, _, hm⟩ _ => by
        have hc := (hcond_eval env m hm).2
        have hmB : (Val.int m).bitLen ≤ n + 2 := bitLen_int_nat_le hmn
        omega)
      (fun env ⟨_, m, _, hmn, _, _, _, hm⟩ _ => by
        have hc := (hcond_eval env m hm).2
        have hmB : (Val.int m).bitLen ≤ n + 2 := bitLen_int_nat_le hmn
        omega))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by nlinarith)
    have hb1 : DetSpecC (.assign rTmp (.div (.var rTmp) (.const 2)))
        (fun env => Inv env ∧ (evalExpr env (.le (.const 2) (.var rTmp))).1.toBool = true)
        (fun env env' => ∃ k m : ℕ, 2 ≤ m ∧ m ≤ n ∧ k ≤ n ∧ k + Nat.log 2 m = Nat.log 2 n ∧
          env rTmp = .int m ∧ env' rOut = .int k ∧ env' rTmp = .int (m / 2 : ℕ))
        (5 * n + 20) := by
      refine detSpecC_weaken (detSpecC_assign rTmp (.div (.var rTmp) (.const 2)) _
        (5 * n + 20) (fun env ⟨⟨_, m, _, hmn, _, _, _, hm⟩, _⟩ => by
          have hmB : (Val.int m).bitLen ≤ n + 2 := bitLen_int_nat_le hmn
          simp only [evalExpr, hm, h2c, h2b]; omega))
        (fun _ h => h)
        (fun env env' ⟨⟨k, m, _, hmn, hkn, hlog, hk, hm⟩, hcond⟩ heq _ => by
          have hc := (hcond_eval env m hm).1
          rw [hcond] at hc
          have hm2 : 2 ≤ m := by simpa using hc.symm
          subst heq
          refine ⟨k, m, hm2, hmn, hkn, hlog, hm, by rwa [envSet_ne _ h23], ?_⟩
          simp only [envSet_self, evalExpr, hm]
          rfl)
        le_rfl
    have hb2 : DetSpecC (.assign rOut (.add (.var rOut) (.const 1)))
        (fun env => ∃ k m : ℕ, 2 ≤ m ∧ m ≤ n ∧ k ≤ n ∧ k + Nat.log 2 m = Nat.log 2 n ∧
          env rOut = .int k ∧ env rTmp = .int (m / 2 : ℕ))
        (fun _ env' => Inv env' ∧ V env' < n + 1)
        (2 * n + 12) := by
      refine detSpecC_weaken (detSpecC_assign rOut (.add (.var rOut) (.const 1)) _
        (2 * n + 12) (fun env ⟨k, _, _, _, hkn, _, hk, _⟩ => by
          have hkB : (Val.int k).bitLen ≤ n + 2 := bitLen_int_nat_le hkn
          simp only [evalExpr, hk, h1c, h1b]; omega))
        (fun _ h => h)
        (fun env env' ⟨k, m, hm2, hmn, hkn, hlog, hk, hm⟩ heq _ => by
          subst heq
          have hlogm : Nat.log 2 m = Nat.log 2 (m / 2) + 1 := Nat.log_of_one_lt_of_le (by decide) hm2
          have hlog_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
          have hk1 : k + 1 ≤ n := by omega
          refine ⟨⟨k + 1, m / 2, by omega, by omega, hk1, by omega, ?_,
            by rwa [envSet_ne _ h23.symm]⟩, ?_⟩
          · simp only [envSet_self, evalExpr, hk]; congr 1
          · simp only [V, envSet_ne _ h23.symm, hm, Int.toNat_natCast]; omega)
        le_rfl
    exact detSpecC_weaken
      (detSpecC_seq hb1 hb2
        (fun _ _ _ ⟨k, m, hm2, hmn, hkn, hlog, _, hk', hm'⟩ _ => ⟨k, m, hm2, hmn, hkn, hlog, hk', hm'⟩)
        (fun env env₁ env₂ _ ⟨k, m, hm2, _, _, _, hm, _, hm1⟩ ⟨hI', _⟩ _ hfr2 => by
          refine ⟨hI', ?_⟩
          have htmp2 : env₂ rTmp = .int (m / 2 : ℕ) := by
            rw [hfr2 rTmp (by simp [Stmt.mods, h23.symm]), hm1]
          simp only [V, hm, htmp2, Int.toNat_natCast]; omega))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
  have hinit1 : DetSpecC (.assign rOut (.const 0))
      (fun env => env rVal = .int n)
      (fun _ env' => env' rVal = .int n ∧ env' rOut = .int 0) 2 := by
    refine detSpecC_weaken (detSpecC_assign rOut (.const 0) _ 2 (fun _ _ => by simp [evalExpr, h0c]))
      (fun _ h => h)
      (fun env env' hv heq _ => by subst heq; exact ⟨by rwa [envSet_ne _ h12], by simp [evalExpr]⟩)
      le_rfl
  have hinit2 : DetSpecC (.assign rTmp (.var rVal))
      (fun env => env rVal = .int n ∧ env rOut = .int 0)
      (fun _ env' => Inv env') (n + 2) := by
    refine detSpecC_weaken (detSpecC_assign rTmp (.var rVal) _ (n + 2) (fun env ⟨hv, _⟩ => by
        simp only [evalExpr, hv]; exact hnB))
      (fun _ h => h)
      (fun env env' ⟨hv, ho⟩ heq _ => by
        subst heq
        exact ⟨0, n, hn, le_rfl, Nat.zero_le n, by omega, by rwa [envSet_ne _ h23],
          by simp [envSet_self, evalExpr, hv]⟩)
      le_rfl
  refine detSpecC_weaken
    (detSpecC_seq hinit1 (detSpecC_seq hinit2 hloop (fun _ _ _ hp _ => hp)
      (fun _ _ _ _ _ hp2 _ _ => hp2))
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp2 _ _ => hp2))
    (fun _ h => h)
    (fun _ env' _ ⟨⟨k, m, hm1, _, _, hlog, hk, hm⟩, hcond⟩ _ => by
      have hc := (hcond_eval env' m hm).1
      rw [hcond] at hc
      have hm_lt : m < 2 := by
        have : ¬ (2 ≤ m) := by simpa using hc.symm
        omega
      have hm_eq : m = 1 := by omega
      subst hm_eq
      simp only [Nat.log_one_right, add_zero] at hlog
      rwa [hlog] at hk)
    (by nlinarith)

/-- Append `xs.reverse` onto `rDst` using scratch counter `rI` (`rSrc` read-only). -/
def appendRevProg (rSrc rDst rI : ℕ) : DetProg :=
  .seq (.assign rI (.len (.var rSrc)))
    (.while (.le (.const 1) (.var rI))
      (.seq (.assign rI (.sub (.var rI) (.const 1)))
        (.assign rDst (.push (.var rDst) (.get (.var rSrc) (.var rI))))))

lemma appendRevProg_mods (rSrc rDst rI : ℕ) :
    (appendRevProg rSrc rDst rI).mods ⊆ {rDst, rI} := by
  intro r hr
  simp only [appendRevProg, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert] at hr ⊢
  tauto

lemma appendRevProg_spec {rSrc rDst rI : ℕ} (h12 : rSrc ≠ rDst) (h13 : rSrc ≠ rI)
    (h23 : rDst ≠ rI) (xs ds : List Val) :
    DetSpecC (appendRevProg rSrc rDst rI)
      (fun env => env rSrc = .arr xs ∧ env rDst = .arr ds)
      (fun _ env' => env' rDst = .arr (ds ++ xs.reverse))
      (xs.length * (6 * (Val.arr xs).bitLen + 4 * (Val.arr ds).bitLen + 6 * xs.length + 30) +
        4 * (Val.arr xs).bitLen + 2 * xs.length + 20) := by
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  set Sx := (Val.arr xs).bitLen
  set Sd := (Val.arr ds).bitLen
  set Inv : (ℕ → Val) → Prop := fun env =>
    ∃ i : ℕ, i ≤ xs.length ∧ env rSrc = .arr xs ∧ env rI = .int i ∧
      env rDst = .arr (ds ++ (xs.drop i).reverse)
  set V : (ℕ → Val) → ℕ := fun env =>
    match env rI with | .int z => z.toNat | _ => 0
  have hdst_bitLen : ∀ i, i ≤ xs.length →
      (Val.arr (ds ++ (xs.drop i).reverse)).bitLen ≤ Sd + Sx := by
    intro i _
    have hdrop : ((xs.drop i).reverse.map fun x => 1 + x.bitLen).sum ≤
        (xs.map fun x => 1 + x.bitLen).sum := by
      rw [List.map_reverse, List.sum_reverse]
      conv_rhs => rw [← List.take_append_drop i xs]
      simp only [List.map_append, List.sum_append]
      omega
    simp only [Val.bitLen_arr, List.map_append, List.sum_append, Sd, Sx] at hdrop ⊢
    omega
  have hcond_eval : ∀ (env : ℕ → Val) (i : ℕ), env rI = .int i →
      (evalExpr env (.le (.const 1) (.var rI))).1.toBool = decide (1 ≤ i) ∧
      (evalExpr env (.le (.const 1) (.var rI))).2 = 2 * (Val.int i).bitLen + 6 := by
    intro env i hi
    simp only [evalExpr, hi, h1c, h1b]
    constructor
    · split_ifs with h
      · have : 1 ≤ i := by omega
        simp [this]
      · have : ¬ (1 ≤ i) := by omega
        simp [this]
    · omega
  have hloop : DetSpecC (.while (.le (.const 1) (.var rI))
      (.seq (.assign rI (.sub (.var rI) (.const 1)))
        (.assign rDst (.push (.var rDst) (.get (.var rSrc) (.var rI))))))
      Inv (fun _ env' => Inv env' ∧ (evalExpr env' (.le (.const 1) (.var rI))).1.toBool = false)
      (xs.length * (6 * Sx + 4 * Sd + 6 * xs.length + 28) + 2 * xs.length + 12) := by
    refine detSpecC_weaken (detSpecC_while (.le (.const 1) (.var rI)) _ Inv V xs.length
      (6 * Sx + 4 * Sd + 4 * xs.length + 16) (2 * xs.length + 12) (2 * xs.length + 12)
      (fun env ⟨i, hix, _, hi, _⟩ => by simp [V, hi]; exact hix)
      ?_
      (fun env ⟨i, hix, _, hi, _⟩ _ => by
        have hc := (hcond_eval env i hi).2
        have hiB := bitLen_int_nat_le hix
        omega)
      (fun env ⟨i, hix, _, hi, _⟩ _ => by
        have hc := (hcond_eval env i hi).2
        have hiB := bitLen_int_nat_le hix
        omega))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by nlinarith)
    have hb1 : DetSpecC (.assign rI (.sub (.var rI) (.const 1)))
        (fun env => Inv env ∧ (evalExpr env (.le (.const 1) (.var rI))).1.toBool = true)
        (fun env env' => ∃ j : ℕ, j < xs.length ∧ env rI = .int (j + 1 : ℕ) ∧
          env' rSrc = .arr xs ∧ env' rI = .int j ∧
          env' rDst = .arr (ds ++ (xs.drop (j + 1)).reverse))
        (2 * xs.length + 10) := by
      refine detSpecC_weaken (detSpecC_assign rI (.sub (.var rI) (.const 1)) _
        (2 * xs.length + 10) (fun env ⟨⟨i, hix, _, hi, _⟩, _⟩ => by
          have hiB := bitLen_int_nat_le hix
          simp only [evalExpr, hi, h1c, h1b]; omega))
        (fun _ h => h)
        (fun env env' ⟨⟨i, hix, hx, hi, hd⟩, hcond⟩ heq _ => by
          have hc := (hcond_eval env i hi).1
          rw [hcond] at hc
          have hi1 : 1 ≤ i := by simpa using hc.symm
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          subst heq
          refine ⟨j, by omega, hi, by rwa [envSet_ne _ h13], ?_, by rwa [envSet_ne _ h23]⟩
          simp only [envSet_self, evalExpr, hi]
          congr 1; omega)
        le_rfl
    have hb2 : DetSpecC (.assign rDst (.push (.var rDst) (.get (.var rSrc) (.var rI))))
        (fun env => ∃ j : ℕ, j < xs.length ∧ env rSrc = .arr xs ∧ env rI = .int j ∧
          env rDst = .arr (ds ++ (xs.drop (j + 1)).reverse))
        (fun env env' => Inv env' ∧ env' rI = env rI)
        (6 * Sx + 4 * Sd + 2 * xs.length + 5) := by
      refine detSpecC_weaken (detSpecC_assign rDst
        (.push (.var rDst) (.get (.var rSrc) (.var rI))) _
        (6 * Sx + 4 * Sd + 2 * xs.length + 5) (fun env ⟨j, hj, hx, hi, hd⟩ => by
          have hgetB := Val.bitLen_getD_le xs j
          have hdstB := hdst_bitLen (j + 1) (by omega)
          have hjB : (Val.int j).bitLen ≤ xs.length + 2 := bitLen_int_nat_le (le_of_lt hj)
          simp only [evalExpr, hx, hi, hd, Int.toNat_natCast]
          omega))
        (fun _ h => h)
        (fun env env' ⟨j, hj, hx, hi, hd⟩ heq _ => by
          subst heq
          refine ⟨⟨j, by omega, by rwa [envSet_ne _ h12], by rwa [envSet_ne _ h23.symm], ?_⟩,
            by rw [envSet_ne _ h23.symm]⟩
          simp only [envSet_self, evalExpr, hx, hi, hd, Int.toNat_natCast,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          congr 1
          rw [List.drop_eq_getElem_cons hj, List.reverse_cons, List.append_assoc])
        le_rfl
    exact detSpecC_weaken
      (detSpecC_seq hb1 hb2
        (fun _ _ _ ⟨j, hj, _, hx', hi', hd'⟩ _ => ⟨j, hj, hx', hi', hd'⟩)
        (fun env env₁ env₂ _ ⟨j, _, hi, _, hi1, _⟩ ⟨hI', hi2⟩ _ _ => by
          refine ⟨hI', ?_⟩
          simp only [V, hi, hi2, hi1, Int.toNat_natCast]; omega))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
  have hinit : DetSpecC (.assign rI (.len (.var rSrc)))
      (fun env => env rSrc = .arr xs ∧ env rDst = .arr ds)
      (fun _ env' => Inv env') (2 * Sx) := by
    refine detSpecC_weaken (detSpecC_assign rI (.len (.var rSrc)) _ (2 * Sx) (fun env ⟨hx, _⟩ => by
        simp only [evalExpr, hx, Sx]; omega))
      (fun _ h => h)
      (fun env env' ⟨hx, hd⟩ heq _ => by
        subst heq
        exact ⟨xs.length, le_rfl, by rwa [envSet_ne _ h13], by simp [envSet_self, evalExpr, hx],
          by simp [envSet_ne _ h23, hd]⟩)
      le_rfl
  refine detSpecC_weaken
    (detSpecC_seq hinit hloop (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp2 _ _ => hp2))
    (fun _ h => h)
    (fun _ env' _ ⟨⟨i, _, _, hi, hd⟩, hcond⟩ _ => by
      have hc := (hcond_eval env' i hi).1
      rw [hcond] at hc
      have hi0 : i = 0 := by
        have : ¬ (1 ≤ i) := by simpa using hc.symm
        omega
      subst hi0
      simpa using hd)
    (by nlinarith)

/-! ## Section 8: `DetRun`, `forRangeProg`, and array-builder helpers -/

/-- Pointwise constant-bound deterministic Hoare specification (postcondition independent of
the initial environment). -/
def DetRun (P : DetProg) (Pre Post : (ℕ → Val) → Prop) (B : ℕ) : Prop :=
  DetSpecC P Pre (fun _ env' => Post env') B

lemma detRun_weaken {P : DetProg} {Pre Pre' Post Post' : (ℕ → Val) → Prop} {B B' : ℕ}
    (h : DetRun P Pre Post B)
    (hPre : ∀ env, Pre' env → Pre env)
    (hPost : ∀ env env', Pre' env → Post env' → (∀ r ∉ P.mods, env' r = env r) → Post' env')
    (hB : B ≤ B') : DetRun P Pre' Post' B' :=
  detSpecC_weaken h hPre hPost hB

lemma detRun_skip (P : (ℕ → Val) → Prop) : DetRun .skip P P 1 :=
  detSpecC_weaken (detSpecC_skip P) (fun _ h => h) (fun _ _ hp heq _ => heq ▸ hp) le_rfl

private lemma detRun_cost_le {P : DetProg} {Pre Post : (ℕ → Val) → Prop} {B B' : ℕ}
    (h : DetRun P Pre Post B) (hB : B ≤ B') : DetRun P Pre Post B' :=
  detRun_weaken h (fun _ h => h) (fun _ _ _ hp _ => hp) hB

lemma detRun_assign (dst : ℕ) (e : Expr) (Pre Post : (ℕ → Val) → Prop) (B : ℕ)
    (hE : ∀ env, Pre env → (evalExpr env e).2 ≤ B)
    (hPost : ∀ env, Pre env → Post (envSet env dst (evalExpr env e).1)) :
    DetRun (.assign dst e) Pre Post B :=
  detSpecC_weaken (detSpecC_assign dst e Pre B hE) (fun _ h => h)
    (fun env env' hP heq _ => heq ▸ hPost env hP) le_rfl

lemma detRun_seq {s₁ s₂ : DetProg} {Pre Mid Post : (ℕ → Val) → Prop} {B₁ B₂ : ℕ}
    (h₁ : DetRun s₁ Pre Mid B₁) (h₂ : DetRun s₂ Mid Post B₂) :
    DetRun (.seq s₁ s₂) Pre Post (1 + B₁ + B₂) :=
  detSpecC_seq h₁ h₂ (fun _ _ _ hm _ => hm) (fun _ _ _ _ _ hp _ _ => hp)

lemma detRun_seq_frame {s₁ s₂ : DetProg} {Pre Mid Pre₂ Post₂ Post : (ℕ → Val) → Prop}
    {B₁ B₂ : ℕ}
    (h₁ : DetRun s₁ Pre Mid B₁) (h₂ : DetRun s₂ Pre₂ Post₂ B₂)
    (hMid : ∀ env env₁, Pre env → Mid env₁ → (∀ r ∉ s₁.mods, env₁ r = env r) → Pre₂ env₁)
    (hPost : ∀ env env₁ env₂, Pre env → Mid env₁ → Post₂ env₂ →
      (∀ r ∉ s₁.mods, env₁ r = env r) → (∀ r ∉ s₂.mods, env₂ r = env₁ r) → Post env₂) :
    DetRun (.seq s₁ s₂) Pre Post (1 + B₁ + B₂) :=
  detSpecC_seq h₁ h₂ hMid hPost

lemma detRun_assign_seq {dst : ℕ} {e : Expr} {s : DetProg}
    {Pre Mid Post : (ℕ → Val) → Prop} {B₁ B₂ : ℕ}
    (hE : ∀ env, Pre env → (evalExpr env e).2 ≤ B₁)
    (hM : ∀ env, Pre env → Mid (envSet env dst (evalExpr env e).1))
    (hS : DetRun s Mid Post B₂) :
    DetRun (.seq (.assign dst e) s) Pre Post (1 + B₁ + B₂) :=
  detRun_seq (detRun_assign dst e Pre Mid B₁ hE hM) hS

lemma detRun_ite {cond : Expr} {t f : DetProg} {Pre Post : (ℕ → Val) → Prop}
    {Cg Bt Bf : ℕ}
    (hCg : ∀ env, Pre env → (evalExpr env cond).2 ≤ Cg)
    (ht : DetRun t (fun env => Pre env ∧ (evalExpr env cond).1.toBool = true) Post Bt)
    (hf : DetRun f (fun env => Pre env ∧ (evalExpr env cond).1.toBool = false) Post Bf) :
    DetRun (.ite cond t f) Pre Post (Cg + max Bt Bf) :=
  detSpecC_ite hCg ht hf

lemma detRun_frame {P : DetProg} {Pre Post F : (ℕ → Val) → Prop} {B : ℕ}
    (h : DetRun P Pre Post B)
    (hF : ∀ env env', (∀ r ∉ P.mods, env' r = env r) → F env → F env') :
    DetRun P (fun env => Pre env ∧ F env) (fun env => Post env ∧ F env) B :=
  detSpecC_weaken h (fun _ hp => hp.1)
    (fun env env' hp hpost hfr => ⟨hpost, hF env env' hfr hp.2⟩) le_rfl

/-- Standard counting loop `rI := 0; while (rI < rN) { body; rI := rI + 1 }`. -/
def forRangeProg (rI rN : ℕ) (body : DetProg) : DetProg :=
  .seq (.assign rI (.const 0))
    (.while (eLt (.var rI) (.var rN))
      (.seq body (.assign rI (.add (.var rI) (.const 1)))))

lemma forRangeProg_mods (rI rN : ℕ) (body : DetProg) :
    (forRangeProg rI rN body).mods = {rI} ∪ body.mods := by
  ext r
  simp only [forRangeProg, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
  tauto

lemma detRun_forRange {rI rN : ℕ} (hIN : rI ≠ rN) {body : DetProg}
    (hI : rI ∉ body.mods) (hN : rN ∉ body.mods)
    (n : ℕ) (Inv : ℕ → (ℕ → Val) → Prop) (B_body : ℕ)
    (hInv_rI : ∀ i env v, Inv i env → Inv i (envSet env rI v))
    (hBody : ∀ i, i < n →
      DetRun body (fun env => Inv i env ∧ env rI = .int i ∧ env rN = .int n)
        (Inv (i + 1)) B_body) :
    DetRun (forRangeProg rI rN body)
      (fun env => Inv 0 env ∧ env rN = .int n)
      (fun env' => Inv n env' ∧ env' rN = .int n)
      (n * (B_body + 8 * n + 40) + 6 * n + 35) := by
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have hnB : (Val.int n).bitLen ≤ n + 2 := bitLen_int_nat_le le_rfl
  set LInv : (ℕ → Val) → Prop := fun env =>
    ∃ i, i ≤ n ∧ Inv i env ∧ env rI = .int i ∧ env rN = .int n
  set V : (ℕ → Val) → ℕ := fun env =>
    match env rI with | .int z => n - z.toNat | _ => 0
  have hstep : DetSpecC (.seq body (.assign rI (.add (.var rI) (.const 1))))
      (fun env => LInv env ∧ (evalExpr env (eLt (.var rI) (.var rN))).1.toBool = true)
      (fun env env' => LInv env' ∧ V env' < V env)
      (B_body + 2 * n + 14) := by
    intro env ⟨⟨i, hin, hIi, hi, hn⟩, hcond⟩
    have hlt := (evalExpr_eLt_nat env rI rN i n hi hn).1
    rw [hcond] at hlt
    have hilt : i < n := by simpa using hlt.symm
    have hb := hBody i hilt
    have hinc : DetSpecC (.assign rI (.add (.var rI) (.const 1)))
        (fun e => Inv (i + 1) e ∧ e rI = .int i ∧ e rN = .int n)
        (fun _ e' => LInv e' ∧ V e' < n - i)
        (2 * n + 12) := by
      refine detSpecC_weaken (detSpecC_assign rI (.add (.var rI) (.const 1))
        (fun e => Inv (i + 1) e ∧ e rI = .int i ∧ e rN = .int n) (2 * n + 12)
        (fun e ⟨_, hei, _⟩ => by
          have hiB : (Val.int i).bitLen ≤ n + 2 := bitLen_int_nat_le (le_of_lt hilt)
          simp only [evalExpr, hei, h1c, h1b]; omega))
        (fun _ h => h)
        (fun e e' ⟨hI1, hei, hen⟩ heq _ => by
          subst heq
          refine ⟨⟨i + 1, by omega, hInv_rI (i + 1) e _ hI1, ?_, by rwa [envSet_ne _ hIN.symm]⟩, ?_⟩
          · simp only [envSet_self, evalExpr, hei]; congr 1
          · simp only [V, envSet_self, evalExpr, hei]
            have : ((i : ℤ) + 1).toNat = i + 1 := by omega
            rw [this]; omega)
        le_rfl
    have hseq := detSpecC_seq hb hinc
      (fun e e₁ ⟨_, hei, hen⟩ hI1 hfr =>
        ⟨hI1, by rw [hfr rI hI, hei], by rw [hfr rN hN, hen]⟩)
      (fun _ _ _ _ _ hp _ _ => hp)
    obtain ⟨m, hd, ⟨hLI', hVlt⟩, hfr, hcost⟩ := hseq env ⟨hIi, hi, hn⟩
    dsimp only at hcost
    refine ⟨m, hd, ⟨hLI', ?_⟩, hfr, by dsimp only; omega⟩
    have hVe : V env = n - i := by simp [V, hi]
    omega
  have hloop : DetSpecC (.while (eLt (.var rI) (.var rN))
      (.seq body (.assign rI (.add (.var rI) (.const 1)))))
      LInv
      (fun _ env' => LInv env' ∧ (evalExpr env' (eLt (.var rI) (.var rN))).1.toBool = false)
      (n * (B_body + 8 * n + 40) + 6 * n + 25) := by
    refine detSpecC_weaken (detSpecC_while (eLt (.var rI) (.var rN)) _ LInv V n
      (B_body + 2 * n + 14) (6 * n + 25) (6 * n + 25)
      (fun env ⟨i, _, _, hi, _⟩ => by simp [V, hi])
      hstep
      (fun env ⟨i, hin, _, hi, hn⟩ _ => by
        have hc := (evalExpr_eLt_nat env rI rN i n hi hn).2
        have hiB := bitLen_int_nat_le hin
        omega)
      (fun env ⟨i, hin, _, hi, hn⟩ _ => by
        have hc := (evalExpr_eLt_nat env rI rN i n hi hn).2
        have hiB := bitLen_int_nat_le hin
        omega))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by nlinarith)
  have hinit : DetRun (.assign rI (.const 0))
      (fun env => Inv 0 env ∧ env rN = .int n) LInv 2 :=
    detRun_assign rI (.const 0) _ _ 2
      (fun _ _ => by simp [evalExpr, h0c])
      (fun env ⟨hI0, hn⟩ =>
        ⟨0, Nat.zero_le n, hInv_rI 0 env _ hI0, by simp [evalExpr], by rwa [envSet_ne _ hIN.symm]⟩)
  refine detRun_weaken (detRun_seq hinit hloop) (fun _ h => h)
    (fun _ env' _ ⟨⟨i, hin, hIi, hi, hn⟩, hcond⟩ _ => by
      have hlt := (evalExpr_eLt_nat env' rI rN i n hi hn).1
      rw [hcond] at hlt
      have hne : ¬ (i < n) := by simpa using hlt.symm
      have heq : i = n := by omega
      subst heq
      exact ⟨hIi, hn⟩)
    (by omega)

/-! ### Inline array-construction expressions `eArr2`, `eArr3`, `eArr4` -/

/-- Construct a 2-element array `[e₁, e₂]`. -/
def eArr2 (e₁ e₂ : Expr) : Expr := .push (.push .emptyArr e₁) e₂

/-- Construct a 3-element array `[e₁, e₂, e₃]`. -/
def eArr3 (e₁ e₂ e₃ : Expr) : Expr := .push (eArr2 e₁ e₂) e₃

/-- Construct a 4-element array `[e₁, e₂, e₃, e₄]`. -/
def eArr4 (e₁ e₂ e₃ e₄ : Expr) : Expr := .push (eArr3 e₁ e₂ e₃) e₄

lemma evalExpr_eArr2 (env : ℕ → Val) (e₁ e₂ : Expr) :
    (evalExpr env (eArr2 e₁ e₂)).1 = .arr [(evalExpr env e₁).1, (evalExpr env e₂).1] ∧
    (evalExpr env (eArr2 e₁ e₂)).2 ≤
      (evalExpr env e₁).2 + (evalExpr env e₂).2 +
        2 * (evalExpr env e₁).1.bitLen + (evalExpr env e₂).1.bitLen + 5 := by
  simp only [eArr2, evalExpr, List.nil_append, List.cons_append, Val.bitLen_arr,
    List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero]
  exact ⟨trivial, by omega⟩

lemma evalExpr_eArr3 (env : ℕ → Val) (e₁ e₂ e₃ : Expr) :
    (evalExpr env (eArr3 e₁ e₂ e₃)).1 =
      .arr [(evalExpr env e₁).1, (evalExpr env e₂).1, (evalExpr env e₃).1] ∧
    (evalExpr env (eArr3 e₁ e₂ e₃)).2 ≤
      (evalExpr env e₁).2 + (evalExpr env e₂).2 + (evalExpr env e₃).2 +
        3 * (evalExpr env e₁).1.bitLen + 2 * (evalExpr env e₂).1.bitLen +
        (evalExpr env e₃).1.bitLen + 10 := by
  have h2 := evalExpr_eArr2 env e₁ e₂
  simp only [eArr3, evalExpr, h2.1, List.cons_append, List.nil_append, Val.bitLen_arr,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact ⟨trivial, by omega⟩

lemma evalExpr_eArr4 (env : ℕ → Val) (e₁ e₂ e₃ e₄ : Expr) :
    (evalExpr env (eArr4 e₁ e₂ e₃ e₄)).1 =
      .arr [(evalExpr env e₁).1, (evalExpr env e₂).1, (evalExpr env e₃).1, (evalExpr env e₄).1] ∧
    (evalExpr env (eArr4 e₁ e₂ e₃ e₄)).2 ≤
      (evalExpr env e₁).2 + (evalExpr env e₂).2 + (evalExpr env e₃).2 + (evalExpr env e₄).2 +
        4 * (evalExpr env e₁).1.bitLen + 3 * (evalExpr env e₂).1.bitLen +
        2 * (evalExpr env e₃).1.bitLen + (evalExpr env e₄).1.bitLen + 16 := by
  have h3 := evalExpr_eArr3 env e₁ e₂ e₃
  simp only [eArr4, evalExpr, h3.1, List.cons_append, List.nil_append, Val.bitLen_arr,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact ⟨trivial, by omega⟩

/-! ### Unconditional `evalExpr` cost projection lemmas -/

private lemma evalExpr_cost_var (env : ℕ → Val) (r : ℕ) :
    (evalExpr env (.var r)).2 = (env r).bitLen := rfl

private lemma evalExpr_cost_const (env : ℕ → Val) (z : ℤ) :
    (evalExpr env (.const z)).2 = z.natAbs.size + 2 := rfl

private lemma evalExpr_cost_emptyArr (env : ℕ → Val) :
    (evalExpr env .emptyArr).2 = 1 := rfl

private lemma evalExpr_cost_get (env : ℕ → Val) (e₁ e₂ : Expr) :
    (evalExpr env (.get e₁ e₂)).2 =
      (evalExpr env e₁).2 + (evalExpr env e₂).2 +
        (evalExpr env e₁).1.bitLen + (evalExpr env e₂).1.bitLen := by
  simp only [evalExpr]; cases (evalExpr env e₁).1 <;> cases (evalExpr env e₂).1 <;> rfl

private lemma evalExpr_cost_push (env : ℕ → Val) (e₁ e₂ : Expr) :
    (evalExpr env (.push e₁ e₂)).2 =
      (evalExpr env e₁).2 + (evalExpr env e₂).2 +
        (evalExpr env e₁).1.bitLen + (evalExpr env e₂).1.bitLen := by
  simp only [evalExpr]; cases (evalExpr env e₁).1 <;> rfl

private lemma evalExpr_cost_set (env : ℕ → Val) (e₁ e₂ e₃ : Expr) :
    (evalExpr env (.set e₁ e₂ e₃)).2 =
      (evalExpr env e₁).2 + (evalExpr env e₂).2 + (evalExpr env e₃).2 +
        (evalExpr env e₁).1.bitLen + (evalExpr env e₂).1.bitLen + (evalExpr env e₃).1.bitLen := by
  simp only [evalExpr]; cases (evalExpr env e₁).1 <;> cases (evalExpr env e₂).1 <;> rfl

private lemma evalExpr_cost_len (env : ℕ → Val) (e₁ : Expr) :
    (evalExpr env (.len e₁)).2 = (evalExpr env e₁).2 + (evalExpr env e₁).1.bitLen := by
  simp only [evalExpr]; cases (evalExpr env e₁).1 <;> rfl

private lemma evalExpr_cost_add (env : ℕ → Val) (e₁ e₂ : Expr) :
    (evalExpr env (.add e₁ e₂)).2 =
      (evalExpr env e₁).2 + (evalExpr env e₂).2 +
        (evalExpr env e₁).1.bitLen + (evalExpr env e₂).1.bitLen := by
  simp only [evalExpr]; cases (evalExpr env e₁).1 <;> cases (evalExpr env e₂).1 <;> rfl

private lemma evalExpr_cost_eq (env : ℕ → Val) (e₁ e₂ : Expr) :
    (evalExpr env (.eq e₁ e₂)).2 =
      (evalExpr env e₁).2 + (evalExpr env e₂).2 +
        (evalExpr env e₁).1.bitLen + (evalExpr env e₂).1.bitLen := rfl

private lemma evalExpr_cost_sub (env : ℕ → Val) (e₁ e₂ : Expr) :
    (evalExpr env (.sub e₁ e₂)).2 =
      (evalExpr env e₁).2 + (evalExpr env e₂).2 +
        (evalExpr env e₁).1.bitLen + (evalExpr env e₂).1.bitLen := by
  simp only [evalExpr]; cases (evalExpr env e₁).1 <;> cases (evalExpr env e₂).1 <;> rfl

private lemma evalExpr_cost_mul (env : ℕ → Val) (e₁ e₂ : Expr) :
    (evalExpr env (.mul e₁ e₂)).2 =
      (evalExpr env e₁).2 + (evalExpr env e₂).2 +
        (evalExpr env e₁).1.bitLen * (evalExpr env e₂).1.bitLen := by
  simp only [evalExpr]; cases (evalExpr env e₁).1 <;> cases (evalExpr env e₂).1 <;> rfl

private lemma evalExpr_cost_div (env : ℕ → Val) (e₁ e₂ : Expr) :
    (evalExpr env (.div e₁ e₂)).2 =
      (evalExpr env e₁).2 + (evalExpr env e₂).2 +
        (evalExpr env e₁).1.bitLen * (evalExpr env e₂).1.bitLen := by
  simp only [evalExpr]; cases (evalExpr env e₁).1 <;> cases (evalExpr env e₂).1 <;> rfl

private lemma evalExpr_cost_mod (env : ℕ → Val) (e₁ e₂ : Expr) :
    (evalExpr env (.mod e₁ e₂)).2 =
      (evalExpr env e₁).2 + (evalExpr env e₂).2 +
        (evalExpr env e₁).1.bitLen * (evalExpr env e₂).1.bitLen := by
  simp only [evalExpr]; cases (evalExpr env e₁).1 <;> cases (evalExpr env e₂).1 <;> rfl

private lemma evalExpr_val_var (env : ℕ → Val) (r : ℕ) : (evalExpr env (.var r)).1 = env r := rfl
private lemma evalExpr_val_const (env : ℕ → Val) (z : ℤ) : (evalExpr env (.const z)).1 = .int z := rfl
private lemma evalExpr_val_emptyArr (env : ℕ → Val) : (evalExpr env .emptyArr).1 = .arr [] := rfl
private lemma evalExpr_val_get (env : ℕ → Val) (e₁ e₂ : Expr) :
    (evalExpr env (.get e₁ e₂)).1 =
      match (evalExpr env e₁).1, (evalExpr env e₂).1 with
      | .arr xs, .int z => xs.getD z.toNat (.int 0)
      | _, _ => .int 0 := by
  simp only [evalExpr]; cases (evalExpr env e₁).1 <;> cases (evalExpr env e₂).1 <;> rfl

/-! ## Section 9: `BitWhile` evaluators for `Form`, `CGate`, `wordTable`, and `decoder` -/

/-! ### Helper lemmas connecting `ZMod 2` sums to integer mod-2 updates -/

private lemma valOfBool_decide_eq_one (z : ZMod 2) :
    valOfBool (decide (z = 1)) = .int (z.val : ℤ) := by
  rcases zmod2_cases z with rfl | rfl <;> rfl

private lemma zmod2_add_bv_val (a : ZMod 2) (b : Bool) :
    ((a.val : ℤ) + (if b then 1 else 0)) % 2 = ((a + bv b).val : ℤ) := by
  rcases zmod2_cases a with rfl | rfl <;> cases b <;> decide

private lemma zmod2_add_mul_bv_val (a : ZMod 2) (b₁ b₂ : Bool) :
    ((a.val : ℤ) + (if b₁ then 1 else 0) * (if b₂ then 1 else 0)) % 2 =
      ((a + bv b₁ * bv b₂).val : ℤ) := by
  rcases zmod2_cases a with rfl | rfl <;> cases b₁ <;> cases b₂ <;> decide

private lemma zmod2_add_q_mul_val (a q : ZMod 2) (b₁ b₂ : Bool) :
    ((a.val : ℤ) + (q.val : ℤ) * (if b₁ then 1 else 0) * (if b₂ then 1 else 0)) % 2 =
      ((a + q * bv b₁ * bv b₂).val : ℤ) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases q with rfl | rfl <;>
    cases b₁ <;> cases b₂ <;> decide

private lemma zmod2_add_qsum_mul_val (a q₁ q₂ : ZMod 2) (b : Bool) :
    ((a.val : ℤ) + ((q₁.val : ℤ) + (q₂.val : ℤ)) * (if b then 1 else 0)) % 2 =
      ((a + (q₁ + q₂) * bv b).val : ℤ) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases q₁ with rfl | rfl <;>
    rcases zmod2_cases q₂ with rfl | rfl <;> cases b <;> decide

private lemma bitLen_zmod2_val_le (z : ZMod 2) : (Val.int (z.val : ℤ)).bitLen ≤ 3 := by
  rcases zmod2_cases z with rfl | rfl <;> decide

private lemma valOfList_getD {α : Type*} (enc : α → Val) (xs : List α) (i : ℕ) (hi : i < xs.length) :
    (xs.map enc).getD i (.int 0) = enc (xs[i]'hi) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hi), Option.getD_some,
    List.getElem_map]

private lemma valOfFinVec_getD {α : Type*} {n : ℕ} (enc : α → Val) (f : Fin n → α)
    (i : ℕ) (hi : i < n) :
    ((List.ofFn f).map enc).getD i (.int 0) = enc (f ⟨i, hi⟩) := by
  rw [valOfList_getD _ _ i (by simp [hi]), List.getElem_ofFn]

private lemma valOfBitList_getD (bs : List Bool) (i : ℕ) (hi : i < bs.length) :
    (bs.map valOfBool).getD i (.int 0) = valOfBool (bs[i]'hi) :=
  valOfList_getD valOfBool bs i hi

private lemma length_le_bitLen_of_arr (xs : List Val) : xs.length ≤ (Val.arr xs).bitLen := by
  have := Val.two_mul_length_add_one_le_bitLen xs
  omega

/-! ### `evalFormProg`: evaluates any `Form R` on an observed bit-list -/

/-- Evaluates `env 22 = formValOf rIdx f` on `env 11 = valOfBitList bs`, writing
`valOfBool (f.eval r)` into register `23`. Modifies only registers `23..29`. -/
def evalFormProg : DetProg :=
  seqL [
    .assign 23 (.get (.var 22) (.const 0)),
    .assign 24 (.get (.var 22) (.const 1)),
    .assign 25 (.len (.var 24)),
    forRangeProg 26 25 (seqL [
      .assign 27 (.get (.var 24) (.var 26)),
      .assign 28 (.get (.var 11) (.var 27)),
      .assign 23 (.mod (.add (.var 23) (.var 28)) (.const 2))
    ]),
    .assign 24 (.get (.var 22) (.const 2)),
    .assign 25 (.len (.var 24)),
    forRangeProg 26 25 (seqL [
      .assign 27 (.get (.var 24) (.var 26)),
      .assign 28 (.get (.var 11) (.get (.var 27) (.const 0))),
      .assign 29 (.get (.var 11) (.get (.var 27) (.const 1))),
      .assign 28 (.mul (.var 28) (.var 29)),
      .assign 23 (.mod (.add (.var 23) (.var 28)) (.const 2))
    ])
  ]

lemma evalFormProg_mods : evalFormProg.mods ⊆ {23, 24, 25, 26, 27, 28, 29} := by
  intro r hr
  simp only [evalFormProg, seqL, forRangeProg, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert] at hr ⊢
  omega

lemma evalFormProg_spec {R : Type*} (rIdx : R → ℕ) (f : Form R)
    (bs : List Bool) (r : Bits R)
    (hmatch : ∀ x : R, ∃ hlt : rIdx x < bs.length, bs[rIdx x]'hlt = r x)
    (B : ℕ) (hB4 : 4 ≤ B)
    (hFormB : (formValOf rIdx f).bitLen ≤ B)
    (hBitsB : (valOfBitList bs).bitLen ≤ 4 * B) :
    DetRun evalFormProg
      (fun env => env 22 = formValOf rIdx f ∧ env 11 = valOfBitList bs)
      (fun env' => env' 23 = valOfBool (f.eval r))
      (1000 * B ^ 2) := by
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h0b : (Val.int 0).bitLen = 2 := by decide
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have h2c : ((2 : ℤ).natAbs.size + 2) = 4 := by decide
  have h2b : (Val.int 2).bitLen = 4 := by decide
  set linVal := valOfList (fun i => valOfNat (rIdx i)) f.lin with hlinVal
  set quadVal := valOfList (fun p => valOfPair (valOfNat (rIdx p.1)) (valOfNat (rIdx p.2))) f.quad with hquadVal
  have hlinB : linVal.bitLen ≤ B := by
    simp only [formValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, ← hlinVal] at hFormB
    omega
  have hquadB : quadVal.bitLen ≤ B := by
    simp only [formValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, ← hquadVal] at hFormB
    omega
  have hlinLen : f.lin.length ≤ B := by
    have := length_le_bitLen_of_arr (f.lin.map fun i => valOfNat (rIdx i))
    simp only [List.length_map] at this
    exact le_trans this hlinB
  have hquadLen : f.quad.length ≤ B := by
    have := length_le_bitLen_of_arr (f.quad.map fun p => valOfPair (valOfNat (rIdx p.1)) (valOfNat (rIdx p.2)))
    simp only [List.length_map] at this
    exact le_trans this hquadB
  -- Linear loop
  set linSum : ℕ → ZMod 2 := fun i => bv f.const + ((f.lin.take i).map fun x => bv (r x)).sum
  set LinInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    env 22 = formValOf rIdx f ∧ env 11 = valOfBitList bs ∧ env 24 = linVal ∧
    env 23 = .int ((linSum i).val : ℤ)
  have hlinLoop : DetRun
      (forRangeProg 26 25 (seqL [
        .assign 27 (.get (.var 24) (.var 26)),
        .assign 28 (.get (.var 11) (.var 27)),
        .assign 23 (.mod (.add (.var 23) (.var 28)) (.const 2))
      ]))
      (fun env => LinInv 0 env ∧ env 25 = .int f.lin.length)
      (fun env' => LinInv f.lin.length env' ∧ env' 25 = .int f.lin.length)
      (f.lin.length * (16 * B + 120 + 8 * f.lin.length + 40) + 6 * f.lin.length + 35) := by
    refine detRun_forRange (by decide) (by simp [seqL, Stmt.mods]) (by simp [seqL, Stmt.mods])
      f.lin.length LinInv (16 * B + 120)
      (fun i env v ⟨h22, h11, h24, h23⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩)
      (fun i hi => ?_)
    have hiB : (Val.int i).bitLen ≤ B + 2 := bitLen_int_nat_le (le_trans (le_of_lt hi) hlinLen)
    set x := f.lin[i]'hi
    obtain ⟨hxlt, hxeq⟩ := hmatch x
    have hxB : (valOfNat (rIdx x)).bitLen ≤ B + 1 := by
      have := Val.bitLen_getD_le (f.lin.map fun y => valOfNat (rIdx y)) i
      rw [valOfList_getD _ f.lin i hi] at this
      exact le_trans this (Nat.add_le_add_right hlinB 1)
    refine detRun_weaken
      (detRun_assign_seq
        (Mid := fun e => LinInv i e ∧ e 27 = valOfNat (rIdx x))
        (B₁ := 4 * B + 6)
        (fun e ⟨⟨_, _, h24, _⟩, h26, _⟩ => by
          simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h24, h26]; omega)
        (fun e ⟨⟨h22, h11, h24, h23⟩, h26, _⟩ => by
          refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩, ?_⟩
          simp only [envSet_self, evalExpr, h24, h26, linVal, valOfList, Int.toNat_natCast]
          exact valOfList_getD _ f.lin i hi)
        (detRun_assign_seq
          (Mid := fun e => LinInv i e ∧ e 28 = valOfBool (r x))
          (B₁ := 10 * B + 4)
          (fun e ⟨⟨_, h11, _, _⟩, h27⟩ => by
            simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h11, h27]
            omega)
          (fun e ⟨⟨h22, h11, h24, h23⟩, h27⟩ => by
            refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩, ?_⟩
            simp only [envSet_self, evalExpr, h11, h27, valOfBitList, valOfList, valOfNat,
              Int.toNat_natCast]
            rw [valOfBitList_getD bs (rIdx x) hxlt, hxeq])
          (detRun_assign 23 (.mod (.add (.var 23) (.var 28)) (.const 2))
            (fun e => LinInv i e ∧ e 28 = valOfBool (r x)) (LinInv (i + 1)) 60
            (fun e ⟨⟨_, _, _, h23⟩, h28⟩ => by
              have hb1 := bitLen_zmod2_val_le (linSum i)
              have hb2 := bitLen_valOfBool_le (r x)
              have haddB : (Val.int ((linSum i).val + if r x then 1 else 0)).bitLen ≤ 4 := by
                rcases zmod2_cases (linSum i) with h | h <;> cases r x <;> simp [h] <;> decide
              simp only [evalExpr_cost_mod, evalExpr_cost_add, evalExpr_cost_var, evalExpr_cost_const,
                evalExpr_val_var, evalExpr_val_const, h23, h28, h2c, h2b]
              have hv : (evalExpr e (.add (.var 23) (.var 28))).1 =
                  Val.int ((linSum i).val + if r x then 1 else 0) := by
                simp [evalExpr, h23, h28, valOfBool]
              rw [hv]; omega)
            (fun e ⟨⟨h22, h11, h24, h23⟩, h28⟩ => by
              refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], ?_⟩
              simp only [envSet_self, evalExpr, h23, h28, valOfBool]
              rw [zmod2_add_bv_val]
              congr 2
              simp only [linSum, List.take_succ_eq_append_getElem hi, List.map_append,
                List.map_singleton, List.sum_append, List.sum_singleton, add_assoc]
              rfl))))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
  -- Quadratic loop
  set quadSum : ℕ → ZMod 2 := fun i =>
    linSum f.lin.length + ((f.quad.take i).map fun p => bv (r p.1) * bv (r p.2)).sum
  set QuadInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    env 22 = formValOf rIdx f ∧ env 11 = valOfBitList bs ∧ env 24 = quadVal ∧
    env 23 = .int ((quadSum i).val : ℤ)
  have hquadLoop : DetRun
      (forRangeProg 26 25 (seqL [
        .assign 27 (.get (.var 24) (.var 26)),
        .assign 28 (.get (.var 11) (.get (.var 27) (.const 0))),
        .assign 29 (.get (.var 11) (.get (.var 27) (.const 1))),
        .assign 28 (.mul (.var 28) (.var 29)),
        .assign 23 (.mod (.add (.var 23) (.var 28)) (.const 2))
      ]))
      (fun env => QuadInv 0 env ∧ env 25 = .int f.quad.length)
      (fun env' => QuadInv f.quad.length env' ∧ env' 25 = .int f.quad.length)
      (f.quad.length * (32 * B + 200 + 8 * f.quad.length + 40) + 6 * f.quad.length + 35) := by
    refine detRun_forRange (by decide) (by simp [seqL, Stmt.mods]) (by simp [seqL, Stmt.mods])
      f.quad.length QuadInv (32 * B + 200)
      (fun i env v ⟨h22, h11, h24, h23⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩)
      (fun i hi => ?_)
    have hiB : (Val.int i).bitLen ≤ B + 2 := bitLen_int_nat_le (le_trans (le_of_lt hi) hquadLen)
    set p := f.quad[i]'hi
    obtain ⟨hp1lt, hp1eq⟩ := hmatch p.1
    obtain ⟨hp2lt, hp2eq⟩ := hmatch p.2
    have hpValB : (valOfPair (valOfNat (rIdx p.1)) (valOfNat (rIdx p.2))).bitLen ≤ B + 1 := by
      have := Val.bitLen_getD_le
        (f.quad.map fun q => valOfPair (valOfNat (rIdx q.1)) (valOfNat (rIdx q.2))) i
      rw [valOfList_getD _ f.quad i hi] at this
      exact le_trans this (Nat.add_le_add_right hquadB 1)
    have hp1B : (valOfNat (rIdx p.1)).bitLen ≤ B := by
      simp only [bitLen_valOfPair] at hpValB; omega
    have hp2B : (valOfNat (rIdx p.2)).bitLen ≤ B := by
      simp only [bitLen_valOfPair] at hpValB; omega
    refine detRun_weaken
      (detRun_assign_seq
        (Mid := fun e => QuadInv i e ∧ e 27 = valOfPair (valOfNat (rIdx p.1)) (valOfNat (rIdx p.2)))
        (B₁ := 4 * B + 6)
        (fun e ⟨⟨_, _, h24, _⟩, h26, _⟩ => by
          simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h24, h26]; omega)
        (fun e ⟨⟨h22, h11, h24, h23⟩, h26, _⟩ => by
          refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩, ?_⟩
          simp only [envSet_self, evalExpr, h24, h26, quadVal, valOfList, Int.toNat_natCast]
          exact valOfList_getD _ f.quad i hi)
        (detRun_assign_seq
          (Mid := fun e => QuadInv i e ∧
            e 27 = valOfPair (valOfNat (rIdx p.1)) (valOfNat (rIdx p.2)) ∧
            e 28 = valOfBool (r p.1))
          (B₁ := 12 * B + 20)
          (fun e ⟨⟨_, h11, _, _⟩, h27⟩ => by
            simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
              evalExpr_val_var, evalExpr_val_const, h11, h27, h0c, h0b]
            have hv : (evalExpr e (.get (.var 27) (.const 0))).1 = valOfNat (rIdx p.1) := by
              simp [evalExpr, h27, valOfPair]
            rw [hv]; omega)
          (fun e ⟨⟨h22, h11, h24, h23⟩, h27⟩ => by
            refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩,
              by rwa [envSet_ne _ (by decide)], ?_⟩
            simp only [envSet_self, evalExpr, h11, h27, valOfBitList, valOfList, valOfPair,
              valOfNat, Int.toNat_zero, List.getD_cons_zero, Int.toNat_natCast]
            rw [valOfBitList_getD bs (rIdx p.1) hp1lt, hp1eq])
          (detRun_assign_seq
            (Mid := fun e => QuadInv i e ∧ e 28 = valOfBool (r p.1) ∧ e 29 = valOfBool (r p.2))
            (B₁ := 12 * B + 20)
            (fun e ⟨⟨_, h11, _, _⟩, h27, _⟩ => by
              simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
                evalExpr_val_var, evalExpr_val_const, h11, h27, h1c, h1b]
              have hv : (evalExpr e (.get (.var 27) (.const 1))).1 = valOfNat (rIdx p.2) := by
                simp [evalExpr, h27, valOfPair]
              rw [hv]; omega)
            (fun e ⟨⟨h22, h11, h24, h23⟩, h27, h28⟩ => by
              refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩,
                by rwa [envSet_ne _ (by decide)], ?_⟩
              simp only [envSet_self, evalExpr, h11, h27, valOfBitList, valOfList, valOfPair,
                valOfNat, Int.toNat_one, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
              rw [valOfBitList_getD bs (rIdx p.2) hp2lt, hp2eq])
            (detRun_assign_seq
              (Mid := fun e => QuadInv i e ∧
                e 28 = .int ((if r p.1 then 1 else 0) * (if r p.2 then 1 else 0)))
              (B₁ := 30)
              (fun e ⟨_, h28, h29⟩ => by
                have hb1 := bitLen_valOfBool_le (r p.1)
                have hb2 := bitLen_valOfBool_le (r p.2)
                simp only [evalExpr_cost_mul, evalExpr_cost_var, evalExpr_val_var, h28, h29]
                nlinarith)
              (fun e ⟨⟨h22, h11, h24, h23⟩, h28, h29⟩ => by
                refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩, ?_⟩
                simp only [envSet_self, evalExpr, h28, h29, valOfBool])
              (detRun_assign 23 (.mod (.add (.var 23) (.var 28)) (.const 2))
                (fun e => QuadInv i e ∧
                  e 28 = .int ((if r p.1 then 1 else 0) * (if r p.2 then 1 else 0)))
                (QuadInv (i + 1)) 60
                (fun e ⟨⟨_, _, _, h23⟩, h28⟩ => by
                  have hb1 := bitLen_zmod2_val_le (quadSum i)
                  have hb2 : (Val.int ((if r p.1 then 1 else 0) * (if r p.2 then 1 else 0))).bitLen ≤ 3 := by
                    cases r p.1 <;> cases r p.2 <;> decide
                  have haddB : (Val.int ((quadSum i).val +
                      (if r p.1 then 1 else 0) * (if r p.2 then 1 else 0))).bitLen ≤ 4 := by
                    rcases zmod2_cases (quadSum i) with h | h <;> cases r p.1 <;> cases r p.2 <;>
                      simp [h] <;> decide
                  simp only [evalExpr_cost_mod, evalExpr_cost_add, evalExpr_cost_var,
                    evalExpr_cost_const, evalExpr_val_var, evalExpr_val_const, h23, h28, h2c, h2b]
                  have hv : (evalExpr e (.add (.var 23) (.var 28))).1 =
                      Val.int ((quadSum i).val + (if r p.1 then 1 else 0) * (if r p.2 then 1 else 0)) := by
                    simp [evalExpr, h23, h28]
                  rw [hv]; omega)
                (fun e ⟨⟨h22, h11, h24, h23⟩, h28⟩ => by
                  refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                    by rwa [envSet_ne _ (by decide)], ?_⟩
                  simp only [envSet_self, evalExpr, h23, h28]
                  rw [zmod2_add_mul_bv_val]
                  congr 2
                  simp only [quadSum, List.take_succ_eq_append_getElem hi, List.map_append,
                    List.map_singleton, List.sum_append, List.sum_singleton, add_assoc]
                  rfl))))))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
  -- Assemble full `evalFormProg`
  unfold evalFormProg seqL
  refine detRun_weaken
    (detRun_assign_seq
      (Mid := fun e => e 22 = formValOf rIdx f ∧ e 11 = valOfBitList bs ∧
        e 23 = .int ((linSum 0).val : ℤ))
      (B₁ := 2 * B + 6)
      (fun e ⟨h22, _⟩ => by
        simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const, evalExpr_val_var,
          evalExpr_val_const, h22, h0c, h0b]; omega)
      (fun e ⟨h22, h11⟩ => by
        refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], ?_⟩
        simp only [envSet_self, evalExpr, h22, formValOf, Int.toNat_zero, List.getD_cons_zero,
          linSum, List.take_zero, List.map_nil, List.sum_nil, add_zero]
        cases f.const <;> rfl)
      (detRun_assign_seq
        (Mid := fun e => LinInv 0 e)
        (B₁ := 2 * B + 8)
        (fun e ⟨h22, _, _⟩ => by
          simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const, evalExpr_val_var,
            evalExpr_val_const, h22, h1c, h1b]; omega)
        (fun e ⟨h22, h11, h23⟩ =>
          ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
           by simp [envSet_self, evalExpr, h22, formValOf, linVal],
           by rwa [envSet_ne _ (by decide)]⟩)
        (detRun_assign_seq
          (Mid := fun e => LinInv 0 e ∧ e 25 = .int f.lin.length)
          (B₁ := 2 * B)
          (fun e ⟨_, _, h24, _⟩ => by
            simp only [evalExpr_cost_len, evalExpr_cost_var, evalExpr_val_var, h24]; omega)
          (fun e ⟨h22, h11, h24, h23⟩ =>
            ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩,
             by simp [envSet_self, evalExpr, h24, linVal, valOfList]⟩)
          (detRun_seq hlinLoop
            (detRun_assign_seq
              (Mid := fun e => QuadInv 0 e)
              (B₁ := 2 * B + 10)
              (fun e ⟨⟨h22, _, _, _⟩, _⟩ => by
                simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
                  evalExpr_val_var, evalExpr_val_const, h22, h2c, h2b]; omega)
              (fun e ⟨⟨h22, h11, _, h23⟩, _⟩ =>
                ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                 by simp [envSet_self, evalExpr, h22, formValOf, quadVal],
                 by rw [envSet_ne _ (by decide), h23]; simp [quadSum]⟩)
              (detRun_assign_seq
                (Mid := fun e => QuadInv 0 e ∧ e 25 = .int f.quad.length)
                (B₁ := 2 * B)
                (fun e ⟨_, _, h24, _⟩ => by
                  simp only [evalExpr_cost_len, evalExpr_cost_var, evalExpr_val_var, h24]; omega)
                (fun e ⟨h22, h11, h24, h23⟩ =>
                  ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                    by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩,
                   by simp [envSet_self, evalExpr, h24, quadVal, valOfList]⟩)
                hquadLoop))))))
    (fun _ h => h)
    (fun _ env' _ ⟨⟨_, _, _, h23⟩, _⟩ _ => by
      rw [h23, Form.eval, valOfBool_decide_eq_one]
      congr 2
      simp only [quadSum, linSum, Form.val, List.take_length])
    (by nlinarith)

/-! ### `evalCGatesProg`: evaluates any `List (CGate ι R)` into `gateListValOf w (selG cs r)` -/

/-- Evaluates `env 20 = valOfList (cgateValOf w rIdx) cs` on `env 11 = valOfBitList bs`,
writing `gateListValOf w (selG cs r)` into register `14`. Modifies only `14, 21..31`. -/
def evalCGatesProg : DetProg :=
  seqL [
    .assign 14 .emptyArr,
    .assign 31 (.len (.var 20)),
    forRangeProg 21 31 (seqL [
      .assign 30 (.get (.var 20) (.var 21)),
      .assign 22 (.get (.var 30) (.const 0)),
      evalFormProg,
      .ite (.var 23)
        (.assign 14 (.push (.var 14) (.get (.var 30) (.const 1))))
        .skip
    ])
  ]

lemma evalCGatesProg_mods :
    evalCGatesProg.mods ⊆ {14, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31} := by
  simp only [evalCGatesProg, seqL, forRangeProg, Stmt.mods]
  repeat' apply Finset.union_subset
  all_goals first
    | exact Finset.empty_subset _
    | exact Finset.Subset.trans evalFormProg_mods (by decide)
    | decide

private lemma bitLen_gateListValOf_selG_le {ι R : Type*} (w : ι → ℕ) (rIdx : R → ℕ)
    (cs : List (CGate ι R)) (r : Bits R) :
    (gateListValOf w (selG cs r)).bitLen ≤ (valOfList (cgateValOf w rIdx) cs).bitLen := by
  rw [gateListValOf, bitLen_valOfList, bitLen_valOfList]
  have hsum : ((selG cs r).map fun g => 1 + (gateValOf w g).bitLen).sum ≤
      (cs.map fun c => 1 + (cgateValOf w rIdx c).bitLen).sum := by
    induction cs with
    | nil => simp [selG]
    | cons c cs ih =>
        rw [selG_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        have hc : ((if c.1.eval r then [c.2] else []).map fun g => 1 + (gateValOf w g).bitLen).sum ≤
            1 + (cgateValOf w rIdx c).bitLen := by
          split_ifs
          · simp only [List.map_singleton, List.sum_singleton, cgateValOf, bitLen_valOfPair]
            omega
          · simp
        omega
  omega

private lemma bitLen_valOfList_take_le {α : Type*} (enc : α → Val) (xs : List α) (i : ℕ) :
    (valOfList enc (xs.take i)).bitLen ≤ (valOfList enc xs).bitLen := by
  rw [bitLen_valOfList, bitLen_valOfList]
  have h : ((xs.take i).map fun x => 1 + (enc x).bitLen).sum ≤
      (xs.map fun x => 1 + (enc x).bitLen).sum := by
    conv_rhs => rw [← List.take_append_drop i xs]
    simp only [List.map_append, List.sum_append]
    omega
  omega

lemma evalCGatesProg_spec {ι R : Type*} (w : ι → ℕ) (rIdx : R → ℕ) (cs : List (CGate ι R))
    (bs : List Bool) (r : Bits R)
    (hmatch : ∀ x : R, ∃ hlt : rIdx x < bs.length, bs[rIdx x]'hlt = r x)
    (B : ℕ) (hB4 : 4 ≤ B)
    (hCsB : (valOfList (cgateValOf w rIdx) cs).bitLen ≤ B)
    (hBitsB : (valOfBitList bs).bitLen ≤ 4 * B) :
    DetRun evalCGatesProg
      (fun env => env 20 = valOfList (cgateValOf w rIdx) cs ∧ env 11 = valOfBitList bs)
      (fun env' => env' 14 = gateListValOf w (selG cs r))
      (2000 * B ^ 3) := by
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h0b : (Val.int 0).bitLen = 2 := by decide
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have hcsLen : cs.length ≤ B := by
    have := length_le_bitLen_of_arr (cs.map (cgateValOf w rIdx))
    simp only [List.length_map] at this
    exact le_trans this hCsB
  set Inv : ℕ → (ℕ → Val) → Prop := fun i env =>
    env 20 = valOfList (cgateValOf w rIdx) cs ∧ env 11 = valOfBitList bs ∧
    env 14 = gateListValOf w (selG (cs.take i) r)
  have hbody_mods : (seqL [
      .assign 30 (.get (.var 20) (.var 21)),
      .assign 22 (.get (.var 30) (.const 0)),
      evalFormProg,
      .ite (.var 23)
        (.assign 14 (.push (.var 14) (.get (.var 30) (.const 1))))
        .skip
    ]).mods ⊆ {14, 22, 23, 24, 25, 26, 27, 28, 29, 30} := by
    simp only [seqL, Stmt.mods]
    repeat' apply Finset.union_subset
    all_goals first
      | exact Finset.empty_subset _
      | exact Finset.Subset.trans evalFormProg_mods (by decide)
      | decide
  have hloop : DetRun
      (forRangeProg 21 31 (seqL [
        .assign 30 (.get (.var 20) (.var 21)),
        .assign 22 (.get (.var 30) (.const 0)),
        evalFormProg,
        .ite (.var 23)
          (.assign 14 (.push (.var 14) (.get (.var 30) (.const 1))))
          .skip
      ]))
      (fun env => Inv 0 env ∧ env 31 = .int cs.length)
      (fun env' => Inv cs.length env' ∧ env' 31 = .int cs.length)
      (cs.length * (1000 * B ^ 2 + 20 * B + 60 + 8 * cs.length + 40) + 6 * cs.length + 35) := by
    refine detRun_forRange (by decide)
      (fun h => by have := hbody_mods h; simp at this)
      (fun h => by have := hbody_mods h; simp at this)
      cs.length Inv (1000 * B ^ 2 + 20 * B + 60)
      (fun i env v ⟨h20, h11, h14⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)]⟩)
      (fun i hi => ?_)
    have hiB : (Val.int i).bitLen ≤ B + 2 := bitLen_int_nat_le (le_trans (le_of_lt hi) hcsLen)
    set cg := cs[i]'hi
    have hcgB : (cgateValOf w rIdx cg).bitLen ≤ B + 1 := by
      have := Val.bitLen_getD_le (cs.map (cgateValOf w rIdx)) i
      rw [valOfList_getD _ cs i hi] at this
      exact le_trans this (Nat.add_le_add_right hCsB 1)
    have hfB : (formValOf rIdx cg.1).bitLen ≤ B := by
      simp only [cgateValOf, bitLen_valOfPair] at hcgB; omega
    have hgB : (gateValOf w cg.2).bitLen ≤ B := by
      simp only [cgateValOf, bitLen_valOfPair] at hcgB; omega
    have houtB : (gateListValOf w (selG (cs.take i) r)).bitLen ≤ B :=
      le_trans (bitLen_gateListValOf_selG_le w rIdx (cs.take i) r)
        (le_trans (bitLen_valOfList_take_le _ cs i) hCsB)
    have hform := detRun_frame
      (evalFormProg_spec rIdx cg.1 bs r hmatch B hB4 hfB hBitsB)
      (F := fun e => Inv i e ∧ e 30 = cgateValOf w rIdx cg)
      (fun e e' hfr ⟨⟨h20, h11, h14⟩, h30⟩ =>
        ⟨⟨by rw [hfr 20 (fun h => by have := evalFormProg_mods h; simp at this), h20],
          by rw [hfr 11 (fun h => by have := evalFormProg_mods h; simp at this), h11],
          by rw [hfr 14 (fun h => by have := evalFormProg_mods h; simp at this), h14]⟩,
         by rw [hfr 30 (fun h => by have := evalFormProg_mods h; simp at this), h30]⟩)
    have hite : DetRun
        (.ite (.var 23) (.assign 14 (.push (.var 14) (.get (.var 30) (.const 1)))) .skip)
        (fun e => e 23 = valOfBool (cg.1.eval r) ∧ Inv i e ∧ e 30 = cgateValOf w rIdx cg)
        (Inv (i + 1)) (6 * B + 30) := by
      refine detRun_weaken (detRun_ite
        (Cg := 3) (Bt := 5 * B + 20) (Bf := 1)
        (fun e ⟨h23, _, _⟩ => by
          have := bitLen_valOfBool_le (cg.1.eval r)
          simp only [evalExpr_cost_var, h23]; omega)
        (detRun_assign 14 (.push (.var 14) (.get (.var 30) (.const 1)))
          (fun e => (e 23 = valOfBool (cg.1.eval r) ∧ Inv i e ∧ e 30 = cgateValOf w rIdx cg) ∧
            (evalExpr e (.var 23)).1.toBool = true)
          (Inv (i + 1)) (5 * B + 20)
          (fun e ⟨⟨_, ⟨_, _, h14⟩, h30⟩, _⟩ => by
            simp only [evalExpr_cost_push, evalExpr_cost_get, evalExpr_cost_var,
              evalExpr_cost_const, evalExpr_val_var, evalExpr_val_const, h14, h30, h1c, h1b]
            have hv : (evalExpr e (.get (.var 30) (.const 1))).1 = gateValOf w cg.2 := by
              simp [evalExpr, h30, cgateValOf, valOfPair]
            rw [hv]; omega)
          (fun e ⟨⟨h23, ⟨h20, h11, h14⟩, h30⟩, hcond⟩ => by
            have htrue : cg.1.eval r = true := by
              simp only [evalExpr, h23, valOfBool] at hcond
              cases h : cg.1.eval r <;> simp [h] at hcond
              rfl
            refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], ?_⟩
            simp only [envSet_self, evalExpr, h14, h30, gateListValOf, valOfList, cgateValOf,
              valOfPair, Int.toNat_one, List.getD_cons_succ, List.getD_cons_zero]
            rw [List.take_succ_eq_append_getElem hi, selG_append, selG_cons, selG_nil,
              if_pos htrue, List.append_nil, List.map_append, List.map_singleton]))
        (detRun_weaken (detRun_skip _) (fun _ h => h)
          (fun _ e' _ ⟨⟨h23, ⟨h20, h11, h14⟩, _⟩, hcond⟩ _ => by
            have hfalse : cg.1.eval r = false := by
              simp only [evalExpr, h23, valOfBool] at hcond
              cases h : cg.1.eval r <;> simp [h] at hcond
              rfl
            refine ⟨h20, h11, ?_⟩
            rw [h14, List.take_succ_eq_append_getElem hi, selG_append, selG_cons, selG_nil,
              if_neg (by simpa [cg] using hfalse), List.append_nil, List.append_nil])
          le_rfl))
        (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
    refine detRun_weaken
      (detRun_assign_seq
        (Mid := fun e => Inv i e ∧ e 30 = cgateValOf w rIdx cg)
        (B₁ := 4 * B + 6)
        (fun e ⟨⟨h20, _, _⟩, h21, _⟩ => by
          simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h20, h21]; omega)
        (fun e ⟨⟨h20, h11, h14⟩, h21, _⟩ =>
          ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)]⟩,
           by simp only [envSet_self, evalExpr, h20, h21, valOfList, Int.toNat_natCast];
              exact valOfList_getD _ cs i hi⟩)
        (detRun_assign_seq
          (Mid := fun e => (e 22 = formValOf rIdx cg.1 ∧ e 11 = valOfBitList bs) ∧
            (Inv i e ∧ e 30 = cgateValOf w rIdx cg))
          (B₁ := 2 * B + 10)
          (fun e ⟨_, h30⟩ => by
            simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
              evalExpr_val_var, evalExpr_val_const, h30, h0c, h0b]; omega)
          (fun e ⟨⟨h20, h11, h14⟩, h30⟩ =>
            ⟨⟨by simp [envSet_self, evalExpr, h30, cgateValOf, valOfPair],
              by rwa [envSet_ne _ (by decide)]⟩,
             ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)]⟩,
              by rwa [envSet_ne _ (by decide)]⟩⟩)
          (detRun_seq hform hite)))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
  unfold evalCGatesProg seqL
  refine detRun_weaken
    (detRun_assign_seq
      (Mid := fun e => Inv 0 e)
      (B₁ := 1)
      (fun _ _ => by simp [evalExpr])
      (fun e ⟨h20, h11⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by simp [envSet_self, evalExpr, gateListValOf, valOfList]⟩)
      (detRun_assign_seq
        (Mid := fun e => Inv 0 e ∧ e 31 = .int cs.length)
        (B₁ := 2 * B)
        (fun e ⟨h20, _, _⟩ => by
          simp only [evalExpr_cost_len, evalExpr_cost_var, evalExpr_val_var, h20]; omega)
        (fun e ⟨h20, h11, h14⟩ =>
          ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)]⟩,
           by simp [envSet_self, evalExpr, h20, valOfList]⟩)
        hloop))
    (fun _ h => h)
    (fun _ env' _ ⟨⟨_, _, h14⟩, _⟩ _ => by simpa [List.take_length] using h14)
    (by
      have h1 : B ≤ B ^ 2 := by nlinarith
      have h2 : B ^ 2 ≤ B ^ 3 := by nlinarith
      nlinarith)

/-! ### `buildWordTableProg`: computes the `(2^(Lr+Lc+Lin)) × (m+1)` correction-word table -/

/-- Exact `(m+1)`-bit correction word for label index `qIdx` and outcome `s`. -/
def wordEntry {Lr Lc Lin m : ℕ}
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) (qIdx : Fin (2 ^ (Lr + Lc + Lin))) : Fin (m + 1) → Bool :=
  Fin.cons (Circ.corrBit Q s (Prop21.bitsEquivFin (Lr + Lc + Lin) qIdx))
    (Circ.corrMask Q s (Prop21.bitsEquivFin (Lr + Lc + Lin) qIdx))

/-- Encoded correction-word table: array of `2^(Lr+Lc+Lin)` arrays of `m+1` bits. -/
def wordTableVal {Lr Lc Lin m : ℕ}
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) : Val :=
  valOfFinVec (fun qIdx => valOfFinVec (fun k => valOfBool (wordEntry Q s qIdx k)) id) id

/-- Inner sub-program computing `corrBit` (`zquad M s`) into register `60` from `9 = m`,
`11 = valOfBitList (List.ofFn s)`, `58 = valOfZMod2Mat M`. Modifies only `60..65`. -/
private def corrBitProg : DetProg :=
  seqL [
    .assign 60 (.const 0),
    forRangeProg 62 9 (seqL [
      .assign 61 (.get (.var 58) (.var 62)),
      .assign 64 (.get (.var 11) (.var 62)),
      forRangeProg 63 9 (seqL [
        .assign 65 (.mul (.get (.var 61) (.var 63)) (.var 64)),
        .assign 65 (.mul (.var 65) (.get (.var 11) (.var 63))),
        .assign 60 (.mod (.add (.var 60) (.var 65)) (.const 2))
      ])
    ])
  ]

private lemma corrBitProg_mods : corrBitProg.mods ⊆ {60, 61, 62, 63, 64, 65} := by
  simp only [corrBitProg, seqL, forRangeProg, Stmt.mods]
  repeat' apply Finset.union_subset
  all_goals first | exact Finset.empty_subset _ | decide

/-- Inner sub-program appending `corrMask M s` bits (`0..m-1`) onto register `59` from `9 = m`,
`11 = valOfBitList (List.ofFn s)`, `58 = valOfZMod2Mat M`. Modifies only `59..65`. -/
private def corrMaskProg : DetProg :=
  forRangeProg 62 9 (seqL [
    .assign 60 (.const 0),
    .assign 61 (.get (.var 58) (.var 62)),
    forRangeProg 63 9 (seqL [
      .assign 64 (.get (.var 61) (.var 63)),
      .assign 65 (.get (.get (.var 58) (.var 63)) (.var 62)),
      .assign 65 (.mul (.add (.var 64) (.var 65)) (.get (.var 11) (.var 63))),
      .assign 60 (.mod (.add (.var 60) (.var 65)) (.const 2))
    ]),
    .assign 59 (.push (.var 59) (.var 60))
  ])

private lemma corrMaskProg_mods : corrMaskProg.mods ⊆ {59, 60, 61, 62, 63, 64, 65} := by
  simp only [corrMaskProg, seqL, forRangeProg, Stmt.mods]
  repeat' apply Finset.union_subset
  all_goals first | exact Finset.empty_subset _ | decide

/-- Builds `wordTableVal Q s` into register `56`, reading `9 = m`, `11 = valOfBitList (List.ofFn s)`,
`46 = 2^(Lr+Lc+Lin)`, `55 = QArr`. Modifies only registers `56..65`. -/
def buildWordTableProg : DetProg :=
  seqL [
    .assign 56 .emptyArr,
    forRangeProg 57 46 (seqL [
      .assign 58 (.get (.var 55) (.var 57)),
      .assign 59 .emptyArr,
      corrBitProg,
      .assign 59 (.push (.var 59) (.var 60)),
      corrMaskProg,
      .assign 56 (.push (.var 56) (.var 59))
    ])
  ]

lemma buildWordTableProg_mods :
    buildWordTableProg.mods ⊆ {56, 57, 58, 59, 60, 61, 62, 63, 64, 65} := by
  simp only [buildWordTableProg, seqL, forRangeProg, Stmt.mods]
  repeat' apply Finset.union_subset
  all_goals first
    | exact Finset.empty_subset _
    | exact Finset.Subset.trans corrBitProg_mods (by decide)
    | exact Finset.Subset.trans corrMaskProg_mods (by decide)
    | decide

private lemma sum_fin_take_eq {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i :=
  (Fin.sum_univ_def f).symm

lemma bitLen_wordTableVal_le {Lr Lc Lin m : ℕ}
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) (B : ℕ) (hpowL : 2 ^ (Lr + Lc + Lin) ≤ B) (hm1 : m + 1 ≤ B) :
    (wordTableVal Q s).bitLen ≤ 6 * B ^ 2 + 1 := by
  have hrow : ∀ qIdx : Fin (2 ^ (Lr + Lc + Lin)),
      (valOfFinVec (fun k => valOfBool (wordEntry Q s qIdx k)) id).bitLen ≤ 1 + 4 * B := by
    intro qIdx
    have h := bitLen_valOfFinVec_le (enc := fun k => valOfBool (wordEntry Q s qIdx k)) (f := id)
      (B := 3) (fun k => bitLen_valOfBool_le _)
    omega
  have hall := bitLen_valOfFinVec_le
    (enc := fun qIdx => valOfFinVec (fun k => valOfBool (wordEntry Q s qIdx k)) id)
    (f := id) (B := 1 + 4 * B) hrow
  have : 2 ^ (Lr + Lc + Lin) * (1 + (1 + 4 * B)) ≤ 6 * B ^ 2 := by nlinarith
  unfold wordTableVal; omega

private lemma corrBitProg_spec {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) (s : Bits (Fin m))
    (B : ℕ) (hB4 : 4 ≤ B) (hm_le : m ≤ B)
    (hMB : (valOfZMod2Mat M).bitLen ≤ B + 1)
    (hBitsB : (valOfBitList (List.ofFn s)).bitLen ≤ 4 * B) :
    DetRun corrBitProg
      (fun env => env 9 = .int m ∧ env 11 = valOfBitList (List.ofFn s) ∧ env 58 = valOfZMod2Mat M)
      (fun env' => env' 60 = .int ((zquad M s).val : ℤ))
      (250 * B ^ 3) := by
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h2c : ((2 : ℤ).natAbs.size + 2) = 4 := by decide
  have h2b : (Val.int 2).bitLen = 4 := by decide
  have hrowMB : ∀ i : Fin m, (valOfFinVec (fun j => valOfZMod2 (M i j)) id).bitLen ≤ B + 2 := by
    intro i
    have := Val.bitLen_getD_le
      ((List.ofFn (id : Fin m → Fin m)).map fun r => valOfFinVec (fun j => valOfZMod2 (M r j)) id) i.1
    rw [valOfFinVec_getD _ _ i.1 i.2] at this
    exact le_trans this (Nat.add_le_add_right hMB 1)
  set qRowSum : Fin m → ℕ → ZMod 2 := fun i j =>
    (((List.finRange m).take j).map fun c => M i c * bv (s i) * bv (s c)).sum
  set qAccSum : ℕ → ZMod 2 := fun i =>
    (((List.finRange m).take i).map fun r => ∑ c : Fin m, M r c * bv (s r) * bv (s c)).sum
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    env 11 = valOfBitList (List.ofFn s) ∧ env 58 = valOfZMod2Mat M ∧
    env 60 = .int ((qAccSum i).val : ℤ)
  have houter : DetRun
      (forRangeProg 62 9 (seqL [
        .assign 61 (.get (.var 58) (.var 62)),
        .assign 64 (.get (.var 11) (.var 62)),
        forRangeProg 63 9 (seqL [
          .assign 65 (.mul (.get (.var 61) (.var 63)) (.var 64)),
          .assign 65 (.mul (.var 65) (.get (.var 11) (.var 63))),
          .assign 60 (.mod (.add (.var 60) (.var 65)) (.const 2))
        ])
      ]))
      (fun env => OuterInv 0 env ∧ env 9 = .int m)
      (fun env' => OuterInv m env' ∧ env' 9 = .int m)
      (m * (200 * B ^ 2 + 8 * m + 40) + 6 * m + 35) := by
    refine detRun_forRange (by decide)
      (by simp [seqL, forRangeProg, Stmt.mods])
      (by simp [seqL, forRangeProg, Stmt.mods])
      m OuterInv (200 * B ^ 2)
      (fun i env v ⟨h11, h58, h60⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)]⟩)
      (fun i hi => ?_)
    set fi : Fin m := ⟨i, hi⟩
    have hiB : (Val.int i).bitLen ≤ B + 2 := bitLen_int_nat_le (le_trans (le_of_lt hi) hm_le)
    have hrMB := hrowMB fi
    set InnerInv : ℕ → (ℕ → Val) → Prop := fun j env =>
      env 11 = valOfBitList (List.ofFn s) ∧ env 58 = valOfZMod2Mat M ∧
      env 61 = valOfFinVec (fun c => valOfZMod2 (M fi c)) id ∧
      env 64 = valOfBool (s fi) ∧
      env 60 = .int (((qAccSum i + qRowSum fi j)).val : ℤ)
    have hinner : DetRun
        (forRangeProg 63 9 (seqL [
          .assign 65 (.mul (.get (.var 61) (.var 63)) (.var 64)),
          .assign 65 (.mul (.var 65) (.get (.var 11) (.var 63))),
          .assign 60 (.mod (.add (.var 60) (.var 65)) (.const 2))
        ]))
        (fun env => InnerInv 0 env ∧ env 9 = .int m)
        (fun env' => InnerInv m env' ∧ env' 9 = .int m)
        (m * (24 * B + 120 + 8 * m + 40) + 6 * m + 35) := by
      refine detRun_forRange (by decide)
        (by simp [seqL, Stmt.mods]) (by simp [seqL, Stmt.mods])
        m InnerInv (24 * B + 120)
        (fun j env v ⟨h11, h58, h61, h64, h60⟩ =>
          ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
           by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
           by rwa [envSet_ne _ (by decide)]⟩)
        (fun j hj => ?_)
      set fj : Fin m := ⟨j, hj⟩
      have hjB : (Val.int j).bitLen ≤ B + 2 := bitLen_int_nat_le (le_trans (le_of_lt hj) hm_le)
      have hqijB : (valOfZMod2 (M fi fj)).bitLen ≤ 3 := bitLen_zmod2_val_le (M fi fj)
      have hsiB := bitLen_valOfBool_le (s fi)
      have hsjB := bitLen_valOfBool_le (s fj)
      have hm1B : (Val.int (((M fi fj).val : ℤ) * (if s fi then 1 else 0))).bitLen ≤ 3 := by
        rcases zmod2_cases (M fi fj) with h | h <;> cases s fi <;> simp [h] <;> decide
      have hm2B : (Val.int (((M fi fj).val : ℤ) * (if s fi then 1 else 0) * (if s fj then 1 else 0))).bitLen ≤ 3 := by
        rcases zmod2_cases (M fi fj) with h | h <;> cases s fi <;> cases s fj <;> simp [h] <;> decide
      refine detRun_weaken
        (detRun_assign_seq
          (Mid := fun e => InnerInv j e ∧ e 63 = .int j ∧
            e 65 = .int (((M fi fj).val : ℤ) * (if s fi then 1 else 0)))
          (B₁ := 6 * B + 40)
          (fun e ⟨⟨_, _, h61, h64, _⟩, h63, _⟩ => by
            simp only [evalExpr_cost_mul, evalExpr_cost_get, evalExpr_cost_var,
              evalExpr_val_var, h61, h63, h64]
            have hv : (evalExpr e (.get (.var 61) (.var 63))).1 = valOfZMod2 (M fi fj) := by
              simp only [evalExpr, h61, h63, valOfFinVec, valOfList, Int.toNat_natCast]
              exact valOfFinVec_getD _ _ j hj
            have hmul := Nat.mul_le_mul hqijB hsiB
            rw [hv]; omega)
          (fun e ⟨⟨h11, h58, h61, h64, h60⟩, h63, _⟩ => by
            refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)]⟩, by rwa [envSet_ne _ (by decide)], ?_⟩
            simp only [envSet_self, evalExpr, h61, h63, h64, valOfFinVec, valOfList, valOfBool,
              Int.toNat_natCast]
            rw [valOfFinVec_getD _ _ j hj]; rfl)
          (detRun_assign_seq
            (Mid := fun e => InnerInv j e ∧
              e 65 = .int (((M fi fj).val : ℤ) * (if s fi then 1 else 0) * (if s fj then 1 else 0)))
            (B₁ := 12 * B + 40)
            (fun e ⟨⟨h11, _, _, _, _⟩, h63, h65⟩ => by
              simp only [evalExpr_cost_mul, evalExpr_cost_get, evalExpr_cost_var,
                evalExpr_val_var, h11, h63, h65]
              have hv : (evalExpr e (.get (.var 11) (.var 63))).1 = valOfBool (s fj) := by
                simp only [evalExpr, h11, h63, valOfBitList, valOfList, Int.toNat_natCast]
                rw [valOfBitList_getD (List.ofFn s) j (by simp [hj])]
                simp [fj]
              have hmul := Nat.mul_le_mul hm1B hsjB
              rw [hv]; omega)
            (fun e ⟨⟨h11, h58, h61, h64, h60⟩, h63, h65⟩ => by
              refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)]⟩, ?_⟩
              simp only [envSet_self, evalExpr, h11, h63, h65, valOfBitList, valOfList,
                Int.toNat_natCast]
              rw [valOfBitList_getD (List.ofFn s) j (by simp [hj])]
              simp only [List.getElem_ofFn, valOfBool]; rfl)
            (detRun_assign 60 (.mod (.add (.var 60) (.var 65)) (.const 2))
              (fun e => InnerInv j e ∧
                e 65 = .int (((M fi fj).val : ℤ) * (if s fi then 1 else 0) * (if s fj then 1 else 0)))
              (InnerInv (j + 1)) 60
              (fun e ⟨⟨_, _, _, _, h60⟩, h65⟩ => by
                have haB := bitLen_zmod2_val_le (qAccSum i + qRowSum fi j)
                have haddB : (Val.int (((qAccSum i + qRowSum fi j).val : ℤ) +
                    ((M fi fj).val : ℤ) * (if s fi then 1 else 0) * (if s fj then 1 else 0))).bitLen ≤ 4 := by
                  rcases zmod2_cases (qAccSum i + qRowSum fi j) with h | h <;>
                    rcases zmod2_cases (M fi fj) with h' | h' <;>
                    cases s fi <;> cases s fj <;> simp [h, h'] <;> decide
                simp only [evalExpr_cost_mod, evalExpr_cost_add, evalExpr_cost_var,
                  evalExpr_cost_const, evalExpr_val_var, evalExpr_val_const, h60, h65, h2c, h2b]
                have hv : (evalExpr e (.add (.var 60) (.var 65))).1 =
                    Val.int (((qAccSum i + qRowSum fi j).val : ℤ) +
                      ((M fi fj).val : ℤ) * (if s fi then 1 else 0) * (if s fj then 1 else 0)) := by
                  simp [evalExpr, h60, h65]
                rw [hv]; omega)
              (fun e ⟨⟨h11, h58, h61, h64, h60⟩, h65⟩ => by
                refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], ?_⟩
                simp only [envSet_self, evalExpr, h60, h65]
                rw [zmod2_add_q_mul_val]
                congr 2
                have htake : (List.finRange m).take (j + 1) = (List.finRange m).take j ++ [fj] := by
                  rw [List.take_succ_eq_append_getElem (by simp [hj])]; simp [fj]
                simp only [qRowSum, htake, List.map_append, List.map_singleton, List.sum_append,
                  List.sum_singleton, add_assoc]))))
        (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
    refine detRun_weaken
      (detRun_assign_seq
        (Mid := fun e => OuterInv i e ∧ e 9 = .int m ∧ e 62 = .int i ∧
          e 61 = valOfFinVec (fun c => valOfZMod2 (M fi c)) id)
        (B₁ := 4 * B + 10)
        (fun e ⟨⟨_, h58, _⟩, h62, _⟩ => by
          simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h58, h62]; omega)
        (fun e ⟨⟨h11, h58, h60⟩, h62, h9⟩ => by
          refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)]⟩, by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)], ?_⟩
          simp only [envSet_self, evalExpr, h58, h62, valOfZMod2Mat, valOfFinVec, valOfList,
            Int.toNat_natCast]
          exact valOfFinVec_getD _ _ i hi)
        (detRun_assign_seq
          (Mid := fun e => InnerInv 0 e ∧ e 9 = .int m)
          (B₁ := 10 * B + 10)
          (fun e ⟨⟨h11, _, _⟩, _, h62, _⟩ => by
            simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h11, h62]; omega)
          (fun e ⟨⟨h11, h58, h60⟩, h9, h62, h61⟩ => by
            refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], ?_, ?_⟩, by rwa [envSet_ne _ (by decide)]⟩
            · simp only [envSet_self, evalExpr, h11, h62, valOfBitList, valOfList,
                Int.toNat_natCast]
              rw [valOfBitList_getD (List.ofFn s) i (by simp [hi])]
              simp [fi]
            · rw [envSet_ne _ (by decide), h60]; simp [qRowSum])
          hinner))
      (fun _ h => h)
      (fun _ env' _ ⟨⟨h11, h58, _, _, h60⟩, _⟩ _ => by
        refine ⟨h11, h58, ?_⟩
        rw [h60]
        congr 2
        have htake : (List.finRange m).take (i + 1) = (List.finRange m).take i ++ [fi] := by
          rw [List.take_succ_eq_append_getElem (by simp [hi])]; simp [fi]
        have hfull : qRowSum fi m = ∑ c : Fin m, M fi c * bv (s fi) * bv (s c) := by
          simp only [qRowSum, List.take_of_length_le (by simp : (List.finRange m).length ≤ m)]
          exact sum_fin_take_eq _
        simp only [qAccSum, htake, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, hfull])
      (by
        have hmul1 : m * (24 * B + 120 + 8 * m + 40) ≤ B * (32 * B + 160) :=
          Nat.mul_le_mul hm_le (by omega)
        have hB2 : B ≤ B ^ 2 := by nlinarith
        nlinarith)
  unfold corrBitProg seqL
  refine detRun_weaken
    (detRun_assign_seq
      (Mid := fun e => OuterInv 0 e ∧ e 9 = .int m)
      (B₁ := 2)
      (fun _ _ => by simp [evalExpr, h0c])
      (fun e ⟨h9, h11, h58⟩ =>
        ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
          by simp [envSet_self, evalExpr, qAccSum]⟩, by rwa [envSet_ne _ (by decide)]⟩)
      houter)
    (fun _ h => h)
    (fun _ env' _ ⟨⟨_, _, h60⟩, _⟩ _ => by
      rw [h60]
      unfold zquad Circ.zbil
      congr 3
      simp only [qAccSum, List.take_of_length_le (by simp : (List.finRange m).length ≤ m)]
      exact sum_fin_take_eq _)
    (by
      have hmul : m * (200 * B ^ 2 + 8 * m + 40) ≤ B * (200 * B ^ 2 + 8 * B + 40) :=
        Nat.mul_le_mul hm_le (by omega)
      have hB2 : B ≤ B ^ 2 := by nlinarith
      have hB3 : B ^ 2 ≤ B ^ 3 := by nlinarith
      nlinarith)

private lemma corrMaskProg_spec {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) (s : Bits (Fin m))
    (b0 : Bool) (B : ℕ) (hB4 : 4 ≤ B) (hm_le : m ≤ B)
    (hMB : (valOfZMod2Mat M).bitLen ≤ B + 1)
    (hBitsB : (valOfBitList (List.ofFn s)).bitLen ≤ 4 * B) :
    DetRun corrMaskProg
      (fun env => env 9 = .int m ∧ env 11 = valOfBitList (List.ofFn s) ∧
        env 58 = valOfZMod2Mat M ∧ env 59 = .arr [valOfBool b0])
      (fun env' => env' 59 = .arr (valOfBool b0 ::
        (List.finRange m).map fun j => valOfBool (matVecBits (M + Mᵀ) s j)))
      (300 * B ^ 3) := by
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h2c : ((2 : ℤ).natAbs.size + 2) = 4 := by decide
  have h2b : (Val.int 2).bitLen = 4 := by decide
  have hrowMB : ∀ i : Fin m, (valOfFinVec (fun j => valOfZMod2 (M i j)) id).bitLen ≤ B + 2 := by
    intro i
    have := Val.bitLen_getD_le
      ((List.ofFn (id : Fin m → Fin m)).map fun r => valOfFinVec (fun j => valOfZMod2 (M r j)) id) i.1
    rw [valOfFinVec_getD _ _ i.1 i.2] at this
    exact le_trans this (Nat.add_le_add_right hMB 1)
  set maskRowSum : Fin m → ℕ → ZMod 2 := fun k j =>
    (((List.finRange m).take j).map fun c => (M k c + M c k) * bv (s c)).sum
  set MaskOuterInv : ℕ → (ℕ → Val) → Prop := fun k env =>
    env 11 = valOfBitList (List.ofFn s) ∧ env 58 = valOfZMod2Mat M ∧
    env 59 = .arr (valOfBool b0 ::
      ((List.finRange m).take k).map fun j => valOfBool (matVecBits (M + Mᵀ) s j))
  have houter : DetRun corrMaskProg
      (fun env => MaskOuterInv 0 env ∧ env 9 = .int m)
      (fun env' => MaskOuterInv m env' ∧ env' 9 = .int m)
      (m * (250 * B ^ 2 + 8 * m + 40) + 6 * m + 35) := by
    refine detRun_forRange (by decide)
      (by simp [seqL, forRangeProg, Stmt.mods])
      (by simp [seqL, forRangeProg, Stmt.mods])
      m MaskOuterInv (250 * B ^ 2)
      (fun k env v ⟨h11, h58, h59⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)]⟩)
      (fun k hk => ?_)
    set fk : Fin m := ⟨k, hk⟩
    have hkB : (Val.int k).bitLen ≤ B + 2 := bitLen_int_nat_le (le_trans (le_of_lt hk) hm_le)
    have hrMB := hrowMB fk
    have h59B : (Val.arr (valOfBool b0 ::
        ((List.finRange m).take k).map fun j => valOfBool (matVecBits (M + Mᵀ) s j))).bitLen ≤
        4 * B + 6 := by
      have htail := bitLen_valOfList_le
        (enc := fun j : Fin m => valOfBool (matVecBits (M + Mᵀ) s j))
        (xs := (List.finRange m).take k) (B := 3) (fun _ _ => bitLen_valOfBool_le _)
      have hlen : ((List.finRange m).take k).length ≤ m := by simp
      have h0b' := bitLen_valOfBool_le b0
      simp only [Val.bitLen_arr, List.map_cons, List.sum_cons, valOfList] at htail ⊢
      omega
    set MInnerInv : ℕ → (ℕ → Val) → Prop := fun j env =>
      MaskOuterInv k env ∧ env 62 = .int k ∧
      env 61 = valOfFinVec (fun c => valOfZMod2 (M fk c)) id ∧
      env 60 = .int ((maskRowSum fk j).val : ℤ)
    have hminner : DetRun
        (forRangeProg 63 9 (seqL [
          .assign 64 (.get (.var 61) (.var 63)),
          .assign 65 (.get (.get (.var 58) (.var 63)) (.var 62)),
          .assign 65 (.mul (.add (.var 64) (.var 65)) (.get (.var 11) (.var 63))),
          .assign 60 (.mod (.add (.var 60) (.var 65)) (.const 2))
        ]))
        (fun env => MInnerInv 0 env ∧ env 9 = .int m)
        (fun env' => MInnerInv m env' ∧ env' 9 = .int m)
        (m * (30 * B + 160 + 8 * m + 40) + 6 * m + 35) := by
      refine detRun_forRange (by decide)
        (by simp [seqL, Stmt.mods]) (by simp [seqL, Stmt.mods])
        m MInnerInv (30 * B + 160)
        (fun j env v ⟨⟨h11, h58, h59⟩, h62, h61, h60⟩ =>
          ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)]⟩,
           by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
           by rwa [envSet_ne _ (by decide)]⟩)
        (fun j hj => ?_)
      set fj : Fin m := ⟨j, hj⟩
      have hjB : (Val.int j).bitLen ≤ B + 2 := bitLen_int_nat_le (le_trans (le_of_lt hj) hm_le)
      have hrjMB := hrowMB fj
      have hqkjB : (valOfZMod2 (M fk fj)).bitLen ≤ 3 := bitLen_zmod2_val_le (M fk fj)
      have hqjkB : (valOfZMod2 (M fj fk)).bitLen ≤ 3 := bitLen_zmod2_val_le (M fj fk)
      have hsjB := bitLen_valOfBool_le (s fj)
      have hsumB : (Val.int (((M fk fj).val : ℤ) + ((M fj fk).val : ℤ))).bitLen ≤ 4 := by
        rcases zmod2_cases (M fk fj) with h | h <;> rcases zmod2_cases (M fj fk) with h' | h' <;>
          simp [h, h'] <;> decide
      have hprodB : (Val.int ((((M fk fj).val : ℤ) + ((M fj fk).val : ℤ)) * (if s fj then 1 else 0))).bitLen ≤ 4 := by
        rcases zmod2_cases (M fk fj) with h | h <;> rcases zmod2_cases (M fj fk) with h' | h' <;>
          cases s fj <;> simp [h, h'] <;> decide
      refine detRun_weaken
        (detRun_assign_seq
          (Mid := fun e => MInnerInv j e ∧ e 63 = .int j ∧ e 64 = valOfZMod2 (M fk fj))
          (B₁ := 4 * B + 12)
          (fun e ⟨⟨_, _, h61, _⟩, h63, _⟩ => by
            simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h61, h63]; omega)
          (fun e ⟨⟨⟨h11, h58, h59⟩, h62, h61, h60⟩, h63, _⟩ => by
            refine ⟨⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)]⟩,
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)]⟩, by rwa [envSet_ne _ (by decide)], ?_⟩
            simp only [envSet_self, evalExpr, h61, h63, valOfFinVec, valOfList, Int.toNat_natCast]
            exact valOfFinVec_getD _ _ j hj)
          (detRun_assign_seq
            (Mid := fun e => MInnerInv j e ∧ e 63 = .int j ∧
              e 64 = valOfZMod2 (M fk fj) ∧ e 65 = valOfZMod2 (M fj fk))
            (B₁ := 10 * B + 30)
            (fun e ⟨⟨⟨_, h58, _⟩, h62, _, _⟩, h63, _⟩ => by
              simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h58, h62, h63]
              have hv : (evalExpr e (.get (.var 58) (.var 63))).1 =
                  valOfFinVec (fun c => valOfZMod2 (M fj c)) id := by
                simp only [evalExpr, h58, h63, valOfZMod2Mat, valOfFinVec, valOfList,
                  Int.toNat_natCast]
                exact valOfFinVec_getD _ _ j hj
              rw [hv]; omega)
            (fun e ⟨⟨⟨h11, h58, h59⟩, h62, h61, h60⟩, h63, h64⟩ => by
              refine ⟨⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)]⟩,
                by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)]⟩, by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], ?_⟩
              simp only [envSet_self, evalExpr, h58, h62, h63, valOfZMod2Mat, valOfFinVec,
                valOfList, Int.toNat_natCast]
              rw [valOfFinVec_getD _ _ j hj]
              exact valOfFinVec_getD _ _ k hk)
            (detRun_assign_seq
              (Mid := fun e => MInnerInv j e ∧
                e 65 = .int ((((M fk fj).val : ℤ) + ((M fj fk).val : ℤ)) * (if s fj then 1 else 0)))
              (B₁ := 12 * B + 60)
              (fun e ⟨⟨⟨h11, _, _⟩, _, _, _⟩, h63, h64, h65⟩ => by
                simp only [evalExpr_cost_mul, evalExpr_cost_add, evalExpr_cost_get,
                  evalExpr_cost_var, evalExpr_val_var, h11, h63, h64, h65]
                have hv1 : (evalExpr e (.add (.var 64) (.var 65))).1 =
                    Val.int (((M fk fj).val : ℤ) + ((M fj fk).val : ℤ)) := by
                  simp [evalExpr, h64, h65, valOfZMod2, valOfNat]
                have hv2 : (evalExpr e (.get (.var 11) (.var 63))).1 = valOfBool (s fj) := by
                  simp only [evalExpr, h11, h63, valOfBitList, valOfList, Int.toNat_natCast]
                  rw [valOfBitList_getD (List.ofFn s) j (by simp [hj])]
                  simp [fj]
                have hmul := Nat.mul_le_mul hsumB hsjB
                rw [hv1, hv2]; omega)
              (fun e ⟨⟨⟨h11, h58, h59⟩, h62, h61, h60⟩, h63, h64, h65⟩ => by
                refine ⟨⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)]⟩,
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)]⟩, ?_⟩
                simp only [envSet_self, evalExpr, h11, h63, h64, h65, valOfBitList, valOfList,
                  valOfZMod2, valOfNat, Int.toNat_natCast]
                rw [valOfBitList_getD (List.ofFn s) j (by simp [hj])]
                simp only [List.getElem_ofFn, valOfBool]; rfl)
              (detRun_assign 60 (.mod (.add (.var 60) (.var 65)) (.const 2))
                (fun e => MInnerInv j e ∧
                  e 65 = .int ((((M fk fj).val : ℤ) + ((M fj fk).val : ℤ)) * (if s fj then 1 else 0)))
                (MInnerInv (j + 1)) 60
                (fun e ⟨⟨_, _, _, h60⟩, h65⟩ => by
                  have haB := bitLen_zmod2_val_le (maskRowSum fk j)
                  have haddB : (Val.int (((maskRowSum fk j).val : ℤ) +
                      (((M fk fj).val : ℤ) + ((M fj fk).val : ℤ)) * (if s fj then 1 else 0))).bitLen ≤ 4 := by
                    rcases zmod2_cases (maskRowSum fk j) with h | h <;>
                      rcases zmod2_cases (M fk fj) with h1 | h1 <;>
                      rcases zmod2_cases (M fj fk) with h2 | h2 <;>
                      cases s fj <;> simp [h, h1, h2] <;> decide
                  simp only [evalExpr_cost_mod, evalExpr_cost_add, evalExpr_cost_var,
                    evalExpr_cost_const, evalExpr_val_var, evalExpr_val_const, h60, h65, h2c, h2b]
                  have hv : (evalExpr e (.add (.var 60) (.var 65))).1 =
                      Val.int (((maskRowSum fk j).val : ℤ) +
                        (((M fk fj).val : ℤ) + ((M fj fk).val : ℤ)) * (if s fj then 1 else 0)) := by
                    simp [evalExpr, h60, h65]
                  rw [hv]; omega)
                (fun e ⟨⟨⟨h11, h58, h59⟩, h62, h61, h60⟩, h65⟩ => by
                  refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                    by rwa [envSet_ne _ (by decide)]⟩,
                    by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], ?_⟩
                  simp only [envSet_self, evalExpr, h60, h65]
                  rw [zmod2_add_qsum_mul_val]
                  congr 2
                  have htake : (List.finRange m).take (j + 1) = (List.finRange m).take j ++ [fj] := by
                    rw [List.take_succ_eq_append_getElem (by simp [hj])]; simp [fj]
                  simp only [maskRowSum, htake, List.map_append, List.map_singleton,
                    List.sum_append, List.sum_singleton])))))
        (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
    refine detRun_weaken
      (detRun_assign_seq
        (Mid := fun e => MaskOuterInv k e ∧ e 9 = .int m ∧ e 62 = .int k ∧
          e 60 = .int ((maskRowSum fk 0).val : ℤ))
        (B₁ := 2)
        (fun _ _ => by simp [evalExpr, h0c])
        (fun e ⟨⟨h11, h58, h59⟩, h62, h9⟩ =>
          ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)]⟩, by rwa [envSet_ne _ (by decide)],
           by rwa [envSet_ne _ (by decide)],
           by simp [envSet_self, evalExpr, maskRowSum]⟩)
        (detRun_assign_seq
          (Mid := fun e => MInnerInv 0 e ∧ e 9 = .int m)
          (B₁ := 4 * B + 10)
          (fun e ⟨⟨_, h58, _⟩, _, h62, _⟩ => by
            simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h58, h62]; omega)
          (fun e ⟨⟨h11, h58, h59⟩, h9, h62, h60⟩ => by
            refine ⟨⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)]⟩,
              by rwa [envSet_ne _ (by decide)], ?_, by rwa [envSet_ne _ (by decide)]⟩,
              by rwa [envSet_ne _ (by decide)]⟩
            simp only [envSet_self, evalExpr, h58, h62, valOfZMod2Mat, valOfFinVec, valOfList,
              Int.toNat_natCast]
            exact valOfFinVec_getD _ _ k hk)
          (detRun_seq hminner
            (detRun_assign 59 (.push (.var 59) (.var 60))
              (fun e => MInnerInv m e ∧ e 9 = .int m) (MaskOuterInv (k + 1)) (10 * B + 30)
              (fun e ⟨⟨⟨_, _, h59⟩, _, _, h60⟩, _⟩ => by
                have h60B := bitLen_zmod2_val_le (maskRowSum fk m)
                simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h59, h60]
                omega)
              (fun e ⟨⟨⟨h11, h58, h59⟩, _, _, h60⟩, _⟩ => by
                refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], ?_⟩
                simp only [envSet_self, evalExpr, h59, h60]
                have hbit : (Val.int ((maskRowSum fk m).val : ℤ)) =
                    valOfBool (matVecBits (M + Mᵀ) s fk) := by
                  rw [matVecBits, valOfBool_decide_eq_one]
                  congr 2
                  have hfull : maskRowSum fk m = ∑ c : Fin m, (M fk c + M c fk) * bv (s c) := by
                    simp only [maskRowSum, List.take_of_length_le (by simp : (List.finRange m).length ≤ m)]
                    exact sum_fin_take_eq _
                  rw [hfull]; rfl
                rw [hbit]
                have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [fk] := by
                  rw [List.take_succ_eq_append_getElem (by simp [hk])]; simp [fk]
                simp [htake])))))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by
        have hmul : m * (30 * B + 160 + 8 * m + 40) ≤ B * (38 * B + 200) :=
          Nat.mul_le_mul hm_le (by omega)
        have hB2 : B ≤ B ^ 2 := by nlinarith
        nlinarith)
  refine detRun_weaken houter
    (fun e ⟨h9, h11, h58, h59⟩ => ⟨⟨h11, h58, by simpa using h59⟩, h9⟩)
    (fun _ env' _ ⟨⟨_, _, h59⟩, _⟩ _ => by
      simpa [List.take_of_length_le (by simp : (List.finRange m).length ≤ m)] using h59)
    (by
      have hmul : m * (250 * B ^ 2 + 8 * m + 40) ≤ B * (250 * B ^ 2 + 8 * B + 40) :=
        Nat.mul_le_mul hm_le (by omega)
      have hB2 : B ≤ B ^ 2 := by nlinarith
      have hB3 : B ^ 2 ≤ B ^ 3 := by nlinarith
      nlinarith)

lemma buildWordTableProg_spec {Lr Lc Lin m : ℕ}
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) (B : ℕ) (hB4 : 4 ≤ B)
    (hQArrB : (valOfFinVec (fun idx => valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx))) id).bitLen ≤ B)
    (hBitsB : (valOfBitList (List.ofFn s)).bitLen ≤ 4 * B)
    (hm1 : m + 1 ≤ B) :
    DetRun buildWordTableProg
      (fun env =>
        env 9 = .int m ∧
        env 11 = valOfBitList (List.ofFn s) ∧
        env 46 = .int (2 ^ (Lr + Lc + Lin) : ℕ) ∧
        env 55 = valOfFinVec (fun idx => valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx))) id)
      (fun env' => env' 56 = wordTableVal Q s)
      (10000 * B ^ 4) := by
  set QArrVal := valOfFinVec (fun idx => valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx))) id
  have hpowL_le : 2 ^ (Lr + Lc + Lin) ≤ B := by
    have := length_le_bitLen_of_arr
      ((List.ofFn (id : Fin (2 ^ (Lr + Lc + Lin)) → Fin (2 ^ (Lr + Lc + Lin)))).map
        fun idx => valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx)))
    simp only [List.length_map, List.length_ofFn] at this
    exact le_trans this hQArrB
  have hm_le : m ≤ B := by omega
  set rowEnc : Fin (2 ^ (Lr + Lc + Lin)) → Val :=
    fun qIdx => valOfFinVec (fun k => valOfBool (wordEntry Q s qIdx k)) id
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun q env =>
    env 9 = .int m ∧ env 11 = valOfBitList (List.ofFn s) ∧ env 55 = QArrVal ∧
    env 56 = valOfList rowEnc ((List.finRange (2 ^ (Lr + Lc + Lin))).take q)
  have hbody_mods : (seqL [
      .assign 58 (.get (.var 55) (.var 57)),
      .assign 59 .emptyArr,
      corrBitProg,
      .assign 59 (.push (.var 59) (.var 60)),
      corrMaskProg,
      .assign 56 (.push (.var 56) (.var 59))
    ]).mods ⊆ {56, 58, 59, 60, 61, 62, 63, 64, 65} := by
    simp only [seqL, Stmt.mods]
    repeat' apply Finset.union_subset
    all_goals first
      | exact Finset.empty_subset _
      | exact Finset.Subset.trans corrBitProg_mods (by decide)
      | exact Finset.Subset.trans corrMaskProg_mods (by decide)
      | decide
  have houter : DetRun
      (forRangeProg 57 46 (seqL [
        .assign 58 (.get (.var 55) (.var 57)),
        .assign 59 .emptyArr,
        corrBitProg,
        .assign 59 (.push (.var 59) (.var 60)),
        corrMaskProg,
        .assign 56 (.push (.var 56) (.var 59))
      ]))
      (fun env => OuterInv 0 env ∧ env 46 = .int (2 ^ (Lr + Lc + Lin) : ℕ))
      (fun env' => OuterInv (2 ^ (Lr + Lc + Lin)) env' ∧ env' 46 = .int (2 ^ (Lr + Lc + Lin) : ℕ))
      (2 ^ (Lr + Lc + Lin) * (1000 * B ^ 3 + 8 * 2 ^ (Lr + Lc + Lin) + 40) +
        6 * 2 ^ (Lr + Lc + Lin) + 35) := by
    refine detRun_forRange (by decide)
      (fun h => by have := hbody_mods h; simp at this)
      (fun h => by have := hbody_mods h; simp at this)
      (2 ^ (Lr + Lc + Lin)) OuterInv (1000 * B ^ 3)
      (fun q env v ⟨h9, h11, h55, h56⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩)
      (fun q hq => ?_)
    set qIdx : Fin (2 ^ (Lr + Lc + Lin)) := ⟨q, hq⟩
    set M := Q (Prop21.bitsEquivFin (Lr + Lc + Lin) qIdx)
    have hqB : (Val.int q).bitLen ≤ B + 2 := bitLen_int_nat_le (le_trans (le_of_lt hq) hpowL_le)
    have hMB : (valOfZMod2Mat M).bitLen ≤ B + 1 := by
      have := Val.bitLen_getD_le
        ((List.ofFn (id : Fin (2 ^ (Lr + Lc + Lin)) → Fin (2 ^ (Lr + Lc + Lin)))).map
          fun idx => valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx))) q
      rw [valOfFinVec_getD _ _ q hq] at this
      exact le_trans this (Nat.add_le_add_right hQArrB 1)
    have htbl_q_B : (valOfList rowEnc ((List.finRange (2 ^ (Lr + Lc + Lin))).take q)).bitLen ≤
        6 * B ^ 2 + 1 := by
      have h1 := bitLen_valOfList_take_le rowEnc (List.finRange (2 ^ (Lr + Lc + Lin))) q
      have h2 : valOfList rowEnc (List.finRange (2 ^ (Lr + Lc + Lin))) = wordTableVal Q s := by
        simp only [wordTableVal, valOfFinVec, List.ofFn_eq_map, rowEnc, List.map_id]
      rw [h2] at h1
      exact le_trans h1 (bitLen_wordTableVal_le Q s B hpowL_le hm1)
    have hrowEncB : (rowEnc qIdx).bitLen ≤ 4 * B + 2 := by
      have := bitLen_valOfFinVec_le (enc := fun k => valOfBool (wordEntry Q s qIdx k)) (f := id)
        (B := 3) (fun _ => bitLen_valOfBool_le _)
      dsimp only [rowEnc]; omega
    have hrowEq : Val.arr (valOfBool (wordEntry Q s qIdx 0) ::
        (List.finRange m).map fun j => valOfBool (matVecBits (M + Mᵀ) s j)) = rowEnc qIdx := by
      simp only [rowEnc, valOfFinVec, valOfList, List.ofFn_succ, List.map_cons,
        List.ofFn_eq_map, List.map_map, Function.comp_def]
      rfl
    have hcb := detRun_frame (corrBitProg_spec M s B hB4 hm_le hMB hBitsB)
      (F := fun e => OuterInv q e ∧ e 58 = valOfZMod2Mat M ∧ e 59 = .arr [])
      (fun e e' hfr ⟨⟨h9, h11, h55, h56⟩, h58, h59⟩ =>
        ⟨⟨by rw [hfr 9 (fun h => by have := corrBitProg_mods h; simp at this), h9],
          by rw [hfr 11 (fun h => by have := corrBitProg_mods h; simp at this), h11],
          by rw [hfr 55 (fun h => by have := corrBitProg_mods h; simp at this), h55],
          by rw [hfr 56 (fun h => by have := corrBitProg_mods h; simp at this), h56]⟩,
         by rw [hfr 58 (fun h => by have := corrBitProg_mods h; simp at this), h58],
         by rw [hfr 59 (fun h => by have := corrBitProg_mods h; simp at this), h59]⟩)
    have hcm := detRun_frame (corrMaskProg_spec M s (wordEntry Q s qIdx 0) B hB4 hm_le hMB hBitsB)
      (F := fun e => OuterInv q e)
      (fun e e' hfr ⟨h9, h11, h55, h56⟩ =>
        ⟨by rw [hfr 9 (fun h => by have := corrMaskProg_mods h; simp at this), h9],
         by rw [hfr 11 (fun h => by have := corrMaskProg_mods h; simp at this), h11],
         by rw [hfr 55 (fun h => by have := corrMaskProg_mods h; simp at this), h55],
         by rw [hfr 56 (fun h => by have := corrMaskProg_mods h; simp at this), h56]⟩)
    refine detRun_weaken
      (detRun_assign_seq
        (Mid := fun e => OuterInv q e ∧ e 58 = valOfZMod2Mat M)
        (B₁ := 4 * B + 10)
        (fun e ⟨⟨_, _, h55, _⟩, h57, _⟩ => by
          simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h55, h57]; omega)
        (fun e ⟨⟨h9, h11, h55, h56⟩, h57, _⟩ => by
          refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩, ?_⟩
          simp only [envSet_self, evalExpr, h55, h57, QArrVal, valOfFinVec, valOfList,
            Int.toNat_natCast]
          exact valOfFinVec_getD _ _ q hq)
        (detRun_assign_seq
          (Mid := fun e => (e 9 = .int m ∧ e 11 = valOfBitList (List.ofFn s) ∧ e 58 = valOfZMod2Mat M) ∧
            (OuterInv q e ∧ e 58 = valOfZMod2Mat M ∧ e 59 = .arr []))
          (B₁ := 1)
          (fun _ _ => by simp [evalExpr])
          (fun e ⟨⟨h9, h11, h55, h56⟩, h58⟩ =>
            ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)]⟩,
             ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩,
              by rwa [envSet_ne _ (by decide)], by simp [envSet_self, evalExpr]⟩⟩)
          (detRun_seq hcb
            (detRun_assign_seq
              (Mid := fun e => (e 9 = .int m ∧ e 11 = valOfBitList (List.ofFn s) ∧
                e 58 = valOfZMod2Mat M ∧ e 59 = .arr [valOfBool (wordEntry Q s qIdx 0)]) ∧
                OuterInv q e)
              (B₁ := 12)
              (fun e ⟨h60, _, _, h59⟩ => by
                have := bitLen_zmod2_val_le (zquad M s)
                simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h59, h60,
                  Val.bitLen_arr, List.map_nil, List.sum_nil]; omega)
              (fun e ⟨h60, ⟨h9, h11, h55, h56⟩, h58, h59⟩ => by
                refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], ?_⟩,
                  ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                   by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩⟩
                simp only [envSet_self, evalExpr, h59, h60, List.nil_append]
                congr 2
                rw [wordEntry, Fin.cons_zero, Circ.corrBit, valOfBool_decide_eq_one])
              (detRun_seq hcm
                (detRun_assign 56 (.push (.var 56) (.var 59))
                  (fun e => e 59 = .arr (valOfBool (wordEntry Q s qIdx 0) ::
                    (List.finRange m).map fun j => valOfBool (matVecBits (M + Mᵀ) s j)) ∧ OuterInv q e)
                  (OuterInv (q + 1)) (14 * B ^ 2 + 20 * B)
                  (fun e ⟨h59, _, _, _, h56⟩ => by
                    rw [hrowEq] at h59
                    simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h56, h59]
                    omega)
                  (fun e ⟨h59, h9, h11, h55, h56⟩ => by
                    refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                      by rwa [envSet_ne _ (by decide)], ?_⟩
                    rw [hrowEq] at h59
                    simp only [envSet_self, evalExpr, h56, h59, valOfList]
                    have htake : (List.finRange (2 ^ (Lr + Lc + Lin))).take (q + 1) =
                        (List.finRange (2 ^ (Lr + Lc + Lin))).take q ++ [qIdx] := by
                      rw [List.take_succ_eq_append_getElem (by simp [hq])]; simp [qIdx]
                    simp [htake])))))))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by
        have hB2 : B ≤ B ^ 2 := by nlinarith
        have hB3 : B ^ 2 ≤ B ^ 3 := by nlinarith
        nlinarith)
  unfold buildWordTableProg seqL
  refine detRun_weaken
    (detRun_assign_seq
      (Mid := fun e => OuterInv 0 e ∧ e 46 = .int (2 ^ (Lr + Lc + Lin) : ℕ))
      (B₁ := 1)
      (fun _ _ => by simp [evalExpr])
      (fun e ⟨h9, h11, h46, h55⟩ =>
        ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
          by rwa [envSet_ne _ (by decide)], by simp [envSet_self, evalExpr, valOfList]⟩,
         by rwa [envSet_ne _ (by decide)]⟩)
      houter)
    (fun _ h => h)
    (fun _ env' _ ⟨⟨_, _, _, h56⟩, _⟩ _ => by
      rw [h56, List.take_of_length_le (by simp : (List.finRange (2 ^ (Lr + Lc + Lin))).length ≤ 2 ^ (Lr + Lc + Lin))]
      simp only [wordTableVal, valOfFinVec, List.ofFn_eq_map, rowEnc, List.map_id])
    (by
      have hmul : 2 ^ (Lr + Lc + Lin) * (1000 * B ^ 3 + 8 * 2 ^ (Lr + Lc + Lin) + 40) ≤
          B * (1000 * B ^ 3 + 8 * B + 40) :=
        Nat.mul_le_mul hpowL_le (by omega)
      have h1 : B ≤ B ^ 2 := by nlinarith
      have h2 : B ^ 2 ≤ B ^ 3 := by nlinarith
      have h3 : B ^ 3 ≤ B ^ 4 := by nlinarith
      nlinarith)

/-! ### `emitDecoderProg`: emits `Circ.decoder Lc (labColReg lab) ec` into register `67` -/

/-- Inner loop of `emitDecoderProg`: appends `decoderStep xW ecN (2 ^ s)` onto register `67`. -/
private def emitDecoderStepProg : DetProg :=
  forRangeProg 71 69 (seqL [
    .assign 72 (.get (.var 49) (.var 71)),
    .assign 73 (.get (.var 49) (.add (.var 71) (.var 69))),
    .assign 67 (.push (.var 67) (eArr4 (.const 9) (.var 72) (.var 70) (.var 73))),
    .assign 67 (.push (.var 67) (eArr3 (.const 5) (.var 73) (.var 72)))
  ])

private lemma emitDecoderStepProg_mods :
    emitDecoderStepProg.mods ⊆ {67, 71, 72, 73} := by
  simp only [emitDecoderStepProg, seqL, forRangeProg, Stmt.mods]
  repeat' apply Finset.union_subset
  all_goals first | exact Finset.empty_subset _ | decide

/-- Emits `gateListValOf w (Circ.decoder Lc (Prop21.labColReg lab) ec)` into register `67`,
reading `40 = Lr`, `41 = Lc`, `48 = labArr`, `49 = ecArr`. Modifies only `67..73`. -/
def emitDecoderProg : DetProg :=
  seqL [
    .assign 72 (.get (.var 49) (.const 0)),
    .assign 67 (.push .emptyArr (eArr2 (.const 1) (.var 72))),
    .assign 69 (.const 1),
    forRangeProg 68 41 (seqL [
      .assign 70 (.get (.var 48) (.sub (.sub (.add (.var 40) (.var 41)) (.const 1)) (.var 68))),
      emitDecoderStepProg,
      .assign 69 (.mul (.var 69) (.const 2))
    ])
  ]

lemma emitDecoderProg_mods :
    emitDecoderProg.mods ⊆ {67, 68, 69, 70, 71, 72, 73} := by
  simp only [emitDecoderProg, seqL, forRangeProg, Stmt.mods]
  repeat' apply Finset.union_subset
  all_goals first
    | exact Finset.empty_subset _
    | exact Finset.Subset.trans emitDecoderStepProg_mods (by decide)
    | decide

private lemma poly_step_le (B : ℕ) (hB4 : 4 ≤ B) :
    4 * B ≤ B ^ 2 ∧ 4 * B ^ 2 ≤ B ^ 3 ∧ 4 * B ^ 3 ≤ B ^ 4 ∧
    4 * B ^ 4 ≤ B ^ 5 ∧ 4 * B ^ 5 ≤ B ^ 6 ∧ 4 * B ^ 6 ≤ B ^ 7 := by
  have h1 : 4 * B ≤ B ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right B hB4
  have h2 : 4 * B ^ 2 ≤ B ^ 3 :=
    le_trans (Nat.mul_le_mul_right (B ^ 2) hB4) (le_of_eq (by ring))
  have h3 : 4 * B ^ 3 ≤ B ^ 4 :=
    le_trans (Nat.mul_le_mul_right (B ^ 3) hB4) (le_of_eq (by ring))
  have h4 : 4 * B ^ 4 ≤ B ^ 5 :=
    le_trans (Nat.mul_le_mul_right (B ^ 4) hB4) (le_of_eq (by ring))
  have h5 : 4 * B ^ 5 ≤ B ^ 6 :=
    le_trans (Nat.mul_le_mul_right (B ^ 5) hB4) (le_of_eq (by ring))
  have h6 : 4 * B ^ 6 ≤ B ^ 7 :=
    le_trans (Nat.mul_le_mul_right (B ^ 6) hB4) (le_of_eq (by ring))
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma gateListValOf_append_singleton {ι : Type*} (w : ι → ℕ)
    (gs : List (Gate ι)) (g : Gate ι) :
    Val.arr (gs.map (gateValOf w) ++ [gateValOf w g]) = gateListValOf w (gs ++ [g]) := by
  simp [gateListValOf, valOfList]

private lemma bitLen_gateListValOf_le_of_bound {ι : Type*} {w : ι → ℕ} {B_w : ℕ}
    (hw : ∀ v, (valOfNat (w v)).bitLen ≤ B_w) (gs : List (Gate ι)) :
    (gateListValOf w gs).bitLen ≤ 1 + gs.length * (12 + 3 * B_w) := by
  have h := bitLen_valOfList_le (enc := gateValOf w) (xs := gs) (B := 11 + 3 * B_w)
    (fun g _ => bitLen_gateValOf_le hw g)
  have hadd : 1 + (11 + 3 * B_w) = 12 + 3 * B_w := by omega
  rwa [hadd] at h

private lemma emitDecoderStepProg_spec {ι : Type*} (w : ι → ℕ) {Lc : ℕ}
    (ec : Bits (Fin Lc) → ι) (ecN : ℕ → ι)
    (hecN : ∀ (j : ℕ) (hj : j < 2 ^ Lc), ecN j = ec (Prop21.bitsEquivFin Lc ⟨j, hj⟩))
    (xW : ι) (pow : ℕ) (hpow2 : 2 * pow ≤ 2 ^ Lc)
    (pref : List (Gate ι)) (B : ℕ) (hB4 : 4 ≤ B)
    (hEcB : (valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id).bitLen ≤ B)
    (hxWB : (valOfNat (w xW)).bitLen ≤ B + 1)
    (hprefLen : pref.length ≤ 2 * B)
    (hprefGate : ∀ g ∈ pref, (gateValOf w g).bitLen ≤ 3 * B + 14) :
    DetRun emitDecoderStepProg
      (fun env =>
        env 49 = valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id ∧
        env 69 = .int pow ∧ env 70 = valOfNat (w xW) ∧ env 67 = gateListValOf w pref)
      (fun env' => env' 67 = gateListValOf w (pref ++ decoderStep xW ecN pow))
      (2000 * B ^ 3) := by
  have h5c : ((5 : ℤ).natAbs.size + 2) = 5 := by decide
  have h5b : (Val.int 5).bitLen = 5 := by decide
  have h9c : ((9 : ℤ).natAbs.size + 2) = 6 := by decide
  have h9b : (Val.int 9).bitLen = 6 := by decide
  set ecVal := valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id
  have hpowLc_le : 2 ^ Lc ≤ B := by
    have := length_le_bitLen_of_arr
      ((List.ofFn (id : Fin (2 ^ Lc) → Fin (2 ^ Lc))).map fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx))))
    simp only [List.length_map, List.length_ofFn] at this
    exact le_trans this hEcB
  have hpow_le : pow ≤ B := by omega
  have hpowB : (Val.int pow).bitLen ≤ B + 2 := bitLen_int_nat_le hpow_le
  have hecWireB : ∀ (j : ℕ) (hj : j < 2 ^ Lc), (valOfNat (w (ecN j))).bitLen ≤ B + 1 := by
    intro j hj
    rw [hecN j hj]
    have := Val.bitLen_getD_le
      ((List.ofFn (id : Fin (2 ^ Lc) → Fin (2 ^ Lc))).map fun k => valOfNat (w (ec (Prop21.bitsEquivFin Lc k)))) j
    rw [valOfFinVec_getD _ _ j hj] at this
    exact le_trans this (Nat.add_le_add_right hEcB 1)
  set InnerInv : ℕ → (ℕ → Val) → Prop := fun idx env =>
    env 49 = ecVal ∧ env 70 = valOfNat (w xW) ∧
    env 67 = gateListValOf w (pref ++
      (List.range idx).flatMap fun j =>
        [Gate.toffoli (ecN j) xW (ecN (pow + j)), Gate.cnot (ecN (pow + j)) (ecN j)])
  have hloop : DetRun emitDecoderStepProg
      (fun env => InnerInv 0 env ∧ env 69 = .int pow)
      (fun env' => InnerInv pow env' ∧ env' 69 = .int pow)
      (pow * (1000 * B ^ 2 + 8 * pow + 40) + 6 * pow + 35) := by
    refine detRun_forRange (by decide)
      (by simp [seqL, Stmt.mods]) (by simp [seqL, Stmt.mods])
      pow InnerInv (1000 * B ^ 2)
      (fun idx env v ⟨h49, h70, h67⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)]⟩)
      (fun idx hidx => ?_)
    have hlt1 : idx < 2 ^ Lc := by omega
    have hlt2 : pow + idx < 2 ^ Lc := by omega
    have hidxB : (Val.int idx).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
    have hsumIdxB : (Val.int ((idx : ℤ) + (pow : ℤ))).bitLen ≤ B + 2 := by
      have : (idx : ℤ) + (pow : ℤ) = ((idx + pow : ℕ) : ℤ) := by push_cast; rfl
      rw [this]; exact bitLen_int_nat_le (by omega)
    have hw1 : (valOfNat (w (ecN idx))).bitLen ≤ B + 1 := hecWireB idx hlt1
    have hw2 : (valOfNat (w (ecN (pow + idx)))).bitLen ≤ B + 1 := hecWireB (pow + idx) hlt2
    set curList := pref ++ (List.range idx).flatMap fun j =>
      [Gate.toffoli (ecN j) xW (ecN (pow + j)), Gate.cnot (ecN (pow + j)) (ecN j)]
    have hcurB : (gateListValOf w curList).bitLen ≤ 1 + 4 * B * (15 + 3 * B) := by
      have h1 := bitLen_valOfList_le (enc := gateValOf w) (xs := curList) (B := 3 * B + 14)
        (fun g hg => by
          simp only [curList, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with hg | ⟨j, hj, rfl | rfl⟩
          · exact hprefGate g hg
          · have hwa := hecWireB j (by omega)
            have hwb := hecWireB (pow + j) (by omega)
            simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, h9b]; omega
          · have hwa := hecWireB j (by omega)
            have hwb := hecWireB (pow + j) (by omega)
            simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, h5b]; omega)
      have hlen : curList.length ≤ 4 * B := by
        have hl2 : ((List.range idx).flatMap fun j =>
            [Gate.toffoli (ecN j) xW (ecN (pow + j)),
             Gate.cnot (ecN (pow + j)) (ecN j)]).length = 2 * idx := by
          simp [List.length_flatMap, List.map_const', List.sum_replicate]; omega
        simp only [curList, List.length_append, hl2]; omega
      have hmul : curList.length * (1 + (3 * B + 14)) ≤ 4 * B * (15 + 3 * B) :=
        Nat.mul_le_mul hlen (by omega)
      exact le_trans h1 (by omega)
    set gTof := Gate.toffoli (ecN idx) xW (ecN (pow + idx))
    set gCx := Gate.cnot (ecN (pow + idx)) (ecN idx)
    have hgTofB : (gateValOf w gTof).bitLen ≤ 3 * B + 14 := by
      simp only [gTof, gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, h9b]; omega
    have hgCxB : (gateValOf w gCx).bitLen ≤ 2 * B + 11 := by
      simp only [gCx, gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, h5b]; omega
    have hcurB_quad : (gateListValOf w curList).bitLen ≤ 12 * B ^ 2 + 60 * B + 1 := by
      have : 4 * B * (15 + 3 * B) = 12 * B ^ 2 + 60 * B := by ring
      omega
    refine detRun_weaken
      (detRun_assign_seq
        (Mid := fun e => InnerInv idx e ∧ e 71 = .int idx ∧ e 69 = .int pow ∧
          e 72 = valOfNat (w (ecN idx)))
        (B₁ := 4 * B + 10)
        (fun e ⟨⟨h49, _, _⟩, h71, _⟩ => by
          simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h49, h71]; omega)
        (fun e ⟨⟨h49, h70, h67⟩, h71, h69⟩ => by
          refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)]⟩,
            by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], ?_⟩
          simp only [envSet_self, evalExpr, h49, h71, ecVal, valOfFinVec, valOfList,
            Int.toNat_natCast]
          rw [valOfFinVec_getD _ _ idx hlt1, hecN idx hlt1]; rfl)
        (detRun_assign_seq
          (Mid := fun e => InnerInv idx e ∧ e 72 = valOfNat (w (ecN idx)) ∧
            e 73 = valOfNat (w (ecN (pow + idx))))
          (B₁ := 8 * B + 30)
          (fun e ⟨⟨h49, _, _⟩, h71, h69, _⟩ => by
            simp only [evalExpr_cost_get, evalExpr_cost_add, evalExpr_cost_var,
              evalExpr_val_var, h49, h71, h69]
            have hv : (evalExpr e (.add (.var 71) (.var 69))).1 =
                Val.int ((idx : ℤ) + (pow : ℤ)) := by simp [evalExpr, h71, h69]
            rw [hv]; omega)
          (fun e ⟨⟨h49, h70, h67⟩, h71, h69, h72⟩ => by
            refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)]⟩, by rwa [envSet_ne _ (by decide)], ?_⟩
            have hadd : ((idx : ℤ) + (pow : ℤ)).toNat = pow + idx := by omega
            simp only [envSet_self, evalExpr, h49, h71, h69, ecVal, valOfFinVec, valOfList, hadd]
            rw [valOfFinVec_getD _ _ (pow + idx) hlt2, hecN (pow + idx) hlt2]; rfl)
          (detRun_assign_seq
            (Mid := fun e => e 49 = ecVal ∧ e 70 = valOfNat (w xW) ∧
              e 72 = valOfNat (w (ecN idx)) ∧ e 73 = valOfNat (w (ecN (pow + idx))) ∧
              e 67 = gateListValOf w (curList ++ [gTof]))
            (B₁ := 30 * B ^ 2 + 200 * B)
            (fun e ⟨⟨_, h70, h67⟩, h72, h73⟩ => by
              change e 67 = gateListValOf w curList at h67
              have h4 := evalExpr_eArr4 e (.const 9) (.var 72) (.var 70) (.var 73)
              have h4v : (evalExpr e (eArr4 (.const 9) (.var 72) (.var 70) (.var 73))).1 =
                  gateValOf w gTof := by
                rw [h4.1]; simp [evalExpr, h72, h70, h73, gTof, gateValOf]
              simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h67, h4v]
              simp only [evalExpr_cost_const, evalExpr_cost_var, evalExpr_val_const,
                evalExpr_val_var, h72, h70, h73, h9c, h9b] at h4
              omega)
            (fun e ⟨⟨h49, h70, h67⟩, h72, h73⟩ => by
              change e 67 = gateListValOf w curList at h67
              refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], ?_⟩
              have h4 := evalExpr_eArr4 e (.const 9) (.var 72) (.var 70) (.var 73)
              have h4v : (evalExpr e (eArr4 (.const 9) (.var 72) (.var 70) (.var 73))).1 =
                  gateValOf w gTof := by
                rw [h4.1]; simp [evalExpr, h72, h70, h73, gTof, gateValOf]
              simp only [envSet_self, evalExpr, h67, gateListValOf, valOfList, h4v,
                List.map_append, List.map_singleton])
            (detRun_assign 67 (.push (.var 67) (eArr3 (.const 5) (.var 73) (.var 72)))
              (fun e => e 49 = ecVal ∧ e 70 = valOfNat (w xW) ∧
                e 72 = valOfNat (w (ecN idx)) ∧ e 73 = valOfNat (w (ecN (pow + idx))) ∧
                e 67 = gateListValOf w (curList ++ [gTof]))
              (InnerInv (idx + 1)) (30 * B ^ 2 + 200 * B)
              (fun e ⟨_, _, h72, h73, h67⟩ => by
                have h3 := evalExpr_eArr3 e (.const 5) (.var 73) (.var 72)
                have h3v : (evalExpr e (eArr3 (.const 5) (.var 73) (.var 72))).1 =
                    gateValOf w gCx := by
                  rw [h3.1]; simp [evalExpr, h72, h73, gCx, gateValOf]
                have hcur1B : (gateListValOf w (curList ++ [gTof])).bitLen ≤
                    12 * B ^ 2 + 63 * B + 16 := by
                  simp only [gateListValOf, valOfList, List.map_append, List.map_singleton,
                    Val.bitLen_push] at hcurB_quad ⊢
                  omega
                simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h67, h3v]
                simp only [evalExpr_cost_const, evalExpr_cost_var, evalExpr_val_const,
                  evalExpr_val_var, h72, h73, h5c, h5b] at h3
                omega)
              (fun e ⟨h49, h70, h72, h73, h67⟩ => by
                refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], ?_⟩
                have h3 := evalExpr_eArr3 e (.const 5) (.var 73) (.var 72)
                have h3v : (evalExpr e (eArr3 (.const 5) (.var 73) (.var 72))).1 =
                    gateValOf w gCx := by
                  rw [h3.1]; simp [evalExpr, h72, h73, gCx, gateValOf]
                simp only [envSet_self, evalExpr, h67, gateListValOf, valOfList, h3v]
                rw [gateListValOf_append_singleton]
                congr 1
                simp only [curList, List.range_succ, List.flatMap_append, List.flatMap_cons,
                  List.flatMap_nil, List.append_nil, List.append_assoc, gTof, gCx]
                rfl)))))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by
        have hB2 : B ≤ B ^ 2 := by nlinarith
        omega)
  refine detRun_weaken hloop
    (fun e ⟨h49, h69, h70, h67⟩ => ⟨⟨h49, h70, by simpa using h67⟩, h69⟩)
    (fun _ env' _ ⟨⟨_, _, h67⟩, _⟩ _ => h67)
    (by
      have hmul : pow * (1000 * B ^ 2 + 8 * pow + 40) ≤ B * (1000 * B ^ 2 + 8 * B + 40) :=
        Nat.mul_le_mul hpow_le (by omega)
      have hB2 : B ≤ B ^ 2 := by nlinarith
      have hB3 : B ^ 2 ≤ B ^ 3 := by nlinarith
      nlinarith)

lemma emitDecoderProg_spec {ι : Type*} (w : ι → ℕ) {Lr Lc Lin : ℕ}
    (lab : Fin (Lr + Lc + Lin) → ι) (ec : Bits (Fin Lc) → ι)
    (B : ℕ) (hB4 : 4 ≤ B)
    (hLabB : (valOfFinVec (fun i => valOfNat (w (lab i))) id).bitLen ≤ B)
    (hEcB : (valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id).bitLen ≤ B) :
    DetRun emitDecoderProg
      (fun env =>
        env 40 = .int Lr ∧ env 41 = .int Lc ∧
        env 48 = valOfFinVec (fun i => valOfNat (w (lab i))) id ∧
        env 49 = valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id)
      (fun env' => env' 67 = gateListValOf w (Circ.decoder Lc (Prop21.labColReg lab) ec))
      (5000 * B ^ 4) := by
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h0b : (Val.int 0).bitLen = 2 := by decide
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have h2c : ((2 : ℤ).natAbs.size + 2) = 4 := by decide
  have h2b : (Val.int 2).bitLen = 4 := by decide
  have h5b : (Val.int 5).bitLen = 5 := by decide
  have h9b : (Val.int 9).bitLen = 6 := by decide
  set labVal := valOfFinVec (fun i => valOfNat (w (lab i))) id
  set ecVal := valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id
  have hpowLc_le : 2 ^ Lc ≤ B := by
    have := length_le_bitLen_of_arr
      ((List.ofFn (id : Fin (2 ^ Lc) → Fin (2 ^ Lc))).map fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx))))
    simp only [List.length_map, List.length_ofFn] at this
    exact le_trans this hEcB
  have hlabLen_le : Lr + Lc + Lin ≤ B := by
    have := length_le_bitLen_of_arr
      ((List.ofFn (id : Fin (Lr + Lc + Lin) → Fin (Lr + Lc + Lin))).map fun i => valOfNat (w (lab i)))
    simp only [List.length_map, List.length_ofFn] at this
    exact le_trans this hLabB
  have hLr_le : Lr ≤ B := by omega
  have hLc_le : Lc ≤ B := by omega
  have hecWireB : ∀ idx : Fin (2 ^ Lc), (valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))).bitLen ≤ B + 1 := by
    intro idx
    have := Val.bitLen_getD_le
      ((List.ofFn (id : Fin (2 ^ Lc) → Fin (2 ^ Lc))).map fun j => valOfNat (w (ec (Prop21.bitsEquivFin Lc j)))) idx.1
    rw [valOfFinVec_getD _ _ idx.1 idx.2] at this
    exact le_trans this (Nat.add_le_add_right hEcB 1)
  have hlabWireB : ∀ i : Fin (Lr + Lc + Lin), (valOfNat (w (lab i))).bitLen ≤ B + 1 := by
    intro i
    have := Val.bitLen_getD_le
      ((List.ofFn (id : Fin (Lr + Lc + Lin) → Fin (Lr + Lc + Lin))).map fun j => valOfNat (w (lab j))) i.1
    rw [valOfFinVec_getD _ _ i.1 i.2] at this
    exact le_trans this (Nat.add_le_add_right hLabB 1)
  set ecN : ℕ → ι := fun j =>
    if h : j < 2 ^ Lc then ec (Prop21.bitsEquivFin Lc ⟨j, h⟩) else ec (fun _ => false)
  set decPrefix : ℕ → List (Gate ι) := fun s =>
    [Gate.x (ecN 0)] ++
      (List.range s).flatMap fun step =>
        if h : step < Lc then
          decoderStep (Prop21.labColReg lab ⟨Lc - 1 - step, by omega⟩) ecN (2 ^ step)
        else []
  have hdecPrefix_len : ∀ s ≤ Lc, (decPrefix s).length = 2 * 2 ^ s - 1 := by
    intro s hs
    induction s with
    | zero => simp [decPrefix]
    | succ s ih =>
        have hih := ih (by omega)
        simp only [decPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, ← List.append_assoc, List.length_append] at hih ⊢
        rw [hih, dif_pos (by omega)]
        have hstep_len : (decoderStep (Prop21.labColReg lab ⟨Lc - 1 - s, by omega⟩) ecN (2 ^ s)).length =
            2 * 2 ^ s := by
          simp [decoderStep, List.length_flatMap, List.map_const', List.sum_replicate]; omega
        have hp : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        rw [hstep_len, pow_succ]; omega
  have hgate_mem_B : ∀ (s : ℕ) (hs : s ≤ Lc) (g : Gate ι), g ∈ decPrefix s →
      (gateValOf w g).bitLen ≤ 3 * B + 14 := by
    intro s hs g hg
    simp only [decPrefix, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range] at hg
    rcases hg with rfl | ⟨step, hstep, hg⟩
    · have h0 : 0 < 2 ^ Lc := by positivity
      have hw0 : (valOfNat (w (ecN 0))).bitLen ≤ B + 1 := by
        simpa [ecN, dif_pos h0] using hecWireB ⟨0, h0⟩
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, h1b]; omega
    · rw [dif_pos (by omega)] at hg
      simp only [decoderStep, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      rcases hg with ⟨idx, hidx, rfl | rfl⟩
      · have hpow_le : 2 ^ (step + 1) ≤ 2 ^ Lc := Nat.pow_le_pow_right (by decide) (by omega)
        have hlt1 : idx < 2 ^ Lc := by rw [pow_succ] at hpow_le; omega
        have hlt2 : 2 ^ step + idx < 2 ^ Lc := by rw [pow_succ] at hpow_le; omega
        have hw1 : (valOfNat (w (ecN idx))).bitLen ≤ B + 1 := by
          simpa [ecN, dif_pos hlt1] using hecWireB ⟨idx, hlt1⟩
        have hw2 : (valOfNat (w (ecN (2 ^ step + idx)))).bitLen ≤ B + 1 := by
          simpa [ecN, dif_pos hlt2] using hecWireB ⟨2 ^ step + idx, hlt2⟩
        have hwx : (valOfNat (w (Prop21.labColReg lab ⟨Lc - 1 - step, by omega⟩))).bitLen ≤ B + 1 :=
          hlabWireB _
        simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, h9b]; omega
      · have hpow_le : 2 ^ (step + 1) ≤ 2 ^ Lc := Nat.pow_le_pow_right (by decide) (by omega)
        have hlt1 : idx < 2 ^ Lc := by rw [pow_succ] at hpow_le; omega
        have hlt2 : 2 ^ step + idx < 2 ^ Lc := by rw [pow_succ] at hpow_le; omega
        have hw1 : (valOfNat (w (ecN idx))).bitLen ≤ B + 1 := by
          simpa [ecN, dif_pos hlt1] using hecWireB ⟨idx, hlt1⟩
        have hw2 : (valOfNat (w (ecN (2 ^ step + idx)))).bitLen ≤ B + 1 := by
          simpa [ecN, dif_pos hlt2] using hecWireB ⟨2 ^ step + idx, hlt2⟩
        simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, h5b]; omega
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun s env =>
    env 40 = .int Lr ∧ env 48 = labVal ∧ env 49 = ecVal ∧
    env 69 = .int (2 ^ s : ℕ) ∧ env 67 = gateListValOf w (decPrefix s)
  have hbody_mods : (seqL [
      .assign 70 (.get (.var 48) (.sub (.sub (.add (.var 40) (.var 41)) (.const 1)) (.var 68))),
      emitDecoderStepProg,
      .assign 69 (.mul (.var 69) (.const 2))
    ]).mods ⊆ {67, 69, 70, 71, 72, 73} := by
    simp only [seqL, Stmt.mods]
    repeat' apply Finset.union_subset
    all_goals first
      | exact Finset.empty_subset _
      | exact Finset.Subset.trans emitDecoderStepProg_mods (by decide)
      | decide
  have houter : DetRun
      (forRangeProg 68 41 (seqL [
        .assign 70 (.get (.var 48) (.sub (.sub (.add (.var 40) (.var 41)) (.const 1)) (.var 68))),
        emitDecoderStepProg,
        .assign 69 (.mul (.var 69) (.const 2))
      ]))
      (fun env => OuterInv 0 env ∧ env 41 = .int Lc)
      (fun env' => OuterInv Lc env' ∧ env' 41 = .int Lc)
      (Lc * (2500 * B ^ 3 + 8 * Lc + 40) + 6 * Lc + 35) := by
    refine detRun_forRange (by decide)
      (fun h => by have := hbody_mods h; simp at this)
      (fun h => by have := hbody_mods h; simp at this)
      Lc OuterInv (2500 * B ^ 3)
      (fun s env v ⟨h40, h48, h49, h69, h67⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)]⟩)
      (fun s hs => ?_)
    have hpowS_le : 2 ^ (s + 1) ≤ 2 ^ Lc := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2_le : 2 * 2 ^ s ≤ 2 ^ Lc := by rw [pow_succ] at hpowS_le; omega
    have hpow_leB : 2 ^ s ≤ B := by omega
    have hsB : (Val.int s).bitLen ≤ B + 2 := bitLen_int_nat_le (le_trans (le_of_lt hs) hLc_le)
    have hLrB : (Val.int Lr).bitLen ≤ B + 2 := bitLen_int_nat_le hLr_le
    have hLcB : (Val.int Lc).bitLen ≤ B + 2 := bitLen_int_nat_le hLc_le
    have hpowB : (Val.int (2 ^ s : ℕ)).bitLen ≤ B + 2 := bitLen_int_nat_le hpow_leB
    set xW := Prop21.labColReg lab ⟨Lc - 1 - s, by omega⟩
    have hxWB : (valOfNat (w xW)).bitLen ≤ B + 1 := hlabWireB _
    have hprefLen : (decPrefix s).length ≤ 2 * B := by
      have := hdecPrefix_len s (le_of_lt hs); omega
    have hstep := detRun_frame
      (emitDecoderStepProg_spec w ec ecN (fun j hj => by simp [ecN, dif_pos hj])
        xW (2 ^ s) hpow2_le (decPrefix s) B hB4 hEcB hxWB hprefLen (hgate_mem_B s (le_of_lt hs)))
      (F := fun e => e 40 = .int Lr ∧ e 48 = labVal ∧ e 49 = ecVal ∧ e 69 = .int (2 ^ s : ℕ))
      (fun e e' hfr ⟨h40, h48, h49, h69⟩ =>
        ⟨by rw [hfr 40 (fun h => by have := emitDecoderStepProg_mods h; simp at this), h40],
         by rw [hfr 48 (fun h => by have := emitDecoderStepProg_mods h; simp at this), h48],
         by rw [hfr 49 (fun h => by have := emitDecoderStepProg_mods h; simp at this), h49],
         by rw [hfr 69 (fun h => by have := emitDecoderStepProg_mods h; simp at this), h69]⟩)
    refine detRun_weaken
      (detRun_assign_seq
        (Mid := fun e =>
          (e 49 = ecVal ∧ e 69 = .int (2 ^ s : ℕ) ∧ e 70 = valOfNat (w xW) ∧
            e 67 = gateListValOf w (decPrefix s)) ∧
          (e 40 = .int Lr ∧ e 48 = labVal ∧ e 49 = ecVal ∧ e 69 = .int (2 ^ s : ℕ)))
        (B₁ := 20 * B + 60)
        (fun e ⟨⟨h40, h48, _, _, _⟩, h68, h41⟩ => by
          have hadd1 : (Val.int ((Lr : ℤ) + (Lc : ℤ))).bitLen ≤ 2 * B + 2 := by
            have : (Lr : ℤ) + (Lc : ℤ) = ((Lr + Lc : ℕ) : ℤ) := by push_cast; rfl
            rw [this]; exact bitLen_int_nat_le (by omega)
          have hsub1 : (Val.int ((Lr : ℤ) + (Lc : ℤ) - 1)).bitLen ≤ 2 * B + 2 := by
            have : (Lr : ℤ) + (Lc : ℤ) - 1 = ((Lr + Lc - 1 : ℕ) : ℤ) := by omega
            rw [this]; exact bitLen_int_nat_le (by omega)
          have hsub2 : (Val.int ((Lr : ℤ) + (Lc : ℤ) - 1 - (s : ℤ))).bitLen ≤ 2 * B + 2 := by
            have : (Lr : ℤ) + (Lc : ℤ) - 1 - (s : ℤ) = ((Lr + Lc - 1 - s : ℕ) : ℤ) := by omega
            rw [this]; exact bitLen_int_nat_le (by omega)
          simp only [evalExpr_cost_get, evalExpr_cost_sub, evalExpr_cost_add, evalExpr_cost_var,
            evalExpr_cost_const, evalExpr_val_var, evalExpr_val_const, h40, h41, h48, h68, h1c, h1b]
          have hv1 : (evalExpr e (.add (.var 40) (.var 41))).1 = Val.int ((Lr : ℤ) + (Lc : ℤ)) := by
            simp [evalExpr, h40, h41]
          have hv2 : (evalExpr e (.sub (.add (.var 40) (.var 41)) (.const 1))).1 =
              Val.int ((Lr : ℤ) + (Lc : ℤ) - 1) := by
            simp [evalExpr, h40, h41]
          have hv3 : (evalExpr e (.sub (.sub (.add (.var 40) (.var 41)) (.const 1)) (.var 68))).1 =
              Val.int ((Lr : ℤ) + (Lc : ℤ) - 1 - (s : ℤ)) := by
            simp [evalExpr, h40, h41, h68]
          rw [hv1, hv2, hv3]; omega)
        (fun e ⟨⟨h40, h48, h49, h69, h67⟩, h68, h41⟩ => by
          refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], ?_,
            by rwa [envSet_ne _ (by decide)]⟩,
            ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
             by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩⟩
          have hidx_eq : ((Lr : ℤ) + (Lc : ℤ) - 1 - (s : ℤ)).toNat = Lr + (Lc - 1 - s) := by omega
          have hlt : Lr + (Lc - 1 - s) < Lr + Lc + Lin := by omega
          simp only [envSet_self, evalExpr, h40, h41, h48, h68, labVal, valOfFinVec, valOfList, hidx_eq]
          rw [valOfFinVec_getD _ _ (Lr + (Lc - 1 - s)) hlt]
          rfl)
        (detRun_seq hstep
          (detRun_assign 69 (.mul (.var 69) (.const 2))
            (fun e => e 67 = gateListValOf w (decPrefix s ++ decoderStep xW ecN (2 ^ s)) ∧
              e 40 = .int Lr ∧ e 48 = labVal ∧ e 49 = ecVal ∧ e 69 = .int (2 ^ s : ℕ))
            (OuterInv (s + 1)) (5 * B + 25)
            (fun e ⟨_, _, _, _, h69⟩ => by
              simp only [evalExpr_cost_mul, evalExpr_cost_var, evalExpr_cost_const,
                evalExpr_val_var, evalExpr_val_const, h69, h2c, h2b]; omega)
            (fun e ⟨h67, h40, h48, h49, h69⟩ => by
              refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], ?_, ?_⟩
              · simp only [envSet_self, evalExpr, h69, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
              · rw [envSet_ne _ (by decide), h67]
                congr 1
                simp only [decPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
                  List.flatMap_nil, List.append_nil, ← List.append_assoc, dif_pos hs, xW]))))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by
        have ⟨h2, h3, _, _, _, _⟩ := poly_step_le B hB4
        omega)
  -- Assemble full `emitDecoderProg`
  have h0lt : 0 < 2 ^ Lc := by positivity
  have hw0 : (valOfNat (w (ecN 0))).bitLen ≤ B + 1 := by
    simpa [ecN, dif_pos h0lt] using hecWireB ⟨0, h0lt⟩
  unfold emitDecoderProg seqL
  refine detRun_weaken
    (detRun_assign_seq
      (Mid := fun e => e 40 = .int Lr ∧ e 41 = .int Lc ∧ e 48 = labVal ∧ e 49 = ecVal ∧
        e 72 = valOfNat (w (ecN 0)))
      (B₁ := 2 * B + 8)
      (fun e ⟨_, _, _, h49⟩ => by
        simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
          evalExpr_val_var, evalExpr_val_const, h49, h0c, h0b]; omega)
      (fun e ⟨h40, h41, h48, h49⟩ => by
        refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
          by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], ?_⟩
        simp only [envSet_self, evalExpr, h49, ecVal, valOfFinVec, valOfList, Int.toNat_zero]
        rw [valOfFinVec_getD _ _ 0 h0lt]
        simp [ecN, dif_pos h0lt])
      (detRun_assign_seq
        (Mid := fun e => e 40 = .int Lr ∧ e 41 = .int Lc ∧ e 48 = labVal ∧ e 49 = ecVal ∧
          e 67 = gateListValOf w (decPrefix 0))
        (B₁ := 4 * B + 30)
        (fun e ⟨_, _, _, _, h72⟩ => by
          have h2 := evalExpr_eArr2 e (.const 1) (.var 72)
          have h2v : (evalExpr e (eArr2 (.const 1) (.var 72))).1 = gateValOf w (Gate.x (ecN 0)) := by
            rw [h2.1]; simp [evalExpr, h72, gateValOf]
          have hgxB : (gateValOf w (Gate.x (ecN 0))).bitLen ≤ B + 7 := by
            simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, h1b]; omega
          simp only [evalExpr_cost_push, evalExpr_cost_emptyArr, evalExpr_val_emptyArr, h2v,
            Val.bitLen_arr, List.map_nil, List.sum_nil]
          simp only [evalExpr_cost_const, evalExpr_cost_var, evalExpr_val_const,
            evalExpr_val_var, h72, h1c, h1b] at h2
          omega)
        (fun e ⟨h40, h41, h48, h49, h72⟩ => by
          refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], ?_⟩
          have h2 := evalExpr_eArr2 e (.const 1) (.var 72)
          have h2v : (evalExpr e (eArr2 (.const 1) (.var 72))).1 = gateValOf w (Gate.x (ecN 0)) := by
            rw [h2.1]; simp [evalExpr, h72, gateValOf]
          simp only [envSet_self, evalExpr, h2v, List.nil_append, decPrefix, List.range_zero,
            List.flatMap_nil, List.append_nil, gateListValOf, valOfList, List.map_singleton])
        (detRun_assign_seq
          (Mid := fun e => OuterInv 0 e ∧ e 41 = .int Lc)
          (B₁ := 3)
          (fun _ _ => by simp [evalExpr, h1c])
          (fun e ⟨h40, h41, h48, h49, h67⟩ =>
            ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by simp [envSet_self, evalExpr],
              by rwa [envSet_ne _ (by decide)]⟩, by rwa [envSet_ne _ (by decide)]⟩)
          houter)))
    (fun _ h => h)
    (fun _ env' _ ⟨⟨_, _, _, _, h67⟩, _⟩ _ => by
      rw [h67]
      congr 1
      exact iterDecoder_eq_decoder Lc (Prop21.labColReg lab) ec ecN (fun j hj => by
        simp [ecN, dif_pos hj]))
    (by
      have hmul : Lc * (2500 * B ^ 3 + 8 * Lc + 40) ≤ B * (2500 * B ^ 3 + 8 * B + 40) :=
        Nat.mul_le_mul hLc_le (by omega)
      have hexp : B * (2500 * B ^ 3 + 8 * B + 40) = 2500 * B ^ 4 + 8 * B ^ 2 + 40 * B := by ring
      have ⟨h2, h3, h4, _, _, _⟩ := poly_step_le B hB4
      omega)

/-! ## Section 10: `BitWhile` evaluators for `dfsLinMap`, `ctrlXor`, `legalWordApply`, and `extCorr` -/

private lemma StackInv.mono_cap {stkVal : Val} {sp : ℕ} {live : List Val} {c₁ c₂ : ℕ}
    (h : StackInv stkVal sp live c₁) (hle : c₁ ≤ c₂) : StackInv stkVal sp live c₂ := by
  rcases h with ⟨xs, h1, h2, h3, h4, h5⟩
  exact ⟨xs, h1, h2, le_trans h3 hle, h4, h5⟩

private lemma pow_two_max_log_le (b : ℕ) (hb : 1 ≤ b) :
    2 ^ (max 1 (Nat.log 2 b)) ≤ 2 * b := by
  by_cases h : Nat.log 2 b = 0
  · simp [h]; omega
  · have hmax : max 1 (Nat.log 2 b) = Nat.log 2 b := by omega
    rw [hmax]
    have hlog := Nat.pow_log_le_self 2 (by omega : b ≠ 0)
    omega

private lemma length_dfsBlocks_le_quad {ι : Type*} {a b : ℕ} (hb : 1 ≤ b) (B : ℕ)
    (haB : a ≤ B) (hbB : b ≤ B) (y : Fin b → ι) (acc : ι) (x : Fin a → ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) :
    (Prop21.dfsBlocks (max 1 (Nat.log 2 b)) (le_max_left 1 _) y acc x M).length ≤ 5 * B ^ 2 := by
  set s := max 1 (Nat.log 2 b)
  have hs1 : 1 ≤ s := le_max_left 1 _
  have h1 := Prop21.length_dfsBlocks_le s hs1 y acc x M
  have hdiv : (a + s - 1) / s ≤ a := by
    cases a with
    | zero =>
        have : (0 + s - 1) < s := by omega
        exact Nat.le_of_eq (Nat.div_eq_of_lt this)
    | succ a' =>
        have hle : a' + 1 + s - 1 ≤ s * (a' + 1) := by
          have := Nat.mul_le_mul_left (a' + 1) hs1
          have := Nat.mul_comm s (a' + 1)
          have h2 : a' * s ≥ a' := Nat.le_mul_of_pos_right a' (by omega)
          have h3 : (a' + 1) * s = a' * s + s := Nat.succ_mul a' s
          omega
        exact Nat.div_le_of_le_mul hle
  have h2pow : 2 ^ s ≤ 2 * b := pow_two_max_log_le b hb
  have hblk : 2 * (2 ^ s - 1) + b ≤ 5 * B := by omega
  have hmul : ((a + s - 1) / s) * (2 * (2 ^ s - 1) + b) ≤ B * (5 * B) :=
    Nat.mul_le_mul (le_trans hdiv haB) hblk
  have hsq : B * (5 * B) = 5 * B ^ 2 := by ring
  change (Prop21.dfsBlocks s hs1 y acc x M).length ≤ 5 * B ^ 2
  omega

private lemma extMat_extCorrTable_eq {Lr Lc Lin m : ℕ}
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) (rIdx : Fin (2 ^ Lc * (m + 1))) (cIdx : Fin (2 ^ Lr * 2 ^ Lin)) :
    decide (Prop21.extMat (Prop21.extCorrTable Q s) rIdx cIdx = 1) =
      wordEntry Q s
        ⟨((cIdx.1 / 2 ^ Lin) * 2 ^ Lc + rIdx.1 / (m + 1)) * 2 ^ Lin + cIdx.1 % 2 ^ Lin, by
          have h1 : cIdx.1 / 2 ^ Lin < 2 ^ Lr :=
            Nat.div_lt_of_lt_mul (by have := cIdx.2; linarith [mul_comm (2 ^ Lr) (2 ^ Lin)])
          have h2 : rIdx.1 / (m + 1) < 2 ^ Lc :=
            Nat.div_lt_of_lt_mul (by have := rIdx.2; linarith [mul_comm (2 ^ Lc) (m + 1)])
          have h3 : cIdx.1 % 2 ^ Lin < 2 ^ Lin := Nat.mod_lt _ (by positivity)
          have h12 : (cIdx.1 / 2 ^ Lin) * 2 ^ Lc + rIdx.1 / (m + 1) < 2 ^ (Lr + Lc) := by
            rw [pow_add]
            have := Nat.mul_le_mul_right (2 ^ Lc) (show cIdx.1 / 2 ^ Lin + 1 ≤ 2 ^ Lr by omega)
            rw [Nat.add_mul, one_mul] at this; omega
          rw [pow_add]
          have := Nat.mul_le_mul_right (2 ^ Lin)
            (show (cIdx.1 / 2 ^ Lin) * 2 ^ Lc + rIdx.1 / (m + 1) + 1 ≤ 2 ^ (Lr + Lc) by omega)
          rw [Nat.add_mul, one_mul] at this; omega⟩
        ⟨rIdx.1 % (m + 1), Nat.mod_lt _ (by omega)⟩ := by
  simp only [Prop21.extMat, Matrix.of_apply, eIn_eq_div_mod, eOut_eq_div_mod Lc (m + 1) (by omega),
    Prop21.extCorrTable, joinRCI_bitsEquivFin]
  change decide (bv (wordEntry Q s _ _) = 1) = wordEntry Q s _ _
  cases wordEntry Q s _ _ <;> decide

/-- Encode a `DfsFrame` into `Val`: tag `0` = `[0, colIdx, k, rows]`, tag `1` = `[1, gate]`. -/
def dfsFrameValOf {a b : ℕ} {ι : Type*} (w : ι → ℕ) : DfsFrame a b ι → Val
  | .gate g => .arr [.int 1, gateValOf w g]
  | .block colIdx k _ rows =>
      .arr [.int 0, .int colIdx, .int k, valOfList (fun r : Fin b => .int r.1) rows]

private lemma bitLen_rowsVal_le {b : ℕ} (rows : List (Fin b)) (B : ℕ)
    (hb : b ≤ B) (hlen : rows.length ≤ B) :
    (valOfList (fun r : Fin b => Val.int r.1) rows).bitLen ≤ B ^ 2 + 3 * B + 1 := by
  have h := bitLen_valOfList_le (enc := fun r : Fin b => Val.int r.1) (xs := rows) (B := B + 2)
    (fun r _ => bitLen_int_nat_le (by have := r.2; omega))
  have hmul : rows.length * (1 + (B + 2)) ≤ B * (B + 3) := Nat.mul_le_mul hlen (by omega)
  have hsq : B * (B + 3) = B ^ 2 + 3 * B := by ring
  omega

/-- Validity invariant on a `DfsFrame` ensuring its `Val` encoding has size `O(B^2)`. -/
private def DfsFrameValid {a b : ℕ} {ι : Type*} (w : ι → ℕ) (B : ℕ) : DfsFrame a b ι → Prop
  | .gate g => (gateValOf w g).bitLen ≤ 3 * B + 14
  | .block _ _ _ rows => rows.length ≤ b

private lemma bitLen_dfsFrameValOf_le {a b : ℕ} {ι : Type*} (w : ι → ℕ) (B : ℕ) (hB4 : 4 ≤ B)
    (haB : a ≤ B) (hbB : b ≤ B) (f : DfsFrame a b ι) (hf : DfsFrameValid w B f) :
    (dfsFrameValOf w f).bitLen ≤ 3 * B ^ 2 + 20 * B := by
  have h0b : (Val.int 0).bitLen = 2 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have ⟨h2, _, _, _, _, _⟩ := poly_step_le B hB4
  cases f with
  | gate g =>
      simp only [DfsFrameValid] at hf
      simp only [dfsFrameValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, h1b]
      omega
  | block colIdx k hle rows =>
      simp only [DfsFrameValid] at hf
      have hcolB : (Val.int colIdx).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
      have hkB : (Val.int k).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
      have hrowsB := bitLen_rowsVal_le rows B hbB (le_trans hf hbB)
      simp only [dfsFrameValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, h0b]
      omega

private lemma sum_bitLen_dfsFrames_le {a b : ℕ} {ι : Type*} (w : ι → ℕ) (B : ℕ) (hB4 : 4 ≤ B)
    (haB : a ≤ B) (hbB : b ≤ B) (live : List (DfsFrame a b ι))
    (hlen : live.length ≤ 8 * B)
    (hall : ∀ f ∈ live, DfsFrameValid w B f) :
    ((live.map (dfsFrameValOf w)).map fun x => 1 + x.bitLen).sum ≤ 70 * B ^ 3 := by
  set M := 1 + (3 * B ^ 2 + 20 * B)
  have hsum : ∀ (l : List (DfsFrame a b ι)),
      (∀ f ∈ l, (dfsFrameValOf w f).bitLen ≤ 3 * B ^ 2 + 20 * B) →
      ((l.map (dfsFrameValOf w)).map fun x => 1 + x.bitLen).sum ≤ l.length * M := by
    intro l hl
    induction l with
    | nil => simp
    | cons f fs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [Nat.succ_mul]
        have h1 := hl f List.mem_cons_self
        have h2 := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
        omega
  have h1 := hsum live (fun f hf => bitLen_dfsFrameValOf_le w B hB4 haB hbB f (hall f hf))
  have h2 : live.length * M ≤ (8 * B) * M := Nat.mul_le_mul_right _ hlen
  have hexp : (8 * B) * M = 24 * B ^ 3 + 160 * B ^ 2 + 8 * B := by dsimp only [M]; ring
  have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
  omega

private lemma length_le_pops_sum {a b : ℕ} {ι : Type*} (live : List (DfsFrame a b ι)) :
    live.length ≤ (live.map DfsFrame.pops).sum := by
  induction live with
  | nil => simp
  | cons f fs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := f.pops_pos
      omega

/-! ### `dfsLeafProg`, `dfsFilterRowsProg`, `dfsSplitProg`, `dfsBlockProg`, `emitDfsLinMapProg` -/

/-- Leaf step of `dfsBlock` (`k = 0`): appends `rows.map (fun r => Gate.cnot acc (W (eOut r)))`
onto register `67`, reading `50 = WArr`, `51 = accW`, `85 = rowsVal`. Modifies only `67, 88..91`. -/
private def dfsLeafProg : DetProg :=
  seqL [
    .assign 89 (.len (.var 85)),
    forRangeProg 88 89 (seqL [
      .assign 90 (.get (.var 85) (.var 88)),
      .assign 91 (.get (.var 50) (.var 90)),
      .assign 67 (.push (.var 67) (eArr3 (.const 5) (.var 51) (.var 91)))
    ])
  ]

private lemma dfsLeafProg_mods : dfsLeafProg.mods ⊆ {67, 88, 89, 90, 91} := by
  simp only [dfsLeafProg, seqL, forRangeProg, Stmt.mods]
  repeat' apply Finset.union_subset
  all_goals first | exact Finset.empty_subset _ | decide

private lemma dfsLeafProg_spec {ι : Type*} (w : ι → ℕ) {Lc m : ℕ}
    (W : Bits (Fin Lc) × Fin (m + 1) → ι) (acc : ι)
    (rows : List (Fin (2 ^ Lc * (m + 1)))) (emitted : List (Gate ι))
    (B : ℕ) (hB4 : 4 ≤ B)
    (hWArrB : (valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id).bitLen ≤ B)
    (haccB : (valOfNat (w acc)).bitLen ≤ B + 1)
    (hrowsLen : rows.length ≤ B)
    (hemLen : emitted.length + rows.length ≤ 6 * B ^ 2)
    (hemGate : ∀ g ∈ emitted, (gateValOf w g).bitLen ≤ 3 * B + 14) :
    DetRun dfsLeafProg
      (fun env =>
        env 50 = valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id ∧
        env 51 = valOfNat (w acc) ∧
        env 85 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows ∧
        env 67 = gateListValOf w emitted)
      (fun env' =>
        env' 67 = gateListValOf w (emitted ++ rows.map fun r => Gate.cnot acc (W (Prop21.eOut Lc (m + 1) r))))
      (120 * B ^ 4) := by
  have h5c : ((5 : ℤ).natAbs.size + 2) = 5 := by decide
  have h5b : (Val.int 5).bitLen = 5 := by decide
  set WArrVal := valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id
  set rowsVal := valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => Val.int r.1) rows
  have hb_le : 2 ^ Lc * (m + 1) ≤ B := by
    have := length_le_bitLen_of_arr
      ((List.ofFn (id : Fin (2 ^ Lc * (m + 1)) → Fin (2 ^ Lc * (m + 1)))).map
        fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx))))
    simp only [List.length_map, List.length_ofFn] at this
    exact le_trans this hWArrB
  have hrowsB : rowsVal.bitLen ≤ B ^ 2 + 3 * B + 1 := bitLen_rowsVal_le rows B hb_le hrowsLen
  have hWwireB : ∀ r : Fin (2 ^ Lc * (m + 1)), (valOfNat (w (W (Prop21.eOut Lc (m + 1) r)))).bitLen ≤ B + 1 := by
    intro r
    have := Val.bitLen_getD_le
      ((List.ofFn (id : Fin (2 ^ Lc * (m + 1)) → Fin (2 ^ Lc * (m + 1)))).map
        fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) r.1
    rw [valOfFinVec_getD _ _ r.1 r.2] at this
    exact le_trans this (Nat.add_le_add_right hWArrB 1)
  set Inv : ℕ → (ℕ → Val) → Prop := fun i env =>
    env 50 = WArrVal ∧ env 51 = valOfNat (w acc) ∧ env 85 = rowsVal ∧
    env 67 = gateListValOf w (emitted ++ (rows.take i).map fun r => Gate.cnot acc (W (Prop21.eOut Lc (m + 1) r)))
  have hloop : DetRun
      (forRangeProg 88 89 (seqL [
        .assign 90 (.get (.var 85) (.var 88)),
        .assign 91 (.get (.var 50) (.var 90)),
        .assign 67 (.push (.var 67) (eArr3 (.const 5) (.var 51) (.var 91)))
      ]))
      (fun env => Inv 0 env ∧ env 89 = .int rows.length)
      (fun env' => Inv rows.length env' ∧ env' 89 = .int rows.length)
      (rows.length * (100 * B ^ 3 + 8 * rows.length + 40) + 6 * rows.length + 35) := by
    refine detRun_forRange (by decide)
      (by simp [seqL, Stmt.mods]) (by simp [seqL, Stmt.mods])
      rows.length Inv (100 * B ^ 3)
      (fun i env v ⟨h50, h51, h85, h67⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩)
      (fun i hi => ?_)
    set r := rows[i]'hi
    have hiB : (Val.int i).bitLen ≤ B + 2 := bitLen_int_nat_le (le_trans (le_of_lt hi) hrowsLen)
    have hrB : (Val.int r.1).bitLen ≤ B + 2 := bitLen_int_nat_le (by have := r.2; omega)
    have hwRB := hWwireB r
    set curList := emitted ++ (rows.take i).map fun x => Gate.cnot acc (W (Prop21.eOut Lc (m + 1) x))
    have hcurB : (gateListValOf w curList).bitLen ≤ 45 * B ^ 3 := by
      have h1 := bitLen_valOfList_le (enc := gateValOf w) (xs := curList) (B := 3 * B + 14)
        (fun g hg => by
          simp only [curList, List.mem_append, List.mem_map] at hg
          rcases hg with hg | ⟨x, _, rfl⟩
          · exact hemGate g hg
          · have hwx := hWwireB x
            simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, h5b]; omega)
      have hlen : curList.length ≤ 6 * B ^ 2 := by
        simp only [curList, List.length_append, List.length_map, List.length_take]; omega
      have hmul : curList.length * (1 + (3 * B + 14)) ≤ (6 * B ^ 2) * (15 + 3 * B) :=
        Nat.mul_le_mul hlen (by omega)
      have hexp : (6 * B ^ 2) * (15 + 3 * B) = 18 * B ^ 3 + 90 * B ^ 2 := by ring
      have ⟨_, h3, _, _, _, _⟩ := poly_step_le B hB4
      unfold gateListValOf; omega
    set gCx := Gate.cnot acc (W (Prop21.eOut Lc (m + 1) r))
    have hgCxB : (gateValOf w gCx).bitLen ≤ 2 * B + 11 := by
      simp only [gCx, gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, h5b]; omega
    refine detRun_weaken
      (detRun_assign_seq
        (Mid := fun e => Inv i e ∧ e 90 = .int r.1)
        (B₁ := 2 * B ^ 2 + 10 * B + 10)
        (fun e ⟨⟨_, _, h85, _⟩, h88, _⟩ => by
          simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h85, h88]; omega)
        (fun e ⟨⟨h50, h51, h85, h67⟩, h88, _⟩ => by
          refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩, ?_⟩
          simp only [envSet_self, evalExpr, h85, h88, rowsVal, valOfList, Int.toNat_natCast]
          exact valOfList_getD _ rows i hi)
        (detRun_assign_seq
          (Mid := fun e => Inv i e ∧ e 91 = valOfNat (w (W (Prop21.eOut Lc (m + 1) r))))
          (B₁ := 4 * B + 10)
          (fun e ⟨⟨h50, _, _, _⟩, h90⟩ => by
            simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h50, h90]; omega)
          (fun e ⟨⟨h50, h51, h85, h67⟩, h90⟩ => by
            refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩, ?_⟩
            simp only [envSet_self, evalExpr, h50, h90, WArrVal, valOfFinVec, valOfList,
              Int.toNat_natCast]
            rw [valOfFinVec_getD _ _ r.1 r.2]; rfl)
          (detRun_assign 67 (.push (.var 67) (eArr3 (.const 5) (.var 51) (.var 91)))
            (fun e => Inv i e ∧ e 91 = valOfNat (w (W (Prop21.eOut Lc (m + 1) r))))
            (Inv (i + 1)) (90 * B ^ 3 + 20 * B + 60)
            (fun e ⟨⟨_, h51, _, h67⟩, h91⟩ => by
              change e 67 = gateListValOf w curList at h67
              have h3 := evalExpr_eArr3 e (.const 5) (.var 51) (.var 91)
              have h3v : (evalExpr e (eArr3 (.const 5) (.var 51) (.var 91))).1 = gateValOf w gCx := by
                rw [h3.1]; simp [evalExpr, h51, h91, gCx, gateValOf]
              simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h67, h3v]
              simp only [evalExpr_cost_const, evalExpr_cost_var, evalExpr_val_const,
                evalExpr_val_var, h51, h91, h5c, h5b] at h3
              omega)
            (fun e ⟨⟨h50, h51, h85, h67⟩, h91⟩ => by
              change e 67 = gateListValOf w curList at h67
              refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], ?_⟩
              have h3 := evalExpr_eArr3 e (.const 5) (.var 51) (.var 91)
              have h3v : (evalExpr e (eArr3 (.const 5) (.var 51) (.var 91))).1 = gateValOf w gCx := by
                rw [h3.1]; simp [evalExpr, h51, h91, gCx, gateValOf]
              simp only [envSet_self, evalExpr, h67, gateListValOf, valOfList, h3v]
              rw [gateListValOf_append_singleton]
              congr 1
              simp only [curList, List.take_succ_eq_append_getElem hi, List.map_append,
                List.map_singleton, List.append_assoc, gCx, r]))))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by
        have ⟨h2, h3, _, _, _, _⟩ := poly_step_le B hB4
        omega)
  unfold dfsLeafProg seqL
  refine detRun_weaken
    (detRun_assign_seq
      (Mid := fun e => Inv 0 e ∧ e 89 = .int rows.length)
      (B₁ := 2 * B ^ 2 + 6 * B + 2)
      (fun e ⟨_, _, h85, _⟩ => by
        simp only [evalExpr_cost_len, evalExpr_cost_var, evalExpr_val_var, h85]; omega)
      (fun e ⟨h50, h51, h85, h67⟩ =>
        ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
          by rwa [envSet_ne _ (by decide)], by rw [envSet_ne _ (by decide), h67]; simp⟩,
         by simp [envSet_self, evalExpr, h85, rowsVal, valOfList]⟩)
      hloop)
    (fun _ h => h)
    (fun _ env' _ ⟨⟨_, _, _, h67⟩, _⟩ _ => by simpa [List.take_length] using h67)
    (by
      have hmul : rows.length * (100 * B ^ 3 + 8 * rows.length + 40) ≤
          B * (100 * B ^ 3 + 8 * B + 40) := Nat.mul_le_mul hrowsLen (by omega)
      have hexp : B * (100 * B ^ 3 + 8 * B + 40) = 100 * B ^ 4 + 8 * B ^ 2 + 40 * B := by ring
      have ⟨h2, h3, h4, _, _, _⟩ := poly_step_le B hB4
      omega)

/-- Partition `rows` (`85`) by column `colIdx` (`83`) of `extMat (extCorrTable Q s)` into
`rows0` (`86`) and `rows1` (`87`). Modifies only `86..95`. -/
private def dfsFilterRowsProg : DetProg :=
  seqL [
    .assign 91 (.div (.var 83) (.var 45)),
    .assign 92 (.mod (.var 83) (.var 45)),
    .assign 86 .emptyArr,
    .assign 87 .emptyArr,
    .assign 89 (.len (.var 85)),
    forRangeProg 88 89 (seqL [
      .assign 90 (.get (.var 85) (.var 88)),
      .assign 93 (.div (.var 90) (.var 66)),
      .assign 94 (.mod (.var 90) (.var 66)),
      .assign 95 (.get (.get (.var 56)
        (.add (.mul (.add (.mul (.var 91) (.var 44)) (.var 93)) (.var 45)) (.var 92)))
        (.var 94)),
      .ite (.var 95)
        (.assign 87 (.push (.var 87) (.var 90)))
        (.assign 86 (.push (.var 86) (.var 90)))
    ])
  ]

private lemma dfsFilterRowsProg_mods :
    dfsFilterRowsProg.mods ⊆ {86, 87, 88, 89, 90, 91, 92, 93, 94, 95} := by
  simp only [dfsFilterRowsProg, seqL, forRangeProg, Stmt.mods]
  repeat' apply Finset.union_subset
  all_goals first | exact Finset.empty_subset _ | decide

private lemma dfsFilterRowsProg_spec {Lr Lc Lin m : ℕ}
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) (colIdx : Fin (2 ^ Lr * 2 ^ Lin))
    (rows : List (Fin (2 ^ Lc * (m + 1)))) (B : ℕ) (hB4 : 4 ≤ B)
    (haB : 2 ^ Lr * 2 ^ Lin ≤ B) (hbB : 2 ^ Lc * (m + 1) ≤ B)
    (hpowL : 2 ^ (Lr + Lc + Lin) ≤ B) (hm1 : m + 1 ≤ B) (hrowsLen : rows.length ≤ B) :
    DetRun dfsFilterRowsProg
      (fun env =>
        env 44 = .int (2 ^ Lc : ℕ) ∧ env 45 = .int (2 ^ Lin : ℕ) ∧
        env 56 = wordTableVal Q s ∧ env 66 = .int (m + 1 : ℕ) ∧
        env 83 = .int colIdx.1 ∧
        env 85 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows)
      (fun env' =>
        env' 86 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1)
          (rows.filter fun r => !decide (Prop21.extMat (Prop21.extCorrTable Q s) r colIdx = 1)) ∧
        env' 87 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1)
          (rows.filter fun r => decide (Prop21.extMat (Prop21.extCorrTable Q s) r colIdx = 1)))
      (100 * B ^ 3) := by
  set M := Prop21.extMat (Prop21.extCorrTable Q s)
  set rowsVal := valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => Val.int r.1) rows
  have hrowsB : rowsVal.bitLen ≤ B ^ 2 + 3 * B + 1 := bitLen_rowsVal_le rows B hbB hrowsLen
  have hwtB : (wordTableVal Q s).bitLen ≤ 6 * B ^ 2 + 1 := bitLen_wordTableVal_le Q s B hpowL hm1
  have hpowLr_le : 2 ^ Lr ≤ B := by
    have : 1 ≤ 2 ^ Lin := Nat.one_le_two_pow
    have := Nat.mul_le_mul_left (2 ^ Lr) this; omega
  have hpowLc_le : 2 ^ Lc ≤ B := by
    have := Nat.mul_le_mul_left (2 ^ Lc) (show 1 ≤ m + 1 by omega); omega
  have hpowLin_le : 2 ^ Lin ≤ B := by
    have : 1 ≤ 2 ^ Lr := Nat.one_le_two_pow
    have := Nat.mul_le_mul_right (2 ^ Lin) this; omega
  have hcolB : (Val.int colIdx.1).bitLen ≤ B + 2 := bitLen_int_nat_le (by have := colIdx.2; omega)
  have hpowLcB : (Val.int (2 ^ Lc : ℕ)).bitLen ≤ B + 2 := bitLen_int_nat_le hpowLc_le
  have hpowLinB : (Val.int (2 ^ Lin : ℕ)).bitLen ≤ B + 2 := bitLen_int_nat_le hpowLin_le
  have hm1B : (Val.int (m + 1 : ℕ)).bitLen ≤ B + 2 := bitLen_int_nat_le hm1
  set ir : ℕ := colIdx.1 / 2 ^ Lin
  set ia : ℕ := colIdx.1 % 2 ^ Lin
  have hir_lt : ir < 2 ^ Lr :=
    Nat.div_lt_of_lt_mul (by have := colIdx.2; linarith [mul_comm (2 ^ Lr) (2 ^ Lin)])
  have hia_lt : ia < 2 ^ Lin := Nat.mod_lt _ (by positivity)
  have hirB : (Val.int ir).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
  have hiaB : (Val.int ia).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
  set Inv : ℕ → (ℕ → Val) → Prop := fun i env =>
    env 44 = .int (2 ^ Lc : ℕ) ∧ env 45 = .int (2 ^ Lin : ℕ) ∧
    env 56 = wordTableVal Q s ∧ env 66 = .int (m + 1 : ℕ) ∧
    env 85 = rowsVal ∧ env 91 = .int ir ∧ env 92 = .int ia ∧
    env 86 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1)
      ((rows.take i).filter fun r => !decide (M r colIdx = 1)) ∧
    env 87 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1)
      ((rows.take i).filter fun r => decide (M r colIdx = 1))
  have hloop : DetRun
      (forRangeProg 88 89 (seqL [
        .assign 90 (.get (.var 85) (.var 88)),
        .assign 93 (.div (.var 90) (.var 66)),
        .assign 94 (.mod (.var 90) (.var 66)),
        .assign 95 (.get (.get (.var 56)
          (.add (.mul (.add (.mul (.var 91) (.var 44)) (.var 93)) (.var 45)) (.var 92)))
          (.var 94)),
        .ite (.var 95)
          (.assign 87 (.push (.var 87) (.var 90)))
          (.assign 86 (.push (.var 86) (.var 90)))
      ]))
      (fun env => Inv 0 env ∧ env 89 = .int rows.length)
      (fun env' => Inv rows.length env' ∧ env' 89 = .int rows.length)
      (rows.length * (80 * B ^ 2 + 8 * rows.length + 40) + 6 * rows.length + 35) := by
    refine detRun_forRange (by decide)
      (by simp [seqL, Stmt.mods]) (by simp [seqL, Stmt.mods])
      rows.length Inv (80 * B ^ 2)
      (fun i env v ⟨h44, h45, h56, h66, h85, h91, h92, h86, h87⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)]⟩)
      (fun i hi => ?_)
    set r := rows[i]'hi
    have hiB : (Val.int i).bitLen ≤ B + 2 := bitLen_int_nat_le (le_trans (le_of_lt hi) hrowsLen)
    have hrB : (Val.int r.1).bitLen ≤ B + 2 := bitLen_int_nat_le (by have := r.2; omega)
    set ic : ℕ := r.1 / (m + 1)
    set kk : ℕ := r.1 % (m + 1)
    have hic_lt : ic < 2 ^ Lc :=
      Nat.div_lt_of_lt_mul (by have := r.2; linarith [mul_comm (2 ^ Lc) (m + 1)])
    have hkk_lt : kk < m + 1 := Nat.mod_lt _ (by omega)
    have hicB : (Val.int ic).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
    have hkkB : (Val.int kk).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
    have hprod1_le : ir * 2 ^ Lc + ic < 2 ^ (Lr + Lc) := by
      rw [pow_add]
      have := Nat.mul_le_mul_right (2 ^ Lc) (show ir + 1 ≤ 2 ^ Lr by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have hq_lt : (ir * 2 ^ Lc + ic) * 2 ^ Lin + ia < 2 ^ (Lr + Lc + Lin) := by
      rw [pow_add]
      have := Nat.mul_le_mul_right (2 ^ Lin) (show ir * 2 ^ Lc + ic + 1 ≤ 2 ^ (Lr + Lc) by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    set qIdx : Fin (2 ^ (Lr + Lc + Lin)) := ⟨(ir * 2 ^ Lc + ic) * 2 ^ Lin + ia, hq_lt⟩
    set bit : Bool := decide (M r colIdx = 1)
    have hbit_eq : wordEntry Q s qIdx ⟨kk, hkk_lt⟩ = bit :=
      (extMat_extCorrTable_eq Q s r colIdx).symm
    have hr0B : (valOfList (fun x : Fin (2 ^ Lc * (m + 1)) => Val.int x.1)
        ((rows.take i).filter fun x => !decide (M x colIdx = 1))).bitLen ≤ B ^ 2 + 3 * B + 1 :=
      bitLen_rowsVal_le _ B hbB (le_trans (List.length_filter_le _ _) (by simp; omega))
    have hr1B : (valOfList (fun x : Fin (2 ^ Lc * (m + 1)) => Val.int x.1)
        ((rows.take i).filter fun x => decide (M x colIdx = 1))).bitLen ≤ B ^ 2 + 3 * B + 1 :=
      bitLen_rowsVal_le _ B hbB (le_trans (List.length_filter_le _ _) (by simp; omega))
    have hite : DetRun
        (.ite (.var 95)
          (.assign 87 (.push (.var 87) (.var 90)))
          (.assign 86 (.push (.var 86) (.var 90))))
        (fun e => Inv i e ∧ e 90 = .int r.1 ∧ e 95 = valOfBool bit)
        (Inv (i + 1)) (4 * B ^ 2 + 12 * B + 20) := by
      refine detRun_weaken (detRun_ite
        (Cg := 3) (Bt := 2 * B ^ 2 + 10 * B + 10) (Bf := 2 * B ^ 2 + 10 * B + 10)
        (fun e ⟨_, _, h95⟩ => by
          have := bitLen_valOfBool_le bit
          simp only [evalExpr_cost_var, h95]; omega)
        (detRun_assign 87 (.push (.var 87) (.var 90))
          (fun e => (Inv i e ∧ e 90 = .int r.1 ∧ e 95 = valOfBool bit) ∧
            (evalExpr e (.var 95)).1.toBool = true)
          (Inv (i + 1)) (2 * B ^ 2 + 10 * B + 10)
          (fun e ⟨⟨⟨_, _, _, _, _, _, _, _, h87⟩, h90, _⟩, _⟩ => by
            simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h87, h90]; omega)
          (fun e ⟨⟨⟨h44, h45, h56, h66, h85, h91, h92, h86, h87⟩, h90, h95⟩, hcond⟩ => by
            have hbt : bit = true := by
              simp only [evalExpr, h95, valOfBool] at hcond
              cases h : bit <;> simp [h] at hcond; rfl
            refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], ?_, ?_⟩
            · rw [envSet_ne _ (by decide), h86]
              congr 1
              rw [List.take_succ_eq_append_getElem hi, List.filter_append]
              change _ = _ ++ ([r].filter fun x => !decide (M x colIdx = 1))
              have hnot : (!decide (M r colIdx = 1)) = false := by simp [bit] at hbt; simp [hbt]
              simp [hnot]
            · simp only [envSet_self, evalExpr, h87, h90, valOfList]
              rw [List.take_succ_eq_append_getElem hi, List.filter_append]
              change Val.arr (_ ++ [Val.int r.1]) =
                Val.arr ((_ ++ [r].filter fun x => decide (M x colIdx = 1)).map _)
              have hpos : decide (M r colIdx = 1) = true := hbt
              simp [hpos]))
        (detRun_assign 86 (.push (.var 86) (.var 90))
          (fun e => (Inv i e ∧ e 90 = .int r.1 ∧ e 95 = valOfBool bit) ∧
            (evalExpr e (.var 95)).1.toBool = false)
          (Inv (i + 1)) (2 * B ^ 2 + 10 * B + 10)
          (fun e ⟨⟨⟨_, _, _, _, _, _, _, h86, _⟩, h90, _⟩, _⟩ => by
            simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h86, h90]; omega)
          (fun e ⟨⟨⟨h44, h45, h56, h66, h85, h91, h92, h86, h87⟩, h90, h95⟩, hcond⟩ => by
            have hbf : bit = false := by
              simp only [evalExpr, h95, valOfBool] at hcond
              cases h : bit <;> simp [h] at hcond; rfl
            refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], ?_, ?_⟩
            · simp only [envSet_self, evalExpr, h86, h90, valOfList]
              rw [List.take_succ_eq_append_getElem hi, List.filter_append]
              change Val.arr (_ ++ [Val.int r.1]) =
                Val.arr ((_ ++ [r].filter fun x => !decide (M x colIdx = 1)).map _)
              have hnot : (!decide (M r colIdx = 1)) = true := by simp [bit] at hbf; simp [hbf]
              simp [hnot]
            · rw [envSet_ne _ (by decide), h87]
              congr 1
              rw [List.take_succ_eq_append_getElem hi, List.filter_append]
              change _ = _ ++ ([r].filter fun x => decide (M x colIdx = 1))
              have hpos : decide (M r colIdx = 1) = false := hbf
              simp [hpos])))
        (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
    refine detRun_weaken
      (detRun_assign_seq
        (Mid := fun e => Inv i e ∧ e 90 = .int r.1)
        (B₁ := 2 * B ^ 2 + 10 * B + 10)
        (fun e ⟨⟨_, _, _, _, h85, _, _, _, _⟩, h88, _⟩ => by
          simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h85, h88]; omega)
        (fun e ⟨⟨h44, h45, h56, h66, h85, h91, h92, h86, h87⟩, h88, _⟩ => by
          refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)]⟩, ?_⟩
          simp only [envSet_self, evalExpr, h85, h88, rowsVal, valOfList, Int.toNat_natCast]
          exact valOfList_getD _ rows i hi)
        (detRun_assign_seq
          (Mid := fun e => Inv i e ∧ e 90 = .int r.1 ∧ e 93 = .int ic)
          (B₁ := 2 * B ^ 2 + 10 * B + 10)
          (fun e ⟨⟨_, _, _, h66, _, _, _, _, _⟩, h90⟩ => by
            simp only [evalExpr_cost_div, evalExpr_cost_var, evalExpr_val_var, h90, h66]
            have hmul := Nat.mul_le_mul hrB hm1B
            have hsq : (B + 2) * (B + 2) = B ^ 2 + 4 * B + 4 := by ring
            omega)
          (fun e ⟨⟨h44, h45, h56, h66, h85, h91, h92, h86, h87⟩, h90⟩ => by
            refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)]⟩, by rwa [envSet_ne _ (by decide)], ?_⟩
            simp only [envSet_self, evalExpr, h90, h66, ic]; rfl)
          (detRun_assign_seq
            (Mid := fun e => Inv i e ∧ e 90 = .int r.1 ∧ e 93 = .int ic ∧ e 94 = .int kk)
            (B₁ := 2 * B ^ 2 + 10 * B + 10)
            (fun e ⟨⟨_, _, _, h66, _, _, _, _, _⟩, h90, _⟩ => by
              simp only [evalExpr_cost_mod, evalExpr_cost_var, evalExpr_val_var, h90, h66]
              have hmul := Nat.mul_le_mul hrB hm1B
              have hsq : (B + 2) * (B + 2) = B ^ 2 + 4 * B + 4 := by ring
              omega)
            (fun e ⟨⟨h44, h45, h56, h66, h85, h91, h92, h86, h87⟩, h90, h93⟩ => by
              refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)]⟩, by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], ?_⟩
              simp only [envSet_self, evalExpr, h90, h66, kk]; rfl)
            (detRun_assign_seq
              (Mid := fun e => Inv i e ∧ e 90 = .int r.1 ∧ e 95 = valOfBool bit)
              (B₁ := 25 * B ^ 2 + 60 * B + 40)
              (fun e ⟨⟨h44, h45, h56, _, _, h91, h92, _, _⟩, _, h93, h94⟩ => by
                have hv1 : (evalExpr e (.mul (.var 91) (.var 44))).1 = .int ((ir * 2 ^ Lc : ℕ) : ℤ) := by
                  simp [evalExpr, h91, h44]
                have hv2 : (evalExpr e (.add (.mul (.var 91) (.var 44)) (.var 93))).1 =
                    .int ((ir * 2 ^ Lc + ic : ℕ) : ℤ) := by
                  simp [evalExpr, h91, h44, h93]
                have hv3 : (evalExpr e (.mul (.add (.mul (.var 91) (.var 44)) (.var 93)) (.var 45))).1 =
                    .int (((ir * 2 ^ Lc + ic) * 2 ^ Lin : ℕ) : ℤ) := by
                  simp [evalExpr, h91, h44, h93, h45]
                have hv4 : (evalExpr e (.add (.mul (.add (.mul (.var 91) (.var 44)) (.var 93)) (.var 45)) (.var 92))).1 =
                    .int qIdx.1 := by
                  simp [evalExpr, h91, h44, h93, h45, h92, qIdx]
                have hv5 : (evalExpr e (.get (.var 56)
                    (.add (.mul (.add (.mul (.var 91) (.var 44)) (.var 93)) (.var 45)) (.var 92)))).1 =
                    valOfFinVec (fun k => valOfBool (wordEntry Q s qIdx k)) id := by
                  rw [evalExpr_val_get, evalExpr_val_var, h56, hv4]
                  simp only [wordTableVal, valOfFinVec, valOfList, Int.toNat_natCast]
                  rw [valOfFinVec_getD _ _ qIdx.1 qIdx.2]; rfl
                have hrowB : (valOfFinVec (fun k => valOfBool (wordEntry Q s qIdx k)) id).bitLen ≤ 4 * B + 1 := by
                  have := bitLen_valOfFinVec_le (enc := fun k => valOfBool (wordEntry Q s qIdx k))
                    (f := id) (B := 3) (fun _ => bitLen_valOfBool_le _)
                  omega
                have hpowLrLc_le : 2 ^ (Lr + Lc) ≤ B :=
                  le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show Lr + Lc ≤ Lr + Lc + Lin by omega)) hpowL
                have hb1 : (Val.int ((ir * 2 ^ Lc : ℕ) : ℤ)).bitLen ≤ B + 2 :=
                  bitLen_int_nat_le (le_trans (Nat.le_add_right _ ic) (le_trans (le_of_lt hprod1_le) hpowLrLc_le))
                have hb2 : (Val.int ((ir * 2 ^ Lc + ic : ℕ) : ℤ)).bitLen ≤ B + 2 :=
                  bitLen_int_nat_le (le_trans (le_of_lt hprod1_le) hpowLrLc_le)
                have hb3 : (Val.int (((ir * 2 ^ Lc + ic) * 2 ^ Lin : ℕ) : ℤ)).bitLen ≤ B + 2 :=
                  bitLen_int_nat_le (by omega)
                have hb4 : (Val.int qIdx.1).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
                simp only [evalExpr_cost_get, evalExpr_cost_add, evalExpr_cost_mul, evalExpr_cost_var,
                  evalExpr_val_var, h44, h45, h56, h91, h92, h93, h94, hv1, hv2, hv3, hv4, hv5]
                have hm1' := Nat.mul_le_mul hirB hpowLcB
                have hm2' := Nat.mul_le_mul hb2 hpowLinB
                have hsq : (B + 2) * (B + 2) = B ^ 2 + 4 * B + 4 := by ring
                omega)
              (fun e ⟨⟨h44, h45, h56, h66, h85, h91, h92, h86, h87⟩, h90, h93, h94⟩ => by
                refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)]⟩, by rwa [envSet_ne _ (by decide)], ?_⟩
                have hv4 : (evalExpr e (.add (.mul (.add (.mul (.var 91) (.var 44)) (.var 93)) (.var 45)) (.var 92))).1 =
                    .int qIdx.1 := by
                  simp [evalExpr, h91, h44, h93, h45, h92, qIdx]
                have hv5 : (evalExpr e (.get (.var 56)
                    (.add (.mul (.add (.mul (.var 91) (.var 44)) (.var 93)) (.var 45)) (.var 92)))).1 =
                    valOfFinVec (fun k => valOfBool (wordEntry Q s qIdx k)) id := by
                  rw [evalExpr_val_get, evalExpr_val_var, h56, hv4]
                  simp only [wordTableVal, valOfFinVec, valOfList, Int.toNat_natCast]
                  rw [valOfFinVec_getD _ _ qIdx.1 qIdx.2]; rfl
                rw [envSet_self, evalExpr_val_get, hv5, evalExpr_val_var, h94]
                simp only [valOfFinVec, valOfList, Int.toNat_natCast]
                rw [valOfFinVec_getD _ _ kk hkk_lt]
                simp only [id, hbit_eq])
              hite))))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by
        have ⟨h2, _, _, _, _, _⟩ := poly_step_le B hB4
        omega)
  unfold dfsFilterRowsProg seqL
  refine detRun_weaken
    (detRun_assign_seq
      (Mid := fun e => e 44 = .int (2 ^ Lc : ℕ) ∧ e 45 = .int (2 ^ Lin : ℕ) ∧
        e 56 = wordTableVal Q s ∧ e 66 = .int (m + 1 : ℕ) ∧ e 83 = .int colIdx.1 ∧
        e 85 = rowsVal ∧ e 91 = .int ir)
      (B₁ := 2 * B ^ 2 + 10 * B + 10)
      (fun e ⟨_, h45, _, _, h83, _⟩ => by
        simp only [evalExpr_cost_div, evalExpr_cost_var, evalExpr_val_var, h83, h45]
        have hm := Nat.mul_le_mul hcolB hpowLinB
        have hsq : (B + 2) * (B + 2) = B ^ 2 + 4 * B + 4 := by ring
        omega)
      (fun e ⟨h44, h45, h56, h66, h83, h85⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by simp [envSet_self, evalExpr, h83, h45, ir]⟩)
      (detRun_assign_seq
        (Mid := fun e => e 44 = .int (2 ^ Lc : ℕ) ∧ e 45 = .int (2 ^ Lin : ℕ) ∧
          e 56 = wordTableVal Q s ∧ e 66 = .int (m + 1 : ℕ) ∧ e 85 = rowsVal ∧
          e 91 = .int ir ∧ e 92 = .int ia)
        (B₁ := 2 * B ^ 2 + 10 * B + 10)
        (fun e ⟨_, h45, _, _, h83, _, _⟩ => by
          simp only [evalExpr_cost_mod, evalExpr_cost_var, evalExpr_val_var, h83, h45]
          have hm := Nat.mul_le_mul hcolB hpowLinB
          have hsq : (B + 2) * (B + 2) = B ^ 2 + 4 * B + 4 := by ring
          omega)
        (fun e ⟨h44, h45, h56, h66, h83, h85, h91⟩ =>
          ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
           by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
           by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
           by simp [envSet_self, evalExpr, h83, h45, ia]⟩)
        (detRun_assign_seq
          (Mid := fun e => e 44 = .int (2 ^ Lc : ℕ) ∧ e 45 = .int (2 ^ Lin : ℕ) ∧
            e 56 = wordTableVal Q s ∧ e 66 = .int (m + 1 : ℕ) ∧ e 85 = rowsVal ∧
            e 91 = .int ir ∧ e 92 = .int ia ∧ e 86 = .arr [])
          (B₁ := 1)
          (fun _ _ => by simp [evalExpr])
          (fun e ⟨h44, h45, h56, h66, h85, h91, h92⟩ =>
            ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
             by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
             by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
             by rwa [envSet_ne _ (by decide)], by simp [envSet_self, evalExpr]⟩)
          (detRun_assign_seq
            (Mid := fun e => Inv 0 e)
            (B₁ := 1)
            (fun _ _ => by simp [evalExpr])
            (fun e ⟨h44, h45, h56, h66, h85, h91, h92, h86⟩ =>
              ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)], by rw [envSet_ne _ (by decide), h86]; simp [valOfList],
               by simp [envSet_self, evalExpr, valOfList]⟩)
            (detRun_assign_seq
              (Mid := fun e => Inv 0 e ∧ e 89 = .int rows.length)
              (B₁ := 2 * B ^ 2 + 6 * B + 2)
              (fun e ⟨_, _, _, _, h85, _, _, _, _⟩ => by
                simp only [evalExpr_cost_len, evalExpr_cost_var, evalExpr_val_var, h85]; omega)
              (fun e ⟨h44, h45, h56, h66, h85, h91, h92, h86, h87⟩ =>
                ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)]⟩,
                 by simp [envSet_self, evalExpr, h85, rowsVal, valOfList]⟩)
              hloop)))))
    (fun _ h => h)
    (fun _ env' _ ⟨⟨_, _, _, _, _, _, _, h86, h87⟩, _⟩ _ => by
      simp only [List.take_length] at h86 h87
      exact ⟨h86, h87⟩)
    (by
      have hmul : rows.length * (80 * B ^ 2 + 8 * rows.length + 40) ≤
          B * (80 * B ^ 2 + 8 * B + 40) := Nat.mul_le_mul hrowsLen (by omega)
      have hexp : B * (80 * B ^ 2 + 8 * B + 40) = 80 * B ^ 3 + 8 * B ^ 2 + 40 * B := by ring
      have ⟨h2, h3, _, _, _, _⟩ := poly_step_le B hB4
      omega)

/-- Split step of `dfsBlock` (`k ≥ 1`): partitions `rows` (`85`) and pushes `gate g`,
`block (colIdx+1) (k-1) rows1`, `gate g`, `block (colIdx+1) (k-1) rows0` onto stack `(80, 81)`.
Modifies only `80, 81, 86..96`. -/
private def dfsSplitProg : DetProg :=
  seqL [
    dfsFilterRowsProg,
    .assign 95 (eArr2 (.const 1) (eArr3 (.const 5) (.get (.var 47) (.var 83)) (.var 51))),
    pushStkProg 80 81 95,
    .assign 96 (eArr4 (.const 0) (.add (.var 83) (.const 1)) (.sub (.var 84) (.const 1)) (.var 87)),
    pushStkProg 80 81 96,
    pushStkProg 80 81 95,
    .assign 96 (eArr4 (.const 0) (.add (.var 83) (.const 1)) (.sub (.var 84) (.const 1)) (.var 86)),
    pushStkProg 80 81 96
  ]

private lemma dfsSplitProg_mods :
    dfsSplitProg.mods ⊆ {80, 81, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96} := by
  intro r hr
  simp only [dfsSplitProg, seqL, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert] at hr ⊢
  rcases hr with h | h | h | h | h | h | h | h
  · have := dfsFilterRowsProg_mods h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  · omega
  · have := pushStkProg_mods 80 81 95 h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  · omega
  · have := pushStkProg_mods 80 81 96 h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  · have := pushStkProg_mods 80 81 95 h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  · omega
  · have := pushStkProg_mods 80 81 96 h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega

private lemma dfsSplitProg_spec {ι : Type*} (w : ι → ℕ) {Lr Lc Lin m : ℕ}
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (acc : ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m))
    (colIdx k : ℕ) (hle : colIdx + (k + 1) ≤ 2 ^ Lr * 2 ^ Lin)
    (rows : List (Fin (2 ^ Lc * (m + 1))))
    (rest : List (DfsFrame (2 ^ Lr * 2 ^ Lin) (2 ^ Lc * (m + 1)) ι))
    (B : ℕ) (hB4 : 4 ≤ B)
    (haB : 2 ^ Lr * 2 ^ Lin ≤ B) (hbB : 2 ^ Lc * (m + 1) ≤ B)
    (hpowL : 2 ^ (Lr + Lc + Lin) ≤ B) (hm1 : m + 1 ≤ B)
    (hgArrB : (valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id).bitLen ≤ B)
    (haccB : (valOfNat (w acc)).bitLen ≤ B + 1)
    (hrowsLen : rows.length ≤ 2 ^ Lc * (m + 1))
    (hrestLen : rest.length + 4 ≤ 8 * B)
    (hrestValid : ∀ f ∈ rest, DfsFrameValid w B f) :
    let cIdx : Fin (2 ^ Lr * 2 ^ Lin) := ⟨colIdx, by omega⟩
    let M := Prop21.extMat (Prop21.extCorrTable Q s)
    let rows0 := rows.filter fun r => !decide (M r cIdx = 1)
    let rows1 := rows.filter fun r => decide (M r cIdx = 1)
    let fG : DfsFrame (2 ^ Lr * 2 ^ Lin) (2 ^ Lc * (m + 1)) ι :=
      .gate (Gate.cnot (g (Prop21.eIn Lr Lin cIdx)) acc)
    let fB1 : DfsFrame (2 ^ Lr * 2 ^ Lin) (2 ^ Lc * (m + 1)) ι :=
      .block (colIdx + 1) k (by omega) rows1
    let fB0 : DfsFrame (2 ^ Lr * 2 ^ Lin) (2 ^ Lc * (m + 1)) ι :=
      .block (colIdx + 1) k (by omega) rows0
    DetRun dfsSplitProg
      (fun env =>
        env 44 = .int (2 ^ Lc : ℕ) ∧ env 45 = .int (2 ^ Lin : ℕ) ∧
        env 47 = valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id ∧
        env 51 = valOfNat (w acc) ∧ env 56 = wordTableVal Q s ∧
        env 66 = .int (m + 1 : ℕ) ∧
        env 83 = .int colIdx ∧ env 84 = .int (k + 1 : ℕ) ∧
        env 85 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows ∧
        StackInv (env 80) rest.length (rest.map (dfsFrameValOf w)) (8 * B) ∧
        env 81 = .int rest.length)
      (fun env' =>
        StackInv (env' 80) (rest.length + 4)
          ((rest ++ [fG, fB1, fG, fB0]).map (dfsFrameValOf w)) (8 * B) ∧
        env' 81 = .int (rest.length + 4 : ℕ))
      (3000 * B ^ 3) := by
  dsimp only
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h0b : (Val.int 0).bitLen = 2 := by decide
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have h5c : ((5 : ℤ).natAbs.size + 2) = 5 := by decide
  have h5b : (Val.int 5).bitLen = 5 := by decide
  set gArrVal := valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id
  set cIdx : Fin (2 ^ Lr * 2 ^ Lin) := ⟨colIdx, by omega⟩
  set M := Prop21.extMat (Prop21.extCorrTable Q s)
  set rows0 := rows.filter fun r => !decide (M r cIdx = 1)
  set rows1 := rows.filter fun r => decide (M r cIdx = 1)
  set gCnot := Gate.cnot (g (Prop21.eIn Lr Lin cIdx)) acc
  set fG : DfsFrame (2 ^ Lr * 2 ^ Lin) (2 ^ Lc * (m + 1)) ι := .gate gCnot
  set fB1 : DfsFrame (2 ^ Lr * 2 ^ Lin) (2 ^ Lc * (m + 1)) ι := .block (colIdx + 1) k (by omega) rows1
  set fB0 : DfsFrame (2 ^ Lr * 2 ^ Lin) (2 ^ Lc * (m + 1)) ι := .block (colIdx + 1) k (by omega) rows0
  have hgWireB : (valOfNat (w (g (Prop21.eIn Lr Lin cIdx)))).bitLen ≤ B + 1 := by
    have := Val.bitLen_getD_le
      ((List.ofFn (id : Fin (2 ^ Lr * 2 ^ Lin) → Fin (2 ^ Lr * 2 ^ Lin))).map
        fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) cIdx.1
    rw [valOfFinVec_getD _ _ cIdx.1 cIdx.2] at this
    exact le_trans this (Nat.add_le_add_right hgArrB 1)
  have hgCnotB : (gateValOf w gCnot).bitLen ≤ 3 * B + 14 := by
    simp only [gCnot, gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, h5b]; omega
  have hr0Len : rows0.length ≤ 2 ^ Lc * (m + 1) := le_trans (List.length_filter_le _ _) hrowsLen
  have hr1Len : rows1.length ≤ 2 ^ Lc * (m + 1) := le_trans (List.length_filter_le _ _) hrowsLen
  have hr0B : (valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => Val.int r.1) rows0).bitLen ≤
      B ^ 2 + 3 * B + 1 := bitLen_rowsVal_le rows0 B hbB (le_trans hr0Len hbB)
  have hr1B : (valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => Val.int r.1) rows1).bitLen ≤
      B ^ 2 + 3 * B + 1 := bitLen_rowsVal_le rows1 B hbB (le_trans hr1Len hbB)
  have hcolB : (Val.int colIdx).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
  have hcol1B : (Val.int ((colIdx : ℤ) + 1)).bitLen ≤ B + 2 := by
    have : (colIdx : ℤ) + 1 = ((colIdx + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [this]; exact bitLen_int_nat_le (by omega)
  have hk1B : (Val.int (k + 1 : ℕ)).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
  have hkB : (Val.int (((k + 1 : ℕ) : ℤ) - 1)).bitLen ≤ B + 2 := by
    have : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [this]; exact bitLen_int_nat_le (by omega)
  have hfGB : (dfsFrameValOf w fG).bitLen ≤ 3 * B ^ 2 + 20 * B :=
    bitLen_dfsFrameValOf_le w B hB4 haB hbB fG hgCnotB
  have hfB1B : (dfsFrameValOf w fB1).bitLen ≤ 3 * B ^ 2 + 20 * B :=
    bitLen_dfsFrameValOf_le w B hB4 haB hbB fB1 hr1Len
  have hfB0B : (dfsFrameValOf w fB0).bitLen ≤ 3 * B ^ 2 + 20 * B :=
    bitLen_dfsFrameValOf_le w B hB4 haB hbB fB0 hr0Len
  have hstkB : ∀ (l : List (DfsFrame (2 ^ Lr * 2 ^ Lin) (2 ^ Lc * (m + 1)) ι)) (stkVal : Val),
      l.length ≤ 8 * B → (∀ f ∈ l, DfsFrameValid w B f) →
      StackInv stkVal (l.map (dfsFrameValOf w)).length (l.map (dfsFrameValOf w)) (8 * B) →
      stkVal.bitLen ≤ 80 * B ^ 3 := by
    intro l stkVal hl hall hS
    have h1 := hS.bitLen_le
    have h2 := sum_bitLen_dfsFrames_le w B hB4 haB hbB l hl hall
    have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
    omega
  -- Frame `dfsFilterRowsProg`
  have hfilt := detRun_frame
    (dfsFilterRowsProg_spec Q s cIdx rows B hB4 haB hbB hpowL hm1 (le_trans hrowsLen hbB))
    (F := fun e => e 47 = gArrVal ∧ e 51 = valOfNat (w acc) ∧ e 83 = .int colIdx ∧
      e 84 = .int (k + 1 : ℕ) ∧
      StackInv (e 80) rest.length (rest.map (dfsFrameValOf w)) (8 * B) ∧ e 81 = .int rest.length)
    (fun e e' hfr ⟨h47, h51, h83, h84, h80, h81⟩ =>
      ⟨by rw [hfr 47 (fun h => by have := dfsFilterRowsProg_mods h; simp at this), h47],
       by rw [hfr 51 (fun h => by have := dfsFilterRowsProg_mods h; simp at this), h51],
       by rw [hfr 83 (fun h => by have := dfsFilterRowsProg_mods h; simp at this), h83],
       by rw [hfr 84 (fun h => by have := dfsFilterRowsProg_mods h; simp at this), h84],
       by rw [hfr 80 (fun h => by have := dfsFilterRowsProg_mods h; simp at this)]; exact h80,
       by rw [hfr 81 (fun h => by have := dfsFilterRowsProg_mods h; simp at this), h81]⟩)
  -- Helper to frame `pushStkProg 80 81 rVal`
  have hpush1 : DetRun (pushStkProg 80 81 95)
      (fun e =>
        (StackInv (e 80) (rest.map (dfsFrameValOf w)).length (rest.map (dfsFrameValOf w)) (8 * B) ∧
          e 81 = .int (rest.map (dfsFrameValOf w)).length ∧ e 95 = dfsFrameValOf w fG) ∧
        (e 83 = .int colIdx ∧ e 84 = .int (k + 1 : ℕ) ∧
          e 86 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows0 ∧
          e 87 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows1 ∧
          e 95 = dfsFrameValOf w fG))
      (fun e =>
        (StackInv (e 80) ((rest ++ [fG]).map (dfsFrameValOf w)).length ((rest ++ [fG]).map (dfsFrameValOf w)) (8 * B) ∧
          e 81 = .int ((rest ++ [fG]).map (dfsFrameValOf w)).length) ∧
        (e 83 = .int colIdx ∧ e 84 = .int (k + 1 : ℕ) ∧
          e 86 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows0 ∧
          e 87 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows1 ∧
          e 95 = dfsFrameValOf w fG))
      (600 * B ^ 3) := by
    refine detRun_weaken (detRun_frame
      (pushStkProg_spec (rStk := 80) (rSp := 81) (rVal := 95)
        (by decide) (by decide) (by decide)
        (rest.map (dfsFrameValOf w)) (dfsFrameValOf w fG) (8 * B) (80 * B ^ 3)
        (fun sv hS => hstkB rest sv (by omega) hrestValid hS))
      (F := fun e => e 83 = .int colIdx ∧ e 84 = .int (k + 1 : ℕ) ∧
        e 86 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows0 ∧
        e 87 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows1 ∧
        e 95 = dfsFrameValOf w fG)
      (fun e e' hfr ⟨h83, h84, h86, h87, h95⟩ =>
        ⟨by rw [hfr 83 (fun h => by have := pushStkProg_mods 80 81 95 h; simp at this), h83],
         by rw [hfr 84 (fun h => by have := pushStkProg_mods 80 81 95 h; simp at this), h84],
         by rw [hfr 86 (fun h => by have := pushStkProg_mods 80 81 95 h; simp at this), h86],
         by rw [hfr 87 (fun h => by have := pushStkProg_mods 80 81 95 h; simp at this), h87],
         by rw [hfr 95 (fun h => by have := pushStkProg_mods 80 81 95 h; simp at this), h95]⟩))
      (fun _ h => h)
      (fun _ env' _ ⟨⟨hS, hsp⟩, hF⟩ _ => by
        refine ⟨⟨?_, ?_⟩, hF⟩
        · have hmax : max (8 * B) ((rest.map (dfsFrameValOf w)).length + 1) = 8 * B := by simp; omega
          rw [hmax] at hS
          simpa [List.map_append] using hS
        · simpa [List.map_append] using hsp)
      (by
        have hlen : (rest.map (dfsFrameValOf w)).length ≤ 8 * B := by simp; omega
        have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
        omega)
  have hpush2 : DetRun (pushStkProg 80 81 96)
      (fun e =>
        (StackInv (e 80) ((rest ++ [fG]).map (dfsFrameValOf w)).length ((rest ++ [fG]).map (dfsFrameValOf w)) (8 * B) ∧
          e 81 = .int ((rest ++ [fG]).map (dfsFrameValOf w)).length ∧ e 96 = dfsFrameValOf w fB1) ∧
        (e 83 = .int colIdx ∧ e 84 = .int (k + 1 : ℕ) ∧
          e 86 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows0 ∧
          e 95 = dfsFrameValOf w fG))
      (fun e =>
        (StackInv (e 80) ((rest ++ [fG, fB1]).map (dfsFrameValOf w)).length ((rest ++ [fG, fB1]).map (dfsFrameValOf w)) (8 * B) ∧
          e 81 = .int ((rest ++ [fG, fB1]).map (dfsFrameValOf w)).length) ∧
        (e 83 = .int colIdx ∧ e 84 = .int (k + 1 : ℕ) ∧
          e 86 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows0 ∧
          e 95 = dfsFrameValOf w fG))
      (600 * B ^ 3) := by
    refine detRun_weaken (detRun_frame
      (pushStkProg_spec (rStk := 80) (rSp := 81) (rVal := 96)
        (by decide) (by decide) (by decide)
        ((rest ++ [fG]).map (dfsFrameValOf w)) (dfsFrameValOf w fB1) (8 * B) (80 * B ^ 3)
        (fun sv hS => hstkB (rest ++ [fG]) sv (by simp; omega)
          (fun f hf => by
            simp only [List.mem_append, List.mem_singleton] at hf
            rcases hf with hf | rfl
            · exact hrestValid f hf
            · exact hgCnotB) hS))
      (F := fun e => e 83 = .int colIdx ∧ e 84 = .int (k + 1 : ℕ) ∧
        e 86 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows0 ∧
        e 95 = dfsFrameValOf w fG)
      (fun e e' hfr ⟨h83, h84, h86, h95⟩ =>
        ⟨by rw [hfr 83 (fun h => by have := pushStkProg_mods 80 81 96 h; simp at this), h83],
         by rw [hfr 84 (fun h => by have := pushStkProg_mods 80 81 96 h; simp at this), h84],
         by rw [hfr 86 (fun h => by have := pushStkProg_mods 80 81 96 h; simp at this), h86],
         by rw [hfr 95 (fun h => by have := pushStkProg_mods 80 81 96 h; simp at this), h95]⟩))
      (fun _ h => h)
      (fun _ env' _ ⟨⟨hS, hsp⟩, hF⟩ _ => by
        refine ⟨⟨?_, ?_⟩, hF⟩
        · have hmax : max (8 * B) (((rest ++ [fG]).map (dfsFrameValOf w)).length + 1) = 8 * B := by simp; omega
          rw [hmax] at hS
          simpa [List.map_append, List.append_assoc] using hS
        · rw [hsp]; congr 1; simp; omega)
      (by
        have hlen : ((rest ++ [fG]).map (dfsFrameValOf w)).length ≤ 8 * B := by simp; omega
        have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
        omega)
  have hpush3 : DetRun (pushStkProg 80 81 95)
      (fun e =>
        (StackInv (e 80) ((rest ++ [fG, fB1]).map (dfsFrameValOf w)).length ((rest ++ [fG, fB1]).map (dfsFrameValOf w)) (8 * B) ∧
          e 81 = .int ((rest ++ [fG, fB1]).map (dfsFrameValOf w)).length) ∧
        (e 83 = .int colIdx ∧ e 84 = .int (k + 1 : ℕ) ∧
          e 86 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows0 ∧
          e 95 = dfsFrameValOf w fG))
      (fun e =>
        (StackInv (e 80) ((rest ++ [fG, fB1, fG]).map (dfsFrameValOf w)).length ((rest ++ [fG, fB1, fG]).map (dfsFrameValOf w)) (8 * B) ∧
          e 81 = .int ((rest ++ [fG, fB1, fG]).map (dfsFrameValOf w)).length) ∧
        (e 83 = .int colIdx ∧ e 84 = .int (k + 1 : ℕ) ∧
          e 86 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows0))
      (600 * B ^ 3) := by
    refine detRun_weaken (detRun_frame
      (pushStkProg_spec (rStk := 80) (rSp := 81) (rVal := 95)
        (by decide) (by decide) (by decide)
        ((rest ++ [fG, fB1]).map (dfsFrameValOf w)) (dfsFrameValOf w fG) (8 * B) (80 * B ^ 3)
        (fun sv hS => hstkB (rest ++ [fG, fB1]) sv (by simp; omega)
          (fun f hf => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with hf | rfl | rfl
            · exact hrestValid f hf
            · exact hgCnotB
            · exact hr1Len) hS))
      (F := fun e => e 83 = .int colIdx ∧ e 84 = .int (k + 1 : ℕ) ∧
        e 86 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows0)
      (fun e e' hfr ⟨h83, h84, h86⟩ =>
        ⟨by rw [hfr 83 (fun h => by have := pushStkProg_mods 80 81 95 h; simp at this), h83],
         by rw [hfr 84 (fun h => by have := pushStkProg_mods 80 81 95 h; simp at this), h84],
         by rw [hfr 86 (fun h => by have := pushStkProg_mods 80 81 95 h; simp at this), h86]⟩))
      (fun e ⟨⟨h1, h2⟩, h83, h84, h86, h95⟩ => ⟨⟨h1, h2, h95⟩, h83, h84, h86⟩)
      (fun _ env' _ ⟨⟨hS, hsp⟩, hF⟩ _ => by
        refine ⟨⟨?_, ?_⟩, hF⟩
        · have hmax : max (8 * B) (((rest ++ [fG, fB1]).map (dfsFrameValOf w)).length + 1) = 8 * B := by simp; omega
          rw [hmax] at hS
          simpa [List.map_append, List.append_assoc] using hS
        · rw [hsp]; congr 1; simp; omega)
      (by
        have hlen : ((rest ++ [fG, fB1]).map (dfsFrameValOf w)).length ≤ 8 * B := by simp; omega
        have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
        omega)
  have hpush4 : DetRun (pushStkProg 80 81 96)
      (fun e =>
        StackInv (e 80) ((rest ++ [fG, fB1, fG]).map (dfsFrameValOf w)).length ((rest ++ [fG, fB1, fG]).map (dfsFrameValOf w)) (8 * B) ∧
        e 81 = .int ((rest ++ [fG, fB1, fG]).map (dfsFrameValOf w)).length ∧ e 96 = dfsFrameValOf w fB0)
      (fun e =>
        StackInv (e 80) (rest.length + 4) ((rest ++ [fG, fB1, fG, fB0]).map (dfsFrameValOf w)) (8 * B) ∧
        e 81 = .int (rest.length + 4 : ℕ))
      (600 * B ^ 3) := by
    refine detRun_weaken
      (pushStkProg_spec (rStk := 80) (rSp := 81) (rVal := 96)
        (by decide) (by decide) (by decide)
        ((rest ++ [fG, fB1, fG]).map (dfsFrameValOf w)) (dfsFrameValOf w fB0) (8 * B) (80 * B ^ 3)
        (fun sv hS => hstkB (rest ++ [fG, fB1, fG]) sv (by simp; omega)
          (fun f hf => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with hf | rfl | rfl | rfl
            · exact hrestValid f hf
            · exact hgCnotB
            · exact hr1Len
            · exact hgCnotB) hS))
      (fun _ h => h)
      (fun _ env' _ ⟨hS, hsp⟩ _ => by
        have hmax : max (8 * B) (((rest ++ [fG, fB1, fG]).map (dfsFrameValOf w)).length + 1) = 8 * B := by simp; omega
        rw [hmax] at hS
        constructor
        · simpa [List.map_append, List.append_assoc, Nat.add_assoc] using hS
        · rw [hsp]; congr 1; simp; omega)
      (by
        have hlen : ((rest ++ [fG, fB1, fG]).map (dfsFrameValOf w)).length ≤ 8 * B := by simp; omega
        have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
        omega)
  -- Assemble full `dfsSplitProg`
  unfold dfsSplitProg seqL
  refine detRun_weaken
    (detRun_seq hfilt
      (detRun_assign_seq
        (Mid := fun e =>
          (StackInv (e 80) (rest.map (dfsFrameValOf w)).length (rest.map (dfsFrameValOf w)) (8 * B) ∧
            e 81 = .int (rest.map (dfsFrameValOf w)).length ∧ e 95 = dfsFrameValOf w fG) ∧
          (e 83 = .int colIdx ∧ e 84 = .int (k + 1 : ℕ) ∧
            e 86 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows0 ∧
            e 87 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows1 ∧
            e 95 = dfsFrameValOf w fG))
        (B₁ := 30 * B + 100)
        (fun e ⟨_, h47, h51, h83, _, _, _⟩ => by
          have h3 := evalExpr_eArr3 e (.const 5) (.get (.var 47) (.var 83)) (.var 51)
          have h2 := evalExpr_eArr2 e (.const 1) (eArr3 (.const 5) (.get (.var 47) (.var 83)) (.var 51))
          have hgetv : (evalExpr e (.get (.var 47) (.var 83))).1 =
              valOfNat (w (g (Prop21.eIn Lr Lin cIdx))) := by
            simp only [evalExpr, h47, h83, gArrVal, valOfFinVec, valOfList, Int.toNat_natCast]
            rw [valOfFinVec_getD _ _ cIdx.1 cIdx.2]; rfl
          have h3v : (evalExpr e (eArr3 (.const 5) (.get (.var 47) (.var 83)) (.var 51))).1 =
              gateValOf w gCnot := by
            rw [h3.1, hgetv]; simp [evalExpr, h51, gCnot, gateValOf]
          simp only [evalExpr_cost_const, evalExpr_cost_get, evalExpr_cost_var,
            evalExpr_val_const, evalExpr_val_var, h47, h51, h83, h5c, h5b, hgetv] at h3
          simp only [evalExpr_cost_const, evalExpr_val_const, h1c, h1b, h3v] at h2
          omega)
        (fun e ⟨⟨h86, h87⟩, h47, h51, h83, h84, h80, h81⟩ => by
          have hgetv : (evalExpr e (.get (.var 47) (.var 83))).1 =
              valOfNat (w (g (Prop21.eIn Lr Lin cIdx))) := by
            simp only [evalExpr, h47, h83, gArrVal, valOfFinVec, valOfList, Int.toNat_natCast]
            rw [valOfFinVec_getD _ _ cIdx.1 cIdx.2]; rfl
          have h3 := evalExpr_eArr3 e (.const 5) (.get (.var 47) (.var 83)) (.var 51)
          have h2 := evalExpr_eArr2 e (.const 1) (eArr3 (.const 5) (.get (.var 47) (.var 83)) (.var 51))
          have h95 : (evalExpr e (eArr2 (.const 1) (eArr3 (.const 5) (.get (.var 47) (.var 83)) (.var 51)))).1 =
              dfsFrameValOf w fG := by
            rw [h2.1, h3.1, hgetv]; simp [evalExpr, h51, fG, dfsFrameValOf, gCnot, gateValOf]
          refine ⟨⟨by rw [envSet_ne _ (by decide)]; simpa using h80,
            by rw [envSet_ne _ (by decide)]; simpa using h81,
            by simp [envSet_self, h95]⟩,
            ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
             by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
             by simp [envSet_self, h95]⟩⟩)
        (detRun_seq hpush1
          (detRun_assign_seq
            (Mid := fun e =>
              (StackInv (e 80) ((rest ++ [fG]).map (dfsFrameValOf w)).length ((rest ++ [fG]).map (dfsFrameValOf w)) (8 * B) ∧
                e 81 = .int ((rest ++ [fG]).map (dfsFrameValOf w)).length ∧ e 96 = dfsFrameValOf w fB1) ∧
              (e 83 = .int colIdx ∧ e 84 = .int (k + 1 : ℕ) ∧
                e 86 = valOfList (fun r : Fin (2 ^ Lc * (m + 1)) => .int r.1) rows0 ∧
                e 95 = dfsFrameValOf w fG))
            (B₁ := 4 * B ^ 2 + 40 * B + 100)
            (fun e ⟨_, h83, h84, _, h87, _⟩ => by
              have h4 := evalExpr_eArr4 e (.const 0) (.add (.var 83) (.const 1))
                (.sub (.var 84) (.const 1)) (.var 87)
              have hva : (evalExpr e (.add (.var 83) (.const 1))).1 = .int ((colIdx : ℤ) + 1) := by
                simp [evalExpr, h83]
              have hvs : (evalExpr e (.sub (.var 84) (.const 1))).1 = .int (((k + 1 : ℕ) : ℤ) - 1) := by
                simp [evalExpr, h84]
              simp only [evalExpr_cost_const, evalExpr_cost_add, evalExpr_cost_sub,
                evalExpr_cost_var, evalExpr_val_const, evalExpr_val_var,
                h83, h84, h87, h0c, h0b, h1c, h1b, hva, hvs] at h4
              omega)
            (fun e ⟨⟨h80, h81⟩, h83, h84, h86, h87, h95⟩ => by
              have h4 := evalExpr_eArr4 e (.const 0) (.add (.var 83) (.const 1))
                (.sub (.var 84) (.const 1)) (.var 87)
              have h96 : (evalExpr e (eArr4 (.const 0) (.add (.var 83) (.const 1))
                  (.sub (.var 84) (.const 1)) (.var 87))).1 = dfsFrameValOf w fB1 := by
                rw [h4.1]; simp [evalExpr, h83, h84, h87, fB1, dfsFrameValOf]
              refine ⟨⟨by rw [envSet_ne _ (by decide)]; exact h80,
                by rwa [envSet_ne _ (by decide)], by simp [envSet_self, h96]⟩,
                ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                 by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩⟩)
            (detRun_seq hpush2
              (detRun_seq hpush3
                (detRun_assign_seq
                  (Mid := fun e =>
                    StackInv (e 80) ((rest ++ [fG, fB1, fG]).map (dfsFrameValOf w)).length
                      ((rest ++ [fG, fB1, fG]).map (dfsFrameValOf w)) (8 * B) ∧
                    e 81 = .int ((rest ++ [fG, fB1, fG]).map (dfsFrameValOf w)).length ∧
                    e 96 = dfsFrameValOf w fB0)
                  (B₁ := 4 * B ^ 2 + 40 * B + 100)
                  (fun e ⟨_, h83, h84, h86⟩ => by
                    have h4 := evalExpr_eArr4 e (.const 0) (.add (.var 83) (.const 1))
                      (.sub (.var 84) (.const 1)) (.var 86)
                    have hva : (evalExpr e (.add (.var 83) (.const 1))).1 = .int ((colIdx : ℤ) + 1) := by
                      simp [evalExpr, h83]
                    have hvs : (evalExpr e (.sub (.var 84) (.const 1))).1 = .int (((k + 1 : ℕ) : ℤ) - 1) := by
                      simp [evalExpr, h84]
                    simp only [evalExpr_cost_const, evalExpr_cost_add, evalExpr_cost_sub,
                      evalExpr_cost_var, evalExpr_val_const, evalExpr_val_var,
                      h83, h84, h86, h0c, h0b, h1c, h1b, hva, hvs] at h4
                    omega)
                  (fun e ⟨⟨h80, h81⟩, h83, h84, h86⟩ => by
                    have h4 := evalExpr_eArr4 e (.const 0) (.add (.var 83) (.const 1))
                      (.sub (.var 84) (.const 1)) (.var 86)
                    have h96 : (evalExpr e (eArr4 (.const 0) (.add (.var 83) (.const 1))
                        (.sub (.var 84) (.const 1)) (.var 86))).1 = dfsFrameValOf w fB0 := by
                      rw [h4.1]; simp [evalExpr, h83, h84, h86, fB0, dfsFrameValOf]
                    exact ⟨by rw [envSet_ne _ (by decide)]; exact h80,
                      by rwa [envSet_ne _ (by decide)], by simp [envSet_self, h96]⟩)
                  hpush4)))))))
    (fun e ⟨h44, h45, h47, h51, h56, h66, h83, h84, h85, h80, h81⟩ =>
      ⟨⟨h44, h45, h56, h66, h83, h85⟩, ⟨h47, h51, h83, h84, h80, h81⟩⟩)
    (fun _ _ _ hp _ => hp)
    (by
      have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
      omega)

/-- Drains the `DfsFrame` stack `(80, 81)` completely, appending its emitted CNOT gates onto
register `67`. Modifies only `67, 80..96`. -/
private def dfsBlockProg : DetProg :=
  .while (.le (.const 1) (.var 81)) (seqL [
    popStkProg 80 81 82,
    .ite (.eq (.get (.var 82) (.const 0)) (.const 1))
      (.assign 67 (.push (.var 67) (.get (.var 82) (.const 1))))
      (seqL [
        .assign 83 (.get (.var 82) (.const 1)),
        .assign 84 (.get (.var 82) (.const 2)),
        .assign 85 (.get (.var 82) (.const 3)),
        .ite (.eq (.var 84) (.const 0))
          dfsLeafProg
          dfsSplitProg
      ])
  ])

private lemma dfsBlockProg_mods :
    dfsBlockProg.mods ⊆ {67, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96} := by
  intro r hr
  simp only [dfsBlockProg, seqL, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert] at hr ⊢
  rcases hr with h | h | h | h | h | h | h
  · have := popStkProg_mods 80 81 82 h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  · omega
  · omega
  · omega
  · omega
  · have := dfsLeafProg_mods h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  · have := dfsSplitProg_mods h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega

private lemma dfsBlockProg_spec {ι : Type*} (w : ι → ℕ) {Lr Lc Lin m : ℕ}
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι)
    (W : Bits (Fin Lc) × Fin (m + 1) → ι) (acc : ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m))
    (colOff kBlk : ℕ) (hle : colOff + kBlk ≤ 2 ^ Lr * 2 ^ Lin)
    (hpowK : 2 ^ kBlk ≤ 2 * (2 ^ Lc * (m + 1)))
    (pref : List (Gate ι)) (B : ℕ) (hB4 : 4 ≤ B)
    (haB : 2 ^ Lr * 2 ^ Lin ≤ B) (hbB : 2 ^ Lc * (m + 1) ≤ B)
    (hpowL : 2 ^ (Lr + Lc + Lin) ≤ B) (hm1 : m + 1 ≤ B)
    (hgArrB : (valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id).bitLen ≤ B)
    (hWArrB : (valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id).bitLen ≤ B)
    (haccB : (valOfNat (w acc)).bitLen ≤ B + 1)
    (hFinalLen : (pref ++ DfsFrame.emit (g ∘ Prop21.eIn Lr Lin) (W ∘ Prop21.eOut Lc (m + 1)) acc
      (Prop21.extMat (Prop21.extCorrTable Q s))
      (.block colOff kBlk hle (List.finRange (2 ^ Lc * (m + 1))))).length ≤ 6 * B ^ 2)
    (hprefGate : ∀ gt ∈ pref, (gateValOf w gt).bitLen ≤ 3 * B + 14) :
    let x := g ∘ Prop21.eIn Lr Lin
    let y := W ∘ Prop21.eOut Lc (m + 1)
    let M := Prop21.extMat (Prop21.extCorrTable Q s)
    let initF : DfsFrame (2 ^ Lr * 2 ^ Lin) (2 ^ Lc * (m + 1)) ι :=
      .block colOff kBlk hle (List.finRange (2 ^ Lc * (m + 1)))
    DetRun dfsBlockProg
      (fun env =>
        env 44 = .int (2 ^ Lc : ℕ) ∧ env 45 = .int (2 ^ Lin : ℕ) ∧
        env 47 = valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id ∧
        env 50 = valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id ∧
        env 51 = valOfNat (w acc) ∧ env 56 = wordTableVal Q s ∧
        env 66 = .int (m + 1 : ℕ) ∧
        env 67 = gateListValOf w pref ∧
        StackInv (env 80) 1 [dfsFrameValOf w initF] (8 * B) ∧
        env 81 = .int 1)
      (fun env' => env' 67 = gateListValOf w (pref ++ DfsFrame.emit x y acc M initF))
      (10000 * B ^ 5) := by
  dsimp only
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h0b : (Val.int 0).bitLen = 2 := by decide
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have h2c : ((2 : ℤ).natAbs.size + 2) = 4 := by decide
  have h2b : (Val.int 2).bitLen = 4 := by decide
  have h3c : ((3 : ℤ).natAbs.size + 2) = 4 := by decide
  have h3b : (Val.int 3).bitLen = 4 := by decide
  have h5b : (Val.int 5).bitLen = 5 := by decide
  set a := 2 ^ Lr * 2 ^ Lin
  set b := 2 ^ Lc * (m + 1)
  set x := g ∘ Prop21.eIn Lr Lin
  set y := W ∘ Prop21.eOut Lc (m + 1)
  set M := Prop21.extMat (Prop21.extCorrTable Q s)
  set initF : DfsFrame a b ι := .block colOff kBlk hle (List.finRange b)
  set target : List (Gate ι) := pref ++ DfsFrame.emit x y acc M initF
  set gArrVal := valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id
  set WArrVal := valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id
  have hgWireB : ∀ idx : Fin a, (valOfNat (w (x idx))).bitLen ≤ B + 1 := by
    intro idx
    have := Val.bitLen_getD_le
      ((List.ofFn (id : Fin a → Fin a)).map fun i => valOfNat (w (x i))) idx.1
    rw [valOfFinVec_getD _ _ idx.1 idx.2] at this
    exact le_trans this (Nat.add_le_add_right hgArrB 1)
  have hWwireB : ∀ r : Fin b, (valOfNat (w (y r))).bitLen ≤ B + 1 := by
    intro r
    have := Val.bitLen_getD_le
      ((List.ofFn (id : Fin b → Fin b)).map fun i => valOfNat (w (y i))) r.1
    rw [valOfFinVec_getD _ _ r.1 r.2] at this
    exact le_trans this (Nat.add_le_add_right hWArrB 1)
  have htargetGate : ∀ gt ∈ target, (gateValOf w gt).bitLen ≤ 3 * B + 14 := by
    intro gt hgt
    simp only [target, List.mem_append] at hgt
    rcases hgt with hgt | hgt
    · exact hprefGate gt hgt
    · have hblk_mem : ∀ (k : ℕ) (u : Fin k → ι) (M' : Matrix (Fin b) (Fin k) (ZMod 2))
          (rs : List (Fin b)) (gt : Gate ι),
          (∀ j, (valOfNat (w (u j))).bitLen ≤ B + 1) →
          gt ∈ Prop21.dfsBlock k u y acc M' rs →
          (gateValOf w gt).bitLen ≤ 3 * B + 14 := by
        intro k
        induction k with
        | zero =>
            intro u M' rs gt _ hmem
            simp only [Prop21.dfsBlock, List.mem_map] at hmem
            rcases hmem with ⟨r, _, rfl⟩
            have := hWwireB r
            simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, h5b]; omega
        | succ k ih =>
            intro u M' rs gt hu hmem
            simp only [Prop21.dfsBlock, List.mem_append, List.mem_singleton] at hmem
            rcases hmem with ((hmem | rfl) | hmem) | rfl
            · exact ih _ _ _ gt (fun j => hu j.succ) hmem
            · have := hu 0
              simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil, h5b]; omega
            · exact ih _ _ _ gt (fun j => hu j.succ) hmem
            · have := hu 0
              simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil, h5b]; omega
      exact hblk_mem kBlk _ _ _ gt (fun j => hgWireB _) hgt
  set ROEnv : (ℕ → Val) → Prop := fun env =>
    env 44 = .int (2 ^ Lc : ℕ) ∧ env 45 = .int (2 ^ Lin : ℕ) ∧
    env 47 = gArrVal ∧ env 50 = WArrVal ∧ env 51 = valOfNat (w acc) ∧
    env 56 = wordTableVal Q s ∧ env 66 = .int (m + 1 : ℕ)
  set LoopInv : (ℕ → Val) → Prop := fun env =>
    ROEnv env ∧
    ∃ (emitted : List (Gate ι)) (live : List (DfsFrame a b ι)),
      emitted ++ live.reverse.flatMap (DfsFrame.emit x y acc M) = target ∧
      (live.map DfsFrame.pops).sum ≤ 8 * B ∧
      (∀ f ∈ live, DfsFrameValid w B f) ∧
      env 67 = gateListValOf w emitted ∧
      StackInv (env 80) live.length (live.map (dfsFrameValOf w)) (8 * B) ∧
      env 81 = .int live.length
  set popsOfFrameVal : Val → ℕ := fun v =>
    match v with
    | .arr [Val.int 1, _] => 1
    | .arr [Val.int 0, _, Val.int kz, _] => 4 * 2 ^ kz.toNat - 3
    | _ => 0
  have hpops_eq : ∀ f : DfsFrame a b ι, popsOfFrameVal (dfsFrameValOf w f) = f.pops := by
    intro f; cases f <;> simp [popsOfFrameVal, dfsFrameValOf, DfsFrame.pops]
  set Vdet : (ℕ → Val) → ℕ := fun env =>
    match env 80, env 81 with
    | .arr xs, .int sp => ((xs.take sp.toNat).map popsOfFrameVal).sum
    | _, _ => 0
  have hVdet_eq : ∀ (env : ℕ → Val) (live : List (DfsFrame a b ι)),
      StackInv (env 80) live.length (live.map (dfsFrameValOf w)) (8 * B) →
      env 81 = .int live.length →
      Vdet env = (live.map DfsFrame.pops).sum := by
    intro env live ⟨xs, h80, _, _, htake, _⟩ h81
    simp only [Vdet, h80, h81, Int.toNat_natCast, htake, List.map_map, Function.comp_def, hpops_eq]
  have hcond_eval : ∀ (env : ℕ → Val) (sp : ℕ), env 81 = .int sp →
      (evalExpr env (.le (.const 1) (.var 81))).1.toBool = decide (1 ≤ sp) ∧
      (evalExpr env (.le (.const 1) (.var 81))).2 = 2 * (Val.int sp).bitLen + 6 := by
    intro env sp hsp
    simp only [evalExpr, hsp, h1c, h1b]
    constructor
    · split_ifs with h
      · have : 1 ≤ sp := by omega
        simp [this]
      · have : ¬ (1 ≤ sp) := by omega
        simp [this]
    · omega
  have hstkB : ∀ (live : List (DfsFrame a b ι)) (stkVal : Val),
      live.length ≤ 8 * B → (∀ f ∈ live, DfsFrameValid w B f) →
      StackInv stkVal (live.map (dfsFrameValOf w)).length (live.map (dfsFrameValOf w)) (8 * B) →
      stkVal.bitLen ≤ 80 * B ^ 3 := by
    intro live stkVal hlen hall hS
    have h1 := hS.bitLen_le
    have h2 := sum_bitLen_dfsFrames_le w B hB4 haB hbB live hlen hall
    have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
    omega
  have hstep : DetSpecC
      (seqL [
        popStkProg 80 81 82,
        .ite (.eq (.get (.var 82) (.const 0)) (.const 1))
          (.assign 67 (.push (.var 67) (.get (.var 82) (.const 1))))
          (seqL [
            .assign 83 (.get (.var 82) (.const 1)),
            .assign 84 (.get (.var 82) (.const 2)),
            .assign 85 (.get (.var 82) (.const 3)),
            .ite (.eq (.var 84) (.const 0))
              dfsLeafProg
              dfsSplitProg
          ])
      ])
      (fun env => LoopInv env ∧ (evalExpr env (.le (.const 1) (.var 81))).1.toBool = true)
      (fun env env' => LoopInv env' ∧ Vdet env' < Vdet env)
      (1200 * B ^ 4) := by
    intro env ⟨⟨hRO, emitted, live, hEq, hPops, hValid, h67, hStk, hSp⟩, hcond⟩
    have hsp1 : 1 ≤ live.length := by
      have hc := (hcond_eval env live.length hSp).1
      rw [hcond] at hc; simpa using hc.symm
    have hne : live ≠ [] := by intro h; simp [h] at hsp1
    have hlive_eq : live = live.dropLast ++ [live.getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    generalize hrest_def : live.dropLast = rest at hlive_eq
    generalize htop_def : live.getLast hne = topF at hlive_eq
    subst hlive_eq
    have hrestLen : rest.length + 1 ≤ 8 * B := by
      have := length_le_pops_sum (rest ++ [topF])
      simp only [List.length_append, List.length_singleton] at this; omega
    have hrestValid : ∀ f ∈ rest, DfsFrameValid w B f := fun f hf => hValid f (List.mem_append_left _ hf)
    have htopValid : DfsFrameValid w B topF := hValid topF (List.mem_append_right _ List.mem_cons_self)
    have hVinit : Vdet env = (rest.map DfsFrame.pops).sum + topF.pops := by
      rw [hVdet_eq env (rest ++ [topF]) hStk hSp]
      simp [List.map_append, List.sum_append]
    have hEmLen : emitted.length ≤ 6 * B ^ 2 := by
      have := congrArg List.length hEq; simp only [List.length_append] at this; omega
    have hEmGate : ∀ gt ∈ emitted, (gateValOf w gt).bitLen ≤ 3 * B + 14 := fun gt hgt =>
      htargetGate gt (by rw [← hEq]; exact List.mem_append_left _ hgt)
    have hEmB : (gateListValOf w emitted).bitLen ≤ 45 * B ^ 3 := by
      have h1 := bitLen_valOfList_le (enc := gateValOf w) (xs := emitted) (B := 3 * B + 14) hEmGate
      have hmul : emitted.length * (1 + (3 * B + 14)) ≤ (6 * B ^ 2) * (15 + 3 * B) :=
        Nat.mul_le_mul hEmLen (by omega)
      have hexp : (6 * B ^ 2) * (15 + 3 * B) = 18 * B ^ 3 + 90 * B ^ 2 := by ring
      have ⟨_, hb3, _, _, _, _⟩ := poly_step_le B hB4
      unfold gateListValOf; omega
    have htopFB : (dfsFrameValOf w topF).bitLen ≤ 3 * B ^ 2 + 20 * B :=
      bitLen_dfsFrameValOf_le w B hB4 haB hbB topF htopValid
    -- Step 1: pop topF into reg 82
    have hpop : DetRun (popStkProg 80 81 82)
        (fun e => ROEnv e ∧ e 67 = gateListValOf w emitted ∧
          StackInv (e 80) (rest.length + 1) (rest.map (dfsFrameValOf w) ++ [dfsFrameValOf w topF]) (8 * B) ∧
          e 81 = .int (rest.length + 1 : ℕ))
        (fun e => ROEnv e ∧ e 67 = gateListValOf w emitted ∧
          StackInv (e 80) rest.length (rest.map (dfsFrameValOf w)) (8 * B) ∧
          e 81 = .int rest.length ∧ e 82 = dfsFrameValOf w topF)
        (500 * B ^ 3) := by
      refine detRun_weaken (detRun_frame
        (popStkProg_spec (rStk := 80) (rSp := 81) (rDst := 82)
          (by decide) (by decide) (by decide)
          (rest.map (dfsFrameValOf w)) (dfsFrameValOf w topF) (8 * B) (80 * B ^ 3)
          (fun sv hS => hstkB (rest ++ [topF]) sv (by simp; omega) hValid
            (by simpa [List.map_append] using hS)))
        (F := fun e => ROEnv e ∧ e 67 = gateListValOf w emitted)
        (fun e e' hfr ⟨⟨h44, h45, h47, h50, h51, h56, h66⟩, h67'⟩ =>
          ⟨⟨by rw [hfr 44 (fun h => by have := popStkProg_mods 80 81 82 h; simp at this), h44],
            by rw [hfr 45 (fun h => by have := popStkProg_mods 80 81 82 h; simp at this), h45],
            by rw [hfr 47 (fun h => by have := popStkProg_mods 80 81 82 h; simp at this), h47],
            by rw [hfr 50 (fun h => by have := popStkProg_mods 80 81 82 h; simp at this), h50],
            by rw [hfr 51 (fun h => by have := popStkProg_mods 80 81 82 h; simp at this), h51],
            by rw [hfr 56 (fun h => by have := popStkProg_mods 80 81 82 h; simp at this), h56],
            by rw [hfr 66 (fun h => by have := popStkProg_mods 80 81 82 h; simp at this), h66]⟩,
           by rw [hfr 67 (fun h => by have := popStkProg_mods 80 81 82 h; simp at this), h67']⟩))
        (fun e ⟨hR, h67', hS, hsp'⟩ => ⟨⟨by simpa using hS, by simpa using hsp'⟩, ⟨hR, h67'⟩⟩)
        (fun _ env' _ ⟨⟨hS, hsp', h82⟩, ⟨hR, h67'⟩⟩ _ =>
          ⟨hR, h67', by simpa using hS, by simpa using hsp', h82⟩)
        (by
          have hlen : (rest.map (dfsFrameValOf w)).length ≤ 8 * B := by simp; omega
          have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
          omega)
    -- Step 2: branch on topF
    have hbranch : DetRun
        (.ite (.eq (.get (.var 82) (.const 0)) (.const 1))
          (.assign 67 (.push (.var 67) (.get (.var 82) (.const 1))))
          (seqL [
            .assign 83 (.get (.var 82) (.const 1)),
            .assign 84 (.get (.var 82) (.const 2)),
            .assign 85 (.get (.var 82) (.const 3)),
            .ite (.eq (.var 84) (.const 0))
              dfsLeafProg
              dfsSplitProg
          ]))
        (fun e => ROEnv e ∧ e 67 = gateListValOf w emitted ∧
          StackInv (e 80) rest.length (rest.map (dfsFrameValOf w)) (8 * B) ∧
          e 81 = .int rest.length ∧ e 82 = dfsFrameValOf w topF)
        (fun e' => LoopInv e' ∧ Vdet e' < (rest.map DfsFrame.pops).sum + topF.pops)
        (1000 * B ^ 4) := by
      cases topF with
      | gate gt =>
          have hgtB : (gateValOf w gt).bitLen ≤ 3 * B + 14 := htopValid
          refine detRun_weaken (detRun_ite
            (Cg := 8 * B ^ 2 + 50 * B + 30) (Bt := 95 * B ^ 3 + 10 * B ^ 2 + 80 * B + 30) (Bf := 1)
            (fun e ⟨_, _, _, _, h82⟩ => by
              have hv : (evalExpr e (.get (.var 82) (.const 0))).1 = .int 1 := by
                simp [evalExpr, h82, dfsFrameValOf]
              simp only [evalExpr, h82, h0c, h0b, h1c, h1b, dfsFrameValOf, Int.toNat_zero,
                List.getD_cons_zero] at htopFB ⊢
              omega)
            (detRun_assign 67 (.push (.var 67) (.get (.var 82) (.const 1)))
              (fun e => (ROEnv e ∧ e 67 = gateListValOf w emitted ∧
                StackInv (e 80) rest.length (rest.map (dfsFrameValOf w)) (8 * B) ∧
                e 81 = .int rest.length ∧ e 82 = dfsFrameValOf w (.gate gt)) ∧
                (evalExpr e (.eq (.get (.var 82) (.const 0)) (.const 1))).1.toBool = true)
              (fun e' => LoopInv e' ∧ Vdet e' < (rest.map DfsFrame.pops).sum + (DfsFrame.gate gt).pops)
              (95 * B ^ 3 + 10 * B ^ 2 + 80 * B + 30)
              (fun e ⟨⟨_, h67', _, _, h82⟩, _⟩ => by
                have hv : (evalExpr e (.get (.var 82) (.const 1))).1 = gateValOf w gt := by
                  simp [evalExpr, h82, dfsFrameValOf]
                simp only [evalExpr_cost_push, evalExpr_cost_get, evalExpr_cost_var,
                  evalExpr_cost_const, evalExpr_val_var, evalExpr_val_const,
                  h67', h82, h1c, h1b, hv]
                omega)
              (fun e ⟨⟨⟨h44, h45, h47, h50, h51, h56, h66⟩, h67', hS, hsp', h82⟩, _⟩ => by
                set v67 := (evalExpr e (.push (.var 67) (.get (.var 82) (.const 1)))).1
                have hS' : StackInv (envSet e 67 v67 80) rest.length (rest.map (dfsFrameValOf w)) (8 * B) := by
                  rw [envSet_ne _ (by decide)]; exact hS
                have hsp'' : envSet e 67 v67 81 = .int rest.length := by rwa [envSet_ne _ (by decide)]
                refine ⟨⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)]⟩,
                  emitted ++ [gt], rest, ?_, ?_, hrestValid, ?_, hS', hsp''⟩, ?_⟩
                · simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
                    List.flatMap_cons, DfsFrame.emit, List.append_assoc] at hEq ⊢
                  exact hEq
                · simp only [List.map_append, List.map_singleton, List.sum_append,
                    List.sum_singleton, DfsFrame.pops] at hPops
                  omega
                · simp only [envSet_self, v67, evalExpr, h67', h82, dfsFrameValOf, gateListValOf,
                    valOfList, Int.toNat_one, List.getD_cons_succ, List.getD_cons_zero,
                    List.map_append, List.map_singleton]
                · rw [hVdet_eq _ rest hS' hsp'']
                  simp [DfsFrame.pops]))
            (fun e ⟨⟨_, _, _, _, h82⟩, hcond⟩ => by
              simp [evalExpr, h82, dfsFrameValOf] at hcond))
            (fun _ h => h) (fun _ _ _ hp _ => hp) (by
              have ⟨hb2, hb3, hb4, _, _, _⟩ := poly_step_le B hB4
              omega)
      | block colIdx k hleB rows =>
          have hrowsLen : rows.length ≤ b := htopValid
          have hcolB : (Val.int colIdx).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
          have hkB : (Val.int k).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
          have hrowsB : (valOfList (fun r : Fin b => Val.int r.1) rows).bitLen ≤ B ^ 2 + 3 * B + 1 :=
            bitLen_rowsVal_le rows B hbB (le_trans hrowsLen hbB)
          -- Inner `ite (k == 0)`
          have hinnerIte : DetRun
              (.ite (.eq (.var 84) (.const 0)) dfsLeafProg dfsSplitProg)
              (fun e => ROEnv e ∧ e 67 = gateListValOf w emitted ∧
                StackInv (e 80) rest.length (rest.map (dfsFrameValOf w)) (8 * B) ∧
                e 81 = .int rest.length ∧ e 83 = .int colIdx ∧ e 84 = .int k ∧
                e 85 = valOfList (fun r : Fin b => .int r.1) rows)
              (fun e' => LoopInv e' ∧ Vdet e' < (rest.map DfsFrame.pops).sum + (DfsFrame.block (ι := ι) colIdx k hleB rows).pops)
              (900 * B ^ 4) := by
            cases k with
            | zero =>
                have hemPlus : emitted.length + rows.length ≤ 6 * B ^ 2 := by
                  have h1 := congrArg List.length hEq
                  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
                    List.flatMap_cons, DfsFrame.emit_block_zero, List.length_append,
                    List.length_map] at h1
                  omega
                have hleaf := detRun_frame
                  (dfsLeafProg_spec w W acc rows emitted B hB4 hWArrB haccB
                    (le_trans hrowsLen hbB) hemPlus hEmGate)
                  (F := fun e => ROEnv e ∧
                    StackInv (e 80) rest.length (rest.map (dfsFrameValOf w)) (8 * B) ∧
                    e 81 = .int rest.length)
                  (fun e e' hfr ⟨⟨h44, h45, h47, h50, h51, h56, h66⟩, hS, hsp'⟩ =>
                    ⟨⟨by rw [hfr 44 (fun h => by have := dfsLeafProg_mods h; simp at this), h44],
                      by rw [hfr 45 (fun h => by have := dfsLeafProg_mods h; simp at this), h45],
                      by rw [hfr 47 (fun h => by have := dfsLeafProg_mods h; simp at this), h47],
                      by rw [hfr 50 (fun h => by have := dfsLeafProg_mods h; simp at this), h50],
                      by rw [hfr 51 (fun h => by have := dfsLeafProg_mods h; simp at this), h51],
                      by rw [hfr 56 (fun h => by have := dfsLeafProg_mods h; simp at this), h56],
                      by rw [hfr 66 (fun h => by have := dfsLeafProg_mods h; simp at this), h66]⟩,
                     by rw [hfr 80 (fun h => by have := dfsLeafProg_mods h; simp at this)]; exact hS,
                     by rw [hfr 81 (fun h => by have := dfsLeafProg_mods h; simp at this), hsp']⟩)
                refine detRun_cost_le (detRun_ite
                  (Cg := 2 * B + 12) (Bt := 120 * B ^ 4) (Bf := 1)
                  (fun e ⟨_, _, _, _, _, h84, _⟩ => by
                    simp only [evalExpr, h84, h0c, h0b]; omega)
                  (detRun_weaken hleaf
                    (fun e ⟨⟨hR, h67', hS, hsp', _, _, h85⟩, _⟩ =>
                      ⟨⟨hR.2.2.2.1, hR.2.2.2.2.1, h85, h67'⟩, ⟨hR, hS, hsp'⟩⟩)
                    (fun _ env' _ ⟨h67', hR, hS, hsp'⟩ _ => by
                      refine ⟨⟨hR, emitted ++ rows.map (fun r => Gate.cnot acc (y r)), rest,
                        ?_, ?_, hrestValid, h67', hS, hsp'⟩, ?_⟩
                      · simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
                          List.flatMap_cons, DfsFrame.emit_block_zero, List.append_assoc] at hEq ⊢
                        exact hEq
                      · simp only [List.map_append, List.map_singleton, List.sum_append,
                          List.sum_singleton, DfsFrame.pops] at hPops
                        omega
                      · rw [hVdet_eq env' rest hS hsp']; simp [DfsFrame.pops])
                    le_rfl)
                  (fun e ⟨⟨_, _, _, _, _, h84, _⟩, hcond⟩ => by simp [evalExpr, h84] at hcond))
                  (by
                    have ⟨hb2, hb3, hb4, _, _, _⟩ := poly_step_le B hB4
                    omega)
            | succ k' =>
                have hpops_split : 4 * 2 ^ (k' + 1) - 3 = 1 + (1 + (4 * 2 ^ k' - 3) + 1 + (4 * 2 ^ k' - 3)) := by
                  have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
                  rw [pow_succ]; omega
                have hrest4 : rest.length + 4 ≤ 8 * B := by
                  have h1 := length_le_pops_sum rest
                  simp only [List.map_append, List.map_singleton, List.sum_append,
                    List.sum_singleton, DfsFrame.pops] at hPops
                  have h2 : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
                  rw [pow_succ] at hPops; omega
                have hsplit := detRun_frame
                  (dfsSplitProg_spec w g acc Q s colIdx k' hleB rows rest B hB4 haB hbB hpowL hm1
                    hgArrB haccB hrowsLen hrest4 hrestValid)
                  (F := fun e => ROEnv e ∧ e 67 = gateListValOf w emitted)
                  (fun e e' hfr ⟨⟨h44, h45, h47, h50, h51, h56, h66⟩, h67'⟩ =>
                    ⟨⟨by rw [hfr 44 (fun h => by have := dfsSplitProg_mods h; simp at this), h44],
                      by rw [hfr 45 (fun h => by have := dfsSplitProg_mods h; simp at this), h45],
                      by rw [hfr 47 (fun h => by have := dfsSplitProg_mods h; simp at this), h47],
                      by rw [hfr 50 (fun h => by have := dfsSplitProg_mods h; simp at this), h50],
                      by rw [hfr 51 (fun h => by have := dfsSplitProg_mods h; simp at this), h51],
                      by rw [hfr 56 (fun h => by have := dfsSplitProg_mods h; simp at this), h56],
                      by rw [hfr 66 (fun h => by have := dfsSplitProg_mods h; simp at this), h66]⟩,
                     by rw [hfr 67 (fun h => by have := dfsSplitProg_mods h; simp at this), h67']⟩)
                refine detRun_cost_le (detRun_ite
                  (Cg := 2 * B + 12) (Bt := 1) (Bf := 3000 * B ^ 3)
                  (fun e ⟨_, _, _, _, _, h84, _⟩ => by
                    simp only [evalExpr, h84, h0c, h0b]; omega)
                  (fun e ⟨⟨_, _, _, _, _, h84, _⟩, hcond⟩ => by
                    simp only [evalExpr, h84] at hcond
                    split_ifs at hcond with heq
                    · injection heq with hz; omega
                    · simp at hcond)
                  (detRun_weaken hsplit
                    (fun e ⟨⟨hR, h67', hS, hsp', h83, h84, h85⟩, _⟩ =>
                      ⟨⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2,
                        h83, h84, h85, hS, hsp'⟩, ⟨hR, h67'⟩⟩)
                    (fun _ env' _ ⟨⟨hS, hsp'⟩, ⟨hR, h67'⟩⟩ _ => by
                      set cIdx : Fin a := ⟨colIdx, by omega⟩
                      set rows0 := rows.filter fun r => !decide (M r cIdx = 1)
                      set rows1 := rows.filter fun r => decide (M r cIdx = 1)
                      set fG : DfsFrame a b ι := .gate (Gate.cnot (x cIdx) acc)
                      set fB1 : DfsFrame a b ι := .block (colIdx + 1) k' (by omega) rows1
                      set fB0 : DfsFrame a b ι := .block (colIdx + 1) k' (by omega) rows0
                      set live' := rest ++ [fG, fB1, fG, fB0]
                      have hS' : StackInv (env' 80) live'.length (live'.map (dfsFrameValOf w)) (8 * B) := by
                        simpa [live', fG, x, Function.comp_apply] using hS
                      have hsp'' : env' 81 = .int live'.length := by simpa [live'] using hsp'
                      have hPops' : (live'.map DfsFrame.pops).sum + 1 =
                          (rest.map DfsFrame.pops).sum + (DfsFrame.block (ι := ι) colIdx (k' + 1) hleB rows).pops := by
                        simp only [live', List.map_append, List.map_cons, List.map_nil,
                          List.sum_append, List.sum_cons, List.sum_nil, add_zero, DfsFrame.pops,
                          fG, fB1, fB0]
                        omega
                      refine ⟨⟨hR, emitted, live', ?_, ?_, ?_, h67', hS', hsp''⟩, ?_⟩
                      · simp only [live', List.reverse_append, List.reverse_cons, List.reverse_nil,
                          List.nil_append, List.append_assoc, List.flatMap_append, List.flatMap_cons,
                          List.flatMap_nil, List.append_nil]
                        have hsplitE := DfsFrame.emit_block_succ x y acc M colIdx k' hleB rows
                        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
                          List.flatMap_cons, hsplitE, List.append_assoc] at hEq
                        simpa [fG, fB1, fB0, List.append_assoc] using hEq
                      · simp only [List.map_append, List.map_singleton, List.sum_append,
                          List.sum_singleton] at hPops
                        omega
                      · intro f hf
                        simp only [live', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
                        rcases hf with hf | rfl | rfl | rfl | rfl
                        · exact hrestValid f hf
                        · have := hgWireB cIdx
                          simp only [DfsFrameValid, fG, gateValOf, Val.bitLen_arr, List.map_cons,
                            List.map_nil, List.sum_cons, List.sum_nil, h5b]; omega
                        · exact le_trans (List.length_filter_le _ _) hrowsLen
                        · have := hgWireB cIdx
                          simp only [DfsFrameValid, fG, gateValOf, Val.bitLen_arr, List.map_cons,
                            List.map_nil, List.sum_cons, List.sum_nil, h5b]; omega
                        · exact le_trans (List.length_filter_le _ _) hrowsLen
                      · rw [hVdet_eq env' live' hS' hsp'']; omega)
                    le_rfl))
                  (by
                    have ⟨hb2, hb3, hb4, _, _, _⟩ := poly_step_le B hB4
                    omega)
          -- Outer `ite` false branch (unpack `83, 84, 85` then `hinnerIte`)
          refine detRun_cost_le (detRun_ite
            (Cg := 8 * B ^ 2 + 50 * B + 30) (Bt := 1) (Bf := 900 * B ^ 4 + 30 * B ^ 2 + 200 * B + 100)
            (fun e ⟨_, _, _, _, h82⟩ => by
              simp only [evalExpr, h82, h0c, h0b, h1c, h1b, dfsFrameValOf, Int.toNat_zero,
                List.getD_cons_zero] at htopFB ⊢
              omega)
            (fun e ⟨⟨_, _, _, _, h82⟩, hcond⟩ => by simp [evalExpr, h82, dfsFrameValOf] at hcond)
            (detRun_weaken
              (detRun_assign_seq
                (Mid := fun e => ROEnv e ∧ e 67 = gateListValOf w emitted ∧
                  StackInv (e 80) rest.length (rest.map (dfsFrameValOf w)) (8 * B) ∧
                  e 81 = .int rest.length ∧ e 82 = dfsFrameValOf w (.block colIdx k hleB rows) ∧
                  e 83 = .int colIdx)
                (B₁ := 6 * B ^ 2 + 40 * B + 12)
                (fun e ⟨⟨_, _, _, _, h82⟩, _⟩ => by
                  simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
                    evalExpr_val_var, evalExpr_val_const, h82, h1c, h1b]; omega)
                (fun e ⟨⟨⟨h44, h45, h47, h50, h51, h56, h66⟩, h67', hS, hsp', h82⟩, _⟩ =>
                  ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                    by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                    by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                    by rwa [envSet_ne _ (by decide)]⟩, by rwa [envSet_ne _ (by decide)],
                   by rw [envSet_ne _ (by decide)]; exact hS,
                   by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                   by simp [envSet_self, evalExpr, h82, dfsFrameValOf]⟩)
                (detRun_assign_seq
                  (Mid := fun e => ROEnv e ∧ e 67 = gateListValOf w emitted ∧
                    StackInv (e 80) rest.length (rest.map (dfsFrameValOf w)) (8 * B) ∧
                    e 81 = .int rest.length ∧ e 82 = dfsFrameValOf w (.block colIdx k hleB rows) ∧
                    e 83 = .int colIdx ∧ e 84 = .int k)
                  (B₁ := 6 * B ^ 2 + 40 * B + 12)
                  (fun e ⟨_, _, _, _, h82, _⟩ => by
                    simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
                      evalExpr_val_var, evalExpr_val_const, h82, h2c, h2b]; omega)
                  (fun e ⟨⟨h44, h45, h47, h50, h51, h56, h66⟩, h67', hS, hsp', h82, h83⟩ =>
                    ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                      by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                      by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                      by rwa [envSet_ne _ (by decide)]⟩, by rwa [envSet_ne _ (by decide)],
                     by rw [envSet_ne _ (by decide)]; exact hS,
                     by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                     by rwa [envSet_ne _ (by decide)],
                     by simp [envSet_self, evalExpr, h82, dfsFrameValOf]⟩)
                  (detRun_assign_seq
                    (Mid := fun e => ROEnv e ∧ e 67 = gateListValOf w emitted ∧
                      StackInv (e 80) rest.length (rest.map (dfsFrameValOf w)) (8 * B) ∧
                      e 81 = .int rest.length ∧ e 83 = .int colIdx ∧ e 84 = .int k ∧
                      e 85 = valOfList (fun r : Fin b => .int r.1) rows)
                    (B₁ := 6 * B ^ 2 + 40 * B + 12)
                    (fun e ⟨_, _, _, _, h82, _, _⟩ => by
                      simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
                        evalExpr_val_var, evalExpr_val_const, h82, h3c, h3b]; omega)
                    (fun e ⟨⟨h44, h45, h47, h50, h51, h56, h66⟩, h67', hS, hsp', h82, h83, h84⟩ =>
                      ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                        by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                        by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                        by rwa [envSet_ne _ (by decide)]⟩, by rwa [envSet_ne _ (by decide)],
                       by rw [envSet_ne _ (by decide)]; exact hS,
                       by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                       by rwa [envSet_ne _ (by decide)],
                       by simp [envSet_self, evalExpr, h82, dfsFrameValOf]⟩)
                    hinnerIte)))
              (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)))
            (by
              have ⟨hb2, hb3, hb4, _, _, _⟩ := poly_step_le B hB4
              omega)
    -- Combine `hpop` and `hbranch` for this concrete `env`
    have hseq := detRun_seq hpop hbranch
    obtain ⟨steps, hdone, ⟨hLI', hVlt⟩, hfr, hcost⟩ := hseq env
      ⟨hRO, h67, by simpa [List.map_append] using hStk, by simpa using hSp⟩
    dsimp only at hcost
    refine ⟨steps, hdone, ⟨hLI', by rw [hVinit]; exact hVlt⟩, hfr, ?_⟩
    exact le_trans hcost (by
      dsimp only
      have ⟨hb2, hb3, hb4, _, _, _⟩ := poly_step_le B hB4
      omega)
  -- Wrap `hstep` into `detSpecC_while`
  refine detSpecC_weaken
    (detSpecC_while (.le (.const 1) (.var 81)) _ LoopInv Vdet (8 * B)
      (1200 * B ^ 4) (16 * B + 12) (16 * B + 12)
      (fun env ⟨_, _, live, _, hPops, _, _, hStk, hSp⟩ => by
        rw [hVdet_eq env live hStk hSp]; exact hPops)
      hstep
      (fun env ⟨_, _, live, _, hPops, _, _, _, hSp⟩ _ => by
        have hc := (hcond_eval env live.length hSp).2
        have hlen := le_trans (length_le_pops_sum live) hPops
        have hspB : (Val.int live.length).bitLen ≤ 8 * B + 2 := bitLen_int_nat_le hlen
        omega)
      (fun env ⟨_, _, live, _, hPops, _, _, _, hSp⟩ _ => by
        have hc := (hcond_eval env live.length hSp).2
        have hlen := le_trans (length_le_pops_sum live) hPops
        have hspB : (Val.int live.length).bitLen ≤ 8 * B + 2 := bitLen_int_nat_le hlen
        omega))
    (fun env ⟨h44, h45, h47, h50, h51, h56, h66, h67, hStk, hSp⟩ =>
      ⟨⟨h44, h45, h47, h50, h51, h56, h66⟩, pref, [initF],
        by simp [target],
        by simp only [List.map_singleton, List.sum_singleton, initF, DfsFrame.pops]; omega,
        by intro f hf; simp only [List.mem_singleton] at hf; subst hf; simp [DfsFrameValid, initF],
        h67, by simpa using hStk, by simpa using hSp⟩)
    (fun _ env' _ ⟨⟨_, emitted, live, hEq, _, _, h67, _, hSp⟩, hcond⟩ _ => by
      have hc := (hcond_eval env' live.length hSp).1
      rw [hcond] at hc
      have h0 : live.length = 0 := by
        have : ¬ (1 ≤ live.length) := by simpa using hc.symm
        omega
      have hnil : live = [] := List.eq_nil_of_length_eq_zero h0
      subst hnil
      simp only [List.reverse_nil, List.flatMap_nil, List.append_nil] at hEq
      rwa [hEq] at h67)
    (by
      have hexp : 8 * B * (16 * B + 12 + 1200 * B ^ 4) =
          9600 * B ^ 5 + 128 * B ^ 2 + 96 * B := by ring
      have ⟨hb2, hb3, hb4, hb5, _, _⟩ := poly_step_le B hB4
      omega)

/-- Appends `Prop21.dfsLinMap (g ∘ eIn) (W ∘ eOut) acc (extMat (extCorrTable Q s))` onto
register `67`. Modifies only `67, 76..96`. -/
def emitDfsLinMapProg : DetProg :=
  seqL [
    log2Prog 75 76 77,
    .ite (.eq (.var 76) (.const 0)) (.assign 76 (.const 1)) .skip,
    .assign 79 .emptyArr,
    forRangeProg 88 75 (.assign 79 (.push (.var 79) (.var 88))),
    .assign 77 (.const 0),
    .while (eLt (.var 77) (.var 74)) (seqL [
      .assign 78 (.sub (.var 74) (.var 77)),
      .ite (eLt (.var 76) (.var 78)) (.assign 78 (.var 76)) .skip,
      .assign 80 (.push .emptyArr (eArr4 (.const 0) (.var 77) (.var 78) (.var 79))),
      .assign 81 (.const 1),
      dfsBlockProg,
      .assign 77 (.add (.var 77) (.var 78))
    ])
  ]

lemma emitDfsLinMapProg_mods :
    emitDfsLinMapProg.mods ⊆ {67, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96} := by
  intro r hr
  simp only [emitDfsLinMapProg, seqL, forRangeProg, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty, or_false] at hr ⊢
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | omega
    | (have := log2Prog_mods 75 76 77 h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega)
    | (have := dfsBlockProg_mods h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega)

lemma emitDfsLinMapProg_spec {ι : Type*} (w : ι → ℕ) {Lr Lc Lin m : ℕ}
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι)
    (W : Bits (Fin Lc) × Fin (m + 1) → ι) (acc : ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) (pref : List (Gate ι))
    (B : ℕ) (hB4 : 4 ≤ B)
    (haB : 2 ^ Lr * 2 ^ Lin ≤ B) (hbB : 2 ^ Lc * (m + 1) ≤ B)
    (hpowL : 2 ^ (Lr + Lc + Lin) ≤ B) (hm1 : m + 1 ≤ B)
    (hgArrB : (valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id).bitLen ≤ B)
    (hWArrB : (valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id).bitLen ≤ B)
    (haccB : (valOfNat (w acc)).bitLen ≤ B + 1)
    (hprefLen : pref.length ≤ 2 * B)
    (hprefGate : ∀ gt ∈ pref, (gateValOf w gt).bitLen ≤ 3 * B + 14) :
    DetRun emitDfsLinMapProg
      (fun env =>
        env 44 = .int (2 ^ Lc : ℕ) ∧ env 45 = .int (2 ^ Lin : ℕ) ∧
        env 47 = valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id ∧
        env 50 = valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id ∧
        env 51 = valOfNat (w acc) ∧ env 56 = wordTableVal Q s ∧
        env 66 = .int (m + 1 : ℕ) ∧ env 67 = gateListValOf w pref ∧
        env 74 = .int (2 ^ Lr * 2 ^ Lin : ℕ) ∧ env 75 = .int (2 ^ Lc * (m + 1) : ℕ))
      (fun env' => env' 67 = gateListValOf w (pref ++
        Prop21.dfsLinMap (g ∘ Prop21.eIn Lr Lin) (W ∘ Prop21.eOut Lc (m + 1)) acc
          (Prop21.extMat (Prop21.extCorrTable Q s))))
      (12000 * B ^ 6) := by
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h0b : (Val.int 0).bitLen = 2 := by decide
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  set a := 2 ^ Lr * 2 ^ Lin
  set b := 2 ^ Lc * (m + 1)
  have ha1 : 1 ≤ a := Nat.mul_pos (Nat.two_pow_pos Lr) (Nat.two_pow_pos Lin)
  have hb1 : 1 ≤ b := Nat.mul_pos (Nat.two_pow_pos Lc) (Nat.succ_pos m)
  set sBlk := max 1 (Nat.log 2 b)
  have hs1 : 1 ≤ sBlk := le_max_left 1 _
  have hsB : sBlk ≤ B := by
    have hlog := Nat.log_le_self 2 b
    omega
  have hsBit : (Val.int sBlk).bitLen ≤ B + 2 := bitLen_int_nat_le hsB
  have haBit : (Val.int a).bitLen ≤ B + 2 := bitLen_int_nat_le haB
  have hbBit : (Val.int b).bitLen ≤ B + 2 := bitLen_int_nat_le hbB
  set x := g ∘ Prop21.eIn Lr Lin
  set y := W ∘ Prop21.eOut Lc (m + 1)
  set M := Prop21.extMat (Prop21.extCorrTable Q s)
  set gArrVal := valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id
  set WArrVal := valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id
  set initRowsVal := valOfList (fun r : Fin b => Val.int r.1) (List.finRange b)
  have hinitRowsB : initRowsVal.bitLen ≤ B ^ 2 + 3 * B + 1 :=
    bitLen_rowsVal_le (List.finRange b) B hbB (by simp; exact hbB)
  have hfullLen : (pref ++ Prop21.dfsBlocks sBlk hs1 y acc x M).length ≤ 6 * B ^ 2 := by
    have h1 : (Prop21.dfsBlocks sBlk hs1 y acc x M).length ≤ 5 * B ^ 2 :=
      length_dfsBlocks_le_quad hb1 B haB hbB y acc x M
    simp only [List.length_append]
    have ⟨hb2, _, _, _, _, _⟩ := poly_step_le B hB4
    omega
  have hfullGate : ∀ gt ∈ pref ++ Prop21.dfsBlocks sBlk hs1 y acc x M,
      (gateValOf w gt).bitLen ≤ 3 * B + 14 := by
    intro gt hgt
    have hgWireB : ∀ idx : Fin a, (valOfNat (w (x idx))).bitLen ≤ B + 1 := by
      intro idx
      have := Val.bitLen_getD_le
        ((List.ofFn (id : Fin a → Fin a)).map fun i => valOfNat (w (x i))) idx.1
      rw [valOfFinVec_getD _ _ idx.1 idx.2] at this
      exact le_trans this (Nat.add_le_add_right hgArrB 1)
    have hWwireB : ∀ r : Fin b, (valOfNat (w (y r))).bitLen ≤ B + 1 := by
      intro r
      have := Val.bitLen_getD_le
        ((List.ofFn (id : Fin b → Fin b)).map fun i => valOfNat (w (y i))) r.1
      rw [valOfFinVec_getD _ _ r.1 r.2] at this
      exact le_trans this (Nat.add_le_add_right hWArrB 1)
    have h5b : (Val.int 5).bitLen = 5 := by decide
    have hblk : ∀ (k : ℕ) (u : Fin k → ι) (M' : Matrix (Fin b) (Fin k) (ZMod 2))
        (rs : List (Fin b)) (g' : Gate ι),
        (∀ j, (valOfNat (w (u j))).bitLen ≤ B + 1) →
        g' ∈ Prop21.dfsBlock k u y acc M' rs → (gateValOf w g').bitLen ≤ 3 * B + 14 := by
      intro k; induction k with
      | zero =>
          intro u M' rs g' _ hm
          simp only [Prop21.dfsBlock, List.mem_map] at hm
          rcases hm with ⟨r, _, rfl⟩
          have := hWwireB r
          simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, h5b]; omega
      | succ k ih =>
          intro u M' rs g' hu hm
          simp only [Prop21.dfsBlock, List.mem_append, List.mem_singleton] at hm
          rcases hm with ((hm | rfl) | hm) | rfl
          · exact ih _ _ _ g' (fun j => hu j.succ) hm
          · have := hu 0
            simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, h5b]; omega
          · exact ih _ _ _ g' (fun j => hu j.succ) hm
          · have := hu 0
            simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, h5b]; omega
    have hblks : ∀ (n : ℕ) (u : Fin n → ι) (M' : Matrix (Fin b) (Fin n) (ZMod 2)) (g' : Gate ι),
        (∀ j, (valOfNat (w (u j))).bitLen ≤ B + 1) →
        g' ∈ Prop21.dfsBlocks sBlk hs1 y acc u M' → (gateValOf w g').bitLen ≤ 3 * B + 14 := by
      intro n; induction n using Nat.strong_induction_on with
      | h n ih =>
          intro u M' g' hu hm
          cases n with
          | zero => simp [Prop21.dfsBlocks] at hm
          | succ n' =>
              rw [Prop21.dfsBlocks] at hm
              split_ifs at hm with hle
              · exact hblk _ _ _ _ g' hu hm
              · rcases List.mem_append.mp hm with hm | hm
                · exact hblk _ _ _ _ g' (fun j => hu _) hm
                · exact ih (n' + 1 - sBlk) (by omega) _ _ g' (fun j => hu _) hm
    rcases List.mem_append.mp hgt with hgt | hgt
    · exact hprefGate gt hgt
    · exact hblks a x M gt hgWireB hgt
  set ROEnv : (ℕ → Val) → Prop := fun env =>
    env 44 = .int (2 ^ Lc : ℕ) ∧ env 45 = .int (2 ^ Lin : ℕ) ∧
    env 47 = gArrVal ∧ env 50 = WArrVal ∧ env 51 = valOfNat (w acc) ∧
    env 56 = wordTableVal Q s ∧ env 66 = .int (m + 1 : ℕ) ∧
    env 74 = .int a ∧ env 75 = .int b
  -- Step 1: log2Prog 75 76 77 + max 1
  have hlog := detRun_frame (log2Prog_spec (rVal := 75) (rOut := 76) (rTmp := 77)
      (by decide) (by decide) (by decide) b hb1)
    (F := fun e => ROEnv e ∧ e 67 = gateListValOf w pref)
    (fun e e' hfr ⟨⟨h44, h45, h47, h50, h51, h56, h66, h74, h75⟩, h67⟩ =>
      ⟨⟨by rw [hfr 44 (fun h => by have := log2Prog_mods 75 76 77 h; simp at this), h44],
        by rw [hfr 45 (fun h => by have := log2Prog_mods 75 76 77 h; simp at this), h45],
        by rw [hfr 47 (fun h => by have := log2Prog_mods 75 76 77 h; simp at this), h47],
        by rw [hfr 50 (fun h => by have := log2Prog_mods 75 76 77 h; simp at this), h50],
        by rw [hfr 51 (fun h => by have := log2Prog_mods 75 76 77 h; simp at this), h51],
        by rw [hfr 56 (fun h => by have := log2Prog_mods 75 76 77 h; simp at this), h56],
        by rw [hfr 66 (fun h => by have := log2Prog_mods 75 76 77 h; simp at this), h66],
        by rw [hfr 74 (fun h => by have := log2Prog_mods 75 76 77 h; simp at this), h74],
        by rw [hfr 75 (fun h => by have := log2Prog_mods 75 76 77 h; simp at this), h75]⟩,
       by rw [hfr 67 (fun h => by have := log2Prog_mods 75 76 77 h; simp at this), h67]⟩)
  have hmax1 : DetRun (.ite (.eq (.var 76) (.const 0)) (.assign 76 (.const 1)) .skip)
      (fun e => e 76 = .int (Nat.log 2 b) ∧ ROEnv e ∧ e 67 = gateListValOf w pref)
      (fun e => e 76 = .int sBlk ∧ ROEnv e ∧ e 67 = gateListValOf w pref)
      (2 * B + 20) := by
    have hlogB : (Val.int (Nat.log 2 b)).bitLen ≤ B + 2 :=
      bitLen_int_nat_le (le_trans (Nat.log_le_self 2 b) hbB)
    refine detRun_weaken (detRun_ite
      (Cg := 2 * B + 12) (Bt := 3) (Bf := 1)
      (fun e ⟨h76, _, _⟩ => by simp only [evalExpr, h76, h0c, h0b]; omega)
      (detRun_assign 76 (.const 1)
        (fun e => (e 76 = .int (Nat.log 2 b) ∧ ROEnv e ∧ e 67 = gateListValOf w pref) ∧
          (evalExpr e (.eq (.var 76) (.const 0))).1.toBool = true)
        (fun e => e 76 = .int sBlk ∧ ROEnv e ∧ e 67 = gateListValOf w pref) 3
        (fun _ _ => by simp [evalExpr, h1c])
        (fun e ⟨⟨h76, ⟨h44, h45, h47, h50, h51, h56, h66, h74, h75⟩, h67⟩, hcond⟩ => by
          have h0 : Nat.log 2 b = 0 := by
            simp only [evalExpr, h76] at hcond
            split_ifs at hcond with heq
            · injection heq with hi; omega
            · simp at hcond
          refine ⟨by simp [envSet_self, evalExpr, sBlk, h0],
            ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
             by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
             by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
             by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
             by rwa [envSet_ne _ (by decide)]⟩, by rwa [envSet_ne _ (by decide)]⟩))
      (detRun_weaken (detRun_skip _) (fun _ h => h)
        (fun _ env' _ ⟨⟨h76, hR, h67⟩, hcond⟩ _ => by
          have hne : Nat.log 2 b ≠ 0 := by
            intro h0; simp [evalExpr, h76, h0] at hcond
          have hmax : sBlk = Nat.log 2 b := by dsimp only [sBlk]; omega
          exact ⟨by rwa [hmax], hR, h67⟩)
        le_rfl))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
  -- Step 2: build `initRowsVal` into reg 79
  set RowsInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    env 76 = .int sBlk ∧ ROEnv env ∧ env 67 = gateListValOf w pref ∧
    env 79 = valOfList (fun r : Fin b => .int r.1) ((List.finRange b).take i)
  have hbuildRows : DetRun (forRangeProg 88 75 (.assign 79 (.push (.var 79) (.var 88))))
      (fun e => RowsInv 0 e ∧ e 75 = .int b)
      (fun e => RowsInv b e ∧ e 75 = .int b)
      (b * (2 * B ^ 2 + 12 * B + 20 + 8 * b + 40) + 6 * b + 35) := by
    refine detRun_forRange (by decide) (by simp [Stmt.mods]) (by simp [Stmt.mods])
      b RowsInv (2 * B ^ 2 + 12 * B + 20)
      (fun i e v ⟨h76, ⟨h44, h45, h47, h50, h51, h56, h66, h74, h75⟩, h67, h79⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)],
         ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
          by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
          by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
          by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
          by rwa [envSet_ne _ (by decide)]⟩,
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩)
      (fun i hi => by
        have hiB : (Val.int i).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
        have h79B : (valOfList (fun r : Fin b => Val.int r.1) ((List.finRange b).take i)).bitLen ≤
            B ^ 2 + 3 * B + 1 := bitLen_rowsVal_le _ B hbB (by simp; omega)
        refine detRun_assign 79 (.push (.var 79) (.var 88)) _ (RowsInv (i + 1)) (2 * B ^ 2 + 12 * B + 20)
          (fun e ⟨⟨_, _, _, h79⟩, h88, _⟩ => by
            simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h79, h88]; omega)
          (fun e ⟨⟨h76, ⟨h44, h45, h47, h50, h51, h56, h66, h74, h75⟩, h67, h79⟩, h88, _⟩ => by
            refine ⟨by rwa [envSet_ne _ (by decide)],
              ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)]⟩,
              by rwa [envSet_ne _ (by decide)], ?_⟩
            simp only [envSet_self, evalExpr, h79, h88, valOfList]
            have htake : (List.finRange b).take (i + 1) = (List.finRange b).take i ++ [⟨i, hi⟩] := by
              rw [List.take_succ_eq_append_getElem (by simp [hi])]; simp
            simp [htake]))
  -- Step 3: outer `while (colOff < a)` loop
  set OuterInv : (ℕ → Val) → Prop := fun env =>
    env 76 = .int sBlk ∧ ROEnv env ∧ env 79 = initRowsVal ∧
    ∃ (colOff : ℕ) (hoff : colOff ≤ a) (emitted : List (Gate ι)),
      env 77 = .int colOff ∧ env 67 = gateListValOf w emitted ∧
      emitted ++ dfsBlocksFrom sBlk hs1 y acc x M colOff hoff =
        pref ++ Prop21.dfsBlocks sBlk hs1 y acc x M
  set Vout : (ℕ → Val) → ℕ := fun env =>
    match env 77 with | .int z => a - z.toNat | _ => 0
  have houterStep : DetSpecC
      (seqL [
        .assign 78 (.sub (.var 74) (.var 77)),
        .ite (eLt (.var 76) (.var 78)) (.assign 78 (.var 76)) .skip,
        .assign 80 (.push .emptyArr (eArr4 (.const 0) (.var 77) (.var 78) (.var 79))),
        .assign 81 (.const 1),
        dfsBlockProg,
        .assign 77 (.add (.var 77) (.var 78))
      ])
      (fun env => OuterInv env ∧ (evalExpr env (eLt (.var 77) (.var 74))).1.toBool = true)
      (fun env env' => OuterInv env' ∧ Vout env' < Vout env)
      (10500 * B ^ 5) := by
    intro env ⟨⟨h76, hR, h79, colOff, hoff, emitted, h77, h67, hEq⟩, hcond⟩
    have hlt : colOff < a := by
      have hc := (evalExpr_eLt_nat env 77 74 colOff a h77 hR.2.2.2.2.2.2.2.1).1
      rw [hcond] at hc; simpa using hc.symm
    set kBlk := min sBlk (a - colOff)
    have hk1 : 1 ≤ kBlk := by dsimp only [kBlk]; omega
    have hkle : colOff + kBlk ≤ a := by dsimp only [kBlk]; omega
    have hpowK : 2 ^ kBlk ≤ 2 * b :=
      le_trans (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _)) (pow_two_max_log_le b hb1)
    have hcolB : (Val.int colOff).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
    have hdiffB : (Val.int (a - colOff : ℕ)).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
    have hkBit : (Val.int kBlk).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
    have hstepEq := dfsBlocksFrom_step sBlk hs1 y acc x M colOff hlt
    have hEmNext : emitted ++ DfsFrame.emit x y acc M (.block colOff kBlk hkle (List.finRange b)) ++
        dfsBlocksFrom sBlk hs1 y acc x M (colOff + kBlk) hkle =
        pref ++ Prop21.dfsBlocks sBlk hs1 y acc x M := by
      rw [List.append_assoc, ← hstepEq, hEq]
    have hFinalLen : (emitted ++ DfsFrame.emit x y acc M (.block colOff kBlk hkle (List.finRange b))).length ≤
        6 * B ^ 2 := by
      have h1 := congrArg List.length hEmNext
      have h2 := hfullLen
      simp only [List.length_append] at h1 h2 ⊢; omega
    have hEmGate : ∀ gt ∈ emitted, (gateValOf w gt).bitLen ≤ 3 * B + 14 := fun gt hgt =>
      hfullGate gt (by rw [← hEq]; exact List.mem_append_left _ hgt)
    set initF : DfsFrame a b ι := .block colOff kBlk hkle (List.finRange b)
    have hminIte : DetRun (.ite (eLt (.var 76) (.var 78)) (.assign 78 (.var 76)) .skip)
        (fun e => e 76 = .int sBlk ∧ ROEnv e ∧ e 79 = initRowsVal ∧ e 77 = .int colOff ∧
          e 67 = gateListValOf w emitted ∧ e 78 = .int (a - colOff : ℕ))
        (fun e => e 76 = .int sBlk ∧ ROEnv e ∧ e 79 = initRowsVal ∧ e 77 = .int colOff ∧
          e 67 = gateListValOf w emitted ∧ e 78 = .int kBlk)
        (10 * B + 40) := by
      refine detRun_weaken (detRun_ite
        (Cg := 6 * B + 25) (Bt := B + 2) (Bf := 1)
        (fun e ⟨h76', _, _, _, _, h78'⟩ => by
          have hc := (evalExpr_eLt_nat e 76 78 sBlk (a - colOff) h76' h78').2; omega)
        (detRun_assign 78 (.var 76)
          (fun e => (e 76 = .int sBlk ∧ ROEnv e ∧ e 79 = initRowsVal ∧ e 77 = .int colOff ∧
            e 67 = gateListValOf w emitted ∧ e 78 = .int (a - colOff : ℕ)) ∧
            (evalExpr e (eLt (.var 76) (.var 78))).1.toBool = true)
          (fun e => e 76 = .int sBlk ∧ ROEnv e ∧ e 79 = initRowsVal ∧ e 77 = .int colOff ∧
            e 67 = gateListValOf w emitted ∧ e 78 = .int kBlk) (B + 2)
          (fun e ⟨⟨h76', _, _, _, _, _⟩, _⟩ => by simp only [evalExpr_cost_var, h76']; exact hsBit)
          (fun e ⟨⟨h76', ⟨h44, h45, h47, h50, h51, h56, h66, h74, h75⟩, h79', h77', h67', h78'⟩, hcond'⟩ => by
            have hslt : sBlk < a - colOff := by
              have hc := (evalExpr_eLt_nat e 76 78 sBlk (a - colOff) h76' h78').1
              rw [hcond'] at hc; simpa using hc.symm
            have hmin : kBlk = sBlk := by dsimp only [kBlk]; omega
            refine ⟨by rwa [envSet_ne _ (by decide)],
              ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)]⟩,
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)],
              by simp [envSet_self, evalExpr, h76', hmin]⟩))
        (detRun_weaken (detRun_skip _) (fun _ h => h)
          (fun _ env' _ ⟨⟨h76', hR', h79', h77', h67', h78'⟩, hcond'⟩ _ => by
            have hge : a - colOff ≤ sBlk := by
              have hc := (evalExpr_eLt_nat env' 76 78 sBlk (a - colOff) h76' h78').1
              rw [hcond'] at hc
              have hnot : ¬ (sBlk < a - colOff) := by simpa using hc.symm
              omega
            have hmin : kBlk = a - colOff := by dsimp only [kBlk]; omega
            exact ⟨h76', hR', h79', h77', h67', by rw [hmin]; exact h78'⟩)
          le_rfl))
        (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
    have hblk := detRun_frame
      (dfsBlockProg_spec w g W acc Q s colOff kBlk hkle hpowK emitted B hB4 haB hbB hpowL hm1
        hgArrB hWArrB haccB hFinalLen hEmGate)
      (F := fun e => e 76 = .int sBlk ∧ ROEnv e ∧ e 79 = initRowsVal ∧ e 77 = .int colOff ∧ e 78 = .int kBlk)
      (fun e e' hfr ⟨h76', ⟨h44, h45, h47, h50, h51, h56, h66, h74, h75⟩, h79', h77', h78'⟩ =>
        ⟨by rw [hfr 76 (fun h => by have := dfsBlockProg_mods h; simp at this), h76'],
         ⟨by rw [hfr 44 (fun h => by have := dfsBlockProg_mods h; simp at this), h44],
          by rw [hfr 45 (fun h => by have := dfsBlockProg_mods h; simp at this), h45],
          by rw [hfr 47 (fun h => by have := dfsBlockProg_mods h; simp at this), h47],
          by rw [hfr 50 (fun h => by have := dfsBlockProg_mods h; simp at this), h50],
          by rw [hfr 51 (fun h => by have := dfsBlockProg_mods h; simp at this), h51],
          by rw [hfr 56 (fun h => by have := dfsBlockProg_mods h; simp at this), h56],
          by rw [hfr 66 (fun h => by have := dfsBlockProg_mods h; simp at this), h66],
          by rw [hfr 74 (fun h => by have := dfsBlockProg_mods h; simp at this), h74],
          by rw [hfr 75 (fun h => by have := dfsBlockProg_mods h; simp at this), h75]⟩,
         by rw [hfr 79 (fun h => by have := dfsBlockProg_mods h; simp at this), h79'],
         by rw [hfr 77 (fun h => by have := dfsBlockProg_mods h; simp at this), h77'],
         by rw [hfr 78 (fun h => by have := dfsBlockProg_mods h; simp at this), h78']⟩)
    have hbody : DetRun
        (seqL [
          .assign 78 (.sub (.var 74) (.var 77)),
          .ite (eLt (.var 76) (.var 78)) (.assign 78 (.var 76)) .skip,
          .assign 80 (.push .emptyArr (eArr4 (.const 0) (.var 77) (.var 78) (.var 79))),
          .assign 81 (.const 1),
          dfsBlockProg,
          .assign 77 (.add (.var 77) (.var 78))
        ])
        (fun e => e 76 = .int sBlk ∧ ROEnv e ∧ e 79 = initRowsVal ∧ e 77 = .int colOff ∧
          e 67 = gateListValOf w emitted)
        (fun e' => OuterInv e' ∧ Vout e' < a - colOff)
        (10500 * B ^ 5) := by
      unfold seqL
      refine detRun_weaken
        (detRun_assign_seq
          (Mid := fun e => e 76 = .int sBlk ∧ ROEnv e ∧ e 79 = initRowsVal ∧ e 77 = .int colOff ∧
            e 67 = gateListValOf w emitted ∧ e 78 = .int (a - colOff : ℕ))
          (B₁ := 4 * B + 12)
          (fun e ⟨_, hR', _, h77', _⟩ => by
            simp only [evalExpr_cost_sub, evalExpr_cost_var, evalExpr_val_var,
              hR'.2.2.2.2.2.2.2.1, h77']; omega)
          (fun e ⟨h76', ⟨h44, h45, h47, h50, h51, h56, h66, h74, h75⟩, h79', h77', h67'⟩ =>
            ⟨by rwa [envSet_ne _ (by decide)],
             ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)]⟩,
             by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
             by rwa [envSet_ne _ (by decide)],
             by simp only [envSet_self, evalExpr, h74, h77']; congr 1; omega⟩)
          (detRun_seq hminIte
            (detRun_assign_seq
              (Mid := fun e => e 76 = .int sBlk ∧ ROEnv e ∧ e 79 = initRowsVal ∧ e 77 = .int colOff ∧
                e 67 = gateListValOf w emitted ∧ e 78 = .int kBlk ∧
                StackInv (e 80) 1 [dfsFrameValOf w initF] (8 * B))
              (B₁ := 10 * B ^ 2 + 80 * B + 100)
              (fun e ⟨_, _, h79', h77', _, h78'⟩ => by
                have h4 := evalExpr_eArr4 e (.const 0) (.var 77) (.var 78) (.var 79)
                have h4v : (evalExpr e (eArr4 (.const 0) (.var 77) (.var 78) (.var 79))).1 =
                    dfsFrameValOf w initF := by
                  rw [h4.1]; simp [evalExpr, h77', h78', h79', initF, dfsFrameValOf, initRowsVal]
                have hfB : (dfsFrameValOf w initF).bitLen ≤ 3 * B ^ 2 + 20 * B :=
                  bitLen_dfsFrameValOf_le w B hB4 haB hbB initF (by simp [DfsFrameValid, initF, hbB])
                simp only [evalExpr_cost_push, evalExpr_cost_emptyArr, evalExpr_val_emptyArr,
                  h4v, Val.bitLen_arr, List.map_nil, List.sum_nil]
                simp only [evalExpr_cost_const, evalExpr_cost_var, evalExpr_val_const,
                  evalExpr_val_var, h77', h78', h79', h0c, h0b] at h4
                omega)
              (fun e ⟨h76', ⟨h44, h45, h47, h50, h51, h56, h66, h74, h75⟩, h79', h77', h67', h78'⟩ => by
                have h4 := evalExpr_eArr4 e (.const 0) (.var 77) (.var 78) (.var 79)
                have h4v : (evalExpr e (eArr4 (.const 0) (.var 77) (.var 78) (.var 79))).1 =
                    dfsFrameValOf w initF := by
                  rw [h4.1]; simp [evalExpr, h77', h78', h79', initF, dfsFrameValOf, initRowsVal]
                refine ⟨by rwa [envSet_ne _ (by decide)],
                  ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                   by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                   by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                   by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                   by rwa [envSet_ne _ (by decide)]⟩,
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  ⟨[dfsFrameValOf w initF], by simp [envSet_self, evalExpr, h4v], by simp,
                   by simp; omega, by simp, fun j hj1 hj2 => by simp at hj2; omega⟩⟩)
              (detRun_assign_seq
                (Mid := fun e =>
                  (e 44 = .int (2 ^ Lc : ℕ) ∧ e 45 = .int (2 ^ Lin : ℕ) ∧ e 47 = gArrVal ∧
                    e 50 = WArrVal ∧ e 51 = valOfNat (w acc) ∧ e 56 = wordTableVal Q s ∧
                    e 66 = .int (m + 1 : ℕ) ∧ e 67 = gateListValOf w emitted ∧
                    StackInv (e 80) 1 [dfsFrameValOf w initF] (8 * B) ∧ e 81 = .int 1) ∧
                  (e 76 = .int sBlk ∧ ROEnv e ∧ e 79 = initRowsVal ∧ e 77 = .int colOff ∧ e 78 = .int kBlk))
                (B₁ := 3)
                (fun _ _ => by simp [evalExpr, h1c])
                (fun e ⟨h76', ⟨h44, h45, h47, h50, h51, h56, h66, h74, h75⟩, h79', h77', h67', h78', h80⟩ =>
                  ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                    by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                    by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                    by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                    by rw [envSet_ne _ (by decide)]; exact h80, by simp [envSet_self, evalExpr]⟩,
                   ⟨by rwa [envSet_ne _ (by decide)],
                    ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                     by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                     by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                     by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                     by rwa [envSet_ne _ (by decide)]⟩,
                    by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                    by rwa [envSet_ne _ (by decide)]⟩⟩)
                (detRun_seq hblk
                  (detRun_assign 77 (.add (.var 77) (.var 78))
                    (fun e => e 67 = gateListValOf w (emitted ++ DfsFrame.emit x y acc M initF) ∧
                      e 76 = .int sBlk ∧ ROEnv e ∧ e 79 = initRowsVal ∧
                      e 77 = .int colOff ∧ e 78 = .int kBlk)
                    (fun e' => OuterInv e' ∧ Vout e' < a - colOff) (4 * B + 12)
                    (fun e ⟨_, _, _, _, h77', h78'⟩ => by
                      simp only [evalExpr_cost_add, evalExpr_cost_var, evalExpr_val_var, h77', h78']
                      omega)
                    (fun e ⟨h67', h76', ⟨h44, h45, h47, h50, h51, h56, h66, h74, h75⟩, h79', h77', h78'⟩ => by
                      refine ⟨⟨by rwa [envSet_ne _ (by decide)],
                        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                         by rwa [envSet_ne _ (by decide)]⟩,
                        by rwa [envSet_ne _ (by decide)], colOff + kBlk, hkle,
                        emitted ++ DfsFrame.emit x y acc M initF,
                        by simp [envSet_self, evalExpr, h77', h78'],
                        by rwa [envSet_ne _ (by decide)], hEmNext⟩, ?_⟩
                      simp only [Vout, envSet_self, evalExpr, h77', h78']
                      have : ((colOff : ℤ) + (kBlk : ℤ)).toNat = colOff + kBlk := by omega
                      rw [this]; omega)))))))
        (fun _ h => h) (fun _ _ _ hp _ => hp) (by
          have ⟨hb2, hb3, hb4, hb5, _, _⟩ := poly_step_le B hB4
          omega)
    obtain ⟨steps, hdone, ⟨hOI', hVlt⟩, hfr, hcost⟩ := hbody env ⟨h76, hR, h79, h77, h67⟩
    dsimp only at hcost
    refine ⟨steps, hdone, ⟨hOI', ?_⟩, hfr, by dsimp only; omega⟩
    have hVe : Vout env = a - colOff := by simp [Vout, h77]
    omega
  have houterLoop : DetRun
      (.while (eLt (.var 77) (.var 74)) (seqL [
        .assign 78 (.sub (.var 74) (.var 77)),
        .ite (eLt (.var 76) (.var 78)) (.assign 78 (.var 76)) .skip,
        .assign 80 (.push .emptyArr (eArr4 (.const 0) (.var 77) (.var 78) (.var 79))),
        .assign 81 (.const 1),
        dfsBlockProg,
        .assign 77 (.add (.var 77) (.var 78))
      ]))
      OuterInv
      (fun env' => env' 67 = gateListValOf w (pref ++ Prop21.dfsLinMap x y acc M))
      (11000 * B ^ 6) := by
    refine detSpecC_weaken
      (detSpecC_while (eLt (.var 77) (.var 74)) _ OuterInv Vout a
        (10500 * B ^ 5) (6 * B + 25) (6 * B + 25)
        (fun env ⟨_, _, _, colOff, _, _, h77, _, _⟩ => by simp [Vout, h77])
        houterStep
        (fun env ⟨_, hR, _, colOff, hoff, _, h77, _, _⟩ _ => by
          have hc := (evalExpr_eLt_nat env 77 74 colOff a h77 hR.2.2.2.2.2.2.2.1).2
          have hcolB : (Val.int colOff).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
          omega)
        (fun env ⟨_, hR, _, colOff, hoff, _, h77, _, _⟩ _ => by
          have hc := (evalExpr_eLt_nat env 77 74 colOff a h77 hR.2.2.2.2.2.2.2.1).2
          have hcolB : (Val.int colOff).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
          omega))
      (fun _ h => h)
      (fun _ env' _ ⟨⟨_, hR, _, colOff, hoff, emitted, h77, h67, hEq⟩, hcond⟩ _ => by
        dsimp only
        have hc := (evalExpr_eLt_nat env' 77 74 colOff a h77 hR.2.2.2.2.2.2.2.1).1
        rw [hcond] at hc
        have hge : a ≤ colOff := by
          have : ¬ (colOff < a) := by simpa using hc.symm
          omega
        have heq : colOff = a := by omega
        rw [dfsBlocksFrom_eq_nil_of_eq sBlk hs1 y acc x M hoff heq, List.append_nil] at hEq
        rw [h67, hEq]
        congr 2
        unfold Prop21.dfsLinMap
        rw [if_neg (by omega)])
      (by
        have hmul : a * (6 * B + 25 + 10500 * B ^ 5) ≤ B * (6 * B + 25 + 10500 * B ^ 5) :=
          Nat.mul_le_mul_right _ haB
        have hexp : B * (6 * B + 25 + 10500 * B ^ 5) = 10500 * B ^ 6 + 6 * B ^ 2 + 25 * B := by ring
        have ⟨hb2, hb3, hb4, hb5, hb6, _⟩ := poly_step_le B hB4
        omega)
  -- Assemble full `emitDfsLinMapProg`
  unfold emitDfsLinMapProg seqL
  refine detRun_weaken
    (detRun_seq hlog
      (detRun_seq hmax1
        (detRun_assign_seq
          (Mid := fun e => RowsInv 0 e ∧ e 75 = .int b)
          (B₁ := 1)
          (fun _ _ => by simp [evalExpr])
          (fun e ⟨h76, ⟨h44, h45, h47, h50, h51, h56, h66, h74, h75⟩, h67⟩ =>
            ⟨⟨by rwa [envSet_ne _ (by decide)],
              ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)]⟩,
              by rwa [envSet_ne _ (by decide)], by simp [envSet_self, evalExpr, valOfList]⟩,
             by rwa [envSet_ne _ (by decide)]⟩)
          (detRun_seq hbuildRows
            (detRun_assign_seq
              (Mid := OuterInv)
              (B₁ := 2)
              (fun _ _ => by simp [evalExpr, h0c])
              (fun e ⟨⟨h76, ⟨h44, h45, h47, h50, h51, h56, h66, h74, h75⟩, h67, h79⟩, _⟩ =>
                ⟨by rwa [envSet_ne _ (by decide)],
                 ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)]⟩,
                 by rw [envSet_ne _ (by decide), h79,
                     List.take_of_length_le (by simp : (List.finRange b).length ≤ b)],
                 0, Nat.zero_le a, pref, by simp [envSet_self, evalExpr],
                 by rwa [envSet_ne _ (by decide)],
                 by rw [dfsBlocksFrom_zero]⟩)
              houterLoop)))))
    (fun e ⟨h44, h45, h47, h50, h51, h56, h66, h67, h74, h75⟩ =>
      ⟨h75, ⟨⟨h44, h45, h47, h50, h51, h56, h66, h74, h75⟩, h67⟩⟩)
    (fun _ _ _ hp _ => hp)
    (by
      have hm1' : b * (10 * b + 60) ≤ B * (10 * B + 60) := Nat.mul_le_mul hbB (by omega)
      have hm2' : b * (2 * B ^ 2 + 12 * B + 20 + 8 * b + 40) ≤
          B * (2 * B ^ 2 + 20 * B + 60) := Nat.mul_le_mul hbB (by omega)
      have he1 : B * (10 * B + 60) = 10 * B ^ 2 + 60 * B := by ring
      have he2 : B * (2 * B ^ 2 + 20 * B + 60) = 2 * B ^ 3 + 20 * B ^ 2 + 60 * B := by ring
      have ⟨hb2, hb3, hb4, hb5, hb6, _⟩ := poly_step_le B hB4
      omega)

/-! ### `emitCtrlXorProg`, `emitLegalWordApplyProg`, and `evalExtCorrProg` -/

/-- Builds `gateListValOf w (extReadFwd ... ++ ctrlXor ... ++ extReadFwd.reverse)` into register
`97`, reading `44 = 2^Lc`, `49 = ecArr`, `50 = WArr`, `52 = cArr`, `53 = c0W`, `66 = m + 1`,
`67 = rFwd`. Modifies only `93, 94, 97, 98, 99`. -/
def emitCtrlXorProg : DetProg :=
  seqL [
    .assign 97 (.var 67),
    forRangeProg 93 44 (
      forRangeProg 94 66 (seqL [
        .ite (.eq (.var 94) (.const 0))
          (.assign 98 (.var 53))
          (.assign 98 (.get (.var 52) (.sub (.var 94) (.const 1)))),
        .assign 97 (.push (.var 97) (eArr4 (.const 9)
          (.get (.var 49) (.var 93))
          (.get (.var 50) (.add (.mul (.var 93) (.var 66)) (.var 94)))
          (.var 98)))
      ])
    ),
    appendRevProg 67 97 99
  ]

lemma emitCtrlXorProg_mods : emitCtrlXorProg.mods ⊆ {93, 94, 97, 98, 99} := by
  intro r hr
  simp only [emitCtrlXorProg, seqL, forRangeProg, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty, or_false] at hr ⊢
  rcases hr with rfl | h | h
  · omega
  · rcases h with rfl | h | rfl
    · omega
    · rcases h with rfl | ((rfl | rfl) | rfl) | rfl <;> omega
    · omega
  · have := appendRevProg_mods 67 97 99 h
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega

lemma emitCtrlXorProg_spec {ι : Type*} (w : ι → ℕ) {Lc m : ℕ}
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin (m + 1) → ι)
    (c : Fin m → ι) (c₀ : ι) (fwd : List (Gate ι))
    (B : ℕ) (hB4 : 4 ≤ B)
    (hEcB : (valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id).bitLen ≤ B)
    (hWArrB : (valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id).bitLen ≤ B)
    (hCArrB : (valOfFinVec (fun k => valOfNat (w (c k))) id).bitLen ≤ B)
    (hc0B : (valOfNat (w c₀)).bitLen ≤ B + 1)
    (hbB : 2 ^ Lc * (m + 1) ≤ B) (hm1 : m + 1 ≤ B)
    (hfwdLen : fwd.length ≤ 6 * B ^ 2)
    (hfwdGate : ∀ gt ∈ fwd, (gateValOf w gt).bitLen ≤ 3 * B + 14) :
    DetRun emitCtrlXorProg
      (fun env =>
        env 44 = .int (2 ^ Lc : ℕ) ∧
        env 49 = valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id ∧
        env 50 = valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id ∧
        env 52 = valOfFinVec (fun k => valOfNat (w (c k))) id ∧
        env 53 = valOfNat (w c₀) ∧ env 66 = .int (m + 1 : ℕ) ∧
        env 67 = gateListValOf w fwd)
      (fun env' => env' 97 = gateListValOf w (fwd ++
        Prop21.ctrlXor ec W (Prop21.wordDst c c₀) ++ fwd.reverse))
      (5000 * B ^ 5) := by
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h0b : (Val.int 0).bitLen = 2 := by decide
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have h9c : ((9 : ℤ).natAbs.size + 2) = 6 := by decide
  have h9b : (Val.int 9).bitLen = 6 := by decide
  set ecVal := valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id
  set WArrVal := valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id
  set cArrVal := valOfFinVec (fun k => valOfNat (w (c k))) id
  have hpowLc_le : 2 ^ Lc ≤ B := by
    have := Nat.mul_le_mul_left (2 ^ Lc) (show 1 ≤ m + 1 by omega); omega
  have hm1B : (Val.int (m + 1 : ℕ)).bitLen ≤ B + 2 := bitLen_int_nat_le hm1
  have hecWireB : ∀ idx : Fin (2 ^ Lc), (valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))).bitLen ≤ B + 1 := by
    intro idx
    have := Val.bitLen_getD_le
      ((List.ofFn (id : Fin (2 ^ Lc) → Fin (2 ^ Lc))).map
        fun j => valOfNat (w (ec (Prop21.bitsEquivFin Lc j)))) idx.1
    rw [valOfFinVec_getD _ _ idx.1 idx.2] at this
    exact le_trans this (Nat.add_le_add_right hEcB 1)
  have hWwireB : ∀ idx : Fin (2 ^ Lc * (m + 1)), (valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))).bitLen ≤ B + 1 := by
    intro idx
    have := Val.bitLen_getD_le
      ((List.ofFn (id : Fin (2 ^ Lc * (m + 1)) → Fin (2 ^ Lc * (m + 1)))).map
        fun j => valOfNat (w (W (Prop21.eOut Lc (m + 1) j)))) idx.1
    rw [valOfFinVec_getD _ _ idx.1 idx.2] at this
    exact le_trans this (Nat.add_le_add_right hWArrB 1)
  have hcWireB : ∀ k : Fin m, (valOfNat (w (c k))).bitLen ≤ B + 1 := by
    intro k
    have := Val.bitLen_getD_le
      ((List.ofFn (id : Fin m → Fin m)).map fun j => valOfNat (w (c j))) k.1
    rw [valOfFinVec_getD _ _ k.1 k.2] at this
    exact le_trans this (Nat.add_le_add_right hCArrB 1)
  have hdstWireB : ∀ k : Fin (m + 1), (valOfNat (w (Prop21.wordDst c c₀ k))).bitLen ≤ B + 1 := by
    intro k
    refine Fin.cases ?_ (fun k' => ?_) k
    · simpa [Prop21.wordDst] using hc0B
    · simpa [Prop21.wordDst] using hcWireB k'
  set ctrlRow : Fin (2 ^ Lc) → ℕ → List (Gate ι) := fun ic kCnt =>
    ((List.finRange (m + 1)).take kCnt).map fun k =>
      Gate.toffoli (ec (Prop21.bitsEquivFin Lc ic)) (W (Prop21.bitsEquivFin Lc ic, k)) (Prop21.wordDst c c₀ k)
  set ctrlPref : ℕ → List (Gate ι) := fun icCnt =>
    ((List.finRange (2 ^ Lc)).take icCnt).flatMap fun ic => ctrlRow ic (m + 1)
  have hctrlPref_full : ctrlPref (2 ^ Lc) = Prop21.ctrlXor ec W (Prop21.wordDst c c₀) := by
    simp only [ctrlPref, ctrlRow, List.take_of_length_le (by simp : (List.finRange (2 ^ Lc)).length ≤ 2 ^ Lc),
      List.take_of_length_le (by simp : (List.finRange (m + 1)).length ≤ m + 1),
      Prop21.ctrlXor, Prop21.ctrlXorTriples, allBits_eq_ofFn_bitsEquivFin, List.ofFn_eq_map,
      List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, Circ.tofOf]
  have hctrlGateB : ∀ gt ∈ Prop21.ctrlXor ec W (Prop21.wordDst c c₀), (gateValOf w gt).bitLen ≤ 3 * B + 14 := by
    intro gt hgt
    rw [← hctrlPref_full] at hgt
    simp only [ctrlPref, ctrlRow, List.mem_flatMap, List.mem_map] at hgt
    rcases hgt with ⟨ic, _, k, _, rfl⟩
    have h1 := hecWireB ic
    have h2 : (valOfNat (w (W (Prop21.bitsEquivFin Lc ic, k)))).bitLen ≤ B + 1 := by
      have hidx : ic.1 * (m + 1) + k.1 < 2 ^ Lc * (m + 1) := by
        have := Nat.mul_le_mul_right (m + 1) (show ic.1 + 1 ≤ 2 ^ Lc by omega)
        rw [Nat.add_mul, one_mul] at this; have := k.2; omega
      have heq : Prop21.eOut Lc (m + 1) ⟨ic.1 * (m + 1) + k.1, hidx⟩ = (Prop21.bitsEquivFin Lc ic, k) := by
        rw [eOut_eq_div_mod Lc (m + 1) (by omega)]
        refine Prod.ext (congrArg (Prop21.bitsEquivFin Lc) (Fin.ext ?_)) (Fin.ext ?_)
        · dsimp only; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt k.2, add_zero]
        · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.2]
      simpa [heq] using hWwireB ⟨ic.1 * (m + 1) + k.1, hidx⟩
    have h3 := hdstWireB k
    simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, h9b]; omega
  have hgsB : ∀ (gs : List (Gate ι)), gs.length ≤ 7 * B ^ 2 →
      (∀ gt ∈ gs, (gateValOf w gt).bitLen ≤ 3 * B + 14) →
      (gateListValOf w gs).bitLen ≤ 55 * B ^ 3 := by
    intro gs hlen hmem
    have h1 := bitLen_valOfList_le (enc := gateValOf w) (xs := gs) (B := 3 * B + 14) hmem
    have hmul : gs.length * (1 + (3 * B + 14)) ≤ (7 * B ^ 2) * (15 + 3 * B) :=
      Nat.mul_le_mul hlen (by omega)
    have hexp : (7 * B ^ 2) * (15 + 3 * B) = 21 * B ^ 3 + 105 * B ^ 2 := by ring
    have ⟨_, hb3, _, _, _, _⟩ := poly_step_le B hB4
    unfold gateListValOf; omega
  set ROEnv : (ℕ → Val) → Prop := fun e =>
    e 49 = ecVal ∧ e 50 = WArrVal ∧ e 52 = cArrVal ∧ e 53 = valOfNat (w c₀) ∧
    e 66 = .int (m + 1 : ℕ) ∧ e 67 = gateListValOf w fwd
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun ic env =>
    ROEnv env ∧ env 97 = gateListValOf w (fwd ++ ctrlPref ic)
  have houter : DetRun
      (forRangeProg 93 44 (
        forRangeProg 94 66 (seqL [
          .ite (.eq (.var 94) (.const 0))
            (.assign 98 (.var 53))
            (.assign 98 (.get (.var 52) (.sub (.var 94) (.const 1)))),
          .assign 97 (.push (.var 97) (eArr4 (.const 9)
            (.get (.var 49) (.var 93))
            (.get (.var 50) (.add (.mul (.var 93) (.var 66)) (.var 94)))
            (.var 98)))
        ])))
      (fun e => OuterInv 0 e ∧ e 44 = .int (2 ^ Lc : ℕ))
      (fun e => OuterInv (2 ^ Lc) e ∧ e 44 = .int (2 ^ Lc : ℕ))
      (2 ^ Lc * (200 * B ^ 4 + 8 * 2 ^ Lc + 40) + 6 * 2 ^ Lc + 35) := by
    refine detRun_forRange (by decide)
      (by simp [seqL, forRangeProg, Stmt.mods])
      (by simp [seqL, forRangeProg, Stmt.mods])
      (2 ^ Lc) OuterInv (200 * B ^ 4)
      (fun ic env v ⟨⟨h49, h50, h52, h53, h66, h67⟩, h97⟩ =>
        ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
          by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
          by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩,
         by rwa [envSet_ne _ (by decide)]⟩)
      (fun ic hic => ?_)
    set fic : Fin (2 ^ Lc) := ⟨ic, hic⟩
    have hicB : (Val.int ic).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
    set InnerInv : ℕ → (ℕ → Val) → Prop := fun k env =>
      ROEnv env ∧ env 93 = .int ic ∧
      env 97 = gateListValOf w (fwd ++ ctrlPref ic ++ ctrlRow fic k)
    have hinner : DetRun
        (forRangeProg 94 66 (seqL [
          .ite (.eq (.var 94) (.const 0))
            (.assign 98 (.var 53))
            (.assign 98 (.get (.var 52) (.sub (.var 94) (.const 1)))),
          .assign 97 (.push (.var 97) (eArr4 (.const 9)
            (.get (.var 49) (.var 93))
            (.get (.var 50) (.add (.mul (.var 93) (.var 66)) (.var 94)))
            (.var 98)))
        ]))
        (fun e => InnerInv 0 e ∧ e 66 = .int (m + 1 : ℕ))
        (fun e => InnerInv (m + 1) e ∧ e 66 = .int (m + 1 : ℕ))
        ((m + 1) * (150 * B ^ 3 + 8 * (m + 1) + 40) + 6 * (m + 1) + 35) := by
      refine detRun_forRange (by decide)
        (by simp [seqL, Stmt.mods]) (by simp [seqL, Stmt.mods])
        (m + 1) InnerInv (150 * B ^ 3)
        (fun k env v ⟨⟨h49, h50, h52, h53, h66, h67⟩, h93, h97⟩ =>
          ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩,
           by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩)
        (fun k hk => ?_)
      set fk : Fin (m + 1) := ⟨k, hk⟩
      have hkB : (Val.int k).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
      have hidx_lt : ic * (m + 1) + k < 2 ^ Lc * (m + 1) := by
        have := Nat.mul_le_mul_right (m + 1) (show ic + 1 ≤ 2 ^ Lc by omega)
        rw [Nat.add_mul, one_mul] at this; omega
      have heOutEq : Prop21.eOut Lc (m + 1) ⟨ic * (m + 1) + k, hidx_lt⟩ =
          (Prop21.bitsEquivFin Lc fic, fk) := by
        rw [eOut_eq_div_mod Lc (m + 1) (by omega)]
        refine Prod.ext (congrArg (Prop21.bitsEquivFin Lc) (Fin.ext ?_)) (Fin.ext ?_)
        · dsimp only [fic]; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero]
        · simp [fk, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]
      set gTof := Gate.toffoli (ec (Prop21.bitsEquivFin Lc fic))
        (W (Prop21.bitsEquivFin Lc fic, fk)) (Prop21.wordDst c c₀ fk)
      have hgTofB : (gateValOf w gTof).bitLen ≤ 3 * B + 14 := by
        have h1 := hecWireB fic
        have h2 : (valOfNat (w (W (Prop21.bitsEquivFin Lc fic, fk)))).bitLen ≤ B + 1 := by
          simpa [heOutEq] using hWwireB ⟨ic * (m + 1) + k, hidx_lt⟩
        have h3 := hdstWireB fk
        simp only [gTof, gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, h9b]; omega
      set curList := fwd ++ ctrlPref ic ++ ctrlRow fic k
      have hcurB : (gateListValOf w curList).bitLen ≤ 55 * B ^ 3 := by
        apply hgsB curList
        · have hl1 : (ctrlPref ic).length ≤ ic * (m + 1) := by
            have : ∀ l : List (Fin (2 ^ Lc)),
                (l.flatMap fun x => ctrlRow x (m + 1)).length = l.length * (m + 1) := by
              intro l; induction l with
              | nil => simp
              | cons x xs ih => simp [ctrlRow, ih]; ring
            dsimp only [ctrlPref]
            rw [this]; simp
          have hl2 : (ctrlRow fic k).length ≤ m + 1 := by simp [ctrlRow]
          have hmul : ic * (m + 1) + (m + 1) ≤ 2 ^ Lc * (m + 1) := by
            have := Nat.mul_le_mul_right (m + 1) (show ic + 1 ≤ 2 ^ Lc by omega)
            rw [Nat.add_mul, one_mul] at this; omega
          simp only [curList, List.length_append]
          have ⟨hb2, _, _, _, _, _⟩ := poly_step_le B hB4
          omega
        · intro gt hgt
          simp only [curList, List.mem_append] at hgt
          rcases hgt with (hgt | hgt) | hgt
          · exact hfwdGate gt hgt
          · apply hctrlGateB; rw [← hctrlPref_full]
            simp only [ctrlPref, List.mem_flatMap,
              List.take_of_length_le (by simp : (List.finRange (2 ^ Lc)).length ≤ 2 ^ Lc)] at hgt ⊢
            rcases hgt with ⟨x, _, hm⟩
            exact ⟨x, List.mem_finRange x, hm⟩
          · apply hctrlGateB; rw [← hctrlPref_full]
            simp only [ctrlPref, List.mem_flatMap,
              List.take_of_length_le (by simp : (List.finRange (2 ^ Lc)).length ≤ 2 ^ Lc)]
            refine ⟨fic, List.mem_finRange fic, ?_⟩
            simp only [ctrlRow, List.mem_map,
              List.take_of_length_le (by simp : (List.finRange (m + 1)).length ≤ m + 1)] at hgt ⊢
            rcases hgt with ⟨kk, _, rfl⟩
            exact ⟨kk, List.mem_finRange kk, rfl⟩
      have hiteDst : DetRun
          (.ite (.eq (.var 94) (.const 0))
            (.assign 98 (.var 53))
            (.assign 98 (.get (.var 52) (.sub (.var 94) (.const 1)))))
          (fun e => InnerInv k e ∧ e 94 = .int k ∧ e 66 = .int (m + 1 : ℕ))
          (fun e => InnerInv k e ∧ e 94 = .int k ∧ e 98 = valOfNat (w (Prop21.wordDst c c₀ fk)))
          (10 * B + 40) := by
        refine detRun_weaken (detRun_ite
          (Cg := 2 * B + 12) (Bt := B + 1) (Bf := 6 * B + 20)
          (fun e ⟨_, h94, _⟩ => by simp only [evalExpr, h94, h0c, h0b]; omega)
          (detRun_assign 98 (.var 53)
            (fun e => (InnerInv k e ∧ e 94 = .int k ∧ e 66 = .int (m + 1 : ℕ)) ∧
              (evalExpr e (.eq (.var 94) (.const 0))).1.toBool = true)
            (fun e => InnerInv k e ∧ e 94 = .int k ∧ e 98 = valOfNat (w (Prop21.wordDst c c₀ fk))) (B + 1)
            (fun e ⟨⟨⟨⟨_, _, _, h53, _, _⟩, _, _⟩, _, _⟩, _⟩ => by
              simp only [evalExpr_cost_var, h53]; exact hc0B)
            (fun e ⟨⟨⟨⟨h49, h50, h52, h53, h66, h67⟩, h93, h97⟩, h94, _⟩, hcond⟩ => by
              have hk0 : k = 0 := by
                simp only [evalExpr, h94] at hcond
                split_ifs at hcond with heq
                · injection heq with hi; omega
                · simp at hcond
              have hfk0 : fk = 0 := Fin.ext hk0
              refine ⟨⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩,
                by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩,
                by rwa [envSet_ne _ (by decide)],
                by simp [envSet_self, evalExpr, h53, hfk0, Prop21.wordDst]⟩))
          (detRun_assign 98 (.get (.var 52) (.sub (.var 94) (.const 1)))
            (fun e => (InnerInv k e ∧ e 94 = .int k ∧ e 66 = .int (m + 1 : ℕ)) ∧
              (evalExpr e (.eq (.var 94) (.const 0))).1.toBool = false)
            (fun e => InnerInv k e ∧ e 94 = .int k ∧ e 98 = valOfNat (w (Prop21.wordDst c c₀ fk))) (6 * B + 20)
            (fun e ⟨⟨⟨⟨_, _, h52, _, _, _⟩, _, _⟩, h94, _⟩, hcond⟩ => by
              have hkpos : 1 ≤ k := by
                by_contra hlt; have hk0 : k = 0 := by omega
                simp [evalExpr, h94, hk0] at hcond
              have hv : (evalExpr e (.sub (.var 94) (.const 1))).1 = .int ((k - 1 : ℕ) : ℤ) := by
                simp only [evalExpr, h94]; congr 1; omega
              have hkm1B : (Val.int (k - 1 : ℕ)).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
              simp only [evalExpr_cost_get, evalExpr_cost_sub, evalExpr_cost_var,
                evalExpr_cost_const, evalExpr_val_var, evalExpr_val_const, h52, h94, h1c, h1b, hv]
              omega)
            (fun e ⟨⟨⟨⟨h49, h50, h52, h53, h66, h67⟩, h93, h97⟩, h94, _⟩, hcond⟩ => by
              have hkpos : 1 ≤ k := by
                by_contra hlt; have hk0 : k = 0 := by omega
                simp [evalExpr, h94, hk0] at hcond
              have hsub : ((k : ℤ) - 1).toNat = k - 1 := by omega
              have hkm1 : k - 1 < m := by omega
              have hfk : fk = (⟨k - 1, hkm1⟩ : Fin m).succ := Fin.ext (by simp [fk]; omega)
              refine ⟨⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩,
                by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩,
                by rwa [envSet_ne _ (by decide)], ?_⟩
              simp only [envSet_self, evalExpr, h52, h94, cArrVal, valOfFinVec, valOfList, hsub]
              rw [valOfFinVec_getD _ _ (k - 1) hkm1, hfk]
              rfl)))
          (fun _ h => h) (fun _ _ _ hp _ => hp) (by omega)
      refine detRun_weaken
        (detRun_seq hiteDst
          (detRun_assign 97 (.push (.var 97) (eArr4 (.const 9)
              (.get (.var 49) (.var 93))
              (.get (.var 50) (.add (.mul (.var 93) (.var 66)) (.var 94)))
              (.var 98)))
            (fun e => InnerInv k e ∧ e 94 = .int k ∧ e 98 = valOfNat (w (Prop21.wordDst c c₀ fk)))
            (InnerInv (k + 1)) (120 * B ^ 3)
            (fun e ⟨⟨⟨h49, h50, _, _, h66, _⟩, h93, h97⟩, h94, h98⟩ => by
              change e 97 = gateListValOf w curList at h97
              have h4 := evalExpr_eArr4 e (.const 9) (.get (.var 49) (.var 93))
                (.get (.var 50) (.add (.mul (.var 93) (.var 66)) (.var 94))) (.var 98)
              have hvEc : (evalExpr e (.get (.var 49) (.var 93))).1 =
                  valOfNat (w (ec (Prop21.bitsEquivFin Lc fic))) := by
                simp only [evalExpr, h49, h93, ecVal, valOfFinVec, valOfList, Int.toNat_natCast]
                rw [valOfFinVec_getD _ _ ic hic]; rfl
              have hvMul : (evalExpr e (.mul (.var 93) (.var 66))).1 = .int ((ic * (m + 1) : ℕ) : ℤ) := by
                simp [evalExpr, h93, h66]
              have hvAdd : (evalExpr e (.add (.mul (.var 93) (.var 66)) (.var 94))).1 =
                  .int ((ic * (m + 1) + k : ℕ) : ℤ) := by
                simp [evalExpr, h93, h66, h94]
              have hvW : (evalExpr e (.get (.var 50) (.add (.mul (.var 93) (.var 66)) (.var 94)))).1 =
                  valOfNat (w (W (Prop21.bitsEquivFin Lc fic, fk))) := by
                rw [evalExpr_val_get, evalExpr_val_var, h50, hvAdd]
                simp only [WArrVal, valOfFinVec, valOfList, Int.toNat_natCast]
                rw [valOfFinVec_getD _ _ (ic * (m + 1) + k) hidx_lt]
                simpa [id] using congrArg (fun p => valOfNat (w (W p))) heOutEq
              have h4v : (evalExpr e (eArr4 (.const 9) (.get (.var 49) (.var 93))
                  (.get (.var 50) (.add (.mul (.var 93) (.var 66)) (.var 94))) (.var 98))).1 =
                  gateValOf w gTof := by
                rw [h4.1, hvEc, hvW]; simp [evalExpr, h98, gTof, gateValOf]
              have h1w := hecWireB fic
              have h2w : (valOfNat (w (W (Prop21.bitsEquivFin Lc fic, fk)))).bitLen ≤ B + 1 := by
                simpa [heOutEq] using hWwireB ⟨ic * (m + 1) + k, hidx_lt⟩
              have h3w := hdstWireB fk
              have hmulB : (Val.int ((ic * (m + 1) : ℕ) : ℤ)).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
              have haddB : (Val.int ((ic * (m + 1) + k : ℕ) : ℤ)).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
              have hprod : (Val.int ic).bitLen * (Val.int (m + 1 : ℕ)).bitLen ≤ (B + 2) * (B + 2) :=
                Nat.mul_le_mul hicB hm1B
              simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h97, h4v]
              simp only [evalExpr_cost_const, evalExpr_cost_get, evalExpr_cost_add,
                evalExpr_cost_mul, evalExpr_cost_var, evalExpr_val_const, evalExpr_val_var,
                h49, h50, h66, h93, h94, h98, h9c, h9b, hvEc, hvMul, hvAdd, hvW] at h4
              have hsq : (B + 2) * (B + 2) = B ^ 2 + 4 * B + 4 := by ring
              have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
              omega)
            (fun e ⟨⟨⟨h49, h50, h52, h53, h66, h67⟩, h93, h97⟩, h94, h98⟩ => by
              change e 97 = gateListValOf w curList at h97
              have h4 := evalExpr_eArr4 e (.const 9) (.get (.var 49) (.var 93))
                (.get (.var 50) (.add (.mul (.var 93) (.var 66)) (.var 94))) (.var 98)
              have hvEc : (evalExpr e (.get (.var 49) (.var 93))).1 =
                  valOfNat (w (ec (Prop21.bitsEquivFin Lc fic))) := by
                simp only [evalExpr, h49, h93, ecVal, valOfFinVec, valOfList, Int.toNat_natCast]
                rw [valOfFinVec_getD _ _ ic hic]; rfl
              have hvAdd : (evalExpr e (.add (.mul (.var 93) (.var 66)) (.var 94))).1 =
                  .int ((ic * (m + 1) + k : ℕ) : ℤ) := by
                simp [evalExpr, h93, h66, h94]
              have hvW : (evalExpr e (.get (.var 50) (.add (.mul (.var 93) (.var 66)) (.var 94)))).1 =
                  valOfNat (w (W (Prop21.bitsEquivFin Lc fic, fk))) := by
                rw [evalExpr_val_get, evalExpr_val_var, h50, hvAdd]
                simp only [WArrVal, valOfFinVec, valOfList, Int.toNat_natCast]
                rw [valOfFinVec_getD _ _ (ic * (m + 1) + k) hidx_lt]
                simpa [id] using congrArg (fun p => valOfNat (w (W p))) heOutEq
              have h4v : (evalExpr e (eArr4 (.const 9) (.get (.var 49) (.var 93))
                  (.get (.var 50) (.add (.mul (.var 93) (.var 66)) (.var 94))) (.var 98))).1 =
                  gateValOf w gTof := by
                rw [h4.1, hvEc, hvW]; simp [evalExpr, h98, gTof, gateValOf]
              refine ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩,
                by rwa [envSet_ne _ (by decide)], ?_⟩
              simp only [envSet_self, evalExpr, h97, gateListValOf, valOfList, h4v]
              rw [gateListValOf_append_singleton]
              congr 1
              have htake : (List.finRange (m + 1)).take (k + 1) =
                  (List.finRange (m + 1)).take k ++ [fk] := by
                rw [List.take_succ_eq_append_getElem (by simp [hk])]; simp [fk]
              simp only [curList, ctrlRow, htake, List.map_append, List.map_singleton,
                List.append_assoc, gTof])))
        (fun _ h => h) (fun _ _ _ hp _ => hp) (by
          have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
          omega)
    refine detRun_weaken hinner
      (fun e ⟨⟨hR, h97⟩, h93, _⟩ => ⟨⟨hR, h93, by simpa [ctrlRow] using h97⟩, hR.2.2.2.2.1⟩)
      (fun _ env' _ ⟨⟨hR, _, h97⟩, _⟩ _ => by
        refine ⟨hR, ?_⟩
        rw [h97]; congr 1
        have htake : (List.finRange (2 ^ Lc)).take (ic + 1) =
            (List.finRange (2 ^ Lc)).take ic ++ [fic] := by
          rw [List.take_succ_eq_append_getElem (by simp [hic])]; simp [fic]
        simp only [ctrlPref, htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.append_assoc])
      (by
        have hmul : (m + 1) * (150 * B ^ 3 + 8 * (m + 1) + 40) ≤
            B * (150 * B ^ 3 + 8 * B + 40) := Nat.mul_le_mul hm1 (by omega)
        have hexp : B * (150 * B ^ 3 + 8 * B + 40) = 150 * B ^ 4 + 8 * B ^ 2 + 40 * B := by ring
        have ⟨hb2, hb3, hb4, _, _, _⟩ := poly_step_le B hB4
        omega)
  have hfwdB : (gateListValOf w fwd).bitLen ≤ 55 * B ^ 3 :=
    hgsB fwd (by omega) hfwdGate
  have hmidList : (fwd ++ Prop21.ctrlXor ec W (Prop21.wordDst c c₀)).length ≤ 7 * B ^ 2 := by
    have hl : (Prop21.ctrlXor ec W (Prop21.wordDst c c₀)).length = 2 ^ Lc * (m + 1) := by
      rw [← hctrlPref_full]; dsimp only [ctrlPref]
      have : ∀ l : List (Fin (2 ^ Lc)),
          (l.flatMap fun x => ctrlRow x (m + 1)).length = l.length * (m + 1) := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih => simp [ctrlRow, ih]; ring
      rw [this]; simp
    simp only [List.length_append, hl]
    have ⟨hb2, _, _, _, _, _⟩ := poly_step_le B hB4
    omega
  have hmidB : (gateListValOf w (fwd ++ Prop21.ctrlXor ec W (Prop21.wordDst c c₀))).bitLen ≤ 55 * B ^ 3 := by
    apply hgsB _ hmidList
    intro gt hgt
    rcases List.mem_append.mp hgt with hgt | hgt
    · exact hfwdGate gt hgt
    · exact hctrlGateB gt hgt
  have hrev := appendRevProg_spec (rSrc := 67) (rDst := 97) (rI := 99)
    (by decide) (by decide) (by decide)
    (fwd.map (gateValOf w)) ((fwd ++ Prop21.ctrlXor ec W (Prop21.wordDst c c₀)).map (gateValOf w))
  -- Assemble full `emitCtrlXorProg`
  unfold emitCtrlXorProg seqL
  refine detRun_weaken
    (detRun_assign_seq
      (Mid := fun e => OuterInv 0 e ∧ e 44 = .int (2 ^ Lc : ℕ))
      (B₁ := 55 * B ^ 3)
      (fun e ⟨_, _, _, _, _, _, h67⟩ => by simp only [evalExpr_cost_var, h67]; exact hfwdB)
      (fun e ⟨h44, h49, h50, h52, h53, h66, h67⟩ =>
        ⟨⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
           by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
           by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩,
          by simp [envSet_self, evalExpr, h67, ctrlPref]⟩, by rwa [envSet_ne _ (by decide)]⟩)
      (detRun_seq houter
        (detRun_weaken hrev
          (fun e ⟨⟨hR, h97⟩, _⟩ => by
            rw [hctrlPref_full] at h97
            exact ⟨hR.2.2.2.2.2, h97⟩)
          (fun _ env' _ h97 _ => by
            simpa [gateListValOf, valOfList, List.map_append, List.map_reverse] using h97)
          le_rfl)))
    (fun _ h => h) (fun _ _ _ hp _ => hp) (by
      have hmul1 : 2 ^ Lc * (200 * B ^ 4 + 8 * 2 ^ Lc + 40) ≤ B * (200 * B ^ 4 + 8 * B + 40) :=
        Nat.mul_le_mul hpowLc_le (by omega)
      have hlenMap : (fwd.map (gateValOf w)).length ≤ 6 * B ^ 2 := by simpa using hfwdLen
      have hmul2 : (fwd.map (gateValOf w)).length *
          (6 * (Val.arr (fwd.map (gateValOf w))).bitLen +
            4 * (Val.arr ((fwd ++ Prop21.ctrlXor ec W (Prop21.wordDst c c₀)).map (gateValOf w))).bitLen +
            6 * (fwd.map (gateValOf w)).length + 30) ≤
          (6 * B ^ 2) * (6 * (55 * B ^ 3) + 4 * (55 * B ^ 3) + 6 * (6 * B ^ 2) + 30) :=
        Nat.mul_le_mul hlenMap (by
          have h1 : (Val.arr (fwd.map (gateValOf w))).bitLen = (gateListValOf w fwd).bitLen := rfl
          have h2 : (Val.arr ((fwd ++ Prop21.ctrlXor ec W (Prop21.wordDst c c₀)).map (gateValOf w))).bitLen =
              (gateListValOf w (fwd ++ Prop21.ctrlXor ec W (Prop21.wordDst c c₀))).bitLen := rfl
          rw [h1, h2]; omega)
      have hfwdB' : (Val.arr (fwd.map (gateValOf w))).bitLen ≤ 55 * B ^ 3 := hfwdB
      have he1 : B * (200 * B ^ 4 + 8 * B + 40) = 200 * B ^ 5 + 8 * B ^ 2 + 40 * B := by ring
      have he2 : (6 * B ^ 2) * (6 * (55 * B ^ 3) + 4 * (55 * B ^ 3) + 6 * (6 * B ^ 2) + 30) =
          3300 * B ^ 5 + 216 * B ^ 4 + 180 * B ^ 2 := by ring
      have ⟨hb2, hb3, hb4, hb5, _, _⟩ := poly_step_le B hB4
      omega)

/-- Builds `gateListValOf w (ld ++ legalList (wordApply c c₀ o) ++ ld.reverse)` into register
`14`, reading `9 = m`, `52 = cArr`, `53 = c0W`, `54 = oArr`, `97 = ld`. Modifies `14, 94, 95, 98, 99`. -/
def emitLegalWordApplyProg : DetProg :=
  seqL [
    .assign 14 (.var 97),
    forRangeProg 94 9 (seqL [
      .assign 98 (.get (.var 52) (.var 94)),
      .assign 95 (.get (.var 54) (.var 94)),
      .ite (.eq (.var 98) (.var 95))
        (.assign 14 (.push (.var 14) (eArr2 (.const 2) (.var 98))))
        (seqL [
          .assign 14 (.push (.var 14) (eArr2 (.const 0) (.var 95))),
          .assign 14 (.push (.var 14) (eArr3 (.const 5) (.var 98) (.var 95))),
          .assign 14 (.push (.var 14) (eArr2 (.const 0) (.var 95)))
        ])
    ]),
    .assign 14 (.push (.var 14) (eArr2 (.const 2) (.var 53))),
    appendRevProg 97 14 99
  ]

lemma emitLegalWordApplyProg_mods : emitLegalWordApplyProg.mods ⊆ {14, 94, 95, 98, 99} := by
  intro r hr
  simp only [emitLegalWordApplyProg, seqL, forRangeProg, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty, or_false] at hr ⊢
  rcases hr with rfl | h | rfl | h
  · omega
  · rcases h with rfl | h | rfl
    · omega
    · rcases h with rfl | rfl | (rfl | (rfl | rfl | rfl)) <;> omega
    · omega
  · omega
  · have := appendRevProg_mods 97 14 99 h
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega

lemma emitLegalWordApplyProg_spec {ι : Type*} [DecidableEq ι] (w : ι → ℕ)
    (hw : Function.Injective w) {m : ℕ} (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι)
    (ld : List (Gate ι)) (B : ℕ) (hB4 : 4 ≤ B)
    (hm1 : m + 1 ≤ B)
    (hCArrB : (valOfFinVec (fun k => valOfNat (w (c k))) id).bitLen ≤ B)
    (hc0B : (valOfNat (w c₀)).bitLen ≤ B + 1)
    (hOArrB : (valOfFinVec (fun k => valOfNat (w (o k))) id).bitLen ≤ B)
    (hldLen : ld.length ≤ 13 * B ^ 2)
    (hldGate : ∀ gt ∈ ld, (gateValOf w gt).bitLen ≤ 3 * B + 14) :
    DetRun emitLegalWordApplyProg
      (fun env =>
        env 9 = .int m ∧
        env 52 = valOfFinVec (fun k => valOfNat (w (c k))) id ∧
        env 53 = valOfNat (w c₀) ∧
        env 54 = valOfFinVec (fun k => valOfNat (w (o k))) id ∧
        env 97 = gateListValOf w ld)
      (fun env' => env' 14 = gateListValOf w (ld ++ Prop21.legalList (Circ.wordApply c c₀ o) ++ ld.reverse))
      (20000 * B ^ 5) := by
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h0b : (Val.int 0).bitLen = 2 := by decide
  have h2c : ((2 : ℤ).natAbs.size + 2) = 4 := by decide
  have h2b : (Val.int 2).bitLen = 4 := by decide
  have h5c : ((5 : ℤ).natAbs.size + 2) = 5 := by decide
  have h5b : (Val.int 5).bitLen = 5 := by decide
  set cArrVal := valOfFinVec (fun k => valOfNat (w (c k))) id
  set oArrVal := valOfFinVec (fun k => valOfNat (w (o k))) id
  have hm_le : m ≤ B := by omega
  have hcWireB : ∀ k : Fin m, (valOfNat (w (c k))).bitLen ≤ B + 1 := by
    intro k
    have := Val.bitLen_getD_le
      ((List.ofFn (id : Fin m → Fin m)).map fun j => valOfNat (w (c j))) k.1
    rw [valOfFinVec_getD _ _ k.1 k.2] at this
    exact le_trans this (Nat.add_le_add_right hCArrB 1)
  have hoWireB : ∀ k : Fin m, (valOfNat (w (o k))).bitLen ≤ B + 1 := by
    intro k
    have := Val.bitLen_getD_le
      ((List.ofFn (id : Fin m → Fin m)).map fun j => valOfNat (w (o j))) k.1
    rw [valOfFinVec_getD _ _ k.1 k.2] at this
    exact le_trans this (Nat.add_le_add_right hOArrB 1)
  set legalStep : Fin m → List (Gate ι) := fun k =>
    if c k = o k then [Gate.z (c k)] else [Gate.h (o k), Gate.cnot (c k) (o k), Gate.h (o k)]
  set legalPref : ℕ → List (Gate ι) := fun i =>
    ((List.finRange m).take i).flatMap legalStep
  have hgsB : ∀ (gs : List (Gate ι)), gs.length ≤ 14 * B ^ 2 →
      (∀ gt ∈ gs, (gateValOf w gt).bitLen ≤ 3 * B + 14) →
      (gateListValOf w gs).bitLen ≤ 110 * B ^ 3 := by
    intro gs hlen hmem
    have h1 := bitLen_valOfList_le (enc := gateValOf w) (xs := gs) (B := 3 * B + 14) hmem
    have hmul : gs.length * (1 + (3 * B + 14)) ≤ (14 * B ^ 2) * (15 + 3 * B) :=
      Nat.mul_le_mul hlen (by omega)
    have hexp : (14 * B ^ 2) * (15 + 3 * B) = 42 * B ^ 3 + 210 * B ^ 2 := by ring
    have ⟨_, hb3, _, _, _, _⟩ := poly_step_le B hB4
    unfold gateListValOf; omega
  have hlegalPref_len : ∀ i, (legalPref i).length ≤ 3 * m := by
    intro i
    have : ∀ l : List (Fin m), (l.flatMap legalStep).length ≤ 3 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
          have hx : (legalStep x).length ≤ 3 := by dsimp only [legalStep]; split_ifs <;> simp
          simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
    exact le_trans (this _) (by simp)
  have hlegalPref_gate : ∀ i gt, gt ∈ legalPref i → (gateValOf w gt).bitLen ≤ 3 * B + 14 := by
    intro i gt hgt
    simp only [legalPref, List.mem_flatMap] at hgt
    rcases hgt with ⟨k, _, hgk⟩
    have hcB := hcWireB k; have hoB := hoWireB k
    dsimp only [legalStep] at hgk
    split_ifs at hgk with heq
    · simp only [List.mem_singleton] at hgk; subst hgk
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, h2b]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgk
      rcases hgk with rfl | rfl | rfl
      · simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, h0b]; omega
      · simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, h5b]; omega
      · simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, h0b]; omega
  set Inv : ℕ → (ℕ → Val) → Prop := fun i env =>
    env 52 = cArrVal ∧ env 53 = valOfNat (w c₀) ∧ env 54 = oArrVal ∧
    env 97 = gateListValOf w ld ∧ env 14 = gateListValOf w (ld ++ legalPref i)
  have hloop : DetRun
      (forRangeProg 94 9 (seqL [
        .assign 98 (.get (.var 52) (.var 94)),
        .assign 95 (.get (.var 54) (.var 94)),
        .ite (.eq (.var 98) (.var 95))
          (.assign 14 (.push (.var 14) (eArr2 (.const 2) (.var 98))))
          (seqL [
            .assign 14 (.push (.var 14) (eArr2 (.const 0) (.var 95))),
            .assign 14 (.push (.var 14) (eArr3 (.const 5) (.var 98) (.var 95))),
            .assign 14 (.push (.var 14) (eArr2 (.const 0) (.var 95)))
          ])
      ]))
      (fun e => Inv 0 e ∧ e 9 = .int m)
      (fun e => Inv m e ∧ e 9 = .int m)
      (m * (800 * B ^ 3 + 8 * m + 40) + 6 * m + 35) := by
    refine detRun_forRange (by decide)
      (by simp [seqL, Stmt.mods]) (by simp [seqL, Stmt.mods])
      m Inv (800 * B ^ 3)
      (fun i env v ⟨h52, h53, h54, h97, h14⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)]⟩)
      (fun i hi => ?_)
    set fk : Fin m := ⟨i, hi⟩
    have hiB : (Val.int i).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
    have hcB := hcWireB fk
    have hoB := hoWireB fk
    set curList := ld ++ legalPref i
    have hcurLen : curList.length + 3 ≤ 14 * B ^ 2 := by
      have := hlegalPref_len i
      simp only [curList, List.length_append]
      have ⟨hb2, _, _, _, _, _⟩ := poly_step_le B hB4
      omega
    have hcurGate : ∀ gt ∈ curList, (gateValOf w gt).bitLen ≤ 3 * B + 14 := fun gt hgt => by
      rcases List.mem_append.mp hgt with hgt | hgt
      · exact hldGate gt hgt
      · exact hlegalPref_gate i gt hgt
    have hcurB : (gateListValOf w curList).bitLen ≤ 110 * B ^ 3 :=
      hgsB curList (by omega) hcurGate
    have hgzB : (gateValOf w (Gate.z (c fk))).bitLen ≤ 3 * B + 14 := by
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, h2b]; omega
    have hghB : (gateValOf w (Gate.h (o fk))).bitLen ≤ 3 * B + 14 := by
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, h0b]; omega
    have hgcxB : (gateValOf w (Gate.cnot (c fk) (o fk))).bitLen ≤ 3 * B + 14 := by
      simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, h5b]; omega
    have htake : (List.finRange m).take (i + 1) = (List.finRange m).take i ++ [fk] := by
      rw [List.take_succ_eq_append_getElem (by simp [hi])]; simp [fk]
    have hite : DetRun
        (.ite (.eq (.var 98) (.var 95))
          (.assign 14 (.push (.var 14) (eArr2 (.const 2) (.var 98))))
          (seqL [
            .assign 14 (.push (.var 14) (eArr2 (.const 0) (.var 95))),
            .assign 14 (.push (.var 14) (eArr3 (.const 5) (.var 98) (.var 95))),
            .assign 14 (.push (.var 14) (eArr2 (.const 0) (.var 95)))
          ]))
        (fun e => Inv i e ∧ e 98 = valOfNat (w (c fk)) ∧ e 95 = valOfNat (w (o fk)))
        (Inv (i + 1)) (750 * B ^ 3) := by
      refine detRun_weaken (detRun_ite
        (Cg := 4 * B + 10) (Bt := 230 * B ^ 3) (Bf := 720 * B ^ 3)
        (fun e ⟨_, h98, h95⟩ => by simp only [evalExpr, h98, h95]; omega)
        (detRun_assign 14 (.push (.var 14) (eArr2 (.const 2) (.var 98)))
          (fun e => (Inv i e ∧ e 98 = valOfNat (w (c fk)) ∧ e 95 = valOfNat (w (o fk))) ∧
            (evalExpr e (.eq (.var 98) (.var 95))).1.toBool = true)
          (Inv (i + 1)) (230 * B ^ 3)
          (fun e ⟨⟨⟨_, _, _, _, h14⟩, h98, _⟩, _⟩ => by
            change e 14 = gateListValOf w curList at h14
            have h2 := evalExpr_eArr2 e (.const 2) (.var 98)
            have h2v : (evalExpr e (eArr2 (.const 2) (.var 98))).1 = gateValOf w (Gate.z (c fk)) := by
              rw [h2.1]; simp [evalExpr, h98, gateValOf]
            simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h14, h2v]
            simp only [evalExpr_cost_const, evalExpr_cost_var, evalExpr_val_const,
              evalExpr_val_var, h98, h2c, h2b] at h2
            have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
            omega)
          (fun e ⟨⟨⟨h52, h53, h54, h97, h14⟩, h98, h95⟩, hcond⟩ => by
            change e 14 = gateListValOf w curList at h14
            have hceq : c fk = o fk := by
              simp only [evalExpr, h98, h95, valOfNat] at hcond
              split_ifs at hcond with heq
              · exact hw (valOfNat_inj heq)
              · simp at hcond
            have h2 := evalExpr_eArr2 e (.const 2) (.var 98)
            have h2v : (evalExpr e (eArr2 (.const 2) (.var 98))).1 = gateValOf w (Gate.z (c fk)) := by
              rw [h2.1]; simp [evalExpr, h98, gateValOf]
            refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], ?_⟩
            simp only [envSet_self, evalExpr, h14, gateListValOf, valOfList, h2v]
            rw [gateListValOf_append_singleton]
            congr 1
            simp only [curList, legalPref, htake, List.flatMap_append, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, List.append_assoc, legalStep, if_pos hceq]))
        (by
          unfold seqL
          have hcur1B : (gateListValOf w (curList ++ [Gate.h (o fk)])).bitLen ≤ 110 * B ^ 3 := by
            apply hgsB _ (by simp; omega)
            intro gt hgt
            simp only [List.mem_append, List.mem_singleton] at hgt
            rcases hgt with hgt | rfl
            · exact hcurGate gt hgt
            · exact hghB
          have hcur2B : (gateListValOf w (curList ++ [Gate.h (o fk), Gate.cnot (c fk) (o fk)])).bitLen ≤
              110 * B ^ 3 := by
            apply hgsB _ (by simp; omega)
            intro gt hgt
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hgt
            rcases hgt with hgt | rfl | rfl
            · exact hcurGate gt hgt
            · exact hghB
            · exact hgcxB
          refine detRun_weaken
            (detRun_assign_seq
              (Mid := fun e => c fk ≠ o fk ∧ e 52 = cArrVal ∧ e 53 = valOfNat (w c₀) ∧
                e 54 = oArrVal ∧ e 97 = gateListValOf w ld ∧ e 98 = valOfNat (w (c fk)) ∧
                e 95 = valOfNat (w (o fk)) ∧ e 14 = gateListValOf w (curList ++ [Gate.h (o fk)]))
              (B₁ := 230 * B ^ 3)
              (fun e ⟨⟨⟨_, _, _, _, h14⟩, _, h95⟩, _⟩ => by
                change e 14 = gateListValOf w curList at h14
                have h2 := evalExpr_eArr2 e (.const 0) (.var 95)
                have h2v : (evalExpr e (eArr2 (.const 0) (.var 95))).1 = gateValOf w (Gate.h (o fk)) := by
                  rw [h2.1]; simp [evalExpr, h95, gateValOf]
                simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h14, h2v]
                simp only [evalExpr_cost_const, evalExpr_cost_var, evalExpr_val_const,
                  evalExpr_val_var, h95, h0c, h0b] at h2
                have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
                omega)
              (fun e ⟨⟨⟨h52, h53, h54, h97, h14⟩, h98, h95⟩, hcond⟩ => by
                change e 14 = gateListValOf w curList at h14
                have hcne : c fk ≠ o fk := by
                  intro heq; simp [evalExpr, h98, h95, heq] at hcond
                have h2 := evalExpr_eArr2 e (.const 0) (.var 95)
                have h2v : (evalExpr e (eArr2 (.const 0) (.var 95))).1 = gateValOf w (Gate.h (o fk)) := by
                  rw [h2.1]; simp [evalExpr, h95, gateValOf]
                refine ⟨hcne, by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], ?_⟩
                simp only [envSet_self, evalExpr, h14, gateListValOf, valOfList, h2v,
                  List.map_append, List.map_singleton])
              (detRun_assign_seq
                (Mid := fun e => c fk ≠ o fk ∧ e 52 = cArrVal ∧ e 53 = valOfNat (w c₀) ∧
                  e 54 = oArrVal ∧ e 97 = gateListValOf w ld ∧ e 95 = valOfNat (w (o fk)) ∧
                  e 14 = gateListValOf w (curList ++ [Gate.h (o fk), Gate.cnot (c fk) (o fk)]))
                (B₁ := 230 * B ^ 3)
                (fun e ⟨_, _, _, _, _, h98, h95, h14⟩ => by
                  have h3 := evalExpr_eArr3 e (.const 5) (.var 98) (.var 95)
                  have h3v : (evalExpr e (eArr3 (.const 5) (.var 98) (.var 95))).1 =
                      gateValOf w (Gate.cnot (c fk) (o fk)) := by
                    rw [h3.1]; simp [evalExpr, h98, h95, gateValOf]
                  simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h14, h3v]
                  simp only [evalExpr_cost_const, evalExpr_cost_var, evalExpr_val_const,
                    evalExpr_val_var, h98, h95, h5c, h5b] at h3
                  have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
                  omega)
                (fun e ⟨hcne, h52, h53, h54, h97, h98, h95, h14⟩ => by
                  have h3 := evalExpr_eArr3 e (.const 5) (.var 98) (.var 95)
                  have h3v : (evalExpr e (eArr3 (.const 5) (.var 98) (.var 95))).1 =
                      gateValOf w (Gate.cnot (c fk) (o fk)) := by
                    rw [h3.1]; simp [evalExpr, h98, h95, gateValOf]
                  refine ⟨hcne, by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                    by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                    by rwa [envSet_ne _ (by decide)], ?_⟩
                  simp only [envSet_self, evalExpr, h14, gateListValOf, valOfList, h3v]
                  rw [gateListValOf_append_singleton, List.append_assoc]
                  rfl)
                (detRun_assign 14 (.push (.var 14) (eArr2 (.const 0) (.var 95)))
                  (fun e => c fk ≠ o fk ∧ e 52 = cArrVal ∧ e 53 = valOfNat (w c₀) ∧
                    e 54 = oArrVal ∧ e 97 = gateListValOf w ld ∧ e 95 = valOfNat (w (o fk)) ∧
                    e 14 = gateListValOf w (curList ++ [Gate.h (o fk), Gate.cnot (c fk) (o fk)]))
                  (Inv (i + 1)) (230 * B ^ 3)
                  (fun e ⟨_, _, _, _, _, h95, h14⟩ => by
                    have h2 := evalExpr_eArr2 e (.const 0) (.var 95)
                    have h2v : (evalExpr e (eArr2 (.const 0) (.var 95))).1 = gateValOf w (Gate.h (o fk)) := by
                      rw [h2.1]; simp [evalExpr, h95, gateValOf]
                    simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h14, h2v]
                    simp only [evalExpr_cost_const, evalExpr_cost_var, evalExpr_val_const,
                      evalExpr_val_var, h95, h0c, h0b] at h2
                    have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
                    omega)
                  (fun e ⟨hcne, h52, h53, h54, h97, h95, h14⟩ => by
                    have h2 := evalExpr_eArr2 e (.const 0) (.var 95)
                    have h2v : (evalExpr e (eArr2 (.const 0) (.var 95))).1 = gateValOf w (Gate.h (o fk)) := by
                      rw [h2.1]; simp [evalExpr, h95, gateValOf]
                    refine ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                      by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], ?_⟩
                    simp only [envSet_self, evalExpr, h14, gateListValOf, valOfList, h2v]
                    rw [gateListValOf_append_singleton]
                    congr 1
                    simp only [curList, legalPref, htake, List.flatMap_append, List.flatMap_cons,
                      List.flatMap_nil, List.append_nil, List.append_assoc, legalStep, if_neg hcne]
                    rfl))))
            (fun _ h => h) (fun _ _ _ hp _ => hp) (by
              have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4; omega)))
        (fun _ h => h) (fun _ _ _ hp _ => hp) (by
          have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
          omega)
    refine detRun_weaken
      (detRun_assign_seq
        (Mid := fun e => Inv i e ∧ e 94 = .int i ∧ e 98 = valOfNat (w (c fk)))
        (B₁ := 4 * B + 10)
        (fun e ⟨⟨h52, _, _, _, _⟩, h94, _⟩ => by
          simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h52, h94]; omega)
        (fun e ⟨⟨h52, h53, h54, h97, h14⟩, h94, _⟩ =>
          ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
            by rwa [envSet_ne _ (by decide)]⟩, by rwa [envSet_ne _ (by decide)],
           by simp only [envSet_self, evalExpr, h52, h94, cArrVal, valOfFinVec, valOfList,
                Int.toNat_natCast]; rw [valOfFinVec_getD _ _ i hi]; rfl⟩)
        (detRun_assign_seq
          (Mid := fun e => Inv i e ∧ e 98 = valOfNat (w (c fk)) ∧ e 95 = valOfNat (w (o fk)))
          (B₁ := 4 * B + 10)
          (fun e ⟨⟨_, _, h54, _, _⟩, h94, _⟩ => by
            simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h54, h94]; omega)
          (fun e ⟨⟨h52, h53, h54, h97, h14⟩, h94, h98⟩ =>
            ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
              by rwa [envSet_ne _ (by decide)]⟩, by rwa [envSet_ne _ (by decide)],
             by simp only [envSet_self, evalExpr, h54, h94, oArrVal, valOfFinVec, valOfList,
                  Int.toNat_natCast]; rw [valOfFinVec_getD _ _ i hi]; rfl⟩)
          hite))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (by
        have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
        omega)
  have hldB : (gateListValOf w ld).bitLen ≤ 110 * B ^ 3 :=
    hgsB ld (by omega) hldGate
  have hwaEq : legalPref m ++ [Gate.z c₀] = Prop21.legalList (Circ.wordApply c c₀ o) := by
    rw [← legalWordApply_eq]
    simp only [legalWordApply, legalPref, legalStep,
      List.take_of_length_le (by simp : (List.finRange m).length ≤ m)]
  have hpreZC0B : (gateListValOf w (ld ++ legalPref m)).bitLen ≤ 110 * B ^ 3 := by
    apply hgsB
    · have := hlegalPref_len m; simp only [List.length_append]
      have ⟨hb2, _, _, _, _, _⟩ := poly_step_le B hB4
      omega
    · intro gt hgt
      rcases List.mem_append.mp hgt with hgt | hgt
      · exact hldGate gt hgt
      · exact hlegalPref_gate m gt hgt
  have hmidB : (gateListValOf w (ld ++ Prop21.legalList (Circ.wordApply c c₀ o))).bitLen ≤ 110 * B ^ 3 := by
    apply hgsB
    · rw [← hwaEq]; have := hlegalPref_len m
      simp only [List.length_append, List.length_singleton]
      have ⟨hb2, _, _, _, _, _⟩ := poly_step_le B hB4
      omega
    · intro gt hgt
      rw [← hwaEq] at hgt
      simp only [List.mem_append, List.mem_singleton] at hgt
      rcases hgt with hgt | hgt | rfl
      · exact hldGate gt hgt
      · exact hlegalPref_gate m gt hgt
      · simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, h2b]; omega
  have hrev := appendRevProg_spec (rSrc := 97) (rDst := 14) (rI := 99)
    (by decide) (by decide) (by decide)
    (ld.map (gateValOf w)) ((ld ++ Prop21.legalList (Circ.wordApply c c₀ o)).map (gateValOf w))
  unfold emitLegalWordApplyProg seqL
  refine detRun_weaken
    (detRun_assign_seq
      (Mid := fun e => Inv 0 e ∧ e 9 = .int m)
      (B₁ := 110 * B ^ 3)
      (fun e ⟨_, _, _, _, h97⟩ => by simp only [evalExpr_cost_var, h97]; exact hldB)
      (fun e ⟨h9, h52, h53, h54, h97⟩ =>
        ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
          by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
          by simp [envSet_self, evalExpr, h97, legalPref]⟩, by rwa [envSet_ne _ (by decide)]⟩)
      (detRun_seq hloop
        (detRun_assign_seq
          (Mid := fun e => e 97 = .arr (ld.map (gateValOf w)) ∧
            e 14 = .arr ((ld ++ Prop21.legalList (Circ.wordApply c c₀ o)).map (gateValOf w)))
          (B₁ := 230 * B ^ 3)
          (fun e ⟨⟨_, h53, _, _, h14⟩, _⟩ => by
            have h2 := evalExpr_eArr2 e (.const 2) (.var 53)
            have h2v : (evalExpr e (eArr2 (.const 2) (.var 53))).1 = gateValOf w (Gate.z c₀) := by
              rw [h2.1]; simp [evalExpr, h53, gateValOf]
            have hgz0B : (gateValOf w (Gate.z c₀)).bitLen ≤ 3 * B + 14 := by
              simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil, h2b]; omega
            simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h14, h2v]
            simp only [evalExpr_cost_const, evalExpr_cost_var, evalExpr_val_const,
              evalExpr_val_var, h53, h2c, h2b] at h2
            have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4
            omega)
          (fun e ⟨⟨_, h53, _, h97, h14⟩, _⟩ => by
            have h2 := evalExpr_eArr2 e (.const 2) (.var 53)
            have h2v : (evalExpr e (eArr2 (.const 2) (.var 53))).1 = gateValOf w (Gate.z c₀) := by
              rw [h2.1]; simp [evalExpr, h53, gateValOf]
            refine ⟨by rwa [envSet_ne _ (by decide)], ?_⟩
            simp only [envSet_self, evalExpr, h14, gateListValOf, valOfList, h2v]
            rw [gateListValOf_append_singleton, List.append_assoc, hwaEq]
            rfl)
          (detRun_weaken hrev (fun _ h => h)
            (fun _ env' _ h14 _ => by
              simpa [gateListValOf, valOfList, List.map_append, List.map_reverse] using h14)
            le_rfl))))
    (fun _ h => h) (fun _ _ _ hp _ => hp) (by
      have hmul1 : m * (800 * B ^ 3 + 8 * m + 40) ≤ B * (800 * B ^ 3 + 8 * B + 40) :=
        Nat.mul_le_mul hm_le (by omega)
      have hlenMap : (ld.map (gateValOf w)).length ≤ 13 * B ^ 2 := by simpa using hldLen
      have hmul2 : (ld.map (gateValOf w)).length *
          (6 * (Val.arr (ld.map (gateValOf w))).bitLen +
            4 * (Val.arr ((ld ++ Prop21.legalList (Circ.wordApply c c₀ o)).map (gateValOf w))).bitLen +
            6 * (ld.map (gateValOf w)).length + 30) ≤
          (13 * B ^ 2) * (6 * (110 * B ^ 3) + 4 * (110 * B ^ 3) + 6 * (13 * B ^ 2) + 30) :=
        Nat.mul_le_mul hlenMap (by
          have h1 : (Val.arr (ld.map (gateValOf w))).bitLen = (gateListValOf w ld).bitLen := rfl
          have h2 : (Val.arr ((ld ++ Prop21.legalList (Circ.wordApply c c₀ o)).map (gateValOf w))).bitLen =
              (gateListValOf w (ld ++ Prop21.legalList (Circ.wordApply c c₀ o))).bitLen := rfl
          rw [h1, h2]; omega)
      have hldB' : (Val.arr (ld.map (gateValOf w))).bitLen ≤ 110 * B ^ 3 := hldB
      have he1 : B * (800 * B ^ 3 + 8 * B + 40) = 800 * B ^ 4 + 8 * B ^ 2 + 40 * B := by ring
      have he2 : (13 * B ^ 2) * (6 * (110 * B ^ 3) + 4 * (110 * B ^ 3) + 6 * (13 * B ^ 2) + 30) =
          14300 * B ^ 5 + 1014 * B ^ 4 + 390 * B ^ 2 := by ring
      have ⟨hb2, hb3, hb4, hb5, _, _⟩ := poly_step_le B hB4
      omega)

private lemma bitLen_getElem_of_arr_le (xs : List Val) (i : ℕ) (B : ℕ)
    (hB : (Val.arr xs).bitLen ≤ B) (hi : i < xs.length) :
    (xs[i]'hi).bitLen ≤ B := by
  have hsum : 1 + (xs[i]'hi).bitLen ≤ (xs.map fun x => 1 + x.bitLen).sum := by
    have hmem : 1 + (xs[i]'hi).bitLen ∈ xs.map fun x => 1 + x.bitLen :=
      List.mem_map.mpr ⟨xs[i]'hi, List.getElem_mem hi, rfl⟩
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
  rw [Val.bitLen_arr] at hB
  omega

private lemma detRun_get_const {dst src idx : ℕ} (hneq : src ≠ dst) {xs : List Val}
    (hi : idx < xs.length) (v : Val) (hv : xs[idx]'hi = v)
    (B : ℕ) (hB : (Val.arr xs).bitLen ≤ B) (hidx : idx ≤ 20)
    (F : (ℕ → Val) → Prop) (hF : ∀ e u, F e → F (envSet e dst u)) :
    DetRun (.assign dst (.get (.var src) (.const idx)))
      (fun e => e src = .arr xs ∧ F e)
      (fun e => e src = .arr xs ∧ F e ∧ e dst = v)
      (2 * B + 20) := by
  have hc : ((idx : ℤ).natAbs.size + 2) ≤ 10 := by
    have : idx.size ≤ 8 := by
      have : idx < 2 ^ 8 := by omega
      exact (Nat.size_le.mpr (by omega))
    simp; omega
  have hb : (Val.int idx).bitLen ≤ 10 := by
    have hs : idx.size ≤ 5 := Nat.size_le.mpr (by omega)
    simp only [Val.bitLen, Int.natAbs_natCast]; omega
  refine detRun_assign dst (.get (.var src) (.const idx)) _ _ (2 * B + 20)
    (fun e ⟨hsrc, _⟩ => by
      simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
        evalExpr_val_var, evalExpr_val_const, hsrc]; omega)
    (fun e ⟨hsrc, hFe⟩ => by
      refine ⟨by rwa [envSet_ne _ hneq], hF e _ hFe, ?_⟩
      simp only [envSet_self, evalExpr, hsrc, Int.toNat_natCast, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some, hv])

private def unpackExtDimsProg : DetProg :=
  seqL [
    .assign 40 (.get (.var 10) (.const 1)),
    .assign 41 (.get (.var 10) (.const 2)),
    .assign 42 (.get (.var 10) (.const 3)),
    pow2Prog 40 43 44,
    pow2Prog 41 44 45,
    pow2Prog 42 45 46,
    .assign 46 (.mul (.mul (.var 43) (.var 44)) (.var 45))
  ]

private lemma unpackExtDimsProg_mods :
    ∀ r ∈ unpackExtDimsProg.mods, 40 ≤ r ∧ r ≤ 46 := by
  intro r hr
  simp only [unpackExtDimsProg, seqL, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert] at hr
  rcases hr with h | h | h | h | h | h | h
  all_goals first
    | omega
    | (have := pow2Prog_mods 40 43 44 h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega)
    | (have := pow2Prog_mods 41 44 45 h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega)
    | (have := pow2Prog_mods 42 45 46 h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega)

private def unpackExtFields1Prog : DetProg :=
  seqL [
    .assign 47 (.get (.var 10) (.const 5)),
    .assign 48 (.get (.var 10) (.const 6)),
    .assign 49 (.get (.var 10) (.const 7)),
    .assign 50 (.get (.var 10) (.const 8)),
    .assign 51 (.get (.var 10) (.const 9)),
    .assign 52 (.get (.var 10) (.const 10))
  ]

private lemma unpackExtFields1Prog_mods :
    ∀ r ∈ unpackExtFields1Prog.mods, 47 ≤ r ∧ r ≤ 52 := by
  intro r hr
  simp only [unpackExtFields1Prog, seqL, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with h | h | h | h | h | h <;> omega

private def unpackExtFields2Prog : DetProg :=
  seqL [
    .assign 53 (.get (.var 10) (.const 11)),
    .assign 54 (.get (.var 10) (.const 12)),
    .assign 55 (.get (.var 10) (.const 13)),
    .assign 66 (.add (.var 9) (.const 1)),
    .assign 74 (.mul (.var 43) (.var 45)),
    .assign 75 (.mul (.var 44) (.var 66))
  ]

private lemma unpackExtFields2Prog_mods :
    ∀ r ∈ unpackExtFields2Prog.mods, (53 ≤ r ∧ r ≤ 55) ∨ r = 66 ∨ r = 74 ∨ r = 75 := by
  intro r hr
  simp only [unpackExtFields2Prog, seqL, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with h | h | h | h | h | h <;> omega

/-- Unpacks the 14-field `extCorr` rule (`env 10`) into registers `40..55, 66, 74, 75`. -/
private def unpackExtCorrProg : DetProg :=
  seqL [unpackExtDimsProg, unpackExtFields1Prog, unpackExtFields2Prog]

private lemma unpackExtCorrProg_mods :
    ∀ r ∈ unpackExtCorrProg.mods, 40 ≤ r ∧ r ≤ 75 := by
  intro r hr
  simp only [unpackExtCorrProg, seqL, Stmt.mods, Finset.mem_union] at hr
  rcases hr with h | h | h
  · have := unpackExtDimsProg_mods r h; omega
  · have := unpackExtFields1Prog_mods r h; omega
  · have := unpackExtFields2Prog_mods r h; omega

/-- Evaluates an `extCorr` feed rule `env 10 = feedRuleValOf w (.extCorr ...)` on
`env 9 = m` and `env 11 = valOfBitList (List.ofFn s)`, writing
`gateListValOf w (Prop21.extCorr g lab ec W acc c c₀ o Q s)` into register `14`.
Modifies only registers `14` and `40..99`. -/
def evalExtCorrProg : DetProg :=
  seqL [
    unpackExtCorrProg,
    buildWordTableProg,
    emitDecoderProg,
    emitDfsLinMapProg,
    emitCtrlXorProg,
    emitLegalWordApplyProg
  ]

lemma evalExtCorrProg_mods :
    ∀ r ∈ evalExtCorrProg.mods, r = 14 ∨ (40 ≤ r ∧ r ≤ 99) := by
  intro r hr
  simp only [evalExtCorrProg, seqL, Stmt.mods, Finset.mem_union] at hr
  rcases hr with h | h | h | h | h | h
  · have := unpackExtCorrProg_mods r h; omega
  · have := buildWordTableProg_mods h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  · have := emitDecoderProg_mods h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  · have := emitDfsLinMapProg_mods h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  · have := emitCtrlXorProg_mods h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  · have := emitLegalWordApplyProg_mods h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega

private lemma unpackExtDimsProg_spec (rList : List Val) (Lr Lc Lin B : ℕ)
    (hB4 : 4 ≤ B) (hRuleB : (Val.arr rList).bitLen ≤ B) (hrLen : rList.length = 14)
    (h1 : rList[1]'(by rw [hrLen]; decide) = .int Lr)
    (h2 : rList[2]'(by rw [hrLen]; decide) = .int Lc)
    (h3 : rList[3]'(by rw [hrLen]; decide) = .int Lin)
    (hpowL : 2 ^ (Lr + Lc + Lin) ≤ B) (hlabLen : Lr + Lc + Lin ≤ B) :
    DetRun unpackExtDimsProg
      (fun e => e 10 = .arr rList)
      (fun e =>
        e 40 = .int Lr ∧ e 41 = .int Lc ∧ e 42 = .int Lin ∧
        e 43 = .int (2 ^ Lr : ℕ) ∧ e 44 = .int (2 ^ Lc : ℕ) ∧ e 45 = .int (2 ^ Lin : ℕ) ∧
        e 46 = .int (2 ^ (Lr + Lc + Lin) : ℕ))
      (150 * B ^ 2) := by
  have hLr : Lr ≤ B := by omega
  have hLc : Lc ≤ B := by omega
  have hLin : Lin ≤ B := by omega
  have hpowLr : 2 ^ Lr ≤ B := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hpowL
  have hpowLc : 2 ^ Lc ≤ B := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hpowL
  have hpowLin : 2 ^ Lin ≤ B := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hpowL
  have hpowLrLc : 2 ^ Lr * 2 ^ Lc ≤ B := by
    rw [← pow_add]; exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hpowL
  have hpLrB : (Val.int (2 ^ Lr : ℕ)).bitLen ≤ B + 2 := bitLen_int_nat_le hpowLr
  have hpLcB : (Val.int (2 ^ Lc : ℕ)).bitLen ≤ B + 2 := bitLen_int_nat_le hpowLc
  have hpLinB : (Val.int (2 ^ Lin : ℕ)).bitLen ≤ B + 2 := bitLen_int_nat_le hpowLin
  have hpLrLcB : (Val.int ((2 ^ Lr * 2 ^ Lc : ℕ) : ℤ)).bitLen ≤ B + 2 := bitLen_int_nat_le hpowLrLc
  have s1 := detRun_get_const (dst := 40) (src := 10) (idx := 1) (by decide) (xs := rList)
    (by rw [hrLen]; decide) (.int Lr) h1 B hRuleB (by decide) (fun _ => True) (fun _ _ _ => trivial)
  have s2 := detRun_get_const (dst := 41) (src := 10) (idx := 2) (by decide) (xs := rList)
    (by rw [hrLen]; decide) (.int Lc) h2 B hRuleB (by decide) (fun e => e 40 = .int Lr)
    (fun e _ h => by rwa [envSet_ne _ (by decide)])
  have s3 := detRun_get_const (dst := 42) (src := 10) (idx := 3) (by decide) (xs := rList)
    (by rw [hrLen]; decide) (.int Lin) h3 B hRuleB (by decide) (fun e => e 40 = .int Lr ∧ e 41 = .int Lc)
    (fun e _ ⟨ha, hb⟩ => ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩)
  have s4 := detRun_frame (pow2Prog_spec (rExp := 40) (rOut := 43) (rI := 44) (by decide) (by decide) (by decide) Lr)
    (F := fun e => e 40 = .int Lr ∧ e 41 = .int Lc ∧ e 42 = .int Lin)
    (fun e e' hfr ⟨h40, h41, h42⟩ =>
      ⟨by rw [hfr 40 (fun h => by have := pow2Prog_mods 40 43 44 h; simp at this), h40],
       by rw [hfr 41 (fun h => by have := pow2Prog_mods 40 43 44 h; simp at this), h41],
       by rw [hfr 42 (fun h => by have := pow2Prog_mods 40 43 44 h; simp at this), h42]⟩)
  have s5 := detRun_frame (pow2Prog_spec (rExp := 41) (rOut := 44) (rI := 45) (by decide) (by decide) (by decide) Lc)
    (F := fun e => e 40 = .int Lr ∧ e 41 = .int Lc ∧ e 42 = .int Lin ∧ e 43 = .int (2 ^ Lr : ℕ))
    (fun e e' hfr ⟨h40, h41, h42, h43⟩ =>
      ⟨by rw [hfr 40 (fun h => by have := pow2Prog_mods 41 44 45 h; simp at this), h40],
       by rw [hfr 41 (fun h => by have := pow2Prog_mods 41 44 45 h; simp at this), h41],
       by rw [hfr 42 (fun h => by have := pow2Prog_mods 41 44 45 h; simp at this), h42],
       by rw [hfr 43 (fun h => by have := pow2Prog_mods 41 44 45 h; simp at this), h43]⟩)
  have s6 := detRun_frame (pow2Prog_spec (rExp := 42) (rOut := 45) (rI := 46) (by decide) (by decide) (by decide) Lin)
    (F := fun e => e 40 = .int Lr ∧ e 41 = .int Lc ∧ e 42 = .int Lin ∧
      e 43 = .int (2 ^ Lr : ℕ) ∧ e 44 = .int (2 ^ Lc : ℕ))
    (fun e e' hfr ⟨h40, h41, h42, h43, h44⟩ =>
      ⟨by rw [hfr 40 (fun h => by have := pow2Prog_mods 42 45 46 h; simp at this), h40],
       by rw [hfr 41 (fun h => by have := pow2Prog_mods 42 45 46 h; simp at this), h41],
       by rw [hfr 42 (fun h => by have := pow2Prog_mods 42 45 46 h; simp at this), h42],
       by rw [hfr 43 (fun h => by have := pow2Prog_mods 42 45 46 h; simp at this), h43],
       by rw [hfr 44 (fun h => by have := pow2Prog_mods 42 45 46 h; simp at this), h44]⟩)
  have s7 : DetRun (.assign 46 (.mul (.mul (.var 43) (.var 44)) (.var 45)))
      (fun e => e 45 = .int (2 ^ Lin : ℕ) ∧ e 40 = .int Lr ∧ e 41 = .int Lc ∧ e 42 = .int Lin ∧
        e 43 = .int (2 ^ Lr : ℕ) ∧ e 44 = .int (2 ^ Lc : ℕ))
      (fun e => e 40 = .int Lr ∧ e 41 = .int Lc ∧ e 42 = .int Lin ∧
        e 43 = .int (2 ^ Lr : ℕ) ∧ e 44 = .int (2 ^ Lc : ℕ) ∧ e 45 = .int (2 ^ Lin : ℕ) ∧
        e 46 = .int (2 ^ (Lr + Lc + Lin) : ℕ))
      (3 * B ^ 2 + 20 * B + 20) :=
    detRun_assign 46 _ _ _ (3 * B ^ 2 + 20 * B + 20)
      (fun e ⟨h45, _, _, _, h43, h44⟩ => by
        have hv1 : (evalExpr e (.mul (.var 43) (.var 44))).1 = .int ((2 ^ Lr * 2 ^ Lc : ℕ) : ℤ) := by
          simp [evalExpr, h43, h44]
        simp only [evalExpr_cost_mul, evalExpr_cost_var, evalExpr_val_var, h43, h44, h45, hv1]
        have hm1' := Nat.mul_le_mul hpLrB hpLcB
        have hm2' := Nat.mul_le_mul hpLrLcB hpLinB
        have hsq : (B + 2) * (B + 2) = B ^ 2 + 4 * B + 4 := by ring
        omega)
      (fun e ⟨h45, h40, h41, h42, h43, h44⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by simp only [envSet_self, evalExpr, h43, h44, h45, pow_add, Nat.cast_mul]⟩)
  unfold unpackExtDimsProg seqL
  refine detRun_weaken
    (detRun_seq s1
      (detRun_seq (detRun_weaken s2 (fun e ⟨h10, _, h40⟩ => ⟨h10, h40⟩) (fun _ _ _ h _ => h) le_rfl)
        (detRun_seq s3
          (detRun_seq (detRun_weaken s4 (fun e ⟨_, ⟨h40, h41⟩, h42⟩ => ⟨h40, h40, h41, h42⟩) (fun _ _ _ h _ => h) le_rfl)
            (detRun_seq (detRun_weaken s5 (fun e ⟨h43, h40, h41, h42⟩ => ⟨h41, h40, h41, h42, h43⟩) (fun _ _ _ h _ => h) le_rfl)
              (detRun_seq (detRun_weaken s6 (fun e ⟨h44, h40, h41, h42, h43⟩ => ⟨h42, h40, h41, h42, h43, h44⟩) (fun _ _ _ h _ => h) le_rfl)
                s7))))))
    (fun e h10 => ⟨h10, trivial⟩) (fun _ _ _ h _ => h) (by
      have hm1' : Lr * (14 * Lr + 80) ≤ B * (14 * B + 80) := Nat.mul_le_mul hLr (by omega)
      have hm2' : Lc * (14 * Lc + 80) ≤ B * (14 * B + 80) := Nat.mul_le_mul hLc (by omega)
      have hm3' : Lin * (14 * Lin + 80) ≤ B * (14 * B + 80) := Nat.mul_le_mul hLin (by omega)
      have he1 : B * (14 * B + 80) = 14 * B ^ 2 + 80 * B := by ring
      have ⟨hb2, _, _, _, _, _⟩ := poly_step_le B hB4
      omega)

private lemma unpackExtFields1Prog_spec (rList : List Val) (v5 v6 v7 v8 v9 v10 : Val) (B : ℕ)
    (hB4 : 4 ≤ B) (hRuleB : (Val.arr rList).bitLen ≤ B) (hrLen : rList.length = 14)
    (h5 : rList[5]'(by rw [hrLen]; decide) = v5) (h6 : rList[6]'(by rw [hrLen]; decide) = v6)
    (h7 : rList[7]'(by rw [hrLen]; decide) = v7) (h8 : rList[8]'(by rw [hrLen]; decide) = v8)
    (h9 : rList[9]'(by rw [hrLen]; decide) = v9) (h10 : rList[10]'(by rw [hrLen]; decide) = v10) :
    DetRun unpackExtFields1Prog
      (fun e => e 10 = .arr rList)
      (fun e => e 47 = v5 ∧ e 48 = v6 ∧ e 49 = v7 ∧ e 50 = v8 ∧ e 51 = v9 ∧ e 52 = v10)
      (15 * B ^ 2) := by
  have s1 := detRun_get_const (dst := 47) (src := 10) (idx := 5) (by decide) (xs := rList)
    (by rw [hrLen]; decide) v5 h5 B hRuleB (by decide) (fun _ => True) (fun _ _ _ => trivial)
  have s2 := detRun_get_const (dst := 48) (src := 10) (idx := 6) (by decide) (xs := rList)
    (by rw [hrLen]; decide) v6 h6 B hRuleB (by decide) (fun e => e 47 = v5)
    (fun e _ h => by rwa [envSet_ne _ (by decide)])
  have s3 := detRun_get_const (dst := 49) (src := 10) (idx := 7) (by decide) (xs := rList)
    (by rw [hrLen]; decide) v7 h7 B hRuleB (by decide) (fun e => e 47 = v5 ∧ e 48 = v6)
    (fun e _ ⟨ha, hb⟩ => ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩)
  have s4 := detRun_get_const (dst := 50) (src := 10) (idx := 8) (by decide) (xs := rList)
    (by rw [hrLen]; decide) v8 h8 B hRuleB (by decide) (fun e => e 47 = v5 ∧ e 48 = v6 ∧ e 49 = v7)
    (fun e _ ⟨ha, hb, hc⟩ => ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩)
  have s5 := detRun_get_const (dst := 51) (src := 10) (idx := 9) (by decide) (xs := rList)
    (by rw [hrLen]; decide) v9 h9 B hRuleB (by decide) (fun e => e 47 = v5 ∧ e 48 = v6 ∧ e 49 = v7 ∧ e 50 = v8)
    (fun e _ ⟨ha, hb, hc, hd⟩ => ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩)
  have s6 := detRun_get_const (dst := 52) (src := 10) (idx := 10) (by decide) (xs := rList)
    (by rw [hrLen]; decide) v10 h10 B hRuleB (by decide) (fun e => e 47 = v5 ∧ e 48 = v6 ∧ e 49 = v7 ∧ e 50 = v8 ∧ e 51 = v9)
    (fun e _ ⟨ha, hb, hc, hd, he⟩ => ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩)
  unfold unpackExtFields1Prog seqL
  refine detRun_weaken
    (detRun_seq s1
      (detRun_seq (detRun_weaken s2 (fun e ⟨he, _, ha⟩ => ⟨he, ha⟩) (fun _ _ _ h _ => h) le_rfl)
        (detRun_seq s3
          (detRun_seq (detRun_weaken s4 (fun e ⟨he, ⟨ha, hb⟩, hc⟩ => ⟨he, ha, hb, hc⟩) (fun _ _ _ h _ => h) le_rfl)
            (detRun_seq (detRun_weaken s5 (fun e ⟨he, ⟨ha, hb, hc⟩, hd⟩ => ⟨he, ha, hb, hc, hd⟩) (fun _ _ _ h _ => h) le_rfl)
              (detRun_weaken s6 (fun e ⟨he, ⟨ha, hb, hc, hd⟩, hf⟩ => ⟨he, ha, hb, hc, hd, hf⟩) (fun _ _ _ h _ => h) le_rfl))))))
    (fun e he => ⟨he, trivial⟩)
    (fun _ _ _ ⟨_, ⟨ha, hb, hc, hd, hf⟩, hg⟩ _ => ⟨ha, hb, hc, hd, hf, hg⟩)
    (by have ⟨hb2, _, _, _, _, _⟩ := poly_step_le B hB4; omega)

private lemma unpackExtFields2Prog_spec (rList : List Val) (v11 v12 v13 : Val)
    (m Lr Lc Lin B : ℕ) (hB4 : 4 ≤ B) (hRuleB : (Val.arr rList).bitLen ≤ B) (hrLen : rList.length = 14)
    (h11 : rList[11]'(by rw [hrLen]; decide) = v11) (h12 : rList[12]'(by rw [hrLen]; decide) = v12)
    (h13 : rList[13]'(by rw [hrLen]; decide) = v13)
    (hpowL : 2 ^ (Lr + Lc + Lin) ≤ B) (hm1 : m + 1 ≤ B) :
    DetRun unpackExtFields2Prog
      (fun e => e 9 = .int m ∧ e 10 = .arr rList ∧
        e 43 = .int (2 ^ Lr : ℕ) ∧ e 44 = .int (2 ^ Lc : ℕ) ∧ e 45 = .int (2 ^ Lin : ℕ))
      (fun e => e 53 = v11 ∧ e 54 = v12 ∧ e 55 = v13 ∧
        e 66 = .int (m + 1 : ℕ) ∧ e 74 = .int (2 ^ Lr * 2 ^ Lin : ℕ) ∧ e 75 = .int (2 ^ Lc * (m + 1) : ℕ))
      (25 * B ^ 2) := by
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have hpowLr : 2 ^ Lr ≤ B := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hpowL
  have hpowLc : 2 ^ Lc ≤ B := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hpowL
  have hpowLin : 2 ^ Lin ≤ B := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hpowL
  have hpLrB : (Val.int (2 ^ Lr : ℕ)).bitLen ≤ B + 2 := bitLen_int_nat_le hpowLr
  have hpLcB : (Val.int (2 ^ Lc : ℕ)).bitLen ≤ B + 2 := bitLen_int_nat_le hpowLc
  have hpLinB : (Val.int (2 ^ Lin : ℕ)).bitLen ≤ B + 2 := bitLen_int_nat_le hpowLin
  have hmB : (Val.int m).bitLen ≤ B + 2 := bitLen_int_nat_le (by omega)
  have hm1B : (Val.int (m + 1 : ℕ)).bitLen ≤ B + 2 := bitLen_int_nat_le hm1
  set Base : (ℕ → Val) → Prop := fun e =>
    e 9 = .int m ∧ e 43 = .int (2 ^ Lr : ℕ) ∧ e 44 = .int (2 ^ Lc : ℕ) ∧ e 45 = .int (2 ^ Lin : ℕ)
  have hBase_set : ∀ (r : ℕ), 50 ≤ r → ∀ e u, Base e → Base (envSet e r u) := by
    intro r hr e u ⟨h9, h43, h44, h45⟩
    exact ⟨by rwa [envSet_ne _ (by omega)], by rwa [envSet_ne _ (by omega)],
      by rwa [envSet_ne _ (by omega)], by rwa [envSet_ne _ (by omega)]⟩
  have s1 := detRun_get_const (dst := 53) (src := 10) (idx := 11) (by decide) (xs := rList)
    (by rw [hrLen]; decide) v11 h11 B hRuleB (by decide) Base (fun e u h => hBase_set 53 (by decide) e u h)
  have s2 := detRun_get_const (dst := 54) (src := 10) (idx := 12) (by decide) (xs := rList)
    (by rw [hrLen]; decide) v12 h12 B hRuleB (by decide) (fun e => Base e ∧ e 53 = v11)
    (fun e u ⟨hb, h53⟩ => ⟨hBase_set 54 (by decide) e u hb, by rwa [envSet_ne _ (by decide)]⟩)
  have s3 := detRun_get_const (dst := 55) (src := 10) (idx := 13) (by decide) (xs := rList)
    (by rw [hrLen]; decide) v13 h13 B hRuleB (by decide) (fun e => Base e ∧ e 53 = v11 ∧ e 54 = v12)
    (fun e u ⟨hb, h53, h54⟩ => ⟨hBase_set 55 (by decide) e u hb, by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩)
  have s4 : DetRun (.assign 66 (.add (.var 9) (.const 1)))
      (fun e => Base e ∧ e 53 = v11 ∧ e 54 = v12 ∧ e 55 = v13)
      (fun e => Base e ∧ e 53 = v11 ∧ e 54 = v12 ∧ e 55 = v13 ∧ e 66 = .int (m + 1 : ℕ))
      (2 * B + 12) :=
    detRun_assign 66 _ _ _ (2 * B + 12)
      (fun e ⟨⟨h9, _, _, _⟩, _⟩ => by
        simp only [evalExpr_cost_add, evalExpr_cost_var, evalExpr_cost_const,
          evalExpr_val_var, evalExpr_val_const, h9, h1c, h1b]; omega)
      (fun e ⟨hb, h53, h54, h55⟩ =>
        ⟨hBase_set 66 (by decide) e _ hb, by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by simp only [envSet_self, evalExpr, hb.1]; congr 1⟩)
  have s5 : DetRun (.assign 74 (.mul (.var 43) (.var 45)))
      (fun e => Base e ∧ e 53 = v11 ∧ e 54 = v12 ∧ e 55 = v13 ∧ e 66 = .int (m + 1 : ℕ))
      (fun e => Base e ∧ e 53 = v11 ∧ e 54 = v12 ∧ e 55 = v13 ∧ e 66 = .int (m + 1 : ℕ) ∧
        e 74 = .int (2 ^ Lr * 2 ^ Lin : ℕ))
      (2 * B ^ 2 + 12 * B + 12) :=
    detRun_assign 74 _ _ _ (2 * B ^ 2 + 12 * B + 12)
      (fun e ⟨⟨_, h43, _, h45⟩, _⟩ => by
        simp only [evalExpr_cost_mul, evalExpr_cost_var, evalExpr_val_var, h43, h45]
        have hm := Nat.mul_le_mul hpLrB hpLinB
        have hsq : (B + 2) * (B + 2) = B ^ 2 + 4 * B + 4 := by ring
        omega)
      (fun e ⟨hb, h53, h54, h55, h66⟩ =>
        ⟨hBase_set 74 (by decide) e _ hb, by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)],
         by simp [envSet_self, evalExpr, hb.2.1, hb.2.2.2, Nat.cast_mul]⟩)
  have s6 : DetRun (.assign 75 (.mul (.var 44) (.var 66)))
      (fun e => Base e ∧ e 53 = v11 ∧ e 54 = v12 ∧ e 55 = v13 ∧ e 66 = .int (m + 1 : ℕ) ∧
        e 74 = .int (2 ^ Lr * 2 ^ Lin : ℕ))
      (fun e => e 53 = v11 ∧ e 54 = v12 ∧ e 55 = v13 ∧ e 66 = .int (m + 1 : ℕ) ∧
        e 74 = .int (2 ^ Lr * 2 ^ Lin : ℕ) ∧ e 75 = .int (2 ^ Lc * (m + 1) : ℕ))
      (2 * B ^ 2 + 12 * B + 12) :=
    detRun_assign 75 _ _ _ (2 * B ^ 2 + 12 * B + 12)
      (fun e ⟨⟨_, _, h44, _⟩, _, _, _, h66, _⟩ => by
        simp only [evalExpr_cost_mul, evalExpr_cost_var, evalExpr_val_var, h44, h66]
        have hm := Nat.mul_le_mul hpLcB hm1B
        have hsq : (B + 2) * (B + 2) = B ^ 2 + 4 * B + 4 := by ring
        omega)
      (fun e ⟨hb, h53, h54, h55, h66, h74⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)],
         by simp [envSet_self, evalExpr, hb.2.2.1, h66, Nat.cast_mul]⟩)
  unfold unpackExtFields2Prog seqL
  refine detRun_weaken
    (detRun_seq s1
      (detRun_seq (detRun_weaken s2 (fun e ⟨h10, hb, h53⟩ => ⟨h10, hb, h53⟩) (fun _ _ _ h _ => h) le_rfl)
        (detRun_seq (detRun_weaken s3 (fun e ⟨h10, ⟨hb, h53⟩, h54⟩ => ⟨h10, hb, h53, h54⟩) (fun _ _ _ h _ => h) le_rfl)
          (detRun_seq (detRun_weaken s4 (fun e ⟨_, ⟨hb, h53, h54⟩, h55⟩ => ⟨hb, h53, h54, h55⟩) (fun _ _ _ h _ => h) le_rfl)
            (detRun_seq s5 s6)))))
    (fun e ⟨h9, h10, h43, h44, h45⟩ => ⟨h10, h9, h43, h44, h45⟩) (fun _ _ _ h _ => h)
    (by have ⟨hb2, _, _, _, _, _⟩ := poly_step_le B hB4; omega)

private lemma unpackExtCorrProg_spec {ι : Type*} (w : ι → ℕ) {m Lr Lc Lin : ℕ}
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin (m + 1) → ι)
    (acc : ι) (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2)) (dep : Option ℕ)
    (B : ℕ) (hB4 : 4 ≤ B)
    (hRuleB : (feedRuleValOf w (.extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep)).bitLen ≤ B)
    (hm1 : m + 1 ≤ B) :
    DetRun unpackExtCorrProg
      (fun env => env 9 = .int m ∧
        env 10 = feedRuleValOf w (.extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep))
      (fun env' =>
        env' 40 = .int Lr ∧ env' 41 = .int Lc ∧ env' 42 = .int Lin ∧
        env' 43 = .int (2 ^ Lr : ℕ) ∧ env' 44 = .int (2 ^ Lc : ℕ) ∧ env' 45 = .int (2 ^ Lin : ℕ) ∧
        env' 46 = .int (2 ^ (Lr + Lc + Lin) : ℕ) ∧
        env' 47 = valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id ∧
        env' 48 = valOfFinVec (fun i => valOfNat (w (lab i))) id ∧
        env' 49 = valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id ∧
        env' 50 = valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id ∧
        env' 51 = valOfNat (w acc) ∧
        env' 52 = valOfFinVec (fun k => valOfNat (w (c k))) id ∧
        env' 53 = valOfNat (w c₀) ∧
        env' 54 = valOfFinVec (fun k => valOfNat (w (o k))) id ∧
        env' 55 = valOfFinVec (fun idx => valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx))) id ∧
        env' 66 = .int (m + 1 : ℕ) ∧
        env' 74 = .int (2 ^ Lr * 2 ^ Lin : ℕ) ∧
        env' 75 = .int (2 ^ Lc * (m + 1) : ℕ))
      (200 * B ^ 2) := by
  set rList : List Val := [
    .int 1, valOfNat Lr, valOfNat Lc, valOfNat Lin, optNatVal dep,
    valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id,
    valOfFinVec (fun i => valOfNat (w (lab i))) id,
    valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id,
    valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id,
    valOfNat (w acc),
    valOfFinVec (fun k => valOfNat (w (c k))) id,
    valOfNat (w c₀),
    valOfFinVec (fun k => valOfNat (w (o k))) id,
    valOfFinVec (fun idx => valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx))) id
  ]
  have hrEq : feedRuleValOf w (.extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep) = .arr rList := rfl
  have hrLen : rList.length = 14 := rfl
  rw [hrEq] at hRuleB
  have hLabB : (rList[6]'(by rw [hrLen]; decide)).bitLen ≤ B :=
    bitLen_getElem_of_arr_le rList 6 B hRuleB (by rw [hrLen]; decide)
  have hQB : (rList[13]'(by rw [hrLen]; decide)).bitLen ≤ B :=
    bitLen_getElem_of_arr_le rList 13 B hRuleB (by rw [hrLen]; decide)
  have hlabLen : Lr + Lc + Lin ≤ B := by
    have := length_le_bitLen_of_arr
      ((List.ofFn (id : Fin (Lr + Lc + Lin) → Fin (Lr + Lc + Lin))).map fun i => valOfNat (w (lab i)))
    simp only [List.length_map, List.length_ofFn] at this
    exact le_trans this hLabB
  have hpowL : 2 ^ (Lr + Lc + Lin) ≤ B := by
    have := length_le_bitLen_of_arr
      ((List.ofFn (id : Fin (2 ^ (Lr + Lc + Lin)) → Fin (2 ^ (Lr + Lc + Lin)))).map
        fun idx => valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx)))
    simp only [List.length_map, List.length_ofFn] at this
    exact le_trans this hQB
  have p1 := detRun_frame
    (unpackExtDimsProg_spec rList Lr Lc Lin B hB4 hRuleB hrLen rfl rfl rfl hpowL hlabLen)
    (F := fun e => e 9 = .int m ∧ e 10 = .arr rList)
    (fun e e' hfr ⟨h9, h10⟩ =>
      ⟨by rw [hfr 9 (fun h => by have := unpackExtDimsProg_mods 9 h; omega), h9],
       by rw [hfr 10 (fun h => by have := unpackExtDimsProg_mods 10 h; omega), h10]⟩)
  have p2 := detRun_frame
    (unpackExtFields1Prog_spec rList
      (valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id)
      (valOfFinVec (fun i => valOfNat (w (lab i))) id)
      (valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id)
      (valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id)
      (valOfNat (w acc))
      (valOfFinVec (fun k => valOfNat (w (c k))) id)
      B hB4 hRuleB hrLen rfl rfl rfl rfl rfl rfl)
    (F := fun e => e 9 = .int m ∧ e 10 = .arr rList ∧
      e 40 = .int Lr ∧ e 41 = .int Lc ∧ e 42 = .int Lin ∧
      e 43 = .int (2 ^ Lr : ℕ) ∧ e 44 = .int (2 ^ Lc : ℕ) ∧ e 45 = .int (2 ^ Lin : ℕ) ∧
      e 46 = .int (2 ^ (Lr + Lc + Lin) : ℕ))
    (fun e e' hfr ⟨h9, h10, h40, h41, h42, h43, h44, h45, h46⟩ =>
      ⟨by rw [hfr 9 (fun h => by have := unpackExtFields1Prog_mods 9 h; omega), h9],
       by rw [hfr 10 (fun h => by have := unpackExtFields1Prog_mods 10 h; omega), h10],
       by rw [hfr 40 (fun h => by have := unpackExtFields1Prog_mods 40 h; omega), h40],
       by rw [hfr 41 (fun h => by have := unpackExtFields1Prog_mods 41 h; omega), h41],
       by rw [hfr 42 (fun h => by have := unpackExtFields1Prog_mods 42 h; omega), h42],
       by rw [hfr 43 (fun h => by have := unpackExtFields1Prog_mods 43 h; omega), h43],
       by rw [hfr 44 (fun h => by have := unpackExtFields1Prog_mods 44 h; omega), h44],
       by rw [hfr 45 (fun h => by have := unpackExtFields1Prog_mods 45 h; omega), h45],
       by rw [hfr 46 (fun h => by have := unpackExtFields1Prog_mods 46 h; omega), h46]⟩)
  have p3 := detRun_frame
    (unpackExtFields2Prog_spec rList
      (valOfNat (w c₀))
      (valOfFinVec (fun k => valOfNat (w (o k))) id)
      (valOfFinVec (fun idx => valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx))) id)
      m Lr Lc Lin B hB4 hRuleB hrLen rfl rfl rfl hpowL hm1)
    (F := fun e =>
      e 40 = .int Lr ∧ e 41 = .int Lc ∧ e 42 = .int Lin ∧
      e 43 = .int (2 ^ Lr : ℕ) ∧ e 44 = .int (2 ^ Lc : ℕ) ∧ e 45 = .int (2 ^ Lin : ℕ) ∧
      e 46 = .int (2 ^ (Lr + Lc + Lin) : ℕ) ∧
      e 47 = valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id ∧
      e 48 = valOfFinVec (fun i => valOfNat (w (lab i))) id ∧
      e 49 = valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id ∧
      e 50 = valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id ∧
      e 51 = valOfNat (w acc) ∧
      e 52 = valOfFinVec (fun k => valOfNat (w (c k))) id)
    (fun e e' hfr ⟨h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52⟩ =>
      ⟨by rw [hfr 40 (fun h => by have := unpackExtFields2Prog_mods 40 h; omega), h40],
       by rw [hfr 41 (fun h => by have := unpackExtFields2Prog_mods 41 h; omega), h41],
       by rw [hfr 42 (fun h => by have := unpackExtFields2Prog_mods 42 h; omega), h42],
       by rw [hfr 43 (fun h => by have := unpackExtFields2Prog_mods 43 h; omega), h43],
       by rw [hfr 44 (fun h => by have := unpackExtFields2Prog_mods 44 h; omega), h44],
       by rw [hfr 45 (fun h => by have := unpackExtFields2Prog_mods 45 h; omega), h45],
       by rw [hfr 46 (fun h => by have := unpackExtFields2Prog_mods 46 h; omega), h46],
       by rw [hfr 47 (fun h => by have := unpackExtFields2Prog_mods 47 h; omega), h47],
       by rw [hfr 48 (fun h => by have := unpackExtFields2Prog_mods 48 h; omega), h48],
       by rw [hfr 49 (fun h => by have := unpackExtFields2Prog_mods 49 h; omega), h49],
       by rw [hfr 50 (fun h => by have := unpackExtFields2Prog_mods 50 h; omega), h50],
       by rw [hfr 51 (fun h => by have := unpackExtFields2Prog_mods 51 h; omega), h51],
       by rw [hfr 52 (fun h => by have := unpackExtFields2Prog_mods 52 h; omega), h52]⟩)
  unfold unpackExtCorrProg seqL
  refine detRun_weaken
    (detRun_seq
      (detRun_weaken p1 (fun e ⟨h9, h10⟩ => ⟨h10, h9, h10⟩)
        (fun _ _ _ ⟨⟨h40, h41, h42, h43, h44, h45, h46⟩, ⟨h9, h10⟩⟩ _ =>
          ⟨h10, h9, h10, h40, h41, h42, h43, h44, h45, h46⟩) le_rfl)
      (detRun_seq
        (detRun_weaken p2 (fun _ h => h)
          (fun _ _ _ ⟨⟨h47, h48, h49, h50, h51, h52⟩, ⟨h9, h10, h40, h41, h42, h43, h44, h45, h46⟩⟩ _ =>
            ⟨⟨h9, h10, h43, h44, h45⟩, ⟨h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52⟩⟩)
          le_rfl)
        p3))
    (fun _ h => h)
    (fun _ _ _ ⟨⟨h53, h54, h55, h66, h74, h75⟩, ⟨h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52⟩⟩ _ =>
      ⟨h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h66, h74, h75⟩)
    (by have ⟨hb2, _, _, _, _, _⟩ := poly_step_le B hB4; omega)

lemma evalExtCorrProg_spec {ι : Type*} [DecidableEq ι] (w : ι → ℕ)
    (hw : Function.Injective w) {m Lr Lc Lin : ℕ}
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin (m + 1) → ι)
    (acc : ι) (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2)) (dep : Option ℕ)
    (s : Bits (Fin m)) (B : ℕ) (hB4 : 4 ≤ B)
    (hRuleB : (feedRuleValOf w (.extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep)).bitLen ≤ B)
    (hBitsB : (valOfBitList (List.ofFn s)).bitLen ≤ 4 * B) :
    DetRun evalExtCorrProg
      (fun env =>
        env 9 = .int m ∧
        env 10 = feedRuleValOf w (.extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep) ∧
        env 11 = valOfBitList (List.ofFn s))
      (fun env' => env' 14 = gateListValOf w (Prop21.extCorr g lab ec W acc c c₀ o Q s))
      (30000 * B ^ 6) := by
  set rList : List Val := [
    .int 1, valOfNat Lr, valOfNat Lc, valOfNat Lin, optNatVal dep,
    valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id,
    valOfFinVec (fun i => valOfNat (w (lab i))) id,
    valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id,
    valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id,
    valOfNat (w acc),
    valOfFinVec (fun k => valOfNat (w (c k))) id,
    valOfNat (w c₀),
    valOfFinVec (fun k => valOfNat (w (o k))) id,
    valOfFinVec (fun idx => valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx))) id
  ]
  have hrEq : feedRuleValOf w (.extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep) = .arr rList := rfl
  have hrLen : rList.length = 14 := rfl
  have hArrB : (Val.arr rList).bitLen ≤ B := hrEq ▸ hRuleB
  have hgArrB : (valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id).bitLen ≤ B :=
    bitLen_getElem_of_arr_le rList 5 B hArrB (by rw [hrLen]; decide)
  have hLabB : (valOfFinVec (fun i => valOfNat (w (lab i))) id).bitLen ≤ B :=
    bitLen_getElem_of_arr_le rList 6 B hArrB (by rw [hrLen]; decide)
  have hEcB : (valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id).bitLen ≤ B :=
    bitLen_getElem_of_arr_le rList 7 B hArrB (by rw [hrLen]; decide)
  have hWArrB : (valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id).bitLen ≤ B :=
    bitLen_getElem_of_arr_le rList 8 B hArrB (by rw [hrLen]; decide)
  have haccB : (valOfNat (w acc)).bitLen ≤ B + 1 :=
    le_trans (bitLen_getElem_of_arr_le rList 9 B hArrB (by rw [hrLen]; decide)) (Nat.le_succ B)
  have hCArrB : (valOfFinVec (fun k => valOfNat (w (c k))) id).bitLen ≤ B :=
    bitLen_getElem_of_arr_le rList 10 B hArrB (by rw [hrLen]; decide)
  have hc0B : (valOfNat (w c₀)).bitLen ≤ B + 1 :=
    le_trans (bitLen_getElem_of_arr_le rList 11 B hArrB (by rw [hrLen]; decide)) (Nat.le_succ B)
  have hOArrB : (valOfFinVec (fun k => valOfNat (w (o k))) id).bitLen ≤ B :=
    bitLen_getElem_of_arr_le rList 12 B hArrB (by rw [hrLen]; decide)
  have hQArrB : (valOfFinVec (fun idx => valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx))) id).bitLen ≤ B :=
    bitLen_getElem_of_arr_le rList 13 B hArrB (by rw [hrLen]; decide)
  have haB : 2 ^ Lr * 2 ^ Lin ≤ B := by
    have := length_le_bitLen_of_arr ((List.ofFn (id : Fin (2 ^ Lr * 2 ^ Lin) → Fin (2 ^ Lr * 2 ^ Lin))).map
      fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx))))
    simp only [List.length_map, List.length_ofFn] at this; exact le_trans this hgArrB
  have hbB : 2 ^ Lc * (m + 1) ≤ B := by
    have := length_le_bitLen_of_arr ((List.ofFn (id : Fin (2 ^ Lc * (m + 1)) → Fin (2 ^ Lc * (m + 1)))).map
      fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx))))
    simp only [List.length_map, List.length_ofFn] at this; exact le_trans this hWArrB
  have hpowL : 2 ^ (Lr + Lc + Lin) ≤ B := by
    have := length_le_bitLen_of_arr ((List.ofFn (id : Fin (2 ^ (Lr + Lc + Lin)) → Fin (2 ^ (Lr + Lc + Lin)))).map
      fun idx => valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx)))
    simp only [List.length_map, List.length_ofFn] at this; exact le_trans this hQArrB
  have hm1 : m + 1 ≤ B := by
    have : 1 ≤ 2 ^ Lc := Nat.one_le_two_pow
    have := Nat.mul_le_mul_right (m + 1) this; omega
  have hpowLc_le : 2 ^ Lc ≤ B := by
    have := Nat.mul_le_mul_left (2 ^ Lc) (show 1 ≤ m + 1 by omega); omega
  -- Gate length & bitLen bounds for intermediate lists (`dec`, `fwd`, `ld`)
  set dec := Circ.decoder Lc (Prop21.labColReg lab) ec
  set fwd := Prop21.extReadFwd g (Prop21.labColReg lab) ec W acc (Prop21.extCorrTable Q s)
  set ld := Prop21.extCorrLoad g lab ec W acc c c₀ Q s
  have hdecLen : dec.length ≤ 2 * B := by
    rw [Prop21.length_decoder]; omega
  have hdecGate : ∀ gt ∈ dec, (gateValOf w gt).bitLen ≤ 3 * B + 14 := by
    have hlabW : ∀ i : Fin (Lr + Lc + Lin), (valOfNat (w (lab i))).bitLen ≤ B + 1 := fun i => by
      have := Val.bitLen_getD_le ((List.ofFn (id : Fin (Lr + Lc + Lin) → Fin (Lr + Lc + Lin))).map
        fun j => valOfNat (w (lab j))) i.1
      rw [valOfFinVec_getD _ _ i.1 i.2] at this; exact le_trans this (Nat.add_le_add_right hLabB 1)
    have hecW : ∀ col : Bits (Fin Lc), (valOfNat (w (ec col))).bitLen ≤ B + 1 := fun col => by
      set idx := (Prop21.bitsEquivFin Lc).symm col
      have := Val.bitLen_getD_le ((List.ofFn (id : Fin (2 ^ Lc) → Fin (2 ^ Lc))).map
        fun j => valOfNat (w (ec (Prop21.bitsEquivFin Lc j)))) idx.1
      rw [valOfFinVec_getD _ _ idx.1 idx.2] at this
      simpa [idx] using le_trans this (Nat.add_le_add_right hEcB 1)
    have hdec_all : ∀ (k : ℕ) (lc : Fin k → ι) (e' : Bits (Fin k) → ι),
        (∀ i, (valOfNat (w (lc i))).bitLen ≤ B + 1) → (∀ a, (valOfNat (w (e' a))).bitLen ≤ B + 1) →
        ∀ gt ∈ Circ.decoder k lc e', (gateValOf w gt).bitLen ≤ 3 * B + 14 := by
      intro k; induction k with
      | zero =>
          intro lc e' _ he gt hgt
          simp only [Circ.decoder, List.mem_singleton] at hgt; subst hgt
          have := he (fun i => i.elim0)
          have h1b : (Val.int 1).bitLen = 3 := by decide
          simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, h1b]; omega
      | succ k ih =>
          intro lc e' hlc he gt hgt
          simp only [Circ.decoder, List.mem_append, List.mem_flatMap, List.mem_cons,
            List.not_mem_nil, or_false] at hgt
          rcases hgt with hgt | ⟨a, -, rfl | rfl⟩
          · exact ih _ _ (fun i => hlc i.succ) (fun a => he _) gt hgt
          · have h1 := he (Fin.cons false a); have h2 := hlc 0; have h3 := he (Fin.cons true a)
            have h9b : (Val.int 9).bitLen = 6 := by decide
            simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, h9b]; omega
          · have h1 := he (Fin.cons true a); have h2 := he (Fin.cons false a)
            have h5b : (Val.int 5).bitLen = 5 := by decide
            simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, h5b]; omega
    exact hdec_all Lc (Prop21.labColReg lab) ec (fun i => hlabW _) hecW
  have hfwdLen : fwd.length ≤ 6 * B ^ 2 := by
    have hb1 : 1 ≤ 2 ^ Lc * (m + 1) := by
      have : 1 ≤ 2 ^ Lc := Nat.one_le_two_pow; nlinarith
    have hdfs := length_dfsBlocks_le_quad hb1 B haB hbB (W ∘ Prop21.eOut Lc (m + 1)) acc
      (g ∘ Prop21.eIn Lr Lin) (Prop21.extMat (Prop21.extCorrTable Q s))
    have hlin : (Prop21.dfsLinMap (g ∘ Prop21.eIn Lr Lin) (W ∘ Prop21.eOut Lc (m + 1)) acc
        (Prop21.extMat (Prop21.extCorrTable Q s))).length ≤ 5 * B ^ 2 := by
      unfold Prop21.dfsLinMap; split_ifs; · simp
      · exact hdfs
    change (Circ.decoder Lc (Prop21.labColReg lab) ec).length ≤ 2 * B at hdecLen
    simp only [fwd, Prop21.extReadFwd, List.length_append]
    have ⟨hb2, _, _, _, _, _⟩ := poly_step_le B hB4
    omega
  have hfwdGate : ∀ gt ∈ fwd, (gateValOf w gt).bitLen ≤ 3 * B + 14 := by
    have hgW : ∀ idx : Fin (2 ^ Lr * 2 ^ Lin), (valOfNat (w (g (Prop21.eIn Lr Lin idx)))).bitLen ≤ B + 1 := fun idx => by
      have := Val.bitLen_getD_le ((List.ofFn (id : Fin (2 ^ Lr * 2 ^ Lin) → Fin (2 ^ Lr * 2 ^ Lin))).map
        fun j => valOfNat (w (g (Prop21.eIn Lr Lin j)))) idx.1
      rw [valOfFinVec_getD _ _ idx.1 idx.2] at this; exact le_trans this (Nat.add_le_add_right hgArrB 1)
    have hWW : ∀ idx : Fin (2 ^ Lc * (m + 1)), (valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))).bitLen ≤ B + 1 := fun idx => by
      have := Val.bitLen_getD_le ((List.ofFn (id : Fin (2 ^ Lc * (m + 1)) → Fin (2 ^ Lc * (m + 1)))).map
        fun j => valOfNat (w (W (Prop21.eOut Lc (m + 1) j)))) idx.1
      rw [valOfFinVec_getD _ _ idx.1 idx.2] at this; exact le_trans this (Nat.add_le_add_right hWArrB 1)
    intro gt hgt
    rcases List.mem_append.mp hgt with hgt | hgt
    · exact hdecGate gt hgt
    · have h5b : (Val.int 5).bitLen = 5 := by decide
      have hblk : ∀ (k : ℕ) (u : Fin k → ι) (M' : Matrix (Fin (2 ^ Lc * (m + 1))) (Fin k) (ZMod 2))
          (rs : List (Fin (2 ^ Lc * (m + 1)))) (g' : Gate ι),
          (∀ j, (valOfNat (w (u j))).bitLen ≤ B + 1) →
          g' ∈ Prop21.dfsBlock k u (W ∘ Prop21.eOut Lc (m + 1)) acc M' rs →
          (gateValOf w g').bitLen ≤ 3 * B + 14 := by
        intro k; induction k with
        | zero =>
            intro u M' rs g' _ hm; simp only [Prop21.dfsBlock, List.mem_map] at hm
            rcases hm with ⟨r, _, rfl⟩; have := hWW r
            simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, h5b, Function.comp_apply]; omega
        | succ k ih =>
            intro u M' rs g' hu hm
            simp only [Prop21.dfsBlock, List.mem_append, List.mem_singleton] at hm
            rcases hm with ((hm | rfl) | hm) | rfl
            · exact ih _ _ _ g' (fun j => hu j.succ) hm
            · have := hu 0; simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil, h5b]; omega
            · exact ih _ _ _ g' (fun j => hu j.succ) hm
            · have := hu 0; simp only [gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil, h5b]; omega
      have hblks : ∀ (n : ℕ) (u : Fin n → ι) (M' : Matrix (Fin (2 ^ Lc * (m + 1))) (Fin n) (ZMod 2)) (g' : Gate ι),
          (∀ j, (valOfNat (w (u j))).bitLen ≤ B + 1) →
          g' ∈ Prop21.dfsBlocks (max 1 (Nat.log 2 (2 ^ Lc * (m + 1)))) (le_max_left 1 _)
            (W ∘ Prop21.eOut Lc (m + 1)) acc u M' → (gateValOf w g').bitLen ≤ 3 * B + 14 := by
        intro n; induction n using Nat.strong_induction_on with
        | h n ih =>
            intro u M' g' hu hm
            cases n with
            | zero => simp [Prop21.dfsBlocks] at hm
            | succ n' =>
                rw [Prop21.dfsBlocks] at hm; split_ifs at hm with hle
                · exact hblk _ _ _ _ g' hu hm
                · rcases List.mem_append.mp hm with hm | hm
                  · exact hblk _ _ _ _ g' (fun j => hu _) hm
                  · exact ih _ (by omega) _ _ g' (fun j => hu _) hm
      unfold Prop21.dfsLinMap at hgt; split_ifs at hgt; · simp at hgt
      · exact hblks _ _ _ gt hgW hgt
  have hldLen : ld.length ≤ 13 * B ^ 2 := by
    have hcl : (Prop21.ctrlXor ec W (Prop21.wordDst c c₀)).length = 2 ^ Lc * (m + 1) := by
      simp [Prop21.ctrlXor, Prop21.ctrlXorTriples, List.length_flatMap, List.map_const',
        List.sum_replicate, length_allBits]
    change (Prop21.extReadFwd g (Prop21.labColReg lab) ec W acc (Prop21.extCorrTable Q s)).length ≤ 6 * B ^ 2 at hfwdLen
    simp only [ld, Prop21.extCorrLoad, Prop21.extRead, List.length_append, List.length_reverse, hcl]
    have ⟨hb2, _, _, _, _, _⟩ := poly_step_le B hB4
    omega
  have hldGate : ∀ gt ∈ ld, (gateValOf w gt).bitLen ≤ 3 * B + 14 := by
    have hecW : ∀ col : Bits (Fin Lc), (valOfNat (w (ec col))).bitLen ≤ B + 1 := fun col => by
      set idx := (Prop21.bitsEquivFin Lc).symm col
      have := Val.bitLen_getD_le ((List.ofFn (id : Fin (2 ^ Lc) → Fin (2 ^ Lc))).map
        fun j => valOfNat (w (ec (Prop21.bitsEquivFin Lc j)))) idx.1
      rw [valOfFinVec_getD _ _ idx.1 idx.2] at this
      simpa [idx] using le_trans this (Nat.add_le_add_right hEcB 1)
    have hWW : ∀ p : Bits (Fin Lc) × Fin (m + 1), (valOfNat (w (W p))).bitLen ≤ B + 1 := fun p => by
      set idx := (Prop21.eOut Lc (m + 1)).symm p
      have := Val.bitLen_getD_le ((List.ofFn (id : Fin (2 ^ Lc * (m + 1)) → Fin (2 ^ Lc * (m + 1)))).map
        fun j => valOfNat (w (W (Prop21.eOut Lc (m + 1) j)))) idx.1
      rw [valOfFinVec_getD _ _ idx.1 idx.2] at this
      simpa [idx] using le_trans this (Nat.add_le_add_right hWArrB 1)
    have hcW : ∀ k : Fin (m + 1), (valOfNat (w (Prop21.wordDst c c₀ k))).bitLen ≤ B + 1 := fun k => by
      refine Fin.cases (by simpa [Prop21.wordDst] using hc0B) (fun k' => ?_) k
      have := Val.bitLen_getD_le ((List.ofFn (id : Fin m → Fin m)).map
        fun j => valOfNat (w (c j))) k'.1
      rw [valOfFinVec_getD _ _ k'.1 k'.2] at this
      simpa [Prop21.wordDst] using le_trans this (Nat.add_le_add_right hCArrB 1)
    intro gt hgt
    simp only [ld, Prop21.extCorrLoad, Prop21.extRead, List.mem_append, List.mem_reverse] at hgt
    rcases hgt with (hgt | hgt) | hgt
    · exact hfwdGate gt hgt
    · simp only [Prop21.ctrlXor, Prop21.ctrlXorTriples, List.mem_map, List.mem_flatMap,
        List.mem_finRange, true_and] at hgt
      rcases hgt with ⟨_, ⟨col, -, k, rfl⟩, rfl⟩
      have h1 := hecW col; have h2 := hWW (col, k); have h3 := hcW k
      have h9b : (Val.int 9).bitLen = 6 := by decide
      simp only [Circ.tofOf, gateValOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, h9b]; omega
    · exact hfwdGate gt hgt
  -- Shared unpacked state preserved across all 5 worker programs
  set Unpacked : (ℕ → Val) → Prop := fun env =>
    env 9 = .int m ∧ env 11 = valOfBitList (List.ofFn s) ∧
    env 40 = .int Lr ∧ env 41 = .int Lc ∧ env 44 = .int (2 ^ Lc : ℕ) ∧
    env 45 = .int (2 ^ Lin : ℕ) ∧ env 46 = .int (2 ^ (Lr + Lc + Lin) : ℕ) ∧
    env 47 = valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id ∧
    env 48 = valOfFinVec (fun i => valOfNat (w (lab i))) id ∧
    env 49 = valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id ∧
    env 50 = valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id ∧
    env 51 = valOfNat (w acc) ∧
    env 52 = valOfFinVec (fun k => valOfNat (w (c k))) id ∧
    env 53 = valOfNat (w c₀) ∧
    env 54 = valOfFinVec (fun k => valOfNat (w (o k))) id ∧
    env 55 = valOfFinVec (fun idx => valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx))) id ∧
    env 66 = .int (m + 1 : ℕ) ∧
    env 74 = .int (2 ^ Lr * 2 ^ Lin : ℕ) ∧
    env 75 = .int (2 ^ Lc * (m + 1) : ℕ)
  have hUnpacked_pres : ∀ (S : Finset ℕ),
      (∀ r ∈ ({9, 11, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 66, 74, 75} : Finset ℕ), r ∉ S) →
      ∀ e e' : ℕ → Val, (∀ r ∉ S, e' r = e r) → Unpacked e → Unpacked e' := by
    intro S hS e e' hfr ⟨h9, h11, h40, h41, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h66, h74, h75⟩
    exact ⟨by rw [hfr 9 (hS 9 (by decide)), h9], by rw [hfr 11 (hS 11 (by decide)), h11],
      by rw [hfr 40 (hS 40 (by decide)), h40], by rw [hfr 41 (hS 41 (by decide)), h41],
      by rw [hfr 44 (hS 44 (by decide)), h44], by rw [hfr 45 (hS 45 (by decide)), h45],
      by rw [hfr 46 (hS 46 (by decide)), h46], by rw [hfr 47 (hS 47 (by decide)), h47],
      by rw [hfr 48 (hS 48 (by decide)), h48], by rw [hfr 49 (hS 49 (by decide)), h49],
      by rw [hfr 50 (hS 50 (by decide)), h50], by rw [hfr 51 (hS 51 (by decide)), h51],
      by rw [hfr 52 (hS 52 (by decide)), h52], by rw [hfr 53 (hS 53 (by decide)), h53],
      by rw [hfr 54 (hS 54 (by decide)), h54], by rw [hfr 55 (hS 55 (by decide)), h55],
      by rw [hfr 66 (hS 66 (by decide)), h66], by rw [hfr 74 (hS 74 (by decide)), h74],
      by rw [hfr 75 (hS 75 (by decide)), h75]⟩
  have p1 := detRun_frame (unpackExtCorrProg_spec w g lab ec W acc c c₀ o Q dep B hB4 hRuleB hm1)
    (F := fun e => e 9 = .int m ∧ e 11 = valOfBitList (List.ofFn s))
    (fun e e' hfr ⟨h9, h11⟩ =>
      ⟨by rw [hfr 9 (fun h => by have := unpackExtCorrProg_mods 9 h; omega), h9],
       by rw [hfr 11 (fun h => by have := unpackExtCorrProg_mods 11 h; omega), h11]⟩)
  have p2 := detRun_frame (buildWordTableProg_spec Q s B hB4 hQArrB hBitsB hm1)
    (F := Unpacked)
    (fun e e' hfr hU => hUnpacked_pres _ (by
      intro r hr hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hr hmem; omega)
      e e' (fun r hr => hfr r (fun h => hr (buildWordTableProg_mods h))) hU)
  have p3 := detRun_frame (emitDecoderProg_spec w lab ec B hB4 hLabB hEcB)
    (F := fun e => Unpacked e ∧ e 56 = wordTableVal Q s)
    (fun e e' hfr ⟨hU, h56⟩ =>
      ⟨hUnpacked_pres _ (by
        intro r hr hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hr hmem; omega)
        e e' (fun r hr => hfr r (fun h => hr (emitDecoderProg_mods h))) hU,
       by rw [hfr 56 (fun h => by have := emitDecoderProg_mods h; simp at this), h56]⟩)
  have p4 := detRun_frame
    (emitDfsLinMapProg_spec w g W acc Q s dec B hB4 haB hbB hpowL hm1 hgArrB hWArrB haccB hdecLen hdecGate)
    (F := Unpacked)
    (fun e e' hfr hU => hUnpacked_pres _ (by
      intro r hr hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hr hmem; omega)
      e e' (fun r hr => hfr r (fun h => hr (emitDfsLinMapProg_mods h))) hU)
  have p5 := detRun_frame
    (emitCtrlXorProg_spec w ec W c c₀ fwd B hB4 hEcB hWArrB hCArrB hc0B hbB hm1 hfwdLen hfwdGate)
    (F := Unpacked)
    (fun e e' hfr hU => hUnpacked_pres _ (by
      intro r hr hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hr hmem; omega)
      e e' (fun r hr => hfr r (fun h => hr (emitCtrlXorProg_mods h))) hU)
  have p6 := emitLegalWordApplyProg_spec w hw c c₀ o ld B hB4 hm1 hCArrB hc0B hOArrB hldLen hldGate
  unfold evalExtCorrProg seqL
  refine detRun_weaken
    (detRun_seq
      (detRun_weaken p1 (fun e ⟨h9, h10, h11⟩ => ⟨⟨h9, h10⟩, ⟨h9, h11⟩⟩)
        (fun _ _ _ ⟨⟨h40, h41, _, _, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h66, h74, h75⟩, ⟨h9, h11⟩⟩ _ =>
          ⟨⟨h9, h11, h46, h55⟩, ⟨h9, h11, h40, h41, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h66, h74, h75⟩⟩)
        le_rfl)
      (detRun_seq
        (detRun_weaken p2 (fun _ h => h)
          (fun _ _ _ ⟨h56, ⟨h9, h11, h40, h41, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h66, h74, h75⟩⟩ _ =>
            ⟨⟨h40, h41, h48, h49⟩, ⟨⟨h9, h11, h40, h41, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h66, h74, h75⟩, h56⟩⟩)
          le_rfl)
        (detRun_seq
          (detRun_weaken p3 (fun _ h => h)
            (fun _ _ _ ⟨h67, ⟨h9, h11, h40, h41, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h66, h74, h75⟩, h56⟩ _ =>
              ⟨⟨h44, h45, h47, h50, h51, h56, h66, h67, h74, h75⟩,
               ⟨h9, h11, h40, h41, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h66, h74, h75⟩⟩)
            le_rfl)
          (detRun_seq
            (detRun_weaken p4 (fun _ h => h)
              (fun _ _ _ ⟨h67, ⟨h9, h11, h40, h41, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h66, h74, h75⟩⟩ _ =>
                ⟨⟨h44, h49, h50, h52, h53, h66, h67⟩,
                 ⟨h9, h11, h40, h41, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h66, h74, h75⟩⟩)
              le_rfl)
            (detRun_seq
              (detRun_weaken p5 (fun _ h => h)
                (fun _ _ _ ⟨h97, ⟨h9, _, _, _, _, _, _, _, _, _, _, _, h52, h53, h54, _, _, _, _⟩⟩ _ =>
                  ⟨h9, h52, h53, h54, h97⟩)
                le_rfl)
              p6)))))
    (fun _ h => h) (fun _ _ _ hp _ => hp)
    (by
      have ⟨hb2, hb3, hb4, hb5, hb6, _⟩ := poly_step_le B hB4
      omega)

/-! ## Section 11: `evalFullRecordProg` and polynomial worst-record bit-cost bound -/

private lemma list_ofFn_bitsOfListD {m : ℕ} {bs : List Bool} (h : bs.length = m)
    (fb : Bits (Fin m)) : List.ofFn (bitsOfListD m bs fb) = bs := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi1 hi2
    simp [bitsOfListD, dif_pos h]

private lemma bitLen_gateListValOf_extCorr_le {ι : Type*} [DecidableEq ι] (w : ι → ℕ)
    (hw : Function.Injective w) {m Lr Lc Lin : ℕ}
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin (m + 1) → ι)
    (acc : ι) (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2)) (dep : Option ℕ)
    (s : Bits (Fin m)) (B : ℕ) (hB4 : 4 ≤ B) (hm : m ≤ B)
    (hRuleB : (feedRuleValOf w (.extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep)).bitLen ≤ B)
    (hBitsB : (valOfBitList (List.ofFn s)).bitLen ≤ 4 * B) :
    (gateListValOf w (Prop21.extCorr g lab ec W acc c c₀ o Q s)).bitLen ≤ 30001 * B ^ 6 := by
  let env₀ : ℕ → Val := fun r =>
    if r = 9 then .int m
    else if r = 10 then feedRuleValOf w (.extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep)
    else if r = 11 then valOfBitList (List.ofFn s)
    else .int 0
  have hspec := evalExtCorrProg_spec w hw g lab ec W acc c c₀ o Q dep s B hB4 hRuleB hBitsB
  obtain ⟨n, _, h14, _, hcost⟩ := hspec env₀ ⟨rfl, rfl, rfl⟩
  dsimp only at h14 hcost
  have hinit : ∀ r, (env₀ r).bitLen ≤ 4 * B + 0 := by
    intro r
    dsimp only [env₀]
    split_ifs
    · have := bitLen_int_nat_le hm; omega
    · omega
    · omega
    · simp only [Val.bitLen_int, Int.natAbs_zero, Nat.size_zero]; omega
  have hinv := stepDet_iter_bitLen_invariant n (4 * B) ⟨env₀, [evalExtCorrProg], 0⟩ hinit 14
  rw [h14] at hinv
  have ⟨hb2, hb3, hb4, hb5, hb6, _⟩ := poly_step_le B hB4
  omega

/-- Causal outcome selector: given `env 3 = valOfHist fullHist`, `env 6 = offset`, `env 9 = m`,
`env 11 = valOfBitList (List.ofFn s)`, and `env 12 = optNatVal dep`, updates `env 11` to
`valOfBitList (List.ofFn (selectOutcome dep (fullHist.take offset) s))`.
Modifies only `11, 13, 15`. -/
private def selectOutcomeProg : DetProg :=
  .ite (.eq (.var 12) (.const 0)) .skip (seqL [
    .assign 13 (.sub (.var 12) (.const 1)),
    .ite (eLt (.var 13) (.var 6)) (seqL [
      .assign 15 (.get (.var 3) (.var 13)),
      .ite (.eq (.len (.var 15)) (.var 9))
        (.assign 11 (.var 15))
        .skip
    ]) .skip
  ])

private lemma selectOutcomeProg_mods :
    ∀ r ∈ selectOutcomeProg.mods, r = 11 ∨ r = 13 ∨ r = 15 := by
  intro r hr
  simp only [selectOutcomeProg, seqL, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.notMem_empty, or_false, false_or] at hr
  rcases hr with rfl | rfl | rfl <;> omega

private lemma selectOutcomeProg_spec {m : ℕ} (dep : Option ℕ) (fullHist : List (List Bool))
    (offset : ℕ) (s : Bits (Fin m)) (B : ℕ) (hB4 : 4 ≤ B)
    (hHistB : (valOfHist fullHist).bitLen ≤ 4 * B) (hoff : offset < fullHist.length)
    (hoffB : offset ≤ B) (hmB : m ≤ B) (hDepB : (optNatVal dep).bitLen ≤ B) :
    DetRun selectOutcomeProg
      (fun env =>
        env 3 = valOfHist fullHist ∧ env 6 = .int offset ∧ env 9 = .int m ∧
        env 11 = valOfBitList (List.ofFn s) ∧ env 12 = optNatVal dep)
      (fun env' =>
        env' 11 = valOfBitList (List.ofFn (selectOutcome dep (fullHist.take offset) s)))
      (80 * B) := by
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h0b : (Val.int 0).bitLen = 2 := by decide
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have hoffBit : (Val.int offset).bitLen ≤ B + 2 := bitLen_int_nat_le hoffB
  have hmBit : (Val.int m).bitLen ≤ B + 2 := bitLen_int_nat_le hmB
  unfold selectOutcomeProg
  cases dep with
  | none =>
      refine detRun_cost_le (detRun_ite
        (Cg := 2 * B + 12) (Bt := 1) (Bf := 1)
        (fun e ⟨_, _, _, _, h12⟩ => by
          simp only [evalExpr_cost_eq, evalExpr_cost_var, evalExpr_cost_const,
            evalExpr_val_var, evalExpr_val_const, h12, h0c, h0b]; omega)
        (detRun_weaken (detRun_skip _) (fun _ h => h)
          (fun _ _ _ ⟨⟨_, _, _, h11, _⟩, _⟩ _ => by simpa [selectOutcome] using h11) le_rfl)
        (fun e ⟨⟨_, _, _, _, h12⟩, hcond⟩ => by
          simp [evalExpr, h12, optNatVal, valOfNat] at hcond))
        (by omega)
  | some j =>
      have hjBit : (Val.int j).bitLen ≤ B := by
        have hsz : j.size ≤ (j + 1).size := Nat.size_le.mpr (lt_of_le_of_lt (Nat.le_succ j) (Nat.size_le.mp le_rfl))
        simp only [optNatVal, valOfNat, Val.bitLen_int, Int.natAbs_natCast] at hDepB ⊢
        omega
      have hinner : DetRun
          (.ite (eLt (.var 13) (.var 6)) (seqL [
            .assign 15 (.get (.var 3) (.var 13)),
            .ite (.eq (.len (.var 15)) (.var 9))
              (.assign 11 (.var 15))
              .skip
          ]) .skip)
          (fun e => e 3 = valOfHist fullHist ∧ e 6 = .int offset ∧ e 9 = .int m ∧
            e 11 = valOfBitList (List.ofFn s) ∧ e 13 = .int j)
          (fun e' => e' 11 = valOfBitList (List.ofFn (selectOutcome (some j) (fullHist.take offset) s)))
          (60 * B) := by
        by_cases hjlt : j < offset
        · have hjlen : j < fullHist.length := lt_trans hjlt hoff
          set bsJ := fullHist[j]'hjlen
          have htakeJ : (fullHist.take offset)[j]? = some bsJ := by
            rw [List.getElem?_take_of_lt hjlt, List.getElem?_eq_getElem hjlen]
          have hbsJB : (valOfBitList bsJ).bitLen ≤ 4 * B := by
            have h1 := bitLen_getElem_of_arr_le (fullHist.map valOfBitList) j (4 * B) hHistB (by simpa)
            rw [List.getElem_map] at h1
            exact h1
          have hlenB : (Val.int bsJ.length).bitLen ≤ 4 * B + 1 := by
            have := Val.bitLen_length_le (bsJ.map valOfBool)
            simp only [List.length_map] at this
            change (Val.int bsJ.length).bitLen ≤ (valOfBitList bsJ).bitLen + 1 at this
            omega
          have hiteLen : DetRun
              (.ite (.eq (.len (.var 15)) (.var 9)) (.assign 11 (.var 15)) .skip)
              (fun e => e 9 = .int m ∧ e 11 = valOfBitList (List.ofFn s) ∧ e 15 = valOfBitList bsJ)
              (fun e' => e' 11 = valOfBitList (List.ofFn (selectOutcome (some j) (fullHist.take offset) s)))
              (22 * B + 20) := by
            refine detRun_cost_le (detRun_ite
              (Cg := 16 * B + 12) (Bt := 4 * B) (Bf := 1)
              (fun e ⟨h9, _, h15⟩ => by
                have hvLen : (evalExpr e (.len (.var 15))).1 = .int bsJ.length := by
                  simp [evalExpr, h15, valOfBitList, valOfList]
                simp only [evalExpr_cost_eq, evalExpr_cost_len, evalExpr_cost_var,
                  evalExpr_val_var, h9, h15, hvLen]
                omega)
              (detRun_assign 11 (.var 15) _ _ (4 * B)
                (fun e ⟨⟨_, _, h15⟩, _⟩ => by simp only [evalExpr_cost_var, h15]; exact hbsJB)
                (fun e ⟨⟨h9, _, h15⟩, hcond⟩ => by
                  have hlenEq : bsJ.length = m := by
                    simp only [evalExpr, h15, h9, valOfBitList, valOfList, List.length_map] at hcond
                    split_ifs at hcond with heq
                    · injection heq with hz; omega
                    · simp at hcond
                  simp only [envSet_self, evalExpr, h15, selectOutcome, htakeJ]
                  rw [list_ofFn_bitsOfListD hlenEq s]))
              (detRun_weaken (detRun_skip _) (fun _ h => h)
                (fun _ e _ ⟨⟨h9, h11, h15⟩, hcond⟩ _ => by
                  have hlenNe : bsJ.length ≠ m := by
                    intro heq
                    simp only [evalExpr, h15, h9, valOfBitList, valOfList, List.length_map, heq,
                      ↓reduceIte, Val.toBool_int_one] at hcond
                    exact Bool.noConfusion hcond
                  simp only [selectOutcome, htakeJ, bitsOfListD, dif_neg hlenNe]
                  exact h11)
                le_rfl))
              (by omega)
          refine detRun_cost_le (detRun_ite
            (Cg := 6 * B + 20) (Bt := 36 * B + 30) (Bf := 1)
            (fun e ⟨_, h6, _, _, h13⟩ => by
              have hc := (evalExpr_eLt_nat e 13 6 j offset h13 h6).2; omega)
            (detRun_cost_le
              (detRun_assign_seq
                (Mid := fun e => e 9 = .int m ∧ e 11 = valOfBitList (List.ofFn s) ∧
                  e 15 = valOfBitList bsJ)
                (B₁ := 10 * B)
                (fun e ⟨⟨h3, _, _, _, h13⟩, _⟩ => by
                  simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h3, h13]; omega)
                (fun e ⟨⟨h3, _, h9, h11, h13⟩, _⟩ =>
                  ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], by
                    simp only [envSet_self, evalExpr, h3, h13, valOfHist, valOfList, Int.toNat_natCast]
                    exact valOfList_getD valOfBitList fullHist j hjlen⟩)
                hiteLen)
              (by omega))
            (fun e ⟨⟨_, h6, _, _, h13⟩, hcond⟩ => by
              have hc := (evalExpr_eLt_nat e 13 6 j offset h13 h6).1
              rw [hcond] at hc; simp [hjlt] at hc))
            (by omega)
        · have htakeNone : (fullHist.take offset)[j]? = none :=
            List.getElem?_eq_none (by simp; omega)
          refine detRun_cost_le (detRun_ite
            (Cg := 6 * B + 20) (Bt := 1) (Bf := 1)
            (fun e ⟨_, h6, _, _, h13⟩ => by
              have hc := (evalExpr_eLt_nat e 13 6 j offset h13 h6).2; omega)
            (fun e ⟨⟨_, h6, _, _, h13⟩, hcond⟩ => by
              have hc := (evalExpr_eLt_nat e 13 6 j offset h13 h6).1
              rw [hcond] at hc; simp [hjlt] at hc)
            (detRun_weaken (detRun_skip _) (fun _ h => h)
              (fun _ e _ ⟨⟨_, _, _, h11, _⟩, _⟩ _ => by
                simp only [selectOutcome, htakeNone]; exact h11)
              le_rfl))
            (by omega)
      refine detRun_cost_le (detRun_ite
        (Cg := 2 * B + 12) (Bt := 1) (Bf := 68 * B)
        (fun e ⟨_, _, _, _, h12⟩ => by
          simp only [evalExpr_cost_eq, evalExpr_cost_var, evalExpr_cost_const,
            evalExpr_val_var, evalExpr_val_const, h12, h0c, h0b]; omega)
        (fun e ⟨⟨_, _, _, _, h12⟩, hcond⟩ => by
          simp only [evalExpr, h12, optNatVal, valOfNat] at hcond
          split_ifs at hcond with heq
          · injection heq with hz; omega
          · simp at hcond)
        (detRun_cost_le
          (detRun_assign_seq
            (Mid := fun e => e 3 = valOfHist fullHist ∧ e 6 = .int offset ∧ e 9 = .int m ∧
              e 11 = valOfBitList (List.ofFn s) ∧ e 13 = .int j)
            (B₁ := 2 * B + 12)
            (fun e ⟨⟨_, _, _, _, h12⟩, _⟩ => by
              simp only [evalExpr_cost_sub, evalExpr_cost_var, evalExpr_cost_const,
                evalExpr_val_var, evalExpr_val_const, h12, h1c, h1b]; omega)
            (fun e ⟨⟨h3, h6, h9, h11, h12⟩, _⟩ =>
              ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)], by
                simp only [envSet_self, evalExpr, h12, optNatVal, valOfNat, Nat.cast_add, Nat.cast_one]
                congr 1; omega⟩)
            hinner)
          (by omega)))
        (by omega)

/-- Evaluates a `.feed` node (`env 7`), appending its gate list to `env 1` and incrementing
`env 6`. Preserves registers `3, 4, 5`. -/
private def evalFeedNodeProg : DetProg :=
  seqL [
    .assign 9 (.get (.var 7) (.const 1)),
    .assign 10 (.get (.var 7) (.const 4)),
    .assign 11 (.get (.var 3) (.var 6)),
    .ite (.eq (.get (.var 10) (.const 0)) (.const 0))
      (seqL [
        .assign 12 (.get (.var 10) (.const 2)),
        selectOutcomeProg,
        .assign 20 (.get (.var 10) (.const 1)),
        evalCGatesProg
      ])
      (seqL [
        .assign 12 (.get (.var 10) (.const 4)),
        selectOutcomeProg,
        evalExtCorrProg
      ]),
    .assign 1 (.push (.var 1) (.var 14)),
    .assign 6 (.add (.var 6) (.const 1))
  ]

private lemma evalFeedNodeProg_mods :
    ∀ r ∈ evalFeedNodeProg.mods, r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 5 := by
  intro r hr
  simp only [evalFeedNodeProg, seqL, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · rcases h with (h | h | h | h) | (h | h | h)
    · omega
    · have := selectOutcomeProg_mods r h; omega
    · omega
    · have := evalCGatesProg_mods h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
    · omega
    · have := selectOutcomeProg_mods r h; omega
    · have := evalExtCorrProg_mods r h; omega
  · omega
  · omega

private lemma bitLen_selectOutcome_le {m : ℕ} (dep : Option ℕ) (fullHist : List (List Bool))
    (offset : ℕ) (hoff : offset < fullHist.length) (hlen : (fullHist[offset]'hoff).length = m)
    (B : ℕ) (hHistB : (valOfHist fullHist).bitLen ≤ 4 * B) :
    (valOfBitList (List.ofFn (selectOutcome dep (fullHist.take offset)
      (bitsOfListD m (fullHist[offset]'hoff) (fun _ => false))))).bitLen ≤ 4 * B := by
  set s := bitsOfListD m (fullHist[offset]'hoff) (fun _ => false)
  have hsB : (valOfBitList (List.ofFn s)).bitLen ≤ 4 * B := by
    rw [list_ofFn_bitsOfListD hlen]
    have h1 := bitLen_getElem_of_arr_le (fullHist.map valOfBitList) offset (4 * B) hHistB (by simpa)
    rw [List.getElem_map] at h1
    exact h1
  cases dep with
  | none => exact hsB
  | some j =>
      by_cases hjlt : j < offset
      · have hjlen : j < fullHist.length := lt_trans hjlt hoff
        have htake : (fullHist.take offset)[j]? = some (fullHist[j]'hjlen) := by
          rw [List.getElem?_take_of_lt hjlt, List.getElem?_eq_getElem hjlen]
        simp only [selectOutcome, htake]
        by_cases hjm : (fullHist[j]'hjlen).length = m
        · rw [list_ofFn_bitsOfListD hjm]
          have h1 := bitLen_getElem_of_arr_le (fullHist.map valOfBitList) j (4 * B) hHistB (by simpa)
          rw [List.getElem_map] at h1
          exact h1
        · simp only [bitsOfListD, dif_neg hjm]; exact hsB
      · have htake : (fullHist.take offset)[j]? = none := List.getElem?_eq_none (by simp; omega)
        simp only [selectOutcome, htake]; exact hsB

private lemma evalFeedNodeProg_spec {ι : Type*} [DecidableEq ι] (w : ι → ℕ)
    (hw : Function.Injective w) {m : ℕ} (r o : Fin m → ι) (rule : FeedRule ι m)
    (fullHist : List (List Bool)) (offset : ℕ) (emitted : List (List (Gate ι)))
    (B : ℕ) (hB4 : 4 ≤ B)
    (hNodeB : (descValOf w (.feed m r o rule)).bitLen ≤ B)
    (hHistB : (valOfHist fullHist).bitLen ≤ 4 * B)
    (hoff : offset < fullHist.length) (hoffB : offset ≤ B)
    (hlen : (fullHist[offset]'hoff).length = m)
    (hEmB : (gateListsValOf w emitted).bitLen ≤ 30005 * B ^ 7) :
    let s := bitsOfListD m (fullHist.getD offset []) (fun _ => false)
    let act := rule.eval (fullHist.take offset) s
    (gateListValOf w act).bitLen ≤ 30001 * B ^ 6 ∧
    DetRun evalFeedNodeProg
      (fun env =>
        env 1 = gateListsValOf w emitted ∧ env 3 = valOfHist fullHist ∧
        env 6 = .int offset ∧ env 7 = descValOf w (.feed m r o rule))
      (fun env' =>
        env' 1 = gateListsValOf w (emitted ++ [act]) ∧ env' 6 = .int (offset + 1 : ℕ))
      (90000 * B ^ 7) := by
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h0b : (Val.int 0).bitLen = 2 := by decide
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have h2c : ((2 : ℤ).natAbs.size + 2) = 4 := by decide
  have h2b : (Val.int 2).bitLen = 4 := by decide
  have h4c : ((4 : ℤ).natAbs.size + 2) = 5 := by decide
  have h4b : (Val.int 4).bitLen = 5 := by decide
  have hgetD : fullHist.getD offset [] = fullHist[offset]'hoff := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff]
  set s : Bits (Fin m) := bitsOfListD m (fullHist.getD offset []) (fun _ => false)
  set act := rule.eval (fullHist.take offset) s
  have hsEq : List.ofFn s = fullHist[offset]'hoff := by
    dsimp only [s]; rw [hgetD]; exact list_ofFn_bitsOfListD hlen _
  have hoffBit : (Val.int offset).bitLen ≤ B + 2 := bitLen_int_nat_le hoffB
  set nList : List Val := [
    .int 1, valOfNat m,
    valOfFinVec (fun i => valOfNat (w (r i))) id,
    valOfFinVec (fun i => valOfNat (w (o i))) id,
    feedRuleValOf w rule
  ]
  have hnEq : descValOf w (.feed m r o rule) = .arr nList := rfl
  have hnLen : nList.length = 5 := rfl
  have hnArrB : (Val.arr nList).bitLen ≤ B := hnEq ▸ hNodeB
  have hrVecB : (valOfFinVec (fun i => valOfNat (w (r i))) id).bitLen ≤ B :=
    bitLen_getElem_of_arr_le nList 2 B hnArrB (by rw [hnLen]; decide)
  have hmB : m ≤ B := by
    have := length_le_bitLen_of_arr ((List.ofFn (id : Fin m → Fin m)).map fun i => valOfNat (w (r i)))
    simp only [List.length_map, List.length_ofFn] at this
    exact le_trans this hrVecB
  have hRuleB : (feedRuleValOf w rule).bitLen ≤ B :=
    bitLen_getElem_of_arr_le nList 4 B hnArrB (by rw [hnLen]; decide)
  -- First prove both the act bitLen bound and the branch `DetRun` by cases on `rule`
  have hbranchAndB : (gateListValOf w act).bitLen ≤ 30001 * B ^ 6 ∧
      DetRun
        (.ite (.eq (.get (.var 10) (.const 0)) (.const 0))
          (seqL [
            .assign 12 (.get (.var 10) (.const 2)),
            selectOutcomeProg,
            .assign 20 (.get (.var 10) (.const 1)),
            evalCGatesProg
          ])
          (seqL [
            .assign 12 (.get (.var 10) (.const 4)),
            selectOutcomeProg,
            evalExtCorrProg
          ]))
        (fun e => e 1 = gateListsValOf w emitted ∧ e 3 = valOfHist fullHist ∧
          e 6 = .int offset ∧ e 9 = .int m ∧ e 10 = feedRuleValOf w rule ∧
          e 11 = valOfBitList (List.ofFn s))
        (fun e' => e' 1 = gateListsValOf w emitted ∧ e' 6 = .int offset ∧
          e' 14 = gateListValOf w act)
        (32000 * B ^ 6) := by
    cases rule with
    | form cs dep =>
        set sEff := selectOutcome dep (fullHist.take offset) s
        set fList : List Val := [.int 0, valOfList (cgateValOf w Fin.val) cs, optNatVal dep]
        have hfEq : feedRuleValOf w (.form cs dep) = .arr fList := rfl
        have hfLen : fList.length = 3 := rfl
        have hfArrB : (Val.arr fList).bitLen ≤ B := hfEq ▸ hRuleB
        have hCsB : (valOfList (cgateValOf w Fin.val) cs).bitLen ≤ B :=
          bitLen_getElem_of_arr_le fList 1 B hfArrB (by rw [hfLen]; decide)
        have hDepB : (optNatVal dep).bitLen ≤ B :=
          bitLen_getElem_of_arr_le fList 2 B hfArrB (by rw [hfLen]; decide)
        have hActB : (gateListValOf w act).bitLen ≤ 30001 * B ^ 6 := by
          have h1 := le_trans (bitLen_gateListValOf_selG_le w Fin.val cs sEff) hCsB
          have ⟨hb2, hb3, hb4, hb5, hb6, _⟩ := poly_step_le B hB4
          exact le_trans h1 (by omega)
        refine ⟨hActB, ?_⟩
        have hSelB : (valOfBitList (List.ofFn sEff)).bitLen ≤ 4 * B := by
          simpa only [sEff, s, hgetD] using bitLen_selectOutcome_le dep fullHist offset hoff hlen B hHistB
        have hmatch : ∀ x : Fin m, ∃ hlt : x.1 < (List.ofFn sEff).length, (List.ofFn sEff)[x.1]'hlt = sEff x :=
          fun x => ⟨by simp, by simp⟩
        have hsel := detRun_frame
          (selectOutcomeProg_spec dep fullHist offset s B hB4 hHistB hoff hoffB hmB hDepB)
          (F := fun e => e 1 = gateListsValOf w emitted ∧ e 6 = .int offset ∧
            e 10 = feedRuleValOf w (.form cs dep))
          (fun e e' hfr ⟨h1, h6, h10⟩ =>
            ⟨by rw [hfr 1 (fun h => by have := selectOutcomeProg_mods 1 h; omega), h1],
             by rw [hfr 6 (fun h => by have := selectOutcomeProg_mods 6 h; omega), h6],
             by rw [hfr 10 (fun h => by have := selectOutcomeProg_mods 10 h; omega), h10]⟩)
        have hcg := detRun_frame
          (evalCGatesProg_spec w Fin.val cs (List.ofFn sEff) sEff hmatch B hB4 hCsB hSelB)
          (F := fun e => e 1 = gateListsValOf w emitted ∧ e 6 = .int offset)
          (fun e e' hfr ⟨h1, h6⟩ =>
            ⟨by rw [hfr 1 (fun h => by have := evalCGatesProg_mods h; simp at this), h1],
             by rw [hfr 6 (fun h => by have := evalCGatesProg_mods h; simp at this), h6]⟩)
        refine detRun_cost_le (detRun_ite
          (Cg := 4 * B + 20) (Bt := 2500 * B ^ 3) (Bf := 1)
          (fun e ⟨_, _, _, _, h10, _⟩ => by
            have hv0 : (evalExpr e (.get (.var 10) (.const 0))).1 = .int 0 := by
              simp [evalExpr, h10, feedRuleValOf]
            simp only [evalExpr_cost_eq, evalExpr_cost_get, evalExpr_cost_var,
              evalExpr_cost_const, evalExpr_val_var, evalExpr_val_const, h10, hv0, h0c, h0b]; omega)
          (detRun_weaken
            (detRun_assign_seq
              (Mid := fun e =>
                (e 3 = valOfHist fullHist ∧ e 6 = .int offset ∧ e 9 = .int m ∧
                  e 11 = valOfBitList (List.ofFn s) ∧ e 12 = optNatVal dep) ∧
                (e 1 = gateListsValOf w emitted ∧ e 6 = .int offset ∧
                  e 10 = feedRuleValOf w (.form cs dep)))
              (B₁ := 2 * B + 20)
              (fun e ⟨⟨_, _, _, _, h10, _⟩, _⟩ => by
                simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
                  evalExpr_val_var, evalExpr_val_const, h10, h2c, h2b]; omega)
              (fun e ⟨⟨h1, h3, h6, h9, h10, h11⟩, _⟩ =>
                ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by simp [envSet_self, evalExpr, h10, feedRuleValOf]⟩,
                 ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)]⟩⟩)
              (detRun_seq hsel
                (detRun_assign_seq
                  (Mid := fun e =>
                    (e 20 = valOfList (cgateValOf w Fin.val) cs ∧ e 11 = valOfBitList (List.ofFn sEff)) ∧
                    (e 1 = gateListsValOf w emitted ∧ e 6 = .int offset))
                  (B₁ := 2 * B + 20)
                  (fun e ⟨_, _, _, h10⟩ => by
                    simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
                      evalExpr_val_var, evalExpr_val_const, h10, h1c, h1b]; omega)
                  (fun e ⟨h11, h1, h6, h10⟩ =>
                    ⟨⟨by simp [envSet_self, evalExpr, h10, feedRuleValOf],
                      by rwa [envSet_ne _ (by decide)]⟩,
                     ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩⟩)
                  hcg)))
            (fun _ h => h) (fun _ _ _ ⟨h14, h1, h6⟩ _ => ⟨h1, h6, h14⟩) (by
              have ⟨hb2, hb3, _, _, _, _⟩ := poly_step_le B hB4; omega))
          (fun e ⟨⟨_, _, _, _, h10, _⟩, hcond⟩ => by
            simp [evalExpr, h10, feedRuleValOf] at hcond))
          (by
            have ⟨hb2, hb3, hb4, hb5, hb6, _⟩ := poly_step_le B hB4; omega)
    | extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep =>
        set sEff := selectOutcome dep (fullHist.take offset) s
        set eList : List Val := [
          .int 1, valOfNat Lr, valOfNat Lc, valOfNat Lin, optNatVal dep,
          valOfFinVec (fun idx => valOfNat (w (g (Prop21.eIn Lr Lin idx)))) id,
          valOfFinVec (fun i => valOfNat (w (lab i))) id,
          valOfFinVec (fun idx => valOfNat (w (ec (Prop21.bitsEquivFin Lc idx)))) id,
          valOfFinVec (fun idx => valOfNat (w (W (Prop21.eOut Lc (m + 1) idx)))) id,
          valOfNat (w acc),
          valOfFinVec (fun k => valOfNat (w (c k))) id,
          valOfNat (w c₀),
          valOfFinVec (fun k => valOfNat (w (o k))) id,
          valOfFinVec (fun idx => valOfZMod2Mat (Q (Prop21.bitsEquivFin (Lr + Lc + Lin) idx))) id
        ]
        have heEq : feedRuleValOf w (.extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep) = .arr eList := rfl
        have heLen : eList.length = 14 := rfl
        have heArrB : (Val.arr eList).bitLen ≤ B := heEq ▸ hRuleB
        have hDepB : (optNatVal dep).bitLen ≤ B :=
          bitLen_getElem_of_arr_le eList 4 B heArrB (by rw [heLen]; decide)
        have hSelB : (valOfBitList (List.ofFn sEff)).bitLen ≤ 4 * B := by
          simpa only [sEff, s, hgetD] using bitLen_selectOutcome_le dep fullHist offset hoff hlen B hHistB
        have hActB : (gateListValOf w act).bitLen ≤ 30001 * B ^ 6 :=
          bitLen_gateListValOf_extCorr_le w hw g lab ec W acc c c₀ o Q dep sEff B hB4 hmB hRuleB hSelB
        refine ⟨hActB, ?_⟩
        have hsel := detRun_frame
          (selectOutcomeProg_spec dep fullHist offset s B hB4 hHistB hoff hoffB hmB hDepB)
          (F := fun e => e 1 = gateListsValOf w emitted ∧ e 6 = .int offset ∧
            e 9 = .int m ∧ e 10 = feedRuleValOf w (.extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep))
          (fun e e' hfr ⟨h1, h6, h9, h10⟩ =>
            ⟨by rw [hfr 1 (fun h => by have := selectOutcomeProg_mods 1 h; omega), h1],
             by rw [hfr 6 (fun h => by have := selectOutcomeProg_mods 6 h; omega), h6],
             by rw [hfr 9 (fun h => by have := selectOutcomeProg_mods 9 h; omega), h9],
             by rw [hfr 10 (fun h => by have := selectOutcomeProg_mods 10 h; omega), h10]⟩)
        have hext := detRun_frame
          (evalExtCorrProg_spec w hw g lab ec W acc c c₀ o Q dep sEff B hB4 hRuleB hSelB)
          (F := fun e => e 1 = gateListsValOf w emitted ∧ e 6 = .int offset)
          (fun e e' hfr ⟨h1, h6⟩ =>
            ⟨by rw [hfr 1 (fun h => by have := evalExtCorrProg_mods 1 h; omega), h1],
             by rw [hfr 6 (fun h => by have := evalExtCorrProg_mods 6 h; omega), h6]⟩)
        refine detRun_cost_le (detRun_ite
          (Cg := 4 * B + 20) (Bt := 1) (Bf := 31000 * B ^ 6)
          (fun e ⟨_, _, _, _, h10, _⟩ => by
            have hv0 : (evalExpr e (.get (.var 10) (.const 0))).1 = .int 1 := by
              simp [evalExpr, h10, feedRuleValOf]
            simp only [evalExpr_cost_eq, evalExpr_cost_get, evalExpr_cost_var,
              evalExpr_cost_const, evalExpr_val_var, evalExpr_val_const, h10, hv0, h0c, h0b, h1b]; omega)
          (fun e ⟨⟨_, _, _, _, h10, _⟩, hcond⟩ => by
            simp [evalExpr, h10, feedRuleValOf] at hcond)
          (detRun_weaken
            (detRun_assign_seq
              (Mid := fun e =>
                (e 3 = valOfHist fullHist ∧ e 6 = .int offset ∧ e 9 = .int m ∧
                  e 11 = valOfBitList (List.ofFn s) ∧ e 12 = optNatVal dep) ∧
                (e 1 = gateListsValOf w emitted ∧ e 6 = .int offset ∧ e 9 = .int m ∧
                  e 10 = feedRuleValOf w (.extCorr Lr Lc Lin g lab ec W acc c c₀ o Q dep)))
              (B₁ := 2 * B + 20)
              (fun e ⟨⟨_, _, _, _, h10, _⟩, _⟩ => by
                simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
                  evalExpr_val_var, evalExpr_val_const, h10, h4c, h4b]; omega)
              (fun e ⟨⟨h1, h3, h6, h9, h10, h11⟩, _⟩ =>
                ⟨⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by simp [envSet_self, evalExpr, h10, feedRuleValOf]⟩,
                 ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                  by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩⟩)
              (detRun_seq
                (detRun_weaken hsel (fun _ h => h)
                  (fun _ _ _ ⟨h11, h1, h6, h9, h10⟩ _ => ⟨⟨h9, h10, h11⟩, ⟨h1, h6⟩⟩) le_rfl)
                hext))
            (fun _ h => h) (fun _ _ _ ⟨h14, h1, h6⟩ _ => ⟨h1, h6, h14⟩) (by
              have ⟨hb2, hb3, hb4, hb5, hb6, _⟩ := poly_step_le B hB4; omega)))
          (by
            have ⟨hb2, hb3, hb4, hb5, hb6, _⟩ := poly_step_le B hB4; omega)
  obtain ⟨hActB, hbranch⟩ := hbranchAndB
  refine ⟨hActB, ?_⟩
  unfold evalFeedNodeProg seqL
  refine detRun_weaken
    (detRun_assign_seq
      (Mid := fun e => e 1 = gateListsValOf w emitted ∧ e 3 = valOfHist fullHist ∧
        e 6 = .int offset ∧ e 7 = descValOf w (.feed m r o rule) ∧ e 9 = .int m)
      (B₁ := 2 * B + 20)
      (fun e ⟨_, _, _, h7⟩ => by
        simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
          evalExpr_val_var, evalExpr_val_const, h7, h1c, h1b]; omega)
      (fun e ⟨h1, h3, h6, h7⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by simp [envSet_self, evalExpr, h7, descValOf, valOfNat]⟩)
      (detRun_assign_seq
        (Mid := fun e => e 1 = gateListsValOf w emitted ∧ e 3 = valOfHist fullHist ∧
          e 6 = .int offset ∧ e 9 = .int m ∧ e 10 = feedRuleValOf w rule)
        (B₁ := 2 * B + 20)
        (fun e ⟨_, _, _, h7, _⟩ => by
          simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
            evalExpr_val_var, evalExpr_val_const, h7, h4c, h4b]; omega)
        (fun e ⟨h1, h3, h6, h7, h9⟩ =>
          ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
           by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
           by simp [envSet_self, evalExpr, h7, descValOf]⟩)
        (detRun_assign_seq
          (Mid := fun e => e 1 = gateListsValOf w emitted ∧ e 3 = valOfHist fullHist ∧
            e 6 = .int offset ∧ e 9 = .int m ∧ e 10 = feedRuleValOf w rule ∧
            e 11 = valOfBitList (List.ofFn s))
          (B₁ := 10 * B + 10)
          (fun e ⟨_, h3, h6, _, _⟩ => by
            simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h3, h6]; omega)
          (fun e ⟨h1, h3, h6, h9, h10⟩ =>
            ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
             by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
             by rwa [envSet_ne _ (by decide)], by
              simp only [envSet_self, evalExpr, h3, h6, valOfHist, valOfList, Int.toNat_natCast]
              rw [valOfList_getD valOfBitList fullHist offset hoff, hsEq]⟩)
          (detRun_seq hbranch
            (detRun_assign_seq
              (Mid := fun e => e 1 = gateListsValOf w (emitted ++ [act]) ∧ e 6 = .int offset)
              (B₁ := 80000 * B ^ 7)
              (fun e ⟨h1, _, h14⟩ => by
                simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h1, h14]
                have ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩ := poly_step_le B hB4
                omega)
              (fun e ⟨h1, h6, h14⟩ =>
                ⟨by simp [envSet_self, evalExpr, h1, h14, gateListsValOf, valOfList],
                 by rwa [envSet_ne _ (by decide)]⟩)
              (detRun_assign 6 (.add (.var 6) (.const 1)) _ _ (2 * B + 12)
                (fun e ⟨_, h6⟩ => by
                  simp only [evalExpr_cost_add, evalExpr_cost_var, evalExpr_cost_const,
                    evalExpr_val_var, evalExpr_val_const, h6, h1c, h1b]; omega)
                (fun e ⟨h1, h6⟩ =>
                  ⟨by rwa [envSet_ne _ (by decide)],
                   by simp only [envSet_self, evalExpr, h6]; congr 1⟩)))))))
    (fun _ h => h) (fun _ _ _ h _ => h) (by
      have ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩ := poly_step_le B hB4
      omega)

/-- Evaluates a `.tele` node (`env 7`), appending its gate list to `env 1` and incrementing
`env 6`. Preserves registers `3, 4, 5`. -/
private def evalTeleNodeProg : DetProg :=
  seqL [
    .assign 11 (.get (.var 3) (.var 6)),
    .assign 20 (.get (.var 7) (.const 5)),
    evalCGatesProg,
    .assign 1 (.push (.var 1) (.var 14)),
    .assign 6 (.add (.var 6) (.const 1))
  ]

private lemma evalTeleNodeProg_mods :
    ∀ r ∈ evalTeleNodeProg.mods, r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 5 := by
  intro r hr
  simp only [evalTeleNodeProg, seqL, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with h | h | h | h | h
  · omega
  · omega
  · have := evalCGatesProg_mods h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  · omega
  · omega

private lemma evalTeleNodeProg_spec {ι : Type*} (w : ι → ℕ) {m : ℕ}
    (a r o : Fin m → ι) (cs : List (CGate ι (Fin m ⊕ Fin m)))
    (fullHist : List (List Bool)) (offset : ℕ) (emitted : List (List (Gate ι)))
    (B : ℕ) (hB4 : 4 ≤ B)
    (hNodeB : (descValOf w (.tele m a r o cs)).bitLen ≤ B)
    (hHistB : (valOfHist fullHist).bitLen ≤ 4 * B)
    (hoff : offset < fullHist.length) (hoffB : offset ≤ B)
    (hlen : (fullHist[offset]'hoff).length = 2 * m)
    (hEmB : (gateListsValOf w emitted).bitLen ≤ 30005 * B ^ 7) :
    let bs := fullHist.getD offset []
    let rT : Bits (Fin m ⊕ Fin m) := fun x => bs.getD (sumFinIdx m x) false
    let act := selG cs rT
    (gateListValOf w act).bitLen ≤ 30001 * B ^ 6 ∧
    DetRun evalTeleNodeProg
      (fun env =>
        env 1 = gateListsValOf w emitted ∧ env 3 = valOfHist fullHist ∧
        env 6 = .int offset ∧ env 7 = descValOf w (.tele m a r o cs))
      (fun env' =>
        env' 1 = gateListsValOf w (emitted ++ [act]) ∧ env' 6 = .int (offset + 1 : ℕ))
      (90000 * B ^ 7) := by
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have h5c : ((5 : ℤ).natAbs.size + 2) = 5 := by decide
  have h5b : (Val.int 5).bitLen = 5 := by decide
  have hgetD : fullHist.getD offset [] = fullHist[offset]'hoff := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff]
  set bs := fullHist.getD offset []
  set rT : Bits (Fin m ⊕ Fin m) := fun x => bs.getD (sumFinIdx m x) false
  set act := selG cs rT
  have hoffBit : (Val.int offset).bitLen ≤ B + 2 := bitLen_int_nat_le hoffB
  set tList : List Val := [
    .int 2, valOfNat m,
    valOfFinVec (fun i => valOfNat (w (a i))) id,
    valOfFinVec (fun i => valOfNat (w (r i))) id,
    valOfFinVec (fun i => valOfNat (w (o i))) id,
    valOfList (cgateValOf w (sumFinIdx m)) cs
  ]
  have htEq : descValOf w (.tele m a r o cs) = .arr tList := rfl
  have htLen : tList.length = 6 := rfl
  have htArrB : (Val.arr tList).bitLen ≤ B := htEq ▸ hNodeB
  have hCsB : (valOfList (cgateValOf w (sumFinIdx m)) cs).bitLen ≤ B :=
    bitLen_getElem_of_arr_le tList 5 B htArrB (by rw [htLen]; decide)
  have hBsB : (valOfBitList bs).bitLen ≤ 4 * B := by
    rw [show bs = fullHist[offset]'hoff from hgetD]
    have h1 := bitLen_getElem_of_arr_le (fullHist.map valOfBitList) offset (4 * B) hHistB (by simpa)
    rw [List.getElem_map] at h1
    exact h1
  have hActB : (gateListValOf w act).bitLen ≤ 30001 * B ^ 6 := by
    have h1 := le_trans (bitLen_gateListValOf_selG_le w (sumFinIdx m) cs rT) hCsB
    have ⟨hb2, hb3, hb4, hb5, hb6, _⟩ := poly_step_le B hB4
    exact le_trans h1 (by omega)
  refine ⟨hActB, ?_⟩
  have hmatch : ∀ x : Fin m ⊕ Fin m, ∃ hlt : sumFinIdx m x < bs.length, bs[sumFinIdx m x]'hlt = rT x := by
    intro x
    have hlt : sumFinIdx m x < bs.length := by
      rw [show bs = fullHist[offset]'hoff from hgetD, hlen]; exact sumFinIdx_lt x
    exact ⟨hlt, by simp [rT, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]⟩
  have hcg := detRun_frame
    (evalCGatesProg_spec w (sumFinIdx m) cs bs rT hmatch B hB4 hCsB hBsB)
    (F := fun e => e 1 = gateListsValOf w emitted ∧ e 6 = .int offset)
    (fun e e' hfr ⟨h1, h6⟩ =>
      ⟨by rw [hfr 1 (fun h => by have := evalCGatesProg_mods h; simp at this), h1],
       by rw [hfr 6 (fun h => by have := evalCGatesProg_mods h; simp at this), h6]⟩)
  unfold evalTeleNodeProg seqL
  refine detRun_weaken
    (detRun_assign_seq
      (Mid := fun e => e 1 = gateListsValOf w emitted ∧ e 6 = .int offset ∧
        e 7 = descValOf w (.tele m a r o cs) ∧ e 11 = valOfBitList bs)
      (B₁ := 10 * B + 10)
      (fun e ⟨_, h3, h6, _⟩ => by
        simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_val_var, h3, h6]; omega)
      (fun e ⟨h1, h3, h6, h7⟩ =>
        ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
         by rwa [envSet_ne _ (by decide)], by
          simp only [envSet_self, evalExpr, h3, h6, valOfHist, valOfList, Int.toNat_natCast]
          rw [valOfList_getD valOfBitList fullHist offset hoff, ← hgetD]⟩)
      (detRun_assign_seq
        (Mid := fun e =>
          (e 20 = valOfList (cgateValOf w (sumFinIdx m)) cs ∧ e 11 = valOfBitList bs) ∧
          (e 1 = gateListsValOf w emitted ∧ e 6 = .int offset))
        (B₁ := 2 * B + 20)
        (fun e ⟨_, _, h7, _⟩ => by
          simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
            evalExpr_val_var, evalExpr_val_const, h7, h5c, h5b]; omega)
        (fun e ⟨h1, h6, h7, h11⟩ =>
          ⟨⟨by simp [envSet_self, evalExpr, h7, descValOf], by rwa [envSet_ne _ (by decide)]⟩,
           ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩⟩)
        (detRun_seq hcg
          (detRun_assign_seq
            (Mid := fun e => e 1 = gateListsValOf w (emitted ++ [act]) ∧ e 6 = .int offset)
            (B₁ := 80000 * B ^ 7)
            (fun e ⟨h14, h1, _⟩ => by
              change e 14 = gateListValOf w act at h14
              simp only [evalExpr_cost_push, evalExpr_cost_var, evalExpr_val_var, h1, h14]
              have ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩ := poly_step_le B hB4
              omega)
            (fun e ⟨h14, h1, h6⟩ =>
              ⟨by simp [envSet_self, evalExpr, h1, h14, gateListsValOf, valOfList, act],
               by rwa [envSet_ne _ (by decide)]⟩)
            (detRun_assign 6 (.add (.var 6) (.const 1)) _ _ (2 * B + 12)
              (fun e ⟨_, h6⟩ => by
                simp only [evalExpr_cost_add, evalExpr_cost_var, evalExpr_cost_const,
                  evalExpr_val_var, evalExpr_val_const, h6, h1c, h1b]; omega)
              (fun e ⟨h1, h6⟩ =>
                ⟨by rwa [envSet_ne _ (by decide)],
                 by simp only [envSet_self, evalExpr, h6]; congr 1⟩))))))
    (fun _ h => h) (fun _ _ _ h _ => h) (by
      have ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩ := poly_step_le B hB4
      omega)

/-- ONE finite deterministic `BitWhile` program evaluating every measurement site's correction
gate list for ANY `CompilerOutput N` and `FullRecord d.desc`.
Input register `0`: `fullReqVal (outputVal d) fr`.
Output register `1`: `gateListsVal fr.allActions`. -/
def evalFullRecordProg : DetProg :=
  seqL [
    .assign 2 (.get (.var 0) (.const 0)),
    .assign 3 (.get (.var 0) (.const 1)),
    .assign 1 .emptyArr,
    .assign 4 (.push .emptyArr (.get (.var 2) (.const 3))),
    .assign 5 (.const 1),
    .assign 6 (.const 0),
    .while (.le (.const 1) (.var 5)) (seqL [
      popStkProg 4 5 7,
      .assign 8 (.get (.var 7) (.const 0)),
      .ite (.eq (.var 8) (.const 0)) .skip
        (.ite (.eq (.var 8) (.const 3)) (seqL [
          .assign 15 (.get (.var 7) (.const 2)),
          pushStkProg 4 5 15,
          .assign 15 (.get (.var 7) (.const 1)),
          pushStkProg 4 5 15
        ])
        (.ite (.eq (.var 8) (.const 1)) evalFeedNodeProg evalTeleNodeProg))
    ])
  ]

/-- Universal polynomial exponent for `evalFullRecordProg_spec`. -/
def k_eval : ℕ := 16

private def treeSizeOfVal : Val → ℕ
  | .arr [.int 3, v₁, v₂] => 1 + treeSizeOfVal v₁ + treeSizeOfVal v₂
  | _ => 1
termination_by v => v.bitLen
decreasing_by
  all_goals
    simp only [Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private lemma treeSizeOfVal_descValOf {ι : Type*} (w : ι → ℕ) (D : CircuitDesc ι) :
    treeSizeOfVal (descValOf w D) = D.treeSize := by
  induction D with
  | gates l => simp [descValOf, treeSizeOfVal, CircuitDesc.treeSize]
  | feed m r o rule => simp [descValOf, treeSizeOfVal, CircuitDesc.treeSize]
  | tele m a r o cs => simp [descValOf, treeSizeOfVal, CircuitDesc.treeSize]
  | seq D₁ D₂ ih₁ ih₂ =>
      simp only [descValOf, CircuitDesc.treeSize]
      rw [treeSizeOfVal, ih₁, ih₂]

private def evalActionsStack {ι : Type*} [DecidableEq ι] :
    List (CircuitDesc ι) → List (List Bool) → ℕ → List (List (Gate ι))
  | [], _, _ => []
  | D :: rest, fullHist, offset =>
      D.evalActionsAux fullHist offset ++
        evalActionsStack rest fullHist (offset + D.numSites)

private lemma length_le_treeSize_sum {ι : Type*} (live : List (CircuitDesc ι)) :
    live.length ≤ (live.map CircuitDesc.treeSize).sum := by
  induction live with
  | nil => simp
  | cons D rest ih =>
      have h1 : 1 ≤ D.treeSize := by cases D <;> simp [CircuitDesc.treeSize] <;> omega
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private lemma bitLen_descValOf_le_sum {ι : Type*} (w : ι → ℕ)
    {D : CircuitDesc ι} {live : List (CircuitDesc ι)} (hmem : D ∈ live) :
    (descValOf w D).bitLen ≤ ((live.map (descValOf w)).map fun x => 1 + x.bitLen).sum := by
  have hm : 1 + (descValOf w D).bitLen ∈ (live.map (descValOf w)).map fun x => 1 + x.bitLen :=
    List.mem_map.mpr ⟨descValOf w D, List.mem_map.mpr ⟨D, hmem, rfl⟩, rfl⟩
  have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hm
  omega

/-- Main theorem: ONE finite deterministic `BitWhile` program `evalFullRecordProg` evaluates
every measurement site's correction gate list from `fullReqVal (outputVal d) fr` in time
`polyBd k_eval (outputVal d).bitLen` (uniformly over ALL `N`, `d`, and `fr`). -/
theorem evalFullRecordProg_spec {N : ℕ} (d : CompilerOutput N) (fr : FullRecord d.desc) :
    BitWhile.Runs evalFullRecordProg (fullReqVal (outputVal d) fr)
      (gateListsVal fr.allActions) (BitWhile.polyBd k_eval (outputVal d).bitLen) := by
  set w : OutputWire d.n d.A_sz d.T_sz → ℕ := fun x => (wireIdx x).1
  have hw : Function.Injective w := wireIdx_val_inj
  set B : ℕ := (outputVal d).bitLen
  have hDescB : (descValOf w d.desc).bitLen ≤ B := bitLen_descVal_le_outputVal d
  have hB4 : 4 ≤ B := le_trans (bitLen_descValOf_pos w d.desc) hDescB
  have hTreeB : d.desc.treeSize ≤ B := le_trans (treeSize_le_bitLen_descValOf w d.desc) hDescB
  have hHistB : (valOfHist fr.hist).bitLen ≤ 4 * B :=
    le_trans (bitLen_valOfHist_le w fr) (Nat.mul_le_mul_left 4 hDescB)
  have h0c : ((0 : ℤ).natAbs.size + 2) = 2 := by decide
  have h0b : (Val.int 0).bitLen = 2 := by decide
  have h1c : ((1 : ℤ).natAbs.size + 2) = 3 := by decide
  have h1b : (Val.int 1).bitLen = 3 := by decide
  have h2c : ((2 : ℤ).natAbs.size + 2) = 4 := by decide
  have h2b : (Val.int 2).bitLen = 4 := by decide
  have h3c : ((3 : ℤ).natAbs.size + 2) = 4 := by decide
  have h3b : (Val.int 3).bitLen = 4 := by decide
  -- Loop invariant and deterministic variant for the outer traversal
  set LoopInv : (ℕ → Val) → Prop := fun env =>
    env 3 = valOfHist fr.hist ∧
    ∃ (emitted : List (List (Gate (OutputWire d.n d.A_sz d.T_sz))))
      (live : List (CircuitDesc (OutputWire d.n d.A_sz d.T_sz))) (siteIdx : ℕ),
      emitted ++ evalActionsStack live.reverse fr.hist siteIdx = fr.allActions ∧
      (fr.hist.drop siteIdx).map List.length = live.reverse.flatMap CircuitDesc.siteWidths ∧
      siteIdx + (live.map CircuitDesc.numSites).sum = d.desc.numSites ∧
      emitted.length = siteIdx ∧
      (∀ gs ∈ emitted, (gateListValOf w gs).bitLen ≤ 30001 * B ^ 6) ∧
      (live.map CircuitDesc.treeSize).sum ≤ B ∧
      ((live.map (descValOf w)).map fun x => 1 + x.bitLen).sum ≤ B + 1 ∧
      env 1 = gateListsValOf w emitted ∧
      StackInv (env 4) live.length (live.map (descValOf w)) B ∧
      env 5 = .int live.length ∧
      env 6 = .int siteIdx
  set Vout : (ℕ → Val) → ℕ := fun env =>
    match env 4, env 5 with
    | .arr xs, .int sp => ((xs.take sp.toNat).map treeSizeOfVal).sum
    | _, _ => 0
  have hVout_eq : ∀ (env : ℕ → Val) (live : List (CircuitDesc (OutputWire d.n d.A_sz d.T_sz))),
      StackInv (env 4) live.length (live.map (descValOf w)) B →
      env 5 = .int live.length →
      Vout env = (live.map CircuitDesc.treeSize).sum := by
    intro env live ⟨xs, h4, _, _, htake, _⟩ h5
    simp only [Vout, h4, h5, Int.toNat_natCast, htake, List.map_map, Function.comp_def,
      treeSizeOfVal_descValOf]
  have hcond_eval : ∀ (env : ℕ → Val) (sp : ℕ), env 5 = .int sp →
      (evalExpr env (.le (.const 1) (.var 5))).1.toBool = decide (1 ≤ sp) ∧
      (evalExpr env (.le (.const 1) (.var 5))).2 = 2 * (Val.int sp).bitLen + 6 := by
    intro env sp h5
    simp only [evalExpr, h5, h1c, h1b]
    constructor
    · split_ifs with h
      · have : 1 ≤ sp := by omega
        simp [this]
      · have : ¬ (1 ≤ sp) := by omega
        simp [this]
    · omega
  have hstkB : ∀ (live : List (CircuitDesc (OutputWire d.n d.A_sz d.T_sz))) (sv : Val),
      ((live.map (descValOf w)).map fun x => 1 + x.bitLen).sum ≤ B + 1 →
      StackInv sv live.length (live.map (descValOf w)) B →
      sv.bitLen ≤ 5 * B := by
    intro live sv hsum hS
    have h1 := StackInv.bitLen_le hS
    omega
  -- Prove one iteration of the outer while loop
  have hstep : DetSpecC
      (seqL [
        popStkProg 4 5 7,
        .assign 8 (.get (.var 7) (.const 0)),
        .ite (.eq (.var 8) (.const 0)) .skip
          (.ite (.eq (.var 8) (.const 3)) (seqL [
            .assign 15 (.get (.var 7) (.const 2)),
            pushStkProg 4 5 15,
            .assign 15 (.get (.var 7) (.const 1)),
            pushStkProg 4 5 15
          ])
          (.ite (.eq (.var 8) (.const 1)) evalFeedNodeProg evalTeleNodeProg))
      ])
      (fun env => LoopInv env ∧ (evalExpr env (.le (.const 1) (.var 5))).1.toBool = true)
      (fun env env' => LoopInv env' ∧ Vout env' < Vout env)
      (95000 * B ^ 7) := by
    intro env ⟨⟨h3, emitted, live, siteIdx, hEq, hDrop, hSites, hEmLen, hEmGate, hTreeSum, hSizeSum,
      h1, hStk, h5, h6⟩, hcond⟩
    have hsp1 : 1 ≤ live.length := by
      have hc := (hcond_eval env live.length h5).1
      rw [hcond] at hc; simpa using hc.symm
    have hne : live ≠ [] := by intro h; simp [h] at hsp1
    have hlive_eq : live = live.dropLast ++ [live.getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    generalize hrest_def : live.dropLast = rest at hlive_eq
    generalize htop_def : live.getLast hne = topD at hlive_eq
    subst hlive_eq
    have hVinit : Vout env = (rest.map CircuitDesc.treeSize).sum + topD.treeSize := by
      rw [hVout_eq env (rest ++ [topD]) hStk h5]
      simp [List.map_append, List.sum_append]
    have hrestLen : rest.length + 1 ≤ B := by
      have := length_le_treeSize_sum (rest ++ [topD])
      simp only [List.length_append, List.length_singleton] at this; omega
    have htopB : (descValOf w topD).bitLen ≤ B := by
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at hSizeSum
      omega
    have hrestSumB : ((rest.map (descValOf w)).map fun x => 1 + x.bitLen).sum ≤ B + 1 := by
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at hSizeSum
      omega
    have hEmBitLen : (gateListsValOf w emitted).bitLen ≤ 30005 * B ^ 7 := by
      have h1 := bitLen_valOfList_le (enc := gateListValOf w) (xs := emitted) (B := 30001 * B ^ 6) hEmGate
      have hlen : emitted.length ≤ B := by
        have := numSites_le_bitLen_descValOf w d.desc; omega
      have hmul : emitted.length * (1 + 30001 * B ^ 6) ≤ B * (1 + 30001 * B ^ 6) :=
        Nat.mul_le_mul_right _ hlen
      have hexp : B * (1 + 30001 * B ^ 6) = 30001 * B ^ 7 + B := by ring
      have ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩ := poly_step_le B hB4
      unfold gateListsValOf; omega
    have hsiteB : siteIdx ≤ B := by
      have := numSites_le_bitLen_descValOf w d.desc; omega
    -- Step 1: pop `topD` into reg 7
    have hpop : DetRun (popStkProg 4 5 7)
        (fun e => e 1 = gateListsValOf w emitted ∧ e 3 = valOfHist fr.hist ∧ e 6 = .int siteIdx ∧
          StackInv (e 4) (rest.length + 1) (rest.map (descValOf w) ++ [descValOf w topD]) B ∧
          e 5 = .int (rest.length + 1 : ℕ))
        (fun e => e 1 = gateListsValOf w emitted ∧ e 3 = valOfHist fr.hist ∧ e 6 = .int siteIdx ∧
          StackInv (e 4) rest.length (rest.map (descValOf w)) B ∧
          e 5 = .int rest.length ∧ e 7 = descValOf w topD)
        (40 * B + 100) := by
      refine detRun_weaken (detRun_frame
        (popStkProg_spec (rStk := 4) (rSp := 5) (rDst := 7) (by decide) (by decide) (by decide)
          (rest.map (descValOf w)) (descValOf w topD) B (5 * B)
          (fun sv hS => hstkB (rest ++ [topD]) sv hSizeSum (by simpa [List.map_append] using hS)))
        (F := fun e => e 1 = gateListsValOf w emitted ∧ e 3 = valOfHist fr.hist ∧ e 6 = .int siteIdx)
        (fun e e' hfr ⟨ha, hb, hc⟩ =>
          ⟨by rw [hfr 1 (fun h => by have := popStkProg_mods 4 5 7 h; simp at this), ha],
           by rw [hfr 3 (fun h => by have := popStkProg_mods 4 5 7 h; simp at this), hb],
           by rw [hfr 6 (fun h => by have := popStkProg_mods 4 5 7 h; simp at this), hc]⟩))
        (fun e ⟨ha, hb, hc, hS, hsp⟩ => ⟨⟨by simpa using hS, by simpa using hsp⟩, ⟨ha, hb, hc⟩⟩)
        (fun _ _ _ ⟨⟨hS, hsp, h7⟩, ⟨ha, hb, hc⟩⟩ _ => ⟨ha, hb, hc, by simpa using hS, by simpa using hsp, h7⟩)
        (by have hlen : (rest.map (descValOf w)).length ≤ B := by simp; omega
            omega)
    -- Step 2: dispatch on `topD` constructor
    set tagOf : CircuitDesc (OutputWire d.n d.A_sz d.T_sz) → ℕ := fun D =>
      match D with
      | .gates _ => 0 | .feed _ _ _ _ => 1 | .tele _ _ _ _ _ => 2 | .seq _ _ => 3
    have hdispatch : DetRun
        (.ite (.eq (.var 8) (.const 0)) .skip
          (.ite (.eq (.var 8) (.const 3)) (seqL [
            .assign 15 (.get (.var 7) (.const 2)),
            pushStkProg 4 5 15,
            .assign 15 (.get (.var 7) (.const 1)),
            pushStkProg 4 5 15
          ])
          (.ite (.eq (.var 8) (.const 1)) evalFeedNodeProg evalTeleNodeProg)))
        (fun e => e 1 = gateListsValOf w emitted ∧ e 3 = valOfHist fr.hist ∧ e 6 = .int siteIdx ∧
          StackInv (e 4) rest.length (rest.map (descValOf w)) B ∧
          e 5 = .int rest.length ∧ e 7 = descValOf w topD ∧ e 8 = .int (tagOf topD))
        (fun e' => LoopInv e' ∧ Vout e' < (rest.map CircuitDesc.treeSize).sum + topD.treeSize)
        (92000 * B ^ 7) := by
      cases topD with
      | gates l =>
          refine detRun_cost_le (detRun_ite
            (Cg := 20) (Bt := 1) (Bf := 1)
            (fun e ⟨_, _, _, _, _, _, h8⟩ => by
              simp only [evalExpr_cost_eq, evalExpr_cost_var, evalExpr_cost_const,
                evalExpr_val_var, evalExpr_val_const, h8, tagOf, Nat.cast_zero, h0c, h0b]; omega)
            (detRun_weaken (detRun_skip _) (fun _ h => h)
              (fun _ e _ ⟨⟨h1', h3', h6', hS, h5', _, _⟩, _⟩ _ => by
                refine ⟨⟨h3', emitted, rest, siteIdx, ?_, ?_, ?_, hEmLen, hEmGate, ?_, hrestSumB,
                  h1', hS, h5', h6'⟩, ?_⟩
                · simpa [evalActionsStack, CircuitDesc.evalActionsAux, CircuitDesc.numSites] using hEq
                · simpa [CircuitDesc.siteWidths] using hDrop
                · simpa [CircuitDesc.numSites] using hSites
                · simp only [List.map_append, List.map_singleton, List.sum_append,
                    List.sum_singleton, CircuitDesc.treeSize] at hTreeSum; omega
                · rw [hVout_eq e rest hS h5']; simp [CircuitDesc.treeSize])
              le_rfl)
            (fun e ⟨⟨_, _, _, _, _, _, h8⟩, hcond⟩ => by simp [evalExpr, h8, tagOf] at hcond))
            (by
              have ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩ := poly_step_le B hB4; omega)
      | seq D₁ D₂ =>
          have hseqSize : 8 + (descValOf w D₁).bitLen + (descValOf w D₂).bitLen =
              (descValOf w (.seq D₁ D₂)).bitLen := (bitLen_descValOf_seq w D₁ D₂).symm
          have hD1B : (descValOf w D₁).bitLen ≤ B := by omega
          have hD2B : (descValOf w D₂).bitLen ≤ B := by omega
          have hSum1 : (((rest ++ [D₂]).map (descValOf w)).map fun x => 1 + x.bitLen).sum ≤ B + 1 := by
            simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at hSizeSum ⊢
            omega
          have hSum2 : (((rest ++ [D₂, D₁]).map (descValOf w)).map fun x => 1 + x.bitLen).sum ≤ B + 1 := by
            simp only [List.map_append, List.map_cons, List.map_nil, List.map_singleton,
              List.sum_append, List.sum_cons, List.sum_nil, List.sum_singleton] at hSizeSum ⊢
            omega
          have h1T : 1 ≤ D₁.treeSize := by cases D₁ <;> simp [CircuitDesc.treeSize] <;> omega
          have h2T : 1 ≤ D₂.treeSize := by cases D₂ <;> simp [CircuitDesc.treeSize] <;> omega
          have hcap1 : rest.length + 1 ≤ B := by omega
          have hcap2 : rest.length + 2 ≤ B := by
            have hl := length_le_treeSize_sum rest
            simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
              CircuitDesc.treeSize] at hTreeSum
            omega
          have hpush1 := detRun_frame
            (pushStkProg_spec (rStk := 4) (rSp := 5) (rVal := 15) (by decide) (by decide) (by decide)
              (rest.map (descValOf w)) (descValOf w D₂) B (5 * B)
              (fun sv hS => hstkB rest sv hrestSumB (by simpa using hS)))
            (F := fun e => e 1 = gateListsValOf w emitted ∧ e 3 = valOfHist fr.hist ∧
              e 6 = .int siteIdx ∧ e 7 = descValOf w (.seq D₁ D₂))
            (fun e e' hfr ⟨ha, hb, hc, hd⟩ =>
              ⟨by rw [hfr 1 (fun h => by have := pushStkProg_mods 4 5 15 h; simp at this), ha],
               by rw [hfr 3 (fun h => by have := pushStkProg_mods 4 5 15 h; simp at this), hb],
               by rw [hfr 6 (fun h => by have := pushStkProg_mods 4 5 15 h; simp at this), hc],
               by rw [hfr 7 (fun h => by have := pushStkProg_mods 4 5 15 h; simp at this), hd]⟩)
          have hpush2 := detRun_frame
            (pushStkProg_spec (rStk := 4) (rSp := 5) (rVal := 15) (by decide) (by decide) (by decide)
              ((rest ++ [D₂]).map (descValOf w)) (descValOf w D₁) B (5 * B)
              (fun sv hS => hstkB (rest ++ [D₂]) sv hSum1 (by simpa using hS)))
            (F := fun e => e 1 = gateListsValOf w emitted ∧ e 3 = valOfHist fr.hist ∧
              e 6 = .int siteIdx)
            (fun e e' hfr ⟨ha, hb, hc⟩ =>
              ⟨by rw [hfr 1 (fun h => by have := pushStkProg_mods 4 5 15 h; simp at this), ha],
               by rw [hfr 3 (fun h => by have := pushStkProg_mods 4 5 15 h; simp at this), hb],
               by rw [hfr 6 (fun h => by have := pushStkProg_mods 4 5 15 h; simp at this), hc]⟩)
          have hseqBody : DetRun
              (seqL [
                .assign 15 (.get (.var 7) (.const 2)),
                pushStkProg 4 5 15,
                .assign 15 (.get (.var 7) (.const 1)),
                pushStkProg 4 5 15
              ])
              (fun e => e 1 = gateListsValOf w emitted ∧ e 3 = valOfHist fr.hist ∧ e 6 = .int siteIdx ∧
                StackInv (e 4) rest.length (rest.map (descValOf w)) B ∧
                e 5 = .int rest.length ∧ e 7 = descValOf w (.seq D₁ D₂))
              (fun e' => LoopInv e' ∧ Vout e' < (rest.map CircuitDesc.treeSize).sum + (CircuitDesc.seq D₁ D₂).treeSize)
              (200 * B + 200) := by
            unfold seqL
            refine detRun_weaken
              (detRun_assign_seq
                (Mid := fun e =>
                  (StackInv (e 4) (rest.map (descValOf w)).length (rest.map (descValOf w)) B ∧
                    e 5 = .int (rest.map (descValOf w)).length ∧ e 15 = descValOf w D₂) ∧
                  (e 1 = gateListsValOf w emitted ∧ e 3 = valOfHist fr.hist ∧
                    e 6 = .int siteIdx ∧ e 7 = descValOf w (.seq D₁ D₂)))
                (B₁ := 2 * B + 20)
                (fun e ⟨_, _, _, _, _, h7⟩ => by
                  simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
                    evalExpr_val_var, evalExpr_val_const, h7, h2c, h2b]; omega)
                (fun e ⟨h1', h3', h6', hS, h5', h7⟩ =>
                  ⟨⟨by rw [envSet_ne _ (by decide)]; simpa using hS,
                    by rw [envSet_ne _ (by decide)]; simpa using h5',
                    by simp [envSet_self, evalExpr, h7, descValOf]⟩,
                   ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                    by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)]⟩⟩)
                (detRun_seq hpush1
                  (detRun_assign_seq
                    (Mid := fun e =>
                      (StackInv (e 4) ((rest ++ [D₂]).map (descValOf w)).length
                          ((rest ++ [D₂]).map (descValOf w)) B ∧
                        e 5 = .int ((rest ++ [D₂]).map (descValOf w)).length ∧ e 15 = descValOf w D₁) ∧
                      (e 1 = gateListsValOf w emitted ∧ e 3 = valOfHist fr.hist ∧ e 6 = .int siteIdx))
                    (B₁ := 2 * B + 20)
                    (fun e ⟨_, _, _, _, h7⟩ => by
                      simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
                        evalExpr_val_var, evalExpr_val_const, h7, h1c, h1b]; omega)
                    (fun e ⟨⟨hS, h5'⟩, h1', h3', h6', h7⟩ =>
                      ⟨⟨by rw [envSet_ne _ (by decide)]
                           exact StackInv.mono_cap (by simpa [List.map_append] using hS) (by simp; omega),
                        by rw [envSet_ne _ (by decide)]; simpa [List.length_append] using h5',
                        by simp [envSet_self, evalExpr, h7, descValOf]⟩,
                       ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                        by rwa [envSet_ne _ (by decide)]⟩⟩)
                    hpush2)))
              (fun _ h => h)
              (fun _ e _ ⟨⟨hS, h5'⟩, h1', h3', h6'⟩ _ => by
                have hS' : StackInv (e 4) (rest ++ [D₂, D₁]).length ((rest ++ [D₂, D₁]).map (descValOf w)) B :=
                  StackInv.mono_cap (by simpa [List.map_append, List.append_assoc] using hS) (by simp; omega)
                have h5'' : e 5 = .int (rest ++ [D₂, D₁]).length := by
                  rw [h5']; congr 1; simp; omega
                refine ⟨⟨h3', emitted, rest ++ [D₂, D₁], siteIdx, ?_, ?_, ?_, hEmLen, hEmGate, ?_, hSum2,
                  h1', hS', h5'', h6'⟩, ?_⟩
                · simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
                    List.cons_append, List.singleton_append, evalActionsStack, CircuitDesc.evalActionsAux,
                    CircuitDesc.numSites, List.append_assoc, Nat.add_assoc] at hEq ⊢
                  exact hEq
                · simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
                    List.cons_append, List.singleton_append, List.flatMap_cons,
                    CircuitDesc.siteWidths, List.append_assoc] at hDrop ⊢
                  exact hDrop
                · simp only [List.map_append, List.map_cons, List.map_nil, List.map_singleton,
                    List.sum_append, List.sum_cons, List.sum_nil, List.sum_singleton,
                    CircuitDesc.numSites] at hSites ⊢
                  omega
                · simp only [List.map_append, List.map_cons, List.map_nil, List.map_singleton,
                    List.sum_append, List.sum_cons, List.sum_nil, List.sum_singleton,
                    CircuitDesc.treeSize] at hTreeSum ⊢
                  omega
                · rw [hVout_eq e (rest ++ [D₂, D₁]) hS' h5'']
                  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
                    List.sum_cons, List.sum_nil, CircuitDesc.treeSize]
                  omega)
              (by
                have hlen1 : (rest.map (descValOf w)).length ≤ B := by simp; omega
                have hlen2 : ((rest ++ [D₂]).map (descValOf w)).length ≤ B := by simp; omega
                omega)
          refine detRun_cost_le (detRun_ite
            (Cg := 20) (Bt := 1) (Bf := 200 * B + 230)
            (fun e ⟨_, _, _, _, _, _, h8⟩ => by
              simp only [evalExpr_cost_eq, evalExpr_cost_var, evalExpr_cost_const,
                evalExpr_val_var, evalExpr_val_const, h8, tagOf, Nat.cast_ofNat, h0c, h0b, h3b]; omega)
            (fun e ⟨⟨_, _, _, _, _, _, h8⟩, hcond⟩ => by simp [evalExpr, h8, tagOf] at hcond)
            (detRun_cost_le (detRun_ite
              (Cg := 20) (Bt := 200 * B + 200) (Bf := 1)
              (fun e ⟨⟨_, _, _, _, _, _, h8⟩, _⟩ => by
                simp only [evalExpr_cost_eq, evalExpr_cost_var, evalExpr_cost_const,
                  evalExpr_val_var, evalExpr_val_const, h8, tagOf, Nat.cast_ofNat, h3c, h3b]; omega)
              (detRun_weaken hseqBody (fun e ⟨⟨⟨h1', h3', h6', hS, h5', h7, _⟩, _⟩, _⟩ =>
                ⟨h1', h3', h6', hS, h5', h7⟩) (fun _ _ _ h _ => h) le_rfl)
              (fun e ⟨⟨⟨_, _, _, _, _, _, h8⟩, _⟩, hcond⟩ => by simp [evalExpr, h8, tagOf] at hcond))
              (by omega)))
            (by
              have ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩ := poly_step_le B hB4; omega)
      | feed m r o rule =>
          have hDrop' : (fr.hist.drop siteIdx).map List.length =
              m :: rest.reverse.flatMap CircuitDesc.siteWidths := by
            simpa [CircuitDesc.siteWidths] using hDrop
          have hoff : siteIdx < fr.hist.length := by
            have := congrArg List.length hDrop'
            simp only [List.length_map, List.length_drop, List.length_cons] at this; omega
          have hcons : fr.hist.drop siteIdx = fr.hist[siteIdx]'hoff :: fr.hist.drop (siteIdx + 1) :=
            List.drop_eq_getElem_cons hoff
          rw [hcons, List.map_cons, List.cons.injEq] at hDrop'
          obtain ⟨hlen, hDropNext⟩ := hDrop'
          obtain ⟨hActB, hfeed⟩ := evalFeedNodeProg_spec w hw r o rule fr.hist siteIdx emitted B hB4
            htopB hHistB hoff hsiteB hlen hEmBitLen
          have hfeedF := detRun_frame hfeed
            (F := fun e => e 3 = valOfHist fr.hist ∧
              StackInv (e 4) rest.length (rest.map (descValOf w)) B ∧ e 5 = .int rest.length)
            (fun e e' hfr ⟨h3', hS, h5'⟩ =>
              ⟨by rw [hfr 3 (fun h => (evalFeedNodeProg_mods 3 h).1 rfl), h3'],
               by rw [hfr 4 (fun h => (evalFeedNodeProg_mods 4 h).2.1 rfl)]; exact hS,
               by rw [hfr 5 (fun h => (evalFeedNodeProg_mods 5 h).2.2 rfl), h5']⟩)
          refine detRun_cost_le (detRun_ite
            (Cg := 20) (Bt := 1) (Bf := 91000 * B ^ 7)
            (fun e ⟨_, _, _, _, _, _, h8⟩ => by
              simp only [evalExpr_cost_eq, evalExpr_cost_var, evalExpr_cost_const,
                evalExpr_val_var, evalExpr_val_const, h8, tagOf, Nat.cast_one, h0c, h0b, h1b]; omega)
            (fun e ⟨⟨_, _, _, _, _, _, h8⟩, hcond⟩ => by simp [evalExpr, h8, tagOf] at hcond)
            (detRun_cost_le (detRun_ite
              (Cg := 20) (Bt := 1) (Bf := 90500 * B ^ 7)
              (fun e ⟨⟨_, _, _, _, _, _, h8⟩, _⟩ => by
                simp only [evalExpr_cost_eq, evalExpr_cost_var, evalExpr_cost_const,
                  evalExpr_val_var, evalExpr_val_const, h8, tagOf, Nat.cast_one, h3c, h3b, h1b]; omega)
              (fun e ⟨⟨⟨_, _, _, _, _, _, h8⟩, _⟩, hcond⟩ => by simp [evalExpr, h8, tagOf] at hcond)
              (detRun_cost_le (detRun_ite
                (Cg := 20) (Bt := 90000 * B ^ 7) (Bf := 1)
                (fun e ⟨⟨⟨_, _, _, _, _, _, h8⟩, _⟩, _⟩ => by
                  simp only [evalExpr_cost_eq, evalExpr_cost_var, evalExpr_cost_const,
                    evalExpr_val_var, evalExpr_val_const, h8, tagOf, Nat.cast_one, h1c, h1b]; omega)
                (detRun_weaken hfeedF
                  (fun e ⟨⟨⟨⟨h1', h3', h6', hS, h5', h7, _⟩, _⟩, _⟩, _⟩ =>
                    ⟨⟨h1', h3', h6', h7⟩, ⟨h3', hS, h5'⟩⟩)
                  (fun _ e _ ⟨⟨h1', h6'⟩, ⟨h3', hS, h5'⟩⟩ _ => by
                    refine ⟨⟨h3', emitted ++ [rule.eval (fr.hist.take siteIdx)
                      (bitsOfListD m (fr.hist.getD siteIdx []) (fun _ => false))], rest, siteIdx + 1,
                      ?_, hDropNext, ?_, ?_, ?_, ?_, hrestSumB, h1', hS, h5', h6'⟩, ?_⟩
                    · simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
                        evalActionsStack, CircuitDesc.evalActionsAux, CircuitDesc.numSites,
                        List.append_assoc] at hEq ⊢
                      exact hEq
                    · simp only [List.map_append, List.map_singleton, List.sum_append,
                        List.sum_singleton, CircuitDesc.numSites] at hSites; omega
                    · simp only [List.length_append, List.length_singleton]; omega
                    · intro gs hgs
                      simp only [List.mem_append, List.mem_singleton] at hgs
                      rcases hgs with hgs | rfl
                      · exact hEmGate gs hgs
                      · exact hActB
                    · simp only [List.map_append, List.map_singleton, List.sum_append,
                        List.sum_singleton, CircuitDesc.treeSize] at hTreeSum; omega
                    · rw [hVout_eq e rest hS h5']; simp [CircuitDesc.treeSize])
                  le_rfl)
                (fun e ⟨⟨⟨⟨_, _, _, _, _, _, h8⟩, _⟩, _⟩, hcond⟩ => by simp [evalExpr, h8, tagOf] at hcond))
                (by
                  have ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩ := poly_step_le B hB4; omega)))
              (by
                have ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩ := poly_step_le B hB4; omega)))
            (by
              have ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩ := poly_step_le B hB4; omega)
      | tele m a r o cs =>
          have hDrop' : (fr.hist.drop siteIdx).map List.length =
              (2 * m) :: rest.reverse.flatMap CircuitDesc.siteWidths := by
            simpa [CircuitDesc.siteWidths] using hDrop
          have hoff : siteIdx < fr.hist.length := by
            have := congrArg List.length hDrop'
            simp only [List.length_map, List.length_drop, List.length_cons] at this; omega
          have hcons : fr.hist.drop siteIdx = fr.hist[siteIdx]'hoff :: fr.hist.drop (siteIdx + 1) :=
            List.drop_eq_getElem_cons hoff
          rw [hcons, List.map_cons, List.cons.injEq] at hDrop'
          obtain ⟨hlen, hDropNext⟩ := hDrop'
          obtain ⟨hActB, htele⟩ := evalTeleNodeProg_spec w a r o cs fr.hist siteIdx emitted B hB4
            htopB hHistB hoff hsiteB hlen hEmBitLen
          have hteleF := detRun_frame htele
            (F := fun e => e 3 = valOfHist fr.hist ∧
              StackInv (e 4) rest.length (rest.map (descValOf w)) B ∧ e 5 = .int rest.length)
            (fun e e' hfr ⟨h3', hS, h5'⟩ =>
              ⟨by rw [hfr 3 (fun h => (evalTeleNodeProg_mods 3 h).1 rfl), h3'],
               by rw [hfr 4 (fun h => (evalTeleNodeProg_mods 4 h).2.1 rfl)]; exact hS,
               by rw [hfr 5 (fun h => (evalTeleNodeProg_mods 5 h).2.2 rfl), h5']⟩)
          refine detRun_cost_le (detRun_ite
            (Cg := 20) (Bt := 1) (Bf := 91000 * B ^ 7)
            (fun e ⟨_, _, _, _, _, _, h8⟩ => by
              simp only [evalExpr_cost_eq, evalExpr_cost_var, evalExpr_cost_const,
                evalExpr_val_var, evalExpr_val_const, h8, tagOf, Nat.cast_ofNat, h0c, h0b, h2b]; omega)
            (fun e ⟨⟨_, _, _, _, _, _, h8⟩, hcond⟩ => by simp [evalExpr, h8, tagOf] at hcond)
            (detRun_cost_le (detRun_ite
              (Cg := 20) (Bt := 1) (Bf := 90500 * B ^ 7)
              (fun e ⟨⟨_, _, _, _, _, _, h8⟩, _⟩ => by
                simp only [evalExpr_cost_eq, evalExpr_cost_var, evalExpr_cost_const,
                  evalExpr_val_var, evalExpr_val_const, h8, tagOf, Nat.cast_ofNat, h3c, h3b, h2b]; omega)
              (fun e ⟨⟨⟨_, _, _, _, _, _, h8⟩, _⟩, hcond⟩ => by simp [evalExpr, h8, tagOf] at hcond)
              (detRun_cost_le (detRun_ite
                (Cg := 20) (Bt := 1) (Bf := 90000 * B ^ 7)
                (fun e ⟨⟨⟨_, _, _, _, _, _, h8⟩, _⟩, _⟩ => by
                  simp only [evalExpr_cost_eq, evalExpr_cost_var, evalExpr_cost_const,
                    evalExpr_val_var, evalExpr_val_const, h8, tagOf, Nat.cast_ofNat, h1c, h1b, h2b]; omega)
                (fun e ⟨⟨⟨⟨_, _, _, _, _, _, h8⟩, _⟩, _⟩, hcond⟩ => by simp [evalExpr, h8, tagOf] at hcond)
                (detRun_weaken hteleF
                  (fun e ⟨⟨⟨⟨h1', h3', h6', hS, h5', h7, _⟩, _⟩, _⟩, _⟩ =>
                    ⟨⟨h1', h3', h6', h7⟩, ⟨h3', hS, h5'⟩⟩)
                  (fun _ e _ ⟨⟨h1', h6'⟩, ⟨h3', hS, h5'⟩⟩ _ => by
                    refine ⟨⟨h3', emitted ++ [selG cs (fun x => (fr.hist.getD siteIdx []).getD (sumFinIdx m x) false)],
                      rest, siteIdx + 1, ?_, hDropNext, ?_, ?_, ?_, ?_, hrestSumB, h1', hS, h5', h6'⟩, ?_⟩
                    · simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
                        evalActionsStack, CircuitDesc.evalActionsAux, CircuitDesc.numSites,
                        List.append_assoc] at hEq ⊢
                      exact hEq
                    · simp only [List.map_append, List.map_singleton, List.sum_append,
                        List.sum_singleton, CircuitDesc.numSites] at hSites; omega
                    · simp only [List.length_append, List.length_singleton]; omega
                    · intro gs hgs
                      simp only [List.mem_append, List.mem_singleton] at hgs
                      rcases hgs with hgs | rfl
                      · exact hEmGate gs hgs
                      · exact hActB
                    · simp only [List.map_append, List.map_singleton, List.sum_append,
                        List.sum_singleton, CircuitDesc.treeSize] at hTreeSum; omega
                    · rw [hVout_eq e rest hS h5']; simp [CircuitDesc.treeSize])
                  le_rfl))
                (by
                  have ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩ := poly_step_le B hB4; omega)))
              (by
                have ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩ := poly_step_le B hB4; omega)))
            (by
              have ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩ := poly_step_le B hB4; omega)
    have hbody := detRun_seq hpop
      (detRun_assign_seq (dst := 8) (e := .get (.var 7) (.const 0))
        (Mid := fun e => e 1 = gateListsValOf w emitted ∧ e 3 = valOfHist fr.hist ∧ e 6 = .int siteIdx ∧
          StackInv (e 4) rest.length (rest.map (descValOf w)) B ∧
          e 5 = .int rest.length ∧ e 7 = descValOf w topD ∧ e 8 = .int (tagOf topD))
        (B₁ := 2 * B + 20)
        (fun e ⟨_, _, _, _, _, h7⟩ => by
          simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
            evalExpr_val_var, evalExpr_val_const, h7, h0c, h0b]; omega)
        (fun e ⟨h1', h3', h6', hS, h5', h7⟩ =>
          ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
           by rwa [envSet_ne _ (by decide)], by rw [envSet_ne _ (by decide)]; exact hS,
           by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
           by cases topD <;> simp [envSet_self, evalExpr, h7, descValOf, tagOf]⟩)
        hdispatch)
    obtain ⟨steps, hdone, ⟨hLI', hVlt⟩, hfr, hcost⟩ := hbody env
      ⟨h1, h3, h6, by simpa [List.map_append] using hStk, by simpa using h5⟩
    dsimp only at hcost
    refine ⟨steps, hdone, ⟨hLI', by rw [hVinit]; exact hVlt⟩, hfr, ?_⟩
    exact le_trans hcost (by
      dsimp only
      have ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩ := poly_step_le B hB4
      omega)
  -- Wrap `hstep` in `detSpecC_while`
  have hwhile : DetRun
      (.while (.le (.const 1) (.var 5)) (seqL [
        popStkProg 4 5 7,
        .assign 8 (.get (.var 7) (.const 0)),
        .ite (.eq (.var 8) (.const 0)) .skip
          (.ite (.eq (.var 8) (.const 3)) (seqL [
            .assign 15 (.get (.var 7) (.const 2)),
            pushStkProg 4 5 15,
            .assign 15 (.get (.var 7) (.const 1)),
            pushStkProg 4 5 15
          ])
          (.ite (.eq (.var 8) (.const 1)) evalFeedNodeProg evalTeleNodeProg))
      ]))
      LoopInv
      (fun env' => env' 1 = gateListsVal fr.allActions)
      (96000 * B ^ 8) := by
    refine detSpecC_weaken
      (detSpecC_while (.le (.const 1) (.var 5)) _ LoopInv Vout B
        (95000 * B ^ 7) (2 * B + 12) (2 * B + 12)
        (fun env ⟨_, _, live, _, _, _, _, _, _, hTreeSum, _, _, hStk, h5, _⟩ => by
          rw [hVout_eq env live hStk h5]; exact hTreeSum)
        hstep
        (fun env ⟨_, _, live, _, _, _, _, _, _, hTreeSum, _, _, _, h5, _⟩ _ => by
          have hc := (hcond_eval env live.length h5).2
          have hlen := le_trans (length_le_treeSize_sum live) hTreeSum
          have hspB : (Val.int live.length).bitLen ≤ B + 2 := bitLen_int_nat_le hlen
          omega)
        (fun env ⟨_, _, live, _, _, _, _, _, _, hTreeSum, _, _, _, h5, _⟩ _ => by
          have hc := (hcond_eval env live.length h5).2
          have hlen := le_trans (length_le_treeSize_sum live) hTreeSum
          have hspB : (Val.int live.length).bitLen ≤ B + 2 := bitLen_int_nat_le hlen
          omega))
      (fun _ h => h)
      (fun _ env' _ ⟨⟨_, emitted, live, siteIdx, hEq, _, _, _, _, _, _, h1, _, h5, _⟩, hcond⟩ _ => by
        dsimp only
        have hc := (hcond_eval env' live.length h5).1
        rw [hcond] at hc
        have h0 : live.length = 0 := by
          have : ¬ (1 ≤ live.length) := by simpa using hc.symm
          omega
        have hnil : live = [] := List.eq_nil_of_length_eq_zero h0
        subst hnil
        simp only [List.reverse_nil, evalActionsStack, List.append_nil] at hEq
        rw [h1, hEq]; rfl)
      (by
        have hexp : B * (2 * B + 12 + 95000 * B ^ 7) = 95000 * B ^ 8 + 2 * B ^ 2 + 12 * B := by ring
        have hb8 : 4 * B ^ 7 ≤ B ^ 8 :=
          le_trans (Nat.mul_le_mul_right (B ^ 7) hB4) (le_of_eq (by ring))
        have ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩ := poly_step_le B hB4
        omega)
  -- Compose setup steps with `hwhile`
  have hinpB : (fullReqVal (outputVal d) fr).bitLen ≤ 5 * B + 3 := by
    simp only [fullReqVal, bitLen_valOfPair]; omega
  have hfull : DetRun evalFullRecordProg
      (fun e => e 0 = fullReqVal (outputVal d) fr)
      (fun e' => e' 1 = gateListsVal fr.allActions)
      (BitWhile.polyBd k_eval B) := by
    unfold evalFullRecordProg seqL
    refine detRun_weaken
      (detRun_assign_seq
        (Mid := fun e => e 0 = fullReqVal (outputVal d) fr ∧ e 2 = outputVal d)
        (B₁ := 12 * B + 20)
        (fun e h0 => by
          simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
            evalExpr_val_var, evalExpr_val_const, h0, h0c, h0b]; omega)
        (fun e h0 =>
          ⟨by rwa [envSet_ne _ (by decide)], by simp [envSet_self, evalExpr, h0, fullReqVal, valOfPair]⟩)
        (detRun_assign_seq
          (Mid := fun e => e 2 = outputVal d ∧ e 3 = valOfHist fr.hist)
          (B₁ := 12 * B + 20)
          (fun e ⟨h0, _⟩ => by
            simp only [evalExpr_cost_get, evalExpr_cost_var, evalExpr_cost_const,
              evalExpr_val_var, evalExpr_val_const, h0, h1c, h1b]; omega)
          (fun e ⟨h0, h2⟩ =>
            ⟨by rwa [envSet_ne _ (by decide)], by simp [envSet_self, evalExpr, h0, fullReqVal, valOfPair]⟩)
          (detRun_assign_seq
            (Mid := fun e => e 1 = .arr [] ∧ e 2 = outputVal d ∧ e 3 = valOfHist fr.hist)
            (B₁ := 1)
            (fun _ _ => by simp [evalExpr])
            (fun e ⟨h2, h3⟩ =>
              ⟨by simp [envSet_self, evalExpr], by rwa [envSet_ne _ (by decide)],
               by rwa [envSet_ne _ (by decide)]⟩)
            (detRun_assign_seq
              (Mid := fun e => e 1 = .arr [] ∧ e 3 = valOfHist fr.hist ∧ e 4 = .arr [descVal d.desc])
              (B₁ := 6 * B + 30)
              (fun e ⟨_, h2, _⟩ => by
                have hv3 : (evalExpr e (.get (.var 2) (.const 3))).1 = descVal d.desc := by
                  simp [evalExpr, h2, outputVal]
                simp only [evalExpr_cost_push, evalExpr_cost_emptyArr, evalExpr_cost_get,
                  evalExpr_cost_var, evalExpr_cost_const, evalExpr_val_emptyArr,
                  evalExpr_val_var, evalExpr_val_const, h2, hv3, h3c, h3b,
                  Val.bitLen_arr, List.map_nil, List.sum_nil]
                change _ ≤ _
                have : (descVal d.desc).bitLen ≤ B := hDescB
                omega)
              (fun e ⟨h1, h2, h3⟩ =>
                ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                 by simp [envSet_self, evalExpr, h2, outputVal]⟩)
              (detRun_assign_seq
                (Mid := fun e => e 1 = .arr [] ∧ e 3 = valOfHist fr.hist ∧
                  e 4 = .arr [descVal d.desc] ∧ e 5 = .int 1)
                (B₁ := 3)
                (fun _ _ => by simp [evalExpr, h1c])
                (fun e ⟨h1, h3, h4⟩ =>
                  ⟨by rwa [envSet_ne _ (by decide)], by rwa [envSet_ne _ (by decide)],
                   by rwa [envSet_ne _ (by decide)], by simp [envSet_self, evalExpr]⟩)
                (detRun_assign_seq
                  (Mid := LoopInv)
                  (B₁ := 2)
                  (fun _ _ => by simp [evalExpr, h0c])
                  (fun e ⟨h1, h3, h4, h5⟩ =>
                    ⟨by rwa [envSet_ne _ (by decide)], [], [d.desc], 0,
                      by simp [evalActionsStack, FullRecord.allActions],
                      by simpa using fr.valid,
                      by simp, rfl, by simp,
                      by simpa using hTreeB,
                      by simp only [List.map_singleton, List.sum_singleton]; omega,
                      by rw [envSet_ne _ (by decide), h1]; rfl,
                      ⟨[descValOf w d.desc], by rw [envSet_ne _ (by decide), h4]; rfl, by simp,
                       by simp; omega, by simp, fun j hj1 hj2 => by simp at hj1 hj2; omega⟩,
                      by rwa [envSet_ne _ (by decide)],
                      by simp [envSet_self, evalExpr]⟩)
                  hwhile))))))
      (fun _ h => h) (fun _ _ _ h _ => h)
      (by
        have hpoly : 100000 * B ^ 8 ≤ BitWhile.polyBd k_eval B := by
          unfold BitWhile.polyBd k_eval
          have h1 : 100000 ≤ (B + 2) ^ 8 :=
            le_trans (by decide : 100000 ≤ 6 ^ 8) (Nat.pow_le_pow_left (by omega) 8)
          have h2 : B ^ 8 ≤ (B + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
          have hmul := Nat.mul_le_mul h1 h2
          rw [← pow_add] at hmul
          exact hmul
        have hb8 : 4 * B ^ 7 ≤ B ^ 8 :=
          le_trans (Nat.mul_le_mul_right (B ^ 7) hB4) (le_of_eq (by ring))
        have ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩ := poly_step_le B hB4
        omega)
  obtain ⟨steps, hdone, hout, _, hcost⟩ := hfull (initEnv (fullReqVal (outputVal d) fr)) rfl
  exact ⟨steps, hdone, hout, hcost⟩

/-- Existential polynomial-bound wrapper for `evalFullRecordProg_spec`. -/
theorem exists_evalFullRecordProg_spec :
    ∃ k : ℕ, ∀ {N : ℕ} (d : CompilerOutput N) (fr : FullRecord d.desc),
      BitWhile.Runs evalFullRecordProg (fullReqVal (outputVal d) fr)
        (gateListsVal fr.allActions) (BitWhile.polyBd k (outputVal d).bitLen) :=
  ⟨k_eval, fun d fr => evalFullRecordProg_spec d fr⟩

end Graded.CompileV3
