import GradedSynthesis.Closures.BitMachine.Select.Weights
import GradedSynthesis.Walsh.WordGates
import GradedSynthesis.Walsh.Lemma41
import GradedSynthesis.Walsh.Balance
import GradedSynthesis.Walsh.Family
import GradedSynthesis.Round.NodeWires
import GradedSynthesis.GNode.Core
import GradedSynthesis.GNode.Node4
import GradedSynthesis.Parity.Frame

/-!
# `CoherentSeedFam`, direct `[1]`-weight Walsh wrapper, and zero-`T` `Elem` boundary gadgets

* `CoherentSeedFam`: shared interface for any `Round.SeedFamily` equipped with uniform
  0-measurement `Gate.Elem` coherent gate lists implementing `modeSelect ((fam l).V h)`.
* `walshCoherentSeedFam`: instantiation for `Round.walshFam` directly via `Walsh.WG.fullW`,
  `Round.eW`, `List.flatMap Gate.legal`, and `Walsh.WG.listOp_fullW_mul` (0 measurements → exact
  `[1]` record weight).
* `walshWordWrap`: general pre- and post-step wrapper for any `CSF : CoherentSeedFam` and any
  classical `Elem` seed loader `ld`, on arbitrary supported `E`.
* `preGradeG`, `postGradeG`: directly-`Elem` zero-`T` grade boundary gadgets matching `Prog.XG`,
  `Prog.PhG`, `Prog.PhGᴴ`.
* `selSignFlagG`: directly-`Elem` zero-`T` selector sign and flag gadget matching `Node.tmN4_eq`.
* `modeConvG`: 3-CNOT zero-Toffoli `Elem` root mode converter (`adj := μ 1`, `en := μ 0 ^^ μ 1`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Prop21

open Prog Depth Round Logical

/-! ### Part 1: Shared `CoherentSeedFam` interface -/

/-- A seed family together with uniform, 0-measurement, directly-`Elem` coherent gate lists
implementing `modeSelect ((fam l).V h)` on clean scratch at every internal height `h < kk l + 1`
for `4095 ≤ l`. -/
structure CoherentSeedFam where
  fam    : ∀ l : ℕ, Round.SeedFamily l
  C_seed : ℕ
  C_seed_pos : 0 < C_seed
  r_le   : ∀ {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) (hh : h < Depth.kk l + 1),
    (fam l).r h ≤ C_seed * (l + 1) ^ 3
  tSeed  : ∀ {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) (hh : h < Depth.kk l + 1), ℕ
  gates  : ∀ {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) (hh : h < Depth.kk l + 1),
    List (Gate ((Fin 2 ⊕ (Fin ((fam l).r h) ⊕ DW (bexp l) (hcL l) (jcL l) (h + 1))) ⊕
      Fin (tSeed hl h hh)))
  gates_elem : ∀ {l} (hl : 4095 ≤ l) h (hh : h < Depth.kk l + 1),
    ∀ g ∈ gates hl h hh, g.Elem
  tSeed_le : ∀ {l} (hl : 4095 ≤ l) h (hh : h < Depth.kk l + 1),
    tSeed hl h hh ≤ C_seed * (l + 1) ^ 4
  gates_len_le : ∀ {l} (hl : 4095 ≤ l) h (hh : h < Depth.kk l + 1),
    (gates hl h hh).length ≤ C_seed * (l + 1) ^ 4
  gates_spec : ∀ {l} (hl : 4095 ≤ l) h (hh : h < Depth.kk l + 1),
    Circ.listOp (gates hl h hh) *
        cleanEmb (Fin 2 ⊕ (Fin ((fam l).r h) ⊕ DW (bexp l) (hcL l) (jcL l) (h + 1)))
          (Fin (tSeed hl h hh)) =
      cleanEmb (Fin 2 ⊕ (Fin ((fam l).r h) ⊕ DW (bexp l) (hcL l) (jcL l) (h + 1)))
          (Fin (tSeed hl h hh)) *
        modeSelect ((fam l).V h)

/-! ### Part 2: Direct `[1]`-weight instantiation for `Round.walshFam` -/

section WalshFamInst

lemma listOp_flatMap_legal {ι : Type*} [Fintype ι] [DecidableEq ι] (gs : List (Gate ι)) :
    Circ.listOp (gs.flatMap Gate.legal) = Circ.listOp gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, Circ.listOp_append, Gate.listOp_legal, Circ.listOp, ih]

lemma length_flatMap_legal_le {ι : Type*} [DecidableEq ι] (gs : List (Gate ι)) :
    (gs.flatMap Gate.legal).length ≤ 3 * gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hg := Gate.length_legal_le g
    omega

lemma tof_sum_le_length {ι : Type*} (gs : List (Gate ι)) :
    (gs.map Gate.tof).sum ≤ gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hg := Gate.tof_le_one g
    omega

private lemma liftOp_sumMap_cleanEmb {P P' T T' : Type} [Fintype P] [DecidableEq P]
    [Fintype P'] [DecidableEq P'] [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
    (eP : P ≃ P') (eT : T ≃ T') {R : Op (P ⊕ T)} {V : Op P}
    (hR : R * cleanEmb P T = cleanEmb P T * V) :
    liftOp (Sum.map eP eT) R * cleanEmb P' T' = cleanEmb P' T' * liftOp eP V := by
  have hw : WireCompat (Sum.map eP eT) (Sum.inl : P → P ⊕ T) (Sum.inl : P' → P' ⊕ T') eP :=
    { inj_f := Sum.map_injective.2 ⟨eP.injective, eT.injective⟩
      inj_i₁ := Sum.inl_injective
      inj_i₂ := Sum.inl_injective
      inj_h := eP.injective
      comm := fun _ => rfl
      temp := by
        rintro (p | t) hp
        · exact absurd ⟨p, rfl⟩ hp
        · rintro ⟨p', hp'⟩; cases hp' }
  rw [cleanEmb_eq] at hR ⊢
  exact liftOp_mul_bemb_of_compat hw hR

private lemma liftOp_modeSelect_equiv {r r' : ℕ} {D D' : Type} [Fintype D] [DecidableEq D]
    [Fintype D'] [DecidableEq D'] (eR : Fin r ≃ Fin r') (eD : D ≃ D')
    (W : Bits (Fin r) → Op D) :
    liftOp (Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr eR eD)) (modeSelect W) =
      modeSelect (fun s : Bits (Fin r') => liftOp eD (W (s ∘ eR))) := by
  let e : (Fin 2 ⊕ (Fin r ⊕ D)) ≃ (Fin 2 ⊕ (Fin r' ⊕ D')) :=
    Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr eR eD)
  rw [Walsh.modeSelect_eq_msBlk, Walsh.modeSelect_eq_msBlk]
  ext z z'
  rw [liftOp_apply e.injective,
    if_pos (show AgreeOff e z z' from fun v hv => absurd ⟨e.symm v, e.apply_symm_apply v⟩ hv)]
  rw [Walsh.msBlk_apply, Walsh.msBlk_apply]
  have h1 : ((z ∘ e) ∘ Sum.inl = (z' ∘ e) ∘ Sum.inl) ↔ (z ∘ Sum.inl = z' ∘ Sum.inl) := Iff.rfl
  have h2 : (((z ∘ e) ∘ Sum.inr) ∘ Sum.inl = ((z' ∘ e) ∘ Sum.inr) ∘ Sum.inl) ↔
      ((z ∘ Sum.inr) ∘ Sum.inl = (z' ∘ Sum.inr) ∘ Sum.inl) := by
    constructor
    · intro h
      funext i
      have hi := congrFun h (eR.symm i)
      simpa [e] using hi
    · intro h
      funext i
      exact congrFun h (eR i)
  by_cases hc : z ∘ Sum.inl = z' ∘ Sum.inl ∧ (z ∘ Sum.inr) ∘ Sum.inl = (z' ∘ Sum.inr) ∘ Sum.inl
  · rw [if_pos ⟨h1.2 hc.1, h2.2 hc.2⟩, if_pos hc]
    show modeOp (W (((z ∘ e) ∘ Sum.inr) ∘ Sum.inl)) ((z ∘ e) ∘ Sum.inl)
        (((z ∘ e) ∘ Sum.inr) ∘ Sum.inr) (((z' ∘ e) ∘ Sum.inr) ∘ Sum.inr) =
      modeOp (liftOp eD (W (((z ∘ Sum.inr) ∘ Sum.inl) ∘ eR))) (z ∘ Sum.inl)
        ((z ∘ Sum.inr) ∘ Sum.inr) ((z' ∘ Sum.inr) ∘ Sum.inr)
    have hμ : (z ∘ e) ∘ Sum.inl = z ∘ Sum.inl := rfl
    have hs : ((z ∘ e) ∘ Sum.inr) ∘ Sum.inl = ((z ∘ Sum.inr) ∘ Sum.inl) ∘ eR := rfl
    have hd : ((z ∘ e) ∘ Sum.inr) ∘ Sum.inr = ((z ∘ Sum.inr) ∘ Sum.inr) ∘ eD := rfl
    have hd' : ((z' ∘ e) ∘ Sum.inr) ∘ Sum.inr = ((z' ∘ Sum.inr) ∘ Sum.inr) ∘ eD := rfl
    rw [hμ, hs, hd, hd']
    unfold modeOp
    split_ifs
    · rw [liftOp_apply eD.injective,
        if_pos (show AgreeOff eD _ _ from fun v hv => absurd ⟨eD.symm v, eD.apply_symm_apply v⟩ hv)]
    · rw [← liftOp_conjTranspose eD.injective, liftOp_apply eD.injective,
        if_pos (show AgreeOff eD _ _ from fun v hv => absurd ⟨eD.symm v, eD.apply_symm_apply v⟩ hv)]
    · rw [Matrix.one_apply, Matrix.one_apply]
      have hiff : ((z ∘ Sum.inr) ∘ Sum.inr) ∘ eD = ((z' ∘ Sum.inr) ∘ Sum.inr) ∘ eD ↔
          (z ∘ Sum.inr) ∘ Sum.inr = (z' ∘ Sum.inr) ∘ Sum.inr := by
        constructor
        · intro h; funext d; simpa using congrFun h (eD.symm d)
        · intro h; rw [h]
      simp only [hiff]
  · rw [if_neg (fun h => hc ⟨h1.1 h.1, h2.1 h.2⟩), if_neg hc]

private lemma walshFam_V_eq {l : ℕ} (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1)
    (s : Bits (Fin ((Round.walshFam l).r h))) :
    (Round.walshFam l).V h s =
      liftOp (Round.eW hl hh.le)
        (Walsh.walshUB (uB l h) (bB l h) (Round.qW_ne_zero hl hh) (Round.tW l)
          (s ∘ finCongr (congrArg (fun F : SeedFamily l => F.r h) (Round.walshFam_eq hl).symm))) := by
  have key : ∀ (F : SeedFamily l) (hF : F = Round.walshFamily hl) (s : Bits (Fin (F.r h))),
      F.V h s =
        liftOp (Round.eW hl hh.le)
          (Walsh.walshUB (uB l h) (bB l h) (Round.qW_ne_zero hl hh) (Round.tW l)
            (s ∘ finCongr (congrArg (fun G : SeedFamily l => G.r h) hF.symm))) := by
    intro F hF
    subst hF
    intro s
    exact Round.walshFamily_V hl hh s
  exact key (Round.walshFam l) (Round.walshFam_eq hl) s

/-- Direct `CoherentSeedFam` instantiation for `Round.walshFam` via `Walsh.WG.fullW`, `Round.eW`,
`List.flatMap Gate.legal`, and `Walsh.WG.listOp_fullW_mul` (zero measurements, exact `[1]` record
weight). -/
noncomputable def walshCoherentSeedFam : CoherentSeedFam where
  fam := Round.walshFam
  C_seed := 4096
  C_seed_pos := by norm_num
  r_le := fun {l} hl h hh => by
    rw [Round.walshFam_eq hl]
    exact (Round.walshFamily_r_le hl hh).trans (Nat.mul_le_mul_right _ (by norm_num))
  tSeed := fun {l} _ h _ => (6 * Round.tW l + 1) * (uB l h + bB l h) + 2
  gates := fun {l} hl h hh =>
    let eR : Fin (Walsh.WG.rW (uB l h) (bB l h) (Round.tW l)) ≃
        Fin ((Round.walshFam l).r h) :=
      finCongr (congrArg (fun F : SeedFamily l => F.r h) (Round.walshFam_eq hl).symm)
    let eP : Walsh.WG.Pw (uB l h) (bB l h) (Round.tW l) ≃
        (Fin 2 ⊕ (Fin ((Round.walshFam l).r h) ⊕ DW (bexp l) (hcL l) (jcL l) (h + 1))) :=
      Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr eR (Round.eW hl hh.le))
    let eS : Walsh.WG.Sw (uB l h) (bB l h) (Round.tW l) ≃
        Fin ((6 * Round.tW l + 1) * (uB l h + bB l h) + 2) :=
      Fintype.equivFinOfCardEq (Walsh.WG.card_Sw _ _ _)
    ((Walsh.WG.fullW (uB l h) (bB l h) (Round.tW l) (Round.qW_ne_zero hl hh)).map
      (Gate.map (Sum.map eP eS))).flatMap Gate.legal
  gates_elem := fun {l} hl h hh g hg => by
    simp only [List.mem_flatMap, List.mem_map] at hg
    obtain ⟨g₁, ⟨g₀, hg₀, rfl⟩, hmem⟩ := hg
    exact Gate.elem_of_mem_legal ((Walsh.WG.fullW_noT _ _ _ _ g₀ hg₀).map _) hmem
  tSeed_le := fun {l} hl h hh => by
    have hq : uB l h + bB l h ≤ l + 1 := by
      have := (Round.bal_conds hl hh).2.2; omega
    unfold Round.tW
    set n := l + 1
    have hn : 4096 ≤ n := by omega
    have h1 : (6 * (2 * n) + 1) * (uB l h + bB l h) + 2 ≤ 13 * (n * n) := by nlinarith
    have hnn : 1 ≤ n * n := by nlinarith
    have h2 : 13 * (n * n) ≤ 4096 * (n * n * (n * n)) := by
      calc 13 * (n * n) ≤ 4096 * (n * n) := by omega
        _ = 4096 * (n * n) * 1 := (mul_one _).symm
        _ ≤ 4096 * (n * n) * (n * n) := Nat.mul_le_mul_left _ hnn
        _ = 4096 * (n * n * (n * n)) := by ring
    have e4 : n ^ 4 = n * n * (n * n) := by ring
    rw [e4]
    omega
  gates_len_le := fun {l} hl h hh => by
    have hq : uB l h + bB l h ≤ l + 1 := by
      have := (Round.bal_conds hl hh).2.2; omega
    refine (length_flatMap_legal_le _).trans ?_
    rw [List.length_map]
    refine (Nat.mul_le_mul_left 3 (Walsh.WG.length_fullW _ _ _ _)).trans ?_
    unfold Round.tW
    exact Round.coherent_ops_le (by omega) hq
  gates_spec := fun {l} hl h hh => by
    let eR : Fin (Walsh.WG.rW (uB l h) (bB l h) (Round.tW l)) ≃
        Fin ((Round.walshFam l).r h) :=
      finCongr (congrArg (fun F : SeedFamily l => F.r h) (Round.walshFam_eq hl).symm)
    let eP : Walsh.WG.Pw (uB l h) (bB l h) (Round.tW l) ≃
        (Fin 2 ⊕ (Fin ((Round.walshFam l).r h) ⊕ DW (bexp l) (hcL l) (jcL l) (h + 1))) :=
      Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr eR (Round.eW hl hh.le))
    let eS : Walsh.WG.Sw (uB l h) (bB l h) (Round.tW l) ≃
        Fin ((6 * Round.tW l + 1) * (uB l h + bB l h) + 2) :=
      Fintype.equivFinOfCardEq (Walsh.WG.card_Sw _ _ _)
    rw [listOp_flatMap_legal,
      Circ.listOp_map (Sum.map_injective.2 ⟨eP.injective, eS.injective⟩),
      liftOp_sumMap_cleanEmb eP eS (Walsh.WG.listOp_fullW_mul _ _ _ _),
      liftOp_modeSelect_equiv eR (Round.eW hl hh.le)]
    congr 2
    funext s
    exact (walshFam_V_eq hl hh s).symm

end WalshFamInst

/-! ### Part 3: General `walshWordWrap` for any `CSF : CoherentSeedFam` -/

section WordWrap

/-- Target unitary applied by `walshWordWrap` on the placed data wires `dw`, controlled by `en`,
with forward (`isPost = false`) or adjoint (`isPost = true`) direction and seed `seedFn z`. -/
noncomputable def walshTargetOp (CSF : CoherentSeedFam) {l : ℕ} {h : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι]
    (dw : DW (bexp l) (hcL l) (jcL l) (h + 1) → ι) (en : ι) (isPost : Bool)
    (seedFn : Bits ι → Bits (Fin ((CSF.fam l).r h))) : Op ι :=
  Matrix.of fun z' z =>
    if AgreeOff dw z' z then
      (if z en then
        (if isPost then ((CSF.fam l).V h (seedFn z))ᴴ else (CSF.fam l).V h (seedFn z))
      else 1) (z' ∘ dw) (z ∘ dw)
    else 0

/-- Coherent basis-word wrapper for ANY `CSF : CoherentSeedFam` and ANY classical `Elem` seed
loader `ld`.
* `isPost = false`: mode `(en, false)` (`cnot en m0`), runs `ld`, mapped `CSF.gates`, `ld.reverse`,
  unsets `m0`.
* `isPost = true`: mode `(false, en)` (`cnot en m1`), runs `ld`, mapped `CSF.gates`, `ld.reverse`,
  unsets `m1`. -/
def walshWordWrap (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l) {h : ℕ}
    (hh : h < Depth.kk l + 1) {ι : Type}
    (φ : ((Fin 2 ⊕ (Fin ((CSF.fam l).r h) ⊕ DW (bexp l) (hcL l) (jcL l) (h + 1))) ⊕
      Fin (CSF.tSeed hl h hh)) → ι)
    (en : ι) (isPost : Bool) (ld : List (Gate ι)) : List (Gate ι) :=
  let m := φ (Sum.inl (Sum.inl (if isPost then 1 else 0)))
  [Gate.cnot en m] ++ ld ++ (CSF.gates hl h hh).map (Gate.map φ) ++ ld.reverse ++ [Gate.cnot en m]

lemma walshWordWrap_elem (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l) {h : ℕ}
    (hh : h < Depth.kk l + 1) {ι : Type} [DecidableEq ι]
    {φ : ((Fin 2 ⊕ (Fin ((CSF.fam l).r h) ⊕ DW (bexp l) (hcL l) (jcL l) (h + 1))) ⊕
      Fin (CSF.tSeed hl h hh)) → ι}
    (hφ : Function.Injective φ) {en : ι} (hen : ∀ x, en ≠ φ x)
    (isPost : Bool) {ld : List (Gate ι)} (hld : ∀ g ∈ ld, g.Elem) :
    ∀ g ∈ walshWordWrap CSF hl hh φ en isPost ld, g.Elem := by
  intro g hg
  simp only [walshWordWrap, List.mem_append, List.mem_singleton, List.mem_map,
    List.mem_reverse] at hg
  rcases hg with ((((rfl | hg) | ⟨g₀, hg₀, rfl⟩) | hg) | rfl)
  · exact hen _
  · exact hld g hg
  · exact (CSF.gates_elem hl h hh g₀ hg₀).map hφ
  · exact hld g hg
  · exact hen _

lemma length_walshWordWrap_le (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l) {h : ℕ}
    (hh : h < Depth.kk l + 1) {ι : Type}
    (φ : ((Fin 2 ⊕ (Fin ((CSF.fam l).r h) ⊕ DW (bexp l) (hcL l) (jcL l) (h + 1))) ⊕
      Fin (CSF.tSeed hl h hh)) → ι)
    (en : ι) (isPost : Bool) (ld : List (Gate ι)) :
    (walshWordWrap CSF hl hh φ en isPost ld).length ≤
      2 * ld.length + CSF.C_seed * (l + 1) ^ 4 + 2 := by
  simp only [walshWordWrap, List.length_append, List.length_singleton, List.length_map,
    List.length_reverse]
  have hlen := CSF.gates_len_le hl h hh
  omega

lemma tof_walshWordWrap_le (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l) {h : ℕ}
    (hh : h < Depth.kk l + 1) {ι : Type}
    (φ : ((Fin 2 ⊕ (Fin ((CSF.fam l).r h) ⊕ DW (bexp l) (hcL l) (jcL l) (h + 1))) ⊕
      Fin (CSF.tSeed hl h hh)) → ι)
    (en : ι) (isPost : Bool) (ld : List (Gate ι)) :
    ((walshWordWrap CSF hl hh φ en isPost ld).map Gate.tof).sum ≤
      2 * (ld.map Gate.tof).sum + CSF.C_seed * (l + 1) ^ 4 := by
  simp only [walshWordWrap, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Gate.tof, List.map_map, List.map_reverse, List.sum_reverse]
  have hmap : (Gate.tof ∘ Gate.map φ) = (Gate.tof : Gate _ → ℕ) := by
    funext g; exact Gate.tof_map φ g
  rw [hmap]
  have ht := (tof_sum_le_length (CSF.gates hl h hh)).trans (CSF.gates_len_le hl h hh)
  omega

lemma walshWordWrap_frame (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l) {h : ℕ}
    (hh : h < Depth.kk l + 1) {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : ((Fin 2 ⊕ (Fin ((CSF.fam l).r h) ⊕ DW (bexp l) (hcL l) (jcL l) (h + 1))) ⊕
      Fin (CSF.tSeed hl h hh)) → ι)
    (en : ι) (isPost : Bool) {ld : List (Gate ι)} {U : ι → Prop} (hld : Circ.Frame ld U) :
    Circ.Frame (walshWordWrap CSF hl hh φ en isPost ld)
      (fun v => v = en ∨ (∃ x, φ x = v) ∨ U v) := by
  have hcm : Circ.Frame [Gate.cnot en (φ (.inl (.inl (if isPost then 1 else 0))))]
      (fun v => v = en ∨ (∃ x, φ x = v) ∨ U v) := by
    intro g hg v hv
    simp only [List.mem_singleton] at hg; subst hg
    simp only [Gate.wires, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
  have hmap : Circ.Frame ((CSF.gates hl h hh).map (Gate.map φ))
      (fun v => v = en ∨ (∃ x, φ x = v) ∨ U v) := by
    intro g hg v hv
    simp only [List.mem_map] at hg
    obtain ⟨g₀, -, rfl⟩ := hg
    cases g₀ <;> simp only [Gate.map, Gate.wires, List.mem_cons, List.mem_nil_iff,
      or_false] at hv <;> rcases hv with rfl | rfl | rfl <;> exact Or.inr (Or.inl ⟨_, rfl⟩)
  exact (((hcm.append (hld.mono fun _ h => Or.inr (Or.inr h))).append hmap).append
    (hld.reverse.mono fun _ h => Or.inr (Or.inr h))).append hcm

private lemma agreeOff_listFn_of_frame {ι D : Type} [Fintype ι] [DecidableEq ι]
    {dw : D → ι} {gs : List (Gate ι)}
    (hfr : Circ.Frame gs (fun v => ∀ d, dw d ≠ v)) (z' z : Bits ι) :
    AgreeOff dw (Circ.listFn gs z') (Circ.listFn gs z) ↔ AgreeOff dw z' z := by
  have fwd : ∀ (hs : List (Gate ι)), Circ.Frame hs (fun v => ∀ d, dw d ≠ v) →
      ∀ a b : Bits ι, AgreeOff dw a b → AgreeOff dw (Circ.listFn hs a) (Circ.listFn hs b) := by
    intro hs hhs a b hab v hv
    have hv' : ∀ d, dw d ≠ v := fun d h => hv ⟨d, h⟩
    exact Circ.listFn_congr_of_frame hhs a b (fun w hw => hab w fun ⟨d, hd⟩ => hw d hd) v hv'
  constructor
  · intro h
    have h' := fwd gs.reverse hfr.reverse _ _ h
    rwa [Circ.listFn_reverse_apply, Circ.listFn_reverse_apply] at h'
  · exact fwd gs hfr z' z

/-- Exact matrix action of `walshWordWrap` on any input `E` supported on clean mode/seed/scratch
wires where `ld` loads `seedFn z` onto the seed register without touching data, mode, or scratch
wires. -/
theorem listOp_walshWordWrap_mul (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l) {h : ℕ}
    (hh : h < Depth.kk l + 1) {ι : Type} [Fintype ι] [DecidableEq ι]
    {φ : ((Fin 2 ⊕ (Fin ((CSF.fam l).r h) ⊕ DW (bexp l) (hcL l) (jcL l) (h + 1))) ⊕
      Fin (CSF.tSeed hl h hh)) → ι}
    (hφ : Function.Injective φ) {en : ι} (hen : ∀ x, en ≠ φ x)
    (isPost : Bool) {ld : List (Gate ι)}
    (hld_cl : ∀ g ∈ ld, Circ.Classical g)
    (hld_fr : Circ.Frame ld (fun v =>
      (∀ d, φ (.inl (.inr (.inr d))) ≠ v) ∧
      (∀ k, φ (.inl (.inl k)) ≠ v) ∧
      (∀ t, φ (.inr t) ≠ v)))
    (seedFn : Bits ι → Bits (Fin ((CSF.fam l).r h)))
    {K_in : Type*} {E : Matrix (Bits ι) K_in ℂ}
    (hE : ∀ z c, E z c ≠ 0 →
      (∀ k, z (φ (.inl (.inl k))) = false) ∧
      (∀ t, z (φ (.inr t)) = false) ∧
      (∀ i, Circ.listFn ld z (φ (.inl (.inr (.inl i)))) = seedFn z i)) :
    Circ.listOp (walshWordWrap CSF hl hh φ en isPost ld) * E =
      walshTargetOp CSF (fun d => φ (.inl (.inr (.inr d)))) en isPost seedFn * E := by
  let m : ι := φ (.inl (.inl (if isPost then 1 else 0)))
  let dw : DW (bexp l) (hcL l) (jcL l) (h + 1) → ι := fun d => φ (.inl (.inr (.inr d)))
  let pre : List (Gate ι) := [Gate.cnot en m] ++ ld
  have hpre_cl : ∀ g ∈ pre, Circ.Classical g := by
    intro g hg
    simp only [pre, List.mem_append, List.mem_singleton] at hg
    rcases hg with rfl | hg
    · trivial
    · exact hld_cl g hg
  have hpre_fr_dw : Circ.Frame pre (fun v => ∀ d, dw d ≠ v) := by
    refine Circ.Frame.append ?_ (hld_fr.mono fun _ h => h.1)
    intro g hg v hv
    simp only [List.mem_singleton] at hg; subst hg
    simp only [Gate.wires, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl
    · intro d hd; exact hen _ hd.symm
    · intro d hd; cases hφ hd
  have hwrap : walshWordWrap CSF hl hh φ en isPost ld =
      pre ++ (CSF.gates hl h hh).map (Gate.map φ) ++ pre.reverse := by
    simp [walshWordWrap, pre, m, List.append_assoc]
  rw [hwrap, Circ.listOp_append, Circ.listOp_append, Circ.listOp_map hφ,
    Circ.listOp_classical _ (Circ.classical_reverse hpre_cl),
    Circ.listOp_classical _ hpre_cl]
  have hcol := mul_eq_smul_mul_of_col (M := mono (Circ.listFn pre.reverse) (fun _ => 1) *
      liftOp φ (Circ.listOp (CSF.gates hl h hh)) * mono (Circ.listFn pre) (fun _ => 1))
    (N := walshTargetOp CSF dw en isPost seedFn) (E := E) (c := 1)
  rw [one_smul] at hcol
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (mono (Circ.listFn pre.reverse) _),
    ← Matrix.mul_assoc _ (mono (Circ.listFn pre) _)]
  apply hcol
  intro z c hzc z'
  rw [one_mul]
  obtain ⟨hm0, hsc0, hsd⟩ := hE z c hzc
  -- Evaluate the LHS entry using `equiv_mono_mul_apply` and `mul_mono_apply`.
  let ePre : Bits ι ≃ Bits ι :=
    ⟨Circ.listFn pre.reverse, Circ.listFn pre,
      fun y => by
        have := Circ.listFn_reverse_apply pre.reverse y
        rwa [List.reverse_reverse] at this,
      Circ.listFn_reverse_apply pre⟩
  have hlhs : (mono (Circ.listFn pre.reverse) (fun _ => 1) *
      liftOp φ (Circ.listOp (CSF.gates hl h hh)) *
      mono (Circ.listFn pre) (fun _ => 1)) z' z =
      liftOp φ (Circ.listOp (CSF.gates hl h hh)) (Circ.listFn pre z') (Circ.listFn pre z) := by
    rw [mul_mono_apply, mul_one]
    have := equiv_mono_mul_apply ePre (fun _ => 1)
      (liftOp φ (Circ.listOp (CSF.gates hl h hh))) z' (Circ.listFn pre z)
    simpa [ePre] using this
  rw [hlhs]
  set u := Circ.listFn pre z with hu_def
  set u' := Circ.listFn pre z' with hu'_def
  -- Compute the wires of `u = listFn pre z`.
  have hcm_ne : en ≠ m := hen _
  have hu_eq : u = Circ.listFn ld (cnotFun en m z) := rfl
  have hcm_apply : ∀ v, cnotFun en m z v = if v = m then xor (z m) (z en) else z v :=
    Node.cnotFun_apply en m hcm_ne z
  have hu_mode : ∀ k : Fin 2, u (φ (.inl (.inl k))) =
      if k = (if isPost then 1 else 0) then z en else false := by
    intro k
    rw [hu_eq, Circ.listFn_apply_of_frame hld_fr _ _ (fun h => h.2.1 k rfl), hcm_apply]
    by_cases hk : k = (if isPost then 1 else 0)
    · subst hk
      simp [m, hm0]
    · have hne : φ (.inl (.inl k)) ≠ m := fun heq => hk (by simpa [m] using hφ heq)
      simp [hne, hk, hm0]
  have hu_sc : ∀ t : Fin (CSF.tSeed hl h hh), u (φ (.inr t)) = false := by
    intro t
    rw [hu_eq, Circ.listFn_apply_of_frame hld_fr _ _ (fun h => h.2.2 t rfl), hcm_apply]
    have hne : φ (.inr t) ≠ m := fun heq => by simpa [m] using hφ heq
    rw [if_neg hne, hsc0 t]
  have hu_sd : u ∘ (fun i => φ (.inl (.inr (.inl i)))) = seedFn z := by
    funext i
    simp only [Function.comp_apply]
    rw [hu_eq]
    have hsame : Circ.listFn ld (cnotFun en m z) (φ (.inl (.inr (.inl i)))) =
        Circ.listFn ld z (φ (.inl (.inr (.inl i)))) := by
      refine Circ.listFn_congr_of_frame hld_fr _ _ (fun w hw => ?_) _ ?_
      · rw [hcm_apply, if_neg (fun heq => hw.2.1 _ heq.symm)]
      · refine ⟨fun d heq => by simpa using hφ heq,
          fun k heq => by simpa using hφ heq,
          fun t heq => by simpa using hφ heq⟩
    rw [hsame, hsd i]
  have hu_dw : u ∘ dw = z ∘ dw :=
    funext fun d => Circ.listFn_apply_of_frame hpre_fr_dw z (dw d) (fun h => h d rfl)
  have hu'_dw : u' ∘ dw = z' ∘ dw :=
    funext fun d => Circ.listFn_apply_of_frame hpre_fr_dw z' (dw d) (fun h => h d rfl)
  -- Apply `CSF.gates_spec` on `u ∘ φ` (which has clean scratch `u ∘ sc = false`).
  have hspec_u : Circ.listOp (CSF.gates hl h hh) (u' ∘ φ) (u ∘ φ) =
      if (u' ∘ φ) ∘ Sum.inr = (fun _ => false) then
        modeSelect ((CSF.fam l).V h) ((u' ∘ φ) ∘ Sum.inl) ((u ∘ φ) ∘ Sum.inl)
      else 0 := by
    have hup : u ∘ φ = Sum.elim ((u ∘ φ) ∘ Sum.inl) (fun _ => false) := by
      funext x
      rcases x with p | t
      · rfl
      · exact hu_sc t
    rw [hup]
    have h1 := congrFun (congrFun (CSF.gates_spec hl h hh) (u' ∘ φ)) ((u ∘ φ) ∘ Sum.inl)
    rw [cleanEmb, mul_bemb_apply, bemb_mul_apply] at h1
    rw [h1]
    by_cases hsc' : (u' ∘ φ) ∘ Sum.inr = (fun _ => false)
    · rw [if_pos hsc', Finset.sum_eq_single ((u' ∘ φ) ∘ Sum.inl)]
      · have hsum : u' ∘ φ = Sum.elim ((u' ∘ φ) ∘ Sum.inl) (fun _ => false) := by
          funext x; rcases x with p | t
          · rfl
          · exact congrFun hsc' t
        rw [if_pos hsum]
        rfl
      · intro b _ hb
        rw [if_neg]
        intro heq
        apply hb
        exact congrArg (· ∘ Sum.inl) heq.symm
      · simp
    · rw [if_neg hsc']
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      intro heq
      apply hsc'
      exact congrArg (· ∘ Sum.inr) heq
  -- Match `liftOp φ ...` to `walshTargetOp`.
  rw [liftOp_apply hφ, hspec_u, Walsh.modeSelect_eq_msBlk, Walsh.msBlk_apply]
  unfold walshTargetOp
  simp only [Matrix.of_apply]
  -- Equivalence between `(AgreeOff φ u' u ∧ u' sc = 0 ∧ u' mode = u mode ∧ u' sd = u sd)` and `AgreeOff dw z' z`.
  have hcond : (AgreeOff φ u' u ∧ (u' ∘ φ) ∘ Sum.inr = (fun _ => false) ∧
      ((u' ∘ φ) ∘ Sum.inl) ∘ Sum.inl = ((u ∘ φ) ∘ Sum.inl) ∘ Sum.inl ∧
      (((u' ∘ φ) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl = (((u ∘ φ) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) ↔
      AgreeOff dw z' z := by
    rw [← agreeOff_listFn_of_frame hpre_fr_dw z' z]
    constructor
    · rintro ⟨hoff, hsc', hm', hsd'⟩ v hv
      by_cases hmem : ∃ x, φ x = v
      · obtain ⟨x, rfl⟩ := hmem
        rcases x with (k | (i | d)) | t
        · exact congrFun hm' k
        · exact congrFun hsd' i
        · exact absurd ⟨d, rfl⟩ hv
        · exact (congrFun hsc' t).trans (hu_sc t).symm
      · exact hoff v hmem
    · intro hdw
      refine ⟨fun v hv => hdw v (fun ⟨d, hd⟩ => hv ⟨.inl (.inr (.inr d)), hd⟩), ?_, ?_, ?_⟩
      · funext t
        have := hdw (φ (.inr t)) (fun ⟨d, hd⟩ => by simpa [dw] using hφ hd)
        exact this.trans (hu_sc t)
      · funext k
        exact hdw (φ (.inl (.inl k))) (fun ⟨d, hd⟩ => by simpa [dw] using hφ hd)
      · funext i
        exact hdw (φ (.inl (.inr (.inl i)))) (fun ⟨d, hd⟩ => by simpa [dw] using hφ hd)
  by_cases hdw : AgreeOff dw z' z
  · obtain ⟨hoff, hsc', hm', hsd'⟩ := hcond.2 hdw
    rw [if_pos hoff, if_pos hsc', if_pos ⟨hm', hsd'⟩, if_pos hdw]
    have hmode_eval : modeOp ((CSF.fam l).V h ((((u ∘ φ) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl))
        (((u ∘ φ) ∘ Sum.inl) ∘ Sum.inl) =
        if z en then
          (if isPost then ((CSF.fam l).V h (seedFn z))ᴴ else (CSF.fam l).V h (seedFn z))
        else 1 := by
      have hs : ((((u ∘ φ) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl) = seedFn z := hu_sd
      rw [hs]
      unfold modeOp
      have h0 := hu_mode 0
      have h1 := hu_mode 1
      cases isPost <;> cases hze : z en <;>
        simp [Function.comp_apply, h0, h1, hze]
    rw [hm', hsd', hmode_eval]
    rw [show ((((u' ∘ φ) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) = u' ∘ dw from rfl,
      show ((((u ∘ φ) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) = u ∘ dw from rfl,
      hu'_dw, hu_dw]
  · rw [if_neg hdw]
    split_ifs with h1 h2 h3
    · exact absurd (hcond.1 ⟨h1, h2, h3.1, h3.2⟩) hdw
    · rfl
    · rfl
    · rfl

/-- Singleton-record `[1]` theorem for `walshWordWrap` on arbitrary supported `E`. -/
theorem recordsAre_walshWordWrap (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l) {h : ℕ}
    (hh : h < Depth.kk l + 1) {ι : Type} [Fintype ι] [DecidableEq ι]
    {φ : ((Fin 2 ⊕ (Fin ((CSF.fam l).r h) ⊕ DW (bexp l) (hcL l) (jcL l) (h + 1))) ⊕
      Fin (CSF.tSeed hl h hh)) → ι}
    (hφ : Function.Injective φ) {en : ι} (hen : ∀ x, en ≠ φ x)
    (isPost : Bool) {ld : List (Gate ι)}
    (hld_cl : ∀ g ∈ ld, Circ.Classical g)
    (hld_fr : Circ.Frame ld (fun v =>
      (∀ d, φ (.inl (.inr (.inr d))) ≠ v) ∧
      (∀ k, φ (.inl (.inl k)) ≠ v) ∧
      (∀ t, φ (.inr t) ≠ v)))
    (seedFn : Bits ι → Bits (Fin ((CSF.fam l).r h)))
    {K_in : Type*} [Fintype K_in] [DecidableEq K_in] {E : Matrix (Bits ι) K_in ℂ}
    (hE : ∀ z c, E z c ≠ 0 →
      (∀ k, z (φ (.inl (.inl k))) = false) ∧
      (∀ t, z (φ (.inr t)) = false) ∧
      (∀ i, Circ.listFn ld z (φ (.inl (.inr (.inl i)))) = seedFn z i)) :
    RecordsAre (Circ.ofList (walshWordWrap CSF hl hh φ en isPost ld)) E
      (walshTargetOp CSF (fun d => φ (.inl (.inr (.inr d)))) en isPost seedFn * E) 1 [1] :=
  recordsAre_ofList_one (listOp_walshWordWrap_mul CSF hl hh hφ hen isPost hld_cl hld_fr seedFn hE)

/-- Pre-step specialization (`isPost = false`) loading `if z adj then s_V z else s_W z`:
applies `if z en then (if z adj then V (s_V z) else V (s_W z)) else 1` on `DW (h + 1)`. -/
lemma walshTargetOp_pre_adj (CSF : CoherentSeedFam) {l h : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (dw : DW (bexp l) (hcL l) (jcL l) (h + 1) → ι) (en adj : ι)
    (sV sW : Bits ι → Bits (Fin ((CSF.fam l).r h))) (z' z : Bits ι) :
    walshTargetOp CSF dw en false (fun y => if y adj then sV y else sW y) z' z =
      if AgreeOff dw z' z then
        (if z en then
          (if z adj then (CSF.fam l).V h (sV z) else (CSF.fam l).V h (sW z))
        else 1) (z' ∘ dw) (z ∘ dw)
      else 0 := by
  unfold walshTargetOp
  simp only [Matrix.of_apply, Bool.false_eq_true, if_false]
  split_ifs <;> rfl

/-- Post-step specialization (`isPost = true`) loading `if z adj then s_W z else s_V z`:
applies `if z en then (if z adj then (V (s_W z))ᴴ else (V (s_V z))ᴴ) else 1` on `DW (h + 1)`. -/
lemma walshTargetOp_post_adj (CSF : CoherentSeedFam) {l h : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (dw : DW (bexp l) (hcL l) (jcL l) (h + 1) → ι) (en adj : ι)
    (sV sW : Bits ι → Bits (Fin ((CSF.fam l).r h))) (z' z : Bits ι) :
    walshTargetOp CSF dw en true (fun y => if y adj then sW y else sV y) z' z =
      if AgreeOff dw z' z then
        (if z en then
          (if z adj then ((CSF.fam l).V h (sW z))ᴴ else ((CSF.fam l).V h (sV z))ᴴ)
        else 1) (z' ∘ dw) (z ∘ dw)
      else 0 := by
  unfold walshTargetOp
  simp only [Matrix.of_apply, if_true]
  split_ifs <;> rfl

end WordWrap

/-! ### Part 4: Zero-`T` `Elem` grade boundary gadgets (`preGradeG`, `postGradeG`) -/

section GradeGadgets

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Forward ancilla computation for `preGradeG`: `a1 := en ∧ adj`, `a2 := a1 ∧ ¬g`. -/
def preGradeFwd (adj en g a1 a2 : ι) : List (Gate ι) :=
  [Gate.toffoli en adj a1, Gate.x g, Gate.toffoli a1 g a2]

/-- Pre-loop grade boundary gadget (`en ∧ ¬adj ↦ XG`, `en ∧ adj ↦ PhGᴴ`, `¬en ↦ 1`).
Directly `Elem`, 5 Toffolis, 10 gates, zero `T` gates. -/
def preGradeG (adj en g a1 a2 : ι) : List (Gate ι) :=
  [Gate.x adj, Gate.toffoli en adj g, Gate.x adj] ++
    preGradeFwd adj en g a1 a2 ++ [Gate.s a2] ++ (preGradeFwd adj en g a1 a2).reverse

/-- Target operator of `preGradeG` (monomial, exact for all `(adj, en)` in superposition). -/
noncomputable def preGradeOp (adj en g : ι) : Op ι :=
  mono (fun z => if z en && !z adj then xFun g z else z)
    (fun z => if z en && z adj && !z g then Complex.I else 1)

/-- Forward ancilla computation for `postGradeG`: `a1 := en ∧ ¬adj`, `a2 := a1 ∧ ¬g`. -/
def postGradeFwd (adj en g a1 a2 : ι) : List (Gate ι) :=
  [Gate.x adj, Gate.toffoli en adj a1, Gate.x g, Gate.toffoli a1 g a2]

/-- Post-loop grade boundary gadget (`en ∧ ¬adj ↦ PhG`, `en ∧ adj ↦ XG`, `¬en ↦ 1`).
Directly `Elem`, 5 Toffolis, 10 gates, zero `T` gates. -/
def postGradeG (adj en g a1 a2 : ι) : List (Gate ι) :=
  [Gate.toffoli en adj g] ++
    postGradeFwd adj en g a1 a2 ++ [Gate.sdg a2] ++ (postGradeFwd adj en g a1 a2).reverse

/-- Target operator of `postGradeG` (monomial, exact for all `(adj, en)` in superposition). -/
noncomputable def postGradeOp (adj en g : ι) : Op ι :=
  mono (fun z => if z en && z adj then xFun g z else z)
    (fun z => if z en && !z adj && !z g then -Complex.I else 1)

/-- Pairwise distinctness of the 5 wires `(adj, en, g, a1, a2)`. -/
structure GradeWires (adj en g a1 a2 : ι) : Prop where
  adj_ne_en : adj ≠ en
  adj_ne_g  : adj ≠ g
  adj_ne_a1 : adj ≠ a1
  adj_ne_a2 : adj ≠ a2
  en_ne_g   : en ≠ g
  en_ne_a1  : en ≠ a1
  en_ne_a2  : en ≠ a2
  g_ne_a1   : g ≠ a1
  g_ne_a2   : g ≠ a2
  a1_ne_a2  : a1 ≠ a2

lemma preGradeG_elem {adj en g a1 a2 : ι} (W : GradeWires adj en g a1 a2) :
    ∀ gt ∈ preGradeG adj en g a1 a2, gt.Elem := by
  intro gt hgt
  simp only [preGradeG, preGradeFwd, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.mem_cons, List.mem_nil_iff, or_false] at hgt
  rcases hgt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · exact ⟨W.adj_ne_en.symm, W.en_ne_g, W.adj_ne_g⟩
  · trivial
  · exact ⟨W.adj_ne_en.symm, W.en_ne_a1, W.adj_ne_a1⟩
  · trivial
  · exact ⟨W.g_ne_a1.symm, W.a1_ne_a2, W.g_ne_a2⟩
  · trivial
  · exact ⟨W.g_ne_a1.symm, W.a1_ne_a2, W.g_ne_a2⟩
  · trivial
  · exact ⟨W.adj_ne_en.symm, W.en_ne_a1, W.adj_ne_a1⟩

lemma postGradeG_elem {adj en g a1 a2 : ι} (W : GradeWires adj en g a1 a2) :
    ∀ gt ∈ postGradeG adj en g a1 a2, gt.Elem := by
  intro gt hgt
  simp only [postGradeG, postGradeFwd, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.mem_cons, List.mem_nil_iff, or_false] at hgt
  rcases hgt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨W.adj_ne_en.symm, W.en_ne_g, W.adj_ne_g⟩
  · trivial
  · exact ⟨W.adj_ne_en.symm, W.en_ne_a1, W.adj_ne_a1⟩
  · trivial
  · exact ⟨W.g_ne_a1.symm, W.a1_ne_a2, W.g_ne_a2⟩
  · trivial
  · exact ⟨W.g_ne_a1.symm, W.a1_ne_a2, W.g_ne_a2⟩
  · trivial
  · exact ⟨W.adj_ne_en.symm, W.en_ne_a1, W.adj_ne_a1⟩
  · trivial

lemma tof_preGradeG_le (adj en g a1 a2 : ι) :
    ((preGradeG adj en g a1 a2).map Gate.tof).sum ≤ 8 := by
  simp [preGradeG, preGradeFwd, Gate.tof]

lemma length_preGradeG_le (adj en g a1 a2 : ι) :
    (preGradeG adj en g a1 a2).length ≤ 20 := by
  simp [preGradeG, preGradeFwd]

lemma tof_postGradeG_le (adj en g a1 a2 : ι) :
    ((postGradeG adj en g a1 a2).map Gate.tof).sum ≤ 8 := by
  simp [postGradeG, postGradeFwd, Gate.tof]

lemma length_postGradeG_le (adj en g a1 a2 : ι) :
    (postGradeG adj en g a1 a2).length ≤ 20 := by
  simp [postGradeG, postGradeFwd]

lemma preGradeG_frame (adj en g a1 a2 : ι) :
    Circ.Frame (preGradeG adj en g a1 a2)
      (fun v => v = adj ∨ v = en ∨ v = g ∨ v = a1 ∨ v = a2) := by
  intro gt hgt v hv
  simp only [preGradeG, preGradeFwd, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.mem_cons, List.mem_nil_iff, or_false] at hgt
  rcases hgt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.mem_nil_iff, or_false] at hv <;>
    rcases hv with rfl | rfl | rfl <;> simp

lemma postGradeG_frame (adj en g a1 a2 : ι) :
    Circ.Frame (postGradeG adj en g a1 a2)
      (fun v => v = adj ∨ v = en ∨ v = g ∨ v = a1 ∨ v = a2) := by
  intro gt hgt v hv
  simp only [postGradeG, postGradeFwd, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.mem_cons, List.mem_nil_iff, or_false] at hgt
  rcases hgt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.mem_nil_iff, or_false] at hv <;>
    rcases hv with rfl | rfl | rfl <;> simp

/-- Exact action of `preGradeG` on arbitrary `E` supported on clean ancillas `a1 = a2 = false`. -/
theorem listOp_preGradeG_mul {adj en g a1 a2 : ι} (W : GradeWires adj en g a1 a2)
    {K_in : Type*} {E : Matrix (Bits ι) K_in ℂ}
    (hE : ∀ z c, E z c ≠ 0 → z a1 = false ∧ z a2 = false) :
    Circ.listOp (preGradeG adj en g a1 a2) * E = preGradeOp adj en g * E := by
  have hcl_x : ∀ gt ∈ [Gate.x adj, Gate.toffoli en adj g, Gate.x adj], Circ.Classical gt := by
    intro gt hgt; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hgt
    rcases hgt with rfl | rfl | rfl <;> trivial
  have hcl_f : ∀ gt ∈ preGradeFwd adj en g a1 a2, Circ.Classical gt := by
    intro gt hgt; simp only [preGradeFwd, List.mem_cons, List.mem_nil_iff, or_false] at hgt
    rcases hgt with rfl | rfl | rfl <;> trivial
  have hdiag : Circ.Diag [Gate.s a2] := fun gt hgt => by
    simp only [List.mem_singleton] at hgt; subst hgt; exact ⟨rfl, rfl⟩
  have hsplit : preGradeG adj en g a1 a2 =
      [Gate.x adj, Gate.toffoli en adj g, Gate.x adj] ++
        (preGradeFwd adj en g a1 a2 ++ [Gate.s a2] ++ (preGradeFwd adj en g a1 a2).reverse) := by
    simp [preGradeG, List.append_assoc]
  rw [hsplit, Circ.listOp_append, Circ.listOp_classical _ hcl_x,
    Circ.listOp_compute_phase_uncompute _ _ hcl_f hdiag, mono_mul_mono]
  unfold preGradeOp
  apply mono_mul_congr_supp E
  intro z c hzc
  obtain ⟨ha1, ha2⟩ := hE z c hzc
  have hfn_x : Circ.listFn [Gate.x adj, Gate.toffoli en adj g, Gate.x adj] z =
      if z en && !z adj then xFun g z else z := by
    funext v
    change xFun adj (tofFun en adj g (xFun adj z)) v = _
    simp only [xFun]
    by_cases hv : v = adj
    · rw [hv]
      simp only [Function.update_self, Node.tofFun_apply en adj g W.en_ne_g W.adj_ne_g,
        if_neg W.adj_ne_g, Bool.not_not]
      split_ifs
      · simp [Function.update_of_ne W.adj_ne_g]
      · rfl
    · simp only [Function.update_of_ne hv, Node.tofFun_apply en adj g W.en_ne_g W.adj_ne_g,
        Function.update_of_ne W.adj_ne_en.symm, Function.update_self]
      by_cases hvg : v = g
      · subst hvg
        simp only [if_pos rfl, Function.update_of_ne W.adj_ne_g.symm]
        rcases Bool.eq_false_or_eq_true (z en) with hze | hze <;>
          rcases Bool.eq_false_or_eq_true (z adj) with hza | hza <;>
          simp [hze, hza]
      · simp only [if_neg hvg]
        split_ifs
        · simp [Function.update_of_ne hvg]
        · rfl
  refine ⟨by simpa only [Function.comp_apply, id] using hfn_x, ?_⟩
  simp only [mul_one, hfn_x]
  set y := if z en && !z adj then xFun g z else z
  have hy_en : y en = z en := by
    dsimp only [y]; split_ifs <;> simp [xFun, Function.update_of_ne W.en_ne_g]
  have hy_adj : y adj = z adj := by
    dsimp only [y]; split_ifs <;> simp [xFun, Function.update_of_ne W.adj_ne_g]
  have hy_a1 : y a1 = false := by
    dsimp only [y]; split_ifs <;> simp [xFun, Function.update_of_ne W.g_ne_a1.symm, ha1]
  have hy_a2 : y a2 = false := by
    dsimp only [y]; split_ifs <;> simp [xFun, Function.update_of_ne W.g_ne_a2.symm, ha2]
  have hy_g : z adj = true → y g = z g := by
    intro h; simp [y, h]
  have hf_a2 : Circ.listFn (preGradeFwd adj en g a1 a2) y a2 = (z en && z adj && !z g) := by
    change tofFun a1 g a2 (xFun g (tofFun en adj a1 y)) a2 = _
    rw [Node.tofFun_apply a1 g a2 W.a1_ne_a2 W.g_ne_a2, if_pos rfl]
    simp only [xFun, Function.update_of_ne W.g_ne_a2.symm, Function.update_of_ne W.g_ne_a1.symm,
      Function.update_self, Node.tofFun_apply en adj a1 W.en_ne_a1 W.adj_ne_a1,
      if_neg W.a1_ne_a2.symm, if_pos rfl, if_neg W.g_ne_a1, hy_a2, hy_a1, hy_en, hy_adj,
      Bool.false_xor]
    cases hze : z en <;> cases hza : z adj
    · simp
    · simp
    · simp
    · simp [hy_g hza]
  simp only [Circ.listPh, Gate.fn, Gate.ph, id, mul_one, one_mul, phaseOn, hf_a2]

/-- Exact action of `postGradeG` on arbitrary `E` supported on clean ancillas `a1 = a2 = false`. -/
theorem listOp_postGradeG_mul {adj en g a1 a2 : ι} (W : GradeWires adj en g a1 a2)
    {K_in : Type*} {E : Matrix (Bits ι) K_in ℂ}
    (hE : ∀ z c, E z c ≠ 0 → z a1 = false ∧ z a2 = false) :
    Circ.listOp (postGradeG adj en g a1 a2) * E = postGradeOp adj en g * E := by
  have hcl_x : ∀ gt ∈ [Gate.toffoli en adj g], Circ.Classical gt := by
    intro gt hgt; simp only [List.mem_singleton] at hgt; subst hgt; trivial
  have hcl_f : ∀ gt ∈ postGradeFwd adj en g a1 a2, Circ.Classical gt := by
    intro gt hgt; simp only [postGradeFwd, List.mem_cons, List.mem_nil_iff, or_false] at hgt
    rcases hgt with rfl | rfl | rfl | rfl <;> trivial
  have hdiag : Circ.Diag [Gate.sdg a2] := fun gt hgt => by
    simp only [List.mem_singleton] at hgt; subst hgt; exact ⟨rfl, rfl⟩
  have hsplit : postGradeG adj en g a1 a2 =
      [Gate.toffoli en adj g] ++
        (postGradeFwd adj en g a1 a2 ++ [Gate.sdg a2] ++ (postGradeFwd adj en g a1 a2).reverse) := by
    simp [postGradeG, List.append_assoc]
  rw [hsplit, Circ.listOp_append, Circ.listOp_classical _ hcl_x,
    Circ.listOp_compute_phase_uncompute _ _ hcl_f hdiag, mono_mul_mono]
  unfold postGradeOp
  apply mono_mul_congr_supp E
  intro z c hzc
  obtain ⟨ha1, ha2⟩ := hE z c hzc
  have hfn_x : Circ.listFn [Gate.toffoli en adj g] z =
      if z en && z adj then xFun g z else z := by
    funext v
    change tofFun en adj g z v = _
    rw [Node.tofFun_apply en adj g W.en_ne_g W.adj_ne_g]
    by_cases hvg : v = g
    · subst hvg
      cases hze : z en <;> cases hza : z adj <;> simp [xFun, hze, hza]
    · simp only [if_neg hvg]
      split_ifs
      · simp [xFun, Function.update_of_ne hvg]
      · rfl
  refine ⟨by simpa only [Function.comp_apply, id] using hfn_x, ?_⟩
  simp only [mul_one, hfn_x]
  set y := if z en && z adj then xFun g z else z
  have hy_en : y en = z en := by
    dsimp only [y]; split_ifs <;> simp [xFun, Function.update_of_ne W.en_ne_g]
  have hy_adj : y adj = z adj := by
    dsimp only [y]; split_ifs <;> simp [xFun, Function.update_of_ne W.adj_ne_g]
  have hy_a1 : y a1 = false := by
    dsimp only [y]; split_ifs <;> simp [xFun, Function.update_of_ne W.g_ne_a1.symm, ha1]
  have hy_a2 : y a2 = false := by
    dsimp only [y]; split_ifs <;> simp [xFun, Function.update_of_ne W.g_ne_a2.symm, ha2]
  have hy_g : z adj = false → y g = z g := by
    intro h; simp [y, h]
  have hf_a2 : Circ.listFn (postGradeFwd adj en g a1 a2) y a2 = (z en && !z adj && !z g) := by
    change tofFun a1 g a2 (xFun g (tofFun en adj a1 (xFun adj y))) a2 = _
    rw [Node.tofFun_apply a1 g a2 W.a1_ne_a2 W.g_ne_a2, if_pos rfl]
    simp only [xFun, Function.update_of_ne W.g_ne_a2.symm, Function.update_of_ne W.g_ne_a1.symm,
      Function.update_self, Node.tofFun_apply en adj a1 W.en_ne_a1 W.adj_ne_a1,
      if_neg W.a1_ne_a2.symm, if_pos rfl, if_neg W.g_ne_a1,
      Function.update_of_ne W.adj_ne_a2.symm, Function.update_of_ne W.adj_ne_a1.symm,
      Function.update_of_ne W.adj_ne_en.symm, Function.update_of_ne W.adj_ne_g.symm,
      hy_a2, hy_a1, hy_en, hy_adj, Bool.false_xor]
    cases hze : z en <;> cases hza : z adj
    · simp
    · simp
    · simp [hy_g hza]
    · simp
  simp only [Circ.listPh, Gate.fn, Gate.ph, id, mul_one, one_mul, phaseOn, hf_a2]

/-- On inputs with fixed mode `(adj = a, en = e)`, `preGradeOp` matches `Prog.XG` / `Prog.PhGᴴ` / `1`
lifted along any injective node placement `φ` mapping `Prog.gN` to `g`. -/
lemma preGradeOp_eq_liftOp {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW]
    [Fintype CD] [DecidableEq CD] {φ : NW h j CW CD → ι} (hφ : Function.Injective φ)
    {adj en : ι} (a e : Bool) {K_in : Type*} {E : Matrix (Bits ι) K_in ℂ}
    (hE : ∀ z c, E z c ≠ 0 → z adj = a ∧ z en = e) :
    preGradeOp adj en (φ Prog.gN) * E =
      liftOp φ (if e then (if a then (Prog.PhG : Op (NW h j CW CD))ᴴ else Prog.XG) else 1) * E := by
  have hPhGAdj : (Prog.PhG : Op (NW h j CW CD))ᴴ =
      mono id (fun y => if y Prog.gN then (1 : ℂ) else Complex.I) := by
    unfold Prog.PhG
    rw [show (id : Bits (NW h j CW CD) → Bits (NW h j CW CD)) = Equiv.refl _ from rfl,
      conjTranspose_mono_equiv]
    congr 1
    funext y
    simp only [Equiv.refl_symm, Equiv.refl_apply]
    split_ifs <;> simp [Complex.conj_I]
  cases e
  · simp only [Bool.false_eq_true, if_false, liftOp_one hφ, Matrix.one_mul]
    conv_rhs => rw [← Matrix.one_mul E, ← mono_id_one]
    unfold preGradeOp
    apply mono_mul_congr_supp E
    intro z c hzc
    simp [(hE z c hzc).2]
  · cases a
    · simp only [if_true, Bool.false_eq_true, if_false]
      unfold Prog.XG preGradeOp
      rw [liftOp_mono hφ]
      apply mono_mul_congr_supp E
      intro z c hzc
      obtain ⟨ha, he⟩ := hE z c hzc
      simp only [ha, he, Bool.not_false, Bool.and_self, if_true, Bool.and_false,
        Bool.false_and, if_false]
      refine ⟨?_, rfl⟩
      unfold xFun
      rw [extend_update hφ]
      rfl
    · simp only [if_true, hPhGAdj]
      unfold preGradeOp
      rw [liftOp_mono hφ]
      apply mono_mul_congr_supp E
      intro z c hzc
      obtain ⟨ha, he⟩ := hE z c hzc
      simp only [ha, he, Bool.not_true, Bool.and_false, if_false, Bool.and_self,
        Bool.true_and, Function.comp_apply]
      refine ⟨(extend_comp_self hφ z).symm, ?_⟩
      rcases Bool.eq_false_or_eq_true (z (φ Prog.gN)) with hzg | hzg <;> simp [hzg]

/-- On inputs with fixed mode `(adj = a, en = e)`, `postGradeOp` matches `Prog.PhG` / `Prog.XG` / `1`
lifted along any injective node placement `φ` mapping `Prog.gN` to `g`. -/
lemma postGradeOp_eq_liftOp {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW]
    [Fintype CD] [DecidableEq CD] {φ : NW h j CW CD → ι} (hφ : Function.Injective φ)
    {adj en : ι} (a e : Bool) {K_in : Type*} {E : Matrix (Bits ι) K_in ℂ}
    (hE : ∀ z c, E z c ≠ 0 → z adj = a ∧ z en = e) :
    postGradeOp adj en (φ Prog.gN) * E =
      liftOp φ (if e then (if a then (Prog.XG : Op (NW h j CW CD)) else Prog.PhG) else 1) * E := by
  cases e
  · simp only [Bool.false_eq_true, if_false, liftOp_one hφ, Matrix.one_mul]
    conv_rhs => rw [← Matrix.one_mul E, ← mono_id_one]
    unfold postGradeOp
    apply mono_mul_congr_supp E
    intro z c hzc
    simp [(hE z c hzc).2]
  · cases a
    · simp only [if_true, Bool.false_eq_true, if_false]
      unfold Prog.PhG postGradeOp
      rw [liftOp_mono hφ]
      apply mono_mul_congr_supp E
      intro z c hzc
      obtain ⟨ha, he⟩ := hE z c hzc
      simp only [ha, he, Bool.and_false, if_false, Bool.not_false, Bool.and_self,
        Bool.true_and, Function.comp_apply]
      refine ⟨(extend_comp_self hφ z).symm, ?_⟩
      rcases Bool.eq_false_or_eq_true (z (φ Prog.gN)) with hzg | hzg <;> simp [hzg]
    · simp only [if_true]
      unfold Prog.XG postGradeOp
      rw [liftOp_mono hφ]
      apply mono_mul_congr_supp E
      intro z c hzc
      obtain ⟨ha, he⟩ := hE z c hzc
      simp only [ha, he, Bool.and_self, if_true, Bool.not_true, Bool.and_false,
        Bool.false_and, if_false]
      refine ⟨?_, rfl⟩
      unfold xFun
      rw [extend_update hφ]
      rfl

end GradeGadgets

/-! ### Part 5: Zero-`T` `Elem` selector sign & flag gadget (`selSignFlagG`) -/

section SelSignFlag

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Wire distinctness assumptions for `selSignFlagG`. -/
structure SelSignWires (en : ι) (sel : Fin 4 → ι) (flag a0 a1 a2 : ι) : Prop where
  sel_inj   : Function.Injective sel
  en_ne_sel : ∀ i, en ≠ sel i
  en_ne_f   : en ≠ flag
  en_ne_a0  : en ≠ a0
  en_ne_a1  : en ≠ a1
  en_ne_a2  : en ≠ a2
  f_ne_sel  : ∀ i, flag ≠ sel i
  f_ne_a0   : flag ≠ a0
  f_ne_a1   : flag ≠ a1
  f_ne_a2   : flag ≠ a2
  a0_ne_sel : ∀ i, a0 ≠ sel i
  a1_ne_sel : ∀ i, a1 ≠ sel i
  a2_ne_sel : ∀ i, a2 ≠ sel i
  a0_ne_a1  : a0 ≠ a1
  a0_ne_a2  : a0 ≠ a2
  a1_ne_a2  : a1 ≠ a2

/-- Forward ancilla computation: `a0 := sel 0 ∧ sel 1`, `a1 := en ∧ a0`, `a2 := sel 2 ∧ sel 3`. -/
def selSignFwd (en : ι) (sel : Fin 4 → ι) (a0 a1 a2 : ι) : List (Gate ι) :=
  [Gate.toffoli (sel 0) (sel 1) a0, Gate.toffoli en a0 a1, Gate.toffoli (sel 2) (sel 3) a2]

/-- Zero-`T` `Elem` selector sign & flag gadget: applies `(-1)` on `en ∧ negB sel` and flips
`flag` on `en ∧ flagB sel`. Directly `Elem`, 7 Toffolis, 11 gates. -/
def selSignFlagG (en : ι) (sel : Fin 4 → ι) (flag a0 a1 a2 : ι) : List (Gate ι) :=
  selSignFwd en sel a0 a1 a2 ++
    [Gate.z a1, Gate.h a2, Gate.cnot a1 a2, Gate.h a2, Gate.toffoli a1 a2 flag] ++
    (selSignFwd en sel a0 a1 a2).reverse

/-- Target operator of `selSignFlagG`, matching `Node.tmN4_eq`. -/
noncomputable def selSignFlagOp (en : ι) (sel : Fin 4 → ι) (flag : ι) : Op ι :=
  mono (fun z => if z en && Node.flagB (z ∘ sel) then xFun flag z else z)
    (fun z => if z en && Node.negB (z ∘ sel) then -1 else 1)

lemma selSignFlagG_elem {en : ι} {sel : Fin 4 → ι} {flag a0 a1 a2 : ι}
    (W : SelSignWires en sel flag a0 a1 a2) :
    ∀ g ∈ selSignFlagG en sel flag a0 a1 a2, g.Elem := by
  intro g hg
  simp only [selSignFlagG, selSignFwd, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun h => absurd (W.sel_inj h) (by decide), (W.a0_ne_sel 0).symm, (W.a0_ne_sel 1).symm⟩
  · exact ⟨W.en_ne_a0, W.en_ne_a1, W.a0_ne_a1⟩
  · exact ⟨fun h => absurd (W.sel_inj h) (by decide), (W.a2_ne_sel 2).symm, (W.a2_ne_sel 3).symm⟩
  · trivial
  · trivial
  · exact W.a1_ne_a2
  · trivial
  · exact ⟨W.a1_ne_a2, W.f_ne_a1.symm, W.f_ne_a2.symm⟩
  · exact ⟨fun h => absurd (W.sel_inj h) (by decide), (W.a2_ne_sel 2).symm, (W.a2_ne_sel 3).symm⟩
  · exact ⟨W.en_ne_a0, W.en_ne_a1, W.a0_ne_a1⟩
  · exact ⟨fun h => absurd (W.sel_inj h) (by decide), (W.a0_ne_sel 0).symm, (W.a0_ne_sel 1).symm⟩

lemma tof_selSignFlagG_le (en : ι) (sel : Fin 4 → ι) (flag a0 a1 a2 : ι) :
    ((selSignFlagG en sel flag a0 a1 a2).map Gate.tof).sum ≤ 12 := by
  simp [selSignFlagG, selSignFwd, Gate.tof]

lemma length_selSignFlagG_le (en : ι) (sel : Fin 4 → ι) (flag a0 a1 a2 : ι) :
    (selSignFlagG en sel flag a0 a1 a2).length ≤ 36 := by
  simp [selSignFlagG, selSignFwd]

lemma selSignFlagG_frame (en : ι) (sel : Fin 4 → ι) (flag a0 a1 a2 : ι) :
    Circ.Frame (selSignFlagG en sel flag a0 a1 a2)
      (fun v => v = en ∨ (∃ i, sel i = v) ∨ v = flag ∨ v = a0 ∨ v = a1 ∨ v = a2) := by
  intro g hg v hv
  simp only [selSignFlagG, selSignFwd, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.mem_nil_iff, or_false] at hv <;>
    rcases hv with rfl | rfl | rfl <;> first | simp | (right; left; exact ⟨_, rfl⟩)

/-- Exact action of `selSignFlagG` on arbitrary `E` supported on clean ancillas `a0 = a1 = a2 = false`. -/
theorem listOp_selSignFlagG_mul {en : ι} {sel : Fin 4 → ι} {flag a0 a1 a2 : ι}
    (W : SelSignWires en sel flag a0 a1 a2) {K_in : Type*} {E : Matrix (Bits ι) K_in ℂ}
    (hE : ∀ z c, E z c ≠ 0 → z a0 = false ∧ z a1 = false ∧ z a2 = false) :
    Circ.listOp (selSignFlagG en sel flag a0 a1 a2) * E =
      selSignFlagOp en sel flag * E := by
  set fwd := selSignFwd en sel a0 a1 a2
  have hcl : ∀ g ∈ fwd, Circ.Classical g := by
    intro g hg; simp only [fwd, selSignFwd, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> trivial
  have hfr_f : Circ.Frame fwd (fun v => v ≠ flag) := by
    intro g hg v hv
    simp only [fwd, selSignFwd, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      simp only [Gate.wires, List.mem_cons, List.mem_nil_iff, or_false] at hv <;>
      rcases hv with rfl | rfl | rfl
    · exact (W.f_ne_sel 0).symm
    · exact (W.f_ne_sel 1).symm
    · exact W.f_ne_a0.symm
    · exact W.en_ne_f
    · exact W.f_ne_a0.symm
    · exact W.f_ne_a1.symm
    · exact (W.f_ne_sel 2).symm
    · exact (W.f_ne_sel 3).symm
    · exact W.f_ne_a2.symm
  have hcz : Circ.listOp [Gate.h a2, Gate.cnot a1 a2, Gate.h a2] = (Gate.cz a1 a2).op := by
    have h := Gate.listOp_legal (Gate.cz a1 a2)
    simpa [Gate.legal, W.a1_ne_a2] using h
  have hmid : Circ.listOp [Gate.z a1, Gate.h a2, Gate.cnot a1 a2, Gate.h a2,
      Gate.toffoli a1 a2 flag] =
      mono (tofFun a1 a2 flag) (fun y => if y a1 && !y a2 then -1 else 1) := by
    have hsp : [Gate.z a1, Gate.h a2, Gate.cnot a1 a2, Gate.h a2, Gate.toffoli a1 a2 flag] =
        [Gate.z a1] ++ [Gate.h a2, Gate.cnot a1 a2, Gate.h a2] ++ [Gate.toffoli a1 a2 flag] := rfl
    rw [hsp, Circ.listOp_append, Circ.listOp_append, hcz]
    simp only [Circ.listOp, Matrix.one_mul]
    rw [Gate.op_eq_mono (Gate.toffoli a1 a2 flag) rfl, Gate.op_eq_mono (Gate.cz a1 a2) rfl,
      Gate.op_eq_mono (Gate.z a1) rfl, mono_mul_mono, mono_mul_mono]
    congr 1
    funext y
    simp only [Gate.ph, Gate.fn, id, czPhase, phaseOn, one_mul]
    rcases Bool.eq_false_or_eq_true (y a1) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (y a2) with h2 | h2 <;> simp [h1, h2]
  rw [selSignFlagG, Circ.listOp_append, Circ.listOp_append, hmid,
    Circ.listOp_classical _ (Circ.classical_reverse hcl),
    Circ.listOp_classical _ hcl, mono_mul_mono, mono_mul_mono]
  unfold selSignFlagOp
  apply mono_mul_congr_supp E
  intro z c hzc
  obtain ⟨ha0, ha1, ha2⟩ := hE z c hzc
  have hf_a0 : Circ.listFn fwd z a0 = (z (sel 0) && z (sel 1)) := by
    change tofFun (sel 2) (sel 3) a2 (tofFun en a0 a1 (tofFun (sel 0) (sel 1) a0 z)) a0 = _
    simp only [Node.tofFun_apply (sel 2) (sel 3) a2 (W.a2_ne_sel 2).symm (W.a2_ne_sel 3).symm,
      if_neg W.a0_ne_a2,
      Node.tofFun_apply en a0 a1 W.en_ne_a1 W.a0_ne_a1, if_neg W.a0_ne_a1,
      Node.tofFun_apply (sel 0) (sel 1) a0 (W.a0_ne_sel 0).symm (W.a0_ne_sel 1).symm,
      ite_true, ha0, Bool.false_xor]
  have hf_a1 : Circ.listFn fwd z a1 = (z en && z (sel 0) && z (sel 1)) := by
    change tofFun (sel 2) (sel 3) a2 (tofFun en a0 a1 (tofFun (sel 0) (sel 1) a0 z)) a1 = _
    simp only [Node.tofFun_apply (sel 2) (sel 3) a2 (W.a2_ne_sel 2).symm (W.a2_ne_sel 3).symm,
      if_neg W.a1_ne_a2,
      Node.tofFun_apply en a0 a1 W.en_ne_a1 W.a0_ne_a1, ite_true,
      Node.tofFun_apply (sel 0) (sel 1) a0 (W.a0_ne_sel 0).symm (W.a0_ne_sel 1).symm,
      if_neg W.a0_ne_a1.symm, if_neg W.en_ne_a0, ha0, ha1,
      Bool.false_xor, Bool.and_assoc]
  have hf_a2 : Circ.listFn fwd z a2 = (z (sel 2) && z (sel 3)) := by
    change tofFun (sel 2) (sel 3) a2 (tofFun en a0 a1 (tofFun (sel 0) (sel 1) a0 z)) a2 = _
    simp only [Node.tofFun_apply (sel 2) (sel 3) a2 (W.a2_ne_sel 2).symm (W.a2_ne_sel 3).symm,
      ite_true,
      Node.tofFun_apply en a0 a1 W.en_ne_a1 W.a0_ne_a1,
      if_neg W.a1_ne_a2.symm, if_neg (W.a1_ne_sel 2).symm, if_neg (W.a1_ne_sel 3).symm,
      Node.tofFun_apply (sel 0) (sel 1) a0 (W.a0_ne_sel 0).symm (W.a0_ne_sel 1).symm,
      if_neg W.a0_ne_a2.symm, if_neg (W.a0_ne_sel 2).symm, if_neg (W.a0_ne_sel 3).symm,
      ha2, Bool.false_xor]
  constructor
  · simp only [Function.comp_apply]
    set y := Circ.listFn fwd z with hy
    have hfl : y flag = z flag := Circ.listFn_apply_of_frame hfr_f z flag (fun h => h rfl)
    funext v
    by_cases hvf : v = flag
    · rw [hvf]
      rw [Circ.listFn_apply_of_frame hfr_f.reverse _ flag (fun h => h rfl),
        Node.tofFun_apply a1 a2 flag W.f_ne_a1.symm W.f_ne_a2.symm, if_pos rfl, hfl,
        hf_a1, hf_a2]
      unfold Node.flagB
      simp only [Function.comp_apply, Bool.and_assoc]
      cases h0 : z en <;> cases h1 : z (sel 0) <;> cases h2 : z (sel 1) <;>
        cases h3 : z (sel 2) <;> cases h4 : z (sel 3) <;> simp [xFun, h0, h1, h2, h3, h4]
    · have hcongr := Circ.listFn_congr_of_frame hfr_f.reverse (tofFun a1 a2 flag y) y
        (fun w hw => by
          rw [Node.tofFun_apply a1 a2 flag W.f_ne_a1.symm W.f_ne_a2.symm, if_neg hw]) v hvf
      rw [hcongr, hy, Circ.listFn_reverse_apply]
      split_ifs
      · simp [xFun, Function.update_of_ne hvf]
      · rfl
  · simp only [Function.comp_apply, one_mul, mul_one, hf_a1, hf_a2]
    unfold Node.negB
    simp only [Function.comp_apply, Bool.and_assoc]

/-- Match between `selSignFlagOp` on fixed `en = e` and the selector sign & flag operator of
`Node.tmN4_eq` lifted along an injective placement `φ : Fin 4 ⊕ (Unit ⊕ X) → ι`. -/
lemma selSignFlagOp_eq_liftOp {X : Type} [Fintype X] [DecidableEq X]
    {φ : Fin 4 ⊕ (Unit ⊕ X) → ι} (hφ : Function.Injective φ) {en : ι} (e : Bool)
    {K_in : Type*} {E : Matrix (Bits ι) K_in ℂ} (hE : ∀ z c, E z c ≠ 0 → z en = e) :
    selSignFlagOp en (fun i => φ (.inl i)) (φ (.inr (.inl ()))) * E =
      liftOp φ (selOpG fun b : Bits (Fin 4) =>
        (if e && Node.negB b then -1 else 1 : ℂ) •
          (if e && Node.flagB b then (flagFlip : Op (Unit ⊕ X)) else 1)) * E := by
  have hsel_mono : (selOpG fun b : Bits (Fin 4) =>
      (if e && Node.negB b then -1 else 1 : ℂ) •
        (if e && Node.flagB b then (flagFlip : Op (Unit ⊕ X)) else 1)) =
      mono (fun r : Bits (Fin 4 ⊕ (Unit ⊕ X)) =>
        if e && Node.flagB (r ∘ Sum.inl) then xFun (.inr (.inl ())) r else r)
      (fun r => if e && Node.negB (r ∘ Sum.inl) then -1 else 1) := by
    ext r r'
    simp only [selOpG, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mono_apply]
    by_cases hl : r ∘ Sum.inl = r' ∘ Sum.inl
    · rw [if_pos hl]
      by_cases hf : (e && Node.flagB (r' ∘ Sum.inl)) = true
      · have hfl : (e && Node.flagB (r ∘ Sum.inl)) = true := by rwa [hl]
        rw [if_pos hfl, if_pos hf]
        have hfl_eq : (flagFlip : Op (Unit ⊕ X)) (r ∘ Sum.inr) (r' ∘ Sum.inr) =
            if r = xFun (.inr (.inl ())) r' then 1 else 0 := by
          unfold flagFlip
          change mono (xFun (.inl ())) (fun _ => 1) (r ∘ Sum.inr) (r' ∘ Sum.inr) = _
          rw [mono_apply]
          congr 1
          apply propext
          constructor
          · intro hr
            funext v
            rcases v with i | u
            · exact (congrFun hl i).trans (by simp [xFun])
            · exact (congrFun hr u).trans (by
                rcases u with ⟨⟩ | x <;> simp [xFun])
          · intro hr
            funext u
            have := congrFun hr (.inr u)
            simpa [xFun] using this
        rw [hfl_eq, hl]
        split_ifs <;> simp
      · have hfl : ¬((e && Node.flagB (r ∘ Sum.inl)) = true) := by rwa [hl]
        rw [if_neg hfl, if_neg hf, Matrix.one_apply, hl]
        have heq : (r ∘ Sum.inr = r' ∘ Sum.inr) ↔ r = r' := by
          constructor
          · intro h; funext v; rcases v with i | u
            · exact congrFun hl i
            · exact congrFun h u
          · intro h; rw [h]
        by_cases hrr : r = r'
        · simp [hrr, heq.2 hrr]
        · simp [hrr, mt heq.1 hrr]
    · rw [if_neg hl]
      have hne : r ≠ if e && Node.flagB (r' ∘ Sum.inl) then xFun (.inr (.inl ())) r' else r' := by
        intro h
        apply hl
        rw [h]
        split_ifs <;> (funext i; simp [xFun])
      rw [if_neg hne]
  rw [hsel_mono, liftOp_mono hφ]
  unfold selSignFlagOp
  apply mono_mul_congr_supp E
  intro z c hzc
  have he := hE z c hzc
  have hsub : (z ∘ fun i => φ (Sum.inl i)) = (z ∘ φ) ∘ Sum.inl := rfl
  simp only [he, hsub, and_true]
  by_cases hf : (e && Node.flagB ((z ∘ φ) ∘ Sum.inl)) = true
  · rw [if_pos hf, if_pos hf]
    unfold xFun
    rw [extend_update hφ]
    rfl
  · rw [if_neg hf, if_neg hf]
    exact (extend_comp_self hφ z).symm

end SelSignFlag

/-! ### Part 6: Zero-Toffoli `Elem` root mode conversion (`modeConvG`) -/

section ModeConv

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Root mode conversion: computes `adj := μ 1` and `en := μ 0 ^^ μ 1` into clean wires `adj, en`
using 3 CNOTs and 0 Toffolis, preserving both disabled encodings `(0, 0)` and `(1, 1)`. -/
def modeConvG (μ : Fin 2 → ι) (adj en : ι) : List (Gate ι) :=
  [Gate.cnot (μ 1) adj, Gate.cnot (μ 0) en, Gate.cnot (μ 1) en]

lemma modeConvG_classical (μ : Fin 2 → ι) (adj en : ι) :
    ∀ g ∈ modeConvG μ adj en, Circ.Classical g := by
  intro g hg
  simp only [modeConvG, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> trivial

lemma modeConvG_elem {μ : Fin 2 → ι} {adj en : ι}
    (h1a : μ 1 ≠ adj) (h0e : μ 0 ≠ en) (h1e : μ 1 ≠ en) :
    ∀ g ∈ modeConvG μ adj en, g.Elem := by
  intro g hg
  simp only [modeConvG, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact h1a
  · exact h0e
  · exact h1e

lemma tof_modeConvG (μ : Fin 2 → ι) (adj en : ι) :
    ((modeConvG μ adj en).map Gate.tof).sum = 0 := rfl

lemma length_modeConvG (μ : Fin 2 → ι) (adj en : ι) :
    (modeConvG μ adj en).length = 3 := rfl

lemma modeConvG_frame (μ : Fin 2 → ι) (adj en : ι) :
    Circ.Frame (modeConvG μ adj en) (fun v => v = μ 0 ∨ v = μ 1 ∨ v = adj ∨ v = en) := by
  intro g hg v hv
  simp only [modeConvG, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.mem_nil_iff, or_false] at hv <;>
    rcases hv with rfl | rfl <;> simp

/-- Exact classical action of `modeConvG` on clean `adj, en`. -/
lemma listFn_modeConvG {μ : Fin 2 → ι} {adj en : ι}
    (h0a : μ 0 ≠ adj) (h1a : μ 1 ≠ adj) (h0e : μ 0 ≠ en) (h1e : μ 1 ≠ en) (hae : adj ≠ en)
    (z : Bits ι) (ha : z adj = false) (he : z en = false) :
    Circ.listFn (modeConvG μ adj en) z =
      Function.update (Function.update z adj (z (μ 1))) en (xor (z (μ 0)) (z (μ 1))) := by
  funext v
  change cnotFun (μ 1) en (cnotFun (μ 0) en (cnotFun (μ 1) adj z)) v = _
  simp only [Node.cnotFun_apply (μ 1) en h1e, Node.cnotFun_apply (μ 0) en h0e,
    Node.cnotFun_apply (μ 1) adj h1a]
  by_cases hve : v = en
  · subst hve
    simp only [if_true, if_neg hae.symm, if_neg h0a, if_neg h1a, if_neg h1e, he, Bool.false_xor,
      Function.update_self]
  · simp only [if_neg hve, Function.update_of_ne hve]
    by_cases hva : v = adj
    · subst hva
      simp only [if_true, ha, Bool.false_xor, Function.update_self]
    · simp only [if_neg hva, Function.update_of_ne hva]

/-- Mode-conversion identity for ALL 2-bit modes `μ : Bits (Fin 2)` (preserving both `(0, 0)` and
`(1, 1)` disabled modes). -/
theorem execOp_modeConv {S : Type*} [Fintype S] [DecidableEq S] (U : Op S) (μ : Bits (Fin 2)) :
    execOp U (μ 1) (xor (μ 0) (μ 1)) = modeOp U μ := by
  unfold execOp modeOp
  cases h0 : μ 0 <;> cases h1 : μ 1 <;> simp

end ModeConv

end Prop21

end Graded
