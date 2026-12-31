import GradedSynthesis.Semantics.PhaseFeed
import GradedSynthesis.Semantics.MaskedPort

/-!
# Coherent application of a controlled phase operation (Lemma 6.1, Eq. (159))

Let `x` be a preserved label (on the wires `lab`) selecting a binary `w × w` matrix `F_x`, and
let `|φ_{F_x}⟩ = 2^{-w} Σ_{a,b} (-1)^{aᵀ F_x b} |a, b⟩` (Eq. (157)) be prepared coherently from
`x` on a resource register `r` of `2w` qubits (Eq. (158)): the pending state
`selQ lab r Q * H_r` with `Q_x = blockQ F_x`. **Lemma 6.1** consumes it to apply
`D_{F_x} : |a, b⟩ ↦ (-1)^{aᵀ F_x b} |a, b⟩` to two registers `a, b`, controlled by a qubit `e`
(on the wire `en`). For each outcome `(u, v) ∈ F_2^w × F_2^w` the unnormalised map after the
correction is **Eq. (159)**: `2^{-w} Σ_{x,e} |x, e⟩⟨x, e| ⊗ D_{F_x}^e`.

**The circuit** (`Circ.feedCtl`, and `Circ.feedCtlWith` for any correction family). Compute
`c = e·a` (the AND of `e` with each bit of `a`) into a clean temporary register `c` with the `w`
Toffoli gates `toffoli en (a i) (c i)` (`Circ.maskGates en a c`, see `Circ.maskGates_eq`);
consume the phase state for the data register `(c, b)` (`Fin.append c b`: first half `c`, second
half `b`, as in `blockQ`), i.e. XOR `(c, b)` into the resource, measure and reset it, and correct
with the masks `F_x v` on `c` and `F_xᵀ u` on `b` and the scalar bit `uᵀ F_x v` (Eq. (160));
finally uncompute `c` with the same `w` Toffoli gates. For the outcome `(u, v)` the exponent of
the sign of the record is **Eq. (163)** (`zbil_ctl_outcome`),
`(ea + u)ᵀ F_x (b + v) = e aᵀ F_x b + ((ea)ᵀ F_x v + bᵀ F_xᵀ u + uᵀ F_x v)`:
the correction removes the last three terms, the scalar bit included even for `e = 0`, and
leaves the desired phase `e aᵀ F_x b`.

* `ctlPhase lab en a b F`: the operator `Σ_{x,e} |x, e⟩⟨x, e| ⊗ D_{F_x}^e` of Eq. (159), the
  phase `(-1)^{e · aᵀ F_x b}` with `x` read from `lab` and `e` from `en`; `ctlPhase_eq_sum`
  writes it as the sum over `x` and `e` of the label and control projectors times `D_{F_x}^e`.
  It is the identity for `e = 0` (`ctlPhase_mul_of_off`) and `D_{F_x}` (`Circ.czReg (F x) a b`)
  for `e = 1` and the label `x` (`ctlPhase_mul_of_on`).
* `RecordsAre.feedCtlWith` (any valid correction, `CorrValid` for the data register `(c, b)`)
  and `RecordsAre.feedCtl` (indicator-loaded corrections, `GoodInd`) — **Eq. (159)**: for an
  input supported on a clean resource register and a clean temporary register, each of the
  `2^{2w}` records acts as `2^{-w} Σ_{x,e} |x, e⟩⟨x, e| ⊗ D_{F_x}^e` on `(a, b)`, with `c`
  restored to zero and the resource reset. The weights `teleWeights w` depend neither on the
  label nor on `e`, so a disabled operation consumes its phase state with the same records. The
  input is otherwise arbitrary: other pending states that depend on the same label may be
  present.
* Counts: the controlled consumption has exactly `2w` more Toffoli gates and `2w` more
  operations than the consumption (`tofCount_feedCtlWith`, `opCount_feedCtlWith`,
  `counts_feedCtlWith_le`); with indicator-loaded corrections it has exactly `2w` Toffoli gates
  and no `T` gates (`counts_feedCtl`, `noT_feedCtl`, `tcount_feedCtl`). Its legalisation in the
  elementary gate set has the same records, at most `2w` Toffoli gates and at most three times
  the operations (`elem_legal_feedCtl`, `RecordsAre.feedCtl_legal`, `counts_legal_feedCtl`).
* Regression for `w = 1`, `F_0 = (0)`, `F_1 = (1)` (`Regression.ctl_records` and the examples
  after it): the identity for `e = 0` and for the label `0`, `CZ` for `e = 1` and the label `1`.
-/

open Matrix

namespace Graded

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w L : ℕ}

/-! ### The circuit -/

namespace Circ

omit [Fintype ι] [DecidableEq ι] in
/-- The controlled copy `c ⊕= e·a` is the list of the `w` Toffoli gates `toffoli en (a i) (c i)`. -/
lemma maskGates_eq (en : ι) (a c : Fin w → ι) :
    maskGates en a c = (List.finRange w).map fun i => Gate.toffoli en (a i) (c i) := by
  simp [maskGates, maskTrips, List.map_map, Function.comp_def, tofOf]

/-- **The controlled consumption of a phase state (Lemma 6.1)** with the correction family
`corr`: compute `c = e·a` with `w` Toffoli gates, consume the phase state on `r` for the data
register `(c, b)`, and uncompute `c` with the same `w` Toffoli gates. -/
noncomputable def feedCtlWith (en : ι) (a b c : Fin w → ι) (r : Fin (w + w) → ι)
    (corr : Bits (Fin (w + w)) → List (Gate ι)) : Circ ι :=
  (ofList (maskGates en a c)).seq
    ((feedWith r (Fin.append c b) corr).seq (ofList (maskGates en a c)))

/-- **The controlled consumption with indicator-loaded corrections**: the Toffoli gates of
`c ⊕= e·a`, the consumption `feed` of the phase state on `r` for the data register `(c, b)` with
`Q_x = blockQ F_x`, and the same Toffoli gates again. -/
noncomputable def feedCtl (en : ι) (a b c : Fin w → ι) (r : Fin (w + w) → ι)
    (e : Bits (Fin L) → ι) (t : ι) (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    Circ ι :=
  (ofList (maskGates en a c)).seq
    ((feed r (Fin.append c b) e t fun x => Parity.blockQ (F x)).seq (ofList (maskGates en a c)))

omit [Fintype ι] [DecidableEq ι] in
/-- `Circ.feedCtl` is `Circ.feedCtlWith` with the indicator-loaded corrections `feedCorr`. -/
lemma feedCtl_eq (en : ι) (a b c : Fin w → ι) (r : Fin (w + w) → ι) (e : Bits (Fin L) → ι)
    (t : ι) (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    feedCtl en a b c r e t F =
      feedCtlWith en a b c r (feedCorr e t (Fin.append c b) fun x => Parity.blockQ (F x)) :=
  rfl

end Circ

omit [Fintype ι] [DecidableEq ι] in
/-- The controlled copy acts only on the control wire, `a` and `c`. -/
lemma frame_maskGates (en : ι) (a c : Fin w → ι) :
    Circ.Frame (Circ.maskGates en a c) (fun v => v = en ∨ (∃ i, a i = v) ∨ ∃ i, c i = v) := by
  intro g hg v hv
  rw [Circ.maskGates_eq, List.mem_map] at hg
  obtain ⟨i, -, rfl⟩ := hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, rfl⟩)

/-! ### The controlled phase of Eq. (159) -/

/-- **The operator of Eq. (159)** without the factor `2^{-w}`: `Σ_{x,e} |x, e⟩⟨x, e| ⊗ D_{F_x}^e`
on the registers `(a, b)`, i.e. the phase `(-1)^{e · aᵀ F_x b}` with the label `x` read from the
wires `lab` and the control `e` from the wire `en`. -/
noncomputable def ctlPhase (lab : Fin L → ι) (en : ι) (a b : Fin w → ι)
    (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) : Op ι :=
  mono id fun z => sgn (bv (z en) * Circ.zbil (F (z ∘ lab)) (z ∘ a) (z ∘ b))

section CtlPhase

variable {lab : Fin L → ι} {en : ι} {a b : Fin w → ι}
  {F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)}

omit [DecidableEq ι] in
/-- The diagonal entries: `1` for `e = 0`, the phase `(-1)^{aᵀ F_x b}` of `D_{F_x}` for `e = 1`. -/
lemma ctlPhase_apply_self (z : Bits ι) :
    ctlPhase lab en a b F z z =
      if z en then sgn (Circ.zbil (F (z ∘ lab)) (z ∘ a) (z ∘ b)) else 1 := by
  rw [ctlPhase, mono_apply, if_pos (show z = id z from rfl)]
  cases z en <;> simp

/-- **`e = 0`**: on inputs with the control off, the operation is the identity. -/
lemma ctlPhase_mul_of_off {K : Type*} {E : Matrix (Bits ι) K ℂ}
    (hE : ∀ z k, E z k ≠ 0 → z en = false) : ctlPhase lab en a b F * E = E := by
  apply Parity.mono_id_mul_eq_self E
  intro z k hz
  rw [hE z k hz]
  simp

/-- **`e = 1`**: on inputs with the control on and the label `x`, the operation is `D_{F_x}`, the
controlled-`Z` gates `czReg (F x) a b`. -/
lemma ctlPhase_mul_of_on (x : Bits (Fin L)) {K : Type*} {E : Matrix (Bits ι) K ℂ}
    (hE : ∀ z k, E z k ≠ 0 → z en = true ∧ z ∘ lab = x) :
    ctlPhase lab en a b F * E = Circ.listOp (Circ.czReg (F x) a b) * E := by
  rw [ctlPhase, Circ.listOp_czReg]
  apply Circ.mono_id_mul_congr E
  intro z k hz
  obtain ⟨h1, h2⟩ := hE z k hz
  simp only [h1, h2, bv_true, one_mul]

omit [DecidableEq ι] in
/-- A sum of diagonal operators is diagonal. -/
lemma mono_id_sum {α : Type*} (s : Finset α) (θ : α → Bits ι → ℂ) :
    ∑ x ∈ s, (mono id (θ x) : Op ι) = mono id fun z => ∑ x ∈ s, θ x z := by
  ext z z'
  rw [Matrix.sum_apply]
  by_cases h : z = z' <;> simp [mono_apply, h]

/-- **Eq. (159) as a sum over the label and the control**: `ctlPhase` is
`Σ_{x,e} |x, e⟩⟨x, e| ⊗ D_{F_x}^e`, with the projectors `labProj lab x` onto the label `x` and
`Circ.proj en e` onto the control value `e`, and `D_{F_x}^e` given by the gates `czReg (F x) a b`
for `e = 1` and by no gates for `e = 0`. -/
lemma ctlPhase_eq_sum :
    ctlPhase lab en a b F = ∑ x, ∑ e : Bool,
      labProj lab x * Circ.proj en e * Circ.listOp (if e then Circ.czReg (F x) a b else []) := by
  have key : ∀ x (e : Bool), labProj lab x * Circ.proj en e *
      Circ.listOp (if e then Circ.czReg (F x) a b else []) =
      mono id fun z => if z ∘ lab = x then (if z en = e then
        sgn (bv (z en) * Circ.zbil (F (z ∘ lab)) (z ∘ a) (z ∘ b)) else 0) else 0 := by
    intro x e
    have hD : Circ.listOp (if e then Circ.czReg (F x) a b else []) =
        mono id fun z => sgn (bv e * Circ.zbil (F x) (z ∘ a) (z ∘ b)) := by
      cases e
      · rw [if_neg Bool.false_ne_true, Circ.listOp, ← mono_id_one]
        congr 1
        funext z
        simp
      · rw [if_pos rfl, Circ.listOp_czReg]
        congr 1
        funext z
        simp
    rw [hD, labProj, Circ.proj, mono_mul_mono, mono_mul_mono]
    apply mono_congr
    · intro z
      simp only [id]
      by_cases h1 : z ∘ lab = x
      · by_cases h2 : z en = e
        · subst h1 h2
          simp
        · simp [h1, h2]
      · simp [h1]
    · intro z _
      rfl
  simp only [key, mono_id_sum]
  rw [ctlPhase]
  congr 1
  funext z
  rw [Finset.sum_eq_single (z ∘ lab) (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp

/-- The output of Eq. (159) is supported where the input is: in particular the temporary register
and the resource register are zero on it. -/
lemma ctlPhase_mul_supp {K : Type*} {E : Matrix (Bits ι) K ℂ} {P : Bits ι → Prop}
    (hE : ∀ z k, E z k ≠ 0 → P z) : ∀ z k, (ctlPhase lab en a b F * E) z k ≠ 0 → P z :=
  Parity.supp_mono_id_mul hE

end CtlPhase

/-! ### The exponent of the record, Eq. (163) -/

/-- Masking the left argument of the bilinear form by a bit `e`. -/
lemma zbil_and_left (M : Matrix (Fin w) (Fin w) (ZMod 2)) (e : Bool) (x y : Bits (Fin w)) :
    Circ.zbil M (fun i => e && x i) y = bv e * Circ.zbil M x y := by
  cases e
  · simp [Circ.zbil]
  · simp

/-- **Eq. (163)**: for the controlled input `(e·a, b)` and the outcome `(u, v)`, the exponent
`(ea + u)ᵀ F (b + v)` of the record sign is the desired phase `e aᵀ F b` plus the three terms
removed by the correction, `(ea)ᵀ F v + bᵀ Fᵀ u + uᵀ F v`. -/
lemma zbil_ctl_outcome (F : Matrix (Fin w) (Fin w) (ZMod 2)) (e : Bool) (a b u v : Bits (Fin w)) :
    Circ.zbil F (bxor (fun i => e && a i) u) (bxor b v) =
      bv e * Circ.zbil F a b +
        (Circ.zbil F (fun i => e && a i) v + Circ.zbil Fᵀ b u + Circ.zbil F u v) := by
  have hbil : ∀ x x' y y' : Bits (Fin w), Circ.zbil F (bxor x x') (bxor y y') =
      Circ.zbil F x y + Circ.zbil F x y' + Circ.zbil F x' y + Circ.zbil F x' y' := by
    intro x x' y y'
    simp only [Circ.zbil, bv_bxor, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hT : Circ.zbil Fᵀ b u = Circ.zbil F u b := by
    unfold Circ.zbil
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.transpose_apply]
    ring
  rw [hbil, hT, zbil_and_left]
  ring

/-! ### Wires -/

/-- Wire assumptions for the controlled consumption: the resource register `r` and the temporary
register `c` are injective; the label is off `r` and `c`; the control wire, the input `a` and the
data `(c, b)` are off the resource; the control wire and the inputs `a, b` are off `c`. -/
structure FeedCtlWires (en : ι) (a b c : Fin w → ι) (r : Fin (w + w) → ι) (lab : Fin L → ι) :
    Prop where
  hr : Function.Injective r
  hc : Function.Injective c
  hlr : ∀ i k, lab i ≠ r k
  hlc : ∀ i k, lab i ≠ c k
  henr : ∀ k, en ≠ r k
  har : ∀ i k, a i ≠ r k
  hbr : ∀ i k, b i ≠ r k
  hcr : ∀ i k, c i ≠ r k
  henc : ∀ k, en ≠ c k
  hac : ∀ i k, a i ≠ c k
  hbc : ∀ i k, b i ≠ c k

omit [Fintype ι] [DecidableEq ι] in
/-- A wire off both halves is off the concatenated register. -/
lemma append_ne {c b : Fin w → ι} {v : ι} (hc : ∀ k, c k ≠ v) (hb : ∀ k, b k ≠ v)
    (j : Fin (w + w)) : Fin.append c b j ≠ v := by
  induction j using Fin.addCases with
  | left k => rw [Fin.append_left]; exact hc k
  | right k => rw [Fin.append_right]; exact hb k

namespace FeedCtlWires

variable {en : ι} {a b c : Fin w → ι} {r : Fin (w + w) → ι} {lab : Fin L → ι}

omit [Fintype ι] [DecidableEq ι] in
/-- The consumption of the phase state for the data register `(c, b)` has the wires of a feed. -/
lemma feedWires (W : FeedCtlWires en a b c r lab) : FeedWires r (Fin.append c b) lab :=
  ⟨W.hr, fun i j => (append_ne (fun k h => W.hcr k i h) (fun k h => W.hbr k i h) j).symm, W.hlr⟩

variable (W : FeedCtlWires en a b c r lab)
include W

/-- The controlled copy writes `c ⊕ e·a` into `c` and changes no other wire. -/
lemma listFn_ctl (z : Bits ι) :
    Circ.listFn (Circ.maskGates en a c) z =
      regSet c (fun i => xor (z (c i)) (z en && z (a i))) z :=
  Circ.listFn_maskGates W.hc W.henc W.hac z

/-- The controlled copy is an involution: the same Toffoli gates uncompute `c`. -/
lemma listFn_ctl_ctl (z : Bits ι) :
    Circ.listFn (Circ.maskGates en a c) (Circ.listFn (Circ.maskGates en a c) z) = z := by
  set y := Circ.listFn (Circ.maskGates en a c) z with hy
  have hyc : ∀ i, y (c i) = xor (z (c i)) (z en && z (a i)) := fun i => by
    rw [hy, W.listFn_ctl, regSet_apply_image W.hc]
  have hyen : y en = z en := by
    rw [hy, W.listFn_ctl, regSet_apply_of_not_mem _ _ _ fun ⟨k, hk⟩ => W.henc k hk.symm]
  have hya : ∀ i, y (a i) = z (a i) := fun i => by
    rw [hy, W.listFn_ctl, regSet_apply_of_not_mem _ _ _ fun ⟨k, hk⟩ => W.hac i k hk.symm]
  have hf : (fun i => xor (y (c i)) (y en && y (a i))) = z ∘ c := by
    funext i
    rw [hyc, hyen, hya, Function.comp_apply, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  rw [W.listFn_ctl y, hf, hy, W.listFn_ctl, regSet_regSet, regSet_self W.hc]

/-- Computing and uncomputing `c = e·a` around a diagonal operator evaluates its phase on the
computed state. -/
lemma listOp_ctl_conj (θ : Bits ι → ℂ) :
    Circ.listOp (Circ.maskGates en a c) * mono id θ * Circ.listOp (Circ.maskGates en a c) =
      mono id fun z => θ (Circ.listFn (Circ.maskGates en a c) z) := by
  rw [Circ.listOp_classical _ (Circ.maskGates_classical en a c), mono_mul_mono, mono_mul_mono]
  congr 1
  · funext z
    exact W.listFn_ctl_ctl z
  · funext z
    simp

/-- The controlled copy commutes with a pending phase state on `r`: it reads and writes neither
the resource nor the label. -/
lemma ctl_comm_pending (Q : Bits (Fin L) → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2)) :
    Circ.listOp (Circ.maskGates en a c) * selQ lab r Q * Circ.listOp (Circ.hReg r) =
      selQ lab r Q * Circ.listOp (Circ.hReg r) * Circ.listOp (Circ.maskGates en a c) := by
  have hcS : selQ lab r Q * Circ.listOp (Circ.maskGates en a c) =
      Circ.listOp (Circ.maskGates en a c) * selQ lab r Q :=
    mono_id_comm_classical (Circ.maskGates_classical en a c) fun z => by
      rw [W.listFn_ctl, regSet_comp_lab_of_disjoint W.hlc, regSet_comp_of_disjoint W.hcr]
  have hcH : Circ.listOp (Circ.maskGates en a c) * Circ.listOp (Circ.hReg r) =
      Circ.listOp (Circ.hReg r) * Circ.listOp (Circ.maskGates en a c) := by
    refine Parity.listOp_comm_of_disjoint (frame_maskGates en a c) (Parity.frame_hReg r) ?_
    rintro v (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩) ⟨k, hk⟩
    · exact W.henr k hk.symm
    · exact W.har i k hk.symm
    · exact W.hcr i k hk.symm
  rw [← hcS, Matrix.mul_assoc, hcH, ← Matrix.mul_assoc]

/-- On a clean temporary register the data register `(c, b)` holds `(e·a, b)` after the
controlled copy, so the selected module applies `(-1)^{e · aᵀ F_x b}`. -/
lemma sgn_zquad_ctl (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) (z : Bits ι)
    (hz : z ∘ c = bzero) :
    sgn (zquad (Parity.blockQ (F (Circ.listFn (Circ.maskGates en a c) z ∘ lab)))
        (Circ.listFn (Circ.maskGates en a c) z ∘ Fin.append c b)) =
      sgn (bv (z en) * Circ.zbil (F (z ∘ lab)) (z ∘ a) (z ∘ b)) := by
  rw [W.listFn_ctl, regSet_comp_lab_of_disjoint W.hlc, Parity.zquad_blockQ]
  have h1 : (regSet c (fun i => xor (z (c i)) (z en && z (a i))) z ∘ Fin.append c b) ∘
      Fin.castAdd w = fun i => z en && z (a i) := by
    funext i
    have hzi : z (c i) = false := congrFun hz i
    simp only [Function.comp_apply, Fin.append_left, regSet_apply_image W.hc, hzi,
      Bool.false_xor]
  have h2 : (regSet c (fun i => xor (z (c i)) (z en && z (a i))) z ∘ Fin.append c b) ∘
      Fin.natAdd w = z ∘ b := by
    funext i
    simp only [Function.comp_apply, Fin.append_right]
    exact regSet_apply_of_not_mem _ _ _ fun ⟨k, hk⟩ => W.hbc i k hk.symm
  rw [h1, h2, zbil_and_left]
  rfl

end FeedCtlWires

/-! ### The records of the controlled consumption, Eq. (159) -/

section Record

variable {en : ι} {a b c : Fin w → ι} {r : Fin (w + w) → ι} {lab : Fin L → ι}

/-- **Lemma 6.1, Eq. (159), for any valid correction.** Let the input `E` be supported on a
clean resource register `r`, a clean temporary register `c` and inputs where the correction of
the data register `(c, b)` is valid (`CorrValid` with a condition `G` that does not read `c`).
Then each of the `2^{2w}` records of the controlled consumption maps the pending phase state
`selQ lab r (blockQ ∘ F) * H_r * E` to `2^{-w} Σ_{x,e} |x, e⟩⟨x, e| ⊗ D_{F_x}^e` applied to `E`
(`ctlPhase`), with `c` restored to zero and the resource reset. The weights do not depend on the
label or on the control. -/
theorem RecordsAre.feedCtlWith (W : FeedCtlWires en a b c r lab)
    (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2))
    {corr : Bits (Fin (w + w)) → List (Gate ι)} {G : Bits ι → Prop}
    (hc : CorrValid corr lab (Fin.append c b) (fun x => Parity.blockQ (F x)) G)
    (hG : ∀ z y, G z → G (regSet c y z)) {K : Type*} [Fintype K] [DecidableEq K]
    {E : Matrix (Bits ι) K ℂ} (hE : ∀ z k, E z k ≠ 0 → z ∘ r = bzero ∧ z ∘ c = bzero ∧ G z) :
    RecordsAre (Circ.feedCtlWith en a b c r corr)
      (selQ lab r (fun x => Parity.blockQ (F x)) * Circ.listOp (Circ.hReg r) * E)
      (ctlPhase lab en a b F * E) 1 (teleWeights w) := by
  set M := Circ.maskGates en a c
  -- the input of the consumption: the controlled copy applied to `E`
  have hE1 : ∀ y k, (Circ.listOp M * E) y k ≠ 0 → y ∘ r = bzero ∧ G y := by
    intro y k hy
    obtain ⟨z, rfl, hz⟩ := supp_classical_mul (Circ.maskGates_classical en a c) hy
    obtain ⟨h1, -, h3⟩ := hE z k hz
    rw [W.listFn_ctl]
    exact ⟨(regSet_comp_of_disjoint W.hcr _ z).trans h1, hG z _ h3⟩
  have h := Parity.RecordsAre.seq_ofList (gs := M)
    (RecordsAre.feedWith W.feedWires (fun x => Parity.blockQ (F x)) hc hE1)
  unfold Circ.feedCtlWith
  apply RecordsAre.ofList_seq
  refine (h.congr_in ?_).congr_out ?_
  · simp only [← Matrix.mul_assoc]
    rw [W.ctl_comm_pending]
  · rw [Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, selQ,
      W.listOp_ctl_conj, ctlPhase]
    apply Circ.mono_id_mul_congr E
    intro z k hz
    exact W.sgn_zquad_ctl F z (hE z k hz).2.1

/-- **Lemma 6.1, Eq. (159), with indicator-loaded corrections.** For an input supported on a
clean resource register, a clean temporary register and correct indicators of the label
(`GoodInd`), each of the `2^{2w}` records of `Circ.feedCtl` acts as
`2^{-w} Σ_{x,e} |x, e⟩⟨x, e| ⊗ D_{F_x}^e` on `(a, b)`, with `c` restored to zero and the
resource reset; the weights do not depend on the label or on the control. -/
theorem RecordsAre.feedCtl {e : Bits (Fin L) → ι} {t : ι} (W : FeedCtlWires en a b c r lab)
    (het : ∀ x, e x ≠ t) (hec : ∀ x k, e x ≠ c k) (htc : ∀ k, t ≠ c k) (htb : ∀ k, t ≠ b k)
    (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) {K : Type*} [Fintype K]
    [DecidableEq K] {E : Matrix (Bits ι) K ℂ}
    (hE : ∀ z k, E z k ≠ 0 → z ∘ r = bzero ∧ z ∘ c = bzero ∧ GoodInd lab e t z) :
    RecordsAre (Circ.feedCtl en a b c r e t F)
      (selQ lab r (fun x => Parity.blockQ (F x)) * Circ.listOp (Circ.hReg r) * E)
      (ctlPhase lab en a b F * E) 1 (teleWeights w) :=
  RecordsAre.feedCtlWith W F
    (feedCorr_valid (append_ne (fun k h => htc k h.symm) (fun k h => htb k h.symm)) het)
    (fun z y hz => goodInd_regSet W.hlc hec htc y z hz) hE

end Record

/-! ### Resources -/

section Count

omit [Fintype ι] [DecidableEq ι] in
lemma tof_maskGates (en : ι) (a c : Fin w → ι) :
    ((Circ.maskGates en a c).map Gate.tof).sum = w := by
  simp [Circ.maskGates_eq, List.map_map, Function.comp_def, Gate.tof]

omit [Fintype ι] [DecidableEq ι] in
lemma length_maskGates (en : ι) (a c : Fin w → ι) : (Circ.maskGates en a c).length = w := by
  simp [Circ.maskGates_eq]

omit [Fintype ι] [DecidableEq ι] in
/-- **Toffoli gates of the controlled consumption**: `w` Toffoli gates to compute `e·a` and `w`
to uncompute it, besides those of the consumption. -/
lemma tofCount_feedCtlWith (en : ι) (a b c : Fin w → ι) (r : Fin (w + w) → ι)
    (corr : Bits (Fin (w + w)) → List (Gate ι)) :
    (Circ.feedCtlWith en a b c r corr).tofCount =
      2 * w + (Circ.feedWith r (Fin.append c b) corr).tofCount := by
  unfold Circ.feedCtlWith
  rw [Circ.tofCount_seq, Circ.tofCount_seq, Circ.tofCount_ofList, tof_maskGates]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- **Operations of the controlled consumption**: `2w` besides those of the consumption. -/
lemma opCount_feedCtlWith (en : ι) (a b c : Fin w → ι) (r : Fin (w + w) → ι)
    (corr : Bits (Fin (w + w)) → List (Gate ι)) :
    (Circ.feedCtlWith en a b c r corr).opCount =
      2 * w + (Circ.feedWith r (Fin.append c b) corr).opCount := by
  unfold Circ.feedCtlWith
  rw [Circ.opCount_seq, Circ.opCount_seq, Circ.opCount_ofList, length_maskGates]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- With corrections of at most `T` Toffoli gates and at most `B` gates for every outcome, the
controlled consumption has at most `2w + T` Toffoli gates and `2w + (2w + 4w + B)` operations
on every record. -/
lemma counts_feedCtlWith_le (en : ι) (a b c : Fin w → ι) (r : Fin (w + w) → ι)
    (corr : Bits (Fin (w + w)) → List (Gate ι)) (T B : ℕ)
    (hT : ∀ s, ((corr s).map Gate.tof).sum ≤ T) (hB : ∀ s, (corr s).length ≤ B) :
    (Circ.feedCtlWith en a b c r corr).tofCount ≤ 2 * w + T ∧
      (Circ.feedCtlWith en a b c r corr).opCount ≤ 2 * w + ((w + w) + (2 * (w + w) + B)) := by
  rw [tofCount_feedCtlWith, opCount_feedCtlWith]
  have h1 := tofCount_feedWith_le r (Fin.append c b) corr T hT
  have h2 := opCount_feedWith_le r (Fin.append c b) corr B hB
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- The indicator-loaded corrections have no `T` or `T†` gates. -/
lemma noT_feedCorr (e : Bits (Fin L) → ι) (t : ι) (o : Fin (w + w) → ι)
    (Q : Bits (Fin L) → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2)) (s : Bits (Fin (w + w))) :
    ∀ g ∈ Circ.feedCorr e t o Q s, g.NoT := by
  intro g hg
  simp only [Circ.feedCorr, Circ.loadBlock, Circ.parityLoad, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (⟨k, _, ((⟨x, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩)⟩ | ((⟨x, _, rfl⟩ | rfl) |
    ⟨x, _, rfl⟩)) <;> trivial

omit [Fintype ι] [DecidableEq ι] in
/-- The controlled consumption with indicator-loaded corrections has no `T` or `T†` gates. -/
lemma noT_feedCtl (en : ι) (a b c : Fin w → ι) (r : Fin (w + w) → ι) (e : Bits (Fin L) → ι)
    (t : ι) (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    (Circ.feedCtl en a b c r e t F).NoT := by
  have hM : (Circ.ofList (Circ.maskGates en a c)).NoT := Circ.noT_ofList fun g hg => by
    rw [Circ.maskGates_eq, List.mem_map] at hg
    obtain ⟨i, -, rfl⟩ := hg
    trivial
  exact hM.seq ((noT_feedWith r _ _ fun s => noT_feedCorr e t _ _ s).seq hM)

omit [Fintype ι] [DecidableEq ι] in
/-- **Counts of Lemma 6.1 with indicator-loaded corrections**: exactly `2w` Toffoli gates (the
corrections are Clifford), and at most `2w + 6w + (2w+1)(2J+1)` operations for `J = 2^L`
indicators. -/
lemma counts_feedCtl (en : ι) (a b c : Fin w → ι) (r : Fin (w + w) → ι) (e : Bits (Fin L) → ι)
    (t : ι) (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    (Circ.feedCtl en a b c r e t F).tofCount = 2 * w ∧
      (Circ.feedCtl en a b c r e t F).opCount ≤
        2 * w + (3 * (w + w) + (w + w + 1) * (2 * 2 ^ L + 1)) := by
  obtain ⟨h1, h2⟩ := counts_feed (e := e) (t := t) r (Fin.append c b)
    (fun x => Parity.blockQ (F x))
  rw [Circ.feedCtl_eq, tofCount_feedCtlWith, opCount_feedCtlWith]
  exact ⟨by unfold Circ.feed at h1; omega, by unfold Circ.feed at h2; omega⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The operations of `Circ.feedCtl`: `2w` besides those of the consumption `Circ.feed`. -/
lemma opCount_feedCtl (en : ι) (a b c : Fin w → ι) (r : Fin (w + w) → ι) (e : Bits (Fin L) → ι)
    (t : ι) (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    (Circ.feedCtl en a b c r e t F).opCount =
      2 * w + (Circ.feed r (Fin.append c b) e t fun x => Parity.blockQ (F x)).opCount :=
  opCount_feedCtlWith en a b c r _

omit [Fintype ι] [DecidableEq ι] in
/-- The non-Clifford count of the controlled consumption is `2w`. -/
lemma tcount_feedCtl (en : ι) (a b c : Fin w → ι) (r : Fin (w + w) → ι) (e : Bits (Fin L) → ι)
    (t : ι) (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    (Circ.feedCtl en a b c r e t F).tcount = 2 * w := by
  rw [Circ.tcount_eq_tofCount (noT_feedCtl en a b c r e t F)]
  exact (counts_feedCtl en a b c r e t F).1

/-! ### The circuit in the elementary gate set -/

omit [Fintype ι] in
/-- The legalised controlled consumption (`Circ.legal`) is an elementary circuit. -/
lemma elem_legal_feedCtl (en : ι) (a b c : Fin w → ι) (r : Fin (w + w) → ι)
    (e : Bits (Fin L) → ι) (t : ι) (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    (Circ.legal (Circ.feedCtl en a b c r e t F)).Elem :=
  Circ.elem_legal (noT_feedCtl en a b c r e t F)

omit [Fintype ι] in
/-- The legalised controlled consumption has at most `2w` Toffoli gates and at most three times
the operations. -/
lemma counts_legal_feedCtl (en : ι) (a b c : Fin w → ι) (r : Fin (w + w) → ι)
    (e : Bits (Fin L) → ι) (t : ι) (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    (Circ.legal (Circ.feedCtl en a b c r e t F)).tofCount ≤ 2 * w ∧
      (Circ.legal (Circ.feedCtl en a b c r e t F)).opCount ≤
        3 * (2 * w + (3 * (w + w) + (w + w + 1) * (2 * 2 ^ L + 1))) := by
  have h := counts_feedCtl en a b c r e t F
  have h1 := Circ.tofCount_legal_le (Circ.feedCtl en a b c r e t F)
  have h2 := Circ.opCount_legal_le (Circ.feedCtl en a b c r e t F)
  constructor <;> omega

/-- **Lemma 6.1 in the elementary gate set**: the legalised controlled consumption has the same
records as `Circ.feedCtl` (`RecordsAre.feedCtl`). -/
theorem RecordsAre.feedCtl_legal {en : ι} {a b c : Fin w → ι} {r : Fin (w + w) → ι}
    {lab : Fin L → ι} {e : Bits (Fin L) → ι} {t : ι} (W : FeedCtlWires en a b c r lab)
    (het : ∀ x, e x ≠ t) (hec : ∀ x k, e x ≠ c k) (htc : ∀ k, t ≠ c k) (htb : ∀ k, t ≠ b k)
    (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) {K : Type*} [Fintype K]
    [DecidableEq K] {E : Matrix (Bits ι) K ℂ}
    (hE : ∀ z k, E z k ≠ 0 → z ∘ r = bzero ∧ z ∘ c = bzero ∧ GoodInd lab e t z) :
    RecordsAre (Circ.legal (Circ.feedCtl en a b c r e t F))
      (selQ lab r (fun x => Parity.blockQ (F x)) * Circ.listOp (Circ.hReg r) * E)
      (ctlPhase lab en a b F * E) 1 (teleWeights w) := by
  unfold RecordsAre
  rw [Circ.recs_legal]
  exact RecordsAre.feedCtl W het hec htc htb F hE

end Count

/-! ### Regression: `w = 1`, `F_0 = (0)`, `F_1 = (1)`

A one-bit label on wire `0` with its indicators on wires `1, 2` and the load wire `3`, the
control `e` on wire `4`, the inputs `a, b` on wires `5, 6`, the temporary register `c` on wire `7`
and the resource register on wires `(8, 9)`. The label selects `F_0 = (0)` or `F_1 = (1)`, so
`D_{F_0}` is the identity and `D_{F_1}` is the `CZ` gate on `(a, b)`. -/

namespace Regression

/-- The `1 × 1` matrices `F_0 = (0)` and `F_1 = (1)` selected by a one-bit label. -/
def ctlF : Bits (Fin 1) → Matrix (Fin 1) (Fin 1) (ZMod 2) := fun x => if x 0 then 1 else 0

/-- The phase of Eq. (159) for `F_0 = (0)`, `F_1 = (1)` is `(-1)^{e x a b}` on any wires: the
identity for `e = 0` and for the label `0`, and `CZ` on `(a, b)` for `e = 1` and the label `1`. -/
example (lab : Fin 1 → ι) (en : ι) (a b : Fin 1 → ι) (z : Bits ι) :
    ctlPhase lab en a b ctlF z z =
      if z en && z (lab 0) && z (a 0) && z (b 0) then -1 else 1 := by
  rw [ctlPhase_apply_self]
  simp only [Circ.zbil, Fin.sum_univ_one, Function.comp_apply, ctlF]
  rcases Bool.eq_false_or_eq_true (z en) with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (z (lab 0)) with h2 | h2 <;>
  rcases Bool.eq_false_or_eq_true (z (a 0)) with h3 | h3 <;>
  rcases Bool.eq_false_or_eq_true (z (b 0)) with h4 | h4 <;>
  simp [h1, h2, h3, h4]

/-- For the outcome `u = v = 1` the scalar correction bit `uᵀ F_x v` is the label bit: it depends
on `x` alone and is applied whether or not the operation is enabled. -/
example (x : Bits (Fin 1)) :
    Circ.corrBit (fun x => Parity.blockQ (ctlF x)) (fun _ => true) x = x 0 := by
  rw [corrBit_blockQ]
  simp only [Circ.zbil, Fin.sum_univ_one, Function.comp_apply, ctlF, bv_true, mul_one]
  cases x 0 <;> decide

/-- The label wire. -/
def ctlLab : Fin 1 → Fin 10 := fun _ => 0
/-- The indicators of the label. -/
def ctlInd : Bits (Fin 1) → Fin 10 := fun x => if x 0 then 2 else 1
/-- The load wire. -/
def ctlLd : Fin 10 := 3
/-- The control wire. -/
def ctlEn : Fin 10 := 4
/-- The input `a`. -/
def ctlA : Fin 1 → Fin 10 := fun _ => 5
/-- The input `b`. -/
def ctlB : Fin 1 → Fin 10 := fun _ => 6
/-- The temporary register `c`. -/
def ctlC : Fin 1 → Fin 10 := fun _ => 7
/-- The resource register. -/
def ctlRes : Fin (1 + 1) → Fin 10 := ![8, 9]

/-- The wire assumptions hold at this layout. -/
lemma ctlWires : FeedCtlWires ctlEn ctlA ctlB ctlC ctlRes ctlLab :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- The controlled consumption at this layout. -/
noncomputable def ctlCirc : Circ (Fin 10) :=
  Circ.feedCtl ctlEn ctlA ctlB ctlC ctlRes ctlInd ctlLd ctlF

/-- The pending phase state of `F_x` on the resource register. -/
noncomputable def ctlPend : Op (Fin 10) :=
  selQ ctlLab ctlRes (fun x => Parity.blockQ (ctlF x)) * Circ.listOp (Circ.hReg ctlRes)

variable {K : Type*} [Fintype K] [DecidableEq K] {E : Matrix (Bits (Fin 10)) K ℂ}

/-- `RecordsAre.feedCtl` at this layout. -/
lemma ctl_records (hE : ∀ z k, E z k ≠ 0 →
      z ∘ ctlRes = bzero ∧ z ∘ ctlC = bzero ∧ GoodInd ctlLab ctlInd ctlLd z) :
    RecordsAre ctlCirc (ctlPend * E) (ctlPhase ctlLab ctlEn ctlA ctlB ctlF * E) 1
      (teleWeights 1) :=
  RecordsAre.feedCtl ctlWires (by decide) (by decide) (by decide) (by decide) ctlF hE

/-- **`e = 0`**: every record is `2^{-1}` times the identity, for both labels. -/
example (hE : ∀ z k, E z k ≠ 0 → z ∘ ctlRes = bzero ∧ z ∘ ctlC = bzero ∧
      GoodInd ctlLab ctlInd ctlLd z ∧ z ctlEn = false) :
    RecordsAre ctlCirc (ctlPend * E) E 1 (teleWeights 1) := by
  refine (ctl_records fun z k h => ⟨(hE z k h).1, (hE z k h).2.1, (hE z k h).2.2.1⟩).congr_out ?_
  rw [ctlPhase_mul_of_off fun z k h => (hE z k h).2.2.2]

/-- **`e = 1`, label `1`**: every record is `2^{-1}` times `D_{F_1}`, the `CZ` gate on the
inputs `(5, 6)`. -/
example (hE : ∀ z k, E z k ≠ 0 → z ∘ ctlRes = bzero ∧ z ∘ ctlC = bzero ∧
      GoodInd ctlLab ctlInd ctlLd z ∧ z ctlEn = true ∧ z (ctlLab 0) = true) :
    RecordsAre ctlCirc (ctlPend * E) (Circ.listOp [Gate.cz (5 : Fin 10) 6] * E) 1
      (teleWeights 1) := by
  refine (ctl_records fun z k h => ⟨(hE z k h).1, (hE z k h).2.1, (hE z k h).2.2.1⟩).congr_out ?_
  rw [ctlPhase_mul_of_on (lab := ctlLab) (fun _ => true) fun z k h =>
    ⟨(hE z k h).2.2.2.1, funext fun _ => (hE z k h).2.2.2.2⟩]
  have h1 : Circ.czReg (ctlF fun _ => true) ctlA ctlB = [Gate.cz (5 : Fin 10) 6] := by decide
  rw [h1]

/-- **`e = 1`, label `0`**: every record is `2^{-1}` times `D_{F_0}`, the identity. -/
example (hE : ∀ z k, E z k ≠ 0 → z ∘ ctlRes = bzero ∧ z ∘ ctlC = bzero ∧
      GoodInd ctlLab ctlInd ctlLd z ∧ z ctlEn = true ∧ z (ctlLab 0) = false) :
    RecordsAre ctlCirc (ctlPend * E) E 1 (teleWeights 1) := by
  refine (ctl_records fun z k h => ⟨(hE z k h).1, (hE z k h).2.1, (hE z k h).2.2.1⟩).congr_out ?_
  rw [ctlPhase_mul_of_on (lab := ctlLab) (fun _ => false) fun z k h =>
    ⟨(hE z k h).2.2.2.1, funext fun _ => (hE z k h).2.2.2.2⟩]
  have h0 : Circ.czReg (ctlF fun _ => false) ctlA ctlB = [] := by decide
  rw [h0, Circ.listOp, Matrix.one_mul]

/-- The circuit at this layout has `2` Toffoli gates and `2` non-Clifford gates. -/
example : ctlCirc.tofCount = 2 ∧ ctlCirc.tcount = 2 :=
  ⟨(counts_feedCtl ctlEn ctlA ctlB ctlC ctlRes ctlInd ctlLd ctlF).1,
    tcount_feedCtl ctlEn ctlA ctlB ctlC ctlRes ctlInd ctlLd ctlF⟩

end Regression

end Graded
