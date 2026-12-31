import GradedSynthesis.Precision.Selection
import GradedSynthesis.Precision.Upper
import GradedSynthesis.Level.ERead
import GradedSynthesis.Level.AsymReal
import GradedSynthesis.Phys.CallCore

/-!
# Binary selection with a control register (Proposition 3.1(ii), Eq. (41))

The coherent selection of Proposition 3.1(ii) acts on the binary label `j` of a list of
`m ≥ 1` programs (repetitions allowed) and on a control register of `k` qubits holding a
setting `a`. For every label and setting it applies the selected unitary, its adjoint or the
identity, the identity on padded labels `j ≥ m` and on unused settings (Eq. (41)):

`SEL_bin = ∑_{j, a} |j, a⟩⟨j, a| ⊗ V_j^{(a)}`,  `V_j^{(a)} ∈ {V_j, V_j†, I}`.

The operation of label `j` and setting `a` is given by a **mode table**
`μ : Fin m → Bits (Fin k) → Bits (Fin 2)` in the two-wire encoding of `modeOp`: `(1, 0)` forward,
`(0, 1)` adjoint, any other value (an unused setting) the identity.

* `binOp`, `binSel` (Eq. (41)); `selOp2_mul_ctlSec`, `binSel_mul_ctlSec`: on the sector of setting
  `a` and label `y`, `binSel` acts as `binOp W μ a y`.
* **The mode lookup** (`Bin.lkGates`, Section 7.5): the label is split into a row of `⌈L/2⌉` bits
  and a column of `⌊L/2⌋` bits, both decoded into one-hot indicators (`Circ.decoder`); the setting
  is decoded and combined with the row indicators (`Ext.gPrep`); the two bits of the effective mode
  `modeTab μ y a` (the disabled mode for a padded label) are read into two clean mode wires by the
  row and column instruction read of Eqs. (222)–(223) (`Ext.extRead`, two rectangular binary linear
  maps with the logarithmic saving of Lemma 7.5); the indicators are erased again.
  `Bin.listFn_lkGates`: on clean lookup temporaries the lookup XORs the effective mode into the mode
  wires and changes nothing else.
* **The circuit** (`Bin.binCirc`): the lookup, then one coherent selector with modes whose mode
  wires are the two computed mode wires, then the lookup again, which erases them. The label and
  the control register are not changed. `Bin.implements_binCirc`: if the selector implements
  `modeSelect Wy`, the circuit implements `ctlSel Wy tab`, on arbitrary inputs on the control,
  label, data and persistent work wires, with the record scalars of the selector.
* `Bin.tof_lkGates_le`, `Bin.length_lkGates_le`, `Bin.card_BW`, `Bin.card_tmp`: the lookup adds
  `O(2^k √(2^L))` Toffoli gates and qubits and `O(2^k 2^L / L + 2^k √(2^L))` operations for `L ≥ 1`.
* On at least 4095 data wires, `ProgScheme.selectBin` takes any list of `m ≥ 1`
  descriptions of a fixed-accuracy scheme and any mode table on `k` control qubits.
  It gives one elementary circuit on the control register, `⌈log₂ m⌉` label wires, the data and the persistent
  work implements `binSel` with at most `C 2^k d √m` Toffoli gates and qubits and at most
  `C 2^k d² m / log₂ (2 + d m)` operations, temporaries included.
* `BinSelectStatement` and `binSelect_of_fixedAccuracy` cover approximation and
  Proposition 3.1(ii) for targets of norm at most `2⁻¹⁰` on at least 4095 data wires,
  `m ≥ 1` and arbitrary mode tables. The three bounds retain `2^k` for `k` controls.
  Part (iii) has separate classical guarantees.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 4096

namespace Graded

namespace Precision

/-! ### The binary selection with a control register -/

section Def

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- A two-level selection: on control setting `a` and label `y`, the operator `F a y`. -/
noncomputable def selOp2 {L k : ℕ} (F : Bits (Fin k) → Bits (Fin L) → Op R) :
    Op (Fin k ⊕ (Fin L ⊕ R)) :=
  selectOp (L := k) fun a => selectOp (L := L) fun y => F a y

/-- The sector of setting `a` and label `y`: `|a⟩|y⟩|ψ⟩ ↤ |ψ⟩`. -/
noncomputable def ctlSec {L k : ℕ} (a : Bits (Fin k)) (y : Bits (Fin L)) :
    Matrix (Bits (Fin k ⊕ (Fin L ⊕ R))) (Bits R) ℂ :=
  bemb fun r => Sum.elim a (Sum.elim y r)

/-- On the sector of setting `a` and label `y`, the two-level selection acts as `F a y`. -/
theorem selOp2_mul_ctlSec {L k : ℕ} (F : Bits (Fin k) → Bits (Fin L) → Op R)
    (a : Bits (Fin k)) (y : Bits (Fin L)) :
    selOp2 F * ctlSec (R := R) a y = ctlSec a y * F a y := by
  have e : (ctlSec a y : Matrix (Bits (Fin k ⊕ (Fin L ⊕ R))) (Bits R) ℂ) =
      bemb (fun s : Bits (Fin L ⊕ R) => Sum.elim a s) * bemb (fun r : Bits R => Sum.elim y r) := by
    rw [ctlSec, bemb_mul_bemb]
    rfl
  rw [e, selOp2, ← Matrix.mul_assoc, selectOp_mul_bemb, Matrix.mul_assoc, selectOp_mul_bemb,
    ← Matrix.mul_assoc]

/-- Two matrices on the control, label and target wires agreeing on every sector are equal. -/
lemma ext_ctlSec {L k : ℕ} {α : Type*} {A B : Matrix α (Bits (Fin k ⊕ (Fin L ⊕ R))) ℂ}
    (h : ∀ a y, A * ctlSec (R := R) a y = B * ctlSec a y) : A = B := by
  ext i x
  have h1 := congrFun (congrFun (h (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl)) i)
    (x ∘ Sum.inr ∘ Sum.inr)
  rw [ctlSec, mul_bemb_apply, mul_bemb_apply] at h1
  have hx : (Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inr)) :
      Bits (Fin k ⊕ (Fin L ⊕ R))) = x := by
    funext v
    rcases v with v | v | v <;> rfl
  rw [hx] at h1
  exact h1

/-- **The operation of label `y` and setting `a`** (Eq. (41)): for a label of value `j < m`, the
program `W j` in the mode `μ j a` (forward, adjoint or the identity); for a padded label, the
identity. -/
noncomputable def binOp {m L k : ℕ} (W : Fin m → Op R) (μ : Fin m → Bits (Fin k) → Bits (Fin 2))
    (a : Bits (Fin k)) (y : Bits (Fin L)) : Op R :=
  if h : bitsVal y < m then modeOp (W ⟨bitsVal y, h⟩) (μ ⟨bitsVal y, h⟩ a) else 1

/-- **The binary selection with a control register** (Eq. (41)) of the programs `W` with the
mode table `μ`, on `k` control wires, `L` label wires and the target wires. -/
noncomputable def binSel {m L k : ℕ} (W : Fin m → Op R) (μ : Fin m → Bits (Fin k) → Bits (Fin 2)) :
    Op (Fin k ⊕ (Fin L ⊕ R)) :=
  selOp2 (binOp W μ)

/-- On the sector of setting `a` and label `y`, the binary selection acts as `binOp W μ a y`. -/
theorem binSel_mul_ctlSec {m L k : ℕ} (W : Fin m → Op R)
    (μ : Fin m → Bits (Fin k) → Bits (Fin 2)) (a : Bits (Fin k)) (y : Bits (Fin L)) :
    binSel W μ * ctlSec (R := R) a y = ctlSec a y * binOp W μ a y :=
  selOp2_mul_ctlSec _ a y

/-- **The effective mode** of label `y` and setting `a`: the tabulated mode for a label of value
`j < m`, the disabled mode for a padded label. -/
def modeTab {m L k : ℕ} (μ : Fin m → Bits (Fin k) → Bits (Fin 2)) (y : Bits (Fin L))
    (a : Bits (Fin k)) : Bits (Fin 2) :=
  if h : bitsVal y < m then μ ⟨bitsVal y, h⟩ a else offMode

/-- The selection with modes looked up from a table: on setting `a` and label `y`, the program
`Wy y` in the mode `tab y a`. -/
noncomputable def ctlSel {L k : ℕ} (Wy : Bits (Fin L) → Op R)
    (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) : Op (Fin k ⊕ (Fin L ⊕ R)) :=
  selOp2 fun a y => modeOp (Wy y) (tab y a)

/-- **The binary selection is the selection with the effective modes** of any family agreeing
with the programs on the labels below `m`. -/
theorem binSel_eq_ctlSel {m L k : ℕ} (W : Fin m → Op R) (μ : Fin m → Bits (Fin k) → Bits (Fin 2))
    (Wy : Bits (Fin L) → Op R) (hW : ∀ y (h : bitsVal y < m), Wy y = W ⟨bitsVal y, h⟩) :
    binSel W μ = ctlSel Wy (modeTab μ) := by
  unfold binSel ctlSel
  congr 1
  funext a y
  unfold binOp modeTab
  split_ifs with h
  · rw [hW y h]
  · rw [modeOp_off]

end Def

/-! ### Auxiliary facts -/

section Aux

/-- A lifted operator commutes with an embedding whose wires off the image are fixed. -/
lemma liftOp_mul_bemb_extend {ι κ β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype β] [DecidableEq β] {f : ι → κ} (hf : Function.Injective f)
    (M : Op ι) {σ : β → Bits ι} {X : Matrix β β ℂ} (hM : M * bemb σ = bemb σ * X) (c : Bits κ) :
    liftOp f M * bemb (fun b => Function.extend f (σ b) c) =
      bemb (fun b => Function.extend f (σ b) c) * X := by
  ext z b
  rw [mul_bemb_apply, liftOp_apply hf, Function.extend_comp hf, bemb_mul_apply]
  have hM' : M (z ∘ f) (σ b) = ∑ b', if z ∘ f = σ b' then X b' b else 0 := by
    rw [← mul_bemb_apply M σ (z ∘ f) b, hM, bemb_mul_apply]
  -- `z` agrees with `extend f u c` off the image exactly when it agrees with `c` there
  have hag : ∀ u : Bits ι, AgreeOff f z (Function.extend f u c) ↔ AgreeOff f z c := by
    intro u
    refine forall_congr' fun k => imp_congr_right fun hk => ?_
    rw [Function.extend_apply' _ _ _ hk]
  have heq : ∀ u : Bits ι, z = Function.extend f u c ↔ z ∘ f = u ∧ AgreeOff f z c := by
    intro u
    constructor
    · rintro rfl
      exact ⟨Function.extend_comp hf u c, fun k hk => Function.extend_apply' _ _ _ hk⟩
    · rintro ⟨h1, h2⟩
      funext k
      by_cases hk : ∃ a, f a = k
      · obtain ⟨a, rfl⟩ := hk
        rw [hf.extend_apply, ← h1]
        rfl
      · rw [Function.extend_apply' _ _ _ hk]
        exact h2 k hk
  rw [hM']
  by_cases hz : AgreeOff f z c
  · rw [if_pos ((hag (σ b)).2 hz)]
    apply Finset.sum_congr rfl
    intro b' _
    by_cases h1 : z ∘ f = σ b'
    · rw [if_pos h1, if_pos ((heq (σ b')).2 ⟨h1, hz⟩)]
    · rw [if_neg h1, if_neg fun h => h1 ((heq (σ b')).1 h).1]
  · rw [if_neg fun h => hz ((hag (σ b)).1 h)]
    symm
    apply Finset.sum_eq_zero
    intro b' _
    rw [if_neg fun h => hz ((heq (σ b')).1 h).2]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A classical gate list acting off the register `r` commutes with writing the register. -/
lemma listFn_regSet_of_frame {gs : List (Gate ι)} {U : ι → Prop} (h : Circ.Frame gs U)
    {n : ℕ} (r : Fin n → ι) (hr : ∀ i, ¬U (r i)) (y : Bits (Fin n)) (z : Bits ι) :
    Circ.listFn gs (regSet r y z) = regSet r y (Circ.listFn gs z) := by
  classical
  funext v
  have hset : ∀ (z' : Bits ι), (∃ i, r i = v) →
      regSet r y z' v = regSet r y z v := by
    intro z' hv
    simp only [regSet, Function.extend_def, dif_pos hv]
  by_cases hU : U v
  · have hv : ¬∃ i, r i = v := by rintro ⟨i, rfl⟩; exact hr i hU
    rw [regSet_apply_of_not_mem _ _ _ hv]
    refine Circ.listFn_congr_of_frame h _ _ (fun w hw => ?_) v hU
    have hw' : ¬∃ i, r i = w := by rintro ⟨i, rfl⟩; exact hr i hw
    exact regSet_apply_of_not_mem _ _ _ hw'
  · rw [Circ.listFn_apply_of_frame h _ v hU]
    by_cases hv : ∃ i, r i = v
    · exact (hset _ hv).symm
    · rw [regSet_apply_of_not_mem _ _ _ hv, regSet_apply_of_not_mem _ _ _ hv,
        Circ.listFn_apply_of_frame h _ v hU]

/-- Renumbering the temporaries keeps an implementation. -/
lemma implements_renumT {Pw T T' : Type} [Fintype Pw] [DecidableEq Pw] [Fintype T]
    [DecidableEq T] [Fintype T'] [DecidableEq T'] (e : T ≃ T') {c : Circ (Pw ⊕ T)} {V : Op Pw}
    (hc : Implements c (cleanEmb Pw T) V) :
    Implements (c.map (Sum.map id e)) (cleanEmb Pw T') V := by
  have hw : WireCompat (Sum.map id e : Pw ⊕ T → Pw ⊕ T') Sum.inl Sum.inl id :=
    { inj_f := Sum.map_injective.2 ⟨Function.injective_id, e.injective⟩
      inj_i₁ := Sum.inl_injective
      inj_i₂ := Sum.inl_injective
      inj_h := Function.injective_id
      comm := fun _ => rfl
      temp := by
        intro a ha
        rcases a with p | i
        · exact absurd ⟨p, rfl⟩ ha
        · rintro ⟨q, hq⟩; cases hq }
  rw [cleanEmb_eq] at hc ⊢
  have := Implements.map hw hc
  rwa [liftOp_id] at this

omit [Fintype ι] [DecidableEq ι] in
/-- Every gate of a list whose circuit is elementary is elementary. -/
lemma elem_of_ofList : ∀ {gs : List (Gate ι)}, (Circ.ofList gs).Elem → ∀ g ∈ gs, g.Elem
  | [], _ => by simp
  | g :: gs, h => by
    intro g' hg'
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact h.1
    · exact elem_of_ofList h.2 g' hg'

end Aux

/-! ### The wires of the binary selection -/

namespace Bin

/-- The number of row bits of a label of `L` bits. -/
abbrev rL (L : ℕ) : ℕ := L - L / 2

/-- The number of column bits of a label of `L` bits. -/
abbrev cL (L : ℕ) : ℕ := L / 2

lemma rL_add_cL (L : ℕ) : rL L + cL L = L := by simp only [rL, cL]; omega

lemma rL_le (L : ℕ) : rL L ≤ L := by simp only [rL]; omega

/-- **The temporaries of the mode lookup**: row, column and setting indicators, the combined
indicators, the column words of two bits and the auxiliary wire of the linear maps. -/
abbrev LkT (Lr Lc k : ℕ) : Type :=
  Bits (Fin Lr) ⊕ (Bits (Fin Lc) ⊕ (Bits (Fin k) ⊕ ((Bits (Fin Lr) × Bits (Fin k)) ⊕
    ((Bits (Fin Lc) × Fin 2) ⊕ Unit))))

/-- **The wires of the binary selection**: the control register, the label and the target wires
(persistent), then the two mode wires, the lookup temporaries and the selector's temporaries. -/
abbrev BW (k L : ℕ) (R : Type) (t : ℕ) : Type :=
  (Fin k ⊕ (Fin L ⊕ R)) ⊕ (Fin 2 ⊕ (LkT (rL L) (cL L) k ⊕ Fin t))

variable {k L : ℕ} {R : Type} {t : ℕ}

/-- Bit `i` of the control setting. -/
def setB (i : Fin k) : BW k L R t := .inl (.inl i)

/-- Bit `l` of the label. -/
def labB (l : Fin L) : BW k L R t := .inl (.inr (.inl l))

/-- Row bit `i` of the label (label bit `i`). -/
def rowB (i : Fin (rL L)) : BW k L R t := labB ⟨i, lt_of_lt_of_le i.isLt (rL_le L)⟩

/-- Column bit `i` of the label (label bit `⌈L/2⌉ + i`). -/
def colB (i : Fin (cL L)) : BW k L R t :=
  labB ⟨rL L + i, by have := rL_add_cL L; have := i.isLt; omega⟩

/-- Mode wire `i`. -/
def mdW (i : Fin 2) : BW k L R t := .inr (.inl i)

/-- A lookup temporary. -/
def tmpW (u : LkT (rL L) (cL L) k) : BW k L R t := .inr (.inr (.inl u))

/-- The row indicators. -/
def rowW (a : Bits (Fin (rL L))) : BW k L R t := tmpW (.inl a)

/-- The column indicators. -/
def colW (c : Bits (Fin (cL L))) : BW k L R t := tmpW (.inr (.inl c))

/-- The setting indicators. -/
def setW (b : Bits (Fin k)) : BW k L R t := tmpW (.inr (.inr (.inl b)))

/-- The combined indicators. -/
def cmbW (p : Bits (Fin (rL L)) × Bits (Fin k)) : BW k L R t := tmpW (.inr (.inr (.inr (.inl p))))

/-- The column words. -/
def wrdW (q : Bits (Fin (cL L)) × Fin 2) : BW k L R t :=
  tmpW (.inr (.inr (.inr (.inr (.inl q)))))

/-- The auxiliary wire of the linear maps. -/
def auxW : BW k L R t := tmpW (.inr (.inr (.inr (.inr (.inr ())))))

/-- The label from its row and column parts. -/
def joinRC {L : ℕ} (r : Bits (Fin (rL L))) (c : Bits (Fin (cL L))) : Bits (Fin L) :=
  fun l => if h : (l : ℕ) < rL L then r ⟨l, h⟩ else
    c ⟨l - rL L, by have := rL_add_cL L; have := l.isLt; omega⟩

lemma joinRC_split (z : Bits (BW k L R t)) :
    joinRC (z ∘ rowB) (z ∘ colB) = z ∘ labB := by
  funext l
  unfold joinRC
  split_ifs with h
  · rfl
  · simp only [Function.comp_apply, colB]
    congr 2
    ext
    simp only
    have := rL_add_cL L
    omega

/-- **The lookup table** of the instruction read: the two bits of the effective mode of the label
with row `r` and column `c`, for the setting `a`. -/
def tabRC (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) (r : Bits (Fin (rL L)))
    (c : Bits (Fin (cL L))) (a : Bits (Fin k)) : Bits (Fin 2) :=
  tab (joinRC r c) a

/-! ### Distinctness of the wires -/

section Distinct

lemma rowW_inj : Function.Injective (rowW (k := k) (L := L) (R := R) (t := t)) := by
  intro a b h; simpa [rowW, tmpW] using h
lemma colW_inj : Function.Injective (colW (k := k) (L := L) (R := R) (t := t)) := by
  intro a b h; simpa [colW, tmpW] using h
lemma setW_inj : Function.Injective (setW (k := k) (L := L) (R := R) (t := t)) := by
  intro a b h; simpa [setW, tmpW] using h
lemma cmbW_inj : Function.Injective (cmbW (k := k) (L := L) (R := R) (t := t)) := by
  intro a b h; simpa [cmbW, tmpW] using h
lemma wrdW_inj : Function.Injective (wrdW (k := k) (L := L) (R := R) (t := t)) := by
  intro a b h; simpa [wrdW, tmpW] using h
lemma mdW_inj : Function.Injective (mdW (k := k) (L := L) (R := R) (t := t)) := by
  intro a b h; simpa [mdW] using h

lemma prepOK : Ext.PrepOK (setB (k := k) (L := L) (R := R) (t := t)) rowW setW cmbW where
  e_inj := setW_inj
  g_inj := cmbW_inj
  yi_e := fun i b => by simp [setB, setW, tmpW]
  R_e := fun a b => by simp [rowW, setW, tmpW]
  R_g := fun a p => by simp [rowW, cmbW, tmpW]
  e_g := fun b p => by simp [setW, cmbW, tmpW]

lemma readOK : Ext.ReadOK (cmbW (k := k) (L := L) (R := R) (t := t)) colW wrdW auxW mdW where
  wd_inj := wrdW_inj
  tg_inj := mdW_inj
  g_wd := fun p q => by simp [cmbW, wrdW, tmpW]
  g_aux := fun p => by simp [cmbW, auxW, tmpW]
  wd_aux := fun q => by simp [wrdW, auxW, tmpW]
  C_wd := fun l q => by simp [colW, wrdW, tmpW]
  C_tg := fun l q => by simp [colW, mdW, tmpW]
  wd_tg := fun q i => by simp [wrdW, mdW, tmpW]
  g_tg := fun p i => by simp [cmbW, mdW, tmpW]
  aux_tg := fun i => by simp [auxW, mdW, tmpW]

end Distinct

/-! ### The mode lookup -/

variable [Fintype R] [DecidableEq R]

/-- The indicator preparation of the lookup: row and column decoders, then the setting
indicators and the combined indicators. -/
noncomputable def lkPre : List (Gate (BW k L R t)) :=
  Circ.decoder (rL L) rowB rowW ++ Circ.decoder (cL L) colB colW ++
    Ext.gPrep setB rowW setW cmbW

/-- **The mode lookup**: prepare the indicators, read the two bits of the effective mode into the
mode wires (Eqs. (222)–(223)), erase the indicators. -/
noncomputable def lkGates (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) :
    List (Gate (BW k L R t)) :=
  lkPre ++ Ext.extRead (tabRC tab) cmbW colW wrdW auxW mdW ++ lkPre.reverse

lemma lkPre_classical : ∀ g ∈ (lkPre : List (Gate (BW k L R t))), Circ.Classical g := by
  intro g hg
  simp only [lkPre, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact Circ.decoder_classical _ _ _ g hg
  · exact Circ.decoder_classical _ _ _ g hg
  · exact Ext.gPrep_classical _ _ _ _ g hg

lemma lkGates_classical (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) :
    ∀ g ∈ (lkGates tab : List (Gate (BW k L R t))), Circ.Classical g := by
  intro g hg
  simp only [lkGates, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact lkPre_classical g hg
  · exact Ext.extRead_classical _ _ _ _ _ _ g hg
  · exact lkPre_classical g hg

/-- The indicator preparation changes no mode wire. -/
lemma frame_lkPre :
    Circ.Frame (lkPre : List (Gate (BW k L R t))) fun v => ∀ i, mdW i ≠ v := by
  refine Circ.Frame.append (Circ.Frame.append ?_ ?_) ?_
  · refine (Circ.decoder_frame _ rowB rowW).mono ?_
    rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩) j <;> simp [mdW, rowB, labB, rowW, tmpW]
  · refine (Circ.decoder_frame _ colB colW).mono ?_
    rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩) j <;> simp [mdW, colB, labB, colW, tmpW]
  · refine (Ext.frame_gPrep setB rowW setW cmbW).mono ?_
    rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨p, rfl⟩) j <;>
      simp [mdW, setB, rowW, setW, cmbW, tmpW]

/-- **The mode lookup.** On clean lookup temporaries, the lookup XORs the effective mode
`tab y a` of the label `y` and the setting `a` into the mode wires and changes no other wire. -/
theorem listFn_lkGates (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2))
    (z : Bits (BW k L R t)) (hz : ∀ u, z (tmpW u) = false) :
    Circ.listFn (lkGates tab) z =
      regSet mdW (bxor (z ∘ mdW) (tab (z ∘ labB) (z ∘ setB))) z := by
  -- the row decoder
  obtain ⟨d1, d1o⟩ := Circ.listFn_decoder (rL L) rowB rowW rowW_inj
    (fun i a => by simp [rowB, labB, rowW, tmpW]) z (fun a => hz _)
  set z₁ := Circ.listFn (Circ.decoder (rL L) rowB rowW) z with hz₁
  have e1 : ∀ v, (∀ a, rowW a ≠ v) → z₁ v = z v := d1o
  -- the column decoder
  obtain ⟨d2, d2o⟩ := Circ.listFn_decoder (cL L) colB colW colW_inj
    (fun i a => by simp [colB, labB, colW, tmpW]) z₁
    (fun c => by rw [e1 _ (fun a => by simp [rowW, colW, tmpW])]; exact hz _)
  set z₂ := Circ.listFn (Circ.decoder (cL L) colB colW) z₁ with hz₂
  have e2 : ∀ v, (∀ a, rowW a ≠ v) → (∀ c, colW c ≠ v) → z₂ v = z v := fun v h1 h2 => by
    rw [d2o v h2, e1 v h1]
  have hrow : ∀ a, z₂ (rowW a) = decide (z₂ ∘ rowB = a) := by
    intro a
    have ec : z₂ ∘ rowB = z ∘ rowB := funext fun i =>
      e2 _ (fun a => by simp [rowB, labB, rowW, tmpW]) (fun c => by simp [rowB, labB, colW, tmpW])
    rw [d2o _ (fun c => by simp [rowW, colW, tmpW]), d1, ec]
  have hcol : ∀ c, z₂ (colW c) = decide (z₂ ∘ colB = c) := by
    intro c
    have ec : z₂ ∘ colB = z₁ ∘ colB := funext fun i => d2o _ (fun c => by
      simp [colB, labB, colW, tmpW])
    rw [d2, ec]
  -- the setting and combined indicators: the read conditions
  have hgood := Ext.readGood_gPrep (yr := rowB) (yc := colB) (C := colW) (wd := wrdW)
    (aux := auxW) prepOK (fun v hv => by
      rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨q, rfl⟩ | rfl <;>
        constructor <;> intros <;>
        simp [rowB, colB, setB, labB, colW, wrdW, auxW, setW, cmbW, tmpW])
    z₂ (fun b => by rw [e2 _ (fun a => by simp [rowW, setW, tmpW])
      (fun c => by simp [colW, setW, tmpW])]; exact hz _)
    (fun p => by rw [e2 _ (fun a => by simp [rowW, cmbW, tmpW])
      (fun c => by simp [colW, cmbW, tmpW])]; exact hz _)
    hrow hcol
    (fun q => by rw [e2 _ (fun a => by simp [rowW, wrdW, tmpW])
      (fun c => by simp [colW, wrdW, tmpW])]; exact hz _)
    (by rw [e2 _ (fun a => by simp [rowW, auxW, tmpW]) (fun c => by simp [colW, auxW, tmpW])]
        exact hz _)
  set z₃ := Circ.listFn (Ext.gPrep setB rowW setW cmbW) z₂ with hz₃
  have hpre : Circ.listFn lkPre z = z₃ := by
    rw [lkPre, Circ.listFn_append, Circ.listFn_append]
    rfl
  -- the preparation changes only the indicators
  have e3 : ∀ v, (∀ a, rowW a ≠ v) → (∀ c, colW c ≠ v) → (∀ b, setW b ≠ v) →
      (∀ p, cmbW p ≠ v) → z₃ v = z v := by
    intro v h1 h2 h3 h4
    rw [hz₃, (Ext.listFn_gPrep prepOK z₂ (fun b => by
      rw [e2 _ (fun a => by simp [rowW, setW, tmpW]) (fun c => by simp [colW, setW, tmpW])]
      exact hz _) (fun p => by
      rw [e2 _ (fun a => by simp [rowW, cmbW, tmpW]) (fun c => by simp [colW, cmbW, tmpW])]
      exact hz _)).2.2 v h3 h4, e2 v h1 h2]
  have eB : ∀ (w : BW k L R t), (∃ i, rowB i = w) ∨ (∃ i, colB i = w) ∨ (∃ i, setB i = w) ∨
      (∃ i, mdW i = w) → z₃ w = z w := by
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩) <;>
      exact e3 _ (fun a => by simp [rowB, colB, setB, mdW, labB, rowW, tmpW])
        (fun c => by simp [rowB, colB, setB, mdW, labB, colW, tmpW])
        (fun b => by simp [rowB, colB, setB, mdW, labB, setW, tmpW])
        (fun p => by simp [rowB, colB, setB, mdW, labB, cmbW, tmpW])
  have hr : z₃ ∘ rowB = z ∘ rowB := funext fun i => eB _ (Or.inl ⟨i, rfl⟩)
  have hc : z₃ ∘ colB = z ∘ colB := funext fun i => eB _ (Or.inr (Or.inl ⟨i, rfl⟩))
  have hs : z₃ ∘ setB = z ∘ setB := funext fun i => eB _ (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
  have hm : z₃ ∘ mdW = z ∘ mdW := funext fun i => eB _ (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  -- the read
  have hread := Ext.listFn_extRead (T := tabRC tab) readOK z₃ hgood
  rw [hr, hc, hs, hm] at hread
  have htab : tabRC tab (z ∘ rowB) (z ∘ colB) (z ∘ setB) = tab (z ∘ labB) (z ∘ setB) := by
    rw [tabRC, joinRC_split]
  rw [htab] at hread
  -- the erasure
  rw [lkGates, Circ.listFn_append, Circ.listFn_append, Function.comp_apply, Function.comp_apply,
    hpre, hread, listFn_regSet_of_frame frame_lkPre.reverse mdW (fun i h => h i rfl), ← hpre,
    Circ.listFn_reverse_apply]

/-! ### The circuit -/

/-- The wires of the selector inside the binary selection: its mode wires on the computed mode
wires, its label and target wires on the label and target wires, its temporaries after the lookup
temporaries. -/
def selMap : (Fin 2 ⊕ (Fin L ⊕ R)) ⊕ Fin t → BW k L R t
  | .inl (.inl i) => .inr (.inl i)
  | .inl (.inr p) => .inl (.inr p)
  | .inr s => .inr (.inr (.inr s))

omit [Fintype R] [DecidableEq R] in
lemma selMap_injective : Function.Injective (selMap (k := k) (L := L) (R := R) (t := t)) := by
  intro a b h
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> simp_all [selMap]

/-- **The binary selection circuit**: the mode lookup, one coherent selector with modes on the
computed mode wires, and the mode lookup again, which erases the mode wires. -/
noncomputable def binCirc (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2))
    (cs : Circ ((Fin 2 ⊕ (Fin L ⊕ R)) ⊕ Fin t)) : Circ (BW k L R t) :=
  (Circ.ofList (lkGates tab)).seq ((cs.map selMap).seq (Circ.ofList (lkGates tab)))

/-- The visible wires of the proof: the mode wires and the persistent wires. -/
abbrev VW (k L : ℕ) (R : Type) : Type := Fin 2 ⊕ (Fin k ⊕ (Fin L ⊕ R))

/-- The visible wires among all wires. -/
def iV : VW k L R → BW k L R t
  | .inl i => .inr (.inl i)
  | .inr p => .inl p

omit [Fintype R] [DecidableEq R] in
lemma iV_injective : Function.Injective (iV (k := k) (L := L) (R := R) (t := t)) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;> simp_all [iV]

/-- The selector's persistent wires among the visible wires. -/
def hV : Fin 2 ⊕ (Fin L ⊕ R) → VW k L R
  | .inl i => .inl i
  | .inr p => .inr (.inr p)

omit [Fintype R] [DecidableEq R] in
lemma hV_injective : Function.Injective (hV (k := k) (L := L) (R := R)) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;> simp_all [hV]

/-- **The lookup on the visible wires**: XOR the effective mode into the mode wires. -/
def pf (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) (v : Bits (VW k L R)) :
    Bits (VW k L R) :=
  Sum.elim (fun i => xor (v (.inl i))
      (tab (fun l => v (.inr (.inr (.inl l)))) (fun j => v (.inr (.inl j))) i))
    (fun p => v (.inr p))

omit [Fintype R] [DecidableEq R] in
lemma zeroExt_iV_inl (v : Bits (VW k L R)) (p : Fin k ⊕ (Fin L ⊕ R)) :
    zeroExt (iV (t := t)) v (.inl p) = v (.inr p) :=
  zeroExt_apply_image iV_injective v (.inr p)

omit [Fintype R] [DecidableEq R] in
lemma zeroExt_iV_md (v : Bits (VW k L R)) (i : Fin 2) :
    zeroExt (iV (t := t)) v (.inr (.inl i)) = v (.inl i) :=
  zeroExt_apply_image iV_injective v (.inl i)

omit [Fintype R] [DecidableEq R] in
lemma zeroExt_iV_tmp (v : Bits (VW k L R)) (u : LkT (rL L) (cL L) k ⊕ Fin t) :
    zeroExt (iV (t := t)) v (.inr (.inr u)) = false := by
  apply zeroExt_apply_of_not_mem
  rintro ⟨q, hq⟩
  rcases q with q | q <;> simp [iV] at hq

/-- The lookup on zero-extended visible states. -/
lemma listFn_lk_zeroExt (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2))
    (v : Bits (VW k L R)) :
    Circ.listFn (lkGates tab) (zeroExt (iV (t := t)) v) = zeroExt iV (pf tab v) := by
  rw [listFn_lkGates tab _ (fun u => zeroExt_iV_tmp v (.inl u))]
  have hlab : zeroExt (iV (t := t)) v ∘ labB = fun l => v (.inr (.inr (.inl l))) := by
    funext l; exact zeroExt_iV_inl v _
  have hset : zeroExt (iV (t := t)) v ∘ setB = fun j => v (.inr (.inl j)) := by
    funext j; exact zeroExt_iV_inl v _
  rw [hlab, hset]
  funext w
  rcases w with p | (i | u)
  · rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨i, hi⟩; simp [mdW] at hi), zeroExt_iV_inl,
      zeroExt_iV_inl]
    rfl
  · rw [show (Sum.inr (Sum.inl i) : BW k L R t) = mdW i from rfl, regSet_apply_image mdW_inj,
      show (mdW i : BW k L R t) = Sum.inr (Sum.inl i) from rfl, zeroExt_iV_md]
    simp only [bxor, Function.comp_apply]
    rw [show (mdW i : BW k L R t) = Sum.inr (Sum.inl i) from rfl, zeroExt_iV_md]
    rfl
  · rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨i, hi⟩; simp [mdW] at hi), zeroExt_iV_tmp,
      zeroExt_iV_tmp]

/-- **The lookup implements the basis map `pf`** on the visible wires (one record). -/
lemma implements_lk (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) :
    Implements (Circ.ofList (lkGates (R := R) (t := t) tab)) (bemb (zeroExt (iV (t := t))))
      (bemb (pf tab)) := by
  apply implements_of_recs (Circ.recs_ofList _)
  rw [listOp_classical_mul_bemb (lkGates_classical tab), bemb_mul_bemb]
  congr 1
  funext v
  exact listFn_lk_zeroExt tab v

omit [Fintype R] [DecidableEq R] in
/-- The selector's wires are compatible with the visible wires. -/
lemma wc_sel : WireCompat (selMap (k := k) (L := L) (R := R) (t := t)) Sum.inl iV hV where
  inj_f := selMap_injective
  inj_i₁ := Sum.inl_injective
  inj_i₂ := iV_injective
  inj_h := hV_injective
  comm := by rintro (i | p) <;> rfl
  temp := by
    rintro ((i | p) | s) ha
    · exact absurd ⟨_, rfl⟩ ha
    · exact absurd ⟨_, rfl⟩ ha
    · rintro ⟨q, hq⟩
      rcases q with q | q <;> simp [iV, selMap] at hq

/-- The visible sector of mode `μ`, setting `a` and label `y`. -/
def secV (μ : Bits (Fin 2)) (a : Bits (Fin k)) (y : Bits (Fin L)) (r : Bits R) :
    Bits (VW k L R) :=
  Sum.elim μ (Sum.elim a (Sum.elim y r))

/-- **The lifted selector on a visible sector**: it acts as `modeOp (Wy y) μ`. -/
lemma liftOp_modeSelect_secV (Wy : Bits (Fin L) → Op R) (μ : Bits (Fin 2)) (a : Bits (Fin k))
    (y : Bits (Fin L)) :
    liftOp (hV (k := k)) (modeSelect Wy) * bemb (secV μ a y) =
      bemb (secV μ a y) * modeOp (Wy y) μ := by
  have hM := modeSelect_mul_sectorEmb Wy μ y
  unfold sectorEmb at hM
  have h := liftOp_mul_bemb_extend hV_injective (modeSelect Wy) hM
    (Sum.elim (fun _ => false) (Sum.elim a fun _ => false) : Bits (VW k L R))
  have e : (fun r : Bits R => Function.extend (hV (k := k)) (Sum.elim μ (Sum.elim y r))
      (Sum.elim (fun _ => false) (Sum.elim a fun _ => false) : Bits (VW k L R))) =
      secV μ a y := by
    funext r w
    rcases w with i | (j | p)
    · exact hV_injective.extend_apply (Sum.elim μ (Sum.elim y r)) _ (.inl i)
    · rw [Function.extend_apply']
      · rfl
      · rintro ⟨q, hq⟩
        rcases q with q | q <;> simp [hV] at hq
    · exact hV_injective.extend_apply (Sum.elim μ (Sum.elim y r)) _ (.inr p)
  rw [e] at h
  exact h

/-- The embedding with clean mode wires. -/
def e₂ (x : Bits (Fin k ⊕ (Fin L ⊕ R))) : Bits (VW k L R) := Sum.elim (fun _ => false) x

/-- **The binary selection circuit implements the selection with looked-up modes.** If the
selector `cs` implements the coherent selection with modes `modeSelect Wy` on the clean embedding
of its temporaries, then `binCirc tab cs` implements `ctlSel Wy tab` on the clean embedding of the
mode wires, the lookup temporaries and the selector's temporaries: on arbitrary inputs on the
control register, the label, the data and the persistent work, every record applies its scalar
times `modeOp (Wy y) (tab y a)` on the sector of setting `a` and label `y`. -/
theorem implements_binCirc (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2))
    (Wy : Bits (Fin L) → Op R) {cs : Circ ((Fin 2 ⊕ (Fin L ⊕ R)) ⊕ Fin t)}
    (hcs : Implements cs (cleanEmb (Fin 2 ⊕ (Fin L ⊕ R)) (Fin t)) (modeSelect Wy)) :
    Implements (binCirc tab cs)
      (cleanEmb (Fin k ⊕ (Fin L ⊕ R)) (Fin 2 ⊕ (LkT (rL L) (cL L) k ⊕ Fin t)))
      (ctlSel Wy tab) := by
  rw [cleanEmb_eq] at hcs
  have h1 := implements_lk (R := R) (t := t) tab
  have h2 := Implements.map (wc_sel (k := k)) hcs
  have h3 := h1.seq (h2.seq h1)
  have key : bemb (pf tab) * liftOp (hV (k := k)) (modeSelect Wy) * bemb (pf tab) *
      bemb (e₂ (k := k) (L := L) (R := R)) = bemb e₂ * ctlSel Wy tab := by
    apply ext_ctlSec
    intro a y
    have s0 : bemb (e₂ (k := k) (L := L) (R := R)) * ctlSec a y = bemb (secV offMode a y) := by
      rw [ctlSec, bemb_mul_bemb]
      rfl
    have s1 : bemb (pf tab) * bemb (secV (R := R) offMode a y) = bemb (secV (tab y a) a y) := by
      rw [bemb_mul_bemb]
      congr 1
      funext r w
      rcases w with i | p
      · simp [pf, secV, offMode]
      · rfl
    have s2 : bemb (pf tab) * bemb (secV (R := R) (tab y a) a y) = bemb (secV offMode a y) := by
      rw [bemb_mul_bemb]
      congr 1
      funext r w
      rcases w with i | p
      · simp [pf, secV, offMode]
      · rfl
    calc bemb (pf tab) * liftOp hV (modeSelect Wy) * bemb (pf tab) * bemb e₂ * ctlSec a y
        = bemb (pf tab) * (liftOp hV (modeSelect Wy) *
            (bemb (pf tab) * (bemb e₂ * ctlSec a y))) := by
          simp only [Matrix.mul_assoc]
      _ = bemb (pf tab) * (bemb (secV (tab y a) a y) * modeOp (Wy y) (tab y a)) := by
          rw [s0, s1, liftOp_modeSelect_secV]
      _ = bemb (secV offMode a y) * modeOp (Wy y) (tab y a) := by
          rw [← Matrix.mul_assoc, s2]
      _ = bemb e₂ * ctlSel Wy tab * ctlSec a y := by
          rw [Matrix.mul_assoc, ctlSel, selOp2_mul_ctlSec, ← Matrix.mul_assoc, s0]
  have h4 := h3.cleanup key
  refine h4.congr_emb ?_
  rw [bemb_mul_bemb, cleanEmb]
  congr 1
  funext x w
  rcases w with p | (i | u)
  · exact zeroExt_iV_inl _ p
  · exact zeroExt_iV_md _ i
  · exact zeroExt_iV_tmp _ u

/-! ### Resources -/

omit [Fintype R] [DecidableEq R] in
/-- Every gate of the lookup is elementary. -/
lemma elem_lkGates (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) :
    ∀ g ∈ (lkGates tab : List (Gate (BW k L R t))), g.Elem := by
  have hpre : ∀ g ∈ (lkPre : List (Gate (BW k L R t))), g.Elem := by
    intro g hg
    simp only [lkPre, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact Ext.elem_decoder _ _ _ rowW_inj (fun i a => by simp [rowB, labB, rowW, tmpW]) g hg
    · exact Ext.elem_decoder _ _ _ colW_inj (fun i a => by simp [colB, labB, colW, tmpW]) g hg
    · exact elem_of_ofList (Ext.elem_gPrep _ _ _ _ prepOK) g hg
  intro g hg
  simp only [lkGates, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact hpre g hg
  · exact elem_of_ofList (Ext.elem_extRead _ _ _ _ _ _ readOK) g hg
  · exact hpre g hg

omit [Fintype R] [DecidableEq R] in
/-- The binary selection circuit is elementary if the selector is. -/
lemma elem_binCirc (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2))
    {cs : Circ ((Fin 2 ⊕ (Fin L ⊕ R)) ⊕ Fin t)} (hcs : cs.Elem) : (binCirc tab cs).Elem :=
  (Circ.elem_ofList (elem_lkGates tab)).seq
    ((hcs.map selMap_injective).seq (Circ.elem_ofList (elem_lkGates tab)))

/-- The Toffoli gates of the lookup: the decoders, the setting indicators and the combined
indicators twice, and the selection of the column word. -/
lemma tof_lkGates (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) :
    ((lkGates tab : List (Gate (BW k L R t))).map Gate.tof).sum =
      2 * ((2 ^ rL L - 1) + (2 ^ cL L - 1) + ((2 ^ k - 1) + 2 ^ rL L * 2 ^ k)) +
        2 ^ cL L * 2 := by
  have hpre : ((lkPre : List (Gate (BW k L R t))).map Gate.tof).sum =
      (2 ^ rL L - 1) + (2 ^ cL L - 1) + ((2 ^ k - 1) + 2 ^ rL L * 2 ^ k) := by
    rw [lkPre, List.map_append, List.map_append, List.sum_append, List.sum_append,
      XorLk.tof_decoder, XorLk.tof_decoder, ← Circ.tofCount_ofList, Ext.tofCount_gPrep]
  have hrd := Ext.tofCount_extRead (tabRC tab) (cmbW (k := k) (L := L) (R := R) (t := t)) colW
    wrdW auxW mdW
  rw [Circ.tofCount_ofList] at hrd
  rw [lkGates, List.map_append, List.map_append, List.sum_append, List.sum_append, hpre, hrd,
    List.map_reverse, List.sum_reverse, hpre]
  ring

/-- A bound on the operations of the lookup, uniform in the table. -/
lemma length_lkGates_le (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) :
    ((lkGates tab : List (Gate (BW k L R t))).length : ℝ) ≤
      14 * (2 ^ k * 2 ^ rL L) +
        (2 * (9 * (((2 ^ rL L * 2 ^ k : ℕ) : ℝ) * ((2 ^ cL L * 2 : ℕ) : ℝ) /
          Real.logb 2 (2 + ((2 ^ cL L * 2 : ℕ) : ℝ)) + ((2 ^ cL L * 2 : ℕ) : ℝ))) +
          ((2 ^ cL L * 2 : ℕ) : ℝ)) := by
  have hpre : (lkPre : List (Gate (BW k L R t))).length ≤ 7 * (2 ^ k * 2 ^ rL L) := by
    have e1 := Ext.opCount_gPrep (setB (k := k) (L := L) (R := R) (t := t)) rowW setW cmbW
    rw [Circ.opCount_ofList] at e1
    rw [lkPre, List.length_append, List.length_append, XorLk.length_decoder,
      XorLk.length_decoder, e1]
    have h1 : 2 ^ cL L ≤ 2 ^ rL L :=
      Nat.pow_le_pow_right (by norm_num) (by simp only [rL, cL]; omega)
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ rL L := Nat.one_le_two_pow
    have h4 : 2 ^ rL L ≤ 2 ^ k * 2 ^ rL L := Nat.le_mul_of_pos_left _ (by positivity)
    have h5 : 2 ^ k ≤ 2 ^ k * 2 ^ rL L := Nat.le_mul_of_pos_right _ (by positivity)
    have h6 : 2 ^ rL L * 2 ^ k = 2 ^ k * 2 ^ rL L := Nat.mul_comm _ _
    rw [pow_succ, pow_succ, pow_succ]
    omega
  have hrd := Ext.opCount_extRead_le (tabRC tab) (cmbW (k := k) (L := L) (R := R) (t := t)) colW
    wrdW auxW mdW
  rw [Circ.opCount_ofList] at hrd
  rw [lkGates, List.length_append, List.length_append, List.length_reverse]
  have hpre' : ((lkPre : List (Gate (BW k L R t))).length : ℝ) ≤ 7 * (2 ^ k * 2 ^ rL L) := by
    exact_mod_cast hpre
  push_cast at hrd ⊢
  linarith

omit [DecidableEq R] in
/-- The number of wires of the binary selection circuit. -/
lemma card_BW : Fintype.card (BW k L R t) =
    Fintype.card ((Fin 2 ⊕ (Fin L ⊕ R)) ⊕ Fin t) + (k + (2 ^ rL L + (2 ^ cL L + (2 ^ k +
      (2 ^ rL L * 2 ^ k + (2 ^ cL L * 2 + 1)))))) := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_unit]
  ring

/-- The number of temporaries of the binary selection circuit. -/
lemma card_tmp : Fintype.card (Fin 2 ⊕ (LkT (rL L) (cL L) k ⊕ Fin t)) =
    t + (2 + (2 ^ rL L + (2 ^ cL L + (2 ^ k + (2 ^ rL L * 2 ^ k + (2 ^ cL L * 2 + 1)))))) := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_unit]
  ring

/-! ### Bounds on the added resources -/

/-- The Toffoli gates of the lookup are at most `10 · 2^k 2^{⌈L/2⌉}`. -/
lemma tof_lkGates_le (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) :
    ((lkGates tab : List (Gate (BW k L R t))).map Gate.tof).sum ≤ 10 * (2 ^ k * 2 ^ rL L) := by
  rw [tof_lkGates]
  have h1 : 2 ^ cL L ≤ 2 ^ rL L := Nat.pow_le_pow_right (by norm_num) (by simp only [rL, cL]; omega)
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h4 : 2 ^ rL L ≤ 2 ^ k * 2 ^ rL L := Nat.le_mul_of_pos_left _ (by positivity)
  have h5 : 2 ^ k ≤ 2 ^ k * 2 ^ rL L := Nat.le_mul_of_pos_right _ (by positivity)
  have h6 : 2 ^ rL L * 2 ^ k = 2 ^ k * 2 ^ rL L := Nat.mul_comm _ _
  omega

/-- The added wires are at most `10 · 2^k 2^{⌈L/2⌉}`. -/
lemma extra_le : k + (2 ^ rL L + (2 ^ cL L + (2 ^ k + (2 ^ rL L * 2 ^ k + (2 ^ cL L * 2 + 1))))) ≤
    10 * (2 ^ k * 2 ^ rL L) := by
  have h1 : 2 ^ cL L ≤ 2 ^ rL L := Nat.pow_le_pow_right (by norm_num) (by simp only [rL, cL]; omega)
  have h3 : 1 ≤ 2 ^ rL L := Nat.one_le_two_pow
  have h4 : 2 ^ rL L ≤ 2 ^ k * 2 ^ rL L := Nat.le_mul_of_pos_left _ (by positivity)
  have h5 : 2 ^ k ≤ 2 ^ k * 2 ^ rL L := Nat.le_mul_of_pos_right _ (by positivity)
  have h6 : 2 ^ rL L * 2 ^ k = 2 ^ k * 2 ^ rL L := Nat.mul_comm _ _
  have h7 : k < 2 ^ k := Nat.lt_two_pow_self
  have h8 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h9 : 2 ^ k ≤ 2 ^ k * 2 ^ rL L := h5
  omega

/-- The temporaries other than the selector's are at most `10 · 2^k 2^{⌈L/2⌉}`. -/
lemma tmp_le : 2 + (2 ^ rL L + (2 ^ cL L + (2 ^ k + (2 ^ rL L * 2 ^ k + (2 ^ cL L * 2 + 1))))) ≤
    10 * (2 ^ k * 2 ^ rL L) := by
  have h1 : 2 ^ cL L ≤ 2 ^ rL L := Nat.pow_le_pow_right (by norm_num) (by simp only [rL, cL]; omega)
  have h3 : 1 ≤ 2 ^ rL L := Nat.one_le_two_pow
  have h4 : 2 ^ rL L ≤ 2 ^ k * 2 ^ rL L := Nat.le_mul_of_pos_left _ (by positivity)
  have h5 : 2 ^ k ≤ 2 ^ k * 2 ^ rL L := Nat.le_mul_of_pos_right _ (by positivity)
  have h6 : 2 ^ rL L * 2 ^ k = 2 ^ k * 2 ^ rL L := Nat.mul_comm _ _
  have h8 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

/-- `2^{⌈L/2⌉} ≤ 2 √(2^L)`. -/
lemma two_pow_rL_le (L : ℕ) : ((2 : ℝ) ^ rL L) ≤ 2 * Real.sqrt (2 ^ L) := by
  have h : ((2 : ℝ) ^ rL L) ^ 2 ≤ 4 * 2 ^ L := by
    rw [← pow_mul]
    have e : (2 : ℝ) ^ (rL L * 2) ≤ 2 ^ (L + 2) :=
      pow_le_pow_right₀ (by norm_num) (by simp only [rL]; omega)
    calc (2 : ℝ) ^ (rL L * 2) ≤ 2 ^ (L + 2) := e
      _ = 4 * 2 ^ L := by rw [pow_add]; ring
  have e2 : 2 * Real.sqrt (2 ^ L) = Real.sqrt (4 * 2 ^ L) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [e2, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 ^ rL L)]
  exact Real.sqrt_le_sqrt h

/-- `2^{⌈L/2⌉} 2^{⌊L/2⌋} = 2^L`. -/
lemma two_pow_rL_mul_cL (L : ℕ) : (2 : ℝ) ^ rL L * 2 ^ cL L = 2 ^ L := by
  rw [← pow_add, rL_add_cL]

/-- **The logarithm of the column words against the logarithm of the selection bound**:
`log₂ (2 + 2^q 2^L) ≤ 4^q log₂ (2 + 2 · 2^{⌊L/2⌋})` for `q ≥ 1`. -/
lemma logb_le_logb_cL {q : ℕ} (hq : 1 ≤ q) (L : ℕ) :
    Real.logb 2 (2 + 2 ^ q * 2 ^ L) ≤
      ((2 : ℝ) ^ q) ^ 2 * Real.logb 2 (2 + ((2 ^ cL L * 2 : ℕ) : ℝ)) := by
  have h1 := Level.logb_le_add q L hq
  have h2 : ((cL L : ℝ) + 1) ≤ Real.logb 2 (2 + ((2 ^ cL L * 2 : ℕ) : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have e : (2 : ℝ) ^ ((cL L : ℝ) + 1) = 2 ^ (cL L + 1) := by
      rw [← Real.rpow_natCast]; push_cast; ring_nf
    rw [e, pow_succ]
    push_cast
    linarith
  have h3 : (q : ℝ) + L + 1 ≤ ((q : ℝ) + 2) * ((cL L : ℝ) + 1) := by
    have hL : (L : ℝ) ≤ 2 * (cL L : ℝ) + 1 := by
      have : L ≤ 2 * cL L + 1 := by simp only [cL]; omega
      exact_mod_cast this
    have hc : (0 : ℝ) ≤ cL L := Nat.cast_nonneg _
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    nlinarith
  have h4 : (q : ℝ) + 2 ≤ ((2 : ℝ) ^ q) ^ 2 := by
    have : q + 2 ≤ (2 ^ q) ^ 2 := by
      have h5 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
      have h6 : 2 ≤ 2 ^ q := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
      nlinarith
    exact_mod_cast this
  have hc1 : (0 : ℝ) ≤ (cL L : ℝ) + 1 := by positivity
  calc Real.logb 2 (2 + 2 ^ q * 2 ^ L) ≤ (q : ℝ) + L + 1 := h1
    _ ≤ ((q : ℝ) + 2) * ((cL L : ℝ) + 1) := h3
    _ ≤ ((2 : ℝ) ^ q) ^ 2 * ((cL L : ℝ) + 1) := mul_le_mul_of_nonneg_right h4 hc1
    _ ≤ ((2 : ℝ) ^ q) ^ 2 * Real.logb 2 (2 + ((2 ^ cL L * 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

end Bin

/-! ### Proposition 3.1(ii) with the binary selection -/

namespace ProgScheme

variable (S : ProgScheme)

/-- The constant of the binary selection. -/
noncomputable def Cbin : ℝ := 2 * (S.C + 2000)

lemma Cbin_pos : 0 < S.Cbin := by unfold Cbin; have := S.C_pos; positivity

/-- **Coherent selection of any list of programs with a control register** (Proposition
3.1(ii), Eq. (41)). For at least 4095 data wires, `m ≥ 1` descriptions `xs` (repetitions allowed) and a mode table `μ` on
`k` control qubits, one elementary circuit on the control register, `⌈log₂ m⌉` label wires, the
data and the persistent work implements `binSel` of the actual unitaries on the clean embedding of
its temporaries: on arbitrary inputs on these wires every record applies the same nonnegative
scalar times the selected operation, which is the program of the label, its adjoint or the
identity according to the table, and the identity on padded labels. It is the mode lookup around
one selector of the scheme for the list padded by repetition to `2^{⌈log₂ m⌉}` labels. Its
Toffoli count on every record and its width are at most `C 2^k d √m`, and its operations,
together with its temporaries, at most `C 2^k d² m / log₂ (2 + d m)`, with `C = Cbin`.

The count here is that of the Toffoli instructions; `selectBin_cliffordT` gives the bounds for the
`T` count of the paper. -/
theorem selectBin (D : Type) [Fintype D] [DecidableEq D] (hD : 4095 ≤ Fintype.card D)
    {m : ℕ} (hm : 0 < m) (k : ℕ) (xs : Fin m → S.Desc D)
    (μ : Fin m → Bits (Fin k) → Bits (Fin 2)) :
    ∃ (t : ℕ) (cs : Circ ((Fin k ⊕ (Fin (Nat.clog 2 m) ⊕
        (D ⊕ Fin (S.work (Fintype.card D))))) ⊕ Fin t)),
      cs.Elem ∧
      Implements cs (cleanEmb (Fin k ⊕ (Fin (Nat.clog 2 m) ⊕
          (D ⊕ Fin (S.work (Fintype.card D))))) (Fin t))
        (binSel (fun j => S.unit (xs j)) μ) ∧
      (cs.tofCount : ℝ) ≤ S.Cbin * 2 ^ k * (2 ^ Fintype.card D * Real.sqrt m) ∧
      (Fintype.card ((Fin k ⊕ (Fin (Nat.clog 2 m) ⊕ (D ⊕ Fin (S.work (Fintype.card D))))) ⊕
          Fin t) : ℝ) ≤ S.Cbin * 2 ^ k * (2 ^ Fintype.card D * Real.sqrt m) ∧
      ((t + cs.opCount : ℕ) : ℝ) ≤ S.Cbin * 2 ^ k *
        (((2 : ℝ) ^ Fintype.card D) ^ 2 * m / Real.logb 2 (2 + 2 ^ Fintype.card D * m)) := by
  set L := Nat.clog 2 m with hL
  obtain ⟨t, cs, he, hi, htof, hwid, hops⟩ := S.select D hD L (padArr hm xs)
  set tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2) := modeTab μ with htab
  set e := Fintype.equivFin (Fin 2 ⊕ (Bin.LkT (Bin.rL L) (Bin.cL L) k ⊕ Fin t))
  set big := Bin.binCirc tab cs with hbig
  -- common quantities
  set d : ℝ := 2 ^ Fintype.card D with hd
  set M : ℝ := 2 ^ L with hMdef
  set sM : ℝ := Real.sqrt M with hsMdef
  set X : ℝ := 2 ^ k * sM with hXdef
  have hq1 : 1 ≤ Fintype.card D := by omega
  have hd1 : (1 : ℝ) ≤ d := one_le_pow₀ (by norm_num)
  have hM1 : (1 : ℝ) ≤ M := one_le_pow₀ (by norm_num)
  have hs1 : (1 : ℝ) ≤ sM := by rw [hsMdef, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
  have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hX1 : (1 : ℝ) ≤ X := by rw [hXdef]; nlinarith
  have hC := S.C_pos
  have hrow : (2 : ℝ) ^ Bin.rL L ≤ 2 * sM := Bin.two_pow_rL_le L
  have hcol : (2 : ℝ) ^ Bin.cL L ≤ 2 ^ Bin.rL L :=
    pow_le_pow_right₀ (by norm_num) (by simp only [Bin.rL, Bin.cL]; omega)
  have hkr : (2 : ℝ) ^ k * 2 ^ Bin.rL L ≤ 2 * X := by
    rw [hXdef]
    have := mul_le_mul_of_nonneg_left hrow (by positivity : (0 : ℝ) ≤ 2 ^ k)
    linarith
  have hdX : X ≤ 2 ^ k * (d * sM) := by
    rw [hXdef]
    have : sM ≤ d * sM := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  -- `√(2^L) ≤ 2 √m`
  have hsm : sM ≤ 2 * Real.sqrt m := by
    have h1 := sqrt_two_pow_clog_le hm
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h2 : Real.sqrt 2 * Real.sqrt m ≤ 2 * Real.sqrt m :=
      mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)
    exact h1.trans h2
  have hpass : ∀ c : ℝ, 0 ≤ c → c * 2 ^ k * (d * sM) ≤ 2 * c * 2 ^ k * (d * Real.sqrt m) := by
    intro c hc
    have h1 : d * sM ≤ d * (2 * Real.sqrt m) := mul_le_mul_of_nonneg_left hsm (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c * 2 ^ k)
    linarith
  have hCbin : ∀ c : ℝ, c ≤ 2000 → ∀ Y : ℝ, 0 ≤ Y → 2 * (c + S.C) * 2 ^ k * Y ≤
      S.Cbin * 2 ^ k * Y := by
    intro c hc Y hY
    unfold Cbin
    have h0 : 0 ≤ 2 ^ k * Y := by positivity
    have : 2 * (c + S.C) ≤ 2 * (S.C + 2000) := by linarith
    have := mul_le_mul_of_nonneg_right this h0
    linarith
  refine ⟨Fintype.card (Fin 2 ⊕ (Bin.LkT (Bin.rL L) (Bin.cL L) k ⊕ Fin t)),
    big.map (Sum.map id e), ?_, ?_, ?_, ?_, ?_⟩
  · exact (Bin.elem_binCirc tab he).map
      (Sum.map_injective.2 ⟨Function.injective_id, e.injective⟩)
  · have h := implements_renumT e (Bin.implements_binCirc tab _ hi)
    rw [binSel_eq_ctlSel _ μ (fun y => S.unit (padArr hm xs y))]
    · exact h
    · intro y h
      simp only [padArr, dif_pos h]
  · -- Toffoli count
    obtain ⟨T0, hT0⟩ : ∃ T0 : ℕ, T0 = ((Bin.lkGates tab : List (Gate (Bin.BW k L
        (D ⊕ Fin (S.work (Fintype.card D))) t))).map Gate.tof).sum := ⟨_, rfl⟩
    have hT : big.tofCount = 2 * T0 + cs.tofCount := by
      rw [hbig, Bin.binCirc, Circ.tofCount_seq, Circ.tofCount_seq, Circ.tofCount_map,
        Circ.tofCount_ofList, ← hT0]
      ring
    have hlk : (T0 : ℝ) ≤ 10 * ((2 : ℝ) ^ k * 2 ^ Bin.rL L) := by
      have := Bin.tof_lkGates_le (R := D ⊕ Fin (S.work (Fintype.card D))) (t := t) tab
      rw [← hT0] at this
      exact_mod_cast this
    rw [Circ.tofCount_map, hT, Nat.cast_add, Nat.cast_mul, Nat.cast_two]
    -- `2 · 10 · 2^k 2^{⌈L/2⌉} ≤ 40 · 2^k d √(2^L)`
    have h1 : 2 * (10 * ((2 : ℝ) ^ k * 2 ^ Bin.rL L)) ≤ 40 * 2 ^ k * (d * sM) := by
      have := mul_le_mul_of_nonneg_left hdX (by norm_num : (0 : ℝ) ≤ 40)
      linarith
    have h2 : S.C * (d * sM) ≤ S.C * 2 ^ k * (d * sM) := by
      have h0 : 0 ≤ S.C * (d * sM) := by positivity
      have := le_mul_of_one_le_left h0 hk1
      linarith
    have h3 := hpass (40 + S.C) (by positivity)
    have h4 := hCbin 40 (by norm_num) (d * Real.sqrt m) (by positivity)
    have htof' : (cs.tofCount : ℝ) ≤ S.C * (d * sM) := htof
    calc 2 * (T0 : ℝ) + cs.tofCount
        ≤ 2 * (10 * ((2 : ℝ) ^ k * 2 ^ Bin.rL L)) + S.C * (d * sM) := by linarith
      _ ≤ (40 + S.C) * 2 ^ k * (d * sM) := by linarith
      _ ≤ 2 * (40 + S.C) * 2 ^ k * (d * Real.sqrt m) := h3
      _ ≤ S.Cbin * 2 ^ k * (d * Real.sqrt m) := h4
  · -- width
    have hcard : Fintype.card ((Fin k ⊕ (Fin L ⊕ (D ⊕ Fin (S.work (Fintype.card D))))) ⊕
        Fin (Fintype.card (Fin 2 ⊕ (Bin.LkT (Bin.rL L) (Bin.cL L) k ⊕ Fin t)))) =
        Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (S.work (Fintype.card D))))) ⊕ Fin t) +
          (k + (2 ^ Bin.rL L + (2 ^ Bin.cL L + (2 ^ k + (2 ^ Bin.rL L * 2 ^ k +
            (2 ^ Bin.cL L * 2 + 1)))))) := by
      rw [Fintype.card_sum, Fintype.card_fin, ← Fintype.card_sum]
      exact Bin.card_BW
    rw [hcard]
    have he := (Nat.cast_le (α := ℝ)).2 (Bin.extra_le (k := k) (L := L))
    push_cast at he ⊢
    have h1 : 10 * ((2 : ℝ) ^ k * 2 ^ Bin.rL L) ≤ 20 * 2 ^ k * (d * sM) := by
      have := mul_le_mul_of_nonneg_left hdX (by norm_num : (0 : ℝ) ≤ 20)
      linarith
    have h2 : S.C * (d * sM) ≤ S.C * 2 ^ k * (d * sM) := by
      have h0 : 0 ≤ S.C * (d * sM) := by positivity
      have := le_mul_of_one_le_left h0 hk1
      linarith
    have h3 := hpass (20 + S.C) (by positivity)
    have h4 := hCbin 20 (by norm_num) (d * Real.sqrt m) (by positivity)
    have hw' : (Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (S.work (Fintype.card D))))) ⊕ Fin t) :
        ℝ) ≤ S.C * (d * sM) := hwid
    calc (Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (S.work (Fintype.card D))))) ⊕ Fin t) : ℝ) +
          ((k : ℝ) + (2 ^ Bin.rL L + (2 ^ Bin.cL L + (2 ^ k + (2 ^ Bin.rL L * 2 ^ k +
            (2 ^ Bin.cL L * 2 + 1))))))
        ≤ S.C * (d * sM) + 10 * ((2 : ℝ) ^ k * 2 ^ Bin.rL L) := by linarith
      _ ≤ (20 + S.C) * 2 ^ k * (d * sM) := by linarith
      _ ≤ 2 * (20 + S.C) * 2 ^ k * (d * Real.sqrt m) := h3
      _ ≤ S.Cbin * 2 ^ k * (d * Real.sqrt m) := h4
  · -- operations and temporaries
    set B : ℝ := d ^ 2 * M / Real.logb 2 (2 + d * M) with hB
    have hlogpos : 0 < Real.logb 2 (2 + d * M) := Real.logb_pos (by norm_num) (by nlinarith)
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have hsB : sM ≤ 8 * B := by
      have h := Upper.sqrt_le_div_logb hd1 hM1
      have : sM ≤ d * sM := by nlinarith
      rw [hB]
      linarith
    set lb : ℝ := Real.logb 2 (2 + ((2 ^ Bin.cL L * 2 : ℕ) : ℝ)) with hlb
    have hlb0 : 0 < lb := Real.logb_pos (by norm_num)
      (by have : (0 : ℝ) ≤ ((2 ^ Bin.cL L * 2 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    have hMB : M / lb ≤ B := by
      have h := Bin.logb_le_logb_cL hq1 L
      rw [hB, div_le_div_iff₀ hlb0 hlogpos]
      have h0 : 0 ≤ M := by positivity
      have := mul_le_mul_of_nonneg_left h h0
      linarith
    have hO : big.opCount = 2 * (Bin.lkGates tab : List (Gate (Bin.BW k L
        (D ⊕ Fin (S.work (Fintype.card D))) t))).length +
        cs.opCount := by
      rw [hbig, Bin.binCirc, Circ.opCount_seq, Circ.opCount_seq, Circ.opCount_map,
        Circ.opCount_ofList]
      ring
    have hlen := Bin.length_lkGates_le (R := D ⊕ Fin (S.work (Fintype.card D))) (t := t) tab
    have hab : ((2 ^ Bin.rL L * 2 ^ k : ℕ) : ℝ) * ((2 ^ Bin.cL L * 2 : ℕ) : ℝ) =
        2 * 2 ^ k * M := by
      push_cast
      rw [hMdef, ← Bin.two_pow_rL_mul_cL L]
      ring
    have hb : ((2 ^ Bin.cL L * 2 : ℕ) : ℝ) ≤ 4 * sM := by
      push_cast
      linarith
    rw [hab] at hlen
    have hlen' : ((Bin.lkGates tab : List (Gate (Bin.BW k L
        (D ⊕ Fin (S.work (Fintype.card D))) t))).length : ℝ) ≤
        28 * X + 36 * 2 ^ k * (M / lb) + 76 * sM := by
      have e : 2 * 2 ^ k * M / lb = 2 * 2 ^ k * (M / lb) := by ring
      rw [e] at hlen
      linarith
    have htm := (Nat.cast_le (α := ℝ)).2 (Bin.tmp_le (k := k) (L := L))
    rw [Circ.opCount_map, hO, Bin.card_tmp]
    push_cast at htm ⊢
    have hops' : (t : ℝ) + cs.opCount ≤ S.C * B := by
      have := hops
      push_cast at this
      exact this
    -- each term against `2^k B`
    have hXB : X ≤ 2 ^ k * (8 * B) := mul_le_mul_of_nonneg_left hsB (by positivity)
    have hsB' : sM ≤ 2 ^ k * (8 * B) :=
      hsB.trans (le_mul_of_one_le_left (by positivity) hk1)
    have hMk : 2 ^ k * (M / lb) ≤ 2 ^ k * B := mul_le_mul_of_nonneg_left hMB (by positivity)
    have hCk : S.C * B ≤ S.C * 2 ^ k * B := by
      have h0 : 0 ≤ S.C * B := by positivity
      have := le_mul_of_one_le_left h0 hk1
      linarith
    have htot : (t : ℝ) + (2 + (2 ^ Bin.rL L + (2 ^ Bin.cL L + (2 ^ k + (2 ^ Bin.rL L * 2 ^ k +
        (2 ^ Bin.cL L * 2 + 1)))))) +
        (2 * ((Bin.lkGates tab : List (Gate (Bin.BW k L
          (D ⊕ Fin (S.work (Fintype.card D))) t))).length : ℝ) + cs.opCount) ≤
        (1896 + S.C) * 2 ^ k * B := by
      have hkr' : 10 * ((2 : ℝ) ^ k * 2 ^ Bin.rL L) ≤ 20 * X := by linarith
      linarith
    -- from `2^L` labels to `m`
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmL : (m : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast le_two_pow_clog m
    have hLm : M ≤ 2 * m := by
      have := two_pow_clog_lt hm
      have h : ((2 ^ Nat.clog 2 m : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast this.le
      push_cast at h
      rw [hMdef]
      exact h
    have hdm0 : 0 ≤ d * (m : ℝ) := by positivity
    have hlogm : 0 < Real.logb 2 (2 + d * m) := Real.logb_pos (by norm_num) (by linarith)
    have hdmM : d * (m : ℝ) ≤ d * M := mul_le_mul_of_nonneg_left hmL (by positivity)
    have hlogle : Real.logb 2 (2 + d * m) ≤ Real.logb 2 (2 + d * M) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    have hBm : B ≤ 2 * (d ^ 2 * m / Real.logb 2 (2 + d * m)) := by
      rw [hB]
      calc d ^ 2 * M / Real.logb 2 (2 + d * M) ≤ d ^ 2 * (2 * m) / Real.logb 2 (2 + d * m) := by
            gcongr
        _ = 2 * (d ^ 2 * m / Real.logb 2 (2 + d * m)) := by ring
    have h3 : (1896 + S.C) * 2 ^ k * B ≤
        2 * (1896 + S.C) * 2 ^ k * (d ^ 2 * m / Real.logb 2 (2 + d * m)) := by
      have := mul_le_mul_of_nonneg_left hBm (by positivity : 0 ≤ (1896 + S.C) * 2 ^ k)
      linarith
    have h4 := hCbin 1896 (by norm_num) (d ^ 2 * m / Real.logb 2 (2 + d * m)) (by positivity)
    linarith

end ProgScheme

/-! ### The statement -/

/-- **Proposition 3.1 with the binary selection of Eq. (41).** There are a constant `C`, a
persistent work size `work q ≤ C 2^q` for `q` data qubits, and a program `prog D A` (a unitary
on the data wires `D` and the work) for every target, such that for `d = 2^{|D|} ≥ 2^{4095}`:

* every target with `‖A‖ ≤ c = 2^{−10}` has actual clean block within `c/4` (Eq. (42));
* for every list of `m ≥ 1` targets of norm at most `c` (repetitions allowed) and every mode table
  `μ` on a control register of `k` qubits, one elementary circuit on the control register,
  `⌈log₂ m⌉` label wires, the data and the persistent work implements the binary selection
  `binSel` of their programs (Eq. (41)) on the clean embedding of its temporaries, i.e. with
  the record property of Eq. (39) on arbitrary inputs on these wires; on every record it has at
  most `C 2^k d √m` Toffoli gates and at most `C 2^k d √m` qubits, and at most
  `C 2^k d² m / log₂ (2 + d m)` operations, counting the preparation of its temporaries
  (Eqs. (43)–(44)). -/
def BinSelectStatement : Prop :=
  ∃ (C : ℝ) (work : ℕ → ℕ)
    (prog : ∀ (D : Type) [Fintype D] [DecidableEq D],
      Matrix (Bits D) (Bits D) ℂ → Op (D ⊕ Fin (work (Fintype.card D)))),
    0 < C ∧
    (∀ q, (work q : ℝ) ≤ C * 2 ^ q) ∧
    (∀ (D : Type) [Fintype D] [DecidableEq D] (A : Matrix (Bits D) (Bits D) ℂ),
      prog D A ∈ Matrix.unitaryGroup (Bits (D ⊕ Fin (work (Fintype.card D)))) ℂ) ∧
    (∀ (D : Type) [Fintype D] [DecidableEq D], 4095 ≤ Fintype.card D →
      ∀ A : Matrix (Bits D) (Bits D) ℂ, ‖A‖ ≤ (2⁻¹ : ℝ) ^ 10 →
        ‖(cleanEmb D (Fin (work (Fintype.card D))))ᴴ * prog D A *
            cleanEmb D (Fin (work (Fintype.card D))) - A‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4) ∧
    (∀ (D : Type) [Fintype D] [DecidableEq D], 4095 ≤ Fintype.card D →
      ∀ (k m : ℕ), 0 < m → ∀ (tgt : Fin m → Matrix (Bits D) (Bits D) ℂ),
        (∀ j, ‖tgt j‖ ≤ (2⁻¹ : ℝ) ^ 10) → ∀ μ : Fin m → Bits (Fin k) → Bits (Fin 2),
        ∃ (t : ℕ) (cs : Circ ((Fin k ⊕ (Fin (Nat.clog 2 m) ⊕
            (D ⊕ Fin (work (Fintype.card D))))) ⊕ Fin t)),
          cs.Elem ∧
          Implements cs
            (cleanEmb (Fin k ⊕ (Fin (Nat.clog 2 m) ⊕ (D ⊕ Fin (work (Fintype.card D))))) (Fin t))
            (binSel (fun j => prog D (tgt j)) μ) ∧
          (cs.tofCount : ℝ) ≤ C * 2 ^ k * (2 ^ Fintype.card D * Real.sqrt m) ∧
          (Fintype.card ((Fin k ⊕ (Fin (Nat.clog 2 m) ⊕ (D ⊕ Fin (work (Fintype.card D))))) ⊕
              Fin t) : ℝ) ≤ C * 2 ^ k * (2 ^ Fintype.card D * Real.sqrt m) ∧
          ((t + cs.opCount : ℕ) : ℝ) ≤ C * 2 ^ k *
            (((2 : ℝ) ^ Fintype.card D) ^ 2 * m / Real.logb 2 (2 + 2 ^ Fintype.card D * m)))

/-- **Proposition 3.1 gives the binary selection**: the coherent selections of
`FixedAccuracyStatement` with the mode lookup give `BinSelectStatement` for the same programs
(`ProgScheme.selectBin`, with the targets of norm at most `c` as descriptions). -/
theorem binSelect_of_fixedAccuracy (h : FixedAccuracyStatement) : BinSelectStatement := by
  obtain ⟨C, work, prog, hC, hwork, hunit, hclose, hsel⟩ := h
  let S : ProgScheme := {
    C := max C 1
    one_le_C := le_max_right _ _
    work := work
    work_le := fun q => (hwork q).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity))
    Desc := fun D _ _ => {A : Op D // ‖A‖ ≤ cRad}
    unit := fun {D} _ _ x => prog D x.1
    unit_mem := fun {D} _ _ x => hunit D x.1
    exists_desc := fun D _ _ hD A hA => ⟨⟨A, hA⟩, hclose D hD A hA⟩
    select := fun D _ _ hD L xs => by
      obtain ⟨t, cs, he, hi, h1, h2, h3⟩ := hsel D hD L (fun y => (xs y).1) (fun y => (xs y).2)
      refine ⟨t, cs, he, hi, h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · apply mul_le_mul_of_nonneg_right (le_max_left _ _)
        apply div_nonneg (by positivity)
        apply Real.logb_nonneg (by norm_num)
        have : (0 : ℝ) ≤ 2 ^ Fintype.card D * 2 ^ L := by positivity
        linarith }
  have hCS : C ≤ S.Cbin := by
    show C ≤ 2 * (max C 1 + 2000)
    have := le_max_left C 1
    have : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
    linarith
  refine ⟨S.Cbin, work, prog, S.Cbin_pos, fun q => (hwork q).trans
    (mul_le_mul_of_nonneg_right hCS (by positivity)), hunit, hclose, ?_⟩
  intro D _ _ hD k m hm tgt htgt μ
  exact S.selectBin D hD hm k (fun j => ⟨tgt j, htgt j⟩) μ

/-! ### Records and regression cases -/

section Records

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- **Common record scalars on every sector** (Eq. (39) for Eq. (41)). If a circuit implements
the binary selection, every measurement record acts on the sector of every setting `a` and every
label `y` as the same scalar `γ_h ≥ 0` times `binOp W μ a y`: the program of the label, its
adjoint or the identity according to the table, and the identity on a padded label. -/
theorem records_binSel {ι : Type*} [Fintype ι] [DecidableEq ι] {m L k : ℕ}
    {W : Fin m → Op R} {μ : Fin m → Bits (Fin k) → Bits (Fin 2)} {c : Circ ι}
    {E : Matrix (Bits ι) (Bits (Fin k ⊕ (Fin L ⊕ R))) ℂ} (h : Implements c E (binSel W μ)) :
    ∃ γ : List ℝ, (∀ g ∈ γ, 0 ≤ g) ∧ (γ.map (· ^ 2)).sum = 1 ∧
      List.Forall₂ (fun (Rr : Op ι) (g : ℝ) => ∀ (a : Bits (Fin k)) (y : Bits (Fin L)),
        Rr * E * ctlSec (R := R) a y =
          (g : ℂ) • (E * ctlSec (R := R) a y * binOp W μ a y)) c.recs γ := by
  obtain ⟨γ, h0, h1, h2⟩ := h
  refine ⟨γ, h0, h1, h2.imp ?_⟩
  intro Rr g hR a y
  rw [hR, Matrix.smul_mul, Matrix.mul_assoc, binSel_mul_ctlSec, ← Matrix.mul_assoc]

/-- On a label below `m`, the operation is the program in the tabulated mode. -/
lemma binOp_of_lt {m L k : ℕ} (W : Fin m → Op R) (μ : Fin m → Bits (Fin k) → Bits (Fin 2))
    (a : Bits (Fin k)) {j : ℕ} (hj : j < m) (hL : j < 2 ^ L) :
    binOp W μ a (binEnc L j) = modeOp (W ⟨j, hj⟩) (μ ⟨j, hj⟩ a) := by
  have hv : bitsVal (binEnc L j) = j := bitsVal_binEnc hL
  have hj' : bitsVal (binEnc L j) < m := by rw [hv]; exact hj
  have hx : (⟨bitsVal (binEnc L j), hj'⟩ : Fin m) = ⟨j, hj⟩ := Fin.ext hv
  unfold binOp
  rw [dif_pos hj', hx]

/-- On a padded label, the operation is the identity. -/
lemma binOp_of_ge {m L k : ℕ} (W : Fin m → Op R) (μ : Fin m → Bits (Fin k) → Bits (Fin 2))
    (a : Bits (Fin k)) {j : ℕ} (hj : m ≤ j) (hL : j < 2 ^ L) :
    binOp W μ a (binEnc L j) = 1 := by
  have hv : bitsVal (binEnc L j) = j := bitsVal_binEnc hL
  unfold binOp
  rw [dif_neg (by omega)]

variable (W₀ W₁ : Op R)

/-- The mode table of the case `m = 1` (no label wires, one control qubit): forward on setting
`0`, adjoint on setting `1`. -/
def tab1 : Fin 1 → Bits (Fin 1) → Bits (Fin 2) := fun _ a => if a 0 then adjMode else fwdMode

example : binOp (L := 0) (fun _ : Fin 1 => W₀) tab1 (fun _ => false) (binEnc 0 0) = W₀ := by
  rw [binOp_of_lt _ _ _ (by norm_num : 0 < 1) (by norm_num)]
  simp [tab1]

example : binOp (L := 0) (fun _ : Fin 1 => W₀) tab1 (fun _ => true) (binEnc 0 0) = W₀ᴴ := by
  rw [binOp_of_lt _ _ _ (by norm_num : 0 < 1) (by norm_num)]
  simp [tab1]

/-- `m = 3` with a repeated program (`W₀, W₁, W₀`), a mixture of forward and adjoint choices
and an unused setting (`a = 1` on label `1`): two label wires, the padded label `3` is the
identity. -/
def tab3 : Fin 3 → Bits (Fin 1) → Bits (Fin 2) := fun j a =>
  if (j : ℕ) = 0 then fwdMode else if (j : ℕ) = 1 then (if a 0 then offMode else adjMode)
  else adjMode

example : binOp (L := 2) ![W₀, W₁, W₀] tab3 (fun _ => false) (binEnc 2 0) = W₀ := by
  rw [binOp_of_lt _ _ _ (by norm_num : 0 < 3) (by norm_num)]
  simp [tab3]

example : binOp (L := 2) ![W₀, W₁, W₀] tab3 (fun _ => false) (binEnc 2 1) = W₁ᴴ := by
  rw [binOp_of_lt _ _ _ (by norm_num : 1 < 3) (by norm_num)]
  simp [tab3]

example : binOp (L := 2) ![W₀, W₁, W₀] tab3 (fun _ => true) (binEnc 2 1) = 1 := by
  rw [binOp_of_lt _ _ _ (by norm_num : 1 < 3) (by norm_num)]
  simp [tab3]

example : binOp (L := 2) ![W₀, W₁, W₀] tab3 (fun _ => true) (binEnc 2 2) = W₀ᴴ := by
  rw [binOp_of_lt _ _ _ (by norm_num : 2 < 3) (by norm_num)]
  simp [tab3]

example (a : Bits (Fin 1)) : binOp (L := 2) ![W₀, W₁, W₀] tab3 a (binEnc 2 3) = 1 :=
  binOp_of_ge _ _ _ (by norm_num) (by norm_num)

end Records

/-- **The scheme theorem on the regression cases**: for `m = 3` descriptions with a repeated entry
and the table `tab3`, the records of the circuit of `ProgScheme.selectBin` act on the padded
label `3` as a nonnegative scalar times the identity, for both settings. -/
example (S : ProgScheme) (D : Type) [Fintype D] [DecidableEq D] (hD : 4095 ≤ Fintype.card D)
    (x₀ x₁ : S.Desc D) : ∃ (t : ℕ) (cs : Circ ((Fin 1 ⊕ (Fin (Nat.clog 2 3) ⊕
        (D ⊕ Fin (S.work (Fintype.card D))))) ⊕ Fin t)), cs.Elem ∧
      ∃ γ : List ℝ, (∀ g ∈ γ, 0 ≤ g) ∧ (γ.map (· ^ 2)).sum = 1 ∧
        List.Forall₂ (fun (Rr : Op _) (g : ℝ) => ∀ a : Bits (Fin 1),
          Rr * cleanEmb _ (Fin t) * ctlSec a (binEnc (Nat.clog 2 3) 3) =
            (g : ℂ) • (cleanEmb _ (Fin t) * ctlSec a (binEnc (Nat.clog 2 3) 3))) cs.recs γ := by
  obtain ⟨t, cs, he, hi, -⟩ := S.selectBin D hD (m := 3) (by norm_num) 1
    ![x₀, x₁, x₀] tab3
  obtain ⟨γ, h0, h1, h2⟩ := records_binSel hi
  have hL : Nat.clog 2 3 = 2 := by decide
  refine ⟨t, cs, he, γ, h0, h1, h2.imp fun Rr g h a => ?_⟩
  rw [h a, binOp_of_ge _ _ _ (le_refl 3) (by rw [hL]; norm_num), Matrix.mul_one]

end Precision

end Graded
