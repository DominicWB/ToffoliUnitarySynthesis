import GradedSynthesis.Level.RtSel
import GradedSynthesis.Level.Mode
import GradedSynthesis.Round.FinCore

/-!
# The root of the recursion in the form of `Round.SelectWith` (Section 7.5)

For the layout at `l = |D|` (`|D| ≥ 4095`) and the finite core `Round.finCore F hS`, the selection
field `Round.SelectWith` asks, for every label width `L` and every family `xs` of finite
descriptions, for one elementary circuit on the wires
`(Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (concWork |D|)))) ⊕ Fin t` implementing the coherent selection with
modes of the programs `finUnit F (xs y) = liftOp (eIface D hl) (decU hl (kk + 1) (xs y))`, with
counted Toffolis, wires and operations (Eqs. (43)–(44)).

The external label of `L` bits is split into the row (the first `L_r = L − ⌊L/2⌋` bits) and the
column (the last `L_c = ⌊L/2⌋` bits); the root call at the height `kk |D| + 1` then gives the
selection (`RtSel.rootSel_spec`), relabelled to the interface's wires.

* `ovT`, `ovW`, `ovO`: **the additive overheads of the root** (Toffolis: the decoders and their
  inverses and the root preparation of Eq. (220); wires: the root registers; operations: the
  indicator circuit twice and the root preparation, with the bound (228) of its linear map).
* `select_of_root`: one root call gives the selection for one family, with exact overheads.
* `selectBounds_of_root`: root calls with bounds `T`, `W`, `O` on their Toffolis, wires and
  wires plus operations give selections with Toffolis `≤ T + ovT`, wires `≤ W + ovW` and
  temporaries plus operations `≤ 3 (O + ovO)` (legalisation triples the operations).
* `selectWith_of_root`, `fixedAccuracy_of_root`: if these bounds are within `C_sel` times the
  bounds of Eqs. (43)–(44), the selection field `SelectWith (finCore F hS) C_sel` holds, and with
  `AbsSupply` Proposition 3.1 follows.
* `select_of_levelOK`: the invariant of the recursion at the root height gives the selection
  (without counts).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Level

namespace RtSel

open Prog Round Colour Depth

/-! ### Relabelling -/

/-- Relabelling the persistent wires of an implementation relabels its logical operator. -/
lemma implements_mapP {Pw Pw' T : Type} [Fintype Pw] [DecidableEq Pw] [Fintype Pw']
    [DecidableEq Pw'] [Fintype T] [DecidableEq T] (e : Pw ≃ Pw') {c : Circ (Pw ⊕ T)} {V : Op Pw}
    (hc : Implements c (cleanEmb Pw T) V) :
    Implements (c.map (Sum.map e id)) (cleanEmb Pw' T) (liftOp e V) := by
  have hw : WireCompat (Sum.map e id : Pw ⊕ T → Pw' ⊕ T) Sum.inl Sum.inl e :=
    { inj_f := Sum.map_injective.2 ⟨e.injective, Function.injective_id⟩
      inj_i₁ := Sum.inl_injective
      inj_i₂ := Sum.inl_injective
      inj_h := e.injective
      comm := fun _ => rfl
      temp := by
        intro a ha
        rcases a with p | i
        · exact absurd ⟨p, rfl⟩ ha
        · rintro ⟨q, hq⟩; cases hq }
  rw [cleanEmb_eq] at hc ⊢
  exact hc.map hw

/-- **The coherent selection with modes under relabelling** of the label wires and of the target
wires: the relabelled selection selects the relabelled programs of the relabelled labels. -/
lemma liftOp_modeSelect {L₁ L₂ : ℕ} {R₁ R₂ : Type} [Fintype R₁] [DecidableEq R₁] [Fintype R₂]
    [DecidableEq R₂] (e₁ : Fin L₁ ≃ Fin L₂) (e₂ : R₁ ≃ R₂) (W : Bits (Fin L₁) → Op R₁) :
    liftOp (Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr e₁ e₂)) (modeSelect W) =
      modeSelect fun y => liftOp e₂ (W (y ∘ e₁)) := by
  rw [modeSelect_eq_blk, modeSelect_eq_blk, liftOp_blk (Equiv.injective _)]
  simp_rw [modeOp_liftOp e₂.injective]
  rw [blk_liftOp (Sum.inr_injective.comp Sum.inr_injective) e₂.injective]
  rfl

/-! ### The label split and the interface's wires -/

/-- The label split of the root: `L = (L − ⌊L/2⌋) + ⌊L/2⌋`, the row part first. -/
lemma splitL (L : ℕ) : L - L / 2 + L / 2 = L := Nat.sub_add_cancel (Nat.div_le_self L 2)

/-- A family indexed by `L` label bits as a family indexed by the row part (`L − ⌊L/2⌋` bits)
followed by the column part (`⌊L/2⌋` bits). -/
def labRt {α : Type} (L : ℕ) (xs : Bits (Fin L) → α) : Bits (Fin (L - L / 2 + L / 2)) → α :=
  fun y => xs (y ∘ (finCongr (splitL L)).symm)

lemma labRt_comp {α : Type} (L : ℕ) (xs : Bits (Fin L) → α) (y : Bits (Fin L)) :
    labRt L xs (y ∘ finCongr (splitL L)) = xs y := by
  unfold labRt
  congr 1

/-- **The persistent wires of the root as the interface's wires**: the mode wires, the label
(row part, then column part), and the persistent wires of the program at the root height
relabelled by `eIface`. -/
noncomputable def ePW (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)
    (L : ℕ) : PW (Fintype.card D) (kk (Fintype.card D) + 1) (L - L / 2 + L / 2) ≃
      Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (finCongr (splitL L)) (eIface D hl))

/-! ### The overheads of the root -/

/-- **The Toffolis added at the root**: the two decoders and their inverses
(`2 (2^{L_r} − 1 + 2^{L_c} − 1)`) and the root preparation of Eq. (220)
(`2 (2^{L_r} w + 2^{L_c} w)`). -/
def ovT (Lr Lc w : ℕ) : ℕ := 2 * ((2 ^ Lr - 1) + (2 ^ Lc - 1)) + 2 * (2 ^ Lr * w + 2 ^ Lc * w)

/-- **The wires added at the root**: the row and column copies of the root preparation and its
auxiliary wire. -/
def ovW (Lr Lc w : ℕ) : ℕ := 2 ^ Lr * w + 2 ^ Lc * w + 1

/-- **The operations added at the root**, before legalisation: the root registers (temporaries),
the indicator circuit twice (`2^{L_r + 1} − 1 + 2^{L_c + 1} − 1 + 2^{L_r}` gates each time) and the
root preparation: `2w` Hadamards, the copies twice, `2 · 2^{L_c} w` Hadamards and the linear map
with `a = 2^{L_r} w` inputs and `b = 2^{L_c} w` outputs, at most `9 (a b / log₂ (2 + b) + b)`
gates (Eq. (228)). -/
noncomputable def ovO (Lr Lc w : ℕ) : ℝ :=
  (ovW Lr Lc w : ℝ) + 2 * (((2 ^ (Lr + 1) - 1) + (2 ^ (Lc + 1) - 1) + 2 ^ Lr : ℕ) : ℝ) +
    ((w + w + 2 * (2 ^ Lr * w + 2 ^ Lc * w) + 2 * (2 ^ Lc * w) : ℕ) : ℝ) +
      9 * (((2 ^ Lr * w : ℕ) : ℝ) * ((2 ^ Lc * w : ℕ) : ℝ) /
        Real.logb 2 (2 + ((2 ^ Lc * w : ℕ) : ℝ)) + ((2 ^ Lc * w : ℕ) : ℝ))

/-! ### One root call gives one selection -/

variable (F : ∀ l, SeedFamily l) (hS : ∀ l (hl : 4095 ≤ l), AbsSupply (F l) hl)

/-- **The selection of Proposition 3.1 from one root call** (Section 7.5). For `|D| ≥ 4095`, a
label width `L` and finite descriptions `xs y`, let `c` be a call at the root height `kk |D| + 1`
without `T` gates whose records (weights `γ`) apply the program `xs y` selected by its outer
label `y` = (row, column) = (first `L − ⌊L/2⌋`, last `⌊L/2⌋` bits of the label). Then one
elementary circuit on the wires of `SelectWith` implements the coherent selection with modes of
the programs `finUnit F (xs y)`, with Toffolis `≤ c.tofCount + ovT`, wires
`= |wires of c| + ovW` and temporaries plus operations `≤ 3 (|wires of c| + c.opCount + ovO)`,
for the root width `w = wid (kk |D| + 1)`. -/
theorem select_of_root (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)
    (L : ℕ) (xs : Bits (Fin L) → (finCore F hS).Desc D) (P : Plan (Fintype.card D)) {Sc : Type}
    [Fintype Sc] [DecidableEq Sc]
    (c : Circ (P.CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0 Sc)) {γ : List ℝ}
    (hcT : c.NoT) (hγ : Weights γ 1)
    (hc : P.CallRec hl (rootDesc P (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) (labRt L xs))
      c γ) :
    ∃ (t : ℕ)
      (cs : Circ ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin ((finCore F hS).work (Fintype.card D))))) ⊕ Fin t)),
      cs.Elem ∧
      Implements cs
        (cleanEmb (Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin ((finCore F hS).work (Fintype.card D))))) (Fin t))
        (modeSelect fun y => (finCore F hS).unit (xs y)) ∧
      cs.tofCount ≤ c.tofCount + ovT (L - L / 2) (L / 2) (P.wid (kk (Fintype.card D) + 1)) ∧
      Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin ((finCore F hS).work (Fintype.card D))))) ⊕
          Fin t) =
        Fintype.card (P.CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0 Sc) +
          ovW (L - L / 2) (L / 2) (P.wid (kk (Fintype.card D) + 1)) ∧
      ((t + cs.opCount : ℕ) : ℝ) ≤
        3 * (((Fintype.card (P.CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0 Sc) +
          c.opCount : ℕ) : ℝ) + ovO (L - L / 2) (L / 2) (P.wid (kk (Fintype.card D) + 1))) := by
  obtain ⟨hE, himp, hT, hO, hW⟩ := rootSel_spec P hl (kk (Fintype.card D) + 1) (L - L / 2)
    (L / 2) Sc rfl (labRt L xs) c hcT hγ hc
  refine ⟨Fintype.card (TW P (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) Sc),
    (rootSel P hl (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) Sc
      (rootDesc P (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) (labRt L xs)) c).map
      (Sum.map (ePW D hl L) id), ?_, ?_, ?_, ?_, ?_⟩
  · exact hE.map (Sum.map_injective.2 ⟨(ePW D hl L).injective, Function.injective_id⟩)
  · have h1 := implements_mapP (ePW D hl L) himp
    rw [ePW, liftOp_modeSelect] at h1
    have hfam : (fun y => (finCore F hS).unit (xs y)) = fun y =>
        liftOp (eIface D hl) (decU hl (kk (Fintype.card D) + 1) (labRt L xs
          (y ∘ finCongr (splitL L)))) := by
      funext y
      rw [labRt_comp]
      show finUnit F (xs y) = _
      unfold finUnit
      rw [dif_pos hl]
    rw [hfam]
    exact h1
  · rw [Circ.tofCount_map, ovT, ← Nat.add_assoc]
    exact hT
  · exact (Fintype.card_congr (Equiv.sumCongr (ePW D hl L) (Equiv.refl _))).symm.trans hW
  · -- the temporaries are the wires of the root call and the root registers, less the
    -- persistent wires
    rw [Circ.opCount_map]
    have hO' := (Nat.cast_le (α := ℝ)).2 hO
    have hp := opCount_prep_le P hl (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) Sc
      (rootDesc P (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) (labRt L xs))
    have hW' : Fintype.card (TW P (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) Sc) ≤
        Fintype.card (P.CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0 Sc) +
          ovW (L - L / 2) (L / 2) (P.wid (kk (Fintype.card D) + 1)) := by
      rw [Fintype.card_sum, Fintype.card_fin] at hW
      unfold ovW
      omega
    have hW'' := (Nat.cast_le (α := ℝ)).2 hW'
    unfold ovO
    push_cast at hO' hW'' hp ⊢
    have h0 : (0 : ℝ) ≤ (Fintype.card (P.CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0 Sc)
      : ℝ) + (ovW (L - L / 2) (L / 2) (P.wid (kk (Fintype.card D) + 1)) : ℝ) := by positivity
    linarith

/-! ### Root calls with bounds give the selection field -/

/-- **Root calls with explicit bounds give selections with explicit bounds.** Let `P l` be plans
and `T W O : ℕ → ℕ → ℝ` bounds such that for every `D` with `|D| ≥ 4095`, every label width `L`
and every family `xs`, some root call at height `kk |D| + 1` (row part `L − ⌊L/2⌋`, column part
`⌊L/2⌋` bits) without `T` gates applies the programs `xs`, with at most `T |D| L` Toffolis, at
most `W |D| L` wires, and at most `O |D| L` wires plus operations. Then every family has a
selection of the form of `SelectWith` with at most `T + ovT` Toffolis, `W + ovW` wires and
`3 (O + ovO)` temporaries plus operations, for the root width `w = wid (kk |D| + 1)` of the plan. -/
theorem selectBounds_of_root (P : ∀ l, Plan l) (T W O : ℕ → ℕ → ℝ)
    (hroot : ∀ (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D) (L : ℕ)
      (xs : Bits (Fin L) → FDesc (F (Fintype.card D)) (kk (Fintype.card D) + 1)),
      ∃ (Sc : Type) (_ : Fintype Sc) (_ : DecidableEq Sc)
        (c : Circ ((P (Fintype.card D)).CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0 Sc))
        (γ : List ℝ),
        c.NoT ∧ Weights γ 1 ∧
        (P (Fintype.card D)).CallRec hl
          (rootDesc (P (Fintype.card D)) (kk (Fintype.card D) + 1) (L - L / 2) (L / 2)
            (labRt L xs)) c γ ∧
        (c.tofCount : ℝ) ≤ T (Fintype.card D) L ∧
        (Fintype.card ((P (Fintype.card D)).CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0
          Sc) : ℝ) ≤ W (Fintype.card D) L ∧
        ((Fintype.card ((P (Fintype.card D)).CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0
          Sc) + c.opCount : ℕ) : ℝ) ≤ O (Fintype.card D) L) :
    ∀ (D : Type) [Fintype D] [DecidableEq D], 4095 ≤ Fintype.card D →
      ∀ (L : ℕ) (xs : Bits (Fin L) → (finCore F hS).Desc D),
        ∃ (t : ℕ)
          (cs : Circ ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin ((finCore F hS).work (Fintype.card D))))) ⊕
            Fin t)),
          cs.Elem ∧
          Implements cs
            (cleanEmb (Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin ((finCore F hS).work (Fintype.card D)))))
              (Fin t))
            (modeSelect fun y => (finCore F hS).unit (xs y)) ∧
          (cs.tofCount : ℝ) ≤ T (Fintype.card D) L +
            ovT (L - L / 2) (L / 2) ((P (Fintype.card D)).wid (kk (Fintype.card D) + 1)) ∧
          (Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin ((finCore F hS).work (Fintype.card D))))) ⊕
            Fin t) : ℝ) ≤ W (Fintype.card D) L +
              ovW (L - L / 2) (L / 2) ((P (Fintype.card D)).wid (kk (Fintype.card D) + 1)) ∧
          ((t + cs.opCount : ℕ) : ℝ) ≤ 3 * (O (Fintype.card D) L +
            ovO (L - L / 2) (L / 2) ((P (Fintype.card D)).wid (kk (Fintype.card D) + 1))) := by
  intro D _ _ hl L xs
  obtain ⟨Sc, _, _, c, γ, hcT, hγ, hc, hT, hW, hO⟩ := hroot D hl L xs
  obtain ⟨t, cs, hE, himp, hT', hW', hO'⟩ := select_of_root F hS D hl L xs (P (Fintype.card D)) c
    hcT hγ hc
  refine ⟨t, cs, hE, himp, ?_, ?_, ?_⟩
  · have := (Nat.cast_le (α := ℝ)).2 hT'
    push_cast at this ⊢
    linarith
  · rw [hW']
    push_cast
    linarith
  · have h3 : (3 : ℝ) * (((Fintype.card ((P (Fintype.card D)).CW (kk (Fintype.card D) + 1)
        (L - L / 2) (L / 2) 0 Sc) + c.opCount : ℕ) : ℝ) + ovO (L - L / 2) (L / 2)
          ((P (Fintype.card D)).wid (kk (Fintype.card D) + 1))) ≤
        3 * (O (Fintype.card D) L + ovO (L - L / 2) (L / 2)
          ((P (Fintype.card D)).wid (kk (Fintype.card D) + 1))) := by linarith
    exact hO'.trans h3

/-- **The selection field of the finite core from root calls with bounds.** If the bounds of
`selectBounds_of_root` with their overheads are within `C_sel` times the bounds of Eqs. (43)–(44)
(`C d √m` Toffolis and wires, `C d² m / log₂ (2 + d m)` temporaries plus operations, `d = 2^{|D|}`,
`m = 2^L`), then `SelectWith (finCore F hS) C_sel` holds. -/
theorem selectWith_of_root (P : ∀ l, Plan l) (T W O : ℕ → ℕ → ℝ)
    (hroot : ∀ (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D) (L : ℕ)
      (xs : Bits (Fin L) → FDesc (F (Fintype.card D)) (kk (Fintype.card D) + 1)),
      ∃ (Sc : Type) (_ : Fintype Sc) (_ : DecidableEq Sc)
        (c : Circ ((P (Fintype.card D)).CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0 Sc))
        (γ : List ℝ),
        c.NoT ∧ Weights γ 1 ∧
        (P (Fintype.card D)).CallRec hl
          (rootDesc (P (Fintype.card D)) (kk (Fintype.card D) + 1) (L - L / 2) (L / 2)
            (labRt L xs)) c γ ∧
        (c.tofCount : ℝ) ≤ T (Fintype.card D) L ∧
        (Fintype.card ((P (Fintype.card D)).CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0
          Sc) : ℝ) ≤ W (Fintype.card D) L ∧
        ((Fintype.card ((P (Fintype.card D)).CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0
          Sc) + c.opCount : ℕ) : ℝ) ≤ O (Fintype.card D) L)
    (Csel : ℝ)
    (hT : ∀ n L : ℕ, 4095 ≤ n →
      T n L + ovT (L - L / 2) (L / 2) ((P n).wid (kk n + 1)) ≤ Csel * (2 ^ n * Real.sqrt (2 ^ L)))
    (hW : ∀ n L : ℕ, 4095 ≤ n →
      W n L + ovW (L - L / 2) (L / 2) ((P n).wid (kk n + 1)) ≤ Csel * (2 ^ n * Real.sqrt (2 ^ L)))
    (hO : ∀ n L : ℕ, 4095 ≤ n →
      3 * (O n L + ovO (L - L / 2) (L / 2) ((P n).wid (kk n + 1))) ≤
        Csel * (((2 : ℝ) ^ n) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ n * 2 ^ L))) :
    SelectWith (finCore F hS) Csel := by
  intro D _ _ hl L xs
  obtain ⟨t, cs, hE, himp, h1, h2, h3⟩ := selectBounds_of_root F hS P T W O hroot D hl L xs
  exact ⟨t, cs, hE, himp, h1.trans (hT _ L hl), h2.trans (hW _ L hl), h3.trans (hO _ L hl)⟩

include hS in
/-- **Proposition 3.1 from `AbsSupply` and root calls with bounds** (through
`fixedAccuracy_of_finite`). -/
theorem fixedAccuracy_of_root (P : ∀ l, Plan l) (T W O : ℕ → ℕ → ℝ)
    (hroot : ∀ (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D) (L : ℕ)
      (xs : Bits (Fin L) → FDesc (F (Fintype.card D)) (kk (Fintype.card D) + 1)),
      ∃ (Sc : Type) (_ : Fintype Sc) (_ : DecidableEq Sc)
        (c : Circ ((P (Fintype.card D)).CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0 Sc))
        (γ : List ℝ),
        c.NoT ∧ Weights γ 1 ∧
        (P (Fintype.card D)).CallRec hl
          (rootDesc (P (Fintype.card D)) (kk (Fintype.card D) + 1) (L - L / 2) (L / 2)
            (labRt L xs)) c γ ∧
        (c.tofCount : ℝ) ≤ T (Fintype.card D) L ∧
        (Fintype.card ((P (Fintype.card D)).CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0
          Sc) : ℝ) ≤ W (Fintype.card D) L ∧
        ((Fintype.card ((P (Fintype.card D)).CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0
          Sc) + c.opCount : ℕ) : ℝ) ≤ O (Fintype.card D) L)
    (Csel : ℝ)
    (hT : ∀ n L : ℕ, 4095 ≤ n →
      T n L + ovT (L - L / 2) (L / 2) ((P n).wid (kk n + 1)) ≤ Csel * (2 ^ n * Real.sqrt (2 ^ L)))
    (hW : ∀ n L : ℕ, 4095 ≤ n →
      W n L + ovW (L - L / 2) (L / 2) ((P n).wid (kk n + 1)) ≤ Csel * (2 ^ n * Real.sqrt (2 ^ L)))
    (hO : ∀ n L : ℕ, 4095 ≤ n →
      3 * (O n L + ovO (L - L / 2) (L / 2) ((P n).wid (kk n + 1))) ≤
        Csel * (((2 : ℝ) ^ n) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ n * 2 ^ L))) :
    FixedAccuracyStatement :=
  fixedAccuracy_of_finite F hS Csel (selectWith_of_root F hS P T W O hroot Csel hT hW hO)

/-! ### From the invariant of the recursion -/

/-- **The invariant at the root height gives the selection**: if every call at the root height
`kk |D| + 1` has a circuit with the records of a call (`LevelOK`), then every family of finite
descriptions has an elementary circuit on the wires of `SelectWith` implementing the coherent
selection with modes of its programs, with Toffolis, wires and operations those of the root
call plus the overheads of the root. -/
theorem select_of_levelOK (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)
    (P : Plan (Fintype.card D)) (hK : P.LevelOK (F := F (Fintype.card D)) hl
      (kk (Fintype.card D) + 1)) (L : ℕ) (xs : Bits (Fin L) → (finCore F hS).Desc D) :
    ∃ (Sc : Type) (_ : Fintype Sc) (_ : DecidableEq Sc)
      (c : Circ (P.CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0 Sc)) (t : ℕ)
      (cs : Circ ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin ((finCore F hS).work (Fintype.card D))))) ⊕ Fin t)),
      cs.Elem ∧
      Implements cs
        (cleanEmb (Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin ((finCore F hS).work (Fintype.card D))))) (Fin t))
        (modeSelect fun y => (finCore F hS).unit (xs y)) ∧
      cs.tofCount ≤ c.tofCount + ovT (L - L / 2) (L / 2) (P.wid (kk (Fintype.card D) + 1)) ∧
      Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin ((finCore F hS).work (Fintype.card D))))) ⊕
          Fin t) =
        Fintype.card (P.CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0 Sc) +
          ovW (L - L / 2) (L / 2) (P.wid (kk (Fintype.card D) + 1)) ∧
      ((t + cs.opCount : ℕ) : ℝ) ≤
        3 * (((Fintype.card (P.CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0 Sc) +
          c.opCount : ℕ) : ℝ) + ovO (L - L / 2) (L / 2) (P.wid (kk (Fintype.card D) + 1))) := by
  obtain ⟨Sc, i1, i2, hc⟩ := hK (L - L / 2) (L / 2) 0
  obtain ⟨c, hcT, hcR⟩ := hc (rootDesc P (kk (Fintype.card D) + 1) (L - L / 2) (L / 2)
    (labRt L xs))
  obtain ⟨t, cs, h⟩ := select_of_root F hS D hl L xs P c hcT (teleWeights_weights _) hcR
  exact ⟨Sc, i1, i2, c, t, cs, h⟩

end RtSel

end Level

end Graded
