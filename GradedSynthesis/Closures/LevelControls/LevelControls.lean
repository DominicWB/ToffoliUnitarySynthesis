import GradedSynthesis.Level.Main

/-!
# Lemma 7.1: Controlled operations and adjoints from the ordered product of `3 L_ℓ` phase states

Under the hypotheses of `Graded.Level.Controls.lemma61_controls_step`, a node at height `h + 1` (depth `ℓ = k - h ≤ k`, with `L_ℓ = Hn l h` triples of width
`w_ℓ = P.wid h`) is implemented directly from the ordered product `|Φ_{ℓ,x}⟩` of its `3 L_ℓ`
forward phase states on the slot wires `yI`, without consuming a packed parent phase state:

1. Compute the enable `en = μ 0 ⊕ μ 1` (`modeC`), selecting `V_x` for `μ = (1, 0)`, `V_x†` for
   `μ = (0, 1)`, and `I` for both disabled/unused control settings `μ = (0, 0)` and `μ = (1, 1)`.
2. Prepare the child-label indicators (`prepI`).
3. Conditionally reverse the order of the `3 L_ℓ` phase states when `μ 1 = 1` (`RRev.revG`),
   using `revT P h ≤ 3 L_ℓ w_ℓ` controlled swaps (`≤ 9 L_ℓ w_ℓ` elementary gates).
4. Execute the controlled/adjoint/disabled node wrapper around the basis words and the
   timestamped product `coreI` of the `2^{hcL l h}` colour slots (`3` child calls per colour),
   consuming the `3 L_ℓ` phase states and resetting their registers to `|0⟩`.
5. Uncompute the indicators (`prepI.reverse`) and the enable (`modeC`).

Main results:
* `modeOp_cases`: explicit four-mode action (`V`, `V†`, `I`, `I` on unused settings).
* `widthList`, `widthList_sum`, `callCount`: the ordered list of widths consumed throughout the
  recursion (the two width recurrences in Appendix D) depends on the plan `P` and height `h`. For `Pub.plan l` it depends only on `(l, h)`
  as does the number of child calls.
* `lemma61_controls_step`: direct product-input record theorem with exact weights
  `teleWeights (widthList P h).sum = teleWeights (3 * P.A h * 2 ^ hcL l h)` (no packed-parent
  weight), full restoration of temporary qubits (including consumed slot registers), `O(L_ℓ w_ℓ)`
  controlled-swap bound, and explicit constant per-gate local overhead bounds.
* Under the hypotheses of `Graded.Level.Controls.lemma61_controls_preserve`, an injective embedding preserves
  reserved pending phase states `|Ψ_x⟩` on wires outside the call, even when `Ψ` depends
  coherently on the preserved label.
* `lemma61_controls` specialises to `Pub.plan l` for `l ≥ 4095` and `0 ≤ ℓ ≤ kk l` on the stated support
  (`h = kk l - ℓ`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

namespace Controls

open Prog Round Depth Supply Bank Colour Node Logical TsCirc

/-! ### Explicit mode action and width lists depending only on `(d, ℓ)` -/

/-- Explicit four-case semantics of `modeOp` on the 2-bit control register `μ`:
forward `(1, 0) ↦ V`, adjoint `(0, 1) ↦ V†`, disabled `(0, 0) ↦ I`, unused `(1, 1) ↦ I`. -/
theorem modeOp_cases {Q : Type*} [Fintype Q] [DecidableEq Q] (V : Op Q) (μ : Bits (Fin 2)) :
    (μ 0 = true ∧ μ 1 = false → modeOp V μ = V) ∧
    (μ 0 = false ∧ μ 1 = true → modeOp V μ = Vᴴ) ∧
    (μ 0 = false ∧ μ 1 = false → modeOp V μ = 1) ∧
    (μ 0 = true ∧ μ 1 = true → modeOp V μ = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨h0, h1⟩ <;> simp [modeOp, h0, h1]

/-- Number of calls to smaller programs at height `h + 1` (depth `ℓ = k - h`): `3 s_ℓ`,
depending only on `(l, h)`. -/
def callCount (l h : ℕ) : ℕ := 3 * 2 ^ hcL l h

/-- Ordered list of phase-state widths consumed by a single child call at height `h`, depending
only on `(l, h)` and the plan `P`:
* at a leaf (`h = 0`), two phase states `(w_k, w_k)`;
* at an internal child (`h + 1`), one packed phase state of width `P.wid (h + 1)` followed by the
  width list of the node at height `h + 1`. -/
def childWidthList {l : ℕ} (P : Plan l) : ℕ → List ℕ
  | 0 => [P.wid 0, P.wid 0]
  | h + 1 => P.wid (h + 1) :: (List.replicate (callCount l h) (childWidthList P h)).flatten

/-- Ordered list of phase-state widths consumed by a direct product-input call at height `h + 1`
(depth `ℓ = k - h`), matching the two width recurrences of Appendix D:
* at `h = 0` (`ℓ = k`): `(w_k, w_k)^{× 3 s_k}`;
* at `h > 0` (`ℓ < k`): `(w_ℓ, L_{ℓ+1})^{× 3 s_ℓ}`. -/
def widthList {l : ℕ} (P : Plan l) (h : ℕ) : List ℕ :=
  (List.replicate (callCount l h) (childWidthList P h)).flatten

lemma sum_flatten_replicate (n : ℕ) (L : List ℕ) :
    (List.replicate n L).flatten.sum = n * L.sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.sum_append, ih]
    ring

lemma childWidthList_sum {l : ℕ} (P : Plan l) : ∀ h, (childWidthList P h).sum = P.A h
  | 0 => by simp [childWidthList, Plan.A]
  | h + 1 => by
    simp only [childWidthList, List.sum_cons, sum_flatten_replicate, childWidthList_sum P h,
      callCount, Plan.A]
    ring

/-- The sum of the ordered width list at height `h + 1` equals `3 * P.A h * 2 ^ hcL l h`. -/
theorem widthList_sum {l : ℕ} (P : Plan l) (h : ℕ) :
    (widthList P h).sum = 3 * P.A h * 2 ^ hcL l h := by
  simp only [widthList, sum_flatten_replicate, childWidthList_sum, callCount]
  ring

/-- The length of the ordered width list at height `h + 1` is
`callCount l h * (childWidthList P h).length`. It does not depend on the matrices of the program. -/
theorem widthList_length {l : ℕ} (P : Plan l) (h : ℕ) :
    (widthList P h).length = callCount l h * (childWidthList P h).length := by
  simp only [widthList, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]

lemma prod_half_pow_eq (ws : List ℕ) :
    (ws.map fun w' => (1 / 2 : ℝ) ^ w').prod = (1 / 2 : ℝ) ^ ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]

/-- Every record weight in `teleWeights (widthList P h).sum` equals the exact product
`∏_{j=1}^r 2^{-w'_j}` over the ordered width list `widthList P h`. -/
theorem teleWeights_widthList_prod {l : ℕ} (P : Plan l) (h : ℕ) :
    ∀ γ ∈ teleWeights (widthList P h).sum,
      γ = ((widthList P h).map fun w' => (1 / 2 : ℝ) ^ w').prod := by
  intro γ hγ
  simp only [teleWeights, List.mem_flatMap, List.mem_singleton] at hγ
  obtain ⟨_, _, _, _, rfl⟩ := hγ
  exact (prod_half_pow_eq (widthList P h)).symm

/-! ### Direct product-input circuit (omitting packed-parent supply `USup.pSupG`) -/

section Direct

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- The ordered product `|Φ_{ℓ,x}⟩` of the `3 L_ℓ` (`3 Hn l h`) forward phase states on the slot
wires `yI`, in forward chronological order (independent of the direction wire `waW`). -/
noncomputable def fwdPendI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) :
    Op (IW P h Lr Lc Li Scc) :=
  ((lI (l := l) h).map fun cd =>
    (ulay P h Lr Lc Li Scc).W.pendC (gslI P hl h Lr Lc Li desc cd.1)
      (chLab P h Lr Lc Li Scc) cd).prod

/-- The conditional order-reversal gate list on the `3 L_ℓ` slot registers (`RRev.revG`). -/
noncomputable def revG_I : List (Gate (IW P h Lr Lc Li Scc)) :=
  RRev.revG (ulay P h Lr Lc Li Scc).W.yW (RRev.revTG (hHn h)) (waW P h Lr Lc Li Scc)

/-- Body of the direct product-input invocation: prepare indicators, conditionally reverse the
`3 L_ℓ` forward phase states, run the node wrapper around `coreI` and basis words `w₁, w₂`, and
erase the indicators. -/
noncomputable def directBodyI (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (w₁ w₂ : Circ (IW P h Lr Lc Li Scc)) : Circ (IW P h Lr Lc Li Scc) :=
  (Circ.ofList (prepI P h Lr Lc Li Scc)).seq
    ((Circ.ofList (revG_I P h Lr Lc Li Scc)).seq
      (((nlI P h Lr Lc Li Scc).nodeC (coreI P hl h Lr Lc Li Scc hh desc cs hcs) w₁ w₂).seq
        (Circ.ofList (prepI P h Lr Lc Li Scc).reverse)))

/-- Direct product-input controlled/adjoint/disabled invocation circuit at height `h + 1`
(Lemma 7.1): takes the ordered product `|Φ_{ℓ,x}⟩` of `3 L_ℓ` phase states directly on `yI`. -/
noncomputable def directInvC (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (w₁ w₂ : Circ (IW P h Lr Lc Li Scc)) : Circ (IW P h Lr Lc Li Scc) :=
  modeC CallW.md (enW P h Lr Lc Li Scc)
    (directBodyI P hl h Lr Lc Li Scc hh desc cs hcs w₁ w₂)

/-! ### Commutation of `fwdPendI` with `prepI` and `enG` -/

lemma pendC_eq_pendAll_one (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (cd : Fin (Hn l h) × Fin 3) :
    (ulay P h Lr Lc Li Scc).W.pendC (gslI P hl h Lr Lc Li desc cd.1) (chLab P h Lr Lc Li Scc) cd =
      pendAll (chLab P h Lr Lc Li Scc)
        (fun _ : Fin 1 => (ulay P h Lr Lc Li Scc).W.yW cd.1 cd.2)
        (fun _ => gslI P hl h Lr Lc Li desc cd.1) := by
  rw [pendAll_one]
  rfl

lemma comm_prepI_fwdPendI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) :
    Commute (Circ.listOp (prepI P h Lr Lc Li Scc)) (fwdPendI P hl h Lr Lc Li Scc desc) := by
  unfold fwdPendI
  refine Commute.list_prod_right _ _ fun X hX => ?_
  obtain ⟨cd, -, rfl⟩ := List.mem_map.1 hX
  rw [pendC_eq_pendAll_one]
  refine comm_pendAll (pres_prepI P h Lr Lc Li Scc) _ _ _ ?_ ?_ ?_
  · rintro i (⟨b, hb⟩ | ⟨p, hp⟩)
    · exact chLab_ne_sc P h Lr Lc Li Scc i _ hb.symm
    · exact chLab_ne_sc P h Lr Lc Li Scc i _ hp.symm
  · rintro _ β (⟨b, hb⟩ | ⟨p, hp⟩)
    · simp [eW', ulay, supPl, sup, sN, CallW.sc, Wires.yW] at hb
    · simp [gW', ulay, supPl, sup, sN, CallW.sc, Wires.yW] at hp
  · intro _
    refine Parity.listOp_comm_of_disjoint (frame_prepI P h Lr Lc Li Scc) (Parity.frame_hReg _) ?_
    rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨p, rfl⟩) ⟨β, hβ⟩
    · exact yiCh_ne_ind P h Lr Lc Li Scc i _ hβ.symm
    · simp [iRI, CallW.ro, ulay, supPl, sup, sN, CallW.sc, Wires.yW] at hβ
    · simp [eW', ulay, supPl, sup, sN, CallW.sc, Wires.yW] at hβ
    · simp [gW', ulay, supPl, sup, sN, CallW.sc, Wires.yW] at hβ

lemma comm_enF_fwdPendI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) :
    Commute (mono (enF (CallW.md : Fin 2 → IW P h Lr Lc Li Scc) (enW P h Lr Lc Li Scc))
      (fun _ => (1 : ℂ))) (fwdPendI P hl h Lr Lc Li Scc desc) := by
  have h0 := md_ne_enW P h Lr Lc Li Scc 0
  have h1 := md_ne_enW P h Lr Lc Li Scc 1
  rw [← listOp_enG h0 h1]
  unfold fwdPendI
  refine Commute.list_prod_right _ _ fun X hX => ?_
  obtain ⟨cd, -, rfl⟩ := List.mem_map.1 hX
  rw [pendC_eq_pendAll_one]
  refine comm_pendAll (U := fun v => v = enW P h Lr Lc Li Scc)
    (pres_listOp_classical classical_enG fun z v hv => by
      rw [listFn_enG h0 h1, enF_apply_ne hv]) _ _ _ ?_ ?_ ?_
  · intro i hi
    exact chLab_ne_sc P h Lr Lc Li Scc i _ hi
  · intro _ β hβ
    simp [enW, ulay, supPl, sup, sN, CallW.sc, Wires.yW] at hβ
  · intro _
    refine Parity.listOp_comm_of_disjoint (frame_enG P h Lr Lc Li Scc) (Parity.frame_hReg _) ?_
    rintro v (rfl | rfl | rfl) ⟨β, hβ⟩ <;>
      simp [CallW.md, enW, ulay, supPl, sup, sN, CallW.sc, Wires.yW] at hβ

/-! ### Direct product-input record theorem (Lemma 7.1) -/

/-- This result holds under the hypotheses of `Graded.Level.Controls.records_directInvC`. **Records of `directInvC` (Lemma 7.1, Eq. (193))**: taking the ordered product `fwdPendI` of
the `3 L_ℓ` forward phase states directly (with NO packed parent consumption), `directInvC`
implements `callOp (P.callUd hl desc)` on arbitrary data and persistent work inputs with exact
weights `teleWeights (widthList P h).sum = teleWeights (3 * P.A h * 2 ^ hcL l h)`, restoring all
temporary qubits (including all consumed slot registers `yI`) to `0`. -/
theorem records_directInvC (hh : h ≤ P.top) (hhk : h ≤ kk l)
    (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits (IW P h Lr Lc Li Scc)) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → RoC.Good (z ∘ CallW.ro) ∧ (∀ b i, z (CallW.res b i) = false) ∧
      ∀ s, z (CallW.sc s) = false) :
    RecordsAre
      (directInvC P hl h Lr Lc Li Scc hh desc cs hcs
        (wordI P hl h hhk Lr Lc Li Scc desc 0) (wordI P hl h hhk Lr Lc Li Scc desc 1))
      (fwdPendI P hl h Lr Lc Li Scc desc * E)
      (callOp (P.callUd hl desc) * E)
      1 (teleWeights (widthList P h).sum) := by
  rw [widthList_sum]
  have h0 := md_ne_enW P h Lr Lc Li Scc 0
  have h1 := md_ne_enW P h Lr Lc Li Scc 1
  have hq0 : ∀ x, (CallW.per x : IW P h Lr Lc Li Scc) ≠ CallW.md 0 := fun x => by
    simp [CallW.per, CallW.md]
  have hq1 : ∀ x, (CallW.per x : IW P h Lr Lc Li Scc) ≠ CallW.md 1 := fun x => by
    simp [CallW.per, CallW.md]
  have hqe : ∀ x, (CallW.per x : IW P h Lr Lc Li Scc) ≠ enW P h Lr Lc Li Scc := fun x => by
    simp [CallW.per, enW, sN, CallW.sc]
  have hA : ∀ z, P.callUd hl desc (enF CallW.md (enW P h Lr Lc Li Scc) z ∘ Sum.inl) =
      P.callUd hl desc (z ∘ Sum.inl) := by
    intro z
    have e : enF CallW.md (enW P h Lr Lc Li Scc) z ∘ Sum.inl = z ∘ Sum.inl :=
      funext fun x => enF_apply_ne (by rcases x with x | x <;> simp [enW, sN, CallW.sc])
    rw [e]
  have hCond : ∀ z, CondI P h Lr Lc Li Scc z →
      CondI P h Lr Lc Li Scc (enF CallW.md (enW P h Lr Lc Li Scc) z) := by
    rintro z ⟨hG, hres, hsc⟩
    refine ⟨?_, fun b i => ?_, fun s hs => ?_⟩
    · have e : enF CallW.md (enW P h Lr Lc Li Scc) z ∘ CallW.ro = z ∘ CallW.ro :=
        funext fun r => enF_apply_ne (by simp [CallW.ro, enW, sN, CallW.sc])
      rw [e]; exact hG
    · rw [enF_apply_ne (by simp [CallW.res, enW, sN, CallW.sc])]; exact hres b i
    · rw [enF_apply_ne (by simpa [enW, sN, CallW.sc] using hs)]; exact hsc s hs
  unfold directInvC
  refine records_modeC (per_injective P h Lr Lc Li Scc) h0 h1 hq0 hq1 hqe
    (fun z => P.callUd hl desc (z ∘ Sum.inl)) hA
    (directBodyI P hl h Lr Lc Li Scc hh desc cs hcs
      (wordI P hl h hhk Lr Lc Li Scc desc 0) (wordI P hl h hhk Lr Lc Li Scc desc 1))
    (fwdPendI P hl h Lr Lc Li Scc desc)
    (comm_enF_fwdPendI P hl h Lr Lc Li Scc desc).eq.symm
    (CondI P h Lr Lc Li Scc) hCond (teleWeights (3 * P.A h * 2 ^ hcL l h)) ?_ E ?_
  · intro E' hE'
    unfold directBodyI
    apply RecordsAre.ofList_seq
    rw [← Matrix.mul_assoc, (comm_prepI_fwdPendI P hl h Lr Lc Li Scc desc).eq, Matrix.mul_assoc]
    set E₁ := Circ.listOp (prepI P h Lr Lc Li Scc) * E' with hE₁def
    have hE₁ : ∀ z k, E₁ z k ≠ 0 → Rows₁ P h Lr Lc Li Scc z := by
      intro z k hz
      obtain ⟨z₀, rfl, hz₀⟩ := supp_classical (prepI_classical P h Lr Lc Li Scc) hz
      exact rows₁_of P h Lr Lc Li Scc z₀ (hE' z₀ k hz₀).1
    -- Conditional reversal turns fwdPendI * E₁ into PinI * E₁
    apply RecordsAre.ofList_seq
    have hrev_eq : Circ.listOp (revG_I P h Lr Lc Li Scc) * (fwdPendI P hl h Lr Lc Li Scc desc * E₁) =
        PinI P hl h Lr Lc Li Scc desc * E₁ := by
      have hsc : ∀ x, ∃ v, (ulay P h Lr Lc Li Scc).W.e (.inr x) = CallW.sc v := fun x => ⟨_, rfl⟩
      exact RRev.revG_pend_clean (ulay P h Lr Lc Li Scc).W (RRev.revTG_invol (hHn h))
        (gslI P hl h Lr Lc Li desc) (fun _ => chLab P h Lr Lc Li Scc) (kDir P h Lr Lc Li)
        (waW P h Lr Lc Li Scc) (fun _ => chLab_kDir P h Lr Lc Li Scc) (fun _ => rfl)
        (fun _ i c' d β => by
          obtain ⟨u, hu⟩ := hsc _
          rw [Wires.yW, hu]
          exact chLab_ne_sc P h Lr Lc Li Scc i u)
        (lI_perm h) E₁ (fun z k hz c d β => (supRows_of P h Lr Lc Li Scc (hE₁ z k hz)).2.2 _)
    rw [hrev_eq]
    have hyW : ∀ {Pr : Bits (IW P h Lr Lc Li Scc) → Prop}, Parity.Indep
        (fun v => ∃ c d β, yI P h Lr Lc Li Scc c d β = v) Pr → ∀ X : Matrix _ Kc ℂ,
        (∀ z k, X z k ≠ 0 → Pr z) → ∀ z k, (PinI P hl h Lr Lc Li Scc desc * X) z k ≠ 0 → Pr z :=
      fun hPr X hX => supp_PinI P hl h Lr Lc Li Scc desc hPr X hX
    have hWy : Parity.Indep (fun v => ∃ c d β, yI P h Lr Lc Li Scc c d β = v)
        (WdGood P h Lr Lc Li Scc) := by
      refine indep_WdGood_of P h Lr Lc Li Scc ?_
      rintro v ⟨c, d, β, rfl⟩ hv
      simp only [WdWire, RdWire, yI, sup, CallW.ro, CallW.li, waW, CallW.md, gW', swd, sax, wμ, wsd,
        wsc, sN, CallW.sc] at hv
      simp at hv
    have hGy : Parity.Indep (fun v => ∃ c d β, yI P h Lr Lc Li Scc c d β = v)
        (fun z : Bits (IW P h Lr Lc Li Scc) => ∀ i, z ((nlI P h Lr Lc Li Scc).anG i) = false) := by
      intro z z' hzz
      have e : ∀ i, z ((nlI P h Lr Lc Li Scc).anG i) = z' ((nlI P h Lr Lc Li Scc).anG i) :=
        fun i => hzz _ fun ⟨c, d, β, e⟩ => by simp [nlI, anGW, yI, sup, sN, CallW.sc] at e
      simp only [e]
    have hnode := records_nodeC (nlI_OK P h Lr Lc Li Scc) (UI P hl h Lr Lc Li Scc desc)
      (fun z => (walshFam l).V h (nodeD P h Lr Lc Li Scc desc z).1.1)
      (fun z => (walshFam l).V h (nodeD P h Lr Lc Li Scc desc z).1.2)
      (readsOff_comp_nodeD P h Lr Lc Li Scc desc
        (fun x p r => decU hl h (x.2 (encBL hl h p, encBL hl h r))))
      (readsOff_comp_nodeD P h Lr Lc Li Scc desc (fun x => (walshFam l).V h x.1.1))
      (readsOff_comp_nodeD P h Lr Lc Li Scc desc (fun x => (walshFam l).V h x.1.2))
      (coreI P hl h Lr Lc Li Scc hh desc cs hcs)
      (wordI P hl h hhk Lr Lc Li Scc desc 0) (wordI P hl h hhk Lr Lc Li Scc desc 1)
      (PinI P hl h Lr Lc Li Scc desc) (CoreOK P h Lr Lc Li Scc) (WdGood P h Lr Lc Li Scc)
      (WdGood P h Lr Lc Li Scc) (teleWeights (3 * P.A h * 2 ^ hcL l h)) [1] [1]
      (fun X hX => records_coreI P hl h Lr Lc Li Scc hh desc cs hcs X hX)
      (fun X hX => records_wordI₁ P hl h hhk Lr Lc Li Scc desc X hX)
      (fun X hX => records_wordI₂ P hl h hhk Lr Lc Li Scc desc X hX)
      (indep_CoreOK P h Lr Lc Li Scc) (indep_WdGood P h Lr Lc Li Scc)
      (indep_WdGood P h Lr Lc Li Scc) (fun X hX => hyW hWy X hX) (fun X hX => hyW hGy X hX)
      (comm_PinI_hSel P hl h Lr Lc Li Scc desc) (comm_PinI_word₁ P hl h Lr Lc Li Scc desc)
      (comm_PinI_gPre P hl h Lr Lc Li Scc desc) E₁
      (fun z k hz => ⟨coreOK_of P h Lr Lc Li Scc (hE₁ z k hz), wdGood_of P h Lr Lc Li Scc (hE₁ z k hz),
        wdGood_of P h Lr Lc Li Scc (hE₁ z k hz), fun i => rows₁_deep P h Lr Lc Li Scc (hE₁ z k hz) _,
        fun i => rows₁_deep P h Lr Lc Li Scc (hE₁ z k hz) _⟩)
    rw [wts_one] at hnode
    have hnode2 := Parity.RecordsAre.seq_ofList (gs := (prepI P h Lr Lc Li Scc).reverse) hnode
    refine hnode2.congr_out ?_
    rw [Matrix.mul_one, blk_node_eq_callUd P hl h Lr Lc Li Scc hhk desc,
      hE₁def, ← Matrix.mul_assoc _ (Circ.listOp _) E',
      (comm_blk_prepI P h Lr Lc Li Scc (per_injective P h Lr Lc Li Scc) (fun x => ⟨x, rfl⟩) _
        ?_).eq, Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      listOp_rev_mul_self (prepI_classical P h Lr Lc Li Scc), Matrix.one_mul, Matrix.mul_one]
    intro z
    have hro : Circ.listFn (prepI P h Lr Lc Li Scc) z ∘ Sum.inl = z ∘ Sum.inl := by
      funext x
      exact listFn_prepI_off P h Lr Lc Li Scc z _
        (fun b => by rcases x with x | x <;> simp [eW', sN, CallW.sc])
        (fun p => by rcases x with x | x <;> simp [gW', sN, CallW.sc])
    have hmd : Circ.listFn (prepI P h Lr Lc Li Scc) z (CallW.md 1) = z (CallW.md 1) :=
      listFn_prepI_off P h Lr Lc Li Scc z _ (fun b => by simp [eW', sN, CallW.sc, CallW.md])
        (fun p => by simp [gW', sN, CallW.sc, CallW.md])
    have hen : Circ.listFn (prepI P h Lr Lc Li Scc) z (enW P h Lr Lc Li Scc) =
        z (enW P h Lr Lc Li Scc) :=
      listFn_prepI_off P h Lr Lc Li Scc z _ (fun b => by simp [eW', enW, sN, CallW.sc])
        (fun p => by simp [gW', enW, sN, CallW.sc])
    simp only [hro, hmd, hen]
  · intro z k hz
    obtain ⟨hG, hres, hsc⟩ := hE z k hz
    exact ⟨⟨hG, hres, fun s _ => hsc s⟩, hsc _⟩

/-- The ideal operation of a call keeps every temporary qubit (every scratch wire, including all
`3 L_ℓ` slot registers `yI`) at `0` for inputs in which the temporary qubits are `0`. Together with
`records_directInvC`, which says that `directInvC` applies this operation on every record, the
temporary qubits are `0` on the output of the circuit. -/
theorem directInvC_temps_clean (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits (IW P h Lr Lc Li Scc)) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → ∀ s, z (CallW.sc s) = false) :
    ∀ z k, ((callOp (P.callUd hl desc) : Op (IW P h Lr Lc Li Scc)) * E) z k ≠ 0 →
      ∀ s, z (CallW.sc s) = false := by
  intro z k hz s
  have hpres : Supply.Pres (callOp (P.callUd hl desc) : Op (IW P h Lr Lc Li Scc))
      (fun v => ∃ x, (CallW.per x : IW P h Lr Lc Li Scc) = v) := by
    unfold callOp
    exact pres_blk CallW.per _
  exact supp_mul_of_pres hpres
    (fun z₁ z₂ hzz => by
      have : ∀ s, z₁ (CallW.sc s) = z₂ (CallW.sc s) :=
        fun s => hzz _ fun ⟨x, hx⟩ => by simp [CallW.per, CallW.sc] at hx
      simp only [this])
    hE z k hz s

/-! ### Preserving arbitrary reserved pending phase states `|Ψ_x⟩` -/

/-- This result holds under the hypotheses of `Graded.Level.Controls.lemma61_controls_preserve`. **Preservation of reserved pending states (Lemma 7.1)**: embedding `directInvC` via any
injective wire placement `f : IW → κ` into a larger circuit `κ`, any operator `Ψ : Op κ` acting
only on wires outside `Set.range f` (in particular, any product of reserved pending phase states
`|Ψ_x⟩` on disjoint registers, even depending coherently on the preserved label `x`) is
preserved identically alongside `callOp`, while all temporary wires in `Set.range f` are restored
to `0`. -/
theorem lemma61_controls_preserve (hh : h ≤ P.top) (hhk : h ≤ kk l)
    (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    {κ : Type} [Fintype κ] [DecidableEq κ] (f : IW P h Lr Lc Li Scc → κ)
    (hf : Function.Injective f)
    {U : κ → Prop} (hU : ∀ x, ¬ U (f x)) (Ψ : Op κ) (hΨ : Supply.Pres Ψ U)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits κ) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 →
      RoC.Good (z ∘ f ∘ CallW.ro) ∧ (∀ b i, z (f (CallW.res b i)) = false) ∧
      ∀ s, z (f (CallW.sc s)) = false) :
    RecordsAre
      ((directInvC P hl h Lr Lc Li Scc hh desc cs hcs
        (wordI P hl h hhk Lr Lc Li Scc desc 0) (wordI P hl h hhk Lr Lc Li Scc desc 1)).map f)
      (liftOp f (fwdPendI P hl h Lr Lc Li Scc desc) * (Ψ * E))
      (liftOp f (callOp (P.callUd hl desc)) * (Ψ * E))
      1 (teleWeights (widthList P h).sum) := by
  have hInd : Parity.Indep U (fun z : Bits κ =>
      RoC.Good (z ∘ f ∘ CallW.ro) ∧ (∀ b i, z (f (CallW.res b i)) = false) ∧
      ∀ s, z (f (CallW.sc s)) = false) := by
    intro z₁ z₂ hzz
    have hcomp : z₁ ∘ f = z₂ ∘ f := funext fun x => hzz (f x) (hU x)
    have hro : z₁ ∘ f ∘ CallW.ro = z₂ ∘ f ∘ CallW.ro := funext fun r => congrFun hcomp (CallW.ro r)
    have hres : ∀ b i, z₁ (f (CallW.res b i)) = z₂ (f (CallW.res b i)) :=
      fun b i => congrFun hcomp (CallW.res b i)
    have hsc : ∀ s, z₁ (f (CallW.sc s)) = z₂ (f (CallW.sc s)) :=
      fun s => congrFun hcomp (CallW.sc s)
    simp only [hro, hres, hsc]
  have hΨE : ∀ z k, (Ψ * E) z k ≠ 0 →
      RoC.Good ((z ∘ f) ∘ CallW.ro) ∧ (∀ b i, (z ∘ f) (CallW.res b i) = false) ∧
      ∀ s, (z ∘ f) (CallW.sc s) = false :=
    supp_mul_of_pres hΨ hInd hE
  exact RecordsAre.map_of hf
    (fun E_i hE_i => records_directInvC P hl h Lr Lc Li Scc hh hhk desc cs hcs E_i hE_i)
    (Ψ * E) hΨE

/-! ### `O(L_ℓ w_ℓ)` controlled-swap bound and constant per-gate local overhead -/

/-- This result holds under the hypotheses of `Graded.Level.Controls.revT_le_three_L_w`. **Controlled-swap bound (Lemma 7.1)**: reversing the `3 L_ℓ` phase states (`L_ℓ = Hn l h`)
uses `revT P h ≤ 3 L_ℓ w_ℓ` controlled swaps (`≤ 3 L_ℓ w_ℓ` Toffoli gates and
`≤ 9 L_ℓ w_ℓ` elementary gates). -/
theorem revT_le_three_L_w :
    revT P h ≤ 3 * Hn l h * P.wid h ∧ 3 * revT P h ≤ 9 * Hn l h * P.wid h := by
  unfold revT Hn
  have hdiv : 2 ^ hcL l h / 2 * 2 ≤ 2 ^ hcL l h := Nat.div_mul_le_self _ 2
  have h1 : 2 ^ hcL l h / 2 * nbOf h * (3 * (P.wid h + P.wid h)) =
      3 * (2 ^ hcL l h / 2 * 2) * nbOf h * P.wid h := by ring
  have h2 : 3 * (nbOf h * 2 ^ hcL l h) * P.wid h = 3 * 2 ^ hcL l h * nbOf h * P.wid h := by ring
  rw [h1, h2]
  have hle : 3 * (2 ^ hcL l h / 2 * 2) * nbOf h * P.wid h ≤
      3 * 2 ^ hcL l h * nbOf h * P.wid h :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hdiv))
  exact ⟨hle, by nlinarith⟩

lemma noT_directInvC (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (w₁ w₂ : Circ (IW P h Lr Lc Li Scc)) (hT : ∀ i, (cs i).NoT) (h₁ : w₁.NoT) (h₂ : w₂.NoT) :
    (directInvC P hl h Lr Lc Li Scc hh desc cs hcs w₁ w₂).NoT := by
  unfold directInvC directBodyI revG_I
  exact noT_modeC _ _ ((noT_prepI P h Lr Lc Li Scc).seq
    ((Circ.noT_ofList fun g hg => (RRev.classical_revG _ g hg).noT).seq
      ((noT_nodeC _ (noT_coreI P hl h Lr Lc Li Scc hh desc cs hcs hT) h₁ h₂).seq
        (noT_prepI_rev P h Lr Lc Li Scc))))

/-- This result holds under the hypotheses of `Graded.Level.Controls.tofCount_directInvC_le`. **Toffoli count of `directInvC`** (no packed-parent supply overhead):
`2 prepT + revT + 21 + T(w₁) + T(w₂) + s (3 T_c + slotT)` with `revT ≤ 3 L_ℓ w_ℓ`. -/
theorem tofCount_directInvC_le (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (w₁ w₂ : Circ (IW P h Lr Lc Li Scc)) {Tc : ℕ} (hT : ∀ i, (cs i).tofCount ≤ Tc) :
    (directInvC P hl h Lr Lc Li Scc hh desc cs hcs w₁ w₂).tofCount ≤
      2 * prepT P h Lr Li + revT P h + 21 + w₁.tofCount + w₂.tofCount +
        2 ^ hcL l h * (3 * Tc + slotT l h) := by
  unfold directInvC directBodyI revG_I
  rw [tofCount_modeC]
  simp only [Circ.tofCount_seq, tofCount_nodeC]
  have h1 := tofCount_prepI P h Lr Lc Li Scc
  have h2 := tofCount_prepI_rev P h Lr Lc Li Scc
  have h3 := tofCount_revI P h Lr Lc Li Scc
  have h4 := tofCount_coreI_le P hl h Lr Lc Li Scc hh desc cs hcs hT
  omega

/-- This result holds under the hypotheses of `Graded.Level.Controls.opCount_directInvC_le`. **Operation count of `directInvC`** (no packed-parent supply overhead):
`4 + 2 prepO + 3 revT + 42 + O(w₁) + O(w₂) + s (3 O_c + slotO)` with `3 revT ≤ 9 L_ℓ w_ℓ`. -/
theorem opCount_directInvC_le (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (w₁ w₂ : Circ (IW P h Lr Lc Li Scc)) {Oc : ℕ} (hO : ∀ i, (cs i).opCount ≤ Oc) :
    (directInvC P hl h Lr Lc Li Scc hh desc cs hcs w₁ w₂).opCount ≤
      4 + 2 * prepO P h Lr Li + 3 * revT P h + 42 + w₁.opCount + w₂.opCount +
        2 ^ hcL l h * (3 * Oc + slotO l h) := by
  unfold directInvC directBodyI revG_I
  rw [opCount_modeC]
  simp only [Circ.opCount_seq, opCount_nodeC]
  have h1 := opCount_prepI P h Lr Lc Li Scc
  have h2 := opCount_prepI_rev P h Lr Lc Li Scc
  have h3 := opCount_revI P h Lr Lc Li Scc
  have h4 := opCount_coreI_le P hl h Lr Lc Li Scc hh desc cs hcs hO
  omega

/-- This result holds under the hypotheses of `Graded.Level.Controls.lemma61_controls_step`. **Bundled Lemma 7.1 step theorem** at height `h + 1` (depth `ℓ = k - h`):
takes the ordered product of `3 L_ℓ` forward phase states directly, implements controlled /
adjoint / disabled `V_x^{sel}` (`I` on unused settings), has record weights
`teleWeights (widthList P h).sum` for the given plan and height (no packed-parent weight), restores
all temporaries, has elementary legalisation with identical records, and proves the explicit
`O(L_ℓ w_ℓ)` controlled-swap and constant per-gate local overhead bounds. -/
theorem lemma61_controls_step (hh : h ≤ P.top) (hhk : h ≤ kk l)
    (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (hNoT : ∀ i, (cs i).NoT) {Tc Oc : ℕ}
    (hTc : ∀ i, (cs i).tofCount ≤ Tc) (hOc : ∀ i, (cs i).opCount ≤ Oc) :
    let w₁ := wordI P hl h hhk Lr Lc Li Scc desc 0
    let w₂ := wordI P hl h hhk Lr Lc Li Scc desc 1
    let c := directInvC P hl h Lr Lc Li Scc hh desc cs hcs w₁ w₂
    c.NoT ∧
    (Circ.legal c).Elem ∧
    (∀ {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits (IW P h Lr Lc Li Scc)) Kc ℂ),
      (∀ z k, E z k ≠ 0 → RoC.Good (z ∘ CallW.ro) ∧ (∀ b i, z (CallW.res b i) = false) ∧
        ∀ s, z (CallW.sc s) = false) →
      RecordsAre (Circ.legal c) (fwdPendI P hl h Lr Lc Li Scc desc * E)
        (callOp (P.callUd hl desc) * E) 1 (teleWeights (widthList P h).sum) ∧
      (∀ z k, ((callOp (P.callUd hl desc) : Op (IW P h Lr Lc Li Scc)) * E) z k ≠ 0 →
        ∀ s, z (CallW.sc s) = false)) ∧
    revT P h ≤ 3 * Hn l h * P.wid h ∧
    3 * revT P h ≤ 9 * Hn l h * P.wid h ∧
    c.tofCount ≤ 2 * prepT P h Lr Li + 3 * Hn l h * P.wid h + 21 +
      w₁.tofCount + w₂.tofCount + 2 ^ hcL l h * (3 * Tc + slotT l h) ∧
    c.opCount ≤ 4 + 2 * prepO P h Lr Li + 9 * Hn l h * P.wid h + 42 +
      w₁.opCount + w₂.opCount + 2 ^ hcL l h * (3 * Oc + slotO l h) := by
  have hcN : (directInvC P hl h Lr Lc Li Scc hh desc cs hcs
      (wordI P hl h hhk Lr Lc Li Scc desc 0) (wordI P hl h hhk Lr Lc Li Scc desc 1)).NoT :=
    noT_directInvC P hl h Lr Lc Li Scc hh desc cs hcs _ _ hNoT
      (noT_wordI P hl h hhk Lr Lc Li Scc desc 0) (noT_wordI P hl h hhk Lr Lc Li Scc desc 1)
  obtain ⟨hr1, hr2⟩ := revT_le_three_L_w P h
  have hT := tofCount_directInvC_le P hl h Lr Lc Li Scc hh desc cs hcs
    (wordI P hl h hhk Lr Lc Li Scc desc 0) (wordI P hl h hhk Lr Lc Li Scc desc 1) hTc
  have hO := opCount_directInvC_le P hl h Lr Lc Li Scc hh desc cs hcs
    (wordI P hl h hhk Lr Lc Li Scc desc 0) (wordI P hl h hhk Lr Lc Li Scc desc 1) hOc
  refine ⟨hcN, Circ.elem_legal hcN, fun E hE =>
    ⟨RecordsAre.legal_iff.2 (records_directInvC P hl h Lr Lc Li Scc hh hhk desc cs hcs E hE),
     directInvC_temps_clean P hl h Lr Lc Li Scc desc E (fun z k hz => (hE z k hz).2.2)⟩,
    hr1, hr2, by omega, by omega⟩

end Direct

/-! ### Unconditional instantiation at every depth `0 ≤ ℓ ≤ kk l` -/

/-- **Lemma 7.1 under the hypotheses of `Graded.Level.Controls.lemma61_controls`**: for `l ≥ 4095`, every depth
`ℓ ≤ kk l` (`h = kk l - ℓ`), and every selection `desc` of programs at depth `ℓ` (height
`h + 1`), the legalised circuit on supported inputs takes the ordered product
of the `3 L_ℓ` (`3 HH l ℓ`) forward phase states of width `w_ℓ` directly, implementing `V_x^{sel}`
(`I` on unused settings) with record weights `teleWeights (widthList (Pub.plan l) (kk l - ℓ)).sum`
depending only on `(l, ℓ)`. The scratch wires return clean. The embedded version preserves
disjoint reserved states under the stated injection and support hypotheses. The theorem also gives
the stated swap, operation and Toffoli bounds. -/
theorem lemma61_controls {l : ℕ} (hl : 4095 ≤ l) (ℓ : ℕ) (hℓ : ℓ ≤ kk l)
    (Lr Lc Li : ℕ) :
    let P := Pub.plan l
    let h := kk l - ℓ
    ∃ (Scc : Type) (_ : Fintype Scc) (_ : DecidableEq Scc) (_ : Rk Scc),
      ∀ desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li,
        ∃ c : Circ (IW P h Lr Lc Li Scc),
          c.NoT ∧
          (Circ.legal c).Elem ∧
          (widthList P h).length = callCount l h * (childWidthList P h).length ∧
          (∀ γ ∈ teleWeights (widthList P h).sum,
            γ = ((widthList P h).map fun w' => (1 / 2 : ℝ) ^ w').prod) ∧
          (∀ {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits (IW P h Lr Lc Li Scc)) Kc ℂ),
            (∀ z k, E z k ≠ 0 → RoC.Good (z ∘ CallW.ro) ∧ (∀ b i, z (CallW.res b i) = false) ∧
              ∀ s, z (CallW.sc s) = false) →
            RecordsAre (Circ.legal c) (fwdPendI P hl h Lr Lc Li Scc desc * E)
              ((callOp (P.callUd hl desc) : Op (IW P h Lr Lc Li Scc)) * E)
              (1 : Matrix Kc Kc ℂ) (teleWeights (widthList P h).sum) ∧
            (∀ z k, ((callOp (P.callUd hl desc) : Op (IW P h Lr Lc Li Scc)) * E) z k ≠ 0 →
              ∀ s, z (CallW.sc s) = false)) ∧
          (∀ {κ : Type} [Fintype κ] [DecidableEq κ] (f : IW P h Lr Lc Li Scc → κ)
            (_ : Function.Injective f) {U : κ → Prop} (_ : ∀ x, ¬ U (f x))
            (Ψ : Op κ) (_ : Supply.Pres Ψ U)
            {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits κ) Kc ℂ),
            (∀ z k, E z k ≠ 0 →
              RoC.Good (z ∘ f ∘ CallW.ro) ∧ (∀ b i, z (f (CallW.res b i)) = false) ∧
              ∀ s, z (f (CallW.sc s)) = false) →
            RecordsAre (c.map f)
              (liftOp f (fwdPendI P hl h Lr Lc Li Scc desc) * (Ψ * E))
              (liftOp f (callOp (P.callUd hl desc)) * (Ψ * E))
              1 (teleWeights (widthList P h).sum)) ∧
          revT P h ≤ 3 * Pub.HH l ℓ * P.wid h ∧
          c.tofCount ≤ 2 * prepT P h Lr Li + 3 * Pub.HH l ℓ * P.wid h + 21 +
            (wordI P hl h (Nat.sub_le _ _) Lr Lc Li Scc desc 0).tofCount +
            (wordI P hl h (Nat.sub_le _ _) Lr Lc Li Scc desc 1).tofCount +
            2 ^ hcL l h * (3 * Tn P h Lr Lc (Lch P h Li) + slotT l h) ∧
          c.opCount ≤ 4 + 2 * prepO P h Lr Li + 9 * Pub.HH l ℓ * P.wid h + 42 +
            (wordI P hl h (Nat.sub_le _ _) Lr Lc Li Scc desc 0).opCount +
            (wordI P hl h (Nat.sub_le _ _) Lr Lc Li Scc desc 1).opCount +
            2 ^ hcL l h * (3 * On P h Lr Lc (Lch P h Li) + slotO l h) := by
  set P := Pub.plan l
  set h := kk l - ℓ
  have hhk : h ≤ kk l := Nat.sub_le _ _
  have htop : h ≤ P.top := hhk.trans (Pub.plan_top hl).ge
  have hHn_eq : Hn l h = Pub.HH l ℓ := by
    rw [Pub.plan_Hn hhk, show kk l - (kk l - ℓ) = ℓ by omega]
  obtain ⟨Scc, i1, i2, _, hScc⟩ := levelOKC_plan hl h (by omega) Lr Lc (Lch P h Li)
  letI : Rk Scc := Rk.ofEquiv (Fintype.equivFin Scc)
  refine ⟨Scc, i1, i2, inferInstance, fun desc => ?_⟩
  choose cs hcs using fun i => hScc (childDesc P hl h Lr Lc Li desc i)
  have hstep := lemma61_controls_step P hl h Lr Lc Li Scc htop hhk desc cs
    (fun i => (hcs i).2.1) (fun i => (hcs i).1)
    (fun i => (hcs i).2.2.1) (fun i => (hcs i).2.2.2)
  refine ⟨directInvC P hl h Lr Lc Li Scc htop desc cs (fun i => (hcs i).2.1)
      (wordI P hl h hhk Lr Lc Li Scc desc 0) (wordI P hl h hhk Lr Lc Li Scc desc 1),
    hstep.1, hstep.2.1, widthList_length P h, teleWeights_widthList_prod P h, hstep.2.2.1,
    fun {κ} _ _ f hf {U} hU Ψ hΨ {Kc} _ _ E hE =>
      lemma61_controls_preserve P hl h Lr Lc Li Scc htop hhk desc cs (fun i => (hcs i).2.1)
        f hf hU Ψ hΨ E hE,
    ?_, ?_, ?_⟩
  · rw [← hHn_eq]; exact hstep.2.2.2.1
  · rw [← hHn_eq]; exact hstep.2.2.2.2.2.1
  · rw [← hHn_eq]; exact hstep.2.2.2.2.2.2

end Controls

end Level

end Graded
