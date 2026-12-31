import GradedSynthesis.Closures.RecursiveUniform.RecursiveBlockEncoding

/-! # The recursive step, with literal dimensions and a single circuit for both bounds -/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192

namespace Graded.RecursiveBlock

open Logical Prog Node

set_option maxHeartbeats 500000 in
/-- Lemmas 4.1 and 4.2 for the dimensions themselves. The template is fixed before
the child array and selectors. Apart from the three uses of each selector it consists of
elementary gates, so it is an elementary circuit for every elementary choice of the selectors.
Only the final inequality needs a small norm. -/
theorem lemmas31_32_uniform (D b s : ℕ)
    (hD : ∃ d : ℕ, D = 2 ^ d) (hb : ∃ e : ℕ, b = 2 ^ e)
    (hs : ∃ h : ℕ, s = 2 ^ h) (hsD : s ≤ D) :
    ∃ h j bexp : ℕ, D = 2 ^ (h + j) ∧ b = 2 ^ bexp ∧ s = 2 ^ h ∧
    Fintype.card (Sec2.Col h) = s ∧
    (∀ t₁ t₂ : Sec2.Col h, t₁ ≠ t₂ → Disjoint (colourSet h j t₁) (colourSet h j t₂)) ∧
    Finset.univ.biUnion (colourSet h j) = Finset.univ ∧
    (∀ t : Sec2.Col h, (colourSet h j t).card = D ^ 2 / s) ∧
    ∀ (CW : Type) [Fintype CW] [DecidableEq CW]
      (Tsel : Sec2.Col h → Type) [∀ t, Fintype (Tsel t)] [∀ t, DecidableEq (Tsel t)],
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T)
      (build : Selectors (SelPort h j CW (Fin bexp)) Tsel → Circ (NW4 h j CW (Fin bexp) ⊕ T)),
    UniformBuilt build (fun _ => 3) ∧
    (∀ z : Selectors (SelPort h j CW (Fin bexp)) Tsel, (∀ t, (z t).Elem) → (build z).Elem) ∧
    ∀ u : SelectionInput j CW (Fin bexp) Tsel,
      let sh := oneStepShape bexp h j
      let enc0 := stdEnc0 bexp h j
      let encB := stdEncB bexp h j
      let grp : Fin (sh.R 0) → Sec2.Col h := fun i => grpB ((encB 0).symm i)
      let C : Sec5.Cell sh 0 → Sec5.Mat sh 0 := fun pr =>
        toIx enc0 encB 0 (Cb u.V ((encB 0).symm pr.1) ((encB 0).symm pr.2))
      let Ahat := (((s : ℝ) / (4 * D) : ℝ) : ℂ) • Sec5.asm C
      let κ := D / s
      let B := ((1 / (2 * κ) : ℝ) : ℂ) • Sec5.asm C
      let r := (Nat.log 2 s : ℝ) + 1
      let K := toIx enc0 encB 1 ((J4 : Matrix (Bits (NW4 h j CW (Fin bexp)))
        (Bits (DW bexp (fun _ => h) (fun _ => j) 1)) ℂ)ᴴ * nodeG4 u.V 1 1 * J4)
      Implements (build u.calls) (cleanEmb (NW4 h j CW (Fin bexp)) T) (nodeG4 u.V 1 1) ∧
      BuiltFrom u.calls (build u.calls) (fun _ => 3) ∧
      B = (2 : ℂ) • Ahat ∧ K = Sec2.Gmap (Sec2.nodeCol grp) B ∧
      K = Sec2.Gmap (Sec2.nodeCol grp) ((2 : ℂ) • Ahat) ∧
      (4 * r * ‖Ahat‖ ≤ 1 / 2 →
        ‖K - Ahat‖ ≤ 256 / 105 * r ^ 4 * (2 * ‖Ahat‖) ^ 5) := by
  obtain ⟨d, rfl⟩ := hD
  obtain ⟨bexp, rfl⟩ := hb
  obtain ⟨h, rfl⟩ := hs
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.pow_le_pow_iff_right (by norm_num)).1 hsD)
  refine ⟨h, j, bexp, rfl, rfl, rfl, ?_, fun _ _ hn => colourSet_disjoint h j hn,
    colourSet_biUnion h j, ?_, ?_⟩
  · simp [Sec2.Col]
  · intro t
    rw [← two_pow_mul_colourSet_card h j t, Nat.mul_div_cancel_left _ (Nat.two_pow_pos h)]
  intro CW _ _ Tsel _ _
  obtain ⟨T, fT, dT, build, hu, hel, hi⟩ :=
    uniform_recursive_node (j := j) (CW := CW) (CD := Fin bexp) (Tsel := Tsel)
  refine ⟨T, fT, dT, build, hu, hel, ?_⟩
  intro u
  dsimp only
  refine ⟨hi u, hu.plug u.calls, ?_⟩
  have hκ : 2 ^ (h + j) / 2 ^ h = (2 : ℕ) ^ j := by
    rw [pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos h)]
  rw [hκ, Nat.log_pow (by norm_num)]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hK⟩ := lemma32_exact_recursive u.V u.hV u.calls u.spec
  have hscale : ((1 / (2 * 2 ^ j) : ℝ) : ℂ) =
      2 * (((2 : ℝ) ^ h / (4 * 2 ^ (h + j)) : ℝ) : ℂ) := by
    push_cast
    rw [pow_add]
    field_simp
    ring
  refine ⟨by rw [smul_smul, hscale], ?_, ?_, ?_⟩
  · rw [hscale, ← smul_smul]
    exact hK
  · exact hK
  · intro hsmall
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hbound⟩ :=
      lemma31_recursive_block_encoding u.V u.hV u.calls u.spec hsmall
    exact hbound

/-! ## Supplying the colour selectors from one selector on the whole array -/

/-- A full binary address consists of the XOR colour and the within-colour address. -/
noncomputable def arrayEquiv (h j : ℕ) :
    Sec2.Col h × Bits (Fin (h + 2 * j)) ≃ Bits (FW h j) × Bits (FW h j) :=
  Equiv.ofBijective (fun ta => (labelEquiv h j ta.1 ta.2).val) (by
    constructor
    · rintro ⟨t, a⟩ ⟨v, b⟩ he
      change (labelEquiv h j t a).val = (labelEquiv h j v b).val at he
      have ht := (labelEquiv h j t a).property
      rw [he] at ht
      have hv := (labelEquiv h j v b).property
      have : t = v := ((mem_colourSet h j).1 ht).symm.trans ((mem_colourSet h j).1 hv)
      subst v
      exact Prod.ext rfl ((labelEquiv h j t).injective (Subtype.ext he))
    · rintro ⟨p, r⟩
      let t := colOf p r
      let q : {pr // pr ∈ colourSet h j t} := ⟨(p, r), (mem_colourSet h j).2 rfl⟩
      exact ⟨(t, (labelEquiv h j t).symm q),
        congrArg Subtype.val ((labelEquiv h j t).apply_symm_apply q)⟩)

section WholeArray

variable {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- A binary selector on all D² cells with mode, colour and within-colour labels. -/
abbrev ArrayPort (h j : ℕ) (CW CD : Type) :=
  Fin 2 ⊕ (Fin h ⊕ (Fin (h + 2 * j) ⊕ (CW ⊕ CD)))

noncomputable def arraySelect (V : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) :
    Op (ArrayPort h j CW CD) :=
  selOpG fun μ => selOpG fun t => selOpG fun a =>
    let pr := arrayEquiv h j (t, a)
    modeOp (V pr.1 pr.2) μ

/-- The full selector is block diagonal in the colour even in the adjoint mode. -/
theorem arraySelect_eq (V : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) :
    arraySelect V =
      selOpG fun μ => selOpG fun t => modeOp (selectOp (colourProgs V t)) μ := by
  unfold arraySelect
  refine congrArg selOpG (funext fun μ => congrArg selOpG (funext fun t => ?_))
  ext z z'
  rw [modeOp_selectOp_apply]
  rfl

/-- The full selector can be restricted to one colour by computing its constant
colour bits, applying the selector once, and uncomputing those bits. The added gates are
elementary, so the restricted circuit is elementary if the full selector is. -/
theorem restrict_array_selector
    (V : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    {T : Type} [Fintype T] [DecidableEq T] (c : Circ (ArrayPort h j CW CD ⊕ T))
    (hc : Implements c (cleanEmb (ArrayPort h j CW CD) T) (arraySelect V)) (t : Sec2.Col h) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
      (f : Selectors (ArrayPort h j CW CD) (fun _ : Sec2.Col h => T) →
        Circ (SelPort h j CW CD ⊕ S)),
      UniformBuilt f (fun v => if v = t then 1 else 0) ∧
      (∀ z : Selectors (ArrayPort h j CW CD) (fun _ : Sec2.Col h => T),
        (∀ v, (z v).Elem) → (f z).Elem) ∧
      Implements (f (fun _ => c)) (cleanEmb (SelPort h j CW CD) S)
        (modeSelect (colourProgs V t)) := by
  rw [arraySelect_eq, implements_iff_transfers] at hc
  let s : Unit → Selectors (ArrayPort h j CW CD) (fun _ : Sec2.Col h => T) := fun _ _ => c
  let w : WCons s (Fin 2) (Fin h ⊕ (Fin (h + 2 * j) ⊕ (CW ⊕ CD)))
      (fun _ μ => selOpG fun v => modeOp (selectOp (colourProgs V v)) μ)
      (fun v => if v = t then 1 else 0) :=
    ⟨T, inferInstance, inferInstance, fun z => z t, fun _ => hc, .call t⟩
  let inp : Empty → SelPort h j CW CD := Empty.elim
  let pick : Fin h → Bits Empty → Bool := fun k _ => t k
  let res := WCons.computedR (mloadI inp pick) (fun g hg => mload_classical _ _ g hg)
    (fun _ _ => t) (fun y => by rw [mloadI_clean]) w (fun _ _ _ _ _ _ => rfl)
  exact ⟨res.T, res.fT, res.dT, res.c, res.built, res.built.elem,
    implements_iff_transfers.2 (res.tr ())⟩

/-- A single whole-array selector supplies the precise input consumed by the uniform
theorem. The child array is unchanged, and the selectors of the colours are elementary circuits
if the whole-array selector is one. -/
theorem selectionInput_of_array
    (V : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (hV : ∀ p r, V p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    {T : Type} [Fintype T] [DecidableEq T] (c : Circ (ArrayPort h j CW CD ⊕ T))
    (hc : Implements c (cleanEmb (ArrayPort h j CW CD) T) (arraySelect V)) :
    ∃ (Tsel : Sec2.Col h → Type) (_ : ∀ t, Fintype (Tsel t)) (_ : ∀ t, DecidableEq (Tsel t))
      (u : SelectionInput j CW CD Tsel), u.V = V ∧ (c.Elem → ∀ t, (u.calls t).Elem) := by
  choose S fS dS f hf using restrict_array_selector V c hc
  exact ⟨S, fS, dS, ⟨V, hV, fun t => f t (fun _ => c), fun t => (hf t).2.2⟩, rfl,
    fun h t => (hf t).2.1 _ fun _ => h⟩

end WholeArray

end Graded.RecursiveBlock
