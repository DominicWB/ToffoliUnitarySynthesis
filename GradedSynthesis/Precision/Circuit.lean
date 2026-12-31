import GradedSynthesis.Precision.Block
import GradedSynthesis.Sec11.Uni.ReflGadget

/-!
# The amplified word as one elementary circuit (Section 9.3)

The persistent wires are those of `Precision/Block.lean`; the temporaries are those of the
selection circuit, of the two-coin preparation and of the reflection.

* `cS`, `cSA`: the selection `S` and its adjoint, from one selection circuit for the forward,
  adjoint and disabled modes. The adjoint exchanges the two mode bits around the selection, so
  that `cSA` implements `Sᴴ` exactly on the whole persistent space (`SF_conjTranspose`).
* `cV`, `cVA`: `R ; S ; R†` and `R ; S† ; R†`, implementing `V = R† S R` and `Vᴴ`.
* `cRefl`: the reflection `I − 2JJ†` about zero persistent work on the whole data space.
* `cAmp`: `cV` followed by `1608` rounds of `cRefl ; cVA ; cRefl ; cV ; −1`. Under the hypotheses of `implements_cAmp` it implements
  `OddAmp.oddAmp 1608 V J`: `3217` selection calls and `3216` reflections (`implements_cAmp`).
-/

open Matrix

-- The persistent and temporary wires are nested sums; their instances exceed the default size.
set_option synthInstance.maxSize 1024

namespace Graded

namespace Amp

open Coins Block Precision Circ

/-! ### Gate lists on the persistent wires -/

section Pers

variable {D : Type} [DecidableEq D] {w k : ℕ}

/-- The first coin, the second coin and the mode bits as persistent wires. -/
abbrev c0 : PB D w k := pW (Sum.inr 0)
abbrev c1 : PB D w k := pW (Sum.inr 1)
abbrev m0 : PB D w k := mW 0
abbrev m1 : PB D w k := mW 1

/-- Toggle the forward mode bit by `z₀ ∨ z₁`. -/
def orG : List (Gate (PB D w k)) :=
  [Gate.x c0, Gate.x c1, Gate.toffoli c0 c1 m0, Gate.x m0, Gate.x c0, Gate.x c1]

/-- Toggle the failure flag by `¬z₀ ∧ ¬z₁`. -/
def flagG : List (Gate (PB D w k)) :=
  [Gate.x c0, Gate.x c1, Gate.toffoli c0 c1 fW, Gate.x c0, Gate.x c1]

/-- Exchange the two mode bits. -/
def swapG : List (Gate (PB D w k)) := [Gate.cnot m0 m1, Gate.cnot m1 m0, Gate.cnot m0 m1]

/-- Exchange of the two mode bits as a basis map. -/
def swapFn (y : Bits (PB D w k)) : Bits (PB D w k) :=
  Function.update (Function.update y m0 (y m1)) m1 (y m0)

lemma listFn_orG : Circ.listFn (orG (D := D) (w := w) (k := k)) = orFn := by
  funext y v
  simp only [orG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn, xFun,
    tofFun, orFn]
  by_cases hv0 : v = c0
  · subst hv0; simp
  by_cases hv1 : v = c1
  · subst hv1; simp
  by_cases hm : v = m0
  · subst hm
    simp
    cases y c0 <;> cases y c1 <;> simp
  · simp [hv0, hv1, hm]

lemma listFn_flagG : Circ.listFn (flagG (D := D) (w := w) (k := k)) = flagFn := by
  funext y v
  simp only [flagG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn, xFun,
    tofFun, flagFn]
  by_cases hv0 : v = c0
  · subst hv0; simp
  by_cases hv1 : v = c1
  · subst hv1; simp
  by_cases hf : v = fW
  · subst hf
    simp
  · simp [hv0, hv1, hf]

lemma listFn_swapG : Circ.listFn (swapG (D := D) (w := w) (k := k)) = swapFn := by
  funext y v
  simp only [swapG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn,
    cnotFun, swapFn]
  by_cases h0 : v = m0
  · subst h0
    simp
    cases y m0 <;> cases y m1 <;> simp
  by_cases h1 : v = m1
  · subst h1
    simp
  · simp [h0, h1]

omit [DecidableEq D] in
lemma orG_classical : ∀ g ∈ (orG : List (Gate (PB D w k))), Circ.Classical g := by
  simp [orG, Circ.Classical]

omit [DecidableEq D] in
lemma flagG_classical : ∀ g ∈ (flagG : List (Gate (PB D w k))), Circ.Classical g := by
  simp [flagG, Circ.Classical]

omit [DecidableEq D] in
lemma swapG_classical : ∀ g ∈ (swapG : List (Gate (PB D w k))), Circ.Classical g := by
  simp [swapG, Circ.Classical]

variable [Fintype D]

lemma listOp_orG : Circ.listOp (orG : List (Gate (PB D w k))) = bemb orFn := by
  rw [Circ.listOp_classical _ orG_classical, listFn_orG]
  rfl

lemma listOp_flagG : Circ.listOp (flagG : List (Gate (PB D w k))) = bemb flagFn := by
  rw [Circ.listOp_classical _ flagG_classical, listFn_flagG]
  rfl

lemma listOp_swapG : Circ.listOp (swapG : List (Gate (PB D w k))) = bemb swapFn := by
  rw [Circ.listOp_classical _ swapG_classical, listFn_swapG]
  rfl

omit [Fintype D] in
lemma swapFn_involutive : Function.Involutive (swapFn (D := D) (w := w) (k := k)) := by
  intro y
  funext v
  simp only [swapFn]
  by_cases h0 : v = m0
  · subst h0; simp
  by_cases h1 : v = m1
  · subst h1; simp
  · simp [Function.update_of_ne h0, Function.update_of_ne h1]

/-! ### The adjoint of the selection -/

/-- Exchange of the two mode bits. -/
def swapMu (μ : Bits (Fin 2)) : Bits (Fin 2) := fun i => if i = 0 then μ 1 else μ 0

lemma modeOp_conjTranspose {R : Type*} [Fintype R] [DecidableEq R] (X : Op R)
    (μ : Bits (Fin 2)) : (modeOp X μ)ᴴ = modeOp X (swapMu μ) := by
  have e0 : swapMu μ 0 = μ 1 := rfl
  have e1 : swapMu μ 1 = μ 0 := rfl
  simp only [modeOp, e0, e1]
  rcases Bool.eq_false_or_eq_true (μ 0) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (μ 1) with h1 | h1 <;>
    simp [h0, h1]

omit [DecidableEq D] in
lemma bemb_conjTranspose_invol {φ : Bits (PB D w k) → Bits (PB D w k)}
    (hφ : Function.Involutive φ) : (bemb φ)ᴴ = bemb φ := by
  ext x y
  simp only [conjTranspose_apply, bemb_apply]
  by_cases h : x = φ y
  · rw [if_pos h, if_pos (by rw [h, hφ]), star_one]
  · rw [if_neg h, if_neg (fun e => h (by rw [e, hφ])), star_zero]

omit [Fintype D] in
lemma swapFn_pW (y : Bits (PB D w k)) (p : Pers k) : swapFn y (pW p) = y (pW p) := by
  simp [swapFn]

omit [Fintype D] in
lemma swapFn_fW (y : Bits (PB D w k)) : swapFn y fW = y fW := by
  simp [swapFn]

omit [Fintype D] in
lemma modes_swapFn (y : Bits (PB D w k)) : modes (swapFn y) = swapMu (modes y) := by
  funext m
  fin_cases m <;> simp [modes, swapFn, swapMu]

omit [Fintype D] in
lemma labs_swapFn (y : Bits (PB D w k)) : labs (swapFn y) = labs y := by
  funext l
  simp only [labs]
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨i, rfl⟩ <;> simp [swapFn]

omit [Fintype D] in
lemma dws_swapFn (y : Bits (PB D w k)) : dws (swapFn y) = dws y := by
  funext e
  rcases e with d | j <;> simp [dws, swapFn]

omit [Fintype D] in
lemma swapMu_injective : Function.Injective swapMu := by
  intro μ μ' h
  funext i
  fin_cases i
  · exact congrFun h 1
  · exact congrFun h 0

/-- **The adjoint selection**: exchanging the two mode bits around the selection gives its
adjoint on the whole persistent space. -/
lemma Sel_conjTranspose (W : Bits (Fin (k + 1)) → Op (D ⊕ Fin w)) :
    (Sel W)ᴴ = bemb swapFn * Sel W * bemb swapFn := by
  ext u v
  rw [mul_bemb_apply, bemb_mul_entry_of_inv swapFn_involutive swapFn_involutive,
    conjTranspose_apply, Sel_apply, Sel_apply, swapFn_pW, swapFn_pW, swapFn_fW, swapFn_fW,
    modes_swapFn, modes_swapFn, labs_swapFn, labs_swapFn, dws_swapFn, dws_swapFn]
  simp only [swapMu_injective.eq_iff]
  by_cases h1 : v (pW (Sum.inr 1)) = u (pW (Sum.inr 1)) ∧ v fW = u fW
  · have h1' : u (pW (Sum.inr 1)) = v (pW (Sum.inr 1)) ∧ u fW = v fW := ⟨h1.1.symm, h1.2.symm⟩
    rw [if_pos h1, if_pos h1']
    by_cases h2 : modes v = modes u ∧ labs v = labs u
    · have h2' : modes u = modes v ∧ labs u = labs v := ⟨h2.1.symm, h2.2.symm⟩
      rw [if_pos h2, if_pos h2', h2.1, h2.2, ← modeOp_conjTranspose, conjTranspose_apply]
    · have h2' : ¬(modes u = modes v ∧ labs u = labs v) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
      rw [if_neg h2, if_neg h2', star_zero]
  · have h1' : ¬(u (pW (Sum.inr 1)) = v (pW (Sum.inr 1)) ∧ u fW = v fW) :=
      fun h => h1 ⟨h.1.symm, h.2.symm⟩
    rw [if_neg h1, if_neg h1', star_zero]

/-- **The adjoint of `S`** on the whole persistent space. -/
lemma SF_conjTranspose (W : Bits (Fin (k + 1)) → Op (D ⊕ Fin w)) :
    (SF W)ᴴ = bemb orFn * bemb swapFn * Sel W * bemb swapFn * bemb orFn * bemb flagFn := by
  rw [SF, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, Sel_conjTranspose,
    bemb_conjTranspose_invol orFn_involutive, bemb_conjTranspose_invol flagFn_involutive]
  simp only [Matrix.mul_assoc]

end Pers

/-! ### Self-adjoint gate lists -/

section SelfAdj

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma gate_selfAdj_of_sq {g : Gate ι} (h : g.op * g.op = 1) : (g.op)ᴴ = g.op := by
  have hU : (g.op)ᴴ * g.op = 1 := g.op_conjTranspose_mul_self
  calc (g.op)ᴴ = (g.op)ᴴ * (g.op * g.op) := by rw [h, Matrix.mul_one]
    _ = (g.op)ᴴ * g.op * g.op := by rw [Matrix.mul_assoc]
    _ = g.op := by rw [hU, Matrix.one_mul]

lemma classical_op_sq {g : Gate ι} (hg : Circ.Classical g) : g.op * g.op = 1 := by
  rw [Gate.op_eq_mono g hg.isH, mono_mul_mono]
  have : (g.fn ∘ g.fn) = id := funext fun x => g.fn_involutive x
  rw [this]
  simp only [hg.ph, mul_one]
  exact mono_id_one

lemma h_op_sq (v : ι) : (Gate.h v).op * (Gate.h v).op = 1 := by
  rw [Gate.op_h, oneQ_mul, hadamardMat_mul_self, oneQ_one]

/-- A gate list of self-inverse gates, reversed, is the adjoint. -/
lemma listOp_reverse_eq {gs : List (Gate ι)} (h : ∀ g ∈ gs, g.op * g.op = 1) :
    Circ.listOp gs.reverse = (Circ.listOp gs)ᴴ := by
  induction gs with
  | nil => simp [Circ.listOp]
  | cons g gs ih =>
    rw [List.reverse_cons, Circ.listOp_append, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')),
      show Circ.listOp (g :: gs) = Circ.listOp gs * g.op from rfl, conjTranspose_mul,
      gate_selfAdj_of_sq (h g List.mem_cons_self)]
    simp [Circ.listOp]

end SelfAdj

/-! ### The adjoint of the two-coin preparation -/

lemma leaf_gates {k : ℕ} (w : CW k) : ∀ g ∈ leaf w, (Gate.op g) * (Gate.op g) = 1 := by
  intro g hg
  simp only [leaf, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact classical_op_sq (cswaps_classical w g hg)
  · simp only [Circ.hLayer, List.mem_map] at hg
    obtain ⟨v, -, rfl⟩ := hg
    exact h_op_sq v
  · exact classical_op_sq (cswaps_classical w g hg)

lemma tree_gates {k : ℕ} : ∀ (h : ℕ) (hh : h ≤ k) (w : CW k), ∀ g ∈ tree h hh w,
    (Gate.op g) * (Gate.op g) = 1
  | 0, hh, w => by
    rw [tree]
    exact leaf_gates w
  | h + 1, hh, w => by
    intro g hg
    simp only [tree, List.mem_append, List.mem_singleton] at hg
    rcases hg with ((((hg | hg) | rfl) | hg) | rfl) | hg
    · exact tree_gates h _ w g hg
    · exact classical_op_sq (zflip_classical w _ g hg)
    · exact classical_op_sq trivial
    · exact tree_gates h _ _ g hg
    · exact classical_op_sq trivial
    · exact classical_op_sq (zflip_classical w _ g hg)

lemma prep_gates (k : ℕ) : ∀ g ∈ prep k, (Gate.op g) * (Gate.op g) = 1 := by
  intro g hg
  simp only [prep, bellPrep, List.mem_append, List.mem_cons, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | (hg | rfl | rfl) | rfl
  · exact classical_op_sq trivial
  · exact h_op_sq _
  · exact classical_op_sq trivial
  · exact tree_gates k le_rfl eT g hg
  · exact classical_op_sq trivial
  · exact h_op_sq _
  · exact classical_op_sq trivial

/-- Adjoint of an intertwining unitary. -/
lemma intertwine_conjTranspose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {M : Matrix m m ℂ} (hM : M ∈ Matrix.unitaryGroup m ℂ) {E : Matrix m n ℂ}
    (hE : Eᴴ * E = 1) {Mc : Matrix n n ℂ} (h : M * E = E * Mc) : Mᴴ * E = E * Mcᴴ := by
  have hMM : Mᴴ * M = 1 := (Matrix.mem_unitaryGroup_iff').1 hM
  have hcc : Mcᴴ * Mc = 1 := by
    calc Mcᴴ * Mc = (E * Mc)ᴴ * (E * Mc) := by
          rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul]
      _ = (M * E)ᴴ * (M * E) := by rw [h]
      _ = 1 := by
          rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hMM, Matrix.one_mul, hE]
  have hcc' : Mc * Mcᴴ = 1 := mul_eq_one_comm.1 hcc
  calc Mᴴ * E = Mᴴ * E * (Mc * Mcᴴ) := by rw [hcc', Matrix.mul_one]
    _ = Mᴴ * (M * E) * Mcᴴ := by rw [h]; simp only [Matrix.mul_assoc]
    _ = E * Mcᴴ := by rw [← Matrix.mul_assoc, hMM, Matrix.one_mul]

lemma listOp_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (gs : List (Gate ι)) :
    Circ.listOp gs ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
  induction gs with
  | nil => exact one_mem _
  | cons g gs ih => exact mul_mem ih g.op_mem_unitaryGroup

/-- **The reversed preparation implements `R†`** with clean temporaries on arbitrary persistent
inputs. -/
theorem prepA_implements (k : ℕ) :
    Implements (Circ.ofList (prep k).reverse) (Ec k) (Rlog k)ᴴ := by
  apply implements_of_recs (Circ.recs_ofList _)
  rw [listOp_reverse_eq (prep_gates k)]
  exact intertwine_conjTranspose (listOp_mem_unitary _) (cleanEmb_isometry _ _) prep_mul_Ec

/-! ### The global layout -/

section Global

variable {D : Type} [Fintype D] [DecidableEq D] {w k t : ℕ}

/-- The wires tested by the reflection besides the flag: work, index and coins, and modes. -/
def restW : List (PB D w k) :=
  (List.finRange w).map wW ++ (List.finRange k).map (fun i => pW (Sum.inl i)) ++
    [pW (Sum.inr 0), pW (Sum.inr 1), mW 0, mW 1]

omit [Fintype D] [DecidableEq D] in
lemma length_restW : (restW : List (PB D w k)).length = w + k + 4 := by
  simp [restW]
  ring

omit [Fintype D] [DecidableEq D] in
lemma restW_ne_nil : (restW : List (PB D w k)) ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [length_restW] at this
  simp at this

omit [Fintype D] [DecidableEq D] in
lemma mem_restW (v : PB D w k) : v ∈ (fW :: restW : List (PB D w k)) ↔ ∀ d : D, v ≠ dW d := by
  constructor
  · intro hv d hd
    subst hd
    simp [restW] at hv
  · intro hv
    rcases v with d | j | (i | c) | (m | f)
    · exact absurd rfl (hv d)
    · simp [restW]
    · simp [restW]
    · fin_cases c <;> simp [restW]
    · fin_cases m <;> simp [restW]
    · fin_cases f
      simp

omit [Fintype D] [DecidableEq D] in
lemma tested_nodup : (fW :: restW : List (PB D w k)).Nodup := by
  simp only [restW, List.nodup_cons, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  refine ⟨by simp, ?_⟩
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨(List.nodup_finRange w).map (fun a b h => by simpa using h),
    (List.nodup_finRange k).map (fun a b h => by simpa using h), by simp⟩, by simp, by simp⟩

/-- Temporaries: those of the selection, of the two-coin preparation and of the reflection. -/
abbrev TG (D : Type) (w k t : ℕ) := Fin t ⊕ (Tmp k ⊕ Fin (restW (D := D) (w := w) (k := k)).length)

/-- All wires of the amplified circuit. -/
abbrev GW (D : Type) (w k t : ℕ) := PB D w k ⊕ TG D w k t

/-- The selection circuit in the layout. -/
def fSel : (Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))) ⊕ Fin t → GW D w k t :=
  Sum.elim (fun p => Sum.inl (hSel p)) fun j => Sum.inr (Sum.inl j)

/-- The two-coin preparation in the layout. -/
def fPrep : CW k → GW D w k t :=
  Sum.elim (fun p => Sum.inl (pW p)) fun j => Sum.inr (Sum.inr (Sum.inl j))

/-- The reflection gadget in the layout. -/
def fRefl : PB D w k ⊕ Fin (restW (D := D) (w := w) (k := k)).length → GW D w k t :=
  Sum.elim Sum.inl fun j => Sum.inr (Sum.inr (Sum.inr j))

omit [Fintype D] [DecidableEq D] in
lemma wc_sel : WireCompat (fSel (D := D) (w := w) (k := k) (t := t)) Sum.inl Sum.inl hSel where
  inj_f := by
    rintro (a | a) (b | b) h <;> simp only [fSel, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq] at h
    · rw [hSel_injective h]
    · rw [h]
  inj_i₁ := Sum.inl_injective
  inj_i₂ := Sum.inl_injective
  inj_h := hSel_injective
  comm := fun _ => rfl
  temp := by
    rintro (a | a) ha
    · exact absurd ⟨a, rfl⟩ ha
    · rintro ⟨q, hq⟩
      simp [fSel] at hq

omit [Fintype D] [DecidableEq D] in
lemma wc_prep : WireCompat (fPrep (D := D) (w := w) (k := k) (t := t)) Sum.inl Sum.inl
    (pW : Pers k → PB D w k) where
  inj_f := by
    rintro (a | a) (b | b) h <;> simp only [fPrep, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq] at h
    · rw [h]
    · rw [h]
  inj_i₁ := Sum.inl_injective
  inj_i₂ := Sum.inl_injective
  inj_h := pW_injective
  comm := fun _ => rfl
  temp := by
    rintro (a | a) ha
    · exact absurd ⟨a, rfl⟩ ha
    · rintro ⟨q, hq⟩
      simp [fPrep] at hq

omit [Fintype D] [DecidableEq D] in
lemma wc_refl : WireCompat (fRefl (D := D) (w := w) (k := k) (t := t)) Sum.inl Sum.inl id where
  inj_f := by
    rintro (a | a) (b | b) h <;> simp only [fRefl, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq] at h
    · rw [h]
    · rw [h]
  inj_i₁ := Sum.inl_injective
  inj_i₂ := Sum.inl_injective
  inj_h := Function.injective_id
  comm := fun _ => rfl
  temp := by
    rintro (a | a) ha
    · exact absurd ⟨a, rfl⟩ ha
    · rintro ⟨q, hq⟩
      simp [fRefl] at hq

omit [Fintype D] [DecidableEq D] in
lemma wc_pers : WireCompat (Sum.inl : PB D w k → GW D w k t) id Sum.inl id where
  inj_f := Sum.inl_injective
  inj_i₁ := Function.injective_id
  inj_i₂ := Sum.inl_injective
  inj_h := Function.injective_id
  comm := fun _ => rfl
  temp := fun a ha => absurd ⟨a, rfl⟩ ha

/-- The clean embedding of the persistent wires. -/
noncomputable abbrev EG (D : Type) [Fintype D] [DecidableEq D] (w k t : ℕ) :=
  cleanEmb (PB D w k) (TG D w k t)

/-- A gate list on the persistent wires. -/
def pers (gs : List (Gate (PB D w k))) : Circ (GW D w k t) := (Circ.ofList gs).map Sum.inl

lemma implements_pers (gs : List (Gate (PB D w k))) :
    Implements (pers (t := t) gs) (EG D w k t) (Circ.listOp gs) := by
  have h0 : Implements (Circ.ofList gs) (bemb (zeroExt (id : PB D w k → PB D w k)))
      (Circ.listOp gs) := by
    apply implements_of_recs (Circ.recs_ofList _)
    rw [bemb_zeroExt_id, Matrix.mul_one, Matrix.one_mul]
  have := h0.map (wc_pers (t := t))
  rw [liftOp_id, ← cleanEmb_eq] at this
  exact this

lemma implements_prepG :
    Implements ((Circ.ofList (prep k)).map (fPrep (D := D) (w := w) (t := t))) (EG D w k t)
      (liftOp pW (Rlog k)) := by
  have h0 := prep_implements (k := k)
  rw [Ec, cleanEmb_eq] at h0
  have := h0.map (wc_prep (D := D) (w := w) (t := t))
  rwa [← cleanEmb_eq] at this

lemma implements_prepAG :
    Implements ((Circ.ofList (prep k).reverse).map (fPrep (D := D) (w := w) (t := t)))
      (EG D w k t) (liftOp pW (Rlog k))ᴴ := by
  have h0 := prepA_implements k
  rw [Ec, cleanEmb_eq] at h0
  have := h0.map (wc_prep (D := D) (w := w) (t := t))
  rwa [← cleanEmb_eq, liftOp_conjTranspose pW_injective] at this

lemma implements_selG {W : Bits (Fin (k + 1)) → Op (D ⊕ Fin w)}
    {cs : Circ ((Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))) ⊕ Fin t)}
    (hcs : Implements cs (cleanEmb (Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))) (Fin t))
      (modeSelect W)) :
    Implements (cs.map fSel) (EG D w k t) (Sel W) := by
  rw [cleanEmb_eq] at hcs
  have := hcs.map (wc_sel (D := D) (w := w) (k := k) (t := t))
  rwa [← cleanEmb_eq] at this

/-! ### The reflection about zero persistent work -/

omit [Fintype D] [DecidableEq D] in
lemma jt_iff (y : Bits (PB D w k)) :
    (∃ a, y = jt (w := w) tz a) ↔ ∀ v ∈ (fW :: restW : List (PB D w k)), y v = false := by
  constructor
  · rintro ⟨a, rfl⟩ v hv
    rcases v with d | j | p | m | f
    · exact absurd rfl ((mem_restW _).1 hv d)
    · rfl
    · rfl
    · rfl
    · rfl
  · intro h
    refine ⟨fun d => y (dW d), ?_⟩
    funext v
    rcases v with d | j | p | m | f
    · rfl
    · exact h _ ((mem_restW _).2 (by simp))
    · exact h _ ((mem_restW _).2 (by simp))
    · exact h _ ((mem_restW _).2 (by simp))
    · exact h _ ((mem_restW _).2 (by simp))

/-- **The reflection gadget is the reflection about zero persistent work** on the whole data
space: `I − 2JJ†`. -/
lemma reflOp_eq_cleanRefl :
    ReflGadget.reflOp (fW :: restW : List (PB D w k)) = cleanRefl (Jt (D := D) (w := w) tz) := by
  ext y y'
  rw [cleanRefl, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  have hJJ : (Jt (D := D) (w := w) (tz (k := k)) * (Jt (D := D) (w := w) (tz (k := k)))ᴴ) y y' =
      if y = y' ∧ ∃ a, y = jt (w := w) tz a then 1 else 0 := by
    rw [Matrix.mul_apply]
    by_cases h : ∃ a, y = jt (w := w) tz a
    · obtain ⟨a, rfl⟩ := h
      rw [Finset.sum_eq_single a]
      · simp only [Jt]
        rw [bemb_apply, if_pos rfl, one_mul, conjTranspose_apply, bemb_apply]
        by_cases hy : y' = jt (w := w) tz a
        · rw [if_pos hy, star_one, if_pos ⟨hy.symm, a, rfl⟩]
        · rw [if_neg hy, star_zero, if_neg (fun h' => hy h'.1.symm)]
      · intro b _ hb
        simp only [bemb_apply]
        rw [if_neg]
        · simp
        · intro e
          apply hb
          funext d
          exact (congrFun e (dW d)).symm
      · simp
    · rw [if_neg (fun h' => h h'.2)]
      apply Finset.sum_eq_zero
      intro b _
      simp only [bemb_apply]
      rw [if_neg (fun e => h ⟨b, e⟩), zero_mul]
  rw [hJJ]
  simp only [ReflGadget.reflOp, mono_apply, id]
  by_cases hyy : y = y'
  · subst hyy
    simp only [if_true, true_and]
    by_cases hz : ∃ a, y = jt (w := w) tz a
    · have hall : ((fW :: restW : List (PB D w k)).all fun v => !y v) = true := by
        rw [List.all_eq_true]
        intro v hv
        simp [(jt_iff y).1 hz v hv]
      rw [if_pos hall, if_pos hz]
      norm_num
    · have hall : ¬((fW :: restW : List (PB D w k)).all fun v => !y v) = true := by
        rw [List.all_eq_true]
        intro h'
        apply hz
        rw [jt_iff]
        intro v hv
        simpa using h' v hv
      rw [if_neg hall, if_neg hz]
      norm_num
  · have hn : ¬(y = y' ∧ ∃ a, y = jt (w := w) tz a) := fun h' => hyy h'.1
    rw [if_neg hn, if_neg hyy]
    simp [hyy]

/-! ### The circuits -/

variable {W : Bits (Fin (k + 1)) → Op (D ⊕ Fin w)}
  (cs : Circ ((Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))) ⊕ Fin t))

/-- **The selection `S`**: mode bit from the coins, selection, uncompute, flag. -/
def cS : Circ (GW D w k t) :=
  (pers orG).seq ((cs.map fSel).seq ((pers orG).seq (pers flagG)))

/-- **The adjoint selection**: flag, mode bit, exchange of the mode bits, selection, exchange,
uncompute. -/
def cSA : Circ (GW D w k t) :=
  (pers flagG).seq ((pers orG).seq ((pers swapG).seq ((cs.map fSel).seq
    ((pers swapG).seq (pers orG)))))

/-- The two-coin preparation `R` and its reverse `R†`. -/
def cPrep : Circ (GW D w k t) := (Circ.ofList (prep k)).map fPrep

def cPrepA : Circ (GW D w k t) := (Circ.ofList (prep k).reverse).map fPrep

/-- **`V = R† S R`** and its adjoint. -/
def cV : Circ (GW D w k t) := cPrep.seq ((cS cs).seq cPrepA)

def cVA : Circ (GW D w k t) := cPrep.seq ((cSA cs).seq cPrepA)

/-- The reflection about zero persistent work. -/
def cRefl : Circ (GW D w k t) :=
  (Circ.ofList (ReflGadget.gadget fW restW restW_ne_nil)).map fRefl

/-- The global sign. -/
def cNeg : Circ (GW D w k t) := Circ.ofList (negGadget (Sum.inl fW))

/-- One round of the amplified word: `−V R Vᴴ R` (applied right to left). -/
def body : Circ (GW D w k t) := cRefl.seq ((cVA cs).seq (cRefl.seq ((cV cs).seq cNeg)))

/-- `n` repetitions of a circuit. -/
def loop {ι : Type*} (c : Circ ι) : ℕ → Circ ι
  | 0 => Circ.stop
  | n + 1 => c.seq (loop c n)

/-- **The amplified word** with `r = 3217`: `3217` calls of `V` or `Vᴴ` and `3216` reflections. -/
def cAmp : Circ (GW D w k t) := (cV cs).seq (loop (body cs) 1608)

/-- The logical operator `V = R† S R`. -/
noncomputable def Vop (W : Bits (Fin (k + 1)) → Op (D ⊕ Fin w)) : Op (PB D w k) :=
  (liftOp pW (Rlog k))ᴴ * SF W * liftOp pW (Rlog k)

variable {cs}

lemma implements_cS (hcs : Implements cs (cleanEmb (Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))) (Fin t))
    (modeSelect W)) : Implements (cS cs) (EG D w k t) (SF W) := by
  have h := (implements_pers (t := t) orG).seq ((implements_selG hcs).seq
    ((implements_pers (t := t) orG).seq (implements_pers (t := t) flagG)))
  rwa [listOp_orG, listOp_flagG] at h

lemma implements_cSA (hcs : Implements cs (cleanEmb (Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))) (Fin t))
    (modeSelect W)) : Implements (cSA cs) (EG D w k t) (SF W)ᴴ := by
  have h := (implements_pers (t := t) flagG).seq ((implements_pers (t := t) orG).seq
    ((implements_pers (t := t) swapG).seq ((implements_selG hcs).seq
      ((implements_pers (t := t) swapG).seq (implements_pers (t := t) orG)))))
  rw [listOp_orG, listOp_flagG, listOp_swapG] at h
  rw [SF_conjTranspose]
  exact h

lemma implements_cV (hcs : Implements cs (cleanEmb (Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))) (Fin t))
    (modeSelect W)) : Implements (cV cs) (EG D w k t) (Vop W) :=
  implements_prepG.seq ((implements_cS hcs).seq implements_prepAG)

lemma implements_cVA (hcs : Implements cs (cleanEmb (Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))) (Fin t))
    (modeSelect W)) : Implements (cVA cs) (EG D w k t) (Vop W)ᴴ := by
  refine (implements_prepG.seq ((implements_cSA hcs).seq (implements_prepAG (t := t)))).congr_op ?_
  rw [Vop, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

lemma implements_cRefl :
    Implements (cRefl : Circ (GW D w k t)) (EG D w k t) (cleanRefl (Jt (D := D) (w := w) tz)) := by
  have h0 := ReflGadget.gadget_implements (fW : PB D w k) restW restW_ne_nil tested_nodup
  have := h0.map (wc_refl (D := D) (w := w) (k := k) (t := t))
  rw [liftOp_id, ← cleanEmb_eq, reflOp_eq_cleanRefl] at this
  exact this

lemma implements_cNeg : Implements (cNeg : Circ (GW D w k t)) (EG D w k t) (-1) :=
  negGadget_implements _ _

lemma implements_loop {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]
    {c : Circ ι} {E : Matrix (Bits ι) K ℂ} {B : Matrix K K ℂ} (hc : Implements c E B) :
    ∀ n, Implements (loop c n) E (B ^ n)
  | 0 => implements_of_recs (by rfl) (by simp)
  | n + 1 => by
    rw [pow_succ]
    exact hc.seq (implements_loop hc n)

/-- Given a circuit implementing `modeSelect W` on the clean embedding, **the amplified word implements the odd amplification of `V`** (Lemma 9.2 with `r = 3217`). -/
theorem implements_cAmp
    (hcs : Implements cs (cleanEmb (Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))) (Fin t))
      (modeSelect W)) :
    Implements (cAmp cs) (EG D w k t) (OddAmp.oddAmp 1608 (Vop W) (Jt (D := D) (w := w) tz)) := by
  have hb : Implements (body cs) (EG D w k t)
      ((-1 : ℂ) • (Vop W * cleanRefl (Jt (D := D) (w := w) tz) * (Vop W)ᴴ *
        cleanRefl (Jt (D := D) (w := w) tz))) := by
    refine (implements_cRefl.seq ((implements_cVA hcs).seq (implements_cRefl.seq
      ((implements_cV hcs).seq implements_cNeg)))).congr_op ?_
    rw [neg_one_smul, neg_one_mul]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
  exact (implements_cV hcs).seq (implements_loop hb 1608)

/-! ### Resources -/

lemma andChain_elem {ι : Type*} [DecidableEq ι] : ∀ (prev : ι) (ws as : List ι), prev ∉ ws →
    prev ∉ as → (∀ x ∈ ws, x ∉ as) → as.Nodup → ∀ g ∈ andChain prev ws as, g.Elem
  | _, [], _, _, _, _, _ => by intro g hg; cases ‹List _› <;> simp [andChain] at hg
  | _, _ :: _, [], _, _, _, _ => by intro g hg; simp [andChain] at hg
  | prev, w :: ws, a :: as, h1, h2, h3, h4 => by
    intro g hg
    simp only [andChain, List.mem_cons] at hg
    rcases hg with rfl | hg
    · refine ⟨fun e => h1 (e ▸ List.mem_cons_self), fun e => h2 (e ▸ List.mem_cons_self),
        fun e => h3 w List.mem_cons_self (e ▸ List.mem_cons_self)⟩
    · refine andChain_elem a ws as ?_ (List.nodup_cons.1 h4).1 ?_ (List.nodup_cons.1 h4).2 g hg
      · intro ha
        exact h3 a (List.mem_cons_of_mem _ ha) List.mem_cons_self
      · intro x hx hxa
        exact h3 x (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hxa)

omit [Fintype D] in
lemma gadget_elem : ∀ g ∈ ReflGadget.gadget (fW : PB D w k) restW restW_ne_nil, g.Elem := by
  have hnd := (List.nodup_cons.1 (tested_nodup (D := D) (w := w) (k := k)))
  have hfwd : ∀ g ∈ ReflGadget.fwd (fW : PB D w k) restW, g.Elem := by
    intro g hg
    simp only [ReflGadget.fwd, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨v, -, rfl⟩ | hg
    · trivial
    · refine andChain_elem _ _ _ ?_ ?_ ?_ ?_ g hg
      · simp only [List.mem_map, not_exists, not_and]
        intro x hx e
        exact hnd.1 (Sum.inl_injective e ▸ hx)
      · simp
      · simp
      · exact (List.nodup_finRange _).map Sum.inr_injective
  intro g hg
  simp only [ReflGadget.gadget, List.mem_append, List.mem_singleton, List.mem_reverse] at hg
  rcases hg with (hg | rfl) | hg
  · exact hfwd g hg
  · trivial
  · exact hfwd g hg

lemma tof_gadget : ((ReflGadget.gadget (fW : PB D w k) restW restW_ne_nil).map Gate.tof).sum =
    2 * (w + k + 4) := by
  have hc : ∀ (prev : PB D w k ⊕ Fin (restW (D := D) (w := w) (k := k)).length) ws as,
      ((andChain prev ws as).map Gate.tof).sum = (andChain prev ws as).length := by
    intro prev ws as
    induction ws generalizing prev as with
    | nil => cases as <;> simp [andChain]
    | cons x ws ih =>
      cases as with
      | nil => simp [andChain]
      | cons a as => simp [andChain, ih, Gate.tof, Nat.add_comm]
  have hX : ∀ l : List (PB D w k ⊕ Fin (restW (D := D) (w := w) (k := k)).length),
      ((l.map Gate.x).map Gate.tof).sum = 0 := by
    intro l
    have h0 : (Gate.tof ∘ Gate.x : (PB D w k ⊕ Fin (restW (D := D) (w := w) (k := k)).length) → ℕ) =
        fun _ => 0 := funext fun _ => rfl
    simp [h0]
  have hlen := length_andChain (Sum.inl (fW : PB D w k))
    ((restW : List (PB D w k)).map Sum.inl)
    ((List.finRange (restW (D := D) (w := w) (k := k)).length).map Sum.inr) (by simp)
  simp only [ReflGadget.gadget, ReflGadget.fwd, List.map_append, List.sum_append, List.map_reverse,
    List.sum_reverse, hX, hc, hlen, List.length_map, length_restW, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Gate.tof]
  ring

lemma length_gadget : (ReflGadget.gadget (fW : PB D w k) restW restW_ne_nil).length =
    4 * (w + k + 4) + 3 := by
  have hlen := length_andChain (Sum.inl (fW : PB D w k))
    ((restW : List (PB D w k)).map Sum.inl)
    ((List.finRange (restW (D := D) (w := w) (k := k)).length).map Sum.inr) (by simp)
  simp only [ReflGadget.gadget, ReflGadget.fwd, List.length_append, List.length_reverse,
    List.length_map, List.length_cons, hlen, length_restW, List.length_nil]
  ring

omit [Fintype D] [DecidableEq D] in
lemma elem_pers {gs : List (Gate (PB D w k))} (h : ∀ g ∈ gs, g.Elem) : (pers (t := t) gs).Elem :=
  (Circ.elem_ofList h).map Sum.inl_injective

omit [Fintype D] [DecidableEq D] in
lemma orG_elem : ∀ g ∈ (orG : List (Gate (PB D w k))), g.Elem := by
  simp [orG, Gate.Elem]

omit [Fintype D] [DecidableEq D] in
lemma flagG_elem : ∀ g ∈ (flagG : List (Gate (PB D w k))), g.Elem := by
  simp [flagG, Gate.Elem]

omit [Fintype D] [DecidableEq D] in
lemma swapG_elem : ∀ g ∈ (swapG : List (Gate (PB D w k))), g.Elem := by
  simp [swapG, Gate.Elem]

omit [Fintype D] [DecidableEq D] in
lemma elem_ofList_iff {ι : Type*} (gs : List (Gate ι)) :
    (Circ.ofList gs).Elem ↔ ∀ g ∈ gs, g.Elem := by
  induction gs with
  | nil => simp [Circ.ofList, Circ.Elem]
  | cons g gs ih => simp [Circ.ofList, Circ.Elem, ih]

omit [Fintype D] [DecidableEq D] in
lemma elem_cPrep : (cPrep : Circ (GW D w k t)).Elem :=
  prep_elem.map (wc_prep (D := D) (w := w) (k := k) (t := t)).inj_f

omit [Fintype D] [DecidableEq D] in
lemma elem_cPrepA : (cPrepA : Circ (GW D w k t)).Elem := by
  refine Circ.Elem.map ?_ (wc_prep (D := D) (w := w) (k := k) (t := t)).inj_f
  rw [elem_ofList_iff]
  intro g hg
  exact (elem_ofList_iff _).1 (prep_elem (k := k)) g (List.mem_reverse.1 hg)

omit [Fintype D] [DecidableEq D] in
lemma elem_cS (hcs : cs.Elem) : (cS cs).Elem :=
  (elem_pers orG_elem).seq ((hcs.map (wc_sel (D := D) (w := w) (k := k) (t := t)).inj_f).seq
    ((elem_pers orG_elem).seq (elem_pers flagG_elem)))

omit [Fintype D] [DecidableEq D] in
lemma elem_cSA (hcs : cs.Elem) : (cSA cs).Elem :=
  (elem_pers flagG_elem).seq ((elem_pers orG_elem).seq ((elem_pers swapG_elem).seq
    ((hcs.map (wc_sel (D := D) (w := w) (k := k) (t := t)).inj_f).seq
      ((elem_pers swapG_elem).seq (elem_pers orG_elem)))))

omit [Fintype D] [DecidableEq D] in
lemma elem_cV (hcs : cs.Elem) : (cV cs).Elem :=
  elem_cPrep.seq ((elem_cS hcs).seq elem_cPrepA)

omit [Fintype D] [DecidableEq D] in
lemma elem_cVA (hcs : cs.Elem) : (cVA cs).Elem :=
  elem_cPrep.seq ((elem_cSA hcs).seq elem_cPrepA)

omit [Fintype D] in
lemma elem_cRefl : (cRefl : Circ (GW D w k t)).Elem :=
  (Circ.elem_ofList gadget_elem).map (wc_refl (D := D) (w := w) (k := k) (t := t)).inj_f

omit [Fintype D] [DecidableEq D] in
lemma elem_cNeg : (cNeg : Circ (GW D w k t)).Elem :=
  Circ.elem_ofList (by simp [negGadget, Gate.Elem])

omit [Fintype D] [DecidableEq D] in
lemma elem_loop {ι : Type*} {c : Circ ι} (hc : c.Elem) : ∀ n, (loop c n).Elem
  | 0 => trivial
  | n + 1 => hc.seq (elem_loop hc n)

set_option linter.unusedSectionVars false in
/-- **If `cs.Elem`, the amplified word is an elementary circuit.** -/
theorem elem_cAmp (hcs : cs.Elem) : (cAmp cs).Elem :=
  (elem_cV hcs).seq (elem_loop (elem_cRefl.seq ((elem_cVA hcs).seq (elem_cRefl.seq
    ((elem_cV hcs).seq elem_cNeg)))) 1608)

omit [Fintype D] [DecidableEq D] in
lemma tofCount_loop {ι : Type*} (c : Circ ι) : ∀ n, (loop c n).tofCount = n * c.tofCount
  | 0 => by simp [loop, Circ.tofCount]
  | n + 1 => by rw [loop, Circ.tofCount_seq, tofCount_loop c n]; ring

omit [Fintype D] [DecidableEq D] in
lemma opCount_loop {ι : Type*} (c : Circ ι) : ∀ n, (loop c n).opCount = n * c.opCount
  | 0 => by simp [loop, Circ.opCount]
  | n + 1 => by rw [loop, Circ.opCount_seq, opCount_loop c n]; ring

omit [Fintype D] [DecidableEq D] in
lemma tofCount_pers (gs : List (Gate (PB D w k))) :
    (pers (t := t) gs).tofCount = (gs.map Gate.tof).sum := by
  rw [pers, Circ.tofCount_map, Circ.tofCount_ofList]

omit [Fintype D] [DecidableEq D] in
lemma opCount_pers (gs : List (Gate (PB D w k))) : (pers (t := t) gs).opCount = gs.length := by
  rw [pers, Circ.opCount_map, Circ.opCount_ofList]

omit [Fintype D] [DecidableEq D] in
lemma tofCount_cPrepA : (cPrepA : Circ (GW D w k t)).tofCount =
    (Circ.ofList (prep k)).tofCount := by
  rw [cPrepA, Circ.tofCount_map, Circ.tofCount_ofList, Circ.tofCount_ofList, List.map_reverse,
    List.sum_reverse]

/-- **Toffoli count of the amplified word**: `3217` selections with their preparations and mode
logic, and `3216` reflections. -/
theorem tofCount_cAmp : (cAmp cs).tofCount =
    3217 * (2 * (Circ.ofList (prep k)).tofCount + cs.tofCount + 3) + 3216 * (2 * (w + k + 4)) := by
  have hR : (cRefl : Circ (GW D w k t)).tofCount = 2 * (w + k + 4) := by
    rw [cRefl, Circ.tofCount_map, Circ.tofCount_ofList, tof_gadget]
  have hN : (cNeg : Circ (GW D w k t)).tofCount = 0 := by
    simp [cNeg, Circ.tofCount_ofList, negGadget, Gate.tof]
  simp only [cAmp, body, cV, cVA, cS, cSA, Circ.tofCount_seq, tofCount_loop, tofCount_pers,
    tofCount_cPrepA, cPrep, Circ.tofCount_map, hR, hN, orG, flagG, swapG, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Gate.tof]
  ring

/-- **Number of operations of the amplified word.** -/
theorem opCount_cAmp : (cAmp cs).opCount =
    3217 * (2 * (prep k).length + cs.opCount) + 1608 * (8 * (w + k + 4) + 50) + 17 := by
  have hR : (cRefl : Circ (GW D w k t)).opCount = 4 * (w + k + 4) + 3 := by
    rw [cRefl, Circ.opCount_map, Circ.opCount_ofList, length_gadget]
  have hN : (cNeg : Circ (GW D w k t)).opCount = 4 := by
    simp [cNeg, negGadget]
  simp only [cAmp, body, cV, cVA, cS, cSA, Circ.opCount_seq, opCount_loop, opCount_pers,
    cPrep, cPrepA, Circ.opCount_map, Circ.opCount_ofList, List.length_reverse, hR, hN, orG, flagG,
    swapG, List.length_cons, List.length_nil]
  ring

end Global

end Amp

end Graded
