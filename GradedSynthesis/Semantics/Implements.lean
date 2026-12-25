import GradedSynthesis.Semantics.Circuit
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.List.Forall2
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Gate unitarity, wire renaming, completeness and phase-specified implementation

* Every gate matrix is unitary (`Gate.op_mem_unitaryGroup`).
* Renaming wires along an injective map lifts every record map (`Circ.recs_map`).
* The record maps of every circuit satisfy `∑_r R_rᴴ R_r = 1` (`Circ.sum_recs`).
* `Implements c E V` is the phase-specified implementation relation (record criterion):
  every record map satisfies `R_r * E = γ_r • (E * V)` with `γ_r ≥ 0` real and `∑ γ_r² = 1`.
  Here `E` is the clean embedding of the logical space (temporaries initialised to zero).
-/

open Matrix

namespace Graded

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Elementary facts about the gate matrices -/

lemma invSqrt2_mul_self : invSqrt2 * invSqrt2 = 1 / 2 := by
  unfold invSqrt2
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

lemma star_invSqrt2 : star invSqrt2 = invSqrt2 := by
  unfold invSqrt2
  exact Complex.conj_ofReal _

lemma hadamardMat_mem_unitaryGroup : hadamardMat ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change hadamardMatᴴ * hadamardMat = 1
  have h := invSqrt2_mul_self
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_bool, conjTranspose_apply, hadamardMat,
    Matrix.of_apply, Matrix.one_apply]
  cases a <;> cases b <;> simp [star_invSqrt2] <;> linear_combination (2 : ℂ) * h

lemma star_mul_self_of_norm_eq_one {ω : ℂ} (h : ‖ω‖ = 1) : star ω * ω = 1 := by
  have := Complex.conj_mul' ω
  rw [h] at this
  simpa using this

lemma norm_omega8 : ‖omega8‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma norm_omega8inv : ‖omega8inv‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phaseOn_unimodular (t : ι) {ω : ℂ} (hω : star ω * ω = 1) (x : Bits ι) :
    star (phaseOn t ω x) * phaseOn t ω x = 1 := by
  unfold phaseOn
  split_ifs
  · exact hω
  · simp

lemma czPhase_unimodular (a b : ι) (x : Bits ι) :
    star (czPhase a b x) * czPhase a b x = 1 := by
  unfold czPhase
  split_ifs <;> simp

lemma xFun_involutive (t : ι) : Function.Involutive (xFun t) := by
  intro x
  simp [xFun, Function.update_idem]

lemma cnotFun_involutive (c t : ι) : Function.Involutive (cnotFun c t) := by
  intro x
  by_cases h : c = t
  · simp [cnotFun, h]
  · simp only [cnotFun, if_neg h]
    rw [Function.update_idem, Function.update_self, Function.update_of_ne h]
    simp

lemma tofFun_involutive (c₁ c₂ t : ι) : Function.Involutive (tofFun c₁ c₂ t) := by
  intro x
  by_cases h : c₁ = t ∨ c₂ = t
  · simp [tofFun, h]
  · simp only [tofFun, if_neg h]
    rw [not_or] at h
    rw [Function.update_idem, Function.update_self, Function.update_of_ne h.1,
      Function.update_of_ne h.2]
    simp

namespace Gate

lemma fn_involutive (g : Gate ι) : Function.Involutive g.fn := by
  cases g with
  | x i => exact xFun_involutive i
  | cnot c tg => exact cnotFun_involutive c tg
  | toffoli c₁ c₂ tg => exact tofFun_involutive c₁ c₂ tg
  | _ => exact fun _ => rfl

lemma ph_unimodular (g : Gate ι) (x : Bits ι) : star (g.ph x) * g.ph x = 1 := by
  cases g with
  | z i => exact phaseOn_unimodular i (by simp) x
  | s i => exact phaseOn_unimodular i (by simp) x
  | sdg i => exact phaseOn_unimodular i (by simp) x
  | cz a b => exact czPhase_unimodular a b x
  | t i => exact phaseOn_unimodular i (star_mul_self_of_norm_eq_one norm_omega8) x
  | tdg i => exact phaseOn_unimodular i (star_mul_self_of_norm_eq_one norm_omega8inv) x
  | _ => simp [ph]

lemma op_mem_unitaryGroup (g : Gate ι) : g.op ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
  by_cases hg : g.isH = true
  · cases g with
    | h i => exact oneQ_mem_unitaryGroup i hadamardMat_mem_unitaryGroup
    | _ => simp [isH] at hg
  · rw [op_eq_mono g (by simpa using hg)]
    have := mono_equiv_mem_unitaryGroup (g.fn_involutive.toPerm _) g.ph g.ph_unimodular
    simpa using this

lemma op_conjTranspose_mul_self (g : Gate ι) : g.opᴴ * g.op = 1 :=
  (Matrix.mem_unitaryGroup_iff').1 g.op_mem_unitaryGroup

lemma fn_map {f : ι → κ} (hf : Function.Injective f) (g : Gate ι) (z' : Bits κ) :
    (g.map f).fn z' = Function.extend f (g.fn (z' ∘ f)) z' := by
  cases g with
  | x i =>
    simp only [map, fn, xFun]
    rw [extend_update hf]
    rfl
  | cnot c tg =>
    simp only [map, fn, cnotFun]
    by_cases h : c = tg
    · rw [if_pos h, if_pos (by rw [h]), extend_comp_self hf]
    · rw [if_neg h, if_neg (fun h' => h (hf h')), extend_update hf]
      rfl
  | toffoli c₁ c₂ tg =>
    simp only [map, fn, tofFun]
    by_cases h : c₁ = tg ∨ c₂ = tg
    · rw [if_pos h, if_pos (by rcases h with h | h <;> simp [h]), extend_comp_self hf]
    · rw [if_neg h, if_neg (fun h' => h (h'.imp (fun e => hf e) (fun e => hf e))),
        extend_update hf]
      rfl
  | _ => simp [map, fn, extend_comp_self hf]

lemma ph_map {f : ι → κ} (g : Gate ι) (z' : Bits κ) :
    (g.map f).ph z' = g.ph (z' ∘ f) := by
  cases g <;> rfl

lemma isH_map (f : ι → κ) (g : Gate ι) : (g.map f).isH = g.isH := by
  cases g <;> rfl

lemma op_map {f : ι → κ} (hf : Function.Injective f) (g : Gate ι) :
    (g.map f).op = liftOp f g.op := by
  by_cases hg : g.isH = true
  · cases g with
    | h i => simp only [map, op_h]; rw [liftOp_oneQ hf]
    | _ => simp [isH] at hg
  · have hg' : g.isH = false := by simpa using hg
    rw [op_eq_mono _ (by rw [isH_map]; exact hg'), op_eq_mono _ hg', liftOp_mono hf]
    congr 1
    · funext z'; exact fn_map hf g z'
    · funext z'; exact ph_map g z'

end Gate

/-! ### Record maps under renaming, and completeness -/

lemma list_sum_sandwich {α m n p q : Type*} [Fintype n] [Fintype p] (l : List α)
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) (f : α → Matrix n p ℂ) :
    (l.map fun R => A * f R * B).sum = A * (l.map f).sum * B := by
  induction l with
  | nil => simp
  | cons R l ih => simp [ih, Matrix.mul_add, Matrix.add_mul]

namespace Circ

lemma proj_conjTranspose (i : ι) (b : Bool) : (proj i b)ᴴ = proj i b := by
  ext x y
  simp only [proj, conjTranspose_apply, mono_apply, id]
  by_cases h : x = y
  · subst h; split_ifs <;> simp
  · simp [h, Ne.symm h]

lemma proj_mul_self (i : ι) (b : Bool) : proj i b * proj i b = proj i b := by
  unfold proj
  rw [mono_mul_mono]
  congr 1
  funext x
  simp only [id]
  split_ifs <;> simp

lemma proj_add (i : ι) : proj i false + proj i true = 1 := by
  ext x y
  simp only [proj, Matrix.add_apply, mono_apply, id, Matrix.one_apply]
  by_cases h : x = y
  · subst h; cases x i <;> simp
  · simp [h]

lemma proj_map {f : ι → κ} (hf : Function.Injective f) (i : ι) (b : Bool) :
    liftOp f (proj i b) = proj (f i) b := by
  unfold proj
  rw [liftOp_mono hf]
  congr 1
  funext z'
  exact extend_comp_self hf z'

lemma recs_map {f : ι → κ} (hf : Function.Injective f) (c : Circ ι) :
    (c.map f).recs = c.recs.map (liftOp f) := by
  induction c with
  | stop => simp [map, recs, liftOp_one hf]
  | gate g c ih =>
    simp only [map, recs, ih, List.map_map]
    apply List.map_congr_left
    intro R _
    simp [Gate.op_map hf, liftOp_mul hf]
  | meas i c₀ c₁ ih₀ ih₁ =>
    simp only [map, recs, ih₀, ih₁, List.map_map, List.map_append]
    congr 1 <;>
    · apply List.map_congr_left
      intro R _
      simp [proj_map hf, liftOp_mul hf]

lemma sum_recs (c : Circ ι) : (c.recs.map fun R => Rᴴ * R).sum = 1 := by
  induction c with
  | stop => simp [recs]
  | gate g c ih =>
    simp only [recs, List.map_map]
    have h1 : ((fun R : Op ι => Rᴴ * R) ∘ fun R => R * g.op) =
        fun R => g.opᴴ * (Rᴴ * R) * g.op := by
      funext R; simp [conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, list_sum_sandwich, ih, Matrix.mul_one, g.op_conjTranspose_mul_self]
  | meas i c₀ c₁ ih₀ ih₁ =>
    simp only [recs, List.map_append, List.map_map, List.sum_append]
    have h1 : ∀ b, ((fun R : Op ι => Rᴴ * R) ∘ fun R => R * proj i b) =
        fun R => (proj i b)ᴴ * (Rᴴ * R) * proj i b := by
      intro b; funext R; simp [conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, h1, list_sum_sandwich, ih₀, list_sum_sandwich, ih₁, Matrix.mul_one, Matrix.mul_one,
      proj_conjTranspose, proj_conjTranspose, proj_mul_self, proj_mul_self, proj_add]

end Circ

/-! ### Phase-specified implementation -/

section Implements

variable {K K' : Type*} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K']

/-- Phase-specified implementation (the record criterion). Every complete measurement record
`r` of `c` acts on the embedded logical space as a nonnegative multiple of the same matrix `V`:
`R_r * E = γ_r • (E * V)`, with `γ_r ≥ 0` and `∑ γ_r² = 1`. The embedding `E` initialises the
temporary wires; the identity forces the temporaries to be returned exactly to their initial
state on every record, and fixes the scalar phase of `V`. -/
def Implements (c : Circ ι) (E : Matrix (Bits ι) K ℂ) (V : Matrix K K ℂ) : Prop :=
  ∃ γ : List ℝ, (∀ g ∈ γ, 0 ≤ g) ∧ (γ.map (· ^ 2)).sum = 1 ∧
    List.Forall₂ (fun (R : Op ι) (g : ℝ) => R * E = (g : ℂ) • (E * V)) c.recs γ

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma forall₂_flatMap {α β γ δ : Type*} {R : γ → δ → Prop} {l₁ : List α} {l₂ : List β}
    {f : α → List γ} {g : β → List δ}
    (h : List.Forall₂ (fun a b => List.Forall₂ R (f a) (g b)) l₁ l₂) :
    List.Forall₂ R (l₁.flatMap f) (l₂.flatMap g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    simp only [List.flatMap_cons]
    exact List.rel_append hab ih

lemma Implements.seq {c d : Circ ι} {E : Matrix (Bits ι) K ℂ} {V W : Matrix K K ℂ}
    (hc : Implements c E V) (hd : Implements d E W) : Implements (c.seq d) E (W * V) := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := hc
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := hd
  refine ⟨γ.flatMap fun g => δ.map (· * g), ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨g, hg, h, hh, rfl⟩ := hx
    exact mul_nonneg (hδ0 h hh) (hγ0 g hg)
  · rw [List.map_flatMap, list_sum_flatMap]
    have : ∀ g : ℝ, ((δ.map (· * g)).map (· ^ 2)).sum = g ^ 2 := by
      intro g
      rw [List.map_map]
      have h2 : ((· ^ 2) ∘ (· * g) : ℝ → ℝ) = fun h => h ^ 2 * g ^ 2 := by
        funext h; simp [mul_pow]
      rw [h2, List.sum_map_mul_right, hδ1, one_mul]
    simp only [this]
    exact hγ1
  · rw [Circ.recs_seq]
    apply forall₂_flatMap
    refine hγ.imp ?_
    intro R g hRg
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine hδ.imp ?_
    intro S h hSh
    rw [Matrix.mul_assoc, hRg, Matrix.mul_smul, ← Matrix.mul_assoc, hSh, Matrix.smul_mul,
      smul_smul, Matrix.mul_assoc]
    push_cast
    rw [mul_comm]

lemma implements_of_recs {c : Circ ι} {R : Op ι} (hc : c.recs = [R])
    {E : Matrix (Bits ι) K ℂ} {V : Matrix K K ℂ} (h : R * E = E * V) : Implements c E V := by
  refine ⟨[1], by simp, by simp, ?_⟩
  rw [hc]
  simpa using h

lemma Implements.cleanup {c : Circ ι} {E : Matrix (Bits ι) K ℂ} {M : Matrix K K ℂ}
    {E₂ : Matrix K K' ℂ} {V : Matrix K' K' ℂ} (hc : Implements c E M)
    (h : M * E₂ = E₂ * V) : Implements c (E * E₂) V := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := hc
  refine ⟨γ, hγ0, hγ1, hγ.imp ?_⟩
  intro R g hRg
  rw [← Matrix.mul_assoc, hRg, Matrix.smul_mul, Matrix.mul_assoc, h, Matrix.mul_assoc]

lemma Implements.congr_op {c : Circ ι} {E : Matrix (Bits ι) K ℂ} {V V' : Matrix K K ℂ}
    (hc : Implements c E V) (h : V = V') : Implements c E V' := h ▸ hc

lemma Implements.congr_emb {c : Circ ι} {E E' : Matrix (Bits ι) K ℂ} {V : Matrix K K ℂ}
    (hc : Implements c E V) (h : E = E') : Implements c E' V := h ▸ hc

private lemma sum_forall₂ {E : Matrix (Bits ι) K ℂ} {V : Matrix K K ℂ} {l : List (Op ι)}
    {γ : List ℝ} (h : List.Forall₂ (fun (R : Op ι) (g : ℝ) => R * E = (g : ℂ) • (E * V)) l γ) :
    (l.map fun R => (R * E)ᴴ * (R * E)).sum =
      (((γ.map (· ^ 2)).sum : ℝ) : ℂ) • ((E * V)ᴴ * (E * V)) := by
  induction h with
  | nil => simp
  | cons hRg _ ih =>
    rename_i R g _ _
    simp only [List.map_cons, List.sum_cons, ih, hRg, conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    push_cast
    rw [← add_smul]
    congr 1
    simp [sq, Complex.conj_ofReal]

/-- The logical operator of a phase-specified implementation is an isometry when the
embedding is. -/
lemma Implements.conjTranspose_mul_self {c : Circ ι} {E : Matrix (Bits ι) K ℂ}
    {V : Matrix K K ℂ} (hc : Implements c E V) (hE : Eᴴ * E = 1) : Vᴴ * V = 1 := by
  obtain ⟨γ, _, hγ1, hγ⟩ := hc
  have h1 := sum_forall₂ hγ
  rw [hγ1] at h1
  have h2 : (c.recs.map fun R => (R * E)ᴴ * (R * E)).sum = 1 := by
    have : (fun R : Op ι => (R * E)ᴴ * (R * E)) = fun R => Eᴴ * (Rᴴ * R) * E := by
      funext R; simp [conjTranspose_mul, Matrix.mul_assoc]
    rw [this, list_sum_sandwich, Circ.sum_recs, Matrix.mul_one, hE]
  rw [h2] at h1
  have h3 : (E * V)ᴴ * (E * V) = Vᴴ * V := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul]
  rw [h3] at h1
  simpa using h1.symm

lemma Implements.mem_unitaryGroup {c : Circ ι} {E : Matrix (Bits ι) K ℂ}
    {V : Matrix K K ℂ} (hc : Implements c E V) (hE : Eᴴ * E = 1) :
    V ∈ Matrix.unitaryGroup K ℂ :=
  (Matrix.mem_unitaryGroup_iff').2 (hc.conjTranspose_mul_self hE)

/-! ### Implementations under wire renaming -/

private lemma ite_sum_collapse {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (g : β → α) (F : β → ℂ) :
    (∑ u : α, if P u then ∑ x : β, (if u = g x then F x else 0) else 0) =
      ∑ x : β, if P (g x) then F x else 0 := by
  rw [show (∑ u : α, if P u then ∑ x : β, (if u = g x then F x else 0) else 0) =
      ∑ u : α, ∑ x : β, (if u = g x then (if P u then F x else 0) else 0) from
    Finset.sum_congr rfl fun u _ => by
      split_ifs with h1 <;> simp [h1]]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_ite_eq']
  simp

variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- Compatibility of a wire map `f` with clean embeddings: persistent wires go to persistent
wires (via `h`) and temporary wires go to temporary wires. -/
structure WireCompat (f : ι → κ) (i₁ : P → ι) (i₂ : Q → κ) (h : P → Q) : Prop where
  inj_f : Function.Injective f
  inj_i₁ : Function.Injective i₁
  inj_i₂ : Function.Injective i₂
  inj_h : Function.Injective h
  comm : ∀ p, f (i₁ p) = i₂ (h p)
  temp : ∀ a, (¬∃ p, i₁ p = a) → ¬∃ q, i₂ q = f a

namespace WireCompat

variable {f : ι → κ} {i₁ : P → ι} {i₂ : Q → κ} {h : P → Q}

lemma restrict (hw : WireCompat f i₁ i₂ h) (y : Bits Q) :
    zeroExt i₂ y ∘ f = zeroExt i₁ (y ∘ h) := by
  funext a
  by_cases ha : ∃ p, i₁ p = a
  · obtain ⟨p, rfl⟩ := ha
    simp only [Function.comp_apply]
    rw [hw.comm, zeroExt_apply_image hw.inj_i₂, zeroExt_apply_image hw.inj_i₁]
    rfl
  · simp only [Function.comp_apply]
    rw [zeroExt_apply_of_not_mem _ _ (hw.temp a ha), zeroExt_apply_of_not_mem _ _ ha]

lemma extend (hw : WireCompat f i₁ i₂ h) (x : Bits P) (y : Bits Q) :
    Function.extend f (zeroExt i₁ x) (zeroExt i₂ y) = zeroExt i₂ (Function.extend h x y) := by
  funext k
  by_cases hk : ∃ a, f a = k
  · obtain ⟨a, rfl⟩ := hk
    rw [hw.inj_f.extend_apply]
    by_cases ha : ∃ p, i₁ p = a
    · obtain ⟨p, rfl⟩ := ha
      rw [zeroExt_apply_image hw.inj_i₁, hw.comm, zeroExt_apply_image hw.inj_i₂,
        hw.inj_h.extend_apply]
    · rw [zeroExt_apply_of_not_mem _ _ ha, zeroExt_apply_of_not_mem _ _ (hw.temp a ha)]
  · rw [Function.extend_apply' _ _ _ hk]
    by_cases hq : ∃ q, i₂ q = k
    · obtain ⟨q, rfl⟩ := hq
      rw [zeroExt_apply_image hw.inj_i₂, zeroExt_apply_image hw.inj_i₂]
      have hq' : ¬∃ p, h p = q := by
        rintro ⟨p, rfl⟩
        exact hk ⟨i₁ p, hw.comm p⟩
      rw [Function.extend_apply' _ _ _ hq']
    · rw [zeroExt_apply_of_not_mem _ _ hq, zeroExt_apply_of_not_mem _ _ hq]

end WireCompat

/-- Lifting an operator identity `R E₁ = E₁ V` along a compatible wire map. -/
lemma liftOp_mul_bemb_of_compat {f : ι → κ} {i₁ : P → ι} {i₂ : Q → κ} {h : P → Q}
    (hw : WireCompat f i₁ i₂ h) {R : Op ι} {V : Op P}
    (hR : R * bemb (zeroExt i₁) = bemb (zeroExt i₁) * V) :
    liftOp f R * bemb (zeroExt i₂) = bemb (zeroExt i₂) * liftOp h V := by
  ext z y
  rw [mul_bemb_apply, liftOp_apply_sum, hw.restrict]
  have step : ∀ u : Bits ι, R u (zeroExt i₁ (y ∘ h)) =
      ∑ x : Bits P, if u = zeroExt i₁ x then V x (y ∘ h) else 0 := by
    intro u
    rw [← mul_bemb_apply R (zeroExt i₁) u (y ∘ h), hR, bemb_mul_apply]
  simp_rw [step]
  rw [ite_sum_collapse (fun u => z = Function.extend f u (zeroExt i₂ y)) (zeroExt i₁)]
  rw [bemb_mul_apply]
  simp_rw [liftOp_apply_sum (f := h) V]
  rw [ite_sum_collapse (fun w => z = zeroExt i₂ w) (fun x => Function.extend h x y)]
  apply Finset.sum_congr rfl
  intro x _
  rw [hw.extend]

/-- An implementation transported along a compatible wire map. -/
lemma Implements.map {f : ι → κ} {i₁ : P → ι} {i₂ : Q → κ} {h : P → Q}
    (hw : WireCompat f i₁ i₂ h) {c : Circ ι} {V : Op P}
    (hc : Implements c (bemb (zeroExt i₁)) V) :
    Implements (c.map f) (bemb (zeroExt i₂)) (liftOp h V) := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := hc
  refine ⟨γ, hγ0, hγ1, ?_⟩
  rw [Circ.recs_map hw.inj_f, List.forall₂_map_left_iff]
  refine hγ.imp ?_
  intro R g hRg
  have hR : R * bemb (zeroExt i₁) = bemb (zeroExt i₁) * ((g : ℂ) • V) := by
    rw [hRg, Matrix.mul_smul]
  rw [liftOp_mul_bemb_of_compat hw hR, liftOp_smul hw.inj_h, Matrix.mul_smul]

end Implements

end Graded
