import GradedSynthesis.Sec11.Uni.Assembly
import GradedSynthesis.Prog.Select
import GradedSynthesis.Programs.Lookup

/-!
# Generic operator algebra for the resource circuits

Small exact identities:

* controlled operators as selections (`ctrlOp_inl_liftOp_inr`, `liftOp_inr_eq_selOpG`),
  lifting of controlled operators (`liftOp_ctrlOp`);
* compressions of lifted operators (`compress_liftOp`) and the block of a product of two lifted
  operators that overlap only on the data wires (`block_mul_lift`);
* exact adjoints of gate lists (`Gate.adj`, `adjL`, `listOp_adjL`);
* controlled, mapped gate lists on a clean ancilla (`ctrl_map_intertwine`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace S1

/-! ### Projectors and controlled operators -/

section Ctrl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma proj_mul_apply (i : ι) (b : Bool) {γ : Type*} (A : Matrix (Bits ι) γ ℂ) (z : Bits ι)
    (x : γ) : (Circ.proj i b * A) z x = if z i = b then A z x else 0 := by
  unfold Circ.proj
  rw [mono_mul_apply, Finset.sum_eq_single z]
  · simp only [id, if_true]
    split_ifs <;> simp
  · intro y _ hy
    rw [if_neg (fun h => hy (by simpa [id] using h.symm))]
  · simp

lemma proj_apply (i : ι) (b : Bool) (z z' : Bits ι) :
    Circ.proj i b z z' = if z = z' ∧ z i = b then 1 else 0 := by
  unfold Circ.proj
  simp only [mono_apply, id]
  by_cases h : z = z'
  · subst h; simp
  · simp [h]

/-- A clean wire is fixed by the projector onto `0`. -/
lemma proj_false_mul_bemb_zeroExt {K : Type*} [Fintype K] [DecidableEq K] {i : K → ι}
    (q : ι) (hq : ∀ p, i p ≠ q) :
    Circ.proj q false * bemb (zeroExt i) = (bemb (zeroExt i) : Matrix (Bits ι) (Bits K) ℂ) := by
  ext z x
  rw [proj_mul_apply]
  split_ifs with h
  · rfl
  · rw [bemb_apply, if_neg]
    rintro rfl
    exact h (zeroExt_apply_of_not_mem _ _ (by rintro ⟨p, hp⟩; exact hq p hp))

lemma liftOp_ctrlOp {κ : Type*} [Fintype κ] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (c : ι) (X : Op ι) :
    liftOp f (ctrlOp c X) = ctrlOp (f c) (liftOp f X) := by
  unfold ctrlOp
  rw [liftOp_add hf, liftOp_mul hf, Circ.proj_map hf, Circ.proj_map hf]

end Ctrl

section Sel

variable {Lw R : Type*} [Fintype Lw] [DecidableEq Lw] [Fintype R] [DecidableEq R]

/-- A control on a label wire is the selection of `G` or `1`. -/
lemma ctrlOp_inl_liftOp_inr (c : Lw) (G : Op R) :
    ctrlOp (Sum.inl c : Lw ⊕ R) (liftOp Sum.inr G) = selOpG fun b => if b c then G else 1 := by
  ext z z'
  unfold ctrlOp
  rw [Matrix.add_apply, proj_mul_apply, proj_apply, liftOp_apply Sum.inr_injective]
  simp only [agreeOff_inr_iff, selOpG, Matrix.of_apply, Function.comp_apply]
  by_cases hc : z (Sum.inl c) = true
  · have h1 : ¬(z = z' ∧ z (Sum.inl c) = false) := by
      rintro ⟨-, h⟩; rw [hc] at h; exact Bool.noConfusion h
    rw [if_neg h1, if_pos hc, zero_add]
    split_ifs <;> rfl
  · have hc' : z (Sum.inl c) = false := by simpa using hc
    rw [if_neg hc, add_zero]
    by_cases hzz : z = z'
    · subst hzz
      simp [hc', Matrix.one_apply]
    · rw [if_neg (fun h => hzz h.1)]
      by_cases hl : z ∘ Sum.inl = z' ∘ Sum.inl
      · rw [if_pos hl, if_neg (by simpa using hc), Matrix.one_apply, if_neg]
        intro hr
        apply hzz
        funext v
        rcases v with l | r
        · exact congrFun hl l
        · exact congrFun hr r
      · rw [if_neg hl]

lemma liftOp_inr_eq_selOpG (G : Op R) :
    liftOp (Sum.inr : R → Lw ⊕ R) G = selOpG fun _ => G := by
  ext z z'
  rw [liftOp_apply Sum.inr_injective]
  simp only [agreeOff_inr_iff, selOpG, Matrix.of_apply]

end Sel

/-! ### Compressions -/

section Compress

variable {α β δ κ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype δ] [DecidableEq δ] [Fintype κ] [DecidableEq κ]

lemma zeroExt_comp_zeroExt {f : α → κ} {d : δ → α} (hf : Function.Injective f)
    (hd : Function.Injective d) (x : Bits δ) :
    zeroExt (f ∘ d) x ∘ f = zeroExt d x := by
  funext a
  have h2 : zeroExt (f ∘ d) x (f a) = zeroExt f (zeroExt d x) (f a) := by
    rw [← zeroExt_zeroExt hf hd]
  rw [Function.comp_apply, h2, zeroExt_apply_image hf]

lemma zeroExt_comp_agreeOff {f : α → κ} {d : δ → α} (x y : Bits δ) :
    AgreeOff f (zeroExt (f ∘ d) x) (zeroExt (f ∘ d) y) := by
  intro v hv
  have hv' : ¬∃ a, (f ∘ d) a = v := by
    rintro ⟨a, rfl⟩; exact hv ⟨d a, rfl⟩
  rw [zeroExt_apply_of_not_mem _ _ hv', zeroExt_apply_of_not_mem _ _ hv']

/-- The compression of a lifted operator to data wires inside its range. -/
lemma compress_liftOp {f : α → κ} (hf : Function.Injective f) {d : δ → α}
    (hd : Function.Injective d) (X : Op α) :
    (bemb (zeroExt (f ∘ d)))ᴴ * liftOp f X * bemb (zeroExt (f ∘ d)) =
      (bemb (zeroExt d))ᴴ * X * bemb (zeroExt d) := by
  ext i j
  rw [compress_apply, compress_apply, liftOp_apply hf, if_pos (zeroExt_comp_agreeOff i j),
    zeroExt_comp_zeroExt hf hd, zeroExt_comp_zeroExt hf hd]

/-- Two clean embeddings overlapping only on the data wires. -/
lemma bemb_overlap {f : α → κ} {g : β → κ} (hf : Function.Injective f)
    (hg : Function.Injective g) {df : δ → α} {dg : δ → β} (hdf : Function.Injective df)
    (hdg : Function.Injective dg) (hcomm : f ∘ df = g ∘ dg)
    (hov : ∀ a b, f a = g b → ∃ x, df x = a ∧ dg x = b) :
    (bemb (zeroExt g))ᴴ * (bemb (zeroExt f) : Matrix (Bits κ) (Bits α) ℂ) =
      bemb (zeroExt dg) * (bemb (zeroExt df))ᴴ := by
  ext y x
  rw [conjTranspose_bemb_mul_apply, bemb_apply, Matrix.mul_apply]
  simp only [conjTranspose_apply, bemb_apply]
  -- the right side has at most one nonzero term
  have key : zeroExt g y = zeroExt f x ↔
      (y = zeroExt dg (x ∘ df) ∧ x = zeroExt df (x ∘ df)) := by
    constructor
    · intro h
      have hx : x = zeroExt df (x ∘ df) := by
        funext a
        by_cases ha : ∃ v, df v = a
        · obtain ⟨v, rfl⟩ := ha
          rw [zeroExt_apply_image hdf]; rfl
        · rw [zeroExt_apply_of_not_mem _ _ ha]
          have h1 : x a = zeroExt f x (f a) := (zeroExt_apply_image hf x a).symm
          rw [h1, ← h]
          apply zeroExt_apply_of_not_mem
          rintro ⟨b, hb⟩
          obtain ⟨v, hv, -⟩ := hov a b hb.symm
          exact ha ⟨v, hv⟩
      refine ⟨?_, hx⟩
      funext b
      by_cases hb : ∃ v, dg v = b
      · obtain ⟨v, rfl⟩ := hb
        rw [zeroExt_apply_image hdg]
        have h1 : y (dg v) = zeroExt g y (g (dg v)) := (zeroExt_apply_image hg y _).symm
        rw [h1, h, ← Function.comp_apply (f := g) (g := dg), ← hcomm, Function.comp_apply,
          zeroExt_apply_image hf]
        rfl
      · rw [zeroExt_apply_of_not_mem _ _ hb]
        have h1 : y b = zeroExt g y (g b) := (zeroExt_apply_image hg y b).symm
        rw [h1, h]
        apply zeroExt_apply_of_not_mem
        rintro ⟨a, ha⟩
        obtain ⟨v, -, hv⟩ := hov a b ha
        exact hb ⟨v, hv⟩
    · rintro ⟨hy, hx⟩
      rw [hy, hx, zeroExt_zeroExt hg hdg, zeroExt_zeroExt hf hdf, hcomm, zeroExt_comp hdf]
  by_cases h : zeroExt g y = zeroExt f x
  · rw [if_pos h]
    obtain ⟨hy, hx⟩ := key.1 h
    rw [Finset.sum_eq_single (x ∘ df)]
    · rw [if_pos hy, if_pos hx, star_one, mul_one]
    · intro w _ hw
      rw [if_neg (fun h' => hw ((zeroExt_injective hdg) (h'.symm.trans hy)))]
      simp
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro w _
    by_cases h1 : y = zeroExt dg w
    · by_cases h2 : x = zeroExt df w
      · exfalso
        apply h
        rw [h1, h2, zeroExt_zeroExt hg hdg, zeroExt_zeroExt hf hdf, hcomm]
      · rw [if_neg h2]; simp
    · rw [if_neg h1]; simp

/-- **Block of a product of lifted operators** overlapping only on the data. -/
theorem block_mul_lift {f : α → κ} {g : β → κ} (hf : Function.Injective f)
    (hg : Function.Injective g) {df : δ → α} {dg : δ → β} (hdf : Function.Injective df)
    (hdg : Function.Injective dg) (hcomm : f ∘ df = g ∘ dg)
    (hov : ∀ a b, f a = g b → ∃ x, df x = a ∧ dg x = b) (X : Op α) (Y : Op β) :
    (bemb (zeroExt (f ∘ df)))ᴴ * (liftOp g Y * liftOp f X) * bemb (zeroExt (f ∘ df)) =
      ((bemb (zeroExt dg))ᴴ * Y * bemb (zeroExt dg)) *
        ((bemb (zeroExt df))ᴴ * X * bemb (zeroExt df)) := by
  have e1 : (bemb (zeroExt (f ∘ df)) : Matrix (Bits κ) (Bits δ) ℂ) =
      bemb (zeroExt f) * bemb (zeroExt df) := by
    rw [bemb_mul_bemb]; congr 1; funext x; exact (zeroExt_zeroExt hf hdf x).symm
  have e2 : (bemb (zeroExt (f ∘ df)) : Matrix (Bits κ) (Bits δ) ℂ) =
      bemb (zeroExt g) * bemb (zeroExt dg) := by
    rw [hcomm, bemb_mul_bemb]; congr 1; funext x; exact (zeroExt_zeroExt hg hdg x).symm
  have hX : liftOp f X * bemb (zeroExt (f ∘ df)) =
      bemb (zeroExt f) * (X * bemb (zeroExt df)) := by
    rw [e1, ← Matrix.mul_assoc, liftOp_mul_bemb_zeroExt hf, Matrix.mul_assoc]
  have hY : (bemb (zeroExt (f ∘ df)))ᴴ * liftOp g Y =
      ((bemb (zeroExt dg))ᴴ * Y) * (bemb (zeroExt g))ᴴ := by
    have h0 : liftOp g Yᴴ * bemb (zeroExt (f ∘ df)) =
        bemb (zeroExt g) * Yᴴ * bemb (zeroExt dg) := by
      rw [e2, ← Matrix.mul_assoc, liftOp_mul_bemb_zeroExt hg]
    have h1 := congrArg Matrix.conjTranspose h0
    simp only [conjTranspose_mul, conjTranspose_conjTranspose] at h1
    rw [← liftOp_conjTranspose hg, conjTranspose_conjTranspose] at h1
    rw [h1]
    simp only [Matrix.mul_assoc]
  calc (bemb (zeroExt (f ∘ df)))ᴴ * (liftOp g Y * liftOp f X) * bemb (zeroExt (f ∘ df))
      = ((bemb (zeroExt (f ∘ df)))ᴴ * liftOp g Y) * (liftOp f X * bemb (zeroExt (f ∘ df))) := by
        simp only [Matrix.mul_assoc]
    _ = ((bemb (zeroExt dg))ᴴ * Y) * ((bemb (zeroExt g))ᴴ * bemb (zeroExt f)) *
          (X * bemb (zeroExt df)) := by
        rw [hY, hX]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [bemb_overlap hf hg hdf hdg hcomm hov]
        simp only [Matrix.mul_assoc]

end Compress


/-! ### Exact adjoints of gate lists -/

section Adj

variable {ι : Type*}

/-- The inverse gate. -/
def adjG : Gate ι → Gate ι
  | .s i => .sdg i
  | .sdg i => .s i
  | .t i => .tdg i
  | .tdg i => .t i
  | g => g

/-- The reversed list of inverse gates. -/
def adjL (gs : List (Gate ι)) : List (Gate ι) := (gs.map adjG).reverse

lemma cost_adjG (g : Gate ι) : (adjG g).cost = g.cost := by
  cases g <;> rfl

lemma wires_adjG (g : Gate ι) : (adjG g).wires = g.wires := by
  cases g <;> rfl

lemma map_adjG {κ : Type*} (f : ι → κ) (g : Gate ι) : (adjG g).map f = adjG (g.map f) := by
  cases g <;> rfl

lemma map_adjL {κ : Type*} (f : ι → κ) (gs : List (Gate ι)) :
    (adjL gs).map (Gate.map f) = adjL (gs.map (Gate.map f)) := by
  simp only [adjL, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  exact map_adjG f g

lemma cost_adjL (gs : List (Gate ι)) :
    ((adjL gs).map Gate.cost).sum = (gs.map Gate.cost).sum := by
  simp only [adjL, List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  exact cost_adjG g

lemma star_omega8 : star omega8 = omega8inv := by
  rw [omega8_eq, omega8inv_eq, star_mul', star_invSqrt2]
  congr 1
  simp [Complex.conj_I, sub_eq_add_neg]

lemma star_omega8inv : star omega8inv = omega8 := by
  rw [← star_omega8, star_star]

lemma hadamardMat_conjTranspose : hadamardMatᴴ = hadamardMat := by
  ext a b
  rw [conjTranspose_apply]
  simp only [hadamardMat, Matrix.of_apply]
  cases a <;> cases b <;> simp [star_invSqrt2]

variable [Fintype ι] [DecidableEq ι]

/-- Adjoint of a monomial matrix with an involutive basis map. -/
lemma conjTranspose_mono_invol {φ : Bits ι → Bits ι} (hφ : Function.Involutive φ)
    (θ : Bits ι → ℂ) : (mono φ θ)ᴴ = mono φ (fun z => star (θ (φ z))) := by
  have h := conjTranspose_mono_equiv (hφ.toPerm φ) θ
  simp only [Function.Involutive.toPerm_symm, Function.Involutive.coe_toPerm] at h
  exact h

lemma op_adjG (g : Gate ι) : (adjG g).op = (g.op)ᴴ := by
  cases g with
  | h i =>
    show (Gate.h i).op = _
    rw [Gate.op_h, oneQ_conjTranspose, hadamardMat_conjTranspose]
  | x i =>
    show (Gate.x i).op = _
    rw [Gate.op_eq_mono _ rfl, conjTranspose_mono_invol (Gate.fn_involutive _)]
    congr 1; funext w; simp [Gate.ph]
  | z i =>
    show (Gate.z i).op = _
    rw [Gate.op_eq_mono _ rfl, conjTranspose_mono_invol (Gate.fn_involutive _)]
    congr 1; funext w
    simp [Gate.fn, Gate.ph, phaseOn]
    split_ifs <;> simp
  | s i =>
    show (Gate.sdg i).op = _
    rw [Gate.op_eq_mono _ rfl, Gate.op_eq_mono (Gate.s i) rfl,
      conjTranspose_mono_invol (Gate.fn_involutive _)]
    congr 1; funext w
    simp only [Gate.fn, Gate.ph, phaseOn, id]
    split_ifs <;> simp
  | sdg i =>
    show (Gate.s i).op = _
    rw [Gate.op_eq_mono _ rfl, Gate.op_eq_mono (Gate.sdg i) rfl,
      conjTranspose_mono_invol (Gate.fn_involutive _)]
    congr 1; funext w
    simp only [Gate.fn, Gate.ph, phaseOn, id]
    split_ifs <;> simp
  | cnot a b =>
    show (Gate.cnot a b).op = _
    rw [Gate.op_eq_mono _ rfl, conjTranspose_mono_invol (Gate.fn_involutive _)]
    congr 1; funext w; simp [Gate.ph]
  | cz a b =>
    show (Gate.cz a b).op = _
    rw [Gate.op_eq_mono _ rfl, conjTranspose_mono_invol (Gate.fn_involutive _)]
    congr 1; funext w
    simp only [Gate.fn, Gate.ph, czPhase, id]
    split_ifs <;> simp
  | t i =>
    show (Gate.tdg i).op = _
    rw [Gate.op_eq_mono _ rfl, Gate.op_eq_mono (Gate.t i) rfl,
      conjTranspose_mono_invol (Gate.fn_involutive _)]
    congr 1; funext w
    simp only [Gate.fn, Gate.ph, phaseOn, id]
    split_ifs <;> simp [star_omega8]
  | tdg i =>
    show (Gate.t i).op = _
    rw [Gate.op_eq_mono _ rfl, Gate.op_eq_mono (Gate.tdg i) rfl,
      conjTranspose_mono_invol (Gate.fn_involutive _)]
    congr 1; funext w
    simp only [Gate.fn, Gate.ph, phaseOn, id]
    split_ifs <;> simp [star_omega8inv]
  | toffoli a b c =>
    show (Gate.toffoli a b c).op = _
    rw [Gate.op_eq_mono _ rfl, conjTranspose_mono_invol (Gate.fn_involutive _)]
    congr 1; funext w; simp [Gate.ph]

lemma listOp_adjL (gs : List (Gate ι)) : Circ.listOp (adjL gs) = (Circ.listOp gs)ᴴ := by
  induction gs with
  | nil => simp [adjL, Circ.listOp]
  | cons g gs ih =>
    simp only [adjL, List.map_cons, List.reverse_cons] at ih ⊢
    rw [Circ.listOp_append, ih, Circ.listOp, Circ.listOp, Circ.listOp, Matrix.one_mul,
      conjTranspose_mul, op_adjG]

/-- Exact adjoint of a measurement-free implementation. -/
lemma adjL_intertwine {K : Type*} [Fintype K] [DecidableEq K] {gs : List (Gate ι)}
    {E : Matrix (Bits ι) K ℂ} (hE : Eᴴ * E = 1) {V : Matrix K K ℂ}
    (h : Circ.listOp gs * E = E * V) : Circ.listOp (adjL gs) * E = E * Vᴴ := by
  rw [listOp_adjL]
  exact Layout.conjTranspose_intertwine (Layout.listOp_mem_unitaryGroup gs) hE h

lemma implements_ofList {K : Type*} [Fintype K] [DecidableEq K] {gs : List (Gate ι)}
    {E : Matrix (Bits ι) K ℂ} {V : Matrix K K ℂ} (h : Circ.listOp gs * E = E * V) :
    Implements (Circ.ofList gs) E V :=
  implements_of_recs (Circ.recs_ofList gs) h

end Adj

/-! ### Controlled, mapped gate lists on a clean ancilla -/

section CtrlMap

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype P] [DecidableEq P]

lemma wires_map (f : ι → κ) (g : Gate ι) : (g.map f).wires = g.wires.map f := by
  cases g <;> rfl

/-- A gate list mapped into the persistent wires, controlled by a persistent wire with a clean
ancilla, intertwines the clean embedding with the controlled operator. -/
theorem ctrl_map_intertwine {ιP : P → κ} (hιP : Function.Injective ιP) {ρ : ι → P}
    (hρ : Function.Injective ρ) (c : P) (hc : ∀ i, ρ i ≠ c) (q : κ) (hq : ∀ p, ιP p ≠ q)
    (gs : List (Gate ι)) (hnd : ∀ g ∈ gs, g.wires.Nodup) :
    Circ.listOp (ctrlList (ιP c) q (gs.map (Gate.map (ιP ∘ ρ)))) * bemb (zeroExt ιP) =
      bemb (zeroExt ιP) * ctrlOp c (liftOp ρ (Circ.listOp gs)) := by
  have hκ : Function.Injective (ιP ∘ ρ) := hιP.comp hρ
  have hcw : ∀ g ∈ gs.map (Gate.map (ιP ∘ ρ)), ιP c ∉ g.wires := by
    intro g hg hw
    simp only [List.mem_map] at hg
    obtain ⟨g₀, -, rfl⟩ := hg
    rw [wires_map, List.mem_map] at hw
    obtain ⟨i, -, hi⟩ := hw
    exact hc i (hιP hi)
  have hqw : ∀ g ∈ gs.map (Gate.map (ιP ∘ ρ)), q ∉ g.wires := by
    intro g hg hw
    simp only [List.mem_map] at hg
    obtain ⟨g₀, -, rfl⟩ := hg
    rw [wires_map, List.mem_map] at hw
    obtain ⟨i, -, hi⟩ := hw
    exact hq _ hi
  have hndw : ∀ g ∈ gs.map (Gate.map (ιP ∘ ρ)), g.wires.Nodup := by
    intro g hg
    simp only [List.mem_map] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    rw [wires_map]
    exact (hnd g₀ hg₀).map hκ
  have hcq : ιP c ≠ q := hq c
  rw [← proj_false_mul_bemb_zeroExt q hq, ← Matrix.mul_assoc,
    listOp_ctrlList _ hcw hqw hndw hcq, Matrix.mul_assoc, proj_false_mul_bemb_zeroExt q hq,
    Circ.listOp_map hκ, liftOp_comp hιP hρ, ← liftOp_ctrlOp hιP,
    liftOp_mul_bemb_zeroExt hιP]

end CtrlMap

end S1

end Graded
