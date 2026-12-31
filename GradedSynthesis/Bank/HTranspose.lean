import GradedSynthesis.Semantics.RegGates
import GradedSynthesis.Semantics.Control
import GradedSynthesis.Semantics.Pauli

/-!
# Basis-state actions and the Hadamard transpose (Lemma 6.2 and Section 6.4)

* `Circ.ActsAs gs P φ`: on every basis state `z` with `P z`, the gate list `gs` (which may contain
  Hadamard gates) maps `|z⟩` to the basis state `|φ z⟩`. Composition (`ActsAs.append`), transport
  along injective wire maps (`ActsAs.map`), classical gate lists (`ActsAs.of_classical`), and
  conjugation of diagonal operators (`ActsAs.conj_diag`).
* Self-inverse gates (`Gate.isInvol`: all gates except `S, S†, T, T†`): if every gate of `gs` is
  self-inverse, `listOp gs.reverse * listOp gs = 1` (`Circ.listOp_reverse_mul_self`).
* `mvBits A u`: matrix–vector product over `𝔽₂` on bit strings, `zdot y (A u) = zdot (Aᵀ y) u`.
* **Hadamard transpose** (`Circ.actsAs_hTranspose`). If `gs` acts on good states as
  `(x, y, c) ↦ (x, y ⊕ M_c x, c)` on two data registers `x ∈ 𝔽₂^R`, `y ∈ 𝔽₂^h` (the rest `c`,
  including clean ancillas, is unchanged and determines `M_c`), then conjugating both data
  registers by Hadamard layers gives `(x, y, c) ↦ (x ⊕ M_cᵀ y, y, c)` on the same good states.
-/

open Matrix

namespace Graded

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Self-inverse gates -/

namespace Gate

/-- Gates that square to the identity: every gate except `S, S†, T, T†`. -/
def isInvol : Gate ι → Bool
  | .s _ => false
  | .sdg _ => false
  | .t _ => false
  | .tdg _ => false
  | _ => true

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma isInvol_map {κ : Type*} (f : ι → κ) (g : Gate ι) : (g.map f).isInvol = g.isInvol := by
  cases g <;> rfl

omit [Fintype ι] [DecidableEq ι] in
lemma isInvol_of_classical {g : Gate ι} (hg : Circ.Classical g) : g.isInvol = true := by
  cases g <;> first | rfl | exact hg.elim

lemma mono_sq_eq_one {f : Bits ι → Bits ι} {θ : Bits ι → ℂ} (hf : Function.Involutive f)
    (hθ : ∀ b, θ (f b) * θ b = 1) : mono f θ * mono f θ = 1 := by
  rw [mono_mul_mono]
  have h1 : f ∘ f = id := funext hf
  rw [h1]
  simp_rw [hθ]
  exact mono_id_one

lemma op_mul_self_of_isInvol (g : Gate ι) (hg : g.isInvol = true) : g.op * g.op = 1 := by
  cases g with
  | h i => rw [op_h, oneQ_mul, hadamardMat_mul_self, oneQ_one]
  | s i => simp [isInvol] at hg
  | sdg i => simp [isInvol] at hg
  | t i => simp [isInvol] at hg
  | tdg i => simp [isInvol] at hg
  | x i =>
    rw [op_eq_mono _ rfl]
    exact mono_sq_eq_one (fn_involutive _) (fun b => by simp [ph])
  | cnot c tg =>
    rw [op_eq_mono _ rfl]
    exact mono_sq_eq_one (fn_involutive _) (fun b => by simp [ph])
  | toffoli c₁ c₂ tg =>
    rw [op_eq_mono _ rfl]
    exact mono_sq_eq_one (fn_involutive _) (fun b => by simp [ph])
  | z i =>
    rw [op_eq_mono _ rfl]
    refine mono_sq_eq_one (fn_involutive _) (fun b => ?_)
    simp only [fn, ph, id, phaseOn]
    split_ifs <;> norm_num
  | cz a b =>
    rw [op_eq_mono _ rfl]
    refine mono_sq_eq_one (fn_involutive _) (fun x => ?_)
    simp only [fn, ph, id, czPhase]
    split_ifs <;> norm_num

end Gate

namespace Circ

/-- A gate list of self-inverse gates is undone by its reverse. -/
theorem listOp_reverse_mul_self (gs : List (Gate ι)) (h : ∀ g ∈ gs, g.isInvol = true) :
    listOp gs.reverse * listOp gs = 1 := by
  induction gs with
  | nil => simp [listOp]
  | cons g gs ih =>
    rw [List.reverse_cons, listOp_append]
    have h1 : listOp [g] = g.op := by simp [listOp]
    have h2 : listOp (g :: gs) = listOp gs * g.op := rfl
    rw [h1, h2]
    calc g.op * listOp gs.reverse * (listOp gs * g.op)
        = g.op * (listOp gs.reverse * listOp gs) * g.op := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')), Matrix.mul_one,
          Gate.op_mul_self_of_isInvol g (h g List.mem_cons_self)]

/-! ### Basis-state actions -/

/-- On basis states satisfying `P`, the gate list `gs` acts as the basis map `φ`: the column of
`listOp gs` at `z` is the basis vector `e (φ z)`. -/
def ActsAs (gs : List (Gate ι)) (P : Bits ι → Prop) (φ : Bits ι → Bits ι) : Prop :=
  ∀ z, P z → ∀ z', listOp gs z' z = if z' = φ z then 1 else 0

namespace ActsAs

variable {gs hs : List (Gate ι)} {P Q : Bits ι → Prop} {φ ψ : Bits ι → Bits ι}

lemma nil (P : Bits ι → Prop) : ActsAs ([] : List (Gate ι)) P id := by
  intro z _ z'
  simp [listOp, Matrix.one_apply]

lemma of_classical (h : ∀ g ∈ gs, Classical g) (hφ : ∀ z, P z → listFn gs z = φ z) :
    ActsAs gs P φ := by
  intro z hz z'
  rw [listOp_classical gs h, mono_apply, hφ z hz]

lemma mul_apply_right {K : Type*} (hgs : ActsAs gs P φ) (A : Matrix K (Bits ι) ℂ) {z : Bits ι}
    (hz : P z) (k : K) : (A * listOp gs) k z = A k (φ z) := by
  rw [Matrix.mul_apply]
  simp_rw [hgs z hz, mul_ite, mul_one, mul_zero]
  simp

lemma append (h₁ : ActsAs gs P φ) (h₂ : ActsAs hs Q ψ) (hPQ : ∀ z, P z → Q (φ z)) :
    ActsAs (gs ++ hs) P (ψ ∘ φ) := by
  intro z hz z'
  rw [listOp_append, h₁.mul_apply_right _ hz, h₂ _ (hPQ z hz)]
  rfl

lemma congr (h : ActsAs gs P φ) (hQ : ∀ z, Q z → P z) (hψ : ∀ z, Q z → φ z = ψ z) :
    ActsAs gs Q ψ := by
  intro z hz z'
  rw [h z (hQ z hz), hψ z hz]

/-- On operators supported on good basis states, `listOp gs` acts as the basis embedding. -/
lemma mul_eq {K : Type*} (h : ActsAs gs P φ) (E : Matrix (Bits ι) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → P z) : listOp gs * E = bemb φ * E := by
  ext z' k
  rw [Matrix.mul_apply, bemb_mul_apply]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hzk : E z k = 0
  · simp [hzk]
  · rw [h z (hE z k hzk)]
    split_ifs <;> simp

/-- Transport along an injective wire map. -/
lemma map {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ι} (hf : Function.Injective f)
    {gs : List (Gate κ)} {P : Bits κ → Prop} {φ : Bits κ → Bits κ} (h : ActsAs gs P φ) :
    ActsAs (gs.map (Gate.map f)) (fun z => P (z ∘ f))
      (fun z => Function.extend f (φ (z ∘ f)) z) := by
  intro z hz z'
  rw [listOp_map hf, liftOp_apply hf]
  by_cases hag : AgreeOff f z' z
  · rw [if_pos hag, h _ hz]
    by_cases h1 : z' ∘ f = φ (z ∘ f)
    · rw [if_pos h1, if_pos ((eq_extend_iff hf _ _ _).2 ⟨h1.symm, hag⟩)]
    · rw [if_neg h1, if_neg (fun h2 => h1 ((eq_extend_iff hf _ _ _).1 h2).1.symm)]
  · rw [if_neg hag, if_neg (fun h1 => hag ((eq_extend_iff hf _ _ _).1 h1).2)]

/-- **Conjugation of a diagonal operator.** If `gs` is undone by its reverse and acts as `φ` on
the support of `E`, then `gs⁻¹ D_θ gs E = D_{θ ∘ φ} E`. -/
lemma conj_diag {K : Type*} (h : ActsAs gs P φ) (hinv : listOp gs.reverse * listOp gs = 1)
    (θ : Bits ι → ℂ) (E : Matrix (Bits ι) K ℂ) (hE : ∀ z k, E z k ≠ 0 → P z) :
    listOp gs.reverse * mono id θ * listOp gs * E = mono id (fun z => θ (φ z)) * E := by
  have hE' : ∀ z k, (mono id (fun z => θ (φ z)) * E) z k ≠ 0 → P z := by
    intro z k hzk
    apply hE z k
    intro h0
    apply hzk
    rw [mono_id_eq_diagonal, Matrix.diagonal_mul, h0, mul_zero]
  have hDφ : mono id θ * bemb φ = bemb φ * mono id (fun z => θ (φ z)) := by
    unfold bemb
    rw [mono_mul_mono, mono_mul_mono]
    congr 1
    funext b
    simp
  calc listOp gs.reverse * mono id θ * listOp gs * E
      = listOp gs.reverse * (mono id θ * (listOp gs * E)) := by simp only [Matrix.mul_assoc]
    _ = listOp gs.reverse * (mono id θ * (bemb φ * E)) := by rw [h.mul_eq E hE]
    _ = listOp gs.reverse * (bemb φ * (mono id (fun z => θ (φ z)) * E)) := by
        rw [← Matrix.mul_assoc (mono id θ), hDφ, Matrix.mul_assoc]
    _ = listOp gs.reverse * (listOp gs * (mono id (fun z => θ (φ z)) * E)) := by
        rw [h.mul_eq _ hE']
    _ = mono id (fun z => θ (φ z)) * E := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]

end ActsAs

/-! ### Transport of identities on good-supported operators -/

section ProjOn

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The diagonal projector onto the basis states satisfying `P`. -/
noncomputable def projOn (P : Bits κ → Prop) : Op κ :=
  mono id fun z => @ite ℂ (P z) (Classical.propDecidable (P z)) 1 0

omit [DecidableEq κ] in
lemma projOn_supp (P : Bits κ → Prop) (z z' : Bits κ) (h : projOn P z z' ≠ 0) : P z := by
  unfold projOn at h
  rw [mono_apply] at h
  by_contra hz
  apply h
  split_ifs with h1 h2
  · simp only [id] at h1
    subst h1
    exact absurd h2 hz
  · rfl
  · rfl

lemma projOn_mul_of_supp {K : Type*} (P : Bits κ → Prop) (E : Matrix (Bits κ) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → P z) : projOn P * E = E := by
  ext z k
  rw [projOn, mono_id_eq_diagonal, Matrix.diagonal_mul]
  by_cases hzk : E z k = 0
  · rw [hzk, mul_zero]
  · rw [if_pos (hE z k hzk), one_mul]

lemma liftOp_projOn {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {f : κ → ι'}
    (hf : Function.Injective f) (P : Bits κ → Prop) :
    liftOp f (projOn P) = projOn (fun z => P (z ∘ f)) := by
  rw [projOn, liftOp_mono hf, projOn]
  have h1 : (fun z' : Bits ι' => Function.extend f (id (z' ∘ f)) z') = id := by
    funext z'
    exact extend_comp_self hf z'
  rw [h1]

/-- **Transport.** An identity `A Π_P = B Π_P` on the canonical wires lifts along an injective
wire map to every operator supported on states whose restriction satisfies `P`. -/
lemma liftOp_mul_eq_of_projOn {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {f : κ → ι'}
    (hf : Function.Injective f) {P : Bits κ → Prop} {A B : Op κ}
    (hAB : A * projOn P = B * projOn P) {K : Type*} (E : Matrix (Bits ι') K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → P (z ∘ f)) : liftOp f A * E = liftOp f B * E := by
  have h1 : projOn (fun z => P (z ∘ f)) * E = E := projOn_mul_of_supp _ E hE
  rw [← h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← liftOp_projOn hf, ← liftOp_mul hf,
    ← liftOp_mul hf, hAB]

end ProjOn

end Circ

/-! ### Matrix–vector products over `𝔽₂` on bit strings -/

/-- The matrix–vector product `A u` over `𝔽₂`, as a bit string. -/
def mvBits {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (u : Bits (Fin n)) : Bits (Fin m) :=
  fun i => decide (∑ j, A i j * bv (u j) = 1)

lemma bv_mvBits {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (u : Bits (Fin n)) (i : Fin m) :
    bv (mvBits A u i) = ∑ j, A i j * bv (u j) :=
  bv_decide_eq_one _

/-- Transposition: `y · (A u) = (Aᵀ y) · u`. -/
lemma zdot_mvBits {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (y : Bits (Fin m))
    (u : Bits (Fin n)) : zdot y (mvBits A u) = zdot (mvBits Aᵀ y) u := by
  unfold zdot
  simp only [bv_mvBits, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-! ### Hadamard layers on two data registers -/

namespace Circ

variable {R h : ℕ} {xr : Fin R → ι} {yr : Fin h → ι}

/-- Hadamard gates on the two data registers `xr` and `yr`. -/
def hxyLayer (xr : Fin R → ι) (yr : Fin h → ι) : List (Gate ι) :=
  hLayer (List.ofFn xr ++ List.ofFn yr)

omit [Fintype ι] [DecidableEq ι] in
lemma hxyLayer_isInvol (xr : Fin R → ι) (yr : Fin h → ι) :
    ∀ g ∈ hxyLayer xr yr, g.isInvol = true := by
  intro g hg
  simp only [hxyLayer, hLayer, List.mem_map] at hg
  obtain ⟨_, _, rfl⟩ := hg
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma cost_hxyLayer (xr : Fin R → ι) (yr : Fin h → ι) :
    ((hxyLayer xr yr).map Gate.cost).sum = 0 := by
  apply List.sum_eq_zero
  intro c hc
  simp only [hxyLayer, hLayer, List.map_map, List.mem_map] at hc
  obtain ⟨_, _, rfl⟩ := hc
  rfl

/-- `a` and `b` agree off the two data registers. -/
def OffXY (xr : Fin R → ι) (yr : Fin h → ι) (a b : Bits ι) : Prop :=
  ∀ v, (¬∃ i, xr i = v) → (¬∃ j, yr j = v) → a v = b v

instance (xr : Fin R → ι) (yr : Fin h → ι) (a b : Bits ι) : Decidable (OffXY xr yr a b) := by
  unfold OffXY; infer_instance

omit [Fintype ι] [DecidableEq ι] in
lemma OffXY.symm {a b : Bits ι} (hab : OffXY xr yr a b) : OffXY xr yr b a :=
  fun v h1 h2 => (hab v h1 h2).symm

omit [Fintype ι] [DecidableEq ι] in
lemma OffXY.trans {a b c : Bits ι} (hab : OffXY xr yr a b) (hbc : OffXY xr yr b c) :
    OffXY xr yr a c :=
  fun v h1 h2 => (hab v h1 h2).trans (hbc v h1 h2)

/-- Write `u` into `xr` and `v` into `yr`. -/
noncomputable def setXY (xr : Fin R → ι) (yr : Fin h → ι) (z : Bits ι) (u : Bits (Fin R))
    (v : Bits (Fin h)) : Bits ι :=
  regSet xr u (regSet yr v z)

section SetXY

variable (hx : Function.Injective xr) (hy : Function.Injective yr) (hxy : ∀ i j, xr i ≠ yr j)

include hx in
lemma setXY_comp_xr (z : Bits ι) (u : Bits (Fin R)) (v : Bits (Fin h)) :
    setXY xr yr z u v ∘ xr = u :=
  regSet_comp hx u _

include hy hxy in
lemma setXY_comp_yr (z : Bits ι) (u : Bits (Fin R)) (v : Bits (Fin h)) :
    setXY xr yr z u v ∘ yr = v := by
  rw [setXY, regSet_comp_of_disjoint hxy, regSet_comp hy]

lemma offXY_setXY (z : Bits ι) (u : Bits (Fin R)) (v : Bits (Fin h)) :
    OffXY xr yr (setXY xr yr z u v) z := by
  intro w h1 h2
  rw [setXY, regSet_apply_of_not_mem _ _ _ h1, regSet_apply_of_not_mem _ _ _ h2]

include hx hy hxy in
lemma eq_setXY_iff (z z' : Bits ι) (u : Bits (Fin R)) (v : Bits (Fin h)) :
    z' = setXY xr yr z u v ↔ OffXY xr yr z' z ∧ u = z' ∘ xr ∧ v = z' ∘ yr := by
  constructor
  · rintro rfl
    exact ⟨offXY_setXY z u v, (setXY_comp_xr hx z u v).symm,
      (setXY_comp_yr hy hxy z u v).symm⟩
  · rintro ⟨h1, rfl, rfl⟩
    funext w
    by_cases hw : ∃ i, xr i = w
    · obtain ⟨i, rfl⟩ := hw
      rw [setXY, regSet_apply_image hx]
      rfl
    · by_cases hw' : ∃ j, yr j = w
      · obtain ⟨j, rfl⟩ := hw'
        rw [setXY, regSet_apply_of_not_mem _ _ _ hw, regSet_apply_image hy]
        rfl
      · rw [setXY, regSet_apply_of_not_mem _ _ _ hw, regSet_apply_of_not_mem _ _ _ hw']
        exact h1 w hw hw'

omit [Fintype ι] [DecidableEq ι] in
include hx hy hxy in
lemma nodup_xy : (List.ofFn xr ++ List.ofFn yr).Nodup := by
  rw [List.nodup_append]
  refine ⟨List.nodup_ofFn.2 hx, List.nodup_ofFn.2 hy, ?_⟩
  intro a ha b hb hab
  rw [List.mem_ofFn] at ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  exact hxy i j hab

include hx hy hxy in
/-- Entries of the Hadamard layer on the two data registers. -/
lemma listOp_hxyLayer (a b : Bits ι) :
    listOp (hxyLayer xr yr) a b =
      if OffXY xr yr a b then
        invSqrt2 ^ (R + h) * sgn (zdot (a ∘ xr) (b ∘ xr) + zdot (a ∘ yr) (b ∘ yr))
      else 0 := by
  unfold hxyLayer
  rw [listOp_hLayer _ (nodup_xy hx hy hxy)]
  have hcond : (∀ v, v ∉ List.ofFn xr ++ List.ofFn yr → a v = b v) ↔ OffXY xr yr a b := by
    constructor
    · intro hv v h1 h2
      apply hv
      rw [List.mem_append, List.mem_ofFn, List.mem_ofFn]
      rintro (h | h)
      · exact h1 h
      · exact h2 h
    · intro hv v hv'
      rw [List.mem_append, List.mem_ofFn, List.mem_ofFn, not_or] at hv'
      exact hv v hv'.1 hv'.2
  by_cases hab : OffXY xr yr a b
  · rw [if_pos (hcond.2 hab), if_pos hab]
    rw [List.map_append, List.prod_append, List.map_ofFn, List.map_ofFn, List.prod_ofFn,
      List.prod_ofFn]
    simp only [Function.comp_def, hadamardMat_eq]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, ← sgn_sum,
      ← sgn_sum, sgn_add, pow_add]
    unfold zdot
    ring
  · rw [if_neg (fun h' => hab (hcond.1 h')), if_neg hab]

include hx hy hxy in
/-- Column expansion of the Hadamard layer:
`H|z⟩ = c Σ_{u,v} (-1)^{u·x + v·y} |z[x := u, y := v]⟩`. -/
lemma listOp_hxyLayer_col (z z' : Bits ι) :
    listOp (hxyLayer xr yr) z' z =
      ∑ u, ∑ v, if z' = setXY xr yr z u v then
        invSqrt2 ^ (R + h) * sgn (zdot u (z ∘ xr) + zdot v (z ∘ yr)) else 0 := by
  rw [listOp_hxyLayer hx hy hxy]
  simp_rw [eq_setXY_iff hx hy hxy z z']
  by_cases h0 : OffXY xr yr z' z
  · rw [if_pos h0]
    simp only [h0, true_and]
    rw [Finset.sum_eq_single (z' ∘ xr), Finset.sum_eq_single (z' ∘ yr)]
    · simp
    · intro v _ hv
      simp [hv]
    · simp
    · intro u _ hu
      apply Finset.sum_eq_zero
      intro v _
      simp [hu]
    · simp
  · rw [if_neg h0]
    simp [h0]

end SetXY

/-- **Hadamard transpose.** Let `gs` act on good states as `(x, y, c) ↦ (x, y ⊕ M_c x, c)`, where
the good set and `M_c` do not depend on the data registers. Then `H gs H` (Hadamards on both data
registers) acts on good states as `(x, y, c) ↦ (x ⊕ M_cᵀ y, y, c)`. -/
theorem actsAs_hTranspose (hx : Function.Injective xr) (hy : Function.Injective yr)
    (hxy : ∀ i j, xr i ≠ yr j) {P : Bits ι → Prop} (hP : ∀ z u v, P z → P (setXY xr yr z u v))
    (M : Bits ι → Matrix (Fin h) (Fin R) (ZMod 2))
    (hM : ∀ z u v, M (setXY xr yr z u v) = M z) {gs : List (Gate ι)}
    (hgs : ActsAs gs P fun z => regSet yr (bxor (z ∘ yr) (mvBits (M z) (z ∘ xr))) z) :
    ActsAs (hxyLayer xr yr ++ gs ++ hxyLayer xr yr) P
      fun z => regSet xr (bxor (z ∘ xr) (mvBits (M z)ᵀ (z ∘ yr))) z := by
  intro z hz z''
  -- the image of a data state under `gs`
  have hφ : ∀ u v, regSet yr (bxor (setXY xr yr z u v ∘ yr)
      (mvBits (M (setXY xr yr z u v)) (setXY xr yr z u v ∘ xr))) (setXY xr yr z u v) =
        setXY xr yr z u (bxor v (mvBits (M z) u)) := by
    intro u v
    rw [setXY_comp_xr hx, setXY_comp_yr hy hxy, hM, setXY, setXY,
      ← regSet_comm hx hy hxy, regSet_regSet]
  -- expand the first Hadamard layer by columns
  have hstep : (listOp (hxyLayer xr yr) * listOp gs * listOp (hxyLayer xr yr)) z'' z =
      ∑ u, ∑ v, listOp (hxyLayer xr yr) z'' (setXY xr yr z u (bxor v (mvBits (M z) u))) *
        (invSqrt2 ^ (R + h) * sgn (zdot u (z ∘ xr) + zdot v (z ∘ yr))) := by
    rw [Matrix.mul_apply]
    simp_rw [listOp_hxyLayer_col hx hy hxy z, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    rw [hgs.mul_apply_right _ (hP z u v hz), hφ]
  rw [listOp_append, listOp_append, ← Matrix.mul_assoc, hstep]
  simp_rw [listOp_hxyLayer hx hy hxy z'', setXY_comp_xr hx, setXY_comp_yr hy hxy]
  have hoff : ∀ u v, OffXY xr yr z'' (setXY xr yr z u v) ↔ OffXY xr yr z'' z := fun u v =>
    ⟨fun h1 => h1.trans (offXY_setXY z u v), fun h1 => h1.trans (offXY_setXY z u v).symm⟩
  simp_rw [hoff]
  set x := z ∘ xr with hxdef
  set y := z ∘ yr with hydef
  set x'' := z'' ∘ xr with hx''def
  set y'' := z'' ∘ yr with hy''def
  set c : ℂ := invSqrt2 ^ (R + h) with hc
  have htarget : (z'' = regSet xr (bxor x (mvBits (M z)ᵀ y)) z) ↔
      OffXY xr yr z'' z ∧ bxor x (mvBits (M z)ᵀ y) = x'' ∧ y = y'' := by
    have : regSet xr (bxor x (mvBits (M z)ᵀ y)) z = setXY xr yr z (bxor x (mvBits (M z)ᵀ y)) y := by
      rw [setXY, hydef, regSet_self hy]
    rw [this, eq_setXY_iff hx hy hxy]
  by_cases h0 : OffXY xr yr z'' z
  · simp only [if_pos h0]
    -- the exponent
    have hexp : ∀ u v, zdot x'' u + zdot y'' (bxor v (mvBits (M z) u)) + (zdot u x + zdot v y) =
        zdot (bxor (bxor x x'') (mvBits (M z)ᵀ y'')) u + zdot (bxor y y'') v := by
      intro u v
      rw [zdot_bxor_right, zdot_mvBits, zdot_bxor_left, zdot_bxor_left, zdot_bxor_left,
        zdot_comm u x, zdot_comm v y]
      ring
    have hsum : ∑ u : Bits (Fin R), ∑ v : Bits (Fin h),
        c * sgn (zdot x'' u + zdot y'' (bxor v (mvBits (M z) u))) *
          (c * sgn (zdot u x + zdot v y)) =
        c * c * ((∑ u : Bits (Fin R), sgn (zdot (bxor (bxor x x'') (mvBits (M z)ᵀ y'')) u)) *
          ∑ v : Bits (Fin h), sgn (zdot (bxor y y'') v)) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [show sgn (zdot (bxor (bxor x x'') (mvBits (M z)ᵀ y'')) u) * sgn (zdot (bxor y y'') v) =
          sgn (zdot x'' u + zdot y'' (bxor v (mvBits (M z) u))) * sgn (zdot u x + zdot v y) from by
        rw [← sgn_add, ← sgn_add, hexp]]
      ring
    rw [hsum, sum_sgn_zdot, sum_sgn_zdot]
    have hcc : c * c * (2 : ℂ) ^ R * 2 ^ h = 1 := by
      rw [hc, ← mul_pow, invSqrt2_mul_self, one_div, inv_pow, pow_add]
      field_simp
    have hiff : (bxor (bxor x x'') (mvBits (M z)ᵀ y'') = bzero ∧ bxor y y'' = bzero) ↔
        (bxor x (mvBits (M z)ᵀ y) = x'' ∧ y = y'') := by
      constructor
      · rintro ⟨h1, h2⟩
        have hyy : y'' = y := by
          rw [bxor_eq_iff, bxor_zero_right] at h2
          exact h2
        refine ⟨?_, hyy.symm⟩
        rw [bxor_eq_iff, bxor_zero_right] at h1
        rw [← hyy, h1, bxor_cancel_left]
      · rintro ⟨h1, h2⟩
        rw [← h1, ← h2, bxor_cancel_left, bxor_self, bxor_self]
        exact ⟨rfl, rfl⟩
    by_cases ht : bxor x (mvBits (M z)ᵀ y) = x'' ∧ y = y''
    · rw [if_pos (htarget.2 ⟨h0, ht⟩), if_pos (hiff.2 ht).1, if_pos (hiff.2 ht).2]
      rw [← hcc]
      ring
    · rw [if_neg (fun h' => ht (htarget.1 h').2)]
      by_cases h1 : bxor (bxor x x'') (mvBits (M z)ᵀ y'') = bzero
      · rw [if_pos h1, if_neg (fun h2 => ht (hiff.1 ⟨h1, h2⟩))]
        ring
      · rw [if_neg h1]
        ring
  · rw [if_neg (fun h' => h0 (htarget.1 h').1)]
    simp [h0]

end Circ

end Graded
