import GradedSynthesis.Lower.PathSum
import GradedSynthesis.Lower.Paths

/-!
# Clifford+T paths as contractions of path-sum states

Let `p` be a path of steps (gates and measurement projections) on the wires `ι`, without
Toffoli gates, and let `φ` be a path-sum state on `ι ⊕ ρ`, where `ρ` are reference wires on
which the path does not act. Then `(M ⊗ 1) φ`, `M` the map of the path (`actL`), is a contraction
of one path-sum state `Ψ` on `ι ⊕ ρ ⊕ τ`, with one wire of `τ` per `T` or `T†` gate:

`(M ⊗ 1) φ (z) = ∑_{m ∈ 𝔽₂^τ} ζ^{±m} Ψ (z, m)`   (`core_basic`).

A `T` gate on wire `w` multiplies by `ζ^{z_w}`; it is replaced by a new wire carrying a copy of
`z_w` (a `CNOT` into a fresh wire) and the phase `ζ^m` of the contraction. Every other gate and
every projection keeps the path-sum form (`PathSum.lean`).

`core_elem` treats elementary paths: each Toffoli gate is first replaced by its exact
Clifford+T circuit with seven `T` or `T†` gates (`expandPath`), so `|τ| ≤ 7 · #Toffoli`.
-/

open Finset

namespace Graded

namespace Lower

/-! ### Operators acting on the first wires -/

section ActL

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι]

/-- `(M ⊗ 1) φ`: the operator `M` on the wires `ι` applied to a function on `ι ⊕ ρ`. -/
noncomputable def actL (M : Op ι) (φ : Bits (ι ⊕ ρ) → ℂ) : Bits (ι ⊕ ρ) → ℂ :=
  fun z => ∑ y, M (z ∘ Sum.inl) y * φ (Sum.elim y (z ∘ Sum.inr))

lemma actL_mul (A B : Op ι) (φ : Bits (ι ⊕ ρ) → ℂ) : actL (A * B) φ = actL A (actL B φ) := by
  funext z
  simp only [actL, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma actL_one (φ : Bits (ι ⊕ ρ) → ℂ) : actL 1 φ = φ := by
  funext z
  simp only [actL, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Sum.elim_comp_inl_inr]

/-- A monomial operator with an involutive basis map. -/
lemma actL_mono_inv (f : Bits ι → Bits ι) (hf : Function.Involutive f) (θ : Bits ι → ℂ)
    (φ : Bits (ι ⊕ ρ) → ℂ) (z : Bits (ι ⊕ ρ)) :
    actL (mono f θ) φ z = θ (f (z ∘ Sum.inl)) * φ (Sum.elim (f (z ∘ Sum.inl)) (z ∘ Sum.inr)) := by
  unfold actL
  rw [Finset.sum_eq_single (f (z ∘ Sum.inl))]
  · rw [mono_apply, if_pos (hf _).symm]
  · intro y _ hy
    rw [mono_apply, if_neg, zero_mul]
    intro h
    apply hy
    rw [h, hf]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_update_eq (x : Bits ι) (w : ι) (F : Bits ι → ℂ) :
    ∑ y, (if y = Function.update x w (y w) then F y else 0) =
      ∑ b : Bool, F (Function.update x w b) := by
  have : ∀ b : Bool, F (Function.update x w b) =
      ∑ y, if y = Function.update x w b then F y else 0 := fun b => by
    rw [Finset.sum_ite_eq']; simp
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (y w)]
  · intro b _ hb
    rw [if_neg]
    intro h
    apply hb
    rw [h, Function.update_self]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A single-qubit operator. -/
lemma actL_oneQ [DecidableEq ρ] (w : ι) (g : Matrix Bool Bool ℂ) (φ : Bits (ι ⊕ ρ) → ℂ)
    (z : Bits (ι ⊕ ρ)) :
    actL (oneQ w g) φ z =
      ∑ b : Bool, g (z (Sum.inl w)) b * φ (Function.update z (Sum.inl w) b) := by
  unfold actL
  have e : ∀ y : Bits ι, oneQ w g (z ∘ Sum.inl) y * φ (Sum.elim y (z ∘ Sum.inr)) =
      if y = Function.update (z ∘ Sum.inl) w (y w) then
        g (z (Sum.inl w)) (y w) * φ (Sum.elim y (z ∘ Sum.inr)) else 0 := by
    intro y
    rw [oneQ_apply]
    by_cases h : z ∘ Sum.inl = Function.update y w ((z ∘ Sum.inl) w)
    · rw [if_pos h, if_pos (update_eq_symm.1 h)]; rfl
    · rw [if_neg h, if_neg (fun h' => h (update_eq_symm.2 h')), zero_mul]
  simp_rw [e]
  rw [sum_update_eq (z ∘ Sum.inl) w (fun y => g (z (Sum.inl w)) (y w) *
    φ (Sum.elim y (z ∘ Sum.inr)))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Function.update_self]
  congr 2
  funext k
  rcases k with i | r
  · by_cases hi : i = w
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  · simp

end ActL

/-! ### Clifford gates and projections keep the path-sum form -/

section Clifford

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

lemma toZ_xFun_elim (z : Bits (ι ⊕ ρ)) (w : ι) :
    toZ (Sum.elim (xFun w (z ∘ Sum.inl)) (z ∘ Sum.inr)) = toZ z + Pi.single (Sum.inl w) 1 := by
  funext k
  rcases k with i | r
  · by_cases hi : i = w
    · subst hi; simp [toZ, xFun, bz_not]
    · simp [toZ, xFun, hi]
  · simp [toZ]

lemma toZ_cnot_elim (z : Bits (ι ⊕ ρ)) (c t : ι) (hct : c ≠ t) :
    toZ (Sum.elim (cnotFun c t (z ∘ Sum.inl)) (z ∘ Sum.inr)) =
      toZ z + Pi.single (Sum.inl t) (toZ z (Sum.inl c)) := by
  funext k
  rcases k with i | r
  · by_cases hi : i = t
    · subst hi; simp [toZ, cnotFun, hct, bz_xor]
    · simp [toZ, cnotFun, hct, hi]
  · simp [toZ]

variable [Fintype ι] [Fintype ρ]

lemma isPS_actL_x {φ : Bits (ι ⊕ ρ) → ℂ} (hφ : IsPS φ) (w : ι) :
    IsPS (actL (Gate.x w).op φ) := by
  have hB : IsAff (fun x : ι ⊕ ρ → ZMod 2 => x + Pi.single (Sum.inl w) 1) :=
    isAff_id.add (isAff_const (Pi.single (Sum.inl w) 1))
  refine (hφ.comp_inv (fun z => Sum.elim (xFun w (z ∘ Sum.inl)) (z ∘ Sum.inr)) _ hB
    (fun x => by rw [add_assoc, pi_add_self, add_zero]) (toZ_xFun_elim · w)).congr fun z => ?_
  rw [Gate.op_eq_mono _ rfl, actL_mono_inv _ (Gate.fn_involutive _)]
  simp [Gate.ph, Gate.fn]

lemma isPS_actL_cnot {φ : Bits (ι ⊕ ρ) → ℂ} (hφ : IsPS φ) (c t : ι) :
    IsPS (actL (Gate.cnot c t).op φ) := by
  by_cases hct : c = t
  · subst hct
    refine hφ.congr fun z => ?_
    rw [Gate.op_eq_mono _ rfl, actL_mono_inv _ (Gate.fn_involutive _)]
    simp [Gate.ph, Gate.fn, cnotFun]
  have hB : IsAff (fun x : ι ⊕ ρ → ZMod 2 => x + Pi.single (Sum.inl t) (x (Sum.inl c))) := by
    refine isAff_id.add (isAff_pi fun k => ?_)
    by_cases hk : k = Sum.inl t
    · subst hk; simpa using (isAff_id (X := ι ⊕ ρ → ZMod 2)).apply (Sum.inl c)
    · simpa [Pi.single_apply, hk] using isAff_const (X := ι ⊕ ρ → ZMod 2) (0 : ZMod 2)
  have hct' : (Sum.inl c : ι ⊕ ρ) ≠ Sum.inl t := Sum.inl_injective.ne hct
  refine (hφ.comp_inv (fun z => Sum.elim (cnotFun c t (z ∘ Sum.inl)) (z ∘ Sum.inr)) _ hB
    (fun x => by
      simp only [Pi.add_apply, Pi.single_apply, hct', if_false, add_zero]
      rw [add_assoc, ← Pi.single_add, zmod2_add_self, Pi.single_zero, add_zero])
    (fun z => toZ_cnot_elim z c t hct)).congr fun z => ?_
  rw [Gate.op_eq_mono _ rfl, actL_mono_inv _ (Gate.fn_involutive _)]
  simp [Gate.ph, Gate.fn]

omit [DecidableEq ρ] in
/-- A diagonal gate with a quadratic phase. -/
lemma isPS_actL_diag {φ : Bits (ι ⊕ ρ) → ℂ} (hφ : IsPS φ) (θ : Bits ι → ℂ)
    (D : (ι ⊕ ρ → ZMod 2) → ZMod 4) (hD : IsQ D)
    (hθ : ∀ z : Bits (ι ⊕ ρ), θ (z ∘ Sum.inl) = ipow (D (toZ z))) :
    IsPS (actL (mono id θ) φ) :=
  (hφ.phase D hD).congr fun z => by
    rw [actL_mono_inv _ (fun _ => rfl), id, hθ, Sum.elim_comp_inl_inr]

omit [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ] in
lemma phaseOn_eq (w : ι) (k : ZMod 4) (ω : ℂ) (hω : ω = ipow k) (z : Bits (ι ⊕ ρ)) :
    phaseOn w ω (z ∘ Sum.inl) = ipow (k * lift2 (toZ z (Sum.inl w))) := by
  unfold phaseOn toZ
  cases h : z (Sum.inl w)
  · simp [h, bz, lift2_zero, ipow_zero]
  · simp [h, bz, lift2_one, hω]

omit [DecidableEq ρ] in
lemma isPS_actL_phaseOn {φ : Bits (ι ⊕ ρ) → ℂ} (hφ : IsPS φ) (w : ι) (k : ZMod 4) (ω : ℂ)
    (hω : ω = ipow k) : IsPS (actL (mono id (phaseOn w ω)) φ) :=
  isPS_actL_diag hφ _ (fun x => k * lift2 (x (Sum.inl w)))
    (isQ_lift k ((isAff_id (X := ι ⊕ ρ → ZMod 2)).apply (Sum.inl w)))
    (phaseOn_eq w k ω hω)

omit [DecidableEq ρ] in
lemma isPS_actL_cz {φ : Bits (ι ⊕ ρ) → ℂ} (hφ : IsPS φ) (a b : ι) :
    IsPS (actL (mono id (czPhase a b)) φ) := by
  refine isPS_actL_diag hφ _ (fun x => 2 * lift2 (x (Sum.inl a)) * lift2 (x (Sum.inl b)))
    (isQ_lift_mul ((isAff_id (X := ι ⊕ ρ → ZMod 2)).apply _)
      ((isAff_id (X := ι ⊕ ρ → ZMod 2)).apply _)) fun z => ?_
  unfold czPhase toZ
  cases ha : z (Sum.inl a) <;> cases hb : z (Sum.inl b) <;>
    simp (config := {decide := true}) [ha, hb, bz, lift2, ipow_eq]

/-- **Every gate other than `T`, `T†` and Toffoli** keeps the path-sum form. -/
lemma isPS_actL_gate {g : Gate ι} (hg : g.isToffoli = false) (hT : g.NoT)
    {φ : Bits (ι ⊕ ρ) → ℂ} (hφ : IsPS φ) : IsPS (actL g.op φ) := by
  cases g with
  | h w => exact (hφ.had (Sum.inl w)).congr fun z => by rw [Gate.op_h, actL_oneQ]
  | x w => exact isPS_actL_x hφ w
  | z w => exact isPS_actL_phaseOn hφ w 2 (-1) (by rw [ipow_two])
  | s w =>
    exact isPS_actL_phaseOn hφ w 1 Complex.I (by rw [ipow_eq, if_neg (by decide), if_pos rfl])
  | sdg w =>
    exact isPS_actL_phaseOn hφ w 3 (-Complex.I)
      (by rw [ipow_eq, if_neg (by decide), if_neg (by decide), if_neg (by decide)])
  | cnot c t => exact isPS_actL_cnot hφ c t
  | cz a b => exact isPS_actL_cz hφ a b
  | t w => exact absurd hT id
  | tdg w => exact absurd hT id
  | toffoli c₁ c₂ t => exact absurd hg (by simp [Gate.isToffoli])

omit [DecidableEq ρ] in
/-- **Projections** keep the path-sum form. -/
lemma isPS_actL_proj {φ : Bits (ι ⊕ ρ) → ℂ} (hφ : IsPS φ) (w : ι) (b : Bool) :
    IsPS (actL (Circ.proj w b) φ) :=
  (hφ.proj (Sum.inl w) b).congr fun z => by
    rw [Circ.proj, actL_mono_inv _ (fun _ => rfl), id, Sum.elim_comp_inl_inr]
    simp only [Function.comp, ite_mul, one_mul, zero_mul]

end Clifford

/-! ### `T` gates: copies and phases -/

/-- The phase `ζ^{± m}` of a contraction over the copy wires `τ`. -/
noncomputable def zphase {τ : Type*} [Fintype τ] (σ : τ → Bool) (m : Bits τ) : ℂ :=
  ∏ l, if m l then (if σ l then omega8 else omega8inv) else 1

section Copy

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-- The wire copied into the new wire. -/
def cpF (w : ι) : ι ⊕ (ρ ⊕ Unit) → ι ⊕ ρ := Sum.elim Sum.inl (Sum.elim Sum.inr fun _ => Sum.inl w)

/-- The old wires among the new ones. -/
def cpE : ι ⊕ ρ → ι ⊕ (ρ ⊕ Unit) := Sum.elim Sum.inl fun r => Sum.inr (Sum.inl r)

/-- The state with wire `w` copied into a new wire. -/
noncomputable def copyT (w : ι) (φ : Bits (ι ⊕ ρ) → ℂ) : Bits (ι ⊕ (ρ ⊕ Unit)) → ℂ :=
  fun z' => if ∀ k', z' k' = z' (cpE (cpF w k')) then φ (fun k => z' (cpE k)) else 0

lemma isPS_copyT (w : ι) {φ : Bits (ι ⊕ ρ) → ℂ} (hφ : IsPS φ) : IsPS (copyT w φ) :=
  hφ.pullback (cpF w) cpE fun k => by rcases k with i | r <;> rfl

lemma sum_bits_unit {M : Type*} [AddCommMonoid M] (G : Bits Unit → M) :
    ∑ m, G m = ∑ b : Bool, G (fun _ => b) :=
  Fintype.sum_equiv (Equiv.funUnique Unit Bool) _ _ fun m => by
    congr 1

/-- **A `T` or `T†` gate as a contraction with a copy.** -/
lemma tphase_eq_copy (w : ι) (σ₀ : Bool) (φ : Bits (ι ⊕ ρ) → ℂ) (z : Bits (ι ⊕ ρ)) :
    (if z (Sum.inl w) then (if σ₀ then omega8 else omega8inv) else 1) * φ z =
      ∑ m : Bits Unit, zphase (fun _ => σ₀) m *
        copyT w φ (Sum.elim (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) m)) := by
  rw [sum_bits_unit, Finset.sum_eq_single (z (Sum.inl w))]
  · have hc : ∀ k', (Sum.elim (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) fun _ => z (Sum.inl w)) :
        Bits (ι ⊕ (ρ ⊕ Unit))) k' = Sum.elim (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr)
          fun _ => z (Sum.inl w)) (cpE (cpF w k')) := by
      intro k'
      rcases k' with i | r | u <;> rfl
    rw [copyT, if_pos hc]
    have hz : (fun k => (Sum.elim (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) fun _ => z (Sum.inl w)) :
        Bits (ι ⊕ (ρ ⊕ Unit))) (cpE k)) = z := by
      funext k; rcases k with i | r <;> rfl
    rw [hz, zphase, Fintype.prod_unique]
  · intro b _ hb
    rw [copyT, if_neg, mul_zero]
    intro h
    exact hb (h (Sum.inr (Sum.inr ())))
  · intro h; exact absurd (Finset.mem_univ _) h

end Copy

/-! ### The contraction theorem -/

section Core

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The non-Clifford cost of a step: one for `T`, `T†` and Toffoli. -/
def Step.cost : Step ι → ℕ
  | Step.gate g => g.cost
  | Step.meas _ _ => 0

/-- The step is not a Toffoli gate. -/
def Step.NoTof : Step ι → Prop
  | Step.gate g => g.isToffoli = false
  | Step.meas _ _ => True

/-- Moving the copy wire of a `T` gate into the list of copy wires. -/
def asF {ρ τ : Type} : ι ⊕ (ρ ⊕ (Unit ⊕ τ)) → ι ⊕ ((ρ ⊕ Unit) ⊕ τ) :=
  Sum.elim Sum.inl (Sum.elim (fun r => Sum.inr (Sum.inl (Sum.inl r)))
    (Sum.elim (fun u => Sum.inr (Sum.inl (Sum.inr u))) fun m => Sum.inr (Sum.inr m)))

/-- The inverse of `asF`. -/
def asE {ρ τ : Type} : ι ⊕ ((ρ ⊕ Unit) ⊕ τ) → ι ⊕ (ρ ⊕ (Unit ⊕ τ)) :=
  Sum.elim Sum.inl (Sum.elim (Sum.elim (fun r => Sum.inr (Sum.inl r))
    fun u => Sum.inr (Sum.inr (Sum.inl u))) fun m => Sum.inr (Sum.inr (Sum.inr m)))

lemma zphase_elim {τ τ' : Type} [Fintype τ] [Fintype τ'] (σ : τ → Bool) (σ' : τ' → Bool)
    (m : Bits (τ ⊕ τ')) :
    zphase (Sum.elim σ σ') m = zphase σ (m ∘ Sum.inl) * zphase σ' (m ∘ Sum.inr) := by
  unfold zphase
  rw [Fintype.prod_sum_type]
  rfl

/-- One `T` or `T†` gate followed by the rest of the path. -/
lemma core_T_step {ρ : Type} [Fintype ρ] [DecidableEq ρ] (M : Op ι) (w : ι) (σ₀ : Bool)
    (φ : Bits (ι ⊕ ρ) → ℂ) {τ : Type} [Fintype τ] [DecidableEq τ] (σ : τ → Bool)
    (Ψ : Bits (ι ⊕ ((ρ ⊕ Unit) ⊕ τ)) → ℂ)
    (hrel : ∀ z, actL M (copyT w φ) z =
      ∑ m : Bits τ, zphase σ m * Ψ (Sum.elim (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) m)))
    (z : Bits (ι ⊕ ρ)) :
    actL M (fun z => (if z (Sum.inl w) then (if σ₀ then omega8 else omega8inv) else 1) * φ z) z =
      ∑ mm : Bits (Unit ⊕ τ), zphase (Sum.elim (fun _ => σ₀) σ) mm *
        (fun z'' : Bits (ι ⊕ (ρ ⊕ (Unit ⊕ τ))) => Ψ (fun k => z'' (asE k)))
          (Sum.elim (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) mm)) := by
  -- expand the phase as a contraction and exchange the sums
  have h1 : actL M (fun z => (if z (Sum.inl w) then (if σ₀ then omega8 else omega8inv) else 1) *
      φ z) z = ∑ m : Bits Unit, zphase (fun _ => σ₀) m *
        actL M (copyT w φ) (Sum.elim (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) m)) := by
    unfold actL
    simp_rw [tphase_eq_copy w σ₀ φ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    ring
  rw [h1]
  simp_rw [hrel, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow Unit τ Bool)
    (fun mm => zphase (Sum.elim (fun _ => σ₀) σ) mm * Ψ (fun k =>
      (Sum.elim (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) mm) : Bits (ι ⊕ (ρ ⊕ (Unit ⊕ τ))))
        (asE k))) _ fun mm => ?_]
  rw [zphase_elim, mul_assoc]
  show _ = zphase (fun _ => σ₀) (mm ∘ Sum.inl) * (zphase σ (mm ∘ Sum.inr) *
    Ψ (Sum.elim (z ∘ Sum.inl) (Sum.elim (Sum.elim (z ∘ Sum.inr) (mm ∘ Sum.inl)) (mm ∘ Sum.inr))))
  refine congrArg _ (congrArg _ (congrArg Ψ ?_))
  funext k
  rcases k with i | (r | u) | m <;> rfl

/-- **The contraction theorem** for paths without Toffoli gates. -/
theorem core_basic (p : List (Step ι)) (hp : ∀ s ∈ p, s.NoTof) :
    ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (φ : Bits (ι ⊕ ρ) → ℂ), IsPS φ →
      ∃ (τ : Type) (_ : Fintype τ) (_ : DecidableEq τ) (σ : τ → Bool)
        (Ψ : Bits (ι ⊕ (ρ ⊕ τ)) → ℂ),
        Fintype.card τ ≤ (p.map Step.cost).sum ∧ IsPS Ψ ∧
        ∀ z : Bits (ι ⊕ ρ), actL (evalPath p) φ z =
          ∑ m : Bits τ, zphase σ m * Ψ (Sum.elim (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) m)) := by
  induction p with
  | nil =>
    intro ρ _ _ φ hφ
    refine ⟨Empty, inferInstance, inferInstance, Empty.elim,
      fun z'' => φ (Sum.elim (z'' ∘ Sum.inl) fun r => z'' (Sum.inr (Sum.inl r))), by simp,
      ?_, fun z => ?_⟩
    · refine (hφ.pullback (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim))
        (Sum.elim Sum.inl fun r => Sum.inr (Sum.inl r))
        (fun k => by rcases k with i | r <;> rfl)).congr fun z'' => ?_
      rw [if_pos (fun k' => by rcases k' with i | r | e; rfl; rfl; exact e.elim)]
      congr 1
      funext k; rcases k with i | r <;> rfl
    · rw [evalPath, actL_one, Fintype.sum_unique, zphase, Finset.univ_eq_empty,
        Finset.prod_empty, one_mul]
      beta_reduce
      congr 1
      funext k; rcases k with i | r <;> rfl
  | cons s p ih =>
    intro ρ _ _ φ hφ
    have hp' : ∀ s ∈ p, s.NoTof := fun s' hs' => hp s' (List.mem_cons_of_mem _ hs')
    have hs : s.NoTof := hp s List.mem_cons_self
    rw [evalPath, actL_mul]
    -- a step that keeps the path-sum form
    have clifford : IsPS (actL s.op φ) → s.cost = 0 →
        ∃ (τ : Type) (_ : Fintype τ) (_ : DecidableEq τ) (σ : τ → Bool)
          (Ψ : Bits (ι ⊕ (ρ ⊕ τ)) → ℂ),
          Fintype.card τ ≤ ((s :: p).map Step.cost).sum ∧ IsPS Ψ ∧
          ∀ z : Bits (ι ⊕ ρ), actL (evalPath p) (actL s.op φ) z =
            ∑ m : Bits τ, zphase σ m * Ψ (Sum.elim (z ∘ Sum.inl)
              (Sum.elim (z ∘ Sum.inr) m)) := by
      intro h1 h0
      obtain ⟨τ, i1, i2, σ, Ψ, hc, hΨ, hrel⟩ := ih hp' _ h1
      exact ⟨τ, i1, i2, σ, Ψ, by simpa [h0] using hc, hΨ, hrel⟩
    -- a `T` or `T†` gate
    have tgate : ∀ (w : ι) (σ₀ : Bool), (actL s.op φ = fun z =>
        (if z (Sum.inl w) then (if σ₀ then omega8 else omega8inv) else 1) * φ z) →
        s.cost = 1 →
        ∃ (τ : Type) (_ : Fintype τ) (_ : DecidableEq τ) (σ : τ → Bool)
          (Ψ : Bits (ι ⊕ (ρ ⊕ τ)) → ℂ),
          Fintype.card τ ≤ ((s :: p).map Step.cost).sum ∧ IsPS Ψ ∧
          ∀ z : Bits (ι ⊕ ρ), actL (evalPath p) (actL s.op φ) z =
            ∑ m : Bits τ, zphase σ m * Ψ (Sum.elim (z ∘ Sum.inl)
              (Sum.elim (z ∘ Sum.inr) m)) := by
      intro w σ₀ hop h1
      obtain ⟨τ, i1, i2, σ, Ψ, hc, hΨ, hrel⟩ := ih hp' (copyT w φ) (isPS_copyT w hφ)
      refine ⟨Unit ⊕ τ, inferInstance, inferInstance, Sum.elim (fun _ => σ₀) σ,
        fun z'' => Ψ (fun k => z'' (asE k)), ?_, ?_, fun z => ?_⟩
      · simp only [List.map_cons, List.sum_cons, h1, Fintype.card_sum, Fintype.card_unit]
        omega
      · refine (hΨ.pullback asF asE fun k => ?_).congr fun z'' => ?_
        · rcases k with i | (r | u) | m <;> rfl
        · rw [if_pos (fun k' => by rcases k' with i | r | u | m <;> rfl)]
      · rw [hop]
        exact core_T_step _ w σ₀ φ σ Ψ hrel z
    cases s with
    | meas w b =>
      exact clifford (isPS_actL_proj hφ w b) rfl
    | gate g =>
      cases g with
      | t w =>
        refine tgate w true ?_ rfl
        funext z
        rw [Step.op, Gate.op_eq_mono _ rfl, actL_mono_inv _ (fun _ => rfl)]
        simp [Gate.fn, Gate.ph, phaseOn]
      | tdg w =>
        refine tgate w false ?_ rfl
        funext z
        rw [Step.op, Gate.op_eq_mono _ rfl, actL_mono_inv _ (fun _ => rfl)]
        simp [Gate.fn, Gate.ph, phaseOn]
      | toffoli c₁ c₂ t => exact absurd hs (by simp [Step.NoTof, Gate.isToffoli])
      | h w => exact clifford (isPS_actL_gate (g := Gate.h w) rfl trivial hφ) rfl
      | x w => exact clifford (isPS_actL_gate (g := Gate.x w) rfl trivial hφ) rfl
      | z w => exact clifford (isPS_actL_gate (g := Gate.z w) rfl trivial hφ) rfl
      | s w => exact clifford (isPS_actL_gate (g := Gate.s w) rfl trivial hφ) rfl
      | sdg w => exact clifford (isPS_actL_gate (g := Gate.sdg w) rfl trivial hφ) rfl
      | cnot c t => exact clifford (isPS_actL_gate (g := Gate.cnot c t) rfl trivial hφ) rfl
      | cz a b => exact clifford (isPS_actL_gate (g := Gate.cz a b) rfl trivial hφ) rfl

end Core

end Lower

end Graded
