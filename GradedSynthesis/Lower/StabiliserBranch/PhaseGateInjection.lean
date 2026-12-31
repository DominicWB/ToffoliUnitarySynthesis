import GradedSynthesis.Lower.StabiliserBranch.BranchInjection

/-!
# Injection of the `T` gates of a branch

Section 10.3 of the paper, Eqs. (301) and (302). Write `T₊ = T` and `T₋ = T†`. One additional
input qubit in the state `|τ_±⟩ = (|0⟩ + e^{±iπ/4}|1⟩)/√2` replaces each `T` or `T†` gate.

* `t_injection`: `(1 ⊗ ⟨0|) CNOT (|ψ⟩ ⊗ |τ_±⟩) = 2^{-1/2} T_± |ψ⟩`, the control of the `CNOT` gate
  being any qubit of `|ψ⟩`.
* `ValidOpsT`, `phaseCount`: lists of operations of circuits without Toffoli gates, and their
  number of `T` and `T†` gates.
* `contraction_cliffordT`: the map of a list of operations with `t` such gates, applied to a
  path-sum state, is `2^{t/2}` times the contraction of a path-sum state with `t` more qubits
  against the product of the states `|τ_±⟩`.
-/

open Matrix Finset

namespace Graded.Paper.Branch

open Lower GenModel DynCircGen

/-! ### Operations of circuits without Toffoli gates -/

/-- The operation is legal on the live qubits `L` in a circuit of Clifford, `T` and `T†` gates. -/
def BranchOp.ValidT (L : Finset ℕ) : BranchOp → Prop
  | .prep w => w ∉ L
  | .gate g => g.isToffoli = false ∧ (DynCircGen24.gateLive24 L g).isSome
  | .meas w _ => (liveG L w).isSome
  | .reset w _ => (liveG L w).isSome
  | .discard w _ => w ∈ L

/-- One for a `T`, `T†` or Toffoli gate, zero for a Clifford gate and every operation that is not a
gate. The lists used here contain no Toffoli gate. -/
def BranchOp.phase : BranchOp → ℕ
  | .gate g => g.cost
  | _ => 0

/-- Every operation of the list is legal when its turn comes. -/
def ValidOpsT : Finset ℕ → List BranchOp → Prop
  | _, [] => True
  | L, o :: ops => o.ValidT L ∧ ValidOpsT (o.next L) ops

/-- The number of `T` and `T†` gates in a list of operations without Toffoli gates. -/
def phaseCount (ops : List BranchOp) : ℕ := (ops.map BranchOp.phase).sum

lemma phaseCount_cons (o : BranchOp) (ops : List BranchOp) :
    phaseCount (o :: ops) = o.phase + phaseCount ops := by
  rw [phaseCount, List.map_cons, List.sum_cons, phaseCount]

lemma BranchOp.phase_le_one (o : BranchOp) : o.phase ≤ 1 := by
  cases o with
  | gate g =>
    cases g with
    | base g => cases g <;> simp [BranchOp.phase, GenModel.Gate24.cost, Gate.cost]
    | cliff1 _ _ _ => exact Nat.zero_le 1
  | _ => exact Nat.zero_le 1

lemma BranchOp.ValidT.valid {L : Finset ℕ} {o : BranchOp} (h : o.ValidT L) (h0 : o.phase = 0) :
    o.Valid L ∧ o.tof = 0 := by
  cases o with
  | gate g =>
    refine ⟨⟨Or.inr h0, h.2⟩, ?_⟩
    cases g with
    | base g =>
      have h1 : g.isToffoli = false := h.1
      cases g <;> first | rfl | exact absurd h1 (by simp [Gate.isToffoli])
    | cliff1 _ _ _ => rfl
  | prep _ => exact ⟨h, rfl⟩
  | meas _ _ => exact ⟨h, rfl⟩
  | reset _ _ => exact ⟨h, rfl⟩
  | discard _ _ => exact ⟨h, rfl⟩

end Graded.Paper.Branch

namespace Graded.Paper.Stabiliser

open Lower hiding Gate24
open GenModel DynCircGen Branch

/-! ### The states `|τ_±⟩` and the injection of one gate -/

/-- The gate `T` for the sign `false` and `T†` for the sign `true`. -/
def tGate {ι : Type*} (σ : Bool) (w : ι) : Gate ι := if σ then .tdg w else .t w

/-- The phase `e^{iπ/4}` of `T` or `e^{-iπ/4}` of `T†`. -/
noncomputable def tPhase (σ : Bool) : ℂ := if σ then omega8inv else omega8

/-- **The input states of the injection**, `|τ_±⟩ = (|0⟩ + e^{±iπ/4}|1⟩)/√2`. -/
noncomputable def tauT (σ : Bool) : Bits Unit → ℂ :=
  fun y => ((Real.sqrt 2)⁻¹ : ℝ) * if y () then tPhase σ else 1

/-- The product of one state `|τ_±⟩` for every element of `J`, with the given signs. -/
noncomputable def tausT {J : Type*} [Fintype J] (σ : J → Bool) : Bits J → ℂ :=
  fun y => ∏ j, tauT (σ j) fun _ => y j

section Injection

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]

lemma tGate_op_apply (σ : Bool) (w : ι) (x y : Bits ι) :
    (tGate σ w).op x y = if x = y then (if y w then tPhase σ else 1) else 0 := by
  cases σ <;> rfl

/-- The map `1 ⊗ ⟨0|` on a register and one more qubit. -/
noncomputable def braZero (ι : Type) [Fintype ι] [DecidableEq ι] :
    Matrix (Bits ι) (Bits (ι ⊕ Unit)) ℂ :=
  (bemb fun z : Bits ι => (Sum.elim z fun _ => false : Bits (ι ⊕ Unit)))ᴴ

/-- The map `(1 ⊗ ⟨0|) CNOT` compares the control qubit with the additional input. -/
lemma braZero_cnot_apply (w : ι) (z y : Bits ι) (m : Bits Unit) :
    (braZero ι * (Gate.cnot (Sum.inl w) (Sum.inr ())).op) z (Sum.elim y m) =
      if y = z ∧ m = (fun _ => z w) then 1 else 0 := by
  have hop : ∀ x : Bits (ι ⊕ Unit), (Gate.cnot (Sum.inl w) (Sum.inr ())).op x (Sum.elim y m) =
      if x = Sum.elim y (fun _ => xor (m ()) (y w)) then 1 else 0 := by
    intro x
    have hf : cnotFun (Sum.inl w) (Sum.inr ()) (Sum.elim y m) =
        Sum.elim y (fun _ => xor (m ()) (y w)) := by
      rw [cnotFun, if_neg (by simp)]
      funext k
      rcases k with k | k
      · rw [Function.update_of_ne (by simp)]; rfl
      · simp
    rw [← hf]
    rfl
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.elim z fun _ => false)]
  · rw [hop, braZero, conjTranspose_apply, bemb_apply, if_pos rfl, star_one, one_mul]
    refine if_congr ⟨fun h => ?_, ?_⟩ rfl rfl
    · have h1 : z = y := funext fun i => congrFun h (Sum.inl i)
      have h2 : false = xor (m ()) (y w) := congrFun h (Sum.inr ())
      refine ⟨h1.symm, funext fun _ => ?_⟩
      rw [h1]
      revert h2
      cases m () <;> cases y w <;> simp
    · rintro ⟨rfl, rfl⟩
      rw [Bool.xor_self]
  · intro x _ hx
    rw [braZero, conjTranspose_apply, bemb_apply, if_neg hx, star_zero, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- **The injection of a `T` or `T†` gate** (Eq. (302)):
`(1 ⊗ ⟨0|) CNOT (|ψ⟩ ⊗ |τ_±⟩) = 2^{-1/2} T_± |ψ⟩`. The qubit `w` of the register is the control of
the `CNOT` gate, and the additional input its target. -/
theorem t_injection (σ : Bool) (w : ι) (ψ : Bits ι → ℂ) :
    braZero ι *ᵥ ((Gate.cnot (Sum.inl w) (Sum.inr ())).op *ᵥ tensor ψ (tauT σ)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ((tGate σ w).op *ᵥ ψ) := by
  funext z
  rw [mulVec_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [mulVec, dotProduct]
  have hs : ∀ f : Bits (ι ⊕ Unit) → ℂ, ∑ q, f q = ∑ y, ∑ m, f (Sum.elim y m) := by
    intro f
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι Unit Bool) _ _ fun q => by
      change f q = f (Sum.elim (q ∘ Sum.inl) (q ∘ Sum.inr))
      rw [Sum.elim_comp_inl_inr]
  rw [hs, Finset.sum_eq_single z, Finset.sum_eq_single (fun _ => z w), Finset.sum_eq_single z]
  · rw [braZero_cnot_apply, if_pos ⟨rfl, rfl⟩, one_mul, tGate_op_apply, if_pos rfl, tensor,
      Sum.elim_comp_inl, Sum.elim_comp_inr, tauT]
    ring
  · intro y _ hy
    rw [tGate_op_apply, if_neg (Ne.symm hy), zero_mul]
  · intro h; exact absurd (mem_univ _) h
  · intro m _ hm
    rw [braZero_cnot_apply, if_neg fun h => hm h.2, zero_mul]
  · intro h; exact absurd (mem_univ _) h
  · intro y _ hy
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [braZero_cnot_apply, if_neg fun h => hy h.1, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- The old qubits among the old qubits and one more. -/
def oldQubits : ι ⊕ ρ → ι ⊕ (ρ ⊕ Unit) := Sum.elim Sum.inl fun r => Sum.inr (Sum.inl r)

/-- Every qubit goes to itself, and the additional one to `w`. -/
def copyQubit (w : ι) : ι ⊕ (ρ ⊕ Unit) → ι ⊕ ρ :=
  Sum.elim Sum.inl (Sum.elim Sum.inr fun _ => Sum.inl w)

/-- **The injected gate** on a state with further qubits: the map `(1 ⊗ ⟨0|) CNOT` with its
additional input kept as a qubit of the state. -/
noncomputable def injP (w : ι) (φ : Bits (ι ⊕ ρ) → ℂ) : Bits (ι ⊕ (ρ ⊕ Unit)) → ℂ :=
  fun z' => if ∀ k', z' k' = z' (oldQubits (copyQubit w k')) then φ (fun k => z' (oldQubits k))
    else 0

omit [DecidableEq ι] [DecidableEq ρ] in
lemma isPS_injP (w : ι) {φ : Bits (ι ⊕ ρ) → ℂ} (hφ : IsPS φ) : IsPS (injP w φ) :=
  hφ.pullback (copyQubit w) oldQubits fun k => by rcases k with i | r <;> rfl

omit [DecidableEq ι] [DecidableEq ρ] in
lemma injP_elim (w : ι) (φ : Bits (ι ⊕ ρ) → ℂ) (z : Bits ι) (r : Bits ρ) (m : Bits Unit) :
    injP w φ (Sum.elim z (Sum.elim r m)) =
      if m = (fun _ => z w) then φ (Sum.elim z r) else 0 := by
  unfold injP
  refine if_congr ⟨fun h => funext fun i => h (Sum.inr (Sum.inr i)), fun h k' => ?_⟩
    (congrArg φ ?_) rfl
  · rcases k' with i | r | i
    · rfl
    · rfl
    · exact congrFun h i
  · funext k; rcases k with i | r <;> rfl

omit [DecidableEq ρ] in
/-- The injected gate with its additional input in the state `|τ_±⟩` is `2^{-1/2} T_±`. -/
lemma phase_injection (σ : Bool) (w : ι) (φ : Bits (ι ⊕ ρ) → ℂ) (z : Bits ι) (r : Bits ρ) :
    ∑ m, tauT σ m * injP w φ (Sum.elim z (Sum.elim r m)) =
      ((Real.sqrt 2)⁻¹ : ℝ) * actR (tGate σ w).op φ (Sum.elim z r) := by
  rw [Finset.sum_eq_single (fun _ => z w)]
  · unfold actR
    rw [Finset.sum_eq_single z, Sum.elim_comp_inl, Sum.elim_comp_inr, tGate_op_apply, if_pos rfl,
      injP_elim, if_pos rfl, tauT, mul_assoc]
    · intro y _ hy
      rw [Sum.elim_comp_inl, tGate_op_apply, if_neg (Ne.symm hy), zero_mul]
    · intro h; exact absurd (mem_univ _) h
  · intro m _ hm
    rw [injP_elim, if_neg hm, mul_zero]
  · intro h; exact absurd (mem_univ _) h

end Injection

/-! ### The contraction -/

/-- A legal operation that is not a Clifford operation is a `T` or `T†` gate on a live qubit. -/
lemma exists_tGate {L : Finset ℕ} {o : BranchOp} (hv : o.ValidT L) (h0 : o.phase ≠ 0) :
    ∃ g : Gate24 ℕ, o = .gate g ∧ g.cost = 1 ∧ ∃ (w : Wr L) (σ : Bool),
      (BranchOp.gate g).mat L = (tGate σ w).op := by
  cases o with
  | prep w => exact absurd rfl h0
  | meas w β => exact absurd rfl h0
  | reset w β => exact absurd rfl h0
  | discard w β => exact absurd rfl h0
  | gate g =>
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 hv.2
    have hm := map_val_of_gateLive24 hg'
    have e : (BranchOp.gate g).mat L = g'.op := by simp only [BranchOp.mat, hg']
    have h1 : g.cost ≠ 0 := h0
    have h2 : g.isToffoli = false := hv.1
    subst hm
    cases g' with
    | cliff1 _ _ _ => exact absurd rfl h1
    | base g' =>
      cases g' with
      | t w => exact ⟨_, rfl, rfl, w, false, e⟩
      | tdg w => exact ⟨_, rfl, rfl, w, true, e⟩
      | toffoli a b c => exact absurd h2 (Bool.noConfusion : ¬ (true = false))
      | _ => exact absurd rfl h1

/-- The inputs of one more `T` or `T†` gate. -/
def optionInputsT (J : Type) : Bits (Option J) ≃ Bits Unit × Bits J where
  toFun m := (fun _ => m none, fun j => m (some j))
  invFun p := fun q => match q with
    | none => p.1 ()
    | some j => p.2 j
  left_inv m := by
    funext o
    cases o <;> rfl
  right_inv p := rfl

/-- The qubits after one more `T` or `T†` gate. -/
def optionQubitsT (ι ρ J : Type) : ι ⊕ (ρ ⊕ Option J) ≃ ι ⊕ ((ρ ⊕ Unit) ⊕ J) where
  toFun := Sum.elim Sum.inl (Sum.elim (fun r => .inr (.inl (.inl r))) fun q => match q with
    | none => .inr (.inl (.inr ()))
    | some j => .inr (.inr j))
  invFun := Sum.elim Sum.inl (Sum.elim (Sum.elim (fun r => .inr (.inl r))
    fun _ => .inr (.inr none)) fun j => .inr (.inr (some j)))
  left_inv := by rintro (i | r | o | j) <;> rfl
  right_inv := by rintro (i | (r | i) | j) <;> rfl

/-- The signs with one more in front. -/
def consSign {J : Type} (s : Bool) (σ : J → Bool) : Option J → Bool
  | none => s
  | some j => σ j

lemma tausT_option {J : Type} [Fintype J] (s : Bool) (σ : J → Bool) (m : Bits (Option J)) :
    tausT (consSign s σ) m = tauT s (optionInputsT J m).1 * tausT σ (optionInputsT J m).2 := by
  rw [tausT, Fintype.prod_option]; rfl

/-- **The contraction theorem for `T` gates.** The map of a list of operations with `t` gates `T`
or `T†` and no Toffoli gate, applied to a path-sum state, is `2^{t/2}` times the contraction with
the product of `t` states `|τ_±⟩` of a path-sum state on `t` more qubits. -/
theorem contraction_cliffordT (ops : List BranchOp) : ∀ (L : Finset ℕ), ValidOpsT L ops →
    ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (φ : Bits (Wr L ⊕ ρ) → ℂ), IsPS φ →
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (σ : J → Bool)
      (Ψ : Bits (Wr (after L ops) ⊕ (ρ ⊕ J)) → ℂ),
      Fintype.card J = phaseCount ops ∧ IsPS Ψ ∧ ∀ z r,
        ∑ m, tausT σ m * Ψ (Sum.elim z (Sum.elim r m)) =
          (((Real.sqrt 2)⁻¹ ^ phaseCount ops : ℝ) : ℂ) *
            actR (mapOn L ops) φ (Sum.elim z r) := by
  induction ops with
  | nil =>
    intro L _ ρ _ _ φ hφ
    refine ⟨Fin 0, inferInstance, inferInstance, fun _ => false, fun z' => φ (fun k =>
      z' ((Equiv.sumCongr (Equiv.refl (Wr L)) (Equiv.sumEmpty ρ (Fin 0))).symm k)),
      rfl, hφ.reindex _, fun z r => ?_⟩
    rw [Fintype.sum_eq_single (fun _ => false) (fun m hm => absurd (Subsingleton.elim _ _) hm)]
    have h1 : actR (mapOn L []) φ (Sum.elim z r) = φ (Sum.elim z r) := congrFun (actL_one φ) _
    rw [h1]
    have h2 : phaseCount [] = 0 := rfl
    rw [h2, pow_zero, Complex.ofReal_one, one_mul]
    have h3 : tausT (fun _ : Fin 0 => false) (fun _ => false) = 1 := by simp [tausT]
    rw [h3, one_mul]
    refine congrArg φ (funext fun k => ?_)
    rcases k with k | k <;> rfl
  | cons o ops ih =>
    intro L hv ρ _ _ φ hφ
    by_cases h0 : o.phase = 0
    · obtain ⟨hv', ht⟩ := hv.1.valid h0
      obtain ⟨J, i1, i2, σ, Ψ, hJ, hΨ, hrel⟩ := ih (o.next L) hv.2 _ (isPS_actR_mat hv' ht hφ)
      refine ⟨J, i1, i2, σ, Ψ, by rw [phaseCount_cons, h0, zero_add, hJ], hΨ, fun z r => ?_⟩
      rw [phaseCount_cons, h0, zero_add]
      refine (hrel z r).trans ?_
      congr 1
      exact (congrFun (actR_mul (mapOn (o.next L) ops) (o.mat L) φ) (Sum.elim z r)).symm
    · obtain ⟨g, rfl, hg, w, s, hmat⟩ := exists_tGate hv.1 h0
      obtain ⟨J, i1, i2, σ, Ψ, hJ, hΨ, hrel⟩ := ih L hv.2 _ (isPS_injP w hφ)
      have hg1 : (BranchOp.gate g).phase = 1 := hg
      refine ⟨Option J, inferInstance, inferInstance, consSign s σ,
        fun z' => Ψ (fun k => z' ((optionQubitsT _ ρ J).symm k)), ?_, hΨ.reindex _, fun z r => ?_⟩
      · rw [Fintype.card_option, hJ, phaseCount_cons, hg1, add_comm]
      rw [phaseCount_cons]
      have hmap : mapOn L (BranchOp.gate g :: ops) = (mapOn L ops * (tGate s w).op :
          Matrix (Bits (Wr (after L ops))) (Bits (Wr L)) ℂ) :=
        congrArg (fun M : Op (Wr L) =>
          (mapOn L ops * M : Matrix (Bits (Wr (after L ops))) (Bits (Wr L)) ℂ)) hmat
      have hact := actR_mul (mapOn L ops) (tGate s w).op φ
      rw [hg1, hmap]
      refine Eq.trans ?_ (congrArg _ (congrFun hact (Sum.elim z r)).symm)
      rw [Fintype.sum_equiv (optionInputsT J) _ (fun p => tauT s p.1 * tausT σ p.2 *
        Ψ (Sum.elim z (Sum.elim (Sum.elim r p.1) p.2))) (fun m => by
          rw [tausT_option]
          refine congrArg _ (congrArg Ψ (funext fun k => ?_))
          rcases k with k | (k | k) | k <;> rfl), Fintype.sum_prod_type]
      have h1 : ∀ m₀, ∑ m₁, tauT s m₀ * tausT σ m₁ *
          Ψ (Sum.elim z (Sum.elim (Sum.elim r m₀) m₁)) =
          (((Real.sqrt 2)⁻¹ ^ phaseCount ops : ℝ) : ℂ) * ∑ y, mapOn L ops z y *
            (tauT s m₀ * injP w φ (Sum.elim y (Sum.elim r m₀))) := by
        intro m₀
        have h2 := hrel z (Sum.elim r m₀)
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, h2]
        simp only [actR, Sum.elim_comp_inl, Sum.elim_comp_inr, Finset.mul_sum]
        exact sum_congr rfl fun y _ => by ring
      simp_rw [h1]
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, phase_injection s w φ _ r]
      conv_rhs => rw [actR]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Finset.mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [pow_add, pow_one]
      push_cast
      ring

end Graded.Paper.Stabiliser
