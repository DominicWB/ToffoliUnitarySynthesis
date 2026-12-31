import GradedSynthesis.Lower.StabiliserBranch.StabiliserPathSum
import GradedSynthesis.Lower.StabiliserBranch.BranchPortion
import GradedSynthesis.Lower.StabiliserBranch.PhaseInputs

/-!
# Injection of the Toffoli gates of a branch

The operations of a branch act on path-sum states. A Clifford gate, a preparation, a projection, a
reset and a discard map path-sum states to path-sum states. A Toffoli gate is a
controlled-controlled-`Z` gate between two Hadamard gates on its target; replacing the
controlled-controlled-`Z` gate by the injection of the phase state `|τ⟩`, which compares the
three data qubits with three new input qubits, keeps the state a path-sum state and gives the
gate up to the factor `8^{-1/2}` when the new inputs are in the state `|τ⟩` (`toffoli_injection`).

`contraction`: the map of a list of operations with `t` Toffoli gates, applied to a path-sum
state, is `8^{t/2}` times the contraction of a path-sum state with `3t` more qubits against
`|τ⟩^{⊗t}`.
-/

open Matrix Finset

namespace Graded.Paper.Stabiliser

open Lower hiding Gate24
open GenModel DynCircGen Branch

/-! ### Rectangular maps on the first qubits -/

section ActR

variable {α β γ ρ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ]

/-- `(M ⊗ 1) φ`. -/
noncomputable def actR (M : Matrix (Bits α) (Bits β) ℂ) (φ : Bits (β ⊕ ρ) → ℂ) :
    Bits (α ⊕ ρ) → ℂ :=
  fun z => ∑ y, M (z ∘ Sum.inl) y * φ (Sum.elim y (z ∘ Sum.inr))

omit [Fintype α] [DecidableEq α] in
lemma actR_mul (A : Matrix (Bits α) (Bits β) ℂ) (B : Matrix (Bits β) (Bits γ) ℂ)
    (φ : Bits (γ ⊕ ρ) → ℂ) : actR (A * B) φ = actR A (actR B φ) := by
  funext z
  simp only [actR, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _

omit [Fintype α] [DecidableEq α] in
lemma actR_smul (c : ℂ) (M : Matrix (Bits α) (Bits β) ℂ) (φ : Bits (β ⊕ ρ) → ℂ) :
    actR (c • M) φ = fun z => c * actR M φ z := by
  funext z
  simp only [actR, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- New qubits in `|0⟩`: a state on more qubits that vanishes unless the new qubits are zero. -/
lemma isPS_extend {κ κ' : Type*} [Fintype κ] [Fintype κ'] {Ψ : Bits κ → ℂ} (h : IsPS Ψ)
    (j : κ → κ') (hj : Function.Injective j) {Ψ' : Bits κ' → ℂ}
    (h1 : ∀ z', (∀ k', (∀ k, j k ≠ k') → z' k' = false) → Ψ' z' = Ψ (z' ∘ j))
    (h0 : ∀ z', ¬ (∀ k', (∀ k, j k ≠ k') → z' k' = false) → Ψ' z' = 0) : IsPS Ψ' := by
  classical
  obtain ⟨r, α, Q, c, hα, hQ, hΨ⟩ := h
  refine ⟨r, fun u => Function.extend j (α u) 0, Q, c, isAff_pi fun k' => ?_, hQ, fun z' => ?_⟩
  · by_cases hk : ∃ k, j k = k'
    · obtain ⟨k, rfl⟩ := hk
      simpa only [hj.extend_apply] using hα.apply k
    · simp only [Function.extend_apply' _ _ _ hk]
      exact isAff_const _
  have key : ∀ u, toZ z' = Function.extend j (α u) 0 ↔
      (∀ k', (∀ k, j k ≠ k') → z' k' = false) ∧ toZ (z' ∘ j) = α u := by
    intro u
    constructor
    · intro hu
      refine ⟨fun k' hk' => bz_injective ?_, funext fun k => ?_⟩
      · have := congrFun hu k'
        rw [Function.extend_apply' _ _ _ (by simpa using hk')] at this
        exact this
      · have := congrFun hu (j k)
        rwa [hj.extend_apply] at this
    · rintro ⟨h1, h2⟩
      funext k'
      by_cases hk : ∃ k, j k = k'
      · obtain ⟨k, rfl⟩ := hk
        rw [hj.extend_apply, ← h2]; rfl
      · rw [Function.extend_apply' _ _ _ hk]
        change bz (z' k') = 0
        rw [h1 k' (by simpa using hk)]; rfl
  by_cases hc : ∀ k', (∀ k, j k ≠ k') → z' k' = false
  · rw [h1 z' hc, hΨ, psum, psum]
    congr 1
    exact sum_congr rfl fun u _ => if_congr
      (by rw [key u]; exact ⟨fun h' => ⟨hc, h'⟩, fun h' => h'.2⟩) rfl rfl
  · rw [h0 z' hc, psum, eq_comm, mul_eq_zero]
    exact Or.inr (sum_eq_zero fun u _ => if_neg fun h' => hc ((key u).1 h').1)

omit [DecidableEq α] in
/-- Restriction to a set of qubits, the other qubits having fixed values: the map
`M x y = [y = extend j x v]`. -/
lemma isPS_actR_restrict [Fintype ρ] [DecidableEq ρ] {φ : Bits (β ⊕ ρ) → ℂ} (hφ : IsPS φ)
    (j : α → β) (hj : Function.Injective j) (v : Bits β) (M : Matrix (Bits α) (Bits β) ℂ)
    (hM : ∀ x y, M x y = if y = Function.extend j x v then 1 else 0) : IsPS (actR M φ) := by
  have hJ : Function.Injective (Sum.map j id : α ⊕ ρ → β ⊕ ρ) := hj.sumMap Function.injective_id
  refine (hφ.restrict (Sum.map j id) hJ (Sum.elim v fun _ => false)).congr fun z => ?_
  unfold actR
  rw [Finset.sum_eq_single (Function.extend j (z ∘ Sum.inl) v)]
  · rw [hM, if_pos rfl, one_mul]
    congr 1
    funext q
    rcases q with q | q
    · rw [Sum.elim_inl]
      by_cases hq : ∃ k, j k = q
      · obtain ⟨k, rfl⟩ := hq
        have e : (Sum.inl (j k) : β ⊕ ρ) = Sum.map j id (Sum.inl k) := rfl
        rw [hj.extend_apply, e, hJ.extend_apply]; rfl
      · rw [Function.extend_apply' _ _ _ hq, Function.extend_apply' _ _ _ (by
          rintro ⟨k | k, hk⟩
          · exact hq ⟨k, by simpa using hk⟩
          · simp at hk)]
        rfl
    · have e : (Sum.inr q : β ⊕ ρ) = Sum.map j id (Sum.inr q : α ⊕ ρ) := rfl
      rw [Sum.elim_inr, e, hJ.extend_apply]; rfl
  · intro y _ hy
    rw [hM, if_neg hy, zero_mul]
  · intro h'; exact absurd (mem_univ _) h'

end ActR

/-! ### The injection of one Toffoli gate -/

section Injection

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]

/-- Two Hadamard gates around a diagonal sign. -/
lemma hadamard_sign_hadamard (a c : Bool) (f : Bool → ℂ) :
    ∑ b, hadamardMat a b * ((if c && b then -1 else 1) * ∑ b', hadamardMat b b' * f b') =
      f (xor a c) := by
  have h2 : invSqrt2 * invSqrt2 = 1 / 2 := by
    rw [invSqrt2, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h3 : ∀ x : Bool, f x = 2 * (invSqrt2 * invSqrt2) * f x := fun x => by rw [h2]; ring
  rw [h3]
  cases a <;> cases c <;>
    simp only [Fintype.sum_bool, hadamardMat, of_apply, Bool.and_true, Bool.and_false,
      Bool.true_and, Bool.false_and, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false,
      if_true, if_false, Bool.false_eq_true, one_mul] <;>
    ring

/-- The state after the first Hadamard gate on the target. -/
noncomputable def preH (t : ι) (φ : Bits (ι ⊕ ρ) → ℂ) : Bits (ι ⊕ ρ) → ℂ :=
  fun z => ∑ b : Bool, hadamardMat (z (Sum.inl t)) b * φ (Function.update z (Sum.inl t) b)

/-- The data qubit compared with a new input qubit. -/
def cmpF (c₁ c₂ t : ι) : ι ⊕ (ρ ⊕ Fin 3) → ι ⊕ ρ :=
  Sum.elim Sum.inl (Sum.elim Sum.inr fun i => Sum.inl (![c₁, c₂, t] i))

/-- The old qubits among the new ones. -/
def cmpE : ι ⊕ ρ → ι ⊕ (ρ ⊕ Fin 3) := Sum.elim Sum.inl fun r => Sum.inr (Sum.inl r)

/-- The state after the comparison of the data qubits `c₁, c₂, t` with the three new inputs. -/
noncomputable def cmpT (c₁ c₂ t : ι) (φ : Bits (ι ⊕ ρ) → ℂ) : Bits (ι ⊕ (ρ ⊕ Fin 3)) → ℂ :=
  fun z' => if ∀ k', z' k' = z' (cmpE (cmpF c₁ c₂ t k')) then φ (fun k => z' (cmpE k)) else 0

/-- **The injected gate**: a Hadamard gate, the comparison with the new inputs, and a Hadamard
gate. -/
noncomputable def injT (c₁ c₂ t : ι) (φ : Bits (ι ⊕ ρ) → ℂ) : Bits (ι ⊕ (ρ ⊕ Fin 3)) → ℂ :=
  fun z' => ∑ b : Bool, hadamardMat (z' (Sum.inl t)) b *
    cmpT c₁ c₂ t (preH t φ) (Function.update z' (Sum.inl t) b)

lemma isPS_injT (c₁ c₂ t : ι) {φ : Bits (ι ⊕ ρ) → ℂ} (hφ : IsPS φ) :
    IsPS (injT c₁ c₂ t φ) :=
  (((hφ.had (Sum.inl t)).pullback (cmpF c₁ c₂ t) cmpE
    fun k => by rcases k with i | r <;> rfl)).had (Sum.inl t)

omit [DecidableEq ι] [DecidableEq ρ] in
lemma cmpT_elim (c₁ c₂ t : ι) (φ : Bits (ι ⊕ ρ) → ℂ) (z : Bits ι) (r : Bits ρ)
    (m : Bits (Fin 3)) : cmpT c₁ c₂ t φ (Sum.elim z (Sum.elim r m)) =
      if m = ![z c₁, z c₂, z t] then φ (Sum.elim z r) else 0 := by
  unfold cmpT
  refine if_congr ⟨fun h => funext fun i => ?_, fun h k' => ?_⟩ (congrArg φ ?_) rfl
  · have := h (Sum.inr (Sum.inr i))
    simp only [Sum.elim_inr] at this
    rw [this]
    fin_cases i <;> rfl
  · rcases k' with i | r | i
    · rfl
    · rfl
    · simp only [Sum.elim_inr, h]
      fin_cases i <;> rfl
  · funext k; rcases k with i | r <;> rfl

omit [Fintype ι] in
lemma update_elim (z : Bits ι) {σ : Type*} [DecidableEq σ] (r : Bits σ) (t : ι) (b : Bool) :
    Function.update (Sum.elim z r) (Sum.inl t) b = Sum.elim (Function.update z t b) r := by
  funext q
  rcases q with q | q
  · by_cases h : q = t
    · subst h; simp
    · rw [Function.update_of_ne (by simpa using h), Sum.elim_inl, Sum.elim_inl,
        Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp), Sum.elim_inr, Sum.elim_inr]

/-- **The injection of a Toffoli gate**: with the new inputs in the state `|τ⟩`, the injected gate
is the Toffoli gate up to the factor `8^{-1/2}`. -/
theorem toffoli_injection {c₁ c₂ t : ι} (h1 : c₁ ≠ t) (h2 : c₂ ≠ t) (φ : Bits (ι ⊕ ρ) → ℂ)
    (z : Bits ι) (r : Bits ρ) :
    ∑ m, tau m * injT c₁ c₂ t φ (Sum.elim z (Sum.elim r m)) =
      ((Real.sqrt 8)⁻¹ : ℝ) * actR (Gate.toffoli c₁ c₂ t).op φ (Sum.elim z r) := by
  -- the right-hand side
  have hR : actR (Gate.toffoli c₁ c₂ t).op φ (Sum.elim z r) =
      φ (Sum.elim (Function.update z t (xor (z t) (z c₁ && z c₂))) r) := by
    have hop : (Gate.toffoli c₁ c₂ t).op = mono (tofFun c₁ c₂ t) fun _ => (1 : ℂ) := rfl
    have hf : ∀ x : Bits ι, tofFun c₁ c₂ t x = Function.update x t (xor (x t) (x c₁ && x c₂)) :=
      fun x => by rw [tofFun, if_neg (by simp [h1, h2])]
    have hinv : Function.Involutive (tofFun c₁ c₂ t) := by
      intro x
      rw [hf, hf, Function.update_idem, Function.update_self, Function.update_of_ne h1,
        Function.update_of_ne h2, Bool.xor_assoc, Bool.xor_self, Bool.xor_false,
        Function.update_eq_self]
    change actL (Gate.toffoli c₁ c₂ t).op φ (Sum.elim z r) = _
    rw [hop, actL_mono_inv _ hinv, one_mul, Sum.elim_comp_inl, Sum.elim_comp_inr, hf]
  -- the left-hand side
  have hL : ∀ m, injT c₁ c₂ t φ (Sum.elim z (Sum.elim r m)) =
      ∑ b : Bool, hadamardMat (z t) b * if m = ![z c₁, z c₂, b] then
        preH t φ (Sum.elim (Function.update z t b) r) else 0 := by
    intro m
    unfold injT
    rw [Sum.elim_inl]
    refine sum_congr rfl fun b _ => ?_
    rw [update_elim, cmpT_elim, Function.update_self, Function.update_of_ne h1,
      Function.update_of_ne h2]
  simp_rw [hL, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep : ∀ b : Bool, ∑ m, tau m * (hadamardMat (z t) b *
      if m = ![z c₁, z c₂, b] then preH t φ (Sum.elim (Function.update z t b) r) else 0) =
      ((Real.sqrt 8)⁻¹ : ℝ) * (hadamardMat (z t) b * ((if (z c₁ && z c₂) && b then -1 else 1) *
        ∑ b', hadamardMat b b' * φ (Sum.elim (Function.update z t b') r))) := by
    intro b
    rw [Finset.sum_eq_single ![z c₁, z c₂, b] (fun m _ hm => by rw [if_neg hm]; ring)
      (fun h => absurd (mem_univ _) h), if_pos rfl]
    have hp : preH t φ (Sum.elim (Function.update z t b) r) =
        ∑ b', hadamardMat b b' * φ (Sum.elim (Function.update z t b') r) := by
      unfold preH
      rw [Sum.elim_inl, Function.update_self]
      refine sum_congr rfl fun b' _ => ?_
      rw [update_elim, Function.update_idem]
    rw [hp, tau]
    exact (fun a s h S => by ring : ∀ a s h S : ℂ, a * s * (h * S) = a * (h * (s * S))) _ _ _ _
  rw [Finset.sum_congr rfl fun b _ => hstep b, ← Finset.mul_sum,
    hadamard_sign_hadamard (z t) (z c₁ && z c₂)
      (fun b' => φ (Sum.elim (Function.update z t b') r)), hR]

end Injection

/-! ### The operations that are not Toffoli gates -/

section Operations

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

lemma isPS_actL_opsProd {ι : Type} [Fintype ι] [DecidableEq ι] (gs : List (Gate ι))
    (h : ∀ g ∈ gs, g.isToffoli = false ∧ g.NoT) {φ : Bits (ι ⊕ ρ) → ℂ} (hφ : IsPS φ) :
    IsPS (actL (opsProd gs) φ) := by
  induction gs generalizing φ with
  | nil => rw [opsProd, actL_one]; exact hφ
  | cons g gs ih =>
    rw [opsProd, actL_mul]
    have hg := h g List.mem_cons_self
    exact ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) (isPS_actL_gate hg.1 hg.2 hφ)

lemma clifford_of_cost {ι : Type} {g : Gate ι} (h : g.cost = 0) : g.isToffoli = false ∧ g.NoT := by
  cases g <;> first | exact ⟨rfl, trivial⟩ | simp [Gate.cost] at h

/-- Clifford gates preserve path-sum states. -/
lemma isPS_actL_gate24 {ι : Type} [Fintype ι] [DecidableEq ι] {g : Gate24 ι} (h : g.cost = 0)
    {φ : Bits (ι ⊕ ρ) → ℂ} (hφ : IsPS φ) : IsPS (actL g.op φ) := by
  obtain ⟨ω, -, hω⟩ := g.compile_op_phase
  have h1 : ∀ g' ∈ g.compile, g'.cost = 0 := by
    have h2 := g.compile_cost
    rw [h, List.sum_eq_zero_iff] at h2
    exact fun g' hg' => h2 _ (List.mem_map_of_mem hg')
  have h3 := isPS_actL_opsProd g.compile (fun g' hg' => clifford_of_cost (h1 g' hg')) hφ
  rw [hω]
  exact (h3.smul ω).congr fun z => congrFun (actR_smul ω _ φ) z

/-- A gate placed on the live qubits is the same gate. -/
lemma map_val_of_gateLive24 {L : Finset ℕ} {g : Gate24 ℕ} {g' : Gate24 (Wr L)}
    (h : DynCircGen24.gateLive24 L g = some g') : g'.map Subtype.val = g := by
  cases g with
  | base g =>
    simp only [DynCircGen24.gateLive24, Option.map_eq_some_iff] at h
    obtain ⟨g₀, h₀, rfl⟩ := h
    exact congrArg GenModel.Gate24.base (map_val_of_gateLiveG h₀)
  | cliff1 w U hU =>
    simp only [DynCircGen24.gateLive24, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    have := val_of_liveG hu
    subst this
    rfl

lemma cost_map24 {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (f : ι → κ)
    (g : Gate24 ι) : (g.map f).cost = g.cost := by
  cases g with
  | base g => exact Gate.cost_map f g
  | cliff1 _ _ _ => rfl

/-- **Every operation other than a Toffoli gate preserves path-sum states.** -/
theorem isPS_actR_mat {L : Finset ℕ} {o : BranchOp} (hv : o.Valid L) (h0 : o.tof = 0)
    {φ : Bits (Wr L ⊕ ρ) → ℂ} (hφ : IsPS φ) : IsPS (actR (o.mat L) φ) := by
  cases o with
  | prep w =>
    set j : Wr L → Wr (insert w L) := fun l => ⟨l, Finset.mem_insert_of_mem l.2⟩ with hj
    have hji : Function.Injective j := fun a b h => Subtype.ext (congrArg (fun q => q.1) h)
    have hw : w ∉ L := hv
    have hjw : ∀ l, j l ≠ ⟨w, Finset.mem_insert_self w L⟩ := fun l h => hw (by
      have : (l : ℕ) = w := congrArg (fun q => q.1) h
      exact this ▸ l.2)
    have hp : ∀ (y : Bits (Wr L)), prepBitsG L w y ⟨w, Finset.mem_insert_self w L⟩ = false :=
      fun y => by simp [prepBitsG]
    change IsPS (fun z : Bits (Wr (insert w L) ⊕ ρ) =>
      ∑ y, bemb (prepBitsG L w) (z ∘ Sum.inl) y * φ (Sum.elim y (z ∘ Sum.inr)))
    refine isPS_extend hφ (Sum.map j id : Wr L ⊕ ρ → Wr (insert w L) ⊕ ρ)
      (hji.sumMap Function.injective_id) (fun z hz => ?_) fun z hz => ?_
    · have hz0 := hz (Sum.inl ⟨w, Finset.mem_insert_self w L⟩) (by
        rintro (l | r) h
        · exact hjw l (by simpa using h)
        · simp at h)
      have e : ∀ y : Bits (Wr L), z ∘ Sum.inl = prepBitsG L w y ↔
          y = fun l => z (Sum.inl (j l)) := by
        intro y
        constructor
        · intro h
          funext l
          have h1 := congrFun h (j l)
          have h2 : (l : ℕ) ≠ w := fun h => hw (h ▸ l.2)
          simp only [Function.comp, prepBitsG, hj, h2, dif_neg, not_false_eq_true] at h1
          exact h1.symm
        · rintro rfl
          funext l
          by_cases hl : (l : ℕ) = w
          · have : l = ⟨w, Finset.mem_insert_self w L⟩ := Subtype.ext hl
            rw [this, hp]; exact hz0
          · simp only [Function.comp, prepBitsG, hl, dif_neg, not_false_eq_true, hj]
      rw [Finset.sum_eq_single (fun l => z (Sum.inl (j l)))]
      · rw [bemb_apply, if_pos ((e _).2 rfl), one_mul]
        refine congrArg φ (funext fun q => ?_)
        rcases q with q | q <;> rfl
      · intro y _ hy
        rw [bemb_apply, if_neg fun h => hy ((e y).1 h), zero_mul]
      · intro h; exact absurd (mem_univ _) h
    · refine Finset.sum_eq_zero fun y _ => ?_
      rw [bemb_apply, if_neg, zero_mul]
      intro h
      refine hz fun k' hk' => ?_
      rcases k' with l | r
      · by_cases hl : (l : ℕ) = w
        · have h1 := congrFun h l
          have : l = ⟨w, Finset.mem_insert_self w L⟩ := Subtype.ext hl
          rw [this, hp] at h1
          rw [this]; exact h1
        · exact absurd rfl (hk' (Sum.inl ⟨l, (Finset.mem_insert.1 l.2).resolve_left hl⟩))
      · exact absurd rfl (hk' (Sum.inr r))
  | gate g =>
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 hv.2
    have hm := map_val_of_gateLive24 hg'
    have hc : g'.cost = 0 := by
      rw [← cost_map24 Subtype.val g', hm]
      rcases hv.1 with h | h
      · cases g with
        | base g =>
          have h1 : g.tof = 0 := h0
          have h2 : g.Elem := h
          cases g <;> first | rfl | exact h2.elim | exact absurd h1 one_ne_zero
        | cliff1 _ _ _ => rfl
      · exact h
    have e : (BranchOp.gate g).mat L = g'.op := by simp only [BranchOp.mat, hg']
    rw [e]
    exact isPS_actL_gate24 hc hφ
  | meas w β =>
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hv
    have e : (BranchOp.meas w β).mat L = Circ.proj u β := by simp only [BranchOp.mat, hu]; rfl
    rw [e]
    exact isPS_actL_proj hφ u β
  | reset w β =>
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hv
    have e : (BranchOp.reset w β).mat L =
        if β then (Gate.x u).op * Circ.proj u true else Circ.proj u false := by
      simp only [BranchOp.mat, hu]; rfl
    rw [e]
    cases β with
    | false => rw [if_neg (by decide)]; exact isPS_actL_proj hφ u false
    | true =>
      rw [if_pos rfl]
      have := isPS_actL_x (isPS_actL_proj hφ u true) u
      rwa [← actL_mul] at this
  | discard w β =>
    set j : Wr (L.erase w) → Wr L := fun l => ⟨l, Finset.mem_of_mem_erase l.2⟩ with hj
    have hji : Function.Injective j := fun a b h => Subtype.ext (congrArg (fun q => q.1) h)
    refine isPS_actR_restrict hφ j hji (fun _ => β) _ fun x y => ?_
    change (bemb (discBitsG L w β))ᴴ x y = _
    rw [conjTranspose_apply, bemb_apply]
    have hd : discBitsG L w β x = Function.extend j x fun _ => β := by
      funext l
      by_cases hl : (l : ℕ) = w
      · rw [Function.extend_apply' _ _ _ (by
          rintro ⟨k, rfl⟩
          exact (Finset.mem_erase.1 k.2).1 hl)]
        simp only [discBitsG, hl, dif_pos]
      · have : l = j ⟨l, Finset.mem_erase.2 ⟨hl, l.2⟩⟩ := rfl
        conv_rhs => rw [this]
        rw [hji.extend_apply]
        simp only [discBitsG, hl, dif_neg, not_false_eq_true]
    rw [hd]
    split_ifs <;> simp

/-- A legal operation with a nonzero Toffoli count is a Toffoli gate on live qubits. -/
lemma exists_toffoli {L : Finset ℕ} {o : BranchOp} (hv : o.Valid L) (h0 : o.tof ≠ 0) :
    ∃ g : Gate24 ℕ, o = .gate g ∧ g.tof = 1 ∧ ∃ a b c : Wr L, a ≠ c ∧ b ≠ c ∧
      (BranchOp.gate g).mat L = (Gate.toffoli a b c).op := by
  cases o with
  | prep w => exact absurd rfl h0
  | meas w β => exact absurd rfl h0
  | reset w β => exact absurd rfl h0
  | discard w β => exact absurd rfl h0
  | gate g =>
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 hv.2
    have hm := map_val_of_gateLive24 hg'
    have e : (BranchOp.gate g).mat L = g'.op := by simp only [BranchOp.mat, hg']
    have h1 : g.tof ≠ 0 := h0
    subst hm
    cases g' with
    | cliff1 _ _ _ => exact absurd rfl h1
    | base g' =>
      cases g' with
      | toffoli a b c =>
        refine ⟨_, rfl, rfl, a, b, c, ?_, ?_, e⟩
        · rcases hv.1 with h | h
          · intro hac
            exact h.2.1 (congrArg Subtype.val hac)
          · exact absurd h one_ne_zero
        · rcases hv.1 with h | h
          · intro hbc
            exact h.2.2 (congrArg Subtype.val hbc)
          · exact absurd h one_ne_zero
      | _ => exact absurd rfl h1

end Operations

/-! ### The contraction -/

/-- The inputs of one more Toffoli gate. -/
def optionInputs (J : Type) : Bits (Option J × Fin 3) ≃ Bits (Fin 3) × Bits (J × Fin 3) where
  toFun m := (fun i => m (none, i), fun q => m (some q.1, q.2))
  invFun p := fun q => match q.1 with
    | none => p.1 q.2
    | some j => p.2 (j, q.2)
  left_inv m := by
    funext ⟨o, i⟩
    cases o <;> rfl
  right_inv p := rfl

/-- The qubits after one more Toffoli gate. -/
def optionQubits (ι ρ J : Type) :
    ι ⊕ (ρ ⊕ Option J × Fin 3) ≃ ι ⊕ ((ρ ⊕ Fin 3) ⊕ J × Fin 3) where
  toFun := Sum.elim Sum.inl (Sum.elim (fun r => .inr (.inl (.inl r))) fun q => match q.1 with
    | none => .inr (.inl (.inr q.2))
    | some j => .inr (.inr (j, q.2)))
  invFun := Sum.elim Sum.inl (Sum.elim (Sum.elim (fun r => .inr (.inl r))
    fun i => .inr (.inr (none, i))) fun q => .inr (.inr (some q.1, q.2)))
  left_inv := by rintro (i | r | ⟨o | j, i⟩) <;> rfl
  right_inv := by rintro (i | (r | i) | ⟨j, i⟩) <;> rfl

lemma taus_option (J : Type) [Fintype J] (m : Bits (Option J × Fin 3)) :
    taus (Option J) m =
      tau (optionInputs J m).1 * taus J (optionInputs J m).2 := by
  rw [taus, Fintype.prod_option]; rfl

/-- **The contraction theorem.** The map of a list of operations with `t` Toffoli gates, applied to
a path-sum state, is `8^{t/2}` times the contraction with `|τ⟩^{⊗t}` of a path-sum state on `3t`
more qubits. -/
theorem contraction (ops : List BranchOp) : ∀ (L : Finset ℕ), ValidOps L ops →
    ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (φ : Bits (Wr L ⊕ ρ) → ℂ), IsPS φ →
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (Ψ : Bits (Wr (after L ops) ⊕ (ρ ⊕ J × Fin 3)) → ℂ),
      Fintype.card J = tofs ops ∧ IsPS Ψ ∧ ∀ z r,
        ∑ m, taus J m * Ψ (Sum.elim z (Sum.elim r m)) =
          (((Real.sqrt 8)⁻¹ ^ tofs ops : ℝ) : ℂ) * actR (mapOn L ops) φ (Sum.elim z r) := by
  induction ops with
  | nil =>
    intro L _ ρ _ _ φ hφ
    refine ⟨Fin 0, inferInstance, inferInstance, fun z' => φ (fun k =>
      z' ((Equiv.sumCongr (Equiv.refl (Wr L)) (Equiv.sumEmpty ρ (Fin 0 × Fin 3))).symm k)),
      rfl, hφ.reindex _, fun z r => ?_⟩
    rw [Fintype.sum_eq_single (fun _ => false) (fun m hm => absurd (Subsingleton.elim _ _) hm)]
    have h1 : actR (mapOn L []) φ (Sum.elim z r) = φ (Sum.elim z r) := congrFun (actL_one φ) _
    rw [h1]
    have h2 : tofs [] = 0 := rfl
    rw [h2, pow_zero, Complex.ofReal_one, one_mul]
    have h3 : taus (Fin 0) (fun _ => false) = 1 := by simp [taus]
    rw [h3, one_mul]
    refine congrArg φ (funext fun k => ?_)
    rcases k with k | k <;> rfl
  | cons o ops ih =>
    intro L hv ρ _ _ φ hφ
    have hcons : tofs (o :: ops) = o.tof + tofs ops := by simp [tofs]
    by_cases h0 : o.tof = 0
    · obtain ⟨J, i1, i2, Ψ, hJ, hΨ, hrel⟩ := ih (o.next L) hv.2 _ (isPS_actR_mat hv.1 h0 hφ)
      refine ⟨J, i1, i2, Ψ, by rw [hcons, h0, zero_add, hJ], hΨ, fun z r => ?_⟩
      rw [hcons, h0, zero_add]
      refine (hrel z r).trans ?_
      congr 1
      exact (congrFun (actR_mul (mapOn (o.next L) ops) (o.mat L) φ) (Sum.elim z r)).symm
    · obtain ⟨g, rfl, hg, a, b, c, hac, hbc, hmat⟩ := exists_toffoli hv.1 h0
      obtain ⟨J, i1, i2, Ψ, hJ, hΨ, hrel⟩ := ih L hv.2 _ (isPS_injT a b c hφ)
      refine ⟨Option J, inferInstance, inferInstance,
        fun z' => Ψ (fun k => z' ((optionQubits _ ρ J).symm k)), ?_, hΨ.reindex _, fun z r => ?_⟩
      · rw [Fintype.card_option, hJ, hcons]
        change _ = g.tof + _
        omega
      rw [hcons]
      have hmap : mapOn L (BranchOp.gate g :: ops) = (mapOn L ops * (Gate.toffoli a b c).op :
          Matrix (Bits (Wr (after L ops))) (Bits (Wr L)) ℂ) :=
        congrArg (fun M : Op (Wr L) =>
          (mapOn L ops * M : Matrix (Bits (Wr (after L ops))) (Bits (Wr L)) ℂ)) hmat
      have hg1 : (BranchOp.gate g).tof = 1 := hg
      have hact := actR_mul (mapOn L ops) (Gate.toffoli a b c).op φ
      rw [hg1, hmap]
      refine Eq.trans ?_ (congrArg _ (congrFun hact (Sum.elim z r)).symm)
      rw [Fintype.sum_equiv (optionInputs J) _ (fun p => tau p.1 * taus J p.2 *
        Ψ (Sum.elim z (Sum.elim (Sum.elim r p.1) p.2))) (fun m => by
          rw [taus_option]
          refine congrArg _ (congrArg Ψ (funext fun k => ?_))
          rcases k with k | (k | k) | ⟨k, i⟩ <;> rfl), Fintype.sum_prod_type]
      have h1 : ∀ m₀, ∑ m₁, tau m₀ * taus J m₁ * Ψ (Sum.elim z (Sum.elim (Sum.elim r m₀) m₁)) =
          (((Real.sqrt 8)⁻¹ ^ tofs ops : ℝ) : ℂ) * ∑ y, mapOn L ops z y *
            (tau m₀ * injT a b c φ (Sum.elim y (Sum.elim r m₀))) := by
        intro m₀
        have h2 := hrel z (Sum.elim r m₀)
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, h2]
        simp only [actR, Sum.elim_comp_inl, Sum.elim_comp_inr, Finset.mul_sum]
        exact sum_congr rfl fun y _ => by ring
      simp_rw [h1]
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, toffoli_injection hac hbc φ _ r]
      conv_rhs => rw [actR]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Finset.mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [pow_add, pow_one]
      push_cast
      ring

end Graded.Paper.Stabiliser
