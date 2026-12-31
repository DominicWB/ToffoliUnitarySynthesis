import GradedSynthesis.Closures.CliffordNormalizer.FullClifford
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Stabiliser states

A signed Pauli operator on the qubits `κ` is `± ⨂ⱼ Pⱼ` with `Pⱼ ∈ {I, X, Y, Z}`
(`SignedPauli`, `SignedPauli.op`). A stabiliser state is a unit vector fixed by `|κ|`
independent commuting signed Pauli operators (`IsStabiliserState`).

* `stabilised_transfer`: if one family of `|κ|` independent signed Pauli operators fixes two
  vectors, their nonzero amplitudes are related by the same powers of `i`.
* `stabilised_unique`: such a family fixes only one state, up to a scalar.
* `IsStabiliserState.amplitude`: the nonzero amplitudes of a stabiliser state differ by powers
  of `i`.
* `card_generators`: a family of generators takes `|κ| (2 |κ| + 1)` bits.
-/

open Matrix Finset

namespace Graded.Paper.Stabiliser

open Lower

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ### Signed Pauli operators -/

/-- The one-qubit Pauli matrix with `X`-part `a` and `Z`-part `b`: `I, Z, X, Y`. -/
def pauli1 (a b : ZMod 2) : Matrix Bool Bool ℂ :=
  if a = 0 then (if b = 0 then 1 else pauliZ) else (if b = 0 then pauliX else pauliY)

/-- **A signed Pauli operator** `± ⨂ⱼ Pⱼ` on the qubits `κ`, given by the `X`-part and the
`Z`-part of every factor and a sign. -/
@[ext] structure SignedPauli (κ : Type*) where
  /-- The qubits on which the factor is `X` or `Y`. -/
  x : κ → ZMod 2
  /-- The qubits on which the factor is `Z` or `Y`. -/
  z : κ → ZMod 2
  /-- Whether the sign is negative. -/
  neg : Bool

namespace SignedPauli

/-- The matrix `± ⨂ⱼ Pⱼ`. -/
noncomputable def op (P : SignedPauli κ) : Op κ :=
  Matrix.of fun u v => (if P.neg then -1 else 1) * ∏ j, pauli1 (P.x j) (P.z j) (u j) (v j)

/-- The vector of the `X`-part and the `Z`-part over the field of two elements. -/
def vec (P : SignedPauli κ) : κ ⊕ κ → ZMod 2 := Sum.elim P.x P.z

/-- Signed Pauli operators as triples. -/
def equivProd (κ : Type*) : SignedPauli κ ≃ (κ → ZMod 2) × (κ → ZMod 2) × Bool where
  toFun P := (P.x, P.z, P.neg)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (SignedPauli κ) := Fintype.ofEquiv _ (equivProd κ).symm

/-- A signed Pauli operator on `m` qubits takes `2m + 1` bits. -/
theorem card : Fintype.card (SignedPauli κ) = 2 ^ (2 * Fintype.card κ + 1) := by
  rw [Fintype.card_congr (equivProd κ)]
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_bool]
  ring

end SignedPauli

/-- The family `g` of signed Pauli operators fixes the vector `ψ`. -/
def Fixes {J : Type*} (g : J → SignedPauli κ) (ψ : Bits κ → ℂ) : Prop :=
  ∀ j, (g j).op *ᵥ ψ = ψ

/-- **Stabiliser states**: unit vectors fixed by `|κ|` independent commuting signed Pauli
operators on the qubits `κ`. -/
structure IsStabiliserState (ψ : Bits κ → ℂ) : Prop where
  /-- The state is normalised. -/
  normalised : nsq ψ = 1
  /-- Independent commuting generators, one for every qubit. -/
  generators : ∃ g : κ → SignedPauli κ, (∀ i j, Commute (g i).op (g j).op) ∧
    LinearIndependent (ZMod 2) (fun i => (g i).vec) ∧ Fixes g ψ

/-! ### The action on amplitudes -/

/-- The basis state `u + x`. -/
def shift (x : κ → ZMod 2) (u : Bits κ) : Bits κ := fun j => decide (bz (u j) + x j = 1)

omit [Fintype κ] [DecidableEq κ] in
lemma toZ_shift (x : κ → ZMod 2) (u : Bits κ) : toZ (shift x u) = toZ u + x := by
  funext j
  have key : ∀ a : ZMod 2, bz (decide (a = 1)) = a := by decide
  exact key (bz (u j) + x j)

omit [Fintype κ] [DecidableEq κ] in
lemma shift_shift (x x' : κ → ZMod 2) (u : Bits κ) : shift x' (shift x u) = shift (x + x') u :=
  toZ_injective (by simp only [toZ_shift, add_assoc])

omit [Fintype κ] [DecidableEq κ] in
lemma shift_of_sub {v v' : Bits κ} : shift (toZ v + toZ v') v = v' :=
  toZ_injective (by rw [toZ_shift, ← add_assoc, pi_add_self, zero_add])

/-- The sign `(-1)^{z · a}` as an element of `ℤ/4`. -/
def tw (z a : κ → ZMod 2) : ZMod 4 := 2 * lift2 (z ⬝ᵥ a)

lemma two_lift2_add (a b : ZMod 2) : 2 * lift2 (a + b) = 2 * lift2 a + 2 * lift2 b := by
  revert a b; decide

lemma two_lift2_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    2 * lift2 (∑ a ∈ s, f a) = ∑ a ∈ s, 2 * lift2 (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lift2]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, two_lift2_add, ih]

omit [DecidableEq κ] in
lemma tw_add_right (z a b : κ → ZMod 2) : tw z (a + b) = tw z a + tw z b := by
  rw [tw, dotProduct_add, two_lift2_add]; rfl

omit [DecidableEq κ] in
lemma tw_add_left (z z' a : κ → ZMod 2) : tw (z + z') a = tw z a + tw z' a := by
  rw [tw, add_dotProduct, two_lift2_add]; rfl

lemma two_lift2_inj {a b : ZMod 2} (h : 2 * lift2 a = 2 * lift2 b) : a = b := by
  revert a b; decide

lemma ipow_sum {α : Type*} (s : Finset α) (f : α → ZMod 4) :
    ipow (∑ a ∈ s, f a) = ∏ a ∈ s, ipow (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ipow_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, ipow_add, ih]

lemma ipow_injective : Function.Injective ipow := by
  intro a b h
  have hI : Complex.I ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this
  have hI2 : Complex.I ≠ -1 := by intro h; have := congrArg Complex.re h; simp at this
  have hI3 : -Complex.I ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this
  have hI4 : (-1 : ℂ) ≠ 1 := by norm_num
  have hI5 : Complex.I ≠ -Complex.I := by
    intro h; have := congrArg Complex.im h; norm_num at this
  have hI6 : -Complex.I ≠ -1 := by intro h; have := congrArg Complex.re h; simp at this
  have e1 : (1 : ZMod 4) ≠ 0 := by decide
  have e2 : (2 : ZMod 4) ≠ 0 := by decide
  have e3 : (2 : ZMod 4) ≠ 1 := by decide
  have e4 : (3 : ZMod 4) ≠ 0 := by decide
  have e5 : (3 : ZMod 4) ≠ 1 := by decide
  have e6 : (3 : ZMod 4) ≠ 2 := by decide
  rw [ipow_eq, ipow_eq] at h
  rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases b with rfl | rfl | rfl | rfl <;>
    simp only [if_true, if_false, e1, e2, e3, e4, e5, e6] at h <;>
    first
      | rfl
      | exact absurd h ‹_›
      | exact absurd h.symm ‹_›

/-- The vector `ψ` is fixed by `i^k Z^z X^x`, in terms of amplitudes. -/
def Fix (x z : κ → ZMod 2) (k : ZMod 4) (ψ : Bits κ → ℂ) : Prop :=
  ∀ u, ψ u = ipow (k + tw z (toZ u)) * ψ (shift x u)

/-- The phase exponent of a signed Pauli operator. -/
def SignedPauli.k (P : SignedPauli κ) : ZMod 4 :=
  (if P.neg then 2 else 0) + ∑ j, 3 * lift2 (P.x j) * lift2 (P.z j)

lemma pauli1_shift (a b : ZMod 2) (u : Bool) :
    pauli1 a b u (decide (bz u + a = 1)) =
      ipow (3 * lift2 a * lift2 b + 2 * lift2 (b * bz u)) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> cases u <;>
    simp +decide [pauli1, pauliX, pauliY, pauliZ, bz, lift2_zero, lift2_one, ipow_eq,
      Matrix.one_apply]

lemma pauli1_ne (a b : ZMod 2) (u v : Bool) (h : v ≠ decide (bz u + a = 1)) :
    pauli1 a b u v = 0 := by
  have e : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> cases u <;>
    cases v <;> simp_all [pauli1, pauliX, pauliY, pauliZ, bz]

/-- The action of a signed Pauli operator on amplitudes. -/
lemma SignedPauli.op_mulVec (P : SignedPauli κ) (ψ : Bits κ → ℂ) (u : Bits κ) :
    (P.op *ᵥ ψ) u = ipow (P.k + tw P.z (toZ u)) * ψ (shift P.x u) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (shift P.x u)]
  · congr 1
    rw [op, of_apply]
    have h1 : ∏ j, pauli1 (P.x j) (P.z j) (u j) (shift P.x u j) =
        ipow (∑ j, (3 * lift2 (P.x j) * lift2 (P.z j) + 2 * lift2 (P.z j * bz (u j)))) := by
      rw [ipow_sum]
      exact prod_congr rfl fun j _ => pauli1_shift _ _ _
    have hk : ipow (if P.neg then 2 else 0) = if P.neg then -1 else 1 := by
      cases P.neg <;> simp [ipow_zero, ipow_two]
    rw [h1, sum_add_distrib, ← two_lift2_sum, SignedPauli.k, add_assoc,
      ipow_add (if P.neg then 2 else 0), hk]
    rfl
  · intro v _ hv
    have : ∃ j, v j ≠ shift P.x u j := by
      by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨j, hj⟩ := this
    rw [op, of_apply, prod_eq_zero (mem_univ j) (pauli1_ne _ _ _ _ hj), mul_zero, zero_mul]
  · intro h; exact absurd (mem_univ _) h

lemma op_fix_iff (P : SignedPauli κ) (ψ : Bits κ → ℂ) :
    P.op *ᵥ ψ = ψ ↔ Fix P.x P.z P.k ψ := by
  constructor
  · intro h u; rw [← P.op_mulVec, h]
  · intro h; funext u; rw [P.op_mulVec, ← h u]

omit [DecidableEq κ] in
lemma fix_zero (ψ : Bits κ → ℂ) : Fix 0 0 0 ψ := fun u => by
  have h1 : tw 0 (toZ u) = 0 := by simp [tw, lift2_zero]
  have h2 : shift 0 u = u := toZ_injective (by rw [toZ_shift, add_zero])
  rw [h1, h2, add_zero, ipow_zero, one_mul]

omit [DecidableEq κ] in
lemma Fix.comp {x z x' z' : κ → ZMod 2} {k k' : ZMod 4} {ψ : Bits κ → ℂ} (h : Fix x z k ψ)
    (h' : Fix x' z' k' ψ) : Fix (x + x') (z + z') (k + k' + tw z' x) ψ := fun u => by
  rw [h u, h' (shift x u), shift_shift, toZ_shift, ← mul_assoc, ← ipow_add, tw_add_right,
    tw_add_left]
  congr 2; ring

omit [DecidableEq κ] in
/-- Two operators `i^k Z^z X^x` fixing one nonzero vector commute. -/
lemma Fix.comm {x z x' z' : κ → ZMod 2} {k k' : ZMod 4} {ψ : Bits κ → ℂ} (h : Fix x z k ψ)
    (h' : Fix x' z' k' ψ) (hψ : ψ ≠ 0) : z' ⬝ᵥ x = z ⬝ᵥ x' := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 hψ
  have e1 := h.comp h' u
  have e2 := h'.comp h u
  rw [add_comm x' x] at e2
  have hw : ψ (shift (x + x') u) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at e1; exact hu e1
  have e3 := ipow_injective (mul_right_cancel₀ hw (e1.symm.trans e2))
  rw [tw_add_left, tw_add_left] at e3
  exact two_lift2_inj (by
    change tw z' x = tw z x'
    linear_combination e3)

lemma commute_of_fixes {P P' : SignedPauli κ} {ψ : Bits κ → ℂ} (h : P.op *ᵥ ψ = ψ)
    (h' : P'.op *ᵥ ψ = ψ) (hψ : ψ ≠ 0) : Commute P.op P'.op := by
  have hc := ((op_fix_iff P ψ).1 h).comm ((op_fix_iff P' ψ).1 h') hψ
  have hv : ∀ φ : Bits κ → ℂ, (P.op * P'.op) *ᵥ φ = (P'.op * P.op) *ᵥ φ := by
    intro φ
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    funext u
    rw [P.op_mulVec, P'.op_mulVec, P'.op_mulVec, P.op_mulVec, shift_shift, shift_shift,
      add_comm P'.x P.x, toZ_shift, toZ_shift, tw_add_right, tw_add_right, ← mul_assoc,
      ← mul_assoc, ← ipow_add, ← ipow_add]
    have : tw P'.z P.x = tw P.z P'.x := by unfold tw; rw [hc]
    rw [this]
    congr 2; ring
  exact Matrix.ext_of_mulVec_single fun u => hv _

/-- An operator `i^k Z^z X^x` fixing a nonzero vector is a signed Pauli operator. -/
lemma Fix.exists_signed {x z : κ → ZMod 2} {k : ZMod 4} {ψ : Bits κ → ℂ} (h : Fix x z k ψ)
    (hψ : ψ ≠ 0) : ∃ P : SignedPauli κ, P.x = x ∧ P.z = z ∧ P.op *ᵥ ψ = ψ := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 hψ
  have e1 := h.comp h u
  have h2 : shift (x + x) u = u := toZ_injective (by rw [toZ_shift, pi_add_self, add_zero])
  rw [h2] at e1
  have e2 : ipow (k + k + tw z x + tw (z + z) (toZ u)) = ipow 0 := by
    rw [ipow_zero]
    exact mul_right_cancel₀ hu (by rw [← e1, one_mul])
  have e3 := ipow_injective e2
  rw [pi_add_self] at e3
  have e4 : tw 0 (toZ u) = 0 := by simp [tw, lift2_zero]
  rw [e4, add_zero] at e3
  -- the phase agrees with the number of factors `Y` modulo two
  set S : ZMod 4 := ∑ j, 3 * lift2 (x j) * lift2 (z j) with hS
  have e5 : 2 * S = tw z x := by
    rw [hS, tw, dotProduct, two_lift2_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    generalize x j = a; generalize z j = b
    revert a b; decide
  have e6 : ∃ b : Bool, k = (if b then 2 else 0) + S := by
    have key : ∀ k s : ZMod 4, k + k + 2 * s = 0 → ∃ b : Bool, k = (if b then 2 else 0) + s := by
      decide
    exact key k S (by rw [e5]; exact e3)
  obtain ⟨b, hb⟩ := e6
  refine ⟨⟨x, z, b⟩, rfl, rfl, (op_fix_iff _ _).2 ?_⟩
  have : SignedPauli.k (⟨x, z, b⟩ : SignedPauli κ) = k := by rw [hb, hS]; rfl
  rw [this]
  exact h

/-! ### Linear algebra over the field of two elements -/

/-- Independent vectors have prescribed products with some vector. -/
lemma exists_dot {ι J : Type*} [Fintype ι] [Fintype J] (m : J → ι → ZMod 2)
    (hm : LinearIndependent (ZMod 2) m) (σ : J → ZMod 2) : ∃ w, ∀ j, w ⬝ᵥ m j = σ j := by
  classical
  have h1 : (Matrix.of m).rank = Fintype.card J := LinearIndependent.rank_matrix hm
  have h2 : LinearMap.range (Matrix.of m).mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_fintype_fun_eq_card]; exact h1)
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.1 h2 σ
  exact ⟨w, fun j => by rw [dotProduct_comm]; exact congrFun hw j⟩

/-- The vectors orthogonal to `|J|` independent vectors form a space of codimension `|J|`. -/
lemma finrank_orth {ι J : Type*} [Fintype ι] [Fintype J] (m : J → ι → ZMod 2)
    (hm : LinearIndependent (ZMod 2) m) :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.of m).mulVecLin) + Fintype.card J =
      Fintype.card ι := by
  classical
  have h1 : (Matrix.of m).rank = Fintype.card J := LinearIndependent.rank_matrix hm
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.of m).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h2
  have h3 : Module.finrank (ZMod 2) (LinearMap.range (Matrix.of m).mulVecLin) =
      Fintype.card J := h1
  omega

/-- The vector with the two halves exchanged. -/
def swapV : (κ ⊕ κ → ZMod 2) ≃ₗ[ZMod 2] (κ ⊕ κ → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.sumComm κ κ)

/-! ### Uniqueness -/

/-- **Transfer of amplitudes.** If `|κ|` independent signed Pauli operators fix `ψ` and `ψ'`, and
the amplitudes `ψ v` and `ψ' v'` are nonzero, then `ψ v = i ^ s * ψ v'` and `ψ' v = i ^ s * ψ' v'`
for one power `i ^ s`. In particular, `ψ v'` and `ψ' v` are nonzero as well. -/
theorem stabilised_transfer {g : κ → SignedPauli κ}
    (hg : LinearIndependent (ZMod 2) fun i => (g i).vec) {ψ ψ' : Bits κ → ℂ}
    (h : Fixes g ψ) (h' : Fixes g ψ') {v v' : Bits κ} (hv : ψ v ≠ 0) (hv' : ψ' v' ≠ 0) :
    ∃ s : ZMod 4, ψ v = ipow s * ψ v' ∧ ψ' v = ipow s * ψ' v' := by
  classical
  have hψ : ψ ≠ 0 := fun h0 => hv (by rw [h0]; rfl)
  set S := Submodule.span (ZMod 2) (Set.range fun i => (g i).vec) with hS
  -- every element of the span is the vector of an operator that fixes both states
  have hspan : ∀ w ∈ S, ∃ k : ZMod 4, Fix (w ∘ Sum.inl) (w ∘ Sum.inr) k ψ ∧
      Fix (w ∘ Sum.inl) (w ∘ Sum.inr) k ψ' := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact ⟨(g i).k, (op_fix_iff _ _).1 (h i), (op_fix_iff _ _).1 (h' i)⟩
    | zero => exact ⟨0, fix_zero ψ, fix_zero ψ'⟩
    | add a b _ _ ha hb =>
      obtain ⟨k, h1, h2⟩ := ha
      obtain ⟨k', h1', h2'⟩ := hb
      exact ⟨_, h1.comp h1', h2.comp h2'⟩
    | smul a w _ hw =>
      rcases zmod2_cases a with rfl | rfl
      · rw [zero_smul]; exact ⟨0, fix_zero ψ, fix_zero ψ'⟩
      · rw [one_smul]; exact hw
  -- the span is its own symplectic complement
  set m : κ → κ ⊕ κ → ZMod 2 := fun i => swapV (g i).vec with hmdef
  have hm : LinearIndependent (ZMod 2) m := hg.map' swapV.toLinearMap swapV.ker
  have hmdot : ∀ (w : κ ⊕ κ → ZMod 2) i,
      (Matrix.of m).mulVecLin w i = (g i).z ⬝ᵥ (w ∘ Sum.inl) + (g i).x ⬝ᵥ (w ∘ Sum.inr) := by
    intro w i
    simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, of_apply, m,
      swapV, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Equiv.sumComm_apply,
      Sum.swap_inl, Sum.swap_inr, SignedPauli.vec, Sum.elim_inl, Sum.elim_inr, Function.comp]
  have hle : S ≤ LinearMap.ker (Matrix.of m).mulVecLin := by
    intro w hw
    obtain ⟨k, hk, -⟩ := hspan w hw
    rw [LinearMap.mem_ker]
    funext i
    rw [hmdot, Pi.zero_apply, hk.comm ((op_fix_iff _ _).1 (h i)) hψ, dotProduct_comm]
    exact zmod2_add_self _
  have hfin : S = LinearMap.ker (Matrix.of m).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h1 := finrank_orth m hm
    rw [Fintype.card_sum] at h1
    rw [hS, finrank_span_eq_card hg]
    omega
  -- some element of the span moves `v` to `v'`
  set d := toZ v + toZ v' with hd
  have hdS : ∃ w ∈ S, w ∘ Sum.inl = d := by
    by_contra hcon
    set A : Submodule (ZMod 2) (κ → ZMod 2) := S.map (LinearMap.funLeft (ZMod 2) (ZMod 2) Sum.inl)
    have hdA : d ∉ A := fun hdA => by
      obtain ⟨w, hw, hwd⟩ := Submodule.mem_map.1 hdA
      exact hcon ⟨w, hw, hwd⟩
    obtain ⟨f, hf0, hfA⟩ := Submodule.exists_le_ker_of_notMem hdA
    set z₀ : κ → ZMod 2 := fun j => f (Pi.single j 1) with hz₀
    have hfz : ∀ a, f a = z₀ ⬝ᵥ a := by
      intro a
      conv_lhs => rw [← Finset.univ_sum_single a]
      rw [map_sum, dotProduct]
      refine sum_congr rfl fun j _ => ?_
      have : (Pi.single j (a j) : κ → ZMod 2) = a j • Pi.single j 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    have hz₀S : (Sum.elim 0 z₀ : κ ⊕ κ → ZMod 2) ∈ S := by
      rw [hfin, LinearMap.mem_ker]
      funext i
      rw [hmdot, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_zero, zero_add,
        dotProduct_comm, ← hfz]
      exact hfA (Submodule.mem_map.2 ⟨(g i).vec, Submodule.subset_span ⟨i, rfl⟩, rfl⟩)
    obtain ⟨k, hk, hk'⟩ := hspan _ hz₀S
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr] at hk hk'
    have hsh : ∀ u : Bits κ, shift 0 u = u := fun u =>
      toZ_injective (by rw [toZ_shift, add_zero])
    have e1 : ∀ {φ : Bits κ → ℂ} {u}, Fix 0 z₀ k φ → φ u ≠ 0 → k + tw z₀ (toZ u) = 0 := by
      intro φ u hφ hu
      have := hφ u
      rw [hsh] at this
      exact ipow_injective (by
        rw [ipow_zero]
        exact mul_right_cancel₀ hu (by rw [← this, one_mul]))
    have e2 := e1 hk hv
    have e3 := e1 hk' hv'
    have e4 : tw z₀ (toZ v) = tw z₀ (toZ v') := by linear_combination e2 - e3
    have e5 := two_lift2_inj e4
    exact hf0 (by rw [hfz, hd, dotProduct_add, e5]; exact zmod2_add_self _)
  obtain ⟨w, hwS, hwd⟩ := hdS
  obtain ⟨k, hk, hk'⟩ := hspan w hwS
  rw [hwd] at hk hk'
  refine ⟨k + tw (w ∘ Sum.inr) (toZ v), ?_, ?_⟩
  · have := hk v
    rwa [hd, shift_of_sub] at this
  · have := hk' v
    rwa [hd, shift_of_sub] at this

/-- **Uniqueness**: `|κ|` independent signed Pauli operators fix at most one state, up to a
scalar. -/
theorem stabilised_unique {g : κ → SignedPauli κ}
    (hg : LinearIndependent (ZMod 2) fun i => (g i).vec) {ψ ψ' : Bits κ → ℂ}
    (h : Fixes g ψ) (h' : Fixes g ψ') (hψ : ψ ≠ 0) (hψ' : ψ' ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ψ' = c • ψ := by
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hψ
  obtain ⟨v', hv'⟩ := Function.ne_iff.1 hψ'
  rw [Pi.zero_apply] at hv hv'
  obtain ⟨s₀, -, hs₀⟩ := stabilised_transfer hg h h' hv hv'
  have hv0 : ψ' v ≠ 0 := by rw [hs₀]; exact mul_ne_zero (ipow_ne_zero _) hv'
  refine ⟨ψ' v / ψ v, div_ne_zero hv0 hv, funext fun u => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hu : ψ' u = 0
  · by_cases hu' : ψ u = 0
    · rw [hu, hu', mul_zero]
    · obtain ⟨s, -, h2⟩ := stabilised_transfer hg h h' hu' hv0
      rw [hu] at h2
      exact absurd h2.symm (mul_ne_zero (ipow_ne_zero _) hv0)
  · obtain ⟨s, h1, h2⟩ := stabilised_transfer hg h' h hu hv
    rw [h1, h2]
    field_simp

/-- **The amplitudes of a stabiliser state**: two nonzero amplitudes differ by a factor in
`{1, i, -1, -i}`. -/
theorem IsStabiliserState.amplitude {ψ : Bits κ → ℂ} (h : IsStabiliserState ψ) {u v : Bits κ}
    (hu : ψ u ≠ 0) (hv : ψ v ≠ 0) : ∃ s : ZMod 4, ψ u = ipow s * ψ v := by
  obtain ⟨g, -, hg, hf⟩ := h.generators
  obtain ⟨s, h1, -⟩ := stabilised_transfer hg hf hf hu hv
  exact ⟨s, h1⟩

/-! ### Counting -/

/-- A nonzero vector fixed by the given signed Pauli operators, if there is one. -/
noncomputable def decodeGenerators (g : κ → SignedPauli κ) : Bits κ → ℂ := by
  classical
  exact if h : ∃ ψ : Bits κ → ℂ, ψ ≠ 0 ∧ Fixes g ψ then h.choose else 0

/-- **A stabiliser state is determined by its generators**, up to a scalar. -/
theorem IsStabiliserState.exists_decode {ψ : Bits κ → ℂ} (h : IsStabiliserState ψ) :
    ∃ g : κ → SignedPauli κ, ∃ c : ℂ, c ≠ 0 ∧ decodeGenerators g = c • ψ := by
  classical
  obtain ⟨g, -, hg, hf⟩ := h.generators
  have hψ : ψ ≠ 0 := by
    rintro rfl
    have := h.normalised
    simp [nsq] at this
  have hex : ∃ ψ : Bits κ → ℂ, ψ ≠ 0 ∧ Fixes g ψ := ⟨ψ, hψ, hf⟩
  obtain ⟨c, hc, he⟩ := stabilised_unique hg hf hex.choose_spec.2 hψ hex.choose_spec.1
  exact ⟨g, c, hc, by rw [decodeGenerators, dif_pos hex, he]⟩

/-- **The number of families of generators**: `m` signed Pauli operators on `m` qubits take
`m (2m + 1)` bits. -/
theorem card_generators :
    Fintype.card (κ → SignedPauli κ) = 2 ^ (Fintype.card κ * (2 * Fintype.card κ + 1)) := by
  rw [Fintype.card_fun, SignedPauli.card, ← pow_mul, mul_comm]

end Graded.Paper.Stabiliser
