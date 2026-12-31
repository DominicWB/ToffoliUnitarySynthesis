import GradedSynthesis.Lower.Elim
import GradedSynthesis.Semantics.Circuit

/-!
# Path-sum states on qubit wires

A function `Ψ` on the basis states of the wires `κ` is a **path-sum state** (`IsPS`) if
`Ψ z = c · ∑_u [z = α u] i^{Q u}` with `α : 𝔽₂^r → 𝔽₂^κ` affine and `Q` quadratic. Up to the
scalar these are the stabiliser states (and `0`). The class is closed under

* basis permutations acting affinely (`IsPS.comp_inv`: `X`, `CNOT`),
* diagonal phases `i^{D(z)}` with `D` quadratic (`IsPS.phase`: `Z`, `S`, `S†`, `CZ`),
* the Hadamard gate on one wire (`IsPS.had`, one new variable),
* projection of a wire onto a basis state (`IsPS.proj`, one affine equation),
* copying wires into new wires (`IsPS.pullback`) and reindexing (`IsPS.reindex`),
* fixing the values of all wires outside a subset (`IsPS.restrict`, several affine equations).
-/

open Finset

namespace Graded

namespace Lower

/-- A bit as an element of `𝔽₂`. -/
def bz (b : Bool) : ZMod 2 := if b then 1 else 0

lemma bz_injective : Function.Injective bz := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

lemma bz_xor (a b : Bool) : bz (xor a b) = bz a + bz b := by
  cases a <;> cases b <;> decide

lemma bz_not (a : Bool) : bz (!a) = bz a + 1 := by cases a <;> decide

/-- A basis state as a vector over `𝔽₂`. -/
def toZ {κ : Type*} (z : Bits κ) : κ → ZMod 2 := fun k => bz (z k)

lemma toZ_injective {κ : Type*} : Function.Injective (toZ (κ := κ)) := fun _ _ h =>
  funext fun k => bz_injective (congrFun h k)

lemma toZ_update {κ : Type*} [DecidableEq κ] (z : Bits κ) (w : κ) (b : Bool) :
    toZ (Function.update z w b) = Function.update (toZ z) w (bz b) := by
  funext k
  by_cases hk : k = w
  · subst hk; simp [toZ]
  · simp [toZ, Function.update_of_ne hk]

variable {κ : Type*} [Fintype κ]

/-- **Path-sum states**: a scalar times `∑_u [z = α u] i^{Q u}` with `α` affine and `Q`
quadratic. -/
def IsPS (Ψ : Bits κ → ℂ) : Prop :=
  ∃ (r : ℕ) (α : V r → κ → ZMod 2) (Q : V r → ZMod 4) (c : ℂ), IsAff α ∧ IsQ Q ∧
    ∀ z, Ψ z = c * psum α Q (toZ z)

lemma IsPS.congr {Ψ Ψ' : Bits κ → ℂ} (h : IsPS Ψ) (e : ∀ z, Ψ' z = Ψ z) : IsPS Ψ' := by
  obtain ⟨r, α, Q, c, hα, hQ, hΨ⟩ := h
  exact ⟨r, α, Q, c, hα, hQ, fun z => by rw [e, hΨ]⟩

lemma IsPS.smul {Ψ : Bits κ → ℂ} (h : IsPS Ψ) (a : ℂ) : IsPS (fun z => a * Ψ z) := by
  obtain ⟨r, α, Q, c, hα, hQ, hΨ⟩ := h
  exact ⟨r, α, Q, a * c, hα, hQ, fun z => by beta_reduce; rw [hΨ, mul_assoc]⟩

/-- **Basis permutations** acting on `𝔽₂^κ` by an affine involution. -/
lemma IsPS.comp_inv {Ψ : Bits κ → ℂ} (h : IsPS Ψ) (π : Bits κ → Bits κ)
    (B : (κ → ZMod 2) → κ → ZMod 2) (hB : IsAff B) (hBB : ∀ x, B (B x) = x)
    (hπ : ∀ z, toZ (π z) = B (toZ z)) : IsPS (fun z => Ψ (π z)) := by
  obtain ⟨r, α, Q, c, hα, hQ, hΨ⟩ := h
  refine ⟨r, fun u => B (α u), Q, c, hB.comp hα, hQ, fun z => ?_⟩
  beta_reduce
  rw [hΨ, hπ]
  congr 1
  unfold psum
  refine Finset.sum_congr rfl fun u _ => ?_
  have : (B (toZ z) = α u) ↔ (toZ z = B (α u)) :=
    ⟨fun h => by rw [← h, hBB], fun h => by rw [h, hBB]⟩
  exact if_congr this rfl rfl

/-- **Diagonal quadratic phases.** -/
lemma IsPS.phase {Ψ : Bits κ → ℂ} (h : IsPS Ψ) (D : (κ → ZMod 2) → ZMod 4) (hD : IsQ D) :
    IsPS (fun z => ipow (D (toZ z)) * Ψ z) := by
  obtain ⟨r, α, Q, c, hα, hQ, hΨ⟩ := h
  refine ⟨r, α, fun u => Q u + D (α u), c, hα, hQ.add (hD.comp hα), fun z => ?_⟩
  beta_reduce
  rw [hΨ]
  unfold psum
  beta_reduce
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with hz
  · rw [← hz, ipow_add]; ring
  · simp

lemma isAff_tail (r : ℕ) : IsAff (fun u : V (r + 1) => (Fin.tail u : V r)) :=
  isAff_pi fun i => (isAff_id (X := V (r + 1))).apply i.succ

lemma hadamardMat_eq (a b : Bool) :
    hadamardMat a b = invSqrt2 * ipow (2 * lift2 (bz a) * lift2 (bz b)) := by
  cases a <;> cases b <;>
    simp (config := {decide := true}) [hadamardMat, bz, ipow_eq, lift2]

/-- **The Hadamard gate** on one wire: one new variable. -/
lemma IsPS.had [DecidableEq κ] {Ψ : Bits κ → ℂ} (h : IsPS Ψ) (w : κ) :
    IsPS (fun z => ∑ b : Bool, hadamardMat (z w) b * Ψ (Function.update z w b)) := by
  obtain ⟨r, α, Q, c, hα, hQ, hΨ⟩ := h
  have ht := isAff_tail r
  have h0 : IsAff (fun u : V (r + 1) => u 0) := (isAff_id (X := V (r + 1))).apply 0
  refine ⟨r + 1, fun u => Function.update (α (Fin.tail u)) w (u 0),
    fun u => Q (Fin.tail u) + 2 * lift2 (u 0) * lift2 (α (Fin.tail u) w), c * invSqrt2,
    isAff_pi fun k => ?_, (hQ.comp ht).add (isQ_lift_mul h0 ((hα.comp ht).apply w)),
    fun z => ?_⟩
  · by_cases hk : k = w
    · subst hk; simpa using h0
    · simpa [Function.update_of_ne hk] using (hα.comp ht).apply k
  -- both sides as sums over the old variables
  have hR : psum (fun u : V (r + 1) => Function.update (α (Fin.tail u)) w (u 0))
      (fun u => Q (Fin.tail u) + 2 * lift2 (u 0) * lift2 (α (Fin.tail u) w)) (toZ z) =
      ∑ u : V r, if ∀ k ≠ w, toZ z k = α u k then
        ipow (Q u + 2 * lift2 (toZ z w) * lift2 (α u w)) else 0 := by
    unfold psum
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ => ZMod 2)) (fun q => if toZ z =
      Function.update (α q.2) w q.1 then ipow (Q q.2 + 2 * lift2 q.1 * lift2 (α q.2 w)) else 0)
      _ (fun q => by simp [Fin.consEquiv]), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (toZ z w)]
    · refine if_congr ?_ rfl rfl
      rw [Function.eq_update_iff]
      simp
    · intro x _ hx
      rw [if_neg]
      intro h'
      exact hx (by rw [h', Function.update_self])
    · intro h'; exact absurd (Finset.mem_univ _) h'
  simp only
  rw [hR, Finset.mul_sum]
  simp_rw [hΨ, toZ_update]
  unfold psum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (decide (α u w = 1))]
  · have hb : bz (decide (α u w = 1)) = α u w := by
      rcases zmod2_cases (α u w) with h' | h' <;> rw [h'] <;> decide
    by_cases hc : ∀ k ≠ w, toZ z k = α u k
    · rw [if_pos (by rw [Function.update_eq_iff]; exact ⟨hb, hc⟩), if_pos hc,
        hadamardMat_eq, hb, ipow_add]
      unfold toZ
      ring
    · rw [if_neg (by rw [Function.update_eq_iff]; exact fun h' => hc h'.2), if_neg hc]
      ring
  · intro b _ hb
    rw [if_neg, mul_zero, mul_zero]
    rw [Function.update_eq_iff]
    rintro ⟨h1, -⟩
    apply hb
    rw [← h1]
    cases b <;> decide
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- **Projection of a wire** onto a basis state: one affine equation. -/
lemma IsPS.proj {Ψ : Bits κ → ℂ} (h : IsPS Ψ) (w : κ) (b : Bool) :
    IsPS (fun z => if z w = b then Ψ z else 0) := by
  obtain ⟨r, α, Q, c, hα, hQ, hΨ⟩ := h
  obtain ⟨r', σ, c', -, hσ, hσs⟩ := elim_one (fun u => α u w) (hα.apply w) (bz b)
  refine ⟨r', fun u' => α (σ u'), fun u' => Q (σ u'), c * c', hα.comp hσ, hQ.comp hσ,
    fun z => ?_⟩
  rw [mul_assoc, psum, ← hσs (fun u => if toZ z = α u then ipow (Q u) else 0)]
  beta_reduce
  split_ifs with hz
  · rw [hΨ, psum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : toZ z = α u
    · rw [if_pos hu, if_pos (by rw [← hu, ← hz]; rfl)]
    · rw [if_neg hu]; split_ifs <;> rfl
  · rw [eq_comm, mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : toZ z = α u
    · rw [if_neg, ]
      intro h'
      apply hz
      apply bz_injective
      rw [← h', ← hu]; rfl
    · rw [if_neg hu]; split_ifs <;> rfl

/-- **Copying and reindexing wires.** Each new wire `k'` carries the value of the old wire
`f k'`; the old wire `k` sits at `e k`. -/
lemma IsPS.pullback {κ' : Type*} [Fintype κ'] {Ψ : Bits κ → ℂ} (h : IsPS Ψ)
    (f : κ' → κ) (e : κ → κ') (hfe : ∀ k, f (e k) = k) :
    IsPS (fun z' : Bits κ' => if ∀ k', z' k' = z' (e (f k')) then Ψ (fun k => z' (e k))
      else 0) := by
  obtain ⟨r, α, Q, c, hα, hQ, hΨ⟩ := h
  refine ⟨r, fun u k' => α u (f k'), Q, c, isAff_pi fun k' => hα.apply (f k'), hQ,
    fun z' => ?_⟩
  have key : ∀ u, (toZ z' = fun k' => α u (f k')) ↔
      (∀ k', z' k' = z' (e (f k'))) ∧ toZ (fun k => z' (e k)) = α u := by
    intro u
    constructor
    · intro hu
      have h1 : ∀ k, toZ z' (e k) = α u k := fun k => by
        rw [hu]; exact congrArg (α u) (hfe k)
      refine ⟨fun k' => bz_injective ?_, funext fun k => h1 k⟩
      have := congrFun hu k'
      change toZ z' k' = toZ z' (e (f k'))
      rw [this, h1]
    · rintro ⟨h1, h2⟩
      funext k'
      change bz (z' k') = α u (f k')
      rw [h1 k']
      exact congrFun h2 (f k')
  beta_reduce
  split_ifs with hc
  · rw [hΨ, psum, psum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    exact if_congr (by rw [key u]; exact ⟨fun h' => ⟨hc, h'⟩, fun h' => h'.2⟩) rfl rfl
  · rw [psum, eq_comm, mul_eq_zero]
    right
    exact Finset.sum_eq_zero fun u _ => by
      rw [if_neg]; intro h'; exact hc ((key u).1 h').1

/-- **Reindexing** along a bijection of the wires. -/
lemma IsPS.reindex {κ' : Type*} [Fintype κ'] {Ψ : Bits κ → ℂ} (h : IsPS Ψ)
    (e : κ' ≃ κ) : IsPS (fun z' : Bits κ' => Ψ (fun k => z' (e.symm k))) := by
  refine (h.pullback e e.symm (fun k => by simp)).congr fun z' => ?_
  rw [if_pos (fun k' => by simp)]

/-- **Fixing the wires outside a subset**: several affine equations. -/
lemma IsPS.restrict [DecidableEq κ] {κs : Type*} [Fintype κs] {Ψ : Bits κ → ℂ} (h : IsPS Ψ)
    (j : κs → κ) (hj : Function.Injective j) (v : Bits κ) :
    IsPS (fun y : Bits κs => Ψ (Function.extend j y v)) := by
  classical
  obtain ⟨r, α, Q, c, hα, hQ, hΨ⟩ := h
  set μ := {k : κ // k ∉ Set.range j}
  obtain ⟨r', σ, c', -, hσ, hσs⟩ := elim_multi (μ := μ) (fun u k => α u k.1)
    (isAff_pi fun k => hα.apply k.1) (fun k => toZ v k.1)
  refine ⟨r', fun u' a => α (σ u') (j a), fun u' => Q (σ u'), c * c',
    isAff_pi fun a => (hα.comp hσ).apply (j a), hQ.comp hσ, fun y => ?_⟩
  beta_reduce
  rw [hΨ, mul_assoc, psum, psum,
    ← hσs (fun u => if toZ y = fun a => α u (j a) then ipow (Q u) else 0)]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  have key : (toZ (Function.extend j y v) = α u) ↔
      ((fun k : μ => α u k.1) = fun k => toZ v k.1) ∧ toZ y = fun a => α u (j a) := by
    constructor
    · intro hu
      refine ⟨funext fun k => ?_, funext fun a => ?_⟩
      · rw [← hu]
        change bz (Function.extend j y v k.1) = toZ v k.1
        rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => k.2 ⟨a, ha⟩)]
        rfl
      · rw [← hu]
        change bz (y a) = bz (Function.extend j y v (j a))
        rw [hj.extend_apply]
    · rintro ⟨h1, h2⟩
      funext k
      by_cases hk : ∃ a, j a = k
      · obtain ⟨a, rfl⟩ := hk
        change bz (Function.extend j y v (j a)) = α u (j a)
        rw [hj.extend_apply]
        exact congrFun h2 a
      · change bz (Function.extend j y v k) = α u k
        rw [Function.extend_apply' _ _ _ hk]
        exact (congrFun h1 ⟨k, fun ⟨a, ha⟩ => hk ⟨a, ha⟩⟩).symm
  by_cases h1 : (fun k : μ => α u k.1) = fun k => toZ v k.1
  · rw [if_pos h1]
    exact if_congr (by rw [key]; exact ⟨fun h' => h'.2, fun h' => ⟨h1, h'⟩⟩) rfl rfl
  · rw [if_neg h1, if_neg]
    intro h'
    exact h1 ((key.1 h').1)

end Lower

end Graded
