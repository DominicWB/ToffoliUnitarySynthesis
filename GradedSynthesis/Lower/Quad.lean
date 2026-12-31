import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Pi

/-!
# Affine maps and quadratic `ℤ/4`-phases over `𝔽₂`

Stabiliser states are, up to a scalar, sums `∑_u [x = α(u)] i^{Q(u)}` over `u ∈ 𝔽₂^r`, with `α`
affine and `Q` a quadratic `ℤ/4`-valued function. This file develops the two notions
semantically, for maps between additive groups.

* `IsAff f`: `f` is an additive map plus a constant (`isAff_iff`: `f (x + y) = f x + f y − f 0`).
* `IsQ Q`: the third differences of `Q` vanish and its second differences are even. The class is
  closed under sums and under composition with affine maps (`IsQ.comp`), and contains
  `k · lift(ℓ)` and `2 · lift(ℓ₁) · lift(ℓ₂)` for affine `𝔽₂`-valued `ℓ, ℓ₁, ℓ₂`, where `lift`
  sends `0, 1 ∈ 𝔽₂` to `0, 1 ∈ ℤ/4`.
* `IsQ.deriv`: a difference `Q (u + d) − Q u` is a constant plus `2 · lift(β u)` with `β` affine.
* On `V r = 𝔽₂^r`, affine maps are determined by their values at `0` and the unit vectors
  (`IsAff.ext_V`), and quadratic functions by their values at the sums of two of these vectors
  (`IsQ.ext_V`).
* `ipow s = i^s` for `s ∈ ℤ/4`.
-/

namespace Graded

namespace Lower

/-- The space `𝔽₂^r`. -/
abbrev V (r : ℕ) := Fin r → ZMod 2

/-- The lift `𝔽₂ → ℤ/4` with `0 ↦ 0` and `1 ↦ 1`. -/
def lift2 (a : ZMod 2) : ZMod 4 := (a.val : ZMod 4)

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma zmod4_cases (s : ZMod 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by revert s; decide

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

lemma zmod2_neg (a : ZMod 2) : -a = a := by revert a; decide

lemma pi_add_self {κ : Type*} (u : κ → ZMod 2) : u + u = 0 :=
  funext fun i => zmod2_add_self (u i)

lemma pi_neg {κ : Type*} (u : κ → ZMod 2) : -u = u := funext fun i => zmod2_neg (u i)

lemma lift2_zero : lift2 0 = 0 := rfl

lemma lift2_one : lift2 1 = 1 := rfl

/-! ### `i^s` -/

/-- `i^s` for `s ∈ ℤ/4`. -/
noncomputable def ipow (s : ZMod 4) : ℂ := Complex.I ^ s.val

lemma ipow_eq (s : ZMod 4) : ipow s =
    if s = 0 then 1 else if s = 1 then Complex.I else if s = 2 then -1 else -Complex.I := by
  unfold ipow
  rcases zmod4_cases s with rfl | rfl | rfl | rfl
  · simp
  · rw [if_neg (by decide), if_pos rfl]; exact pow_one _
  · rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    show Complex.I ^ 2 = -1
    exact Complex.I_sq
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    show Complex.I ^ 3 = -Complex.I
    rw [pow_succ, Complex.I_sq]; ring

lemma ipow_zero : ipow 0 = 1 := by simp [ipow]

lemma ipow_add (s s' : ZMod 4) : ipow (s + s') = ipow s * ipow s' := by
  unfold ipow
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.mod_add_div (s.val + s'.val) 4, pow_add, pow_mul, Complex.I_pow_four,
    one_pow, mul_one]

lemma norm_ipow (s : ZMod 4) : ‖ipow s‖ = 1 := by simp [ipow]

lemma ipow_ne_zero (s : ZMod 4) : ipow s ≠ 0 := by
  intro h; have := norm_ipow s; rw [h, norm_zero] at this; exact zero_ne_one this

/-! ### Affine maps -/

section Affine

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

/-- An affine map: an additive map plus a constant. -/
def IsAff (f : X → Y) : Prop := ∃ (L : X →+ Y) (c : Y), ∀ x, f x = L x + c

lemma isAff_iff {f : X → Y} : IsAff f ↔ ∀ x y, f (x + y) = f x + f y - f 0 := by
  constructor
  · rintro ⟨L, c, h⟩ x y
    simp only [h, map_add, map_zero]
    abel
  · intro h
    refine ⟨AddMonoidHom.mk' (fun x => f x - f 0) fun x y => ?_, f 0, fun x => ?_⟩
    · rw [h]; abel
    · simp

/-- An affine map is a translate of an additive map. -/
lemma IsAff.exists_hom {f : X → Y} (hf : IsAff f) : ∃ L : X →+ Y, ∀ x a, f (x + a) = f x + L a := by
  obtain ⟨L, c, h⟩ := hf
  exact ⟨L, fun x a => by rw [h, h, map_add]; abel⟩

lemma IsAff.comp {f : Y → Z} {g : X → Y} (hf : IsAff f) (hg : IsAff g) :
    IsAff (fun x => f (g x)) := by
  obtain ⟨L, c, hL⟩ := hf
  obtain ⟨L', c', hL'⟩ := hg
  exact ⟨L.comp L', L c' + c, fun x => by
    simp only [hL, hL', map_add, AddMonoidHom.comp_apply]; abel⟩

lemma isAff_const (c : Y) : IsAff (fun _ : X => c) := ⟨0, c, fun _ => by simp⟩

lemma isAff_id : IsAff (fun x : X => x) := ⟨AddMonoidHom.id X, 0, fun _ => by simp⟩

lemma isAff_hom (L : X →+ Y) : IsAff (fun x => L x) := ⟨L, 0, fun _ => by simp⟩

lemma IsAff.add {f g : X → Y} (hf : IsAff f) (hg : IsAff g) : IsAff (fun x => f x + g x) := by
  rw [isAff_iff] at *
  intro x y
  rw [hf, hg]; abel

lemma IsAff.neg {f : X → Y} (hf : IsAff f) : IsAff (fun x => -f x) := by
  rw [isAff_iff] at *
  intro x y
  rw [hf]; abel

lemma IsAff.sub {f g : X → Y} (hf : IsAff f) (hg : IsAff g) : IsAff (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma IsAff.apply {κ : Type*} {f : X → κ → Y} (hf : IsAff f) (k : κ) :
    IsAff (fun x => f x k) := by
  rw [isAff_iff] at *
  intro x y
  have := congrFun (hf x y) k
  simpa using this

lemma isAff_pi {κ : Type*} {f : X → κ → Y} (h : ∀ k, IsAff (fun x => f x k)) : IsAff f := by
  rw [isAff_iff]
  intro x y
  funext k
  have := isAff_iff.1 (h k) x y
  simpa using this

/-- A map into `𝔽₂` sending sums to sums is affine. -/
lemma isAff_of_add {f : X → ZMod 2} (h : ∀ x y, f (x + y) = f x + f y) : IsAff f := by
  have h0 : f 0 = 0 := by
    have := h 0 0
    rw [add_zero] at this
    have h2 := zmod2_add_self (f 0)
    rw [← this] at h2
    exact h2
  rw [isAff_iff]
  intro x y
  rw [h, h0, sub_zero]

end Affine

/-! ### Quadratic `ℤ/4`-valued functions -/

section Quadratic

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- A quadratic `ℤ/4`-valued function: its third differences vanish and its second differences
are even. -/
def IsQ (Q : X → ZMod 4) : Prop :=
  (∀ x a b c, Q (x + a + b + c) - Q (x + a + b) - Q (x + a + c) - Q (x + b + c) + Q (x + a) +
    Q (x + b) + Q (x + c) - Q x = 0) ∧
  ∀ x a b, 2 * (Q (x + a + b) - Q (x + a) - Q (x + b) + Q x) = 0

lemma IsQ.add {Q Q' : X → ZMod 4} (hQ : IsQ Q) (hQ' : IsQ Q') : IsQ (fun x => Q x + Q' x) :=
  ⟨fun x a b c => by linear_combination hQ.1 x a b c + hQ'.1 x a b c,
    fun x a b => by linear_combination hQ.2 x a b + hQ'.2 x a b⟩

lemma IsQ.neg {Q : X → ZMod 4} (hQ : IsQ Q) : IsQ (fun x => -Q x) :=
  ⟨fun x a b c => by linear_combination -hQ.1 x a b c,
    fun x a b => by linear_combination -hQ.2 x a b⟩

lemma IsQ.sub {Q Q' : X → ZMod 4} (hQ : IsQ Q) (hQ' : IsQ Q') : IsQ (fun x => Q x - Q' x) := by
  simpa [sub_eq_add_neg] using hQ.add hQ'.neg

lemma isQ_const (c : ZMod 4) : IsQ (fun _ : X => c) :=
  ⟨fun _ _ _ _ => by ring, fun _ _ _ => by ring⟩

lemma IsQ.comp {Q : Y → ZMod 4} {g : X → Y} (hQ : IsQ Q) (hg : IsAff g) :
    IsQ (fun x => Q (g x)) := by
  obtain ⟨L, hL⟩ := hg.exists_hom
  refine ⟨fun x a b c => ?_, fun x a b => ?_⟩
  · simp only [hL]
    exact hQ.1 (g x) (L a) (L b) (L c)
  · simp only [hL]
    exact hQ.2 (g x) (L a) (L b)

/-- `k · lift(ℓ)` is quadratic for affine `ℓ`. -/
lemma isQ_lift (k : ZMod 4) {ℓ : X → ZMod 2} (hℓ : IsAff ℓ) :
    IsQ (fun x => k * lift2 (ℓ x)) := by
  obtain ⟨L, hL⟩ := hℓ.exists_hom
  refine ⟨fun x a b c => ?_, fun x a b => ?_⟩
  · simp only [hL]
    generalize ℓ x = s0
    generalize L a = s1
    generalize L b = s2
    generalize L c = s3
    revert k s0 s1 s2 s3
    decide
  · simp only [hL]
    generalize ℓ x = s0
    generalize L a = s1
    generalize L b = s2
    revert k s0 s1 s2
    decide

/-- `2 · lift(ℓ₁) · lift(ℓ₂)` is quadratic for affine `ℓ₁, ℓ₂`. -/
lemma isQ_lift_mul {ℓ₁ ℓ₂ : X → ZMod 2} (h₁ : IsAff ℓ₁) (h₂ : IsAff ℓ₂) :
    IsQ (fun x => 2 * lift2 (ℓ₁ x) * lift2 (ℓ₂ x)) := by
  obtain ⟨L₁, hL₁⟩ := h₁.exists_hom
  obtain ⟨L₂, hL₂⟩ := h₂.exists_hom
  refine ⟨fun x a b c => ?_, fun x a b => ?_⟩
  · simp only [hL₁, hL₂]
    generalize ℓ₁ x = s0
    generalize L₁ a = s1
    generalize L₁ b = s2
    generalize L₁ c = s3
    generalize ℓ₂ x = t0
    generalize L₂ a = t1
    generalize L₂ b = t2
    generalize L₂ c = t3
    revert s0 s1 s2 s3 t0 t1 t2 t3
    decide
  · simp only [hL₁, hL₂]
    generalize ℓ₁ x = s0
    generalize L₁ a = s1
    generalize L₁ b = s2
    generalize ℓ₂ x = t0
    generalize L₂ a = t1
    generalize L₂ b = t2
    revert s0 s1 s2 t0 t1 t2
    decide

lemma zmod4_of_two_mul (x : ZMod 4) (h : 2 * x = 0) : x = 0 ∨ x = 2 := by
  revert x; decide

/-- **Differences of a quadratic function.** `Q (u + d) − Q u` is the constant `Q d − Q 0` plus
`2 · lift(β u)` for an affine `β` with `β 0 = 0`. -/
lemma IsQ.deriv {Q : X → ZMod 4} (hQ : IsQ Q) (d : X) :
    ∃ β : X → ZMod 2, IsAff β ∧ β 0 = 0 ∧
      ∀ u, Q (u + d) = Q u + (Q d - Q 0) + 2 * lift2 (β u) := by
  set g : X → ZMod 4 := fun u => Q (u + d) - Q u - Q d + Q 0 with hg
  have hg2 : ∀ u, g u = 0 ∨ g u = 2 := fun u => zmod4_of_two_mul _ (by
    have := hQ.2 0 u d
    simp only [zero_add] at this
    simpa [hg] using this)
  have hgadd : ∀ u v, g (u + v) = g u + g v := by
    intro u v
    have := hQ.1 0 u v d
    simp only [zero_add] at this
    simp only [hg]
    linear_combination this
  set β : X → ZMod 2 := fun u => if g u = 0 then 0 else 1 with hβ
  have hβg : ∀ u, 2 * lift2 (β u) = g u := by
    intro u
    rcases hg2 u with h | h
    · simp only [hβ, h, if_pos]; rfl
    · simp only [hβ, h, show (2 : ZMod 4) ≠ 0 by decide, if_false]; rfl
  have hg0 : g 0 = 0 := by simp [hg]
  have hβ0 : β 0 = 0 := by simp [hβ, hg0]
  refine ⟨β, isAff_of_add fun u v => ?_, hβ0, fun u => ?_⟩
  · have h := hgadd u v
    rcases hg2 u with hu | hu <;> rcases hg2 v with hv | hv <;>
      simp only [hβ, hu, hv, h] <;> decide
  · rw [hβg]; simp only [hg]; ring

end Quadratic

/-! ### Determination on `𝔽₂^r` -/

/-- The vectors `0` (for `none`) and `e_j` (for `some j`). -/
def ev {r : ℕ} : Option (Fin r) → V r
  | none => 0
  | some j => Pi.single j 1

lemma V_eq_sum {r : ℕ} (u : V r) :
    u = ∑ j ∈ Finset.univ.filter (fun j => u j = 1), (Pi.single j 1 : V r) := by
  funext i
  rw [Finset.sum_apply]
  rcases zmod2_cases (u i) with h | h
  · rw [h, Finset.sum_eq_zero]
    intro j hj
    rw [Pi.single_apply, if_neg]
    rintro rfl
    simp [h] at hj
  · rw [Finset.sum_eq_single i]
    · simp [h]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; simp [h] at hi

/-- Affine maps on `𝔽₂^r` are determined by their values at `0` and the unit vectors. -/
lemma IsAff.ext_V {Y : Type*} [AddCommGroup Y] {r : ℕ} {f g : V r → Y} (hf : IsAff f)
    (hg : IsAff g) (h : ∀ o, f (ev o) = g (ev o)) : f = g := by
  obtain ⟨L, hL⟩ := hf.exists_hom
  obtain ⟨L', hL'⟩ := hg.exists_hom
  have h0 : f 0 = g 0 := h none
  have hj : ∀ j, L (Pi.single j 1) = L' (Pi.single j 1) := by
    intro j
    have := h (some j)
    simp only [ev] at this
    rw [← zero_add (Pi.single j 1 : V r), hL, hL', h0] at this
    exact add_left_cancel this
  have hs : ∀ s : Finset (Fin r), f (∑ j ∈ s, Pi.single j 1) = g (∑ j ∈ s, Pi.single j 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert j s hjs ih => rw [Finset.sum_insert hjs, add_comm, hL, hL', ih, hj]
  funext u
  rw [V_eq_sum u]
  exact hs _

/-- Quadratic functions on `𝔽₂^r` are determined by their values at the sums of two of the
vectors `0, e_j`. -/
lemma IsQ.ext_V {r : ℕ} {Q Q' : V r → ZMod 4} (hQ : IsQ Q) (hQ' : IsQ Q')
    (h : ∀ o o', Q (ev o + ev o') = Q' (ev o + ev o')) : Q = Q' := by
  set D : V r → ZMod 4 := fun u => Q u - Q' u with hDdef
  have hD : IsQ D := hQ.sub hQ'
  have hD2 : ∀ o o', D (ev o + ev o') = 0 := fun o o' => by simp [hDdef, h o o']
  have hD0 : D 0 = 0 := by simpa [ev] using hD2 none none
  have hD1 : ∀ i, D (Pi.single i 1) = 0 := fun i => by simpa [ev] using hD2 (some i) none
  have hDij : ∀ i j, D (Pi.single i 1 + Pi.single j 1) = 0 := fun i j => hD2 (some i) (some j)
  have key : ∀ s : Finset (Fin r), D (∑ j ∈ s, Pi.single j 1) = 0 ∧
      ∀ i, D (∑ j ∈ s, Pi.single j 1 + Pi.single i 1) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_add]
      exact ⟨hD0, hD1⟩
    | insert j s hjs ih =>
      rw [Finset.sum_insert hjs, add_comm]
      refine ⟨ih.2 j, fun i => ?_⟩
      have hc := hD.1 0 (∑ j ∈ s, Pi.single j 1) (Pi.single j 1) (Pi.single i 1)
      simp only [zero_add] at hc
      rw [ih.2 j, ih.2 i, hDij j i, ih.1, hD1 j, hD1 i, hD0] at hc
      linear_combination hc
  funext u
  have := (key (Finset.univ.filter (fun j => u j = 1))).1
  rw [← V_eq_sum u] at this
  simpa [hDdef, sub_eq_zero] using this

end Lower

end Graded
