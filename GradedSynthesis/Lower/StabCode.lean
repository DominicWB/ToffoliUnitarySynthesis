import GradedSynthesis.Lower.Choi

/-!
# Short descriptions of path-sum states, and elementary paths

* `Code κ`: the number `r ≤ |κ|` of variables, the values of `α` at `0` and the unit vectors,
  and the values of `Q` at the sums of two of these vectors. `decode` recovers the state from a
  code; `IsPS.exists_code`: every path-sum state is a scalar multiple of a decoded state, whose
  values are `0` or powers of `i`. `card_code_le`: `|Code κ| ≤ 2^{4 (|κ| + 1)²}`.
* `expandPath`: every Toffoli gate of a path is replaced by its exact Clifford+T circuit.
  `core_elem` is the contraction theorem for elementary paths, with at most seven copy wires per
  Toffoli gate.
-/

open Finset

namespace Graded

namespace Lower

/-! ### Codes -/

/-- **Codes** of path-sum states on the wires `κ`. -/
abbrev Code (κ : Type) [Fintype κ] :=
  Σ r : Fin (Fintype.card κ + 1),
    (Option (Fin r) → κ → ZMod 2) × (Option (Fin r) → Option (Fin r) → ZMod 4)

/-- The state of a code (`0` if the code describes no affine and quadratic pair). -/
noncomputable def decode {κ : Type} [Fintype κ] (d : Code κ) : Bits κ → ℂ := by
  classical
  exact if h : ∃ (α : V d.1 → κ → ZMod 2) (Q : V d.1 → ZMod 4), IsAff α ∧ IsQ Q ∧
      (∀ o, α (ev o) = d.2.1 o) ∧ ∀ o o', Q (ev o + ev o') = d.2.2 o o' then
    fun z => psum h.choose h.choose_spec.choose (toZ z) else fun _ => 0

lemma decode_eq {κ : Type} [Fintype κ] {r : ℕ} (hr : r < Fintype.card κ + 1)
    (α : V r → κ → ZMod 2) (Q : V r → ZMod 4) (hα : IsAff α) (hQ : IsQ Q) :
    decode (⟨⟨r, hr⟩, (fun o => α (ev o), fun o o' => Q (ev o + ev o'))⟩ : Code κ) =
      fun z => psum α Q (toZ z) := by
  classical
  have hex : ∃ (α' : V r → κ → ZMod 2) (Q' : V r → ZMod 4), IsAff α' ∧ IsQ Q' ∧
      (∀ o, α' (ev o) = α (ev o)) ∧ ∀ o o', Q' (ev o + ev o') = Q (ev o + ev o') :=
    ⟨α, Q, hα, hQ, fun _ => rfl, fun _ _ => rfl⟩
  unfold decode
  rw [dif_pos hex]
  obtain ⟨hα', hQ', h1, h2⟩ := hex.choose_spec.choose_spec
  have e1 : hex.choose = α := IsAff.ext_V hα' hα h1
  have e2 : hex.choose_spec.choose = Q := IsQ.ext_V hQ' hQ h2
  funext z
  simp only
  rw [e2, e1]

/-- **Every path-sum state has a code**, up to a scalar; the decoded values are `0` or powers
of `i`. -/
theorem IsPS.exists_code {κ : Type} [Fintype κ] [DecidableEq κ] {Ψ : Bits κ → ℂ} (h : IsPS Ψ) :
    ∃ (d : Code κ) (c : ℂ), (∀ z, Ψ z = c * decode d z) ∧
      ∀ z, decode d z = 0 ∨ ∃ s, decode d z = ipow s := by
  obtain ⟨r, α, Q, c, hα, hQ, hΨ⟩ := h
  obtain ⟨r', α', Q', c', -, hα', hQ', hinj, hred⟩ := reduce_inj r α Q hα hQ
  have hr' : r' < Fintype.card κ + 1 := by
    have h1 := Fintype.card_le_of_injective α' hinj
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at h1
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h1
    omega
  refine ⟨⟨⟨r', hr'⟩, (fun o => α' (ev o), fun o o' => Q' (ev o + ev o'))⟩, c * c',
    fun z => ?_, fun z => ?_⟩
  · rw [decode_eq hr' α' Q' hα' hQ', hΨ, hred, mul_assoc]
  · rw [decode_eq hr' α' Q' hα' hQ']
    exact psum_of_injective Q' hinj (toZ z)

/-- **The number of codes.** -/
theorem card_code_le (κ : Type) [Fintype κ] [DecidableEq κ] :
    Fintype.card (Code κ) ≤ 2 ^ (4 * (Fintype.card κ + 1) ^ 2) := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card κ = m := ⟨_, rfl⟩
  rw [Fintype.card_sigma]
  have hterm : ∀ r : Fin (Fintype.card κ + 1), Fintype.card ((Option (Fin r) → κ → ZMod 2) ×
      (Option (Fin r) → Option (Fin r) → ZMod 4)) ≤ 2 ^ (m * (m + 1) + 2 * (m + 1) ^ 2) := by
    intro r
    have hr : (r : ℕ) + 1 ≤ m + 1 := by have := r.2; omega
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
      ZMod.card, hm]
    have h1 : (2 ^ m) ^ ((r : ℕ) + 1) ≤ 2 ^ (m * (m + 1)) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.mul_le_mul_left m hr)
    have h2 : (4 ^ ((r : ℕ) + 1)) ^ ((r : ℕ) + 1) ≤ 2 ^ (2 * (m + 1) ^ 2) := by
      rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num : 0 < 2) (by nlinarith)
    calc (2 ^ m) ^ ((r : ℕ) + 1) * (4 ^ ((r : ℕ) + 1)) ^ ((r : ℕ) + 1)
        ≤ 2 ^ (m * (m + 1)) * 2 ^ (2 * (m + 1) ^ 2) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (m * (m + 1) + 2 * (m + 1) ^ 2) := (pow_add _ _ _).symm
  calc ∑ r : Fin (Fintype.card κ + 1), Fintype.card ((Option (Fin r) → κ → ZMod 2) ×
        (Option (Fin r) → Option (Fin r) → ZMod 4))
      ≤ ∑ _r : Fin (Fintype.card κ + 1), 2 ^ (m * (m + 1) + 2 * (m + 1) ^ 2) :=
        Finset.sum_le_sum fun r _ => hterm r
    _ = (m + 1) * 2 ^ (m * (m + 1) + 2 * (m + 1) ^ 2) := by simp [hm]
    _ ≤ 2 ^ (m + 1) * 2 ^ (m * (m + 1) + 2 * (m + 1) ^ 2) :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
    _ = 2 ^ (3 * (m + 1) ^ 2) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (4 * (Fintype.card κ + 1) ^ 2) := by
        rw [hm]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-! ### Elementary paths -/

section Expand

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Replace a Toffoli gate by its exact Clifford+T circuit. -/
def expandStep : Step ι → List (Step ι)
  | Step.gate g => g.expandTof.map Step.gate
  | Step.meas i b => [Step.meas i b]

/-- Replace every Toffoli gate of a path by its exact Clifford+T circuit. -/
def expandPath (p : List (Step ι)) : List (Step ι) := p.flatMap expandStep

lemma evalPath_append (p q : List (Step ι)) : evalPath (p ++ q) = evalPath q * evalPath p := by
  induction p with
  | nil => simp [evalPath]
  | cons s p ih => simp only [List.cons_append, evalPath, ih, mul_assoc]

lemma evalPath_map_gate (gs : List (Gate ι)) :
    evalPath (gs.map Step.gate) = Circ.listOp gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, evalPath, ih, Circ.listOp, Step.op]

lemma evalPath_expandStep (s : Step ι) : evalPath (expandStep s) = s.op := by
  cases s with
  | gate g => rw [expandStep, evalPath_map_gate, Gate.listOp_expandTof]; rfl
  | meas i b => simp [expandStep, evalPath]

lemma evalPath_expandPath (p : List (Step ι)) : evalPath (expandPath p) = evalPath p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    rw [expandPath, List.flatMap_cons, evalPath_append, ← expandPath, ih, evalPath_expandStep]
    rfl

omit [Fintype ι] in
lemma cost_expandStep_le (s : Step ι) (hs : s.Elem) :
    ((expandStep s).map Step.cost).sum ≤ 7 * s.tof := by
  cases s with
  | gate g =>
    simp only [expandStep, List.map_map]
    have e : (Step.cost ∘ Step.gate : Gate ι → ℕ) = Gate.cost := rfl
    rw [e]
    calc (g.expandTof.map Gate.cost).sum ≤ 7 * g.cost := Gate.cost_expandTof_le g
      _ = 7 * (Step.gate g).tof := by
        rw [Gate.cost_eq_tof (Gate.Elem.noT hs)]; rfl
  | meas i b => simp [expandStep, Step.cost, Step.tof]

omit [Fintype ι] in
lemma cost_expandPath_le (p : List (Step ι)) (hp : ∀ s ∈ p, s.Elem) :
    ((expandPath p).map Step.cost).sum ≤ 7 * (p.map Step.tof).sum := by
  induction p with
  | nil => simp [expandPath]
  | cons s p ih =>
    rw [expandPath, List.flatMap_cons, List.map_append, List.sum_append, ← expandPath,
      List.map_cons, List.sum_cons, mul_add]
    exact Nat.add_le_add (cost_expandStep_le s (hp s List.mem_cons_self))
      (ih fun s' hs' => hp s' (List.mem_cons_of_mem _ hs'))

omit [Fintype ι] in
lemma noTof_expandPath (p : List (Step ι)) : ∀ s ∈ expandPath p, s.NoTof := by
  intro s hs
  rw [expandPath, List.mem_flatMap] at hs
  obtain ⟨s₀, -, hs⟩ := hs
  cases s₀ with
  | gate g =>
    simp only [expandStep, List.mem_map] at hs
    obtain ⟨g', hg', rfl⟩ := hs
    exact Gate.isToffoli_of_mem_expandTof hg'
  | meas i b =>
    simp only [expandStep, List.mem_singleton] at hs
    subst hs
    trivial

/-- **The contraction theorem for elementary paths**: at most seven copy wires per Toffoli
gate. -/
theorem core_elem (p : List (Step ι)) (hp : ∀ s ∈ p, s.Elem) {ρ : Type} [Fintype ρ]
    [DecidableEq ρ] (φ : Bits (ι ⊕ ρ) → ℂ) (hφ : IsPS φ) :
    ∃ (τ : Type) (_ : Fintype τ) (_ : DecidableEq τ) (σ : τ → Bool)
      (Ψ : Bits (ι ⊕ (ρ ⊕ τ)) → ℂ),
      Fintype.card τ ≤ 7 * (p.map Step.tof).sum ∧ IsPS Ψ ∧
      ∀ z : Bits (ι ⊕ ρ), actL (evalPath p) φ z =
        ∑ m : Bits τ, zphase σ m * Ψ (Sum.elim (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) m)) := by
  obtain ⟨τ, i1, i2, σ, Ψ, hc, hΨ, hrel⟩ :=
    core_basic (expandPath p) (noTof_expandPath p) φ hφ
  refine ⟨τ, i1, i2, σ, Ψ, hc.trans (cost_expandPath_le p hp), hΨ, fun z => ?_⟩
  rw [← hrel, evalPath_expandPath]

end Expand

end Lower

end Graded
