import GradedSynthesis.Tower.Reroute

/-!
# The routing-graph draws of a tower description (the routing lemma and the compiler)

The compiler draws the routing graph of every coded level of the tower uniformly at random, at
most `n` times per level, and keeps the first draw that passes the level's tests:

* `Draws n D`: `n` draws at every coded level of the tower description `D`; `drawLaw n D`: all
  draws independent and uniform (`graphLaw`);
* `SpecW.graphOpt S n a`: the first draw of `a` that passes the tests of the spec `S`, as a tested
  graph (`SpecW.graphOfDraw`); **`routeOf n D d`**: the accepted graphs of all coded levels, a
  `RouteChoice D` (`none` if some level has no passing draw);
* **`P_routeOf_none`**: some level has no passing draw with probability at most
  `nLev D · (9/70)^n` (`nLev D` coded levels; `SpecW.P_draws_fail` and the union bound);
* **`E_drawCount`**: the expected number of draws up to acceptance, summed over the levels, is at
  most `nLev D · 70/61` (`SpecW.E_draws_le`).

The marginals of independent products: `FinLaw.E_prod_fst`, `E_prod_snd`, `P_prod_fst`,
`P_prod_snd`.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace FinLaw

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The expectation of a function of the first coordinate of an independent product. -/
lemma E_prod_fst (μ : FinLaw α) (ν : FinLaw β) (f : α → ℝ) :
    (μ.prod ν).E (fun p => f p.1) = μ.E f := by
  unfold E prod
  simp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : ∑ b, μ.w a * ν.w b * f a = μ.w a * f a * ∑ b, ν.w b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [this, ν.sum_one, mul_one]

/-- The expectation of a function of the second coordinate of an independent product. -/
lemma E_prod_snd (μ : FinLaw α) (ν : FinLaw β) (g : β → ℝ) :
    (μ.prod ν).E (fun p => g p.2) = ν.E g := by
  unfold E prod
  simp only
  rw [Fintype.sum_prod_type]
  have : ∀ a, ∑ b, μ.w a * ν.w b * g b = μ.w a * ∑ b, ν.w b * g b := fun a => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [this]
  rw [← Finset.sum_mul, μ.sum_one, one_mul]

/-- The probability of an event of the first coordinate of an independent product. -/
lemma P_prod_fst (μ : FinLaw α) (ν : FinLaw β) (s : Set α) :
    (μ.prod ν).P {p | p.1 ∈ s} = μ.P s := by
  classical
  rw [P_eq_E, P_eq_E]
  exact E_prod_fst μ ν (fun a => if a ∈ s then 1 else 0)

/-- The probability of an event of the second coordinate of an independent product. -/
lemma P_prod_snd (μ : FinLaw α) (ν : FinLaw β) (s : Set β) :
    (μ.prod ν).P {p | p.2 ∈ s} = ν.P s := by
  classical
  rw [P_eq_E, P_eq_E]
  exact E_prod_snd μ ν (fun b => if b ∈ s then 1 else 0)

end FinLaw

namespace Tower

open Node Call Bank

variable {K : ℕ} {hc jc : ℕ → ℕ}

/-- The drawn graphs of a coded level: three neighbours for every bank position among the `2^k`
intermediate positions. -/
abbrev SpecW.GraphT {Tc wc : ℕ} (S : SpecW Tc wc) : Type := Fin S.R → Fin 3 → (Fin S.rt.k → Bool)

/-- **The graph draws of a tower description**: `n` draws at every coded level. -/
def Draws (n : ℕ) : {H T w : ℕ} → TD K hc jc H T w → Type
  | _, _, _, .leaf _ _ _ => Unit
  | _, _, _, .node D S _ => Draws n D × Att S.GraphT n

/-- `Fintype` instance for the graph draws. -/
@[reducible] def Draws.instFintype (n : ℕ) :
    {H T w : ℕ} → (D : TD K hc jc H T w) → Fintype (Draws n D)
  | _, _, _, .leaf _ _ _ => inferInstanceAs (Fintype Unit)
  | _, _, _, .node D S _ =>
    letI := Draws.instFintype n D
    inferInstanceAs (Fintype (Draws n D × Att S.GraphT n))

instance (n : ℕ) {H T w : ℕ} (D : TD K hc jc H T w) : Fintype (Draws n D) :=
  Draws.instFintype n D

/-- **The law of the graph draws**: independent uniform draws at every coded level. -/
noncomputable def drawLaw (n : ℕ) : {H T w : ℕ} → (D : TD K hc jc H T w) → FinLaw (Draws n D)
  | _, _, _, .leaf _ _ _ => (FinLaw.dirac () : FinLaw Unit)
  | _, _, _, .node D S _ => (drawLaw n D).prod (attLaw (graphLaw S.R S.rt.k) n)

/-- **The accepted graph of a coded level**: the first of the `n` draws that passes the tests. -/
noncomputable def SpecW.graphOpt {Tc wc : ℕ} (S : SpecW Tc wc) (n : ℕ) (a : Att S.GraphT n) :
    Option S.Graph :=
  match h : firstAcc (BatchW.GraphOK S.m S.rt.hh) n a with
  | some p => some (S.graphOfDraw a p h)
  | none => none

lemma SpecW.graphOpt_eq_none {Tc wc : ℕ} (S : SpecW Tc wc) (n : ℕ) (a : Att S.GraphT n) :
    S.graphOpt n a = none ↔ firstAcc (BatchW.GraphOK S.m S.rt.hh) n a = none := by
  unfold SpecW.graphOpt
  split
  · rename_i p h
    simp [h]
  · rename_i h
    simp [h]

/-- The accepted graph of a level is its first passing draw. -/
lemma SpecW.graphOpt_eq_some {Tc wc : ℕ} (S : SpecW Tc wc) (n : ℕ) (a : Att S.GraphT n)
    (g : S.Graph) (hg : S.graphOpt n a = some g) :
    ∃ i, firstAcc (BatchW.GraphOK S.m S.rt.hh) n a = some (i, g.1) := by
  unfold SpecW.graphOpt at hg
  split at hg
  · rename_i p h
    simp only [Option.some.injEq] at hg
    subst hg
    exact ⟨p.1, h⟩
  · exact absurd hg (by simp)

/-- **The accepted routing graphs of the draws**: the first passing draw at every coded level;
`none` if some level has no passing draw. -/
noncomputable def routeOf (n : ℕ) :
    {H T w : ℕ} → (D : TD K hc jc H T w) → Draws n D → Option (RouteChoice D)
  | _, _, _, .leaf _ _ _, _ => some ()
  | _, _, _, .node D S _, d =>
    (routeOf n D d.1).bind fun ρ => (S.graphOpt n d.2).map fun g => (ρ, g)

/-- The number of coded levels of a tower description. -/
def nLev : {H T w : ℕ} → TD K hc jc H T w → ℕ
  | _, _, _, .leaf _ _ _ => 0
  | _, _, _, .node D _ _ => nLev D + 1

/-- **The number of graph draws** up to acceptance, summed over the coded levels. -/
noncomputable def drawCount (n : ℕ) :
    {H T w : ℕ} → (D : TD K hc jc H T w) → Draws n D → ℝ
  | _, _, _, .leaf _ _ _, _ => 0
  | _, _, _, .node D S _, d =>
    drawCount n D d.1 + retryCost (fun _ => 1) (BatchW.GraphOK S.m S.rt.hh) n d.2

/-- **Some coded level has no passing draw** with probability at most `nLev D · (9/70)^n`. -/
theorem P_routeOf_none (n : ℕ) : ∀ {H T w : ℕ} (D : TD K hc jc H T w),
    (drawLaw n D).P {d | routeOf n D d = none} ≤ nLev D * (9 / 70) ^ n
  | _, _, _, .leaf ah al eAd => by
    have : {d : Draws n (TD.leaf (K := K) (hc := hc) (jc := jc) ah al eAd) |
        routeOf n (TD.leaf ah al eAd) d = none} = ∅ := by
      ext d; simp [routeOf]
    rw [this, P_empty]
    simp [nLev]
  | _, _, _, .node D S hM => by
    have h1 := P_routeOf_none n D
    have h2 := (S.P_draws_fail n).1
    have hsub : {d : Draws n (TD.node D S hM) | routeOf n (TD.node D S hM) d = none} ⊆
        {p : Draws n D × Att S.GraphT n | p.1 ∈ {d | routeOf n D d = none}} ∪
          {p : Draws n D × Att S.GraphT n |
            p.2 ∈ {x | firstAcc (BatchW.GraphOK S.m S.rt.hh) n x = none}} := by
      intro d hd
      simp only [Set.mem_setOf_eq] at hd
      simp only [Set.mem_union, Set.mem_setOf_eq]
      unfold routeOf at hd
      cases hr : routeOf n D d.1 with
      | none => exact Or.inl hr
      | some ρ =>
        rw [hr] at hd
        right
        simp only [Option.bind_some, Option.map_eq_none_iff] at hd
        exact (S.graphOpt_eq_none n d.2).1 hd
    calc (drawLaw n (TD.node D S hM)).P {d | routeOf n (TD.node D S hM) d = none}
        ≤ ((drawLaw n D).prod (attLaw (graphLaw S.R S.rt.k) n)).P
            ({p | p.1 ∈ {d | routeOf n D d = none}} ∪
              {p | p.2 ∈ {x | firstAcc (BatchW.GraphOK S.m S.rt.hh) n x = none}}) :=
          FinLaw.P_mono _ hsub
      _ ≤ ((drawLaw n D).prod (attLaw (graphLaw S.R S.rt.k) n)).P
            {p | p.1 ∈ {d | routeOf n D d = none}} +
          ((drawLaw n D).prod (attLaw (graphLaw S.R S.rt.k) n)).P
            {p | p.2 ∈ {x | firstAcc (BatchW.GraphOK S.m S.rt.hh) n x = none}} :=
          FinLaw.P_union_two _ _ _
      _ = (drawLaw n D).P {d | routeOf n D d = none} +
          (attLaw (graphLaw S.R S.rt.k) n).P
            {x | firstAcc (BatchW.GraphOK S.m S.rt.hh) n x = none} := by
          rw [FinLaw.P_prod_fst, FinLaw.P_prod_snd]
      _ ≤ nLev D * (9 / 70) ^ n + (9 / 70) ^ n := add_le_add h1 h2
      _ = nLev (TD.node D S hM) * (9 / 70) ^ n := by
          simp only [nLev]
          push_cast
          ring

/-- **The expected number of graph draws** up to acceptance, summed over the coded levels, is at
most `nLev D · 70/61`. -/
theorem E_drawCount (n : ℕ) : ∀ {H T w : ℕ} (D : TD K hc jc H T w),
    (drawLaw n D).E (drawCount n D) ≤ nLev D * (70 / 61)
  | _, _, _, .leaf _ _ _ => by
    simp [drawCount, nLev, FinLaw.E]
  | _, _, _, .node D S hM => by
    have h1 := E_drawCount n D
    have h2 := S.E_draws_le n
    have e : (drawLaw n (TD.node D S hM)).E (drawCount n (TD.node D S hM)) =
        (drawLaw n D).E (drawCount n D) +
          (attLaw (graphLaw S.R S.rt.k) n).E
            (retryCost (fun _ => 1) (BatchW.GraphOK S.m S.rt.hh) n) := by
      show ((drawLaw n D).prod (attLaw (graphLaw S.R S.rt.k) n)).E
          (fun d => drawCount n D d.1 +
            retryCost (fun _ => 1) (BatchW.GraphOK S.m S.rt.hh) n d.2) = _
      rw [FinLaw.E_add', FinLaw.E_prod_fst, FinLaw.E_prod_snd]
    rw [e]
    simp only [nLev]
    push_cast
    linarith

/-- The accepted graphs of a coded level and of the levels below. -/
lemma routeOf_node {H Tc wc : ℕ} (n : ℕ) (D : TD K hc jc H Tc wc) (S : SpecW Tc wc)
    (hM : S.M = Fintype.card (Node.AltG (hc H) (jc H))) (d : Draws n (TD.node D S hM))
    (ρ : RouteChoice (TD.node D S hM)) (h : routeOf n (TD.node D S hM) d = some ρ) :
    routeOf n D d.1 = some ρ.1 ∧ S.graphOpt n d.2 = some ρ.2 := by
  unfold routeOf at h
  cases hr : routeOf n D d.1 with
  | none => rw [hr] at h; simp at h
  | some ρ' =>
    rw [hr] at h
    cases hg : S.graphOpt n d.2 with
    | none => rw [hg] at h; simp at h
    | some g =>
      rw [hg] at h
      simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩

end Tower

end Graded
