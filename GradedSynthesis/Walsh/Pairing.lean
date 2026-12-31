import GradedSynthesis.Walsh.SignLayer

/-!
# Pairings and the weights of their intersections

A pairing of a finite set of positions `α` is a fixed-point-free involution (`IsPairing`). For a
pairing `π` and values in a finite set `V` of size `z`, `E_π` is the set of tuples `x : α → V`
constant on the pairs of `π` (`Compat π x`), and `NN V π σ = |E_π ∩ E_σ|`.

* `pairing_bounds`: for `|α| = 2k` and every pairing `π`, `|E_π| ≤ z^k` and
  `Σ_{σ ≠ π} (|E_π ∩ E_σ| / z^k)^{1/2} ≤ ∏_{a<k} (1 + 2a/√z) - 1`. Fix a position `a` with
  partner `p`. A pairing with the same pair `{a, p}` restricts to the other positions with the same
  weight (`restrictP`); any other pairing pairs `a` with some `p'` and `p` with some `u`, and the
  pairing that joins `p'` with `u` instead (`rerouteP`) has weight larger by `√z`. Both maps are
  injective on their domains (`restrict_inj`, `reroute_inj`).
* `exists_pairing_compat`: every tuple in which every value occurs an even number of times is
  constant on the pairs of some pairing.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

universe u

section Pairing

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- A pairing of `α`: a fixed-point-free involution. -/
def IsPairing (σ : α → α) : Prop := ∀ i, σ (σ i) = i ∧ σ i ≠ i

instance (σ : α → α) : Decidable (IsPairing σ) := by unfold IsPairing; infer_instance

/-- The pairings of `α`. -/
abbrev Pairing (α : Type u) [Fintype α] [DecidableEq α] : Type u := {σ : α → α // IsPairing σ}

/-- `x` is constant on the pairs of `σ`. -/
def Compat {V : Type*} (σ : α → α) (x : α → V) : Prop := ∀ i, x (σ i) = x i

instance {V : Type*} [DecidableEq V] (σ : α → α) (x : α → V) : Decidable (Compat σ x) := by
  unfold Compat; infer_instance

/-- `|E_π ∩ E_σ|`: the tuples constant on the pairs of both `π` and `σ`. -/
def NN (V : Type*) [Fintype V] [DecidableEq V] (π σ : α → α) : ℕ :=
  (Finset.univ.filter fun x : α → V => Compat π x ∧ Compat σ x).card

lemma IsPairing.injective {σ : α → α} (hσ : IsPairing σ) : Function.Injective σ :=
  fun x y h => by rw [← (hσ x).1, h, (hσ y).1]

/-- The positions other than `a` and `p`. -/
abbrev Rest (a p : α) : Type u := {i : α // i ≠ a ∧ i ≠ p}

lemma card_rest {a p : α} (h : a ≠ p) : Fintype.card (Rest a p) = Fintype.card α - 2 := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun i : α => i ≠ a ∧ i ≠ p) = Finset.univ \ {a, p} := by
    ext i; simp [not_or]
  rw [this, Finset.card_univ_sdiff, Finset.card_pair h]

/-! ### Restriction of a pairing containing the pair `{a, p}` -/

lemma restrict_mem {σ : α → α} (hσ : IsPairing σ) {a p : α} (hap : σ a = p) (i : Rest a p) :
    σ i.1 ≠ a ∧ σ i.1 ≠ p := by
  refine ⟨fun h => i.2.2 ?_, fun h => i.2.1 ?_⟩
  · rw [← (hσ i.1).1, h, hap]
  · rw [← (hσ i.1).1, h, ← hap, (hσ a).1]

/-- The restriction of a pairing with `σ a = p` to the other positions. -/
def restrictP {σ : α → α} (hσ : IsPairing σ) {a p : α} (hap : σ a = p) (i : Rest a p) :
    Rest a p :=
  ⟨σ i.1, restrict_mem hσ hap i⟩

lemma restrictP_isPairing {σ : α → α} (hσ : IsPairing σ) {a p : α} (hap : σ a = p) :
    IsPairing (restrictP hσ hap) := fun i =>
  ⟨Subtype.ext (hσ i.1).1, fun h => (hσ i.1).2 (congrArg Subtype.val h)⟩

/-- The restriction as a pairing of the rest. -/
def resP {a p : α} (σ : Pairing α) (hap : σ.1 a = p) : Pairing (Rest a p) :=
  ⟨restrictP σ.2 hap, restrictP_isPairing σ.2 hap⟩

/-- Two pairings with the pair `{a, p}` and equal restrictions are equal. -/
lemma restrict_inj {a p : α} {σ τ : Pairing α} (hσ : σ.1 a = p) (hτ : τ.1 a = p)
    (h : resP σ hσ = resP τ hτ) : σ = τ := by
  apply Subtype.ext
  funext j
  by_cases hja : j = a
  · subst hja; rw [hσ, hτ]
  by_cases hjp : j = p
  · subst hjp
    have e1 : σ.1 j = a := by rw [← hσ, (σ.2 a).1]
    have e2 : τ.1 j = a := by rw [← hτ, (τ.2 a).1]
    rw [e1, e2]
  · have := congrArg (fun ρ : Pairing (Rest a p) => (ρ.1 ⟨j, hja, hjp⟩).1) h
    simpa [resP, restrictP] using this

/-! ### Rerouting a pairing that separates `a` from `p` -/

/-- Joins `σ a` with `σ p` and agrees with `σ` elsewhere. -/
def rerouteF (σ : α → α) (a p : α) (i : α) : α :=
  if i = σ a then σ p else if i = σ p then σ a else σ i

lemma rerouteF_of_ne {σ : α → α} {a p i : α} (h1 : i ≠ σ a) (h2 : i ≠ σ p) :
    rerouteF σ a p i = σ i := by
  simp [rerouteF, h1, h2]

lemma rerouteF_self {σ : α → α} {a p : α} : rerouteF σ a p (σ a) = σ p := by
  simp [rerouteF]

lemma reroute_mem {σ : α → α} (hσ : IsPairing σ) {a p : α} (hne : σ a ≠ p) (i : α) :
    rerouteF σ a p i ≠ a ∧ rerouteF σ a p i ≠ p := by
  unfold rerouteF
  split_ifs with h1 h2
  · refine ⟨fun h => hne ?_, (hσ p).2⟩
    rw [← h, (hσ p).1]
  · exact ⟨(hσ a).2, hne⟩
  · refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
    · rw [← h, (hσ i).1]
    · rw [← h, (hσ i).1]

lemma rerouteF_invol {σ : α → α} (hσ : IsPairing σ) {a p : α} (hap : a ≠ p) (i : α)
    (hi : i ≠ a ∧ i ≠ p) :
    rerouteF σ a p (rerouteF σ a p i) = i ∧ rerouteF σ a p i ≠ i := by
  have hinj := hσ.injective
  have hsap : σ a ≠ σ p := fun h => hap (hinj h)
  by_cases h1 : i = σ a
  · subst h1
    rw [rerouteF_self]
    refine ⟨?_, fun h => hsap h.symm⟩
    unfold rerouteF
    rw [if_neg (Ne.symm hsap), if_pos rfl]
  by_cases h2 : i = σ p
  · subst h2
    have e : rerouteF σ a p (σ p) = σ a := by
      unfold rerouteF; rw [if_neg (Ne.symm hsap), if_pos rfl]
    rw [e, rerouteF_self]
    exact ⟨rfl, hsap⟩
  · rw [rerouteF_of_ne h1 h2]
    have e1 : σ i ≠ σ a := fun h => hi.1 (hinj h)
    have e2 : σ i ≠ σ p := fun h => hi.2 (hinj h)
    rw [rerouteF_of_ne e1 e2, (hσ i).1]
    exact ⟨rfl, (hσ i).2⟩

/-- The rerouted pairing of the rest, for a pairing with `σ a ≠ p`. -/
def rerP {a p : α} (σ : Pairing α) (hne : σ.1 a ≠ p) (hap : a ≠ p) : Pairing (Rest a p) :=
  ⟨fun i => ⟨rerouteF σ.1 a p i.1, reroute_mem σ.2 hne i.1⟩, fun i =>
    ⟨Subtype.ext (rerouteF_invol σ.2 hap i.1 i.2).1,
      fun h => (rerouteF_invol σ.2 hap i.1 i.2).2 (congrArg Subtype.val h)⟩⟩

/-- A pairing with `σ a ≠ p` is determined by `σ a` and its rerouted pairing. -/
lemma reroute_inj {a p : α} (hap : a ≠ p) {σ τ : Pairing α} (hσ : σ.1 a ≠ p) (hτ : τ.1 a ≠ p)
    (h1 : σ.1 a = τ.1 a) (h2 : rerP σ hσ hap = rerP τ hτ hap) : σ = τ := by
  have hmem : σ.1 a ≠ a ∧ σ.1 a ≠ p := ⟨(σ.2 a).2, hσ⟩
  have hr : ∀ i : Rest a p, rerouteF σ.1 a p i.1 = rerouteF τ.1 a p i.1 := fun i =>
    congrArg (fun ρ : Pairing (Rest a p) => (ρ.1 i).1) h2
  have hp : σ.1 p = τ.1 p := by
    have := hr ⟨σ.1 a, hmem⟩
    simp only at this
    rw [rerouteF_self, h1, rerouteF_self] at this
    exact this
  apply Subtype.ext
  funext j
  by_cases hja : j = a
  · subst hja; exact h1
  by_cases hjs : j = σ.1 a
  · rw [hjs, (σ.2 a).1, h1, (τ.2 a).1]
  by_cases hjp : j = p
  · subst hjp; exact hp
  by_cases hju : j = σ.1 p
  · rw [hju, (σ.2 p).1, hp, (τ.2 p).1]
  · have := hr ⟨j, hja, hjp⟩
    simp only at this
    rw [rerouteF_of_ne hjs hju, rerouteF_of_ne (h1 ▸ hjs) (hp ▸ hju)] at this
    exact this

/-! ### Bounds on the intersections -/

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- With the common pair `{a, π a}`: `|E_π ∩ E_σ| ≤ z |E_{π₀} ∩ E_{σ₀}|`. -/
lemma NN_le_restrict {a : α} (π σ : Pairing α) (hσ : σ.1 a = π.1 a) :
    NN V π.1 σ.1 ≤ Fintype.card V * NN V (resP π rfl).1 (resP σ hσ).1 := by
  unfold NN
  rw [← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun x => (x a, fun i : Rest a (π.1 a) => x i.1)) ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hx
    simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_filter, Set.mem_prod,
      Set.mem_univ, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨fun i => hx.1 i.1, fun i => hx.2 i.1⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
    simp only [Prod.mk.injEq] at hxy
    funext j
    by_cases hja : j = a
    · subst hja; exact hxy.1
    by_cases hjp : j = π.1 a
    · rw [hjp, hx.1 a, hy.1 a]; exact hxy.1
    · exact congrFun hxy.2 ⟨j, hja, hjp⟩

/-- Without the common pair: `|E_π ∩ E_σ| ≤ |E_{π₀} ∩ E_ρ|` for the rerouted pairing `ρ`. -/
lemma NN_le_reroute {a : α} (π σ : Pairing α) (hne : σ.1 a ≠ π.1 a) :
    NN V π.1 σ.1 ≤ NN V (resP π rfl).1 (rerP σ hne (π.2 a).2.symm).1 := by
  unfold NN
  refine Finset.card_le_card_of_injOn (fun x i => x i.1) ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
    refine ⟨fun i => hx.1 i.1, fun i => ?_⟩
    show x (rerouteF σ.1 a (π.1 a) i.1) = x i.1
    have hpa : x (π.1 a) = x a := hx.1 a
    have hsa : x (σ.1 a) = x a := hx.2 a
    have hsp : x (σ.1 (π.1 a)) = x (π.1 a) := hx.2 (π.1 a)
    unfold rerouteF
    split_ifs with h1 h2
    · rw [h1, hsp, hpa, hsa]
    · rw [h2, hsp, hpa, hsa]
    · exact hx.2 i.1
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
    have hxy' : ∀ i : Rest a (π.1 a), x i.1 = y i.1 := fun i => congrFun hxy i
    have hmem : σ.1 a ≠ a ∧ σ.1 a ≠ π.1 a := ⟨(σ.2 a).2, hne⟩
    have hxa : x a = y a := by
      rw [← hx.2 a, ← hy.2 a]; exact hxy' ⟨σ.1 a, hmem⟩
    funext j
    by_cases hja : j = a
    · subst hja; exact hxa
    by_cases hjp : j = π.1 a
    · rw [hjp, hx.1 a, hy.1 a]; exact hxa
    · exact hxy' ⟨j, hja, hjp⟩

/-! ### The weighted sum over pairings -/

/-- `∏_{a<k} (1 + 2a/√z)`. -/
noncomputable def prodW (z : ℝ) (k : ℕ) : ℝ := ∏ a ∈ Finset.range k, (1 + 2 * a / Real.sqrt z)

lemma sum_le_of_inj_attach {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (f : ι → ℝ) (F : κ → ℝ)
    (hF : ∀ y, 0 ≤ F y) (g : {x // x ∈ s} → κ) (hg : Function.Injective g)
    (hfg : ∀ x : {x // x ∈ s}, f x.1 ≤ F (g x)) (T : Finset κ) (hT : ∀ x, g x ∈ T) :
    ∑ x ∈ s, f x ≤ ∑ y ∈ T, F y := by
  rw [← Finset.sum_attach]
  calc ∑ x ∈ s.attach, f x.1 ≤ ∑ x ∈ s.attach, F (g x) := Finset.sum_le_sum fun x _ => hfg x
    _ = ∑ y ∈ s.attach.image g, F y := (Finset.sum_image fun x _ y _ h => hg h).symm
    _ ≤ ∑ y ∈ T, F y := Finset.sum_le_sum_of_subset_of_nonneg (by
        intro y hy
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hy
        exact hT x) (fun y _ _ => hF y)

/-- **The pairing sum.** For `|α| = 2k` and a pairing `π`: `|E_π| ≤ z^k` and
`Σ_{σ ≠ π} (|E_π ∩ E_σ| / z^k)^{1/2} ≤ ∏_{a<k} (1 + 2a/√z) - 1`, where `z = |V|`. -/
theorem pairing_bounds [Nonempty V] (k : ℕ) :
    ∀ {α : Type u} [Fintype α] [DecidableEq α], Fintype.card α = 2 * k → ∀ π : Pairing α,
      (NN V π.1 π.1 : ℝ) ≤ (Fintype.card V : ℝ) ^ k ∧
      ∑ σ ∈ Finset.univ.filter (· ≠ π),
          Real.sqrt (NN V π.1 σ.1 / (Fintype.card V : ℝ) ^ k) ≤
        prodW (Fintype.card V) k - 1 := by
  have hz : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  induction k with
  | zero =>
    intro α _ _ hα π
    have hempty : IsEmpty α := Fintype.card_eq_zero_iff.1 (by simpa using hα)
    have hsub : ∀ σ : Pairing α, σ = π := fun σ =>
      Subtype.ext (funext fun i => (hempty.false i).elim)
    refine ⟨?_, ?_⟩
    · have h1 : NN V π.1 π.1 ≤ 1 := by
        unfold NN
        calc _ ≤ (Finset.univ : Finset (α → V)).card := Finset.card_filter_le _ _
          _ = 1 := by simp
      simpa using (Nat.cast_le (α := ℝ)).2 h1
    · have h0 : Finset.univ.filter (· ≠ π) = ∅ := by
        ext σ; simp [hsub σ]
      rw [h0, Finset.sum_empty, prodW, Finset.prod_range_zero]
      norm_num
  | succ k ih =>
    intro α _ _ hα π
    obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
    have hap : a ≠ π.1 a := (π.2 a).2.symm
    have hcard : Fintype.card (Rest a (π.1 a)) = 2 * k := by rw [card_rest hap]; omega
    obtain ⟨ih1, ih2⟩ := ih (α := Rest a (π.1 a)) hcard (resP (a := a) π rfl)
    have hzk : (0 : ℝ) < (Fintype.card V : ℝ) ^ k := pow_pos hz k
    have hsz : (0 : ℝ) < Real.sqrt (Fintype.card V) := Real.sqrt_pos.2 hz
    -- part (i)
    have hNπ : (NN V π.1 π.1 : ℝ) ≤ (Fintype.card V : ℝ) ^ (k + 1) := by
      have h1 := NN_le_restrict V (a := a) π π rfl
      calc (NN V π.1 π.1 : ℝ) ≤ (Fintype.card V : ℝ) * NN V (resP (a := a) π rfl).1 (resP (a := a) π rfl).1 := by
            exact_mod_cast h1
        _ ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ k := by gcongr
        _ = (Fintype.card V : ℝ) ^ (k + 1) := by ring
    refine ⟨hNπ, ?_⟩
    -- the full sum on the rest
    set W₀ : Pairing (Rest a (π.1 a)) → ℝ :=
      fun ρ => Real.sqrt (NN V (resP (a := a) π rfl).1 ρ.1 / (Fintype.card V : ℝ) ^ k) with hW₀
    have hW₀nn : ∀ ρ, 0 ≤ W₀ ρ := fun ρ => Real.sqrt_nonneg _
    have hsum₀ : ∑ ρ, W₀ ρ ≤ prodW (Fintype.card V) k := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ resP (a := a) π rfl)]
      have hs : (Finset.univ.filter fun ρ => ¬ρ ≠ resP (a := a) π rfl) = {resP (a := a) π rfl} := by
        ext ρ; simp
      rw [hs, Finset.sum_singleton]
      have hW1 : W₀ (resP (a := a) π rfl) ≤ 1 := by
        rw [hW₀, Real.sqrt_le_one, div_le_one hzk]
        exact ih1
      linarith [ih2]
    -- split the sum
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ≠ π))
      (fun σ : Pairing α => σ.1 a = π.1 a)]
    -- pairings with the pair `{a, π a}`
    have hA : ∑ σ ∈ (Finset.univ.filter (· ≠ π)).filter (fun σ : Pairing α => σ.1 a = π.1 a),
        Real.sqrt (NN V π.1 σ.1 / (Fintype.card V : ℝ) ^ (k + 1)) ≤
          prodW (Fintype.card V) k - 1 := by
      refine (sum_le_of_inj_attach _ _ W₀ hW₀nn
        (fun x => resP x.1 (Finset.mem_filter.1 x.2).2) ?_ ?_ _ ?_).trans ih2
      · intro x y h
        exact Subtype.ext (restrict_inj _ _ h)
      · intro x
        have h1 := NN_le_restrict V (a := a) π x.1 (Finset.mem_filter.1 x.2).2
        apply Real.sqrt_le_sqrt
        rw [div_le_div_iff₀ (pow_pos hz _) hzk, pow_succ]
        have : (NN V π.1 x.1.1 : ℝ) ≤ Fintype.card V *
            NN V (resP (a := a) π rfl).1 (resP x.1 (Finset.mem_filter.1 x.2).2).1 := by exact_mod_cast h1
        nlinarith
      · intro x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        have hx := (Finset.mem_filter.1 (Finset.mem_filter.1 x.2).1).2
        exact hx (restrict_inj _ rfl h)
    -- the other pairings
    have hB : ∑ σ ∈ (Finset.univ.filter (· ≠ π)).filter (fun σ : Pairing α => ¬σ.1 a = π.1 a),
        Real.sqrt (NN V π.1 σ.1 / (Fintype.card V : ℝ) ^ (k + 1)) ≤
          2 * k / Real.sqrt (Fintype.card V) * prodW (Fintype.card V) k := by
      have hle := sum_le_of_inj_attach
        ((Finset.univ.filter (· ≠ π)).filter (fun σ : Pairing α => ¬σ.1 a = π.1 a))
        (fun σ : Pairing α => Real.sqrt (NN V π.1 σ.1 / (Fintype.card V : ℝ) ^ (k + 1)))
        (fun y : Rest a (π.1 a) × Pairing (Rest a (π.1 a)) => W₀ y.2 / Real.sqrt (Fintype.card V))
        (fun y => div_nonneg (hW₀nn _) hsz.le)
        (fun x => (⟨x.1.1 a, (x.1.2 a).2, (Finset.mem_filter.1 x.2).2⟩,
          rerP x.1 (Finset.mem_filter.1 x.2).2 hap)) ?_ ?_ Finset.univ (fun _ => Finset.mem_univ _)
      · refine hle.trans ?_
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← Finset.sum_div]
        have hk : (0 : ℝ) ≤ 2 * k / Real.sqrt (Fintype.card V) := by positivity
        calc ((2 * k : ℕ) : ℝ) * ((∑ y, W₀ y) / Real.sqrt (Fintype.card V)) =
            2 * k / Real.sqrt (Fintype.card V) * ∑ y, W₀ y := by push_cast; ring
          _ ≤ 2 * k / Real.sqrt (Fintype.card V) * prodW (Fintype.card V) k :=
            mul_le_mul_of_nonneg_left hsum₀ hk
      · intro x y h
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
        exact Subtype.ext (reroute_inj hap _ _ h.1 h.2)
      · intro x
        have h1 := NN_le_reroute V (a := a) π x.1 (Finset.mem_filter.1 x.2).2
        show Real.sqrt _ ≤ Real.sqrt _ / Real.sqrt _
        rw [← Real.sqrt_div' _ hz.le]
        apply Real.sqrt_le_sqrt
        rw [div_div, ← pow_succ]
        exact (div_le_div_iff_of_pos_right (pow_pos hz _)).2 (by exact_mod_cast h1)
    calc _ ≤ (prodW (Fintype.card V) k - 1) +
          2 * k / Real.sqrt (Fintype.card V) * prodW (Fintype.card V) k := add_le_add hA hB
      _ = prodW (Fintype.card V) (k + 1) - 1 := by
        rw [prodW, prodW, Finset.prod_range_succ]
        ring

/-! ### Every tuple with even multiplicities is constant on the pairs of a pairing -/

/-- Every value of `x` occurs an even number of times. -/
def EvenOcc {V : Type*} [DecidableEq V] (x : α → V) : Prop :=
  ∀ y, Even (Finset.univ.filter fun i => x i = y).card

lemma evenOcc_rest {V : Type*} [DecidableEq V] {x : α → V} (hx : EvenOcc x) {a p : α}
    (hap : a ≠ p) (hxp : x p = x a) : EvenOcc (fun i : Rest a p => x i.1) := by
  intro y
  have hc : (Finset.univ.filter fun i : Rest a p => x i.1 = y).card =
      (Finset.univ.filter fun i : α => x i = y ∧ i ≠ a ∧ i ≠ p).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi, i.2⟩
    · intro i _ j _ h
      exact Subtype.ext h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i, hi.2⟩, by simp [hi.1], rfl⟩
  rw [hc]
  by_cases hy : x a = y
  · have hsub : (Finset.univ.filter fun i : α => x i = y ∧ i ≠ a ∧ i ≠ p) =
        (Finset.univ.filter fun i : α => x i = y) \ {a, p} := by
      ext i; simp [not_or]
    have hpair : ({a, p} : Finset α) ⊆ Finset.univ.filter fun i : α => x i = y := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [hy, hxp]
    rw [hsub, Finset.card_sdiff_of_subset hpair, Finset.card_pair hap]
    have h2 : 2 ≤ (Finset.univ.filter fun i : α => x i = y).card := by
      rw [← Finset.card_pair hap]; exact Finset.card_le_card hpair
    exact (hx y).tsub (by decide)
  · have hsub : (Finset.univ.filter fun i : α => x i = y ∧ i ≠ a ∧ i ≠ p) =
        Finset.univ.filter fun i : α => x i = y := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro hi
      refine ⟨fun h => hy (h ▸ hi), fun h => hy ?_⟩
      rw [← hxp, ← h]; exact hi
    rw [hsub]
    exact hx y

/-- **Every tuple with even multiplicities is constant on the pairs of some pairing.** -/
theorem exists_pairing_compat {V : Type*} [DecidableEq V] (n : ℕ) :
    ∀ {α : Type u} [Fintype α] [DecidableEq α], Fintype.card α = n → ∀ x : α → V, EvenOcc x →
      ∃ σ : Pairing α, Compat σ.1 x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro α _ _ hn x hx
    rcases isEmpty_or_nonempty α with hα | ⟨⟨a⟩⟩
    · exact ⟨⟨id, fun i => (hα.false i).elim⟩, fun i => (hα.false i).elim⟩
    -- a second position with the value of `a`
    obtain ⟨p, hp, hpa⟩ : ∃ p, x p = x a ∧ p ≠ a := by
      have h1 : 1 ≤ (Finset.univ.filter fun i => x i = x a).card :=
        Finset.card_pos.2 ⟨a, by simp⟩
      have h2 : 1 < (Finset.univ.filter fun i => x i = x a).card := by
        rcases hx (x a) with ⟨r, hr⟩
        omega
      obtain ⟨p, hp, hne⟩ := Finset.exists_mem_ne h2 a
      exact ⟨p, (Finset.mem_filter.1 hp).2, hne⟩
    have hap : a ≠ p := hpa.symm
    have h2 : 2 ≤ Fintype.card α := by rw [← Finset.card_pair hap]; exact Finset.card_le_univ _
    have hlt : Fintype.card (Rest a p) < n := by rw [card_rest hap]; omega
    obtain ⟨ρ, hρ⟩ := ih _ hlt rfl (fun i : Rest a p => x i.1) (evenOcc_rest hx hap hp)
    let σf : α → α := fun i =>
      if h1 : i = a then p else if h2 : i = p then a else (ρ.1 ⟨i, h1, h2⟩).1
    have hσa : σf a = p := by simp [σf]
    have hσp : σf p = a := by simp [σf, hpa]
    have hσr : ∀ i : Rest a p, σf i.1 = (ρ.1 i).1 := by
      intro i; simp [σf, i.2.1, i.2.2]
    refine ⟨⟨σf, fun i => ?_⟩, fun i => ?_⟩
    · by_cases h1 : i = a
      · subst h1; rw [hσa, hσp]; exact ⟨rfl, hpa⟩
      by_cases h2 : i = p
      · subst h2; rw [hσp, hσa]; exact ⟨rfl, hap⟩
      have e := hσr ⟨i, h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [e, hσr (ρ.1 ⟨i, h1, h2⟩), (ρ.2 _).1]
      · rw [e]; exact fun h => (ρ.2 ⟨i, h1, h2⟩).2 (Subtype.ext h)
    · show x (σf i) = x i
      by_cases h1 : i = a
      · subst h1; rw [hσa, hp]
      by_cases h2 : i = p
      · subst h2; rw [hσp, hp]
      · rw [hσr ⟨i, h1, h2⟩]; exact hρ ⟨i, h1, h2⟩

end Pairing

end Walsh

end Graded
