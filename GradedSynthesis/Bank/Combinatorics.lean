import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Combinatorial lemmas for induced-matching banks

* `exists_coloring`: greedy proper colouring of a finite set with a symmetric conflict relation
  of bounded degree;
* `exists_subset_odBad`: averaging/deletion argument choosing an `R`-subset whose density of
  off-diagonal "bad" ordered pairs is at most that of the ambient set;
* `exists_groups`: from an edge set partitioned into induced matchings (classes), cut the classes
  into groups of exactly `h` edges and keep `M` of them.
-/

namespace Graded.Bank

open Finset

/-! ### Greedy colouring -/

theorem exists_coloring {α : Type*} [DecidableEq α] (conf : α → α → Prop) [DecidableRel conf]
    (hsymm : ∀ x y, conf x y → conf y x) (D : ℕ) (W₀ : Finset α)
    (hdeg : ∀ x ∈ W₀, #(W₀.filter (fun y => conf x y)) ≤ D) :
    ∃ f : α → Fin (D + 1), ∀ x ∈ W₀, ∀ y ∈ W₀, x ≠ y → conf x y → f x ≠ f y := by
  suffices H : ∀ W : Finset α, W ⊆ W₀ →
      ∃ f : α → Fin (D + 1), ∀ x ∈ W, ∀ y ∈ W, x ≠ y → conf x y → f x ≠ f y from
    H W₀ (subset_refl _)
  intro W
  induction W using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ => 0, by simp⟩
  | insert a W ha ih =>
    intro hW
    obtain ⟨f, hf⟩ := ih (subset_trans (subset_insert a W) hW)
    have haW₀ : a ∈ W₀ := hW (mem_insert_self a W)
    have hused : #((W.filter (fun y => conf a y)).image f) < D + 1 := by
      calc #((W.filter (fun y => conf a y)).image f)
          ≤ #(W.filter (fun y => conf a y)) := card_image_le
        _ ≤ #(W₀.filter (fun y => conf a y)) :=
          card_le_card (filter_subset_filter _ (subset_trans (subset_insert a W) hW))
        _ ≤ D := hdeg a haW₀
        _ < D + 1 := Nat.lt_succ_self D
    obtain ⟨col, hcol⟩ :
        ∃ col : Fin (D + 1), col ∉ (W.filter (fun y => conf a y)).image f := by
      by_contra hcon
      push Not at hcon
      have hsub : (univ : Finset (Fin (D + 1))) ⊆ (W.filter (fun y => conf a y)).image f :=
        fun c _ => hcon c
      have := card_le_card hsub
      simp only [card_univ, Fintype.card_fin] at this
      omega
    refine ⟨Function.update f a col, ?_⟩
    intro x hx y hy hxy hc
    have hx' : x = a ∨ x ∈ W := mem_insert.mp hx
    have hy' : y = a ∨ y ∈ W := mem_insert.mp hy
    rcases hx' with hxa | hxW <;> rcases hy' with hya | hyW
    · exact absurd (hxa.trans hya.symm) hxy
    · rw [hxa] at hc ⊢
      have hya : y ≠ a := fun h => ha (h ▸ hyW)
      rw [Function.update_self, Function.update_of_ne hya]
      intro heq
      apply hcol
      rw [heq]
      exact mem_image_of_mem f (mem_filter.mpr ⟨hyW, hc⟩)
    · rw [hya] at hc ⊢
      have hxa : x ≠ a := fun h => ha (h ▸ hxW)
      rw [Function.update_of_ne hxa, Function.update_self]
      intro heq
      apply hcol
      rw [← heq]
      exact mem_image_of_mem f (mem_filter.mpr ⟨hxW, hsymm _ _ hc⟩)
    · have hxa : x ≠ a := fun h => ha (h ▸ hxW)
      have hya : y ≠ a := fun h => ha (h ▸ hyW)
      rw [Function.update_of_ne hxa, Function.update_of_ne hya]
      exact hf x hxW y hyW hxy hc

/-! ### Choosing a subset with few bad pairs -/

/-- Off-diagonal ordered pairs of `S` satisfying `bad`. -/
def odBad {α : Type*} [DecidableEq α] (bad : α → α → Prop) [DecidableRel bad] (S : Finset α) :
    Finset (α × α) :=
  (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ bad p.1 p.2)

theorem odBad_erase {α : Type*} [DecidableEq α] (bad : α → α → Prop) [DecidableRel bad]
    (S : Finset α) (u : α) :
    odBad bad (S.erase u) = (odBad bad S).filter (fun p => u ≠ p.1 ∧ u ≠ p.2) := by
  ext p
  simp only [odBad, mem_filter, mem_product, mem_erase]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩
    exact ⟨⟨⟨h2, h4⟩, h5⟩, fun h => h1 h.symm, fun h => h3 h.symm⟩
  · rintro ⟨⟨⟨h2, h4⟩, h5⟩, h1, h3⟩
    exact ⟨⟨⟨fun h => h1 h.symm, h2⟩, ⟨fun h => h3 h.symm, h4⟩⟩, h5⟩

theorem sum_card_odBad_erase {α : Type*} [DecidableEq α] (bad : α → α → Prop) [DecidableRel bad]
    (S : Finset α) :
    ∑ u ∈ S, #(odBad bad (S.erase u)) = #(odBad bad S) * (#S - 2) := by
  simp_rw [odBad_erase, card_filter]
  rw [sum_comm, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro p hp
  have hp' : p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 := by
    simp only [odBad, mem_filter, mem_product] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2.1⟩
  rw [← card_filter]
  have hfe : S.filter (fun u => u ≠ p.1 ∧ u ≠ p.2) = (S.erase p.1).erase p.2 := by
    ext u
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3, h2, h1⟩
    · rintro ⟨h3, h2, h1⟩
      exact ⟨h1, h2, h3⟩
  rw [hfe, card_erase_of_mem (mem_erase.mpr ⟨hp'.2.2.symm, hp'.2.1⟩), card_erase_of_mem hp'.1]
  omega

theorem exists_subset_odBad {α : Type*} [DecidableEq α] (bad : α → α → Prop) [DecidableRel bad]
    (R : ℕ) (V : Finset α) (hRV : R ≤ #V) :
    ∃ S ⊆ V, #S = R ∧
      #(odBad bad S) * (#V * (#V - 1)) ≤ #(odBad bad V) * (R * (R - 1)) := by
  suffices H : ∀ k : ℕ, ∀ V : Finset α, #V = R + k →
      ∃ S ⊆ V, #S = R ∧ #(odBad bad S) * (#V * (#V - 1)) ≤ #(odBad bad V) * (R * (R - 1)) by
    exact H (#V - R) V (by omega)
  intro k
  induction k with
  | zero =>
    intro V hV
    refine ⟨V, subset_refl _, by omega, ?_⟩
    rw [hV, Nat.add_zero, mul_comm]
  | succ k ih =>
    intro V hV
    by_cases hR1 : R ≤ 1
    · obtain ⟨S, hSV, hS⟩ := exists_subset_card_eq (show R ≤ #V by omega)
      refine ⟨S, hSV, hS, ?_⟩
      have hS0 : odBad bad S = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        simp only [odBad, mem_filter, mem_product] at hp
        have : 1 < #S := one_lt_card.mpr ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2.1⟩
        omega
      simp [hS0]
    · push Not at hR1
      have hne : V.Nonempty := card_pos.mp (by omega)
      obtain ⟨u, hu, hle⟩ :
          ∃ u ∈ V, #(odBad bad (V.erase u)) * #V ≤ #(odBad bad V) * (#V - 2) := by
        apply exists_le_of_sum_le hne
        rw [← sum_mul, sum_card_odBad_erase, sum_const, smul_eq_mul, mul_comm]
      have hcard : #(V.erase u) = R + k := by rw [card_erase_of_mem hu]; omega
      obtain ⟨S, hSV, hSR, hSb⟩ := ih (V.erase u) hcard
      refine ⟨S, subset_trans hSV (erase_subset u V), hSR, ?_⟩
      rw [hcard] at hSb
      rw [hV] at hle ⊢
      obtain ⟨s, hs⟩ : ∃ s, R + k = s + 1 := ⟨R + k - 1, by omega⟩
      have e1 : R + (k + 1) - 1 = s + 1 := by omega
      have e2 : R + (k + 1) - 2 = s := by omega
      have e3 : R + k - 1 = s := by omega
      have e4 : R + (k + 1) = s + 2 := by omega
      rw [e2, e4] at hle
      rw [e3, hs] at hSb
      rw [e1, e4]
      have hspos : 0 < s := by omega
      set a := #(odBad bad S)
      set b := #(odBad bad (V.erase u))
      set c := #(odBad bad V)
      set ρ := R * (R - 1)
      apply Nat.le_of_mul_le_mul_right _ hspos
      calc a * ((s + 2) * (s + 1)) * s
          = (s + 2) * (a * ((s + 1) * s)) := by ring
        _ ≤ (s + 2) * (b * ρ) := Nat.mul_le_mul_left _ hSb
        _ = (b * (s + 2)) * ρ := by ring
        _ ≤ (c * s) * ρ := Nat.mul_le_mul_right _ hle
        _ = c * ρ * s := by ring

/-! ### Cutting induced matchings into groups of exactly `h` edges -/

theorem exists_groups {R M h : ℕ} {ι : Type*} [DecidableEq ι]
    (E : Finset (Fin R × Fin R)) (κ : Fin R × Fin R → ι) (I : Finset ι)
    (hI : ∀ e ∈ E, κ e ∈ I)
    (hmatch : ∀ e ∈ E, ∀ e' ∈ E, κ e = κ e' → e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2)
    (hind : ∀ e ∈ E, ∀ e' ∈ E, κ e = κ e' → e ≠ e' → (e.1, e'.2) ∉ E)
    (hh : 0 < h) (hM : 0 < M) (hcard : (M + #I) * h ≤ #E) :
    ∃ m : Fin M → Fin h → Fin R × Fin R,
      (∀ x, Function.Injective fun k => (m x k).1) ∧
      (∀ x, Function.Injective fun k => (m x k).2) ∧
      (∀ x k x' k', m x k = m x' k' → x = x') ∧
      (∀ x k k' x' k'', k ≠ k' → m x' k'' ≠ ((m x k).1, (m x k').2)) := by
  classical
  let F : ι → Finset (Fin R × Fin R) := fun i => E.filter (fun e => κ e = i)
  let g : ι → ℕ := fun i => #(F i) / h
  have hsum : #E = ∑ i ∈ I, #(F i) := card_eq_sum_card_fiberwise (fun e he => hI e he)
  have hFle : ∀ i, #(F i) ≤ h * g i + h := by
    intro i
    have := Nat.lt_mul_div_succ (#(F i)) hh
    have : #(F i) < h * g i + h := by simpa [g, mul_add] using this
    omega
  have hgroups : M ≤ ∑ i ∈ I, g i := by
    have h1 : #E ≤ h * (∑ i ∈ I, g i) + h * #I := by
      rw [hsum]
      calc ∑ i ∈ I, #(F i) ≤ ∑ i ∈ I, (h * g i + h) := sum_le_sum (fun i _ => hFle i)
        _ = h * ∑ i ∈ I, g i + h * #I := by
          rw [sum_add_distrib, mul_sum, sum_const, smul_eq_mul, mul_comm (#I)]
    have h2 : M * h ≤ (∑ i ∈ I, g i) * h := by nlinarith
    exact Nat.le_of_mul_le_mul_right h2 hh
  let Γ : Finset (Σ _ : ι, ℕ) := I.sigma (fun i => range (g i))
  have hΓ : M ≤ #Γ := by
    simp only [Γ, card_sigma, card_range]
    exact hgroups
  let φ : Fin M → Γ := fun x => Γ.equivFin.symm (Fin.castLE hΓ x)
  have φinj : Function.Injective φ := by
    intro x y hxy
    exact Fin.castLE_injective hΓ (Γ.equivFin.symm.injective hxy)
  have hEne : E.Nonempty := by
    rw [← card_pos]
    have : 1 ≤ (M + #I) * h := Nat.mul_pos (by omega) hh
    omega
  obtain ⟨e₀, -⟩ := hEne
  let enum : ι → ℕ → Fin R × Fin R := fun i n =>
    if hn : n < #(F i) then ((F i).equivFin.symm ⟨n, hn⟩ : Fin R × Fin R) else e₀
  have enum_mem : ∀ i n, n < #(F i) → enum i n ∈ F i := by
    intro i n hn
    simp only [enum, dif_pos hn]
    exact ((F i).equivFin.symm ⟨n, hn⟩).2
  have enum_inj : ∀ i n n', n < #(F i) → n' < #(F i) → enum i n = enum i n' → n = n' := by
    intro i n n' hn hn' heq
    simp only [enum, dif_pos hn, dif_pos hn'] at heq
    have := (F i).equivFin.symm.injective (Subtype.ext heq)
    exact congrArg Fin.val this
  let m : Fin M → Fin h → Fin R × Fin R := fun x k => enum (φ x).1.1 ((φ x).1.2 * h + k)
  have hbound : ∀ x (k : Fin h), (φ x).1.2 * h + k < #(F (φ x).1.1) := by
    intro x k
    have hmem := (φ x).2
    simp only [Γ, mem_sigma, mem_range] at hmem
    have hj := hmem.2
    have hk := k.2
    have h1 : ((φ x).1.2 + 1) * h ≤ g (φ x).1.1 * h := Nat.mul_le_mul_right _ hj
    have h2 : g (φ x).1.1 * h ≤ #(F (φ x).1.1) := Nat.div_mul_le_self _ _
    nlinarith
  have hmF : ∀ x k, m x k ∈ F (φ x).1.1 := fun x k => enum_mem _ _ (hbound x k)
  have hmE : ∀ x k, m x k ∈ E := fun x k => (mem_filter.mp (hmF x k)).1
  have hmκ : ∀ x k, κ (m x k) = (φ x).1.1 := fun x k => (mem_filter.mp (hmF x k)).2
  have hminj : ∀ x k k', m x k = m x k' → k = k' := by
    intro x k k' heq
    have := enum_inj _ _ _ (hbound x k) (hbound x k') heq
    exact Fin.ext (by omega)
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · intro x k k' heq
    by_contra hne
    have hne' : m x k ≠ m x k' := fun h => hne (hminj x k k' h)
    exact (hmatch _ (hmE x k) _ (hmE x k') ((hmκ x k).trans (hmκ x k').symm) hne').1 heq
  · intro x k k' heq
    by_contra hne
    have hne' : m x k ≠ m x k' := fun h => hne (hminj x k k' h)
    exact (hmatch _ (hmE x k) _ (hmE x k') ((hmκ x k).trans (hmκ x k').symm) hne').2 heq
  · intro x k x' k' heq
    have hi : (φ x).1.1 = (φ x').1.1 := by rw [← hmκ x k, ← hmκ x' k', heq]
    have heq' : enum (φ x).1.1 ((φ x).1.2 * h + k) = enum (φ x).1.1 ((φ x').1.2 * h + k') :=
      heq.trans (by simp only [m]; rw [hi])
    have hb' : (φ x').1.2 * h + k' < #(F (φ x).1.1) := by rw [hi]; exact hbound x' k'
    have hn := enum_inj _ _ _ (hbound x k) hb' heq'
    have hj : (φ x).1.2 = (φ x').1.2 := by
      have hk := k.2
      have hk' := k'.2
      have : ((φ x).1.2 * h + k) / h = ((φ x').1.2 * h + k') / h := by rw [hn]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hh, Nat.add_comm ((φ x').1.2 * h),
        Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hk, Nat.div_eq_of_lt hk'] at this
      simpa using this
    apply φinj
    apply Subtype.ext
    exact Sigma.ext hi (heq_of_eq hj)
  · intro x k k' x' k'' hkk'
    have hne' : m x k ≠ m x k' := fun h => hkk' (hminj x k k' h)
    have hnot := hind _ (hmE x k) _ (hmE x k') ((hmκ x k).trans (hmκ x k').symm) hne'
    intro heq
    exact hnot (heq ▸ hmE x' k'')

end Graded.Bank
