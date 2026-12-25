import GradedSynthesis.Bank.Combinatorics
import GradedSynthesis.Bank.Counting

/-!
# The lattice-sphere construction of induced-matching banks

Vertices are the points of one exact sphere `‖x‖² = r` in the cube `{-q, …, q}^d`; `x` is joined
to `y` when `|x · y| ≤ T`. Edges are classified by the centre `x + y` and by a proper colour of
the left endpoint for the conflict relation `‖x - x'‖² ≤ 4T`; every class is an induced matching
(`cross_dot`). Choosing an `R`-subset of the sphere with few bad pairs and cutting the classes into
groups of `h` edges gives the bank (`bank_of_params`), under explicit numerical hypotheses.
-/

namespace Graded.Bank

open Finset

/-- Key identity on the sphere: for two edges with the same centre whose left endpoints are far
apart, the cross pair has a large dot product. -/
theorem cross_dot {d : ℕ} {T : ℤ} {x y x' y' : Fin d → ℤ} (hxx' : sqn x = sqn x')
    (hxy : |dot x y| ≤ T) (hs : x + y = x' + y') (hfar : 4 * T < sqn (x - x')) :
    T < dot x y' := by
  have hy' : ∀ i, y' i = x i + y i - x' i := by
    intro i
    have := congrFun hs i
    simp only [Pi.add_apply] at this
    linarith
  have key : 2 * dot x y' = sqn (x - x') + 2 * dot x y + (sqn x - sqn x') := by
    unfold dot sqn
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    rw [hy' i]
    ring
  have h2 := (abs_le.mp hxy).1
  rw [hxx', sub_self, add_zero] at key
  linarith

theorem bank_of_params (q d : ℕ) (T : ℤ) (R M h : ℕ) (hh : 0 < h) (hM : 0 < M) (hR : 2 ≤ R)
    (H1 : ((d * q ^ 2 + 1 : ℕ) : ℝ) * R ≤ ((2 * q + 1 : ℕ) : ℝ) ^ d)
    (H2 : ((M : ℝ) + ((4 * q + 1 : ℕ) : ℝ) ^ d *
            ((#((cube (2 * q) d).filter (fun w => sqn w ≤ 4 * T)) : ℝ) + 1)) * h + R +
          2 * (#((cube q d ×ˢ cube q d).filter (fun p => T < |dot p.1 p.2|)) : ℝ) *
            ((d * q ^ 2 + 1 : ℕ) : ℝ) ^ 2 * (R : ℝ) ^ 2 / ((2 * q + 1 : ℕ) : ℝ) ^ (2 * d)
          ≤ (R : ℝ) ^ 2) :
    ∃ m : Fin M → Fin h → Fin R × Fin R,
      (∀ x, Function.Injective fun k => (m x k).1) ∧
      (∀ x, Function.Injective fun k => (m x k).2) ∧
      (∀ x k x' k', m x k = m x' k' → x = x') ∧
      (∀ x k k' x' k'', k ≠ k' → m x' k'' ≠ ((m x k).1, (m x k').2)) := by
  classical
  obtain ⟨r, hr⟩ := exists_sphere q d
  set V := (cube q d).filter (fun x => sqn x = r) with hVdef
  set Ball := (cube (2 * q) d).filter (fun w => sqn w ≤ 4 * T) with hBall
  set Bad := (cube q d ×ˢ cube q d).filter (fun p => T < |dot p.1 p.2|) with hBad
  set n : ℕ := 2 * q + 1 with hn
  set D : ℕ := d * q ^ 2 + 1 with hD
  have hnpos : 0 < n := by omega
  have hDpos : 0 < D := by omega
  -- the sphere has at least `R` points
  have hvR : R ≤ #V := by
    have h1 : (D : ℝ) * R ≤ (D : ℝ) * #V := by
      calc (D : ℝ) * R ≤ (n : ℝ) ^ d := H1
        _ ≤ (D : ℝ) * #V := by exact_mod_cast hr
    have := le_of_mul_le_mul_left h1 (by exact_mod_cast hDpos)
    exact_mod_cast this
  -- choose `S`
  obtain ⟨S, hSV, hSR, hSbad⟩ := exists_subset_odBad (fun x y => T < |dot x y|) R V hvR
  set a := #(odBad (fun x y => T < |dot x y|) S) with ha
  have hodV : #(odBad (fun x y => T < |dot x y|) V) ≤ #Bad := by
    apply card_le_card
    intro p hp
    simp only [odBad, mem_filter, mem_product] at hp
    rw [hBad, mem_filter, mem_product]
    exact ⟨⟨(mem_filter.mp hp.1.1).1, (mem_filter.mp hp.1.2).1⟩, hp.2.2⟩
  have hv2 : 2 ≤ #V := le_trans hR hvR
  have haN : a * (#V * #V) ≤ 2 * #Bad * (R * R) := by
    have h1 : #V ≤ 2 * (#V - 1) := by omega
    have h2 : R * (R - 1) ≤ R * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    calc a * (#V * #V) ≤ a * (#V * (2 * (#V - 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = 2 * (a * (#V * (#V - 1))) := by ring
      _ ≤ 2 * (#(odBad (fun x y => T < |dot x y|) V) * (R * (R - 1))) :=
          Nat.mul_le_mul_left _ hSbad
      _ ≤ 2 * (#Bad * (R * R)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hodV h2)
      _ = 2 * #Bad * (R * R) := by ring
  have haR : (a : ℝ) ≤ 2 * (#Bad : ℝ) * (D : ℝ) ^ 2 * (R : ℝ) ^ 2 / (n : ℝ) ^ (2 * d) := by
    have hnd : (0 : ℝ) < (n : ℝ) ^ (2 * d) := by positivity
    rw [le_div_iff₀ hnd]
    have h1 : ((n : ℝ) ^ d) ≤ (D : ℝ) * #V := by exact_mod_cast hr
    have h2 : (n : ℝ) ^ (2 * d) ≤ ((D : ℝ) * #V) ^ 2 := by
      rw [pow_mul']
      exact pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (a : ℝ) * ((#V : ℝ) * #V) ≤ 2 * #Bad * ((R : ℝ) * R) := by exact_mod_cast haN
    calc (a : ℝ) * (n : ℝ) ^ (2 * d) ≤ (a : ℝ) * ((D : ℝ) * #V) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (D : ℝ) ^ 2 * ((a : ℝ) * ((#V : ℝ) * #V)) := by ring
      _ ≤ (D : ℝ) ^ 2 * (2 * #Bad * ((R : ℝ) * R)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * (#Bad : ℝ) * (D : ℝ) ^ 2 * (R : ℝ) ^ 2 := by ring
  -- enumerate `S`
  let eS : S ≃ Fin R := S.equivFinOfCardEq hSR
  let φ : Fin R → (Fin d → ℤ) := fun a => ((eS.symm a : S) : Fin d → ℤ)
  have hφS : ∀ a, φ a ∈ S := fun a => (eS.symm a).2
  have hφinj : Function.Injective φ := fun a b hab => eS.symm.injective (Subtype.ext hab)
  have hφV : ∀ a, φ a ∈ V := fun a => hSV (hφS a)
  have hφcube : ∀ a, φ a ∈ cube q d := fun a => (mem_filter.mp (hφV a)).1
  have hφsph : ∀ a, sqn (φ a) = r := fun a => (mem_filter.mp (hφV a)).2
  -- colour `S`
  have hdeg : ∀ x ∈ S, #(S.filter (fun y => sqn (x - y) ≤ 4 * T)) ≤ #Ball := by
    intro x hx
    apply card_le_card_of_injOn (fun y => x - y)
    · intro y hy
      rw [mem_coe, mem_filter] at hy
      rw [mem_coe, hBall, mem_filter]
      refine ⟨?_, hy.2⟩
      rw [mem_cube]
      intro i
      have hxi := mem_cube.mp (mem_filter.mp (hSV hx)).1 i
      have hyi := mem_cube.mp (mem_filter.mp (hSV hy.1)).1 i
      rw [mem_box] at hxi hyi ⊢
      simp only [Pi.sub_apply]
      push_cast
      constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
    · intro y₁ _ y₂ _ h
      simpa using h
  obtain ⟨col, hcol⟩ := exists_coloring (fun x y => sqn (x - y) ≤ 4 * T)
    (fun x y h => by show sqn (y - x) ≤ 4 * T; rw [sqn_sub_comm]; exact h) #Ball S hdeg
  -- edges and classes
  let E : Finset (Fin R × Fin R) := univ.filter (fun p => |dot (φ p.1) (φ p.2)| ≤ T)
  let κ : Fin R × Fin R → (Fin d → ℤ) × Fin (#Ball + 1) := fun p => (φ p.1 + φ p.2, col (φ p.1))
  let I : Finset ((Fin d → ℤ) × Fin (#Ball + 1)) := cube (2 * q) d ×ˢ univ
  have hI : ∀ e ∈ E, κ e ∈ I := by
    intro e _
    simp only [κ, I, mem_product, mem_univ, and_true]
    rw [mem_cube]
    intro i
    have h1 := mem_cube.mp (hφcube e.1) i
    have h2 := mem_cube.mp (hφcube e.2) i
    rw [mem_box] at h1 h2 ⊢
    simp only [Pi.add_apply]
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hmatch : ∀ e ∈ E, ∀ e' ∈ E, κ e = κ e' → e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2 := by
    rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ hκ hne
    simp only [κ, Prod.mk.injEq] at hκ
    obtain ⟨hs, _⟩ := hκ
    constructor
    · intro haa'
      simp only at haa'
      apply hne
      rw [haa'] at hs ⊢
      have : φ b = φ b' := add_left_cancel hs
      rw [hφinj this]
    · intro hbb'
      simp only at hbb'
      apply hne
      rw [hbb'] at hs ⊢
      have : φ a = φ a' := add_right_cancel hs
      rw [hφinj this]
  have hind : ∀ e ∈ E, ∀ e' ∈ E, κ e = κ e' → e ≠ e' → (e.1, e'.2) ∉ E := by
    rintro ⟨a, b⟩ he ⟨a', b'⟩ he' hκ hne
    have haa' := (hmatch _ he _ he' hκ hne).1
    simp only [κ, Prod.mk.injEq] at hκ
    obtain ⟨hs, hc⟩ := hκ
    simp only at haa' ⊢
    have hfar : 4 * T < sqn (φ a - φ a') := by
      by_contra hle
      push Not at hle
      exact hcol (φ a) (hφS a) (φ a') (hφS a') (fun h => haa' (hφinj h)) hle hc
    have hedge : |dot (φ a) (φ b)| ≤ T := (mem_filter.mp he).2
    have hT := cross_dot ((hφsph a).trans (hφsph a').symm) hedge hs hfar
    intro hmem
    have h5 : |dot (φ a) (φ b')| ≤ T := (mem_filter.mp hmem).2
    have := (abs_le.mp h5).2
    linarith
  -- counting the edges
  have hEbad : #(univ.filter (fun p : Fin R × Fin R => ¬ |dot (φ p.1) (φ p.2)| ≤ T)) ≤ R + a := by
    have hsub : univ.filter (fun p : Fin R × Fin R => ¬ |dot (φ p.1) (φ p.2)| ≤ T) ⊆
        univ.filter (fun p : Fin R × Fin R => p.1 = p.2) ∪
        univ.filter (fun p : Fin R × Fin R => p.1 ≠ p.2 ∧ T < |dot (φ p.1) (φ p.2)|) := by
      intro p hp
      rw [mem_filter] at hp
      rw [mem_union, mem_filter, mem_filter]
      by_cases hpp : p.1 = p.2
      · left; exact ⟨mem_univ _, hpp⟩
      · right; exact ⟨mem_univ _, hpp, lt_of_not_ge hp.2⟩
    have h1 : #(univ.filter (fun p : Fin R × Fin R => p.1 = p.2)) ≤ R := by
      calc #(univ.filter (fun p : Fin R × Fin R => p.1 = p.2))
          ≤ #(univ : Finset (Fin R)) := by
            apply card_le_card_of_injOn (fun p => p.1) (fun _ _ => mem_coe.mpr (mem_univ _))
            intro p hp p' hp' hpp'
            rw [mem_coe, mem_filter] at hp hp'
            simp only at hpp'
            exact Prod.ext hpp' (by rw [← hp.2, ← hp'.2, hpp'])
        _ = R := by simp
    have h2 : #(univ.filter (fun p : Fin R × Fin R => p.1 ≠ p.2 ∧ T < |dot (φ p.1) (φ p.2)|))
        ≤ a := by
      apply card_le_card_of_injOn (fun p => (φ p.1, φ p.2))
      · intro p hp
        rw [mem_coe, mem_filter] at hp
        rw [mem_coe]
        simp only [odBad, mem_filter, mem_product]
        exact ⟨⟨hφS p.1, hφS p.2⟩, fun h => hp.2.1 (hφinj h), hp.2.2⟩
      · intro p _ p' _ hpp'
        simp only [Prod.mk.injEq] at hpp'
        exact Prod.ext (hφinj hpp'.1) (hφinj hpp'.2)
    calc #(univ.filter (fun p : Fin R × Fin R => ¬ |dot (φ p.1) (φ p.2)| ≤ T))
        ≤ #(univ.filter (fun p : Fin R × Fin R => p.1 = p.2) ∪
            univ.filter (fun p : Fin R × Fin R => p.1 ≠ p.2 ∧ T < |dot (φ p.1) (φ p.2)|)) :=
          card_le_card hsub
      _ ≤ #(univ.filter (fun p : Fin R × Fin R => p.1 = p.2)) +
            #(univ.filter (fun p : Fin R × Fin R => p.1 ≠ p.2 ∧ T < |dot (φ p.1) (φ p.2)|)) :=
          card_union_le _ _
      _ ≤ R + a := Nat.add_le_add h1 h2
  have hEcard : #E + #(univ.filter (fun p : Fin R × Fin R => ¬ |dot (φ p.1) (φ p.2)| ≤ T)) =
      R * R := by
    rw [card_filter_add_card_filter_not]
    simp
  have hIcard : #I = (4 * q + 1) ^ d * (#Ball + 1) := by
    simp only [I, card_product, card_univ, Fintype.card_fin, card_cube]
    ring_nf
  have hcard : (M + #I) * h ≤ #E := by
    have hreal : (((M + #I) * h : ℕ) : ℝ) ≤ (#E : ℝ) := by
      have hE : (R : ℝ) ^ 2 - R - a ≤ (#E : ℝ) := by
        have e1 : (#E : ℝ) +
            #(univ.filter (fun p : Fin R × Fin R => ¬ |dot (φ p.1) (φ p.2)| ≤ T)) =
            (R : ℝ) * R := by exact_mod_cast hEcard
        have e2 : (#(univ.filter (fun p : Fin R × Fin R => ¬ |dot (φ p.1) (φ p.2)| ≤ T)) : ℝ)
            ≤ R + a := by exact_mod_cast hEbad
        nlinarith
      rw [hIcard]
      push_cast
      push_cast at H2
      linarith
    exact_mod_cast hreal
  obtain ⟨m, h1, h2, h3, h4⟩ := exists_groups E κ I hI hmatch hind hh hM hcard
  exact ⟨m, h1, h2, h3, h4⟩

end Graded.Bank
