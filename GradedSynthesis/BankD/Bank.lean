import GradedSynthesis.BankD.Groups

/-!
# The deterministic bank of Lemma 6.2

**`bankD q d T R M h`** is the lattice-sphere construction of `bank_of_params` with every choice
made by an explicit scan:

1. the cube `{-q, …, q}^d` is listed (`cubeL`), the sphere radius `sphereR q d` is the first
   radius carrying the most cube points, and its points are listed in cube order (`sphL`);
2. `R` of them are chosen by the deletion scan `greedy` (`ptsL`); point `a` is entry `a` of that
   list (`phiD`), and the points are coloured greedily for the conflict `sqn (x − y) ≤ 4T`
   (`colD`);
3. the edges `|x · y| ≤ T` are grouped by (centre, colour of the left endpoint), every class is
   grouped by a second greedy colouring of its edges for the conflict "same left bin or same right
   bin", and every refined class is cut into consecutive groups of `h` edges (`groupsD`);
4. the first `M` groups are returned if there are at least `M` (`none` otherwise, or if the
   sphere has fewer than `R` points).

**`bankD_some_spec`**: a returned bank is a bank (`IsBank`) whose groups have their tiles in
distinct bins (`BinsDistinct`); no numerical hypothesis is needed. **`bankD_spec`**: under `H1`
and `H2` (and `0 < h`) a bank is returned. The counting follows `bank_of_params`, in integers:
the chosen points have few bad pairs (`ptsL_bad`), the classes number at most
`(4q + 1)^d (ballN + 1)` (`colD_le`), each splits into at most `2 binSz R − 1` refined classes,
and every refined class loses fewer than `h` edges when cut.
-/

namespace Graded

namespace BankD

open Finset Bank

/-- **Point `a` of the bank**: entry `a` of `ptsL q d T R` (`0` if there is none). -/
def phiD (q d : ℕ) (T : ℤ) (R : ℕ) (a : Fin R) : Fin d → ℤ := (ptsL q d T R).getD a.1 0

/-- **The colour of a point**: its greedy colour for the conflict `ballConf T` in
`ptsL q d T R`. -/
def colD (q d : ℕ) (T : ℤ) (R : ℕ) : (Fin d → ℤ) → ℕ := greedyColour (ballConf T) (ptsL q d T R)

/-- **The groups of the deterministic bank.** -/
def groupsD (q d : ℕ) (T : ℤ) (R h : ℕ) : List (Fin h → Fin R × Fin R) :=
  groupsL h (phiD q d T R) (colD q d T R) T

/-- **The deterministic bank** (Lemma 6.2): the first `M` groups of `groupsD`, if the sphere has
at least `R` points and there are at least `M` groups; `none` otherwise. The points are computed
once (`P`), and so is their colouring (`A`). -/
def bankD (q d : ℕ) (T : ℤ) (R M h : ℕ) : Option (Fin M → Fin h → Fin R × Fin R) :=
  let P := ptsL q d T R
  if P.length = R then
    let A := gcolL (ballConf T) P
    let G := groupsL h (fun a : Fin R => P.getD a.1 0) (colOf A) T
    if hM : M ≤ G.length then some (bankOfL G hM) else none
  else none

theorem bankD_eq (q d : ℕ) (T : ℤ) (R M h : ℕ) :
    bankD q d T R M h =
      if (ptsL q d T R).length = R then
        if hM : M ≤ (groupsD q d T R h).length then some (bankOfL (groupsD q d T R h) hM)
        else none
      else none := rfl

variable {q d : ℕ} {T : ℤ} {R : ℕ}

theorem phiD_eq (hP : (ptsL q d T R).length = R) (a : Fin R) :
    phiD q d T R a = (ptsL q d T R)[a.1]'(lt_of_lt_of_eq a.2 hP.symm) :=
  (List.getElem_eq_getD 0).symm

theorem phiD_mem (hP : (ptsL q d T R).length = R) (a : Fin R) :
    phiD q d T R a ∈ ptsL q d T R := by
  rw [phiD_eq hP]
  exact List.getElem_mem _

theorem phiD_injective (hP : (ptsL q d T R).length = R) : Function.Injective (phiD q d T R) := by
  intro a b hab
  rw [phiD_eq hP, phiD_eq hP, (nodup_ptsL q d T R).getElem_inj_iff] at hab
  exact Fin.ext hab

/-- **The colours of the points are at most `ballN q d T`.** -/
theorem colD_le (x : Fin d → ℤ) : colD q d T R x ≤ ballN q d T :=
  greedyColour_le (ballConf T) (ballN q d T) (nodup_ptsL q d T R)
    (fun _ hx => ball_deg (nodup_ptsL q d T R) (fun _ hy => (mem_ptsL hy).1) (mem_ptsL hx).1) x

/-- **The points and their colouring satisfy `Pts`** once the sphere has `R` points. -/
theorem pts_D (hP : (ptsL q d T R).length = R) : Pts (phiD q d T R) (colD q d T R) T where
  inj := phiD_injective hP
  sph a b := by rw [(mem_ptsL (phiD_mem hP a)).2, (mem_ptsL (phiD_mem hP b)).2]
  proper a b hab hle := greedyColour_proper (ballConf T) (ballConf_symm T) (nodup_ptsL q d T R)
    _ (phiD_mem hP a) _ (phiD_mem hP b) (fun h => hab (phiD_injective hP h))
    (by simpa [ballConf] using hle)

/-- **A returned bank is a bank whose groups have their tiles in distinct bins** (no numerical
hypothesis). -/
theorem bankD_some_spec {M h : ℕ} {m : Fin M → Fin h → Fin R × Fin R}
    (hm : bankD q d T R M h = some m) : IsBank m ∧ BinsDistinct m := by
  rw [bankD_eq] at hm
  split_ifs at hm with hP hM
  cases hm
  exact bankOfL_spec hM (fun g hg => good_groupsL (pts_D hP) hg) (pairwise_groupsL h)

/-- **The bad pairs of the chosen points**: `a (2q + 1)^{2d} ≤ 2 bad (d q² + 1)² R²` for the number
`a` of ordered pairs of distinct chosen points with `T < |x · y|`. -/
theorem ptsL_bad_le (hRl : R ≤ (sphL q d).length) :
    #(odBad (fun x y : Fin d → ℤ => T < |dot x y|) (ptsL q d T R).toFinset) *
        ((2 * q + 1) ^ d) ^ 2 ≤ 2 * badN q d T * (d * q ^ 2 + 1) ^ 2 * R ^ 2 := by
  set a := #(odBad (fun x y : Fin d → ℤ => T < |dot x y|) (ptsL q d T R).toFinset) with ha
  set V := (cube q d).filter fun x => sqn x = sphereR q d with hV
  have hsph : (2 * q + 1) ^ d ≤ (d * q ^ 2 + 1) * #V := sphereR_spec q d
  have hgr := ptsL_bad (T := T) hRl
  rw [toFinset_sphL] at hgr
  have hodV : #(odBad (fun x y : Fin d → ℤ => T < |dot x y|) V) ≤ badN q d T := by
    unfold badN
    apply card_le_card
    intro p hp
    simp only [odBad, mem_filter, mem_product] at hp
    rw [mem_filter, mem_product]
    exact ⟨⟨(mem_filter.mp hp.1.1).1, (mem_filter.mp hp.1.2).1⟩, hp.2.2⟩
  have haN : a * (#V * #V) ≤ 2 * badN q d T * (R * R) := by
    rcases Nat.lt_or_ge R 2 with hR1 | hR2
    · have ha0 : a = 0 := by
        rw [ha, card_eq_zero]
        apply eq_empty_of_forall_notMem
        intro p hp
        simp only [odBad, mem_filter, mem_product] at hp
        have h1 : 1 < #(ptsL q d T R).toFinset := one_lt_card.mpr ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2.1⟩
        have h2 := List.toFinset_card_le (ptsL q d T R)
        rw [length_ptsL hRl] at h2
        omega
      rw [ha0]
      simp
    · have hv2 : 2 ≤ #V := by
        rw [← length_sphL]
        omega
      have h1 : #V ≤ 2 * (#V - 1) := by omega
      have h2 : R * (R - 1) ≤ R * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      calc a * (#V * #V) ≤ a * (#V * (2 * (#V - 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
        _ = 2 * (a * (#V * (#V - 1))) := by ring
        _ ≤ 2 * (#(odBad (fun x y : Fin d → ℤ => T < |dot x y|) V) * (R * (R - 1))) :=
            Nat.mul_le_mul_left _ hgr
        _ ≤ 2 * (badN q d T * (R * R)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hodV h2)
        _ = 2 * badN q d T * (R * R) := by ring
  calc a * ((2 * q + 1) ^ d) ^ 2 ≤ a * ((d * q ^ 2 + 1) * #V) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsph 2)
    _ = (d * q ^ 2 + 1) ^ 2 * (a * (#V * #V)) := by ring
    _ ≤ (d * q ^ 2 + 1) ^ 2 * (2 * badN q d T * (R * R)) := Nat.mul_le_mul_left _ haN
    _ = 2 * badN q d T * (d * q ^ 2 + 1) ^ 2 * R ^ 2 := by ring

/-- **The non-edges**: at most `R` diagonal pairs and the bad pairs of the chosen points. -/
theorem nonedges_le (hP : (ptsL q d T R).length = R) :
    #(univ.filter fun p : Fin R × Fin R => ¬ |dot (phiD q d T R p.1) (phiD q d T R p.2)| ≤ T) ≤
      R + #(odBad (fun x y : Fin d → ℤ => T < |dot x y|) (ptsL q d T R).toFinset) := by
  set φ := phiD q d T R with hφ
  have hφS : ∀ a, φ a ∈ (ptsL q d T R).toFinset := fun a => List.mem_toFinset.2 (phiD_mem hP a)
  have hφinj := phiD_injective hP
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
  have h2 : #(univ.filter (fun p : Fin R × Fin R => p.1 ≠ p.2 ∧ T < |dot (φ p.1) (φ p.2)|)) ≤
      #(odBad (fun x y : Fin d → ℤ => T < |dot x y|) (ptsL q d T R).toFinset) := by
    apply card_le_card_of_injOn (fun p => (φ p.1, φ p.2))
    · intro p hp
      rw [mem_coe, mem_filter] at hp
      rw [mem_coe]
      simp only [odBad, mem_filter, mem_product]
      exact ⟨⟨hφS p.1, hφS p.2⟩, fun h => hp.2.1 (hφinj h), hp.2.2⟩
    · intro p _ p' _ hpp'
      simp only [Prod.mk.injEq] at hpp'
      exact Prod.ext (hφinj hpp'.1) (hφinj hpp'.2)
  exact le_trans (card_le_card hsub) (le_trans (card_union_le _ _) (Nat.add_le_add h1 h2))

/-- **The deterministic bank exists under `H1` and `H2`**: `bankD` returns a bank whose groups
have their tiles in distinct bins. -/
theorem bankD_spec {M h : ℕ} (hH1 : H1 q d R) (hH2 : H2 q d T R M h) (hh : 0 < h) :
    ∃ m, bankD q d T R M h = some m ∧ IsBank m ∧ BinsDistinct m := by
  unfold H1 at hH1
  unfold H2 at hH2
  -- the sphere has at least `R` points
  have hsph := sphereR_spec q d
  have hRl : R ≤ (sphL q d).length := by
    rw [length_sphL]
    exact Nat.le_of_mul_le_mul_left (le_trans hH1 hsph) (Nat.succ_pos _)
  have hP : (ptsL q d T R).length = R := length_ptsL hRl
  have hp := pts_D hP
  set a := #(odBad (fun x y : Fin d → ℤ => T < |dot x y|) (ptsL q d T R).toFinset) with ha
  have hbad := ptsL_bad_le (T := T) hRl
  rw [← ha] at hbad
  -- the edges
  set E := edgesL (phiD q d T R) T with hE
  have hEcard : E.length +
      #(univ.filter fun p : Fin R × Fin R => ¬ |dot (phiD q d T R p.1) (phiD q d T R p.2)| ≤ T) =
      R * R := by
    rw [hE, length_edgesL, card_filter_add_card_filter_not]
    simp
  have hnon := nonedges_le hP
  rw [← ha] at hnon
  -- the classes and the refined classes
  set I' := (4 * q + 1) ^ d * (ballN q d T + 1) * (2 * binSz R - 1) with hI'
  have hcl : (classesL (phiD q d T R) (colD q d T R) T).length ≤
      (4 * q + 1) ^ d * (ballN q d T + 1) := by
    refine le_trans (length_classesL_le (cube (2 * q) d ×ˢ Finset.range (ballN q d T + 1)) ?_)
      (le_of_eq ?_)
    · intro e _
      simp only [keyE, mem_product, Finset.mem_range]
      refine ⟨?_, Nat.lt_succ_of_le (colD_le _)⟩
      rw [mem_cube]
      intro i
      have h1 := mem_cube.mp (mem_ptsL (phiD_mem hP e.1)).1 i
      have h2 := mem_cube.mp (mem_ptsL (phiD_mem hP e.2)).1 i
      rw [mem_box] at h1 h2 ⊢
      simp only [Pi.add_apply]
      push_cast
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [card_product, card_cube, Finset.card_range]
      ring_nf
  have href : (refinedL (phiD q d T R) (colD q d T R) T).length ≤ I' :=
    le_trans (length_refinedL_le hp) (Nat.mul_le_mul_right _ hcl)
  have hEG := edges_le_groups (φ := phiD q d T R) (col := colD q d T R) (T := T) hh
  rw [← hE] at hEG
  -- the count of `H2`
  have hN2 : (2 * q + 1) ^ (2 * d) = ((2 * q + 1) ^ d) ^ 2 := pow_mul' _ _ _
  rw [hN2] at hH2
  have hNpos : 0 < ((2 * q + 1) ^ d) ^ 2 := by positivity
  have hcount : (M + I') * h + R + a ≤ R * R := by
    have h1 : ((M + I') * h + R + a) * ((2 * q + 1) ^ d) ^ 2 ≤ R * R * ((2 * q + 1) ^ d) ^ 2 := by
      calc ((M + I') * h + R + a) * ((2 * q + 1) ^ d) ^ 2
          = ((M + I') * h + R) * ((2 * q + 1) ^ d) ^ 2 + a * ((2 * q + 1) ^ d) ^ 2 := by ring
        _ ≤ ((M + I') * h + R) * ((2 * q + 1) ^ d) ^ 2 +
              2 * badN q d T * (d * q ^ 2 + 1) ^ 2 * R ^ 2 := Nat.add_le_add_left hbad _
        _ ≤ R ^ 2 * ((2 * q + 1) ^ d) ^ 2 := hH2
        _ = R * R * ((2 * q + 1) ^ d) ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right h1 hNpos
  have hMh : (M + I') * h ≤ E.length := by omega
  have hMG : M ≤ (groupsD q d T R h).length := by
    have h1 : M * h + I' * h ≤ (groupsD q d T R h).length * h + I' * h := by
      calc M * h + I' * h = (M + I') * h := by ring
        _ ≤ E.length := hMh
        _ ≤ (groupsD q d T R h).length * h +
              (refinedL (phiD q d T R) (colD q d T R) T).length * h := hEG
        _ ≤ (groupsD q d T R h).length * h + I' * h :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ href) _
    exact Nat.le_of_mul_le_mul_right (by omega) hh
  refine ⟨bankOfL (groupsD q d T R h) hMG, ?_, ?_⟩
  · rw [bankD_eq, if_pos hP, dif_pos hMG]
  · exact bankD_some_spec (by rw [bankD_eq, if_pos hP, dif_pos hMG])

end BankD

end Graded
