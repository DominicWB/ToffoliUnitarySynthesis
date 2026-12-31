import GradedSynthesis.BankD.ListTools
import GradedSynthesis.BankD.Hyp
import GradedSynthesis.Bank.Scan

/-!
# The sphere and the points of the deterministic bank construction

The first steps of the deterministic version of the lattice-sphere construction of Lemma 6.2,
as explicit computations:

* `cubeL q d`: the cube `{-q, …, q}^d` as a duplicate-free list (`nodup_cubeL`,
  `toFinset_cubeL`, `length_cubeL`);
* `sphereR q d`: the first radius `r ∈ {0, …, d q²}` maximising the number of cube points with
  `sqn x = r`, by a scan; **`sphereR_spec`**: it satisfies the bound of `exists_sphere`,
  `(2q + 1)^d ≤ (d q² + 1) · #sphere`;
* `sphL q d`: the points of that sphere, in the order of `cubeL`;
* `ptsL q d T R`: the `R` points chosen by the deletion scan `greedy` (`length_ptsL`,
  `ptsL_bad`: the bound of `exists_subset_odBad`);
* `ballConf T`: the conflict `sqn (x − y) ≤ 4T` of the colouring of the points; `ball_deg`:
  a point of the cube is in conflict with at most `ballN q d T` other points of the cube.
-/

namespace Graded

namespace BankD

open Finset Bank

/-! ### Enumerating the cube -/

/-- The box `{-q, …, q}` as the list `-q, -q + 1, …, q`. -/
def boxL (q : ℕ) : List ℤ := (List.range (2 * q + 1)).map fun i : ℕ => (i : ℤ) - q

theorem mem_boxL {q : ℕ} {a : ℤ} : a ∈ boxL q ↔ a ∈ box q := by
  rw [mem_box, boxL, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    exact ⟨(a + q).toNat, List.mem_range.2 (by omega), by omega⟩

theorem nodup_boxL (q : ℕ) : (boxL q).Nodup :=
  List.nodup_range.map fun i j hij => by simpa using hij

/-- **The cube `{-q, …, q}^d` as a list**: `cubeL q (d + 1)` lists the vectors `Fin.cons a x` for
`a` in `boxL q` and `x` in `cubeL q d` (computed once). -/
def cubeL (q : ℕ) : (d : ℕ) → List (Fin d → ℤ)
  | 0 => [fun i => Fin.elim0 i]
  | d + 1 =>
    let c := cubeL q d
    (boxL q).flatMap fun a => c.map (Fin.cons a)

theorem mem_cubeL {q : ℕ} : ∀ {d : ℕ} {x : Fin d → ℤ}, x ∈ cubeL q d ↔ x ∈ cube q d
  | 0, x => by
    simp only [cubeL, List.mem_singleton, mem_cube]
    constructor
    · intro _ i
      exact i.elim0
    · intro _
      funext i
      exact i.elim0
  | d + 1, x => by
    rw [mem_cube, Fin.forall_fin_succ]
    simp only [cubeL, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, y, hy, rfl⟩
      refine ⟨by simpa using mem_boxL.1 ha, fun i => ?_⟩
      simpa using (mem_cube.1 (mem_cubeL.1 hy)) i
    · rintro ⟨h0, hs⟩
      exact ⟨x 0, mem_boxL.2 h0, Fin.tail x, mem_cubeL.2 (mem_cube.2 hs), Fin.cons_self_tail x⟩

theorem nodup_cubeL (q : ℕ) : ∀ d, (cubeL q d).Nodup
  | 0 => List.nodup_singleton _
  | d + 1 => by
    simp only [cubeL]
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (nodup_cubeL q d).map
      (Fin.cons_right_injective (α := fun _ => ℤ) a), ?_⟩
    refine List.Pairwise.imp ?_ (nodup_boxL q)
    intro a b hab
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro x hx hx'
    rw [List.mem_map] at hx hx'
    obtain ⟨y, _, rfl⟩ := hx
    obtain ⟨z, _, hz⟩ := hx'
    exact hab (Fin.cons_injective2 hz).1.symm

theorem toFinset_cubeL (q d : ℕ) : (cubeL q d).toFinset = cube q d := by
  ext x
  rw [List.mem_toFinset, mem_cubeL]

theorem length_cubeL (q d : ℕ) : (cubeL q d).length = (2 * q + 1) ^ d := by
  rw [← List.toFinset_card_of_nodup (nodup_cubeL q d), toFinset_cubeL, card_cube]

/-! ### The radius -/

/-- The number of listed vectors `x` with `sqn x = r`. -/
def sphCnt {d : ℕ} (c : List (Fin d → ℤ)) (r : ℤ) : ℕ :=
  (c.filter fun x => decide (sqn x = r)).length

theorem sphCnt_cubeL (q d : ℕ) (r : ℤ) :
    sphCnt (cubeL q d) r = #((cube q d).filter fun x => sqn x = r) := by
  rw [sphCnt, ← List.toFinset_card_of_nodup ((nodup_cubeL q d).filter _), List.toFinset_filter,
    toFinset_cubeL]
  simp

/-- **The radius of the bank sphere**: the first `r ∈ {0, …, d q²}` maximising the number of cube
points with `sqn x = r`, found by a scan of the radii (the cube is listed once). -/
def sphereR (q d : ℕ) : ℤ :=
  let c := cubeL q d
  (((argmaxL (fun r : ℕ => sphCnt c r) (List.range (d * q ^ 2 + 1))).getD 0 : ℕ) : ℤ)

/-- **The scanned sphere carries a `1/(d q² + 1)` fraction of the cube** (the bound of
`exists_sphere`, for the explicit radius `sphereR q d`). -/
theorem sphereR_spec (q d : ℕ) :
    (2 * q + 1) ^ d ≤ (d * q ^ 2 + 1) * #((cube q d).filter fun x => sqn x = sphereR q d) := by
  obtain ⟨r, hr⟩ := exists_sphere q d
  have hpos : 0 < #((cube q d).filter fun x => sqn x = r) := by
    rcases Nat.eq_zero_or_pos (#((cube q d).filter fun x => sqn x = r)) with h0 | h0
    · rw [h0, mul_zero] at hr
      have : 0 < (2 * q + 1) ^ d := by positivity
      omega
    · exact h0
  obtain ⟨x, hx⟩ := card_pos.1 hpos
  rw [mem_filter] at hx
  have hb := sqn_mem_of_mem_cube hx.1
  rw [hx.2] at hb
  obtain ⟨b, hb', -, hmax⟩ := argmaxL_spec (fun r : ℕ => sphCnt (cubeL q d) r)
    (List.range (d * q ^ 2 + 1)) (by simp)
  have hsph : sphereR q d = (b : ℤ) := by simp [sphereR, hb']
  have hrn : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hb.1
  have hlt : r.toNat < d * q ^ 2 + 1 := by
    have h2 : r ≤ ((d * q ^ 2 : ℕ) : ℤ) := by push_cast; exact hb.2
    omega
  have hle := hmax r.toNat (List.mem_range.2 hlt)
  simp only [hrn, sphCnt_cubeL] at hle
  rw [hsph]
  exact le_trans hr (Nat.mul_le_mul_left _ hle)

/-- **The scanned radius is a radius of the cube**: `0 ≤ sphereR q d ≤ d q²`. -/
theorem sphereR_mem (q d : ℕ) : 0 ≤ sphereR q d ∧ sphereR q d ≤ d * q ^ 2 := by
  obtain ⟨b, hb', hbmem, -⟩ := argmaxL_spec (fun r : ℕ => sphCnt (cubeL q d) r)
    (List.range (d * q ^ 2 + 1)) (by simp)
  have hsph : sphereR q d = (b : ℤ) := by simp [sphereR, hb']
  rw [List.mem_range] at hbmem
  rw [hsph]
  have hb : b ≤ d * q ^ 2 := by omega
  exact ⟨Int.natCast_nonneg b, by exact_mod_cast hb⟩

/-! ### The sphere points and the chosen points -/

/-- **The sphere points**: the cube points with `sqn x = sphereR q d`, in the order of `cubeL`
(the radius is computed once). -/
def sphL (q d : ℕ) : List (Fin d → ℤ) :=
  let r := sphereR q d
  (cubeL q d).filter fun x => decide (sqn x = r)

theorem nodup_sphL (q d : ℕ) : (sphL q d).Nodup := (nodup_cubeL q d).filter _

theorem mem_sphL {q d : ℕ} {x : Fin d → ℤ} :
    x ∈ sphL q d ↔ x ∈ cube q d ∧ sqn x = sphereR q d := by
  simp [sphL, mem_cubeL]

theorem toFinset_sphL (q d : ℕ) :
    (sphL q d).toFinset = (cube q d).filter fun x => sqn x = sphereR q d := by
  ext x
  rw [List.mem_toFinset, mem_sphL, mem_filter]

theorem length_sphL (q d : ℕ) :
    (sphL q d).length = #((cube q d).filter fun x => sqn x = sphereR q d) := by
  rw [← toFinset_sphL, List.toFinset_card_of_nodup (nodup_sphL q d)]

theorem greedy_sublist {α : Type*} [DecidableEq α] (bad : α → α → Prop) [DecidableRel bad] :
    ∀ (k : ℕ) (l : List α), List.Sublist (greedy bad k l) l
  | 0, l => by simp [greedy]
  | k + 1, l => by
    simp only [greedy]
    split
    · exact List.Sublist.refl l
    · exact (greedy_sublist bad k _).trans List.erase_sublist

/-- **The points of the bank**: the sphere points left by `#sphL − R` deletions of the scan
`greedy` for the bad pairs `T < |x · y|` (the sphere points are computed once). -/
def ptsL (q d : ℕ) (T : ℤ) (R : ℕ) : List (Fin d → ℤ) :=
  let S := sphL q d
  greedy (fun x y : Fin d → ℤ => T < |dot x y|) (S.length - R) S

theorem ptsL_sublist (q d : ℕ) (T : ℤ) (R : ℕ) : List.Sublist (ptsL q d T R) (sphL q d) :=
  greedy_sublist _ _ _

theorem nodup_ptsL (q d : ℕ) (T : ℤ) (R : ℕ) : (ptsL q d T R).Nodup :=
  (nodup_sphL q d).sublist (ptsL_sublist q d T R)

theorem mem_ptsL {q d : ℕ} {T : ℤ} {R : ℕ} {x : Fin d → ℤ} (hx : x ∈ ptsL q d T R) :
    x ∈ cube q d ∧ sqn x = sphereR q d :=
  mem_sphL.1 ((ptsL_sublist q d T R).subset hx)

theorem length_ptsL {q d : ℕ} {T : ℤ} {R : ℕ} (hR : R ≤ (sphL q d).length) :
    (ptsL q d T R).length = R := by
  have hg := greedy_spec (fun x y : Fin d → ℤ => T < |dot x y|) R ((sphL q d).length - R)
    (sphL q d) (nodup_sphL q d) (by omega)
  rw [← List.toFinset_card_of_nodup (nodup_ptsL q d T R)]
  exact hg.2.1

/-- **Few bad pairs among the chosen points** (the bound of `exists_subset_odBad`). -/
theorem ptsL_bad {q d : ℕ} {T : ℤ} {R : ℕ} (hR : R ≤ (sphL q d).length) :
    #(odBad (fun x y : Fin d → ℤ => T < |dot x y|) (ptsL q d T R).toFinset) *
        (#(sphL q d).toFinset * (#(sphL q d).toFinset - 1)) ≤
      #(odBad (fun x y : Fin d → ℤ => T < |dot x y|) (sphL q d).toFinset) * (R * (R - 1)) :=
  (greedy_spec (fun x y : Fin d → ℤ => T < |dot x y|) R ((sphL q d).length - R)
    (sphL q d) (nodup_sphL q d) (by omega)).2.2

/-! ### The conflict of the colouring -/

/-- **The conflict of two points**: `sqn (x − y) ≤ 4T`. -/
def ballConf {d : ℕ} (T : ℤ) (x y : Fin d → ℤ) : Bool := decide (sqn (x - y) ≤ 4 * T)

theorem ballConf_symm {d : ℕ} (T : ℤ) (x y : Fin d → ℤ) : ballConf T x y = ballConf T y x := by
  simp only [ballConf, sqn_sub_comm x y]

/-- **The conflict degree**: a cube point is in conflict with at most `ballN q d T` other points
of a duplicate-free list of cube points. -/
theorem ball_deg {q d : ℕ} {T : ℤ} {P : List (Fin d → ℤ)} (hP : P.Nodup)
    (hc : ∀ x ∈ P, x ∈ cube q d) {x : Fin d → ℤ} (hx : x ∈ cube q d) :
    (P.filter fun y => decide (y ≠ x) && ballConf T x y).length ≤ ballN q d T := by
  rw [← List.toFinset_card_of_nodup (hP.filter _), ballN]
  apply card_le_card_of_injOn (fun y => x - y)
  · intro y hy
    rw [mem_coe, List.mem_toFinset, List.mem_filter] at hy
    rw [mem_coe, mem_filter]
    simp only [ballConf, Bool.and_eq_true, decide_eq_true_eq] at hy
    refine ⟨?_, hy.2.2⟩
    rw [mem_cube]
    intro i
    have hxi := mem_cube.mp hx i
    have hyi := mem_cube.mp (hc y hy.1) i
    rw [mem_box] at hxi hyi ⊢
    simp only [Pi.sub_apply]
    push_cast
    constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
  · intro y₁ _ y₂ _ h
    simpa using h

end BankD

end Graded
