import GradedSynthesis.BankD.Sphere
import GradedSynthesis.Bank.Construction

/-!
# Classes, refined classes and groups of the deterministic bank construction

Given points `φ : Fin R → ℤ^d` and a colouring `col` of the points, the edges, classes and groups
of the lattice-sphere construction of Lemma 6.2, as explicit computations:

* `edgesL φ T`: the ordered pairs `(a, b)` with `|φ a · φ b| ≤ T`, in lexicographic order;
* `classesL φ col T`: the edges grouped by the key `keyE` = (centre `φ a + φ b`, colour of the
  left endpoint);
* `refineL R C`: a class grouped by the greedy colour of its edges for the conflict `binConf`
  (same left bin or same right bin); `refinedL φ col T`: all refined classes, with the bin size
  computed once by the upward scan `kBScan` (`kBScan_eq`, `binSzF_eq`; the numbers it compares
  stay below `4R + 2`);
* `groupsL h φ col T`: every refined class cut into consecutive groups of `h` edges;
* `bankOfL G hM`: the first `M` groups of a list of groups, as a bank.

Under `Pts φ col T` (the points are distinct and lie on one sphere, and the colouring is proper
for the conflict `sqn (x − y) ≤ 4T`), every class is an induced matching (`class_match`, the
argument of `bank_of_params` with `cross_dot`), every refined class moreover has its edges in
distinct bins (`good_refinedL`), different groups have no common edge (`pairwise_groupsL`), and
**`bankOfL_spec`** gives a bank with distinct bins. Counting: the refined classes partition the
edges (`sum_length_refinedL`), so `#edges ≤ h · (#groups + #refined classes)`
(`edges_le_groups`), and a class splits into at most `2 binSz R − 1` refined classes
(`refineColour_le`, `length_refineL_le`, from the conflict degree `binConf_deg`).
-/

namespace Graded

namespace BankD

open Finset Bank

/-! ### Bins -/

theorem binSz_pos {R : ℕ} (hR : 0 < R) : 0 < binSz R := by
  unfold binSz
  have hB : 0 < binsOf R := by unfold binsOf; positivity
  exact Nat.div_pos (by omega) hB

/-- **A bin has at most `binSz R` positions.** -/
theorem card_bin_le (R c : ℕ) : #(univ.filter fun p : Fin R => bin R p = c) ≤ binSz R := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  have hs := binSz_pos hR
  calc #(univ.filter fun p : Fin R => bin R p = c)
      ≤ #(Finset.Ico (c * binSz R) (c * binSz R + binSz R)) := by
        apply card_le_card_of_injOn (fun p : Fin R => (p : ℕ))
        · intro p hp
          rw [mem_coe, mem_filter] at hp
          rw [mem_coe, Finset.mem_Ico]
          have h1 := Nat.div_mul_le_self p (binSz R)
          have h2 : (p : ℕ) < p / binSz R * binSz R + binSz R := Nat.lt_div_mul_add hs
          have h3 : (p : ℕ) / binSz R = c := hp.2
          rw [h3] at h1 h2
          exact ⟨h1, h2⟩
        · intro p _ p' _ h
          exact Fin.ext h
    _ = binSz R := by simp

theorem card_bin_erase_le {R : ℕ} (p₀ : Fin R) :
    #(univ.filter fun p : Fin R => p ≠ p₀ ∧ bin R p = bin R p₀) ≤ binSz R - 1 := by
  have he : (univ.filter fun p : Fin R => p ≠ p₀ ∧ bin R p = bin R p₀) =
      (univ.filter fun p : Fin R => bin R p = bin R p₀).erase p₀ := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_erase]
  rw [he, card_erase_of_mem (by simp)]
  have := card_bin_le R (bin R p₀)
  omega

/-- The upward scan for `kB R`: from `k` (with `p = 2^k`), increase `k` while
`(k + 1) 2^{k+1} ≤ R`, for at most `f` steps. -/
def kBFrom (R : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, k, _ => k
  | f + 1, k, p => if (k + 1) * (2 * p) ≤ R then kBFrom R f (k + 1) (2 * p) else k

/-- **The exponent of the number of bins by an upward scan**: the numbers it compares stay below
`4R + 2`, unlike the downward scan of `Nat.findGreatest` in `kB` (`kBScan_eq`). -/
def kBScan (R : ℕ) : ℕ := kBFrom R R 0 1

theorem kBFrom_spec (R : ℕ) : ∀ (f k : ℕ), k * 2 ^ k ≤ R → R ≤ k + f →
    k ≤ kBFrom R f k (2 ^ k) ∧ kBFrom R f k (2 ^ k) ≤ R ∧
      kBFrom R f k (2 ^ k) * 2 ^ kBFrom R f k (2 ^ k) ≤ R ∧
      ∀ j, kBFrom R f k (2 ^ k) < j → j ≤ R → ¬ j * 2 ^ j ≤ R
  | 0, k, hk, hf => by
    simp only [kBFrom]
    refine ⟨le_rfl, ?_, hk, fun j hj hjR => by omega⟩
    exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n := k) (by norm_num : 0 < 2))) hk
  | f + 1, k, hk, hf => by
    have e : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
    simp only [kBFrom]
    split_ifs with hc
    · rw [e] at hc ⊢
      obtain ⟨h1, h2, h3, h4⟩ := kBFrom_spec R f (k + 1) hc (by omega)
      exact ⟨by omega, h2, h3, h4⟩
    · refine ⟨le_rfl, ?_, hk, fun j hj hjR hP => hc ?_⟩
      · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n := k) (by norm_num : 0 < 2))) hk
      · rw [e]
        exact le_trans (Nat.mul_le_mul (show k + 1 ≤ j by omega)
          (Nat.pow_le_pow_right (by norm_num) (show k + 1 ≤ j by omega))) hP

/-- **The upward scan finds `kB R`.** -/
theorem kBScan_eq (R : ℕ) : kBScan R = kB R := by
  obtain ⟨-, h2, h3, h4⟩ := kBFrom_spec R R 0 (by simp) (by omega)
  simp only [pow_zero] at h2 h3 h4
  unfold kBScan kB
  symm
  rw [Nat.findGreatest_eq_iff]
  exact ⟨h2, fun _ => h3, fun j hj hjR => h4 j hj hjR⟩

/-- **The bin size computed with the upward scan** `kBScan`. -/
def binSzF (R : ℕ) : ℕ :=
  let B := 2 ^ kBScan R
  (R + B - 1) / B

theorem binSzF_eq (R : ℕ) : binSzF R = binSz R := by
  simp only [binSzF, binSz, binsOf, kBScan_eq]

/-- The conflict of two edges for bins of `s` positions: the same left bin or the same right
bin. -/
def binConfS {R : ℕ} (s : ℕ) (e e' : Fin R × Fin R) : Bool :=
  decide ((e.1 : ℕ) / s = (e'.1 : ℕ) / s) || decide ((e.2 : ℕ) / s = (e'.2 : ℕ) / s)

/-- The conflict of two edges of a class: the same left bin or the same right bin. -/
def binConf (R : ℕ) (e e' : Fin R × Fin R) : Bool := binConfS (binSz R) e e'

theorem binConf_eq (R : ℕ) (e e' : Fin R × Fin R) :
    binConf R e e' = (decide (bin R e.1 = bin R e'.1) || decide (bin R e.2 = bin R e'.2)) := rfl

theorem binConf_symm (R : ℕ) (e e' : Fin R × Fin R) : binConf R e e' = binConf R e' e := by
  simp only [binConf_eq, eq_comm]

theorem length_filter_or_le {β : Type*} (p q : β → Bool) :
    ∀ l : List β, (l.filter fun x => p x || q x).length ≤ (l.filter p).length + (l.filter q).length
  | [] => by simp
  | x :: l => by
    have ih := length_filter_or_le p q l
    by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq] <;> omega

/-- **The conflict degree of the refinement**: in a duplicate-free list of edges with distinct
left endpoints and distinct right endpoints, an edge shares a bin with at most `2 binSz R − 2`
other edges. -/
theorem binConf_deg {R : ℕ} {C : List (Fin R × Fin R)} (hC : C.Nodup)
    (hm : ∀ e ∈ C, ∀ e' ∈ C, e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2) {e : Fin R × Fin R}
    (he : e ∈ C) :
    (C.filter fun e' => decide (e' ≠ e) && binConf R e e').length ≤ 2 * binSz R - 2 := by
  have hsplit : (C.filter fun e' => decide (e' ≠ e) && binConf R e e') =
      C.filter fun e' => (decide (e' ≠ e) && decide (bin R e.1 = bin R e'.1)) ||
        (decide (e' ≠ e) && decide (bin R e.2 = bin R e'.2)) := by
    apply List.filter_congr
    intro e' _
    simp only [binConf_eq, Bool.and_or_distrib_left]
  rw [hsplit]
  refine le_trans (length_filter_or_le _ _ C) ?_
  have hside : ∀ s : Fin R × Fin R → Fin R, (∀ e ∈ C, ∀ e' ∈ C, e ≠ e' → s e ≠ s e') →
      (C.filter fun e' => decide (e' ≠ e) && decide (bin R (s e) = bin R (s e'))).length ≤
        binSz R - 1 := by
    intro s hs
    rw [← List.toFinset_card_of_nodup (hC.filter _)]
    refine le_trans ?_ (card_bin_erase_le (s e))
    apply card_le_card_of_injOn s
    · intro e' he'
      rw [mem_coe, List.mem_toFinset, List.mem_filter] at he'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
      rw [mem_coe, mem_filter]
      exact ⟨mem_univ _, hs e' he'.1 e he he'.2.1, he'.2.2.symm⟩
    · intro e₁ he₁ e₂ he₂ h12
      rw [mem_coe, List.mem_toFinset, List.mem_filter] at he₁ he₂
      by_contra hne
      exact hs e₁ he₁.1 e₂ he₂.1 hne h12
  have h1 := hside Prod.fst fun e he e' he' hne => (hm e he e' he' hne).1
  have h2 := hside Prod.snd fun e he e' he' hne => (hm e he e' he' hne).2
  have hpos : 0 < binSz R := binSz_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) e.1.2)
  omega

/-! ### Edges, classes and groups -/

variable {d R : ℕ}

/-- **The edges**: the ordered pairs `(a, b)` with `|φ a · φ b| ≤ T`, in lexicographic order. -/
def edgesL (φ : Fin R → (Fin d → ℤ)) (T : ℤ) : List (Fin R × Fin R) :=
  (List.finRange R ×ˢ List.finRange R).filter fun e => decide (|dot (φ e.1) (φ e.2)| ≤ T)

theorem mem_edgesL {φ : Fin R → (Fin d → ℤ)} {T : ℤ} {e : Fin R × Fin R} :
    e ∈ edgesL φ T ↔ |dot (φ e.1) (φ e.2)| ≤ T := by
  obtain ⟨a, b⟩ := e
  simp [edgesL, List.mem_product, List.mem_finRange]

theorem mem_edgesL_mk {φ : Fin R → (Fin d → ℤ)} {T : ℤ} {a b : Fin R} :
    (a, b) ∈ edgesL φ T ↔ |dot (φ a) (φ b)| ≤ T :=
  mem_edgesL

theorem nodup_edgesL (φ : Fin R → (Fin d → ℤ)) (T : ℤ) : (edgesL φ T).Nodup :=
  ((List.nodup_finRange R).product (List.nodup_finRange R)).filter _

theorem length_edgesL (φ : Fin R → (Fin d → ℤ)) (T : ℤ) :
    (edgesL φ T).length = #(univ.filter fun e : Fin R × Fin R => |dot (φ e.1) (φ e.2)| ≤ T) := by
  rw [← List.toFinset_card_of_nodup (nodup_edgesL φ T)]
  congr 1
  ext e
  simp [mem_edgesL]

/-- The key of an edge: the centre `φ a + φ b` and the colour of the left endpoint. -/
def keyE (φ : Fin R → (Fin d → ℤ)) (col : (Fin d → ℤ) → ℕ) (e : Fin R × Fin R) :
    (Fin d → ℤ) × ℕ :=
  (φ e.1 + φ e.2, col (φ e.1))

/-- **The classes**: the edges grouped by their key. -/
def classesL (φ : Fin R → (Fin d → ℤ)) (col : (Fin d → ℤ) → ℕ) (T : ℤ) :
    List (List (Fin R × Fin R)) :=
  groupBy (keyE φ col) (edgesL φ T)

/-- **The refinement of a class** for bins of `s` positions: its edges grouped by their greedy
colour for `binConfS s` (the colouring computed once). -/
def refineS (s : ℕ) (C : List (Fin R × Fin R)) : List (List (Fin R × Fin R)) :=
  let A := gcolL (binConfS s) C
  groupBy (colOf A) C

/-- The refinement of a class for the bins `bin R`. -/
def refineL (R : ℕ) (C : List (Fin R × Fin R)) : List (List (Fin R × Fin R)) :=
  refineS (binSz R) C

theorem refineL_eq (C : List (Fin R × Fin R)) :
    refineL R C = groupBy (greedyColour (binConf R) C) C := rfl

/-- **The refined classes**: the refinements of all classes (the bin size computed once, by
`binSzF`). -/
def refinedL (φ : Fin R → (Fin d → ℤ)) (col : (Fin d → ℤ) → ℕ) (T : ℤ) :
    List (List (Fin R × Fin R)) :=
  let s := binSzF R
  (classesL φ col T).flatMap (refineS s)

theorem refinedL_eq (φ : Fin R → (Fin d → ℤ)) (col : (Fin d → ℤ) → ℕ) (T : ℤ) :
    refinedL φ col T = (classesL φ col T).flatMap (refineL R) := by
  simp only [refinedL, binSzF_eq]
  rfl

/-- **The groups**: every refined class cut into consecutive groups of `h` edges, the incomplete
remainder dropped. -/
def groupsL (h : ℕ) (φ : Fin R → (Fin d → ℤ)) (col : (Fin d → ℤ) → ℕ) (T : ℤ) :
    List (Fin h → Fin R × Fin R) :=
  (refinedL φ col T).flatMap (chunksF h)

/-- **The hypotheses on the points and their colouring**: the points are distinct, lie on one
sphere, and two distinct points with `sqn (φ a − φ b) ≤ 4T` have distinct colours. -/
structure Pts (φ : Fin R → (Fin d → ℤ)) (col : (Fin d → ℤ) → ℕ) (T : ℤ) : Prop where
  inj : Function.Injective φ
  sph : ∀ a b, sqn (φ a) = sqn (φ b)
  proper : ∀ a b, a ≠ b → sqn (φ a - φ b) ≤ 4 * T → col (φ a) ≠ col (φ b)

variable {φ : Fin R → (Fin d → ℤ)} {col : (Fin d → ℤ) → ℕ} {T : ℤ}

/-- **Every class is an induced matching** (the argument of `bank_of_params`): two distinct edges
with the same key have distinct left and distinct right endpoints, and their cross pair is not an
edge. -/
theorem class_match (hp : Pts φ col T) {e e' : Fin R × Fin R} (he : e ∈ edgesL φ T)
    (hκ : keyE φ col e = keyE φ col e') (hne : e ≠ e') :
    e.1 ≠ e'.1 ∧ e.2 ≠ e'.2 ∧ (e.1, e'.2) ∉ edgesL φ T := by
  obtain ⟨a, b⟩ := e
  obtain ⟨a', b'⟩ := e'
  simp only [keyE, Prod.mk.injEq] at hκ
  obtain ⟨hs, hc⟩ := hκ
  have h1 : a ≠ a' := by
    intro haa'
    apply hne
    subst haa'
    have : φ b = φ b' := add_left_cancel hs
    rw [hp.inj this]
  have h2 : b ≠ b' := by
    intro hbb'
    apply hne
    subst hbb'
    have : φ a = φ a' := add_right_cancel hs
    rw [hp.inj this]
  refine ⟨h1, h2, ?_⟩
  have hfar : 4 * T < sqn (φ a - φ a') := by
    by_contra hle
    have h7 : sqn (φ a - φ a') ≤ 4 * T := not_lt.1 hle
    exact hp.proper a a' h1 h7 hc
  have hedge : |dot (φ a) (φ b)| ≤ T := mem_edgesL_mk.1 he
  have hT : T < dot (φ a) (φ b') := cross_dot (hp.sph a a') hedge hs hfar
  show (a, b') ∉ edgesL φ T
  intro h5
  have h6 : dot (φ a) (φ b') ≤ T := (abs_le.mp (mem_edgesL_mk.1 h5)).2
  linarith

theorem nodup_of_mem_classesL {C : List (Fin R × Fin R)} (hC : C ∈ classesL φ col T) :
    C.Nodup :=
  (nodup_edgesL φ T).sublist (sublist_of_mem_groupBy hC)

theorem match_of_mem_classesL (hp : Pts φ col T) {C : List (Fin R × Fin R)}
    (hC : C ∈ classesL φ col T) {e e' : Fin R × Fin R} (he : e ∈ C) (he' : e' ∈ C)
    (hne : e ≠ e') : e.1 ≠ e'.1 ∧ e.2 ≠ e'.2 ∧ (e.1, e'.2) ∉ edgesL φ T :=
  class_match hp ((sublist_of_mem_groupBy hC).subset he) (key_of_mem_groupBy hC he he') hne

/-- **The refinement of a class uses at most `2 binSz R − 1` colours**: the greedy colours of its
edges for `binConf R` are at most `2 binSz R − 2`. -/
theorem refineColour_le (hp : Pts φ col T) {C : List (Fin R × Fin R)}
    (hC : C ∈ classesL φ col T) (e : Fin R × Fin R) :
    greedyColour (binConf R) C e ≤ 2 * binSz R - 2 :=
  greedyColour_le (binConf R) (2 * binSz R - 2) (nodup_of_mem_classesL hC)
    (fun _ hx => binConf_deg (nodup_of_mem_classesL hC)
      (fun _ he _ he' hne => ⟨(match_of_mem_classesL hp hC he he' hne).1,
        (match_of_mem_classesL hp hC he he' hne).2.1⟩) hx) e

/-- **A class splits into at most `2 binSz R − 1` refined classes.** -/
theorem length_refineL_le (hp : Pts φ col T) {C : List (Fin R × Fin R)}
    (hC : C ∈ classesL φ col T) : (refineL R C).length ≤ 2 * binSz R - 1 := by
  rw [refineL_eq]
  refine le_trans (length_groupBy_le _ C (Finset.range (2 * binSz R - 1)) ?_) (by simp)
  intro e he
  rw [Finset.mem_range]
  have hpos : 0 < binSz R := binSz_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) e.1.2)
  have := refineColour_le hp hC e
  omega

/-- A list of edges which is an induced matching of the edge list `E` with distinct bins. -/
def GoodL (E C : List (Fin R × Fin R)) : Prop :=
  C.Nodup ∧ (∀ e ∈ C, e ∈ E) ∧ ∀ e ∈ C, ∀ e' ∈ C, e ≠ e' →
    e.1 ≠ e'.1 ∧ e.2 ≠ e'.2 ∧ (e.1, e'.2) ∉ E ∧ bin R e.1 ≠ bin R e'.1 ∧ bin R e.2 ≠ bin R e'.2

theorem mem_refinedL {C' : List (Fin R × Fin R)} :
    C' ∈ refinedL φ col T ↔ ∃ C ∈ classesL φ col T, C' ∈ refineL R C := by
  rw [refinedL_eq, List.mem_flatMap]

/-- **Every refined class is an induced matching with distinct bins.** -/
theorem good_refinedL (hp : Pts φ col T) {C' : List (Fin R × Fin R)}
    (hC' : C' ∈ refinedL φ col T) : GoodL (edgesL φ T) C' := by
  obtain ⟨C, hC, hC'C⟩ := mem_refinedL.1 hC'
  rw [refineL_eq] at hC'C
  have hsub : List.Sublist C' C := sublist_of_mem_groupBy hC'C
  have hCn := nodup_of_mem_classesL hC
  refine ⟨hCn.sublist hsub, fun e he => (sublist_of_mem_groupBy hC).subset (hsub.subset he),
    fun e he e' he' hne => ?_⟩
  obtain ⟨h1, h2, h3⟩ := match_of_mem_classesL hp hC (hsub.subset he) (hsub.subset he') hne
  have hcol := key_of_mem_groupBy hC'C he he'
  have hbin : binConf R e e' = false := by
    by_contra hb
    exact greedyColour_proper (binConf R) (binConf_symm R) hCn e (hsub.subset he) e'
      (hsub.subset he') hne (by simpa using hb) hcol
  simp only [binConf_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbin
  exact ⟨h1, h2, h3, hbin.1, hbin.2⟩

theorem nodup_of_mem_refinedL {C' : List (Fin R × Fin R)} (hC' : C' ∈ refinedL φ col T) :
    C'.Nodup := by
  obtain ⟨C, hC, hC'C⟩ := mem_refinedL.1 hC'
  exact (nodup_of_mem_classesL hC).sublist (sublist_of_mem_groupBy hC'C)

/-- **The refined classes are pairwise disjoint.** -/
theorem pairwise_refinedL : (refinedL φ col T).Pairwise List.Disjoint := by
  rw [refinedL_eq, List.pairwise_flatMap]
  refine ⟨fun C _ => pairwise_groupBy _ _, ?_⟩
  refine List.Pairwise.imp ?_ (pairwise_groupBy (keyE φ col) (edgesL φ T))
  intro C₁ C₂ h12 x hx y hy
  have hx' := sublist_of_mem_groupBy hx
  have hy' := sublist_of_mem_groupBy hy
  rw [List.disjoint_left] at h12 ⊢
  intro e he he'
  exact h12 (hx'.subset he) (hy'.subset he')

/-- **Different groups have no common edge.** -/
theorem pairwise_groupsL (h : ℕ) :
    (groupsL h φ col T).Pairwise fun g g' => ∀ k k', g k ≠ g' k' := by
  unfold groupsL
  rw [List.pairwise_flatMap]
  refine ⟨fun C' hC' => pairwise_chunksF (nodup_of_mem_refinedL hC'), ?_⟩
  refine List.Pairwise.imp ?_ pairwise_refinedL
  intro C₁ C₂ h12 g hg g' hg' k k' heq
  exact List.disjoint_left.1 h12 (mem_of_mem_chunksF hg k) (heq ▸ mem_of_mem_chunksF hg' k')

/-- **Every group is an induced matching of `h` edges with distinct bins.** -/
theorem good_groupsL (hp : Pts φ col T) {h : ℕ} {g : Fin h → Fin R × Fin R}
    (hg : g ∈ groupsL h φ col T) :
    (∀ k, g k ∈ edgesL φ T) ∧ ∀ k k', k ≠ k' →
      (g k).1 ≠ (g k').1 ∧ (g k).2 ≠ (g k').2 ∧ ((g k).1, (g k').2) ∉ edgesL φ T ∧
        bin R (g k).1 ≠ bin R (g k').1 ∧ bin R (g k).2 ≠ bin R (g k').2 := by
  unfold groupsL at hg
  rw [List.mem_flatMap] at hg
  obtain ⟨C', hC', hg⟩ := hg
  have hgood := good_refinedL hp hC'
  refine ⟨fun k => hgood.2.1 _ (mem_of_mem_chunksF hg k), fun k k' hkk' => ?_⟩
  exact hgood.2.2 _ (mem_of_mem_chunksF hg k) _ (mem_of_mem_chunksF hg k')
    fun h => hkk' (injective_of_mem_chunksF hgood.1 hg h)

/-! ### Counting -/

theorem sum_length_flatMap_refineL : ∀ LL : List (List (Fin R × Fin R)), (∀ C ∈ LL, C.Nodup) →
    ((LL.flatMap (refineL R)).map List.length).sum = (LL.map List.length).sum
  | [], _ => rfl
  | C :: LL, hn => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      sum_length_flatMap_refineL LL fun C' h => hn C' (List.mem_cons_of_mem _ h), refineL_eq,
      sum_length_groupBy _ (hn C List.mem_cons_self)]

/-- **The refined classes partition the edges.** -/
theorem sum_length_refinedL :
    ((refinedL φ col T).map List.length).sum = (edgesL φ T).length := by
  rw [refinedL_eq, sum_length_flatMap_refineL _ fun C hC => nodup_of_mem_classesL hC, classesL,
    sum_length_groupBy _ (nodup_edgesL φ T)]

/-- **The edges number at most `h` times the groups plus `h` times the refined classes.** -/
theorem edges_le_groups {h : ℕ} (hh : 0 < h) :
    (edgesL φ T).length ≤ (groupsL h φ col T).length * h + (refinedL φ col T).length * h := by
  rw [← sum_length_refinedL]
  exact sum_length_le hh _

theorem length_refinedL_le (hp : Pts φ col T) :
    (refinedL φ col T).length ≤ (classesL φ col T).length * (2 * binSz R - 1) := by
  rw [refinedL_eq]
  exact length_flatMap_le _ _ _ fun _ hC => length_refineL_le hp hC

theorem length_classesL_le (K : Finset ((Fin d → ℤ) × ℕ))
    (hK : ∀ e ∈ edgesL φ T, keyE φ col e ∈ K) : (classesL φ col T).length ≤ #K :=
  length_groupBy_le _ _ K hK

/-! ### The bank of a list of groups -/

/-- **The first `M` groups of a list of groups, as a bank.** -/
def bankOfL {M h : ℕ} (G : List (Fin h → Fin R × Fin R)) (hM : M ≤ G.length) :
    Fin M → Fin h → Fin R × Fin R :=
  fun x => G[x.1]'(lt_of_lt_of_le x.2 hM)

/-- **A list of pairwise disjoint induced matchings with distinct bins gives a bank with distinct
bins.** -/
theorem bankOfL_spec {M h : ℕ} {E : List (Fin R × Fin R)} {G : List (Fin h → Fin R × Fin R)}
    (hM : M ≤ G.length)
    (hgood : ∀ g ∈ G, (∀ k, g k ∈ E) ∧ ∀ k k', k ≠ k' →
      (g k).1 ≠ (g k').1 ∧ (g k).2 ≠ (g k').2 ∧ ((g k).1, (g k').2) ∉ E ∧
        bin R (g k).1 ≠ bin R (g k').1 ∧ bin R (g k).2 ≠ bin R (g k').2)
    (hpw : G.Pairwise fun g g' => ∀ k k', g k ≠ g' k') :
    IsBank (bankOfL G hM) ∧ BinsDistinct (bankOfL G hM) := by
  have hmem : ∀ x : Fin M, bankOfL G hM x ∈ G := fun x => List.getElem_mem _
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · intro x k k' heq
    by_contra hne
    exact ((hgood _ (hmem x)).2 k k' hne).1 heq
  · intro x k k' heq
    by_contra hne
    exact ((hgood _ (hmem x)).2 k k' hne).2.1 heq
  · intro x k x' k' heq
    by_contra hne
    have hne' : (x : ℕ) ≠ x' := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · exact List.pairwise_iff_getElem.1 hpw x x' _ _ hlt k k' heq
    · exact List.pairwise_iff_getElem.1 hpw x' x _ _ hlt k' k heq.symm
  · intro x k k' x' k'' hkk' heq
    exact ((hgood _ (hmem x)).2 k k' hkk').2.2.1 (heq ▸ (hgood _ (hmem x')).1 k'')
  · intro k k' heq
    by_contra hne
    exact ((hgood _ (hmem x)).2 k k' hne).2.2.2.1 heq
  · intro k k' heq
    by_contra hne
    exact ((hgood _ (hmem x)).2 k k' hne).2.2.2.2 heq

end BankD

end Graded
