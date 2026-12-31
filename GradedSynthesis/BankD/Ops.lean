import GradedSynthesis.BankD.Bank

/-!
# Operation counts of the deterministic bank construction

`bankOps q d T R M h` counts the elementary operations of `bankD q d T R M h`. The count mirrors
the definition: every step of the computation is charged by a counter of the same structure
(`cubeOps` for the recursion of `cubeL`, `greedyCnt` for that of `greedy`, `gcolOps` for that of
`gcolL`, `refinedOps` and `chunkOps` for the `List.flatMap` over the classes and over the refined
classes), and the list operations of the library by their standard costs (a pass costs one step
per cell; `groupByOps` for `groupBy`: the keys, their deduplication by pairwise comparison, and
one pass per key).

**What is counted.** An elementary operation is a comparison, addition, subtraction,
multiplication, division or Boolean operation on two numbers, or one step of a list traversal
(visiting or creating one cell). The numbers are coordinates and their sums (`|·| ≤ 2q`), squared
norms and dot products (`≤ d (4q)²` in absolute value), the threshold `T`, positions, colours,
bins, counts and list lengths (at most `(2q + 1)^{2d}`, `R²` or `M h`), and the numbers of the
upward scan `kBScan` (below `4R + 2`): integers of `O(log)` bits of the parameters. One operation on vectors of `ℤ^d` (a sum, a difference, an equality test, a
squared norm or a dot product, with one further comparison or absolute value) is charged
`vOp d = 2d + 2`. The count includes the evaluation of all `M h` entries of the returned bank
(each a lookup in the list of groups and one in a refined class).

**`bankOps_le`**: `bankOps q d T R M h ≤ 300 X^6 (d + 1)^2` with `X = (2q + 1)^d + R + M h + 1`.
The dominant terms are the refinement of the classes (`≤ 83 X^6`, from `Σ (#C + 1) ≤ 2 #edges`
over the classes `C`), the classes (`≤ 41 (d + 1) X^5`) and the deletion scan
(`≤ 54 (d + 1) (2q + 1)^{4d}`).
-/

namespace Graded

namespace BankD

open Finset Bank

/-! ### The charged costs -/

/-- **One operation on vectors of `ℤ^d`**: `2d + 2` operations. -/
def vOp (d : ℕ) : ℕ := 2 * d + 2

/-- **Operations of `cubeL q d`**, by its recursion: the box (`2q + 1` cells, each with a cast,
a subtraction and an increment) and the `(2q + 1)^{d+1}` vectors `Fin.cons a x`, each written
with its `d + 1` coordinates and appended. -/
def cubeOps (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => cubeOps q d + (4 * (2 * q + 1) + 2) + (2 * q + 1) ^ (d + 1) * (d + 2)

/-- **Operations of `sphereR q d`**: the cube is listed once; the scan `argmaxL` over the
`d q² + 1` radii evaluates `sphCnt` twice per radius (a pass over the `(2q + 1)^d` listed points,
with one squared norm, one comparison and one count each) and compares the two counts; the bound
`d q² + 1`, the default and the cast cost five operations. -/
def sphereOps (q d : ℕ) : ℕ :=
  cubeOps q d + (d * q ^ 2 + 1) * (2 * ((2 * q + 1) ^ d * (vOp d + 2)) + 3) + 5

/-- **Operations of `sphL q d`**: the radius, the cube listed again, and a pass over it (one
squared norm and one comparison per point). -/
def sphLOps (q d : ℕ) : ℕ := sphereOps q d + cubeOps q d + (2 * q + 1) ^ d * (vOp d + 1)

/-- **Operations of one deletion step of `greedy` on a list of `n` points**: the set `V` of the
points (at most `n²` vector comparisons); the scan `scanMin`, which for each of the `n` points `u`
computes `#odBad (V.erase u)` and `#odBad (V.erase v)` for the minimiser `v` of the rest of the
list (each an erasure, at most `n²` pairs with a vector comparison and a dot product, and a count)
and compares them; and the erasure of the scanned point. -/
def scanOps (d n : ℕ) : ℕ := n ^ 3 * (8 * vOp d + 10) + 1

/-- **Operations of `greedy bad k l`**, by its recursion. -/
def greedyCnt {α : Type*} [DecidableEq α] (bad : α → α → Prop) [DecidableRel bad] (d : ℕ) :
    ℕ → List α → ℕ
  | 0, _ => 1
  | k + 1, l =>
    scanOps d l.length +
      match scanMin bad l.toFinset l with
      | none => 0
      | some u => greedyCnt bad d k (l.erase u)

/-- **Operations of `ptsL q d T R`**: the sphere points, their number, and the deletion scan. -/
def ptsOps (q d : ℕ) (T : ℤ) (R : ℕ) : ℕ :=
  sphLOps q d + (sphL q d).length + 2 +
    greedyCnt (fun x y : Fin d → ℤ => T < |dot x y|) d ((sphL q d).length - R) (sphL q d)

/-- **Operations of `gcolL conf l`** for a conflict test of `cc` operations, by its recursion:
for `x :: l`, a pass over the coloured tail (one test and one copy of the colour per entry), and
`(#l + 3)²` for the `mex` of the `s ≤ #l` colours (the length `s + 1`, the `s + 1` candidates,
each looked up among the `s` colours, the head) and the new cell. -/
def gcolOps {α : Type*} (cc : ℕ) : List α → ℕ
  | [] => 1
  | _ :: l => gcolOps cc l + l.length * (cc + 2) + (l.length + 3) ^ 2

/-- **Operations of `groupBy f L`** on a list of `n` elements, for a key of `kc` operations and a
key comparison of `ck` operations: the `n` keys, their deduplication (at most `n²` comparisons)
and, for each of the at most `n` distinct keys, a pass over `L` (one key and one comparison per
element). -/
def groupByOps (kc ck n : ℕ) : ℕ := n * (kc + 1) + n ^ 2 * (ck + 1) + n * (n * (kc + ck + 2) + 1)

/-- **Operations of `binSzF R`**: the upward scan `kBScan` (at most `R + 1` steps, each with two
products, an increment, a comparison and a test, on numbers below `4R + 2`), the power
`2^{kBScan R}` (at most `R + 1` products) and three operations. -/
def binSzFOps (R : ℕ) : ℕ := 6 * R + 9

/-- **Operations of `refineS s C`** (a refinement of a class): the greedy colouring of the class
for `binConfS s` (two divisions and a comparison per side and an `or`: seven operations), and the
grouping by colour (a colour is found by a pass over the coloured class, with two comparisons per
edge). -/
def refineOps {R : ℕ} (C : List (Fin R × Fin R)) : ℕ :=
  gcolOps 7 C + groupByOps (3 * C.length + 1) 1 C.length

/-- **Operations of `refinedL`** from the classes, by the recursion of `List.flatMap`: each class
is refined and its refined classes are appended. -/
def refinedOps (R : ℕ) : List (List (Fin R × Fin R)) → ℕ
  | [] => 1
  | C :: cls => refineOps C + (refineL R C).length + 1 + refinedOps R cls

/-- **Operations of `groupsL`** from the refined classes, by the recursion of `List.flatMap`: each
refined class is measured, its length divided by `h`, and its (at most `#C`) groups listed and
appended. -/
def chunkOps {β : Type*} : List (List β) → ℕ
  | [] => 1
  | C :: cls => 3 * C.length + 4 + chunkOps cls

/-- **Operations of `edgesL φ T`** for points looked up in a list of `R` points: the two lists of
positions, and the `R²` pairs (two cells each), each with two lookups (at most `R + 1` steps
each), a dot product, an absolute value and a comparison. -/
def edgesOps (R d : ℕ) : ℕ := 3 * R + R ^ 2 * (2 * (R + 1) + vOp d + 5)

/-- **Operations of the key `keyE φ (colOf A)` of an edge**: three point lookups, a vector sum,
and the colour of the left endpoint (a pass over the `R` coloured points, with a vector comparison
each). -/
def keyOps (R d : ℕ) : ℕ := 3 * (R + 1) + vOp d + (R * (vOp d + 1) + 1) + 1

/-- **The operation count of `bankD q d T R M h`**, mirroring its definition: the points
(`ptsOps`) and the test of their number; if there are `R` points, the colouring of the points
(`gcolOps`, the conflict `ballConf T` costing at most `2 vOp d`), the edges, the classes, the bin
size `binSzF R`, the refined classes, the groups and the test of their number; and, if there are
at least `M` groups, the evaluation of the `M h` entries of the bank. -/
def bankOps (q d : ℕ) (T : ℤ) (R M h : ℕ) : ℕ :=
  let P := ptsL q d T R
  ptsOps q d T R + P.length + 2 +
    (if P.length = R then
      (let A := gcolL (ballConf T) P
       let φ : Fin R → (Fin d → ℤ) := fun a => P.getD a.1 0
       let E := edgesL φ T
       let G := groupsL h φ (colOf A) T
       gcolOps (2 * vOp d) P + edgesOps R d + groupByOps (keyOps R d) (vOp d + 2) E.length +
         binSzFOps R + refinedOps R (classesL φ (colOf A) T) + chunkOps (refinedL φ (colOf A) T) +
         G.length + 2 + (if M ≤ G.length then M * h * (G.length + E.length + 2) else 0))
    else 0)

/-! ### Sizes -/

theorem length_sphL_le (q d : ℕ) : (sphL q d).length ≤ (2 * q + 1) ^ d := by
  rw [← length_cubeL q d]
  exact List.length_filter_le _ _

theorem length_ptsL_le (q d : ℕ) (T : ℤ) (R : ℕ) : (ptsL q d T R).length ≤ (2 * q + 1) ^ d :=
  le_trans (ptsL_sublist q d T R).length_le (length_sphL_le q d)

theorem length_groupBy_le_length {β γ : Type*} [DecidableEq γ] (f : β → γ) (L : List β) :
    (groupBy f L).length ≤ L.length := by
  rw [groupBy, List.length_map]
  exact le_trans (List.dedup_sublist _).length_le (le_of_eq (List.length_map _))

theorem length_flatMap_le_sum {β ε : Type*} (g : List β → List ε) :
    ∀ cls : List (List β), (∀ C ∈ cls, (g C).length ≤ C.length) →
      (cls.flatMap g).length ≤ (cls.map List.length).sum
  | [], _ => by simp
  | C :: cls, hg => by
    have ih := length_flatMap_le_sum g cls fun C' h => hg C' (List.mem_cons_of_mem _ h)
    have h1 := hg C List.mem_cons_self
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    omega

section Sizes

variable {d R : ℕ}

theorem length_edgesL_le (φ : Fin R → (Fin d → ℤ)) (T : ℤ) : (edgesL φ T).length ≤ R ^ 2 := by
  unfold edgesL
  refine le_trans (List.length_filter_le _ _) (le_of_eq ?_)
  rw [List.length_product, List.length_finRange, sq]

theorem length_refinedL_le_edges (φ : Fin R → (Fin d → ℤ)) (col : (Fin d → ℤ) → ℕ) (T : ℤ) :
    (refinedL φ col T).length ≤ (edgesL φ T).length := by
  rw [refinedL_eq, ← sum_length_groupBy (keyE φ col) (nodup_edgesL φ T)]
  exact length_flatMap_le_sum _ _ fun C _ => by
    rw [refineL_eq]
    exact length_groupBy_le_length _ _

theorem length_groupsL_le_edges (h : ℕ) (φ : Fin R → (Fin d → ℤ)) (col : (Fin d → ℤ) → ℕ)
    (T : ℤ) : (groupsL h φ col T).length ≤ (edgesL φ T).length := by
  rw [← sum_length_refinedL (φ := φ) (col := col) (T := T)]
  exact length_flatMap_le_sum _ _ fun C _ => by
    rw [length_chunksF]
    exact Nat.div_le_self _ _

end Sizes

/-! ### The counters -/

theorem vOp_eq (d : ℕ) : vOp d = 2 * (d + 1) := by
  unfold vOp
  ring

theorem scanOps_mono (d : ℕ) {n n' : ℕ} (h : n ≤ n') : scanOps d n ≤ scanOps d n' := by
  unfold scanOps
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 3)) 1

theorem greedyCnt_le {α : Type*} [DecidableEq α] (bad : α → α → Prop) [DecidableRel bad]
    (d : ℕ) : ∀ (k : ℕ) (l : List α), greedyCnt bad d k l ≤ (k + 1) * scanOps d l.length
  | 0, l => by simp [greedyCnt, scanOps]
  | k + 1, l => by
    simp only [greedyCnt]
    split
    · rw [Nat.add_zero]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · rename_i u _
      have ih := greedyCnt_le bad d k (l.erase u)
      have hmono : scanOps d (l.erase u).length ≤ scanOps d l.length :=
        scanOps_mono d List.length_erase_le
      calc scanOps d l.length + greedyCnt bad d k (l.erase u)
          ≤ scanOps d l.length + (k + 1) * scanOps d l.length :=
            Nat.add_le_add_left (le_trans ih (Nat.mul_le_mul_left _ hmono)) _
        _ = (k + 1 + 1) * scanOps d l.length := by ring

theorem gcolOps_le {α : Type*} (cc : ℕ) : ∀ l : List α,
    gcolOps cc l ≤ (l.length + 1) * (l.length * (cc + 2) + (l.length + 3) ^ 2)
  | [] => by simp [gcolOps]
  | _ :: l => by
    have ih := gcolOps_le cc l
    simp only [gcolOps, List.length_cons]
    set n := l.length
    have e1 : (n + 1 + 3) ^ 2 = (n + 3) ^ 2 + 2 * n + 7 := by ring
    have e2 : (n + 1) * (cc + 2) = n * (cc + 2) + cc + 2 := by ring
    have h1 : n * (cc + 2) + (n + 3) ^ 2 ≤ (n + 1) * (cc + 2) + (n + 1 + 3) ^ 2 := by omega
    calc gcolOps cc l + n * (cc + 2) + (n + 3) ^ 2
        ≤ (n + 1) * (n * (cc + 2) + (n + 3) ^ 2) + (n * (cc + 2) + (n + 3) ^ 2) := by omega
      _ = (n + 1 + 1) * (n * (cc + 2) + (n + 3) ^ 2) := by ring
      _ ≤ (n + 1 + 1) * ((n + 1) * (cc + 2) + (n + 1 + 3) ^ 2) := Nat.mul_le_mul_left _ h1

theorem groupByOps_mono {kc kc' ck ck' n n' : ℕ} (h1 : kc ≤ kc') (h2 : ck ≤ ck') (h3 : n ≤ n') :
    groupByOps kc ck n ≤ groupByOps kc' ck' n' := by
  unfold groupByOps
  have a1 : n * (kc + 1) ≤ n' * (kc' + 1) := Nat.mul_le_mul h3 (by omega)
  have a2 : n ^ 2 * (ck + 1) ≤ n' ^ 2 * (ck' + 1) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left h3 2) (by omega)
  have a3 : n * (n * (kc + ck + 2) + 1) ≤ n' * (n' * (kc' + ck' + 2) + 1) :=
    Nat.mul_le_mul h3 (Nat.add_le_add_right (Nat.mul_le_mul h3 (by omega)) 1)
  omega

theorem refinedOps_le (R B : ℕ) : ∀ cls : List (List (Fin R × Fin R)),
    (∀ C ∈ cls, refineOps C + (refineL R C).length + 1 ≤ (C.length + 1) * B) →
      refinedOps R cls ≤ (cls.map fun C => C.length + 1).sum * B + 1
  | [], _ => by simp [refinedOps]
  | C :: cls, hB => by
    have ih := refinedOps_le R B cls fun C' h => hB C' (List.mem_cons_of_mem _ h)
    have h1 := hB C List.mem_cons_self
    simp only [refinedOps, List.map_cons, List.sum_cons]
    calc refineOps C + (refineL R C).length + 1 + refinedOps R cls
        ≤ (C.length + 1) * B + ((cls.map fun C => C.length + 1).sum * B + 1) :=
          Nat.add_le_add h1 ih
      _ = (C.length + 1 + (cls.map fun C => C.length + 1).sum) * B + 1 := by ring

theorem sum_map_length_succ {β : Type*} : ∀ cls : List (List β),
    (cls.map fun C => C.length + 1).sum = (cls.map List.length).sum + cls.length
  | [] => rfl
  | C :: cls => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_length_succ cls]
    ring

theorem chunkOps_eq {β : Type*} : ∀ cls : List (List β),
    chunkOps cls = 3 * (cls.map List.length).sum + 4 * cls.length + 1
  | [] => rfl
  | C :: cls => by
    simp only [chunkOps, List.map_cons, List.sum_cons, List.length_cons, chunkOps_eq cls]
    ring

/-! ### Polynomial bounds -/

theorem cubeOps_le (q : ℕ) : ∀ d, cubeOps q d ≤ 3 * (d + 1) ^ 2 * (2 * q + 1) ^ d
  | 0 => by simp [cubeOps]
  | d + 1 => by
    have ih := cubeOps_le q d
    have hN : 1 ≤ (2 * q + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    simp only [cubeOps]
    rw [pow_succ]
    set N := (2 * q + 1) ^ d
    set a := 2 * q + 1 with ha
    have ha1 : 1 ≤ a := by omega
    have h1 : N ≤ N * a := Nat.le_mul_of_pos_right _ ha1
    have h2 : a ≤ N * a := Nat.le_mul_of_pos_left _ hN
    have h3 : 3 * (d + 1) ^ 2 * N ≤ 3 * (d + 1) ^ 2 * (N * a) := Nat.mul_le_mul_left _ h1
    have h4 : 1 ≤ N * a := le_trans ha1 h2
    calc cubeOps q d + (4 * a + 2) + N * a * (d + 2)
        ≤ 3 * (d + 1) ^ 2 * (N * a) + 6 * (N * a) + N * a * (d + 2) := by omega
      _ ≤ 3 * (d + 1) ^ 2 * (N * a) + 6 * (N * a) + N * a * (d + 2) + (5 * d + 1) * (N * a) :=
          Nat.le_add_right _ _
      _ = 3 * (d + 1 + 1) ^ 2 * (N * a) := by ring

theorem dq_le (q d : ℕ) : d * q ^ 2 + 1 ≤ (d + 1) * ((2 * q + 1) ^ d) ^ 2 := by
  have hN2 : 1 ≤ ((2 * q + 1) ^ d) ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
  have hdq : d * q ^ 2 ≤ d * ((2 * q + 1) ^ d) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      calc q ≤ 2 * q + 1 := by omega
        _ ≤ (2 * q + 1) ^ d := Nat.le_self_pow (by omega) _
  calc d * q ^ 2 + 1 ≤ d * ((2 * q + 1) ^ d) ^ 2 + ((2 * q + 1) ^ d) ^ 2 := by omega
    _ = (d + 1) * ((2 * q + 1) ^ d) ^ 2 := by ring

theorem one_le_mono {D N a b : ℕ} (hD : 1 ≤ D) (hN : 1 ≤ N) : 1 ≤ D ^ a * N ^ b :=
  Nat.mul_le_mul (Nat.one_le_pow _ _ hD) (Nat.one_le_pow _ _ hN)

theorem mono_le {D N a b a' b' : ℕ} (hD : 1 ≤ D) (hN : 1 ≤ N) (ha : a ≤ a') (hb : b ≤ b') :
    D ^ a * N ^ b ≤ D ^ a' * N ^ b' :=
  Nat.mul_le_mul (Nat.pow_le_pow_right hD ha) (Nat.pow_le_pow_right hN hb)

theorem sphereOps_le (q d : ℕ) :
    sphereOps q d ≤ 19 * ((d + 1) ^ 2 * ((2 * q + 1) ^ d) ^ 3) := by
  unfold sphereOps
  have hc := cubeOps_le q d
  have hdq := dq_le q d
  rw [vOp_eq]
  set N := (2 * q + 1) ^ d with hNdef
  have hN : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
  set D := d + 1 with hDdef
  have hD : 1 ≤ D := by omega
  have t1 : 3 * D ^ 2 * N ≤ 3 * (D ^ 2 * N ^ 3) := by
    have := mono_le (a := 2) (b := 1) (a' := 2) (b' := 3) hD hN le_rfl (by norm_num)
    rw [pow_one] at this
    calc 3 * D ^ 2 * N = 3 * (D ^ 2 * N) := by ring
      _ ≤ 3 * (D ^ 2 * N ^ 3) := Nat.mul_le_mul_left _ this
  have t2 : 2 * (N * (2 * D + 2)) + 3 ≤ 11 * (D * N) := by
    have a1 : N ≤ D * N := Nat.le_mul_of_pos_left _ hD
    have a2 : 1 ≤ D * N := Nat.mul_le_mul hD hN
    nlinarith
  have t3 : (d * q ^ 2 + 1) * (2 * (N * (2 * D + 2)) + 3) ≤ 11 * (D ^ 2 * N ^ 3) := by
    calc (d * q ^ 2 + 1) * (2 * (N * (2 * D + 2)) + 3) ≤ (D * N ^ 2) * (11 * (D * N)) :=
          Nat.mul_le_mul hdq t2
      _ = 11 * (D ^ 2 * N ^ 3) := by ring
  have t4 : 1 ≤ D ^ 2 * N ^ 3 := one_le_mono hD hN
  omega

theorem sphLOps_le (q d : ℕ) : sphLOps q d ≤ 25 * ((d + 1) ^ 2 * ((2 * q + 1) ^ d) ^ 3) := by
  unfold sphLOps
  have h1 := sphereOps_le q d
  have h2 := cubeOps_le q d
  rw [vOp_eq]
  set N := (2 * q + 1) ^ d with hNdef
  have hN : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
  set D := d + 1 with hDdef
  have hD : 1 ≤ D := by omega
  have t1 : 3 * D ^ 2 * N ≤ 3 * (D ^ 2 * N ^ 3) := by
    have := mono_le (a := 2) (b := 1) (a' := 2) (b' := 3) hD hN le_rfl (by norm_num)
    rw [pow_one] at this
    calc 3 * D ^ 2 * N = 3 * (D ^ 2 * N) := by ring
      _ ≤ 3 * (D ^ 2 * N ^ 3) := Nat.mul_le_mul_left _ this
  have t2 : N * (2 * D + 1) ≤ 3 * (D ^ 2 * N ^ 3) := by
    have a1 := mono_le (a := 1) (b := 1) (a' := 2) (b' := 3) hD hN (by norm_num) (by norm_num)
    have a2 := mono_le (a := 0) (b := 1) (a' := 2) (b' := 3) hD hN (by norm_num) (by norm_num)
    simp only [pow_one, pow_zero, one_mul] at a1 a2
    nlinarith
  omega

theorem scanOps_le (d : ℕ) {N : ℕ} (hN : 1 ≤ N) : scanOps d N ≤ 27 * ((d + 1) * N ^ 3) := by
  unfold scanOps
  rw [vOp_eq]
  have h1 : 1 ≤ (d + 1) * N ^ 3 :=
    le_trans (Nat.one_le_pow 3 N hN) (Nat.le_mul_of_pos_left _ (by omega))
  have h2 : N ^ 3 ≤ (d + 1) * N ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

theorem ptsOps_le (q d : ℕ) (T : ℤ) (R : ℕ) :
    ptsOps q d T R ≤ 82 * ((d + 1) ^ 2 * ((2 * q + 1) ^ d) ^ 4) := by
  unfold ptsOps
  have h1 := sphLOps_le q d
  have hn := length_sphL_le q d
  have hg := greedyCnt_le (fun x y : Fin d → ℤ => T < |dot x y|) d ((sphL q d).length - R)
    (sphL q d)
  have hs := scanOps_mono d hn
  set n := (sphL q d).length
  set N := (2 * q + 1) ^ d with hNdef
  have hN : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
  have hsc := scanOps_le d hN
  set D := d + 1 with hDdef
  have hD : 1 ≤ D := by omega
  have hk : n - R + 1 ≤ 2 * N := by omega
  have hgr : greedyCnt (fun x y : Fin d → ℤ => T < |dot x y|) d (n - R) (sphL q d) ≤
      54 * (D * N ^ 4) := by
    calc greedyCnt (fun x y : Fin d → ℤ => T < |dot x y|) d (n - R) (sphL q d)
        ≤ (n - R + 1) * scanOps d n := hg
      _ ≤ (2 * N) * (27 * (D * N ^ 3)) := Nat.mul_le_mul hk (le_trans hs hsc)
      _ = 54 * (D * N ^ 4) := by ring
  have a1 := mono_le (a := 2) (b := 3) (a' := 2) (b' := 4) hD hN le_rfl (by norm_num)
  have a2 := mono_le (a := 1) (b := 4) (a' := 2) (b' := 4) hD hN (by norm_num) le_rfl
  have a3 := mono_le (a := 0) (b := 1) (a' := 2) (b' := 4) hD hN (by norm_num) (by norm_num)
  have a4 : 1 ≤ D ^ 2 * N ^ 4 := one_le_mono hD hN
  simp only [pow_one, pow_zero, one_mul] at a2 a3
  omega

/-! ### The bound of the classes and groups -/

theorem edgesOps_le {R d X : ℕ} (hRX : R ≤ X) (hX : 1 ≤ X) :
    edgesOps R d ≤ 14 * ((d + 1) * X ^ 3) := by
  unfold edgesOps
  rw [vOp_eq]
  have hD : 1 ≤ d + 1 := by omega
  have b1 : R ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hRX 2
  have b2 : 2 * (R + 1) + 2 * (d + 1) + 5 ≤ 11 * ((d + 1) * X) := by
    have : X ≤ (d + 1) * X := Nat.le_mul_of_pos_left _ hD
    have : d + 1 ≤ (d + 1) * X := Nat.le_mul_of_pos_right _ hX
    omega
  have b3 : R ^ 2 * (2 * (R + 1) + 2 * (d + 1) + 5) ≤ 11 * ((d + 1) * X ^ 3) := by
    calc R ^ 2 * (2 * (R + 1) + 2 * (d + 1) + 5) ≤ X ^ 2 * (11 * ((d + 1) * X)) :=
          Nat.mul_le_mul b1 b2
      _ = 11 * ((d + 1) * X ^ 3) := by ring
  have b4 := mono_le (a := 0) (b := 1) (a' := 1) (b' := 3) hD hX (by norm_num) (by norm_num)
  simp only [pow_one, pow_zero, one_mul] at b4
  omega

theorem keyOps_le {R d X : ℕ} (hRX : R ≤ X) (hX : 1 ≤ X) : keyOps R d ≤ 14 * ((d + 1) * X) := by
  unfold keyOps
  rw [vOp_eq]
  have hD : 1 ≤ d + 1 := by omega
  have b1 : X ≤ (d + 1) * X := Nat.le_mul_of_pos_left _ hD
  have b2 : d + 1 ≤ (d + 1) * X := Nat.le_mul_of_pos_right _ hX
  have b3 : R * (2 * (d + 1) + 1) ≤ X * (2 * (d + 1) + 1) := Nat.mul_le_mul_right _ hRX
  have b4 : X * (2 * (d + 1) + 1) = 2 * ((d + 1) * X) + X := by ring
  omega

theorem groupByOps_classes_le {R d m X : ℕ} (hRX : R ≤ X) (hm : m ≤ X ^ 2) (hX : 1 ≤ X) :
    groupByOps (keyOps R d) (vOp d + 2) m ≤ 41 * ((d + 1) * X ^ 5) := by
  have hD : 1 ≤ d + 1 := by omega
  have hk := keyOps_le (d := d) hRX hX
  have hc : vOp d + 2 ≤ 4 * (d + 1) := by rw [vOp_eq]; omega
  refine le_trans (groupByOps_mono hk hc hm) ?_
  unfold groupByOps
  set D := d + 1 with hDdef
  have c1 : 1 ≤ D * X := Nat.mul_le_mul hD hX
  have c2 : X ^ 2 * (14 * (D * X) + 1) ≤ 15 * (D * X ^ 3) := by
    calc X ^ 2 * (14 * (D * X) + 1) ≤ X ^ 2 * (15 * (D * X)) := Nat.mul_le_mul_left _ (by omega)
      _ = 15 * (D * X ^ 3) := by ring
  have c3 : (X ^ 2) ^ 2 * (4 * D + 1) ≤ 5 * (D * X ^ 4) := by
    calc (X ^ 2) ^ 2 * (4 * D + 1) ≤ (X ^ 2) ^ 2 * (5 * D) := Nat.mul_le_mul_left _ (by omega)
      _ = 5 * (D * X ^ 4) := by ring
  have c4 : X ^ 2 * (X ^ 2 * (14 * (D * X) + 4 * D + 2) + 1) ≤ 21 * (D * X ^ 5) := by
    have d1 : 4 * D ≤ 4 * (D * X) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hX)
    have d2 : 14 * (D * X) + 4 * D + 2 ≤ 20 * (D * X) := by omega
    have d3 : 1 ≤ D * X ^ 3 := Nat.mul_le_mul hD (Nat.one_le_pow _ _ hX)
    have d4 : X ^ 2 * (14 * (D * X) + 4 * D + 2) + 1 ≤ 21 * (D * X ^ 3) := by
      calc X ^ 2 * (14 * (D * X) + 4 * D + 2) + 1 ≤ X ^ 2 * (20 * (D * X)) + D * X ^ 3 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ d2) d3
        _ = 21 * (D * X ^ 3) := by ring
    calc X ^ 2 * (X ^ 2 * (14 * (D * X) + 4 * D + 2) + 1) ≤ X ^ 2 * (21 * (D * X ^ 3)) :=
          Nat.mul_le_mul_left _ d4
      _ = 21 * (D * X ^ 5) := by ring
  have e1 : D * X ^ 3 ≤ D * X ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (by norm_num))
  have e2 : D * X ^ 4 ≤ D * X ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (by norm_num))
  omega

/-- The per-class bound of the refinement: `refineOps C + #(refineL R C) + 1 ≤ (#C + 1) · 41 X⁴`
for a class of at most `X²` edges. -/
theorem refineOps_le {R X : ℕ} (hX : 1 ≤ X) {C : List (Fin R × Fin R)}
    (hC : C.length ≤ X ^ 2) :
    refineOps C + (refineL R C).length + 1 ≤ (C.length + 1) * (41 * X ^ 4) := by
  unfold refineOps
  have hg := gcolOps_le 7 C
  have hl : (refineL R C).length ≤ C.length := by
    rw [refineL_eq]
    exact length_groupBy_le_length _ _
  set c := C.length with hcdef
  have hX2 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have hX4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX
  have b24 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  -- the colouring
  have g1 : c * (7 + 2) ≤ 9 * X ^ 4 := by omega
  have g2 : (c + 3) ^ 2 ≤ 16 * X ^ 4 := by
    calc (c + 3) ^ 2 ≤ (4 * X ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 16 * X ^ 4 := by ring
  have g3 : gcolOps 7 C ≤ (c + 1) * (25 * X ^ 4) :=
    le_trans hg (Nat.mul_le_mul_left _ (by omega))
  -- the grouping by colour
  have k1 : groupByOps (3 * c + 1) 1 c = c * (3 * c ^ 2 + 9 * c + 3) := by
    unfold groupByOps
    ring
  have k2 : 3 * c ^ 2 + 9 * c + 3 ≤ 3 * (X ^ 2) ^ 2 + 9 * X ^ 2 + 3 := by
    have := Nat.pow_le_pow_left hC 2
    omega
  have k3 : 3 * (X ^ 2) ^ 2 + 9 * X ^ 2 + 3 ≤ 15 * X ^ 4 := by
    have b2 : (X ^ 2) ^ 2 = X ^ 4 := by ring
    omega
  have k4 : groupByOps (3 * c + 1) 1 c ≤ (c + 1) * (15 * X ^ 4) := by
    rw [k1]
    exact Nat.mul_le_mul (by omega) (le_trans k2 k3)
  have k5 : c + 1 ≤ (c + 1) * X ^ 4 := Nat.le_mul_of_pos_right _ hX4
  calc gcolOps 7 C + groupByOps (3 * c + 1) 1 c + (refineL R C).length + 1
      ≤ (c + 1) * (25 * X ^ 4) + (c + 1) * (15 * X ^ 4) + (c + 1) * X ^ 4 := by omega
    _ = (c + 1) * (41 * X ^ 4) := by ring

/-- **The classes, refined classes and groups cost at most `170 (d + 1) X⁶` operations**, for
any points and colouring, with `R, M h ≤ X`. -/
theorem branchOps_le {d R : ℕ} (φ : Fin R → (Fin d → ℤ)) (col : (Fin d → ℤ) → ℕ) (T : ℤ)
    {M h X : ℕ} (hRX : R ≤ X) (hMhX : M * h ≤ X) (hX : 1 ≤ X) :
    edgesOps R d + groupByOps (keyOps R d) (vOp d + 2) (edgesL φ T).length +
        binSzFOps R + refinedOps R (classesL φ col T) + chunkOps (refinedL φ col T) +
        (groupsL h φ col T).length + 2 +
        (if M ≤ (groupsL h φ col T).length then
          M * h * ((groupsL h φ col T).length + (edgesL φ T).length + 2) else 0) ≤
      170 * ((d + 1) * X ^ 6) := by
  have hD : 1 ≤ d + 1 := by omega
  have hm : (edgesL φ T).length ≤ X ^ 2 :=
    le_trans (length_edgesL_le φ T) (Nat.pow_le_pow_left hRX 2)
  have hX2 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have m6 : ∀ a, a ≤ 6 → X ^ a ≤ (d + 1) * X ^ 6 := fun a ha =>
    le_trans (Nat.pow_le_pow_right hX ha) (Nat.le_mul_of_pos_left _ hD)
  -- the edges and the classes
  have t1 := edgesOps_le (d := d) hRX hX
  have t1' : (d + 1) * X ^ 3 ≤ (d + 1) * X ^ 6 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (by norm_num))
  have t2 := groupByOps_classes_le (d := d) hRX hm hX
  have t2' : (d + 1) * X ^ 5 ≤ (d + 1) * X ^ 6 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (by norm_num))
  -- the refinement
  have t3 : refinedOps R (classesL φ col T) ≤ 83 * X ^ 6 := by
    have hcls := refinedOps_le R (41 * X ^ 4) (classesL φ col T) fun C hC =>
      refineOps_le hX (le_trans (sublist_of_mem_groupBy hC).length_le hm)
    have hsum : ((classesL φ col T).map fun C => C.length + 1).sum ≤ 2 * X ^ 2 := by
      rw [sum_map_length_succ, classesL, sum_length_groupBy _ (nodup_edgesL φ T)]
      have := length_groupBy_le_length (keyE φ col) (edgesL φ T)
      omega
    have h1 : ((classesL φ col T).map fun C => C.length + 1).sum * (41 * X ^ 4) ≤
        (2 * X ^ 2) * (41 * X ^ 4) := Nat.mul_le_mul_right _ hsum
    have h2 : (2 * X ^ 2) * (41 * X ^ 4) = 82 * X ^ 6 := by ring
    have h3 : 1 ≤ X ^ 6 := Nat.one_le_pow _ _ hX
    omega
  have t3' : X ^ 6 ≤ (d + 1) * X ^ 6 := m6 6 le_rfl
  have t6 : binSzFOps R ≤ 15 * X := by
    unfold binSzFOps
    omega
  have u1 := m6 1 (by norm_num)
  rw [pow_one] at u1
  -- the groups
  have hr := length_refinedL_le_edges φ col T
  have hG := length_groupsL_le_edges h φ col T
  have t4 : chunkOps (refinedL φ col T) ≤ 8 * X ^ 2 := by
    rw [chunkOps_eq, sum_length_refinedL]
    omega
  have t5 : (if M ≤ (groupsL h φ col T).length then
      M * h * ((groupsL h φ col T).length + (edgesL φ T).length + 2) else 0) ≤ 4 * X ^ 3 := by
    split_ifs
    · calc M * h * ((groupsL h φ col T).length + (edgesL φ T).length + 2)
          ≤ X * (4 * X ^ 2) := Nat.mul_le_mul hMhX (by omega)
        _ = 4 * X ^ 3 := by ring
    · exact Nat.zero_le _
  have u2 := m6 2 (by norm_num)
  have u3 := m6 3 (by norm_num)
  omega

/-- **The colouring of the points costs at most `44 (d + 1) X³` operations** for `R ≤ X` points. -/
theorem gcolPts_le {d R X : ℕ} (hRX : R ≤ X) (hX : 1 ≤ X) :
    (R + 1) * (R * (2 * vOp d + 2) + (R + 3) ^ 2) ≤ 44 * ((d + 1) * X ^ 3) := by
  rw [vOp_eq]
  have hD : 1 ≤ d + 1 := by omega
  have h1 : R + 1 ≤ 2 * X := by omega
  have hX2 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have h2 : R * (2 * (2 * (d + 1)) + 2) ≤ 6 * ((d + 1) * X ^ 2) := by
    have a1 : R * (2 * (2 * (d + 1)) + 2) ≤ X * (6 * (d + 1)) := Nat.mul_le_mul hRX (by omega)
    have a2 : X ≤ X ^ 2 := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ 2 := Nat.pow_le_pow_right hX (by norm_num)
    have a3 : X * (6 * (d + 1)) ≤ X ^ 2 * (6 * (d + 1)) := Nat.mul_le_mul_right _ a2
    have a4 : X ^ 2 * (6 * (d + 1)) = 6 * ((d + 1) * X ^ 2) := by ring
    omega
  have h3 : (R + 3) ^ 2 ≤ 16 * X ^ 2 := by
    calc (R + 3) ^ 2 ≤ (4 * X) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 16 * X ^ 2 := by ring
  have h4 : X ^ 2 ≤ (d + 1) * X ^ 2 := Nat.le_mul_of_pos_left _ hD
  have h5 : R * (2 * (2 * (d + 1)) + 2) + (R + 3) ^ 2 ≤ 22 * ((d + 1) * X ^ 2) := by omega
  calc (R + 1) * (R * (2 * (2 * (d + 1)) + 2) + (R + 3) ^ 2)
      ≤ (2 * X) * (22 * ((d + 1) * X ^ 2)) := Nat.mul_le_mul h1 h5
    _ = 44 * ((d + 1) * X ^ 3) := by ring

/-! ### The bound -/

/-- **The operation count of the deterministic bank is polynomial**:
`bankOps q d T R M h ≤ 300 X^6 (d + 1)^2` with `X = (2q + 1)^d + R + M h + 1`. -/
theorem bankOps_le (q d : ℕ) (T : ℤ) (R M h : ℕ) :
    bankOps q d T R M h ≤ 300 * ((2 * q + 1) ^ d + R + M * h + 1) ^ 6 * (d + 1) ^ 2 := by
  have hpts := ptsOps_le q d T R
  have hPl := length_ptsL_le q d T R
  set X := (2 * q + 1) ^ d + R + M * h + 1 with hXdef
  have hX : 1 ≤ X := by omega
  have hNX : (2 * q + 1) ^ d ≤ X := by omega
  have hRX : R ≤ X := by omega
  have hMhX : M * h ≤ X := by omega
  have hD : 1 ≤ d + 1 := by omega
  have hY : 300 * X ^ 6 * (d + 1) ^ 2 = 300 * ((d + 1) ^ 2 * X ^ 6) := by ring
  have p1 : ptsOps q d T R ≤ 82 * ((d + 1) ^ 2 * X ^ 6) := by
    refine le_trans hpts (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    exact le_trans (Nat.pow_le_pow_left hNX 4) (Nat.pow_le_pow_right hX (by norm_num))
  have p2 : (ptsL q d T R).length + 2 ≤ 3 * ((d + 1) ^ 2 * X ^ 6) := by
    have a1 : X ≤ (d + 1) ^ 2 * X ^ 6 := by
      have := mono_le (a := 0) (b := 1) (a' := 2) (b' := 6) hD hX (by norm_num) (by norm_num)
      simpa using this
    have a2 : 1 ≤ (d + 1) ^ 2 * X ^ 6 := one_le_mono hD hX
    omega
  have q1 : (d + 1) * X ^ 6 ≤ (d + 1) ^ 2 * X ^ 6 :=
    Nat.mul_le_mul_right _ (by nlinarith)
  unfold bankOps
  dsimp only
  by_cases hP : (ptsL q d T R).length = R
  · rw [if_pos hP]
    have g1 := gcolOps_le (2 * vOp d) (ptsL q d T R)
    rw [hP] at g1
    have g2 := gcolPts_le (d := d) hRX hX
    have g3 : (d + 1) * X ^ 3 ≤ (d + 1) * X ^ 6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (by norm_num))
    have b := branchOps_le (fun a : Fin R => (ptsL q d T R).getD a.1 0)
      (colOf (gcolL (ballConf T) (ptsL q d T R))) T (M := M) (h := h) hRX hMhX hX
    rw [hY]
    omega
  · rw [if_neg hP, hY]
    omega

end BankD

end Graded
