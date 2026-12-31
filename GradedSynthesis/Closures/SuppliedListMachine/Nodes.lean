import GradedSynthesis.Closures.BitMachine.Compiler.SingleProg
import GradedSynthesis.Closures.SuppliedListMachine.WellFormed

/-!
# The matrices of a program, listed level by level

To calculate the clean block of a program we work from the leaves to the root. We therefore need
the bases and the leaves of the program as one list for every depth of the recursion, in the order
used by our classical algorithm.

* `nodeAt`: the part of a program below a matrix at a given depth;
* `seedsAt`: the bases of a program, listed by depth;
* `streeAt_seedsAt`, `nodeTgtAt_asmTgtC`, `omAt_false`, `genDC_nodeAt`: the data that our algorithm
  uses at every depth are those of the program;
* `levelV`: we obtain the encodings at the next depth by expanding every encoding at this depth;
  `levelV_eq` states that this gives the lists of `nodeAt`, and `valOfSeedLevels_seedsAt` gives the
  encoding of the bases.
-/

set_option synthInstance.maxSize 2048

namespace Graded.Paper.SuppliedListMachine

open CompileV3 BitWhile Algo.X

variable {q : ℕ}

/-- The programs on `q` data qubits. -/
abbrev Program (q : ℕ) : Type := Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)

/-- **The part of a program below matrix `k` at depth `d`.** -/
noncomputable def nodeAt (x : Program q) : ∀ (d h : ℕ) (_ : d + h = Depth.kk q + 1),
    Fin (nodeCnt q d) → Round.FDesc (polyWalshFamC q) h
  | 0, h, hdh, _ =>
    have hh : Depth.kk q + 1 = h := by omega
    hh ▸ x
  | d + 1, h, hdh, k =>
    let R := (Round.shp q).R h
    have hR : 0 < R := (Round.shp q).hR h
    have hk : k.val < (R * R) * nodeCnt q d := by
      have hk := k.isLt
      unfold nodeCnt at hk
      rwa [show Depth.kk q - d = h by omega, mul_comm] at hk
    have hrem : k.val % (R * R) < R * R := Nat.mod_lt _ (Nat.mul_pos hR hR)
    (nodeAt x d (h + 1) (by omega) ⟨k.val / (R * R), Nat.div_lt_of_lt_mul hk⟩).2
      (⟨k.val % (R * R) / R, Nat.div_lt_of_lt_mul hrem⟩, ⟨k.val % (R * R) % R, Nat.mod_lt _ hR⟩)

lemma nodeAt_congr (x : Program q) {d d' h : ℕ} (hd : d = d') (hdh : d + h = Depth.kk q + 1)
    (hdh' : d' + h = Depth.kk q + 1) {k : Fin (nodeCnt q d)} {k' : Fin (nodeCnt q d')}
    (hk : k.val = k'.val) : nodeAt x d h hdh k = nodeAt x d' h hdh' k' := by
  subst hd
  rw [Fin.ext hk]

/-- The parts at the next depth are the cells of the parts at this depth. -/
lemma nodeAt_child (x : Program q) {d h : ℕ} (hdh : d + (h + 1) = Depth.kk q + 1)
    (p : Fin (nodeCnt q d)) (i j : Fin ((Round.shp q).R h)) :
    nodeAt x (d + 1) h (by omega) ⟨childIdx q h p.val i.val j.val, childIdx_lt hdh p i j⟩ =
      (nodeAt x d (h + 1) hdh p).2 (i, j) := by
  have hR : 0 < (Round.shp q).R h := (Round.shp q).hR h
  have hlt : i.val * (Round.shp q).R h + j.val < (Round.shp q).R h * (Round.shp q).R h := by
    have h1 := Nat.mul_le_mul_right ((Round.shp q).R h) (Nat.succ_le_of_lt i.isLt)
    have h2 := j.isLt
    rw [Nat.succ_mul] at h1
    omega
  have hdiv : childIdx q h p.val i.val j.val / ((Round.shp q).R h * (Round.shp q).R h) =
      p.val := by
    rw [childIdx, add_assoc, Nat.mul_comm p.val, Nat.mul_add_div (Nat.mul_pos hR hR),
      Nat.div_eq_of_lt hlt, add_zero]
  have hmod : childIdx q h p.val i.val j.val % ((Round.shp q).R h * (Round.shp q).R h) =
      i.val * (Round.shp q).R h + j.val := by
    rw [childIdx, add_assoc, Nat.mul_comm p.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hi : (i.val * (Round.shp q).R h + j.val) / (Round.shp q).R h = i.val := by
    rw [Nat.mul_comm i.val, Nat.mul_add_div hR, Nat.div_eq_of_lt j.isLt, add_zero]
  have hj : (i.val * (Round.shp q).R h + j.val) % (Round.shp q).R h = j.val := by
    rw [Nat.mul_comm i.val, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [nodeAt.eq_2]
  dsimp only
  rw [nodeAt_congr x rfl _ hdh (k' := p) hdiv]
  exact congrArg _ (Prod.ext (Fin.ext (by dsimp only; rw [hmod, hi]))
    (Fin.ext (by dsimp only; rw [hmod, hj])))

/-- **The bases of a program**, listed by depth. -/
noncomputable def seedsAt (x : Program q) : SeedLevels q := fun h p =>
  (nodeAt x (Depth.kk q - h.val) (h.val + 1) (by omega) p).1

/-- The bases below a matrix are those of the program. -/
lemma streeAt_seedsAt (x : Program q) : ∀ (h d : ℕ) (hdh : d + h = Depth.kk q + 1)
    (p : Fin (nodeCnt q d)), streeAt (seedsAt x) h d hdh p =
      Round.seedsOf (polyWalshFamC q) h (nodeAt x d h hdh p)
  | 0, _, _, _ => rfl
  | h + 1, d, hdh, p => by
    refine Prod.ext ?_ (funext fun c => ?_)
    · have hd : Depth.kk q - h = d := by omega
      have h1 := congrArg Prod.fst (nodeAt_congr x hd (by omega) hdh (k := ⟨p.val, by
        rw [hd]; exact p.isLt⟩) (k' := p) rfl)
      exact h1
    · exact (streeAt_seedsAt x h (d + 1) (by omega) _).trans
        (congrArg _ (nodeAt_child x hdh p c.1 c.2))

/-- The targets below a matrix are the matrices assembled from the leaves of the program. -/
lemma nodeTgtAt_asmTgtC (hq : 4095 ≤ q) (x : Program q) : ∀ (d h : ℕ)
    (hdh : d + h = Depth.kk q + 1) (p : Fin (nodeCnt q d)),
    nodeTgtAt hq (seedsAt x) (asmTgtC hq _ x) d h hdh p = asmTgtC hq h (nodeAt x d h hdh p)
  | 0, h, hdh, p => by
    obtain rfl : h = Depth.kk q + 1 := by omega
    rfl
  | d + 1, h, hdh, p => by
    have hd : Depth.kk q - h = d := by omega
    have hdh' : d + (h + 1) = Depth.kk q + 1 := by omega
    rw [nodeTgtAt.eq_2, nodeAt.eq_2, nodeTgtAt_asmTgtC hq x d (h + 1) hdh', ← tgt_asmTgtC hq]
    congr 2
    exact congrArg Prod.fst (nodeAt_congr x hd (by omega) hdh' rfl)

/-- We round all the leaves down. -/
lemma omAt_false : ∀ (h d : ℕ) (hdh : d + h = Depth.kk q + 1) (p : Fin (nodeCnt q d)),
    omAt (fun _ _ => false) h d hdh p = omF q h
  | 0, _, _, _ => rfl
  | h + 1, d, _, _ => funext fun _ => omAt_false h (d + 1) (by omega) _

/-- Every part of a program of the family is in the family. -/
lemma wfDesc_nodeAt {x : Program q} (hx : WFDesc (Depth.kk q + 1) x) : ∀ (d h : ℕ)
    (hdh : d + h = Depth.kk q + 1) (p : Fin (nodeCnt q d)), WFDesc h (nodeAt x d h hdh p)
  | 0, h, hdh, p => by
    obtain rfl : h = Depth.kk q + 1 := by omega
    exact hx
  | d + 1, h, hdh, p => by
    rw [nodeAt.eq_2]
    exact wfDesc_nodeAt hx d (h + 1) (by omega) _ _

/-- The data at every depth describe the program. -/
lemma genDC_nodeAt (hq : 4095 ≤ q) {x : Program q} (hx : WFDesc (Depth.kk q + 1) x) {d h : ℕ}
    (hdh : d + h = Depth.kk q + 1) (p : Fin (nodeCnt q d)) :
    genDC hq (Round.gS q) h (streeAt (seedsAt x) h d hdh p)
        (nodeTgtAt hq (seedsAt x) (asmTgtC hq _ x) d h hdh p)
        (omAt (fun _ _ => false) h d hdh p) = nodeAt x d h hdh p := by
  rw [streeAt_seedsAt, nodeTgtAt_asmTgtC, omAt_false]
  exact genDC_asmTgtC hq h _ (wfDesc_nodeAt hx d h hdh p)

/-! ### The encodings at every depth -/

/-- The entries of an array. -/
def elems : Val → List Val
  | .arr xs => xs
  | .int _ => []

@[simp] lemma elems_arr (xs : List Val) : elems (.arr xs) = xs := rfl

/-- The array of cells in the encoding of a program. -/
def gridV (v : Val) : Val := (elems v).getD 2 (.int 0)

/-- The encodings of the cells, row by row. -/
def expandV (v : Val) : List Val := (elems (gridV v)).flatMap elems

/-- The encodings of all parts at depth `d`. -/
def levelV (v : Val) : ℕ → List Val
  | 0 => [v]
  | d + 1 => (levelV v d).flatMap expandV

lemma gridV_valOfFDesc {h : ℕ} (y : Round.FDesc (polyWalshFamC q) (h + 1)) :
    gridV (valOfFDesc (h + 1) y) = .arr (List.ofFn fun i : Fin ((Round.shp q).R h) =>
      .arr (List.ofFn fun j : Fin ((Round.shp q).R h) => valOfFDesc h (y.2 (i, j)))) := by
  simp [gridV, valOfFDesc, valOfTriple, valOfFinVec, valOfList, List.map_ofFn, Function.comp_def]

lemma expandV_valOfFDesc {h : ℕ} (y : Round.FDesc (polyWalshFamC q) (h + 1)) :
    expandV (valOfFDesc (h + 1) y) = (List.ofFn fun i : Fin ((Round.shp q).R h) =>
      List.ofFn fun j : Fin ((Round.shp q).R h) => valOfFDesc h (y.2 (i, j))).flatten := by
  rw [expandV, gridV_valOfFDesc, elems_arr, List.flatMap_def, List.map_ofFn]
  rfl

/-- **Expanding the encodings depth by depth gives the parts of the program.** -/
theorem levelV_eq (x : Program q) : ∀ (d h : ℕ) (hdh : d + h = Depth.kk q + 1),
    levelV (valOfFDesc (Depth.kk q + 1) x) d =
      List.ofFn fun p : Fin (nodeCnt q d) => valOfFDesc h (nodeAt x d h hdh p)
  | 0, h, hdh => by
    obtain rfl : h = Depth.kk q + 1 := by omega
    rfl
  | d + 1, h, hdh => by
    obtain rfl : h = Depth.kk q - d := by omega
    have hd : d + (Depth.kk q - d + 1) = Depth.kk q + 1 := by omega
    set R := (Round.shp q).R (Depth.kk q - d)
    change _ = List.ofFn (n := nodeCnt q d * (R * R)) fun p => _
    rw [levelV, levelV_eq x d _ hd, List.flatMap_def, List.map_ofFn, List.ofFn_mul]
    congr 2
    funext p
    rw [Function.comp_apply, expandV_valOfFDesc, List.ofFn_mul]
    congr 2
    funext i
    congr 1
    funext j
    rw [← nodeAt_child x hd p i j]
    refine congrArg _ (nodeAt_congr x rfl _ _ ?_)
    simp only [childIdx]
    exact Nat.add_assoc _ _ _

/-- The encodings of the two bases of a matrix. -/
def seedV (v : Val) : Val := valOfPair ((elems v).getD 0 (.int 0)) ((elems v).getD 1 (.int 0))

/-- **The encoding of the bases of a program**, from the encodings at every depth. -/
theorem valOfSeedLevels_seedsAt (x : Program q) : valOfSeedLevels (seedsAt x) =
    valOfFinVec _root_.id fun d : Fin (Depth.kk q + 1) =>
      .arr ((levelV (valOfFDesc (Depth.kk q + 1) x) d.val).map seedV) := by
  unfold valOfSeedLevels
  congr 1
  funext d
  rw [levelV_eq x d.val (Depth.kk q - d.val + 1) (by omega), List.map_ofFn]
  simp only [valOfFinVec, valOfList, List.map_ofFn]
  congr 2
  funext p
  have hd : Depth.kk q - (Depth.kk q - d.val) = d.val := by omega
  have h : (seedsAt x ⟨Depth.kk q - d.val, by omega⟩ ⟨p.val, by rw [hd]; exact p.isLt⟩) =
      (nodeAt x d.val (Depth.kk q - d.val + 1) (by omega) p).1 :=
    congrArg Prod.fst (nodeAt_congr (d := Depth.kk q - (Depth.kk q - d.val)) (d' := d.val)
      (h := Depth.kk q - d.val + 1) x hd (by omega) (by omega) rfl)
  simp only [Function.comp_apply]
  rw [h]
  rfl

end Graded.Paper.SuppliedListMachine
