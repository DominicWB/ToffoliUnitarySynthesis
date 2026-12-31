import GradedSynthesis.Closures.SuppliedListMachine.Leaves
import GradedSynthesis.Closures.SuppliedListMachine.Loads
import GradedSynthesis.Closures.SuppliedListMachine.Nodes

/-!
# Unpacking a program on the bit machine

We read the encoding of a program of the family and write the data from which we calculate its
clean block: the bases for every depth and the matrices of all leaves. We also calculate the
schedule of the recursion and the table of irreducible polynomials that belong to `q`.

* `genLevel`: the encodings of all parts at a given depth;
* `genSeeds`: the bases for every depth;
* `leafMat`, `genLeafMats`: the matrices of the leaves;
* `genSchedule`, `genIrredTable`: the schedule and the table.
-/

set_option synthInstance.maxSize 1024

noncomputable section

namespace Graded.Paper.SuppliedListMachine

open CompileV3 BitWhile Algo.X

/-! ### Arrays inside an encoding -/

variable {Γ : GenCtx}

/-- The number of entries of an array. -/
def genLenElems {v : Γ.X → Val} (gv : Gen Γ v) : Gen Γ fun x => valOfNat (elems (v x)).length :=
  Gen.unaryOp .len _ (fun x => 2 * (v x).bitLen) gv
    (fun x env h => by cases hv : v x <;> simp [evalExpr, h, hv, valOfNat, elems])
    (fun x env h => by cases hv : v x <;> simp [evalExpr, h, hv] <;> omega)
    (Small.of_le_mul 2 gv.small fun _ => le_rfl)

/-- An entry of an array. -/
def genGetElems {v : Γ.X → Val} {i : Γ.X → ℕ} (gv : Gen Γ v) (gi : Gen Γ fun x => valOfNat (i x)) :
    Gen Γ fun x => (elems (v x)).getD (i x) (.int 0) :=
  Gen.binaryOp .get _ (fun x => 2 * (v x).bitLen + 2 * (valOfNat (i x)).bitLen) gv gi
    (fun x env h h' => by cases hv : v x <;> simp [evalExpr, h, h', hv, valOfNat, elems])
    (fun x env h h' => by cases hv : v x <;> simp [evalExpr, h, h', hv, valOfNat] <;> omega)
    (Small.add (Small.of_le_mul 2 gv.small fun _ => le_rfl)
      (Small.of_le_mul 2 gi.small fun _ => le_rfl))

private lemma bitLen_elems_le (v : Val) : ((elems v).map fun w => 1 + w.bitLen).sum ≤ v.bitLen := by
  cases v with
  | int z => simp [elems]
  | arr xs => rw [Val.bitLen_arr, elems_arr]; omega

/-- All entries of an array. -/
def genElems {v : Γ.X → Val} (gv : Gen Γ v) : Gen Γ fun x => .arr (elems (v x)) :=
  have hn : Small Γ fun x => (elems (v x)).length := Small.mono gv.small fun x => by
    refine le_trans ?_ (bitLen_elems_le (v x))
    simp
  .congr (.tabulate _ (fun x i => (elems (v x)).getD i.val (.int 0)) (genLenElems gv) hn
    (genGetElems (.liftFin gv) .finIdx)) fun x => by
      simp only [valOfFinVec, valOfList, List.map_id]
      congr 1
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]

/-! ### The encodings at every depth -/

private lemma bitLen_expandV_le (v : Val) :
    ((expandV v).map fun w => 1 + w.bitLen).sum ≤ v.bitLen := by
  have h1 : ∀ l : List Val, ((l.flatMap elems).map fun w => 1 + w.bitLen).sum ≤
      (l.map fun w => 1 + w.bitLen).sum := by
    intro l
    induction l with
    | nil => simp
    | cons w l ih =>
      have := bitLen_elems_le w
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      omega
  refine (h1 _).trans ?_
  unfold gridV
  by_cases h2 : 2 < (elems v).length
  · rw [List.getD_eq_getElem _ _ h2]
    refine (bitLen_elems_le _).trans (le_trans ?_ (bitLen_elems_le v))
    have := List.single_le_sum (l := (elems v).map fun w => 1 + w.bitLen) (by simp) _
      (List.mem_map_of_mem (List.getElem_mem h2))
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [elems]

private lemma bitLen_levelV_le (v : Val) : ∀ d : ℕ,
    (Val.arr (levelV v d)).bitLen ≤ v.bitLen + 2
  | 0 => by simp [levelV]; omega
  | d + 1 => by
    have h1 : ∀ l : List Val, ((l.flatMap expandV).map fun w => 1 + w.bitLen).sum ≤
        (l.map fun w => 1 + w.bitLen).sum := by
      intro l
      induction l with
      | nil => simp
      | cons w l ih =>
        have := bitLen_expandV_le w
        rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        omega
    have h2 := bitLen_levelV_le v d
    have h3 := h1 (levelV v d)
    rw [Val.bitLen_arr] at h2 ⊢
    rw [levelV]
    omega

/-- **The encodings of all parts at a given depth.** -/
def genLevel {v : Γ.X → Val} {d : Γ.X → ℕ} (hd : Small Γ d) (gv : Gen Γ v)
    (gd : Gen Γ fun x => valOfNat (d x)) : Gen Γ fun x => .arr (levelV (v x) (d x)) :=
  .scan d (fun x i => .arr (levelV (v x) i)) gd hd (.arr1 gv)
    (by
      obtain ⟨k, hk⟩ := Small.add gv.small (Small.const 2)
      exact ⟨k, fun x i _ => (bitLen_levelV_le (v x) i).trans (hk x)⟩)
    (.flatMapValArr (f := fun _ => expandV) .scanState
      (.flatMapValArr (f := fun _ => elems) (genElems (genGetElems .elemVal (.constNat 2)))
        (genElems .elemVal)))

/-! ### The data of a program -/

variable {q : Γ.X → ℕ} {p : ∀ x, Program (q x)}

/-- The numbers of qubits are bounded by the dimensions. -/
lemma small_q (hqS : Small Γ fun x => 2 ^ q x) : Small Γ q :=
  Small.mono hqS fun _ => Nat.lt_two_pow_self.le

/-- **The schedule of the recursion.** -/
def genSchedule (hqS : Small Γ fun x => 2 ^ q x) (hq : ∀ x, 4095 ≤ q x)
    (gq : Gen Γ fun x => valOfNat (q x)) : Gen Γ fun x => valOfSchedule (q x) :=
  .ofLoads 3 [⟨2, _, gq⟩] (progSchedule 2 1 3) (by norm_num) (by simp) (by simp)
    ⟨fun x => 200000 * (q x + 2) ^ 4, Small.mul (Small.const _)
      (Small.pow_const (Small.add (small_q hqS) (Small.const 2)) 4), fun x =>
      detSpec_weaken (progSchedule_spec 2 1 3 (q x) (hq x))
        (fun _ h => h _ (List.mem_cons_self ..))
        (fun _ _ _ h _ => h) fun _ _ => le_rfl⟩

/-- An entry of the schedule. -/
def genSched {f : Γ.X → Val} (hqS : Small Γ fun x => 2 ^ q x) (hq : ∀ x, 4095 ≤ q x)
    (gq : Gen Γ fun x => valOfNat (q x)) (i : ℕ)
    (hf : ∀ x, (elems (valOfSchedule (q x))).getD i (.int 0) = f x) : Gen Γ f :=
  .congr (genGetElems (genSchedule hqS hq gq) (.constNat i)) hf

/-- The number of levels of the recursion. -/
def genDepth (hqS : Small Γ fun x => 2 ^ q x) (hq : ∀ x, 4095 ≤ q x)
    (gq : Gen Γ fun x => valOfNat (q x)) : Gen Γ fun x => valOfNat (Depth.kk (q x) + 1) :=
  .addNat (genSched hqS hq gq 2 fun _ => rfl) (.constNat 1)

/-- The number of levels is polynomially bounded. -/
lemma small_depth (hqS : Small Γ fun x => 2 ^ q x) : Small Γ fun x => Depth.kk (q x) + 1 :=
  Small.mono (Small.add (small_q hqS) (Small.const 1)) fun x => kk_succ_le (q x)

/-- **The table of irreducible polynomials.** -/
def genIrredTable (hqS : Small Γ fun x => 2 ^ q x) (hq : ∀ x, 4095 ≤ q x)
    (gq : Gen Γ fun x => valOfNat (q x)) : Gen Γ fun x => valOfIrredTable (q x) :=
  .ofLoads 4 [⟨2, _, genSched hqS hq gq 7 fun _ => rfl⟩, ⟨3, _, genDepth hqS hq gq⟩]
    (progBuildIrredTable 2 3 1 4) (by norm_num) (by simp) (by simp)
    ⟨fun x => (q x + 2) * (66000 * (2 ^ q x) ^ 2 * (q x + 2) ^ 4 + 50 * (q x + 2) ^ 2) + 200, by
        have h1 := Small.add (small_q hqS) (Small.const 2)
        exact Small.add (Small.mul h1 (Small.add (Small.mul (Small.mul (Small.const _)
          (Small.pow_const hqS 2)) (Small.pow_const h1 4)) (Small.mul (Small.const _)
          (Small.pow_const h1 2)))) (Small.const _),
      fun x => detSpec_weaken (progBuildIrredTable_spec 2 3 1 4 (q x) (hq x)
        (Or.inl (by norm_num)) (Or.inl (by norm_num)))
        (fun _ h => ⟨h _ (List.mem_cons_self ..), h _ (List.mem_cons_of_mem _
          (List.mem_cons_self ..))⟩) (fun _ _ _ h _ => h) fun _ _ => by
          unfold costBuildIrredTable costFindIrredMask
          have h2 : 2 ^ (3 * q x / 2) ≤ (2 ^ q x) ^ 2 := by
            rw [← pow_mul]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)) _)) _⟩

/-- **The bases of a program**, for every depth. -/
def genSeeds (hqS : Small Γ fun x => 2 ^ q x) (hq : ∀ x, 4095 ≤ q x)
    (gq : Gen Γ fun x => valOfNat (q x)) (gp : Gen Γ fun x => valOfFDesc _ (p x)) :
    Gen Γ fun x => valOfSeedLevels (seedsAt (p x)) :=
  .congr (.tabulate (fun x => Depth.kk (q x) + 1)
    (fun x d => .arr ((levelV (valOfFDesc _ (p x)) d.val).map seedV))
    (genDepth hqS hq gq) (small_depth hqS)
    (.mapArr (f := fun _ => seedV)
      (genLevel (by
        obtain ⟨k, hk⟩ := small_depth hqS
        exact ⟨k, fun z => z.hi.le.trans (hk z.x)⟩) (.liftFin gp) .finIdx)
      (.pair (genGetElems .elemVal (.constNat 0)) (genGetElems .elemVal (.constNat 1)))))
    fun x => (valOfSeedLevels_seedsAt (p x)).symm

/-- The encodings of all leaves. -/
def genLeaves (hqS : Small Γ fun x => 2 ^ q x) (hq : ∀ x, 4095 ≤ q x)
    (gq : Gen Γ fun x => valOfNat (q x)) (gp : Gen Γ fun x => valOfFDesc _ (p x)) :
    Gen Γ fun x => valOfFinVec valOfBits fun k : Fin (nodeCnt (q x) (Depth.kk (q x) + 1)) =>
      nodeAt (p x) (Depth.kk (q x) + 1) 0 rfl k :=
  .congr (genLevel (small_depth hqS) gp (genDepth hqS hq gq)) fun x => by
    rw [levelV_eq (p x) _ 0 rfl]
    simp only [valOfFinVec, valOfList, List.map_ofFn]
    rfl

/-- **The matrix of a leaf**: its rounded coefficients on the grid. -/
def leafMat {q : ℕ} (p : Program q) (k : Fin (nodeCnt q (Depth.kk q + 1))) :
    DyadicMat (2 ^ Depth.bexp q) :=
  matOfList (2 ^ Depth.bexp q) (Round.gridExp q)
    (leafInts (show Bits (Fin (Round.KL q)) from nodeAt p (Depth.kk q + 1) 0 rfl k))

/-- **The matrices of all leaves.** -/
def genLeafMats (hqS : Small Γ fun x => 2 ^ q x) (hq : ∀ x, 4095 ≤ q x)
    (gq : Gen Γ fun x => valOfNat (q x)) (gp : Gen Γ fun x => valOfFDesc _ (p x)) :
    Gen Γ fun x => valOfFinVec valOfDyadicMat (leafMat (p x)) :=
  have hb : Small Γ fun x => 2 ^ Depth.bexp (q x) := Small.mono hqS fun x =>
    Nat.pow_le_pow_right (by norm_num) ((Nat.le_add_right _ _).trans (Depth.bexp_lt (hq x)))
  have hn : Small Γ fun x => nodeCnt (q x) (Depth.kk (q x) + 1) :=
    Small.mono (Small.length_of_arr (genLeaves hqS hq gq gp).small) fun x => by simp
  .congr (.tabulate _ (fun x k => valOfDyadicMat (leafMat (p x) k))
    (.congr (.lenArr (genLeaves hqS hq gq gp)) fun x => by simp) hn
    (genMatOfList (by obtain ⟨k, hk⟩ := hb; exact ⟨k, fun z => hk z.x⟩)
      (.liftFin (.congr (.natPow (.constNat 2) (genSched hqS hq gq 0 fun _ => rfl)
        (Small.mono (small_q hqS) fun x => ((Nat.le_add_right _ _).trans (Depth.bexp_lt (hq x)))))
        fun _ => rfl))
      (.liftFin (genSched (f := fun x => valOfNat (Round.gridExp (q x))) hqS hq gq 4 fun x =>
        congrArg valOfNat (gridExpC_eq (q x))))
      (genLeafInts (.congr (.getFinVec (enc := fun _ => valOfBits) (.liftFin
        (genLeaves hqS hq gq gp)) .finIdx fun z => z.hi) fun _ => rfl))))
    fun x => valOfFinVec_eq_id _ _

end Graded.Paper.SuppliedListMachine
