import GradedSynthesis.Closures.InducedMatchings.Packing
import GradedSynthesis.Closures.InducedMatchings.PolyTime

/-!
# The construction as one program with polynomial running time

`construct θ M h` is the result of the procedure of Appendix C: failure when `Q < C`, when
`h > Q ^ (1 - θ)`, or when fewer than `M` complete matchings of size `h` remain, and otherwise the
first `M` complete matchings with their orderings and control settings.

`progConstruct θ` is one deterministic program that computes it, and `progConstruct_runs` bounds
its bit cost by a fixed power of `M h + 2`. The exponent depends on `θ` only.
-/

namespace Graded.Paper.InducedMatchings

open Graded.BankDet Graded.BitWhile

attribute [local irreducible] lossNum rootExp gridBase sideNat gridDim binExp

/-- The result of the procedure on `(M, h)`: `none` reports failure. -/
noncomputable def construct (θ : ℚ) (M h : ℕ) : Option (PackedBank M h) :=
  if hc : (0 < sideNat θ (M * h) ∧ h ≤ 2 ^ binExp θ (M * h)) ∧ Admissible θ M h ∧
      M ≤ (allBlocks (gridBase θ) (gridDim θ (M * h)) (sideNat θ (M * h))
        (2 ^ binExp θ (M * h)) h).length then
    some (mkDetPackedBank hc.1.2 (bankOfBlocks (gridBase θ) (gridDim θ (M * h)) (sideNat θ (M * h))
      (2 ^ binExp θ (M * h)) M h hc.1.1))
  else none

/-- The output word of the procedure: the empty array reports failure, and a success is reported
by the encoding of the bank, which is never empty. -/
def outVal {M h : ℕ} : Option (PackedBank M h) → Val
  | none => .arr []
  | some b => bankVal b

/-- The output word determines the result. -/
theorem outVal_injective {M h : ℕ} : Function.Injective (outVal (M := M) (h := h)) := by
  intro r s hrs
  cases r with
  | none => cases s with
    | none => rfl
    | some b => simp [outVal, bankVal] at hrs
  | some b => cases s with
    | none => simp [outVal, bankVal] at hrs
    | some b' => rw [bankVal_inj hrs]

/-! ### Computing the prescribed number of vertices -/

/-- Expressions for the two components of the repeated squaring `sqIter`. -/
def sqE (eN eV : Expr) : ℕ → Expr × Expr
  | 0 => (eV, .const ((1 : ℕ) : ℤ))
  | j + 1 =>
    (.add (.mul (sqE eN eV j).1 (sqE eN eV j).1) (.mul (.mul (sqE eN eV j).2 (sqE eN eV j).2) eN),
      .mul (.const ((2 : ℕ) : ℤ)) (.mul (sqE eN eV j).1 (sqE eN eV j).2))

/-- The expression for the test `rootTest`. -/
def testE (eN eV eT : Expr) (j : ℕ) : Expr :=
  .mul (.le eT (sqE eN eV j).1)
    (.le (.add (.mul (.mul (sqE eN eV j).2 (sqE eN eV j).2) eN)
        (.mul (.const ((2 : ℕ) : ℤ)) (.mul (sqE eN eV j).1 eT)))
      (.add (.mul (sqE eN eV j).1 (sqE eN eV j).1) (.mul eT eT)))

section Expressions

variable {I : ℕ → ℕ → Prop} {S : ℕ → ℕ → (ℕ → Val) → Prop} {eN eV eT : Expr} {n v T : ℕ → ℕ → ℕ}

lemma evals_sqE (hN : Evals I S eN n) (hV : Evals I S eV v) : ∀ j,
    Evals I S (sqE eN eV j).1 (fun M h => (sqIter (n M h) (v M h) j).1) ∧
    Evals I S (sqE eN eV j).2 (fun M h => (sqIter (n M h) (v M h) j).2)
  | 0 => ⟨hV, Evals.const 1⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := evals_sqE hN hV j
    exact ⟨(h1.mul h1).add ((h2.mul h2).mul hN), (Evals.const 2).mul (h1.mul h2)⟩

lemma rootTest_iff_add (n v j T : ℕ) : rootTest n v j T ↔ T ≤ (sqIter n v j).1 ∧
    (sqIter n v j).2 * (sqIter n v j).2 * n + 2 * ((sqIter n v j).1 * T) ≤
      (sqIter n v j).1 * (sqIter n v j).1 + T * T := by
  unfold rootTest
  refine and_congr_right fun hT => ?_
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hT
  have h1 : (T + c) * (T + c) + T * T = c * c + 2 * ((T + c) * T) := by ring
  rw [hc, Nat.add_sub_cancel_left, h1]
  omega

lemma evals_testE (hN : Evals I S eN n) (hV : Evals I S eV v) (hT : Evals I S eT T) (j : ℕ) :
    Evals I S (testE eN eV eT j)
      (fun M h => if rootTest (n M h) (v M h) j (T M h) then 1 else 0) := by
  obtain ⟨h1, h2⟩ := evals_sqE hN hV j
  have h3 := (hT.le h1).and
    ((((h2.mul h2).mul hN).add ((Evals.const 2).mul (h1.mul hT))).le ((h1.mul h1).add (hT.mul hT)))
  exact h3.congr fun M h _ => by simp only [rootTest_iff_add]

end Expressions

/-- Computes `R` in register `4` from `M` in register `2` and `h` in register `3`. -/
def progSide (θ : ℚ) : DetProg :=
  .seq (.assign 17 (.mul (.var 2) (.var 3)))
    (.seq (.assign 18 (.const ((2 : ℕ) : ℤ)))
      (.seq (progCeilRoot 17 18 19 30)
        (.seq (.assign 20 (powE (.var 17) (lossNum θ)))
          (.seq (.assign 21 (.const ((2 ^ rootExp θ : ℕ) : ℤ)))
            (.seq (progCeilRoot 20 21 22 30)
              (.assign 4 (.sub (.add (.var 19) (.var 22))
                (testE (.var 17) (.sub (.add (.var 19) (.var 22)) (.const ((1 : ℕ) : ℤ))) (.var 20)
                  (rootExp θ)))))))))

lemma progCeilRoot_mods_subset (nReg qReg dst base : ℕ) :
    (progCeilRoot nReg qReg dst base).mods ⊆ insert dst (Finset.Ico base (base + 9)) := by
  intro r hr
  rcases progCeilRoot_mods nReg qReg dst base r hr with rfl | h
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_Ico.2 h)

lemma one_le_ceilRoot {n q : ℕ} (hq : 1 ≤ q) (hn : 0 < n) : 1 ≤ ceilRoot n q := by
  by_contra h0
  have h2 := le_ceilRoot_pow (n := n) hq
  rw [show ceilRoot n q = 0 by omega, zero_pow (by omega)] at h2
  omega

lemma sideNat_eq_sub (θ : ℚ) (n : ℕ) : sideNat θ n = ceilRoot n 2 +
      ceilRoot (n ^ lossNum θ) (2 ^ rootExp θ) -
    if rootTest n (ceilRoot n 2 + ceilRoot (n ^ lossNum θ) (2 ^ rootExp θ) - 1) (rootExp θ)
      (n ^ lossNum θ) then 1 else 0 := by
  unfold sideNat rootSum
  split_ifs <;> rfl

theorem progSide_polyTime (θ : ℚ) {I : ℕ → ℕ → Prop} (hI : ∀ M h, I M h → 0 < M ∧ 0 < h) :
    PolyTime I (progSide θ) (Regs fun M h => [(2, valOfNat M), (3, valOfNat h)])
      (Regs fun M h => [(4, valOfNat (sideNat θ (M * h))), (2, valOfNat M), (3, valOfNat h)]) := by
  have hbM : PolyBound I (fun M _ => M) :=
    PolyBound.prod.mono fun M h hi => Nat.le_mul_of_pos_right M (hI M h hi).2
  have hbh : PolyBound I (fun _ h => h) :=
    PolyBound.prod.mono fun M h hi => Nat.le_mul_of_pos_left h (hI M h hi).1
  have hbu : PolyBound I (fun M h => ceilRoot (M * h) 2) :=
    PolyBound.prod.mono fun M h _ => ceilRoot_le (by norm_num)
  have hbt : PolyBound I (fun M h => ceilRoot ((M * h) ^ lossNum θ) (2 ^ rootExp θ)) :=
    (PolyBound.prod.pow _).mono fun M h _ => ceilRoot_le Nat.one_le_two_pow
  have hbT : PolyBound I (fun M h => (M * h) ^ lossNum θ) := PolyBound.prod.pow _
  unfold progSide
  refine PolyTime.seq (PolyTime.assign (f := fun M h => M * h)
    ((Evals.var (fun M h env _ hS => hS.get (by simp)) hbM).mul
      (Evals.var (fun M h env _ hS => hS.get (by simp)) hbh)) (by simp)) ?_
  refine PolyTime.seq (PolyTime.assign (Evals.const 2) (by simp)) ?_
  refine PolyTime.seq (PolyTime.call (progCeilRoot_mods_subset 17 18 19 30) (by simp)
    (N := fun M h => [(19, valOfNat (ceilRoot (M * h) 2))])
    (c := fun M h => costCeilRoot (M * h) 2) (by unfold costCeilRoot; poly_bound)
    (fun M h _ => ⟨_, _, progCeilRoot_spec 17 18 19 30 (M * h) 2 (Or.inl (by norm_num)) (by norm_num),
      fun env he => ⟨he.get (by simp), he.get (by simp)⟩,
      fun env env' _ hp => by simpa [Regs] using hp⟩)) ?_
  refine PolyTime.seq (PolyTime.assign (f := fun M h => (M * h) ^ lossNum θ)
    ((Evals.var (f := fun M h => M * h) (fun M h env _ hS => hS.get (by simp)) PolyBound.prod).pow _)
    (by simp)) ?_
  refine PolyTime.seq (PolyTime.assign (Evals.const (2 ^ rootExp θ)) (by simp)) ?_
  refine PolyTime.seq (PolyTime.call (progCeilRoot_mods_subset 20 21 22 30) (by simp)
    (N := fun M h => [(22, valOfNat (ceilRoot ((M * h) ^ lossNum θ) (2 ^ rootExp θ)))])
    (c := fun M h => costCeilRoot ((M * h) ^ lossNum θ) (2 ^ rootExp θ))
    (by unfold costCeilRoot; poly_bound)
    (fun M h _ => ⟨_, _, progCeilRoot_spec 20 21 22 30 ((M * h) ^ lossNum θ) (2 ^ rootExp θ)
      (Or.inl (by norm_num)) Nat.one_le_two_pow,
      fun env he => ⟨he.get (by simp), he.get (by simp)⟩,
      fun env env' _ hp => by simpa [Regs] using hp⟩)) ?_
  refine PolyTime.weaken (PolyTime.assign (f := fun M h => sideNat θ (M * h)) ?_ (by simp))
    (fun _ _ _ _ h => h) (fun M h env _ hS => ?_)
  · have hu := Evals.var (I := I) (S := Regs fun M h =>
        [(22, valOfNat (ceilRoot ((M * h) ^ lossNum θ) (2 ^ rootExp θ)))] ++
          ((21, valOfNat (2 ^ rootExp θ)) :: (20, valOfNat ((M * h) ^ lossNum θ)) ::
            ([(19, valOfNat (ceilRoot (M * h) 2))] ++
              [(18, valOfNat 2), (17, valOfNat (M * h)), (2, valOfNat M), (3, valOfNat h)])))
      (r := 19) (fun M h env _ hS => hS.get (by simp)) hbu
    have ht := Evals.var (I := I) (S := Regs fun M h =>
        [(22, valOfNat (ceilRoot ((M * h) ^ lossNum θ) (2 ^ rootExp θ)))] ++
          ((21, valOfNat (2 ^ rootExp θ)) :: (20, valOfNat ((M * h) ^ lossNum θ)) ::
            ([(19, valOfNat (ceilRoot (M * h) 2))] ++
              [(18, valOfNat 2), (17, valOfNat (M * h)), (2, valOfNat M), (3, valOfNat h)])))
      (r := 22) (fun M h env _ hS => hS.get (by simp)) hbt
    have hpos : ∀ M h, I M h →
        1 ≤ ceilRoot (M * h) 2 + ceilRoot ((M * h) ^ lossNum θ) (2 ^ rootExp θ) := fun M h hi =>
      le_trans (one_le_ceilRoot (by norm_num) (Nat.mul_pos (hI M h hi).1 (hI M h hi).2))
        (Nat.le_add_right _ _)
    refine ((hu.add ht).sub (evals_testE
      (Evals.var (r := 17) (f := fun M h => M * h) (fun M h env _ hS => hS.get (by simp))
        PolyBound.prod)
      ((hu.add ht).sub (Evals.const 1) hpos)
      (Evals.var (r := 20) (f := fun M h => (M * h) ^ lossNum θ)
        (fun M h env _ hS => hS.get (by simp)) hbT) (rootExp θ)) ?_).congr ?_
    · intro M h hi
      have := hpos M h hi
      split_ifs <;> omega
    · intro M h _; exact (sideNat_eq_sub θ (M * h)).symm
  · intro p hp
    apply hS p
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp

/-! ### Assembling the output word -/

/-- The expression for the output word of a success. -/
def packE : Expr :=
  .push (.push (.push (.push (.push (.push (.push .emptyArr (.var 4)) (.var 6)) (.var 10)) (.var 11))
    (.var 12)) (.var 13)) (.var 14)

lemma pack_spec (v₁ v₂ v₃ v₄ v₅ v₆ v₇ : Val) (s : ℕ) (hs : 1 ≤ s) (h₁ : v₁.bitLen ≤ s)
    (h₂ : v₂.bitLen ≤ s) (h₃ : v₃.bitLen ≤ s) (h₄ : v₄.bitLen ≤ s) (h₅ : v₅.bitLen ≤ s)
    (h₆ : v₆.bitLen ≤ s) (h₇ : v₇.bitLen ≤ s) :
    DetSpec (.assign 1 packE)
      (fun env => env 4 = v₁ ∧ env 6 = v₂ ∧ env 10 = v₃ ∧ env 11 = v₄ ∧ env 12 = v₅ ∧
        env 13 = v₆ ∧ env 14 = v₇)
      (fun _ env' => env' 1 = .arr [v₁, v₂, v₃, v₄, v₅, v₆, v₇]) (fun _ => 200 * s) := by
  refine detSpec_weaken (detSpec_assign 1 packE _) (fun _ h => h) ?_ ?_
  · rintro env env' ⟨e1, e2, e3, e4, e5, e6, e7⟩ rfl -
    simp [packE, evalExpr, e1, e2, e3, e4, e5, e6, e7]
  · rintro env ⟨e1, e2, e3, e4, e5, e6, e7⟩
    simp only [packE, evalExpr, e1, e2, e3, e4, e5, e6, e7, Val.bitLen_arr, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-! ### The whole program -/

/-- The expression for the two tests at the start of the procedure. -/
def guardE (θ : ℚ) : Expr :=
  .mul (.le (.const ((gridBase θ ^ 2 : ℕ) : ℤ)) (.mul (.var 2) (.var 3)))
    (.le (powE (.var 3) (2 * θ.den)) (powE (.mul (.var 2) (.var 3)) (θ.den - θ.num.natAbs)))

/-- The part of the program after the two tests. -/
def progBody (θ : ℚ) : DetProg :=
  .seq (progSide θ)
    (.seq (progChooseA (gridBase θ) 4 5 16)
      (.seq (progChooseK (xiNum θ) (xiDen θ) 4 6 7 16)
        (.seq (progBuildPts (gridBase θ) 5 4 8 16)
          (.seq (progGreedyColorLeft 5 4 8 9 16)
            (.seq (progAllBlocks (gridBase θ) 2 3 5 4 7 8 9 10 16)
              (.ite (.le (.var 2) (.len (.var 10)))
                (.seq (progBuildRouting 2 3 4 6 7 10 11 12 13 14 16) (.assign 1 packE))
                (.assign 1 .emptyArr)))))))

/-- The program of Appendix C: it reads `(M, h)` and writes the output word of `construct θ M h`. -/
def progConstruct (θ : ℚ) : DetProg :=
  .seq (.assign 2 (.get (.var 0) (.const 0)))
    (.seq (.assign 3 (.get (.var 0) (.const 1)))
      (.ite (guardE θ) (progBody θ) (.assign 1 .emptyArr)))

/-- The array of the first `M` complete matchings has polynomial size. -/
lemma bitLen_blocks_le {C a R B M h : ℕ} (hR0 : 0 < R) (hh : 0 < h) :
    (valOfList (valOfList valOfEdge) ((allBlocks C a R B h).take M)).bitLen ≤
      1 + M * (2 + h * (2 * R + 8)) := by
  set M' := min M (allBlocks C a R B h).length
  have h0 : (allBlocks C a R B h).take M = (allBlocks C a R B h).take M' := by
    rw [List.take_eq_take_iff]; simp [M']
  rw [h0, valOfList_take_allBlocks_eq_bankOfBlocks hR0 hh (min_le_right _ _)]
  have h1 := bitLen_valOfFinVec_le
    (enc := fun row : Fin h → Fin R × Fin R => valOfFinVec valOfEdge row)
    (f := bankOfBlocks C a R B M' h hR0) (B := 1 + h * (2 * R + 8)) (fun x => by
      have h2 := bitLen_valOfFinVec_le (enc := valOfEdge) (f := bankOfBlocks C a R B M' h hR0 x)
        (B := 2 * R + 7) (fun j => le_trans (bitLen_valOfEdge_le _)
          (by have := nat_size_le_self' R; omega))
      simpa only [show 1 + (2 * R + 7) = 2 * R + 8 by omega] using h2)
  refine h1.trans ?_
  rw [show 1 + (1 + h * (2 * R + 8)) = 2 + h * (2 * R + 8) by omega]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_left _ _)) _

section Bounds

variable {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
include hθ0 hθ1

/-- The instances that pass the two tests at the start. -/
private abbrev Passes (θ : ℚ) (M h : ℕ) : Prop := (0 < M ∧ 0 < h) ∧ Admissible θ M h

omit hθ0 hθ1 in
private lemma polyBound_side : PolyBound (Passes θ) (fun M h => sideNat θ (M * h)) :=
  ((PolyBound.const 2).mul PolyBound.prod |>.add (PolyBound.const 1)).mono fun M h hi => by
    rw [sideNat_eq_side θ hi.1.1 hi.1.2]; exact side_le_nat θ hi.1.1 hi.1.2

omit hθ0 hθ1 in
private lemma polyBound_dim : PolyBound (Passes θ) (fun M h => gridDim θ (M * h)) :=
  polyBound_side.mono fun _ _ _ => by unfold gridDim; exact leastLe_le _ _

private lemma polyBound_bins : PolyBound (Passes θ) (fun M h => 2 ^ binExp θ (M * h)) := by
  refine ((PolyBound.const 2).mul (polyBound_side (θ := θ))).mono fun M h hi => ?_
  obtain ⟨hR2, -⟩ := parameters_of_admissible hθ0 hθ1 hi.1.1 hi.1.2 hi.2
  have hpξ : 0 < xiNum θ := xiNum_pos hθ0
  have hpqξ : xiNum θ < xiDen θ := by
    have := xiNum_lt_den hθ0 hθ1
    unfold xiDen; omega
  obtain ⟨_, hk_hi⟩ := chooseK_bounds hpξ hpqξ hR2
  have hR1 : (1 : ℝ) ≤ sideNat θ (M * h) := by exact_mod_cast le_trans (by norm_num) hR2
  have hpow : (sideNat θ (M * h) : ℝ) ^ (1 - (xiNum θ : ℝ) / (xiDen θ : ℝ)) ≤
      (sideNat θ (M * h) : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by
      have : 0 ≤ (xiNum θ : ℝ) / (xiDen θ : ℝ) := by positivity
      linarith)
  rw [Real.rpow_one] at hpow
  have hreal : ((2 ^ binExp θ (M * h) : ℕ) : ℝ) ≤ ((2 * sideNat θ (M * h) : ℕ) : ℝ) := by
    unfold binExp; push_cast; linarith
  exact_mod_cast hreal

private lemma polyBound_binExp : PolyBound (Passes θ) (fun M h => binExp θ (M * h)) :=
  (polyBound_bins hθ0 hθ1).mono fun _ _ _ => Nat.lt_two_pow_self.le

private lemma polyBound_classes : PolyBound (Passes θ)
    (fun M h => (2 * gridBase θ) ^ gridDim θ (M * h) * 24 ^ gridDim θ (M * h)) := by
  refine (((PolyBound.const (gridBase θ)).mul (polyBound_side (θ := θ))).pow 2).mono
    fun M h hi => ?_
  obtain ⟨-, -, hlt, -⟩ := parameters_of_admissible hθ0 hθ1 hi.1.1 hi.1.2 hi.2
  have h48 : 2 * gridBase θ * 24 ≤ gridBase θ * gridBase θ := by
    have := two_pow_twentyFive_le_gridBase hθ0 hθ1
    have h1 : 48 ≤ gridBase θ := le_trans (by norm_num) this
    calc 2 * gridBase θ * 24 = 48 * gridBase θ := by ring
      _ ≤ gridBase θ * gridBase θ := Nat.mul_le_mul_right _ h1
  calc (2 * gridBase θ) ^ gridDim θ (M * h) * 24 ^ gridDim θ (M * h)
      = (2 * gridBase θ * 24) ^ gridDim θ (M * h) := (mul_pow _ _ _).symm
    _ ≤ (gridBase θ * gridBase θ) ^ gridDim θ (M * h) := Nat.pow_le_pow_left h48 _
    _ = (gridBase θ ^ gridDim θ (M * h)) ^ 2 := by rw [mul_pow, sq]
    _ ≤ (gridBase θ * sideNat θ (M * h)) ^ 2 := Nat.pow_le_pow_left hlt.le 2

end Bounds

/-- The registers before the routing instructions are computed. -/
private abbrev bodyRegs (θ : ℚ) (M h : ℕ) : List (ℕ × Val) :=
  [(10, valOfList (valOfList valOfEdge) ((allBlocks (gridBase θ) (gridDim θ (M * h))
      (sideNat θ (M * h)) (2 ^ binExp θ (M * h)) h).take M)),
    (6, valOfNat (binExp θ (M * h))), (7, valOfNat (2 ^ binExp θ (M * h))),
    (4, valOfNat (sideNat θ (M * h))), (2, valOfNat M), (3, valOfNat h)]

/-- Routing instructions and output word, once `M` complete matchings are known to remain. -/
private lemma success_polyTime {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    PolyTime (fun M h => Passes θ M h ∧ M ≤ (allBlocks (gridBase θ) (gridDim θ (M * h))
        (sideNat θ (M * h)) (2 ^ binExp θ (M * h)) h).length)
      (.seq (progBuildRouting 2 3 4 6 7 10 11 12 13 14 16) (.assign 1 packE))
      (Regs (bodyRegs θ)) (fun M h env => env 1 = outVal (construct θ M h)) := by
  have hbM : PolyBound (Passes θ) (fun M _ => M) :=
    PolyBound.prod.mono fun M h hi => Nat.le_mul_of_pos_right M hi.1.2
  have hbh : PolyBound (Passes θ) (fun _ h => h) :=
    PolyBound.prod.mono fun M h hi => Nat.le_mul_of_pos_left h hi.1.1
  have hbR := polyBound_side (θ := θ)
  have hbB := polyBound_bins hθ0 hθ1
  have hbk := polyBound_binExp hθ0 hθ1
  let s : ℕ → ℕ → ℕ := fun M h =>
    (sideNat θ (M * h) + 2) + (binExp θ (M * h) + 2) +
      (1 + M * (2 + h * (2 * sideNat θ (M * h) + 8))) +
      (1 + M * (1 + 8 * (binExp θ (M * h) + 1) * 2 ^ binExp θ (M * h))) +
      (1 + M * (1 + (1 + 4 * sideNat θ (M * h))))
  let c : ℕ → ℕ → ℕ := fun M h =>
    1 + 45000 * (M + 2) ^ 2 * (h + 2) ^ 2 * (sideNat θ (M * h) + 2) ^ 3 *
      (2 ^ binExp θ (M * h) + 2) ^ 3 * (binExp θ (M * h) + 2) ^ 2 + 200 * s M h
  have hc : PolyBound (Passes θ) c := by
    simp only [c, s]
    poly_bound
  obtain ⟨d, hd⟩ := hc
  refine ⟨d, fun M h hi => ?_⟩
  obtain ⟨⟨⟨hM, hh⟩, hadm⟩, hlen⟩ := hi
  obtain ⟨hR2, -, -, hh2k, -, -⟩ := parameters_of_admissible hθ0 hθ1 hM hh hadm
  have hRpos : 0 < sideNat θ (M * h) := by omega
  have hcon : construct θ M h = some (mkDetPackedBank hh2k (bankOfBlocks (gridBase θ)
      (gridDim θ (M * h)) (sideNat θ (M * h)) (2 ^ binExp θ (M * h)) M h hRpos)) := by
    unfold construct
    rw [dif_pos ⟨⟨hRpos, hh2k⟩, hadm, hlen⟩]
  set m := bankOfBlocks (gridBase θ) (gridDim θ (M * h)) (sideNat θ (M * h))
    (2 ^ binExp θ (M * h)) M h hRpos
  have h10 := valOfList_take_allBlocks_eq_bankOfBlocks hRpos hh hlen
  have hb10 := bitLen_blocks_le (C := gridBase θ) (a := gridDim θ (M * h))
    (B := 2 ^ binExp θ (M * h)) (M := M) hRpos hh
  rw [h10] at hb10
  have hbSw : ∀ f : Fin M → Bank.SwI (binExp θ (M * h)) → Bool,
      (valOfFinVec (valOfSwI (binExp θ (M * h))) f).bitLen ≤ s M h := fun f =>
    (bitLen_valOfFinVec_le fun x => bitLen_valOfSwI_le _ (f x)).trans (by simp only [s]; omega)
  have hbEn : ∀ f : Fin M → Fin (sideNat θ (M * h)) → Bool,
      (valOfFinVec valOfBits f).bitLen ≤ s M h := fun f =>
    (bitLen_valOfFinVec_le fun x => bitLen_valOfBits_le (f x)).trans (by simp only [s]; omega)
  have hpack := pack_spec (valOfNat (sideNat θ (M * h))) (valOfNat (binExp θ (M * h)))
    (valOfFinVec (fun row : Fin h → Fin (sideNat θ (M * h)) × Fin (sideNat θ (M * h)) =>
      valOfFinVec valOfEdge row) m)
    (valOfFinVec (valOfSwI _) (mkDetPackedBank hh2k m).swL)
    (valOfFinVec (valOfSwI _) (mkDetPackedBank hh2k m).swR)
    (valOfFinVec valOfBits (mkDetPackedBank hh2k m).enL)
    (valOfFinVec valOfBits (mkDetPackedBank hh2k m).enR) (s M h)
    (by simp only [s]; omega)
    (by have := nat_size_le_self' (sideNat θ (M * h)); simp only [s, bitLen_valOfNat]; omega)
    (by have := nat_size_le_self' (binExp θ (M * h)); simp only [s, bitLen_valOfNat]; omega)
    (hb10.trans (by simp only [s]; omega)) (hbSw _) (hbSw _) (hbEn _) (hbEn _)
  refine detSpec_seq (detSpec_weaken (progBuildRouting_spec 2 3 4 6 7 10 11 12 13 14 16
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hh2k m) ?_
      (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)) hpack ?_ ?_ ?_
  · intro env he
    exact ⟨he.get (by simp), he.get (by simp), he.get (by simp), he.get (by simp),
      he.get (by simp), (he.get (by simp)).trans h10⟩
  · intro env env₁ he hO hfr
    have hfr' := frame_of_mods_finset4 (progBuildRouting_mods 2 3 4 6 7 10 11 12 13 14 16) hfr
    exact ⟨by rw [hfr' 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact he.get (by simp),
      by rw [hfr' 6 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact he.get (by simp),
      by rw [hfr' 10 (by omega) (by omega) (by omega) (by omega) (by omega)]
         exact (he.get (by simp)).trans h10,
      hO.1, hO.2.1, hO.2.2.1, hO.2.2.2⟩
  · intro env env₁ env₂ _ _ hp _ _
    show env₂ 1 = outVal (construct θ M h)
    rw [hp, hcon]; rfl
  · intro _ _ _ _ _; exact hd M h ⟨⟨hM, hh⟩, hadm⟩

/-- The part of the program after the two tests computes `construct θ M h`. -/
private lemma progBody_polyTime {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    PolyTime (Passes θ) (progBody θ) (Regs fun M h => [(2, valOfNat M), (3, valOfNat h)])
      (fun M h env => env 1 = outVal (construct θ M h)) := by
  have hbM : PolyBound (Passes θ) (fun M _ => M) :=
    PolyBound.prod.mono fun M h hi => Nat.le_mul_of_pos_right M hi.1.2
  have hbh : PolyBound (Passes θ) (fun _ h => h) :=
    PolyBound.prod.mono fun M h hi => Nat.le_mul_of_pos_left h hi.1.1
  have hbR := polyBound_side (θ := θ)
  have hba := polyBound_dim (θ := θ)
  have hbB := polyBound_bins hθ0 hθ1
  have hbk := polyBound_binExp hθ0 hθ1
  have hbc := polyBound_classes hθ0 hθ1
  have hC2 : 2 ≤ gridBase θ := le_trans (by norm_num) (two_pow_twentyFive_le_gridBase hθ0 hθ1)
  have hC0 : 0 < gridBase θ := gridBase_pos θ
  have hpξ : 0 < xiNum θ := xiNum_pos hθ0
  have hpqξ : xiNum θ < xiDen θ := by
    have := xiNum_lt_den hθ0 hθ1
    unfold xiDen; omega
  have hpar := fun M h (hi : Passes θ M h) =>
    parameters_of_admissible hθ0 hθ1 hi.1.1 hi.1.2 hi.2
  unfold progBody
  refine PolyTime.seq (progSide_polyTime θ fun _ _ hi => hi.1) ?_
  refine PolyTime.seq (PolyTime.call (progChooseA_mods (gridBase θ) 4 5 16) (by simp)
    (N := fun M h => [(5, valOfNat (gridDim θ (M * h)))])
    (c := fun M h => (sideNat θ (M * h) + 2) * (4 * ((sideNat θ (M * h)).size + 3) *
      ((gridBase θ).size + 3) + 12 * (sideNat θ (M * h)).size + 40)) (by poly_bound)
    (fun M h hi => ⟨_, _, progChooseA_spec (gridBase θ) 4 5 16 hC2 (by omega) (by omega) (by omega)
      (hpar M h hi).1, fun env he => he.get (by simp),
      fun env env' _ hp => by simpa [Regs, gridDim] using hp⟩)) ?_
  refine PolyTime.seq (PolyTime.call (progChooseK_mods (xiNum θ) (xiDen θ) 4 6 7 16) (by simp)
    (N := fun M h => [(6, valOfNat (binExp θ (M * h))), (7, valOfNat (2 ^ binExp θ (M * h)))])
    (c := fun M h => 50 * (xiDen θ + 2) ^ 2 * (sideNat θ (M * h) + 2) *
      ((sideNat θ (M * h)).size + 4) ^ 2) (by poly_bound)
    (fun M h hi => ⟨_, _, progChooseK_spec (xiNum θ) (xiDen θ) 4 6 7 16 hpξ hpqξ (by omega)
      (by omega) (by omega) (by omega) (hpar M h hi).1, fun env he => he.get (by simp),
      fun env env' _ hp => by simpa [Regs, binExp] using hp⟩)) ?_
  refine PolyTime.seq (PolyTime.call (progBuildPts_mods (gridBase θ) 5 4 8 16) (by simp)
    (N := fun M h => [(8, valOfPts (gridBase θ) (gridDim θ (M * h)) (sideNat θ (M * h)))])
    (c := fun M h => 45 * (gridDim θ (M * h) + 2) ^ 2 * (sideNat θ (M * h) + 2) ^ 2 *
      (gridBase θ + 2)) (by poly_bound)
    (fun M h _ => ⟨_, _, progBuildPts_spec (gridBase θ) 5 4 8 16 hC0 (by omega) (by omega)
      (by omega) (by omega) (by omega) (gridDim θ (M * h)) (sideNat θ (M * h)),
      fun env he => ⟨he.get (by simp), he.get (by simp)⟩,
      fun env env' _ hp => by simpa [Regs] using hp⟩)) ?_
  refine PolyTime.seq (PolyTime.call (progGreedyColorLeft_mods 5 4 8 9 16) (by simp)
    (N := fun M h => [(9, valOfList valOfNat (greedyColorLeftList (gridBase θ) (gridDim θ (M * h))
      (sideNat θ (M * h))))])
    (c := fun M h => 80 * (gridDim θ (M * h) + 2) ^ 2 * (sideNat θ (M * h) + 2) ^ 5 *
      (gridBase θ + 2) ^ 2) (by poly_bound)
    (fun M h _ => ⟨_, _, progGreedyColorLeft_spec (gridBase θ) 5 4 8 9 16 hC0 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (gridDim θ (M * h)) (sideNat θ (M * h)),
      fun env he => ⟨he.get (by simp), he.get (by simp), he.get (by simp)⟩,
      fun env env' _ hp => by simpa [Regs] using hp⟩)) ?_
  refine PolyTime.seq (PolyTime.call (progAllBlocks_mods (gridBase θ) 2 3 5 4 7 8 9 10 16) (by simp)
    (N := fun M h => [(10, valOfList (valOfList valOfEdge) ((allBlocks (gridBase θ)
      (gridDim θ (M * h)) (sideNat θ (M * h)) (2 ^ binExp θ (M * h)) h).take M))])
    (c := fun M h => 1200 * ((2 * gridBase θ) ^ gridDim θ (M * h) * 24 ^ gridDim θ (M * h) + 2) *
      (gridDim θ (M * h) + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (sideNat θ (M * h) + 2) ^ 6 *
      (2 ^ binExp θ (M * h) + 2) * (gridBase θ + 2) ^ 2) (by poly_bound)
    (fun M h hi => ⟨_, _, progAllBlocks_spec (gridBase θ) 2 3 5 4 7 8 9 10 16 hC0
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      M h (gridDim θ (M * h)) (sideNat θ (M * h)) (2 ^ binExp θ (M * h)) hi.1.2 (hpar M h hi).2.1,
      fun env he => ⟨he.get (by simp), he.get (by simp), he.get (by simp), he.get (by simp),
        he.get (by simp), he.get (by simp), he.get (by simp)⟩,
      fun env env' _ hp => by simpa [Regs] using hp⟩)) ?_
  refine PolyTime.weaken (Pre := Regs (bodyRegs θ)) (PolyTime.ite
    (c := fun M h => M ≤ (allBlocks (gridBase θ) (gridDim θ (M * h)) (sideNat θ (M * h))
      (2 ^ binExp θ (M * h)) h).length)
    ?_ (success_polyTime hθ0 hθ1) (PolyTime.assignEmpty ?_ ?_)) ?_ (fun _ _ _ _ hp => hp)
  · refine ((Evals.var (fun M h env _ hS => hS.get (by simp)) hbM).le (Evals.len
      (xs := fun M h => ((allBlocks (gridBase θ) (gridDim θ (M * h)) (sideNat θ (M * h))
        (2 ^ binExp θ (M * h)) h).take M).map (valOfList valOfEdge))
      (s := fun M h => 1 + M * (2 + h * (2 * sideNat θ (M * h) + 8)))
      (fun M h env _ hS => hS.get (by simp [valOfList])) (by poly_bound)
      (fun M h hi => bitLen_blocks_le (lt_of_lt_of_le (by norm_num) (hpar M h hi).1)
        hi.1.2))).congr fun M h _ => ?_
    simp only [List.length_map, List.length_take, le_min_iff, le_refl, true_and]
  · intro M h env hi _ he
    show env 1 = outVal (construct θ M h)
    have hcon : construct θ M h = none := dif_neg fun hc => hi.2 hc.2.2
    rw [he, hcon]; rfl
  · intro M h env v _ hS p hp
    have h1 : p.1 ≠ 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [envSet_ne _ h1]; exact hS p hp
  · intro M h env _ hS p hp
    apply hS p
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **One program, polynomial time.** The program reads `(M, h)` and writes the output word of
`construct θ M h`, with bit cost at most `(M h + 2) ^ d`, where `d` depends on `θ` only. -/
theorem progConstruct_runs {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ d, ∀ M h : ℕ, 0 < M → 0 < h →
      Runs (progConstruct θ) (pairVal M h) (outVal (construct θ M h)) (polyBd d (M * h)) := by
  let I : ℕ → ℕ → Prop := fun M h => 0 < M ∧ 0 < h
  have hbM : PolyBound I (fun M _ => M) :=
    PolyBound.prod.mono fun M h hi => Nat.le_mul_of_pos_right M hi.2
  have hbh : PolyBound I (fun _ h => h) :=
    PolyBound.prod.mono fun M h hi => Nat.le_mul_of_pos_left h hi.1
  have key : PolyTime I (progConstruct θ) (Regs fun M h => [(0, pairVal M h)])
      (fun M h env => env 1 = outVal (construct θ M h)) := by
    have hcost : PolyBound I (fun M h => 2 * (M.size + h.size + 7) + 10) := by poly_bound
    obtain ⟨d, hd⟩ := hcost
    unfold progConstruct
    refine PolyTime.seq (PolyTime.assign (f := fun M _ => M) ⟨d, fun M h env hi hS => ?_⟩
      (by simp)) ?_
    · have h0 : env 0 = pairVal M h := hS.get (by simp)
      refine ⟨by simp [evalExpr, h0, pairVal, valOfPair, valOfNat], le_trans ?_ (hd M h hi)⟩
      simp [evalExpr, h0, pairVal, valOfPair, valOfNat]
      omega
    refine PolyTime.seq (PolyTime.assign (f := fun _ h => h) ⟨d, fun M h env hi hS => ?_⟩
      (by simp)) ?_
    · have h0 : env 0 = pairVal M h := hS.get (by simp)
      refine ⟨by simp [evalExpr, h0, pairVal, valOfPair, valOfNat], le_trans ?_ (hd M h hi)⟩
      simp [evalExpr, h0, pairVal, valOfPair, valOfNat]
      omega
    refine PolyTime.weaken (Pre := Regs fun M h => [(2, valOfNat M), (3, valOfNat h)])
      (PolyTime.ite (c := fun M h => Admissible θ M h) ?_ (progBody_polyTime hθ0 hθ1)
        (PolyTime.assignEmpty ?_ ?_)) ?_ (fun _ _ _ _ hp => hp)
    · have h2 := Evals.var (I := I) (S := Regs fun M h => [(2, valOfNat M), (3, valOfNat h)])
        (r := 2) (fun M h env _ hS => hS.get (by simp)) hbM
      have h3 := Evals.var (I := I) (S := Regs fun M h => [(2, valOfNat M), (3, valOfNat h)])
        (r := 3) (fun M h env _ hS => hS.get (by simp)) hbh
      exact (((Evals.const (gridBase θ ^ 2)).le (h2.mul h3)).and
        ((h3.pow (2 * θ.den)).le ((h2.mul h3).pow (θ.den - θ.num.natAbs)))).congr
          fun M h _ => if_congr Iff.rfl rfl rfl
    · intro M h env hi _ he
      show env 1 = outVal (construct θ M h)
      have hcon : construct θ M h = none := dif_neg fun hc => hi.2 hc.2.1
      rw [he, hcon]; rfl
    · intro M h env v _ hS p hp
      have h1 : p.1 ≠ 1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp
      rw [envSet_ne _ h1]; exact hS p hp
    · intro M h env _ hS p hp
      apply hS p
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp
  obtain ⟨d, hd⟩ := key
  refine ⟨d, fun M h hM hh => ?_⟩
  exact detSpec_to_runs (hd M h ⟨hM, hh⟩) (by simp [Regs, initEnv]) (fun _ hp _ => hp) le_rfl

end Graded.Paper.InducedMatchings
