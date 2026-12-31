import GradedSynthesis.Closures.SuppliedListMachine.Unpack

/-!
# The exact clean blocks of programs on the bit machine

For a program of the family of Proposition 3.1 we calculate its clean block exactly. We read the
bases and the leaves of the program, then combine the blocks from the leaves to the root with
Eq. (240). All entries are complex dyadic numbers.

* `leafMat_eq`: the matrices of the leaves are the blocks at the leaves;
* `cleanBlock`, `cleanBlock_toOpFin`: the clean block as a matrix of dyadic numbers;
* `genCleanBlock`: the program that calculates it, with polynomial running time.
-/

set_option synthInstance.maxSize 2048

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Graded.Paper.SuppliedListMachine

open CompileV3 BitWhile Algo.X

open private buHeightBody buNodeBody buOuterInv buFix buBHeight progEvalBottomUp_heightStep_spec
  sp_poly_evalBottomUp botExp_le_botExpMax botExpMax from
  GradedSynthesis.Closures.BitMachine.Compiler.SingleProg

variable {q : ℕ}

/-! ### The leaves -/

/-- The position of a real or imaginary part of an entry in the list of coefficients. -/
private lemma coordOf_position (a₁ a₂ : Fin (Round.shp q).b) (part : Bool) :
    let b := 2 ^ Depth.bexp q
    let t := (if part then b * b else 0) + (a₁.val + a₂.val * b)
    t < 2 ^ Prog.k2 (Depth.bexp q) ∧
      Prog.coordOf (Depth.bexp q) t = (Prog.eLQ (enc0LC q)).symm (a₁, a₂, part) := by
  intro b t
  have h1 : lqOfFin q (finOfLQ q (a₁, a₂, part)) = (a₁, a₂, part) := (lqEquiv q).right_inv _
  obtain ⟨h2, h3, h4⟩ := lqOfFin_coords q (finOfLQ q (a₁, a₂, part))
  have h5 := (finOfLQ q (a₁, a₂, part)).isLt
  rw [h1] at h2 h3 h4
  have h6 : (finOfLQ q (a₁, a₂, part)).val = t := by
    generalize (finOfLQ q (a₁, a₂, part)).val = s at h2 h3 h4 h5
    have h7 := Nat.mod_add_div s b
    have h8 := Nat.mod_add_div (s / b) b
    have hb : 0 < b := by positivity
    have h9 : s / b / b < 2 := by
      rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity), ← pow_two]
      exact h5
    rw [← Nat.div_div_eq_div_mul] at h4
    have h10 : s = a₁.val + a₂.val * b + s / b / b * (b * b) := by
      calc s = s % b + b * (s / b % b + b * (s / b / b)) := by rw [h8, h7]
        _ = _ := by rw [h2, h3]; ring
    have h11 : s / b / b = 0 ∨ s / b / b = 1 := by
      generalize s / b / b = w at h9 ⊢
      omega
    rcases h11 with h11 | h11 <;> rw [h11] at h4 h10 <;> simp at h4 <;> subst h4 <;>
      simp only [t, if_true, Bool.false_eq_true, if_false] <;> omega
  rw [← h6]
  refine ⟨by rw [k2_pow_eq]; exact h5, ?_⟩
  rw [Equiv.eq_symm_apply]
  exact h1

/-- The matrix of a leaf with the index set of our recursion. -/
def leafMat' (x : Program q) (k : Fin (nodeCnt q (Depth.kk q + 1))) :
    DyadicMat (2 ^ Round.bB q 0) :=
  Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
    (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafMat x k)

/-- **The matrix of a leaf** contains its rounded coefficients. -/
theorem leafMat_eq (hq : 4095 ≤ q) {x : Program q} (hx : WFDesc _ x)
    (k : Fin (nodeCnt q (Depth.kk q + 1))) :
    matToIx hq (Nat.zero_le _) (leafMat' x k).toMat =
      asmTgtC hq 0 (nodeAt x (Depth.kk q + 1) 0 rfl k) := by
  have hs : LeafCode (Depth.bexp q) (Round.KL q) (Round.gridExp q)
    (nodeAt x (Depth.kk q + 1) 0 rfl k) := wfDesc_nodeAt hx _ 0 rfl k
  have hg : ((2 : ℝ) ^ Round.gridExp q)⁻¹ = Round.gS q := by
    unfold Round.gS; rw [_root_.one_div_pow, one_div]
  have hc : ((2 : ℂ) ^ Round.gridExp q) = (((2 : ℝ) ^ Round.gridExp q : ℝ) : ℂ) := by
    push_cast; rfl
  ext a₁ a₂
  rw [matToIx_apply]
  have h0 : (leafMat' x k).toMat ((ixFin hq 0 (Nat.zero_le _)).symm a₁)
      ((ixFin hq 0 (Nat.zero_le _)).symm a₂) = DyadicC.toComplex
        ⟨(leafInts (show Bits (Fin (Round.KL q)) from nodeAt x (Depth.kk q + 1) 0 rfl k)).getD
          (a₁.val + a₂.val * 2 ^ Depth.bexp q) 0,
         (leafInts (show Bits (Fin (Round.KL q)) from nodeAt x (Depth.kk q + 1) 0 rfl k)).getD
          (2 ^ Depth.bexp q * 2 ^ Depth.bexp q + (a₁.val + a₂.val * 2 ^ Depth.bexp q)) 0,
          Round.gridExp q⟩ := by
    rw [← ixFin_symm_zero_val hq a₁, ← ixFin_symm_zero_val hq a₂]
    rfl
  have h1 := coordOf_position a₁ a₂ false
  have h2 := coordOf_position a₁ a₂ true
  simp only [Bool.false_eq_true, if_false, zero_add, if_true] at h1 h2
  rw [h0, leafInts_getD hs h1.1, leafInts_getD hs h2.1, h1.2, h2.2]
  unfold DyadicC.toComplex
  rw [hc]
  apply Complex.ext
  · rw [Complex.div_ofReal_re, Complex.add_re, Complex.intCast_re, Complex.mul_re,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
    simp only [mul_zero, sub_zero, add_zero, div_eq_mul_inv, hg, zero_mul]
    rfl
  · rw [Complex.div_ofReal_im, Complex.add_im, Complex.intCast_im, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
    simp only [mul_one, mul_zero, zero_add, add_zero, div_eq_mul_inv, hg]
    rfl

/-- The matrix of a leaf is a contraction. -/
theorem norm_leafMat_le (hq : 4095 ≤ q) {x : Program q} (hx : WFDesc _ x)
    (k : Fin (nodeCnt q (Depth.kk q + 1))) : ‖(leafMat x k).toMat‖ ≤ 1 := by
  have hs : LeafCode (Depth.bexp q) (Round.KL q) (Round.gridExp q)
    (nodeAt x (Depth.kk q + 1) 0 rfl k) := wfDesc_nodeAt hx _ 0 rfl k
  have h1 : Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) (leafMat' x k).toMat)
      (fun _ => false) = leafCoef (Depth.bexp q) (Round.KL q)
        (nodeAt x (Depth.kk q + 1) 0 rfl k) := by
    rw [leafMat_eq hq hx]
    exact nqG_cMatC _
  have h2 := leafMatOfInts_norm_le_one hq (leafMat x k) (fun _ => false)
    (by
      change Prog.tot (Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _)
        (leafMat' x k).toMat) (fun _ => false)) ≤ _
      rw [h1]
      exact hs.tot_le)
  change ‖(leafMatOfInts (2 ^ Depth.bexp q) (Round.gridExp q) (fun p => Round.nqG (enc0LC q)
    (Round.gS q) (matToIx hq (Nat.zero_le _) (leafMat' x k).toMat) (fun _ => false)
      (Prog.coordOf (Depth.bexp q) p.val))).toMat‖ ≤ 1 at h2
  rw [h1] at h2
  refine le_of_eq_of_le (congrArg (fun M : DyadicMat _ => ‖M.toMat‖) ?_) h2
  have h3 : ∀ t < 2 * (2 ^ Depth.bexp q) ^ 2, _ := fun t ht =>
    leafInts_getD hs (p := t) (by rwa [k2_pow_eq])
  funext i j
  have h4 : (j.val + 1) * 2 ^ Depth.bexp q ≤ 2 ^ Depth.bexp q * 2 ^ Depth.bexp q :=
    Nat.mul_le_mul_right _ j.isLt
  have h5 := i.isLt
  have h6 : i.val + j.val * 2 ^ Depth.bexp q < 2 ^ Depth.bexp q * 2 ^ Depth.bexp q := by
    rw [Nat.succ_mul] at h4; omega
  unfold leafMat matOfList leafMatOfInts
  refine congrArg₂ (fun a b => DyadicC.mk a b (Round.gridExp q)) (h3 _ ?_) (h3 _ ?_) <;>
    rw [pow_two] <;> omega

/-! ### The clean block -/

/-- A matrix of dyadic numbers with a common exponent that is the clean block of a program. -/
def IsCleanBlock (x : Program q) (B : DyadicMat (2 ^ q)) : Prop :=
  B.toOpFin q = Precision.progBlock (finUnitC x) ∧
    (∀ r c, (B r c).e = botExp q (Depth.kk q + 1)) ∧ B.maxBitLen ≤ botExp q (Depth.kk q + 1) + 2

private lemma isCleanBlock_unique {x : Program q} {B B' : DyadicMat (2 ^ q)}
    (h : IsCleanBlock x B) (h' : IsCleanBlock x B') : B = B' := by
  have h1 : B.toMat = B'.toMat := by
    have := h.1.trans h'.1.symm
    unfold DyadicMat.toOpFin at this
    exact (Matrix.reindex _ _).injective this
  funext r c
  have h2 : (B r c).toComplex = (B' r c).toComplex := congrFun (congrFun h1 r) c
  have he := h.2.1 r c
  have he' := h'.2.1 r c
  unfold DyadicC.toComplex at h2
  rw [he, he', div_left_inj' (pow_ne_zero _ two_ne_zero)] at h2
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
    zero_add, Int.cast_inj] at h3 h4
  cases hB : B r c
  cases hB' : B' r c
  rw [hB, hB'] at h3 h4
  rw [hB] at he
  rw [hB'] at he'
  simp_all

open Classical in
/-- **The clean block of a program** of the family as a matrix of complex dyadic numbers. -/
def cleanBlock (x : Program q) : DyadicMat (2 ^ q) :=
  if h : ∃ B, IsCleanBlock x B then h.choose else fun _ _ => ⟨0, 0, 0⟩

private lemma cleanBlock_eq {x : Program q} {B : DyadicMat (2 ^ q)} (h : IsCleanBlock x B) :
    cleanBlock x = B := by
  have h' : ∃ B, IsCleanBlock x B := ⟨B, h⟩
  rw [cleanBlock, dif_pos h']
  exact isCleanBlock_unique h'.choose_spec h

/-- We combine the blocks from the leaves to the root, then return the block at the root. -/
def progCombine : DetProg :=
  progFor 11 6 (buHeightBody 2 3 4 5) ;; .assign 1 (.get (.var 10) (.const 0))

/-- The registers from which we start: the schedule, the table of polynomials, the bases, the
number of levels, the independence of the Walsh matrices, the exponent of the leaves, the
encodings of the leaves and their matrices. -/
def CombineInput (x : Program q) (e : ℕ → Val) : Prop :=
  e 2 = valOfSchedule q ∧ e 3 = valOfIrredTable q ∧ e 4 = valOfSeedLevels (seedsAt x) ∧
    e 5 = valOfNat (Depth.kk q) ∧ e 6 = valOfNat (Depth.kk q + 1) ∧ e 7 = valOfNat (Round.tW q) ∧
    e 8 = valOfNat (Round.gridExp q) ∧
    e 9 = valOfFinVec valOfBits (fun k : Fin (nodeCnt q (Depth.kk q + 1)) =>
      nodeAt x (Depth.kk q + 1) 0 rfl k) ∧
    e 10 = valOfFinVec valOfDyadicMat (leafMat x)

private lemma mods_height {r : ℕ} (hr : r ∈ (buHeightBody 2 3 4 5).mods) :
    8 ≤ r ∧ r ≠ 11 := by
  unfold buHeightBody buNodeBody at hr
  simp only [progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    (rfl | rfl | rfl | rfl | rfl | hP | rfl | hP | hP | hP | rfl) | rfl | rfl | rfl | rfl | rfl |
    rfl
  all_goals try omega
  · rcases progPackNodeDesc_mods _ _ _ _ _ _ _ r hP with rfl | ⟨ha, hb⟩ <;> omega
  · rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r hP with rfl | ⟨ha, hb⟩ <;> omega
  · rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r hP with rfl | ⟨ha, hb⟩ <;> omega
  · rcases progEvalNode4Scale_mods _ _ _ _ _ _ _ _ _ _ _ r hP with rfl | ⟨ha, hb⟩ <;> omega

/-- The matrices of the leaves are the blocks from which we start. -/
private lemma leafMat'_ok (hq : 4095 ≤ q) {x : Program q} (hx : WFDesc _ x)
    (k : Fin (nodeCnt q (Depth.kk q + 1))) :
    matToIx hq (Nat.zero_le _) (leafMat' x k).toMat = Round.blk (Round.gS q) (Round.alS q) 0
      (basesTC hq 0 (streeAt (seedsAt x) 0 (Depth.kk q + 1) rfl k))
      (nodeTgtAt hq (seedsAt x) (asmTgtC hq _ x) (Depth.kk q + 1) 0 rfl k)
      (omAt (fun _ _ => false) 0 (Depth.kk q + 1) rfl k) ∧ ‖(leafMat' x k).toMat‖ ≤ 1 ∧
    (∀ r c, (leafMat' x k r c).e = botExp q 0) ∧ (leafMat' x k).maxBitLen ≤ botExp q 0 + 2 := by
  have hn : ‖(leafMat' x k).toMat‖ ≤ 1 := by
    have h : ‖(leafMat' x k).toMat‖ = ‖(leafMat x k).toMat‖ := by
      change ‖Matrix.reindex (finCongr _) (finCongr _) (leafMat x k).toMat‖ = _
      exact Round.normB_reindex _ _
    exact h.trans_le (norm_leafMat_le hq hx k)
  have he : ∀ r c, (leafMat' x k r c).e = botExp q 0 := fun _ _ => rfl
  refine ⟨?_, hn, he, ?_⟩
  · have h1 := nodeTgtAt_asmTgtC hq x (Depth.kk q + 1) 0 rfl k
    have h2 : ∀ S A ω, Round.blk (sh := Round.shp q) (cb := Round.cbS q) (Round.gS q)
      (Round.alS q) 0 S A ω = Sec5.rnd (Round.gS q) A ω := fun _ _ _ => rfl
    rw [leafMat_eq hq hx k, h2, h1]
    exact (rnd_cMatC _).symm
  · have := dyadicMat_maxBitLen_le_of_norm (leafMat' x k) (botExp q 0) 1 he (by simpa using hn)
    rwa [nat_size_one] at this

/-- The first registers satisfy the invariant of the recursion. -/
private lemma inv_zero (hq : 4095 ≤ q) {x : Program q} (hx : WFDesc _ x) {e : ℕ → Val}
    (h : CombineInput x e) :
    buOuterInv hq 2 3 4 5 (seedsAt x) (asmTgtC hq _ x) (fun _ _ => false) 0 e := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨⟨h1, h2, h3, h4, h5, h6⟩, Nat.zero_le _, leafMat' x, h7, ?_, ?_, leafMat'_ok hq hx⟩
  · refine h8.trans ?_
    simp only [valOfFinVec, valOfList, List.map_ofFn]
    refine congrArg (fun f => Val.arr (List.ofFn f)) (funext fun k => ?_)
    exact congrArg (valOfFDesc 0) (genDC_nodeAt hq hx (d := Depth.kk q + 1) (h := 0) rfl k).symm
  · refine h9.trans ?_
    simp only [valOfFinVec, valOfList, List.map_ofFn]
    exact congrArg (fun f => Val.arr (List.ofFn f)) (funext fun k =>
      (valOfDyadicMat_finCongr _ _).symm)

/-- At the root the recursion gives the clean block. -/
private lemma inv_root (hq : 4095 ≤ q) {x : Program q} (hx : WFDesc _ x) {e : ℕ → Val}
    (h : buOuterInv hq 2 3 4 5 (seedsAt x) (asmTgtC hq _ x) (fun _ _ => false)
      (Depth.kk q + 1) e) : IsCleanBlock x (cleanBlock x) ∧
      e 10 = valOfFinVec valOfDyadicMat (fun _ : Fin 1 => cleanBlock x) := by
  obtain ⟨-, _, cm, -, -, h1, h2⟩ := h
  have hsub : Depth.kk q + 1 - (Depth.kk q + 1) = 0 := Nat.sub_self _
  have h0 : 0 < nodeCnt q (Depth.kk q + 1 - (Depth.kk q + 1)) := by
    rw [hsub]; exact nodeCnt_pos q 0
  let B : DyadicMat (2 ^ q) := Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q)))
    (finCongr (congrArg (2 ^ ·) (bB_root q))) (cm ⟨0, h0⟩)
  obtain ⟨h3, h4, h5, h6⟩ := h2 ⟨0, h0⟩
  have hB : IsCleanBlock x B := by
    refine ⟨(progBlock_finUnitC_eq_iff hq x B).2 ?_, fun r c => h5 _ _, ?_⟩
    · have h7 : Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
          (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) B.toMat = (cm ⟨0, h0⟩).toMat := by
        ext r c; simp [B, Matrix.reindex_apply, DyadicMat.toMat]
      have h8 : ∀ (d : ℕ) (hd : d = 0) (hs : d + (Depth.kk q + 1) = Depth.kk q + 1)
          (hp : 0 < nodeCnt q d), nodeAt x d (Depth.kk q + 1) hs ⟨0, hp⟩ = x := by
        rintro d rfl hs hp; rfl
      rw [h7, h3, decBlockC_eq_blk hq x hx, streeAt_seedsAt, nodeTgtAt_asmTgtC, omAt_false,
        basesTC_seedsOf, h8 _ hsub]
    · have h7 : ∀ {a c : ℕ} (hac : a = c) (Y : DyadicMat a), DyadicMat.maxBitLen
          (Matrix.reindex (finCongr hac) (finCongr hac) Y) = Y.maxBitLen := by
        rintro a c rfl Y; rfl
      rw [h7 _ (cm ⟨0, h0⟩)]
      exact h6
  rw [cleanBlock_eq hB]
  refine ⟨hB, h1.trans ?_⟩
  simp only [valOfFinVec, valOfList]
  refine congrArg Val.arr (List.ext_getElem (by simp [nodeCnt]) fun i hi hi' => ?_)
  obtain rfl : i = 0 := by simpa using hi'
  simp only [List.getElem_map, List.getElem_ofFn]
  exact (valOfDyadicMat_finCongr _ (cm ⟨0, h0⟩)).symm

/-- **The clean block of a program of the family is calculated exactly**, and it is a matrix of
dyadic numbers. -/
private theorem progCombine_spec (hq : 4095 ≤ q) {x : Program q} (hx : WFDesc _ x) :
    DetSpec progCombine (CombineInput x) (fun _ e' => IsCleanBlock x (cleanBlock x) ∧
      e' 1 = valOfDyadicMat (cleanBlock x)) (fun _ => costEvalBottomUp q) := by
  have h11 : 11 ∉ (buHeightBody 2 3 4 5).mods := fun hm => (mods_height hm).2 rfl
  have h6 : 6 ∉ (buHeightBody 2 3 4 5).mods := fun hm => by have := (mods_height hm).1; omega
  have hloop := detSpec_for 11 6 (Depth.kk q + 1) (buHeightBody 2 3 4 5)
    (buOuterInv hq 2 3 4 5 (seedsAt x) (asmTgtC hq _ x) (fun _ _ => false)) (buBHeight q)
    (by norm_num) h11 h6
    (fun h e v ⟨⟨f1, f2, f3, f4, f5, f6⟩, hh, cm, h1, h2, h3, h4⟩ =>
      ⟨⟨f1, f2, f3, f4, f5, f6⟩, hh, cm, h1, h2, h3, h4⟩)
    (fun h hh => progEvalBottomUp_heightStep_spec hq 2 3 4 5 (seedsAt x) (asmTgtC hq _ x) _
      (Or.inl (by norm_num)) (Or.inl (by norm_num)) (Or.inl (by norm_num)) h hh)
  let B_m := 5 * (2 ^ q + 1) ^ 2 * (botExpMax q + 12)
  have hlast : DetSpec (.assign 1 (.get (.var 10) (.const 0)))
      (fun e => IsCleanBlock x (cleanBlock x) ∧
        e 10 = valOfFinVec valOfDyadicMat (fun _ : Fin 1 => cleanBlock x))
      (fun _ e' => IsCleanBlock x (cleanBlock x) ∧ e' 1 = valOfDyadicMat (cleanBlock x))
      (fun _ => 2 * B_m + 20) := by
    refine detSpec_last_assign (B := 2 * B_m + 20) fun e ⟨hB, h10⟩ => ?_
    obtain ⟨hv, hc⟩ := evalExpr_get_valOfFinVec valOfDyadicMat (fun _ : Fin 1 => cleanBlock x)
      e (.var 10) (.const 0) (by decide) h10 rfl
    have hbl : (valOfFinVec valOfDyadicMat (fun _ : Fin 1 => cleanBlock x)).bitLen ≤ B_m := by
      have h1 := bitLen_valOfFinVec_le (enc := valOfDyadicMat) (f := fun _ : Fin 1 => cleanBlock x)
        (B := 4 * (2 ^ q + 1) ^ 2 * (botExpMax q + 12)) (fun _ => by
          have h2 : botExp q (Depth.kk q + 1) ≤ botExpMax q := botExp_le_botExpMax hq le_rfl
          exact bitLen_valOfDyadicMat_le_poly _ (b := botExpMax q + 2)
            (hB.2.2.trans (by omega)))
      have hN1 : 4 ≤ (2 ^ q + 1) ^ 2 := by
        have : 2 ≤ 2 ^ q + 1 := by have := @Nat.one_le_two_pow q; omega
        nlinarith only [this]
      have hm1 : 1 ≤ botExpMax q + 12 := by omega
      dsimp only [B_m] at h1 hN1 ⊢
      nlinarith only [h1, hN1, hm1]
    refine ⟨⟨hB, by rw [envSet_self, hv]⟩, ?_⟩
    rw [hc]
    have he1 : (evalExpr e (.var 10)).2 =
        (valOfFinVec valOfDyadicMat (fun _ : Fin 1 => cleanBlock x)).bitLen := by
      simp only [evalExpr, h10]
    have he0 : (evalExpr e (.const 0)).2 = 2 := by simp only [evalExpr]; decide
    have hb0 : (valOfNat 0).bitLen = 2 := by simp only [valOfNat, Val.bitLen_int]; decide
    rw [he1, he0, hb0]
    omega
  refine detSpec_weaken (detSpec_seq_const hloop hlast
    (fun _ _ _ hp _ => inv_root hq hx hp.1) (fun _ _ _ _ _ hp _ _ => hp))
    (fun e he => ⟨inv_zero hq hx he, he.2.2.2.2.1⟩) (fun _ _ _ hp _ => hp) fun _ _ => ?_
  unfold costEvalBottomUp
  dsimp only [B_m]
  omega

/-- **The clean block of a program of the family** is an exact matrix of dyadic numbers. -/
theorem cleanBlock_toOpFin (hq : 4095 ≤ q) {x : Program q} (hx : WFDesc _ x) :
    (cleanBlock x).toOpFin q = Precision.progBlock (finUnitC x) := by
  let e : ℕ → Val := fun r => if r = 2 then valOfSchedule q else if r = 3 then valOfIrredTable q
    else if r = 4 then valOfSeedLevels (seedsAt x) else if r = 5 then valOfNat (Depth.kk q)
    else if r = 6 then valOfNat (Depth.kk q + 1) else if r = 7 then valOfNat (Round.tW q)
    else if r = 8 then valOfNat (Round.gridExp q) else if r = 9 then valOfFinVec valOfBits
      (fun k : Fin (nodeCnt q (Depth.kk q + 1)) => nodeAt x (Depth.kk q + 1) 0 rfl k)
    else valOfFinVec valOfDyadicMat (leafMat x)
  obtain ⟨n, -, h, -⟩ := progCombine_spec hq hx e ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact h.1.1

/-- **The program that calculates the clean block of a program of the family.** The running time is
polynomial if the dimension is polynomially bounded. -/
def genCleanBlock {Γ : GenCtx} {q : Γ.X → ℕ} {p : ∀ x, Program (q x)}
    (hqS : Small Γ fun x => 2 ^ q x) (hq : ∀ x, 4095 ≤ q x) (hp : ∀ x, WFDesc _ (p x))
    (gq : Gen Γ fun x => valOfNat (q x)) (gp : Gen Γ fun x => valOfFDesc _ (p x)) :
    Gen Γ fun x => valOfDyadicMat (cleanBlock (p x)) :=
  .ofLoads 100
    [⟨2, _, genSchedule hqS hq gq⟩, ⟨3, _, genIrredTable hqS hq gq⟩, ⟨4, _, genSeeds hqS hq gq gp⟩,
      ⟨5, fun x => valOfNat (Depth.kk (q x)), genSched hqS hq gq 2 fun _ => rfl⟩,
      ⟨6, _, genDepth hqS hq gq⟩,
      ⟨7, fun x => valOfNat (Round.tW (q x)), genSched hqS hq gq 3 fun _ => rfl⟩,
      ⟨8, fun x => valOfNat (Round.gridExp (q x)), genSched hqS hq gq 4 fun x =>
        congrArg valOfNat (gridExpC_eq (q x))⟩,
      ⟨9, _, genLeaves hqS hq gq gp⟩, ⟨10, _, genLeafMats hqS hq gq gp⟩]
    progCombine (by norm_num) (by simp) (by simp)
    ⟨fun x => (2 ^ q x + 0 + 2) ^ 34,
      Small.pow_const (Small.add (Small.add hqS (Small.const 0)) (Small.const 2)) 34, fun x =>
      detSpec_weaken (progCombine_spec (hq x) (hp x))
        (fun e h => by
          simp only [List.forall_mem_cons] at h
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩)
        (fun _ _ _ h _ => h.2) fun _ _ => sp_poly_evalBottomUp (bA := 0) (hq x) rfl⟩

end Graded.Paper.SuppliedListMachine
