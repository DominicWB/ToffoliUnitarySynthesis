import GradedSynthesis.Closures.CorrectionsMachine.Step

/-!
# The successive corrections and their cost

We follow the `m` steps of `progCorrections`. The programs `ω_i`, the clean blocks `B_i` and the
targets `R_i` found in the first `j` steps satisfy the conditions of Proposition 8.2(i) (`Chain`).
As in Section 8.2, the number of bits of the entries does not depend on the number of steps: every
target has the exponents of `R₀` and of the clean blocks, whose bit length is bounded in terms of
the dimension alone. This gives one bound for every register (`regBound`) and hence one polynomial
bound for the expected cost (`small_total`).
-/

open Matrix
open Graded.BitWhile Graded.CompileV3
open scoped Matrix.Norms.L2Operator

namespace Graded.Paper.CorrectionsMachine

/-! ### The chain of corrections -/

/-- The first `j` corrections of the target `R₀`: each program `ω i` is well formed, `B i` is its
exact clean block and is within `2⁻¹⁰/4` of the target `R i`, and the next target is
`2 (R i - B i)`. The bit length of the clean blocks is at most `b`. -/
structure Chain {q : ℕ} (b : ℕ) (R₀ : DyadicMat (2 ^ q)) (ω : ℕ → Program q)
    (B R : ℕ → DyadicMat (2 ^ q)) (j : ℕ) : Prop where
  zero : R 0 = R₀
  wellFormed : ∀ i < j, Algo.X.WFDesc _ (ω i)
  block : ∀ i < j, (B i).toOpFin q = cleanBlock (ω i)
  close : ∀ i < j, ‖(B i).toMat - (R i).toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4
  bits : ∀ i < j, (B i).maxBitLen ≤ b
  next : ∀ i < j, R (i + 1) = residStepD (R i) (B i)

namespace Chain

variable {q b : ℕ} {R₀ : DyadicMat (2 ^ q)} {ω : ℕ → Program q} {B R : ℕ → DyadicMat (2 ^ q)}
  {j : ℕ}

/-- Every target satisfies the norm bound of Proposition 3.1. -/
lemma norm_le (h : Chain b R₀ ω B R j) (h₀ : ‖R₀.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10) :
    ∀ i ≤ j, ‖(R i).toMat‖ ≤ (2⁻¹ : ℝ) ^ 10
  | 0, _ => by rw [h.zero]; exact h₀
  | i + 1, hi => by
    have h1 := h.close i hi
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h.next i hi, residStepD_toMat, norm_smul, norm_sub_rev, h2]
    linarith

/-- The exponents of the targets do not grow. -/
lemma exp_le (h : Chain b R₀ ω B R j) : ∀ i ≤ j, ∀ r c, (R i r c).e ≤ R₀.maxBitLen + b
  | 0, _, r, c => by
    have h1 := dyadicC_e_le (R₀ r c)
    have h2 := R₀.coordBitLen_le_maxBitLen r c
    rw [h.zero]
    omega
  | i + 1, hi, r, c => by
    have h1 := dyadicC_e_le (B i r c)
    have h2 := (B i).coordBitLen_le_maxBitLen r c
    have h3 := h.bits i hi
    rw [h.next i hi, residStepD_e]
    exact max_le (h.exp_le i (by omega) r c) (by omega)

/-- **The bit length of the targets does not depend on the number of corrections.** -/
lemma maxBitLen_le (h : Chain b R₀ ω B R j) (h₀ : ‖R₀.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10) {i : ℕ}
    (hi : i ≤ j) : (R i).maxBitLen ≤ R₀.maxBitLen + b + 2 := by
  have h1 : ‖(R i).toMat‖ ≤ ((1 : ℕ) : ℝ) :=
    (h.norm_le h₀ i hi).trans (by norm_num)
  have h2 := dyadicMat_maxBitLen_le_of_exp_norm (R i) _ 1 (h.exp_le i hi) h1
  have h3 : (1 : ℕ).size = 1 := by decide
  omega

/-- One more correction. -/
lemma snoc (h : Chain b R₀ ω B R j) {x : Program q} {Y : DyadicMat (2 ^ q)}
    (hw : Algo.X.WFDesc _ x) (hx : Y.toOpFin q = cleanBlock x)
    (hY : ‖Y.toMat - (R j).toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4)
    (hb : Y.maxBitLen ≤ b) :
    Chain b R₀ (Function.update ω j x) (Function.update B j Y)
      (Function.update R (j + 1) (residStepD (R j) Y)) (j + 1) := by
  have hR : ∀ i ≤ j, Function.update R (j + 1) (residStepD (R j) Y) i = R i := fun i hi =>
    Function.update_of_ne (by omega) _ _
  refine ⟨(hR 0 (by omega)).trans h.zero, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i hi <;>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · simpa [Function.update_of_ne hi.ne] using h.wellFormed i hi
  · simpa using hw
  · simpa [Function.update_of_ne hi.ne] using h.block i hi
  · simpa using hx
  · simpa [Function.update_of_ne hi.ne, hR i hi.le] using h.close i hi
  · simpa [hR i le_rfl] using hY
  · simpa [Function.update_of_ne hi.ne] using h.bits i hi
  · simpa using hb
  · simpa [Function.update_of_ne hi.ne, hR i hi.le, hR (i + 1) hi] using h.next i hi
  · simp

end Chain

/-- The registers of `progCorrections` after `j` steps. -/
def Inv {q : ℕ} (b m : ℕ) (R₀ : DyadicMat (2 ^ q)) (j : ℕ) (e : ℕ → Val) : Prop :=
  j ≤ m ∧ ∃ (ω : ℕ → Program q) (B R : ℕ → DyadicMat (2 ^ q)), Chain b R₀ ω B R j ∧
    Regs (valOfNat q) (valOfNat m) (valOfDyadicMat (R j))
      (.arr ((List.range j).map fun i => programVal (ω i)))
      (.arr ((List.range j).map fun i => valOfDyadicMat (B i)))
      (.arr ((List.range j).map fun i => valOfDyadicMat (R (i + 1)))) e

private lemma map_range_update {α : Type*} (f : α → Val) (g : ℕ → α) (j : ℕ) (x : α) :
    ((List.range (j + 1)).map fun i => f (Function.update g j x i)) =
      (List.range j).map (fun i => f (g i)) ++ [f x] := by
  rw [List.range_succ, List.map_append]
  congr 1
  · exact List.map_congr_left fun i hi => by
      rw [Function.update_of_ne (List.mem_range.1 hi).ne]
  · simp

/-! ### Bounds for the registers and for the cost -/

section Bounds

variable (SP : CompiledSingleProg)

/-- A bound for the bit length of the clean blocks. -/
def blockBound (q : ℕ) : ℕ := SP.C_b * (2 ^ q + 1) ^ 2

/-- A bound for the bit length of the entries of all matrices, for an input of bit length `s`. -/
def entryBound (q s : ℕ) : ℕ := s + blockBound SP q + 2

/-- A bound for the bit length of an encoded matrix or program. -/
def itemBound (q s : ℕ) : ℕ :=
  1 + 2 * 2 ^ q + 2 ^ q * 2 ^ q * (3 * entryBound SP q s + 8) + (90 + 5 * q) * (2 ^ q) ^ 2

/-- A bound for the bit length of every variable of the outer loop and of the lists it builds.  The
registers that the search uses are not included; their cost is part of `searchBound`. -/
def regBound (q m s : ℕ) : ℕ := q + m + 3 + (m + 1) * (1 + itemBound SP q s)

/-- A bound for the expected cost of the search for one program. -/
def searchBound (q s : ℕ) : ℕ := polyBd SP.k_sp (2 ^ q + entryBound SP q s)

/-- A bound for the cost of the exact update of the target. -/
noncomputable def updateBound (q s : ℕ) : ℕ := polyBd genResidStep.k (2 ^ q + entryBound SP q s + 2)

/-- A bound for the expected cost of one step. -/
noncomputable def stepBound (q m s : ℕ) : ℕ :=
  50 * regBound SP q m s + 100 + 3 * max 2 (stmtMaxReg SP.prog) + updateBound SP q s +
    searchBound SP q s

/-- A bound for the expected cost of the algorithm. -/
noncomputable def totalBound (q m s : ℕ) : ℕ :=
  40 * regBound SP q m s + 200 + m * (7 * m + 28 + stepBound SP q m s)

variable {SP} {q m s : ℕ}

lemma bitLen_mat_le {A : DyadicMat (2 ^ q)} (hA : A.maxBitLen ≤ entryBound SP q s) :
    (valOfDyadicMat A).bitLen ≤ itemBound SP q s := by
  have h := BitWhile.bitLen_valOfDyadicMat_le A
  have h1 := Nat.mul_le_mul_left (2 ^ q * 2 ^ q)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hA) 8)
  unfold itemBound
  omega

lemma bitLen_program_le (hq : 4095 ≤ q) (ω : Program q) :
    (programVal ω).bitLen ≤ itemBound SP q s := by
  have h := bitLen_valOfFDesc_root_le hq ω
  unfold itemBound
  exact h.trans (Nat.le_add_left _ _)

lemma item_le : itemBound SP q s ≤ regBound SP q m s := by
  unfold regBound
  nlinarith

lemma bitLen_list_le {j : ℕ} (hj : j ≤ m) {f : ℕ → Val}
    (hf : ∀ i < j, (f i).bitLen ≤ itemBound SP q s) :
    (Val.arr ((List.range j).map f)).bitLen ≤ regBound SP q m s := by
  have h := bitLen_valOfList_le (enc := f) (xs := List.range j) fun i hi =>
    hf i (List.mem_range.1 hi)
  rw [List.length_range] at h
  have h1 := Nat.mul_le_mul_right (1 + itemBound SP q s) (show j ≤ m + 1 by omega)
  have h2 : (Val.arr ((List.range j).map f)).bitLen = (valOfList f (List.range j)).bitLen := rfl
  unfold regBound
  omega

lemma bitLen_nat_le {n : ℕ} (hn : n ≤ q + m) : (valOfNat n).bitLen ≤ regBound SP q m s := by
  have h : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  rw [bitLen_valOfNat]
  unfold regBound
  omega

end Bounds

/-- The inputs, measured by `d + m` and the maximum bit length of the numerators and denominators
of `R₀`, for the calculus of polynomial bounds. -/
def sizeCtx : GenCtx where
  X := {x : ℕ × ℕ × ℕ // 4095 ≤ x.1}
  size x := 2 ^ x.1.1 + x.1.2.1 + x.1.2.2
  input _ := valOfNat 0
  ge x := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ x.1.1 by have := x.2; omega)
    omega
  small := ⟨2, fun x => by
    have h : (valOfNat 0).bitLen ≤ 4 := by decide
    exact h.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 _) 2)⟩

/-- **The expected cost is polynomial** in the dimension, the number of corrections and the bit
length of the input. -/
theorem small_total (SP : CompiledSingleProg) :
    Small sizeCtx fun x => totalBound SP x.1.1 x.1.2.1 x.1.2.2 := by
  have hN : Small sizeCtx fun x => 2 ^ x.1.1 :=
    Small.size.mono fun x => by have := Nat.two_pow_pos x.1.1; dsimp only [sizeCtx]; omega
  have hq : Small sizeCtx fun x => x.1.1 := hN.mono fun x => Nat.lt_two_pow_self.le
  have hm : Small sizeCtx fun x => x.1.2.1 :=
    Small.size.mono fun x => by have := Nat.two_pow_pos x.1.1; dsimp only [sizeCtx]; omega
  have hs : Small sizeCtx fun x => x.1.2.2 :=
    Small.size.mono fun x => by have := Nat.two_pow_pos x.1.1; dsimp only [sizeCtx]; omega
  have he : Small sizeCtx fun x => entryBound SP x.1.1 x.1.2.2 :=
    (hs.add ((Small.const SP.C_b).mul ((hN.add (Small.const 1)).pow_const 2))).add (Small.const 2)
  have hi : Small sizeCtx fun x => itemBound SP x.1.1 x.1.2.2 :=
    (((Small.const 1).add ((Small.const 2).mul hN)).add
      ((hN.mul hN).mul (((Small.const 3).mul he).add (Small.const 8)))).add
      (((Small.const 90).add ((Small.const 5).mul hq)).mul (hN.pow_const 2))
  have hr : Small sizeCtx fun x => regBound SP x.1.1 x.1.2.1 x.1.2.2 :=
    ((hq.add hm).add (Small.const 3)).add
      ((hm.add (Small.const 1)).mul ((Small.const 1).add hi))
  have ht : Small sizeCtx fun x => stepBound SP x.1.1 x.1.2.1 x.1.2.2 :=
    ((((Small.const 50).mul hr).add (Small.const 100)).add (Small.const _)).add
      ((((hN.add he).add (Small.const 2)).polyBd _)) |>.add ((hN.add he).polyBd _)
  exact (((Small.const 40).mul hr).add (Small.const 200)).add
    (hm.mul ((((Small.const 7).mul hm).add (Small.const 28)).add ht))

/-! ### The loop -/

/-- The description all of whose bits are zero. -/
def zeroProgram {q : ℕ} : (h : ℕ) → Round.FDesc (polyWalshFamC q) h
  | 0 => fun _ => false
  | h + 1 => ((fun _ => false, fun _ => false), fun _ => zeroProgram h)

/-- One step of the loop. -/
theorem inv_step (SP : CompiledSingleProg) (hSP : ReturnsWellFormed SP) {q m : ℕ} (hq : 4095 ≤ q)
    {R₀ : DyadicMat (2 ^ q)} (h₀ : ‖R₀.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10) {j : ℕ} (hj : j < m) :
    LVSpec (progStep SP) (Inv (blockBound SP q) m R₀ j)
      (fun _ => Inv (blockBound SP q) m R₀ (j + 1))
      (fun _ => (stepBound SP q m R₀.maxBitLen : ENNReal)) := by
  rintro e ⟨-, ω, B, R, hC, he⟩
  set s := R₀.maxBitLen
  have hRb : ∀ i ≤ j, (R i).maxBitLen ≤ entryBound SP q s := fun i hi => hC.maxBitLen_le h₀ hi
  have hBb : ∀ {n}, n ≤ blockBound SP q → n ≤ entryBound SP q s := fun h =>
    h.trans (by unfold entryBound; omega)
  have hi := item_le (SP := SP) (q := q) (m := m) (s := s)
  have hstep := progStep_spec SP hSP (vm := valOfNat m) (L := regBound SP q m s)
    (K := updateBound SP q s) (E := (searchBound SP q s : ENNReal)) hq (hC.norm_le h₀ j le_rfl)
    (Nat.cast_le.2 (polyBd_mono_right (Nat.add_le_add_left (hRb j le_rfl) _)))
    (bitLen_nat_le (by omega)) ((bitLen_mat_le (hRb j le_rfl)).trans hi)
    (bitLen_list_le hj.le fun i _ => bitLen_program_le hq (ω i))
    (bitLen_list_le hj.le fun i hi => bitLen_mat_le (hBb (hC.bits i hi)))
    (bitLen_list_le hj.le fun i hi => bitLen_mat_le (hRb (i + 1) hi))
    (fun x => (bitLen_program_le hq x).trans hi)
    (fun Y hY hY' => by
      refine ⟨(bitLen_mat_le (hBb hY)).trans hi, ?_, polyBd_mono_right ?_⟩
      · refine (bitLen_mat_le (SP := SP) (s := s) ?_).trans hi
        have h1 : ‖(residStepD (R j) Y).toMat‖ ≤ ((1 : ℕ) : ℝ) := by
          have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          have h3 : (2⁻¹ : ℝ) ^ 10 / 4 ≤ 1 / 2 := by norm_num
          rw [residStepD_toMat, norm_smul, norm_sub_rev, h2]
          push_cast
          linarith
        have h2 := dyadicMat_maxBitLen_le_of_exp_norm (residStepD (R j) Y) (s + blockBound SP q) 1
          (fun r c => by
            have h3 := dyadicC_e_le (Y r c)
            have h4 := Y.coordBitLen_le_maxBitLen r c
            have h5 : Y.maxBitLen ≤ blockBound SP q := hY
            rw [residStepD_e]
            exact max_le (hC.exp_le j le_rfl r c) (by omega)) h1
        have h3 : (1 : ℕ).size = 1 := by decide
        unfold entryBound
        omega
      · have := max_le (hRb j le_rfl) (hBb hY)
        omega)
  refine lvSpec_weaken (Post' := fun _ => Inv (blockBound SP q) m R₀ (j + 1))
    (B' := fun _ => (stepBound SP q m s : ENNReal)) hstep (fun _ h => h) (fun _ e' _ => ?_)
    (fun _ _ => ?_) e he
  · rintro ⟨x, Y, hw, hx, hY, hb, h⟩ _
    refine ⟨hj, _, _, _, hC.snoc hw hx hY hb, ?_⟩
    have hR : ((List.range (j + 1)).map fun i => valOfDyadicMat
        (Function.update R (j + 1) (residStepD (R j) Y) (i + 1))) =
        (List.range j).map (fun i => valOfDyadicMat (R (i + 1))) ++
          [valOfDyadicMat (residStepD (R j) Y)] := by
      rw [← map_range_update valOfDyadicMat (fun i => R (i + 1)) j]
      refine List.map_congr_left fun i _ => congrArg _ ?_
      by_cases hij : i = j
      · simp [hij]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne hij]
    rw [map_range_update programVal, map_range_update valOfDyadicMat, hR, Function.update_self]
    exact h
  · unfold stepBound
    push_cast
    exact le_rfl

/-- **The algorithm.** It halts with probability one, and every output consists of the programs,
the clean blocks and the targets of a chain of `m` corrections. -/
theorem progCorrections_spec (SP : CompiledSingleProg) (hSP : ReturnsWellFormed SP) {q m : ℕ}
    (hq : 4095 ≤ q) {R₀ : DyadicMat (2 ^ q)} (h₀ : ‖R₀.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10) :
    LVSpec (progCorrections SP) (fun e => e 0 = inputVal q m R₀)
      (fun _ e' => ∃ (ω : ℕ → Program q) (B R : ℕ → DyadicMat (2 ^ q)),
        Chain (blockBound SP q) R₀ ω B R m ∧
        e' 1 = outputVal (fun i : Fin m => ω i) (fun i => B i) (fun i => R (i + 1)) ∧
        (e' 1).bitLen ≤ totalBound SP q m R₀.maxBitLen)
      (fun _ => (totalBound SP q m R₀.maxBitLen : ENNReal)) := by
  set s := R₀.maxBitLen
  set L := regBound SP q m s
  have hi := item_le (SP := SP) (q := q) (m := m) (s := s)
  have h0 : (valOfDyadicMat R₀).bitLen ≤ L :=
    (bitLen_mat_le (by unfold entryBound; omega)).trans hi
  have h1 : (valOfNat q).bitLen ≤ L := bitLen_nat_le (by omega)
  have h2 : (valOfNat m).bitLen ≤ L := bitLen_nat_le (by omega)
  have hin : (inputVal q m R₀).bitLen ≤ 3 * L + 4 := by
    rw [inputVal, bitLen_valOfTriple]; omega
  have h6 : 6 ∉ (progStep SP).mods := fun h => by
    simp only [progStep, progUpdate, Stmt.mods_lift, Stmt.mods, Finset.mem_union,
      Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h | h | h | h <;> try omega
    · have := mem_mods_callRandProg h; omega
    · have := mem_mods_callProg h; omega
  have h3 : 3 ∉ (progStep SP).mods := fun h => by
    simp only [progStep, progUpdate, Stmt.mods_lift, Stmt.mods, Finset.mem_union,
      Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h | h | h | h <;> try omega
    · have := mem_mods_callRandProg h; omega
    · have := mem_mods_callProg h; omega
  have loop := lvSpec_for 6 3 m (progStep SP) (Inv (blockBound SP q) m R₀)
    (stepBound SP q m s : ENNReal) (by omega) h6 h3
    (fun j e v ⟨hj, ω, B, R, hC, he⟩ => ⟨hj, ω, B, R, hC, he.set (by omega) v⟩)
    (fun j hj => lvSpec_weaken (inv_step SP hSP hq h₀ hj) (fun _ h => h.1) (fun _ _ _ h _ => h)
      (fun _ _ => le_rfl))
  let Post : (ℕ → Val) → Prop := fun e' =>
    ∃ (ω : ℕ → Program q) (B R : ℕ → DyadicMat (2 ^ q)), Chain (blockBound SP q) R₀ ω B R m ∧
      e' 1 = outputVal (fun i : Fin m => ω i) (fun i => B i) (fun i => R (i + 1)) ∧
      (e' 1).bitLen ≤ totalBound SP q m s
  have c8 : LVSpec (.assign 1 (eTriple (.var 5) (.var 11) (.var 12)))
      (Inv (blockBound SP q) m R₀ m) (fun _ e' => Post e') (fun _ => ((9 * L + 7 : ℕ) : ENNReal)) :=
    lvSpec_of_det (P := .assign 1 (eTriple (.var 5) (.var 11) (.var 12))) (detSpec_last_assign
      fun e ⟨_, ω, B, R, hC, _, _, _, e5, e11, e12⟩ => by
        have b5 := bitLen_list_le (SP := SP) (s := s) (le_refl m) (f := fun i => programVal (ω i))
          fun i _ => bitLen_program_le hq (ω i)
        have b11 := bitLen_list_le (SP := SP) (s := s) (le_refl m)
          (f := fun i => valOfDyadicMat (B i)) fun i hi =>
            bitLen_mat_le ((hC.bits i hi).trans (by unfold entryBound; omega))
        have b12 := bitLen_list_le (SP := SP) (s := s) (le_refl m)
          (f := fun i => valOfDyadicMat (R (i + 1))) fun i hi =>
            bitLen_mat_le (hC.maxBitLen_le h₀ hi)
        obtain ⟨hv, hc⟩ := evalExpr_eTriple e (.var 5) (.var 11) (.var 12) _ _ _ e5 e11 e12
        rw [hv, hc]
        simp only [evalExpr, e5, e11, e12]
        refine ⟨⟨ω, B, R, hC, ?_, ?_⟩, by omega⟩
        · rw [envSet_self, outputVal]
          simp only [valOfFinVec, valOfList, List.ofFn_eq_map]
          simp [List.map_map, Function.comp_def, ← List.map_coe_finRange_eq_range]
        · rw [envSet_self, bitLen_valOfTriple]
          unfold totalBound
          omega)
  have c7 := lvSpec_step loop (fun _ _ _ h _ => h.1) c8
  have c6 : LVSpec _ (fun e => Regs (valOfNat q) (valOfNat m) (valOfDyadicMat R₀) (.arr [])
      (.arr []) (e 12) e) _ _ := lvSpec_step_assign (dst := 12) (e := .emptyArr) (B₁ := 1)
    (fun e ⟨e2, e3, e4, e5, e11, _⟩ => ⟨⟨⟨Nat.zero_le m, fun _ => zeroProgram _, fun _ => R₀,
      fun _ => R₀, ⟨rfl, fun i hi => by omega, fun i hi => by omega, fun i hi => by omega,
        fun i hi => by omega, fun i hi => by omega⟩,
      by simp [Regs, envSet, evalExpr, e2, e3, e4, e5, e11]⟩,
      by simpa [envSet] using e3⟩, le_rfl⟩) c7
  have c5 : LVSpec _ (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat m ∧ e 4 = valOfDyadicMat R₀ ∧
      e 5 = .arr []) _ _ := lvSpec_step_assign (dst := 11) (e := .emptyArr) (B₁ := 1)
    (fun e ⟨e2, e3, e4, e5⟩ => ⟨by simp [Regs, envSet, evalExpr, e2, e3, e4, e5], le_rfl⟩) c6
  have c4 : LVSpec _ (fun e => e 2 = valOfNat q ∧ e 3 = valOfNat m ∧ e 4 = valOfDyadicMat R₀) _ _ :=
    lvSpec_step_assign (dst := 5) (e := .emptyArr) (B₁ := 1)
      (fun e ⟨e2, e3, e4⟩ => ⟨by simp [envSet, evalExpr, e2, e3, e4], le_rfl⟩) c5
  have get : ∀ (e : ℕ → Val) (i : ℕ), i ≤ 2 → e 0 = inputVal q m R₀ →
      (evalExpr e (.get (.var 0) (.const i))).2 ≤ 6 * L + 16 := fun e i hi he => by
    have h1 : i.size ≤ 2 := (Nat.size_le_size hi).trans (by decide)
    have h2 : (evalExpr e (.get (.var 0) (.const i))).2 =
        2 * (inputVal q m R₀).bitLen + 2 * (i.size + 2) := by
      simp only [evalExpr, he, inputVal, valOfTriple, Val.bitLen_int, Int.natAbs_natCast]
      omega
    omega
  have c3 : LVSpec _ (fun e => e 0 = inputVal q m R₀ ∧ e 2 = valOfNat q ∧ e 3 = valOfNat m) _ _ :=
    lvSpec_step_assign (dst := 4) (e := .get (.var 0) (.const 2)) (B₁ := 6 * L + 16)
      (fun e ⟨e0, e2, e3⟩ =>
        ⟨by simp [envSet, evalExpr, e0, e2, e3, inputVal, valOfTriple], get e 2 (by omega) e0⟩) c4
  have c2 : LVSpec _ (fun e => e 0 = inputVal q m R₀ ∧ e 2 = valOfNat q) _ _ :=
    lvSpec_step_assign (dst := 3) (e := .get (.var 0) (.const 1)) (B₁ := 6 * L + 16)
      (fun e ⟨e0, e2⟩ =>
        ⟨by simp [envSet, evalExpr, e0, e2, inputVal, valOfTriple], get e 1 (by omega) e0⟩) c3
  have c1 : LVSpec (progCorrections SP) (fun e => e 0 = inputVal q m R₀) (fun _ e' => Post e') _ :=
    lvSpec_step_assign (dst := 2) (e := .get (.var 0) (.const 0)) (B₁ := 6 * L + 16)
      (fun e e0 =>
        ⟨by simp [envSet, evalExpr, e0, inputVal, valOfTriple], get e 0 (by omega) e0⟩) c2
  refine lvSpec_weaken_const c1 ?_
  have hm : m.size ≤ m := nat_size_le_self m
  have hm' : m.size ≤ L := by rw [bitLen_valOfNat] at h2; omega
  have hl : m * (7 * m.size + 28 + stepBound SP q m s) ≤ m * (7 * m + 28 + stepBound SP q m s) :=
    Nat.mul_le_mul_left _ (by omega)
  have hn : 1 + (6 * L + 16) + (1 + (6 * L + 16) + (1 + (6 * L + 16) + (1 + 1 + (1 + 1 + (1 + 1 +
      (1 + (5 * m.size + 20 + m * (7 * m.size + 28 + stepBound SP q m s)) + (9 * L + 7))))))) ≤
      totalBound SP q m s := by
    unfold totalBound
    omega
  refine le_of_eq_of_le ?_ (Nat.cast_le (α := ENNReal).2 hn)
  push_cast
  ring

end Graded.Paper.CorrectionsMachine
