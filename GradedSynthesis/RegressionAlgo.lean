import GradedSynthesis.Algo.Statement
import GradedSynthesis.Algo.Chain
import GradedSynthesis.Phys.Pad

/-!
# Regression cases for the interface at `N = 3` and the compiler of Section 8

* **A dimension that is not a power of two: `N = 3`.** Two qubits would hold the index
  (`clog_three`), and the interface uses `qOf 3 = 4095` data qubits (`qOf_three`). The fourth
  basis state `|bin(3)⟩` is not the image of an index (`binEnc_three_ne`), and the padded unitary
  `Pad U Pad† + (1 − Pad Pad†)` fixes it (`padUnit_three_fixes`); on `qOf 3` qubits it is unitary
  and acts as `U` on the image of `ℂ³` (`padUnit_qOf_three`).
* **A compiler input at `N = 3`** (`Algo/Statement.lean`): the dyadic input `(127/128) · 1`
  (`dyM`, with `dyM_val`) of input size `8` (`dyM_size`), not unitary (`dyM_not_unitary`), at
  distance exactly `2^{−7} = 2^{−p−6}` from the unitary `1` for `p = 1` (`dyM_promise`). An
  algorithm meeting `Algo.CompileSpec` has, at this input, expected cost and failure probability
  bounded for every cap and returns only sound descriptions (`compileSpec_dyM`), on
  `qOf 3 = 4095` data qubits.
* **Template padding** (`Phys/Pad.lean`): three zero-width events leave the area, the programs,
  the semantics and the costs unchanged (`pad_three`).
* **A rejected attempt followed by a new draw** (Section 8). In a capped retry, an output after a
  rejected draw is an output of one more round (`outs_retry_reject`, `outs_retry_accept`). For a
  fair coin redrawn until `true`, the rejected path returns `true`, the failure probability is
  exactly `2^{−m}` (`prob_retry_coin`), and the expected cost with one charge per draw is
  `2 − 2^{1−m}` (`ecost_retry_coin`): the bounds of `Rnd.prob_retry_none` and `Rnd.ecost_retry`
  are attained in the limit. For the root test: a leaf draw failing the exact root test followed
  by a passing draw returns the second (`rootLoop_reject_accept`), and the stage then returns the
  description generated from the second draw, which passes the test (`stage_reject_accept`); the
  basis search likewise redraws a seed pair failing the local test (`node_reject_accept`).
* **A zero residual.** The residual update of an exact block is zero (`nextT_exact`), the root
  test passes and the chain continues from the zero target (`chainOK_exact`), and the next stage
  runs on the zero target (`stages_exact`). In the residual chain of Eq. (31) an exact block gives
  a zero residual and the weighted sum of the blocks so far is exactly `A₀ / 2` (`resid_exact`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Regression

/-! ### The interface at `N = 3` -/

section DimThree

open Upper

/-- Two qubits would hold an index of `ℂ³`. -/
lemma clog_three : Nat.clog 2 3 = 2 := by decide

/-- The interface uses `q = max(4095, ⌈log₂ 3⌉) = 4095` data qubits. -/
lemma qOf_three : qOf 3 = 4095 := by decide

lemma three_le_qOf : 3 ≤ 2 ^ qOf 3 := le_two_pow_qOf 3

lemma four_le_qOf : 4 ≤ 2 ^ qOf 3 :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ qOf 3 := Nat.pow_le_pow_right (by norm_num) ((show 2 ≤ 4095 by norm_num).trans
      (le_max_left _ _))

/-- The fourth basis state `|bin(3)⟩` of the data qubits is not the image of an index of `ℂ³`. -/
lemma binEnc_three_ne {k : ℕ} (hk : 4 ≤ 2 ^ k) (i : Fin 3) : binEnc k i ≠ binEnc k 3 := by
  intro h
  have := binEnc_inj hk (a₁ := (Fin.castSucc i : Fin 4)) (a₂ := (3 : Fin 4)) (by simpa using h)
  have h2 := congrArg Fin.val this
  simp at h2
  omega

/-- The basis column of a basis state of the data qubits. -/
noncomputable def ketN {α : Type*} [DecidableEq α] (a : α) : Matrix α Unit ℂ := bemb fun _ => a

/-- **The padded unitary on the unused basis state.** For every `3 × 3` matrix `U` and every
number `k` of data qubits with `4 ≤ 2^k` (in particular `k = qOf 3`), the padded operator
`Pad U Pad† + (1 − Pad Pad†)` fixes `|bin(3)⟩`, which lies outside the image of `ℂ³`. -/
theorem padUnit_three_fixes {k : ℕ} (hk : 4 ≤ 2 ^ k) (U : Matrix (Fin 3) (Fin 3) ℂ) :
    padUnit k U * ketN (binEnc k 3) = ketN (binEnc k 3) := by
  have h0 : (padIso 3 k)ᴴ * ketN (binEnc k 3) = 0 := by
    ext i u
    rw [Matrix.mul_apply]
    simp only [ketN, padIso, conjTranspose_apply, bemb_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : y = binEnc k 3
    · subst hy
      rw [if_neg (Ne.symm (binEnc_three_ne hk i)), star_zero, zero_mul]
    · rw [if_neg hy, mul_zero]
  have e1 : padIso 3 k * U * (padIso 3 k)ᴴ * ketN (binEnc k 3) = 0 := by
    rw [Matrix.mul_assoc, h0, Matrix.mul_zero]
  have e2 : padIso 3 k * (padIso 3 k)ᴴ * ketN (binEnc k 3) = 0 := by
    rw [Matrix.mul_assoc, h0, Matrix.mul_zero]
  rw [padUnit, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, e1, e2, sub_zero, zero_add]

/-- **The padded unitary at `N = 3`** on the `qOf 3 = 4095` data qubits: unitary, acting as `U`
on the image of `ℂ³` and as the identity on `|bin(3)⟩`. -/
theorem padUnit_qOf_three {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    padUnit (qOf 3) U ∈ Matrix.unitaryGroup (Bits (Fin (qOf 3))) ℂ ∧
      padUnit (qOf 3) U * padIso 3 (qOf 3) = padIso 3 (qOf 3) * U ∧
      padUnit (qOf 3) U * ketN (binEnc (qOf 3) 3) = ketN (binEnc (qOf 3) 3) :=
  ⟨padUnit_mem_unitaryGroup three_le_qOf hU, padUnit_mul_padIso three_le_qOf U,
    padUnit_three_fixes four_le_qOf U⟩

/-! #### A compiler input at `N = 3` -/

/-- **A dyadic `3 × 3` input that is not unitary**: `(127/128) · 1`, each diagonal entry
`127 / 2^7`, at distance exactly `2^{−7} = 2^{−p−6}` from the unitary `1` for `p = 1`. -/
def dyM : Algo.InMat 3 := fun i j => ⟨if i = j then ⟨127, 7⟩ else ⟨0, 0⟩, ⟨0, 0⟩⟩

lemma dyM_val : dyM.val = ((127 / 128 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  simp only [Algo.InMat.val, dyM, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    simp only [if_true, Matrix.one_apply_eq, mul_one, Algo.DyC.val, Algo.Dy.val]
    apply Complex.ext
    · simp only [Complex.ofReal_re]; norm_num
    · simp
  · simp only [if_neg h, Matrix.one_apply_ne h, mul_zero, Algo.DyC.val, Algo.Dy.val]
    apply Complex.ext <;> simp

/-- Its input size: numerators and denominators of at most `8` bits (`2^7`). -/
lemma dyM_size : dyM.size = 8 := by decide

/-- **The promise holds with equality**: `‖M − 1‖ = 2^{−7}`. -/
lemma dyM_promise : ‖dyM.val - 1‖ = (1 / 2 : ℝ) ^ (1 + 6) := by
  rw [dyM_val]
  have e : ((127 / 128 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - 1 =
      ((-1 / 128 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h
      simp only [Matrix.one_apply_eq, mul_one]
      push_cast
      norm_num
    · simp [Matrix.one_apply_ne h]
  rw [e, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- The input is not unitary. -/
lemma dyM_not_unitary : dyM.val ∉ Matrix.unitaryGroup (Fin 3) ℂ := by
  intro h
  have h1 := (Matrix.mem_unitaryGroup_iff').1 h
  rw [star_eq_conjTranspose, dyM_val] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp only [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
  have h3 := congrArg Complex.re h2
  simp at h3
  norm_num at h3

set_option maxRecDepth 20000 in
/-- Cost, failure probability and soundness for the dyadic input `dyM` at precision `p = 1`.
Naming this proposition keeps the concrete output type out of the theorem signature
traversed by Lean's library suggestion index. -/
def DyMGuarantee (alg : Algo.Alg) : Prop :=
    ∃ (C Cw : ℝ) (k : ℕ), 0 < C ∧ 0 < Cw ∧
      (∀ m : ℕ, Algo.Rnd.ecost (alg 3 1 dyM m) ≤ C * ((3 + 1 + 8 + 2 : ℕ) : ℝ) ^ k) ∧
      (∀ m : ℕ, Algo.Rnd.prob (alg 3 1 dyM m) (fun o => o = none) ≤
        C * ((3 + 1 + 2 : ℕ) : ℝ) ^ k * (1 / 2) ^ m) ∧
      (∀ (m : ℕ) (o : Algo.Out 3), Algo.Rnd.Outs (alg 3 1 dyM m) (some o) →
        Algo.Sound Algo.KW Cw 1 dyM.val 1 o)

set_option maxRecDepth 20000 in
/-- **Theorem 2.2 at this input** (`Algo.CompileSpec`): an algorithm meeting the specification
has, for every cap, expected cost at most `C (3 + 1 + 8 + 2)^k` and failure probability at most
`C (3 + 1 + 2)^k 2^{−m}`, and every returned description is sound: it decodes to a circuit on
`qOf 3 = 4095` data qubits within `2^{−1}` of every unitary within `2^{−7}` of the input, in
particular of `1`. -/
theorem compileSpec_dyM {alg : Algo.Alg} (h : Algo.CompileSpec alg) : DyMGuarantee alg := by
  unfold DyMGuarantee
  obtain ⟨C, Cw, k, hC, hCw, h⟩ := h
  have hp : ‖dyM.val - 1‖ ≤ (1 / 2 : ℝ) ^ (1 + 6) := dyM_promise.le
  obtain ⟨h1, h2, h3⟩ := h 3 1 dyM (by norm_num) le_rfl 1 (one_mem _) hp
  refine ⟨C, Cw, k, hC, hCw, fun m => ?_, h2, h3⟩
  have e : ((3 + 1 + dyM.size + 2 : ℕ) : ℝ) = ((3 + 1 + 8 + 2 : ℕ) : ℝ) := by rw [dyM_size]
  rw [← e]
  exact h1 m

/-- The returned descriptions at `N = 3` are programs on `qOf 3 = 4095` data qubits. -/
example : Algo.Out 3 = (ℕ → Algo.KW.Desc (Fin 4095)) := by rw [Algo.Out, qOf_three]

/-! #### Template padding (`Phys/Pad.lean`)

The padding of `Phys/Pad.lean` is of a level's template, not of the dimension: `LevelImpl.pad I m`
appends `m` events of width zero. -/

/-- **Three zero-width events**: the area, the widths of the original events, the semantics and
the costs are unchanged, and the extra events have width zero. -/
theorem pad_three (I : LevelImpl) :
    (I.pad 3).area = I.area ∧ (∀ j : Fin 3, (I.pad 3).width (.inr j) = 0) ∧
      (∀ e : I.Ev, (I.pad 3).width (.inl e) = I.width e) ∧
      (∀ p : I.Prog, (I.pad 3).sem p = I.sem p) ∧
      (∀ lz L : ℕ, (I.pad 3).tcost lz L = I.tcost lz L ∧ (I.pad 3).wcost lz L = I.wcost lz L) :=
  ⟨LevelImpl.pad_area I 3, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

end DimThree

/-! ### The compiler of Section 8: a rejected attempt and a zero residual -/

section Compiler

open Algo Round Sec5

/-- **After a rejected draw the loop draws again**: an output of `m` further rounds is an output of
`m + 1` rounds whose first draw is rejected. -/
lemma outs_retry_reject {β : Type} (draw : Rnd β) (acc : β → Bool) (m : ℕ) {b : β}
    (hb : Rnd.Outs draw b) (hrej : acc b = false) {o : Option β}
    (ho : Rnd.Outs (Rnd.retry draw acc m) o) : Rnd.Outs (Rnd.retry draw acc (m + 1)) o := by
  simp only [Rnd.retry]
  rw [Rnd.outs_bind]
  exact ⟨b, hb, by rw [hrej]; exact ho⟩

/-- An accepted draw is returned. -/
lemma outs_retry_accept {β : Type} (draw : Rnd β) (acc : β → Bool) (m : ℕ) {b : β}
    (hb : Rnd.Outs draw b) (hacc : acc b = true) :
    Rnd.Outs (Rnd.retry draw acc (m + 1)) (some b) := by
  simp only [Rnd.retry]
  rw [Rnd.outs_bind]
  exact ⟨b, hb, by rw [hacc]; rfl⟩

/-- **A fair coin redrawn until it shows `true`**: the path that first draws `false` (rejected)
and then `true` returns `true` within two rounds. -/
example : Rnd.Outs (Rnd.retry (Rnd.coin Rnd.ret) id 2) (some true) :=
  outs_retry_reject (Rnd.coin Rnd.ret) id 1 (b := false) (Or.inr rfl) rfl
    (outs_retry_accept (Rnd.coin Rnd.ret) id 0 (b := true) (Or.inl rfl) rfl)

/-- **The failure bound `2^{−m}` of `Rnd.prob_retry_none` is attained** by a fair coin. -/
theorem prob_retry_coin (m : ℕ) :
    Rnd.prob (Rnd.retry (Rnd.coin Rnd.ret) id m) (fun o => o = none) = (1 / 2) ^ m := by
  classical
  induction m with
  | zero => simp [Rnd.retry, Rnd.prob_eq]
  | succ m ih =>
    simp only [Rnd.retry]
    rw [Rnd.prob_bind, Rnd.ex_coin, Rnd.ex_ret, Rnd.ex_ret]
    show (Rnd.prob (Rnd.ret (some true)) (fun o => o = none) +
      Rnd.prob (Rnd.retry (Rnd.coin Rnd.ret) id m) (fun o => o = none)) / 2 = _
    rw [ih, Rnd.prob_eq, Rnd.ex_ret, if_neg (by simp)]
    ring

/-- **The expected cost of redrawing a fair coin charged one operation per draw** is
`2 − 2^{1−m}` for the cap `m`: below, and tending to, the bound `2 · ecost draw = 2` of
`Rnd.ecost_retry`. -/
theorem ecost_retry_coin (m : ℕ) :
    Rnd.ecost (Rnd.retry (Rnd.tick 1 (Rnd.coin Rnd.ret)) id m) = 2 - 2 * (1 / 2) ^ m := by
  induction m with
  | zero => simp [Rnd.retry]
  | succ m ih =>
    simp only [Rnd.retry]
    rw [Rnd.ecost_bind]
    simp only [Rnd.ecost_tick, Rnd.ecost_coin, Rnd.ecost_ret, Rnd.ex_tick, Rnd.ex_coin,
      Rnd.ex_ret, id, if_true, Bool.false_eq_true, if_false, ih]
    push_cast
    ring

variable {l : ℕ} (hl : 4095 ≤ l) (F : SeedFamily l)
  (ac : STree F (Depth.kk l + 1) → Mat (shp l) (Depth.kk l + 1) → Om (shp l) (Depth.kk l + 1) → ℕ)

/-- The outputs of an attempt are the leaf draws. -/
lemma outs_attempt {S : STree F (Depth.kk l + 1)} {A : Mat (shp l) (Depth.kk l + 1)}
    {ω : Om (shp l) (Depth.kk l + 1)} :
    Rnd.Outs (attempt hl F ac S A) ω ↔
      Rnd.Outs (drawOm (gS l) (Depth.kk l + 1) (basesT hl _ S) A) ω := by
  unfold attempt
  rw [Rnd.outs_bind]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [Rnd.outs_tick, Rnd.outs_ret] at h
    rw [h]
    exact ha
  · intro h
    exact ⟨ω, h, rfl⟩

/-- **A rejected attempt followed by a new draw.** If a leaf draw `ω₁` of the tree `S` fails the
exact root test and a draw `ω₂` passes it, local re-rounding returns `ω₂` on the path that first
draws `ω₁`, rejects it and draws again with the same tree. -/
theorem rootLoop_reject_accept {S : STree F (Depth.kk l + 1)} {A : Mat (shp l) (Depth.kk l + 1)}
    {ω₁ ω₂ : Om (shp l) (Depth.kk l + 1)}
    (h₁ : Rnd.Outs (drawOm (gS l) (Depth.kk l + 1) (basesT hl _ S) A) ω₁)
    (hrej : ¬ RootOK hl F S A ω₁)
    (h₂ : Rnd.Outs (drawOm (gS l) (Depth.kk l + 1) (basesT hl _ S) A) ω₂)
    (hacc : RootOK hl F S A ω₂) (m : ℕ) :
    Rnd.Outs (rootLoop hl F ac (m + 2) S A) (some ω₂) :=
  outs_retry_reject _ _ (m + 1) ((outs_attempt hl F ac).2 h₁) (bdec_eq_false.2 hrej)
    (outs_retry_accept _ _ m ((outs_attempt hl F ac).2 h₂) (bdec_eq_true.2 hacc))

/-- **The stage after a rejected attempt**: with a tree returned by the basis search, the stage
returns the description generated from the second draw, and it passes the exact root test. -/
theorem stage_reject_accept (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ) (m : ℕ)
    {S : STree F (Depth.kk l + 1)} {A : Mat (shp l) (Depth.kk l + 1)}
    (hS : Rnd.Outs (search hl F tc (m + 2) (Depth.kk l + 1) A) (some S))
    {ω₁ ω₂ : Om (shp l) (Depth.kk l + 1)}
    (h₁ : Rnd.Outs (drawOm (gS l) (Depth.kk l + 1) (basesT hl _ S) A) ω₁)
    (hrej : ¬ RootOK hl F S A ω₁)
    (h₂ : Rnd.Outs (drawOm (gS l) (Depth.kk l + 1) (basesT hl _ S) A) ω₂)
    (hacc : RootOK hl F S A ω₂) :
    Rnd.Outs (stage hl F tc ac (m + 2) A) (some (genD hl (gS l) (Depth.kk l + 1) S A ω₂)) ∧
      ‖decBlock hl (genD hl (gS l) (Depth.kk l + 1) S A ω₂) - A‖ ≤ 2⁻¹ ^ 10 / 4 := by
  have h : Rnd.Outs (stage hl F tc ac (m + 2) A)
      (some (genD hl (gS l) (Depth.kk l + 1) S A ω₂)) := by
    unfold stage
    rw [Rnd.outs_bind]
    refine ⟨some S, hS, ?_⟩
    show Rnd.Outs (Rnd.bind (rootLoop hl F ac (m + 2) S A) fun o' => match o' with
      | none => Rnd.ret none
      | some ω => Rnd.ret (some (genD hl (gS l) (Depth.kk l + 1) S A ω))) _
    rw [Rnd.outs_bind]
    exact ⟨some ω₂, rootLoop_reject_accept hl F ac h₁ hrej h₂ hacc m, rfl⟩
  exact ⟨h, outs_stage hl F tc ac (m + 2) h⟩

/-- **A rejected seed pair followed by a new draw** in the basis search: if a seed pair fails the
compiler's local test at a node and another passes it, the node's search returns the second on
the path that draws the first, rejects it and draws again. -/
theorem node_reject_accept (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ) {h : ℕ}
    {A : Mat (shp l) (h + 1)} {sd₁ sd₂ : SeedPair F h}
    (h₁ : Rnd.Outs (Rnd.pairR (Rnd.bitsR (F.r h)) (Rnd.bitsR (F.r h))) sd₁)
    (hrej : ¬ NodeOK hl F A sd₁)
    (h₂ : Rnd.Outs (Rnd.pairR (Rnd.bitsR (F.r h)) (Rnd.bitsR (F.r h))) sd₂)
    (hacc : NodeOK hl F A sd₂) (m : ℕ) :
    Rnd.Outs (Rnd.retry (nodeDraw F tc h A) (fun sd => bdec (NodeOK hl F A sd)) (m + 2))
      (some sd₂) := by
  have hd : ∀ {sd}, Rnd.Outs (Rnd.pairR (Rnd.bitsR (F.r h)) (Rnd.bitsR (F.r h))) sd →
      Rnd.Outs (nodeDraw F tc h A) sd := fun {sd} hsd => by
    unfold nodeDraw
    rw [Rnd.outs_bind]
    exact ⟨sd, hsd, rfl⟩
  exact outs_retry_reject _ _ (m + 1) (hd h₁) (bdec_eq_false.2 hrej)
    (outs_retry_accept _ _ m (hd h₂) (bdec_eq_true.2 hacc))

/-! #### A zero residual -/

/-- **The residual update of an exact block is zero**: `2 (A − B) = 0`. -/
theorem nextT_exact {A : Mat (shp l) (Depth.kk l + 1)} {x : FDesc F (Depth.kk l + 1)}
    (hx : decBlock hl x = A) : nextT hl F A x = 0 := by
  rw [nextT, hx, sub_self, smul_zero]

/-- An exact block passes the root test, and the chain continues from the zero target. -/
theorem chainOK_exact {A : Mat (shp l) (Depth.kk l + 1)} {x : FDesc F (Depth.kk l + 1)}
    (xs : List (FDesc F (Depth.kk l + 1))) (hx : decBlock hl x = A) :
    ChainOK hl F A (x :: xs) ↔ ChainOK hl F 0 xs := by
  have h0 : ‖decBlock hl x - A‖ ≤ 2⁻¹ ^ 10 / 4 := by
    rw [hx, sub_self, norm_zero]; positivity
  simp only [ChainOK, nextT_exact hl F hx]
  exact ⟨fun h => h.2, fun h => ⟨h0, h⟩⟩

/-- **The stages after an exact block**: the next stage runs on the zero target. -/
theorem stages_exact (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ)
    (rc : Mat (shp l) (Depth.kk l + 1) → FDesc F (Depth.kk l + 1) → ℕ) (m P : ℕ)
    {A : Mat (shp l) (Depth.kk l + 1)} {x : FDesc F (Depth.kk l + 1)}
    {ys : List (FDesc F (Depth.kk l + 1))}
    (hx : Rnd.Outs (stage hl F tc ac m A) (some x)) (hex : decBlock hl x = A)
    (hys : Rnd.Outs (stages hl F tc ac rc m P 0) (some ys)) :
    Rnd.Outs (stages hl F tc ac rc m (P + 1) A) (some (x :: ys)) := by
  unfold stages
  rw [Rnd.outs_bind]
  refine ⟨some x, hx, ?_⟩
  show Rnd.Outs (Rnd.tick (rc A x) (Rnd.bind (stages hl F tc ac rc m P (nextT hl F A x)) fun r =>
    Rnd.ret (r.map (x :: ·)))) _
  rw [Rnd.outs_tick, nextT_exact hl F hex, Rnd.outs_bind]
  exact ⟨some ys, hys, rfl⟩

end Compiler

/-- **An exact block in the residual chain of Eq. (31)**: the next residual is zero, and the
weighted sum of the blocks so far is exactly `A₀ / 2` (Eq. (258) with no remainder). -/
theorem resid_exact {n : Type*} [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℂ)
    (B : ℕ → Matrix n n ℂ) (j : ℕ) (hj : B j = Precision.resid A₀ B j) :
    Precision.resid A₀ B (j + 1) = 0 ∧
      ∑ i ∈ Finset.range (j + 1), ((2⁻¹ : ℂ) ^ (i + 1)) • B i = (2⁻¹ : ℂ) • A₀ := by
  have h0 : Precision.resid A₀ B (j + 1) = 0 := by
    rw [Precision.resid, ← hj, sub_self, smul_zero]
  refine ⟨h0, ?_⟩
  rw [Precision.resid_sum, h0, smul_zero, sub_zero]

end Regression

end Graded
