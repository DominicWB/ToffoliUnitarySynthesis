import GradedSynthesis.Gen.LeafBProg
import GradedSynthesis.Micro.Scan

/-!
# Counted generation of the decoder's straight-line programs (Section 5.4 leaves)

The microleaf decoder is a straight-line Boolean program with absolute signal indices
(`Micro.SLP.G = BGate ℕ`), built by the builders of `Micro/Build.lean`, `Micro/StepBlocks.lean`,
`Micro/Step.lean` and `Micro/Scan.lean`. Its gate list is finite data computed from a few
numbers (offsets, widths); here every builder is mirrored by a counted computation (Theorem 2.2)
whose value is **the builder's output** (`*_val`) and whose cost is bounded explicitly
(`*_cost_le`, every arithmetic operand below `2^Z` costs at most `cB Z`). Register arguments
`x : ℕ → ℕ` become counted families `xR : ℕ → Cnt ℕ` with `(xR i).val = x i`.

* `iterBR` (generic iteration `Micro.SLP.iterB`, run forwards, the offset of the next block
  being the offset plus the length of the block), with a state relation (`iterBR_val`) and a
  step invariant (`iterBR_cost_le`);
* `muxBR`, `shStageR`, `shStepR`, `shBR`: the multiplexer and the barrel shifter;
* `modeBR`, `flag1BR`, `flag2BR`, `nltGatesR`, `nltBR`, `nltOutR`, `decGatesR`, `decBR`,
  `incGatesR`, `incBR`, `outGatesR`, `outBR`, `osBR`: the sub-blocks of one decoder step;
* `SSR`: a decoder state with counted register families; `dsigR`, `stepGR`, `stepSR`: one step;
  `scanStepR`, `scanBR`, `initSSR`, `lookBR`: the scan and the per-slot lookup circuit.
-/

open Graded.Micro.SLP

namespace Graded

namespace Gen

open Exec

namespace Micro

namespace SLP

/-! ### Iteration -/

section Iter

variable {σ σ' : Type}

/-- **The iteration run forwards**: `k` steps from step `i` at offset `n'` with state `s`. -/
def iterF (st : ℕ → ℕ → σ → List G × σ) : ℕ → ℕ → ℕ → σ → List G × σ
  | 0, _, _, s => ([], s)
  | k + 1, i, n', s =>
    ((st i n' s).1 ++ (iterF st k (i + 1) (n' + (st i n' s).1.length) (st i n' s).2).1,
      (iterF st k (i + 1) (n' + (st i n' s).1.length) (st i n' s).2).2)

lemma iterB_add (st : ℕ → ℕ → σ → List G × σ) (n : ℕ) (s₀ : σ) : ∀ k i,
    iterB st n s₀ (i + k) =
      ((iterB st n s₀ i).1 ++
        (iterF st k i (n + (iterB st n s₀ i).1.length) (iterB st n s₀ i).2).1,
        (iterF st k i (n + (iterB st n s₀ i).1.length) (iterB st n s₀ i).2).2)
  | 0, i => by simp [iterF]
  | k + 1, i => by
    rw [show i + (k + 1) = (i + 1) + k by ring, iterB_add st n s₀ k (i + 1)]
    simp only [iterB, iterF, List.length_append, List.append_assoc, Nat.add_assoc]

/-- **The iteration is the forward iteration from step `0`.** -/
lemma iterB_eq_iterF (st : ℕ → ℕ → σ → List G × σ) (n : ℕ) (s₀ : σ) (M : ℕ) :
    iterB st n s₀ M = iterF st M 0 n s₀ := by
  have h := iterB_add st n s₀ M 0
  simp only [Nat.zero_add, iterB, List.nil_append, List.length_nil, Nat.add_zero] at h
  rw [h]

/-- **The counted iteration**, forwards: the block of step `i` at offset `n'`, then the rest at
offset `n' + |block|`. -/
def iterGo (stR : ℕ → ℕ → σ' → Cnt (List G × σ')) : ℕ → ℕ → ℕ → σ' → Cnt (List G × σ')
  | 0, _, _, s => pure ([], s)
  | k + 1, i, n', s => do
    let p ← stR i n' s
    let len ← lenC p.1
    let n'' ← addN n' len
    let i' ← addN i 1
    let q ← iterGo stR k i' n'' p.2
    let l ← appendC p.1 q.1
    pure (l, q.2)

/-- **The counted iteration** (`Micro.SLP.iterB`): `M` steps from step `0` at offset `n`. -/
def iterBR (stR : ℕ → ℕ → σ' → Cnt (List G × σ')) (n : ℕ) (s₀ : σ') (M : ℕ) :
    Cnt (List G × σ') :=
  iterGo stR M 0 n s₀

lemma iterGo_val (st : ℕ → ℕ → σ → List G × σ) (stR : ℕ → ℕ → σ' → Cnt (List G × σ'))
    (R : σ' → σ → Prop)
    (hst : ∀ i n' s' s, R s' s →
      (stR i n' s').val.1 = (st i n' s).1 ∧ R (stR i n' s').val.2 (st i n' s).2) :
    ∀ k i n' s' s, R s' s →
      (iterGo stR k i n' s').val.1 = (iterF st k i n' s).1 ∧
        R (iterGo stR k i n' s').val.2 (iterF st k i n' s).2
  | 0, _, _, _, _, h => ⟨rfl, h⟩
  | k + 1, i, n', s', s, h => by
    obtain ⟨h1, h2⟩ := hst i n' s' s h
    have ih := iterGo_val st stR R hst k (i + 1) (n' + (st i n' s).1.length) _ _ h2
    simp only [iterGo, iterF, val_bind, lenC_val, addN_val, appendC_val, val_pure, h1]
    exact ⟨by rw [ih.1], ih.2⟩

/-- **The counted iteration computes the iteration**, for a step that preserves a relation
between counted and abstract states. -/
theorem iterBR_val (st : ℕ → ℕ → σ → List G × σ) (stR : ℕ → ℕ → σ' → Cnt (List G × σ'))
    (R : σ' → σ → Prop)
    (hst : ∀ i n' s' s, R s' s →
      (stR i n' s').val.1 = (st i n' s).1 ∧ R (stR i n' s').val.2 (st i n' s).2)
    (n : ℕ) (s₀' : σ') (s₀ : σ) (h₀ : R s₀' s₀) (M : ℕ) :
    (iterBR stR n s₀' M).val.1 = (iterB st n s₀ M).1 ∧
      R (iterBR stR n s₀' M).val.2 (iterB st n s₀ M).2 := by
  rw [iterB_eq_iterF]
  exact iterGo_val st stR R hst M 0 n s₀' s₀ h₀

lemma iterGo_cost_le {Z : ℕ} (stR : ℕ → ℕ → σ' → Cnt (List G × σ'))
    (Inv : ℕ → ℕ → σ' → Prop) (M C L N : ℕ) (hN : N < 2 ^ Z) (hM : M ≤ N)
    (hstep : ∀ i n' s, i < M → Inv i n' s →
      (stR i n' s).cost ≤ C ∧ (stR i n' s).val.1.length ≤ L ∧
        n' + (stR i n' s).val.1.length ≤ N ∧
          Inv (i + 1) (n' + (stR i n' s).val.1.length) (stR i n' s).val.2) :
    ∀ k i n' s, i + k ≤ M → Inv i n' s →
      (iterGo stR k i n' s).cost ≤ k * (C + (L + 2) * cB Z + L + 1)
  | 0, _, _, _, _, _ => by simp [iterGo]
  | k + 1, i, n', s, hk, hI => by
    obtain ⟨hc, hl, hn, hI'⟩ := hstep i n' s (by omega) hI
    have ih := iterGo_cost_le stR Inv M C L N hN hM hstep k (i + 1)
      (n' + (stR i n' s).val.1.length) _ (by omega) hI'
    simp only [iterGo, cost_bind, lenC_val, addN_val, addN_cost, appendC_cost, cost_pure]
    have h1 := lenC_cost_le (l := (stR i n' s).val.1) (Z := Z) (by omega)
    have h2 : cN n' (stR i n' s).val.1.length ≤ cB Z := cN_le_cB (by omega) (by omega)
    have h3 : cN i 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
    have h4 : (stR i n' s).val.1.length * cB Z ≤ L * cB Z := Nat.mul_le_mul_right _ hl
    rw [Nat.succ_mul]
    nlinarith

/-- **The cost of the counted iteration**: with a step invariant under which every step costs at
most `C`, has at most `L` gates and ends at an offset at most `N < 2^Z` (and `M ≤ N`). -/
theorem iterBR_cost_le {Z : ℕ} (stR : ℕ → ℕ → σ' → Cnt (List G × σ'))
    (Inv : ℕ → ℕ → σ' → Prop) (M C L N : ℕ) (hN : N < 2 ^ Z) (hM : M ≤ N)
    (hstep : ∀ i n' s, i < M → Inv i n' s →
      (stR i n' s).cost ≤ C ∧ (stR i n' s).val.1.length ≤ L ∧
        n' + (stR i n' s).val.1.length ≤ N ∧
          Inv (i + 1) (n' + (stR i n' s).val.1.length) (stR i n' s).val.2)
    (n : ℕ) (s₀ : σ') (h₀ : Inv 0 n s₀) :
    (iterBR stR n s₀ M).cost ≤ M * (C + (L + 2) * cB Z + L + 1) :=
  iterGo_cost_le stR Inv M C L N hN hM hstep M 0 n s₀ (by omega) h₀

/-- An invariant of the counted iteration (e.g. the offset and the costs of the state). -/
theorem iterGo_inv (stR : ℕ → ℕ → σ' → Cnt (List G × σ')) (Inv : ℕ → ℕ → σ' → Prop)
    (M : ℕ)
    (hstep : ∀ i n' s, i < M → Inv i n' s →
      Inv (i + 1) (n' + (stR i n' s).val.1.length) (stR i n' s).val.2) :
    ∀ k i n' s, i + k ≤ M → Inv i n' s →
      Inv (i + k) (n' + (iterGo stR k i n' s).val.1.length) (iterGo stR k i n' s).val.2
  | 0, i, n', s, _, h => by simpa [iterGo] using h
  | k + 1, i, n', s, hk, h => by
    have h' := hstep i n' s (by omega) h
    have ih := iterGo_inv stR Inv M hstep k (i + 1) _ _ (by omega) h'
    simp only [iterGo, val_bind, lenC_val, addN_val, appendC_val, val_pure,
      List.length_append]
    rw [show i + (k + 1) = i + 1 + k by ring, ← Nat.add_assoc]
    exact ih

/-- **The invariant after the counted iteration.** -/
theorem iterBR_inv (stR : ℕ → ℕ → σ' → Cnt (List G × σ')) (Inv : ℕ → ℕ → σ' → Prop)
    (M : ℕ)
    (hstep : ∀ i n' s, i < M → Inv i n' s →
      Inv (i + 1) (n' + (stR i n' s).val.1.length) (stR i n' s).val.2)
    (n : ℕ) (s₀ : σ') (h₀ : Inv 0 n s₀) :
    Inv M (n + (iterBR stR n s₀ M).val.1.length) (iterBR stR n s₀ M).val.2 := by
  have := iterGo_inv stR Inv M hstep M 0 n s₀ (by omega) h₀
  rw [Nat.zero_add] at this
  exact this

end Iter

/-! ### The multiplexer and the barrel shifter -/

/-- **The multiplexer** (`Micro.SLP.muxB`): `if s then a else b`, output at `n + 2`. -/
def muxBR (n s a b : ℕ) : Cnt (List G) := do
  let n1 ← addN n 1
  pure [gXor a b, gAnd s n, gXor b n1]

@[simp] lemma muxBR_val (n s a b : ℕ) : (muxBR n s a b).val = muxB n s a b := rfl

lemma muxBR_cost (n s a b : ℕ) : (muxBR n s a b).cost = cN n 1 := by
  simp [muxBR]

/-- One multiplexer of a shifter stage: output bit `i`. -/
def shCellR (n s f0 : ℕ) (inpR : ℕ → Cnt ℕ) (w sh : ℕ) (i : ℕ) : Cnt (List G) := do
  let t ← mulC 3 i
  let p ← addN n t
  let q ← addN i sh
  let c ← ltC q w
  let b ← inpR i
  if c then do
    let a ← inpR q
    muxBR p s a b
  else muxBR p s f0 b

lemma shCellR_val (n s f0 : ℕ) {inp : ℕ → ℕ} {inpR : ℕ → Cnt ℕ}
    (hinp : ∀ i, (inpR i).val = inp i) (w sh i : ℕ) :
    (shCellR n s f0 inpR w sh i).val =
      muxB (n + 3 * i) s (if i + sh < w then inp (i + sh) else f0) (inp i) := by
  by_cases h : i + sh < w
  · simp [shCellR, h, hinp]
  · simp [shCellR, h, hinp]

lemma length_shCellR (n s f0 : ℕ) (inpR : ℕ → Cnt ℕ) (w sh i : ℕ) :
    (shCellR n s f0 inpR w sh i).val.length = 3 := by
  by_cases h : i + sh < w
  · simp [shCellR, h]
  · simp [shCellR, h]

lemma shCellR_cost (n s f0 : ℕ) (inpR : ℕ → Cnt ℕ) (w sh i : ℕ) :
    (shCellR n s f0 inpR w sh i).cost = cN 3 i + cN n (3 * i) + cN i sh + cN (i + sh) w +
      (inpR i).cost + (if i + sh < w then (inpR (i + sh)).cost else 0) + cN (n + 3 * i) 1 := by
  by_cases h : i + sh < w
  · simp [shCellR, h, muxBR_cost]; ring
  · simp [shCellR, h, muxBR_cost]; ring

/-- **One shifter stage** (`Micro.SLP.shStage`): shift the register `inp` (width `w`) down by
`sh` if `s` holds; output bit `i` at `n + 3 i + 2`. -/
def shStageR (n s f0 : ℕ) (inpR : ℕ → Cnt ℕ) (w sh : ℕ) : Cnt (List G) := do
  let is ← rangeC w
  flatMapC (shCellR n s f0 inpR w sh) is

theorem shStageR_val (n s f0 : ℕ) {inp : ℕ → ℕ} {inpR : ℕ → Cnt ℕ}
    (hinp : ∀ i, (inpR i).val = inp i) (w sh : ℕ) :
    (shStageR n s f0 inpR w sh).val = shStage n s f0 inp w sh := by
  simp only [shStageR, val_bind, flatMapC_val, rangeC_val', shStage]
  exact List.flatMap_congr fun i _ => shCellR_val n s f0 hinp w sh i

lemma length_shStageR (n s f0 : ℕ) (inpR : ℕ → Cnt ℕ) (w sh : ℕ) :
    (shStageR n s f0 inpR w sh).val.length = 3 * w := by
  simp only [shStageR, val_bind, flatMapC_val, rangeC_val', List.length_flatMap,
    length_shCellR]
  simp [Nat.mul_comm]

/-- The cost of one shifter stage: with `inpR` costing at most `ci` below `w` and every operand
(`n + 3 w`, `w + sh`) below `2^Z`. -/
theorem shStageR_cost_le {Z : ℕ} (n s f0 : ℕ) (inpR : ℕ → Cnt ℕ) (w sh ci : ℕ)
    (hZ : n + 3 * w + sh + 3 < 2 ^ Z) (hi : ∀ i, i < w → (inpR i).cost ≤ ci) :
    (shStageR n s f0 inpR w sh).cost ≤ w * (6 * cB Z + 2 * ci + 5) := by
  simp only [shStageR, cost_bind, rangeC_val']
  have h1 := rangeC_cost_le' (n := w) (Z := Z) (by omega)
  have h2 := flatMapC_cost_le (shCellR n s f0 inpR w sh) (List.range w)
    (B := 5 * cB Z + 2 * ci + 4) (fun i hi' => by
      rw [List.mem_range] at hi'
      rw [length_shCellR, shCellR_cost]
      have e1 : cN 3 i ≤ cB Z := cN_le_cB (by omega) (by omega)
      have e2 : cN n (3 * i) ≤ cB Z := cN_le_cB (by omega) (by omega)
      have e3 : cN i sh ≤ cB Z := cN_le_cB (by omega) (by omega)
      have e4 : cN (i + sh) w ≤ cB Z := cN_le_cB (by omega) (by omega)
      have e5 : cN (n + 3 * i) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
      have e6 := hi i hi'
      have e7 : (if i + sh < w then (inpR (i + sh)).cost else 0) ≤ ci := by
        split_ifs with hc
        · exact hi _ hc
        · exact Nat.zero_le _
      omega)
  rw [List.length_range] at h2
  nlinarith

/-- **One stage of the barrel shifter** (`Micro.SLP.shStep`): shift by `2^j` if the shift bit
`sx j` is set; the output register `i ↦ n + 3 i + 2`. -/
def shStepR (sxR : ℕ → Cnt ℕ) (f0 w : ℕ) (j n : ℕ) (regR : ℕ → Cnt ℕ) :
    Cnt (List G × (ℕ → Cnt ℕ)) := do
  let sj ← sxR j
  let sh ← pow2C j
  let l ← shStageR n sj f0 regR w sh
  pure (l, fun i => do
    let t ← mulC 3 i
    let a ← addN n t
    addN a 2)

/-- **The barrel shifter** (`Micro.SLP.shB`). -/
def shBR (sxR : ℕ → Cnt ℕ) (f0 w ns n : ℕ) (uR : ℕ → Cnt ℕ) : Cnt (List G × (ℕ → Cnt ℕ)) :=
  iterBR (shStepR sxR f0 w) n uR ns

/-- The relation between counted and abstract registers. -/
def RegRel (xR : ℕ → Cnt ℕ) (x : ℕ → ℕ) : Prop := ∀ i, (xR i).val = x i

theorem shStepR_val {sx : ℕ → ℕ} {sxR : ℕ → Cnt ℕ} (hsx : RegRel sxR sx) (f0 w j n : ℕ)
    {reg : ℕ → ℕ} {regR : ℕ → Cnt ℕ} (hreg : RegRel regR reg) :
    (shStepR sxR f0 w j n regR).val.1 = (shStep sx f0 w j n reg).1 ∧
      RegRel (shStepR sxR f0 w j n regR).val.2 (shStep sx f0 w j n reg).2 := by
  refine ⟨?_, fun i => ?_⟩
  · simp only [shStepR, val_bind, val_pure, shStep, pow2C_val, hsx j]
    exact shStageR_val n (sx j) f0 hreg w (2 ^ j)
  · simp [shStepR, shStep]

/-- **The barrel shifter computes the shifter's gates and output register.** -/
theorem shBR_val {sx : ℕ → ℕ} {sxR : ℕ → Cnt ℕ} (hsx : RegRel sxR sx) (f0 w ns n : ℕ)
    {u : ℕ → ℕ} {uR : ℕ → Cnt ℕ} (hu : RegRel uR u) :
    (shBR sxR f0 w ns n uR).val.1 = (shB sx f0 w ns n u).1 ∧
      RegRel (shBR sxR f0 w ns n uR).val.2 (shB sx f0 w ns n u).2 :=
  iterBR_val (shStep sx f0 w) (shStepR sxR f0 w) RegRel
    (fun j n' _ _ h => shStepR_val hsx f0 w j n' h) n uR u hu ns

lemma length_shStepR (sxR : ℕ → Cnt ℕ) (f0 w j n : ℕ) (regR : ℕ → Cnt ℕ) :
    (shStepR sxR f0 w j n regR).val.1.length = 3 * w := by
  simp only [shStepR, val_bind, val_pure]
  exact length_shStageR _ _ _ _ _ _

/-- **The cost of the barrel shifter**: with the shift bits costing at most `cs`, the input
register at most `cu ≤ 3 cB Z` below `w`, and `n + 3 w ns + 3 w + 2^ns + 3 < 2^Z`. -/
theorem shBR_cost_le {Z : ℕ} (sxR : ℕ → Cnt ℕ) (f0 w ns n : ℕ) (uR : ℕ → Cnt ℕ) (cs : ℕ)
    (hZ : n + 3 * w * ns + 3 * w + 2 ^ ns + 3 < 2 ^ Z)
    (hsx : ∀ j, j < ns → (sxR j).cost ≤ cs) (hu : ∀ i, i < w → (uR i).cost ≤ 3 * cB Z) :
    (shBR sxR f0 w ns n uR).cost ≤
      ns * (cs + ns * cB Z + w * (12 * cB Z + 5) + (3 * w + 2) * cB Z + 3 * w + 1) := by
  have hnsZ : ns < Z := by
    have : 2 ^ ns < 2 ^ Z := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  let Inv : ℕ → ℕ → (ℕ → Cnt ℕ) → Prop := fun j n' reg =>
    n' = n + 3 * w * j ∧ ∀ i, i < w → (reg i).cost ≤ 3 * cB Z
  have hns2 : ns < 2 ^ ns := Nat.lt_two_pow_self
  refine iterBR_cost_le (shStepR sxR f0 w) Inv ns
    (cs + ns * cB Z + w * (12 * cB Z + 5)) (3 * w) (n + 3 * w * ns + ns) (by omega)
    (by omega) ?_ n uR ⟨by ring, hu⟩
  intro j n' reg hj ⟨hn', hreg⟩
  rw [length_shStepR]
  have hjZ : j + 1 ≤ Z := by omega
  have hp : 2 ^ j ≤ 2 ^ ns := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwj : n + 3 * w * j + 3 * w ≤ n + 3 * w * ns := by nlinarith
  refine ⟨?_, le_rfl, by omega, by rw [hn']; ring, fun i hi => ?_⟩
  · simp only [shStepR, cost_bind, cost_pure, pow2C_val]
    have h1 := hsx j hj
    have h2 := pow2C_cost_le j
    have h3 : j * cB (j + 1) ≤ ns * cB Z :=
      Nat.mul_le_mul (by omega) (cB_mono hjZ)
    have h4 := shStageR_cost_le (Z := Z) n' (sxR j).val f0 reg w (2 ^ j) (3 * cB Z)
      (by omega) hreg
    nlinarith
  · simp only [shStepR, val_bind, val_pure, cost_bind, mulC_cost, mulC_val, addN_cost,
      addN_val]
    have e1 : cN 3 i ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e2 : cN n' (3 * i) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e3 : cN (n' + 3 * i) 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
    omega


/-! ### The sub-blocks of one decoder step -/

/-- **The mode block** (`Micro.SLP.modeB`). -/
def modeBR (n mB1 mB x : ℕ) : Cnt (List G) := do
  let n1 ← addN n 1
  pure [gAndN mB1 x, gAnd mB1 x, gOr mB n1]

@[simp] lemma modeBR_val (n mB1 mB x : ℕ) : (modeBR n mB1 mB x).val = modeB n mB1 mB x := rfl
@[simp] lemma modeBR_cost (n mB1 mB x : ℕ) : (modeBR n mB1 mB x).cost = cN n 1 := by
  simp [modeBR]
@[simp] lemma length_modeBR (n mB1 mB x : ℕ) : (modeBR n mB1 mB x).val.length = 3 := rfl

/-- **The first flags** (`Micro.SLP.flag1B`): no arithmetic. -/
def flag1BR (n x m0 fd : ℕ) : Cnt (List G) := pure [gAndN x m0, gAndN n fd]

@[simp] lemma flag1BR_val (n x m0 fd : ℕ) : (flag1BR n x m0 fd).val = flag1B n x m0 fd := rfl
@[simp] lemma flag1BR_cost (n x m0 fd : ℕ) : (flag1BR n x m0 fd).cost = 0 := rfl

/-- **The second flags** (`Micro.SLP.flag2B`): no arithmetic. -/
def flag2BR (n wf nlt fd : ℕ) : Cnt (List G) := pure [gAndN wf nlt, gAnd wf nlt, gOr fd n]

@[simp] lemma flag2BR_val (n wf nlt fd : ℕ) : (flag2BR n wf nlt fd).val = flag2B n wf nlt fd :=
  rfl
@[simp] lemma flag2BR_cost (n wf nlt fd : ℕ) : (flag2BR n wf nlt fd).cost = 0 := rfl

/-- **The output sign block** (`Micro.SLP.osB`): no arithmetic. -/
def osBR (n hit sg os : ℕ) : Cnt (List G) := pure [gAnd hit sg, gXor os n]

@[simp] lemma osBR_val (n hit sg os : ℕ) : (osBR n hit sg os).val = osB n hit sg os := rfl
@[simp] lemma osBR_cost (n hit sg os : ℕ) : (osBR n hit sg os).cost = 0 := rfl

/-- The gates of position `i` of the comparison `r ≥ 2^e` (`Micro.SLP.nltGates`). -/
def nltGatesR (n : ℕ) (dR rR : ℕ → Cnt ℕ) (f0 i : ℕ) : Cnt (List G) := do
  let di ← dR i
  let ri ← rR i
  let t ← mulC 3 i
  let a ← addN n t
  let a1 ← addN a 1
  let z ← eqN i 0
  if z then pure [gOr f0 di, gAnd a ri, gOr f0 a1]
  else do
    let i1 ← subC i 1
    let t' ← mulC 3 i1
    let b ← addN n t'
    let b2 ← addN b 2
    pure [gOr b di, gAnd a ri, gOr b2 a1]

lemma nltGatesR_val (n : ℕ) {d r : ℕ → ℕ} {dR rR : ℕ → Cnt ℕ} (hd : RegRel dR d)
    (hr : RegRel rR r) (f0 i : ℕ) : (nltGatesR n dR rR f0 i).val = nltGates n d r f0 i := by
  by_cases h : i = 0
  · subst h; simp [nltGatesR, nltGates, hd 0, hr 0]
  · simp [nltGatesR, nltGates, h, hd i, hr i]

lemma length_nltGatesR (n : ℕ) (dR rR : ℕ → Cnt ℕ) (f0 i : ℕ) :
    (nltGatesR n dR rR f0 i).val.length = 3 := by
  by_cases h : i = 0 <;> simp [nltGatesR, h]

lemma nltGatesR_cost_le {Z : ℕ} (n : ℕ) (dR rR : ℕ → Cnt ℕ) (f0 i : ℕ)
    (hZ : n + 3 * i + 3 < 2 ^ Z) :
    (nltGatesR n dR rR f0 i).cost ≤ (dR i).cost + (rR i).cost + 8 * cB Z := by
  have e1 : cN 3 i ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN n (3 * i) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 : cN (n + 3 * i) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e4 : cN i 0 ≤ cB Z := cN_le_cB (by omega) (by omega)
  by_cases h : i = 0
  · subst h; simp [nltGatesR] at e1 e2 e3 e4 ⊢; omega
  · have e5 : cN i 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e6 : cN 3 (i - 1) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e7 : cN n (3 * (i - 1)) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e8 : cN (n + 3 * (i - 1)) 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
    simp [nltGatesR, h]
    omega

/-- **The comparison `r ≥ 2^e`** (`Micro.SLP.nltB`). -/
def nltBR (n : ℕ) (dR rR : ℕ → Cnt ℕ) (f0 w : ℕ) : Cnt (List G) := do
  let is ← rangeC w
  flatMapC (nltGatesR n dR rR f0) is

theorem nltBR_val (n : ℕ) {d r : ℕ → ℕ} {dR rR : ℕ → Cnt ℕ} (hd : RegRel dR d)
    (hr : RegRel rR r) (f0 w : ℕ) : (nltBR n dR rR f0 w).val = nltB n d r f0 w := by
  simp only [nltBR, val_bind, flatMapC_val, rangeC_val', nltB]
  exact List.flatMap_congr fun i _ => nltGatesR_val n hd hr f0 i

lemma length_nltBR (n : ℕ) (dR rR : ℕ → Cnt ℕ) (f0 w : ℕ) :
    (nltBR n dR rR f0 w).val.length = 3 * w := by
  simp only [nltBR, val_bind, flatMapC_val, rangeC_val', List.length_flatMap,
    length_nltGatesR]
  simp [Nat.mul_comm]

theorem nltBR_cost_le {Z : ℕ} (n : ℕ) (dR rR : ℕ → Cnt ℕ) (f0 w cd cr : ℕ)
    (hZ : n + 3 * w + 3 < 2 ^ Z) (hd : ∀ i, i < w → (dR i).cost ≤ cd)
    (hr : ∀ i, i < w → (rR i).cost ≤ cr) :
    (nltBR n dR rR f0 w).cost ≤ w * (cd + cr + 9 * cB Z + 4) := by
  simp only [nltBR, cost_bind, rangeC_val']
  have h1 := rangeC_cost_le' (n := w) (Z := Z) (by omega)
  have h2 := flatMapC_cost_le (nltGatesR n dR rR f0) (List.range w)
    (B := cd + cr + 8 * cB Z + 4) (fun i hi => by
      rw [List.mem_range] at hi
      rw [length_nltGatesR]
      have := nltGatesR_cost_le (Z := Z) n dR rR f0 i (by omega)
      have := hd i hi
      have := hr i hi
      omega)
  rw [List.length_range] at h2
  nlinarith

/-- The output signal of the comparison (`Micro.SLP.nltOut`). -/
def nltOutR (n f0 w : ℕ) : Cnt ℕ := do
  let z ← eqN w 0
  if z then pure f0 else do
    let w1 ← subC w 1
    let t ← mulC 3 w1
    let a ← addN n t
    addN a 2

@[simp] lemma nltOutR_val (n f0 w : ℕ) : (nltOutR n f0 w).val = nltOut n f0 w := by
  by_cases h : w = 0 <;> simp [nltOutR, nltOut, h]

lemma nltOutR_cost_le {Z : ℕ} (n f0 w : ℕ) (hZ : n + 3 * w + 3 < 2 ^ Z) :
    (nltOutR n f0 w).cost ≤ 5 * cB Z := by
  have e0 : cN w 0 ≤ cB Z := cN_le_cB (by omega) (by omega)
  by_cases h : w = 0
  · subst h; simp [nltOutR] at e0 ⊢; omega
  · have e1 : cN w 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e2 : cN 3 (w - 1) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e3 : cN n (3 * (w - 1)) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e4 : cN (n + 3 * (w - 1)) 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
    simp [nltOutR, h]
    omega

/-- The gates of position `i` of the conditional subtraction (`Micro.SLP.decGates`). -/
def decGatesR (n : ℕ) (dR rR : ℕ → Cnt ℕ) (dec f0 i : ℕ) : Cnt (List G) := do
  let di ← dR i
  let ri ← rR i
  let t ← mulC 4 i
  let a ← addN n t
  let a1 ← addN a 1
  let a2 ← addN a 2
  let z ← eqN i 0
  if z then pure [gAndN f0 f0, gOr di a, gAnd dec a1, gXor ri a2]
  else do
    let i1 ← subC i 1
    let t' ← mulC 4 i1
    let b ← addN n t'
    let b1 ← addN b 1
    let r1 ← rR i1
    pure [gAndN b1 r1, gOr di a, gAnd dec a1, gXor ri a2]

lemma decGatesR_val (n : ℕ) {d r : ℕ → ℕ} {dR rR : ℕ → Cnt ℕ} (hd : RegRel dR d)
    (hr : RegRel rR r) (dec f0 i : ℕ) :
    (decGatesR n dR rR dec f0 i).val = decGates n d r dec f0 i := by
  by_cases h : i = 0
  · subst h; simp [decGatesR, decGates, hd 0, hr 0]
  · simp [decGatesR, decGates, h, hd i, hr i, hr (i - 1)]

lemma length_decGatesR (n : ℕ) (dR rR : ℕ → Cnt ℕ) (dec f0 i : ℕ) :
    (decGatesR n dR rR dec f0 i).val.length = 4 := by
  by_cases h : i = 0 <;> simp [decGatesR, h]

lemma decGatesR_cost_le {Z : ℕ} (n : ℕ) (dR rR : ℕ → Cnt ℕ) (dec f0 i cr : ℕ)
    (hZ : n + 4 * i + 4 < 2 ^ Z) (hr : ∀ j, j ≤ i → (rR j).cost ≤ cr) :
    (decGatesR n dR rR dec f0 i).cost ≤ (dR i).cost + 2 * cr + 10 * cB Z := by
  have e1 : cN 4 i ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN n (4 * i) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 : cN (n + 4 * i) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3' : cN (n + 4 * i) 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e4 : cN i 0 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have r0 := hr i le_rfl
  by_cases h : i = 0
  · subst h; simp [decGatesR] at e1 e2 e3 e3' e4 ⊢; omega
  · have e5 : cN i 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e6 : cN 4 (i - 1) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e7 : cN n (4 * (i - 1)) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e8 : cN (n + 4 * (i - 1)) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
    have r1 := hr (i - 1) (by omega)
    simp [decGatesR, h]
    omega

/-- **The conditional subtraction of `2^e`** (`Micro.SLP.decB`). -/
def decBR (n : ℕ) (dR rR : ℕ → Cnt ℕ) (dec f0 w : ℕ) : Cnt (List G) := do
  let is ← rangeC w
  flatMapC (decGatesR n dR rR dec f0) is

theorem decBR_val (n : ℕ) {d r : ℕ → ℕ} {dR rR : ℕ → Cnt ℕ} (hd : RegRel dR d)
    (hr : RegRel rR r) (dec f0 w : ℕ) : (decBR n dR rR dec f0 w).val = decB n d r dec f0 w := by
  simp only [decBR, val_bind, flatMapC_val, rangeC_val', decB]
  exact List.flatMap_congr fun i _ => decGatesR_val n hd hr dec f0 i

lemma length_decBR (n : ℕ) (dR rR : ℕ → Cnt ℕ) (dec f0 w : ℕ) :
    (decBR n dR rR dec f0 w).val.length = 4 * w := by
  simp only [decBR, val_bind, flatMapC_val, rangeC_val', List.length_flatMap,
    length_decGatesR]
  simp [Nat.mul_comm]

theorem decBR_cost_le {Z : ℕ} (n : ℕ) (dR rR : ℕ → Cnt ℕ) (dec f0 w cd cr : ℕ)
    (hZ : n + 4 * w + 4 < 2 ^ Z) (hd : ∀ i, i < w → (dR i).cost ≤ cd)
    (hr : ∀ i, i < w → (rR i).cost ≤ cr) :
    (decBR n dR rR dec f0 w).cost ≤ w * (cd + 2 * cr + 11 * cB Z + 5) := by
  simp only [decBR, cost_bind, rangeC_val']
  have h1 := rangeC_cost_le' (n := w) (Z := Z) (by omega)
  have h2 := flatMapC_cost_le (decGatesR n dR rR dec f0) (List.range w)
    (B := cd + 2 * cr + 10 * cB Z + 5) (fun i hi => by
      rw [List.mem_range] at hi
      rw [length_decGatesR]
      have := decGatesR_cost_le (Z := Z) n dR rR dec f0 i cr (by omega)
        (fun j hj => hr j (by omega))
      have := hd i hi
      omega)
  rw [List.length_range] at h2
  nlinarith

/-- The gates of position `i` of the incrementer (`Micro.SLP.incGates`). -/
def incGatesR (n : ℕ) (pR : ℕ → Cnt ℕ) (c0 i : ℕ) : Cnt (List G) := do
  let pi ← pR i
  let z ← eqN i 0
  if z then pure [gXor pi c0, gAnd pi c0]
  else do
    let i1 ← subC i 1
    let t ← mulC 2 i1
    let b ← addN n t
    let b1 ← addN b 1
    pure [gXor pi b1, gAnd pi b1]

lemma incGatesR_val (n : ℕ) {p : ℕ → ℕ} {pR : ℕ → Cnt ℕ} (hp : RegRel pR p) (c0 i : ℕ) :
    (incGatesR n pR c0 i).val = incGates n p c0 i := by
  by_cases h : i = 0
  · subst h; simp [incGatesR, incGates, hp 0]
  · simp [incGatesR, incGates, h, hp i]

lemma length_incGatesR (n : ℕ) (pR : ℕ → Cnt ℕ) (c0 i : ℕ) :
    (incGatesR n pR c0 i).val.length = 2 := by
  by_cases h : i = 0 <;> simp [incGatesR, h]

lemma incGatesR_cost_le {Z : ℕ} (n : ℕ) (pR : ℕ → Cnt ℕ) (c0 i : ℕ)
    (hZ : n + 2 * i + 2 < 2 ^ Z) : (incGatesR n pR c0 i).cost ≤ (pR i).cost + 5 * cB Z := by
  have e4 : cN i 0 ≤ cB Z := cN_le_cB (by omega) (by omega)
  by_cases h : i = 0
  · subst h; simp [incGatesR] at e4 ⊢; omega
  · have e5 : cN i 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e6 : cN 2 (i - 1) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e7 : cN n (2 * (i - 1)) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e8 : cN (n + 2 * (i - 1)) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
    simp [incGatesR, h]
    omega

/-- **The incrementer** (`Micro.SLP.incB`). -/
def incBR (n : ℕ) (pR : ℕ → Cnt ℕ) (c0 k2 : ℕ) : Cnt (List G) := do
  let is ← rangeC k2
  flatMapC (incGatesR n pR c0) is

theorem incBR_val (n : ℕ) {p : ℕ → ℕ} {pR : ℕ → Cnt ℕ} (hp : RegRel pR p) (c0 k2 : ℕ) :
    (incBR n pR c0 k2).val = incB n p c0 k2 := by
  simp only [incBR, val_bind, flatMapC_val, rangeC_val', incB]
  exact List.flatMap_congr fun i _ => incGatesR_val n hp c0 i

lemma length_incBR (n : ℕ) (pR : ℕ → Cnt ℕ) (c0 k2 : ℕ) :
    (incBR n pR c0 k2).val.length = 2 * k2 := by
  simp only [incBR, val_bind, flatMapC_val, rangeC_val', List.length_flatMap, length_incGatesR]
  simp [Nat.mul_comm]

theorem incBR_cost_le {Z : ℕ} (n : ℕ) (pR : ℕ → Cnt ℕ) (c0 k2 cp : ℕ)
    (hZ : n + 2 * k2 + 2 < 2 ^ Z) (hp : ∀ i, i < k2 → (pR i).cost ≤ cp) :
    (incBR n pR c0 k2).cost ≤ k2 * (cp + 6 * cB Z + 3) := by
  simp only [incBR, cost_bind, rangeC_val']
  have h1 := rangeC_cost_le' (n := k2) (Z := Z) (by omega)
  have h2 := flatMapC_cost_le (incGatesR n pR c0) (List.range k2)
    (B := cp + 5 * cB Z + 3) (fun i hi => by
      rw [List.mem_range] at hi
      rw [length_incGatesR]
      have := incGatesR_cost_le (Z := Z) n pR c0 i (by omega)
      have := hp i hi
      omega)
  rw [List.length_range] at h2
  nlinarith

/-- The gates of position `i` of the output update (`Micro.SLP.outGates`). -/
def outGatesR (n hit : ℕ) (pR obR : ℕ → Cnt ℕ) (i : ℕ) : Cnt (List G) := do
  let pi ← pR i
  let oi ← obR i
  let t ← mulC 2 i
  let a ← addN n t
  pure [gAnd hit pi, gXor oi a]

lemma outGatesR_val (n hit : ℕ) {p ob : ℕ → ℕ} {pR obR : ℕ → Cnt ℕ} (hp : RegRel pR p)
    (hob : RegRel obR ob) (i : ℕ) : (outGatesR n hit pR obR i).val = outGates n hit p ob i := by
  simp [outGatesR, outGates, hp i, hob i]

lemma length_outGatesR (n hit : ℕ) (pR obR : ℕ → Cnt ℕ) (i : ℕ) :
    (outGatesR n hit pR obR i).val.length = 2 := by
  simp [outGatesR]

lemma outGatesR_cost (n hit : ℕ) (pR obR : ℕ → Cnt ℕ) (i : ℕ) :
    (outGatesR n hit pR obR i).cost = (pR i).cost + (obR i).cost + cN 2 i + cN n (2 * i) := by
  simp [outGatesR]; ring

/-- **The output update** (`Micro.SLP.outB`). -/
def outBR (n hit : ℕ) (pR obR : ℕ → Cnt ℕ) (k2 : ℕ) : Cnt (List G) := do
  let is ← rangeC k2
  flatMapC (outGatesR n hit pR obR) is

theorem outBR_val (n hit : ℕ) {p ob : ℕ → ℕ} {pR obR : ℕ → Cnt ℕ} (hp : RegRel pR p)
    (hob : RegRel obR ob) (k2 : ℕ) : (outBR n hit pR obR k2).val = outB n hit p ob k2 := by
  simp only [outBR, val_bind, flatMapC_val, rangeC_val', outB]
  exact List.flatMap_congr fun i _ => outGatesR_val n hit hp hob i

lemma length_outBR (n hit : ℕ) (pR obR : ℕ → Cnt ℕ) (k2 : ℕ) :
    (outBR n hit pR obR k2).val.length = 2 * k2 := by
  simp only [outBR, val_bind, flatMapC_val, rangeC_val', List.length_flatMap, length_outGatesR]
  simp [Nat.mul_comm]

theorem outBR_cost_le {Z : ℕ} (n hit : ℕ) (pR obR : ℕ → Cnt ℕ) (k2 cp co : ℕ)
    (hZ : n + 2 * k2 + 2 < 2 ^ Z) (hp : ∀ i, i < k2 → (pR i).cost ≤ cp)
    (ho : ∀ i, i < k2 → (obR i).cost ≤ co) :
    (outBR n hit pR obR k2).cost ≤ k2 * (cp + co + 3 * cB Z + 3) := by
  simp only [outBR, cost_bind, rangeC_val']
  have h1 := rangeC_cost_le' (n := k2) (Z := Z) (by omega)
  have h2 := flatMapC_cost_le (outGatesR n hit pR obR) (List.range k2)
    (B := cp + co + 2 * cB Z + 3) (fun i hi => by
      rw [List.mem_range] at hi
      rw [length_outGatesR, outGatesR_cost]
      have e1 : cN 2 i ≤ cB Z := cN_le_cB (by omega) (by omega)
      have e2 : cN n (2 * i) ≤ cB Z := cN_le_cB (by omega) (by omega)
      have := hp i hi
      have := ho i hi
      omega)
  rw [List.length_range] at h2
  nlinarith

end SLP

end Micro

end Gen

end Graded
