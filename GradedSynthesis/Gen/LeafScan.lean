import GradedSynthesis.Gen.LeafSLP

/-!
# Counted generation of the decoder scan (Section 5.4 leaves)

One step of the microleaf decoder (`Micro.SLP.stepG`, `Micro.SLP.stepS`) and the scan over the
program bits (`Micro.SLP.scanB`, `Micro.SLP.lookB`), as counted computations (Theorem 2.2).

The decoder state `Micro.SLP.SS` holds signal indices; its counted version `SSR` holds counted
register families (`SSRel`: the same values pointwise). A step reads the state and writes the
next state, whose registers are explicit affine functions of the offset of the step, except the
mode register, which shifts the previous mode register by one position (`stepSR`). The costs of
the registers stay bounded along the scan (`StCost`): the mode register at position `j` costs at
most `(3 j + 1) cB Z`, the other registers at most `3 cB Z` (or the cost of the initial remaining
count register).

* `dsigR`, `stepGR`, `stepSR`, `scanStepR`: one step (`stepGR_val`, `stepSR_val`,
  `stepGR_cost_le`, `stepSR_cost_le`);
* `initSSR`, `scanBR`, `lookBR`: the scan and the per-slot lookup circuit (`scanBR_val`,
  `lookBR_val`, `scanBR_cost_le`, `lookBR_cost_le`).
-/

open Graded.Micro.SLP

namespace Graded

namespace Gen

open Exec

namespace Micro

namespace SLP

/-! ### Counted decoder states -/

/-- **A decoder state with counted register families.** -/
structure SSR where
  /-- The mode one-hot register. -/
  m : ℕ → Cnt ℕ
  /-- The Pauli counter. -/
  p : ℕ → Cnt ℕ
  /-- The current sign. -/
  sg : ℕ
  /-- The remaining count. -/
  r : ℕ → Cnt ℕ
  /-- The found flag. -/
  fd : ℕ
  /-- The output Pauli index. -/
  ob : ℕ → Cnt ℕ
  /-- The output sign. -/
  os : ℕ

/-- The counted state computes the state's signals. -/
def SSRel (sR : SSR) (s : SS) : Prop :=
  RegRel sR.m s.m ∧ RegRel sR.p s.p ∧ sR.sg = s.sg ∧ RegRel sR.r s.r ∧ sR.fd = s.fd ∧
    RegRel sR.ob s.ob ∧ sR.os = s.os

/-- The cost bounds of the registers of a counted state: the mode register at position
`j ≤ B + 1` at most `(3 j + 1) cB Z`, the counter and the output index at most `3 cB Z` (below
`k2`), the remaining count at most `cr` (below `w`). -/
def StCost (B k2 w Z cr : ℕ) (sR : SSR) : Prop :=
  (∀ j, j ≤ B + 1 → (sR.m j).cost ≤ (3 * j + 1) * cB Z) ∧ (∀ j, j < k2 → (sR.p j).cost ≤ 3 * cB Z) ∧
    (∀ j, j < w → (sR.r j).cost ≤ cr) ∧ (∀ j, j < k2 → (sR.ob j).cost ≤ 3 * cB Z)

/-! ### One step -/

/-- **The exponent indicator** (`Micro.SLP.dsig`): `m (i + 1)` for `i ≤ B`, else `f0`. -/
def dsigR (B f0 : ℕ) (mR : ℕ → Cnt ℕ) (i : ℕ) : Cnt ℕ := do
  let c ← ltC B i
  if c then pure f0 else do
    let j ← addN i 1
    mR j

lemma dsigR_val (B f0 : ℕ) {m : ℕ → ℕ} {mR : ℕ → Cnt ℕ} (hm : RegRel mR m) :
    RegRel (dsigR B f0 mR) (dsig B f0 m) := by
  intro i
  by_cases h : B < i
  · simp [dsigR, dsig, h, show ¬ i ≤ B by omega]
  · simp [dsigR, dsig, h, show i ≤ B by omega, hm (i + 1)]

lemma dsigR_cost_le {Z : ℕ} (B f0 : ℕ) (mR : ℕ → Cnt ℕ) (i cm : ℕ) (hZ : B + i + 1 < 2 ^ Z)
    (hm : ∀ j, j ≤ B + 1 → (mR j).cost ≤ cm) : (dsigR B f0 mR i).cost ≤ 2 * cB Z + cm := by
  have e1 : cN B i ≤ cB Z := cN_le_cB (by omega) (by omega)
  by_cases h : B < i
  · simp [dsigR, h]; omega
  · have e2 : cN i 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e3 := hm (i + 1) (by omega)
    simp [dsigR, h]
    omega

/-- The offsets of the blocks of one step. -/
structure StepOff where
  /-- `n + 3`: the first flags. -/
  a1 : ℕ
  /-- `n + 3 + 2`: the comparison. -/
  a2 : ℕ
  /-- `n + 3 + 2 + 3 w`: the second flags (the hit flag). -/
  a3 : ℕ
  /-- `a3 + 3`: the subtraction. -/
  a4 : ℕ
  /-- `a4 + 4 w`: the incrementer. -/
  a5 : ℕ
  /-- `a5 + 2 k2`: the sign multiplexer. -/
  a6 : ℕ
  /-- `a6 + 3`: the output update. -/
  a7 : ℕ
  /-- `a7 + 2 k2`: the output sign. -/
  a8 : ℕ
  /-- The output of the comparison. -/
  no : ℕ

/-- The offsets of the blocks of one step at offset `n`. -/
def stepOffR (k2 w f0 n : ℕ) : Cnt StepOff := do
  let a1 ← addN n 3
  let a2 ← addN a1 2
  let w3 ← mulC 3 w
  let a3 ← addN a2 w3
  let a4 ← addN a3 3
  let w4 ← mulC 4 w
  let a5 ← addN a4 w4
  let k22 ← mulC 2 k2
  let a6 ← addN a5 k22
  let a7 ← addN a6 3
  let a8 ← addN a7 k22
  let no ← nltOutR a2 f0 w
  pure ⟨a1, a2, a3, a4, a5, a6, a7, a8, no⟩

lemma stepOffR_val (k2 w f0 n : ℕ) : (stepOffR k2 w f0 n).val =
    ⟨n + 3, n + 3 + 2, n + 3 + 2 + 3 * w, n + 3 + 2 + 3 * w + 3,
      n + 3 + 2 + 3 * w + 3 + 4 * w, n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2,
      n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2 + 3,
      n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2 + 3 + 2 * k2, nltOut (n + 3 + 2) f0 w⟩ := by
  simp [stepOffR]

lemma stepOffR_cost_le {Z : ℕ} (k2 w f0 n : ℕ) (hZ : n + stepLen k2 w < 2 ^ Z) :
    (stepOffR k2 w f0 n).cost ≤ 16 * cB Z := by
  unfold stepLen at hZ
  have o1 : cN n 3 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o3 : cN (n + 3) 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o4 : cN 3 w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o5 : cN (n + 3 + 2) (3 * w) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o7 : cN (n + 3 + 2 + 3 * w) 3 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o8 : cN 4 w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o9 : cN (n + 3 + 2 + 3 * w + 3) (4 * w) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o10 : cN 2 k2 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o11 : cN (n + 3 + 2 + 3 * w + 3 + 4 * w) (2 * k2) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o12 : cN (n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2) 3 ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have o13 : cN (n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2 + 3) (2 * k2) ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have p1 := nltOutR_cost_le (Z := Z) (n + 3 + 2) f0 w (by omega)
  simp only [stepOffR, cost_bind, addN_cost, addN_val, mulC_cost, mulC_val, cost_pure]
  omega

/-- **The gates of one decoder step** (`Micro.SLP.stepG`) at offset `n` with input bit signal
`x`. -/
def stepGR (B k2 w f0 n : ℕ) (sR : SSR) (x : ℕ) : Cnt (List G) := do
  let o ← stepOffR k2 w f0 n
  let B1 ← addN B 1
  let mB1 ← sR.m B1
  let mB ← sR.m B
  let m0 ← sR.m 0
  let a1' ← addN o.a1 1
  let a3' ← addN o.a3 1
  let l1 ← modeBR n mB1 mB x
  let l3 ← nltBR o.a2 (dsigR B f0 sR.m) sR.r f0 w
  let l5 ← decBR o.a4 (dsigR B f0 sR.m) sR.r a3' f0 w
  let l6 ← incBR o.a5 sR.p n k2
  let l7 ← muxBR o.a6 m0 x sR.sg
  let l8 ← outBR o.a7 o.a3 sR.p sR.ob k2
  let c8 ← appendC l8 (osB o.a8 o.a3 sR.sg sR.os)
  let c7 ← appendC l7 c8
  let c6 ← appendC l6 c7
  let c5 ← appendC l5 c6
  let c4 ← appendC (flag2B o.a3 a1' o.no sR.fd) c5
  let c3 ← appendC l3 c4
  let c2 ← appendC (flag1B o.a1 x m0 sR.fd) c3
  appendC l1 c2

/-- **The step's gates are the gates of `Micro.SLP.stepG`.** -/
theorem stepGR_val (B k2 w f0 n : ℕ) {s : SS} {sR : SSR} (h : SSRel sR s) (x : ℕ) :
    (stepGR B k2 w f0 n sR x).val = stepG B k2 w f0 n s x := by
  obtain ⟨hm, hp, hsg, hr, hfd, hob, hos⟩ := h
  simp only [stepGR, val_bind, stepOffR_val, addN_val, modeBR_val,
    nltBR_val _ (dsigR_val B f0 hm) hr, decBR_val _ (dsigR_val B f0 hm) hr,
    incBR_val _ hp, muxBR_val, outBR_val _ _ hp hob, appendC_val, hm (B + 1), hm B,
    hm 0, hsg, hfd, hos, stepG]

lemma length_stepGR (B k2 w f0 n : ℕ) (sR : SSR) (x : ℕ) :
    (stepGR B k2 w f0 n sR x).val.length = stepLen k2 w := by
  simp only [stepGR, val_bind, appendC_val, List.length_append, length_modeBR, length_nltBR,
    length_decBR, length_incBR, length_outBR, muxBR_val, length_flag1B, length_flag2B,
    length_muxB, length_osB, stepLen]
  ring

lemma stepGR_cost (B k2 w f0 n : ℕ) (sR : SSR) (x : ℕ) :
    (stepGR B k2 w f0 n sR x).cost = (stepOffR k2 w f0 n).cost + cN B 1 +
      (sR.m (B + 1)).cost + (sR.m B).cost + (sR.m 0).cost +
      cN (stepOffR k2 w f0 n).val.a1 1 + cN (stepOffR k2 w f0 n).val.a3 1 + cN n 1 +
      (nltBR (stepOffR k2 w f0 n).val.a2 (dsigR B f0 sR.m) sR.r f0 w).cost +
      (decBR (stepOffR k2 w f0 n).val.a4 (dsigR B f0 sR.m) sR.r
        ((stepOffR k2 w f0 n).val.a3 + 1) f0 w).cost +
      (incBR (stepOffR k2 w f0 n).val.a5 sR.p n k2).cost +
      cN (stepOffR k2 w f0 n).val.a6 1 +
      (outBR (stepOffR k2 w f0 n).val.a7 (stepOffR k2 w f0 n).val.a3 sR.p sR.ob k2).cost +
      (7 * w + 4 * k2 + 19) := by
  simp only [stepGR, cost_bind, addN_cost, addN_val, appendC_cost, appendC_val, modeBR_cost,
    muxBR_cost, length_modeBR, length_nltBR, length_decBR, length_incBR, length_outBR,
    muxBR_val, length_flag1B, length_flag2B, length_muxB]
  ring

private lemma stepCost_qw (w β B cr : ℕ) :
    w * (2 * β + (3 * B + 4) * β + cr + 9 * β + 4) +
      w * (2 * β + (3 * B + 4) * β + 2 * cr + 11 * β + 5) + 7 * w ≤
        w * ((9 * B + 51) * β + 3 * cr + 30) := by
  have h : (2 * β + (3 * B + 4) * β + cr + 9 * β + 4) +
      (2 * β + (3 * B + 4) * β + 2 * cr + 11 * β + 5) + 7 ≤ (9 * B + 51) * β + 3 * cr + 30 := by
    nlinarith
  calc _ = w * ((2 * β + (3 * B + 4) * β + cr + 9 * β + 4) +
        (2 * β + (3 * B + 4) * β + 2 * cr + 11 * β + 5) + 7) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

private lemma stepCost_qk (k2 β B cr : ℕ) :
    k2 * (3 * β + 6 * β + 3) + k2 * (3 * β + 3 * β + 3 * β + 3) + 4 * k2 ≤
      k2 * ((9 * B + 51) * β + 3 * cr + 30) := by
  have h : (3 * β + 6 * β + 3) + (3 * β + 3 * β + 3 * β + 3) + 4 ≤
      (9 * B + 51) * β + 3 * cr + 30 := by nlinarith
  calc _ = k2 * ((3 * β + 6 * β + 3) + (3 * β + 3 * β + 3 * β + 3) + 4) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

private lemma stepCost_qc (β B cr : ℕ) :
    3 * ((3 * B + 4) * β) + 21 * β + 19 ≤ (9 * B + 51) * β + 3 * cr + 30 := by
  nlinarith

private lemma stepCost_e (w k2 Y : ℕ) : (w + k2 + 1) * Y = w * Y + k2 * Y + Y := by ring

/-- **The cost of one step**: for a state with register costs `StCost B k2 w Z cr` and
`n + stepLen k2 w + B + 3 < 2^Z`, at most `(w + k2 + 1) ((9 B + 51) cB Z + 3 cr + 30)`. -/
theorem stepGR_cost_le {Z : ℕ} (B k2 w f0 n : ℕ) (sR : SSR) (x cr : ℕ)
    (hZ : n + stepLen k2 w + B + 3 < 2 ^ Z) (hs : StCost B k2 w Z cr sR) :
    (stepGR B k2 w f0 n sR x).cost ≤ (w + k2 + 1) * ((9 * B + 51) * cB Z + 3 * cr + 30) := by
  obtain ⟨hm, hp, hr, hob⟩ := hs
  have h0 := stepOffR_cost_le (Z := Z) k2 w f0 n (by omega)
  rw [stepGR_cost, stepOffR_val]
  dsimp only
  unfold stepLen at hZ
  have hm' : ∀ j, j ≤ B + 1 → (sR.m j).cost ≤ (3 * B + 4) * cB Z := fun j hj =>
    (hm j hj).trans (Nat.mul_le_mul_right _ (by omega))
  have c1 : cN B 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c2 := hm' (B + 1) le_rfl
  have c3 := hm' B (by omega)
  have c4 := hm' 0 (by omega)
  have c5 : cN (n + 3) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c6 : cN (n + 3 + 2 + 3 * w) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c7 : cN n 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c8 : cN (n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2) 1 ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have hd : ∀ i, i < w → (dsigR B f0 sR.m i).cost ≤ 2 * cB Z + (3 * B + 4) * cB Z :=
    fun i hi => dsigR_cost_le (Z := Z) B f0 sR.m i _ (by omega) hm'
  have p3 := nltBR_cost_le (Z := Z) (n + 3 + 2) (dsigR B f0 sR.m) sR.r f0 w _ cr (by omega)
    hd hr
  have p5 := decBR_cost_le (Z := Z) (n + 3 + 2 + 3 * w + 3) (dsigR B f0 sR.m) sR.r
    (n + 3 + 2 + 3 * w + 1) f0 w _ cr (by omega) hd hr
  have p6 := incBR_cost_le (Z := Z) (n + 3 + 2 + 3 * w + 3 + 4 * w) sR.p n k2 _ (by omega) hp
  have p8 := outBR_cost_le (Z := Z) (n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2 + 3)
    (n + 3 + 2 + 3 * w) sR.p sR.ob k2 _ _ (by omega) hp hob
  have qw := stepCost_qw w (cB Z) B cr
  have qk := stepCost_qk k2 (cB Z) B cr
  have qc := stepCost_qc (cB Z) B cr
  rw [stepCost_e]
  omega

/-- **The state after one step** (`Micro.SLP.stepS`). -/
def stepSR (B k2 w n : ℕ) (sR : SSR) : Cnt SSR := do
  let a1 ← addN n 3
  let a2 ← addN a1 2
  let w3 ← mulC 3 w
  let a3 ← addN a2 w3
  let a4 ← addN a3 3
  let w4 ← mulC 4 w
  let a5 ← addN a4 w4
  let k22 ← mulC 2 k2
  let a6 ← addN a5 k22
  let a7 ← addN a6 3
  let a8 ← addN a7 k22
  let sg ← addN a6 2
  let fd ← addN a3 2
  let os ← addN a8 1
  pure {
    m := fun i => do
      let z ← eqN i 0
      if z then pure n else do
        let c ← ltC B i
        if c then addN n 2 else do
          let j ← subC i 1
          sR.m j
    p := fun i => do
      let t ← mulC 2 i
      addN a5 t
    sg := sg
    r := fun i => do
      let t ← mulC 4 i
      let a ← addN a4 t
      addN a 3
    fd := fd
    ob := fun i => do
      let t ← mulC 2 i
      let a ← addN a7 t
      addN a 1
    os := os }

/-- **The next counted state computes `Micro.SLP.stepS`.** -/
theorem stepSR_val (B k2 w n : ℕ) {s : SS} {sR : SSR} (h : SSRel sR s) :
    SSRel (stepSR B k2 w n sR).val (stepS B k2 w n s) := by
  obtain ⟨hm, hp, hsg, hr, hfd, hob, hos⟩ := h
  refine ⟨fun i => ?_, fun i => ?_, ?_, fun i => ?_, ?_, fun i => ?_, ?_⟩
  · by_cases h0 : i = 0
    · subst h0; simp [stepSR, stepS]
    · by_cases hB : B < i
      · simp [stepSR, stepS, h0, hB, show ¬ i ≤ B by omega]
      · simp [stepSR, stepS, h0, hB, show i ≤ B by omega, hm (i - 1)]
  · simp [stepSR, stepS]
  · simp [stepSR, stepS]
  · simp [stepSR, stepS]
  · simp [stepSR, stepS]
  · simp [stepSR, stepS]
  · simp [stepSR, stepS]

lemma stepSR_cost_le {Z : ℕ} (B k2 w n : ℕ) (sR : SSR) (hZ : n + stepLen k2 w < 2 ^ Z) :
    (stepSR B k2 w n sR).cost ≤ 14 * cB Z := by
  unfold stepLen at hZ
  have o1 : cN n 3 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o3 : cN (n + 3) 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o4 : cN 3 w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o5 : cN (n + 3 + 2) (3 * w) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o7 : cN (n + 3 + 2 + 3 * w) 3 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o8 : cN 4 w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o9 : cN (n + 3 + 2 + 3 * w + 3) (4 * w) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o10 : cN 2 k2 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o11 : cN (n + 3 + 2 + 3 * w + 3 + 4 * w) (2 * k2) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o12 : cN (n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2) 3 ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have o13 : cN (n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2 + 3) (2 * k2) ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have o14 : cN (n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2) 2 ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have o15 : cN (n + 3 + 2 + 3 * w) 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o16 : cN (n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2 + 3 + 2 * k2) 1 ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  simp only [stepSR, cost_bind, addN_cost, addN_val, mulC_cost, mulC_val, cost_pure]
  omega

/-- **The register costs are kept by a step.** -/
lemma stepSR_stCost {Z : ℕ} (B k2 w n cr : ℕ) (sR : SSR) (hZ : n + stepLen k2 w + B + 3 < 2 ^ Z)
    (hcr : 3 * cB Z ≤ cr) (hs : StCost B k2 w Z cr sR) :
    StCost B k2 w Z cr (stepSR B k2 w n sR).val := by
  obtain ⟨hm, -, -, -⟩ := hs
  unfold stepLen at hZ
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have e0 : cN j 0 ≤ cB Z := cN_le_cB (by omega) (by omega)
    by_cases h0 : j = 0
    · subst h0; simp [stepSR] at e0 ⊢; omega
    · have e1 : cN B j ≤ cB Z := cN_le_cB (by omega) (by omega)
      by_cases hB : B < j
      · have e2 : cN n 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
        simp [stepSR, h0, hB]
        nlinarith
      · have e2 : cN j 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
        have e3 := hm (j - 1) (by omega)
        simp [stepSR, h0, hB]
        have : (3 * (j - 1) + 1) * cB Z + 3 * cB Z = (3 * j + 1) * cB Z := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
  · have e1 : cN 2 j ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e2 : cN (n + 3 + 2 + 3 * w + 3 + 4 * w) (2 * j) ≤ cB Z := cN_le_cB (by omega) (by omega)
    simp [stepSR]
    omega
  · have e1 : cN 4 j ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e2 : cN (n + 3 + 2 + 3 * w + 3) (4 * j) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e3 : cN (n + 3 + 2 + 3 * w + 3 + 4 * j) 3 ≤ cB Z := cN_le_cB (by omega) (by omega)
    simp [stepSR]
    omega
  · have e1 : cN 2 j ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e2 : cN (n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2 + 3) (2 * j) ≤ cB Z :=
      cN_le_cB (by omega) (by omega)
    have e3 : cN (n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2 + 3 + 2 * j) 1 ≤ cB Z :=
      cN_le_cB (by omega) (by omega)
    simp [stepSR]
    omega

/-! ### The scan -/

/-- **One scan step** (`Micro.SLP.scanStep`) reading body bit `xs i`. -/
def scanStepR (B k2 w f0 : ℕ) (xsR : ℕ → Cnt ℕ) (i n : ℕ) (sR : SSR) : Cnt (List G × SSR) := do
  let x ← xsR i
  let l ← stepGR B k2 w f0 n sR x
  let s' ← stepSR B k2 w n sR
  pure (l, s')

/-- **The scan over `Kb` body bits** (`Micro.SLP.scanB`). -/
def scanBR (B k2 w f0 : ℕ) (xsR : ℕ → Cnt ℕ) (n : ℕ) (s₀ : SSR) (Kb : ℕ) :
    Cnt (List G × SSR) :=
  iterBR (scanStepR B k2 w f0 xsR) n s₀ Kb

theorem scanBR_val (B k2 w f0 : ℕ) {xs : ℕ → ℕ} {xsR : ℕ → Cnt ℕ} (hxs : RegRel xsR xs) (n : ℕ)
    {s₀ : SS} {s₀R : SSR} (h₀ : SSRel s₀R s₀) (Kb : ℕ) :
    (scanBR B k2 w f0 xsR n s₀R Kb).val.1 = (scanB B k2 w f0 xs n s₀ Kb).1 ∧
      SSRel (scanBR B k2 w f0 xsR n s₀R Kb).val.2 (scanB B k2 w f0 xs n s₀ Kb).2 :=
  iterBR_val (scanStep B k2 w f0 xs) (scanStepR B k2 w f0 xsR) SSRel
    (fun i n' _ _ h => by
      refine ⟨?_, ?_⟩
      · simp only [scanStepR, val_bind, val_pure, scanStep, hxs i]
        exact stepGR_val B k2 w f0 n' h _
      · simp only [scanStepR, val_bind, val_pure, scanStep]
        exact stepSR_val B k2 w n' h) n s₀R s₀ h₀ Kb

lemma length_scanStepR (B k2 w f0 : ℕ) (xsR : ℕ → Cnt ℕ) (i n : ℕ) (sR : SSR) :
    (scanStepR B k2 w f0 xsR i n sR).val.1.length = stepLen k2 w := by
  simp only [scanStepR, val_bind, val_pure]
  exact length_stepGR _ _ _ _ _ _ _

/-- **The cost of the scan**: body bit signals costing at most `cx` below `Kb`, an initial state
with register costs `StCost B k2 w Z cr` (`3 cB Z ≤ cr`) and
`n + stepLen k2 w · Kb + Kb + B + 3 < 2^Z`. -/
theorem scanBR_cost_le {Z : ℕ} (B k2 w f0 : ℕ) (xsR : ℕ → Cnt ℕ) (n : ℕ) (s₀ : SSR) (Kb cx cr : ℕ)
    (hZ : n + stepLen k2 w * Kb + Kb + B + 3 < 2 ^ Z) (hcr : 3 * cB Z ≤ cr)
    (hx : ∀ i, i < Kb → (xsR i).cost ≤ cx) (h₀ : StCost B k2 w Z cr s₀) :
    (scanBR B k2 w f0 xsR n s₀ Kb).cost ≤
      Kb * (cx + (w + k2 + 1) * ((9 * B + 51) * cB Z + 3 * cr + 30) + 14 * cB Z +
        (stepLen k2 w + 2) * cB Z + stepLen k2 w + 1) := by
  let Inv : ℕ → ℕ → SSR → Prop := fun i n' s => n' = n + stepLen k2 w * i ∧ StCost B k2 w Z cr s
  refine iterBR_cost_le (scanStepR B k2 w f0 xsR) Inv Kb
    (cx + (w + k2 + 1) * ((9 * B + 51) * cB Z + 3 * cr + 30) + 14 * cB Z) (stepLen k2 w)
    (n + stepLen k2 w * Kb + Kb) (by omega) (by omega) ?_ n s₀ ⟨by ring, h₀⟩
  intro i n' s hi ⟨hn', hs⟩
  rw [length_scanStepR]
  have hle : stepLen k2 w * i + stepLen k2 w ≤ stepLen k2 w * Kb := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  refine ⟨?_, le_rfl, by omega, by rw [hn']; ring, ?_⟩
  · simp only [scanStepR, cost_bind, cost_pure]
    have h1 := hx i hi
    have h2 := stepGR_cost_le (Z := Z) B k2 w f0 n' s (xsR i).val cr (by omega) hs
    have h3 := stepSR_cost_le (Z := Z) B k2 w n' s (by omega)
    omega
  · simp only [scanStepR, val_bind, val_pure]
    exact stepSR_stCost (Z := Z) B k2 w n' cr s (by omega) hcr hs

/-- **The initial decoder state** (`Micro.SLP.initSS`): mode `0`, zero counters, `r` given. -/
def initSSR (f0 t1 : ℕ) (rR : ℕ → Cnt ℕ) : SSR where
  m := fun i => do
    let z ← eqN i 0
    pure (if z then t1 else f0)
  p := fun _ => pure f0
  sg := f0
  r := rR
  fd := f0
  ob := fun _ => pure f0
  os := f0

lemma initSSR_val (f0 t1 : ℕ) {r : ℕ → ℕ} {rR : ℕ → Cnt ℕ} (hr : RegRel rR r) :
    SSRel (initSSR f0 t1 rR) (initSS f0 t1 r) := by
  refine ⟨fun i => ?_, fun i => ?_, ?_, hr, ?_, fun i => ?_, ?_⟩
  · by_cases h : i = 0 <;> simp [initSSR, initSS, h]
  all_goals simp [initSSR, initSS]

lemma initSSR_stCost {Z : ℕ} (B k2 w f0 t1 : ℕ) (rR : ℕ → Cnt ℕ) (cr : ℕ) (hZ : B + 1 < 2 ^ Z)
    (hr : ∀ j, j < w → (rR j).cost ≤ cr) : StCost B k2 w Z cr (initSSR f0 t1 rR) := by
  refine ⟨fun j hj => ?_, fun j _ => by simp [initSSR], hr, fun j _ => by simp [initSSR]⟩
  have : cN j 0 ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp [initSSR]
  nlinarith

/-- **The per-slot lookup circuit** (`Micro.SLP.lookB`): the barrel shift of the slot register,
then the scan. -/
def lookBR (B k2 w ns Kb f0 t1 : ℕ) (sxR xsR uR : ℕ → Cnt ℕ) (n : ℕ) : Cnt (List G × SSR) := do
  let sh ← shBR sxR f0 w ns n uR
  let t ← mulC 3 w
  let t' ← mulC t ns
  let n' ← addN n t'
  let sc ← scanBR B k2 w f0 xsR n' (initSSR f0 t1 sh.2) Kb
  let l ← appendC sh.1 sc.1
  pure (l, sc.2)

/-- **The lookup circuit computes `Micro.SLP.lookB`.** -/
theorem lookBR_val (B k2 w ns Kb f0 t1 : ℕ) {sx xs u : ℕ → ℕ} {sxR xsR uR : ℕ → Cnt ℕ}
    (hsx : RegRel sxR sx) (hxs : RegRel xsR xs) (hu : RegRel uR u) (n : ℕ) :
    (lookBR B k2 w ns Kb f0 t1 sxR xsR uR n).val.1 = (lookB B k2 w ns Kb f0 t1 sx xs u n).1 ∧
      SSRel (lookBR B k2 w ns Kb f0 t1 sxR xsR uR n).val.2
        (lookB B k2 w ns Kb f0 t1 sx xs u n).2 := by
  obtain ⟨h1, h2⟩ := shBR_val hsx f0 w ns n hu
  have hsc := scanBR_val B k2 w f0 hxs (n + 3 * w * ns) (initSSR_val f0 t1 h2) Kb
  refine ⟨?_, ?_⟩
  · simp only [lookBR, val_bind, mulC_val, addN_val, appendC_val, val_pure, lookB, h1, hsc.1]
  · simp only [lookBR, val_bind, mulC_val, addN_val, val_pure, lookB]
    exact hsc.2

lemma length_lookBR (B k2 w ns Kb f0 t1 : ℕ) (sxR xsR uR : ℕ → Cnt ℕ) (n : ℕ) :
    (lookBR B k2 w ns Kb f0 t1 sxR xsR uR n).val.1.length = lookLen k2 w ns Kb := by
  have hu : RegRel uR (fun i => (uR i).val) := fun _ => rfl
  have hsx : RegRel sxR (fun i => (sxR i).val) := fun _ => rfl
  have hxs : RegRel xsR (fun i => (xsR i).val) := fun _ => rfl
  rw [(lookBR_val B k2 w ns Kb f0 t1 hsx hxs hu n).1, length_lookB]


/-- The output register of the counted barrel shifter costs at most `3 cB Z` below `w`. -/
lemma shBR_regCost {Z : ℕ} (sxR : ℕ → Cnt ℕ) (f0 w ns n : ℕ) (uR : ℕ → Cnt ℕ)
    (hZ : n + 3 * w * ns + 3 < 2 ^ Z) (hu : ∀ i, i < w → (uR i).cost ≤ 3 * cB Z) :
    ∀ i, i < w → ((shBR sxR f0 w ns n uR).val.2 i).cost ≤ 3 * cB Z := by
  let Inv : ℕ → ℕ → (ℕ → Cnt ℕ) → Prop := fun j n' reg =>
    n' = n + 3 * w * j ∧ ∀ i, i < w → (reg i).cost ≤ 3 * cB Z
  have h := iterBR_inv (shStepR sxR f0 w) Inv ns (fun j n' reg hj ⟨hn', _⟩ => by
    rw [length_shStepR]
    refine ⟨by rw [hn']; ring, fun i hi => ?_⟩
    have hle : 3 * w * j + 3 * w ≤ 3 * w * ns := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    simp only [shStepR, val_bind, val_pure, cost_bind, mulC_cost, mulC_val, addN_cost,
      addN_val]
    have e1 : cN 3 i ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e2 : cN n' (3 * i) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e3 : cN (n' + 3 * i) 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
    omega) n uR ⟨by ring, hu⟩
  exact h.2

lemma length_shBR (sxR : ℕ → Cnt ℕ) (f0 w ns n : ℕ) (uR : ℕ → Cnt ℕ) :
    (shBR sxR f0 w ns n uR).val.1.length = 3 * w * ns := by
  have hsx : RegRel sxR (fun i => (sxR i).val) := fun _ => rfl
  have hu : RegRel uR (fun i => (uR i).val) := fun _ => rfl
  rw [(shBR_val hsx f0 w ns n hu).1, length_shB]

/-- **The cost of the lookup circuit**: shift bits costing at most `cs` below `ns`, slot register
bits at most `3 cB Z` below `w`, body bit signals at most `cx` below `Kb`, and every offset below
`2^Z`. -/
theorem lookBR_cost_le {Z : ℕ} (B k2 w ns Kb f0 t1 : ℕ) (sxR xsR uR : ℕ → Cnt ℕ) (n cs cx : ℕ)
    (hZ : n + 3 * w * ns + 3 * w + 2 ^ ns + stepLen k2 w * Kb + Kb + B + 3 < 2 ^ Z)
    (hsx : ∀ j, j < ns → (sxR j).cost ≤ cs) (hu : ∀ i, i < w → (uR i).cost ≤ 3 * cB Z)
    (hx : ∀ i, i < Kb → (xsR i).cost ≤ cx) :
    (lookBR B k2 w ns Kb f0 t1 sxR xsR uR n).cost ≤
      ns * (cs + ns * cB Z + w * (12 * cB Z + 5) + (3 * w + 2) * cB Z + 3 * w + 1) +
        3 * cB Z + Kb * (cx + (w + k2 + 1) * ((9 * B + 51) * cB Z + 3 * (3 * cB Z) + 30) +
          14 * cB Z + (stepLen k2 w + 2) * cB Z + stepLen k2 w + 1) + (3 * w * ns + 1) := by
  have hp2 : ns < 2 ^ ns := Nat.lt_two_pow_self
  have h1 := shBR_cost_le (Z := Z) sxR f0 w ns n uR cs (by omega) hsx hu
  have hreg := shBR_regCost (Z := Z) sxR f0 w ns n uR (by omega) hu
  have h2 := scanBR_cost_le (Z := Z) B k2 w f0 xsR (n + 3 * w * ns)
    (initSSR f0 t1 (shBR sxR f0 w ns n uR).val.2) Kb cx (3 * cB Z) (by omega) le_rfl hx
    (initSSR_stCost (Z := Z) B k2 w f0 t1 _ _ (by omega) hreg)
  have e1 : cN 3 w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN (3 * w) ns ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 : cN n (3 * w * ns) ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [lookBR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, appendC_cost,
    cost_pure, length_shBR]
  omega


/-! ### The reads of the decoder's gates -/

/-- **All reads of a gate list lie below `N`.** -/
def ReadsLt (N : ℕ) (gs : List G) : Prop := ∀ g ∈ gs, g.a < N ∧ g.b < N

lemma readsLt_nil (N : ℕ) : ReadsLt N [] := fun _ h => absurd h List.not_mem_nil

lemma readsLt_append {N : ℕ} {l₁ l₂ : List G} :
    ReadsLt N (l₁ ++ l₂) ↔ ReadsLt N l₁ ∧ ReadsLt N l₂ := by
  constructor
  · intro h
    exact ⟨fun g hg => h g (List.mem_append_left _ hg),
      fun g hg => h g (List.mem_append_right _ hg)⟩
  · rintro ⟨h₁, h₂⟩ g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact h₁ g hg
    · exact h₂ g hg

lemma readsLt_mono {N N' : ℕ} (hN : N ≤ N') {l : List G} (h : ReadsLt N l) : ReadsLt N' l :=
  fun g hg => ⟨lt_of_lt_of_le (h g hg).1 hN, lt_of_lt_of_le (h g hg).2 hN⟩

lemma readsLt_flatMap_range {N w : ℕ} (blk : ℕ → List G) (h : ∀ i, i < w → ReadsLt N (blk i)) :
    ReadsLt N ((List.range w).flatMap blk) := by
  intro g hg
  obtain ⟨i, hi, hg⟩ := List.mem_flatMap.1 hg
  exact h i (List.mem_range.1 hi) g hg

lemma readsLt_cons {N : ℕ} {g : G} {l : List G} :
    ReadsLt N (g :: l) ↔ (g.a < N ∧ g.b < N) ∧ ReadsLt N l := by
  constructor
  · intro h
    exact ⟨h g List.mem_cons_self, fun g' hg' => h g' (List.mem_cons_of_mem _ hg')⟩
  · rintro ⟨h₁, h₂⟩ g' hg'
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact h₁
    · exact h₂ g' hg'

lemma readsLt_muxB {N n s a b : ℕ} (hs : s < N) (ha : a < N) (hb : b < N) (hn : n + 1 < N) :
    ReadsLt N (muxB n s a b) := by
  simp only [muxB, readsLt_cons, gXor_a, gXor_b, gAnd_a, gAnd_b]
  exact ⟨⟨ha, hb⟩, ⟨hs, by omega⟩, ⟨hb, hn⟩, readsLt_nil N⟩

lemma readsLt_shStage {N n s f0 : ℕ} {inp : ℕ → ℕ} {w sh : ℕ} (hs : s < N) (hf0 : f0 < N)
    (hinp : ∀ i, i < w → inp i < N) (hn : n + 3 * w ≤ N) :
    ReadsLt N (shStage n s f0 inp w sh) := by
  refine readsLt_flatMap_range _ fun i hi => readsLt_muxB hs ?_ (hinp i hi) (by omega)
  split_ifs with h
  · exact hinp _ h
  · exact hf0

/-- **The reads of the barrel shifter** lie below its end, and its output register too. -/
lemma readsLt_shB {sx : ℕ → ℕ} {f0 w : ℕ} {u : ℕ → ℕ} {n M : ℕ} (hf0 : f0 < n)
    (hsx : ∀ j, j < M → sx j < n) (hu : ∀ i, i < w → u i < n) : ∀ ns, ns ≤ M →
    ReadsLt (n + 3 * w * ns) (shB sx f0 w ns n u).1 ∧
      ∀ i, i < w → (shB sx f0 w ns n u).2 i < n + 3 * w * ns
  | 0, _ => ⟨by simp [shB, iterB, readsLt_nil], fun i hi => by simpa [shB, iterB] using hu i hi⟩
  | ns + 1, hM => by
    obtain ⟨ih₁, ih₂⟩ := readsLt_shB hf0 hsx hu ns (by omega)
    have hlen := length_shB sx f0 w ns n u
    simp only [shB] at ih₁ ih₂ hlen ⊢
    simp only [iterB, hlen, shStep]
    refine ⟨readsLt_append.2 ⟨readsLt_mono (by nlinarith) ih₁, ?_⟩, fun i hi => ?_⟩
    · exact readsLt_shStage (by have := hsx ns (by omega); nlinarith) (by nlinarith)
        (fun i hi => lt_of_lt_of_le (ih₂ i hi) (by nlinarith)) (by ring_nf; omega)
    · ring_nf; omega

lemma readsLt_nltB {N n : ℕ} {d r : ℕ → ℕ} {f0 w : ℕ} (hd : ∀ i, i < w → d i < N)
    (hr : ∀ i, i < w → r i < N) (hf0 : f0 < N) (hn : n + 3 * w ≤ N) :
    ReadsLt N (nltB n d r f0 w) := by
  refine readsLt_flatMap_range _ fun i hi => ?_
  simp only [nltGates, readsLt_cons, gOr_a, gOr_b, gAnd_a, gAnd_b]
  refine ⟨⟨?_, hd i hi⟩, ⟨by omega, hr i hi⟩, ⟨?_, by omega⟩, readsLt_nil N⟩ <;>
    split_ifs <;> omega

lemma readsLt_decB {N n : ℕ} {d r : ℕ → ℕ} {dec f0 w : ℕ} (hd : ∀ i, i < w → d i < N)
    (hr : ∀ i, i < w → r i < N) (hdec : dec < N) (hf0 : f0 < N) (hn : n + 4 * w ≤ N) :
    ReadsLt N (decB n d r dec f0 w) := by
  refine readsLt_flatMap_range _ fun i hi => ?_
  simp only [decGates, readsLt_cons, gOr_a, gOr_b, gAnd_a, gAnd_b, gAndN_a, gAndN_b, gXor_a,
    gXor_b]
  refine ⟨⟨?_, ?_⟩, ⟨hd i hi, by omega⟩, ⟨hdec, by omega⟩, ⟨hr i hi, by omega⟩,
    readsLt_nil N⟩
  · split_ifs <;> omega
  · split_ifs with h
    · exact hf0
    · exact hr _ (by omega)

lemma readsLt_incB {N n : ℕ} {p : ℕ → ℕ} {c0 k2 : ℕ} (hp : ∀ i, i < k2 → p i < N)
    (hc0 : c0 < N) (hn : n + 2 * k2 ≤ N) : ReadsLt N (incB n p c0 k2) := by
  refine readsLt_flatMap_range _ fun i hi => ?_
  simp only [incGates, readsLt_cons, gXor_a, gXor_b, gAnd_a, gAnd_b]
  refine ⟨⟨hp i hi, ?_⟩, ⟨hp i hi, ?_⟩, readsLt_nil N⟩ <;> split_ifs <;> omega

lemma readsLt_outB {N n hit : ℕ} {p ob : ℕ → ℕ} {k2 : ℕ} (hh : hit < N)
    (hp : ∀ i, i < k2 → p i < N) (hob : ∀ i, i < k2 → ob i < N) (hn : n + 2 * k2 ≤ N) :
    ReadsLt N (outB n hit p ob k2) := by
  refine readsLt_flatMap_range _ fun i hi => ?_
  simp only [outGates, readsLt_cons, gXor_a, gXor_b, gAnd_a, gAnd_b]
  exact ⟨⟨hh, hp i hi⟩, ⟨hob i hi, by omega⟩, readsLt_nil N⟩

/-- **The reads of one decoder step** lie below its end. -/
theorem readsLt_stepG {B k2 w f0 n : ℕ} {s : SS} {x : ℕ} (hs : SSLt B k2 w s n) (hx : x < n)
    (hf0 : f0 < n) : ReadsLt (n + stepLen k2 w) (stepG B k2 w f0 n s x) := by
  obtain ⟨hm, hp, hsg, hr, hfd, hob, hos⟩ := hs
  unfold stepLen
  have hd : ∀ i, i < w → dsig B f0 s.m i < n := by
    intro i _; unfold dsig; split_ifs with h
    · exact hm _ (by omega)
    · exact hf0
  have hnlt : nltOut (n + 3 + 2) f0 w < n + 3 + 2 + 3 * w := nltOut_lt (by omega)
  simp only [stepG, readsLt_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [modeB, readsLt_cons, gAndN_a, gAndN_b, gAnd_a, gAnd_b, gOr_a, gOr_b]
    exact ⟨⟨by have := hm (B + 1) le_rfl; omega, by omega⟩,
      ⟨by have := hm (B + 1) le_rfl; omega, by omega⟩,
      ⟨by have := hm B (by omega); omega, by omega⟩, readsLt_nil _⟩
  · simp only [flag1B, readsLt_cons, gAndN_a, gAndN_b]
    exact ⟨⟨by omega, by have := hm 0 (by omega); omega⟩, ⟨by omega, by omega⟩, readsLt_nil _⟩
  · exact readsLt_nltB (fun i hi => by have := hd i hi; omega)
      (fun i hi => by have := hr i hi; omega) (by omega) (by omega)
  · simp only [flag2B, readsLt_cons, gAndN_a, gAndN_b, gAnd_a, gAnd_b, gOr_a, gOr_b]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, readsLt_nil _⟩
  · exact readsLt_decB (fun i hi => by have := hd i hi; omega)
      (fun i hi => by have := hr i hi; omega) (by omega) (by omega) (by omega)
  · exact readsLt_incB (fun i hi => by have := hp i hi; omega) (by omega) (by omega)
  · exact readsLt_muxB (by have := hm 0 (by omega); omega) (by omega) (by omega) (by omega)
  · exact readsLt_outB (by omega) (fun i hi => by have := hp i hi; omega)
      (fun i hi => by have := hob i hi; omega) (by omega)
  · simp only [osB, readsLt_cons, gAnd_a, gAnd_b, gXor_a, gXor_b]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, readsLt_nil _⟩

/-- **The reads of the scan** lie below its end; the state stays below the offset. -/
theorem readsLt_scanB {B k2 w f0 : ℕ} {xs : ℕ → ℕ} {n M : ℕ} {s₀ : SS} (hf0 : f0 < n)
    (hxs : ∀ i, i < M → xs i < n) (h₀ : SSLt B k2 w s₀ n) : ∀ Kb, Kb ≤ M →
    ReadsLt (n + stepLen k2 w * Kb) (scanB B k2 w f0 xs n s₀ Kb).1 ∧
      SSLt B k2 w (scanB B k2 w f0 xs n s₀ Kb).2 (n + stepLen k2 w * Kb)
  | 0, _ => ⟨by simp [scanB, iterB, readsLt_nil], by simpa [scanB, iterB] using h₀⟩
  | Kb + 1, hM => by
    obtain ⟨ih₁, ih₂⟩ := readsLt_scanB hf0 hxs h₀ Kb (by omega)
    have hlen := length_scanB B k2 w f0 xs n s₀ Kb
    simp only [scanB] at ih₁ ih₂ hlen ⊢
    simp only [iterB, hlen, scanStep]
    have e : n + stepLen k2 w * (Kb + 1) = n + stepLen k2 w * Kb + stepLen k2 w := by ring
    rw [e]
    refine ⟨readsLt_append.2 ⟨readsLt_mono (by omega) ih₁, ?_⟩,
      stepS_lt B k2 w _ _ ih₂⟩
    have hle : n ≤ n + stepLen k2 w * Kb := by omega
    exact readsLt_stepG ih₂ (by have := hxs Kb (by omega); omega) (by omega)

/-- **The reads of the lookup circuit** lie below its end. -/
theorem readsLt_lookB {B k2 w ns Kb f0 t1 : ℕ} {sx xs u : ℕ → ℕ} {n : ℕ} (hf0 : f0 < n)
    (ht1 : t1 < n) (hsx : ∀ j, j < ns → sx j < n) (hxs : ∀ i, i < Kb → xs i < n)
    (hu : ∀ i, i < w → u i < n) :
    ReadsLt (n + lookLen k2 w ns Kb) (lookB B k2 w ns Kb f0 t1 sx xs u n).1 := by
  obtain ⟨h₁, h₂⟩ := readsLt_shB hf0 hsx hu ns le_rfl
  have hinit : SSLt B k2 w (initSS f0 t1 (shB sx f0 w ns n u).2) (n + 3 * w * ns) := by
    refine ⟨fun i _ => ?_, fun _ _ => by simp [initSS]; omega, by simp [initSS]; omega,
      h₂, by simp [initSS]; omega, fun _ _ => by simp [initSS]; omega, by simp [initSS]; omega⟩
    simp only [initSS]; split_ifs <;> omega
  have hf0' : f0 < n + 3 * w * ns := by omega
  have hxs' : ∀ i, i < Kb → xs i < n + 3 * w * ns := fun i hi => by have := hxs i hi; omega
  obtain ⟨h₃, -⟩ := readsLt_scanB (B := B) (k2 := k2) (w := w) hf0' hxs' hinit Kb le_rfl
  unfold lookB lookLen
  refine readsLt_append.2 ⟨readsLt_mono (by omega) h₁, readsLt_mono (by omega) h₃⟩

end SLP

end Micro

end Gen

end Graded
