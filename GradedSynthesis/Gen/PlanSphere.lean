import GradedSynthesis.Gen.PlanList

/-!
# Counted points of the deterministic bank of Lemma 6.2

The first steps of the deterministic bank construction of Lemma 6.2 (`BankD/Sphere.lean`) as
counted computations (Theorem 2.2: the public data is computed by the compiler):

* vectors of `ℤ^d` are tables `Fin d → ℤ`; `sqnC`, `dotC`, `vaddC`, `vsubC`, `veqC`, `absZC`:
  the squared norm, the dot product, the sum, the difference, the equality test and the absolute
  value, one counted integer operation per coordinate;
* `boxLC`, `cubeLC`: the cube `{-q, …, q}^d` (`BankD.cubeL`); `sphCntC`, `sphereRC`, `sphLC`: the
  radius of the bank sphere and its points (`BankD.sphereR`, `BankD.sphL`);
* `odBadC`, `scanMinC`, `greedyC`, `ptsLC`: the deletion scan of the points (`Bank.scanMin`,
  `Bank.greedy`, `BankD.ptsL`); the number of bad pairs `#odBad (V.erase u)` of the scan is
  counted on the list of the points (`card_odBad_eq`, `toFinset_erase_of_nodup`, in
  `Gen/PlanPts.lean`);
* `ballConfC`: the conflict `sqn (x − y) ≤ 4T` of the colouring of the points.

Value lemmas (`*_val`) identify every counted computation with its plain counterpart. Cost
lemmas: with `w ≥ cB Z + 1` and all numbers below `2^Z`, each counted computation costs at most
`w` times the operation count of `BankD/Ops.lean` (`cubeLC_cost_le`: `cubeOps`; `sphereRC_cost_le`:
`sphereOps`; `sphLC_cost_le`: `sphLOps`; `greedyC_cost_le`: `greedyCnt`; `ptsLC_cost_le`:
`ptsOps`).
-/

namespace Graded

namespace Gen

namespace Plan

open Exec Algo Graded.Bank

/-! ### Vectors -/

lemma four_le_cB (Z : ℕ) : 4 ≤ cB Z := by
  unfold cB
  have : 1 ≤ (2 * Z + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

section Vectors

variable {d : ℕ}

/-- A uniform bound on a counted sum of terms at most `A` in absolute value, with `n A < 2^Z`. -/
lemma sumZC_cost_le' {Z A B : ℕ} : ∀ (n : ℕ) (f : Fin n → Cnt ℤ), (∀ i, (f i).cost ≤ B) →
    (∀ i, |(f i).val| ≤ A) → n * A < 2 ^ Z → (X.sumZC n f).cost ≤ n * (B + cB Z)
  | 0, _, _, _, _ => by simp [X.sumZC]
  | n + 1, f, hc, hv, hZ => by
    rw [X.sumZC_cost_succ]
    have hZ' : n * A < 2 ^ Z := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ n)) hZ
    have ih := sumZC_cost_le' n (fun i => f i.succ) (fun i => hc i.succ) (fun i => hv i.succ) hZ'
    have hA : (A : ℤ) < 2 ^ Z := by
      have : A < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)) hZ
      exact_mod_cast this
    have h1 : |(f 0).val| < 2 ^ Z := lt_of_le_of_lt (hv 0) hA
    have h2 : |∑ i : Fin n, (f i.succ).val| < 2 ^ Z := by
      have a1 : |∑ i : Fin n, (f i.succ).val| ≤ ∑ i : Fin n, |(f i.succ).val| :=
        Finset.abs_sum_le_sum_abs _ _
      have a2 : ∑ i : Fin n, |(f i.succ).val| ≤ ∑ _i : Fin n, (A : ℤ) :=
        Finset.sum_le_sum fun i _ => hv i.succ
      have a3 : ∑ _i : Fin n, (A : ℤ) = ((n * A : ℕ) : ℤ) := by simp
      have a4 : ((n * A : ℕ) : ℤ) < 2 ^ Z := by exact_mod_cast hZ'
      linarith
    have h3 := X.cZ_le h1 h2
    have h4 := hc 0
    rw [Nat.succ_mul]
    omega

/-- **The counted squared norm** `sqn x = Σ xᵢ²`. -/
def sqnC (x : Fin d → ℤ) : Cnt ℤ := X.sumZC d fun i => X.mulZ (x i) (x i)

/-- **The counted dot product** `x · y = Σ xᵢ yᵢ`. -/
def dotC (x y : Fin d → ℤ) : Cnt ℤ := X.sumZC d fun i => X.mulZ (x i) (y i)

/-- **The counted sum of two vectors.** -/
def vaddC (x y : Fin d → ℤ) : Cnt (Fin d → ℤ) := X.tabC d fun i => X.addZ (x i) (y i)

/-- **The counted difference of two vectors.** -/
def vsubC (x y : Fin d → ℤ) : Cnt (Fin d → ℤ) := X.tabC d fun i => X.subZ (x i) (y i)

/-- **The counted equality test of two vectors** (stopping at the first difference). -/
def veqC (x y : Fin d → ℤ) : Cnt Bool := X.allC d fun i => X.eqZ (x i) (y i)

/-- **The counted absolute value** of an integer. -/
def absZC (a : ℤ) : Cnt ℤ := do
  let c ← X.cmpZ0 a
  match c with
  | .lt => X.negZ a
  | _ => pure a

@[simp] lemma sqnC_val (x : Fin d → ℤ) : (sqnC x).val = sqn x := by
  simp only [sqnC, X.sumZC_val, X.mulZ_val, sqn, sq]

@[simp] lemma dotC_val (x y : Fin d → ℤ) : (dotC x y).val = dot x y := by
  simp only [dotC, X.sumZC_val, X.mulZ_val, dot]

@[simp] lemma vaddC_val (x y : Fin d → ℤ) : (vaddC x y).val = x + y := by
  funext i
  simp only [vaddC, X.tabC_val, X.addZ_val, Pi.add_apply]

@[simp] lemma vsubC_val (x y : Fin d → ℤ) : (vsubC x y).val = x - y := by
  funext i
  simp only [vsubC, X.tabC_val, X.subZ_val, Pi.sub_apply]

@[simp] lemma veqC_val (x y : Fin d → ℤ) : (veqC x y).val = decide (x = y) := by
  simp only [veqC, X.allC_val, X.eqZ_val, decide_eq_true_eq]
  by_cases h : x = y
  · subst h; simp
  · have h' : ¬ ∀ i, x i = y i := fun h' => h (funext h')
    simp [h, h']

lemma veqC_beq (x y : Fin d → ℤ) : (veqC x y).val = (x == y) := by
  rw [veqC_val]
  by_cases h : x = y
  · simp [h]
  · simp [h]

@[simp] lemma absZC_val (a : ℤ) : (absZC a).val = |a| := by
  simp only [absZC, val_bind, X.cmpZ0_val]
  by_cases h : a < 0
  · simp only [h, if_true, X.negZ_val]
    exact (abs_of_neg h).symm
  · by_cases h0 : a = 0
    · simp [h0]
    · simp only [h, if_false, h0, val_pure]
      exact (abs_of_nonneg (not_lt.1 h)).symm

lemma absZC_cost_le {Z : ℕ} {a : ℤ} (ha : |a| < 2 ^ Z) : (absZC a).cost ≤ 2 * cB Z := by
  have h1 := X.cZ0_le ha
  simp only [absZC, cost_bind, X.cmpZ0_cost]
  split
  · simp only [X.negZ_cost]; omega
  · simp only [cost_pure]; omega

lemma dotC_cost_le {Z B : ℕ} (x y : Fin d → ℤ) (hx : ∀ i, |x i| ≤ B) (hy : ∀ i, |y i| ≤ B)
    (hB : B < 2 ^ Z) (hZ : d * (B * B) < 2 ^ Z) : (dotC x y).cost ≤ d * (2 * cB Z) := by
  have hB' : (B : ℤ) < 2 ^ Z := by exact_mod_cast hB
  have h := sumZC_cost_le' (Z := Z) (A := B * B) (B := cB Z) d
    (fun i => X.mulZ (x i) (y i))
    (fun i => X.cZ_le (lt_of_le_of_lt (hx i) hB') (lt_of_le_of_lt (hy i) hB'))
    (fun i => by
      simp only [X.mulZ_val, abs_mul]
      push_cast
      exact mul_le_mul (hx i) (hy i) (abs_nonneg _) (by positivity)) hZ
  unfold dotC
  exact le_trans h (le_of_eq (by ring))

lemma sqnC_cost_le {Z B : ℕ} (x : Fin d → ℤ) (hx : ∀ i, |x i| ≤ B) (hB : B < 2 ^ Z)
    (hZ : d * (B * B) < 2 ^ Z) : (sqnC x).cost ≤ d * (2 * cB Z) :=
  dotC_cost_le x x hx hx hB hZ

lemma vsubC_cost_le {Z : ℕ} (x y : Fin d → ℤ) (hx : ∀ i, |x i| < 2 ^ Z)
    (hy : ∀ i, |y i| < 2 ^ Z) : (vsubC x y).cost ≤ d * (cB Z + 1) :=
  X.tabC_cost_le _ fun i => X.cZ_le (hx i) (hy i)

lemma vaddC_cost_le {Z : ℕ} (x y : Fin d → ℤ) (hx : ∀ i, |x i| < 2 ^ Z)
    (hy : ∀ i, |y i| < 2 ^ Z) : (vaddC x y).cost ≤ d * (cB Z + 1) :=
  X.tabC_cost_le _ fun i => X.cZ_le (hx i) (hy i)

lemma veqC_cost_le {Z : ℕ} (x y : Fin d → ℤ) (hx : ∀ i, |x i| < 2 ^ Z)
    (hy : ∀ i, |y i| < 2 ^ Z) : (veqC x y).cost ≤ d * cB Z := by
  refine le_trans (X.allC_cost_le _ _) ?_
  have : ∑ i : Fin d, (X.eqZ (x i) (y i)).cost ≤ ∑ _i : Fin d, cB Z :=
    Finset.sum_le_sum fun i _ => X.cZ_le (hx i) (hy i)
  simpa using this

end Vectors

/-! ### The cube -/

/-- **The counted box** `-q, …, q` (`BankD.boxL`). -/
def boxLC (q : ℕ) : Cnt (List ℤ) := do
  let t ← mulC 2 q
  let n ← addN t 1
  let L ← Gen.rangeC n
  mapC (fun i : ℕ => X.subZ (i : ℤ) (q : ℤ)) L

@[simp] lemma boxLC_val (q : ℕ) : (boxLC q).val = BankD.boxL q := by
  simp only [boxLC, val_bind, mulC_val, addN_val, rangeC_val', mapC_val, X.subZ_val,
    BankD.boxL]

lemma boxLC_cost_le {Z : ℕ} (q : ℕ) (hZ : 2 * q + 2 < 2 ^ Z) :
    (boxLC q).cost ≤ (2 * q + 1) * (2 * cB Z + 1) + 2 * cB Z := by
  simp only [boxLC, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, rangeC_val']
  have h1 : cN 2 q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 : cN (2 * q) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : (Gen.rangeC (2 * q + 1)).cost ≤ (2 * q + 1) * cB Z := rangeC_cost_le' (by omega)
  have h4 := mapC_cost_le (fun i : ℕ => X.subZ (i : ℤ) (q : ℤ)) (List.range (2 * q + 1))
    (B := cB Z) (fun i hi => by
      rw [List.mem_range] at hi
      refine X.cZ_le ?_ ?_
      · rw [abs_of_nonneg (by positivity)]; exact_mod_cast (show i < 2 ^ Z by omega)
      · rw [abs_of_nonneg (by positivity)]; exact_mod_cast (show q < 2 ^ Z by omega))
  rw [List.length_range] at h4
  nlinarith

/-- **The counted vector `Fin.cons a x`**, one operation per coordinate. -/
def consC {d : ℕ} (a : ℤ) (x : Fin d → ℤ) : Cnt (Fin (d + 1) → ℤ) :=
  X.tabC (d + 1) fun i => pure ((Fin.cons a x : Fin (d + 1) → ℤ) i)

@[simp] lemma consC_val {d : ℕ} (a : ℤ) (x : Fin d → ℤ) : (consC a x).val = Fin.cons a x := by
  funext i
  simp [consC]

@[simp] lemma consC_cost {d : ℕ} (a : ℤ) (x : Fin d → ℤ) : (consC a x).cost = d + 1 := by
  rw [consC, X.tabC_cost]
  simp

/-- **The counted cube** `{-q, …, q}^d` (`BankD.cubeL`). -/
def cubeLC (q : ℕ) : (d : ℕ) → Cnt (List (Fin d → ℤ))
  | 0 => pure [fun i => Fin.elim0 i]
  | d + 1 => do
    let c ← cubeLC q d
    let b ← boxLC q
    flatMapC (fun a => mapC (fun x => consC a x) c) b

@[simp] lemma cubeLC_val (q : ℕ) : ∀ d, (cubeLC q d).val = BankD.cubeL q d
  | 0 => rfl
  | d + 1 => by
    simp only [cubeLC, val_bind, flatMapC_val, mapC_val, consC_val, boxLC_val, cubeLC_val q d,
      BankD.cubeL]

lemma cubeLC_cost_le {Z w : ℕ} (q : ℕ) (hZ : 2 * q + 2 < 2 ^ Z) (hw : cB Z + 1 ≤ w) :
    ∀ d, (cubeLC q d).cost ≤ BankD.cubeOps q d * w
  | 0 => by simp [cubeLC, BankD.cubeOps]
  | d + 1 => by
    have ih := cubeLC_cost_le q hZ hw d
    have hb := boxLC_cost_le q hZ
    simp only [cubeLC, cost_bind, BankD.cubeOps]
    rw [flatMapC_cost]
    have hc : (cubeLC q d).val.length = (2 * q + 1) ^ d := by
      rw [cubeLC_val, BankD.length_cubeL]
    have e : ∀ a : ℤ, (mapC (fun x => consC a x) (cubeLC q d).val).cost +
        ((mapC (fun x => consC a x) (cubeLC q d).val).val.length + 1) =
          (2 * q + 1) ^ d * (d + 3) + 1 := by
      intro a
      rw [mapC_cost, mapC_val, List.length_map]
      simp only [consC_cost, List.map_const', List.sum_replicate, smul_eq_mul, hc]
      ring
    simp only [e, List.map_const', List.sum_replicate, smul_eq_mul, boxLC_val,
      BankD.boxL, List.length_map, List.length_range]
    have hw2 : 2 ≤ w := by have := four_le_cB Z; omega
    have h1 : (2 * q + 1) * ((2 * q + 1) ^ d * (d + 3) + 1) ≤
        (2 * q + 1) ^ (d + 1) * (d + 2) * w + (2 * q + 1) := by
      rw [pow_succ]
      have : (2 * q + 1) ^ d * (2 * q + 1) * (d + 3) ≤
          (2 * q + 1) ^ d * (2 * q + 1) * (d + 2) * w := by
        have := Nat.mul_le_mul_left ((2 * q + 1) ^ d * (2 * q + 1)) (show d + 3 ≤ (d + 2) * w by
          nlinarith)
        linarith
      nlinarith
    have h2 : (2 * q + 1) * (2 * cB Z + 1) + 2 * cB Z + (2 * q + 1) ≤ (4 * (2 * q + 1) + 2) * w :=
      by nlinarith
    nlinarith

/-! ### The radius and the sphere -/

/-- **The counted number of listed vectors** with `sqn x = r` (`BankD.sphCnt`). -/
def sphCntC {d : ℕ} (c : List (Fin d → ℤ)) (r : ℤ) : Cnt ℕ :=
  countC (fun x => do
    let s ← sqnC x
    X.eqZ s r) c

@[simp] lemma sphCntC_val {d : ℕ} (c : List (Fin d → ℤ)) (r : ℤ) :
    (sphCntC c r).val = BankD.sphCnt c r := by
  simp only [sphCntC, countC_val, val_bind, sqnC_val, X.eqZ_val, BankD.sphCnt]

/-- The vectors of a list of cube points: coordinates at most `q`. -/
def InCube (q d : ℕ) (c : List (Fin d → ℤ)) : Prop := ∀ x ∈ c, ∀ i, |x i| ≤ q

lemma inCube_cubeL (q d : ℕ) : InCube q d (BankD.cubeL q d) := by
  intro x hx i
  have := Bank.mem_cube.1 (BankD.mem_cubeL.1 hx) i
  rw [Bank.mem_box] at this
  exact abs_le.2 this

/-- **The bound on the numbers of the vector operations**: for points of the cube with `d` and
`q` as in `vecZ`, every coordinate, sum, product and squared norm stays below `2^Z`. -/
def vecZ (q d Z : ℕ) : Prop := 4 * (d + 1) * (q + 1) ^ 2 < 2 ^ Z

lemma vecZ_exp {q d Z : ℕ} (hV : vecZ q d Z) :
    4 * (d * q ^ 2) + 8 * (d * q) + 4 * d + 4 * q ^ 2 + 8 * q + 4 < 2 ^ Z := by
  unfold vecZ at hV
  calc _ = 4 * (d + 1) * (q + 1) ^ 2 := by ring
    _ < 2 ^ Z := hV

lemma sqnC_cost_cube {q d Z : ℕ} (hV : vecZ q d Z) (x : Fin d → ℤ) (hx : ∀ i, |x i| ≤ q) :
    (sqnC x).cost ≤ d * (2 * cB Z) := by
  have h := vecZ_exp hV
  refine sqnC_cost_le x hx (by omega) ?_
  rw [← sq]
  omega

lemma sqn_le_cube {q d : ℕ} (x : Fin d → ℤ) (hx : ∀ i, |x i| ≤ q) : |sqn x| ≤ d * q ^ 2 := by
  unfold sqn
  have h1 : |∑ i, x i ^ 2| ≤ ∑ i, |x i ^ 2| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ i, |x i ^ 2| ≤ ∑ _i : Fin d, ((q : ℤ) ^ 2) := Finset.sum_le_sum fun i _ => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  linarith

lemma sphCntC_cost_le {q d Z w : ℕ} (hV : vecZ q d Z) (hw : cB Z + 1 ≤ w)
    (c : List (Fin d → ℤ)) (hc : InCube q d c) (hcZ : c.length < 2 ^ Z) (r : ℤ)
    (hr : |r| < 2 ^ Z) : (sphCntC c r).cost ≤ c.length * ((BankD.vOp d + 2) * w) := by
  have h := countC_cost_le (fun x => do
      let s ← sqnC x
      X.eqZ s r) c (B := d * (2 * cB Z) + cB Z) (Z := Z) (fun x hx => by
    simp only [cost_bind, X.eqZ_cost]
    have h1 := sqnC_cost_cube hV x (hc x hx)
    have h2 : |(sqnC x).val| < 2 ^ Z := by
      rw [sqnC_val]
      refine lt_of_le_of_lt (sqn_le_cube x (hc x hx)) ?_
      have := vecZ_exp hV
      exact_mod_cast (show d * q ^ 2 < 2 ^ Z by omega)
    have h3 := X.cZ_le h2 hr
    omega) hcZ
  unfold sphCntC
  refine le_trans h (Nat.mul_le_mul_left _ ?_)
  have h4 := four_le_cB Z
  unfold BankD.vOp
  nlinarith

/-- **The counted radius of the bank sphere** (`BankD.sphereR`). -/
def sphereRC (q d : ℕ) : Cnt ℤ := do
  let c ← cubeLC q d
  let q2 ← mulC q q
  let dq ← mulC d q2
  let n ← addN dq 1
  let L ← Gen.rangeC n
  let r ← argmaxLC (fun r : ℕ => sphCntC c (r : ℤ)) L
  pure ((r.getD 0 : ℕ) : ℤ)

@[simp] lemma sphereRC_val (q d : ℕ) : (sphereRC q d).val = BankD.sphereR q d := by
  simp only [sphereRC, val_bind, val_pure, cubeLC_val, mulC_val, addN_val, rangeC_val',
    argmaxLC_val, sphCntC_val, BankD.sphereR, sq]

lemma vecZ_dq {q d Z : ℕ} (hV : vecZ q d Z) : d * q ^ 2 + 2 < 2 ^ Z := by
  have := vecZ_exp hV; omega

lemma vecZ_q {q d Z : ℕ} (hV : vecZ q d Z) : 2 * q + 2 < 2 ^ Z := by
  have := vecZ_exp hV; omega

lemma vecZ_d {q d Z : ℕ} (hV : vecZ q d Z) : d + 1 < 2 ^ Z := by
  have := vecZ_exp hV; omega

lemma vecZ_qq {q d Z : ℕ} (hV : vecZ q d Z) : q * q + 1 < 2 ^ Z := by
  have := vecZ_exp hV; rw [← sq]; omega

lemma sphereRC_cost_le {q d Z w : ℕ} (hV : vecZ q d Z) (hw : cB Z + 1 ≤ w)
    (hN : (2 * q + 1) ^ d < 2 ^ Z) : (sphereRC q d).cost ≤ BankD.sphereOps q d * w := by
  have hq2 : 2 * q + 2 < 2 ^ Z := vecZ_q hV
  have hdq := vecZ_dq hV
  have hd := vecZ_d hV
  have hqq := vecZ_qq hV
  have hc := cubeLC_cost_le q hq2 hw d
  simp only [sphereRC, cost_bind, cost_pure, mulC_cost, mulC_val, addN_cost, addN_val,
    rangeC_val']
  set c := (cubeLC q d).val with hcdef
  have hcl : c.length = (2 * q + 1) ^ d := by rw [hcdef, cubeLC_val, BankD.length_cubeL]
  have hcube : InCube q d c := by rw [hcdef, cubeLC_val]; exact inCube_cubeL q d
  have e0 : d * (q * q) = d * q ^ 2 := by ring
  have h1 : cN q q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 : cN d (q * q) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : cN (d * (q * q)) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h4 : (Gen.rangeC (d * (q * q) + 1)).cost ≤ (d * (q * q) + 1) * cB Z :=
    rangeC_cost_le' (by omega)
  have h5 := argmaxLC_cost_le (fun r : ℕ => sphCntC c (r : ℤ)) (List.range (d * (q * q) + 1))
    (B := c.length * ((BankD.vOp d + 2) * w)) (Z := Z)
    (fun r hr => by
      rw [List.mem_range] at hr
      refine sphCntC_cost_le hV hw c hcube (by omega) _ ?_
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (show r < 2 ^ Z by omega))
    (fun r _ => by
      rw [sphCntC_val, BankD.sphCnt]
      exact lt_of_le_of_lt (List.length_filter_le _ _) (by omega))
  rw [List.length_range] at h5
  unfold BankD.sphereOps
  rw [hcl] at h5
  rw [e0] at h4 h5 ⊢
  set N1 := d * q ^ 2 + 1 with hN1
  set Bq := (2 * q + 1) ^ d * (BankD.vOp d + 2) with hBq
  have h5' : (argmaxLC (fun r : ℕ => sphCntC c (r : ℤ)) (List.range N1)).cost ≤
      N1 * (2 * Bq) * w + N1 * (cB Z + 1) := by
    refine le_trans h5 (le_of_eq ?_)
    rw [hBq]; ring
  have h6 : N1 * cB Z ≤ N1 * w := Nat.mul_le_mul_left _ (by omega)
  have h7 : N1 * (cB Z + 1) ≤ N1 * w := Nat.mul_le_mul_left _ hw
  have h8 : cN (d * q ^ 2) 1 ≤ cB Z := by rw [← e0]; exact h3
  have e3 : (BankD.cubeOps q d + N1 * (2 * Bq + 3) + 5) * w =
      BankD.cubeOps q d * w + N1 * (2 * Bq) * w + 3 * (N1 * w) + 5 * w := by ring
  rw [e3]
  omega

/-- **The counted sphere points** (`BankD.sphL`). -/
def sphLC (q d : ℕ) : Cnt (List (Fin d → ℤ)) := do
  let r ← sphereRC q d
  let c ← cubeLC q d
  filterC (fun x => do
    let s ← sqnC x
    X.eqZ s r) c

@[simp] lemma sphLC_val (q d : ℕ) : (sphLC q d).val = BankD.sphL q d := by
  simp only [sphLC, val_bind, sphereRC_val, cubeLC_val, filterC_val, sqnC_val, X.eqZ_val,
    BankD.sphL]

lemma inCube_sphL (q d : ℕ) : InCube q d (BankD.sphL q d) := fun x hx =>
  inCube_cubeL q d x (List.mem_of_mem_filter hx)

lemma sphLC_cost_le {q d Z w : ℕ} (hV : vecZ q d Z) (hw : cB Z + 1 ≤ w)
    (hN : (2 * q + 1) ^ d < 2 ^ Z) : (sphLC q d).cost ≤ BankD.sphLOps q d * w := by
  have hq2 : 2 * q + 2 < 2 ^ Z := vecZ_q hV
  have h1 := sphereRC_cost_le hV hw hN
  have h2 := cubeLC_cost_le q hq2 hw d
  simp only [sphLC, cost_bind]
  set c := (cubeLC q d).val with hcdef
  have hcl : c.length = (2 * q + 1) ^ d := by rw [hcdef, cubeLC_val, BankD.length_cubeL]
  have hcube : InCube q d c := by rw [hcdef, cubeLC_val]; exact inCube_cubeL q d
  have hr : |(sphereRC q d).val| < 2 ^ Z := by
    rw [sphereRC_val]
    have := BankD.sphereR_mem q d
    rw [abs_of_nonneg this.1]
    have h3 := vecZ_dq hV
    have h4 : ((d * q ^ 2 : ℕ) : ℤ) < 2 ^ Z := by exact_mod_cast (show d * q ^ 2 < 2 ^ Z by omega)
    push_cast at h4
    linarith [this.2]
  have h3 := filterC_cost_le (fun x => do
      let s ← sqnC x
      X.eqZ s (sphereRC q d).val) c (B := d * (2 * cB Z) + cB Z) (fun x hx => by
    simp only [cost_bind, X.eqZ_cost]
    have a1 := sqnC_cost_cube hV x (hcube x hx)
    have a2 : |(sqnC x).val| < 2 ^ Z := by
      rw [sqnC_val]
      refine lt_of_le_of_lt (sqn_le_cube x (hcube x hx)) ?_
      have h4 := vecZ_dq hV
      exact_mod_cast (show d * q ^ 2 < 2 ^ Z by omega)
    have a3 := X.cZ_le a2 hr
    omega)
  rw [hcl] at h3
  unfold BankD.sphLOps
  have h4 : (2 * q + 1) ^ d * (d * (2 * cB Z) + cB Z + 1) ≤
      (2 * q + 1) ^ d * (BankD.vOp d + 1) * w := by
    have : d * (2 * cB Z) + cB Z + 1 ≤ (BankD.vOp d + 1) * w := by unfold BankD.vOp; nlinarith
    calc (2 * q + 1) ^ d * (d * (2 * cB Z) + cB Z + 1) ≤ (2 * q + 1) ^ d *
          ((BankD.vOp d + 1) * w) := Nat.mul_le_mul_left _ this
      _ = (2 * q + 1) ^ d * (BankD.vOp d + 1) * w := by ring
  have e : (BankD.sphereOps q d + BankD.cubeOps q d + (2 * q + 1) ^ d * (BankD.vOp d + 1)) * w =
      BankD.sphereOps q d * w + BankD.cubeOps q d * w + (2 * q + 1) ^ d * (BankD.vOp d + 1) * w :=
    by ring
  rw [e]
  omega

end Plan

end Gen

end Graded
