import GradedSynthesis.Algo.XLeaf

/-!
# The rounded coefficients and the leaf code, executed (Section 5, Eqs. (133)–(139), Section 8)

A leaf of the generated description (`Round.genD`) stores the leaf code `Micro.encLB 7` of the
rounded coefficients `nqG (enc0L l) g A ω q = ⌊coord A q' / g⌋ + [ω q']` of its target, indexed by
the coordinates on qubits `q : LQb (bexp l)` (`q'` the leaf coordinate of `q`). Here they are
computed from the numerators `X` of the target at the exponent `e`, the grid exponent `gx` and
the leaf draw `ω`.

* **Ranks.** The bit strings of the leaf index are ranked by their binary value
  (`addrEqv_eq_rk`), so the ranks of the coordinates on qubits and of the leaf coordinates agree
  (`rk_eLQ`).
* **The rounded coefficients.** `nqC l e gx X ω`: the counted coefficients of all coordinates on
  qubits in the order of their ranks (`rcoefC` of `Algo/XLeaf.lean` per coordinate).
  **`nqC_val`**: the entry of rank `rk q` is `nqG (enc0L l) g A ω q` for `g = 2^{−gx}`;
  `abs_nqC_lt`, `nqC_cost_le`: width and cost.
* **The public order.** The coordinate of index `p` of the leaf code is `coordOf bexp p` (row,
  column and part from the binary digits of `p`); its rank is
  `⌊p/b²⌋ + 2 (⌊p/b⌋ mod b) + 2b (p mod b)` with `b = 2^bexp` (`rk_coordOf`), computed by
  `leafIdxC` with nine counted operations.
* **The leaf code.** `leafBlockC`: the counted block `[sign] [7 low bits] 1^{⌊|v|/128⌋} [0]` of
  one coefficient (`Micro.blk 7`); **`leafCodeC bexp T`**: the blocks of all coordinates in the
  public order, each coefficient read from the table `T` at its counted rank.
  **`leafCodeC_val`**: its value is `Micro.encListB 7 bexp (q ↦ T (rk q))`;
  **`leafCodeC_cost_le`**: for entries below `2^W` it costs at most
  `(49 N + bexp + 9) cB(W + 2 bexp + 8) + 3 Σ_q |n_q|`, `N = 2^{2 bexp + 1}` coordinates (the last
  term writes the unary parts, `Σ_q |n_q| ≤ 384 b²` on the grid of the schedule,
  `Round.tot_le_384`; `leafCodeC_nqC_cost_le`, `leafCodeC_nqC_cost_le_sched`).
* **The leaf string.** `leafPadC`: the counted padding to exactly `K` bits; **`leafStrC`**: the
  leaf code padded to `K` bits, read as a bit string on `Fin K`; **`leafStrC_val`**: its value is
  `Micro.encLB 7 bexp K (q ↦ T (rk q))`.
* **The leaves of the generated description.** `leafCodeC_nqC`, `leafStrC_nqC`: from the counted
  coefficients of a represented target the code and string are those of `nqG`;
  **`leafStrC_genD`**: on the grid of the schedule the string is the leaf of `Round.genD`;
  `lenOK_iff_leafCodeC`: the length test `Round.LenOK` at a leaf is the length of the executed
  code.
-/

open Matrix

namespace Graded

namespace Algo

namespace X

open Exec Round Sec5 Depth Prog

/-! ### Ranks of the coordinates on qubits -/

/-- **The bit strings of the leaf index are ranked by their binary value.** -/
lemma addrEqv_eq_rk (m : ℕ) (x : Bits (Fin m)) :
    ((Prog.addrEqv m x : Fin (2 ^ m)) : ℕ) = ((Rk.rk x : Fin (Rk.card (Bits (Fin m)))) : ℕ) := by
  rw [Rk.rk_fun]
  simp only [Prog.addrEqv, Equiv.trans_apply, finFunctionFinEquiv_apply, Equiv.arrowCongr_apply,
    Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> rfl

lemma enc0L_val (l : ℕ) (x : Bits (Fin (bexp l))) :
    ((enc0L l x : Fin (shp l).b) : ℕ) = ((Rk.rk x : Fin (Rk.card (Bits (Fin (bexp l))))) : ℕ) :=
  addrEqv_eq_rk (bexp l) x

/-- The coordinates on qubits and the leaf coordinates have the same number of ranks. -/
lemma card_LQb (l : ℕ) : Rk.card (LQb (bexp l)) = Rk.card (LQ (shp l)) := rfl

/-- **The ranks of the coordinates on qubits are the ranks of the leaf coordinates.** -/
lemma rk_eLQ (l : ℕ) (q : LQb (bexp l)) :
    ((Rk.rk (Prog.eLQ (enc0L l) q) : Fin (Rk.card (LQ (shp l)))) : ℕ) =
      ((Rk.rk q : Fin (Rk.card (LQb (bexp l)))) : ℕ) := by
  obtain ⟨x, y, p⟩ := q
  show ((Rk.rk ((enc0L l x, enc0L l y, p) : LQ (shp l)) : Fin _) : ℕ) = _
  rw [Rk.rk_pair, Rk.rk_pair, Rk.rk_pair, Rk.rk_pair, Rk.rk_fin, Rk.rk_fin, enc0L_val,
    enc0L_val]
  rfl

lemma cast_rk_eLQ (l : ℕ) (q : LQb (bexp l)) :
    Fin.cast (card_LQb l) (Rk.rk q) = Rk.rk (Prog.eLQ (enc0L l) q) :=
  Fin.ext (rk_eLQ l q).symm

/-! ### The rounded coefficients -/

/-- **The counted rounded coefficients** `⌊coord A q / g⌋ + [ω q]` of all leaf coordinates on
qubits, `g = 2^{−gx}`, in the order of their ranks (which is the order of the ranks of the leaf
coordinates, `rk_eLQ`). -/
def nqC (l e gx : ℕ) (X : DM (Rk.card (Ix (shp l) 0)) (Rk.card (Ix (shp l) 0)))
    (ω : LQ (shp l) → Bool) : Cnt (Fin (Rk.card (LQb (bexp l))) → ℤ) := do
  let s ← Gen.subC e gx
  let d ← Gen.subC gx e
  tabC (Rk.card (LQb (bexp l))) fun k =>
    rcoefC s d (leafNum X (Rk.unrk (Fin.cast (card_LQb l) k)))
      (ω (Rk.unrk (Fin.cast (card_LQb l) k)))

/-- **The rounded coefficients**: the entry of rank `rk q` is `nqG (enc0L l) g A ω q`. -/
theorem nqC_val {l e gx : ℕ} {X : DM (Rk.card (Ix (shp l) 0)) (Rk.card (Ix (shp l) 0))}
    {A : Mat (shp l) 0} (hX : RepX e X A) (ω : LQ (shp l) → Bool) (q : LQb (bexp l)) :
    (nqC l e gx X ω).val (Rk.rk q) = nqG (enc0L l) ((1 / 2 : ℝ) ^ gx) A ω q := by
  simp only [nqC, val_bind, Gen.subC_val, tabC_val]
  rw [cast_rk_eLQ, Rk.unrk_rk, rcoefC_coord hX]
  rfl

/-- The rounded coefficients as a function on the coordinates on qubits. -/
theorem nqC_fun {l e gx : ℕ} {X : DM (Rk.card (Ix (shp l) 0)) (Rk.card (Ix (shp l) 0))}
    {A : Mat (shp l) 0} (hX : RepX e X A) (ω : LQ (shp l) → Bool) :
    (fun q => (nqC l e gx X ω).val (Rk.rk q)) = nqG (enc0L l) ((1 / 2 : ℝ) ^ gx) A ω :=
  funext (nqC_val hX ω)

/-- **Width of the rounded coefficients**: below `2^{w + (gx − e) + 1}`. -/
lemma abs_nqC_lt {l e gx w : ℕ} {X : DM (Rk.card (Ix (shp l) 0)) (Rk.card (Ix (shp l) 0))}
    (hX : Bnd w X) (ω : LQ (shp l) → Bool) (k : Fin (Rk.card (LQb (bexp l)))) :
    |(nqC l e gx X ω).val k| < 2 ^ (w + (gx - e) + 1) := by
  simp only [nqC, val_bind, Gen.subC_val, tabC_val]
  exact abs_rcoefC_lt _ _ (abs_leafNum_lt hX _) _

/-- **The cost of the rounded coefficients**: three operations per coordinate. -/
theorem nqC_cost_le {l e gx w : ℕ} {X : DM (Rk.card (Ix (shp l) 0)) (Rk.card (Ix (shp l) 0))}
    (hX : Bnd w X) (ω : LQ (shp l) → Bool) :
    (nqC l e gx X ω).cost ≤ cN e gx + cN gx e +
      Rk.card (LQb (bexp l)) * (3 * cB (w + (gx - e) + (e - gx) + 1) + 1) := by
  have ht := tabC_cost_le (B := 3 * cB (w + (gx - e) + (e - gx) + 1))
    (fun k : Fin (Rk.card (LQb (bexp l))) =>
      rcoefC (e - gx) (gx - e) (leafNum X (Rk.unrk (Fin.cast (card_LQb l) k)))
        (ω (Rk.unrk (Fin.cast (card_LQb l) k))))
    fun k => rcoefC_cost_le _ _ (abs_leafNum_lt hX _) _
  simp only [nqC, cost_bind, Gen.subC_cost, Gen.subC_val]
  omega

/-! ### The public order of the coordinates -/

lemma sum_testBit (k p : ℕ) : ∀ m : ℕ,
    ∑ i ∈ Finset.range m, (if p.testBit (k + i) then 1 else 0) * 2 ^ i = p / 2 ^ k % 2 ^ m
  | 0 => by simp [Nat.mod_one]
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_testBit k p m, Nat.mod_pow_succ]
    congr 1
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (p / 2 ^ (k + m)) with h | h <;> simp [h, mul_comm]

/-- The rank of the bit string `i ↦ bit (k + i)` of `p`. -/
lemma rk_testBits (m k p : ℕ) :
    ((Rk.rk (fun i : Fin m => p.testBit (k + i)) : Fin (Rk.card (Bits (Fin m)))) : ℕ) =
      p / 2 ^ k % 2 ^ m := by
  rw [Rk.rk_fun, ← sum_testBit k p m,
    Finset.sum_range (fun i => (if p.testBit (k + i) then 1 else 0) * 2 ^ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Rk.rk_bool]
  rfl

/-- **The rank of the coordinate of index `p` in the public order** (`b = 2^bexp`):
`⌊p/b²⌋ + 2 (⌊p/b⌋ mod b) + 2b (p mod b)`. -/
lemma rk_coordOf (bexp p : ℕ) (hp : p < 2 ^ bexp * 2 ^ bexp * 2) :
    ((Rk.rk (Prog.coordOf bexp p) : Fin (Rk.card (LQb bexp))) : ℕ) =
      p / 2 ^ bexp / 2 ^ bexp + (p / 2 ^ bexp % 2 ^ bexp + p / 2 ^ bexp % 2 ^ bexp) +
        (2 ^ bexp + 2 ^ bexp) * (p % 2 ^ bexp) := by
  have h1 : ((Rk.rk (fun i : Fin bexp => p.testBit i) : Fin (Rk.card (Bits (Fin bexp)))) : ℕ) =
      p % 2 ^ bexp := by
    have := rk_testBits bexp 0 p
    simp only [zero_add, pow_zero, Nat.div_one] at this
    exact this
  have h2 := rk_testBits bexp bexp p
  have h3 : (if p.testBit (2 * bexp) then 1 else 0) = p / 2 ^ bexp / 2 ^ bexp := by
    have e2 : 2 ^ (2 * bexp) = 2 ^ bexp * 2 ^ bexp := by rw [two_mul, pow_add]
    have hq : p / 2 ^ bexp / 2 ^ bexp = p / 2 ^ (2 * bexp) := by
      rw [Nat.div_div_eq_div_mul, e2]
    have hlt : p / 2 ^ (2 * bexp) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), e2]; linarith
    rw [hq, Nat.testBit_eq_decide_div_mod_eq]
    obtain h | h := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt)
    · rw [h]; rfl
    · rw [h]; rfl
  unfold Prog.coordOf
  rw [Rk.rk_pair, Rk.rk_pair, Rk.rk_bool, h1, h2, h3]
  simp only [Rk.card_prod, Rk.card_bool, Rk.card_fun]
  ring

/-- **The counted rank of the coordinate of index `p` in the public order**: its row `p mod b`,
column `⌊p/b⌋ mod b` and part `⌊p/b²⌋` combined as `part + 2 column + 2b row`, nine counted
operations. -/
def leafIdxC (b p : ℕ) : Cnt ℕ := do
  let row ← Gen.modC p b
  let pc ← Gen.divC p b
  let col ← Gen.modC pc b
  let part ← Gen.divC pc b
  let bb ← addN b b
  let t1 ← Gen.mulC bb row
  let t2 ← addN col col
  let t3 ← addN part t2
  addN t3 t1

lemma leafIdxC_val (b p : ℕ) :
    (leafIdxC b p).val = p / b / b + (p / b % b + p / b % b) + (b + b) * (p % b) := rfl

/-- **The counted index is the rank of the coordinate.** -/
lemma leafIdxC_rk (bexp p : ℕ) (hp : p < 2 ^ bexp * 2 ^ bexp * 2) :
    (leafIdxC (2 ^ bexp) p).val =
      ((Rk.rk (Prog.coordOf bexp p) : Fin (Rk.card (LQb bexp))) : ℕ) := by
  rw [leafIdxC_val, rk_coordOf bexp p hp]

/-- **The cost of the counted index**: nine operations on numbers below `2^{2 bexp + 2}`. -/
lemma leafIdxC_cost_le (bexp p : ℕ) (hp : p < 2 ^ bexp * 2 ^ bexp * 2) :
    (leafIdxC (2 ^ bexp) p).cost ≤ 9 * cB (2 * bexp + 2) := by
  set b := 2 ^ bexp with hb
  have hb1 : 1 ≤ b := Nat.one_le_two_pow
  have hM : 2 ^ (2 * bexp + 2) = 4 * (b * b) := by
    rw [hb, pow_add, two_mul, pow_add]; ring
  have hbb : b ≤ b * b := Nat.le_mul_self b
  have hpc : p / b < 2 * b := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
  have hrow : p % b < b := Nat.mod_lt _ (by omega)
  have hcol : p / b % b < b := Nat.mod_lt _ (by omega)
  have hpart : p / b / b ≤ p / b := Nat.div_le_self _ _
  have ht1 : (b + b) * (p % b) < 2 * (b * b) := by
    have := Nat.mul_lt_mul_of_pos_left hrow (show 0 < b + b by omega)
    linarith
  have hlt : ∀ x, x < 4 * (b * b) → x < 2 ^ (2 * bexp + 2) := fun x hx => by rw [hM]; exact hx
  have c1 : cN p b ≤ cB (2 * bexp + 2) := cN_le_cB (hlt _ (by omega)) (hlt _ (by omega))
  have c2 : cN (p / b) b ≤ cB (2 * bexp + 2) := cN_le_cB (hlt _ (by omega)) (hlt _ (by omega))
  have c3 : cN b b ≤ cB (2 * bexp + 2) := cN_le_cB (hlt _ (by omega)) (hlt _ (by omega))
  have c4 : cN (b + b) (p % b) ≤ cB (2 * bexp + 2) :=
    cN_le_cB (hlt _ (by omega)) (hlt _ (by omega))
  have c5 : cN (p / b % b) (p / b % b) ≤ cB (2 * bexp + 2) :=
    cN_le_cB (hlt _ (by omega)) (hlt _ (by omega))
  have c6 : cN (p / b / b) (p / b % b + p / b % b) ≤ cB (2 * bexp + 2) :=
    cN_le_cB (hlt _ (by omega)) (hlt _ (by omega))
  have c7 : cN (p / b / b + (p / b % b + p / b % b)) ((b + b) * (p % b)) ≤ cB (2 * bexp + 2) :=
    cN_le_cB (hlt _ (by omega)) (hlt _ (by omega))
  simp only [leafIdxC, cost_bind, Gen.modC_cost, Gen.divC_cost, addN_cost, Gen.mulC_cost,
    Gen.modC_val, Gen.divC_val, addN_val, Gen.mulC_val]
  omega

/-- **A counted lookup** in a table of `n` entries at a computed index; the bounds test is charged
as one comparison. -/
def leafReadC {n : ℕ} (T : Fin n → ℤ) (k : ℕ) : Cnt ℤ :=
  ⟨if h : k < n then T ⟨k, h⟩ else 0, cN k n⟩

lemma leafReadC_val {n : ℕ} (T : Fin n → ℤ) (k : Fin n) : (leafReadC T k).val = T k := by
  simp [leafReadC]

/-! ### The leaf code -/

/-- **A counted run of `n` ones**, one operation per bit. -/
def leafOnesC : ℕ → Cnt (List Bool)
  | 0 => pure []
  | n + 1 => do
    let t ← leafOnesC n
    tick 1
    pure (true :: t)

lemma leafOnesC_val : ∀ n, (leafOnesC n).val = List.replicate n true
  | 0 => rfl
  | n + 1 => by simp [leafOnesC, leafOnesC_val n, List.replicate_succ]

lemma leafOnesC_cost : ∀ n, (leafOnesC n).cost = n
  | 0 => rfl
  | n + 1 => by simp [leafOnesC, leafOnesC_cost n]

/-- **The counted absolute value** of `v` given its sign `neg`: a negation if `neg`. -/
def absNegC (v : ℤ) (neg : Bool) : Cnt ℤ := if neg then negZ v else pure v

/-- **The counted block** `[sign] [seven low bits of |v|] 1^{⌊|v|/128⌋} [0]` of a coefficient `v`
(`Micro.blk 7`), with the list `r7 = 0, …, 6` of the bit positions: a sign test, an absolute
value, a remainder and a quotient by `128`, seven bit tests and one operation per bit written. -/
def leafBlockC (r7 : List ℕ) (v : ℤ) : Cnt (List Bool) := do
  let neg ← ltZ v 0
  let a ← absNegC v neg
  let lo ← Gen.modC a.toNat 128
  let hi ← Gen.divC a.toNat 128
  let bits ← Gen.mapC (fun i => Gen.testBitC lo i) r7
  let ones ← leafOnesC hi
  let tl ← Gen.appendC ones [false]
  let body ← Gen.appendC bits tl
  tick 1
  pure (neg :: body)

lemma absNegC_val (v : ℤ) : (absNegC v (decide (v < 0))).val.toNat = v.natAbs := by
  unfold absNegC
  by_cases hv : v < 0
  · simp only [hv, decide_true, if_true, negZ_val]; omega
  · simp only [hv, decide_false, Bool.false_eq_true, if_false, val_pure]; omega

lemma absNegC_cost_le (v : ℤ) (neg : Bool) : (absNegC v neg).cost ≤ cN v.natAbs 0 := by
  unfold absNegC
  cases neg
  · simp
  · simp

/-- **The counted block is the block of the leaf code.** -/
theorem leafBlockC_val (v : ℤ) : (leafBlockC (List.range 7) v).val =
    Micro.blk 7 (decide (v < 0)) (v.natAbs % 2 ^ 7) (v.natAbs / 2 ^ 7) := by
  simp only [leafBlockC, val_bind, ltZ_val, absNegC_val, Gen.modC_val, Gen.divC_val,
    Gen.mapC_val, Gen.testBitC_val, leafOnesC_val, Gen.appendC_val, val_pure, Micro.blk]
  norm_num

lemma length_leafBlockC (v : ℤ) :
    (leafBlockC (List.range 7) v).val.length = 9 + v.natAbs / 2 ^ 7 := by
  rw [leafBlockC_val, Micro.length_blk]

/-- **The cost of a block**: at most `11 cB(Z) + 2 ⌊|v|/128⌋ + 17` for `|v| < 2^Z`, `Z ≥ 8`. -/
lemma leafBlockC_cost_le {Z : ℕ} (hZ : 8 ≤ Z) {v : ℤ} (hv : |v| < 2 ^ Z) :
    (leafBlockC (List.range 7) v).cost ≤ 11 * cB Z + 2 * (v.natAbs / 2 ^ 7) + 17 := by
  have hvn : v.natAbs < 2 ^ Z := natAbs_lt_two_pow hv
  have h128 : 128 < 2 ^ Z :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hZ : 2 ^ 8 ≤ 2 ^ Z)
  have c0 : cN v.natAbs 0 ≤ cB Z := cN_le_cB hvn (by positivity)
  have c1 : cN v.natAbs 128 ≤ cB Z := cN_le_cB hvn h128
  have ca := absNegC_cost_le v (decide (v < 0))
  have hlo : v.natAbs % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have hmap := Gen.mapC_cost_le (fun i => Gen.testBitC (v.natAbs % 128) i) (List.range 7)
    (B := cB Z) fun i hi => by
      rw [Gen.testBitC_cost]
      rw [List.mem_range] at hi
      exact cN_le_cB (lt_trans hlo h128) (by omega)
  have hlen : ((Gen.mapC (fun i => Gen.testBitC (v.natAbs % 128) i) (List.range 7)).val).length
      = 7 := by simp
  simp only [List.length_range] at hmap
  simp only [leafBlockC, cost_bind, ltZ_cost, ltZ_val, Int.natAbs_zero, absNegC_val,
    Gen.modC_cost, Gen.divC_cost, Gen.modC_val, Gen.divC_val, leafOnesC_cost, leafOnesC_val,
    Gen.appendC_cost, Gen.appendC_val, List.length_replicate, hlen, cost_tick, cost_pure]
  norm_num
  omega

/-- **The counted leaf code** (`Micro.encListB 7`) of a coefficient table `T` in the order of the
ranks of `LQb bexp`: the blocks of all coordinates in the public order (`Prog.coordOf`), each
coefficient read from the table at its counted rank. -/
def leafCodeC (bexp : ℕ) (T : Fin (Rk.card (LQb bexp)) → ℤ) : Cnt (List Bool) := do
  let b ← Gen.pow2C bexp
  let bsq ← Gen.mulC b b
  let N ← addN bsq bsq
  let r7 ← Gen.rangeC 7
  let ps ← Gen.rangeC N
  Gen.flatMapC (fun p => do
    let k ← leafIdxC b p
    let v ← leafReadC T k
    leafBlockC r7 v) ps

lemma two_pow_k2 (bexp : ℕ) :
    2 ^ Prog.k2 bexp = 2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp := by
  rw [Prog.k2, pow_succ, two_mul, pow_add]; ring

/-- The coefficient read at the counted index of the coordinate of index `p`. -/
lemma read_leafIdxC (bexp : ℕ) (T : Fin (Rk.card (LQb bexp)) → ℤ) {p : ℕ}
    (hp : p < 2 ^ bexp * 2 ^ bexp * 2) :
    (leafReadC T (leafIdxC (2 ^ bexp) p).val).val = T (Rk.rk (Prog.coordOf bexp p)) := by
  rw [leafIdxC_rk bexp p hp, leafReadC_val]

/-- **The counted leaf code is the leaf code** of the coefficients `q ↦ T (rk q)`. -/
theorem leafCodeC_val (bexp : ℕ) (T : Fin (Rk.card (LQb bexp)) → ℤ) :
    (leafCodeC bexp T).val = Micro.encListB 7 bexp (fun q => T (Rk.rk q)) := by
  simp only [leafCodeC, val_bind, Gen.pow2C_val, Gen.mulC_val, addN_val, Gen.rangeC_val',
    Gen.flatMapC_val]
  unfold Micro.encListB Micro.blocks
  rw [← two_pow_k2]
  refine List.flatMap_congr fun p hp => ?_
  have hp' : p < 2 ^ bexp * 2 ^ bexp * 2 := by
    rw [List.mem_range, two_pow_k2] at hp; omega
  rw [read_leafIdxC bexp T hp', leafBlockC_val]
  rfl

/-- **The cost of the leaf code**: for table entries below `2^W`, at most
`(49 N + bexp + 9) cB(W + 2 bexp + 8)` for the `N = 2^{2 bexp + 1}` coordinates, plus three
operations per bit of the unary parts (`Σ_q |n_q|`). -/
theorem leafCodeC_cost_le (bexp W : ℕ) (T : Fin (Rk.card (LQb bexp)) → ℤ)
    (hT : ∀ k, |T k| < 2 ^ W) :
    (leafCodeC bexp T).cost ≤ (49 * 2 ^ Prog.k2 bexp + bexp + 9) * cB (W + 2 * bexp + 8) +
      3 * Prog.tot (fun q => T (Rk.rk q)) := by
  set Z := W + 2 * bexp + 8 with hZ
  set N := 2 ^ Prog.k2 bexp with hN
  have hcB1 : 1 ≤ cB Z := one_le_cB Z
  have hcZ : cB (2 * bexp + 2) ≤ cB Z := cB_mono (by omega)
  -- one coordinate
  have hstep : ∀ p ∈ List.range N,
      (leafIdxC (2 ^ bexp) p >>= fun k => leafReadC T k >>= fun v =>
          leafBlockC (List.range 7) v).cost +
        ((leafIdxC (2 ^ bexp) p >>= fun k => leafReadC T k >>= fun v =>
          leafBlockC (List.range 7) v).val.length + 1) ≤
        21 * cB Z + 27 + 3 * (T (Rk.rk (Prog.coordOf bexp p))).natAbs := by
    intro p hp
    have hp' : p < 2 ^ bexp * 2 ^ bexp * 2 := by
      rw [List.mem_range, hN, two_pow_k2] at hp; omega
    have hidx := leafIdxC_cost_le bexp p hp'
    have hkn : (leafIdxC (2 ^ bexp) p).val < Rk.card (LQb bexp) := by
      rw [leafIdxC_rk bexp p hp']; exact (Rk.rk _).isLt
    have hcard : Rk.card (LQb bexp) = 2 ^ bexp * (2 ^ bexp * 2) := rfl
    have hread : (leafReadC T (leafIdxC (2 ^ bexp) p).val).cost ≤ cB (2 * bexp + 2) := by
      show cN _ _ ≤ _
      have hM : 2 ^ bexp * (2 ^ bexp * 2) < 2 ^ (2 * bexp + 2) := by
        rw [pow_add, two_mul, pow_add]; nlinarith [Nat.one_le_two_pow (n := bexp)]
      exact cN_le_cB (by omega) (by omega)
    have hv : |T (Rk.rk (Prog.coordOf bexp p))| < 2 ^ Z :=
      abs_lt_mono (hT _) (by omega)
    have hblk := leafBlockC_cost_le (show 8 ≤ Z by omega) hv
    have hlen := length_leafBlockC (T (Rk.rk (Prog.coordOf bexp p)))
    have hdiv : (T (Rk.rk (Prog.coordOf bexp p))).natAbs / 2 ^ 7 ≤
        (T (Rk.rk (Prog.coordOf bexp p))).natAbs := Nat.div_le_self _ _
    simp only [cost_bind, val_bind]
    rw [read_leafIdxC bexp T hp', hlen]
    omega
  have hflat : (Gen.flatMapC (fun p => leafIdxC (2 ^ bexp) p >>= fun k => leafReadC T k >>=
      fun v => leafBlockC (List.range 7) v) (List.range N)).cost ≤
      N * (21 * cB Z + 27) + 3 * Prog.tot (fun q => T (Rk.rk q)) := by
    rw [Gen.flatMapC_cost, Prog.list_sum_range]
    calc _ ≤ ∑ p ∈ Finset.range N,
          (21 * cB Z + 27 + 3 * (T (Rk.rk (Prog.coordOf bexp p))).natAbs) :=
          Finset.sum_le_sum fun p hp => hstep p (List.mem_range.2 (Finset.mem_range.1 hp))
      _ = N * (21 * cB Z + 27) + 3 * Prog.tot (fun q => T (Rk.rk q)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
            ← Finset.mul_sum, hN,
            Prog.sum_coordOf (fun q => (T (Rk.rk q)).natAbs)]
          rfl
  have h1 := Gen.pow2C_cost_le bexp
  have h1' : bexp * cB (bexp + 1) ≤ bexp * cB Z := Nat.mul_le_mul_left _ (cB_mono (by omega))
  have hb : 2 ^ bexp < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hbsq : 2 ^ bexp * 2 ^ bexp < 2 ^ Z := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : cN (2 ^ bexp) (2 ^ bexp) ≤ cB Z := cN_le_cB hb hb
  have h3 : cN (2 ^ bexp * 2 ^ bexp) (2 ^ bexp * 2 ^ bexp) ≤ cB Z := cN_le_cB hbsq hbsq
  have h4 : (Gen.rangeC 7).cost ≤ 7 * cB Z :=
    (Gen.rangeC_cost_le' (Z := 3) (by norm_num)).trans
      (Nat.mul_le_mul_left _ (cB_mono (by omega)))
  have hNZ : 2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp < 2 ^ Z := by
    rw [← two_pow_k2]; exact Nat.pow_lt_pow_right (by norm_num) (by simp only [Prog.k2]; omega)
  have h5 : (Gen.rangeC (2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp)).cost ≤ N * cB Z := by
    rw [hN, two_pow_k2]; exact Gen.rangeC_cost_le' hNZ
  simp only [leafCodeC, cost_bind, Gen.pow2C_val, Gen.mulC_cost, Gen.mulC_val,
    addN_cost, addN_val, Gen.rangeC_val']
  rw [← two_pow_k2, ← hN] at *
  have e27 : N * 27 ≤ N * (27 * cB Z) := Nat.mul_le_mul_left _ (by omega)
  have eN : N * (21 * cB Z + 27) ≤ 48 * (N * cB Z) := by nlinarith
  have hfin : (49 * N + bexp + 9) * cB Z = 49 * (N * cB Z) + bexp * cB Z + 9 * cB Z := by ring
  rw [hfin]
  omega

/-- **The cost of the leaf code of the counted coefficients** of a target represented by
numerators below `2^w`. -/
theorem leafCodeC_nqC_cost_le {l e gx w : ℕ}
    {X : DM (Rk.card (Ix (shp l) 0)) (Rk.card (Ix (shp l) 0))} {A : Mat (shp l) 0}
    (hX : RepX e X A) (hw : Bnd w X) (ω : LQ (shp l) → Bool) :
    (leafCodeC (bexp l) (nqC l e gx X ω).val).cost ≤
      (49 * 2 ^ Prog.k2 (bexp l) + bexp l + 9) * cB (w + (gx - e) + 1 + 2 * bexp l + 8) +
        3 * Prog.tot (nqG (enc0L l) ((1 / 2 : ℝ) ^ gx) A ω) := by
  have h := leafCodeC_cost_le (bexp l) (w + (gx - e) + 1) (nqC l e gx X ω).val
    (abs_nqC_lt hw ω)
  rwa [nqC_fun hX ω] at h

/-- **The cost of the leaf code on the grid of the schedule**: under the leaf Frobenius envelope
`τ_b(A) ≤ 2λ` the unary parts take at most `3 · 384 b²` operations (`Round.tot_le_384`). -/
theorem leafCodeC_nqC_cost_le_sched {l e w : ℕ}
    {X : DM (Rk.card (Ix (shp l) 0)) (Rk.card (Ix (shp l) 0))} {A : Mat (shp l) 0}
    (hX : RepX e X A) (hw : Bnd w X) (hA : tau (shp l).b A ≤ 2 * lamS l 0)
    (ω : LQ (shp l) → Bool) :
    (leafCodeC (bexp l) (nqC l e (gridExp l) X ω).val).cost ≤
      (49 * 2 ^ Prog.k2 (bexp l) + bexp l + 9) *
        cB (w + (gridExp l - e) + 1 + 2 * bexp l + 8) + 3 * (384 * (2 ^ bexp l) ^ 2) := by
  have h1 := leafCodeC_nqC_cost_le (gx := gridExp l) hX hw ω
  have h2 := tot_le_384 A hA ω
  omega

/-! ### The leaf string -/

/-- **The counted padding** of a list of bits to exactly `K` bits (cut, or filled with zeros), one
operation per bit. -/
def leafPadC : ℕ → List Bool → Cnt (List Bool)
  | 0, _ => pure []
  | K + 1, L => do
    let t ← leafPadC K L.tail
    tick 1
    pure (L.headD false :: t)

lemma leafPadC_getD : ∀ (K : ℕ) (L : List Bool) (i : ℕ), i < K →
    (leafPadC K L).val.getD i false = L.getD i false
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | K + 1, L, 0, _ => by
    cases L <;> simp [leafPadC]
  | K + 1, L, i + 1, h => by
    have ih := leafPadC_getD K L.tail i (by omega)
    simp only [leafPadC, val_bind, val_pure, List.getD_cons_succ]
    rw [ih]
    cases L <;> simp

lemma leafPadC_cost : ∀ (K : ℕ) (L : List Bool), (leafPadC K L).cost = K
  | 0, _ => rfl
  | K + 1, L => by simp [leafPadC, leafPadC_cost K L.tail]

/-- **The counted leaf string**: the leaf code padded to exactly `K` bits, read as a bit string on
`Fin K` (`Micro.encLB 7`). -/
def leafStrC (bexp K : ℕ) (T : Fin (Rk.card (LQb bexp)) → ℤ) : Cnt (Bits (Fin K)) := do
  let L ← leafCodeC bexp T
  let P ← leafPadC K L
  pure fun i => P.getD i false

/-- **The counted leaf string is the leaf string** of the coefficients `q ↦ T (rk q)`. -/
theorem leafStrC_val (bexp K : ℕ) (T : Fin (Rk.card (LQb bexp)) → ℤ) :
    (leafStrC bexp K T).val = Micro.encLB 7 bexp K (fun q => T (Rk.rk q)) := by
  funext i
  simp only [leafStrC, val_bind, val_pure]
  rw [leafPadC_getD _ _ _ i.isLt, leafCodeC_val]
  rfl

/-- **The cost of the leaf string**: the leaf code and one operation per bit of the string. -/
lemma leafStrC_cost (bexp K : ℕ) (T : Fin (Rk.card (LQb bexp)) → ℤ) :
    (leafStrC bexp K T).cost = (leafCodeC bexp T).cost + K := by
  simp [leafStrC, leafPadC_cost]

/-! ### The leaves of the generated description -/

/-- **The executed leaf code of a represented leaf target** is the leaf code of its rounded
coefficients on the grid `2^{−gx}`. -/
theorem leafCodeC_nqC {l e gx : ℕ}
    {X : DM (Rk.card (Ix (shp l) 0)) (Rk.card (Ix (shp l) 0))} {A : Mat (shp l) 0}
    (hX : RepX e X A) (ω : LQ (shp l) → Bool) :
    (leafCodeC (bexp l) (nqC l e gx X ω).val).val =
      Micro.encListB 7 (bexp l) (nqG (enc0L l) ((1 / 2 : ℝ) ^ gx) A ω) := by
  rw [leafCodeC_val, nqC_fun hX ω]

/-- **The executed leaf string of a represented leaf target** is the leaf string of its rounded
coefficients on the grid `2^{−gx}`. -/
theorem leafStrC_nqC {l e gx K : ℕ}
    {X : DM (Rk.card (Ix (shp l) 0)) (Rk.card (Ix (shp l) 0))} {A : Mat (shp l) 0}
    (hX : RepX e X A) (ω : LQ (shp l) → Bool) :
    (leafStrC (bexp l) K (nqC l e gx X ω).val).val =
      Micro.encLB 7 (bexp l) K (nqG (enc0L l) ((1 / 2 : ℝ) ^ gx) A ω) := by
  rw [leafStrC_val, nqC_fun hX ω]

/-- **The executed leaf string is the leaf of the generated description** (`Round.genD` at a
leaf, on the grid of the schedule). -/
theorem leafStrC_genD {l e : ℕ} (hl : 4095 ≤ l) {F : SeedFamily l}
    {X : DM (Rk.card (Ix (shp l) 0)) (Rk.card (Ix (shp l) 0))} {A : Mat (shp l) 0}
    (hX : RepX e X A) (S : STree F 0) (ω : Om (shp l) 0) :
    (leafStrC (bexp l) (KL l) (nqC l e (gridExp l) X ω).val).val = genD hl (gS l) 0 S A ω :=
  leafStrC_nqC hX ω

/-- **The length test of a leaf** (`Round.LenOK`) is the length of the executed leaf code. -/
theorem lenOK_iff_leafCodeC {l e : ℕ} (hl : 4095 ≤ l) {F : SeedFamily l}
    {X : DM (Rk.card (Ix (shp l) 0)) (Rk.card (Ix (shp l) 0))} {A : Mat (shp l) 0}
    (hX : RepX e X A) (S : STree F 0) (ω : Om (shp l) 0) :
    LenOK hl (gS l) 0 S A ω ↔
      (leafCodeC (bexp l) (nqC l e (gridExp l) X ω).val).val.length ≤ KL l := by
  rw [leafCodeC_nqC hX ω]
  rfl

end X

end Algo

end Graded
