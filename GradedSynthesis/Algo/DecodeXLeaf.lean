import GradedSynthesis.Algo.XLeafCode

/-!
# The leaf decoder, executed (Section 5, Eqs. (132)–(138); Proposition 3.1(iii))

A leaf of a finite program description (`Round.FDesc`) is a string of `K` bits. On a valid leaf
code it is the code `Micro.encLB 7` of integer coefficients `n_q`: one block
`[sign] [7 low bits of |n_q|] 1^{⌊|n_q|/128⌋} [0]` per coordinate in the public order
(`Prog.coordOf`), padded with zeros. Here the code is read back, in the counted monad, into the
table of the coefficients in the order of the ranks of the coordinates on qubits, which is the
table consumed by the leaf encoder `leafCodeC`/`leafStrC` of `Algo/XLeafCode.lean`.

* **Blocks.** `headC`, `lowBitsC` (seven bits, least significant first, `lowBitsC_testBit`),
  `onesC` (the unary run and its terminating zero, `onesC_replicate`) and `blkValC`
  (`±(lo + 128 hi)`): **`blockDecC_blk`**, the parse of the block of a coefficient `v` is `v`.
  `blocksDecC n`: `n` consecutive blocks; **`blocksDecC_encListB`**: the parse of the leaf code
  returns the coefficients in the public order.
* **The table.** `leafPubC`: the public index `row + b (col + b part)` of the rank
  `part + 2 col + 2b row` (the inverse of `leafIdxC`, `leafPubC_rk`); `leafGetC`: a counted
  lookup. **`leafDecC bexp K s`**: the bits of `s`, the `2b²` blocks, and the table in the order
  of the ranks.
* **Values.** **`leafDecC_val`**: on the leaf code of coefficients whose code fits into `K` bits
  the entry of rank `rk q` is `n_q`; **`leafDecC_leafStrC`**: decoding the counted leaf string
  of a table returns the table (the decoder inverts `leafStrC`).
* **Valid leaf codes.** `LeafCode bexp K G s`: `s` is the code of coefficients whose code fits
  into `K` bits and whose intervals fit into the `2^G` addresses of the leaf circuit
  (`Prog.tot n ≤ 2^G`, the condition of `Prog.leafU_block`). `leafCoef`: the decoded
  coefficients; `leafCode_iff`: a string is a valid code iff its decoded coefficients satisfy the
  two bounds and re-encode to it; hence validity is decidable.
* **Costs.** For every string (valid or not) and `Z = leafZ bexp K = size K + 2 bexp + 10`:
  `blocksDecC_cost_le` (the blocks cost `18 cB(Z) + 1` each and one unit `cB(Z)` per bit of the
  unary parts), **`leafDecC_cost_le`**: the decoder costs at most
  `30 (K + 2b² + bexp + 1) cB(Z)`, `b = 2^bexp`: linear in `K` and in the number of coordinates,
  with operations on numbers of `Z` bits; a polynomial in `b` for `K = 21 b²`. The decoded
  coefficients are below `2^{K + 7}` (`abs_leafDecC_lt`).
-/

open Matrix

namespace Graded

namespace Algo

namespace X

open Exec Round Sec5 Depth Prog

/-! ### Reading the blocks of a list of bits -/

/-- **The bits of a leaf string** as a list (`Micro.pbits`), one operation per bit. -/
def leafBitsC {K : ℕ} (s : Bits (Fin K)) : Cnt (List Bool) := ⟨Micro.pbits K s, K⟩

/-- **The counted first bit** of a list (`false` on the empty list) and the rest: one
operation. -/
def headC (L : List Bool) : Cnt (Bool × List Bool) := ⟨(L.headD false, L.tail), 1⟩

/-- **The counted value of `k` bits**, least significant first: `v = b₀ + 2 v'` with the value
`v'` of the next `k − 1` bits, two counted sums per bit. -/
def lowBitsC : ℕ → List Bool → Cnt (ℕ × List Bool)
  | 0, L => pure (0, L)
  | k + 1, L => do
    let r ← lowBitsC k L.tail
    let d ← addN r.1 r.1
    let v ← addN (if L.headD false then 1 else 0) d
    pure (v, r.2)

/-- **The counted unary run**: the number of leading ones (one counted increment per one) and
the list after the terminating zero (one operation). -/
def onesC : List Bool → Cnt (ℕ × List Bool)
  | [] => pure (0, [])
  | true :: L => do
    let r ← onesC L
    let n ← addN r.1 1
    pure (n, r.2)
  | false :: L => do
    tick 1
    pure (0, L)

/-- **The counted value of a block**: `±(lo + 128 hi)`, a product, a sum and a negation. -/
def blkValC (neg : Bool) (lo hi : ℕ) : Cnt ℤ := do
  let t ← Gen.mulC 128 hi
  let a ← addN lo t
  if neg then negZ (a : ℤ) else pure (a : ℤ)

/-- **The counted parse of one block** `[sign] [7 low bits] 1^q [0]` of the leaf code: the
coefficient and the rest of the list. -/
def blockDecC (L : List Bool) : Cnt (ℤ × List Bool) := do
  let s ← headC L
  let lo ← lowBitsC 7 s.2
  let hi ← onesC lo.2
  let v ← blkValC s.1 lo.1 hi.1
  pure (v, hi.2)

/-- **The counted parse of `n` consecutive blocks**, one more operation per block. -/
def blocksDecC : ℕ → List Bool → Cnt (List ℤ × List Bool)
  | 0, L => pure ([], L)
  | n + 1, L => do
    let a ← blockDecC L
    let r ← blocksDecC n a.2
    tick 1
    pure (a.1 :: r.1, r.2)

@[simp] lemma headC_val (L : List Bool) : (headC L).val = (L.headD false, L.tail) := rfl
@[simp] lemma headC_cost (L : List Bool) : (headC L).cost = 1 := rfl
@[simp] lemma leafBitsC_val {K : ℕ} (s : Bits (Fin K)) : (leafBitsC s).val = Micro.pbits K s :=
  rfl
@[simp] lemma leafBitsC_cost {K : ℕ} (s : Bits (Fin K)) : (leafBitsC s).cost = K := rfl

/-! ### Values on the leaf code -/

/-- **The value of `k` bits read from a list**, least significant first. -/
lemma lowBitsC_val_map (R : List Bool) : ∀ (k : ℕ) (b : ℕ → Bool),
    (lowBitsC k ((List.range k).map b ++ R)).val =
      (∑ i ∈ Finset.range k, (if b i then 1 else 0) * 2 ^ i, R)
  | 0, b => by simp [lowBitsC]
  | k + 1, b => by
    have ih := lowBitsC_val_map R k (fun i => b (i + 1))
    have e : (List.range (k + 1)).map b ++ R =
        b 0 :: ((List.range k).map (fun i => b (i + 1)) ++ R) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
      rfl
    rw [e]
    simp only [lowBitsC, val_bind, addN_val, val_pure, List.headD_cons, List.tail_cons, ih]
    have hs : ∑ i ∈ Finset.range (k + 1), (if b i then 1 else 0) * 2 ^ i =
        (∑ i ∈ Finset.range k, (if b (i + 1) then 1 else 0) * 2 ^ i) * 2 +
          (if b 0 then 1 else 0) := by
      rw [Finset.sum_range_succ', Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · ring
    rw [hs]
    congr 1
    ring

/-- **Seven low bits**: the bits of `r < 2^7` read back are `r`. -/
lemma lowBitsC_testBit (R : List Bool) {r : ℕ} (hr : r < 2 ^ 7) :
    (lowBitsC 7 ((List.range 7).map r.testBit ++ R)).val = (r, R) := by
  rw [lowBitsC_val_map]
  have h := sum_testBit 0 r 7
  simp only [zero_add, pow_zero, Nat.div_one] at h
  rw [h, Nat.mod_eq_of_lt hr]

/-- **The unary run** `1^q 0` is read as `q`. -/
lemma onesC_replicate (R : List Bool) : ∀ q : ℕ,
    (onesC (List.replicate q true ++ false :: R)).val = (q, R)
  | 0 => by simp [onesC]
  | q + 1 => by
    rw [List.replicate_succ, List.cons_append]
    simp only [onesC, val_bind, addN_val, val_pure, onesC_replicate R q]

lemma blkValC_val (neg : Bool) (lo hi : ℕ) :
    (blkValC neg lo hi).val =
      if neg then -((lo + 128 * hi : ℕ) : ℤ) else ((lo + 128 * hi : ℕ) : ℤ) := by
  cases neg <;> simp [blkValC]

/-- **The parse of the block of a coefficient** `v` (`Micro.blk 7` of its sign, the seven low
bits and the quotient of `|v|` by `128`) returns `v` and the rest of the list. -/
theorem blockDecC_blk (v : ℤ) (R : List Bool) :
    (blockDecC (Micro.blk 7 (decide (v < 0)) (v.natAbs % 2 ^ 7) (v.natAbs / 2 ^ 7) ++ R)).val =
      (v, R) := by
  have hr : v.natAbs % 2 ^ 7 < 2 ^ 7 := Nat.mod_lt _ (by norm_num)
  have e : Micro.blk 7 (decide (v < 0)) (v.natAbs % 2 ^ 7) (v.natAbs / 2 ^ 7) ++ R =
      decide (v < 0) :: ((List.range 7).map (v.natAbs % 2 ^ 7).testBit ++
        (List.replicate (v.natAbs / 2 ^ 7) true ++ false :: R)) := by
    simp [Micro.blk]
  rw [e]
  simp only [blockDecC, val_bind, headC_val, List.headD_cons, List.tail_cons,
    lowBitsC_testBit _ hr, onesC_replicate, blkValC_val, val_pure]
  have hm : v.natAbs % 2 ^ 7 + 128 * (v.natAbs / 2 ^ 7) = v.natAbs := by
    have := Nat.mod_add_div v.natAbs (2 ^ 7)
    norm_num at this ⊢
    omega
  rw [hm]
  by_cases hv : v < 0
  · simp only [hv, decide_true, if_true]
    congr 1
    omega
  · simp only [hv, decide_false, Bool.false_eq_true, if_false]
    congr 1
    omega

/-- The parse of consecutive blocks of a flat map. -/
lemma blocksDecC_flatMap (f : ℕ → List Bool) (g : ℕ → ℤ)
    (hf : ∀ p R, (blockDecC (f p ++ R)).val = (g p, R)) (R : List Bool) :
    ∀ (n st : ℕ), (blocksDecC n ((List.range' st n).flatMap f ++ R)).val =
      ((List.range' st n).map g, R)
  | 0, st => by simp [blocksDecC]
  | n + 1, st => by
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc]
    have ih := blocksDecC_flatMap f g hf R n (st + 1)
    simp only [blocksDecC, val_bind, val_pure, hf, ih, List.map_cons]

/-- **The parse of the leaf code returns the coefficients in the public order.** -/
theorem blocksDecC_encListB (bexp : ℕ) (nq : LQb bexp → ℤ) (R : List Bool) :
    (blocksDecC (2 ^ k2 bexp) (Micro.encListB 7 bexp nq ++ R)).val =
      ((List.range (2 ^ k2 bexp)).map fun p => nq (coordOf bexp p), R) := by
  unfold Micro.encListB Micro.blocks
  rw [List.range_eq_range']
  exact blocksDecC_flatMap _ _ (fun p R' => blockDecC_blk (nq (coordOf bexp p)) R') R _ 0

/-! ### The table in the order of the ranks -/

/-- **The counted public index of a rank** `k = part + 2 col + 2b row` of the coordinates on
qubits (`b = 2^bexp`, `rk_coordOf`): `row + b (col + b part)`, eight counted operations (the
inverse of `leafIdxC`). -/
def leafPubC (b k : ℕ) : Cnt ℕ := do
  let part ← Gen.modC k 2
  let k' ← Gen.divC k 2
  let col ← Gen.modC k' b
  let row ← Gen.divC k' b
  let t1 ← Gen.mulC b part
  let t2 ← addN col t1
  let t3 ← Gen.mulC b t2
  addN row t3

lemma leafPubC_val (b k : ℕ) :
    (leafPubC b k).val = k / 2 / b + b * (k / 2 % b + b * (k % 2)) := rfl

/-- **The public index of the rank of a coordinate is its index.** -/
lemma leafPubC_rk (bexp : ℕ) (q : LQb bexp) :
    (leafPubC (2 ^ bexp) (Rk.rk q : Fin (Rk.card (LQb bexp)))).val = idxOf q := by
  set p := idxOf q with hp
  have hplt : p < 2 ^ bexp * 2 ^ bexp * 2 := by
    have h1 := idxOf_lt q
    rw [two_pow_k2] at h1
    linarith
  have hrk : ((Rk.rk q : Fin (Rk.card (LQb bexp))) : ℕ) = p / 2 ^ bexp / 2 ^ bexp +
      (p / 2 ^ bexp % 2 ^ bexp + p / 2 ^ bexp % 2 ^ bexp) + (2 ^ bexp + 2 ^ bexp) *
        (p % 2 ^ bexp) := by
    rw [← rk_coordOf bexp p hplt, hp, coordOf_idxOf]
  rw [leafPubC_val, hrk]
  set b := 2 ^ bexp with hbdef
  have hb : 0 < b := by positivity
  have hpart : p / b / b < 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    linarith
  have hcol : p / b % b < b := Nat.mod_lt _ hb
  have hrow : p % b < b := Nat.mod_lt _ hb
  have e1 : p / b / b + (p / b % b + p / b % b) + (b + b) * (p % b) =
      p / b / b + 2 * (p / b % b + b * (p % b)) := by ring
  have e2 : (p / b / b + 2 * (p / b % b + b * (p % b))) % 2 = p / b / b := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpart]
  have e3 : (p / b / b + 2 * (p / b % b + b * (p % b))) / 2 = p / b % b + b * (p % b) := by
    rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hpart, zero_add]
  have e4 : (p / b % b + b * (p % b)) % b = p / b % b := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcol]
  have e5 : (p / b % b + b * (p % b)) / b = p % b := by
    rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hcol, zero_add]
  rw [e1, e2, e3, e4, e5]
  have h1 := Nat.mod_add_div p b
  have h2 := Nat.mod_add_div (p / b) b
  calc p % b + b * (p / b % b + b * (p / b / b)) = p % b + b * (p / b) := by rw [h2]
    _ = p := h1

/-- **A counted lookup** in a list at a computed index (`0` beyond its length); the bounds test
is charged as one comparison. -/
def leafGetC (vs : List ℤ) (p : ℕ) : Cnt ℤ := ⟨vs.getD p 0, cN p vs.length⟩

@[simp] lemma leafGetC_val (vs : List ℤ) (p : ℕ) : (leafGetC vs p).val = vs.getD p 0 := rfl
@[simp] lemma leafGetC_cost (vs : List ℤ) (p : ℕ) : (leafGetC vs p).cost = cN p vs.length :=
  rfl

/-- **The counted leaf decoder**: the bits of the leaf string, the `2b²` blocks of the leaf code
in the public order (`b = 2^bexp`), and the table of the coefficients in the order of the ranks
of the coordinates on qubits (the order of `leafCodeC`). -/
def leafDecC (bexp K : ℕ) (s : Bits (Fin K)) : Cnt (Fin (Rk.card (LQb bexp)) → ℤ) := do
  let L ← leafBitsC s
  let b ← Gen.pow2C bexp
  let bsq ← Gen.mulC b b
  let N ← addN bsq bsq
  let r ← blocksDecC N L
  tabC (Rk.card (LQb bexp)) fun k => do
    let p ← leafPubC b k
    leafGetC r.1 p

/-- **The decoder reads the leaf code**: on the code `Micro.encLB 7` of coefficients whose code
fits into `K` bits, the entry of rank `rk q` is the coefficient `n_q`. -/
theorem leafDecC_val (bexp K : ℕ) (nq : LQb bexp → ℤ)
    (h : (Micro.encListB 7 bexp nq).length ≤ K) (q : LQb bexp) :
    (leafDecC bexp K (Micro.encLB 7 bexp K nq)).val (Rk.rk q) = nq q := by
  simp only [leafDecC, val_bind, leafBitsC_val, Gen.pow2C_val, Gen.mulC_val, addN_val,
    tabC_val, leafGetC_val]
  rw [Micro.pbits_encLB 7 bexp K nq h, ← two_pow_k2, blocksDecC_encListB, leafPubC_rk]
  have hi : idxOf q < (List.map (fun p => nq (coordOf bexp p)) (List.range (2 ^ k2 bexp))).length :=
    by simpa using idxOf_lt q
  rw [List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_range, coordOf_idxOf]

/-- The decoder on a valid code, as a table. -/
theorem leafDecC_encLB (bexp K : ℕ) (nq : LQb bexp → ℤ)
    (h : (Micro.encListB 7 bexp nq).length ≤ K) :
    (leafDecC bexp K (Micro.encLB 7 bexp K nq)).val = fun k => nq (Rk.unrk k) := by
  funext k
  have := leafDecC_val bexp K nq h (Rk.unrk k)
  rwa [Rk.rk_unrk] at this

/-- **The decoder inverts the counted leaf string**: decoding the leaf string `leafStrC` of a
table whose code fits into `K` bits returns the table. -/
theorem leafDecC_leafStrC (bexp K : ℕ) (T : Fin (Rk.card (LQb bexp)) → ℤ)
    (h : (Micro.encListB 7 bexp (fun q => T (Rk.rk q))).length ≤ K) :
    (leafDecC bexp K (leafStrC bexp K T).val).val = T := by
  rw [leafStrC_val, leafDecC_encLB bexp K _ h]
  funext k
  rw [Rk.rk_unrk]

/-! ### Valid leaf codes -/

/-- **The decoded coefficients** of a leaf string. -/
def leafCoef (bexp K : ℕ) (s : Bits (Fin K)) (q : LQb bexp) : ℤ :=
  (leafDecC bexp K s).val (Rk.rk q)

lemma leafCoef_encLB (bexp K : ℕ) (nq : LQb bexp → ℤ)
    (h : (Micro.encListB 7 bexp nq).length ≤ K) :
    leafCoef bexp K (Micro.encLB 7 bexp K nq) = nq :=
  funext (leafDecC_val bexp K nq h)

/-- **A valid leaf code** of `K` bits for the address width `G`: the leaf code `Micro.encLB 7` of
integer coefficients whose code fits into `K` bits and whose intervals fit into the `2^G`
addresses of the leaf circuit (`Prog.tot n ≤ 2^G`, the condition of `Prog.leafU_block`). -/
def LeafCode (bexp K G : ℕ) (s : Bits (Fin K)) : Prop :=
  ∃ nq : LQb bexp → ℤ, (Micro.encListB 7 bexp nq).length ≤ K ∧ tot nq ≤ 2 ^ G ∧
    Micro.encLB 7 bexp K nq = s

/-- **A string is a valid leaf code iff its decoded coefficients satisfy the two bounds and
re-encode to it.** -/
theorem leafCode_iff (bexp K G : ℕ) (s : Bits (Fin K)) :
    LeafCode bexp K G s ↔ (Micro.encListB 7 bexp (leafCoef bexp K s)).length ≤ K ∧
      tot (leafCoef bexp K s) ≤ 2 ^ G ∧ Micro.encLB 7 bexp K (leafCoef bexp K s) = s := by
  constructor
  · rintro ⟨nq, h1, h2, rfl⟩
    rw [leafCoef_encLB bexp K nq h1]
    exact ⟨h1, h2, rfl⟩
  · intro h
    exact ⟨_, h⟩

instance (bexp K G : ℕ) (s : Bits (Fin K)) : Decidable (LeafCode bexp K G s) :=
  decidable_of_iff _ (leafCode_iff bexp K G s).symm

/-- The decoded coefficients of a valid leaf code fit into `K` bits. -/
lemma LeafCode.len {bexp K G : ℕ} {s : Bits (Fin K)} (h : LeafCode bexp K G s) :
    (Micro.encListB 7 bexp (leafCoef bexp K s)).length ≤ K :=
  ((leafCode_iff bexp K G s).1 h).1

/-- The decoded coefficients of a valid leaf code fit into the `2^G` addresses. -/
lemma LeafCode.tot_le {bexp K G : ℕ} {s : Bits (Fin K)} (h : LeafCode bexp K G s) :
    tot (leafCoef bexp K s) ≤ 2 ^ G :=
  ((leafCode_iff bexp K G s).1 h).2.1

/-- A valid leaf code is the leaf code of its decoded coefficients. -/
lemma LeafCode.enc {bexp K G : ℕ} {s : Bits (Fin K)} (h : LeafCode bexp K G s) :
    Micro.encLB 7 bexp K (leafCoef bexp K s) = s :=
  ((leafCode_iff bexp K G s).1 h).2.2

/-- **The leaf code of the zero coefficients is valid** when `9 · 2b² ≤ K`. -/
lemma leafCode_zero (bexp K G : ℕ) (hK : 9 * 2 ^ k2 bexp ≤ K) :
    LeafCode bexp K G (Micro.encLB 7 bexp K fun _ => 0) := by
  refine ⟨fun _ => 0, ?_, ?_, rfl⟩
  · rw [Micro.length_encListB]
    simpa using hK
  · simp [tot]

/-! ### Lengths, widths and costs for every string -/

lemma lowBitsC_lt : ∀ (k : ℕ) (L : List Bool), (lowBitsC k L).val.1 < 2 ^ k
  | 0, _ => by simp [lowBitsC]
  | k + 1, L => by
    have ih := lowBitsC_lt k L.tail
    simp only [lowBitsC, val_bind, addN_val, val_pure]
    rw [pow_succ]
    split_ifs <;> omega

lemma lowBitsC_len : ∀ (k : ℕ) (L : List Bool), (lowBitsC k L).val.2.length ≤ L.length
  | 0, _ => by simp [lowBitsC]
  | k + 1, L => by
    have ih := lowBitsC_len k L.tail
    simp only [lowBitsC, val_bind, addN_val, val_pure]
    rw [List.length_tail] at ih
    omega

lemma lowBitsC_cost_le {Z : ℕ} : ∀ (k : ℕ) (L : List Bool), k ≤ Z →
    (lowBitsC k L).cost ≤ 2 * k * cB Z
  | 0, _, _ => by simp [lowBitsC]
  | k + 1, L, hk => by
    have ih := lowBitsC_cost_le (Z := Z) k L.tail (by omega)
    have hv := lowBitsC_lt k L.tail
    have hkZ : 2 ^ (k + 1) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hk
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have h1 : cN (lowBitsC k L.tail).val.1 (lowBitsC k L.tail).val.1 ≤ cB Z :=
      cN_le_cB (by omega) (by omega)
    have h2 : cN (if L.headD false then 1 else 0)
        ((lowBitsC k L.tail).val.1 + (lowBitsC k L.tail).val.1) ≤ cB Z :=
      cN_le_cB (by split_ifs <;> omega) (by omega)
    simp only [lowBitsC, cost_bind, addN_cost, addN_val, cost_pure]
    nlinarith

lemma onesC_le : ∀ L : List Bool, (onesC L).val.1 + (onesC L).val.2.length ≤ L.length
  | [] => by simp [onesC]
  | true :: L => by
    have ih := onesC_le L
    simp only [onesC, val_bind, addN_val, val_pure, List.length_cons]
    omega
  | false :: L => by simp [onesC]

/-- **The unary run costs one unit `cB Z` per bit read.** -/
lemma onesC_cost_le {Z : ℕ} : ∀ L : List Bool, L.length < 2 ^ Z →
    (onesC L).cost + cB Z * (onesC L).val.2.length ≤ cB Z * L.length
  | [] => fun _ => by simp [onesC]
  | true :: L => fun hL => by
    have ih := onesC_cost_le (Z := Z) L (by simp at hL; omega)
    have hle := onesC_le L
    simp only [List.length_cons] at hL
    have h1 : cN (onesC L).val.1 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
    simp only [onesC, cost_bind, addN_cost, val_bind, addN_val, val_pure, cost_pure,
      List.length_cons]
    nlinarith
  | false :: L => fun _ => by
    have := one_le_cB Z
    simp only [onesC, cost_bind, cost_tick, val_bind, val_pure, cost_pure, List.length_cons]
    nlinarith

lemma blkValC_cost_le {Z lo hi : ℕ} (neg : Bool) (hlo : lo < 128)
    (hZ : 128 * (hi + 2) ≤ 2 ^ Z) : (blkValC neg lo hi).cost ≤ 3 * cB Z := by
  have h1 : cN 128 hi ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 : cN lo (128 * hi) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : cN (lo + 128 * hi) 0 ≤ cB Z := cN_le_cB (by omega) (by positivity)
  cases neg
  · simp only [blkValC, cost_bind, Gen.mulC_cost, Gen.mulC_val, addN_cost, addN_val,
      Bool.false_eq_true, if_false, cost_pure]
    omega
  · simp only [blkValC, cost_bind, Gen.mulC_cost, Gen.mulC_val, addN_cost, addN_val, if_true,
      negZ_cost]
    have e : ((lo + 128 * hi : ℕ) : ℤ).natAbs = lo + 128 * hi := Int.natAbs_natCast _
    rw [e]
    omega

lemma blockDecC_len (L : List Bool) : (blockDecC L).val.2.length ≤ L.length := by
  have h1 := lowBitsC_len 7 L.tail
  have h2 := onesC_le (lowBitsC 7 L.tail).val.2
  simp only [blockDecC, val_bind, headC_val, val_pure]
  rw [List.length_tail] at h1
  omega

/-- **One block costs `18 cB Z` and one unit `cB Z` per bit of its unary part.** -/
lemma blockDecC_cost_le {Z : ℕ} (L : List Bool) (hZ : 128 * (L.length + 2) ≤ 2 ^ Z)
    (hZ7 : 7 ≤ Z) :
    (blockDecC L).cost + cB Z * (blockDecC L).val.2.length ≤ 18 * cB Z + cB Z * L.length := by
  have hc1 := one_le_cB Z
  have h1 := lowBitsC_len 7 L.tail
  rw [List.length_tail] at h1
  have hlo := lowBitsC_lt 7 L.tail
  have hlow := lowBitsC_cost_le (Z := Z) 7 L.tail hZ7
  set L2 := (lowBitsC 7 L.tail).val.2 with hL2
  have h2 := onesC_le L2
  have hones := onesC_cost_le (Z := Z) L2 (by omega)
  have hval := blkValC_cost_le (Z := Z) (L.headD false) (lo := (lowBitsC 7 L.tail).val.1)
    (hi := (onesC L2).val.1) (by norm_num at hlo; omega) (by omega)
  have hmono : cB Z * L2.length ≤ cB Z * L.length := Nat.mul_le_mul_left _ (by omega)
  simp only [blockDecC, cost_bind, headC_cost, headC_val, val_bind, cost_pure, val_pure]
  rw [← hL2]
  omega

lemma blockDecC_abs_lt (L : List Bool) : |(blockDecC L).val.1| < 2 ^ (L.length + 7) := by
  have h1 := lowBitsC_len 7 L.tail
  rw [List.length_tail] at h1
  have hlo := lowBitsC_lt 7 L.tail
  have h2 := onesC_le (lowBitsC 7 L.tail).val.2
  have hpow : L.length + 1 ≤ 2 ^ L.length := Nat.lt_two_pow_self
  simp only [blockDecC, val_bind, headC_val, blkValC_val, val_pure]
  generalize (onesC (lowBitsC 7 L.tail).val.2).val.2.length = r at h2
  generalize (onesC (lowBitsC 7 L.tail).val.2).val.1 = hi at h2 ⊢
  generalize (lowBitsC 7 L.tail).val.2.length = m at h1 h2
  generalize (lowBitsC 7 L.tail).val.1 = lo at hlo ⊢
  generalize L.headD false = sg
  have hn : lo + 128 * hi < 2 ^ (L.length + 7) := by
    rw [pow_add]
    norm_num at hlo ⊢
    omega
  have hn' : (((lo + 128 * hi : ℕ) : ℤ)) < 2 ^ (L.length + 7) := by exact_mod_cast hn
  have h0 : (0 : ℤ) ≤ ((lo + 128 * hi : ℕ) : ℤ) := Int.natCast_nonneg _
  cases sg
  · simp only [Bool.false_eq_true, if_false]
    rw [abs_of_nonneg h0]
    exact hn'
  · simp only [if_true]
    rw [abs_neg, abs_of_nonneg h0]
    exact hn'

lemma blocksDecC_len : ∀ (n : ℕ) (L : List Bool), (blocksDecC n L).val.2.length ≤ L.length
  | 0, _ => by simp [blocksDecC]
  | n + 1, L => by
    have h1 := blockDecC_len L
    have h2 := blocksDecC_len n (blockDecC L).val.2
    simp only [blocksDecC, val_bind, val_pure]
    omega

lemma length_blocksDecC : ∀ (n : ℕ) (L : List Bool), (blocksDecC n L).val.1.length = n
  | 0, _ => by simp [blocksDecC]
  | n + 1, L => by
    simp only [blocksDecC, val_bind, val_pure, List.length_cons, length_blocksDecC n]

/-- **The parsed coefficients are below `2^{|L| + 7}`** for every list `L`. -/
lemma abs_blocksDecC_lt : ∀ (n : ℕ) (L : List Bool), ∀ v ∈ (blocksDecC n L).val.1,
    |v| < 2 ^ (L.length + 7)
  | 0, _ => by simp [blocksDecC]
  | n + 1, L => by
    intro v hv
    simp only [blocksDecC, val_bind, val_pure, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact blockDecC_abs_lt L
    · have h1 := abs_blocksDecC_lt n (blockDecC L).val.2 v hv
      have h2 := blockDecC_len L
      exact lt_of_lt_of_le h1 (pow_le_pow_right₀ (by norm_num) (by omega))

/-- **The blocks cost `18 cB Z + 1` each and one unit `cB Z` per bit of their unary parts**,
for every list `L` with `128 (|L| + 2) ≤ 2^Z`. -/
lemma blocksDecC_cost_le {Z : ℕ} (hZ7 : 7 ≤ Z) : ∀ (n : ℕ) (L : List Bool),
    128 * (L.length + 2) ≤ 2 ^ Z →
    (blocksDecC n L).cost + cB Z * (blocksDecC n L).val.2.length ≤
      n * (18 * cB Z + 1) + cB Z * L.length
  | 0, L, _ => by simp [blocksDecC]
  | n + 1, L, hZ => by
    have h1 := blockDecC_cost_le L hZ hZ7
    have hlen := blockDecC_len L
    have h2 := blocksDecC_cost_le hZ7 n (blockDecC L).val.2 (by omega)
    simp only [blocksDecC, cost_bind, cost_tick, val_bind, cost_pure, val_pure]
    nlinarith

lemma leafPubC_lt {b k : ℕ} (hb : 0 < b) (hk : k < b * (b * 2)) :
    (leafPubC b k).val < b * (b * 2) := by
  rw [leafPubC_val]
  have hpart : k % 2 ≤ 1 := by omega
  have hcol : k / 2 % b < b := Nat.mod_lt _ hb
  have hrow : k / 2 / b < b := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    nlinarith
  have h1 : b * (k / 2 % b + b * (k % 2)) ≤ b * (b - 1 + b) := by
    apply Nat.mul_le_mul_left
    have : b * (k % 2) ≤ b * 1 := Nat.mul_le_mul_left _ hpart
    omega
  have h2 : b * (b - 1 + b) + b = b * (b * 2) := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

/-- **The cost of a public index**: eight operations on numbers below `2^Z`, `Z ≥ 2 bexp + 2`. -/
lemma leafPubC_cost_le {bexp k Z : ℕ} (hk : k < 2 ^ bexp * (2 ^ bexp * 2))
    (hZ : 2 * bexp + 2 ≤ Z) : (leafPubC (2 ^ bexp) k).cost ≤ 8 * cB Z := by
  have hb : 0 < 2 ^ bexp := by positivity
  have hM : 2 ^ bexp * (2 ^ bexp * 2) < 2 ^ Z := by
    have e : 2 ^ bexp * (2 ^ bexp * 2) * 2 = 2 ^ (2 * bexp + 2) := by
      rw [show 2 * bexp + 2 = bexp + bexp + 1 + 1 by ring, pow_succ, pow_succ, pow_add]
      ring
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hZ
    omega
  generalize 2 ^ bexp = b at hb hM hk ⊢
  have hbb : b * 2 ≤ b * (b * 2) := Nat.le_mul_of_pos_left _ hb
  have hkZ : k < 2 ^ Z := lt_trans hk hM
  have hbZ : b < 2 ^ Z := by omega
  have hpart : k % 2 ≤ 1 := by omega
  have hk2 : k / 2 ≤ k := Nat.div_le_self _ _
  have hcol : k / 2 % b < b := Nat.mod_lt _ hb
  have hrow : k / 2 / b ≤ k / 2 := Nat.div_le_self _ _
  have ht1 : b * (k % 2) ≤ b := by nlinarith
  have ht2 : k / 2 % b + b * (k % 2) < b * 2 := by omega
  have ht3 : b * (k / 2 % b + b * (k % 2)) < b * (b * 2) := Nat.mul_lt_mul_of_pos_left ht2 hb
  have h2 : (2 : ℕ) < 2 ^ Z := by
    have : 2 ^ 1 < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    simpa using this
  have c1 : cN k 2 ≤ cB Z := cN_le_cB hkZ h2
  have c2 : cN (k / 2) b ≤ cB Z := cN_le_cB (by omega) hbZ
  have c3 : cN b (k % 2) ≤ cB Z := cN_le_cB hbZ (by omega)
  have c4 : cN (k / 2 % b) (b * (k % 2)) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c5 : cN b (k / 2 % b + b * (k % 2)) ≤ cB Z := cN_le_cB hbZ (by omega)
  have c6 : cN (k / 2 / b) (b * (k / 2 % b + b * (k % 2))) ≤ cB Z :=
    cN_le_cB (by omega) (lt_trans ht3 hM)
  simp only [leafPubC, cost_bind, Gen.modC_cost, Gen.divC_cost, Gen.mulC_cost, addN_cost,
    Gen.modC_val, Gen.divC_val, Gen.mulC_val, addN_val]
  omega

lemma length_pbits {K : ℕ} (s : Bits (Fin K)) : (Micro.pbits K s).length = K := by
  simp [Micro.pbits]

/-- **The decoded coefficients of every string are below `2^{K + 7}`.** -/
theorem abs_leafDecC_lt (bexp K : ℕ) (s : Bits (Fin K)) (k : Fin (Rk.card (LQb bexp))) :
    |(leafDecC bexp K s).val k| < 2 ^ (K + 7) := by
  simp only [leafDecC, val_bind, leafBitsC_val, Gen.pow2C_val, Gen.mulC_val, addN_val,
    tabC_val, leafGetC_val]
  set vs := (blocksDecC (2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp)
    (Micro.pbits K s)).val.1 with hvs
  set p := (leafPubC (2 ^ bexp) k).val
  have hall := abs_blocksDecC_lt (2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp) (Micro.pbits K s)
  rw [length_pbits] at hall
  by_cases hp : p < vs.length
  · rw [List.getD_eq_getElem _ _ hp]
    exact hall _ (List.getElem_mem hp)
  · rw [List.getD_eq_default _ _ (by omega)]
    simp only [abs_zero]
    positivity

/-- The width of the operands of the leaf decoder: `size K + 2 bexp + 10` bits. -/
def leafZ (bexp K : ℕ) : ℕ := Nat.size K + 2 * bexp + 10

/-- For a string of `K` bits and `b = 2^bexp` the leaf decoder costs at most
`30 (K + 2b² + bexp + 1) cB(Z)`, where `Z = size K + 2 bexp + 10`.
The count of bounded arithmetic operations is linear in the displayed sum.
The bit bound retains the variable factor `cB(Z) = 4 (2Z + 1)²`. -/
theorem leafDecC_cost_le (bexp K : ℕ) (s : Bits (Fin K)) :
    (leafDecC bexp K s).cost ≤ 30 * (K + 2 ^ k2 bexp + bexp + 1) * cB (leafZ bexp K) := by
  have hcost : (leafDecC bexp K s).cost = K + (Gen.pow2C bexp).cost +
      cN (2 ^ bexp) (2 ^ bexp) + cN (2 ^ bexp * 2 ^ bexp) (2 ^ bexp * 2 ^ bexp) +
      (blocksDecC (2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp) (Micro.pbits K s)).cost +
      (tabC (Rk.card (LQb bexp)) fun k => leafPubC (2 ^ bexp) k >>= fun p =>
        leafGetC (blocksDecC (2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp)
          (Micro.pbits K s)).val.1 p).cost := by
    simp only [leafDecC, cost_bind, leafBitsC_cost, leafBitsC_val, Gen.pow2C_val, Gen.mulC_cost,
      Gen.mulC_val, addN_cost, addN_val]
    ring_nf
  have hc1 := one_le_cB (leafZ bexp K)
  have hcard : Rk.card (LQb bexp) = 2 ^ bexp * (2 ^ bexp * 2) := rfl
  have hN : 2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp = 2 ^ k2 bexp := (two_pow_k2 bexp).symm
  have hNc : 2 ^ bexp * (2 ^ bexp * 2) = 2 ^ k2 bexp := by rw [← hN]; ring
  -- sizes
  have hZK : 128 * (K + 2) ≤ 2 ^ leafZ bexp K := by
    have h1 : K < 2 ^ Nat.size K := Nat.lt_size_self K
    have h2 : 2 ^ leafZ bexp K = 2 ^ Nat.size K * 2 ^ (2 * bexp + 10) := by
      rw [← pow_add, leafZ, add_assoc]
    have h3 : 2 ^ 10 ≤ 2 ^ (2 * bexp + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h2]
    norm_num at h3
    nlinarith
  have hbZ : 2 ^ bexp < 2 ^ leafZ bexp K :=
    Nat.pow_lt_pow_right (by norm_num) (by unfold leafZ; omega)
  have hNZ : 2 ^ k2 bexp < 2 ^ leafZ bexp K :=
    Nat.pow_lt_pow_right (by norm_num) (by unfold leafZ; simp only [k2]; omega)
  have hbbZ : 2 ^ bexp * 2 ^ bexp < 2 ^ leafZ bexp K := by omega
  -- the parts
  have c1 := Gen.pow2C_cost_le bexp
  have c1' : bexp * cB (bexp + 1) ≤ bexp * cB (leafZ bexp K) :=
    Nat.mul_le_mul_left _ (cB_mono (by unfold leafZ; omega))
  have c2 : cN (2 ^ bexp) (2 ^ bexp) ≤ cB (leafZ bexp K) := cN_le_cB hbZ hbZ
  have c3 : cN (2 ^ bexp * 2 ^ bexp) (2 ^ bexp * 2 ^ bexp) ≤ cB (leafZ bexp K) :=
    cN_le_cB hbbZ hbbZ
  have hL : (Micro.pbits K s).length = K := length_pbits s
  have c4 := blocksDecC_cost_le (Z := leafZ bexp K) (by unfold leafZ; omega)
    (2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp) (Micro.pbits K s) (by rw [hL]; exact hZK)
  rw [hL] at c4
  have hlenvs : (blocksDecC (2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp)
      (Micro.pbits K s)).val.1.length = 2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp :=
    length_blocksDecC _ _
  have c5 : (tabC (Rk.card (LQb bexp)) fun k => leafPubC (2 ^ bexp) k >>= fun p =>
      leafGetC (blocksDecC (2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp)
        (Micro.pbits K s)).val.1 p).cost ≤
      Rk.card (LQb bexp) * (9 * cB (leafZ bexp K) + 1) := by
    refine tabC_cost_le _ fun k => ?_
    have hk : (k : ℕ) < 2 ^ bexp * (2 ^ bexp * 2) := by rw [← hcard]; exact k.isLt
    have hp1 := leafPubC_cost_le (Z := leafZ bexp K) hk (by unfold leafZ; omega)
    have hp2 := leafPubC_lt (Nat.two_pow_pos bexp) hk
    have hg : cN (leafPubC (2 ^ bexp) k).val (2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp) ≤
        cB (leafZ bexp K) := cN_le_cB (by omega) (by omega)
    simp only [cost_bind, leafGetC_cost, hlenvs]
    omega
  rw [hcost]
  generalize cB (leafZ bexp K) = c at *
  have t1 : K ≤ K * c := Nat.le_mul_of_pos_right _ hc1
  have t2 : (2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp) * (18 * c + 1) ≤
      19 * (2 ^ k2 bexp * c) := by
    rw [hN]; nlinarith
  have t3 : Rk.card (LQb bexp) * (9 * c + 1) ≤ 10 * (2 ^ k2 bexp * c) := by
    rw [hcard, hNc]; nlinarith
  have t4 : c * K = K * c := Nat.mul_comm _ _
  have e : 30 * (K + 2 ^ k2 bexp + bexp + 1) * c =
      30 * (K * c) + 30 * (2 ^ k2 bexp * c) + 30 * (bexp * c) + 30 * c := by ring
  rw [e]
  omega

end X

end Algo

end Graded
