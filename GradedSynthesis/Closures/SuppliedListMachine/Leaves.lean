import GradedSynthesis.Algo.DecodeX
import GradedSynthesis.Closures.BitMachine.Compiler.EmitKit

/-!
# Reading the rounded coefficients of a leaf

A leaf of a program is a string of bits. It contains one block for every rounded coefficient: the
sign, the seven lowest bits of the absolute value, the remaining part of the absolute value in
unary, and a zero. We read the string from left to right with a small state and write every
coefficient to a list, then arrange the list as the matrix of the leaf.

* `leafStateAt`, `leafInts`: the state after some bits and the list of coefficients;
* `leafInts_getD`: on a valid leaf code this list gives the coefficients;
* `genLeafInts`, `genMatOfList`: the programs that calculate the list and the matrix.
-/

set_option synthInstance.maxSize 1024

namespace Graded.Paper.SuppliedListMachine

open CompileV3 BitWhile Algo.X Prog

/-- The state while we read a leaf: the position in the block, the sign and the absolute value read
so far, and the finished coefficients. -/
structure LeafState where
  /-- The position in the block. -/
  pos : ℕ
  /-- Whether the coefficient is negative. -/
  neg : Bool
  /-- The absolute value read so far. -/
  val : ℕ
  /-- The finished coefficients. -/
  out : List ℤ

/-- Reading one bit. -/
def leafStep (S : LeafState) (b : Bool) : LeafState :=
  if S.pos = 0 then ⟨1, b, 0, S.out⟩
  else if S.pos ≤ 7 then ⟨S.pos + 1, S.neg, S.val + (if b then 2 ^ (S.pos - 1) else 0), S.out⟩
  else if b then ⟨S.pos, S.neg, S.val + 128, S.out⟩
  else ⟨0, S.neg, S.val, S.out ++ [if S.neg then -(S.val : ℤ) else S.val]⟩

/-- The state after `i` bits. -/
def leafStateAt {K : ℕ} (s : Bits (Fin K)) : ℕ → LeafState
  | 0 => ⟨0, false, 0, []⟩
  | i + 1 => leafStep (leafStateAt s i) (if h : i < K then s ⟨i, h⟩ else false)

/-- **The coefficients read from a leaf.** -/
def leafInts {K : ℕ} (s : Bits (Fin K)) : List ℤ := (leafStateAt s K).out

private lemma leafStateAt_eq_foldl {K : ℕ} (s : Bits (Fin K)) (i : ℕ) :
    leafStateAt s i = ((List.range i).map fun j => if h : j < K then s ⟨j, h⟩ else false).foldl
      leafStep ⟨0, false, 0, []⟩ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.range_succ, List.map_append, List.foldl_append, ← ih]; rfl

private lemma foldl_low (f : ℕ → Bool) (s : Bool) (o : List ℤ) : ∀ k ≤ 7,
    ((List.range k).map f).foldl leafStep ⟨1, s, 0, o⟩ =
      ⟨k + 1, s, ∑ i ∈ Finset.range k, (if f i then 1 else 0) * 2 ^ i, o⟩
  | 0, _ => rfl
  | k + 1, hk => by
    rw [List.range_succ, List.map_append, List.foldl_append, foldl_low f s o k (by omega),
      Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, leafStep]
    rw [if_neg (by omega), if_pos (by omega)]
    cases f k <;> simp

private lemma foldl_ones (s : Bool) (o : List ℤ) : ∀ (r v : ℕ),
    (List.replicate r true).foldl leafStep ⟨8, s, v, o⟩ = ⟨8, s, v + 128 * r, o⟩
  | 0, _ => rfl
  | r + 1, v => by
    rw [List.replicate_succ, List.foldl_cons]
    refine (foldl_ones s o r (v + 128)).trans ?_
    simp only [LeafState.mk.injEq, true_and, and_true]
    ring

/-- Reading the block of a coefficient gives this coefficient. -/
private lemma foldl_blk (z : ℤ) (a : Bool) (b : ℕ) (o : List ℤ) :
    (Micro.blk 7 (decide (z < 0)) (z.natAbs % 2 ^ 7) (z.natAbs / 2 ^ 7)).foldl leafStep
      ⟨0, a, b, o⟩ = ⟨0, decide (z < 0), z.natAbs, o ++ [z]⟩ := by
  have hsum := sum_testBit 0 (z.natAbs % 2 ^ 7) 7
  simp only [zero_add, pow_zero, Nat.div_one, Nat.mod_mod] at hsum
  have hm := Nat.mod_add_div z.natAbs (2 ^ 7)
  unfold Micro.blk
  rw [List.foldl_cons, List.foldl_append, List.foldl_append]
  have h0 : leafStep ⟨0, a, b, o⟩ (decide (z < 0)) = ⟨1, decide (z < 0), 0, o⟩ := rfl
  rw [h0, foldl_low _ _ _ 7 le_rfl, hsum, foldl_ones, show 128 = 2 ^ 7 from rfl, hm]
  have hz : (if decide (z < 0) = true then -(z.natAbs : ℤ) else z.natAbs) = z := by
    split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
  show LeafState.mk 0 _ _ (o ++ [if decide (z < 0) = true then -(z.natAbs : ℤ) else z.natAbs]) = _
  rw [hz]

private lemma foldl_blocks (bexp : ℕ) (nq : LQb bexp → ℤ) : ∀ m : ℕ, ∃ a b,
    (Micro.blocks 7 (sgnL nq) (fun p => mag nq p % 2 ^ 7) (fun p => mag nq p / 2 ^ 7) m).foldl
      leafStep ⟨0, false, 0, []⟩ = ⟨0, a, b, (List.range m).map fun p => nq (coordOf bexp p)⟩
  | 0 => ⟨_, _, rfl⟩
  | m + 1 => by
    obtain ⟨a, b, h⟩ := foldl_blocks bexp nq m
    refine ⟨decide (nq (coordOf bexp m) < 0), (nq (coordOf bexp m)).natAbs, ?_⟩
    unfold Micro.blocks at h ⊢
    rw [List.range_succ, List.flatMap_append, List.foldl_append, h, List.flatMap_singleton,
      List.map_append]
    exact foldl_blk (nq (coordOf bexp m)) a b _

private lemma out_prefix (S : LeafState) (b : Bool) : S.out <+: (leafStep S b).out := by
  unfold leafStep
  split_ifs <;> simp

private lemma out_prefix_foldl : ∀ (l : List Bool) (S : LeafState),
    S.out <+: (l.foldl leafStep S).out
  | [], _ => List.prefix_rfl
  | b :: l, S => (out_prefix S b).trans (out_prefix_foldl l _)

/-- **On a valid leaf code we read the rounded coefficients.** -/
theorem leafInts_getD {bexp K G : ℕ} {s : Bits (Fin K)} (hs : LeafCode bexp K G s) {p : ℕ}
    (hp : p < 2 ^ k2 bexp) : (leafInts s).getD p 0 = leafCoef bexp K s (coordOf bexp p) := by
  have h1 : leafStateAt s K = (Micro.pbits K s).foldl leafStep ⟨0, false, 0, []⟩ :=
    leafStateAt_eq_foldl s K
  obtain ⟨a, b, h2⟩ := foldl_blocks bexp (leafCoef bexp K s) (2 ^ k2 bexp)
  have h3 : (List.range (2 ^ k2 bexp)).map (fun p => leafCoef bexp K s (coordOf bexp p)) <+:
      leafInts s := by
    conv_rhs => rw [leafInts, h1, ← hs.enc, Micro.pbits_encLB 7 bexp K _ hs.len, List.foldl_append]
    rw [Micro.encListB, h2]
    exact out_prefix_foldl _ (LeafState.mk 0 a b _)
  have h4 : p < ((List.range (2 ^ k2 bexp)).map
      fun p => leafCoef bexp K s (coordOf bexp p)).length := by simpa using hp
  obtain ⟨t, ht⟩ := h3
  rw [← ht, List.getD_append _ _ _ _ h4, List.getD_eq_getElem _ _ h4, List.getElem_map,
    List.getElem_range]

/-! ### The program that reads a leaf -/

private lemma leafStateAt_bound {K : ℕ} (s : Bits (Fin K)) : ∀ i : ℕ,
    (leafStateAt s i).pos ≤ 8 ∧ (leafStateAt s i).val ≤ 128 * i ∧
      (leafStateAt s i).out.length ≤ i ∧ ∀ z ∈ (leafStateAt s i).out, z.natAbs ≤ 128 * i
  | 0 => by simp [leafStateAt]
  | i + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := leafStateAt_bound s i
    rw [leafStateAt]
    generalize (if h : i < K then s ⟨i, h⟩ else false) = b
    generalize leafStateAt s i = S at h1 h2 h3 h4
    have h4' : ∀ z ∈ S.out, z.natAbs ≤ 128 * (i + 1) := fun z hz => (h4 z hz).trans (by omega)
    unfold leafStep
    split_ifs with c1 c2 c3 c4
    · exact ⟨by simp, by simp, by simpa using by omega, h4'⟩
    · have h5 : 2 ^ (S.pos - 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, h4'⟩
    · exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, h4'⟩
    · exact ⟨h1, by dsimp only; omega, by dsimp only; omega, h4'⟩
    · refine ⟨by simp, by dsimp only; omega, by simpa using h3, fun z hz => ?_⟩
      rcases List.mem_append.1 hz with hz | hz
      · exact h4' z hz
      · rw [List.mem_singleton.1 hz]
        omega
    · refine ⟨by simp, by dsimp only; omega, by simpa using h3, fun z hz => ?_⟩
      rcases List.mem_append.1 hz with hz | hz
      · exact h4' z hz
      · rw [List.mem_singleton.1 hz]
        omega

/-- The encoding of the state. -/
def leafStateV (S : LeafState) : Val :=
  .arr [valOfNat S.pos, valOfBool S.neg, valOfNat S.val, .arr (S.out.map valOfInt)]

private lemma bitLen_leafStateV {K : ℕ} (s : Bits (Fin K)) (i : ℕ) :
    (leafStateV (leafStateAt s i)).bitLen ≤ 200 * (i + 1) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := leafStateAt_bound s i
  generalize leafStateAt s i = S at h1 h2 h3 h4
  have h5 : (Val.arr (S.out.map valOfInt)).bitLen ≤ 1 + i * (128 * i + 3) := by
    rw [Val.bitLen_arr]
    have h6 : ∀ v ∈ (S.out.map valOfInt).map (fun x => 1 + x.bitLen), v ≤ 128 * i + 3 := by
      intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hv
      have := h4 z hz
      have := nat_size_le_self z.natAbs
      simp only [valOfInt, Val.bitLen_int]
      omega
    have h7 := List.sum_le_card_nsmul _ _ h6
    simp only [List.length_map, smul_eq_mul] at h7
    exact Nat.add_le_add_left (h7.trans (Nat.mul_le_mul_right _ h3)) 1
  have h6 := nat_size_le_self S.pos
  have h7 := nat_size_le_self S.val
  have h8 : (valOfBool S.neg).bitLen ≤ 3 := by cases S.neg <;> decide
  have h9 : (leafStateV S).bitLen = 1 + (1 + (S.pos.size + 2)) + (1 + (valOfBool S.neg).bitLen) +
      (1 + (S.val.size + 2)) + (1 + (Val.arr (S.out.map valOfInt)).bitLen) := by
    simp [leafStateV, bitLen_valOfNat, Val.bitLen_arr]
    ring
  rw [h9]
  nlinarith

/-- The negative of a natural number. -/
def genNeg {Γ : GenCtx} {a : Γ.X → ℕ} (ga : Gen Γ (fun x => valOfNat (a x))) :
    Gen Γ (fun x => valOfInt (-(a x : ℤ))) :=
  Gen.unaryOp (fun e => .sub (.const 0) e) _ (fun x => 4 + 2 * (valOfNat (a x)).bitLen) ga
    (fun x env h => by simp [evalExpr, h, valOfNat, valOfInt])
    (fun x env h => by simp [evalExpr, h, valOfNat]; omega)
    (Small.add (Small.const 4) (Small.of_le_mul 2 ga.small fun _ => le_rfl))

/-- **We calculate the coefficients of a leaf** from its bits. -/
def genLeafInts {Γ : GenCtx} {K : Γ.X → ℕ} {s : ∀ x, Bits (Fin (K x))}
    (gs : Gen Γ fun x => valOfBits (s x)) :
    Gen Γ fun x => .arr ((leafInts (s x)).map valOfInt) :=
  have hK : Small Γ K := Small.mono (Small.length_of_arr gs.small) fun x => by simp
  have hs : ∃ k, ∀ x i, i ≤ K x → (leafStateV (leafStateAt (s x) i)).bitLen ≤
      polyBd k (Γ.size x) := by
    obtain ⟨k, hk⟩ := Small.mul (Small.const 200)
      (Small.pow_const (Small.add hK (Small.const 1)) 2)
    exact ⟨k, fun x i hi => (bitLen_leafStateV _ i).trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)).trans (hk x))⟩
  let part {f : Gen.ScanArg Γ K → Val} (j : ℕ)
      (h : ∀ z, [valOfNat (leafStateAt (s z.x) z.i).pos, valOfBool (leafStateAt (s z.x) z.i).neg,
        valOfNat (leafStateAt (s z.x) z.i).val,
        .arr ((leafStateAt (s z.x) z.i).out.map valOfInt)].getD j (.int 0) = f z) :
      Gen (Gen.scanStepCtx Γ K (fun x i => leafStateV (leafStateAt (s x) i)) hK hs) f :=
    .congr (.getArrD .scanState (.constNat j)) h
  let gPos := part (f := fun z => valOfNat (leafStateAt (s z.x) z.i).pos) 0 fun _ => rfl
  let gNeg := part (f := fun z => valOfBool (leafStateAt (s z.x) z.i).neg) 1 fun _ => rfl
  let gVal := part (f := fun z => valOfNat (leafStateAt (s z.x) z.i).val) 2 fun _ => rfl
  let gOut := part (f := fun z => .arr ((leafStateAt (s z.x) z.i).out.map valOfInt)) 3
    fun _ => rfl
  let gBit := Gen.getFinVec (Γ := Gen.scanStepCtx Γ K _ hK hs) (enc := fun _ => valOfBool)
    (f := fun z => s z.x) (Gen.liftScan (hn := hK) (hs := hs) gs) .scanIdx (fun z => z.hi)
  let gAdd : Gen (Gen.scanStepCtx Γ K (fun x i => leafStateV (leafStateAt (s x) i)) hK hs)
      (fun z : Gen.ScanArg Γ K => valOfNat
        (if s z.x ⟨z.i, z.hi⟩ then 2 ^ ((leafStateAt (s z.x) z.i).pos - 1) else 0)) :=
    .congr (.ite gBit (.shiftLNat (.constNat 1) (.subNat gPos (.constNat 1))
      (Small.mono (Small.const 8) fun z => by
        have := (leafStateAt_bound (s z.x) z.i).1; omega)) (.constNat 0))
      fun z => by split_ifs <;> simp
  let state := Gen.scan K (fun x i => leafStateV (leafStateAt (s x) i))
    (.congr (.lenArr gs) fun x => by simp) hK (.const (leafStateV ⟨0, false, 0, []⟩)) hs
    (.congr (.ite (.eqVal gPos (.constNat 0))
        (.arr4 (.constNat 1) gBit (.constNat 0) gOut)
        (.ite (.leNat gPos (.constNat 7))
          (.arr4 (.addNat gPos (.constNat 1)) gNeg
            (.addNat gVal gAdd) gOut)
          (.ite gBit (.arr4 gPos gNeg (.addNat gVal (.constNat 128)) gOut)
            (.arr4 (.constNat 0) gNeg gVal (.pushArr gOut (.ite gNeg (genNeg gVal) gVal))))))
      fun z => by
        rw [leafStateAt, dif_pos z.hi]
        simp only [leafStep, decide_eq_true_eq, valOfNat_inj.eq_iff]
        split_ifs <;> simp_all [leafStateV, valOfNat, valOfInt])
  .congr (.getArrD state (.constNat 3)) fun _ => rfl

/-! ### The matrix of a leaf -/

/-- **The matrix of a leaf** with side `b` and exponent `e`, from its list of coefficients: first
all real parts, then all imaginary parts, column by column. -/
def matOfList (b e : ℕ) (L : List ℤ) : DyadicMat b := fun i j =>
  ⟨L.getD (i.val + j.val * b) 0, L.getD (b * b + (i.val + j.val * b)) 0, e⟩

/-- An array of encodings, with the encodings as its entries. -/
lemma valOfFinVec_eq_id {α : Type*} {n : ℕ} (enc : α → Val) (f : Fin n → α) :
    valOfFinVec _root_.id (fun i => enc (f i)) = valOfFinVec enc f := by
  simp only [valOfFinVec, valOfList, List.map_ofFn]
  rfl

/-- We calculate the matrix of a leaf. -/
def genMatOfList {Γ : GenCtx} {b e : Γ.X → ℕ} {L : Γ.X → List ℤ} (hb : Small Γ b)
    (gb : Gen Γ fun x => valOfNat (b x)) (ge : Gen Γ fun x => valOfNat (e x))
    (gL : Gen Γ fun x => .arr ((L x).map valOfInt)) :
    Gen Γ fun x => valOfDyadicMat (matOfList (b x) (e x) (L x)) :=
  .congr (.tabulate b (fun x i => valOfFinVec valOfDyadicC (matOfList (b x) (e x) (L x) i)) gb hb
    (.congr (.tabulate (Γ := Gen.finArgCtx Γ b hb) (fun z => b z.x)
      (fun z j => valOfDyadicC (matOfList (b z.x) (e z.x) (L z.x) ⟨z.i, z.hi⟩ j))
      (.liftFin gb) (by obtain ⟨k, hk⟩ := hb; exact ⟨k, fun z => hk z.x⟩)
      (.triple
        (.congr (.getArrD (.liftFin (.liftFin gL))
          (.addNat (.liftFin .finIdx) (.mulNat .finIdx (.liftFin (.liftFin gb)))))
          fun z => List.getD_map _ _ valOfInt)
        (.congr (.getArrD (.liftFin (.liftFin gL))
          (.addNat (.mulNat (.liftFin (.liftFin gb)) (.liftFin (.liftFin gb)))
            (.addNat (.liftFin .finIdx) (.mulNat .finIdx (.liftFin (.liftFin gb))))))
          fun z => List.getD_map _ _ valOfInt)
        (.liftFin (.liftFin ge))))
      fun z => valOfFinVec_eq_id _ _))
    fun x => valOfFinVec_eq_id (fun i => valOfFinVec valOfDyadicC (matOfList (b x) (e x) (L x) i)) _

end Graded.Paper.SuppliedListMachine
