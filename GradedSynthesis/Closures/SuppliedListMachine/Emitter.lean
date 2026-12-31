import GradedSynthesis.Closures.HighPrecisionMachine.Tail
import GradedSynthesis.Closures.SuppliedListMachine.Circuit
import GradedSynthesis.Closures.SuppliedListMachine.CleanBlocks

/-!
# Writing the selection circuit for a given list of programs

The input is a list of `m` programs of Proposition 3.1 and a table with the mode of each program
for each setting of `k` control qubits (`Supplied`). One deterministic program writes the exact
clean blocks of all programs (`genBlocks`) and the description of the selection circuit
(`genSelDesc`). Its cost is polynomial in `2 ^ q + m + 2 ^ k`.
-/

set_option synthInstance.maxSize 1024

namespace Graded.Paper.SuppliedListMachine

open Precision Precision.Bin CompileV3 BitWhile HighPrecisionMachine Algo.X

/-! ### The numbers of the wires of the lookup -/

section Numbers

variable {q L k t : ℕ}

/-- The number of the first wire of the control register. -/
noncomputable def ctlNum (q L t : ℕ) : ℕ := 2 + L + q + Round.concWork q + t

lemma wireNum_keyB (i : Fin (rL L + k)) : wireNum q L k t (keyB i) =
    if i.1 < rL L then 2 + i.1 else ctlNum q L t + (i.1 - rL L) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [keyB, rowB, labB, wireNum]
  · simp [keyB, setB, wireNum, ctlNum]

lemma bitsIdx_split {r : ℕ} (a : Bits (Fin (r + k))) :
    bitsIdx (fun i => a (Fin.castAdd k i)) * 2 ^ k + bitsIdx (fun j => a (Fin.natAdd r j)) =
      bitsIdx a := by
  have h := bitsEquivFin_append r k ((Prop21.bitsEquivFin r).symm fun i => a (Fin.castAdd k i))
    ((Prop21.bitsEquivFin k).symm fun j => a (Fin.natAdd r j))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Fin.append_castAdd_natAdd] at h
  have h1 := congrArg bitsIdx h
  rw [bitsIdx_bitsEquivFin] at h1
  exact h1

lemma bitsIdx_eIn {n : ℕ} (i : Fin (2 ^ n * 2 ^ 0)) : bitsIdx (Prop21.eIn n 0 i).1 = i.1 := by
  rw [eIn_eq_div_mod, bitsIdx_bitsEquivFin]
  exact Nat.div_one _

lemma wireNum_keyW (a : Bits (Fin (rL L + k))) : wireNum q L k t (keyW a) =
    ctlNum q L t + k + (2 ^ rL L + 2 ^ cL L + 2 ^ k + bitsIdx a) := by
  rw [← bitsIdx_split a]
  rfl

lemma wireNum_wrdW (i : Fin (2 ^ cL L * 2)) : wireNum q L k t (wrdW (Prop21.eOut (cL L) 2 i)) =
    ctlNum q L t + k + (2 ^ rL L + 2 ^ cL L + 2 ^ k + 2 ^ rL L * 2 ^ k + i.1) := by
  have h := Nat.div_add_mod' i.1 2
  rw [eOut_eq_div_mod _ _ (by norm_num)]
  simp only [wrdW, tmpW, wireNum, lookupNum, bitsIdx_bitsEquivFin, ctlNum, h]

/-- The value of a label in the order of the lookup tables. -/
lemma bitsVal_bitsEquivFin (i : Fin (2 ^ L)) :
    bitsVal (Prop21.bitsEquivFin L i) = revBitsStep i.1 L := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < L
  · rw [Block.testBit_bitsVal (Prop21.bitsEquivFin L i) ⟨b, hb⟩, bitsEquivFin_apply,
      revBitsStep_testBit i.1 L b hb]
  · have hp : 2 ^ L ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow ((bitsVal_lt _).trans_le hp),
      Nat.testBit_lt_two_pow ((revBitsStep_lt i.1 L).trans_le hp)]

/-- The label with row `i` and column `j`. -/
lemma joinRC_bitsEquivFin (i : Fin (2 ^ rL L)) (j : Fin (2 ^ cL L))
    (h : i.1 * 2 ^ cL L + j.1 < 2 ^ L) :
    joinRC (Prop21.bitsEquivFin _ i) (Prop21.bitsEquivFin _ j) =
      Prop21.bitsEquivFin L ⟨i.1 * 2 ^ cL L + j.1, h⟩ := by
  have h1 := bitsEquivFin_append (rL L) (cL L) i j
  funext l
  have h2 := congrFun h1 (Fin.cast (rL_add_cL L).symm l)
  rw [bitsEquivFin_apply] at h2 ⊢
  simp only [Fin.val_cast, rL_add_cL] at h2 ⊢
  rw [h2, joinRC]
  split_ifs with hl
  · exact (Fin.append_left _ _ (⟨l, hl⟩ : Fin (rL L))).symm
  · have hc : (l : ℕ) - rL L < cL L := by have := rL_add_cL L; have := l.2; omega
    rw [show Fin.cast (rL_add_cL L).symm l = Fin.natAdd (rL L) (⟨l - rL L, hc⟩ : Fin (cL L)) from
      Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd]; omega), Fin.append_right]

end Numbers

/-! ### The input -/

/-- **A list of programs with a table of modes**: the input of Proposition 8.2(ii). -/
structure Supplied where
  /-- There are `q` data qubits. -/
  q : ℕ
  hq : 4095 ≤ q
  /-- There are `m` programs. -/
  m : ℕ
  hm : 0 < m
  /-- There are `k` control qubits. -/
  k : ℕ
  /-- The programs. -/
  xs : Fin m → Program q
  /-- The leaves of each program are leaves of the family. -/
  valid : ∀ j, WFDesc _ (xs j)
  /-- The mode of each program for each setting of the control register. -/
  μ : Fin m → Bits (Fin k) → Bits (Fin 2)

namespace Supplied

/-- The encoding of the programs. -/
noncomputable abbrev xsV (x : Supplied) : Val := valOfFinVec (valOfFDesc (Depth.kk x.q + 1)) x.xs

/-- The modes of one program, in the order of the settings of the control register. -/
def rowV {k : ℕ} (μ : Bits (Fin k) → Bits (Fin 2)) : Val :=
  valOfFinVec valOfBits fun s : Fin (2 ^ k) => μ (Prop21.bitsEquivFin k s)

/-- The encoding of the table of modes. -/
abbrev modesV (x : Supplied) : Val := valOfFinVec rowV x.μ

/-- **The input of the program**: the numbers `q`, `m` and `k`, the list of programs and the table
of modes. -/
noncomputable def input (x : Supplied) : Val :=
  .arr [valOfNat x.q, valOfNat x.m, valOfNat x.k, x.xsV, x.modesV]

/-- The quantity in which the bounds are polynomial. -/
def size (x : Supplied) : ℕ := 2 ^ x.q + x.m + 2 ^ x.k

lemma two_le_size (x : Supplied) : 2 ≤ x.size := by
  have := Nat.two_pow_pos x.q
  have := Nat.two_pow_pos x.k
  have := x.hm
  unfold size
  omega

lemma le_size (x : Supplied) : 2 ^ x.q ≤ x.size ∧ x.m ≤ x.size ∧ 2 ^ x.k ≤ x.size := by
  have := Nat.two_pow_pos x.q
  have := Nat.two_pow_pos x.k
  unfold size
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The same data with an empty input, for bounds on the length of the input. -/
def sizeCtx : GenCtx where
  X := Supplied
  size := size
  input _ := .int 0
  ge := two_le_size
  small := ⟨1, fun x => by simp [polyBd, Val.bitLen_int]⟩

/-- The length of the input is polynomial. -/
lemma small_input : Small sizeCtx fun x => x.input.bitLen := by
  have hS : Small sizeCtx size := Small.size
  have h2q : Small sizeCtx fun x => 2 ^ x.q := hS.mono fun x => x.le_size.1
  have hm : Small sizeCtx fun x => x.m := hS.mono fun x => x.le_size.2.1
  have h2k : Small sizeCtx fun x => 2 ^ x.k := hS.mono fun x => x.le_size.2.2
  have hxs : Small sizeCtx fun x => x.xsV.bitLen :=
    Small.mono (Small.add (Small.const 1) (Small.mul hm (Small.add (Small.const 1)
      (Small.mul (Small.add (Small.const 90) (Small.mul (Small.const 5)
        (h2q.mono fun _ => Nat.lt_two_pow_self.le))) (Small.pow_const h2q 2)))))
      fun x => bitLen_valOfFinVec_le fun i => bitLen_valOfFDesc_root_le x.hq (x.xs i)
  have hmo : Small sizeCtx fun x => x.modesV.bitLen := by
    refine Small.mono (Small.add (Small.const 1) (Small.mul hm (Small.add (Small.const 1)
      (Small.add (Small.const 1) (Small.mul h2k (Small.const (1 + (1 + 2 * (1 + 3)))))))))
      fun x => bitLen_valOfFinVec_le fun i => bitLen_valOfFinVec_le fun s =>
        bitLen_valOfFinVec_le fun b => ?_
    cases x.μ i (Prop21.bitsEquivFin x.k s) b <;> decide
  refine Small.mono (Small.add (Small.add (Small.add (Small.add (Small.add h2q hm) h2k) hxs) hmo)
    (Small.const 20)) fun x => ?_
  have h1 := nat_size_le_self x.q
  have h2 := nat_size_le_self x.m
  have h3 := nat_size_le_self x.k
  have h4 : x.q < 2 ^ x.q := Nat.lt_two_pow_self
  have h5 : x.k < 2 ^ x.k := Nat.lt_two_pow_self
  simp only [input, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    bitLen_valOfNat]
  omega

/-- The context of our program: we measure its input by `2 ^ q + m + 2 ^ k`. -/
noncomputable def ctx : GenCtx where
  X := Supplied
  size := size
  input := input
  ge := two_le_size
  small := small_input

end Supplied

open Supplied

noncomputable section

/-! ### Reading the input -/

private lemma small_2q : Small ctx fun x => 2 ^ x.q :=
  Small.size.mono fun x => x.le_size.1

private lemma small_m : Small ctx fun x => x.m :=
  Small.size.mono fun x => x.le_size.2.1

private lemma small_2k : Small ctx fun x => 2 ^ x.k :=
  Small.size.mono fun x => x.le_size.2.2

private lemma small_q' : Small ctx fun x => x.q := small_2q.mono fun _ => Nat.lt_two_pow_self.le

private lemma small_k' : Small ctx fun x => x.k := small_2k.mono fun _ => Nat.lt_two_pow_self.le

private lemma small_2L : Small ctx fun x => 2 ^ labels x.m :=
  Small.of_le_mul 2 small_m fun x => (two_pow_clog_lt x.hm).le

private lemma small_L : Small ctx fun x => labels x.m :=
  small_2L.mono fun _ => Nat.lt_two_pow_self.le

private lemma small_2r : Small ctx fun x => 2 ^ rL (labels x.m) :=
  small_2L.mono fun _ => Nat.pow_le_pow_right (by norm_num) (rL_le _)

private lemma small_2c : Small ctx fun x => 2 ^ cL (labels x.m) :=
  small_2L.mono fun _ => Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)

private lemma small_w : Small ctx fun x => Round.concWork x.q :=
  Small.of_le_mul 200 small_2q fun x => by
    have h : (Round.concWork x.q : ℝ) ≤ 200 * (2 : ℝ) ^ x.q := Round.concWork_le x.q
    exact_mod_cast h

private def gIn : Gen ctx fun x =>
    .arr [valOfNat x.q, valOfNat x.m, valOfNat x.k, x.xsV, x.modesV] :=
  Gen.congr Gen.id fun _ => rfl

private def gQ : Gen ctx fun x => valOfNat x.q :=
  Gen.congr (Gen.getArrD gIn (Gen.constNat 0)) fun _ => rfl

private def gM : Gen ctx fun x => valOfNat x.m :=
  Gen.congr (Gen.getArrD gIn (Gen.constNat 1)) fun _ => rfl

private def gK : Gen ctx fun x => valOfNat x.k :=
  Gen.congr (Gen.getArrD gIn (Gen.constNat 2)) fun _ => rfl

private def gXs : Gen ctx fun x => x.xsV :=
  Gen.congr (Gen.getArrD gIn (Gen.constNat 3)) fun _ => rfl

private def gModes : Gen ctx fun x => x.modesV :=
  Gen.congr (Gen.getArrD gIn (Gen.constNat 4)) fun _ => rfl

private def gL : Gen ctx fun x => valOfNat (labels x.m) := Gen.clog2 gM

private def gR : Gen ctx fun x => valOfNat (rL (labels x.m)) :=
  Gen.subNat gL (Gen.divNat gL (Gen.constNat 2))

private def gC : Gen ctx fun x => valOfNat (cL (labels x.m)) := Gen.divNat gL (Gen.constNat 2)

private def gTwo {f : Supplied → ℕ} (g : Gen ctx fun x => valOfNat (f x))
    (h : Small ctx fun x => 2 ^ f x) : Gen ctx fun x => valOfNat (2 ^ f x) :=
  Gen.natPow (Gen.constNat 2) g (h.mono fun _ => Nat.lt_two_pow_self.le)

private def gT (CS : CompiledSelect) : Gen ctx fun x => valOfNat (tmpB CS x.q (labels x.m)) :=
  Gen.mulNat (Gen.mulNat (Gen.constNat _) (gTwo gQ small_2q))
    (Gen.natPow (Gen.constNat 2) (Gen.divNat (Gen.addNat gL (Gen.constNat 1)) (Gen.constNat 2))
      ((Small.add small_L (Small.const 1)).mono fun _ => Nat.div_le_self _ _))

private def gCtl (CS : CompiledSelect) :
    Gen ctx fun x => valOfNat (ctlNum x.q (labels x.m) (tmpB CS x.q (labels x.m))) :=
  Gen.addNat (Gen.addNat (Gen.addNat (Gen.addNat (Gen.constNat 2) gL) gQ)
    (Gen.congr (genConcWorkC gQ (fun x => x.hq) small_q') fun x => by rw [concWorkC_eq])) (gT CS)

private def gPub : Gen ctx fun x => pubVal (mkPublicLevelData x.hq) :=
  Gen.precomp (Γ₁ := ctx) (Γ₂ := qCtx) (h := fun x => ⟨x.q, x.hq⟩)
    (f := fun y => pubVal (mkPublicLevelData y.2)) gQ small_2q genPublicLevelData

/-! ### The label of a table entry -/

/-- Write the value of a label. -/
def genRev {Γ : GenCtx} {i L : Γ.X → ℕ} (gi : Gen Γ fun x => valOfNat (i x))
    (gL : Gen Γ fun x => valOfNat (L x)) (hL : Small Γ L) :
    Gen Γ fun x => valOfNat (revBitsStep (i x) (L x)) :=
  have hs : ∃ k, ∀ x j, j ≤ L x → (valOfNat (revBitsStep (i x) j)).bitLen ≤
      polyBd k (Γ.size x) := by
    obtain ⟨k, hk⟩ := Small.add hL (Small.const 2)
    refine ⟨k, fun x j hj => le_trans ?_ (hk x)⟩
    have h : (revBitsStep (i x) j).size ≤ j := Nat.size_le.mpr (revBitsStep_lt _ _)
    rw [bitLen_valOfNat]
    change _ ≤ L x + 2
    omega
  Gen.scan L (fun x j => valOfNat (revBitsStep (i x) j)) gL hL (Gen.constNat 0) hs
    (Gen.congr (Gen.addNat (Gen.mulNat (Gen.constNat 2) Gen.scanState)
      (Gen.congr (Gen.testBitNat (Gen.liftScan gi) Gen.scanIdx)
        fun z => by cases (i z.x).testBit z.i <;> rfl)) fun _ => rfl)

/-- The position in the list for a label with value `v`: labels beyond the list have the first
program. -/
def clampIdx (m v : ℕ) : ℕ := if v < m then v else 0

lemma clampIdx_lt {m : ℕ} (hm : 0 < m) (v : ℕ) : clampIdx m v < m := by
  unfold clampIdx; split_ifs <;> assumption

/-- Write this position. -/
def genClamp {Γ : GenCtx} {m v : Γ.X → ℕ} (gm : Gen Γ fun x => valOfNat (m x))
    (gv : Gen Γ fun x => valOfNat (v x)) : Gen Γ fun x => valOfNat (clampIdx (m x) (v x)) :=
  Gen.congr (Gen.ite (Gen.ltNat gv gm) gv (Gen.constNat 0)) fun x => by
    unfold clampIdx; by_cases h : v x < m x <;> simp [h]

lemma padArr_eq {α : Type*} {m : ℕ} (hm : 0 < m) (xs : Fin m → α) (y : Bits (Fin (labels m))) :
    padArr hm xs y = xs ⟨clampIdx m (bitsVal y), clampIdx_lt hm _⟩ := by
  unfold padArr clampIdx
  split_ifs with h <;> rfl

section Table

variable {L k : ℕ}

/-- The value of the label for a row index and a column index of the lookup table. -/
def labVal (L k i o : ℕ) : ℕ := revBitsStep (i / 2 ^ k * 2 ^ cL L + o / 2) L

/-- The entries of the lookup table. -/
lemma keyTab_apply {m : ℕ} (hm : 0 < m) (μ : Fin m → Bits (Fin k) → Bits (Fin 2))
    (i : Fin (2 ^ (rL L + k) * 2 ^ 0)) (o : Fin (2 ^ cL L * 2)) :
    keyTab (modeTab μ) (Prop21.eIn (rL L + k) 0 i).1 (Prop21.eOut (cL L) 2 o).1
        (Prop21.eIn (rL L + k) 0 i).2 (Prop21.eOut (cL L) 2 o).2 =
      if decide (labVal L k i o < m) then
        μ ⟨clampIdx m (labVal L k i o), clampIdx_lt hm _⟩
          (Prop21.bitsEquivFin k ⟨i % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
          ⟨o % 2, Nat.mod_lt _ (by norm_num)⟩ else false := by
  have hi : i.1 < 2 ^ rL L * 2 ^ k := i.2.trans_eq (by rw [pow_zero, mul_one, pow_add])
  have hr : i.1 / 2 ^ k < 2 ^ rL L := Nat.div_lt_of_lt_mul (hi.trans_eq (Nat.mul_comm _ _))
  have hc : o.1 / 2 < 2 ^ cL L := Nat.div_lt_of_lt_mul (by have := o.2; omega)
  have hl : i.1 / 2 ^ k * 2 ^ cL L + o.1 / 2 < 2 ^ L := by
    calc i.1 / 2 ^ k * 2 ^ cL L + o.1 / 2 < (i.1 / 2 ^ k + 1) * 2 ^ cL L := by
          rw [Nat.succ_mul]; omega
      _ ≤ 2 ^ rL L * 2 ^ cL L := Nat.mul_le_mul_right _ hr
      _ = 2 ^ L := by rw [← pow_add, rL_add_cL]
  have h1 := bitsEquivFin_append (rL L) k ⟨i.1 / 2 ^ k, hr⟩
    ⟨i.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have h2 : (Prop21.eIn (rL L + k) 0 i).1 = Fin.append
      (Prop21.bitsEquivFin (rL L) ⟨i.1 / 2 ^ k, hr⟩)
      (Prop21.bitsEquivFin k ⟨i.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) := by
    rw [← h1, eIn_eq_div_mod]
    refine congrArg _ (Fin.ext ?_)
    simp only [pow_zero, Nat.div_one]
    exact (Nat.div_add_mod' i.1 (2 ^ k)).symm
  have h3 := bitsVal_bitsEquivFin (L := L) ⟨_, hl⟩
  rw [eOut_eq_div_mod _ _ (by norm_num), h2]
  simp only [keyTab, tabRC, Fin.append_left, Fin.append_right]
  rw [joinRC_bitsEquivFin ⟨i.1 / 2 ^ k, hr⟩ ⟨o.1 / 2, hc⟩ hl, modeTab]
  simp only [h3, labVal, clampIdx]
  split_ifs <;> simp_all [offMode]

end Table

/-- The padded list of programs, in the order in which the selection compiler expects it. -/
private def gPadded : Gen ctx fun x => valOfFinVec (valOfFDesc (Depth.kk x.q + 1))
    (padArr x.hm x.xs ∘ Prop21.bitsEquivFin (labels x.m)) :=
  Gen.congr
    (Gen.tabulate (Γ := ctx) (fun x => 2 ^ labels x.m)
      (fun x i => valOfFDesc (Depth.kk x.q + 1)
        (x.xs ⟨clampIdx x.m (revBitsStep i.1 (labels x.m)), clampIdx_lt x.hm _⟩))
      (gTwo gL small_2L) small_2L
      (Gen.getFinVec (Γ := Gen.finArgCtx ctx _ small_2L) (α := fun z => Program z.x.q)
        (n := fun z => z.x.m) (enc := fun z => valOfFDesc (Depth.kk z.x.q + 1))
        (f := fun z => z.x.xs) (Gen.liftFin gXs)
        (genClamp (Gen.liftFin gM) (genRev Gen.finIdx (Gen.liftFin gL)
          (by obtain ⟨k, hk⟩ := small_L; exact ⟨k, fun z => hk z.x⟩)))
        fun z => clampIdx_lt z.x.hm _))
    fun x => by
      refine Eq.trans ?_ (valOfFinVec_eq_id _ _)
      refine congrArg (valOfFinVec _root_.id) (funext fun i => ?_)
      rw [Function.comp_apply, padArr_eq]
      simp only [bitsVal_bitsEquivFin]

/-- **The call of the selection compiler** for the padded list. -/
private def gLeaf (CS : CompiledSelect) : Gen ctx fun x =>
    descValOf (selWireIdx x.q (labels x.m) (tmpB CS x.q (labels x.m)))
      (leafD CS x.hq (labels x.m) (padArr x.hm x.xs)) :=
  Gen.snd (Gen.ofRunsProg (Γ := ctx)
    (arg := fun x => selInputVal x.q (labels x.m) (padArr x.hm x.xs) (mkPublicLevelData x.hq))
    (out := fun x => valOfPair
      (valOfNat (leafD_run CS x.hq _ (padArr x.hm x.xs)).choose) _)
    CS.emit (fun x => polyBd CS.k_emit (2 ^ x.q + 2 ^ labels x.m))
    (Gen.congr (Gen.pair (Gen.pair gQ gL) (Gen.pair gPadded gPub)) fun _ => rfl)
    (Small.polyBd (Small.add small_2q small_2L) _)
    fun x => (leafD_run CS x.hq _ (padArr x.hm x.xs)).choose_spec.2)

/-! ### Writing the lookup -/

/-- Write a list of numbers. -/
def genNums {Γ : GenCtx} {n : Γ.X → ℕ} (f : ∀ x, Fin (n x) → ℕ)
    (gn : Gen Γ fun x => valOfNat (n x)) (hn : Small Γ n)
    (g : Gen (Gen.finArgCtx Γ n hn) fun z => valOfNat (f z.x ⟨z.i, z.hi⟩)) :
    Gen Γ fun x => valOfFinVec (fun i => valOfNat (f x i)) _root_.id :=
  Gen.congr (Gen.tabulate n (fun x i => valOfNat (f x i)) gn hn g) fun x => by
    simp [valOfFinVec, valOfList]

/-- The number of a wire of the selection circuit. -/
abbrev num (CS : CompiledSelect) (x : Supplied) : Wires CS x.q x.m x.k → ℕ :=
  wireNum x.q (labels x.m) x.k (tmpB CS x.q (labels x.m))

variable (CS : CompiledSelect)

private lemma small_rk : Small ctx fun x => rL (labels x.m) + x.k :=
  Small.add (small_L.mono fun _ => rL_le _) small_k'

private lemma small_2rk : Small ctx fun x => 2 ^ (rL (labels x.m) + x.k) :=
  (Small.mul small_2r small_2k).mono fun _ => (pow_add _ _ _).le

/-- The number of the first temporary of the lookup. -/
private def gLook : Gen ctx fun x =>
    valOfNat (ctlNum x.q (labels x.m) (tmpB CS x.q (labels x.m)) + x.k) := Gen.addNat (gCtl CS) gK

private def g2r : Gen ctx fun x => valOfNat (2 ^ rL (labels x.m)) := gTwo gR small_2r

private def g2c : Gen ctx fun x => valOfNat (2 ^ cL (labels x.m)) := gTwo gC small_2c

private def g2k : Gen ctx fun x => valOfNat (2 ^ x.k) := gTwo gK small_2k

private def g2rk : Gen ctx fun x => valOfNat (2 ^ (rL (labels x.m) + x.k)) :=
  gTwo (Gen.addNat gR gK) small_2rk

private def gIndic : Gen ctx fun x =>
    valOfNat (2 ^ rL (labels x.m) + 2 ^ cL (labels x.m) + 2 ^ x.k) :=
  Gen.addNat (Gen.addNat g2r g2c) g2k

private def gKeyB : Gen ctx fun x =>
    valOfFinVec (fun i => valOfNat (num CS x (keyB i))) _root_.id :=
  genNums (Γ := ctx) (fun (x : Supplied) i => num CS x (keyB i)) (Gen.addNat gR gK) small_rk
    (Gen.congr (Gen.ite (Gen.ltNat Gen.finIdx (Gen.liftFin gR))
      (Gen.addNat (Gen.constNat 2) Gen.finIdx)
      (Gen.addNat (Gen.liftFin (gCtl CS)) (Gen.subNat Gen.finIdx (Gen.liftFin gR)))) fun z => by
        rw [num, wireNum_keyB]
        by_cases h : z.i < rL (labels z.x.m) <;> simp [h])

private def gKeyW : Gen ctx fun x => valOfFinVec (fun i =>
    valOfNat (num CS x (keyW (Prop21.bitsEquivFin (rL (labels x.m) + x.k) i)))) _root_.id :=
  genNums (Γ := ctx) (fun (x : Supplied) i =>
      num CS x (keyW (Prop21.bitsEquivFin (rL (labels x.m) + x.k) i)))
    g2rk small_2rk (Gen.congr (Gen.addNat (Gen.liftFin (gLook CS))
      (Gen.addNat (Gen.liftFin gIndic) Gen.finIdx)) fun z => by
        rw [num, wireNum_keyW, bitsIdx_bitsEquivFin])

private def gRows : Gen ctx fun x => valOfNat (2 ^ (rL (labels x.m) + x.k) * 2 ^ 0) :=
  Gen.congr g2rk fun x => by rw [pow_zero, mul_one]

private lemma small_rows : Small ctx fun x => 2 ^ (rL (labels x.m) + x.k) * 2 ^ 0 :=
  small_2rk.mono fun _ => by rw [pow_zero, mul_one]

private def gCols : Gen ctx fun x => valOfNat (2 ^ cL (labels x.m) * 2) :=
  Gen.mulNat g2c (Gen.constNat 2)

private lemma small_cols : Small ctx fun x => 2 ^ cL (labels x.m) * 2 :=
  Small.mul small_2c (Small.const 2)

private def gKeyI : Gen ctx fun x => valOfFinVec (fun i =>
    valOfNat (num CS x (keyW (Prop21.eIn (rL (labels x.m) + x.k) 0 i).1))) _root_.id :=
  genNums (Γ := ctx) (fun (x : Supplied) i =>
      num CS x (keyW (Prop21.eIn (rL (labels x.m) + x.k) 0 i).1))
    gRows small_rows (Gen.congr (Gen.addNat (Gen.liftFin (gLook CS))
      (Gen.addNat (Gen.liftFin gIndic) Gen.finIdx)) fun z => by
        rw [num, wireNum_keyW, bitsIdx_eIn])

private def gColB : Gen ctx fun x =>
    valOfFinVec (fun i => valOfNat (num CS x (colB i))) _root_.id :=
  genNums (Γ := ctx) (fun (x : Supplied) i => num CS x (colB i)) gC
    (small_L.mono fun _ => Nat.div_le_self _ _)
    (Gen.congr (Gen.addNat (Gen.constNat 2) (Gen.addNat (Gen.liftFin gR) Gen.finIdx)) fun _ => rfl)

private def gColW : Gen ctx fun x => valOfFinVec (fun i =>
    valOfNat (num CS x (colW (Prop21.bitsEquivFin (cL (labels x.m)) i)))) _root_.id :=
  genNums (Γ := ctx) (fun (x : Supplied) i =>
      num CS x (colW (Prop21.bitsEquivFin (cL (labels x.m)) i))) g2c small_2c
    (Gen.congr (Gen.addNat (Gen.liftFin (gLook CS)) (Gen.addNat (Gen.liftFin g2r) Gen.finIdx))
      fun z => by simp [num, wireNum, colW, tmpW, lookupNum, ctlNum])

private def gWord : Gen ctx fun x => valOfNat (2 ^ rL (labels x.m) + 2 ^ cL (labels x.m) + 2 ^ x.k +
    2 ^ rL (labels x.m) * 2 ^ x.k) := Gen.addNat gIndic (Gen.mulNat g2r g2k)

private def gWrdW : Gen ctx fun x => valOfFinVec (fun i =>
    valOfNat (num CS x (wrdW (Prop21.eOut (cL (labels x.m)) 2 i)))) _root_.id :=
  genNums (Γ := ctx) (fun (x : Supplied) i =>
      num CS x (wrdW (Prop21.eOut (cL (labels x.m)) 2 i))) gCols small_cols
    (Gen.congr (Gen.addNat (Gen.liftFin (gLook CS)) (Gen.addNat (Gen.liftFin gWord) Gen.finIdx))
      fun z => by rw [num, wireNum_wrdW])

private def gAux : Gen ctx fun x => valOfNat (num CS x auxW) :=
  Gen.congr (Gen.addNat (gLook CS) (Gen.addNat gWord gCols)) fun _ => rfl

private def gMode : Gen ctx fun x => valOfFinVec (fun i => valOfNat (num CS x (mdW i))) _root_.id :=
  genNums (Γ := ctx) (fun (x : Supplied) i => num CS x (mdW i)) (Gen.constNat 2) (Small.const 2)
    (Gen.congr Gen.finIdx fun _ => rfl)

private lemma small_fin {f n : Supplied → ℕ} (hn : Small ctx n) (h : Small ctx f) :
    Small (Gen.finArgCtx ctx n hn) fun z => f z.x := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun z => hk z.x⟩

/-- Write the lookup table. -/
private def gTable : Gen ctx fun x => valOfZMod2RectMat
    (Prop21.extMat (keyTab (modeTab (L := labels x.m) x.μ))) :=
  let Γ₁ := Gen.finArgCtx ctx (fun x => 2 ^ cL (labels x.m) * 2) small_cols
  let Γ₂ := Gen.finArgCtx Γ₁ (fun z => 2 ^ (rL (labels z.x.m) + z.x.k) * 2 ^ 0)
    (small_fin small_cols small_rows)
  let up {f : Supplied → Val} (g : Gen ctx f) : Gen Γ₂ fun u => f u.x.x :=
    Gen.liftFin (Gen.liftFin g)
  let gO : Gen Γ₂ fun u => valOfNat u.x.i := Gen.liftFin Gen.finIdx
  let gI : Gen Γ₂ fun u => valOfNat u.i := Gen.finIdx
  have hL : Small Γ₂ fun u => labels u.x.x.m := by
    obtain ⟨k, hk⟩ := small_L
    exact ⟨k, fun u => hk u.x.x⟩
  let gV : Gen Γ₂ fun u => valOfNat (labVal (labels u.x.x.m) u.x.x.k u.i u.x.i) :=
    genRev (Gen.addNat (Gen.mulNat (Gen.divNat gI (up g2k)) (up g2c))
      (Gen.divNat gO (Gen.constNat 2))) (up gL) hL
  let gRow : Gen Γ₂ fun u => valOfFinVec valOfBits fun s : Fin (2 ^ u.x.x.k) =>
      u.x.x.μ ⟨clampIdx u.x.x.m (labVal (labels u.x.x.m) u.x.x.k u.i u.x.i), clampIdx_lt u.x.x.hm _⟩
        (Prop21.bitsEquivFin u.x.x.k s) :=
    Gen.getFinVec (Γ := Γ₂) (α := fun u => Bits (Fin u.x.x.k) → Bits (Fin 2))
      (n := fun u => u.x.x.m) (enc := fun _ => rowV) (f := fun u => u.x.x.μ) (up gModes)
      (genClamp (up gM) gV) fun u => clampIdx_lt u.x.x.hm _
  let gCell : Gen Γ₂ fun u => valOfFinVec valOfBool
      (u.x.x.μ ⟨clampIdx u.x.x.m (labVal (labels u.x.x.m) u.x.x.k u.i u.x.i),
        clampIdx_lt u.x.x.hm _⟩ (Prop21.bitsEquivFin u.x.x.k
          ⟨u.i % 2 ^ u.x.x.k, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)) :=
    Gen.getFinVec (Γ := Γ₂) (α := fun _ => Bits (Fin 2)) (n := fun u => 2 ^ u.x.x.k)
      (enc := fun _ => valOfBits) gRow (Gen.modNat gI (up g2k))
      fun u => Nat.mod_lt _ (Nat.two_pow_pos _)
  let gBit : Gen Γ₂ fun u => valOfBool
      (u.x.x.μ ⟨clampIdx u.x.x.m (labVal (labels u.x.x.m) u.x.x.k u.i u.x.i),
        clampIdx_lt u.x.x.hm _⟩ (Prop21.bitsEquivFin u.x.x.k
          ⟨u.i % 2 ^ u.x.x.k, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
        ⟨u.x.i % 2, Nat.mod_lt _ (by norm_num)⟩) :=
    Gen.getFinVec (Γ := Γ₂) (α := fun _ => Bool) (n := fun _ => 2) (enc := fun _ => valOfBool)
      gCell (Gen.modNat gO (Gen.constNat 2)) fun u => Nat.mod_lt _ (by norm_num)
  Gen.emitExtMat (Γ := ctx) (Lr := fun x : Supplied => rL (labels x.m) + x.k)
    (Lc := fun x : Supplied => cL (labels x.m)) (Lin := fun _ => 0) (K := fun _ => 2)
    (tbl := fun x : Supplied => keyTab (modeTab x.μ)) gCols gRows small_cols small_rows
    (Gen.congr (Gen.ite (Gen.ltNat gV (up gM)) gBit (Gen.constBool false)) fun u => by
      rw [keyTab_apply u.x.x.hm]
      split_ifs <;> rfl)

/-- **Write the lookup.** -/
private def gLookup : Gen ctx fun x =>
    gateListValOf (num CS x) (lookup (modeTab x.μ)) :=
  let gDec : Gen ctx fun x => gateListValOf (num CS x)
      (Circ.decoder (rL (labels x.m) + x.k) keyB keyW) :=
    Gen.emitDecoder (Gen.addNat gR gK) (gKeyB CS) (gKeyW CS)
  let gRead : Gen ctx fun x => gateListValOf (num CS x)
      (Prop21.extRead (Lin := 0) (fun p => keyW p.1) colB colW wrdW auxW mdW
        (keyTab (modeTab x.μ))) :=
    Gen.emitExtRead (Γ := ctx) (Lin := fun _ => 0) (K := fun _ => 2)
      (g := fun (x : Supplied) p => (keyW p.1 : Wires CS x.q x.m x.k)) (Gen.addNat gR gK) gC
      (Gen.constNat 0) (Gen.constNat 2)
      (gKeyI CS) (gColB CS) (gColW CS) (gWrdW CS) (gAux CS) (gMode CS) gTable
  Gen.congr (Gen.appendArr (Gen.appendArr gDec gRead) (Gen.reverseArr gDec)) fun x => by
    rw [lookup, gateListValOf_append, List.map_append, List.map_reverse]

/-- **Write the description of the selection circuit.** -/
def genSelDesc : Gen ctx fun x => descValOf (num CS x) (selDesc CS x.hq x.hm x.xs x.μ) :=
  Emits.seq (Emits.gates (gLookup CS)) (Emits.seq
    (Gen.congr (gLeaf CS) fun x => by rw [descValOf_map, wireNum_selMap])
    (Emits.gates (gLookup CS)))

/-- The context for one of the programs. -/
private abbrev progCtx : GenCtx := Gen.finArgCtx ctx (fun x => x.m) small_m

private def gProg : Gen progCtx fun z => valOfFDesc (Depth.kk z.x.q + 1) (z.x.xs ⟨z.i, z.hi⟩) :=
  Gen.getFinVec (Γ := progCtx) (α := fun z => Program z.x.q) (n := fun z => z.x.m)
    (enc := fun z => valOfFDesc (Depth.kk z.x.q + 1)) (f := fun z => z.x.xs) (Gen.liftFin gXs)
    Gen.finIdx fun z => z.hi

private def gBlock : Gen progCtx fun z => valOfDyadicMat (cleanBlock (z.x.xs ⟨z.i, z.hi⟩)) :=
  genCleanBlock (Γ := progCtx) (q := fun z => z.x.q) (p := fun z => z.x.xs ⟨z.i, z.hi⟩)
    (small_fin small_m small_2q) (fun z => z.x.hq) (fun z => z.x.valid _) (Gen.liftFin gQ) gProg

/-- **Write the exact clean blocks of all programs.** -/
def genBlocks : Gen ctx fun x => valOfFinVec valOfDyadicMat fun j => cleanBlock (x.xs j) :=
  Gen.congr (Gen.tabulate (Γ := ctx) (fun x => x.m)
    (fun x j => valOfDyadicMat (cleanBlock (x.xs j))) gM small_m gBlock)
    fun _ => valOfFinVec_eq_id _ _

/-- Write the number of the first control qubit. -/
def genCtl : Gen ctx fun x => valOfNat (ctlNum x.q (labels x.m) (tmpB CS x.q (labels x.m))) :=
  gCtl CS

/-- Write the number of wires of the selection circuit. -/
def genWidth : Gen ctx fun x => valOfNat (Fintype.card (Wires CS x.q x.m x.k)) :=
  Gen.congr (Gen.addNat (gLook CS) (Gen.addNat (Gen.addNat gWord gCols) (Gen.constNat 1)))
    fun x => by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_unit, ctlNum]
      congr 1
      ring

end

end Graded.Paper.SuppliedListMachine
