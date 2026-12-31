import GradedSynthesis.Closures.HighPrecisionMachine.Emitter
import GradedSynthesis.Closures.HighPrecisionMachine.Select

/-!
# From the programs to the circuit of Proposition E.1 on the bit machine

Given the programs for all successive corrections, the last deterministic step of our classical
algorithm for Proposition E.1 writes the circuit. For each group of `2 ^ (grp q k + 1)` programs
it calls the selection compiler, combines the results into the selection circuit `selD`, and writes
the amplified circuit built on it. Here `2 ^ (grp q k + 1)` is the smaller of the number of
programs and the square of the padded dimension (`grp_succ`).

* `tailCtx`: the input of this step, the programs and the public data;
* `genLeaf`: one call of the selection compiler for every group;
* `genSelD`: the encoding of the selection circuit;
* `genTail`: the encoding of the complete circuit. All of these run in polynomial time.
-/

set_option synthInstance.maxSize 1024

namespace Graded.Paper.HighPrecisionMachine

open Batch CompileV3 BitWhile

/-- We select in groups of `2 ^ (grp q k + 1)` programs. -/
def grp (q k : ℕ) : ℕ := min k (2 * q - 1)

/-- A group has at most as many programs as the whole list. -/
lemma grp_le (q k : ℕ) : grp q k ≤ k := min_le_left _ _

/-- The groups have the size chosen in Proposition E.1. -/
lemma grp_succ (N p : ℕ) :
    grp (Upper.qOf N) (Upper.kOf p) + 1 = bOf N p := by
  have : 4095 ≤ Upper.qOf N := le_max_left _ _
  unfold grp bOf
  omega

/-- The input of the last step: the number of data qubits and the programs. -/
structure TailArg where
  /-- The number of data qubits. -/
  q : ℕ
  hq : 4095 ≤ q
  /-- There are `2 ^ (k + 1)` programs. -/
  k : ℕ
  /-- The programs. -/
  xs : Fin (2 ^ (k + 1)) → FD q

/-- The programs as an infinite list, of which we use the first `2 ^ (k + 1)` entries. -/
def TailArg.list (x : TailArg) (n : ℕ) : FD x.q :=
  x.xs ⟨n % 2 ^ (x.k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The entries of the list below `2 ^ (k + 1)` are the programs. -/
lemma TailArg.list_of_lt (x : TailArg) {n : ℕ} (hn : n < 2 ^ (x.k + 1)) :
    x.list n = x.xs ⟨n, hn⟩ := by
  simp [TailArg.list, Nat.mod_eq_of_lt hn]

/-- The encoding of the programs. -/
noncomputable abbrev TailArg.xsV (x : TailArg) : Val :=
  valOfFinVec (valOfFDesc (Depth.kk x.q + 1)) x.xs

/-- The encoding of the public data. -/
noncomputable abbrev TailArg.pubV (x : TailArg) : Val := pubVal (mkPublicLevelData x.hq)

/-- The context of the last step: we measure its input by the padded dimension, the number of
programs and the length of the encodings. -/
noncomputable def tailCtx : GenCtx where
  X := TailArg
  size x := 2 ^ x.q + 2 ^ (x.k + 1) + x.pubV.bitLen + x.xsV.bitLen
  input x := .arr [valOfNat x.q, valOfNat x.k, x.pubV, x.xsV]
  ge x := by
    have : 1 ≤ 2 ^ x.q := Nat.one_le_two_pow
    have : 1 ≤ 2 ^ (x.k + 1) := Nat.one_le_two_pow
    omega
  small := by
    refine ⟨4, fun x => ?_⟩
    have h1 : x.q < 2 ^ x.q := Nat.lt_two_pow_self
    have h2 : x.k < 2 ^ (x.k + 1) := Nat.lt_two_pow_self.trans
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
    have h3 := nat_size_le_self x.q
    have h4 := nat_size_le_self x.k
    simp only [Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bitLen_valOfNat]
    generalize 2 ^ x.q = a at *
    generalize 2 ^ (x.k + 1) = b at *
    generalize x.pubV.bitLen = c at *
    generalize x.xsV.bitLen = d at *
    have hS : a + b + c + d + 2 ≤ (a + b + c + d + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h8 : 16 * (a + b + c + d + 2) ≤ (a + b + c + d + 2) ^ 4 ∨ a + b + c + d + 2 < 4 := by
      by_cases h : a + b + c + d + 2 < 4
      · exact Or.inr h
      · left
        have : 4 ^ 3 ≤ (a + b + c + d + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        calc 16 * (a + b + c + d + 2) ≤ (a + b + c + d + 2) ^ 3 * (a + b + c + d + 2) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (a + b + c + d + 2) ^ 4 := (pow_succ _ 3).symm
    unfold polyBd
    have hb : 1 ≤ b := by omega
    have ha : 1 ≤ a := by omega
    rcases h8 with h | h
    · omega
    · omega

section Gens

private lemma small_two_q : Small tailCtx fun x => 2 ^ x.q :=
  Small.mono Small.size fun x => by
    have := Nat.two_pow_pos x.k
    dsimp only [tailCtx]
    omega

private lemma small_two_k : Small tailCtx fun x => 2 ^ (x.k + 1) :=
  Small.mono Small.size fun x => by
    have := Nat.two_pow_pos x.q
    dsimp only [tailCtx]
    omega

private lemma small_q : Small tailCtx fun x => x.q :=
  Small.mono small_two_q fun _ => Nat.lt_two_pow_self.le

private lemma small_k : Small tailCtx fun x => x.k :=
  Small.mono small_two_k fun x => Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))

private lemma small_grp : Small tailCtx fun x => grp x.q x.k :=
  Small.mono small_k fun _ => grp_le _ _

private lemma small_two_grp : Small tailCtx fun x => 2 ^ (grp x.q x.k + 1) :=
  Small.mono small_two_k fun _ => Nat.pow_le_pow_right (by norm_num)
    (Nat.succ_le_succ (grp_le _ _))

private lemma small_J : Small tailCtx fun x => x.k - grp x.q x.k :=
  Small.mono small_k fun _ => Nat.sub_le _ _

private lemma small_two_J : Small tailCtx fun x => 2 ^ (x.k - grp x.q x.k) :=
  Small.mono small_two_k fun x => Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma small_w : Small tailCtx fun x => Round.concWork x.q :=
  Small.of_le_mul 200 small_two_q fun x => by
    have h : (Round.concWork x.q : ℝ) ≤ 200 * (2 : ℝ) ^ x.q := Round.concWork_le x.q
    exact_mod_cast h

private lemma small_T (CS : CompiledSelect) :
    Small tailCtx fun x => tmpB CS x.q (grp x.q x.k + 1) :=
  Small.mul (Small.mul (Small.const _) small_two_q)
    (Small.mono small_two_grp fun x => Nat.pow_le_pow_right (by norm_num) (by omega))

private noncomputable def gIn : Gen tailCtx fun x =>
    .arr [valOfNat x.q, valOfNat x.k, x.pubV, x.xsV] := Gen.congr Gen.id fun _ => rfl

private noncomputable def gQ : Gen tailCtx fun x => valOfNat x.q :=
  Gen.congr (Gen.getArrD gIn (Gen.constNat 0)) fun _ => rfl

private noncomputable def gK : Gen tailCtx fun x => valOfNat x.k :=
  Gen.congr (Gen.getArrD gIn (Gen.constNat 1)) fun _ => rfl

private noncomputable def gPub : Gen tailCtx fun x => x.pubV :=
  Gen.congr (Gen.getArrD gIn (Gen.constNat 2)) fun _ => rfl

private noncomputable def gXs : Gen tailCtx fun x => x.xsV :=
  Gen.congr (Gen.getArrD gIn (Gen.constNat 3)) fun _ => rfl

private noncomputable def gGrp : Gen tailCtx fun x => valOfNat (grp x.q x.k) :=
  Gen.congr (Gen.ite (Gen.leNat gK (Gen.subNat (Gen.mulNat (Gen.constNat 2) gQ) (Gen.constNat 1)))
    gK (Gen.subNat (Gen.mulNat (Gen.constNat 2) gQ) (Gen.constNat 1))) fun x => by
    unfold grp
    by_cases h : x.k ≤ 2 * x.q - 1
    · simp [h]
    · simp [h, min_eq_right (le_of_not_ge h)]

/-- The numbers that determine the layout. -/
noncomputable def tailLay (CS : CompiledSelect) : LayGen tailCtx (fun x => x.q)
    (fun x => Round.concWork x.q) (fun x => grp x.q x.k) (fun x => x.k - grp x.q x.k)
    (fun x => tmpB CS x.q (grp x.q x.k + 1)) where
  gq := gQ
  gw := Gen.congr (genConcWorkC gQ (fun x => x.hq) small_q) fun x => by rw [concWorkC_eq]
  gb := gGrp
  gJ := Gen.subNat gK gGrp
  gT := Gen.mulNat (Gen.mulNat (Gen.constNat _) (Gen.natPow (Gen.constNat 2) gQ small_q))
    (Gen.natPow (Gen.constNat 2) (Gen.divNat (Gen.addNat (Gen.addNat gGrp (Gen.constNat 1))
      (Gen.constNat 1)) (Gen.constNat 2)) (Small.mono (Small.add small_grp (Small.const 2))
        fun x => by omega))

/-- The groups of programs. -/
private noncomputable abbrev grpCtx : GenCtx :=
  Gen.finArgCtx tailCtx (fun x => 2 ^ (x.k - grp x.q x.k)) small_two_J

private lemma grpCtx_small {f : tailCtx.X → ℕ} (h : Small tailCtx f) :
    Small grpCtx fun z => f z.x := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun z => hk z.x⟩

private lemma grp_index_lt (z : grpCtx.X) {i : ℕ} (hi : i < 2 ^ (grp z.x.q z.x.k + 1)) :
    z.i * 2 ^ (grp z.x.q z.x.k + 1) + i < 2 ^ (z.x.k + 1) := by
  have hz : z.i < 2 ^ (z.x.k - grp z.x.q z.x.k) := z.hi
  have hg := grp_le z.x.q z.x.k
  have hp : 2 ^ (z.x.k - grp z.x.q z.x.k) * 2 ^ (grp z.x.q z.x.k + 1) = 2 ^ (z.x.k + 1) := by
    rw [← pow_add]; congr 1; omega
  calc z.i * 2 ^ (grp z.x.q z.x.k + 1) + i
      < (z.i + 1) * 2 ^ (grp z.x.q z.x.k + 1) := by rw [Nat.succ_mul]; omega
    _ ≤ 2 ^ (z.x.k - grp z.x.q z.x.k) * 2 ^ (grp z.x.q z.x.k + 1) := Nat.mul_le_mul_right _ hz
    _ = 2 ^ (z.x.k + 1) := hp

/-- The programs of a group, in their order in the list. -/
private noncomputable def blockArg (z : grpCtx.X) : reorderCtx.X :=
  ⟨grp z.x.q z.x.k, fun i => valOfFDesc (Depth.kk z.x.q + 1)
    (z.x.list (z.i * 2 ^ (grp z.x.q z.x.k + 1) + i.1))⟩

private noncomputable def gBlock : Gen grpCtx fun z => valOfFinVec _root_.id (blockArg z).2 :=
  have hn : Small grpCtx fun z => 2 ^ (grp z.x.q z.x.k + 1) := grpCtx_small small_two_grp
  Gen.tabulate (Γ := grpCtx) (fun z : grpCtx.X => 2 ^ (grp z.x.q z.x.k + 1))
    (fun z i => (blockArg z).2 i)
    (Gen.liftFin (Gen.natPow (Gen.constNat 2) (Gen.addNat gGrp (Gen.constNat 1))
      (Small.add small_grp (Small.const 1)))) hn
    (Gen.congr
      (Gen.getFinVec (Γ := Gen.finArgCtx grpCtx _ hn) (α := fun y => FD y.x.x.q)
        (n := fun y => 2 ^ (y.x.x.k + 1)) (enc := fun y => valOfFDesc (Depth.kk y.x.x.q + 1))
        (f := fun y => y.x.x.xs) (Gen.liftFin (Gen.liftFin gXs))
        (Gen.addNat (Gen.mulNat (Gen.liftFin Gen.finIdx) (Gen.liftFin (Gen.liftFin
          (Gen.natPow (Gen.constNat 2) (Gen.addNat gGrp (Gen.constNat 1))
            (Small.add small_grp (Small.const 1)))))) Gen.finIdx)
        fun y => grp_index_lt y.x y.hi)
      fun y => by
        simp only [blockArg]
        rw [TailArg.list_of_lt _ (grp_index_lt y.x y.hi)])

/-- The programs of a group, in the order in which the selection compiler expects them. -/
private noncomputable def gGroup : Gen grpCtx fun z =>
    valOfFinVec (valOfFDesc (Depth.kk z.x.q + 1))
      (fam z.x.list (grp z.x.q z.x.k) z.i ∘ Prop21.bitsEquivFin (grp z.x.q z.x.k + 1)) :=
  Gen.congr
    (Gen.precomp (Γ₂ := reorderCtx) (h := blockArg)
      (Gen.congr (Gen.pair (Gen.liftFin gGrp) gBlock) fun _ => rfl)
      (Small.add (grpCtx_small small_two_grp) gBlock.small) genReorderArr)
    fun z => by
      have e : ∀ idx : Fin (2 ^ (grp z.x.q z.x.k + 1)),
          valOfFDesc (Depth.kk z.x.q + 1) ((fam z.x.list (grp z.x.q z.x.k) z.i ∘
            Prop21.bitsEquivFin (grp z.x.q z.x.k + 1)) idx) =
          (blockArg z).2 ⟨progIdxOfFin (grp z.x.q z.x.k) idx.1, progIdxOfFin_lt _ _⟩ := by
        intro idx
        simp only [Function.comp_apply, fam, progIdx_bitsEquivFin_eq, blockArg]
      simp only [valOfFinVec, valOfList, List.map_ofFn, Function.comp_def]
      congr 1
      refine congrArg List.ofFn (funext fun idx => ?_)
      exact (e idx).symm

/-- **One call of the selection compiler for every group.** -/
noncomputable def genLeaf (CS : CompiledSelect) :
    Gen (Gen.finArgCtx tailCtx (fun x => 2 ^ (x.k - grp x.q x.k)) small_two_J) fun z =>
      descValOf (selWireIdx z.x.q (grp z.x.q z.x.k + 1) _)
        (leafD CS z.x.hq (grp z.x.q z.x.k + 1) (fam z.x.list (grp z.x.q z.x.k) z.i)) :=
  Gen.snd (Gen.ofRunsProg (Γ := grpCtx)
    (arg := fun z => selInputVal z.x.q (grp z.x.q z.x.k + 1)
      (fam z.x.list (grp z.x.q z.x.k) z.i) (mkPublicLevelData z.x.hq))
    (out := fun z => valOfPair
      (valOfNat (leafD_run CS z.x.hq _ (fam z.x.list (grp z.x.q z.x.k) z.i)).choose) _)
    CS.emit (fun z => polyBd CS.k_emit (2 ^ z.x.q + 2 ^ (grp z.x.q z.x.k + 1)))
    (Gen.congr (Gen.pair (Gen.pair (Gen.liftFin gQ)
      (Gen.liftFin (Gen.addNat gGrp (Gen.constNat 1)))) (Gen.pair gGroup (Gen.liftFin gPub)))
      fun _ => rfl)
    (Small.polyBd (grpCtx_small (Small.add small_two_q small_two_grp)) _)
    fun z => (leafD_run CS z.x.hq _ (fam z.x.list (grp z.x.q z.x.k) z.i)).choose_spec.2)

/-- **Write the selection circuit of Proposition E.1.** -/
noncomputable def genSelD (CS : CompiledSelect) : Gen tailCtx fun x =>
    descValOf (selWireIdx x.q (x.k + 1) _) (selD CS x.hq (grp x.q x.k) x.k x.list) :=
  Gen.congr
    (genBigV (tailLay CS)
      (Small.add (Small.add (Small.add (Small.add (Small.const 2)
        (Small.add small_grp (Small.const 1))) small_q) small_w) (small_T CS))
      small_J small_two_J
      (lv := fun x g => descValOf (selWireIdx x.q (grp x.q x.k + 1) _)
        (leafD CS x.hq (grp x.q x.k + 1) (fam x.list (grp x.q x.k) g))) (genLeaf CS))
    fun x => (descValOf_bigD (D0 := leafD CS x.hq)
      (Nat.add_sub_cancel' (grp_le x.q x.k)).symm x.list).symm

/-- The input of the step that writes the amplified circuit. -/
noncomputable def ampArg (CS : CompiledSelect) (x : TailArg) : WrapAmpArg :=
  ⟨x.q, x.hq, x.k, tmp x.q (Round.concWork x.q) (grp x.q x.k + 1) (x.k - grp x.q x.k)
    (tmpB CS x.q (grp x.q x.k + 1)), selD CS x.hq (grp x.q x.k) x.k x.list⟩

/-- **Write the circuit of Proposition E.1**: the amplified circuit built on the selection
circuit. -/
noncomputable def genTail (CS : CompiledSelect) : Gen tailCtx fun x =>
    .arr [valOfNat x.q, valOfNat (ampA_sz (Round.concWork x.q) x.k),
      valOfNat (ampT_sz (Round.concWork x.q) x.k (ampArg CS x).t),
      descVal ((wrapAmpDesc (ampArg CS x).D_sel).map
        (eAmpGW x.q (Round.concWork x.q) x.k (ampArg CS x).t))] :=
  have ht : Small tailCtx fun x => (ampArg CS x).t :=
    Small.mono (Small.add (Small.add (Small.add (Small.add (Small.const 6) small_grp)
      (Small.add small_q small_w)) (Small.mul (Small.const 2) (small_T CS)))
      (Small.mul (Small.const 2) small_J)) fun x => by
        simp only [ampArg, tmp]
        omega
  Gen.precomp (Γ₂ := wrapAmpCtx) (h := ampArg CS)
    (Gen.congr (Gen.arr4 gQ gK
      (Gen.addNat (Gen.addNat (Gen.addNat (tailLay CS).pers
        (Gen.mulNat (Gen.constNat 2) (tailLay CS).gT)) (Gen.mulNat (Gen.constNat 2)
          (tailLay CS).gJ)) (Gen.constNat 2)) (genSelD CS)) fun _ => rfl)
    (Small.mono (Small.add (Small.add (Small.add (Small.add small_q small_w) small_two_k) ht)
      (genSelD CS).small) fun x => by
        have h : 2 ^ x.k ≤ 2 ^ (x.k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
        have hw := concWorkC_eq x.q
        simp only [wrapAmpCtx, ampArg] at *
        omega)
    genWrapAmpDesc

end Gens

end Graded.Paper.HighPrecisionMachine
