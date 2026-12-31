import GradedSynthesis.Closures.BitMachine.Compiler.CompilerBounds
import GradedSynthesis.Level.RtFinX
import GradedSynthesis.Closures.HighPrecisionMachine.Description

/-!
# The selection circuit of Proposition E.1 from the selection compiler

A selection compiler (`CompileV3.CompiledSelect`) writes the selection circuit of Proposition 3.1
for any list of programs. We apply it to every group of `2 ^ (b' + 1)` consecutive programs and
combine the circuits of all groups as in Proposition E.1.

* `leafD`: the circuit written for one group, with a number `tmpB` of temporaries that depends only
  on the size of a group;
* `leafD_run`: the selection compiler writes `leafD`;
* `selD`: the complete selection circuit for `2 ^ (k + 1)` programs; `selD_spec` states that it is
  elementary and implements the selection of all programs;
* `trade_bounds_selD`: a circuit with the costs of the amplified circuit built on `selD` satisfies
  the three bounds of Proposition E.1.
-/

open Matrix

set_option synthInstance.maxSize 1024

namespace Graded.Paper.HighPrecisionMachine

open Batch CompileV3 BitWhile

/-- The programs among which we select on `q` data qubits. -/
abbrev FD (q : ℕ) : Type := Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)

section Leaf

variable (CS : CompiledSelect) {q : ℕ} (hq : 4095 ≤ q)

/-- The number of temporaries that we reserve for the selection circuit of a group of `2 ^ L`
programs. -/
noncomputable def tmpB (q L : ℕ) : ℕ := ⌈CS.C_sel⌉₊ * 2 ^ q * 2 ^ ((L + 1) / 2)

/-- What the selection compiler guarantees for the circuit `D` written for a group. -/
private structure LeafOK (L : ℕ) (xs : Bits (Fin L) → FD q) (t : ℕ)
    (D : CircuitDesc (SelW q L t)) : Prop where
  noCross : D.NoCrossDep
  run : Runs CS.emit (selInputVal q L xs (mkPublicLevelData hq))
    (valOfPair (valOfNat t) (descValOf (selWireIdx q L t) D)) (polyBd CS.k_emit (2 ^ q + 2 ^ L))
  elem : D.circ.Elem
  impl : Implements D.circ (cleanEmb (PS L (Fin q ⊕ Fin (Round.concWork q))) (Fin t))
    (modeSelect fun y => finUnitC (xs y))
  tof : (D.circ.tofCount : ℝ) ≤ CS.C_sel * (2 ^ q * Real.sqrt (2 ^ L))
  width : (Fintype.card (SelW q L t) : ℝ) ≤ CS.C_sel * (2 ^ q * Real.sqrt (2 ^ L))
  ops : ((t + D.circ.opCount : ℕ) : ℝ) ≤
    CS.C_sel * (((2 : ℝ) ^ q) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ q * 2 ^ L))

private lemma leaf_exists (L : ℕ) (xs : Bits (Fin L) → FD q) :
    ∃ (t : ℕ) (D : CircuitDesc (SelW q L t)), LeafOK CS hq L xs t D := by
  obtain ⟨t, D, h1, h2, h3, h4, h5, h6, h7⟩ :=
    CS.spec q hq L xs (mkPublicLevelData hq) (mkPublicLevelData_valid hq)
      (fun j hj hu => by simp [mkPublicLevelData, not_le.2 hu])
  exact ⟨t, D, h1, h2, h3, h4, h5, h6, h7⟩

/-- The number of temporaries of the selection circuit written for a group. -/
noncomputable def lfT (L : ℕ) (xs : Bits (Fin L) → FD q) : ℕ := (leaf_exists CS hq L xs).choose

/-- The selection circuit written for a group. -/
noncomputable def lfD (L : ℕ) (xs : Bits (Fin L) → FD q) :
    CircuitDesc (SelW q L (lfT CS hq L xs)) :=
  (leaf_exists CS hq L xs).choose_spec.choose

private lemma lf_spec (L : ℕ) (xs : Bits (Fin L) → FD q) :
    LeafOK CS hq L xs (lfT CS hq L xs) (lfD CS hq L xs) :=
  (leaf_exists CS hq L xs).choose_spec.choose_spec

private lemma sqrt_le_two_pow (L : ℕ) : Real.sqrt (2 ^ L) ≤ 2 ^ ((L + 1) / 2) := by
  rw [Real.sqrt_le_left (by positivity), ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private lemma two_pow_le_sqrt (L : ℕ) : (2 : ℝ) ^ ((L + 1) / 2) ≤ 2 * Real.sqrt (2 ^ L) := by
  have h : (2 : ℝ) * Real.sqrt (2 ^ L) = Real.sqrt (2 ^ (L + 2)) := by
    rw [pow_add, Real.sqrt_mul (by positivity), show (2 : ℝ) ^ 2 = 2 * 2 by norm_num,
      Real.sqrt_mul_self (by norm_num)]
    ring
  rw [h]
  refine Real.le_sqrt_of_sq_le ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The reserved temporaries suffice for every group. -/
lemma lfT_le (L : ℕ) (xs : Bits (Fin L) → FD q) : lfT CS hq L xs ≤ tmpB CS q L := by
  have h := (lf_spec CS hq L xs).width
  have h1 : (lfT CS hq L xs : ℝ) ≤ Fintype.card (SelW q L (lfT CS hq L xs)) := by
    exact_mod_cast (by simp : lfT CS hq L xs ≤ Fintype.card (SelW q L (lfT CS hq L xs)))
  have h2 : CS.C_sel * (2 ^ q * Real.sqrt (2 ^ L)) ≤ (tmpB CS q L : ℝ) := by
    unfold tmpB
    push_cast
    rw [mul_assoc]
    exact mul_le_mul (Nat.le_ceil _)
      (mul_le_mul_of_nonneg_left (sqrt_le_two_pow L) (by positivity)) (by positivity)
      (by positivity)
  exact_mod_cast h1.trans (h.trans h2)

/-- The reserved temporaries are within a constant factor of the bound of Proposition 3.1. -/
lemma tmpB_le (L : ℕ) : (tmpB CS q L : ℝ) ≤ 4 * (CS.C_sel * (2 ^ q * Real.sqrt (2 ^ L))) := by
  have hC := CS.one_le_C_sel
  have h1 : (⌈CS.C_sel⌉₊ : ℝ) ≤ 2 * CS.C_sel :=
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  unfold tmpB
  push_cast
  calc (⌈CS.C_sel⌉₊ : ℝ) * 2 ^ q * 2 ^ ((L + 1) / 2)
      ≤ (2 * CS.C_sel) * 2 ^ q * (2 * Real.sqrt (2 ^ L)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) (two_pow_le_sqrt L)
          (by positivity) (by positivity)
    _ = 4 * (CS.C_sel * (2 ^ q * Real.sqrt (2 ^ L))) := by ring

/-- **The selection circuit of a group** with the reserved number of temporaries. -/
noncomputable def leafD (L : ℕ) (xs : Bits (Fin L) → FD q) :
    CircuitDesc (SelW q L (tmpB CS q L)) :=
  (lfD CS hq L xs).map (Sum.map id (Fin.castLE (lfT_le CS hq L xs)))

private lemma castLE_inj (L : ℕ) (xs : Bits (Fin L) → FD q) : Function.Injective
    (Sum.map (id : PS L (Fin q ⊕ Fin (Round.concWork q)) → _)
      (Fin.castLE (lfT_le CS hq L xs))) :=
  Sum.map_injective.2 ⟨Function.injective_id, Fin.castLE_injective _⟩

lemma leafD_noCrossDep (L : ℕ) (xs : Bits (Fin L) → FD q) : (leafD CS hq L xs).NoCrossDep :=
  (lfD CS hq L xs).noCrossDep_map _ (lf_spec CS hq L xs).noCross

/-- **The selection circuit of a group implements the selection of its programs.** -/
lemma leafD_spec (L : ℕ) (xs : Bits (Fin L) → FD q) : (leafD CS hq L xs).circ.Elem ∧
    Implements (leafD CS hq L xs).circ
      (cleanEmb (PS L (Fin q ⊕ Fin (Round.concWork q))) (Fin (tmpB CS q L)))
      (modeSelect fun y => finUnitC (xs y)) := by
  have h := lf_spec CS hq L xs
  rw [leafD, CircuitDesc.circ_map (castLE_inj CS hq L xs)]
  exact ⟨h.elem.map (castLE_inj CS hq L xs), implements_mapT h.impl (Fin.castLE_injective _)⟩

lemma leafD_tofCount (L : ℕ) (xs : Bits (Fin L) → FD q) :
    ((leafD CS hq L xs).circ.tofCount : ℝ) ≤ CS.C_sel * (2 ^ q * Real.sqrt (2 ^ L)) := by
  rw [leafD, CircuitDesc.circ_map (castLE_inj CS hq L xs), Circ.tofCount_map]
  exact (lf_spec CS hq L xs).tof

lemma leafD_opCount (L : ℕ) (xs : Bits (Fin L) → FD q) :
    ((leafD CS hq L xs).circ.opCount : ℝ) ≤
      CS.C_sel * (((2 : ℝ) ^ q) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ q * 2 ^ L)) := by
  rw [leafD, CircuitDesc.circ_map (castLE_inj CS hq L xs), Circ.opCount_map]
  refine le_trans ?_ (lf_spec CS hq L xs).ops
  exact_mod_cast Nat.le_add_left _ _

include hq in
/-- The persistent wires of a group are within the bound of Proposition 3.1. -/
lemma persistent_le (L : ℕ) (x : FD q) : ((2 + L + q + Round.concWork q : ℕ) : ℝ) ≤
    CS.C_sel * (2 ^ q * Real.sqrt (2 ^ L)) := by
  let xs : Bits (Fin L) → FD q := fun _ => x
  refine le_trans ?_ (lf_spec CS hq L xs).width
  have : 2 + L + q + Round.concWork q ≤ Fintype.card (SelW q L (lfT CS hq L xs)) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  exact_mod_cast this

/-- **The selection compiler writes the selection circuit of a group.** -/
lemma leafD_run (L : ℕ) (xs : Bits (Fin L) → FD q) : ∃ t : ℕ, t ≤ tmpB CS q L ∧
    Runs CS.emit (selInputVal q L xs (mkPublicLevelData hq))
      (valOfPair (valOfNat t) (descValOf (selWireIdx q L (tmpB CS q L)) (leafD CS hq L xs)))
      (polyBd CS.k_emit (2 ^ q + 2 ^ L)) := by
  refine ⟨lfT CS hq L xs, lfT_le CS hq L xs, ?_⟩
  have h : descValOf (selWireIdx q L (tmpB CS q L)) (leafD CS hq L xs) =
      descValOf (selWireIdx q L (lfT CS hq L xs)) (lfD CS hq L xs) := by
    rw [leafD, descValOf_map]
    congr 1
    funext x
    rcases x with (m | (i | (d | x))) | s <;> rfl
  rw [h]
  exact (lf_spec CS hq L xs).run

end Leaf

/-! ### The complete selection circuit -/

section Complete

variable (CS : CompiledSelect) {q : ℕ} (hq : 4095 ≤ q) {b' k : ℕ}

/-- **The selection circuit of Proposition E.1** for the first `2 ^ (k + 1)` programs of the list
`ys`, in groups of `2 ^ (b' + 1)`. -/
noncomputable def selD (b' k : ℕ) (ys : ℕ → FD q) :
    CircuitDesc (BigW q (b' + 1) (k - b') (tmpB CS q (b' + 1)) (k + 1)) :=
  bigD (leafD CS hq) (b' + 1) (k - b') (k + 1) (fam ys k 0)

lemma selD_noCrossDep (ys : ℕ → FD q) : (selD CS hq b' k ys).NoCrossDep :=
  bigD_noCrossDep (leafD_noCrossDep CS hq) _

/-- **The circuit is elementary and selects the program with the index of the label.** -/
theorem selD_spec (hb : b' ≤ k) (ys : ℕ → FD q) : (selD CS hq b' k ys).circ.Elem ∧
    Implements (selD CS hq b' k ys).circ
      (cleanEmb (PS (k + 1) (Fin q ⊕ Fin (Round.concWork q)))
        (Fin (tmp q (Round.concWork q) (b' + 1) (k - b') (tmpB CS q (b' + 1)))))
      (modeSelect fun y => finUnitC (ys (Block.progIdx y))) := by
  have h := bigD_spec (J := k - b') (leafD_noCrossDep CS hq) (b := b' + 1) (L := k + 1) (by omega)
    finUnitC (leafD_spec CS hq) (fam ys k 0)
  have e : (fun y : Bits (Fin (k + 1)) => finUnitC (fam ys k 0 y)) =
      fun y => finUnitC (ys (Block.progIdx y)) := by
    funext y
    simp [fam]
  rwa [e] at h

/-- The same programs and circuits with a larger constant in the bounds. -/
def raiseScheme (S : Precision.ProgScheme) (C' : ℝ) (h : S.C ≤ C') : Precision.ProgScheme where
  C := C'
  one_le_C := S.one_le_C.trans h
  work := S.work
  work_le := fun q => (S.work_le q).trans (mul_le_mul_of_nonneg_right h (by positivity))
  Desc := S.Desc
  unit := S.unit
  unit_mem := S.unit_mem
  exists_desc := S.exists_desc
  select := fun D _ _ hD L xs => by
    obtain ⟨t, cs, hel, himp, h1, h2, h3⟩ := S.select D hD L xs
    refine ⟨t, cs, hel, himp, h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right h (by positivity)
    · exact mul_le_mul_of_nonneg_right h (by positivity)
    · have hlog : 0 < Real.logb 2 (2 + 2 ^ Fintype.card D * 2 ^ L) := by
        have : (0 : ℝ) ≤ 2 ^ Fintype.card D * 2 ^ L := by positivity
        exact Real.logb_pos (by norm_num) (by linarith)
      exact mul_le_mul_of_nonneg_right h (by positivity)

/-- The scheme of Proposition 3.1 with a constant that also covers the selection compiler. -/
noncomputable def schemeOf : Precision.ProgScheme :=
  raiseScheme (Level.KX.toScheme Level.selectFor_KX)
    (max (Level.KX.toScheme Level.selectFor_KX).C (200 * CS.C_sel)) (le_max_left _ _)

lemma schemeOf_work : (schemeOf CS).work = Round.concWork := rfl

lemma schemeOf_C : 200 * CS.C_sel ≤ (schemeOf CS).C := le_max_right _ _

/-- **The costs of the complete selection circuit**: those that Proposition E.1 needs. -/
theorem selD_counts (hb : b' ≤ k) (ys : ℕ → FD q) :
    ((selD CS hq b' k ys).circ.tofCount : ℝ) ≤
        2 ^ (k - b') * tB (schemeOf CS) (Fin q) (b' + 1) + 8 * (2 ^ (k - b') - 1) ∧
      ((tmp q (Round.concWork q) (b' + 1) (k - b') (tmpB CS q (b' + 1)) : ℕ) : ℝ) ≤
        tB (schemeOf CS) (Fin q) (b' + 1) + 2 * ((k - b' : ℕ) : ℝ) ∧
      ((selD CS hq b' k ys).circ.opCount : ℝ) ≤
        2 ^ (k - b') * gB (schemeOf CS) (Fin q) (b' + 1) + 12 * (2 ^ (k - b') - 1) := by
  have hL : k + 1 = b' + 1 + (k - b') := by omega
  obtain ⟨hT, hG⟩ := bsel_counts (tmpB CS q) (fun L F => (leafD CS hq L F).circ) (b' + 1)
    (leafD_tofCount CS hq (b' + 1)) (leafD_opCount CS hq (b' + 1)) (k - b') (k + 1) (fam ys k 0)
    hL.symm
  have hP := persistent_le CS hq (b' + 1) (ys 0)
  have hB := tmpB_le CS (q := q) (b' + 1)
  have hC := CS.one_le_C_sel
  have hC' := schemeOf_C CS
  have hd1 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have hP1 : (1 : ℝ) ≤ 2 ^ (b' + 1) := one_le_pow₀ (by norm_num)
  have hJ1 : (1 : ℝ) ≤ 2 ^ (k - b') := one_le_pow₀ (by norm_num)
  have hXY := Upper.sqrt_le_div_logb hd1 hP1
  have hX1 : (1 : ℝ) ≤ 2 ^ q * Real.sqrt (2 ^ (b' + 1)) :=
    one_le_mul_of_one_le_of_one_le hd1 (Real.one_le_sqrt.2 hP1)
  rw [selD, bigD_tofCount (leafD_noCrossDep CS hq) hL, bigD_opCount (leafD_noCrossDep CS hq) hL,
    tB, gB, Fintype.card_fin]
  unfold tmp
  push_cast at hP ⊢
  generalize (2 : ℝ) ^ q * Real.sqrt (2 ^ (b' + 1)) = X at *
  generalize ((2 : ℝ) ^ q) ^ 2 * 2 ^ (b' + 1) / Real.logb 2 (2 + 2 ^ q * 2 ^ (b' + 1)) = Y at *
  have hY0 : 0 ≤ Y := by linarith
  have hCX : 200 * (CS.C_sel * X) ≤ (schemeOf CS).C * X := by
    have := mul_le_mul_of_nonneg_right hC' (by linarith : (0 : ℝ) ≤ X); linarith
  have hCY : 200 * (CS.C_sel * Y) ≤ (schemeOf CS).C * Y := by
    have := mul_le_mul_of_nonneg_right hC' hY0; linarith
  have hX2 : 1 ≤ CS.C_sel * X := one_le_mul_of_one_le_of_one_le hC hX1
  have hXY' : CS.C_sel * X ≤ 8 * (CS.C_sel * Y) := by
    have := mul_le_mul_of_nonneg_left hXY (by linarith : (0 : ℝ) ≤ CS.C_sel); linarith
  have hCY0 : 0 ≤ CS.C_sel * Y := mul_nonneg (by linarith) hY0
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (by linarith : CS.C_sel * X ≤ (schemeOf CS).C * X)
      (by linarith : (0 : ℝ) ≤ 2 ^ (k - b'))
    linarith
  · linarith
  · have h1 := mul_le_mul_of_nonneg_left hCY (by linarith : (0 : ℝ) ≤ 2 ^ (k - b'))
    have h2 := mul_le_mul_of_nonneg_right hJ1 (by linarith : (0 : ℝ) ≤ 199 * (CS.C_sel * Y))
    linarith

/-- **The bounds of Proposition E.1** for a circuit with the costs of the amplified circuit built
on the complete selection circuit, in groups of `2 ^ bOf N p` programs. -/
theorem trade_bounds_selD {N p : ℕ} (hN : 2 ≤ N) (hp : 1 ≤ p) (hqN : q = Upper.qOf N)
    (hk : k = Upper.kOf p) (hb' : b' + 1 = bOf N p) (ys : ℕ → FD q)
    {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ} (wit : GradedWitness N U ε)
    (htc : wit.tofCount = (Amp.cAmp (selD CS hq b' k ys).circ).tofCount)
    (hoc : wit.circ.opCount = (Amp.cAmp (selD CS hq b' k ys).circ).opCount)
    (hwidth : wit.width = q + (Round.concWork q + (k + 2 + 3)) +
      (tmp q (Round.concWork q) (b' + 1) (k - b') (tmpB CS q (b' + 1)) +
        (k + 4 + (Round.concWork q + k + 4)))) :
    (wit.tofCount : ℝ) ≤ Upper.Kup (schemeOf CS) * (N * Real.sqrt p + p) ∧
      (wit.width : ℝ) ≤ Upper.Kup (schemeOf CS) *
        (min (N * Real.sqrt p) ((N : ℝ) ^ 2) + Real.logb 2 (2 + p)) ∧
      (wit.gateCount : ℝ) ≤ Upper.Kup (schemeOf CS) *
        ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N) + p) := by
  subst hqN hk
  have hb : b' ≤ Upper.kOf p := by have := bOf_le N p; omega
  have hJ : Upper.kOf p + 1 - bOf N p = Upper.kOf p - b' := by omega
  have hc := selD_counts CS hq hb ys
  have hw : (schemeOf CS).work (Fintype.card (Fin (Upper.qOf N))) =
      Round.concWork (Upper.qOf N) := by rw [Fintype.card_fin, schemeOf_work]
  refine trade_bounds_of_data (schemeOf CS) hN hp wit
    ⟨_, (selD CS hq b' (Upper.kOf p) ys).circ.map
      (Sum.map (Sum.map id (Sum.map id (Sum.map id (Fin.cast hw.symm)))) id), ?_, ?_, ?_, ?_,
      wit.prepCount_le_width⟩
  · rw [Circ.tofCount_map, Circ.opCount_map, hJ, ← hb']
    exact hc
  · rw [htc, Amp.tofCount_cAmp, Amp.tofCount_cAmp, Circ.tofCount_map, hw]
  · rw [hoc, Amp.opCount_cAmp, Amp.opCount_cAmp, Circ.opCount_map, hw]
  · rw [hwidth, hw]

end Complete

end Graded.Paper.HighPrecisionMachine
