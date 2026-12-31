import GradedSynthesis.Sec4.Dimensions
import GradedSynthesis.Precision.Scale
import GradedSynthesis.Analysis.RootTest
import GradedSynthesis.Semantics.Elementary
import GradedSynthesis.Precision.Batch

/-!
# Regression cases

* **Schedule at `n = 32768`** (`l = 32767`, Section 5.3): `L = 16055`, `k = 8`, the leaf exponent is
  `75`, the last two split exponents are `u₇ = 8059` and `u₈ = 16637`, with colour exponents
  `f₇ = 5189` and `f₈ = 10704`. The integer gap `20 (f_j + f_{j+1}) ≤ 39 u_j + 1640` fails there
  (`gap_weak_fails_32768`: it would say `317860 ≤ 315941`), while `Depth.gap` gives
  `1400 (f_j + f_{j+1}) ≤ 2781 u_j + 25200` from the proved ratio bound (`gap_32768`).
* **Amplification** (Lemma 9.2) at `r = 11` and `r = 3217` (including `amp_r3217`), with the
  scalar `−1` per pair of reflections included in `OddAmp.oddAmp`.
* **Precision budget at `p = 1`** with `P = 4`, the least power of two at least `p + 3`: equality
  `4 (4ρ + 2^{−P}) = (3/4) 2^{−p}` (`budget_p1`).
* **Root test**: acceptance at the boundary `c/4` and strictly between `7c/40` and `c/4`
  (`Analysis/RootTest.lean`: `root_accepts_boundary`, `exists_between_accepted`).
* **Mixed records** (`mixedCirc`): measure one qubit, then one Toffoli on outcome `0` and two `X`
  gates on outcome `1`. The circuit is elementary with `tofCount = 1` and `opCount = 3`, before
  the preparation of its qubits: the two counters attain their maxima on different records.
* **Two-coin preparation at `p = 1`** (Section 9.2): `P = 4`, two leaves, one index bit
  (`kOf_one`); the leaf amplitudes `1/2` and `1/4` for every nonzero coin string and the all-zero
  amplitude `1/4` (`two_coin_p1_leaf0`, `two_coin_p1_leaf1`, `two_coin_p1_zero`); `58` gates,
  `16` of them Toffolis, by direct evaluation of the gate list (`prep_one_length`,
  `prep_one_tof`).
* **Label width crossing a power of two**: `p = 5` gives `P = 8` and `p = 6` gives `P = 16`
  (`kOf_five`, `kOf_six`), with `10` and `12` wires for the two-coin circuit and gate counts
  `134` and `286` (`40` and `88` Toffolis) by direct evaluation, matching `opCount_prep` and
  `tofCount_prep`.
* **The `z = 00` branch on an arbitrary index** (`SF_zero_branch`): with both coins and both
  modes zero, the selection `S` flips the failure flag and is the identity on everything else,
  whatever the index (in particular a nonzero one) and the data.
* **Label independence** (`select_label_independent`): every record of the selection circuit
  given by the interface acts on every mode and every program label as one common scalar times the
  selected program, its adjoint or the identity.
* **Batching on either side of `P = d²`** (Appendix E, Eqs. (E15)–(E17)): at `N = 2`, `p = 1` the batch width
  is the full label width `2` (`bOf_two_one`, with `q = 4095`, `qOf_two`); below `P = d²` there is
  one batch (`batches_below`), above it there are at least two batches of `d²` programs whose
  number times `d²` is `P` (`batches_above`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Regression

open Depth

lemma LL_32767 : LL 32767 = 16055 := by norm_num [LL]

lemma kk_32767 : kk 32767 = 8 := by
  rw [kk, LL_32767]
  exact (Nat.log_eq_iff (Or.inl (by norm_num))).2 ⟨by norm_num, by norm_num⟩

lemma bexp_32767 : bexp 32767 = 75 := by
  rw [bexp, show (32767 + 1) ^ 5 = 2 ^ 75 by norm_num]
  exact Nat.clog_pow 2 75 (by norm_num)

lemma uu_32767_7 : uu 32767 7 = 8059 := by
  simp only [uu, pre, kk_32767, LL_32767]
  norm_num

lemma uu_32767_8 : uu 32767 8 = 16637 := by
  simp only [uu, kk_32767, LL_32767, bexp_32767]
  norm_num

lemma ff_8059 : ff 8059 = 5189 := by norm_num [ff]

lemma ff_16637 : ff 16637 = 10704 := by norm_num [ff]

/-- The weaker integer gap fails at `n = 32768`. -/
theorem gap_weak_fails_32768 :
    ¬ 20 * (ff (uu 32767 7) + ff (uu 32767 8)) ≤ 39 * uu 32767 7 + 1640 := by
  rw [uu_32767_7, uu_32767_8, ff_8059, ff_16637]
  norm_num

/-- The gap used by the estimates holds at `n = 32768`, from the proved ratio bounds. -/
theorem gap_32768 :
    1400 * (ff (uu 32767 7) + ff (uu 32767 8)) ≤ 2781 * uu 32767 7 + 25200 :=
  gap ((ratios (l := 32767) (by norm_num)).hi 7 (by rw [kk_32767]; norm_num))

/-- The numbers of `gap_32768`: `22250200 ≤ 22437279`. -/
theorem gap_32768_values :
    1400 * (ff (uu 32767 7) + ff (uu 32767 8)) = 22250200 ∧
      2781 * uu 32767 7 + 25200 = 22437279 := by
  rw [uu_32767_7, uu_32767_8, ff_8059, ff_16637]
  norm_num

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- **Lemma 9.2 at `r = 11`**. -/
theorem amp_r11 {V : Matrix m m ℂ} (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1)
    {J : Matrix m k ℂ} (hJ : Jᴴ * J = 1) {U : Matrix k k ℂ} (hU1 : Uᴴ * U = 1)
    (hU2 : U * Uᴴ = 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hF : ‖Jᴴ * V * J - (Real.sin (Real.pi / (2 * (2 * (5 : ℕ) + 1))) : ℂ) • U‖ ≤
      Real.sin (Real.pi / (2 * (2 * (5 : ℕ) + 1))) * δ) :
    ‖OddAmp.oddAmp 5 V J * J - J * U‖ ≤ 2 * δ ∧
      DiamondLE (OddAmp.oddAmp 5 V J * J) (J * U) (4 * δ) :=
  ⟨OddAmp.oddAmp_close hV1 hV2 hJ hU1 hU2 (by norm_num) hδ0 hδ1 hF,
    OddAmp.oddAmp_diamond hV1 hV2 hJ hU1 hU2 (by norm_num) hδ0 hδ1 hF⟩

/-- **Lemma 9.2 at `r = 3217`**. -/
theorem amp_r3217 {V : Matrix m m ℂ} (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1)
    {J : Matrix m k ℂ} (hJ : Jᴴ * J = 1) {U : Matrix k k ℂ} (hU1 : Uᴴ * U = 1)
    (hU2 : U * Uᴴ = 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hF : ‖Jᴴ * V * J - (Precision.sAmp : ℂ) • U‖ ≤ Precision.sAmp * δ) :
    ‖OddAmp.oddAmp 1608 V J * J - J * U‖ ≤ 2 * δ ∧
      DiamondLE (OddAmp.oddAmp 1608 V J * J) (J * U) (4 * δ) :=
  ⟨OddAmp.oddAmp_close hV1 hV2 hJ hU1 hU2 (by norm_num) hδ0 hδ1 hF,
    OddAmp.oddAmp_diamond hV1 hV2 hJ hU1 hU2 (by norm_num) hδ0 hδ1 hF⟩

/-- **The precision budget at `p = 1`**, with `P = 4`: equality. -/
theorem budget_p1 : 4 * (4 * (2⁻¹ : ℝ) ^ (1 + 6) + (2⁻¹ : ℝ) ^ 4) = 3 / 4 * (2⁻¹ : ℝ) ^ 1 := by
  norm_num

/-- **Mixed records**: measure wire `0`; on outcome `0` apply one Toffoli, on outcome `1` two
`X` gates. -/
def mixedCirc : Circ (Fin 4) :=
  Circ.meas 0 (Circ.gate (Gate.toffoli 1 2 3) Circ.stop)
    (Circ.gate (Gate.x 1) (Circ.gate (Gate.x 1) Circ.stop))

theorem mixedCirc_elem : mixedCirc.Elem := by
  simp only [mixedCirc, Circ.Elem, Gate.Elem]
  decide

/-- The Toffoli count is the maximum over records, attained on outcome `0`. -/
theorem mixedCirc_tofCount : mixedCirc.tofCount = 1 := rfl

/-- One measurement and the two `X` gates of outcome `1`. -/
theorem mixedCirc_opCount : mixedCirc.opCount = 3 := rfl

/-! ### The two-coin preparation, the `z = 00` branch and label independence (Section 9.2) -/

section TwoCoin

open Coins Block Upper Precision

/-- At `p = 1`: `P = 4`, so two leaves and one index bit. -/
lemma kOf_one : kOf 1 = 1 := by decide

lemma P_one : 2 ^ (kOf 1 + 1) = 4 := by rw [kOf_one]; norm_num

/-- The label width changes at a power of two: `p + 3 = 8` gives `P = 8`, `p + 3 = 9` gives
`P = 16`. -/
lemma kOf_five : kOf 5 = 2 := by decide

lemma kOf_six : kOf 6 = 3 := by decide

lemma P_five : 2 ^ (kOf 5 + 1) = 8 := by rw [kOf_five]; norm_num

lemma P_six : 2 ^ (kOf 6 + 1) = 16 := by rw [kOf_six]; norm_num

lemma wires_five : Fintype.card (CW (kOf 5)) = 10 := by rw [card_CW, kOf_five]

lemma wires_six : Fintype.card (CW (kOf 6)) = 12 := by rw [card_CW, kOf_six]

/-- Direct evaluation of the gate list at `p = 1`. -/
lemma prep_one_length : (prep 1).length = 58 := by decide

lemma prep_one_tof : (Circ.ofList (prep 1)).tofCount = 16 := by decide

set_option maxRecDepth 20000 in
/-- Direct evaluation at `p = 5` (`k = 2`). -/
lemma prep_five_length : (prep (kOf 5)).length = 134 := by rw [kOf_five]; decide

set_option maxRecDepth 20000 in
lemma prep_five_tof : (Circ.ofList (prep (kOf 5))).tofCount = 40 := by rw [kOf_five]; decide

set_option maxRecDepth 20000 in
/-- Direct evaluation at `p = 6` (`k = 3`). -/
lemma prep_six_length : (prep (kOf 6)).length = 286 := by rw [kOf_six]; decide

set_option maxRecDepth 20000 in
lemma prep_six_tof : (Circ.ofList (prep (kOf 6))).tofCount = 88 := by rw [kOf_six]; decide

/-- The closed forms agree with the direct evaluations. -/
example : (Circ.ofList (prep (kOf 6))).opCount + 18 = 38 * 2 ^ kOf 6 := opCount_prep

/-- The all-zero amplitude of the preparation is `2^{−2^k} = 2^{−P/2}`. -/
lemma Rlog_tz (k : ℕ) : Rlog k tz tz = (2⁻¹ : ℂ) ^ (2 ^ k) := by
  have h := Rlog_col (k := k) tz
  rw [show (tz : Bits (Pers k)) = fun _ => false from rfl] at h ⊢
  rw [h, if_pos rfl, Finset.sum_eq_zero, zero_add]
  intro J _
  apply Finset.sum_eq_zero
  intro c _
  rw [if_neg]
  rintro ⟨hc, he⟩
  obtain ⟨c1, c2⟩ := c
  have e0 := congrFun he (Sum.inr 0)
  have e1 := congrFun he (Sum.inr 1)
  simp only [enc, Sum.elim_inr] at e0 e1
  clear h he
  cases c1 <;> cases c2 <;> simp (config := { decide := true }) at hc e0 e1

lemma two_coin_p1_leaf0 {c : Bool × Bool} (hc : (c.1 || c.2) = true) :
    Rlog 1 (enc 0 c) tz = 1 / 2 := by
  rw [Rlog_enc (by norm_num) hc]
  norm_num

lemma two_coin_p1_leaf1 {c : Bool × Bool} (hc : (c.1 || c.2) = true) :
    Rlog 1 (enc 1 c) tz = 1 / 4 := by
  rw [Rlog_enc (by norm_num) hc]
  norm_num

lemma two_coin_p1_zero : Rlog 1 tz tz = 1 / 4 := by
  rw [Rlog_tz]
  norm_num

variable {D : Type} [Fintype D] [DecidableEq D] {w k : ℕ}

omit [Fintype D] [DecidableEq D] in
lemma eq_of_parts {u v : Bits (PB D w k)} (h1 : u (pW (Sum.inr 1)) = v (pW (Sum.inr 1)))
    (hf : u fW = v fW) (hm : modes u = modes v) (hl : labs u = labs v) (hd : dws u = dws v) :
    u = v := by
  have hA : AgreeOff hSel u v := (agreeOff_hSel u v).2 ⟨h1, hf⟩
  have hC : u ∘ hSel = v ∘ hSel := by rw [comp_hSel, comp_hSel, hm, hl, hd]
  funext a
  by_cases ha : a ∈ Set.range (hSel (D := D) (w := w) (k := k))
  · obtain ⟨b, rfl⟩ := ha
    exact congrFun hC b
  · exact hA a ha

/-- **The `z = 00` branch on an arbitrary index** (Section 9.2): with both coins and both modes
zero, `S` flips the failure flag and is the identity on the index, the data, the work and the
modes. -/
theorem SF_zero_branch (W : Bits (Fin (k + 1)) → Op (D ⊕ Fin w)) (y z : Bits (PB D w k))
    (h0 : y (pW (Sum.inr 0)) = false) (h1 : y (pW (Sum.inr 1)) = false)
    (hm0 : y (mW 0) = false) (hm1 : y (mW 1) = false) :
    SF W z y = if z = Function.update y fW (!y fW) then 1 else 0 := by
  have hor : orFn y = y := by
    funext v
    by_cases hv : v = mW 0
    · subst hv
      rw [orFn_m0, h0, h1]
      simp
    · exact orFn_of_ne hv y
  have hfl : flagFn y = Function.update y fW (!y fW) := by
    unfold flagFn
    rw [h0, h1]
    simp
  have hmodes : modes y = offMode := by
    funext m
    fin_cases m
    · simp [modes, hm0, offMode]
    · simp [modes, hm1, offMode]
  rw [SF_apply, hor, Sel_apply, ← hfl]
  by_cases hz : z = flagFn y
  · subst hz
    rw [flagFn_involutive, hor, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, if_pos rfl,
      hmodes, modeOp_off, Matrix.one_apply_eq]
  · rw [if_neg hz]
    have hne : orFn (flagFn z) ≠ y := by
      intro h
      apply hz
      have h2 : flagFn z = y := by
        have := congrArg orFn h
        rwa [orFn_involutive, hor] at this
      rw [← h2, flagFn_involutive]
    by_cases hA : orFn (flagFn z) (pW (Sum.inr 1)) = y (pW (Sum.inr 1)) ∧
        orFn (flagFn z) fW = y fW
    · rw [if_pos hA]
      by_cases hB : modes (orFn (flagFn z)) = modes y ∧ labs (orFn (flagFn z)) = labs y
      · rw [if_pos hB, hB.1, hmodes, modeOp_off, Matrix.one_apply_ne]
        intro hd
        exact hne (eq_of_parts hA.1 hA.2 hB.1 hB.2 hd)
      · rw [if_neg hB]
    · rw [if_neg hA]

/-- **Label independence of the record scalars** for the selection given by the interface: every
measurement record acts on every mode `μ` and every program label `x` as one scalar `γ_h` times
the mode `μ` of the selected program. -/
theorem select_label_independent (S : ProgScheme) (D : Type) [Fintype D] [DecidableEq D]
    (hD : 4095 ≤ Fintype.card D) (L : ℕ) (xs : Bits (Fin L) → S.Desc D) :
    ∃ (t : ℕ) (cs : Circ ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (S.work (Fintype.card D))))) ⊕ Fin t)),
      cs.Elem ∧ ∃ γ : List ℝ, (∀ g ∈ γ, 0 ≤ g) ∧ (γ.map (· ^ 2)).sum = 1 ∧
        List.Forall₂ (fun (Rr : Op ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (S.work (Fintype.card D))))) ⊕
            Fin t)) (g : ℝ) => ∀ (μ : Bits (Fin 2)) (x : Bits (Fin L)),
          Rr * cleanEmb (Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (S.work (Fintype.card D))))) (Fin t) *
              sectorEmb (R := D ⊕ Fin (S.work (Fintype.card D))) μ x =
            (g : ℂ) • (cleanEmb (Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (S.work (Fintype.card D))))) (Fin t) *
              sectorEmb (R := D ⊕ Fin (S.work (Fintype.card D))) μ x * modeOp (S.unit (xs x)) μ))
          cs.recs γ := by
  obtain ⟨t, cs, hel, himp, -⟩ := S.select D hD L xs
  exact ⟨t, cs, hel, records_common himp⟩

end TwoCoin

/-! ### Batching (Appendix E, Eqs. (E15)–(E17)) -/

section Batching

open Upper Batch

lemma qOf_two : qOf 2 = 4095 := by decide

lemma bOf_two_one : bOf 2 1 = 2 := by decide

/-- Below `P = d²`: one batch. -/
lemma batches_below {N p : ℕ} (h : kOf p + 1 ≤ 2 * qOf N) : 2 ^ (kOf p + 1 - bOf N p) = 1 := by
  rw [bOf_of_le h, Nat.sub_self, pow_zero]

/-- Above `P = d²`: at least two batches of `d²` programs, `P / d²` of them. -/
lemma batches_above {N p : ℕ} (h : 2 * qOf N < kOf p + 1) :
    2 ≤ 2 ^ (kOf p + 1 - bOf N p) ∧
      (2 : ℝ) ^ (kOf p + 1 - bOf N p) * ((2 : ℝ) ^ qOf N) ^ 2 = 2 ^ (kOf p + 1) := by
  obtain ⟨hb, he⟩ := bOf_of_lt h
  refine ⟨?_, he⟩
  rw [hb]
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ (kOf p + 1 - 2 * qOf N) := Nat.pow_le_pow_right (by norm_num) (by omega)

end Batching

end Regression

end Graded
