import GradedSynthesis.Level.WPlan
import GradedSynthesis.Closures.Elementary.PackingFull

/-!
# Packing the matrices for one colour with an inverse-power loss (Lemma 7.2)

At a depth `j < k` of the schedule the `M_j = D_j²/s_j` cells of one colour are divided into
`M = M_j/q_j²` groups of `q_j²` cells, and each group needs `h = (q_j² + 2 q_j) L_{j+1}` matrices,
so the matrix for this colour has to accommodate `Q² = M h` blocks. This file proves Lemma 7.2 for
the scheduled choice of the induced matchings and the routing circuit (`Level.Pub.lev`):

* `one_le_packing_ratio`, `packing_ratio_le`: `1 ≤ R²/Q² ≤ 1 + C_* D_j^{-γ'}` with
  constants `C_*, γ' > 0` that do not depend on `d` or on the depth. For large `D_j` this is the
  bound `R ≤ (1 + O(Q^{-γ})) Q` of Lemma 6.2 with `Q ≥ D_j`. For the bounded values of `D_j` at
  which Lemma 6.2 need not apply, disjoint bins give `R²/Q² ≤ 2h`, which is bounded.
* `coherentCopy_of_tests`: for every bank whose router passes the routing tests, `h` ordered pairs
  of `w`-qubit registers are copied to the endpoints of the selected matching and erased after a
  diagonal phase, with `O(wR)` elementary operations and qubits and `O(R)` control bits.
* `scheduledPackC`: the counted deterministic computation of the graph, the ordering of the edges
  of every matching, the router and all routing settings; `scheduledPackC_cost_le` bounds its cost
  by a polynomial in `M h`.
* `recursive_packing`: Lemma 7.2.
-/

namespace Graded.Paper.ScheduledPacking

open Finset Depth Level Level.Pub Bank BankD Supply Matrix

universe v

/-! ### The number of blocks -/

/-- `Q² = M h = M_j (1 + 2/q_j) L_{j+1}`, the number of blocks for one colour in Section 7.3. -/
theorem blocks_eq {l j : ℕ} (hl : 4095 ≤ l) (hj : j < kk l) :
    (2 : ℝ) ^ ge l j * hv l j = 2 ^ ae l j * (1 + 2 / qq l j) * HH l (j + 1) := by
  have h1 : ((2 ^ ge l j * qq l j ^ 2 : ℕ) : ℝ) = ((2 ^ ae l j : ℕ) : ℝ) := by
    rw [G_mul_qq_sq hl hj.le]
  have hq : (qq l j : ℝ) ≠ 0 := by have := qq_pos l j; positivity
  push_cast at h1
  rw [← h1, hv_eq]
  push_cast
  field_simp
  ring

/-- `0 < Q²`. -/
theorem blocks_pos (l j : ℕ) : (0 : ℝ) < (2 : ℝ) ^ ge l j * hv l j := by
  have := hv_pos l j
  positivity

/-- `D_j ≤ Q`. -/
theorem split_le_sqrt_blocks {l j : ℕ} (hl : 4095 ≤ l) (hj : j < kk l) :
    (2 : ℝ) ^ uu l j ≤ Real.sqrt ((2 : ℝ) ^ ge l j * hv l j) := by
  have h1 : ((2 ^ (2 * uu l j) : ℕ) : ℝ) ≤ ((2 ^ ge l j * hv l j : ℕ) : ℝ) := by
    exact_mod_cast two_pow_le_Gh hl hj
  push_cast at h1
  refine Real.le_sqrt_of_sq_le ?_
  rw [← pow_mul, mul_comm]
  exact h1

/-! ### The packing ratio -/

/-- The exponent `γ'` of the packing loss: the exponent of Lemma 6.2 for `θ = 1/1000`. -/
noncomputable def lossExp : ℝ := sc.γ

/-- The constant `C_*` of the packing loss: `2A + A²` from Lemma 6.2 for large splits, and
`2 h_max D^{γ'}` for the bounded splits that use disjoint bins. -/
noncomputable def lossConst : ℝ :=
  2 * sc.A + sc.A ^ 2 + 2 * hmax * ((2 : ℝ) ^ U₀) ^ sc.γ

theorem lossExp_pos : 0 < lossExp := sc.hγ

theorem lossConst_pos : 0 < lossConst := by
  have := sc.hA
  unfold lossConst
  positivity

/-- **The blocks need `R ≥ Q`**: `1 ≤ R²/Q²` at every depth. -/
theorem one_le_packing_ratio (l j : ℕ) :
    1 ≤ (RR l j : ℝ) ^ 2 / ((2 : ℝ) ^ ge l j * hv l j) := by
  rw [one_le_div (blocks_pos l j)]
  unfold RR lev
  rcases levData_cases (ge l j) (hv l j) with ⟨-, hR1, -⟩ | ⟨-, hR, -⟩
  · exact (Real.sqrt_le_left (Nat.cast_nonneg _)).1 hR1
  · rw [hR]
    have h1 := two_pow_le_bins (ge l j)
    have h2 : 1 ≤ hv l j := hv_pos l j
    have h3 : 2 ^ ge l j * hv l j ≤ (2 ^ binE (ge l j) * hv l j) ^ 2 := by
      calc 2 ^ ge l j * hv l j ≤ 2 ^ binE (ge l j) * 2 ^ binE (ge l j) * (hv l j * hv l j) :=
            Nat.mul_le_mul h1 (Nat.le_mul_of_pos_left _ h2)
        _ = _ := by ring
    exact_mod_cast h3

/-- **The packing loss is an inverse power of `D_j`**: `R²/Q² ≤ 1 + C_* D_j^{-γ'}` at every
depth `j < k`, with constants that depend on neither `d` nor `j`. -/
theorem packing_ratio_le {l j : ℕ} (hl : 4095 ≤ l) (hj : j < kk l) :
    (RR l j : ℝ) ^ 2 / ((2 : ℝ) ^ ge l j * hv l j) ≤
      1 + lossConst * ((2 : ℝ) ^ uu l j) ^ (-lossExp) := by
  have hX := blocks_pos l j
  have hDQ := split_le_sqrt_blocks hl hj
  have hA := sc.hA
  have hγ := sc.hγ
  set X : ℝ := (2 : ℝ) ^ ge l j * hv l j with hXdef
  set D : ℝ := (2 : ℝ) ^ uu l j with hD
  have hD1 : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hD0 : 0 < D := by positivity
  set y : ℝ := D ^ (-sc.γ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hD0 _
  have hy1 : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD1 (by linarith)
  have hconst : 0 ≤ 2 * (hmax : ℝ) * ((2 : ℝ) ^ U₀) ^ sc.γ := by positivity
  rw [div_le_iff₀ hX]
  show _ ≤ (1 + lossConst * y) * X
  unfold RR lev lossConst
  rcases levData_cases (ge l j) (hv l j) with ⟨-, -, hR2, -, -⟩ | ⟨hs, hR, -⟩
  · -- the matchings of Lemma 6.2
    set R : ℝ := ((levData (ge l j) (hv l j)).R : ℝ)
    have hsX : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX.le
    have hyQ : Real.sqrt X ^ (-sc.γ) ≤ y :=
      Real.rpow_le_rpow_of_nonpos hD0 hDQ (by linarith)
    have hRy : R ≤ (1 + sc.A * y) * Real.sqrt X := by
      refine hR2.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      have := mul_le_mul_of_nonneg_left hyQ hA.le
      linarith
    have hsq : R ^ 2 ≤ (1 + sc.A * y) ^ 2 * X := by
      calc R ^ 2 ≤ ((1 + sc.A * y) * Real.sqrt X) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hRy 2
        _ = (1 + sc.A * y) ^ 2 * X := by rw [mul_pow, hsX]
    refine hsq.trans (mul_le_mul_of_nonneg_right ?_ hX.le)
    have h1 : sc.A ^ 2 * (y * y) ≤ sc.A ^ 2 * y :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    have h2 := mul_nonneg hconst hy0.le
    calc (1 + sc.A * y) ^ 2 = 1 + 2 * sc.A * y + sc.A ^ 2 * (y * y) := by ring
      _ ≤ 1 + 2 * sc.A * y + sc.A ^ 2 * y + 2 * hmax * ((2 : ℝ) ^ U₀) ^ sc.γ * y := by linarith
      _ = _ := by ring
  · -- disjoint bins, for bounded `D_j`
    have hu := small_of_not_sharp hl hj hs
    have hh := hv_le_hmax hl hj hu
    have hRsq : ((levData (ge l j) (hv l j)).R : ℝ) ^ 2 ≤ 2 * hv l j * X := by
      have h1 : (levData (ge l j) (hv l j)).R ^ 2 ≤ 2 * hv l j * (2 ^ ge l j * hv l j) := by
        rw [hR]
        exact elemData_R_sq (ge l j) (hv l j)
      have h2 : (((levData (ge l j) (hv l j)).R ^ 2 : ℕ) : ℝ) ≤
          ((2 * hv l j * (2 ^ ge l j * hv l j) : ℕ) : ℝ) := Nat.cast_le.2 h1
      push_cast at h2
      exact h2
    refine hRsq.trans (mul_le_mul_of_nonneg_right ?_ hX.le)
    have hDU : D ^ sc.γ ≤ ((2 : ℝ) ^ U₀) ^ sc.γ :=
      Real.rpow_le_rpow hD0.le (pow_le_pow_right₀ (by norm_num) hu.le) hγ.le
    have hcancel : D ^ sc.γ * y = 1 := by
      rw [hy, ← Real.rpow_add hD0, add_neg_cancel, Real.rpow_zero]
    have h1 : 1 ≤ ((2 : ℝ) ^ U₀) ^ sc.γ * y := by
      rw [← hcancel]
      exact mul_le_mul_of_nonneg_right hDU hy0.le
    have hhr : (hv l j : ℝ) ≤ hmax := by exact_mod_cast hh
    have h2 : 2 * (hv l j : ℝ) ≤ 2 * hmax * (((2 : ℝ) ^ U₀) ^ sc.γ * y) := by
      calc 2 * (hv l j : ℝ) ≤ 2 * hmax * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 0 ≤ (2 * sc.A + sc.A ^ 2) * y := by positivity
    calc 2 * (hv l j : ℝ) ≤ 2 * hmax * (((2 : ℝ) ^ U₀) ^ sc.γ * y) := h2
      _ ≤ 1 + (2 * sc.A + sc.A ^ 2) * y + 2 * hmax * (((2 : ℝ) ^ U₀) ^ sc.γ * y) := by linarith
      _ = _ := by ring

/-! ### Coherent copying for every tested router -/

/-- **Coherent copying along a selected matching.** For register width `w`, the elementary list
`copyPair` copies `h` ordered pairs of `w`-qubit registers into zero registers at the endpoints of
the matching `a`, and its reversal erases the copies after a diagonal phase `Φ`: on inputs with
clean intermediate and bank registers and the routing settings of `a`, the three steps multiply
by the phase of the copied strings. The list has at most `C w R` elementary operations, the
registers at most `C w R + C R` qubits, and there are at most `C R` control bits. -/
def CoherentCopy {R M h : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (rt : Router R h) (C w : ℕ) :
    Prop :=
  (Circ.ofList (copyPair (w := w) rt)).Elem ∧
  (copyPair (w := w) rt).length ≤ C * w * R ∧
  Fintype.card (PairRtW R h w rt.k) ≤ C * w * R + C * R ∧
  Fintype.card ((SwI rt.k ⊕ Fin R × Fin 3) ⊕ (SwI rt.k ⊕ Fin R × Fin 3)) ≤ C * R ∧
  Circ.listOp (copyPair (w := w) rt).reverse * Circ.listOp (copyPair (w := w) rt) = 1 ∧
  ∀ (a : Fin M) (Φ : Bits (Fin R × Fin w) → Bits (Fin R × Fin w) → ℂ)
    {κ : Type v} (E : Matrix (Bits (PairRtW R h w rt.k)) κ ℂ),
    (∀ z k, E z k ≠ 0 → PairGood m rt a z) →
    Circ.listOp (copyPair (w := w) rt).reverse *
        mono id (fun z => Φ (fun p => z (Sum.inl (RtW.bank p.1 p.2)))
          (fun p => z (Sum.inr (RtW.bank p.1 p.2)))) *
        Circ.listOp (copyPair (w := w) rt) * E =
      mono id (fun z => Φ
        (copiedBank (BatchW.lstL m a) (fun j b => z (Sum.inl (RtW.src j b))))
        (copiedBank (BatchW.lstR m a) (fun j b => z (Sum.inr (RtW.src j b))))) * E

/-- The wires of one router. -/
theorem card_RtW (R h w k : ℕ) :
    Fintype.card (RtW R h w k) = R * w + h * w + 2 ^ k + k * 2 ^ k + 3 * R := by
  let e : RtW R h w k ≃
      (Fin R × Fin w) ⊕ ((Fin h × Fin w) ⊕ ((Fin k → Bool) ⊕ (SwI k ⊕ (Fin R × Fin 3)))) :=
    { toFun := fun
        | .bank r b => .inl (r, b)
        | .src j b => .inr (.inl (j, b))
        | .mid p => .inr (.inr (.inl p))
        | .sw s => .inr (.inr (.inr (.inl s)))
        | .en r l => .inr (.inr (.inr (.inr (r, l))))
      invFun := fun
        | .inl (r, b) => .bank r b
        | .inr (.inl (j, b)) => .src j b
        | .inr (.inr (.inl p)) => .mid p
        | .inr (.inr (.inr (.inl s))) => .sw s
        | .inr (.inr (.inr (.inr (r, l)))) => .en r l
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨r, b⟩ | ⟨j, b⟩ | p | s | ⟨r, l⟩ <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, card_SwI]
  ring

/-- **Every router that passes the routing tests of a bank copies coherently**: if its network has
`k 2^k ≤ C₀ R` switches, the cost constant is `12 C₀ + 10` for every register width. -/
theorem coherentCopy_of_tests {R M h C₀ : ℕ} (m : Fin M → Fin h → Fin R × Fin R)
    (hm : IsBank m) (rt : Router R h) (ht : BatchW.Tests m rt) (hR : 1 ≤ R) (hhR : h ≤ R)
    (hk : rt.k * 2 ^ rt.k ≤ C₀ * R) (w : ℕ) :
    CoherentCopy.{v} m rt (12 * C₀ + 10) w := by
  have hinv := Circ.listOp_reverse_mul_self (copyPair (w := w) rt)
    (fun g hg => Gate.isInvol_of_classical (copyPair_classical rt g hg))
  refine ⟨copyPair_elem rt, ?_, ?_, ?_, hinv, ?_⟩
  · simp only [copyPair, List.length_append, List.length_map, rt.length_route]
    have h1 : 2 * h + 6 * (rt.k * 2 ^ rt.k) + 3 * R ≤ (6 * C₀ + 5) * R := by
      have e : (6 * C₀ + 5) * R = 6 * (C₀ * R) + 5 * R := by ring
      omega
    calc w * (2 * h + 6 * (rt.k * 2 ^ rt.k) + 3 * R) +
          w * (2 * h + 6 * (rt.k * 2 ^ rt.k) + 3 * R)
        = 2 * w * (2 * h + 6 * (rt.k * 2 ^ rt.k) + 3 * R) := by ring
      _ ≤ 2 * w * ((6 * C₀ + 5) * R) := Nat.mul_le_mul_left _ h1
      _ = (12 * C₀ + 10) * w * R := by ring
  · simp only [PairRtW, Fintype.card_sum, card_RtW]
    have h2k : 2 ^ rt.k ≤ 1 + rt.k * 2 ^ rt.k := by
      rcases rt.k with _ | k
      · simp
      · have : 2 ^ (k + 1) ≤ (k + 1) * 2 ^ (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have hhw : h * w ≤ R * w := Nat.mul_le_mul_right w hhR
    have e : (12 * C₀ + 10) * w * R + (12 * C₀ + 10) * R =
        10 * (R * w) + 12 * (C₀ * w * R) + 12 * (C₀ * R) + 10 * R := by ring
    rw [e]
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_SwI]
    have e : (12 * C₀ + 10) * R = 12 * (C₀ * R) + 10 * R := by ring
    omega
  · intro a Φ κ E hE
    let fPair : Bits (PairRtW R h w rt.k) → Bits (PairRtW R h w rt.k) :=
      fun z => Sum.elim (rt.routeFn (z ∘ Sum.inl)) (rt.routeFn (z ∘ Sum.inr))
    have hActsL := Circ.ActsAs.map (Sum.inl_injective (β := RtW R h w rt.k))
      (rt.actsAs_route (q := w))
    have hActsR := Circ.ActsAs.map (Sum.inr_injective (α := RtW R h w rt.k))
      (rt.actsAs_route (q := w))
    have hActs : Circ.ActsAs (copyPair (w := w) rt) (PairGood m rt a) fPair := by
      have hActsL' : Circ.ActsAs ((rt.route (q := w)).map (Gate.map Sum.inl))
          (PairGood m rt a) (fun z => Function.extend Sum.inl (rt.routeFn (z ∘ Sum.inl)) z) :=
        hActsL.congr (fun _ hz => hz.1) (fun _ _ => rfl)
      refine (hActsL'.append hActsR ?_).congr (fun _ hz => hz) ?_
      · intro z hz p
        change Function.extend Sum.inl (rt.routeFn (z ∘ Sum.inl)) z (Sum.inr (RtW.mid p)) = false
        rw [Function.extend_apply' _ _ _ (by rintro ⟨x, h⟩; cases h)]
        exact hz.2.1 p
      · intro z hz
        funext v
        cases v with
        | inl x =>
          change Function.extend Sum.inr _ (Function.extend Sum.inl (rt.routeFn (z ∘ Sum.inl)) z)
            (Sum.inl x) = rt.routeFn (z ∘ Sum.inl) x
          rw [Function.extend_apply' _ _ _ (by rintro ⟨y, h⟩; cases h),
            Sum.inl_injective.extend_apply]
        | inr x =>
          change Function.extend Sum.inr
            (rt.routeFn (Function.extend Sum.inl (rt.routeFn (z ∘ Sum.inl)) z ∘ Sum.inr)) _
            (Sum.inr x) = rt.routeFn (z ∘ Sum.inr) x
          rw [Sum.inr_injective.extend_apply]
          have hcomp : Function.extend Sum.inl (rt.routeFn (z ∘ Sum.inl)) z ∘ Sum.inr =
              z ∘ Sum.inr := by
            funext y
            exact Function.extend_apply' _ _ _ (by rintro ⟨u, h⟩; cases h)
          rw [hcomp]
    rw [hActs.conj_diag hinv _ E hE]
    apply Circ.mono_id_mul_congr E
    intro z k hzk
    have hz := hE z k hzk
    have htests := ht a
    have hL : (fun p : Fin R × Fin w => fPair z (Sum.inl (RtW.bank p.1 p.2))) =
        copiedBank (BatchW.lstL m a) (fun j b => z (Sum.inl (RtW.src j b))) := by
      funext ⟨r, b⟩
      change rt.routeFn (z ∘ Sum.inl) (RtW.bank r b) = _
      rw [rt.routeFn_bank_of_zero (z ∘ Sum.inl) (BatchW.lstL m a) (hm.left_inj a) htests.1
        hz.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2.1 r b]
      rfl
    have hR : (fun p : Fin R × Fin w => fPair z (Sum.inr (RtW.bank p.1 p.2))) =
        copiedBank (BatchW.lstR m a) (fun j b => z (Sum.inr (RtW.src j b))) := by
      funext ⟨r, b⟩
      change rt.routeFn (z ∘ Sum.inr) (RtW.bank r b) = _
      rw [rt.routeFn_bank_of_zero (z ∘ Sum.inr) (BatchW.lstR m a) (hm.right_inj a) htests.2
        hz.2.2.2.1 hz.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2 r b]
      rfl
    rw [hL, hR]

/-! ### The deterministic computation of the graph and of the settings -/

section Computation

open Gen Gen.Plan Gen.Bank Exec

/-- **The counted choice of the matchings and the routing for one colour**: the graph as a table
of ordered matchings with its router (the matchings of Lemma 6.2 when the integer tests of its
hypotheses pass, disjoint bins otherwise), then the settings of the routing network for each of
the `M = 2^g` groups. -/
noncomputable def scheduledPackC (g h : ℕ) : Cnt (LevVal × List (List Bool)) := do
  let v ← levDataC sc.q sharpK g h
  let M ← pow2C g
  let as ← Gen.rangeC M
  let ctrls ← mapC (fun a => ancTabR v.R h v.k (mTabR h v.tab) (nbTabR v.nbr) a) as
  pure (v, ctrls)

/-- **The computed graph and router are the scheduled ones.** -/
theorem scheduledPackC_graph (g h : ℕ) :
    LevValSpec (scheduledPackC g h).val.1 (levData g h) :=
  levDataC_spec g h

/-- **The computed settings are those of the routing circuit** for every group. -/
theorem scheduledPackC_settings (g h : ℕ) :
    (scheduledPackC g h).val.2 = (List.finRange (2 ^ g)).map (fun a =>
      tabE (BatchW.AncRole (levData g h).rt.k (levData g h).R)
        (BatchW.ancSet (levData g h).m (levData g h).rt a)) := by
  have hs := levDataC_spec g h
  simp only [scheduledPackC, val_bind, pow2C_val, rangeC_val', mapC_val, val_pure]
  set v := (levDataC sc.q sharpK g h).val
  rw [hs.R_eq, hs.k_eq, ← map_val_finRange (2 ^ g), List.map_map]
  refine List.map_congr_left fun a _ => ?_
  refine ancTabR_val (levData g h).m (levData g h).rt (mTabR h v.tab) (nbTabR v.nbr) ?_ ?_ a
  · intro a t
    simp only [mTabR, val_bind, mulC_val, addN_val, Gen.Bank.nthC_val, hs.tab_eq]
    exact getD_bankTab (levData g h).m a t
  · intro r i
    simp only [nbTabR, Gen.Bank.nthC_val]
    exact hs.nbr_eq r i

/-- The integer tests of the hypotheses of Lemma 6.2 cost a polynomial in `M h`. -/
theorem test_cost_poly (E K : ℕ) (hE : 1 ≤ E) : ∃ C : ℕ, ∀ g h : ℕ,
    (sharpTestC E K g h).cost ≤ C * (2 ^ g * h + 2 ^ g + h + 1) ^ 3 := by
  refine ⟨(2 * E + 7) * (4 * (2 * (2 * E + K + E + 4) + 1) ^ 2), fun g h => ?_⟩
  set N := 2 ^ g * h + 2 ^ g + h + 1 with hN
  set Z := (E * g + 1) + h * (E + 1) + (K + E) + 1 with hZ
  have hp : g < 2 ^ g := Nat.lt_two_pow_self
  have hg : g ≤ N := by rw [hN]; omega
  have hh : h ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hlt : 2 ^ (E * g + 1) * (h + 1) ^ (E + 1) + K + E < 2 ^ Z := by
    have h1 : (h + 1) ^ (E + 1) ≤ 2 ^ (h * (E + 1)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self _
    have h2 : 2 ^ (E * g + 1) * (h + 1) ^ (E + 1) ≤ 2 ^ ((E * g + 1) + h * (E + 1)) := by
      rw [pow_add 2 (E * g + 1)]
      exact Nat.mul_le_mul_left _ h1
    have h3 : K + E < 2 ^ (K + E) := Nat.lt_two_pow_self
    set a := 2 ^ ((E * g + 1) + h * (E + 1)) with ha
    set b := 2 ^ (K + E) with hb
    have ha1 : 1 ≤ a := Nat.one_le_two_pow
    have hb1 : 1 ≤ b := Nat.one_le_two_pow
    have e : 2 ^ Z = a * b * 2 := by rw [hZ, pow_succ, pow_add]
    have h4 : a + b ≤ a * b * 2 := by nlinarith
    omega
  have hcost := sharpTestC_cost_le hE hlt
  have hEg : E * g ≤ E * N := Nat.mul_le_mul_left _ hg
  have hEh : h * (E + 1) ≤ N * (E + 1) := Nat.mul_le_mul_right _ hh
  have hKN : K ≤ K * N := Nat.le_mul_of_pos_right _ hN1
  have hEN : E ≤ E * N := Nat.le_mul_of_pos_right _ hN1
  have hZN : 2 * Z + 1 ≤ (2 * (2 * E + K + E + 4) + 1) * N := by
    have e : (2 * (2 * E + K + E + 4) + 1) * N =
        2 * (E * N) + 2 * (N * (E + 1)) + 2 * (K * N) + 2 * (E * N) + 7 * N := by ring
    rw [e]
    omega
  have hfac : (E + 1) * g + E + 6 ≤ (2 * E + 7) * N := by
    have e1 : (E + 1) * g = E * g + g := by ring
    have e2 : (2 * E + 7) * N = 2 * (E * N) + 7 * N := by ring
    rw [e1, e2]
    omega
  calc (sharpTestC E K g h).cost ≤ ((E + 1) * g + E + 6) * cB Z := hcost
    _ ≤ ((2 * E + 7) * N) * (4 * ((2 * (2 * E + K + E + 4) + 1) * N) ^ 2) := by
        refine Nat.mul_le_mul hfac ?_
        unfold cB
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hZN 2)
    _ = _ := by ring

/-- Computing the number of groups costs at most `100 (M h + 1)³`. -/
theorem pow2C_cost_poly (g h : ℕ) (hh : 1 ≤ h) :
    (pow2C g).cost ≤ 100 * (2 ^ g * h + 1) ^ 3 := by
  have h1 := pow2C_cost_le' (Z := g + 1) g (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self g))
  have hg : g ≤ 2 ^ g * h + 1 := by
    have := Nat.lt_two_pow_self (n := g)
    have := Nat.le_mul_of_pos_right (2 ^ g) hh
    omega
  set N := 2 ^ g * h + 1
  have hN1 : 1 ≤ N := by omega
  calc (pow2C g).cost ≤ g * cB (g + 1) := h1
    _ ≤ N * (4 * (5 * N) ^ 2) := by
        unfold cB
        exact Nat.mul_le_mul hg (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
    _ = 100 * N ^ 3 := by ring

/-- When the tests pass, the computation is the test, twice the number of groups, and the
construction of Lemma 6.2. -/
theorem scheduledPackC_cost_of_sharp {g h : ℕ} (hs : SharpHyp g h) :
    (scheduledPackC g h).cost =
      (sharpHypC sharpK g h).cost + 2 * (pow2C g).cost + (packAllC sc.q (2 ^ g) h).cost := by
  have hc : (sharpHypC sharpK g h).val = true := (sharpHypC_iff g h).2 hs
  have hsv : (searchBankC sc.q (2 ^ g) h).val = some ((sharpBank hs).1, bankTab (sharpBank hs).2) := by
    rw [searchBankC_val, sharpBank_eq hs]; rfl
  simp only [scheduledPackC, packAllC, levDataC, cost_bind, val_bind, hc, if_true, pow2C_val, hsv,
    cost_pure, val_pure]
  ring

/-- **The scheduled choice is found in time polynomial in `M h`**: one polynomial bounds the cost
of the counted computation at every depth `j < k` of every schedule. Below the threshold of
Lemma 6.2 only finitely many pairs `(M, h)` occur. -/
theorem scheduledPackC_cost_le : ∃ C K : ℕ, ∀ l j : ℕ, 4095 ≤ l → j < kk l →
    (scheduledPackC (ge l j) (hv l j)).cost ≤ C * (2 ^ ge l j * hv l j + 1) ^ K := by
  obtain ⟨C₁, hC₁⟩ := test_cost_poly 1000 sharpK (by norm_num)
  obtain ⟨C₂, K₂, hC₂⟩ := packAllC_cost_poly sc.q
  let F : ℕ := (range (2 * U₀ + 1) ×ˢ range (hmax + 1)).sup fun p => (scheduledPackC p.1 p.2).cost
  refine ⟨27 * C₁ + 200 + C₂ + F, 3 + K₂, fun l j hl hj => ?_⟩
  set g := ge l j with hg
  set h := hv l j with hh
  have hh1 : 1 ≤ h := hv_pos l j
  set N := 2 ^ g * h + 1 with hN
  have hN1 : 1 ≤ N := by omega
  have hN3 : N ^ 3 ≤ N ^ (3 + K₂) := Nat.pow_le_pow_right hN1 (by omega)
  have hNK : N ^ K₂ ≤ N ^ (3 + K₂) := Nat.pow_le_pow_right hN1 (by omega)
  have hN0 : 1 ≤ N ^ (3 + K₂) := Nat.one_le_pow _ _ hN1
  by_cases hs : SharpHyp g h
  · rw [scheduledPackC_cost_of_sharp hs]
    have c1 : (sharpHypC sharpK g h).cost ≤ 27 * C₁ * N ^ 3 := by
      have h1 := Nat.le_mul_of_pos_right (2 ^ g) hh1
      have h2 : h ≤ 2 ^ g * h := Nat.le_mul_of_pos_left h (by positivity)
      calc (sharpHypC sharpK g h).cost ≤ C₁ * (2 ^ g * h + 2 ^ g + h + 1) ^ 3 := hC₁ g h
        _ ≤ C₁ * (3 * N) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
        _ = 27 * C₁ * N ^ 3 := by ring
    have c2 := pow2C_cost_poly g h hh1
    have c3 := hC₂ (2 ^ g) h Nat.one_le_two_pow hh1
    rw [← hN] at c2 c3
    have d1 := Nat.mul_le_mul_left (27 * C₁) hN3
    have d2 := Nat.mul_le_mul_left 200 hN3
    have d3 := Nat.mul_le_mul_left C₂ hNK
    have e : (27 * C₁ + 200 + C₂ + F) * N ^ (3 + K₂) = 27 * C₁ * N ^ (3 + K₂) +
        200 * N ^ (3 + K₂) + C₂ * N ^ (3 + K₂) + F * N ^ (3 + K₂) := by ring
    rw [e]
    omega
  · have hu := small_of_not_sharp hl hj hs
    have hhm := hv_le_hmax hl hj hu
    have hgU : g ≤ 2 * U₀ := by
      have : ge l j ≤ 2 * uu l j := by unfold ge ae; omega
      omega
    have hF : (scheduledPackC g h).cost ≤ F :=
      Finset.le_sup (f := fun p : ℕ × ℕ => (scheduledPackC p.1 p.2).cost) (b := (g, h))
        (Finset.mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩)
    calc (scheduledPackC g h).cost ≤ F * 1 := by omega
      _ ≤ (27 * C₁ + 200 + C₂ + F) * N ^ (3 + K₂) := Nat.mul_le_mul (by omega) hN0

/-! ### Lemma 7.2 -/

/-- **Lemma 7.2 (packing the matrices for one colour).** There are constants `C_*, γ' > 0` and
integers `C_copy, C_det, K_det`, independent of `d = 2^l` and of the depth, such that for every
`l ≥ 4095` and every depth `0 ≤ j < k`:

* `q_j²` divides `M_j`; with `M = M_j/q_j²` groups and `h = (q_j² + 2 q_j) L_{j+1}` matrices per
  group, `Q² = M h = M_j (1 + 2/q_j) L_{j+1}`;
* the scheduled matchings `(lev l j).m` are `M` edge-disjoint induced matchings of size `h`
  between `R = RR l j` vertices on each side, with `1 ≤ R²/Q² ≤ 1 + C_* D_j^{-γ'}`;
* the scheduled routing circuit copies the `h` ordered pairs of `w`-qubit registers to the
  endpoints of the selected matching and erases the copies after a diagonal phase, for every `w`,
  with `O(wR)` elementary operations and qubits and `O(R)` control bits;
* the counted deterministic computation `scheduledPackC` returns the graph, the ordering of the
  edges of each matching, the router and the routing settings of all `M` groups, at a cost of at
  most `C_det (M h + 1)^{K_det}` bit operations. -/
theorem recursive_packing :
    ∃ (Cstar γ' : ℝ) (Ccopy Cdet Kdet : ℕ), 0 < Cstar ∧ 0 < γ' ∧
      ∀ l j : ℕ, 4095 ≤ l → j < kk l →
        qq l j ^ 2 ∣ 2 ^ ae l j ∧
        2 ^ ge l j * qq l j ^ 2 = 2 ^ ae l j ∧
        hv l j = (qq l j ^ 2 + 2 * qq l j) * HH l (j + 1) ∧
        (2 : ℝ) ^ ge l j * hv l j = 2 ^ ae l j * (1 + 2 / qq l j) * HH l (j + 1) ∧
        1 ≤ (RR l j : ℝ) ^ 2 / ((2 : ℝ) ^ ge l j * hv l j) ∧
        (RR l j : ℝ) ^ 2 / ((2 : ℝ) ^ ge l j * hv l j) ≤
          1 + Cstar * ((2 : ℝ) ^ uu l j) ^ (-γ') ∧
        IsBank (lev l j).m ∧ BatchW.Tests (lev l j).m (lev l j).rt ∧
        (∀ w : ℕ, CoherentCopy.{v} (lev l j).m (lev l j).rt Ccopy w) ∧
        LevValSpec (scheduledPackC (ge l j) (hv l j)).val.1 (lev l j) ∧
        (scheduledPackC (ge l j) (hv l j)).val.2 = (List.finRange (2 ^ ge l j)).map (fun a =>
          tabE (BatchW.AncRole (lev l j).rt.k (lev l j).R)
            (BatchW.ancSet (lev l j).m (lev l j).rt a)) ∧
        (scheduledPackC (ge l j) (hv l j)).cost ≤ Cdet * (2 ^ ge l j * hv l j + 1) ^ Kdet := by
  obtain ⟨Cdet, Kdet, hcost⟩ := scheduledPackC_cost_le
  refine ⟨lossConst, lossExp, 12 * Crt + 10, Cdet, Kdet, lossConst_pos, lossExp_pos,
    fun l j hl hj => ⟨qq_sq_dvd hl hj.le, G_mul_qq_sq hl hj.le, ?_, blocks_eq hl hj,
      one_le_packing_ratio l j, packing_ratio_le hl hj, (lev l j).hm, (lev l j).hrt, ?_,
      scheduledPackC_graph _ _, scheduledPackC_settings _ _, hcost l j hl hj⟩⟩
  · rw [hv_eq]
    ring
  · exact coherentCopy_of_tests (lev l j).m (lev l j).hm (lev l j).rt (lev l j).hrt
      (RR_pos l j) (hv_le_RR l j) (rt_le hl hj)

end Computation

end Graded.Paper.ScheduledPacking
