import GradedSynthesis.Lower.StabCode
import GradedSynthesis.Lower.GateLower

/-!
# The Toffoli-count lower bound: the main term

Fix a record and a refined outcome of an elementary circuit with at most `T` Toffoli gates per
record, and put `k = ⌈log₂ N⌉`. Apply the path map to the Choi input `[x = (r, 0)]` with `k`
reference wires `r` (`choiIn`). By the contraction theorem the result is
`∑_m ζ^{±m} Ψ(x, r, m)` with a path-sum state `Ψ` and at most `7T` copy wires. Fixing all output
wires except the first `k` data wires leaves a path-sum state on `2k + t` wires (`IsPS.restrict`),
which has a code. So every compressed branch is, up to a scalar, the value of a description in
`TofDesc k T` (`exists_tofDesc`), and `|TofDesc k T| ≤ (7T + 1) 2^{4 (2k + 7T + 1)²} 2^{7T}`.

With the volume bound this gives `T ≥ N √ℓ / 2^{15}` for `N² ℓ ≥ 2^{100}` (`tof_main`).
-/

open Finset

namespace Graded

namespace Lower

/-! ### The Choi input -/

/-- The low `k` binary digits of `x`. -/
def binK (k x : ℕ) : Bits (Fin k) := fun l => Nat.testBit x l

/-- `k` bits on the first `k` of `W` wires, `0` elsewhere. -/
def embK {W k : ℕ} (r : Bits (Fin k)) : Bits (Fin W) :=
  fun w => if h : (w : ℕ) < k then r ⟨w, h⟩ else false

/-- **The Choi input** on `W` wires with `k` reference wires: `[x = (r, 0)]`. -/
noncomputable def choiIn (W k : ℕ) : Bits (Fin W ⊕ Fin k) → ℂ :=
  fun z => if z ∘ Sum.inl = embK (z ∘ Sum.inr) then 1 else 0

lemma isPS_choiIn (W k : ℕ) : IsPS (choiIn W k) := by
  set α : V k → Fin W ⊕ Fin k → ZMod 2 := fun u => Sum.elim
    (fun w : Fin W => if h : (w : ℕ) < k then u ⟨w, h⟩ else 0) u with hαdef
  refine ⟨k, α, fun _ => 0, 1, isAff_pi fun q => ?_, isQ_const 0, fun z => ?_⟩
  · rcases q with w | l
    · by_cases h : (w : ℕ) < k
      · simpa [α, h] using (isAff_id (X := V k)).apply ⟨w, h⟩
      · simpa [α, h] using isAff_const (X := V k) (0 : ZMod 2)
    · simpa [α] using (isAff_id (X := V k)).apply l
  have key : (toZ z = α (toZ (z ∘ Sum.inr))) ↔ z ∘ Sum.inl = embK (z ∘ Sum.inr) := by
    constructor
    · intro h
      funext w
      have := congrFun h (Sum.inl w)
      by_cases hw : (w : ℕ) < k
      · simp only [toZ, α, Sum.elim_inl, hw, dif_pos] at this
        simp only [Function.comp, embK, hw, dif_pos]
        exact bz_injective this
      · simp only [toZ, α, Sum.elim_inl, hw, dif_neg, not_false_eq_true] at this
        simp only [Function.comp, embK, hw, dif_neg, not_false_eq_true]
        exact bz_injective this
    · intro h
      funext q
      rcases q with w | l
      · have := congrFun h w
        by_cases hw : (w : ℕ) < k
        · simp only [Function.comp, embK, hw, dif_pos] at this
          simp [toZ, α, hw, this]
        · simp only [Function.comp, embK, hw, dif_neg, not_false_eq_true] at this
          simp [toZ, α, hw, this, bz]
      · rfl
  rw [one_mul, psum, Finset.sum_eq_single (toZ (z ∘ Sum.inr))]
  · rw [ipow_zero, choiIn]
    exact if_congr key.symm rfl rfl
  · intro u _ hu
    rw [if_neg]
    intro h
    apply hu
    funext l
    exact (congrFun h (Sum.inr l)).symm
  · intro h; exact absurd (Finset.mem_univ _) h

lemma actL_choiIn {W k : ℕ} (M : Op (Fin W)) (y : Bits (Fin W)) (r : Bits (Fin k)) :
    actL M (choiIn W k) (Sum.elim y r) = M y (embK r) := by
  unfold actL choiIn
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-! ### Descriptions -/

/-- **Descriptions of compressed branches** with at most `T` Toffoli gates: the number `t ≤ 7T`
of copy wires, a code of a path-sum state on `2k + t` wires, and the signs of the phases. -/
abbrev TofDesc (k T : ℕ) := Σ t : Fin (7 * T + 1), Code (Fin k ⊕ (Fin k ⊕ Fin t)) × (Fin t → Bool)

/-- The compressed matrix of a description. -/
noncomputable def TofDesc.eval (N : ℕ) {k T : ℕ} (d : TofDesc k T) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun x j => ∑ m : Bits (Fin d.1), zphase d.2.2 m *
    decode d.2.1 (Sum.elim (binK k x) (Sum.elim (binK k j) m))

/-- Copy wires indexed by `Fin t`. -/
lemma transport_fin {κ₁ κ₂ τ : Type} [Fintype κ₁] [Fintype κ₂] [Fintype τ] [DecidableEq τ]
    (Ψ : Bits (κ₁ ⊕ (κ₂ ⊕ τ)) → ℂ) (hΨ : IsPS Ψ) (σ : τ → Bool) :
    ∃ (σ' : Fin (Fintype.card τ) → Bool) (Ψ' : Bits (κ₁ ⊕ (κ₂ ⊕ Fin (Fintype.card τ))) → ℂ),
      IsPS Ψ' ∧ ∀ a b, ∑ m : Bits τ, zphase σ m * Ψ (Sum.elim a (Sum.elim b m)) =
        ∑ m', zphase σ' m' * Ψ' (Sum.elim a (Sum.elim b m')) := by
  set e := Fintype.equivFin τ
  refine ⟨fun l => σ (e.symm l), fun y => Ψ (fun q => y (Sum.map id (Sum.map id e) q)), ?_,
    fun a b => ?_⟩
  · refine (hΨ.pullback (Sum.map id (Sum.map id e.symm)) (Sum.map id (Sum.map id e))
      (fun q => by rcases q with q | q | q <;> simp)).congr fun y => ?_
    rw [if_pos (fun q => by rcases q with q | q | q <;> simp)]
  · refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun m => ?_
    have hz : zphase σ m =
        zphase (fun l => σ (e.symm l)) (Equiv.arrowCongr e (Equiv.refl Bool) m) := by
      unfold zphase
      exact (Equiv.prod_comp e.symm _).symm.trans (by simp)
    rw [hz]
    congr 2
    funext q
    rcases q with q | q | q <;> simp

lemma inBitsW_eq_embK {W n k j : ℕ} (hkn : k ≤ n) (hj : j < 2 ^ k) :
    inBitsW W n j = embK (binK k j) := by
  funext w
  unfold inBitsW embK binK
  by_cases hw : (w : ℕ) < k
  · rw [if_pos (lt_of_lt_of_le hw hkn), dif_pos hw]
  · rw [dif_neg hw]
    split_ifs
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num)
        (by omega)))
    · rfl

/-- **Every compressed branch has a description**, up to a scalar. -/
theorem exists_tofDesc {N : ℕ} (a : AdaptiveCircuit N) (hElem : a.circ.Elem) {T : ℕ}
    (hT : a.circ.tofCount ≤ T) (i : Fin a.circ.recs.length) (v : Bits (a.A ⊕ a.T)) :
    ∃ (d : TofDesc (Nat.clog 2 N) T) (c : ℂ), compressK (a.branch i v) = c • d.eval N ∧
      ∀ z, decode d.2.1 z = 0 ∨ ∃ s, decode d.2.1 z = ipow s := by
  classical
  set k := Nat.clog 2 N
  set W := Circuit.nW a
  have hW : Circuit.nW a ≤ W := le_rfl
  set n := a.n
  have hkn : k ≤ n := clog_le_n a
  have hkW : k ≤ W := le_trans hkn (by simp only [W, Circuit.nW]; omega)
  have hNk : N ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) N
  set p := (Circuit.pathOf a i).map (Step.map (Circuit.wireEmb a W hW))
  have hp : ∀ s ∈ p, s.Elem := by
    intro s hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
    exact (elem_of_mem_cpaths hElem _ (Circuit.pathOf_mem a i) s₀ hs₀).map
      (Circuit.wireEmb_injective a W hW)
  have htof : (p.map Step.tof).sum ≤ T := by
    have : p.map Step.tof = (Circuit.pathOf a i).map Step.tof := by
      simp only [p, List.map_map]
      congr 1
      funext s
      exact Step.tof_map _ s
    rw [this]
    exact (tof_le_tofCount a.circ _ (Circuit.pathOf_mem a i)).trans hT
  obtain ⟨τ, _, _, σ, Ψ, hcard, hΨ, hrel⟩ := core_elem p hp (choiIn W k) (isPS_choiIn W k)
  -- fix the output wires other than the first `k`
  set v' := Circuit.outV a W hW v
  set jmap : Fin k ⊕ (Fin k ⊕ τ) → Fin W ⊕ (Fin k ⊕ τ) := Sum.map (Fin.castLE hkW) id
  have hj : Function.Injective jmap :=
    Function.Injective.sumMap (Fin.castLE_injective hkW) Function.injective_id
  set vfix : Bits (Fin W ⊕ (Fin k ⊕ τ)) := Sum.elim (outBits W n v' 0) fun _ => false
  have hext : ∀ x : Fin N, ∀ rest : Bits (Fin k ⊕ τ),
      Function.extend jmap (Sum.elim (binK k x) rest) vfix =
        Sum.elim (outBits W n v' x) rest := by
    intro x rest
    funext q
    rcases q with w | q
    · by_cases hw : (w : ℕ) < k
      · have e : (Sum.inl w : Fin W ⊕ (Fin k ⊕ τ)) = jmap (Sum.inl ⟨w, hw⟩) := by
          simp [jmap, Fin.castLE]
        rw [e, hj.extend_apply]
        simp only [Sum.elim_inl, jmap, Sum.map_inl, binK, outBits, Fin.val_castLE]
        rw [if_pos (lt_of_lt_of_le hw hkn)]
      · rw [Function.extend_apply' _ _ _ (by
          rintro ⟨q', hq'⟩
          rcases q' with l | q'
          · simp only [jmap, Sum.map_inl, Sum.inl.injEq] at hq'
            exact hw (by rw [← hq']; simp)
          · simp [jmap] at hq')]
        simp only [vfix, Sum.elim_inl, outBits]
        split_ifs
        · rw [Nat.testBit_lt_two_pow (by positivity : 0 < 2 ^ (w : ℕ)),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_lt_of_le x.2 hNk)
              (Nat.pow_le_pow_right (by norm_num) (by omega)))]
        · rfl
    · have e : (Sum.inr q : Fin W ⊕ (Fin k ⊕ τ)) = jmap (Sum.inr q) := rfl
      rw [e, hj.extend_apply]
      rfl
  have hΨs := hΨ.restrict jmap hj vfix
  obtain ⟨σ', Ψ', hΨ', htr⟩ := transport_fin (κ₁ := Fin k) (κ₂ := Fin k) _ hΨs σ
  obtain ⟨d, c, hd, hvals⟩ := hΨ'.exists_code
  have ht : Fintype.card τ < 7 * T + 1 := by omega
  refine ⟨⟨⟨Fintype.card τ, ht⟩, d, σ'⟩, c, ?_, hvals⟩
  ext x j
  have hxj : compressK (a.branch i v) x j = evalPath p (outBits W n v' x) (embK (binK k j)) := by
    rw [Circuit.compressK_branch_eq a W hW i v, evalD, Matrix.of_apply,
      inBitsW_eq_embK hkn (lt_of_lt_of_le j.2 hNk)]
  rw [hxj, ← actL_choiIn (evalPath p) (outBits W n v' x) (binK k j), hrel, Matrix.smul_apply,
    smul_eq_mul, TofDesc.eval, Matrix.of_apply]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [Finset.mul_sum]
  have e1 : ∀ m : Bits τ, Ψ (Sum.elim (outBits W n v' x) (Sum.elim (binK k j) m)) =
      Ψ (Function.extend jmap (Sum.elim (binK k x) (Sum.elim (binK k j) m)) vfix) := by
    intro m; rw [hext]
  simp_rw [e1]
  rw [htr]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hd]
  ring

/-- **The number of descriptions.** -/
theorem card_tofDesc_le (k T : ℕ) :
    Fintype.card (TofDesc k T) ≤
      (7 * T + 1) * (2 ^ (4 * (2 * k + 7 * T + 1) ^ 2) * 2 ^ (7 * T)) := by
  rw [Fintype.card_sigma]
  have hterm : ∀ t : Fin (7 * T + 1), Fintype.card (Code (Fin k ⊕ (Fin k ⊕ Fin t)) ×
      (Fin t → Bool)) ≤ 2 ^ (4 * (2 * k + 7 * T + 1) ^ 2) * 2 ^ (7 * T) := by
    intro t
    have ht : (t : ℕ) ≤ 7 * T := by have := t.2; omega
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    refine Nat.mul_le_mul ((card_code_le _).trans (Nat.pow_le_pow_right (by norm_num) ?_))
      (Nat.pow_le_pow_right (by norm_num) ht)
    simp only [Fintype.card_sum, Fintype.card_fin]
    have : k + (k + (t : ℕ)) + 1 ≤ 2 * k + 7 * T + 1 := by omega
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left this 2)
  calc ∑ t : Fin (7 * T + 1), Fintype.card (Code (Fin k ⊕ (Fin k ⊕ Fin t)) × (Fin t → Bool))
      ≤ ∑ _t : Fin (7 * T + 1), 2 ^ (4 * (2 * k + 7 * T + 1) ^ 2) * 2 ^ (7 * T) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = _ := by simp

/-! ### The volume bound and the arithmetic -/

/-- **The count of descriptions** is at least the volume bound. -/
theorem tof_card_bound {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε) (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε)
    (T : ℕ) (hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tofCount ≤ T) :
    (2 : ℝ) ^ (1 / 2 ^ 18 * (N : ℝ) ^ 2 * ell ε) ≤
      (((7 * T + 1) * (2 ^ (4 * (2 * Nat.clog 2 N + 7 * T + 1) ^ 2) * 2 ^ (7 * T)) : ℕ) : ℝ) := by
  refine (volume_of_desc hN hε0 hε1 hL (TofDesc.eval (k := Nat.clog 2 N) (T := T) N)
    fun U hU => ?_).trans (by exact_mod_cast card_tofDesc_le _ _)
  obtain ⟨hElem, hApprox⟩ := hF U hU
  obtain ⟨i, v, hK0, hK⟩ := exists_serving_branch (by omega) (by linarith) (F U) hU hApprox
  obtain ⟨d, c, hd, -⟩ := exists_tofDesc (F U) hElem (hT U hU) i v
  have hc : c ≠ 0 := by
    intro h0; apply hK0; rw [hd, h0, zero_smul]
  refine ⟨d, fun h0 => hK0 (by rw [hd, h0, smul_zero]), ?_⟩
  have e : d.eval N = c⁻¹ • compressK ((F U).branch i v) := by
    rw [hd, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [e]
  exact serves_smul hK c⁻¹

/-- `⌈log₂ N⌉ ≤ 4 √N`. -/
lemma clog_le_four_sqrt {N : ℕ} (hN : 2 ≤ N) : (Nat.clog 2 N : ℝ) ≤ 4 * Real.sqrt N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hs1 : 1 ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
  set k := Nat.clog 2 N
  have hlt : 2 ^ (k - 1) < N := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (by omega : 1 < N)
    simpa [Nat.pred_eq_sub_one] using this
  have hlt' : ((2 : ℝ) ^ (k - 1)) ≤ N := by exact_mod_cast hlt.le
  have h1 : ((k - 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt N := by
    have h := logb_two_le_three_sqrt (y := (2 : ℝ) ^ (k - 1)) (one_le_pow₀ (by norm_num))
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    exact h.trans (by gcongr)
  have h2 : (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) + 1 := by
    have : k ≤ (k - 1) + 1 := by omega
    exact_mod_cast this
  linarith

/-- **The arithmetic of the main term.** -/
theorem tof_arith {N k T : ℕ} {ℓ : ℝ} (hN : 2 ≤ N) (hℓ1 : 1 ≤ ℓ)
    (hk : (k : ℝ) ≤ 4 * Real.sqrt N) (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ℓ)
    (hcard : (2 : ℝ) ^ (1 / 2 ^ 18 * (N : ℝ) ^ 2 * ℓ) ≤
      (((7 * T + 1) * (2 ^ (4 * (2 * k + 7 * T + 1) ^ 2) * 2 ^ (7 * T)) : ℕ) : ℝ)) :
    (N : ℝ) * Real.sqrt ℓ / 2 ^ 15 ≤ T := by
  set X := 2 * k + 7 * T + 1 with hX
  -- the count is at most `2^{6 X²}`
  have hnat : (7 * T + 1) * (2 ^ (4 * X ^ 2) * 2 ^ (7 * T)) ≤ 2 ^ (6 * X ^ 2) := by
    have h1 : 7 * T + 1 ≤ 2 ^ X := (Nat.lt_two_pow_self).le.trans'
      (by omega : 7 * T + 1 ≤ X)
    have h2 : 2 ^ (7 * T) ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hX1 : 1 ≤ X := by omega
    calc (7 * T + 1) * (2 ^ (4 * X ^ 2) * 2 ^ (7 * T)) ≤ 2 ^ X * (2 ^ (4 * X ^ 2) * 2 ^ X) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
      _ = 2 ^ (4 * X ^ 2 + 2 * X) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (6 * X ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hcard' : (2 : ℝ) ^ (1 / 2 ^ 18 * (N : ℝ) ^ 2 * ℓ) ≤ (2 : ℝ) ^ ((6 * X ^ 2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact hcard.trans (by exact_mod_cast hnat)
  have hexp := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 hcard'
  push_cast at hexp
  -- hence `N √ℓ ≤ 1255 X`
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hsℓ : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt ℓ := Real.sqrt_nonneg ℓ
  have hX0 : (0 : ℝ) ≤ X := by positivity
  have hmain : (N : ℝ) * Real.sqrt ℓ ≤ 1255 * X := by
    have hsq : ((N : ℝ) * Real.sqrt ℓ) ^ 2 ≤ (1255 * (X : ℝ)) ^ 2 := by
      rw [mul_pow, hsℓ, mul_pow]
      have : (N : ℝ) ^ 2 * ℓ ≤ 6 * 2 ^ 18 * (X : ℝ) ^ 2 := by
        have := hexp
        rw [show 1 / (2 : ℝ) ^ 18 * (N : ℝ) ^ 2 * ℓ = (N : ℝ) ^ 2 * ℓ / 2 ^ 18 by ring,
          div_le_iff₀ (by positivity)] at this
        linarith
      nlinarith [sq_nonneg (X : ℝ)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  -- the reference wires are negligible: `2k + 1 ≤ 9 √N ≤ N √ℓ / 2510`
  have hsN : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hsN2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  have hNℓ : (2 : ℝ) ^ 50 ≤ N * ℓ := by
    have h1 : (N : ℝ) ^ 2 * ℓ ≤ (N * ℓ) ^ 2 := by nlinarith
    have h2 : ((2 : ℝ) ^ 50) ^ 2 ≤ (N * ℓ) ^ 2 := by
      calc ((2 : ℝ) ^ 50) ^ 2 = 2 ^ 100 := by norm_num
        _ ≤ _ := hL
        _ ≤ _ := h1
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2
  have hroot : (22590 : ℝ) ≤ Real.sqrt N * Real.sqrt ℓ := by
    rw [← Real.sqrt_mul (by linarith)]
    rw [show (22590 : ℝ) = Real.sqrt (22590 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num) hNℓ)
  have hsmall : 2 * (k : ℝ) + 1 ≤ (N : ℝ) * Real.sqrt ℓ / 2510 := by
    have hNs : (N : ℝ) * Real.sqrt ℓ = Real.sqrt N * (Real.sqrt N * Real.sqrt ℓ) := by
      rw [← mul_assoc, ← sq, hsN2]
    rw [hNs, le_div_iff₀ (by norm_num)]
    nlinarith
  have hXdef : (X : ℝ) = 2 * k + 7 * T + 1 := by rw [hX]; push_cast; ring
  rw [hXdef] at hmain
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

/-- **The Toffoli-count lower bound, main term**: `T ≥ N √ℓ / 2^{15}`. -/
theorem tof_main {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε) (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε)
    (T : ℕ) (hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tofCount ≤ T) :
    (N : ℝ) * Real.sqrt (ell ε) / 2 ^ 15 ≤ T :=
  tof_arith hN (one_le_ell hε0 hε1) (clog_le_four_sqrt hN) hL
    (tof_card_bound hN hε0 hε1 (le_trans (by norm_num) hL) F hF T hT)

end Lower

end Graded
