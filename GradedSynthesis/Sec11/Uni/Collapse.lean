import GradedSynthesis.Sec11.Uni.Layout

/-!
# Collapse of the label computation, and the Hadamard sandwich over the coins

* `collapse`: computing the label `q(s)` from the coins, applying the label-selected family, and
  uncomputing the label acts on the clean-label subspace as the coin-controlled selection
  `∑_s |s⟩⟨s| ⊗ W_{q(s)}`.
* `sandwich`: with Hadamards on the coins before and after, the block on the zero-coin subspace
  is the uniform average `2^{-P} ∑_s W_{q(s)}`.
-/

open Matrix

namespace Graded

lemma bemb_zeroExt_mul_apply {ι κ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ]
    {f : ι → κ} (hf : Function.Injective f) (A : Matrix (Bits ι) γ ℂ) (z : Bits κ) (x : γ) :
    (bemb (zeroExt f) * A) z x = if z = zeroExt f (z ∘ f) then A (z ∘ f) x else 0 := by
  rw [bemb_mul_apply]
  by_cases h : z = zeroExt f (z ∘ f)
  · rw [if_pos h, Finset.sum_eq_single (z ∘ f)]
    · rw [if_pos h]
    · intro b _ hb
      rw [if_neg]
      intro h'
      apply hb
      rw [h', zeroExt_comp hf]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro h'
    apply h
    rw [h', zeroExt_comp hf]

namespace Layout

variable {k P L a : ℕ}

lemma labelXor_coins (y : Bits (Mid k P L a)) :
    LabelGadget.coins (LabelGadget.labelXor y) = LabelGadget.coins y := rfl

lemma labelXor_involutive :
    Function.Involutive (LabelGadget.labelXor : Bits (Mid k P L a) → Bits (Mid k P L a)) := by
  intro y
  funext v
  rcases v with l | p
  · simp only [LabelGadget.labelXor, labelXor_coins]
    simp
  · rfl

/-- The label update as a permutation of the basis of `Mid`. -/
def lxPerm : Equiv.Perm (Bits (Mid k P L a)) := labelXor_involutive.toPerm _

/-- The label update as an operator. -/
noncomputable def LC : Op (Mid k P L a) := mono (lxPerm : Bits (Mid k P L a) → _) fun _ => 1

lemma LC_eq : (LC : Op (Mid k P L a)) = mono LabelGadget.labelXor fun _ => 1 := rfl

lemma LC_mem_unitaryGroup : (LC : Op (Mid k P L a)) ∈ Matrix.unitaryGroup _ ℂ :=
  mono_equiv_mem_unitaryGroup _ _ (fun _ => by simp)

lemma LC_conjTranspose : (LC : Op (Mid k P L a))ᴴ = LC := by
  rw [LC, conjTranspose_mono_equiv, lxPerm, Function.Involutive.toPerm_symm]
  congr 1
  funext y; simp

/-- Zero-label condition on `Mid`. -/
lemma eq_zeroExt_inr_iff (z : Bits (Mid k P L a)) :
    z = zeroExt (Sum.inr : Pers k P a → Mid k P L a) (z ∘ Sum.inr) ↔ ∀ l, z (.inl l) = false := by
  constructor
  · intro h l
    rw [h]
    exact zeroExt_apply_of_not_mem _ _ (by rintro ⟨p, hp⟩; cases hp)
  · intro h
    funext v
    rcases v with l | p
    · rw [h l]; exact (zeroExt_apply_of_not_mem _ _ (by rintro ⟨p, hp⟩; cases hp)).symm
    · exact (zeroExt_apply_image Sum.inr_injective (z ∘ Sum.inr) p).symm

lemma agreeOff_hFam_iff (z w : Bits (Mid k P L a)) :
    AgreeOff (hFam : (Fin L ⊕ Q k a) → Mid k P L a) z w ↔
      ∀ i : Fin P, z (.inr (.inl i)) = w (.inr (.inl i)) := by
  constructor
  · intro h i
    apply h
    rintro ⟨q, hq⟩
    rcases q with l | q <;> simp [hFam] at hq
  · intro h v hv
    rcases v with l | (i | q)
    · exact absurd ⟨.inl l, rfl⟩ hv
    · exact h i
    · exact absurd ⟨.inr q, rfl⟩ hv

/-- **Collapse.** Label computation, label-selected family and label uncomputation act on the
clean-label subspace as the coin-controlled selection of `W_{q(s)}`. -/
theorem collapse (W : Bits (Fin L) → Op (Q k a)) :
    (LC * liftOp hFam (selectOp W) * LC) * bemb (zeroExt (Sum.inr : Pers k P a → Mid k P L a)) =
      bemb (zeroExt Sum.inr) *
        selectOp (fun s : Bits (Fin P) => W (binEnc L (firstOne P s))) := by
  ext z x
  rw [mul_bemb_apply, LC, mul_mono_apply, mul_one, equiv_mono_mul_apply, one_mul,
    lxPerm, Function.Involutive.toPerm_symm, liftOp_apply hFam_injective,
    bemb_zeroExt_mul_apply Sum.inr_injective]
  simp only [Function.Involutive.coe_toPerm]
  set y := zeroExt (Sum.inr : Pers k P a → Mid k P L a) x with hy
  have hyl : ∀ l, y (.inl l) = false := fun l =>
    zeroExt_apply_of_not_mem _ _ (by rintro ⟨p, hp⟩; cases hp)
  have hyr : ∀ p, y (.inr p) = x p := fun p => zeroExt_apply_image Sum.inr_injective _ p
  have hcy : LabelGadget.coins y = fun i => x (.inl i) := by
    funext i; exact hyr (.inl i)
  have hlx_inr : ∀ (w : Bits (Mid k P L a)) (p : Pers k P a),
      LabelGadget.labelXor w (.inr p) = w (.inr p) := fun _ _ => rfl
  have hlx_inl : ∀ (w : Bits (Mid k P L a)) (l : Fin L),
      LabelGadget.labelXor w (.inl l) =
        xor (w (.inl l)) (Nat.testBit (firstOne P (LabelGadget.coins w)) l) := fun _ _ => rfl
  by_cases hc : ∀ i : Fin P, z (.inr (.inl i)) = x (.inl i)
  · have hcz : LabelGadget.coins z = fun i => x (.inl i) := funext hc
    have hA : AgreeOff hFam (LabelGadget.labelXor z) (LabelGadget.labelXor y) := by
      rw [agreeOff_hFam_iff]
      intro i
      rw [hlx_inr, hlx_inr, hc i, hyr]
    rw [if_pos hA]
    by_cases hl : ∀ l, z (.inl l) = false
    · have hz0 : z = zeroExt Sum.inr (z ∘ Sum.inr) := (eq_zeroExt_inr_iff z).2 hl
      rw [if_pos hz0]
      have hlab : (LabelGadget.labelXor z ∘ hFam) ∘ Sum.inl =
          (LabelGadget.labelXor y ∘ hFam) ∘ Sum.inl := by
        funext l
        simp only [Function.comp_apply, hFam, Sum.elim_inl]
        rw [hlx_inl, hlx_inl, hl, hyl, hcz, hcy]
      have hcoin : (z ∘ Sum.inr) ∘ Sum.inl = (x ∘ Sum.inl) := by
        funext i; exact hc i
      have e1 : (LabelGadget.labelXor z ∘ hFam) ∘ Sum.inl =
          binEnc L (firstOne P ((z ∘ Sum.inr) ∘ Sum.inl)) := by
        funext l
        simp only [Function.comp_apply, hFam, Sum.elim_inl]
        rw [hlx_inl, hl, hcoin, hcz]
        simp [binEnc]
        rfl
      have e2 : (LabelGadget.labelXor z ∘ hFam) ∘ Sum.inr = (z ∘ Sum.inr) ∘ Sum.inr := by
        funext q
        simp only [Function.comp_apply, hFam, Sum.elim_inr]
        rw [hlx_inr]
      have e3 : (LabelGadget.labelXor y ∘ hFam) ∘ Sum.inr = x ∘ Sum.inr := by
        funext q
        simp only [Function.comp_apply, hFam, Sum.elim_inr]
        rw [hlx_inr, hyr]
      simp only [selectOp, Matrix.of_apply]
      rw [if_pos hlab, if_pos hcoin, e1, e2, e3]
    · have hz0 : ¬ z = zeroExt Sum.inr (z ∘ Sum.inr) := fun h => hl ((eq_zeroExt_inr_iff z).1 h)
      rw [if_neg hz0]
      simp only [selectOp, Matrix.of_apply]
      rw [if_neg]
      intro hlab
      apply hl
      intro l
      have := congrFun hlab l
      simp only [Function.comp_apply, hFam, Sum.elim_inl] at this
      rw [hlx_inl, hlx_inl, hyl, hcz, hcy, Bool.false_xor] at this
      generalize (firstOne P fun i => x (Sum.inl i)).testBit ↑l = b at this
      cases hzl : z (Sum.inl l) <;> cases b <;> simp_all
  · have hA : ¬ AgreeOff hFam (LabelGadget.labelXor z) (LabelGadget.labelXor y) := by
      rw [agreeOff_hFam_iff]
      intro h
      apply hc
      intro i
      have := h i
      rw [hlx_inr, hlx_inr, hyr] at this
      exact this
    rw [if_neg hA]
    split_ifs with hz0
    · simp only [selectOp, Matrix.of_apply]
      rw [if_neg]
      intro hcoin
      apply hc
      intro i
      exact congrFun hcoin i
    · rfl

/-! ### The Hadamard sandwich -/

/-- The coin wires of `Pers`. -/
def coinWires : List (Pers k P a) := (List.finRange P).map Sum.inl

lemma coinWires_nodup : (coinWires : List (Pers k P a)).Nodup :=
  (List.nodup_finRange P).map Sum.inl_injective

lemma coinWires_length : (coinWires : List (Pers k P a)).length = P := by simp [coinWires]

lemma not_mem_coinWires_iff (v : Pers k P a) : v ∉ coinWires ↔ ∃ q, v = .inr q := by
  rcases v with i | q
  · simp [coinWires]
  · simp [coinWires]

/-- Hadamards on all coins, as an operator on `Pers`. -/
noncomputable def Hc : Op (Pers k P a) := Circ.listOp (Circ.hLayer coinWires)

lemma Hc_apply_zero_left (u : Bits (Q k a)) (z : Bits (Pers k P a)) :
    (Hc : Op (Pers k P a)) (zeroExt Sum.inr u) z =
      if z ∘ Sum.inr = u then invSqrt2 ^ P else 0 := by
  rw [Hc, Circ.listOp_hLayer_zero_left _ coinWires_nodup]
  · rw [coinWires_length]
    congr 1
    apply propext
    constructor
    · intro h; funext q
      have := h (.inr q) (by rw [not_mem_coinWires_iff]; exact ⟨q, rfl⟩)
      rw [zeroExt_apply_image Sum.inr_injective] at this
      exact this.symm
    · intro h v hv
      rw [not_mem_coinWires_iff] at hv
      obtain ⟨q, rfl⟩ := hv
      rw [zeroExt_apply_image Sum.inr_injective, ← h]; rfl
  · intro w hw
    simp only [coinWires, List.mem_map] at hw
    obtain ⟨i, -, rfl⟩ := hw
    exact zeroExt_apply_of_not_mem _ _ (by rintro ⟨q, hq⟩; cases hq)

lemma Hc_apply_zero_right (v : Bits (Q k a)) (w : Bits (Pers k P a)) :
    (Hc : Op (Pers k P a)) w (zeroExt Sum.inr v) =
      if w ∘ Sum.inr = v then invSqrt2 ^ P else 0 := by
  rw [Hc, Circ.listOp_hLayer_zero_right _ coinWires_nodup]
  · rw [coinWires_length]
    congr 1
    apply propext
    constructor
    · intro h; funext q
      have := h (.inr q) (by rw [not_mem_coinWires_iff]; exact ⟨q, rfl⟩)
      rw [zeroExt_apply_image Sum.inr_injective] at this
      exact this
    · intro h u hu
      rw [not_mem_coinWires_iff] at hu
      obtain ⟨q, rfl⟩ := hu
      rw [zeroExt_apply_image Sum.inr_injective, ← h]; rfl
  · intro u hu
    simp only [coinWires, List.mem_map] at hu
    obtain ⟨i, -, rfl⟩ := hu
    exact zeroExt_apply_of_not_mem _ _ (by rintro ⟨q, hq⟩; cases hq)

/-- Sum over the basis of `Pers = Fin P ⊕ Q`, split into coins and the rest. -/
lemma sum_pers (f : Bits (Pers k P a) → ℂ) :
    ∑ z, f z = ∑ s : Bits (Fin P), ∑ q : Bits (Q k a), f (Sum.elim s q) := by
  rw [← (Equiv.sumArrowEquivProdArrow (Fin P) (Q k a) Bool).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- **The Hadamard sandwich.** On the zero-coin subspace, Hadamards around a coin-controlled
selection give the uniform average of the selected operators. -/
theorem sandwich (Ms : Bits (Fin P) → Op (Q k a)) :
    (bemb (zeroExt (Sum.inr : Q k a → Pers k P a)))ᴴ * (Hc * selectOp Ms * Hc) *
        bemb (zeroExt Sum.inr) = ((1 / 2 : ℂ) ^ P) • ∑ s, Ms s := by
  ext u v
  rw [compress_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul, Hc_apply_zero_left, Hc_apply_zero_right]
  rw [Finset.sum_comm, sum_pers]
  simp_rw [sum_pers]
  simp only [selectOp, Matrix.of_apply, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  apply Finset.sum_congr rfl
  intro s _
  have hc : invSqrt2 ^ P * invSqrt2 ^ P = (1 / 2 : ℂ) ^ P := by
    rw [← mul_pow, invSqrt2_mul_self]
  linear_combination (Ms s u v) * hc

end Layout

end Graded
