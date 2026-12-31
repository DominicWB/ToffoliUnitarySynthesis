import GradedSynthesis.Prog.Bridge
import GradedSynthesis.Sec2.Fifth
import GradedSynthesis.Sec2.Multi

/-!
# Four scales: the alternatives of Eq. (65) and the scale-`λ` node (Section 4.3)

For a colour piece with a Hermitian unitary `Q` (clean block `2Y`) and a sign `Z` acting on the
data after `Q` (`Z_sec`, commuting with the clean embedding and anticommuting with `Y`):

* `avgOp4 Q Z σ`: the four-branch average of `I, I, iQ` and the fourth operation of Eq. (65) for
  the scale `λ_σ ∈ {1, 2, 1+i, 1-i}`: `X_f`, `iQ`, `-Z Q`, `Z Q`. Its clean block is
  `F = (I + i Y_σ)/2` (`avgOp4_block`) with `Y_σ = Ysc Zd Y σ` equal to `Y`, `2Y`, `Y + i Zd Y`,
  `Y - i Zd Y`: for the graded dilation, `H(λ B)` (`Ysc_cpart_Hd`).
* `piece4_block`: the three-call word `-L S Lᴴ S L` has clean block `P(Y_σ)` (Eq. (59)).
* At a node (`pieceW4`, `tsOp4`, `nodeOp4`): the scale-`λ` node program, with the grade as the
  sector, has clean block `Vᴴ (-i [P(Y_{σ,s-1}) ⋯ P(Y_{σ,0})]₀₁) W` (`nodeOp4_block`), which
  transports to `Vᴴ 𝓕(λ_σ ς [C]) W` (`node_bridge4`).
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace Logical

variable {X : Type*} [Fintype X] [DecidableEq X] {K : Type*} [Fintype K] [DecidableEq K]

/-- The fourth operation of Eq. (65) for the scale index `σ`: `X_f`, `iQ`, `-Z Q`, `Z Q`. -/
noncomputable def fourth (Q Z : Op X) : Fin 4 → Op (Unit ⊕ X)
  | 0 => flagFlip
  | 1 => Complex.I • liftOp Sum.inr Q
  | 2 => -liftOp Sum.inr (Z * Q)
  | 3 => liftOp Sum.inr (Z * Q)

/-- The four branch operators at scale `σ`: `I, I, iQ` and `fourth Q Z σ`. -/
noncomputable def branchOps4 (Q Z : Op X) (σ : Fin 4) (b : Bits (Fin 2)) : Op (Unit ⊕ X) :=
  if b 0 = false then 1
  else if b 1 = false then Complex.I • liftOp Sum.inr Q
  else fourth Q Z σ

/-- The four-branch average `L` at scale `σ`. -/
noncomputable def avgOp4 (Q Z : Op X) (σ : Fin 4) : Op (Fin 2 ⊕ (Unit ⊕ X)) :=
  HcG 2 (Unit ⊕ X) * selectOp (branchOps4 Q Z σ) * HcG 2 (Unit ⊕ X)

/-- The scaled Hermitian matrix `Y_σ`: `Y`, `2Y`, `Y + i Zd Y`, `Y - i Zd Y`. -/
noncomputable def Ysc (Zd Y : Matrix K K ℂ) : Fin 4 → Matrix K K ℂ
  | 0 => Y
  | 1 => (2 : ℂ) • Y
  | 2 => Y + Complex.I • (Zd * Y)
  | 3 => Y - Complex.I • (Zd * Y)

omit [DecidableEq K] in
lemma Ysc_hermitian {Zd Y : Matrix K K ℂ} (hY : Yᴴ = Y) (hZ : Zdᴴ = Zd)
    (hanti : Zd * Y = -(Y * Zd)) (σ : Fin 4) : (Ysc Zd Y σ)ᴴ = Ysc Zd Y σ := by
  have hZY : (Zd * Y)ᴴ = -(Zd * Y) := by
    rw [conjTranspose_mul, hY, hZ, hanti, neg_neg]
  have hI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  have h2 : star (2 : ℂ) = 2 := by simp
  match σ with
  | 0 => exact hY
  | 1 => simp only [Ysc, conjTranspose_smul, hY, h2]
  | 2 => simp only [Ysc, conjTranspose_add, conjTranspose_smul, hY, hZY, hI, smul_neg, neg_smul,
      neg_neg]
  | 3 =>
    simp only [Ysc]
    rw [conjTranspose_sub, conjTranspose_smul, hY, hZY, hI, smul_neg, neg_smul, neg_neg]

omit [DecidableEq K] in
lemma flagCompress_liftZ (Q Z : Op X) (J : Matrix (Bits X) K ℂ) (Zd : Matrix K K ℂ)
    (hZ : Jᴴ * Z = Zd * Jᴴ) :
    Jᴴ * ((fEmb X)ᴴ * liftOp Sum.inr (Z * Q) * fEmb X) * J = Zd * (Jᴴ * Q * J) := by
  rw [flagCompress_lift, ← Matrix.mul_assoc Jᴴ, hZ, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

omit [Fintype K] in
/-- The compression of the four branches, before the scale is chosen. -/
lemma avgOp4_block_gen (Q Z : Op X) (σ : Fin 4) (J : Matrix (Bits X) K ℂ) (hJ : Jᴴ * J = 1) :
    (avgEmb J)ᴴ * avgOp4 Q Z σ * avgEmb J =
      (1 / 2 : ℂ) ^ 2 • (1 + 1 + Complex.I • (Jᴴ * Q * J) +
        Jᴴ * ((fEmb X)ᴴ * fourth Q Z σ * fEmb X) * J) := by
  have hs := sandwichG (P := 2) (R := Unit ⊕ X) (branchOps4 Q Z σ)
  rw [sum_bits_two] at hs
  simp only [branchOps4, Matrix.cons_val_zero, Matrix.cons_val_one,
    if_true, Bool.true_eq_false, if_false] at hs
  have h1 : (avgEmb J)ᴴ * avgOp4 Q Z σ * avgEmb J =
      Jᴴ * ((fEmb X)ᴴ * ((bEmb X)ᴴ * avgOp4 Q Z σ * bEmb X) * fEmb X) * J := by
    simp only [avgEmb, conjTranspose_mul, Matrix.mul_assoc]
  rw [h1]
  unfold avgOp4
  rw [show bEmb X = bemb (zeroExt (Sum.inr : (Unit ⊕ X) → Fin 2 ⊕ (Unit ⊕ X))) from rfl, hs]
  have e : (fEmb X)ᴴ * ((1 / 2 : ℂ) ^ 2 • (1 + 1 + Complex.I • liftOp Sum.inr Q + fourth Q Z σ)) *
      fEmb X = (1 / 2 : ℂ) ^ 2 • (1 + 1 + Complex.I • Q + (fEmb X)ᴴ * fourth Q Z σ * fEmb X) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    rw [flagCompress_lift, flagCompress_one]
  rw [e]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hJ]

/-- **The clean block of the four-branch average at scale `σ`**: `(I + i Y_σ)/2`. -/
theorem avgOp4_block (Q Z : Op X) (σ : Fin 4) (J : Matrix (Bits X) K ℂ) (hJ : Jᴴ * J = 1)
    (Zd Y : Matrix K K ℂ) (hZ : Jᴴ * Z = Zd * Jᴴ) (hQY : Jᴴ * Q * J = (2 : ℂ) • Y) :
    (avgEmb J)ᴴ * avgOp4 Q Z σ * avgEmb J = (1 / 2 : ℂ) • (1 + Complex.I • Ysc Zd Y σ) := by
  rw [avgOp4_block_gen Q Z σ J hJ, hQY]
  have hZQ := flagCompress_liftZ Q Z J Zd hZ
  rw [hQY, Matrix.mul_smul] at hZQ
  have hII : ∀ M : Matrix K K ℂ, Complex.I • (Complex.I • M) = -M := fun M => by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  match σ with
  | 0 =>
    simp only [fourth, Ysc]
    rw [flagCompress_flip, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    module
  | 1 =>
    simp only [fourth, Ysc, Matrix.mul_smul, Matrix.smul_mul, flagCompress_lift, hQY]
    module
  | 2 =>
    simp only [fourth, Ysc, Matrix.mul_neg, Matrix.neg_mul, hZQ, smul_add, hII]
    module
  | 3 =>
    simp only [fourth, Ysc, hZQ, smul_sub, hII]
    module

lemma fourth_mem_unitaryGroup (Q Z : Op X) (hQ : Q ∈ Matrix.unitaryGroup (Bits X) ℂ)
    (hZu : Z ∈ Matrix.unitaryGroup (Bits X) ℂ) (σ : Fin 4) :
    fourth Q Z σ ∈ Matrix.unitaryGroup _ ℂ := by
  have hL : ∀ M : Op X, M ∈ Matrix.unitaryGroup (Bits X) ℂ →
      liftOp (Sum.inr : X → Unit ⊕ X) M ∈ Matrix.unitaryGroup _ ℂ :=
    fun M hM => liftOp_mem_unitaryGroup Sum.inr_injective hM
  have hsc : ∀ (c : ℂ), star c * c = 1 → ∀ M : Op (Unit ⊕ X), M ∈ Matrix.unitaryGroup _ ℂ →
      c • M ∈ Matrix.unitaryGroup _ ℂ := by
    intro c hc M hM
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff).1 hM,
      mul_comm, hc, one_smul]
  have hZQ := hL _ (mul_mem hZu hQ)
  fin_cases σ
  · exact Gate.op_mem_unitaryGroup _
  · exact hsc _ (by rw [Complex.star_def, Complex.conj_I]; ring_nf; rw [Complex.I_sq]; ring) _
      (hL _ hQ)
  · have := hsc (-1) (by norm_num) _ hZQ
    simpa [fourth] using this
  · exact hZQ

lemma avgOp4_mem_unitaryGroup (Q Z : Op X) (hQ : Q ∈ Matrix.unitaryGroup (Bits X) ℂ)
    (hZu : Z ∈ Matrix.unitaryGroup (Bits X) ℂ) (σ : Fin 4) :
    avgOp4 Q Z σ ∈ Matrix.unitaryGroup _ ℂ := by
  unfold avgOp4
  refine mul_mem (mul_mem HcG_mem_unitaryGroup ?_) HcG_mem_unitaryGroup
  apply selectOp_mem_unitaryGroup'
  intro b
  unfold branchOps4
  split_ifs
  · exact one_mem _
  · have hL : liftOp (Sum.inr : X → Unit ⊕ X) Q ∈ Matrix.unitaryGroup _ ℂ :=
      liftOp_mem_unitaryGroup Sum.inr_injective hQ
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← star_eq_conjTranspose,
      (Matrix.mem_unitaryGroup_iff).1 hL]
    rw [show Complex.I * star Complex.I = 1 by
      rw [Complex.star_def, Complex.conj_I]; ring_nf; rw [Complex.I_sq]; ring, one_smul]
  · exact fourth_mem_unitaryGroup Q Z hQ hZu σ

/-- **Eq. (59) at scale `σ`**: the three-call word on the four-branch average has clean block
`P(Y_σ) = (I + i Y_σ)(I - Y_σ²/2)`. -/
theorem piece4_block (Q Z : Op X) (hQ : Q ∈ Matrix.unitaryGroup (Bits X) ℂ)
    (hZu : Z ∈ Matrix.unitaryGroup (Bits X) ℂ) (σ : Fin 4)
    (J : Matrix (Bits X) K ℂ) (hJ : Jᴴ * J = 1) (Zd Y : Matrix K K ℂ) (hY : Yᴴ = Y)
    (hZd : Zdᴴ = Zd) (hanti : Zd * Y = -(Y * Zd)) (hZ : Jᴴ * Z = Zd * Jᴴ)
    (hQY : Jᴴ * Q * J = (2 : ℂ) • Y) :
    (avgEmb J)ᴴ * ampWord (avgOp4 Q Z σ) (avgEmb J) * avgEmb J = Sec2.Pp (Ysc Zd Y σ) := by
  have hU := avgOp4_mem_unitaryGroup Q Z hQ hZu σ
  have hUU := (Matrix.mem_unitaryGroup_iff).1 hU
  have hUU' := (Matrix.mem_unitaryGroup_iff').1 hU
  rw [star_eq_conjTranspose] at hUU hUU'
  rw [ampWord_block _ hUU hUU' _ (avgEmb_isometry J hJ), avgOp4_block Q Z σ J hJ Zd Y hZ hQY]
  exact cubic_identity _ (Ysc_hermitian hY hZd hanti σ)

end Logical

namespace Prog

open Logical

variable {h j : ℕ} {CW CD : Type*} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-! ### The sector sign at a node -/

/-- Pauli `Z` on the sector (the grade) of the selected-child space. -/
noncomputable def ZQ : Op (XQ h j CW CD) := Sec2.sgnM fun z => z gW

/-- Pauli `Z` on the grade of the graded data. -/
noncomputable def ZD : Matrix (Bits (DQ h j CD)) (Bits (DQ h j CD)) ℂ :=
  Sec2.sgnM fun d => d (.inl ())

lemma ZQ_mem_unitaryGroup : (ZQ : Op (XQ h j CW CD)) ∈ Matrix.unitaryGroup _ ℂ :=
  Sec2.sgnM_mem_unitary _

lemma sgnM_conjTranspose' {α : Type*} [Fintype α] [DecidableEq α] (f : α → Bool) :
    (Sec2.sgnM f)ᴴ = Sec2.sgnM f := by
  unfold Sec2.sgnM
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext a
  simp only [Pi.star_apply]
  split_ifs <;> simp

lemma ZD_hermitian : (ZD : Matrix (Bits (DQ h j CD)) (Bits (DQ h j CD)) ℂ)ᴴ = ZD :=
  sgnM_conjTranspose' _

/-- The sector sign commutes with the clean embedding: `Jᴴ Z_sec = Z_D Jᴴ`. -/
lemma Jw_ZQ : (Jw (WQ h j CW) (DQ h j CD))ᴴ * ZQ = ZD * (Jw (WQ h j CW) (DQ h j CD))ᴴ := by
  ext d z
  simp only [ZQ, ZD, Sec2.sgnM, Matrix.mul_diagonal, Matrix.diagonal_mul, Jw,
    conjTranspose_apply, bemb_apply]
  by_cases hz : z = Sum.elim zb d
  · subst hz
    simp [gW]
  · simp [hz]

/-- `Y_t` changes the grade, so it anticommutes with the grade sign. -/
lemma ZD_Ygr (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool) :
    ZD * Ygr U t = -(Ygr U t * ZD) := by
  ext x' x
  simp only [ZD, Sec2.sgnM, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply, Ygr,
    Matrix.of_apply]
  by_cases hx' : x' (.inl ()) = true <;> by_cases hx : x (.inl ()) = true <;>
    simp only [hx, hx', if_true, Bool.true_eq_false, if_false, false_and, and_false, true_and,
      and_true] <;> split_ifs <;> first | (exfalso; assumption) | ring1

/-! ### The scale-`λ` pieces and node -/

/-- **The three-call piece at scale `σ`** for colour `t`, on signal ⊕ graded data. -/
noncomputable def pieceW4 (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool)
    (σ : Fin 4) : Op (WN h j CW ⊕ DQ h j CD) :=
  liftOp eP (ampWord (avgOp4 (QT U t) ZQ σ) (avgEmb (Jw (WQ h j CW) (DQ h j CD))))

variable {U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}

/-- **Eq. (59) at a node**: the clean block of the scale-`σ` piece is `P(Y_{σ,t})`. -/
theorem pieceW4_block (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) (σ : Fin 4) :
    (Jw (WN h j CW) (DQ h j CD))ᴴ * pieceW4 U t σ * Jw (WN h j CW) (DQ h j CD) =
      Sec2.Pp (Ysc ZD (Ygr U t) σ) := by
  unfold pieceW4
  rw [compress_liftOp eP.injective _ _ _ eP_avgEmb]
  exact piece4_block (QT U t) ZQ (QT_mem_unitaryGroup hU t) ZQ_mem_unitaryGroup σ _ Jw_isometry
    ZD (Ygr U t) (Ygr_hermitian hU t) ZD_hermitian (ZD_Ygr U t) Jw_ZQ (QT_block t)

lemma pieceW4_mem_unitaryGroup (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) (σ : Fin 4) : pieceW4 U t σ ∈ Matrix.unitaryGroup _ ℂ := by
  unfold pieceW4
  apply liftOp_mem_unitaryGroup eP.injective
  apply ampWord_mem_unitaryGroup _
    (avgOp4_mem_unitaryGroup _ _ (QT_mem_unitaryGroup hU t) ZQ_mem_unitaryGroup σ)
  exact avgEmb_isometry _ Jw_isometry

/-- The timestamped pieces at scale `σ` in increasing colour order. -/
noncomputable def tsList4 (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (σ : Fin 4) :
    List (Bits (Fin (h + 1)) × Op (WN h j CW ⊕ DQ h j CD)) :=
  ((Sec2.colList h).reverse).map fun t => (kap t, pieceW4 U t σ)

/-- **The timestamp product at scale `σ`** (the ordered product of Section 4.2). -/
noncomputable def tsOp4 (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (σ : Fin 4) :
    Op (NW h j CW CD) :=
  tsProd (tsList4 U σ)

theorem tsOp4_block (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) (σ : Fin 4) :
    (embAt zb (Jw (WN h j CW) (DQ h j CD)))ᴴ * tsOp4 U σ * embAt zb (Jw (WN h j CW) (DQ h j CD)) =
      ((Sec2.colList h).map fun t => Sec2.Pp (Ysc ZD (Ygr U t) σ)).prod := by
  unfold tsOp4
  rw [tsProd_block]
  · rw [tsList4, blockProd_map, List.reverse_reverse]
    congr 1
    apply List.map_congr_left
    intro t _
    exact pieceW4_block hU t σ
  · intro p hp
    simp only [tsList4, List.mem_map] at hp
    obtain ⟨t, -, rfl⟩ := hp
    exact kap_ne_zb t
  · rw [tsList4, List.map_map]
    have : (Prod.fst ∘ fun t => (kap t, pieceW4 U t σ)) = (kap : (Fin h → Bool) → _) := rfl
    rw [this]
    exact (List.nodup_reverse.2 (Sec2.colList_nodup h)).map kap_injective

lemma tsOp4_mem_unitaryGroup (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (σ : Fin 4) : tsOp4 U σ ∈ Matrix.unitaryGroup (Bits (NW h j CW CD)) ℂ := by
  unfold tsOp4
  apply tsProd_mem_unitaryGroup
  · intro p hp
    simp only [tsList4, List.mem_map] at hp
    obtain ⟨t, -, rfl⟩ := hp
    exact kap_ne_zb t
  · intro p hp
    simp only [tsList4, List.mem_map] at hp
    obtain ⟨t, -, rfl⟩ := hp
    exact pieceW4_mem_unitaryGroup hU t σ

/-- **The node program at scale `σ`**: basis change `Wb`, sector one, the timestamped pieces,
the phase `-i` on sector zero and the inverse basis change `Vbᴴ`. -/
noncomputable def nodeOp4 (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (σ : Fin 4)
    (Vb Wb : Op (FW h j ⊕ CD)) : Op (NW h j CW CD) :=
  liftOp dN Vbᴴ * PhG * tsOp4 U σ * XG * liftOp dN Wb

/-- **The clean block of the scale-`σ` node**: `Vbᴴ (-i [P(Y_{σ,s-1}) ⋯ P(Y_{σ,0})]₀₁) Wb`. -/
theorem nodeOp4_block (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) (σ : Fin 4)
    (Vb Wb : Op (FW h j ⊕ CD)) :
    (Jn : Matrix (Bits (NW h j CW CD)) (Bits (FW h j ⊕ CD)) ℂ)ᴴ * nodeOp4 U σ Vb Wb * Jn =
      Vbᴴ * ((-Complex.I) • (G0ᴴ * ((Sec2.colList h).map fun t =>
        Sec2.Pp (Ysc ZD (Ygr U t) σ)).prod * G1)) * Wb := by
  have hts := tsOp4_block (CW := CW) (CD := CD) hU σ
  have a1 := Jn_liftOp_dN (CW := CW) Vbᴴ
  have a2 := liftOp_dN_Jn (CW := CW) Wb
  have hP := Jn_PhG (h := h) (j := j) (CW := CW) (CD := CD)
  have hX := XG_Jn (h := h) (j := j) (CW := CW) (CD := CD)
  have hJ := Jn_eq (h := h) (j := j) (CW := CW) (CD := CD)
  unfold nodeOp4
  simp only [Matrix.mul_assoc]
  rw [a2, ← Matrix.mul_assoc (XG : Op (NW h j CW CD)) Jn Wb, hX]
  rw [← Matrix.mul_assoc ((Jn : Matrix (Bits (NW h j CW CD)) (Bits (FW h j ⊕ CD)) ℂ)ᴴ)
    (liftOp dN Vbᴴ), a1]
  rw [Matrix.mul_assoc Vbᴴ, ← Matrix.mul_assoc
    ((Jn : Matrix (Bits (NW h j CW CD)) (Bits (FW h j ⊕ CD)) ℂ)ᴴ) PhG, hP, hJ, conjTranspose_mul,
    ← hts]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

lemma PhG_mem_unitaryGroup : (PhG : Op (NW h j CW CD)) ∈ Matrix.unitaryGroup _ ℂ := by
  unfold PhG
  have := mono_equiv_mem_unitaryGroup (Equiv.refl (Bits (NW h j CW CD)))
    (fun z => if z gN then 1 else -Complex.I) (fun z => by
      split_ifs
      · simp
      · rw [Complex.star_def, map_neg, Complex.conj_I]; ring_nf; rw [Complex.I_sq]; ring)
  simpa using this

lemma XG_mem_unitaryGroup : (XG : Op (NW h j CW CD)) ∈ Matrix.unitaryGroup _ ℂ := by
  unfold XG
  have := mono_equiv_mem_unitaryGroup (⟨xFun gN, xFun gN, fun z => by
      funext v; simp [xFun, Function.update_apply]; split_ifs <;> simp_all,
    fun z => by funext v; simp [xFun, Function.update_apply]; split_ifs <;> simp_all⟩ :
    Bits (NW h j CW CD) ≃ Bits (NW h j CW CD)) (fun _ => 1) (fun _ => by simp)
  simpa using this

lemma nodeOp4_mem_unitaryGroup (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (σ : Fin 4) {Vb Wb : Op (FW h j ⊕ CD)} (hV : Vb ∈ Matrix.unitaryGroup _ ℂ)
    (hW : Wb ∈ Matrix.unitaryGroup _ ℂ) :
    nodeOp4 U σ Vb Wb ∈ Matrix.unitaryGroup (Bits (NW h j CW CD)) ℂ := by
  unfold nodeOp4
  have hVs : Vbᴴ ∈ Matrix.unitaryGroup (Bits (FW h j ⊕ CD)) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV
  exact mul_mem (mul_mem (mul_mem (mul_mem (liftOp_mem_unitaryGroup dN_injective hVs)
    PhG_mem_unitaryGroup) (tsOp4_mem_unitaryGroup hU σ)) XG_mem_unitaryGroup)
    (liftOp_mem_unitaryGroup dN_injective hW)

end Prog

namespace Prog

open Logical

/-! ### Transport of the scaled pieces -/

/-- The four scales `1, 2, 1+i, 1-i` of Eq. (65). -/
def scl : Fin 4 → ℂ
  | 0 => 1
  | 1 => 2
  | 2 => 1 + Complex.I
  | 3 => 1 - Complex.I

section Scale

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- **The scaled dilations**: with the grade sign `Z = diag(1, -1)`, `Y_σ` of `H(M)` is
`H(λ_σ M)`: `2H(M) = H(2M)` and `H(M) ± i Z H(M) = H((1 ± i) M)`. -/
lemma Ysc_Hd (M : Matrix β β ℂ) (σ : Fin 4) :
    Ysc (Sec2.sgnM Sec2.grade) (Sec2.Hd M) σ = Sec2.Hd (scl σ • M) := by
  match σ with
  | 0 => simp [Ysc, scl]
  | 1 =>
    simp only [Ysc, scl, Sec2.Hd, conjTranspose_smul]
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> simp
  | 2 =>
    simp only [Ysc, scl]
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [Sec2.Hd, Sec2.sgnM, Sec2.grade, Matrix.diagonal_mul] <;> ring
  | 3 =>
    simp only [Ysc, scl]
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [Sec2.Hd, Sec2.sgnM, Sec2.grade, Matrix.diagonal_mul] <;> ring

/-- The colour parts of the scaled dilations. -/
lemma Ysc_cpart_Hd {h : ℕ} (γ : β → Sec2.Col h) (t : Sec2.Col h) (B : Matrix β β ℂ) (σ : Fin 4) :
    Ysc (Sec2.sgnM Sec2.grade) (Sec2.cpart (Sec2.gcol γ) t (Sec2.Hd B)) σ =
      Sec2.cpart (Sec2.gcol γ) t (Sec2.Hd (scl σ • B)) := by
  rw [Sec2.cpart_gcol_Hd, Sec2.cpart_gcol_Hd, Sec2.cpart_smul, Ysc_Hd]

end Scale

section Transport

variable {Y Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

lemma reindexAlg_apply' {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (M : Matrix m m ℂ) : Matrix.reindexAlgEquiv ℂ ℂ e M = Matrix.reindex e e M := rfl

/-- The grade sign transports to `diag(1, -1)` on `Z ⊕ Z`. -/
lemma reindex_gradeSign (e : Bits Y ≃ Z) :
    Matrix.reindexAlgEquiv ℂ ℂ (EG e) (Sec2.sgnM fun d : Bits (Unit ⊕ Y) => d (.inl ())) =
      Sec2.sgnM Sec2.grade := by
  rw [reindexAlg_apply', Matrix.reindex_apply]
  unfold Sec2.sgnM
  rw [Matrix.submatrix_diagonal_equiv]
  congr 1
  funext z
  rcases z with a | a <;> rfl

lemma reindex_Ysc (e : Bits Y ≃ Z) (Yd : Matrix (Bits (Unit ⊕ Y)) (Bits (Unit ⊕ Y)) ℂ)
    (σ : Fin 4) :
    Matrix.reindexAlgEquiv ℂ ℂ (EG e) (Ysc (Sec2.sgnM fun d : Bits (Unit ⊕ Y) => d (.inl ())) Yd σ) =
      Ysc (Sec2.sgnM Sec2.grade) (Matrix.reindexAlgEquiv ℂ ℂ (EG e) Yd) σ := by
  have hZ := reindex_gradeSign (Y := Y) e
  match σ with
  | 0 => rfl
  | 1 => simp only [Ysc, map_smul]
  | 2 => simp only [Ysc, map_add, map_smul, map_mul, hZ]
  | 3 => simp only [Ysc, map_sub, map_smul, map_mul, hZ]

end Transport

section Node4

variable {bexp : ℕ} {hc jc : ℕ → ℕ} {sh : Sec5.Shape}
variable (enc0 : Bits (Fin bexp) ≃ Fin sh.b) (encB : ∀ k, Bits (FW (hc k) (jc k)) ≃ Fin (sh.R k))
variable {CW : Type*} [Fintype CW] [DecidableEq CW]

/-- **The node bridge at scale `σ`**: the transported clean block of the scale-`σ` node is
`Vᴴ 𝓕(λ_σ ς [C]) W` with `ς = 2^{-(jc k + 1)}`, for every family of unitary child programs. -/
theorem node_bridge4 (k : ℕ) {U : Bits (FW (hc k) (jc k)) → Bits (FW (hc k) (jc k)) →
      Op (CW ⊕ DW bexp hc jc k)}
    (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ DW bexp hc jc k)) ℂ)
    (grp : Fin (sh.R k) → Sec2.Col (hc k)) (hgrp : ∀ p, grp (encB k p) = grpB p)
    (C : Sec5.Cell sh k → Sec5.Mat sh k)
    (hC : ∀ p r, toIx enc0 encB k (Cb U p r) = C (encB k p, encB k r))
    (σ : Fin 4) (V W : Sec5.Mat sh (k + 1)) :
    toIx enc0 encB (k + 1) ((Jn : Matrix (Bits (NW (hc k) (jc k) CW (DW bexp hc jc k)))
        (Bits (DW bexp hc jc (k + 1))) ℂ)ᴴ *
        nodeOp4 U σ ((toIx enc0 encB (k + 1)).symm V) ((toIx enc0 encB (k + 1)).symm W) * Jn) =
      Vᴴ * Sec2.Fmap (Sec2.nodeCol grp)
        (scl σ • ((((1 / 2 : ℝ) ^ (jc k + 1) : ℝ) : ℂ) • Sec5.asm C)) * W := by
  have hprod : Matrix.reindexAlgEquiv ℂ ℂ (EG (encI enc0 encB (k + 1)))
      ((Sec2.colList (hc k)).map fun t => Sec2.Pp (Ysc ZD (Ygr U t) σ)).prod =
      Sec2.oProd (hc k) (Sec2.gcol (Sec2.nodeCol grp))
        (Sec2.Hd (scl σ • ((((1 / 2 : ℝ) ^ (jc k + 1) : ℝ) : ℂ) • Sec5.asm C))) := by
    rw [map_list_prod, List.map_map]
    unfold Sec2.oProd
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply]
    rw [reindex_Pp]
    unfold ZD
    rw [reindex_Ysc, reindexAlg_apply', reindex_Ygr enc0 encB k U grp hgrp C hC t,
      Ysc_cpart_Hd]
  rw [nodeOp4_block hU, map_mul, map_mul, toIx_conjTranspose, map_smul]
  simp only [AlgEquiv.apply_symm_apply]
  have hb := blk01_reindex_EG (encI enc0 encB (k + 1))
    ((Sec2.colList (hc k)).map fun t => Sec2.Pp (Ysc ZD (Ygr U t) σ)).prod
  rw [← reindexAlg_apply', hprod] at hb
  have e2 : toIx enc0 encB (k + 1) ((G0 : Matrix (Bits (DQ (hc k) (jc k) (DW bexp hc jc k)))
      (Bits (DW bexp hc jc (k + 1))) ℂ)ᴴ *
      ((Sec2.colList (hc k)).map fun t => Sec2.Pp (Ysc ZD (Ygr U t) σ)).prod * G1) =
      Sec2.blk01 (Sec2.oProd (hc k) (Sec2.gcol (Sec2.nodeCol grp))
        (Sec2.Hd (scl σ • ((((1 / 2 : ℝ) ^ (jc k + 1) : ℝ) : ℂ) • Sec5.asm C)))) := by
    rw [hb]; rfl
  rw [e2]
  rfl

end Node4

end Prog

end Graded
