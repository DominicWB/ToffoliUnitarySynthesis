import GradedSynthesis.Colour.Fed

/-!
# One physical colour for every logical colour

The colour circuit of `Colour/` has a fixed physical colour `t`: its preparation, colour test,
phases and reflections are those of `t`. A time slot of the timestamped product executes colour
`cs[i]` forward and colour `cs[i.rev]` in the adjoint, so the colour it needs depends on the
coherent direction. This file shows that one physical colour `t` serves every logical colour `s`.

Let `δ = t ⊕ s`. `shPQ δ` adds `δ` to the group bits of the first register `p` on grade one, and
`shRQ δ` adds `δ` to the group bits of the second register `r` on both grades. Then

* `prepT_shift`: `Prep_t · P_δ = R_δ · Prep_s` on the whole selected-child space (the Hadamards on
  the intra-group bits of `r` commute with both shifts);
* `selT_shift`: `R_δ · Sel_t(V_s) · R_δ = Sel_s(U)`, where `V_s = fromT U s` reads the family at
  `(p, nbr s p r_intra)`, as the compact table of colour `s` does;
* `QT_shift`: `P_δ · Q_t(V_s) · P_δ = Q_s(U)`;
* `pieceW4_shift`: `P_δ · pieceW4(V_s, t, σ) · P_δ = pieceW4(U, s, σ)` for every scale, since `P_δ`
  commutes with the grade sign, the coins, the flag and the clean reflection;
* `execOp_pieceW4_shift`: the same in every mode `(a, e)`;
* `colT_shift`: selected over the label, the colour operation of physical colour `t` with the
  families `fromT (Uf lb) (col lb)`, conjugated by the label-selected shift `shC`, is `colTd Uf col`,
  the colour operation of the label-selected colour `col lb`;
* `listOp_shG`: the label-selected shift by `δ` on the labels with bit `k` set is one Toffoli per
  set bit of `δ`, from label bit `k` and the grade into a group bit of `p`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog Node Logical

/-! ### Hadamards and involutive permutations -/

section Had

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **An involutive permutation that keeps a register and acts off it independently of it
commutes with the Hadamards on that register.** -/
lemma mono_invol_comm_hReg {n : ℕ} {r : Fin n → ι} (hr : Function.Injective r)
    (φ : Bits ι → Bits ι) (hφ : ∀ z, φ (φ z) = z) (hkeep : ∀ z i, φ z (r i) = z (r i))
    (hoff : ∀ z z', (∀ v, (¬∃ i, r i = v) → z v = z' v) →
      ∀ v, (¬∃ i, r i = v) → φ z v = φ z' v) :
    mono φ (fun _ => 1) * Circ.listOp (Circ.hReg r) =
      Circ.listOp (Circ.hReg r) * mono φ (fun _ => 1) := by
  ext z z'
  rw [mono_invol_mul_apply hφ, mul_mono_apply, mul_one, Circ.listOp_hReg hr, Circ.listOp_hReg hr]
  have e1 : φ z ∘ r = z ∘ r := funext fun i => hkeep z i
  have e2 : φ z' ∘ r = z' ∘ r := funext fun i => hkeep z' i
  rw [e1, e2]
  have hc : (∀ v, (¬∃ i, r i = v) → φ z v = z' v) ↔ (∀ v, (¬∃ i, r i = v) → z v = φ z' v) := by
    constructor
    · intro h v hv
      have := hoff (φ z) z' h v hv
      rwa [hφ] at this
    · intro h v hv
      have := hoff z (φ z') h v hv
      rwa [hφ] at this
  by_cases h1 : ∀ v, (¬∃ i, r i = v) → φ z v = z' v
  · rw [if_pos h1, if_pos (hc.1 h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (hc.2 h2))]

end Had

/-! ### The shifts and the classical part of the preparation -/

section Fns

variable {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- Adding `δ` to the group bits of a block index. -/
def mvG (δ : Fin h → Bool) (r : Bits (FW h j)) : Bits (FW h j) :=
  Sum.elim (gx (grpB r) δ) (r ∘ Sum.inr)

lemma mvG_mvG (δ : Fin h → Bool) (r : Bits (FW h j)) : mvG δ (mvG δ r) = r := by
  funext i
  rcases i with i | i
  · show xor (xor (r (.inl i)) (δ i)) (δ i) = r (.inl i)
    cases r (.inl i) <;> cases δ i <;> rfl
  · rfl

lemma mvG_inr (δ : Fin h → Bool) (r : Bits (FW h j)) : mvG δ r ∘ Sum.inr = r ∘ Sum.inr := rfl

lemma mvG_inj (δ : Fin h → Bool) (r r' : Bits (FW h j)) : mvG δ r = mvG δ r' ↔ r = r' :=
  ⟨fun he => by simpa only [mvG_mvG] using congrArg (mvG δ) he, congrArg (mvG δ)⟩

/-- Shifting `r` by `t ⊕ s` turns the colour `s` into the colour `t`. -/
lemma colOf_mvG (t s : Fin h → Bool) (p r : Bits (FW h j)) :
    colOf p (mvG (gx t s) r) = t ↔ colOf p r = s := by
  constructor
  · intro he
    funext i
    have := congrFun he i
    simp only [colOf, mvG, gx, grpB, Function.comp_apply, Sum.elim_inl] at this ⊢
    revert this
    cases p (.inl i) <;> cases r (.inl i) <;> cases t i <;> cases s i <;> decide
  · intro he
    funext i
    have := congrFun he i
    simp only [colOf, mvG, gx, grpB, Function.comp_apply, Sum.elim_inl] at this ⊢
    revert this
    cases p (.inl i) <;> cases r (.inl i) <;> cases t i <;> cases s i <;> decide

/-- **The grade-one shift** of the group bits of the first register. -/
def shPQ (δ : Fin h → Bool) (z : Bits (XQ h j CW CD)) : Bits (XQ h j CW CD) :=
  mkQ (z gW) (if z gW then mvG δ (z ∘ pW) else z ∘ pW) (z ∘ rW) (z ∘ cwW) (z ∘ cdW)

/-- The shift of the group bits of the second register. -/
def shRQ (δ : Fin h → Bool) (z : Bits (XQ h j CW CD)) : Bits (XQ h j CW CD) :=
  mkQ (z gW) (z ∘ pW) (mvG δ (z ∘ rW)) (z ∘ cwW) (z ∘ cdW)

lemma shPQ_shPQ (δ : Fin h → Bool) (z : Bits (XQ h j CW CD)) : shPQ δ (shPQ δ z) = z := by
  conv_rhs => rw [← mkQ_eta z]
  cases hg : z gW <;> simp [shPQ, hg, mvG_mvG]

lemma shRQ_shRQ (δ : Fin h → Bool) (z : Bits (XQ h j CW CD)) : shRQ δ (shRQ δ z) = z := by
  conv_rhs => rw [← mkQ_eta z]
  simp [shRQ, mvG_mvG]

/-- The classical part of the preparation: `r_G ← r_G ⊕ p_G ⊕ c`. -/
def mixG (c : Fin h → Bool) (p r : Bits (FW h j)) : Bits (FW h j) :=
  Sum.elim (gx (gx (grpB r) (grpB p)) c) (r ∘ Sum.inr)

/-- The classical part of the preparation on the selected-child space. -/
def cxQ (c : Fin h → Bool) (z : Bits (XQ h j CW CD)) : Bits (XQ h j CW CD) :=
  mkQ (z gW) (z ∘ pW) (mixG c (z ∘ pW) (z ∘ rW)) (z ∘ cwW) (z ∘ cdW)

lemma cxQ_cxQ (c : Fin h → Bool) (z : Bits (XQ h j CW CD)) : cxQ c (cxQ c z) = z := by
  conv_rhs => rw [← mkQ_eta z]
  simp only [cxQ, mkQ_gW, mkQ_pW, mkQ_rW, mkQ_cwW, mkQ_cdW]
  congr 1
  funext i
  rcases i with i | i
  · show xor (xor (xor (xor (z (rW (.inl i))) (z (pW (.inl i)))) (c i)) (z (pW (.inl i))))
      (c i) = z (rW (.inl i))
    cases z (rW (.inl i)) <;> cases z (pW (.inl i)) <;> cases c i <;> rfl
  · rfl

lemma listOp_cxQ (c : Fin h → Bool) :
    Circ.listOp (Circ.xReg (rG (j := j) (CW := CW) (CD := CD)) c) *
        Circ.listOp (prepCXG (h := h) (j := j) (CW := CW) (CD := CD)) =
      mono (cxQ c) fun _ => 1 := by
  have hpr : ∀ i k, (pG i : XQ h j CW CD) ≠ rG k := fun i k => by
    simp [pG, rG, pW, rW]
  rw [Circ.listOp_xReg rG_injective, prepCXG, Circ.listOp_cxReg rG_injective hpr, mono_mul_mono]
  simp only [mul_one]
  congr 1
  funext z v
  rcases v with (i | w) | (u | (i | d))
  · rcases i with i | i
    · have e : (Sum.inl (Sum.inl (Sum.inl i)) : XQ h j CW CD) = rG i := rfl
      rw [e, Function.comp_apply, regSet_apply_image rG_injective, bxor, Function.comp_apply,
        regSet_apply_image rG_injective, bxor]
      rfl
    · have hn : ¬∃ k, (rG k : XQ h j CW CD) = .inl (.inl (.inr i)) := by
        rintro ⟨k, hk⟩; simp [rG, rW] at hk
      rw [Function.comp_apply, regSet_apply_of_not_mem _ _ _ hn, regSet_apply_of_not_mem _ _ _ hn]
      rfl
  · have hn : ¬∃ k, (rG k : XQ h j CW CD) = .inl (.inr w) := by
      rintro ⟨k, hk⟩; simp [rG, rW] at hk
    rw [Function.comp_apply, regSet_apply_of_not_mem _ _ _ hn, regSet_apply_of_not_mem _ _ _ hn]
    rfl
  · have hn : ¬∃ k, (rG k : XQ h j CW CD) = .inr (.inl u) := by
      rintro ⟨k, hk⟩; simp [rG, rW] at hk
    rw [Function.comp_apply, regSet_apply_of_not_mem _ _ _ hn, regSet_apply_of_not_mem _ _ _ hn]
    rfl
  · have hn : ¬∃ k, (rG k : XQ h j CW CD) = .inr (.inr (.inl i)) := by
      rintro ⟨k, hk⟩; simp [rG, rW] at hk
    rw [Function.comp_apply, regSet_apply_of_not_mem _ _ _ hn, regSet_apply_of_not_mem _ _ _ hn]
    rfl
  · have hn : ¬∃ k, (rG k : XQ h j CW CD) = .inr (.inr (.inr d)) := by
      rintro ⟨k, hk⟩; simp [rG, rW] at hk
    rw [Function.comp_apply, regSet_apply_of_not_mem _ _ _ hn, regSet_apply_of_not_mem _ _ _ hn]
    rfl

/-- The preparation's classical part followed by the grade-one swap. -/
def frontQ (c : Fin h → Bool) (z : Bits (XQ h j CW CD)) : Bits (XQ h j CW CD) :=
  cswapFn (cxQ c z)

/-- **The shift through the classical part of the preparation.** -/
lemma frontQ_shift (t s : Fin h → Bool) (z : Bits (XQ h j CW CD)) :
    frontQ t (shPQ (gx t s) z) = shRQ (gx t s) (frontQ s z) := by
  cases hg : z gW
  · simp only [frontQ, shPQ, cxQ, cswapFn, shRQ, hg, mkQ_gW, mkQ_pW, mkQ_rW, mkQ_cwW, mkQ_cdW,
      Bool.false_eq_true, if_false]
    congr 1
    funext i
    rcases i with i | i
    · show xor (xor (z (rW (.inl i))) (z (pW (.inl i)))) (t i) =
        xor (xor (xor (z (rW (.inl i))) (z (pW (.inl i)))) (s i)) (xor (t i) (s i))
      cases z (rW (.inl i)) <;> cases z (pW (.inl i)) <;> cases t i <;> cases s i <;> rfl
    · rfl
  · simp only [frontQ, shPQ, cxQ, cswapFn, shRQ, hg, mkQ_gW, mkQ_pW, mkQ_rW, mkQ_cwW, mkQ_cdW,
      if_true]
    congr 1
    funext i
    rcases i with i | i
    · show xor (xor (z (rW (.inl i))) (xor (z (pW (.inl i))) (xor (t i) (s i)))) (t i) =
        xor (xor (z (rW (.inl i))) (z (pW (.inl i)))) (s i)
      cases z (rW (.inl i)) <;> cases z (pW (.inl i)) <;> cases t i <;> cases s i <;> rfl
    · rfl

end Fns

/-! ### The preparation and the selection under the shifts -/

section Prep

variable {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

lemma not_rI_rG (i : Fin h) : ¬∃ k, (rI k : XQ h j CW CD) = rW (.inl i) := by
  rintro ⟨k, hk⟩; simp [rI, rW] at hk

lemma not_rI_pW (i : FW h j) : ¬∃ k, (rI k : XQ h j CW CD) = pW i := by
  rintro ⟨k, hk⟩; simp [rI, rW, pW] at hk

lemma not_rI_gW : ¬∃ k, (rI k : XQ h j CW CD) = gW := by
  rintro ⟨k, hk⟩; simp [rI, rW, gW] at hk

lemma cxQ_off (c : Fin h → Bool) (z z' : Bits (XQ h j CW CD))
    (hz : ∀ v, (¬∃ i, rI i = v) → z v = z' v) :
    ∀ v, (¬∃ i, rI i = v) → cxQ c z v = cxQ c z' v := by
  intro v hv
  rcases v with (i | w) | (u | (i | d))
  · rcases i with i | i
    · show xor (xor (z (rW (.inl i))) (z (pW (.inl i)))) (c i) =
        xor (xor (z' (rW (.inl i))) (z' (pW (.inl i)))) (c i)
      rw [hz _ (not_rI_rG i), hz _ (not_rI_pW _)]
    · exact absurd ⟨i, rfl⟩ hv
  · exact hz _ hv
  · exact hz _ hv
  · exact hz _ hv
  · exact hz _ hv

lemma shPQ_off (δ : Fin h → Bool) (z z' : Bits (XQ h j CW CD))
    (hz : ∀ v, (¬∃ i, rI i = v) → z v = z' v) :
    ∀ v, (¬∃ i, rI i = v) → shPQ δ z v = shPQ δ z' v := by
  have hg : z gW = z' gW := hz _ not_rI_gW
  have hp : z ∘ pW = z' ∘ pW := funext fun i => hz _ (not_rI_pW i)
  intro v hv
  rcases v with (i | w) | (u | (i | d))
  · exact hz _ hv
  · exact hz _ hv
  · exact hg
  · show (if z gW then mvG δ (z ∘ pW) else z ∘ pW) i =
      (if z' gW then mvG δ (z' ∘ pW) else z' ∘ pW) i
    rw [hg, hp]
  · exact hz _ hv

lemma comm_cxQ_hRI (c : Fin h → Bool) :
    mono (cxQ c) (fun _ => 1) * Circ.listOp (prepHG (h := h) (j := j) (CW := CW) (CD := CD)) =
      Circ.listOp prepHG * mono (cxQ c) fun _ => 1 :=
  mono_invol_comm_hReg rI_injective _ (cxQ_cxQ c) (fun _ _ => rfl) (cxQ_off c)

lemma comm_shPQ_hRI (δ : Fin h → Bool) :
    mono (shPQ δ) (fun _ => 1) * Circ.listOp (prepHG (h := h) (j := j) (CW := CW) (CD := CD)) =
      Circ.listOp prepHG * mono (shPQ δ) fun _ => 1 :=
  mono_invol_comm_hReg rI_injective _ (shPQ_shPQ δ) (fun _ _ => rfl) (shPQ_off δ)

/-- The preparation as its classical part and swap after its Hadamards. -/
lemma prepT_eq_front (c : Fin h → Bool) :
    (prepT c : Op (XQ h j CW CD)) = mono (frontQ c) (fun _ => 1) * Circ.listOp prepHG := by
  unfold prepT
  rw [listOp_prepGatesQ, Matrix.mul_assoc (Circ.listOp prepHG), listOp_cxQ, ← comm_cxQ_hRI,
    ← Matrix.mul_assoc, cswapOp, mono_mul_mono]
  simp only [mul_one]
  rfl

/-- **The preparation of colour `t` after the grade-one shift is the preparation of colour `s`
followed by the shift of the second register**, with `δ = t ⊕ s`. -/
theorem prepT_shift (t s : Fin h → Bool) :
    (prepT t : Op (XQ h j CW CD)) * mono (shPQ (gx t s)) (fun _ => 1) =
      mono (shRQ (gx t s)) (fun _ => 1) * prepT s := by
  rw [prepT_eq_front, prepT_eq_front, Matrix.mul_assoc, ← comm_shPQ_hRI, ← Matrix.mul_assoc,
    mono_mul_mono, ← Matrix.mul_assoc, mono_mul_mono]
  congr 2
  funext z
  exact frontQ_shift t s z

variable (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))

/-- The family read at `(p, nbr s p r_intra)`, as the compact table of colour `s` reads it. -/
def fromT (s : Fin h → Bool) (p r : Bits (FW h j)) : Op (CW ⊕ CD) := U p (nbr s p (r ∘ Sum.inr))

lemma flipL_shift (t s : Fin h → Bool) (g' g : Bool) (p' r' p r : Bits (FW h j)) :
    flipL t (mkL g' p' (mvG (gx t s) r')) = mkL g p (mvG (gx t s) r) ↔
      flipL s (mkL g' p' r') = mkL g p r := by
  by_cases hc : colOf p' r' = s
  · have hc' : colOf p' (mvG (gx t s) r') = t := (colOf_mvG t s p' r').2 hc
    simp only [flipL, lp_mkL, lr_mkL, lg_mkL, hc, hc', if_true, mkL_inj, mvG_inj]
  · have hc' : ¬colOf p' (mvG (gx t s) r') = t := fun h' => hc ((colOf_mvG t s p' r').1 h')
    simp only [flipL, lp_mkL, lr_mkL, lg_mkL, hc, hc', if_false, mkL_inj, mvG_inj]

lemma Wsel_shift (t s : Fin h → Bool) (g : Bool) (p r : Bits (FW h j)) :
    Wsel (fromT U s) t (flipL t (mkL g p (mvG (gx t s) r))) = Wsel U s (flipL s (mkL g p r)) := by
  by_cases hc : colOf p r = s
  · have hc' : colOf p (mvG (gx t s) r) = t := (colOf_mvG t s p r).2 hc
    have hn : nbr s p (r ∘ Sum.inr) = r := ((eq_nbr_iff s p r (r ∘ Sum.inr)).2 ⟨hc, rfl⟩).symm
    simp only [flipL, hc, hc', if_true, Wsel, lp_mkL, lr_mkL, lg_mkL, fromT, mvG_inr, hn]
  · have hc' : ¬colOf p (mvG (gx t s) r) = t := fun h' => hc ((colOf_mvG t s p r).1 h')
    simp only [flipL, hc, hc', if_false, Wsel, lp_mkL, lr_mkL]

/-- **The selection of colour `t` with the family of colour `s`, conjugated by the shift of the
second register, is the selection of colour `s`.** -/
theorem selT_shift (t s : Fin h → Bool) :
    mono (shRQ (gx t s)) (fun _ => 1) * selT (fromT U s) t * mono (shRQ (gx t s)) (fun _ => 1) =
      (selT U s : Op (XQ h j CW CD)) := by
  ext y x
  rw [mul_mono_apply, mul_one, mono_invol_mul_apply (shRQ_shRQ _)]
  rw [← mkQ_eta y, ← mkQ_eta x]
  simp only [shRQ, mkQ_gW, mkQ_pW, mkQ_rW, mkQ_cwW, mkQ_cdW]
  rw [selT_mkQ, selT_mkQ]
  by_cases hf : flipL s (mkL (y gW) (y ∘ pW) (y ∘ rW)) = mkL (x gW) (x ∘ pW) (x ∘ rW)
  · rw [if_pos ((flipL_shift t s _ _ _ _ _ _).2 hf), if_pos hf, Wsel_shift]
  · rw [if_neg (fun h' => hf ((flipL_shift t s _ _ _ _ _ _).1 h')), if_neg hf]

/-- **`Q_t` with the family of colour `s`, conjugated by the grade-one shift, is `Q_s`.** -/
theorem QT_shift (t s : Fin h → Bool) :
    mono (shPQ (gx t s)) (fun _ => 1) * QT (fromT U s) t * mono (shPQ (gx t s)) (fun _ => 1) =
      (QT U s : Op (XQ h j CW CD)) := by
  have hP : (mono (shPQ (gx t s)) (fun _ => 1) : Op (XQ h j CW CD))ᴴ =
      mono (shPQ (gx t s)) fun _ => 1 := mono_invol_conjTranspose (shPQ_shPQ _)
  have hR : (mono (shRQ (gx t s)) (fun _ => 1) : Op (XQ h j CW CD))ᴴ =
      mono (shRQ (gx t s)) fun _ => 1 := mono_invol_conjTranspose (shRQ_shRQ _)
  unfold QT
  calc mono (shPQ (gx t s)) (fun _ => 1) * ((prepT t)ᴴ * selT (fromT U s) t * prepT t) *
        mono (shPQ (gx t s)) (fun _ => 1)
      = (prepT t * mono (shPQ (gx t s)) fun _ => 1)ᴴ * selT (fromT U s) t *
          (prepT t * mono (shPQ (gx t s)) fun _ => 1) := by
        rw [conjTranspose_mul, hP]; simp only [Matrix.mul_assoc]
    _ = (mono (shRQ (gx t s)) (fun _ => 1) * prepT s)ᴴ * selT (fromT U s) t *
          (mono (shRQ (gx t s)) (fun _ => 1) * prepT s) := by rw [prepT_shift]
    _ = (prepT s)ᴴ * (mono (shRQ (gx t s)) (fun _ => 1) * selT (fromT U s) t *
          mono (shRQ (gx t s)) fun _ => 1) * prepT s := by
        rw [conjTranspose_mul, hR]; simp only [Matrix.mul_assoc]
    _ = (prepT s)ᴴ * selT U s * prepT s := by rw [selT_shift]

end Prep

/-! ### Conjugation by a self-inverse operator -/

section Conj

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

lemma conj_mul' {P : Matrix m m ℂ} (hPP : P * P = 1) (X Y : Matrix m m ℂ) :
    P * (X * Y) * P = (P * X * P) * (P * Y * P) := by
  calc P * (X * Y) * P = P * X * (P * P) * Y * P := by
        rw [hPP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (P * X * P) * (P * Y * P) := by simp only [Matrix.mul_assoc]

/-- **The amplifier word under conjugation** by a self-inverse Hermitian operator that commutes
with the clean projection. -/
lemma ampWord_conj {P : Matrix m m ℂ} (hPP : P * P = 1) (hPh : Pᴴ = P) (A : Matrix m m ℂ)
    (J : Matrix m k ℂ) (hPJ : P * (J * Jᴴ) = J * Jᴴ * P) :
    P * ampWord A J * P = ampWord (P * A * P) J := by
  have hR : P * cleanRefl J * P = cleanRefl J := by
    unfold cleanRefl
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP, Matrix.mul_smul, Matrix.smul_mul,
      hPJ, Matrix.mul_assoc (J * Jᴴ), hPP, Matrix.mul_one]
  have hA : P * Aᴴ * P = (P * A * P)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, hPh, Matrix.mul_assoc]
  unfold ampWord
  rw [Matrix.mul_neg, Matrix.neg_mul, conj_mul' hPP, conj_mul' hPP, conj_mul' hPP, conj_mul' hPP,
    hR, hA]

lemma execOp_conj {S : Type*} [Fintype S] [DecidableEq S] {P : Op S} (hPP : P * P = 1)
    (hPh : Pᴴ = P) (B : Op S) (a e : Bool) : P * execOp B a e * P = execOp (P * B * P) a e := by
  unfold execOp
  cases e
  · simp [hPP]
  · cases a
    · rfl
    · simp only [if_true]
      rw [conjTranspose_mul, conjTranspose_mul, hPh, Matrix.mul_assoc]

end Conj

/-! ### The piece under the grade-one shift -/

section Piece

variable {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

lemma HcG_eq_hReg (P : ℕ) (R : Type*) [Fintype R] [DecidableEq R] :
    HcG P R = Circ.listOp (Circ.hReg (Sum.inl : Fin P → Fin P ⊕ R)) := by
  unfold HcG Circ.hReg coinW
  rw [List.ofFn_eq_map]

lemma comm_liftOp_inr_HcG {P : ℕ} {R : Type*} [Fintype R] [DecidableEq R] (M : Op R) :
    liftOp Sum.inr M * HcG P R = HcG P R * liftOp Sum.inr M := by
  rw [HcG_eq_hReg]
  exact (Supply.comm_liftOp_hReg Sum.inr_injective M Sum.inl fun _ _ => Sum.inr_ne_inl).eq

lemma liftOp_invol {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {P : Op α} (hPP : P * P = 1) :
    liftOp f P * liftOp f P = 1 := by
  rw [← liftOp_mul hf, hPP, liftOp_one hf]

lemma liftOp_herm {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {P : Op α} (hPh : Pᴴ = P) :
    (liftOp f P)ᴴ = liftOp f P := by
  rw [← liftOp_conjTranspose hf, hPh]

lemma branchOps4_conj {X : Type} [Fintype X] [DecidableEq X] {P : Op X} (hPP : P * P = 1)
    (Q Z : Op X) (σ : Fin 4) (b : Bits (Fin 2)) :
    liftOp Sum.inr P * branchOps4 Q Z σ b * liftOp Sum.inr P =
      branchOps4 (P * Q * P) (P * Z * P) σ b := by
  have h1 := liftOp_invol (Sum.inr_injective : Function.Injective (Sum.inr : X → Unit ⊕ X)) hPP
  have hl : ∀ M : Op X, liftOp (Sum.inr : X → Unit ⊕ X) P * liftOp Sum.inr M *
      liftOp Sum.inr P = liftOp Sum.inr (P * M * P) := by
    intro M; rw [liftOp_mul Sum.inr_injective, liftOp_mul Sum.inr_injective]
  have hflag : liftOp (Sum.inr : X → Unit ⊕ X) P * flagFlip * liftOp Sum.inr P = flagFlip := by
    rw [Matrix.mul_assoc, Node.flagFlip_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  unfold branchOps4
  split_ifs
  · rw [Matrix.mul_one, h1]
  · rw [Matrix.mul_smul, Matrix.smul_mul, hl]
  · fin_cases σ
    · exact hflag
    · simp only [fourth]
      rw [Matrix.mul_smul, Matrix.smul_mul, hl]
    · simp only [fourth]
      rw [Matrix.mul_neg, Matrix.neg_mul, hl, conj_mul' hPP]
    · simp only [fourth]
      rw [hl, conj_mul' hPP]

lemma avgOp4_conj {X : Type} [Fintype X] [DecidableEq X] {P : Op X} (hPP : P * P = 1)
    (Q Z : Op X) (σ : Fin 4) :
    liftOp Sum.inr (liftOp Sum.inr P : Op (Unit ⊕ X)) * avgOp4 Q Z σ *
        liftOp Sum.inr (liftOp Sum.inr P : Op (Unit ⊕ X)) =
      avgOp4 (P * Q * P) (P * Z * P) σ := by
  unfold avgOp4
  have hc := comm_liftOp_inr_HcG (P := 2) (liftOp Sum.inr P : Op (Unit ⊕ X))
  calc liftOp Sum.inr (liftOp Sum.inr P) * (HcG 2 (Unit ⊕ X) * selectOp (branchOps4 Q Z σ) *
        HcG 2 (Unit ⊕ X)) * liftOp Sum.inr (liftOp Sum.inr P)
      = HcG 2 (Unit ⊕ X) * (liftOp Sum.inr (liftOp Sum.inr P) * selectOp (branchOps4 Q Z σ) *
          liftOp Sum.inr (liftOp Sum.inr P)) * HcG 2 (Unit ⊕ X) := by
        simp only [← Matrix.mul_assoc, hc]
        simp only [Matrix.mul_assoc, hc]
    _ = HcG 2 (Unit ⊕ X) * selectOp (branchOps4 (P * Q * P) (P * Z * P) σ) *
          HcG 2 (Unit ⊕ X) := by
        rw [selectOp_eq_selOpG, selectOp_eq_selOpG, ← selOpG_const, selOpG_mul, selOpG_mul]
        congr 2
        exact congrArg selOpG (funext fun b => branchOps4_conj hPP Q Z σ b)

/-- The shift on the graded data: on grade one, add `δ` to the group bits of the block index. -/
def shD (δ : Fin h → Bool) (d : Bits (DQ h j CD)) : Bits (DQ h j CD) :=
  Sum.elim (fun _ => d (.inl ()))
    (Sum.elim (if d (.inl ()) then mvG δ (d ∘ Sum.inr ∘ Sum.inl) else d ∘ Sum.inr ∘ Sum.inl)
      (d ∘ Sum.inr ∘ Sum.inr))

lemma shD_shD (δ : Fin h → Bool) (d : Bits (DQ h j CD)) : shD δ (shD δ d) = d := by
  have e1 : shD δ d (.inl ()) = d (.inl ()) := rfl
  have e2 : shD δ d ∘ Sum.inr ∘ Sum.inl =
      (if d (.inl ()) then mvG δ (d ∘ Sum.inr ∘ Sum.inl) else d ∘ Sum.inr ∘ Sum.inl) := rfl
  funext v
  rcases v with u | (i | x)
  · rfl
  · show (if shD δ d (.inl ()) then mvG δ (shD δ d ∘ Sum.inr ∘ Sum.inl)
      else shD δ d ∘ Sum.inr ∘ Sum.inl) i = d (.inr (.inl i))
    rw [e1, e2]
    cases d (.inl ())
    · rfl
    · simp only [if_true, mvG_mvG]
      rfl
  · rfl

lemma shPQ_eq_extend (δ : Fin h → Bool) (z : Bits (XQ h j CW CD)) :
    shPQ δ z = Function.extend Sum.inr (shD δ (z ∘ Sum.inr)) z := by
  funext v
  rcases v with w | x
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)]
    rcases w with i | w <;> rfl
  · rw [Sum.inr_injective.extend_apply]
    rcases x with u | (i | d)
    · rfl
    · rfl
    · rfl

/-- The grade-one shift is the lift of the data shift. -/
lemma mono_shPQ (δ : Fin h → Bool) :
    (mono (shPQ δ) (fun _ => 1) : Op (XQ h j CW CD)) =
      liftOp Sum.inr (mono (shD δ) (fun _ => 1) : Op (DQ h j CD)) := by
  rw [liftOp_mono Sum.inr_injective]
  congr 1
  funext z
  exact shPQ_eq_extend δ z

lemma Jw_eq_zeroExt (W D : Type*) [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D] :
    Jw W D = bemb (zeroExt (Sum.inr : D → W ⊕ D)) := by
  unfold Jw
  congr 1
  funext d v
  rcases v with w | x
  · exact (zeroExt_apply_of_not_mem _ _ (by rintro ⟨a, ha⟩; cases ha)).symm
  · show d x = zeroExt Sum.inr d (Sum.inr x)
    rw [zeroExt, Sum.inr_injective.extend_apply]

/-- The shift on the selected-child space, with coins and flag. -/
noncomputable def shA (δ : Fin h → Bool) : Op (Fin 2 ⊕ (Unit ⊕ XQ h j CW CD)) :=
  liftOp Sum.inr (liftOp Sum.inr (mono (shPQ δ) (fun _ => 1) : Op (XQ h j CW CD)) :
    Op (Unit ⊕ XQ h j CW CD))

lemma shPQ_invol (δ : Fin h → Bool) :
    (mono (shPQ δ) (fun _ => 1) : Op (XQ h j CW CD)) * mono (shPQ δ) (fun _ => 1) = 1 := by
  rw [mono_mul_mono]
  simp only [mul_one]
  ext z z'
  simp only [mono_apply, Function.comp_apply, shPQ_shPQ, Matrix.one_apply]

lemma shPQ_herm (δ : Fin h → Bool) :
    (mono (shPQ δ) (fun _ => 1) : Op (XQ h j CW CD))ᴴ = mono (shPQ δ) (fun _ => 1) :=
  mono_invol_conjTranspose (shPQ_shPQ δ)

lemma shD_herm (δ : Fin h → Bool) :
    (mono (shD δ) (fun _ => 1) : Op (DQ h j CD))ᴴ = mono (shD δ) (fun _ => 1) :=
  mono_invol_conjTranspose (shD_shD δ)

lemma shA_invol (δ : Fin h → Bool) :
    (shA δ : Op (Fin 2 ⊕ (Unit ⊕ XQ h j CW CD))) * shA δ = 1 := by
  unfold shA
  exact liftOp_invol Sum.inr_injective (liftOp_invol Sum.inr_injective (shPQ_invol δ))

lemma shA_herm (δ : Fin h → Bool) :
    (shA δ : Op (Fin 2 ⊕ (Unit ⊕ XQ h j CW CD)))ᴴ = shA δ := by
  unfold shA
  exact liftOp_herm Sum.inr_injective (liftOp_herm Sum.inr_injective (shPQ_herm δ))

/-- The shift passes the clean embedding of the average. -/
lemma shA_avgEmb (δ : Fin h → Bool) :
    (shA δ : Op (Fin 2 ⊕ (Unit ⊕ XQ h j CW CD))) * avgEmb (Jw (WQ h j CW) (DQ h j CD)) =
      avgEmb (Jw (WQ h j CW) (DQ h j CD)) * mono (shD δ) (fun _ => 1) := by
  unfold shA avgEmb bEmb fEmb
  rw [← Matrix.mul_assoc, liftOp_mul_bemb_zeroExt Sum.inr_injective, Matrix.mul_assoc,
    ← Matrix.mul_assoc (liftOp Sum.inr _), liftOp_mul_bemb_zeroExt Sum.inr_injective,
    Matrix.mul_assoc, Jw_eq_zeroExt, mono_shPQ, liftOp_mul_bemb_zeroExt Sum.inr_injective]
  simp only [Matrix.mul_assoc]

lemma shA_proj (δ : Fin h → Bool) :
    (shA δ : Op (Fin 2 ⊕ (Unit ⊕ XQ h j CW CD))) *
        (avgEmb (Jw (WQ h j CW) (DQ h j CD)) * (avgEmb (Jw (WQ h j CW) (DQ h j CD)))ᴴ) =
      avgEmb (Jw (WQ h j CW) (DQ h j CD)) * (avgEmb (Jw (WQ h j CW) (DQ h j CD)))ᴴ *
        (shA δ : Op (Fin 2 ⊕ (Unit ⊕ XQ h j CW CD))) := by
  have h1 := shA_avgEmb (j := j) (CW := CW) (CD := CD) δ
  have h2 : (avgEmb (Jw (WQ h j CW) (DQ h j CD)))ᴴ *
      (shA δ : Op (Fin 2 ⊕ (Unit ⊕ XQ h j CW CD))) =
      mono (shD δ) (fun _ => 1) * (avgEmb (Jw (WQ h j CW) (DQ h j CD)))ᴴ := by
    have := congrArg conjTranspose h1
    rw [conjTranspose_mul, conjTranspose_mul, shA_herm, shD_herm] at this
    exact this
  rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← h2, Matrix.mul_assoc]

lemma shPQ_ZQ (δ : Fin h → Bool) :
    (mono (shPQ δ) (fun _ => 1) : Op (XQ h j CW CD)) * ZQ * mono (shPQ δ) (fun _ => 1) = ZQ := by
  ext y x
  rw [mul_mono_apply, mul_one, mono_invol_mul_apply (shPQ_shPQ δ)]
  simp only [ZQ, Sec2.sgnM, Matrix.diagonal_apply]
  have hg : ∀ z : Bits (XQ h j CW CD), shPQ δ z gW = z gW := fun z => rfl
  have hinj : shPQ δ y = shPQ δ x ↔ y = x :=
    ⟨fun he => by simpa only [shPQ_shPQ] using congrArg (shPQ δ) he, congrArg (shPQ δ)⟩
  by_cases hyx : y = x
  · subst hyx; simp [hg]
  · rw [if_neg (fun h' => hyx (hinj.1 h')), if_neg hyx]

/-- The shift on the wires of a piece. -/
noncomputable def shN (δ : Fin h → Bool) : Op (WN h j CW ⊕ DQ h j CD) :=
  liftOp eP (shA (j := j) (CW := CW) (CD := CD) δ)

lemma shN_invol (δ : Fin h → Bool) :
    (shN δ : Op (WN h j CW ⊕ DQ h j CD)) * shN δ = 1 := by
  unfold shN
  exact liftOp_invol eP.injective (shA_invol δ)

lemma shN_herm (δ : Fin h → Bool) : (shN δ : Op (WN h j CW ⊕ DQ h j CD))ᴴ = shN δ := by
  unfold shN
  exact liftOp_herm eP.injective (shA_herm δ)

variable (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))

/-- **One physical colour for another logical colour, at the level of the piece**: the piece of
physical colour `t` with the family of colour `s` read through the compact table, conjugated by
the grade-one shift by `t ⊕ s`, is the piece of colour `s`, at every scale. -/
theorem pieceW4_shift (t s : Fin h → Bool) (σ : Fin 4) :
    shN (gx t s) * pieceW4 (fromT U s) t σ * shN (gx t s) = pieceW4 U s σ := by
  have h1 : (shA (gx t s) : Op (Fin 2 ⊕ (Unit ⊕ XQ h j CW CD))) *
      avgOp4 (QT (fromT U s) t) ZQ σ * shA (gx t s) = avgOp4 (QT U s) ZQ σ := by
    have := avgOp4_conj (shPQ_invol (j := j) (CW := CW) (CD := CD) (gx t s))
      (QT (fromT U s) t) ZQ σ
    rw [QT_shift, shPQ_ZQ] at this
    unfold shA
    exact this
  have h2 := ampWord_conj (shA_invol (j := j) (CW := CW) (CD := CD) (gx t s)) (shA_herm _)
    (avgOp4 (QT (fromT U s) t) ZQ σ) (avgEmb (Jw (WQ h j CW) (DQ h j CD))) (shA_proj _)
  rw [h1] at h2
  unfold shN pieceW4
  rw [← liftOp_mul eP.injective, ← liftOp_mul eP.injective, h2]

/-- **The same in every mode `(a, e)`.** -/
theorem execOp_pieceW4_shift (t s : Fin h → Bool) (σ : Fin 4) (a e : Bool) :
    shN (gx t s) * execOp (pieceW4 (fromT U s) t σ) a e * shN (gx t s) =
      execOp (pieceW4 U s σ) a e := by
  rw [execOp_conj (shN_invol _) (shN_herm _), pieceW4_shift]

end Piece

/-! ### The colour operation with a label-selected colour -/

section ColTd

variable (bexp m K L h j : ℕ) (C : Type) [Fintype C] [DecidableEq C] (n1 n2 n3 : ℕ)

/-- **The label-selected grade-one shift** on a colour's wires: at label `lb`, the shift by
`δf lb` of the node's data. -/
noncomputable def shC (δf : Bits (Fin L) → Fin h → Bool) : Op (CWr bexp m K L h j C n1 n2 n3) :=
  liftOp Sum.inl (selOpG fun c : Bits (Fin L ⊕ (Fin 4 ⊕ Fin 2)) =>
    (shN (δf (c ∘ Sum.inl)) : Op (WN h j (LW m) ⊕ DQ h j (Fin bexp))))

/-- **The colour operation with a colour read from the label.** -/
noncomputable def colTd (Uf : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Op (LW m ⊕ Fin bexp))
    (col : Bits (Fin L) → Fin h → Bool) : Op (CWr bexp m K L h j C 23 (2 * h) (nW h j m)) :=
  liftOp Sum.inl (selOpG fun c : Bits (Fin L ⊕ (Fin 4 ⊕ Fin 2)) =>
    execOp (pieceW4 (Uf (c ∘ Sum.inl)) (col (c ∘ Sum.inl)) (σOf (c ∘ Sum.inr ∘ Sum.inl)))
      (c (.inr (.inr 0))) (c (.inr (.inr 1))))

variable {bexp m K L h j C}

/-- With a constant colour the selected colour operation is `colT`. -/
lemma colTd_const (Uf : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Op (LW m ⊕ Fin bexp))
    (t : Fin h → Bool) : colTd bexp m K L h j C Uf (fun _ => t) = colT bexp m K L h j C Uf t := rfl

/-- **One physical colour for a label-selected logical colour.** The colour operation of
physical colour `t` with the family of colour `col lb` read as the compact table reads it
(`fromT`), conjugated by the label-selected grade-one shift by `t ⊕ col lb`, is the colour
operation of colour `col lb`, for every label, selector, direction and enable. -/
theorem colT_shift (Uf : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Op (LW m ⊕ Fin bexp))
    (t : Fin h → Bool) (col : Bits (Fin L) → Fin h → Bool) :
    shC bexp m K L h j C 23 (2 * h) (nW h j m) (fun lb => gx t (col lb)) *
        colT bexp m K L h j C (fun lb => fromT (Uf lb) (col lb)) t *
        shC bexp m K L h j C 23 (2 * h) (nW h j m) (fun lb => gx t (col lb)) =
      colTd bexp m K L h j C Uf col := by
  unfold shC colT colTd
  rw [← liftOp_mul Sum.inl_injective, ← liftOp_mul Sum.inl_injective, selOpG_mul, selOpG_mul]
  congr 1
  exact congrArg selOpG (funext fun c =>
    execOp_pieceW4_shift (Uf (c ∘ Sum.inl)) t (col (c ∘ Sum.inl)) _ _ _)

end ColTd

/-! ### The compact table of a label-selected colour -/

section TableD

variable {bexp m K L h j : ℕ}

/-- **The family of the compact table of a label-selected colour** is the logical family read at
`(p, nbr (col lb) p r_intra)`. -/
lemma famU_tableC (col : Bits (Fin L) → Fin h → Bool)
    (kids : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) :
    famU bexp m K L h j (fun lb => tableC (col lb) (kids lb)) V =
      fun lb => fromT (fun p r => V (kids lb p r)) (col lb) := by
  funext lb p r
  simp only [famU, fromT]
  rw [tableC_pull]

end TableD

/-! ### The gates of the label-controlled shift -/

section TofList

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A list of Toffolis with common controls and distinct targets.** -/
lemma listFn_tofList {n : ℕ} (c₁ c₂ : ι) (r : Fin n → ι) (hr : Function.Injective r)
    (h₁ : ∀ i, r i ≠ c₁) (h₂ : ∀ i, r i ≠ c₂) :
    ∀ (is : List (Fin n)), is.Nodup → ∀ (z : Bits ι) (v : ι),
      Circ.listFn (is.map fun i => Gate.toffoli c₁ c₂ (r i)) z v =
        if (∃ i ∈ is, r i = v) ∧ z c₁ = true ∧ z c₂ = true then !(z v) else z v := by
  intro is hnd
  induction is with
  | nil => intro z v; simp
  | cons i is ih =>
    intro z v
    have hi : i ∉ is := (List.nodup_cons.1 hnd).1
    have hfn : (Gate.toffoli c₁ c₂ (r i)).fn z =
        Function.update z (r i) (xor (z (r i)) (z c₁ && z c₂)) := by
      show tofFun c₁ c₂ (r i) z = _
      unfold tofFun
      rw [if_neg]
      rintro (h | h)
      · exact h₁ i h.symm
      · exact h₂ i h.symm
    rw [List.map_cons, Circ.listFn_cons, Function.comp_apply, ih (List.nodup_cons.1 hnd).2, hfn,
      Function.update_of_ne (h₁ i).symm, Function.update_of_ne (h₂ i).symm]
    by_cases hv : v = r i
    · subst hv
      have hn : ¬∃ i' ∈ is, r i' = r i := fun ⟨i', hi', he⟩ => hi (hr he ▸ hi')
      have hy : ∃ i' ∈ i :: is, r i' = r i := ⟨i, List.mem_cons_self, rfl⟩
      simp only [hn, hy, false_and, if_false, true_and, Function.update_self]
      cases z (r i) <;> cases z c₁ <;> cases z c₂ <;> rfl
    · rw [Function.update_of_ne hv]
      have he : (∃ i' ∈ i :: is, r i' = v) ↔ ∃ i' ∈ is, r i' = v := by
        constructor
        · rintro ⟨i', hi', he⟩
          rcases List.mem_cons.1 hi' with rfl | hi'
          · exact absurd he.symm hv
          · exact ⟨i', hi', he⟩
        · rintro ⟨i', hi', he⟩
          exact ⟨i', List.mem_cons_of_mem _ hi', he⟩
      simp only [he]

end TofList

section ShiftGates

variable (bexp m K L h j : ℕ) (C : Type) [Fintype C] [DecidableEq C] (n1 n2 n3 : ℕ)

/-- **The gates of the label-controlled grade-one shift**: for each group bit `i` with `δ i`, a
Toffoli from label bit `k` and the grade into the group bit `i` of `p`. -/
def shG (k : Fin L) (δ : Fin h → Bool) : List (Gate (CWr bexp m K L h j C n1 n2 n3)) :=
  ((List.finRange h).filter fun i => δ i).map fun i =>
    Gate.toffoli (labC bexp m K L h j C n1 n2 n3 k) (gC bexp m K L h j C n1 n2 n3)
      (pC bexp m K L h j C n1 n2 n3 (.inl i))

variable {bexp m K L h j C n1 n2 n3}

lemma shG_classical (k : Fin L) (δ : Fin h → Bool) :
    ∀ g ∈ shG bexp m K L h j C n1 n2 n3 k δ, Circ.Classical g := by
  intro g hg
  simp only [shG, List.mem_map] at hg
  obtain ⟨i, -, rfl⟩ := hg
  trivial

lemma listFn_shG (k : Fin L) (δ : Fin h → Bool) (z : Bits (CWr bexp m K L h j C n1 n2 n3))
    (v : CWr bexp m K L h j C n1 n2 n3) :
    Circ.listFn (shG bexp m K L h j C n1 n2 n3 k δ) z v =
      if (∃ i, δ i = true ∧ pC bexp m K L h j C n1 n2 n3 (.inl i) = v) ∧
          z (labC bexp m K L h j C n1 n2 n3 k) = true ∧ z (gC bexp m K L h j C n1 n2 n3) = true
        then !(z v) else z v := by
  have hr : Function.Injective fun i : Fin h => pC bexp m K L h j C n1 n2 n3 (.inl i) := by
    intro a b hab; simpa [pC, nodC] using hab
  rw [shG, listFn_tofList _ _ (fun i => pC bexp m K L h j C n1 n2 n3 (.inl i)) hr
    (fun i => by simp [pC, labC, nodC]) (fun i => by simp [pC, gC, nodC])
    _ ((List.nodup_finRange h).filter _)]
  congr 2
  apply propext
  simp only [List.mem_filter, List.mem_finRange, true_and]

lemma shN_eq (δ : Fin h → Bool) :
    (shN δ : Op (WN h j (LW m) ⊕ DQ h j (Fin bexp))) =
      liftOp Sum.inr (mono (shD δ) (fun _ => 1) : Op (DQ h j (Fin bexp))) := by
  unfold shN shA
  rw [mono_shPQ, ← liftOp_comp Sum.inr_injective Sum.inr_injective,
    ← liftOp_comp (Sum.inr_injective.comp Sum.inr_injective) Sum.inr_injective,
    ← liftOp_comp eP.injective
      ((Sum.inr_injective.comp Sum.inr_injective).comp Sum.inr_injective)]
  rfl

lemma selOpG_mono_fn {Lw R : Type*} [Fintype Lw] [DecidableEq Lw] [Fintype R] [DecidableEq R]
    (φ : Bits Lw → Bits R → Bits R) :
    selOpG (fun c => (mono (φ c) (fun _ => 1) : Op R)) =
      mono (fun y => Sum.elim (y ∘ Sum.inl) (φ (y ∘ Sum.inl) (y ∘ Sum.inr))) (fun _ => 1) := by
  ext z z'
  simp only [selOpG, Matrix.of_apply, mono_apply]
  by_cases hl : z ∘ Sum.inl = z' ∘ Sum.inl
  · rw [if_pos hl, hl]
    congr 1
    apply propext
    constructor
    · intro h'
      funext v
      rcases v with a | b
      · exact congrFun hl a
      · exact congrFun h' b
    · intro h'
      rw [h']
      rfl
  · rw [if_neg hl, if_neg]
    intro h'
    apply hl
    rw [h']
    rfl

lemma extS_inl_inl {α β : Type*} (g : Bits α) (z : Bits (α ⊕ β)) (a : α) :
    Function.extend Sum.inl g z (Sum.inl a) = g a := Sum.inl_injective.extend_apply g z a

lemma extS_inl_inr {α β : Type*} (g : Bits α) (z : Bits (α ⊕ β)) (b : β) :
    Function.extend Sum.inl g z (Sum.inr b) = z (Sum.inr b) :=
  Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)

lemma extS_inr_inr {α β : Type*} (g : Bits β) (z : Bits (α ⊕ β)) (b : β) :
    Function.extend Sum.inr g z (Sum.inr b) = g b := Sum.inr_injective.extend_apply g z b

lemma extS_inr_inl {α β : Type*} (g : Bits β) (z : Bits (α ⊕ β)) (a : α) :
    Function.extend Sum.inr g z (Sum.inl a) = z (Sum.inl a) :=
  Function.extend_apply' _ _ _ (by rintro ⟨b, hb⟩; cases hb)

/-- **The gates implement the label-controlled shift** by `δ` on the labels whose bit `k` is set. -/
theorem listOp_shG (k : Fin L) (δ : Fin h → Bool) :
    Circ.listOp (shG bexp m K L h j C n1 n2 n3 k δ) =
      shC bexp m K L h j C n1 n2 n3 (fun lb => if lb k then δ else fun _ => false) := by
  rw [Circ.listOp_classical _ (shG_classical k δ)]
  unfold shC
  simp only [shN_eq, liftOp_mono Sum.inr_injective]
  rw [selOpG_mono_fn, liftOp_mono Sum.inl_injective]
  congr 1
  funext z
  funext v
  rw [listFn_shG]
  rcases v with ((a | a) | (w | d)) | v
  · rw [extS_inl_inl]
    simp [pC, nodC]
  · rw [extS_inl_inl]
    simp [pC, nodC]
  · rw [extS_inl_inl]
    simp [pC, nodC]
  · rw [extS_inl_inl]
    show _ = Function.extend Sum.inr (shD _ ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inr))
      ((z ∘ Sum.inl) ∘ Sum.inr) (Sum.inr d)
    rw [extS_inr_inr]
    rcases d with u | (i | e)
    · simp [pC, nodC, shD]
    · rcases i with i | i
      · have hlab : z (labC bexp m K L h j C n1 n2 n3 k) =
            ((z ∘ Sum.inl) ∘ Sum.inl) (Sum.inl k) := rfl
        have hg : z (gC bexp m K L h j C n1 n2 n3) =
            ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inr) (Sum.inl ()) := rfl
        have hex : (∃ i', δ i' = true ∧ pC bexp m K L h j C n1 n2 n3 (.inl i') =
            Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))))) ↔ δ i = true := by
          constructor
          · rintro ⟨i', hi', he⟩
            simp only [pC, nodC, Sum.inl.injEq, Sum.inr.injEq] at he
            rw [← he]; exact hi'
          · intro hi; exact ⟨i, hi, rfl⟩
        simp only [hex, hlab, hg]
        show _ = (if ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inr) (Sum.inl ()) then
          mvG _ (((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inr) ∘ Sum.inr ∘ Sum.inl)
          else ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inr) ∘ Sum.inr ∘ Sum.inl) (Sum.inl i)
        simp only [Function.comp_apply]
        rcases Bool.eq_false_or_eq_true (z (Sum.inl (Sum.inl (Sum.inl k)))) with h1 | h1 <;>
          rcases Bool.eq_false_or_eq_true (z (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))) with
            h2 | h2 <;>
          rcases Bool.eq_false_or_eq_true (δ i) with h3 | h3 <;>
          simp [h1, h2, h3, mvG, gx, grpB]
      · simp [pC, nodC, shD]
        split_ifs <;> rfl
    · simp [pC, nodC, shD]
  · rw [extS_inl_inr]
    simp [pC, nodC]

end ShiftGates

end Colour

end Graded
