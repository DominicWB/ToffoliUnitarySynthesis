import GradedSynthesis.Prog.Qt
import GradedSynthesis.Sec2.Words
import GradedSynthesis.Sec2.Poly

/-!
# The node program (Sections 4.2 and 4.4: three calls per colour, timestamp product, odd block)

Wires of a node: `NW = Fin (h+1) ⊕ (WN ⊕ DQ)`, the timestamp, the piece signal
`WN = Fin 2 ⊕ (Unit ⊕ (FW ⊕ CW))` (two branch qubits, the flag, the second address register and
the child work) and the graded data `DQ = Unit ⊕ (FW ⊕ CD)` (grade, block index, child data).

* `pieceW U t`: Eq. (59) applied to `Q_t` (four-branch average of `I, I, iQ_t, X_f`, then
  `-V S Vᴴ S V`), relabelled to signal ⊕ graded data. Its clean block is `P(Y_t)`,
  `Y_t = Ygr U t = H(B̂)_t` (`pieceW_block`).
* `tsOp U`: Section 4.4, the timestamped product of the pieces in increasing colour order
  (`kap t = 1·t` are the timestamp values). Its clean block on the graded data is
  `P(Y_{s-1}) ⋯ P(Y_0)` (`tsOp_block`).
* `nodeOp U Vb Wb = Vbᴴ · (phase -i on grade 0) · tsOp · (grade flip) · Wb`, with the basis
  words acting on the data wires only. Its clean block (all signal, the grade and the timestamp
  clean) is `Vbᴴ (-i [P(Y_{s-1}) ⋯ P(Y_0)]₀₁) Wb` (`nodeOp_block`), for **every** family of
  unitary child programs.
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace Prog

open Logical

variable {h j : ℕ} {CW CD : Type*} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- Signal wires of a piece: branch qubits, flag, second address register, child work. -/
abbrev WN (h j : ℕ) (CW : Type*) := Fin 2 ⊕ (Unit ⊕ WQ h j CW)

/-- All wires of a node: timestamp, piece signal, graded data. -/
abbrev NW (h j : ℕ) (CW CD : Type*) := Fin (h + 1) ⊕ (WN h j CW ⊕ DQ h j CD)

/-! ### General facts -/

lemma zeroExt_equiv {ι κ : Type*} (e : ι ≃ κ) (y : Bits ι) : zeroExt e y = y ∘ e.symm := by
  funext w
  conv_lhs => rw [← e.apply_symm_apply w]
  rw [zeroExt_apply_image e.injective]
  rfl

lemma compress_liftOp {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype K] {f : ι → κ} (hf : Function.Injective f) (M : Op ι)
    (J₁ : Matrix (Bits ι) K ℂ) (J₂ : Matrix (Bits κ) K ℂ) (hJ : bemb (zeroExt f) * J₁ = J₂) :
    J₂ᴴ * liftOp f M * J₂ = J₁ᴴ * M * J₁ := by
  subst hJ
  rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (liftOp f M),
    liftOp_mul_bemb_zeroExt hf]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc J₁ᴴ, conjTranspose_bemb_mul_bemb (zeroExt_injective hf), Matrix.mul_one]

lemma embAt_bemb {t : ℕ} {W D K : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
    (v : Bits (Fin t)) (g : K → Bits (W ⊕ D)) :
    embAt v (bemb g) = bemb fun c => Sum.elim v (g c) := by
  ext z c
  simp only [embAt, Matrix.of_apply, bemb_apply]
  by_cases h1 : z ∘ Sum.inl = v
  · rw [if_pos h1]
    by_cases h2 : z ∘ Sum.inr = g c
    · rw [if_pos h2, if_pos]
      rw [← h1, ← h2]; funext x; rcases x with x | x <;> rfl
    · rw [if_neg h2, if_neg]
      intro hz; apply h2; rw [hz]; rfl
  · rw [if_neg h1, if_neg]
    intro hz; apply h1; rw [hz]; rfl

/-! ### The pieces -/

/-- Relabelling of the piece space as signal ⊕ graded data. -/
def eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ WN h j CW ⊕ DQ h j CD where
  toFun := Sum.elim (fun b => .inl (.inl b))
    (Sum.elim (fun u => .inl (.inr (.inl u))) (Sum.elim (fun w => .inl (.inr (.inr w))) Sum.inr))
  invFun := Sum.elim
    (Sum.elim Sum.inl (Sum.elim (fun u => .inr (.inl u)) (fun w => .inr (.inr (.inl w)))))
    (fun x => .inr (.inr (.inr x)))
  left_inv := by intro x; rcases x with b | (u | (w | x)) <;> rfl
  right_inv := by intro x; rcases x with (b | (u | w)) | x <;> rfl

lemma eP_avgEmb :
    bemb (zeroExt (eP (h := h) (j := j) (CW := CW) (CD := CD))) *
        avgEmb (Jw (WQ h j CW) (DQ h j CD)) = Jw (WN h j CW) (DQ h j CD) := by
  unfold avgEmb bEmb fEmb Jw
  rw [bemb_mul_bemb, bemb_mul_bemb, bemb_mul_bemb]
  congr 1
  funext x
  simp only [Function.comp_apply]
  rw [zeroExt_equiv]
  funext v
  rcases v with (b | (u | w)) | x'
  · show zeroExt Sum.inr _ (Sum.inl b) = false
    exact zeroExt_apply_of_not_mem _ _ (by rintro ⟨a, ha⟩; cases ha)
  · show zeroExt Sum.inr _ (Sum.inr (Sum.inl u)) = false
    rw [zeroExt_apply_image Sum.inr_injective]
    exact zeroExt_apply_of_not_mem _ _ (by rintro ⟨a, ha⟩; cases ha)
  · show zeroExt Sum.inr _ (Sum.inr (Sum.inr (Sum.inl w))) = false
    rw [zeroExt_apply_image Sum.inr_injective, zeroExt_apply_image Sum.inr_injective]
    rfl
  · show zeroExt Sum.inr _ (Sum.inr (Sum.inr (Sum.inr x'))) = x x'
    rw [zeroExt_apply_image Sum.inr_injective, zeroExt_apply_image Sum.inr_injective]
    rfl

/-- **The three-call piece** for colour `t`, on signal ⊕ graded data. -/
noncomputable def pieceW (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool) :
    Op (WN h j CW ⊕ DQ h j CD) :=
  liftOp eP (ampWord (avgOp (QT U t)) (avgEmb (Jw (WQ h j CW) (DQ h j CD))))

variable {U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}

lemma QT_conjTranspose (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) : (QT U t)ᴴ = QT U t := by
  have hQ := QT_mem_unitaryGroup hU t
  have h1 : (QT U t)ᴴ * QT U t = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hQ; rwa [star_eq_conjTranspose] at this
  calc (QT U t)ᴴ = (QT U t)ᴴ * (QT U t * QT U t) := by rw [QT_mul_self hU, Matrix.mul_one]
    _ = ((QT U t)ᴴ * QT U t) * QT U t := by rw [Matrix.mul_assoc]
    _ = QT U t := by rw [h1, Matrix.one_mul]

/-- `Y_t = H(B̂)_t` is Hermitian. -/
lemma Ygr_hermitian (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) : (Ygr U t)ᴴ = Ygr U t := by
  have hb := QT_block (U := U) t
  have h2 : ((2 : ℂ) • Ygr U t)ᴴ = (2 : ℂ) • Ygr U t := by
    rw [← hb, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      QT_conjTranspose hU, Matrix.mul_assoc]
  rw [conjTranspose_smul] at h2
  have hs : star (2 : ℂ) = 2 := by simp
  rw [hs] at h2
  exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h2

/-- **Eq. (59) at a node**: the clean block of the piece is `P(Y_t)`. -/
theorem pieceW_block (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) :
    (Jw (WN h j CW) (DQ h j CD))ᴴ * pieceW U t * Jw (WN h j CW) (DQ h j CD) =
      Sec2.Pp (Ygr U t) := by
  unfold pieceW
  rw [compress_liftOp eP.injective _ _ _ eP_avgEmb]
  exact piece_block (QT U t) (QT_mem_unitaryGroup hU t) _ Jw_isometry (Ygr U t)
    (Ygr_hermitian hU t) (QT_block t)

lemma pieceW_mem_unitaryGroup (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) : pieceW U t ∈ Matrix.unitaryGroup _ ℂ := by
  unfold pieceW
  apply liftOp_mem_unitaryGroup eP.injective
  apply ampWord_mem_unitaryGroup _ (avgOp_mem_unitaryGroup _ (QT_mem_unitaryGroup hU t))
  exact avgEmb_isometry _ Jw_isometry

/-! ### The timestamp product -/

/-- The timestamp value of colour `t`: a leading one, then the colour bits. -/
def kap (t : Fin h → Bool) : Bits (Fin (h + 1)) := Fin.cons true t

lemma kap_ne_zb (t : Fin h → Bool) : kap t ≠ zb := by
  intro hk
  have := congrFun hk 0
  simp [kap, zb] at this

lemma kap_injective : Function.Injective (kap : (Fin h → Bool) → Bits (Fin (h + 1))) := by
  intro a b hab
  funext i
  have := congrFun hab i.succ
  simpa [kap] using this

/-- The timestamped pieces in increasing colour order (the head acts first). -/
noncomputable def tsList (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) :
    List (Bits (Fin (h + 1)) × Op (WN h j CW ⊕ DQ h j CD)) :=
  ((Sec2.colList h).reverse).map fun t => (kap t, pieceW U t)

/-- **The timestamp product of the pieces** (Section 4.4). -/
noncomputable def tsOp (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) : Op (NW h j CW CD) :=
  tsProd (tsList U)

lemma blockProd_map {α : Type*} {t : ℕ} {W D : Type*} [Fintype W] [DecidableEq W] [Fintype D]
    [DecidableEq D] (l : List α) (f : α → Bits (Fin t) × Op (W ⊕ D)) :
    blockProd (l.map f) = (l.reverse.map fun a => (Jw W D)ᴴ * (f a).2 * Jw W D).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, blockProd, ih, List.reverse_cons, List.map_append, List.prod_append]
    simp

/-- **The clean block of the timestamp product** is `P(Y_{s-1}) ⋯ P(Y_0)`. -/
theorem tsOp_block (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) :
    (embAt zb (Jw (WN h j CW) (DQ h j CD)))ᴴ * tsOp U * embAt zb (Jw (WN h j CW) (DQ h j CD)) =
      ((Sec2.colList h).map fun t => Sec2.Pp (Ygr U t)).prod := by
  unfold tsOp
  rw [tsProd_block]
  · rw [tsList, blockProd_map, List.reverse_reverse]
    congr 1
    apply List.map_congr_left
    intro t _
    exact pieceW_block hU t
  · intro p hp
    simp only [tsList, List.mem_map] at hp
    obtain ⟨t, -, rfl⟩ := hp
    exact kap_ne_zb t
  · rw [tsList, List.map_map]
    have : (Prod.fst ∘ fun t => (kap t, pieceW U t)) = (kap : (Fin h → Bool) → _) := rfl
    rw [this]
    exact (List.nodup_reverse.2 (Sec2.colList_nodup h)).map kap_injective

lemma tsOp_mem_unitaryGroup (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) :
    tsOp U ∈ Matrix.unitaryGroup (Bits (NW h j CW CD)) ℂ := by
  unfold tsOp
  apply tsProd_mem_unitaryGroup
  · intro p hp
    simp only [tsList, List.mem_map] at hp
    obtain ⟨t, -, rfl⟩ := hp
    exact kap_ne_zb t
  · intro p hp
    simp only [tsList, List.mem_map] at hp
    obtain ⟨t, -, rfl⟩ := hp
    exact pieceW_mem_unitaryGroup hU t

/-! ### The node -/

/-- The grade wire of a node. -/
def gN : NW h j CW CD := .inr (.inr (.inl ()))

/-- The data wires of a node: block index and child data. -/
def dN : FW h j ⊕ CD → NW h j CW CD := fun v => .inr (.inr (.inr v))

lemma dN_injective : Function.Injective (dN : FW h j ⊕ CD → NW h j CW CD) := by
  intro a b hab; simpa [dN] using hab

/-- Flip of the grade. -/
noncomputable def XG : Op (NW h j CW CD) := mono (xFun gN) fun _ => 1

/-- The phase `-i` on grade zero (`X diag(1, -i) X` on the grade). -/
noncomputable def PhG : Op (NW h j CW CD) := mono id fun z => if z gN then 1 else -Complex.I

/-- **The node program**: basis change `Wb`, grade one, the timestamped pieces, the phase `-i`
on grade zero, and the inverse basis change `Vbᴴ`. -/
noncomputable def nodeOp (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (Vb Wb : Op (FW h j ⊕ CD)) : Op (NW h j CW CD) :=
  liftOp dN Vbᴴ * PhG * tsOp U * XG * liftOp dN Wb

/-- The clean embedding of the node: all signal, the grade and the timestamp zero. -/
noncomputable def Jn : Matrix (Bits (NW h j CW CD)) (Bits (FW h j ⊕ CD)) ℂ := bemb (zeroExt dN)

/-- The graded data at grade `0`. -/
noncomputable def G0 : Matrix (Bits (DQ h j CD)) (Bits (FW h j ⊕ CD)) ℂ :=
  bemb fun x => Sum.elim (fun _ => false) x

/-- The graded data at grade `1`. -/
noncomputable def G1 : Matrix (Bits (DQ h j CD)) (Bits (FW h j ⊕ CD)) ℂ :=
  bemb fun x => Sum.elim (fun _ => true) x

lemma zeroExt_dN (x : Bits (FW h j ⊕ CD)) :
    zeroExt (dN (h := h) (j := j) (CW := CW)) x = Sum.elim zb (Sum.elim zb (Sum.elim zb x)) := by
  funext v
  rcases v with i | (w | (u | y))
  · exact zeroExt_apply_of_not_mem _ _ (by rintro ⟨a, ha⟩; cases ha)
  · exact zeroExt_apply_of_not_mem _ _ (by rintro ⟨a, ha⟩; cases ha)
  · exact zeroExt_apply_of_not_mem _ _ (by rintro ⟨a, ha⟩; cases ha)
  · exact zeroExt_apply_image dN_injective x y

lemma Jn_eq : (Jn : Matrix (Bits (NW h j CW CD)) (Bits (FW h j ⊕ CD)) ℂ) =
    embAt zb (Jw (WN h j CW) (DQ h j CD)) * G0 := by
  unfold Jn G0 Jw
  rw [embAt_bemb, bemb_mul_bemb]
  congr 1
  funext x
  rw [zeroExt_dN]
  simp only [Function.comp_apply]
  funext v
  rcases v with i | (w | (u | y)) <;> rfl

lemma XG_Jn : (XG : Op (NW h j CW CD)) * Jn = embAt zb (Jw (WN h j CW) (DQ h j CD)) * G1 := by
  have h1 : (XG : Op (NW h j CW CD)) * Jn = bemb (xFun gN ∘ zeroExt dN) := by
    unfold XG Jn bemb; rw [mono_mul_mono]; congr 1; funext x; simp
  have h2 : embAt (t := h + 1) zb (Jw (WN h j CW) (DQ h j CD)) * G1 =
      bemb (fun x => Sum.elim zb (Sum.elim zb (Sum.elim (fun _ => true) x))) := by
    unfold G1 Jw; rw [embAt_bemb, bemb_mul_bemb]; rfl
  rw [h1, h2]
  congr 1
  funext x
  rw [Function.comp_apply, zeroExt_dN]
  funext v
  rcases v with i | (w | (u | y))
  · simp [xFun, Function.update_apply, gN]
  · simp [xFun, Function.update_apply, gN]
  · cases u; simp [xFun, gN, zb]
  · simp [xFun, Function.update_apply, gN]

lemma Jn_PhG : (Jn : Matrix (Bits (NW h j CW CD)) (Bits (FW h j ⊕ CD)) ℂ)ᴴ * PhG =
    (-Complex.I) • Jnᴴ := by
  ext x z
  rw [PhG, mul_mono_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Jn, conjTranspose_apply, bemb_apply, id]
  by_cases hz : z = zeroExt dN x
  · rw [if_pos hz, if_neg]
    · simp
    · rw [hz, zeroExt_dN]; simp [gN, zb]
  · rw [if_neg hz]; simp

lemma liftOp_dN_Jn (M : Op (FW h j ⊕ CD)) :
    liftOp dN M * (Jn : Matrix (Bits (NW h j CW CD)) (Bits (FW h j ⊕ CD)) ℂ) = Jn * M :=
  liftOp_mul_bemb_zeroExt dN_injective M

lemma Jn_liftOp_dN (M : Op (FW h j ⊕ CD)) :
    (Jn : Matrix (Bits (NW h j CW CD)) (Bits (FW h j ⊕ CD)) ℂ)ᴴ * liftOp dN M = M * Jnᴴ := by
  have h := liftOp_dN_Jn (CW := CW) Mᴴ
  have h' := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul, ← liftOp_conjTranspose dN_injective,
    conjTranspose_conjTranspose] at h'
  exact h'

/-- **The clean block of the node program**: `Vbᴴ (-i [P(Y_{s-1}) ⋯ P(Y_0)]₀₁) Wb`. -/
theorem nodeOp_block (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (Vb Wb : Op (FW h j ⊕ CD)) :
    (Jn : Matrix (Bits (NW h j CW CD)) (Bits (FW h j ⊕ CD)) ℂ)ᴴ * nodeOp U Vb Wb * Jn =
      Vbᴴ * ((-Complex.I) • (G0ᴴ * ((Sec2.colList h).map fun t => Sec2.Pp (Ygr U t)).prod * G1))
        * Wb := by
  have hts := tsOp_block (CW := CW) (CD := CD) hU
  have a1 := Jn_liftOp_dN (CW := CW) Vbᴴ
  have a2 := liftOp_dN_Jn (CW := CW) Wb
  have hP := Jn_PhG (h := h) (j := j) (CW := CW) (CD := CD)
  have hX := XG_Jn (h := h) (j := j) (CW := CW) (CD := CD)
  have hJ := Jn_eq (h := h) (j := j) (CW := CW) (CD := CD)
  unfold nodeOp
  simp only [Matrix.mul_assoc]
  rw [a2, ← Matrix.mul_assoc (XG : Op (NW h j CW CD)) Jn Wb, hX]
  rw [← Matrix.mul_assoc ((Jn : Matrix (Bits (NW h j CW CD)) (Bits (FW h j ⊕ CD)) ℂ)ᴴ)
    (liftOp dN Vbᴴ), a1]
  rw [Matrix.mul_assoc Vbᴴ, ← Matrix.mul_assoc
    ((Jn : Matrix (Bits (NW h j CW CD)) (Bits (FW h j ⊕ CD)) ℂ)ᴴ) PhG, hP, hJ, conjTranspose_mul,
    ← hts]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

lemma nodeOp_mem_unitaryGroup (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    {Vb Wb : Op (FW h j ⊕ CD)} (hV : Vb ∈ Matrix.unitaryGroup _ ℂ)
    (hW : Wb ∈ Matrix.unitaryGroup _ ℂ) :
    nodeOp U Vb Wb ∈ Matrix.unitaryGroup (Bits (NW h j CW CD)) ℂ := by
  unfold nodeOp
  have hVs : Vbᴴ ∈ Matrix.unitaryGroup (Bits (FW h j ⊕ CD)) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV
  refine mul_mem (mul_mem (mul_mem (mul_mem ?_ ?_) (tsOp_mem_unitaryGroup hU)) ?_)
    (liftOp_mem_unitaryGroup dN_injective hW)
  · exact liftOp_mem_unitaryGroup dN_injective hVs
  · unfold PhG
    have := mono_equiv_mem_unitaryGroup (Equiv.refl (Bits (NW h j CW CD)))
      (fun z => if z gN then 1 else -Complex.I) (fun z => by
        split_ifs
        · simp
        · rw [Complex.star_def, map_neg, Complex.conj_I]; ring_nf; rw [Complex.I_sq]; ring)
    simpa using this
  · unfold XG
    have := mono_equiv_mem_unitaryGroup (⟨xFun gN, xFun gN, fun z => by
        funext v; simp [xFun, Function.update_apply]; split_ifs <;> simp_all,
      fun z => by funext v; simp [xFun, Function.update_apply]; split_ifs <;> simp_all⟩ :
      Bits (NW h j CW CD) ≃ Bits (NW h j CW CD)) (fun _ => 1) (fun _ => by simp)
    simpa using this

end Prog

end Graded
