import GradedSynthesis.Sec11.Uni.ReflGadget
import GradedSynthesis.Semantics.Hadamard
import GradedSynthesis.Analysis.Dilation
import GradedSynthesis.Endpoint

/-!
# Wire layout of the uniform-precision circuit

* `D = Fin k`: the `k` data qubits (the data space of the fixed-accuracy programmes);
* `Q = D ⊕ Fin a`: the programmes' persistent wires (`a` work qubits);
* `Pers = Fin P ⊕ Q`: the `P` coins and `Q` (all persistent wires of the final circuit);
* `Mid = Fin L ⊕ Pers`: `Pers` together with the label register;
* `Tmp = (Fin L ⊕ Fin t) ⊕ (Fin (P+1) ⊕ Fin (P-1+a))`: label, programme temporaries, label
  scratch and reflection ancillas (all temporaries of the final circuit);
* `G = Pers ⊕ Tmp`: all wires.

This file also records the algebraic facts used to assemble the circuit:
selection operators, the collapse of the label computation around the selection, and the
Hadamard sandwich over the coins.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

/-! ### General facts about zero-extension and selections -/

lemma zeroExt_zeroExt {α β γ : Type*} {f : β → γ} {g : α → β} (hf : Function.Injective f)
    (hg : Function.Injective g) (x : Bits α) :
    zeroExt f (zeroExt g x) = zeroExt (f ∘ g) x := by
  unfold zeroExt
  rw [Function.Injective.extend_comp hg hf]
  rfl

lemma zeroExt_inl_eq {P T : Type*} (x : Bits P) :
    zeroExt (Sum.inl : P → P ⊕ T) x = Sum.elim x fun _ => false := by
  funext v
  rcases v with p | t
  · exact zeroExt_apply_image Sum.inl_injective x p
  · exact zeroExt_apply_of_not_mem x _ (by rintro ⟨a, ha⟩; cases ha)

lemma cleanEmb_eq (P T : Type*) [Fintype P] [DecidableEq P] [Fintype T] [DecidableEq T] :
    cleanEmb P T = bemb (zeroExt (Sum.inl : P → P ⊕ T)) := by
  unfold cleanEmb
  congr 1
  funext x
  exact (zeroExt_inl_eq x).symm

lemma bemb_zeroExt_id {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (bemb (zeroExt (id : ι → ι)) : Op ι) = 1 := by
  have : zeroExt (id : ι → ι) = id := by
    funext x; unfold zeroExt; rw [Function.extend_id]; rfl
  rw [this]; exact mono_id_one

lemma selectOp_conjTranspose {L : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (W : Bits (Fin L) → Op R) : (selectOp W)ᴴ = selectOp fun x => (W x)ᴴ := by
  ext z z'
  simp only [selectOp, conjTranspose_apply, Matrix.of_apply]
  by_cases h : z ∘ Sum.inl = z' ∘ Sum.inl
  · rw [if_pos h.symm, if_pos h, h]
  · rw [if_neg (fun h' => h h'.symm), if_neg h, star_zero]

lemma cleanEmb_isometry (P T : Type*) [Fintype P] [DecidableEq P] [Fintype T] [DecidableEq T] :
    (cleanEmb P T)ᴴ * cleanEmb P T = 1 := by
  rw [cleanEmb_eq]
  exact conjTranspose_bemb_mul_bemb (zeroExt_injective Sum.inl_injective)

namespace Layout

variable (k P L t a : ℕ)

/-- The data wires. -/
abbrev D := Fin k
/-- Programme wires: `D` and work. -/
abbrev Q := D k ⊕ Fin a
/-- Persistent wires of the final circuit: coins and `Q`. -/
abbrev Pers := Fin P ⊕ Q k a
/-- Persistent wires with the label register. -/
abbrev Mid := Fin L ⊕ Pers k P a
/-- Temporaries: label, programme temporaries, label scratch, reflection ancillas. -/
abbrev Tmp := (Fin L ⊕ Fin t) ⊕ (Fin (P + 1) ⊕ Fin (P - 1 + a))
/-- All wires. -/
abbrev G := Pers k P a ⊕ Tmp P L t a

variable {k P L t a}

/-- Embedding of `Mid` into `G` (the label goes to the temporaries). -/
def iMid : Mid k P L a → G k P L t a := Sum.elim (fun l => .inr (.inl (.inl l))) Sum.inl

lemma iMid_injective : Function.Injective (iMid : Mid k P L a → G k P L t a) := by
  intro x y h
  rcases x with l | p <;> rcases y with l' | p' <;> simp [iMid] at h ⊢ <;> exact h

lemma iMid_inr : (iMid : Mid k P L a → G k P L t a) ∘ Sum.inr = Sum.inl := rfl

/-- Map of the label-gadget wires into `G`. -/
def fLab : LabelGadget.W P L (Q k a) → G k P L t a :=
  Sum.elim iMid fun j => .inr (.inr (.inl j))

/-- Map of the programme-family wires into `G`. -/
def fFam : ((Fin L ⊕ Q k a) ⊕ Fin t) → G k P L t a :=
  Sum.elim (Sum.elim (fun l => .inr (.inl (.inl l))) fun q => .inl (.inr q))
    fun τ => .inr (.inl (.inr τ))

/-- The family's persistent wires inside `Mid`. -/
def hFam : (Fin L ⊕ Q k a) → Mid k P L a := Sum.elim Sum.inl fun q => .inr (.inr q)

lemma hFam_injective : Function.Injective (hFam : (Fin L ⊕ Q k a) → Mid k P L a) := by
  intro x y h
  rcases x with l | q <;> rcases y with l' | q' <;> simp [hFam] at h ⊢ <;> exact h

/-- Map of the reflection-gadget wires into `G` (the ancillas must number `P - 1 + a`). -/
def fRefl (rest : List (Pers k P a)) (hlen : rest.length = P - 1 + a) :
    (Pers k P a ⊕ Fin rest.length) → G k P L t a :=
  Sum.elim Sum.inl fun j => .inr (.inr (.inr (Fin.cast hlen j)))

lemma wireCompat_lab :
    WireCompat (fLab : LabelGadget.W P L (Q k a) → G k P L t a) Sum.inl iMid id where
  inj_f := by
    intro x y h
    rcases x with m | j <;> rcases y with m' | j'
    · simp only [fLab, Sum.elim_inl] at h; rw [iMid_injective h]
    · rcases m with l | p <;> simp [fLab, iMid] at h
    · rcases m' with l | p <;> simp [fLab, iMid] at h
    · simp [fLab] at h; rw [h]
  inj_i₁ := Sum.inl_injective
  inj_i₂ := iMid_injective
  inj_h := Function.injective_id
  comm := fun _ => rfl
  temp := by
    intro x hx
    rcases x with m | j
    · exact absurd ⟨m, rfl⟩ hx
    · rintro ⟨q, hq⟩
      rcases q with l | p <;> simp [fLab, iMid] at hq

lemma wireCompat_fam :
    WireCompat (fFam : ((Fin L ⊕ Q k a) ⊕ Fin t) → G k P L t a) Sum.inl iMid hFam where
  inj_f := by
    intro x y h
    rcases x with (l | q) | τ <;> rcases y with (l' | q') | τ' <;> simp [fFam] at h ⊢ <;> exact h
  inj_i₁ := Sum.inl_injective
  inj_i₂ := iMid_injective
  inj_h := hFam_injective
  comm := by intro p; rcases p with l | q <;> rfl
  temp := by
    intro x hx
    rcases x with p | τ
    · exact absurd ⟨p, rfl⟩ hx
    · rintro ⟨q, hq⟩
      rcases q with l | p <;> simp [fFam, iMid] at hq

lemma wireCompat_refl (rest : List (Pers k P a)) (hlen : rest.length = P - 1 + a) :
    WireCompat (fRefl (L := L) (t := t) rest hlen) Sum.inl Sum.inl id where
  inj_f := by
    intro x y h
    rcases x with p | j <;> rcases y with p' | j' <;> simp [fRefl] at h ⊢
    · exact h
    · exact Fin.ext (by simpa using congrArg Fin.val h)
  inj_i₁ := Sum.inl_injective
  inj_i₂ := Sum.inl_injective
  inj_h := Function.injective_id
  comm := fun _ => rfl
  temp := by
    intro x hx
    rcases x with p | j
    · exact absurd ⟨p, rfl⟩ hx
    · rintro ⟨q, hq⟩; simp [fRefl] at hq

lemma wireCompat_pers :
    WireCompat (Sum.inl : Pers k P a → G k P L t a) id Sum.inl id where
  inj_f := Sum.inl_injective
  inj_i₁ := Function.injective_id
  inj_i₂ := Sum.inl_injective
  inj_h := Function.injective_id
  comm := fun _ => rfl
  temp := fun x hx => absurd ⟨x, rfl⟩ hx

/-- The clean embedding of `Pers` into `G` is the composite of the `Mid` embedding and the
zero-label embedding. -/
lemma bemb_iMid_mul_bemb_inr :
    (bemb (zeroExt (iMid : Mid k P L a → G k P L t a)) : Matrix _ _ ℂ) *
        bemb (zeroExt (Sum.inr : Pers k P a → Mid k P L a)) =
      bemb (zeroExt (Sum.inl : Pers k P a → G k P L t a)) := by
  rw [bemb_mul_bemb]
  congr 1
  funext x
  simp only [Function.comp_apply]
  rw [zeroExt_zeroExt iMid_injective Sum.inr_injective]
  rfl

end Layout

end Graded
