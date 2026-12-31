import GradedSynthesis.Prog.Select

/-!
# Multiplication using a timestamp (Section 4.4)

Full-space operators `B_1, …, B_s` act on a system `W ⊕ D` (signal work `W`, data `D`) with clean
compressions `A_k = Jᴴ B_k J`, `J` the embedding with clean work. A timestamp register of `t`
wires starts at `0`. Step `k` applies `B_k` **unconditionally** on data and signal work, then,
controlled on non-clean signal work, transposes the timestamp values `0` and `κ_k` (pairwise
distinct, nonzero). The all-clean block of the product is exactly `A_s ⋯ A_1`. No unitarity is
needed.

-/

open Matrix

namespace Graded

namespace Logical

/-- The all-zero bit string. -/
def zb {α : Type*} : Bits α := fun _ => false

/-- Left multiplication by a monomial matrix with involutive basis map and unit phases. -/
lemma mono_invol_mul_apply {α γ : Type*} [Fintype α] [DecidableEq α] {φ : α → α}
    (hφ : ∀ a, φ (φ a) = a) (A : Matrix α γ ℂ) (a : α) (c : γ) :
    (mono φ (fun _ => 1) * A) a c = A (φ a) c := by
  have h := equiv_mono_mul_apply (⟨φ, φ, hφ, hφ⟩ : α ≃ α) (fun _ => 1) A a c
  simpa using h

/-- Splitting a sum over `Bits (A ⊕ B)`. -/
lemma sum_bits_sum {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {M : Type*} [AddCommMonoid M] (f : Bits (A ⊕ B) → M) :
    ∑ z, f z = ∑ u : Bits A, ∑ y : Bits B, f (Sum.elim u y) := by
  rw [← (Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp, Fintype.sum_prod_type]
  rfl

variable {t : ℕ} {W D : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
variable {K : Type*}

/-- A system matrix placed at timestamp value `v`. -/
noncomputable def embAt (v : Bits (Fin t)) (Y : Matrix (Bits (W ⊕ D)) K ℂ) :
    Matrix (Bits (Fin t ⊕ (W ⊕ D))) K ℂ :=
  Matrix.of fun z c => if z ∘ Sum.inl = v then Y (z ∘ Sum.inr) c else 0

/-- `X` is supported on timestamp values in `S`. -/
def SuppTs (S : Set (Bits (Fin t))) (X : Matrix (Bits (Fin t ⊕ (W ⊕ D))) K ℂ) : Prop :=
  ∀ z c, X z c ≠ 0 → z ∘ Sum.inl ∈ S

/-- `B` applied unconditionally on data and signal work. -/
noncomputable def onSys (B : Op (W ⊕ D)) : Op (Fin t ⊕ (W ⊕ D)) :=
  selectOp fun _ => B

/-- The projector onto clean signal work. -/
noncomputable def workClean : Op (W ⊕ D) := mono id fun y => if y ∘ Sum.inl = zb then 1 else 0

/-- The basis map of the controlled transposition `0 ↔ κ` on non-clean work. -/
noncomputable def tsSwapFn (κ : Bits (Fin t)) (z : Bits (Fin t ⊕ (W ⊕ D))) :
    Bits (Fin t ⊕ (W ⊕ D)) :=
  if z ∘ Sum.inr ∘ Sum.inl = zb then z
  else if z ∘ Sum.inl = zb then Sum.elim κ (z ∘ Sum.inr)
  else if z ∘ Sum.inl = κ then Sum.elim zb (z ∘ Sum.inr)
  else z

lemma tsSwapFn_invol (κ : Bits (Fin t)) (hκ : κ ≠ zb) (z : Bits (Fin t ⊕ (W ⊕ D))) :
    tsSwapFn κ (tsSwapFn κ z) = z := by
  unfold tsSwapFn
  by_cases hw : z ∘ Sum.inr ∘ Sum.inl = zb
  · simp [hw]
  · simp only [hw, if_false]
    by_cases h0 : z ∘ Sum.inl = zb
    · simp only [h0, if_true]
      have e1 : Sum.elim κ (z ∘ Sum.inr) ∘ Sum.inr ∘ Sum.inl = z ∘ Sum.inr ∘ Sum.inl := rfl
      have e2 : Sum.elim κ (z ∘ Sum.inr) ∘ Sum.inl = κ := rfl
      rw [e1, if_neg hw, e2, if_neg hκ, if_pos rfl]
      rw [← h0]; funext v; cases v <;> rfl
    · simp only [h0, if_false]
      by_cases hk : z ∘ Sum.inl = κ
      · simp only [hk, if_true]
        have e1 : Sum.elim (zb : Bits (Fin t)) (z ∘ Sum.inr) ∘ Sum.inr ∘ Sum.inl =
            z ∘ Sum.inr ∘ Sum.inl := rfl
        have e2 : Sum.elim (zb : Bits (Fin t)) (z ∘ Sum.inr) ∘ Sum.inl = zb := rfl
        rw [e1, if_neg hw, e2, if_pos rfl]
        rw [← hk]; funext v; cases v <;> rfl
      · simp [hw, h0, hk]

/-- The controlled timestamp transposition. -/
noncomputable def tsSwap (κ : Bits (Fin t)) : Op (Fin t ⊕ (W ⊕ D)) :=
  mono (tsSwapFn κ) fun _ => 1

/-- One timestamp step. -/
noncomputable def tsStep (κ : Bits (Fin t)) (B : Op (W ⊕ D)) : Op (Fin t ⊕ (W ⊕ D)) :=
  tsSwap κ * onSys B

/-- The timestamped product; the head of the list acts first. -/
noncomputable def tsProd : List (Bits (Fin t) × Op (W ⊕ D)) → Op (Fin t ⊕ (W ⊕ D))
  | [] => 1
  | p :: rest => tsProd rest * tsStep p.1 p.2

/-- The clean-work embedding of the data. -/
noncomputable def Jw (W D : Type*) [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D] :
    Matrix (Bits (W ⊕ D)) (Bits D) ℂ := bemb fun d => Sum.elim zb d

/-- The ordered product of clean compressions; the head of the list acts first. -/
noncomputable def blockProd : List (Bits (Fin t) × Op (W ⊕ D)) → Matrix (Bits D) (Bits D) ℂ
  | [] => 1
  | p :: rest => blockProd rest * ((Jw W D)ᴴ * p.2 * Jw W D)

/-! ### Elementary actions -/

lemma onSys_mul_embAt (v : Bits (Fin t)) (B : Op (W ⊕ D)) (Y : Matrix (Bits (W ⊕ D)) K ℂ) :
    onSys B * embAt (t := t) v Y = embAt v (B * Y) := by
  ext z c
  simp only [Matrix.mul_apply, onSys, selectOp, embAt, Matrix.of_apply]
  rw [sum_bits_sum]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [Finset.sum_eq_single (z ∘ Sum.inl)]
  · by_cases hz : z ∘ Sum.inl = v
    · simp only [hz, if_true]
    · simp only [hz, if_false, mul_zero, Finset.sum_const_zero]
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg (fun h => hu h.symm), zero_mul]
  · simp

lemma SuppTs.onSys {S : Set (Bits (Fin t))} (B : Op (W ⊕ D))
    {X : Matrix (Bits (Fin t ⊕ (W ⊕ D))) K ℂ} (hX : SuppTs S X) :
    SuppTs S (onSys B * X) := by
  intro z c h
  by_contra hz
  apply h
  simp only [Matrix.mul_apply, Graded.Logical.onSys, selectOp, Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro z' _
  by_cases hl : z ∘ Sum.inl = z' ∘ Sum.inl
  · have : X z' c = 0 := by
      by_contra hne
      exact hz (by rw [hl]; exact hX z' c hne)
    rw [this, mul_zero]
  · rw [if_neg hl, zero_mul]

lemma tsSwap_mul_apply (κ : Bits (Fin t)) (hκ : κ ≠ zb)
    (X : Matrix (Bits (Fin t ⊕ (W ⊕ D))) K ℂ) (z : Bits (Fin t ⊕ (W ⊕ D))) (c : K) :
    (tsSwap (W := W) (D := D) κ * X) z c = X (tsSwapFn κ z) c :=
  mono_invol_mul_apply (tsSwapFn_invol κ hκ) X z c

lemma tsSwap_mul_of_supp {S : Set (Bits (Fin t))} (h0 : zb ∉ S) (κ : Bits (Fin t))
    (hκ : κ ≠ zb) (hκS : κ ∉ S) {X : Matrix (Bits (Fin t ⊕ (W ⊕ D))) K ℂ}
    (hX : SuppTs S X) : tsSwap κ * X = X := by
  ext z c
  rw [tsSwap_mul_apply κ hκ]
  unfold tsSwapFn
  by_cases hw : z ∘ Sum.inr ∘ Sum.inl = zb
  · rw [if_pos hw]
  rw [if_neg hw]
  by_cases hz0 : z ∘ Sum.inl = zb
  · rw [if_pos hz0]
    -- both sides vanish: `z` has timestamp `0 ∉ S`, its image has timestamp `κ ∉ S`
    have h1 : X z c = 0 := by
      by_contra hne; exact h0 (hz0 ▸ hX z c hne)
    have h2 : X (Sum.elim κ (z ∘ Sum.inr)) c = 0 := by
      by_contra hne; exact hκS (hX _ c hne)
    rw [h1, h2]
  rw [if_neg hz0]
  by_cases hzk : z ∘ Sum.inl = κ
  · rw [if_pos hzk]
    have h1 : X z c = 0 := by
      by_contra hne; exact hκS (hzk ▸ hX z c hne)
    have h2 : X (Sum.elim zb (z ∘ Sum.inr)) c = 0 := by
      by_contra hne; exact h0 (hX _ c hne)
    rw [h1, h2]
  · rw [if_neg hzk]

lemma workClean_mul_apply (Y : Matrix (Bits (W ⊕ D)) K ℂ) (y : Bits (W ⊕ D)) (c : K) :
    ((workClean : Op (W ⊕ D)) * Y) y c = if y ∘ Sum.inl = zb then Y y c else 0 := by
  rw [workClean, mono_mul_apply]
  simp only [id, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

lemma tsSwap_mul_embAt_zero (κ : Bits (Fin t)) (hκ : κ ≠ zb) (Y : Matrix (Bits (W ⊕ D)) K ℂ) :
    tsSwap κ * embAt zb Y = embAt zb (workClean * Y) + embAt κ ((1 - workClean) * Y) := by
  ext z c
  rw [tsSwap_mul_apply κ hκ, Matrix.add_apply]
  simp only [embAt, Matrix.of_apply, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply,
    workClean_mul_apply]
  have e : (z ∘ Sum.inr) ∘ Sum.inl = z ∘ Sum.inr ∘ Sum.inl := rfl
  rw [e]
  unfold tsSwapFn
  have e1 : Sum.elim κ (z ∘ Sum.inr) ∘ Sum.inl = κ := rfl
  have e2 : Sum.elim (zb : Bits (Fin t)) (z ∘ Sum.inr) ∘ Sum.inl = zb := rfl
  have e3 : Sum.elim (zb : Bits (Fin t)) (z ∘ Sum.inr) ∘ Sum.inr = z ∘ Sum.inr := rfl
  by_cases hw : z ∘ Sum.inr ∘ Sum.inl = zb
  · by_cases hz0 : z ∘ Sum.inl = zb
    · have hk : ¬ z ∘ Sum.inl = κ := fun h => hκ (h.symm.trans hz0)
      simp only [hw, hz0, hk, hκ, Ne.symm hκ, if_true, if_false, add_zero]
    · by_cases hzk : z ∘ Sum.inl = κ
      · simp only [hw, hz0, hzk, hκ, Ne.symm hκ, if_true, if_false, sub_self, add_zero]
      · simp only [hw, hz0, hzk, hκ, Ne.symm hκ, if_true, if_false, add_zero]
  · by_cases hz0 : z ∘ Sum.inl = zb
    · have hk : ¬ z ∘ Sum.inl = κ := fun h => hκ (h.symm.trans hz0)
      simp only [hw, hz0, hk, e1, hκ, Ne.symm hκ, if_true, if_false, add_zero]
    · by_cases hzk : z ∘ Sum.inl = κ
      · simp only [hw, hz0, hzk, e2, e3, hκ, Ne.symm hκ, if_true, if_false, sub_zero, zero_add]
      · simp only [hw, hz0, hzk, hκ, Ne.symm hκ, if_true, if_false, add_zero]

lemma workClean_mul_Jw : (workClean : Op (W ⊕ D)) * Jw W D = Jw W D := by
  ext y d
  rw [workClean, mono_mul_apply]
  simp only [id, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  by_cases hy : y ∘ Sum.inl = zb
  · rw [if_pos hy]
  · rw [if_neg hy]
    simp only [Jw, bemb_apply]
    rw [if_neg]
    intro h; apply hy; rw [h]; rfl

lemma Jw_mul_conjTranspose : Jw W D * (Jw W D)ᴴ = workClean := by
  ext y y'
  rw [Matrix.mul_apply]
  simp only [Jw, conjTranspose_apply, bemb_apply, workClean, mono_apply, id]
  by_cases hyy : y = y'
  · subst hyy
    rw [if_pos rfl]
    by_cases hy : y ∘ Sum.inl = zb
    · rw [if_pos hy, Finset.sum_eq_single (y ∘ Sum.inr)]
      · have : y = Sum.elim zb (y ∘ Sum.inr) := by
          rw [← hy]; funext v; cases v <;> rfl
        rw [if_pos this]; simp
      · intro d _ hd
        rw [if_neg]; · simp
        intro h; apply hd; rw [h]; rfl
      · simp
    · rw [if_neg hy]
      apply Finset.sum_eq_zero
      intro d _
      rw [if_neg]; · simp
      intro h; apply hy; rw [h]; rfl
  · rw [if_neg hyy]
    apply Finset.sum_eq_zero
    intro d _
    by_cases h1 : y = Sum.elim zb d
    · rw [if_pos h1]
      have : ¬ y' = Sum.elim zb d := fun h2 => hyy (h1.trans h2.symm)
      rw [if_neg this]; simp
    · rw [if_neg h1]; simp

lemma Jw_isometry : (Jw W D)ᴴ * Jw W D = 1 := by
  apply conjTranspose_bemb_mul_bemb
  intro d d' h
  funext v
  exact congrFun h (Sum.inr v)

lemma embAt_add (v : Bits (Fin t)) (Y Y' : Matrix (Bits (W ⊕ D)) K ℂ) :
    embAt v (Y + Y') = embAt v Y + embAt v Y' := by
  ext z c; simp only [embAt, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

lemma suppTs_embAt (v : Bits (Fin t)) (Y : Matrix (Bits (W ⊕ D)) K ℂ) :
    SuppTs {v} (embAt v Y) := by
  intro z c h
  simp only [embAt, Matrix.of_apply] at h
  split_ifs at h with hz
  · exact hz
  · exact absurd rfl h

lemma SuppTs.mono' {S S' : Set (Bits (Fin t))} (hS : S ⊆ S')
    {X : Matrix (Bits (Fin t ⊕ (W ⊕ D))) K ℂ} (hX : SuppTs S X) : SuppTs S' X :=
  fun z c h => hS (hX z c h)

lemma SuppTs.add {S : Set (Bits (Fin t))} {X X' : Matrix (Bits (Fin t ⊕ (W ⊕ D))) K ℂ}
    (hX : SuppTs S X) (hX' : SuppTs S X') : SuppTs S (X + X') := by
  intro z c h
  rw [Matrix.add_apply] at h
  by_cases h1 : X z c = 0
  · rw [h1, zero_add] at h; exact hX' z c h
  · exact hX z c h1

/-! ### The induction -/

/-- The invariant of the timestamped product. -/
theorem tsProd_mul (l : List (Bits (Fin t) × Op (W ⊕ D)))
    (hnz : ∀ p ∈ l, p.1 ≠ zb) (hnd : (l.map Prod.fst).Nodup) :
    ∀ (S : Set (Bits (Fin t))) (N : Matrix (Bits D) K ℂ)
      (X : Matrix (Bits (Fin t ⊕ (W ⊕ D))) K ℂ), zb ∉ S → (∀ p ∈ l, p.1 ∉ S) → SuppTs S X →
      ∃ X' : Matrix (Bits (Fin t ⊕ (W ⊕ D))) K ℂ,
        SuppTs {v | v ∈ S ∨ v ∈ l.map Prod.fst} X' ∧
        tsProd l * (embAt zb (Jw W D * N) + X) = embAt zb (Jw W D * (blockProd l * N)) + X' := by
  induction l with
  | nil =>
    intro S N X _ _ hX
    refine ⟨X, hX.mono' (fun v hv => Or.inl hv), ?_⟩
    simp [tsProd, blockProd]
  | cons p rest ih =>
    intro S N X h0 hS hX
    obtain ⟨κ, B⟩ := p
    have hκ : κ ≠ zb := hnz (κ, B) List.mem_cons_self
    have hκS : κ ∉ S := hS (κ, B) List.mem_cons_self
    rw [List.map_cons, List.nodup_cons] at hnd
    -- one step
    have hX1 := hX.onSys B
    have hstep : tsStep κ B * (embAt zb (Jw W D * N) + X) =
        embAt zb (Jw W D * (((Jw W D)ᴴ * B * Jw W D) * N)) +
          (embAt κ ((1 - workClean) * (B * (Jw W D * N))) + onSys B * X) := by
      rw [tsStep, Matrix.mul_assoc, Matrix.mul_add, onSys_mul_embAt, Matrix.mul_add,
        tsSwap_mul_embAt_zero κ hκ, tsSwap_mul_of_supp h0 κ hκ hκS hX1, add_assoc]
      congr 2
      rw [← Jw_mul_conjTranspose]
      simp only [Matrix.mul_assoc]
    -- apply the induction hypothesis
    set S' : Set (Bits (Fin t)) := insert κ S with hS'
    have h0' : zb ∉ S' := by
      rw [hS', Set.mem_insert_iff]; rintro (h | h)
      · exact hκ h.symm
      · exact h0 h
    have hS'' : ∀ p ∈ rest, p.1 ∉ S' := by
      intro p hp hpS
      rw [hS', Set.mem_insert_iff] at hpS
      rcases hpS with h | h
      · have hm := List.mem_map_of_mem (f := Prod.fst) hp
        rw [h] at hm
        exact hnd.1 hm
      · exact hS p (List.mem_cons_of_mem _ hp) h
    have hX' : SuppTs S' (embAt κ ((1 - workClean) * (B * (Jw W D * N))) + onSys B * X) := by
      apply SuppTs.add
      · exact (suppTs_embAt κ _).mono' (fun v hv => by
          rw [Set.mem_singleton_iff] at hv; rw [hv]; exact Set.mem_insert _ _)
      · exact hX1.mono' (fun v hv => Set.mem_insert_of_mem _ hv)
    obtain ⟨X'', hX'', heq⟩ := ih (fun p hp => hnz p (List.mem_cons_of_mem _ hp)) hnd.2 S'
      (((Jw W D)ᴴ * B * Jw W D) * N) _ h0' hS'' hX'
    refine ⟨X'', hX''.mono' ?_, ?_⟩
    · intro v hv
      rcases hv with hv | hv
      · rw [hS', Set.mem_insert_iff] at hv
        rcases hv with hv | hv
        · right; rw [hv]; exact List.mem_cons_self
        · left; exact hv
      · right; exact List.mem_cons_of_mem _ hv
    · show tsProd rest * tsStep κ B * (embAt zb (Jw W D * N) + X) =
        embAt zb (Jw W D * (blockProd rest * ((Jw W D)ᴴ * B * Jw W D) * N)) + X''
      rw [Matrix.mul_assoc, hstep, heq]
      simp only [Matrix.mul_assoc]

lemma embAt_conjTranspose_mul {K' : Type*} (v : Bits (Fin t)) (Y : Matrix (Bits (W ⊕ D)) K ℂ)
    (Y' : Matrix (Bits (W ⊕ D)) K' ℂ) : (embAt v Y)ᴴ * embAt v Y' = Yᴴ * Y' := by
  ext c c'
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_bits_sum, Finset.sum_eq_single v]
  · simp [embAt]
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro y _
    simp [embAt, hu]
  · simp

lemma embAt_conjTranspose_mul_of_supp {K' : Type*} {S : Set (Bits (Fin t))} (v : Bits (Fin t))
    (hv : v ∉ S) (Y : Matrix (Bits (W ⊕ D)) K ℂ) {X : Matrix (Bits (Fin t ⊕ (W ⊕ D))) K' ℂ}
    (hX : SuppTs S X) : (embAt v Y)ᴴ * X = 0 := by
  ext c c'
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro z _
  simp only [embAt, conjTranspose_apply, Matrix.of_apply]
  by_cases hz : z ∘ Sum.inl = v
  · have : X z c' = 0 := by
      by_contra hne
      exact hv (hz ▸ hX z c' hne)
    rw [this, mul_zero]
  · rw [if_neg hz, star_zero, zero_mul]

/-- **Section 4.4.** The all-clean block of the timestamped product is the ordered product of the
clean compressions. -/
theorem tsProd_block (l : List (Bits (Fin t) × Op (W ⊕ D)))
    (hnz : ∀ p ∈ l, p.1 ≠ zb) (hnd : (l.map Prod.fst).Nodup) :
    (embAt (t := t) zb (Jw W D))ᴴ * tsProd l * embAt zb (Jw W D) = blockProd l := by
  obtain ⟨X', hX', heq⟩ := tsProd_mul l hnz hnd ∅ (1 : Matrix (Bits D) (Bits D) ℂ) 0
    (Set.notMem_empty _) (fun _ _ h => h) (fun _ _ h => absurd rfl h)
  rw [Matrix.mul_one, add_zero, Matrix.mul_one] at heq
  have hz : zb ∉ {v : Bits (Fin t) | v ∈ (∅ : Set (Bits (Fin t))) ∨ v ∈ l.map Prod.fst} := by
    rintro (h | h)
    · exact h
    · obtain ⟨p, hp, hp1⟩ := List.mem_map.1 h
      exact hnz p hp hp1
  rw [Matrix.mul_assoc, heq, Matrix.mul_add, embAt_conjTranspose_mul,
    embAt_conjTranspose_mul_of_supp zb hz _ hX', add_zero, ← Matrix.mul_assoc, Jw_isometry,
    Matrix.one_mul]

/-- The timestamped product of unitaries is unitary. -/
lemma tsProd_mem_unitaryGroup (l : List (Bits (Fin t) × Op (W ⊕ D)))
    (hnz : ∀ p ∈ l, p.1 ≠ zb) (hU : ∀ p ∈ l, p.2 ∈ Matrix.unitaryGroup (Bits (W ⊕ D)) ℂ) :
    tsProd l ∈ Matrix.unitaryGroup (Bits (Fin t ⊕ (W ⊕ D))) ℂ := by
  induction l with
  | nil => exact one_mem _
  | cons p rest ih =>
    obtain ⟨κ, B⟩ := p
    have hκ : κ ≠ zb := hnz (κ, B) List.mem_cons_self
    refine mul_mem (ih (fun q hq => hnz q (List.mem_cons_of_mem _ hq))
      (fun q hq => hU q (List.mem_cons_of_mem _ hq))) (mul_mem ?_ ?_)
    · have := mono_equiv_mem_unitaryGroup (⟨tsSwapFn κ, tsSwapFn κ, tsSwapFn_invol κ hκ,
        tsSwapFn_invol κ hκ⟩ : Bits (Fin t ⊕ (W ⊕ D)) ≃ Bits (Fin t ⊕ (W ⊕ D))) (fun _ => 1)
        (fun _ => by simp)
      unfold tsSwap
      simpa using this
    · exact selectOp_mem_unitaryGroup' _ (fun _ => hU (κ, B) List.mem_cons_self)

end Logical

end Graded
