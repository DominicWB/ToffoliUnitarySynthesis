import GradedSynthesis.Phys.Template
import GradedSynthesis.Sec11.Uni.Layout
import Mathlib.Algebra.Order.Chebyshev

/-!
# The selected family from a structured template (Lemma 11.3, root part)

The coherently selected root resources are prepared by Bell pairs and one grid (Lemma 11.2) per
root event, acting on the
output halves; the consumption circuit then executes the selected programme. With
`Σ_e w_e ≤ √H (Σ_e w_e²)^{1/2} = O(d)`, the cost is `O(d √m + m)`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

/-! ### Cardinality of the grid wires -/

namespace GridW

variable {L₁ L₂ w : ℕ}

/-- The grid wires as a sum type. -/
def equivSum (L₁ L₂ w : ℕ) : GridW L₁ L₂ w ≃
    ((Fin L₁ ⊕ Fin L₂) ⊕ (Fin w ⊕ Fin w)) ⊕
      ((Bits (Fin L₁) ⊕ Bits (Fin L₂)) ⊕ ((Bits (Fin L₁) × Fin w) ⊕ (Bits (Fin L₂) × Fin w))) where
  toFun
    | lr i => Sum.inl (Sum.inl (Sum.inl i))
    | lc j => Sum.inl (Sum.inl (Sum.inr j))
    | pa k => Sum.inl (Sum.inr (Sum.inl k))
    | pb k => Sum.inl (Sum.inr (Sum.inr k))
    | er a => Sum.inr (Sum.inl (Sum.inl a))
    | ec a => Sum.inr (Sum.inl (Sum.inr a))
    | ba a k => Sum.inr (Sum.inr (Sum.inl (a, k)))
    | bb a k => Sum.inr (Sum.inr (Sum.inr (a, k)))
  invFun
    | Sum.inl (Sum.inl (Sum.inl i)) => lr i
    | Sum.inl (Sum.inl (Sum.inr j)) => lc j
    | Sum.inl (Sum.inr (Sum.inl k)) => pa k
    | Sum.inl (Sum.inr (Sum.inr k)) => pb k
    | Sum.inr (Sum.inl (Sum.inl a)) => er a
    | Sum.inr (Sum.inl (Sum.inr a)) => ec a
    | Sum.inr (Sum.inr (Sum.inl (a, k))) => ba a k
    | Sum.inr (Sum.inr (Sum.inr (a, k))) => bb a k
  left_inv g := by cases g <;> rfl
  right_inv x := by
    rcases x with ((i | j) | (k | k)) | ((a | a) | (⟨a, k⟩ | ⟨a, k⟩)) <;> rfl

lemma card_eq (L₁ L₂ w : ℕ) : Fintype.card (GridW L₁ L₂ w) =
    L₁ + L₂ + (w + w) + (2 ^ L₁ + 2 ^ L₂ + (2 ^ L₁ * w + 2 ^ L₂ * w)) := by
  rw [Fintype.card_congr (equivSum L₁ L₂ w)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool]

end GridW

/-! ### Square-root splitting of the label -/

lemma two_pow_half_le (L : ℕ) :
    ((2 : ℝ) ^ ((L + 1) / 2) + 2 ^ (L / 2)) ≤ 3 * Real.sqrt (2 ^ L) := by
  have h1 : ((2 : ℝ) ^ ((L + 1) / 2)) ^ 2 ≤ 2 * 2 ^ L := by
    rw [← pow_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : ((2 : ℝ) ^ (L / 2)) ^ 2 ≤ 2 ^ L := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hs := Real.sqrt_nonneg (2 ^ L : ℝ)
  have hss : Real.sqrt (2 ^ L : ℝ) ^ 2 = 2 ^ L := Real.sq_sqrt (by positivity)
  have ha : (2 : ℝ) ^ ((L + 1) / 2) ≤ 2 * Real.sqrt (2 ^ L) := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    nlinarith
  have hb : (2 : ℝ) ^ (L / 2) ≤ Real.sqrt (2 ^ L) := by
    apply abs_le_of_sq_le_sq' _ hs |>.2
    nlinarith
  linarith

/-! ### General helpers -/

section Helpers

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma liftOp_mono_id' {f : κ → ι} (hf : Function.Injective f) (θ : Bits κ → ℂ) :
    liftOp f (mono id θ) = mono id fun z => θ (z ∘ f) := by
  rw [liftOp_mono hf]
  apply mono_congr
  · intro z; rfl
  · intro z _; exact extend_comp_self hf z

/-- A diagonal operator that is `1` on the support of `Y` fixes `Y`. -/
lemma mono_id_mul_of_supp {K : Type*} (θ : Bits ι → ℂ) (Y : Matrix (Bits ι) K ℂ)
    (h : ∀ z k, Y z k ≠ 0 → θ z = 1) : mono id θ * Y = Y := by
  ext z k
  simp only [mono_id_eq_diagonal, Matrix.diagonal_mul]
  by_cases hY : Y z k = 0
  · simp [hY]
  · rw [h z k hY, one_mul]

lemma mono_id_mul_bemb {μ : Type*} [Fintype μ] [DecidableEq μ] (θ : Bits ι → ℂ)
    (g : Bits μ → Bits ι) :
    mono id θ * bemb g = bemb g * mono id (θ ∘ g) := by
  unfold bemb
  rw [mono_mul_mono, mono_mul_mono]
  apply mono_congr
  · intro y; simp
  · intro _ _; rfl

/-- Lifting a gadget identity that holds on clean inputs. -/
lemma liftOp_mul_of_clean {f : κ → ι} (hf : Function.Injective f) {M M' : Op κ}
    (Pc : Bits κ → Prop) [DecidablePred Pc]
    (hM : M * mono id (fun u => if Pc u then 1 else 0) =
      M' * mono id (fun u => if Pc u then 1 else 0))
    {K : Type*} (Y : Matrix (Bits ι) K ℂ) (hY : ∀ z k, Y z k ≠ 0 → Pc (z ∘ f)) :
    liftOp f M * Y = liftOp f M' * Y := by
  have hPY : liftOp f (mono id fun u => if Pc u then 1 else 0) * Y = Y := by
    rw [liftOp_mono_id' hf]
    apply mono_id_mul_of_supp
    intro z k hz
    simp [hY z k hz]
  rw [← hPY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← liftOp_mul hf, ← liftOp_mul hf, hM]

end Helpers

/-! ### The family construction -/

namespace FamilyBuild

variable {D : Type} [Fintype D] [DecidableEq D] {L wk : ℕ} {T : Type} [Fintype T]
  [DecidableEq T] {H : ℕ} {w : Fin H → ℕ}

/-- Persistent wires of the family. -/
abbrev Pers (D : Type) (L wk : ℕ) := Fin L ⊕ (D ⊕ Fin wk)

/-- Temporary wires of the root grids. -/
abbrev GT (L : ℕ) (w : Fin H → ℕ) := Σ e : Fin H, GridW ((L + 1) / 2) (L / 2) (w e)

/-- All wires. -/
abbrev Big (D : Type) (L wk : ℕ) (T : Type) (w : Fin H → ℕ) := Pers D L wk ⊕ (T ⊕ GT L w)

lemma split (L : ℕ) : (L + 1) / 2 + L / 2 = L := by omega

/-- Label wire of row bit `i`. -/
def rowW (L : ℕ) (i : Fin ((L + 1) / 2)) : Fin L := Fin.cast (split L) (Fin.castAdd (L / 2) i)

/-- Label wire of column bit `j`. -/
def colW (L : ℕ) (j : Fin (L / 2)) : Fin L := Fin.cast (split L) (Fin.natAdd ((L + 1) / 2) j)

/-- The label assembled from row and column bits. -/
def joinLab (r : Bits (Fin ((L + 1) / 2))) (c : Bits (Fin (L / 2))) : Bits (Fin L) :=
  fun i => Fin.append r c (Fin.cast (split L).symm i)

lemma joinLab_comp (x : Bits (Fin L)) : joinLab (x ∘ rowW L) (x ∘ colW L) = x := by
  funext i
  unfold joinLab
  obtain ⟨i', rfl⟩ : ∃ i', i = Fin.cast (split L) i' := ⟨Fin.cast (split L).symm i, by simp⟩
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i'
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

lemma rowW_injective (L : ℕ) : Function.Injective (rowW L) := by
  intro a b h
  simpa [rowW] using h

lemma colW_injective (L : ℕ) : Function.Injective (colW L) := by
  intro a b h
  simpa [rowW, colW] using h

lemma rowW_ne_colW (L : ℕ) (i : Fin ((L + 1) / 2)) (j : Fin (L / 2)) : rowW L i ≠ colW L j := by
  intro h
  have := congrArg Fin.val h
  simp only [rowW, colW, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at this
  have := i.isLt
  omega

/-- The wire map of the grid for root event `e`. -/
def gmap (D : Type) (L wk : ℕ) (lay : ResLayout T H w) (e : Fin H) :
    GridW ((L + 1) / 2) (L / 2) (w e) → Big D L wk T w
  | .lr i => Sum.inl (Sum.inl (rowW L i))
  | .lc j => Sum.inl (Sum.inl (colW L j))
  | .pa k => Sum.inr (Sum.inl (lay.O e (Fin.castAdd (w e) k)))
  | .pb k => Sum.inr (Sum.inl (lay.O e (Fin.natAdd (w e) k)))
  | g => Sum.inr (Sum.inr ⟨e, g⟩)

lemma gmap_injective (lay : ResLayout T H w) (e : Fin H) :
    Function.Injective (gmap D L wk lay e) := by
  have hO := lay.O_injective e
  have hca : ∀ a b : Fin (w e), (Fin.castAdd (w e) a : Fin (w e + w e)) ≠ Fin.natAdd (w e) b := by
    intro a b h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    have := a.isLt
    omega
  intro g g' h
  cases g <;> cases g' <;> simp only [gmap, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    Sigma.mk.inj_iff, heq_eq_eq, true_and, GridW.lr.injEq, GridW.lc.injEq, GridW.pa.injEq,
    GridW.pb.injEq, GridW.er.injEq, GridW.ec.injEq, GridW.ba.injEq, GridW.bb.injEq] at h ⊢
  all_goals first
    | exact rowW_injective L h
    | exact colW_injective L h
    | exact rowW_ne_colW L _ _ h
    | exact rowW_ne_colW L _ _ h.symm
    | exact Fin.castAdd_injective _ _ (hO h)
    | exact Fin.natAdd_injective _ _ (hO h)
    | exact hca _ _ (hO h)
    | exact hca _ _ (hO h).symm
    | exact h

/-- The embedding of the consumption circuit's wires. -/
def emb (D : Type) (L wk : ℕ) (T : Type) (w : Fin H → ℕ) : Pers D L wk ⊕ T → Big D L wk T w :=
  Sum.map id Sum.inl

lemma emb_injective : Function.Injective (emb D L wk T w) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

/-- The grids of all root events. -/
def gridGates (lay : ResLayout T H w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    List (Gate (Big D L wk T w)) :=
  (List.finRange H).flatMap fun e =>
    (Circ.grid fun r c => F (joinLab r c) e).map (Gate.map (gmap D L wk lay e))

/-- Resource preparation: Bell pairs, then the grids. -/
def prep (lay : ResLayout T H w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    List (Gate (Big D L wk T w)) :=
  (lay.bellGates (P := Pers D L wk)).map (Gate.map (emb D L wk T w)) ++ gridGates lay F

/-- The selected-module phase on the big wires. -/
noncomputable def phaseBig (lay : ResLayout T H w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) (z : Bits (Big D L wk T w)) :
    ZMod 2 :=
  ∑ e, Circ.zbil (F (z ∘ Sum.inl ∘ Sum.inl) e) (z ∘ emb D L wk T w ∘ lay.portA e)
    (z ∘ emb D L wk T w ∘ lay.portB e)

/-- Inputs whose grid temporaries are clean. -/
def GClean (z : Bits (Big D L wk T w)) : Prop := ∀ g : GT L w, z (Sum.inr (Sum.inr g)) = false

lemma gclean_gmap (lay : ResLayout T H w) (e : Fin H) (z : Bits (Big D L wk T w))
    (hz : GClean z) : GridW.Clean (z ∘ gmap D L wk lay e) :=
  ⟨fun i => hz _, fun j => hz _, fun i k => hz _, fun j l => hz _⟩

open Classical in
/-- One root grid acts as its selected module on inputs with clean grid temporaries. -/
lemma grid_event (lay : ResLayout T H w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) (e : Fin H) {K : Type*}
    (Y : Matrix (Bits (Big D L wk T w)) K ℂ) (hY : ∀ z k, Y z k ≠ 0 → GClean z) :
    Circ.listOp ((Circ.grid fun r c => F (joinLab r c) e).map (Gate.map (gmap D L wk lay e))) * Y =
      mono id (fun z => sgn (Circ.zbil (F (z ∘ Sum.inl ∘ Sum.inl) e)
        (z ∘ emb D L wk T w ∘ lay.portA e) (z ∘ emb D L wk T w ∘ lay.portB e))) * Y := by
  rw [Circ.listOp_map (gmap_injective lay e)]
  set Fe : Bits (Fin ((L + 1) / 2)) → Bits (Fin (L / 2)) → Matrix (Fin (w e)) (Fin (w e)) (ZMod 2) :=
    fun r c => F (joinLab r c) e with hFe
  have hclean : Circ.listOp (Circ.grid Fe) * mono id (fun u => if GridW.Clean u then 1 else 0) =
      (mono id fun u => sgn (Circ.zbil (Fe (u ∘ GridW.lr) (u ∘ GridW.lc)) (u ∘ GridW.pa)
        (u ∘ GridW.pb))) * mono id (fun u => if GridW.Clean u then 1 else 0) := by
    apply Circ.listOp_grid_mul
    intro u u' hu
    simp only [mono_apply, id] at hu
    by_cases h1 : u = u'
    · subst h1
      by_contra h2
      simp [h2] at hu
    · simp [h1] at hu
  rw [liftOp_mul_of_clean (gmap_injective lay e) GridW.Clean hclean Y
    (fun z k hzk => gclean_gmap lay e z (hY z k hzk)), liftOp_mono_id' (gmap_injective lay e)]
  congr 2
  funext z
  have h1 : (z ∘ gmap D L wk lay e) ∘ GridW.lr = (z ∘ Sum.inl ∘ Sum.inl) ∘ rowW L := rfl
  have h2 : (z ∘ gmap D L wk lay e) ∘ GridW.lc = (z ∘ Sum.inl ∘ Sum.inl) ∘ colW L := rfl
  simp only [hFe]
  rw [h1, h2, joinLab_comp]
  rfl

lemma gclean_of_bemb {K : Type*} (X : Matrix (Bits (Pers D L wk ⊕ T)) K ℂ) :
    ∀ z k, (bemb (zeroExt (emb D L wk T w)) * X) z k ≠ 0 → GClean z := by
  intro z k hz g
  rw [bemb_mul_apply] at hz
  by_contra hg
  apply hz
  apply Finset.sum_eq_zero
  intro y _
  rw [if_neg]
  rintro rfl
  apply hg
  rw [zeroExt_apply_of_not_mem]
  rintro ⟨a, ha⟩
  rcases a with p | t <;> simp [emb] at ha

lemma gclean_mono_id {K : Type*} (θ : Bits (Big D L wk T w) → ℂ)
    (Y : Matrix (Bits (Big D L wk T w)) K ℂ) (hY : ∀ z k, Y z k ≠ 0 → GClean z) :
    ∀ z k, (mono id θ * Y) z k ≠ 0 → GClean z := by
  intro z k hz
  simp only [mono_id_eq_diagonal, Matrix.diagonal_mul] at hz
  exact hY z k (right_ne_zero_of_mul hz)

/-- All root grids together. -/
lemma gridGates_spec (lay : ResLayout T H w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) {K : Type*}
    (Y : Matrix (Bits (Big D L wk T w)) K ℂ) (hY : ∀ z k, Y z k ≠ 0 → GClean z) :
    Circ.listOp (gridGates (D := D) (wk := wk) lay F) * Y =
      mono id (fun z => sgn (phaseBig lay F z)) * Y := by
  have key : ∀ (l : List (Fin H)) (Y : Matrix (Bits (Big D L wk T w)) K ℂ),
      (∀ z k, Y z k ≠ 0 → GClean z) →
      Circ.listOp (l.flatMap fun e =>
        (Circ.grid fun r c => F (joinLab r c) e).map (Gate.map (gmap D L wk lay e))) * Y =
      mono id (fun z => sgn ((l.map fun e => Circ.zbil (F (z ∘ Sum.inl ∘ Sum.inl) e)
        (z ∘ emb D L wk T w ∘ lay.portA e) (z ∘ emb D L wk T w ∘ lay.portB e)).sum)) * Y := by
    intro l
    induction l with
    | nil =>
      intro Y _
      simp only [List.flatMap_nil, Circ.listOp, List.map_nil, List.sum_nil, sgn_zero]
      rw [mono_id_one]
    | cons e l ih =>
      intro Y hY
      rw [List.flatMap_cons, Circ.listOp_append, Matrix.mul_assoc, grid_event lay F e Y hY,
        ih _ (gclean_mono_id _ Y hY), ← Matrix.mul_assoc, mono_mul_mono]
      congr 1
      apply mono_congr
      · intro z
        simp only [id, List.map_cons, List.sum_cons, sgn_add]
        ring
      · intro _ _; rfl
  rw [gridGates, key _ Y hY]
  simp only [phaseBig, Fin.sum_univ_def]

/-- The clean embedding of all wires factors through the consumption wires. -/
lemma cleanBig_eq :
    cleanEmb (Pers D L wk) (T ⊕ GT L w) =
      bemb (zeroExt (emb D L wk T w)) * cleanEmb (Pers D L wk) T := by
  rw [cleanEmb_eq, cleanEmb_eq, bemb_mul_bemb]
  congr 1
  funext x
  rw [Function.comp_apply, zeroExt_zeroExt emb_injective Sum.inl_injective]
  rfl

/-- **Resource preparation.** Bell pairs and one grid per root event prepare the coherently
selected root resources. -/
theorem prep_spec (lay : ResLayout T H w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    Circ.listOp (prep (D := D) (wk := wk) lay F) * cleanEmb (Pers D L wk) (T ⊕ GT L w) =
      bemb (zeroExt (emb D L wk T w)) * lay.resEmb Sum.inl F := by
  rw [prep, Circ.listOp_append, Circ.listOp_map emb_injective, cleanBig_eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (liftOp _ _), liftOp_mul_bemb_zeroExt emb_injective, Matrix.mul_assoc,
    gridGates_spec lay F _ (gclean_of_bemb _), ← Matrix.mul_assoc, mono_id_mul_bemb,
    Matrix.mul_assoc]
  congr 1
  unfold ResLayout.resEmb
  rw [Matrix.mul_assoc]
  congr 1
  unfold ResLayout.selMod
  congr 1
  funext y
  simp only [Function.comp_apply, phaseBig]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  have h1 : zeroExt (emb D L wk T w) y ∘ emb D L wk T w = y := zeroExt_comp emb_injective y
  have h2 : zeroExt (emb D L wk T w) y ∘ Sum.inl ∘ Sum.inl = y ∘ Sum.inl ∘ Sum.inl := by
    funext i
    exact zeroExt_apply_image emb_injective y (Sum.inl (Sum.inl i))
  have h3 : ∀ p : Fin (w e) → Pers D L wk ⊕ T,
      zeroExt (emb D L wk T w) y ∘ emb D L wk T w ∘ p = y ∘ p := by
    intro p; rw [← Function.comp_assoc, h1]
  have h2' : (zeroExt (emb D L wk T w) y ∘ Sum.inl) ∘ Sum.inl = y ∘ Sum.inl ∘ Sum.inl := h2
  rw [h3, h3, h2]

lemma cost_bellGates (lay : ResLayout T H w) :
    (((lay.bellGates (P := Pers D L wk)).map (Gate.map (emb D L wk T w))).map Gate.cost).sum
      = 0 := by
  apply List.sum_eq_zero
  intro c hc
  simp only [List.map_map, List.mem_map, Function.comp_apply, Gate.cost_map] at hc
  obtain ⟨g, hg, rfl⟩ := hc
  simp only [ResLayout.bellGates, List.mem_flatMap, List.mem_append, Circ.hReg, Circ.cxReg,
    List.mem_map] at hg
  obtain ⟨e, -, hg⟩ := hg
  rcases hg with hg | ⟨p, -, rfl⟩
  · unfold Circ.hLayer at hg
    simp only [List.mem_map] at hg
    obtain ⟨_, _, rfl⟩ := hg
    rfl
  · rfl

lemma cost_gridGates (lay : ResLayout T H w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    ((gridGates (D := D) (wk := wk) lay F).map Gate.cost).sum ≤
      ∑ e, 2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) * (1 + w e) := by
  unfold gridGates
  rw [Circ.sum_map_flatMap, Fin.sum_univ_def]
  apply List.sum_le_sum
  intro e _
  rw [List.map_map]
  have hc : (Gate.cost ∘ Gate.map (gmap D L wk lay e)) = Gate.cost := funext (Gate.cost_map _)
  rw [hc, Circ.cost_grid]
  have h1 : 2 ^ ((L + 1) / 2) - 1 ≤ 2 ^ ((L + 1) / 2) := Nat.sub_le _ 1
  have h2 : 2 ^ (L / 2) - 1 ≤ 2 ^ (L / 2) := Nat.sub_le _ 1
  calc 2 * (2 ^ ((L + 1) / 2) - 1 + (2 ^ (L / 2) - 1) +
        (2 ^ ((L + 1) / 2) * w e + 2 ^ (L / 2) * w e))
      ≤ 2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2) +
        (2 ^ ((L + 1) / 2) * w e + 2 ^ (L / 2) * w e)) := by gcongr
    _ = 2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) * (1 + w e) := by ring

lemma card_GT : Fintype.card (GT L w) ≤
    ∑ e, (L + 2 * w e + (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) * (1 + w e)) := by
  rw [Fintype.card_sigma]
  apply Finset.sum_le_sum
  intro e _
  rw [GridW.card_eq]
  have := split L
  nlinarith

end FamilyBuild

/-- Cauchy–Schwarz for the root widths. -/
lemma sum_width_le {H : ℕ} (w : Fin H → ℕ) {A d : ℝ} (hA : 0 ≤ A) (hd : 0 ≤ d)
    (harea : (∑ e, ((w e : ℕ) : ℝ) ^ 2) ≤ A * d ^ 2) :
    (∑ e, (w e : ℝ)) ≤ Real.sqrt (H * A) * d := by
  have hcs : (∑ e, (w e : ℝ)) ^ 2 ≤ H * (A * d ^ 2) := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun e => (w e : ℝ))
    simp only [Finset.card_univ, Fintype.card_fin] at this
    calc (∑ e, (w e : ℝ)) ^ 2 ≤ H * ∑ e, (w e : ℝ) ^ 2 := this
      _ ≤ H * (A * d ^ 2) := by gcongr
  have h0 : 0 ≤ ∑ e, (w e : ℝ) := Finset.sum_nonneg fun e _ => Nat.cast_nonneg _
  rw [← Real.sqrt_sq h0, ← Real.sqrt_sq hd, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc (∑ e, (w e : ℝ)) ^ 2 ≤ H * (A * d ^ 2) := hcs
    _ = H * A * d ^ 2 := by ring

namespace FamilyBuild

variable {D : Type} [Fintype D] [DecidableEq D] {L wk : ℕ} {T : Type} [Fintype T]
  [DecidableEq T] {H : ℕ} {w : Fin H → ℕ}

/-- Relabelling of all temporaries onto `Fin t`. -/
noncomputable def relab (D : Type) (L wk : ℕ) (T : Type) [Fintype T] (w : Fin H → ℕ) :
    Big D L wk T w → Pers D L wk ⊕ Fin (Fintype.card (T ⊕ GT L w)) :=
  Sum.map id (Fintype.equivFin (T ⊕ GT L w))

lemma relab_compat :
    WireCompat (relab D L wk T w) Sum.inl Sum.inl id where
  inj_f := Sum.map_injective.2 ⟨Function.injective_id, (Fintype.equivFin _).injective⟩
  inj_i₁ := Sum.inl_injective
  inj_i₂ := Sum.inl_injective
  inj_h := Function.injective_id
  comm := fun _ => rfl
  temp := by
    intro x hx
    rcases x with p | τ
    · exact absurd ⟨p, rfl⟩ hx
    · rintro ⟨q, hq⟩; cases hq

/-- The full family circuit for one mode. -/
noncomputable def famCirc (lay : ResLayout T H w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    (c : Circ (Pers D L wk ⊕ T)) : Circ (Pers D L wk ⊕ Fin (Fintype.card (T ⊕ GT L w))) :=
  ((Circ.ofList (prep (D := D) (wk := wk) lay F)).seq (c.map (emb D L wk T w))).map
    (relab D L wk T w)

theorem famCirc_implements (lay : ResLayout T H w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    {c : Circ (Pers D L wk ⊕ T)} {V : Op (Pers D L wk)}
    (hc : Transfers c (lay.resEmb Sum.inl F) (cleanEmb (Pers D L wk) T) V) :
    Implements (famCirc lay F c) (cleanEmb (Pers D L wk) (Fin (Fintype.card (T ⊕ GT L w)))) V := by
  have hprep : Transfers (Circ.ofList (prep (D := D) (wk := wk) lay F))
      (cleanEmb (Pers D L wk) (T ⊕ GT L w))
      (bemb (zeroExt (emb D L wk T w)) * lay.resEmb Sum.inl F) 1 := by
    apply transfers_ofList
    rw [Matrix.mul_one]; exact prep_spec lay F
  have h2 := Transfers.map (emb_injective (D := D) (L := L) (wk := wk) (T := T) (w := w)) hc
  rw [← cleanBig_eq] at h2
  have h3 := Transfers.seq hprep h2
  rw [Matrix.mul_one, cleanEmb_eq] at h3
  have h4 := Implements.map relab_compat h3
  rw [liftOp_id] at h4
  rw [cleanEmb_eq]
  exact h4

lemma tcount_famCirc (lay : ResLayout T H w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    (c : Circ (Pers D L wk ⊕ T)) :
    (famCirc lay F c).tcount ≤
      (∑ e, 2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) * (1 + w e)) + c.tcount := by
  unfold famCirc
  rw [Circ.tcount_map, Circ.tcount_seq, Circ.tcount_map, Circ.tcount_ofList, prep,
    List.map_append, List.sum_append, cost_bellGates, zero_add]
  have := cost_gridGates (D := D) (wk := wk) lay F
  omega

end FamilyBuild

lemma family_tcount_bound {A H q s m d X W tc : ℝ} (hA : 1 ≤ A) (hH : 0 ≤ H) (hq : 0 ≤ q)
    (hs1 : 1 ≤ s) (hsm : s ≤ m) (hd : 1 ≤ d) (hX : X ≤ 3 * s) (hX0 : 0 ≤ X) (hW : W ≤ q * d)
    (hW0 : 0 ≤ W) (htc : tc ≤ 2 * X * (H + W) + A * d) :
    tc ≤ (2 + 3 * A + 12 * H + 12 * q) * (d * s + m) := by
  have h1 : 2 * X * (H + W) ≤ 6 * s * H + 6 * s * (q * d) := by nlinarith
  have hds : d ≤ d * s := by nlinarith
  have h2 : A * d ≤ A * (d * s) := mul_le_mul_of_nonneg_left hds (by linarith)
  have h3 : 6 * s * H ≤ 12 * H * m := by nlinarith
  have h4 : 6 * s * (q * d) ≤ 12 * q * (d * s) := by nlinarith
  have hds0 : 0 ≤ d * s := by nlinarith
  have hm0 : 0 ≤ m := by linarith
  calc tc ≤ 12 * H * m + 12 * q * (d * s) + A * (d * s) := by linarith
    _ ≤ (2 + 3 * A + 12 * H + 12 * q) * (d * s + m) := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ A) hm0, mul_nonneg hH hds0,
        mul_nonneg hq hm0, mul_nonneg (by linarith : (0:ℝ) ≤ A) hds0]

lemma family_width_bound {A H q s m d X W L k wk cT cG : ℝ} (hA : 1 ≤ A) (hH : 0 ≤ H)
    (hq : 0 ≤ q) (hs1 : 1 ≤ s) (hsm : s ≤ m) (hd : 1 ≤ d) (hX : X ≤ 3 * s) (hX0 : 0 ≤ X)
    (hW : W ≤ q * d) (hW0 : 0 ≤ W) (hL : L ≤ m) (hk : k ≤ d) (hwk : wk ≤ A * d)
    (hT : cT ≤ A * d) (hG : cG ≤ H * L + 2 * W + X * (H + W)) :
    L + (k + wk) + (cT + cG) ≤ (2 + 3 * A + 12 * H + 12 * q) * (d * s + m) := by
  have hm1 : 1 ≤ m := le_trans hs1 hsm
  have hds : d ≤ d * s := by nlinarith
  have h1 : X * (H + W) ≤ 3 * s * H + 3 * s * (q * d) := by nlinarith
  have h2 : H * L ≤ H * m := by nlinarith
  have h3 : 3 * s * H ≤ 3 * H * m := by nlinarith
  have h4 : 3 * s * (q * d) ≤ 3 * q * (d * s) := by nlinarith
  have h5 : 2 * W ≤ 2 * q * (d * s) := by nlinarith
  have hds0 : 0 ≤ d * s := by nlinarith
  have hm0 : 0 ≤ m := by linarith
  have hAd : A * d ≤ A * (d * s) := mul_le_mul_of_nonneg_left hds (by linarith)
  calc L + (k + wk) + (cT + cG)
      ≤ m + d * s + 2 * (A * (d * s)) + (H * m + 2 * q * (d * s) + 3 * H * m +
          3 * q * (d * s)) := by linarith
    _ ≤ (2 + 3 * A + 12 * H + 12 * q) * (d * s + m) := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ A) hm0, mul_nonneg hH hds0,
        mul_nonneg hq hm0, mul_nonneg (by linarith : (0:ℝ) ≤ A) hds0, mul_nonneg hH hm0,
        mul_nonneg hq hds0]

end Graded
