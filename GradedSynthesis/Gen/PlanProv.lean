import GradedSynthesis.Gen.PlanPoly
import GradedSynthesis.Gen.DscAnnCost
import GradedSynthesis.Gen.InvMain

/-!
# The counted public data read by the generators (Theorem 2.2)

The public data of the recursion `Level.plan l` (Sections 5.3, 6.3, 7.1, 7.3, Lemma 6.2) are
computed once, by the counted computation `planSetupC l` (`planC` of `Gen/PlanSetup.lean` with the
constants `sc.q` and `sharpK` of Lemma 6.2 as given numbers); the generators then read them in
tables.

* **`planSetupC l`**: the counted public data; **`planSetupC_cost_le`**: for `l ≥ 4095` it costs
  at most `(2^{20} (sc.q + sharpK + 2))^{kP sc.q} · (2^l)^{kP sc.q}`, `kP q = 9 sKq q + 20`;
* `planR D`: the counted families of the annotation of the descriptions (`Dsc.PlanR`);
  **`planR_OK`**: they compute `plan l`; **`planR_costAt`**: at every height `h ≤ top` each read
  costs at most `cAt l Z = (7 l + 20)(2 cB Z + 2)` (`Dsc.PlanR.CostAt`) when
  `Z ≥ Zpl sc.q sharpK l` (`cAt_poly`: `cAt l (Zpl …) ≤ PB^7`); the inner label bits and the
  widths are table reads up to the height `top + 1` (**`planR_LinR_cost`**,
  **`planR_widR_cost`**);
* `planI D h`: the counted families of the plan data of an invocation at height `h + 1`
  (`InvG.IPl`); **`planI_OK`**: they compute the plan data at every height `h ≤ top`;
  **`planI_costAt`**: each read costs at most `cAt l Z` (`IPlCostAt`);
* the numbers of the plan read at a height (`widAtC`, `gIAtC`, `kIAtC`, `LinAtC`, `krAtC`,
  `MAtC`, `qAtC`, `RbAtC`, `rkAtC`) and the fields `ah`, `al`, `top`: **`planNum_val`** (their
  values) and **`planNum_cost`** (their costs).
-/

namespace Graded

namespace Gen

namespace Plan

open Exec Depth Level.Pub

/-- **The counted public data of the recursion at the level `l`**: `planC` with the constants
`sc.q` and `sharpK` of Lemma 6.2, used as given numbers. -/
noncomputable def planSetupC (l : ℕ) : Cnt PubData := planC sc.q sharpK l

theorem planSetupC_val (l : ℕ) : (planSetupC l).val = planV sc.q sharpK l := planC_val _ _ _

/-- **The computation of the public data is polynomial in `2^l`** (`l ≥ 4095`). -/
theorem planSetupC_cost_le {l : ℕ} (hl : 4095 ≤ l) :
    (planSetupC l).cost ≤ (2 ^ 20 * (sc.q + sharpK + 2)) ^ kP sc.q * (2 ^ l) ^ kP sc.q :=
  planC_cost_poly hl

/-! ### The families of the annotation -/

/-- **The counted families of the public data read by the annotation** (`Dsc.PlanR`): table
reads of the computed public data `D`; the group and entry encodings and the positions of the
compact addresses are the identity on ranks. -/
def planR (D : PubData) : Dsc.PlanR where
  ah := D.ah
  al := D.al
  top := D.top
  widR := widAtC D
  gIR := gIAtC D
  LinR := LinAtC D
  MR := MAtC D
  qR := qAtC D
  RbR := RbAtC D
  mR := mAtC D
  encGR _ a := encGR a
  encR _ p := encR p
  eInR _ x := eInR x

/-- **The counted families of the plan data of an invocation** at height `h + 1` (`InvG.IPl`):
the group and entry encodings and the compact addresses (the identity on ranks) and the bank and
the router of the supply at height `h`, read in its tries. -/
def planI (D : PubData) (h : ℕ) : InvG.IPl where
  encG := encGR
  enc := encR
  m' := mAtC D h
  nbr := nbrAtC D h
  eIn := eInR

/-- **A bound `c` on the cost of the reads of the plan data of an invocation** at height `h + 1`
on the arguments read. -/
structure IPlCostAt {l : ℕ} (D : InvG.IPl) (P : Level.Plan l) (c h : ℕ) : Prop where
  encG : ∀ a, (D.encG a).cost ≤ c
  enc : ∀ a, (D.enc a).cost ≤ c
  m' : ∀ a t, a < (P.sp h).M → t < Supply.nEv (P.sp h).q (Level.Hn l h) → (D.m' a t).cost ≤ c
  nbr : ∀ r k, r < (P.sp h).Rb → (D.nbr r k).cost ≤ c
  eIn : ∀ i, (D.eIn i).cost ≤ c

section Values

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

lemma planSetupC_ah : (planSetupC l).val.ah = (plan l).ah := by
  rw [planSetupC_val, plan_eq hl]; rfl

lemma planSetupC_al : (planSetupC l).val.al = (plan l).al := by
  rw [planSetupC_val, plan_eq hl]; rfl

lemma planSetupC_top : (planSetupC l).val.top = (plan l).top := by
  rw [planSetupC_val, plan_eq hl]; rfl

lemma top_eq_kk : (plan l).top = kk l := by rw [plan_eq hl]; rfl

lemma plan_gI (h : ℕ) : (plan l).gI h = planG l h := by rw [plan_eq hl]; rfl

lemma plan_kI (h : ℕ) : (plan l).kI h = planK l h := by rw [plan_eq hl]; rfl

/-- The bank read at height `h` is the bank `m'` of the supply of the plan. -/
lemma mAtC_plan (h : ℕ) (a : Fin ((plan l).sp h).M)
    (t : Fin (Supply.nEv ((plan l).sp h).q (Level.Hn l h))) :
    (mAtC (planSetupC l).val h a t).val =
      (((((plan l).sp h).m' a t).1 : ℕ), ((((plan l).sp h).m' a t).2 : ℕ)) := by
  have hS := planSpC_spec hl h
  have ha : (a : ℕ) < (planSpC sc.q sharpK l h).val.M := by rw [hS.M_eq]; exact a.2
  have ht : (t : ℕ) < (planSpC sc.q sharpK l h).val.nE := by
    rw [hS.nE_eq]; exact t.2
  rw [planSetupC_val, mAtC_val hl h ha ht]
  exact mR_val hS a t

/-- The router read at height `h` is the router of the supply of the plan. -/
lemma nbrAtC_plan (h : ℕ) (r : Fin ((plan l).sp h).Rb) (k : Fin 3) :
    (nbrAtC (planSetupC l).val h r k).val = (Rk.rk (((plan l).sp h).rt.nbr r k) : ℕ) := by
  have hS := planSpC_spec hl h
  have hr : (r : ℕ) < (planSpC sc.q sharpK l h).val.lev.R := by rw [hS.Rb_eq]; exact r.2
  rw [planSetupC_val, nbrAtC_val hl h hr k]
  exact nbrR_val hS r k

lemma planR_OK' : (planR (planV sc.q sharpK l)).OK (plan l) where
  ah := by
    show ahi l = _
    rw [plan_eq hl]; rfl
  al := by
    show alo l = _
    rw [plan_eq hl]; rfl
  top := by
    show kk l = _
    rw [plan_eq hl]; rfl
  wid h := widAtC_val hl h
  gI h := by
    show (gIAtC (planV sc.q sharpK l) h).val = _
    rw [gIAtC_val, plan_gI hl]
  Lin h := by
    show (LinAtC (planV sc.q sharpK l) h).val = _
    rw [LinAtC_val, linC_val hl]
  M h := by
    show (MAtC (planV sc.q sharpK l) h).val = _
    rw [MAtC_val, (planSpC_spec hl h).M_eq]
  q h := by
    show (qAtC (planV sc.q sharpK l) h).val = _
    rw [qAtC_val, (planSpC_spec hl h).q_eq]
  Rb h := by
    show (RbAtC (planV sc.q sharpK l) h).val = _
    rw [RbAtC_val, (planSpC_spec hl h).Rb_eq]
  m h a t := by
    have e := mAtC_plan hl h a t
    rw [planSetupC_val] at e
    exact e
  encG h a := by
    have e := encGR_val hl h (((plan l).sp h).encG.symm a)
    rw [Equiv.apply_symm_apply] at e
    exact e.symm
  enc h s := by
    have e := encR_val hl h (((plan l).sp h).enc.symm s)
    rw [Equiv.apply_symm_apply] at e
    exact e.symm
  eIn h hh x := by
    have e := eInR_val hl h hh (((plan l).eIn h hh).symm x)
    rw [Equiv.apply_symm_apply] at e
    exact e.symm

/-- **The counted families of the annotation compute the plan** (`l ≥ 4095`). -/
theorem planR_OK : (planR (planSetupC l).val).OK (plan l) := by
  rw [planSetupC_val]
  exact planR_OK' hl

/-- **The counted families of the plan data of an invocation compute the plan data** at every
height `h ≤ top` (`l ≥ 4095`). -/
theorem planI_OK (h : ℕ) (hT : h ≤ (plan l).top) :
    (planI (planSetupC l).val h).OK (plan l) h hT := by
  have hm := mAtC_plan hl h
  have hn := nbrAtC_plan hl h
  rw [planSetupC_val] at hm hn ⊢
  exact {
    encG := encGR_val hl h
    enc := encR_val hl h
    m' := hm
    nbr := hn
    eIn := eInR_val hl h hT }

/-- **The numbers of the plan read at a height** (`l ≥ 4095`): the width, the group and entry
bits of the inner label, the inner label bits, the register count `kr`, and the numbers of
groups, the square side, the bank side and the router levels of the supply. -/
theorem planNum_val (h : ℕ) :
    (widAtC (planSetupC l).val h).val = (plan l).wid h ∧
    (gIAtC (planSetupC l).val h).val = (plan l).gI h ∧
    (kIAtC (planSetupC l).val h).val = (plan l).kI h ∧
    (LinAtC (planSetupC l).val h).val = (plan l).Lin h ∧
    (krAtC (planSetupC l).val h).val = (plan l).kr h ∧
    (MAtC (planSetupC l).val h).val = ((plan l).sp h).M ∧
    (qAtC (planSetupC l).val h).val = ((plan l).sp h).q ∧
    (RbAtC (planSetupC l).val h).val = ((plan l).sp h).Rb ∧
    (rkAtC (planSetupC l).val h).val = ((plan l).sp h).rt.k := by
  have hS := planSpC_spec hl h
  rw [planSetupC_val]
  exact ⟨widAtC_val hl h, by rw [gIAtC_val, plan_gI hl], by rw [kIAtC_val, plan_kI hl],
    by rw [LinAtC_val, linC_val hl], krAtC_val hl h, by rw [MAtC_val, hS.M_eq],
    by rw [qAtC_val, hS.q_eq], by rw [RbAtC_val, hS.Rb_eq], by rw [rkAtC_val, hS.k_eq]⟩

end Values

/-! ### Costs of the reads -/

section Costs

variable {l Z : ℕ} (hl : 4095 ≤ l) (hZ : Zpl sc.q sharpK l ≤ Z)
include hl hZ

/-- **The reads of the annotation cost at most `cAt l Z`** at every height `h ≤ top`. -/
theorem planR_costAt {h : ℕ} (hh : h ≤ (plan l).top) :
    (planR (planSetupC l).val).CostAt (plan l) (cAt l Z) h := by
  rw [top_eq_kk hl] at hh
  have hS := planSpC_spec hl h
  rw [planSetupC_val]
  exact {
    wid := widAtC_cost_le hl hZ (by omega)
    gI := gIAtC_cost_le hl hZ hh
    Lin := LinAtC_cost_le hl hZ (by omega)
    M := MAtC_cost_le hl hZ hh
    q := qAtC_cost_le hl hZ hh
    Rb := RbAtC_cost_le hl hZ hh
    m := fun a t ha ht => mAtC_cost_le hl hZ hh (by rw [hS.M_eq]; exact ha)
      (by rw [hS.nE_eq]; exact ht)
    encG := fun _ _ => Nat.zero_le _
    enc := fun _ _ => Nat.zero_le _
    eIn := fun _ _ _ => Nat.zero_le _ }

/-- **The reads of the plan data of an invocation cost at most `cAt l Z`** at every height
`h ≤ top`. -/
theorem planI_costAt {h : ℕ} (hh : h ≤ (plan l).top) :
    IPlCostAt (planI (planSetupC l).val h) (plan l) (cAt l Z) h := by
  rw [top_eq_kk hl] at hh
  have hS := planSpC_spec hl h
  have hB := Zpl_two_pow hl hZ (le_refl (7 * l + 14))
  rw [planSetupC_val]
  exact {
    encG := fun _ => Nat.zero_le _
    enc := fun _ => Nat.zero_le _
    m' := fun a t ha ht => mAtC_cost_le hl hZ hh (by rw [hS.M_eq]; exact ha)
      (by rw [hS.nE_eq]; exact ht)
    nbr := fun r k hr => nbrAtC_cost_le hl hZ hh (by
      have h1 := (planSpC_bd (q₀ := sc.q) (K₀ := sharpK) hl h).R
      have h2 := NL_lt_B l
      rw [← hS.Rb_eq] at hr
      omega) k
    eIn := fun _ => Nat.zero_le _ }

/-- **The numbers of the plan read at a height `h ≤ top` cost at most `cAt l Z`.** -/
theorem planNum_cost {h : ℕ} (hh : h ≤ (plan l).top) :
    (widAtC (planSetupC l).val h).cost ≤ cAt l Z ∧
    (gIAtC (planSetupC l).val h).cost ≤ cAt l Z ∧
    (kIAtC (planSetupC l).val h).cost ≤ cAt l Z ∧
    (LinAtC (planSetupC l).val h).cost ≤ cAt l Z ∧
    (krAtC (planSetupC l).val h).cost ≤ cAt l Z ∧
    (MAtC (planSetupC l).val h).cost ≤ cAt l Z ∧
    (qAtC (planSetupC l).val h).cost ≤ cAt l Z ∧
    (RbAtC (planSetupC l).val h).cost ≤ cAt l Z ∧
    (rkAtC (planSetupC l).val h).cost ≤ cAt l Z := by
  rw [top_eq_kk hl] at hh
  rw [planSetupC_val]
  exact ⟨widAtC_cost_le hl hZ (by omega), gIAtC_cost_le hl hZ hh, kIAtC_cost_le hl hZ hh,
    LinAtC_cost_le hl hZ (by omega), krAtC_cost_le hl hZ (by omega), MAtC_cost_le hl hZ hh,
    qAtC_cost_le hl hZ hh, RbAtC_cost_le hl hZ hh, rkAtC_cost_le hl hZ hh⟩

/-- **The inner label bits are a table read up to the height `top + 1`**: each read costs at most
`cAt l Z`. -/
theorem planR_LinR_cost {h : ℕ} (hh : h ≤ (plan l).top + 1) :
    ((planR (planSetupC l).val).LinR h).cost ≤ cAt l Z := by
  rw [top_eq_kk hl] at hh
  rw [planSetupC_val]
  exact LinAtC_cost_le hl hZ hh

/-- **The widths are a table read up to the height `top + 1`**: each read costs at most
`cAt l Z`. -/
theorem planR_widR_cost {h : ℕ} (hh : h ≤ (plan l).top + 1) :
    ((planR (planSetupC l).val).widR h).cost ≤ cAt l Z := by
  rw [top_eq_kk hl] at hh
  rw [planSetupC_val]
  exact widAtC_cost_le hl hZ hh

/-- **The register count `kr` read up to the height `top + 1` costs at most `cAt l Z`.** -/
theorem planKr_cost {h : ℕ} (hh : h ≤ (plan l).top + 1) :
    (krAtC (planSetupC l).val h).cost ≤ cAt l Z := by
  rw [top_eq_kk hl] at hh
  rw [planSetupC_val]
  exact krAtC_cost_le hl hZ hh

end Costs

end Plan

end Gen

end Graded
