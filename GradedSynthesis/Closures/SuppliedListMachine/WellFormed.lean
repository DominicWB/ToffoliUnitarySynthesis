import GradedSynthesis.Algo.DecodeX
import GradedSynthesis.Closures.BitMachine.Compiler.CanonLayout

/-!
# The programs of the family and their exact clean blocks

A program of the family of Proposition 3.1 is given by a pair of bases for every matrix that we
subdivide and by the rounded coefficients of every leaf. The coefficients of a leaf must fit into
the leaf circuit: `Algo.X.WFDesc` states this for every leaf of a finite description. For the
layout used by our compiler we show that the clean block of such a program is exactly the matrix
obtained from its rounded leaves by Eq. (240) and the recursion of Lemma 4.2.

* `asmTgtC`: the matrix whose recursive subdivision with the bases of the program gives its leaves;
* `genDC_asmTgtC`: the program is recovered from its bases and this matrix;
* `decBlockC_eq_blk`: the clean block of the program is the block given by the recursion;
* `wfDesc_genDC`: every program that our compiler generates is of this form.
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded.Paper.SuppliedListMachine

open CompileV3 Algo.X Prog Sec5 Depth

variable {l : ℕ}

/-- The matrix of integer leaf coefficients on the grid of the leaves. -/
noncomputable def cMatC (l : ℕ) (n : LQb (bexp l) → ℤ) : Mat (Round.shp l) 0 :=
  Matrix.of fun a a' => ⟨(n ((eLQ (enc0LC l)).symm (a, a', false)) : ℝ) * Round.gS l,
    (n ((eLQ (enc0LC l)).symm (a, a', true)) : ℝ) * Round.gS l⟩

lemma coord_cMatC (n : LQb (bexp l) → ℤ) (p : LQ (Round.shp l)) :
    coord (cMatC l n) p = (n ((eLQ (enc0LC l)).symm p) : ℝ) * Round.gS l := by
  obtain ⟨a, a', p⟩ := p
  cases p <;> rfl

/-- Rounding this matrix down on the grid gives the coefficients. -/
lemma nqG_cMatC (n : LQb (bexp l) → ℤ) :
    Round.nqG (enc0LC l) (Round.gS l) (cMatC l n) (fun _ => false) = n := by
  funext p
  unfold Round.nqG
  have e : ((enc0LC l p.1, enc0LC l p.2.1, p.2.2) : LQ (Round.shp l)) = eLQ (enc0LC l) p := rfl
  rw [e, coord_cMatC, Equiv.symm_apply_apply, mul_div_cancel_right₀ _ (gS_pos l).ne',
    Int.floor_intCast]
  simp

/-- This matrix is on the grid, so rounding does not change it. -/
lemma rnd_cMatC (n : LQb (bexp l) → ℤ) :
    rnd (Round.gS l) (cMatC l n) (fun _ => false) = cMatC l n := by
  have hg := (gS_pos l).ne'
  ext a a'
  apply Complex.ext <;>
  · simp only [rnd, cMatC, Matrix.of_apply, Sec5.rv, Bool.false_eq_true, if_false, add_zero]
    rw [mul_div_cancel_right₀ _ hg, Int.floor_intCast]

/-- **The matrix that a program block encodes before the errors of the recursion**: we assemble it
from the leaves with the bases of the program. -/
noncomputable def asmTgtC (hl : 4095 ≤ l) {F : Round.SeedFamily l} :
    (h : ℕ) → Round.FDesc F h → Mat (Round.shp l) h
  | 0, s => cMatC l (leafCoef (bexp l) (Round.KL l) s)
  | h + 1, x => (nodeTC hl x.1).Vᴴ *
      ((Round.alS l h : ℂ) • asm fun c => asmTgtC hl h (x.2 c)) * (nodeTC hl x.1).W

/-- Subdividing the assembled matrix gives the assembled matrices of the cells. -/
lemma tgt_asmTgtC (hl : 4095 ≤ l) {F : Round.SeedFamily l} {h : ℕ} (x : Round.FDesc F (h + 1))
    (c : Cell (Round.shp l) h) :
    Round.tgt (Round.alS l) (nodeTC hl x.1) (asmTgtC hl (h + 1) x) c = asmTgtC hl h (x.2 c) := by
  have hU := uni_basesTC hl (h + 1) x
  have hV : (nodeTC hl x.1).V ∈ unitaryGroup (Ix (Round.shp l) (h + 1)) ℂ := hU.1
  have hW : (nodeTC hl x.1).W ∈ unitaryGroup (Ix (Round.shp l) (h + 1)) ℂ := hU.2.1
  have hal : (Round.alS l h : ℂ) ≠ 0 := by exact_mod_cast (Depth.al_pos _ _).ne'
  have e : ∀ M : Mat (Round.shp l) (h + 1), (nodeTC hl x.1).V *
      ((nodeTC hl x.1).Vᴴ * M * (nodeTC hl x.1).W) * (nodeTC hl x.1).Wᴴ = M := by
    intro M
    simp only [Matrix.mul_assoc]
    rw [Round.unitary_right hW, Matrix.mul_one, ← Matrix.mul_assoc, Round.unitary_right hV,
      Matrix.one_mul]
  unfold Round.tgt
  rw [asmTgtC, e, ← asm_smul, blkOf_asm, smul_smul, inv_mul_cancel₀ hal, one_smul]

/-- **A program is determined by its bases and the assembled matrix.** -/
theorem genDC_asmTgtC (hl : 4095 ≤ l) {F : Round.SeedFamily l} : ∀ (h : ℕ) (x : Round.FDesc F h),
    WFDesc h x → genDC hl (Round.gS l) h (Round.seedsOf F h x) (asmTgtC hl h x) (omF l h) = x
  | 0, s, hs => by
    show Micro.encLB 7 (bexp l) (Round.KL l) (Round.nqG (enc0LC l) (Round.gS l)
      (cMatC l (leafCoef (bexp l) (Round.KL l) s)) fun _ => false) = s
    rw [nqG_cMatC]
    exact hs.enc
  | h + 1, x, hx => by
    show (x.1, fun c => genDC hl (Round.gS l) h (Round.seedsOf F h (x.2 c))
      (Round.tgt (Round.alS l) (nodeTC hl x.1) (asmTgtC hl (h + 1) x) c) (omF l h)) = x
    simp only [tgt_asmTgtC, fun c => genDC_asmTgtC hl h (x.2 c) (hx c)]

private theorem lenOKC_asmTgtC (hl : 4095 ≤ l) {F : Round.SeedFamily l} :
    ∀ (h : ℕ) (x : Round.FDesc F h), WFDesc h x →
      LenOKC hl (Round.gS l) h (Round.seedsOf F h x) (asmTgtC hl h x) (omF l h)
  | 0, s, hs => by
    show (Micro.encListB 7 (bexp l) (Round.nqG (enc0LC l) (Round.gS l)
      (cMatC l (leafCoef (bexp l) (Round.KL l) s)) fun _ => false)).length ≤ Round.KL l
    rw [nqG_cMatC]
    exact hs.len
  | h + 1, x, hx => fun c => by
    show LenOKC hl (Round.gS l) h (Round.seedsOf F h (x.2 c))
      (Round.tgt (Round.alS l) (nodeTC hl x.1) (asmTgtC hl (h + 1) x) c) (omF l h)
    rw [tgt_asmTgtC]
    exact lenOKC_asmTgtC hl h (x.2 c) (hx c)

private theorem massOKC_asmTgtC (hl : 4095 ≤ l) {F : Round.SeedFamily l} :
    ∀ (h : ℕ) (x : Round.FDesc F h), WFDesc h x →
      Round.MassOK4 (m := Round.gridExp l) (enc0LC l) (Round.gS l) (Round.alS l) h
        (basesTC hl h x) (asmTgtC hl h x) (omF l h)
  | 0, s, hs => by
    show tot (Round.nqG (enc0LC l) (Round.gS l)
      (cMatC l (leafCoef (bexp l) (Round.KL l) s)) fun _ => false) ≤ 2 ^ Round.gridExp l
    rw [nqG_cMatC]
    exact hs.tot_le
  | h + 1, x, hx => fun c => by
    show Round.MassOK4 (m := Round.gridExp l) (enc0LC l) (Round.gS l) (Round.alS l) h
      (basesTC hl h (x.2 c))
      (Round.tgt (Round.alS l) (nodeTC hl x.1) (asmTgtC hl (h + 1) x) c) (omF l h)
    rw [tgt_asmTgtC]
    exact massOKC_asmTgtC hl h (x.2 c) (hx c)

/-- The bases of a program depend only on its choice of bases. -/
lemma basesTC_seedsOf (hl : 4095 ≤ l) {F : Round.SeedFamily l} : ∀ (h : ℕ) (x : Round.FDesc F h),
    basesTC hl h (Round.seedsOf F h x) = basesTC hl h x
  | 0, _ => rfl
  | h + 1, x => by
    show (nodeTC hl x.1, fun c => basesTC hl h (Round.seedsOf F h (x.2 c))) = _
    simp only [fun c => basesTC_seedsOf hl h (x.2 c)]
    rfl

/-- **The clean block of a program is given exactly by the recursion** of Lemma 4.2, starting from
its rounded leaves. -/
theorem decBlockC_eq_blk (hl : 4095 ≤ l) {F : Round.SeedFamily l}
    (x : Round.FDesc F (kk l + 1)) (hx : WFDesc (kk l + 1) x) :
    decBlockC hl x = Round.blk (Round.gS l) (Round.alS l) (kk l + 1) (basesTC hl _ x)
      (asmTgtC hl _ x) (omF l _) := by
  have hm := massOKC_asmTgtC hl (kk l + 1) x hx
  conv_lhs => rw [← genDC_asmTgtC hl (kk l + 1) x hx]
  unfold decBlockC
  rw [decUC_genDC hl _ _ _ _ _ (lenOKC_asmTgtC hl (kk l + 1) x hx), basesTC_seedsOf]
  exact Round.progU4_block (enc0LC l) (encBLC hl) (kk l + 1) (grpLC hl)
    (fun k _ p => grpLC_encBLC hl k p) rfl (fun k _ => Round.alS_eq hl k) (kk l + 1) le_rfl
    _ _ _ (uni_basesTC hl _ x) (colOK_basesTC hl _ x) hm

/-- **Every program that our compiler generates belongs to the family**: if the leaf matrices have
the Frobenius norms required by the compiler, their rounded coefficients fit into the leaf
circuits. -/
theorem wfDesc_genDC (hl : 4095 ≤ l) {F : Round.SeedFamily l} : ∀ (h : ℕ) (S : Round.STree F h)
    (A : Mat (Round.shp l) h),
    Round.LeafTau (Round.alS l) (2 * Round.lamS l 0) h (basesTC hl h S) A →
    ∀ ω, WFDesc h (genDC hl (Round.gS l) h S A ω)
  | 0, S, A, hA, ω => ⟨Round.nqG (enc0LC l) (Round.gS l) A ω, lenOKC_of_leafTau hl 0 S A hA ω,
      massOKC_of_leafTau hl rfl (Round.gS_le l) 0 (basesTC hl 0 S) A hA ω, rfl⟩
  | h + 1, S, _, hA, ω => fun c => wfDesc_genDC hl h (S.2 c) _ (hA c) (ω c)

end Graded.Paper.SuppliedListMachine
