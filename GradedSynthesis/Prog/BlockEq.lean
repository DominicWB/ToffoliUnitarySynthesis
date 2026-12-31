import GradedSynthesis.Prog.Compiler

/-!
# The clean block of a sampled program is the actual block of its sample

`Prog.sampProg_block` identifies the *errors* `‖J†(prog)J − cX‖` and `‖blk − cX'‖`; a run of the
compiler needs the blocks themselves, since its next target is computed from the actual block
of the accepted sample (`Compile.nextTgt`) and the circuit uses the clean block of the program:

* **`sampProg_block_eq`**: for `|D| ≥ q₀`, every admissible word choice, every contraction `X`
  and every sample `ω`, the clean block of the program `sampProg D hS τ θ X ω`, transported to
  the data index of the program sampler (`Xt`), **is** the actual block `blk (data) L (c Xt X) ω`
  of the tree.

The construction with a cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Prog

open Sec4 Sec4.Sched Logical

/-- **The clean block of a sampled program is the actual block of its sample.** -/
theorem sampProg_block_eq : ∃ q₀ : ℕ, ∀ (D : Type) [Fintype D] [DecidableEq D],
    q₀ ≤ Fintype.card D → ∀ (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ)
      (θ : (Sq (Fintype.card D)).WC), (Sq (Fintype.card D)).WordsOK (σC hS τ) θ cC →
      ∀ (X : Matrix (Bits D) (Bits D) ℂ), ‖X‖ ≤ 1 →
      ∀ ω : Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L,
      Xt hS ((cleanEmb D (Fin (concWork (Fintype.card D))))ᴴ * sampProg D hS τ θ X ω *
          cleanEmb D (Fin (concWork (Fintype.card D)))) =
        Sec5.blk ((Sq (Fintype.card D)).dataW (σC hS τ) θ cC) (Sq (Fintype.card D)).L
          (((cC : ℝ) : ℂ) • Xt hS X) ω := by
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hypW_eventually eStart_ge kStart_ge kStart_spec)
  refine ⟨n₁, fun D _ _ hq hS τ θ hθ X hX ω => ?_⟩
  have hP := (hn₁ (Fintype.card D + 1) (by omega)).2 (σC hS τ) θ hθ
  have hc : 0 < cC := cAmp_pos kStart
  have hcs : cC ≤ 1 / 10 ^ 5 := cAmp_small kStart_ge
  set X' := Xt hS X with hX'
  have hX'1 : ‖X'‖ ≤ 1 := by rw [hX', norm_Xt]; exact hX
  -- the leaf intervals fit for every sample
  have ht : (Sq (Fintype.card D)).tt cC 0 ≤ 1 / 16 := by
    rw [Sched.tt_zero (S := Sq (Fintype.card D)) hc, show K₁ = 108 from rfl]
    have h1 : (Sq (Fintype.card D)).rr 0 * cC ≤ 1 / 600 :=
      rr0_mul_le hc kStart_spec (Fintype.card D + 1)
    have h0 : 0 ≤ (Sq (Fintype.card D)).rr 0 * cC :=
      mul_nonneg (Sched.rr_pos (S := Sq (Fintype.card D)) 0).le hc.le
    have h2 : ((Sq (Fintype.card D)).rr 0 * cC) ^ 2 ≤ (1 / 600) ^ 2 := pow_le_pow_left₀ h0 h1 2
    nlinarith
  have hμ := μ_le_two hS hc ht (Sq (Fintype.card D)).L le_rfl
  have hM := massOK_of_adm hS hc hcs hμ hP (Sq (Fintype.card D)).L le_rfl
    (((cC : ℝ) : ℂ) • X') ω (by exact hP.root_adm X' hX'1)
  -- the clean block of the program unitary is the actual block
  have hblk := progU_block (m := (Sq (Fintype.card D)).gexp cC)
    (enc0S (Sq (Fintype.card D))) (encBS hS) (Sq (Fintype.card D)).L (Sq (Fintype.card D)).grp
    (fun k hk p => grp_encBS hS hk p) (fun k _ => rfl) (fun k hk => data_ς_jc hS cC hk) rfl
    (vw_Sq (Fintype.card D) (σC hS τ) θ) (Sq (Fintype.card D)).L le_rfl _ _ hM
  -- transport back
  unfold sampProg
  rw [clean_liftOp_wE hS]
  set B := (Jw (WWq (Fintype.card D)) (DWq (Fintype.card D)))ᴴ *
    progU (m := (Sq (Fintype.card D)).gexp cC) (enc0S (Sq (Fintype.card D))) (encBS hS)
      ((Sq (Fintype.card D)).dataW (σC hS τ) θ cC) (Sq (Fintype.card D)).L (((cC : ℝ) : ℂ) • X')
        ω *
    Jw (WWq (Fintype.card D)) (DWq (Fintype.card D)) with hB
  have e2 : Matrix.reindex (ρE hS).symm (ρE hS).symm (Matrix.reindex (ρE hS) (ρE hS) B) = B := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.symm_symm,
      Equiv.symm_comp_self, Matrix.submatrix_id_id]
  show toIx (enc0S (Sq (Fintype.card D))) (encBS hS) (Sq (Fintype.card D)).L
      (Matrix.reindex (ρE hS).symm (ρE hS).symm (Matrix.reindex (ρE hS) (ρE hS) B)) = _
  rw [e2, hB, hblk]

end Prog

end Graded
