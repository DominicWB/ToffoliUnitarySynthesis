import GradedSynthesis.Algo.Stage
import GradedSynthesis.Algo.Witness

/-!
# The residual chain of the stages and the interface (Sections 3 and 8)

* `stages_fail`, `stages_ecost`: **the `P` stages fail with probability at most `P` times the
  bound of one stage and cost at most `P` times the bound of one stage plus one residual update
  in expectation**, for an invariant of the targets (norm at most `c` and dyadic sizes) that every
  accepted description passes on to the next target. Each bound is applied conditionally on the
  current target, through the accepted actual block of the previous stage; no independence
  between the stages is used.
* `trI`: the relabelling of an operator on the data wires `D` of the interface to the data index
  of the layout (an isometry); `trI_progBlock`: it maps the clean block of a finite description
  (`Round.finUnit`) to its decoded root block `Round.decBlock`.
* `accepted_of_chainOK`: **descriptions passing the root tests along the residual chain of the
  layout are accepted programs of the interface** (`Algo.Accepted`), the residuals being those
  of the actual blocks.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

open Round Sec5

/-! ### The `P` stages -/

section Stages

variable {l : ℕ} (hl : 4095 ≤ l) (F : SeedFamily l)
  (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ)
  (ac : STree F (Depth.kk l + 1) → Mat (shp l) (Depth.kk l + 1) → Om (shp l) (Depth.kk l + 1) → ℕ)
  (rc : Mat (shp l) (Depth.kk l + 1) → FDesc F (Depth.kk l + 1) → ℕ) (m : ℕ)

/-- **The `P` stages fail with probability at most `P δ`** if every stage started at a target of
the invariant fails with probability at most `δ`. -/
theorem stages_fail (Inv : Mat (shp l) (Depth.kk l + 1) → Prop) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hfail : ∀ A, Inv A → Rnd.prob (stage hl F tc ac m A) (fun o => o = none) ≤ δ)
    (hnext : ∀ A x, Inv A → Rnd.Outs (stage hl F tc ac m A) (some x) → Inv (nextT hl F A x)) :
    ∀ (P : ℕ) (A : Mat (shp l) (Depth.kk l + 1)), Inv A →
      Rnd.prob (stages hl F tc ac rc m P A) (fun o => o = none) ≤ P * δ
  | 0, A, _ => by
    simp only [stages, Nat.cast_zero, zero_mul]
    rw [Rnd.prob_eq_zero_of]
    intro a ha; rw [Rnd.outs_ret] at ha; subst ha; simp
  | P + 1, A, hA => by
    classical
    simp only [stages]
    have hPδ : (0 : ℝ) ≤ P * δ := by positivity
    refine (Rnd.prob_bind_le _ _ _ (fun o => o = none) hPδ (hfail A hA) ?_).trans
      (le_of_eq (by push_cast; ring))
    intro o ho hne
    cases o with
    | none => exact absurd rfl hne
    | some x =>
      simp only
      rw [Rnd.prob_eq, Rnd.ex_tick, Rnd.ex_bind]
      have ih := stages_fail Inv hδ0 hfail hnext P _ (hnext A x hA ho)
      rw [Rnd.prob_eq] at ih
      refine le_trans (Rnd.ex_mono _ fun r _ => ?_) ih
      simp only [Rnd.ex_ret]
      cases r with
      | none => simp
      | some ys => simp

/-- **The expected cost of the `P` stages** is at most `P (B_stage + B_res)` if every stage started
at a target of the invariant costs at most `B_stage` in expectation, every residual update after
an accepted description costs at most `B_res`, and the next target satisfies the invariant. -/
theorem stages_ecost (Inv : Mat (shp l) (Depth.kk l + 1) → Prop) {Bst Brc : ℝ} (hBrc : 0 ≤ Brc)
    (hst : ∀ A, Inv A → Rnd.ecost (stage hl F tc ac m A) ≤ Bst)
    (hrc : ∀ A x, Inv A → Rnd.Outs (stage hl F tc ac m A) (some x) → (rc A x : ℝ) ≤ Brc)
    (hnext : ∀ A x, Inv A → Rnd.Outs (stage hl F tc ac m A) (some x) → Inv (nextT hl F A x)) :
    ∀ (P : ℕ) (A : Mat (shp l) (Depth.kk l + 1)), Inv A →
      Rnd.ecost (stages hl F tc ac rc m P A) ≤ P * (Bst + Brc)
  | 0, A, _ => by simp [stages]
  | P + 1, A, hA => by
    classical
    simp only [stages]
    rw [Rnd.ecost_bind]
    have h1 := hst A hA
    have hBst : 0 ≤ Bst := (Rnd.ecost_nonneg _).trans h1
    have h2 : Rnd.ex (stage hl F tc ac m A) (fun o => Rnd.ecost (match o with
        | none => Rnd.ret none
        | some x => Rnd.tick (rc A x) (Rnd.bind (stages hl F tc ac rc m P (nextT hl F A x))
            fun r => Rnd.ret (r.map (x :: ·))))) ≤ Brc + P * (Bst + Brc) := by
      refine Rnd.ex_le_of_outs _ fun o ho => ?_
      cases o with
      | none =>
        simp only [Rnd.ecost_ret]
        positivity
      | some x =>
        simp only [Rnd.ecost_tick, Rnd.ecost_bind, Rnd.ecost_ret, Rnd.ex_const, add_zero]
        have ih := stages_ecost Inv hBrc hst hrc hnext P _ (hnext A x hA ho)
        have := hrc A x hA ho
        linarith
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    push_cast
    ring

end Stages

/-! ### The residual chain and the interface -/

section Interface

variable (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)

/-- The relabelling of the data wires of the interface to the data index of the layout. -/
noncomputable def ixE : Bits D ≃ Ix (shp (Fintype.card D)) (Depth.kk (Fintype.card D) + 1) :=
  (eBits D hl).symm.trans (Prog.encI (enc0L _) (encBL hl) (Depth.kk (Fintype.card D) + 1))

/-- **An operator on the data wires as a matrix on the data index** (an isometric relabelling). -/
noncomputable def trI (A : Op D) : Mat (shp (Fintype.card D)) (Depth.kk (Fintype.card D) + 1) :=
  Matrix.reindex (ixE D hl) (ixE D hl) A

lemma trI_sub (A B : Op D) : trI D hl (A - B) = trI D hl A - trI D hl B := by
  ext i j; simp [trI]

lemma trI_smul (c : ℂ) (A : Op D) : trI D hl (c • A) = c • trI D hl A := by
  ext i j; simp [trI]

lemma norm_trI (A : Op D) : ‖trI D hl A‖ = ‖A‖ := normB_reindex _ _

/-- **The relabelled clean block of a finite description is its decoded root block.** -/
theorem trI_progBlock (F : ∀ l, SeedFamily l)
    (x : FDesc (F (Fintype.card D)) (Depth.kk (Fintype.card D) + 1)) :
    trI D hl (Precision.progBlock (finUnit F x)) = decBlock hl x := by
  have hu : finUnit F x = liftOp (eIface D hl) (decU hl (Depth.kk (Fintype.card D) + 1) x) := by
    unfold finUnit; rw [dif_pos hl]
  rw [hu, progBlock_liftIface D hl]
  ext i j
  simp [trI, ixE, decBlock, Matrix.reindex_apply]
  rfl

/-- The residuals commute with the relabelling. -/
lemma trI_resid (A₀ : Op D) (B : ℕ → Op D) : ∀ j,
    trI D hl (Precision.resid A₀ B j) = Precision.resid (trI D hl A₀) (fun i => trI D hl (B i)) j
  | 0 => rfl
  | j + 1 => by
    simp only [Precision.resid]
    rw [trI_smul, trI_sub, trI_resid A₀ B j]

/-- The residual chain from `A₀` shifted by one step. -/
lemma resid_succ_shift {n : Type*} [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℂ)
    (B : ℕ → Matrix n n ℂ) : ∀ j, Precision.resid A₀ B (j + 1) =
      Precision.resid ((2 : ℂ) • (A₀ - B 0)) (fun i => B (i + 1)) j
  | 0 => rfl
  | j + 1 => by
    rw [Precision.resid, resid_succ_shift A₀ B j, Precision.resid]

/-- **The root tests along the chain give the accuracy of every program against its residual
target.** -/
theorem chainOK_resid {l : ℕ} (hl' : 4095 ≤ l) (F : SeedFamily l) (d : FDesc F (Depth.kk l + 1)) :
    ∀ (xs : List (FDesc F (Depth.kk l + 1))) (A : Mat (shp l) (Depth.kk l + 1)),
      ChainOK hl' F A xs → ∀ j < xs.length,
        ‖decBlock hl' (xs.getD j d) -
          Precision.resid A (fun i => decBlock hl' (xs.getD i d)) j‖ ≤ 2⁻¹ ^ 10 / 4
  | [], _, _, j, hj => absurd hj (by simp)
  | x :: xs, A, ⟨h0, hch⟩, j, hj => by
    cases j with
    | zero => simpa [Precision.resid] using h0
    | succ j =>
      have ih := chainOK_resid hl' F d xs (nextT hl' F A x) hch j (by simpa using hj)
      rw [resid_succ_shift]
      simpa [nextT] using ih

end Interface

/-- **Descriptions passing the root tests along the residual chain of the layout are accepted
programs of the interface**: for the core `KW` of the family (A4), with the residual targets
of the actual blocks, started at the relabelled initial target. -/
theorem accepted_of_chainOK {N p : ℕ} (A₀ : Op (Fin (Upper.qOf N)))
    (hl : 4095 ≤ Fintype.card (Fin (Upper.qOf N)))
    (d : FDesc (walshFam (Fintype.card (Fin (Upper.qOf N))))
      (Depth.kk (Fintype.card (Fin (Upper.qOf N))) + 1))
    (xs : List (FDesc (walshFam (Fintype.card (Fin (Upper.qOf N))))
      (Depth.kk (Fintype.card (Fin (Upper.qOf N))) + 1)))
    (hlen : xs.length = 2 ^ (Upper.kOf p + 1))
    (hch : ChainOK hl (walshFam _) (trI (Fin (Upper.qOf N)) hl A₀) xs) :
    Accepted (finCore walshFam absSupply_walshFam) N p A₀ (fun j => xs.getD j d) := by
  intro j hj
  have h := chainOK_resid hl (walshFam _) d xs _ hch j (hlen ▸ hj)
  rw [← norm_trI (Fin (Upper.qOf N)) hl, trI_sub, trI_resid]
  have e1 : ∀ i, trI (Fin (Upper.qOf N)) hl
      (Precision.progBlock ((finCore walshFam absSupply_walshFam).unit (xs.getD i d))) =
      decBlock hl (xs.getD i d) := fun i => trI_progBlock (Fin (Upper.qOf N)) hl walshFam _
  simp only [e1]
  exact h

end Algo

end Graded
