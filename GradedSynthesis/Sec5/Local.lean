import GradedSynthesis.Sec5.Hyp

/-!
# One-node facts of the fixed-error analysis

The analysis is that of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md).

* `blk_contr`: every actual block of an admissible target is a contraction (by `F_contr` and the
  unitary basis words; leaves by `leaf_contr`).
* `norm_cand_sub_le`, `exists_cand_eq`: every candidate of the sampler is within `2δ ≤ 4δ` of the
  prescribed target.
* `Good`: the good-input event `‖B̂ - B‖ ≤ C₇βλ` (`C₇ = 41`); on it `‖B̂‖ ≤ 3a`, the
  local remainder is at most `δ/2` (`norm_rem_le_of_good`) and `‖Y_v‖ ≤ 5δ`
  (`norm_birth_le_of_good`).
* `vbirth_eq_birth_of_good`: on a good input, when the kept trial is not the last allowed one, the
  virtual birth of the sampler is the birth term `Y_v`.
* `P_not_goodS_le`, `P_not_freeS`: the bad-input probability of a node averaged over its pilot
  data, and the probability `2^{-H}` that the kept trial is the last allowed one.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec5

variable {sh : Shape} {D : Data sh} {P : Par sh}

/-! ### Generic expectation tools -/

lemma norm_EM_le_E {Ω : Type*} [Fintype Ω] {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (μ : FinLaw Ω) (f : Ω → Matrix p q ℂ) : ‖μ.EM f‖ ≤ μ.E (fun ω => ‖f ω‖) := by
  unfold FinLaw.EM FinLaw.E
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (μ.nonneg ω)]

lemma EM_pi_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    {m n : Type*} (μ : ∀ i, FinLaw (S i)) (i : ι) (f : S i → Matrix m n ℂ) :
    (FinLaw.pi μ).EM (fun ω => f (ω i)) = (μ i).EM f := by
  ext a b
  rw [FinLaw.EM_apply, FinLaw.EM_apply]
  apply Complex.ext
  · rw [FinLaw.EC_re, FinLaw.EC_re]
    exact FinLaw.E_pi_apply μ i (fun s => (f s a b).re)
  · rw [FinLaw.EC_im, FinLaw.EC_im]
    exact FinLaw.E_pi_apply μ i (fun s => (f s a b).im)

lemma EM_asm {Ω : Type*} [Fintype Ω] {k : ℕ} (μ : FinLaw Ω) (C : Ω → Cell sh k → Mat sh k) :
    μ.EM (fun ω => asm (C ω)) = asm (fun c => μ.EM (fun ω => C ω c)) := by
  ext p q
  rw [FinLaw.EM_apply, asm_apply, FinLaw.EM_apply]
  rfl

lemma EM_sub' {Ω : Type*} [Fintype Ω] {m n : Type*} (μ : FinLaw Ω) (f g : Ω → Matrix m n ℂ) :
    μ.EM (fun ω => f ω - g ω) = μ.EM f - μ.EM g := by
  simp only [FinLaw.EM, smul_sub, Finset.sum_sub_distrib]

lemma EM_add' {Ω : Type*} [Fintype Ω] {m n : Type*} (μ : FinLaw Ω) (f g : Ω → Matrix m n ℂ) :
    μ.EM (fun ω => f ω + g ω) = μ.EM f + μ.EM g := FinLaw.EM_add μ f g

/-! ### Contraction -/

lemma norm_conj_le {n : Type*} [Fintype n] [DecidableEq n] {V W : Matrix n n ℂ}
    (hV : V ∈ Matrix.unitaryGroup n ℂ) (hW : W ∈ Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    ‖Vᴴ * X * W‖ ≤ ‖X‖ := by
  have h1 : ‖Vᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact opNorm_le_one_of_unitary hV
  have h2 := opNorm_le_one_of_unitary hW
  calc ‖Vᴴ * X * W‖ ≤ ‖Vᴴ‖ * ‖X‖ * ‖W‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
          (norm_nonneg _))
    _ ≤ 1 * ‖X‖ * 1 := by gcongr
    _ = ‖X‖ := by ring

lemma norm_mul_conj_le {n : Type*} [Fintype n] [DecidableEq n] {V W : Matrix n n ℂ}
    (hV : V ∈ Matrix.unitaryGroup n ℂ) (hW : W ∈ Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    ‖V * X * Wᴴ‖ ≤ ‖X‖ := by
  have h1 := opNorm_le_one_of_unitary hV
  have h2 : ‖Wᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact opNorm_le_one_of_unitary hW
  calc ‖V * X * Wᴴ‖ ≤ ‖V‖ * ‖X‖ * ‖Wᴴ‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
          (norm_nonneg _))
    _ ≤ 1 * ‖X‖ * 1 := by gcongr
    _ = ‖X‖ := by ring

/-- **Actual blocks are contractions** (for admissible targets). -/
lemma blk_contr (hP : Hyp D P) : ∀ k, k ≤ P.L → ∀ A : Mat sh k, P.Adm k A → ∀ ω : Samp sh k,
    ‖blk D k A ω‖ ≤ 1
  | 0, _, A, hA, ω => hP.leaf_contr A hA ω
  | k + 1, hk, A, hA, ω => by
    obtain ⟨κ, ω'⟩ := ω
    rw [blk_succ]
    unfold nodeBlk
    refine (norm_conj_le (hP.unit k _).1 (hP.unit k _).2 _).trans ?_
    exact hP.F_contr k (by omega) _ fun c =>
      blk_contr hP k (by omega) _ (hP.adm_child k (by omega) A hA κ c) (ω' c)

lemma norm_bhat_le (hP : Hyp D P) {k : ℕ} (hk : k < P.L) (C : Cell sh k → Mat sh k)
    (hC : ∀ c, ‖C c‖ ≤ 1) : ‖bhat D k C‖ ≤ sh.dim P.L := by
  unfold bhat
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hP.ς_pos k)]
  calc D.ς (k + 1) * ‖asm C‖ ≤ D.ς (k + 1) * (sh.R k * 1) :=
        mul_le_mul_of_nonneg_left (norm_asm_le C zero_le_one hC) (hP.ς_pos k).le
    _ ≤ sh.dim P.L := by rw [mul_one]; exact hP.ςR_le k hk

/-! ### Good inputs -/

variable (D P) in
/-- The good-input event at a node of height `k + 1` with pilot data `κ`. -/
def Good (k : ℕ) (A : Mat sh (k + 1)) (κ : PIx sh k) (ω : Cell sh k → Samp sh k) : Prop :=
  ‖inErr D k A κ ω‖ ≤ 41 * P.β * P.lam (k + 1)

variable (D P) in
/-- Good input at the root of a subtree sample (always true at a leaf). -/
def GoodS : (h : ℕ) → Mat sh h → Samp sh h → Prop
  | 0, _, _ => True
  | k + 1, A, ω => Good D P k A ω.1 ω.2

lemma cand_sub (k : ℕ) (A : Mat sh (k + 1)) (κ : PIx sh k) :
    cand D k A κ - A = shift D k A κ := by
  unfold cand; rw [add_sub_cancel_left]

lemma norm_cand_sub_le (hP : Hyp D P) {k : ℕ} (hk : k < P.L) (A : Mat sh (k + 1))
    (κ : PIx sh k) : ‖cand D k A κ - A‖ ≤ 4 * D.δ (k + 1) := by
  have hδ := hP.δ_pos k hk
  rw [cand_sub]
  exact (norm_shift_le D hδ.le (hP.clip_le k hk) A κ).trans (by linarith)

/-- Every candidate is `A + 4δ Z` with `‖Z‖ ≤ 1`. -/
lemma exists_cand_eq (hP : Hyp D P) {k : ℕ} (hk : k < P.L) (A : Mat sh (k + 1))
    (κ : PIx sh k) : ∃ Z : Mat sh (k + 1), ‖Z‖ ≤ 1 ∧
      cand D k A κ = A + ((4 * D.δ (k + 1) : ℝ) : ℂ) • Z :=
  exists_cand_eq' D (hP.δ_pos k hk) (hP.clip_le k hk) A κ

lemma bhat_eq (hP : Hyp D P) (k : ℕ) (A : Mat sh (k + 1)) (κ : PIx sh k)
    (ω : Cell sh k → Samp sh k) :
    bhat D k (fun c => blk D k (tgt D k A κ c) (ω c)) = bmat D k A κ + inErr D k A κ ω := by
  rw [← bhat_sub_bmat D k (hP.ς_pos k).ne' A κ ω]; abel

lemma norm_bhat_le_of_good (hP : Hyp D P) {k : ℕ} (hk : k < P.L) {A : Mat sh (k + 1)}
    (hA : P.Adm (k + 1) A) (κ : PIx sh k) {ω : Cell sh k → Samp sh k}
    (hg : Good D P k A κ ω) :
    ‖bhat D k (fun c => blk D k (tgt D k A κ c) (ω c))‖ ≤ 3 * P.a (k + 1) := by
  rw [bhat_eq hP]
  have h1 : ‖bmat D k A κ‖ ≤ ‖cand D k A κ‖ :=
    norm_mul_conj_le (hP.unit k _).1 (hP.unit k _).2 _
  have h2 : ‖cand D k A κ‖ ≤ ‖A‖ + 4 * D.δ (k + 1) := by
    have := norm_cand_sub_le hP hk A κ
    calc ‖cand D k A κ‖ = ‖A + (cand D k A κ - A)‖ := by rw [add_sub_cancel]
      _ ≤ ‖A‖ + ‖cand D k A κ - A‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have h3 := hP.adm_norm k hk A hA
  have h4 := hP.δ_le k hk
  have h5 := hP.lam_le k hk
  calc ‖bmat D k A κ + inErr D k A κ ω‖ ≤ ‖bmat D k A κ‖ + ‖inErr D k A κ ω‖ := norm_add_le _ _
    _ ≤ 3 * P.a (k + 1) := by unfold Good at hg; linarith

/-- On good input the local remainder is at most `δ/2`: it is not clipped (`Hyp.clip_eq`). -/
lemma norm_rem_le_of_good (hP : Hyp D P) {k : ℕ} (hk : k < P.L) {A : Mat sh (k + 1)}
    (hA : P.Adm (k + 1) A) (κ : PIx sh k) {ω : Cell sh k → Samp sh k}
    (hg : Good D P k A κ ω) : ‖rem D k A κ ω‖ ≤ D.δ (k + 1) / 2 := by
  have hb := norm_bhat_le_of_good hP hk hA κ hg
  have hr := hP.F_rem k hk _ hb
  unfold rem remC
  exact (norm_conj_le (hP.unit k (cand D k A κ)).1 (hP.unit k (cand D k A κ)).2 _).trans hr

/-- On good input, `‖Y_v‖ ≤ 5δ`. -/
lemma norm_birth_le_of_good (hP : Hyp D P) {k : ℕ} (hk : k < P.L) {A : Mat sh (k + 1)}
    (hA : P.Adm (k + 1) A) (κ : PIx sh k) {ω : Cell sh k → Samp sh k}
    (hg : Good D P k A κ ω) : ‖birth D (k + 1) A (κ, ω)‖ ≤ 5 * D.δ (k + 1) := by
  have h1 := norm_shift_le D (hP.δ_pos k hk).le (hP.clip_le k hk) A κ
  have h2 := norm_rem_le_of_good hP hk hA κ hg
  have hδ := hP.δ_pos k hk
  rw [birth_succ]
  calc ‖shift D k A κ + rem D k A κ ω‖ ≤ ‖shift D k A κ‖ + ‖rem D k A κ ω‖ := norm_add_le _ _
    _ ≤ 5 * D.δ (k + 1) := by linarith

/-- **Virtual and actual births agree** on a good input whose kept trial is not the last allowed
one. -/
lemma vbirth_eq_birth_of_good (hP : Hyp D P) : ∀ {h : ℕ}, 1 ≤ h → h ≤ P.L → ∀ {A : Mat sh h},
    P.Adm h A → ∀ {ω : Samp sh h}, GoodS D P h A ω → FreeS sh h ω →
    vbirth D h A ω = birth D h A ω
  | 0, h1, _, _, _, _, _, _ => absurd h1 (by omega)
  | k + 1, _, hL, A, hA, ω, hg, hf => by
    obtain ⟨κ, ω'⟩ := ω
    have hr := norm_rem_le_of_good hP (by omega) hA κ hg
    exact vbirth_eq_birth D A κ ω' hf (hP.clip_eq k (by omega) _ hr)

/-! ### Probabilities at one node -/

/-- An event of the first component of a `bind`. -/
lemma P_bind_fst {α β : Type*} [Fintype α] [Fintype β] (μ : FinLaw α) (ν : α → FinLaw β)
    (Q : α → Prop) : (FinLaw.bind μ ν).P {x | Q x.1} = μ.P {a | Q a} := by
  classical
  rw [FinLaw.P_bind, FinLaw.P_eq_E μ {a | Q a}]
  refine congrArg _ (funext fun a => ?_)
  rw [FinLaw.P_eq_sum]
  by_cases h : Q a
  · simp [h, (ν a).sum_one]
  · simp [h]

/-- The bad-input probability of a node, averaged over its pilot data. -/
lemma P_not_goodS_le (k : ℕ) (A : Mat sh (k + 1)) {p : ℝ}
    (hf : ∀ κ, (kidsLaw D k (tgt D k A κ)).P {ω | ¬ Good D P k A κ ω} ≤ p) :
    (law D (k + 1) A).P {ω | ¬ GoodS D P (k + 1) A ω} ≤ p := by
  rw [law_succ]
  exact FinLaw.P_bind_le _ _ _ fun κ _ => hf κ

/-- The kept trial is the last allowed one with probability `2^{-H}`. -/
lemma P_not_freeS (k : ℕ) (A : Mat sh (k + 1)) :
    (law D (k + 1) A).P {ω | ¬ FreeS sh (k + 1) ω} = (1 / 2 : ℝ) ^ sh.H k := by
  rw [law_succ]
  have e : {ω : Samp sh (k + 1) | ¬ FreeS sh (k + 1) ω} =
      {x : PIx sh k × (Cell sh k → Samp sh k) | ¬ ((x.1.1 : ℕ) < sh.H k)} := rfl
  rw [e, P_bind_fst (wts D k A) _ (fun κ : PIx sh k => ¬ ((κ.1 : ℕ) < sh.H k))]
  exact P_pil_last _ _ _

/-- At a late height the kept trial is the last allowed one with negligible probability. -/
lemma P_not_freeS_le (hP : Hyp D P) : ∀ h, 1 ≤ h → h < P.hE → ∀ A : Mat sh h,
    (law D h A).P {ω | ¬ FreeS sh h ω} ≤ Real.exp (-2 * (P.n : ℝ) ^ 2)
  | 0, h1, _, _ => absurd h1 (by omega)
  | k + 1, _, hE, A => by
    rw [P_not_freeS]
    exact hP.pil_small k hE

end Graded.Sec5
