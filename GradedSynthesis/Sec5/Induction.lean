import GradedSynthesis.Sec5.Assemble

/-!
# The fixed-error proposition: the sampler's program distributions and one accurate circuit

The height induction of the fixed-error analysis. For every height `k < L`, every
admissible prescribed target at height `k + 1` and **each fixed** pilot data `κ` of the kept trial
(hence each fixed candidate), the input `B̂` of the node is good (`‖B̂ - B‖ ≤ 41βλ`) except with
probability at most `p(k+1)` (`fail_step`).

The failure bound expands the input error over all proper descendants (`errK_expand`) and bounds:
* the **leaf** contribution with *all internal pilot data fixed* (`leaf_tail`);
* the terms born at a **prefix** height deterministically (`norm_sum_tr_le`, the prefix bound), on
  the good events of the individual subtrees;
* the terms born at a **late** height `h`, conditioning only on the pilot data *strictly above* `h`
  (`late_tail`, via Tropp's matrix Hoeffding inequality): on the good events, and when no late
  internal node at that height keeps its last allowed trial, the births are the sampler's virtual
  births (`late_eq`), which are exactly centred given the prescribed targets and bounded by `3δ`. No
  truncated mean is discarded, and no mean of a clean block is ever computed.
A union bound over depths finishes; independence across depths is never used.

Finally (`centred_tree`): for every `‖X‖ ≤ 1`, a program drawn from the law of the root target
`cX` satisfies `‖C_root - cX‖ ≤ 7c/40`, as the fixed-error proposition states, with failure
probability at most `e^{-n²}`. In particular, some realised program meets the circuit's tolerance
`c/4`.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec5

variable {sh : Shape} {D : Data sh} {P : Par sh}

/-! ### Bounds on the transported sums at one gap -/

lemma term_sum_eq (g k : ℕ) (T : Cell sh k → Mat sh k) (ω : Cell sh k → Samp sh k) :
    ∑ p : Pos sh g k, term D g k T ω p = ((sc D g k : ℝ) : ℂ) • ∑ p, trL D g k T (topOf g k ω) p *
      birth D (bh g k) (inp D g k T (topOf g k ω) p) (botOf g k ω p) *
        (trR D g k T (topOf g k ω) p)ᴴ := by
  rw [Finset.smul_sum]; rfl

/-- The good event of all nodes at gap `g`. -/
def GdAt (D : Data sh) (P : Par sh) (g k : ℕ) (T : Cell sh k → Mat sh k)
    (ω : Cell sh k → Samp sh k) : Prop :=
  ∀ p : Pos sh g k, GoodS D P (bh g k) (inp D g k T (topOf g k ω) p) (botOf g k ω p)

/-- **Prefix depths** (the prefix bound): deterministic bound on the good event. -/
lemma early_bound (hP : Hyp D P) {g k : ℕ} (hgk : g < k) (hk : k < P.L)
    (T : Cell sh k → Mat sh k) (hT : ∀ c, P.Adm k (T c)) {ω : Cell sh k → Samp sh k}
    (hG : GdAt D P g k T ω) :
    ‖∑ p : Pos sh g k, term D g k T ω p‖ ≤ sc D g k * m0 sh g k * (5 * D.δ (bh g k)) := by
  have hb1 : 1 ≤ bh g k := by rw [bh_eq]; omega
  have hbL : bh g k ≤ P.L := by rw [bh_eq]; omega
  have hadm := adm_inp hP g k hgk.le hk T hT (topOf g k ω)
  rw [term_sum_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sc_pos hP.ς_pos g k), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sc_pos hP.ς_pos g k).le
  have hδ : 0 ≤ 5 * D.δ (bh g k) := by
    obtain ⟨h', hh'⟩ : ∃ h', bh g k = h' + 1 := ⟨bh g k - 1, by omega⟩
    rw [hh']; have := hP.δ_pos h' (by omega); linarith
  exact norm_sum_tr_le hP.unit g k hgk.le T (topOf g k ω) _ hδ fun p =>
    norm_birth_le_of_goodS hP hb1 hbL (hadm p) (hG p)

variable (sh) in
/-- No node at gap `g` keeps its last allowed trial. -/
def FrAt (g k : ℕ) (ω : Cell sh k → Samp sh k) : Prop :=
  ∀ p : Pos sh g k, FreeS sh (bh g k) (botOf g k ω p)

/-- **Late depths**: on the good events, when no node keeps its last allowed trial, the
transported births are the transported virtual births. -/
lemma late_eq (hP : Hyp D P) {g k : ℕ} (hgk : g < k) (hk : k < P.L)
    (T : Cell sh k → Mat sh k) (hT : ∀ c, P.Adm k (T c)) {ω : Cell sh k → Samp sh k}
    (hG : GdAt D P g k T ω) (hF : FrAt sh g k ω) :
    ∑ p : Pos sh g k, term D g k T ω p = lateSum D g k T ω := by
  have hb1 : 1 ≤ bh g k := by rw [bh_eq]; omega
  have hbL : bh g k ≤ P.L := by rw [bh_eq]; omega
  have hadm := adm_inp hP g k hgk.le hk T hT (topOf g k ω)
  unfold lateSum
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold term
  rw [vbirth_eq_birth_of_good hP hb1 hbL (hadm p) (hG p) (hF p)]

end Graded.Sec5
