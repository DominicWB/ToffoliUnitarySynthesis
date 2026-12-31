import GradedSynthesis.Semantics.SelTeleport
import GradedSynthesis.Semantics.Elementary
import GradedSynthesis.Parity.Code

/-!
# Consuming one phase state: the corrected record (159)

**The phase state (157).** For a binary `w × w` matrix `F`, the state
`|φ_F⟩ = 2^{-w} Σ_{a,b} (-1)^{aᵀFb} |a, b⟩` on a resource register `r` of `2w` qubits is prepared
from `|0⟩` by the Clifford list `Circ.phasePrep r F` (Hadamards, then a controlled `Z` for every
nonzero entry of `F`): `listOp_phasePrep` writes it as `D_Q H^{⊗2w}` with `Q = blockQ F`, and
`phasePrep_apply` gives the amplitudes. A label-selected family `F_x` gives the pending state
`selQ lab r Q * H_r` with `Q x = blockQ (F x)`, the form used below.

**The correction word.** If the measured outcome is `s`, the correction for label `x` is the
`2w`-bit mask `(Q_x + Q_xᵀ)s` (`Circ.corrMask`) applied as `Z` gates on the data and the scalar
bit `sᵀ Q_x s` (`Circ.corrBit`). For `Q_x = blockQ (F x)` and `s = (u, v)` these are the two
masks `F_x v` and `F_xᵀ u` and the scalar `uᵀ F_x v` (`corrMask_blockQ_left`,
`corrMask_blockQ_right`, `corrBit_blockQ`). The record theorem is stated for any correction
family that acts on the relevant inputs as this diagonal (`CorrValid`), so the cost of loading the
word is separate from the theorem:
* `Circ.feedCorr`: each bit is loaded from the one-hot indicators into one wire `t`, applied and
  unloaded (`feedCorr_valid`; length at most `(2w+1)(2J+1)` for `J = 2^L` indicators,
  `length_feedCorr_le`);
* `Circ.wordCorr`: any classical loader writes the whole word into a register, followed by
  `2w` controlled `Z` gates and one `Z` (`Circ.wordApply`), and the loader is reversed
  (`wordCorr_valid`; the application itself has `2w+1` gates, `length_wordApply`).

**The corrected record (159).** `Circ.feedWith r o corr` XORs the data register `o` into the
resource, measures and resets the resource and applies `corr s` for the outcome `s`.
* `feed_collapse`: outcome `s` keeps the single resource string `y ⊕ s` for data `y`, with
  amplitude `2^{-w}(-1)^{q_{Q_x}(y ⊕ s)}`;
* `corr_exact`: a valid correction turns this phase into `(-1)^{q_{Q_x}(y)}`;
* `RecordsAre.feedWith`, `RecordsAre.feed` (**Eq. (159)**): for any input supported on a clean
  resource register (and correct indicators for `feedCorr`), each of the `2^{2w}` records acts as
  `2^{-w} Σ_x |x⟩⟨x| ⊗ D_{Q_x}` on `o`. The weights do not depend on the label. The input is
  otherwise arbitrary, so other pending states that depend on the same label may be present;
* `RecordsAre.feedWith_two`, `RecordsAre.feed_two`: two pending states on disjoint registers,
  consumed one after the other. The second survives the first consumption, the data registers
  may coincide, and every one of the `2^{2(w₁+w₂)}` records has amplitude `2^{-(w₁+w₂)}`;
* `tofCount_feedWith_le`, `opCount_feedWith_le`, `counts_feed`: the consumption adds no Toffoli
  gates beyond those of its correction, and uses at most `m + 2m + B` operations on `m = 2w`
  resource qubits when every correction has at most `B` gates. The indicator-loaded correction
  has no Toffoli gates (`counts_feed`); a classical word loader in `Circ.wordCorr` may use
  Toffoli gates, and they are counted with the correction.

None of this uses the basis family of Appendix A.
-/

open Matrix

namespace Graded

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m L : ℕ}

/-! ### The circuits -/

namespace Circ

/-- The correction mask `(Q_x + Q_xᵀ) s` of outcome `s` for label `x`. -/
def corrMask (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) (s : Bits (Fin m))
    (x : Bits (Fin L)) : Bits (Fin m) :=
  matVecBits (Q x + (Q x)ᵀ) s

/-- The scalar correction bit `sᵀ Q_x s` of outcome `s` for label `x`. -/
def corrBit (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) (s : Bits (Fin m))
    (x : Bits (Fin L)) : Bool :=
  decide (zquad (Q x) s = 1)

/-- **Indicator-loaded correction**: every mask bit and the scalar bit is loaded from the
indicators `e` into the wire `t`, applied (controlled `Z` onto `o k`, or `Z`) and unloaded. -/
noncomputable def feedCorr (e : Bits (Fin L) → ι) (t : ι) (o : Fin m → ι)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) (s : Bits (Fin m)) : List (Gate ι) :=
  ((List.finRange m).flatMap fun k =>
      loadBlock e (fun x => corrMask Q s x k) t [Gate.cz t (o k)]) ++
    loadBlock e (corrBit Q s) t [Gate.z t]

/-- Applying a loaded correction word: controlled `Z` from `c k` onto `o k`, and `Z` on `c₀`. -/
def wordApply (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι) : List (Gate ι) :=
  (List.finRange m).map (fun k => Gate.cz (c k) (o k)) ++ [Gate.z c₀]

/-- **Word-register correction**: a classical loader `ld s` writes the word, it is applied, and
the loader is reversed. -/
def wordCorr (ld : Bits (Fin m) → List (Gate ι)) (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι)
    (s : Bits (Fin m)) : List (Gate ι) :=
  ld s ++ wordApply c c₀ o ++ (ld s).reverse

/-- **Consuming a phase state on `r` for the data register `o`**: XOR `o` into `r`, measure and
reset `r`, and apply the correction of the outcome. -/
noncomputable def feedWith (r o : Fin m → ι) (corr : Bits (Fin m) → List (Gate ι)) : Circ ι :=
  (ofList (cxReg o r)).seq (measRegReset m r fun s => ofList (corr s))

/-- The consumption with indicator-loaded corrections. -/
noncomputable def feed (r o : Fin m → ι) (e : Bits (Fin L) → ι) (t : ι)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) : Circ ι :=
  feedWith r o (feedCorr e t o Q)

/-- **Preparation of the phase state (157)** for a fixed `F`: Hadamards on the `2w` resource qubits,
then a controlled `Z` for every nonzero entry of `F`. -/
def phasePrep {w : ℕ} (r : Fin (w + w) → ι) (F : Matrix (Fin w) (Fin w) (ZMod 2)) :
    List (Gate ι) :=
  hReg r ++ czReg F (r ∘ Fin.castAdd w) (r ∘ Fin.natAdd w)

end Circ

/-- The phase that the correction of outcome `s` must apply. -/
noncomputable def corrPhase (lab : Fin L → ι) (o : Fin m → ι)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) (s : Bits (Fin m)) (z : Bits ι) : ℂ :=
  sgn (zdot (Circ.corrMask Q s (z ∘ lab)) (z ∘ o)) * sgn (bv (Circ.corrBit Q s (z ∘ lab)))

/-- A correction family is valid on the inputs satisfying `G` if each `corr s` is diagonal and
applies `corrPhase` there. -/
def CorrValid (corr : Bits (Fin m) → List (Gate ι)) (lab : Fin L → ι) (o : Fin m → ι)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) (G : Bits ι → Prop) : Prop :=
  ∀ s, ∃ θ : Bits ι → ℂ, Circ.listOp (corr s) = mono id θ ∧ ∀ z, G z → θ z = corrPhase lab o Q s z

/-- Wire assumptions for consuming a phase state on `r` for the data register `o`. -/
structure FeedWires (r o : Fin m → ι) (lab : Fin L → ι) : Prop where
  hr : Function.Injective r
  hro : ∀ i j, r i ≠ o j
  hlr : ∀ i k, lab i ≠ r k

/-! ### The two masks and the scalar of `blockQ` -/

section Block

variable {w : ℕ} (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) (s : Bits (Fin (w + w)))
  (x : Bits (Fin L))

/-- The mask on the first port is `F_x v` for `s = (u, v)`. -/
lemma corrMask_blockQ_left (a : Fin w) :
    Circ.corrMask (fun x => Parity.blockQ (F x)) s x (Fin.castAdd w a) =
      matVecBits (F x) (s ∘ Fin.natAdd w) a := by
  simp only [Circ.corrMask, matVecBits, Fin.sum_univ_add, Matrix.add_apply,
    Matrix.transpose_apply, Parity.blockQ, Matrix.of_apply, Fin.addCases_left,
    Fin.addCases_right, zero_add, add_zero, zero_mul, Finset.sum_const_zero, Function.comp_apply]

/-- The mask on the second port is `F_xᵀ u` for `s = (u, v)`. -/
lemma corrMask_blockQ_right (b : Fin w) :
    Circ.corrMask (fun x => Parity.blockQ (F x)) s x (Fin.natAdd w b) =
      matVecBits (F x)ᵀ (s ∘ Fin.castAdd w) b := by
  simp only [Circ.corrMask, matVecBits, Fin.sum_univ_add, Matrix.add_apply,
    Matrix.transpose_apply, Parity.blockQ, Matrix.of_apply, Fin.addCases_left,
    Fin.addCases_right, zero_add, add_zero, zero_mul, Finset.sum_const_zero, Function.comp_apply]

/-- The scalar bit is `uᵀ F_x v` for `s = (u, v)`. -/
lemma corrBit_blockQ :
    Circ.corrBit (fun x => Parity.blockQ (F x)) s x =
      decide (Circ.zbil (F x) (s ∘ Fin.castAdd w) (s ∘ Fin.natAdd w) = 1) := by
  rw [Circ.corrBit, Parity.zquad_blockQ]

end Block

/-! ### The phase state (157) -/

section Prep

variable {w : ℕ}

lemma invSqrt2_pow_add_self (w : ℕ) : invSqrt2 ^ (w + w) = (1 / 2 : ℂ) ^ w := by
  rw [← two_mul, pow_mul, sq, invSqrt2_mul_self]

/-- The preparation is `D_{blockQ F} H^{⊗2w}`, the pending state with a constant matrix. -/
lemma listOp_phasePrep (lab : Fin L → ι) (r : Fin (w + w) → ι)
    (F : Matrix (Fin w) (Fin w) (ZMod 2)) :
    Circ.listOp (Circ.phasePrep r F) =
      selQ lab r (fun _ => Parity.blockQ F) * Circ.listOp (Circ.hReg r) := by
  rw [Circ.phasePrep, Circ.listOp_append, Circ.listOp_czReg, selQ]
  congr 2
  funext z
  rw [Parity.zquad_blockQ]
  rfl

/-- **Eq. (157)**: from a clean resource register, the preparation has amplitude
`2^{-w} (-1)^{aᵀFb}` on `|a, b⟩` and leaves every other wire unchanged. -/
lemma phasePrep_apply {r : Fin (w + w) → ι} (hr : Function.Injective r)
    (F : Matrix (Fin w) (Fin w) (ZMod 2)) (z z₀ : Bits ι) (hz₀ : z₀ ∘ r = bzero) :
    Circ.listOp (Circ.phasePrep r F) z z₀ =
      if (∀ v, (¬∃ i, r i = v) → z v = z₀ v) then
        (1 / 2 : ℂ) ^ w * sgn (Circ.zbil F (z ∘ r ∘ Fin.castAdd w) (z ∘ r ∘ Fin.natAdd w))
      else 0 := by
  rw [Circ.phasePrep, Circ.listOp_append, Circ.listOp_czReg, mono_id_eq_diagonal,
    Matrix.diagonal_mul, Circ.listOp_hReg hr, hz₀, zdot_zero_right, sgn_zero, mul_one,
    invSqrt2_pow_add_self]
  split_ifs
  · rw [mul_comm]
  · rw [mul_zero]

end Prep

/-! ### The record before the correction -/

section Core

variable {lab : Fin L → ι}

/-- Matrices agreeing (up to a scalar) on the columns in the support of `E`. -/
lemma mul_eq_smul_mul_of_col {K : Type*} {M N : Op ι} {E : Matrix (Bits ι) K ℂ} (c : ℂ)
    (h : ∀ z k, E z k ≠ 0 → ∀ z', M z' z = c * N z' z) : M * E = c • (N * E) := by
  ext z' k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hE : E z k = 0
  · simp [hE]
  · rw [h z k hE z', mul_assoc]

/-- **The record of outcome `s` before the correction**: after the XOR of `o` into the prepared
resource, the outcome `s` keeps only the initial resource string `y ⊕ s` (`y` the data), with
amplitude `2^{-w} (-1)^{q_{Q_x}(y ⊕ s)}`, and the resource register is reset. -/
theorem feed_collapse {w : ℕ} {r o : Fin (w + w) → ι} (W : FeedWires r o lab)
    (Q : Bits (Fin L) → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2)) {K : Type*}
    {E : Matrix (Bits ι) K ℂ} (hE : ∀ z k, E z k ≠ 0 → z ∘ r = bzero) (s : Bits (Fin (w + w))) :
    collapse r s * (Circ.listOp (Circ.cxReg o r) * (selQ lab r Q * Circ.listOp (Circ.hReg r) * E)) =
      ((1 / 2 : ℂ) ^ w) • (mono id (fun z => sgn (zquad (Q (z ∘ lab)) (bxor (z ∘ o) s))) * E) := by
  have hcx := Circ.listOp_cxReg W.hr (fun i j => (W.hro j i).symm)
  have hM : collapse r s * (Circ.listOp (Circ.cxReg o r) * (selQ lab r Q * Circ.listOp (Circ.hReg r) * E)) =
      (collapse r s * Circ.listOp (Circ.cxReg o r) * selQ lab r Q * Circ.listOp (Circ.hReg r)) * E := by
    simp only [Matrix.mul_assoc]
  rw [hM]
  apply mul_eq_smul_mul_of_col
  intro z k hzk z'
  have hzr := hE z k hzk
  set y := z ∘ o with hy
  rw [collapse, hcx, selQ, mono_mul_mono, mono_mul_mono, mono_mul_apply]
  -- the single surviving intermediate state
  set z1 := regSet r (bxor y s) z with hz1
  have hz1r : z1 ∘ r = bxor y s := regSet_comp W.hr _ _
  have hz1o : z1 ∘ o = y := by
    rw [hz1, regSet_comp_of_disjoint W.hro]
  have hz1l : z1 ∘ lab = z ∘ lab := by
    rw [hz1, regSet_comp_lab_of_disjoint W.hlr]
  have hz1off : ∀ v, (¬∃ i, r i = v) → z1 v = z v := fun v hv =>
    regSet_apply_of_not_mem _ _ _ hv
  have hcx1 : regSet r (bxor (z1 ∘ r) (z1 ∘ o)) z1 ∘ r = s := by
    rw [regSet_comp W.hr, hz1r, hz1o]
    funext i; simp only [bxor]; cases y i <;> cases s i <;> rfl
  have hback : regSet r bzero (regSet r (bxor (z1 ∘ r) (z1 ∘ o)) z1) = z := by
    rw [regSet_regSet, hz1, regSet_regSet, ← hzr, regSet_self W.hr]
  rw [Finset.sum_eq_single z1]
  · rw [Circ.listOp_hReg W.hr, if_pos hz1off, hzr, zdot_zero_right, sgn_zero, mul_one]
    simp only [Function.comp_apply, id, hcx1, if_true, one_mul, mul_one]
    rw [hback, hz1r, hz1l, invSqrt2_pow_add_self, mono_apply, id]
    by_cases hz' : z' = z
    · rw [if_pos hz', if_pos hz']; ring
    · rw [if_neg hz', if_neg hz', mul_zero]
  · intro z2 _ hz2
    rw [Circ.listOp_hReg W.hr]
    by_cases hoff : ∀ v, (¬∃ i, r i = v) → z2 v = z v
    · rw [if_pos hoff]
      have hz2eq : z2 = regSet r (z2 ∘ r) z := (regSet_eq_iff W.hr _ z z2).2 ⟨rfl, hoff⟩
      have hz2o : z2 ∘ o = y := by
        rw [hz2eq, regSet_comp_of_disjoint W.hro]
      have hne : regSet r (bxor (z2 ∘ r) (z2 ∘ o)) z2 ∘ r ≠ s := by
        rw [regSet_comp W.hr, hz2o]
        intro h
        apply hz2
        rw [hz2eq, hz1]
        congr 1
        funext i
        have := congrFun h i
        simp only [bxor] at this ⊢
        rw [← this]
        cases (z2 ∘ r) i <;> cases y i <;> rfl
      simp only [Function.comp_apply, id, hne, if_false, zero_mul]
      split_ifs <;> simp
    · rw [if_neg hoff]
      split_ifs <;> simp
  · intro h; exact absurd (Finset.mem_univ _) h

end Core

/-! ### Valid corrections -/

section Corr

variable {lab : Fin L → ι} {o : Fin m → ι} {Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)}

/-- **A valid correction is exact**: it turns the record phase `(-1)^{q(y ⊕ s)}` into
`(-1)^{q(y)}` on the inputs where it is valid. -/
theorem corr_exact {corr : Bits (Fin m) → List (Gate ι)} {G : Bits ι → Prop}
    (hc : CorrValid corr lab o Q G) {K : Type*} {E : Matrix (Bits ι) K ℂ}
    (hE : ∀ z k, E z k ≠ 0 → G z) (s : Bits (Fin m)) :
    Circ.listOp (corr s) *
        (mono id (fun z => sgn (zquad (Q (z ∘ lab)) (bxor (z ∘ o) s))) * E) =
      selQ lab o Q * E := by
  obtain ⟨θ, hθ, hθG⟩ := hc s
  rw [hθ, ← Matrix.mul_assoc, mono_mul_mono, selQ]
  apply mono_mul_congr_supp E
  intro z k hzk
  refine ⟨rfl, ?_⟩
  simp only [id]
  rw [hθG z (hE z k hzk), corrPhase, Circ.corrMask, Circ.corrBit, bv_decide_eq_one]
  have hp := sgn_zquad_bxor (Q (z ∘ lab)) (z ∘ o) s
  have hC := sgn_mul_self (zquad (Q (z ∘ lab)) (bxor (z ∘ o) s))
  set A := sgn (zdot (matVecBits (Q (z ∘ lab) + (Q (z ∘ lab))ᵀ) s) (z ∘ o))
  set B := sgn (zquad (Q (z ∘ lab)) s)
  set C := sgn (zquad (Q (z ∘ lab)) (bxor (z ∘ o) s))
  set D := sgn (zquad (Q (z ∘ lab)) (z ∘ o))
  linear_combination (-C) * hp + D * hC

variable {e : Bits (Fin L) → ι} {t : ι}

omit [Fintype ι] [DecidableEq ι] in
lemma feedCorr_noH (s : Bits (Fin m)) : Circ.NoH (Circ.feedCorr e t o Q s) := by
  intro g hg
  simp only [Circ.feedCorr, Circ.loadBlock, Circ.parityLoad, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (⟨k, _, ((⟨x, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩)⟩ | ((⟨x, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩)) <;>
    rfl

omit [Fintype ι] [DecidableEq ι] in
lemma feedCorr_noT (s : Bits (Fin m)) : ∀ g ∈ Circ.feedCorr e t o Q s, Gate.tof g = 0 := by
  intro g hg
  simp only [Circ.feedCorr, Circ.loadBlock, Circ.parityLoad, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (⟨k, _, ((⟨x, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩)⟩ | ((⟨x, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩)) <;>
    rfl

omit [Fintype ι] in
private lemma diag_cz (k : Fin m) : Circ.Diag [Gate.cz t (o k)] := fun g hg => by
  simp at hg; subst hg; exact ⟨rfl, rfl⟩

omit [Fintype ι] in
private lemma diag_z : Circ.Diag [Gate.z t] := fun g hg => by
  simp at hg; subst hg; exact ⟨rfl, rfl⟩

private lemma listFn_masks (s : Bits (Fin m)) (l : List (Fin m)) :
    Circ.listFn (l.flatMap fun k =>
      Circ.loadBlock e (fun x => Circ.corrMask Q s x k) t [Gate.cz t (o k)]) = id := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.flatMap_cons, Circ.listFn_append, ih, Circ.listFn_loadBlock _ _ _ (diag_cz k)]
    rfl

lemma listFn_feedCorr (s : Bits (Fin m)) : Circ.listFn (Circ.feedCorr e t o Q s) = id := by
  unfold Circ.feedCorr
  rw [Circ.listFn_append, listFn_masks, Circ.listFn_loadBlock _ _ _ diag_z]
  rfl

/-- The phase of the indicator-loaded correction on a good input. -/
lemma listPh_feedCorr (s : Bits (Fin m)) (hot : ∀ k, o k ≠ t) (het : ∀ a, e a ≠ t)
    (z : Bits ι) (hz : GoodInd lab e t z) :
    Circ.listPh (Circ.feedCorr e t o Q s) z = corrPhase lab o Q s z := by
  have hZ : ∀ (l : List (Fin m)),
      Circ.listPh (l.flatMap fun k =>
        Circ.loadBlock e (fun x => Circ.corrMask Q s x k) t [Gate.cz t (o k)]) z =
        sgn ((l.map fun k => bv (Circ.corrMask Q s (z ∘ lab) k) * bv (z (o k))).sum) := by
    intro l
    induction l with
    | nil => simp [Circ.listPh]
    | cons k l ih =>
      rw [List.flatMap_cons, Circ.listPh_append, Circ.listFn_loadBlock _ _ _ (diag_cz k), id, ih,
        listPh_loadBlock_cz _ _ (hot k) het z hz, List.map_cons, List.sum_cons, sgn_add]
      ring
  have hsum : ((List.finRange m).map fun k =>
      bv (Circ.corrMask Q s (z ∘ lab) k) * bv (z (o k))).sum =
      zdot (Circ.corrMask Q s (z ∘ lab)) (z ∘ o) := by
    unfold zdot
    rw [Fin.sum_univ_def]
    rfl
  unfold Circ.feedCorr
  rw [Circ.listPh_append, listFn_masks, id, listPh_loadBlock_z _ het z hz, hZ, hsum, corrPhase]
  ring

/-- **The indicator-loaded correction is valid** on inputs with correct indicators and a clean
load wire. -/
theorem feedCorr_valid (hot : ∀ k, o k ≠ t) (het : ∀ a, e a ≠ t) :
    CorrValid (Circ.feedCorr e t o Q) lab o Q (GoodInd lab e t) := by
  intro s
  refine ⟨Circ.listPh (Circ.feedCorr e t o Q s), ?_, fun z hz => listPh_feedCorr s hot het z hz⟩
  rw [Circ.listOp_eq_mono _ (feedCorr_noH s), listFn_feedCorr]

omit [Fintype ι] in
lemma wordApply_diag (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι) :
    Circ.Diag (Circ.wordApply c c₀ o) := by
  intro g hg
  simp only [Circ.wordApply, List.mem_append, List.mem_map, List.mem_singleton] at hg
  rcases hg with ⟨k, _, rfl⟩ | rfl <;> exact ⟨rfl, rfl⟩

lemma listPh_wordApply (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι) (y : Bits ι) :
    Circ.listPh (Circ.wordApply c c₀ o) y = sgn (zdot (y ∘ c) (y ∘ o)) * sgn (bv (y c₀)) := by
  rw [Circ.listPh_diag (wordApply_diag c c₀ o), Circ.wordApply, List.map_append, List.prod_append,
    List.map_map]
  have h1 : ((fun g : Gate ι => g.ph y) ∘ fun k => Gate.cz (c k) (o k)) =
      fun k => sgn (bv (y (c k)) * bv (y (o k))) := by
    funext k; exact Circ.czPhase_eq (c k) (o k) y
  rw [h1, Circ.prod_map_sgn]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Gate.ph,
    Circ.phaseOn_neg_one]
  congr 2

/-- **A word-register correction is valid** whenever its classical loader writes the correction
word of the label (on the inputs satisfying `G`) and leaves the data unchanged. The loader's cost
is separate: any table read with this specification can be used. -/
theorem wordCorr_valid {ld : Bits (Fin m) → List (Gate ι)} {c : Fin m → ι} {c₀ : ι}
    {G : Bits ι → Prop} (hld : ∀ s, ∀ g ∈ ld s, Circ.Classical g)
    (hspec : ∀ s z, G z → Circ.listFn (ld s) z ∘ c = Circ.corrMask Q s (z ∘ lab) ∧
      Circ.listFn (ld s) z c₀ = Circ.corrBit Q s (z ∘ lab) ∧
      Circ.listFn (ld s) z ∘ o = z ∘ o) :
    CorrValid (Circ.wordCorr ld c c₀ o) lab o Q G := by
  intro s
  refine ⟨fun z => Circ.listPh (Circ.wordApply c c₀ o) (Circ.listFn (ld s) z),
    Circ.listOp_compute_phase_uncompute (ld s) _ (hld s) (wordApply_diag c c₀ o), ?_⟩
  intro z hz
  obtain ⟨h1, h2, h3⟩ := hspec s z hz
  show Circ.listPh (Circ.wordApply c c₀ o) (Circ.listFn (ld s) z) = _
  rw [listPh_wordApply, h1, h2, h3, corrPhase]

end Corr

/-! ### The corrected record (159) -/

section Record

variable {lab : Fin L → ι}

/-- The weights of a consumption: `2^{2w}` records, each with amplitude `2^{-w}`. -/
lemma feed_weights (w : ℕ) :
    (allBits (w + w)).flatMap (fun _ => [(1 / 2 : ℝ) ^ w]) = teleWeights w := by
  have h1 : (allBits (w + w)).flatMap (fun _ => [(1 / 2 : ℝ) ^ w]) =
      List.replicate (2 ^ (w + w)) ((1 / 2 : ℝ) ^ w) := by
    rw [List.eq_replicate_iff]
    refine ⟨?_, ?_⟩
    · simp [List.length_flatMap, length_allBits]
    · intro b hb
      simp only [List.mem_flatMap, List.mem_singleton] at hb
      obtain ⟨_, _, rfl⟩ := hb
      rfl
  have h2 : teleWeights w = List.replicate (2 ^ (w + w)) ((1 / 2 : ℝ) ^ w) := by
    rw [List.eq_replicate_iff]
    refine ⟨?_, ?_⟩
    · simp [teleWeights, List.length_flatMap, length_allBits, pow_add]
    · intro b hb
      simp only [teleWeights, List.mem_flatMap, List.mem_singleton] at hb
      obtain ⟨_, _, _, _, rfl⟩ := hb
      rfl
  rw [h1, h2]

/-- **Eq. (159) for any valid correction.** For an input `E` supported on a clean resource
register and on the inputs where the correction is valid (otherwise arbitrary: it may contain
other pending states entangled with the label), each of the `2^{2w}` records of the consumption
acts as `2^{-w} Σ_x |x⟩⟨x| ⊗ D_{Q_x}` on the data register `o`, with the resource register reset.
The weights are `2^{-w}` for every record, independently of the label. -/
theorem RecordsAre.feedWith {w : ℕ} {r o : Fin (w + w) → ι} (W : FeedWires r o lab)
    (Q : Bits (Fin L) → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2))
    {corr : Bits (Fin (w + w)) → List (Gate ι)} {G : Bits ι → Prop}
    (hc : CorrValid corr lab o Q G) {K : Type*} [Fintype K] [DecidableEq K]
    {E : Matrix (Bits ι) K ℂ} (hE : ∀ z k, E z k ≠ 0 → z ∘ r = bzero ∧ G z) :
    RecordsAre (Circ.feedWith r o corr) (selQ lab r Q * Circ.listOp (Circ.hReg r) * E)
      (selQ lab o Q * E) 1 (teleWeights w) := by
  unfold Circ.feedWith
  apply RecordsAre.ofList_seq
  rw [← feed_weights]
  apply RecordsAre.measRegReset W.hr
  intro s
  rw [RecordsAre.ofList_iff, Matrix.mul_one,
    feed_collapse W Q (fun z k h => (hE z k h).1) s, Matrix.mul_smul,
    corr_exact hc (fun z k h => (hE z k h).2) s]
  push_cast
  rfl

/-- **Eq. (159) with indicator-loaded corrections.** -/
theorem RecordsAre.feed {w : ℕ} {r o : Fin (w + w) → ι} {e : Bits (Fin L) → ι} {t : ι}
    (W : FeedWires r o lab) (hot : ∀ k, o k ≠ t) (het : ∀ a, e a ≠ t)
    (Q : Bits (Fin L) → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2)) {K : Type*} [Fintype K]
    [DecidableEq K] {E : Matrix (Bits ι) K ℂ}
    (hE : ∀ z k, E z k ≠ 0 → z ∘ r = bzero ∧ GoodInd lab e t z) :
    RecordsAre (Circ.feed r o e t Q) (selQ lab r Q * Circ.listOp (Circ.hReg r) * E)
      (selQ lab o Q * E) 1 (teleWeights w) :=
  RecordsAre.feedWith W Q (feedCorr_valid hot het) hE

/-! ### Two pending states -/

/-- A diagonal operator that does not read the wires of `r` commutes with `H` on `r`. -/
lemma mono_id_comm_hReg {n : ℕ} {r : Fin n → ι} (hr : Function.Injective r) (θ : Bits ι → ℂ)
    (hθ : ∀ z z', (∀ v, (¬∃ i, r i = v) → z v = z' v) → θ z = θ z') :
    (mono id θ : Op ι) * Circ.listOp (Circ.hReg r) = Circ.listOp (Circ.hReg r) * mono id θ := by
  ext z z'
  rw [mono_id_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Circ.listOp_hReg hr]
  split_ifs with h
  · rw [hθ z z' h, mul_comm]
  · simp

lemma mono_id_mul_comm (θ θ' : Bits ι → ℂ) :
    (mono id θ : Op ι) * mono id θ' = mono id θ' * mono id θ := by
  rw [mono_mul_mono, mono_mul_mono]
  congr 1
  funext z
  exact mul_comm _ _

/-- The support of a pending state lies over the support of the input, off the resource. -/
lemma supp_mono_hReg {n : ℕ} {r : Fin n → ι} (hr : Function.Injective r) (θ : Bits ι → ℂ)
    {K : Type*} {E : Matrix (Bits ι) K ℂ} {z : Bits ι} {k : K}
    (h : (mono id θ * Circ.listOp (Circ.hReg r) * E) z k ≠ 0) :
    ∃ z₀, E z₀ k ≠ 0 ∧ z = regSet r (z ∘ r) z₀ := by
  by_contra hne
  apply h
  rw [Matrix.mul_assoc, mono_id_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_apply]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro z₀ _
  by_cases hE : E z₀ k = 0
  · simp [hE]
  · rw [Circ.listOp_hReg hr, if_neg, zero_mul]
    intro hagree
    exact hne ⟨z₀, hE, (regSet_eq_iff hr _ z₀ z).2 ⟨rfl, hagree⟩⟩

lemma teleWeights_seq (a b : ℕ) :
    ((teleWeights a).flatMap fun g => (teleWeights b).map (· * g)) = teleWeights (a + b) := by
  have hrep : ∀ n, teleWeights n = List.replicate (2 ^ (n + n)) ((1 / 2 : ℝ) ^ n) := by
    intro n
    rw [← feed_weights, List.eq_replicate_iff]
    refine ⟨by simp [List.length_flatMap, length_allBits], fun g hg => ?_⟩
    simp only [List.mem_flatMap, List.mem_singleton] at hg
    obtain ⟨_, _, rfl⟩ := hg
    rfl
  rw [hrep a, hrep b, hrep (a + b), List.eq_replicate_iff]
  refine ⟨?_, ?_⟩
  · simp only [List.length_flatMap, List.map_replicate, List.length_replicate,
      List.sum_replicate, smul_eq_mul]
    rw [← pow_add]
    congr 1
    ring
  · intro g hg
    simp only [List.mem_flatMap, List.mem_map, List.mem_replicate] at hg
    obtain ⟨g₁, ⟨-, rfl⟩, g₂, ⟨-, rfl⟩, rfl⟩ := hg
    rw [pow_add]
    ring

/-- **Two pending states.** Two phase states that may both depend on the same coherent label are
prepared on disjoint resource registers and consumed one after the other. The second state
survives the first consumption, the data registers may coincide, and the records compose: every
one of the `2^{2(w₁+w₂)}` records acts as `2^{-(w₁+w₂)} Σ_x |x⟩⟨x| ⊗ D_{Q₂,x} D_{Q₁,x}`. -/
theorem RecordsAre.feedWith_two {w₁ w₂ : ℕ} {r₁ o₁ : Fin (w₁ + w₁) → ι}
    {r₂ o₂ : Fin (w₂ + w₂) → ι} (W₁ : FeedWires r₁ o₁ lab) (W₂ : FeedWires r₂ o₂ lab)
    (h12 : ∀ i j, r₁ i ≠ r₂ j) (ho₁r₂ : ∀ i j, o₁ i ≠ r₂ j)
    (Q₁ : Bits (Fin L) → Matrix (Fin (w₁ + w₁)) (Fin (w₁ + w₁)) (ZMod 2))
    (Q₂ : Bits (Fin L) → Matrix (Fin (w₂ + w₂)) (Fin (w₂ + w₂)) (ZMod 2))
    {corr₁ : Bits (Fin (w₁ + w₁)) → List (Gate ι)} {corr₂ : Bits (Fin (w₂ + w₂)) → List (Gate ι)}
    {G₁ G₂ : Bits ι → Prop} (hc₁ : CorrValid corr₁ lab o₁ Q₁ G₁)
    (hc₂ : CorrValid corr₂ lab o₂ Q₂ G₂) (hG₁ : ∀ z y, G₁ z → G₁ (regSet r₂ y z))
    {K : Type*} [Fintype K] [DecidableEq K] {E : Matrix (Bits ι) K ℂ}
    (hE : ∀ z k, E z k ≠ 0 → z ∘ r₁ = bzero ∧ z ∘ r₂ = bzero ∧ G₁ z ∧ G₂ z) :
    RecordsAre ((Circ.feedWith r₁ o₁ corr₁).seq (Circ.feedWith r₂ o₂ corr₂))
      (selQ lab r₁ Q₁ * Circ.listOp (Circ.hReg r₁) *
        (selQ lab r₂ Q₂ * Circ.listOp (Circ.hReg r₂) * E))
      (selQ lab o₂ Q₂ * (selQ lab o₁ Q₁ * E)) 1 (teleWeights (w₁ + w₂)) := by
  -- the first consumption, with the second state pending
  have h1 := RecordsAre.feedWith W₁ Q₁ hc₁
    (E := selQ lab r₂ Q₂ * Circ.listOp (Circ.hReg r₂) * E) (fun z k hzk => by
      obtain ⟨z₀, hz₀, hzeq⟩ := supp_mono_hReg W₂.hr _ hzk
      obtain ⟨h1r, -, hG1, -⟩ := hE z₀ k hz₀
      refine ⟨?_, ?_⟩
      · rw [hzeq, regSet_comp_of_disjoint (fun i j h => h12 j i h.symm)]; exact h1r
      · rw [hzeq]; exact hG₁ z₀ _ hG1)
  -- the applied module commutes past the pending state
  have hcH : selQ lab o₁ Q₁ * Circ.listOp (Circ.hReg r₂) =
      Circ.listOp (Circ.hReg r₂) * selQ lab o₁ Q₁ := by
    apply mono_id_comm_hReg W₂.hr
    intro z z' h
    have hl : z ∘ lab = z' ∘ lab :=
      funext fun i => h _ (by rintro ⟨k, hk⟩; exact W₂.hlr i k hk.symm)
    have ho : z ∘ o₁ = z' ∘ o₁ :=
      funext fun i => h _ (by rintro ⟨k, hk⟩; exact ho₁r₂ i k hk.symm)
    simp only [hl, ho]
  have hcomm : selQ lab o₁ Q₁ * (selQ lab r₂ Q₂ * Circ.listOp (Circ.hReg r₂) * E) *
      (1 : Matrix K K ℂ) =
      selQ lab r₂ Q₂ * Circ.listOp (Circ.hReg r₂) * (selQ lab o₁ Q₁ * E) * (1 : Matrix K K ℂ) := by
    have hcD : selQ lab o₁ Q₁ * selQ lab r₂ Q₂ = selQ lab r₂ Q₂ * selQ lab o₁ Q₁ :=
      mono_id_mul_comm _ _
    calc selQ lab o₁ Q₁ * (selQ lab r₂ Q₂ * Circ.listOp (Circ.hReg r₂) * E) * (1 : Matrix K K ℂ)
        = (selQ lab o₁ Q₁ * selQ lab r₂ Q₂) * Circ.listOp (Circ.hReg r₂) * E := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = selQ lab r₂ Q₂ * (selQ lab o₁ Q₁ * Circ.listOp (Circ.hReg r₂)) * E := by
          rw [hcD]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hcH]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have h1' := h1.congr_out hcomm
  -- the second consumption
  have h2 := RecordsAre.feedWith W₂ Q₂ hc₂ (E := selQ lab o₁ Q₁ * E) (fun z k hzk => by
    have hE' : E z k ≠ 0 := by
      intro h0; apply hzk
      rw [selQ, mono_id_eq_diagonal, Matrix.diagonal_mul, h0, mul_zero]
    obtain ⟨-, h2r, -, hG2⟩ := hE z k hE'
    exact ⟨h2r, hG2⟩)
  have h := h1'.seq h2
  rw [Matrix.one_mul, teleWeights_seq] at h
  exact h

/-- **Two pending states with indicator-loaded corrections**, sharing the indicators and the load
wire. -/
theorem RecordsAre.feed_two {w₁ w₂ : ℕ} {r₁ o₁ : Fin (w₁ + w₁) → ι}
    {r₂ o₂ : Fin (w₂ + w₂) → ι} {e : Bits (Fin L) → ι} {t : ι}
    (W₁ : FeedWires r₁ o₁ lab) (W₂ : FeedWires r₂ o₂ lab)
    (h12 : ∀ i j, r₁ i ≠ r₂ j) (ho₁r₂ : ∀ i j, o₁ i ≠ r₂ j)
    (hot₁ : ∀ k, o₁ k ≠ t) (hot₂ : ∀ k, o₂ k ≠ t) (het : ∀ a, e a ≠ t)
    (her₂ : ∀ x k, e x ≠ r₂ k) (htr₂ : ∀ k, t ≠ r₂ k)
    (Q₁ : Bits (Fin L) → Matrix (Fin (w₁ + w₁)) (Fin (w₁ + w₁)) (ZMod 2))
    (Q₂ : Bits (Fin L) → Matrix (Fin (w₂ + w₂)) (Fin (w₂ + w₂)) (ZMod 2))
    {K : Type*} [Fintype K] [DecidableEq K] {E : Matrix (Bits ι) K ℂ}
    (hE : ∀ z k, E z k ≠ 0 → z ∘ r₁ = bzero ∧ z ∘ r₂ = bzero ∧ GoodInd lab e t z) :
    RecordsAre ((Circ.feed r₁ o₁ e t Q₁).seq (Circ.feed r₂ o₂ e t Q₂))
      (selQ lab r₁ Q₁ * Circ.listOp (Circ.hReg r₁) *
        (selQ lab r₂ Q₂ * Circ.listOp (Circ.hReg r₂) * E))
      (selQ lab o₂ Q₂ * (selQ lab o₁ Q₁ * E)) 1 (teleWeights (w₁ + w₂)) :=
  RecordsAre.feedWith_two W₁ W₂ h12 ho₁r₂ Q₁ Q₂ (feedCorr_valid hot₁ het)
    (feedCorr_valid hot₂ het) (fun z y hz => goodInd_regSet W₂.hlr her₂ htr₂ y z hz)
    (fun z k h => ⟨(hE z k h).1, (hE z k h).2.1, (hE z k h).2.2, (hE z k h).2.2⟩)

end Record

/-! ### Resources -/

section Count

variable {e : Bits (Fin L) → ι} {t : ι}

omit [Fintype ι] [DecidableEq ι] in
lemma length_loadBlock_le (e : Bits (Fin L) → ι) (f : Bits (Fin L) → Bool) (t : ι)
    (mid : List (Gate ι)) : (Circ.loadBlock e f t mid).length ≤ 2 * 2 ^ L + mid.length := by
  simp only [Circ.loadBlock, Circ.parityLoad, List.length_append, List.length_reverse,
    List.length_map]
  have := List.length_filter_le f (allBits L)
  rw [length_allBits] at this
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- **The indicator-loaded correction word** of an `m`-qubit resource with `J = 2^L` indicators
has at most `(m+1)(2J+1)` Clifford gates. -/
lemma length_feedCorr_le (o : Fin m → ι) (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) : (Circ.feedCorr e t o Q s).length ≤ (m + 1) * (2 * 2 ^ L + 1) := by
  have hmask : ∀ l : List (Fin m), (l.flatMap fun k =>
      Circ.loadBlock e (fun x => Circ.corrMask Q s x k) t [Gate.cz t (o k)]).length ≤
      l.length * (2 * 2 ^ L + 1) := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, add_one_mul]
      have := length_loadBlock_le e (fun x => Circ.corrMask Q s x k) t [Gate.cz t (o k)]
      simp only [List.length_singleton] at this
      omega
  unfold Circ.feedCorr
  rw [List.length_append, add_one_mul]
  have h1 := hmask (List.finRange m)
  rw [List.length_finRange] at h1
  have h2 := length_loadBlock_le e (Circ.corrBit Q s) t [Gate.z t]
  simp only [List.length_singleton] at h2
  omega

omit [Fintype ι] [DecidableEq ι] in
lemma length_wordApply (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι) :
    (Circ.wordApply c c₀ o).length = m + 1 := by
  simp [Circ.wordApply]

omit [Fintype ι] [DecidableEq ι] in
lemma length_wordCorr (ld : Bits (Fin m) → List (Gate ι)) (c : Fin m → ι) (c₀ : ι)
    (o : Fin m → ι) (s : Bits (Fin m)) :
    (Circ.wordCorr ld c c₀ o s).length = 2 * (ld s).length + (m + 1) := by
  simp only [Circ.wordCorr, List.length_append, List.length_reverse, length_wordApply]
  omega

omit [Fintype ι] [DecidableEq ι] in
lemma length_cxReg (c t : Fin m → ι) : (Circ.cxReg c t).length = m := by
  simp [Circ.cxReg]

omit [Fintype ι] [DecidableEq ι] in
/-- **Operations of a consumption**: `m` CNOTs, the measurement and reset of the `m` resource
qubits, and at most `B` correction gates. -/
lemma opCount_feedWith_le (r o : Fin m → ι) (corr : Bits (Fin m) → List (Gate ι)) (B : ℕ)
    (hB : ∀ s, (corr s).length ≤ B) : (Circ.feedWith r o corr).opCount ≤ m + (2 * m + B) := by
  unfold Circ.feedWith
  rw [Circ.opCount_seq, Circ.opCount_ofList, length_cxReg]
  have := Circ.opCount_measRegReset m r (fun s => Circ.ofList (corr s)) B
    (fun s => by rw [Circ.opCount_ofList]; exact hB s)
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- **The consumption adds no Toffoli gates beyond its correction**: if every correction has at
most `T` Toffoli gates, so has every record. -/
lemma tofCount_feedWith_le (r o : Fin m → ι) (corr : Bits (Fin m) → List (Gate ι)) (T : ℕ)
    (h : ∀ s, ((corr s).map Gate.tof).sum ≤ T) : (Circ.feedWith r o corr).tofCount ≤ T := by
  unfold Circ.feedWith
  rw [Circ.tofCount_seq, Circ.tofCount_ofList]
  have hcx : ((Circ.cxReg o r).map Gate.tof).sum = 0 := by
    apply List.sum_eq_zero
    intro n hn
    simp only [Circ.cxReg, List.map_map, List.mem_map] at hn
    obtain ⟨i, _, rfl⟩ := hn
    rfl
  have := Circ.tofCount_measRegReset m r (fun s => Circ.ofList (corr s)) T (fun s => by
    rw [Circ.tofCount_ofList]; exact h s)
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- The consumption has no `T` or `T†` gates when its corrections have none. -/
lemma noT_feedWith (r o : Fin m → ι) (corr : Bits (Fin m) → List (Gate ι))
    (h : ∀ s, ∀ g ∈ corr s, g.NoT) : (Circ.feedWith r o corr).NoT := by
  unfold Circ.feedWith
  refine Circ.NoT.seq (Circ.noT_ofList fun g hg => ?_)
    (Circ.noT_measRegReset m r _ fun s => Circ.noT_ofList (h s))
  simp only [Circ.cxReg, List.map_map, List.mem_map] at hg
  obtain ⟨i, _, rfl⟩ := hg
  trivial

omit [Fintype ι] [DecidableEq ι] in
/-- **No Toffoli gates** are used by a consumption whose corrections have none. -/
lemma tofCount_feedWith (r o : Fin m → ι) (corr : Bits (Fin m) → List (Gate ι))
    (h : ∀ s, ∀ g ∈ corr s, Gate.tof g = 0) : (Circ.feedWith r o corr).tofCount = 0 := by
  unfold Circ.feedWith
  rw [Circ.tofCount_seq, Circ.tofCount_ofList]
  have hcx : ((Circ.cxReg o r).map Gate.tof).sum = 0 := by
    apply List.sum_eq_zero
    intro n hn
    simp only [Circ.cxReg, List.map_map, List.mem_map] at hn
    obtain ⟨i, _, rfl⟩ := hn
    rfl
  have := Circ.tofCount_measRegReset m r (fun s => Circ.ofList (corr s)) 0 (fun s => by
    rw [Circ.tofCount_ofList, Nat.le_zero]
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
    exact h s g hg)
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- The indicator-loaded consumption of a `2w`-qubit phase state: no Toffoli gates and at most
`6w + (2w+1)(2J+1)` operations for `J = 2^L` indicators. -/
lemma counts_feed {w : ℕ} (r o : Fin (w + w) → ι)
    (Q : Bits (Fin L) → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2)) :
    (Circ.feed r o e t Q).tofCount = 0 ∧
      (Circ.feed r o e t Q).opCount ≤ 3 * (w + w) + (w + w + 1) * (2 * 2 ^ L + 1) := by
  refine ⟨tofCount_feedWith r o _ fun s => feedCorr_noT s, ?_⟩
  have := opCount_feedWith_le r o (Circ.feedCorr e t o Q) _ fun s => length_feedCorr_le o Q s
  unfold Circ.feed
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- The preparation of (157) has `2w` Hadamards and at most `w²` controlled `Z` gates. -/
lemma length_phasePrep_le {w : ℕ} (r : Fin (w + w) → ι) (F : Matrix (Fin w) (Fin w) (ZMod 2)) :
    (Circ.phasePrep r F).length ≤ (w + w) + w * w := by
  simp only [Circ.phasePrep, Circ.czReg, Circ.hReg, Circ.hLayer, List.length_append,
    List.length_map, List.length_ofFn, List.length_flatMap]
  have : ∀ l : List (Fin w),
      (l.map fun i => ((List.finRange w).filter fun j => F i j = 1).length).sum ≤
        l.length * w := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, add_one_mul]
      have := List.length_filter_le (fun j => decide (F i j = 1)) (List.finRange w)
      rw [List.length_finRange] at this
      omega
  have h := this (List.finRange w)
  rw [List.length_finRange] at h
  omega

end Count

end Graded
