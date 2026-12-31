import GradedSynthesis.Prog.Mass
import GradedSynthesis.Sec4.Final

/-!
# The qubit layout of the schedule

For a schedule `S` (Section 5.3) with `S.OK`:

* `jcS S k = e − f` intra-group bits at height `k + 1` (so `R k = 2^{hc k + jc k}`);
* `enc0S`: the leaf index `Fin b = Fin 2^{bexp}` in binary;
* `encBS S hS k`: the block index, whose first `hc k` bits are the group of the colouring of
  Section 4.1 (`grp_encBS`) and whose last `jc k` bits number the indices within the group;
* `data_ς_jc`: `ς_{k+1} = 2^{-(jc k + 1)}`;
* `leaf_mass`: every rounding outcome of every admissible leaf target satisfies the interval
  condition (Eq. (136) of the paper), and hence (`massOK_of_adm`) every sample of an admissible
  target;
* `lam_ge`, `gexp_le`: `λ_L ≥ c 2^{-2n}` and the leaf address width is `O(n)`;
* `card_DW`, `card_WW`: the numbers of data and work wires.

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Prog

open Sec4 Sec4.Sched

variable (S : Sched)

/-- Intra-group bits of a node at height `k + 1`. -/
def jcS (k : ℕ) : ℕ := if k < S.L then S.e (S.L - 1 - k) - S.f (S.L - 1 - k) else 0

/-- The binary encoding of the leaf index. -/
def enc0S : Bits (Fin S.bexp) ≃ Fin S.shape.b := addrEqv S.bexp

variable {S}

lemma mc_jc (hS : S.OK) {k : ℕ} (hk : k < S.L) : 2 ^ jcS S k = S.mc k := by
  rw [S.mc_eq hS hk, jcS, if_pos hk]

lemma hc_add_jc (hS : S.OK) {k : ℕ} (hk : k < S.L) :
    S.hc k + jcS S k = S.e (S.L - 1 - k) := by
  have hfe := S.f_le_e hS (S.L - 1 - k) (by omega)
  rw [jcS, if_pos hk, hc, if_pos hk]
  omega

lemma card_FW_eq (hS : S.OK) (k : ℕ) :
    Fintype.card (Bits (FW (S.hc k) (jcS S k))) = Fintype.card (Fin (S.shape.R k)) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]
  by_cases hk : k < S.L
  · rw [hc_add_jc hS hk, S.R_eq hk]
  · simp [hc, jcS, shape, hk]

/-- The block-index encoding: group bits of the balanced colouring, then the index within the
group. -/
noncomputable def encBS (hS : S.OK) (k : ℕ) : Bits (FW (S.hc k) (jcS S k)) ≃ Fin (S.shape.R k) :=
  if hk : k < S.L then
    ((Equiv.sumArrowEquivProdArrow (Fin (S.hc k)) (Fin (jcS S k)) Bool).trans
      (Equiv.prodCongr (Equiv.refl _) ((addrEqv (jcS S k)).trans
        (finCongr (mc_jc hS hk))))).trans (Fintype.equivOfCardEq (S.card_grp hS hk)).symm
  else Fintype.equivOfCardEq (card_FW_eq hS k)

/-! ### The canonical identification of the word qubits -/

lemma card_qk_DW (hS : S.OK) (k : ℕ) (h : Fintype.card (Bits (Fin (S.qk k + 2))) =
    Fintype.card (Fin (S.shape.R k) × Sec5.Ix S.shape k)) :
    Fintype.card (Fin (S.qk k + 2)) = Fintype.card (DW S.bexp S.hc (jcS S) (k + 1)) := by
  have h2 : Fintype.card (Bits (DW S.bexp S.hc (jcS S) (k + 1))) =
      Fintype.card (Fin (S.shape.R k) × Sec5.Ix S.shape k) :=
    Fintype.card_congr (encI (enc0S S) (encBS hS) (k + 1))
  rw [← h2, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool] at h
  exact Nat.pow_right_injective le_rfl h

/-- A wire enumeration of the data wires at height `k + 1`. -/
noncomputable def φW (hS : S.OK) (k : ℕ) (h : Fintype.card (Bits (Fin (S.qk k + 2))) =
    Fintype.card (Fin (S.shape.R k) × Sec5.Ix S.shape k)) :
    Fin (S.qk k + 2) ≃ DW S.bexp S.hc (jcS S) (k + 1) :=
  Fintype.equivOfCardEq (card_qk_DW hS k h)

/-- **The canonical identifications** of the word qubits with the data index: the qubits are
the data wires (`φW`), read through the circuit's encoding `encI`. With these, a basis word
of the two-sided balancing lemma is a gate list on the data wires (`toIx_symm_word`). -/
noncomputable def σCf (hS : S.OK) (k : ℕ) (h : Fintype.card (Bits (Fin (S.qk k + 2))) =
    Fintype.card (Fin (S.shape.R k) × Sec5.Ix S.shape k)) :
    Bits (Fin (S.qk k + 2)) ≃ Fin (S.shape.R k) × Sec5.Ix S.shape k :=
  (Equiv.arrowCongr (φW hS k h) (Equiv.refl Bool)).trans (encI (enc0S S) (encBS hS) (k + 1))

/-- **The public choices of the circuit**: the canonical identifications, and clip thresholds
`τ` (by height), which are arbitrary. -/
noncomputable def σC (hS : S.OK) (τ : ℕ → ℝ) : S.SigmaF := ⟨σCf hS, τ⟩

lemma σC_σ (hS : S.OK) (τ : ℕ → ℝ) : (σC hS τ).σ = σCf hS := rfl

lemma σC_thr (hS : S.OK) (τ : ℕ → ℝ) : (σC hS τ).thr = τ := rfl

/-- The clip thresholds used where a program is chosen by existence (any choice would do). -/
def thr0 : ℕ → ℝ := fun _ => 0

/-- **A basis word through the canonical identification is a gate list on the data wires.** -/
theorem toIx_symm_word (hS : S.OK) (k : ℕ) (h : Fintype.card (Bits (Fin (S.qk k + 2))) =
    Fintype.card (Fin (S.shape.R k) × Sec5.Ix S.shape k)) (w : List (Gate (Fin (S.qk k + 2)))) :
    (toIx (enc0S S) (encBS hS) (k + 1)).symm
        (Matrix.reindex (σCf hS k h) (σCf hS k h) (Circ.listOp w)) =
      Circ.listOp (w.map (Gate.map (φW hS k h))) := by
  rw [Circ.listOp_map (φW hS k h).injective]
  ext z z'
  rw [liftOp_equiv_apply]
  show Matrix.reindex (σCf hS k h) (σCf hS k h) (Circ.listOp w)
      (encI (enc0S S) (encBS hS) (k + 1) z) (encI (enc0S S) (encBS hS) (k + 1) z') = _
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  congr 1
  · funext i
    simp [σCf, Equiv.arrowCongr_apply]
  · funext i
    simp [σCf, Equiv.arrowCongr_apply]

/-- **The colouring reads the group bits.** -/
lemma grp_encBS (hS : S.OK) {k : ℕ} (hk : k < S.L) (p : Bits (FW (S.hc k) (jcS S k))) :
    S.grp k (encBS hS k p) = grpB p := by
  classical
  unfold encBS
  rw [dif_pos hk]
  unfold Sched.grp
  rw [dif_pos (S.card_grp hS hk)]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map]
  rfl

/-- `ς_{k+1} = s/(2D) = 2^{-(jc k + 1)}`. -/
lemma data_ς_jc (hS : S.OK) {σf : S.SigmaF} {θ : S.WC} (c : ℝ) {k : ℕ} (hk : k < S.L) :
    (S.dataW σf θ c).ς (k + 1) = (1 / 2 : ℝ) ^ (jcS S k + 1) := by
  rw [S.data_ς hk, ςd, jcS, if_pos hk]
  have hfe := S.f_le_e hS (S.L - 1 - k) (by omega)
  obtain ⟨d, hd⟩ : ∃ d, S.e (S.L - 1 - k) = S.f (S.L - 1 - k) + d :=
    ⟨_, (Nat.add_sub_cancel' hfe).symm⟩
  rw [hd, Nat.add_sub_cancel_left, pow_succ, pow_add, pow_succ]
  field_simp
  rw [← mul_pow]; norm_num

/-! ### The mass condition at the leaves -/

/-- `b³ λ_L² ≤ 1/16`. -/
lemma b3_lam2_le (hS : S.OK) {c : ℝ} (hc : 0 < c) (hcs : c ≤ 1 / 10 ^ 5) :
    ((2 : ℝ) ^ S.bexp) ^ 3 * S.lam c S.L ^ 2 ≤ 1 / 16 := by
  have hb : (2 : ℝ) ^ S.bexp ≤ 2 * (S.n : ℝ) ^ 5 := by exact_mod_cast hS.b_hi
  have hn : (S.n : ℝ) ≤ 16 ^ S.L := by exact_mod_cast hS.count
  have hl := S.lam_le_pow hS hc S.L le_rfl
  have hl0 := S.lam_pos hc S.L
  have h1 : ((2 : ℝ) ^ S.bexp) ^ 3 ≤ 8 * ((16 : ℝ) ^ S.L) ^ 15 := by
    calc ((2 : ℝ) ^ S.bexp) ^ 3 ≤ (2 * (S.n : ℝ) ^ 5) ^ 3 := by gcongr
      _ = 8 * ((S.n : ℝ) ^ 15) := by ring
      _ ≤ 8 * ((16 : ℝ) ^ S.L) ^ 15 := by gcongr
  have h2 : S.lam c S.L ^ 2 ≤ (c * (1 / 2 ^ 39) ^ S.L) ^ 2 := by gcongr
  have h3 : ((16 : ℝ) ^ S.L) ^ 15 * ((1 / 2 ^ 39) ^ S.L) ^ 2 = (1 / 2 ^ 18) ^ S.L := by
    rw [← pow_mul, ← pow_mul, mul_comm S.L 15, mul_comm S.L 2, pow_mul, pow_mul, ← mul_pow]
    norm_num
  have h4 : (1 / 2 ^ 18 : ℝ) ^ S.L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hc2 : c ^ 2 ≤ (1 / 10 ^ 5) ^ 2 := pow_le_pow_left₀ hc.le hcs 2
  calc ((2 : ℝ) ^ S.bexp) ^ 3 * S.lam c S.L ^ 2
      ≤ (8 * ((16 : ℝ) ^ S.L) ^ 15) * (c * (1 / 2 ^ 39) ^ S.L) ^ 2 := by gcongr
    _ = 8 * c ^ 2 * (((16 : ℝ) ^ S.L) ^ 15 * ((1 / 2 ^ 39) ^ S.L) ^ 2) := by ring
    _ = 8 * c ^ 2 * (1 / 2 ^ 18) ^ S.L := by rw [h3]
    _ ≤ 8 * c ^ 2 * 1 := by gcongr
    _ ≤ 1 / 16 := by nlinarith

/-- **Eq. (136) of the paper at the leaves of the schedule.** -/
lemma leaf_mass (hS : S.OK) {σf : S.SigmaF} {θ : S.WC} {c : ℝ} (hc : 0 < c) (hcs : c ≤ 1 / 10 ^ 5)
    (hμ : S.μ c S.L ≤ 2) (A : Sec5.Mat S.shape 0) (hA : (S.par c).Adm 0 A) :
    Real.sqrt (Fintype.card (Sec5.LQ S.shape)) * fnorm A +
      Fintype.card (Sec5.LQ S.shape) * (S.dataW σf θ c).g ≤ 1 := by
  set b : ℝ := (2 : ℝ) ^ S.bexp with hbdef
  have hb0 : 0 < b := by positivity
  have hcard : (Fintype.card (Sec5.LQ S.shape) : ℝ) = 2 * b ^ 2 := by
    have h : Fintype.card (Sec5.LQ S.shape) = S.shape.dim 0 * (S.shape.dim 0 * 2) := by
      show Fintype.card (Sec5.Ix S.shape 0 × Sec5.Ix S.shape 0 × Bool) = _
      rw [Fintype.card_prod, Fintype.card_prod, Sec5.card_Ix, Fintype.card_bool]
    rw [h]
    simp only [Sec5.Shape.dim, shape, hbdef]
    push_cast; ring
  set l := S.lam c S.L with hl
  have hl0 : 0 < l := S.lam_pos hc S.L
  have hsb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb0.le
  have hsb0 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
  -- the Frobenius envelope
  have hF : fnorm A ≤ 2 * l * Real.sqrt b := by
    have h := hA.2
    simp only [Sched.par, Nat.sub_zero] at h
    have hd : (S.shape.dim 0 : ℝ) = b := by simp [Sec5.Shape.dim, shape, hbdef]
    rw [hd, div_le_iff₀ hsb0] at h
    have hμl : S.μ c S.L * l ≤ 2 * l := mul_le_mul_of_nonneg_right hμ hl0.le
    nlinarith [fnorm_nonneg A]
  -- the grid
  have hg : (S.dataW σf θ c).g ≤ β * l / Real.sqrt b := S.grid_le hc
  have hβ : β = 1 / 256 := rfl
  -- `b √b λ ≤ 1/4`
  have hkey : b * Real.sqrt b * l ≤ 1 / 4 := by
    have h := b3_lam2_le hS hc hcs
    rw [← hbdef] at h
    have hsq : (b * Real.sqrt b * l) ^ 2 = b ^ 3 * l ^ 2 := by
      have : (b * Real.sqrt b * l) ^ 2 = b ^ 2 * (Real.sqrt b * Real.sqrt b) * l ^ 2 := by ring
      rw [this, hsb]; ring
    have h0 : 0 ≤ b * Real.sqrt b * l := by positivity
    nlinarith
  have hs2 : Real.sqrt (2 * b ^ 2) = Real.sqrt 2 * b := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hb0.le]
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [hcard, hs2]
  have e1 : Real.sqrt 2 * b * fnorm A ≤ Real.sqrt 2 * b * (2 * l * Real.sqrt b) :=
    mul_le_mul_of_nonneg_left hF (by positivity)
  have e2 : 2 * b ^ 2 * (S.dataW σf θ c).g ≤ 2 * b ^ 2 * (β * l / Real.sqrt b) :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  have e3 : 2 * b ^ 2 * (β * l / Real.sqrt b) = 2 * β * (b * Real.sqrt b * l) := by
    have hne : Real.sqrt b ≠ 0 := hsb0.ne'
    calc 2 * b ^ 2 * (β * l / Real.sqrt b) = 2 * β * (b * b * l) / Real.sqrt b := by ring
      _ = 2 * β * (b * (Real.sqrt b * Real.sqrt b) * l) / Real.sqrt b := by rw [hsb]
      _ = 2 * β * (b * Real.sqrt b * l) * Real.sqrt b / Real.sqrt b := by ring
      _ = 2 * β * (b * Real.sqrt b * l) := by rw [mul_div_assoc, div_self hne, mul_one]
  have e4 : Real.sqrt 2 * b * (2 * l * Real.sqrt b) = 2 * Real.sqrt 2 * (b * Real.sqrt b * l) := by
    ring
  have h0 : 0 ≤ b * Real.sqrt b * l := by positivity
  rw [e3] at e2
  rw [e4] at e1
  nlinarith

/-- **The grid is at least half its bound**: `g > βλ_L/(2√b)` (`gexp` is the least exponent). -/
lemma grid_gt (hS : S.OK) {c : ℝ} (hc : 0 < c) (hcs : c ≤ 1 / 10 ^ 5) :
    β * S.lam c S.L / (2 * Real.sqrt (2 ^ S.bexp)) < S.grid c := by
  classical
  have hsb : 0 < Real.sqrt ((2 : ℝ) ^ S.bexp) := Real.sqrt_pos.2 (by positivity)
  have hsb1 : 1 ≤ Real.sqrt ((2 : ℝ) ^ S.bexp) := by
    rw [Real.one_le_sqrt]; exact one_le_pow₀ (by norm_num)
  set x := β * S.lam c S.L / Real.sqrt (2 ^ S.bexp) with hx
  have hl := S.lam_le_pow hS hc S.L le_rfl
  have hl0 := S.lam_pos hc S.L
  have hlc : S.lam c S.L ≤ c := by
    refine hl.trans ?_
    have : (1 / 2 ^ 39 : ℝ) ^ S.L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hx1 : x < 1 := by
    rw [hx, div_lt_one hsb]
    have hβ : β = 1 / 256 := rfl
    rw [hβ]; nlinarith
  have hx0 : 0 < x := by rw [hx]; have := β_pos; positivity
  have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ m ≤ x := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hx0 (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨m, hm.le⟩
  have hm : S.gexp c = Nat.find hex := by unfold Sched.gexp; rw [dif_pos hex]
  have hpos : 0 < Nat.find hex := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have := Nat.find_spec hex
    rw [h0, pow_zero] at this
    linarith
  have hmin := Nat.find_min hex (Nat.sub_lt hpos one_pos)
  push_neg at hmin
  have e : (1 / 2 : ℝ) ^ Nat.find hex = 1 / 2 * (1 / 2) ^ (Nat.find hex - 1) := by
    rw [← pow_succ']; congr 1; omega
  have e2 : β * S.lam c S.L / (2 * Real.sqrt (2 ^ S.bexp)) = x / 2 := by
    rw [hx]; field_simp
  unfold Sched.grid
  rw [hm, e, e2]
  linarith

/-- **Eq. (136) of the paper for the program length**: the unary length of every leaf of an
admissible target is at most `2^{k2 + 10} = 2048 b²`
(`Σ|n_q| ≤ √(2b²)‖A‖_F/g + 2b² ≤ (4√2/β + 2) b²`). -/
lemma leaf_massK (hS : S.OK) {σf : S.SigmaF} {θ : S.WC} {c : ℝ} (hc : 0 < c) (hcs : c ≤ 1 / 10 ^ 5)
    (hμ : S.μ c S.L ≤ 2) (A : Sec5.Mat S.shape 0) (hA : (S.par c).Adm 0 A)
    (ω : Sec5.LQ S.shape → Bool) :
    tot (nqOf (bexp := S.bexp) (enc0S S) (S.dataW σf θ c) A ω) ≤ 2 ^ (Prog.k2 S.bexp + 10) := by
  set b : ℝ := (2 : ℝ) ^ S.bexp with hbdef
  have hb0 : 0 < b := by positivity
  have hcard : (Fintype.card (Sec5.LQ S.shape) : ℝ) = 2 * b ^ 2 := by
    have h : Fintype.card (Sec5.LQ S.shape) = S.shape.dim 0 * (S.shape.dim 0 * 2) := by
      show Fintype.card (Sec5.Ix S.shape 0 × Sec5.Ix S.shape 0 × Bool) = _
      rw [Fintype.card_prod, Fintype.card_prod, Sec5.card_Ix, Fintype.card_bool]
    rw [h]
    simp only [Sec5.Shape.dim, shape, hbdef]
    push_cast; ring
  set l := S.lam c S.L with hl
  have hl0 : 0 < l := S.lam_pos hc S.L
  have hsb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb0.le
  have hsb0 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
  have hF : fnorm A ≤ 2 * l * Real.sqrt b := by
    have h := hA.2
    simp only [Sched.par, Nat.sub_zero] at h
    have hd : (S.shape.dim 0 : ℝ) = b := by simp [Sec5.Shape.dim, shape, hbdef]
    rw [hd, div_le_iff₀ hsb0] at h
    have hμl : S.μ c S.L * l ≤ 2 * l := mul_le_mul_of_nonneg_right hμ hl0.le
    nlinarith [fnorm_nonneg A]
  have hg := grid_gt hS hc hcs
  rw [← hbdef] at hg
  have hg0 : 0 < (S.dataW σf θ c).g := S.grid_pos c
  have hgd : (S.dataW σf θ c).g = S.grid c := rfl
  have hβ : β = 1 / 256 := rfl
  -- `‖A‖_F / g ≤ 1024 b`
  have hFg : fnorm A / (S.dataW σf θ c).g ≤ 1024 * b := by
    rw [div_le_iff₀ hg0, hgd]
    have h1 : 2 * l * Real.sqrt b ≤ 1024 * b * (β * l / (2 * Real.sqrt b)) := by
      rw [hβ]
      have e : 1024 * b * (1 / 256 * l / (2 * Real.sqrt b)) = 2 * l * (b / Real.sqrt b) := by
        field_simp; ring
      rw [e]
      have e2 : b / Real.sqrt b = Real.sqrt b := by
        rw [div_eq_iff hsb0.ne']; exact hsb.symm
      rw [e2]
    have h2 : 1024 * b * (β * l / (2 * Real.sqrt b)) ≤ 1024 * b * S.grid c :=
      mul_le_mul_of_nonneg_left hg.le (by positivity)
    linarith
  have hmass := tot_le_mass (bexp := S.bexp) (enc0S S) (S.dataW σf θ c) hg0 A ω
  rw [hcard] at hmass
  have hs2 : Real.sqrt (2 * b ^ 2) = Real.sqrt 2 * b := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hb0.le]
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [hs2, mul_div_assoc] at hmass
  have h3 : Real.sqrt 2 * b * (fnorm A / (S.dataW σf θ c).g) ≤ 3 / 2 * b * (1024 * b) := by
    have h0 : 0 ≤ fnorm A / (S.dataW σf θ c).g := div_nonneg (fnorm_nonneg A) hg0.le
    calc Real.sqrt 2 * b * (fnorm A / (S.dataW σf θ c).g)
        ≤ 3 / 2 * b * (fnorm A / (S.dataW σf θ c).g) := by gcongr
      _ ≤ 3 / 2 * b * (1024 * b) := by gcongr
  have h4 : (2 : ℝ) ^ (Prog.k2 S.bexp + 10) = 2048 * b ^ 2 := by
    rw [hbdef, Prog.k2, show 2 * S.bexp + 1 + 10 = 11 + S.bexp * 2 by ring, pow_add, pow_mul]
    norm_num
  have h5 : (tot (nqOf (bexp := S.bexp) (enc0S S) (S.dataW σf θ c) A ω) : ℝ) ≤
      (2 : ℝ) ^ (Prog.k2 S.bexp + 10) := by
    rw [h4]; nlinarith
  exact_mod_cast h5

/-- **Every sample of an admissible target has leaves of unary length at most `2^{k2 + 10}`.** -/
theorem massK_of_adm (hS : S.OK) {σf : S.SigmaF} {θ : S.WC} {c : ℝ} (hc : 0 < c) (hcs : c ≤ 1 / 10 ^ 5)
    (hμ : S.μ c S.L ≤ 2) (hP : Sec5.Hyp (S.dataW σf θ c) (S.par c)) :
    ∀ k, k ≤ S.L → ∀ (A : Sec5.Mat S.shape k) (ω : Sec5.Samp S.shape k), (S.par c).Adm k A →
      MassOK (m := Prog.k2 S.bexp + 10) (enc0S S) (S.dataW σf θ c) k A ω
  | 0, _, A, ω, hA => leaf_massK hS hc hcs hμ A hA ω
  | k + 1, hk, A, ω, hA => by
    intro c'
    exact massK_of_adm hS hc hcs hμ hP k (by omega) _ _ (hP.adm_child k (by exact hk) A hA ω.1 c')

/-- **Every sample of an admissible target satisfies the interval condition at every leaf.** -/
theorem massOK_of_adm (hS : S.OK) {σf : S.SigmaF} {θ : S.WC} {c : ℝ} (hc : 0 < c) (hcs : c ≤ 1 / 10 ^ 5)
    (hμ : S.μ c S.L ≤ 2) (hP : Sec5.Hyp (S.dataW σf θ c) (S.par c)) :
    ∀ k, k ≤ S.L → ∀ (A : Sec5.Mat S.shape k) (ω : Sec5.Samp S.shape k), (S.par c).Adm k A →
      MassOK (m := S.gexp c) (enc0S S) (S.dataW σf θ c) k A ω
  | 0, _, A, ω, hA => tot_le_of_mass (enc0S S) (S.dataW σf θ c) rfl A
      (leaf_mass hS hc hcs hμ A hA) ω
  | k + 1, hk, A, ω, hA => by
    intro c'
    exact massOK_of_adm hS hc hcs hμ hP k (by omega) _ _ (hP.adm_child k (by exact hk) A hA ω.1 c')

/-! ### The leaf grid and the wire counts -/

/-- `λ_L ≥ c 2^{-(n-1)}`: every level factor `2/σ_j ≥ 2^{-e_j}`. -/
lemma lam_ge (hS : S.OK) {c : ℝ} (hc : 0 < c) : c * (1 / 2 : ℝ) ^ (S.n - 1) ≤ S.lam c S.L := by
  unfold Sched.lam
  have h1 : ∀ i ∈ range S.L, (1 / 2 : ℝ) ^ (S.e i) ≤ 2 / S.σ i := by
    intro i hi
    rw [mem_range] at hi
    have hfe := S.f_le_e hS i hi
    have hσ : S.σ i ≤ 2 ^ S.e i := by
      unfold Sched.σ
      have hs : 1 ≤ Real.sqrt (2 ^ S.e i) := by
        rw [Real.one_le_sqrt]; exact one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ S.f i / Real.sqrt (2 ^ S.e i) ≤ 2 ^ S.f i := div_le_self (by positivity) hs
        _ ≤ 2 ^ S.e i := pow_le_pow_right₀ (by norm_num) hfe
    have hσ0 := S.σ_pos i
    rw [le_div_iff₀ hσ0]
    calc (1 / 2 : ℝ) ^ S.e i * S.σ i ≤ (1 / 2) ^ S.e i * 2 ^ S.e i := by gcongr
      _ = 1 := by rw [← mul_pow]; norm_num
      _ ≤ 2 := by norm_num
  have h2 : ∏ i ∈ range S.L, (1 / 2 : ℝ) ^ (S.e i) ≤ ∏ i ∈ range S.L, (2 / S.σ i) :=
    Finset.prod_le_prod (fun i _ => by positivity) h1
  have h3 : ∏ i ∈ range S.L, (1 / 2 : ℝ) ^ (S.e i) = (1 / 2) ^ (∑ i ∈ range S.L, S.e i) :=
    Finset.prod_pow_eq_pow_sum _ _ _
  have h4 : (1 / 2 : ℝ) ^ (S.n - 1) ≤ (1 / 2) ^ (∑ i ∈ range S.L, S.e i) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hS.sum_e; omega)
  calc c * (1 / 2 : ℝ) ^ (S.n - 1) ≤ c * (1 / 2) ^ (∑ i ∈ range S.L, S.e i) :=
        mul_le_mul_of_nonneg_left h4 hc.le
    _ = c * ∏ i ∈ range S.L, (1 / 2 : ℝ) ^ (S.e i) := by rw [h3]
    _ ≤ c * ∏ i ∈ range S.L, (2 / S.σ i) := mul_le_mul_of_nonneg_left h2 hc.le

/-- **The leaf address width is `O(n)`**: `m ≤ 2n + 8 + M` whenever `2^{-M} ≤ c`. -/
lemma gexp_le (hS : S.OK) {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : (1 / 2 : ℝ) ^ M ≤ c) :
    S.gexp c ≤ 2 * S.n + 8 + M := by
  classical
  have key : (1 / 2 : ℝ) ^ (2 * S.n + 8 + M) ≤ β * S.lam c S.L / Real.sqrt (2 ^ S.bexp) := by
    have hl := lam_ge hS hc
    have hb : S.bexp ≤ S.n := by have := hS.sum_e; omega
    have hsq : Real.sqrt (2 ^ S.bexp) ≤ 2 ^ S.n := by
      have h1 : (1 : ℝ) ≤ 2 ^ S.bexp := one_le_pow₀ (by norm_num)
      calc Real.sqrt (2 ^ S.bexp) ≤ 2 ^ S.bexp := by
            rw [Real.sqrt_le_left (by positivity)]; nlinarith
        _ ≤ 2 ^ S.n := pow_le_pow_right₀ (by norm_num) hb
    have hs0 : 0 < Real.sqrt ((2 : ℝ) ^ S.bexp) := Real.sqrt_pos.2 (by positivity)
    rw [le_div_iff₀ hs0]
    have e1 : (1 / 2 : ℝ) ^ (2 * S.n + 8 + M) * 2 ^ S.n = β * (1 / 2) ^ M * (1 / 2) ^ S.n := by
      have h2 : (1 / 2 : ℝ) ^ S.n * 2 ^ S.n = 1 := by rw [← mul_pow]; norm_num
      rw [show 2 * S.n + 8 + M = S.n + S.n + 8 + M by ring, pow_add, pow_add, pow_add]
      have hβ' : β = (1 / 2 : ℝ) ^ 8 := by unfold β; norm_num
      rw [hβ']
      calc (1 / 2 : ℝ) ^ S.n * (1 / 2) ^ S.n * (1 / 2) ^ 8 * (1 / 2) ^ M * 2 ^ S.n
          = ((1 / 2 : ℝ) ^ S.n * 2 ^ S.n) * ((1 / 2) ^ 8 * (1 / 2) ^ M * (1 / 2) ^ S.n) := by
            ring
        _ = (1 / 2) ^ 8 * (1 / 2) ^ M * (1 / 2) ^ S.n := by rw [h2, one_mul]
    have hn1 : (1 / 2 : ℝ) ^ S.n ≤ (1 / 2) ^ (S.n - 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hβ := β_pos
    calc (1 / 2 : ℝ) ^ (2 * S.n + 8 + M) * Real.sqrt (2 ^ S.bexp)
        ≤ (1 / 2 : ℝ) ^ (2 * S.n + 8 + M) * 2 ^ S.n := by gcongr
      _ = β * (1 / 2) ^ M * (1 / 2) ^ S.n := e1
      _ ≤ β * c * (1 / 2) ^ (S.n - 1) := by gcongr
      _ = β * (c * (1 / 2) ^ (S.n - 1)) := by ring
      _ ≤ β * S.lam c S.L := mul_le_mul_of_nonneg_left hl hβ.le
  unfold Sched.gexp
  rw [dif_pos ⟨_, key⟩]
  exact Nat.find_min' _ key

/-- The data wires number `hexp k` at height `k`; at the root, `n - 1`. -/
lemma card_DW (hS : S.OK) :
    ∀ k, k ≤ S.L → Fintype.card (DW S.bexp S.hc (jcS S) k) = S.hexp k
  | 0, _ => by
    show Fintype.card (Fin S.bexp) = _
    rw [Fintype.card_fin]; simp [Sched.hexp]
  | k + 1, hk => by
    show Fintype.card (FW (S.hc k) (jcS S k) ⊕ DW S.bexp S.hc (jcS S) k) = _
    rw [Fintype.card_sum, card_DW hS k (by omega), Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, hc_add_jc hS (by omega), Sched.hexp, Sched.hexp, sum_range_succ]
    ring

/-- The work wires at height `k` number at most `m + 1 + 2 hexp k + 5k`. -/
lemma card_WW_le (hS : S.OK) (m : ℕ) :
    ∀ k, k ≤ S.L → Fintype.card (WW m S.hc (jcS S) k) ≤ m + 1 + 2 * S.hexp k + 5 * k
  | 0, _ => by
    show Fintype.card (Fin m ⊕ Unit) ≤ _
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
  | k + 1, hk => by
    have ih := card_WW_le hS m k (by omega)
    have h1 := hc_add_jc hS (k := k) (by omega)
    show Fintype.card (Fin (S.hc k + 1) ⊕
      (WN (S.hc k) (jcS S k) (WW m S.hc (jcS S) k) ⊕ Unit)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    rw [Sched.hexp, sum_range_succ]
    rw [Sched.hexp] at ih
    omega

end Prog

end Graded
