import GradedSynthesis.Endpoint.Statements
import GradedSynthesis.Precision.Scale
import GradedSynthesis.Sec11.Uni.Layout

/-!
# Realised programs and their coherent selection (Proposition 3.1, Eqs. (38), (40)–(43))

The precision reduction of Sections 3 and 9 combines `P` programs compiled for different
targets. In the paper's compiler each program comes from its own run, so the same target can be
realised by different programs; the interface allows this. The conditional theorems of
`Precision/Upper.lean` choose one realisation per target by classical choice (`Upper.pick`).
This file records the interface used by the precision reduction.

* `ProgScheme`: program **descriptions** `Desc D` at every data wire set `D` (dimension
  `d = 2^{|D|}`), with a common persistent work register of `work |D| ≤ C d` qubits and a common
  clean embedding `cleanEmb D (Fin (work |D|))`. Every description has an actual unitary
  `unit x`; for `d ≥ 2^{4095}` every target of norm at most `c = 2^{−10}` has a description whose
  actual clean block is within `c/4` (Eq. (41)), and **every array** of descriptions, indexed by
  `m = 2^L` labels, is selected coherently by one elementary circuit with forward, adjoint and
  disabled modes (Eq. (40)) in the sense of Eq. (38), with the bounds of Eqs. (42)–(43).
* `Realised`: a description together with its prescribed target and the evidence that its actual
  block is within `c/4` of that target. An array of realised programs may contain different
  programs for the same target.
* `ProgScheme.select_realised`: on at least 4095 data wires, any number `m ≥ 1` of realised programs (including `m = 1`) is
  selected by padding the array by repetition to `2^L` labels, `m ≤ 2^L < 2m`.
* `records_common`: every measurement record of a selection circuit acts on every mode and label
  as the same nonnegative scalar times the selected operation (forward `W_x`, adjoint `W_xᴴ`,
  or the identity when disabled).
* `fixedAccuracy_of_scheme`, `scheme_of_fixedAccuracy`: the interface is equivalent to
  `FixedAccuracyStatement` (Proposition 3.1 with one program per target).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Precision

/-! ### Binary labels -/

/-- The value of a bit string; bit `i` has weight `2^i`. -/
def bitsVal {L : ℕ} (y : Bits (Fin L)) : ℕ :=
  (finFunctionFinEquiv (fun i => if y i then (1 : Fin 2) else 0) : ℕ)

lemma bitsVal_lt {L : ℕ} (y : Bits (Fin L)) : bitsVal y < 2 ^ L :=
  (finFunctionFinEquiv (fun i => if y i then (1 : Fin 2) else 0)).isLt

lemma bitsVal_binEnc {L q : ℕ} (hq : q < 2 ^ L) : bitsVal (binEnc L q) = q := by
  have h : (fun i : Fin L => if binEnc L q i then (1 : Fin 2) else 0) =
      finFunctionFinEquiv.symm ⟨q, hq⟩ := by
    funext i
    apply Fin.ext
    rw [finFunctionFinEquiv_symm_apply_val]
    simp only [binEnc, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hb : q / 2 ^ (i : ℕ) % 2 = 1
    · simp [hb]
    · have : q / 2 ^ (i : ℕ) % 2 = 0 := by omega
      simp [this]
  unfold bitsVal
  rw [h, Equiv.apply_symm_apply]

lemma bitsVal_injective {L : ℕ} : Function.Injective (bitsVal : Bits (Fin L) → ℕ) := by
  intro y y' h
  have h1 := Fin.ext h
  have h2 := finFunctionFinEquiv.injective h1
  funext i
  have := congrFun h2 i
  cases hy : y i <;> cases hy' : y' i <;> simp_all

lemma binEnc_bitsVal {L : ℕ} (y : Bits (Fin L)) : binEnc L (bitsVal y) = y :=
  bitsVal_injective (bitsVal_binEnc (bitsVal_lt y))

/-! ### Programs and the interface -/

/-- The actual clean block `J_Dᴴ W J_D` of a program unitary `W`, with clean persistent work. -/
noncomputable def progBlock {D : Type} [Fintype D] [DecidableEq D] {w : ℕ}
    (W : Op (D ⊕ Fin w)) : Op D :=
  (cleanEmb D (Fin w))ᴴ * W * cleanEmb D (Fin w)

/-- **The fixed-accuracy selection interface** (Proposition 3.1 for realised programs). For
every data wire set `D` there is a type of program descriptions with a common persistent work
register `Fin (work |D|)` and actual unitaries `unit x`. For `|D| ≥ 4095`:

* `exists_desc` (Eq. (41)): every target `A` with `‖A‖ ≤ c = 2^{−10}` has a description whose
  actual clean block is within `c/4` of `A`;
* `select` (Eqs. (38), (40) and (42)–(43)): every array of `2^L` descriptions (repetitions
  allowed) is selected coherently by one elementary circuit implementing `modeSelect` of their
  actual unitaries: forward, adjoint and disabled modes, with the same record scalars for every
  mode and label. Its worst-record Toffoli count and its width are at most `C d √m` and its
  number of operations, including the preparation of its temporaries, at most
  `C d² m / log₂ (2 + d m)`, `m = 2^L`. -/
structure ProgScheme : Type 1 where
  C : ℝ
  one_le_C : 1 ≤ C
  work : ℕ → ℕ
  work_le : ∀ q, (work q : ℝ) ≤ C * 2 ^ q
  Desc : ∀ (D : Type) [Fintype D] [DecidableEq D], Type
  unit : ∀ {D : Type} [Fintype D] [DecidableEq D],
    Desc D → Op (D ⊕ Fin (work (Fintype.card D)))
  unit_mem : ∀ {D : Type} [Fintype D] [DecidableEq D] (x : Desc D),
    unit x ∈ Matrix.unitaryGroup (Bits (D ⊕ Fin (work (Fintype.card D)))) ℂ
  exists_desc : ∀ (D : Type) [Fintype D] [DecidableEq D], 4095 ≤ Fintype.card D →
    ∀ A : Op D, ‖A‖ ≤ cRad → ∃ x : Desc D, ‖progBlock (unit x) - A‖ ≤ cRad / 4
  select : ∀ (D : Type) [Fintype D] [DecidableEq D], 4095 ≤ Fintype.card D →
    ∀ (L : ℕ) (xs : Bits (Fin L) → Desc D),
      ∃ (t : ℕ) (cs : Circ ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (work (Fintype.card D))))) ⊕ Fin t)),
        cs.Elem ∧
        Implements cs (cleanEmb (Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (work (Fintype.card D))))) (Fin t))
          (modeSelect fun y => unit (xs y)) ∧
        (cs.tofCount : ℝ) ≤ C * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        (Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (work (Fintype.card D))))) ⊕ Fin t) : ℝ) ≤
          C * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        ((t + cs.opCount : ℕ) : ℝ) ≤
          C * (((2 : ℝ) ^ Fintype.card D) ^ 2 * 2 ^ L /
            Real.logb 2 (2 + 2 ^ Fintype.card D * 2 ^ L))

namespace ProgScheme

variable (S : ProgScheme)

lemma C_pos : 0 < S.C := lt_of_lt_of_le one_pos S.one_le_C

/-- The actual clean block of a description. -/
noncomputable def block {D : Type} [Fintype D] [DecidableEq D] (x : S.Desc D) : Op D :=
  progBlock (S.unit x)

/-- **A realised program**: a description, its prescribed target, and the evidence that the
actual clean block is within `c/4` of the target (the acceptance of the run). -/
structure Realised (D : Type) [Fintype D] [DecidableEq D] where
  desc : S.Desc D
  target : Op D
  accepted : ‖S.block desc - target‖ ≤ cRad / 4

/-- Every target of norm at most `c` is realised, for `|D| ≥ 4095`. -/
lemma exists_realised (D : Type) [Fintype D] [DecidableEq D] (hD : 4095 ≤ Fintype.card D)
    (A : Op D) (hA : ‖A‖ ≤ cRad) : ∃ r : S.Realised D, r.target = A := by
  obtain ⟨x, hx⟩ := S.exists_desc D hD A hA
  exact ⟨⟨x, A, hx⟩, rfl⟩

end ProgScheme

/-! ### Padding an array of programs -/

/-- An array of `m ≥ 1` entries padded by repetition of the first entry to `2^L` labels,
`L = ⌈log₂ m⌉`: label `j < m` (in binary) selects entry `j`. -/
def padArr {α : Type*} {m : ℕ} (hm : 0 < m) (xs : Fin m → α) :
    Bits (Fin (Nat.clog 2 m)) → α :=
  fun y => if h : bitsVal y < m then xs ⟨bitsVal y, h⟩ else xs ⟨0, hm⟩

lemma padArr_binEnc {α : Type*} {m : ℕ} (hm : 0 < m) (xs : Fin m → α) (j : Fin m) :
    padArr hm xs (binEnc (Nat.clog 2 m) j) = xs j := by
  have hj : (j : ℕ) < 2 ^ Nat.clog 2 m := lt_of_lt_of_le j.2 (Nat.le_pow_clog (by norm_num) m)
  unfold padArr
  rw [bitsVal_binEnc hj, dif_pos j.2]

lemma le_two_pow_clog (m : ℕ) : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m

lemma two_pow_clog_lt {m : ℕ} (hm : 0 < m) : 2 ^ Nat.clog 2 m < 2 * m := by
  rcases Nat.lt_or_ge 1 m with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have h2 := Nat.clog_pos (b := 2) (by norm_num) h
    obtain ⟨L, hL⟩ : ∃ L, Nat.clog 2 m = L + 1 := ⟨Nat.clog 2 m - 1, by omega⟩
    rw [hL, Nat.pred_succ] at h1
    rw [hL, pow_succ]
    omega
  · have : m = 1 := by omega
    subst this
    simp [Nat.clog_one_right]

lemma sqrt_two_pow_clog_le {m : ℕ} (hm : 0 < m) :
    Real.sqrt (2 ^ Nat.clog 2 m) ≤ Real.sqrt 2 * Real.sqrt m := by
  rw [← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt
  have := two_pow_clog_lt hm
  have h : ((2 ^ Nat.clog 2 m : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast this.le
  push_cast at h
  exact h

namespace ProgScheme

variable (S : ProgScheme)

/-- **Coherent selection of any array of realised programs** (Eqs. (42)–(43) for `m`
programs). On at least 4095 data wires, for `m ≥ 1` realised programs (repeated targets allowed), padding the array by
repetition to `2^L` labels with `m ≤ 2^L < 2m` gives one elementary circuit implementing the mode
selection of their actual unitaries; label `j < m` selects program `j`. Its Toffoli count and
width are at most `√2 C d √m` and its operations, with the preparation of its temporaries, at
most `2 C d² m / log₂ (2 + d m)`. -/
theorem select_realised (D : Type) [Fintype D] [DecidableEq D] (hD : 4095 ≤ Fintype.card D)
    {m : ℕ} (hm : 0 < m) (rs : Fin m → S.Realised D) :
    ∃ (t : ℕ) (cs : Circ ((Fin 2 ⊕ (Fin (Nat.clog 2 m) ⊕
        (D ⊕ Fin (S.work (Fintype.card D))))) ⊕ Fin t)),
      cs.Elem ∧
      Implements cs (cleanEmb (Fin 2 ⊕ (Fin (Nat.clog 2 m) ⊕
          (D ⊕ Fin (S.work (Fintype.card D))))) (Fin t))
        (modeSelect fun y => S.unit (padArr hm (fun j => (rs j).desc) y)) ∧
      (∀ j : Fin m, padArr hm (fun j => (rs j).desc) (binEnc (Nat.clog 2 m) j) = (rs j).desc) ∧
      (cs.tofCount : ℝ) ≤ Real.sqrt 2 * S.C * (2 ^ Fintype.card D * Real.sqrt m) ∧
      (Fintype.card ((Fin 2 ⊕ (Fin (Nat.clog 2 m) ⊕ (D ⊕ Fin (S.work (Fintype.card D))))) ⊕
          Fin t) : ℝ) ≤ Real.sqrt 2 * S.C * (2 ^ Fintype.card D * Real.sqrt m) ∧
      ((t + cs.opCount : ℕ) : ℝ) ≤
        2 * S.C * (((2 : ℝ) ^ Fintype.card D) ^ 2 * m /
          Real.logb 2 (2 + 2 ^ Fintype.card D * m)) := by
  obtain ⟨t, cs, he, hi, htof, hwid, hops⟩ :=
    S.select D hD (Nat.clog 2 m) (padArr hm fun j => (rs j).desc)
  refine ⟨t, cs, he, hi, fun j => padArr_binEnc hm _ j, ?_, ?_, ?_⟩
  · have hs := sqrt_two_pow_clog_le hm
    have hC := S.C_pos
    have hd : (0 : ℝ) ≤ 2 ^ Fintype.card D := by positivity
    calc (cs.tofCount : ℝ) ≤ S.C * (2 ^ Fintype.card D * Real.sqrt (2 ^ Nat.clog 2 m)) := htof
      _ ≤ S.C * (2 ^ Fintype.card D * (Real.sqrt 2 * Real.sqrt m)) := by gcongr
      _ = Real.sqrt 2 * S.C * (2 ^ Fintype.card D * Real.sqrt m) := by ring
  · have hs := sqrt_two_pow_clog_le hm
    have hC := S.C_pos
    calc _ ≤ S.C * (2 ^ Fintype.card D * Real.sqrt (2 ^ Nat.clog 2 m)) := hwid
      _ ≤ S.C * (2 ^ Fintype.card D * (Real.sqrt 2 * Real.sqrt m)) := by gcongr
      _ = Real.sqrt 2 * S.C * (2 ^ Fintype.card D * Real.sqrt m) := by ring
  · have hC := S.C_pos
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmL : (m : ℝ) ≤ 2 ^ Nat.clog 2 m := by exact_mod_cast le_two_pow_clog m
    have hLm : (2 : ℝ) ^ Nat.clog 2 m ≤ 2 * m := by
      have := two_pow_clog_lt hm
      have h : ((2 ^ Nat.clog 2 m : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast this.le
      push_cast at h
      exact h
    have hd1 : (1 : ℝ) ≤ 2 ^ Fintype.card D := one_le_pow₀ (by norm_num)
    have hlog0 : 0 < Real.logb 2 (2 + 2 ^ Fintype.card D * m) :=
      Real.logb_pos (by norm_num) (by nlinarith)
    have hlog : Real.logb 2 (2 + 2 ^ Fintype.card D * m) ≤
        Real.logb 2 (2 + 2 ^ Fintype.card D * 2 ^ Nat.clog 2 m) :=
      Real.logb_le_logb_of_le (by norm_num) (by nlinarith) (by nlinarith)
    calc ((t + cs.opCount : ℕ) : ℝ)
        ≤ S.C * (((2 : ℝ) ^ Fintype.card D) ^ 2 * 2 ^ Nat.clog 2 m /
            Real.logb 2 (2 + 2 ^ Fintype.card D * 2 ^ Nat.clog 2 m)) := hops
      _ ≤ S.C * (((2 : ℝ) ^ Fintype.card D) ^ 2 * (2 * m) /
            Real.logb 2 (2 + 2 ^ Fintype.card D * m)) := by
          gcongr
      _ = 2 * S.C * (((2 : ℝ) ^ Fintype.card D) ^ 2 * m /
            Real.logb 2 (2 + 2 ^ Fintype.card D * m)) := by ring

end ProgScheme

/-! ### Modes and common record scalars -/

/-- The forward mode `(1, 0)`, the adjoint mode `(0, 1)` and the disabled mode `(0, 0)`. -/
def fwdMode : Bits (Fin 2) := fun i => decide (i = 0)
def adjMode : Bits (Fin 2) := fun i => decide (i = 1)
def offMode : Bits (Fin 2) := fun _ => false

section Modes

variable {R : Type*} [Fintype R] [DecidableEq R]

@[simp] lemma modeOp_fwd (W : Op R) : modeOp W fwdMode = W := by
  simp [modeOp, fwdMode]

@[simp] lemma modeOp_adj (W : Op R) : modeOp W adjMode = Wᴴ := by
  simp [modeOp, adjMode]

@[simp] lemma modeOp_off (W : Op R) : modeOp W offMode = 1 := by
  simp [modeOp, offMode]

/-- Both mode wires set also disable the program. -/
lemma modeOp_both (W : Op R) : modeOp W (fun _ => true) = 1 := by
  simp [modeOp]

/-- The sector of mode `μ` and label `x`: `|μ⟩|x⟩|ψ⟩ ↤ |ψ⟩`. -/
noncomputable def sectorEmb {L : ℕ} (μ : Bits (Fin 2)) (x : Bits (Fin L)) :
    Matrix (Bits (Fin 2 ⊕ (Fin L ⊕ R))) (Bits R) ℂ :=
  bemb fun r => Sum.elim μ (Sum.elim x r)

/-- One level of selection: on label `x` the selection acts as `W x`. -/
lemma selectOp_mul_bemb {L : ℕ} (W : Bits (Fin L) → Op R) (x : Bits (Fin L)) :
    selectOp W * bemb (fun r : Bits R => Sum.elim x r) =
      bemb (fun r : Bits R => Sum.elim x r) * W x := by
  ext z r
  rw [mul_bemb_apply, bemb_mul_apply, selectOp, Matrix.of_apply]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [Finset.sum_eq_single (z ∘ Sum.inr)]
  · by_cases hx : z ∘ Sum.inl = x
    · rw [if_pos hx, if_pos, hx]
      funext v
      rcases v with l | b
      · exact congrFun hx l
      · rfl
    · rw [if_neg hx, if_neg]
      intro h
      apply hx
      rw [h]
      rfl
  · intro b _ hb
    rw [if_neg]
    rintro rfl
    exact hb rfl
  · simp

lemma modeOp_selectOp_mul_bemb {L : ℕ} (W : Bits (Fin L) → Op R) (μ : Bits (Fin 2))
    (x : Bits (Fin L)) :
    modeOp (selectOp W) μ * bemb (fun r : Bits R => Sum.elim x r) =
      bemb (fun r : Bits R => Sum.elim x r) * modeOp (W x) μ := by
  unfold modeOp
  split_ifs
  · exact selectOp_mul_bemb W x
  · rw [selectOp_conjTranspose]
    exact selectOp_mul_bemb (fun y => (W y)ᴴ) x
  · rw [Matrix.one_mul, Matrix.mul_one]

/-- **The mode selection on one sector**: on mode `μ` and label `x` it acts as
`modeOp (W x) μ`, i.e. as `W x`, `(W x)ᴴ` or the identity. -/
theorem modeSelect_mul_sectorEmb {L : ℕ} (W : Bits (Fin L) → Op R) (μ : Bits (Fin 2))
    (x : Bits (Fin L)) :
    modeSelect W * sectorEmb μ x = sectorEmb μ x * modeOp (W x) μ := by
  have e : (sectorEmb μ x : Matrix (Bits (Fin 2 ⊕ (Fin L ⊕ R))) (Bits R) ℂ) =
      bemb (fun s : Bits (Fin L ⊕ R) => Sum.elim μ s) * bemb (fun r : Bits R => Sum.elim x r) := by
    rw [sectorEmb, bemb_mul_bemb]
    rfl
  rw [e, modeSelect, ← Matrix.mul_assoc, selectOp_mul_bemb, Matrix.mul_assoc,
    modeOp_selectOp_mul_bemb, ← Matrix.mul_assoc]

/-- **Common record scalars for all modes and labels.** If a circuit implements the mode selection
of `W`, then every measurement record acts on every sector `(μ, x)` as the same scalar `γ_h ≥ 0`
times `modeOp (W x) μ`: forward `W x`, adjoint `(W x)ᴴ`, or the identity when disabled. -/
theorem records_common {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    {W : Bits (Fin L) → Op R} {c : Circ ι} {E : Matrix (Bits ι) (Bits (Fin 2 ⊕ (Fin L ⊕ R))) ℂ}
    (h : Implements c E (modeSelect W)) :
    ∃ γ : List ℝ, (∀ g ∈ γ, 0 ≤ g) ∧ (γ.map (· ^ 2)).sum = 1 ∧
      List.Forall₂ (fun (Rr : Op ι) (g : ℝ) => ∀ (μ : Bits (Fin 2)) (x : Bits (Fin L)),
        Rr * E * sectorEmb (R := R) μ x =
          (g : ℂ) • (E * sectorEmb (R := R) μ x * modeOp (W x) μ)) c.recs γ := by
  obtain ⟨γ, h0, h1, h2⟩ := h
  refine ⟨γ, h0, h1, h2.imp ?_⟩
  intro Rr g hR μ x
  calc Rr * E * sectorEmb (R := R) μ x =
        ((g : ℂ) • (E * modeSelect W)) * sectorEmb (R := R) μ x := by rw [hR]
    _ = (g : ℂ) • (E * (modeSelect W * sectorEmb (R := R) μ x)) := by
        rw [Matrix.smul_mul, Matrix.mul_assoc]
    _ = (g : ℂ) • (E * sectorEmb (R := R) μ x * modeOp (W x) μ) := by
        rw [modeSelect_mul_sectorEmb, Matrix.mul_assoc]

end Modes

/-! ### Equivalence with `FixedAccuracyStatement` -/

/-- The interface gives `FixedAccuracyStatement` (approximation and global modes) with one program per target. -/
theorem fixedAccuracy_of_scheme (S : ProgScheme) : FixedAccuracyStatement := by
  classical
  let prog : ∀ (D : Type) [Fintype D] [DecidableEq D],
      Matrix (Bits D) (Bits D) ℂ → Op (D ⊕ Fin (S.work (Fintype.card D))) :=
    fun D _ _ A => if h : 4095 ≤ Fintype.card D ∧ ‖A‖ ≤ cRad then
      S.unit (Classical.choose (S.exists_desc D h.1 A h.2)) else 1
  refine ⟨S.C, S.work, prog, S.C_pos, S.work_le, ?_, ?_, ?_⟩
  · intro D _ _ A
    show prog D A ∈ _
    simp only [prog]
    split_ifs with h
    · exact S.unit_mem _
    · exact one_mem _
  · intro D _ _ hD A hA
    have h : 4095 ≤ Fintype.card D ∧ ‖A‖ ≤ cRad := ⟨hD, hA⟩
    show ‖(cleanEmb D _)ᴴ * prog D A * cleanEmb D _ - A‖ ≤ cRad / 4
    simp only [prog, dif_pos h]
    exact Classical.choose_spec (S.exists_desc D h.1 A h.2)
  · intro D _ _ hD L tgt htgt
    have h : ∀ y, 4095 ≤ Fintype.card D ∧ ‖tgt y‖ ≤ cRad := fun y => ⟨hD, htgt y⟩
    obtain ⟨t, cs, he, hi, h1, h2, h3⟩ :=
      S.select D hD L (fun y => Classical.choose (S.exists_desc D (h y).1 (tgt y) (h y).2))
    refine ⟨t, cs, he, ?_, h1, h2, h3⟩
    have e : (fun y => prog D (tgt y)) =
        fun y => S.unit (Classical.choose (S.exists_desc D (h y).1 (tgt y) (h y).2)) := by
      funext y
      simp only [prog, dif_pos (h y)]
    rw [e]
    exact hi

/-- Conversely, `FixedAccuracyStatement` (approximation and global modes) with one program per target gives the interface, with the
targets of norm at most `c` as descriptions. -/
theorem scheme_of_fixedAccuracy (h : FixedAccuracyStatement) : Nonempty ProgScheme := by
  obtain ⟨C, work, prog, hC, hwork, hunit, hclose, hsel⟩ := h
  refine ⟨{
    C := max C 1
    one_le_C := le_max_right _ _
    work := work
    work_le := fun q => (hwork q).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity))
    Desc := fun D _ _ => {A : Op D // ‖A‖ ≤ cRad}
    unit := fun {D} _ _ x => prog D x.1
    unit_mem := fun {D} _ _ x => hunit D x.1
    exists_desc := fun D _ _ hD A hA => ⟨⟨A, hA⟩, hclose D hD A hA⟩
    select := fun D _ _ hD L xs => by
      obtain ⟨t, cs, he, hi, h1, h2, h3⟩ := hsel D hD L (fun y => (xs y).1) (fun y => (xs y).2)
      refine ⟨t, cs, he, hi, h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · apply mul_le_mul_of_nonneg_right (le_max_left _ _)
        apply div_nonneg (by positivity)
        apply Real.logb_nonneg (by norm_num)
        have : (0 : ℝ) ≤ 2 ^ Fintype.card D * 2 ^ L := by positivity
        linarith }⟩

end Precision

end Graded
