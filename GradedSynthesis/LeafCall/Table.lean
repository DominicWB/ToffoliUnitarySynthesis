import GradedSynthesis.Phys.Compose
import GradedSynthesis.Semantics.Control
import GradedSynthesis.Bank.HTranspose
import GradedSynthesis.Semantics.Enum

/-!
# Large-leaf calls I: tables, the linear-map module and block-diagonal operators

* `tableMatF tf`: the table matrix `T` of a table function `tf h β j` (high address `h`, low
  address `β`, bit `j`), zero-padded to a square of width `wd ah al K = max (2^ah) (2^al K)`
  (Eq. (186)'s `w = max(M/μ, μK)`; `T` in the top-left block, `hiIx`, `loIx`);
  for an address register split by `eAd : Ad ≃ Fin ah ⊕ Fin al`, `tableMatI eAd cs` is the table
  of the codes `cs` of all addresses.
* `hReg_conj_bil` (**the linear-map module**, Section 7.1): Hadamards on the `b`-register conjugate
  the quadratic phase `(-1)^{aᵀ F b}` into the classical map `b ↦ b ⊕ Fᵀ a`, i.e.
  `L_F = (I ⊗ H) D_F (I ⊗ H)`, for a selected `F` that does not read the `b`-register, with the
  `b`-register injective and disjoint from the `a`-wires.
* `IsBlk X Y`: an operator on `(Lab ⊕ Q) ⊕ T` block diagonal in the label and temporary wires,
  acting by `Y t` on `Q`; on label-determined states it is a selection (`IsBlk.mul_bemb`);
  closed under adjoints and under controls on a temporary wire.
* `exists_eAd`: a balanced address split, module width `≤ 2 √(2^n K) + 2K + 2`; `exists_eAd_le`:
  for `1 ≤ K ≤ 2^n`, `μ = 2^al` within a factor of two of `√(2^n / K)`, module width `≤ 2 √(2^n K)`.
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace LeafCall

/-! ### Enumerations -/

/-- Enumeration of the high addresses. -/
def eIdx (ah : ℕ) : Fin (2 ^ ah) ≃ Bits (Fin ah) :=
  (Rk.eqvOfCard (α := Bits (Fin ah)) rfl).symm

/-- Enumeration of the register bits `(low address, bit)`: the explicit ranking, the low address
in base two (least significant bit first) times `K` plus the bit. -/
def rIdx (al K : ℕ) : Fin (2 ^ al * K) ≃ Bits (Fin al) × Fin K :=
  (Rk.eqvOfCard (α := Bits (Fin al) × Fin K) rfl).symm

/-- The table width `max (2^ah) (2^al K)` (Eq. (186): `w = max(M/μ, μK)`). -/
abbrev wd (ah al K : ℕ) : ℕ := max (2 ^ ah) (2 ^ al * K)

/-- The high-indicator indices `Fin (2^ah)` inside the width (the first `2^ah` indices). -/
def hiIx (ah al K : ℕ) (i : Fin (2 ^ ah)) : Fin (wd ah al K) := Fin.castLE (le_max_left _ _) i

/-- The register-bit indices `Fin (2^al K)` inside the width (the first `2^al K` indices). -/
def loIx (ah al K : ℕ) (j : Fin (2 ^ al * K)) : Fin (wd ah al K) := Fin.castLE (le_max_right _ _) j

@[simp] lemma hiIx_val (ah al K : ℕ) (i : Fin (2 ^ ah)) : (hiIx ah al K i).val = i.val := rfl

@[simp] lemma loIx_val (ah al K : ℕ) (j : Fin (2 ^ al * K)) : (loIx ah al K j).val = j.val := rfl


/-! ### Tables given by a function of the address parts -/

section TableF

variable {ah al K : ℕ}

/-- The zero-padded square matrix of a table function `tf h β j`: the `2^ah × 2^al K` table in
the top-left block of a `w × w` matrix, `w = wd ah al K = max (2^ah) (2^al K)`, zero elsewhere. -/
noncomputable def tableMatF (tf : Bits (Fin ah) → Bits (Fin al) → Fin K → ZMod 2) :
    Matrix (Fin (wd ah al K)) (Fin (wd ah al K)) (ZMod 2) :=
  Matrix.of fun i j => if h : i.val < 2 ^ ah ∧ j.val < 2 ^ al * K then
    tf (eIdx ah ⟨i, h.1⟩) (rIdx al K ⟨j, h.2⟩).1 (rIdx al K ⟨j, h.2⟩).2 else 0

@[simp] lemma tableMatF_hiIx_loIx (tf : Bits (Fin ah) → Bits (Fin al) → Fin K → ZMod 2)
    (i : Fin (2 ^ ah)) (j : Fin (2 ^ al * K)) :
    tableMatF tf (hiIx ah al K i) (loIx ah al K j) =
      tf (eIdx ah i) (rIdx al K j).1 (rIdx al K j).2 := by
  rw [tableMatF, Matrix.of_apply, dif_pos ⟨i.isLt, j.isLt⟩]; rfl

/-- Outside the table block (a row `≥ 2^ah` or a column `≥ 2^al K`) the matrix is zero. -/
lemma tableMatF_eq_zero (tf : Bits (Fin ah) → Bits (Fin al) → Fin K → ZMod 2)
    (i j : Fin (wd ah al K)) (h : ¬ (i.val < 2 ^ ah ∧ j.val < 2 ^ al * K)) :
    tableMatF tf i j = 0 := by
  rw [tableMatF, Matrix.of_apply, dif_neg h]

/-- The zero table function has the zero matrix. -/
theorem tableMatF_zero : tableMatF (fun (_ : Bits (Fin ah)) (_ : Bits (Fin al)) (_ : Fin K) =>
    (0 : ZMod 2)) = 0 := by
  ext i j; simp [tableMatF]

/-- Columns `≥ 2^al K` of the transpose action are zero. -/
lemma mvBits_tableMatF_of_le (tf : Bits (Fin ah) → Bits (Fin al) → Fin K → ZMod 2)
    (u : Bits (Fin (wd ah al K))) (k : Fin (wd ah al K)) (hk : 2 ^ al * K ≤ k.val) :
    mvBits (tableMatF tf)ᵀ u k = false := by
  unfold mvBits
  rw [Finset.sum_eq_zero]
  · decide
  · intro i _
    rw [Matrix.transpose_apply, tableMatF_eq_zero _ _ _ (fun h => absurd h.2 (by omega)), zero_mul]

lemma mvBits_tableMatF_loIx (tf : Bits (Fin ah) → Bits (Fin al) → Fin K → ZMod 2)
    (u : Bits (Fin (wd ah al K))) (j : Fin (2 ^ al * K)) :
    mvBits (tableMatF tf)ᵀ u (loIx ah al K j) =
      decide (∑ ie, tf (eIdx ah ie) (rIdx al K j).1 (rIdx al K j).2 *
        bv (u (hiIx ah al K ie)) = 1) := by
  unfold mvBits
  congr 2
  have hinj : Function.Injective (hiIx ah al K) := fun a b h =>
    Fin.ext (by simpa using congrArg Fin.val h)
  calc ∑ i, (tableMatF tf)ᵀ (loIx ah al K j) i * bv (u i)
      = ∑ i ∈ Finset.univ.map ⟨hiIx ah al K, hinj⟩,
          (tableMatF tf)ᵀ (loIx ah al K j) i * bv (u i) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have : ¬ i.val < 2 ^ ah := fun h =>
          hi (Finset.mem_map.2 ⟨⟨i, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [Matrix.transpose_apply, tableMatF_eq_zero _ _ _ (fun h => this h.1), zero_mul]
    _ = _ := by
        rw [Finset.sum_map]
        simp

/-- On one-hot indicators of `h₀`, the sum picks the row `h₀`. -/
lemma sum_tf_onehot (tf : Bits (Fin ah) → Bits (Fin al) → Fin K → ZMod 2) (h₀ : Bits (Fin ah))
    (β : Bits (Fin al)) (j : Fin K) :
    ∑ ie, tf (eIdx ah ie) β j * bv (decide (h₀ = eIdx ah ie)) = tf h₀ β j := by
  rw [(eIdx ah).sum_comp (fun h => tf h β j * bv (decide (h₀ = h)))]
  rw [Finset.sum_eq_single h₀]
  · simp
  · intro h _ hh
    rw [decide_eq_false (Ne.symm hh)]
    simp
  · simp

end TableF

lemma decide_bv_eq_one (b : Bool) : decide (bv b = 1) = b := by
  cases b <;> decide

/-! ### Address registers -/

section Adr

variable {Ad : Type} {ah al : ℕ} (eAd : Ad ≃ Fin ah ⊕ Fin al)

/-- The high part of an address. -/
def adrHi (a : Bits Ad) : Bits (Fin ah) := fun i => a (eAd.symm (Sum.inl i))

/-- The low part of an address. -/
def adrLo (a : Bits Ad) : Bits (Fin al) := fun i => a (eAd.symm (Sum.inr i))

/-- The address with given high and low parts. -/
def adrMk (h : Bits (Fin ah)) (β : Bits (Fin al)) : Bits Ad := fun v => Sum.elim h β (eAd v)

lemma adrMk_hi_lo (a : Bits Ad) : adrMk eAd (adrHi eAd a) (adrLo eAd a) = a := by
  funext v
  unfold adrMk adrHi adrLo
  rcases h : eAd v with i | i
  · simp only [Sum.elim_inl]; rw [← h, Equiv.symm_apply_apply]
  · simp only [Sum.elim_inr]; rw [← h, Equiv.symm_apply_apply]

variable {K : ℕ}

/-- **The table of the codes of all addresses.** -/
noncomputable def tableMatI (cs : Bits Ad → Bits (Fin K)) :
    Matrix (Fin (wd ah al K)) (Fin (wd ah al K)) (ZMod 2) :=
  tableMatF (fun h β j => bv (cs (adrMk eAd h β) j))

/-- **The zero code family has the zero table.** -/
theorem tableMatI_zero : tableMatI eAd (fun (_ : Bits Ad) (_ : Fin K) => false) = 0 := by
  unfold tableMatI
  simp only [bv_false]
  exact tableMatF_zero

end Adr


/-! ### The linear-map module: Hadamard conjugation of a quadratic phase -/

section HConj

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- `xᵀ F y = y · (Fᵀ x)`. -/
lemma zbil_eq_zdot_mvBits (F : Matrix (Fin w) (Fin w) (ZMod 2)) (x y : Bits (Fin w)) :
    Circ.zbil F x y = zdot y (mvBits Fᵀ x) := by
  unfold Circ.zbil zdot
  simp only [bv_mvBits, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Column expansion of a Hadamard layer on an injective register `r`. -/
lemma listOp_hReg_col {r : Fin w → ι} (hr : Function.Injective r) (y z : Bits ι) :
    Circ.listOp (Circ.hReg r) y z =
      ∑ v : Bits (Fin w), if y = regSet r v z then invSqrt2 ^ w * sgn (zdot v (z ∘ r)) else 0 := by
  rw [Circ.listOp_hReg hr]
  simp_rw [regSet_eq_iff hr]
  by_cases h : ∀ v', (¬∃ i, r i = v') → y v' = z v'
  · rw [if_pos h, Finset.sum_eq_single (y ∘ r)]
    · rw [if_pos ⟨rfl, h⟩]
    · intro v _ hv
      rw [if_neg]
      rintro ⟨h1, _⟩
      exact hv h1.symm
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg]
    rintro ⟨_, h2⟩
    exact h h2

lemma invSqrt2_pow_sq_mul_two_pow (w : ℕ) : invSqrt2 ^ w * invSqrt2 ^ w * (2 : ℂ) ^ w = 1 := by
  rw [← mul_pow, ← mul_pow, invSqrt2_mul_self]
  rw [show (1 / 2 * 2 : ℂ) = 1 by norm_num, one_pow]

/-- **The selected linear-map module.** Let `F z` be a binary matrix that does not read the
register `xb`, with `xb` injective and disjoint from `xa`. Hadamards on `xb` conjugate the
quadratic phase `(-1)^{(z_a)ᵀ F z_b}` into the
classical map `z_b ↦ z_b ⊕ Fᵀ z_a`. -/
theorem hReg_conj_bil {xa xb : Fin w → ι} (hb : Function.Injective xb)
    (hab : ∀ i j, xa i ≠ xb j)
    (F : Bits ι → Matrix (Fin w) (Fin w) (ZMod 2)) (hF : ∀ z v, F (regSet xb v z) = F z) :
    Circ.listOp (Circ.hReg xb) * mono id (fun z => sgn (Circ.zbil (F z) (z ∘ xa) (z ∘ xb))) *
        Circ.listOp (Circ.hReg xb) =
      mono (fun z => regSet xb (bxor (z ∘ xb) (mvBits (F z)ᵀ (z ∘ xa))) z) (fun _ => 1) := by
  ext z'' z
  have hxa : ∀ v, regSet xb v z ∘ xa = z ∘ xa := fun v =>
    regSet_comp_of_disjoint (fun i j => (hab j i).symm) v z
  set m := mvBits (F z)ᵀ (z ∘ xa) with hm
  -- expand the right Hadamard layer by columns
  have e1 : (Circ.listOp (Circ.hReg xb) *
      mono id (fun z => sgn (Circ.zbil (F z) (z ∘ xa) (z ∘ xb))) *
      Circ.listOp (Circ.hReg xb)) z'' z =
      ∑ v : Bits (Fin w), Circ.listOp (Circ.hReg xb) z'' (regSet xb v z) *
        sgn (zdot v m) * (invSqrt2 ^ w * sgn (zdot v (z ∘ xb))) := by
    rw [Matrix.mul_apply]
    simp_rw [listOp_hReg_col hb _ z, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    rw [mul_mono_apply]
    simp only [id]
    rw [hF, hxa, regSet_comp hb, zbil_eq_zdot_mvBits]
  rw [e1]
  simp_rw [Circ.listOp_hReg hb z'']
  have hoff : ∀ v, (∀ v' : ι, (¬∃ i, xb i = v') → z'' v' = regSet xb v z v') ↔
      (∀ v' : ι, (¬∃ i, xb i = v') → z'' v' = z v') := by
    intro v
    constructor
    · intro h v' hv'
      rw [h v' hv', regSet_apply_of_not_mem _ _ _ hv']
    · intro h v' hv'
      rw [h v' hv', regSet_apply_of_not_mem _ _ _ hv']
  simp_rw [hoff, regSet_comp hb]
  rw [mono_apply]
  by_cases h0 : ∀ v' : ι, (¬∃ i, xb i = v') → z'' v' = z v'
  · simp only [if_pos h0]
    have hsum : ∑ v : Bits (Fin w), invSqrt2 ^ w * sgn (zdot (z'' ∘ xb) v) * sgn (zdot v m) *
        (invSqrt2 ^ w * sgn (zdot v (z ∘ xb))) =
        invSqrt2 ^ w * invSqrt2 ^ w *
          ∑ v : Bits (Fin w), sgn (zdot (bxor (bxor (z'' ∘ xb) m) (z ∘ xb)) v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [zdot_bxor_left, zdot_bxor_left, sgn_add, sgn_add, zdot_comm m v, zdot_comm (z ∘ xb) v]
      ring
    rw [hsum, sum_sgn_zdot]
    have hiff : bxor (bxor (z'' ∘ xb) m) (z ∘ xb) = bzero ↔ z'' ∘ xb = bxor (z ∘ xb) m := by
      constructor
      · intro h
        have h' := congrArg (fun u => bxor u (bxor (z ∘ xb) m)) h
        simp only [bxor_zero_left] at h'
        rw [← h']
        funext i
        simp only [bxor]
        cases (z'' ∘ xb) i <;> cases m i <;> cases (z ∘ xb) i <;> rfl
      · intro h
        rw [h]
        funext i
        simp only [bxor, bzero]
        cases m i <;> cases (z ∘ xb) i <;> rfl
    have htarget : z'' = regSet xb (bxor (z ∘ xb) m) z ↔ z'' ∘ xb = bxor (z ∘ xb) m :=
      (regSet_eq_iff hb _ _ _).trans ⟨fun h => h.1, fun h => ⟨h, h0⟩⟩
    by_cases ht : z'' ∘ xb = bxor (z ∘ xb) m
    · rw [if_pos (hiff.2 ht), if_pos (htarget.2 ht)]
      exact invSqrt2_pow_sq_mul_two_pow w
    · rw [if_neg (fun h => ht (hiff.1 h)), if_neg (fun h => ht (htarget.1 h))]
      ring
  · simp only [if_neg h0, zero_mul, Finset.sum_const_zero]
    rw [if_neg]
    intro h
    apply h0
    intro v' hv'
    rw [h, regSet_apply_of_not_mem _ _ _ hv']

end HConj

/-! ### Operators block diagonal in the label and the temporaries -/

section Blk

variable {Lab Q T : Type*} [Fintype Lab] [DecidableEq Lab] [Fintype Q] [DecidableEq Q]
  [Fintype T] [DecidableEq T]

/-- `X` is block diagonal in the label wires `Lab` and the temporaries `T`, acting on the
remaining persistent wires `Q` by `Y t` (`t` the value of the temporaries). -/
def IsBlk (X : Op ((Lab ⊕ Q) ⊕ T)) (Y : Bits T → Op Q) : Prop :=
  ∀ z z' : Bits ((Lab ⊕ Q) ⊕ T), X z z' =
    if z ∘ Sum.inr = z' ∘ Sum.inr ∧ z ∘ Sum.inl ∘ Sum.inl = z' ∘ Sum.inl ∘ Sum.inl then
      Y (z' ∘ Sum.inr) (z ∘ Sum.inl ∘ Sum.inr) (z' ∘ Sum.inl ∘ Sum.inr) else 0

/-- The basis state with persistent value `p` and temporaries determined by the label. -/
def labSt (τ : Bits Lab → Bits T) (p : Bits (Lab ⊕ Q)) : Bits ((Lab ⊕ Q) ⊕ T) :=
  Sum.elim p (τ (p ∘ Sum.inl))

omit [Fintype Lab] [DecidableEq Lab] [Fintype Q] [DecidableEq Q] [Fintype T] [DecidableEq T] in
lemma labSt_inl (τ : Bits Lab → Bits T) (p : Bits (Lab ⊕ Q)) :
    labSt τ p ∘ Sum.inl = p := rfl

omit [Fintype Lab] [DecidableEq Lab] [Fintype Q] [DecidableEq Q] [Fintype T] [DecidableEq T] in
lemma labSt_inr (τ : Bits Lab → Bits T) (p : Bits (Lab ⊕ Q)) :
    labSt τ p ∘ Sum.inr = τ (p ∘ Sum.inl) := rfl

/-- **A block-diagonal operator on label-determined states is a selection.** -/
theorem IsBlk.mul_bemb {X : Op ((Lab ⊕ Q) ⊕ T)} {Y : Bits T → Op Q} (h : IsBlk X Y)
    (τ : Bits Lab → Bits T) :
    (X * bemb (labSt (Q := Q) τ) : Matrix (Bits ((Lab ⊕ Q) ⊕ T)) (Bits (Lab ⊕ Q)) ℂ) =
      bemb (labSt (Q := Q) τ) * selOpG (fun ℓ => Y (τ ℓ)) := by
  ext z p
  rw [mul_bemb_apply, bemb_mul_apply, h, labSt_inr]
  have hl : (labSt τ p) ∘ Sum.inl ∘ Sum.inl = p ∘ Sum.inl := rfl
  have hq : (labSt τ p) ∘ Sum.inl ∘ Sum.inr = p ∘ Sum.inr := rfl
  rw [hl, hq]
  by_cases hz : z ∘ Sum.inr = τ (z ∘ Sum.inl ∘ Sum.inl)
  · have hzs : z = labSt τ (z ∘ Sum.inl) := by
      funext v
      rcases v with v | v
      · rfl
      · exact congrFun hz v
    rw [Finset.sum_eq_single (z ∘ Sum.inl)]
    · rw [if_pos hzs]
      simp only [selOpG, Matrix.of_apply]
      by_cases hlab : z ∘ Sum.inl ∘ Sum.inl = p ∘ Sum.inl
      · have hzt : z ∘ Sum.inr = τ (p ∘ Sum.inl) := by rw [hz]; exact congrArg τ hlab
        rw [if_pos ⟨hzt, hlab⟩]
        rw [if_pos (show (z ∘ Sum.inl) ∘ Sum.inl = p ∘ Sum.inl from hlab)]
        rw [show (z ∘ Sum.inl) ∘ Sum.inl = p ∘ Sum.inl from hlab]
        rfl
      · rw [if_neg (fun h' => hlab h'.2)]
        rw [if_neg (show ¬ (z ∘ Sum.inl) ∘ Sum.inl = p ∘ Sum.inl from hlab)]
    · intro p' _ hp'
      rw [if_neg]
      intro h'
      apply hp'
      rw [h']
      rfl
    · simp
  · rw [if_neg]
    · symm
      apply Finset.sum_eq_zero
      intro p' _
      rw [if_neg]
      intro h'
      apply hz
      rw [h']
      rfl
    · rintro ⟨h1, h2⟩
      apply hz
      rw [h1, h2]

omit [DecidableEq Lab] [Fintype Q] [DecidableEq Q] [DecidableEq T] in
/-- Adjoints of block-diagonal operators. -/
theorem IsBlk.conjTranspose {X : Op ((Lab ⊕ Q) ⊕ T)} {Y : Bits T → Op Q} (h : IsBlk X Y) :
    IsBlk Xᴴ (fun t => (Y t)ᴴ) := by
  intro z z'
  rw [Matrix.conjTranspose_apply, h]
  dsimp only
  by_cases hc : z ∘ Sum.inr = z' ∘ Sum.inr ∧ z ∘ Sum.inl ∘ Sum.inl = z' ∘ Sum.inl ∘ Sum.inl
  · rw [if_pos ⟨hc.1.symm, hc.2.symm⟩, if_pos hc, Matrix.conjTranspose_apply, hc.1]
  · rw [if_neg (fun h' => hc ⟨h'.1.symm, h'.2.symm⟩), if_neg hc, star_zero]

/-- Controls on a temporary wire. -/
theorem IsBlk.ctrlOp {X : Op ((Lab ⊕ Q) ⊕ T)} {Y : Bits T → Op Q} (h : IsBlk X Y) (c : T) :
    IsBlk (Graded.ctrlOp (Sum.inr c) X) (fun t => if t c then Y t else 1) := by
  intro z z'
  unfold Graded.ctrlOp Circ.proj
  rw [Matrix.add_apply, mono_id_eq_diagonal, mono_id_eq_diagonal, Matrix.diagonal_mul,
    Matrix.diagonal_apply, h]
  dsimp only [Function.comp_apply]
  by_cases hc : z ∘ Sum.inr = z' ∘ Sum.inr ∧ z ∘ Sum.inl ∘ Sum.inl = z' ∘ Sum.inl ∘ Sum.inl
  · rw [if_pos hc, if_pos hc]
    have hzc : z (Sum.inr c) = z' (Sum.inr c) := congrFun hc.1 c
    rw [hzc]
    by_cases hz' : z' (Sum.inr c) = true
    · simp only [hz', if_true, Bool.true_eq_false, if_false, ite_self, one_mul, zero_add]
    · have hf : z' (Sum.inr c) = false := by simpa using hz'
      simp only [hf, if_true, Bool.false_eq_true, if_false, zero_mul, add_zero, Matrix.one_apply]
      by_cases hzz : z = z'
      · subst hzz
        simp
      · rw [if_neg hzz, if_neg]
        intro hq
        apply hzz
        funext v
        rcases v with (v | v) | v
        · exact congrFun hc.2 v
        · exact congrFun hq v
        · exact congrFun hc.1 v
  · rw [if_neg hc, if_neg hc, mul_zero, add_zero]
    rw [if_neg]
    intro hzz
    apply hc
    subst hzz
    exact ⟨rfl, rfl⟩

end Blk

/-! ### Selections on states with an embedded label -/

section BlkI

variable {Lab PL Q T : Type*} [Fintype Lab] [DecidableEq Lab] [Fintype PL] [DecidableEq PL]
  [Fintype Q] [DecidableEq Q] [Fintype T] [DecidableEq T]

/-- The basis state with logical value `s`: the label embedded by `ι`, the remaining persistent
wires copied, and temporaries `τ` of the label. -/
def labStI (ι : Bits Lab → Bits PL) (τ : Bits Lab → Bits T) (s : Bits (Lab ⊕ Q)) :
    Bits ((PL ⊕ Q) ⊕ T) :=
  Sum.elim (Sum.elim (ι (s ∘ Sum.inl)) (s ∘ Sum.inr)) (τ (s ∘ Sum.inl))

/-- **A block-diagonal operator on embedded-label states (`ι` injective) is a selection.** -/
theorem IsBlk.mul_bembI {X : Op ((PL ⊕ Q) ⊕ T)} {Y : Bits T → Op Q} (h : IsBlk X Y)
    {ι : Bits Lab → Bits PL} (hι : Function.Injective ι) (τ : Bits Lab → Bits T) :
    (X * bemb (labStI ι τ) : Matrix (Bits ((PL ⊕ Q) ⊕ T)) (Bits (Lab ⊕ Q)) ℂ) =
      bemb (labStI ι τ) * selOpG (fun ℓ => Y (τ ℓ)) := by
  ext z s
  rw [mul_bemb_apply, bemb_mul_apply, h]
  have hr : labStI ι τ s ∘ Sum.inr = τ (s ∘ Sum.inl) := rfl
  have hl : labStI ι τ s ∘ Sum.inl ∘ Sum.inl = ι (s ∘ Sum.inl) := rfl
  have hq : labStI ι τ s ∘ Sum.inl ∘ Sum.inr = s ∘ Sum.inr := rfl
  rw [hr, hl, hq]
  by_cases hz : ∃ ℓ, z ∘ Sum.inl ∘ Sum.inl = ι ℓ ∧ z ∘ Sum.inr = τ ℓ
  · obtain ⟨ℓ, h1, h2⟩ := hz
    have hzs : z = labStI ι τ (Sum.elim ℓ (z ∘ Sum.inl ∘ Sum.inr)) := by
      funext v
      rcases v with (v | v) | v
      · exact congrFun h1 v
      · rfl
      · exact congrFun h2 v
    rw [Finset.sum_eq_single (Sum.elim ℓ (z ∘ Sum.inl ∘ Sum.inr))]
    · rw [if_pos hzs]
      simp only [selOpG, Matrix.of_apply]
      have e1 : (Sum.elim ℓ (z ∘ Sum.inl ∘ Sum.inr) : Bits (Lab ⊕ Q)) ∘ Sum.inl = ℓ := rfl
      have e2 : (Sum.elim ℓ (z ∘ Sum.inl ∘ Sum.inr) : Bits (Lab ⊕ Q)) ∘ Sum.inr =
          z ∘ Sum.inl ∘ Sum.inr := rfl
      rw [e1, e2]
      by_cases hls : ℓ = s ∘ Sum.inl
      · rw [if_pos hls, if_pos ⟨by rw [h2, hls], by rw [h1, hls]⟩, hls]
      · rw [if_neg hls, if_neg]
        rintro ⟨-, h3⟩
        exact hls (hι (h1.symm.trans h3))
    · intro s' _ hs'
      rw [if_neg]
      intro h'
      apply hs'
      funext v
      rcases v with v | v
      · exact congrFun (hι (h1.symm.trans (congrArg (fun y => y ∘ Sum.inl ∘ Sum.inl) h'))).symm v
      · exact (congrFun (congrArg (fun y => y ∘ Sum.inl ∘ Sum.inr) h') v).symm
    · simp
  · rw [if_neg]
    · symm
      apply Finset.sum_eq_zero
      intro s' _
      rw [if_neg]
      intro h'
      apply hz
      exact ⟨s' ∘ Sum.inl, congrArg (fun y => y ∘ Sum.inl ∘ Sum.inl) h',
        congrArg (fun y => y ∘ Sum.inr) h'⟩
    · rintro ⟨h1, h2⟩
      exact hz ⟨s ∘ Sum.inl, h2, h1⟩

end BlkI

/-- The smallest power of two above `x ≥ 1` is below `2x`. -/
lemma pow_clog_lt_two_mul {x : ℕ} (hx : 1 ≤ x) : 2 ^ Nat.clog 2 x < 2 * x := by
  rcases Nat.lt_or_ge 1 x with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h
    have h2 := Nat.clog_pos (by norm_num : 1 < 2) h
    have h3 : 2 ^ Nat.clog 2 x = 2 * 2 ^ (Nat.clog 2 x).pred := by
      rw [← pow_succ']
      congr 1
      exact (Nat.succ_pred_eq_of_pos h2).symm
    omega
  · have : x = 1 := by omega
    subst this
    simp [Nat.clog_one_right]

/-! ### Address splits -/

/-- An address split from a cardinality decomposition `ah + al = |Ad|`. -/
noncomputable def eAdOf (Ad : Type) [Fintype Ad] (ah al : ℕ) (h : ah + al = Fintype.card Ad) :
    Ad ≃ Fin ah ⊕ Fin al :=
  (Fintype.equivFin Ad).trans ((finCongr h.symm).trans finSumFinEquiv.symm)

/-- A balanced split of `n` address bits (natural-number casts; see `exists_splitI`). -/
theorem exists_splitI_nat (n K : ℕ) :
    ∃ ah al : ℕ, ah + al = n ∧ ((2 ^ ah : ℕ) : ℝ) ≤ 2 * Real.sqrt (2 ^ n * K) + 2 ∧
      ((2 ^ al * K : ℕ) : ℝ) ≤ 2 * Real.sqrt (2 ^ n * K) + 2 * K ∧
      ((wd ah al K : ℕ) : ℝ) ≤ 2 * Real.sqrt (2 ^ n * K) + 2 * K + 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt (2 ^ n * K) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Nat.clog 2 (s + 1) := ⟨_, rfl⟩
  have hsq1 : Real.sqrt ((2 ^ n * K : ℕ) : ℝ) < (s : ℝ) + 1 := by
    rw [hs]; exact Real.real_sqrt_lt_nat_sqrt_succ
  have hsq2 : (s : ℝ) ≤ Real.sqrt ((2 ^ n * K : ℕ) : ℝ) := by
    rw [hs]; exact Real.nat_sqrt_le_real_sqrt
  have hcast : ((2 ^ n * K : ℕ) : ℝ) = (2 : ℝ) ^ n * K := by push_cast; ring
  rw [hcast] at hsq1 hsq2
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt ((2 : ℝ) ^ n * K) := ⟨_, rfl⟩
  rw [← hr] at hsq1 hsq2
  rw [← hr]
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hrsq : r * r = (2 : ℝ) ^ n * K := by rw [hr]; exact Real.mul_self_sqrt (by positivity)
  have hK : (0 : ℝ) ≤ K := by positivity
  have hwd : ∀ ah al : ℕ,
      ((wd ah al K : ℕ) : ℝ) = max ((2 ^ ah : ℕ) : ℝ) ((2 ^ al * K : ℕ) : ℝ) := by
    intro ah al; simp only [wd, Nat.cast_max]
  by_cases hcn : c ≤ n
  · -- `ah = c`, `al = n - c`
    refine ⟨c, n - c, by omega, ?_, ?_, ?_⟩
    · have h1 : 2 ^ c < 2 * (s + 1) := by rw [hc]; exact pow_clog_lt_two_mul (by omega)
      have h2 : ((2 ^ c : ℕ) : ℝ) ≤ 2 * ((s : ℝ) + 1) := by exact_mod_cast h1.le
      linarith
    · have hA1 : s + 1 ≤ 2 ^ c := by rw [hc]; exact Nat.le_pow_clog (by norm_num) _
      have hA : r ≤ ((2 ^ c : ℕ) : ℝ) := by
        have : ((s : ℝ) + 1) ≤ ((2 ^ c : ℕ) : ℝ) := by exact_mod_cast hA1
        linarith
      have hprod : ((2 ^ (n - c) : ℕ) : ℝ) * ((2 ^ c : ℕ) : ℝ) = (2 : ℝ) ^ n := by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hcn]; push_cast; ring
      have hApos : (0 : ℝ) < ((2 ^ c : ℕ) : ℝ) := by positivity
      have key : ((2 ^ (n - c) : ℕ) : ℝ) * K * ((2 ^ c : ℕ) : ℝ) ≤ r * ((2 ^ c : ℕ) : ℝ) := by
        have e1 : ((2 ^ (n - c) : ℕ) : ℝ) * K * ((2 ^ c : ℕ) : ℝ) = (2 : ℝ) ^ n * K := by
          rw [mul_assoc, mul_comm (K : ℝ), ← mul_assoc, hprod]
        rw [e1, ← hrsq]
        exact mul_le_mul_of_nonneg_left hA hr0
      have key' : ((2 ^ (n - c) : ℕ) : ℝ) * K ≤ r := le_of_mul_le_mul_right key hApos
      have e2 : ((2 ^ (n - c) * K : ℕ) : ℝ) = ((2 ^ (n - c) : ℕ) : ℝ) * K := by push_cast; ring
      rw [e2]
      linarith
    · rw [hwd]; refine max_le ?_ ?_
      all_goals (
        have h1 : 2 ^ c < 2 * (s + 1) := by rw [hc]; exact pow_clog_lt_two_mul (by omega)
        have h2 : ((2 ^ c : ℕ) : ℝ) ≤ 2 * ((s : ℝ) + 1) := by exact_mod_cast h1.le
        have hA1 : s + 1 ≤ 2 ^ c := by rw [hc]; exact Nat.le_pow_clog (by norm_num) _
        have hA : r ≤ ((2 ^ c : ℕ) : ℝ) := by
          have : ((s : ℝ) + 1) ≤ ((2 ^ c : ℕ) : ℝ) := by exact_mod_cast hA1
          linarith
        have hprod : ((2 ^ (n - c) : ℕ) : ℝ) * ((2 ^ c : ℕ) : ℝ) = (2 : ℝ) ^ n := by
          rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hcn]; push_cast; ring
        have hApos : (0 : ℝ) < ((2 ^ c : ℕ) : ℝ) := by positivity
        have key : ((2 ^ (n - c) : ℕ) : ℝ) * K * ((2 ^ c : ℕ) : ℝ) ≤ r * ((2 ^ c : ℕ) : ℝ) := by
          have e1 : ((2 ^ (n - c) : ℕ) : ℝ) * K * ((2 ^ c : ℕ) : ℝ) = (2 : ℝ) ^ n * K := by
            rw [mul_assoc, mul_comm (K : ℝ), ← mul_assoc, hprod]
          rw [e1, ← hrsq]
          exact mul_le_mul_of_nonneg_left hA hr0
        have key' : ((2 ^ (n - c) : ℕ) : ℝ) * K ≤ r := le_of_mul_le_mul_right key hApos
        have e2 : ((2 ^ (n - c) * K : ℕ) : ℝ) = ((2 ^ (n - c) : ℕ) : ℝ) * K := by push_cast; ring
        try rw [e2]
        linarith)
  · -- `ah = n`, `al = 0`: then `2^n ≤ s`
    refine ⟨n, 0, by omega, ?_, ?_, ?_⟩
    · have h1 : 2 ^ n < s + 1 := by
        by_contra hge
        apply hcn
        rw [hc]
        exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
      have h2 : ((2 ^ n : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 2 ^ n ≤ s)
      linarith
    · simp only [pow_zero, one_mul]
      linarith
    · rw [hwd]; refine max_le ?_ ?_
      all_goals (
        have h1 : 2 ^ n < s + 1 := by
          by_contra hge
          apply hcn
          rw [hc]
          exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
        have h2 : ((2 ^ n : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 2 ^ n ≤ s)
        try simp only [pow_zero, one_mul]
        linarith)

/-- **A balanced split of `n` address bits**: `ah + al = n` with `2^ah` and `2^al K` both at most
`2 √(2^n K) + O(K)`, hence module width `wd ah al K ≤ 2 √(2^n K) + 2K + 2`. -/
theorem exists_splitI (n K : ℕ) :
    ∃ ah al : ℕ, ah + al = n ∧ (2 : ℝ) ^ ah ≤ 2 * Real.sqrt (2 ^ n * K) + 2 ∧
      (2 : ℝ) ^ al * K ≤ 2 * Real.sqrt (2 ^ n * K) + 2 * K ∧
      ((wd ah al K : ℕ) : ℝ) ≤ 2 * Real.sqrt (2 ^ n * K) + 2 * K + 2 := by
  obtain ⟨ah, al, h, h1, h2, h3⟩ := exists_splitI_nat n K
  refine ⟨ah, al, h, ?_, ?_, h3⟩
  · exact_mod_cast h1
  · exact_mod_cast h2

/-- **A balanced address split of a register `Ad`** (`n = |Ad|`), with its equivalence
`Ad ≃ Fin ah ⊕ Fin al` (`Fintype.equivFin` and `finSumFinEquiv`). -/
theorem exists_eAd (Ad : Type) [Fintype Ad] (K : ℕ) :
    ∃ (ah al : ℕ) (_ : Ad ≃ Fin ah ⊕ Fin al),
      (2 : ℝ) ^ ah ≤ 2 * Real.sqrt (2 ^ Fintype.card Ad * K) + 2 ∧
      (2 : ℝ) ^ al * K ≤ 2 * Real.sqrt (2 ^ Fintype.card Ad * K) + 2 * K ∧
      ((wd ah al K : ℕ) : ℝ) ≤ 2 * Real.sqrt (2 ^ Fintype.card Ad * K) + 2 * K + 2 := by
  obtain ⟨ah, al, h, h1, h2, h3⟩ := exists_splitI (Fintype.card Ad) K
  exact ⟨ah, al, eAdOf Ad ah al h, h1, h2, h3⟩

/-- **A balanced split of `n` address bits when `1 ≤ K ≤ 2^n`** (the choice of
`exists_splitI_nat`): `2^ah ≤ 2 √(2^n K)` and `2^al K ≤ √(2^n K)`, i.e. `μ = 2^al` lies between
`√(2^n / K) / 2` and `√(2^n / K)`, hence module width `wd ah al K ≤ 2 √(2^n K)`. -/
theorem exists_splitI_nat_le (n K : ℕ) (hK1 : 1 ≤ K) (hKn : K ≤ 2 ^ n) :
    ∃ ah al : ℕ, ah + al = n ∧ ((2 ^ ah : ℕ) : ℝ) ≤ 2 * Real.sqrt (2 ^ n * K) ∧
      ((2 ^ al * K : ℕ) : ℝ) ≤ Real.sqrt (2 ^ n * K) ∧
      ((wd ah al K : ℕ) : ℝ) ≤ 2 * Real.sqrt (2 ^ n * K) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt (2 ^ n * K) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Nat.clog 2 (s + 1) := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by
    have hpos : 0 < 2 ^ n * K := Nat.mul_pos (by positivity) (by omega)
    rw [hs]; exact Nat.sqrt_pos.2 hpos
  have hsq1 : Real.sqrt ((2 ^ n * K : ℕ) : ℝ) < (s : ℝ) + 1 := by
    rw [hs]; exact Real.real_sqrt_lt_nat_sqrt_succ
  have hsq2 : (s : ℝ) ≤ Real.sqrt ((2 ^ n * K : ℕ) : ℝ) := by
    rw [hs]; exact Real.nat_sqrt_le_real_sqrt
  have hcast : ((2 ^ n * K : ℕ) : ℝ) = (2 : ℝ) ^ n * K := by push_cast; ring
  rw [hcast] at hsq1 hsq2
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt ((2 : ℝ) ^ n * K) := ⟨_, rfl⟩
  rw [← hr] at hsq1 hsq2
  rw [← hr]
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hrsq : r * r = (2 : ℝ) ^ n * K := by rw [hr]; exact Real.mul_self_sqrt (by positivity)
  have hwd : ∀ ah al : ℕ,
      ((wd ah al K : ℕ) : ℝ) = max ((2 ^ ah : ℕ) : ℝ) ((2 ^ al * K : ℕ) : ℝ) := by
    intro ah al; simp only [wd, Nat.cast_max]
  by_cases hcn : c ≤ n
  · -- `ah = c`, `al = n - c`; `c ≥ 1` as `s ≥ 1`, so `2^c ≤ 2s`
    have hc1 : 1 ≤ c := by rw [hc]; exact Nat.clog_pos (by norm_num) (by omega)
    have h1 : 2 ^ c < 2 * (s + 1) := by rw [hc]; exact pow_clog_lt_two_mul (by omega)
    have h3 : 2 ^ c = 2 * 2 ^ (c - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hA2 : ((2 ^ c : ℕ) : ℝ) ≤ 2 * r := by
      have h4 : 2 ^ c ≤ 2 * s := by omega
      have h5 : ((2 ^ c : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast h4
      linarith
    have hA1 : s + 1 ≤ 2 ^ c := by rw [hc]; exact Nat.le_pow_clog (by norm_num) _
    have hA : r ≤ ((2 ^ c : ℕ) : ℝ) := by
      have : ((s : ℝ) + 1) ≤ ((2 ^ c : ℕ) : ℝ) := by exact_mod_cast hA1
      linarith
    have hprod : ((2 ^ (n - c) : ℕ) : ℝ) * ((2 ^ c : ℕ) : ℝ) = (2 : ℝ) ^ n := by
      rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hcn]; push_cast; ring
    have hApos : (0 : ℝ) < ((2 ^ c : ℕ) : ℝ) := by positivity
    have key : ((2 ^ (n - c) : ℕ) : ℝ) * K * ((2 ^ c : ℕ) : ℝ) ≤ r * ((2 ^ c : ℕ) : ℝ) := by
      have e1 : ((2 ^ (n - c) : ℕ) : ℝ) * K * ((2 ^ c : ℕ) : ℝ) = (2 : ℝ) ^ n * K := by
        rw [mul_assoc, mul_comm (K : ℝ), ← mul_assoc, hprod]
      rw [e1, ← hrsq]
      exact mul_le_mul_of_nonneg_left hA hr0
    have key' : ((2 ^ (n - c) : ℕ) : ℝ) * K ≤ r := le_of_mul_le_mul_right key hApos
    have e2 : ((2 ^ (n - c) * K : ℕ) : ℝ) = ((2 ^ (n - c) : ℕ) : ℝ) * K := by push_cast; ring
    have hB : ((2 ^ (n - c) * K : ℕ) : ℝ) ≤ r := by rw [e2]; exact key'
    refine ⟨c, n - c, by omega, hA2, hB, ?_⟩
    rw [hwd]
    exact max_le hA2 (by linarith)
  · -- `ah = n`, `al = 0`: then `K ≤ 2^n ≤ s`
    have h1 : 2 ^ n < s + 1 := by
      by_contra hge
      apply hcn
      rw [hc]
      exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
    have h2 : ((2 ^ n : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 2 ^ n ≤ s)
    have h6 : ((2 ^ 0 * K : ℕ) : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast (by simp only [pow_zero, one_mul]; omega : 2 ^ 0 * K ≤ s)
    refine ⟨n, 0, by omega, by linarith, by linarith, ?_⟩
    rw [hwd]
    exact max_le (by linarith) (by linarith)

/-- **Eq. (186), the case `1 ≤ K ≤ M`** (`M = 2^|Ad|`): an address split of `Ad` with
`M/μ ≤ 2 √(MK)` and `μK ≤ √(MK)` (`μ = 2^al` within a factor of two of `√(M/K)`), hence module
width `wd ah al K ≤ 2 √(MK)`. Both premises are needed: at `K = 0`, `2^ah ≥ 1 > 0`, and for
`K > M`, `2^al K ≥ K > √(MK)`. -/
theorem exists_eAd_le (Ad : Type) [Fintype Ad] (K : ℕ) (hK1 : 1 ≤ K)
    (hKM : K ≤ 2 ^ Fintype.card Ad) :
    ∃ (ah al : ℕ) (_ : Ad ≃ Fin ah ⊕ Fin al),
      (2 : ℝ) ^ ah ≤ 2 * Real.sqrt (2 ^ Fintype.card Ad * K) ∧
      (2 : ℝ) ^ al * K ≤ Real.sqrt (2 ^ Fintype.card Ad * K) ∧
      ((wd ah al K : ℕ) : ℝ) ≤ 2 * Real.sqrt (2 ^ Fintype.card Ad * K) := by
  obtain ⟨ah, al, h, h1, h2, h3⟩ := exists_splitI_nat_le (Fintype.card Ad) K hK1 hKM
  refine ⟨ah, al, eAdOf Ad ah al h, ?_, ?_, h3⟩
  · exact_mod_cast h1
  · exact_mod_cast h2

end LeafCall

end Graded
