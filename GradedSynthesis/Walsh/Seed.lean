import GradedSynthesis.Walsh.Word
import GradedSynthesis.Endpoint.Statements
import GradedSynthesis.Field.Basis
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement

/-!
# The seeded basis words (A4) on bit registers

The words of `Walsh/Word.lean` take their coefficients from a seed register of uniform bits:

* `seedLen N m q = (N + 1) m q` bits; the bit of layer `ℓ`, coefficient `j` and binary coordinate
  `b` is `seedIdx ℓ j b = ℓ m q + j q + b` (`seedIdx_val`). `seedEquiv φ` decodes a seed into the
  coefficient tuples, block by block through the coordinate map `φ` (`seedEquiv_apply`); it is a
  bijection, so the uniform law on the seed bits is the uniform law on the coefficients
  (`EM_bitsLaw`, `EM_unif_equiv`).
* `EM_tensPow_seedWord`: the tensor moment of the seeded word under `bitsLaw`.
* The concrete field is `GF q = GaloisField 2 q` with the binary polynomial basis
  `1, α, …, α^{q-1}` of a power basis (`gfBasis_apply`); `gfPhi` reads `q` bits as coordinates in
  this basis and the output bit `gfBit` is the coordinate of `1 = α^0`, a nonzero linear map
  (`gfBit_basis_zero`).
* `walshWord q hq t`: **the word (A4) at moment order `2t`**, with `8t + 1` sign layers of `2t`
  coefficients and seed length `(8t + 1) 2t q`. It is unitary, real and dyadic
  (`walshWord_mem_unitary`, `walshWord_real`, `walshWord_dyadic`), and
  `𝔼 V^{⊗2t} = (Π H^{⊗2t} Π)^{8t}` under the uniform law on its seed bits (`EM_tensPow_walshWord`).
* `walshUB u β t hq`: the same word on the wires `Fin u ⊕ Fin β` of Lemma 5.2
  (`EM_tensPow_walshUB`), and `seedLen_le`: with `t = 2n` and `q ≤ n` the seed has at most
  `68 n³` bits.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

/-! ### The seed register -/

/-- The number of seed bits for `N + 1` layers of `m` coefficients of `q` bits each. -/
def seedLen (N m q : ℕ) : ℕ := (N + 1) * (m * q)

/-- The layout of the seed register: layer, coefficient, binary coordinate. -/
def seedLayout (N m q : ℕ) : Fin (N + 1) × (Fin m × Fin q) ≃ Fin (seedLen N m q) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- The seed bit of layer `ℓ`, coefficient `j` and binary coordinate `b`. -/
def seedIdx {N m q : ℕ} (ℓ : Fin (N + 1)) (j : Fin m) (b : Fin q) : Fin (seedLen N m q) :=
  seedLayout N m q (ℓ, (j, b))

lemma seedIdx_val {N m q : ℕ} (ℓ : Fin (N + 1)) (j : Fin m) (b : Fin q) :
    (seedIdx ℓ j b : ℕ) = ℓ * (m * q) + j * q + b := by
  show ((finProdFinEquiv (ℓ, finProdFinEquiv (j, b)) : Fin _) : ℕ) = _
  rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  ring

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

/-- **The coefficients encoded by a seed**: coefficient `j` of layer `ℓ` is `φ` of the `q` bits
`seedIdx ℓ j b`. -/
def seedEquiv (φ : Bits (Fin q) ≃ K) (N m : ℕ) :
    Bits (Fin (seedLen N m q)) ≃ (Fin (N + 1) → Fin m → K) :=
  (Equiv.arrowCongr (seedLayout N m q).symm (Equiv.refl Bool)).trans
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ =>
      (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => φ)))

lemma seedEquiv_apply (φ : Bits (Fin q) ≃ K) {N m : ℕ} (ω : Bits (Fin (seedLen N m q)))
    (ℓ : Fin (N + 1)) (j : Fin m) :
    seedEquiv φ N m ω ℓ j = φ (fun b => ω (seedIdx ℓ j b)) := rfl

/-- The uniform law on `r` bits is `bitsLaw r`. -/
lemma EM_bitsLaw (r : ℕ) {m n : Type*} (f : Bits (Fin r) → Matrix m n ℂ) :
    (bitsLaw r).EM f = (unifLaw (Bits (Fin r))).EM f := by
  unfold FinLaw.EM
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [bitsLaw, unifLaw]

/-- The word with the coefficients of a seed. -/
noncomputable def seedWord (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) (N m : ℕ)
    (ω : Bits (Fin (seedLen N m q))) : Op (Fin q) :=
  word φ lam N (seedEquiv φ N m ω)

variable [CharP K 2]

/-- **The tensor moment of the seeded word** under the uniform law on its seed bits. -/
theorem EM_tensPow_seedWord (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {u₀ : K}
    (hu : lam u₀ = 1) (N m : ℕ) :
    (bitsLaw (seedLen N m q)).EM (fun ω => tensPow m (seedWord φ lam N m ω)) =
      (evenProj q m * tensPow m (walshH q) * evenProj q m) ^ N * evenProj q m := by
  rw [EM_bitsLaw]
  exact (EM_unif_equiv (seedEquiv φ N m) (fun a => tensPow m (word φ lam N a))).trans
    (EM_tensPow_word φ lam hu m N)

/-- The same for `N > 0` without the trailing projection. -/
theorem EM_tensPow_seedWord_pos (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {u₀ : K}
    (hu : lam u₀ = 1) {N : ℕ} (hN : 0 < N) (m : ℕ) :
    (bitsLaw (seedLen N m q)).EM (fun ω => tensPow m (seedWord φ lam N m ω)) =
      (evenProj q m * tensPow m (walshH q) * evenProj q m) ^ N := by
  rw [EM_bitsLaw]
  exact (EM_unif_equiv (seedEquiv φ N m) (fun a => tensPow m (word φ lam N a))).trans
    (EM_tensPow_word_pos φ lam hu m hN)

/-- **The seed count**: with `t = 2n` (so `2t = 4n` coefficients and `8t + 1 = 16n + 1` layers)
and `q ≤ n`, at most `68 n³` bits. -/
lemma seedLen_le {n q : ℕ} (hq : q ≤ n) : seedLen (8 * (2 * n)) (2 * (2 * n)) q ≤ 68 * n ^ 3 := by
  unfold seedLen
  have h1 : (8 * (2 * n) + 1) * (2 * (2 * n) * q) ≤ (8 * (2 * n) + 1) * (2 * (2 * n) * n) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq)
  have h2 : n ^ 2 ≤ n ^ 3 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Nat.pow_le_pow_right hn (by norm_num)
  nlinarith [h1, h2]

/-! ### The concrete field and its polynomial basis -/

/-- The field with `2^q` elements. -/
abbrev GF (q : ℕ) : Type := GaloisField 2 q

noncomputable instance (q : ℕ) : Fintype (GF q) := Fintype.ofFinite _

noncomputable instance (q : ℕ) : DecidableEq (GF q) := Classical.decEq _

/-- **The polynomial basis of `GF q`**: the power basis `1, α, …, α^{q-1}` of the generator `α`
whose minimal polynomial is `Field.irrPoly q`, the least irreducible binary polynomial of degree
`q`, found by trial division (`Field.irrC`) (`Field.gfPBirr`). -/
noncomputable def gfPB (q : ℕ) : PowerBasis (ZMod 2) (GF q) := Field.gfPBirr q

/-- The minimal polynomial of the generator is the deterministic polynomial `Field.irrPoly q`. -/
lemma gfPB_minpoly {q : ℕ} (hq : q ≠ 0) : minpoly (ZMod 2) (gfPB q).gen = Field.irrPoly q :=
  Field.minpoly_gfPBirr hq

lemma gfPB_dim {q : ℕ} (hq : q ≠ 0) : (gfPB q).dim = q := by
  rw [← (gfPB q).finrank, GaloisField.finrank 2 hq]

/-- **The binary polynomial basis** `1, α, …, α^{q-1}` of `GF q`. -/
noncomputable def gfBasis (q : ℕ) (hq : q ≠ 0) : Module.Basis (Fin q) (ZMod 2) (GF q) :=
  (gfPB q).basis.reindex (finCongr (gfPB_dim hq))

lemma gfBasis_apply {q : ℕ} (hq : q ≠ 0) (i : Fin q) :
    gfBasis q hq i = (gfPB q).gen ^ (i : ℕ) := by
  simp [gfBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis]

/-- A bit as an element of `𝔽₂`. -/
def boolZ : Bool ≃ ZMod 2 where
  toFun := bv
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> rfl
  right_inv z := by fin_cases z <;> rfl

/-- **The coordinate map**: `q` bits are the coordinates in the polynomial basis. -/
noncomputable def gfPhi (q : ℕ) (hq : q ≠ 0) : Bits (Fin q) ≃ GF q :=
  (Equiv.piCongrRight fun _ => boolZ).trans (gfBasis q hq).equivFun.toEquiv.symm

/-- **The output bit**: the coordinate of `1 = α^0`, an `𝔽₂`-linear map. -/
noncomputable def gfBit (q : ℕ) (hq : q ≠ 0) : GF q →+ ZMod 2 :=
  ((LinearMap.proj (⟨0, Nat.pos_of_ne_zero hq⟩ : Fin q)).comp
    (gfBasis q hq).equivFun.toLinearMap).toAddMonoidHom

/-- The output bit is nonzero: it is `1` on `α^0`. -/
lemma gfBit_basis_zero {q : ℕ} (hq : q ≠ 0) :
    gfBit q hq (gfBasis q hq ⟨0, Nat.pos_of_ne_zero hq⟩) = 1 := by
  simp [gfBit, Module.Basis.equivFun_self]

/-! ### The word (A4) -/

/-- **The basis word (A4) at moment order `2t`** on `q` qubits: `8t + 1` sign layers with `2t`
coefficients each in `GF q`, `8t` Walsh–Hadamard layers, seed of `(8t + 1) 2t q` bits. -/
noncomputable def walshWord (q : ℕ) (hq : q ≠ 0) (t : ℕ)
    (ω : Bits (Fin (seedLen (8 * t) (2 * t) q))) : Op (Fin q) :=
  seedWord (gfPhi q hq) (gfBit q hq) (8 * t) (2 * t) ω

lemma walshWord_mem_unitary {q : ℕ} (hq : q ≠ 0) (t : ℕ) (ω) :
    walshWord q hq t ω ∈ Matrix.unitaryGroup (Bits (Fin q)) ℂ :=
  word_mem_unitary _ _ _ _

lemma walshWord_real {q : ℕ} (hq : q ≠ 0) (t : ℕ) (ω) (x y : Bits (Fin q)) :
    (walshWord q hq t ω x y).im = 0 :=
  word_real _ _ _ _ x y

/-- The entries are integers divided by `2^{4tq}`. -/
lemma walshWord_dyadic {q : ℕ} (hq : q ≠ 0) (t : ℕ) (ω) (x y : Bits (Fin q)) :
    ∃ c : ℤ, walshWord q hq t ω x y = (c : ℂ) / 2 ^ (4 * t * q) := by
  exact word_dyadic (gfPhi q hq) (gfBit q hq) (m := 2 * t) (8 * t) (4 * t) (by ring)
    (seedEquiv (gfPhi q hq) (8 * t) (2 * t) ω) x y

lemma walshWord_isDyadic {q : ℕ} (hq : q ≠ 0) (t : ℕ) (ω) : IsDyadicMat (walshWord q hq t ω) := by
  intro x y
  obtain ⟨c, hc⟩ := walshWord_dyadic hq t ω x y
  exact ⟨c, 0, 4 * t * q, by rw [hc]; simp⟩

/-- **`𝔼 V^{⊗2t} = (Π H^{⊗2t} Π)^{8t}`** for the word (A4) under the uniform law on its seed
bits. -/
theorem EM_tensPow_walshWord {q : ℕ} (hq : q ≠ 0) {t : ℕ} (ht : 0 < t) :
    (bitsLaw (seedLen (8 * t) (2 * t) q)).EM (fun ω => tensPow (2 * t) (walshWord q hq t ω)) =
      (evenProj q (2 * t) * tensPow (2 * t) (walshH q) * evenProj q (2 * t)) ^ (8 * t) :=
  EM_tensPow_seedWord_pos (gfPhi q hq) (gfBit q hq) (gfBit_basis_zero hq) (by omega) (2 * t)

/-! ### On the wires of Lemma 5.2 -/

/-- The wires `Fin u ⊕ Fin β` read as `u + β` bits. -/
def wireBits (u β : ℕ) : Bits (Fin u ⊕ Fin β) ≃ Bits (Fin (u + β)) :=
  Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)

/-- **The word (A4) on the wires `Fin u ⊕ Fin β`**. -/
noncomputable def walshUB (u β : ℕ) (hq : u + β ≠ 0) (t : ℕ)
    (ω : Bits (Fin (seedLen (8 * t) (2 * t) (u + β)))) : Op (Fin u ⊕ Fin β) :=
  Matrix.reindex (wireBits u β).symm (wireBits u β).symm (walshWord (u + β) hq t ω)

lemma walshUB_mem_unitary {u β : ℕ} (hq : u + β ≠ 0) (t : ℕ) (ω) :
    walshUB u β hq t ω ∈ Matrix.unitaryGroup (Bits (Fin u ⊕ Fin β)) ℂ := by
  have h := (Matrix.mem_unitaryGroup_iff).1 (walshWord_mem_unitary hq t ω)
  rw [Matrix.star_eq_conjTranspose] at h
  rw [Matrix.mem_unitaryGroup_iff, walshUB, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_reindex, ← Matrix.coe_reindexRingEquiv ℂ (wireBits u β).symm, ← map_mul,
    h, map_one]

lemma walshUB_real {u β : ℕ} (hq : u + β ≠ 0) (t : ℕ) (ω) (x y : Bits (Fin u ⊕ Fin β)) :
    (walshUB u β hq t ω x y).im = 0 :=
  walshWord_real hq t ω ((wireBits u β) x) ((wireBits u β) y)

lemma walshUB_isDyadic {u β : ℕ} (hq : u + β ≠ 0) (t : ℕ) (ω) :
    IsDyadicMat (walshUB u β hq t ω) := fun _ _ =>
  walshWord_isDyadic hq t ω _ _

/-- **The tensor moment on the wires of Lemma 5.2**: the identity of `EM_tensPow_walshWord`,
relabelled through `wireBits`. -/
theorem EM_tensPow_walshUB {u β : ℕ} (hq : u + β ≠ 0) {t : ℕ} (ht : 0 < t) :
    (bitsLaw (seedLen (8 * t) (2 * t) (u + β))).EM
        (fun ω => tensPow (2 * t) (walshUB u β hq t ω)) =
      Matrix.reindex (Equiv.arrowCongr (Equiv.refl (Fin (2 * t))) (wireBits u β).symm)
        (Equiv.arrowCongr (Equiv.refl (Fin (2 * t))) (wireBits u β).symm)
        ((evenProj (u + β) (2 * t) * tensPow (2 * t) (walshH (u + β)) *
          evenProj (u + β) (2 * t)) ^ (8 * t)) := by
  rw [← EM_tensPow_walshWord hq ht]
  simp only [walshUB, tensPow_reindex]
  ext a b
  simp only [FinLaw.EM, Matrix.sum_apply, Matrix.smul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]

end Walsh

end Graded
