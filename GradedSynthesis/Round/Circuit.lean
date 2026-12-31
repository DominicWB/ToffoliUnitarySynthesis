import GradedSynthesis.Prog.Node4
import GradedSynthesis.Prog.Leaf
import GradedSynthesis.Round.Tree

/-!
# The recursive program of a fixed tree and one leaf draw (Sections 4 and 5)

For a fixed tree of bases (`Round.Bases`) and one draw of the leaf roundings (`Round.Om`), on a
qubit layout (data wires `DW`: leaf wires and, above every level, `hc` group bits and `jc`
intra-group bits; work wires `WW4`):

* `progU4 k B A ω`: the full-space operator of the program compiled for the prescribed
  target `A` at height `k`: at a leaf, the exact leaf circuit of the rounded matrix (`leafU`); at
  a node, the four-scale node program (`nodeG4`) whose children are the programs of the
  ordered cells, compiled for their prescribed targets `T_c = α⁻¹ (V A W†)_c`, with the node's
  bases as its basis words.
* `progU4_mem_unitaryGroup`: it is unitary for unitary bases, **whatever the draw**.
* `progU4_block`: under the hypotheses of `progU4_block`, including `k ≤ K`, `Uni` and `g = 2^{-m}`, the transported block equals
  `Round.blk` of Eq. (104) — `V† 𝒢(2Â) W` with `Â = α [C_c]` and `C_c` the actual blocks of the
  cells — for every draw whose leaves fit their address intervals (`MassOK4`), with
  `α = 2^{-(jc + 2)} = s/(4D)` and the colouring of the group bits.
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace Round

open Prog Logical Sec5

/-! ### Work wires -/

section Wires

variable (m : ℕ) (hc jc : ℕ → ℕ)

/-- The work wires at height `k`: the leaf address and flag; above every level the selector, the
separate flag, the timestamp, the piece signal (branches, flag, second register, child work)
and the grade. -/
abbrev WW4 : ℕ → Type
  | 0 => LW m
  | k + 1 => Fin 4 ⊕ (Unit ⊕ (Fin (hc k + 1) ⊕ (WN (hc k) (jc k) (WW4 k) ⊕ Unit)))

/-- `Fintype` instance for the work wires. -/
@[reducible] def WW4.instFintype : (k : ℕ) → Fintype (WW4 m hc jc k)
  | 0 => inferInstanceAs (Fintype (LW m))
  | k + 1 =>
    letI := WW4.instFintype k
    inferInstanceAs
      (Fintype (Fin 4 ⊕ (Unit ⊕ (Fin (hc k + 1) ⊕ (WN (hc k) (jc k) (WW4 m hc jc k) ⊕ Unit)))))

/-- `DecidableEq` instance for the work wires. -/
@[reducible] def WW4.instDecEq : (k : ℕ) → DecidableEq (WW4 m hc jc k)
  | 0 => inferInstanceAs (DecidableEq (LW m))
  | k + 1 =>
    letI := WW4.instDecEq k
    inferInstanceAs
      (DecidableEq (Fin 4 ⊕ (Unit ⊕ (Fin (hc k + 1) ⊕ (WN (hc k) (jc k) (WW4 m hc jc k) ⊕ Unit)))))

/-- The explicit ranking of the work wires, by recursion on the height. -/
instance WW4.instRk : (k : ℕ) → Rk (WW4 m hc jc k)
  | 0 => inferInstanceAs (Rk (LW m))
  | k + 1 =>
    letI := WW4.instRk k
    inferInstanceAs
      (Rk (Fin 4 ⊕ (Unit ⊕ (Fin (hc k + 1) ⊕ (WN (hc k) (jc k) (WW4 m hc jc k) ⊕ Unit)))))

/-- The explicit enumeration of the work wires, by recursion on the height. -/
instance WW4.instEnum : (k : ℕ) → Enum (WW4 m hc jc k)
  | 0 => inferInstanceAs (Enum (LW m))
  | k + 1 =>
    letI := WW4.instEnum k
    inferInstanceAs
      (Enum (Fin 4 ⊕ (Unit ⊕ (Fin (hc k + 1) ⊕ (WN (hc k) (jc k) (WW4 m hc jc k) ⊕ Unit)))))

instance (k : ℕ) : Fintype (WW4 m hc jc k) := WW4.instFintype m hc jc k
instance (k : ℕ) : DecidableEq (WW4 m hc jc k) := WW4.instDecEq m hc jc k

variable {m hc jc} {bexp : ℕ}

/-- The node wires as program work ⊕ data. -/
def eN4 (k : ℕ) : NW4 (hc k) (jc k) (WW4 m hc jc k) (DW bexp hc jc k) ≃
    WW4 m hc jc (k + 1) ⊕ DW bexp hc jc (k + 1) where
  toFun := Sum.elim (fun s => .inl (.inl s)) (Sum.elim (fun u => .inl (.inr (.inl u)))
    (Sum.elim (fun τ => .inl (.inr (.inr (.inl τ))))
      (Sum.elim (fun w => .inl (.inr (.inr (.inr (.inl w)))))
        (Sum.elim (fun _ => .inl (.inr (.inr (.inr (.inr ()))))) Sum.inr))))
  invFun := Sum.elim (Sum.elim Sum.inl (Sum.elim (fun u => .inr (.inl u))
      (Sum.elim (fun τ => .inr (.inr (.inl τ)))
        (Sum.elim (fun w => .inr (.inr (.inr (.inl w))))
          (fun _ => .inr (.inr (.inr (.inr (.inl ())))))))))
    (fun v => .inr (.inr (.inr (.inr (.inr v)))))
  left_inv := by intro x; rcases x with s | (u | (τ | (w | (g | v)))) <;> rfl
  right_inv := by intro x; rcases x with (s | (u | (τ | (w | g)))) | v <;> rfl

lemma eN4_J4 (k : ℕ) :
    bemb (zeroExt (eN4 (bexp := bexp) (m := m) (hc := hc) (jc := jc) k)) * J4 =
      Jw (WW4 m hc jc (k + 1)) (DW bexp hc jc (k + 1)) := by
  unfold J4 fEmb Jn Jw
  rw [bemb_mul_bemb, bemb_mul_bemb, bemb_mul_bemb]
  congr 1
  funext x
  simp only [Function.comp_apply]
  rw [zeroExt_equiv]
  funext v
  rcases v with (s | (u | (τ | (w | g)))) | y
  · show zeroExt Sum.inr _ (Sum.inl s) = false
    exact zeroExt_apply_of_not_mem _ _ (by rintro ⟨a, ha⟩; cases ha)
  · show zeroExt Sum.inr _ (Sum.inr (Sum.inl u)) = false
    rw [zeroExt_apply_image Sum.inr_injective]
    exact zeroExt_apply_of_not_mem _ _ (by rintro ⟨a, ha⟩; cases ha)
  · show zeroExt Sum.inr _ (Sum.inr (Sum.inr (Sum.inl τ))) = false
    rw [zeroExt_apply_image Sum.inr_injective, zeroExt_apply_image Sum.inr_injective,
      zeroExt_dN]
    rfl
  · show zeroExt Sum.inr _ (Sum.inr (Sum.inr (Sum.inr (Sum.inl w)))) = false
    rw [zeroExt_apply_image Sum.inr_injective, zeroExt_apply_image Sum.inr_injective,
      zeroExt_dN]
    rfl
  · show zeroExt Sum.inr _ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl g))))) = false
    rw [zeroExt_apply_image Sum.inr_injective, zeroExt_apply_image Sum.inr_injective,
      zeroExt_dN]
    rfl
  · show zeroExt Sum.inr _ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y))))) = x y
    rw [zeroExt_apply_image Sum.inr_injective, zeroExt_apply_image Sum.inr_injective,
      zeroExt_dN]
    rfl

end Wires

/-! ### The program -/

section Prog

variable {bexp m : ℕ} {hc jc : ℕ → ℕ} {sh : Shape}
variable (enc0 : Bits (Fin bexp) ≃ Fin sh.b) (encB : ∀ k, Bits (FW (hc k) (jc k)) ≃ Fin (sh.R k))

/-- The integer coefficients of the rounded leaf matrix on the grid `g`, on qubits. -/
noncomputable def nqG (g : ℝ) (A : Mat sh 0) (ω : LQ sh → Bool) (q : LQb bexp) : ℤ :=
  ⌊coord A (enc0 q.1, enc0 q.2.1, q.2.2) / g⌋ + if ω (enc0 q.1, enc0 q.2.1, q.2.2) then 1 else 0

/-- **The program operator** of the tree `B` and the leaf draw `ω` for the prescribed target
`A` at height `k`. -/
noncomputable def progU4 (g : ℝ) (al : ℕ → ℝ) :
    (k : ℕ) → Bases sh hc k → Mat sh k → Om sh k → Op (WW4 m hc jc k ⊕ DW bexp hc jc k)
  | 0, _, A, ω => leafU (nqG enc0 g A ω)
  | k + 1, B, A, ω =>
    liftOp (eN4 k) (nodeG4
      (fun p r => progU4 g al k (B.2 (encB k p, encB k r)) (tgt al B.1 A (encB k p, encB k r))
        (ω (encB k p, encB k r)))
      ((toIx enc0 encB (k + 1)).symm B.1.V) ((toIx enc0 encB (k + 1)).symm B.1.W))

/-- Every leaf of the draw fits its address interval. -/
def MassOK4 (g : ℝ) (al : ℕ → ℝ) : (k : ℕ) → Bases sh hc k → Mat sh k → Om sh k → Prop
  | 0, _, A, ω => tot (nqG (bexp := bexp) enc0 g A ω) ≤ 2 ^ m
  | k + 1, B, A, ω => ∀ c, MassOK4 g al k (B.2 c) (tgt al B.1 A c) (ω c)

/-- The colouring of every node reads the group bits of the block index. -/
def ColOK (grp : ∀ k, Fin (sh.R k) → Sec2.Col (hc k)) : (k : ℕ) → Bases sh hc k → Prop
  | 0, _ => True
  | k + 1, B => B.1.γ = Sec2.nodeCol (grp k) ∧ ∀ c, ColOK grp k (B.2 c)

lemma toIx_symm_unitary (k : ℕ) {M : Mat sh k} (hM : M ∈ Matrix.unitaryGroup (Ix sh k) ℂ) :
    (toIx enc0 encB k).symm M ∈ Matrix.unitaryGroup (Bits (DW bexp hc jc k)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  have h1 : ((toIx enc0 encB k).symm M)ᴴ = (toIx enc0 encB k).symm Mᴴ := by
    apply (toIx enc0 encB k).injective
    rw [toIx_conjTranspose, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  have hM' : M * Mᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).1 hM
    rwa [star_eq_conjTranspose] at this
  rw [h1, ← map_mul, hM', map_one]

/-- **Every program unitary is unitary**, for unitary bases and every draw. -/
theorem progU4_mem_unitaryGroup (g : ℝ) (al : ℕ → ℝ) :
    ∀ (k : ℕ) (B : Bases sh hc k) (A : Mat sh k) (ω : Om sh k), Uni k B →
      progU4 (m := m) (jc := jc) enc0 encB g al k B A ω ∈ Matrix.unitaryGroup _ ℂ
  | 0, _, A, ω, _ => leafU_mem_unitaryGroup _
  | k + 1, B, A, ω, hU => by
    unfold progU4
    apply liftOp_mem_unitaryGroup (eN4 k).injective
    exact nodeG4_mem_unitaryGroup
      (fun p r => progU4_mem_unitaryGroup g al k _ _ _ (hU.2.2 _))
      (toIx_symm_unitary enc0 encB (k + 1) hU.1) (toIx_symm_unitary enc0 encB (k + 1) hU.2.1)

/-- For `g = 2^{-m}` the leaf block transports to the rounded matrix. -/
lemma toIx_roundMat_G {g : ℝ} (hg : g = (1 / 2 : ℝ) ^ m) (A : Mat sh 0) (ω : LQ sh → Bool) :
    toIx enc0 encB 0 (roundMat (nqG enc0 g A ω) m) = rnd g A ω := by
  ext a a'
  rw [toIx_apply]
  simp only [roundMat, Matrix.of_apply, rnd, nqG, encI, Equiv.apply_symm_apply, coord]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, rv]
    rw [hg]
    have h2 : ((1 / 2 : ℂ) ^ m) = (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.ofReal_re, Complex.ofReal_im]
    simp only [Bool.false_eq_true, if_false]
    push_cast
    split_ifs <;> ring
  · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, rv]
    rw [hg]
    have h2 : ((1 / 2 : ℂ) ^ m) = (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.ofReal_re, Complex.ofReal_im]
    simp only [if_true]
    push_cast
    split_ifs <;> ring

/-- Under the hypotheses of `progU4_block`, including `k ≤ K`, `Uni`, `ColOK`, the group-bit
encoding, `g = 2^{-m}` and `α_i = 2^{-(jc i + 2)}` for `i < K`, the transported clean block
equals `Round.blk g al k B A ω` on every draw satisfying `MassOK4`. -/
theorem progU4_block (K : ℕ) (grp : ∀ k, Fin (sh.R k) → Sec2.Col (hc k))
    (hgrp : ∀ k < K, ∀ p, grp k (encB k p) = grpB p)
    {g : ℝ} (hg : g = (1 / 2 : ℝ) ^ m) {al : ℕ → ℝ}
    (hal : ∀ k < K, al k = (1 / 2 : ℝ) ^ (jc k + 2)) :
    ∀ (k : ℕ), k ≤ K → ∀ (B : Bases sh hc k) (A : Mat sh k) (ω : Om sh k),
      Uni k B → ColOK grp k B → MassOK4 (m := m) enc0 g al k B A ω →
      toIx enc0 encB k ((Jw (WW4 m hc jc k) (DW bexp hc jc k))ᴴ *
        progU4 enc0 encB g al k B A ω * Jw (WW4 m hc jc k) (DW bexp hc jc k)) = blk g al k B A ω
  | 0, _, B, A, ω, _, _, hM => by
    show toIx enc0 encB 0 ((Jw (LW m) (Fin bexp))ᴴ * leafU (nqG enc0 g A ω) *
      Jw (LW m) (Fin bexp)) = rnd g A ω
    rw [leafU_block _ hM, toIx_roundMat_G enc0 encB hg]
  | k + 1, hk, B, A, ω, hU, hcol, hM => by
    have hk' : k < K := by omega
    have hUc : ∀ p r, (fun p r => progU4 (m := m) enc0 encB g al k (B.2 (encB k p, encB k r))
        (tgt al B.1 A (encB k p, encB k r)) (ω (encB k p, encB k r))) p r ∈
        Matrix.unitaryGroup _ ℂ :=
      fun p r => progU4_mem_unitaryGroup enc0 encB g al k _ _ _ (hU.2.2 _)
    have hC : ∀ p r, toIx enc0 encB k (Cb (fun p r => progU4 (m := m) enc0 encB g al k
        (B.2 (encB k p, encB k r)) (tgt al B.1 A (encB k p, encB k r))
        (ω (encB k p, encB k r))) p r) =
        (fun c => blk g al k (B.2 c) (tgt al B.1 A c) (ω c)) (encB k p, encB k r) := by
      intro p r
      exact progU4_block K grp hgrp hg hal k (by omega) _ _ _ (hU.2.2 _) (hcol.2 _) (hM _)
    show toIx enc0 encB (k + 1) ((Jw (WW4 m hc jc (k + 1)) (DW bexp hc jc (k + 1)))ᴴ *
      liftOp (eN4 k) (nodeG4 _ _ _) * Jw (WW4 m hc jc (k + 1)) (DW bexp hc jc (k + 1))) =
      blk g al (k + 1) B A ω
    rw [compress_liftOp (eN4 k).injective _ _ _ (eN4_J4 k),
      node_bridgeG enc0 encB k hUc (grp k) (hgrp k hk')
        (fun c => blk g al k (B.2 c) (tgt al B.1 A c) (ω c)) hC]
    show _ = (B.1.V)ᴴ * Sec2.Gmap B.1.γ
      ((2 : ℂ) • ((al k : ℂ) • asm fun c => blk g al k (B.2 c) (tgt al B.1 A c) (ω c))) * B.1.W
    rw [hcol.1, smul_smul, hal k hk']
    congr 3
    push_cast
    ring

end Prog

end Round

end Graded
