/-
Copyright (c) 2026 GradedSynthesis Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GradedSynthesis.Closures.BitMachine.Language.BitWhile
import GradedSynthesis.Closures.BitMachine.Language.Codecs
import GradedSynthesis.Closures.BitMachine.Language.BitLib
import GradedSynthesis.Closures.BitMachine.Language.DyadicMach
import GradedSynthesis.Closures.BitMachine.Compiler.CanonLayout
import GradedSynthesis.Closures.BitMachine.Compiler.PSDMach
import GradedSynthesis.Closures.BitMachine.Compiler.FieldMach
import GradedSynthesis.Closures.BitMachine.Compiler.RandAndLeaf
import GradedSynthesis.Closures.BitMachine.Compiler.FourScales

/-!
# Proposition 3.1 Single-Program Las Vegas Compiler (`progCompileSingle`)

Assembles the unconditional finite `BitWhile.RandomProg` implementing the first sentence of Proposition 3.1(iii), the
single-program Las Vegas compiler from the certified building blocks in `CanonLayout`,
`FieldMach`, `PSDMach`, `RandAndLeaf`, and `Node4Scale`:

1. **Public schedule and irreducible-polynomial table** (`progSchedule`, `progBuildIrredTable`);
2. **Top-down node balancing via Las Vegas retry** (`progExtractAndCheckChilds`,
   `progFindNodeSeeds`, `progBuildTree`) producing a seed tree satisfying `Round.Fixed` and
   `Round.LeafTau`;
3. **Leaf rounding, bottom-up four-scale evaluation, and root acceptance retry**
   (`progRoundAllLeaves`, `progPackNodeDesc`, `progEvalBottomUp`, `progRoundAndEvalAttempt`);
4. **Top-level register-framed and endpoint theorems** (`progCompileSingleBody`,
   `progCompileSingle`, `progCompileSingle_uniform_spec`, `prop21CompileStatement`).
-/

namespace Graded.CompileV3

open Matrix BitWhile
open scoped BigOperators Matrix.Norms.L2Operator BitWhile

/-! ## Section 1: Pure tree indexing, law-product bridge, and bit-length invariants -/

section PureTreeBridge

/-- Number of tree nodes at depth `d` from the root (`d = 0` is the root at height `kk q + 1`,
`d = kk q + 1` is the leaf level at height `0`). -/
def nodeCnt (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => nodeCnt q d * ((Round.shp q).R (Depth.kk q - d) * (Round.shp q).R (Depth.kk q - d))

lemma nodeCnt_pos (q : ℕ) : ∀ d, 0 < nodeCnt q d
  | 0 => by simp [nodeCnt]
  | d + 1 => by
    unfold nodeCnt
    exact Nat.mul_pos (nodeCnt_pos q d) (Nat.mul_pos ((Round.shp q).hR _) ((Round.shp q).hR _))

/-- Exact conservation of total matrix entries across every level of the recursion tree:
`nodeCnt q d * (2 ^ bB q (kk q + 1 - d)) ^ 2 = (2 ^ q) ^ 2`. -/
lemma nodeCnt_mul_dim_sq {q : ℕ} (hq : 4095 ≤ q) :
    ∀ d ≤ Depth.kk q + 1, nodeCnt q d * (2 ^ Round.bB q (Depth.kk q + 1 - d)) ^ 2 = (2 ^ q) ^ 2
  | 0, _ => by simp [nodeCnt, bB_root q]
  | d + 1, hd => by
    have ih := nodeCnt_mul_dim_sq hq d (by omega)
    set h := Depth.kk q - d
    have hh : h < Depth.kk q + 1 := by omega
    have hsub1 : Depth.kk q + 1 - d = h + 1 := by omega
    have hsub2 : Depth.kk q + 1 - (d + 1) = h := by omega
    rw [hsub1] at ih
    rw [hsub2, nodeCnt]
    have hRdim : (Round.shp q).R h * 2 ^ Round.bB q h = 2 ^ Round.bB q (h + 1) := by
      show 2 ^ Round.uB q h * 2 ^ Round.bB q h = 2 ^ Round.bB q (h + 1)
      rw [← pow_add, bB_succ hq hh]
    calc nodeCnt q d * ((Round.shp q).R h * (Round.shp q).R h) * (2 ^ Round.bB q h) ^ 2
        = nodeCnt q d * ((Round.shp q).R h * 2 ^ Round.bB q h) ^ 2 := by ring
      _ = nodeCnt q d * (2 ^ Round.bB q (h + 1)) ^ 2 := by rw [hRdim]
      _ = (2 ^ q) ^ 2 := ih

lemma nodeCnt_le_sq {q : ℕ} (hq : 4095 ≤ q) {d : ℕ} (hd : d ≤ Depth.kk q + 1) :
    nodeCnt q d ≤ (2 ^ q) ^ 2 := by
  have h1 := nodeCnt_mul_dim_sq hq d hd
  have h2 : 1 ≤ (2 ^ Round.bB q (Depth.kk q + 1 - d)) ^ 2 :=
    Nat.one_le_pow _ _ Nat.one_le_two_pow
  nlinarith

/-- Flat index of child `(i, j)` of parent node `p` at height `h`. -/
def childIdx (q h p i j : ℕ) : ℕ :=
  p * ((Round.shp q).R h * (Round.shp q).R h) + i * (Round.shp q).R h + j

lemma childIdx_lt {q d h : ℕ} (hdh : d + (h + 1) = Depth.kk q + 1)
    (p : Fin (nodeCnt q d)) (i j : Fin ((Round.shp q).R h)) :
    childIdx q h p.val i.val j.val < nodeCnt q (d + 1) := by
  unfold childIdx nodeCnt
  have hhd : Depth.kk q - d = h := by omega
  rw [hhd]
  have hp : p.val + 1 ≤ nodeCnt q d := p.isLt
  have hi : i.val + 1 ≤ (Round.shp q).R h := i.isLt
  have hj : j.val < (Round.shp q).R h := j.isLt
  have h1 : (i.val + 1) * (Round.shp q).R h ≤ (Round.shp q).R h * (Round.shp q).R h :=
    Nat.mul_le_mul_right _ hi
  have h2 : (p.val + 1) * ((Round.shp q).R h * (Round.shp q).R h) ≤
      nodeCnt q d * ((Round.shp q).R h * (Round.shp q).R h) :=
    Nat.mul_le_mul_right _ hp
  nlinarith

/-- Flat-level seed assignment indexed by height `h < kk q + 1` (at depth `d = kk q - h`). -/
abbrev SeedLevels (q : ℕ) :=
  ∀ h : Fin (Depth.kk q + 1), Fin (nodeCnt q (Depth.kk q - h.val)) →
    Round.SeedPair (polyWalshFamC q) h.val

/-- Value encoding of `SeedLevels q` as an array of `kk q + 1` level arrays ordered top-down
(`d = 0` is height `kk q`, `d = kk q` is height `0`), each holding `[s₁, s₂]` seed pairs. -/
noncomputable def valOfSeedLevels {q : ℕ} (seeds : SeedLevels q) : Val :=
  valOfFinVec id fun d : Fin (Depth.kk q + 1) =>
    let h : Fin (Depth.kk q + 1) := ⟨Depth.kk q - d.val, by omega⟩
    have hd_eq : Depth.kk q - h.val = d.val := by dsimp only [h]; omega
    valOfFinVec (fun sd => valOfPair (valOfBits sd.1) (valOfBits sd.2))
      (fun p : Fin (nodeCnt q d.val) => seeds h ⟨p.val, by rw [hd_eq]; exact p.isLt⟩)

/-- Recursive `Round.STree` rooted at `(d, h)` with `d + h = kk q + 1` and flat index `p`. -/
noncomputable def streeAt {q : ℕ} (seeds : SeedLevels q) :
    ∀ (h d : ℕ) (_ : d + h = Depth.kk q + 1) (_ : Fin (nodeCnt q d)),
      Round.STree (polyWalshFamC q) h
  | 0, _, _, _ => ()
  | h + 1, d, hdh, p =>
    have hd_eq : Depth.kk q - h = d := by omega
    let p' : Fin (nodeCnt q (Depth.kk q - h)) := ⟨p.val, by rw [hd_eq]; exact p.isLt⟩
    (seeds ⟨h, by omega⟩ p', fun c =>
      streeAt seeds h (d + 1) (by omega) ⟨childIdx q h p.val c.1.val c.2.val,
        childIdx_lt hdh p c.1 c.2⟩)

/-- Root `Round.STree` associated to `seeds : SeedLevels q`. -/
noncomputable def rootSTree {q : ℕ} (seeds : SeedLevels q) :
    Round.STree (polyWalshFamC q) (Depth.kk q + 1) :=
  streeAt seeds (Depth.kk q + 1) 0 (by omega) ⟨0, nodeCnt_pos q 0⟩

/-- Target matrix at `(d, h)` with `d + h = kk q + 1` and flat index `k < nodeCnt q d`,
defined by forward recursion on `d` with zero type casts at every internal step. -/
noncomputable def nodeTgtAt {q : ℕ} (hq : 4095 ≤ q) (seeds : SeedLevels q)
    (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1)) :
    ∀ (d h : ℕ) (_ : d + h = Depth.kk q + 1) (_ : Fin (nodeCnt q d)),
      Sec5.Mat (Round.shp q) h
  | 0, h, hdh, _ =>
    have hh : Depth.kk q + 1 = h := by omega
    hh ▸ A_ix
  | d + 1, h, hdh, k =>
    let R := (Round.shp q).R h
    have hR : 0 < R := (Round.shp q).hR h
    have hRR : 0 < R * R := Nat.mul_pos hR hR
    have hhd : Depth.kk q - d = h := by omega
    have hk_mul : k.val < (R * R) * nodeCnt q d := by
      have hk := k.isLt; unfold nodeCnt at hk; rw [hhd, mul_comm] at hk; exact hk
    let pVal := k.val / (R * R)
    have hp : pVal < nodeCnt q d := Nat.div_lt_of_lt_mul hk_mul
    let rem := k.val % (R * R)
    have hrem : rem < R * R := Nat.mod_lt _ hRR
    let i : Fin R := ⟨rem / R, Nat.div_lt_of_lt_mul hrem⟩
    let j : Fin R := ⟨rem % R, Nat.mod_lt _ hR⟩
    let p' : Fin (nodeCnt q (Depth.kk q - h)) := ⟨pVal, by rw [show Depth.kk q - h = d by omega]; exact hp⟩
    Round.tgt (Round.alS q) (nodeTC hq (seeds ⟨h, by omega⟩ p'))
      (nodeTgtAt hq seeds A_ix d (h + 1) (by omega) ⟨pVal, hp⟩) (i, j)

/-- Exact step identity for `nodeTgtAt` at `childIdx q h p.val i.val j.val`. -/
lemma nodeTgtAt_child {q : ℕ} (hq : 4095 ≤ q) (seeds : SeedLevels q)
    (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1))
    {d h : ℕ} (hdh : d + (h + 1) = Depth.kk q + 1) (p : Fin (nodeCnt q d))
    (i j : Fin ((Round.shp q).R h)) :
    nodeTgtAt hq seeds A_ix (d + 1) h (by omega)
        ⟨childIdx q h p.val i.val j.val, childIdx_lt hdh p i j⟩ =
      Round.tgt (Round.alS q)
        (nodeTC hq (seeds ⟨h, by omega⟩ ⟨p.val, by rw [show Depth.kk q - h = d by omega]; exact p.isLt⟩))
        (nodeTgtAt hq seeds A_ix d (h + 1) hdh p) (i, j) := by
  have hR : 0 < (Round.shp q).R h := (Round.shp q).hR h
  have hRR : 0 < (Round.shp q).R h * (Round.shp q).R h := Nat.mul_pos hR hR
  have hrem_lt : i.val * (Round.shp q).R h + j.val < (Round.shp q).R h * (Round.shp q).R h := by
    have hi : i.val + 1 ≤ (Round.shp q).R h := i.isLt
    have hj : j.val < (Round.shp q).R h := j.isLt
    have h1 : (i.val + 1) * (Round.shp q).R h ≤ (Round.shp q).R h * (Round.shp q).R h :=
      Nat.mul_le_mul_right _ hi
    nlinarith
  have hdiv : childIdx q h p.val i.val j.val / ((Round.shp q).R h * (Round.shp q).R h) = p.val := by
    unfold childIdx
    rw [add_assoc, Nat.mul_comm p.val ((Round.shp q).R h * (Round.shp q).R h),
      Nat.mul_add_div hRR, Nat.div_eq_of_lt hrem_lt, add_zero]
  have hmod : childIdx q h p.val i.val j.val % ((Round.shp q).R h * (Round.shp q).R h) =
      i.val * (Round.shp q).R h + j.val := by
    unfold childIdx
    rw [add_assoc, Nat.mul_comm p.val ((Round.shp q).R h * (Round.shp q).R h),
      Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hi_eq : (i.val * (Round.shp q).R h + j.val) / (Round.shp q).R h = i.val := by
    rw [Nat.mul_comm i.val ((Round.shp q).R h), Nat.mul_add_div hR, Nat.div_eq_of_lt j.isLt, add_zero]
  have hj_eq : (i.val * (Round.shp q).R h + j.val) % (Round.shp q).R h = j.val := by
    rw [Nat.mul_comm i.val ((Round.shp q).R h), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [nodeTgtAt.eq_2]
  dsimp only
  congr 1
  · congr 2; exact Fin.ext hdiv
  · congr 1; exact Fin.ext hdiv
  · exact Prod.ext (Fin.ext (by dsimp only; rw [hmod, hi_eq])) (Fin.ext (by dsimp only; rw [hmod, hj_eq]))

/-- Any flat seed assignment whose level targets satisfy the compiler envelopes yields both
`Round.Fixed` and `Round.LeafTau (2 * lamS q 0)` on `streeAt`. -/
lemma fixed_and_leafTau_at {q : ℕ} (hq : 4095 ≤ q) (seeds : SeedLevels q)
    (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1))
    (hEnv : ∀ (d h : ℕ) (hdh : d + h = Depth.kk q + 1) (p : Fin (nodeCnt q d)),
      ‖nodeTgtAt hq seeds A_ix d h hdh p‖ ≤ Round.aS q h ∧
      Round.tau ((Round.shp q).dim h) (nodeTgtAt hq seeds A_ix d h hdh p) ≤ Round.tauS q h) :
    ∀ (h d : ℕ) (hdh : d + h = Depth.kk q + 1) (p : Fin (nodeCnt q d)),
      Round.Fixed (Round.alS q) (Round.aS q) h (basesTC hq h (streeAt seeds h d hdh p))
        (nodeTgtAt hq seeds A_ix d h hdh p) ∧
      Round.LeafTau (Round.alS q) (2 * Round.lamS q 0) h (basesTC hq h (streeAt seeds h d hdh p))
        (nodeTgtAt hq seeds A_ix d h hdh p)
  | 0, d, hdh, p => ⟨trivial, (hEnv d 0 hdh p).2.trans (Round.tauS_zero_le hq)⟩
  | h + 1, d, hdh, p => by
    have hV_u := toIxC_unitary hq ((polyWalshFamC q).V_mem h (streeAt seeds (h + 1) d hdh p).1.1)
    have hW_u := toIxC_unitary hq ((polyWalshFamC q).V_mem h (streeAt seeds (h + 1) d hdh p).1.2)
    have hnorm := (hEnv d (h + 1) hdh p).1
    refine ⟨⟨hV_u, hW_u, hnorm, fun ⟨i, j⟩ => ?_⟩, fun ⟨i, j⟩ => ?_⟩
    · dsimp only [basesTC, streeAt]
      rw [← nodeTgtAt_child hq seeds A_ix hdh p i j]
      exact (fixed_and_leafTau_at hq seeds A_ix hEnv h (d + 1) (by omega) _).1
    · dsimp only [basesTC, streeAt]
      rw [← nodeTgtAt_child hq seeds A_ix hdh p i j]
      exact (fixed_and_leafTau_at hq seeds A_ix hEnv h (d + 1) (by omega) _).2

/-- Contiguous leaf span underneath one node at height `h`. -/
def leafSpan (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => ((Round.shp q).R h * (Round.shp q).R h) * leafSpan q h

lemma leafSpan_pos (q : ℕ) : ∀ h, 0 < leafSpan q h
  | 0 => by simp [leafSpan]
  | h + 1 => by
    unfold leafSpan
    exact Nat.mul_pos (Nat.mul_pos ((Round.shp q).hR h) ((Round.shp q).hR h)) (leafSpan_pos q h)

lemma leafSpan_mul_nodeCnt (q : ℕ) :
    ∀ (h d : ℕ), d + h = Depth.kk q + 1 → nodeCnt q d * leafSpan q h = nodeCnt q (Depth.kk q + 1)
  | 0, d, hdh => by
    have hd : d = Depth.kk q + 1 := by omega
    subst hd; simp [leafSpan]
  | h + 1, d, hdh => by
    have ih := leafSpan_mul_nodeCnt q h (d + 1) (by omega)
    have hhd : Depth.kk q - d = h := by omega
    rw [leafSpan, ← mul_assoc]
    rw [nodeCnt, hhd] at ih
    exact ih

/-- Tree-shaped leaf draw `Round.Om (Round.shp q) h` extracted from a flat leaf-draw array `ωs`. -/
def omAt {q : ℕ} (ωs : Fin (nodeCnt q (Depth.kk q + 1)) → (Sec5.LQ (Round.shp q) → Bool)) :
    ∀ (h d : ℕ) (_ : d + h = Depth.kk q + 1) (_ : Fin (nodeCnt q d)),
      Round.Om (Round.shp q) h
  | 0, d, hdh, p => ωs ⟨p.val, by convert p.isLt using 2; omega⟩
  | h + 1, d, hdh, p => fun c =>
    omAt ωs h (d + 1) (by omega) ⟨childIdx q h p.val c.1.val c.2.val, childIdx_lt hdh p c.1 c.2⟩

/-- Transfer of a product expectation over `Fin n` coordinate-by-coordinate. -/
private lemma prod_expect_transfer_fin {α β : Type*} [Fintype α] [Fintype β] :
    ∀ (n : ℕ) (w₁ : Fin n → α → ENNReal) (w₂ : Fin n → β → ENNReal) (m : Fin n → β → α)
      (_hStep : ∀ i (g0 : α → ENNReal), (∑ a : α, w₁ i a * g0 a) = ∑ b : β, w₂ i b * g0 (m i b))
      (G : (Fin n → α) → ENNReal),
      (∑ a : Fin n → α, (∏ i : Fin n, w₁ i (a i)) * G a) =
      ∑ b : Fin n → β, (∏ i : Fin n, w₂ i (b i)) * G (fun i => m i (b i))
  | 0, _, _, _, _, G => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rw [Fintype.sum_unique, Fintype.sum_unique]
    congr 1; funext i; exact i.elim0
  | n + 1, w₁, w₂, m, hStep, G => by
    let eA : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) := Fin.consEquiv (fun _ => α)
    let eB : (β × (Fin n → β)) ≃ (Fin (n + 1) → β) := Fin.consEquiv (fun _ => β)
    rw [← Fintype.sum_equiv eA _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [← Fintype.sum_equiv eB _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hL : ∀ a0 : α,
        (∑ atail : Fin n → α, (∏ i : Fin (n + 1), w₁ i (eA (a0, atail) i)) * G (eA (a0, atail))) =
        w₁ 0 a0 * ∑ atail : Fin n → α,
          (∏ i : Fin n, w₁ i.succ (atail i)) * G (eA (a0, atail)) := by
      intro a0
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun atail _ => ?_
      rw [Fin.prod_univ_succ]; simp [eA, mul_assoc]
    have hR : ∀ b0 : β,
        (∑ btail : Fin n → β,
          (∏ i : Fin (n + 1), w₂ i (eB (b0, btail) i)) * G (fun i => m i (eB (b0, btail) i))) =
        w₂ 0 b0 * ∑ btail : Fin n → β,
          (∏ i : Fin n, w₂ i.succ (btail i)) * G (eA (m 0 b0, fun i => m i.succ (btail i))) := by
      intro b0
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun btail _ => ?_
      rw [Fin.prod_univ_succ, mul_assoc]
      refine congrArg (w₂ 0 b0 * ·) (congrArg _ (congrArg G ?_))
      funext i; refine Fin.cases ?_ ?_ i <;> simp [eA, eB]
    simp_rw [hL, hR]
    rw [hStep 0 (fun a0 => ∑ atail : Fin n → α, (∏ i : Fin n, w₁ i.succ (atail i)) * G (eA (a0, atail)))]
    refine Finset.sum_congr rfl fun b0 _ => congrArg (w₂ 0 b0 * ·) ?_
    exact prod_expect_transfer_fin n (fun i => w₁ i.succ) (fun i => w₂ i.succ) (fun i => m i.succ)
      (fun i => hStep i.succ) (fun atail => G (eA (m 0 b0, atail)))

/-- Transfer of a product expectation over any finite decidable index type `ι`. -/
private lemma prod_expect_transfer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : Type*} [Fintype α] [Fintype β]
    (w₁ : ι → α → ENNReal) (w₂ : ι → β → ENNReal) (m : ι → β → α)
    (hStep : ∀ i (g0 : α → ENNReal), (∑ a : α, w₁ i a * g0 a) = ∑ b : β, w₂ i b * g0 (m i b))
    (G : (ι → α) → ENNReal) :
    (∑ a : ι → α, (∏ i : ι, w₁ i (a i)) * G a) =
    ∑ b : ι → β, (∏ i : ι, w₂ i (b i)) * G (fun i => m i (b i)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eA : (ι → α) ≃ (Fin (Fintype.card ι) → α) := Equiv.arrowCongr e (Equiv.refl α)
  let eB : (ι → β) ≃ (Fin (Fintype.card ι) → β) := Equiv.arrowCongr e (Equiv.refl β)
  rw [Fintype.sum_equiv eA _ (fun a' => (∏ j, w₁ (e.symm j) (a' j)) * G (eA.symm a')) (fun a => by
    congr 1
    · exact Fintype.prod_equiv e _ _ (fun i => by simp [eA])
    · rw [Equiv.symm_apply_apply])]
  rw [prod_expect_transfer_fin (Fintype.card ι) (fun j => w₁ (e.symm j)) (fun j => w₂ (e.symm j))
    (fun j => m (e.symm j)) (fun j => hStep (e.symm j)) (fun a' => G (eA.symm a'))]
  exact Fintype.sum_equiv eB.symm _ _ fun b' => by
    congr 1
    · exact (Fintype.prod_equiv e _ _ (fun i => by simp [eB])).symm
    · congr 1; funext i; simp [eA, eB]

private lemma omAt_local {q : ℕ} :
    ∀ (k d' : ℕ) (hk : d' + k = Depth.kk q + 1) (q0 : Fin (nodeCnt q d'))
      (ω₁ ω₂ : Fin (nodeCnt q (Depth.kk q + 1)) → (Sec5.LQ (Round.shp q) → Bool)),
      (∀ idx : Fin (nodeCnt q (Depth.kk q + 1)),
        q0.val * leafSpan q k ≤ idx.val → idx.val < q0.val * leafSpan q k + leafSpan q k →
        ω₁ idx = ω₂ idx) →
      omAt ω₁ k d' hk q0 = omAt ω₂ k d' hk q0
  | 0, d', hk, q0, ω₁, ω₂, hEq => by
    have hd' : d' = Depth.kk q + 1 := by omega
    subst hd'
    exact hEq q0 (by simp [leafSpan]) (by simp [leafSpan])
  | k + 1, d', hk, q0, ω₁, ω₂, hEq => by
    funext c
    apply omAt_local k (d' + 1) (by omega) _ ω₁ ω₂
    intro idx hlo hhi
    have hc_lt : c.1.val * (Round.shp q).R k + c.2.val < (Round.shp q).R k * (Round.shp q).R k := by
      have h1 : (c.1.val + 1) * (Round.shp q).R k ≤ (Round.shp q).R k * (Round.shp q).R k :=
        Nat.mul_le_mul_right _ c.1.isLt
      have h2 : c.2.val < (Round.shp q).R k := c.2.isLt; nlinarith
    dsimp only [childIdx] at hlo hhi
    have h1 : q0.val * ((Round.shp q).R k * (Round.shp q).R k * leafSpan q k) ≤
        (q0.val * ((Round.shp q).R k * (Round.shp q).R k) +
          c.1.val * (Round.shp q).R k + c.2.val) * leafSpan q k := by
      have := Nat.mul_le_mul_right (leafSpan q k)
        (Nat.le_add_right (q0.val * ((Round.shp q).R k * (Round.shp q).R k))
          (c.1.val * (Round.shp q).R k + c.2.val))
      linarith
    have h2 : (q0.val * ((Round.shp q).R k * (Round.shp q).R k) +
          c.1.val * (Round.shp q).R k + c.2.val) * leafSpan q k + leafSpan q k ≤
        q0.val * ((Round.shp q).R k * (Round.shp q).R k * leafSpan q k) +
          ((Round.shp q).R k * (Round.shp q).R k * leafSpan q k) := by
      have h3 : (c.1.val * (Round.shp q).R k + c.2.val + 1) * leafSpan q k ≤
          ((Round.shp q).R k * (Round.shp q).R k) * leafSpan q k :=
        Nat.mul_le_mul_right (leafSpan q k) hc_lt
      linarith
    apply hEq idx
    · rw [leafSpan]; omega
    · rw [leafSpan]; omega

private lemma law_sum_step_rhs {q : ℕ} (hq : 4095 ≤ q) (seeds : SeedLevels q)
    (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1))
    (h d : ℕ) (hdh : d + (h + 1) = Depth.kk q + 1) (p : Fin (nodeCnt q d))
    (g : Round.Om (Round.shp q) (h + 1) → ENNReal) :
    let cNode : Sec5.Cell (Round.shp q) h → Fin (nodeCnt q (d + 1)) := fun c =>
      ⟨childIdx q h p.val c.1.val c.2.val, childIdx_lt hdh p c.1 c.2⟩
    let leafW : Fin (nodeCnt q (Depth.kk q + 1)) → (Sec5.LQ (Round.shp q) → Bool) → ENNReal :=
      fun idx b => ENNReal.ofReal ((Sec5.leafLaw (Round.gS q)
        (nodeTgtAt hq seeds A_ix (Depth.kk q + 1) 0 (by omega) idx)).w b)
    (∑ f : Fin (leafSpan q (h + 1)) → (Sec5.LQ (Round.shp q) → Bool),
      (∏ idx : Fin (leafSpan q (h + 1)),
        leafW ⟨p.val * leafSpan q (h + 1) + idx.val, by
          have hp : p.val + 1 ≤ nodeCnt q d := p.isLt
          have hm := Nat.mul_le_mul_right (leafSpan q (h + 1)) hp
          rw [leafSpan_mul_nodeCnt q (h + 1) d hdh] at hm; nlinarith [idx.isLt]⟩ (f idx)) *
      g (omAt (fun k =>
        if hk : p.val * leafSpan q (h + 1) ≤ k.val ∧
            k.val < p.val * leafSpan q (h + 1) + leafSpan q (h + 1) then
          f ⟨k.val - p.val * leafSpan q (h + 1), by omega⟩
        else fun _ => false) (h + 1) d hdh p)) =
    ∑ fs : Sec5.Cell (Round.shp q) h → Fin (leafSpan q h) → (Sec5.LQ (Round.shp q) → Bool),
      (∏ c : Sec5.Cell (Round.shp q) h, ∏ idx : Fin (leafSpan q h),
        leafW ⟨(cNode c).val * leafSpan q h + idx.val, by
          have hc' : (cNode c).val + 1 ≤ nodeCnt q (d + 1) := (cNode c).isLt
          have hm := Nat.mul_le_mul_right (leafSpan q h) hc'
          rw [leafSpan_mul_nodeCnt q h (d + 1) (by omega)] at hm; nlinarith [idx.isLt]⟩ (fs c idx)) *
      g (fun c => omAt (fun k =>
        if hk : (cNode c).val * leafSpan q h ≤ k.val ∧ k.val < (cNode c).val * leafSpan q h + leafSpan q h then
          fs c ⟨k.val - (cNode c).val * leafSpan q h, by omega⟩
        else fun _ => false) h (d + 1) (by omega) (cNode c)) := by
  intro cNode leafW
  have hR : 0 < (Round.shp q).R h := (Round.shp q).hR h
  have hS : 0 < leafSpan q h := leafSpan_pos q h
  let cellNum : Sec5.Cell (Round.shp q) h → ℕ := fun c => c.1.val * (Round.shp q).R h + c.2.val
  have hcellNum_lt : ∀ c : Sec5.Cell (Round.shp q) h,
      cellNum c < (Round.shp q).R h * (Round.shp q).R h := fun c => by
    have h1 : (c.1.val + 1) * (Round.shp q).R h ≤ (Round.shp q).R h * (Round.shp q).R h :=
      Nat.mul_le_mul_right _ c.1.isLt
    have h2 : c.2.val < (Round.shp q).R h := c.2.isLt
    dsimp only [cellNum]; nlinarith
  let eIdx : Fin (leafSpan q (h + 1)) ≃ Sec5.Cell (Round.shp q) h × Fin (leafSpan q h) :=
    { toFun := fun k =>
        have hk : k.val < ((Round.shp q).R h * (Round.shp q).R h) * leafSpan q h := k.isLt
        have hq1 : k.val / leafSpan q h < (Round.shp q).R h * (Round.shp q).R h :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk)
        ((⟨(k.val / leafSpan q h) / (Round.shp q).R h, Nat.div_lt_of_lt_mul hq1⟩,
          ⟨(k.val / leafSpan q h) % (Round.shp q).R h, Nat.mod_lt _ hR⟩),
         ⟨k.val % leafSpan q h, Nat.mod_lt _ hS⟩)
      invFun := fun ⟨c, idx⟩ =>
        ⟨cellNum c * leafSpan q h + idx.val, by
          change cellNum c * leafSpan q h + idx.val <
            ((Round.shp q).R h * (Round.shp q).R h) * leafSpan q h
          have h1 : (cellNum c + 1) * leafSpan q h ≤
              ((Round.shp q).R h * (Round.shp q).R h) * leafSpan q h :=
            Nat.mul_le_mul_right _ (hcellNum_lt c)
          nlinarith [idx.isLt]⟩
      left_inv := fun k => Fin.ext (by
        dsimp only [cellNum]
        have h1 : (k.val / leafSpan q h) / (Round.shp q).R h * (Round.shp q).R h +
            (k.val / leafSpan q h) % (Round.shp q).R h = k.val / leafSpan q h := by
          rw [mul_comm]; exact Nat.div_add_mod _ _
        rw [h1, mul_comm]; exact Nat.div_add_mod _ _)
      right_inv := fun ⟨⟨i, j⟩, idx⟩ => by
        have hdiv1 : (cellNum (i, j) * leafSpan q h + idx.val) / leafSpan q h = cellNum (i, j) := by
          rw [Nat.mul_comm (cellNum (i, j)), Nat.mul_add_div hS, Nat.div_eq_of_lt idx.isLt, add_zero]
        have hmod1 : (cellNum (i, j) * leafSpan q h + idx.val) % leafSpan q h = idx.val := by
          rw [Nat.mul_comm (cellNum (i, j)), Nat.mul_add_mod, Nat.mod_eq_of_lt idx.isLt]
        have hdiv2 : cellNum (i, j) / (Round.shp q).R h = i.val := by
          dsimp only [cellNum]
          rw [Nat.mul_comm i.val, Nat.mul_add_div hR, Nat.div_eq_of_lt j.isLt, add_zero]
        have hmod2 : cellNum (i, j) % (Round.shp q).R h = j.val := by
          dsimp only [cellNum]
          rw [Nat.mul_comm i.val, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        exact Prod.ext (Prod.ext (Fin.ext (by dsimp only; rw [hdiv1, hdiv2]))
          (Fin.ext (by dsimp only; rw [hdiv1, hmod2]))) (Fin.ext hmod1) }
  have hcNode_val : ∀ c : Sec5.Cell (Round.shp q) h,
      (cNode c).val = p.val * ((Round.shp q).R h * (Round.shp q).R h) + cellNum c := fun c => by
    dsimp only [cNode, childIdx, cellNum]; omega
  have hBaseOff : ∀ c : Sec5.Cell (Round.shp q) h, ∀ idx : Fin (leafSpan q h),
      p.val * leafSpan q (h + 1) + (eIdx.symm (c, idx)).val = (cNode c).val * leafSpan q h + idx.val := by
    intro c idx
    change p.val * leafSpan q (h + 1) + (cellNum c * leafSpan q h + idx.val) = _
    rw [hcNode_val, leafSpan]; ring
  let eFun : (Fin (leafSpan q (h + 1)) → (Sec5.LQ (Round.shp q) → Bool)) ≃
      (Sec5.Cell (Round.shp q) h → Fin (leafSpan q h) → (Sec5.LQ (Round.shp q) → Bool)) :=
    (Equiv.arrowCongr eIdx (Equiv.refl _)).trans (Equiv.curry _ _ _)
  refine Fintype.sum_equiv eFun _ _ fun f => ?_
  congr 1
  · let Fpair : Sec5.Cell (Round.shp q) h × Fin (leafSpan q h) → ENNReal := fun ci =>
      leafW ⟨(cNode ci.1).val * leafSpan q h + ci.2.val, by
        have hc' : (cNode ci.1).val + 1 ≤ nodeCnt q (d + 1) := (cNode ci.1).isLt
        have hm := Nat.mul_le_mul_right (leafSpan q h) hc'
        rw [leafSpan_mul_nodeCnt q h (d + 1) (by omega)] at hm; nlinarith [ci.2.isLt]⟩
        (eFun f ci.1 ci.2)
    have hpe : (∏ idx : Fin (leafSpan q (h + 1)),
        leafW ⟨p.val * leafSpan q (h + 1) + idx.val, by
          have hp : p.val + 1 ≤ nodeCnt q d := p.isLt
          have hm := Nat.mul_le_mul_right (leafSpan q (h + 1)) hp
          rw [leafSpan_mul_nodeCnt q (h + 1) d hdh] at hm; nlinarith [idx.isLt]⟩ (f idx)) =
        ∏ ci : Sec5.Cell (Round.shp q) h × Fin (leafSpan q h), Fpair ci := by
      refine Fintype.prod_equiv eIdx _ _ fun idx => ?_
      have hsym : eIdx.symm (eIdx idx) = idx := eIdx.symm_apply_apply idx
      dsimp only [Fpair]
      have hfeq : eFun f (eIdx idx).1 (eIdx idx).2 = f idx := by simp [eFun, hsym]
      rw [hfeq]
      congr 2
      have := hBaseOff (eIdx idx).1 (eIdx idx).2
      rw [hsym] at this; exact this
    rw [hpe]
    exact Fintype.prod_prod_type Fpair
  · congr 1; funext c
    apply omAt_local h (d + 1) (by omega) (cNode c)
    intro idx hlo hhi
    have hlo' : p.val * leafSpan q (h + 1) ≤ idx.val := by
      have hbo := hBaseOff c ⟨0, hS⟩
      have h0 : (eIdx.symm (c, ⟨0, hS⟩)).val = cellNum c * leafSpan q h := by
        show cellNum c * leafSpan q h + 0 = _; omega
      dsimp only at hbo; omega
    have hhi' : idx.val < p.val * leafSpan q (h + 1) + leafSpan q (h + 1) := by
      have hc1 : (cellNum c + 1) * leafSpan q h ≤
          ((Round.shp q).R h * (Round.shp q).R h) * leafSpan q h :=
        Nat.mul_le_mul_right _ (hcellNum_lt c)
      have hBase0 := hBaseOff c ⟨0, hS⟩
      have h0 : (eIdx.symm (c, ⟨0, hS⟩)).val = cellNum c * leafSpan q h := by
        show cellNum c * leafSpan q h + 0 = _; omega
      rw [h0] at hBase0
      have hls : leafSpan q (h + 1) = ((Round.shp q).R h * (Round.shp q).R h) * leafSpan q h := rfl
      dsimp only at hBase0
      linarith
    rw [dif_pos ⟨hlo', hhi'⟩, dif_pos ⟨hlo, hhi⟩]
    have harg : eIdx.symm (c, ⟨idx.val - (cNode c).val * leafSpan q h, by omega⟩) =
        ⟨idx.val - p.val * leafSpan q (h + 1), by omega⟩ := by
      apply Fin.ext
      have hbo := hBaseOff c ⟨idx.val - (cNode c).val * leafSpan q h, by omega⟩
      change (eIdx.symm (c, ⟨idx.val - (cNode c).val * leafSpan q h, _⟩)).val =
        idx.val - p.val * leafSpan q (h + 1)
      dsimp only at hbo
      omega
    change f ⟨idx.val - p.val * leafSpan q (h + 1), _⟩ = f (eIdx.symm (c, _))
    rw [harg]

/-- Exact `Round.law` weight factorization as a product over the contiguous leaf interval
`[p * leafSpan q h, (p + 1) * leafSpan q h)`. -/
lemma law_sum_eq_flat_prod {q : ℕ} (hq : 4095 ≤ q) (seeds : SeedLevels q)
    (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1)) :
    ∀ (h d : ℕ) (hdh : d + h = Depth.kk q + 1) (p : Fin (nodeCnt q d))
      (g : Round.Om (Round.shp q) h → ENNReal),
      (∑ ω : Round.Om (Round.shp q) h,
        ENNReal.ofReal ((Round.law (Round.gS q) (Round.alS q) h
          (basesTC hq h (streeAt seeds h d hdh p))
          (nodeTgtAt hq seeds A_ix d h hdh p)).w ω) * g ω) =
      ∑ f : Fin (leafSpan q h) → (Sec5.LQ (Round.shp q) → Bool),
        (∏ idx : Fin (leafSpan q h),
          ENNReal.ofReal ((Sec5.leafLaw (Round.gS q)
            (nodeTgtAt hq seeds A_ix (Depth.kk q + 1) 0 (by omega)
              ⟨p.val * leafSpan q h + idx.val, by
                have hp : p.val + 1 ≤ nodeCnt q d := p.isLt
                have hm := Nat.mul_le_mul_right (leafSpan q h) hp
                rw [leafSpan_mul_nodeCnt q h d hdh] at hm; nlinarith [idx.isLt]⟩)).w (f idx))) *
        g (omAt (fun k =>
          if hk : p.val * leafSpan q h ≤ k.val ∧ k.val < p.val * leafSpan q h + leafSpan q h then
            f ⟨k.val - p.val * leafSpan q h, by omega⟩
          else fun _ => false) h d hdh p) := by
  intro h
  induction h with
  | zero =>
    intro d hdh p g
    have hd : d = Depth.kk q + 1 := by omega
    subst hd
    let e1 : (Fin (leafSpan q 0) → (Sec5.LQ (Round.shp q) → Bool)) ≃
        (Sec5.LQ (Round.shp q) → Bool) :=
      { toFun := fun f => f ⟨0, leafSpan_pos q 0⟩
        invFun := fun ω _ => ω
        left_inv := fun f => by
          funext i
          exact congrArg f (Fin.ext (by
            have hi := i.isLt; dsimp only [leafSpan] at hi
            change 0 = i.val; omega))
        right_inv := fun _ => rfl }
    refine (Fintype.sum_equiv e1 _ _ fun f => ?_).symm
    have hprod : ∀ F : Fin (leafSpan q 0) → ENNReal,
        (∏ idx, F idx) = F ⟨0, leafSpan_pos q 0⟩ := fun F =>
      Finset.prod_eq_single ⟨0, leafSpan_pos q 0⟩
        (fun b _ hb => absurd (Fin.ext (by
          have h1 := b.isLt; dsimp only [leafSpan] at h1
          change b.val = 0; omega)) hb)
        (fun h => absurd (Finset.mem_univ _) h)
    rw [hprod]
    dsimp only [e1, Equiv.coe_fn_mk, omAt]
    have hls : leafSpan q 0 = 1 := rfl
    have hcond : p.val * leafSpan q 0 ≤ p.val ∧ p.val < p.val * leafSpan q 0 + leafSpan q 0 := by
      rw [hls]; omega
    rw [dif_pos hcond]
    refine congrArg₂ (· * ·) ?_ (congrArg g ?_)
    · refine congrArg ENNReal.ofReal (congrArg (fun M => (Sec5.leafLaw (Round.gS q) M).w (f ⟨0, leafSpan_pos q 0⟩)) ?_)
      exact congrArg (nodeTgtAt hq seeds A_ix (Depth.kk q + 1) 0 (by omega))
        (Fin.ext (by change p.val * leafSpan q 0 + 0 = p.val; rw [hls]; omega))
    · exact congrArg f (Fin.ext (by change p.val - p.val * leafSpan q 0 = 0; rw [hls]; omega))
  | succ h ih =>
    intro d hdh p g
    let cNode : Sec5.Cell (Round.shp q) h → Fin (nodeCnt q (d + 1)) := fun c =>
      ⟨childIdx q h p.val c.1.val c.2.val, childIdx_lt hdh p c.1 c.2⟩
    let leafW : Fin (nodeCnt q (Depth.kk q + 1)) → (Sec5.LQ (Round.shp q) → Bool) → ENNReal :=
      fun idx b => ENNReal.ofReal ((Sec5.leafLaw (Round.gS q)
        (nodeTgtAt hq seeds A_ix (Depth.kk q + 1) 0 (by omega) idx)).w b)
    let wCell : Sec5.Cell (Round.shp q) h → Round.Om (Round.shp q) h → ENNReal := fun c ω =>
      ENNReal.ofReal ((Round.law (Round.gS q) (Round.alS q) h
        (basesTC hq h (streeAt seeds h (d + 1) (by omega) (cNode c)))
        (nodeTgtAt hq seeds A_ix (d + 1) h (by omega) (cNode c))).w ω)
    let wFlat : Sec5.Cell (Round.shp q) h → (Fin (leafSpan q h) → (Sec5.LQ (Round.shp q) → Bool)) → ENNReal :=
      fun c fc => ∏ idx : Fin (leafSpan q h), leafW ⟨(cNode c).val * leafSpan q h + idx.val, by
        have hc' : (cNode c).val + 1 ≤ nodeCnt q (d + 1) := (cNode c).isLt
        have hm := Nat.mul_le_mul_right (leafSpan q h) hc'
        rw [leafSpan_mul_nodeCnt q h (d + 1) (by omega)] at hm; nlinarith [idx.isLt]⟩ (fc idx)
    let mapC : ∀ c : Sec5.Cell (Round.shp q) h,
        (Fin (leafSpan q h) → (Sec5.LQ (Round.shp q) → Bool)) → Round.Om (Round.shp q) h := fun c fc =>
      omAt (fun k =>
        if hk : (cNode c).val * leafSpan q h ≤ k.val ∧ k.val < (cNode c).val * leafSpan q h + leafSpan q h then
          fc ⟨k.val - (cNode c).val * leafSpan q h, by omega⟩
        else fun _ => false) h (d + 1) (by omega) (cNode c)
    have hcell_eq : ∀ (c : Sec5.Cell (Round.shp q) h) (gc : Round.Om (Round.shp q) h → ENNReal),
        (∑ ω : Round.Om (Round.shp q) h, wCell c ω * gc ω) =
        ∑ fc : Fin (leafSpan q h) → (Sec5.LQ (Round.shp q) → Bool), wFlat c fc * gc (mapC c fc) := fun c gc =>
      ih (d + 1) (by omega) (cNode c) gc
    have hpi : ∀ ω : Round.Om (Round.shp q) (h + 1),
        ENNReal.ofReal ((Round.law (Round.gS q) (Round.alS q) (h + 1)
          (basesTC hq (h + 1) (streeAt seeds (h + 1) d hdh p))
          (nodeTgtAt hq seeds A_ix d (h + 1) hdh p)).w ω) =
        ∏ c : Sec5.Cell (Round.shp q) h, wCell c (ω c) := by
      intro ω
      rw [Round.law.eq_2]
      dsimp only [FinLaw.pi, basesTC, streeAt]
      rw [ENNReal.ofReal_prod_of_nonneg (fun c _ => (Round.law _ _ _ _ _).nonneg _)]
      refine Finset.prod_congr rfl fun ⟨i, j⟩ _ => ?_
      dsimp only [wCell, cNode]
      rw [nodeTgtAt_child hq seeds A_ix hdh p i j]
    refine Eq.trans ?_ (law_sum_step_rhs hq seeds A_ix h d hdh p g).symm
    have hlhs : (∑ ω : Round.Om (Round.shp q) (h + 1),
        ENNReal.ofReal ((Round.law (Round.gS q) (Round.alS q) (h + 1)
          (basesTC hq (h + 1) (streeAt seeds (h + 1) d hdh p))
          (nodeTgtAt hq seeds A_ix d (h + 1) hdh p)).w ω) * g ω) =
        ∑ ω : Round.Om (Round.shp q) (h + 1), (∏ c : Sec5.Cell (Round.shp q) h, wCell c (ω c)) * g ω :=
      Finset.sum_congr rfl fun ω _ => congrArg (· * g ω) (hpi ω)
    rw [hlhs]
    exact prod_expect_transfer wCell wFlat mapC hcell_eq g

/-- Root specialization of `law_sum_eq_flat_prod`: exact expectation match between the flat
leaf-rounding product distribution over `L = nodeCnt q (kk q + 1)` leaves and `Round.law` at the
root. -/
theorem root_law_sum_eq_flat_prod {q : ℕ} (hq : 4095 ≤ q) (seeds : SeedLevels q)
    (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1))
    (g : Round.Om (Round.shp q) (Depth.kk q + 1) → ENNReal) :
    (∑ ω : Round.Om (Round.shp q) (Depth.kk q + 1),
      ENNReal.ofReal ((Round.law (Round.gS q) (Round.alS q) (Depth.kk q + 1)
        (basesTC hq (Depth.kk q + 1) (rootSTree seeds)) A_ix).w ω) * g ω) =
    ∑ ωs : Fin (nodeCnt q (Depth.kk q + 1)) → (Sec5.LQ (Round.shp q) → Bool),
      (∏ k : Fin (nodeCnt q (Depth.kk q + 1)),
        ENNReal.ofReal ((Sec5.leafLaw (Round.gS q)
          (nodeTgtAt hq seeds A_ix (Depth.kk q + 1) 0 (by omega) k)).w (ωs k))) *
      g (omAt ωs (Depth.kk q + 1) 0 (by omega) ⟨0, nodeCnt_pos q 0⟩) := by
  have hL : leafSpan q (Depth.kk q + 1) = nodeCnt q (Depth.kk q + 1) := by
    have h1 := leafSpan_mul_nodeCnt q (Depth.kk q + 1) 0 (by omega)
    simpa [nodeCnt] using h1
  have hmain := law_sum_eq_flat_prod hq seeds A_ix (Depth.kk q + 1) 0 (by omega) ⟨0, nodeCnt_pos q 0⟩ g
  have hA : nodeTgtAt hq seeds A_ix 0 (Depth.kk q + 1) (by omega) ⟨0, nodeCnt_pos q 0⟩ = A_ix := rfl
  rw [hA] at hmain
  unfold rootSTree
  rw [hmain]
  refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hL) (Equiv.refl _)) _ _ fun f => ?_
  congr 1
  · refine Fintype.prod_equiv (finCongr hL) _ _ fun idx => ?_
    simp only [zero_mul, zero_add, Equiv.arrowCongr_apply, Equiv.refl_apply, finCongr_symm,
      finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Function.comp_apply]
    rfl
  · congr 1; congr 1; funext k
    have hlt : k.val < leafSpan q (Depth.kk q + 1) := by rw [hL]; exact k.isLt
    simp only [zero_mul, Nat.zero_le, zero_add, hlt, and_self, ↓reduceDIte, Nat.sub_zero,
      Equiv.arrowCongr_apply, Equiv.refl_apply, finCongr_symm, finCongr_apply, Function.comp_apply]
    rfl

/-- Exact bridge from `polyWalshDyadicMat` to `toIxC` of `(polyWalshFamC q).V h s`, plus unitarity
and common-exponent properties. -/
lemma polyWalshDyadicMat_bridge {q h : ℕ} (hq : 4095 ≤ q) (hh : h < Depth.kk q + 1)
    (s : Bits (Fin ((polyWalshFamC q).r h))) :
    let qH := Round.uB q h + Round.bB q h
    let s' : Bits (Fin (Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) qH)) :=
      cast (by rw [polyWalshFamC_r hq h]) s
    let V := polyWalshDyadicMat qH (Round.tW q) s'
    let hdim : 2 ^ qH = (Round.shp q).R h * 2 ^ Round.bB q h := by
      show 2 ^ (Round.uB q h + Round.bB q h) = 2 ^ Round.uB q h * 2 ^ Round.bB q h
      rw [pow_add]
    let hdim2 : 2 ^ qH = 2 ^ Round.bB q (h + 1) := congrArg (2 ^ ·) (bB_succ hq hh)
    V.toMat ∈ Matrix.unitaryGroup (Fin (2 ^ qH)) ℂ ∧
    (DyadicMat.toMat (Matrix.reindex (finCongr hdim) (finCongr hdim) V)) ∈
      Matrix.unitaryGroup (Fin ((Round.shp q).R h * 2 ^ Round.bB q h)) ℂ ∧
    (∀ r c, (V r c).e = 4 * Round.tW q * qH) ∧
    V.maxBitLen ≤ 4 * Round.tW q * qH + 2 ∧
    matToIx hq hh (Matrix.reindex (finCongr hdim2) (finCongr hdim2) V.toMat) =
      toIxC hq (h + 1) ((polyWalshFamC q).V h s) := by
  intro qH s' V hdim hdim2
  have hqH_ne : qH ≠ 0 := Round.qW_ne_zero hq hh
  have htoOp := polyWalshDyadicMat_toOpFin hqH_ne (Round.tW q) s'
  have hV_mat : V.toMat = Matrix.reindex (finBitsEquiv qH).symm (finBitsEquiv qH).symm
      (CompilerMath.polyWalshWord qH hqH_ne (Round.tW q) s') := by
    rw [← htoOp]
    ext a b; simp [V, DyadicMat.toOpFin, Matrix.reindex_apply]
  have hV_u : V.toMat ∈ Matrix.unitaryGroup (Fin (2 ^ qH)) ℂ := by
    rw [hV_mat]
    exact Round.reindex_unitary _ (CompilerMath.polyWalshWord_mem_unitary hqH_ne (Round.tW q) s')
  refine ⟨hV_u, ?_, polyWalshDyadicMat_e qH (Round.tW q) s',
    polyWalshDyadicMat_maxBitLen_le hqH_ne (Round.tW q) s', ?_⟩
  · change Matrix.reindex (finCongr hdim) (finCongr hdim) V.toMat ∈ _
    exact Round.reindex_unitary _ hV_u
  · rw [toIxC_polyWalshFamC_eq hq hh s, ← hV_mat]

/-- At every internal height `h + 1 ≤ kk q + 1`, the operator envelope satisfies `aS q (h + 1) ≤ 1`. -/
lemma aS_succ_le_one {q h : ℕ} (hq : 4095 ≤ q) (hh : h < Depth.kk q + 1) :
    Round.aS q (h + 1) ≤ 1 := by
  have h1 := (Round.scales hq).rr_aa h hh
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ Round.cbS q h := by
    have : (1 : ℕ) ≤ 2 ^ Round.cbS q h := Nat.one_le_two_pow
    exact_mod_cast this
  have ha0 : 0 < Round.aS q (h + 1) := Depth.aa_pos _ _
  nlinarith

/-- Root envelopes from `‖A.toMat‖ ≤ 2⁻¹ ^ 10`. -/
lemma root_envelopes_of_norm {q : ℕ} (hq : 4095 ≤ q) (A : DyadicMat (2 ^ q))
    (hA : ‖A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10) :
    let A' : DyadicMat (2 ^ Round.bB q (Depth.kk q + 1)) :=
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) A
    let A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1) := matToIx hq le_rfl A'.toMat
    ‖A_ix‖ ≤ Round.aS q (Depth.kk q + 1) ∧
    Round.tau ((Round.shp q).dim (Depth.kk q + 1)) A_ix ≤ Round.tauS q (Depth.kk q + 1) := by
  intro A' A_ix
  have hnorm : ‖A_ix‖ = ‖A.toMat‖ := by
    rw [show ‖A_ix‖ = ‖A'.toMat‖ from norm_matToIx hq le_rfl A'.toMat]
    change ‖Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
      (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) A.toMat‖ = ‖A.toMat‖
    exact Round.normB_reindex _ _
  have htauS : Round.tauS q (Depth.kk q + 1) = (2⁻¹ : ℝ) ^ 10 := by
    simp [Round.tauS, Round.lamS_root]
  refine ⟨?_, ?_⟩
  · rw [Round.aS_root, hnorm]; exact hA
  · rw [htauS]; exact (Round.tau_le_opNorm A_ix).trans (by rw [hnorm]; exact hA)

/-- Additive exponent and bit-length invariants for one downward balancing step
`M = V * T * Wᴴ`, `C = extractScaledCellD M i j (jc + 2)`. -/
lemma downward_step_bounds {q h : ℕ} (hq : 4095 ≤ q) (hh : h < Depth.kk q + 1)
    (T : DyadicMat (2 ^ Round.bB q (h + 1))) (eT : ℕ)
    (hTe : ∀ r c, (T r c).e ≤ eT) (hTn : ‖T.toMat‖ ≤ 1)
    (s1 s2 : Bits (Fin ((polyWalshFamC q).r h))) :
    let qH := Round.uB q h + Round.bB q h
    let hdim2 : 2 ^ qH = 2 ^ Round.bB q (h + 1) := congrArg (2 ^ ·) (bB_succ hq hh)
    let hdimRN : 2 ^ Round.bB q (h + 1) = (Round.shp q).R h * 2 ^ Round.bB q h := by
      rw [← bB_succ hq hh, pow_add]; rfl
    let V0 := polyWalshDyadicMat qH (Round.tW q) (cast (by rw [polyWalshFamC_r hq h]) s1)
    let W0 := polyWalshDyadicMat qH (Round.tW q) (cast (by rw [polyWalshFamC_r hq h]) s2)
    let V : DyadicMat (2 ^ Round.bB q (h + 1)) := Matrix.reindex (finCongr hdim2) (finCongr hdim2) V0
    let W : DyadicMat (2 ^ Round.bB q (h + 1)) := Matrix.reindex (finCongr hdim2) (finCongr hdim2) W0
    let M := matMulD (matMulD V T) (matConjTransD W)
    let M_rn : DyadicMat ((Round.shp q).R h * 2 ^ Round.bB q h) :=
      Matrix.reindex (finCongr hdimRN) (finCongr hdimRN) M
    ‖M.toMat‖ ≤ 1 ∧
    (∀ r c, (M r c).e ≤ eT + 16 * (q + 1) ^ 2) ∧
    M.maxBitLen ≤ eT + 16 * (q + 1) ^ 2 + 2 ∧
    (∀ i j : Fin ((Round.shp q).R h),
      let C := extractScaledCellD M_rn i j (Round.jcL q h + 2)
      (∀ x y, (C x y).e ≤ eT + 16 * (q + 1) ^ 2) ∧
      C.maxBitLen ≤ eT + 16 * (q + 1) ^ 2 + q + 4 ∧
      matToIx hq (Nat.le_of_lt hh) C.toMat =
        Round.tgt (Round.alS q) (nodeTC hq (s1, s2)) (matToIx hq hh T.toMat) (i, j)) := by
  intro qH hdim2 hdimRN V0 W0 V W M M_rn
  have hpos : 0 < 2 ^ Round.bB q (h + 1) := by positivity
  haveI : Nonempty (Fin (2 ^ Round.bB q (h + 1))) := ⟨⟨0, hpos⟩⟩
  obtain ⟨hV0u, _, hV0e, _, hV0ix⟩ := polyWalshDyadicMat_bridge hq hh s1
  obtain ⟨hW0u, _, hW0e, _, hW0ix⟩ := polyWalshDyadicMat_bridge hq hh s2
  have hVu : V.toMat ∈ Matrix.unitaryGroup _ ℂ := by
    change Matrix.reindex (finCongr hdim2) (finCongr hdim2) V0.toMat ∈ _
    exact Round.reindex_unitary _ hV0u
  have hWu : W.toMat ∈ Matrix.unitaryGroup _ ℂ := by
    change Matrix.reindex (finCongr hdim2) (finCongr hdim2) W0.toMat ∈ _
    exact Round.reindex_unitary _ hW0u
  have hVe : ∀ r c, (V r c).e = 4 * Round.tW q * qH := fun r c => hV0e _ _
  have hWe : ∀ r c, (W r c).e = 4 * Round.tW q * qH := fun r c => hW0e _ _
  have hWHe : ∀ r c, (matConjTransD W r c).e = 4 * Round.tW q * qH := fun r c => hWe c r
  have hqH_le : qH ≤ q := uB_add_bB_le_l hq hh
  have h2eV : 8 * Round.tW q * qH ≤ 16 * (q + 1) ^ 2 := by
    have htW : Round.tW q = 2 * (q + 1) := rfl
    rw [htW]; nlinarith only [hqH_le]
  have hTmax : matMaxExp T ≤ eT := by
    unfold matMaxExp; exact Finset.sup_le fun p _ => hTe p.1 p.2
  have hMe_eq : ∀ r c, (M r c).e = 8 * Round.tW q * qH + matMaxExp T := by
    intro r c
    unfold M
    rw [matMulD_e]
    have hVTe : ∀ a b, (matMulD V T a b).e = 4 * Round.tW q * qH + matMaxExp T := fun a b => by
      rw [matMulD_e, matMaxExp_eq_of_const hpos V _ hVe]
    rw [matMaxExp_eq_of_const hpos _ _ hVTe, matMaxExp_eq_of_const hpos _ _ hWHe]
    ring
  have hM_toMat : M.toMat = V.toMat * T.toMat * W.toMatᴴ := by
    unfold M; rw [matMulD_toMat, matMulD_toMat, matConjTransD_toMat]
  have hMn : ‖M.toMat‖ ≤ 1 := by
    rw [hM_toMat]
    have hVHu : V.toMatᴴ ∈ Matrix.unitaryGroup _ ℂ :=
      Matrix.mem_unitaryGroup_iff.mpr (by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff'.mp hVu)
    have hWHu : W.toMatᴴ ∈ Matrix.unitaryGroup _ ℂ :=
      Matrix.mem_unitaryGroup_iff.mpr (by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff'.mp hWu)
    have h1 := Round.norm_conj_le hVHu hWHu T.toMat
    rw [Matrix.conjTranspose_conjTranspose] at h1
    exact h1.trans hTn
  have hMb : M.maxBitLen ≤ 8 * Round.tW q * qH + matMaxExp T + 2 := by
    have := dyadicMat_maxBitLen_le_of_norm M (8 * Round.tW q * qH + matMaxExp T) 1
      hMe_eq (by simpa using hMn)
    rw [nat_size_one] at this; exact this
  have hM_ix : matToIx hq hh M.toMat =
      (nodeTC hq (s1, s2)).V * matToIx hq hh T.toMat * (nodeTC hq (s1, s2)).Wᴴ := by
    rw [hM_toMat, matToIx_mul, matToIx_mul, matToIx_conjTranspose]
    change matToIx hq hh (Matrix.reindex (finCongr hdim2) (finCongr hdim2) V0.toMat) *
      matToIx hq hh T.toMat *
      (matToIx hq hh (Matrix.reindex (finCongr hdim2) (finCongr hdim2) W0.toMat))ᴴ = _
    rw [hV0ix, hW0ix]; rfl
  have hjc_le : Round.jcL q h ≤ q := by
    have h1 := Round.hc_add_jc hq h
    have h2 := uB_le_l hq hh
    dsimp only [Round.uB] at h1 h2; omega
  refine ⟨hMn, fun r c => by rw [hMe_eq]; omega, by omega, fun i j => ?_⟩
  refine ⟨fun x y => ?_, ?_, ?_⟩
  · unfold extractScaledCellD; dsimp only
    split_ifs with hle
    · dsimp only
      have : (M_rn ⟨i.val + x.val * (Round.shp q).R h, cellIdx_lt i x⟩
          ⟨j.val + y.val * (Round.shp q).R h, cellIdx_lt j y⟩).e =
          8 * Round.tW q * qH + matMaxExp T := hMe_eq _ _
      omega
    · dsimp only; omega
  · have h1 := extractScaledCellD_maxBitLen_le M_rn i j (Round.jcL q h + 2)
    have hMrn_b : M_rn.maxBitLen = M.maxBitLen := by
      have hg : ∀ {m n : ℕ} (hmn : m = n) (X : DyadicMat m),
          DyadicMat.maxBitLen (Matrix.reindex (finCongr hmn) (finCongr hmn) X) = X.maxBitLen := by
        intro m n hmn; subst hmn; intros; rfl
      exact hg hdimRN M
    rw [hMrn_b] at h1; omega
  · exact extractScaledCellD_tgt hq hh M (nodeTC hq (s1, s2)) (matToIx hq hh T.toMat) hM_ix i j

end PureTreeBridge

/-! ## Section 3: Irreducible table, array append, child envelope check, and top-down balancing -/

section TopDownBalancing

attribute [local irreducible]
  progFindIrredMask progEvalPolyWalshFlat progMatConjTransD progMatMulD
  progExtractScaledCell progChildEnvTest progRandBits progSchedule
  progRoundLeaf progEvalNode4Scale progRootTest

lemma bitLen_valOfDyadicMat_le_poly {m b : ℕ} (M : DyadicMat m) (hb : M.maxBitLen ≤ b) :
    (valOfDyadicMat M).bitLen ≤ 4 * (m + 1) ^ 2 * (b + 10) := by
  have h1 := bitLen_valOfDyadicMat_le M
  have h2 : 3 * M.maxBitLen + 8 ≤ 3 * b + 8 := by omega
  have h3 := Nat.mul_le_mul_left m h2
  have h4 := Nat.mul_le_mul_left m (Nat.add_le_add_left h3 2)
  have h5 : 1 + m * (2 + m * (3 * b + 8)) = 1 + 2 * m + m ^ 2 * (3 * b + 8) := by ring
  nlinarith only [h1, h4, h5]

lemma bitLen_valOfDyadicMat_le_sq_of_pos {m b : ℕ} (hm : 1 ≤ m) (M : DyadicMat m)
    (hb : M.maxBitLen ≤ b) :
    (valOfDyadicMat M).bitLen ≤ 4 * m ^ 2 * (b + 10) := by
  have h1 := bitLen_valOfDyadicMat_le M
  have h2 : 3 * M.maxBitLen + 8 ≤ 3 * b + 8 := by omega
  have h3 := Nat.mul_le_mul_left m h2
  have h4 := Nat.mul_le_mul_left m (Nat.add_le_add_left h3 2)
  have h5 : 1 + m * (2 + m * (3 * b + 8)) = 1 + 2 * m + m ^ 2 * (3 * b + 8) := by ring
  have h6 : m ≤ m ^ 2 := by nlinarith only [hm]
  nlinarith only [h1, h4, h5, h6, hm]

private lemma mods_seq {r : Bool} (a b : Stmt r) : (Stmt.seq a b).mods = a.mods ∪ b.mods := rfl
private lemma mods_while {r : Bool} (c : Expr) (b : Stmt r) : (Stmt.while c b).mods = b.mods := rfl
private lemma mods_assign {r : Bool} (d : ℕ) (e : Expr) : (Stmt.assign (r := r) d e).mods = {d} := rfl

lemma costMatFnormSqD_mono_b {N b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    costMatFnormSqD N b₁ ≤ costMatFnormSqD N b₂ := by
  unfold costMatFnormSqD
  have h1 : b₁ + N.size + 6 ≤ b₂ + N.size + 6 := by omega
  have h2 := Nat.mul_le_mul_left (900 * (N + 1) ^ 3) h1
  have h3 := Nat.mul_le_mul_left (100 * (N + 1) ^ 2) (Nat.pow_le_pow_left h1 2)
  omega

lemma costMatMulD_mono_b {N b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    costMatMulD N b₁ ≤ costMatMulD N b₂ := by
  unfold costMatMulD
  have h1 : b₁ + N.size + 6 ≤ b₂ + N.size + 6 := by omega
  have h2 := Nat.mul_le_mul_left (2400 * (N + 1) ^ 4) h1
  have h3 := Nat.mul_le_mul_left (200 * (N + 1) ^ 3) (Nat.pow_le_pow_left h1 2)
  omega

lemma costMatTransOpD_mono_b {N b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    costMatTransOpD N b₁ ≤ costMatTransOpD N b₂ := by
  unfold costMatTransOpD
  exact Nat.mul_le_mul_left _ (by omega)

lemma costChildEnvTest_mono_b {m b₁ b₂ l : ℕ} (hb : b₁ ≤ b₂) :
    costChildEnvTest m b₁ l ≤ costChildEnvTest m b₂ l := by
  unfold costChildEnvTest
  dsimp only
  have hK : 2 * m.size + 4 * b₁ + 2 * (l.size + 3) ^ 2 + 20 * l + 60 ≤
      2 * m.size + 4 * b₂ + 2 * (l.size + 3) ^ 2 + 20 * l + 60 := by omega
  have h1 := costMatFnormSqD_mono_b (N := m) hb
  have h2 := costOpNormSqTest_mono (m := m) (bN₁ := 1) (bN₂ := 1)
    (bD₁ := 20 * l + 41) (bD₂ := 20 * l + 41) hb le_rfl le_rfl
  have h3 := Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left hK 2)
  have h4 := Nat.mul_le_mul_left (20 * (m + 1) ^ 2) (show 3 * b₁ + 8 ≤ 3 * b₂ + 8 by omega)
  omega

lemma costFindIrredMask_mono {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    costFindIrredMask q₁ ≤ costFindIrredMask q₂ := by
  unfold costFindIrredMask
  have h1 : 2 ^ (3 * q₁ / 2) ≤ 2 ^ (3 * q₂ / 2) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right (by omega))
  have h2 : (q₁ + 2) ^ 4 ≤ (q₂ + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 66000 h1) h2

/-- Encoded table of minimal irreducible binary polynomial masks for heights `0 .. kk q`. -/
def valOfIrredTable (q : ℕ) : Val :=
  valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 1) =>
    CompilerMath.minIrredMask (Round.uB q h.val + Round.bB q h.val))

lemma bitLen_valOfIrredTable_le {q : ℕ} (hq : 4095 ≤ q) :
    (valOfIrredTable q).bitLen ≤ 1 + (q + 1) * (q + 4) := by
  have hkk : Depth.kk q + 1 ≤ q + 1 := kk_succ_le q
  have hent : ∀ h : Fin (Depth.kk q + 1),
      (valOfNat (CompilerMath.minIrredMask (Round.uB q h.val + Round.bB q h.val))).bitLen ≤ q + 3 := by
    intro h
    have hqH_pos : 1 ≤ Round.uB q h.val + Round.bB q h.val :=
      Nat.pos_of_ne_zero (Round.qW_ne_zero hq h.isLt)
    have hqH_le : Round.uB q h.val + Round.bB q h.val ≤ q := uB_add_bB_le_l hq h.isLt
    have hsz := minIrredMask_size hqH_pos
    simp only [bitLen_valOfNat, hsz]; omega
  have h1 := bitLen_valOfFinVec_le hent
  rw [show 1 + (q + 3) = q + 4 by omega] at h1
  have h2 := Nat.mul_le_mul_right (q + 4) hkk
  change (valOfFinVec valOfNat _).bitLen ≤ 1 + (q + 1) * (q + 4)
  omega

/-- Deterministic precomputation of the table of `kk q + 1` minimal irreducible polynomial masks
from `qArrReg` (`[uB q h + bB q h]`) and `kk1Reg` (`kk q + 1`).
Uses 26 scratch registers `[base, base + 26)`. -/
def progBuildIrredTable (qArrReg kk1Reg dst base : ℕ) : DetProg :=
  let rH := base
  let rQ := base + 1
  let rM := base + 2
  let rOut := base + 3
  let sub := base + 4
  .assign rOut .emptyArr ;;
  progFor rH kk1Reg (
    .assign rQ (.get (.var qArrReg) (.var rH)) ;;
    progFindIrredMask rQ rM sub ;;
    .assign rOut (.push (.var rOut) (.var rM))
  ) ;;
  .assign dst (.var rOut)

lemma progBuildIrredTable_mods (qArrReg kk1Reg dst base : ℕ) :
    ∀ r ∈ (progBuildIrredTable qArrReg kk1Reg dst base).mods, r = dst ∨ InBlock r base 26 := by
  intro r hr
  simp only [progBuildIrredTable, progFor_mods, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton] at hr
  rcases hr with rfl | (rfl | rfl | hm | rfl) | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progFindIrredMask_mods (base + 1) (base + 2) (base + 4) r hm with
      rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Polynomial bit-cost upper bound for `progBuildIrredTable`. -/
def costBuildIrredTable (q : ℕ) : ℕ :=
  (q + 2) * (costFindIrredMask q + 50 * (q + 2) ^ 2) + 200

theorem progBuildIrredTable_spec (qArrReg kk1Reg dst base q : ℕ) (hq : 4095 ≤ q)
    (hqArr_out : OutBlock qArrReg base 26) (hkk1_out : OutBlock kk1Reg base 26) :
    DetSpec (progBuildIrredTable qArrReg kk1Reg dst base)
      (fun env => env qArrReg = valOfFinVec valOfNat
          (fun h : Fin (Depth.kk q + 1) => Round.uB q h.val + Round.bB q h.val) ∧
        env kk1Reg = valOfNat (Depth.kk q + 1))
      (fun _ env' => env' dst = valOfIrredTable q)
      (fun _ => costBuildIrredTable q) := by
  unfold progBuildIrredTable
  set rH := base; set rQ := base + 1; set rM := base + 2; set rOut := base + 3; set sub := base + 4
  set kk1 := Depth.kk q + 1
  set qf : Fin kk1 → ℕ := fun h => Round.uB q h.val + Round.bB q h.val
  set mf : Fin kk1 → Val := fun h => valOfNat (CompilerMath.minIrredMask (qf h))
  have hkk1_le : kk1 ≤ q + 1 := kk_succ_le q
  have hkk1_sz : kk1.size ≤ q + 1 := le_trans (nat_size_le_self kk1) hkk1_le
  have hqArr_bl : (valOfFinVec valOfNat qf).bitLen ≤ 1 + (q + 1) * (q + 3) := by
    have hent : ∀ h : Fin kk1, (valOfNat (qf h)).bitLen ≤ q + 2 := fun h => by
      have h1 : qf h ≤ q := uB_add_bB_le_l hq h.isLt
      have h2 := nat_size_le_self (qf h)
      simp only [bitLen_valOfNat]; omega
    have h1 := bitLen_valOfFinVec_le hent
    rw [show 1 + (q + 2) = q + 3 by omega] at h1
    have h2 := Nat.mul_le_mul_right (q + 3) hkk1_le
    omega
  have hmf_bl : ∀ h : Fin kk1, (mf h).bitLen ≤ q + 3 := fun h => by
    have hpos : 1 ≤ qf h := Nat.pos_of_ne_zero (Round.qW_ne_zero hq h.isLt)
    have hle : qf h ≤ q := uB_add_bB_le_l hq h.isLt
    have hsz := minIrredMask_size hpos
    simp only [mf, bitLen_valOfNat, hsz]; omega
  have hneQ : ∀ r, InBlock r base 26 → qArrReg ≠ r := fun r hr => outBlock_ne_inBlock hqArr_out hr
  have hneK : ∀ r, InBlock r base 26 → kk1Reg ≠ r := fun r hr => outBlock_ne_inBlock hkk1_out hr
  let Inv : ℕ → (ℕ → Val) → Prop := fun i env =>
    env qArrReg = valOfFinVec valOfNat qf ∧
    ∃ hi : i ≤ kk1, env rOut = partialRow mf i hi
  let B_body : ℕ := 1 + (2 * (q + 2) ^ 2 + 2 * q + 10) +
    (1 + costFindIrredMask q + (2 * (q + 2) ^ 2 + 2 * q + 20))
  have hBody : ∀ i, i < kk1 →
      DetSpec (.assign rQ (.get (.var qArrReg) (.var rH)) ;;
        progFindIrredMask rQ rM sub ;;
        .assign rOut (.push (.var rOut) (.var rM)))
        (fun env => Inv i env ∧ env rH = valOfNat i ∧ env kk1Reg = valOfNat kk1)
        (fun _ env' => Inv (i + 1) env')
        (fun _ => B_body) := by
    intro i hi
    have hqH_pos : 1 ≤ qf ⟨i, hi⟩ := Nat.pos_of_ne_zero (Round.qW_ne_zero hq hi)
    have hqH_le : qf ⟨i, hi⟩ ≤ q := uB_add_bB_le_l hq hi
    have hisz : i.size ≤ q + 1 := le_trans (nat_size_le_self i) (by omega)
    refine detSpec_step_assign (B₁ := 2 * (q + 2) ^ 2 + 2 * q + 10)
      (Mid := fun e => e qArrReg = valOfFinVec valOfNat qf ∧
        e rOut = partialRow mf i (le_of_lt hi) ∧ e rQ = valOfNat (qf ⟨i, hi⟩)) ?_ ?_
    · intro env ⟨⟨hQ, _, hOut⟩, hH, _⟩
      obtain ⟨hv, hc⟩ := evalExpr_get_valOfFinVec valOfNat qf env (.var qArrReg) (.var rH) hi hQ hH
      refine ⟨⟨by rw [envSet_ne _ (hneQ rQ ⟨by omega, by omega⟩), hQ],
        by rw [envSet_ne _ (by omega), hOut], by rw [envSet_self, hv]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, hQ, hH, bitLen_valOfNat]; nlinarith
    · refine detSpec_step
        (detSpec_weaken (progFindIrredMask_spec rQ rM sub (qf ⟨i, hi⟩) hqH_pos)
          (fun _ h => h.2.2) (fun _ _ _ hp _ => hp) (fun _ _ => costFindIrredMask_mono hqH_le))
        (Mid := fun e => e qArrReg = valOfFinVec valOfNat qf ∧
          e rOut = partialRow mf i (le_of_lt hi) ∧ e rM = mf ⟨i, hi⟩) ?_ ?_
      · intro e e₁ ⟨hQ, hOut, _⟩ hM hfr
        have hno : ∀ r, r ≠ rM → ¬ InBlock r sub 22 → r ∉ (progFindIrredMask rQ rM sub).mods := by
          intro r h1 h2 hm
          rcases progFindIrredMask_mods rQ rM sub r hm with rfl | hb
          · exact h1 rfl
          · exact h2 hb
        exact ⟨by rw [hfr _ (hno _ (hneQ rM ⟨by omega, by omega⟩) (fun ⟨a, b⟩ =>
            hneQ qArrReg ⟨by omega, by omega⟩ rfl))]; exact hQ,
          by rw [hfr _ (hno _ (by omega) (fun ⟨a, _⟩ => by omega))]; exact hOut, hM⟩
      · refine detSpec_last_assign (B := 2 * (q + 2) ^ 2 + 2 * q + 20) ?_
        intro e ⟨hQ, hOut, hM⟩
        obtain ⟨hv, hc⟩ := evalExpr_push_partialRow mf hi e (.var rOut) (.var rM) hOut hM
        have hpo := bitLen_partialRow_le mf i (le_of_lt hi) hmf_bl
        have hm_bl := hmf_bl ⟨i, hi⟩
        have hpo2 : (partialRow mf i (le_of_lt hi)).bitLen ≤ 1 + (q + 1) * (q + 4) := by
          rw [show 1 + (q + 3) = q + 4 by omega] at hpo
          have := Nat.mul_le_mul_right (q + 4) (show i ≤ q + 1 by omega); omega
        refine ⟨⟨by rw [envSet_ne _ (hneQ rOut ⟨by omega, by omega⟩), hQ], Nat.succ_le_of_lt hi,
          by rw [envSet_self, hv]⟩, ?_⟩
        rw [hc]; simp only [evalExpr, hOut, hM]; nlinarith
  have hFor := detSpec_for rH kk1Reg kk1 _ Inv B_body
    (hneK rH ⟨le_rfl, by omega⟩).symm
    (by
      intro hm
      simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3
      · omega
      · rcases progFindIrredMask_mods rQ rM sub rH h2 with h | ⟨ha, _⟩ <;> omega
      · omega)
    (by
      intro hm
      simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3
      · exact hneK rQ ⟨by omega, by omega⟩ h1
      · rcases progFindIrredMask_mods rQ rM sub kk1Reg h2 with h | ⟨ha, hb⟩
        · exact hneK rM ⟨by omega, by omega⟩ h
        · exact hneK kk1Reg ⟨by omega, by omega⟩ rfl
      · exact hneK rOut ⟨by omega, by omega⟩ h3)
    (fun i env v ⟨hQ, hi, hOut⟩ => ⟨by rw [envSet_ne _ (hneQ rH ⟨le_rfl, by omega⟩), hQ], hi,
      by rw [envSet_ne _ (by omega), hOut]⟩)
    hBody
  have hOut_bl : (valOfIrredTable q).bitLen ≤ 1 + (q + 1) * (q + 4) := bitLen_valOfIrredTable_le hq
  have hAll : DetSpec (.assign rOut .emptyArr ;;
      progFor rH kk1Reg (
        .assign rQ (.get (.var qArrReg) (.var rH)) ;;
        progFindIrredMask rQ rM sub ;;
        .assign rOut (.push (.var rOut) (.var rM))) ;;
      .assign dst (.var rOut))
      (fun env => env qArrReg = valOfFinVec valOfNat qf ∧ env kk1Reg = valOfNat kk1)
      (fun _ env' => env' dst = valOfIrredTable q)
      (fun _ => 1 + 1 + (1 + (1 + 2 + (kk1 * ((5 * kk1.size + 17) + (1 + B_body + (2 * kk1.size + 10))) +
        (5 * kk1.size + 17))) + (2 * (q + 2) ^ 2 + 10))) := by
    refine detSpec_step_assign (B₁ := 1)
      (Mid := fun e => Inv 0 e ∧ e kk1Reg = valOfNat kk1) ?_ ?_
    · intro env ⟨hQ, hK⟩
      refine ⟨⟨⟨by rw [envSet_ne _ (hneQ rOut ⟨by omega, by omega⟩), hQ], Nat.zero_le _,
        by rw [envSet_self]; exact (partialRow_zero mf).symm⟩,
        by rw [envSet_ne _ (hneK rOut ⟨by omega, by omega⟩), hK]⟩, by simp [evalExpr]⟩
    · refine detSpec_step hFor (Mid := fun e => e rOut = valOfIrredTable q) ?_ ?_
      · intro _ e₁ _ ⟨⟨_, _, hOut⟩, _, _⟩ _
        rw [hOut]; exact partialRow_valOfFinVec valOfNat (fun h : Fin kk1 =>
          CompilerMath.minIrredMask (qf h))
      · refine detSpec_last_assign (B := 2 * (q + 2) ^ 2 + 10) ?_
        intro e hOut
        refine ⟨by rw [envSet_self]; simp [evalExpr, hOut], ?_⟩
        simp only [evalExpr, hOut]; nlinarith only [hOut_bl]
  refine detSpec_weaken_const hAll ?_
  unfold costBuildIrredTable
  have hstep_le : (5 * kk1.size + 17) + (1 + B_body + (2 * kk1.size + 10)) ≤
      costFindIrredMask q + 50 * (q + 2) ^ 2 := by
    dsimp only [B_body]; nlinarith
  have hmul := Nat.mul_le_mul hkk1_le hstep_le
  nlinarith

/-- Deterministic array concatenation: appends all elements of `srcReg` onto the end of `dstReg`.
Uses 3 scratch registers `[base, base + 3)`. -/
def progAppendArr (srcReg dstReg base : ℕ) : DetProg :=
  let rI := base
  let rLen := base + 1
  let rElm := base + 2
  .assign rLen (.len (.var srcReg)) ;;
  progFor rI rLen (
    .assign rElm (.get (.var srcReg) (.var rI)) ;;
    .assign dstReg (.push (.var dstReg) (.var rElm))
  )

lemma progAppendArr_mods (srcReg dstReg base : ℕ) :
    ∀ r ∈ (progAppendArr srcReg dstReg base).mods, r = dstReg ∨ InBlock r base 3 := by
  intro r hr
  simp only [progAppendArr, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Polynomial bit-cost upper bound for `progAppendArr`. -/
def costAppendArr (n B_src B_dst B_elm : ℕ) : ℕ :=
  2 * B_src + (n + 1) * (2 * B_src + 2 * B_dst + 2 * n * (B_elm + 2) + 4 * B_elm + 20 * (n + 2)) + 60

theorem progAppendArr_spec (srcReg dstReg base : ℕ)
    (xs ys : List Val) (B_src B_dst B_elm : ℕ)
    (hsrc_ne_dst : srcReg ≠ dstReg)
    (hsrc_out : OutBlock srcReg base 3) (hdst_out : OutBlock dstReg base 3)
    (hBsrc : (Val.arr xs).bitLen ≤ B_src) (hBdst : (Val.arr ys).bitLen ≤ B_dst)
    (hBelm : ∀ x ∈ xs, x.bitLen ≤ B_elm) :
    DetSpec (progAppendArr srcReg dstReg base)
      (fun env => env srcReg = Val.arr xs ∧ env dstReg = Val.arr ys)
      (fun _ env' => env' dstReg = Val.arr (ys ++ xs))
      (fun _ => costAppendArr xs.length B_src B_dst B_elm) := by
  unfold progAppendArr
  set rI := base; set rLen := base + 1; set rElm := base + 2
  set n := xs.length
  have hnsz : n.size ≤ n := nat_size_le_self n
  have hneS : ∀ r, InBlock r base 3 → srcReg ≠ r := fun r hr => outBlock_ne_inBlock hsrc_out hr
  have hneD : ∀ r, InBlock r base 3 → dstReg ≠ r := fun r hr => outBlock_ne_inBlock hdst_out hr
  have hsum_le : ∀ (l : List Val), (∀ v ∈ l, 1 + v.bitLen ≤ B_elm + 1) →
      (l.map (fun v => 1 + v.bitLen)).sum ≤ l.length * (B_elm + 1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hle
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hle a List.mem_cons_self
      have ht := ih (fun v hv => hle v (List.mem_cons_of_mem a hv))
      nlinarith
  have htake_bl : ∀ i ≤ n, (Val.arr (ys ++ xs.take i)).bitLen ≤ B_dst + i * (B_elm + 1) := by
    intro i hi
    have h1 : (Val.arr (ys ++ xs.take i)).bitLen =
        (Val.arr ys).bitLen + ((xs.take i).map (fun v => 1 + v.bitLen)).sum := by
      simp [Val.bitLen_arr, List.map_append, List.sum_append, add_assoc]
    have h2 : ((xs.take i).map (fun v => 1 + v.bitLen)).sum ≤ i * (B_elm + 1) := by
      have hlen : (xs.take i).length = i := List.length_take_of_le hi
      have h3 := hsum_le (xs.take i) (fun v hv => by have := hBelm v (List.mem_of_mem_take hv); omega)
      rwa [hlen] at h3
    omega
  let Inv : ℕ → (ℕ → Val) → Prop := fun i env =>
    env srcReg = Val.arr xs ∧ env dstReg = Val.arr (ys ++ xs.take i)
  let B_body : ℕ := 1 + (2 * B_src + 2 * n + 6) + (2 * B_dst + 2 * n * (B_elm + 1) + 2 * B_elm)
  have hBody : ∀ i, i < n →
      DetSpec (.assign rElm (.get (.var srcReg) (.var rI)) ;;
        .assign dstReg (.push (.var dstReg) (.var rElm)))
        (fun env => Inv i env ∧ env rI = valOfNat i ∧ env rLen = valOfNat n)
        (fun _ env' => Inv (i + 1) env')
        (fun _ => B_body) := by
    intro i hi
    have hisz : i.size ≤ n := le_trans (nat_size_le_self i) (le_of_lt hi)
    have hget_eq : xs.getD i (.int 0) = xs[i] := List.getD_eq_getElem xs (.int 0) hi
    have hel_bl : xs[i].bitLen ≤ B_elm := hBelm xs[i] (List.getElem_mem hi)
    refine detSpec_step_assign (B₁ := 2 * B_src + 2 * n + 6)
      (Mid := fun e => e srcReg = Val.arr xs ∧ e dstReg = Val.arr (ys ++ xs.take i) ∧ e rElm = xs[i])
      ?_ ?_
    · intro env ⟨⟨hS, hD⟩, hI, _⟩
      obtain ⟨hv, hc⟩ := evalExpr_get_arr env (.var srcReg) (.var rI) xs i hS hI
      rw [hget_eq] at hv
      refine ⟨⟨by rw [envSet_ne _ (hneS rElm ⟨by omega, by omega⟩), hS],
        by rw [envSet_ne _ (hneD rElm ⟨by omega, by omega⟩), hD], by rw [envSet_self, hv]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, hS, hI, bitLen_valOfNat]; omega
    · refine detSpec_last_assign (B := 2 * B_dst + 2 * n * (B_elm + 1) + 2 * B_elm) ?_
      intro e ⟨hS, hD, hE⟩
      obtain ⟨hv, hc⟩ := evalExpr_push_arr e (.var dstReg) (.var rElm) (ys ++ xs.take i) hD
      have htake_succ : (ys ++ xs.take i) ++ [xs[i]] = ys ++ xs.take (i + 1) := by
        rw [List.append_assoc, List.take_succ_eq_append_getElem hi]
      have hbl := htake_bl i (le_of_lt hi)
      have hiB : i * (B_elm + 1) ≤ n * (B_elm + 1) := Nat.mul_le_mul_right _ (le_of_lt hi)
      refine ⟨⟨by rw [envSet_ne _ hsrc_ne_dst, hS], by
        rw [envSet_self, hv]; simp only [evalExpr, hE, htake_succ]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, hD, hE]; linarith
  have hFor := detSpec_for rI rLen n _ Inv B_body (by omega)
    (by
      simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton]
      intro h
      rcases h with h | h
      · omega
      · exact hneD rI ⟨le_rfl, by omega⟩ h.symm)
    (by
      simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton]
      intro h
      rcases h with h | h
      · omega
      · exact hneD rLen ⟨by omega, by omega⟩ h.symm)
    (fun i env v ⟨hS, hD⟩ => ⟨by rw [envSet_ne _ (hneS rI ⟨le_rfl, by omega⟩), hS],
      by rw [envSet_ne _ (hneD rI ⟨le_rfl, by omega⟩), hD]⟩)
    hBody
  have hAll : DetSpec (.assign rLen (.len (.var srcReg)) ;;
      progFor rI rLen (
        .assign rElm (.get (.var srcReg) (.var rI)) ;;
        .assign dstReg (.push (.var dstReg) (.var rElm))))
      (fun env => env srcReg = Val.arr xs ∧ env dstReg = Val.arr ys)
      (fun _ env' => env' dstReg = Val.arr (ys ++ xs))
      (fun _ => 1 + 2 * B_src + (1 + 2 + (n * ((5 * n.size + 17) + (1 + B_body + (2 * n.size + 10))) +
        (5 * n.size + 17)))) := by
    refine detSpec_step_assign (B₁ := 2 * B_src)
      (Mid := fun e => Inv 0 e ∧ e rLen = valOfNat n) ?_ ?_
    · intro env ⟨hS, hD⟩
      obtain ⟨hv, hc⟩ := evalExpr_len_arr env (.var srcReg) xs hS
      refine ⟨⟨⟨by rw [envSet_ne _ (hneS rLen ⟨by omega, by omega⟩), hS],
        by rw [envSet_ne _ (hneD rLen ⟨by omega, by omega⟩), hD]; simp⟩,
        by rw [envSet_self, hv]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, hS]; omega
    · refine detSpec_weaken hFor (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro _ e' _ ⟨⟨_, hD⟩, _, _⟩ _
      simpa [n] using hD
  refine detSpec_weaken_const hAll ?_
  unfold costAppendArr
  have hstep : (5 * n.size + 17) + (1 + B_body + (2 * n.size + 10)) ≤
      2 * B_src + 2 * B_dst + 2 * n * (B_elm + 2) + 4 * B_elm + 20 * (n + 2) := by
    dsimp only [B_body]
    have h1 : 2 * n * (B_elm + 1) ≤ 2 * n * (B_elm + 2) := Nat.mul_le_mul_left (2 * n) (by omega)
    linarith only [hnsz, h1]
  have hmul := Nat.mul_le_mul_left n hstep
  have hrem : 1 + 2 * B_src + (1 + 2 + (5 * n.size + 17)) ≤
      2 * B_src + (2 * B_src + 2 * B_dst + 2 * n * (B_elm + 2) + 4 * B_elm + 20 * (n + 2)) + 60 := by
    omega
  have hns : (n + 1) * (2 * B_src + 2 * B_dst + 2 * n * (B_elm + 2) + 4 * B_elm + 20 * (n + 2)) =
      n * (2 * B_src + 2 * B_dst + 2 * n * (B_elm + 2) + 4 * B_elm + 20 * (n + 2)) +
      (2 * B_src + 2 * B_dst + 2 * n * (B_elm + 2) + 4 * B_elm + 20 * (n + 2)) := by ring
  omega

/-- Deterministic extraction and absolute-envelope verification of all `R * R` scaled child
blocks `extractScaledCellD M i j sh` in row-major order `(i, j)`.
Writes the flat array of `R * R` child `DyadicMat N`s into `outChildsReg` and a boolean flag
into `outOkReg` (`1` iff every child satisfies `‖C‖ ≤ aS q h ∧ tau N C ≤ tauS q h`).
Uses 60 scratch registers `[base, base + 60)`. -/
def progExtractAndCheckChilds (qReg hReg mReg rReg nReg shReg outChildsReg outOkReg base : ℕ) :
    DetProg :=
  let rI := base
  let rJ := base + 1
  let rCell := base + 2
  let rCok := base + 3
  let rAllOk := base + 4
  let rArr := base + 5
  let sub := base + 6
  .assign rAllOk (.const 1) ;;
  .assign rArr .emptyArr ;;
  progFor rI rReg (
    progFor rJ rReg (
      progExtractScaledCell mReg rReg nReg rI rJ shReg rCell sub ;;
      progChildEnvTest qReg hReg rCell rCok sub ;;
      .assign rAllOk (.mul (.var rAllOk) (.var rCok)) ;;
      .assign rArr (.push (.var rArr) (.var rCell))
    )
  ) ;;
  .assign outChildsReg (.var rArr) ;;
  .assign outOkReg (.var rAllOk)

lemma progExtractAndCheckChilds_mods
    (qReg hReg mReg rReg nReg shReg outChildsReg outOkReg base : ℕ) :
    ∀ r ∈ (progExtractAndCheckChilds qReg hReg mReg rReg nReg shReg outChildsReg outOkReg base).mods,
      r = outChildsReg ∨ r = outOkReg ∨ InBlock r base 60 := by
  intro r hr
  simp only [progExtractAndCheckChilds, progFor_mods, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | (rfl | rfl | he | hc | rfl | rfl) | rfl | rfl
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rcases progExtractScaledCell_mods _ _ _ _ _ _ _ _ r he with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rcases progChildEnvTest_mods _ _ _ _ _ r hc with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- Polynomial bit-cost upper bound for `progExtractAndCheckChilds`. -/
def costExtractAndCheckChilds (q R N b sh : ℕ) : ℕ :=
  (R + 1) ^ 2 * (costExtractScaledCell R N b sh + costChildEnvTest N (b + sh) q +
    50 * (R * N + 1) ^ 2 * (b + sh + 10) + 200) + 200

private lemma costExtractScaledCell_mono_b {R N b₁ b₂ sh : ℕ} (hb : b₁ ≤ b₂) :
    costExtractScaledCell R N b₁ sh ≤ costExtractScaledCell R N b₂ sh := by
  unfold costExtractScaledCell
  have h1 := Nat.mul_le_mul_left (600 * (N + 1) ^ 2 * (R * N + 1))
    (show b₁ + sh + R + N + 10 ≤ b₂ + sh + R + N + 10 by omega)
  have h2 := Nat.mul_le_mul_left (200 * (N + 1) * (R * N + 1) ^ 2)
    (show b₁ + 10 ≤ b₂ + 10 by omega)
  omega

theorem progExtractAndCheckChilds_spec
    (qReg hReg mReg rReg nReg shReg outChildsReg outOkReg base q h R N b sh : ℕ)
    (hq : 4095 ≤ q) (hh : h ≤ Depth.kk q + 1) (hR : 0 < R) (hN : 0 < N)
    (M : DyadicMat (R * N)) (hMb : M.maxBitLen ≤ b)
    (hq_out : OutBlock qReg base 60) (hh_out : OutBlock hReg base 60)
    (hm_out : OutBlock mReg base 60) (hr_out : OutBlock rReg base 60)
    (hn_out : OutBlock nReg base 60) (hsh_out : OutBlock shReg base 60)
    (hoc_out : OutBlock outChildsReg base 60) (hoc_ne_ok : outChildsReg ≠ outOkReg) :
    let childFn : Fin (R * R) → DyadicMat N := fun k =>
      extractScaledCellD M ⟨k.val / R, Nat.div_lt_of_lt_mul k.isLt⟩ ⟨k.val % R, Nat.mod_lt _ hR⟩ sh
    DetSpec (progExtractAndCheckChilds qReg hReg mReg rReg nReg shReg outChildsReg outOkReg base)
      (fun env => env qReg = valOfNat q ∧ env hReg = valOfNat h ∧ env mReg = valOfDyadicMat M ∧
        env rReg = valOfNat R ∧ env nReg = valOfNat N ∧ env shReg = valOfNat sh)
      (fun _ env' => env' outChildsReg = valOfFinVec valOfDyadicMat childFn ∧
        IsBoolFlag (env' outOkReg) (∀ i j : Fin R,
          let C := extractScaledCellD M i j sh
          ‖C.toMat‖ ≤ Round.aS q h ∧ Round.tau N C.toMat ≤ Round.tauS q h))
      (fun _ => costExtractAndCheckChilds q R N b sh) := by
  intro childFn
  unfold progExtractAndCheckChilds
  let rI := base; let rJ := base + 1; let rCell := base + 2; let rCok := base + 3
  let rAllOk := base + 4; let rArr := base + 5; let sub := base + 6
  have hRsz : R.size ≤ R := nat_size_le_self R
  have hne : ∀ reg, OutBlock reg base 60 → ∀ off < 60, reg ≠ base + off :=
    fun reg hout off hoff => outBlock_ne_inBlock hout ⟨by omega, by omega⟩
  let cellOK : Fin (R * R) → Prop := fun k =>
    ‖(childFn k).toMat‖ ≤ Round.aS q h ∧ Round.tau N (childFn k).toMat ≤ Round.tauS q h
  have hChild_eq : ∀ (i j : Fin R),
      childFn ⟨i.val * R + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right R i.isLt)⟩ = extractScaledCellD M i j sh := by
    intro i j
    dsimp only [childFn]
    have hdiv : (i.val * R + j.val) / R = i.val := by
      rw [Nat.mul_comm i.val R, Nat.mul_add_div hR, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (i.val * R + j.val) % R = j.val := by
      rw [Nat.mul_comm i.val R, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    congr 1 <;> apply Fin.ext <;> [exact hdiv; exact hmod]
  have hChild_b : ∀ k : Fin (R * R), (childFn k).maxBitLen ≤ b + sh := fun k =>
    le_trans (extractScaledCellD_maxBitLen_le M _ _ sh) (by omega)
  have hCell_bl_poly : ∀ k : Fin (R * R),
      (valOfDyadicMat (childFn k)).bitLen ≤ 3 * (N + 1) ^ 2 * (b + sh + 10) := fun k => by
    have h1 := bitLen_valOfDyadicMat_le (childFn k)
    have h2 : 3 * (childFn k).maxBitLen + 8 ≤ 3 * (b + sh) + 8 := by have := hChild_b k; omega
    have h3 := Nat.mul_le_mul_left N h2
    have h4 := Nat.mul_le_mul_left N (Nat.add_le_add_left h3 2)
    have h5 : 1 + N * (2 + N * (3 * (b + sh) + 8)) =
        1 + 2 * N + N ^ 2 * (3 * (b + sh) + 8) := by ring
    nlinarith only [h1, h4, h5]
  have hArr_bl : ∀ (cnt : ℕ) (hcnt : cnt ≤ R * R),
      (partialRow (fun k => valOfDyadicMat (childFn k)) cnt hcnt).bitLen ≤
        15 * (R * N + 1) ^ 2 * (b + sh + 10) := by
    intro cnt hcnt
    have h1 := bitLen_partialRow_le (fun k => valOfDyadicMat (childFn k)) cnt hcnt hCell_bl_poly
    have h2 : cnt * (1 + 3 * (N + 1) ^ 2 * (b + sh + 10)) ≤
        (R * R) * (1 + 3 * (N + 1) ^ 2 * (b + sh + 10)) := Nat.mul_le_mul_right _ hcnt
    have hRN2 : R * (N + 1) ≤ 2 * (R * N) := by nlinarith only [hN]
    have h4 : (R * (N + 1)) ^ 2 ≤ 4 * (R * N) ^ 2 := by nlinarith only [hRN2]
    have h5 : 1 + (R * R) * (1 + 3 * (N + 1) ^ 2 * (b + sh + 10)) =
        1 + R * R + 3 * (R * (N + 1)) ^ 2 * (b + sh + 10) := by ring
    have hRle : R ≤ R * N := Nat.le_mul_of_pos_right R hN
    have hRR : R * R ≤ (R * N) ^ 2 := by nlinarith only [hRle]
    have h6 : 3 * (R * (N + 1)) ^ 2 * (b + sh + 10) ≤ 12 * (R * N) ^ 2 * (b + sh + 10) :=
      Nat.mul_le_mul_right _ (by nlinarith only [h4])
    have h7 : 1 + (R * N) ^ 2 + 12 * (R * N) ^ 2 * (b + sh + 10) ≤
        15 * (R * N + 1) ^ 2 * (b + sh + 10) := by
      have hRN1 : 1 ≤ R * N := Nat.mul_pos hR hN
      have hsq : (R * N) ^ 2 ≤ (R * N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith only [hRN1, hsq]
    omega
  let Fix : (ℕ → Val) → Prop := fun env =>
    env qReg = valOfNat q ∧ env hReg = valOfNat h ∧ env mReg = valOfDyadicMat M ∧
    env rReg = valOfNat R ∧ env nReg = valOfNat N ∧ env shReg = valOfNat sh
  have hFix_set : ∀ env off, off < 60 → ∀ v, Fix env → Fix (envSet env (base + off) v) := by
    intro env off hoff v ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by rw [envSet_ne _ (hne qReg hq_out off hoff), h1],
      by rw [envSet_ne _ (hne hReg hh_out off hoff), h2],
      by rw [envSet_ne _ (hne mReg hm_out off hoff), h3],
      by rw [envSet_ne _ (hne rReg hr_out off hoff), h4],
      by rw [envSet_ne _ (hne nReg hn_out off hoff), h5],
      by rw [envSet_ne _ (hne shReg hsh_out off hoff), h6]⟩
  have hFix_sub : ∀ {s : DetProg} (hmods : ∀ r ∈ s.mods, InBlock r base 60),
      ∀ env env', Fix env → (∀ r ∉ s.mods, env' r = env r) → Fix env' := by
    intro s hmods env env' ⟨h1, h2, h3, h4, h5, h6⟩ hfr
    have hno : ∀ reg, OutBlock reg base 60 → reg ∉ s.mods := fun reg ho hm =>
      outBlock_ne_inBlock ho (hmods reg hm) rfl
    exact ⟨by rw [hfr _ (hno _ hq_out), h1], by rw [hfr _ (hno _ hh_out), h2],
      by rw [hfr _ (hno _ hm_out), h3], by rw [hfr _ (hno _ hr_out), h4],
      by rw [hfr _ (hno _ hn_out), h5], by rw [hfr _ (hno _ hsh_out), h6]⟩
  let OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    Fix env ∧ ∃ hi : i * R ≤ R * R,
      env rArr = partialRow (fun k => valOfDyadicMat (childFn k)) (i * R) hi ∧
      IsBoolFlag (env rAllOk) (∀ k : Fin (R * R), k.val < i * R → cellOK k)
  let B_push : ℕ := 38 * (R * N + 1) ^ 2 * (b + sh + 10)
  let B_j : ℕ := 1 + costExtractScaledCell R N b sh +
    (1 + costChildEnvTest N (b + sh) q + (1 + 20 + B_push))
  let innerBody : DetProg :=
    progExtractScaledCell mReg rReg nReg rI rJ shReg rCell sub ;;
    progChildEnvTest qReg hReg rCell rCok sub ;;
    .assign rAllOk (.mul (.var rAllOk) (.var rCok)) ;;
    .assign rArr (.push (.var rArr) (.var rCell))
  have hInner_mods : ∀ r ∈ innerBody.mods, InBlock r base 60 ∧ r ≠ rI ∧ r ≠ rJ := by
    intro r hr
    simp only [innerBody, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
    rcases hr with he | hc | rfl | rfl
    · rcases progExtractScaledCell_mods _ _ _ _ _ _ _ _ r he with rfl | ⟨ha, hb⟩ <;>
        exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · rcases progChildEnvTest_mods _ _ _ _ _ r hc with rfl | ⟨ha, hb⟩ <;>
        exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have hOuter : ∀ i, i < R →
      DetSpec (progFor rJ rReg innerBody)
        (fun env => OuterInv i env ∧ env rI = valOfNat i ∧ env rReg = valOfNat R)
        (fun _ env' => OuterInv (i + 1) env')
        (fun _ => 1 + 2 + (R * ((5 * R.size + 17) + (1 + B_j + (2 * R.size + 10))) +
          (5 * R.size + 17))) := by
    intro i hi
    let InnerInv : ℕ → (ℕ → Val) → Prop := fun j env =>
      Fix env ∧ env rI = valOfNat i ∧ ∃ hcnt : i * R + j ≤ R * R,
        env rArr = partialRow (fun k => valOfDyadicMat (childFn k)) (i * R + j) hcnt ∧
        IsBoolFlag (env rAllOk) (∀ k : Fin (R * R), k.val < i * R + j → cellOK k)
    have hInnerBody : ∀ j, j < R →
        DetSpec innerBody
          (fun env => InnerInv j env ∧ env rJ = valOfNat j ∧ env rReg = valOfNat R)
          (fun _ env' => InnerInv (j + 1) env')
          (fun _ => B_j) := by
      intro j hj
      have hk_lt : i * R + j < R * R :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right R hi)
      let kIdx : Fin (R * R) := ⟨i * R + j, hk_lt⟩
      have hC_eq : extractScaledCellD M ⟨i, hi⟩ ⟨j, hj⟩ sh = childFn kIdx :=
        (hChild_eq ⟨i, hi⟩ ⟨j, hj⟩).symm
      have hC_b : (childFn kIdx).maxBitLen ≤ b + sh := hChild_b kIdx
      have hExt := detSpec_weaken_const
        (progExtractScaledCell_spec mReg rReg nReg rI rJ shReg rCell sub R N M ⟨i, hi⟩ ⟨j, hj⟩ sh
          (outBlock_sub hm_out (by omega)) (outBlock_sub hr_out (by omega))
          (outBlock_sub hn_out (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (outBlock_sub hsh_out (by omega)))
        (costExtractScaledCell_mono_b hMb)
      have hChk := detSpec_weaken_const
        (progChildEnvTest_spec qReg hReg rCell rCok sub q h N hq hh hN (childFn kIdx)
          (outBlock_sub hh_out (by omega)) (Or.inl (by omega)))
        (costChildEnvTest_mono_b hC_b)
      refine detSpec_step (detSpec_weaken hExt
          (fun e ⟨⟨hF, hI, _, _, _⟩, hJ, _⟩ => ⟨hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hI, hJ, hF.2.2.2.2.2⟩)
          (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
        (Mid := fun e => Fix e ∧ e rI = valOfNat i ∧
          e rArr = partialRow (fun k => valOfDyadicMat (childFn k)) (i * R + j) (le_of_lt hk_lt) ∧
          IsBoolFlag (e rAllOk) (∀ k : Fin (R * R), k.val < i * R + j → cellOK k) ∧
          e rCell = valOfDyadicMat (childFn kIdx)) ?_ ?_
      · intro e e₁ ⟨⟨hF, hI, _, hArr, hOk⟩, _, _⟩ hCell hfr
        have hmods1 : ∀ r ∈ (progExtractScaledCell mReg rReg nReg rI rJ shReg rCell sub).mods,
            InBlock r base 60 := fun r hr => by
          rcases progExtractScaledCell_mods _ _ _ _ _ _ _ _ r hr with rfl | ⟨ha, hb⟩ <;>
            exact ⟨by omega, by omega⟩
        have hno1 : ∀ r, r ≠ rCell → ¬ InBlock r sub 14 →
            r ∉ (progExtractScaledCell mReg rReg nReg rI rJ shReg rCell sub).mods := by
          intro r h1 h2 hm
          rcases progExtractScaledCell_mods _ _ _ _ _ _ _ _ r hm with rfl | hb
          · exact h1 rfl
          · exact h2 hb
        exact ⟨hFix_sub hmods1 e e₁ hF hfr,
          by rw [hfr rI (hno1 _ (by omega) (fun ⟨a, _⟩ => by omega)), hI],
          by rw [hfr rArr (hno1 _ (by omega) (fun ⟨a, _⟩ => by omega)), hArr],
          by rw [hfr rAllOk (hno1 _ (by omega) (fun ⟨a, _⟩ => by omega))]; exact hOk,
          by rw [hCell, hC_eq]⟩
      · refine detSpec_step (detSpec_weaken hChk
            (fun e ⟨hF, _, _, _, hCell⟩ => ⟨hF.1, hF.2.1, hCell⟩)
            (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
          (Mid := fun e => Fix e ∧ e rI = valOfNat i ∧
            e rArr = partialRow (fun k => valOfDyadicMat (childFn k)) (i * R + j) (le_of_lt hk_lt) ∧
            IsBoolFlag (e rAllOk) (∀ k : Fin (R * R), k.val < i * R + j → cellOK k) ∧
            e rCell = valOfDyadicMat (childFn kIdx) ∧
            IsBoolFlag (e rCok) (cellOK kIdx)) ?_ ?_
        · intro e e₁ ⟨hF, hI, hArr, hOk, hCell⟩ hCok hfr
          have hmods2 : ∀ r ∈ (progChildEnvTest qReg hReg rCell rCok sub).mods,
              InBlock r base 60 := fun r hr => by
            rcases progChildEnvTest_mods _ _ _ _ _ r hr with rfl | ⟨ha, hb⟩ <;>
              exact ⟨by omega, by omega⟩
          have hno2 : ∀ r, r ≠ rCok → ¬ InBlock r sub 54 →
              r ∉ (progChildEnvTest qReg hReg rCell rCok sub).mods := by
            intro r h1 h2 hm
            rcases progChildEnvTest_mods _ _ _ _ _ r hm with rfl | hb
            · exact h1 rfl
            · exact h2 hb
          exact ⟨hFix_sub hmods2 e e₁ hF hfr,
            by rw [hfr rI (hno2 _ (by omega) (fun ⟨a, _⟩ => by omega)), hI],
            by rw [hfr rArr (hno2 _ (by omega) (fun ⟨a, _⟩ => by omega)), hArr],
            by rw [hfr rAllOk (hno2 _ (by omega) (fun ⟨a, _⟩ => by omega))]; exact hOk,
            by rw [hfr rCell (hno2 _ (by omega) (fun ⟨a, _⟩ => by omega)), hCell], hCok⟩
        · refine detSpec_step_assign (B₁ := 20)
            (Mid := fun e => Fix e ∧ e rI = valOfNat i ∧
              e rArr = partialRow (fun k => valOfDyadicMat (childFn k)) (i * R + j) (le_of_lt hk_lt) ∧
              e rCell = valOfDyadicMat (childFn kIdx) ∧
              IsBoolFlag (e rAllOk) (∀ k : Fin (R * R), k.val < i * R + (j + 1) → cellOK k)) ?_ ?_
          · intro e ⟨hF, hI, hArr, hOk, hCell, hCok⟩
            have hmul_flag : IsBoolFlag (evalExpr e (.mul (.var rAllOk) (.var rCok))).1
                (∀ k : Fin (R * R), k.val < i * R + (j + 1) → cellOK k) ∧
                (evalExpr e (.mul (.var rAllOk) (.var rCok))).2 ≤ 20 := by
              have hbl1 := hOk.bitLen_le; have hbl2 := hCok.bitLen_le
              rcases hOk.1 with h1 | h0 <;> rcases hCok.1 with hc1 | hc0
              · refine ⟨⟨Or.inl (by simp [evalExpr, h1, hc1]), ⟨fun _ k hk => ?_, fun _ => by simp [evalExpr, h1, hc1]⟩⟩, ?_⟩
                · by_cases hlt : k.val < i * R + j
                  · exact hOk.2.mp h1 k hlt
                  · have hkeq : k = kIdx := Fin.ext (by dsimp only [kIdx]; omega)
                    rw [hkeq]; exact hCok.2.mp hc1
                · simp only [evalExpr, h1, hc1, Val.bitLen_int, Int.natAbs_one, nat_size_one]; omega
              · refine ⟨⟨Or.inr (by simp [evalExpr, h1, hc0]), ⟨fun h => by simp [evalExpr, h1, hc0] at h,
                  fun hall => by
                    have hc := hCok.2.mpr (hall kIdx (by dsimp only [kIdx]; omega))
                    rw [hc0] at hc; cases hc⟩⟩, ?_⟩
                · simp only [evalExpr, h1, hc0, Val.bitLen_int, Int.natAbs_one, Int.natAbs_zero, nat_size_one, Nat.size_zero]; omega
              · refine ⟨⟨Or.inr (by simp [evalExpr, h0, hc1]), ⟨fun h => by simp [evalExpr, h0, hc1] at h,
                  fun hall => by
                    have ho := hOk.2.mpr (fun k hk => hall k (by omega))
                    rw [h0] at ho; cases ho⟩⟩, ?_⟩
                · simp only [evalExpr, h0, hc1, Val.bitLen_int, Int.natAbs_one, Int.natAbs_zero, nat_size_one, Nat.size_zero]; omega
              · refine ⟨⟨Or.inr (by simp [evalExpr, h0, hc0]), ⟨fun h => by simp [evalExpr, h0, hc0] at h,
                  fun hall => by
                    have hc := hCok.2.mpr (hall kIdx (by dsimp only [kIdx]; omega))
                    rw [hc0] at hc; cases hc⟩⟩, ?_⟩
                · simp only [evalExpr, h0, hc0, Val.bitLen_int, Int.natAbs_zero, Nat.size_zero]; omega
            refine ⟨⟨hFix_set e 4 (by omega) _ hF,
              by rw [envSet_ne _ (by omega), hI],
              by rw [envSet_ne _ (by omega), hArr],
              by rw [envSet_ne _ (by omega), hCell],
              by rw [envSet_self]; exact hmul_flag.1⟩, hmul_flag.2⟩
          · refine detSpec_last_assign (B := B_push) ?_
            intro e ⟨hF, hI, hArr, hCell, hOk⟩
            obtain ⟨hv, hc⟩ := evalExpr_push_partialRow (fun k => valOfDyadicMat (childFn k))
              hk_lt e (.var rArr) (.var rCell) hArr hCell
            have hbl_arr := hArr_bl (i * R + j) (le_of_lt hk_lt)
            have hbl_cell := hCell_bl_poly kIdx
            have hRN1 : (N + 1) ^ 2 ≤ (R * N + 1) ^ 2 := by
              have h1 : N ≤ R * N := Nat.le_mul_of_pos_left N hR; nlinarith only [h1]
            have hbl_cell' : (valOfDyadicMat (childFn kIdx)).bitLen ≤
                3 * (R * N + 1) ^ 2 * (b + sh + 10) :=
              le_trans hbl_cell (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hRN1))
            have hArr_eq : ∀ (a c : ℕ) (hac : a = c) (ha : a ≤ R * R) (hc' : c ≤ R * R),
                partialRow (fun k => valOfDyadicMat (childFn k)) a ha =
                partialRow (fun k => valOfDyadicMat (childFn k)) c hc' := by
              rintro a c rfl _ _; rfl
            refine ⟨⟨hFix_set e 5 (by omega) _ hF,
              by rw [envSet_ne _ (by omega), hI],
              show i * R + (j + 1) ≤ R * R by omega,
              by rw [envSet_self, hv, hArr_eq (i * R + j + 1) (i * R + (j + 1)) (by omega)],
              by rw [envSet_ne _ (by omega)]; exact hOk⟩, ?_⟩
            dsimp only [kIdx] at hbl_cell'
            rw [hc]; simp only [evalExpr, hArr, hCell, B_push]; linarith only [hbl_arr, hbl_cell']
    have hForJ := detSpec_for rJ rReg R innerBody InnerInv B_j
      (hne rReg hr_out 1 (by omega)).symm
      (fun hm => (hInner_mods rJ hm).2.2 rfl)
      (fun hm => outBlock_ne_inBlock hr_out (hInner_mods rReg hm).1 rfl)
      (fun j env v ⟨hF, hI, hcnt, hArr, hOk⟩ =>
        ⟨hFix_set env 1 (by omega) v hF, by rw [envSet_ne _ (by omega), hI], hcnt,
         by rw [envSet_ne _ (by omega), hArr], by rw [envSet_ne _ (by omega)]; exact hOk⟩)
      hInnerBody
    refine detSpec_weaken hForJ ?_ ?_ (fun _ _ => le_rfl)
    · intro env ⟨⟨hF, hi', hArr, hOk⟩, hI, hR'⟩
      exact ⟨⟨hF, hI, by omega, by simpa using hArr, by simpa using hOk⟩, hR'⟩
    · intro _ e' _ ⟨⟨hF, _, hcnt, hArr, hOk⟩, _, _⟩ _
      have heq : i * R + R = (i + 1) * R := by ring
      exact ⟨hF, by rw [← heq]; exact hcnt, by simpa [heq] using hArr, by simpa [heq] using hOk⟩
  let B_outer : ℕ := 1 + 2 + (R * ((5 * R.size + 17) + (1 + B_j + (2 * R.size + 10))) + (5 * R.size + 17))
  have hForI := detSpec_for rI rReg R (progFor rJ rReg innerBody) OuterInv B_outer
    (hne rReg hr_out 0 (by omega)).symm
    (by
      intro hm; rw [progFor_mods] at hm; simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with h | h
      · omega
      · exact (hInner_mods rI h).2.1 rfl)
    (by
      intro hm; rw [progFor_mods] at hm; simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact hne rReg hr_out 1 (by omega) h
      · exact outBlock_ne_inBlock hr_out (hInner_mods rReg h).1 rfl)
    (fun i env v ⟨hF, hi', hArr, hOk⟩ =>
      ⟨hFix_set env 0 (by omega) v hF, hi',
       by rw [envSet_ne _ (by omega), hArr], by rw [envSet_ne _ (by omega)]; exact hOk⟩)
    hOuter
  have hAll : DetSpec (.assign rAllOk (.const 1) ;;
      .assign rArr .emptyArr ;;
      progFor rI rReg (progFor rJ rReg innerBody) ;;
      .assign outChildsReg (.var rArr) ;;
      .assign outOkReg (.var rAllOk))
      (fun env => env qReg = valOfNat q ∧ env hReg = valOfNat h ∧ env mReg = valOfDyadicMat M ∧
        env rReg = valOfNat R ∧ env nReg = valOfNat N ∧ env shReg = valOfNat sh)
      (fun _ env' => env' outChildsReg = valOfFinVec valOfDyadicMat childFn ∧
        IsBoolFlag (env' outOkReg) (∀ i j : Fin R,
          let C := extractScaledCellD M i j sh
          ‖C.toMat‖ ≤ Round.aS q h ∧ Round.tau N C.toMat ≤ Round.tauS q h))
      (fun _ => 1 + 3 + (1 + 1 + (1 + (1 + 2 + (R * ((5 * R.size + 17) + (1 + B_outer + (2 * R.size + 10))) +
        (5 * R.size + 17))) + (1 + 15 * (R * N + 1) ^ 2 * (b + sh + 10) + 3)))) := by
    refine detSpec_step_assign (B₁ := 3)
      (Mid := fun e => Fix e ∧ e rAllOk = .int 1) ?_ ?_
    · intro env hF
      refine ⟨⟨hFix_set env 4 (by omega) _ hF, by rw [envSet_self]; rfl⟩,
        by simp [evalExpr, nat_size_one]⟩
    · refine detSpec_step_assign (B₁ := 1)
        (Mid := fun e => OuterInv 0 e ∧ e rReg = valOfNat R) ?_ ?_
      · intro env ⟨hF, hOk1⟩
        have hArr0 : ∀ (a : ℕ) (ha : a = 0) (hle : a ≤ R * R),
            Val.arr [] = partialRow (fun k => valOfDyadicMat (childFn k)) a hle := by
          rintro _ rfl _; exact (partialRow_zero _).symm
        refine ⟨⟨⟨hFix_set env 5 (by omega) _ hF, by simp,
          by rw [envSet_self]; exact hArr0 (0 * R) (zero_mul R) (by simp),
          by rw [envSet_ne _ (by omega), hOk1]
             exact ⟨Or.inl rfl, ⟨fun _ k hk => by simp at hk, fun _ => rfl⟩⟩⟩,
          by rw [envSet_ne _ (hne rReg hr_out 5 (by omega))]; exact hF.2.2.2.1⟩,
          by simp [evalExpr]⟩
      · refine detSpec_step hForI
          (Mid := fun e => e rArr = valOfFinVec valOfDyadicMat childFn ∧
            IsBoolFlag (e rAllOk) (∀ i j : Fin R,
              let C := extractScaledCellD M i j sh
              ‖C.toMat‖ ≤ Round.aS q h ∧ Round.tau N C.toMat ≤ Round.tauS q h)) ?_ ?_
        · intro _ e₁ _ ⟨⟨_, _, hArr, hOk⟩, _, _⟩ _
          refine ⟨by rw [hArr]; exact partialRow_valOfFinVec valOfDyadicMat childFn, hOk.iff ?_⟩
          constructor
          · intro hall i j
            have hk_lt : i.val * R + j.val < R * R := by
              have h1 : (i.val + 1) * R ≤ R * R := Nat.mul_le_mul_right R i.isLt; nlinarith only [h1, j.isLt]
            have h1 := hall ⟨i.val * R + j.val, hk_lt⟩ hk_lt
            dsimp only [cellOK] at h1
            rw [hChild_eq i j] at h1
            exact h1
          · intro hall k _
            exact hall ⟨k.val / R, Nat.div_lt_of_lt_mul k.isLt⟩ ⟨k.val % R, Nat.mod_lt _ hR⟩
        · refine detSpec_step_assign (B₁ := 15 * (R * N + 1) ^ 2 * (b + sh + 10))
            (Mid := fun e => e outChildsReg = valOfFinVec valOfDyadicMat childFn ∧
              IsBoolFlag (e rAllOk) (∀ i j : Fin R,
                let C := extractScaledCellD M i j sh
                ‖C.toMat‖ ≤ Round.aS q h ∧ Round.tau N C.toMat ≤ Round.tauS q h)) ?_ ?_
          · intro e ⟨hArr, hOk⟩
            have hbl := hArr_bl (R * R) le_rfl
            have hpf : partialRow (fun k => valOfDyadicMat (childFn k)) (R * R) le_rfl =
                valOfFinVec valOfDyadicMat childFn := partialRow_valOfFinVec valOfDyadicMat childFn
            rw [hpf] at hbl
            refine ⟨⟨by rw [envSet_self]; exact hArr,
              by rw [envSet_ne _ (hne outChildsReg hoc_out 4 (by omega)).symm]; exact hOk⟩,
              by simp only [evalExpr, hArr]; exact hbl⟩
          · refine detSpec_last_assign (B := 3) ?_
            intro e ⟨hChilds, hOk⟩
            refine ⟨⟨by rw [envSet_ne _ hoc_ne_ok, hChilds],
              by rw [envSet_self]; simp only [evalExpr]; exact hOk⟩,
              by simp only [evalExpr]; exact hOk.bitLen_le⟩
  refine detSpec_weaken_const hAll ?_
  unfold costExtractAndCheckChilds
  let X := (R * N + 1) ^ 2 * (b + sh + 10)
  let K := costExtractScaledCell R N b sh + costChildEnvTest N (b + sh) q + 50 * X + 200
  have hR1 : R ≤ R * N := Nat.le_mul_of_pos_right R hN
  have hRX : R + 1 ≤ X := by
    have h1 : R + 1 ≤ (R * N + 1) ^ 2 := by
      have ha : R + 1 ≤ R * N + 1 := by omega
      have hb : R * N + 1 ≤ (R * N + 1) ^ 2 := Nat.le_self_pow (by decide) _
      omega
    have h2 : (R * N + 1) ^ 2 ≤ X := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hR_le_X : R ≤ X := by omega
  have hBj_eq : B_j = costExtractScaledCell R N b sh + costChildEnvTest N (b + sh) q + 38 * X + 23 := by
    dsimp only [B_j, B_push, X]; ring
  have hBj_le : (5 * R.size + 17) + (1 + B_j + (2 * R.size + 10)) ≤ K := by
    rw [hBj_eq]; dsimp only [K]; omega
  have hBouter_le : (5 * R.size + 17) + (1 + B_outer + (2 * R.size + 10)) ≤ (R + 1) * K := by
    dsimp only [B_outer]
    have h1 : R * ((5 * R.size + 17) + (1 + B_j + (2 * R.size + 10))) ≤ R * K :=
      Nat.mul_le_mul_left R hBj_le
    have h2 : 12 * R + 48 ≤ K := by dsimp only [K]; omega
    have h3 : (R + 1) * K = R * K + K := by ring
    omega
  have hmul : R * ((5 * R.size + 17) + (1 + B_outer + (2 * R.size + 10))) ≤ R * ((R + 1) * K) :=
    Nat.mul_le_mul_left R hBouter_le
  have htail : 1 + 3 + (1 + 1 + (1 + (1 + 2 + (5 * R.size + 17)) +
      (1 + 15 * (R * N + 1) ^ 2 * (b + sh + 10) + 3))) ≤ (R + 1) * K + 200 := by
    have h15 : 15 * (R * N + 1) ^ 2 * (b + sh + 10) = 15 * X := by dsimp only [X]; ring
    have h1 : 5 * R + 15 * X + 30 ≤ K := by dsimp only [K]; omega
    have h2 : K ≤ (R + 1) * K := Nat.le_mul_of_pos_left K (by omega)
    omega
  have hsq : (R + 1) ^ 2 * K = R * ((R + 1) * K) + (R + 1) * K := by ring
  have hK_eq : (R + 1) ^ 2 * (costExtractScaledCell R N b sh + costChildEnvTest N (b + sh) q +
      50 * (R * N + 1) ^ 2 * (b + sh + 10) + 200) = (R + 1) ^ 2 * K := by
    dsimp only [K, X]; ring
  rw [hK_eq]
  omega

attribute [irreducible] progBuildIrredTable progAppendArr progExtractAndCheckChilds

/-- Deterministic inner evaluation of one random seed pair `(s₁, s₂)` in `progFindNodeSeeds`:
evaluates `V, W` via `progEvalPolyWalshFlat`, computes `M = V * T * Wᴴ`, and extracts and checks
all `R * R` scaled child blocks. Uses 60 scratch registers `[sub, sub + 60)`. -/
def progEvalNodeAttempt (rQ rH rT rQH rIrred rTW rR rN rSh rS1 rS2 rV rW rWH rVT rM rChilds rOk sub : ℕ) :
    DetProg :=
  progEvalPolyWalshFlat rQH rIrred rTW rS1 rV sub ;;
  progEvalPolyWalshFlat rQH rIrred rTW rS2 rW sub ;;
  progMatConjTransD rW rWH sub ;;
  progMatMulD rV rT rVT sub ;;
  progMatMulD rVT rWH rM sub ;;
  progExtractAndCheckChilds rQ rH rM rR rN rSh rChilds rOk sub

lemma progEvalNodeAttempt_mods
    (rQ rH rT rQH rIrred rTW rR rN rSh rS1 rS2 rV rW rWH rVT rM rChilds rOk sub : ℕ) :
    ∀ r ∈ (progEvalNodeAttempt rQ rH rT rQH rIrred rTW rR rN rSh rS1 rS2 rV rW rWH rVT rM rChilds rOk sub).mods,
      r = rV ∨ r = rW ∨ r = rWH ∨ r = rVT ∨ r = rM ∨ r = rChilds ∨ r = rOk ∨ InBlock r sub 60 := by
  intro r hr
  simp only [progEvalNodeAttempt, Stmt.mods, Finset.mem_union] at hr
  rcases hr with h1 | h2 | h3 | h4 | h5 | h6
  · rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r h1 with rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, by omega⟩))))))
  · rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r h2 with rfl | ⟨ha, hb⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, by omega⟩))))))
  · rcases progMatConjTransD_mods _ _ _ r h3 with rfl | ⟨ha, hb⟩
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, by omega⟩))))))
  · rcases progMatMulD_mods _ _ _ _ r h4 with rfl | ⟨ha, hb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, by omega⟩))))))
  · rcases progMatMulD_mods _ _ _ _ r h5 with rfl | ⟨ha, hb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, by omega⟩))))))
  · rcases progExtractAndCheckChilds_mods _ _ _ _ _ _ _ _ _ r h6 with rfl | rfl | ⟨ha, hb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb⟩))))))

/-- Uniform deterministic cost bound for one seed-pair evaluation attempt at height `h`. -/
def costEvalNodeAttempt (q h eT bT : ℕ) : ℕ :=
  let qH := Round.uB q h + Round.bB q h
  let N1 := 2 ^ Round.bB q (h + 1)
  let bV := 4 * Round.tW q * qH + 2
  let b1 := max bV bT
  let bVT := 4 * b1 + N1.size + 2
  let bM := eT + 16 * (q + 1) ^ 2 + 2
  2 * costEvalPolyWalshFlat qH (Round.tW q) + costMatTransOpD N1 bV +
    costMatMulD N1 b1 + costMatMulD N1 (max bVT bV) +
    costExtractAndCheckChilds q ((Round.shp q).R h) (2 ^ Round.bB q h) bM (Round.jcL q h + 2) + 20

/-- Las Vegas node-balancing subroutine: draws fresh uniform `(s₁, s₂)` until all `R * R` scaled
child targets pass both absolute envelopes (`‖C‖ ≤ aS q h` and `tau C ≤ tauS q h`).
Outputs `s₁`, `s₂`, and the flat `R * R` array of child `DyadicMat (2 ^ bB q h)`s into
`outS1Reg`, `outS2Reg`, `outChildsReg`.
Uses 79 scratch registers `[base, base + 79)`. -/
def progFindNodeSeeds (qReg hReg tReg schedReg irredTblReg outS1Reg outS2Reg outChildsReg base : ℕ) :
    RandomProg :=
  let rQ := base
  let rH := base + 1
  let rT := base + 2
  let rQH := base + 3
  let rIrred := base + 4
  let rTW := base + 5
  let rR := base + 6
  let rN := base + 7
  let rSh := base + 8
  let rSl := base + 9
  let rS1 := base + 10
  let rS2 := base + 11
  let rV := base + 12
  let rW := base + 13
  let rWH := base + 14
  let rVT := base + 15
  let rM := base + 16
  let rChilds := base + 17
  let rOk := base + 18
  let sub := base + 19
  let attemptDet := progEvalNodeAttempt rQ rH rT rQH rIrred rTW rR rN rSh rS1 rS2 rV rW rWH rVT rM rChilds rOk sub
  let attemptBody : RandomProg :=
    .seq (progRandBits rSl rS1 sub)
      (.seq (progRandBits rSl rS2 sub) attemptDet.lift)
  let setupDet : DetProg :=
    .assign rQ (.var qReg) ;;
    .assign rH (.var hReg) ;;
    .assign rT (.var tReg) ;;
    .assign rTW (.get (.var schedReg) (.const 3)) ;;
    .assign rQH (.get (.get (.var schedReg) (.const 7)) (.var rH)) ;;
    .assign rSh (.add (.get (.get (.var schedReg) (.const 9)) (.var rH)) (.const 2)) ;;
    .assign rR (.get (.get (.var schedReg) (.const 10)) (.var rH)) ;;
    .assign rN (.get (.get (.var schedReg) (.const 11)) (.var rH)) ;;
    .assign rSl (.get (.get (.var schedReg) (.const 12)) (.var rH)) ;;
    .assign rIrred (.get (.var irredTblReg) (.var rH)) ;;
    .assign rOk (.const 0)
  .seq setupDet.lift
    (.seq (.while (.eq (.var rOk) (.const 0)) attemptBody)
      (.seq (.assign outS1Reg (.var rS1))
        (.seq (.assign outS2Reg (.var rS2))
          (.assign outChildsReg (.var rChilds)))))

lemma progFindNodeSeeds_mods
    (qReg hReg tReg schedReg irredTblReg outS1Reg outS2Reg outChildsReg base : ℕ) :
    ∀ r ∈ (progFindNodeSeeds qReg hReg tReg schedReg irredTblReg outS1Reg outS2Reg outChildsReg base).mods,
      r = outS1Reg ∨ r = outS2Reg ∨ r = outChildsReg ∨ InBlock r base 79 := by
  intro r hr
  unfold progFindNodeSeeds at hr
  simp only [mods_seq, mods_while, mods_assign, Stmt.mods_lift, Finset.mem_union,
    Finset.mem_singleton] at hr
  rcases hr with hSetup | hRest
  · rcases hSetup with h | h | h | h | h | h | h | h | h | h | h <;>
      exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · rcases hRest with hLoop | hOut
    · rcases hLoop with h1 | h2 | h3
      · rw [progRandBits_mods] at h1
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h | h <;> exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · rw [progRandBits_mods] at h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with h | h | h <;> exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · have h3' := progEvalNodeAttempt_mods _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r h3
        rcases h3' with h | h | h | h | h | h | h | ⟨ha, hb⟩ <;>
          exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · rcases hOut with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))

/-- Expected bit-cost upper bound for `progFindNodeSeeds` at height `h`. -/
def costFindNodeSeeds (q h eT bT : ℕ) : ℕ :=
  let N1 := 2 ^ Round.bB q (h + 1)
  let sl := Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) (Round.uB q h + Round.bB q h)
  2 * (2 * costRandBits sl + costEvalNodeAttempt q h eT bT + 20) +
    20 * (N1 + 1) ^ 2 * (eT + bT + 16 * (q + 1) ^ 2 + q + 20) +
    12000 * (q + 2) ^ 2 + 2000 * (q + 1) ^ 3 + 200

private lemma progEvalNodeAttempt_spec {q h : ℕ} (hq : 4095 ≤ q) (hh : h < Depth.kk q + 1)
    (base eT bT : ℕ) (T : DyadicMat (2 ^ Round.bB q (h + 1)))
    (hTe : ∀ r c, (T r c).e ≤ eT) (hTb : T.maxBitLen ≤ bT) (hTn : ‖T.toMat‖ ≤ 1)
    (s1 s2 : Bits (Fin ((polyWalshFamC q).r h))) :
    let rQ := base; let rH := base + 1; let rT := base + 2; let rQH := base + 3
    let rIrred := base + 4; let rTW := base + 5; let rR := base + 6; let rN := base + 7
    let rSh := base + 8; let rS1 := base + 10; let rS2 := base + 11; let rV := base + 12
    let rW := base + 13; let rWH := base + 14; let rVT := base + 15; let rM := base + 16
    let rChilds := base + 17; let rOk := base + 18; let sub := base + 19
    let qH := Round.uB q h + Round.bB q h
    let R := (Round.shp q).R h
    let N := 2 ^ Round.bB q h
    let hdim2 : 2 ^ qH = 2 ^ Round.bB q (h + 1) := congrArg (2 ^ ·) (bB_succ hq hh)
    let hdimRN : 2 ^ Round.bB q (h + 1) = R * N := by rw [← bB_succ hq hh, pow_add]; rfl
    let V0 := polyWalshDyadicMat qH (Round.tW q) (cast (by rw [polyWalshFamC_r hq h]) s1)
    let W0 := polyWalshDyadicMat qH (Round.tW q) (cast (by rw [polyWalshFamC_r hq h]) s2)
    let V : DyadicMat (2 ^ Round.bB q (h + 1)) := Matrix.reindex (finCongr hdim2) (finCongr hdim2) V0
    let W : DyadicMat (2 ^ Round.bB q (h + 1)) := Matrix.reindex (finCongr hdim2) (finCongr hdim2) W0
    let M_rn : DyadicMat (R * N) :=
      Matrix.reindex (finCongr hdimRN) (finCongr hdimRN) (matMulD (matMulD V T) (matConjTransD W))
    let childFn : Fin (R * R) → DyadicMat N := fun k =>
      extractScaledCellD M_rn ⟨k.val / R, Nat.div_lt_of_lt_mul k.isLt⟩
        ⟨k.val % R, Nat.mod_lt _ ((Round.shp q).hR h)⟩ (Round.jcL q h + 2)
    DetSpec (progEvalNodeAttempt rQ rH rT rQH rIrred rTW rR rN rSh rS1 rS2 rV rW rWH rVT rM rChilds rOk sub)
      (fun env => env rQ = valOfNat q ∧ env rH = valOfNat h ∧ env rT = valOfDyadicMat T ∧
        env rQH = valOfNat qH ∧ env rIrred = valOfNat (CompilerMath.minIrredMask qH) ∧
        env rTW = valOfNat (Round.tW q) ∧ env rR = valOfNat R ∧ env rN = valOfNat N ∧
        env rSh = valOfNat (Round.jcL q h + 2) ∧
        env rS1 = valOfBits s1 ∧ env rS2 = valOfBits s2)
      (fun _ env' => env' rChilds = valOfFinVec valOfDyadicMat childFn ∧
        IsBoolFlag (env' rOk) (∀ c : Sec5.Cell (Round.shp q) h,
          ‖Round.tgt (Round.alS q) (nodeTC hq (s1, s2)) (matToIx hq hh T.toMat) c‖ ≤ Round.aS q h ∧
          Round.tau ((Round.shp q).dim h)
            (Round.tgt (Round.alS q) (nodeTC hq (s1, s2)) (matToIx hq hh T.toMat) c) ≤ Round.tauS q h))
      (fun _ => costEvalNodeAttempt q h eT bT) := by
  intro rQ rH rT rQH rIrred rTW rR rN rSh rS1 rS2 rV rW rWH rVT rM rChilds rOk sub
    qH R N hdim2 hdimRN V0 W0 V W M_rn childFn
  unfold progEvalNodeAttempt
  have hqH_pos : 1 ≤ qH := Nat.pos_of_ne_zero (Round.qW_ne_zero hq hh)
  have hR_pos : 0 < R := (Round.shp q).hR h
  have hN_pos : 0 < N := by positivity
  set s1' : Bits (Fin (Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) qH)) :=
    cast (by rw [polyWalshFamC_r hq h]) s1
  set s2' : Bits (Fin (Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) qH)) :=
    cast (by rw [polyWalshFamC_r hq h]) s2
  have hs1_val : valOfBits s1 = valOfBits s1' := by
    have hg : ∀ {a b : ℕ} (hab : a = b) (x : Bits (Fin a)),
        valOfBits x = valOfBits (cast (by rw [hab]) x : Bits (Fin b)) := by
      intro a b hab; subst hab; intros; rfl
    exact hg (polyWalshFamC_r hq h) s1
  have hs2_val : valOfBits s2 = valOfBits s2' := by
    have hg : ∀ {a b : ℕ} (hab : a = b) (x : Bits (Fin a)),
        valOfBits x = valOfBits (cast (by rw [hab]) x : Bits (Fin b)) := by
      intro a b hab; subst hab; intros; rfl
    exact hg (polyWalshFamC_r hq h) s2
  obtain ⟨_, _, _, hV0_b, _⟩ := polyWalshDyadicMat_bridge hq hh s1
  obtain ⟨_, _, _, hW0_b, _⟩ := polyWalshDyadicMat_bridge hq hh s2
  have hM_bounds := downward_step_bounds hq hh T eT hTe hTn s1 s2
  have hV_val : valOfDyadicMat V0 = valOfDyadicMat V := (valOfDyadicMat_finCongr hdim2 V0).symm
  have hW_val : valOfDyadicMat W0 = valOfDyadicMat W := (valOfDyadicMat_finCongr hdim2 W0).symm
  have hM_val : valOfDyadicMat (matMulD (matMulD V T) (matConjTransD W)) = valOfDyadicMat M_rn :=
    (valOfDyadicMat_finCongr hdimRN _).symm
  have hReidx_b : ∀ {m n : ℕ} (hmn : m = n) (X : DyadicMat m),
      DyadicMat.maxBitLen (Matrix.reindex (finCongr hmn) (finCongr hmn) X) = X.maxBitLen := by
    intro m n hmn; subst hmn; intros; rfl
  have hVb : V.maxBitLen ≤ 4 * Round.tW q * qH + 2 := by rw [hReidx_b]; exact hV0_b
  have hWb : W.maxBitLen ≤ 4 * Round.tW q * qH + 2 := by rw [hReidx_b]; exact hW0_b
  have hWHb : (matConjTransD W).maxBitLen ≤ 4 * Round.tW q * qH + 2 :=
    le_trans (matConjTransD_maxBitLen_le W) hWb
  have hVTb : (matMulD V T).maxBitLen ≤
      4 * max (4 * Round.tW q * qH + 2) bT + (2 ^ Round.bB q (h + 1)).size + 2 := by
    have h1 := matMulD_maxBitLen_le V T
    have h2 : max V.maxBitLen T.maxBitLen ≤ max (4 * Round.tW q * qH + 2) bT :=
      max_le_max hVb hTb
    omega
  have hMb : M_rn.maxBitLen ≤ eT + 16 * (q + 1) ^ 2 + 2 := by
    rw [hReidx_b]; exact hM_bounds.2.2.1
  let Fix : (ℕ → Val) → Prop := fun e =>
    e rQ = valOfNat q ∧ e rH = valOfNat h ∧ e rT = valOfDyadicMat T ∧
    e rQH = valOfNat qH ∧ e rIrred = valOfNat (CompilerMath.minIrredMask qH) ∧
    e rTW = valOfNat (Round.tW q) ∧ e rR = valOfNat R ∧ e rN = valOfNat N ∧
    e rSh = valOfNat (Round.jcL q h + 2) ∧ e rS1 = valOfBits s1 ∧ e rS2 = valOfBits s2
  have hFix_pres : ∀ {s : DetProg} (hm : ∀ r ∈ s.mods, r ≥ base + 12),
      ∀ e e', Fix e → (∀ r ∉ s.mods, e' r = e r) → Fix e' := by
    intro s hm e e' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hfr
    have hno : ∀ r < base + 12, r ∉ s.mods := fun r hr hmem => by have := hm r hmem; omega
    exact ⟨by rw [hfr _ (hno _ (by omega)), h1], by rw [hfr _ (hno _ (by omega)), h2],
      by rw [hfr _ (hno _ (by omega)), h3], by rw [hfr _ (hno _ (by omega)), h4],
      by rw [hfr _ (hno _ (by omega)), h5], by rw [hfr _ (hno _ (by omega)), h6],
      by rw [hfr _ (hno _ (by omega)), h7], by rw [hfr _ (hno _ (by omega)), h8],
      by rw [hfr _ (hno _ (by omega)), h9], by rw [hfr _ (hno _ (by omega)), h10],
      by rw [hfr _ (hno _ (by omega)), h11]⟩
  have hS1 := progEvalPolyWalshFlat_spec rQH rIrred rTW rS1 rV sub qH (Round.tW q) hqH_pos s1'
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have hS2 := progEvalPolyWalshFlat_spec rQH rIrred rTW rS2 rW sub qH (Round.tW q) hqH_pos s2'
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have hS3 := detSpec_weaken_const (progMatConjTransD_spec rW rWH sub (2 ^ Round.bB q (h + 1)) W)
    (costMatTransOpD_mono_b hWb)
  have hS4 := detSpec_weaken_const
    (progMatMulD_spec rV rT rVT sub (2 ^ Round.bB q (h + 1)) V T (Or.inl (by omega)))
    (costMatMulD_mono_b (max_le_max hVb hTb))
  have hS5 := detSpec_weaken_const
    (progMatMulD_spec rVT rWH rM sub (2 ^ Round.bB q (h + 1)) (matMulD V T) (matConjTransD W)
      (Or.inl (by omega)))
    (costMatMulD_mono_b (max_le_max hVTb hWHb))
  have hS6 := progExtractAndCheckChilds_spec rQ rH rM rR rN rSh rChilds rOk sub q h R N
    (eT + 16 * (q + 1) ^ 2 + 2) (Round.jcL q h + 2) hq (Nat.le_of_lt hh) hR_pos hN_pos M_rn hMb
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (by omega)
  refine detSpec_weaken_const (B₁ := 1 + costEvalPolyWalshFlat qH (Round.tW q) +
      (1 + costEvalPolyWalshFlat qH (Round.tW q) +
        (1 + costMatTransOpD (2 ^ Round.bB q (h + 1)) (4 * Round.tW q * qH + 2) +
          (1 + costMatMulD (2 ^ Round.bB q (h + 1)) (max (4 * Round.tW q * qH + 2) bT) +
            (1 + costMatMulD (2 ^ Round.bB q (h + 1))
                (max (4 * max (4 * Round.tW q * qH + 2) bT + (2 ^ Round.bB q (h + 1)).size + 2)
                  (4 * Round.tW q * qH + 2)) +
              costExtractAndCheckChilds q R N (eT + 16 * (q + 1) ^ 2 + 2) (Round.jcL q h + 2)))))) ?_ ?_
  · refine detSpec_step (detSpec_weaken hS1 (fun e hF =>
        ⟨hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, by rw [hF.2.2.2.2.2.2.2.2.2.1, hs1_val]⟩)
        (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
      (Mid := fun e => Fix e ∧ e rV = valOfDyadicMat V) ?_ ?_
    · intro e e₁ hF hV hfr
      refine ⟨hFix_pres (fun r hr => by
        rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r hr with rfl | ⟨ha, _⟩ <;> omega) e e₁ hF hfr,
        by rw [hV, hV_val]⟩
    · refine detSpec_step (detSpec_weaken hS2 (fun e ⟨hF, _⟩ =>
          ⟨hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, by rw [hF.2.2.2.2.2.2.2.2.2.2, hs2_val]⟩)
          (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
        (Mid := fun e => Fix e ∧ e rV = valOfDyadicMat V ∧ e rW = valOfDyadicMat W) ?_ ?_
      · intro e e₁ ⟨hF, hV⟩ hW hfr
        have hno : ∀ r, r ≠ rW → ¬ InBlock r sub 48 →
            r ∉ (progEvalPolyWalshFlat rQH rIrred rTW rS2 rW sub).mods := by
          intro r h1 h2 hm
          rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r hm with rfl | hb
          · exact h1 rfl
          · exact h2 hb
        exact ⟨hFix_pres (fun r hr => by
          rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r hr with rfl | ⟨ha, _⟩ <;> omega) e e₁ hF hfr,
          by rw [hfr rV (hno _ (by omega) (fun ⟨a, _⟩ => by omega)), hV], by rw [hW, hW_val]⟩
      · refine detSpec_step (detSpec_weaken hS3 (fun e h => h.2.2)
            (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
          (Mid := fun e => Fix e ∧ e rV = valOfDyadicMat V ∧
            e rWH = valOfDyadicMat (matConjTransD W)) ?_ ?_
        · intro e e₁ ⟨hF, hV, _⟩ hWH hfr
          have hno : ∀ r, r ≠ rWH → ¬ InBlock r sub 13 →
              r ∉ (progMatConjTransD rW rWH sub).mods := by
            intro r h1 h2 hm
            rcases progMatConjTransD_mods _ _ _ r hm with rfl | hb
            · exact h1 rfl
            · exact h2 hb
          exact ⟨hFix_pres (fun r hr => by
            rcases progMatConjTransD_mods _ _ _ r hr with rfl | ⟨ha, _⟩ <;> omega) e e₁ hF hfr,
            by rw [hfr rV (hno _ (by omega) (fun ⟨a, _⟩ => by omega)), hV], hWH⟩
        · refine detSpec_step (detSpec_weaken hS4 (fun e ⟨hF, hV, _⟩ => ⟨hV, hF.2.2.1⟩)
              (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
            (Mid := fun e => Fix e ∧ e rVT = valOfDyadicMat (matMulD V T) ∧
              e rWH = valOfDyadicMat (matConjTransD W)) ?_ ?_
          · intro e e₁ ⟨hF, _, hWH⟩ hVT hfr
            have hno : ∀ r, r ≠ rVT → ¬ InBlock r sub 37 →
                r ∉ (progMatMulD rV rT rVT sub).mods := by
              intro r h1 h2 hm
              rcases progMatMulD_mods _ _ _ _ r hm with rfl | hb
              · exact h1 rfl
              · exact h2 hb
            exact ⟨hFix_pres (fun r hr => by
              rcases progMatMulD_mods _ _ _ _ r hr with rfl | ⟨ha, _⟩ <;> omega) e e₁ hF hfr,
              hVT, by rw [hfr rWH (hno _ (by omega) (fun ⟨a, _⟩ => by omega)), hWH]⟩
          · refine detSpec_step (detSpec_weaken hS5 (fun e h => ⟨h.2.1, h.2.2⟩)
                (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
              (Mid := fun e => Fix e ∧ e rM = valOfDyadicMat M_rn) ?_ ?_
            · intro e e₁ ⟨hF, _, _⟩ hM hfr
              exact ⟨hFix_pres (fun r hr => by
                rcases progMatMulD_mods _ _ _ _ r hr with rfl | ⟨ha, _⟩ <;> omega) e e₁ hF hfr,
                by rw [hM, hM_val]⟩
            · refine detSpec_weaken hS6
                (fun e ⟨hF, hM⟩ => ⟨hF.1, hF.2.1, hM, hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1,
                  hF.2.2.2.2.2.2.2.2.1⟩) ?_ (fun _ _ => le_rfl)
              intro _ e' _ ⟨hChilds, hFlag⟩ _
              refine ⟨hChilds, hFlag.iff ?_⟩
              constructor
              · intro hall ⟨i, j⟩
                have hgt := (hM_bounds.2.2.2 i j).2.2
                have h1 := hall i j
                rw [← hgt, norm_matToIx, tau_matToIx]
                exact h1
              · intro hall i j
                have hgt := (hM_bounds.2.2.2 i j).2.2
                have h1 := hall (i, j)
                rw [← hgt, norm_matToIx, tau_matToIx] at h1
                exact h1
  · dsimp only [costEvalNodeAttempt, qH, R, N]; omega

attribute [irreducible] progEvalNodeAttempt

/-- Certified Las Vegas correctness and expected bit-cost theorem for `progFindNodeSeeds`. -/
theorem progFindNodeSeeds_spec {q h : ℕ} (hq : 4095 ≤ q) (hh : h < Depth.kk q + 1)
    (qReg hReg tReg schedReg irredTblReg outS1Reg outS2Reg outChildsReg base eT bT : ℕ)
    (T : DyadicMat (2 ^ Round.bB q (h + 1)))
    (hTe : ∀ r c, (T r c).e ≤ eT) (hTb : T.maxBitLen ≤ bT)
    (hTn : ‖matToIx hq hh T.toMat‖ ≤ Round.aS q (h + 1))
    (hTtau : Round.tau ((Round.shp q).dim (h + 1)) (matToIx hq hh T.toMat) ≤ Round.tauS q (h + 1))
    (hh_out : OutBlock hReg base 79) (ht_out : OutBlock tReg base 79)
    (hs_out : OutBlock schedReg base 79) (hi_out : OutBlock irredTblReg base 79)
    (hos1_out : OutBlock outS1Reg base 79) (hos2_out : OutBlock outS2Reg base 79)
    (hos1_ne_2 : outS1Reg ≠ outS2Reg) (hos1_ne_c : outS1Reg ≠ outChildsReg)
    (hos2_ne_c : outS2Reg ≠ outChildsReg) :
    let R := (Round.shp q).R h
    let N := 2 ^ Round.bB q h
    LVSpec (progFindNodeSeeds qReg hReg tReg schedReg irredTblReg outS1Reg outS2Reg outChildsReg base)
      (fun env => env qReg = valOfNat q ∧ env hReg = valOfNat h ∧ env tReg = valOfDyadicMat T ∧
        env schedReg = valOfSchedule q ∧ env irredTblReg = valOfIrredTable q)
      (fun _ env' => ∃ (s1 s2 : Bits (Fin ((polyWalshFamC q).r h)))
          (Cs : Fin (R * R) → DyadicMat N),
        env' outS1Reg = valOfBits s1 ∧ env' outS2Reg = valOfBits s2 ∧
        env' outChildsReg = valOfFinVec valOfDyadicMat Cs ∧
        (∀ i j : Fin R,
          let k : Fin (R * R) := ⟨i.val * R + j.val, by
            have h1 : (i.val + 1) * R ≤ R * R := Nat.mul_le_mul_right R i.isLt
            nlinarith [j.isLt]⟩
          (∀ x y, (Cs k x y).e ≤ eT + 16 * (q + 1) ^ 2) ∧
          (Cs k).maxBitLen ≤ eT + 16 * (q + 1) ^ 2 + q + 4 ∧
          matToIx hq (Nat.le_of_lt hh) (Cs k).toMat =
            Round.tgt (Round.alS q) (nodeTC hq (s1, s2)) (matToIx hq hh T.toMat) (i, j) ∧
          ‖matToIx hq (Nat.le_of_lt hh) (Cs k).toMat‖ ≤ Round.aS q h ∧
          Round.tau ((Round.shp q).dim h) (matToIx hq (Nat.le_of_lt hh) (Cs k).toMat) ≤
            Round.tauS q h))
      (fun _ => (costFindNodeSeeds q h eT bT : ENNReal)) := by
  intro R N
  unfold progFindNodeSeeds
  set rQ := base; set rH := base + 1; set rT := base + 2; set rQH := base + 3
  set rIrred := base + 4; set rTW := base + 5; set rR := base + 6; set rN := base + 7
  set rSh := base + 8; set rSl := base + 9; set rS1 := base + 10; set rS2 := base + 11
  set rV := base + 12; set rW := base + 13; set rWH := base + 14; set rVT := base + 15
  set rM := base + 16; set rChilds := base + 17; set rOk := base + 18; set sub := base + 19
  let qH := Round.uB q h + Round.bB q h
  let sl := Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) qH
  let N1 := 2 ^ Round.bB q (h + 1)
  have hTn1 : ‖T.toMat‖ ≤ 1 := by
    rw [← norm_matToIx hq hh T.toMat]
    exact hTn.trans (aS_succ_le_one hq hh)
  have hR_pos : 0 < R := (Round.shp q).hR h
  have hqH_le : qH ≤ q := uB_add_bB_le_l hq hh
  have hkk1_le : Depth.kk q + 1 ≤ q + 1 := kk_succ_le q
  have hsl_eq : sl = (polyWalshFamC q).r h := (polyWalshFamC_r hq h).symm
  have hsl_le : sl ≤ 68 * (q + 1) ^ 3 := by rw [hsl_eq]; exact polyWalshFamC_r_le hq hh
  have hSched_bl : (valOfSchedule q).bitLen ≤ 300 * (q + 2) ^ 2 := bitLen_valOfSchedule_le hq
  have hIrred_bl : (valOfIrredTable q).bitLen ≤ 1 + (q + 1) * (q + 4) := bitLen_valOfIrredTable_le hq
  have hT_bl : (valOfDyadicMat T).bitLen ≤ 4 * (N1 + 1) ^ 2 * (bT + 10) :=
    bitLen_valOfDyadicMat_le_poly T hTb
  have hne : ∀ reg, OutBlock reg base 79 → ∀ off < 79, reg ≠ base + off :=
    fun reg hout off hoff => outBlock_ne_inBlock hout ⟨by omega, by omega⟩
  let childOfSeeds : Bits (Fin ((polyWalshFamC q).r h)) → Bits (Fin ((polyWalshFamC q).r h)) →
      Fin (R * R) → DyadicMat N := fun s1 s2 k =>
    let hdim2 : 2 ^ qH = 2 ^ Round.bB q (h + 1) := congrArg (2 ^ ·) (bB_succ hq hh)
    let hdimRN : 2 ^ Round.bB q (h + 1) = R * N := by rw [← bB_succ hq hh, pow_add]; rfl
    let V0 := polyWalshDyadicMat qH (Round.tW q) (cast (by rw [polyWalshFamC_r hq h]) s1)
    let W0 := polyWalshDyadicMat qH (Round.tW q) (cast (by rw [polyWalshFamC_r hq h]) s2)
    let V : DyadicMat (2 ^ Round.bB q (h + 1)) := Matrix.reindex (finCongr hdim2) (finCongr hdim2) V0
    let W : DyadicMat (2 ^ Round.bB q (h + 1)) := Matrix.reindex (finCongr hdim2) (finCongr hdim2) W0
    let M_rn : DyadicMat (R * N) :=
      Matrix.reindex (finCongr hdimRN) (finCongr hdimRN) (matMulD (matMulD V T) (matConjTransD W))
    extractScaledCellD M_rn ⟨k.val / R, Nat.div_lt_of_lt_mul k.isLt⟩
      ⟨k.val % R, Nat.mod_lt _ hR_pos⟩ (Round.jcL q h + 2)
  let goodSeeds : Bits (Fin ((polyWalshFamC q).r h)) → Bits (Fin ((polyWalshFamC q).r h)) → Prop :=
    fun s1 s2 => ∀ c : Sec5.Cell (Round.shp q) h,
      ‖Round.tgt (Round.alS q) (nodeTC hq (s1, s2)) (matToIx hq hh T.toMat) c‖ ≤ Round.aS q h ∧
      Round.tau ((Round.shp q).dim h)
        (Round.tgt (Round.alS q) (nodeTC hq (s1, s2)) (matToIx hq hh T.toMat) c) ≤ Round.tauS q h
  let FixedEnv : (ℕ → Val) → Prop := fun e =>
    e rQ = valOfNat q ∧ e rH = valOfNat h ∧ e rT = valOfDyadicMat T ∧
    e rQH = valOfNat qH ∧ e rIrred = valOfNat (CompilerMath.minIrredMask qH) ∧
    e rTW = valOfNat (Round.tW q) ∧ e rR = valOfNat R ∧ e rN = valOfNat N ∧
    e rSh = valOfNat (Round.jcL q h + 2) ∧ e rSl = valOfNat sl
  let RetryInv : (ℕ → Val) → Prop := fun e =>
    FixedEnv e ∧
    (e rOk = .int 1 → ∃ s1 s2 : Bits (Fin ((polyWalshFamC q).r h)),
      e rS1 = valOfBits s1 ∧ e rS2 = valOfBits s2 ∧
      e rChilds = valOfFinVec valOfDyadicMat (childOfSeeds s1 s2) ∧ goodSeeds s1 s2)
  let attemptDet := progEvalNodeAttempt rQ rH rT rQH rIrred rTW rR rN rSh rS1 rS2 rV rW rWH rVT rM rChilds rOk sub
  let attemptBody : RandomProg :=
    .seq (progRandBits rSl rS1 sub) (.seq (progRandBits rSl rS2 sub) attemptDet.lift)
  -- Step A: `setupDet` establishes `RetryInv ∧ rOk = 0`.
  let setupDet : DetProg :=
    .assign rQ (.var qReg) ;;
    .assign rH (.var hReg) ;;
    .assign rT (.var tReg) ;;
    .assign rTW (.get (.var schedReg) (.const 3)) ;;
    .assign rQH (.get (.get (.var schedReg) (.const 7)) (.var rH)) ;;
    .assign rSh (.add (.get (.get (.var schedReg) (.const 9)) (.var rH)) (.const 2)) ;;
    .assign rR (.get (.get (.var schedReg) (.const 10)) (.var rH)) ;;
    .assign rN (.get (.get (.var schedReg) (.const 11)) (.var rH)) ;;
    .assign rSl (.get (.get (.var schedReg) (.const 12)) (.var rH)) ;;
    .assign rIrred (.get (.var irredTblReg) (.var rH)) ;;
    .assign rOk (.const 0)
  have hSched_get : ∀ (e : ℕ → Val) (k : ℕ), e schedReg = valOfSchedule q →
      ∀ (v : Val), (valOfSchedule q = Val.arr ((valOfSchedule q |> fun _ => []))) → True := fun _ _ _ _ _ => trivial
  have hSched_val : ∃ xs : List Val, valOfSchedule q = Val.arr xs ∧ xs.length = 13 ∧
      xs.getD 3 (.int 0) = valOfNat (Round.tW q) ∧
      xs.getD 7 (.int 0) = valOfFinVec valOfNat (fun i : Fin (Depth.kk q + 1) => Round.uB q i.val + Round.bB q i.val) ∧
      xs.getD 9 (.int 0) = valOfFinVec valOfNat (fun i : Fin (Depth.kk q + 1) => Round.jcL q i.val) ∧
      xs.getD 10 (.int 0) = valOfFinVec valOfNat (fun i : Fin (Depth.kk q + 1) => (Round.shp q).R i.val) ∧
      xs.getD 11 (.int 0) = valOfFinVec valOfNat (fun i : Fin (Depth.kk q + 2) => 2 ^ Round.bB q i.val) ∧
      xs.getD 12 (.int 0) = valOfFinVec valOfNat (fun i : Fin (Depth.kk q + 1) =>
        Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) (Round.uB q i.val + Round.bB q i.val)) :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨xsSched, hSched_eq, hSched_len, hxs3, hxs7, hxs9, hxs10, hxs11, hxs12⟩ := hSched_val
  have hSched_xs_bl : (Val.arr xsSched).bitLen ≤ 300 * (q + 2) ^ 2 := by
    rw [← hSched_eq]; exact hSched_bl
  have hSetup_cost : ∀ (idx : ℕ) (hidx : idx < 13) (e : ℕ → Val),
      e schedReg = valOfSchedule q →
      (evalExpr e (.get (.var schedReg) (.const (idx : ℤ)))).1 = xsSched.getD idx (.int 0) ∧
      (evalExpr e (.get (.var schedReg) (.const (idx : ℤ)))).2 ≤ 620 * (q + 2) ^ 2 := by
    intro idx hidx e he
    have hci : (evalExpr e (.const (idx : ℤ))).1 = valOfNat idx := rfl
    obtain ⟨hv, hc⟩ := evalExpr_get_arr e (.var schedReg) (.const (idx : ℤ)) xsSched idx
      (by change e schedReg = _; rw [he, hSched_eq]) hci
    refine ⟨hv, ?_⟩
    rw [hc]
    have hisz : idx.size ≤ 4 := by
      have : idx < 2 ^ 4 := by omega
      exact Nat.size_le.mpr this
    simp only [evalExpr, he, hSched_eq, bitLen_valOfNat, Int.natAbs_natCast]
    have hq2 : 1 ≤ (q + 2) ^ 2 := by nlinarith only [hq]
    nlinarith only [hSched_xs_bl, hisz, hq2]
  have hSetup_get2 : ∀ (idx : ℕ) (hidx : idx < 13) (f : Fin (Depth.kk q + 1) → ℕ) (e : ℕ → Val),
      e schedReg = valOfSchedule q → e rH = valOfNat h →
      xsSched.getD idx (.int 0) = valOfFinVec valOfNat f →
      (evalExpr e (.get (.get (.var schedReg) (.const (idx : ℤ))) (.var rH))).1 = valOfNat (f ⟨h, hh⟩) ∧
      (evalExpr e (.get (.get (.var schedReg) (.const (idx : ℤ))) (.var rH))).2 ≤ 1500 * (q + 2) ^ 2 := by
    intro idx hidx f e hS hH hxf
    have hget1 := hSetup_cost idx hidx e hS
    have hbl_sub : (valOfFinVec valOfNat f).bitLen ≤ 300 * (q + 2) ^ 2 := by
      have hidx_l : idx < xsSched.length := by omega
      have hmem : xsSched[idx]'hidx_l ∈ xsSched := List.getElem_mem hidx_l
      have hle_sum : 1 + (xsSched[idx]'hidx_l).bitLen ≤ (xsSched.map (fun v => 1 + v.bitLen)).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hmem)
      rw [← List.getD_eq_getElem xsSched (.int 0) hidx_l, hxf] at hle_sum
      have hba : (Val.arr xsSched).bitLen = 1 + (xsSched.map (fun v => 1 + v.bitLen)).sum := Val.bitLen_arr xsSched
      omega
    obtain ⟨hv2, hc2⟩ := evalExpr_get_valOfFinVec valOfNat f e
      (.get (.var schedReg) (.const (idx : ℤ))) (.var rH) hh (by rw [hget1.1, hxf]) hH
    have hhsz : h.size ≤ q + 1 := le_trans (nat_size_le_self h) (by omega)
    have hq2 : q + 10 ≤ (q + 2) ^ 2 := by nlinarith only [hq]
    have hc1 := hget1.2
    refine ⟨hv2, ?_⟩
    rw [hc2]
    have hevH : (evalExpr e (.var rH)).2 = (valOfNat h).bitLen := by simp only [evalExpr, hH]
    rw [hevH, bitLen_valOfNat]
    omega
  have hSetup_get2_b : ∀ (e : ℕ → Val),
      e schedReg = valOfSchedule q → e rH = valOfNat h →
      (evalExpr e (.get (.get (.var schedReg) (.const 11)) (.var rH))).1 = valOfNat N ∧
      (evalExpr e (.get (.get (.var schedReg) (.const 11)) (.var rH))).2 ≤ 1500 * (q + 2) ^ 2 := by
    intro e hS hH
    have hget1 := hSetup_cost 11 (by omega) e hS
    change (evalExpr e (.get (.var schedReg) (.const 11))).1 = xsSched.getD 11 (.int 0) ∧
      (evalExpr e (.get (.var schedReg) (.const 11))).2 ≤ 620 * (q + 2) ^ 2 at hget1
    have hbl_sub : (valOfFinVec valOfNat (fun i : Fin (Depth.kk q + 2) => 2 ^ Round.bB q i.val)).bitLen ≤
        300 * (q + 2) ^ 2 := by
      have h11_l : 11 < xsSched.length := by omega
      have hmem : xsSched[11]'h11_l ∈ xsSched := List.getElem_mem h11_l
      have hle_sum : 1 + (xsSched[11]'h11_l).bitLen ≤ (xsSched.map (fun v => 1 + v.bitLen)).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hmem)
      rw [← List.getD_eq_getElem xsSched (.int 0) h11_l, hxs11] at hle_sum
      have hba : (Val.arr xsSched).bitLen = 1 + (xsSched.map (fun v => 1 + v.bitLen)).sum := Val.bitLen_arr xsSched
      omega
    obtain ⟨hv2, hc2⟩ := evalExpr_get_valOfFinVec valOfNat
      (fun i : Fin (Depth.kk q + 2) => 2 ^ Round.bB q i.val) e
      (.get (.var schedReg) (.const 11)) (.var rH) (show h < Depth.kk q + 2 by omega)
      (hget1.1.trans hxs11) hH
    have hhsz : h.size ≤ q + 1 := le_trans (nat_size_le_self h) (by omega)
    have hq2 : q + 10 ≤ (q + 2) ^ 2 := by nlinarith only [hq]
    have hc1 := hget1.2
    refine ⟨hv2, ?_⟩
    rw [hc2]
    have hevH : (evalExpr e (.var rH)).2 = (valOfNat h).bitLen := by simp only [evalExpr, hH]
    rw [hevH, bitLen_valOfNat]
    omega
  have hSetupSpec : DetSpec setupDet
      (fun env => env qReg = valOfNat q ∧ env hReg = valOfNat h ∧ env tReg = valOfDyadicMat T ∧
        env schedReg = valOfSchedule q ∧ env irredTblReg = valOfIrredTable q)
      (fun _ env' => RetryInv env' ∧ env' rOk = .int 0)
      (fun _ => 4 * (N1 + 1) ^ 2 * (bT + 10) + 10000 * (q + 2) ^ 2) := by
    have hqsz : q.size ≤ q := nat_size_le_self q
    have hhsz : h.size ≤ q + 1 := le_trans (nat_size_le_self h) (by omega)
    have hne_s : ∀ off < 79, schedReg ≠ base + off := hne schedReg hs_out
    have hne_i : ∀ off < 79, irredTblReg ≠ base + off := hne irredTblReg hi_out
    have hne_h : ∀ off < 79, hReg ≠ base + off := hne hReg hh_out
    have hne_t : ∀ off < 79, tReg ≠ base + off := hne tReg ht_out
    have hne_h0 : hReg ≠ rQ := hne_h 0 (by omega)
    have hne_t0 : tReg ≠ rQ := hne_t 0 (by omega)
    have hne_s0 : schedReg ≠ rQ := hne_s 0 (by omega)
    have hne_i0 : irredTblReg ≠ rQ := hne_i 0 (by omega)
    refine detSpec_weaken_const (B₁ := 1 + (q + 2) + (1 + (q + 3) +
        (1 + 4 * (N1 + 1) ^ 2 * (bT + 10) + (1 + 620 * (q + 2) ^ 2 +
        (1 + 1500 * (q + 2) ^ 2 + (1 + 1600 * (q + 2) ^ 2 +
        (1 + 1500 * (q + 2) ^ 2 + (1 + 1500 * (q + 2) ^ 2 +
        (1 + 1500 * (q + 2) ^ 2 + (1 + 50 * (q + 2) ^ 2 + 2)))))))))) ?_ ?_
    · refine detSpec_step_assign (B₁ := q + 2)
        (Mid := fun e => e rQ = valOfNat q ∧ e hReg = valOfNat h ∧ e tReg = valOfDyadicMat T ∧
          e schedReg = valOfSchedule q ∧ e irredTblReg = valOfIrredTable q) ?_ ?_
      · intro e ⟨h1, h2, h3, h4, h5⟩
        refine ⟨⟨by rw [envSet_self]; simp [evalExpr, h1],
          by rw [envSet_ne _ hne_h0, h2],
          by rw [envSet_ne _ hne_t0, h3],
          by rw [envSet_ne _ hne_s0, h4],
          by rw [envSet_ne _ hne_i0, h5]⟩,
          by simp only [evalExpr, h1, bitLen_valOfNat]; omega⟩
      · refine detSpec_step_assign (B₁ := q + 3)
          (Mid := fun e => e rQ = valOfNat q ∧ e rH = valOfNat h ∧ e tReg = valOfDyadicMat T ∧
            e schedReg = valOfSchedule q ∧ e irredTblReg = valOfIrredTable q) ?_ ?_
        · intro e ⟨h1, h2, h3, h4, h5⟩
          refine ⟨⟨by rw [envSet_ne _ (by omega), h1], by rw [envSet_self]; simp [evalExpr, h2],
            by rw [envSet_ne _ (hne_t 1 (by omega)), h3],
            by rw [envSet_ne _ (hne_s 1 (by omega)), h4],
            by rw [envSet_ne _ (hne_i 1 (by omega)), h5]⟩,
            by simp only [evalExpr, h2, bitLen_valOfNat]; omega⟩
        · refine detSpec_step_assign (B₁ := 4 * (N1 + 1) ^ 2 * (bT + 10))
            (Mid := fun e => e rQ = valOfNat q ∧ e rH = valOfNat h ∧ e rT = valOfDyadicMat T ∧
              e schedReg = valOfSchedule q ∧ e irredTblReg = valOfIrredTable q) ?_ ?_
          · intro e ⟨h1, h2, h3, h4, h5⟩
            refine ⟨⟨by rw [envSet_ne _ (by omega), h1], by rw [envSet_ne _ (by omega), h2],
              by rw [envSet_self]; simp [evalExpr, h3],
              by rw [envSet_ne _ (hne_s 2 (by omega)), h4],
              by rw [envSet_ne _ (hne_i 2 (by omega)), h5]⟩,
              by simp only [evalExpr, h3]; exact hT_bl⟩
          · refine detSpec_step_assign (B₁ := 620 * (q + 2) ^ 2)
              (Mid := fun e => e rQ = valOfNat q ∧ e rH = valOfNat h ∧ e rT = valOfDyadicMat T ∧
                e rTW = valOfNat (Round.tW q) ∧ e schedReg = valOfSchedule q ∧
                e irredTblReg = valOfIrredTable q) ?_ ?_
            · intro e ⟨h1, h2, h3, h4, h5⟩
              have hgt := hSetup_cost 3 (by omega) e h4
              refine ⟨⟨by rw [envSet_ne _ (by omega), h1], by rw [envSet_ne _ (by omega), h2],
                by rw [envSet_ne _ (by omega), h3], by rw [envSet_self]; exact hgt.1.trans hxs3,
                by rw [envSet_ne _ (hne_s 5 (by omega)), h4],
                by rw [envSet_ne _ (hne_i 5 (by omega)), h5]⟩, hgt.2⟩
            · refine detSpec_step_assign (B₁ := 1500 * (q + 2) ^ 2)
                (Mid := fun e => e rQ = valOfNat q ∧ e rH = valOfNat h ∧ e rT = valOfDyadicMat T ∧
                  e rTW = valOfNat (Round.tW q) ∧ e rQH = valOfNat qH ∧
                  e schedReg = valOfSchedule q ∧ e irredTblReg = valOfIrredTable q) ?_ ?_
              · intro e ⟨h1, h2, h3, h4, h5, h6⟩
                have hgt := hSetup_get2 7 (by omega)
                  (fun i : Fin (Depth.kk q + 1) => Round.uB q i.val + Round.bB q i.val) e h5 h2 hxs7
                refine ⟨⟨by rw [envSet_ne _ (by omega), h1], by rw [envSet_ne _ (by omega), h2],
                  by rw [envSet_ne _ (by omega), h3], by rw [envSet_ne _ (by omega), h4],
                  by rw [envSet_self]; exact hgt.1, by rw [envSet_ne _ (hne_s 3 (by omega)), h5],
                  by rw [envSet_ne _ (hne_i 3 (by omega)), h6]⟩, hgt.2⟩
              · refine detSpec_step_assign (B₁ := 1600 * (q + 2) ^ 2)
                  (Mid := fun e => e rQ = valOfNat q ∧ e rH = valOfNat h ∧ e rT = valOfDyadicMat T ∧
                    e rTW = valOfNat (Round.tW q) ∧ e rQH = valOfNat qH ∧
                    e rSh = valOfNat (Round.jcL q h + 2) ∧
                    e schedReg = valOfSchedule q ∧ e irredTblReg = valOfIrredTable q) ?_ ?_
                · intro e ⟨h1, h2, h3, h4, h5, h6, h7⟩
                  have hgt := hSetup_get2 9 (by omega)
                    (fun i : Fin (Depth.kk q + 1) => Round.jcL q i.val) e h6 h2 hxs9
                  obtain ⟨hva, hca⟩ := evalExpr_add_nat e _ (.const 2) (Round.jcL q h) 2 hgt.1 rfl
                  have hjc_le : Round.jcL q h ≤ q := by
                    have h1' := Round.hc_add_jc hq h; have h2' := uB_le_l hq hh
                    simp only [Round.uB] at h2'; omega
                  have hjcs : (Round.jcL q h).size ≤ q := le_trans (nat_size_le_self _) hjc_le
                  refine ⟨⟨by rw [envSet_ne _ (by omega), h1], by rw [envSet_ne _ (by omega), h2],
                    by rw [envSet_ne _ (by omega), h3], by rw [envSet_ne _ (by omega), h4],
                    by rw [envSet_ne _ (by omega), h5], by rw [envSet_self]; exact hva,
                    by rw [envSet_ne _ (hne_s 8 (by omega)), h6],
                    by rw [envSet_ne _ (hne_i 8 (by omega)), h7]⟩, ?_⟩
                  have hc1 := hgt.2
                  change (evalExpr e (.add (.get (.get (.var schedReg) (.const ((9 : ℕ) : ℤ))) (.var rH)) (.const 2))).2 ≤ _
                  rw [hca]
                  have hev2 : (evalExpr e (.const 2)).2 = 4 := by simp only [evalExpr, Val.bitLen_int]; decide
                  rw [hev2, bitLen_valOfNat, bitLen_valOfNat, nat_size_two]
                  have hq2 : q + 10 ≤ (q + 2) ^ 2 := by nlinarith only [hq]
                  omega
                · refine detSpec_step_assign (B₁ := 1500 * (q + 2) ^ 2)
                    (Mid := fun e => e rQ = valOfNat q ∧ e rH = valOfNat h ∧ e rT = valOfDyadicMat T ∧
                      e rTW = valOfNat (Round.tW q) ∧ e rQH = valOfNat qH ∧
                      e rSh = valOfNat (Round.jcL q h + 2) ∧ e rR = valOfNat R ∧
                      e schedReg = valOfSchedule q ∧ e irredTblReg = valOfIrredTable q) ?_ ?_
                  · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
                    have hgt := hSetup_get2 10 (by omega)
                      (fun i : Fin (Depth.kk q + 1) => (Round.shp q).R i.val) e h7 h2 hxs10
                    refine ⟨⟨by rw [envSet_ne _ (by omega), h1], by rw [envSet_ne _ (by omega), h2],
                      by rw [envSet_ne _ (by omega), h3], by rw [envSet_ne _ (by omega), h4],
                      by rw [envSet_ne _ (by omega), h5], by rw [envSet_ne _ (by omega), h6],
                      by rw [envSet_self]; exact hgt.1, by rw [envSet_ne _ (hne_s 6 (by omega)), h7],
                      by rw [envSet_ne _ (hne_i 6 (by omega)), h8]⟩, hgt.2⟩
                  · refine detSpec_step_assign (B₁ := 1500 * (q + 2) ^ 2)
                      (Mid := fun e => e rQ = valOfNat q ∧ e rH = valOfNat h ∧ e rT = valOfDyadicMat T ∧
                        e rTW = valOfNat (Round.tW q) ∧ e rQH = valOfNat qH ∧
                        e rSh = valOfNat (Round.jcL q h + 2) ∧ e rR = valOfNat R ∧ e rN = valOfNat N ∧
                        e schedReg = valOfSchedule q ∧ e irredTblReg = valOfIrredTable q) ?_ ?_
                    · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
                      have hgt := hSetup_get2_b e h8 h2
                      refine ⟨⟨by rw [envSet_ne _ (by omega), h1], by rw [envSet_ne _ (by omega), h2],
                        by rw [envSet_ne _ (by omega), h3], by rw [envSet_ne _ (by omega), h4],
                        by rw [envSet_ne _ (by omega), h5], by rw [envSet_ne _ (by omega), h6],
                        by rw [envSet_ne _ (by omega), h7], by rw [envSet_self]; exact hgt.1,
                        by rw [envSet_ne _ (hne_s 7 (by omega)), h8],
                        by rw [envSet_ne _ (hne_i 7 (by omega)), h9]⟩, hgt.2⟩
                    · refine detSpec_step_assign (B₁ := 1500 * (q + 2) ^ 2)
                        (Mid := fun e => e rQ = valOfNat q ∧ e rH = valOfNat h ∧ e rT = valOfDyadicMat T ∧
                          e rTW = valOfNat (Round.tW q) ∧ e rQH = valOfNat qH ∧
                          e rSh = valOfNat (Round.jcL q h + 2) ∧ e rR = valOfNat R ∧ e rN = valOfNat N ∧
                          e rSl = valOfNat sl ∧ e irredTblReg = valOfIrredTable q) ?_ ?_
                      · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
                        have hgt := hSetup_get2 12 (by omega)
                          (fun i : Fin (Depth.kk q + 1) =>
                            Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) (Round.uB q i.val + Round.bB q i.val))
                          e h9 h2 hxs12
                        refine ⟨⟨by rw [envSet_ne _ (by omega), h1], by rw [envSet_ne _ (by omega), h2],
                          by rw [envSet_ne _ (by omega), h3], by rw [envSet_ne _ (by omega), h4],
                          by rw [envSet_ne _ (by omega), h5], by rw [envSet_ne _ (by omega), h6],
                          by rw [envSet_ne _ (by omega), h7], by rw [envSet_ne _ (by omega), h8],
                          by rw [envSet_self]; exact hgt.1, by rw [envSet_ne _ (hne_i 9 (by omega)), h10]⟩, hgt.2⟩
                      · refine detSpec_step_assign (B₁ := 50 * (q + 2) ^ 2)
                          (Mid := FixedEnv) ?_ ?_
                        · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
                          obtain ⟨hv, hc⟩ := evalExpr_get_valOfFinVec valOfNat
                            (fun i : Fin (Depth.kk q + 1) =>
                              CompilerMath.minIrredMask (Round.uB q i.val + Round.bB q i.val))
                            e (.var irredTblReg) (.var rH) hh h10 h2
                          refine ⟨⟨by rw [envSet_ne _ (by omega), h1], by rw [envSet_ne _ (by omega), h2],
                            by rw [envSet_ne _ (by omega), h3], by rw [envSet_ne _ (by omega), h5],
                            by rw [envSet_self, hv], by rw [envSet_ne _ (by omega), h4],
                            by rw [envSet_ne _ (by omega), h7], by rw [envSet_ne _ (by omega), h8],
                            by rw [envSet_ne _ (by omega), h6], by rw [envSet_ne _ (by omega), h9]⟩, ?_⟩
                          rw [hc]; simp only [evalExpr, h10, h2, bitLen_valOfNat]
                          have hIrred_bl' : (valOfFinVec valOfNat (fun i : Fin (Depth.kk q + 1) =>
                              CompilerMath.minIrredMask (Round.uB q i.val + Round.bB q i.val))).bitLen ≤
                              1 + (q + 1) * (q + 4) := hIrred_bl
                          have hq2 : q + 10 ≤ (q + 2) ^ 2 := by nlinarith only [hq]
                          have hq_irred : (q + 1) * (q + 4) ≤ 2 * (q + 2) ^ 2 := by nlinarith only [hq]
                          omega
                        · refine detSpec_last_assign (B := 2) ?_
                          intro e hF
                          refine ⟨⟨⟨⟨by rw [envSet_ne _ (by omega), hF.1], by rw [envSet_ne _ (by omega), hF.2.1],
                            by rw [envSet_ne _ (by omega), hF.2.2.1], by rw [envSet_ne _ (by omega), hF.2.2.2.1],
                            by rw [envSet_ne _ (by omega), hF.2.2.2.2.1], by rw [envSet_ne _ (by omega), hF.2.2.2.2.2.1],
                            by rw [envSet_ne _ (by omega), hF.2.2.2.2.2.2.1], by rw [envSet_ne _ (by omega), hF.2.2.2.2.2.2.2.1],
                            by rw [envSet_ne _ (by omega), hF.2.2.2.2.2.2.2.2.1],
                            by rw [envSet_ne _ (by omega), hF.2.2.2.2.2.2.2.2.2]⟩,
                            (fun h1 => by rw [envSet_self] at h1; cases h1)⟩, by rw [envSet_self]; rfl⟩,
                            by change (Val.int 0).bitLen ≤ 2; simp only [Val.bitLen_int]; decide⟩
    · have hq2 : q + 10 ≤ (q + 2) ^ 2 := by nlinarith only [hq]
      omega
  -- Step B: `attemptBody` LVSpec + acceptance probability ≥ 1/2.
  have hFix_of_attemptDet : ∀ e e', FixedEnv e →
      (∀ r ∉ attemptDet.mods, e' r = e r) → FixedEnv e' := by
    intro e e' hF hfr
    have hno : ∀ r < base + 12, r ∉ attemptDet.mods := fun r hr hm => by
      rcases progEvalNodeAttempt_mods _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r hm with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨ha, _⟩ <;> omega
    exact ⟨by rw [hfr _ (hno _ (by omega)), hF.1], by rw [hfr _ (hno _ (by omega)), hF.2.1],
      by rw [hfr _ (hno _ (by omega)), hF.2.2.1], by rw [hfr _ (hno _ (by omega)), hF.2.2.2.1],
      by rw [hfr _ (hno _ (by omega)), hF.2.2.2.2.1], by rw [hfr _ (hno _ (by omega)), hF.2.2.2.2.2.1],
      by rw [hfr _ (hno _ (by omega)), hF.2.2.2.2.2.2.1], by rw [hfr _ (hno _ (by omega)), hF.2.2.2.2.2.2.2.1],
      by rw [hfr _ (hno _ (by omega)), hF.2.2.2.2.2.2.2.2.1], by rw [hfr _ (hno _ (by omega)), hF.2.2.2.2.2.2.2.2.2]⟩
  have hFix_of_rand : ∀ rDst, rDst ≥ base + 10 → rDst < sub → ∀ e e', FixedEnv e →
      (∀ r ∉ (progRandBits rSl rDst sub).mods, e' r = e r) → FixedEnv e' := by
    intro rDst h1 h2 e e' hF hfr
    have hno : ∀ r < base + 10, r ∉ (progRandBits rSl rDst sub).mods := fun r hr hm => by
      rw [progRandBits_mods] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> omega
    exact ⟨by rw [hfr _ (hno _ (by omega)), hF.1], by rw [hfr _ (hno _ (by omega)), hF.2.1],
      by rw [hfr _ (hno _ (by omega)), hF.2.2.1], by rw [hfr _ (hno _ (by omega)), hF.2.2.2.1],
      by rw [hfr _ (hno _ (by omega)), hF.2.2.2.2.1], by rw [hfr _ (hno _ (by omega)), hF.2.2.2.2.2.1],
      by rw [hfr _ (hno _ (by omega)), hF.2.2.2.2.2.2.1], by rw [hfr _ (hno _ (by omega)), hF.2.2.2.2.2.2.2.1],
      by rw [hfr _ (hno _ (by omega)), hF.2.2.2.2.2.2.2.2.1], by rw [hfr _ (hno _ (by omega)), hF.2.2.2.2.2.2.2.2.2]⟩
  have hAttemptLV : LVSpec attemptBody
      (fun e => RetryInv e ∧ e rOk = .int 0)
      (fun _ e' => RetryInv e' ∧ (e' rOk = .int 0 ∨ e' rOk = .int 1))
      (fun _ => ((1 + costRandBits sl + (1 + costRandBits sl + costEvalNodeAttempt q h eT bT) : ℕ) : ENNReal)) := by
    have hR1 := progRandBits_spec rSl rS1 sub sl (by omega) (Or.inl (by omega)) (Or.inl (by omega))
    have hR2 := progRandBits_spec rSl rS2 sub sl (by omega) (Or.inl (by omega)) (Or.inl (by omega))
    have hDetLV : LVSpec attemptDet.lift
        (fun e => FixedEnv e ∧ ∃ s1 s2 : Bits (Fin ((polyWalshFamC q).r h)),
          e rS1 = valOfBits s1 ∧ e rS2 = valOfBits s2)
        (fun _ e' => RetryInv e' ∧ (e' rOk = .int 0 ∨ e' rOk = .int 1))
        (fun _ => (costEvalNodeAttempt q h eT bT : ENNReal)) := by
      intro e ⟨hF, s1, s2, hs1, hs2⟩
      have hDet := progEvalNodeAttempt_spec hq hh base eT bT T hTe hTb hTn1 s1 s2
      have hPre : e rQ = valOfNat q ∧ e rH = valOfNat h ∧ e rT = valOfDyadicMat T ∧
          e rQH = valOfNat qH ∧ e rIrred = valOfNat (CompilerMath.minIrredMask qH) ∧
          e rTW = valOfNat (Round.tW q) ∧ e rR = valOfNat R ∧ e rN = valOfNat N ∧
          e rSh = valOfNat (Round.jcL q h + 2) ∧ e rS1 = valOfBits s1 ∧ e rS2 = valOfBits s2 :=
        ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
         hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.1, hs1, hs2⟩
      obtain ⟨ht, hpost, hc⟩ := lvSpec_of_det hDet e hPre
      refine ⟨ht, fun e' hreach => ?_, hc⟩
      obtain ⟨⟨hChilds, hFlag⟩, hfr⟩ := hpost e' hreach
      have hfr' : ∀ r ∉ attemptDet.mods, e' r = e r := fun r hr => hfr r (by simpa [Stmt.mods_lift] using hr)
      have hno10 : rS1 ∉ attemptDet.mods := fun hm => by
        rcases progEvalNodeAttempt_mods _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm with
          h | h | h | h | h | h | h | ⟨ha, _⟩ <;> omega
      have hno11 : rS2 ∉ attemptDet.mods := fun hm => by
        rcases progEvalNodeAttempt_mods _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm with
          h | h | h | h | h | h | h | ⟨ha, _⟩ <;> omega
      refine ⟨⟨⟨hFix_of_attemptDet e e' hF hfr', fun h1 =>
        ⟨s1, s2, by rw [hfr' rS1 hno10, hs1], by rw [hfr' rS2 hno11, hs2], hChilds, hFlag.2.mp h1⟩⟩,
        hFlag.1.symm⟩, hfr⟩
    have hCast : (1 : ENNReal) + (costRandBits sl : ENNReal) +
        ((1 : ENNReal) + (costRandBits sl : ENNReal) + (costEvalNodeAttempt q h eT bT : ENNReal)) =
        ((1 + costRandBits sl + (1 + costRandBits sl + costEvalNodeAttempt q h eT bT) : ℕ) : ENNReal) := by
      push_cast; rfl
    rw [← hCast]
    refine lvSpec_step (lvSpec_weaken hR1 (fun _ h => h.1.1.2.2.2.2.2.2.2.2.2)
        (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
      (Mid := fun e => FixedEnv e ∧ ∃ s1 : Bits (Fin ((polyWalshFamC q).r h)), e rS1 = valOfBits s1) ?_ ?_
    · intro e e₁ ⟨⟨hF, _⟩, _⟩ ⟨ω1, hω1⟩ hfr
      refine ⟨hFix_of_rand rS1 (by omega) (by omega) e e₁ hF hfr,
        cast (by rw [hsl_eq]) ω1, ?_⟩
      rw [hω1]
      have hg : ∀ {a b : ℕ} (hab : a = b) (x : Bits (Fin a)),
          valOfBits x = valOfBits (cast (by rw [hab]) x : Bits (Fin b)) := by
        intro a b hab; subst hab; intros; rfl
      exact hg hsl_eq ω1
    · refine lvSpec_step (lvSpec_weaken hR2 (fun _ h => h.1.2.2.2.2.2.2.2.2.2)
          (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
        (Mid := fun e => FixedEnv e ∧ ∃ s1 s2 : Bits (Fin ((polyWalshFamC q).r h)),
          e rS1 = valOfBits s1 ∧ e rS2 = valOfBits s2) ?_ hDetLV
      intro e e₁ ⟨hF, s1, hs1⟩ ⟨ω2, hω2⟩ hfr
      have hno10 : rS1 ∉ (progRandBits rSl rS2 sub).mods := by
        rw [progRandBits_mods]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      refine ⟨hFix_of_rand rS2 (by omega) (by omega) e e₁ hF hfr, s1,
        cast (by rw [hsl_eq]) ω2, by rw [hfr rS1 hno10, hs1], ?_⟩
      rw [hω2]
      have hg : ∀ {a b : ℕ} (hab : a = b) (x : Bits (Fin a)),
          valOfBits x = valOfBits (cast (by rw [hab]) x : Bits (Fin b)) := by
        intro a b hab; subst hab; intros; rfl
      exact hg hsl_eq ω2
  -- Acceptance probability ≥ 1/2 via `haltE_mono_fn` + `haltE_progRandBits` ×2 + `absLocalProbC_polyWalshFamC`
  have hAttemptProb : ∀ env, RetryInv env → env rOk = .int 0 →
      ENNReal.ofReal (1 / 2) ≤ probEvent_env attemptBody env (fun e' => e' rOk = .int 1) := by
    intro env ⟨hF, _⟩ _
    unfold probEvent_env attemptBody
    let ind2 : (ℕ → Val) → ENNReal := fun e =>
      if FixedEnv e ∧ ∃ s1 s2 : Bits (Fin ((polyWalshFamC q).r h)),
          e rS1 = valOfBits s1 ∧ e rS2 = valOfBits s2 ∧ goodSeeds s1 s2 then 1 else 0
    have hind2_le : ∀ e : ℕ → Val,
        ind2 e ≤ haltE ⟨e, [attemptDet.lift], 0⟩ (fun e' _ => if e' rOk = .int 1 then (1 : ENNReal) else 0) := by
      intro e
      dsimp only [ind2]
      split_ifs with hcond
      · rcases hcond with ⟨hFe, s1, s2, hs1, hs2, hgood⟩
        have hDet := progEvalNodeAttempt_spec hq hh base eT bT T hTe hTb hTn1 s1 s2
        have hPre : e rQ = valOfNat q ∧ e rH = valOfNat h ∧ e rT = valOfDyadicMat T ∧
            e rQH = valOfNat qH ∧ e rIrred = valOfNat (CompilerMath.minIrredMask qH) ∧
            e rTW = valOfNat (Round.tW q) ∧ e rR = valOfNat R ∧ e rN = valOfNat N ∧
            e rSh = valOfNat (Round.jcL q h + 2) ∧ e rS1 = valOfBits s1 ∧ e rS2 = valOfBits s2 :=
          ⟨hFe.1, hFe.2.1, hFe.2.2.1, hFe.2.2.2.1, hFe.2.2.2.2.1, hFe.2.2.2.2.2.1,
           hFe.2.2.2.2.2.2.1, hFe.2.2.2.2.2.2.2.1, hFe.2.2.2.2.2.2.2.2.1, hs1, hs2⟩
        obtain ⟨_, hd, ⟨_, hFlag⟩, _, _⟩ := hDet e hPre
        rw [haltE_lift_of_done hd, if_pos (hFlag.2.mpr hgood)]
      · exact bot_le
    have hind2_inv : ∀ e v1 v2, ind2 (envSet (envSet e sub v1) (sub + 1) v2) = ind2 e := by
      intro e v1 v2
      have hset : ∀ r < base + 12, envSet (envSet e sub v1) (sub + 1) v2 r = e r := fun r hr => by
        rw [envSet_ne _ (by omega), envSet_ne _ (by omega)]
      have hF_iff : FixedEnv (envSet (envSet e sub v1) (sub + 1) v2) ↔ FixedEnv e := by
        simp only [FixedEnv, hset rQ (by omega), hset rH (by omega), hset rT (by omega),
          hset rQH (by omega), hset rIrred (by omega), hset rTW (by omega), hset rR (by omega),
          hset rN (by omega), hset rSh (by omega), hset rSl (by omega)]
      simp only [ind2, hF_iff, hset rS1 (by omega), hset rS2 (by omega)]
    let ind1 : (ℕ → Val) → ENNReal := fun e₁ =>
      if e₁ rSl = valOfNat sl then
        (2⁻¹ : ENNReal) ^ sl * ∑ ω2 : Bits (Fin sl), ind2 (envSet e₁ rS2 (valOfBits ω2))
      else 0
    have hind1_inv : ∀ e v1 v2, ind1 (envSet (envSet e sub v1) (sub + 1) v2) = ind1 e := by
      intro e v1 v2
      have hSl_eq : envSet (envSet e sub v1) (sub + 1) v2 rSl = e rSl := by
        rw [envSet_ne _ (by omega), envSet_ne _ (by omega)]
      simp only [ind1, hSl_eq]
      split_ifs
      · congr 1
        refine Finset.sum_congr rfl fun ω2 _ => ?_
        have hcomm : envSet (envSet (envSet e sub v1) (sub + 1) v2) rS2 (valOfBits ω2) =
            envSet (envSet (envSet e rS2 (valOfBits ω2)) sub v1) (sub + 1) v2 := by
          funext r
          by_cases h1 : r = sub + 1
          · subst h1; simp [envSet_ne _ (by omega : sub + 1 ≠ rS2), envSet_self]
          · by_cases h2 : r = sub
            · subst h2; simp [envSet_ne _ (by omega : sub ≠ rS2), envSet_ne _ h1, envSet_self]
            · by_cases h3 : r = rS2
              · subst h3; simp [envSet_ne _ h1, envSet_ne _ h2, envSet_self]
              · simp [envSet_ne _ h1, envSet_ne _ h2, envSet_ne _ h3]
        rw [hcomm, hind2_inv]
      · rfl
    have hstep2 : ∀ e₁ : ℕ → Val,
        ind1 e₁ ≤ haltE ⟨e₁, [.seq (progRandBits rSl rS2 sub) attemptDet.lift], 0⟩
          (fun e' _ => if e' rOk = .int 1 then (1 : ENNReal) else 0) := by
      intro e₁
      dsimp only [ind1]
      split_ifs with hSl
      · rw [haltE_seq_const]
        calc (2⁻¹ : ENNReal) ^ sl * ∑ ω2 : Bits (Fin sl), ind2 (envSet e₁ rS2 (valOfBits ω2))
            = haltE ⟨e₁, [progRandBits rSl rS2 sub], 0⟩ (fun e₂ _ => ind2 e₂) :=
              (haltE_progRandBits rSl rS2 sub sl e₁ (by omega) (Or.inl (by omega))
                (Or.inl (by omega)) hSl ind2 hind2_inv).symm
          _ ≤ haltE ⟨e₁, [progRandBits rSl rS2 sub], 0⟩
                (fun e₂ _ => haltE ⟨e₂, [attemptDet.lift], 0⟩
                  (fun e' _ => if e' rOk = .int 1 then (1 : ENNReal) else 0)) :=
              haltE_mono_fn _ fun e₂ _ => hind2_le e₂
      · exact bot_le
    have hmain_lb :
        (2⁻¹ : ENNReal) ^ sl * ∑ ω1 : Bits (Fin sl),
          (2⁻¹ : ENNReal) ^ sl * ∑ ω2 : Bits (Fin sl),
            ind2 (envSet (envSet env rS1 (valOfBits ω1)) rS2 (valOfBits ω2)) ≤
        haltE ⟨env, [.seq (progRandBits rSl rS1 sub)
          (.seq (progRandBits rSl rS2 sub) attemptDet.lift)], 0⟩
          (fun e' _ => if e' rOk = .int 1 then (1 : ENNReal) else 0) := by
      rw [haltE_seq_const]
      calc (2⁻¹ : ENNReal) ^ sl * ∑ ω1 : Bits (Fin sl),
              (2⁻¹ : ENNReal) ^ sl * ∑ ω2 : Bits (Fin sl),
                ind2 (envSet (envSet env rS1 (valOfBits ω1)) rS2 (valOfBits ω2))
          = (2⁻¹ : ENNReal) ^ sl * ∑ ω1 : Bits (Fin sl), ind1 (envSet env rS1 (valOfBits ω1)) := by
            congr 1; refine Finset.sum_congr rfl fun ω1 _ => ?_
            have hSl1 : envSet env rS1 (valOfBits ω1) rSl = valOfNat sl := by
              rw [envSet_ne _ (by omega)]; exact hF.2.2.2.2.2.2.2.2.2
            simp only [ind1, hSl1, ↓reduceIte]
        _ = haltE ⟨env, [progRandBits rSl rS1 sub], 0⟩ (fun e₁ _ => ind1 e₁) :=
            (haltE_progRandBits rSl rS1 sub sl env (by omega) (Or.inl (by omega))
              (Or.inl (by omega)) hF.2.2.2.2.2.2.2.2.2 ind1 hind1_inv).symm
        _ ≤ _ := haltE_mono_fn _ fun e₁ _ => hstep2 e₁
    have hdec_eq : (fun (e' : ℕ → Val) (_ : ℕ) => if e' rOk = .int 1 then (1 : ENNReal) else 0) =
        (fun (env' : ℕ → Val) (_ : ℕ) => @ite ENNReal ((fun e' => e' rOk = .int 1) env') (Classical.propDecidable _) 1 0) := by
      funext e' _; by_cases h : e' rOk = .int 1 <;> simp [h]
    rw [← hdec_eq]
    refine le_trans ?_ hmain_lb
    have hprobR := absLocalProbC_polyWalshFamC hq hh (matToIx hq hh T.toMat) hTn hTtau
    have hprobE : ENNReal.ofReal (1 / 2) ≤
        ENNReal.ofReal (((bitsLaw ((polyWalshFamC q).r h)).prod (bitsLaw ((polyWalshFamC q).r h))).P
          {sd | goodSeeds sd.1 sd.2}) := ENNReal.ofReal_le_ofReal hprobR
    refine le_trans hprobE ?_
    classical
    let rH_f := (polyWalshFamC q).r h
    have heq_P : ENNReal.ofReal (((bitsLaw rH_f).prod (bitsLaw rH_f)).P {sd | goodSeeds sd.1 sd.2}) =
        (2⁻¹ : ENNReal) ^ rH_f * ∑ s1 : Bits (Fin rH_f),
          (2⁻¹ : ENNReal) ^ rH_f * ∑ s2 : Bits (Fin rH_f),
            if goodSeeds s1 s2 then (1 : ENNReal) else 0 := by
      unfold FinLaw.P FinLaw.prod bitsLaw
      dsimp only
      rw [Fintype.sum_prod_type]
      rw [ENNReal.ofReal_sum_of_nonneg (fun s1 _ => Finset.sum_nonneg fun s2 _ => by split_ifs <;> positivity),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun s1 _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun s2 _ => by split_ifs <;> positivity),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s2 _ => ?_
      simp only [Set.mem_setOf_eq]
      split_ifs with hg
      · rw [mul_one, ENNReal.ofReal_mul (by positivity), one_div,
          ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_ofNat, ENNReal.inv_pow]
      · simp
    rw [heq_P]
    have hcast_eq : ∀ {a b : ℕ} (hab : a = b) (G : Bits (Fin a) → Bits (Fin a) → ENNReal),
        (2⁻¹ : ENNReal) ^ a * ∑ s1 : Bits (Fin a), (2⁻¹ : ENNReal) ^ a * ∑ s2 : Bits (Fin a), G s1 s2 =
        (2⁻¹ : ENNReal) ^ b * ∑ ω1 : Bits (Fin b), (2⁻¹ : ENNReal) ^ b * ∑ ω2 : Bits (Fin b),
          G (cast (by rw [hab]) ω1) (cast (by rw [hab]) ω2) := by
      intro a b hab; subst hab; intros; rfl
    rw [hcast_eq hsl_eq.symm (fun s1 s2 => if goodSeeds s1 s2 then (1 : ENNReal) else 0)]
    refine mul_le_mul_left' (Finset.sum_le_sum fun ω1 _ => mul_le_mul_left' (Finset.sum_le_sum fun ω2 _ => ?_) _) _
    split_ifs with hg
    · have hcond : FixedEnv (envSet (envSet env rS1 (valOfBits ω1)) rS2 (valOfBits ω2)) ∧
          ∃ s1 s2 : Bits (Fin ((polyWalshFamC q).r h)),
            envSet (envSet env rS1 (valOfBits ω1)) rS2 (valOfBits ω2) rS1 = valOfBits s1 ∧
            envSet (envSet env rS1 (valOfBits ω1)) rS2 (valOfBits ω2) rS2 = valOfBits s2 ∧
            goodSeeds s1 s2 := by
        have hF' : FixedEnv (envSet (envSet env rS1 (valOfBits ω1)) rS2 (valOfBits ω2)) := by
          have hset : ∀ r < base + 10, envSet (envSet env rS1 (valOfBits ω1)) rS2 (valOfBits ω2) r = env r :=
            fun r hr => by rw [envSet_ne _ (by omega), envSet_ne _ (by omega)]
          exact ⟨by rw [hset _ (by omega)]; exact hF.1, by rw [hset _ (by omega)]; exact hF.2.1,
            by rw [hset _ (by omega)]; exact hF.2.2.1, by rw [hset _ (by omega)]; exact hF.2.2.2.1,
            by rw [hset _ (by omega)]; exact hF.2.2.2.2.1, by rw [hset _ (by omega)]; exact hF.2.2.2.2.2.1,
            by rw [hset _ (by omega)]; exact hF.2.2.2.2.2.2.1, by rw [hset _ (by omega)]; exact hF.2.2.2.2.2.2.2.1,
            by rw [hset _ (by omega)]; exact hF.2.2.2.2.2.2.2.2.1, by rw [hset _ (by omega)]; exact hF.2.2.2.2.2.2.2.2.2⟩
        have hcast_val : ∀ {a b : ℕ} (hab : a = b) (x : Bits (Fin a)),
            valOfBits x = valOfBits (cast (by rw [hab]) x : Bits (Fin b)) := by
          intro a b hab; subst hab; intros; rfl
        exact ⟨hF', cast (by rw [hsl_eq]) ω1, cast (by rw [hsl_eq]) ω2,
          by rw [envSet_ne _ (by omega : rS1 ≠ rS2), envSet_self]; exact hcast_val hsl_eq ω1,
          by rw [envSet_self]; exact hcast_val hsl_eq ω2, hg⟩
      simp only [ind2, if_pos hcond]; exact le_rfl
    · exact bot_le
  -- Step C: Apply `lvSpec_retry` and chain setup ;; retry ;; output copies!
  have hRetry := lvSpec_retry rOk attemptBody RetryInv
    ((1 + costRandBits sl + (1 + costRandBits sl + costEvalNodeAttempt q h eT bT) : ℕ) : ENNReal)
    hAttemptLV hAttemptProb
  have hCopyS1_bl : ∀ s : Bits (Fin ((polyWalshFamC q).r h)),
      (valOfBits s).bitLen ≤ 300 * (q + 1) ^ 3 := fun s => by
    have h1 := bitLen_valOfBits_le s
    have h2 : (polyWalshFamC q).r h ≤ 68 * (q + 1) ^ 3 := polyWalshFamC_r_le hq hh
    have hq1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have hCopyChilds_bl : ∀ s1 s2 : Bits (Fin ((polyWalshFamC q).r h)),
      (valOfFinVec valOfDyadicMat (childOfSeeds s1 s2)).bitLen ≤
        15 * (N1 + 1) ^ 2 * (eT + 16 * (q + 1) ^ 2 + q + 14) := by
    intro s1 s2
    have hds := downward_step_bounds hq hh T eT hTe hTn1 s1 s2
    have hRN_eq : R * N = N1 := by
      show 2 ^ Round.uB q h * 2 ^ Round.bB q h = 2 ^ Round.bB q (h + 1)
      rw [← pow_add, bB_succ hq hh]
    have hent : ∀ k : Fin (R * R),
        (valOfDyadicMat (childOfSeeds s1 s2 k)).bitLen ≤
          3 * (N + 1) ^ 2 * (eT + 16 * (q + 1) ^ 2 + q + 14) := by
      intro k
      let i : Fin R := ⟨k.val / R, Nat.div_lt_of_lt_mul k.isLt⟩
      let j : Fin R := ⟨k.val % R, Nat.mod_lt _ hR_pos⟩
      have hcb : (childOfSeeds s1 s2 k).maxBitLen ≤ eT + 16 * (q + 1) ^ 2 + q + 4 :=
        (hds.2.2.2 i j).2.1
      have h1 := bitLen_valOfDyadicMat_le (childOfSeeds s1 s2 k)
      have h2 : 3 * (childOfSeeds s1 s2 k).maxBitLen + 8 ≤
          3 * (eT + 16 * (q + 1) ^ 2 + q + 4) + 8 := by omega
      have h3 := Nat.mul_le_mul_left N h2
      have h4 := Nat.mul_le_mul_left N (Nat.add_le_add_left h3 2)
      have h5 : 1 + N * (2 + N * (3 * (eT + 16 * (q + 1) ^ 2 + q + 4) + 8)) =
          1 + 2 * N + N ^ 2 * (3 * (eT + 16 * (q + 1) ^ 2 + q + 4) + 8) := by ring
      nlinarith only [h1, h4, h5]
    have h1 := bitLen_valOfFinVec_le hent
    have hN_pos : 1 ≤ N := Nat.one_le_two_pow
    have hRle : R ≤ N1 := by rw [← hRN_eq]; exact Nat.le_mul_of_pos_right R hN_pos
    have hRN2 : R * (N + 1) ≤ 2 * N1 := by
      have : R * (N + 1) = R * N + R := by ring
      omega
    have h4 : (R * (N + 1)) ^ 2 ≤ 4 * N1 ^ 2 := by
      calc (R * (N + 1)) ^ 2 ≤ (2 * N1) ^ 2 := Nat.pow_le_pow_left hRN2 2
        _ = 4 * N1 ^ 2 := by ring
    have h5 : 1 + (R * R) * (1 + 3 * (N + 1) ^ 2 * (eT + 16 * (q + 1) ^ 2 + q + 14)) =
        1 + R * R + 3 * (R * (N + 1)) ^ 2 * (eT + 16 * (q + 1) ^ 2 + q + 14) := by ring
    have h6 : 3 * (R * (N + 1)) ^ 2 * (eT + 16 * (q + 1) ^ 2 + q + 14) ≤
        12 * N1 ^ 2 * (eT + 16 * (q + 1) ^ 2 + q + 14) :=
      Nat.mul_le_mul_right _ (by nlinarith only [h4])
    have hRR : R * R ≤ N1 ^ 2 := by nlinarith only [hRle]
    have hN1_pos : 1 ≤ N1 := Nat.one_le_two_pow
    have hN1sq : N1 ^ 2 ≤ (N1 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith only [h1, h5, h6, hRR, hN1_pos, hN1sq]
  refine lvSpec_weaken_const (B₁ := 1 + ((4 * (N1 + 1) ^ 2 * (bT + 10) + 10000 * (q + 2) ^ 2 : ℕ) : ENNReal) +
      (1 + 2 * (((1 + costRandBits sl + (1 + costRandBits sl + costEvalNodeAttempt q h eT bT) : ℕ) : ENNReal) +
        (retryGuardCost : ENNReal)) +
        (1 + ((300 * (q + 1) ^ 3 : ℕ) : ENNReal) +
          (1 + ((300 * (q + 1) ^ 3 : ℕ) : ENNReal) +
            ((15 * (N1 + 1) ^ 2 * (eT + 16 * (q + 1) ^ 2 + q + 14) : ℕ) : ENNReal))))) ?_ ?_
  · refine lvSpec_step (lvSpec_of_det hSetupSpec)
      (Mid := fun e => RetryInv e ∧ (e rOk = .int 0 ∨ e rOk = .int 1))
      (fun _ _ _ ⟨hI, h0⟩ _ => ⟨hI, Or.inl h0⟩) ?_
    refine lvSpec_step hRetry
      (Mid := fun e => ∃ s1 s2 : Bits (Fin ((polyWalshFamC q).r h)),
        e rS1 = valOfBits s1 ∧ e rS2 = valOfBits s2 ∧
        e rChilds = valOfFinVec valOfDyadicMat (childOfSeeds s1 s2) ∧ goodSeeds s1 s2)
      (fun _ _ _ ⟨⟨_, hImp⟩, h1⟩ _ => hImp h1) ?_
    refine lvSpec_step_assign (B₁ := 300 * (q + 1) ^ 3)
      (Mid := fun e => ∃ s1 s2 : Bits (Fin ((polyWalshFamC q).r h)),
        e outS1Reg = valOfBits s1 ∧ e rS2 = valOfBits s2 ∧
        e rChilds = valOfFinVec valOfDyadicMat (childOfSeeds s1 s2) ∧ goodSeeds s1 s2) ?_ ?_
    · intro e ⟨s1, s2, hs1, hs2, hch, hgd⟩
      refine ⟨⟨s1, s2, by rw [envSet_self]; simp [evalExpr, hs1],
        by rw [envSet_ne _ (hne outS1Reg hos1_out 11 (by omega)).symm, hs2],
        by rw [envSet_ne _ (hne outS1Reg hos1_out 17 (by omega)).symm, hch], hgd⟩,
        by simp only [evalExpr, hs1]; exact hCopyS1_bl s1⟩
    · refine lvSpec_step_assign (B₁ := 300 * (q + 1) ^ 3)
        (Mid := fun e => ∃ s1 s2 : Bits (Fin ((polyWalshFamC q).r h)),
          e outS1Reg = valOfBits s1 ∧ e outS2Reg = valOfBits s2 ∧
          e rChilds = valOfFinVec valOfDyadicMat (childOfSeeds s1 s2) ∧ goodSeeds s1 s2) ?_ ?_
      · intro e ⟨s1, s2, hs1, hs2, hch, hgd⟩
        refine ⟨⟨s1, s2, by rw [envSet_ne _ hos1_ne_2, hs1],
          by rw [envSet_self]; simp [evalExpr, hs2],
          by rw [envSet_ne _ (hne outS2Reg hos2_out 17 (by omega)).symm, hch], hgd⟩,
          by simp only [evalExpr, hs2]; exact hCopyS1_bl s2⟩
      · refine lvSpec_weaken (lvSpec_of_det (detSpec_last_assign (B := 15 * (N1 + 1) ^ 2 * (eT + 16 * (q + 1) ^ 2 + q + 14)) ?_))
          (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
        intro e ⟨s1, s2, hs1, hs2, hch, hgd⟩
        have hds := downward_step_bounds hq hh T eT hTe hTn1 s1 s2
        refine ⟨⟨s1, s2, childOfSeeds s1 s2,
          by rw [envSet_ne _ hos1_ne_c, hs1],
          by rw [envSet_ne _ hos2_ne_c, hs2],
          by rw [envSet_self]; simp [evalExpr, hch], ?_⟩,
          by simp only [evalExpr, hch]; exact hCopyChilds_bl s1 s2⟩
        intro i j
        have hk_lt : i.val * R + j.val < R * R :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
            (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right R i.isLt)
        have hdiv : (i.val * R + j.val) / R = i.val := by
          rw [Nat.mul_comm i.val R, Nat.mul_add_div hR_pos, Nat.div_eq_of_lt j.isLt, add_zero]
        have hmod : (i.val * R + j.val) % R = j.val := by
          rw [Nat.mul_comm i.val R, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        have hIJ := hds.2.2.2 i j
        have hG := hgd (i, j)
        have hidx_i : (⟨(i.val * R + j.val) / R, Nat.div_lt_of_lt_mul hk_lt⟩ : Fin R) = i := Fin.ext hdiv
        have hidx_j : (⟨(i.val * R + j.val) % R, Nat.mod_lt _ hR_pos⟩ : Fin R) = j := Fin.ext hmod
        dsimp only [childOfSeeds]
        rw [hidx_i, hidx_j]
        refine ⟨hIJ.1, hIJ.2.1, hIJ.2.2, ?_, ?_⟩
        · rw [hIJ.2.2]; exact hG.1
        · rw [hIJ.2.2]; exact hG.2
  · have hnat : 1 + (4 * (N1 + 1) ^ 2 * (bT + 10) + 10000 * (q + 2) ^ 2) +
        (1 + 2 * ((1 + costRandBits sl + (1 + costRandBits sl + costEvalNodeAttempt q h eT bT)) +
          retryGuardCost) +
          (1 + 300 * (q + 1) ^ 3 +
            (1 + 300 * (q + 1) ^ 3 +
              15 * (N1 + 1) ^ 2 * (eT + 16 * (q + 1) ^ 2 + q + 14)))) ≤
        costFindNodeSeeds q h eT bT := by
      dsimp only [costFindNodeSeeds, retryGuardCost]
      have h1 : 4 * (N1 + 1) ^ 2 * (bT + 10) + 15 * (N1 + 1) ^ 2 * (eT + 16 * (q + 1) ^ 2 + q + 14) ≤
          20 * (N1 + 1) ^ 2 * (eT + bT + 16 * (q + 1) ^ 2 + q + 20) := by
        let M := (N1 + 1) ^ 2 * (eT + bT + 16 * (q + 1) ^ 2 + q + 20)
        have ha : 4 * (N1 + 1) ^ 2 * (bT + 10) ≤ 4 * M := by
          calc 4 * (N1 + 1) ^ 2 * (bT + 10) = 4 * ((N1 + 1) ^ 2 * (bT + 10)) := by ring
            _ ≤ 4 * M := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (by omega))
        have hb : 15 * (N1 + 1) ^ 2 * (eT + 16 * (q + 1) ^ 2 + q + 14) ≤ 15 * M := by
          calc 15 * (N1 + 1) ^ 2 * (eT + 16 * (q + 1) ^ 2 + q + 14) =
                15 * ((N1 + 1) ^ 2 * (eT + 16 * (q + 1) ^ 2 + q + 14)) := by ring
            _ ≤ 15 * M := Nat.mul_le_mul_left 15 (Nat.mul_le_mul_left _ (by omega))
        have hc : 20 * (N1 + 1) ^ 2 * (eT + bT + 16 * (q + 1) ^ 2 + q + 20) = 20 * M := by
          dsimp only [M]; ring
        omega
      dsimp only [sl, qH, N1] at h1 ⊢
      have hq3 : 2000 * (q + 1) ^ 3 + 12000 * (q + 2) ^ 2 ≥ 600 * (q + 1) ^ 3 + 10000 * (q + 2) ^ 2 + 100 := by
        have : 100 ≤ (q + 2) ^ 2 := by nlinarith only [hq]
        omega
      omega
    exact le_trans (by push_cast; exact le_rfl) (Nat.cast_le.mpr hnat)

attribute [irreducible] progFindNodeSeeds

/-- Pointwise update of a `SeedLevels q` table at height `h` and node index `p`. -/
noncomputable def updateSeed {q : ℕ} (seeds : SeedLevels q)
    (h : Fin (Depth.kk q + 1)) (p : Fin (nodeCnt q (Depth.kk q - h.val)))
    (sd : Round.SeedPair (polyWalshFamC q) h.val) : SeedLevels q :=
  fun h' p' =>
    if hh' : h' = h then
      if p'.val = p.val then hh' ▸ sd else seeds h' p'
    else seeds h' p'

lemma updateSeed_eq_self {q : ℕ} (seeds : SeedLevels q)
    (h : Fin (Depth.kk q + 1)) (p : Fin (nodeCnt q (Depth.kk q - h.val)))
    (sd : Round.SeedPair (polyWalshFamC q) h.val) :
    updateSeed seeds h p sd h p = sd := by
  simp [updateSeed]

lemma updateSeed_ne_h {q : ℕ} (seeds : SeedLevels q)
    (h h' : Fin (Depth.kk q + 1)) (hne : h' ≠ h)
    (p : Fin (nodeCnt q (Depth.kk q - h.val))) (p' : Fin (nodeCnt q (Depth.kk q - h'.val)))
    (sd : Round.SeedPair (polyWalshFamC q) h.val) :
    updateSeed seeds h p sd h' p' = seeds h' p' := by
  simp [updateSeed, hne]

lemma updateSeed_ne_p {q : ℕ} (seeds : SeedLevels q)
    (h : Fin (Depth.kk q + 1)) (p p' : Fin (nodeCnt q (Depth.kk q - h.val)))
    (hne : p'.val ≠ p.val) (sd : Round.SeedPair (polyWalshFamC q) h.val) :
    updateSeed seeds h p sd h p' = seeds h p' := by
  simp [updateSeed, hne]

/-- Updating a seed at height `h` (depth `d = kk - h`) does not alter `nodeTgtAt` at any depth
`j ≤ d`. -/
lemma nodeTgtAt_updateSeed_le {q : ℕ} (hq : 4095 ≤ q) (seeds : SeedLevels q)
    (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1))
    (h : Fin (Depth.kk q + 1)) (p : Fin (nodeCnt q (Depth.kk q - h.val)))
    (sd : Round.SeedPair (polyWalshFamC q) h.val) :
    ∀ (j hj : ℕ) (hsum : j + hj = Depth.kk q + 1), j ≤ Depth.kk q - h.val →
      ∀ (k : Fin (nodeCnt q j)),
        nodeTgtAt hq (updateSeed seeds h p sd) A_ix j hj hsum k =
          nodeTgtAt hq seeds A_ix j hj hsum k
  | 0, _, _, _, _ => rfl
  | j + 1, hj, hsum, hle, k => by
    rw [nodeTgtAt.eq_2, nodeTgtAt.eq_2]
    have hne : (⟨hj, by omega⟩ : Fin (Depth.kk q + 1)) ≠ h := by
      intro heq
      have hval : hj = h.val := congrArg Fin.val heq
      omega
    rw [updateSeed_ne_h seeds h ⟨hj, by omega⟩ hne,
      nodeTgtAt_updateSeed_le hq seeds A_ix h p sd j (hj + 1) (by omega) (by omega)]

/-- Updating a seed at height `h` and node `p` leaves children of all other nodes `p' ≠ p` at
depth `d + 1` unchanged. -/
lemma nodeTgtAt_updateSeed_other_child {q : ℕ} (hq : 4095 ≤ q) (seeds : SeedLevels q)
    (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1))
    {d h : ℕ} (hdh : d + (h + 1) = Depth.kk q + 1)
    (p p' : Fin (nodeCnt q d)) (hne : p'.val ≠ p.val)
    (sd : Round.SeedPair (polyWalshFamC q) h) (i j : Fin ((Round.shp q).R h)) :
    let hFin : Fin (Depth.kk q + 1) := ⟨h, by omega⟩
    let pFin : Fin (nodeCnt q (Depth.kk q - hFin.val)) := ⟨p.val, by rw [show Depth.kk q - hFin.val = d by dsimp only [hFin]; omega]; exact p.isLt⟩
    nodeTgtAt hq (updateSeed seeds hFin pFin sd) A_ix (d + 1) h (by omega)
        ⟨childIdx q h p'.val i.val j.val, childIdx_lt hdh p' i j⟩ =
      nodeTgtAt hq seeds A_ix (d + 1) h (by omega)
        ⟨childIdx q h p'.val i.val j.val, childIdx_lt hdh p' i j⟩ := by
  intro hFin pFin
  rw [nodeTgtAt_child hq (updateSeed seeds hFin pFin sd) A_ix hdh p' i j,
    nodeTgtAt_child hq seeds A_ix hdh p' i j,
    nodeTgtAt_updateSeed_le hq seeds A_ix hFin pFin sd d (h + 1) hdh (by dsimp only [hFin]; omega) p']
  congr 2
  exact updateSeed_ne_p seeds hFin pFin _ hne sd

/-- Updating a seed at height `h` and node `p` sets child `(i, j)` of `p` to `Round.tgt` with `sd`. -/
lemma nodeTgtAt_updateSeed_self_child {q : ℕ} (hq : 4095 ≤ q) (seeds : SeedLevels q)
    (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1))
    {d h : ℕ} (hdh : d + (h + 1) = Depth.kk q + 1)
    (p : Fin (nodeCnt q d)) (sd : Round.SeedPair (polyWalshFamC q) h)
    (i j : Fin ((Round.shp q).R h)) :
    let hFin : Fin (Depth.kk q + 1) := ⟨h, by omega⟩
    let pFin : Fin (nodeCnt q (Depth.kk q - hFin.val)) := ⟨p.val, by rw [show Depth.kk q - hFin.val = d by dsimp only [hFin]; omega]; exact p.isLt⟩
    nodeTgtAt hq (updateSeed seeds hFin pFin sd) A_ix (d + 1) h (by omega)
        ⟨childIdx q h p.val i.val j.val, childIdx_lt hdh p i j⟩ =
      Round.tgt (Round.alS q) (nodeTC hq sd) (nodeTgtAt hq seeds A_ix d (h + 1) hdh p) (i, j) := by
  intro hFin pFin
  rw [nodeTgtAt_child hq (updateSeed seeds hFin pFin sd) A_ix hdh p i j,
    nodeTgtAt_updateSeed_le hq seeds A_ix hFin pFin sd d (h + 1) hdh (by dsimp only [hFin]; omega) p]
  have hsd : updateSeed seeds hFin pFin sd hFin pFin = sd := updateSeed_eq_self seeds hFin pFin sd
  congr 2

/-- Additive top-down exponent bound across all `kk q + 1` levels. -/
def eTop (q bA : ℕ) : ℕ :=
  bA + (Depth.kk q + 1) * 16 * (q + 1) ^ 2

/-- Additive top-down `maxBitLen` bound across all `kk q + 1` levels. -/
def bTop (q bA : ℕ) : ℕ :=
  eTop q bA + q + 4

/-- Sum over all heights of `costFindNodeSeeds` at the uniform precision bound `(eTop, bTop)`. -/
def costNodeUniform (q bA : ℕ) : ℕ :=
  ∑ h ∈ Finset.range (Depth.kk q + 1), costFindNodeSeeds q h (eTop q bA) (bTop q bA)

lemma costFindNodeSeeds_le_uniform (q bA h : ℕ) (hh : h < Depth.kk q + 1) :
    costFindNodeSeeds q h (eTop q bA) (bTop q bA) ≤ costNodeUniform q bA :=
  Finset.single_le_sum (f := fun j => costFindNodeSeeds q j (eTop q bA) (bTop q bA))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hh)

/-- Top-down Las Vegas tree-balancing program: starting from `[A]` at depth `0`, traverses depths
`d = 0 .. kk q` calling `progFindNodeSeeds` on every node `p < nodeCnt q d`, collects the seed
pairs level-by-level into `outSeedsReg` (`valOfSeedLevels seeds`), and writes the flat array of
`nodeCnt q (kk q + 1)` balanced leaf targets into `outLeafTgtsReg`.
Uses 94 scratch registers `[base, base + 94)`. -/
def progBuildTree (qReg aReg schedReg irredTblReg outSeedsReg outLeafTgtsReg base : ℕ) : RandomProg :=
  let rKk := base
  let rKk1 := base + 1
  let rD := base + 2
  let rH := base + 3
  let rCurTgts := base + 4
  let rSeedsAll := base + 5
  let rLevelSeeds := base + 6
  let rNextTgts := base + 7
  let rNodeCnt := base + 8
  let rP := base + 9
  let rCurT := base + 10
  let rS1 := base + 11
  let rS2 := base + 12
  let rChilds := base + 13
  let rPair := base + 14
  let sub := base + 15
  let nodeBody : RandomProg :=
    .seq (.assign rCurT (.get (.var rCurTgts) (.var rP)))
      (.seq (progFindNodeSeeds qReg rH rCurT schedReg irredTblReg rS1 rS2 rChilds sub)
        (.seq (.assign rPair (.push (.push .emptyArr (.var rS1)) (.var rS2)))
          (.seq (.assign rLevelSeeds (.push (.var rLevelSeeds) (.var rPair)))
            (progAppendArr rChilds rNextTgts sub).lift)))
  let depthBody : RandomProg :=
    .seq (.assign rH (.sub (.var rKk) (.var rD)))
      (.seq (.assign rLevelSeeds .emptyArr)
        (.seq (.assign rNextTgts .emptyArr)
          (.seq (.assign rNodeCnt (.len (.var rCurTgts)))
            (.seq (progForLV rP rNodeCnt nodeBody)
              (.seq (.assign rSeedsAll (.push (.var rSeedsAll) (.var rLevelSeeds)))
                (.assign rCurTgts (.var rNextTgts)))))))
  .seq (.assign rKk (.get (.var schedReg) (.const 2)))
    (.seq (.assign rKk1 (.add (.var rKk) (.const 1)))
      (.seq (.assign rCurTgts (.push .emptyArr (.var aReg)))
        (.seq (.assign rSeedsAll .emptyArr)
          (.seq (progForLV rD rKk1 depthBody)
            (.seq (.assign outSeedsReg (.var rSeedsAll))
              (.assign outLeafTgtsReg (.var rCurTgts)))))))

lemma progBuildTree_mods (qReg aReg schedReg irredTblReg outSeedsReg outLeafTgtsReg base : ℕ) :
    ∀ r ∈ (progBuildTree qReg aReg schedReg irredTblReg outSeedsReg outLeafTgtsReg base).mods,
      r = outSeedsReg ∨ r = outLeafTgtsReg ∨ InBlock r base 94 := by
  intro r hr
  unfold progBuildTree at hr
  simp only [progForLV_mods, mods_seq, mods_while, mods_assign, Stmt.mods_lift, Finset.mem_union,
    Finset.mem_singleton] at hr
  rcases hr with h1 | h2 | h3 | h4 | hLoop | hOut
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rcases hLoop with h | h | h | h | h | hInner | h | h
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · rcases hInner with h | h | hfn | h | h | hap
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · have hfn' := progFindNodeSeeds_mods _ _ _ _ _ _ _ _ _ r hfn
        rcases hfn' with h | h | h | ⟨ha, hb⟩ <;> exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · have hap' := progAppendArr_mods _ _ _ r hap
        rcases hap' with h | ⟨ha, hb⟩ <;> exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rcases hOut with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- Expected polynomial bit-cost upper bound for `progBuildTree`. -/
def costBuildTree (q bA : ℕ) : ℕ :=
  let N := 2 ^ q
  let B_tgts := 5 * (N + 1) ^ 2 * (bTop q bA + 10)
  let B_seedL := 700 * (N + 1) ^ 2 * (q + 1) ^ 3
  let B_app := costAppendArr (N * N) (15 * (N + 1) ^ 2 * (bTop q bA + 10)) B_tgts
    (4 * (N + 1) ^ 2 * (bTop q bA + 10))
  (q + 2) * ((N * N + 1) * (costNodeUniform q bA + B_app + 4 * B_tgts + 4 * B_seedL +
    2000 * (q + 2) ^ 3 + 20 * (N * N + 2)) + 4 * (q + 2) * B_seedL + 4 * B_tgts + 2000 * (q + 2) ^ 2) +
    10 * (q + 2) * B_seedL + 10 * B_tgts + 2000 * (q + 2) ^ 2

lemma costExtractAndCheckChilds_mono_b {q R N b₁ b₂ sh : ℕ} (hb : b₁ ≤ b₂) :
    costExtractAndCheckChilds q R N b₁ sh ≤ costExtractAndCheckChilds q R N b₂ sh := by
  unfold costExtractAndCheckChilds
  have h1 := costExtractScaledCell_mono_b (R := R) (N := N) (sh := sh) hb
  have h2 := costChildEnvTest_mono_b (m := N) (l := q) (show b₁ + sh ≤ b₂ + sh by omega)
  have h3 := Nat.mul_le_mul_left (50 * (R * N + 1) ^ 2) (show b₁ + sh + 10 ≤ b₂ + sh + 10 by omega)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 200

lemma costFindNodeSeeds_mono_eT {q h e₁ e₂ bT : ℕ} (he : e₁ ≤ e₂) :
    costFindNodeSeeds q h e₁ bT ≤ costFindNodeSeeds q h e₂ bT := by
  dsimp only [costFindNodeSeeds, costEvalNodeAttempt]
  have h1 := costExtractAndCheckChilds_mono_b (q := q) (R := (Round.shp q).R h)
    (N := 2 ^ Round.bB q h) (sh := Round.jcL q h + 2) (show e₁ + 16 * (q + 1) ^ 2 + 2 ≤ e₂ + 16 * (q + 1) ^ 2 + 2 by omega)
  have h2 := Nat.mul_le_mul_left (20 * (2 ^ Round.bB q (h + 1) + 1) ^ 2)
    (show e₁ + bT + 16 * (q + 1) ^ 2 + q + 20 ≤ e₂ + bT + 16 * (q + 1) ^ 2 + q + 20 by omega)
  omega

lemma costAppendArr_mono_n {n₁ n₂ a b c : ℕ} (h : n₁ ≤ n₂) :
    costAppendArr n₁ a b c ≤ costAppendArr n₂ a b c := by
  unfold costAppendArr
  have h1 : n₁ + 1 ≤ n₂ + 1 := by omega
  have h2 : 2 * n₁ * (c + 2) ≤ 2 * n₂ * (c + 2) := Nat.mul_le_mul_right _ (by omega)
  have h3 := Nat.mul_le_mul h1 (show 2 * a + 2 * b + 2 * n₁ * (c + 2) + 4 * c + 20 * (n₁ + 2) ≤
      2 * a + 2 * b + 2 * n₂ * (c + 2) + 4 * c + 20 * (n₂ + 2) by omega)
  omega

private noncomputable def btLevelVal {q : ℕ} (seeds : SeedLevels q) (d : Fin (Depth.kk q + 1)) : Val :=
  let kk := Depth.kk q
  let h : Fin (kk + 1) := ⟨kk - d.val, by omega⟩
  have hd_eq : kk - h.val = d.val := by dsimp only [h]; omega
  valOfFinVec (fun sd : Round.SeedPair (polyWalshFamC q) h.val => valOfPair (valOfBits sd.1) (valOfBits sd.2))
    (fun p : Fin (nodeCnt q d.val) => seeds h ⟨p.val, by rw [hd_eq]; exact p.isLt⟩)

private def btFix (q qReg schedReg irredTblReg base : ℕ) (e : ℕ → Val) : Prop :=
  e qReg = valOfNat q ∧ e schedReg = valOfSchedule q ∧ e irredTblReg = valOfIrredTable q ∧
  e base = valOfNat (Depth.kk q) ∧ e (base + 1) = valOfNat (Depth.kk q + 1)

private def btNodeBody (qReg schedReg irredTblReg base : ℕ) : RandomProg :=
  let rH := base + 3; let rCurTgts := base + 4; let rLevelSeeds := base + 6
  let rNextTgts := base + 7; let rP := base + 9; let rCurT := base + 10
  let rS1 := base + 11; let rS2 := base + 12; let rChilds := base + 13
  let rPair := base + 14; let sub := base + 15
  .seq (.assign rCurT (.get (.var rCurTgts) (.var rP)))
    (.seq (progFindNodeSeeds qReg rH rCurT schedReg irredTblReg rS1 rS2 rChilds sub)
      (.seq (.assign rPair (.push (.push .emptyArr (.var rS1)) (.var rS2)))
        (.seq (.assign rLevelSeeds (.push (.var rLevelSeeds) (.var rPair)))
          (progAppendArr rChilds rNextTgts sub).lift)))

private def btBNode (q bA : ℕ) : ℕ :=
  let N := 2 ^ q
  let B_tgts := 5 * (N + 1) ^ 2 * (bTop q bA + 10)
  let B_seedL := 700 * (N + 1) ^ 2 * (q + 1) ^ 3
  let B_app := costAppendArr (N * N) (15 * (N + 1) ^ 2 * (bTop q bA + 10)) B_tgts
    (4 * (N + 1) ^ 2 * (bTop q bA + 10))
  1 + (2 * B_tgts + 2 * (N * N) + 6) +
    (1 + costNodeUniform q bA +
      (1 + (1800 * (q + 1) ^ 3 + 20) +
        (1 + (2 * B_seedL + 1200 * (q + 1) ^ 3 + 20) + B_app)))

private def btInnerInv {q : ℕ} (hq : 4095 ≤ q) (qReg schedReg irredTblReg base bA : ℕ)
    (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1)) (d : ℕ) (hd : d < Depth.kk q + 1)
    (p : ℕ) (env : ℕ → Val) : Prop :=
  let kk := Depth.kk q; let kk1 := kk + 1
  let h := kk - d
  have hh : h < kk1 := by omega
  have hdh : d + (h + 1) = kk1 := by omega
  let R := (Round.shp q).R h
  let Nh := 2 ^ Round.bB q h
  let M := nodeCnt q d
  have hM1_eq : nodeCnt q (d + 1) = M * (R * R) := rfl
  btFix q qReg schedReg irredTblReg base env ∧ env (base + 3) = valOfNat h ∧
  ∃ (hp : p ≤ M) (seeds : SeedLevels q)
    (tgts : Fin M → DyadicMat (2 ^ Round.bB q (h + 1)))
    (nextArr : Fin (p * (R * R)) → DyadicMat Nh),
    env (base + 5) = partialRow (btLevelVal seeds) d (le_of_lt hd) ∧
    env (base + 4) = valOfFinVec valOfDyadicMat tgts ∧
    env (base + 6) = partialRow (fun idx : Fin M =>
      let hFin : Fin kk1 := ⟨h, hh⟩
      let idx' : Fin (nodeCnt q (kk - hFin.val)) := ⟨idx.val, by rw [show kk - hFin.val = d by dsimp only [hFin]; omega]; exact idx.isLt⟩
      valOfPair (valOfBits (seeds hFin idx').1) (valOfBits (seeds hFin idx').2)) p hp ∧
    env (base + 7) = valOfFinVec valOfDyadicMat nextArr ∧
    (∀ (j hj : ℕ) (hsum : j + hj = kk1), j ≤ d → ∀ q0 : Fin (nodeCnt q j),
      ‖nodeTgtAt hq seeds A_ix j hj hsum q0‖ ≤ Round.aS q hj ∧
      Round.tau ((Round.shp q).dim hj) (nodeTgtAt hq seeds A_ix j hj hsum q0) ≤ Round.tauS q hj) ∧
    (∀ q0 : Fin M,
      matToIx hq hh (tgts q0).toMat = nodeTgtAt hq seeds A_ix d (h + 1) hdh q0 ∧
      (∀ x y, (tgts q0 x y).e ≤ bA + d * 16 * (q + 1) ^ 2) ∧
      (tgts q0).maxBitLen ≤ bA + d * 16 * (q + 1) ^ 2 + q + 4) ∧
    (∀ k : Fin (p * (R * R)),
      let k' : Fin (nodeCnt q (d + 1)) := ⟨k.val, by
        rw [hM1_eq]; exact lt_of_lt_of_le k.isLt (Nat.mul_le_mul_right _ hp)⟩
      matToIx hq (Nat.le_of_lt hh) (nextArr k).toMat =
        nodeTgtAt hq seeds A_ix (d + 1) h (by omega) k' ∧
      (∀ x y, (nextArr k x y).e ≤ bA + (d + 1) * 16 * (q + 1) ^ 2) ∧
      (nextArr k).maxBitLen ≤ bA + (d + 1) * 16 * (q + 1) ^ 2 + q + 4 ∧
      ‖matToIx hq (Nat.le_of_lt hh) (nextArr k).toMat‖ ≤ Round.aS q h ∧
      Round.tau ((Round.shp q).dim h) (matToIx hq (Nat.le_of_lt hh) (nextArr k).toMat) ≤ Round.tauS q h)

private lemma progBuildTree_nodeStep_spec {q : ℕ} (hq : 4095 ≤ q)
    (qReg schedReg irredTblReg base bA : ℕ)
    (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1))
    (hq_out : OutBlock qReg base 94) (hs_out : OutBlock schedReg base 94)
    (hi_out : OutBlock irredTblReg base 94)
    (d : ℕ) (hd : d < Depth.kk q + 1) (p : ℕ) (hp : p < nodeCnt q d) :
    LVSpec (btNodeBody qReg schedReg irredTblReg base)
      (fun env => btInnerInv hq qReg schedReg irredTblReg base bA A_ix d hd p env ∧
        env (base + 9) = valOfNat p ∧ env (base + 8) = valOfNat (nodeCnt q d))
      (fun _ env' => btInnerInv hq qReg schedReg irredTblReg base bA A_ix d hd (p + 1) env')
      (fun _ => (btBNode q bA : ENNReal)) := by
  let rKk := base; let rKk1 := base + 1; let rH := base + 3
  let rCurTgts := base + 4; let rSeedsAll := base + 5; let rLevelSeeds := base + 6
  let rNextTgts := base + 7; let rNodeCnt := base + 8; let rP := base + 9
  let rCurT := base + 10; let rS1 := base + 11; let rS2 := base + 12
  let rChilds := base + 13; let rPair := base + 14; let sub := base + 15
  let kk := Depth.kk q; let kk1 := kk + 1; let N := 2 ^ q
  let B_tgts := 5 * (N + 1) ^ 2 * (bTop q bA + 10)
  let B_seedL := 700 * (N + 1) ^ 2 * (q + 1) ^ 3
  let B_app := costAppendArr (N * N) (15 * (N + 1) ^ 2 * (bTop q bA + 10)) B_tgts
    (4 * (N + 1) ^ 2 * (bTop q bA + 10))
  let h := kk - d
  have hh : h < kk1 := by omega
  have hdh : d + (h + 1) = kk1 := by omega
  let R := (Round.shp q).R h
  let Nh := 2 ^ Round.bB q h
  let M := nodeCnt q d
  have hR_pos : 0 < R := (Round.shp q).hR h
  have hM_le : M ≤ N * N := by dsimp only [M, N]; rw [← sq]; exact nodeCnt_le_sq hq (Nat.le_of_lt hd)
  have hRR_le : R * R ≤ N * N := by
    have h1 : R ≤ N := by
      show 2 ^ Round.uB q h ≤ 2 ^ q
      exact Nat.pow_le_pow_right (by norm_num) (uB_le_l hq hh)
    nlinarith only [h1]
  have hM1_eq : nodeCnt q (d + 1) = M * (R * R) := rfl
  have hne : ∀ reg, OutBlock reg base 94 → ∀ r, InBlock r base 94 → reg ≠ r :=
    fun _ ho _ hr => outBlock_ne_inBlock ho hr
  have hFix_set : ∀ e r, InBlock r base 94 → r ≠ rKk → r ≠ rKk1 → ∀ v,
      btFix q qReg schedReg irredTblReg base e → btFix q qReg schedReg irredTblReg base (envSet e r v) := by
    intro e r hr h1 h2 v ⟨hf1, hf2, hf3, hf4, hf5⟩
    exact ⟨by rw [envSet_ne _ (hne qReg hq_out r hr), hf1],
      by rw [envSet_ne _ (hne schedReg hs_out r hr), hf2],
      by rw [envSet_ne _ (hne irredTblReg hi_out r hr), hf3],
      by rw [envSet_ne _ h1.symm, hf4], by rw [envSet_ne _ h2.symm, hf5]⟩
  have hFix_sub : ∀ {s : RandomProg} (hmods : ∀ r ∈ s.mods, InBlock r base 94 ∧ r ≠ rKk ∧ r ≠ rKk1),
      ∀ e e', btFix q qReg schedReg irredTblReg base e → (∀ r ∉ s.mods, e' r = e r) →
        btFix q qReg schedReg irredTblReg base e' := by
    intro s hmods e e' ⟨hf1, hf2, hf3, hf4, hf5⟩ hfr
    have hnoQ : qReg ∉ s.mods := fun hm => hne qReg hq_out _ (hmods qReg hm).1 rfl
    have hnoS : schedReg ∉ s.mods := fun hm => hne schedReg hs_out _ (hmods schedReg hm).1 rfl
    have hnoI : irredTblReg ∉ s.mods := fun hm => hne irredTblReg hi_out _ (hmods irredTblReg hm).1 rfl
    have hnoK : rKk ∉ s.mods := fun hm => (hmods rKk hm).2.1 rfl
    have hnoK1 : rKk1 ∉ s.mods := fun hm => (hmods rKk1 hm).2.2 rfl
    exact ⟨by rw [hfr _ hnoQ, hf1], by rw [hfr _ hnoS, hf2], by rw [hfr _ hnoI, hf3],
      by rw [hfr _ hnoK, hf4], by rw [hfr _ hnoK1, hf5]⟩
  have hMat_bl : ∀ {m : ℕ} (X : DyadicMat m), X.maxBitLen ≤ bTop q bA →
      (valOfDyadicMat X).bitLen ≤ 4 * (m + 1) ^ 2 * (bTop q bA + 10) :=
    fun X hMb => bitLen_valOfDyadicMat_le_poly X hMb
  have hTgts_bl : ∀ (d0 : ℕ) (hd0 : d0 ≤ kk1) (cnt : ℕ) (hcnt : cnt ≤ nodeCnt q d0)
      (tgts : Fin (nodeCnt q d0) → DyadicMat (2 ^ Round.bB q (kk1 - d0))),
      (∀ k, (tgts k).maxBitLen ≤ bTop q bA) →
      (partialRow (fun k => valOfDyadicMat (tgts k)) cnt hcnt).bitLen ≤ B_tgts := by
    intro d0 hd0 cnt hcnt tgts htb
    let Md := 2 ^ Round.bB q (kk1 - d0)
    have hcons := nodeCnt_mul_dim_sq hq d0 hd0
    have hMd1 : 1 ≤ Md := Nat.one_le_two_pow
    have h1 := bitLen_partialRow_le (fun k => valOfDyadicMat (tgts k)) cnt hcnt
      (fun k => bitLen_valOfDyadicMat_le_sq_of_pos hMd1 (tgts k) (htb k))
    have h2 : cnt * (1 + 4 * Md ^ 2 * (bTop q bA + 10)) ≤
        nodeCnt q d0 * (1 + 4 * Md ^ 2 * (bTop q bA + 10)) := Nat.mul_le_mul_right _ hcnt
    have h3 : nodeCnt q d0 * (1 + 4 * Md ^ 2 * (bTop q bA + 10)) =
        nodeCnt q d0 + 4 * (nodeCnt q d0 * Md ^ 2) * (bTop q bA + 10) := by ring
    have hnc_le : nodeCnt q d0 ≤ N * N := by dsimp only [N]; rw [← sq]; exact nodeCnt_le_sq hq hd0
    have hcons' : nodeCnt q d0 * Md ^ 2 = N * N := by
      dsimp only [Md, N, kk1] at hcons ⊢; rw [← sq]; exact hcons
    rw [h3, hcons'] at h2
    dsimp only [B_tgts]; nlinarith only [h1, h2, hnc_le]
  have hPair_bl : ∀ (h0 : ℕ) (hh0 : h0 < kk1) (sd : Round.SeedPair (polyWalshFamC q) h0),
      (valOfPair (valOfBits sd.1) (valOfBits sd.2)).bitLen ≤ 600 * (q + 1) ^ 3 := by
    intro h0 hh0 sd
    have h1 := bitLen_valOfBits_le sd.1
    have h2 := bitLen_valOfBits_le sd.2
    have h3 : (polyWalshFamC q).r h0 ≤ 68 * (q + 1) ^ 3 := polyWalshFamC_r_le hq hh0
    have hq1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    simp only [valOfPair, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    nlinarith only [h1, h2, h3, hq1]
  have hLevel_bl : ∀ (seeds : SeedLevels q) (cnt : ℕ) (hcnt : cnt ≤ M),
      (partialRow (fun idx : Fin M =>
        let hFin : Fin kk1 := ⟨h, hh⟩
        let idx' : Fin (nodeCnt q (kk - hFin.val)) := ⟨idx.val, by rw [show kk - hFin.val = d by dsimp only [hFin]; omega]; exact idx.isLt⟩
        valOfPair (valOfBits (seeds hFin idx').1) (valOfBits (seeds hFin idx').2)) cnt hcnt).bitLen ≤ B_seedL := by
    intro seeds cnt hcnt
    have h1 := bitLen_partialRow_le
      (fun idx : Fin M =>
        let hFin : Fin kk1 := ⟨h, hh⟩
        let idx' : Fin (nodeCnt q (kk - hFin.val)) := ⟨idx.val, by rw [show kk - hFin.val = d by dsimp only [hFin]; omega]; exact idx.isLt⟩
        valOfPair (valOfBits (seeds hFin idx').1) (valOfBits (seeds hFin idx').2))
      cnt hcnt (fun idx => hPair_bl h hh _)
    have h2 : cnt * (1 + 600 * (q + 1) ^ 3) ≤ (N * N) * (1 + 600 * (q + 1) ^ 3) :=
      Nat.mul_le_mul_right _ (le_trans hcnt hM_le)
    have hq1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    dsimp only [B_seedL]; nlinarith only [h1, h2, hq1]
  intro env ⟨⟨hFix, hH, _, seeds, tgts, nextArr, hSA, hCT, hLS, hNT, hEnvLe, hTgtP, hNextP⟩, hP, _⟩
  let Tcur := tgts ⟨p, hp⟩
  have he_le : bA + d * 16 * (q + 1) ^ 2 ≤ eTop q bA := by
    have h1 : d * (16 * (q + 1) ^ 2) ≤ kk1 * (16 * (q + 1) ^ 2) :=
      Nat.mul_le_mul_right (16 * (q + 1) ^ 2) (Nat.le_of_lt hd)
    have h2 : d * 16 * (q + 1) ^ 2 = d * (16 * (q + 1) ^ 2) := by ring
    have h3 : kk1 * 16 * (q + 1) ^ 2 = kk1 * (16 * (q + 1) ^ 2) := by ring
    unfold eTop; dsimp only [kk1, kk] at h1 h3 ⊢; linarith
  have hTb_le : Tcur.maxBitLen ≤ bTop q bA := by
    have h1 := (hTgtP ⟨p, hp⟩).2.2
    dsimp only [Tcur]; unfold bTop; omega
  have hT_env := hEnvLe d (h + 1) hdh le_rfl ⟨p, hp⟩
  have hTn : ‖matToIx hq hh Tcur.toMat‖ ≤ Round.aS q (h + 1) := by
    rw [(hTgtP ⟨p, hp⟩).1]; exact hT_env.1
  have hTtau : Round.tau ((Round.shp q).dim (h + 1)) (matToIx hq hh Tcur.toMat) ≤ Round.tauS q (h + 1) := by
    rw [(hTgtP ⟨p, hp⟩).1]; exact hT_env.2
  have hCT_bl : (valOfFinVec valOfDyadicMat tgts).bitLen ≤ B_tgts := by
    have h1 := hTgts_bl d (le_of_lt hd) M le_rfl
      (fun k => Matrix.reindex (finCongr (congrArg (fun m => 2 ^ Round.bB q m) (by omega : h + 1 = kk1 - d)))
        (finCongr (congrArg (fun m => 2 ^ Round.bB q m) (by omega : h + 1 = kk1 - d))) (tgts k))
      (fun k => by
        have hg : ∀ {a b : ℕ} (hab : a = b) (X : DyadicMat a),
            DyadicMat.maxBitLen (Matrix.reindex (finCongr hab) (finCongr hab) X) = X.maxBitLen := by
          intro a b hab; subst hab; intros; rfl
        rw [hg]
        have h2 := (hTgtP k).2.2; unfold bTop; omega)
    dsimp only [M] at h1
    have hp_ct : partialRow (fun k => valOfDyadicMat (Matrix.reindex
        (finCongr (congrArg (fun m => 2 ^ Round.bB q m) (by omega : h + 1 = kk1 - d)))
        (finCongr (congrArg (fun m => 2 ^ Round.bB q m) (by omega : h + 1 = kk1 - d))) (tgts k)))
        (nodeCnt q d) le_rfl =
      valOfFinVec valOfDyadicMat (fun k => Matrix.reindex
        (finCongr (congrArg (fun m => 2 ^ Round.bB q m) (by omega : h + 1 = kk1 - d)))
        (finCongr (congrArg (fun m => 2 ^ Round.bB q m) (by omega : h + 1 = kk1 - d))) (tgts k)) :=
      partialRow_valOfFinVec valOfDyadicMat _
    rw [hp_ct] at h1
    have heq : valOfFinVec valOfDyadicMat (fun k => Matrix.reindex
        (finCongr (congrArg (fun m => 2 ^ Round.bB q m) (by omega : h + 1 = kk1 - d)))
        (finCongr (congrArg (fun m => 2 ^ Round.bB q m) (by omega : h + 1 = kk1 - d))) (tgts k)) =
        valOfFinVec valOfDyadicMat tgts := by
      unfold valOfFinVec; apply congrArg Val.arr; apply List.ext_getElem
      · simp only [List.length_map, List.length_ofFn]
      · intro idx hi1 hi2
        simp only [List.length_map, List.length_ofFn] at hi1 hi2
        rw [List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
        exact valOfDyadicMat_finCongr _ _
    rwa [heq] at h1
  have hNT_bl : (valOfFinVec valOfDyadicMat nextArr).bitLen ≤ B_tgts := by
    let extArr : Fin (nodeCnt q (d + 1)) → DyadicMat (2 ^ Round.bB q (kk1 - (d + 1))) := fun k =>
      if hk : k.val < p * (R * R) then
        Matrix.reindex (finCongr (congrArg (fun m => 2 ^ Round.bB q m) (by omega : h = kk1 - (d + 1))))
          (finCongr (congrArg (fun m => 2 ^ Round.bB q m) (by omega : h = kk1 - (d + 1)))) (nextArr ⟨k.val, hk⟩)
      else fun _ _ => ⟨0, 0, 0⟩
    have hcnt_le : p * (R * R) ≤ nodeCnt q (d + 1) := by
      rw [hM1_eq]; exact Nat.mul_le_mul_right _ (le_of_lt hp)
    have h1 := hTgts_bl (d + 1) hd (p * (R * R)) hcnt_le extArr (fun k => by
      dsimp only [extArr]
      split_ifs with hk
      · have hg : ∀ {a b : ℕ} (hab : a = b) (X : DyadicMat a),
            DyadicMat.maxBitLen (Matrix.reindex (finCongr hab) (finCongr hab) X) = X.maxBitLen := by
          intro a b hab; subst hab; intros; rfl
        rw [hg]
        have h2 := (hNextP ⟨k.val, hk⟩).2.2.1
        have h3 : (d + 1) * 16 * (q + 1) ^ 2 ≤ kk1 * 16 * (q + 1) ^ 2 := by
          have ha : (d + 1) * (16 * (q + 1) ^ 2) ≤ kk1 * (16 * (q + 1) ^ 2) :=
            Nat.mul_le_mul_right (16 * (q + 1) ^ 2) hd
          have hb : (d + 1) * 16 * (q + 1) ^ 2 = (d + 1) * (16 * (q + 1) ^ 2) := by ring
          have hc : kk1 * 16 * (q + 1) ^ 2 = kk1 * (16 * (q + 1) ^ 2) := by ring
          linarith
        unfold bTop eTop; dsimp only [kk1, kk] at h3 ⊢; omega
      · unfold DyadicMat.maxBitLen
        refine Finset.sup_le fun _ _ => ?_
        simp [DyadicC.coordBitLen]
        unfold bTop eTop; omega)
    have hpeq : partialRow (fun k => valOfDyadicMat (extArr k)) (p * (R * R)) hcnt_le =
        valOfFinVec valOfDyadicMat nextArr := by
      unfold partialRow valOfFinVec; congr 1
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_map]; rfl
      · intro idx hi1 hi2
        simp only [List.length_ofFn, List.length_map] at hi1 hi2
        rw [List.getElem_ofFn, List.getElem_map, List.getElem_ofFn]
        dsimp only [extArr]; rw [dif_pos hi2, valOfDyadicMat_finCongr]
    rwa [hpeq] at h1
  have hLS_bl : (partialRow (fun idx : Fin M =>
      let hFin : Fin kk1 := ⟨h, hh⟩
      let idx' : Fin (nodeCnt q (kk - hFin.val)) := ⟨idx.val, by rw [show kk - hFin.val = d by dsimp only [hFin]; omega]; exact idx.isLt⟩
      valOfPair (valOfBits (seeds hFin idx').1) (valOfBits (seeds hFin idx').2)) p (le_of_lt hp)).bitLen ≤ B_seedL :=
    hLevel_bl seeds p (le_of_lt hp)
  have hSpec_cur : LVSpec (btNodeBody qReg schedReg irredTblReg base)
      (fun e => btFix q qReg schedReg irredTblReg base e ∧ e rH = valOfNat h ∧ e rP = valOfNat p ∧
        e rSeedsAll = partialRow (btLevelVal seeds) d (le_of_lt hd) ∧
        e rCurTgts = valOfFinVec valOfDyadicMat tgts ∧
        e rLevelSeeds = partialRow (fun idx : Fin M =>
          let hFin : Fin kk1 := ⟨h, hh⟩
          let idx' : Fin (nodeCnt q (kk - hFin.val)) := ⟨idx.val, by rw [show kk - hFin.val = d by dsimp only [hFin]; omega]; exact idx.isLt⟩
          valOfPair (valOfBits (seeds hFin idx').1) (valOfBits (seeds hFin idx').2)) p (le_of_lt hp) ∧
        e rNextTgts = valOfFinVec valOfDyadicMat nextArr)
      (fun _ e' => btInnerInv hq qReg schedReg irredTblReg base bA A_ix d hd (p + 1) e')
      (fun _ => (btBNode q bA : ENNReal)) := by
    have hpsz : p.size ≤ N * N := le_trans (nat_size_le_self p) (le_trans (le_of_lt hp) hM_le)
    have hFind := lvSpec_weaken_const
      (progFindNodeSeeds_spec hq hh qReg rH rCurT schedReg irredTblReg rS1 rS2 rChilds sub
        (bA + d * 16 * (q + 1) ^ 2) (bTop q bA) Tcur (hTgtP ⟨p, hp⟩).2.1 hTb_le hTn hTtau
        (Or.inl (by omega)) (Or.inl (by omega)) (outBlock_sub hs_out (by omega))
        (outBlock_sub hi_out (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (by omega) (by omega) (by omega))
      (Nat.cast_le.mpr (le_trans (costFindNodeSeeds_mono_eT he_le) (costFindNodeSeeds_le_uniform q bA h hh)))
    have hCastB : (1 : ENNReal) + ((2 * B_tgts + 2 * (N * N) + 6 : ℕ) : ENNReal) +
        ((1 : ENNReal) + (costNodeUniform q bA : ENNReal) +
          ((1 : ENNReal) + ((1800 * (q + 1) ^ 3 + 20 : ℕ) : ENNReal) +
            ((1 : ENNReal) + ((2 * B_seedL + 1200 * (q + 1) ^ 3 + 20 : ℕ) : ENNReal) +
              (B_app : ENNReal)))) = (btBNode q bA : ENNReal) := by
      dsimp only [btBNode, B_tgts, B_seedL, B_app, N]; push_cast; rfl
    refine lvSpec_weaken_const ?_ hCastB.le
    unfold btNodeBody
    refine lvSpec_step_assign (B₁ := 2 * B_tgts + 2 * (N * N) + 6)
      (Mid := fun e => btFix q qReg schedReg irredTblReg base e ∧ e rH = valOfNat h ∧
        e rSeedsAll = partialRow (btLevelVal seeds) d (le_of_lt hd) ∧
        e rCurTgts = valOfFinVec valOfDyadicMat tgts ∧
        e rLevelSeeds = partialRow (fun idx : Fin M =>
          let hFin : Fin kk1 := ⟨h, hh⟩
          let idx' : Fin (nodeCnt q (kk - hFin.val)) := ⟨idx.val, by rw [show kk - hFin.val = d by dsimp only [hFin]; omega]; exact idx.isLt⟩
          valOfPair (valOfBits (seeds hFin idx').1) (valOfBits (seeds hFin idx').2)) p (le_of_lt hp) ∧
        e rNextTgts = valOfFinVec valOfDyadicMat nextArr ∧
        e rCurT = valOfDyadicMat Tcur) ?_ ?_
    · intro e ⟨hF, hHe, hPe, hSAe, hCTe, hLSe, hNTe⟩
      obtain ⟨hv, hc⟩ := evalExpr_get_valOfFinVec valOfDyadicMat tgts e (.var rCurTgts) (.var rP) hp hCTe hPe
      refine ⟨⟨hFix_set e rCurT ⟨by omega, by omega⟩ (by omega) (by omega) _ hF,
        by rw [envSet_ne _ (by omega), hHe], by rw [envSet_ne _ (by omega), hSAe],
        by rw [envSet_ne _ (by omega), hCTe], by rw [envSet_ne _ (by omega), hLSe],
        by rw [envSet_ne _ (by omega), hNTe], by rw [envSet_self, hv]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, hCTe, hPe, bitLen_valOfNat]; omega
    · refine lvSpec_step (lvSpec_weaken hFind
        (fun e ⟨hF, hHe, _, _, _, _, hT⟩ => ⟨hF.1, hHe, hT, hF.2.1, hF.2.2.1⟩)
        (fun _ _ _ hp' _ => hp') (fun _ _ => le_rfl))
        (Mid := fun e => btFix q qReg schedReg irredTblReg base e ∧ e rH = valOfNat h ∧
          e rSeedsAll = partialRow (btLevelVal seeds) d (le_of_lt hd) ∧
          e rCurTgts = valOfFinVec valOfDyadicMat tgts ∧
          e rLevelSeeds = partialRow (fun idx : Fin M =>
            let hFin : Fin kk1 := ⟨h, hh⟩
            let idx' : Fin (nodeCnt q (kk - hFin.val)) := ⟨idx.val, by rw [show kk - hFin.val = d by dsimp only [hFin]; omega]; exact idx.isLt⟩
            valOfPair (valOfBits (seeds hFin idx').1) (valOfBits (seeds hFin idx').2)) p (le_of_lt hp) ∧
          e rNextTgts = valOfFinVec valOfDyadicMat nextArr ∧
          ∃ (s1 s2 : Bits (Fin ((polyWalshFamC q).r h))) (Cs : Fin (R * R) → DyadicMat Nh),
            e rS1 = valOfBits s1 ∧ e rS2 = valOfBits s2 ∧
            e rChilds = valOfFinVec valOfDyadicMat Cs ∧
            ∀ i j : Fin R,
              let k : Fin (R * R) := ⟨i.val * R + j.val,
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
                  (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right R i.isLt)⟩
              (∀ x y, (Cs k x y).e ≤ bA + (d + 1) * 16 * (q + 1) ^ 2) ∧
              (Cs k).maxBitLen ≤ bA + (d + 1) * 16 * (q + 1) ^ 2 + q + 4 ∧
              matToIx hq (Nat.le_of_lt hh) (Cs k).toMat =
                Round.tgt (Round.alS q) (nodeTC hq (s1, s2)) (matToIx hq hh Tcur.toMat) (i, j) ∧
              ‖matToIx hq (Nat.le_of_lt hh) (Cs k).toMat‖ ≤ Round.aS q h ∧
              Round.tau ((Round.shp q).dim h) (matToIx hq (Nat.le_of_lt hh) (Cs k).toMat) ≤ Round.tauS q h)
        ?_ ?_
      · intro e e₁ ⟨hF, hHe, hSAe, hCTe, hLSe, hNTe, _⟩ ⟨s1, s2, Cs, hs1, hs2, hch, hCs⟩ hfr
        have hno : ∀ r < base + 11, r ∉ (progFindNodeSeeds qReg rH rCurT schedReg irredTblReg rS1 rS2 rChilds sub).mods := by
          intro r hr hm
          rcases progFindNodeSeeds_mods _ _ _ _ _ _ _ _ _ r hm with rfl | rfl | rfl | ⟨ha, _⟩ <;> omega
        refine ⟨hFix_sub (fun r hr => by
            rcases progFindNodeSeeds_mods _ _ _ _ _ _ _ _ _ r hr with rfl | rfl | rfl | ⟨ha, hb⟩ <;>
              exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩) e e₁ hF hfr,
          by rw [hfr rH (hno _ (by omega)), hHe],
          by rw [hfr rSeedsAll (hno _ (by omega)), hSAe],
          by rw [hfr rCurTgts (hno _ (by omega)), hCTe],
          by rw [hfr rLevelSeeds (hno _ (by omega)), hLSe],
          by rw [hfr rNextTgts (hno _ (by omega)), hNTe],
          s1, s2, Cs, hs1, hs2, hch, fun i j => ?_⟩
        have h1 := hCs i j
        have hadd : bA + d * 16 * (q + 1) ^ 2 + 16 * (q + 1) ^ 2 = bA + (d + 1) * 16 * (q + 1) ^ 2 := by ring
        rw [hadd] at h1; exact h1
      · refine lvSpec_step_assign (B₁ := 1800 * (q + 1) ^ 3 + 20)
          (Mid := fun e => btFix q qReg schedReg irredTblReg base e ∧ e rH = valOfNat h ∧
            e rSeedsAll = partialRow (btLevelVal seeds) d (le_of_lt hd) ∧
            e rCurTgts = valOfFinVec valOfDyadicMat tgts ∧
            e rLevelSeeds = partialRow (fun idx : Fin M =>
              let hFin : Fin kk1 := ⟨h, hh⟩
              let idx' : Fin (nodeCnt q (kk - hFin.val)) := ⟨idx.val, by rw [show kk - hFin.val = d by dsimp only [hFin]; omega]; exact idx.isLt⟩
              valOfPair (valOfBits (seeds hFin idx').1) (valOfBits (seeds hFin idx').2)) p (le_of_lt hp) ∧
            e rNextTgts = valOfFinVec valOfDyadicMat nextArr ∧
            ∃ (s1 s2 : Bits (Fin ((polyWalshFamC q).r h))) (Cs : Fin (R * R) → DyadicMat Nh),
              e rPair = valOfPair (valOfBits s1) (valOfBits s2) ∧
              e rChilds = valOfFinVec valOfDyadicMat Cs ∧
              ∀ i j : Fin R,
                let k : Fin (R * R) := ⟨i.val * R + j.val,
                  Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
                    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right R i.isLt)⟩
                (∀ x y, (Cs k x y).e ≤ bA + (d + 1) * 16 * (q + 1) ^ 2) ∧
                (Cs k).maxBitLen ≤ bA + (d + 1) * 16 * (q + 1) ^ 2 + q + 4 ∧
                matToIx hq (Nat.le_of_lt hh) (Cs k).toMat =
                  Round.tgt (Round.alS q) (nodeTC hq (s1, s2)) (matToIx hq hh Tcur.toMat) (i, j) ∧
                ‖matToIx hq (Nat.le_of_lt hh) (Cs k).toMat‖ ≤ Round.aS q h ∧
                Round.tau ((Round.shp q).dim h) (matToIx hq (Nat.le_of_lt hh) (Cs k).toMat) ≤ Round.tauS q h)
          ?_ ?_
        · intro e ⟨hF, hHe, hSAe, hCTe, hLSe, hNTe, s1, s2, Cs, hs1, hs2, hch, hCs⟩
          have hq1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
          have hb1 : (valOfBits s1).bitLen ≤ 300 * (q + 1) ^ 3 := by
            have h1 := bitLen_valOfBits_le s1; have h2 := polyWalshFamC_r_le hq hh; nlinarith only [h1, h2, hq1]
          have hb2 : (valOfBits s2).bitLen ≤ 300 * (q + 1) ^ 3 := by
            have h1 := bitLen_valOfBits_le s2; have h2 := polyWalshFamC_r_le hq hh; nlinarith only [h1, h2, hq1]
          obtain ⟨hv1, hc1⟩ := evalExpr_push_arr e .emptyArr (.var rS1) [] rfl
          obtain ⟨hv2, hc2⟩ := evalExpr_push_arr e (.push .emptyArr (.var rS1)) (.var rS2)
            [(evalExpr e (.var rS1)).1] hv1
          refine ⟨⟨hFix_set e rPair ⟨by omega, by omega⟩ (by omega) (by omega) _ hF,
            by rw [envSet_ne _ (by omega), hHe], by rw [envSet_ne _ (by omega), hSAe],
            by rw [envSet_ne _ (by omega), hCTe], by rw [envSet_ne _ (by omega), hLSe],
            by rw [envSet_ne _ (by omega), hNTe], s1, s2, Cs,
            by rw [envSet_self, hv2]; simp [evalExpr, hs1, hs2, valOfPair],
            by rw [envSet_ne _ (by omega), hch], hCs⟩, ?_⟩
          rw [hc2, hc1]
          simp only [evalExpr, hs1, hs2, Val.bitLen_arr, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil]
          omega
        · refine lvSpec_step_assign (B₁ := 2 * B_seedL + 1200 * (q + 1) ^ 3 + 20)
            (Mid := fun e => btFix q qReg schedReg irredTblReg base e ∧ e rH = valOfNat h ∧
              ∃ (seeds' : SeedLevels q) (Cs : Fin (R * R) → DyadicMat Nh),
                e rSeedsAll = partialRow (btLevelVal seeds') d (le_of_lt hd) ∧
                e rCurTgts = valOfFinVec valOfDyadicMat tgts ∧
                e rLevelSeeds = partialRow (fun idx : Fin M =>
                  let hFin : Fin kk1 := ⟨h, hh⟩
                  let idx' : Fin (nodeCnt q (kk - hFin.val)) := ⟨idx.val, by rw [show kk - hFin.val = d by dsimp only [hFin]; omega]; exact idx.isLt⟩
                  valOfPair (valOfBits (seeds' hFin idx').1) (valOfBits (seeds' hFin idx').2)) (p + 1) hp ∧
                e rNextTgts = valOfFinVec valOfDyadicMat nextArr ∧
                e rChilds = valOfFinVec valOfDyadicMat Cs ∧
                (∀ (j hj : ℕ) (hsum : j + hj = kk1), j ≤ d → ∀ q0 : Fin (nodeCnt q j),
                  ‖nodeTgtAt hq seeds' A_ix j hj hsum q0‖ ≤ Round.aS q hj ∧
                  Round.tau ((Round.shp q).dim hj) (nodeTgtAt hq seeds' A_ix j hj hsum q0) ≤ Round.tauS q hj) ∧
                (∀ q0 : Fin M,
                  matToIx hq hh (tgts q0).toMat = nodeTgtAt hq seeds' A_ix d (h + 1) hdh q0 ∧
                  (∀ x y, (tgts q0 x y).e ≤ bA + d * 16 * (q + 1) ^ 2) ∧
                  (tgts q0).maxBitLen ≤ bA + d * 16 * (q + 1) ^ 2 + q + 4) ∧
                (∀ k : Fin (p * (R * R)),
                  let k' : Fin (nodeCnt q (d + 1)) := ⟨k.val, by
                    rw [hM1_eq]; exact lt_of_lt_of_le k.isLt (Nat.mul_le_mul_right _ (le_of_lt hp))⟩
                  matToIx hq (Nat.le_of_lt hh) (nextArr k).toMat =
                    nodeTgtAt hq seeds' A_ix (d + 1) h (by omega) k' ∧
                  (∀ x y, (nextArr k x y).e ≤ bA + (d + 1) * 16 * (q + 1) ^ 2) ∧
                  (nextArr k).maxBitLen ≤ bA + (d + 1) * 16 * (q + 1) ^ 2 + q + 4 ∧
                  ‖matToIx hq (Nat.le_of_lt hh) (nextArr k).toMat‖ ≤ Round.aS q h ∧
                  Round.tau ((Round.shp q).dim h) (matToIx hq (Nat.le_of_lt hh) (nextArr k).toMat) ≤ Round.tauS q h) ∧
                (∀ k : Fin (R * R),
                  let k' : Fin (nodeCnt q (d + 1)) := ⟨p * (R * R) + k.val, by
                    rw [hM1_eq]
                    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _)
                      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hp)⟩
                  matToIx hq (Nat.le_of_lt hh) (Cs k).toMat =
                    nodeTgtAt hq seeds' A_ix (d + 1) h (by omega) k' ∧
                  (∀ x y, (Cs k x y).e ≤ bA + (d + 1) * 16 * (q + 1) ^ 2) ∧
                  (Cs k).maxBitLen ≤ bA + (d + 1) * 16 * (q + 1) ^ 2 + q + 4 ∧
                  ‖matToIx hq (Nat.le_of_lt hh) (Cs k).toMat‖ ≤ Round.aS q h ∧
                  Round.tau ((Round.shp q).dim h) (matToIx hq (Nat.le_of_lt hh) (Cs k).toMat) ≤ Round.tauS q h))
            ?_ ?_
          · intro e ⟨hF, hHe, hSAe, hCTe, hLSe, hNTe, s1, s2, Cs, hPair, hch, hCs⟩
            let hFin : Fin kk1 := ⟨h, hh⟩
            let pFin : Fin (nodeCnt q (kk - hFin.val)) := ⟨p, by rw [show kk - hFin.val = d by dsimp only [hFin]; omega]; exact hp⟩
            let seeds' := updateSeed seeds hFin pFin (s1, s2)
            let fOld : Fin M → Val := fun idx =>
              let idx' : Fin (nodeCnt q (kk - hFin.val)) := ⟨idx.val, by rw [show kk - hFin.val = d by dsimp only [hFin]; omega]; exact idx.isLt⟩
              valOfPair (valOfBits (seeds hFin idx').1) (valOfBits (seeds hFin idx').2)
            let fNew : Fin M → Val := fun idx =>
              let idx' : Fin (nodeCnt q (kk - hFin.val)) := ⟨idx.val, by rw [show kk - hFin.val = d by dsimp only [hFin]; omega]; exact idx.isLt⟩
              valOfPair (valOfBits (seeds' hFin idx').1) (valOfBits (seeds' hFin idx').2)
            have hPart_eq : partialRow fOld p (le_of_lt hp) = partialRow fNew p (le_of_lt hp) := by
              unfold partialRow; congr 1; apply List.ext_getElem
              · simp
              · intro idx hi1 hi2
                simp only [List.length_ofFn] at hi1 hi2
                rw [List.getElem_ofFn, List.getElem_ofFn]
                dsimp only [fOld, fNew, seeds']
                rw [updateSeed_ne_p seeds hFin pFin _ (by dsimp only [pFin]; omega)]
            have hPair_eq : fNew ⟨p, hp⟩ = valOfPair (valOfBits s1) (valOfBits s2) := by
              dsimp only [fNew, seeds']
              rw [show (⟨p, _⟩ : Fin (nodeCnt q (kk - hFin.val))) = pFin from Fin.ext rfl,
                updateSeed_eq_self]
            change e rLevelSeeds = partialRow fOld p (le_of_lt hp) at hLSe
            rw [hPart_eq] at hLSe
            obtain ⟨hv, hc⟩ := evalExpr_push_partialRow fNew hp e (.var rLevelSeeds) (.var rPair)
              hLSe (by change e rPair = _; rw [hPair, hPair_eq])
            have hSA_eq : partialRow (btLevelVal seeds) d (le_of_lt hd) =
                partialRow (btLevelVal seeds') d (le_of_lt hd) := by
              unfold partialRow; congr 1; apply List.ext_getElem
              · simp
              · intro idx hi1 hi2
                simp only [List.length_ofFn] at hi1 hi2
                rw [List.getElem_ofFn, List.getElem_ofFn]
                dsimp only [btLevelVal, seeds']
                have hne_h : (⟨kk - idx, by omega⟩ : Fin kk1) ≠ hFin := by
                  intro heq; have := congrArg Fin.val heq; dsimp only [hFin] at this; omega
                congr 1; funext x; rw [updateSeed_ne_h seeds hFin _ hne_h]
            refine ⟨⟨hFix_set e rLevelSeeds ⟨by omega, by omega⟩ (by omega) (by omega) _ hF,
              by rw [envSet_ne _ (by omega), hHe], seeds', Cs,
              by rw [envSet_ne _ (by omega), hSAe, hSA_eq],
              by rw [envSet_ne _ (by omega), hCTe],
              by rw [envSet_self, hv],
              by rw [envSet_ne _ (by omega), hNTe],
              by rw [envSet_ne _ (by omega), hch], ?_, ?_, ?_, ?_⟩, ?_⟩
            · intro j hj hsum hjd q0
              dsimp only [seeds']
              rw [nodeTgtAt_updateSeed_le hq seeds A_ix hFin pFin (s1, s2) j hj hsum (by dsimp only [hFin]; omega) q0]
              exact hEnvLe j hj hsum hjd q0
            · intro q0
              dsimp only [seeds']
              rw [nodeTgtAt_updateSeed_le hq seeds A_ix hFin pFin (s1, s2) d (h + 1) hdh (by dsimp only [hFin]; omega) q0]
              exact hTgtP q0
            · intro k
              have hRR_pos : 0 < R * R := Nat.mul_pos hR_pos hR_pos
              let p0 : Fin M := ⟨k.val / (R * R), lt_trans (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm p (R * R)))) hp⟩
              let rem := k.val % (R * R)
              have hrem : rem < R * R := Nat.mod_lt _ hRR_pos
              let i : Fin R := ⟨rem / R, Nat.div_lt_of_lt_mul hrem⟩
              let j : Fin R := ⟨rem % R, Nat.mod_lt _ hR_pos⟩
              have hk_eq : (⟨k.val, by rw [hM1_eq]; exact lt_of_lt_of_le k.isLt (Nat.mul_le_mul_right _ (le_of_lt hp))⟩ : Fin (nodeCnt q (d + 1))) =
                  ⟨childIdx q h p0.val i.val j.val, childIdx_lt hdh p0 i j⟩ := by
                apply Fin.ext
                change k.val = (k.val / (R * R)) * (R * R) + (rem / R) * R + rem % R
                have h1 : (rem / R) * R + rem % R = rem := by rw [mul_comm]; exact Nat.div_add_mod _ _
                have h2 : (k.val / (R * R)) * (R * R) + rem = k.val := by rw [mul_comm]; exact Nat.div_add_mod _ _
                omega
              have hp0_ne : p0.val ≠ p := by
                have : k.val / (R * R) < p := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm p (R * R)))
                exact ne_of_lt this
              have hsame : nodeTgtAt hq seeds' A_ix (d + 1) h (by omega) ⟨k.val, by rw [hM1_eq]; exact lt_of_lt_of_le k.isLt (Nat.mul_le_mul_right _ (le_of_lt hp))⟩ =
                  nodeTgtAt hq seeds A_ix (d + 1) h (by omega) ⟨k.val, by rw [hM1_eq]; exact lt_of_lt_of_le k.isLt (Nat.mul_le_mul_right _ (le_of_lt hp))⟩ := by
                dsimp only [seeds', hFin, pFin]
                rw [hk_eq]
                exact nodeTgtAt_updateSeed_other_child hq seeds A_ix hdh ⟨p, hp⟩ p0 hp0_ne (s1, s2) i j
              dsimp only; rw [hsame]; exact hNextP k
            · intro k
              let i : Fin R := ⟨k.val / R, Nat.div_lt_of_lt_mul k.isLt⟩
              let j : Fin R := ⟨k.val % R, Nat.mod_lt _ hR_pos⟩
              have hk_val : i.val * R + j.val = k.val := by
                dsimp only [i, j]; rw [mul_comm]; exact Nat.div_add_mod _ _
              have hch_idx : (⟨p * (R * R) + k.val, by rw [hM1_eq]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hp)⟩ : Fin (nodeCnt q (d + 1))) =
                  ⟨childIdx q h p i.val j.val, childIdx_lt hdh ⟨p, hp⟩ i j⟩ := by
                apply Fin.ext; dsimp only [childIdx, R]; rw [← hk_val]; ring
              have hself := nodeTgtAt_updateSeed_self_child hq seeds A_ix hdh ⟨p, hp⟩ (s1, s2) i j
              have hIJ := hCs i j
              have hk_fin : (⟨i.val * R + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right R i.isLt)⟩ : Fin (R * R)) = k :=
                Fin.ext hk_val
              rw [hk_fin, (hTgtP ⟨p, hp⟩).1] at hIJ
              dsimp only [seeds', hFin, pFin] at hself ⊢
              rw [hch_idx, hself]
              exact ⟨hIJ.2.2.1, hIJ.1, hIJ.2.1, hIJ.2.2.2.1, hIJ.2.2.2.2⟩
            · rw [hc, hPair_eq, ← hPart_eq]
              have hPbl : (valOfPair (valOfBits s1) (valOfBits s2)).bitLen ≤ 600 * (q + 1) ^ 3 :=
                hPair_bl h hh (s1, s2)
              have hLS_bl' : (partialRow fOld p (le_of_lt hp)).bitLen ≤ B_seedL := hLS_bl
              simp only [evalExpr, hLSe, hPair, ← hPart_eq]
              omega
          · intro e ⟨hF, hHe, seeds', Cs, hSAe, hCTe, hLSe, hNTe, hch, hEnv', hTgt', hNxt', hCs'⟩
            have hCs_bl : (valOfFinVec valOfDyadicMat Cs).bitLen ≤ 15 * (N + 1) ^ 2 * (bTop q bA + 10) := by
              have hRN : R * Nh ≤ N := by
                have h1 : R * Nh = 2 ^ Round.bB q (h + 1) := by
                  show 2 ^ Round.uB q h * 2 ^ Round.bB q h = 2 ^ Round.bB q (h + 1)
                  rw [← pow_add, bB_succ hq hh]
                rw [h1]; exact Nat.pow_le_pow_right (by norm_num) (bB_le_l hq (h + 1))
              have hent : ∀ k : Fin (R * R), (valOfDyadicMat (Cs k)).bitLen ≤ 3 * (Nh + 1) ^ 2 * (bTop q bA + 10) := by
                intro k
                have hcb : (Cs k).maxBitLen ≤ bTop q bA := by
                  have h1 := (hCs' k).2.2.1
                  have h2 : (d + 1) * 16 * (q + 1) ^ 2 ≤ kk1 * 16 * (q + 1) ^ 2 := by
                    have ha : (d + 1) * (16 * (q + 1) ^ 2) ≤ kk1 * (16 * (q + 1) ^ 2) :=
                      Nat.mul_le_mul_right (16 * (q + 1) ^ 2) hd
                    have hb : (d + 1) * 16 * (q + 1) ^ 2 = (d + 1) * (16 * (q + 1) ^ 2) := by ring
                    have hc : kk1 * 16 * (q + 1) ^ 2 = kk1 * (16 * (q + 1) ^ 2) := by ring
                    linarith
                  unfold bTop eTop; dsimp only [kk1, kk] at h2 ⊢; omega
                have h1 := bitLen_valOfDyadicMat_le (Cs k)
                have h2 : 3 * (Cs k).maxBitLen + 8 ≤ 3 * bTop q bA + 8 := by omega
                have h3 := Nat.mul_le_mul_left Nh h2
                have h4 := Nat.mul_le_mul_left Nh (Nat.add_le_add_left h3 2)
                have h5 : 1 + Nh * (2 + Nh * (3 * bTop q bA + 8)) = 1 + 2 * Nh + Nh ^ 2 * (3 * bTop q bA + 8) := by ring
                nlinarith only [h1, h4, h5]
              have h1 := bitLen_valOfFinVec_le hent
              have hNh1 : 1 ≤ Nh := Nat.one_le_two_pow
              have hR_le_RN : R ≤ R * Nh := Nat.le_mul_of_pos_right R hNh1
              have hRN2 : R * (Nh + 1) ≤ 2 * N := by
                have : R * (Nh + 1) = R * Nh + R := by ring
                omega
              have hRle : R ≤ N := le_trans hR_le_RN hRN
              have h4 : (R * (Nh + 1)) ^ 2 ≤ 4 * N ^ 2 := by
                calc (R * (Nh + 1)) ^ 2 ≤ (2 * N) ^ 2 := Nat.pow_le_pow_left hRN2 2
                  _ = 4 * N ^ 2 := by ring
              have h5 : 1 + (R * R) * (1 + 3 * (Nh + 1) ^ 2 * (bTop q bA + 10)) =
                  1 + R * R + 3 * (R * (Nh + 1)) ^ 2 * (bTop q bA + 10) := by ring
              have h6 : 3 * (R * (Nh + 1)) ^ 2 * (bTop q bA + 10) ≤ 12 * N ^ 2 * (bTop q bA + 10) :=
                Nat.mul_le_mul_right _ (by nlinarith only [h4])
              have hRR : R * R ≤ N ^ 2 := by nlinarith only [hRle]
              have hN1 : 1 ≤ N := Nat.one_le_two_pow
              have hNsq : N ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
              nlinarith only [h1, h5, h6, hRR, hN1, hNsq]
            have hCs_elem_bl : ∀ v ∈ List.ofFn (fun k : Fin (R * R) => valOfDyadicMat (Cs k)),
                v.bitLen ≤ 4 * (N + 1) ^ 2 * (bTop q bA + 10) := by
              intro v hv
              rw [List.mem_ofFn] at hv; rcases hv with ⟨k, rfl⟩
              have hcb : (Cs k).maxBitLen ≤ bTop q bA := by
                have h1 := (hCs' k).2.2.1
                have h2 : (d + 1) * 16 * (q + 1) ^ 2 ≤ kk1 * 16 * (q + 1) ^ 2 := by
                  have ha : (d + 1) * (16 * (q + 1) ^ 2) ≤ kk1 * (16 * (q + 1) ^ 2) :=
                    Nat.mul_le_mul_right (16 * (q + 1) ^ 2) hd
                  have hb : (d + 1) * 16 * (q + 1) ^ 2 = (d + 1) * (16 * (q + 1) ^ 2) := by ring
                  have hc : kk1 * 16 * (q + 1) ^ 2 = kk1 * (16 * (q + 1) ^ 2) := by ring
                  linarith
                unfold bTop eTop; dsimp only [kk1, kk] at h2 ⊢; omega
              have hNh_le : Nh ≤ N := Nat.pow_le_pow_right (by norm_num) (bB_le_l hq h)
              have h1 := hMat_bl (Cs k) hcb
              have h2 : (Nh + 1) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
              exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h2))
            have hCs_arr : valOfFinVec valOfDyadicMat Cs =
                Val.arr (List.ofFn (fun k : Fin (R * R) => valOfDyadicMat (Cs k))) := by
              unfold valOfFinVec valOfList; rw [List.map_ofFn]; rfl
            have hNT_arr : valOfFinVec valOfDyadicMat nextArr =
                Val.arr (List.ofFn (fun k : Fin (p * (R * R)) => valOfDyadicMat (nextArr k))) := by
              unfold valOfFinVec valOfList; rw [List.map_ofFn]; rfl
            have hAppDet := progAppendArr_spec rChilds rNextTgts sub
              (List.ofFn (fun k : Fin (R * R) => valOfDyadicMat (Cs k)))
              (List.ofFn (fun k : Fin (p * (R * R)) => valOfDyadicMat (nextArr k)))
              (15 * (N + 1) ^ 2 * (bTop q bA + 10)) B_tgts (4 * (N + 1) ^ 2 * (bTop q bA + 10))
              (by omega) (Or.inl (by omega)) (Or.inl (by omega))
              (hCs_arr ▸ hCs_bl) (hNT_arr ▸ hNT_bl) hCs_elem_bl
            have hAppCost : costAppendArr (List.ofFn (fun k : Fin (R * R) => valOfDyadicMat (Cs k))).length
                (15 * (N + 1) ^ 2 * (bTop q bA + 10)) B_tgts (4 * (N + 1) ^ 2 * (bTop q bA + 10)) ≤ B_app := by
              rw [List.length_ofFn]; exact costAppendArr_mono_n hRR_le
            obtain ⟨ht, hpost, hc⟩ := lvSpec_of_det (detSpec_weaken_const hAppDet hAppCost) e
              ⟨by rw [hch, hCs_arr], by rw [hNTe, hNT_arr]⟩
            refine ⟨ht, fun e' hreach => ?_, hc⟩
            obtain ⟨hNT', hfr⟩ := hpost e' hreach
            have hno : ∀ r, r ≠ rNextTgts → ¬ InBlock r sub 3 →
                r ∉ (progAppendArr rChilds rNextTgts sub).lift.mods := by
              intro r h1 h2 hm; rw [Stmt.mods_lift] at hm
              rcases progAppendArr_mods _ _ _ r hm with rfl | hb
              · exact h1 rfl
              · exact h2 hb
            let nextArr' : Fin ((p + 1) * (R * R)) → DyadicMat Nh := fun k =>
              if hk : k.val < p * (R * R) then nextArr ⟨k.val, hk⟩
              else Cs ⟨k.val - p * (R * R), by
                have hmul : (p + 1) * (R * R) = p * (R * R) + R * R := by ring
                have hklt := k.isLt; omega⟩
            have hNT_val : Val.arr (List.ofFn (fun k : Fin (p * (R * R)) => valOfDyadicMat (nextArr k)) ++
                List.ofFn (fun k : Fin (R * R) => valOfDyadicMat (Cs k))) =
                valOfFinVec valOfDyadicMat nextArr' := by
              unfold valOfFinVec valOfList; rw [List.map_ofFn]; apply congrArg Val.arr
              apply List.ext_getElem
              · simp; ring
              · intro idx hi1 hi2
                simp only [List.length_ofFn] at hi2
                rw [List.getElem_ofFn]
                by_cases hlt : idx < p * (R * R)
                · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
                  dsimp only [Function.comp, nextArr']; rw [dif_pos hlt]
                · rw [List.getElem_append_right (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
                  dsimp only [Function.comp, nextArr']; rw [dif_neg hlt]
                  congr 2; apply Fin.ext; simp [List.length_ofFn]
            refine ⟨⟨hFix_sub (fun r hr => by
                rw [Stmt.mods_lift] at hr
                rcases progAppendArr_mods _ _ _ r hr with rfl | ⟨ha, hb⟩ <;>
                  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩) e e' hF hfr,
              by rw [hfr rH (hno _ (by omega) (fun ⟨a, _⟩ => by omega)), hHe],
              hp, seeds', tgts, nextArr',
              by rw [hfr rSeedsAll (hno _ (by omega) (fun ⟨a, _⟩ => by omega)), hSAe],
              by rw [hfr rCurTgts (hno _ (by omega) (fun ⟨a, _⟩ => by omega)), hCTe],
              by rw [hfr rLevelSeeds (hno _ (by omega) (fun ⟨a, _⟩ => by omega)), hLSe],
              by rw [hNT', hNT_val], hEnv', hTgt', fun k => ?_⟩, hfr⟩
            dsimp only [nextArr']
            split_ifs with hk
            · exact hNxt' ⟨k.val, hk⟩
            · have hsub : p * (R * R) + (k.val - p * (R * R)) = k.val := by omega
              have hsub_lt : k.val - p * (R * R) < R * R := by
                have hmul : (p + 1) * (R * R) = p * (R * R) + R * R := by ring
                have hklt := k.isLt; omega
              have h1 := hCs' ⟨k.val - p * (R * R), hsub_lt⟩
              have hfin : (⟨p * (R * R) + (k.val - p * (R * R)), by rw [hM1_eq]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsub_lt _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hp)⟩ : Fin (nodeCnt q (d + 1))) =
                  ⟨k.val, by rw [hM1_eq]; exact lt_of_lt_of_le k.isLt (Nat.mul_le_mul_right _ hp)⟩ :=
                Fin.ext hsub
              dsimp only at h1 ⊢; rwa [hfin] at h1
  exact hSpec_cur env ⟨hFix, hH, hP, hSA, hCT, hLS, hNT⟩

private def btOuterInv {q : ℕ} (hq : 4095 ≤ q) (qReg schedReg irredTblReg base bA : ℕ)
    (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1)) (d : ℕ) (env : ℕ → Val) : Prop :=
  let kk := Depth.kk q; let kk1 := kk + 1
  btFix q qReg schedReg irredTblReg base env ∧ ∃ (hd : d ≤ kk1) (seeds : SeedLevels q)
    (tgts : Fin (nodeCnt q d) → DyadicMat (2 ^ Round.bB q (kk1 - d))),
    env (base + 5) = partialRow (btLevelVal seeds) d hd ∧
    env (base + 4) = valOfFinVec valOfDyadicMat tgts ∧
    (∀ (j hj : ℕ) (hsum : j + hj = kk1), j ≤ d → ∀ p : Fin (nodeCnt q j),
      ‖nodeTgtAt hq seeds A_ix j hj hsum p‖ ≤ Round.aS q hj ∧
      Round.tau ((Round.shp q).dim hj) (nodeTgtAt hq seeds A_ix j hj hsum p) ≤ Round.tauS q hj) ∧
    (∀ p : Fin (nodeCnt q d),
      matToIx hq (show kk1 - d ≤ kk1 by omega) (tgts p).toMat =
        nodeTgtAt hq seeds A_ix d (kk1 - d) (by omega) p ∧
      (∀ x y, (tgts p x y).e ≤ bA + d * 16 * (q + 1) ^ 2) ∧
      (tgts p).maxBitLen ≤ bA + d * 16 * (q + 1) ^ 2 + q + 4)

private def btDepthBody (qReg schedReg irredTblReg base : ℕ) : RandomProg :=
  let rKk := base; let rD := base + 2; let rH := base + 3
  let rCurTgts := base + 4; let rSeedsAll := base + 5; let rLevelSeeds := base + 6
  let rNextTgts := base + 7; let rNodeCnt := base + 8; let rP := base + 9
  .seq (.assign rH (.sub (.var rKk) (.var rD)))
    (.seq (.assign rLevelSeeds .emptyArr)
      (.seq (.assign rNextTgts .emptyArr)
        (.seq (.assign rNodeCnt (.len (.var rCurTgts)))
          (.seq (progForLV rP rNodeCnt (btNodeBody qReg schedReg irredTblReg base))
            (.seq (.assign rSeedsAll (.push (.var rSeedsAll) (.var rLevelSeeds)))
              (.assign rCurTgts (.var rNextTgts)))))))

private def btBDepth (q bA : ℕ) : ℕ :=
  let N := 2 ^ q
  let B_tgts := 5 * (N + 1) ^ 2 * (bTop q bA + 10)
  let B_seedL := 700 * (N + 1) ^ 2 * (q + 1) ^ 3
  1 + (2 * q + 10) + (1 + 1 + (1 + 1 + (1 + 2 * B_tgts +
    (1 + ((1 + 2 + (5 * (N * N).size + 17)) +
      (N * N) * (btBNode q bA + (5 * (N * N).size + 17 + 1 + (2 * (N * N).size + 10)))) +
      (1 + (2 * (q + 2) * (B_seedL + 2) + 2 * B_seedL) + B_tgts)))))

private lemma bt_tgts_bl {q : ℕ} (hq : 4095 ≤ q) (bA : ℕ)
    (d : ℕ) (hd : d ≤ Depth.kk q + 1) (cnt : ℕ) (hcnt : cnt ≤ nodeCnt q d)
    (tgts : Fin (nodeCnt q d) → DyadicMat (2 ^ Round.bB q (Depth.kk q + 1 - d)))
    (htb : ∀ k, (tgts k).maxBitLen ≤ bTop q bA) :
    (partialRow (fun k => valOfDyadicMat (tgts k)) cnt hcnt).bitLen ≤
      5 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10) := by
  let N := 2 ^ q
  let Md := 2 ^ Round.bB q (Depth.kk q + 1 - d)
  have hcons := nodeCnt_mul_dim_sq hq d hd
  have hMd1 : 1 ≤ Md := Nat.one_le_two_pow
  have h1 := bitLen_partialRow_le (fun k => valOfDyadicMat (tgts k)) cnt hcnt
    (fun k => bitLen_valOfDyadicMat_le_sq_of_pos hMd1 (tgts k) (htb k))
  have h2 : cnt * (1 + 4 * Md ^ 2 * (bTop q bA + 10)) ≤
      nodeCnt q d * (1 + 4 * Md ^ 2 * (bTop q bA + 10)) := Nat.mul_le_mul_right _ hcnt
  have h3 : nodeCnt q d * (1 + 4 * Md ^ 2 * (bTop q bA + 10)) =
      nodeCnt q d + 4 * (nodeCnt q d * Md ^ 2) * (bTop q bA + 10) := by ring
  have hnc_le : nodeCnt q d ≤ N * N := by dsimp only [N]; rw [← sq]; exact nodeCnt_le_sq hq hd
  have hcons' : nodeCnt q d * Md ^ 2 = N * N := by
    dsimp only [Md, N] at hcons ⊢
    rw [← sq]; exact hcons
  rw [h3, hcons'] at h2
  have hsq : 2 ^ q * 2 ^ q + 1 ≤ (2 ^ q + 1) ^ 2 := by
    have : (2 ^ q + 1) ^ 2 = 2 ^ q * 2 ^ q + 2 * 2 ^ q + 1 := by ring
    omega
  have hb1 : 1 ≤ bTop q bA + 10 := by omega
  dsimp only [N] at h2 hnc_le ⊢
  nlinarith only [h1, h2, hnc_le, hsq, hb1]

private lemma bt_level_bl {q : ℕ} (hq : 4095 ≤ q)
    (seeds : SeedLevels q) (d : Fin (Depth.kk q + 1)) (cnt : ℕ) (hcnt : cnt ≤ nodeCnt q d.val) :
    let kk := Depth.kk q
    let h : Fin (kk + 1) := ⟨kk - d.val, by omega⟩
    let hd_eq : kk - h.val = d.val := by dsimp only [h]; omega
    (partialRow (fun p : Fin (nodeCnt q d.val) =>
      valOfPair (valOfBits (seeds h ⟨p.val, by rw [hd_eq]; exact p.isLt⟩).1)
        (valOfBits (seeds h ⟨p.val, by rw [hd_eq]; exact p.isLt⟩).2)) cnt hcnt).bitLen ≤
      700 * (2 ^ q + 1) ^ 2 * (q + 1) ^ 3 := by
  intro kk h hd_eq
  let N := 2 ^ q
  have hPair_bl : ∀ (h0 : ℕ) (hh : h0 < kk + 1) (sd : Round.SeedPair (polyWalshFamC q) h0),
      (valOfPair (valOfBits sd.1) (valOfBits sd.2)).bitLen ≤ 600 * (q + 1) ^ 3 := by
    intro h0 hh sd
    have h1 := bitLen_valOfBits_le sd.1
    have h2 := bitLen_valOfBits_le sd.2
    have h3 : (polyWalshFamC q).r h0 ≤ 68 * (q + 1) ^ 3 := polyWalshFamC_r_le hq hh
    have hq1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    simp only [valOfPair, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    nlinarith only [h1, h2, h3, hq1]
  have h1 := bitLen_partialRow_le
    (fun p : Fin (nodeCnt q d.val) =>
      valOfPair (valOfBits (seeds h ⟨p.val, by rw [hd_eq]; exact p.isLt⟩).1)
        (valOfBits (seeds h ⟨p.val, by rw [hd_eq]; exact p.isLt⟩).2))
    cnt hcnt (fun p => hPair_bl h.val h.isLt (seeds h ⟨p.val, by rw [hd_eq]; exact p.isLt⟩))
  have hnc : nodeCnt q d.val ≤ N * N := by
    dsimp only [N]; rw [← sq]; exact nodeCnt_le_sq hq (Nat.le_of_lt d.isLt)
  have h2 : cnt * (1 + 600 * (q + 1) ^ 3) ≤ (N * N) * (1 + 600 * (q + 1) ^ 3) :=
    Nat.mul_le_mul_right _ (le_trans hcnt hnc)
  have hq1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hsq : 2 ^ q * 2 ^ q + 1 ≤ (2 ^ q + 1) ^ 2 := by
    have : (2 ^ q + 1) ^ 2 = 2 ^ q * 2 ^ q + 2 * 2 ^ q + 1 := by ring
    omega
  dsimp only [N] at h2 ⊢
  nlinarith only [h1, h2, hq1, hsq]

private lemma bt_seedsAll_bl {q : ℕ} (hq : 4095 ≤ q)
    (seeds : SeedLevels q) (d : ℕ) (hd : d ≤ Depth.kk q + 1) :
    (partialRow (btLevelVal seeds) d hd).bitLen ≤
      (q + 2) * (700 * (2 ^ q + 1) ^ 2 * (q + 1) ^ 3 + 2) := by
  let B_seedL := 700 * (2 ^ q + 1) ^ 2 * (q + 1) ^ 3
  have hkk1_le : Depth.kk q + 1 ≤ q + 1 := kk_succ_le q
  have h1 := bitLen_partialRow_le (btLevelVal seeds) d hd (fun j => by
    have hlv := bt_level_bl hq seeds j (nodeCnt q j.val) le_rfl
    dsimp only at hlv
    have hp : partialRow (fun p : Fin (nodeCnt q j.val) =>
        valOfPair (valOfBits (seeds ⟨Depth.kk q - j.val, by omega⟩
          ⟨p.val, by rw [show Depth.kk q - (Depth.kk q - j.val) = j.val by omega]; exact p.isLt⟩).1)
          (valOfBits (seeds ⟨Depth.kk q - j.val, by omega⟩
            ⟨p.val, by rw [show Depth.kk q - (Depth.kk q - j.val) = j.val by omega]; exact p.isLt⟩).2))
        (nodeCnt q j.val) le_rfl = btLevelVal seeds j :=
      partialRow_valOfFinVec
        (fun sd : Round.SeedPair (polyWalshFamC q) (Depth.kk q - j.val) =>
          valOfPair (valOfBits sd.1) (valOfBits sd.2))
        (fun p : Fin (nodeCnt q j.val) =>
          seeds ⟨Depth.kk q - j.val, by omega⟩
            ⟨p.val, by rw [show Depth.kk q - (Depth.kk q - j.val) = j.val by omega]; exact p.isLt⟩)
    rwa [hp] at hlv)
  have h2 : d * (1 + B_seedL) ≤ (q + 1) * (1 + B_seedL) := Nat.mul_le_mul_right _ (le_trans hd hkk1_le)
  dsimp only [B_seedL] at h1 h2 ⊢
  nlinarith only [h1, h2]

private lemma four_mul_le_two_pow_add_eight : ∀ m : ℕ, 4 * m ≤ 2 ^ m + 8
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | m + 3 => by
    have ih := four_mul_le_two_pow_add_eight (m + 2)
    have h4 : 4 ≤ 2 ^ (m + 2) := le_trans (by decide : 4 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [pow_succ]; omega

private lemma progBuildTree_depthStep_spec {q : ℕ} (hq : 4095 ≤ q)
    (qReg schedReg irredTblReg base bA : ℕ)
    (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1))
    (hq_out : OutBlock qReg base 94) (hs_out : OutBlock schedReg base 94)
    (hi_out : OutBlock irredTblReg base 94)
    (d : ℕ) (hd : d < Depth.kk q + 1) :
    LVSpec (btDepthBody qReg schedReg irredTblReg base)
      (fun env => btOuterInv hq qReg schedReg irredTblReg base bA A_ix d env ∧
        env (base + 2) = valOfNat d ∧ env (base + 1) = valOfNat (Depth.kk q + 1))
      (fun _ env' => btOuterInv hq qReg schedReg irredTblReg base bA A_ix (d + 1) env')
      (fun _ => (btBDepth q bA : ENNReal)) := by
  let rKk := base; let rKk1 := base + 1; let rD := base + 2; let rH := base + 3
  let rCurTgts := base + 4; let rSeedsAll := base + 5; let rLevelSeeds := base + 6
  let rNextTgts := base + 7; let rNodeCnt := base + 8; let rP := base + 9
  let kk := Depth.kk q; let kk1 := kk + 1; let N := 2 ^ q
  let B_tgts := 5 * (N + 1) ^ 2 * (bTop q bA + 10)
  let B_seedL := 700 * (N + 1) ^ 2 * (q + 1) ^ 3
  let B_node := btBNode q bA
  let h := kk - d
  have hh : h < kk1 := by omega
  have hdh : d + (h + 1) = kk1 := by omega
  have hkk1_sub : kk1 - d = h + 1 := by omega
  have hkk1_sub1 : kk1 - (d + 1) = h := by omega
  have hkk1_le : kk1 ≤ q + 1 := kk_succ_le q
  let R := (Round.shp q).R h
  let M := nodeCnt q d
  have hM_le : M ≤ N * N := by dsimp only [M, N]; rw [← sq]; exact nodeCnt_le_sq hq (Nat.le_of_lt hd)
  have hM1_eq : nodeCnt q (d + 1) = M * (R * R) := rfl
  have hM_sz : M.size ≤ (N * N).size := nat_size_mono hM_le
  have hne : ∀ reg, OutBlock reg base 94 → ∀ r, InBlock r base 94 → reg ≠ r :=
    fun _ ho _ hr => outBlock_ne_inBlock ho hr
  let Fix : (ℕ → Val) → Prop := btFix q qReg schedReg irredTblReg base
  have hFix_set : ∀ e r, InBlock r base 94 → r ≠ rKk → r ≠ rKk1 → ∀ v, Fix e → Fix (envSet e r v) := by
    intro e r hr h1 h2 v ⟨hf1, hf2, hf3, hf4, hf5⟩
    exact ⟨by rw [envSet_ne _ (hne qReg hq_out r hr), hf1],
      by rw [envSet_ne _ (hne schedReg hs_out r hr), hf2],
      by rw [envSet_ne _ (hne irredTblReg hi_out r hr), hf3],
      by rw [envSet_ne _ h1.symm, hf4], by rw [envSet_ne _ h2.symm, hf5]⟩
  let nodeBody : RandomProg := btNodeBody qReg schedReg irredTblReg base
  have hNode_mods : ∀ r ∈ nodeBody.mods, InBlock r base 94 ∧ r ≠ rKk ∧ r ≠ rKk1 ∧
      r ≠ rD ∧ r ≠ rH ∧ r ≠ rCurTgts ∧ r ≠ rSeedsAll ∧ r ≠ rNodeCnt ∧ r ≠ rP := by
    intro r hr
    dsimp only [nodeBody, btNodeBody] at hr
    simp only [mods_seq, mods_assign, Stmt.mods_lift, Finset.mem_union, Finset.mem_singleton] at hr
    rcases hr with h1 | hfn | h1 | h1 | hap
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rcases progFindNodeSeeds_mods _ _ _ _ _ _ _ _ _ r hfn with h1 | h1 | h1 | ⟨ha, hb⟩ <;>
        exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rcases progAppendArr_mods _ _ _ r hap with h1 | ⟨ha, hb⟩ <;>
        exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  let InnerInv : ℕ → (ℕ → Val) → Prop :=
    btInnerInv hq qReg schedReg irredTblReg base bA A_ix d hd
  have hNodeStep : ∀ p, p < M →
      LVSpec nodeBody
        (fun env => InnerInv p env ∧ env rP = valOfNat p ∧ env rNodeCnt = valOfNat M)
        (fun _ env' => InnerInv (p + 1) env')
        (fun _ => (B_node : ENNReal)) :=
    fun p hp => progBuildTree_nodeStep_spec hq qReg schedReg irredTblReg base bA A_ix
      hq_out hs_out hi_out d hd p hp
  have hInv_p : ∀ p env v, InnerInv p env → InnerInv p (envSet env rP v) := by
    intro p env v hI
    rcases hI with ⟨hF, hH, hp', seeds, tgts, nextArr, hSA, hCT, hLS, hNT, hE1, hE2, hE3⟩
    exact ⟨hFix_set env rP ⟨by omega, by omega⟩ (by omega) (by omega) v hF,
      by rw [envSet_ne _ (show base + 3 ≠ rP by omega), hH], hp', seeds, tgts, nextArr,
      by rw [envSet_ne _ (show base + 5 ≠ rP by omega), hSA],
      by rw [envSet_ne _ (show base + 4 ≠ rP by omega), hCT],
      by rw [envSet_ne _ (show base + 6 ≠ rP by omega), hLS],
      by rw [envSet_ne _ (show base + 7 ≠ rP by omega), hNT], hE1, hE2, hE3⟩
  have hForP := lvSpec_forR_const rP rNodeCnt M nodeBody InnerInv (B_node : ENNReal) (by omega)
    (fun hm => (hNode_mods rP hm).2.2.2.2.2.2.2.2 rfl)
    (fun hm => (hNode_mods rNodeCnt hm).2.2.2.2.2.2.2.1 rfl)
    hInv_p hNodeStep
  have hForP_cost : ((1 + 2 + (5 * M.size + 17) : ℕ) : ENNReal) +
      (M : ENNReal) * ((B_node : ENNReal) + ((5 * M.size + 17 + 1 + (2 * M.size + 10) : ℕ) : ENNReal)) ≤
      (((1 + 2 + (5 * (N * N).size + 17)) +
        (N * N) * (B_node + (5 * (N * N).size + 17 + 1 + (2 * (N * N).size + 10))) : ℕ) : ENNReal) := by
    have hnat : (1 + 2 + (5 * M.size + 17)) + M * (B_node + (5 * M.size + 17 + 1 + (2 * M.size + 10))) ≤
        (1 + 2 + (5 * (N * N).size + 17)) +
          (N * N) * (B_node + (5 * (N * N).size + 17 + 1 + (2 * (N * N).size + 10))) := by
      have h1 : B_node + (5 * M.size + 17 + 1 + (2 * M.size + 10)) ≤
          B_node + (5 * (N * N).size + 17 + 1 + (2 * (N * N).size + 10)) := by omega
      have h2 := Nat.mul_le_mul hM_le h1
      omega
    exact le_trans (by push_cast; exact le_rfl) (Nat.cast_le.mpr hnat)
  have hForP' := lvSpec_weaken_const hForP hForP_cost
  have hCastD : (1 : ENNReal) + ((2 * q + 10 : ℕ) : ENNReal) +
      ((1 : ENNReal) + (1 : ℕ) + ((1 : ENNReal) + (1 : ℕ) + ((1 : ENNReal) + ((2 * B_tgts : ℕ) : ENNReal) +
        ((1 : ENNReal) + (((1 + 2 + (5 * (N * N).size + 17)) +
          (N * N) * (B_node + (5 * (N * N).size + 17 + 1 + (2 * (N * N).size + 10))) : ℕ) : ENNReal) +
          ((1 : ENNReal) + ((2 * (q + 2) * (B_seedL + 2) + 2 * B_seedL : ℕ) : ENNReal) +
            (B_tgts : ENNReal)))))) = (btBDepth q bA : ENNReal) := by
    dsimp only [btBDepth, B_tgts, B_seedL, B_node, N]; push_cast; ring
  unfold btDepthBody
  rw [← hCastD]
  refine lvSpec_step_assign (B₁ := 2 * q + 10)
    (Mid := fun e => btOuterInv hq qReg schedReg irredTblReg base bA A_ix d e ∧ e rH = valOfNat h) ?_ ?_
  · intro env ⟨hO, hD, _⟩
    rcases hO with ⟨hF, hd', seeds, tgts, hSA, hCT, hE1, hE2⟩
    have hdk : d ≤ kk := by dsimp only [kk, kk1] at hd ⊢; omega
    have h4kk : 4 * kk ≤ q + 9 :=
      le_trans (four_mul_le_two_pow_add_eight kk) (by have := Depth.two_pow_kk_le q; dsimp only [kk]; omega)
    have hkk_sz : kk.size ≤ kk := nat_size_le_self kk
    have hdsz : d.size ≤ d := nat_size_le_self d
    have hrKk : env rKk = valOfNat kk := hF.2.2.2.1
    have hrD : env rD = valOfNat d := hD
    have hv : (evalExpr env (.sub (.var rKk) (.var rD))).1 = valOfNat h := by
      simp only [evalExpr, hrKk, hrD, valOfNat]
      congr 1; dsimp only [h]; omega
    have hc : (evalExpr env (.sub (.var rKk) (.var rD))).2 ≤ 2 * q + 10 := by
      have hbl1 : (valOfNat kk).bitLen = kk.size + 2 := bitLen_valOfNat kk
      have hbl2 : (valOfNat d).bitLen = d.size + 2 := bitLen_valOfNat d
      have hev : (evalExpr env (.sub (.var rKk) (.var rD))).2 =
          (valOfNat kk).bitLen + (valOfNat d).bitLen + (valOfNat kk).bitLen + (valOfNat d).bitLen := by
        simp only [evalExpr, hrKk, hrD, valOfNat]
      rw [hev, hbl1, hbl2]; omega
    refine ⟨⟨⟨hFix_set env rH ⟨by omega, by omega⟩ (by omega) (by omega) _ hF, hd', seeds, tgts,
      by rw [envSet_ne _ (by omega), hSA], by rw [envSet_ne _ (by omega), hCT], hE1, hE2⟩,
      by rw [envSet_self, hv]⟩, hc⟩
  · refine lvSpec_step_assign (B₁ := 1)
      (Mid := fun e => btOuterInv hq qReg schedReg irredTblReg base bA A_ix d e ∧
        e rH = valOfNat h ∧ e rLevelSeeds = .arr []) ?_ ?_
    · intro env ⟨hO, hHe⟩
      rcases hO with ⟨hF, hd', seeds, tgts, hSA, hCT, hE1, hE2⟩
      refine ⟨⟨⟨hFix_set env rLevelSeeds ⟨by omega, by omega⟩ (by omega) (by omega) _ hF, hd', seeds, tgts,
        by rw [envSet_ne _ (by omega), hSA], by rw [envSet_ne _ (by omega), hCT], hE1, hE2⟩,
        by rw [envSet_ne _ (by omega), hHe], by rw [envSet_self]; rfl⟩, by simp [evalExpr]⟩
    · refine lvSpec_step_assign (B₁ := 1)
        (Mid := fun e => btOuterInv hq qReg schedReg irredTblReg base bA A_ix d e ∧
          e rH = valOfNat h ∧ e rLevelSeeds = .arr [] ∧ e rNextTgts = .arr []) ?_ ?_
      · intro env ⟨hO, hHe, hLS⟩
        rcases hO with ⟨hF, hd', seeds, tgts, hSA, hCT, hE1, hE2⟩
        refine ⟨⟨⟨hFix_set env rNextTgts ⟨by omega, by omega⟩ (by omega) (by omega) _ hF, hd', seeds, tgts,
          by rw [envSet_ne _ (by omega), hSA], by rw [envSet_ne _ (by omega), hCT], hE1, hE2⟩,
          by rw [envSet_ne _ (by omega), hHe], by rw [envSet_ne _ (by omega), hLS],
          by rw [envSet_self]; rfl⟩, by simp [evalExpr]⟩
      · refine lvSpec_step_assign (B₁ := 2 * B_tgts)
          (Mid := fun e => InnerInv 0 e ∧ e rNodeCnt = valOfNat M) ?_ ?_
        · intro env ⟨hO, hHe, hLS, hNT⟩
          rcases hO with ⟨hF, hd', seeds, tgts, hSA, hCT, hE1, hE2⟩
          obtain ⟨hv, hc⟩ := evalExpr_len_valOfFinVec valOfDyadicMat tgts env (.var rCurTgts) hCT
          have hCT_bl : (valOfFinVec valOfDyadicMat tgts).bitLen ≤ B_tgts := by
            have h1 := bt_tgts_bl hq bA d hd' M le_rfl tgts (fun k => by
              have h2 := (hE2 k).2.2
              have h3 : d * 16 * (q + 1) ^ 2 ≤ kk1 * 16 * (q + 1) ^ 2 := by
                have ha : d * (16 * (q + 1) ^ 2) ≤ kk1 * (16 * (q + 1) ^ 2) :=
                  Nat.mul_le_mul_right (16 * (q + 1) ^ 2) hd'
                have hb : d * 16 * (q + 1) ^ 2 = d * (16 * (q + 1) ^ 2) := by ring
                have hc : kk1 * 16 * (q + 1) ^ 2 = kk1 * (16 * (q + 1) ^ 2) := by ring
                linarith
              unfold bTop eTop; dsimp only [kk1, kk] at h3 ⊢; omega)
            dsimp only [M] at h1
            have hp_ct : partialRow (fun k => valOfDyadicMat (tgts k)) (nodeCnt q d) le_rfl =
                valOfFinVec valOfDyadicMat tgts := partialRow_valOfFinVec valOfDyadicMat tgts
            rwa [hp_ct] at h1
          let tgts' : Fin M → DyadicMat (2 ^ Round.bB q (h + 1)) := fun k =>
            Matrix.reindex (finCongr (congrArg (fun m => 2 ^ Round.bB q m) hkk1_sub))
              (finCongr (congrArg (fun m => 2 ^ Round.bB q m) hkk1_sub)) (tgts k)
          have htgts'_val : valOfFinVec valOfDyadicMat tgts' = valOfFinVec valOfDyadicMat tgts := by
            unfold valOfFinVec; apply congrArg Val.arr; apply List.ext_getElem
            · simp only [List.length_map, List.length_ofFn]; rfl
            · intro idx hi1 hi2
              simp only [List.length_map, List.length_ofFn] at hi1 hi2
              rw [List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
              exact valOfDyadicMat_finCongr _ _
          refine ⟨⟨⟨hFix_set env rNodeCnt ⟨by omega, by omega⟩ (by omega) (by omega) _ hF,
            by rw [envSet_ne _ (by omega), hHe], Nat.zero_le _, seeds, tgts',
            (fun k => False.elim (by simpa using k.isLt)),
            by rw [envSet_ne _ (by omega), hSA],
            by rw [envSet_ne _ (by omega), hCT, htgts'_val],
            by rw [envSet_ne _ (by omega), hLS]; exact (partialRow_zero _).symm,
            by rw [envSet_ne _ (by omega), hNT]; simp [valOfFinVec, valOfList],
            hE1, fun q0 => ?_, fun k => False.elim (by simpa using k.isLt)⟩, by rw [envSet_self, hv]⟩, ?_⟩
          · have hq0 := hE2 q0
            have hg_mat : ∀ (h1 h2 : ℕ) (heq : h1 = h2) (hh1 : h1 ≤ kk1) (hh2 : h2 ≤ kk1)
                (X : DyadicMat (2 ^ Round.bB q h1)),
                matToIx hq hh2 (DyadicMat.toMat (Matrix.reindex (finCongr (congrArg (fun m => 2 ^ Round.bB q m) heq))
                  (finCongr (congrArg (fun m => 2 ^ Round.bB q m) heq)) X)) =
                heq ▸ matToIx hq hh1 X.toMat := by
              intro h1 h2 heq; subst heq; intros; rfl
            have hg_tgt : ∀ (h1 h2 : ℕ) (heq : h1 = h2) (hs1 : d + h1 = kk1) (hs2 : d + h2 = kk1),
                nodeTgtAt hq seeds A_ix d h2 hs2 q0 = heq ▸ nodeTgtAt hq seeds A_ix d h1 hs1 q0 := by
              intro h1 h2 heq; subst heq; intros; rfl
            have hg_b : ∀ {a b : ℕ} (hab : a = b) (X : DyadicMat a),
                DyadicMat.maxBitLen (Matrix.reindex (finCongr hab) (finCongr hab) X) = X.maxBitLen := by
              intro a b hab; subst hab; intros; rfl
            have hg_e : ∀ {a b : ℕ} (hab : a = b) (X : DyadicMat a) (e0 : ℕ),
                (∀ x y, (X x y).e ≤ e0) →
                ∀ x y, (Matrix.reindex (finCongr hab) (finCongr hab) X x y).e ≤ e0 := by
              intro a b hab; subst hab; intro X e0 hX x y; exact hX x y
            refine ⟨?_, hg_e _ (tgts q0) _ hq0.2.1, by rw [hg_b]; exact hq0.2.2⟩
            rw [hg_mat (kk1 - d) (h + 1) hkk1_sub (by omega) hh (tgts q0),
              hg_tgt (kk1 - d) (h + 1) hkk1_sub (by omega) hdh, hq0.1]
          · rw [hc]
            have hCT' : env rCurTgts = valOfFinVec valOfDyadicMat tgts := hCT
            have hev : (evalExpr env (.var rCurTgts)).2 = (valOfFinVec valOfDyadicMat tgts).bitLen := by
              simp only [evalExpr, hCT']
            rw [hev]; omega
        · refine lvSpec_step hForP'
            (Mid := fun e => Fix e ∧ ∃ (seeds : SeedLevels q)
              (nextArr : Fin (nodeCnt q (d + 1)) → DyadicMat (2 ^ Round.bB q (kk1 - (d + 1)))),
              e rSeedsAll = partialRow (btLevelVal seeds) d (le_of_lt hd) ∧
              e rLevelSeeds = btLevelVal seeds ⟨d, hd⟩ ∧
              e rNextTgts = valOfFinVec valOfDyadicMat nextArr ∧
              (∀ (j hj : ℕ) (hsum : j + hj = kk1), j ≤ d + 1 → ∀ q0 : Fin (nodeCnt q j),
                ‖nodeTgtAt hq seeds A_ix j hj hsum q0‖ ≤ Round.aS q hj ∧
                Round.tau ((Round.shp q).dim hj) (nodeTgtAt hq seeds A_ix j hj hsum q0) ≤ Round.tauS q hj) ∧
              (∀ k : Fin (nodeCnt q (d + 1)),
                matToIx hq (show kk1 - (d + 1) ≤ kk1 by omega) (nextArr k).toMat =
                  nodeTgtAt hq seeds A_ix (d + 1) (kk1 - (d + 1)) (by omega) k ∧
                (∀ x y, (nextArr k x y).e ≤ bA + (d + 1) * 16 * (q + 1) ^ 2) ∧
                (nextArr k).maxBitLen ≤ bA + (d + 1) * 16 * (q + 1) ^ 2 + q + 4)) ?_ ?_
          · intro _ e₁ _ hPost _
            rcases hPost with ⟨⟨hF, _, _, seeds, _, nextArr, hSA, _, hLS, hNT, hEnvLe, _, hNextP⟩, _, _⟩
            let nextArr' : Fin (nodeCnt q (d + 1)) → DyadicMat (2 ^ Round.bB q (kk1 - (d + 1))) := fun k =>
              Matrix.reindex (finCongr (congrArg (fun m => 2 ^ Round.bB q m) hkk1_sub1.symm))
                (finCongr (congrArg (fun m => 2 ^ Round.bB q m) hkk1_sub1.symm)) (nextArr ⟨k.val, by rw [← hM1_eq]; exact k.isLt⟩)
            have hNT_eq : valOfFinVec valOfDyadicMat nextArr = valOfFinVec valOfDyadicMat nextArr' := by
              unfold valOfFinVec; apply congrArg Val.arr
              apply List.ext_getElem
              · simp only [List.length_map, List.length_ofFn, hM1_eq]; rfl
              · intro idx hi1 hi2
                simp only [List.length_map, List.length_ofFn] at hi1 hi2
                rw [List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
                exact (valOfDyadicMat_finCongr _ _).symm
            have hLS_eq : partialRow (fun idx : Fin M =>
                let hFin : Fin kk1 := ⟨h, hh⟩
                let idx' : Fin (nodeCnt q (kk - hFin.val)) := ⟨idx.val, by rw [show kk - hFin.val = d by dsimp only [hFin]; omega]; exact idx.isLt⟩
                valOfPair (valOfBits (seeds hFin idx').1) (valOfBits (seeds hFin idx').2)) M le_rfl =
                btLevelVal seeds ⟨d, hd⟩ := by
              exact partialRow_valOfFinVec
                (fun sd : Round.SeedPair (polyWalshFamC q) h => valOfPair (valOfBits sd.1) (valOfBits sd.2))
                (fun idx : Fin M => seeds ⟨h, hh⟩ ⟨idx.val, by rw [show kk - h = d by dsimp only [h]; omega]; exact idx.isLt⟩)
            have hNext'_spec : ∀ k : Fin (nodeCnt q (d + 1)),
                matToIx hq (show kk1 - (d + 1) ≤ kk1 by omega) (nextArr' k).toMat =
                  nodeTgtAt hq seeds A_ix (d + 1) (kk1 - (d + 1)) (by omega) k ∧
                (∀ x y, (nextArr' k x y).e ≤ bA + (d + 1) * 16 * (q + 1) ^ 2) ∧
                (nextArr' k).maxBitLen ≤ bA + (d + 1) * 16 * (q + 1) ^ 2 + q + 4 ∧
                ‖matToIx hq (show kk1 - (d + 1) ≤ kk1 by omega) (nextArr' k).toMat‖ ≤ Round.aS q (kk1 - (d + 1)) ∧
                Round.tau ((Round.shp q).dim (kk1 - (d + 1)))
                  (matToIx hq (show kk1 - (d + 1) ≤ kk1 by omega) (nextArr' k).toMat) ≤ Round.tauS q (kk1 - (d + 1)) := by
              intro k
              have hk0 := hNextP ⟨k.val, by rw [← hM1_eq]; exact k.isLt⟩
              have hg_all : ∀ (h1 h2 : ℕ) (heq : h1 = h2) (hh1 : h1 ≤ kk1) (hh2 : h2 ≤ kk1)
                  (hs1 : d + 1 + h1 = kk1) (hs2 : d + 1 + h2 = kk1)
                  (X : DyadicMat (2 ^ Round.bB q h1)),
                  let Y : DyadicMat (2 ^ Round.bB q h2) :=
                    Matrix.reindex (finCongr (congrArg (fun m => 2 ^ Round.bB q m) heq)) (finCongr (congrArg (fun m => 2 ^ Round.bB q m) heq)) X
                  (matToIx hq hh1 X.toMat = nodeTgtAt hq seeds A_ix (d + 1) h1 hs1 k ∧
                    (∀ x y, (X x y).e ≤ bA + (d + 1) * 16 * (q + 1) ^ 2) ∧
                    X.maxBitLen ≤ bA + (d + 1) * 16 * (q + 1) ^ 2 + q + 4 ∧
                    ‖matToIx hq hh1 X.toMat‖ ≤ Round.aS q h1 ∧
                    Round.tau ((Round.shp q).dim h1) (matToIx hq hh1 X.toMat) ≤ Round.tauS q h1) →
                  (matToIx hq hh2 Y.toMat = nodeTgtAt hq seeds A_ix (d + 1) h2 hs2 k ∧
                    (∀ x y, (Y x y).e ≤ bA + (d + 1) * 16 * (q + 1) ^ 2) ∧
                    Y.maxBitLen ≤ bA + (d + 1) * 16 * (q + 1) ^ 2 + q + 4 ∧
                    ‖matToIx hq hh2 Y.toMat‖ ≤ Round.aS q h2 ∧
                    Round.tau ((Round.shp q).dim h2) (matToIx hq hh2 Y.toMat) ≤ Round.tauS q h2) := by
                intro h1 h2 heq; subst heq; intro _ _ _ _ X Y hX; exact hX
              exact hg_all h (kk1 - (d + 1)) hkk1_sub1.symm (Nat.le_of_lt hh) (by omega) (by omega) (by omega) _ hk0
            refine ⟨hF, seeds, nextArr', hSA, by rw [hLS, hLS_eq], by rw [hNT, hNT_eq], ?_,
              fun k => ⟨(hNext'_spec k).1, (hNext'_spec k).2.1, (hNext'_spec k).2.2.1⟩⟩
            intro j hj hsum hjd1 q0
            by_cases hjd : j ≤ d
            · exact hEnvLe j hj hsum hjd q0
            · have hj_eq : j = d + 1 := by omega
              subst hj_eq
              have hjeq : hj = kk1 - (d + 1) := by omega
              subst hjeq
              have h1 := hNext'_spec q0
              rw [← h1.1]; exact ⟨h1.2.2.2.1, h1.2.2.2.2⟩
          · refine lvSpec_step_assign (B₁ := 2 * (q + 2) * (B_seedL + 2) + 2 * B_seedL)
              (Mid := fun e => Fix e ∧ ∃ (seeds : SeedLevels q)
                (nextArr : Fin (nodeCnt q (d + 1)) → DyadicMat (2 ^ Round.bB q (kk1 - (d + 1)))),
                e rSeedsAll = partialRow (btLevelVal seeds) (d + 1) hd ∧
                e rNextTgts = valOfFinVec valOfDyadicMat nextArr ∧
                (∀ (j hj : ℕ) (hsum : j + hj = kk1), j ≤ d + 1 → ∀ q0 : Fin (nodeCnt q j),
                  ‖nodeTgtAt hq seeds A_ix j hj hsum q0‖ ≤ Round.aS q hj ∧
                  Round.tau ((Round.shp q).dim hj) (nodeTgtAt hq seeds A_ix j hj hsum q0) ≤ Round.tauS q hj) ∧
                (∀ k : Fin (nodeCnt q (d + 1)),
                  matToIx hq (show kk1 - (d + 1) ≤ kk1 by omega) (nextArr k).toMat =
                    nodeTgtAt hq seeds A_ix (d + 1) (kk1 - (d + 1)) (by omega) k ∧
                  (∀ x y, (nextArr k x y).e ≤ bA + (d + 1) * 16 * (q + 1) ^ 2) ∧
                  (nextArr k).maxBitLen ≤ bA + (d + 1) * 16 * (q + 1) ^ 2 + q + 4)) ?_ ?_
            · intro e ⟨hF, seeds, nextArr, hSA, hLS, hNT, hEnv', hNxt'⟩
              obtain ⟨hv, hc⟩ := evalExpr_push_partialRow (btLevelVal seeds) hd e (.var rSeedsAll)
                (.var rLevelSeeds) hSA hLS
              have hbl1 : (partialRow (btLevelVal seeds) d (le_of_lt hd)).bitLen ≤ (q + 2) * (B_seedL + 2) :=
                bt_seedsAll_bl hq seeds d (le_of_lt hd)
              have hbl2 : (btLevelVal seeds ⟨d, hd⟩).bitLen ≤ B_seedL := by
                have hlv := bt_level_bl hq seeds ⟨d, hd⟩ (nodeCnt q d) le_rfl
                dsimp only at hlv
                have hp : partialRow (fun p : Fin (nodeCnt q d) =>
                    valOfPair (valOfBits (seeds ⟨kk - d, by omega⟩
                      ⟨p.val, by rw [show kk - (kk - d) = d by omega]; exact p.isLt⟩).1)
                      (valOfBits (seeds ⟨kk - d, by omega⟩
                        ⟨p.val, by rw [show kk - (kk - d) = d by omega]; exact p.isLt⟩).2))
                    (nodeCnt q d) le_rfl = btLevelVal seeds ⟨d, hd⟩ :=
                  partialRow_valOfFinVec
                    (fun sd : Round.SeedPair (polyWalshFamC q) (kk - d) =>
                      valOfPair (valOfBits sd.1) (valOfBits sd.2))
                    (fun p : Fin (nodeCnt q d) =>
                      seeds ⟨kk - d, by omega⟩
                        ⟨p.val, by rw [show kk - (kk - d) = d by omega]; exact p.isLt⟩)
                rwa [hp] at hlv
              refine ⟨⟨hFix_set e rSeedsAll ⟨by omega, by omega⟩ (by omega) (by omega) _ hF,
                seeds, nextArr, by rw [envSet_self, hv], by rw [envSet_ne _ (by omega), hNT],
                hEnv', hNxt'⟩, ?_⟩
              rw [hc]
              have hev1 : (evalExpr e (.var rSeedsAll)).2 = (partialRow (btLevelVal seeds) d (le_of_lt hd)).bitLen := by
                simp only [evalExpr, hSA]
              have hev2 : (evalExpr e (.var rLevelSeeds)).2 = (btLevelVal seeds ⟨d, hd⟩).bitLen := by
                simp only [evalExpr, hLS]
              rw [hev1, hev2]
              have hring : 2 * (q + 2) * (B_seedL + 2) = 2 * ((q + 2) * (B_seedL + 2)) := by ring
              omega
            · refine lvSpec_weaken (lvSpec_of_det (detSpec_last_assign (B := B_tgts) ?_))
                (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
              intro e ⟨hF, seeds, nextArr, hSA, hNT, hEnv', hNxt'⟩
              have hNT_bl : (valOfFinVec valOfDyadicMat nextArr).bitLen ≤ B_tgts := by
                have h1 := bt_tgts_bl hq bA (d + 1) hd (nodeCnt q (d + 1)) le_rfl nextArr (fun k => by
                  have h2 := (hNxt' k).2.2
                  have h3 : (d + 1) * 16 * (q + 1) ^ 2 ≤ kk1 * 16 * (q + 1) ^ 2 := by
                    have ha : (d + 1) * (16 * (q + 1) ^ 2) ≤ kk1 * (16 * (q + 1) ^ 2) :=
                      Nat.mul_le_mul_right (16 * (q + 1) ^ 2) hd
                    have hb : (d + 1) * 16 * (q + 1) ^ 2 = (d + 1) * (16 * (q + 1) ^ 2) := by ring
                    have hc : kk1 * 16 * (q + 1) ^ 2 = kk1 * (16 * (q + 1) ^ 2) := by ring
                    linarith
                  unfold bTop eTop; dsimp only [kk1, kk] at h3 ⊢; omega)
                have hp_nt : partialRow (fun k => valOfDyadicMat (nextArr k)) (nodeCnt q (d + 1)) le_rfl =
                    valOfFinVec valOfDyadicMat nextArr := partialRow_valOfFinVec valOfDyadicMat nextArr
                rwa [hp_nt] at h1
              have hNT' : e (base + 7) = valOfFinVec valOfDyadicMat nextArr := hNT
              refine ⟨⟨hFix_set e rCurTgts ⟨by omega, by omega⟩ (by omega) (by omega) _ hF,
                hd, seeds, nextArr, by rw [envSet_ne _ (by omega), hSA],
                by rw [envSet_self]; simp only [evalExpr, hNT'], hEnv', hNxt'⟩,
                by simp only [evalExpr, hNT']; exact hNT_bl⟩

/-- Certified Las Vegas correctness and expected bit-cost theorem for `progBuildTree`. -/
theorem progBuildTree_spec {q : ℕ} (hq : 4095 ≤ q)
    (qReg aReg schedReg irredTblReg outSeedsReg outLeafTgtsReg base : ℕ)
    (A : DyadicMat (2 ^ q)) (hA : ‖A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10)
    (hq_out : OutBlock qReg base 94) (ha_out : OutBlock aReg base 94)
    (hs_out : OutBlock schedReg base 94) (hi_out : OutBlock irredTblReg base 94)
    (hos_out : OutBlock outSeedsReg base 94) (hos_ne_l : outSeedsReg ≠ outLeafTgtsReg) :
    let A' : DyadicMat (2 ^ Round.bB q (Depth.kk q + 1)) :=
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) A
    let A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1) := matToIx hq le_rfl A'.toMat
    LVSpec (progBuildTree qReg aReg schedReg irredTblReg outSeedsReg outLeafTgtsReg base)
      (fun env => env qReg = valOfNat q ∧ env aReg = valOfDyadicMat A ∧
        env schedReg = valOfSchedule q ∧ env irredTblReg = valOfIrredTable q)
      (fun _ env' => ∃ (seeds : SeedLevels q)
          (leafTgts : Fin (nodeCnt q (Depth.kk q + 1)) → DyadicMat (2 ^ Depth.bexp q)),
        env' outSeedsReg = valOfSeedLevels seeds ∧
        env' outLeafTgtsReg = valOfFinVec valOfDyadicMat leafTgts ∧
        Round.Fixed (Round.alS q) (Round.aS q) (Depth.kk q + 1)
          (basesTC hq (Depth.kk q + 1) (rootSTree seeds)) A_ix ∧
        Round.LeafTau (Round.alS q) (2 * Round.lamS q 0) (Depth.kk q + 1)
          (basesTC hq (Depth.kk q + 1) (rootSTree seeds)) A_ix ∧
        (∀ k : Fin (nodeCnt q (Depth.kk q + 1)),
          let T' : DyadicMat (2 ^ Round.bB q 0) :=
            Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
              (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
          matToIx hq (Nat.zero_le _) T'.toMat =
            nodeTgtAt hq seeds A_ix (Depth.kk q + 1) 0 (by omega) k ∧
          (leafTgts k).maxBitLen ≤ bTop q A.maxBitLen))
      (fun _ => (costBuildTree q A.maxBitLen : ENNReal)) := by
  intro A' A_ix
  unfold progBuildTree
  let rKk := base; let rKk1 := base + 1; let rD := base + 2
  let rCurTgts := base + 4; let rSeedsAll := base + 5
  let kk := Depth.kk q; let kk1 := kk + 1; let N := 2 ^ q
  let bA := A.maxBitLen
  let B_tgts := 5 * (N + 1) ^ 2 * (bTop q bA + 10)
  let B_seedL := 700 * (N + 1) ^ 2 * (q + 1) ^ 3
  let B_app := costAppendArr (N * N) (15 * (N + 1) ^ 2 * (bTop q bA + 10)) B_tgts
    (4 * (N + 1) ^ 2 * (bTop q bA + 10))
  let B_node := btBNode q bA
  let B_depth := btBDepth q bA
  have hkk1_le : kk1 ≤ q + 1 := kk_succ_le q
  have hkk1_sz : kk1.size ≤ q + 1 := le_trans (nat_size_le_self kk1) hkk1_le
  have hSched_bl : (valOfSchedule q).bitLen ≤ 300 * (q + 2) ^ 2 := bitLen_valOfSchedule_le hq
  have hne : ∀ reg, OutBlock reg base 94 → ∀ r, InBlock r base 94 → reg ≠ r :=
    fun _ ho _ hr => outBlock_ne_inBlock ho hr
  let Fix : (ℕ → Val) → Prop := btFix q qReg schedReg irredTblReg base
  have hFix_set : ∀ e r, InBlock r base 94 → r ≠ rKk → r ≠ rKk1 → ∀ v, Fix e → Fix (envSet e r v) := by
    intro e r hr h1 h2 v ⟨hf1, hf2, hf3, hf4, hf5⟩
    exact ⟨by rw [envSet_ne _ (hne qReg hq_out r hr), hf1],
      by rw [envSet_ne _ (hne schedReg hs_out r hr), hf2],
      by rw [envSet_ne _ (hne irredTblReg hi_out r hr), hf3],
      by rw [envSet_ne _ h1.symm, hf4], by rw [envSet_ne _ h2.symm, hf5]⟩
  let OuterInv : ℕ → (ℕ → Val) → Prop :=
    btOuterInv hq qReg schedReg irredTblReg base bA A_ix
  let depthBody : RandomProg := btDepthBody qReg schedReg irredTblReg base
  have hDepth_mods : ∀ r ∈ depthBody.mods, InBlock r base 94 ∧ r ≠ rKk ∧ r ≠ rKk1 ∧ r ≠ rD := by
    intro r hr
    dsimp only [depthBody, btDepthBody, btNodeBody] at hr
    simp only [progForLV_mods, mods_seq, mods_assign, Stmt.mods_lift, Finset.mem_union,
      Finset.mem_singleton] at hr
    rcases hr with h | h | h | h | hLoop | h | h
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · rcases hLoop with h | hnb
      · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
      · rcases hnb with h | hfn | h | h | hap
        · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
        · rcases progFindNodeSeeds_mods _ _ _ _ _ _ _ _ _ r hfn with h | h | h | ⟨ha, hb⟩ <;>
            exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
        · rcases progAppendArr_mods _ _ _ r hap with h | ⟨ha, hb⟩ <;>
            exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
  have hInv_d : ∀ d env v, OuterInv d env → OuterInv d (envSet env rD v) := by
    intro d env v hO
    rcases hO with ⟨hF, hd', seeds, tgts, hSA, hCT, hE1, hE2⟩
    exact ⟨hFix_set env rD ⟨by omega, by omega⟩ (by omega) (by omega) v hF, hd', seeds, tgts,
      by rw [envSet_ne _ (by omega), hSA], by rw [envSet_ne _ (by omega), hCT], hE1, hE2⟩
  have hForD := lvSpec_forR_const rD rKk1 kk1 depthBody OuterInv (B_depth : ENNReal) (by omega)
    (fun hm => (hDepth_mods rD hm).2.2.2 rfl)
    (fun hm => (hDepth_mods rKk1 hm).2.2.1 rfl)
    hInv_d
    (fun d hd => progBuildTree_depthStep_spec hq qReg schedReg irredTblReg base bA A_ix
      hq_out hs_out hi_out d hd)
  -- Chain initialization ;; `progForLV rD rKk1 depthBody` ;; output copies:
  have hA_bl : (valOfDyadicMat A).bitLen ≤ B_tgts := by
    have h1 := bitLen_valOfDyadicMat_le_poly A (b := bTop q bA) (by unfold bTop eTop; omega)
    let X := (N + 1) ^ 2 * (bTop q bA + 10)
    have ha : 4 * (N + 1) ^ 2 * (bTop q bA + 10) = 4 * X := by dsimp only [X]; ring
    have hb : B_tgts = 5 * X := by dsimp only [B_tgts, X]; ring
    rw [ha] at h1; rw [hb]; omega
  have hInit_cost : (1 : ENNReal) + ((620 * (q + 2) ^ 2 : ℕ) : ENNReal) +
      ((1 : ENNReal) + ((2 * q + 10 : ℕ) : ENNReal) +
        ((1 : ENNReal) + ((2 * B_tgts + 4 : ℕ) : ENNReal) +
          ((1 : ENNReal) + (1 : ℕ) +
            ((1 : ENNReal) + (((1 + 2 + (5 * kk1.size + 17) : ℕ) : ENNReal) +
              (kk1 : ENNReal) * ((B_depth : ENNReal) + ((5 * kk1.size + 17 + 1 + (2 * kk1.size + 10) : ℕ) : ENNReal))) +
              ((1 : ENNReal) + (((q + 2) * (B_seedL + 2) : ℕ) : ENNReal) + (B_tgts : ENNReal)))))) ≤
      (costBuildTree q bA : ENNReal) := by
    have hnat : 1 + 620 * (q + 2) ^ 2 +
        (1 + (2 * q + 10) +
          (1 + (2 * B_tgts + 4) +
            (1 + 1 +
              (1 + (1 + 2 + (5 * kk1.size + 17) +
                kk1 * (B_depth + (5 * kk1.size + 17 + 1 + (2 * kk1.size + 10)))) +
                (1 + (q + 2) * (B_seedL + 2) + B_tgts))))) ≤
        costBuildTree q bA := by
      dsimp only [costBuildTree]
      have hNNsz : (N * N).size ≤ N * N := nat_size_le_self _
      have hN_ge : 10 ≤ N := le_trans (by decide : 10 ≤ 2 ^ 4)
        (Nat.pow_le_pow_right (by norm_num) (by omega : 4 ≤ q))
      have hNN_ge : 100 ≤ N * N := by nlinarith only [hN_ge]
      have hBnode_le : B_node + (5 * (N * N).size + 17 + 1 + (2 * (N * N).size + 10)) ≤
          costNodeUniform q bA + B_app + 4 * B_tgts + 4 * B_seedL + 2000 * (q + 2) ^ 3 + 20 * (N * N + 2) := by
        have hBn_eq : B_node = 1 + (2 * B_tgts + 2 * (N * N) + 6) +
            (1 + costNodeUniform q bA +
              (1 + (1800 * (q + 1) ^ 3 + 20) +
                (1 + (2 * B_seedL + 1200 * (q + 1) ^ 3 + 20) + B_app))) := rfl
        rw [hBn_eq]
        have h1 : (q + 1) ^ 3 ≤ (q + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have hN1 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        have hBsl_big : 1400 * (q + 1) ^ 3 ≤ 2 * B_seedL := by
          dsimp only [B_seedL]
          have := Nat.mul_le_mul_right ((q + 1) ^ 3) hN1
          nlinarith only [this]
        omega
      have hBdepth_le : B_depth + (5 * kk1.size + 17 + 1 + (2 * kk1.size + 10)) ≤
          (N * N + 1) * (costNodeUniform q bA + B_app + 4 * B_tgts + 4 * B_seedL +
            2000 * (q + 2) ^ 3 + 20 * (N * N + 2)) + 4 * (q + 2) * B_seedL + 4 * B_tgts + 2000 * (q + 2) ^ 2 := by
        have hBd_eq : B_depth = 1 + (2 * q + 10) + (1 + 1 + (1 + 1 + (1 + 2 * B_tgts +
            (1 + ((1 + 2 + (5 * (N * N).size + 17)) +
              (N * N) * (B_node + (5 * (N * N).size + 17 + 1 + (2 * (N * N).size + 10)))) +
              (1 + (2 * (q + 2) * (B_seedL + 2) + 2 * B_seedL) + B_tgts))))) := rfl
        rw [hBd_eq]
        have hmul := Nat.mul_le_mul_left (N * N) hBnode_le
        have h1 : (N * N + 1) * (costNodeUniform q bA + B_app + 4 * B_tgts + 4 * B_seedL +
            2000 * (q + 2) ^ 3 + 20 * (N * N + 2)) =
            (N * N) * (costNodeUniform q bA + B_app + 4 * B_tgts + 4 * B_seedL +
              2000 * (q + 2) ^ 3 + 20 * (N * N + 2)) +
            (costNodeUniform q bA + B_app + 4 * B_tgts + 4 * B_seedL +
              2000 * (q + 2) ^ 3 + 20 * (N * N + 2)) := by ring
        have h2 : 2 * (q + 2) * (B_seedL + 2) + 2 * B_seedL ≤ 4 * (q + 2) * B_seedL + 4 * (q + 2) := by
          have hq2 : 2 ≤ q + 2 := by omega
          have hb : 2 * B_seedL ≤ (q + 2) * B_seedL := Nat.mul_le_mul_right B_seedL hq2
          nlinarith only [hb]
        have hkk_sq : kk1.size ≤ (q + 2) ^ 2 := le_trans hkk1_sz (by nlinarith only [hq])
        have hq_sq2 : q + 2 ≤ (q + 2) ^ 2 := Nat.le_self_pow (by decide) _
        omega
      have hmulD := Nat.mul_le_mul hkk1_le hBdepth_le
      have hkk_mul : (q + 1) * ((N * N + 1) * (costNodeUniform q bA + B_app + 4 * B_tgts + 4 * B_seedL +
            2000 * (q + 2) ^ 3 + 20 * (N * N + 2)) + 4 * (q + 2) * B_seedL + 4 * B_tgts + 2000 * (q + 2) ^ 2) ≤
          (q + 2) * ((N * N + 1) * (costNodeUniform q bA + B_app + 4 * B_tgts + 4 * B_seedL +
            2000 * (q + 2) ^ 3 + 20 * (N * N + 2)) + 4 * (q + 2) * B_seedL + 4 * B_tgts + 2000 * (q + 2) ^ 2) :=
        Nat.mul_le_mul_right _ (by omega)
      have htail : (q + 2) * (B_seedL + 2) ≤ 10 * (q + 2) * B_seedL + 2 * (q + 2) := by
        have ha : (q + 2) * (B_seedL + 2) = (q + 2) * B_seedL + 2 * (q + 2) := by ring
        have hb : (q + 2) * B_seedL ≤ 10 * ((q + 2) * B_seedL) := by omega
        have hc : 10 * (q + 2) * B_seedL = 10 * ((q + 2) * B_seedL) := by ring
        omega
      change _ ≤ (q + 2) * ((N * N + 1) * (costNodeUniform q bA + B_app + 4 * B_tgts + 4 * B_seedL +
          2000 * (q + 2) ^ 3 + 20 * (N * N + 2)) + 4 * (q + 2) * B_seedL + 4 * B_tgts + 2000 * (q + 2) ^ 2) +
        10 * (q + 2) * B_seedL + 10 * B_tgts + 2000 * (q + 2) ^ 2
      have hkk_sq : kk1.size ≤ (q + 2) ^ 2 := le_trans hkk1_sz (by nlinarith only [hq])
      have hq_sq : 2 * q + 10 ≤ (q + 2) ^ 2 := by nlinarith only [hq]
      omega
    have hcast : ((1 : ENNReal) + ((620 * (q + 2) ^ 2 : ℕ) : ENNReal) +
        ((1 : ENNReal) + ((2 * q + 10 : ℕ) : ENNReal) +
          ((1 : ENNReal) + ((2 * B_tgts + 4 : ℕ) : ENNReal) +
            ((1 : ENNReal) + (1 : ℕ) +
              ((1 : ENNReal) + (((1 + 2 + (5 * kk1.size + 17) : ℕ) : ENNReal) +
                (kk1 : ENNReal) * ((B_depth : ENNReal) + ((5 * kk1.size + 17 + 1 + (2 * kk1.size + 10) : ℕ) : ENNReal))) +
                ((1 : ENNReal) + (((q + 2) * (B_seedL + 2) : ℕ) : ENNReal) + (B_tgts : ENNReal))))))) =
        ((1 + 620 * (q + 2) ^ 2 +
          (1 + (2 * q + 10) +
            (1 + (2 * B_tgts + 4) +
              (1 + 1 +
                (1 + (1 + 2 + (5 * kk1.size + 17) +
                  kk1 * (B_depth + (5 * kk1.size + 17 + 1 + (2 * kk1.size + 10)))) +
                  (1 + (q + 2) * (B_seedL + 2) + B_tgts))))) : ℕ) : ENNReal) := by
      push_cast; ring
    rw [hcast]
    exact Nat.cast_le.mpr hnat
  refine lvSpec_weaken_const ?_ hInit_cost
  refine lvSpec_step_assign (B₁ := 620 * (q + 2) ^ 2)
    (Mid := fun e => e qReg = valOfNat q ∧ e aReg = valOfDyadicMat A ∧
      e schedReg = valOfSchedule q ∧ e irredTblReg = valOfIrredTable q ∧ e rKk = valOfNat kk) ?_ ?_
  · intro e ⟨h1, h2, h3, h4⟩
    obtain ⟨xsSched, hSched_eq, hSched_len, hxs2⟩ : ∃ xs : List Val, valOfSchedule q = Val.arr xs ∧
        xs.length = 13 ∧ xs.getD 2 (.int 0) = valOfNat kk := ⟨_, rfl, rfl, rfl⟩
    have hci : (evalExpr e (.const 2)).1 = valOfNat 2 := rfl
    obtain ⟨hv, hc⟩ := evalExpr_get_arr e (.var schedReg) (.const 2) xsSched 2
      (by change e schedReg = _; rw [h3, hSched_eq]) hci
    refine ⟨⟨by rw [envSet_ne _ (hne qReg hq_out rKk ⟨le_rfl, by omega⟩), h1],
      by rw [envSet_ne _ (hne aReg ha_out rKk ⟨le_rfl, by omega⟩), h2],
      by rw [envSet_ne _ (hne schedReg hs_out rKk ⟨le_rfl, by omega⟩), h3],
      by rw [envSet_ne _ (hne irredTblReg hi_out rKk ⟨le_rfl, by omega⟩), h4],
      by rw [envSet_self, hv, hxs2]⟩, ?_⟩
    rw [hc]
    have hev2 : (evalExpr e (.const 2)).2 = 4 := by simp only [evalExpr, Val.bitLen_int]; decide
    have hbl2 : (valOfNat 2).bitLen = 4 := by simp only [valOfNat, Val.bitLen_int]; decide
    have hevS : (evalExpr e (.var schedReg)).2 = (Val.arr xsSched).bitLen := by
      simp only [evalExpr, h3, hSched_eq]
    rw [hevS, hev2, hbl2]
    have hbl_xs : (Val.arr xsSched).bitLen ≤ 300 * (q + 2) ^ 2 := by rw [← hSched_eq]; exact hSched_bl
    have hq2 : 1 ≤ (q + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith only [hbl_xs, hq2]
  · refine lvSpec_step_assign (B₁ := 2 * q + 10)
      (Mid := fun e => Fix e ∧ e aReg = valOfDyadicMat A) ?_ ?_
    · intro e ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨hv, hc⟩ := evalExpr_add_nat e (.var rKk) (.const 1) kk 1 h5 rfl
      have hkk_sz : kk.size ≤ q := le_trans (nat_size_le_self kk) (by omega)
      refine ⟨⟨⟨by rw [envSet_ne _ (hne qReg hq_out rKk1 ⟨by omega, by omega⟩), h1],
        by rw [envSet_ne _ (hne schedReg hs_out rKk1 ⟨by omega, by omega⟩), h3],
        by rw [envSet_ne _ (hne irredTblReg hi_out rKk1 ⟨by omega, by omega⟩), h4],
        by rw [envSet_ne _ (by omega), h5], by rw [envSet_self, hv]⟩,
        by rw [envSet_ne _ (hne aReg ha_out rKk1 ⟨by omega, by omega⟩), h2]⟩, ?_⟩
      rw [hc]
      have hev1 : (evalExpr e (.const 1)).2 = 3 := by simp only [evalExpr, Val.bitLen_int]; decide
      have hevK : (evalExpr e (.var rKk)).2 = (valOfNat kk).bitLen := by simp only [evalExpr, h5]
      rw [hevK, hev1, bitLen_valOfNat, bitLen_valOfNat, nat_size_one]; omega
    · refine lvSpec_step_assign (B₁ := 2 * B_tgts + 4)
        (Mid := fun e => Fix e ∧ e rCurTgts = valOfFinVec valOfDyadicMat (fun _ : Fin (nodeCnt q 0) => A')) ?_ ?_
      · intro e ⟨hF, hAe⟩
        obtain ⟨hv, hc⟩ := evalExpr_push_arr e .emptyArr (.var aReg) [] rfl
        have hA'_val : valOfDyadicMat A' = valOfDyadicMat A := valOfDyadicMat_finCongr _ A
        have hvec1 : Val.arr [valOfDyadicMat A] = valOfFinVec valOfDyadicMat (fun _ : Fin (nodeCnt q 0) => A') := by
          unfold valOfFinVec; congr 1
          apply List.ext_getElem
          · simp [nodeCnt]
          · intro idx hi1 hi2
            simp only [List.length_singleton] at hi1
            have : idx = 0 := by omega
            subst this; simp [hA'_val]
        refine ⟨⟨hFix_set e rCurTgts ⟨by omega, by omega⟩ (by omega) (by omega) _ hF,
          by rw [envSet_self, hv]; simp [evalExpr, hAe, hvec1]⟩, ?_⟩
        rw [hc]; simp only [evalExpr, hAe, Val.bitLen_arr, List.map_nil, List.sum_nil]; omega
      · refine lvSpec_step_assign (B₁ := 1)
          (Mid := fun e => OuterInv 0 e ∧ e rKk1 = valOfNat kk1) ?_ ?_
        · intro e ⟨hF, hCT⟩
          let seeds0 : SeedLevels q := fun _ _ => (fun _ => false, fun _ => false)
          let tgts0 : Fin (nodeCnt q 0) → DyadicMat (2 ^ Round.bB q (kk1 - 0)) := fun _ => A'
          have hRootEnv := root_envelopes_of_norm hq A hA
          have hA'_b : A'.maxBitLen = bA := by
            have hg : ∀ {a b : ℕ} (hab : a = b) (X : DyadicMat a),
                DyadicMat.maxBitLen (Matrix.reindex (finCongr hab) (finCongr hab) X) = X.maxBitLen := by
              intro a b hab; subst hab; intros; rfl
            exact hg _ A
          have hA'_e : ∀ x y, (A' x y).e ≤ bA := fun x y => by
            have h1 : (A' x y).e ≤ matMaxExp A' :=
              Finset.le_sup (f := fun p : Fin _ × Fin _ => (A' p.1 p.2).e) (Finset.mem_univ (x, y))
            have h2 : matMaxExp A' ≤ A'.maxBitLen := matMaxExp_le_maxBitLen A'
            omega
          refine ⟨⟨⟨hFix_set e rSeedsAll ⟨by omega, by omega⟩ (by omega) (by omega) _ hF,
            Nat.zero_le _, seeds0, tgts0,
            by rw [envSet_self]; exact (partialRow_zero _).symm,
            by rw [envSet_ne _ (by omega), hCT], ?_, ?_⟩,
            by rw [envSet_ne _ (by omega)]; exact hF.2.2.2.2⟩, by simp [evalExpr]⟩
          · intro j hj hsum hj0 p
            have hj_eq : j = 0 := by omega
            subst hj_eq
            have hjeq : hj = kk1 := by omega
            subst hjeq
            exact hRootEnv
          · intro p
            refine ⟨rfl, fun x y => by dsimp only [tgts0]; have := hA'_e x y; omega, by rw [hA'_b]; omega⟩
        · refine lvSpec_step hForD
            (Mid := fun e => ∃ (seeds : SeedLevels q)
                (leafTgts : Fin (nodeCnt q kk1) → DyadicMat (2 ^ Depth.bexp q)),
              e rSeedsAll = valOfSeedLevels seeds ∧
              e rCurTgts = valOfFinVec valOfDyadicMat leafTgts ∧
              Round.Fixed (Round.alS q) (Round.aS q) kk1 (basesTC hq kk1 (rootSTree seeds)) A_ix ∧
              Round.LeafTau (Round.alS q) (2 * Round.lamS q 0) kk1 (basesTC hq kk1 (rootSTree seeds)) A_ix ∧
              (∀ k : Fin (nodeCnt q kk1),
                let T' : DyadicMat (2 ^ Round.bB q 0) :=
                  Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
                    (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
                matToIx hq (Nat.zero_le _) T'.toMat = nodeTgtAt hq seeds A_ix kk1 0 (by omega) k ∧
                (leafTgts k).maxBitLen ≤ bTop q bA)) ?_ ?_
          · intro _ e₁ _ hPost _
            rcases hPost with ⟨⟨_, _, seeds, tgts, hSA, hCT, hEnvAll, hTgtLeaf⟩, _, _⟩
            have hSA_eq : partialRow (btLevelVal seeds) kk1 le_rfl = valOfSeedLevels seeds :=
              partialRow_valOfFinVec id (btLevelVal seeds)
            let leafTgts : Fin (nodeCnt q kk1) → DyadicMat (2 ^ Depth.bexp q) := fun k =>
              Matrix.reindex (finCongr (congrArg (2 ^ ·) (by rw [Nat.sub_self, bB_zero])))
                (finCongr (congrArg (2 ^ ·) (by rw [Nat.sub_self, bB_zero]))) (tgts k)
            have hCT_eq : valOfFinVec valOfDyadicMat tgts = valOfFinVec valOfDyadicMat leafTgts := by
              unfold valOfFinVec; apply congrArg Val.arr; apply List.ext_getElem
              · simp only [List.length_map, List.length_ofFn]
              · intro idx hi1 hi2
                simp only [List.length_map, List.length_ofFn] at hi1 hi2
                rw [List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
                exact (valOfDyadicMat_finCongr _ _).symm
            have hFL := fixed_and_leafTau_at hq seeds A_ix
              (fun j hj hsum p => hEnvAll j hj hsum (by omega) p) kk1 0 (by omega) ⟨0, nodeCnt_pos q 0⟩
            refine ⟨seeds, leafTgts, by rw [hSA, hSA_eq], by rw [hCT, hCT_eq], hFL.1, hFL.2, fun k => ?_⟩
            have hk0 := hTgtLeaf k
            have hsub0 : kk1 - kk1 = 0 := Nat.sub_self kk1
            have hback : ∀ (m : ℕ) (hm : m = 0) (hm0 : m ≤ kk1) (hsum : kk1 + m = kk1)
                (X : DyadicMat (2 ^ Round.bB q m)),
                let L : DyadicMat (2 ^ Depth.bexp q) :=
                  Matrix.reindex (finCongr (congrArg (2 ^ ·) (by rw [hm, bB_zero])))
                    (finCongr (congrArg (2 ^ ·) (by rw [hm, bB_zero]))) X
                let T' : DyadicMat (2 ^ Round.bB q 0) :=
                  Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
                    (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) L
                matToIx hq hm0 X.toMat = nodeTgtAt hq seeds A_ix kk1 m hsum k →
                X.maxBitLen ≤ bTop q bA →
                matToIx hq (Nat.zero_le _) T'.toMat = nodeTgtAt hq seeds A_ix kk1 0 (by omega) k ∧
                L.maxBitLen ≤ bTop q bA := by
              intro m hm; subst hm
              intro _ _ X L T' hX hXb
              have hT'_eq : T' = X := by
                ext r c; simp [T', L, Matrix.reindex_apply]
              have hLb : L.maxBitLen = X.maxBitLen := by
                have hg : ∀ {a b : ℕ} (hab : a = b) (Y : DyadicMat a),
                    DyadicMat.maxBitLen (Matrix.reindex (finCongr hab) (finCongr hab) Y) = Y.maxBitLen := by
                  intro a b hab; subst hab; intros; rfl
                exact hg _ X
              refine ⟨by rw [hT'_eq]; exact hX, by rw [hLb]; exact hXb⟩
            exact hback (kk1 - kk1) hsub0 (by omega) (by omega) (tgts k) hk0.1
              (by have hkb := hk0.2.2; unfold bTop eTop; dsimp only [kk1, kk] at hkb ⊢; omega)
          · refine lvSpec_step_assign (B₁ := (q + 2) * (B_seedL + 2))
              (Mid := fun e => ∃ (seeds : SeedLevels q)
                  (leafTgts : Fin (nodeCnt q kk1) → DyadicMat (2 ^ Depth.bexp q)),
                e outSeedsReg = valOfSeedLevels seeds ∧
                e rCurTgts = valOfFinVec valOfDyadicMat leafTgts ∧
                Round.Fixed (Round.alS q) (Round.aS q) kk1 (basesTC hq kk1 (rootSTree seeds)) A_ix ∧
                Round.LeafTau (Round.alS q) (2 * Round.lamS q 0) kk1 (basesTC hq kk1 (rootSTree seeds)) A_ix ∧
                (∀ k : Fin (nodeCnt q kk1),
                  let T' : DyadicMat (2 ^ Round.bB q 0) :=
                    Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
                      (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
                  matToIx hq (Nat.zero_le _) T'.toMat = nodeTgtAt hq seeds A_ix kk1 0 (by omega) k ∧
                  (leafTgts k).maxBitLen ≤ bTop q bA)) ?_ ?_
            · intro e ⟨seeds, leafTgts, hSA, hCT, hF, hLT, hK⟩
              have hbl : (partialRow (btLevelVal seeds) kk1 le_rfl).bitLen ≤ (q + 2) * (B_seedL + 2) :=
                bt_seedsAll_bl hq seeds kk1 le_rfl
              have hSA_eq : partialRow (btLevelVal seeds) kk1 le_rfl = valOfSeedLevels seeds :=
                partialRow_valOfFinVec id (btLevelVal seeds)
              rw [hSA_eq] at hbl
              have hSA' : e (base + 5) = valOfSeedLevels seeds := hSA
              refine ⟨⟨seeds, leafTgts, by rw [envSet_self]; simp only [evalExpr, hSA'],
                by rw [envSet_ne _ (hne outSeedsReg hos_out rCurTgts ⟨by omega, by omega⟩).symm, hCT],
                hF, hLT, hK⟩, by simp only [evalExpr, hSA']; exact hbl⟩
            · refine lvSpec_weaken (lvSpec_of_det (detSpec_last_assign (B := B_tgts) ?_))
                (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
              intro e ⟨seeds, leafTgts, hOS, hCT, hF, hLT, hK⟩
              have hCT_bl : (valOfFinVec valOfDyadicMat leafTgts).bitLen ≤ B_tgts := by
                have hsub0' : Round.bB q (kk1 - kk1) = Depth.bexp q := by rw [Nat.sub_self, bB_zero]
                have hdim0 : 2 ^ Depth.bexp q = 2 ^ Round.bB q (kk1 - kk1) := congrArg (2 ^ ·) hsub0'.symm
                let tgts0 : Fin (nodeCnt q kk1) → DyadicMat (2 ^ Round.bB q (kk1 - kk1)) := fun k =>
                  Matrix.reindex (finCongr hdim0) (finCongr hdim0) (leafTgts k)
                have h1 := bt_tgts_bl hq bA kk1 le_rfl (nodeCnt q kk1) le_rfl tgts0 (fun k => by
                  have hg : ∀ {a b : ℕ} (hab : a = b) (Y : DyadicMat a),
                      DyadicMat.maxBitLen (Matrix.reindex (finCongr hab) (finCongr hab) Y) = Y.maxBitLen := by
                    intro a b hab; subst hab; intros; rfl
                  rw [hg]; exact (hK k).2)
                have hp_t0 : partialRow (fun k => valOfDyadicMat (tgts0 k)) (nodeCnt q kk1) le_rfl =
                    valOfFinVec valOfDyadicMat tgts0 := partialRow_valOfFinVec valOfDyadicMat tgts0
                rw [hp_t0] at h1
                have heq : valOfFinVec valOfDyadicMat tgts0 = valOfFinVec valOfDyadicMat leafTgts := by
                  unfold valOfFinVec; apply congrArg Val.arr; apply List.ext_getElem
                  · simp only [List.length_map, List.length_ofFn]
                  · intro idx hi1 hi2
                    simp only [List.length_map, List.length_ofFn] at hi1 hi2
                    rw [List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
                    exact valOfDyadicMat_finCongr _ _
                rwa [heq] at h1
              have hCT' : e (base + 4) = valOfFinVec valOfDyadicMat leafTgts := hCT
              refine ⟨⟨seeds, leafTgts, by rw [envSet_ne _ hos_ne_l, hOS],
                by rw [envSet_self]; simp only [evalExpr, hCT'], hF, hLT, hK⟩,
                by simp only [evalExpr, hCT']; exact hCT_bl⟩

attribute [irreducible] progBuildTree

end TopDownBalancing

/-! ## Section 4: Leaf rounding, description packing, and bottom-up four-scale evaluation -/

section LeafRoundingAndBottomUp

attribute [local irreducible]
  progRoundLeaf progEvalPolyWalshFlat progEvalNode4Scale

lemma costRoundLeaf_mono_bt {b m bt₁ bt₂ : ℕ} (h : bt₁ ≤ bt₂) :
    costRoundLeaf b m bt₁ ≤ costRoundLeaf b m bt₂ := by
  unfold costRoundLeaf costSampleLeafCoords
  have h1 : 100000 * (b + 1) ^ 4 * (bt₁ + m + 20) ^ 2 ≤
      100000 * (b + 1) ^ 4 * (bt₂ + m + 20) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have h2 : 500 * (b + 1) ^ 4 * (bt₁ + m + 10) ≤
      500 * (b + 1) ^ 4 * (bt₂ + m + 10) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : 500 * (b + 1) ^ 2 * (bt₁ + m + 10) ^ 2 ≤
      500 * (b + 1) ^ 2 * (bt₂ + m + 10) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  omega

private lemma leaf_tot_le_two_pow_gridExp {q : ℕ} (hq : 4095 ≤ q)
    (M : Sec5.Mat (Round.shp q) 0) (hTau : Round.tau (Round.shp q).b M ≤ 2 * Round.lamS q 0)
    (ω : Sec5.LQ (Round.shp q) → Bool) :
    Prog.tot (Round.nqG (enc0LC q) (Round.gS q) M ω) ≤ 2 ^ Round.gridExp q :=
  massOKC_of_leafTau hq rfl (Round.gS_le q) 0 () M hTau ω

/-- Randomized loop rounding all `L = nodeCnt q (kk q + 1)` leaf targets independently via
`progRoundLeaf`, collecting both the `L` encoded leaf bitstrings (`outDescsReg`) and the `L`
rounded dyadic leaf matrices (`outMatsReg`). Uses 23 scratch registers `[base, base + 23)`. -/
def progRoundAllLeaves (bReg mReg leafTgtsReg outDescsReg outMatsReg base : ℕ) : RandomProg :=
  let rLim := base
  let rK := base + 1
  let rT := base + 2
  let rBits := base + 3
  let rMat := base + 4
  let rDescs := base + 5
  let rMats := base + 6
  let sub := base + 7
  let body : RandomProg :=
    .seq (.assign rT (.get (.var leafTgtsReg) (.var rK)))
      (.seq (progRoundLeaf bReg mReg rT rBits rMat sub)
        (.seq (.assign rDescs (.push (.var rDescs) (.var rBits)))
          (.assign rMats (.push (.var rMats) (.var rMat)))))
  .seq (.assign rLim (.len (.var leafTgtsReg)))
    (.seq (.assign rDescs .emptyArr)
      (.seq (.assign rMats .emptyArr)
        (.seq (progForLV rK rLim body)
          (.seq (.assign outDescsReg (.var rDescs))
            (.assign outMatsReg (.var rMats))))))

lemma progRoundAllLeaves_mods (bReg mReg leafTgtsReg outDescsReg outMatsReg base : ℕ) :
    ∀ r ∈ (progRoundAllLeaves bReg mReg leafTgtsReg outDescsReg outMatsReg base).mods,
      r = outDescsReg ∨ r = outMatsReg ∨ InBlock r base 23 := by
  intro r hr
  unfold progRoundAllLeaves at hr
  simp only [progForLV_mods, mods_seq, mods_assign, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | hLoop | rfl | rfl
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rcases hLoop with rfl | hBody
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · rcases hBody with rfl | hRL | rfl | rfl
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · rcases progRoundLeaf_mods _ _ _ _ _ _ r hRL with rfl | rfl | ⟨ha, hb⟩ <;>
          exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- Uniform polynomial expected bit-cost bound for `progRoundAllLeaves`. -/
noncomputable def costRoundAllLeaves (q bA : ℕ) : ℕ :=
  let N := 2 ^ q
  let b := 2 ^ Depth.bexp q
  let m := Round.gridExp q
  let B_tgts := 5 * (N + 1) ^ 2 * (bTop q bA + 10)
  let B_descs := 90 * (N + 1) ^ 2
  let B_mats := 5 * (N + 1) ^ 2 * (m + 12)
  let B_step := 1 + (2 * B_tgts + 2 * (N * N) + 6) +
    (1 + costRoundLeaf b m (bTop q bA) + (1 + 4 * B_descs + 4 * B_mats))
  1 + 2 * B_tgts + (1 + 1 + (1 + 1 +
    (1 + ((1 + 2 + (5 * (N * N).size + 17)) +
      (N * N) * (B_step + (5 * (N * N).size + 17 + 1 + (2 * (N * N).size + 10)))) +
      (1 + B_descs + B_mats))))

private lemma partialRow_congr {n : ℕ} (f g : Fin n → Val) (k : ℕ) (hk : k ≤ n)
    (hfg : ∀ i : Fin n, i.val < k → f i = g i) :
    partialRow f k hk = partialRow g k hk := by
  unfold partialRow; apply congrArg Val.arr; apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn]
    exact hfg ⟨i, by omega⟩ hi1

private lemma rl_descs_bl {q : ℕ} (hq : 4095 ≤ q)
    (cnt : ℕ) (hcnt : cnt ≤ nodeCnt q (Depth.kk q + 1))
    (bs : Fin (nodeCnt q (Depth.kk q + 1)) → Bits (Fin (Round.KL q))) :
    (partialRow (fun j => valOfBits (bs j)) cnt hcnt).bitLen ≤ 90 * (2 ^ q + 1) ^ 2 := by
  let b := 2 ^ Depth.bexp q
  let L := nodeCnt q (Depth.kk q + 1)
  have hcons := nodeCnt_mul_dim_sq hq (Depth.kk q + 1) le_rfl
  rw [Nat.sub_self, bB_zero] at hcons
  have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ Nat.one_le_two_pow
  have h1 := bitLen_partialRow_le (fun j => valOfBits (bs j)) cnt hcnt (fun j => by
    change (valOfBits (bs j)).bitLen ≤ 85 * b ^ 2
    have hbj := bitLen_valOfBits_le (bs j)
    have hmul : 1 + 4 * Round.KL q = 1 + 84 * b ^ 2 := by
      change 1 + 4 * (21 * b ^ 2) = _; ring
    omega)
  have h2 : cnt * (1 + 85 * b ^ 2) ≤ L * (1 + 85 * b ^ 2) := Nat.mul_le_mul_right _ hcnt
  have h3 : L * (1 + 85 * b ^ 2) = L + 85 * (L * b ^ 2) := by ring
  have hL_le : L ≤ (2 ^ q) ^ 2 := nodeCnt_le_sq hq le_rfl
  have hcons' : L * b ^ 2 = (2 ^ q) ^ 2 := hcons
  rw [h3, hcons'] at h2
  have hsq : (2 ^ q) ^ 2 + 1 ≤ (2 ^ q + 1) ^ 2 := by
    have : (2 ^ q + 1) ^ 2 = (2 ^ q) ^ 2 + 2 * 2 ^ q + 1 := by ring
    omega
  nlinarith only [h1, h2, hL_le, hsq]

private lemma rl_mats_bl {q : ℕ} (hq : 4095 ≤ q)
    (cnt : ℕ) (hcnt : cnt ≤ nodeCnt q (Depth.kk q + 1))
    (ms : Fin (nodeCnt q (Depth.kk q + 1)) → DyadicMat (2 ^ Depth.bexp q))
    (hmb : ∀ j, (ms j).maxBitLen ≤ Round.gridExp q + 2) :
    (partialRow (fun j => valOfDyadicMat (ms j)) cnt hcnt).bitLen ≤
      5 * (2 ^ q + 1) ^ 2 * (Round.gridExp q + 12) := by
  let b := 2 ^ Depth.bexp q
  let L := nodeCnt q (Depth.kk q + 1)
  have hcons := nodeCnt_mul_dim_sq hq (Depth.kk q + 1) le_rfl
  rw [Nat.sub_self, bB_zero] at hcons
  have hb1 : 1 ≤ b := Nat.one_le_two_pow
  have h1 := bitLen_partialRow_le (fun j => valOfDyadicMat (ms j)) cnt hcnt
    (fun j => bitLen_valOfDyadicMat_le_sq_of_pos hb1 (ms j) (hmb j))
  have h2 : cnt * (1 + 4 * b ^ 2 * (Round.gridExp q + 2 + 10)) ≤
      L * (1 + 4 * b ^ 2 * (Round.gridExp q + 2 + 10)) := Nat.mul_le_mul_right _ hcnt
  have h3 : L * (1 + 4 * b ^ 2 * (Round.gridExp q + 2 + 10)) =
      L + 4 * (L * b ^ 2) * (Round.gridExp q + 12) := by ring
  have hL_le : L ≤ (2 ^ q) ^ 2 := nodeCnt_le_sq hq le_rfl
  have hcons' : L * b ^ 2 = (2 ^ q) ^ 2 := hcons
  rw [h3, hcons'] at h2
  have hsq : (2 ^ q) ^ 2 + 1 ≤ (2 ^ q + 1) ^ 2 := by
    have : (2 ^ q + 1) ^ 2 = (2 ^ q) ^ 2 + 2 * 2 ^ q + 1 := by ring
    omega
  have hm1 : 1 ≤ Round.gridExp q + 12 := by omega
  nlinarith only [h1, h2, hL_le, hsq, hm1]

/-- Las Vegas correctness and expected bit-cost theorem for `progRoundAllLeaves`. -/
theorem progRoundAllLeaves_lv_spec {q : ℕ} (hq : 4095 ≤ q)
    (bReg mReg leafTgtsReg outDescsReg outMatsReg base bA : ℕ)
    (leafTgts : Fin (nodeCnt q (Depth.kk q + 1)) → DyadicMat (2 ^ Depth.bexp q))
    (hTau : ∀ k : Fin (nodeCnt q (Depth.kk q + 1)),
      let T' : DyadicMat (2 ^ Round.bB q 0) :=
        Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
          (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
      Round.tau (Round.shp q).b (matToIx hq (Nat.zero_le _) T'.toMat) ≤ 2 * Round.lamS q 0)
    (hBl : ∀ k : Fin (nodeCnt q (Depth.kk q + 1)), (leafTgts k).maxBitLen ≤ bTop q bA)
    (hb_out : OutBlock bReg base 23) (hm_out : OutBlock mReg base 23)
    (hlt_out : OutBlock leafTgtsReg base 23)
    (hod_out : OutBlock outDescsReg base 23) (hom_out : OutBlock outMatsReg base 23)
    (hod_ne_m : outDescsReg ≠ outMatsReg) :
    let b := 2 ^ Depth.bexp q
    let m := Round.gridExp q
    let L := nodeCnt q (Depth.kk q + 1)
    let T' : Fin L → DyadicMat (2 ^ Round.bB q 0) := fun k =>
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
    let bitsOf : Fin L → (Sec5.LQ (Round.shp q) → Bool) → Bits (Fin (Round.KL q)) := fun k ω =>
      Micro.encLB 7 (Depth.bexp q) (Round.KL q)
        (Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) (T' k).toMat) ω)
    let matOf : Fin L → (Sec5.LQ (Round.shp q) → Bool) → DyadicMat b := fun k ω =>
      leafMatOfInts b m (fun p =>
        Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) (T' k).toMat) ω
          (Prog.coordOf (Depth.bexp q) p.val))
    LVSpec (progRoundAllLeaves bReg mReg leafTgtsReg outDescsReg outMatsReg base)
      (fun env => env bReg = valOfNat b ∧ env mReg = valOfNat m ∧
        env leafTgtsReg = valOfFinVec valOfDyadicMat leafTgts)
      (fun _ env' => ∃ ωs : Fin L → (Sec5.LQ (Round.shp q) → Bool),
        env' outDescsReg = valOfFinVec (fun x => valOfBits x) (fun k => bitsOf k (ωs k)) ∧
        env' outMatsReg = valOfFinVec valOfDyadicMat (fun k => matOf k (ωs k)))
      (fun _ => (costRoundAllLeaves q bA : ENNReal)) := by
  intro b m L T' bitsOf matOf
  unfold progRoundAllLeaves
  let rLim := base; let rK := base + 1; let rT := base + 2
  let rBits := base + 3; let rMat := base + 4
  let rDescs := base + 5; let rMats := base + 6; let sub := base + 7
  let N := 2 ^ q
  let B_tgts := 5 * (N + 1) ^ 2 * (bTop q bA + 10)
  let B_descs := 90 * (N + 1) ^ 2
  let B_mats := 5 * (N + 1) ^ 2 * (m + 12)
  let B_step := 1 + (2 * B_tgts + 2 * (N * N) + 6) +
    (1 + costRoundLeaf b m (bTop q bA) + (1 + 4 * B_descs + 4 * B_mats))
  have hne : ∀ reg, OutBlock reg base 23 → ∀ r, InBlock r base 23 → reg ≠ r :=
    fun _ ho _ hr => outBlock_ne_inBlock ho hr
  have hL_le : L ≤ N * N := by dsimp only [L, N]; rw [← sq]; exact nodeCnt_le_sq hq le_rfl
  have hL_sz : L.size ≤ (N * N).size := nat_size_mono hL_le
  have hLT_bl : (valOfFinVec valOfDyadicMat leafTgts).bitLen ≤ B_tgts := by
    have hsub0 : Round.bB q (Depth.kk q + 1 - (Depth.kk q + 1)) = Depth.bexp q := by
      rw [Nat.sub_self, bB_zero]
    have hdim0 : 2 ^ Depth.bexp q = 2 ^ Round.bB q (Depth.kk q + 1 - (Depth.kk q + 1)) :=
      congrArg (2 ^ ·) hsub0.symm
    let tgts0 : Fin L → DyadicMat (2 ^ Round.bB q (Depth.kk q + 1 - (Depth.kk q + 1))) := fun k =>
      Matrix.reindex (finCongr hdim0) (finCongr hdim0) (leafTgts k)
    have h1 := bt_tgts_bl hq bA (Depth.kk q + 1) le_rfl L le_rfl tgts0 (fun k => by
      have hg : ∀ {a c : ℕ} (hac : a = c) (Y : DyadicMat a),
          DyadicMat.maxBitLen (Matrix.reindex (finCongr hac) (finCongr hac) Y) = Y.maxBitLen := by
        intro a c hac; subst hac; intros; rfl
      rw [hg]; exact hBl k)
    have hp : partialRow (fun k => valOfDyadicMat (tgts0 k)) L le_rfl =
        valOfFinVec valOfDyadicMat tgts0 := partialRow_valOfFinVec valOfDyadicMat tgts0
    rw [hp] at h1
    have heq : valOfFinVec valOfDyadicMat tgts0 = valOfFinVec valOfDyadicMat leafTgts := by
      unfold valOfFinVec; apply congrArg Val.arr; apply List.ext_getElem
      · simp only [List.length_map, List.length_ofFn]; rfl
      · intro idx hi1 hi2
        simp only [List.length_map, List.length_ofFn] at hi1 hi2
        rw [List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
        exact valOfDyadicMat_finCongr _ _
    rwa [heq] at h1
  have hMat_mb : ∀ (k : Fin L) (ω : Sec5.LQ (Round.shp q) → Bool), (matOf k ω).maxBitLen ≤ m + 2 := by
    intro k ω
    have htot := leaf_tot_le_two_pow_gridExp hq (matToIx hq (Nat.zero_le _) (T' k).toMat) (hTau k) ω
    have hnorm : ‖(matOf k ω).toMat‖ ≤ (1 : ℕ) := by
      simpa [matOf, T', b, m] using leafMatOfInts_norm_le_one hq (leafTgts k) ω htot
    have hbl := dyadicMat_maxBitLen_le_of_norm (matOf k ω) m 1 (leafMatOfInts_e b m _) hnorm
    rwa [nat_size_one] at hbl
  let Fix : (ℕ → Val) → Prop := fun e =>
    e bReg = valOfNat b ∧ e mReg = valOfNat m ∧
    e leafTgtsReg = valOfFinVec valOfDyadicMat leafTgts ∧ e rLim = valOfNat L
  have hFix_set : ∀ e r, InBlock r base 23 → r ≠ rLim → ∀ v, Fix e → Fix (envSet e r v) := by
    intro e r hr hneL v ⟨h1, h2, h3, h4⟩
    exact ⟨by rw [envSet_ne _ (hne bReg hb_out r hr), h1],
      by rw [envSet_ne _ (hne mReg hm_out r hr), h2],
      by rw [envSet_ne _ (hne leafTgtsReg hlt_out r hr), h3],
      by rw [envSet_ne _ hneL.symm, h4]⟩
  let Inv : ℕ → (ℕ → Val) → Prop := fun k e =>
    Fix e ∧ ∃ (hk : k ≤ L) (ωs : Fin L → (Sec5.LQ (Round.shp q) → Bool)),
      e rDescs = partialRow (fun j => valOfBits (bitsOf j (ωs j))) k hk ∧
      e rMats = partialRow (fun j => valOfDyadicMat (matOf j (ωs j))) k hk
  let body : RandomProg :=
    .seq (.assign rT (.get (.var leafTgtsReg) (.var rK)))
      (.seq (progRoundLeaf bReg mReg rT rBits rMat sub)
        (.seq (.assign rDescs (.push (.var rDescs) (.var rBits)))
          (.assign rMats (.push (.var rMats) (.var rMat)))))
  have hBody_mods : ∀ r ∈ body.mods, InBlock r base 23 ∧ r ≠ rLim ∧ r ≠ rK := by
    intro r hr
    dsimp only [body] at hr
    simp only [mods_seq, mods_assign, Finset.mem_union, Finset.mem_singleton] at hr
    rcases hr with rfl | hRL | rfl | rfl
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · rcases progRoundLeaf_mods _ _ _ _ _ _ r hRL with rfl | rfl | ⟨ha, hb⟩ <;>
        exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have hStep : ∀ k, k < L →
      LVSpec body (fun e => Inv k e ∧ e rK = valOfNat k ∧ e rLim = valOfNat L)
        (fun _ e' => Inv (k + 1) e') (fun _ => (B_step : ENNReal)) := by
    intro k hk
    have hCast : (1 : ENNReal) + ((2 * B_tgts + 2 * (N * N) + 6 : ℕ) : ENNReal) +
        ((1 : ENNReal) + (costRoundLeaf b m (bTop q bA) : ENNReal) +
          ((1 : ENNReal) + ((4 * B_descs : ℕ) : ENNReal) + ((4 * B_mats : ℕ) : ENNReal))) =
        (B_step : ENNReal) := by
      dsimp only [B_step]; push_cast; ring
    rw [← hCast]
    refine lvSpec_step_assign (B₁ := 2 * B_tgts + 2 * (N * N) + 6)
      (Mid := fun e => Inv k e ∧ e rT = valOfDyadicMat (leafTgts ⟨k, hk⟩)) ?_ ?_
    · intro e ⟨⟨hF, _, ωs, hD, hM⟩, hKe, _⟩
      obtain ⟨hv, hc⟩ := evalExpr_get_valOfFinVec valOfDyadicMat leafTgts e
        (.var leafTgtsReg) (.var rK) hk hF.2.2.1 hKe
      have hks : k.size ≤ N * N := le_trans (nat_size_le_self k) (le_trans (le_of_lt hk) hL_le)
      refine ⟨⟨⟨hFix_set e rT ⟨by omega, by omega⟩ (by omega) _ hF, le_of_lt hk, ωs,
        by rw [envSet_ne _ (by omega), hD], by rw [envSet_ne _ (by omega), hM]⟩,
        by rw [envSet_self, hv]⟩, ?_⟩
      rw [hc]
      have hev1 : (evalExpr e (.var leafTgtsReg)).2 = (valOfFinVec valOfDyadicMat leafTgts).bitLen := by
        simp only [evalExpr, hF.2.2.1]
      have hev2 : (evalExpr e (.var rK)).2 = k.size + 2 := by
        simp only [evalExpr, hKe, bitLen_valOfNat]
      rw [hev1, hev2, bitLen_valOfNat]; omega
    · have hRL := (progRoundLeaf_spec_and_haltE hq bReg mReg rT rBits rMat sub (leafTgts ⟨k, hk⟩)
        (hTau ⟨k, hk⟩)
        (outBlock_sub hb_out (by omega)) (outBlock_sub hm_out (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (hne bReg hb_out rBits ⟨by omega, by omega⟩).symm
        (hne mReg hm_out rBits ⟨by omega, by omega⟩).symm (by omega) (by omega)
        (hne bReg hb_out rMat ⟨by omega, by omega⟩).symm
        (hne mReg hm_out rMat ⟨by omega, by omega⟩).symm (by omega)).1
      have hRL' := lvSpec_weaken (lvSpec_weaken_const hRL
        (Nat.cast_le.mpr (costRoundLeaf_mono_bt (hBl ⟨k, hk⟩))))
        (fun e (h : Inv k e ∧ e rT = valOfDyadicMat (leafTgts ⟨k, hk⟩)) => ⟨h.1.1.1, h.1.1.2.1, h.2⟩)
        (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
      refine lvSpec_step hRL'
        (Mid := fun e => Fix e ∧ ∃ (ωs : Fin L → (Sec5.LQ (Round.shp q) → Bool))
            (ω : Sec5.LQ (Round.shp q) → Bool),
          e rDescs = partialRow (fun j => valOfBits (bitsOf j (ωs j))) k (le_of_lt hk) ∧
          e rMats = partialRow (fun j => valOfDyadicMat (matOf j (ωs j))) k (le_of_lt hk) ∧
          e rBits = valOfBits (bitsOf ⟨k, hk⟩ ω) ∧
          e rMat = valOfDyadicMat (matOf ⟨k, hk⟩ ω)) ?_ ?_
      · intro e e₁ ⟨⟨hF, _, ωs, hD, hM⟩, _⟩ ⟨ω, hB1, hM1⟩ hfr
        have hnot : ∀ r, r ≠ rBits → r ≠ rMat → OutBlock r sub 16 →
            r ∉ (progRoundLeaf bReg mReg rT rBits rMat sub).mods := by
          intro r h1 h2 h3 hm
          rcases progRoundLeaf_mods _ _ _ _ _ _ r hm with rfl | rfl | hs
          · exact h1 rfl
          · exact h2 rfl
          · exact outBlock_ne_inBlock h3 hs rfl
        refine ⟨⟨by rw [hfr bReg (hnot bReg (hne _ hb_out _ ⟨by omega, by omega⟩) (hne _ hb_out _ ⟨by omega, by omega⟩) (outBlock_sub hb_out (by omega))), hF.1],
          by rw [hfr mReg (hnot mReg (hne _ hm_out _ ⟨by omega, by omega⟩) (hne _ hm_out _ ⟨by omega, by omega⟩) (outBlock_sub hm_out (by omega))), hF.2.1],
          by rw [hfr leafTgtsReg (hnot leafTgtsReg (hne _ hlt_out _ ⟨by omega, by omega⟩) (hne _ hlt_out _ ⟨by omega, by omega⟩) (outBlock_sub hlt_out (by omega))), hF.2.2.1],
          by rw [hfr rLim (hnot rLim (by omega) (by omega) (Or.inl (by omega))), hF.2.2.2]⟩,
          ωs, ω,
          by rw [hfr rDescs (hnot rDescs (by omega) (by omega) (Or.inl (by omega))), hD],
          by rw [hfr rMats (hnot rMats (by omega) (by omega) (Or.inl (by omega))), hM], hB1, hM1⟩
      · refine lvSpec_step_assign (B₁ := 4 * B_descs)
          (Mid := fun e => Fix e ∧ ∃ (ωs' : Fin L → (Sec5.LQ (Round.shp q) → Bool)),
            e rDescs = partialRow (fun j => valOfBits (bitsOf j (ωs' j))) (k + 1) hk ∧
            e rMats = partialRow (fun j => valOfDyadicMat (matOf j (ωs' j))) k (le_of_lt hk) ∧
            e rMat = valOfDyadicMat (matOf ⟨k, hk⟩ (ωs' ⟨k, hk⟩))) ?_ ?_
        · intro e ⟨hF, ωs, ω, hD, hM, hB1, hM1⟩
          let ωs' : Fin L → (Sec5.LQ (Round.shp q) → Bool) := fun j => if j.val = k then ω else ωs j
          have hD_eq : partialRow (fun j => valOfBits (bitsOf j (ωs j))) k (le_of_lt hk) =
              partialRow (fun j => valOfBits (bitsOf j (ωs' j))) k (le_of_lt hk) :=
            partialRow_congr _ _ k (le_of_lt hk) (fun j hj => by
              dsimp only [ωs']; rw [if_neg (by omega)])
          have hM_eq : partialRow (fun j => valOfDyadicMat (matOf j (ωs j))) k (le_of_lt hk) =
              partialRow (fun j => valOfDyadicMat (matOf j (ωs' j))) k (le_of_lt hk) :=
            partialRow_congr _ _ k (le_of_lt hk) (fun j hj => by
              dsimp only [ωs']; rw [if_neg (by omega)])
          have hωk : ωs' ⟨k, hk⟩ = ω := by simp [ωs']
          rw [hD_eq] at hD; rw [hM_eq] at hM; rw [← hωk] at hB1 hM1
          obtain ⟨hv, hc⟩ := evalExpr_push_partialRow (fun j => valOfBits (bitsOf j (ωs' j))) hk
            e (.var rDescs) (.var rBits) hD hB1
          have hbl1 : (partialRow (fun j => valOfBits (bitsOf j (ωs' j))) k (le_of_lt hk)).bitLen ≤ B_descs :=
            rl_descs_bl hq k (le_of_lt hk) (fun j => bitsOf j (ωs' j))
          have hbl2 : (valOfBits (bitsOf ⟨k, hk⟩ (ωs' ⟨k, hk⟩))).bitLen ≤ B_descs := by
            have h1 := bitLen_valOfBits_le (bitsOf ⟨k, hk⟩ (ωs' ⟨k, hk⟩))
            have hKL : 1 + 4 * Round.KL q = 1 + 84 * b ^ 2 := by
              change 1 + 4 * (21 * b ^ 2) = _; ring
            have hb_le : b ≤ N := Nat.pow_le_pow_right (by norm_num) (by have := Depth.bexp_lt hq; omega)
            have hb2 : b ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            have hN1 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
            dsimp only [B_descs]; nlinarith only [h1, hKL, hb2, hN1]
          refine ⟨⟨hFix_set e rDescs ⟨by omega, by omega⟩ (by omega) _ hF, ωs',
            by rw [envSet_self, hv], by rw [envSet_ne _ (by omega), hM],
            by rw [envSet_ne _ (by omega), hM1]⟩, ?_⟩
          rw [hc]
          have hev1 : (evalExpr e (.var rDescs)).2 =
              (partialRow (fun j => valOfBits (bitsOf j (ωs' j))) k (le_of_lt hk)).bitLen := by
            simp only [evalExpr, hD]
          have hev2 : (evalExpr e (.var rBits)).2 = (valOfBits (bitsOf ⟨k, hk⟩ (ωs' ⟨k, hk⟩))).bitLen := by
            simp only [evalExpr, hB1]
          rw [hev1, hev2]; omega
        · refine lvSpec_weaken (lvSpec_of_det (detSpec_last_assign (B := 4 * B_mats) ?_))
            (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
          intro e ⟨hF, ωs', hD, hM, hM1⟩
          obtain ⟨hv, hc⟩ := evalExpr_push_partialRow (fun j => valOfDyadicMat (matOf j (ωs' j))) hk
            e (.var rMats) (.var rMat) hM hM1
          have hbl1 : (partialRow (fun j => valOfDyadicMat (matOf j (ωs' j))) k (le_of_lt hk)).bitLen ≤ B_mats :=
            rl_mats_bl hq k (le_of_lt hk) (fun j => matOf j (ωs' j)) (fun j => hMat_mb j (ωs' j))
          have hbl2 : (valOfDyadicMat (matOf ⟨k, hk⟩ (ωs' ⟨k, hk⟩))).bitLen ≤ B_mats := by
            have h1 := bitLen_valOfDyadicMat_le_poly (matOf ⟨k, hk⟩ (ωs' ⟨k, hk⟩)) (hMat_mb ⟨k, hk⟩ _)
            have hb_le : b ≤ N := Nat.pow_le_pow_right (by norm_num) (by have := Depth.bexp_lt hq; omega)
            have hb2 : (b + 1) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            have h2 := Nat.mul_le_mul_right (m + 2 + 10) hb2
            dsimp only [B_mats, b, m] at h1 h2 ⊢; nlinarith only [h1, h2]
          refine ⟨⟨hFix_set e rMats ⟨by omega, by omega⟩ (by omega) _ hF, hk, ωs',
            by rw [envSet_ne _ (by omega), hD], by rw [envSet_self, hv]⟩, ?_⟩
          rw [hc]
          have hev1 : (evalExpr e (.var rMats)).2 =
              (partialRow (fun j => valOfDyadicMat (matOf j (ωs' j))) k (le_of_lt hk)).bitLen := by
            simp only [evalExpr, hM]
          have hev2 : (evalExpr e (.var rMat)).2 = (valOfDyadicMat (matOf ⟨k, hk⟩ (ωs' ⟨k, hk⟩))).bitLen := by
            simp only [evalExpr, hM1]
          rw [hev1, hev2]; omega
  have hInv_k : ∀ k e v, Inv k e → Inv k (envSet e rK v) := by
    intro k e v ⟨hF, hk, ωs, hD, hM⟩
    exact ⟨hFix_set e rK ⟨by omega, by omega⟩ (by omega) v hF, hk, ωs,
      by rw [envSet_ne _ (by omega), hD], by rw [envSet_ne _ (by omega), hM]⟩
  have hFor := lvSpec_forR_const rK rLim L body Inv (B_step : ENNReal) (by omega)
    (fun hm => (hBody_mods rK hm).2.2 rfl)
    (fun hm => (hBody_mods rLim hm).2.1 rfl)
    hInv_k hStep
  have hFor_cost : ((1 + 2 + (5 * L.size + 17) : ℕ) : ENNReal) +
      (L : ENNReal) * ((B_step : ENNReal) + ((5 * L.size + 17 + 1 + (2 * L.size + 10) : ℕ) : ENNReal)) ≤
      (((1 + 2 + (5 * (N * N).size + 17)) +
        (N * N) * (B_step + (5 * (N * N).size + 17 + 1 + (2 * (N * N).size + 10))) : ℕ) : ENNReal) := by
    have hnat : (1 + 2 + (5 * L.size + 17)) + L * (B_step + (5 * L.size + 17 + 1 + (2 * L.size + 10))) ≤
        (1 + 2 + (5 * (N * N).size + 17)) +
          (N * N) * (B_step + (5 * (N * N).size + 17 + 1 + (2 * (N * N).size + 10))) := by
      have h1 := Nat.mul_le_mul hL_le (show B_step + (5 * L.size + 17 + 1 + (2 * L.size + 10)) ≤
          B_step + (5 * (N * N).size + 17 + 1 + (2 * (N * N).size + 10)) by omega)
      omega
    exact le_trans (by push_cast; exact le_rfl) (Nat.cast_le.mpr hnat)
  have hFor' := lvSpec_weaken_const hFor hFor_cost
  have hCastAll : (1 : ENNReal) + ((2 * B_tgts : ℕ) : ENNReal) +
      ((1 : ENNReal) + (1 : ℕ) + ((1 : ENNReal) + (1 : ℕ) +
        ((1 : ENNReal) + (((1 + 2 + (5 * (N * N).size + 17)) +
          (N * N) * (B_step + (5 * (N * N).size + 17 + 1 + (2 * (N * N).size + 10))) : ℕ) : ENNReal) +
          ((1 : ENNReal) + (B_descs : ENNReal) + (B_mats : ENNReal))))) =
      (costRoundAllLeaves q bA : ENNReal) := by
    dsimp only [costRoundAllLeaves, B_tgts, B_descs, B_mats, B_step, N, b, m]; push_cast; ring
  rw [← hCastAll]
  refine lvSpec_step_assign (B₁ := 2 * B_tgts) (Mid := Fix) ?_ ?_
  · intro e ⟨h1, h2, h3⟩
    obtain ⟨hv, hc⟩ := evalExpr_len_valOfFinVec valOfDyadicMat leafTgts e (.var leafTgtsReg) h3
    refine ⟨⟨by rw [envSet_ne _ (hne bReg hb_out rLim ⟨by omega, by omega⟩), h1],
      by rw [envSet_ne _ (hne mReg hm_out rLim ⟨by omega, by omega⟩), h2],
      by rw [envSet_ne _ (hne leafTgtsReg hlt_out rLim ⟨by omega, by omega⟩), h3],
      by rw [envSet_self, hv]⟩, ?_⟩
    rw [hc]
    have hev : (evalExpr e (.var leafTgtsReg)).2 = (valOfFinVec valOfDyadicMat leafTgts).bitLen := by
      simp only [evalExpr, h3]
    rw [hev]; omega
  · refine lvSpec_step_assign (B₁ := 1) (Mid := fun e => Fix e ∧ e rDescs = .arr []) ?_ ?_
    · intro e hF
      exact ⟨⟨hFix_set e rDescs ⟨by omega, by omega⟩ (by omega) _ hF, by rw [envSet_self]; rfl⟩,
        by simp [evalExpr]⟩
    · refine lvSpec_step_assign (B₁ := 1) (Mid := fun e => Inv 0 e ∧ e rLim = valOfNat L) ?_ ?_
      · intro e ⟨hF, hD⟩
        let ω0 : Fin L → (Sec5.LQ (Round.shp q) → Bool) := fun _ _ => false
        exact ⟨⟨⟨hFix_set e rMats ⟨by omega, by omega⟩ (by omega) _ hF, Nat.zero_le _, ω0,
          by rw [envSet_ne _ (by omega), hD]; exact (partialRow_zero _).symm,
          by rw [envSet_self]; exact (partialRow_zero _).symm⟩,
          by rw [envSet_ne _ (by omega)]; exact hF.2.2.2⟩, by simp [evalExpr]⟩
      · refine lvSpec_step hFor'
          (Mid := fun e => ∃ ωs : Fin L → (Sec5.LQ (Round.shp q) → Bool),
            e rDescs = valOfFinVec valOfBits (fun k => bitsOf k (ωs k)) ∧
            e rMats = valOfFinVec valOfDyadicMat (fun k => matOf k (ωs k))) ?_ ?_
        · intro _ e₁ _ ⟨⟨_, _, ωs, hD, hM⟩, _, _⟩ _
          exact ⟨ωs, by rw [hD]; exact partialRow_valOfFinVec valOfBits (fun k => bitsOf k (ωs k)),
            by rw [hM]; exact partialRow_valOfFinVec valOfDyadicMat (fun k => matOf k (ωs k))⟩
        · refine lvSpec_step_assign (B₁ := B_descs)
            (Mid := fun e => ∃ ωs : Fin L → (Sec5.LQ (Round.shp q) → Bool),
              e outDescsReg = valOfFinVec valOfBits (fun k => bitsOf k (ωs k)) ∧
              e rMats = valOfFinVec valOfDyadicMat (fun k => matOf k (ωs k))) ?_ ?_
          · intro e ⟨ωs, hD, hM⟩
            have hbl := rl_descs_bl hq L le_rfl (fun k => bitsOf k (ωs k))
            have hpD : partialRow (fun j => valOfBits (bitsOf j (ωs j))) L le_rfl =
                valOfFinVec valOfBits (fun k => bitsOf k (ωs k)) :=
              partialRow_valOfFinVec valOfBits (fun k => bitsOf k (ωs k))
            rw [hpD] at hbl
            have hD' : e (base + 5) = valOfFinVec valOfBits (fun k => bitsOf k (ωs k)) := hD
            refine ⟨⟨ωs, by rw [envSet_self]; simp only [evalExpr, hD'],
              by rw [envSet_ne _ (hne outDescsReg hod_out rMats ⟨by omega, by omega⟩).symm, hM]⟩,
              by simp only [evalExpr, hD']; exact hbl⟩
          · refine lvSpec_weaken (lvSpec_of_det (detSpec_last_assign (B := B_mats) ?_))
              (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
            intro e ⟨ωs, hOD, hM⟩
            have hbl := rl_mats_bl hq L le_rfl (fun k => matOf k (ωs k)) (fun k => hMat_mb k (ωs k))
            have hpM : partialRow (fun j => valOfDyadicMat (matOf j (ωs j))) L le_rfl =
                valOfFinVec valOfDyadicMat (fun k => matOf k (ωs k)) :=
              partialRow_valOfFinVec valOfDyadicMat (fun k => matOf k (ωs k))
            rw [hpM] at hbl
            have hM' : e (base + 6) = valOfFinVec valOfDyadicMat (fun k => matOf k (ωs k)) := hM
            refine ⟨⟨ωs, by rw [envSet_ne _ hod_ne_m, hOD],
              by rw [envSet_self]; simp only [evalExpr, hM']⟩,
              by simp only [evalExpr, hM']; exact hbl⟩

private lemma sum_fin_cons_step {α : Type*} [Fintype α] {L rem k : ℕ}
    (hsum : k + (rem + 1) = L) (pre : Fin k → α)
    (w : Fin L → α → ENNReal) (g : (Fin L → α) → ENNReal) :
    (∑ a : α, w ⟨k, by omega⟩ a *
      ∑ suf : Fin rem → α,
        (∏ j : Fin rem, w ⟨k + 1 + j.val, by omega⟩ (suf j)) *
        g (fun idx => Fin.append (Fin.snoc (α := fun _ => α) pre a) suf
          (Fin.cast (by omega : L = (k + 1) + rem) idx))) =
    ∑ suf : Fin (rem + 1) → α,
      (∏ j : Fin (rem + 1), w ⟨k + j.val, by omega⟩ (suf j)) *
      g (fun idx => Fin.append pre suf (Fin.cast hsum.symm idx)) := by
  let eCons : (α × (Fin rem → α)) ≃ (Fin (rem + 1) → α) :=
    Fin.consEquiv (fun _ : Fin (rem + 1) => α)
  calc (∑ a : α, w ⟨k, by omega⟩ a *
          ∑ suf : Fin rem → α,
            (∏ j : Fin rem, w ⟨k + 1 + j.val, by omega⟩ (suf j)) *
            g (fun idx => Fin.append (Fin.snoc (α := fun _ => α) pre a) suf
              (Fin.cast (by omega : L = (k + 1) + rem) idx)))
      = ∑ p : α × (Fin rem → α),
          w ⟨k, by omega⟩ p.1 *
            ((∏ j : Fin rem, w ⟨k + 1 + j.val, by omega⟩ (p.2 j)) *
              g (fun idx => Fin.append (Fin.snoc (α := fun _ => α) pre p.1) p.2
                (Fin.cast (by omega : L = (k + 1) + rem) idx))) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    _ = ∑ suf : Fin (rem + 1) → α,
          (∏ j : Fin (rem + 1), w ⟨k + j.val, by omega⟩ (suf j)) *
          g (fun idx => Fin.append pre suf (Fin.cast hsum.symm idx)) := by
        refine Fintype.sum_equiv eCons _ _ fun ⟨a, suf⟩ => ?_
        rw [← mul_assoc]
        refine congrArg₂ (· * ·) ?_ (congrArg g (funext fun idx => ?_))
        · rw [Fin.prod_univ_succ]
          refine congrArg₂ (· * ·) ?_ ?_
          · have h0 : (⟨k + 0, by omega⟩ : Fin L) = ⟨k, by omega⟩ := Fin.ext (by simp)
            simp [eCons, h0]
          · refine Finset.prod_congr rfl fun j _ => ?_
            have hj : (⟨k + (j.val + 1), by omega⟩ : Fin L) = ⟨k + 1 + j.val, by omega⟩ :=
              Fin.ext (by simp; omega)
            simp [eCons, hj]
        · by_cases hlt : idx.val < k
          · have hc1 : Fin.cast (by omega : L = (k + 1) + rem) idx =
                Fin.castAdd rem ⟨idx.val, by omega⟩ := Fin.ext rfl
            have hc2 : Fin.cast hsum.symm idx =
                Fin.castAdd (rem + 1) ⟨idx.val, hlt⟩ := Fin.ext rfl
            rw [hc1, hc2, Fin.append_left, Fin.append_left]
            simp [Fin.snoc, hlt]
          · by_cases heq : idx.val = k
            · have hc1 : Fin.cast (by omega : L = (k + 1) + rem) idx =
                  Fin.castAdd rem (Fin.last k) := Fin.ext (by simp [heq])
              have hc2 : Fin.cast hsum.symm idx =
                  Fin.natAdd k (0 : Fin (rem + 1)) := Fin.ext (by simp [heq])
              rw [hc1, hc2, Fin.append_left, Fin.append_right, Fin.snoc_last]
              simp [eCons]
            · have hgt : k < idx.val := by omega
              let j : Fin rem := ⟨idx.val - (k + 1), by omega⟩
              have hc1 : Fin.cast (by omega : L = (k + 1) + rem) idx =
                  Fin.natAdd (k + 1) j := Fin.ext (by simp [j]; omega)
              have hc2 : Fin.cast hsum.symm idx =
                  Fin.natAdd k j.succ := Fin.ext (by simp [j]; omega)
              rw [hc1, hc2, Fin.append_right, Fin.append_right]
              simp [eCons]

/-- Exact product-measure `haltE` theorem for `progRoundAllLeaves`: for any observable `g`
invariant under the 23 scratch registers `[base, base + 23)`, the halting expectation equals the
exact product expectation over `ωs : Fin L → (Sec5.LQ (Round.shp q) → Bool)` under
`Sec5.leafLaw (Round.gS q)`. -/
theorem progRoundAllLeaves_haltE {q : ℕ} (hq : 4095 ≤ q)
    (bReg mReg leafTgtsReg outDescsReg outMatsReg base : ℕ)
    (leafTgts : Fin (nodeCnt q (Depth.kk q + 1)) → DyadicMat (2 ^ Depth.bexp q))
    (hTau : ∀ k : Fin (nodeCnt q (Depth.kk q + 1)),
      let T' : DyadicMat (2 ^ Round.bB q 0) :=
        Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
          (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
      Round.tau (Round.shp q).b (matToIx hq (Nat.zero_le _) T'.toMat) ≤ 2 * Round.lamS q 0)
    (hb_out : OutBlock bReg base 23) (hm_out : OutBlock mReg base 23)
    (hlt_out : OutBlock leafTgtsReg base 23)
    (hod_out : OutBlock outDescsReg base 23) (hom_out : OutBlock outMatsReg base 23)
    (hod_ne_b : outDescsReg ≠ bReg) (hod_ne_m : outDescsReg ≠ mReg)
    (hod_ne_lt : outDescsReg ≠ leafTgtsReg) (hod_ne_om : outDescsReg ≠ outMatsReg)
    (hom_ne_b : outMatsReg ≠ bReg) (hom_ne_m : outMatsReg ≠ mReg)
    (hom_ne_lt : outMatsReg ≠ leafTgtsReg)
    (env : ℕ → Val) (g : (ℕ → Val) → ENNReal)
    (hb_e : env bReg = valOfNat (2 ^ Depth.bexp q))
    (hm_e : env mReg = valOfNat (Round.gridExp q))
    (hlt_e : env leafTgtsReg = valOfFinVec valOfDyadicMat leafTgts)
    (hg_inv : ∀ e r, InBlock r base 23 → ∀ v, g (envSet e r v) = g e) :
    let b := 2 ^ Depth.bexp q
    let m := Round.gridExp q
    let L := nodeCnt q (Depth.kk q + 1)
    let T' : Fin L → DyadicMat (2 ^ Round.bB q 0) := fun k =>
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
    let bitsOf : Fin L → (Sec5.LQ (Round.shp q) → Bool) → Bits (Fin (Round.KL q)) := fun k ω =>
      Micro.encLB 7 (Depth.bexp q) (Round.KL q)
        (Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) (T' k).toMat) ω)
    let matOf : Fin L → (Sec5.LQ (Round.shp q) → Bool) → DyadicMat b := fun k ω =>
      leafMatOfInts b m (fun p =>
        Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) (T' k).toMat) ω
          (Prog.coordOf (Depth.bexp q) p.val))
    haltE ⟨env, [progRoundAllLeaves bReg mReg leafTgtsReg outDescsReg outMatsReg base], 0⟩ (fun e _ => g e) =
      ∑ ωs : Fin L → (Sec5.LQ (Round.shp q) → Bool),
        (∏ k : Fin L,
          ENNReal.ofReal ((Sec5.leafLaw (Round.gS q) (matToIx hq (Nat.zero_le _) (T' k).toMat)).w (ωs k))) *
        g (envSet (envSet env outDescsReg (valOfFinVec valOfBits (fun k => bitsOf k (ωs k))))
            outMatsReg (valOfFinVec valOfDyadicMat (fun k => matOf k (ωs k)))) := by
  intro b m L T' bitsOf matOf
  let rLim := base; let rK := base + 1; let rT := base + 2
  let rBits := base + 3; let rMat := base + 4
  let rDescs := base + 5; let rMats := base + 6; let sub := base + 7
  let α := Sec5.LQ (Round.shp q) → Bool
  let wLeaf : Fin L → α → ENNReal := fun k ω =>
    ENNReal.ofReal ((Sec5.leafLaw (Round.gS q) (matToIx hq (Nat.zero_le _) (T' k).toMat)).w ω)
  have hne : ∀ reg, OutBlock reg base 23 → ∀ r, InBlock r base 23 → reg ≠ r :=
    fun _ ho _ hr => outBlock_ne_inBlock ho hr
  let body : RandomProg :=
    .seq (.assign rT (.get (.var leafTgtsReg) (.var rK)))
      (.seq (progRoundLeaf bReg mReg rT rBits rMat sub)
        (.seq (.assign rDescs (.push (.var rDescs) (.var rBits)))
          (.assign rMats (.push (.var rMats) (.var rMat)))))
  have hrK_notin : rK ∉ body.mods := by
    intro hm
    dsimp only [body] at hm
    simp only [mods_seq, mods_assign, Finset.mem_union, Finset.mem_singleton] at hm
    rcases hm with h | hRL | h | h
    · omega
    · rcases progRoundLeaf_mods _ _ _ _ _ _ rK hRL with h | h | ⟨ha, hb⟩ <;> omega
    · omega
    · omega
  let Fix : (ℕ → Val) → Prop := fun e =>
    e bReg = valOfNat b ∧ e mReg = valOfNat m ∧
    e leafTgtsReg = valOfFinVec valOfDyadicMat leafTgts ∧ e rLim = valOfNat L
  let gPost : (ℕ → Val) → ENNReal := fun e =>
    g (envSet (envSet e outDescsReg (e rDescs)) outMatsReg (e rMats))
  have hgPost_sub : ∀ e r, InBlock r sub 16 → ∀ v, gPost (envSet e r v) = gPost e := by
    intro e r ⟨hr1, hr2⟩ v
    dsimp only [gPost]
    rw [envSet_ne _ (show rDescs ≠ r by omega), envSet_ne _ (show rMats ≠ r by omega)]
    have hcomm : envSet (envSet (envSet e r v) outDescsReg (e rDescs)) outMatsReg (e rMats) =
        envSet (envSet (envSet e outDescsReg (e rDescs)) outMatsReg (e rMats)) r v := by
      funext x
      have hx1 : outDescsReg ≠ r := hne outDescsReg hod_out r ⟨by omega, by omega⟩
      have hx2 : outMatsReg ≠ r := hne outMatsReg hom_out r ⟨by omega, by omega⟩
      simp only [envSet]; split_ifs <;> first | rfl | exact absurd rfl hx1 | exact absurd rfl hx2 | omega
    rw [hcomm, hg_inv _ r ⟨by omega, by omega⟩ v]
  have hclr : ∀ (e₁ e₂ : ℕ → Val), (∀ r, ¬ InBlock r base 23 → e₁ r = e₂ r) → g e₁ = g e₂ := by
    have hrec : ∀ (n : ℕ), n ≤ 23 → ∀ (a c : ℕ → Val),
        (∀ r, ¬ (base ≤ r ∧ r < base + n) → a r = c r) → g a = g c := by
      intro n
      induction n with
      | zero => intro _ a c hac; rw [funext fun r => hac r (by omega)]
      | succ n ihn =>
        intro hn a c hac
        rw [← hg_inv a (base + n) ⟨by omega, by omega⟩ (c (base + n))]
        exact ihn (by omega) _ c fun r hr => by
          by_cases hrn : r = base + n
          · subst hrn; simp
          · rw [envSet_ne _ hrn]; exact hac r (by omega)
    intro e₁ e₂ h; exact hrec 23 le_rfl e₁ e₂ h
  have hwhile : ∀ (rem k : ℕ) (hsum : k + rem = L) (pre : Fin k → α) (e : ℕ → Val),
      Fix e → e rK = valOfNat k →
      e rDescs = .arr (List.ofFn fun j : Fin k => valOfBits (bitsOf ⟨j.val, by omega⟩ (pre j))) →
      e rMats = .arr (List.ofFn fun j : Fin k => valOfDyadicMat (matOf ⟨j.val, by omega⟩ (pre j))) →
      haltE ⟨e, [whileForR rK rLim body], 0⟩ (fun e' _ => gPost e') =
        ∑ suf : Fin rem → α,
          (∏ j : Fin rem, wLeaf ⟨k + j.val, by omega⟩ (suf j)) *
          g (envSet (envSet e outDescsReg
              (valOfFinVec valOfBits (fun idx : Fin L =>
                bitsOf idx (Fin.append pre suf (Fin.cast hsum.symm idx)))))
            outMatsReg
              (valOfFinVec valOfDyadicMat (fun idx : Fin L =>
                matOf idx (Fin.append pre suf (Fin.cast hsum.symm idx))))) := by
    intro rem
    induction rem with
    | zero =>
      intro k hsum pre e hF hKe hDe hMe
      have hkeq : k = L := by omega
      subst hkeq
      rw [haltE_whileForR_done rK rLim L body e hKe hF.2.2.2]
      simp only [Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_zero, one_mul, gPost]
      have hd_eq : ∀ z : Fin 0 → α, e rDescs = valOfFinVec valOfBits (fun idx : Fin L =>
          bitsOf idx (Fin.append pre z (Fin.cast hsum.symm idx))) := fun z => by
        rw [hDe]; unfold valOfFinVec valOfList; rw [List.map_ofFn]
        apply congrArg Val.arr; apply congrArg List.ofFn; funext idx
        dsimp only [Function.comp_apply]
        have hc : Fin.cast hsum.symm idx = Fin.castAdd 0 idx := Fin.ext rfl
        rw [hc, Fin.append_left]
      have hm_eq : ∀ z : Fin 0 → α, e rMats = valOfFinVec valOfDyadicMat (fun idx : Fin L =>
          matOf idx (Fin.append pre z (Fin.cast hsum.symm idx))) := fun z => by
        rw [hMe]; unfold valOfFinVec valOfList; rw [List.map_ofFn]
        apply congrArg Val.arr; apply congrArg List.ofFn; funext idx
        dsimp only [Function.comp_apply]
        have hc : Fin.cast hsum.symm idx = Fin.castAdd 0 idx := Fin.ext rfl
        rw [hc, Fin.append_left]
      rw [hd_eq, hm_eq]
    | succ rem ih =>
      intro k hsum pre e hF hKe hDe hMe
      have hk : k < L := by omega
      rw [haltE_whileForR_step rK rLim k L body e hk hrK_notin hKe hF.2.2.2]
      dsimp only [body]
      rw [haltE_seq_const, haltE_assign]
      obtain ⟨hvT, _⟩ := evalExpr_get_valOfFinVec valOfDyadicMat leafTgts e
        (.var leafTgtsReg) (.var rK) hk hF.2.2.1 hKe
      rw [hvT]
      let e1 := envSet e rT (valOfDyadicMat (leafTgts ⟨k, hk⟩))
      rw [haltE_seq_const]
      have hRL_spec := progRoundLeaf_spec_and_haltE hq bReg mReg rT rBits rMat sub (leafTgts ⟨k, hk⟩)
        (hTau ⟨k, hk⟩)
        (outBlock_sub hb_out (by omega)) (outBlock_sub hm_out (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (hne bReg hb_out rBits ⟨by omega, by omega⟩).symm
        (hne mReg hm_out rBits ⟨by omega, by omega⟩).symm (by omega) (by omega)
        (hne bReg hb_out rMat ⟨by omega, by omega⟩).symm
        (hne mReg hm_out rMat ⟨by omega, by omega⟩).symm (by omega)
      have hList_eq : ∀ {f : Fin L → Val} (ω : α) (suf : Fin rem → α)
          (F : Fin L → α → Val),
          (List.ofFn (fun j : Fin k => F ⟨j.val, by omega⟩ (pre j)) ++
            [F ⟨k, hk⟩ ω] ++
            List.ofFn (fun j : Fin rem => F ⟨k + 1 + j.val, by omega⟩ (suf j))) =
          List.ofFn (fun idx : Fin L =>
            F idx (Fin.append (Fin.snoc (α := fun _ => α) pre ω) suf
              (Fin.cast (by omega : L = (k + 1) + rem) idx))) := by
        intro _ ω suf F
        apply List.ext_getElem
        · simp; omega
        · intro idx hi1 hi2
          simp only [List.length_ofFn] at hi2
          rw [List.getElem_ofFn]
          by_cases hlt : idx < k
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
              List.getElem_ofFn]
            have hc : Fin.cast (by omega : L = (k + 1) + rem) ⟨idx, hi2⟩ =
                Fin.castAdd rem ⟨idx, by omega⟩ := Fin.ext rfl
            rw [hc, Fin.append_left]; simp [Fin.snoc, hlt]
          · by_cases heq : idx = k
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              have hc : Fin.cast (by omega : L = (k + 1) + rem) ⟨idx, hi2⟩ =
                  Fin.castAdd rem (Fin.last k) := Fin.ext (by simp [heq])
              rw [hc, Fin.append_left, Fin.snoc_last]
              have hidx_eq : (⟨idx, hi2⟩ : Fin L) = ⟨k, hk⟩ := Fin.ext heq
              simp [hidx_eq, heq]
            · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
              have hc : Fin.cast (by omega : L = (k + 1) + rem) ⟨idx, hi2⟩ =
                  Fin.natAdd (k + 1) ⟨idx - (k + 1), by omega⟩ := Fin.ext (by simp; omega)
              rw [hc, Fin.append_right]
              have hi_eq : (⟨k + 1 + (idx - (k + 1)), by omega⟩ : Fin L) = ⟨idx, hi2⟩ :=
                Fin.ext (by simp; omega)
              simp only [List.length_append, List.length_ofFn, List.length_singleton]
              rw [hi_eq]
      let G_pure : (ℕ → Val) → ENNReal := fun e2 =>
        ∑ suf : Fin rem → α,
          (∏ j : Fin rem, wLeaf ⟨k + 1 + j.val, by omega⟩ (suf j)) *
          g (envSet (envSet e outDescsReg
              (.arr (List.ofFn (fun j : Fin k => valOfBits (bitsOf ⟨j.val, by omega⟩ (pre j))) ++
                [e2 rBits] ++
                List.ofFn (fun j : Fin rem => valOfBits (bitsOf ⟨k + 1 + j.val, by omega⟩ (suf j))))))
            outMatsReg
              (.arr (List.ofFn (fun j : Fin k => valOfDyadicMat (matOf ⟨j.val, by omega⟩ (pre j))) ++
                [e2 rMat] ++
                List.ofFn (fun j : Fin rem => valOfDyadicMat (matOf ⟨k + 1 + j.val, by omega⟩ (suf j))))))
      have hcongr :
          haltE ⟨e1, [progRoundLeaf bReg mReg rT rBits rMat sub], 0⟩
            (fun e2 _ => haltE ⟨e2, [.seq (.assign rDescs (.push (.var rDescs) (.var rBits)))
                (.assign rMats (.push (.var rMats) (.var rMat)))], 0⟩
              (fun e3 _ => haltE ⟨envSet e3 rK (valOfNat (k + 1)), [whileForR rK rLim body], 0⟩
                (fun e4 _ => gPost e4))) =
          haltE ⟨e1, [progRoundLeaf bReg mReg rT rBits rMat sub], 0⟩ (fun e2 _ => G_pure e2) := by
        refine haltE_congr_reach fun e2 hr2 _ => ?_
        have h1_pre : e1 bReg = valOfNat b ∧ e1 mReg = valOfNat m ∧ e1 rT = valOfDyadicMat (leafTgts ⟨k, hk⟩) :=
          ⟨by dsimp only [e1]; rw [envSet_ne _ (hne bReg hb_out rT ⟨by omega, by omega⟩), hF.1],
           by dsimp only [e1]; rw [envSet_ne _ (hne mReg hm_out rT ⟨by omega, by omega⟩), hF.2.1],
           by dsimp only [e1]; exact envSet_self _ _ _⟩
        obtain ⟨⟨ω, hB2, hM2⟩, hfr2⟩ := (hRL_spec.1 e1 h1_pre).2.1 e2 hr2
        have hnotRL : ∀ r, r ≠ rBits → r ≠ rMat → OutBlock r sub 16 →
            r ∉ (progRoundLeaf bReg mReg rT rBits rMat sub).mods := by
          intro r h1 h2 h3 hm
          rcases progRoundLeaf_mods _ _ _ _ _ _ r hm with rfl | rfl | hs
          · exact h1 rfl
          · exact h2 rfl
          · exact outBlock_ne_inBlock h3 hs rfl
        have hD2 : e2 rDescs = .arr (List.ofFn fun j : Fin k => valOfBits (bitsOf ⟨j.val, by omega⟩ (pre j))) := by
          rw [hfr2 rDescs (hnotRL rDescs (by omega) (by omega) (Or.inl (by omega)))]
          dsimp only [e1]; rw [envSet_ne _ (by omega), hDe]
        have hMa2 : e2 rMats = .arr (List.ofFn fun j : Fin k => valOfDyadicMat (matOf ⟨j.val, by omega⟩ (pre j))) := by
          rw [hfr2 rMats (hnotRL rMats (by omega) (by omega) (Or.inl (by omega)))]
          dsimp only [e1]; rw [envSet_ne _ (by omega), hMe]
        rw [haltE_seq_const, haltE_assign, haltE_assign]
        obtain ⟨hvD, _⟩ := evalExpr_push_arr e2 (.var rDescs) (.var rBits) _ hD2
        have hvD' : (evalExpr e2 (.push (.var rDescs) (.var rBits))).1 =
            .arr (List.ofFn (fun j : Fin k => valOfBits (bitsOf ⟨j.val, by omega⟩ (pre j))) ++ [e2 rBits]) := by
          rw [hvD]; rfl
        rw [hvD']
        let e3 := envSet e2 rDescs (.arr (List.ofFn (fun j : Fin k => valOfBits (bitsOf ⟨j.val, by omega⟩ (pre j))) ++
          [e2 rBits]))
        have hMa3 : e3 rMats = .arr (List.ofFn fun j : Fin k => valOfDyadicMat (matOf ⟨j.val, by omega⟩ (pre j))) := by
          dsimp only [e3]; rw [envSet_ne _ (by omega), hMa2]
        obtain ⟨hvM, _⟩ := evalExpr_push_arr e3 (.var rMats) (.var rMat) _ hMa3
        have hvM' : (evalExpr e3 (.push (.var rMats) (.var rMat))).1 =
            .arr (List.ofFn (fun j : Fin k => valOfDyadicMat (matOf ⟨j.val, by omega⟩ (pre j))) ++ [e3 rMat]) := by
          rw [hvM]; rfl
        change haltE ⟨envSet (envSet e3 rMats (evalExpr e3 (.push (.var rMats) (.var rMat))).1) rK (valOfNat (k + 1)),
            [whileForR rK rLim body], 0⟩ (fun e4 _ => gPost e4) = G_pure e2
        rw [hvM']
        let e4 := envSet (envSet e3 rMats (.arr (List.ofFn (fun j : Fin k => valOfDyadicMat (matOf ⟨j.val, by omega⟩ (pre j))) ++
          [e3 rMat]))) rK (valOfNat (k + 1))
        have hF4 : Fix e4 := by
          have ha : ∀ r, r ≠ rK → r ≠ rMats → r ≠ rDescs → r ≠ rBits → r ≠ rMat → r ≠ rT →
              OutBlock r sub 16 → e4 r = e r := fun r h1 h2 h3 h4 h5 h6 h7 => by
            dsimp only [e4, e3]
            rw [envSet_ne _ h1, envSet_ne _ h2, envSet_ne _ h3, hfr2 r (hnotRL r h4 h5 h7)]
            dsimp only [e1]; rw [envSet_ne _ h6]
          exact ⟨by rw [ha bReg (hne _ hb_out _ ⟨by omega, by omega⟩) (hne _ hb_out _ ⟨by omega, by omega⟩)
                  (hne _ hb_out _ ⟨by omega, by omega⟩) (hne _ hb_out _ ⟨by omega, by omega⟩)
                  (hne _ hb_out _ ⟨by omega, by omega⟩) (hne _ hb_out _ ⟨by omega, by omega⟩)
                  (outBlock_sub hb_out (by omega)), hF.1],
            by rw [ha mReg (hne _ hm_out _ ⟨by omega, by omega⟩) (hne _ hm_out _ ⟨by omega, by omega⟩)
                  (hne _ hm_out _ ⟨by omega, by omega⟩) (hne _ hm_out _ ⟨by omega, by omega⟩)
                  (hne _ hm_out _ ⟨by omega, by omega⟩) (hne _ hm_out _ ⟨by omega, by omega⟩)
                  (outBlock_sub hm_out (by omega)), hF.2.1],
            by rw [ha leafTgtsReg (hne _ hlt_out _ ⟨by omega, by omega⟩) (hne _ hlt_out _ ⟨by omega, by omega⟩)
                  (hne _ hlt_out _ ⟨by omega, by omega⟩) (hne _ hlt_out _ ⟨by omega, by omega⟩)
                  (hne _ hlt_out _ ⟨by omega, by omega⟩) (hne _ hlt_out _ ⟨by omega, by omega⟩)
                  (outBlock_sub hlt_out (by omega)), hF.2.2.1],
            by rw [ha rLim (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (Or.inl (by omega)), hF.2.2.2]⟩
        have hD4 : e4 rDescs = .arr (List.ofFn fun j : Fin (k + 1) =>
            valOfBits (bitsOf ⟨j.val, by omega⟩ (Fin.snoc (α := fun _ => α) pre ω j))) := by
          dsimp only [e4, e3]
          rw [envSet_ne _ (by omega), envSet_ne _ (by omega), envSet_self, hB2]
          apply congrArg Val.arr; apply List.ext_getElem
          · simp
          · intro idx hi1 hi2
            simp only [List.length_ofFn] at hi2
            rw [List.getElem_ofFn]
            by_cases hlt : idx < k
            · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]; simp [Fin.snoc, hlt]
            · have heq : idx = k := by omega
              have hidx : (⟨idx, hi2⟩ : Fin (k + 1)) = Fin.last k := Fin.ext heq
              rw [List.getElem_append_right (by simp; omega), hidx, Fin.snoc_last]
              simp only [Fin.val_last, List.length_ofFn, heq, Nat.sub_self, List.getElem_singleton]; rfl
        have hM4 : e4 rMats = .arr (List.ofFn fun j : Fin (k + 1) =>
            valOfDyadicMat (matOf ⟨j.val, by omega⟩ (Fin.snoc (α := fun _ => α) pre ω j))) := by
          dsimp only [e4, e3]
          rw [envSet_ne _ (by omega), envSet_self, envSet_ne _ (by omega), hM2]
          apply congrArg Val.arr; apply List.ext_getElem
          · simp
          · intro idx hi1 hi2
            simp only [List.length_ofFn] at hi2
            rw [List.getElem_ofFn]
            by_cases hlt : idx < k
            · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]; simp [Fin.snoc, hlt]
            · have heq : idx = k := by omega
              have hidx : (⟨idx, hi2⟩ : Fin (k + 1)) = Fin.last k := Fin.ext heq
              rw [List.getElem_append_right (by simp; omega), hidx, Fin.snoc_last]
              simp only [Fin.val_last, List.length_ofFn, heq, Nat.sub_self, List.getElem_singleton]; rfl
        have hK4 : e4 rK = valOfNat (k + 1) := by dsimp only [e4]; rw [envSet_self]
        change haltE ⟨e4, [whileForR rK rLim body], 0⟩ (fun e5 _ => gPost e5) = G_pure e2
        rw [ih (k + 1) (by omega) (Fin.snoc (α := fun _ => α) pre ω) e4 hF4 hK4 hD4 hM4]
        refine Finset.sum_congr rfl fun suf _ => congrArg (_ * ·) ?_
        have hvd : valOfFinVec valOfBits (fun idx : Fin L =>
              bitsOf idx (Fin.append (Fin.snoc (α := fun _ => α) pre ω) suf
                (Fin.cast (by omega : L = (k + 1) + rem) idx))) =
            .arr (List.ofFn (fun j : Fin k => valOfBits (bitsOf ⟨j.val, by omega⟩ (pre j))) ++
              [e2 rBits] ++
              List.ofFn (fun j : Fin rem => valOfBits (bitsOf ⟨k + 1 + j.val, by omega⟩ (suf j)))) := by
          rw [hB2]; unfold valOfFinVec valOfList; rw [List.map_ofFn]
          exact congrArg Val.arr (hList_eq (f := fun _ => .int 0) ω suf (fun j a => valOfBits (bitsOf j a))).symm
        have hvm : valOfFinVec valOfDyadicMat (fun idx : Fin L =>
              matOf idx (Fin.append (Fin.snoc (α := fun _ => α) pre ω) suf
                (Fin.cast (by omega : L = (k + 1) + rem) idx))) =
            .arr (List.ofFn (fun j : Fin k => valOfDyadicMat (matOf ⟨j.val, by omega⟩ (pre j))) ++
              [e2 rMat] ++
              List.ofFn (fun j : Fin rem => valOfDyadicMat (matOf ⟨k + 1 + j.val, by omega⟩ (suf j)))) := by
          rw [hM2]; unfold valOfFinVec valOfList; rw [List.map_ofFn]
          exact congrArg Val.arr (hList_eq (f := fun _ => .int 0) ω suf (fun j a => valOfDyadicMat (matOf j a))).symm
        rw [hvd, hvm]
        refine hclr _ _ fun r hr => ?_
        by_cases hrom : r = outMatsReg
        · subst hrom; simp
        · by_cases hrod : r = outDescsReg
          · subst hrod; simp [hod_ne_om]
          · rw [envSet_ne _ hrom, envSet_ne _ hrom, envSet_ne _ hrod, envSet_ne _ hrod]
            dsimp only [e4, e3]
            have hnot_in : ¬ (base ≤ r ∧ r < base + 23) := hr
            rw [envSet_ne _ (by omega), envSet_ne _ (by omega), envSet_ne _ (by omega),
              hfr2 r (hnotRL r (by omega) (by omega) (by rcases lt_or_ge r base with h | h; exact Or.inl (by omega); exact Or.inr (by omega)))]
            dsimp only [e1]; rw [envSet_ne _ (by omega)]
      rw [hcongr]
      have hG_inv : ∀ e' r, InBlock r sub 16 → ∀ v, G_pure (envSet e' r v) = G_pure e' := by
        intro e' r ⟨hr1, hr2⟩ v
        dsimp only [G_pure]
        rw [envSet_ne _ (by omega : rBits ≠ r), envSet_ne _ (by omega : rMat ≠ r)]
      rw [hRL_spec.2 e1 G_pure
        (by dsimp only [e1]; rw [envSet_ne _ (hne bReg hb_out rT ⟨by omega, by omega⟩), hF.1])
        (by dsimp only [e1]; rw [envSet_ne _ (hne mReg hm_out rT ⟨by omega, by omega⟩), hF.2.1])
        (by dsimp only [e1]; exact envSet_self _ _ _) hG_inv]
      have hlhs_eq : (∑ ω : α, wLeaf ⟨k, hk⟩ ω *
          G_pure (envSet (envSet e1 rBits (valOfBits (bitsOf ⟨k, hk⟩ ω)))
            rMat (valOfDyadicMat (matOf ⟨k, hk⟩ ω)))) =
          ∑ ω : α, wLeaf ⟨k, hk⟩ ω *
            ∑ suf : Fin rem → α,
              (∏ j : Fin rem, wLeaf ⟨k + 1 + j.val, by omega⟩ (suf j)) *
              g (envSet (envSet e outDescsReg
                  (valOfFinVec valOfBits (fun idx : Fin L =>
                    bitsOf idx (Fin.append (Fin.snoc (α := fun _ => α) pre ω) suf
                      (Fin.cast (by omega : L = (k + 1) + rem) idx)))))
                outMatsReg
                  (valOfFinVec valOfDyadicMat (fun idx : Fin L =>
                    matOf idx (Fin.append (Fin.snoc (α := fun _ => α) pre ω) suf
                      (Fin.cast (by omega : L = (k + 1) + rem) idx))))) := by
        refine Finset.sum_congr rfl fun ω _ => congrArg (_ * ·) (Finset.sum_congr rfl fun suf _ => congrArg (_ * ·) ?_)
        rw [envSet_ne _ (by omega : rBits ≠ rMat), envSet_self, envSet_self]
        have hvd : .arr (List.ofFn (fun j : Fin k => valOfBits (bitsOf ⟨j.val, by omega⟩ (pre j))) ++
              [valOfBits (bitsOf ⟨k, hk⟩ ω)] ++
              List.ofFn (fun j : Fin rem => valOfBits (bitsOf ⟨k + 1 + j.val, by omega⟩ (suf j)))) =
            valOfFinVec valOfBits (fun idx : Fin L =>
              bitsOf idx (Fin.append (Fin.snoc (α := fun _ => α) pre ω) suf
                (Fin.cast (by omega : L = (k + 1) + rem) idx))) := by
          unfold valOfFinVec valOfList; rw [List.map_ofFn]
          exact congrArg Val.arr (hList_eq (f := fun _ => .int 0) ω suf (fun j a => valOfBits (bitsOf j a)))
        have hvm : .arr (List.ofFn (fun j : Fin k => valOfDyadicMat (matOf ⟨j.val, by omega⟩ (pre j))) ++
              [valOfDyadicMat (matOf ⟨k, hk⟩ ω)] ++
              List.ofFn (fun j : Fin rem => valOfDyadicMat (matOf ⟨k + 1 + j.val, by omega⟩ (suf j)))) =
            valOfFinVec valOfDyadicMat (fun idx : Fin L =>
              matOf idx (Fin.append (Fin.snoc (α := fun _ => α) pre ω) suf
                (Fin.cast (by omega : L = (k + 1) + rem) idx))) := by
          unfold valOfFinVec valOfList; rw [List.map_ofFn]
          exact congrArg Val.arr (hList_eq (f := fun _ => .int 0) ω suf (fun j a => valOfDyadicMat (matOf j a)))
        rw [hvd, hvm]
      rw [hlhs_eq]
      exact sum_fin_cons_step hsum pre wLeaf (fun ωs =>
        g (envSet (envSet e outDescsReg (valOfFinVec valOfBits (fun idx => bitsOf idx (ωs idx))))
          outMatsReg (valOfFinVec valOfDyadicMat (fun idx => matOf idx (ωs idx)))))
  -- Unroll the initialization and trailing output copies of `progRoundAllLeaves`
  unfold progRoundAllLeaves progForLV
  rw [haltE_seq_const, haltE_assign, haltE_seq_const, haltE_assign,
      haltE_seq_const, haltE_assign, haltE_seq_const, haltE_seq_const, haltE_assign]
  obtain ⟨hvLim, _⟩ := evalExpr_len_valOfFinVec valOfDyadicMat leafTgts env (.var leafTgtsReg) hlt_e
  rw [hvLim]
  simp only [evalExpr]
  let e0 := envSet (envSet (envSet (envSet env rLim (valOfNat L)) rDescs (.arr [])) rMats (.arr [])) rK (valOfNat 0)
  have hF0 : Fix e0 := ⟨
    by dsimp only [e0]; rw [envSet_ne _ (hne _ hb_out _ ⟨by omega, by omega⟩),
        envSet_ne _ (hne _ hb_out _ ⟨by omega, by omega⟩),
        envSet_ne _ (hne _ hb_out _ ⟨by omega, by omega⟩),
        envSet_ne _ (hne _ hb_out _ ⟨by omega, by omega⟩), hb_e],
    by dsimp only [e0]; rw [envSet_ne _ (hne _ hm_out _ ⟨by omega, by omega⟩),
        envSet_ne _ (hne _ hm_out _ ⟨by omega, by omega⟩),
        envSet_ne _ (hne _ hm_out _ ⟨by omega, by omega⟩),
        envSet_ne _ (hne _ hm_out _ ⟨by omega, by omega⟩), hm_e],
    by dsimp only [e0]; rw [envSet_ne _ (hne _ hlt_out _ ⟨by omega, by omega⟩),
        envSet_ne _ (hne _ hlt_out _ ⟨by omega, by omega⟩),
        envSet_ne _ (hne _ hlt_out _ ⟨by omega, by omega⟩),
        envSet_ne _ (hne _ hlt_out _ ⟨by omega, by omega⟩), hlt_e],
    by dsimp only [e0]; rw [envSet_ne _ (by omega), envSet_ne _ (by omega),
        envSet_ne _ (by omega), envSet_self]⟩
  have htail : ∀ e',
      haltE ⟨e', [.seq (.assign outDescsReg (.var rDescs)) (.assign outMatsReg (.var rMats))], 0⟩
        (fun e'' _ => g e'') = gPost e' := by
    intro e'
    rw [haltE_seq_const, haltE_assign, haltE_assign]
    simp only [evalExpr, gPost, envSet_ne _ (hne outDescsReg hod_out rMats ⟨by omega, by omega⟩).symm]
  have hpush : haltE ⟨e0, [whileForR rK rLim body], 0⟩
        (fun e' _ => haltE ⟨e', [.seq (.assign outDescsReg (.var rDescs)) (.assign outMatsReg (.var rMats))], 0⟩
          (fun e'' _ => g e'')) =
      haltE ⟨e0, [whileForR rK rLim body], 0⟩ (fun e' _ => gPost e') :=
    haltE_congr_reach fun e' _ _ => htail e'
  change haltE ⟨e0, [whileForR rK rLim body], 0⟩
      (fun e' _ => haltE ⟨e', [.seq (.assign outDescsReg (.var rDescs)) (.assign outMatsReg (.var rMats))], 0⟩
        (fun e'' _ => g e'')) = _
  rw [hpush, hwhile L 0 (Nat.zero_add L) (fun z => z.elim0) e0 hF0 (by simp [e0])
    (by dsimp only [e0]; rw [envSet_ne _ (by omega), envSet_ne _ (by omega), envSet_self]; rfl)
    (by dsimp only [e0]; rw [envSet_ne _ (by omega), envSet_self]; rfl)]
  refine Finset.sum_congr rfl fun ωs _ => congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun k _ => ?_
    have hk0 : (⟨0 + k.val, by omega⟩ : Fin L) = k := Fin.ext (by simp)
    rw [hk0]
  · have harg : ∀ idx : Fin L, Fin.append (fun z : Fin 0 => z.elim0) ωs (Fin.cast (Nat.zero_add L).symm idx) = ωs idx := by
      intro idx
      have hc : Fin.cast (Nat.zero_add L).symm idx = Fin.natAdd 0 idx := Fin.ext (by simp)
      rw [hc, Fin.append_right]
    simp only [harg]
    refine hclr _ _ fun r hr => ?_
    by_cases hrom : r = outMatsReg
    · subst hrom; simp
    · by_cases hrod : r = outDescsReg
      · subst hrod; simp [hod_ne_om]
      · rw [envSet_ne _ hrom, envSet_ne _ hrom, envSet_ne _ hrod, envSet_ne _ hrod]
        dsimp only [e0]
        have hnot_in : ¬ (base ≤ r ∧ r < base + 23) := hr
        rw [envSet_ne _ (by omega), envSet_ne _ (by omega), envSet_ne _ (by omega),
          envSet_ne _ (by omega)]

attribute [irreducible] progRoundAllLeaves

/-- Deterministic packer for an internal node description `valOfFDesc (h + 1) x`:
builds the `R × R` grid from slice `[off, off + R * R)` of `dArrReg` and packs
`valOfTriple s1 s2 grid` into `dst`. Uses 7 scratch registers `[base, base + 7)`. -/
def progPackNodeDesc (dArrReg offReg rReg s1Reg s2Reg dst base : ℕ) : DetProg :=
  let rGrid := base
  let rI := base + 1
  let rRow := base + 2
  let rJ := base + 3
  let rIdx := base + 4
  let rElem := base + 5
  let rBase := base + 6
  let innerBody : DetProg :=
    .assign rIdx (.add (.var rBase) (.var rJ)) ;;
    .assign rElem (.get (.var dArrReg) (.var rIdx)) ;;
    .assign rRow (.push (.var rRow) (.var rElem))
  let outerBody : DetProg :=
    .assign rRow .emptyArr ;;
    .assign rBase (.add (.var offReg) (.mul (.var rI) (.var rReg))) ;;
    progFor rJ rReg innerBody ;;
    .assign rGrid (.push (.var rGrid) (.var rRow))
  .assign rGrid .emptyArr ;;
  progFor rI rReg outerBody ;;
  .assign dst (.push (.push (.push .emptyArr (.var s1Reg)) (.var s2Reg)) (.var rGrid))

lemma progPackNodeDesc_mods (dArrReg offReg rReg s1Reg s2Reg dst base : ℕ) :
    ∀ r ∈ (progPackNodeDesc dArrReg offReg rReg s1Reg s2Reg dst base).mods,
      r = dst ∨ InBlock r base 7 := by
  intro r hr
  unfold progPackNodeDesc at hr
  simp only [progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | hOut | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases hOut with rfl | hOB
    · exact Or.inr ⟨by omega, by omega⟩
    · rcases hOB with rfl | rfl | hIn | rfl
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · rcases hIn with rfl | hIB
        · exact Or.inr ⟨by omega, by omega⟩
        · rcases hIB with rfl | rfl | rfl <;> exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Polynomial bit-cost upper bound for `progPackNodeDesc`. -/
def costPackNodeDesc (M_arr R bArr bElem bS : ℕ) : ℕ :=
  let B_row := 1 + R * (1 + bElem)
  let B_grid := 1 + R * (1 + B_row)
  let B_in := 1 + (4 * (M_arr.size + 4) + 10) +
    (1 + (2 * bArr + 2 * (M_arr.size + 4) + 6) + (2 * B_row + 2 * bElem + 4))
  let B_out := 1 + 1 + (1 + (4 * (M_arr.size + 4) ^ 2 + 20) +
    (1 + (1 + 2 + (R * (5 * R.size + 17 + (1 + B_in + (2 * R.size + 10))) + (5 * R.size + 17))) +
      (2 * B_grid + 2 * B_row + 4)))
  1 + 1 + (1 + (1 + 2 + (R * (5 * R.size + 17 + (1 + B_out + (2 * R.size + 10))) + (5 * R.size + 17))) +
    (8 * bS + 4 * B_grid + 40))

theorem progPackNodeDesc_spec (dArrReg offReg rReg s1Reg s2Reg dst base M_arr R bArr bElem bS : ℕ)
    (dArr : Fin M_arr → Val) (off : ℕ) (hoff : off + R * R ≤ M_arr)
    (v1 v2 : Val)
    (hArr_bl : (valOfFinVec id dArr).bitLen ≤ bArr)
    (hElem_bl : ∀ k, (dArr k).bitLen ≤ bElem)
    (hv1_bl : v1.bitLen ≤ bS) (hv2_bl : v2.bitLen ≤ bS)
    (hd_out : OutBlock dArrReg base 7) (ho_out : OutBlock offReg base 7)
    (hr_out : OutBlock rReg base 7) (hs1_out : OutBlock s1Reg base 7)
    (hs2_out : OutBlock s2Reg base 7) :
    let grid : Val := valOfFinVec id (fun i : Fin R =>
      valOfFinVec id (fun j : Fin R =>
        dArr ⟨off + i.val * R + j.val, by
          have hi : i.val + 1 ≤ R := i.isLt
          have hm : (i.val + 1) * R ≤ R * R := Nat.mul_le_mul_right R hi
          have hj : j.val < R := j.isLt
          nlinarith only [hm, hj, hoff]⟩))
    DetSpec (progPackNodeDesc dArrReg offReg rReg s1Reg s2Reg dst base)
      (fun env => env dArrReg = valOfFinVec id dArr ∧ env offReg = valOfNat off ∧
        env rReg = valOfNat R ∧ env s1Reg = v1 ∧ env s2Reg = v2)
      (fun _ env' => env' dst = valOfTriple v1 v2 grid)
      (fun _ => costPackNodeDesc M_arr R bArr bElem bS) := by
  intro grid
  unfold progPackNodeDesc
  let rGrid := base; let rI := base + 1; let rRow := base + 2
  let rJ := base + 3; let rIdx := base + 4; let rElem := base + 5; let rBase := base + 6
  let B_row := 1 + R * (1 + bElem)
  let B_grid := 1 + R * (1 + B_row)
  let B_in := 1 + (4 * (M_arr.size + 4) + 10) +
    (1 + (2 * bArr + 2 * (M_arr.size + 4) + 6) + (2 * B_row + 2 * bElem + 4))
  let B_out := 1 + 1 + (1 + (4 * (M_arr.size + 4) ^ 2 + 20) +
    (1 + (1 + 2 + (R * (5 * R.size + 17 + (1 + B_in + (2 * R.size + 10))) + (5 * R.size + 17))) +
      (2 * B_grid + 2 * B_row + 4)))
  have hne : ∀ reg, OutBlock reg base 7 → ∀ r, InBlock r base 7 → reg ≠ r :=
    fun _ ho _ hr => outBlock_ne_inBlock ho hr
  let rowOf : Fin R → Val := fun i =>
    valOfFinVec id (fun j : Fin R =>
      dArr ⟨off + i.val * R + j.val, by
        have hi : i.val + 1 ≤ R := i.isLt
        have hm : (i.val + 1) * R ≤ R * R := Nat.mul_le_mul_right R hi
        have hj : j.val < R := j.isLt
        nlinarith only [hm, hj, hoff]⟩)
  let Fix : (ℕ → Val) → Prop := fun e =>
    e dArrReg = valOfFinVec id dArr ∧ e offReg = valOfNat off ∧
    e rReg = valOfNat R ∧ e s1Reg = v1 ∧ e s2Reg = v2
  have hFix_set : ∀ e r, InBlock r base 7 → ∀ v, Fix e → Fix (envSet e r v) := by
    intro e r hr v ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by rw [envSet_ne _ (hne _ hd_out _ hr), h1],
      by rw [envSet_ne _ (hne _ ho_out _ hr), h2],
      by rw [envSet_ne _ (hne _ hr_out _ hr), h3],
      by rw [envSet_ne _ (hne _ hs1_out _ hr), h4],
      by rw [envSet_ne _ (hne _ hs2_out _ hr), h5]⟩
  let innerBody : DetProg :=
    .assign rIdx (.add (.var rBase) (.var rJ)) ;;
    .assign rElem (.get (.var dArrReg) (.var rIdx)) ;;
    .assign rRow (.push (.var rRow) (.var rElem))
  let outerBody : DetProg :=
    .assign rRow .emptyArr ;;
    .assign rBase (.add (.var offReg) (.mul (.var rI) (.var rReg))) ;;
    progFor rJ rReg innerBody ;;
    .assign rGrid (.push (.var rGrid) (.var rRow))
  let OutInv : ℕ → (ℕ → Val) → Prop := fun i e =>
    Fix e ∧ ∃ hi : i ≤ R, e rGrid = partialRow rowOf i hi
  have hOutStep : ∀ i, i < R →
      DetSpec outerBody (fun e => OutInv i e ∧ e rI = valOfNat i ∧ e rReg = valOfNat R)
        (fun _ e' => OutInv (i + 1) e') (fun _ => B_out) := by
    intro i hi
    let fRow : Fin R → Val := fun j =>
      dArr ⟨off + i * R + j.val, by
        have hm : (i + 1) * R ≤ R * R := Nat.mul_le_mul_right R hi
        have hj : j.val < R := j.isLt
        nlinarith only [hm, hj, hoff]⟩
    let InInv : ℕ → (ℕ → Val) → Prop := fun j e =>
      Fix e ∧ e rGrid = partialRow rowOf i (le_of_lt hi) ∧ e rBase = valOfNat (off + i * R) ∧
      ∃ hj : j ≤ R, e rRow = partialRow fRow j hj
    have hInStep : ∀ j, j < R →
        DetSpec innerBody (fun e => InInv j e ∧ e rJ = valOfNat j ∧ e rReg = valOfNat R)
          (fun _ e' => InInv (j + 1) e') (fun _ => B_in) := by
      intro j hj
      have hidx_lt : off + i * R + j < M_arr := by
        have hm : (i + 1) * R ≤ R * R := Nat.mul_le_mul_right R hi
        nlinarith only [hm, hj, hoff]
      have hb_sz : (off + i * R).size ≤ M_arr.size := nat_size_mono (by omega)
      have hj_sz : j.size ≤ M_arr.size := nat_size_mono (by omega)
      have hidx_sz : (off + i * R + j).size ≤ M_arr.size := nat_size_mono (by omega)
      dsimp only [innerBody, B_in]
      refine detSpec_step_assign (B₁ := 4 * (M_arr.size + 4) + 10)
        (Mid := fun e => InInv j e ∧ e rIdx = valOfNat (off + i * R + j)) ?_ ?_
      · intro e ⟨⟨hF, hG, hB, hj', hR⟩, hJe, _⟩
        obtain ⟨hv, hc⟩ := evalExpr_add_nat e (.var rBase) (.var rJ) (off + i * R) j hB hJe
        refine ⟨⟨⟨hFix_set e rIdx ⟨by omega, by omega⟩ _ hF, by rw [envSet_ne _ (by omega), hG],
          by rw [envSet_ne _ (by omega), hB], hj', by rw [envSet_ne _ (by omega), hR]⟩,
          by rw [envSet_self, hv]⟩, ?_⟩
        rw [hc]
        have he1 : (evalExpr e (.var rBase)).2 = (off + i * R).size + 2 := by
          simp only [evalExpr, hB, bitLen_valOfNat]
        have he2 : (evalExpr e (.var rJ)).2 = j.size + 2 := by
          simp only [evalExpr, hJe, bitLen_valOfNat]
        rw [he1, he2, bitLen_valOfNat, bitLen_valOfNat]; omega
      · refine detSpec_step_assign (B₁ := 2 * bArr + 2 * (M_arr.size + 4) + 6)
          (Mid := fun e => InInv j e ∧ e rElem = fRow ⟨j, hj⟩) ?_ ?_
        · intro e ⟨⟨hF, hG, hB, hj', hR⟩, hIx⟩
          obtain ⟨hv, hc⟩ := evalExpr_get_valOfFinVec id dArr e (.var dArrReg) (.var rIdx) hidx_lt hF.1 hIx
          refine ⟨⟨⟨hFix_set e rElem ⟨by omega, by omega⟩ _ hF, by rw [envSet_ne _ (by omega), hG],
            by rw [envSet_ne _ (by omega), hB], hj', by rw [envSet_ne _ (by omega), hR]⟩,
            by rw [envSet_self, hv]; rfl⟩, ?_⟩
          rw [hc]
          have he1 : (evalExpr e (.var dArrReg)).2 = (valOfFinVec id dArr).bitLen := by
            simp only [evalExpr, hF.1]
          have he2 : (evalExpr e (.var rIdx)).2 = (off + i * R + j).size + 2 := by
            simp only [evalExpr, hIx, bitLen_valOfNat]
          rw [he1, he2, bitLen_valOfNat]; omega
        · refine detSpec_last_assign (B := 2 * B_row + 2 * bElem + 4) ?_
          intro e ⟨⟨hF, hG, hB, _, hR⟩, hEl⟩
          obtain ⟨hv, hc⟩ := evalExpr_push_partialRow fRow hj e (.var rRow) (.var rElem) hR hEl
          have hbl1 : (partialRow fRow j (le_of_lt hj)).bitLen ≤ B_row := by
            have h1 := bitLen_partialRow_le fRow j (le_of_lt hj) (fun k => hElem_bl _)
            have h2 := Nat.mul_le_mul_right (1 + bElem) (le_of_lt hj)
            dsimp only [B_row]; omega
          have hbl2 : (fRow ⟨j, hj⟩).bitLen ≤ bElem := hElem_bl _
          refine ⟨⟨hFix_set e rRow ⟨by omega, by omega⟩ _ hF, by rw [envSet_ne _ (by omega), hG],
            by rw [envSet_ne _ (by omega), hB], hj, by rw [envSet_self, hv]⟩, ?_⟩
          rw [hc]
          have he1 : (evalExpr e (.var rRow)).2 = (partialRow fRow j (le_of_lt hj)).bitLen := by
            simp only [evalExpr, hR]
          have he2 : (evalExpr e (.var rElem)).2 = (fRow ⟨j, hj⟩).bitLen := by
            simp only [evalExpr, hEl]
          rw [he1, he2]; omega
    have hIn_mods : ∀ r ∈ innerBody.mods, InBlock r base 7 ∧ r ≠ rJ ∧ r ≠ rReg := by
      intro r hr
      dsimp only [innerBody] at hr
      simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;>
        exact ⟨⟨by omega, by omega⟩, by omega, (hne rReg hr_out _ ⟨by omega, by omega⟩).symm⟩
    have hForJ := detSpec_for rJ rReg R innerBody InInv B_in
      (hne rReg hr_out rJ ⟨by omega, by omega⟩).symm
      (fun hm => (hIn_mods rJ hm).2.1 rfl)
      (fun hm => (hIn_mods rReg hm).2.2 rfl)
      (fun j e v ⟨hF, hG, hB, hj', hR⟩ =>
        ⟨hFix_set e rJ ⟨by omega, by omega⟩ v hF, by rw [envSet_ne _ (by omega), hG],
         by rw [envSet_ne _ (by omega), hB], hj', by rw [envSet_ne _ (by omega), hR]⟩)
      hInStep
    dsimp only [outerBody, B_out]
    refine detSpec_step_assign (B₁ := 1)
      (Mid := fun e => OutInv i e ∧ e rI = valOfNat i ∧ e rRow = .arr []) ?_ ?_
    · intro e ⟨⟨hF, hi', hG⟩, hIe, _⟩
      exact ⟨⟨⟨hFix_set e rRow ⟨by omega, by omega⟩ _ hF, hi', by rw [envSet_ne _ (by omega), hG]⟩,
        by rw [envSet_ne _ (by omega), hIe], by rw [envSet_self]; rfl⟩, by simp [evalExpr]⟩
    · refine detSpec_step_assign (B₁ := 4 * (M_arr.size + 4) ^ 2 + 20)
        (Mid := fun e => InInv 0 e ∧ e rReg = valOfNat R) ?_ ?_
      · intro e ⟨⟨hF, _, hG⟩, hIe, hRow⟩
        obtain ⟨hv1, hc1⟩ := evalExpr_mul_nat e (.var rI) (.var rReg) i R hIe hF.2.2.1
        obtain ⟨hv2, hc2⟩ := evalExpr_add_nat e (.var offReg) (.mul (.var rI) (.var rReg)) off (i * R) hF.2.1 hv1
        have hR_le : R ≤ M_arr := by
          have : R ≤ R * R := Nat.le_mul_of_pos_left R (by omega)
          omega
        have hi_sz : i.size ≤ M_arr.size := nat_size_mono (by omega)
        have hR_sz : R.size ≤ M_arr.size := nat_size_mono hR_le
        have ho_sz : off.size ≤ M_arr.size := nat_size_mono (by omega)
        have hir_sz : (i * R).size ≤ M_arr.size := nat_size_mono (by
          have : i * R ≤ R * R := Nat.mul_le_mul_right R (le_of_lt hi); omega)
        refine ⟨⟨⟨hFix_set e rBase ⟨by omega, by omega⟩ _ hF, by rw [envSet_ne _ (by omega), hG],
          by rw [envSet_self, hv2], Nat.zero_le _, by rw [envSet_ne _ (by omega), hRow]; exact (partialRow_zero _).symm⟩,
          by rw [envSet_ne _ (hne _ hr_out _ ⟨by omega, by omega⟩), hF.2.2.1]⟩, ?_⟩
        rw [hc2, hc1]
        have heO : (evalExpr e (.var offReg)).2 = off.size + 2 := by simp only [evalExpr, hF.2.1, bitLen_valOfNat]
        have heI : (evalExpr e (.var rI)).2 = i.size + 2 := by simp only [evalExpr, hIe, bitLen_valOfNat]
        have heR : (evalExpr e (.var rReg)).2 = R.size + 2 := by simp only [evalExpr, hF.2.2.1, bitLen_valOfNat]
        rw [heO, heI, heR, bitLen_valOfNat, bitLen_valOfNat, bitLen_valOfNat, bitLen_valOfNat]
        have hm1 : (i.size + 2) * (R.size + 2) ≤ (M_arr.size + 4) ^ 2 := by
          have h1 : i.size + 2 ≤ M_arr.size + 4 := by omega
          have h2 : R.size + 2 ≤ M_arr.size + 4 := by omega
          have := Nat.mul_le_mul h1 h2; rwa [← sq] at this
        have hsq : M_arr.size + 4 ≤ (M_arr.size + 4) ^ 2 := Nat.le_self_pow (by decide) _
        nlinarith only [hm1, hsq, hi_sz, hR_sz, ho_sz, hir_sz]
      · refine detSpec_step hForJ
          (Mid := fun e => Fix e ∧ e rGrid = partialRow rowOf i (le_of_lt hi) ∧ e rRow = rowOf ⟨i, hi⟩)
          (fun _ _ _ ⟨⟨hF, hG, _, _, hR⟩, _, _⟩ _ =>
            ⟨hF, hG, by rw [hR]; exact partialRow_valOfFinVec id fRow⟩) ?_
        refine detSpec_last_assign (B := 2 * B_grid + 2 * B_row + 4) ?_
        intro e ⟨hF, hG, hR⟩
        obtain ⟨hv, hc⟩ := evalExpr_push_partialRow rowOf hi e (.var rGrid) (.var rRow) hG hR
        have hblR : ∀ k : Fin R, (rowOf k).bitLen ≤ B_row := fun k =>
          bitLen_valOfFinVec_le (enc := id) (fun j => hElem_bl _)
        have hblG : (partialRow rowOf i (le_of_lt hi)).bitLen ≤ B_grid := by
          have h1 := bitLen_partialRow_le rowOf i (le_of_lt hi) hblR
          have h2 := Nat.mul_le_mul_right (1 + B_row) (le_of_lt hi)
          dsimp only [B_grid]; omega
        have hblRi : (rowOf ⟨i, hi⟩).bitLen ≤ B_row := hblR ⟨i, hi⟩
        refine ⟨⟨hFix_set e rGrid ⟨by omega, by omega⟩ _ hF, hi, by rw [envSet_self, hv]⟩, ?_⟩
        rw [hc]
        have he1 : (evalExpr e (.var rGrid)).2 = (partialRow rowOf i (le_of_lt hi)).bitLen := by
          simp only [evalExpr, hG]
        have he2 : (evalExpr e (.var rRow)).2 = (rowOf ⟨i, hi⟩).bitLen := by
          simp only [evalExpr, hR]
        rw [he1, he2]; omega
  have hOut_mods : ∀ r ∈ outerBody.mods, InBlock r base 7 ∧ r ≠ rI ∧ r ≠ rReg := by
    intro r hr
    dsimp only [outerBody, innerBody] at hr
    simp only [progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | hIn | rfl
    · exact ⟨⟨by omega, by omega⟩, by omega, (hne rReg hr_out _ ⟨by omega, by omega⟩).symm⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, (hne rReg hr_out _ ⟨by omega, by omega⟩).symm⟩
    · rcases hIn with rfl | hIB
      · exact ⟨⟨by omega, by omega⟩, by omega, (hne rReg hr_out _ ⟨by omega, by omega⟩).symm⟩
      · rcases hIB with rfl | rfl | rfl <;>
          exact ⟨⟨by omega, by omega⟩, by omega, (hne rReg hr_out _ ⟨by omega, by omega⟩).symm⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, (hne rReg hr_out _ ⟨by omega, by omega⟩).symm⟩
  have hForI := detSpec_for rI rReg R outerBody OutInv B_out
    (hne rReg hr_out rI ⟨by omega, by omega⟩).symm
    (fun hm => (hOut_mods rI hm).2.1 rfl)
    (fun hm => (hOut_mods rReg hm).2.2 rfl)
    (fun i e v ⟨hF, hi', hG⟩ => ⟨hFix_set e rI ⟨by omega, by omega⟩ v hF, hi',
      by rw [envSet_ne _ (by omega), hG]⟩)
    hOutStep
  dsimp only [costPackNodeDesc]
  refine detSpec_step_assign (B₁ := 1) (Mid := fun e => OutInv 0 e ∧ e rReg = valOfNat R) ?_ ?_
  · intro e hF
    exact ⟨⟨⟨hFix_set e rGrid ⟨by omega, by omega⟩ _ hF, Nat.zero_le _,
      by rw [envSet_self]; exact (partialRow_zero _).symm⟩,
      by rw [envSet_ne _ (hne _ hr_out _ ⟨by omega, by omega⟩), hF.2.2.1]⟩, by simp [evalExpr]⟩
  · refine detSpec_step hForI
      (Mid := fun e => Fix e ∧ e rGrid = grid)
      (fun _ _ _ ⟨⟨hF, _, hG⟩, _, _⟩ _ => ⟨hF, by rw [hG]; exact partialRow_valOfFinVec id rowOf⟩) ?_
    refine detSpec_last_assign (B := 8 * bS + 4 * B_grid + 40) ?_
    intro e ⟨hF, hG⟩
    obtain ⟨hv1, hc1⟩ := evalExpr_push_arr e .emptyArr (.var s1Reg) [] rfl
    obtain ⟨hv2, hc2⟩ := evalExpr_push_arr e (.push .emptyArr (.var s1Reg)) (.var s2Reg) [v1]
      (by rw [hv1]; simp [evalExpr, hF.2.2.2.1])
    obtain ⟨hv3, hc3⟩ := evalExpr_push_arr e (.push (.push .emptyArr (.var s1Reg)) (.var s2Reg))
      (.var rGrid) [v1, v2] (by rw [hv2]; simp [evalExpr, hF.2.2.2.2])
    have hblR : ∀ k : Fin R, (rowOf k).bitLen ≤ B_row := fun k =>
      bitLen_valOfFinVec_le (enc := id) (fun j => hElem_bl _)
    have hblG : grid.bitLen ≤ B_grid := bitLen_valOfFinVec_le (enc := id) hblR
    refine ⟨by rw [envSet_self, hv3]; simp [evalExpr, hG, valOfTriple], ?_⟩
    have hc1' : (evalExpr e (.push .emptyArr (.var s1Reg))).2 = 1 + v1.bitLen + 1 + v1.bitLen := by
      rw [hc1]; simp [evalExpr, hF.2.2.2.1]
    have hc2' : (evalExpr e (.push (.push .emptyArr (.var s1Reg)) (.var s2Reg))).2 =
        (1 + v1.bitLen + 1 + v1.bitLen) + v2.bitLen + (2 + v1.bitLen) + v2.bitLen := by
      rw [hc2, hc1']; simp [evalExpr, hF.2.2.2.2]; omega
    have hc3' : (evalExpr e (.push (.push (.push .emptyArr (.var s1Reg)) (.var s2Reg)) (.var rGrid))).2 =
        ((1 + v1.bitLen + 1 + v1.bitLen) + v2.bitLen + (2 + v1.bitLen) + v2.bitLen) +
        grid.bitLen + (3 + v1.bitLen + v2.bitLen) + grid.bitLen := by
      rw [hc3, hc2']; simp [evalExpr, hG]; omega
    rw [hc3']; dsimp only [B_grid] at hblG ⊢; omega

attribute [irreducible] progPackNodeDesc

private lemma botExp_mono {q : ℕ} : ∀ {h₁ h₂ : ℕ}, h₁ ≤ h₂ → botExp q h₁ ≤ botExp q h₂ := by
  intro h₁ h₂ hle
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine le_trans ih ?_
    change botExp q m ≤ 2 ^ Round.hcL q m * (3 * (botExp q m + Round.jcL q m + 1) + 1) + 4 +
      2 * (4 * Round.tW q * (Round.uB q m + Round.bB q m))
    have h1 : 1 ≤ 2 ^ Round.hcL q m := Nat.one_le_two_pow
    have h2 : botExp q m ≤ 2 ^ Round.hcL q m * (3 * (botExp q m + Round.jcL q m + 1) + 1) := by
      calc botExp q m ≤ 1 * (3 * (botExp q m + Round.jcL q m + 1) + 1) := by omega
        _ ≤ 2 ^ Round.hcL q m * (3 * (botExp q m + Round.jcL q m + 1) + 1) :=
            Nat.mul_le_mul_right _ h1
    omega

private noncomputable def botExpMax (q : ℕ) : ℕ :=
  CompilerMath.bBot 2 20 q (Depth.kk q + 1)

private lemma botExp_le_botExpMax {q h : ℕ} (hq : 4095 ≤ q) (hh : h ≤ Depth.kk q + 1) :
    botExp q h ≤ botExpMax q :=
  le_trans (botExp_mono hh) (botExp_le_bBot hq (Depth.kk q + 1) le_rfl)

private lemma bu_descs_bl {q h : ℕ} (hq : 4095 ≤ q) (hh : h ≤ Depth.kk q + 1)
    (cnt : ℕ) (hcnt : cnt ≤ nodeCnt q (Depth.kk q + 1 - h))
    (ds : Fin (nodeCnt q (Depth.kk q + 1 - h)) → Round.FDesc (polyWalshFamC q) h) :
    (partialRow (fun p => valOfFDesc h (ds p)) cnt hcnt).bitLen ≤
      (95 + 5 * q) * (2 ^ q + 1) ^ 2 := by
  let Mh := 2 ^ Round.bB q h
  let Lh := nodeCnt q (Depth.kk q + 1 - h)
  have hcons := nodeCnt_mul_dim_sq hq (Depth.kk q + 1 - h) (by omega)
  have hsub : Depth.kk q + 1 - (Depth.kk q + 1 - h) = h := by omega
  rw [hsub] at hcons
  have hkk : Depth.kk q + 1 ≤ q + 1 := kk_succ_le q
  have h1 := bitLen_partialRow_le (fun p => valOfFDesc h (ds p)) cnt hcnt (fun p => by
    have hfd := bitLen_valOfFDesc_le hq h hh (ds p)
    have h85 : 85 + 5 * h ≤ 90 + 5 * q := by omega
    exact le_trans hfd (Nat.mul_le_mul_right _ h85))
  have h2 : cnt * (1 + (90 + 5 * q) * Mh ^ 2) ≤ Lh * (1 + (90 + 5 * q) * Mh ^ 2) :=
    Nat.mul_le_mul_right _ hcnt
  have h3 : Lh * (1 + (90 + 5 * q) * Mh ^ 2) = Lh + (90 + 5 * q) * (Lh * Mh ^ 2) := by ring
  have hL_le : Lh ≤ (2 ^ q) ^ 2 := nodeCnt_le_sq hq (by omega)
  have hcons' : Lh * Mh ^ 2 = (2 ^ q) ^ 2 := hcons
  rw [h3, hcons'] at h2
  have hsq : (2 ^ q) ^ 2 + 1 ≤ (2 ^ q + 1) ^ 2 := by
    have : (2 ^ q + 1) ^ 2 = (2 ^ q) ^ 2 + 2 * 2 ^ q + 1 := by ring
    omega
  have h90 : (90 + 5 * q) * (2 ^ q) ^ 2 ≤ (90 + 5 * q) * (2 ^ q + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (by omega)
  have hsplit : (95 + 5 * q) * (2 ^ q + 1) ^ 2 =
      (90 + 5 * q) * (2 ^ q + 1) ^ 2 + 5 * (2 ^ q + 1) ^ 2 := by ring
  dsimp only [Mh, Lh] at h2 hL_le
  omega

private lemma bu_mats_bl {q h : ℕ} (hq : 4095 ≤ q) (hh : h ≤ Depth.kk q + 1)
    (cnt : ℕ) (hcnt : cnt ≤ nodeCnt q (Depth.kk q + 1 - h))
    (ms : Fin (nodeCnt q (Depth.kk q + 1 - h)) → DyadicMat (2 ^ Round.bB q h))
    (hmb : ∀ p, (ms p).maxBitLen ≤ botExp q h + 2) :
    (partialRow (fun p => valOfDyadicMat (ms p)) cnt hcnt).bitLen ≤
      5 * (2 ^ q + 1) ^ 2 * (botExpMax q + 12) := by
  let Mh := 2 ^ Round.bB q h
  let Lh := nodeCnt q (Depth.kk q + 1 - h)
  have hcons := nodeCnt_mul_dim_sq hq (Depth.kk q + 1 - h) (by omega)
  have hsub : Depth.kk q + 1 - (Depth.kk q + 1 - h) = h := by omega
  rw [hsub] at hcons
  have hMh1 : 1 ≤ Mh := Nat.one_le_two_pow
  have hemax : botExp q h ≤ botExpMax q := botExp_le_botExpMax hq hh
  have h1 := bitLen_partialRow_le (fun p => valOfDyadicMat (ms p)) cnt hcnt (fun p =>
    bitLen_valOfDyadicMat_le_sq_of_pos hMh1 (ms p) (b := botExpMax q + 2) (le_trans (hmb p) (by omega)))
  have h2 : cnt * (1 + 4 * Mh ^ 2 * (botExpMax q + 2 + 10)) ≤
      Lh * (1 + 4 * Mh ^ 2 * (botExpMax q + 2 + 10)) := Nat.mul_le_mul_right _ hcnt
  have h3 : Lh * (1 + 4 * Mh ^ 2 * (botExpMax q + 2 + 10)) =
      Lh + 4 * (Lh * Mh ^ 2) * (botExpMax q + 12) := by ring
  have hL_le : Lh ≤ (2 ^ q) ^ 2 := nodeCnt_le_sq hq (by omega)
  have hcons' : Lh * Mh ^ 2 = (2 ^ q) ^ 2 := hcons
  rw [h3, hcons'] at h2
  have hsq : (2 ^ q) ^ 2 + 1 ≤ (2 ^ q + 1) ^ 2 := by
    have : (2 ^ q + 1) ^ 2 = (2 ^ q) ^ 2 + 2 * 2 ^ q + 1 := by ring
    omega
  have hm1 : 1 ≤ botExpMax q + 12 := by omega
  have h4 : 4 * (2 ^ q) ^ 2 * (botExpMax q + 12) ≤ 4 * (2 ^ q + 1) ^ 2 * (botExpMax q + 12) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  nlinarith only [h1, h2, hL_le, hsq, hm1, h4]

/-- Deterministic bottom-up evaluator: given the precomputed schedule, irreducible table, seed
levels, and rounded leaf descriptions/matrices, folds bottom-up across heights `0 .. kk q` using
`progPackNodeDesc`, `progEvalPolyWalshFlat`, and `progEvalNode4Scale` to output the root
description `outXReg` (`valOfFDesc (kk q + 1) x`) and exact root dyadic block `outBReg`
(`valOfDyadicMat B`). Uses 94 scratch registers `[base, base + 94)`. -/
def progEvalBottomUp (schedReg irredTblReg seedsReg leafDescsReg leafMatsReg outXReg outBReg base : ℕ) :
    DetProg :=
  let rKk := base; let rKk1 := base + 1; let rTW := base + 2; let rEH := base + 3
  let rCurDescs := base + 4; let rCurMats := base + 5
  let rH := base + 6; let rD := base + 7; let rSeedLvl := base + 8
  let rQH := base + 9; let rHc := base + 10; let rJc := base + 11
  let rR := base + 12; let rN := base + 13; let rIrred := base + 14
  let rRR := base + 15; let rPcnt := base + 16
  let rNextDescs := base + 17; let rNextMats := base + 18; let rP := base + 19
  let rSd := base + 20; let rS1 := base + 21; let rS2 := base + 22
  let rOff := base + 23; let rDesc := base + 24
  let rV := base + 25; let rW := base + 26; let rOutM := base + 27
  let sub := base + 28
  let nodeBody : DetProg :=
    .assign rSd (.get (.var rSeedLvl) (.var rP)) ;;
    .assign rS1 (.get (.var rSd) (.const 0)) ;;
    .assign rS2 (.get (.var rSd) (.const 1)) ;;
    .assign rOff (.mul (.var rP) (.var rRR)) ;;
    progPackNodeDesc rCurDescs rOff rR rS1 rS2 rDesc sub ;;
    .assign rNextDescs (.push (.var rNextDescs) (.var rDesc)) ;;
    progEvalPolyWalshFlat rQH rIrred rTW rS1 rV sub ;;
    progEvalPolyWalshFlat rQH rIrred rTW rS2 rW sub ;;
    progEvalNode4Scale rCurMats rOff rR rN rHc rJc rV rW rEH rOutM sub ;;
    .assign rNextMats (.push (.var rNextMats) (.var rOutM))
  let heightBody : DetProg :=
    .assign rD (.sub (.var rKk) (.var rH)) ;;
    .assign rSeedLvl (.get (.var seedsReg) (.var rD)) ;;
    .assign rQH (.get (.get (.var schedReg) (.const 7)) (.var rH)) ;;
    .assign rHc (.get (.get (.var schedReg) (.const 8)) (.var rH)) ;;
    .assign rJc (.get (.get (.var schedReg) (.const 9)) (.var rH)) ;;
    .assign rR (.get (.get (.var schedReg) (.const 10)) (.var rH)) ;;
    .assign rN (.get (.get (.var schedReg) (.const 11)) (.var rH)) ;;
    .assign rIrred (.get (.var irredTblReg) (.var rH)) ;;
    .assign rRR (.mul (.var rR) (.var rR)) ;;
    .assign rPcnt (.len (.var rSeedLvl)) ;;
    .assign rNextDescs .emptyArr ;;
    .assign rNextMats .emptyArr ;;
    progFor rP rPcnt nodeBody ;;
    .assign rCurDescs (.var rNextDescs) ;;
    .assign rCurMats (.var rNextMats) ;;
    .assign rOff (.shiftL (.const 1) (.var rHc)) ;;
    .assign rDesc (.add (.mul (.const 3) (.add (.add (.var rEH) (.var rJc)) (.const 1))) (.const 1)) ;;
    .assign rSd (.mul (.const 8) (.mul (.var rTW) (.var rQH))) ;;
    .assign rEH (.add (.add (.mul (.var rOff) (.var rDesc)) (.const 4)) (.var rSd))
  .assign rKk (.get (.var schedReg) (.const 2)) ;;
  .assign rKk1 (.add (.var rKk) (.const 1)) ;;
  .assign rTW (.get (.var schedReg) (.const 3)) ;;
  .assign rEH (.get (.var schedReg) (.const 4)) ;;
  .assign rCurDescs (.var leafDescsReg) ;;
  .assign rCurMats (.var leafMatsReg) ;;
  progFor rH rKk1 heightBody ;;
  .assign outXReg (.get (.var rCurDescs) (.const 0)) ;;
  .assign outBReg (.get (.var rCurMats) (.const 0))

lemma progEvalBottomUp_mods
    (schedReg irredTblReg seedsReg leafDescsReg leafMatsReg outXReg outBReg base : ℕ) :
    ∀ r ∈ (progEvalBottomUp schedReg irredTblReg seedsReg leafDescsReg leafMatsReg outXReg outBReg base).mods,
      r = outXReg ∨ r = outBReg ∨ InBlock r base 94 := by
  intro r hr
  unfold progEvalBottomUp at hr
  simp only [progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | hOut | rfl | rfl
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rcases hOut with rfl | hHB
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · rcases hHB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        hIn | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · rcases hIn with rfl | hNB
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · rcases hNB with rfl | rfl | rfl | rfl | hP | rfl | hW1 | hW2 | hN4 | rfl
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · rcases progPackNodeDesc_mods _ _ _ _ _ _ _ r hP with rfl | ⟨ha, hb⟩ <;>
              exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r hW1 with rfl | ⟨ha, hb⟩ <;>
              exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r hW2 with rfl | ⟨ha, hb⟩ <;>
              exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · rcases progEvalNode4Scale_mods _ _ _ _ _ _ _ _ _ _ _ r hN4 with rfl | ⟨ha, hb⟩ <;>
              exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

private noncomputable def buCostPackUnif (q : ℕ) : ℕ :=
  let N := 2 ^ q
  let B_d := (95 + 5 * q) * (N + 1) ^ 2
  Finset.sup (Finset.range (Depth.kk q + 1)) fun h =>
    costPackNodeDesc (nodeCnt q (Depth.kk q + 1 - h)) ((Round.shp q).R h) B_d B_d (300 * (q + 1) ^ 3)

private noncomputable def buCostNode4Unif (q : ℕ) : ℕ :=
  Finset.sup (Finset.range (Depth.kk q + 1)) fun h =>
    costEvalNode4Scale (nodeCnt q (Depth.kk q + 1 - h)) ((Round.shp q).R h) (2 ^ Round.bB q h)
      (Round.hcL q h) (Round.jcL q h) (botExp q h) (botExp q h + 2)
      (4 * Round.tW q * (Round.uB q h + Round.bB q h) + 2)
      (4 * Round.tW q * (Round.uB q h + Round.bB q h) + 2)
      (2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) + 2)

private noncomputable def buBNode (q : ℕ) : ℕ :=
  let N := 2 ^ q
  let B_seedL := 700 * (N + 1) ^ 2 * (q + 1) ^ 3
  let B_d := (95 + 5 * q) * (N + 1) ^ 2
  let B_m := 5 * (N + 1) ^ 2 * (botExpMax q + 12)
  1 + (2 * B_seedL + 2 * (N * N) + 6) +
    (1 + (1300 * (q + 1) ^ 3) +
      (1 + (1300 * (q + 1) ^ 3) +
        (1 + (4 * ((N * N).size + 4) ^ 2 + 20) +
          (1 + buCostPackUnif q +
            (1 + 4 * B_d +
              (1 + costEvalPolyWalshFlat q (Round.tW q) +
                (1 + costEvalPolyWalshFlat q (Round.tW q) +
                  (1 + buCostNode4Unif q + 4 * B_m))))))))

private noncomputable def buBHeight (q : ℕ) : ℕ :=
  let N := 2 ^ q
  let B_seedL := 700 * (N + 1) ^ 2 * (q + 1) ^ 3
  let B_seeds := (q + 2) * (B_seedL + 2)
  let B_d := (95 + 5 * q) * (N + 1) ^ 2
  let B_m := 5 * (N + 1) ^ 2 * (botExpMax q + 12)
  let B_s := 950 * (q + 2) ^ 2 + 2 * q + 10
  let B_exp := 30 * (botExpMax q + 20) ^ 2
  1 + (2 * q + 10) +
    (1 + (2 * B_seeds + 2 * q + 10) +
      (1 + B_s + (1 + B_s + (1 + B_s + (1 + B_s + (1 + B_s +
        (1 + (4 * (q + 1) * (q + 4) + 20) +
          (1 + (4 * (N.size + 4) ^ 2 + 20) +
            (1 + 2 * B_seedL +
              (1 + 1 + (1 + 1 +
                (1 + (1 + 2 + ((N * N) * (5 * (N * N).size + 17 + (1 + buBNode q + (2 * (N * N).size + 10))) +
                    (5 * (N * N).size + 17))) +
                  (1 + B_d + (1 + B_m +
                    (1 + B_exp + (1 + B_exp + (1 + B_exp + B_exp)))))))))))))))))

/-- Uniform polynomial bit-cost upper bound for `progEvalBottomUp`. -/
noncomputable def costEvalBottomUp (q : ℕ) : ℕ :=
  let N := 2 ^ q
  let B_d := (95 + 5 * q) * (N + 1) ^ 2
  let B_m := 5 * (N + 1) ^ 2 * (botExpMax q + 12)
  let kk1 := Depth.kk q + 1
  1 + 620 * (q + 2) ^ 2 +
    (1 + (2 * q + 10) +
      (1 + 620 * (q + 2) ^ 2 +
        (1 + 620 * (q + 2) ^ 2 +
          (1 + B_d +
            (1 + B_m +
              (1 + (1 + 2 + (kk1 * (5 * kk1.size + 17 + (1 + buBHeight q + (2 * kk1.size + 10))) +
                  (5 * kk1.size + 17))) +
                (1 + (2 * B_d + 20) + (2 * B_m + 20))))))))

private def buFix (q schedReg irredTblReg seedsReg base : ℕ) (seeds : SeedLevels q) (e : ℕ → Val) : Prop :=
  e schedReg = valOfSchedule q ∧ e irredTblReg = valOfIrredTable q ∧
  e seedsReg = valOfSeedLevels seeds ∧
  e base = valOfNat (Depth.kk q) ∧ e (base + 1) = valOfNat (Depth.kk q + 1) ∧
  e (base + 2) = valOfNat (Round.tW q)

private def buNodeBody (base : ℕ) : DetProg :=
  let rEH := base + 3; let rCurDescs := base + 4; let rCurMats := base + 5
  let rSeedLvl := base + 8; let rQH := base + 9; let rHc := base + 10; let rJc := base + 11
  let rR := base + 12; let rN := base + 13; let rIrred := base + 14
  let rRR := base + 15; let rNextDescs := base + 17; let rNextMats := base + 18; let rP := base + 19
  let rSd := base + 20; let rS1 := base + 21; let rS2 := base + 22
  let rOff := base + 23; let rDesc := base + 24
  let rV := base + 25; let rW := base + 26; let rOutM := base + 27
  let sub := base + 28
  .assign rSd (.get (.var rSeedLvl) (.var rP)) ;;
  .assign rS1 (.get (.var rSd) (.const 0)) ;;
  .assign rS2 (.get (.var rSd) (.const 1)) ;;
  .assign rOff (.mul (.var rP) (.var rRR)) ;;
  progPackNodeDesc rCurDescs rOff rR rS1 rS2 rDesc sub ;;
  .assign rNextDescs (.push (.var rNextDescs) (.var rDesc)) ;;
  progEvalPolyWalshFlat rQH rIrred (base + 2) rS1 rV sub ;;
  progEvalPolyWalshFlat rQH rIrred (base + 2) rS2 rW sub ;;
  progEvalNode4Scale rCurMats rOff rR rN rHc rJc rV rW rEH rOutM sub ;;
  .assign rNextMats (.push (.var rNextMats) (.var rOutM))

private def buHeightBody (schedReg irredTblReg seedsReg base : ℕ) : DetProg :=
  let rKk := base; let rTW := base + 2; let rEH := base + 3
  let rCurDescs := base + 4; let rCurMats := base + 5
  let rH := base + 6; let rD := base + 7; let rSeedLvl := base + 8
  let rQH := base + 9; let rHc := base + 10; let rJc := base + 11
  let rR := base + 12; let rN := base + 13; let rIrred := base + 14
  let rRR := base + 15; let rPcnt := base + 16
  let rNextDescs := base + 17; let rNextMats := base + 18; let rP := base + 19
  let rSd := base + 20; let rOff := base + 23; let rDesc := base + 24
  .assign rD (.sub (.var rKk) (.var rH)) ;;
  .assign rSeedLvl (.get (.var seedsReg) (.var rD)) ;;
  .assign rQH (.get (.get (.var schedReg) (.const 7)) (.var rH)) ;;
  .assign rHc (.get (.get (.var schedReg) (.const 8)) (.var rH)) ;;
  .assign rJc (.get (.get (.var schedReg) (.const 9)) (.var rH)) ;;
  .assign rR (.get (.get (.var schedReg) (.const 10)) (.var rH)) ;;
  .assign rN (.get (.get (.var schedReg) (.const 11)) (.var rH)) ;;
  .assign rIrred (.get (.var irredTblReg) (.var rH)) ;;
  .assign rRR (.mul (.var rR) (.var rR)) ;;
  .assign rPcnt (.len (.var rSeedLvl)) ;;
  .assign rNextDescs .emptyArr ;;
  .assign rNextMats .emptyArr ;;
  progFor rP rPcnt (buNodeBody base) ;;
  .assign rCurDescs (.var rNextDescs) ;;
  .assign rCurMats (.var rNextMats) ;;
  .assign rOff (.shiftL (.const 1) (.var rHc)) ;;
  .assign rDesc (.add (.mul (.const 3) (.add (.add (.var rEH) (.var rJc)) (.const 1))) (.const 1)) ;;
  .assign rSd (.mul (.const 8) (.mul (.var rTW) (.var rQH))) ;;
  .assign rEH (.add (.add (.mul (.var rOff) (.var rDesc)) (.const 4)) (.var rSd))

private def buOuterInv {q : ℕ} (hq : 4095 ≤ q) (schedReg irredTblReg seedsReg base : ℕ)
    (seeds : SeedLevels q) (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1))
    (ωs : Fin (nodeCnt q (Depth.kk q + 1)) → (Sec5.LQ (Round.shp q) → Bool))
    (h : ℕ) (e : ℕ → Val) : Prop :=
  buFix q schedReg irredTblReg seedsReg base seeds e ∧
  ∃ (hh : h ≤ Depth.kk q + 1)
    (curMats : Fin (nodeCnt q (Depth.kk q + 1 - h)) → DyadicMat (2 ^ Round.bB q h)),
    e (base + 3) = valOfNat (botExp q h) ∧
    e (base + 4) = valOfFinVec (valOfFDesc h) (fun p : Fin (nodeCnt q (Depth.kk q + 1 - h)) =>
      genDC hq (Round.gS q) h (streeAt seeds h (Depth.kk q + 1 - h) (by omega) p)
        (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - h) h (by omega) p)
        (omAt ωs h (Depth.kk q + 1 - h) (by omega) p)) ∧
    e (base + 5) = valOfFinVec valOfDyadicMat curMats ∧
    (∀ p : Fin (nodeCnt q (Depth.kk q + 1 - h)),
      matToIx hq hh (curMats p).toMat =
        Round.blk (Round.gS q) (Round.alS q) h
          (basesTC hq h (streeAt seeds h (Depth.kk q + 1 - h) (by omega) p))
          (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - h) h (by omega) p)
          (omAt ωs h (Depth.kk q + 1 - h) (by omega) p) ∧
      ‖(curMats p).toMat‖ ≤ 1 ∧
      (∀ r c, (curMats p r c).e = botExp q h) ∧
      (curMats p).maxBitLen ≤ botExp q h + 2)

private def buInnerInv {q : ℕ} (hq : 4095 ≤ q) (schedReg irredTblReg seedsReg base : ℕ)
    (seeds : SeedLevels q) (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1))
    (ωs : Fin (nodeCnt q (Depth.kk q + 1)) → (Sec5.LQ (Round.shp q) → Bool))
    (h : ℕ) (hh : h < Depth.kk q + 1)
    (curMats : Fin (nodeCnt q (Depth.kk q + 1 - h)) → DyadicMat (2 ^ Round.bB q h))
    (p : ℕ) (e : ℕ → Val) : Prop :=
  let d := Depth.kk q - h
  let M := nodeCnt q d
  let qH := Round.uB q h + Round.bB q h
  let R := (Round.shp q).R h
  let Nh := 2 ^ Round.bB q h
  buFix q schedReg irredTblReg seedsReg base seeds e ∧
  e (base + 3) = valOfNat (botExp q h) ∧
  e (base + 4) = valOfFinVec (valOfFDesc h) (fun idx : Fin (nodeCnt q (Depth.kk q + 1 - h)) =>
    genDC hq (Round.gS q) h (streeAt seeds h (Depth.kk q + 1 - h) (by omega) idx)
      (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - h) h (by omega) idx)
      (omAt ωs h (Depth.kk q + 1 - h) (by omega) idx)) ∧
  e (base + 5) = valOfFinVec valOfDyadicMat curMats ∧
  e (base + 8) = btLevelVal seeds ⟨d, by omega⟩ ∧
  e (base + 9) = valOfNat qH ∧
  e (base + 10) = valOfNat (Round.hcL q h) ∧
  e (base + 11) = valOfNat (Round.jcL q h) ∧
  e (base + 12) = valOfNat R ∧
  e (base + 13) = valOfNat Nh ∧
  e (base + 14) = valOfNat (CompilerMath.minIrredMask qH) ∧
  e (base + 15) = valOfNat (R * R) ∧
  ∃ (hp : p ≤ M) (nextMats : Fin M → DyadicMat (2 ^ Round.bB q (h + 1))),
    e (base + 17) = partialRow (fun idx : Fin M =>
      valOfFDesc (h + 1) (genDC hq (Round.gS q) (h + 1) (streeAt seeds (h + 1) d (by omega) idx)
        (nodeTgtAt hq seeds A_ix d (h + 1) (by omega) idx)
        (omAt ωs (h + 1) d (by omega) idx))) p hp ∧
    e (base + 18) = partialRow (fun idx : Fin M => valOfDyadicMat (nextMats idx)) p hp ∧
    (∀ idx : Fin M, idx.val < p →
      matToIx hq hh (nextMats idx).toMat =
        Round.blk (Round.gS q) (Round.alS q) (h + 1)
          (basesTC hq (h + 1) (streeAt seeds (h + 1) d (by omega) idx))
          (nodeTgtAt hq seeds A_ix d (h + 1) (by omega) idx)
          (omAt ωs (h + 1) d (by omega) idx) ∧
      ‖(nextMats idx).toMat‖ ≤ 1 ∧
      (∀ r c, (nextMats idx r c).e = botExp q (h + 1)) ∧
      (nextMats idx).maxBitLen ≤ botExp q (h + 1) + 2)

private lemma bu_node_blk_step {q : ℕ} (hq : 4095 ≤ q)
    (seeds : SeedLevels q) (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1))
    (ωs : Fin (nodeCnt q (Depth.kk q + 1)) → (Sec5.LQ (Round.shp q) → Bool))
    (h : ℕ) (hh : h < Depth.kk q + 1)
    (curMats : Fin (nodeCnt q (Depth.kk q + 1 - h)) → DyadicMat (2 ^ Round.bB q h))
    (hCur : ∀ idx : Fin (nodeCnt q (Depth.kk q + 1 - h)),
      matToIx hq (Nat.le_of_lt hh) (curMats idx).toMat =
        Round.blk (Round.gS q) (Round.alS q) h
          (basesTC hq h (streeAt seeds h (Depth.kk q + 1 - h) (by omega) idx))
          (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - h) h (by omega) idx)
          (omAt ωs h (Depth.kk q + 1 - h) (by omega) idx))
    (p : ℕ) (hp : p < nodeCnt q (Depth.kk q - h))
    (hoff : p * ((Round.shp q).R h * (Round.shp q).R h) +
      (Round.shp q).R h * (Round.shp q).R h ≤ nodeCnt q (Depth.kk q + 1 - h)) :
    let d := Depth.kk q - h
    let R := (Round.shp q).R h
    let pFin : Fin (nodeCnt q d) := ⟨p, hp⟩
    let sd : Round.SeedPair (polyWalshFamC q) h := seeds ⟨h, hh⟩ pFin
    let C_grid : Fin R → Fin R → DyadicMat (2 ^ Round.bB q h) := fun i j =>
      curMats ⟨p * (R * R) + i.val * R + j.val, by
        have hi : i.val + 1 ≤ R := i.isLt
        have hm : (i.val + 1) * R ≤ R * R := Nat.mul_le_mul_right R hi
        have hj : j.val < R := j.isLt
        nlinarith only [hm, hj, hoff]⟩
    (nodeTC hq sd).Vᴴ *
      Sec2.Gmap (Sec2.nodeCol (grpLC hq h))
        ((2 : ℂ) • ((Round.alS q h : ℂ) •
          Sec5.asm (fun c : Sec5.Cell (Round.shp q) h =>
            matToIx hq (Nat.le_of_lt hh) (C_grid c.1 c.2).toMat))) *
      (nodeTC hq sd).W =
    Round.blk (Round.gS q) (Round.alS q) (h + 1)
      (basesTC hq (h + 1) (streeAt seeds (h + 1) d (by omega) pFin))
      (nodeTgtAt hq seeds A_ix d (h + 1) (by omega) pFin)
      (omAt ωs (h + 1) d (by omega) pFin) := by
  intro d R pFin sd C_grid
  refine congrArg (fun X : Sec5.Cell (Round.shp q) h → Sec5.Mat (Round.shp q) h =>
      (nodeTC hq sd).Vᴴ *
        Sec2.Gmap (Sec2.nodeCol (grpLC hq h))
          ((2 : ℂ) • ((Round.alS q h : ℂ) • Sec5.asm X)) *
        (nodeTC hq sd).W) (funext fun ⟨i, j⟩ => ?_)
  dsimp only [C_grid]
  rw [hCur _]
  have hsub_eq : Depth.kk q + 1 - h = d + 1 := by dsimp only [d]; omega
  have hstep_blk : ∀ (d1 : ℕ) (hd1 : d1 = d + 1) (hdh1 : d1 + h = Depth.kk q + 1)
      (hidx : p * (R * R) + i.val * R + j.val < nodeCnt q d1),
      Round.blk (Round.gS q) (Round.alS q) h
        (basesTC hq h (streeAt seeds h d1 hdh1 ⟨p * (R * R) + i.val * R + j.val, hidx⟩))
        (nodeTgtAt hq seeds A_ix d1 h hdh1 ⟨p * (R * R) + i.val * R + j.val, hidx⟩)
        (omAt ωs h d1 hdh1 ⟨p * (R * R) + i.val * R + j.val, hidx⟩) =
      Round.blk (Round.gS q) (Round.alS q) h
        (basesTC hq h (streeAt seeds h (d + 1) (by omega)
          ⟨childIdx q h pFin.val i.val j.val, childIdx_lt (by omega) pFin i j⟩))
        (Round.tgt (Round.alS q) (nodeTC hq sd)
          (nodeTgtAt hq seeds A_ix d (h + 1) (by omega) pFin) (i, j))
        (omAt ωs h (d + 1) (by omega)
          ⟨childIdx q h pFin.val i.val j.val, childIdx_lt (by omega) pFin i j⟩) := by
    intro d1 hd1; subst hd1; intro hdh1 hidx
    rw [← nodeTgtAt_child hq seeds A_ix (show d + (h + 1) = Depth.kk q + 1 by omega) pFin i j]
    rfl
  exact hstep_blk (Depth.kk q + 1 - h) hsub_eq (by omega) _

private lemma progEvalBottomUp_nodeStep_spec {q : ℕ} (hq : 4095 ≤ q)
    (schedReg irredTblReg seedsReg base : ℕ)
    (seeds : SeedLevels q) (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1))
    (ωs : Fin (nodeCnt q (Depth.kk q + 1)) → (Sec5.LQ (Round.shp q) → Bool))
    (hs_out : OutBlock schedReg base 94) (hi_out : OutBlock irredTblReg base 94)
    (hsd_out : OutBlock seedsReg base 94)
    (h : ℕ) (hh : h < Depth.kk q + 1)
    (curMats : Fin (nodeCnt q (Depth.kk q + 1 - h)) → DyadicMat (2 ^ Round.bB q h))
    (hCur : ∀ idx : Fin (nodeCnt q (Depth.kk q + 1 - h)),
      matToIx hq (Nat.le_of_lt hh) (curMats idx).toMat =
        Round.blk (Round.gS q) (Round.alS q) h
          (basesTC hq h (streeAt seeds h (Depth.kk q + 1 - h) (by omega) idx))
          (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - h) h (by omega) idx)
          (omAt ωs h (Depth.kk q + 1 - h) (by omega) idx) ∧
      ‖(curMats idx).toMat‖ ≤ 1 ∧
      (∀ r c, (curMats idx r c).e = botExp q h) ∧
      (curMats idx).maxBitLen ≤ botExp q h + 2)
    (p : ℕ) (hp : p < nodeCnt q (Depth.kk q - h)) :
    DetSpec (buNodeBody base)
      (fun e => buInnerInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h hh curMats p e ∧
        e (base + 19) = valOfNat p ∧ e (base + 16) = valOfNat (nodeCnt q (Depth.kk q - h)))
      (fun _ e' => buInnerInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h hh curMats (p + 1) e')
      (fun _ => buBNode q) := by
  let rEH := base + 3; let rCurDescs := base + 4; let rCurMats := base + 5
  let rSeedLvl := base + 8; let rQH := base + 9; let rHc := base + 10; let rJc := base + 11
  let rR := base + 12; let rN := base + 13; let rIrred := base + 14
  let rRR := base + 15; let rNextDescs := base + 17; let rNextMats := base + 18; let rP := base + 19
  let rSd := base + 20; let rS1 := base + 21; let rS2 := base + 22
  let rOff := base + 23; let rDesc := base + 24
  let rV := base + 25; let rW := base + 26; let rOutM := base + 27
  let sub := base + 28
  let d := Depth.kk q - h
  let M := nodeCnt q d
  let Lc := nodeCnt q (Depth.kk q + 1 - h)
  let N := 2 ^ q
  let qH := Round.uB q h + Round.bB q h
  let R := (Round.shp q).R h
  let Nh := 2 ^ Round.bB q h
  let B_seedL := 700 * (N + 1) ^ 2 * (q + 1) ^ 3
  let B_d := (95 + 5 * q) * (N + 1) ^ 2
  let B_m := 5 * (N + 1) ^ 2 * (botExpMax q + 12)
  have hne : ∀ reg, OutBlock reg base 94 → ∀ r, InBlock r base 94 → reg ≠ r :=
    fun _ ho _ hr => outBlock_ne_inBlock ho hr
  have hLc_eq : Lc = M * (R * R) := by
    have hsub1 : Depth.kk q + 1 - h = d + 1 := by dsimp only [d]; omega
    have hsub2 : Depth.kk q - d = h := by dsimp only [d]; omega
    change nodeCnt q (Depth.kk q + 1 - h) = nodeCnt q d * (R * R)
    rw [hsub1]
    show nodeCnt q d * ((Round.shp q).R (Depth.kk q - d) * (Round.shp q).R (Depth.kk q - d)) =
      nodeCnt q d * (R * R)
    rw [hsub2]
  have hoff : p * (R * R) + R * R ≤ Lc := by
    rw [hLc_eq]
    have hp1 : p + 1 ≤ M := hp
    have := Nat.mul_le_mul_right (R * R) hp1
    nlinarith only [this]
  have hM_le : M ≤ N * N := by dsimp only [M, N]; rw [← sq]; exact nodeCnt_le_sq hq (by omega)
  have hLc_le : Lc ≤ N * N := by dsimp only [Lc, N]; rw [← sq]; exact nodeCnt_le_sq hq (by omega)
  have hqH_pos : 1 ≤ qH := Nat.pos_of_ne_zero (Round.qW_ne_zero hq hh)
  have hqH_le : qH ≤ q := uB_add_bB_le_l hq hh
  have hd_eq : Depth.kk q - h = d := rfl
  let pFin : Fin M := ⟨p, hp⟩
  let sd : Round.SeedPair (polyWalshFamC q) h := seeds ⟨h, hh⟩ ⟨p, by rw [hd_eq]; exact hp⟩
  let s1 := sd.1; let s2 := sd.2
  let s1' : Bits (Fin (Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) qH)) :=
    cast (by rw [polyWalshFamC_r hq h]) s1
  let s2' : Bits (Fin (Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) qH)) :=
    cast (by rw [polyWalshFamC_r hq h]) s2
  let V0 := polyWalshDyadicMat qH (Round.tW q) s1'
  let W0 := polyWalshDyadicMat qH (Round.tW q) s2'
  have hdim_rn : 2 ^ qH = R * Nh := by show 2 ^ (Round.uB q h + Round.bB q h) = 2 ^ Round.uB q h * 2 ^ Round.bB q h; rw [pow_add]
  have hdim_b1 : R * Nh = 2 ^ Round.bB q (h + 1) := by rw [← hdim_rn]; exact congrArg (2 ^ ·) (bB_succ hq hh)
  let V : DyadicMat (R * Nh) := Matrix.reindex (finCongr hdim_rn) (finCongr hdim_rn) V0
  let W : DyadicMat (R * Nh) := Matrix.reindex (finCongr hdim_rn) (finCongr hdim_rn) W0
  obtain ⟨_, hV_u, hV0_e, _, hV0_ix⟩ := polyWalshDyadicMat_bridge hq hh s1
  obtain ⟨_, hW_u, hW0_e, _, hW0_ix⟩ := polyWalshDyadicMat_bridge hq hh s2
  let descOf : Fin M → Round.FDesc (polyWalshFamC q) (h + 1) := fun idx =>
    genDC hq (Round.gS q) (h + 1) (streeAt seeds (h + 1) d (by omega) idx)
      (nodeTgtAt hq seeds A_ix d (h + 1) (by omega) idx)
      (omAt ωs (h + 1) d (by omega) idx)
  let curDescOf : Fin Lc → Round.FDesc (polyWalshFamC q) h := fun idx =>
    genDC hq (Round.gS q) h (streeAt seeds h (Depth.kk q + 1 - h) (by omega) idx)
      (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - h) h (by omega) idx)
      (omAt ωs h (Depth.kk q + 1 - h) (by omega) idx)
  -- Fixed context preserved across all 10 steps (registers `< base + 17` plus `rP = base + 19`)
  let Ctx : (ℕ → Val) → Prop := fun e =>
    buFix q schedReg irredTblReg seedsReg base seeds e ∧
    e rEH = valOfNat (botExp q h) ∧
    e rCurDescs = valOfFinVec (valOfFDesc h) curDescOf ∧
    e rCurMats = valOfFinVec valOfDyadicMat curMats ∧
    e rSeedLvl = btLevelVal seeds ⟨d, by omega⟩ ∧
    e rQH = valOfNat qH ∧ e rHc = valOfNat (Round.hcL q h) ∧
    e rJc = valOfNat (Round.jcL q h) ∧ e rR = valOfNat R ∧ e rN = valOfNat Nh ∧
    e rIrred = valOfNat (CompilerMath.minIrredMask qH) ∧ e rRR = valOfNat (R * R)
  have hCtx_set : ∀ e r, InBlock r base 94 → base + 17 ≤ r → ∀ v, Ctx e → Ctx (envSet e r v) := by
    intro e r hr hge v ⟨⟨f1, f2, f3, f4, f5, f6⟩, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩
    exact ⟨⟨by rw [envSet_ne _ (hne _ hs_out _ hr), f1],
      by rw [envSet_ne _ (hne _ hi_out _ hr), f2],
      by rw [envSet_ne _ (hne _ hsd_out _ hr), f3],
      by rw [envSet_ne _ (by omega), f4], by rw [envSet_ne _ (by omega), f5],
      by rw [envSet_ne _ (by omega), f6]⟩,
      by rw [envSet_ne _ (by omega), c1], by rw [envSet_ne _ (by omega), c2],
      by rw [envSet_ne _ (by omega), c3], by rw [envSet_ne _ (by omega), c4],
      by rw [envSet_ne _ (by omega), c5], by rw [envSet_ne _ (by omega), c6],
      by rw [envSet_ne _ (by omega), c7], by rw [envSet_ne _ (by omega), c8],
      by rw [envSet_ne _ (by omega), c9], by rw [envSet_ne _ (by omega), c10],
      by rw [envSet_ne _ (by omega), c11]⟩
  have hCtx_sub : ∀ {s : DetProg} (hm : ∀ r ∈ s.mods, InBlock r base 94 ∧ base + 17 ≤ r),
      ∀ e e', Ctx e → (∀ r ∉ s.mods, e' r = e r) → Ctx e' := by
    intro s hm e e' ⟨⟨f1, f2, f3, f4, f5, f6⟩, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ hfr
    have hno : ∀ r, ¬ (InBlock r base 94 ∧ base + 17 ≤ r) → r ∉ s.mods :=
      fun r h1 h2 => h1 (hm r h2)
    exact ⟨⟨by rw [hfr _ (hno _ (fun h => hne _ hs_out _ h.1 rfl)), f1],
      by rw [hfr _ (hno _ (fun h => hne _ hi_out _ h.1 rfl)), f2],
      by rw [hfr _ (hno _ (fun h => hne _ hsd_out _ h.1 rfl)), f3],
      by rw [hfr _ (hno _ (by omega)), f4], by rw [hfr _ (hno _ (by omega)), f5],
      by rw [hfr _ (hno _ (by omega)), f6]⟩,
      by rw [hfr _ (hno _ (by omega)), c1], by rw [hfr _ (hno _ (by omega)), c2],
      by rw [hfr _ (hno _ (by omega)), c3], by rw [hfr _ (hno _ (by omega)), c4],
      by rw [hfr _ (hno _ (by omega)), c5], by rw [hfr _ (hno _ (by omega)), c6],
      by rw [hfr _ (hno _ (by omega)), c7], by rw [hfr _ (hno _ (by omega)), c8],
      by rw [hfr _ (hno _ (by omega)), c9], by rw [hfr _ (hno _ (by omega)), c10],
      by rw [hfr _ (hno _ (by omega)), c11]⟩
  have hs1_bl : (valOfBits s1).bitLen ≤ 300 * (q + 1) ^ 3 := by
    have h1 := bitLen_valOfBits_le s1
    have h2 : (polyWalshFamC q).r h ≤ 68 * (q + 1) ^ 3 := polyWalshFamC_r_le hq hh
    have hq1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith only [h1, h2, hq1]
  have hs2_bl : (valOfBits s2).bitLen ≤ 300 * (q + 1) ^ 3 := by
    have h1 := bitLen_valOfBits_le s2
    have h2 : (polyWalshFamC q).r h ≤ 68 * (q + 1) ^ 3 := polyWalshFamC_r_le hq hh
    have hq1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith only [h1, h2, hq1]
  have hPair_bl : (valOfPair (valOfBits s1) (valOfBits s2)).bitLen ≤ 610 * (q + 1) ^ 3 := by
    have hq1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    simp only [valOfPair, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    nlinarith only [hs1_bl, hs2_bl, hq1]
  have hSL_bl : (btLevelVal seeds ⟨d, by omega⟩).bitLen ≤ B_seedL := by
    have hlv := bt_level_bl hq seeds ⟨d, by omega⟩ M le_rfl
    dsimp only at hlv
    have hp_lv : partialRow (fun idx : Fin M =>
        valOfPair (valOfBits (seeds ⟨Depth.kk q - d, by omega⟩
          ⟨idx.val, by rw [show Depth.kk q - (Depth.kk q - d) = d by omega]; exact idx.isLt⟩).1)
          (valOfBits (seeds ⟨Depth.kk q - d, by omega⟩
            ⟨idx.val, by rw [show Depth.kk q - (Depth.kk q - d) = d by omega]; exact idx.isLt⟩).2))
        M le_rfl = btLevelVal seeds ⟨d, by omega⟩ :=
      partialRow_valOfFinVec
        (fun s0 : Round.SeedPair (polyWalshFamC q) (Depth.kk q - d) => valOfPair (valOfBits s0.1) (valOfBits s0.2))
        (fun idx : Fin M => seeds ⟨Depth.kk q - d, by omega⟩
          ⟨idx.val, by rw [show Depth.kk q - (Depth.kk q - d) = d by omega]; exact idx.isLt⟩)
    rwa [hp_lv] at hlv
  have hCurD_bl : (valOfFinVec (valOfFDesc h) curDescOf).bitLen ≤ B_d := by
    have h1 := bu_descs_bl hq (Nat.le_of_lt hh) Lc le_rfl curDescOf
    have hp_d : partialRow (fun idx => valOfFDesc h (curDescOf idx)) Lc le_rfl =
        valOfFinVec (valOfFDesc h) curDescOf := partialRow_valOfFinVec (valOfFDesc h) curDescOf
    rwa [hp_d] at h1
  have hCurD_elem_bl : ∀ idx : Fin Lc, (valOfFDesc h (curDescOf idx)).bitLen ≤ B_d := fun idx => by
    have h1 := bitLen_valOfFDesc_le hq h (Nat.le_of_lt hh) (curDescOf idx)
    have hkk : Depth.kk q + 1 ≤ q + 1 := kk_succ_le q
    have h85 : 85 + 5 * h ≤ 95 + 5 * q := by omega
    have hb_le : 2 ^ Round.bB q h ≤ N + 1 := by
      have h2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (bB_le_l hq h)
      dsimp only [N]; omega
    exact le_trans h1 (Nat.mul_le_mul h85 (Nat.pow_le_pow_left hb_le 2))
  have hState_inv : ∀ (nextMats : Fin M → DyadicMat (2 ^ Round.bB q (h + 1))),
      (∀ idx : Fin M, idx.val < p →
        matToIx hq hh (nextMats idx).toMat =
          Round.blk (Round.gS q) (Round.alS q) (h + 1)
            (basesTC hq (h + 1) (streeAt seeds (h + 1) d (by omega) idx))
            (nodeTgtAt hq seeds A_ix d (h + 1) (by omega) idx)
            (omAt ωs (h + 1) d (by omega) idx) ∧
        ‖(nextMats idx).toMat‖ ≤ 1 ∧ (∀ r c, (nextMats idx r c).e = botExp q (h + 1)) ∧
        (nextMats idx).maxBitLen ≤ botExp q (h + 1) + 2) →
      (partialRow (fun idx => valOfFDesc (h + 1) (descOf idx)) p (le_of_lt hp)).bitLen ≤ B_d ∧
      (valOfFDesc (h + 1) (descOf pFin)).bitLen ≤ B_d := by
    intro _ _
    have hsub_d : Depth.kk q + 1 - (h + 1) = Depth.kk q - h := by omega
    have h1 : (partialRow (fun idx : Fin M => valOfFDesc (h + 1) (descOf idx)) p (le_of_lt hp)).bitLen ≤ B_d := by
      let ds' : Fin (nodeCnt q (Depth.kk q + 1 - (h + 1))) → Round.FDesc (polyWalshFamC q) (h + 1) :=
        fun idx => descOf ⟨idx.val, by dsimp only [M, d]; rw [← hsub_d]; exact idx.isLt⟩
      have hbu := bu_descs_bl hq hh p (by rw [hsub_d]; exact le_of_lt hp) ds'
      have heq : partialRow (fun idx => valOfFDesc (h + 1) (ds' idx)) p (by rw [hsub_d]; exact le_of_lt hp) =
          partialRow (fun idx => valOfFDesc (h + 1) (descOf idx)) p (le_of_lt hp) := by
        unfold partialRow; apply congrArg Val.arr; apply List.ext_getElem
        · simp
        · intro j hj1 hj2; simp only [List.getElem_ofFn]; rfl
      rwa [heq] at hbu
    have h2 : (valOfFDesc (h + 1) (descOf pFin)).bitLen ≤ B_d := by
      have hf := bitLen_valOfFDesc_le hq (h + 1) hh (descOf pFin)
      have hkk : Depth.kk q + 1 ≤ q + 1 := kk_succ_le q
      have h85 : 85 + 5 * (h + 1) ≤ 95 + 5 * q := by omega
      have hb_le : 2 ^ Round.bB q (h + 1) ≤ N + 1 := by
        have h3 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (bB_le_l hq (h + 1))
        dsimp only [N]; omega
      exact le_trans hf (Nat.mul_le_mul h85 (Nat.pow_le_pow_left hb_le 2))
    exact ⟨h1, h2⟩
  -- Build the 10-step `DetSpec` chain cleanly
  let Hold : (ℕ → Val) → Prop := fun e =>
    Ctx e ∧ ∃ nextMats : Fin M → DyadicMat (2 ^ Round.bB q (h + 1)),
      e rNextDescs = partialRow (fun idx => valOfFDesc (h + 1) (descOf idx)) p (le_of_lt hp) ∧
      e rNextMats = partialRow (fun idx => valOfDyadicMat (nextMats idx)) p (le_of_lt hp) ∧
      (∀ idx : Fin M, idx.val < p →
        matToIx hq hh (nextMats idx).toMat =
          Round.blk (Round.gS q) (Round.alS q) (h + 1)
            (basesTC hq (h + 1) (streeAt seeds (h + 1) d (by omega) idx))
            (nodeTgtAt hq seeds A_ix d (h + 1) (by omega) idx)
            (omAt ωs (h + 1) d (by omega) idx) ∧
        ‖(nextMats idx).toMat‖ ≤ 1 ∧ (∀ r c, (nextMats idx r c).e = botExp q (h + 1)) ∧
        (nextMats idx).maxBitLen ≤ botExp q (h + 1) + 2)
  have hHold_set : ∀ e r, InBlock r base 94 → base + 19 ≤ r → ∀ v, Hold e → Hold (envSet e r v) := by
    intro e r hr hge v ⟨hC, nm, h1, h2, h3⟩
    exact ⟨hCtx_set e r hr (by omega) v hC, nm,
      by rw [envSet_ne _ (by omega), h1], by rw [envSet_ne _ (by omega), h2], h3⟩
  let HoldD : (ℕ → Val) → Prop := fun e =>
    Ctx e ∧ ∃ nextMats : Fin M → DyadicMat (2 ^ Round.bB q (h + 1)),
      e rNextDescs = partialRow (fun idx => valOfFDesc (h + 1) (descOf idx)) (p + 1) hp ∧
      e rNextMats = partialRow (fun idx => valOfDyadicMat (nextMats idx)) p (le_of_lt hp) ∧
      (∀ idx : Fin M, idx.val < p →
        matToIx hq hh (nextMats idx).toMat =
          Round.blk (Round.gS q) (Round.alS q) (h + 1)
            (basesTC hq (h + 1) (streeAt seeds (h + 1) d (by omega) idx))
            (nodeTgtAt hq seeds A_ix d (h + 1) (by omega) idx)
            (omAt ωs (h + 1) d (by omega) idx) ∧
        ‖(nextMats idx).toMat‖ ≤ 1 ∧ (∀ r c, (nextMats idx r c).e = botExp q (h + 1)) ∧
        (nextMats idx).maxBitLen ≤ botExp q (h + 1) + 2)
  have hHoldD_sub : ∀ {s : DetProg} (hm : ∀ r ∈ s.mods, InBlock r base 94 ∧ base + 20 ≤ r),
      ∀ e e', HoldD e → (∀ r ∉ s.mods, e' r = e r) → HoldD e' := by
    intro s hm e e' ⟨hC, nm, h1, h2, h3⟩ hfr
    refine ⟨hCtx_sub (fun r hr => ⟨(hm r hr).1, by have := (hm r hr).2; omega⟩) e e' hC hfr, nm,
      by rw [hfr rNextDescs (fun hr => by have := (hm _ hr).2; omega), h1],
      by rw [hfr rNextMats (fun hr => by have := (hm _ hr).2; omega), h2], h3⟩
  unfold buNodeBody buBNode
  dsimp only
  -- Step 1: rSd := get rSeedLvl rP
  refine detSpec_step_assign (B₁ := 2 * B_seedL + 2 * (N * N) + 6)
    (Mid := fun e => Hold e ∧ e rP = valOfNat p ∧ e rSd = valOfPair (valOfBits s1) (valOfBits s2)) ?_ ?_
  · intro e ⟨hI, hPe, _⟩
    rcases hI with ⟨hF, hEH, hCD, hCM, hSL, hQH, hHc, hJc, hR, hN, hIr, hRR, _, nm, hND, hNM, hNok⟩
    have hHold0 : Hold e := ⟨⟨hF, hEH, hCD, hCM, hSL, hQH, hHc, hJc, hR, hN, hIr, hRR⟩, nm, hND, hNM, hNok⟩
    have hSL_eq : e rSeedLvl = valOfFinVec (fun s0 : Round.SeedPair (polyWalshFamC q) h =>
        valOfPair (valOfBits s0.1) (valOfBits s0.2))
        (fun idx : Fin M => seeds ⟨h, hh⟩ ⟨idx.val, by rw [hd_eq]; exact idx.isLt⟩) := by
      rw [hSL]; unfold btLevelVal
      have hkd : Depth.kk q - d = h := by dsimp only [d]; omega
      have hg : ∀ (h1 h2 : ℕ) (heq : h1 = h2) (hh1 : h1 < Depth.kk q + 1) (hh2 : h2 < Depth.kk q + 1)
          (h1d : Depth.kk q - h1 = d) (h2d : Depth.kk q - h2 = d),
          valOfFinVec (fun s0 : Round.SeedPair (polyWalshFamC q) h1 => valOfPair (valOfBits s0.1) (valOfBits s0.2))
            (fun idx : Fin M => seeds ⟨h1, hh1⟩ ⟨idx.val, by rw [h1d]; exact idx.isLt⟩) =
          valOfFinVec (fun s0 : Round.SeedPair (polyWalshFamC q) h2 => valOfPair (valOfBits s0.1) (valOfBits s0.2))
            (fun idx : Fin M => seeds ⟨h2, hh2⟩ ⟨idx.val, by rw [h2d]; exact idx.isLt⟩) := by
        intro h1 h2 heq; subst heq; intros; rfl
      exact hg (Depth.kk q - d) h hkd (by omega) hh (by dsimp only [d]; omega) hd_eq
    obtain ⟨hv, hc⟩ := evalExpr_get_valOfFinVec _ _ e (.var rSeedLvl) (.var rP) hp hSL_eq hPe
    have hps : p.size ≤ N * N := le_trans (nat_size_le_self p) (le_trans (le_of_lt hp) hM_le)
    refine ⟨⟨hHold_set e rSd ⟨by omega, by omega⟩ (by omega) _ hHold0,
      by rw [envSet_ne _ (by omega), hPe], by rw [envSet_self, hv]⟩, ?_⟩
    rw [hc]
    have he1 : (evalExpr e (.var rSeedLvl)).2 = (btLevelVal seeds ⟨d, by omega⟩).bitLen := by
      dsimp only [evalExpr, rSeedLvl]; rw [hSL]
    have he2 : (evalExpr e (.var rP)).2 = p.size + 2 := by
      dsimp only [evalExpr, rP]; rw [hPe, bitLen_valOfNat]
    have hbl_eq : (valOfFinVec (fun s0 : Round.SeedPair (polyWalshFamC q) h => valOfPair (valOfBits s0.1) (valOfBits s0.2))
        (fun idx : Fin M => seeds ⟨h, hh⟩ ⟨idx.val, by rw [hd_eq]; exact idx.isLt⟩)).bitLen =
        (btLevelVal seeds ⟨d, by omega⟩).bitLen := by rw [← hSL_eq, hSL]
    rw [he1, he2, hbl_eq, bitLen_valOfNat]; omega
  -- Step 2: rS1 := get rSd 0
  · refine detSpec_step_assign (B₁ := 1300 * (q + 1) ^ 3)
      (Mid := fun e => Hold e ∧ e rP = valOfNat p ∧
        e rSd = valOfPair (valOfBits s1) (valOfBits s2) ∧ e rS1 = valOfBits s1) ?_ ?_
    · intro e ⟨hH, hPe, hSd⟩
      obtain ⟨hv, hc⟩ := evalExpr_get_arr e (.var rSd) (.const 0) [valOfBits s1, valOfBits s2] 0 hSd rfl
      refine ⟨⟨hHold_set e rS1 ⟨by omega, by omega⟩ (by omega) _ hH,
        by rw [envSet_ne _ (by omega), hPe], by rw [envSet_ne _ (by omega), hSd],
        by rw [envSet_self, hv]; rfl⟩, ?_⟩
      rw [hc]
      have he1 : (evalExpr e (.var rSd)).2 = (valOfPair (valOfBits s1) (valOfBits s2)).bitLen := by
        simp only [evalExpr, hSd]
      have he0 : (evalExpr e (.const 0)).2 = 2 := by simp only [evalExpr, Val.bitLen_int]; decide
      have hb0 : (valOfNat 0).bitLen = 2 := by simp only [valOfNat, Val.bitLen_int]; decide
      have hq1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      rw [he1, he0, hb0]; dsimp only [valOfPair] at hPair_bl ⊢; nlinarith only [hPair_bl, hq1]
    -- Step 3: rS2 := get rSd 1
    · refine detSpec_step_assign (B₁ := 1300 * (q + 1) ^ 3)
        (Mid := fun e => Hold e ∧ e rP = valOfNat p ∧ e rS1 = valOfBits s1 ∧ e rS2 = valOfBits s2) ?_ ?_
      · intro e ⟨hH, hPe, hSd, hS1⟩
        obtain ⟨hv, hc⟩ := evalExpr_get_arr e (.var rSd) (.const 1) [valOfBits s1, valOfBits s2] 1 hSd rfl
        refine ⟨⟨hHold_set e rS2 ⟨by omega, by omega⟩ (by omega) _ hH,
          by rw [envSet_ne _ (by omega), hPe], by rw [envSet_ne _ (by omega), hS1],
          by rw [envSet_self, hv]; rfl⟩, ?_⟩
        rw [hc]
        have he1 : (evalExpr e (.var rSd)).2 = (valOfPair (valOfBits s1) (valOfBits s2)).bitLen := by
          simp only [evalExpr, hSd]
        have he1c : (evalExpr e (.const 1)).2 = 3 := by simp only [evalExpr, Val.bitLen_int]; decide
        have hb1 : (valOfNat 1).bitLen = 3 := by simp only [valOfNat, Val.bitLen_int]; decide
        have hq1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
        rw [he1, he1c, hb1]; dsimp only [valOfPair] at hPair_bl ⊢; nlinarith only [hPair_bl, hq1]
      -- Step 4: rOff := rP * rRR
      · refine detSpec_step_assign (B₁ := 4 * ((N * N).size + 4) ^ 2 + 20)
          (Mid := fun e => Hold e ∧ e rS1 = valOfBits s1 ∧ e rS2 = valOfBits s2 ∧
            e rOff = valOfNat (p * (R * R))) ?_ ?_
        · intro e ⟨hH, hPe, hS1, hS2⟩
          obtain ⟨hv, hc⟩ := evalExpr_mul_nat e (.var rP) (.var rRR) p (R * R) hPe hH.1.2.2.2.2.2.2.2.2.2.2.2
          have hp_sz : p.size ≤ (N * N).size := nat_size_mono (le_trans (le_of_lt hp) hM_le)
          have hRR_le : R * R ≤ N * N := by
            have h1 : R ≤ N := by
              show 2 ^ Round.uB q h ≤ 2 ^ q
              exact Nat.pow_le_pow_right (by norm_num) (uB_le_l hq hh)
            nlinarith only [h1]
          have hRR_sz : (R * R).size ≤ (N * N).size := nat_size_mono hRR_le
          refine ⟨⟨hHold_set e rOff ⟨by omega, by omega⟩ (by omega) _ hH,
            by rw [envSet_ne _ (by omega), hS1], by rw [envSet_ne _ (by omega), hS2],
            by rw [envSet_self, hv]⟩, ?_⟩
          rw [hc]
          have he1 : (evalExpr e (.var rP)).2 = p.size + 2 := by simp only [evalExpr, hPe, bitLen_valOfNat]
          have he2 : (evalExpr e (.var rRR)).2 = (R * R).size + 2 := by
            simp only [evalExpr, hH.1.2.2.2.2.2.2.2.2.2.2.2, bitLen_valOfNat]
          rw [he1, he2, bitLen_valOfNat, bitLen_valOfNat]
          have hm1 : (p.size + 2) * ((R * R).size + 2) ≤ ((N * N).size + 4) ^ 2 := by
            have ha : p.size + 2 ≤ (N * N).size + 4 := by omega
            have hb : (R * R).size + 2 ≤ (N * N).size + 4 := by omega
            rw [sq]; exact Nat.mul_le_mul ha hb
          have hsq : (N * N).size + 4 ≤ ((N * N).size + 4) ^ 2 := Nat.le_self_pow (by decide) _
          nlinarith only [hm1, hsq, hp_sz, hRR_sz]
        -- Step 5: progPackNodeDesc rCurDescs rOff rR rS1 rS2 rDesc sub
        · have hCurD_eq : valOfFinVec (valOfFDesc h) curDescOf =
              valOfFinVec id (fun idx => valOfFDesc h (curDescOf idx)) := by
            unfold valOfFinVec valOfList; rw [List.map_ofFn, List.map_ofFn]; rfl
          have hPack_raw := progPackNodeDesc_spec rCurDescs rOff rR rS1 rS2 rDesc sub
            Lc R B_d B_d (300 * (q + 1) ^ 3) (fun idx => valOfFDesc h (curDescOf idx))
            (p * (R * R)) hoff (valOfBits s1) (valOfBits s2)
            (by rw [← hCurD_eq]; exact hCurD_bl)
            hCurD_elem_bl hs1_bl hs2_bl
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
            (Or.inl (by omega)) (Or.inl (by omega))
          have hPack_cost : costPackNodeDesc Lc R B_d B_d (300 * (q + 1) ^ 3) ≤ buCostPackUnif q := by
            unfold buCostPackUnif
            exact Finset.le_sup (f := fun h0 => costPackNodeDesc (nodeCnt q (Depth.kk q + 1 - h0))
              ((Round.shp q).R h0) ((95 + 5 * q) * (2 ^ q + 1) ^ 2) ((95 + 5 * q) * (2 ^ q + 1) ^ 2)
              (300 * (q + 1) ^ 3)) (Finset.mem_range.mpr hh)
          have hPack_eq : valOfTriple (valOfBits s1) (valOfBits s2)
              (valOfFinVec id (fun i : Fin R => valOfFinVec id (fun j : Fin R =>
                valOfFDesc h (curDescOf ⟨p * (R * R) + i.val * R + j.val, by
                  have hi : i.val + 1 ≤ R := i.isLt
                  have hm : (i.val + 1) * R ≤ R * R := Nat.mul_le_mul_right R hi
                  have hj : j.val < R := j.isLt
                  nlinarith only [hm, hj, hoff]⟩)))) = valOfFDesc (h + 1) (descOf pFin) := by
            simp only [valOfFDesc, descOf, genDC]
            congr 1; congr 1
            funext i
            unfold valOfFinVec valOfList
            apply congrArg Val.arr
            rw [List.map_ofFn, List.map_ofFn]
            apply congrArg List.ofFn; funext j
            dsimp only [Function.comp_apply, id_eq, curDescOf]
            have hsub_eq : Depth.kk q + 1 - h = d + 1 := by dsimp only [d]; omega
            have hstep_gen : ∀ (d1 : ℕ) (hd1 : d1 = d + 1) (hdh1 : d1 + h = Depth.kk q + 1)
                (hidx : p * (R * R) + i.val * R + j.val < nodeCnt q d1),
                genDC hq (Round.gS q) h (streeAt seeds h d1 hdh1 ⟨p * (R * R) + i.val * R + j.val, hidx⟩)
                  (nodeTgtAt hq seeds A_ix d1 h hdh1 ⟨p * (R * R) + i.val * R + j.val, hidx⟩)
                  (omAt ωs h d1 hdh1 ⟨p * (R * R) + i.val * R + j.val, hidx⟩) =
                genDC hq (Round.gS q) h ((streeAt seeds (h + 1) d (by omega) pFin).2 (i, j))
                  (Round.tgt (Round.alS q) (nodeTC hq (streeAt seeds (h + 1) d (by omega) pFin).1)
                    (nodeTgtAt hq seeds A_ix d (h + 1) (by omega) pFin) (i, j))
                  ((omAt ωs (h + 1) d (by omega) pFin) (i, j)) := by
              intro d1 hd1; subst hd1; intro hdh1 hidx
              have hnt := nodeTgtAt_child hq seeds A_ix (show d + (h + 1) = Depth.kk q + 1 by omega) pFin i j
              dsimp only [streeAt]; rw [← hnt]; rfl
            exact congrArg (valOfFDesc h) (hstep_gen (Depth.kk q + 1 - h) hsub_eq (by omega) _)
          have hPack := detSpec_weaken hPack_raw
            (fun e (hP : Hold e ∧ e rS1 = valOfBits s1 ∧ e rS2 = valOfBits s2 ∧ e rOff = valOfNat (p * (R * R))) =>
              ⟨by rw [hP.1.1.2.2.1]; unfold valOfFinVec valOfList; rw [List.map_ofFn, List.map_ofFn]; rfl,
               hP.2.2.2, hP.1.1.2.2.2.2.2.2.2.2.1, hP.2.1, hP.2.2.1⟩)
            (fun _ _ _ hp1 _ => hp1.trans hPack_eq) (fun _ _ => hPack_cost)
          refine detSpec_step hPack
            (Mid := fun e => Hold e ∧ e rS1 = valOfBits s1 ∧ e rS2 = valOfBits s2 ∧
              e rOff = valOfNat (p * (R * R)) ∧ e rDesc = valOfFDesc (h + 1) (descOf pFin)) ?_ ?_
          · intro e e₁ ⟨hH, hS1, hS2, hOff⟩ hD1 hfr
            have hnot : ∀ r, r ≠ rDesc → OutBlock r sub 7 →
                r ∉ (progPackNodeDesc rCurDescs rOff rR rS1 rS2 rDesc sub).mods := by
              intro r h1 h2 hm
              rcases progPackNodeDesc_mods _ _ _ _ _ _ _ r hm with rfl | hs
              · exact h1 rfl
              · exact outBlock_ne_inBlock h2 hs rfl
            refine ⟨⟨hCtx_sub (fun r hr => by
                rcases progPackNodeDesc_mods _ _ _ _ _ _ _ r hr with rfl | ⟨ha, hb⟩ <;>
                  exact ⟨⟨by omega, by omega⟩, by omega⟩) e e₁ hH.1 hfr,
              hH.2.choose,
              by rw [hfr rNextDescs (hnot rNextDescs (by omega) (Or.inl (by omega)))]; exact hH.2.choose_spec.1,
              by rw [hfr rNextMats (hnot rNextMats (by omega) (Or.inl (by omega)))]; exact hH.2.choose_spec.2.1,
              hH.2.choose_spec.2.2⟩,
              by rw [hfr rS1 (hnot rS1 (by omega) (Or.inl (by omega))), hS1],
              by rw [hfr rS2 (hnot rS2 (by omega) (Or.inl (by omega))), hS2],
              by rw [hfr rOff (hnot rOff (by omega) (Or.inl (by omega))), hOff], hD1⟩
          -- Step 6: rNextDescs := push rNextDescs rDesc
          · refine detSpec_step_assign (B₁ := 4 * B_d)
              (Mid := fun e => HoldD e ∧ e rS1 = valOfBits s1 ∧ e rS2 = valOfBits s2 ∧
                e rOff = valOfNat (p * (R * R))) ?_ ?_
            · intro e ⟨⟨hC, nm, hND, hNM, hNok⟩, hS1, hS2, hOff, hDesc⟩
              obtain ⟨hv, hc⟩ := evalExpr_push_partialRow (fun idx => valOfFDesc (h + 1) (descOf idx))
                hp e (.var rNextDescs) (.var rDesc) hND hDesc
              obtain ⟨hbl1, hbl2⟩ := hState_inv nm hNok
              refine ⟨⟨⟨hCtx_set e rNextDescs ⟨by omega, by omega⟩ (by omega) _ hC, nm,
                by rw [envSet_self, hv], by rw [envSet_ne _ (by omega), hNM], hNok⟩,
                by rw [envSet_ne _ (by omega), hS1], by rw [envSet_ne _ (by omega), hS2],
                by rw [envSet_ne _ (by omega), hOff]⟩, ?_⟩
              rw [hc]
              have he1 : (evalExpr e (.var rNextDescs)).2 =
                  (partialRow (fun idx => valOfFDesc (h + 1) (descOf idx)) p (le_of_lt hp)).bitLen := by
                simp only [evalExpr, hND]
              have he2 : (evalExpr e (.var rDesc)).2 = (valOfFDesc (h + 1) (descOf ⟨p, hp⟩)).bitLen := by
                simp only [evalExpr, hDesc]; rfl
              rw [he1, he2]; dsimp only [pFin] at hbl2; omega
            -- Step 7: progEvalPolyWalshFlat rQH rIrred rTW rS1 rV sub
            · have hs1_val : valOfBits s1 = valOfBits s1' := by
                have hg : ∀ {a b : ℕ} (hab : a = b) (x : Bits (Fin a)),
                    valOfBits x = valOfBits (cast (congrArg (fun n => Bits (Fin n)) hab) x) := by
                  intro a b hab; subst hab; intros; rfl
                exact hg (polyWalshFamC_r hq h) s1
              have hs2_val : valOfBits s2 = valOfBits s2' := by
                have hg : ∀ {a b : ℕ} (hab : a = b) (x : Bits (Fin a)),
                    valOfBits x = valOfBits (cast (congrArg (fun n => Bits (Fin n)) hab) x) := by
                  intro a b hab; subst hab; intros; rfl
                exact hg (polyWalshFamC_r hq h) s2
              have hPW1_cost : costEvalPolyWalshFlat qH (Round.tW q) ≤ costEvalPolyWalshFlat q (Round.tW q) := by
                unfold costEvalPolyWalshFlat costEvalPolyWalsh
                have h1 : (2 ^ qH) ^ 3 ≤ (2 ^ q) ^ 3 :=
                  Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hqH_le) 3
                have h2 : (qH + 2) ^ 3 ≤ (q + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
                have h3 : (qH + 2) ^ 2 ≤ (q + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
                have hm1 := Nat.mul_le_mul (Nat.mul_le_mul_right ((Round.tW q + 2) ^ 3)
                  (Nat.mul_le_mul_left 600000 h1)) h2
                have hm2 := Nat.mul_le_mul_left (6500 * (Round.tW q + 2) ^ 4) h3
                omega
              have hPW1 : DetSpec (progEvalPolyWalshFlat rQH rIrred (base + 2) rS1 rV sub)
                  (fun e => HoldD e ∧ e rS1 = valOfBits s1 ∧ e rS2 = valOfBits s2 ∧ e rOff = valOfNat (p * (R * R)))
                  (fun _ e' => e' rV = valOfDyadicMat V)
                  (fun _ => costEvalPolyWalshFlat q (Round.tW q)) :=
                detSpec_weaken (progEvalPolyWalshFlat_spec rQH rIrred (base + 2) rS1 rV sub
                  qH (Round.tW q) hqH_pos s1' (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
                (fun e hP =>
                  ⟨hP.1.1.2.2.2.2.2.1, hP.1.1.2.2.2.2.2.2.2.2.2.2.1, hP.1.1.1.2.2.2.2.2, by rw [hP.2.1, hs1_val]⟩)
                (fun _ _ _ hp1 _ => by rw [hp1]; exact (valOfDyadicMat_finCongr hdim_rn V0).symm)
                (fun _ _ => hPW1_cost)
              refine detSpec_step hPW1
                (Mid := fun e => HoldD e ∧ e rS2 = valOfBits s2 ∧ e rOff = valOfNat (p * (R * R)) ∧
                  e rV = valOfDyadicMat V) ?_ ?_
              · intro e e₁ ⟨hHD, _, hS2, hOff⟩ hV1 hfr
                have hnot : ∀ r, r ≠ rV → OutBlock r sub 48 →
                    r ∉ (progEvalPolyWalshFlat rQH rIrred (base + 2) rS1 rV sub).mods := by
                  intro r h1 h2 hm
                  rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r hm with rfl | hs
                  · exact h1 rfl
                  · exact outBlock_ne_inBlock h2 hs rfl
                exact ⟨hHoldD_sub (fun r hr => by
                    rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r hr with rfl | ⟨ha, hb⟩ <;>
                      exact ⟨⟨by omega, by omega⟩, by omega⟩) e e₁ hHD hfr,
                  by rw [hfr rS2 (hnot rS2 (by omega) (Or.inl (by omega))), hS2],
                  by rw [hfr rOff (hnot rOff (by omega) (Or.inl (by omega))), hOff], hV1⟩
              -- Step 8: progEvalPolyWalshFlat rQH rIrred rTW rS2 rW sub
              · have hPW2 : DetSpec (progEvalPolyWalshFlat rQH rIrred (base + 2) rS2 rW sub)
                    (fun e => HoldD e ∧ e rS2 = valOfBits s2 ∧ e rOff = valOfNat (p * (R * R)) ∧ e rV = valOfDyadicMat V)
                    (fun _ e' => e' rW = valOfDyadicMat W)
                    (fun _ => costEvalPolyWalshFlat q (Round.tW q)) :=
                  detSpec_weaken (progEvalPolyWalshFlat_spec rQH rIrred (base + 2) rS2 rW sub
                    qH (Round.tW q) hqH_pos s2' (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
                  (fun e hP =>
                    ⟨hP.1.1.2.2.2.2.2.1, hP.1.1.2.2.2.2.2.2.2.2.2.2.1, hP.1.1.1.2.2.2.2.2, by rw [hP.2.1, hs2_val]⟩)
                  (fun _ _ _ hp1 _ => by rw [hp1]; exact (valOfDyadicMat_finCongr hdim_rn W0).symm)
                  (fun _ _ => hPW1_cost)
                refine detSpec_step hPW2
                  (Mid := fun e => HoldD e ∧ e rOff = valOfNat (p * (R * R)) ∧
                    e rV = valOfDyadicMat V ∧ e rW = valOfDyadicMat W) ?_ ?_
                · intro e e₁ ⟨hHD, _, hOff, hV1⟩ hW1 hfr
                  have hnot : ∀ r, r ≠ rW → OutBlock r sub 48 →
                      r ∉ (progEvalPolyWalshFlat rQH rIrred (base + 2) rS2 rW sub).mods := by
                    intro r h1 h2 hm
                    rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r hm with rfl | hs
                    · exact h1 rfl
                    · exact outBlock_ne_inBlock h2 hs rfl
                  exact ⟨hHoldD_sub (fun r hr => by
                      rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r hr with rfl | ⟨ha, hb⟩ <;>
                        exact ⟨⟨by omega, by omega⟩, by omega⟩) e e₁ hHD hfr,
                    by rw [hfr rOff (hnot rOff (by omega) (Or.inl (by omega))), hOff],
                    by rw [hfr rV (hnot rV (by omega) (Or.inl (by omega))), hV1], hW1⟩
                -- Step 9: progEvalNode4Scale rCurMats rOff rR rN rHc rJc rV rW rEH rOutM sub
                · have hN4_raw := progEvalNode4Scale_spec hq hh rCurMats rOff rR rN rHc rJc rV rW rEH rOutM sub
                    Lc curMats (p * (R * R)) hoff V W hV_u hW_u
                    (fun r c => hV0_e _ _) (fun r c => hW0_e _ _)
                    (fun idx r c => (hCur idx).2.2.1 r c) (fun idx => (hCur idx).2.1)
                    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
                    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
                    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
                  have hN4_cost : costEvalNode4Scale Lc R Nh (Round.hcL q h) (Round.jcL q h) (botExp q h)
                      (botExp q h + 2) (4 * Round.tW q * qH + 2) (4 * Round.tW q * qH + 2)
                      (2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) + 2) ≤ buCostNode4Unif q := by
                    unfold buCostNode4Unif
                    exact Finset.le_sup (f := fun h0 => costEvalNode4Scale (nodeCnt q (Depth.kk q + 1 - h0))
                      ((Round.shp q).R h0) (2 ^ Round.bB q h0) (Round.hcL q h0) (Round.jcL q h0) (botExp q h0)
                      (botExp q h0 + 2) (4 * Round.tW q * (Round.uB q h0 + Round.bB q h0) + 2)
                      (4 * Round.tW q * (Round.uB q h0 + Round.bB q h0) + 2)
                      (2 ^ Round.hcL q h0 * (3 * (botExp q h0 + Round.jcL q h0 + 1) + 1) + 2))
                      (Finset.mem_range.mpr hh)
                  let C_grid : Fin R → Fin R → DyadicMat Nh := fun i j =>
                    curMats ⟨p * (R * R) + i.val * R + j.val, by
                      have hi : i.val + 1 ≤ R := i.isLt
                      have hm : (i.val + 1) * R ≤ R * R := Nat.mul_le_mul_right R hi
                      have hj : j.val < R := j.isLt
                      nlinarith only [hm, hj, hoff]⟩
                  let out0 := nodeBlkD ((Round.shp q).hR h) (Round.hcL q h) (Round.jcL q h) V W C_grid (botExp q h)
                  let out' : DyadicMat (2 ^ Round.bB q (h + 1)) :=
                    Matrix.reindex (finCongr hdim_b1) (finCongr hdim_b1) out0
                  have hN4 := detSpec_weaken hN4_raw
                    (fun e (hP : HoldD e ∧ e rOff = valOfNat (p * (R * R)) ∧ e rV = valOfDyadicMat V ∧ e rW = valOfDyadicMat W) =>
                      ⟨hP.1.1.2.2.2.1, hP.2.1, hP.1.1.2.2.2.2.2.2.2.2.1, hP.1.1.2.2.2.2.2.2.2.2.2.1,
                       hP.1.1.2.2.2.2.2.2.1, hP.1.1.2.2.2.2.2.2.2.1, hP.2.2.1, hP.2.2.2, hP.1.1.2.1⟩)
                    (fun _ _ _ hp1 _ => hp1) (fun _ _ => hN4_cost)
                  refine detSpec_step hN4
                    (Mid := fun e => HoldD e ∧ e rOutM = valOfDyadicMat out' ∧
                      matToIx hq hh out'.toMat =
                        Round.blk (Round.gS q) (Round.alS q) (h + 1)
                          (basesTC hq (h + 1) (streeAt seeds (h + 1) d (by omega) pFin))
                          (nodeTgtAt hq seeds A_ix d (h + 1) (by omega) pFin)
                          (omAt ωs (h + 1) d (by omega) pFin) ∧
                      ‖out'.toMat‖ ≤ 1 ∧ (∀ r c, (out' r c).e = botExp q (h + 1)) ∧
                      out'.maxBitLen ≤ botExp q (h + 1) + 2) ?_ ?_
                  · intro e e₁ ⟨hHD, _, _, _⟩ ⟨hOut, hBlk, hNorm, hExp, hMb⟩ hfr
                    have hV'_eq : matToIx hq hh (DyadicMat.toMat (Matrix.reindex (finCongr hdim_b1) (finCongr hdim_b1) V)) =
                        (nodeTC hq sd).V := by
                      have hre : DyadicMat.toMat (Matrix.reindex (finCongr hdim_b1) (finCongr hdim_b1) V) =
                          Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_succ hq hh)))
                            (finCongr (congrArg (2 ^ ·) (bB_succ hq hh))) V0.toMat := by
                        ext r c; simp [V, DyadicMat.toMat, Matrix.reindex_apply]
                      rw [hre, hV0_ix]; rfl
                    have hW'_eq : matToIx hq hh (DyadicMat.toMat (Matrix.reindex (finCongr hdim_b1) (finCongr hdim_b1) W)) =
                        (nodeTC hq sd).W := by
                      have hre : DyadicMat.toMat (Matrix.reindex (finCongr hdim_b1) (finCongr hdim_b1) W) =
                          Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_succ hq hh)))
                            (finCongr (congrArg (2 ^ ·) (bB_succ hq hh))) W0.toMat := by
                        ext r c; simp [W, DyadicMat.toMat, Matrix.reindex_apply]
                      rw [hre, hW0_ix]; rfl
                    have hBlk_eq : matToIx hq hh out'.toMat =
                        Round.blk (Round.gS q) (Round.alS q) (h + 1)
                          (basesTC hq (h + 1) (streeAt seeds (h + 1) d (by omega) pFin))
                          (nodeTgtAt hq seeds A_ix d (h + 1) (by omega) pFin)
                          (omAt ωs (h + 1) d (by omega) pFin) := by
                      rw [hBlk, hV'_eq, hW'_eq]
                      exact bu_node_blk_step hq seeds A_ix ωs h hh curMats (fun idx => (hCur idx).1) p hp hoff
                    have hNorm' : ‖out'.toMat‖ ≤ 1 := by
                      have hre : ‖out'.toMat‖ = ‖out0.toMat‖ := by
                        change ‖Matrix.reindex (finCongr hdim_b1) (finCongr hdim_b1) out0.toMat‖ = ‖out0.toMat‖
                        exact Round.normB_reindex _ _
                      rw [hre]; exact hNorm
                    have hMb' : out'.maxBitLen ≤ botExp q (h + 1) + 2 := by
                      have hg : ∀ {a c : ℕ} (hac : a = c) (Y : DyadicMat a),
                          DyadicMat.maxBitLen (Matrix.reindex (finCongr hac) (finCongr hac) Y) = Y.maxBitLen := by
                        intro a c hac; subst hac; intros; rfl
                      rw [hg hdim_b1 out0]; exact hMb
                    refine ⟨hHoldD_sub (fun r hr => by
                        rcases progEvalNode4Scale_mods _ _ _ _ _ _ _ _ _ _ _ r hr with rfl | ⟨ha, hb⟩ <;>
                          exact ⟨⟨by omega, by omega⟩, by omega⟩) e e₁ hHD hfr,
                      by rw [hOut]; exact (valOfDyadicMat_finCongr hdim_b1 out0).symm,
                      hBlk_eq, hNorm', fun r c => hExp _ _, hMb'⟩
                  -- Step 10: rNextMats := push rNextMats rOutM
                  · refine detSpec_last_assign (B := 4 * B_m) ?_
                    intro e ⟨⟨hC, nm, hND, hNM, hNok⟩, hOutM, hBlk, hNorm', hExp', hMb'⟩
                    let nm' : Fin M → DyadicMat (2 ^ Round.bB q (h + 1)) := fun idx =>
                      if idx.val = p then out' else nm idx
                    have hNM_eq : partialRow (fun idx => valOfDyadicMat (nm idx)) p (le_of_lt hp) =
                        partialRow (fun idx => valOfDyadicMat (nm' idx)) p (le_of_lt hp) :=
                      partialRow_congr _ _ p (le_of_lt hp) (fun idx hlt => by
                        dsimp only [nm']; rw [if_neg (by omega)])
                    have hnm'_p : nm' pFin = out' := by simp [nm', pFin]
                    rw [hNM_eq] at hNM; rw [← hnm'_p] at hOutM
                    obtain ⟨hv, hc⟩ := evalExpr_push_partialRow (fun idx => valOfDyadicMat (nm' idx))
                      hp e (.var rNextMats) (.var rOutM) hNM hOutM
                    have hsub_d : Depth.kk q + 1 - (h + 1) = d := by dsimp only [d]; omega
                    have hbl1 : (partialRow (fun idx => valOfDyadicMat (nm' idx)) p (le_of_lt hp)).bitLen ≤ B_m := by
                      let nm0 : Fin (nodeCnt q (Depth.kk q + 1 - (h + 1))) → DyadicMat (2 ^ Round.bB q (h + 1)) :=
                        fun idx => if hlt : idx.val < p then nm' ⟨idx.val, by dsimp only [M]; rw [← hsub_d]; exact idx.isLt⟩ else out'
                      have hbu := bu_mats_bl hq hh p (by rw [hsub_d]; exact le_of_lt hp) nm0 (fun idx => by
                        dsimp only [nm0]; split_ifs with hlt
                        · dsimp only [nm']; rw [if_neg (by omega)]; exact (hNok ⟨idx.val, by dsimp only [M]; rw [← hsub_d]; exact idx.isLt⟩ hlt).2.2.2
                        · exact hMb')
                      have heq : partialRow (fun idx => valOfDyadicMat (nm0 idx)) p (by rw [hsub_d]; exact le_of_lt hp) =
                          partialRow (fun idx => valOfDyadicMat (nm' idx)) p (le_of_lt hp) := by
                        unfold partialRow; apply congrArg Val.arr; apply List.ext_getElem
                        · simp
                        · intro j hj1 hj2; simp only [List.length_ofFn] at hj1
                          simp only [List.getElem_ofFn, nm0, dif_pos hj1]
                      rwa [heq] at hbu
                    have hbl2 : (valOfDyadicMat (nm' pFin)).bitLen ≤ B_m := by
                      rw [hnm'_p]
                      have hemax : botExp q (h + 1) ≤ botExpMax q := botExp_le_botExpMax hq hh
                      have h1 := bitLen_valOfDyadicMat_le_poly out' (b := botExpMax q + 2) (le_trans hMb' (by omega))
                      have hb_le : 2 ^ Round.bB q (h + 1) ≤ N :=
                        Nat.pow_le_pow_right (by norm_num) (bB_le_l hq (h + 1))
                      have h2 := Nat.mul_le_mul_right (botExpMax q + 2 + 10)
                        (Nat.pow_le_pow_left (show 2 ^ Round.bB q (h + 1) + 1 ≤ N + 1 by omega) 2)
                      have h1' : (valOfDyadicMat out').bitLen ≤ 4 * (N + 1) ^ 2 * (botExpMax q + 12) :=
                        le_trans h1 (by dsimp only [N] at h2 ⊢; nlinarith only [h2])
                      dsimp only [B_m, N] at h1' ⊢; nlinarith only [h1']
                    have hC' := hCtx_set e rNextMats ⟨by omega, by omega⟩ (by omega)
                      (evalExpr e (.push (.var rNextMats) (.var rOutM))).1 hC
                    refine ⟨⟨hC'.1, hC'.2.1, hC'.2.2.1, hC'.2.2.2.1, hC'.2.2.2.2.1,
                      hC'.2.2.2.2.2.1, hC'.2.2.2.2.2.2.1, hC'.2.2.2.2.2.2.2.1, hC'.2.2.2.2.2.2.2.2.1,
                      hC'.2.2.2.2.2.2.2.2.2.1, hC'.2.2.2.2.2.2.2.2.2.2.1, hC'.2.2.2.2.2.2.2.2.2.2.2,
                      hp, nm', by rw [envSet_ne _ (by omega), hND], by rw [envSet_self, hv], ?_⟩, ?_⟩
                    · intro idx hlt
                      by_cases heq : idx.val = p
                      · have hidx : idx = pFin := Fin.ext heq
                        subst hidx; rw [hnm'_p]; exact ⟨hBlk, hNorm', hExp', hMb'⟩
                      · dsimp only [nm']; rw [if_neg heq]; exact hNok idx (by omega)
                    · rw [hc]
                      have he1 : (evalExpr e (.var rNextMats)).2 =
                          (partialRow (fun idx => valOfDyadicMat (nm' idx)) p (le_of_lt hp)).bitLen := by
                        simp only [evalExpr, hNM]
                      have he2 : (evalExpr e (.var rOutM)).2 = (valOfDyadicMat (nm' ⟨p, hp⟩)).bitLen := by
                        simp only [evalExpr, hOutM]; rfl
                      rw [he1, he2]; dsimp only [pFin] at hbl2; omega

private lemma progEvalBottomUp_heightStep_spec {q : ℕ} (hq : 4095 ≤ q)
    (schedReg irredTblReg seedsReg base : ℕ)
    (seeds : SeedLevels q) (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1))
    (ωs : Fin (nodeCnt q (Depth.kk q + 1)) → (Sec5.LQ (Round.shp q) → Bool))
    (hs_out : OutBlock schedReg base 94) (hi_out : OutBlock irredTblReg base 94)
    (hsd_out : OutBlock seedsReg base 94)
    (h : ℕ) (hh : h < Depth.kk q + 1) :
    DetSpec (buHeightBody schedReg irredTblReg seedsReg base)
      (fun e => buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h e ∧
        e (base + 6) = valOfNat h ∧ e (base + 1) = valOfNat (Depth.kk q + 1))
      (fun _ e' => buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs (h + 1) e')
      (fun _ => buBHeight q) := by
  let rKk := base; let rKk1 := base + 1; let rTW := base + 2; let rEH := base + 3
  let rCurDescs := base + 4; let rCurMats := base + 5
  let rH := base + 6; let rD := base + 7; let rSeedLvl := base + 8
  let rQH := base + 9; let rHc := base + 10; let rJc := base + 11
  let rR := base + 12; let rN := base + 13; let rIrred := base + 14
  let rRR := base + 15; let rPcnt := base + 16
  let rNextDescs := base + 17; let rNextMats := base + 18; let rP := base + 19
  let rSd := base + 20; let rOff := base + 23; let rDesc := base + 24
  let kk := Depth.kk q; let d := kk - h; let M := nodeCnt q d; let N := 2 ^ q
  let qH := Round.uB q h + Round.bB q h; let R := (Round.shp q).R h; let Nh := 2 ^ Round.bB q h
  let B_seedL := 700 * (N + 1) ^ 2 * (q + 1) ^ 3
  let B_seeds := (q + 2) * (B_seedL + 2)
  let B_d := (95 + 5 * q) * (N + 1) ^ 2
  let B_m := 5 * (N + 1) ^ 2 * (botExpMax q + 12)
  let B_s := 950 * (q + 2) ^ 2 + 2 * q + 10
  let B_exp := 30 * (botExpMax q + 20) ^ 2
  have hne : ∀ reg, OutBlock reg base 94 → ∀ r, InBlock r base 94 → reg ≠ r :=
    fun _ ho _ hr => outBlock_ne_inBlock ho hr
  have hM_le : M ≤ N * N := by dsimp only [M, N]; rw [← sq]; exact nodeCnt_le_sq hq (by omega)
  have hM_sz : M.size ≤ (N * N).size := nat_size_mono hM_le
  have hkk_le : kk + 1 ≤ q + 1 := kk_succ_le q
  have hSched_bl : (valOfSchedule q).bitLen ≤ 300 * (q + 2) ^ 2 := bitLen_valOfSchedule_le hq
  have hIrred_bl : (valOfIrredTable q).bitLen ≤ 1 + (q + 1) * (q + 4) := bitLen_valOfIrredTable_le hq
  have hSeeds_bl : (valOfSeedLevels seeds).bitLen ≤ B_seeds := by
    have h1 := bt_seedsAll_bl hq seeds (kk + 1) le_rfl
    have hp : partialRow (btLevelVal seeds) (kk + 1) le_rfl = valOfSeedLevels seeds :=
      partialRow_valOfFinVec id (btLevelVal seeds)
    rwa [hp] at h1
  have hSL_bl : (btLevelVal seeds ⟨d, by omega⟩).bitLen ≤ B_seedL := by
    have hlv := bt_level_bl hq seeds ⟨d, by omega⟩ M le_rfl
    dsimp only at hlv
    have hp_lv : partialRow (fun idx : Fin M =>
        valOfPair (valOfBits (seeds ⟨kk - d, by omega⟩
          ⟨idx.val, by rw [show kk - (kk - d) = d by omega]; exact idx.isLt⟩).1)
          (valOfBits (seeds ⟨kk - d, by omega⟩
            ⟨idx.val, by rw [show kk - (kk - d) = d by omega]; exact idx.isLt⟩).2))
        M le_rfl = btLevelVal seeds ⟨d, by omega⟩ :=
      partialRow_valOfFinVec
        (fun s0 : Round.SeedPair (polyWalshFamC q) (kk - d) => valOfPair (valOfBits s0.1) (valOfBits s0.2))
        (fun idx : Fin M => seeds ⟨kk - d, by omega⟩
          ⟨idx.val, by rw [show kk - (kk - d) = d by omega]; exact idx.isLt⟩)
    rwa [hp_lv] at hlv
  have hFix_set : ∀ e r, InBlock r base 94 → base + 3 ≤ r → ∀ v,
      buFix q schedReg irredTblReg seedsReg base seeds e →
      buFix q schedReg irredTblReg seedsReg base seeds (envSet e r v) := by
    intro e r hr hge v ⟨f1, f2, f3, f4, f5, f6⟩
    exact ⟨by rw [envSet_ne _ (hne _ hs_out _ hr), f1],
      by rw [envSet_ne _ (hne _ hi_out _ hr), f2],
      by rw [envSet_ne _ (hne _ hsd_out _ hr), f3],
      by rw [envSet_ne _ (by omega), f4], by rw [envSet_ne _ (by omega), f5],
      by rw [envSet_ne _ (by omega), f6]⟩
  have hNode_mods : ∀ r ∈ (buNodeBody base).mods, InBlock r base 94 ∧ base + 17 ≤ r ∧ r ≠ rP ∧ r ≠ rPcnt := by
    intro r hr
    unfold buNodeBody at hr
    simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | hP | rfl | hW1 | hW2 | hN4 | rfl
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · rcases progPackNodeDesc_mods _ _ _ _ _ _ _ r hP with rfl | ⟨ha, hb⟩ <;>
        exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r hW1 with rfl | ⟨ha, hb⟩ <;>
        exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r hW2 with rfl | ⟨ha, hb⟩ <;>
        exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · rcases progEvalNode4Scale_mods _ _ _ _ _ _ _ _ _ _ _ r hN4 with rfl | ⟨ha, hb⟩ <;>
        exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
  -- Unpack schedule array once (no `subst` on `valOfSchedule`!)
  obtain ⟨xsSched, hSched_eq, hxs_len, hxs7, hxs8, hxs9, hxs10, hxs11⟩ :
      ∃ xs : List Val, valOfSchedule q = Val.arr xs ∧ xs.length = 13 ∧
        xs.getD 7 (.int 0) = valOfFinVec valOfNat (fun j : Fin (kk + 1) => Round.uB q j.val + Round.bB q j.val) ∧
        xs.getD 8 (.int 0) = valOfFinVec valOfNat (fun j : Fin (kk + 1) => Round.hcL q j.val) ∧
        xs.getD 9 (.int 0) = valOfFinVec valOfNat (fun j : Fin (kk + 1) => Round.jcL q j.val) ∧
        xs.getD 10 (.int 0) = valOfFinVec valOfNat (fun j : Fin (kk + 1) => (Round.shp q).R j.val) ∧
        xs.getD 11 (.int 0) = valOfFinVec valOfNat (fun j : Fin (kk + 2) => 2 ^ Round.bB q j.val) :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSched_get_cost : ∀ (e : ℕ → Val) (idx : ℕ) (hidx_le : idx ≤ 12)
      (f : Fin (kk + 1) → ℕ) (hS : e schedReg = valOfSchedule q) (hHe : e rH = valOfNat h)
      (hget : xsSched.getD idx (.int 0) = valOfFinVec valOfNat f),
      (evalExpr e (.get (.get (.var schedReg) (.const (idx : ℤ))) (.var rH))).1 = valOfNat (f ⟨h, hh⟩) ∧
      (evalExpr e (.get (.get (.var schedReg) (.const (idx : ℤ))) (.var rH))).2 ≤ B_s := by
    intro e idx hidx_le f hS hHe hget
    obtain ⟨hv1, hc1⟩ := evalExpr_get_arr e (.var schedReg) (.const (idx : ℤ)) xsSched idx
      (by simp only [evalExpr, hS, hSched_eq]) rfl
    rw [hget] at hv1
    obtain ⟨hv2, hc2⟩ := evalExpr_get_valOfFinVec valOfNat f e
      (.get (.var schedReg) (.const (idx : ℤ))) (.var rH) hh hv1 hHe
    refine ⟨hv2, ?_⟩
    rw [hc2, hc1]
    have hbl_xs : (Val.arr xsSched).bitLen ≤ 300 * (q + 2) ^ 2 := by rw [← hSched_eq]; exact hSched_bl
    have hbl_f : (valOfFinVec valOfNat f).bitLen ≤ (Val.arr xsSched).bitLen := by
      rw [← hget]
      have hi : idx < xsSched.length := by omega
      have h1 : 1 + (xsSched[idx]).bitLen ≤ (xsSched.map fun x => 1 + x.bitLen).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨xsSched[idx], List.getElem_mem hi, rfl⟩)
      have hgd : xsSched.getD idx (.int 0) = xsSched[idx] := by simp [List.getD, hi]
      rw [hgd, Val.bitLen_arr]; omega
    have hisz : idx.size ≤ 4 := Nat.size_le.mpr (by omega)
    have hhs : h.size ≤ q := le_trans (nat_size_le_self h) (by omega)
    have he1 : (evalExpr e (.var schedReg)).2 = (Val.arr xsSched).bitLen := by
      simp only [evalExpr, hS, hSched_eq]
    have he2 : (evalExpr e (.const (idx : ℤ))).2 = idx.size + 2 := by
      simp only [evalExpr, Val.bitLen_int, Int.natAbs_natCast]
    have he3 : (evalExpr e (.var rH)).2 = h.size + 2 := by simp only [evalExpr, hHe, bitLen_valOfNat]
    rw [he1, he2, he3, bitLen_valOfNat, bitLen_valOfNat]
    have hq2 : 1 ≤ (q + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    dsimp only [B_s]; nlinarith only [hbl_xs, hbl_f, hisz, hhs, hq2]
  have hSched_get11_cost : ∀ (e : ℕ → Val) (hS : e schedReg = valOfSchedule q) (hHe : e rH = valOfNat h),
      (evalExpr e (.get (.get (.var schedReg) (.const 11)) (.var rH))).1 = valOfNat Nh ∧
      (evalExpr e (.get (.get (.var schedReg) (.const 11)) (.var rH))).2 ≤ B_s := by
    intro e hS hHe
    obtain ⟨hv1, hc1⟩ := evalExpr_get_arr e (.var schedReg) (.const 11) xsSched 11
      (by simp only [evalExpr, hS, hSched_eq]) rfl
    rw [hxs11] at hv1
    obtain ⟨hv2, hc2⟩ := evalExpr_get_valOfFinVec valOfNat (fun j : Fin (kk + 2) => 2 ^ Round.bB q j.val)
      e (.get (.var schedReg) (.const 11)) (.var rH) (by omega) hv1 hHe
    refine ⟨hv2, ?_⟩
    rw [hc2, hc1]
    have hbl_xs : (Val.arr xsSched).bitLen ≤ 300 * (q + 2) ^ 2 := by rw [← hSched_eq]; exact hSched_bl
    have hbl_f : (valOfFinVec valOfNat (fun j : Fin (kk + 2) => 2 ^ Round.bB q j.val)).bitLen ≤
        (Val.arr xsSched).bitLen := by
      rw [← hxs11]
      have hi : 11 < xsSched.length := by omega
      have h1 : 1 + (xsSched[11]).bitLen ≤ (xsSched.map fun x => 1 + x.bitLen).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨xsSched[11], List.getElem_mem hi, rfl⟩)
      have hgd : xsSched.getD 11 (.int 0) = xsSched[11] := by simp [List.getD, hi]
      rw [hgd, Val.bitLen_arr]; omega
    have hhs : h.size ≤ q := le_trans (nat_size_le_self h) (by omega)
    have he1 : (evalExpr e (.var schedReg)).2 = (Val.arr xsSched).bitLen := by
      simp only [evalExpr, hS, hSched_eq]
    have he2 : (evalExpr e (.const 11)).2 = 6 := by simp only [evalExpr, Val.bitLen_int]; decide
    have hbl11 : (valOfNat 11).bitLen = 6 := by simp only [valOfNat, Val.bitLen_int]; decide
    have he3 : (evalExpr e (.var rH)).2 = h.size + 2 := by simp only [evalExpr, hHe, bitLen_valOfNat]
    rw [he1, he2, he3, hbl11, bitLen_valOfNat]
    have hq2 : 1 ≤ (q + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    dsimp only [B_s]; nlinarith only [hbl_xs, hbl_f, hhs, hq2]
  have hCur_set : ∀ (e : ℕ → Val) (r : ℕ), InBlock r base 94 → base + 7 ≤ r → ∀ v,
      buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h e ∧ e rH = valOfNat h →
      buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h (envSet e r v) ∧
        (envSet e r v) rH = valOfNat h := by
    intro e r hr hge v ⟨⟨hF, hh', cm, hEH, hCD, hCM, hCok⟩, hHe⟩
    exact ⟨⟨hFix_set e r hr (by omega) v hF, hh', cm,
      by rw [envSet_ne _ (by omega), hEH], by rw [envSet_ne _ (by omega), hCD],
      by rw [envSet_ne _ (by omega), hCM], hCok⟩, by rw [envSet_ne _ (by omega), hHe]⟩
  unfold buHeightBody buBHeight
  dsimp only
  -- Step 1: rD := rKk - rH
  refine detSpec_step_assign (B₁ := 2 * q + 10)
    (Mid := fun e => buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h e ∧
      e rH = valOfNat h ∧ e rD = valOfNat d) ?_ ?_
  · intro e ⟨hO, hHe, _⟩
    have h4kk : 4 * kk ≤ q + 9 :=
      le_trans (four_mul_le_two_pow_add_eight kk) (by have := Depth.two_pow_kk_le q; dsimp only [kk]; omega)
    have hkk_sz : kk.size ≤ kk := nat_size_le_self kk
    have hhs : h.size ≤ h := nat_size_le_self h
    have hrKk : e rKk = valOfNat kk := hO.1.2.2.2.1
    have hrH : e rH = valOfNat h := hHe
    have hv : (evalExpr e (.sub (.var rKk) (.var rH))).1 = valOfNat d := by
      simp only [evalExpr, hrKk, hrH, valOfNat]; congr 1; dsimp only [d, kk] at hh ⊢; omega
    have hc : (evalExpr e (.sub (.var rKk) (.var rH))).2 ≤ 2 * q + 10 := by
      have hev : (evalExpr e (.sub (.var rKk) (.var rH))).2 =
          (valOfNat kk).bitLen + (valOfNat h).bitLen + (valOfNat kk).bitLen + (valOfNat h).bitLen := by
        simp only [evalExpr, hrKk, hrH, valOfNat]
      rw [hev, bitLen_valOfNat, bitLen_valOfNat]; omega
    have h1 := hCur_set e rD ⟨by omega, by omega⟩ (by omega)
      (evalExpr e (.sub (.var rKk) (.var rH))).1 ⟨hO, hHe⟩
    exact ⟨⟨h1.1, h1.2, by rw [envSet_self, hv]⟩, hc⟩
  -- Step 2: rSeedLvl := get seedsReg rD
  · refine detSpec_step_assign (B₁ := 2 * B_seeds + 2 * q + 10)
      (Mid := fun e => buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h e ∧
        e rH = valOfNat h ∧ e rSeedLvl = btLevelVal seeds ⟨d, by omega⟩) ?_ ?_
    · intro e ⟨hO, hHe, hDe⟩
      obtain ⟨hv, hc⟩ := evalExpr_get_valOfFinVec id (btLevelVal seeds) e (.var seedsReg) (.var rD)
        (by omega) hO.1.2.2.1 hDe
      have hds : d.size ≤ q := le_trans (nat_size_le_self d) (by omega)
      have h1 := hCur_set e rSeedLvl ⟨by omega, by omega⟩ (by omega)
        (evalExpr e (.get (.var seedsReg) (.var rD))).1 ⟨hO, hHe⟩
      refine ⟨⟨h1.1, h1.2, by rw [envSet_self, hv]; rfl⟩, ?_⟩
      rw [hc]
      have he1 : (evalExpr e (.var seedsReg)).2 = (valOfSeedLevels seeds).bitLen := by
        simp only [evalExpr, hO.1.2.2.1]
      have he2 : (evalExpr e (.var rD)).2 = d.size + 2 := by simp only [evalExpr, hDe, bitLen_valOfNat]
      rw [he1, he2, bitLen_valOfNat]
      have hbl_eq : (valOfFinVec id (btLevelVal seeds)).bitLen = (valOfSeedLevels seeds).bitLen := rfl
      rw [hbl_eq]; omega
    -- Step 3..7: schedule lookups rQH, rHc, rJc, rR, rN
    · refine detSpec_step_assign (B₁ := B_s)
        (Mid := fun e => buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h e ∧
          e rH = valOfNat h ∧ e rSeedLvl = btLevelVal seeds ⟨d, by omega⟩ ∧ e rQH = valOfNat qH) ?_ ?_
      · intro e ⟨hO, hHe, hSL⟩
        obtain ⟨hv, hc⟩ := hSched_get_cost e 7 (by decide) (fun j => Round.uB q j.val + Round.bB q j.val)
          hO.1.1 hHe hxs7
        have h1 := hCur_set e rQH ⟨by omega, by omega⟩ (by omega)
          (evalExpr e (.get (.get (.var schedReg) (.const 7)) (.var rH))).1 ⟨hO, hHe⟩
        exact ⟨⟨h1.1, h1.2, by rw [envSet_ne _ (by omega), hSL], by rw [envSet_self]; exact hv⟩, hc⟩
      · refine detSpec_step_assign (B₁ := B_s)
          (Mid := fun e => buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h e ∧
            e rH = valOfNat h ∧ e rSeedLvl = btLevelVal seeds ⟨d, by omega⟩ ∧
            e rQH = valOfNat qH ∧ e rHc = valOfNat (Round.hcL q h)) ?_ ?_
        · intro e ⟨hO, hHe, hSL, hQH⟩
          obtain ⟨hv, hc⟩ := hSched_get_cost e 8 (by decide) (fun j => Round.hcL q j.val)
            hO.1.1 hHe hxs8
          have h1 := hCur_set e rHc ⟨by omega, by omega⟩ (by omega)
            (evalExpr e (.get (.get (.var schedReg) (.const 8)) (.var rH))).1 ⟨hO, hHe⟩
          exact ⟨⟨h1.1, h1.2, by rw [envSet_ne _ (by omega), hSL], by rw [envSet_ne _ (by omega), hQH],
            by rw [envSet_self]; exact hv⟩, hc⟩
        · refine detSpec_step_assign (B₁ := B_s)
            (Mid := fun e => buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h e ∧
              e rH = valOfNat h ∧ e rSeedLvl = btLevelVal seeds ⟨d, by omega⟩ ∧
              e rQH = valOfNat qH ∧ e rHc = valOfNat (Round.hcL q h) ∧ e rJc = valOfNat (Round.jcL q h)) ?_ ?_
          · intro e ⟨hO, hHe, hSL, hQH, hHc⟩
            obtain ⟨hv, hc⟩ := hSched_get_cost e 9 (by decide) (fun j => Round.jcL q j.val)
              hO.1.1 hHe hxs9
            have h1 := hCur_set e rJc ⟨by omega, by omega⟩ (by omega)
              (evalExpr e (.get (.get (.var schedReg) (.const 9)) (.var rH))).1 ⟨hO, hHe⟩
            exact ⟨⟨h1.1, h1.2, by rw [envSet_ne _ (by omega), hSL], by rw [envSet_ne _ (by omega), hQH],
              by rw [envSet_ne _ (by omega), hHc], by rw [envSet_self]; exact hv⟩, hc⟩
          · refine detSpec_step_assign (B₁ := B_s)
              (Mid := fun e => buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h e ∧
                e rH = valOfNat h ∧ e rSeedLvl = btLevelVal seeds ⟨d, by omega⟩ ∧
                e rQH = valOfNat qH ∧ e rHc = valOfNat (Round.hcL q h) ∧
                e rJc = valOfNat (Round.jcL q h) ∧ e rR = valOfNat R) ?_ ?_
            · intro e ⟨hO, hHe, hSL, hQH, hHc, hJc⟩
              obtain ⟨hv, hc⟩ := hSched_get_cost e 10 (by decide) (fun j => (Round.shp q).R j.val)
                hO.1.1 hHe hxs10
              have h1 := hCur_set e rR ⟨by omega, by omega⟩ (by omega)
                (evalExpr e (.get (.get (.var schedReg) (.const 10)) (.var rH))).1 ⟨hO, hHe⟩
              exact ⟨⟨h1.1, h1.2, by rw [envSet_ne _ (by omega), hSL], by rw [envSet_ne _ (by omega), hQH],
                by rw [envSet_ne _ (by omega), hHc], by rw [envSet_ne _ (by omega), hJc],
                by rw [envSet_self]; exact hv⟩, hc⟩
            · refine detSpec_step_assign (B₁ := B_s)
                (Mid := fun e => buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h e ∧
                  e rH = valOfNat h ∧ e rSeedLvl = btLevelVal seeds ⟨d, by omega⟩ ∧
                  e rQH = valOfNat qH ∧ e rHc = valOfNat (Round.hcL q h) ∧
                  e rJc = valOfNat (Round.jcL q h) ∧ e rR = valOfNat R ∧ e rN = valOfNat Nh) ?_ ?_
              · intro e ⟨hO, hHe, hSL, hQH, hHc, hJc, hR⟩
                obtain ⟨hv, hc⟩ := hSched_get11_cost e hO.1.1 hHe
                have h1 := hCur_set e rN ⟨by omega, by omega⟩ (by omega)
                  (evalExpr e (.get (.get (.var schedReg) (.const 11)) (.var rH))).1 ⟨hO, hHe⟩
                exact ⟨⟨h1.1, h1.2, by rw [envSet_ne _ (by omega), hSL], by rw [envSet_ne _ (by omega), hQH],
                  by rw [envSet_ne _ (by omega), hHc], by rw [envSet_ne _ (by omega), hJc],
                  by rw [envSet_ne _ (by omega), hR], by rw [envSet_self, hv]⟩, hc⟩
              -- Step 8: rIrred := get irredTblReg rH
              · refine detSpec_step_assign (B₁ := 4 * (q + 1) * (q + 4) + 20)
                  (Mid := fun e => buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h e ∧
                    e rSeedLvl = btLevelVal seeds ⟨d, by omega⟩ ∧
                    e rQH = valOfNat qH ∧ e rHc = valOfNat (Round.hcL q h) ∧
                    e rJc = valOfNat (Round.jcL q h) ∧ e rR = valOfNat R ∧ e rN = valOfNat Nh ∧
                    e rIrred = valOfNat (CompilerMath.minIrredMask qH)) ?_ ?_
                · intro e ⟨hO, hHe, hSL, hQH, hHc, hJc, hR, hN⟩
                  obtain ⟨hv, hc⟩ := evalExpr_get_valOfFinVec valOfNat
                    (fun j : Fin (kk + 1) => CompilerMath.minIrredMask (Round.uB q j.val + Round.bB q j.val))
                    e (.var irredTblReg) (.var rH) hh hO.1.2.1 hHe
                  have hhs : h.size ≤ q := le_trans (nat_size_le_self h) (by omega)
                  have h1 := hCur_set e rIrred ⟨by omega, by omega⟩ (by omega)
                    (evalExpr e (.get (.var irredTblReg) (.var rH))).1 ⟨hO, hHe⟩
                  refine ⟨⟨h1.1, by rw [envSet_ne _ (by omega), hSL], by rw [envSet_ne _ (by omega), hQH],
                    by rw [envSet_ne _ (by omega), hHc], by rw [envSet_ne _ (by omega), hJc],
                    by rw [envSet_ne _ (by omega), hR], by rw [envSet_ne _ (by omega), hN],
                    by rw [envSet_self, hv]⟩, ?_⟩
                  rw [hc]
                  have he1 : (evalExpr e (.var irredTblReg)).2 = (valOfIrredTable q).bitLen := by
                    simp only [evalExpr, hO.1.2.1]
                  have he2 : (evalExpr e (.var rH)).2 = h.size + 2 := by
                    simp only [evalExpr, hHe, bitLen_valOfNat]
                  rw [he1, he2, bitLen_valOfNat]
                  have hbl_eq : (valOfFinVec valOfNat (fun j : Fin (kk + 1) =>
                      CompilerMath.minIrredMask (Round.uB q j.val + Round.bB q j.val))).bitLen =
                      (valOfIrredTable q).bitLen := rfl
                  rw [hbl_eq]
                  have hq1 : q ≤ (q + 1) * (q + 4) := by nlinarith only [hq]
                  nlinarith only [hIrred_bl, hhs, hq, hq1]
                -- Step 9: rRR := rR * rR
                · refine detSpec_step_assign (B₁ := 4 * (N.size + 4) ^ 2 + 20)
                    (Mid := fun e => buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h e ∧
                      e rSeedLvl = btLevelVal seeds ⟨d, by omega⟩ ∧
                      e rQH = valOfNat qH ∧ e rHc = valOfNat (Round.hcL q h) ∧
                      e rJc = valOfNat (Round.jcL q h) ∧ e rR = valOfNat R ∧ e rN = valOfNat Nh ∧
                      e rIrred = valOfNat (CompilerMath.minIrredMask qH) ∧ e rRR = valOfNat (R * R)) ?_ ?_
                  · intro e ⟨hO, hSL, hQH, hHc, hJc, hR, hN, hIr⟩
                    obtain ⟨hv, hc⟩ := evalExpr_mul_nat e (.var rR) (.var rR) R R hR hR
                    have hR_le : R ≤ N := by
                      show 2 ^ Round.uB q h ≤ 2 ^ q
                      exact Nat.pow_le_pow_right (by norm_num) (uB_le_l hq hh)
                    have hR_sz : R.size ≤ N.size := nat_size_mono hR_le
                    have hO' : buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h (envSet e rRR (valOfNat (R * R))) := by
                      rcases hO with ⟨hF, hh', cm, hEH, hCD, hCM, hCok⟩
                      exact ⟨hFix_set e rRR ⟨by omega, by omega⟩ (by omega) _ hF, hh', cm,
                        by rw [envSet_ne _ (by omega), hEH], by rw [envSet_ne _ (by omega), hCD],
                        by rw [envSet_ne _ (by omega), hCM], hCok⟩
                    refine ⟨⟨by rw [hv]; exact hO', by rw [envSet_ne _ (by omega), hSL], by rw [envSet_ne _ (by omega), hQH],
                      by rw [envSet_ne _ (by omega), hHc], by rw [envSet_ne _ (by omega), hJc],
                      by rw [envSet_ne _ (by omega), hR], by rw [envSet_ne _ (by omega), hN],
                      by rw [envSet_ne _ (by omega), hIr], by rw [envSet_self, hv]⟩, ?_⟩
                    rw [hc]
                    have he1 : (evalExpr e (.var rR)).2 = R.size + 2 := by simp only [evalExpr, hR, bitLen_valOfNat]
                    rw [he1, bitLen_valOfNat]
                    have hm1 : (R.size + 2) * (R.size + 2) ≤ (N.size + 4) ^ 2 := by
                      have ha : R.size + 2 ≤ N.size + 4 := by omega
                      rw [sq]; exact Nat.mul_le_mul ha ha
                    have hsq : N.size + 4 ≤ (N.size + 4) ^ 2 := Nat.le_self_pow (by decide) _
                    nlinarith only [hm1, hsq, hR_sz]
                  -- Step 10: rPcnt := len rSeedLvl
                  · refine detSpec_step_assign (B₁ := 2 * B_seedL)
                      (Mid := fun e => buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h e ∧
                        e rSeedLvl = btLevelVal seeds ⟨d, by omega⟩ ∧
                        e rQH = valOfNat qH ∧ e rHc = valOfNat (Round.hcL q h) ∧
                        e rJc = valOfNat (Round.jcL q h) ∧ e rR = valOfNat R ∧ e rN = valOfNat Nh ∧
                        e rIrred = valOfNat (CompilerMath.minIrredMask qH) ∧ e rRR = valOfNat (R * R) ∧
                        e rPcnt = valOfNat M) ?_ ?_
                    · intro e ⟨hO, hSL, hQH, hHc, hJc, hR, hN, hIr, hRR⟩
                      obtain ⟨hv, hc⟩ := evalExpr_len_valOfFinVec _ _ e (.var rSeedLvl) hSL
                      have hO' : buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h (envSet e rPcnt (valOfNat M)) := by
                        rcases hO with ⟨hF, hh', cm, hEH, hCD, hCM, hCok⟩
                        exact ⟨hFix_set e rPcnt ⟨by omega, by omega⟩ (by omega) _ hF, hh', cm,
                          by rw [envSet_ne _ (by omega), hEH], by rw [envSet_ne _ (by omega), hCD],
                          by rw [envSet_ne _ (by omega), hCM], hCok⟩
                      refine ⟨⟨by rw [hv]; exact hO', by rw [envSet_ne _ (by omega), hSL], by rw [envSet_ne _ (by omega), hQH],
                        by rw [envSet_ne _ (by omega), hHc], by rw [envSet_ne _ (by omega), hJc],
                        by rw [envSet_ne _ (by omega), hR], by rw [envSet_ne _ (by omega), hN],
                        by rw [envSet_ne _ (by omega), hIr], by rw [envSet_ne _ (by omega), hRR],
                        by rw [envSet_self, hv]⟩, ?_⟩
                      rw [hc]
                      have he1 : (evalExpr e (.var rSeedLvl)).2 = (btLevelVal seeds ⟨d, by omega⟩).bitLen := by
                        simp only [evalExpr, hSL]
                      rw [he1]
                      have hbl_eq : (valOfFinVec (fun sd : Round.SeedPair (polyWalshFamC q) (kk - d) =>
                          valOfPair (valOfBits sd.1) (valOfBits sd.2)) _).bitLen =
                          (btLevelVal seeds ⟨d, by omega⟩).bitLen := rfl
                      rw [hbl_eq]; omega
                    -- Step 11: rNextDescs := []
                    · refine detSpec_step_assign (B₁ := 1)
                        (Mid := fun e => buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h e ∧
                          e rSeedLvl = btLevelVal seeds ⟨d, by omega⟩ ∧
                          e rQH = valOfNat qH ∧ e rHc = valOfNat (Round.hcL q h) ∧
                          e rJc = valOfNat (Round.jcL q h) ∧ e rR = valOfNat R ∧ e rN = valOfNat Nh ∧
                          e rIrred = valOfNat (CompilerMath.minIrredMask qH) ∧ e rRR = valOfNat (R * R) ∧
                          e rPcnt = valOfNat M ∧ e rNextDescs = .arr []) ?_ ?_
                      · intro e ⟨hO, hSL, hQH, hHc, hJc, hR, hN, hIr, hRR, hPc⟩
                        have hO' : buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h (envSet e rNextDescs (.arr [])) := by
                          rcases hO with ⟨hF, hh', cm, hEH, hCD, hCM, hCok⟩
                          exact ⟨hFix_set e rNextDescs ⟨by omega, by omega⟩ (by omega) _ hF, hh', cm,
                            by rw [envSet_ne _ (by omega), hEH], by rw [envSet_ne _ (by omega), hCD],
                            by rw [envSet_ne _ (by omega), hCM], hCok⟩
                        exact ⟨⟨hO', by rw [envSet_ne _ (by omega), hSL], by rw [envSet_ne _ (by omega), hQH],
                          by rw [envSet_ne _ (by omega), hHc], by rw [envSet_ne _ (by omega), hJc],
                          by rw [envSet_ne _ (by omega), hR], by rw [envSet_ne _ (by omega), hN],
                          by rw [envSet_ne _ (by omega), hIr], by rw [envSet_ne _ (by omega), hRR],
                          by rw [envSet_ne _ (by omega), hPc], by rw [envSet_self]; rfl⟩, by simp [evalExpr]⟩
                      -- Step 12: rNextMats := []
                      · refine detSpec_step_assign (B₁ := 1)
                          (Mid := fun e => (∃ (curMats : Fin (nodeCnt q (Depth.kk q + 1 - h)) → DyadicMat (2 ^ Round.bB q h)),
                            (∀ idx, matToIx hq (Nat.le_of_lt hh) (curMats idx).toMat =
                                Round.blk (Round.gS q) (Round.alS q) h
                                  (basesTC hq h (streeAt seeds h (Depth.kk q + 1 - h) (by omega) idx))
                                  (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - h) h (by omega) idx)
                                  (omAt ωs h (Depth.kk q + 1 - h) (by omega) idx) ∧
                              ‖(curMats idx).toMat‖ ≤ 1 ∧ (∀ r c, (curMats idx r c).e = botExp q h) ∧
                              (curMats idx).maxBitLen ≤ botExp q h + 2) ∧
                            buInnerInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h hh curMats 0 e) ∧
                            e rPcnt = valOfNat M) ?_ ?_
                        · intro e ⟨⟨hF, _, cm, hEH, hCD, hCM, hCok⟩, hSL, hQH, hHc, hJc, hR, hN, hIr, hRR, hPc, hND⟩
                          let nm0 : Fin M → DyadicMat (2 ^ Round.bB q (h + 1)) := fun _ _ _ => ⟨0, 0, 0⟩
                          refine ⟨⟨⟨cm, hCok,
                            hFix_set e rNextMats ⟨by omega, by omega⟩ (by omega) _ hF,
                            by rw [envSet_ne _ (by omega), hEH], by rw [envSet_ne _ (by omega), hCD],
                            by rw [envSet_ne _ (by omega), hCM], by rw [envSet_ne _ (by omega), hSL],
                            by rw [envSet_ne _ (by omega), hQH], by rw [envSet_ne _ (by omega), hHc],
                            by rw [envSet_ne _ (by omega), hJc], by rw [envSet_ne _ (by omega), hR],
                            by rw [envSet_ne _ (by omega), hN], by rw [envSet_ne _ (by omega), hIr],
                            by rw [envSet_ne _ (by omega), hRR], Nat.zero_le _, nm0,
                            by rw [envSet_ne _ (by omega), hND]; exact (partialRow_zero _).symm,
                            by rw [envSet_self]; exact (partialRow_zero _).symm,
                            fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩,
                            by rw [envSet_ne _ (by omega), hPc]⟩, by simp [evalExpr]⟩
                        -- Step 13: progFor rP rPcnt (buNodeBody base)
                        · have hForP_all : DetSpec (progFor rP rPcnt (buNodeBody base))
                              (fun e => (∃ (curMats : Fin (nodeCnt q (Depth.kk q + 1 - h)) → DyadicMat (2 ^ Round.bB q h)),
                                  (∀ idx, matToIx hq (Nat.le_of_lt hh) (curMats idx).toMat =
                                      Round.blk (Round.gS q) (Round.alS q) h
                                        (basesTC hq h (streeAt seeds h (Depth.kk q + 1 - h) (by omega) idx))
                                        (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - h) h (by omega) idx)
                                        (omAt ωs h (Depth.kk q + 1 - h) (by omega) idx) ∧
                                    ‖(curMats idx).toMat‖ ≤ 1 ∧ (∀ r c, (curMats idx r c).e = botExp q h) ∧
                                    (curMats idx).maxBitLen ≤ botExp q h + 2) ∧
                                  buInnerInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h hh curMats 0 e) ∧
                                e rPcnt = valOfNat M)
                              (fun _ e' => buFix q schedReg irredTblReg seedsReg base seeds e' ∧
                                e' rEH = valOfNat (botExp q h) ∧
                                e' rQH = valOfNat qH ∧ e' rHc = valOfNat (Round.hcL q h) ∧
                                e' rJc = valOfNat (Round.jcL q h) ∧
                                ∃ (nextMats : Fin M → DyadicMat (2 ^ Round.bB q (h + 1))),
                                  e' rNextDescs = valOfFinVec (valOfFDesc (h + 1)) (fun idx : Fin M =>
                                    genDC hq (Round.gS q) (h + 1) (streeAt seeds (h + 1) d (by omega) idx)
                                      (nodeTgtAt hq seeds A_ix d (h + 1) (by omega) idx)
                                      (omAt ωs (h + 1) d (by omega) idx)) ∧
                                  e' rNextMats = valOfFinVec valOfDyadicMat nextMats ∧
                                  (∀ idx : Fin M,
                                    matToIx hq hh (nextMats idx).toMat =
                                      Round.blk (Round.gS q) (Round.alS q) (h + 1)
                                        (basesTC hq (h + 1) (streeAt seeds (h + 1) d (by omega) idx))
                                        (nodeTgtAt hq seeds A_ix d (h + 1) (by omega) idx)
                                        (omAt ωs (h + 1) d (by omega) idx) ∧
                                    ‖(nextMats idx).toMat‖ ≤ 1 ∧
                                    (∀ r c, (nextMats idx r c).e = botExp q (h + 1)) ∧
                                    (nextMats idx).maxBitLen ≤ botExp q (h + 1) + 2))
                              (fun _ => 1 + 2 + ((N * N) * (5 * (N * N).size + 17 +
                                (1 + buBNode q + (2 * (N * N).size + 10))) + (5 * (N * N).size + 17))) := by
                            intro e ⟨⟨cm, hCok, hI0⟩, hPc⟩
                            have hForP := detSpec_for rP rPcnt M (buNodeBody base)
                              (buInnerInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs h hh cm)
                              (buBNode q) (by omega)
                              (fun hm => (hNode_mods rP hm).2.2.1 rfl)
                              (fun hm => (hNode_mods rPcnt hm).2.2.2 rfl)
                              (fun p0 e0 v hI => by
                                rcases hI with ⟨hF, hEH, hCD, hCM, hSL, hQH, hHc, hJc, hR, hN, hIr, hRR, hp0, nm, hND, hNM, hNok⟩
                                exact ⟨hFix_set e0 rP ⟨by omega, by omega⟩ (by omega) v hF,
                                  by rw [envSet_ne _ (by omega), hEH], by rw [envSet_ne _ (by omega), hCD],
                                  by rw [envSet_ne _ (by omega), hCM], by rw [envSet_ne _ (by omega), hSL],
                                  by rw [envSet_ne _ (by omega), hQH], by rw [envSet_ne _ (by omega), hHc],
                                  by rw [envSet_ne _ (by omega), hJc], by rw [envSet_ne _ (by omega), hR],
                                  by rw [envSet_ne _ (by omega), hN], by rw [envSet_ne _ (by omega), hIr],
                                  by rw [envSet_ne _ (by omega), hRR], hp0, nm,
                                  by rw [envSet_ne _ (by omega), hND], by rw [envSet_ne _ (by omega), hNM], hNok⟩)
                              (fun p0 hp0 => progEvalBottomUp_nodeStep_spec hq schedReg irredTblReg seedsReg base
                                seeds A_ix ωs hs_out hi_out hsd_out h hh cm hCok p0 hp0)
                            obtain ⟨n, hdone, ⟨hIM, _, _⟩, hfr, hcost⟩ := hForP e ⟨hI0, hPc⟩
                            rcases hIM with ⟨hF, hEH, _, _, _, hQH, hHc, hJc, _, _, _, _, _, nm, hND, hNM, hNok⟩
                            refine ⟨n, hdone, ⟨hF, hEH, hQH, hHc, hJc, nm,
                              by rw [hND]; exact partialRow_valOfFinVec (valOfFDesc (h + 1)) _,
                              by rw [hNM]; exact partialRow_valOfFinVec valOfDyadicMat nm,
                              fun idx => hNok idx idx.isLt⟩, hfr, ?_⟩
                            have hmul := Nat.mul_le_mul hM_le
                              (show 5 * M.size + 17 + (1 + buBNode q + (2 * M.size + 10)) ≤
                                  5 * (N * N).size + 17 + (1 + buBNode q + (2 * (N * N).size + 10)) by omega)
                            dsimp only at hcost ⊢; omega
                          refine detSpec_step hForP_all
                            (Mid := fun e => buFix q schedReg irredTblReg seedsReg base seeds e ∧
                              e rEH = valOfNat (botExp q h) ∧ e rQH = valOfNat qH ∧
                              e rHc = valOfNat (Round.hcL q h) ∧ e rJc = valOfNat (Round.jcL q h) ∧
                              ∃ (nextMats : Fin (nodeCnt q (Depth.kk q + 1 - (h + 1))) → DyadicMat (2 ^ Round.bB q (h + 1))),
                                e rNextDescs = valOfFinVec (valOfFDesc (h + 1)) (fun idx : Fin (nodeCnt q (Depth.kk q + 1 - (h + 1))) =>
                                  genDC hq (Round.gS q) (h + 1) (streeAt seeds (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx)
                                    (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - (h + 1)) (h + 1) (by omega) idx)
                                    (omAt ωs (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx)) ∧
                                e rNextMats = valOfFinVec valOfDyadicMat nextMats ∧
                                (∀ idx : Fin (nodeCnt q (Depth.kk q + 1 - (h + 1))),
                                  matToIx hq hh (nextMats idx).toMat =
                                    Round.blk (Round.gS q) (Round.alS q) (h + 1)
                                      (basesTC hq (h + 1) (streeAt seeds (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx))
                                      (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - (h + 1)) (h + 1) (by omega) idx)
                                      (omAt ωs (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx) ∧
                                  ‖(nextMats idx).toMat‖ ≤ 1 ∧ (∀ r c, (nextMats idx r c).e = botExp q (h + 1)) ∧
                                  (nextMats idx).maxBitLen ≤ botExp q (h + 1) + 2))
                            (fun _ _ _ ⟨hF, hEH, hQH, hHc, hJc, nm, hND, hNM, hNok⟩ _ => by
                              have hsub_d : Depth.kk q + 1 - (h + 1) = d := by dsimp only [d]; omega
                              have hg : ∀ (d1 d2 : ℕ) (heq : d1 = d2)
                                  (hdh1 : d1 + (h + 1) = Depth.kk q + 1) (hdh2 : d2 + (h + 1) = Depth.kk q + 1)
                                  (nm1 : Fin (nodeCnt q d1) → DyadicMat (2 ^ Round.bB q (h + 1))),
                                  (∀ idx, matToIx hq hh (nm1 idx).toMat =
                                      Round.blk (Round.gS q) (Round.alS q) (h + 1)
                                        (basesTC hq (h + 1) (streeAt seeds (h + 1) d1 hdh1 idx))
                                        (nodeTgtAt hq seeds A_ix d1 (h + 1) hdh1 idx)
                                        (omAt ωs (h + 1) d1 hdh1 idx) ∧
                                    ‖(nm1 idx).toMat‖ ≤ 1 ∧ (∀ r c, (nm1 idx r c).e = botExp q (h + 1)) ∧
                                    (nm1 idx).maxBitLen ≤ botExp q (h + 1) + 2) →
                                  ∃ nm2 : Fin (nodeCnt q d2) → DyadicMat (2 ^ Round.bB q (h + 1)),
                                    valOfFinVec (valOfFDesc (h + 1)) (fun idx =>
                                      genDC hq (Round.gS q) (h + 1) (streeAt seeds (h + 1) d1 hdh1 idx)
                                        (nodeTgtAt hq seeds A_ix d1 (h + 1) hdh1 idx)
                                        (omAt ωs (h + 1) d1 hdh1 idx)) =
                                    valOfFinVec (valOfFDesc (h + 1)) (fun idx =>
                                      genDC hq (Round.gS q) (h + 1) (streeAt seeds (h + 1) d2 hdh2 idx)
                                        (nodeTgtAt hq seeds A_ix d2 (h + 1) hdh2 idx)
                                        (omAt ωs (h + 1) d2 hdh2 idx)) ∧
                                    valOfFinVec valOfDyadicMat nm1 = valOfFinVec valOfDyadicMat nm2 ∧
                                    (∀ idx, matToIx hq hh (nm2 idx).toMat =
                                      Round.blk (Round.gS q) (Round.alS q) (h + 1)
                                        (basesTC hq (h + 1) (streeAt seeds (h + 1) d2 hdh2 idx))
                                        (nodeTgtAt hq seeds A_ix d2 (h + 1) hdh2 idx)
                                        (omAt ωs (h + 1) d2 hdh2 idx) ∧
                                      ‖(nm2 idx).toMat‖ ≤ 1 ∧ (∀ r c, (nm2 idx r c).e = botExp q (h + 1)) ∧
                                      (nm2 idx).maxBitLen ≤ botExp q (h + 1) + 2) := by
                                intro d1 d2 heq; subst heq; intro _ _ nm1 h1; exact ⟨nm1, rfl, rfl, h1⟩
                              obtain ⟨nm2, hdeq, hmeq, hok2⟩ := hg d (Depth.kk q + 1 - (h + 1)) hsub_d.symm (by omega) (by omega) nm hNok
                              exact ⟨hF, hEH, hQH, hHc, hJc, nm2, hND.trans hdeq, hNM.trans hmeq, hok2⟩) ?_
                          -- Step 14: rCurDescs := rNextDescs
                          · refine detSpec_step_assign (B₁ := B_d)
                              (Mid := fun e => buFix q schedReg irredTblReg seedsReg base seeds e ∧
                                e rEH = valOfNat (botExp q h) ∧ e rQH = valOfNat qH ∧
                                e rHc = valOfNat (Round.hcL q h) ∧ e rJc = valOfNat (Round.jcL q h) ∧
                                ∃ (nextMats : Fin (nodeCnt q (Depth.kk q + 1 - (h + 1))) → DyadicMat (2 ^ Round.bB q (h + 1))),
                                  e rCurDescs = valOfFinVec (valOfFDesc (h + 1)) (fun idx : Fin (nodeCnt q (Depth.kk q + 1 - (h + 1))) =>
                                    genDC hq (Round.gS q) (h + 1) (streeAt seeds (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx)
                                      (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - (h + 1)) (h + 1) (by omega) idx)
                                      (omAt ωs (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx)) ∧
                                  e rNextMats = valOfFinVec valOfDyadicMat nextMats ∧
                                  (∀ idx, matToIx hq hh (nextMats idx).toMat =
                                      Round.blk (Round.gS q) (Round.alS q) (h + 1)
                                        (basesTC hq (h + 1) (streeAt seeds (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx))
                                        (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - (h + 1)) (h + 1) (by omega) idx)
                                        (omAt ωs (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx) ∧
                                    ‖(nextMats idx).toMat‖ ≤ 1 ∧ (∀ r c, (nextMats idx r c).e = botExp q (h + 1)) ∧
                                    (nextMats idx).maxBitLen ≤ botExp q (h + 1) + 2)) ?_ ?_
                            · intro e ⟨hF, hEH, hQH, hHc, hJc, nm, hND, hNM, hNok⟩
                              let fNext : Fin (nodeCnt q (Depth.kk q + 1 - (h + 1))) → Round.FDesc (polyWalshFamC q) (h + 1) :=
                                fun idx => genDC hq (Round.gS q) (h + 1) (streeAt seeds (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx)
                                  (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - (h + 1)) (h + 1) (by omega) idx)
                                  (omAt ωs (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx)
                              have hbl := bu_descs_bl hq hh (nodeCnt q (Depth.kk q + 1 - (h + 1))) le_rfl fNext
                              have hp_d : partialRow (fun idx => valOfFDesc (h + 1) (fNext idx))
                                  (nodeCnt q (Depth.kk q + 1 - (h + 1))) le_rfl =
                                  valOfFinVec (valOfFDesc (h + 1)) fNext := partialRow_valOfFinVec (valOfFDesc (h + 1)) fNext
                              rw [hp_d] at hbl
                              refine ⟨⟨hFix_set e rCurDescs ⟨by omega, by omega⟩ (by omega) _ hF,
                                by rw [envSet_ne _ (by omega), hEH], by rw [envSet_ne _ (by omega), hQH],
                                by rw [envSet_ne _ (by omega), hHc], by rw [envSet_ne _ (by omega), hJc], nm,
                                by rw [envSet_self]; dsimp only [evalExpr, rNextDescs]; rw [hND],
                                by rw [envSet_ne _ (by omega), hNM], hNok⟩,
                                by dsimp only [evalExpr, rNextDescs]; rw [hND]; exact hbl⟩
                            -- Step 15: rCurMats := rNextMats
                            · refine detSpec_step_assign (B₁ := B_m)
                                (Mid := fun e => buFix q schedReg irredTblReg seedsReg base seeds e ∧
                                  e rEH = valOfNat (botExp q h) ∧ e rQH = valOfNat qH ∧
                                  e rHc = valOfNat (Round.hcL q h) ∧ e rJc = valOfNat (Round.jcL q h) ∧
                                  ∃ (nextMats : Fin (nodeCnt q (Depth.kk q + 1 - (h + 1))) → DyadicMat (2 ^ Round.bB q (h + 1))),
                                    e rCurDescs = valOfFinVec (valOfFDesc (h + 1)) (fun idx : Fin (nodeCnt q (Depth.kk q + 1 - (h + 1))) =>
                                      genDC hq (Round.gS q) (h + 1) (streeAt seeds (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx)
                                        (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - (h + 1)) (h + 1) (by omega) idx)
                                        (omAt ωs (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx)) ∧
                                    e rCurMats = valOfFinVec valOfDyadicMat nextMats ∧
                                    (∀ idx, matToIx hq hh (nextMats idx).toMat =
                                        Round.blk (Round.gS q) (Round.alS q) (h + 1)
                                          (basesTC hq (h + 1) (streeAt seeds (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx))
                                          (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - (h + 1)) (h + 1) (by omega) idx)
                                          (omAt ωs (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx) ∧
                                      ‖(nextMats idx).toMat‖ ≤ 1 ∧ (∀ r c, (nextMats idx r c).e = botExp q (h + 1)) ∧
                                      (nextMats idx).maxBitLen ≤ botExp q (h + 1) + 2)) ?_ ?_
                              · intro e ⟨hF, hEH, hQH, hHc, hJc, nm, hCD, hNM, hNok⟩
                                have hbl := bu_mats_bl hq hh (nodeCnt q (Depth.kk q + 1 - (h + 1))) le_rfl nm
                                  (fun idx => (hNok idx).2.2.2)
                                have hp_m : partialRow (fun idx => valOfDyadicMat (nm idx))
                                    (nodeCnt q (Depth.kk q + 1 - (h + 1))) le_rfl =
                                    valOfFinVec valOfDyadicMat nm := partialRow_valOfFinVec valOfDyadicMat nm
                                rw [hp_m] at hbl
                                refine ⟨⟨hFix_set e rCurMats ⟨by omega, by omega⟩ (by omega) _ hF,
                                  by rw [envSet_ne _ (by omega), hEH], by rw [envSet_ne _ (by omega), hQH],
                                  by rw [envSet_ne _ (by omega), hHc], by rw [envSet_ne _ (by omega), hJc], nm,
                                  by rw [envSet_ne _ (by omega), hCD],
                                  by rw [envSet_self]; dsimp only [evalExpr, rNextMats]; rw [hNM], hNok⟩,
                                  by dsimp only [evalExpr, rNextMats]; rw [hNM]; exact hbl⟩
                              -- Step 16..19: update rEH := botExp q (h + 1)
                              · have heMax_h : botExp q h ≤ botExpMax q := botExp_le_botExpMax hq (Nat.le_of_lt hh)
                                have heMax_h1 : botExp q (h + 1) ≤ botExpMax q := botExp_le_botExpMax hq hh
                                have hhc_le : Round.hcL q h ≤ q := by
                                  have h1 := Round.hc_add_jc hq h
                                  have h2 := uB_le_l hq hh
                                  dsimp only [Round.uB] at h1 h2; omega
                                have hjc_le : Round.jcL q h ≤ q := by
                                  have h1 := Round.hc_add_jc hq h
                                  have h2 := uB_le_l hq hh
                                  dsimp only [Round.uB] at h1 h2; omega
                                have hq_le_bm : q ≤ botExpMax q := by
                                  unfold botExpMax CompilerMath.bBot
                                  have hq4 : q + 1 ≤ (q + 1) ^ 4 := Nat.le_self_pow (by decide) _
                                  omega
                                have h2hc_le : 2 ^ Round.hcL q h ≤ botExpMax q := by
                                  have h1 : 2 ^ Round.hcL q h ≤ botExp q (h + 1) := by
                                    change _ ≤ 2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) + 4 +
                                      2 * (4 * Round.tW q * (Round.uB q h + Round.bB q h))
                                    have : 1 ≤ 3 * (botExp q h + Round.jcL q h + 1) + 1 := by omega
                                    have := Nat.le_mul_of_pos_right (2 ^ Round.hcL q h) this
                                    omega
                                  omega
                                have hDesc_le : 3 * (botExp q h + Round.jcL q h + 1) + 1 ≤ botExpMax q := by
                                  have h1 : 3 * (botExp q h + Round.jcL q h + 1) + 1 ≤ botExp q (h + 1) := by
                                    change _ ≤ 2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) + 4 +
                                      2 * (4 * Round.tW q * (Round.uB q h + Round.bB q h))
                                    have : 1 ≤ 2 ^ Round.hcL q h := Nat.one_le_two_pow
                                    have := Nat.le_mul_of_pos_left (3 * (botExp q h + Round.jcL q h + 1) + 1) this
                                    omega
                                  omega
                                have hSd_le : 8 * (Round.tW q * qH) ≤ botExpMax q := by
                                  have h1 : 8 * (Round.tW q * qH) ≤ botExp q (h + 1) := by
                                    change _ ≤ 2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) + 4 +
                                      2 * (4 * Round.tW q * (Round.uB q h + Round.bB q h))
                                    have heq : 8 * (Round.tW q * qH) = 2 * (4 * Round.tW q * (Round.uB q h + Round.bB q h)) := by
                                      dsimp only [qH]; ring
                                    omega
                                  omega
                                have hProd_le : 2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) ≤ botExpMax q := by
                                  have h1 : 2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) ≤ botExp q (h + 1) := by
                                    change _ ≤ 2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) + 4 +
                                      2 * (4 * Round.tW q * (Round.uB q h + Round.bB q h))
                                    omega
                                  omega
                                have hsz_le : ∀ n, n ≤ botExpMax q → n.size ≤ botExpMax q :=
                                  fun n hn => le_trans (nat_size_le_self n) hn
                                have hbm_sq : botExpMax q + 20 ≤ (botExpMax q + 20) ^ 2 := Nat.le_self_pow (by decide) _
                                refine detSpec_step_assign (B₁ := B_exp)
                                  (Mid := fun e => buFix q schedReg irredTblReg seedsReg base seeds e ∧
                                    e rEH = valOfNat (botExp q h) ∧ e rQH = valOfNat qH ∧
                                    e rJc = valOfNat (Round.jcL q h) ∧ e rOff = valOfNat (2 ^ Round.hcL q h) ∧
                                    ∃ (nextMats : Fin (nodeCnt q (Depth.kk q + 1 - (h + 1))) → DyadicMat (2 ^ Round.bB q (h + 1))),
                                      e rCurDescs = valOfFinVec (valOfFDesc (h + 1)) (fun idx : Fin (nodeCnt q (Depth.kk q + 1 - (h + 1))) =>
                                        genDC hq (Round.gS q) (h + 1) (streeAt seeds (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx)
                                          (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - (h + 1)) (h + 1) (by omega) idx)
                                          (omAt ωs (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx)) ∧
                                      e rCurMats = valOfFinVec valOfDyadicMat nextMats ∧
                                      (∀ idx, matToIx hq hh (nextMats idx).toMat =
                                          Round.blk (Round.gS q) (Round.alS q) (h + 1)
                                            (basesTC hq (h + 1) (streeAt seeds (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx))
                                            (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - (h + 1)) (h + 1) (by omega) idx)
                                            (omAt ωs (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx) ∧
                                        ‖(nextMats idx).toMat‖ ≤ 1 ∧ (∀ r c, (nextMats idx r c).e = botExp q (h + 1)) ∧
                                        (nextMats idx).maxBitLen ≤ botExp q (h + 1) + 2)) ?_ ?_
                                · intro e ⟨hF, hEH, hQH, hHc, hJc, nm, hCD, hCM, hNok⟩
                                  have hv : (evalExpr e (.shiftL (.const 1) (.var rHc))).1 = valOfNat (2 ^ Round.hcL q h) := by
                                    simp only [evalExpr, hHc, valOfNat, Int.toNat_natCast, one_mul, Nat.cast_pow, Nat.cast_ofNat]
                                  have hc : (evalExpr e (.shiftL (.const 1) (.var rHc))).2 =
                                      3 + ((Round.hcL q h).size + 2) + 3 + Round.hcL q h + 1 := by
                                    simp only [evalExpr, hHc, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
                                      Int.toNat_natCast, Int.natAbs_one, nat_size_one]
                                  refine ⟨⟨hFix_set e rOff ⟨by omega, by omega⟩ (by omega) _ hF,
                                    by rw [envSet_ne _ (by omega), hEH], by rw [envSet_ne _ (by omega), hQH],
                                    by rw [envSet_ne _ (by omega), hJc], by rw [envSet_self, hv], nm,
                                    by rw [envSet_ne _ (by omega), hCD], by rw [envSet_ne _ (by omega), hCM], hNok⟩, ?_⟩
                                  rw [hc]
                                  have hs1 := hsz_le (Round.hcL q h) (le_trans hhc_le hq_le_bm)
                                  dsimp only [B_exp]; nlinarith only [hs1, hhc_le, hq_le_bm, hbm_sq]
                                · refine detSpec_step_assign (B₁ := B_exp)
                                    (Mid := fun e => buFix q schedReg irredTblReg seedsReg base seeds e ∧
                                      e rQH = valOfNat qH ∧ e rOff = valOfNat (2 ^ Round.hcL q h) ∧
                                      e rDesc = valOfNat (3 * (botExp q h + Round.jcL q h + 1) + 1) ∧
                                      ∃ (nextMats : Fin (nodeCnt q (Depth.kk q + 1 - (h + 1))) → DyadicMat (2 ^ Round.bB q (h + 1))),
                                        e rCurDescs = valOfFinVec (valOfFDesc (h + 1)) (fun idx : Fin (nodeCnt q (Depth.kk q + 1 - (h + 1))) =>
                                          genDC hq (Round.gS q) (h + 1) (streeAt seeds (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx)
                                            (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - (h + 1)) (h + 1) (by omega) idx)
                                            (omAt ωs (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx)) ∧
                                        e rCurMats = valOfFinVec valOfDyadicMat nextMats ∧
                                        (∀ idx, matToIx hq hh (nextMats idx).toMat =
                                            Round.blk (Round.gS q) (Round.alS q) (h + 1)
                                              (basesTC hq (h + 1) (streeAt seeds (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx))
                                              (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - (h + 1)) (h + 1) (by omega) idx)
                                              (omAt ωs (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx) ∧
                                          ‖(nextMats idx).toMat‖ ≤ 1 ∧ (∀ r c, (nextMats idx r c).e = botExp q (h + 1)) ∧
                                          (nextMats idx).maxBitLen ≤ botExp q (h + 1) + 2)) ?_ ?_
                                  · intro e ⟨hF, hEH, hQH, hJc, hOff, nm, hCD, hCM, hNok⟩
                                    obtain ⟨hv1, hc1⟩ := evalExpr_add_nat e (.var rEH) (.var rJc) (botExp q h) (Round.jcL q h) hEH hJc
                                    obtain ⟨hv2, hc2⟩ := evalExpr_add_nat e _ (.const 1) (botExp q h + Round.jcL q h) 1 hv1 rfl
                                    obtain ⟨hv3, hc3⟩ := evalExpr_mul_nat e (.const 3) _ 3 (botExp q h + Round.jcL q h + 1) rfl hv2
                                    obtain ⟨hv4, hc4⟩ := evalExpr_add_nat e _ (.const 1) (3 * (botExp q h + Round.jcL q h + 1)) 1 hv3 rfl
                                    refine ⟨⟨hFix_set e rDesc ⟨by omega, by omega⟩ (by omega) _ hF,
                                      by rw [envSet_ne _ (by omega), hQH], by rw [envSet_ne _ (by omega), hOff],
                                      by rw [envSet_self, hv4], nm,
                                      by rw [envSet_ne _ (by omega), hCD], by rw [envSet_ne _ (by omega), hCM], hNok⟩, ?_⟩
                                    rw [hc4, hc3, hc2, hc1]
                                    have heE : (evalExpr e (.var rEH)).2 = (botExp q h).size + 2 := by simp only [evalExpr, hEH, bitLen_valOfNat]
                                    have heJ : (evalExpr e (.var rJc)).2 = (Round.jcL q h).size + 2 := by simp only [evalExpr, hJc, bitLen_valOfNat]
                                    have he1 : (evalExpr e (.const 1)).2 = 3 := by simp only [evalExpr, Val.bitLen_int]; decide
                                    have he3 : (evalExpr e (.const 3)).2 = 4 := by simp only [evalExpr, Val.bitLen_int]; decide
                                    have hb1 : (valOfNat 1).bitLen = 3 := by simp only [valOfNat, Val.bitLen_int]; decide
                                    have hb3 : (valOfNat 3).bitLen = 4 := by simp only [valOfNat, Val.bitLen_int]; decide
                                    rw [heE, heJ, he1, he3, hb1, hb3, bitLen_valOfNat, bitLen_valOfNat, bitLen_valOfNat,
                                      bitLen_valOfNat, bitLen_valOfNat]
                                    have s1 := hsz_le (botExp q h) heMax_h
                                    have s2 := hsz_le (Round.jcL q h) (le_trans hjc_le hq_le_bm)
                                    have s3 := hsz_le (botExp q h + Round.jcL q h) (by omega)
                                    have s4 := hsz_le (botExp q h + Round.jcL q h + 1) (by omega)
                                    have s5 := hsz_le (3 * (botExp q h + Round.jcL q h + 1)) (by omega)
                                    dsimp only [B_exp]; nlinarith only [s1, s2, s3, s4, s5, hbm_sq]
                                  · refine detSpec_step_assign (B₁ := B_exp)
                                      (Mid := fun e => buFix q schedReg irredTblReg seedsReg base seeds e ∧
                                        e rOff = valOfNat (2 ^ Round.hcL q h) ∧
                                        e rDesc = valOfNat (3 * (botExp q h + Round.jcL q h + 1) + 1) ∧
                                        e rSd = valOfNat (8 * (Round.tW q * qH)) ∧
                                        ∃ (nextMats : Fin (nodeCnt q (Depth.kk q + 1 - (h + 1))) → DyadicMat (2 ^ Round.bB q (h + 1))),
                                          e rCurDescs = valOfFinVec (valOfFDesc (h + 1)) (fun idx : Fin (nodeCnt q (Depth.kk q + 1 - (h + 1))) =>
                                            genDC hq (Round.gS q) (h + 1) (streeAt seeds (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx)
                                              (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - (h + 1)) (h + 1) (by omega) idx)
                                              (omAt ωs (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx)) ∧
                                          e rCurMats = valOfFinVec valOfDyadicMat nextMats ∧
                                          (∀ idx, matToIx hq hh (nextMats idx).toMat =
                                              Round.blk (Round.gS q) (Round.alS q) (h + 1)
                                                (basesTC hq (h + 1) (streeAt seeds (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx))
                                                (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - (h + 1)) (h + 1) (by omega) idx)
                                                (omAt ωs (h + 1) (Depth.kk q + 1 - (h + 1)) (by omega) idx) ∧
                                            ‖(nextMats idx).toMat‖ ≤ 1 ∧ (∀ r c, (nextMats idx r c).e = botExp q (h + 1)) ∧
                                            (nextMats idx).maxBitLen ≤ botExp q (h + 1) + 2)) ?_ ?_
                                    · intro e ⟨hF, hQH, hOff, hDesc, nm, hCD, hCM, hNok⟩
                                      obtain ⟨hv1, hc1⟩ := evalExpr_mul_nat e (.var rTW) (.var rQH) (Round.tW q) qH hF.2.2.2.2.2 hQH
                                      obtain ⟨hv2, hc2⟩ := evalExpr_mul_nat e (.const 8) _ 8 (Round.tW q * qH) rfl hv1
                                      refine ⟨⟨hFix_set e rSd ⟨by omega, by omega⟩ (by omega) _ hF,
                                        by rw [envSet_ne _ (by omega), hOff], by rw [envSet_ne _ (by omega), hDesc],
                                        by rw [envSet_self, hv2], nm,
                                        by rw [envSet_ne _ (by omega), hCD], by rw [envSet_ne _ (by omega), hCM], hNok⟩, ?_⟩
                                      rw [hc2, hc1]
                                      have heT : (evalExpr e (.var rTW)).2 = (Round.tW q).size + 2 := by
                                        dsimp only [evalExpr, rTW]; rw [hF.2.2.2.2.2, bitLen_valOfNat]
                                      have heQ : (evalExpr e (.var rQH)).2 = qH.size + 2 := by
                                        simp only [evalExpr, hQH, bitLen_valOfNat]
                                      have he8 : (evalExpr e (.const 8)).2 = 6 := by simp only [evalExpr, Val.bitLen_int]; decide
                                      have hb8 : (valOfNat 8).bitLen = 6 := by simp only [valOfNat, Val.bitLen_int]; decide
                                      rw [heT, heQ, he8, hb8, bitLen_valOfNat, bitLen_valOfNat, bitLen_valOfNat]
                                      have ht_le : Round.tW q ≤ botExpMax q := by
                                        have h1 : 1 ≤ qH := Nat.pos_of_ne_zero (Round.qW_ne_zero hq hh)
                                        have h2 : Round.tW q ≤ Round.tW q * qH := Nat.le_mul_of_pos_right _ h1
                                        omega
                                      have s1 := hsz_le (Round.tW q) ht_le
                                      have s2 := hsz_le qH (le_trans (uB_add_bB_le_l hq hh) hq_le_bm)
                                      have s3 := hsz_le (Round.tW q * qH) (by omega)
                                      have hm1 : ((Round.tW q).size + 2) * (qH.size + 2) ≤ (botExpMax q + 20) ^ 2 := by
                                        have ha : (Round.tW q).size + 2 ≤ botExpMax q + 20 := by omega
                                        have hb : qH.size + 2 ≤ botExpMax q + 20 := by omega
                                        rw [sq]; exact Nat.mul_le_mul ha hb
                                      dsimp only [B_exp]; nlinarith only [s1, s2, s3, hm1, hbm_sq]
                                    · refine detSpec_last_assign (B := B_exp) ?_
                                      intro e ⟨hF, hOff, hDesc, hSd, nm, hCD, hCM, hNok⟩
                                      obtain ⟨hv1, hc1⟩ := evalExpr_mul_nat e (.var rOff) (.var rDesc)
                                        (2 ^ Round.hcL q h) (3 * (botExp q h + Round.jcL q h + 1) + 1) hOff hDesc
                                      obtain ⟨hv2, hc2⟩ := evalExpr_add_nat e _ (.const 4) _ 4 hv1 rfl
                                      obtain ⟨hv3, hc3⟩ := evalExpr_add_nat e _ (.var rSd) _ (8 * (Round.tW q * qH)) hv2 hSd
                                      have hbot_eq : 2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) + 4 +
                                          8 * (Round.tW q * qH) = botExp q (h + 1) := by
                                        change _ = 2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) + 4 +
                                          2 * (4 * Round.tW q * (Round.uB q h + Round.bB q h))
                                        dsimp only [qH]; ring
                                      rw [hbot_eq] at hv3
                                      refine ⟨⟨hFix_set e rEH ⟨by omega, by omega⟩ (by omega) _ hF, hh, nm,
                                        by rw [envSet_self, hv3], by rw [envSet_ne _ (by omega), hCD],
                                        by rw [envSet_ne _ (by omega), hCM], hNok⟩, ?_⟩
                                      rw [hc3, hc2, hc1]
                                      have heO : (evalExpr e (.var rOff)).2 = (2 ^ Round.hcL q h).size + 2 := by
                                        simp only [evalExpr, hOff, bitLen_valOfNat]
                                      have heD : (evalExpr e (.var rDesc)).2 =
                                          (3 * (botExp q h + Round.jcL q h + 1) + 1).size + 2 := by
                                        simp only [evalExpr, hDesc, bitLen_valOfNat]
                                      have heS : (evalExpr e (.var rSd)).2 = (8 * (Round.tW q * qH)).size + 2 := by
                                        simp only [evalExpr, hSd, bitLen_valOfNat]
                                      have he4 : (evalExpr e (.const 4)).2 = 5 := by simp only [evalExpr, Val.bitLen_int]; decide
                                      have hb4 : (valOfNat 4).bitLen = 5 := by simp only [valOfNat, Val.bitLen_int]; decide
                                      rw [heO, heD, heS, he4, hb4, bitLen_valOfNat, bitLen_valOfNat, bitLen_valOfNat,
                                        bitLen_valOfNat, bitLen_valOfNat]
                                      have s1 := hsz_le (2 ^ Round.hcL q h) h2hc_le
                                      have s2 := hsz_le (3 * (botExp q h + Round.jcL q h + 1) + 1) hDesc_le
                                      have s3 := hsz_le (8 * (Round.tW q * qH)) hSd_le
                                      have s4 := hsz_le (2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1)) hProd_le
                                      have s5 := hsz_le (2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) + 4) (by
                                        have : 2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) + 4 ≤ botExp q (h + 1) := by
                                          change _ ≤ 2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) + 4 +
                                            2 * (4 * Round.tW q * (Round.uB q h + Round.bB q h))
                                          omega
                                        omega)
                                      have hm1 : ((2 ^ Round.hcL q h).size + 2) *
                                          ((3 * (botExp q h + Round.jcL q h + 1) + 1).size + 2) ≤ (botExpMax q + 20) ^ 2 := by
                                        have ha : (2 ^ Round.hcL q h).size + 2 ≤ botExpMax q + 20 := by omega
                                        have hb : (3 * (botExp q h + Round.jcL q h + 1) + 1).size + 2 ≤ botExpMax q + 20 := by omega
                                        rw [sq]; exact Nat.mul_le_mul ha hb
                                      dsimp only [B_exp]; nlinarith only [s1, s2, s3, s4, s5, hm1, hbm_sq]

private lemma bu_leaf_init_ok {q : ℕ} (hq : 4095 ≤ q) (seeds : SeedLevels q)
    (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1))
    (leafTgts : Fin (nodeCnt q (Depth.kk q + 1)) → DyadicMat (2 ^ Depth.bexp q))
    (ωs : Fin (nodeCnt q (Depth.kk q + 1)) → (Sec5.LQ (Round.shp q) → Bool))
    (hLeafEq : ∀ k : Fin (nodeCnt q (Depth.kk q + 1)),
      let T' : DyadicMat (2 ^ Round.bB q 0) :=
        Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
          (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
      matToIx hq (Nat.zero_le _) T'.toMat =
        nodeTgtAt hq seeds A_ix (Depth.kk q + 1) 0 (by omega) k)
    (hLeafTauK : ∀ k : Fin (nodeCnt q (Depth.kk q + 1)),
      let T' : DyadicMat (2 ^ Round.bB q 0) :=
        Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
          (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
      Round.tau (Round.shp q).b (matToIx hq (Nat.zero_le _) T'.toMat) ≤ 2 * Round.lamS q 0)
    (k : Fin (nodeCnt q (Depth.kk q + 1 - 0))) :
    let T' : DyadicMat (2 ^ Round.bB q 0) :=
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
    let lm : DyadicMat (2 ^ Depth.bexp q) :=
      leafMatOfInts (2 ^ Depth.bexp q) (Round.gridExp q) (fun p =>
        Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) (ωs k)
          (Prog.coordOf (Depth.bexp q) p.val))
    let cm : DyadicMat (2 ^ Round.bB q 0) :=
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) lm
    matToIx hq (Nat.zero_le _) cm.toMat =
      Round.blk (Round.gS q) (Round.alS q) 0
        (basesTC hq 0 (streeAt seeds 0 (Depth.kk q + 1 - 0) (by omega) k))
        (nodeTgtAt hq seeds A_ix (Depth.kk q + 1 - 0) 0 (by omega) k)
        (omAt ωs 0 (Depth.kk q + 1 - 0) (by omega) k) ∧
    ‖cm.toMat‖ ≤ 1 ∧ (∀ r c, (cm r c).e = botExp q 0) ∧ cm.maxBitLen ≤ botExp q 0 + 2 := by
  intro T' lm cm
  have htot := leaf_tot_le_two_pow_gridExp hq (matToIx hq (Nat.zero_le _) T'.toMat) (hLeafTauK k) (ωs k)
  have hnorm_l : ‖lm.toMat‖ ≤ 1 := leafMatOfInts_norm_le_one hq (leafTgts k) (ωs k) htot
  have hnorm_c : ‖cm.toMat‖ ≤ 1 := by
    have hre : ‖cm.toMat‖ = ‖lm.toMat‖ := by
      change ‖Matrix.reindex (finCongr _) (finCongr _) lm.toMat‖ = ‖lm.toMat‖
      exact Round.normB_reindex _ _
    rw [hre]; exact hnorm_l
  have hcm_e : ∀ r c, (cm r c).e = botExp q 0 := fun r c => by
    change (lm ((finCongr (congrArg (2 ^ ·) (bB_zero q).symm)).symm r)
      ((finCongr (congrArg (2 ^ ·) (bB_zero q).symm)).symm c)).e = Round.gridExp q
    exact leafMatOfInts_e (2 ^ Depth.bexp q) (Round.gridExp q) _ _ _
  have hmb_c : cm.maxBitLen ≤ botExp q 0 + 2 := by
    have := dyadicMat_maxBitLen_le_of_norm cm (botExp q 0) 1 hcm_e (by simpa using hnorm_c)
    rwa [nat_size_one] at this
  refine ⟨?_, hnorm_c, hcm_e, hmb_c⟩
  have hlm_t := leafMatOfInts_toMat hq (leafTgts k) (ωs k)
  change matToIx hq (Nat.zero_le _) cm.toMat =
    Round.blk (Round.gS q) (Round.alS q) 0 () (nodeTgtAt hq seeds A_ix (Depth.kk q + 1) 0 (by omega) k) (ωs k)
  rw [hlm_t, hLeafEq k]; rfl

/-- Certified deterministic specification of `progEvalBottomUp`: recovers the exact root
description `x = genDC ...` and exact root dyadic block `B` satisfying
`B.toOpFin q = Precision.progBlock (finUnitC x)`, `‖B.toMat - A.toMat‖ = ‖decBlockC hq x - A_ix‖`,
and `B.maxBitLen ≤ botExp q (kk q + 1) + 2`. -/
theorem progEvalBottomUp_spec {q : ℕ} (hq : 4095 ≤ q)
    (schedReg irredTblReg seedsReg leafDescsReg leafMatsReg outXReg outBReg base : ℕ)
    (seeds : SeedLevels q) (A : DyadicMat (2 ^ q))
    (leafTgts : Fin (nodeCnt q (Depth.kk q + 1)) → DyadicMat (2 ^ Depth.bexp q))
    (ωs : Fin (nodeCnt q (Depth.kk q + 1)) → (Sec5.LQ (Round.shp q) → Bool))
    (hLeafTau : Round.LeafTau (Round.alS q) (2 * Round.lamS q 0) (Depth.kk q + 1)
      (basesTC hq (Depth.kk q + 1) (rootSTree seeds))
      (matToIx hq le_rfl (DyadicMat.toMat (Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) A))))
    (hLeafEq : ∀ k : Fin (nodeCnt q (Depth.kk q + 1)),
      let T' : DyadicMat (2 ^ Round.bB q 0) :=
        Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
          (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
      matToIx hq (Nat.zero_le _) T'.toMat =
        nodeTgtAt hq seeds
          (matToIx hq le_rfl (DyadicMat.toMat (Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
            (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) A)))
          (Depth.kk q + 1) 0 (by omega) k)
    (hLeafTauK : ∀ k : Fin (nodeCnt q (Depth.kk q + 1)),
      let T' : DyadicMat (2 ^ Round.bB q 0) :=
        Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
          (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
      Round.tau (Round.shp q).b (matToIx hq (Nat.zero_le _) T'.toMat) ≤ 2 * Round.lamS q 0)
    (hs_out : OutBlock schedReg base 94) (hi_out : OutBlock irredTblReg base 94)
    (hsd_out : OutBlock seedsReg base 94) (hld_out : OutBlock leafDescsReg base 94)
    (hlm_out : OutBlock leafMatsReg base 94) (hox_out : OutBlock outXReg base 94)
    (hox_ne_ob : outXReg ≠ outBReg) :
    let A' : DyadicMat (2 ^ Round.bB q (Depth.kk q + 1)) :=
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) A
    let A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1) := matToIx hq le_rfl A'.toMat
    let L := nodeCnt q (Depth.kk q + 1)
    let T' : Fin L → DyadicMat (2 ^ Round.bB q 0) := fun k =>
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
    let leafDescs : Fin L → Bits (Fin (Round.KL q)) := fun k =>
      Micro.encLB 7 (Depth.bexp q) (Round.KL q)
        (Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) (T' k).toMat) (ωs k))
    let leafMats : Fin L → DyadicMat (2 ^ Depth.bexp q) := fun k =>
      leafMatOfInts (2 ^ Depth.bexp q) (Round.gridExp q) (fun p =>
        Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) (T' k).toMat) (ωs k)
          (Prog.coordOf (Depth.bexp q) p.val))
    let x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1) :=
      genDC hq (Round.gS q) (Depth.kk q + 1) (rootSTree seeds) A_ix
        (omAt ωs (Depth.kk q + 1) 0 (by omega) ⟨0, nodeCnt_pos q 0⟩)
    DetSpec (progEvalBottomUp schedReg irredTblReg seedsReg leafDescsReg leafMatsReg outXReg outBReg base)
      (fun env => env schedReg = valOfSchedule q ∧ env irredTblReg = valOfIrredTable q ∧
        env seedsReg = valOfSeedLevels seeds ∧
        env leafDescsReg = valOfFinVec valOfBits leafDescs ∧
        env leafMatsReg = valOfFinVec valOfDyadicMat leafMats)
      (fun _ env' => ∃ B : DyadicMat (2 ^ q),
        env' outXReg = valOfFDesc (Depth.kk q + 1) x ∧
        env' outBReg = valOfDyadicMat B ∧
        B.toOpFin q = Precision.progBlock (finUnitC x) ∧
        ‖B.toMat - A.toMat‖ = ‖decBlockC hq x - A_ix‖ ∧
        ‖B.toMat‖ ≤ 1 ∧
        (∀ r c, (B r c).e = botExp q (Depth.kk q + 1)) ∧
        B.maxBitLen ≤ botExp q (Depth.kk q + 1) + 2)
      (fun _ => costEvalBottomUp q) := by
  intro A' A_ix L T' leafDescs leafMats x
  unfold progEvalBottomUp costEvalBottomUp
  let rKk := base; let rKk1 := base + 1; let rTW := base + 2; let rEH := base + 3
  let rCurDescs := base + 4; let rCurMats := base + 5; let rH := base + 6
  let kk := Depth.kk q; let kk1 := kk + 1; let N := 2 ^ q
  let B_d := (95 + 5 * q) * (N + 1) ^ 2
  let B_m := 5 * (N + 1) ^ 2 * (botExpMax q + 12)
  have hne : ∀ reg, OutBlock reg base 94 → ∀ r, InBlock r base 94 → reg ≠ r :=
    fun _ ho _ hr => outBlock_ne_inBlock ho hr
  have hkk1_le : kk1 ≤ q + 1 := kk_succ_le q
  have hSched_bl : (valOfSchedule q).bitLen ≤ 300 * (q + 2) ^ 2 := bitLen_valOfSchedule_le hq
  obtain ⟨xsSched, hSched_eq, hxs2, hxs3, hxs4⟩ :
      ∃ xs : List Val, valOfSchedule q = Val.arr xs ∧
        xs.getD 2 (.int 0) = valOfNat kk ∧
        xs.getD 3 (.int 0) = valOfNat (Round.tW q) ∧
        xs.getD 4 (.int 0) = valOfNat (gridExpC q) := ⟨_, rfl, rfl, rfl, rfl⟩
  have hSget : ∀ (e : ℕ → Val) (idx : ℕ) (hi : idx ≤ 4) (hS : e schedReg = valOfSchedule q),
      (evalExpr e (.get (.var schedReg) (.const (idx : ℤ)))).1 = xsSched.getD idx (.int 0) ∧
      (evalExpr e (.get (.var schedReg) (.const (idx : ℤ)))).2 ≤ 620 * (q + 2) ^ 2 := by
    intro e idx hi hS
    obtain ⟨hv, hc⟩ := evalExpr_get_arr e (.var schedReg) (.const (idx : ℤ)) xsSched idx
      (by simp only [evalExpr, hS, hSched_eq]) rfl
    refine ⟨hv, ?_⟩
    rw [hc]
    have hbl : (Val.arr xsSched).bitLen ≤ 300 * (q + 2) ^ 2 := by rw [← hSched_eq]; exact hSched_bl
    have hisz : idx.size ≤ 3 := Nat.size_le.mpr (by omega)
    have he1 : (evalExpr e (.var schedReg)).2 = (Val.arr xsSched).bitLen := by
      simp only [evalExpr, hS, hSched_eq]
    have he2 : (evalExpr e (.const (idx : ℤ))).2 = idx.size + 2 := by
      simp only [evalExpr, Val.bitLen_int, Int.natAbs_natCast]
    rw [he1, he2, bitLen_valOfNat]
    have hq2 : 1 ≤ (q + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith only [hbl, hisz, hq2]
  have hHeight_mods : ∀ r ∈ (buHeightBody schedReg irredTblReg seedsReg base).mods,
      InBlock r base 94 ∧ base + 3 ≤ r ∧ r ≠ rH := by
    intro r hr
    unfold buHeightBody buNodeBody at hr
    simp only [progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      hIn | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · rcases hIn with rfl | hNB
      · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      · rcases hNB with rfl | rfl | rfl | rfl | hP | rfl | hW1 | hW2 | hN4 | rfl
        · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        · rcases progPackNodeDesc_mods _ _ _ _ _ _ _ r hP with rfl | ⟨ha, hb⟩ <;>
            exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        · rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r hW1 with rfl | ⟨ha, hb⟩ <;>
            exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        · rcases progEvalPolyWalshFlat_mods _ _ _ _ _ _ r hW2 with rfl | ⟨ha, hb⟩ <;>
            exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        · rcases progEvalNode4Scale_mods _ _ _ _ _ _ _ _ _ _ _ r hN4 with rfl | ⟨ha, hb⟩ <;>
            exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have hFix_set : ∀ e r, InBlock r base 94 → base + 3 ≤ r → ∀ v,
      buFix q schedReg irredTblReg seedsReg base seeds e →
      buFix q schedReg irredTblReg seedsReg base seeds (envSet e r v) := by
    intro e r hr hge v ⟨f1, f2, f3, f4, f5, f6⟩
    exact ⟨by rw [envSet_ne _ (hne _ hs_out _ hr), f1],
      by rw [envSet_ne _ (hne _ hi_out _ hr), f2],
      by rw [envSet_ne _ (hne _ hsd_out _ hr), f3],
      by rw [envSet_ne _ (by omega), f4], by rw [envSet_ne _ (by omega), f5],
      by rw [envSet_ne _ (by omega), f6]⟩
  have hForH := detSpec_for rH rKk1 kk1 (buHeightBody schedReg irredTblReg seedsReg base)
    (buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs) (buBHeight q) (by omega)
    (fun hm => (hHeight_mods rH hm).2.2 rfl)
    (fun hm => by have := (hHeight_mods rKk1 hm).2.1; omega)
    (fun h0 e0 v ⟨hF, hh0, cm, hEH, hCD, hCM, hCok⟩ =>
      ⟨hFix_set e0 rH ⟨by omega, by omega⟩ (by omega) v hF, hh0, cm,
       by rw [envSet_ne _ (by omega), hEH], by rw [envSet_ne _ (by omega), hCD],
       by rw [envSet_ne _ (by omega), hCM], hCok⟩)
    (fun h0 hh0 => progEvalBottomUp_heightStep_spec hq schedReg irredTblReg seedsReg base
      seeds A_ix ωs hs_out hi_out hsd_out h0 hh0)
  -- Initialization chain (6 assigns) ;; hForH ;; 2 output extracts
  dsimp only
  refine detSpec_step_assign (B₁ := 620 * (q + 2) ^ 2)
    (Mid := fun e => e schedReg = valOfSchedule q ∧ e irredTblReg = valOfIrredTable q ∧
      e seedsReg = valOfSeedLevels seeds ∧ e leafDescsReg = valOfFinVec valOfBits leafDescs ∧
      e leafMatsReg = valOfFinVec valOfDyadicMat leafMats ∧ e rKk = valOfNat kk) ?_ ?_
  · intro e ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨hv, hc⟩ := hSget e 2 (by decide) h1
    rw [hxs2] at hv
    exact ⟨⟨by rw [envSet_ne _ (hne _ hs_out _ ⟨by omega, by omega⟩), h1],
      by rw [envSet_ne _ (hne _ hi_out _ ⟨by omega, by omega⟩), h2],
      by rw [envSet_ne _ (hne _ hsd_out _ ⟨by omega, by omega⟩), h3],
      by rw [envSet_ne _ (hne _ hld_out _ ⟨by omega, by omega⟩), h4],
      by rw [envSet_ne _ (hne _ hlm_out _ ⟨by omega, by omega⟩), h5],
      by rw [envSet_self]; simpa using hv⟩, hc⟩
  · refine detSpec_step_assign (B₁ := 2 * q + 10)
      (Mid := fun e => e schedReg = valOfSchedule q ∧ e irredTblReg = valOfIrredTable q ∧
        e seedsReg = valOfSeedLevels seeds ∧ e leafDescsReg = valOfFinVec valOfBits leafDescs ∧
        e leafMatsReg = valOfFinVec valOfDyadicMat leafMats ∧ e rKk = valOfNat kk ∧
        e rKk1 = valOfNat kk1) ?_ ?_
    · intro e ⟨h1, h2, h3, h4, h5, h6⟩
      obtain ⟨hv, hc⟩ := evalExpr_add_nat e (.var rKk) (.const 1) kk 1 h6 rfl
      have hkk_sz : kk.size ≤ q := le_trans (nat_size_le_self kk) (by omega)
      refine ⟨⟨by rw [envSet_ne _ (hne _ hs_out _ ⟨by omega, by omega⟩), h1],
        by rw [envSet_ne _ (hne _ hi_out _ ⟨by omega, by omega⟩), h2],
        by rw [envSet_ne _ (hne _ hsd_out _ ⟨by omega, by omega⟩), h3],
        by rw [envSet_ne _ (hne _ hld_out _ ⟨by omega, by omega⟩), h4],
        by rw [envSet_ne _ (hne _ hlm_out _ ⟨by omega, by omega⟩), h5],
        by rw [envSet_ne _ (by omega), h6], by rw [envSet_self, hv]⟩, ?_⟩
      rw [hc]
      have he1 : (evalExpr e (.var rKk)).2 = kk.size + 2 := by simp only [evalExpr, h6, bitLen_valOfNat]
      have he2 : (evalExpr e (.const 1)).2 = 3 := by simp only [evalExpr, Val.bitLen_int]; decide
      rw [he1, he2, bitLen_valOfNat, bitLen_valOfNat, nat_size_one]; omega
    · refine detSpec_step_assign (B₁ := 620 * (q + 2) ^ 2)
        (Mid := fun e => buFix q schedReg irredTblReg seedsReg base seeds e ∧
          e leafDescsReg = valOfFinVec valOfBits leafDescs ∧
          e leafMatsReg = valOfFinVec valOfDyadicMat leafMats) ?_ ?_
      · intro e ⟨h1, h2, h3, h4, h5, h6, h7⟩
        obtain ⟨hv, hc⟩ := hSget e 3 (by decide) h1
        rw [hxs3] at hv
        exact ⟨⟨⟨by rw [envSet_ne _ (hne _ hs_out _ ⟨by omega, by omega⟩), h1],
          by rw [envSet_ne _ (hne _ hi_out _ ⟨by omega, by omega⟩), h2],
          by rw [envSet_ne _ (hne _ hsd_out _ ⟨by omega, by omega⟩), h3],
          by rw [envSet_ne _ (by omega), h6], by rw [envSet_ne _ (by omega), h7],
          by rw [envSet_self]; simpa using hv⟩,
          by rw [envSet_ne _ (hne _ hld_out _ ⟨by omega, by omega⟩), h4],
          by rw [envSet_ne _ (hne _ hlm_out _ ⟨by omega, by omega⟩), h5]⟩, hc⟩
      · refine detSpec_step_assign (B₁ := 620 * (q + 2) ^ 2)
          (Mid := fun e => buFix q schedReg irredTblReg seedsReg base seeds e ∧
            e leafDescsReg = valOfFinVec valOfBits leafDescs ∧
            e leafMatsReg = valOfFinVec valOfDyadicMat leafMats ∧
            e rEH = valOfNat (botExp q 0)) ?_ ?_
        · intro e ⟨hF, hLD, hLM⟩
          obtain ⟨hv, hc⟩ := hSget e 4 (by decide) hF.1
          rw [hxs4, gridExpC_eq] at hv
          exact ⟨⟨hFix_set e rEH ⟨by omega, by omega⟩ (by omega) _ hF,
            by rw [envSet_ne _ (hne _ hld_out _ ⟨by omega, by omega⟩), hLD],
            by rw [envSet_ne _ (hne _ hlm_out _ ⟨by omega, by omega⟩), hLM],
            by rw [envSet_self]; exact hv⟩, hc⟩
        · refine detSpec_step_assign (B₁ := B_d)
            (Mid := fun e => buFix q schedReg irredTblReg seedsReg base seeds e ∧
              e leafMatsReg = valOfFinVec valOfDyadicMat leafMats ∧
              e rEH = valOfNat (botExp q 0) ∧
              e rCurDescs = valOfFinVec (valOfFDesc 0) (fun k : Fin (nodeCnt q (kk1 - 0)) =>
                genDC hq (Round.gS q) 0 (streeAt seeds 0 (kk1 - 0) (by omega) k)
                  (nodeTgtAt hq seeds A_ix (kk1 - 0) 0 (by omega) k)
                  (omAt ωs 0 (kk1 - 0) (by omega) k))) ?_ ?_
          · intro e ⟨hF, hLD, hLM, hEH⟩
            have hld_eq : valOfFinVec valOfBits leafDescs =
                valOfFinVec (valOfFDesc 0) (fun k : Fin (nodeCnt q (kk1 - 0)) =>
                  genDC hq (Round.gS q) 0 (streeAt seeds 0 (kk1 - 0) (by omega) k)
                    (nodeTgtAt hq seeds A_ix (kk1 - 0) 0 (by omega) k)
                    (omAt ωs 0 (kk1 - 0) (by omega) k)) := by
              unfold valOfFinVec; apply congrArg Val.arr; apply List.ext_getElem
              · simp only [List.length_map, List.length_ofFn]; rfl
              · intro idx hi1 hi2
                simp only [List.length_map, List.length_ofFn] at hi1 hi2
                rw [List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
                change valOfBits (leafDescs ⟨idx, hi1⟩) =
                  valOfBits (Micro.encLB 7 (Depth.bexp q) (Round.KL q)
                    (Round.nqG (enc0LC q) (Round.gS q)
                      (nodeTgtAt hq seeds A_ix (Depth.kk q + 1) 0 (by omega) ⟨idx, hi1⟩) (ωs ⟨idx, hi1⟩)))
                dsimp only [leafDescs]; rw [hLeafEq ⟨idx, hi1⟩]
            let f0 : Fin (nodeCnt q (kk1 - 0)) → Round.FDesc (polyWalshFamC q) 0 := fun k =>
              genDC hq (Round.gS q) 0 (streeAt seeds 0 (kk1 - 0) (by omega) k)
                (nodeTgtAt hq seeds A_ix (kk1 - 0) 0 (by omega) k)
                (omAt ωs 0 (kk1 - 0) (by omega) k)
            have hbl := bu_descs_bl hq (Nat.zero_le _) L le_rfl f0
            have hp_d : partialRow (fun k => valOfFDesc 0 (f0 k)) L le_rfl = valOfFinVec (valOfFDesc 0) f0 :=
              partialRow_valOfFinVec (valOfFDesc 0) f0
            rw [hp_d, ← hld_eq] at hbl
            refine ⟨⟨hFix_set e rCurDescs ⟨by omega, by omega⟩ (by omega) _ hF,
              by rw [envSet_ne _ (hne _ hlm_out _ ⟨by omega, by omega⟩), hLM],
              by rw [envSet_ne _ (by omega), hEH],
              by rw [envSet_self]; simp only [evalExpr, hLD, hld_eq]⟩,
              by simp only [evalExpr, hLD]; exact hbl⟩
          · refine detSpec_step_assign (B₁ := B_m)
              (Mid := fun e => buOuterInv hq schedReg irredTblReg seedsReg base seeds A_ix ωs 0 e ∧
                e rKk1 = valOfNat kk1) ?_ ?_
            · intro e ⟨hF, hLM, hEH, hCD⟩
              let curMats0 : Fin (nodeCnt q (kk1 - 0)) → DyadicMat (2 ^ Round.bB q 0) := fun k =>
                Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
                  (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafMats k)
              have hlm_eq : valOfFinVec valOfDyadicMat leafMats = valOfFinVec valOfDyadicMat curMats0 := by
                unfold valOfFinVec; apply congrArg Val.arr; apply List.ext_getElem
                · simp only [List.length_map, List.length_ofFn]; rfl
                · intro idx hi1 hi2
                  simp only [List.length_map, List.length_ofFn] at hi1 hi2
                  rw [List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
                  exact (valOfDyadicMat_finCongr _ _).symm
              have hcm0_ok := fun k => bu_leaf_init_ok hq seeds A_ix leafTgts ωs hLeafEq hLeafTauK k
              have hbl := bu_mats_bl hq (Nat.zero_le _) L le_rfl curMats0 (fun k => (hcm0_ok k).2.2.2)
              have hp_m : partialRow (fun k => valOfDyadicMat (curMats0 k)) L le_rfl =
                  valOfFinVec valOfDyadicMat curMats0 := partialRow_valOfFinVec valOfDyadicMat curMats0
              rw [hp_m, ← hlm_eq] at hbl
              refine ⟨⟨⟨hFix_set e rCurMats ⟨by omega, by omega⟩ (by omega) _ hF, Nat.zero_le _, curMats0,
                by rw [envSet_ne _ (by omega), hEH], by rw [envSet_ne _ (by omega), hCD],
                by rw [envSet_self]; simp only [evalExpr, hLM, hlm_eq], hcm0_ok⟩,
                by rw [envSet_ne _ (by omega)]; exact hF.2.2.2.2.1⟩,
                by simp only [evalExpr, hLM]; exact hbl⟩
            · refine detSpec_step hForH
                (Mid := fun e => ∃ B : DyadicMat (2 ^ q),
                  e rCurDescs = valOfFinVec (valOfFDesc kk1) (fun _ : Fin 1 => x) ∧
                  e rCurMats = valOfFinVec valOfDyadicMat (fun _ : Fin 1 => B) ∧
                  B.toOpFin q = Precision.progBlock (finUnitC x) ∧
                  ‖B.toMat - A.toMat‖ = ‖decBlockC hq x - A_ix‖ ∧
                  ‖B.toMat‖ ≤ 1 ∧ (∀ r c, (B r c).e = botExp q kk1) ∧
                  B.maxBitLen ≤ botExp q kk1 + 2)
                (fun _ e₁ _ ⟨⟨_, _, curMatsR, _, hCD, hCM, hRok⟩, _, _⟩ _ => by
                  have hsub0 : kk1 - kk1 = 0 := Nat.sub_self kk1
                  let idx0 : Fin (nodeCnt q (kk1 - kk1)) := ⟨0, by rw [hsub0]; exact nodeCnt_pos q 0⟩
                  let B0 : DyadicMat (2 ^ Round.bB q kk1) := curMatsR idx0
                  let B : DyadicMat (2 ^ q) :=
                    Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q)))
                      (finCongr (congrArg (2 ^ ·) (bB_root q))) B0
                  have hCD_eq : valOfFinVec (valOfFDesc kk1) (fun p : Fin (nodeCnt q (kk1 - kk1)) =>
                        genDC hq (Round.gS q) kk1 (streeAt seeds kk1 (kk1 - kk1) (by omega) p)
                          (nodeTgtAt hq seeds A_ix (kk1 - kk1) kk1 (by omega) p)
                          (omAt ωs kk1 (kk1 - kk1) (by omega) p)) =
                      valOfFinVec (valOfFDesc kk1) (fun _ : Fin 1 => x) := by
                    unfold valOfFinVec; apply congrArg Val.arr; apply List.ext_getElem
                    · simp only [List.length_map, List.length_ofFn]; change nodeCnt q (kk1 - kk1) = 1; rw [hsub0]; rfl
                    · intro j hj1 hj2
                      simp only [List.length_map, List.length_ofFn] at hj1 hj2
                      rw [List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
                      have hj0 : j = 0 := by omega
                      subst hj0
                      have hg : ∀ (d0 : ℕ) (hd0 : d0 = 0) (hs : d0 + kk1 = kk1) (h0 : 0 < nodeCnt q d0),
                          genDC hq (Round.gS q) kk1 (streeAt seeds kk1 d0 hs ⟨0, h0⟩)
                            (nodeTgtAt hq seeds A_ix d0 kk1 hs ⟨0, h0⟩)
                            (omAt ωs kk1 d0 hs ⟨0, h0⟩) = x := by
                        intro d0 hd0; subst hd0; intros; rfl
                      exact congrArg (valOfFDesc kk1) (hg (kk1 - kk1) hsub0 (by omega) hj1)
                  have hCM_eq : valOfFinVec valOfDyadicMat curMatsR =
                      valOfFinVec valOfDyadicMat (fun _ : Fin 1 => B) := by
                    unfold valOfFinVec; apply congrArg Val.arr; apply List.ext_getElem
                    · simp only [List.length_map, List.length_ofFn]; change nodeCnt q (kk1 - kk1) = 1; rw [hsub0]; rfl
                    · intro j hj1 hj2
                      simp only [List.length_map, List.length_ofFn] at hj1 hj2
                      rw [List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
                      have hj0 : j = 0 := by omega
                      subst hj0
                      exact (valOfDyadicMat_finCongr _ B0).symm
                  have hB'_eq : Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
                      (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) B = B0 := by
                    ext r c; simp [B, Matrix.reindex_apply]
                  have hB0_blk : matToIx hq le_rfl B0.toMat = decBlockC hq x := by
                    have h1 := (hRok idx0).1
                    have hg : ∀ (d0 : ℕ) (hd0 : d0 = 0) (hs : d0 + kk1 = kk1) (h0 : 0 < nodeCnt q d0),
                        Round.blk (Round.gS q) (Round.alS q) kk1
                          (basesTC hq kk1 (streeAt seeds kk1 d0 hs ⟨0, h0⟩))
                          (nodeTgtAt hq seeds A_ix d0 kk1 hs ⟨0, h0⟩)
                          (omAt ωs kk1 d0 hs ⟨0, h0⟩) =
                        Round.blk (Round.gS q) (Round.alS q) kk1
                          (basesTC hq kk1 (rootSTree seeds)) A_ix
                          (omAt ωs kk1 0 (by omega) ⟨0, nodeCnt_pos q 0⟩) := by
                      intro d0 hd0; subst hd0; intros; rfl
                    rw [hg (kk1 - kk1) hsub0 (by omega) idx0.isLt] at h1
                    rw [h1, ← decBlockC_genDC hq (rootSTree seeds) A_ix hLeafTau]
                  have hOpFin : B.toOpFin q = Precision.progBlock (finUnitC x) := by
                    rw [progBlock_finUnitC_eq_iff hq x B]
                    have hre : Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
                        (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) B.toMat = B0.toMat := by
                      rw [← hB'_eq]; rfl
                    rw [hre, hB0_blk]
                  have hErr : ‖B.toMat - A.toMat‖ = ‖decBlockC hq x - A_ix‖ := by
                    have hre : ‖B.toMat - A.toMat‖ = ‖B0.toMat - A'.toMat‖ := by
                      have hsub_re : B0.toMat - A'.toMat =
                          Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
                            (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) (B.toMat - A.toMat) := by
                        ext r c; simp [B, A', Matrix.reindex_apply, DyadicMat.toMat]
                      rw [hsub_re]; exact (Round.normB_reindex _ _).symm
                    rw [hre, ← norm_matToIx hq le_rfl (B0.toMat - A'.toMat), matToIx_sub, hB0_blk]
                  have hNormB : ‖B.toMat‖ ≤ 1 := by
                    have hre : ‖B.toMat‖ = ‖B0.toMat‖ := by
                      change ‖Matrix.reindex (finCongr _) (finCongr _) B0.toMat‖ = ‖B0.toMat‖
                      exact Round.normB_reindex _ _
                    rw [hre]; exact (hRok idx0).2.1
                  have hMbB : B.maxBitLen ≤ botExp q kk1 + 2 := by
                    have hg : ∀ {a c : ℕ} (hac : a = c) (Y : DyadicMat a),
                        DyadicMat.maxBitLen (Matrix.reindex (finCongr hac) (finCongr hac) Y) = Y.maxBitLen := by
                      intro a c hac; subst hac; intros; rfl
                    rw [hg _ B0]; exact (hRok idx0).2.2.2
                  exact ⟨B, hCD.trans hCD_eq, hCM.trans hCM_eq, hOpFin, hErr, hNormB,
                    fun r c => (hRok idx0).2.2.1 _ _, hMbB⟩) ?_
              -- Final two extracts: outXReg := get rCurDescs 0; outBReg := get rCurMats 0
              · refine detSpec_step_assign (B₁ := 2 * B_d + 20)
                  (Mid := fun e => ∃ B : DyadicMat (2 ^ q),
                    e outXReg = valOfFDesc kk1 x ∧
                    e rCurMats = valOfFinVec valOfDyadicMat (fun _ : Fin 1 => B) ∧
                    B.toOpFin q = Precision.progBlock (finUnitC x) ∧
                    ‖B.toMat - A.toMat‖ = ‖decBlockC hq x - A_ix‖ ∧
                    ‖B.toMat‖ ≤ 1 ∧ (∀ r c, (B r c).e = botExp q kk1) ∧
                    B.maxBitLen ≤ botExp q kk1 + 2) ?_ ?_
                · intro e ⟨B, hCD, hCM, hOp, hErr, hN, hE, hMb⟩
                  obtain ⟨hv, hc⟩ := evalExpr_get_valOfFinVec (valOfFDesc kk1) (fun _ : Fin 1 => x)
                    e (.var rCurDescs) (.const 0) (by decide) hCD rfl
                  have hbl : (valOfFinVec (valOfFDesc kk1) (fun _ : Fin 1 => x)).bitLen ≤ B_d := by
                    have h1 := bitLen_valOfFinVec_le (enc := valOfFDesc kk1) (f := fun _ : Fin 1 => x)
                      (B := (90 + 5 * q) * (N + 1) ^ 2) (fun _ => by
                        have hf := bitLen_valOfFDesc_le hq kk1 le_rfl x
                        have h85 : 85 + 5 * kk1 ≤ 90 + 5 * q := by omega
                        have hsq : (2 ^ Round.bB q kk1) ^ 2 ≤ (N + 1) ^ 2 := by
                          rw [bB_root q]; exact Nat.pow_le_pow_left (by dsimp only [N]; omega) 2
                        exact le_trans hf (Nat.mul_le_mul h85 hsq))
                    have hN1 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
                    dsimp only [B_d]; nlinarith only [h1, hN1]
                  refine ⟨⟨B, by rw [envSet_self, hv],
                    by rw [envSet_ne _ (hne outXReg hox_out rCurMats ⟨by omega, by omega⟩).symm, hCM],
                    hOp, hErr, hN, hE, hMb⟩, ?_⟩
                  rw [hc]
                  have he1 : (evalExpr e (.var rCurDescs)).2 =
                      (valOfFinVec (valOfFDesc kk1) (fun _ : Fin 1 => x)).bitLen := by
                    simp only [evalExpr, hCD]
                  have he0 : (evalExpr e (.const 0)).2 = 2 := by simp only [evalExpr, Val.bitLen_int]; decide
                  have hb0 : (valOfNat 0).bitLen = 2 := by simp only [valOfNat, Val.bitLen_int]; decide
                  rw [he1, he0, hb0]; omega
                · refine detSpec_last_assign (B := 2 * B_m + 20) ?_
                  intro e ⟨B, hOX, hCM, hOp, hErr, hN, hE, hMb⟩
                  obtain ⟨hv, hc⟩ := evalExpr_get_valOfFinVec valOfDyadicMat (fun _ : Fin 1 => B)
                    e (.var rCurMats) (.const 0) (by decide) hCM rfl
                  have hbl : (valOfFinVec valOfDyadicMat (fun _ : Fin 1 => B)).bitLen ≤ B_m := by
                    have hemax : botExp q kk1 ≤ botExpMax q := botExp_le_botExpMax hq le_rfl
                    have h1 := bitLen_valOfFinVec_le (enc := valOfDyadicMat) (f := fun _ : Fin 1 => B)
                      (B := 4 * (N + 1) ^ 2 * (botExpMax q + 12)) (fun _ => by
                        have hbm := bitLen_valOfDyadicMat_le_poly B (b := botExpMax q + 2) (le_trans hMb (by omega))
                        simpa only [N] using hbm)
                    have hN1 : 4 ≤ (N + 1) ^ 2 := by
                      have : 2 ≤ N + 1 := by dsimp only [N]; have := @Nat.one_le_two_pow q; omega
                      nlinarith only [this]
                    have hm1 : 1 ≤ botExpMax q + 12 := by omega
                    dsimp only [B_m, N] at h1 hN1 ⊢; nlinarith only [h1, hN1, hm1]
                  refine ⟨⟨B, by rw [envSet_ne _ hox_ne_ob, hOX], by rw [envSet_self, hv],
                    hOp, hErr, hN, hE, hMb⟩, ?_⟩
                  rw [hc]
                  have he1 : (evalExpr e (.var rCurMats)).2 =
                      (valOfFinVec valOfDyadicMat (fun _ : Fin 1 => B)).bitLen := by
                    simp only [evalExpr, hCM]
                  have he0 : (evalExpr e (.const 0)).2 = 2 := by simp only [evalExpr, Val.bitLen_int]; decide
                  have hb0 : (valOfNat 0).bitLen = 2 := by simp only [valOfNat, Val.bitLen_int]; decide
                  rw [he1, he0, hb0]; omega

attribute [irreducible] progEvalBottomUp

end LeafRoundingAndBottomUp

/-! ## Section 5: Root retry loop, polynomial cost domination, and top-level theorems -/

section RootRetryAndMain

attribute [local irreducible]
  progSchedule progRootTest

private lemma leafTau_of_root {q : ℕ} (hq : 4095 ≤ q) (seeds : SeedLevels q)
    (A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1)) :
    ∀ (d h : ℕ) (hdh : d + h = Depth.kk q + 1),
      Round.LeafTau (Round.alS q) (2 * Round.lamS q 0) (Depth.kk q + 1)
        (basesTC hq (Depth.kk q + 1) (rootSTree seeds)) A_ix →
      ∀ (p : Fin (nodeCnt q d)),
        Round.LeafTau (Round.alS q) (2 * Round.lamS q 0) h
          (basesTC hq h (streeAt seeds h d hdh p)) (nodeTgtAt hq seeds A_ix d h hdh p)
  | 0, h, hdh, hLT, p => by
    have hp0 : p = ⟨0, nodeCnt_pos q 0⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt)
    subst hp0
    have hh : h = Depth.kk q + 1 := by omega
    subst hh; exact hLT
  | d + 1, h, hdh, hLT, k => by
    let R := (Round.shp q).R h
    have hR : 0 < R := (Round.shp q).hR h
    have hRR : 0 < R * R := Nat.mul_pos hR hR
    have hhd : Depth.kk q - d = h := by omega
    have hk_mul : k.val < (R * R) * nodeCnt q d := by
      have hk := k.isLt; unfold nodeCnt at hk; rw [hhd, mul_comm] at hk; exact hk
    let pVal := k.val / (R * R)
    have hp : pVal < nodeCnt q d := Nat.div_lt_of_lt_mul hk_mul
    let rem := k.val % (R * R)
    have hrem : rem < R * R := Nat.mod_lt _ hRR
    let i : Fin R := ⟨rem / R, Nat.div_lt_of_lt_mul hrem⟩
    let j : Fin R := ⟨rem % R, Nat.mod_lt _ hR⟩
    let p : Fin (nodeCnt q d) := ⟨pVal, hp⟩
    have hk_eq : k = ⟨childIdx q h p.val i.val j.val, childIdx_lt (by omega) p i j⟩ := by
      apply Fin.ext
      change k.val = pVal * (R * R) + (rem / R) * R + rem % R
      have h1 := Nat.div_add_mod k.val (R * R)
      have h2 := Nat.div_add_mod rem R
      dsimp only [pVal, rem] at h1 h2 ⊢
      nlinarith only [h1, h2]
    have hPar := leafTau_of_root hq seeds A_ix d (h + 1) (by omega) hLT p (i, j)
    rw [hk_eq]
    rw [nodeTgtAt_child hq seeds A_ix (show d + (h + 1) = Depth.kk q + 1 by omega) p i j]
    exact hPar

private lemma costRootTest_mono_b {m b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    costRootTest m b₁ ≤ costRootTest m b₂ := by
  unfold costRootTest costMatBinOpD
  have h1 : 600 * (m + 1) ^ 4 * (b₁ + 4) ≤ 600 * (m + 1) ^ 4 * (b₂ + 4) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 := costOpNormSqTest_mono (m := m) (bN₁ := 1) (bN₂ := 1) (bD₁ := 25) (bD₂ := 25)
    (show 2 * b₁ ≤ 2 * b₂ by omega) le_rfl le_rfl
  omega

/-- Single randomized leaf-rounding + deterministic bottom-up evaluation + deterministic root
accuracy test attempt. Uses 98 scratch registers `[base, base + 98)`. -/
def progRoundAndEvalAttempt
    (aReg schedReg irredTblReg seedsReg leafTgtsReg outXReg outBReg outOkReg base : ℕ) : RandomProg :=
  let rB := base
  let rM := base + 1
  let rLDescs := base + 2
  let rLMats := base + 3
  let sub := base + 4
  .seq (.assign rB (.get (.get (.var schedReg) (.const 11)) (.const 0)))
    (.seq (.assign rM (.get (.var schedReg) (.const 4)))
      (.seq (progRoundAllLeaves rB rM leafTgtsReg rLDescs rLMats sub)
        (.seq (progEvalBottomUp schedReg irredTblReg seedsReg rLDescs rLMats outXReg outBReg sub).lift
          (progRootTest aReg outBReg outOkReg sub).lift)))

lemma progRoundAndEvalAttempt_mods
    (aReg schedReg irredTblReg seedsReg leafTgtsReg outXReg outBReg outOkReg base : ℕ) :
    ∀ r ∈ (progRoundAndEvalAttempt aReg schedReg irredTblReg seedsReg leafTgtsReg
        outXReg outBReg outOkReg base).mods,
      r = outXReg ∨ r = outBReg ∨ r = outOkReg ∨ InBlock r base 98 := by
  intro r hr
  unfold progRoundAndEvalAttempt at hr
  simp only [mods_seq, mods_assign, Stmt.mods_lift, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | hRL | hBU | hRT
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · rcases progRoundAllLeaves_mods _ _ _ _ _ _ r hRL with rfl | rfl | ⟨ha, hb⟩ <;>
      exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · rcases progEvalBottomUp_mods _ _ _ _ _ _ _ _ r hBU with rfl | rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · rcases progRootTest_mods _ _ _ _ r hRT with rfl | ⟨ha, hb⟩
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- Uniform expected bit-cost bound for one root rounding/evaluation/verification attempt. -/
noncomputable def costRoundAndEvalAttempt (q bA : ℕ) : ℕ :=
  1 + 950 * (q + 2) ^ 2 +
    (1 + 950 * (q + 2) ^ 2 +
      (1 + costRoundAllLeaves q bA +
        (1 + costEvalBottomUp q + costRootTest (2 ^ q) (max bA (botExpMax q + 2)))))

/-- Combined Las Vegas correctness, expected cost, and `≥ 1/2` acceptance probability of one
`progRoundAndEvalAttempt` call on a balanced tree `seeds`. -/
theorem progRoundAndEvalAttempt_spec_and_prob {q : ℕ} (hq : 4095 ≤ q)
    (aReg schedReg irredTblReg seedsReg leafTgtsReg outXReg outBReg outOkReg base : ℕ)
    (A : DyadicMat (2 ^ q)) (seeds : SeedLevels q)
    (leafTgts : Fin (nodeCnt q (Depth.kk q + 1)) → DyadicMat (2 ^ Depth.bexp q))
    (hFixed :
      let A' : DyadicMat (2 ^ Round.bB q (Depth.kk q + 1)) :=
        Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
          (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) A
      Round.Fixed (Round.alS q) (Round.aS q) (Depth.kk q + 1)
        (basesTC hq (Depth.kk q + 1) (rootSTree seeds)) (matToIx hq le_rfl A'.toMat))
    (hLeafTau :
      let A' : DyadicMat (2 ^ Round.bB q (Depth.kk q + 1)) :=
        Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
          (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) A
      Round.LeafTau (Round.alS q) (2 * Round.lamS q 0) (Depth.kk q + 1)
        (basesTC hq (Depth.kk q + 1) (rootSTree seeds)) (matToIx hq le_rfl A'.toMat))
    (hLeaves :
      let A' : DyadicMat (2 ^ Round.bB q (Depth.kk q + 1)) :=
        Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
          (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) A
      ∀ k : Fin (nodeCnt q (Depth.kk q + 1)),
        let T' : DyadicMat (2 ^ Round.bB q 0) :=
          Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
            (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
        matToIx hq (Nat.zero_le _) T'.toMat =
          nodeTgtAt hq seeds (matToIx hq le_rfl A'.toMat) (Depth.kk q + 1) 0 (by omega) k ∧
        (leafTgts k).maxBitLen ≤ bTop q A.maxBitLen)
    (ha_out : OutBlock aReg base 98) (hs_out : OutBlock schedReg base 98)
    (hi_out : OutBlock irredTblReg base 98) (hsd_out : OutBlock seedsReg base 98)
    (hlt_out : OutBlock leafTgtsReg base 98)
    (hox_out : OutBlock outXReg base 98) (hob_out : OutBlock outBReg base 98)
    (hok_out : OutBlock outOkReg base 98)
    (hox_ne_ob : outXReg ≠ outBReg) (hox_ne_ok : outXReg ≠ outOkReg) (hob_ne_ok : outBReg ≠ outOkReg)
    (hox_ne_a : outXReg ≠ aReg) (hob_ne_a : outBReg ≠ aReg) :
    let Pre : (ℕ → Val) → Prop := fun env =>
      env aReg = valOfDyadicMat A ∧ env schedReg = valOfSchedule q ∧
      env irredTblReg = valOfIrredTable q ∧ env seedsReg = valOfSeedLevels seeds ∧
      env leafTgtsReg = valOfFinVec valOfDyadicMat leafTgts
    LVSpec (progRoundAndEvalAttempt aReg schedReg irredTblReg seedsReg leafTgtsReg
        outXReg outBReg outOkReg base) Pre
      (fun _ env' => ∃ (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
          (B : DyadicMat (2 ^ q)),
        env' outXReg = valOfFDesc (Depth.kk q + 1) x ∧
        env' outBReg = valOfDyadicMat B ∧
        B.toOpFin q = Precision.progBlock (finUnitC x) ∧
        B.maxBitLen ≤ botExp q (Depth.kk q + 1) + 2 ∧
        IsBoolFlag (env' outOkReg) (‖B.toMat - A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4))
      (fun _ => (costRoundAndEvalAttempt q A.maxBitLen : ENNReal)) ∧
    ∀ env, Pre env →
      ENNReal.ofReal (1 / 2) ≤
        probEvent_env (progRoundAndEvalAttempt aReg schedReg irredTblReg seedsReg leafTgtsReg
          outXReg outBReg outOkReg base) env (fun env' => env' outOkReg = .int 1) := by
  intro Pre
  let rB := base; let rM := base + 1; let rLDescs := base + 2
  let rLMats := base + 3; let sub := base + 4
  let A' : DyadicMat (2 ^ Round.bB q (Depth.kk q + 1)) :=
    Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
      (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) A
  let A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1) := matToIx hq le_rfl A'.toMat
  let L := nodeCnt q (Depth.kk q + 1)
  let b := 2 ^ Depth.bexp q
  let m := Round.gridExp q
  let T' : Fin L → DyadicMat (2 ^ Round.bB q 0) := fun k =>
    Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
      (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
  let bitsOf : Fin L → (Sec5.LQ (Round.shp q) → Bool) → Bits (Fin (Round.KL q)) := fun k ω =>
    Micro.encLB 7 (Depth.bexp q) (Round.KL q)
      (Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) (T' k).toMat) ω)
  let matOf : Fin L → (Sec5.LQ (Round.shp q) → Bool) → DyadicMat b := fun k ω =>
    leafMatOfInts b m (fun p =>
      Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) (T' k).toMat) ω
        (Prog.coordOf (Depth.bexp q) p.val))
  have hLeafTauK : ∀ k : Fin L,
      Round.tau (Round.shp q).b (matToIx hq (Nat.zero_le _) (T' k).toMat) ≤ 2 * Round.lamS q 0 := by
    intro k
    rw [(hLeaves k).1]
    exact leafTau_of_root hq seeds A_ix (Depth.kk q + 1) 0 (by omega) hLeafTau k
  have hne : ∀ reg, OutBlock reg base 98 → ∀ r, InBlock r base 98 → reg ≠ r :=
    fun _ ho _ hr => outBlock_ne_inBlock ho hr
  have hSched_bl : (valOfSchedule q).bitLen ≤ 300 * (q + 2) ^ 2 := bitLen_valOfSchedule_le hq
  obtain ⟨xsSched, hSched_eq, hxs_len, hxs4, hxs11⟩ :
      ∃ xs : List Val, valOfSchedule q = Val.arr xs ∧ xs.length = 13 ∧
        xs.getD 4 (.int 0) = valOfNat (gridExpC q) ∧
        xs.getD 11 (.int 0) = valOfFinVec valOfNat (fun j : Fin (Depth.kk q + 2) => 2 ^ Round.bB q j.val) :=
    ⟨_, rfl, rfl, rfl, rfl⟩
  have hGetB : ∀ e, e schedReg = valOfSchedule q →
      (evalExpr e (.get (.get (.var schedReg) (.const 11)) (.const 0))).1 = valOfNat b ∧
      (evalExpr e (.get (.get (.var schedReg) (.const 11)) (.const 0))).2 ≤ 950 * (q + 2) ^ 2 := by
    intro e hS
    obtain ⟨hv1, hc1⟩ := evalExpr_get_arr e (.var schedReg) (.const 11) xsSched 11
      (by simp only [evalExpr, hS, hSched_eq]) rfl
    rw [hxs11] at hv1
    obtain ⟨hv2, hc2⟩ := evalExpr_get_valOfFinVec valOfNat
      (fun j : Fin (Depth.kk q + 2) => 2 ^ Round.bB q j.val) e
      (.get (.var schedReg) (.const 11)) (.const 0) (Nat.zero_lt_succ _) hv1 rfl
    refine ⟨by rw [hv2, bB_zero], ?_⟩
    rw [hc2, hc1]
    have hbl_xs : (Val.arr xsSched).bitLen ≤ 300 * (q + 2) ^ 2 := by rw [← hSched_eq]; exact hSched_bl
    have hbl_f : (valOfFinVec valOfNat (fun j : Fin (Depth.kk q + 2) => 2 ^ Round.bB q j.val)).bitLen ≤
        (Val.arr xsSched).bitLen := by
      rw [← hxs11]
      have hi : 11 < xsSched.length := by omega
      have h1 : 1 + (xsSched[11]).bitLen ≤ (xsSched.map fun x => 1 + x.bitLen).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨xsSched[11], List.getElem_mem hi, rfl⟩)
      have hgd : xsSched.getD 11 (.int 0) = xsSched[11] := by simp [List.getD, hi]
      rw [hgd, Val.bitLen_arr]; omega
    have he1 : (evalExpr e (.var schedReg)).2 = (Val.arr xsSched).bitLen := by
      simp only [evalExpr, hS, hSched_eq]
    have he11 : (evalExpr e (.const 11)).2 = 6 := by simp only [evalExpr, Val.bitLen_int]; decide
    have hb11 : (valOfNat 11).bitLen = 6 := by simp only [valOfNat, Val.bitLen_int]; decide
    have he0 : (evalExpr e (.const 0)).2 = 2 := by simp only [evalExpr, Val.bitLen_int]; decide
    have hb0 : (valOfNat 0).bitLen = 2 := by simp only [valOfNat, Val.bitLen_int]; decide
    have hq2 : 1 ≤ (q + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [he1, he11, hb11, he0, hb0]; nlinarith only [hbl_xs, hbl_f, hq2]
  have hGetM : ∀ e, e schedReg = valOfSchedule q →
      (evalExpr e (.get (.var schedReg) (.const 4))).1 = valOfNat m ∧
      (evalExpr e (.get (.var schedReg) (.const 4))).2 ≤ 950 * (q + 2) ^ 2 := by
    intro e hS
    obtain ⟨hv, hc⟩ := evalExpr_get_arr e (.var schedReg) (.const 4) xsSched 4
      (by simp only [evalExpr, hS, hSched_eq]) rfl
    rw [hxs4, gridExpC_eq] at hv
    refine ⟨hv, ?_⟩
    rw [hc]
    have hbl_xs : (Val.arr xsSched).bitLen ≤ 300 * (q + 2) ^ 2 := by rw [← hSched_eq]; exact hSched_bl
    have he1 : (evalExpr e (.var schedReg)).2 = (Val.arr xsSched).bitLen := by
      simp only [evalExpr, hS, hSched_eq]
    have he4 : (evalExpr e (.const 4)).2 = 5 := by simp only [evalExpr, Val.bitLen_int]; decide
    have hb4 : (valOfNat 4).bitLen = 5 := by simp only [valOfNat, Val.bitLen_int]; decide
    have hq2 : 1 ≤ (q + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [he1, he4, hb4]; nlinarith only [hbl_xs, hq2]
  have hPre_set : ∀ e r, InBlock r base 98 → ∀ v, Pre e → Pre (envSet e r v) := by
    intro e r hr v ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by rw [envSet_ne _ (hne _ ha_out _ hr), h1],
      by rw [envSet_ne _ (hne _ hs_out _ hr), h2],
      by rw [envSet_ne _ (hne _ hi_out _ hr), h3],
      by rw [envSet_ne _ (hne _ hsd_out _ hr), h4],
      by rw [envSet_ne _ (hne _ hlt_out _ hr), h5]⟩
  have hpow12 : ((2⁻¹ : ℝ) ^ 12 : ℝ) = (2⁻¹ : ℝ) ^ 10 / 4 := by norm_num
  -- Shared deterministic tail spec: BottomUp ;; RootTest
  have hTail_spec : ∀ ωs : Fin L → (Sec5.LQ (Round.shp q) → Bool),
      let x := genDC hq (Round.gS q) (Depth.kk q + 1) (rootSTree seeds) A_ix
        (omAt ωs (Depth.kk q + 1) 0 (by omega) ⟨0, nodeCnt_pos q 0⟩)
      DetSpec (progEvalBottomUp schedReg irredTblReg seedsReg rLDescs rLMats outXReg outBReg sub ;;
          progRootTest aReg outBReg outOkReg sub)
        (fun e => e aReg = valOfDyadicMat A ∧ e schedReg = valOfSchedule q ∧
          e irredTblReg = valOfIrredTable q ∧ e seedsReg = valOfSeedLevels seeds ∧
          e rLDescs = valOfFinVec valOfBits (fun k => bitsOf k (ωs k)) ∧
          e rLMats = valOfFinVec valOfDyadicMat (fun k => matOf k (ωs k)))
        (fun _ e' => ∃ B : DyadicMat (2 ^ q),
          e' outXReg = valOfFDesc (Depth.kk q + 1) x ∧
          e' outBReg = valOfDyadicMat B ∧
          B.toOpFin q = Precision.progBlock (finUnitC x) ∧
          ‖B.toMat - A.toMat‖ = ‖decBlockC hq x - A_ix‖ ∧
          B.maxBitLen ≤ botExp q (Depth.kk q + 1) + 2 ∧
          IsBoolFlag (e' outOkReg) (‖B.toMat - A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4))
        (fun _ => 1 + costEvalBottomUp q + costRootTest (2 ^ q) (max A.maxBitLen (botExpMax q + 2))) := by
    intro ωs x
    have hBU := progEvalBottomUp_spec hq schedReg irredTblReg seedsReg rLDescs rLMats outXReg outBReg sub
      seeds A leafTgts ωs hLeafTau (fun k => (hLeaves k).1) hLeafTauK
      (outBlock_sub hs_out (by omega)) (outBlock_sub hi_out (by omega))
      (outBlock_sub hsd_out (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (outBlock_sub hox_out (by omega)) hox_ne_ob
    refine detSpec_step (detSpec_weaken hBU (fun e h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
        (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
      (Mid := fun e => e aReg = valOfDyadicMat A ∧ ∃ B : DyadicMat (2 ^ q),
        e outXReg = valOfFDesc (Depth.kk q + 1) x ∧ e outBReg = valOfDyadicMat B ∧
        B.toOpFin q = Precision.progBlock (finUnitC x) ∧
        ‖B.toMat - A.toMat‖ = ‖decBlockC hq x - A_ix‖ ∧
        B.maxBitLen ≤ botExp q (Depth.kk q + 1) + 2) ?_ ?_
    · intro e e₁ hIn ⟨B, hOX, hOB, hOp, hErr, _, _, hMb⟩ hfr
      have ha_notin : aReg ∉ (progEvalBottomUp schedReg irredTblReg seedsReg rLDescs rLMats outXReg outBReg sub).mods := by
        intro hm
        rcases progEvalBottomUp_mods _ _ _ _ _ _ _ _ aReg hm with h | h | ⟨ha, hb⟩
        · exact hox_ne_a h.symm
        · exact hob_ne_a h.symm
        · exact hne aReg ha_out aReg ⟨by omega, by omega⟩ rfl
      exact ⟨by rw [hfr aReg ha_notin]; exact hIn.1, B, hOX, hOB, hOp, hErr, hMb⟩
    · intro e ⟨hAe, B, hOX, hOB, hOp, hErr, hMb⟩
      have hRT := progRootTest_norm_spec aReg outBReg outOkReg sub (2 ^ q) A B
        (outBlock_sub ha_out (by omega))
      obtain ⟨n, hdone, hflag, hfr, hcost⟩ := hRT e ⟨hAe, hOB⟩
      have hox_notin : outXReg ∉ (progRootTest aReg outBReg outOkReg sub).mods := by
        intro hm
        rcases progRootTest_mods _ _ _ _ outXReg hm with h | ⟨ha, hb⟩
        · exact hox_ne_ok h
        · exact hne outXReg hox_out outXReg ⟨by omega, by omega⟩ rfl
      have hob_notin : outBReg ∉ (progRootTest aReg outBReg outOkReg sub).mods := by
        intro hm
        rcases progRootTest_mods _ _ _ _ outBReg hm with h | ⟨ha, hb⟩
        · exact hob_ne_ok h
        · exact hne outBReg hob_out outBReg ⟨by omega, by omega⟩ rfl
      have hMb_max : max A.maxBitLen B.maxBitLen ≤ max A.maxBitLen (botExpMax q + 2) := by
        have := botExp_le_botExpMax hq le_rfl
        omega
      refine ⟨n, hdone, ⟨B, by rw [hfr outXReg hox_notin, hOX],
        by rw [hfr outBReg hob_notin, hOB], hOp, hErr, hMb,
        by rw [hpow12] at hflag; exact hflag⟩, hfr,
        le_trans hcost (costRootTest_mono_b hMb_max)⟩
  constructor
  -- Part 1: LVSpec
  · unfold progRoundAndEvalAttempt
    have hCast : ((1 : ENNReal) + ((950 * (q + 2) ^ 2 : ℕ) : ENNReal) +
        ((1 : ENNReal) + ((950 * (q + 2) ^ 2 : ℕ) : ENNReal) +
          ((1 : ENNReal) + (costRoundAllLeaves q A.maxBitLen : ENNReal) +
            ((1 : ENNReal) + (costEvalBottomUp q : ENNReal) +
              (costRootTest (2 ^ q) (max A.maxBitLen (botExpMax q + 2)) : ENNReal))))) =
        (costRoundAndEvalAttempt q A.maxBitLen : ENNReal) := by
      unfold costRoundAndEvalAttempt; push_cast; ring
    rw [← hCast]
    refine lvSpec_step_assign (B₁ := 950 * (q + 2) ^ 2) (Mid := fun e => Pre e ∧ e rB = valOfNat b) ?_ ?_
    · intro e hP
      obtain ⟨hv, hc⟩ := hGetB e hP.2.1
      exact ⟨⟨hPre_set e rB ⟨by omega, by omega⟩ _ hP, by rw [envSet_self, hv]⟩, hc⟩
    · refine lvSpec_step_assign (B₁ := 950 * (q + 2) ^ 2)
        (Mid := fun e => Pre e ∧ e rB = valOfNat b ∧ e rM = valOfNat m) ?_ ?_
      · intro e ⟨hP, hBe⟩
        obtain ⟨hv, hc⟩ := hGetM e hP.2.1
        exact ⟨⟨hPre_set e rM ⟨by omega, by omega⟩ _ hP, by rw [envSet_ne _ (by omega), hBe],
          by rw [envSet_self, hv]⟩, hc⟩
      · have hRL := progRoundAllLeaves_lv_spec hq rB rM leafTgtsReg rLDescs rLMats sub A.maxBitLen
          leafTgts hLeafTauK (fun k => (hLeaves k).2)
          (Or.inl (by omega)) (Or.inl (by omega)) (outBlock_sub hlt_out (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (by omega)
        refine lvSpec_step (lvSpec_weaken hRL (fun e h => ⟨h.2.1, h.2.2, h.1.2.2.2.2⟩)
            (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
          (Mid := fun e => e aReg = valOfDyadicMat A ∧ e schedReg = valOfSchedule q ∧
            e irredTblReg = valOfIrredTable q ∧ e seedsReg = valOfSeedLevels seeds ∧
            ∃ ωs : Fin L → (Sec5.LQ (Round.shp q) → Bool),
              e rLDescs = valOfFinVec valOfBits (fun k => bitsOf k (ωs k)) ∧
              e rLMats = valOfFinVec valOfDyadicMat (fun k => matOf k (ωs k))) ?_ ?_
        · intro e e₁ ⟨hP, _, _⟩ ⟨ωs, hD, hM⟩ hfr
          have hnot : ∀ r, OutBlock r base 98 →
              r ∉ (progRoundAllLeaves rB rM leafTgtsReg rLDescs rLMats sub).mods := by
            intro r ho hm
            rcases progRoundAllLeaves_mods _ _ _ _ _ _ r hm with rfl | rfl | ⟨ha, hb⟩ <;>
              exact hne _ ho _ ⟨by omega, by omega⟩ rfl
          exact ⟨by rw [hfr aReg (hnot aReg ha_out)]; exact hP.1,
            by rw [hfr schedReg (hnot schedReg hs_out)]; exact hP.2.1,
            by rw [hfr irredTblReg (hnot irredTblReg hi_out)]; exact hP.2.2.1,
            by rw [hfr seedsReg (hnot seedsReg hsd_out)]; exact hP.2.2.2.1, ωs, hD, hM⟩
        · have hTailLV : LVSpec (.seq (progEvalBottomUp schedReg irredTblReg seedsReg rLDescs rLMats outXReg outBReg sub).lift
                (progRootTest aReg outBReg outOkReg sub).lift)
              (fun e => e aReg = valOfDyadicMat A ∧ e schedReg = valOfSchedule q ∧
                e irredTblReg = valOfIrredTable q ∧ e seedsReg = valOfSeedLevels seeds ∧
                ∃ ωs : Fin L → (Sec5.LQ (Round.shp q) → Bool),
                  e rLDescs = valOfFinVec valOfBits (fun k => bitsOf k (ωs k)) ∧
                  e rLMats = valOfFinVec valOfDyadicMat (fun k => matOf k (ωs k)))
              (fun _ env' => ∃ (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) (B : DyadicMat (2 ^ q)),
                env' outXReg = valOfFDesc (Depth.kk q + 1) x ∧
                env' outBReg = valOfDyadicMat B ∧
                B.toOpFin q = Precision.progBlock (finUnitC x) ∧
                B.maxBitLen ≤ botExp q (Depth.kk q + 1) + 2 ∧
                IsBoolFlag (env' outOkReg) (‖B.toMat - A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4))
              (fun _ => (1 : ENNReal) + (costEvalBottomUp q : ENNReal) +
                (costRootTest (2 ^ q) (max A.maxBitLen (botExpMax q + 2)) : ENNReal)) := by
            intro e ⟨hAe, hSe, hIe, hSde, ωs, hD, hM⟩
            have hT := lvSpec_of_det (hTail_spec ωs) e ⟨hAe, hSe, hIe, hSde, hD, hM⟩
            have hlift_eq : (progEvalBottomUp schedReg irredTblReg seedsReg rLDescs rLMats outXReg outBReg sub ;;
                progRootTest aReg outBReg outOkReg sub).lift =
                .seq (progEvalBottomUp schedReg irredTblReg seedsReg rLDescs rLMats outXReg outBReg sub).lift
                  (progRootTest aReg outBReg outOkReg sub).lift := rfl
            rw [hlift_eq] at hT
            refine ⟨hT.1, fun e' hreach => ?_, ?_⟩
            · obtain ⟨⟨B, hOX, hOB, hOp, _, hMb, hFl⟩, hfr⟩ := hT.2.1 e' hreach
              exact ⟨⟨_, B, hOX, hOB, hOp, hMb, hFl⟩, hfr⟩
            · refine le_trans hT.2.2 ?_
              push_cast; exact le_rfl
          exact hTailLV
  -- Part 2: Acceptance probability ≥ 1/2
  · intro env hPre
    unfold probEvent_env progRoundAndEvalAttempt
    rw [haltE_seq, haltE_assign]
    let e1 := envSet env rB (evalExpr env (.get (.get (.var schedReg) (.const 11)) (.const 0))).1
    have hP1 : Pre e1 ∧ e1 rB = valOfNat b :=
      ⟨hPre_set env rB ⟨by omega, by omega⟩ _ hPre, by dsimp only [e1]; rw [envSet_self, (hGetB env hPre.2.1).1]⟩
    change ENNReal.ofReal (1 / 2) ≤ haltE ⟨e1, _, 0⟩ _
    rw [haltE_seq, haltE_assign]
    let e2 := envSet e1 rM (evalExpr e1 (.get (.var schedReg) (.const 4))).1
    have hP2 : Pre e2 ∧ e2 rB = valOfNat b ∧ e2 rM = valOfNat m :=
      ⟨hPre_set e1 rM ⟨by omega, by omega⟩ _ hP1.1, by dsimp only [e2]; rw [envSet_ne _ (by omega), hP1.2],
       by dsimp only [e2]; rw [envSet_self, (hGetM e1 hP1.1.2.1).1]⟩
    change ENNReal.ofReal (1 / 2) ≤ haltE ⟨e2, _, 0⟩ _
    rw [haltE_seq_const]
    -- Pure lower bound indicator `gPure` depending only on registers outside `[sub, sub + 23)`
    let goodOm (ω : Round.Om (Round.shp q) (Depth.kk q + 1)) : Prop :=
      ‖decBlockC hq (genDC hq (Round.gS q) (Depth.kk q + 1) (rootSTree seeds) A_ix ω) - A_ix‖ ≤
        (2⁻¹ : ℝ) ^ 10 / 4
    let gPure (e3 : ℕ → Val) : ENNReal :=
      if e3 aReg = valOfDyadicMat A ∧ e3 schedReg = valOfSchedule q ∧
         e3 irredTblReg = valOfIrredTable q ∧ e3 seedsReg = valOfSeedLevels seeds ∧
         ∃ ωs : Fin L → (Sec5.LQ (Round.shp q) → Bool),
           e3 rLDescs = valOfFinVec valOfBits (fun k => bitsOf k (ωs k)) ∧
           e3 rLMats = valOfFinVec valOfDyadicMat (fun k => matOf k (ωs k)) ∧
           goodOm (omAt ωs (Depth.kk q + 1) 0 (by omega) ⟨0, nodeCnt_pos q 0⟩)
      then 1 else 0
    have hg_inv : ∀ e r, InBlock r sub 23 → ∀ v, gPure (envSet e r v) = gPure e := by
      intro e r ⟨ha, hb⟩ v
      have h1 : aReg ≠ r := hne aReg ha_out r ⟨by omega, by omega⟩
      have h2 : schedReg ≠ r := hne schedReg hs_out r ⟨by omega, by omega⟩
      have h3 : irredTblReg ≠ r := hne irredTblReg hi_out r ⟨by omega, by omega⟩
      have h4 : seedsReg ≠ r := hne seedsReg hsd_out r ⟨by omega, by omega⟩
      have h5 : rLDescs ≠ r := by dsimp only [rLDescs, sub] at ha hb ⊢; omega
      have h6 : rLMats ≠ r := by dsimp only [rLMats, sub] at ha hb ⊢; omega
      dsimp only [gPure]
      rw [envSet_ne _ h1, envSet_ne _ h2, envSet_ne _ h3, envSet_ne _ h4, envSet_ne _ h5, envSet_ne _ h6]
    have hg_le : ∀ e3 (k : ℕ), gPure e3 ≤
        haltE ⟨e3, [.seq (progEvalBottomUp schedReg irredTblReg seedsReg rLDescs rLMats outXReg outBReg sub).lift
            (progRootTest aReg outBReg outOkReg sub).lift], 0⟩
          (fun env₂ _ => if env₂ outOkReg = .int 1 then 1 else 0) := by
      intro e3 k
      dsimp only [gPure]
      split_ifs with hcond
      · rcases hcond with ⟨hAe, hSe, hIe, hSde, ωs, hD, hM, hGood⟩
        obtain ⟨n, hdone, ⟨B, _, _, _, hErr, _, hFl⟩, _, _⟩ :=
          hTail_spec ωs e3 ⟨hAe, hSe, hIe, hSde, hD, hM⟩
        have hlift_eq :
            (.seq (progEvalBottomUp schedReg irredTblReg seedsReg rLDescs rLMats outXReg outBReg sub).lift
              (progRootTest aReg outBReg outOkReg sub).lift : RandomProg) =
            (progEvalBottomUp schedReg irredTblReg seedsReg rLDescs rLMats outXReg outBReg sub ;;
              progRootTest aReg outBReg outOkReg sub).lift := rfl
        rw [hlift_eq, haltE_lift_of_done hdone]
        have hle_err : ‖B.toMat - A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 := by rw [hErr]; exact hGood
        have hok1 : (stepDet^[n] ⟨e3, _, 0⟩).env outOkReg = .int 1 := hFl.2.mpr hle_err
        rw [if_pos hok1]
      · exact bot_le
    have hstep1 : haltE ⟨e2, [progRoundAllLeaves rB rM leafTgtsReg rLDescs rLMats sub], 0⟩
          (fun e3 _ => gPure e3) ≤
        haltE ⟨e2, [progRoundAllLeaves rB rM leafTgtsReg rLDescs rLMats sub], 0⟩
          (fun e3 _ => haltE ⟨e3, [.seq (progEvalBottomUp schedReg irredTblReg seedsReg rLDescs rLMats outXReg outBReg sub).lift
              (progRootTest aReg outBReg outOkReg sub).lift], 0⟩
            (fun env₂ _ => if env₂ outOkReg = .int 1 then 1 else 0)) :=
      haltE_mono_fn _ hg_le
    have hite : (fun (env₂ : ℕ → Val) (_ : ℕ) =>
          @ite ENNReal (env₂ outOkReg = Val.int 1) inferInstance 1 0) =
        (fun (env₂ : ℕ → Val) (_ : ℕ) =>
          @ite ENNReal (env₂ outOkReg = Val.int 1) (Classical.propDecidable _) 1 0) := by
      funext e _; split_ifs <;> rfl
    rw [← hite]
    refine le_trans ?_ hstep1
    rw [progRoundAllLeaves_haltE hq rB rM leafTgtsReg rLDescs rLMats sub leafTgts hLeafTauK
      (Or.inl (by omega)) (Or.inl (by omega)) (outBlock_sub hlt_out (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
      (by omega) (by omega) (hne leafTgtsReg hlt_out rLDescs ⟨by omega, by omega⟩).symm (by omega)
      (by omega) (by omega) (hne leafTgtsReg hlt_out rLMats ⟨by omega, by omega⟩).symm
      e2 gPure hP2.2.1 hP2.2.2 hP2.1.2.2.2.2 hg_inv]
    have hterm_ge : ∀ ωs : Fin L → (Sec5.LQ (Round.shp q) → Bool),
        (if goodOm (omAt ωs (Depth.kk q + 1) 0 (by omega) ⟨0, nodeCnt_pos q 0⟩) then (1 : ENNReal) else 0) ≤
        gPure (envSet (envSet e2 rLDescs (valOfFinVec valOfBits (fun k => bitsOf k (ωs k))))
          rLMats (valOfFinVec valOfDyadicMat (fun k => matOf k (ωs k)))) := by
      intro ωs
      split_ifs with hG
      · dsimp only [gPure]
        rw [if_pos]
        refine ⟨?_, ?_, ?_, ?_, ωs, ?_, ?_, hG⟩
        · rw [envSet_ne _ (hne aReg ha_out rLMats ⟨by omega, by omega⟩),
            envSet_ne _ (hne aReg ha_out rLDescs ⟨by omega, by omega⟩)]; exact hP2.1.1
        · rw [envSet_ne _ (hne schedReg hs_out rLMats ⟨by omega, by omega⟩),
            envSet_ne _ (hne schedReg hs_out rLDescs ⟨by omega, by omega⟩)]; exact hP2.1.2.1
        · rw [envSet_ne _ (hne irredTblReg hi_out rLMats ⟨by omega, by omega⟩),
            envSet_ne _ (hne irredTblReg hi_out rLDescs ⟨by omega, by omega⟩)]; exact hP2.1.2.2.1
        · rw [envSet_ne _ (hne seedsReg hsd_out rLMats ⟨by omega, by omega⟩),
            envSet_ne _ (hne seedsReg hsd_out rLDescs ⟨by omega, by omega⟩)]; exact hP2.1.2.2.2.1
        · rw [envSet_ne _ (by omega), envSet_self]
        · rw [envSet_self]
      · exact bot_le
    have hsum_ge :
        (∑ ωs : Fin L → (Sec5.LQ (Round.shp q) → Bool),
          (∏ k : Fin L, ENNReal.ofReal ((Sec5.leafLaw (Round.gS q)
            (nodeTgtAt hq seeds A_ix (Depth.kk q + 1) 0 (by omega) k)).w (ωs k))) *
          (if goodOm (omAt ωs (Depth.kk q + 1) 0 (by omega) ⟨0, nodeCnt_pos q 0⟩) then (1 : ENNReal) else 0)) ≤
        ∑ ωs : Fin L → (Sec5.LQ (Round.shp q) → Bool),
          (∏ k : Fin L, ENNReal.ofReal ((Sec5.leafLaw (Round.gS q)
            (matToIx hq (Nat.zero_le _) (T' k).toMat)).w (ωs k))) *
          gPure (envSet (envSet e2 rLDescs (valOfFinVec valOfBits (fun k => bitsOf k (ωs k))))
            rLMats (valOfFinVec valOfDyadicMat (fun k => matOf k (ωs k)))) := by
      refine Finset.sum_le_sum fun ωs _ => ?_
      have hprod_eq : (∏ k : Fin L, ENNReal.ofReal ((Sec5.leafLaw (Round.gS q)
            (nodeTgtAt hq seeds A_ix (Depth.kk q + 1) 0 (by omega) k)).w (ωs k))) =
          ∏ k : Fin L, ENNReal.ofReal ((Sec5.leafLaw (Round.gS q)
            (matToIx hq (Nat.zero_le _) (T' k).toMat)).w (ωs k)) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [(hLeaves k).1]
      rw [hprod_eq]
      exact mul_le_mul_left' (hterm_ge ωs) _
    refine le_trans ?_ hsum_ge
    rw [← root_law_sum_eq_flat_prod hq seeds A_ix (fun ω => if goodOm ω then (1 : ENNReal) else 0)]
    have hlaw_P : ENNReal.ofReal ((Round.law (Round.gS q) (Round.alS q) (Depth.kk q + 1)
          (basesTC hq (Depth.kk q + 1) (rootSTree seeds)) A_ix).P {ω | goodOm ω}) =
        ∑ ω : Round.Om (Round.shp q) (Depth.kk q + 1),
          ENNReal.ofReal ((Round.law (Round.gS q) (Round.alS q) (Depth.kk q + 1)
            (basesTC hq (Depth.kk q + 1) (rootSTree seeds)) A_ix).w ω) *
          (if goodOm ω then (1 : ENNReal) else 0) := by
      classical
      unfold FinLaw.P
      rw [ENNReal.ofReal_sum_of_nonneg (fun ω _ => by
        split_ifs
        · exact (Round.law (Round.gS q) (Round.alS q) (Depth.kk q + 1)
            (basesTC hq (Depth.kk q + 1) (rootSTree seeds)) A_ix).nonneg ω
        · exact le_rfl)]
      refine Finset.sum_congr rfl fun ω _ => ?_
      change ENNReal.ofReal (if goodOm ω then _ else 0) = _
      split_ifs <;> simp
    rw [← hlaw_P]
    exact ENNReal.ofReal_le_ofReal (decBlockC_within hq (rootSTree seeds) A_ix hFixed hLeafTau)

attribute [irreducible] progRoundAndEvalAttempt

/-- Register-framed single-program Las Vegas compiler body: takes `q` in `qReg` and `A` in `aReg`,
writes `valOfFDesc (kk q + 1) x` to `outXReg` and `valOfDyadicMat B` to `outBReg`.
Uses 105 scratch registers `[base, base + 105)`. -/
def progCompileSingleBody (qReg aReg outXReg outBReg base : ℕ) : RandomProg :=
  let rSched := base
  let rQArr := base + 1
  let rKk1 := base + 2
  let rIrredTbl := base + 3
  let rSeeds := base + 4
  let rLeafTgts := base + 5
  let rOk := base + 6
  let sub := base + 7
  .seq (progSchedule qReg rSched sub).lift
    (.seq (.assign rQArr (.get (.var rSched) (.const 7)))
      (.seq (.assign rKk1 (.add (.get (.var rSched) (.const 2)) (.const 1)))
        (.seq (progBuildIrredTable rQArr rKk1 rIrredTbl sub).lift
          (.seq (progBuildTree qReg aReg rSched rIrredTbl rSeeds rLeafTgts sub)
            (.seq (.assign rOk (.const 0))
              (.while (.eq (.var rOk) (.const 0))
                (progRoundAndEvalAttempt aReg rSched rIrredTbl rSeeds rLeafTgts outXReg outBReg rOk sub)))))))

lemma progCompileSingleBody_mods (qReg aReg outXReg outBReg base : ℕ) :
    ∀ r ∈ (progCompileSingleBody qReg aReg outXReg outBReg base).mods,
      r = outXReg ∨ r = outBReg ∨ InBlock r base 105 := by
  intro r hr
  unfold progCompileSingleBody at hr
  simp only [mods_seq, mods_while, mods_assign, Stmt.mods_lift, Finset.mem_union,
    Finset.mem_singleton] at hr
  rcases hr with hS | rfl | rfl | hI | hBT | rfl | hAtt
  · rcases progSchedule_mods _ _ _ r hS with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rcases progBuildIrredTable_mods _ _ _ _ r hI with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rcases progBuildTree_mods _ _ _ _ _ _ _ r hBT with rfl | rfl | ⟨ha, hb⟩ <;>
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rcases progRoundAndEvalAttempt_mods _ _ _ _ _ _ _ _ _ r hAtt with rfl | rfl | rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Expected polynomial bit-cost bound for `progCompileSingleBody`. -/
noncomputable def costCompileSingleBody (q bA : ℕ) : ℕ :=
  1 + costSchedule q +
    (1 + 640 * (q + 2) ^ 2 +
      (1 + 640 * (q + 2) ^ 2 +
        (1 + costBuildIrredTable q +
          (1 + costBuildTree q bA +
            (1 + 2 + 2 * (costRoundAndEvalAttempt q bA + retryGuardCost))))))

/-- Certified Las Vegas specification of `progCompileSingleBody`. -/
theorem progCompileSingleBody_spec {q : ℕ} (hq : 4095 ≤ q)
    (qReg aReg outXReg outBReg base : ℕ)
    (A : DyadicMat (2 ^ q)) (hA : ‖A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10)
    (hq_out : OutBlock qReg base 105) (ha_out : OutBlock aReg base 105)
    (hox_out : OutBlock outXReg base 105) (hob_out : OutBlock outBReg base 105)
    (hox_ne_ob : outXReg ≠ outBReg) (hox_ne_a : outXReg ≠ aReg) (hob_ne_a : outBReg ≠ aReg) :
    LVSpec (progCompileSingleBody qReg aReg outXReg outBReg base)
      (fun env => env qReg = valOfNat q ∧ env aReg = valOfDyadicMat A)
      (fun _ env' => ∃ (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
          (B : DyadicMat (2 ^ q)),
        env' outXReg = valOfFDesc (Depth.kk q + 1) x ∧
        env' outBReg = valOfDyadicMat B ∧
        B.toOpFin q = Precision.progBlock (finUnitC x) ∧
        ‖B.toMat - A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 ∧
        B.maxBitLen ≤ botExp q (Depth.kk q + 1) + 2)
      (fun _ => (costCompileSingleBody q A.maxBitLen : ENNReal)) := by
  unfold progCompileSingleBody
  let rSched := base; let rQArr := base + 1; let rKk1 := base + 2
  let rIrredTbl := base + 3; let rSeeds := base + 4; let rLeafTgts := base + 5
  let rOk := base + 6; let sub := base + 7
  have hne : ∀ reg, OutBlock reg base 105 → ∀ r, InBlock r base 105 → reg ≠ r :=
    fun _ ho _ hr => outBlock_ne_inBlock ho hr
  have hSched_bl : (valOfSchedule q).bitLen ≤ 300 * (q + 2) ^ 2 := bitLen_valOfSchedule_le hq
  obtain ⟨xsSched, hSched_eq, hxs2, hxs7⟩ :
      ∃ xs : List Val, valOfSchedule q = Val.arr xs ∧
        xs.getD 2 (.int 0) = valOfNat (Depth.kk q) ∧
        xs.getD 7 (.int 0) = valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 1) => Round.uB q h.val + Round.bB q h.val) :=
    ⟨_, rfl, rfl, rfl⟩
  have hCast : ((1 : ENNReal) + (costSchedule q : ENNReal) +
      ((1 : ENNReal) + ((640 * (q + 2) ^ 2 : ℕ) : ENNReal) +
        ((1 : ENNReal) + ((640 * (q + 2) ^ 2 : ℕ) : ENNReal) +
          ((1 : ENNReal) + (costBuildIrredTable q : ENNReal) +
            ((1 : ENNReal) + (costBuildTree q A.maxBitLen : ENNReal) +
              ((1 : ENNReal) + (2 : ℕ) +
                2 * ((costRoundAndEvalAttempt q A.maxBitLen : ENNReal) + (retryGuardCost : ENNReal)))))))) =
      (costCompileSingleBody q A.maxBitLen : ENNReal) := by
    unfold costCompileSingleBody; push_cast; ring
  rw [← hCast]
  -- Step 1: progSchedule
  have hSch := lvSpec_of_det (progSchedule_spec qReg rSched sub q hq)
  refine lvSpec_step (lvSpec_weaken hSch (fun _ h => h.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
    (Mid := fun e => e qReg = valOfNat q ∧ e aReg = valOfDyadicMat A ∧ e rSched = valOfSchedule q) ?_ ?_
  · intro e e₁ ⟨hQ, hA'⟩ hS hfr
    have hnot : ∀ r, OutBlock r base 105 → r ∉ (progSchedule qReg rSched sub).lift.mods := by
      intro r ho hm
      rw [Stmt.mods_lift] at hm
      rcases progSchedule_mods _ _ _ r hm with rfl | ⟨ha, hb⟩ <;>
        exact hne _ ho _ ⟨by omega, by omega⟩ rfl
    exact ⟨by rw [hfr qReg (hnot qReg hq_out), hQ], by rw [hfr aReg (hnot aReg ha_out), hA'], hS⟩
  -- Step 2: rQArr := get rSched 7
  · refine lvSpec_step_assign (B₁ := 640 * (q + 2) ^ 2)
      (Mid := fun e => e qReg = valOfNat q ∧ e aReg = valOfDyadicMat A ∧
        e rSched = valOfSchedule q ∧
        e rQArr = valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 1) => Round.uB q h.val + Round.bB q h.val)) ?_ ?_
    · intro e ⟨hQ, hA', hS⟩
      obtain ⟨hv, hc⟩ := evalExpr_get_arr e (.var rSched) (.const 7) xsSched 7
        (by simp only [evalExpr, hS, hSched_eq]) rfl
      rw [hxs7] at hv
      refine ⟨⟨by rw [envSet_ne _ (hne qReg hq_out rQArr ⟨by omega, by omega⟩), hQ],
        by rw [envSet_ne _ (hne aReg ha_out rQArr ⟨by omega, by omega⟩), hA'],
        by rw [envSet_ne _ (by omega), hS], by rw [envSet_self, hv]⟩, ?_⟩
      rw [hc]
      have hbl_xs : (Val.arr xsSched).bitLen ≤ 300 * (q + 2) ^ 2 := by rw [← hSched_eq]; exact hSched_bl
      have he1 : (evalExpr e (.var rSched)).2 = (Val.arr xsSched).bitLen := by
        simp only [evalExpr, hS, hSched_eq]
      have he7 : (evalExpr e (.const 7)).2 = 5 := by simp only [evalExpr, Val.bitLen_int]; decide
      have hb7 : (valOfNat 7).bitLen = 5 := by simp only [valOfNat, Val.bitLen_int]; decide
      have hq2 : 1 ≤ (q + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
      rw [he1, he7, hb7]; nlinarith only [hbl_xs, hq2]
    -- Step 3: rKk1 := get rSched 2 + 1
    · refine lvSpec_step_assign (B₁ := 640 * (q + 2) ^ 2)
        (Mid := fun e => e qReg = valOfNat q ∧ e aReg = valOfDyadicMat A ∧
          e rSched = valOfSchedule q ∧
          e rQArr = valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 1) => Round.uB q h.val + Round.bB q h.val) ∧
          e rKk1 = valOfNat (Depth.kk q + 1)) ?_ ?_
      · intro e ⟨hQ, hA', hS, hQA⟩
        obtain ⟨hv1, hc1⟩ := evalExpr_get_arr e (.var rSched) (.const 2) xsSched 2
          (by simp only [evalExpr, hS, hSched_eq]) rfl
        rw [hxs2] at hv1
        obtain ⟨hv2, hc2⟩ := evalExpr_add_nat e _ (.const 1) (Depth.kk q) 1 hv1 rfl
        refine ⟨⟨by rw [envSet_ne _ (hne qReg hq_out rKk1 ⟨by omega, by omega⟩), hQ],
          by rw [envSet_ne _ (hne aReg ha_out rKk1 ⟨by omega, by omega⟩), hA'],
          by rw [envSet_ne _ (by omega), hS], by rw [envSet_ne _ (by omega), hQA],
          by rw [envSet_self, hv2]⟩, ?_⟩
        rw [hc2, hc1]
        have hbl_xs : (Val.arr xsSched).bitLen ≤ 300 * (q + 2) ^ 2 := by rw [← hSched_eq]; exact hSched_bl
        have hkk_sz : (Depth.kk q).size ≤ q + 1 := le_trans (nat_size_le_self _) (by have := kk_succ_le q; omega)
        have he1 : (evalExpr e (.var rSched)).2 = (Val.arr xsSched).bitLen := by
          simp only [evalExpr, hS, hSched_eq]
        have he2 : (evalExpr e (.const 2)).2 = 4 := by simp only [evalExpr, Val.bitLen_int]; decide
        have hb2 : (valOfNat 2).bitLen = 4 := by simp only [valOfNat, Val.bitLen_int]; decide
        have he1c : (evalExpr e (.const 1)).2 = 3 := by simp only [evalExpr, Val.bitLen_int]; decide
        have hb1 : (valOfNat 1).bitLen = 3 := by simp only [valOfNat, Val.bitLen_int]; decide
        have hq2 : q + 2 ≤ (q + 2) ^ 2 := Nat.le_self_pow (by decide) _
        rw [he1, he2, hb2, he1c, hb1, bitLen_valOfNat]; nlinarith only [hbl_xs, hkk_sz, hq2]
      -- Step 4: progBuildIrredTable
      · have hIT := lvSpec_of_det (progBuildIrredTable_spec rQArr rKk1 rIrredTbl sub q hq
          (Or.inl (by omega)) (Or.inl (by omega)))
        refine lvSpec_step (lvSpec_weaken hIT (fun _ h => ⟨h.2.2.2.1, h.2.2.2.2⟩)
            (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
          (Mid := fun e => e qReg = valOfNat q ∧ e aReg = valOfDyadicMat A ∧
            e rSched = valOfSchedule q ∧ e rIrredTbl = valOfIrredTable q) ?_ ?_
        · intro e e₁ ⟨hQ, hA', hS, _, _⟩ hIr hfr
          have hnot : ∀ r, r ≠ rIrredTbl → OutBlock r sub 26 →
              r ∉ (progBuildIrredTable rQArr rKk1 rIrredTbl sub).lift.mods := by
            intro r h1 h2 hm
            rw [Stmt.mods_lift] at hm
            rcases progBuildIrredTable_mods _ _ _ _ r hm with rfl | hs
            · exact h1 rfl
            · exact outBlock_ne_inBlock h2 hs rfl
          exact ⟨by rw [hfr qReg (hnot qReg (hne qReg hq_out rIrredTbl ⟨by omega, by omega⟩) (outBlock_sub hq_out (by omega))), hQ],
            by rw [hfr aReg (hnot aReg (hne aReg ha_out rIrredTbl ⟨by omega, by omega⟩) (outBlock_sub ha_out (by omega))), hA'],
            by rw [hfr rSched (hnot rSched (by omega) (Or.inl (by omega))), hS], hIr⟩
        -- Step 5: progBuildTree
        · have hBT := progBuildTree_spec hq qReg aReg rSched rIrredTbl rSeeds rLeafTgts sub A hA
            (outBlock_sub hq_out (by omega)) (outBlock_sub ha_out (by omega))
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (by omega)
          let A' : DyadicMat (2 ^ Round.bB q (Depth.kk q + 1)) :=
            Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
              (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) A
          let A_ix : Sec5.Mat (Round.shp q) (Depth.kk q + 1) := matToIx hq le_rfl A'.toMat
          refine lvSpec_step hBT
            (Mid := fun e => ∃ (seeds : SeedLevels q)
                (leafTgts : Fin (nodeCnt q (Depth.kk q + 1)) → DyadicMat (2 ^ Depth.bexp q)),
              e aReg = valOfDyadicMat A ∧ e rSched = valOfSchedule q ∧
              e rIrredTbl = valOfIrredTable q ∧ e rSeeds = valOfSeedLevels seeds ∧
              e rLeafTgts = valOfFinVec valOfDyadicMat leafTgts ∧
              Round.Fixed (Round.alS q) (Round.aS q) (Depth.kk q + 1)
                (basesTC hq (Depth.kk q + 1) (rootSTree seeds)) A_ix ∧
              Round.LeafTau (Round.alS q) (2 * Round.lamS q 0) (Depth.kk q + 1)
                (basesTC hq (Depth.kk q + 1) (rootSTree seeds)) A_ix ∧
              (∀ k : Fin (nodeCnt q (Depth.kk q + 1)),
                let T' : DyadicMat (2 ^ Round.bB q 0) :=
                  Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
                    (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
                matToIx hq (Nat.zero_le _) T'.toMat =
                  nodeTgtAt hq seeds A_ix (Depth.kk q + 1) 0 (by omega) k ∧
                (leafTgts k).maxBitLen ≤ bTop q A.maxBitLen)) ?_ ?_
          · intro e e₁ ⟨_, hA', hS, hIr⟩ ⟨seeds, leafTgts, hSd, hLT, hFix, hTau, hLs⟩ hfr
            have hnot : ∀ r, r ≠ rSeeds → r ≠ rLeafTgts → OutBlock r sub 94 →
                r ∉ (progBuildTree qReg aReg rSched rIrredTbl rSeeds rLeafTgts sub).mods := by
              intro r h1 h2 h3 hm
              rcases progBuildTree_mods _ _ _ _ _ _ _ r hm with rfl | rfl | hs
              · exact h1 rfl
              · exact h2 rfl
              · exact outBlock_ne_inBlock h3 hs rfl
            exact ⟨seeds, leafTgts,
              by rw [hfr aReg (hnot aReg (hne aReg ha_out rSeeds ⟨by omega, by omega⟩)
                (hne aReg ha_out rLeafTgts ⟨by omega, by omega⟩) (outBlock_sub ha_out (by omega))), hA'],
              by rw [hfr rSched (hnot rSched (by omega) (by omega) (Or.inl (by omega))), hS],
              by rw [hfr rIrredTbl (hnot rIrredTbl (by omega) (by omega) (Or.inl (by omega))), hIr],
              hSd, hLT, hFix, hTau, hLs⟩
          -- Step 6: rOk := 0 ;; retry loop
          · let Inv : (ℕ → Val) → Prop := fun e =>
              (∃ (seeds : SeedLevels q)
                  (leafTgts : Fin (nodeCnt q (Depth.kk q + 1)) → DyadicMat (2 ^ Depth.bexp q)),
                e aReg = valOfDyadicMat A ∧ e rSched = valOfSchedule q ∧
                e rIrredTbl = valOfIrredTable q ∧ e rSeeds = valOfSeedLevels seeds ∧
                e rLeafTgts = valOfFinVec valOfDyadicMat leafTgts ∧
                Round.Fixed (Round.alS q) (Round.aS q) (Depth.kk q + 1)
                  (basesTC hq (Depth.kk q + 1) (rootSTree seeds)) A_ix ∧
                Round.LeafTau (Round.alS q) (2 * Round.lamS q 0) (Depth.kk q + 1)
                  (basesTC hq (Depth.kk q + 1) (rootSTree seeds)) A_ix ∧
                (∀ k : Fin (nodeCnt q (Depth.kk q + 1)),
                  let T' : DyadicMat (2 ^ Round.bB q 0) :=
                    Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
                      (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leafTgts k)
                  matToIx hq (Nat.zero_le _) T'.toMat =
                    nodeTgtAt hq seeds A_ix (Depth.kk q + 1) 0 (by omega) k ∧
                  (leafTgts k).maxBitLen ≤ bTop q A.maxBitLen)) ∧
              (e rOk = .int 1 → ∃ (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
                  (B : DyadicMat (2 ^ q)),
                e outXReg = valOfFDesc (Depth.kk q + 1) x ∧
                e outBReg = valOfDyadicMat B ∧
                B.toOpFin q = Precision.progBlock (finUnitC x) ∧
                ‖B.toMat - A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 ∧
                B.maxBitLen ≤ botExp q (Depth.kk q + 1) + 2)
            refine lvSpec_step_assign (B₁ := 2) (Mid := fun e => Inv e ∧ (e rOk = .int 0 ∨ e rOk = .int 1)) ?_ ?_
            · intro e ⟨seeds, leafTgts, hA', hS, hIr, hSd, hLT, hFix, hTau, hLs⟩
              refine ⟨⟨⟨⟨seeds, leafTgts,
                by rw [envSet_ne _ (hne aReg ha_out rOk ⟨by omega, by omega⟩), hA'],
                by rw [envSet_ne _ (by omega), hS], by rw [envSet_ne _ (by omega), hIr],
                by rw [envSet_ne _ (by omega), hSd], by rw [envSet_ne _ (by omega), hLT],
                hFix, hTau, hLs⟩,
                fun h1 => by rw [envSet_self] at h1; injection h1 with h1'; omega⟩,
                Or.inl (by rw [envSet_self]; rfl)⟩, by simp [evalExpr]⟩
            · have hBody : LVSpec (progRoundAndEvalAttempt aReg rSched rIrredTbl rSeeds rLeafTgts outXReg outBReg rOk sub)
                  (fun e => Inv e ∧ e rOk = .int 0)
                  (fun _ e' => Inv e' ∧ (e' rOk = .int 0 ∨ e' rOk = .int 1))
                  (fun _ => (costRoundAndEvalAttempt q A.maxBitLen : ENNReal)) := by
                intro e ⟨⟨⟨seeds, leafTgts, hA', hS, hIr, hSd, hLT, hFix, hTau, hLs⟩, _⟩, _⟩
                have hAtt := (progRoundAndEvalAttempt_spec_and_prob hq aReg rSched rIrredTbl rSeeds rLeafTgts
                  outXReg outBReg rOk sub A seeds leafTgts hFix hTau hLs
                  (outBlock_sub ha_out (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
                  (Or.inl (by omega)) (Or.inl (by omega))
                  (outBlock_sub hox_out (by omega)) (outBlock_sub hob_out (by omega))
                  (Or.inl (by omega)) hox_ne_ob (hne outXReg hox_out rOk ⟨by omega, by omega⟩)
                  (hne outBReg hob_out rOk ⟨by omega, by omega⟩) hox_ne_a hob_ne_a).1
                obtain ⟨ht, hpost, hc⟩ := hAtt e ⟨hA', hS, hIr, hSd, hLT⟩
                have hnot : ∀ r, r ≠ outXReg → r ≠ outBReg → r ≠ rOk → OutBlock r sub 98 →
                    r ∉ (progRoundAndEvalAttempt aReg rSched rIrredTbl rSeeds rLeafTgts outXReg outBReg rOk sub).mods := by
                  intro r h1 h2 h3 h4 hm
                  rcases progRoundAndEvalAttempt_mods _ _ _ _ _ _ _ _ _ r hm with rfl | rfl | rfl | hs
                  · exact h1 rfl
                  · exact h2 rfl
                  · exact h3 rfl
                  · exact outBlock_ne_inBlock h4 hs rfl
                refine ⟨ht, fun e' hreach => ?_, hc⟩
                obtain ⟨⟨x, B, hOX, hOB, hOp, hMb, hFl⟩, hfr⟩ := hpost e' hreach
                refine ⟨⟨⟨⟨seeds, leafTgts,
                  by rw [hfr aReg (hnot aReg hox_ne_a.symm hob_ne_a.symm (hne aReg ha_out rOk ⟨by omega, by omega⟩)
                    (outBlock_sub ha_out (by omega))), hA'],
                  by rw [hfr rSched (hnot rSched (hne outXReg hox_out rSched ⟨by omega, by omega⟩).symm
                    (hne outBReg hob_out rSched ⟨by omega, by omega⟩).symm (by omega) (Or.inl (by omega))), hS],
                  by rw [hfr rIrredTbl (hnot rIrredTbl (hne outXReg hox_out rIrredTbl ⟨by omega, by omega⟩).symm
                    (hne outBReg hob_out rIrredTbl ⟨by omega, by omega⟩).symm (by omega) (Or.inl (by omega))), hIr],
                  by rw [hfr rSeeds (hnot rSeeds (hne outXReg hox_out rSeeds ⟨by omega, by omega⟩).symm
                    (hne outBReg hob_out rSeeds ⟨by omega, by omega⟩).symm (by omega) (Or.inl (by omega))), hSd],
                  by rw [hfr rLeafTgts (hnot rLeafTgts (hne outXReg hox_out rLeafTgts ⟨by omega, by omega⟩).symm
                    (hne outBReg hob_out rLeafTgts ⟨by omega, by omega⟩).symm (by omega) (Or.inl (by omega))), hLT],
                  hFix, hTau, hLs⟩,
                  fun h1 => ⟨x, B, hOX, hOB, hOp, hFl.2.mp h1, hMb⟩⟩,
                  hFl.1.symm⟩, hfr⟩
              have hSucc : ∀ e, Inv e → e rOk = .int 0 →
                  ENNReal.ofReal (1 / 2) ≤
                    probEvent_env (progRoundAndEvalAttempt aReg rSched rIrredTbl rSeeds rLeafTgts outXReg outBReg rOk sub)
                      e (fun e' => e' rOk = .int 1) := by
                intro e ⟨⟨seeds, leafTgts, hA', hS, hIr, hSd, hLT, hFix, hTau, hLs⟩, _⟩ _
                exact (progRoundAndEvalAttempt_spec_and_prob hq aReg rSched rIrredTbl rSeeds rLeafTgts
                  outXReg outBReg rOk sub A seeds leafTgts hFix hTau hLs
                  (outBlock_sub ha_out (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
                  (Or.inl (by omega)) (Or.inl (by omega))
                  (outBlock_sub hox_out (by omega)) (outBlock_sub hob_out (by omega))
                  (Or.inl (by omega)) hox_ne_ob (hne outXReg hox_out rOk ⟨by omega, by omega⟩)
                  (hne outBReg hob_out rOk ⟨by omega, by omega⟩) hox_ne_a hob_ne_a).2 e
                    ⟨hA', hS, hIr, hSd, hLT⟩
              exact lvSpec_weaken (lvSpec_retry rOk _ Inv (costRoundAndEvalAttempt q A.maxBitLen : ENNReal) hBody hSucc)
                (fun _ h => h) (fun _ _ _ ⟨hI, h1⟩ _ => hI.2 h1) (fun _ _ => le_rfl)

attribute [irreducible] progCompileSingleBody

/-! ### Polynomial bit-cost domination -/

section PolyDomination

private lemma sp_le_pow1 {S a : ℕ} (ha : a ≤ S) : a ≤ S ^ 1 := by
  rw [pow_one]; exact ha

private lemma sp_pow_le {S a k₁ k₂ : ℕ} (hS : 1 ≤ S) (ha : a ≤ S ^ k₁) (hk : k₁ ≤ k₂) :
    a ≤ S ^ k₂ :=
  le_trans ha (Nat.pow_le_pow_right hS hk)

private lemma sp_mul {S a b k₁ k₂ : ℕ} (ha : a ≤ S ^ k₁) (hb : b ≤ S ^ k₂) :
    a * b ≤ S ^ (k₁ + k₂) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

private lemma sp_add {S a b k : ℕ} (hS : 2 ≤ S) (ha : a ≤ S ^ k) (hb : b ≤ S ^ k) :
    a + b ≤ S ^ (k + 1) := by
  rw [pow_succ]; nlinarith only [hS, ha, hb]

private lemma sp_pow_scale {S a k m : ℕ} (hm : m ≤ S) (ha : a ≤ m * S ^ k) :
    a ≤ S ^ (k + 1) := by
  calc a ≤ m * S ^ k := ha
    _ ≤ S * S ^ k := Nat.mul_le_mul_right _ hm
    _ = S ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma sp_pow_scale_le {S a k k₂ m : ℕ} (hS : 1 ≤ S) (hk : k + 1 ≤ k₂)
    (hm : m ≤ S) (ha : a ≤ m * S ^ k) : a ≤ S ^ k₂ :=
  sp_pow_le hS (sp_pow_scale hm ha) hk

private lemma sp_lin_le_sq {S a m : ℕ} (hm : m ≤ S) (ha : a ≤ m * S) : a ≤ S ^ 2 := by
  rw [sq]; exact le_trans ha (Nat.mul_le_mul_right S hm)

private lemma sp_const_le {q bA c : ℕ} (hq : 4095 ≤ q) (hc : c ≤ 1000000000) :
    c ≤ 2 ^ q + bA + 2 := by
  have h1 : 1000000000 ≤ 2 ^ 30 := by norm_num
  have h2 : 2 ^ 30 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma sp_q_poly_le {q bA S : ℕ} (hq : 4095 ≤ q) (hSeq : S = 2 ^ q + bA + 2) :
    1000000000 ≤ S ∧ q + 2 ≤ S ∧ (q + 1) ^ 3 ≤ S ∧ 16 * (q + 1) ^ 3 ≤ S ∧
    20 * q + 60 ≤ S ∧ 512 * (q + 1) ^ 6 ≤ S ∧ (q.size + 3) ^ 5 ≤ S ∧
    botExpMax q ≤ S ^ 3 ∧ 2 ^ q ≤ S ∧ bA ≤ S := by
  subst hSeq
  have hS : 1000000000 ≤ 2 ^ q + bA + 2 := sp_const_le hq le_rfl
  have h16 := pow16_le_two_pow hq
  have hq1 : q + 1 ≤ (q + 1) ^ 16 := Nat.le_self_pow (by decide) _
  have hq2 : (q + 1) ^ 2 ≤ (q + 1) ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
  have hq3 : (q + 1) ^ 3 ≤ (q + 1) ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h16q3 : 16 * (q + 1) ^ 3 ≤ (q + 1) ^ 16 := by
    calc 16 * (q + 1) ^ 3 ≤ (q + 1) * (q + 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = (q + 1) ^ 4 := by ring
      _ ≤ (q + 1) ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h20q : 20 * q + 60 ≤ (q + 1) ^ 2 := by nlinarith only [hq]
  have h512 : 512 * (q + 1) ^ 6 ≤ (q + 1) ^ 16 := by
    calc 512 * (q + 1) ^ 6 ≤ (q + 1) * (q + 1) ^ 6 := Nat.mul_le_mul_right _ (by omega)
      _ = (q + 1) ^ 7 := by ring
      _ ≤ (q + 1) ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
  have hq5 : (q.size + 3) ^ 5 ≤ (q + 1) ^ 16 := by
    have hsz : q.size ≤ q := nat_size_le_self q
    calc (q.size + 3) ^ 5 ≤ (2 * (q + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      _ = 32 * (q + 1) ^ 5 := by ring
      _ ≤ (q + 1) * (q + 1) ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = (q + 1) ^ 6 := by ring
      _ ≤ (q + 1) ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
  have hbm : botExpMax q ≤ (2 ^ q + bA + 2) ^ 3 := by
    have h1' := root_bBot_le_sq hq
    have h2' : (2 ^ q + 1) ^ 2 ≤ (2 ^ q + bA + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    unfold botExpMax
    calc CompilerMath.bBot 2 20 q (Depth.kk q + 1) ≤ 227329 * (2 ^ q + 1) ^ 2 := by omega
      _ ≤ (2 ^ q + bA + 2) * (2 ^ q + bA + 2) ^ 2 := Nat.mul_le_mul (by omega) h2'
      _ = (2 ^ q + bA + 2) ^ 3 := by ring
  exact ⟨hS, by omega, by omega, by omega, by omega, by omega, by omega, hbm, by omega, by omega⟩

private lemma sp_poly_psd {S m b bN bD : ℕ} (hS : 1000000000 ≤ S)
    (hm : m ≤ S) (hb : b ≤ S ^ 4) (hN : bN ≤ S) (hD : bD ≤ S) :
    costOpNormSqTest m b bN bD ≤ S ^ 26 := by
  have h1 : 1 ≤ S := by omega
  have h2 : 2 ≤ S := by omega
  have hms : m.size ≤ S := le_trans (nat_size_le_self m) hm
  have hm1 : m + 1 ≤ 2 * S := by omega
  have h4b : 4 * b ≤ S ^ 5 := sp_pow_scale (by omega) (le_trans (Nat.mul_le_mul_left 4 hb) le_rfl)
  have hDrl : bN + bD + m.size + 4 * b + 12 ≤ S ^ 6 := by
    have ha : bN + bD + m.size + 12 ≤ S ^ 5 :=
      sp_pow_le h1 (sp_lin_le_sq (m := 4) (by omega) (by omega)) (by decide)
    refine sp_pow_scale (m := 2) (by omega) ?_; omega
  have hRL : costRealLiftNeg m b bN bD ≤ S ^ 20 := by
    unfold costRealLiftNeg; dsimp only
    have hm1_4 : (m + 1) ^ 4 ≤ 16 * S ^ 4 := by
      calc (m + 1) ^ 4 ≤ (2 * S) ^ 4 := Nat.pow_le_pow_left hm1 4
        _ = 16 * S ^ 4 := by ring
    have hm1_3 : (m + 1) ^ 3 ≤ 8 * S ^ 3 := by
      calc (m + 1) ^ 3 ≤ (2 * S) ^ 3 := Nat.pow_le_pow_left hm1 3
        _ = 8 * S ^ 3 := by ring
    have t1 : 2400 * (m + 1) ^ 4 * (bN + bD + m.size + 4 * b + 12) ≤ S ^ 19 := by
      have h11 : 2400 * (m + 1) ^ 4 * (bN + bD + m.size + 4 * b + 12) ≤ S ^ 11 :=
        sp_pow_scale (m := 2400 * 16) (by omega) (by
          calc _ ≤ 2400 * (16 * S ^ 4) * S ^ 6 := Nat.mul_le_mul (Nat.mul_le_mul_left 2400 hm1_4) hDrl
            _ = (2400 * 16) * S ^ 10 := by ring)
      exact sp_pow_le h1 h11 (by decide)
    have t2 : 800 * (m + 1) ^ 3 * (bN + bD + m.size + 4 * b + 12) ^ 2 ≤ S ^ 19 := by
      have hc' : (bN + bD + m.size + 4 * b + 12) ^ 2 ≤ S ^ 12 := by
        calc _ ≤ (S ^ 6) ^ 2 := Nat.pow_le_pow_left hDrl 2
          _ = S ^ 12 := by ring
      have h16 : 800 * (m + 1) ^ 3 * (bN + bD + m.size + 4 * b + 12) ^ 2 ≤ S ^ 16 :=
        sp_pow_scale (m := 800 * 8) (by omega) (by
          calc _ ≤ 800 * (8 * S ^ 3) * S ^ 12 := Nat.mul_le_mul (Nat.mul_le_mul_left 800 hm1_3) hc'
            _ = (800 * 8) * S ^ 15 := by ring)
      exact sp_pow_le h1 h16 (by decide)
    have t3 : 40 * (bN + bD + m.size + 4 * b + 12) ^ 3 ≤ S ^ 19 := by
      have hc' : (bN + bD + m.size + 4 * b + 12) ^ 3 ≤ S ^ 18 := by
        calc _ ≤ (S ^ 6) ^ 3 := Nat.pow_le_pow_left hDrl 3
          _ = S ^ 18 := by ring
      exact sp_pow_scale (m := 40) (by omega) (Nat.mul_le_mul_left 40 hc')
    refine sp_pow_scale (m := 3) (by omega) ?_; omega
  have hFL : costFaddeevLeVerrierPSD (2 * m) (bN + bD + m.size + 4 * b + 2) ≤ S ^ 25 := by
    unfold costFaddeevLeVerrierPSD
    let n := 2 * m
    let bF := bN + bD + m.size + 4 * b + 2
    have hbF : bF ≤ S ^ 6 := le_trans (by omega : bF ≤ bN + bD + m.size + 4 * b + 12) hDrl
    have hDfl_tight : flMaxBits n bF + bF + n.size + 8 ≤ S ^ 9 := by
      have hfl2 : flMaxBits n bF ≤ 8 * S ^ 7 := by
        have hq := flMaxBits_le_quad n bF
        have hinner : n + bF + 3 ≤ 2 * S ^ 6 := by
          have : n + 3 ≤ S ^ 6 := sp_pow_le h1 (sp_lin_le_sq (m := 4) (by omega) (by omega)) (by decide)
          omega
        calc flMaxBits n bF ≤ 2 * n * (n + bF + 3) := hq
          _ ≤ (4 * S) * (2 * S ^ 6) := Nat.mul_le_mul (by omega) hinner
          _ = 8 * S ^ 7 := by ring
      have hns : n.size + 8 ≤ S ^ 7 :=
        sp_pow_le h1 (sp_lin_le_sq (m := 3) (by omega) (by have := nat_size_le_self n; omega)) (by decide)
      have hbF7 : bF ≤ S ^ 7 := sp_pow_le h1 hbF (by decide)
      exact sp_pow_le h1 (sp_pow_scale (m := 10) (by omega) (by omega : flMaxBits n bF + bF + n.size + 8 ≤ 10 * S ^ 7)) (by decide)
    have h500 : 500 * (n + 1) ^ 5 * (flMaxBits n bF + bF + n.size + 8) ≤ S ^ 24 := by
      have hn1_5 : (n + 1) ^ 5 ≤ 243 * S ^ 5 := by
        calc (n + 1) ^ 5 ≤ (3 * S) ^ 5 := Nat.pow_le_pow_left (by omega) 5
          _ = 243 * S ^ 5 := by ring
      have h15 : 500 * (n + 1) ^ 5 * (flMaxBits n bF + bF + n.size + 8) ≤ S ^ 15 :=
        sp_pow_scale (m := 500 * 243) (by omega) (by
          calc _ ≤ 500 * (243 * S ^ 5) * S ^ 9 := Nat.mul_le_mul (Nat.mul_le_mul_left 500 hn1_5) hDfl_tight
            _ = (500 * 243) * S ^ 14 := by ring)
      exact sp_pow_le h1 h15 (by decide)
    have h150 : 150 * (n + 1) ^ 4 * (flMaxBits n bF + bF + n.size + 8) ^ 2 ≤ S ^ 24 := by
      have hn1_4 : (n + 1) ^ 4 ≤ 81 * S ^ 4 := by
        calc (n + 1) ^ 4 ≤ (3 * S) ^ 4 := Nat.pow_le_pow_left (by omega) 4
          _ = 81 * S ^ 4 := by ring
      have hD2 : (flMaxBits n bF + bF + n.size + 8) ^ 2 ≤ S ^ 18 := by
        calc _ ≤ (S ^ 9) ^ 2 := Nat.pow_le_pow_left hDfl_tight 2
          _ = S ^ 18 := by ring
      have h23 : 150 * (n + 1) ^ 4 * (flMaxBits n bF + bF + n.size + 8) ^ 2 ≤ S ^ 23 :=
        sp_pow_scale (m := 150 * 81) (by omega) (by
          calc _ ≤ 150 * (81 * S ^ 4) * S ^ 18 := Nat.mul_le_mul (Nat.mul_le_mul_left 150 hn1_4) hD2
            _ = (150 * 81) * S ^ 22 := by ring)
      exact sp_pow_le h1 h23 (by decide)
    exact sp_add h2 h500 h150
  unfold costOpNormSqTest
  have h1RL : 1 + costRealLiftNeg m b bN bD ≤ S ^ 25 := by
    have : 1 ≤ S ^ 20 := Nat.one_le_pow _ _ h1
    exact sp_pow_le h1 (sp_pow_scale (m := 2) (by omega) (by omega : 1 + costRealLiftNeg m b bN bD ≤ 2 * S ^ 20)) (by decide)
  exact sp_add h2 h1RL hFL

private lemma sp_poly_matMul_gen {S N b : ℕ} (hS : 1000000000 ≤ S) (hN : N ≤ 2 * S) (hb : b ≤ S ^ 6) :
    costMatMulD N b ≤ S ^ 16 := by
  have h1 : 1 ≤ S := by omega
  have hN1 : N + 1 ≤ 3 * S := by omega
  have hB : b + N.size + 6 ≤ 2 * S ^ 6 := by
    have hns : N.size + 6 ≤ S ^ 6 :=
      sp_pow_le h1 (sp_lin_le_sq (m := 3) (by omega) (by have := nat_size_le_self N; omega)) (by decide)
    omega
  unfold costMatMulD
  have t1 : 2400 * (N + 1) ^ 4 * (b + N.size + 6) ≤ S ^ 15 := by
    have h4 : (N + 1) ^ 4 ≤ 81 * S ^ 4 := by
      calc (N + 1) ^ 4 ≤ (3 * S) ^ 4 := Nat.pow_le_pow_left hN1 4
        _ = 81 * S ^ 4 := by ring
    have h11 : 2400 * (N + 1) ^ 4 * (b + N.size + 6) ≤ S ^ 11 :=
      sp_pow_scale (m := 2400 * 81 * 2) (by omega) (by
        calc _ ≤ 2400 * (81 * S ^ 4) * (2 * S ^ 6) := Nat.mul_le_mul (Nat.mul_le_mul_left 2400 h4) hB
          _ = (2400 * 81 * 2) * S ^ 10 := by ring)
    exact sp_pow_le h1 h11 (by decide)
  have t2 : 200 * (N + 1) ^ 3 * (b + N.size + 6) ^ 2 ≤ (200 * 27 * 4) * S ^ 15 := by
    have h3 : (N + 1) ^ 3 ≤ 27 * S ^ 3 := by
      calc (N + 1) ^ 3 ≤ (3 * S) ^ 3 := Nat.pow_le_pow_left hN1 3
        _ = 27 * S ^ 3 := by ring
    have hB2 : (b + N.size + 6) ^ 2 ≤ 4 * S ^ 12 := by
      calc _ ≤ (2 * S ^ 6) ^ 2 := Nat.pow_le_pow_left hB 2
        _ = 4 * S ^ 12 := by ring
    calc _ ≤ 200 * (27 * S ^ 3) * (4 * S ^ 12) := Nat.mul_le_mul (Nat.mul_le_mul_left 200 h3) hB2
      _ = (200 * 27 * 4) * S ^ 15 := by ring
  exact sp_pow_scale (m := 200 * 27 * 4 + 1) (by omega) (by omega)

private lemma sp_poly_buildMat {S N b Bc : ℕ} (hS : 1000000000 ≤ S)
    (hN : N ≤ 2 * S) (hb : b ≤ S ^ 5) (hBc : Bc ≤ S ^ 11) :
    costBuildMat N b Bc ≤ S ^ 14 := by
  have h1 : 1 ≤ S := by omega
  have hN1 : N + 1 ≤ 3 * S := by omega
  unfold costBuildMat
  have h1' : 2 * (N + 1) ^ 2 * Bc ≤ 18 * S ^ 13 := by
    have ha : (N + 1) ^ 2 ≤ 9 * S ^ 2 := by
      calc _ ≤ (3 * S) ^ 2 := Nat.pow_le_pow_left hN1 2
        _ = 9 * S ^ 2 := by ring
    calc _ ≤ 2 * (9 * S ^ 2) * S ^ 11 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hBc
      _ = 18 * S ^ 13 := by ring
  have h2' : 300 * (N + 1) ^ 3 * (b + 10) ≤ S ^ 13 := by
    have ha : (N + 1) ^ 3 ≤ 27 * S ^ 3 := by
      calc _ ≤ (3 * S) ^ 3 := Nat.pow_le_pow_left hN1 3
        _ = 27 * S ^ 3 := by ring
    have hb' : b + 10 ≤ 2 * S ^ 5 := by
      have : 10 ≤ S ^ 5 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide); omega
    have h9 : 300 * (N + 1) ^ 3 * (b + 10) ≤ S ^ 9 :=
      sp_pow_scale (m := 300 * 27 * 2) (by omega) (by
        calc _ ≤ 300 * (27 * S ^ 3) * (2 * S ^ 5) := Nat.mul_le_mul (Nat.mul_le_mul_left 300 ha) hb'
          _ = (300 * 27 * 2) * S ^ 8 := by ring)
    exact sp_pow_le h1 h9 (by decide)
  exact sp_pow_scale (m := 19) (by omega) (by omega)

private lemma sp_poly_findNodeSeeds {q bA h S : ℕ} (hq : 4095 ≤ q) (hh : h < Depth.kk q + 1)
    (hSeq : S = 2 ^ q + bA + 2) :
    costFindNodeSeeds q h (eTop q bA) (bTop q bA) ≤ S ^ 34 := by
  obtain ⟨hS, hqS, hq3, h16q3, h20q, h512, hq5, _, hN, hbA⟩ := sp_q_poly_le hq hSeq
  have h1 : 1 ≤ S := by omega
  have h2 : 2 ≤ S := by omega
  have heTop : eTop q bA ≤ 2 * S := by
    unfold eTop
    have hkk : Depth.kk q + 1 ≤ q + 1 := kk_succ_le q
    have hmul : (Depth.kk q + 1) * 16 * (q + 1) ^ 2 ≤ 16 * (q + 1) ^ 3 := by
      calc (Depth.kk q + 1) * 16 * (q + 1) ^ 2 = 16 * ((Depth.kk q + 1) * (q + 1) ^ 2) := by ring
        _ ≤ 16 * ((q + 1) * (q + 1) ^ 2) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ hkk)
        _ = 16 * (q + 1) ^ 3 := by ring
    omega
  have hbTop : bTop q bA + 20 ≤ 3 * S := by unfold bTop; omega
  let qH := Round.uB q h + Round.bB q h
  let N1 := 2 ^ Round.bB q (h + 1)
  let R := (Round.shp q).R h
  let Nh := 2 ^ Round.bB q h
  have hqH : qH ≤ q := uB_add_bB_le_l hq hh
  have hN1 : N1 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (bB_le_l hq (h + 1))
  have hNh : Nh ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (bB_le_l hq h)
  have hR : R ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (uB_le_l hq hh)
  have hRN : R * Nh = N1 := by
    show 2 ^ Round.uB q h * 2 ^ Round.bB q h = 2 ^ Round.bB q (h + 1)
    rw [← pow_add, bB_succ hq hh]
  have hjc : Round.jcL q h ≤ q := by
    have h1' := Round.hc_add_jc hq h
    have h2' := uB_le_l hq hh
    dsimp only [Round.uB] at h1' h2'; omega
  have hPW : costEvalPolyWalshFlat qH (Round.tW q) ≤ S ^ 8 := by
    unfold costEvalPolyWalshFlat costEvalPolyWalsh
    have h2qH : 2 ^ qH ≤ S := le_trans (Nat.pow_le_pow_right (by norm_num) hqH) hN
    have htW : Round.tW q + 2 ≤ S := by unfold Round.tW; omega
    have hqH2 : qH + 2 ≤ S := by omega
    have t2' : 6500 * (Round.tW q + 2) ^ 4 * (qH + 2) ^ 2 ≤ S ^ 7 :=
      sp_mul (sp_mul (sp_le_pow1 (by omega)) (Nat.pow_le_pow_left htW 4)) (Nat.pow_le_pow_left hqH2 2)
    have hqt6 : (Round.tW q + 2) ^ 3 * (qH + 2) ^ 3 ≤ S := by
      have ha : Round.tW q + 2 ≤ 4 * (q + 1) := by unfold Round.tW; omega
      have hb' : qH + 2 ≤ 2 * (q + 1) := by omega
      calc (Round.tW q + 2) ^ 3 * (qH + 2) ^ 3
          ≤ (4 * (q + 1)) ^ 3 * (2 * (q + 1)) ^ 3 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left ha 3) (Nat.pow_le_pow_left hb' 3)
        _ = 512 * (q + 1) ^ 6 := by ring
        _ ≤ S := h512
    have t1s : 600000 * (2 ^ qH) ^ 3 * (Round.tW q + 2) ^ 3 * (qH + 2) ^ 3 ≤ S ^ 5 := by
      calc 600000 * (2 ^ qH) ^ 3 * (Round.tW q + 2) ^ 3 * (qH + 2) ^ 3
          = 600000 * (2 ^ qH) ^ 3 * ((Round.tW q + 2) ^ 3 * (qH + 2) ^ 3) := by ring
        _ ≤ S * S ^ 3 * S := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h2qH 3)) hqt6
        _ = S ^ 5 := by ring
    exact sp_add h2 (sp_pow_le h1 t1s (by decide)) t2'
  have hEAC : costExtractAndCheckChilds q R Nh (eTop q bA + 16 * (q + 1) ^ 2 + 2) (Round.jcL q h + 2) ≤ S ^ 31 := by
    unfold costExtractAndCheckChilds
    let bM := eTop q bA + 16 * (q + 1) ^ 2 + 2
    let sh := Round.jcL q h + 2
    have h16sq : 16 * (q + 1) ^ 2 ≤ 16 * (q + 1) ^ 3 := by
      calc 16 * (q + 1) ^ 2 = 16 * (q + 1) ^ 2 * 1 := by ring
        _ ≤ 16 * (q + 1) ^ 2 * (q + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = 16 * (q + 1) ^ 3 := by ring
    have hbM : bM ≤ 4 * S := by dsimp only [bM]; omega
    have hsh : sh ≤ S := by dsimp only [sh]; omega
    have hbsh : bM + sh ≤ 5 * S := by omega
    have hESC : costExtractScaledCell R Nh bM sh ≤ S ^ 6 := by
      unfold costExtractScaledCell; rw [hRN]
      have hNh2 : (Nh + 1) ^ 2 ≤ 4 * S ^ 2 := by
        calc _ ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * S ^ 2 := by ring
      have hN12 : (N1 + 1) ^ 2 ≤ 4 * S ^ 2 := by
        calc _ ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * S ^ 2 := by ring
      have h1' : 600 * (Nh + 1) ^ 2 * (N1 + 1) * (bM + sh + R + Nh + 10) ≤ S ^ 5 :=
        sp_pow_scale (m := 600 * 4 * 2 * 8) (by omega) (by
          calc _ ≤ 600 * (4 * S ^ 2) * (2 * S) * (8 * S) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 600 hNh2) (by omega)) (by omega)
            _ = (600 * 4 * 2 * 8) * S ^ 4 := by ring)
      have h2' : 200 * (Nh + 1) * (N1 + 1) ^ 2 * (bM + 10) ≤ S ^ 5 :=
        sp_pow_scale (m := 200 * 2 * 4 * 5) (by omega) (by
          calc _ ≤ 200 * (2 * S) * (4 * S ^ 2) * (5 * S) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 200 (by omega)) hN12) (by omega)
            _ = (200 * 2 * 4 * 5) * S ^ 4 := by ring)
      exact sp_add h2 h1' h2'
    have hCET : costChildEnvTest Nh (bM + sh) q ≤ S ^ 27 := by
      unfold costChildEnvTest; dsimp only
      have hqsz : q.size ≤ q := nat_size_le_self q
      have hExps : costChildEnvExps q ≤ S ^ 5 := by
        unfold costChildEnvExps
        exact sp_pow_le h1 (sp_mul (sp_le_pow1 (by omega)) (Nat.pow_le_pow_left (by omega : q.size + 10 ≤ S) 3)) (by decide)
      have hFn : costMatFnormSqD Nh (bM + sh) ≤ S ^ 10 := by
        unfold costMatFnormSqD
        have hB' : bM + sh + Nh.size + 6 ≤ 7 * S := by have := nat_size_le_self Nh; omega
        have hNh3 : (Nh + 1) ^ 3 ≤ 8 * S ^ 3 := by
          calc _ ≤ (2 * S) ^ 3 := Nat.pow_le_pow_left (by omega) 3
            _ = 8 * S ^ 3 := by ring
        have hNh2 : (Nh + 1) ^ 2 ≤ 4 * S ^ 2 := by
          calc _ ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            _ = 4 * S ^ 2 := by ring
        have t1 : 900 * (Nh + 1) ^ 3 * (bM + sh + Nh.size + 6) ≤ S ^ 5 :=
          sp_pow_scale (m := 900 * 8 * 7) (by omega) (by
            calc _ ≤ 900 * (8 * S ^ 3) * (7 * S) := Nat.mul_le_mul (Nat.mul_le_mul_left 900 hNh3) hB'
              _ = (900 * 8 * 7) * S ^ 4 := by ring)
        have t2 : 100 * (Nh + 1) ^ 2 * (bM + sh + Nh.size + 6) ^ 2 ≤ S ^ 5 :=
          sp_pow_scale (m := 100 * 4 * 49) (by omega) (by
            have hb2 : (bM + sh + Nh.size + 6) ^ 2 ≤ 49 * S ^ 2 := by
              calc _ ≤ (7 * S) ^ 2 := Nat.pow_le_pow_left hB' 2
                _ = 49 * S ^ 2 := by ring
            calc _ ≤ 100 * (4 * S ^ 2) * (49 * S ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 100 hNh2) hb2
              _ = (100 * 4 * 49) * S ^ 4 := by ring)
        exact sp_pow_le h1 (sp_add h2 t1 t2) (by decide)
      have hOp : costOpNormSqTest Nh (bM + sh) 1 (20 * q + 41) ≤ S ^ 26 :=
        sp_poly_psd hS (le_trans hNh hN) (sp_pow_le h1 (sp_lin_le_sq (m := 5) (by omega) hbsh) (by decide))
          (by omega) (by omega)
      have hRest : 2000 * (q.size + 3) ^ 5 +
          30 * (2 * Nh.size + 4 * (bM + sh) + 2 * (q.size + 3) ^ 2 + 20 * q + 60) ^ 2 +
          20 * (Nh + 1) ^ 2 * (3 * (bM + sh) + 8) + 200 ≤ S ^ 26 := by
        have hK : 2 * Nh.size + 4 * (bM + sh) + 2 * (q.size + 3) ^ 2 + 20 * q + 60 ≤ 30 * S := by
          have hns : Nh.size ≤ S := le_trans (nat_size_le_self Nh) (le_trans hNh hN)
          have hq2' : (q.size + 3) ^ 2 ≤ (q.size + 3) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
          omega
        have hK2 : 30 * (2 * Nh.size + 4 * (bM + sh) + 2 * (q.size + 3) ^ 2 + 20 * q + 60) ^ 2 ≤ S ^ 3 :=
          sp_pow_scale (m := 30 * 900) (by omega) (by
            calc _ ≤ 30 * (30 * S) ^ 2 := Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left hK 2)
              _ = (30 * 900) * S ^ 2 := by ring)
        have hNh2 : 20 * (Nh + 1) ^ 2 * (3 * (bM + sh) + 8) ≤ S ^ 4 :=
          sp_pow_scale (m := 20 * 4 * 16) (by omega) (by
            have ha : (Nh + 1) ^ 2 ≤ 4 * S ^ 2 := by
              calc _ ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
                _ = 4 * S ^ 2 := by ring
            calc _ ≤ 20 * (4 * S ^ 2) * (16 * S) := Nat.mul_le_mul (Nat.mul_le_mul_left 20 ha) (by omega)
              _ = (20 * 4 * 16) * S ^ 3 := by ring)
        have h1s : 2000 * (q.size + 3) ^ 5 + 200 ≤ S ^ 4 :=
          sp_pow_le h1 (sp_lin_le_sq (m := 2001) (by omega) (by omega)) (by decide)
        have : S ^ 3 ≤ S ^ 4 := Nat.pow_le_pow_right h1 (by decide)
        refine sp_pow_scale_le h1 (k := 4) (by decide) (m := 3) (by omega) ?_; omega
      have : S ^ 5 ≤ S ^ 26 := Nat.pow_le_pow_right h1 (by decide)
      have : S ^ 10 ≤ S ^ 26 := Nat.pow_le_pow_right h1 (by decide)
      refine sp_pow_scale (m := 4) (by omega) ?_; omega
    have h50 : 50 * (R * Nh + 1) ^ 2 * (bM + sh + 10) + 200 ≤ S ^ 5 := by
      rw [hRN]
      have h1' : 50 * (N1 + 1) ^ 2 * (bM + sh + 10) ≤ 1200 * S ^ 3 := by
        have ha : (N1 + 1) ^ 2 ≤ 4 * S ^ 2 := by
          calc _ ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            _ = 4 * S ^ 2 := by ring
        calc _ ≤ 50 * (4 * S ^ 2) * (6 * S) := Nat.mul_le_mul (Nat.mul_le_mul_left 50 ha) (by omega)
          _ = 1200 * S ^ 3 := by ring
      have : 200 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
      refine sp_pow_scale_le h1 (k := 3) (by decide) (m := 1201) (by omega) ?_; omega
    have hR1 : (R + 1) ^ 2 ≤ 4 * S ^ 2 := by
      calc _ ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * S ^ 2 := by ring
    have : S ^ 6 ≤ S ^ 27 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 5 ≤ S ^ 27 := Nat.pow_le_pow_right h1 (by decide)
    have hMul : (R + 1) ^ 2 * (costExtractScaledCell R Nh bM sh + costChildEnvTest Nh (bM + sh) q +
        50 * (R * Nh + 1) ^ 2 * (bM + sh + 10) + 200) ≤ 12 * S ^ 29 := by
      calc _ ≤ (4 * S ^ 2) * (3 * S ^ 27) := Nat.mul_le_mul hR1 (by omega)
        _ = 12 * S ^ 29 := by ring
    have : 200 ≤ S ^ 29 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    refine sp_pow_scale_le h1 (k := 29) (by decide) (m := 13) (by omega) ?_
    dsimp only [bM, sh] at hMul ⊢; omega
  have hEval : costEvalNodeAttempt q h (eTop q bA) (bTop q bA) ≤ S ^ 32 := by
    unfold costEvalNodeAttempt; dsimp only
    have hbV : 4 * Round.tW q * qH + 2 ≤ S := by
      have htW : Round.tW q = 2 * (q + 1) := rfl
      have h1' : 8 * (q + 1) * qH ≤ 8 * (q + 1) ^ 2 := by
        have : qH ≤ q + 1 := by omega
        nlinarith only [this]
      have h2' : (q + 1) ^ 2 ≤ (q + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      rw [htW]; nlinarith only [h1', h2', h16q3, hq]
    have hb1 : max (4 * Round.tW q * qH + 2) (bTop q bA) ≤ 3 * S := by omega
    have hbVT : 4 * max (4 * Round.tW q * qH + 2) (bTop q bA) + N1.size + 2 ≤ 14 * S := by
      have hns : N1.size ≤ S := le_trans (nat_size_le_self N1) (le_trans hN1 hN)
      omega
    have hTr : costMatTransOpD N1 (4 * Round.tW q * qH + 2) ≤ S ^ 7 := by
      unfold costMatTransOpD
      have h4 : (N1 + 1) ^ 4 ≤ 16 * S ^ 4 := by
        calc _ ≤ (2 * S) ^ 4 := Nat.pow_le_pow_left (by omega) 4
          _ = 16 * S ^ 4 := by ring
      exact sp_pow_le h1 (sp_pow_scale (m := 6400) (by omega) (by
        calc _ ≤ 200 * (16 * S ^ 4) * (2 * S) := Nat.mul_le_mul (Nat.mul_le_mul_left 200 h4) (by omega)
          _ = 6400 * S ^ 5 := by ring)) (by decide)
    have hM1 : costMatMulD N1 (max (4 * Round.tW q * qH + 2) (bTop q bA)) ≤ S ^ 16 :=
      sp_poly_matMul_gen hS (by omega) (sp_pow_le h1 (sp_lin_le_sq (m := 3) (by omega) hb1) (by decide))
    have hM2 : costMatMulD N1 (max (4 * max (4 * Round.tW q * qH + 2) (bTop q bA) + N1.size + 2)
        (4 * Round.tW q * qH + 2)) ≤ S ^ 16 :=
      sp_poly_matMul_gen hS (by omega) (sp_pow_le h1 (sp_lin_le_sq (m := 14) (by omega) (max_le hbVT (by omega))) (by decide))
    have : S ^ 8 ≤ S ^ 31 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 7 ≤ S ^ 31 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 16 ≤ S ^ 31 := Nat.pow_le_pow_right h1 (by decide)
    have : 20 ≤ S ^ 31 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    refine sp_pow_scale (m := 7) (by omega) ?_
    dsimp only [qH, N1, R, Nh] at hPW hTr hM1 hM2 hEAC ⊢; omega
  unfold costFindNodeSeeds; dsimp only
  have hsl : Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) qH ≤ 68 * (q + 1) ^ 3 := by
    rw [← polyWalshFamC_r hq h]; exact polyWalshFamC_r_le hq hh
  have hRB : costRandBits (Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) qH) ≤ S ^ 4 := by
    unfold costRandBits
    have h1' : Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) qH + 1 ≤ 69 * S := by omega
    have h40 : 40 ≤ S ^ 2 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    exact sp_pow_le h1 (sp_pow_scale (m := 30 * 69 ^ 2 + 1) (by omega) (by
      calc _ ≤ 30 * (69 * S) ^ 2 + S ^ 2 := Nat.add_le_add (Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left h1' 2)) h40
        _ = (30 * 69 ^ 2 + 1) * S ^ 2 := by ring)) (by decide)
  have hTail : 20 * (N1 + 1) ^ 2 * (eTop q bA + bTop q bA + 16 * (q + 1) ^ 2 + q + 20) +
      12000 * (q + 2) ^ 2 + 2000 * (q + 1) ^ 3 + 200 ≤ S ^ 5 := by
    have h16sq : 16 * (q + 1) ^ 2 ≤ 16 * (q + 1) ^ 3 := by
      calc 16 * (q + 1) ^ 2 = 16 * (q + 1) ^ 2 * 1 := by ring
        _ ≤ 16 * (q + 1) ^ 2 * (q + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = 16 * (q + 1) ^ 3 := by ring
    have ha : (N1 + 1) ^ 2 ≤ 4 * S ^ 2 := by
      calc _ ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * S ^ 2 := by ring
    have h1' : 20 * (N1 + 1) ^ 2 * (eTop q bA + bTop q bA + 16 * (q + 1) ^ 2 + q + 20) ≤ 560 * S ^ 3 := by
      calc _ ≤ 20 * (4 * S ^ 2) * (7 * S) := Nat.mul_le_mul (Nat.mul_le_mul_left 20 ha) (by omega)
        _ = 560 * S ^ 3 := by ring
    have : (q + 2) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left hqS 2
    have : (q + 1) ^ 3 ≤ S ^ 2 := sp_pow_le h1 (sp_le_pow1 hq3) (by decide)
    have : 200 ≤ S ^ 2 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    have : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right h1 (by decide)
    refine sp_pow_scale_le h1 (k := 3) (by decide) (m := 15560) (by omega) ?_; omega
  have : S ^ 4 ≤ S ^ 32 := Nat.pow_le_pow_right h1 (by decide)
  have : S ^ 5 ≤ S ^ 32 := Nat.pow_le_pow_right h1 (by decide)
  have : 20 ≤ S ^ 32 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
  refine sp_pow_scale_le h1 (k := 32) (by decide) (m := 8) (by omega) ?_
  dsimp only [qH, N1] at hRB hTail ⊢; omega

private lemma sp_poly_buildTree {q bA S : ℕ} (hq : 4095 ≤ q) (hSeq : S = 2 ^ q + bA + 2) :
    costBuildTree q bA ≤ S ^ 42 := by
  obtain ⟨hS, hqS, hq3, h16q3, _, _, _, _, hN, hbA⟩ := sp_q_poly_le hq hSeq
  have h1 : 1 ≤ S := by omega
  have hbTop : bTop q bA + 20 ≤ 3 * S := by
    unfold bTop eTop
    have hkk : Depth.kk q + 1 ≤ q + 1 := kk_succ_le q
    have hmul : (Depth.kk q + 1) * 16 * (q + 1) ^ 2 ≤ 16 * (q + 1) ^ 3 := by
      calc (Depth.kk q + 1) * 16 * (q + 1) ^ 2 = 16 * ((Depth.kk q + 1) * (q + 1) ^ 2) := by ring
        _ ≤ 16 * ((q + 1) * (q + 1) ^ 2) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ hkk)
        _ = 16 * (q + 1) ^ 3 := by ring
    omega
  have hUnif : costNodeUniform q bA ≤ S ^ 35 := by
    unfold costNodeUniform
    calc ∑ h ∈ Finset.range (Depth.kk q + 1), costFindNodeSeeds q h (eTop q bA) (bTop q bA)
        ≤ ∑ _h ∈ Finset.range (Depth.kk q + 1), S ^ 34 :=
          Finset.sum_le_sum fun h hh => sp_poly_findNodeSeeds hq (Finset.mem_range.mp hh) hSeq
      _ = (Depth.kk q + 1) * S ^ 34 := by simp
      _ ≤ S * S ^ 34 := Nat.mul_le_mul_right _ (le_trans (kk_succ_le q) (by omega))
      _ = S ^ 35 := by ring
  unfold costBuildTree; dsimp only
  have hN1_2 : (2 ^ q + 1) ^ 2 ≤ 4 * S ^ 2 := by
    calc _ ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * S ^ 2 := by ring
  have hBt : 5 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10) ≤ S ^ 4 :=
    sp_pow_scale (m := 60) (by omega) (by
      calc _ ≤ 5 * (4 * S ^ 2) * (3 * S) := Nat.mul_le_mul (Nat.mul_le_mul_left 5 hN1_2) (by omega)
        _ = 60 * S ^ 3 := by ring)
  have hBs : 700 * (2 ^ q + 1) ^ 2 * (q + 1) ^ 3 ≤ S ^ 4 :=
    sp_pow_scale (m := 2800) (by omega) (by
      calc _ ≤ 700 * (4 * S ^ 2) * S := Nat.mul_le_mul (Nat.mul_le_mul_left 700 hN1_2) hq3
        _ = 2800 * S ^ 3 := by ring)
  have hnn : 2 ^ q * 2 ^ q ≤ S ^ 2 := by rw [sq]; exact Nat.mul_le_mul hN hN
  have hnn1 : 2 ^ q * 2 ^ q + 1 ≤ 2 * S ^ 2 := by have : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ h1; omega
  have hApp : costAppendArr (2 ^ q * 2 ^ q) (15 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10))
      (5 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10)) (4 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10)) ≤ S ^ 12 := by
    unfold costAppendArr
    have hA1 : 15 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10) ≤ 3 * S ^ 4 := by nlinarith only [hBt]
    have hE1 : 4 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10) ≤ S ^ 4 := by nlinarith only [hBt]
    let inApp := 2 * (15 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10)) +
        2 * (5 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10)) +
        2 * (2 ^ q * 2 ^ q) * (4 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10) + 2) +
        4 * (4 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10)) + 20 * (2 ^ q * 2 ^ q + 2)
    have hIn : inApp ≤ S ^ 8 := by
      have hm : 2 * (2 ^ q * 2 ^ q) * (4 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10) + 2) ≤ 4 * S ^ 6 := by
        have : 2 ≤ S ^ 4 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
        calc _ ≤ 2 * S ^ 2 * (2 * S ^ 4) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnn) (by omega)
          _ = 4 * S ^ 6 := by ring
      have : S ^ 4 ≤ S ^ 6 := Nat.pow_le_pow_right h1 (by decide)
      have : S ^ 2 ≤ S ^ 6 := Nat.pow_le_pow_right h1 (by decide)
      have : 1 ≤ S ^ 6 := Nat.one_le_pow _ _ h1
      refine sp_pow_scale_le h1 (k := 6) (by decide) (m := 100) (by omega) ?_; dsimp only [inApp]; omega
    have hProd : (2 ^ q * 2 ^ q + 1) * inApp ≤ 2 * S ^ 10 := by
      calc _ ≤ (2 * S ^ 2) * S ^ 8 := Nat.mul_le_mul hnn1 hIn
        _ = 2 * S ^ 10 := by ring
    have : S ^ 4 ≤ S ^ 10 := Nat.pow_le_pow_right h1 (by decide)
    have : 60 ≤ S ^ 10 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    refine sp_pow_scale_le h1 (k := 10) (by decide) (m := 10) (by omega) ?_; dsimp only [inApp] at hProd; omega
  let innerBT := costNodeUniform q bA +
      costAppendArr (2 ^ q * 2 ^ q) (15 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10))
        (5 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10)) (4 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10)) +
      4 * (5 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10)) +
      4 * (700 * (2 ^ q + 1) ^ 2 * (q + 1) ^ 3) +
      2000 * (q + 2) ^ 3 + 20 * (2 ^ q * 2 ^ q + 2)
  have hInner : innerBT ≤ S ^ 36 := by
    have hq23 : 2000 * (q + 2) ^ 3 ≤ S ^ 4 :=
      sp_pow_scale (m := 2000) (by omega) (Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left hqS 3))
    have hnn20 : 20 * (2 ^ q * 2 ^ q + 2) ≤ S ^ 4 := by
      have : 2 ≤ S ^ 2 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
      refine sp_pow_scale_le h1 (k := 2) (by decide) (m := 40) (by omega) ?_; omega
    have : S ^ 12 ≤ S ^ 35 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 4 ≤ S ^ 35 := Nat.pow_le_pow_right h1 (by decide)
    refine sp_pow_scale (m := 12) (by omega) ?_; dsimp only [innerBT]; omega
  let midBT := (2 ^ q * 2 ^ q + 1) * innerBT + 4 * (q + 2) * (700 * (2 ^ q + 1) ^ 2 * (q + 1) ^ 3) +
      4 * (5 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10)) + 2000 * (q + 2) ^ 2
  have hMid : midBT ≤ S ^ 39 := by
    have hm1 : (2 ^ q * 2 ^ q + 1) * innerBT ≤ 2 * S ^ 38 := by
      calc _ ≤ (2 * S ^ 2) * S ^ 36 := Nat.mul_le_mul hnn1 hInner
        _ = 2 * S ^ 38 := by ring
    have hm2 : 4 * (q + 2) * (700 * (2 ^ q + 1) ^ 2 * (q + 1) ^ 3) ≤ 4 * S ^ 5 := by
      calc _ ≤ 4 * S * S ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hqS) hBs
        _ = 4 * S ^ 5 := by ring
    have hm3 : 2000 * (q + 2) ^ 2 ≤ S ^ 3 :=
      sp_pow_scale (m := 2000) (by omega) (Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left hqS 2))
    have : S ^ 5 ≤ S ^ 38 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 4 ≤ S ^ 38 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 3 ≤ S ^ 38 := Nat.pow_le_pow_right h1 (by decide)
    refine sp_pow_scale (m := 12) (by omega) ?_; dsimp only [midBT]; omega
  have hOut1 : (q + 2) * midBT ≤ S ^ 40 := by
    calc _ ≤ S * S ^ 39 := Nat.mul_le_mul hqS hMid
      _ = S ^ 40 := by ring
  have hOut2 : 10 * (q + 2) * (700 * (2 ^ q + 1) ^ 2 * (q + 1) ^ 3) ≤ 10 * S ^ 5 := by
    calc _ ≤ 10 * S * S ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul_left 10 hqS) hBs
      _ = 10 * S ^ 5 := by ring
  have hOut3 : 2000 * (q + 2) ^ 2 ≤ S ^ 3 :=
    sp_pow_scale (m := 2000) (by omega) (Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left hqS 2))
  have : S ^ 5 ≤ S ^ 40 := Nat.pow_le_pow_right h1 (by decide)
  have : S ^ 4 ≤ S ^ 40 := Nat.pow_le_pow_right h1 (by decide)
  have : S ^ 3 ≤ S ^ 40 := Nat.pow_le_pow_right h1 (by decide)
  refine sp_pow_scale_le h1 (k := 40) (by decide) (m := 25) (by omega) ?_; dsimp only [midBT, innerBT] at hOut1; omega

private lemma sp_poly_roundAllLeaves {q bA S : ℕ} (hq : 4095 ≤ q) (hSeq : S = 2 ^ q + bA + 2) :
    costRoundAllLeaves q bA ≤ S ^ 20 := by
  obtain ⟨hS, _, _, h16q3, _, _, _, hbm, hN, hbA⟩ := sp_q_poly_le hq hSeq
  have h1 : 1 ≤ S := by omega
  have hb : 2 ^ Depth.bexp q ≤ S := le_trans (Nat.pow_le_pow_right (by norm_num) (by have := Depth.bexp_lt hq; omega)) hN
  have hm : Round.gridExp q ≤ S ^ 3 := le_trans (botExp_le_botExpMax hq (Nat.zero_le _)) hbm
  have hbTop : bTop q bA + 20 ≤ 3 * S := by
    have hkk : Depth.kk q + 1 ≤ q + 1 := kk_succ_le q
    have hmul : (Depth.kk q + 1) * 16 * (q + 1) ^ 2 ≤ 16 * (q + 1) ^ 3 := by
      calc (Depth.kk q + 1) * 16 * (q + 1) ^ 2 = 16 * ((Depth.kk q + 1) * (q + 1) ^ 2) := by ring
        _ ≤ 16 * ((q + 1) * (q + 1) ^ 2) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ hkk)
        _ = 16 * (q + 1) ^ 3 := by ring
    unfold bTop eTop; omega
  have hRL : costRoundLeaf (2 ^ Depth.bexp q) (Round.gridExp q) (bTop q bA) ≤ S ^ 14 := by
    unfold costRoundLeaf costSampleLeafCoords costEncodeLeaf
    have hb1 : 2 ^ Depth.bexp q + 1 ≤ 2 * S := by omega
    have hbm1 : bTop q bA + Round.gridExp q + 10 ≤ 4 * S ^ 3 := by
      have : S ≤ S ^ 3 := Nat.le_self_pow (by decide) S; omega
    have hbm2 : 2 ^ Depth.bexp q + Round.gridExp q + 20 ≤ 3 * S ^ 3 := by
      have : S ≤ S ^ 3 := Nat.le_self_pow (by decide) S; omega
    have t1 : 500 * (2 ^ Depth.bexp q + 1) ^ 4 * (bTop q bA + Round.gridExp q + 10) ≤ S ^ 13 := by
      have h4 : (2 ^ Depth.bexp q + 1) ^ 4 ≤ 16 * S ^ 4 := by
        calc _ ≤ (2 * S) ^ 4 := Nat.pow_le_pow_left hb1 4
          _ = 16 * S ^ 4 := by ring
      exact sp_pow_le h1 (sp_pow_scale (m := 32000) (by omega) (by
        calc _ ≤ 500 * (16 * S ^ 4) * (4 * S ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 500 h4) hbm1
          _ = 32000 * S ^ 7 := by ring)) (by decide)
    have t2 : 500 * (2 ^ Depth.bexp q + 1) ^ 2 * (bTop q bA + Round.gridExp q + 10) ^ 2 ≤ S ^ 13 := by
      have h2' : (2 ^ Depth.bexp q + 1) ^ 2 ≤ 4 * S ^ 2 := by
        calc _ ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left hb1 2
          _ = 4 * S ^ 2 := by ring
      have hsq : (bTop q bA + Round.gridExp q + 10) ^ 2 ≤ 16 * S ^ 6 := by
        calc _ ≤ (4 * S ^ 3) ^ 2 := Nat.pow_le_pow_left hbm1 2
          _ = 16 * S ^ 6 := by ring
      exact sp_pow_le h1 (sp_pow_scale (m := 32000) (by omega) (by
        calc _ ≤ 500 * (4 * S ^ 2) * (16 * S ^ 6) := Nat.mul_le_mul (Nat.mul_le_mul_left 500 h2') hsq
          _ = 32000 * S ^ 8 := by ring)) (by decide)
    have t3 : 100000 * (2 ^ Depth.bexp q + 1) ^ 6 * (2 ^ Depth.bexp q + Round.gridExp q + 20) ≤ S ^ 13 := by
      have h6 : (2 ^ Depth.bexp q + 1) ^ 6 ≤ 64 * S ^ 6 := by
        calc _ ≤ (2 * S) ^ 6 := Nat.pow_le_pow_left hb1 6
          _ = 64 * S ^ 6 := by ring
      exact sp_pow_le h1 (sp_pow_scale (m := 19200000) (by omega) (by
        calc _ ≤ 100000 * (64 * S ^ 6) * (3 * S ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 100000 h6) hbm2
          _ = 19200000 * S ^ 9 := by ring)) (by decide)
    have : 1 ≤ S ^ 13 := Nat.one_le_pow _ _ h1
    exact sp_pow_scale (m := 4) (by omega) (by omega)
  unfold costRoundAllLeaves; dsimp only
  have hN1_2 : (2 ^ q + 1) ^ 2 ≤ 4 * S ^ 2 := by
    calc _ ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * S ^ 2 := by ring
  have hBt : 5 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10) ≤ S ^ 4 :=
    sp_pow_scale (m := 60) (by omega) (by
      calc _ ≤ 5 * (4 * S ^ 2) * (3 * S) := Nat.mul_le_mul (Nat.mul_le_mul_left 5 hN1_2) (by omega)
        _ = 60 * S ^ 3 := by ring)
  have hBd : 90 * (2 ^ q + 1) ^ 2 ≤ S ^ 3 :=
    sp_pow_scale (m := 360) (by omega) (by
      calc _ ≤ 90 * (4 * S ^ 2) := Nat.mul_le_mul_left 90 hN1_2
        _ = 360 * S ^ 2 := by ring)
  have hBm : 5 * (2 ^ q + 1) ^ 2 * (Round.gridExp q + 12) ≤ S ^ 6 := by
    have : 12 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    exact sp_pow_scale (m := 40) (by omega) (by
      calc _ ≤ 5 * (4 * S ^ 2) * (2 * S ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 5 hN1_2) (by omega)
        _ = 40 * S ^ 5 := by ring)
  have hnn : 2 ^ q * 2 ^ q ≤ S ^ 2 := by rw [sq]; exact Nat.mul_le_mul hN hN
  have hnns : (2 ^ q * 2 ^ q).size ≤ S ^ 2 := le_trans (nat_size_le_self _) hnn
  let stepCost := 1 + (2 * (5 * (2 ^ q + 1) ^ 2 * (bTop q bA + 10)) + 2 * (2 ^ q * 2 ^ q) + 6) +
      (1 + costRoundLeaf (2 ^ Depth.bexp q) (Round.gridExp q) (bTop q bA) +
        (1 + 4 * (90 * (2 ^ q + 1) ^ 2) + 4 * (5 * (2 ^ q + 1) ^ 2 * (Round.gridExp q + 12))))
  have hStep : stepCost ≤ S ^ 15 := by
    have : S ^ 4 ≤ S ^ 14 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 2 ≤ S ^ 14 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 3 ≤ S ^ 14 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 6 ≤ S ^ 14 := Nat.pow_le_pow_right h1 (by decide)
    have : 20 ≤ S ^ 14 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    refine sp_pow_scale (m := 20) (by omega) ?_; dsimp only [stepCost]; omega
  have hLoop : (2 ^ q * 2 ^ q) * (stepCost + (5 * (2 ^ q * 2 ^ q).size + 17 + 1 + (2 * (2 ^ q * 2 ^ q).size + 10))) ≤ S ^ 18 := by
    have hIn : stepCost + (5 * (2 ^ q * 2 ^ q).size + 17 + 1 + (2 * (2 ^ q * 2 ^ q).size + 10)) ≤ 2 * S ^ 15 := by
      have : 28 ≤ S ^ 2 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
      have h7 : 7 * (2 ^ q * 2 ^ q).size + 28 ≤ S ^ 15 := by
        refine sp_pow_scale_le h1 (k := 2) (by decide) (m := 8) (by omega) ?_; omega
      omega
    exact sp_pow_scale (m := 2) (by omega) (by
      calc _ ≤ S ^ 2 * (2 * S ^ 15) := Nat.mul_le_mul hnn hIn
        _ = 2 * S ^ 17 := by ring)
  have : S ^ 4 ≤ S ^ 18 := Nat.pow_le_pow_right h1 (by decide)
  have : S ^ 3 ≤ S ^ 18 := Nat.pow_le_pow_right h1 (by decide)
  have : S ^ 6 ≤ S ^ 18 := Nat.pow_le_pow_right h1 (by decide)
  have : S ^ 2 ≤ S ^ 18 := Nat.pow_le_pow_right h1 (by decide)
  have : 50 ≤ S ^ 18 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
  refine sp_pow_scale_le h1 (k := 18) (by decide) (m := 20) (by omega) ?_; dsimp only [stepCost] at hLoop; omega

private lemma sp_poly_buPack {q bA S : ℕ} (hq : 4095 ≤ q) (hSeq : S = 2 ^ q + bA + 2) :
    buCostPackUnif q ≤ S ^ 12 := by
  obtain ⟨hS, _, hq3, _, _, _, _, _, hN, _⟩ := sp_q_poly_le hq hSeq
  have h1 : 1 ≤ S := by omega
  have hN1_2 : (2 ^ q + 1) ^ 2 ≤ 4 * S ^ 2 := by
    calc _ ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * S ^ 2 := by ring
  have hBd : (95 + 5 * q) * (2 ^ q + 1) ^ 2 ≤ S ^ 4 :=
    sp_pow_scale (m := 40) (by omega) (by
      have h95 : 95 + 5 * q ≤ 10 * S := by omega
      calc _ ≤ (10 * S) * (4 * S ^ 2) := Nat.mul_le_mul h95 hN1_2
        _ = 40 * S ^ 3 := by ring)
  unfold buCostPackUnif
  refine Finset.sup_le fun h hh => ?_
  have hh' : h < Depth.kk q + 1 := Finset.mem_range.mp hh
  unfold costPackNodeDesc; dsimp only
  let Marr := nodeCnt q (Depth.kk q + 1 - h)
  let R := (Round.shp q).R h
  have hMarr : Marr ≤ S ^ 2 := le_trans (nodeCnt_le_sq hq (by omega)) (Nat.pow_le_pow_left hN 2)
  have hMs : Marr.size ≤ S ^ 2 := le_trans (nat_size_le_self Marr) hMarr
  have hR : R ≤ S := le_trans (Nat.pow_le_pow_right (by norm_num) (uB_le_l hq hh')) hN
  have hRs : R.size ≤ S := le_trans (nat_size_le_self R) hR
  have hRow : 1 + R * (1 + (95 + 5 * q) * (2 ^ q + 1) ^ 2) ≤ S ^ 6 := by
    have : 1 ≤ S ^ 4 := Nat.one_le_pow _ _ h1
    have : 1 ≤ S ^ 5 := Nat.one_le_pow _ _ h1
    have hm : R * (1 + (95 + 5 * q) * (2 ^ q + 1) ^ 2) ≤ 2 * S ^ 5 := by
      calc _ ≤ S * (2 * S ^ 4) := Nat.mul_le_mul hR (by omega)
        _ = 2 * S ^ 5 := by ring
    exact sp_pow_scale (m := 3) (by omega) (by omega)
  have hGrid : 1 + R * (1 + (1 + R * (1 + (95 + 5 * q) * (2 ^ q + 1) ^ 2))) ≤ S ^ 8 := by
    have : 1 ≤ S ^ 6 := Nat.one_le_pow _ _ h1
    have : 1 ≤ S ^ 7 := Nat.one_le_pow _ _ h1
    have hm : R * (1 + (1 + R * (1 + (95 + 5 * q) * (2 ^ q + 1) ^ 2))) ≤ 2 * S ^ 7 := by
      calc _ ≤ S * (2 * S ^ 6) := Nat.mul_le_mul hR (by omega)
        _ = 2 * S ^ 7 := by ring
    exact sp_pow_scale (m := 3) (by omega) (by omega)
  let inCost := 1 + (4 * (Marr.size + 4) + 10) +
      (1 + (2 * ((95 + 5 * q) * (2 ^ q + 1) ^ 2) + 2 * (Marr.size + 4) + 6) +
        (2 * (1 + R * (1 + (95 + 5 * q) * (2 ^ q + 1) ^ 2)) + 2 * ((95 + 5 * q) * (2 ^ q + 1) ^ 2) + 4))
  have hIn : inCost ≤ S ^ 7 := by
    have : S ^ 2 ≤ S ^ 6 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 4 ≤ S ^ 6 := Nat.pow_le_pow_right h1 (by decide)
    have : 50 ≤ S ^ 6 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    refine sp_pow_scale (m := 20) (by omega) ?_; dsimp only [inCost]; omega
  let outCost := 1 + 1 + (1 + (4 * (Marr.size + 4) ^ 2 + 20) +
      (1 + (1 + 2 + (R * (5 * R.size + 17 + (1 + inCost + (2 * R.size + 10))) + (5 * R.size + 17))) +
        (2 * (1 + R * (1 + (1 + R * (1 + (95 + 5 * q) * (2 ^ q + 1) ^ 2)))) +
          2 * (1 + R * (1 + (95 + 5 * q) * (2 ^ q + 1) ^ 2)) + 4)))
  have hOut : outCost ≤ S ^ 10 := by
    have hM2 : 4 * (Marr.size + 4) ^ 2 ≤ 16 * S ^ 4 := by
      have : 4 ≤ S ^ 2 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
      calc _ ≤ 4 * (2 * S ^ 2) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
        _ = 16 * S ^ 4 := by ring
    have hRloop : R * (5 * R.size + 17 + (1 + inCost + (2 * R.size + 10))) ≤ 2 * S ^ 8 := by
      have : 7 * R.size + 28 ≤ S ^ 7 :=
        sp_pow_le h1 (sp_lin_le_sq (m := 8) (by omega) (by omega)) (by decide)
      calc _ ≤ S * (2 * S ^ 7) := Nat.mul_le_mul hR (by omega)
        _ = 2 * S ^ 8 := by ring
    have : S ^ 4 ≤ S ^ 8 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 6 ≤ S ^ 8 := Nat.pow_le_pow_right h1 (by decide)
    have : S ≤ S ^ 8 := Nat.le_self_pow (by decide) S
    refine sp_pow_scale_le h1 (k := 8) (by decide) (m := 40) (by omega) ?_; dsimp only [outCost]; omega
  have hRloop2 : R * (5 * R.size + 17 + (1 + outCost + (2 * R.size + 10))) ≤ 2 * S ^ 11 := by
    have : 7 * R.size + 28 ≤ S ^ 10 :=
      sp_pow_le h1 (sp_lin_le_sq (m := 8) (by omega) (by omega)) (by decide)
    calc _ ≤ S * (2 * S ^ 10) := Nat.mul_le_mul hR (by omega)
      _ = 2 * S ^ 11 := by ring
  have h8s : 8 * (300 * (q + 1) ^ 3) ≤ S ^ 11 :=
    sp_pow_le h1 (sp_lin_le_sq (m := 2400) (by omega) (by omega)) (by decide)
  have : S ^ 8 ≤ S ^ 11 := Nat.pow_le_pow_right h1 (by decide)
  have : S ≤ S ^ 11 := Nat.le_self_pow (by decide) S
  refine sp_pow_scale (m := 20) (by omega) ?_
  dsimp only [Marr, R, outCost, inCost] at hRloop2 hGrid hRs hMs h8s ⊢; omega

private lemma sp_poly_buFmap {S M hc bB E bP : ℕ} (hS : 1000000000 ≤ S)
    (hM : M ≤ S) (hhc : hc ≤ S) (h2hc : 2 ^ hc ≤ S)
    (hbB : bB ≤ 2 * S ^ 3) (hE : E ≤ 2 * S ^ 3) (hbP : bP ≤ S ^ 4) :
    costFmapD M hc (bB + 3) E bP ≤ S ^ 19 := by
  have h1 : 1 ≤ S := by omega
  have h2 : 2 ≤ S := by omega
  unfold costFmapD; dsimp only
  let bY := max (bB + 3) (E + 1)
  let bPp := 3 * (2 * M).size + 10 * bY + 6 * E + 22
  have hbY : bY ≤ 3 * S ^ 3 := by
    have : 3 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    dsimp only [bY]; omega
  have hbPp : bPp ≤ S ^ 5 := by
    have h2ms : (2 * M).size ≤ 2 * S := le_trans (nat_size_le_self _) (by omega)
    have : S ≤ S ^ 3 := Nat.le_self_pow (by decide) S
    have : 22 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    exact sp_pow_le h1 (sp_pow_scale (m := 50) (by omega) (by dsimp only [bPp]; omega : bPp ≤ 50 * S ^ 3)) (by decide)
  have hM2_sq : (M + 1) ^ 2 ≤ 4 * S ^ 2 := by
    calc _ ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * S ^ 2 := by ring
  have h2M_sq : (2 * M + 1) ^ 2 ≤ 9 * S ^ 2 := by
    calc _ ≤ (3 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 9 * S ^ 2 := by ring
  have hHd : costHdCpartD M hc (bB + 3) E ≤ S ^ 15 := by
    unfold costHdCpartD; dsimp only
    have h13 : 13 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    have hS3 : S ≤ S ^ 3 := Nat.le_self_pow (by decide) S
    have hBc : 200 * (M + 1) ^ 2 * (bB + 3 + 10) + 500 * (M + hc + (bB + 3) + E + 20) ^ 2 ≤ S ^ 11 := by
      have t1 : 200 * (M + 1) ^ 2 * (bB + 3 + 10) ≤ 2400 * S ^ 5 := by
        calc _ ≤ 200 * (4 * S ^ 2) * (3 * S ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 200 hM2_sq) (by omega)
          _ = 2400 * S ^ 5 := by ring
      have t2 : 500 * (M + hc + (bB + 3) + E + 20) ^ 2 ≤ 24500 * S ^ 6 := by
        calc _ ≤ 500 * (7 * S ^ 3) ^ 2 := Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left (by omega) 2)
          _ = 24500 * S ^ 6 := by ring
      have : S ^ 5 ≤ S ^ 6 := Nat.pow_le_pow_right h1 (by decide)
      refine sp_pow_scale_le h1 (k := 6) (by decide) (m := 26900) (by omega) ?_; omega
    have hcbm := sp_poly_buildMat hS (N := 2 * M) (by omega) (sp_pow_le h1 (sp_pow_scale (m := 3) (by omega) hbY) (by decide)) hBc
    have hpre : 1 + 40 * (M + 1) ^ 2 * (bB + 3 + 10) + (1 + (6 * M + 20) + (1 + (2 * hc + 20) + (1 + (10 * E + 40)))) ≤ S ^ 14 := by
      have t1 : 40 * (M + 1) ^ 2 * (bB + 3 + 10) ≤ 480 * S ^ 5 := by
        calc _ ≤ 40 * (4 * S ^ 2) * (3 * S ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 40 hM2_sq) (by omega)
          _ = 480 * S ^ 5 := by ring
      have : S ^ 3 ≤ S ^ 5 := Nat.pow_le_pow_right h1 (by decide)
      have : S ≤ S ^ 5 := Nat.le_self_pow (by decide) S
      refine sp_pow_scale_le h1 (k := 5) (by decide) (m := 600) (by omega) ?_; omega
    refine sp_pow_scale (m := 2) (by omega) ?_; dsimp only [bY] at hcbm; omega
  have hPp : costPpMatD (2 * M) bY E ≤ S ^ 17 := by
    unfold costPpMatD; dsimp only
    have hS3 : S ≤ S ^ 3 := Nat.le_self_pow (by decide) S
    have h10 : 10 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    have hb2 : (2 * M).size + 4 * bY + 2 ≤ 15 * S ^ 3 := by
      have : (2 * M).size ≤ 2 * S := le_trans (nat_size_le_self _) (by omega); omega
    have hm1 : costMatMulD (2 * M) bY ≤ S ^ 16 :=
      sp_poly_matMul_gen hS (by omega) (sp_pow_le h1 (sp_pow_scale (m := 3) (by omega) hbY) (by decide))
    have hm2 : costMatMulD (2 * M) (max (max bY E + 3) (max ((2 * M).size + 4 * bY + 2) (2 * E + 1) + 3)) ≤ S ^ 16 := by
      refine sp_poly_matMul_gen hS (by omega) (sp_pow_scale_le h1 (k := 3) (by decide) (m := 16) (by omega) ?_); omega
    have hbm1_bc : 120 * (2 * M + 1) ^ 2 * (bY + 10) + 80 * (2 * M + bY + E + 10) ≤ S ^ 11 := by
      have t1 : 120 * (2 * M + 1) ^ 2 * (bY + 10) ≤ 4320 * S ^ 5 := by
        calc _ ≤ 120 * (9 * S ^ 2) * (4 * S ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 120 h2M_sq) (by linarith only [hbY, h10])
          _ = 4320 * S ^ 5 := by ring
      have hS5 : S ≤ S ^ 5 := Nat.le_self_pow (by decide) S
      have hS35 : S ^ 3 ≤ S ^ 5 := Nat.pow_le_pow_right h1 (by decide)
      have t2 : 80 * (2 * M + bY + E + 10) ≤ 800 * S ^ 5 := by linarith only [hM, hbY, hE, h10, hS5, hS35]
      refine sp_pow_scale_le h1 (k := 5) (by decide) (m := 6000) (by omega) ?_; linarith only [t1, t2]
    have hbm1_b : max bY E + 3 ≤ S ^ 5 := by
      have hmx : max bY E ≤ 3 * S ^ 3 := max_le hbY (by linarith only [hE])
      exact sp_pow_scale_le h1 (k := 3) (by decide) (m := 4) (by linarith only [hS]) (by linarith only [hmx, h10])
    have hbm1 := sp_poly_buildMat hS (N := 2 * M) (by omega) hbm1_b hbm1_bc
    have hbm2_bc : 120 * (2 * M + 1) ^ 2 * (((2 * M).size + 4 * bY + 2) + 10) +
        80 * (2 * M + ((2 * M).size + 4 * bY + 2) + 2 * E + 10) ≤ S ^ 11 := by
      have t1 : 120 * (2 * M + 1) ^ 2 * (((2 * M).size + 4 * bY + 2) + 10) ≤ 17280 * S ^ 5 := by
        calc _ ≤ 120 * (9 * S ^ 2) * (16 * S ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 120 h2M_sq) (by linarith only [hb2, h10])
          _ = 17280 * S ^ 5 := by ring
      have hS5 : S ≤ S ^ 5 := Nat.le_self_pow (by decide) S
      have hS35 : S ^ 3 ≤ S ^ 5 := Nat.pow_le_pow_right h1 (by decide)
      have t2 : 80 * (2 * M + ((2 * M).size + 4 * bY + 2) + 2 * E + 10) ≤ 2400 * S ^ 5 := by
        linarith only [hM, hb2, hE, h10, hS5, hS35]
      refine sp_pow_scale_le h1 (k := 5) (by decide) (m := 20000) (by linarith only [hS]) ?_; linarith only [t1, t2]
    have hbm2_b : max ((2 * M).size + 4 * bY + 2) (2 * E + 1) + 3 ≤ S ^ 5 := by
      have hmx : max ((2 * M).size + 4 * bY + 2) (2 * E + 1) ≤ 15 * S ^ 3 :=
        max_le hb2 (by linarith only [hE, h10])
      exact sp_pow_scale_le h1 (k := 3) (by decide) (m := 16) (by linarith only [hS]) (by linarith only [hmx, h10])
    have hbm2 := sp_poly_buildMat hS (N := 2 * M) (by omega) hbm2_b hbm2_bc
    have h40 : 40 * (2 * M + 1) ^ 2 * (bY + 10) ≤ S ^ 16 :=
      sp_pow_le h1 (sp_pow_scale (m := 1440) (by linarith only [hS]) (by
        calc _ ≤ 40 * (9 * S ^ 2) * (4 * S ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 40 h2M_sq) (by linarith only [hbY, h10])
          _ = 1440 * S ^ 5 := by ring)) (by decide)
    have hS14 : S ^ 14 ≤ S ^ 16 := Nat.pow_le_pow_right h1 (by decide)
    have hS316 : S ^ 3 ≤ S ^ 16 := Nat.pow_le_pow_right h1 (by decide)
    have h100 : 100 ≤ S ^ 16 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    refine sp_pow_scale (m := 40) (by linarith only [hS]) ?_
    linarith only [hm1, hm2, hbm1, hbm2, h40, hM, hbY, hE, hS3, hS14, hS316, h100]
  have hMMp : costMatMulD (2 * M) (max bPp bP) ≤ S ^ 16 :=
    sp_poly_matMul_gen hS (by omega) (sp_pow_le h1 (max_le hbPp (sp_pow_le h1 hbP (by decide))) (by decide))
  let bodyF := 1 + costHdCpartD M hc (bB + 3) E +
      (1 + costPpMatD (2 * M) bY E +
        (1 + costMatMulD (2 * M) (max bPp bP) + 40 * (2 * M + 1) ^ 2 * (bP + 10)))
  have hBody : bodyF ≤ 5 * S ^ 17 := by
    have h40 : 40 * (2 * M + 1) ^ 2 * (bP + 10) ≤ S ^ 17 := by
      have h10 : 10 ≤ S ^ 4 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
      exact sp_pow_le h1 (sp_pow_scale (m := 720) (by linarith only [hS]) (by
        calc _ ≤ 40 * (9 * S ^ 2) * (2 * S ^ 4) := Nat.mul_le_mul (Nat.mul_le_mul_left 40 h2M_sq) (by linarith only [hbP, h10])
          _ = 720 * S ^ 6 := by ring)) (by decide)
    have hS15 : S ^ 15 ≤ S ^ 17 := Nat.pow_le_pow_right h1 (by decide)
    have hS16 : S ^ 16 ≤ S ^ 17 := Nat.pow_le_pow_right h1 (by decide)
    have h3 : 3 ≤ S ^ 17 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    dsimp only [bodyF]; linarith only [hHd, hPp, hMMp, h40, hS15, hS16, h3]
  have hLoop : 1 + (1 + 2 + (2 ^ hc * ((5 * (hc + 1) + 17) + (1 + bodyF + (2 * (hc + 1) + 10))) +
      (5 * (hc + 1) + 17))) ≤ 10 * S ^ 18 := by
    have h7 : 7 * (hc + 1) + 28 ≤ S ^ 17 :=
      sp_pow_le h1 (sp_lin_le_sq (m := 8) (by linarith only [hS]) (by omega)) (by decide)
    have hmul : 2 ^ hc * ((5 * (hc + 1) + 17) + (1 + bodyF + (2 * (hc + 1) + 10))) ≤ 6 * S ^ 18 := by
      calc _ ≤ S * (6 * S ^ 17) := Nat.mul_le_mul h2hc (by linarith only [hBody, h7])
        _ = 6 * S ^ 18 := by ring
    have h5 : 5 * (hc + 1) + 21 ≤ S ^ 18 :=
      sp_pow_le h1 (sp_lin_le_sq (m := 6) (by linarith only [hS]) (by omega)) (by decide)
    linarith only [hmul, h5]
  have hOne : costOneD (2 * M) ≤ S ^ 14 := by
    unfold costOneD
    exact sp_poly_buildMat hS (N := 2 * M) (by omega) (sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide))
      (sp_pow_le h1 (sp_lin_le_sq (m := 9) (by linarith only [hS]) (by omega)) (by decide))
  have hNeg : costNegIBlk01 M bP ≤ S ^ 14 := by
    unfold costNegIBlk01
    have h10 : 10 ≤ S ^ 4 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    refine sp_poly_buildMat hS (N := M) (by omega) (sp_pow_le h1 hbP (by decide)) ?_
    have t1 : 120 * (2 * M + 1) ^ 2 * (bP + 10) ≤ 2160 * S ^ 6 := by
      calc _ ≤ 120 * (9 * S ^ 2) * (2 * S ^ 4) := Nat.mul_le_mul (Nat.mul_le_mul_left 120 h2M_sq) (by linarith only [hbP, h10])
        _ = 2160 * S ^ 6 := by ring
    have hS6 : S ≤ S ^ 6 := Nat.le_self_pow (by decide) S
    have hS46 : S ^ 4 ≤ S ^ 6 := Nat.pow_le_pow_right h1 (by decide)
    refine sp_pow_scale_le h1 (k := 6) (by decide) (m := 2500) (by linarith only [hS]) ?_
    linarith only [t1, hM, hbP, h10, hS6, hS46]
  have h40b : 40 * (M + 1) ^ 2 * (bB + 3 + 10) ≤ S ^ 18 := by
    have h13 : 13 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    exact sp_pow_le h1 (sp_pow_scale (m := 480) (by linarith only [hS]) (by
      calc _ ≤ 40 * (4 * S ^ 2) * (3 * S ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 40 hM2_sq) (by linarith only [hbB, h13])
        _ = 480 * S ^ 5 := by ring)) (by decide)
  have hS14 : S ^ 14 ≤ S ^ 18 := Nat.pow_le_pow_right h1 (by decide)
  have hS18 : S ≤ S ^ 18 := Nat.le_self_pow (by decide) S
  refine sp_pow_scale (m := 40) (by linarith only [hS]) ?_
  dsimp only [bodyF, bY, bPp] at hLoop
  linarith only [h40b, hOne, hLoop, hNeg, hM, hhc, hS, hS14, hS18]

private lemma sp_poly_buNode4 {q bA S : ℕ} (hq : 4095 ≤ q) (hSeq : S = 2 ^ q + bA + 2) :
    buCostNode4Unif q ≤ S ^ 22 := by
  obtain ⟨hS, _, _, h16q3, _, _, _, hbm, hN, _⟩ := sp_q_poly_le hq hSeq
  have h1 : 1 ≤ S := by omega
  have h2 : 2 ≤ S := by omega
  unfold buCostNode4Unif
  refine Finset.sup_le fun h hh => ?_
  have hh' : h < Depth.kk q + 1 := Finset.mem_range.mp hh
  let Marr := nodeCnt q (Depth.kk q + 1 - h)
  let R := (Round.shp q).R h
  let Nh := 2 ^ Round.bB q h
  let M := R * Nh
  let hc := Round.hcL q h
  let jc := Round.jcL q h
  let eh := botExp q h
  let bC := eh + 2
  let bV := 4 * Round.tW q * (Round.uB q h + Round.bB q h) + 2
  let bP := 2 ^ hc * (3 * (eh + jc + 1) + 1) + 2
  have hM_eq : M = 2 ^ Round.bB q (h + 1) := by
    show 2 ^ Round.uB q h * 2 ^ Round.bB q h = 2 ^ Round.bB q (h + 1)
    rw [← pow_add, bB_succ hq hh']
  have hM : M ≤ S := le_trans (by rw [hM_eq]; exact Nat.pow_le_pow_right (by norm_num) (bB_le_l hq (h + 1))) hN
  have hR : R ≤ S := le_trans (Nat.pow_le_pow_right (by norm_num) (uB_le_l hq hh')) hN
  have hNh : Nh ≤ S := le_trans (Nat.pow_le_pow_right (by norm_num) (bB_le_l hq h)) hN
  have hMarr : Marr ≤ S ^ 2 := le_trans (nodeCnt_le_sq hq (by omega)) (Nat.pow_le_pow_left hN 2)
  have hhc : hc ≤ q := by have := Round.hc_add_jc hq h; have := uB_le_l hq hh'; dsimp only [Round.uB] at *; omega
  have hjc : jc ≤ q := by have := Round.hc_add_jc hq h; have := uB_le_l hq hh'; dsimp only [Round.uB] at *; omega
  have h2hc : 2 ^ hc ≤ S := le_trans (Nat.pow_le_pow_right (by norm_num) hhc) hN
  have heh : eh ≤ S ^ 3 := le_trans (botExp_le_botExpMax hq (Nat.le_of_lt hh')) hbm
  have hbP : bP ≤ S ^ 4 := by
    have h1' : 2 ^ hc * (3 * (eh + jc + 1) + 1) ≤ botExp q (h + 1) := by
      show _ ≤ 2 ^ hc * (3 * (eh + jc + 1) + 1) + 4 + 2 * (4 * Round.tW q * (Round.uB q h + Round.bB q h)); omega
    have h2' : botExp q (h + 1) ≤ S ^ 3 := le_trans (botExp_le_botExpMax hq hh') hbm
    have : 2 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    exact sp_pow_scale (m := 2) (by omega) (by dsimp only [bP]; omega)
  have hbV : bV ≤ S := by
    have hqH : Round.uB q h + Round.bB q h ≤ q := uB_add_bB_le_l hq hh'
    have htW : Round.tW q = 2 * (q + 1) := rfl
    have h1' : 4 * (2 * (q + 1)) * (Round.uB q h + Round.bB q h) ≤ 8 * (q + 1) ^ 2 := by nlinarith only [hqH]
    have h2' : (q + 1) ^ 2 ≤ (q + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    have h3' : 8 * (q + 1) ^ 2 + 2 ≤ 16 * (q + 1) ^ 3 := by nlinarith only [hq, h2']
    dsimp only [bV]; rw [htW]; omega
  have hE : eh + jc + 1 ≤ 2 * S ^ 3 := by
    have : jc + 1 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide); omega
  have hbB : bC + jc + 1 ≤ 2 * S ^ 3 := by
    have : jc + 3 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide); dsimp only [bC]; omega
  have hM2_sq : (M + 1) ^ 2 ≤ 4 * S ^ 2 := by
    calc _ ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * S ^ 2 := by ring
  have hAsm : costAsmScaledD Marr R Nh bC (jc + 1) ≤ S ^ 15 := by
    unfold costAsmScaledD; dsimp only
    have hBc : 250 * (Marr + 1) * (Nh + 1) ^ 2 * (bC + (jc + 1) + 10) +
        200 * (R * Nh + Marr + (jc + 1) + 10) ^ 2 ≤ S ^ 11 := by
      have ha : Marr + 1 ≤ 2 * S ^ 2 := by have : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ h1; omega
      have hb' : (Nh + 1) ^ 2 ≤ 4 * S ^ 2 := by
        calc _ ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * S ^ 2 := by ring
      have hc' : bC + (jc + 1) + 10 ≤ 3 * S ^ 3 := by
        have : 10 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide); omega
      have t1 : 250 * (Marr + 1) * (Nh + 1) ^ 2 * (bC + (jc + 1) + 10) ≤ S ^ 8 :=
        sp_pow_scale (m := 6000) (by omega) (by
          calc _ ≤ 250 * (2 * S ^ 2) * (4 * S ^ 2) * (3 * S ^ 3) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 250 ha) hb') hc'
            _ = 6000 * S ^ 7 := by ring)
      have t2 : 200 * (R * Nh + Marr + (jc + 1) + 10) ^ 2 ≤ S ^ 5 := by
        have : S ≤ S ^ 2 := Nat.le_self_pow (by decide) S
        have : R * Nh ≤ S ^ 2 := by rw [sq]; exact Nat.mul_le_mul hR hNh
        exact sp_pow_scale (m := 3200) (by omega) (by
          calc _ ≤ 200 * (4 * S ^ 2) ^ 2 := Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (by omega) 2)
            _ = 3200 * S ^ 4 := by ring)
      have : S ^ 5 ≤ S ^ 8 := Nat.pow_le_pow_right h1 (by decide)
      refine sp_pow_scale_le h1 (k := 8) (by decide) (m := 2) (by omega) ?_; omega
    have hcbm := sp_poly_buildMat hS (N := R * Nh) (b := bC + (jc + 1)) (by dsimp only [M] at hM; omega)
      (sp_pow_le h1 (sp_pow_scale (m := 2) (by omega) (by omega : bC + (jc + 1) ≤ 2 * S ^ 3)) (by decide)) hBc
    have h10 : 1 + 10 * (R + Nh + 4) ^ 2 ≤ S ^ 14 := by
      have : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ h1
      exact sp_pow_le h1 (sp_pow_scale (m := 91) (by omega) (by
        calc _ ≤ S ^ 2 + 10 * (3 * S) ^ 2 := Nat.add_le_add this (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega) 2))
          _ = 91 * S ^ 2 := by ring)) (by decide)
    refine sp_pow_scale (m := 2) (by omega) ?_; omega
  have hGm : costGmapD M hc (bC + jc + 1) (eh + jc + 1) bP ≤ S ^ 20 := by
    let bB := bC + jc + 1
    let E := eh + jc + 1
    have hbB' : bB ≤ 2 * S ^ 3 := hbB
    have hSG : costScaleGaussD M bB ≤ S ^ 15 := by
      unfold costScaleGaussD
      have h10 : 10 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
      have hBc : 120 * (M + 1) ^ 2 * (bB + 10) + 120 * (bB + 10) ≤ S ^ 11 := by
        have hS35 : S ^ 3 ≤ S ^ 5 := Nat.pow_le_pow_right h1 (by decide)
        have t1 : 120 * (M + 1) ^ 2 * (bB + 10) ≤ 1440 * S ^ 5 := by
          calc _ ≤ 120 * (4 * S ^ 2) * (3 * S ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 120 hM2_sq) (by linarith only [hbB', h10])
            _ = 1440 * S ^ 5 := by ring
        refine sp_pow_scale_le h1 (k := 5) (by decide) (m := 1800) (by linarith only [hS]) ?_; linarith only [t1, hbB', h10, hS35]
      have hcbm := sp_poly_buildMat hS (N := M) (by omega)
        (sp_pow_le h1 (sp_pow_scale (m := 3) (by linarith only [hS]) (by linarith only [hbB', h10] : bB + 3 ≤ 3 * S ^ 3)) (by decide)) hBc
      have h40 : 1 + 40 * (M + 1) ^ 2 * (bB + 10) ≤ S ^ 14 := by
        have h15 : 1 ≤ S ^ 5 := Nat.one_le_pow _ _ h1
        have t1 : 40 * (M + 1) ^ 2 * (bB + 10) ≤ 480 * S ^ 5 := by
          calc _ ≤ 40 * (4 * S ^ 2) * (3 * S ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 40 hM2_sq) (by linarith only [hbB', h10])
            _ = 480 * S ^ 5 := by ring
        refine sp_pow_scale_le h1 (k := 5) (by decide) (m := 481) (by linarith only [hS]) ?_; linarith only [t1, h15]
      refine sp_pow_scale (m := 2) (by linarith only [hS]) ?_; linarith only [h40, hcbm]
    have hFm : costFmapD M hc (bB + 3) E bP ≤ S ^ 19 :=
      sp_poly_buFmap hS hM (by omega) h2hc hbB hE hbP
    have hComb : costCombineGmap M bP ≤ S ^ 15 := by
      unfold costCombineGmap
      have h10 : 10 ≤ S ^ 4 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
      have hcbm_bc : 400 * (M + 1) ^ 2 * (bP + 10) + 300 * (bP + 10) ≤ S ^ 11 := by
        have t1 : 400 * (M + 1) ^ 2 * (bP + 10) ≤ 3200 * S ^ 6 := by
          calc _ ≤ 400 * (4 * S ^ 2) * (2 * S ^ 4) := Nat.mul_le_mul (Nat.mul_le_mul_left 400 hM2_sq) (by linarith only [hbP, h10])
            _ = 3200 * S ^ 6 := by ring
        have hS46 : S ^ 4 ≤ S ^ 6 := Nat.pow_le_pow_right h1 (by decide)
        refine sp_pow_scale_le h1 (k := 6) (by decide) (m := 4000) (by linarith only [hS]) ?_; linarith only [t1, hbP, h10, hS46]
      have hcbm := sp_poly_buildMat hS (N := M) (by omega)
        (sp_pow_scale (m := 2) (by linarith only [hS]) (by linarith only [hbP, h10] : bP + 5 ≤ 2 * S ^ 4)) hcbm_bc
      have h40 : 1 + 40 * (M + 1) ^ 2 * (bP + 10) ≤ S ^ 14 := by
        have h16 : 1 ≤ S ^ 6 := Nat.one_le_pow _ _ h1
        have t1 : 40 * (M + 1) ^ 2 * (bP + 10) ≤ 320 * S ^ 6 := by
          calc _ ≤ 40 * (4 * S ^ 2) * (2 * S ^ 4) := Nat.mul_le_mul (Nat.mul_le_mul_left 40 hM2_sq) (by linarith only [hbP, h10])
            _ = 320 * S ^ 6 := by ring
        refine sp_pow_scale_le h1 (k := 6) (by decide) (m := 321) (by linarith only [hS]) ?_; linarith only [t1, h16]
      refine sp_pow_scale (m := 2) (by linarith only [hS]) ?_; linarith only [h40, hcbm]
    unfold costGmapD; dsimp only
    have : S ^ 15 ≤ S ^ 19 := Nat.pow_le_pow_right h1 (by decide)
    have : 10 ≤ S ^ 19 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    refine sp_pow_scale (m := 12) (by omega) ?_; dsimp only [bB, E] at hSG hFm hComb ⊢; omega
  unfold costEvalNode4Scale; dsimp only
  have hTr : costMatTransOpD M bV ≤ S ^ 7 := by
    unfold costMatTransOpD
    have h4 : (M + 1) ^ 4 ≤ 16 * S ^ 4 := by
      calc _ ≤ (2 * S) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        _ = 16 * S ^ 4 := by ring
    exact sp_pow_le h1 (sp_pow_scale (m := 6400) (by omega) (by
      calc _ ≤ 200 * (16 * S ^ 4) * (2 * S) := Nat.mul_le_mul (Nat.mul_le_mul_left 200 h4) (by omega)
        _ = 6400 * S ^ 5 := by ring)) (by decide)
  have hbG : bP + 5 ≤ S ^ 5 := by
    have : 5 ≤ S ^ 4 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    exact sp_pow_scale (m := 2) (by omega) (by omega)
  have hM1 : costMatMulD M (max bV (bP + 5)) ≤ S ^ 16 :=
    sp_poly_matMul_gen hS (by omega) (sp_pow_le h1 (max_le (le_trans hbV (Nat.le_self_pow (by decide) S)) hbG) (by decide))
  have hbTmp : M.size + 4 * max bV (bP + 5) + 2 ≤ S ^ 6 := by
    have : M.size ≤ S := le_trans (nat_size_le_self M) hM
    have : S ≤ S ^ 5 := Nat.le_self_pow (by decide) S
    have : max bV (bP + 5) ≤ S ^ 5 := max_le (le_trans hbV this) hbG
    exact sp_pow_scale (m := 6) (by omega) (by omega)
  have hM2 : costMatMulD M (max (M.size + 4 * max bV (bP + 5) + 2) bV) ≤ S ^ 16 :=
    sp_poly_matMul_gen hS (by omega) (max_le hbTmp (le_trans hbV (Nat.le_self_pow (by decide) S)))
  have : S ^ 15 ≤ S ^ 20 := Nat.pow_le_pow_right h1 (by decide)
  have : S ^ 16 ≤ S ^ 20 := Nat.pow_le_pow_right h1 (by decide)
  have : S ^ 7 ≤ S ^ 20 := Nat.pow_le_pow_right h1 (by decide)
  have : S ^ 3 ≤ S ^ 20 := Nat.pow_le_pow_right h1 (by decide)
  have : S ≤ S ^ 20 := Nat.le_self_pow (by decide) S
  refine sp_pow_scale_le h1 (k := 20) (by decide) (m := 20) (by omega) ?_
  dsimp only [Marr, R, Nh, M, hc, jc, eh, bC, bV, bP] at hAsm hGm hTr hM1 hM2 heh hjc ⊢; omega

private lemma sp_poly_evalBottomUp {q bA S : ℕ} (hq : 4095 ≤ q) (hSeq : S = 2 ^ q + bA + 2) :
    costEvalBottomUp q ≤ S ^ 34 := by
  obtain ⟨hS, hqS, hq3, _, _, _, _, hbm, hN, _⟩ := sp_q_poly_le hq hSeq
  have h1 : 1 ≤ S := by omega
  have h2 : 2 ≤ S := by omega
  have hN1_2 : (2 ^ q + 1) ^ 2 ≤ 4 * S ^ 2 := by
    calc _ ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * S ^ 2 := by ring
  have hBd : (95 + 5 * q) * (2 ^ q + 1) ^ 2 ≤ S ^ 4 :=
    sp_pow_scale (m := 40) (by omega) (by
      calc _ ≤ (10 * S) * (4 * S ^ 2) := Nat.mul_le_mul (by omega) hN1_2
        _ = 40 * S ^ 3 := by ring)
  have hBm : 5 * (2 ^ q + 1) ^ 2 * (botExpMax q + 12) ≤ S ^ 6 := by
    have : 12 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    exact sp_pow_scale (m := 40) (by omega) (by
      calc _ ≤ 5 * (4 * S ^ 2) * (2 * S ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 5 hN1_2) (by omega)
        _ = 40 * S ^ 5 := by ring)
  have hBs : 700 * (2 ^ q + 1) ^ 2 * (q + 1) ^ 3 ≤ S ^ 4 :=
    sp_pow_scale (m := 2800) (by omega) (by
      calc _ ≤ 700 * (4 * S ^ 2) * S := Nat.mul_le_mul (Nat.mul_le_mul_left 700 hN1_2) hq3
        _ = 2800 * S ^ 3 := by ring)
  have hPackU : buCostPackUnif q ≤ S ^ 12 := sp_poly_buPack hq hSeq
  have hNode4U : buCostNode4Unif q ≤ S ^ 22 := sp_poly_buNode4 hq hSeq
  have hPWq : costEvalPolyWalshFlat q (Round.tW q) ≤ S ^ 11 := by
    unfold costEvalPolyWalshFlat costEvalPolyWalsh
    have htW : Round.tW q + 2 ≤ S := by unfold Round.tW; omega
    have t1 : 600000 * (2 ^ q) ^ 3 * (Round.tW q + 2) ^ 3 * (q + 2) ^ 3 ≤ S ^ 10 :=
      sp_mul (sp_mul (sp_mul (sp_le_pow1 (by omega)) (Nat.pow_le_pow_left hN 3))
        (Nat.pow_le_pow_left htW 3)) (Nat.pow_le_pow_left hqS 3)
    have t2 : 6500 * (Round.tW q + 2) ^ 4 * (q + 2) ^ 2 ≤ S ^ 7 :=
      sp_mul (sp_mul (sp_le_pow1 (by omega)) (Nat.pow_le_pow_left htW 4)) (Nat.pow_le_pow_left hqS 2)
    exact sp_add h2 t1 (sp_pow_le h1 t2 (by decide))
  have hnn : 2 ^ q * 2 ^ q ≤ S ^ 2 := by rw [sq]; exact Nat.mul_le_mul hN hN
  have hnns : (2 ^ q * 2 ^ q).size ≤ S ^ 2 := le_trans (nat_size_le_self _) hnn
  have hBNode : buBNode q ≤ S ^ 23 := by
    unfold buBNode; dsimp only
    have hnns2 : ((2 ^ q * 2 ^ q).size + 4) ^ 2 ≤ S ^ 5 := by
      have : 4 ≤ S ^ 2 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
      exact sp_pow_scale (m := 4) (by omega) (by
        calc _ ≤ (2 * S ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * S ^ 4 := by ring)
    have : S ^ 2 ≤ S ^ 22 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 4 ≤ S ^ 22 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 5 ≤ S ^ 22 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 6 ≤ S ^ 22 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 11 ≤ S ^ 22 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 12 ≤ S ^ 22 := Nat.pow_le_pow_right h1 (by decide)
    have : S ≤ S ^ 22 := Nat.le_self_pow (by decide) S
    generalize buCostPackUnif q = aP at hPackU ⊢
    generalize buCostNode4Unif q = aN at hNode4U ⊢
    generalize costEvalPolyWalshFlat q (Round.tW q) = aPW at hPWq ⊢
    generalize (700 * (2 ^ q + 1) ^ 2 * (q + 1) ^ 3) = aBs at hBs ⊢
    generalize ((95 + 5 * q) * (2 ^ q + 1) ^ 2) = aBd at hBd ⊢
    generalize (5 * (2 ^ q + 1) ^ 2 * (botExpMax q + 12)) = aBm at hBm ⊢
    generalize (2 ^ q * 2 ^ q) = aNN at hnn hnns2 ⊢
    generalize ((aNN.size + 4) ^ 2) = aNS at hnns2 ⊢
    generalize ((q + 1) ^ 3) = aQ3 at hq3 ⊢
    refine sp_pow_scale (m := 4000) (by omega) ?_; omega
  have hBHeight : buBHeight q ≤ S ^ 27 := by
    unfold buBHeight; dsimp only
    have hLoop : (2 ^ q * 2 ^ q) * (5 * (2 ^ q * 2 ^ q).size + 17 + (1 + buBNode q + (2 * (2 ^ q * 2 ^ q).size + 10))) ≤ S ^ 26 := by
      have h7 : 7 * (2 ^ q * 2 ^ q).size + 28 ≤ S ^ 23 := by
        have : 28 ≤ S ^ 2 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
        refine sp_pow_scale_le h1 (k := 2) (by decide) (m := 8) (by omega) ?_; omega
      exact sp_pow_scale (m := 2) (by omega) (by
        calc _ ≤ S ^ 2 * (2 * S ^ 23) := Nat.mul_le_mul hnn (by omega)
          _ = 2 * S ^ 25 := by ring)
    have hSeeds : (q + 2) * (700 * (2 ^ q + 1) ^ 2 * (q + 1) ^ 3 + 2) ≤ S ^ 6 := by
      have : 2 ≤ S ^ 4 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
      exact sp_pow_scale (m := 2) (by omega) (by
        calc _ ≤ S * (2 * S ^ 4) := Nat.mul_le_mul hqS (by omega)
          _ = 2 * S ^ 5 := by ring)
    have hBexp : 30 * (botExpMax q + 20) ^ 2 ≤ S ^ 7 := by
      have : 20 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
      exact sp_pow_scale (m := 120) (by omega) (by
        calc _ ≤ 30 * (2 * S ^ 3) ^ 2 := Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left (by omega) 2)
          _ = 120 * S ^ 6 := by ring)
    have hBsc : 950 * (q + 2) ^ 2 + 2 * q + 10 ≤ S ^ 3 := by
      have : (q + 2) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left hqS 2
      have : 2 * q + 10 ≤ S ^ 2 := sp_lin_le_sq (m := 2) (by omega) (by omega)
      refine sp_pow_scale (m := 951) (by omega) ?_; omega
    have hq4 : 4 * (q + 1) * (q + 4) + 20 ≤ S ^ 3 := by
      have : 4 * (q + 1) * (q + 4) ≤ 8 * S ^ 2 := by
        calc _ ≤ 4 * S * (2 * S) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
          _ = 8 * S ^ 2 := by ring
      have : 20 ≤ S ^ 2 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
      refine sp_pow_scale (m := 9) (by omega) ?_; omega
    have hNs : 4 * ((2 ^ q).size + 4) ^ 2 + 20 ≤ S ^ 3 := by
      have : (2 ^ q).size + 4 ≤ 2 * S := by have := nat_size_le_self (2 ^ q); omega
      have : 4 * ((2 ^ q).size + 4) ^ 2 ≤ 16 * S ^ 2 := by
        calc _ ≤ 4 * (2 * S) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left this 2)
          _ = 16 * S ^ 2 := by ring
      have : 20 ≤ S ^ 2 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
      refine sp_pow_scale (m := 17) (by omega) ?_; omega
    have hS2 : S ^ 2 ≤ S ^ 26 := Nat.pow_le_pow_right h1 (by decide)
    have hS3 : S ^ 3 ≤ S ^ 26 := Nat.pow_le_pow_right h1 (by decide)
    have hS4 : S ^ 4 ≤ S ^ 26 := Nat.pow_le_pow_right h1 (by decide)
    have hS6 : S ^ 6 ≤ S ^ 26 := Nat.pow_le_pow_right h1 (by decide)
    have hS7 : S ^ 7 ≤ S ^ 26 := Nat.pow_le_pow_right h1 (by decide)
    have hS1 : S ≤ S ^ 26 := Nat.le_self_pow (by decide) S
    refine sp_pow_scale (m := 40) (by omega) ?_
    linarith only [hLoop, hSeeds, hBexp, hBsc, hq4, hNs, hBs, hBd, hBm, hnns, hS, hqS, hS2, hS3, hS4, hS6, hS7, hS1]
  unfold costEvalBottomUp; dsimp only
  have hkk1 : Depth.kk q + 1 ≤ S := le_trans (kk_succ_le q) (by omega)
  have hkk1s : (Depth.kk q + 1).size ≤ S := le_trans (nat_size_le_self _) hkk1
  have hLoopH : (Depth.kk q + 1) * (5 * (Depth.kk q + 1).size + 17 + (1 + buBHeight q + (2 * (Depth.kk q + 1).size + 10))) ≤ S ^ 29 := by
    have : 7 * (Depth.kk q + 1).size + 28 ≤ S ^ 27 :=
      sp_pow_le h1 (sp_lin_le_sq (m := 8) (by omega) (by omega)) (by decide)
    exact sp_pow_scale (m := 2) (by omega) (by
      calc _ ≤ S * (2 * S ^ 27) := Nat.mul_le_mul hkk1 (by omega)
        _ = 2 * S ^ 28 := by ring)
  have h620 : 620 * (q + 2) ^ 2 ≤ S ^ 3 :=
    sp_pow_scale (m := 620) (by omega) (Nat.mul_le_mul_left 620 (Nat.pow_le_pow_left hqS 2))
  have hS3 : S ^ 3 ≤ S ^ 29 := Nat.pow_le_pow_right h1 (by decide)
  have hS4 : S ^ 4 ≤ S ^ 29 := Nat.pow_le_pow_right h1 (by decide)
  have hS6 : S ^ 6 ≤ S ^ 29 := Nat.pow_le_pow_right h1 (by decide)
  have hS1 : S ≤ S ^ 29 := Nat.le_self_pow (by decide) S
  refine sp_pow_scale_le h1 (k := 29) (by decide) (m := 40) (by omega) ?_
  linarith only [hLoopH, h620, hBd, hBm, hkk1s, hqS, hS, hS3, hS4, hS6, hS1]

/-- Explicit polynomial degree exponent for `progCompileSingle`. -/
def kCompileSingle : ℕ := 48

/-- Total expected bit-cost upper bound for `progCompileSingle`. -/
noncomputable def costCompileSingle (q bA : ℕ) : ℕ :=
  let N := 2 ^ q
  let bInp := q + 6 + 4 * (N + 1) ^ 2 * (bA + 10)
  let B_d := (95 + 5 * q) * (N + 1) ^ 2
  let B_m := 5 * (N + 1) ^ 2 * (botExpMax q + 12)
  1 + (2 * bInp + 12) +
    (1 + (2 * bInp + 12) +
      (1 + costCompileSingleBody q bA + (4 * B_d + 4 * B_m + 10)))

private lemma costCompileSingle_le_aux {q bA S : ℕ} (hq : 4095 ≤ q) (hSeq : S = 2 ^ q + bA + 2) :
    costCompileSingle q bA ≤ S ^ 48 := by
  obtain ⟨hS, hqS, _, _, _, _, _, hbm, hN, hbA⟩ := sp_q_poly_le hq hSeq
  have h1 : 1 ≤ S := by omega
  have hSch : costSchedule q ≤ S ^ 5 := by
    unfold costSchedule
    exact sp_mul (sp_le_pow1 (by omega)) (Nat.pow_le_pow_left hqS 4)
  have hIT : costBuildIrredTable q ≤ S ^ 9 := by
    unfold costBuildIrredTable costFindIrredMask
    have h32 : 2 ^ (3 * q / 2) ≤ S ^ 2 := by
      have h1' : 2 ^ (3 * q / 2) ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 2 ^ (2 * q) = (2 ^ q) ^ 2 := by rw [← pow_mul, mul_comm]
      exact le_trans h1' (by rw [h2']; exact Nat.pow_le_pow_left hN 2)
    have hFIM : 66000 * 2 ^ (3 * q / 2) * (q + 2) ^ 4 ≤ S ^ 7 :=
      sp_mul (sp_mul (sp_le_pow1 (by omega)) h32) (Nat.pow_le_pow_left hqS 4)
    have h50 : 50 * (q + 2) ^ 2 ≤ S ^ 7 :=
      sp_pow_le h1 (sp_mul (sp_le_pow1 (by omega)) (Nat.pow_le_pow_left hqS 2)) (by decide)
    have hM : (q + 2) * (66000 * 2 ^ (3 * q / 2) * (q + 2) ^ 4 + 50 * (q + 2) ^ 2) ≤ 2 * S ^ 8 := by
      calc _ ≤ S * (2 * S ^ 7) := Nat.mul_le_mul hqS (by omega)
        _ = 2 * S ^ 8 := by ring
    have : 200 ≤ S ^ 8 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    exact sp_pow_scale (m := 3) (by omega) (by omega)
  have hBT : costBuildTree q bA ≤ S ^ 42 := sp_poly_buildTree hq hSeq
  have hRL : costRoundAllLeaves q bA ≤ S ^ 20 := sp_poly_roundAllLeaves hq hSeq
  have hBU : costEvalBottomUp q ≤ S ^ 34 := sp_poly_evalBottomUp hq hSeq
  have hRT : costRootTest (2 ^ q) (max bA (botExpMax q + 2)) ≤ S ^ 27 := by
    unfold costRootTest costMatBinOpD
    have hmax : max bA (botExpMax q + 2) ≤ 2 * S ^ 3 := by
      have : bA ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 hbA) (by decide)
      have : 2 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
      omega
    have h2max : 2 * max bA (botExpMax q + 2) ≤ S ^ 4 := sp_pow_scale (m := 4) (by omega) (by omega)
    have hOp : costOpNormSqTest (2 ^ q) (2 * max bA (botExpMax q + 2)) 1 25 ≤ S ^ 26 :=
      sp_poly_psd hS hN h2max (by omega) (by omega)
    have hBin : 600 * (2 ^ q + 1) ^ 4 * (max bA (botExpMax q + 2) + 4) ≤ S ^ 26 := by
      have h4 : (2 ^ q + 1) ^ 4 ≤ 16 * S ^ 4 := by
        calc _ ≤ (2 * S) ^ 4 := Nat.pow_le_pow_left (by omega) 4
          _ = 16 * S ^ 4 := by ring
      have : 4 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
      exact sp_pow_le h1 (sp_pow_scale (m := 28800) (by omega) (by
        calc _ ≤ 600 * (16 * S ^ 4) * (3 * S ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 600 h4) (by omega)
          _ = 28800 * S ^ 7 := by ring)) (by decide)
    have : 40 ≤ S ^ 26 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    exact sp_pow_scale (m := 3) (by omega) (by omega)
  have hAtt : costRoundAndEvalAttempt q bA ≤ S ^ 35 := by
    unfold costRoundAndEvalAttempt
    have h950 : 950 * (q + 2) ^ 2 ≤ S ^ 34 :=
      sp_pow_le h1 (sp_pow_scale (m := 950) (by omega) (Nat.mul_le_mul_left 950 (Nat.pow_le_pow_left hqS 2))) (by decide)
    have : S ^ 20 ≤ S ^ 34 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 27 ≤ S ^ 34 := Nat.pow_le_pow_right h1 (by decide)
    have : 10 ≤ S ^ 34 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    exact sp_pow_scale (m := 10) (by omega) (by omega)
  have hBody : costCompileSingleBody q bA ≤ S ^ 44 := by
    unfold costCompileSingleBody retryGuardCost
    have h640 : 640 * (q + 2) ^ 2 ≤ S ^ 42 :=
      sp_pow_le h1 (sp_pow_scale (m := 640) (by omega) (Nat.mul_le_mul_left 640 (Nat.pow_le_pow_left hqS 2))) (by decide)
    have : S ^ 5 ≤ S ^ 42 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 9 ≤ S ^ 42 := Nat.pow_le_pow_right h1 (by decide)
    have : S ^ 35 ≤ S ^ 42 := Nat.pow_le_pow_right h1 (by decide)
    have : 100 ≤ S ^ 42 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    refine sp_pow_scale_le h1 (k := 42) (by decide) (m := 15) (by omega) ?_; omega
  unfold costCompileSingle; dsimp only
  have hN1_2 : (2 ^ q + 1) ^ 2 ≤ 4 * S ^ 2 := by
    calc _ ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * S ^ 2 := by ring
  have hInp : q + 6 + 4 * (2 ^ q + 1) ^ 2 * (bA + 10) ≤ S ^ 5 := by
    have t1 : 4 * (2 ^ q + 1) ^ 2 * (bA + 10) ≤ 32 * S ^ 3 := by
      calc _ ≤ 4 * (4 * S ^ 2) * (2 * S) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hN1_2) (by omega)
        _ = 32 * S ^ 3 := by ring
    have : q + 6 ≤ S ^ 3 := sp_pow_le h1 (sp_lin_le_sq (m := 2) (by omega) (by omega)) (by decide)
    refine sp_pow_scale_le h1 (k := 3) (by decide) (m := 33) (by omega) ?_; omega
  have hBd : (95 + 5 * q) * (2 ^ q + 1) ^ 2 ≤ S ^ 5 :=
    sp_pow_le h1 (sp_pow_scale (m := 40) (by omega) (by
      calc _ ≤ (10 * S) * (4 * S ^ 2) := Nat.mul_le_mul (by omega) hN1_2
        _ = 40 * S ^ 3 := by ring)) (by decide)
  have hBm : 5 * (2 ^ q + 1) ^ 2 * (botExpMax q + 12) ≤ S ^ 6 := by
    have : 12 ≤ S ^ 3 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
    exact sp_pow_scale (m := 40) (by omega) (by
      calc _ ≤ 5 * (4 * S ^ 2) * (2 * S ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 5 hN1_2) (by omega)
        _ = 40 * S ^ 5 := by ring)
  have : S ^ 5 ≤ S ^ 44 := Nat.pow_le_pow_right h1 (by decide)
  have : S ^ 6 ≤ S ^ 44 := Nat.pow_le_pow_right h1 (by decide)
  have : 100 ≤ S ^ 44 := sp_pow_le h1 (sp_le_pow1 (by omega)) (by decide)
  refine sp_pow_scale_le h1 (k := 44) (by decide) (m := 25) (by omega) ?_; omega

theorem costCompileSingle_le_polyBd {q bA : ℕ} (hq : 4095 ≤ q) :
    costCompileSingle q bA ≤ polyBd kCompileSingle (2 ^ q + bA) :=
  costCompileSingle_le_aux hq rfl

end PolyDomination

/-! ### Top-level single-program Las Vegas compiler and endpoint theorems -/

/-- ONE finite randomized `BitWhile` program implementing the unconditional Proposition 3.1
single-program Las Vegas compiler: reads `progInputVal q A` from register `0` and writes
`progOutputVal x B` to register `1`. -/
def progCompileSingle : RandomProg :=
  .seq (.assign 2 (.get (.var 0) (.const 0)))
    (.seq (.assign 3 (.get (.var 0) (.const 1)))
      (.seq (progCompileSingleBody 2 3 4 5 6)
        (.assign 1 (.push (.push .emptyArr (.var 4)) (.var 5)))))

/-- For `q ≥ 4095` and dyadic `‖A‖ ≤ 2⁻¹⁰`, a single Las Vegas compiler with the uniform
output bit-length bound `B.maxBitLen ≤ 227329 * (2 ^ q + 1) ^ 2`, directly matching the
`CompiledSingleProg` interface (`C_b = 227329`, `k_sp = kCompileSingle = 48`). -/
theorem progCompileSingle_uniform_spec :
    ∀ (q : ℕ) (hq : 4095 ≤ q) (A : DyadicMat (2 ^ q)),
      ‖A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 →
      let inp := progInputVal q A
      BitWhile.termProb progCompileSingle inp = 1 ∧
      BitWhile.expectedCost progCompileSingle inp ≤
        (polyBd kCompileSingle (2 ^ q + A.maxBitLen) : ENNReal) ∧
      ∀ y : Val, 0 < BitWhile.haltProb progCompileSingle inp y →
        ∃ (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) (B : DyadicMat (2 ^ q)),
          y = progOutputVal x B ∧
          B.toOpFin q = Precision.progBlock (finUnitC x) ∧
          ‖B.toMat - A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 ∧
          B.maxBitLen ≤ 227329 * (2 ^ q + 1) ^ 2 := by
  intro q hq A hA inp
  let N := 2 ^ q
  let bA := A.maxBitLen
  let bInp := q + 6 + 4 * (N + 1) ^ 2 * (bA + 10)
  let B_d := (95 + 5 * q) * (N + 1) ^ 2
  let B_m := 5 * (N + 1) ^ 2 * (botExpMax q + 12)
  have hInp_bl : inp.bitLen ≤ bInp := by
    have hq_bl : (valOfNat q).bitLen ≤ q + 2 := by
      simp only [bitLen_valOfNat]; have := nat_size_le_self q; omega
    have hA_bl : (valOfDyadicMat A).bitLen ≤ 4 * (N + 1) ^ 2 * (bA + 10) :=
      bitLen_valOfDyadicMat_le_poly A le_rfl
    dsimp only [inp, progInputVal, valOfPair, bInp]
    simp only [Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hLV : LVSpec progCompileSingle (fun e => e 0 = inp)
      (fun _ e' => ∃ (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) (B : DyadicMat (2 ^ q)),
        e' 1 = progOutputVal x B ∧
        B.toOpFin q = Precision.progBlock (finUnitC x) ∧
        ‖B.toMat - A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 ∧
        B.maxBitLen ≤ botExp q (Depth.kk q + 1) + 2)
      (fun _ => (costCompileSingle q bA : ENNReal)) := by
    unfold progCompileSingle
    have hCast : ((1 : ENNReal) + ((2 * bInp + 12 : ℕ) : ENNReal) +
        ((1 : ENNReal) + ((2 * bInp + 12 : ℕ) : ENNReal) +
          ((1 : ENNReal) + (costCompileSingleBody q bA : ENNReal) +
            ((4 * B_d + 4 * B_m + 10 : ℕ) : ENNReal)))) =
        (costCompileSingle q bA : ENNReal) := by
      unfold costCompileSingle; dsimp only [N, bInp, B_d, B_m]; push_cast; ring
    rw [← hCast]
    refine lvSpec_step_assign (B₁ := 2 * bInp + 12) (Mid := fun e => e 0 = inp ∧ e 2 = valOfNat q) ?_ ?_
    · intro e h0
      obtain ⟨hv, hc⟩ := evalExpr_get_arr e (.var 0) (.const 0) [valOfNat q, valOfDyadicMat A] 0
        (by simp only [evalExpr, h0]; rfl) rfl
      refine ⟨⟨by rw [envSet_ne _ (by omega), h0], by rw [envSet_self, hv]; rfl⟩, ?_⟩
      rw [hc]
      have he1 : (evalExpr e (.var 0)).2 = inp.bitLen := by simp only [evalExpr, h0]
      have he0 : (evalExpr e (.const 0)).2 = 2 := by simp only [evalExpr, Val.bitLen_int]; decide
      have hb0 : (valOfNat 0).bitLen = 2 := by simp only [valOfNat, Val.bitLen_int]; decide
      have hbl_eq : (Val.arr [valOfNat q, valOfDyadicMat A]).bitLen = inp.bitLen := rfl
      rw [he1, he0, hb0, hbl_eq]; omega
    · refine lvSpec_step_assign (B₁ := 2 * bInp + 12)
        (Mid := fun e => e 2 = valOfNat q ∧ e 3 = valOfDyadicMat A) ?_ ?_
      · intro e ⟨h0, h2⟩
        obtain ⟨hv, hc⟩ := evalExpr_get_arr e (.var 0) (.const 1) [valOfNat q, valOfDyadicMat A] 1
          (by simp only [evalExpr, h0]; rfl) rfl
        refine ⟨⟨by rw [envSet_ne _ (by omega), h2], by rw [envSet_self, hv]; rfl⟩, ?_⟩
        rw [hc]
        have he1 : (evalExpr e (.var 0)).2 = inp.bitLen := by simp only [evalExpr, h0]
        have he1c : (evalExpr e (.const 1)).2 = 3 := by simp only [evalExpr, Val.bitLen_int]; decide
        have hb1 : (valOfNat 1).bitLen = 3 := by simp only [valOfNat, Val.bitLen_int]; decide
        have hbl_eq : (Val.arr [valOfNat q, valOfDyadicMat A]).bitLen = inp.bitLen := rfl
        rw [he1, he1c, hb1, hbl_eq]; omega
      · have hBody := progCompileSingleBody_spec hq 2 3 4 5 6 A hA
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (by omega) (by omega) (by omega)
        refine lvSpec_step hBody
          (Mid := fun e => ∃ (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) (B : DyadicMat (2 ^ q)),
            e 4 = valOfFDesc (Depth.kk q + 1) x ∧ e 5 = valOfDyadicMat B ∧
            B.toOpFin q = Precision.progBlock (finUnitC x) ∧
            ‖B.toMat - A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 ∧
            B.maxBitLen ≤ botExp q (Depth.kk q + 1) + 2)
          (fun _ _ _ hp _ => hp) ?_
        refine lvSpec_weaken (lvSpec_of_det (detSpec_last_assign (B := 4 * B_d + 4 * B_m + 10) ?_))
          (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
        intro e ⟨x, B, h4, h5, hOp, hErr, hMb⟩
        let v4 := valOfFDesc (Depth.kk q + 1) x
        let v5 := valOfDyadicMat B
        obtain ⟨hv1, hc1⟩ := evalExpr_push_arr e .emptyArr (.var 4) [] rfl
        obtain ⟨hv2, hc2⟩ := evalExpr_push_arr e (.push .emptyArr (.var 4)) (.var 5) [v4] (by rw [hv1]; simp [evalExpr, h4, v4])
        have hv2' : (evalExpr e (.push (.push .emptyArr (.var 4)) (.var 5))).1 = progOutputVal x B := by
          rw [hv2]; simp [evalExpr, h5, v4, v5, progOutputVal, valOfPair]
        have hbl4 : v4.bitLen ≤ B_d := by
          have hf := bitLen_valOfFDesc_le hq (Depth.kk q + 1) le_rfl x
          rw [bB_root q] at hf
          have hkk := kk_succ_le q
          have h85 : 85 + 5 * (Depth.kk q + 1) ≤ 95 + 5 * q := by omega
          have hsq : (2 ^ q) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by dsimp only [N]; omega) 2
          exact le_trans hf (Nat.mul_le_mul h85 hsq)
        have hbl5 : v5.bitLen ≤ B_m := by
          have hemax : botExp q (Depth.kk q + 1) ≤ botExpMax q := botExp_le_botExpMax hq le_rfl
          have h1 := bitLen_valOfDyadicMat_le_poly B (b := botExpMax q + 2) (le_trans hMb (by omega))
          dsimp only [B_m, N, v5] at h1 ⊢; nlinarith only [h1]
        refine ⟨⟨x, B, by rw [envSet_self, hv2'], hOp, hErr, hMb⟩, ?_⟩
        rw [hc2, hc1]
        have he4 : (evalExpr e (.var 4)).2 = v4.bitLen := by simp only [evalExpr, h4, v4]
        have he5 : (evalExpr e (.var 5)).2 = v5.bitLen := by simp only [evalExpr, h5, v5]
        have he0 : (evalExpr e .emptyArr).2 = 1 := rfl
        have hb0 : (Val.arr []).bitLen = 1 := rfl
        have hb1 : (Val.arr [v4]).bitLen = 2 + v4.bitLen := by simp [Val.bitLen_arr]; omega
        have hv4_eq : (evalExpr e (.var 4)).1 = v4 := by simp only [evalExpr, h4, v4]
        have hv5_eq : (evalExpr e (.var 5)).1 = v5 := by simp only [evalExpr, h5, v5]
        rw [he4, he5, he0, hb0, hb1, hv4_eq, hv5_eq]; omega
  obtain ⟨ht, hc, hpos⟩ := lvSpec_to_endpoint hLV (inp := inp) (by simp [initEnv])
    (Nat.cast_le.mpr (costCompileSingle_le_polyBd hq))
  refine ⟨ht, hc, fun y hy => ?_⟩
  obtain ⟨env', ⟨x, B, hout, hOp, hErr, hMb⟩, _, hy'⟩ := hpos y hy
  have hMb_unif : B.maxBitLen ≤ 227329 * (2 ^ q + 1) ^ 2 := by
    have h1 := botExp_le_bBot hq (Depth.kk q + 1) le_rfl
    have h2 := root_bBot_le_sq hq
    omega
  exact ⟨x, B, by rw [← hy', hout], hOp, hErr, hMb_unif⟩

/-- **Unconditional Proposition 3.1 single-program Las Vegas compilation theorem**:
proves `Prop21CompileStatement` via the single finite Las Vegas program `progCompileSingle`
under the hypotheses of `Graded.CompileV3.Prop21CompileStatement`. -/
theorem prop21CompileStatement : Prop21CompileStatement := by
  refine ⟨progCompileSingle, kCompileSingle, fun q hq A hA => ?_⟩
  obtain ⟨ht, hc, hpos⟩ := progCompileSingle_uniform_spec q hq A hA
  refine ⟨ht, hc, fun y hy => ?_⟩
  obtain ⟨x, B, hy', hOp, hErr, _⟩ := hpos y hy
  exact ⟨x, B, hy', hOp, hErr⟩

end RootRetryAndMain

end Graded.CompileV3

