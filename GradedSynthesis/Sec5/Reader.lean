import GradedSynthesis.Sec5.Cost
import GradedSynthesis.Exec.LazyR

/-!
# The sampler as a random reader of the basis words

The fixed-error analysis takes the basis words as a fixed function of the candidate (`Data.V`,
`Data.W`). Here the words are left open: `WData` is the node data with, at every height, a type
`Wd k` of words and the matrices `vw k p` of the words `p`; a choice of words is a table on the keys
`WKey = Σ k, Mat (k + 1)` (a height and a candidate), and `toData θ` is the node data of the
fixed-error analysis for the table `θ`.

**`lawR k A`** is the sampler as a random reader (`Exec/LazyR.lean`): at a node of
height `k + 1` it draws the index of the kept trial (`geoLaw`), runs the pilots and the kept trial
in order, each trial asking **once** for the words at its candidate `A + S` and then running the
children (`kidsR`, in a fixed order of the cells); at a leaf it draws the rounding directions.
The reader returns the sample and the actual block, which it computes from the words it has read
and the blocks returned by the children (each block is computed once).

* **`evalE_lawR`**: for every table `θ`, the reader has the law of the sampler for the words of
  `θ`:
  `evalE (lawR k A) θ G = 𝔼_{ω ∼ law (toData θ) k A} G (ω, blk ω) (nTr k ω)`, where
  `nTr k ω` is the number of trials of `ω` — so the reader asks exactly once per trial, and the
  expected number of queries is the expected number of trials of the sampler
  (`nTr_eq_cost`: `nTr = cost` with one unit per trial).
* `eall_lawR`: on every eager outcome of positive weight the returned block is the actual block.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix

namespace Graded.Sec5

open Exec Exec.RT

variable {sh : Shape}

/-- **The node data with the words left open.** -/
structure WData (sh : Shape) where
  Wd : ℕ → Type
  ς : ℕ → ℝ
  δ : ℕ → ℝ
  g : ℝ
  F : (k : ℕ) → Mat sh (k + 1) → Mat sh (k + 1)
  vw : (k : ℕ) → Wd k → Mat sh (k + 1) × Mat sh (k + 1)
  clp : (k : ℕ) → Mat sh (k + 1) → Mat sh (k + 1)

/-- The keys of the words: a height and a candidate. -/
abbrev WKey (sh : Shape) : Type := Σ k : ℕ, Mat sh (k + 1)

namespace WData

variable (Q : WData sh)

/-- The readers of the words of `Q`. -/
abbrev R (α : Type) : Type 1 := RT (WKey sh) (fun v => Q.Wd v.1) α

/-- **The node data of a table of words.** -/
def toData (θ : ∀ v : WKey sh, Q.Wd v.1) : Data sh where
  ς := Q.ς
  δ := Q.δ
  g := Q.g
  F := Q.F
  V k A := (Q.vw k (θ ⟨k, A⟩)).1
  W k A := (Q.vw k (θ ⟨k, A⟩)).2
  clp := Q.clp

/-! ### The arithmetic of a trial, with the words in hand -/

/-- The child targets at the candidate `A'` with the words `p`. -/
noncomputable def ctgt (k : ℕ) (A' : Mat sh (k + 1)) (p : Q.Wd k) (c : Cell sh k) : Mat sh k :=
  (((Q.ς (k + 1))⁻¹ : ℝ) : ℂ) • blkOf ((Q.vw k p).1 * A' * ((Q.vw k p).2)ᴴ) c

/-- The assembled sweep input `ς [C_c]`. -/
noncomputable def bhatQ (k : ℕ) (C : Cell sh k → Mat sh k) : Mat sh (k + 1) :=
  ((Q.ς (k + 1) : ℝ) : ℂ) • asm C

/-- The clipped local remainder of a trial with the words `p` and the children blocks `C`. -/
noncomputable def remQ (k : ℕ) (p : Q.Wd k) (C : Cell sh k → Mat sh k) : Mat sh (k + 1) :=
  Q.clp k (((Q.vw k p).1)ᴴ * (Q.F k (Q.bhatQ k C) - Q.bhatQ k C) * (Q.vw k p).2)

/-- The actual block of a node with the words `p` of its kept trial and the children blocks. -/
noncomputable def nodeQ (k : ℕ) (p : Q.Wd k) (C : Cell sh k → Mat sh k) : Mat sh (k + 1) :=
  ((Q.vw k p).1)ᴴ * Q.F k (Q.bhatQ k C) * (Q.vw k p).2

/-! ### The reader -/

/-- **The children of a trial**: one reader per cell, in the order of `Fintype.equivFin`. -/
noncomputable def kidsR (k : ℕ) (rec : Mat sh k → Q.R (Samp sh k × Mat sh k))
    (T : Cell sh k → Mat sh k) : Q.R (Cell sh k → Samp sh k × Mat sh k) :=
  (piFin (Fintype.card (Cell sh k))
      fun i => rec (T ((Fintype.equivFin (Cell sh k)).symm i))).bind
    fun r => ret fun c => r (Fintype.equivFin (Cell sh k) c)

/-- **One trial** at the correction `S` of a node at height `k + 1` with target `A`: one query
for the words at the candidate `A + S`, then the children at the child targets. -/
noncomputable def trialR (k : ℕ) (rec : Mat sh k → Q.R (Samp sh k × Mat sh k))
    (A S : Mat sh (k + 1)) : Q.R (Q.Wd k × (Cell sh k → Samp sh k × Mat sh k)) :=
  ask ⟨k, A + S⟩ fun p =>
    (Q.kidsR k rec (Q.ctgt k (A + S) p)).bind fun τB => ret (p, τB)

/-- **The pilots**: `t` trials, each at the correction left by the previous one; the reader
returns the history and the current correction. -/
noncomputable def chainR (k : ℕ) (rec : Mat sh k → Q.R (Samp sh k × Mat sh k))
    (A : Mat sh (k + 1)) : (t : ℕ) → Q.R (Chain (Cell sh k → Samp sh k) t × Mat sh (k + 1))
  | 0 => ret ((), 0)
  | t + 1 => (chainR k rec A t).bind fun πS => (Q.trialR k rec A πS.2).bind fun pτ =>
      ret ((πS.1, fun c => (pτ.2 c).1),
        -(((gr (sh.H k) t : ℝ) : ℂ) • Q.remQ k pτ.1 (fun c => (pτ.2 c).2)))

/-- **The sampler as a random reader of the words**: it returns the sample and the
actual block. -/
noncomputable def lawR : (k : ℕ) → Mat sh k → Q.R (Samp sh k × Mat sh k)
  | 0, A => rand (leafLaw Q.g A) fun ω => ret (ω, rnd Q.g A ω)
  | k + 1, A => rand (geoLaw (sh.H k)) fun K =>
      (Q.chainR k (lawR k) A K).bind fun πS =>
        (Q.trialR k (lawR k) A πS.2).bind fun pτ =>
          ret ((⟨K, πS.1⟩, fun c => (pτ.2 c).1), Q.nodeQ k pτ.1 (fun c => (pτ.2 c).2))

end WData

/-! ### The number of trials -/

/-- The total of a count over the pilots of a history. -/
def chainN {Tr : Type} (c : Tr → ℕ) : (t : ℕ) → Chain Tr t → ℕ
  | 0, _ => 0
  | t + 1, π => chainN c t π.1 + c π.2

/-- **The number of trials of a sample**: at a node, one per trial (the pilots and the kept
trial) plus the trials of the children of all its trials. -/
def nTr : (k : ℕ) → Samp sh k → ℕ
  | 0, _ => 0
  | k + 1, ω => chainN (fun τ : Cell sh k → Samp sh k => ∑ c, nTr k (τ c) + 1) ω.1.1 ω.1.2 +
      (∑ c, nTr k (ω.2 c) + 1)

/-- One unit of work per trial of a node, none at the leaves. -/
noncomputable def cwTr : ℕ → ℝ := fun h => if h = 0 then 0 else 1

lemma chainCost_chainN {Tr : Type} (c : Tr → ℕ) (c' : Tr → ℝ) (h : ∀ x, (c x : ℝ) = c' x + 1) :
    ∀ (t : ℕ) (π : Chain Tr t), (chainN c t π : ℝ) = chainCost c' t π + t
  | 0, _ => by simp [chainN, chainCost]
  | t + 1, π => by
    have ih := chainCost_chainN c c' h t π.1
    simp only [chainN, chainCost, Nat.cast_add, Nat.cast_succ, ih, h π.2]
    ring

/-- **The number of trials is the work with one unit per trial.** -/
theorem nTr_eq_cost : ∀ (k : ℕ) (ω : Samp sh k), (nTr k ω : ℝ) = cost cwTr k ω
  | 0, _ => by simp [nTr, cost, cwTr]
  | k + 1, ω => by
    have hc : ∀ τ : Cell sh k → Samp sh k, ((∑ c, nTr k (τ c) + 1 : ℕ) : ℝ) =
        (∑ c, cost cwTr k (τ c)) + 1 := fun τ => by
      push_cast
      rw [Finset.sum_congr rfl fun c _ => nTr_eq_cost k (τ c)]
    have h1 := chainCost_chainN _ _ hc ω.1.1 ω.1.2
    have h2 := hc ω.2
    show ((chainN _ ω.1.1 ω.1.2 + (∑ c, nTr k (ω.2 c) + 1) : ℕ) : ℝ) =
      nodeCost (sh.H k) (cwTr (k + 1)) (fun τ : Cell sh k → Samp sh k => ∑ c, cost cwTr k (τ c)) ω
    rw [Nat.cast_add, h1, h2]
    simp only [nodeCost, cwTr, Nat.add_one_ne_zero, if_false, one_mul]
    ring

namespace WData

variable (Q : WData sh) (θ : ∀ v : WKey sh, Q.Wd v.1)

/-! ### The law of the reader -/

/-- The children of a trial have the product law of their targets. -/
theorem evalE_kidsR (k : ℕ) (rec : Mat sh k → Q.R (Samp sh k × Mat sh k))
    (hrec : ∀ (A' : Mat sh k) (H : Samp sh k × Mat sh k → ℕ → ℝ), evalE (rec A') θ H =
      (law (Q.toData θ) k A').E (fun ω => H (ω, blk (Q.toData θ) k A' ω) (nTr k ω)))
    (T : Cell sh k → Mat sh k) (G : (Cell sh k → Samp sh k × Mat sh k) → ℕ → ℝ) :
    evalE (Q.kidsR k rec T) θ G = (FinLaw.pi fun c => law (Q.toData θ) k (T c)).E
      (fun τ => G (fun c => (τ c, blk (Q.toData θ) k (T c) (τ c))) (∑ c, nTr k (τ c))) := by
  classical
  unfold kidsR
  rw [evalE_bind]
  simp only [evalE_ret, Nat.add_zero]
  rw [evalE_piFin θ _ _
    (fun i => law (Q.toData θ) k (T ((Fintype.equivFin (Cell sh k)).symm i)))
    (fun i ω => (ω, blk (Q.toData θ) k (T ((Fintype.equivFin (Cell sh k)).symm i)) ω))
    (fun _ ω => nTr k ω) (fun i H => hrec _ H)]
  rw [FinLaw.E_pi_equiv (Fintype.equivFin (Cell sh k))]
  refine congrArg _ (funext fun r => ?_)
  congr 1
  · funext c; simp
  · exact (Fintype.sum_equiv (Fintype.equivFin (Cell sh k)) _ _ (fun c => rfl)).symm

/-- One trial: the words at the candidate, then the children's product law. -/
theorem evalE_trialR (k : ℕ) (rec : Mat sh k → Q.R (Samp sh k × Mat sh k))
    (hrec : ∀ (A' : Mat sh k) (H : Samp sh k × Mat sh k → ℕ → ℝ), evalE (rec A') θ H =
      (law (Q.toData θ) k A').E (fun ω => H (ω, blk (Q.toData θ) k A' ω) (nTr k ω)))
    (A S : Mat sh (k + 1)) (G : Q.Wd k × (Cell sh k → Samp sh k × Mat sh k) → ℕ → ℝ) :
    evalE (Q.trialR k rec A S) θ G =
      (kernW (Q.toData θ) k (law (Q.toData θ) k) A S).E (fun τ =>
        G (θ ⟨k, A + S⟩, fun c => (τ c, blk (Q.toData θ) k
          (tgtC (Q.toData θ) k (A + S) c) (τ c))) (∑ c, nTr k (τ c) + 1)) := by
  unfold trialR
  rw [evalE_ask, evalE_bind]
  simp only [evalE_ret, Nat.add_zero]
  exact Q.evalE_kidsR θ k rec hrec _ _

/-- The pilots have the law of the histories of `Prob/Sampler.lean`, with the corrections of the
sampler. -/
theorem evalE_chainR (k : ℕ) (rec : Mat sh k → Q.R (Samp sh k × Mat sh k))
    (hrec : ∀ (A' : Mat sh k) (H : Samp sh k × Mat sh k → ℕ → ℝ), evalE (rec A') θ H =
      (law (Q.toData θ) k A').E (fun ω => H (ω, blk (Q.toData θ) k A' ω) (nTr k ω)))
    (A : Mat sh (k + 1)) :
    ∀ (t : ℕ) (G : Chain (Cell sh k → Samp sh k) t × Mat sh (k + 1) → ℕ → ℝ),
      evalE (Q.chainR k rec A t) θ G =
        (chainLaw (kernW (Q.toData θ) k (law (Q.toData θ) k) A)
          (remW (Q.toData θ) k (blk (Q.toData θ) k) A) (sh.H k) t).E (fun π =>
          G (π, shiftSeq (remW (Q.toData θ) k (blk (Q.toData θ) k) A) (sh.H k) t π)
            (chainN (fun τ : Cell sh k → Samp sh k => ∑ c, nTr k (τ c) + 1) t π))
  | 0, G => by
    simp only [chainR, evalE_ret, chainLaw]
    rw [FinLaw.E_dirac_unit']
    rfl
  | t + 1, G => by
    simp only [chainR, evalE_bind, evalE_ret, Nat.add_zero]
    rw [evalE_chainR k rec hrec A t]
    simp only [chainLaw]
    rw [FinLaw.E_bind]
    refine congrArg _ (funext fun π => ?_)
    rw [Q.evalE_trialR θ k rec hrec]
    rfl

lemma E_geoLaw (H : ℕ) (F : Fin (H + 1) → ℝ) :
    (geoLaw H).E F = ∑ K : Fin (H + 1), gw H K * F K := rfl

/-- **The reader has the law of the sampler** for the words of the table `θ`; it returns the actual
block, and it asks exactly once per trial. -/
theorem evalE_lawR : ∀ (k : ℕ) (A : Mat sh k) (G : Samp sh k × Mat sh k → ℕ → ℝ),
    evalE (Q.lawR k A) θ G =
      (law (Q.toData θ) k A).E (fun ω => G (ω, blk (Q.toData θ) k A ω) (nTr k ω))
  | 0, A, G => rfl
  | k + 1, A, G => by
    have hrec := evalE_lawR k
    simp only [lawR, evalE_rand, evalE_bind, evalE_ret, Nat.add_zero]
    rw [law_succ, FinLaw.E_bind, wts, E_pilLaw, E_geoLaw]
    refine Finset.sum_congr rfl fun K _ => ?_
    congr 1
    rw [Q.evalE_chainR θ k _ hrec A K]
    refine congrArg _ (funext fun π => ?_)
    rw [Q.evalE_trialR θ k _ hrec]
    rfl

/-- **On every eager outcome of positive weight the reader returns the actual block.** -/
theorem eall_lawR (k : ℕ) (A : Mat sh k) :
    EAll (Q.lawR k A) θ (fun x => x.2 = blk (Q.toData θ) k A x.1) := by
  classical
  have h := eall_of_evalE (Q.lawR k A) θ
    (g := fun x => if x.2 = blk (Q.toData θ) k A x.1 then 0 else 1)
    (fun x => by split_ifs <;> norm_num) (by
      rw [Q.evalE_lawR θ k A]
      simp [FinLaw.E_const])
  exact EAll.mono (fun x hx => by
    by_contra hne
    simp only [if_neg hne] at hx
    exact one_ne_zero hx) h

end WData

end Graded.Sec5
