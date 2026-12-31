import GradedSynthesis.Tower.Tower
import GradedSynthesis.Prog.Concrete

/-!
# The tower implements the program unitary

For an admissible schedule `S` (`hS : S.OK`), root amplitude `c`, the public choices
`σC hS τ` of the circuit (`Prog/Concrete.lean`: the canonical identifications `σCf hS` of the word
qubits, and arbitrary clip thresholds `τ`, which enter only through the sampler's targets), and an
arbitrary **word choice** `θ : S.WC` (`Sec4/Node.lean`: a pair of words of the public length for
every height and candidate; for instance the canonical words `S.wc0`, or the words read from a
table of accepted pairs, `Sec4/Words.lean`):

* `wordsC hS θ k A`: the two basis words of the node at height `k + 1` for the candidate `A`, as
  gate lists on the data wires, of length at most `nbW n` (`length_wordsC`);
  `listOp_wordsC`: they implement the schedule's basis words for `θ` (`toIx_symm_word`).
* `progOf D A ω`: the program of the tower level `D` for the prescribed target `A` and the
  sample `ω` (child tables from the sampler's targets, microleaf strings `encL` at the large leaf,
  the basis words `wordsC`).
* **`tower_sem_progOf`**: the logical unitary of the tower's program is exactly the program
  unitary `progU` of the sampler's tree, provided the unary length of every leaf of the sample is at
  most `2^{mK}` (`MassOK (m := mK)`) and the microleaf program length is
  `K = 2·2^{2 bexp + 1} + 2^{mK}` (`KOf bexp mK`). The concrete tower uses `mK = k2 bexp + 10`, so
  that `K = O(b²)` (Eq. (136) of the paper; `Prog/Concrete.lean`, `massK_of_adm`).

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Tower

open Node Call Prog LeafCall Sec4 Sec4.Sched

variable {S : Sched} (hS : S.OK) (τ : ℕ → ℝ) (θ : S.WC)

/-! ### The basis words as gate lists -/

/-- **The basis words** of the node at height `k + 1` for the candidate `A`, as gate lists on the
data wires: the words `θ k A` on the word qubits, carried to the data wires by `φW`. -/
noncomputable def wordsC (k : ℕ) (A : Sec5.Mat S.shape (k + 1)) :
    List (Gate (DW S.bexp S.hc (jcS S) (k + 1))) × List (Gate (DW S.bexp S.hc (jcS S) (k + 1))) := by
  classical
  exact if h : Fintype.card (Bits (Fin (S.qk k + 2))) =
      Fintype.card (Fin (S.shape.R k) × Sec5.Ix S.shape k) then
    ((θ k A).1.1.map (Gate.map (φW hS k h)), (θ k A).2.1.map (Gate.map (φW hS k h)))
  else ([], [])

lemma length_wordsC (k : ℕ) (A : Sec5.Mat S.shape (k + 1)) :
    (wordsC hS θ k A).1.length ≤ nbW S.n ∧ (wordsC hS θ k A).2.length ≤ nbW S.n := by
  classical
  unfold wordsC
  split_ifs with h
  · simp only [List.length_map]
    exact ⟨(θ k A).1.2, (θ k A).2.2⟩
  · simp

/-- **The basis words implement the schedule's words** for the word choice `θ` (through the
circuit's encoding). -/
theorem listOp_wordsC (c : ℝ) (k : ℕ) (A : Sec5.Mat S.shape (k + 1)) :
    Circ.listOp (wordsC hS θ k A).1 =
        (toIx (enc0S S) (encBS hS) (k + 1)).symm ((S.dataW (σC hS τ) θ c).V k A) ∧
      Circ.listOp (wordsC hS θ k A).2 =
        (toIx (enc0S S) (encBS hS) (k + 1)).symm ((S.dataW (σC hS τ) θ c).W k A) := by
  classical
  show _ = (toIx (enc0S S) (encBS hS) (k + 1)).symm (S.vwP (σC hS τ) k (θ k A)).1 ∧
    _ = (toIx (enc0S S) (encBS hS) (k + 1)).symm (S.vwP (σC hS τ) k (θ k A)).2
  unfold wordsC vwP
  dsimp only [σC_σ]
  split_ifs with h
  · exact ⟨(toIx_symm_word hS k h _).symm, (toIx_symm_word hS k h _).symm⟩
  · simp [Circ.listOp]

/-! ### The programs of the tower -/

/-- The microleaf program length: room for the unary encoding of every leaf that fits its
interval (`2 · 2^{k2}` separator bits and at most `2^m` unary bits). -/
def KOf (bexp m : ℕ) : ℕ := 2 * 2 ^ Prog.k2 bexp + 2 ^ m

variable (c : ℝ) (mK : ℕ)

/-- **The program of a tower level** for the prescribed target `A` and the sample `ω`. -/
noncomputable def progOf : {H T w : ℕ} → (D : TD (KOf S.bexp mK) S.hc (jcS S) H T w) →
    Sec5.Mat S.shape H → Sec5.Samp S.shape H →
    (tower S.bexp (S.gexp c) (nbW S.n) D).Prog
  | _, _, _, .leaf _ _ _, A, ω =>
    { kids := fun p r => Micro.encL S.bexp (KOf S.bexp mK)
        (nqOf (enc0S S) (S.dataW (σC hS τ) θ c)
          (Sec5.tgt (S.dataW (σC hS τ) θ c) 0 A ω.1 (encBS hS 0 p, encBS hS 0 r))
          (ω.2 (encBS hS 0 p, encBS hS 0 r)))
      vw := (wordsC hS θ 0 (Sec5.cand (S.dataW (σC hS τ) θ c) 0 A ω.1)).1
      ww := (wordsC hS θ 0 (Sec5.cand (S.dataW (σC hS τ) θ c) 0 A ω.1)).2
      vw_le := (length_wordsC hS θ 0 _).1
      ww_le := (length_wordsC hS θ 0 _).2 }
  | _, _, _, .node (H := H) D _ _, A, ω =>
    { kids := fun p r => progOf D
        (Sec5.tgt (S.dataW (σC hS τ) θ c) H A ω.1 (encBS hS H p, encBS hS H r))
        (ω.2 (encBS hS H p, encBS hS H r))
      vw := (wordsC hS θ H (Sec5.cand (S.dataW (σC hS τ) θ c) H A ω.1)).1
      ww := (wordsC hS θ H (Sec5.cand (S.dataW (σC hS τ) θ c) H A ω.1)).2
      vw_le := (length_wordsC hS θ H _).1
      ww_le := (length_wordsC hS θ H _).2 }

/-- The unary encoding of a fitting leaf fits into `KOf`. -/
lemma length_encList_le {bexp m : ℕ} (nq : LQb bexp → ℤ) (h : tot nq ≤ 2 ^ m) :
    (Micro.encList bexp nq).length ≤ KOf bexp m := by
  rw [Micro.length_encList]
  unfold KOf
  omega

/-- **The tower implements the program unitary of the sampler's tree.** -/
theorem tower_sem_progOf : ∀ {H T w : ℕ} (D : TD (KOf S.bexp mK) S.hc (jcS S) H T w)
    (A : Sec5.Mat S.shape H) (ω : Sec5.Samp S.shape H),
    MassOK (m := mK) (enc0S S) (S.dataW (σC hS τ) θ c) H A ω →
    (tower S.bexp (S.gexp c) (nbW S.n) D).sem (progOf hS τ θ c mK D A ω) =
      progU (m := S.gexp c) (enc0S S) (encBS hS) (S.dataW (σC hS τ) θ c) H A ω
  | _, _, _, .leaf ah al eAd, A, ω, hM => by
    have hk : (fun a b => Micro.csemL S.bexp (S.gexp c) (KOf S.bexp mK)
        (Micro.encL S.bexp (KOf S.bexp mK)
          (nqOf (enc0S S) (S.dataW (σC hS τ) θ c)
            (Sec5.tgt (S.dataW (σC hS τ) θ c) 0 A ω.1 (encBS hS 0 a, encBS hS 0 b))
            (ω.2 (encBS hS 0 a, encBS hS 0 b))))) =
        (fun p r => progU (m := S.gexp c) (enc0S S) (encBS hS) (S.dataW (σC hS τ) θ c) 0
          (Sec5.tgt (S.dataW (σC hS τ) θ c) 0 A ω.1 (encBS hS 0 p, encBS hS 0 r))
          (ω.2 (encBS hS 0 p, encBS hS 0 r))) :=
      funext fun p => funext fun r => Micro.csemL_encL _ (length_encList_le _ (hM _))
    obtain ⟨hv, hw⟩ := listOp_wordsC hS τ θ c 0 (Sec5.cand (S.dataW (σC hS τ) θ c) 0 A ω.1)
    show liftOp eNG (nodeOpG (csOf (S.hc 0))
        (fun a b => Micro.csemL S.bexp (S.gexp c) (KOf S.bexp mK)
          (Micro.encL S.bexp (KOf S.bexp mK)
            (nqOf (enc0S S) (S.dataW (σC hS τ) θ c)
              (Sec5.tgt (S.dataW (σC hS τ) θ c) 0 A ω.1 (encBS hS 0 a, encBS hS 0 b))
              (ω.2 (encBS hS 0 a, encBS hS 0 b)))))
        (Circ.listOp (wordsC hS θ 0 (Sec5.cand (S.dataW (σC hS τ) θ c) 0 A ω.1)).1)
        (Circ.listOp (wordsC hS θ 0 (Sec5.cand (S.dataW (σC hS τ) θ c) 0 A ω.1)).2)) = _
    rw [nodeOpG_colList, hk, hv, hw]
    rfl
  | _, _, _, .node (H := H) D S' hMc, A, ω, hM => by
    have hk : (fun a b => (tower S.bexp (S.gexp c) (nbW S.n) D).sem
        (progOf hS τ θ c mK D (Sec5.tgt (S.dataW (σC hS τ) θ c) H A ω.1 (encBS hS H a, encBS hS H b))
          (ω.2 (encBS hS H a, encBS hS H b)))) =
        (fun p r => progU (m := S.gexp c) (enc0S S) (encBS hS) (S.dataW (σC hS τ) θ c) H
          (Sec5.tgt (S.dataW (σC hS τ) θ c) H A ω.1 (encBS hS H p, encBS hS H r))
          (ω.2 (encBS hS H p, encBS hS H r))) :=
      funext fun p => funext fun r => tower_sem_progOf D _ _ (hM _)
    obtain ⟨hv, hw⟩ := listOp_wordsC hS τ θ c H (Sec5.cand (S.dataW (σC hS τ) θ c) H A ω.1)
    show liftOp eNG (nodeOpG (csOf (S.hc H))
        (fun a b => (tower S.bexp (S.gexp c) (nbW S.n) D).sem
          (progOf hS τ θ c mK D (Sec5.tgt (S.dataW (σC hS τ) θ c) H A ω.1 (encBS hS H a, encBS hS H b))
            (ω.2 (encBS hS H a, encBS hS H b))))
        (Circ.listOp (wordsC hS θ H (Sec5.cand (S.dataW (σC hS τ) θ c) H A ω.1)).1)
        (Circ.listOp (wordsC hS θ H (Sec5.cand (S.dataW (σC hS τ) θ c) H A ω.1)).2)) = _
    rw [nodeOpG_colList, hk, hv, hw]
    rfl

end Tower

end Graded
