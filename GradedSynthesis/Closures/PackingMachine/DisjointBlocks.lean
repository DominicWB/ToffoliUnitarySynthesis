import GradedSynthesis.Closures.InducedMatchings.Routing

/-!
# Disjoint blocks for the instances below the threshold

For the finitely many pairs `(M, h)` below the threshold of Lemma 6.2, the proof of Lemma 7.2 can
afford a constant factor in the number of positions. We divide each side into `M` blocks of `2 ^ h`
positions and let the `a`-th matching join position `j` of block `a` on the left with position `j`
of block `a` on the right, for `j < h`. No other edge meets these two blocks, so the matching is
induced, and the endpoints of one matching have distinct positions within their blocks.

* `blockBank M h`: this graph with the ordering of its matchings and its routing settings.
* `blockBank_isBank`: these are `M` edge-disjoint induced matchings of size `h`.
* `blockBank_routes`: the routing to the selected matching.
-/

namespace Graded.Paper.PackingMachine

open Graded.BankDet Graded.Paper.InducedMatchings

variable {M h : ℕ}

/-- Position `j` of block `a`. -/
def blockPos (M h : ℕ) (a : Fin M) (j : Fin h) : Fin (M * 2 ^ h) :=
  ⟨a * 2 ^ h + j, by
    have h1 : (j : ℕ) < 2 ^ h := j.2.trans Nat.lt_two_pow_self
    calc (a : ℕ) * 2 ^ h + j < a * 2 ^ h + 2 ^ h := by omega
      _ = (a + 1) * 2 ^ h := by ring
      _ ≤ M * 2 ^ h := Nat.mul_le_mul_right _ a.2⟩

lemma blockPos_mod (a : Fin M) (j : Fin h) : (blockPos M h a j : ℕ) % 2 ^ h = j := by
  have h1 : (j : ℕ) < 2 ^ h := j.2.trans Nat.lt_two_pow_self
  show ((a : ℕ) * 2 ^ h + j) % 2 ^ h = j
  rw [Nat.mul_add_mod', Nat.mod_eq_of_lt h1]

lemma blockPos_div (a : Fin M) (j : Fin h) : (blockPos M h a j : ℕ) / 2 ^ h = a := by
  have h1 : (j : ℕ) < 2 ^ h := j.2.trans Nat.lt_two_pow_self
  show ((a : ℕ) * 2 ^ h + j) / 2 ^ h = a
  rw [mul_comm, Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt h1, add_zero]

lemma blockPos_inj {a a' : Fin M} {j j' : Fin h} (e : blockPos M h a j = blockPos M h a' j') :
    a = a' ∧ j = j' :=
  ⟨Fin.ext (by rw [← blockPos_div a j, e, blockPos_div]),
    Fin.ext (by rw [← blockPos_mod a j, e, blockPos_mod])⟩

/-- The graph with disjoint blocks, the ordering of its matchings and its routing settings. -/
def blockBank (M h : ℕ) : PackedBank M h :=
  mkDetPackedBank (k := h) Nat.lt_two_pow_self.le fun a j => (blockPos M h a j, blockPos M h a j)

lemma blockBank_R (M h : ℕ) : (blockBank M h).R = M * 2 ^ h := rfl

/-- The graph consists of `M` edge-disjoint induced matchings of size `h`. -/
lemma blockBank_isBank (M h : ℕ) : Bank.IsBank (blockBank M h).m where
  left_inj a _ _ e := (blockPos_inj (a := a) (a' := a) e).2
  right_inj a _ _ e := (blockPos_inj (a := a) (a' := a) e).2
  disjoint _ _ _ _ e := (blockPos_inj (Prod.ext_iff.1 e).1).1
  induced _ _ _ _ _ hne e :=
    hne ((blockPos_inj (Prod.ext_iff.1 e).1).2.symm.trans (blockPos_inj (Prod.ext_iff.1 e).2).2)

/-- The registers are routed to the endpoints of the selected matching. The constant depends on an
upper bound for `h` only. -/
lemma blockBank_routes (hM : 0 < M) {W : ℕ} (hW : h ≤ W) {w : ℕ} (hw : 0 < w) :
    Routes (blockBank M h) w (37 * (W + 1) + 8) := by
  refine routes_mkDetPackedBank _ (blockBank_isBank M h) (K₀ := W + 1) ?_ le_rfl ?_ ?_ w hw
  · exact Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ hM)
  all_goals
    intro a j j' e
    exact Fin.ext ((blockPos_mod a j).symm.trans (e.trans (blockPos_mod a j')))

/-- The routing statement holds with every larger constant. -/
lemma routes_mono {b : PackedBank M h} {w K K' : ℕ} (hb : Routes b w K) (hK : K ≤ K') :
    Routes b w K' := by
  obtain ⟨pre, h1, h2, h3, h4⟩ := hb
  exact ⟨pre, h1, h2.trans (Nat.mul_le_mul_right _ hK), h3.trans (Nat.mul_le_mul_right _ hK), h4⟩

end Graded.Paper.PackingMachine
