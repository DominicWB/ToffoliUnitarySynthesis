import GradedSynthesis.Gen.BasicReg
import GradedSynthesis.Bank.Batch

/-!
# Counted generation of CNOT fan-in layers (Theorem 2.2)

`Circ.xorInto vs cs` (Section 6.4) puts, for every target `v ∈ vs` in order, a CNOT from each wire
of the list `cs v` into `v`. Its generator `xorIntoR` runs over a list of keys (for instance the
ranks of the targets, `Rk`): for a key `k`, `vR k` is the wire number of the target and `csR k`
the list of wire numbers of its controls. `xorIntoR_val` is the relational value lemma for any
numbering `f` and any key function; `xorIntoR_cost_le` bounds the cost.
-/

namespace Graded

namespace Gen

open Exec

section Xor

variable {ι A : Type*}

/-- **The counted CNOT fan-in layer** (`Circ.xorInto`), over a list of keys: target `vR k`,
controls `csR k`. -/
def xorIntoR (ks : List ℕ) (vR : ℕ → Cnt ℕ) (csR : ℕ → Cnt (List ℕ)) : Cnt (List (Gate ℕ)) :=
  flatMapC (fun k => do
    let v ← vR k
    let cs ← csR k
    mapC (fun c => pure (Gate.cnot c v)) cs) ks

/-- **The fan-in layer relabelled by `f`**: the targets `v a` and their controls are computed
from the keys `key a`. -/
theorem xorIntoR_val (f : ι → ℕ) (key : A → ℕ) (as : List A) (v : A → ι) (cs : ι → List ι)
    (vR : ℕ → Cnt ℕ) (csR : ℕ → Cnt (List ℕ))
    (hv : ∀ a ∈ as, (vR (key a)).val = f (v a))
    (hcs : ∀ a ∈ as, (csR (key a)).val = (cs (v a)).map f) :
    (xorIntoR (as.map key) vR csR).val = (Circ.xorInto (as.map v) cs).map (Gate.map f) := by
  rw [xorIntoR, flatMapC_val, Circ.xorInto, List.flatMap_map, List.flatMap_map,
    List.map_flatMap]
  refine List.flatMap_congr fun a ha => ?_
  simp only [val_bind, mapC_val, val_pure, hv a ha, hcs a ha, List.map_map]
  rfl

/-- The cost of the fan-in layer: per key the two families, and two operations per control. -/
theorem xorIntoR_cost_le (ks : List ℕ) (vR : ℕ → Cnt ℕ) (csR : ℕ → Cnt (List ℕ)) (cv cc L : ℕ)
    (hv : ∀ k ∈ ks, (vR k).cost ≤ cv) (hc : ∀ k ∈ ks, (csR k).cost ≤ cc)
    (hL : ∀ k ∈ ks, (csR k).val.length ≤ L) :
    (xorIntoR ks vR csR).cost ≤ ks.length * (cv + cc + 2 * L + 1) :=
  flatMapC_cost_le _ ks fun k hk => by
    have h1 := hv k hk
    have h2 := hc k hk
    have h3 := hL k hk
    simp only [cost_bind, val_bind, mapC_cost, mapC_val, cost_pure, List.map_const',
      List.sum_replicate, smul_eq_mul, mul_zero, List.length_map, zero_add]
    omega

lemma length_xorIntoR (ks : List ℕ) (vR : ℕ → Cnt ℕ) (csR : ℕ → Cnt (List ℕ)) :
    (xorIntoR ks vR csR).val.length = (ks.map fun k => (csR k).val.length).sum := by
  rw [xorIntoR, length_flatMapC_val]
  simp

end Xor

end Gen

end Graded
