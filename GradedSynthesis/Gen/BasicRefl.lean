import GradedSynthesis.Gen.BasicReg
import GradedSynthesis.Sec11.Uni.ReflGadget

/-!
# Counted generation of the reflection gadget (Theorem 2.2)

The reflection `R = 1 − 2Π` about the clean subspace of the tested wires `t₀ :: rest`
(`ReflGadget.gadget`, Section 9.3) acts on the wires `Pp ⊕ Fin |rest|`: the tested wires and one
ladder ancilla per wire of `rest`. Its generators on wire numbers take the numbers of the tested
wires, `t₀` and the list `rest`, and a counted family `ancR` numbering the ancillas `0, 1, …`:

* `ReflGadget.fwdR`: the forward part `ReflGadget.fwd` (`X` on the tested wires, then the AND-ladder
  `andChainR`);
* `ReflGadget.gadgetR`: the gadget (forward part, `Z` on the last ancilla, reversed forward part).

The value lemmas hold for every numbering `f : Pp ⊕ Fin |rest| → ℕ` computed by the arguments.
-/

namespace Graded

namespace Gen

open Exec

namespace ReflGadget

section Refl

/-- **The counted forward part of the reflection gadget** (`ReflGadget.fwd`): `X` on the tested
wires `t₀ :: rest`, then the AND-ladder from `t₀` along `rest` into the ancillas
`ancR 0, …, ancR (|rest| − 1)`. -/
def fwdR (t₀ : ℕ) (rest : List ℕ) (ancR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let xs ← mapC (fun w => pure (Gate.x w)) (t₀ :: rest)
  let n ← lenC rest
  let as ← forC n ancR
  let ch ← andChainR t₀ rest as
  appendC xs ch

/-- **The forward part relabelled by `f`.** -/
theorem fwdR_val {Pp : Type} (t₀ : Pp) (rest : List Pp) (f : Pp ⊕ Fin rest.length → ℕ)
    (ancR : ℕ → Cnt ℕ) (hanc : ∀ j : Fin rest.length, (ancR j).val = f (Sum.inr j)) :
    (fwdR (f (Sum.inl t₀)) (rest.map (f ∘ Sum.inl)) ancR).val =
      (Graded.ReflGadget.fwd t₀ rest).map (Gate.map f) := by
  have hch := andChainR_val f (Sum.inl t₀) (rest.map Sum.inl)
    ((List.finRange rest.length).map Sum.inr)
  rw [List.map_map, List.map_map] at hch
  simp only [fwdR, val_bind, mapC_val, val_pure, lenC_val, appendC_val, forC_val,
    List.length_map, Graded.ReflGadget.fwd, List.map_append, List.map_map]
  rw [← hch]
  have e : (List.finRange rest.length).map (fun (i : Fin rest.length) => (ancR i).val) =
      (List.finRange rest.length).map (f ∘ Sum.inr) :=
    List.map_congr_left fun j _ => hanc j
  rw [e]
  congr 1
  simp [Gate.map]

lemma length_fwdR_le (t₀ : ℕ) (rest : List ℕ) (ancR : ℕ → Cnt ℕ) :
    (fwdR t₀ rest ancR).val.length ≤ 2 * rest.length + 1 := by
  have := length_andChainR_le t₀ rest (forC (lenC rest).val ancR).val
  simp only [fwdR, val_bind, mapC_val, appendC_val, List.length_append, List.length_map,
    List.length_cons]
  omega

/-- The cost of the forward part, for ancilla families of cost at most `ca` and
`|rest| < 2^Z`. -/
theorem fwdR_cost_le {Z : ℕ} (t₀ : ℕ) (rest : List ℕ) (ancR : ℕ → Cnt ℕ) (ca : ℕ)
    (hZ : rest.length < 2 ^ Z) (hanc : ∀ j, j < rest.length → (ancR j).cost ≤ ca) :
    (fwdR t₀ rest ancR).cost ≤ rest.length * (2 * cB Z + ca + 4) + 3 := by
  have h1 := lenC_cost_le hZ
  have h2 := forC_cost_le (Z := Z) (B := ca) (lenC rest).val ancR (by rw [lenC_val]; exact hZ)
    fun j hj => hanc j (by rw [lenC_val] at hj; exact hj)
  have h2' : (forC (lenC rest).val ancR).cost ≤ rest.length * (cB Z + ca + 1) := by
    simpa only [lenC_val] using h2
  have h3 := andChainR_cost_le t₀ rest (forC (lenC rest).val ancR).val
  simp only [fwdR, cost_bind, appendC_cost, mapC_val, List.length_map, List.length_cons,
    mapC_cost, cost_pure, List.map_const', List.sum_replicate, smul_eq_mul, mul_zero, zero_add]
  calc _ ≤ rest.length + 1 + (rest.length * cB Z + (rest.length * (cB Z + ca + 1) +
        (rest.length + (rest.length + 1 + 1)))) := by omega
    _ = rest.length * (2 * cB Z + ca + 4) + 3 := by ring

/-- **The counted reflection gadget** (`ReflGadget.gadget`): the forward part, `Z` on the last
ancilla `ancR (|rest| − 1)`, and the forward part reversed. -/
def gadgetR (t₀ : ℕ) (rest : List ℕ) (ancR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let F ← fwdR t₀ rest ancR
  let n ← lenC rest
  let n₁ ← subC n 1
  let la ← ancR n₁
  let z ← litC [Gate.z la]
  let R ← reverseC F
  let a ← appendC F z
  appendC a R

/-- **The reflection gadget relabelled by `f`.** -/
theorem gadgetR_val {Pp : Type} (t₀ : Pp) (rest : List Pp) (hne : rest ≠ [])
    (f : Pp ⊕ Fin rest.length → ℕ) (ancR : ℕ → Cnt ℕ)
    (hanc : ∀ j : Fin rest.length, (ancR j).val = f (Sum.inr j)) :
    (gadgetR (f (Sum.inl t₀)) (rest.map (f ∘ Sum.inl)) ancR).val =
      (Graded.ReflGadget.gadget t₀ rest hne).map (Gate.map f) := by
  have hpos : 0 < rest.length := List.length_pos_iff.2 hne
  have hl := hanc ⟨rest.length - 1, by omega⟩
  simp only [gadgetR, val_bind, lenC_val, subC_val, litC_val, reverseC_val, appendC_val,
    List.length_map, fwdR_val t₀ rest f ancR hanc, Graded.ReflGadget.gadget, List.map_append,
    List.map_reverse, hl]
  rfl

/-- The cost of the reflection gadget, for a nonempty `rest`, ancilla families of cost at most
`ca` and `|rest| + 1 < 2^Z`. -/
theorem gadgetR_cost_le {Z : ℕ} (t₀ : ℕ) (rest : List ℕ) (hne : rest ≠ []) (ancR : ℕ → Cnt ℕ)
    (ca : ℕ) (hZ : rest.length + 1 < 2 ^ Z) (hanc : ∀ j, j < rest.length → (ancR j).cost ≤ ca) :
    (gadgetR t₀ rest ancR).cost ≤ (rest.length + 1) * (3 * cB Z + ca + 10) := by
  have hF := fwdR_cost_le (Z := Z) t₀ rest ancR ca (by omega) hanc
  have hL := length_fwdR_le t₀ rest ancR
  have h1 := lenC_cost_le (l := rest) (Z := Z) (by omega)
  have h2 : cN rest.length 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have hpos : 0 < rest.length := List.length_pos_iff.2 hne
  have h3 : (ancR (rest.length - 1)).cost ≤ ca := hanc _ (by omega)
  simp only [gadgetR, cost_bind, lenC_val, subC_cost, subC_val, litC_cost, litC_val,
    reverseC_cost, appendC_cost, appendC_val, List.length_append, List.length_cons,
    List.length_nil]
  calc _ ≤ rest.length * (2 * cB Z + ca + 4) + 3 + (rest.length * cB Z + (cB Z + (ca +
        (1 + ((2 * rest.length + 1) + ((2 * rest.length + 1 + 1) +
          (2 * rest.length + 1 + 1 + 1))))))) := by omega
    _ ≤ (rest.length + 1) * (3 * cB Z + ca + 10) := by nlinarith

end Refl

end ReflGadget

end Gen

end Graded
