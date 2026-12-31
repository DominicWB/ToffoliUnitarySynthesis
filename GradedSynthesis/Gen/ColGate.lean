import GradedSynthesis.Gen.BasicReg
import GradedSynthesis.Colour.GradeG

/-!
# Counted generation of the grade steps and the selector signs of a node (Section 4.4)

Generators on wire numbers (`Gen/Reg.lean`) for the fixed gate lists of a colour operation:

* `Colour.grPhR`, `Colour.grPreR`, `Colour.grPostR`: the phase step `Colour.grPh` around a gate
  and the grade steps `Colour.grPre`, `Colour.grPost` before and after the timestamped product
  (direction wire `wa`, enable wire `we`, grade wire `gw`, two ancillas);
* `Colour.sfPreR`, `Colour.sfMidR`, `Colour.sfGR`: the computations `Colour.sfPre`,
  `Colour.sfMid` and the signs and flag of the selector branches `Colour.sfG` (four selector
  wires, the enable wire, the flag and five ancillas).

The ancilla and selector wires are counted families on `0, 1, …`; every value lemma states that
the generated list is the gate list relabelled by any numbering `f` computed by the arguments,
and the costs are exact.
-/

namespace Graded

namespace Gen

open Exec

namespace Colour

variable {ι : Type}

/-! ### The grade steps -/

section Grade

/-- **The counted phase step** (`Colour.grPh wa we gw an g`): the gate `g` on `an 1` with
`e ∧ a ∧ ¬grade` computed around it; the ancillas `an` from the counted family `anR` on `0, 1`. -/
def grPhR (wa we gw : ℕ) (anR : ℕ → Cnt ℕ) (g : Gate ℕ) : Cnt (List (Gate ℕ)) := do
  let a0 ← anR 0
  let a1 ← anR 1
  litC [Gate.x gw, Gate.toffoli we wa a0, Gate.toffoli a0 gw a1, g, Gate.toffoli a0 gw a1,
    Gate.toffoli we wa a0, Gate.x gw]

theorem grPhR_val (f : ι → ℕ) (wa we gw : ι) (an : Fin 2 → ι) (anR : ℕ → Cnt ℕ)
    (han : ∀ k : Fin 2, (anR k).val = f (an k)) (g : Gate ι) :
    (grPhR (f wa) (f we) (f gw) anR (g.map f)).val =
      (Graded.Colour.grPh wa we gw an g).map (Gate.map f) := by
  have h0 : (anR 0).val = f (an 0) := han 0
  have h1 : (anR 1).val = f (an 1) := han 1
  simp only [grPhR, val_bind, h0, h1, litC_val, Graded.Colour.grPh, List.map_cons, List.map_nil,
    Gate.map]

lemma grPhR_cost (wa we gw : ℕ) (anR : ℕ → Cnt ℕ) (g : Gate ℕ) :
    (grPhR wa we gw anR g).cost = (anR 0).cost + (anR 1).cost + 7 := by
  simp only [grPhR, cost_bind, litC_cost, List.length_cons, List.length_nil]
  omega

lemma length_grPhR (wa we gw : ℕ) (anR : ℕ → Cnt ℕ) (g : Gate ℕ) :
    (grPhR wa we gw anR g).val.length = 7 := by
  simp only [grPhR, val_bind, litC_val, List.length_cons, List.length_nil]

/-- **The counted grade step before the product** (`Colour.grPre`). -/
def grPreR (wa we gw : ℕ) (anR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let a1 ← anR 1
  let l₁ ← litC [Gate.x wa, Gate.toffoli we wa gw, Gate.x wa]
  let l₂ ← grPhR wa we gw anR (Gate.s a1)
  appendC l₁ l₂

theorem grPreR_val (f : ι → ℕ) (wa we gw : ι) (an : Fin 2 → ι) (anR : ℕ → Cnt ℕ)
    (han : ∀ k : Fin 2, (anR k).val = f (an k)) :
    (grPreR (f wa) (f we) (f gw) anR).val =
      (Graded.Colour.grPre wa we gw an).map (Gate.map f) := by
  have h1 : (anR 1).val = f (an 1) := han 1
  have e : Gate.s (f (an 1)) = (Gate.s (an 1)).map f := rfl
  simp only [grPreR, val_bind, h1, litC_val, appendC_val]
  rw [e, grPhR_val f wa we gw an anR han]
  simp only [Graded.Colour.grPre, List.map_append, List.map_cons, List.map_nil, Gate.map]

lemma grPreR_cost (wa we gw : ℕ) (anR : ℕ → Cnt ℕ) :
    (grPreR wa we gw anR).cost = 2 * (anR 1).cost + (anR 0).cost + 14 := by
  simp only [grPreR, cost_bind, litC_cost, grPhR_cost, appendC_cost, litC_val, List.length_cons,
    List.length_nil]
  ring

lemma length_grPreR (wa we gw : ℕ) (anR : ℕ → Cnt ℕ) : (grPreR wa we gw anR).val.length = 10 := by
  simp only [grPreR, val_bind, litC_val, appendC_val, List.length_append, length_grPhR,
    List.length_cons, List.length_nil]

/-- **The counted grade step after the product** (`Colour.grPost`). -/
def grPostR (wa we gw : ℕ) (anR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let a1 ← anR 1
  let l₁ ← litC [Gate.x wa]
  let l₂ ← grPhR wa we gw anR (Gate.sdg a1)
  let l₃ ← litC [Gate.x wa, Gate.toffoli we wa gw]
  let l ← appendC l₁ l₂
  appendC l l₃

theorem grPostR_val (f : ι → ℕ) (wa we gw : ι) (an : Fin 2 → ι) (anR : ℕ → Cnt ℕ)
    (han : ∀ k : Fin 2, (anR k).val = f (an k)) :
    (grPostR (f wa) (f we) (f gw) anR).val =
      (Graded.Colour.grPost wa we gw an).map (Gate.map f) := by
  have h1 : (anR 1).val = f (an 1) := han 1
  have e : Gate.sdg (f (an 1)) = (Gate.sdg (an 1)).map f := rfl
  simp only [grPostR, val_bind, h1, litC_val, appendC_val]
  rw [e, grPhR_val f wa we gw an anR han]
  simp only [Graded.Colour.grPost, List.map_append, List.map_cons, List.map_nil, Gate.map]

lemma grPostR_cost (wa we gw : ℕ) (anR : ℕ → Cnt ℕ) :
    (grPostR wa we gw anR).cost = 2 * (anR 1).cost + (anR 0).cost + 21 := by
  simp only [grPostR, cost_bind, litC_cost, grPhR_cost, appendC_cost, appendC_val, litC_val,
    List.length_append, length_grPhR, List.length_cons, List.length_nil]
  ring

lemma length_grPostR (wa we gw : ℕ) (anR : ℕ → Cnt ℕ) :
    (grPostR wa we gw anR).val.length = 10 := by
  simp only [grPostR, val_bind, litC_val, appendC_val, List.length_append, length_grPhR,
    List.length_cons, List.length_nil]

end Grade

/-! ### The signs and the flag of the selector branches -/

section SF

/-- **The counted computation of `b₀ b₁`, `b₂ b₃` and `flagB b`** (`Colour.sfPre`): selector wires
`selR` on `0, …, 3`, ancillas `anR` on `0, …, 4`. -/
def sfPreR (selR anR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let s0 ← selR 0
  let s1 ← selR 1
  let s2 ← selR 2
  let s3 ← selR 3
  let a0 ← anR 0
  let a1 ← anR 1
  let a2 ← anR 2
  litC [Gate.toffoli s0 s1 a0, Gate.toffoli s2 s3 a1, Gate.toffoli a0 a1 a2]

theorem sfPreR_val (f : ι → ℕ) (sel : Fin 4 → ι) (an : Fin 5 → ι) (selR anR : ℕ → Cnt ℕ)
    (hsel : ∀ i : Fin 4, (selR i).val = f (sel i)) (han : ∀ k : Fin 5, (anR k).val = f (an k)) :
    (sfPreR selR anR).val = (Graded.Colour.sfPre sel an).map (Gate.map f) := by
  have s0 : (selR 0).val = f (sel 0) := hsel 0
  have s1 : (selR 1).val = f (sel 1) := hsel 1
  have s2 : (selR 2).val = f (sel 2) := hsel 2
  have s3 : (selR 3).val = f (sel 3) := hsel 3
  have a0 : (anR 0).val = f (an 0) := han 0
  have a1 : (anR 1).val = f (an 1) := han 1
  have a2 : (anR 2).val = f (an 2) := han 2
  simp only [sfPreR, val_bind, s0, s1, s2, s3, a0, a1, a2, litC_val, Graded.Colour.sfPre,
    List.map_cons, List.map_nil, Gate.map]

lemma sfPreR_cost (selR anR : ℕ → Cnt ℕ) :
    (sfPreR selR anR).cost = (selR 0).cost + (selR 1).cost + (selR 2).cost + (selR 3).cost +
      ((anR 0).cost + (anR 1).cost + (anR 2).cost) + 3 := by
  simp only [sfPreR, cost_bind, litC_cost, List.length_cons, List.length_nil]
  ring

lemma length_sfPreR (selR anR : ℕ → Cnt ℕ) : (sfPreR selR anR).val.length = 3 := by
  simp only [sfPreR, val_bind, litC_val, List.length_cons, List.length_nil]

/-- **The counted computation of `¬(b₂ b₃)`, `negB b` and `e ∧ negB b`** (`Colour.sfMid`). -/
def sfMidR (we : ℕ) (anR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let a0 ← anR 0
  let a1 ← anR 1
  let a3 ← anR 3
  let a4 ← anR 4
  litC [Gate.x a1, Gate.toffoli a0 a1 a3, Gate.toffoli we a3 a4]

theorem sfMidR_val (f : ι → ℕ) (sel : Fin 4 → ι) (we : ι) (an : Fin 5 → ι) (anR : ℕ → Cnt ℕ)
    (han : ∀ k : Fin 5, (anR k).val = f (an k)) :
    (sfMidR (f we) anR).val = (Graded.Colour.sfMid sel we an).map (Gate.map f) := by
  have a0 : (anR 0).val = f (an 0) := han 0
  have a1 : (anR 1).val = f (an 1) := han 1
  have a3 : (anR 3).val = f (an 3) := han 3
  have a4 : (anR 4).val = f (an 4) := han 4
  simp only [sfMidR, val_bind, a0, a1, a3, a4, litC_val, Graded.Colour.sfMid, List.map_cons,
    List.map_nil, Gate.map]

lemma sfMidR_cost (we : ℕ) (anR : ℕ → Cnt ℕ) :
    (sfMidR we anR).cost = (anR 0).cost + (anR 1).cost + (anR 3).cost + (anR 4).cost + 3 := by
  simp only [sfMidR, cost_bind, litC_cost, List.length_cons, List.length_nil]
  omega

lemma length_sfMidR (we : ℕ) (anR : ℕ → Cnt ℕ) : (sfMidR we anR).val.length = 3 := by
  simp only [sfMidR, val_bind, litC_val, List.length_cons, List.length_nil]

/-- **The counted signs and flag of the selector branches** (`Colour.sfG sel we fl an`). -/
def sfGR (selR : ℕ → Cnt ℕ) (we fl : ℕ) (anR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let pre ← sfPreR selR anR
  let mid ← sfMidR we anR
  let a2 ← anR 2
  let a4 ← anR 4
  let pr ← reverseC pre
  let mr ← reverseC mid
  let l₁ ← appendC pre [Gate.toffoli we a2 fl]
  let l₂ ← appendC l₁ mid
  let l₃ ← appendC l₂ [Gate.z a4]
  let l₄ ← appendC l₃ mr
  appendC l₄ pr

theorem sfGR_val (f : ι → ℕ) (sel : Fin 4 → ι) (we fl : ι) (an : Fin 5 → ι)
    (selR anR : ℕ → Cnt ℕ) (hsel : ∀ i : Fin 4, (selR i).val = f (sel i))
    (han : ∀ k : Fin 5, (anR k).val = f (an k)) :
    (sfGR selR (f we) (f fl) anR).val = (Graded.Colour.sfG sel we fl an).map (Gate.map f) := by
  have a2 : (anR 2).val = f (an 2) := han 2
  have a4 : (anR 4).val = f (an 4) := han 4
  simp only [sfGR, val_bind, appendC_val, reverseC_val, sfPreR_val f sel an selR anR hsel han,
    sfMidR_val f sel we an anR han, a2, a4, Graded.Colour.sfG, List.map_append, List.map_reverse,
    List.map_cons, List.map_nil, Gate.map]

lemma length_sfGR (selR : ℕ → Cnt ℕ) (we fl : ℕ) (anR : ℕ → Cnt ℕ) :
    (sfGR selR we fl anR).val.length = 14 := by
  simp only [sfGR, val_bind, appendC_val, reverseC_val, List.length_append, List.length_reverse,
    length_sfPreR, length_sfMidR, List.length_cons, List.length_nil]

/-- **The cost of the counted signs and flag**: with the selector family costing at most `cs` on
`0, …, 3` and the ancilla family at most `ca` on `0, …, 4`. -/
theorem sfGR_cost_le (selR : ℕ → Cnt ℕ) (we fl : ℕ) (anR : ℕ → Cnt ℕ) (cs ca : ℕ)
    (hsel : ∀ i, i < 4 → (selR i).cost ≤ cs) (han : ∀ k, k < 5 → (anR k).cost ≤ ca) :
    (sfGR selR we fl anR).cost ≤ 4 * cs + 9 * ca + 50 := by
  simp only [sfGR, cost_bind, appendC_cost, reverseC_cost, appendC_val, reverseC_val,
    List.length_append, List.length_reverse, sfPreR_cost, sfMidR_cost, length_sfPreR,
    length_sfMidR, List.length_cons, List.length_nil]
  have := hsel 0 (by norm_num); have := hsel 1 (by norm_num)
  have := hsel 2 (by norm_num); have := hsel 3 (by norm_num)
  have := han 0 (by norm_num); have := han 1 (by norm_num); have := han 2 (by norm_num)
  have := han 3 (by norm_num); have := han 4 (by norm_num)
  omega

end SF

end Colour

end Gen

end Graded
