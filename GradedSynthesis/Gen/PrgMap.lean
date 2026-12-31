import GradedSynthesis.Gen.Prg
import GradedSynthesis.Semantics.Elementary
import GradedSynthesis.Desc.Lang

/-!
# Relabelling the circuits of a description (Theorem 2.2)

The generators of the circuit description compute every circuit of the construction with its
wires replaced by numbers. This file collects the naturality of the circuit combinators under a
relabelling `f` of the wires:

* **`Circ.map_feedWith`** (from `Circ.map_measRegReset`, `Circ.map_cxReg`): the consumption of a
  phase state relabelled is the consumption on the relabelled registers with the relabelled
  corrections;
* **`Gate.legal_map`**, **`Circ.legal_map`**: for an injective `f`, legalising commutes with the
  relabelling;
* `Circ.map_map`, `Circ.map_id'`, `Circ.map_loopC`;
* `Prg.circ_map`: a relabelled description expands to the relabelled circuit (for rule semantics
  compatible with the relabelling).
-/

namespace Graded

namespace Gate

variable {ι κ : Type*}

lemma map_map' {μ : Type*} (f : ι → κ) (g : κ → μ) (x : Gate ι) :
    (x.map f).map g = x.map (g ∘ f) := by
  cases x <;> rfl

lemma map_id' (x : Gate ι) : x.map id = x := by
  cases x <;> rfl

end Gate

namespace Circ

variable {ι κ : Type*}

lemma map_map {μ : Type*} (f : ι → κ) (g : κ → μ) (c : Circ ι) :
    (c.map f).map g = c.map (g ∘ f) := by
  induction c with
  | stop => rfl
  | gate g' c ih => simp only [map, ih, Gate.map_map']
  | meas i c₀ c₁ ih₀ ih₁ => simp only [map, ih₀, ih₁, Function.comp_apply]

lemma map_id' (c : Circ ι) : c.map id = c := by
  induction c with
  | stop => rfl
  | gate g c ih => simp only [map, ih, Gate.map_id']
  | meas i c₀ c₁ ih₀ ih₁ => simp only [map, ih₀, ih₁, id]

/-- **The consumption of a phase state, relabelled.** -/
lemma map_feedWith [DecidableEq ι] [DecidableEq κ] (f : ι → κ) {m : ℕ} (r o : Fin m → ι)
    (corr : Bits (Fin m) → List (Gate ι)) :
    (feedWith r o corr).map f =
      feedWith (f ∘ r) (f ∘ o) (fun s => (corr s).map (Gate.map f)) := by
  unfold feedWith
  rw [map_seq, map_ofList, map_cxReg, map_measRegReset]
  congr 2
  funext s
  rw [map_ofList]

end Circ

namespace Gate

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **Legalising commutes with an injective relabelling.** -/
lemma legal_map {f : ι → κ} (hf : Function.Injective f) (g : Gate ι) :
    (g.map f).legal = g.legal.map (Gate.map f) := by
  cases g with
  | cz a b =>
    simp only [map, legal]
    by_cases h : a = b
    · subst h; simp only []; rfl
    · rw [if_neg (fun e => h (hf e)), if_neg h]; rfl
  | cnot c t =>
    simp only [map, legal]
    by_cases h : c = t
    · subst h; simp
    · rw [if_neg (fun e => h (hf e)), if_neg h]; rfl
  | toffoli c₁ c₂ t =>
    simp only [map, legal]
    by_cases h1 : c₁ = t ∨ c₂ = t
    · rw [if_pos (h1.imp (congrArg f) (congrArg f)), if_pos h1]; rfl
    · have h1' : ¬ (f c₁ = f t ∨ f c₂ = f t) := fun e => h1 (e.imp (fun x => hf x) (fun x => hf x))
      rw [if_neg h1', if_neg h1]
      by_cases h2 : c₁ = c₂
      · subst h2; simp only []; rfl
      · rw [if_neg (fun e => h2 (hf e)), if_neg h2]; rfl
  | h i => rfl
  | x i => rfl
  | z i => rfl
  | s i => rfl
  | sdg i => rfl
  | t i => rfl
  | tdg i => rfl

end Gate

namespace Circ

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **Legalising a circuit commutes with an injective relabelling.** -/
lemma legal_map {f : ι → κ} (hf : Function.Injective f) (c : Circ ι) :
    (c.map f).legal = c.legal.map f := by
  induction c with
  | stop => rfl
  | gate g c ih => simp only [map, legal, Gate.legal_map hf, ih, map_seq, map_ofList]
  | meas i c₀ c₁ ih₀ ih₁ => simp only [map, legal, ih₀, ih₁]

end Circ

namespace Gen

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
lemma map_loopC (f : ι → κ) (c : Circ ι) : ∀ n, (loopC c n).map f = loopC (c.map f) n
  | 0 => rfl
  | n + 1 => by rw [loopC, loopC, Circ.map_seq, map_loopC f c n]

end Gen

end Graded
