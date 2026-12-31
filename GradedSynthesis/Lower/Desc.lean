import GradedSynthesis.Lower.Paths

/-!
# Short descriptions of compressed branches

Relabel the wires of an adaptive circuit into `Fin W` (`wireEmb`): data wire `k` to `k`, then the
persistent work wires, then the temporaries. A compressed branch `K(bin i, j)` is then an entry
of the map of the relabelled path between the canonical input value (`j` in binary on the first
`n` wires, `0` elsewhere) and the canonical output value (`i` in binary on the first `n` wires,
the refined outcome `v` elsewhere): `compressK_branch_eq`.

Hence every compressed branch of a circuit with at most `G` operations on each record and at
most `W` wires is `evalD` of a *description* `(n, path, v)` with `n ≤ W`, a path of at most `G`
steps on `Fin W` and `v : Fin W → Bool` (`DescG`), a finite set with
`|DescG W G| ≤ (W + 1) (G + 1) (12 W³)^G 2^W` (`card_descG_le`).
-/

open Matrix

namespace Graded

namespace Lower

/-! ### The canonical relabelling -/

namespace Circuit

variable {N : ℕ} (a : AdaptiveCircuit N)

/-- The number of wires. -/
def nW : ℕ := a.n + Fintype.card a.A + Fintype.card a.T

/-- The canonical embedding of the wires into `Fin W`, `W ≥ nW`. -/
noncomputable def wireEmb (W : ℕ) (hW : nW a ≤ W) : (Fin a.n ⊕ a.A) ⊕ a.T → Fin W
  | Sum.inl (Sum.inl k) => ⟨k, by unfold nW at hW; omega⟩
  | Sum.inl (Sum.inr x) =>
      ⟨a.n + Fintype.equivFin a.A x, by
        have := (Fintype.equivFin a.A x).2; unfold nW at hW; omega⟩
  | Sum.inr t =>
      ⟨a.n + Fintype.card a.A + Fintype.equivFin a.T t, by
        have := (Fintype.equivFin a.T t).2; unfold nW at hW; omega⟩

lemma wireEmb_injective (W : ℕ) (hW : nW a ≤ W) : Function.Injective (wireEmb a W hW) := by
  intro u u' h
  rcases u with (k | x) | t <;> rcases u' with (k' | x') | t' <;>
    simp only [wireEmb, Fin.mk.injEq] at h
  · exact congrArg _ (congrArg _ (Fin.ext h))
  · have := k.2; omega
  · have := k.2; omega
  · have := k'.2; omega
  · exact congrArg _ (congrArg _ ((Fintype.equivFin a.A).injective (Fin.ext (by omega))))
  · have := (Fintype.equivFin a.A x).2; omega
  · have := k'.2; omega
  · have := (Fintype.equivFin a.A x').2; omega
  · exact congrArg _ ((Fintype.equivFin a.T).injective (Fin.ext (by omega)))

lemma wireEmb_data (W : ℕ) (hW : nW a ≤ W) (k : Fin a.n) :
    ((wireEmb a W hW (Sum.inl (Sum.inl k)) : Fin W) : ℕ) = k := rfl

lemma wireEmb_ge (W : ℕ) (hW : nW a ≤ W) (u : (Fin a.n ⊕ a.A) ⊕ a.T)
    (hu : ∀ k, u ≠ Sum.inl (Sum.inl k)) : a.n ≤ (wireEmb a W hW u : ℕ) := by
  rcases u with (k | x) | t
  · exact absurd rfl (hu k)
  · simp [wireEmb]
  · simp only [wireEmb]; omega

end Circuit

/-- The canonical output value: `x` in binary on the first `n` wires, `v` elsewhere. -/
def outBits (W n : ℕ) (v : Fin W → Bool) (x : ℕ) : Bits (Fin W) :=
  fun w => if (w : ℕ) < n then Nat.testBit x w else v w

/-- The canonical input value: `j` in binary on the first `n` wires, `0` elsewhere. -/
def inBitsW (W n : ℕ) (j : ℕ) : Bits (Fin W) :=
  fun w => if (w : ℕ) < n then Nat.testBit j w else false

/-- The compressed matrix of a relabelled path between canonical values. -/
noncomputable def evalD (N W n : ℕ) (p : List (Step (Fin W))) (v : Fin W → Bool) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun x j => evalPath p (outBits W n v x) (inBitsW W n j)

namespace Circuit

variable {N : ℕ} (a : AdaptiveCircuit N)

/-- The relabelled refined outcome. -/
noncomputable def outV (W : ℕ) (hW : nW a ≤ W) (v : Bits (a.A ⊕ a.T)) : Fin W → Bool :=
  Function.extend (wireEmb a W hW)
    (Sum.elim (Sum.elim (fun _ => false) (v ∘ Sum.inl)) (v ∘ Sum.inr)) fun _ => false

lemma extend_data_aux (W : ℕ) (hW : nW a ≤ W) (f : Bits ((Fin a.n ⊕ a.A) ⊕ a.T))
    (g : Fin W → Bool) (hg : ∀ w : Fin W, (w : ℕ) < a.n → ∀ k : Fin a.n, (k : ℕ) = w →
      g w = f (Sum.inl (Sum.inl k)))
    (hg' : ∀ w : Fin W, ¬ (w : ℕ) < a.n → g w = Function.extend (wireEmb a W hW)
      (Sum.elim (Sum.elim (fun _ => false) (f ∘ Sum.inl ∘ Sum.inr)) (f ∘ Sum.inr))
      (fun _ => false) w) :
    Function.extend (wireEmb a W hW) f (fun _ => false) = g := by
  have hinj := wireEmb_injective a W hW
  funext w
  by_cases hw : (w : ℕ) < a.n
  · have hw' : w = wireEmb a W hW (Sum.inl (Sum.inl ⟨w, hw⟩)) := Fin.ext rfl
    conv_lhs => rw [hw']
    rw [hinj.extend_apply]
    exact (hg w hw ⟨w, hw⟩ rfl).symm
  · rw [hg' w hw]
    by_cases hr : ∃ u, wireEmb a W hW u = w
    · obtain ⟨u, rfl⟩ := hr
      rw [hinj.extend_apply, hinj.extend_apply]
      rcases u with (k | x) | t
      · exact absurd (by simp [wireEmb_data]) hw
      · rfl
      · rfl
    · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr]

lemma extend_joinBits (W : ℕ) (hW : nW a ≤ W) (v : Bits (a.A ⊕ a.T)) (x : Fin N) :
    Function.extend (wireEmb a W hW) (a.joinBits (binEnc a.n x) v) (fun _ => false) =
      outBits W a.n (outV a W hW v) x := by
  apply extend_data_aux
  · intro w hw k hk
    simp only [outBits, if_pos hw, AdaptiveCircuit.joinBits, Sum.elim_inl, binEnc]
    rw [hk]
  · intro w hw
    simp only [outBits, if_neg hw, outV]
    rfl

lemma extend_inBits (W : ℕ) (hW : nW a ≤ W) (j : Fin N) :
    Function.extend (wireEmb a W hW) (inBits a j) (fun _ => false) = inBitsW W a.n j := by
  apply extend_data_aux
  · intro w hw k hk
    simp only [inBitsW, if_pos hw, inBits, Sum.elim_inl, binEnc]
    rw [hk]
  · intro w hw
    simp only [inBitsW, if_neg hw]
    have h1 : (Sum.elim (Sum.elim (fun _ => false) ((inBits a j) ∘ Sum.inl ∘ Sum.inr))
        ((inBits a j) ∘ Sum.inr) : Bits ((Fin a.n ⊕ a.A) ⊕ a.T)) = fun _ => false := by
      funext u; rcases u with (k | x) | t <;> rfl
    rw [h1]
    by_cases hr : ∃ u, wireEmb a W hW u = w
    · obtain ⟨u, rfl⟩ := hr
      rw [(wireEmb_injective a W hW).extend_apply]
    · rw [Function.extend_apply' _ _ _ hr]

/-- **A compressed branch is a canonical entry of a relabelled path map.** -/
theorem compressK_branch_eq (W : ℕ) (hW : nW a ≤ W) (i : Fin a.circ.recs.length)
    (v : Bits (a.A ⊕ a.T)) :
    compressK (a.branch i v) =
      evalD N W a.n ((pathOf a i).map (Step.map (wireEmb a W hW))) (outV a W hW v) := by
  ext x j
  rw [compressK, Matrix.of_apply, branch_eq_evalPath,
    evalPath_entry_map (wireEmb_injective a W hW), extend_joinBits, extend_inBits]
  rfl

end Circuit

/-! ### Finitely many descriptions -/

namespace Step

/-- An injective code of the steps on `Fin W`. -/
def code {W : ℕ} : Step (Fin W) → Fin 12 × Fin W × Fin W × Fin W
  | gate (Gate.h i) => (0, i, i, i)
  | gate (Gate.x i) => (1, i, i, i)
  | gate (Gate.z i) => (2, i, i, i)
  | gate (Gate.s i) => (3, i, i, i)
  | gate (Gate.sdg i) => (4, i, i, i)
  | gate (Gate.cnot c t) => (5, c, t, t)
  | gate (Gate.cz a b) => (6, a, b, b)
  | gate (Gate.t i) => (7, i, i, i)
  | gate (Gate.tdg i) => (8, i, i, i)
  | gate (Gate.toffoli c₁ c₂ t) => (9, c₁, c₂, t)
  | meas i false => (10, i, i, i)
  | meas i true => (11, i, i, i)

lemma code_injective {W : ℕ} : Function.Injective (@code W) := by
  intro s s' h
  rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨_, (_ | _)⟩ <;>
    rcases s' with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨_, (_ | _)⟩ <;>
    simp_all [code]

noncomputable instance instFintype (W : ℕ) : Fintype (Step (Fin W)) :=
  Fintype.ofInjective code code_injective

lemma card_le (W : ℕ) : Fintype.card (Step (Fin W)) ≤ 12 * W ^ 3 := by
  have := Fintype.card_le_of_injective (@code W) code_injective
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  calc Fintype.card (Step (Fin W)) ≤ 12 * (W * (W * W)) := this
    _ = 12 * W ^ 3 := by ring

end Step

/-- Lists of at most `G` elements, as functions on an initial segment. -/
abbrev BList (α : Type) (G : ℕ) := Σ k : Fin (G + 1), Fin k → α

/-- The list of a bounded list. -/
def BList.toList {α : Type} {G : ℕ} (l : BList α G) : List α := List.ofFn l.2

lemma BList.exists_of_length_le {α : Type} {G : ℕ} (p : List α) (hp : p.length ≤ G) :
    ∃ l : BList α G, l.toList = p :=
  ⟨⟨⟨p.length, by omega⟩, fun i => p.get i⟩, List.ofFn_get p⟩

lemma BList.card_le {α : Type} [Fintype α] {G : ℕ} (hα : 1 ≤ Fintype.card α) :
    Fintype.card (BList α G) ≤ (G + 1) * Fintype.card α ^ G := by
  rw [Fintype.card_sigma]
  calc ∑ k : Fin (G + 1), Fintype.card (Fin k → α)
      ≤ ∑ _k : Fin (G + 1), Fintype.card α ^ G := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Fintype.card_fun, Fintype.card_fin]
        exact Nat.pow_le_pow_right hα (by omega)
    _ = (G + 1) * Fintype.card α ^ G := by simp

/-- **Descriptions of compressed branches**: the number of data wires, a path of at most `G`
steps on `Fin W`, and the refined outcome. -/
abbrev DescG (W G : ℕ) := Fin (W + 1) × BList (Step (Fin W)) G × (Fin W → Bool)

/-- The compressed matrix of a description. -/
noncomputable def DescG.eval (N : ℕ) {W G : ℕ} (d : DescG W G) : Matrix (Fin N) (Fin N) ℂ :=
  evalD N W d.1 d.2.1.toList d.2.2

theorem card_descG_le (W G : ℕ) (hW : 1 ≤ W) :
    Fintype.card (DescG W G) ≤ (W + 1) * ((G + 1) * (12 * W ^ 3) ^ G) * 2 ^ W := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← mul_assoc]
  have hα : 1 ≤ Fintype.card (Step (Fin W)) := by
    have : Nonempty (Step (Fin W)) := ⟨Step.meas ⟨0, by omega⟩ false⟩
    exact Fintype.card_pos
  have h1 := BList.card_le (G := G) hα
  have h2 : Fintype.card (Step (Fin W)) ^ G ≤ (12 * W ^ 3) ^ G :=
    Nat.pow_le_pow_left (Step.card_le W) G
  calc (W + 1) * Fintype.card (BList (Step (Fin W)) G) * 2 ^ W
      ≤ (W + 1) * ((G + 1) * Fintype.card (Step (Fin W)) ^ G) * 2 ^ W := by gcongr
    _ ≤ (W + 1) * ((G + 1) * (12 * W ^ 3) ^ G) * 2 ^ W := by gcongr

/-- **Every compressed branch of a small circuit has a description.** If a circuit has at most `G`
operations on each record and at most `W` wires, each compressed branch is the evaluation of a
description in `DescG W G`. -/
theorem exists_descG {N : ℕ} (a : AdaptiveCircuit N) {W G : ℕ} (hW : Circuit.nW a ≤ W)
    (hG : a.circ.opCount ≤ G) (i : Fin a.circ.recs.length) (v : Bits (a.A ⊕ a.T)) :
    ∃ d : DescG W G, compressK (a.branch i v) = d.eval N := by
  have hlen : ((Circuit.pathOf a i).map (Step.map (Circuit.wireEmb a W hW))).length ≤ G := by
    rw [List.length_map]
    exact (length_le_opCount a.circ _ (Circuit.pathOf_mem a i)).trans hG
  obtain ⟨l, hl⟩ := BList.exists_of_length_le _ hlen
  have hn : a.n < W + 1 := by unfold Circuit.nW at hW; omega
  refine ⟨(⟨a.n, hn⟩, l, Circuit.outV a W hW v), ?_⟩
  rw [Circuit.compressK_branch_eq a W hW i v, DescG.eval, hl]

end Lower

end Graded
