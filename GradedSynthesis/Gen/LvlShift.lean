import GradedSynthesis.Gen.LvlNode
import GradedSynthesis.Gen.BasicCtrl
import GradedSynthesis.Level.PShift

/-!
# Counted generation of the selected shift and of the elementary calls of a colour (Section 7)

Generators on wire numbers (`Gen/Reg.lean`) for the classical gate lists of `Level/PShift.lean`
and `Level/PCounts.lean`; the wires of a colour operation are numbered by a counted family `wR`
on their ranks (`Gen/LvlLay.lean`).

* `Level.CWg.shGR`: the gates `CWg.shG k δ` of the selected grade-one shift (a Toffoli from the
  selecting wire `rmC k` and the grade into the group bit `i` of `p`, for every `i` with `δ i`);
  the slot circuit `CWg.colourSG` is `shG`, then the elementary colour circuit `colourGE`, then
  `shG` again.
* `Level.colSelR`: the selected colour `colSelG t t' k x` (`t'` where the selecting bit is set),
  as a counted bit family.
* `Level.CWg.legalListR`: the legalisation of a gate list (`Gate.legal` on every gate, `legalR`;
  `Circ.legal (Circ.ofList l) = Circ.ofList (l.flatMap Gate.legal)`), and `preLegalR`,
  `postLegalR`: the gate lists of the elementary call `CWg.callDE ro ad c t d` around the placed
  call `c.circ.map (callG ro ad d)`, i.e. `(preC t d).flatMap Gate.legal` and
  `(postC t d).flatMap Gate.legal`. The elementary colour circuit `CWg.colourGE` runs the three
  elementary calls `d = 0, 1, 2` in turn.
-/

namespace Graded

namespace Gen

open Exec

namespace Level

/-- **The counted selected colour** (`Level.colSelG t t' k x`): bit `i` of `t'` if the selecting
bit `b = x k` is set, of `t` otherwise. -/
def colSelR (b : Bool) (tR t'R : ℕ → Cnt Bool) (i : ℕ) : Cnt Bool := if b then t'R i else tR i

lemma colSelR_val {X : Type} {h : ℕ} (t t' : Fin h → Bool) (k : X) (x : Bits X)
    (tR t'R : ℕ → Cnt Bool) (ht : ∀ i : Fin h, (tR i).val = t i)
    (ht' : ∀ i : Fin h, (t'R i).val = t' i) (i : Fin h) :
    (colSelR (x k) tR t'R i).val = Graded.Level.colSelG t t' k x i := by
  unfold colSelR Graded.Level.colSelG
  cases x k
  · simp [ht]
  · simp [ht']

lemma colSelR_cost_le (b : Bool) (tR t'R : ℕ → Cnt Bool) (i : ℕ) {ct : ℕ} (ht : (tR i).cost ≤ ct)
    (ht' : (t'R i).cost ≤ ct) : (colSelR b tR t'R i).cost ≤ ct := by
  unfold colSelR
  cases b <;> simpa

namespace CWg

section Shift

variable (O : CWgO) (wR : ℕ → Cnt ℕ)

/-- **The counted gates of the selected grade-one shift** (`CWg.shG k δ`): the selecting wire of
rank `kr` in `Ro ⊕ Fin 2`, the grade, and the group bits `i < h` of `p` with `δR i`. -/
def shGR (kr : ℕ) (δR : ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) := do
  let a ← numC wR (rmCR O kr)
  let g ← numC wR (gCR O)
  let is ← Gen.rangeC O.h
  let js ← filterC δR is
  mapC (fun i => do
    let p ← numC wR (pCR O i)
    pure (Gate.toffoli a g p)) js

theorem shGR_val (Ro : Type) [Rk Ro] (h j : ℕ) (CW CD Sc : Type) [Rk CW] [Rk CD] [Rk Sc]
    (nb wr n1 n2 n3 : ℕ) (f : Graded.Level.CWg Ro h j CW CD Sc nb wr n1 n2 n3 → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) (k : Ro ⊕ Fin 2) (δ : Fin h → Bool)
    (δR : ℕ → Cnt Bool) (hδ : ∀ i : Fin h, (δR i).val = δ i) :
    (shGR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 n2 n3)) wR (Rk.rk k) δR).val =
      (Graded.Level.CWg.shG Ro h j CW CD Sc nb wr n1 n2 n3 k δ).map (Gate.map f) := by
  have ea : (numC wR (rmCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 n2 n3)) (Rk.rk k))).val =
      f (Graded.Level.CWg.rmC Ro h j CW CD Sc nb wr n1 n2 n3 k) :=
    numC_val hw (rmCR_val Ro h j CW CD Sc nb wr n1 n2 n3 k)
  have eg : (numC wR (gCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 n2 n3)))).val =
      f (Graded.Level.CWg.gC Ro h j CW CD Sc nb wr n1 n2 n3) :=
    numC_val hw (gCR_val Ro h j CW CD Sc nb wr n1 n2 n3)
  have eh : (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 n2 n3)).h = h := rfl
  simp only [shGR, val_bind, filterC_val, mapC_val, rangeC_val', val_pure, ea, eg, eh]
  rw [filter_range_eq _ (fun i => δ i) hδ, Graded.Level.CWg.shG, List.map_map, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  have ep : (numC wR (pCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 n2 n3)) i)).val =
      f (Graded.Level.CWg.pC Ro h j CW CD Sc nb wr n1 n2 n3 (.inl i)) :=
    numC_val hw (pCR_val Ro h j CW CD Sc nb wr n1 n2 n3 (.inl i))
  simp only [Function.comp_apply, ep]
  rfl

lemma length_shGR_le (kr : ℕ) (δR : ℕ → Cnt Bool) : (shGR O wR kr δR).val.length ≤ O.h := by
  simp only [shGR, val_bind, mapC_val, List.length_map, filterC_val, rangeC_val']
  exact (List.length_filter_le _ _).trans (by simp)

/-- The cost of the selected shift: the two fixed wires, the counter, the filter and the group
bits of `p`. -/
theorem shGR_cost_le {Z : ℕ} {P : CWgN} {cw cd : ℕ} (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z)
    (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) (kr : ℕ) (hk : kr < P.nRo + 2)
    (δR : ℕ → Cnt Bool) (hδ : ∀ i, i < P.h → (δR i).cost ≤ cd) :
    (shGR O wR kr δR).cost ≤ 3 * cB Z + 2 * cw + P.h * (2 * cB Z + cd + cw + 2) := by
  have eh : O.h = P.h := by subst hO; rfl
  have hhZ : P.h < 2 ^ Z := by
    simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP; omega
  simp only [shGR, cost_bind, eh]
  have c1 := numC_cost_le' hwc (rmCR_cost_le hO hP kr hk) (rmCR_lt hO kr hk)
  have c2 := numC_cost_le' hwc (k := 0) (by simp [gCR]) (gCR_lt hO)
  have c3 := rangeC_cost_le' hhZ
  have c4 := filterC_cost_le δR (Gen.rangeC P.h).val (B := cd) fun i hi => by
    rw [rangeC_val', List.mem_range] at hi
    exact hδ i hi
  have hmem : ∀ i ∈ (filterC δR (Gen.rangeC P.h).val).val, i < P.h := by
    intro i hi
    rw [filterC_val, rangeC_val'] at hi
    exact List.mem_range.1 (List.mem_of_mem_filter hi)
  have hlen : (filterC δR (Gen.rangeC P.h).val).val.length ≤ P.h := by
    rw [filterC_val, rangeC_val']
    exact (List.length_filter_le _ _).trans (by simp)
  have c5 := mapC_cost_le (fun i => do
    let p ← numC wR (pCR O i)
    pure (Gate.toffoli (numC wR (rmCR O kr)).val (numC wR (gCR O)).val p))
    (filterC δR (Gen.rangeC P.h).val).val (B := cB Z + cw) fun i hi => by
      simp only [cost_bind, cost_pure, add_zero]
      have hi' := hmem i hi
      exact numC_cost_le' hwc (pCR_cost_le hO hP i (by omega)) (pCR_lt hO i (by omega))
  rw [rangeC_val', List.length_range] at c4
  have m1 : (filterC δR (Gen.rangeC P.h).val).val.length * (cB Z + cw + 1) ≤
      P.h * (cB Z + cw + 1) := Nat.mul_le_mul_right _ hlen
  have e : P.h * (2 * cB Z + cd + cw + 2) = P.h * cB Z + P.h * (cd + 1) + P.h * (cB Z + cw + 1) :=
    by ring
  rw [rangeC_val'] at c5 m1 ⊢
  omega

end Shift

/-! ### The elementary calls -/

section Legal

/-- **The counted legalisation of a gate list**: `Gate.legal` on every gate (`legalR`). -/
def legalListR (l : List (Gate ℕ)) : Cnt (List (Gate ℕ)) := flatMapC legalR l

theorem legalListR_val {ι : Type} [DecidableEq ι] (f : ι → ℕ) (hf : Function.Injective f)
    (l : List (Gate ι)) :
    (legalListR (l.map (Gate.map f))).val = (l.flatMap Gate.legal).map (Gate.map f) := by
  simp only [legalListR, flatMapC_val, List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun g _ => legalR_val f hf g

lemma length_legalListR_le (l : List (Gate ℕ)) : (legalListR l).val.length ≤ 3 * l.length := by
  rw [legalListR, length_flatMapC_val]
  have := List.sum_le_card_nsmul (l.map fun g => (legalR g).val.length) 3 (fun x hx => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
    exact length_legalR_le g)
  simp only [List.length_map, smul_eq_mul] at this
  omega

theorem legalListR_cost_le {Z : ℕ} (l : List (Gate ℕ)) (hl : ∀ g ∈ l, ∀ v ∈ g.wires, v < 2 ^ Z) :
    (legalListR l).cost ≤ l.length * (3 * cB Z + 7) :=
  flatMapC_cost_le _ l fun g hg => by
    have := legalR_cost_le g (hl g hg)
    have := length_legalR_le g
    omega

variable (O : CWgO) (wR : ℕ → Cnt ℕ)

/-- **The counted gates of the elementary call `d` before its placed call** (`CWg.callDE`): the
legalised gates `preC t d`. -/
def preLegalR (tR : ℕ → Cnt Bool) (d : ℕ) : Cnt (List (Gate ℕ)) := do
  let l ← preCR O wR tR d
  legalListR l

/-- **The counted gates of the elementary call `d` after its placed call** (`CWg.callDE`): the
legalised gates `postC t d`. -/
def postLegalR (tR : ℕ → Cnt Bool) (d : ℕ) : Cnt (List (Gate ℕ)) := do
  let l ← postCR O wR tR d
  legalListR l

variable (Ro : Type) [Rk Ro] (h j : ℕ) (CW CD Sc : Type) [Rk CW] [Rk CD] [Rk Sc] (nb wr : ℕ)

theorem preLegalR_val [Fintype CW] [DecidableEq CW]
    [DecidableEq (Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW))]
    (f : Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW) → ℕ)
    (hf : Function.Injective f) (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v)
    (t : Fin h → Bool) (tR : ℕ → Cnt Bool) (ht : ∀ i : Fin h, (tR i).val = t i) (d : Fin 3) :
    (preLegalR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW))) wR
      tR d).val =
      ((Graded.Level.CWg.preC Ro h j CW CD Sc nb wr t d).flatMap Gate.legal).map (Gate.map f) := by
  simp only [preLegalR, val_bind, preCR_val Ro h j CW CD Sc nb wr f wR hw t tR ht d]
  exact legalListR_val f hf _

theorem postLegalR_val [Fintype CW] [DecidableEq CW]
    [DecidableEq (Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW))]
    (f : Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW) → ℕ)
    (hf : Function.Injective f) (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v)
    (t : Fin h → Bool) (tR : ℕ → Cnt Bool) (ht : ∀ i : Fin h, (tR i).val = t i) (d : Fin 3) :
    (postLegalR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW)))
      wR tR d).val =
      ((Graded.Level.CWg.postC Ro h j CW CD Sc nb wr t d).flatMap Gate.legal).map
        (Gate.map f) := by
  simp only [postLegalR, val_bind, postCR_val Ro h j CW CD Sc nb wr f wR hw t tR ht d]
  exact legalListR_val f hf _

/-- The wires of the generated gate lists are values of the numbering. -/
lemma wires_mem_of_map {ι : Type} (f : ι → ℕ) (l : List (Gate ι)) (Z : ℕ)
    (hf : ∀ v, f v < 2 ^ Z) : ∀ g ∈ l.map (Gate.map f), ∀ v ∈ g.wires, v < 2 ^ Z := by
  intro g hg v hv
  obtain ⟨g₀, -, rfl⟩ := List.mem_map.1 hg
  have : (g₀.map f).wires = g₀.wires.map f := by cases g₀ <;> rfl
  rw [this] at hv
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
  exact hf w

/-- **The cost of the legalised gates before the call `d`**: the gates `preC t d` (with the cost
bound of `preCR_cost_le`), legalised at `3 cB Z + 7` per gate, for a numbering with values below
`2^Z`. -/
theorem preLegalR_cost_le [Fintype CW] [DecidableEq CW] {Z : ℕ} (wR : ℕ → Cnt ℕ)
    (hwv : ∀ r, (wR r).val < 2 ^ Z) (tR : ℕ → Cnt Bool) (d : Fin 3) :
    (preLegalR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW))) wR
      tR d).cost ≤
      (preCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW))) wR
        tR d).cost +
      (preCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW))) wR
        tR d).val.length * (3 * cB Z + 7) := by
  simp only [preLegalR, cost_bind]
  have hv := preCR_val Ro h j CW CD Sc nb wr (fun v => (wR (Rk.rk v)).val) wR (fun _ => rfl)
    (fun i => (tR i).val) tR (fun _ => rfl) d
  have := legalListR_cost_le (Z := Z) (preCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h)
    (Graded.Level.nWg h j CW))) wR tR d).val
    (by rw [hv]; exact wires_mem_of_map _ _ Z fun v => hwv _)
  omega

/-- **The cost of the legalised gates after the call `d`.** -/
theorem postLegalR_cost_le [Fintype CW] [DecidableEq CW] {Z : ℕ} (wR : ℕ → Cnt ℕ)
    (hwv : ∀ r, (wR r).val < 2 ^ Z) (tR : ℕ → Cnt Bool) (d : Fin 3) :
    (postLegalR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW)))
      wR tR d).cost ≤
      (postCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW))) wR
        tR d).cost +
      (postCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW))) wR
        tR d).val.length * (3 * cB Z + 7) := by
  simp only [postLegalR, cost_bind]
  have hv := postCR_val Ro h j CW CD Sc nb wr (fun v => (wR (Rk.rk v)).val) wR (fun _ => rfl)
    (fun i => (tR i).val) tR (fun _ => rfl) d
  have := legalListR_cost_le (Z := Z) (postCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23
    (2 * h) (Graded.Level.nWg h j CW))) wR tR d).val
    (by rw [hv]; exact wires_mem_of_map _ _ Z fun v => hwv _)
  omega

end Legal

end CWg

end Level

end Gen

end Graded
