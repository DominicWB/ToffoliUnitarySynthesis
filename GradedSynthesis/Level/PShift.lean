import GradedSynthesis.Level.PCounts
import GradedSynthesis.Colour.Shift

/-!
# One physical colour for a colour selected by the read-only region, with an abstract call

A time slot of the timestamped product (Section 4.4) executes colour `t = cs[i]`
forward and colour `t' = cs[i.rev]` in the adjoint. The slot circuit `colourSG` keeps one
physical colour `t`: the controlled grade-one shift by `t ⊕ t'` (one Toffoli per set bit, from
the selecting wire `k` and the grade into a group bit of `p`), the elementary colour circuit
`colourGE` of physical colour `t`, and the shift again. The selecting wire `k : Ro ⊕ Fin 2` is a
bit of the read-only region or a mode wire of the colour; with `k = Sum.inr 0`, the direction of
the colour itself, the slot applies the colour operation of `t` forward and of `t'` in the adjoint
(`colSelG_dir`), the calls reading the direction through their read-only region (`ro`).

* `colTdG Uf col`: the colour operation of the colour `col x` selected by the read-only value and
  the modes `x`; `CWg.colT_shift`: the colour operation of physical colour `t` with the family read
  as the compact table of colour `col x` (`Colour.fromT`), conjugated by the selected grade-one
  shift by `t ⊕ col x`, is `colTdG` (`Colour.execOp_pieceW4_shift`).
* `tableG e col Vf`: the compact table of the selected colour, for an inner label identified
  with the compact address by `e`; `famG_tableG`: its family is `fromT (Vf λ) (col λ)` at the
  call's read-only value `λ = x ∘ ro`.
* `colourSG_records`: for every call whose family is the compact table of the selected colour
  `colSelG t t' k x`, placed by any injective `φ`, the slot applies `colTdG` with the records and
  weights of the colour circuit; the shifts make no measurement. `colourSG_records_table`: the
  same for a call implementing `tableG`, the selecting bit `kc` of the call's read-only region
  being placed anywhere by `ro` (for instance on the direction of the colour).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Level

open Prog Node Logical Colour Supply Parity

section Defs

variable (Ro : Type) [Fintype Ro] [DecidableEq Ro] (h j : ℕ) (CW CD Sc : Type) [Fintype CW]
  [DecidableEq CW] [Rk CW] [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] (nb wr : ℕ)

/-- **The colour operation with a selected colour**: the piece of colour `col x` of the family
`Uf x` (`x` the read-only value and the modes) in the mode of the direction and the enable, at
the scale of the selector, selected coherently over the read-only region, the selector and the
mode wires. -/
noncomputable def colTdG (Uf : Bits (Ro ⊕ Fin 2) → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (col : Bits (Ro ⊕ Fin 2) → Fin h → Bool) :
    Op (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)) :=
  liftOp Sum.inl (selOpG fun c : Bits (Ro ⊕ (Fin 4 ⊕ Fin 2)) =>
    execOp (pieceW4 (Uf (rmS c)) (col (rmS c)) (σOf (c ∘ Sum.inr ∘ Sum.inl)))
      (c (.inr (.inr 0))) (c (.inr (.inr 1))))

end Defs

/-- The colour selected by bit `k`: `t'` when it is set, `t` otherwise. -/
def colSelG {X : Type} {h : ℕ} (t t' : Fin h → Bool) (k : X) (x : Bits X) : Fin h → Bool :=
  if x k then t' else t

/-- **Selected by the direction**: with `k` the direction of the colour, the selected colour is
`t` forward and `t'` in the adjoint. -/
lemma colSelG_dir {Ro : Type} {h : ℕ} (t t' : Fin h → Bool) (x : Bits (Ro ⊕ Fin 2)) :
    colSelG t t' (Sum.inr 0) x = if x (Sum.inr 0) then t' else t := rfl

/-- A bit of the read-only region of a call, placed by `ro`, selects the same colour. -/
lemma colSelG_comp {X Y : Type} {h : ℕ} (t t' : Fin h → Bool) (ro : X ↪ Y) (k : X)
    (x : Bits Y) : colSelG t t' k (x ∘ ro) = colSelG t t' (ro k) x := rfl

lemma gx_colSelG {X : Type} {h : ℕ} (t t' : Fin h → Bool) (k : X) :
    (fun x => gx t (colSelG t t' k x)) = fun x => if x k then gx t t' else fun _ => false := by
  funext x
  unfold colSelG
  split_ifs
  · rfl
  · funext i; simp [gx]

/-- **The compact table of a selected colour**: at the read-only value `λ` of the call and the
inner label read as the compact address `(p, v)` through `e`, the logical operator of `λ` at the
pair `(p, nbr (col λ) p v)`. -/
def tableG {Rc : Type} {h j Li : ℕ} {X : Type} (e : Fin Li ≃ LeafCall.AdG h j)
    (col : Bits Rc → Fin h → Bool) (Vf : Bits Rc → Bits (FW h j) → Bits (FW h j) → X)
    (x : Bits (Rc ⊕ Fin Li)) : X :=
  Vf (x ∘ Sum.inl) ((fun a => x (.inr (e.symm a))) ∘ Sum.inl)
    (nbr (col (x ∘ Sum.inl)) ((fun a => x (.inr (e.symm a))) ∘ Sum.inl)
      ((fun a => x (.inr (e.symm a))) ∘ Sum.inr))

/-- **The family of the compact table** is the logical family read at `(p, nbr (col λ) p r_intra)`,
`λ = x ∘ ro` the call's read-only value. -/
lemma famG_tableG {Ro Rc : Type} {h j Li : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Rk CW]
    [Fintype CD] [DecidableEq CD] (ro : Rc ↪ Ro ⊕ Fin 2) (e : Fin Li ≃ LeafCall.AdG h j)
    (col : Bits Rc → Fin h → Bool) (Vf : Bits Rc → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) :
    famG ro e.toEmbedding (tableG e col Vf) = fun x => fromT (Vf (x ∘ ro)) (col (x ∘ ro)) := by
  funext x p r
  have ha : (fun a => Sum.elim (x ∘ ro) (adrG e.toEmbedding p r) (.inr (e.symm a))) =
      addrC p r := by
    funext a
    simp [adrG]
  simp only [famG, tableG, fromT]
  rw [ha]
  rfl

namespace CWg

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {CW CD Sc : Type} [Fintype CW]
  [DecidableEq CW] [Rk CW] [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ}

/-! ### The selected grade-one shift -/

section ShC

variable (Ro h j CW CD Sc nb wr) in
/-- **The selected grade-one shift** on a colour's wires: at the read-only value and modes `x`,
the shift by `δf x` of the node's data. -/
noncomputable def shC (n1 n2 n3 : ℕ) (δf : Bits (Ro ⊕ Fin 2) → Fin h → Bool) :
    Op (CWg Ro h j CW CD Sc nb wr n1 n2 n3) :=
  liftOp Sum.inl (selOpG fun c : Bits (Ro ⊕ (Fin 4 ⊕ Fin 2)) =>
    (shN (δf (rmS c)) : Op (WN h j CW ⊕ DQ h j CD)))

/-- With a constant colour the selected colour operation is `colTG`. -/
lemma colTdG_const (Uf : Bits (Ro ⊕ Fin 2) → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (t : Fin h → Bool) :
    colTdG Ro h j CW CD Sc nb wr Uf (fun _ => t) = colTG Ro h j CW CD Sc nb wr Uf t := rfl

/-- **One physical colour for a selected logical colour.** The colour operation of physical
colour `t` with the family of colour `col x` read as the compact table reads it (`fromT`),
conjugated by the selected grade-one shift by `t ⊕ col x`, is the colour operation of colour
`col x`, for every read-only value, selector, direction and enable. -/
theorem colT_shift (Uf : Bits (Ro ⊕ Fin 2) → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (t : Fin h → Bool) (col : Bits (Ro ⊕ Fin 2) → Fin h → Bool) :
    shC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (fun lb => gx t (col lb)) *
        colTG Ro h j CW CD Sc nb wr (fun lb => fromT (Uf lb) (col lb)) t *
        shC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (fun lb => gx t (col lb)) =
      colTdG Ro h j CW CD Sc nb wr Uf col := by
  unfold shC colTG colTdG
  rw [← liftOp_mul Sum.inl_injective, ← liftOp_mul Sum.inl_injective, selOpG_mul, selOpG_mul]
  congr 1
  exact congrArg selOpG (funext fun c =>
    execOp_pieceW4_shift (Uf (rmS c)) t (col (rmS c)) _ _ _)

end ShC

/-! ### The gates of the selected shift -/

section ShiftGates

variable (Ro h j CW CD Sc nb wr) in
/-- **The gates of the selected grade-one shift**: for each group bit `i` with `δ i`, a Toffoli
from the selecting wire `rmC k` (a bit of the read-only region or a mode wire of the colour) and
the grade into the group bit `i` of `p`. -/
def shG (n1 n2 n3 : ℕ) (k : Ro ⊕ Fin 2) (δ : Fin h → Bool) :
    List (Gate (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) :=
  ((List.finRange h).filter fun i => δ i).map fun i =>
    Gate.toffoli (rmC Ro h j CW CD Sc nb wr n1 n2 n3 k) (gC Ro h j CW CD Sc nb wr n1 n2 n3)
      (pC Ro h j CW CD Sc nb wr n1 n2 n3 (.inl i))

variable {n1 n2 n3 : ℕ}

lemma pC_ne_rmC (i : Fin h) (x : Ro ⊕ Fin 2) :
    pC Ro h j CW CD Sc nb wr n1 n2 n3 (.inl i) ≠ rmC Ro h j CW CD Sc nb wr n1 n2 n3 x := by
  rcases x with x | x <;> simp [pC, rmC, labC, mdC, nodC]

lemma shG_classical (k : Ro ⊕ Fin 2) (δ : Fin h → Bool) :
    ∀ g ∈ shG Ro h j CW CD Sc nb wr n1 n2 n3 k δ, Circ.Classical g := by
  intro g hg
  simp only [shG, List.mem_map] at hg
  obtain ⟨i, -, rfl⟩ := hg
  trivial

lemma listFn_shG (k : Ro ⊕ Fin 2) (δ : Fin h → Bool)
    (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) (v : CWg Ro h j CW CD Sc nb wr n1 n2 n3) :
    Circ.listFn (shG Ro h j CW CD Sc nb wr n1 n2 n3 k δ) z v =
      if (∃ i, δ i = true ∧ pC Ro h j CW CD Sc nb wr n1 n2 n3 (.inl i) = v) ∧
          z (rmC Ro h j CW CD Sc nb wr n1 n2 n3 k) = true ∧
          z (gC Ro h j CW CD Sc nb wr n1 n2 n3) = true
        then !(z v) else z v := by
  have hr : Function.Injective fun i : Fin h => pC Ro h j CW CD Sc nb wr n1 n2 n3 (.inl i) := by
    intro a b hab; simpa [pC, nodC] using hab
  rw [shG, listFn_tofList _ _ (fun i => pC Ro h j CW CD Sc nb wr n1 n2 n3 (.inl i)) hr
    (fun i => pC_ne_rmC i k) (fun i => by simp [pC, gC, nodC])
    _ ((List.nodup_finRange h).filter _)]
  congr 2
  apply propext
  simp only [List.mem_filter, List.mem_finRange, true_and]

lemma shN_eq (δ : Fin h → Bool) :
    (shN δ : Op (WN h j CW ⊕ DQ h j CD)) =
      liftOp Sum.inr (mono (shD δ) (fun _ => 1) : Op (DQ h j CD)) := by
  unfold shN shA
  rw [mono_shPQ, ← liftOp_comp Sum.inr_injective Sum.inr_injective,
    ← liftOp_comp (Sum.inr_injective.comp Sum.inr_injective) Sum.inr_injective,
    ← liftOp_comp eP.injective
      ((Sum.inr_injective.comp Sum.inr_injective).comp Sum.inr_injective)]
  rfl

/-- **The gates implement the selected shift** by `δ` where the selecting bit `k` is set. -/
theorem listOp_shG (k : Ro ⊕ Fin 2) (δ : Fin h → Bool) :
    Circ.listOp (shG Ro h j CW CD Sc nb wr n1 n2 n3 k δ) =
      shC Ro h j CW CD Sc nb wr n1 n2 n3 (fun x => if x k then δ else fun _ => false) := by
  rw [Circ.listOp_classical _ (shG_classical k δ)]
  unfold shC
  simp only [shN_eq, liftOp_mono Sum.inr_injective]
  rw [selOpG_mono_fn, liftOp_mono Sum.inl_injective]
  congr 1
  funext z
  funext v
  rw [listFn_shG]
  rcases v with ((a | a) | (w | d)) | v
  · rw [extS_inl_inl]
    simp [pC, nodC]
  · rw [extS_inl_inl]
    simp [pC, nodC]
  · rw [extS_inl_inl]
    simp [pC, nodC]
  · rw [extS_inl_inl]
    show _ = Function.extend Sum.inr (shD _ ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inr))
      ((z ∘ Sum.inl) ∘ Sum.inr) (Sum.inr d)
    rw [extS_inr_inr]
    rcases d with u | (i | e)
    · simp [pC, nodC, shD]
    · rcases i with i | i
      · have hk : z (rmC Ro h j CW CD Sc nb wr n1 n2 n3 k) = rmS ((z ∘ Sum.inl) ∘ Sum.inl) k := by
          rcases k with k | k <;> rfl
        have hg : z (gC Ro h j CW CD Sc nb wr n1 n2 n3) =
            ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inr) (Sum.inl ()) := rfl
        have hex : (∃ i', δ i' = true ∧ pC Ro h j CW CD Sc nb wr n1 n2 n3 (.inl i') =
            Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))))) ↔ δ i = true := by
          constructor
          · rintro ⟨i', hi', he⟩
            simp only [pC, nodC, Sum.inl.injEq, Sum.inr.injEq] at he
            rw [← he]; exact hi'
          · intro hi; exact ⟨i, hi, rfl⟩
        simp only [hex, hk, hg]
        show _ = (if ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inr) (Sum.inl ()) then
          mvG _ (((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inr) ∘ Sum.inr ∘ Sum.inl)
          else ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inr) ∘ Sum.inr ∘ Sum.inl) (Sum.inl i)
        simp only [Function.comp_apply]
        generalize rmS ((z ∘ Sum.inl) ∘ Sum.inl) k = b
        rcases Bool.eq_false_or_eq_true b with h1 | h1 <;>
          rcases Bool.eq_false_or_eq_true (z (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))) with
            h2 | h2 <;>
          rcases Bool.eq_false_or_eq_true (δ i) with h3 | h3 <;>
          simp [h1, h2, h3, mvG, gx, grpB]
      · simp [pC, nodC, shD]
        split_ifs <;> rfl
    · simp [pC, nodC, shD]
  · rw [extS_inl_inr]
    simp [pC, nodC]

end ShiftGates

/-! ### The shift gates, the pending states and the admissibility -/

section Wires

variable {n1 n2 n3 : ℕ}

lemma listFn_shG_off (k : Ro ⊕ Fin 2) (δ : Fin h → Bool)
    (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) (v : CWg Ro h j CW CD Sc nb wr n1 n2 n3)
    (hv : ∀ i, pC Ro h j CW CD Sc nb wr n1 n2 n3 (.inl i) ≠ v) :
    Circ.listFn (shG Ro h j CW CD Sc nb wr n1 n2 n3 k δ) z v = z v := by
  rw [listFn_shG, if_neg]
  rintro ⟨⟨i, -, hi⟩, -⟩
  exact hv i hi

lemma frame_shG (k : Ro ⊕ Fin 2) (δ : Fin h → Bool) :
    Circ.Frame (shG Ro h j CW CD Sc nb wr n1 n2 n3 k δ)
      (fun v => v = rmC Ro h j CW CD Sc nb wr n1 n2 n3 k ∨ v = gC Ro h j CW CD Sc nb wr n1 n2 n3 ∨
        ∃ i, pC Ro h j CW CD Sc nb wr n1 n2 n3 (.inl i) = v) := by
  intro g hg x hx
  simp only [shG, List.mem_map] at hg
  obtain ⟨i, -, rfl⟩ := hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨i, rfl⟩)

end Wires

/-- **The shift gates commute with a pending state of a call**: they change only group bits of
`p`, which the state does not read, and their wires are disjoint from its resources. -/
lemma comm_shG_pendG (k : Ro ⊕ Fin 2) (δ : Fin h → Bool) {Rc : Type} (ro : Rc ↪ Ro ⊕ Fin 2)
    {Lo : ℕ} (labO : Fin Lo → Rc) (F : Fin nb → Bits (Fin Lo) → Matrix (Fin wr) (Fin wr) (ZMod 2))
    (d : Fin 3) :
    Commute (Circ.listOp (shG Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) k δ))
      (pendG Ro h j CW CD Sc nb wr ro labO F d) := by
  unfold pendG pendAll
  refine Commute.list_prod_right _ _ fun A hA => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hA
  unfold pendOf selQ
  refine Commute.mul_right ?_ ?_
  · refine (comm_mono_id_classical (shG_classical k δ) ?_).symm
    intro z
    have e1 : Circ.listFn (shG Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) k δ) z ∘
        (fun i => rmC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (ro (labO i))) =
        z ∘ (fun i => rmC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (ro (labO i))) :=
      funext fun i => listFn_shG_off k δ z _ fun i' => pC_ne_rmC i' _
    have e2 : Circ.listFn (shG Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) k δ) z ∘
        resC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) d b =
        z ∘ resC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) d b :=
      funext fun kk => listFn_shG_off k δ z _ fun i' => by simp [pC, resC, nodC]
    simp only [e1, e2]
  · exact Parity.listOp_comm_of_disjoint (frame_shG k δ) (Parity.frame_hReg _)
      fun v hv ⟨β, hβ⟩ => by
        subst hβ
        rcases hv with hv | hv | ⟨i, hi⟩
        · rcases k with k | k <;> simp [resC, rmC, labC, mdC] at hv
        · simp [resC, gC, nodC] at hv
        · simp [resC, pC, nodC] at hi

/-- **The shift gates commute with the pending states of the three calls.** -/
lemma comm_shG_threeP {Rc : Type} [Fintype Rc] [DecidableEq Rc] {Li : ℕ}
    {U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD)} (ro : Rc ↪ Ro ⊕ Fin 2) (c : Call Rc Li (CW ⊕ CD) U)
    (k : Ro ⊕ Fin 2) (δ : Fin h → Bool) :
    Circ.listOp (shG Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW) k δ) * threeP h j ro c =
      threeP h j ro c * Circ.listOp (shG Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW) k δ) := by
  have hc := fun d => comm_shG_pendG (Ro := Ro) (h := h) (j := j) (CW := CW) (CD := CD)
    (Sc := c.Sc) k δ ro c.labO c.F d
  unfold threeP
  exact ((hc 0).mul_right ((hc 1).mul_right (hc 2))).eq

/-- **The shift gates keep the inputs admissible**: they change only group bits of `p`, which
the computed registers, the mode wires and the calls' admissibility do not read. -/
lemma admG_shG {Rc : Type} (Good : Bits Rc → Prop) (ro : Rc ↪ Ro ⊕ Fin 2) (k : Ro ⊕ Fin 2)
    (δ : Fin h → Bool) (z : Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)))
    (hz : AdmG Good ro z) :
    AdmG Good ro (Circ.listFn (shG Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) k δ) z) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hG⟩ := hz
  refine ⟨⟨fun v => ?_, fun v => ?_, fun v => ?_, fun i => ?_⟩, fun d => ?_⟩
  · rw [listFn_shG_off k δ z _ fun i => by simp [pC, l1C, nodC]]; exact h1 v
  · rw [listFn_shG_off k δ z _ fun i => by simp [pC, l2C, nodC]]; exact h2 v
  · rw [listFn_shG_off k δ z _ fun i => by simp [pC, l3C, nodC]]; exact h3 v
  · rw [listFn_shG_off k δ z _ fun i => by simp [pC, muC, nodC]]; exact h4 i
  · obtain ⟨hg, hr, hs⟩ := hG d
    refine ⟨?_, fun b kk => ?_, fun s => ?_⟩
    · have hl : (fun i => Circ.listFn (shG Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) k δ) z
          (rmC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (ro i))) =
          (fun i => z (rmC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (ro i))) :=
        funext fun i => listFn_shG_off k δ z _ fun i' => pC_ne_rmC i' _
      rw [hl]; exact hg
    · rw [listFn_shG_off k δ z _ fun i => by simp [pC, resC, nodC]]; exact hr b kk
    · rw [listFn_shG_off k δ z _ fun i => by simp [pC, scC, nodC]]; exact hs s

lemma shG_elem (k : Ro ⊕ Fin 2) (δ : Fin h → Bool) :
    ∀ g ∈ shG Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) k δ, g.Elem := by
  intro g hg
  simp only [shG, List.mem_map] at hg
  obtain ⟨i, -, rfl⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · rcases k with k | k <;> simp [rmC, labC, mdC, gC, nodC]
  · exact fun e => pC_ne_rmC i k e.symm
  · simp [gC, pC, nodC]

lemma length_shG_le (k : Ro ⊕ Fin 2) (δ : Fin h → Bool) :
    (shG Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) k δ).length ≤ h := by
  simp only [shG, List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_finRange).le

lemma tof_shG_le (k : Ro ⊕ Fin 2) (δ : Fin h → Bool) :
    ((shG Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) k δ).map Gate.tof).sum ≤ h := by
  have e : ∀ g ∈ shG Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) k δ, Gate.tof g = 1 := by
    intro g hg
    simp only [shG, List.mem_map] at hg
    obtain ⟨i, -, rfl⟩ := hg
    rfl
  rw [List.map_congr_left e, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
  exact length_shG_le k δ

end CWg

/-! ### The slot circuit -/

section Slot

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {Rc : Type} [Fintype Rc]
  [DecidableEq Rc] {Li : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Rk CW] [Fintype CD]
  [DecidableEq CD] {U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD)}

/-- **The colour of a time slot**: the selected grade-one shift by `t ⊕ t'` controlled by the
selecting wire `k` and the grade, the elementary colour circuit of physical colour `t`, and the
shift again. -/
noncomputable def colourSG (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U) (t t' : Fin h → Bool) (k : Ro ⊕ Fin 2) :
    Circ (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW)) :=
  (Circ.ofList (CWg.shG Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW) k (gx t t'))).seq
    ((colourGE ro ad c t).seq
      (Circ.ofList (CWg.shG Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW) k (gx t t'))))

/-- **The colour of a time slot applies the selected colour operation.** For every call whose
family is the compact table of the selected colour `colSelG t t' k x` of a family `Vf`
(`famG ro ad U x = fromT (Vf x) (colSelG t t' k x)`, as for `tableG`), the slot circuit, placed by
any injective `φ`, takes the placed pending states of the three calls to the placed colour
operation `colTdG Vf (colSelG t t' k)` (colour `t'` where the selecting bit `k` is set, `t`
elsewhere), on every input admissible on the placed wires, with the records and weights of the
colour circuit. With `k = Sum.inr 0` (`colSelG_dir`) the colour is `t` forward and `t'` in the
adjoint. -/
theorem colourSG_records (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U) (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t t' : Fin h → Bool) (k : Ro ⊕ Fin 2)
    (Vf : Bits (Ro ⊕ Fin 2) → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (hT : ∀ x, famG ro ad U x = fromT (Vf x) (colSelG t t' k x))
    {κ : Type} [Fintype κ] [DecidableEq κ]
    {φ : CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW) → κ} (hφ : Function.Injective φ)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits κ) Kc ℂ)
    (hE : ∀ z k', E z k' ≠ 0 → AdmG c.Good ro (z ∘ φ)) :
    RecordsAre ((colourSG ro ad c t t' k).map φ) (liftOp φ (threeP h j ro c) * E)
      (liftOp φ (colTdG Ro h j CW CD c.Sc c.nb c.w Vf (colSelG t t' k)) * E) 1 (colWG c.γ) := by
  set S := CWg.shG Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW) k (gx t t') with hSdef
  have hS : Circ.listOp S = CWg.shC Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW)
      (fun x => gx t (colSelG t t' k x)) := by
    rw [hSdef, CWg.listOp_shG, gx_colSelG]
  have hSφ : Circ.listOp (S.map (Gate.map φ)) = liftOp φ (Circ.listOp S) := Circ.listOp_map hφ S
  have hcl : ∀ g ∈ S.map (Gate.map φ), Circ.Classical g := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    simp only [hSdef, CWg.shG, List.mem_map] at hg'
    obtain ⟨i, -, rfl⟩ := hg'
    trivial
  have hE' : ∀ z k', (Circ.listOp (S.map (Gate.map φ)) * E) z k' ≠ 0 →
      AdmG c.Good ro (z ∘ φ) := by
    intro z k' hz
    obtain ⟨z₀, rfl, hz₀⟩ := Supply.supp_classical hcl hz
    rw [Micro.listFn_mapG hφ, Function.extend_comp hφ]
    exact CWg.admG_shG c.Good ro k (gx t t') _ (hE z₀ k' hz₀)
  have hr := records_colourGE_map ro ad c hU t hφ _ hE'
  have hfam : famG ro ad U = fun x => fromT (Vf x) (colSelG t t' k x) := funext hT
  rw [hfam] at hr
  have h2 := Parity.RecordsAre.seq_ofList (gs := S.map (Gate.map φ)) hr
  have hcomm : liftOp φ (threeP h j ro c) * Circ.listOp (S.map (Gate.map φ)) =
      Circ.listOp (S.map (Gate.map φ)) * liftOp φ (threeP h j ro c) := by
    rw [hSφ, ← liftOp_mul hφ, ← liftOp_mul hφ, hSdef, CWg.comm_shG_threeP]
  have h3 := RecordsAre.ofList_seq (h2.congr_in (by rw [← Matrix.mul_assoc, hcomm,
    Matrix.mul_assoc]))
  have hmap : (colourSG ro ad c t t' k).map φ =
      (Circ.ofList (S.map (Gate.map φ))).seq (((colourGE ro ad c t).map φ).seq
        (Circ.ofList (S.map (Gate.map φ)))) := by
    rw [colourSG, Circ.map_seq, Circ.map_seq, Circ.map_ofList, hSdef]
  rw [hmap]
  refine h3.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSφ,
    ← liftOp_mul hφ, ← liftOp_mul hφ, hS, CWg.colT_shift]

/-- **The colour of a time slot with the canonical compact table**: for a call implementing the
compact table `tableG e (colSelG t t' kc) Vf` of a family of unitaries, selected by the bit `kc`
of the call's read-only region, placed by `ro` (for instance on the direction of the colour,
`ro kc = Sum.inr 0`), the slot applies the selected colour operation
`colTdG (fun x => Vf (x ∘ ro)) (colSelG t t' (ro kc))`. -/
theorem colourSG_records_table (ro : Rc ↪ Ro ⊕ Fin 2) (e : Fin Li ≃ LeafCall.AdG h j)
    (t t' : Fin h → Bool) (kc : Rc)
    (Vf : Bits Rc → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (hV : ∀ lb p r, Vf lb p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (c : Call Rc Li (CW ⊕ CD) (tableG e (colSelG t t' kc) Vf))
    {κ : Type} [Fintype κ] [DecidableEq κ]
    {φ : CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW) → κ} (hφ : Function.Injective φ)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits κ) Kc ℂ)
    (hE : ∀ z k', E z k' ≠ 0 → AdmG c.Good ro (z ∘ φ)) :
    RecordsAre ((colourSG ro e.toEmbedding c t t' (ro kc)).map φ) (liftOp φ (threeP h j ro c) * E)
      (liftOp φ (colTdG Ro h j CW CD c.Sc c.nb c.w (fun x => Vf (x ∘ ro))
        (colSelG t t' (ro kc))) * E) 1 (colWG c.γ) :=
  colourSG_records ro e.toEmbedding c (fun _ => hV _ _ _) t t' (ro kc) (fun x => Vf (x ∘ ro))
    (fun x => congrFun (famG_tableG ro e (colSelG t t' kc) Vf) x) hφ E hE

/-- **Resources of the slot**: elementary when the call circuit is, with at most `2h` Toffoli
gates and `2h` operations besides those of the elementary colour circuit (`counts_colourGE`). -/
theorem colourSG_counts (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U) (hc : c.circ.Elem) (t t' : Fin h → Bool) (k : Ro ⊕ Fin 2) :
    (colourSG ro ad c t t' k).Elem ∧
      (colourSG ro ad c t t' k).tofCount ≤
        2 * h + (3 * c.circ.tofCount + gatesC h j (nWg h j CW)) ∧
      (colourSG ro ad c t t' k).opCount ≤
        2 * h + (3 * c.circ.opCount + 3 * gatesC h j (nWg h j CW)) := by
  obtain ⟨e, tc, oc⟩ := counts_colourGE ro ad c hc t
  have ht := CWg.tof_shG_le (Ro := Ro) (j := j) (CW := CW) (CD := CD) (Sc := c.Sc) (nb := c.nb)
    (wr := c.w) k (gx t t')
  have hn := CWg.length_shG_le (Ro := Ro) (j := j) (CW := CW) (CD := CD) (Sc := c.Sc)
    (nb := c.nb) (wr := c.w) k (gx t t')
  refine ⟨?_, ?_, ?_⟩
  · unfold colourSG
    exact (Circ.elem_ofList (CWg.shG_elem k _)).seq (e.seq (Circ.elem_ofList (CWg.shG_elem k _)))
  · unfold colourSG
    simp only [Circ.tofCount_seq, Circ.tofCount_ofList]
    omega
  · unfold colourSG
    simp only [Circ.opCount_seq, Circ.opCount_ofList]
    omega

end Slot

end Level

end Graded
