import GradedSynthesis.Closures.BitMachine.Compiler.EmitKit
import GradedSynthesis.Closures.HighPrecisionMachine.Layout

/-!
# The batched selection circuit as a description (Proposition E.1)

Our classical algorithm returns descriptions of circuits (`CompileV3.CircuitDesc`). For given
descriptions of the selection circuits of all groups of programs, `treeD` describes the
depth-first traversal `Batch.bsel` of the high label bits, and `bigD` describes the complete
selection circuit of Proposition E.1: move the persistent wires to their positions, run the
traversal, and move them back.

* `circ_treeD`, `treeD_noCrossDep`: the circuit of `treeD` is `Batch.bsel`;
* `descValOf_treeD`: the encoding `treeV` of the traversal, a recursion on numbered groups in which
  the encodings of the selection circuits of the groups appear unchanged;
* `bigD_spec`: the complete circuit implements the selection of all programs;
* `bigD_tofCount`, `bigD_opCount`: its costs, those of the traversal and of the move gates.
-/

open Matrix

set_option synthInstance.maxSize 1024

namespace Graded.Paper.HighPrecisionMachine

open Batch CompileV3 BitWhile

section Tree

variable {R α : Type} (t0 : ℕ → ℕ)
  (D0 : (L : ℕ) → (Bits (Fin L) → α) → CircuitDesc (PS L R ⊕ Fin (t0 L)))

/-- The layout of a vertex of the traversal: the two masked mode bits come first among its
temporaries. -/
abbrev vtx (J L : ℕ) : WS L R (tL t0 J L) → PS (L + 1) R ⊕ Fin (tL t0 (J + 1) (L + 1)) :=
  Sum.map id (finSumFinEquiv (m := 2) (n := tL t0 J L))

/-- **The description of the traversal** `Batch.bsel` of depth `J` for the family `F` of
programs on `L` label bits, on the wires given by `g`. -/
def treeD {κ : Type} : (J L : ℕ) → (Bits (Fin L) → α) →
    (PS L R ⊕ Fin (tL t0 J L) → κ) → CircuitDesc κ
  | 0, L, F, g => (D0 L F).map g
  | _ + 1, 0, F, g => (D0 0 F).map g
  | J + 1, L + 1, F, g =>
    .seq (.gates (mask0.map (Gate.map (g ∘ vtx t0 J L ∘ iM))))
      (.seq (treeD J L (fun y => F (Fin.snoc y false)) (g ∘ vtx t0 J L ∘ fH))
        (.seq (.gates ((mask0 ++ mask1).map (Gate.map (g ∘ vtx t0 J L ∘ iM))))
          (.seq (treeD J L (fun y => F (Fin.snoc y true)) (g ∘ vtx t0 J L ∘ fH))
            (.gates (mask1.map (Gate.map (g ∘ vtx t0 J L ∘ iM)))))))

variable {D0}

lemma treeD_noCrossDep (h0 : ∀ L F, (D0 L F).NoCrossDep) {κ : Type} :
    ∀ (J L : ℕ) (F : Bits (Fin L) → α) (g : PS L R ⊕ Fin (tL t0 J L) → κ),
      (treeD t0 D0 J L F g).NoCrossDep
  | 0, L, F, g => (D0 L F).noCrossDep_map g (h0 L F)
  | _ + 1, 0, F, g => (D0 0 F).noCrossDep_map g (h0 0 F)
  | J + 1, L + 1, _, _ =>
    ⟨trivial, treeD_noCrossDep h0 J L _ _, trivial, treeD_noCrossDep h0 J L _ _, trivial⟩

private lemma circ_five {κ : Type} [DecidableEq κ] (g₁ g₂ g₃ : List (Gate κ))
    {A B : CircuitDesc κ} (hA : A.NoCrossDep) (hB : B.NoCrossDep) :
    (CircuitDesc.seq (.gates g₁) (.seq A (.seq (.gates g₂) (.seq B (.gates g₃))))).circ =
      (Circ.ofList g₁).seq (A.circ.seq ((Circ.ofList g₂).seq (B.circ.seq (Circ.ofList g₃)))) := by
  have h₃ : (CircuitDesc.gates g₃).NoCrossDep := trivial
  have h₄ : (CircuitDesc.seq B (.gates g₃)).NoCrossDep := ⟨hB, h₃⟩
  have h₅ : (CircuitDesc.seq (.gates g₂) (.seq B (.gates g₃))).NoCrossDep := ⟨trivial, h₄⟩
  have h₆ : (CircuitDesc.seq A (.seq (.gates g₂) (.seq B (.gates g₃)))).NoCrossDep := ⟨hA, h₅⟩
  rw [CircuitDesc.circ_seq _ _ h₆, CircuitDesc.circ_seq _ _ h₅,
    CircuitDesc.circ_seq _ _ h₄, CircuitDesc.circ_seq _ _ h₃]
  simp only [CircuitDesc.circ_gates]

/-- The circuit of the description of the traversal is the traversal. -/
theorem circ_treeD [DecidableEq R] (h0 : ∀ L F, (D0 L F).NoCrossDep) {κ : Type}
    [DecidableEq κ] :
    ∀ (J L : ℕ) (F : Bits (Fin L) → α) {g : PS L R ⊕ Fin (tL t0 J L) → κ},
      Function.Injective g →
      (treeD t0 D0 J L F g).circ = (bsel t0 (fun L F => (D0 L F).circ) J L F).map g
  | 0, L, F, g, hg => (D0 L F).circ_map hg
  | _ + 1, 0, F, g, hg => (D0 0 F).circ_map hg
  | J + 1, L + 1, F, g, hg => by
    have hv : Function.Injective (g ∘ vtx (R := R) t0 J L) :=
      hg.comp (Sum.map_injective.2 ⟨Function.injective_id, finSumFinEquiv.injective⟩)
    have hH : Function.Injective (g ∘ vtx t0 J L ∘ fH) := hv.comp wc_half.inj_f
    have hc := fun F => treeD_noCrossDep t0 h0 J L F (g ∘ vtx t0 J L ∘ fH)
    rw [map_bsel_succ]
    refine (circ_five _ _ _ (hc _) (hc _)).trans ?_
    rw [circ_treeD h0 J L _ hH, circ_treeD h0 J L _ hH]
    simp only [Circ.map_ofList]
    rfl

end Tree

/-! ### The encoding of the traversal -/

/-- The programs of group `g` with `l + 1` low label bits, in the list `ys` of programs. -/
def fam {α : Type} (ys : ℕ → α) (l g : ℕ) (y : Bits (Fin (l + 1))) : α :=
  ys (g * 2 ^ (l + 1) + Block.progIdx y)

lemma fam_snoc {α : Type} (ys : ℕ → α) (l g : ℕ) (c : Bool) :
    (fun y : Bits (Fin (l + 1)) => fam ys (l + 1) g (Fin.snoc (α := fun _ => Bool) y c)) =
      fam ys l (2 * g + if c then 1 else 0) := by
  funext y
  unfold fam
  rw [progIdx_snoc]
  congr 1
  cases c <;> simp <;> ring

/-- The encoding of a sequential composition. -/
def seqV (a b : Val) : Val := .arr [.int 3, a, b]

/-- The encoding of mask gates between the levels `j` and `j + 1` of the traversal. -/
def maskV (q w b' J T j : ℕ) (gs : List (Gate (QS (b' + j + 1) (Fin q ⊕ Fin w)))) :
    Val :=
  descValOf (posQ q w (b' + 1) J T j (b' + j + 1)) (.gates gs)

/-- **The encoding of the traversal** of depth `j` for group `g`, given the encodings `lv` of the
selection circuits of the groups at depth `0`. -/
def treeV (q w b' J T : ℕ) (lv : ℕ → Val) : ℕ → ℕ → Val
  | 0, g => lv g
  | j + 1, g =>
    seqV (maskV q w b' J T j mask0) (seqV (treeV q w b' J T lv j (2 * g))
      (seqV (maskV q w b' J T j (mask0 ++ mask1)) (seqV (treeV q w b' J T lv j (2 * g + 1))
        (maskV q w b' J T j mask1))))

/-- **The description of the traversal has the encoding `treeV`.** -/
theorem descValOf_treeD {α : Type} {q w b' J T : ℕ} {t0 : ℕ → ℕ}
    {D0 : (L : ℕ) → (Bits (Fin L) → α) → CircuitDesc (PS L (Fin q ⊕ Fin w) ⊕ Fin (t0 L))}
    (ys : ℕ → α) {κ : Type} (num : κ → ℕ) :
    ∀ (j g : ℕ) (p : PS (b' + j + 1) (Fin q ⊕ Fin w) ⊕ Fin (tL t0 j (b' + j + 1)) → κ),
      (∀ x, num (p x) = pos q w (b' + 1) J T j (b' + j + 1) _ x) →
      descValOf num (treeD t0 D0 j (b' + j + 1) (fam ys (b' + j) g) p) =
        treeV q w b' J T (fun g => descValOf (pos q w (b' + 1) J T 0 (b' + 1) (t0 (b' + 1)))
          (D0 (b' + 1) (fam ys b' g))) j g
  | 0, g, p, hp => by
    rw [treeD, descValOf_map, treeV]
    exact congrArg (fun f => descValOf f _) (funext hp)
  | j + 1, g, p, hp => by
    have hH : ∀ x, num ((p ∘ vtx t0 j (b' + j + 1) ∘ fH) x) =
        pos q w (b' + 1) J T j (b' + j + 1) _ x := fun x => (hp _).trans (pos_fH j _ _ x)
    have hM : num ∘ (p ∘ vtx t0 j (b' + j + 1) ∘ iM) =
        posQ q w (b' + 1) J T j (b' + j + 1) := funext fun x => (hp _).trans (pos_iM j _ _ x)
    have hF := fam_snoc ys (b' + j)
    have hm : ∀ gs : List (Gate (QS (b' + j + 1) (Fin q ⊕ Fin w))),
        descValOf num (.gates (gs.map (Gate.map (p ∘ vtx t0 j (b' + j + 1) ∘ iM)))) =
          descValOf (posQ q w (b' + 1) J T j (b' + j + 1)) (.gates gs) := fun gs => by
      rw [← hM]
      exact descValOf_map num _ (.gates gs)
    have h₀ := descValOf_treeD (D0 := D0) ys num j (2 * g) _ hH
    have h₁ := descValOf_treeD (D0 := D0) ys num j (2 * g + 1) _ hH
    have e₀ := hF g false
    have e₁ := hF g true
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at e₀ e₁
    rw [← e₀] at h₀
    rw [← e₁] at h₁
    rw [treeV, ← h₀, ← h₁]
    unfold maskV
    rw [← hm, ← hm, ← hm]
    rfl

/-! ### The complete selection circuit -/

section Complete

variable {q b J L : ℕ} {α : Type} {t0 : ℕ → ℕ}

/-- **The description of the complete selection circuit** for the family `F` of programs on
`L = b + J` label bits: move the persistent wires to their positions, run the traversal of depth
`J`, and move them back. -/
noncomputable def bigD
    (D0 : (L : ℕ) → (Bits (Fin L) → α) → CircuitDesc (SelW q L (t0 L)))
    (b J L : ℕ) (F : Bits (Fin L) → α) : CircuitDesc (BigW q b J (t0 b) L) :=
  .seq (.gates (moveAll q b J (t0 b) L))
    (.seq (treeD t0 D0 J L F (place q b J (t0 b) L J L (tL t0 J L)))
      (.gates (moveAll q b J (t0 b) L).reverse))

variable {D0 : (L : ℕ) → (Bits (Fin L) → α) → CircuitDesc (SelW q L (t0 L))}

lemma bigD_noCrossDep (h0 : ∀ L F, (D0 L F).NoCrossDep) (F : Bits (Fin L) → α) :
    (bigD D0 b J L F).NoCrossDep :=
  ⟨trivial, treeD_noCrossDep t0 h0 J L F _, trivial⟩

private lemma tL_split (hL : L = b + J) : tL t0 J L = 2 * J + t0 b := by
  rw [tL_eq t0 (by omega), show L - J = b by omega]

lemma bigD_circ (h0 : ∀ L F, (D0 L F).NoCrossDep) (hL : L = b + J) (F : Bits (Fin L) → α) :
    (bigD D0 b J L F).circ = (Circ.ofList (moveAll q b J (t0 b) L)).seq
      (((bsel t0 (fun L F => (D0 L F).circ) J L F).map
        (place q b J (t0 b) L J L (tL t0 J L))).seq
        (Circ.ofList (moveAll q b J (t0 b) L).reverse)) := by
  have h₁ : (CircuitDesc.gates (moveAll q b J (t0 b) L).reverse).NoCrossDep := trivial
  have h₂ : (CircuitDesc.seq (treeD t0 D0 J L F (place q b J (t0 b) L J L (tL t0 J L)))
      (.gates (moveAll q b J (t0 b) L).reverse)).NoCrossDep := ⟨treeD_noCrossDep t0 h0 J L F _, h₁⟩
  rw [bigD, CircuitDesc.circ_seq _ _ h₂, CircuitDesc.circ_seq _ _ h₁,
    circ_treeD t0 h0 J L F (place_injective hL le_rfl hL (tL_split hL)),
    CircuitDesc.circ_gates, CircuitDesc.circ_gates]

/-- **The complete circuit implements the selection of all programs**, on arbitrary persistent
inputs, if the circuits of the groups do so for their programs. -/
theorem bigD_spec (h0 : ∀ L F, (D0 L F).NoCrossDep) (hL : L = b + J)
    (W : α → Op (Fin q ⊕ Fin (Round.concWork q)))
    (hleaf : ∀ L (F : Bits (Fin L) → α), (D0 L F).circ.Elem ∧
      Implements (D0 L F).circ (cleanEmb (PS L (Fin q ⊕ Fin (Round.concWork q))) (Fin (t0 L)))
        (modeSelect fun y => W (F y))) (F : Bits (Fin L) → α) :
    (bigD D0 b J L F).circ.Elem ∧
      Implements (bigD D0 b J L F).circ
        (cleanEmb (PS L (Fin q ⊕ Fin (Round.concWork q)))
          (Fin (tmp q (Round.concWork q) b J (t0 b)))) (modeSelect fun y => W (F y)) := by
  obtain ⟨he, hi⟩ := bsel_spec t0 (fun L F => (D0 L F).circ) W hleaf J L F
  have hp := place_injective (q := q) (b := b) (J := J) (T := t0 b) hL le_rfl hL (tL_split hL)
  rw [bigD_circ h0 hL]
  refine ⟨(Circ.elem_ofList (moveAll_elem hL)).seq ((he.map hp).seq
    (Circ.elem_ofList fun g hg => moveAll_elem hL g (List.mem_reverse.1 hg))), ?_⟩
  exact implements_conj moveAll_classical (listOp_moveAll hL (tL_split hL)) (implements_place hi hp)

/-- The Toffoli gates of the complete circuit are those of the traversal. -/
lemma bigD_tofCount (h0 : ∀ L F, (D0 L F).NoCrossDep) (hL : L = b + J) (F : Bits (Fin L) → α) :
    (bigD D0 b J L F).circ.tofCount = (bsel t0 (fun L F => (D0 L F).circ) J L F).tofCount := by
  have hz : ∀ gs : List (Gate (BigW q b J (t0 b) L)), (∀ g ∈ gs, g.tof = 0) →
      (Circ.ofList gs).tofCount = 0 := fun gs h => by
    rw [Circ.tofCount_ofList]
    exact List.sum_eq_zero fun n hn => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
      exact h g hg
  rw [bigD_circ h0 hL, Circ.tofCount_seq, Circ.tofCount_seq, Circ.tofCount_map,
    hz _ moveAll_tof, hz _ fun g hg => moveAll_tof g (List.mem_reverse.1 hg)]
  omega

/-- The move gates add `O(b + q + w + T)` operations to those of the traversal. -/
lemma bigD_opCount (h0 : ∀ L F, (D0 L F).NoCrossDep) (hL : L = b + J) (F : Bits (Fin L) → α) :
    (bigD D0 b J L F).circ.opCount = (bsel t0 (fun L F => (D0 L F).circ) J L F).opCount +
      4 * (2 * (2 + b + q + Round.concWork q) + t0 b) := by
  rw [bigD_circ h0 hL, Circ.opCount_seq, Circ.opCount_seq, Circ.opCount_map, Circ.opCount_ofList,
    Circ.opCount_ofList, List.length_reverse, length_moveAll]
  ring

/-! ### The encoding of the complete circuit -/

/-- The move gates on wire numbers. -/
def moveN (q w b J T : ℕ) : List (Gate ℕ) :=
  moveG (fun i : Fin (zone q w b T) => i.1) (fun i => base q w b J T + i.1) ++
    moveG (fun i : Fin (2 + b + q + w) => src q w b J T (bigPos b J i.1))
      (fun i => tgt q w b J T i.1)

/-- The encoding of the complete selection circuit. -/
def bigV (q w b' J T : ℕ) (lv : ℕ → Val) : Val :=
  seqV (.arr [.int 0, gateListValOf id (moveN q w (b' + 1) J T)])
    (seqV (treeV q w b' J T lv J 0)
      (.arr [.int 0, gateListValOf id (moveN q w (b' + 1) J T).reverse]))

private lemma map_moveG {κ : Type} (num : κ → ℕ) {m : ℕ} (e : ℕ → κ) (c t : Fin m → ℕ)
    (hc : ∀ i, num (e (c i)) = c i) (ht : ∀ i, num (e (t i)) = t i) :
    (moveG (fun i => e (c i)) (fun i => e (t i))).map (gateValOf num) =
      (moveG c t).map (gateValOf id) := by
  simp only [moveG, List.map_append, List.map_map]
  congr 1 <;> refine List.map_congr_left fun i _ => ?_ <;>
    simp only [Function.comp_apply, gateValOf, hc, ht, id]

private lemma map_moveAll {T : ℕ} (hL : L = b + J) :
    (moveAll q b J T L).map
        (gateValOf (selWireIdx q L (tmp q (Round.concWork q) b J T))) =
      (moveN q (Round.concWork q) b J T).map (gateValOf id) := by
  rw [moveAll, moveN, List.map_append, List.map_append]
  congr 1
  · refine map_moveG _ (wireAt q b J T L) _ _ (fun i => num_wireAt hL ?_)
      (fun i => num_wireAt hL ?_) <;> have := i.2 <;> simp only [tot, base] at * <;> omega
  · refine map_moveG _ (wireAt q b J T L) _ _ (fun i => num_wireAt hL ?_)
      (fun i => num_wireAt hL ?_) <;> have := i.2 <;>
      simp only [tot, base, src, tgt, mo, zone, bigPos] at * <;>
      split_ifs <;> omega

/-- **The description of the complete circuit has the encoding `bigV`.** -/
theorem descValOf_bigD {b' k : ℕ} (hk : k = b' + J) (ys : ℕ → α) :
    descValOf (selWireIdx q (k + 1) _) (bigD D0 (b' + 1) J (k + 1) (fam ys k 0)) =
      bigV q (Round.concWork q) b' J (t0 (b' + 1))
        fun g => descValOf (selWireIdx q (b' + 1) _) (D0 (b' + 1) (fam ys b' g)) := by
  subst hk
  have hL : b' + J + 1 = b' + 1 + J := by omega
  have hT := descValOf_treeD (q := q) (w := Round.concWork q) (J := J) (T := t0 (b' + 1))
    (D0 := D0) ys (selWireIdx q (b' + J + 1) (tmp q (Round.concWork q) (b' + 1) J (t0 (b' + 1))))
    J 0 (place q (b' + 1) J (t0 (b' + 1)) (b' + J + 1) J (b' + J + 1) _)
    fun x => num_wireAt hL (pos_lt le_rfl hL (tL_split hL) x)
  have h0 : (pos q (Round.concWork q) (b' + 1) J (t0 (b' + 1)) 0 (b' + 1) (t0 (b' + 1))) =
      selWireIdx q (b' + 1) (t0 (b' + 1)) := funext fun x => pos_zero q _ J _ _ x
  rw [h0] at hT
  have hm := map_moveAll (q := q) (T := t0 (b' + 1)) hL
  have e : ∀ {κ : Type} (num : κ → ℕ) (A B : CircuitDesc κ),
      descValOf num (.seq A B) = seqV (descValOf num A) (descValOf num B) := fun _ _ _ => rfl
  have e' : ∀ {κ : Type} (num : κ → ℕ) (gs : List (Gate κ)),
      descValOf num (.gates gs) = .arr [.int 0, .arr (gs.map (gateValOf num))] := fun _ _ => rfl
  rw [bigD, e, e, hT, e', e', List.map_reverse, hm, bigV, ← List.map_reverse]
  rfl

end Complete

end Graded.Paper.HighPrecisionMachine
