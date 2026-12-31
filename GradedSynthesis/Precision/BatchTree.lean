import GradedSynthesis.Precision.Batch

/-!
# The batch tree of the width trade-off (Proposition E.1)

The batched selection of Proposition E.1 visits the batches of `2^b` programs by a depth-first
traversal of the high label bits (`Batch.select_ext`). Here the traversal is an explicit circuit
built from a given family of leaf circuits, one for every label width:

* `tL t0 J L`: the temporaries of the tree of depth `J` over `L` label bits, those `t0 (L − J)`
  of a leaf and two masked mode bits per level (`tL_eq`: `2 J + t0 (L − J)` for `J ≤ L`);
* **`bsel t0 leaf J L F`**: the batch tree of depth `J` for the family `F` of programs on `L`
  label bits: for `J = 0` the leaf `leaf L F`; otherwise the doubled selection `Batch.dbl` of the
  trees of the two halves `F ∘ snoc false`, `F ∘ snoc true` (top label bit clear or set), its
  two masked mode bits put in front of the temporaries shared by the halves;
* **`bsel_spec`**: if every leaf is elementary and implements the mode selection of its family,
  so does the tree, on arbitrary persistent inputs, with all leaves sharing their temporaries;
* **`bsel_counts`**: for `L = b + J`, at most `2^J` times uniform Toffoli and operation bounds for each
  leaf on `b` label bits, plus `8` Toffolis and `12` operations per internal vertex;
* **`progIdx_snoc`**: the address identity of the program index of a label
  (`Block.progIdx`): appending a top bit `c` to a label of `l + 1` bits adds `2^{l+1}` when `c`
  is set, so the subtree of a top-bit prefix selects a contiguous block of programs, the
  low-bit reversal of the program index being applied once, inside the leaf.
-/

open Matrix

set_option synthInstance.maxSize 1024

namespace Graded

namespace Batch

open Precision

/-! ### The tree -/

/-- Relabelling twice is relabelling by the composite. -/
lemma circ_map_map {ι κ μ : Type*} (f : ι → κ) (g : κ → μ) (c : Circ ι) :
    (c.map f).map g = c.map (g ∘ f) := by
  induction c with
  | stop => rfl
  | gate g' c ih => cases g' <;> simp only [Circ.map, ih] <;> rfl
  | meas i c₀ c₁ ih₀ ih₁ => simp only [Circ.map, ih₀, ih₁, Function.comp_apply]

section Tree

variable {R : Type} [Fintype R] [DecidableEq R] {α : Type} (t0 : ℕ → ℕ)

/-- **The temporaries of the batch tree** of depth `J` over `L` label bits: those of a leaf and
two masked mode bits per level. -/
def tL : ℕ → ℕ → ℕ
  | 0, L => t0 L
  | _ + 1, 0 => t0 0
  | J + 1, L + 1 => 2 + tL J L

/-- The temporaries of the tree: `2 J + t0 (L − J)`. -/
lemma tL_eq : ∀ {J L : ℕ}, J ≤ L → tL t0 J L = 2 * J + t0 (L - J)
  | 0, L, _ => by simp [tL]
  | J + 1, 0, h => absurd h (by omega)
  | J + 1, L + 1, h => by
    rw [tL, tL_eq (Nat.le_of_succ_le_succ h), show L + 1 - (J + 1) = L - J by omega]
    ring

variable (leaf : (L : ℕ) → (Bits (Fin L) → α) → Circ (PS L R ⊕ Fin (t0 L)))

/-- **The batch tree** of depth `J` for the family `F` of programs on `L` label bits: a leaf
for `J = 0`; otherwise the doubled selection of the trees of the two halves of the family (top
label bit clear, then set), whose two masked mode bits become the first two temporaries. -/
def bsel : (J L : ℕ) → (Bits (Fin L) → α) → Circ (PS L R ⊕ Fin (tL t0 J L))
  | 0, L, F => leaf L F
  | _ + 1, 0, F => leaf 0 F
  | J + 1, L + 1, F => (dbl (bsel J L fun y => F (Fin.snoc y false))
      (bsel J L fun y => F (Fin.snoc y true))).map (Sum.map id finSumFinEquiv)

omit [Fintype R] [DecidableEq R] in
lemma bsel_zero (L : ℕ) (F : Bits (Fin L) → α) : bsel t0 leaf 0 L F = leaf L F := rfl

omit [Fintype R] [DecidableEq R] in
lemma bsel_succ (J L : ℕ) (F : Bits (Fin (L + 1)) → α) :
    bsel t0 leaf (J + 1) (L + 1) F = (dbl (bsel t0 leaf J L fun y => F (Fin.snoc y false))
      (bsel t0 leaf J L fun y => F (Fin.snoc y true))).map (Sum.map id finSumFinEquiv) := rfl

omit [Fintype R] [DecidableEq R] in
/-- **A relabelled vertex of the tree**: the relabelled doubled selection of the two halves,
with the numbering composed with the layout of the vertex. -/
lemma map_bsel_succ {κ : Type*} (J L : ℕ) (F : Bits (Fin (L + 1)) → α)
    (g : PS (L + 1) R ⊕ Fin (tL t0 (J + 1) (L + 1)) → κ) :
    (bsel t0 leaf (J + 1) (L + 1) F).map g =
      ((Circ.ofList mask0).map
          ((g ∘ Sum.map id (finSumFinEquiv (m := 2) (n := tL t0 J L))) ∘ iM)).seq
        (((bsel t0 leaf J L fun y => F (Fin.snoc y false)).map
            ((g ∘ Sum.map id (finSumFinEquiv (m := 2) (n := tL t0 J L))) ∘ fH)).seq
          (((Circ.ofList (mask0 ++ mask1)).map
              ((g ∘ Sum.map id (finSumFinEquiv (m := 2) (n := tL t0 J L))) ∘ iM)).seq
            (((bsel t0 leaf J L fun y => F (Fin.snoc y true)).map
                ((g ∘ Sum.map id (finSumFinEquiv (m := 2) (n := tL t0 J L))) ∘ fH)).seq
              ((Circ.ofList mask1).map
                ((g ∘ Sum.map id (finSumFinEquiv (m := 2) (n := tL t0 J L))) ∘ iM))))) := by
  refine (circ_map_map (Sum.map id (finSumFinEquiv (m := 2) (n := tL t0 J L))) g
    (dbl (bsel t0 leaf J L fun y => F (Fin.snoc y false))
      (bsel t0 leaf J L fun y => F (Fin.snoc y true)))).trans ?_
  classical
  simp only [dbl, Circ.map_seq, circ_map_map]
  rfl

omit [Fintype R] [DecidableEq R] in
/-- An internal vertex adds eight Toffolis. -/
lemma tofCount_bsel_succ (J L : ℕ) (F : Bits (Fin (L + 1)) → α) :
    (bsel t0 leaf (J + 1) (L + 1) F).tofCount =
      (bsel t0 leaf J L fun y => F (Fin.snoc y false)).tofCount +
        (bsel t0 leaf J L fun y => F (Fin.snoc y true)).tofCount + 8 :=
  (Circ.tofCount_map _ _).trans (tofCount_dbl _ _)

omit [Fintype R] [DecidableEq R] in
/-- An internal vertex adds twelve operations. -/
lemma opCount_bsel_succ (J L : ℕ) (F : Bits (Fin (L + 1)) → α) :
    (bsel t0 leaf (J + 1) (L + 1) F).opCount =
      (bsel t0 leaf J L fun y => F (Fin.snoc y false)).opCount +
        (bsel t0 leaf J L fun y => F (Fin.snoc y true)).opCount + 12 :=
  (Circ.opCount_map _ _).trans (opCount_dbl _ _)

omit [Fintype R] [DecidableEq R] in
/-- The two halves of a family join into the family. -/
lemma joinFam_snoc {L : ℕ} (W : α → Op R) (F : Bits (Fin (L + 1)) → α) :
    joinFam (fun y => W (F (Fin.snoc y false))) (fun y => W (F (Fin.snoc y true))) =
      fun y => W (F y) := by
  funext y
  have hy : Fin.snoc (α := fun _ => Bool) (fun i => y i.castSucc) (y (Fin.last L)) = y :=
    Fin.snoc_init_self (α := fun _ => Bool) y
  unfold joinFam
  cases h : y (Fin.last L)
  · rw [h] at hy
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hy]
  · rw [h] at hy
    simp only [↓reduceIte]
    rw [hy]

/-- **The batch tree is a selection circuit**: if every leaf is elementary and implements the
mode selection of its family of unitaries `W ∘ F`, the tree of every depth implements the mode
selection of its family, on arbitrary persistent inputs, the leaves sharing their temporaries. -/
theorem bsel_spec (W : α → Op R)
    (hleaf : ∀ L (F : Bits (Fin L) → α), (leaf L F).Elem ∧
      Implements (leaf L F) (cleanEmb (PS L R) (Fin (t0 L))) (modeSelect fun y => W (F y))) :
    ∀ (J L : ℕ) (F : Bits (Fin L) → α), (bsel t0 leaf J L F).Elem ∧
      Implements (bsel t0 leaf J L F) (cleanEmb (PS L R) (Fin (tL t0 J L)))
        (modeSelect fun y => W (F y))
  | 0, L, F => hleaf L F
  | _ + 1, 0, F => hleaf 0 F
  | J + 1, L + 1, F => by
    obtain ⟨he₀, hi₀⟩ := bsel_spec W hleaf J L fun y => F (Fin.snoc y false)
    obtain ⟨he₁, hi₁⟩ := bsel_spec W hleaf J L fun y => F (Fin.snoc y true)
    have hd := implements_dbl hi₀ hi₁
    rw [joinFam_snoc W F] at hd
    rw [bsel_succ]
    exact ⟨(elem_dbl he₀ he₁).map
      (Sum.map_injective.2 ⟨Function.injective_id, finSumFinEquiv.injective⟩),
      implements_mapT hd finSumFinEquiv.injective⟩

omit [Fintype R] [DecidableEq R] in
/-- **The counts of the batch tree**: for `L = b + J` the tree has at most `2^J` times the
uniform Toffoli and operation bounds `T` and `G` for all leaves on `b` label bits, plus `8` Toffolis and
`12` operations per internal vertex. -/
theorem bsel_counts (b : ℕ) {T G : ℝ}
    (hT : ∀ F : Bits (Fin b) → α, ((leaf b F).tofCount : ℝ) ≤ T)
    (hG : ∀ F : Bits (Fin b) → α, ((leaf b F).opCount : ℝ) ≤ G) :
    ∀ (J L : ℕ) (F : Bits (Fin L) → α), b + J = L →
      ((bsel t0 leaf J L F).tofCount : ℝ) ≤ 2 ^ J * T + 8 * (2 ^ J - 1) ∧
      ((bsel t0 leaf J L F).opCount : ℝ) ≤ 2 ^ J * G + 12 * (2 ^ J - 1)
  | 0, L, F, h => by
    rw [Nat.add_zero] at h
    subst h
    simpa using ⟨hT F, hG F⟩
  | J + 1, 0, F, h => absurd h (by omega)
  | J + 1, L + 1, F, h => by
    obtain ⟨a₀, b₀⟩ := bsel_counts b hT hG J L (fun y => F (Fin.snoc y false)) (by omega)
    obtain ⟨a₁, b₁⟩ := bsel_counts b hT hG J L (fun y => F (Fin.snoc y true)) (by omega)
    rw [tofCount_bsel_succ, opCount_bsel_succ]
    push_cast
    rw [pow_succ]
    constructor <;> linarith

end Tree

/-! ### The address identity -/

/-- The value of a bit string with a top bit appended. -/
lemma bitsVal_snoc {n : ℕ} (z : Bits (Fin n)) (c : Bool) :
    bitsVal (Fin.snoc (α := fun _ => Bool) z c) = bitsVal z + if c then 2 ^ n else 0 := by
  have e : ∀ {m : ℕ} (y : Bits (Fin m)),
      bitsVal y = ∑ d : Fin m, (y d).toNat * 2 ^ (d : ℕ) := fun y => by
    unfold bitsVal
    rw [finFunctionFinEquiv_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    cases y d <;> rfl
  rw [e, e, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  cases c <;> simp

/-- **The address identity**: appending a top bit `c` to a label of `l + 1` bits adds `2^{l+1}`
to its program index when `c` is set. The program index reverses the low bit only, so the
labels with a given top-bit prefix select a contiguous block of programs. -/
lemma progIdx_snoc {l : ℕ} (y : Bits (Fin (l + 1))) (c : Bool) :
    Block.progIdx (k := l + 1) (Fin.snoc (α := fun _ => Bool) y c) =
      Block.progIdx y + if c then 2 ^ (l + 1) else 0 := by
  have h0 : (Fin.snoc (α := fun _ => Bool) y c : Bits (Fin (l + 2))) 0 = y 0 := by
    have : (0 : Fin (l + 2)) = Fin.castSucc (0 : Fin (l + 1)) := rfl
    rw [this, Fin.snoc_castSucc]
  have h1 : (fun i : Fin (l + 1) => (Fin.snoc (α := fun _ => Bool) y c : Bits (Fin (l + 2)))
      i.succ) = Fin.snoc (α := fun _ => Bool) (fun i : Fin l => y i.succ) c := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
  unfold Block.progIdx
  rw [h0, h1, bitsVal_snoc]
  cases c
  · simp
  · simp only [if_true]
    ring

end Batch

end Graded
