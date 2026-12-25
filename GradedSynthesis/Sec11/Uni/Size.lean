import GradedSynthesis.Sec11.Uni.Assembly
import GradedSynthesis.Desc.Lang

/-!
# Description sizes of the uniform circuit

The coin Hadamards, the label gadget, the reflection about the clean subspace and the global sign
are fixed gate lists (`describes_cH`, `describes_cLab`, `describes_cR`, `describes_cN`); the
combination circuit `cV cf` adds them to a description of `cf`, and `j` rounds of the cubic
amplifier multiply the size by at most `3^j` (`describes_ampC`).
-/

open Matrix

namespace Graded

namespace Layout

variable {k P L t : ℕ} {a : ℕ}

/-- The size of the fixed gadgets of one round. -/
def gadSz (P L a : ℕ) : ℕ := 2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1)) + 4 * (P - 1 + a) + 7

lemma length_copyPairs_le (Q : Type) [Fintype Q] [DecidableEq Q] :
    (LabelGadget.copyPairs P L Q).length ≤ 2 * L * (P + 1) := by
  unfold LabelGadget.copyPairs
  rw [List.length_flatMap]
  have h := List.sum_le_card_nsmul ((List.finRange L).map fun i =>
    (LabelGadget.copyPairsFor P L Q i).length) (2 * (P + 1)) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      unfold LabelGadget.copyPairsFor
      rw [List.length_flatMap]
      have h2 := List.sum_le_card_nsmul
        (((List.finRange (P + 1)).filter fun (j : Fin (P + 1)) =>
          Nat.testBit (j : ℕ) (i : ℕ)).map fun j => (LabelGadget.pairsFor (P := P) (L := L)
            (Q := Q) i j).length) 2 (by
          intro y hy
          simp only [List.mem_map] at hy
          obtain ⟨j, -, rfl⟩ := hy
          unfold LabelGadget.pairsFor
          split_ifs <;> simp)
      simp only [List.length_map] at h2
      have h3 : ((List.finRange (P + 1)).filter fun (j : Fin (P + 1)) =>
          Nat.testBit (j : ℕ) (i : ℕ)).length ≤ P + 1 :=
        (List.length_filter_le _ _).trans (List.length_finRange).le
      simp only [smul_eq_mul] at h2
      nlinarith)
  simp only [List.length_map, List.length_finRange, smul_eq_mul] at h
  linarith

@[irreducible] noncomputable def describes_cH : Describes (cH k P L t a) P := by
  unfold cH
  have := (Describes.ofList (Circ.hLayer (coinWires : List (Pers k P a)))).map
    (Sum.inl : Pers k P a → G k P L t a)
  simpa [Circ.hLayer, coinWires_length] using this

@[irreducible] noncomputable def describes_cLab : Describes (cLab k P L t a) (2 * (3 * P + 1) + 2 * L * (P + 1) : ℕ) := by
  unfold cLab
  refine ((Describes.ofList _).map _).mono ?_
  simp only [LabelGadget.gadget, List.length_append, List.length_map, List.length_reverse,
    LabelGadget.length_fwd]
  have := length_copyPairs_le (P := P) (L := L) (Q k a)
  exact_mod_cast (by omega)

@[irreducible] noncomputable def describes_cR (hP : 2 ≤ P) : Describes (cR k P L t a hP) (4 * (P - 1 + a) + 3 : ℕ) := by
  unfold cR
  refine ((Describes.ofList _).map _).mono (le_of_eq ?_)
  simp only [ReflGadget.gadget, ReflGadget.fwd, List.length_append, List.length_map,
    List.length_reverse, List.length_cons, List.length_nil]
  rw [Circ.length_andChain _ _ _ (by simp), List.length_map, restR_length]
  have : P - 1 + a + 1 + (P - 1 + a) + (0 + 1) + (P - 1 + a + 1 + (P - 1 + a)) =
      4 * (P - 1 + a) + 3 := by ring
  rw [this]

@[irreducible] noncomputable def describes_cN (hP : 2 ≤ P) : Describes (cN k P L t a hP) 4 := by
  unfold cN negGadget
  refine (Describes.ofList (ι := G k P L t a) _).mono (le_of_eq ?_)
  simp

/-- **The combination circuit is described.** -/
@[irreducible] noncomputable def describes_cV {cf : Circ ((Fin L ⊕ Q k a) ⊕ Fin t)} {s : ℝ} (hd : Describes cf s) :
    Describes (cV (P := P) cf : Circ (G k P L t a))
      (s + 2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1) : ℕ)) := by
  unfold cV
  refine (describes_cH.seq ((describes_cLab.seq ((hd.map _).seq describes_cLab)).seq
    describes_cH)).mono (le_of_eq ?_)
  ring

/-- **The rounds of the cubic amplifier are described**: size at most `3^j (s + gadSz)`. -/
@[irreducible] noncomputable def describes_ampC (hP : 2 ≤ P) {cf ca : Circ ((Fin L ⊕ Q k a) ⊕ Fin t)} {s : ℝ}
    (hf : Describes cf s) (ha : Describes ca s) (j : ℕ) :
    Describes (ampC hP cf ca j).1 (3 ^ j * (s + gadSz P L a)) ×
      Describes (ampC hP cf ca j).2 (3 ^ j * (s + gadSz P L a)) := by
  have hR := describes_cR (k := k) (L := L) (t := t) (a := a) hP
  have hN := describes_cN (k := k) (L := L) (t := t) (a := a) hP
  set R : ℝ := ((4 * (P - 1 + a) + 3 : ℕ) : ℝ) with hRdef
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have key : ∀ j : ℕ, Describes (ampC hP cf ca j).1 (3 ^ j * (s + gadSz P L a) - (R + 2)) ×
      Describes (ampC hP cf ca j).2 (3 ^ j * (s + gadSz P L a) - (R + 2)) := by
    intro j
    induction j with
    | zero =>
      simp only [ampC, pow_zero, one_mul]
      have e : s + 2 * P + 2 * (2 * (3 * P + 1) + 2 * L * (P + 1) : ℕ) ≤
          s + gadSz P L a - (R + 2) := by
        rw [hRdef]; unfold gadSz; push_cast; linarith
      exact ⟨(describes_cV hf).mono e, (describes_cV ha).mono e⟩
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih
      have e : 3 ^ j * (s + gadSz P L a) - (R + 2) + (R + (3 ^ j * (s + gadSz P L a) - (R + 2) +
          (R + (3 ^ j * (s + gadSz P L a) - (R + 2) + 4)))) =
          3 ^ (j + 1) * (s + gadSz P L a) - (R + 2) := by
        rw [pow_succ]; ring
      exact ⟨(h1.seq (hR.seq (h2.seq (hR.seq (h1.seq hN))))).mono (le_of_eq e),
        (h2.seq (hR.seq (h1.seq (hR.seq (h2.seq hN))))).mono (le_of_eq e)⟩
  obtain ⟨h1, h2⟩ := key j
  exact ⟨h1.mono (by linarith), h2.mono (by linarith)⟩

end Layout

end Graded
