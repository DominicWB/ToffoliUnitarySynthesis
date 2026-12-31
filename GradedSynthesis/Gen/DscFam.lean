import GradedSynthesis.Gen.DscAnn

/-!
# Counted families of annotated programs (Theorem 2.2, Section 7)

A call at height `h` selects its program by its outer label `(row, column, internal)` and its
inner label (`Level.Plan.DescF`, `Level/Inv.lean`). The description data of the circuit are
computed from **counted families** of annotated programs on the ranks of the labels:

* `Fam F h`: the counted families `ℕ → ℕ → ℕ → ℕ → Cnt (ATr F h)` (row, column, internal and
  inner label ranks); **`Rep d desc`**: the family `d` computes the selection `desc` with correct
  annotations (`AnnOK`);
* `chLabC`, `chLabC_val`: the parts of a child label (`chInt`, `chInn`, `chDir`) from its rank;
* `rootF`, **`rep_rootF`**: the family of the root call (Section 7.5) from counted annotated
  programs on the external label: it computes `RtSel.rootDesc (RtSel.labRt L xs)` (row part of
  `L − ⌊L/2⌋` bits, column part of `⌊L/2⌋` bits);
* `childF`, **`rep_childF`**: the family of the child calls of a time slot of an invocation: it
  computes `IChild.childDesc` (Eq. (221)), the child being selected by the counted compact table
  `kidC` of the colour of the slot or of the reversed slot;
* `leafDR`, **`leafDR_val`**: the bits of the leaf strings of a family at height zero, the data
  of the leaf-level call in the form required by `PrgLeaf.leafCR_val_leafC`.

The costs are in `Gen/DscFamCost.lean`.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Gen

namespace Dsc

open Exec Graded.Round Graded.Level Graded.Sec5 Graded.Prog

/-! ### Counted families of annotated programs -/

section Fam

variable {l : ℕ} (F : SeedFamily l)

/-- **The counted families of annotated programs at height `h`**, on the ranks of the row, the
column, the internal label and the inner label of a call. -/
abbrev Fam (h : ℕ) : Type := ℕ → ℕ → ℕ → ℕ → Cnt (ATr F h)

variable (P : Plan l) (hl : 4095 ≤ l)

/-- **A family computes the selected programs `desc` of a call** (`Plan.DescF`): at the ranks
of every outer label `(r, c, i)` and inner label `v`, its value forgets to `desc r c i v` and is
correctly annotated. -/
def Rep {h Lr Lc Li : ℕ} (d : Fam F h) (desc : P.DescF (F := F) h Lr Lc Li) : Prop :=
  ∀ (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (i : Bits (Fin Li)) (v : Bits (Fin (P.Lin h))),
    forgetA F h (d (Rk.rk r) (Rk.rk c) (Rk.rk i) (Rk.rk v)).val = desc r c i v ∧
      AnnOK F P hl h (d (Rk.rk r) (Rk.rk c) (Rk.rk i) (Rk.rk v)).val

end Fam

section ChLab

/-- **The parts of a child label** of rank `y` (`chInt`, `chInn`, `chDir`): the internal label
(the `Li` low bits), the inner label (the next `Ln` bits) and the direction (the top bit). -/
def chLabC (Li Ln y : ℕ) : Cnt (ℕ × ℕ × ℕ) := do
  let pI ← pow2C Li
  let pN ← pow2C Ln
  let ir ← modC y pI
  let y' ← divC y pI
  let vr ← modC y' pN
  let dr ← divC y' pN
  pure (ir, vr, dr)

/-- A child label is its internal label, its inner label and its direction, appended. -/
lemma chLab_append {Li Ln : ℕ} (y : Bits (Fin (Li + Ln + 1))) :
    y = Fin.append (Fin.append (chInt y) (chInn y)) (fun _ : Fin 1 => chDir y) := by
  funext k
  refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k
  · rw [Fin.append_left]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k'
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]; rfl
  · rw [Fin.append_right]
    have : k' = 0 := Fin.fin_one_eq_zero k'
    subst this
    rfl

/-- **The rank of a child label** from its parts. -/
lemma rk_chLab {Li Ln : ℕ} (y : Bits (Fin (Li + Ln + 1))) :
    ((Rk.rk y : Fin (Rk.card (Bits (Fin (Li + Ln + 1))))) : ℕ) =
      ((Rk.rk (chInt y) : Fin (Rk.card (Bits (Fin Li)))) : ℕ) +
        2 ^ Li * (((Rk.rk (chInn y) : Fin (Rk.card (Bits (Fin Ln)))) : ℕ) +
          2 ^ Ln * (chDir y).toNat) := by
  conv_lhs => rw [chLab_append y]
  rw [PrgLeaf.rk_append, PrgLeaf.rk_append, rk_bits_sum (fun _ : Fin 1 => chDir y)]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, pow_zero, mul_one,
    Finset.sum_singleton]
  ring

theorem chLabC_val {Li Ln : ℕ} (y : Bits (Fin (Li + Ln + 1))) :
    (chLabC Li Ln (Rk.rk y : Fin (Rk.card (Bits (Fin (Li + Ln + 1)))))).val =
      (((Rk.rk (chInt y) : Fin (Rk.card (Bits (Fin Li)))) : ℕ),
        ((Rk.rk (chInn y) : Fin (Rk.card (Bits (Fin Ln)))) : ℕ), (chDir y).toNat) := by
  have h1 := rk_bits_lt (chInt y)
  have h2 := rk_bits_lt (chInn y)
  have hd : (chDir y).toNat < 2 := Bool.toNat_lt _
  simp only [chLabC, val_bind, pow2C_val, modC_val, divC_val, val_pure, rk_chLab y]
  have p1 := Nat.two_pow_pos Li
  have p2 := Nat.two_pow_pos Ln
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · simp only
    rw [Nat.add_mul_div_left _ _ p1, Nat.div_eq_of_lt h1, zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h2]
  · simp only
    rw [Nat.add_mul_div_left _ _ p1, Nat.div_eq_of_lt h1, zero_add, Nat.add_mul_div_left _ _ p2,
      Nat.div_eq_of_lt h2, zero_add]

end ChLab

section FamDefs

variable {l : ℕ} (F : SeedFamily l) (R : PlanR)

/-- **The root family** (Section 7.5) from counted annotated programs `xsR` on the ranks of
the external label of `L` bits: at the row and column of ranks `r`, `c` the program of the
label of rank `r + 2^{L - ⌊L/2⌋} c`, whatever the internal and inner labels
(`RtSel.rootDesc` of `RtSel.labRt`). -/
def rootF {h : ℕ} (L : ℕ) (xsR : ℕ → Cnt (ATr F h)) : Fam F h := fun r c _ _ => do
  let hL ← divC L 2
  let Lr ← subC L hL
  let p ← pow2C Lr
  let t ← mulC p c
  let y ← addN r t
  xsR y

/-- **The child family of the time slot `i`** (`IChild.childDesc`): at the child label of rank
`y` (internal label, inner label of `Lin (h + 1)` bits, direction), the child of the program of
the parent family selected by the compact table of the colour of slot `i` (forward, rank `i`) or
of slot `i.rev` (adjoint, rank `2^{hcL} − 1 − i`). The row and column are those of the parent;
`Lr`, `Lc` are not read. -/
def childF (h _Lr _Lc Li : ℕ) (d : Fam F (h + 1)) (i : Fin (2 ^ hcL l h)) : Fam F h :=
  fun r c y v => do
    let Ln ← R.LinR (h + 1)
    let z ← chLabC Li Ln y
    let x ← d r c z.1 z.2.1
    let dir ← eqN z.2.2 1
    let tr ← if dir then (do
        let ph ← pow2C (hcL l h)
        let m ← subC ph 1
        subC m i) else pure (i : ℕ)
    kidC F R h x.2.2 tr v

/-- **The bits of the leaf strings of a family at height zero** on the ranks of the labels: the
data of the leaf-level call (`PrgLeaf.leafCR`). -/
def leafDR (d : Fam F 0) (r c i a k : ℕ) : Cnt Bool := do
  let x ← d r c i a
  leafBitC F x k

end FamDefs

section FamVal

variable {l : ℕ} (F : SeedFamily l) {R : PlanR} {P : Plan l} (hl : 4095 ≤ l)

/-- Relabelling the positions of a bit string by a cast does not change its rank. -/
lemma rk_comp_finCongr {n m : ℕ} (e : n = m) (g : Bits (Fin n)) :
    ((Rk.rk (g ∘ (finCongr e).symm) : Fin (Rk.card (Bits (Fin m)))) : ℕ) =
      ((Rk.rk g : Fin (Rk.card (Bits (Fin n)))) : ℕ) := by
  subst e
  rfl

/-- **The root family computes the root programs** `RtSel.rootDesc (RtSel.labRt L xs)`. -/
theorem rep_rootF {h : ℕ} (L : ℕ) (xs : Bits (Fin L) → FDesc F h)
    (xsR : ℕ → Cnt (ATr F h))
    (hxs : ∀ y : Bits (Fin L), forgetA F h (xsR (Rk.rk y)).val = xs y ∧
      AnnOK F P hl h (xsR (Rk.rk y)).val) :
    Rep F P hl (rootF F L xsR)
      (RtSel.rootDesc P h (L - L / 2) (L / 2) (RtSel.labRt L xs)) := by
  intro r c i v
  have e : (rootF F L xsR (Rk.rk r : Fin (Rk.card (Bits (Fin (L - L / 2)))))
      (Rk.rk c : Fin (Rk.card (Bits (Fin (L / 2))))) (Rk.rk i : Fin (Rk.card (Bits (Fin 0))))
      (Rk.rk v : Fin (Rk.card (Bits (Fin (P.Lin h)))))).val =
      (xsR (Rk.rk (Fin.append r c ∘ (finCongr (RtSel.splitL L)).symm) :
        Fin (Rk.card (Bits (Fin L))))).val := by
    simp only [rootF, val_bind, divC_val, subC_val, pow2C_val, mulC_val, addN_val]
    rw [rk_comp_finCongr, PrgLeaf.rk_append]
  rw [e]
  exact hxs _

/-- **The child families compute the child programs** (`IChild.childDesc`). -/
theorem rep_childF (hR : R.OK P) (h Lr Lc Li : ℕ) (d : Fam F (h + 1))
    (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (hd : Rep F P hl d desc) (i : Fin (2 ^ hcL l h)) :
    Rep F P hl (childF F R h Lr Lc Li d i) (childDesc P hl h Lr Lc Li desc i) := by
  intro r c y v
  obtain ⟨hf, hok⟩ := hd r c (chInt y) (chInn y)
  set x := (d (Rk.rk r : Fin (Rk.card (Bits (Fin Lr)))) (Rk.rk c : Fin (Rk.card (Bits (Fin Lc))))
    (Rk.rk (chInt y) : Fin (Rk.card (Bits (Fin Li))))
    (Rk.rk (chInn y) : Fin (Rk.card (Bits (Fin (P.Lin (h + 1))))))).val with hx
  set t := if chDir y then colF l h i.rev else colF l h i with ht
  have htr : ((Rk.rk t : Fin (Rk.card (Fin (hcL l h) → Bool))) : ℕ) =
      if chDir y then 2 ^ hcL l h - 1 - (i : ℕ) else (i : ℕ) := by
    rw [ht]
    cases chDir y
    · simp only [Bool.false_eq_true, if_false, rk_colF]
    · simp only [if_true, rk_colF, Fin.val_rev]
      omega
  have e : (childF F R h Lr Lc Li d i (Rk.rk r : Fin (Rk.card (Bits (Fin Lr))))
      (Rk.rk c : Fin (Rk.card (Bits (Fin Lc)))) (Rk.rk y : Fin (Rk.card (Bits (Fin (Lch P h Li)))))
      (Rk.rk v : Fin (Rk.card (Bits (Fin (P.Lin h)))))).val =
      (kidC F R h x.2.2 (Rk.rk t : Fin (Rk.card (Fin (hcL l h) → Bool)))
        (Rk.rk v : Fin (Rk.card (Bits (Fin (P.Lin h)))))).val := by
    have hy := chLabC_val (Li := Li) (Ln := P.Lin (h + 1)) y
    simp only [childF, val_bind, hR.Lin]
    rw [hy]
    simp only [eqN_val]
    rw [htr]
    cases chDir y
    · simp only [Bool.toNat_false, Bool.false_eq_true, if_false]
      rfl
    · simp only [Bool.toNat_true, if_true, decide_true, val_bind, subC_val, pow2C_val]
      rfl
  rw [e, kidC_val F hl hR h x.2.2 t v]
  refine ⟨?_, hok.2 _⟩
  show (forgetA F (h + 1) x).2 (cellA P hl h t v) = _
  rw [hf, ← childFam_eq]
  rfl

/-- **The leaf data of a family at height zero** (the hypothesis of `PrgLeaf.leafCR_val_leafC`):
bit `k` of the leaf string selected by the labels. -/
theorem leafDR_val {Lr Lc Li : ℕ} (d : Fam F 0) (desc : P.DescF (F := F) 0 Lr Lc Li)
    (hd : Rep F P hl d desc) (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (i : Bits (Fin Li))
    (a : Bits (Fin (P.Lin 0))) (k : Fin (KL l)) :
    (leafDR F d (Rk.rk r : Fin (Rk.card (Bits (Fin Lr)))) (Rk.rk c : Fin (Rk.card (Bits (Fin Lc))))
      (Rk.rk i : Fin (Rk.card (Bits (Fin Li))))
      (Rk.rk a : Fin (Rk.card (Bits (Fin (P.Lin 0))))) k).val = desc r c i a k := by
  simp only [leafDR, val_bind]
  rw [leafBitC_val, ← (hd r c i a).1]
  rfl

end FamVal

end Dsc

end Gen

end Graded
