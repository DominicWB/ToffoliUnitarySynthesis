import GradedSynthesis.Gen.ColNode
import GradedSynthesis.Colour.Branch
import GradedSynthesis.Colour.Refl
import GradedSynthesis.Colour.ChainX

/-!
# Counted generation of the Boolean programs of a colour operation (Sections 4.2–4.4 and 7.2)

The classical controls of one colour operation are Boolean straight-line programs placed on the
colour wires (`Colour.ploadC`): the branch controls (`Colour.brQ`, Eq. (65)), the colour test
(`Colour.colQ`) and the test of the cleared signal wires before the reflection (`Colour.andQ`).
Their generators on wire numbers (`Gen/Reg.lean`), in the namespace `Gen.ColourP`:

* `ColourP.ploadCR`: a program placed on input wires `inp` and output and work wires `outw`
  (`Colour.ploadC`), from the ranked gate list of the program and the ranks of its output signals
  (`ploadCR_val`, `ploadCR_cost_le`);
* the branch controls: `brGatesR` (the literal gate list `brGates df`), `brOutR` (the output
  signals `brOut`), `brQGatesR` (the ranked gates of `brQ df`, `brQGatesR_val`), the output ranks
  (`brQ_outR_val`) and the input order `eIB`, which is the rank (`eIB_val`, `rk_eIB_symm`);
* the colour test: `tNR` (the colour bit `tN h t i` from a counted colour `tR`), `accQR`
  (`accQ`), `colQGatesR` (`colQGates h t`), `colQGatesRk` (the ranked gates of `colQ h t`),
  `colQOutR` (its output rank), and `eIQ`, which is the rank (`eIQR`);
* the reflection test: `accAR` (`accA`), `andGatesR` (`andGates n`), `andQGatesRk` (the ranked
  gates of `andQ n`), `andQOutR`, and `eIA`, which is the rank (`eIAR`);
* the chains of consumers `Colour.chainX c cs` sequence the circuits `c i` of the members
  (`chainX_eq_foldr`); they contain measurements and are not gate lists.

Every value lemma states equality with the abstract object (for gate lists: relabelled by any
numbering `f` computed by the families); every cost lemma is an explicit bound.
-/

namespace Graded

namespace Gen

open Exec

namespace ColourP

/-! ### Programs placed on a wire set -/

section Place

variable {I K' : Type} [Rk I] [Rk K']

/-- **The counted placed program** (`Colour.ploadC inp outw B`): the compiled program with ranked
gates `gl` and output signal ranks `outRk`, on the input wires `inR` (on the ranks of `I`) and the
output and work wires `outwR` (on the ranks of `K' ⊕ Fin ng`: the outputs `0, …, |K'| − 1`, then
the work wires). -/
def ploadCR (nI ng nK : ℕ) (inR outwR outRk : ℕ → Cnt ℕ) (gl : List (BGate ℕ)) :
    Cnt (List (Gate ℕ)) :=
  Node.bloadIR nI ng nK inR (fun a => do let r ← addN nK a; outwR r) outwR outRk gl

/-- **The placed program, relabelled by `f`.** -/
theorem ploadCR_val {ι : Type} [Enum K'] [RkOrd K'] {ng : ℕ} (inp : I → ι)
    (outw : K' ⊕ Fin ng → ι) (B : BProg I ng K') (f : ι → ℕ) (inR outwR outRk : ℕ → Cnt ℕ)
    (hin : ∀ i : I, (inR (Rk.rk i)).val = f (inp i))
    (houtw : ∀ v : K' ⊕ Fin ng, (outwR (Rk.rk v)).val = f (outw v))
    (houtRk : ∀ o : K', (outRk (Rk.rk o)).val = Rk.rk (B.out o))
    {nI nK : ℕ} (hnI : nI = Rk.card I) (hnK : nK = Rk.card K') :
    (ploadCR nI ng nK inR outwR outRk (BProg.rkGates B)).val =
      (Graded.Colour.ploadC inp outw B).map (Gate.map f) := by
  rw [Graded.Colour.ploadC, gateMap_comp]
  refine Node.bloadIR_val id B (f ∘ Sum.elim inp outw) inR _ outwR outRk (fun i => hin i)
    (fun a => ?_) (fun o => houtw (.inl o)) houtRk hnI hnK
  subst hnK
  simp only [val_bind, addN_val]
  exact houtw (.inr a)

lemma length_ploadCR_le (nI ng nK : ℕ) (inR outwR outRk : ℕ → Cnt ℕ) (gl : List (BGate ℕ)) :
    (ploadCR nI ng nK inR outwR outRk gl).val.length ≤ 8 * gl.length + nK :=
  Node.length_bloadIR_le _ _ _ _ _ _ _ _

/-- **The cost of the placed program**: for `|gl| = ng` gates with signal ranks below `nI + ng`,
output signal ranks below `nI + ng` costing at most `co`, families costing at most `c` and
`nI + ng + nK < 2^Z`. -/
theorem ploadCR_cost_le {Z : ℕ} (nI ng nK : ℕ) (inR outwR outRk : ℕ → Cnt ℕ)
    (gl : List (BGate ℕ)) (c co : ℕ) (hgl : gl.length = ng) (hZ : nI + ng + nK < 2 ^ Z)
    (hsig : ∀ g ∈ gl, g.a < nI + ng ∧ g.b < nI + ng)
    (houtRk : ∀ r, r < nK → (outRk r).cost ≤ co ∧ (outRk r).val < nI + ng)
    (hin : ∀ r, r < nI → (inR r).cost ≤ c) (houtw : ∀ r, r < nK + ng → (outwR r).cost ≤ c) :
    (ploadCR nI ng nK inR outwR outRk gl).cost ≤
      (ng + nK + 2) * (co + 3 * c + 17 * cB Z + 20) := by
  have h := Node.bloadIR_cost_le (Z := Z) nI ng nK inR (fun a => do let r ← addN nK a; outwR r)
    outwR outRk gl (c + cB Z) co hgl hZ hsig houtRk (fun r hr => by have := hin r hr; omega)
    (fun a ha => by
      simp only [cost_bind, addN_cost, addN_val]
      have h1 : cN nK a ≤ cB Z := cN_le_cB (by omega) (by omega)
      have h2 := houtw (nK + a) (by omega)
      omega)
    (fun o ho => by have := houtw o (by omega); omega)
  calc (ploadCR nI ng nK inR outwR outRk gl).cost
      ≤ (ng + nK + 2) * (co + 3 * (c + cB Z) + 14 * cB Z + 20) := h
    _ = (ng + nK + 2) * (co + 3 * c + 17 * cB Z + 20) := by ring

end Place

/-! ### The branch controls -/

section Branch

/-- **The counted branch-control gates** (`Colour.brGates df`): the literal list of 23 gates. -/
def brGatesR (df : Bool) : Cnt (List (BGate ℕ)) := litC (Graded.Colour.brGates df)

@[simp] lemma brGatesR_val (df : Bool) : (brGatesR df).val = Graded.Colour.brGates df :=
  litC_val _

@[simp] lemma brGatesR_cost (df : Bool) : (brGatesR df).cost = 23 := by
  rw [brGatesR, litC_cost, Graded.Colour.length_brGates]

/-- **The counted output signals of the branch controls** (`Colour.brOut`): a table lookup. -/
def brOutR (r : ℕ) : Cnt ℕ := do
  tick 1
  pure (match r with
    | 0 => 19
    | 1 => 23
    | 2 => 24
    | 3 => 25
    | 4 => 27
    | _ => 30)

lemma brOutR_val (o : Fin 6) : (brOutR o).val = Graded.Colour.brOut o := by
  fin_cases o <;> rfl

@[simp] lemma brOutR_cost (r : ℕ) : (brOutR r).cost = 1 := rfl

lemma brOutR_lt (r : ℕ) : (brOutR r).val < 31 := by
  simp only [brOutR, val_bind, val_pure]
  split <;> omega

/-- The signals read by the branch-control gates lie below `31`. -/
lemma brGates_sig_lt (df : Bool) :
    ∀ g ∈ Graded.Colour.brGates df, g.a < 31 ∧ g.b < 31 := by
  cases df <;> decide

/-- **The counted ranked gates of the branch-control program** (`Colour.brQ df`). -/
def brQGatesR (df : Bool) : Cnt (List (BGate ℕ)) := do
  let gs ← brGatesR df
  Micro.SLP.toBProgGatesR 8 gs

theorem brQGatesR_val (df : Bool) :
    (brQGatesR df).val = BProg.rkGates (Graded.Colour.brQ df) := by
  simp only [brQGatesR, val_bind, brGatesR_val]
  exact Micro.SLP.toBProgGatesR_val 8 _ Graded.Colour.brOut _

lemma length_brQGatesR (df : Bool) : (brQGatesR df).val.length = 23 := by
  rw [brQGatesR_val, BProg.length_rkGates, Graded.Colour.length_brGates]

/-- The signal ranks of the ranked branch-control gates lie below `8 + 23`. -/
lemma brQGatesR_sig_lt (df : Bool) :
    ∀ g ∈ (brQGatesR df).val, g.a < 8 + 23 ∧ g.b < 8 + 23 := by
  intro g hg
  simp only [brQGatesR, val_bind, brGatesR_val] at hg
  have := Micro.SLP.toBProgGatesR_sig_lt 8 (Graded.Colour.brGates df) g hg
  rwa [Graded.Colour.length_brGates] at this

/-- **The output ranks of the branch-control program** are given by `brOutR`. -/
theorem brQ_outR_val (df : Bool) (o : Fin 6) :
    (brOutR (Rk.rk o)).val = (Rk.rk ((Graded.Colour.brQ df).out o) : ℕ) := by
  rw [Rk.rk_fin, brOutR_val]
  exact (Micro.SLP.rk_toBProg_out 8 (Graded.Colour.brGates df) Graded.Colour.brOut _ o).symm

/-- The cost of the ranked branch-control gates, for `31 < 2^Z`. -/
theorem brQGatesR_cost_le {Z : ℕ} (df : Bool) (hZ : 31 < 2 ^ Z) :
    (brQGatesR df).cost ≤ 23 * (3 * cB Z + 2) := by
  simp only [brQGatesR, cost_bind, brGatesR_cost, brGatesR_val]
  have := Micro.SLP.toBProgGatesR_cost_le (Z := Z) 8 (Graded.Colour.brGates df)
    (by rw [Graded.Colour.length_brGates]; omega)
    (fun g hg => by have := brGates_sig_lt df g hg; omega)
  rw [Graded.Colour.length_brGates] at this
  omega

/-- **The input order of the branch controls is the rank**: `eIB c = rk c`. -/
lemma eIB_val (c : Fin 2 ⊕ (Fin 2 ⊕ Fin 4)) :
    ((Graded.Colour.eIB c : Fin 8) : ℕ) = (Rk.rk c : ℕ) := by
  rcases c with i | i | i <;> rfl

lemma rk_eIB_symm (i : Fin 8) : (Rk.rk (Graded.Colour.eIB.symm i) : ℕ) = i := by
  rw [← eIB_val, Equiv.apply_symm_apply]

/-- **The counted input order of the branch controls**: the identity on ranks. -/
def eIBR (r : ℕ) : Cnt ℕ := pure r

lemma eIBR_val (c : Fin 2 ⊕ (Fin 2 ⊕ Fin 4)) :
    (eIBR (Rk.rk c)).val = ((Graded.Colour.eIB c : Fin 8) : ℕ) := (eIB_val c).symm

@[simp] lemma eIBR_cost (r : ℕ) : (eIBR r).cost = 0 := rfl

end Branch

/-! ### The colour test -/

section ColQ

/-- **The counted colour bit** `tN h t i`: bit `i` of the colour given by the counted family `tR`
on `0, …, h − 1`, and `false` beyond. -/
def tNR (h : ℕ) (tR : ℕ → Cnt Bool) (i : ℕ) : Cnt Bool := do
  let c ← ltC i h
  if c then tR i else pure false

lemma tNR_val {h : ℕ} (t : Fin h → Bool) (tR : ℕ → Cnt Bool)
    (ht : ∀ i : Fin h, (tR i).val = t i) (i : ℕ) :
    (tNR h tR i).val = Graded.Colour.tN h t i := by
  unfold tNR Graded.Colour.tN
  by_cases hi : i < h
  · simp only [val_bind, ltC_val, decide_eq_true hi, if_true, dif_pos hi]
    exact ht ⟨i, hi⟩
  · simp only [val_bind, ltC_val, decide_eq_false hi, Bool.false_eq_true, if_false, dif_neg hi,
      val_pure]

lemma tNR_cost_le {Z : ℕ} (h : ℕ) (tR : ℕ → Cnt Bool) (ct : ℕ) {i : ℕ} (hi : i < 2 ^ Z)
    (hh : h < 2 ^ Z) (ht : ∀ i, i < h → (tR i).cost ≤ ct) : (tNR h tR i).cost ≤ cB Z + ct := by
  have h1 : cN i h ≤ cB Z := cN_le_cB hi hh
  simp only [tNR, cost_bind, ltC_cost, ltC_val]
  by_cases hc : i < h
  · rw [if_pos (decide_eq_true hc)]
    have := ht i hc
    omega
  · rw [if_neg (by simpa using hc)]
    simp only [cost_pure]
    omega

/-- **The counted accumulator signal** `accQ h b` of the `AND` chain of the colour test. -/
def accQR (h : ℕ) : ℕ → Cnt ℕ
  | 0 => pure 0
  | b + 1 => do
    let h2 ← mulC 2 h
    let s ← addN h2 1
    let s' ← addN s h
    addN s' b

@[simp] lemma accQR_val (h b : ℕ) : (accQR h b).val = Graded.Colour.accQ h b := by
  cases b <;> rfl

lemma accQR_cost_le {Z : ℕ} (h b : ℕ) (hZ : 3 * h + 1 + b < 2 ^ Z) :
    (accQR h b).cost ≤ 4 * cB Z := by
  cases b with
  | zero => simp [accQR]
  | succ b =>
    simp only [accQR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
    have h1 : cN 2 h ≤ cB Z := cN_le_cB (by omega) (by omega)
    have h2 : cN (2 * h) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
    have h3 : cN (2 * h + 1) h ≤ cB Z := cN_le_cB (by omega) (by omega)
    have h4 : cN (2 * h + 1 + h) b ≤ cB Z := cN_le_cB (by omega) (by omega)
    omega

/-- **The counted colour-test gates** (`Colour.colQGates h t`), the colour given by the counted
family `tR` on `0, …, h − 1`: `h` comparisons, then the `AND` chain. -/
def colQGatesR (h : ℕ) (tR : ℕ → Cnt Bool) : Cnt (List (BGate ℕ)) := do
  let is ← Gen.rangeC h
  let l₁ ← mapC (fun i => do
    let a ← addN 1 i
    let s ← addN 1 h
    let b ← addN s i
    let ti ← tNR h tR i
    let nt ← bnotC ti
    pure (⟨a, b, nt, true, true, false⟩ : BGate ℕ)) is
  let l₂ ← mapC (fun i => do
    let a ← accQR h i
    let h2 ← mulC 2 h
    let s ← addN h2 1
    let b ← addN s i
    pure (Micro.SLP.gAnd a b)) is
  appendC l₁ l₂

theorem colQGatesR_val {h : ℕ} (t : Fin h → Bool) (tR : ℕ → Cnt Bool)
    (ht : ∀ i : Fin h, (tR i).val = t i) : (colQGatesR h tR).val = Graded.Colour.colQGates h t := by
  simp only [colQGatesR, val_bind, mapC_val, rangeC_val', addN_val, bnotC_val, tNR_val t tR ht,
    accQR_val, mulC_val, val_pure, appendC_val, Graded.Colour.colQGates]

lemma length_colQGatesR (h : ℕ) (tR : ℕ → Cnt Bool) : (colQGatesR h tR).val.length = 2 * h := by
  simp only [colQGatesR, val_bind, mapC_val, rangeC_val', appendC_val, List.length_append,
    List.length_map, List.length_range]
  ring

/-- The signals read by the colour-test gates lie below `4h + 2`. -/
lemma colQGates_sig_lt (h : ℕ) (t : Fin h → Bool) :
    ∀ g ∈ Graded.Colour.colQGates h t, g.a < 4 * h + 2 ∧ g.b < 4 * h + 2 := by
  intro g hg
  simp only [Graded.Colour.colQGates, List.mem_append, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · simp only
    omega
  · simp only [Micro.SLP.gAnd]
    have := Graded.Colour.accQ_lt h i
    omega

/-- The cost of the colour-test gates, for `4h + 2 < 2^Z` and a colour family costing at most
`ct`. -/
theorem colQGatesR_cost_le {Z : ℕ} (h : ℕ) (tR : ℕ → Cnt Bool) (ct : ℕ) (hZ : 4 * h + 2 < 2 ^ Z)
    (ht : ∀ i, i < h → (tR i).cost ≤ ct) :
    (colQGatesR h tR).cost ≤ (h + 1) * (12 * cB Z + ct + 4) := by
  simp only [colQGatesR, cost_bind, appendC_cost, mapC_val, List.length_map]
  have hr := rangeC_cost_le' (n := h) (Z := Z) (by omega)
  have hlen : (Gen.rangeC h).val.length = h := by rw [rangeC_val', List.length_range]
  have hmem : ∀ i ∈ (Gen.rangeC h).val, i < h := fun i hi => by
    rw [rangeC_val', List.mem_range] at hi; exact hi
  have h1 := mapC_cost_le (fun i => do
    let a ← addN 1 i
    let s ← addN 1 h
    let b ← addN s i
    let ti ← tNR h tR i
    let nt ← bnotC ti
    pure (⟨a, b, nt, true, true, false⟩ : BGate ℕ)) (Gen.rangeC h).val (B := 4 * cB Z + ct + 1)
    (fun i hi => by
      have hi' := hmem i hi
      simp only [cost_bind, addN_cost, addN_val, bnotC_cost, cost_pure]
      have c1 : cN 1 i ≤ cB Z := cN_le_cB (by omega) (by omega)
      have c2 : cN 1 h ≤ cB Z := cN_le_cB (by omega) (by omega)
      have c3 : cN (1 + h) i ≤ cB Z := cN_le_cB (by omega) (by omega)
      have c4 := tNR_cost_le (Z := Z) h tR ct (i := i) (by omega) (by omega) ht
      omega)
  have h2 := mapC_cost_le (fun i => do
    let a ← accQR h i
    let h2 ← mulC 2 h
    let s ← addN h2 1
    let b ← addN s i
    pure (Micro.SLP.gAnd a b)) (Gen.rangeC h).val (B := 7 * cB Z) (fun i hi => by
      have hi' := hmem i hi
      simp only [cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, cost_pure]
      have c1 := accQR_cost_le (Z := Z) h i (by omega)
      have c2 : cN 2 h ≤ cB Z := cN_le_cB (by omega) (by omega)
      have c3 : cN (2 * h) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
      have c4 : cN (2 * h + 1) i ≤ cB Z := cN_le_cB (by omega) (by omega)
      omega)
  rw [hlen] at h1 h2
  rw [hlen]
  nlinarith

/-- **The counted ranked gates of the colour-test program** (`Colour.colQ h t`). -/
def colQGatesRk (h : ℕ) (tR : ℕ → Cnt Bool) : Cnt (List (BGate ℕ)) := do
  let gs ← colQGatesR h tR
  let h2 ← mulC 2 h
  let n ← addN h2 1
  Micro.SLP.toBProgGatesR n gs

theorem colQGatesRk_val {h : ℕ} (t : Fin h → Bool) (tR : ℕ → Cnt Bool)
    (ht : ∀ i : Fin h, (tR i).val = t i) :
    (colQGatesRk h tR).val = BProg.rkGates (Graded.Colour.colQ h t) := by
  simp only [colQGatesRk, val_bind, colQGatesR_val t tR ht, mulC_val, addN_val]
  exact Micro.SLP.toBProgGatesR_val (2 * h + 1) _ (fun _ => Graded.Colour.accQ h h) _

lemma length_colQGatesRk (h : ℕ) (tR : ℕ → Cnt Bool) :
    (colQGatesRk h tR).val.length = 2 * h := by
  simp only [colQGatesRk, val_bind, mulC_val, addN_val, Micro.SLP.length_toBProgGatesR,
    length_colQGatesR]

lemma colQGatesRk_sig_lt (h : ℕ) (tR : ℕ → Cnt Bool) :
    ∀ g ∈ (colQGatesRk h tR).val, g.a < (2 * h + 1) + 2 * h ∧ g.b < (2 * h + 1) + 2 * h := by
  intro g hg
  simp only [colQGatesRk, val_bind, mulC_val, addN_val] at hg
  have := Micro.SLP.toBProgGatesR_sig_lt (2 * h + 1) (colQGatesR h tR).val g hg
  rwa [length_colQGatesR] at this

/-- The cost of the ranked colour-test gates, for `4h + 2 < 2^Z`. -/
theorem colQGatesRk_cost_le {Z : ℕ} (h : ℕ) (tR : ℕ → Cnt Bool) (ct : ℕ)
    (hZ : 4 * h + 2 < 2 ^ Z) (ht : ∀ i, i < h → (tR i).cost ≤ ct) :
    (colQGatesRk h tR).cost ≤ (h + 1) * (20 * cB Z + ct + 8) := by
  simp only [colQGatesRk, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
  have h1 := colQGatesR_cost_le (Z := Z) h tR ct hZ ht
  have c2 : cN 2 h ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c3 : cN (2 * h) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have hsig : ∀ g ∈ (colQGatesR h tR).val, g.a < 2 ^ Z ∧ g.b < 2 ^ Z := by
    intro g hg
    obtain ⟨t, ht'⟩ : ∃ t : Fin h → Bool, ∀ i : Fin h, (tR i).val = t i :=
      ⟨fun i => (tR i).val, fun _ => rfl⟩
    rw [colQGatesR_val t tR ht'] at hg
    have := colQGates_sig_lt h t g hg
    omega
  have h4 := Micro.SLP.toBProgGatesR_cost_le (Z := Z) (2 * h + 1) (colQGatesR h tR).val
    (by rw [length_colQGatesR]; omega) hsig
  rw [length_colQGatesR] at h4
  nlinarith

/-- **The counted output rank of the colour-test program**: `accQ h h` for its single output. -/
def colQOutR (h : ℕ) (_r : ℕ) : Cnt ℕ := accQR h h

theorem colQ_outR_val {h : ℕ} (t : Fin h → Bool) (o : Fin 1) :
    (colQOutR h (Rk.rk o)).val = (Rk.rk ((Graded.Colour.colQ h t).out o) : ℕ) := by
  rw [colQOutR, accQR_val]
  exact (Micro.SLP.rk_toBProg_out (2 * h + 1) (Graded.Colour.colQGates h t)
    (fun _ => Graded.Colour.accQ h h) _ o).symm

lemma colQOutR_cost_le {Z : ℕ} (h r : ℕ) (hZ : 4 * h + 1 < 2 ^ Z) :
    (colQOutR h r).cost ≤ 4 * cB Z :=
  accQR_cost_le h h (by omega)

lemma colQOutR_lt (h r : ℕ) : (colQOutR h r).val < (2 * h + 1) + 2 * h := by
  rw [colQOutR, accQR_val]
  cases h with
  | zero => simp [Graded.Colour.accQ]
  | succ b => simp only [Graded.Colour.accQ]; omega

/-- **The input order of the colour test is the rank**: `eIQ h c = rk c`. -/
lemma eIQ_val (h : ℕ) (c : Fin 1 ⊕ (Fin h ⊕ Fin h)) :
    ((Graded.Colour.eIQ h c : Fin (2 * h + 1)) : ℕ) = (Rk.rk c : ℕ) := by
  rcases c with i | i | i
  · have hi : (i : ℕ) = 0 := by have := i.isLt; omega
    have e : i = 0 := Fin.ext hi
    subst e
    rfl
  · rfl
  · show (1 + (h + (i : ℕ))) = 1 + (h + (i : ℕ))
    rfl

lemma rk_eIQ_symm (h : ℕ) (i : Fin (2 * h + 1)) :
    (Rk.rk ((Graded.Colour.eIQ h).symm i) : ℕ) = i := by
  rw [← eIQ_val, Equiv.apply_symm_apply]

/-- **The counted input order of the colour test**: the identity on ranks. -/
def eIQR (r : ℕ) : Cnt ℕ := pure r

lemma eIQR_val (h : ℕ) (c : Fin 1 ⊕ (Fin h ⊕ Fin h)) :
    (eIQR (Rk.rk c)).val = ((Graded.Colour.eIQ h c : Fin (2 * h + 1)) : ℕ) := (eIQ_val h c).symm

@[simp] lemma eIQR_cost (r : ℕ) : (eIQR r).cost = 0 := rfl

end ColQ

/-! ### The test of the cleared signal wires -/

section AndQ

/-- **The counted accumulator signal** `accA n b` of the chain `x₀ ∧ ¬x₁ ∧ … ∧ ¬xₙ`. -/
def accAR (n : ℕ) : ℕ → Cnt ℕ
  | 0 => pure 0
  | b + 1 => do
    let s ← addN 1 n
    addN s b

@[simp] lemma accAR_val (n b : ℕ) : (accAR n b).val = Graded.Colour.accA n b := by
  cases b <;> rfl

lemma accAR_cost_le {Z : ℕ} (n b : ℕ) (hZ : 1 + n + b < 2 ^ Z) :
    (accAR n b).cost ≤ 2 * cB Z := by
  cases b with
  | zero => simp [accAR]
  | succ b =>
    simp only [accAR, cost_bind, addN_cost, addN_val]
    have h1 : cN 1 n ≤ cB Z := cN_le_cB (by omega) (by omega)
    have h2 : cN (1 + n) b ≤ cB Z := cN_le_cB (by omega) (by omega)
    omega

/-- **The counted chain gates** (`Colour.andGates n`). -/
def andGatesR (n : ℕ) : Cnt (List (BGate ℕ)) := do
  let is ← Gen.rangeC n
  mapC (fun i => do
    let a ← accAR n i
    let b ← addN 1 i
    pure (Micro.SLP.gAndN a b)) is

@[simp] theorem andGatesR_val (n : ℕ) : (andGatesR n).val = Graded.Colour.andGates n := by
  simp only [andGatesR, val_bind, mapC_val, rangeC_val', accAR_val, addN_val, val_pure,
    Graded.Colour.andGates]

lemma length_andGatesR (n : ℕ) : (andGatesR n).val.length = n := by
  rw [andGatesR_val, Graded.Colour.length_andGates]

lemma andGates_sig_lt (n : ℕ) :
    ∀ g ∈ Graded.Colour.andGates n, g.a < 2 * n + 1 ∧ g.b < 2 * n + 1 := by
  intro g hg
  simp only [Graded.Colour.andGates, List.mem_map, List.mem_range] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  simp only [Micro.SLP.gAndN]
  have := Graded.Colour.accA_lt n i
  omega

/-- The cost of the chain gates, for `2n + 1 < 2^Z`. -/
theorem andGatesR_cost_le {Z : ℕ} (n : ℕ) (hZ : 2 * n + 1 < 2 ^ Z) :
    (andGatesR n).cost ≤ n * (4 * cB Z + 1) := by
  simp only [andGatesR, cost_bind]
  have hr := rangeC_cost_le' (n := n) (Z := Z) (by omega)
  have hlen : (Gen.rangeC n).val.length = n := by rw [rangeC_val', List.length_range]
  have h1 := mapC_cost_le (fun i => do
    let a ← accAR n i
    let b ← addN 1 i
    pure (Micro.SLP.gAndN a b)) (Gen.rangeC n).val (B := 3 * cB Z) (fun i hi => by
      rw [rangeC_val', List.mem_range] at hi
      simp only [cost_bind, addN_cost, cost_pure]
      have c1 := accAR_cost_le (Z := Z) n i (by omega)
      have c2 : cN 1 i ≤ cB Z := cN_le_cB (by omega) (by omega)
      omega)
  rw [hlen] at h1
  nlinarith

/-- **The counted ranked gates of the chain program** (`Colour.andQ n`). -/
def andQGatesRk (n : ℕ) : Cnt (List (BGate ℕ)) := do
  let gs ← andGatesR n
  let m ← addN 1 n
  Micro.SLP.toBProgGatesR m gs

theorem andQGatesRk_val (n : ℕ) : (andQGatesRk n).val = BProg.rkGates (Graded.Colour.andQ n) := by
  simp only [andQGatesRk, val_bind, andGatesR_val, addN_val]
  exact Micro.SLP.toBProgGatesR_val (1 + n) _ (fun _ => Graded.Colour.accA n n) _

lemma length_andQGatesRk (n : ℕ) : (andQGatesRk n).val.length = n := by
  simp only [andQGatesRk, val_bind, addN_val, Micro.SLP.length_toBProgGatesR, length_andGatesR]

lemma andQGatesRk_sig_lt (n : ℕ) :
    ∀ g ∈ (andQGatesRk n).val, g.a < (1 + n) + n ∧ g.b < (1 + n) + n := by
  intro g hg
  simp only [andQGatesRk, val_bind, addN_val] at hg
  have := Micro.SLP.toBProgGatesR_sig_lt (1 + n) (andGatesR n).val g hg
  rwa [length_andGatesR] at this

/-- The cost of the ranked chain gates, for `2n + 1 < 2^Z`. -/
theorem andQGatesRk_cost_le {Z : ℕ} (n : ℕ) (hZ : 2 * n + 1 < 2 ^ Z) :
    (andQGatesRk n).cost ≤ (n + 1) * (7 * cB Z + 2) := by
  simp only [andQGatesRk, cost_bind, addN_cost, addN_val]
  have h1 := andGatesR_cost_le (Z := Z) n hZ
  have c2 : cN 1 n ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 := Micro.SLP.toBProgGatesR_cost_le (Z := Z) (1 + n) (andGatesR n).val
    (by rw [length_andGatesR]; omega) (fun g hg => by
      rw [andGatesR_val] at hg
      have := andGates_sig_lt n g hg
      omega)
  rw [length_andGatesR] at h3
  nlinarith

/-- **The counted output rank of the chain program**: `accA n n` for its single output. -/
def andQOutR (n : ℕ) (_r : ℕ) : Cnt ℕ := accAR n n

theorem andQ_outR_val (n : ℕ) (o : Fin 1) :
    (andQOutR n (Rk.rk o)).val = (Rk.rk ((Graded.Colour.andQ n).out o) : ℕ) := by
  rw [andQOutR, accAR_val]
  exact (Micro.SLP.rk_toBProg_out (1 + n) (Graded.Colour.andGates n)
    (fun _ => Graded.Colour.accA n n) _ o).symm

lemma andQOutR_cost_le {Z : ℕ} (n r : ℕ) (hZ : 2 * n + 1 < 2 ^ Z) :
    (andQOutR n r).cost ≤ 2 * cB Z :=
  accAR_cost_le n n (by omega)

lemma andQOutR_lt (n r : ℕ) : (andQOutR n r).val < (1 + n) + n := by
  rw [andQOutR, accAR_val]
  cases n with
  | zero => simp [Graded.Colour.accA]
  | succ b => simp only [Graded.Colour.accA]; omega

/-- **The input order of the chain is the rank**: `eIA n c = rk c`. -/
lemma eIA_val (n : ℕ) (c : Fin 1 ⊕ Fin n) :
    ((Graded.Colour.eIA n c : Fin (1 + n)) : ℕ) = (Rk.rk c : ℕ) := by
  rcases c with i | i <;> rfl

lemma rk_eIA_symm (n : ℕ) (i : Fin (1 + n)) :
    (Rk.rk ((Graded.Colour.eIA n).symm i) : ℕ) = i := by
  rw [← eIA_val, Equiv.apply_symm_apply]

/-- **The counted input order of the chain**: the identity on ranks. -/
def eIAR (r : ℕ) : Cnt ℕ := pure r

lemma eIAR_val (n : ℕ) (c : Fin 1 ⊕ Fin n) :
    (eIAR (Rk.rk c)).val = ((Graded.Colour.eIA n c : Fin (1 + n)) : ℕ) := (eIA_val n c).symm

@[simp] lemma eIAR_cost (r : ℕ) : (eIAR r).cost = 0 := rfl

end AndQ

/-! ### Chains of consumers -/

section Chain

/-- **A chain of consumers sequences circuits** (`Colour.chainX`): `chainX c [i₁, …, iₙ]` is
`c i₁ ; c i₂ ; … ; c iₙ`. It is not a gate list: its members are circuits with measurements, so
its description is the sequence of the descriptions of the members. -/
lemma chainX_eq_foldr {ι : Type} {α : Type*} (c : α → Circ ι) (cs : List α) :
    Graded.Colour.chainX c cs = (cs.map c).foldr Circ.seq Circ.stop := by
  induction cs with
  | nil => rfl
  | cons i cs ih => rw [Graded.Colour.chainX, ih]; rfl

end Chain

end ColourP

end Gen

end Graded
