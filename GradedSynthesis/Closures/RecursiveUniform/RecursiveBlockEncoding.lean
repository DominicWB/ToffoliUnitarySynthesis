import GradedSynthesis.GNode.Node4
import GradedSynthesis.Sec2.Fifth
import GradedSynthesis.Endpoint.Statements

/-!
# Recursive block encoding and exact four-scale clean block (Lemmas 4.1 and 4.2)

We index D² unitary programs on a common work register by D = 2^(h+j) block rows
and columns. Each clean block has dimension b = 2^bexp and there are s = 2^h colours.

* `colourSet` partitions the cells by XOR. For any colour, `labelEquiv` bijects the
  binary addresses of length h + 2j with its D²/s cells.
* `uniform_recursive_node` constructs a template for the four-scale circuit. Its
  `UniformBuilt` proof counts exactly three selections per colour before the child
  operators or adaptive selector circuits are given. The rest of the circuit consists of
  elementary gates (`Circ.Elem`), so the circuit is elementary whenever the selectors are.
* `lemma32_exact_recursive` identifies the resulting clean block K with G(2Â), where
  Â = (s / (4D)) C_arr. This identity holds for every input norm.
* `lemma31_recursive_block_encoding` bounds ‖K − Â‖ by (256 / 105) r_s⁴ (2 ‖Â‖)⁵
  when 4 r_s ‖Â‖ ≤ 1/2 and r_s = h + 1.

See `GradedSynthesis.Closures.RecursiveUniform.UniformEncoding` for the combined statement in terms of D, b and s.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8192

namespace Graded

namespace RecursiveBlock

open Logical Prog Node

/-! ### Explicit `s`-set partition of the `D²` cells into `s` colour sets of size `D²/s` -/

section Partition

variable (h j : ℕ)

/-- The colour set of colour `t : Sec2.Col h`: all cells `(p, r)` whose row and column group
indices XOR to `t`. -/
def colourSet (t : Sec2.Col h) : Finset (Bits (FW h j) × Bits (FW h j)) :=
  Finset.univ.filter fun pr => colOf pr.1 pr.2 = t

lemma mem_colourSet {t : Sec2.Col h} {p r : Bits (FW h j)} :
    (p, r) ∈ colourSet h j t ↔ colOf p r = t := by
  simp [colourSet]

/-- Distinct colours yield disjoint cell sets. -/
theorem colourSet_disjoint {t₁ t₂ : Sec2.Col h} (hne : t₁ ≠ t₂) :
    Disjoint (colourSet h j t₁) (colourSet h j t₂) := by
  rw [Finset.disjoint_left]
  intro pr h1 h2
  rw [colourSet, Finset.mem_filter] at h1 h2
  exact hne (h1.2.symm.trans h2.2)

/-- The `s = 2^h` colour sets cover all `D²` cells. -/
theorem colourSet_biUnion :
    Finset.univ.biUnion (colourSet h j) = (Finset.univ : Finset (Bits (FW h j) × Bits (FW h j))) := by
  ext pr
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, colourSet, Finset.mem_filter]
  exact iff_true_intro ⟨colOf pr.1 pr.2, rfl⟩

/-- Canonical bijection between `AltG h j` (size `2^{h + 2j} = D²/s`) and the cells of colour `t`. -/
def altEquiv (t : Sec2.Col h) : AltG h j ≃ {pr : Bits (FW h j) × Bits (FW h j) // pr ∈ colourSet h j t} where
  toFun a := ⟨(a.1, nbr t a.1 a.2), by
    rw [mem_colourSet]
    exact ((eq_nbr_iff t a.1 (nbr t a.1 a.2) a.2).1 rfl).1⟩
  invFun pr := altG pr.1.1 pr.1.2
  left_inv a := by
    ext x
    · rfl
    · simp [altG, nbr]
  right_inv pr := by
    apply Subtype.ext
    have hc : colOf pr.1.1 pr.1.2 = t := (mem_colourSet h j).1 pr.2
    exact Prod.ext rfl ((eq_nbr_iff t pr.1.1 pr.1.2 (pr.1.2 ∘ Sum.inr)).2 ⟨hc, rfl⟩).symm

/-- Every colour set has exact cardinality `2^{h + 2j} = D² / s`. -/
theorem colourSet_card (t : Sec2.Col h) :
    (colourSet h j t).card = 2 ^ (h + 2 * j) := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (altEquiv h j t), card_AltG]

/-- Equivalent multiplicative form: `s · |colourSet t| = D²`. -/
theorem two_pow_mul_colourSet_card (t : Sec2.Col h) :
    2 ^ h * (colourSet h j t).card = (2 ^ (h + j)) ^ 2 := by
  rw [colourSet_card, ← pow_add, ← pow_mul]
  congr 1; ring

end Partition

/-! ### Coherent selection interface for each colour set -/

/-- Canonical wire equivalence `Fin (h + 2 * j) ≃ FW h j ⊕ Fin j` indexing the `D² / s`
programs of one colour set. -/
def altWireEquiv (h j : ℕ) : Fin (h + 2 * j) ≃ (FW h j ⊕ Fin j) :=
  (finCongr (by ring : h + 2 * j = (h + j) + j)).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))

/-- The `D² / s = 2^{h + 2j}` child unitaries belonging to colour `t`, indexed by binary
strings `a : Bits (Fin (h + 2 * j))`. -/
noncomputable def colourProgs {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW]
    [Fintype CD] [DecidableEq CD]
    (V : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Sec2.Col h) :
    Bits (Fin (h + 2 * j)) → Op (CW ⊕ CD) :=
  fun a =>
    let p : Bits (FW h j) := fun x => a ((altWireEquiv h j).symm (.inl x))
    let u : Bits (Fin j) := fun x => a ((altWireEquiv h j).symm (.inr x))
    V p (nbr t p u)

/-- A binary selector label picks precisely one cell of this colour and every cell
occurs once, including the one-element case (no label bits). -/
def labelEquiv (h j : ℕ) (t : Sec2.Col h) :
    Bits (Fin (h + 2 * j)) ≃ {pr // pr ∈ colourSet h j t} :=
  let split : Bits (Fin (h + 2 * j)) ≃ AltG h j :=
    { toFun := fun a => (fun x => a ((altWireEquiv h j).symm (.inl x)),
                         fun x => a ((altWireEquiv h j).symm (.inr x)))
      invFun := fun pu i => Sum.elim pu.1 pu.2 (altWireEquiv h j i)
      left_inv := by
        intro a
        funext i
        dsimp only
        generalize he : altWireEquiv h j i = w
        have hi := (altWireEquiv h j).symm_apply_apply i
        rw [he] at hi
        cases w <;> exact congrArg a hi
      right_inv := by
        intro pu
        apply Prod.ext <;> funext i <;> simp }
  split.trans (altEquiv h j t)

/-- The selected operator is the actual entry at this label, even with repeated programs. -/
theorem colourProgs_label {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW]
    [Fintype CD] [DecidableEq CD]
    (V : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (t : Sec2.Col h) (a : Bits (Fin (h + 2 * j))) :
    colourProgs V t a = V (labelEquiv h j t a).val.1 (labelEquiv h j t a).val.2 := rfl

/-! ### Call-counting circuit builder (`BuiltFrom` and `WCons`) -/

/-- Concrete derivation after plugging in the selectors. This tracks marked calls, and every
unmarked circuit consists of elementary gates.
The stronger `UniformBuilt` derivation also proves that every unmarked circuit is fixed
independently of all selectors. -/
inductive BuiltFrom {h : ℕ} {SelW : Type} {Tsel : Sec2.Col h → Type}
    (cSel : ∀ t : Sec2.Col h, Circ (SelW ⊕ Tsel t)) :
    ∀ {ι : Type}, Circ ι → (Sec2.Col h → ℕ) → Prop where
  | free {ι : Type} (c : Circ ι) (hc : c.Elem) :
      BuiltFrom cSel c (fun _ => 0)
  | call (t : Sec2.Col h) :
      BuiltFrom cSel (cSel t) (fun t' => if t' = t then 1 else 0)
  | seq {ι : Type} {c₁ c₂ : Circ ι} {n₁ n₂ : Sec2.Col h → ℕ} :
      BuiltFrom cSel c₁ n₁ → BuiltFrom cSel c₂ n₂ →
      BuiltFrom cSel (c₁.seq c₂) (fun t => n₁ t + n₂ t)
  | map {ι κ : Type} (f : ι → κ) (hf : Function.Injective f) {c : Circ ι} {n : Sec2.Col h → ℕ} :
      BuiltFrom cSel c n → BuiltFrom cSel (c.map f) n

namespace BuiltFrom

lemma congr {h : ℕ} {SelW : Type} {Tsel : Sec2.Col h → Type}
    {cSel : ∀ t : Sec2.Col h, Circ (SelW ⊕ Tsel t)} {ι : Type} {c : Circ ι}
    {n n' : Sec2.Col h → ℕ} (hb : BuiltFrom cSel c n) (heq : ∀ t, n t = n' t) :
    BuiltFrom cSel c n' := by
  have : n = n' := funext heq
  rwa [← this]

/-- A circuit built from elementary selectors is elementary. -/
theorem elem {h : ℕ} {SelW : Type} {Tsel : Sec2.Col h → Type}
    {cSel : ∀ t : Sec2.Col h, Circ (SelW ⊕ Tsel t)} {ι : Type} {c : Circ ι}
    {n : Sec2.Col h → ℕ} (hb : BuiltFrom cSel c n) (hs : ∀ t, (cSel t).Elem) : c.Elem := by
  induction hb with
  | free _ hc => exact hc
  | call t => exact hs t
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | map f hf _ ih => exact ih.map hf

end BuiltFrom

/-- A family of physical circuits, one selector per colour. -/
abbrev Selectors {h : ℕ} (SelW : Type) (Tsel : Sec2.Col h → Type) :=
  ∀ t, Circ (SelW ⊕ Tsel t)

/-- A circuit with named selector slots. The entire function of the selectors is certified
at once. In particular, the zero-cost rule only permits a *constant* function, whose value is a
circuit of elementary gates (`Circ.Elem`). Sequential composition uses both subcircuits on every
record, and renamings cannot merge wires. -/
inductive UniformBuilt {h : ℕ} {SelW : Type} {Tsel : Sec2.Col h → Type} :
    ∀ {ι : Type}, (Selectors SelW Tsel → Circ ι) → (Sec2.Col h → ℕ) → Prop where
  | fixed {ι : Type} (c : Circ ι) (hc : c.Elem) :
      UniformBuilt (fun _ => c) (fun _ => 0)
  | call (t : Sec2.Col h) :
      UniformBuilt (fun s => s t) (fun t' => if t' = t then 1 else 0)
  | seq {ι : Type} {f g : Selectors SelW Tsel → Circ ι} {n m : Sec2.Col h → ℕ} :
      UniformBuilt f n → UniformBuilt g m →
      UniformBuilt (fun s => (f s).seq (g s)) (fun t => n t + m t)
  | map {ι κ : Type} (e : ι → κ) (he : Function.Injective e)
      {f : Selectors SelW Tsel → Circ ι} {n : Sec2.Col h → ℕ} :
      UniformBuilt f n → UniformBuilt (fun s => (f s).map e) n

namespace UniformBuilt

variable {h : ℕ} {SelW : Type} {Tsel : Sec2.Col h → Type}
  {ι : Type} {f : Selectors SelW Tsel → Circ ι} {n m : Sec2.Col h → ℕ}

theorem congr (hf : UniformBuilt f n) (heq : ∀ t, n t = m t) : UniformBuilt f m :=
  funext heq ▸ hf

/-- Plugging in the selectors recovers the concrete circuit derivation. -/
theorem plug (hf : UniformBuilt f n) (s : Selectors SelW Tsel) : BuiltFrom s (f s) n := by
  induction hf with
  | fixed c hc => exact .free c hc
  | call t => exact .call t
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | map e he _ ih => exact .map e he ih

/-- If every selector circuit consists of elementary gates, so does the circuit built from
them. -/
theorem elem (hf : UniformBuilt f n) (s : Selectors SelW Tsel) (hs : ∀ t, (s t).Elem) :
    (f s).Elem :=
  (hf.plug s).elem hs

/-- Independent check of the multiplicities. Against the fixed circuit with every slot
empty, inserting any adaptive implementations adds exactly their weighted gate counts. -/
theorem tcount (hf : UniformBuilt f n) (s : Selectors SelW Tsel) :
    (f s).tcount = (f (fun _ => .stop)).tcount + ∑ t, n t * (s t).tcount := by
  classical
  induction hf with
  | fixed c hc => simp
  | call t => simp [Circ.tcount, ite_mul]
  | seq _ _ ih₁ ih₂ =>
    dsimp only
    rw [Circ.tcount_seq, Circ.tcount_seq, ih₁, ih₂]
    simp only [Nat.add_mul, Finset.sum_add_distrib]
    omega
  | map e he _ ih =>
    dsimp only
    rw [Circ.tcount_map, Circ.tcount_map]
    exact ih

end UniformBuilt

/-! ### The fixed local circuits contain no `T` gate

The local circuits of the four-scale node are supplied by `LFree`. None of them has a `T` or `T†`
gate, so `Circ.legal` rewrites each of them in the elementary gate set of Section 2.1: a CZ gate
becomes `H`, CNOT, `H`. The logical operator is unchanged. -/

section FixedPieces

variable {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]

/-- Rewriting a circuit in the elementary gate set does not change what it implements. -/
private lemma transfers_legal {ι K K' : Type} [Fintype ι] [DecidableEq ι] [Fintype K']
    {c : Circ ι} {E : Matrix (Bits ι) K ℂ} {E' : Matrix (Bits ι) K' ℂ} {V : Matrix K' K ℂ}
    (h : Transfers c E E' V) : Transfers (Circ.legal c) E E' V := by
  unfold Transfers TransfersW
  rw [Circ.recs_legal]
  exact h

private lemma noT_ofClassical {ι κ : Type} {gs : List (Gate ι)}
    (h : ∀ g ∈ gs, Circ.Classical g) (f : ι → κ) : (Circ.ofList (gs.map (Gate.map f))).NoT := by
  refine Circ.noT_ofList fun g hg => ?_
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
  exact (h g₀ hg₀).noT.map f

private lemma noT_cast {M M' : Bits Lw → Op X} {tc wc sc tc' wc' sc' : ℝ}
    {f : LFree Lw X M tc wc sc} (hf : f.c.NoT) (hM : M = M') (ht : tc = tc') (hw : wc = wc')
    (hs : sc = sc') (e : LFree Lw X M tc wc sc = LFree Lw X M' tc' wc' sc') :
    (e.mp f).c.NoT := by
  subst hM ht hw hs
  exact hf

private lemma noT_congrM {M M' : Bits Lw → Op X} {tc wc sc : ℝ} {f : LFree Lw X M tc wc sc}
    (hf : f.c.NoT) (hM : ∀ x, M x = M' x) : (f.congrM hM).c.NoT := by
  obtain rfl := funext hM
  unfold LFree.congrM
  exact hf

private lemma noT_weaken {M : Bits Lw → Op X} {tc wc sc tc' wc' sc' : ℝ}
    {f : LFree Lw X M tc wc sc} (hf : f.c.NoT) (ht : tc ≤ tc') (hw : wc ≤ wc') (hs : sc ≤ sc') :
    (f.weaken ht hw hs).c.NoT := by
  cases f
  unfold LFree.weaken
  exact hf

private lemma noT_seq {MA MB : Bits Lw → Op X} {ta wa sa tb wb sb : ℝ}
    {f : LFree Lw X MA ta wa sa} {g : LFree Lw X MB tb wb sb} (hf : f.c.NoT) (hg : g.c.NoT) :
    (f.seq g).c.NoT := by
  cases f
  cases g
  unfold LFree.seq
  exact (hf.map _).seq (hg.map _)

private lemma noT_mapX {X' : Type} [Fintype X'] [DecidableEq X'] {g : X' → X}
    (hg : Function.Injective g) {M : Bits Lw → Op X'} {tc wc sc : ℝ}
    {f : LFree Lw X' M tc wc sc} (hf : f.c.NoT) : (f.mapX g hg).c.NoT := by
  cases f
  unfold LFree.mapX
  exact hf.map _

private lemma noT_ofGatesX {gs : List (Gate X)} (h : ∀ g ∈ gs, g.NoT) :
    (LFree.ofGatesX (Lw := Lw) gs).c.NoT := by
  unfold LFree.ofGatesX
  dsimp only
  refine noT_cast (noT_cast (noT_cast ?_ rfl ?_ rfl rfl _) rfl rfl rfl ?_ _) rfl ?_ rfl rfl _
  · unfold LFree.ofGates
    refine Circ.noT_ofList fun g hg => ?_
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    exact ((h g₀ hg₀).map _).map _
  · rw [List.map_map]
  · rw [List.length_map]
  · congr 3
    funext g
    exact Gate.cost_map _ g

private lemma noT_refl {l : List X} (hnd : l.Nodup) : (LFree.refl (Lw := Lw) l hnd).c.NoT := by
  unfold LFree.refl
  refine Circ.noT_ofList fun g hg => ?_
  unfold AmpRefl.gates ReflGadget.gadget at hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
  refine Gate.NoT.map ?_ _
  simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hg₀
  rcases hg₀ with (hg₀ | rfl) | hg₀
  · exact (ReflGadget.fwd_classical _ _ _ hg₀).noT
  · trivial
  · exact (ReflGadget.fwd_classical _ _ _ hg₀).noT

/-- The controlled form of a gate other than `H`, `T` and `T†` has no `T` gate. -/
private lemma noT_ctrl {ι : Type} {g : Gate ι} (h : g.NoT ∧ g.isH = false) (c q : ι) :
    ∀ g' ∈ g.ctrl c q, g'.NoT := by
  intro g' hg'
  cases g <;> simp_all [Gate.ctrl, Gate.NoT, Gate.isH] <;>
    rcases hg' with rfl | rfl | rfl <;> trivial

private lemma noT_ctrlT {tm : List (Gate X × X)}
    (htm : ∀ p ∈ tm, p.2 ∉ p.1.wires ∧ p.1.wires.Nodup)
    (h : ∀ p ∈ tm, p.1.NoT ∧ p.1.isH = false) : (LFree.ctrlT (Lw := Lw) tm htm).c.NoT := by
  unfold LFree.ctrlT
  refine Circ.noT_ofList fun g hg => ?_
  obtain ⟨p, hp, hg⟩ := List.mem_flatMap.1 hg
  obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.1 hp
  refine noT_ctrl ⟨(h p₀ hp₀).1.map _, ?_⟩ _ _ g hg
  have := (h p₀ hp₀).2
  cases hp : p₀.1 <;> simp_all [Gate.map, Gate.isH]

variable {K : Type} [Fintype K] [DecidableEq K]

private lemma noT_maskT {tm : List (Gate X × K)} (hnd : ∀ p ∈ tm, p.1.wires.Nodup)
    (h : ∀ p ∈ tm, p.1.NoT ∧ p.1.isH = false) :
    (LFree.maskT (Lw := Lw) tm hnd).c.NoT := by
  unfold LFree.maskT
  dsimp only
  refine noT_cast (noT_cast (noT_ctrlT (embT_ok tm hnd) ?_) ?_ rfl rfl rfl _) rfl ?_ rfl ?_ _
  · intro p hp
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.1 hp
    refine ⟨(h p₀ hp₀).1.map _, ?_⟩
    have := (h p₀ hp₀).2
    cases hp : p₀.1 <;> simp_all [Gate.map, Gate.isH]
  · rw [ctrlTOp_embT]
  · rw [length_embT]
  · rw [length_embT]

private lemma noT_computedR {S : Type} [Fintype S] [DecidableEq S]
    {comp : List (Gate ((Lw ⊕ X) ⊕ (K ⊕ S)))} (hcl : ∀ g ∈ comp, Circ.Classical g)
    {g : Bits Lw → Bits X → Bits K}
    (hP : ∀ (z : Bits ((Lw ⊕ X) ⊕ (K ⊕ S))) (v : Lw ⊕ X),
      Circ.listFn comp z (.inl v) = z (.inl v))
    (hK : ∀ y : Bits (Lw ⊕ X), Circ.listFn comp (Sum.elim y fun _ => false) =
      Sum.elim y (Sum.elim (g (y ∘ Sum.inl) (y ∘ Sum.inr)) fun _ => false))
    {W : Bits Lw → Bits K → Op X} {tc wc sc : ℝ}
    {f : LFree Lw (K ⊕ X) (fun x => selOpG (W x)) tc wc sc} (hf : f.c.NoT)
    (hW : ∀ x k r r', W x k r r' ≠ 0 → g x r = g x r') :
    (LFree.computedR comp hcl g hP hK f hW).c.NoT := by
  cases f
  unfold LFree.computedR LCons.toFree LCons.computedR LFree.toCons
  exact (noT_ofClassical hcl _).seq ((hf.map _).seq
    (noT_ofClassical (fun g hg => hcl g (List.mem_reverse.1 hg)) _))

private lemma noT_condT {I : Type} [Fintype I] [DecidableEq I] (inp : I → Lw ⊕ X)
    (fs : K → Bits I → Bool) {tm : List (Gate X × K)} (hnd : ∀ p ∈ tm, p.1.wires.Nodup)
    (hpres : ∀ x, ∀ p ∈ tm, Pres p.1.op (fun r => fun k => fs k (Sum.elim x r ∘ inp)))
    (h : ∀ p ∈ tm, p.1.NoT ∧ p.1.isH = false) :
    (LFree.condT inp fs tm hnd hpres).c.NoT := by
  unfold LFree.condT
  dsimp only
  refine noT_weaken (noT_cast (noT_computedR _ _ _ (noT_maskT hnd h) _) rfl ?_ rfl rfl _) _ _ _
  rw [cost_mloadI]

section NodePieces

variable {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

private lemma noT_adjL {ι : Type} {gs : List (Gate ι)} (hgs : ∀ g ∈ gs, g.NoT) :
    ∀ g ∈ S1.adjL gs, g.NoT := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hg)
  have := hgs g₀ hg₀
  cases g₀ <;> trivial

private lemma noT_prepCXG : ∀ g ∈ prepCXG (h := h) (j := j) (CW := CW) (CD := CD), g.NoT := by
  intro g hg
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hg
  trivial

private lemma noT_hLayer {ι : Type} (l : List ι) : ∀ g ∈ Circ.hLayer l, g.NoT := by
  intro g hg
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hg
  trivial

private lemma noT_xLayerG (wa : Lw) (cA : Bool → Fin h → Bool) (L : List (Fin h)) :
    (LFree.xLayerG (j := j) (CW := CW) (CD := CD) wa cA L).c.NoT := by
  unfold LFree.xLayerG
  refine noT_weaken (noT_congrM (noT_condT _ _ _ _ ?_) _) _ _ _
  intro p hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
  exact ⟨trivial, rfl⟩

private lemma noT_prepGQ (wa : Lw) (cA : Bool → Fin h → Bool) :
    (LFree.prepGQ (j := j) (CW := CW) (CD := CD) wa cA).c.NoT := by
  unfold LFree.prepGQ
  exact noT_weaken (noT_congrM (noT_seq (noT_seq (noT_ofGatesX noT_prepCXG) (noT_xLayerG _ _ _))
    (noT_ofGatesX (noT_hLayer _))) _) _ _ _

private lemma noT_prepGQAdj (wa : Lw) (cA : Bool → Fin h → Bool) :
    (LFree.prepGQAdj (j := j) (CW := CW) (CD := CD) wa cA).c.NoT := by
  unfold LFree.prepGQAdj
  exact noT_weaken (noT_congrM (noT_seq (noT_seq (noT_ofGatesX (noT_adjL (noT_hLayer _)))
    (noT_xLayerG _ _ _)) (noT_ofGatesX (noT_adjL noT_prepCXG))) _) _ _ _

private lemma noT_cswapStep :
    (LFree.cswapStep (h := h) (j := j) (CW := CW) (CD := CD) (Lw := Lw)).c.NoT := by
  unfold LFree.cswapStep
  dsimp only
  have hG : ∀ g ∈ cswapG (h := h) (j := j) (CW := CW) (CD := CD), g.NoT :=
    fun g hg => (classical_cswapL _ _ g hg).noT
  refine noT_weaken (noT_cast (noT_cast (noT_cast (noT_ofGatesX hG) ?_ rfl rfl rfl _)
    rfl ?_ rfl rfl _) rfl rfl rfl ?_ _) _ _ _
  · rw [listOp_cswapG]
  · rw [cost_cswapG]
  · rw [length_cswapG]

private lemma noT_prepTG (wa : Lw) (cA : Bool → Fin h → Bool) :
    (LFree.prepTG (j := j) (CW := CW) (CD := CD) wa cA).c.NoT := by
  unfold LFree.prepTG
  exact noT_weaken (noT_congrM (noT_seq (noT_prepGQ _ _) noT_cswapStep) _) _ _ _

private lemma noT_prepTGAdj (wa : Lw) (cA : Bool → Fin h → Bool) :
    (LFree.prepTGAdj (j := j) (CW := CW) (CD := CD) wa cA).c.NoT := by
  unfold LFree.prepTGAdj
  exact noT_weaken (noT_congrM (noT_seq noT_cswapStep (noT_prepGQAdj _ _)) _) _ _ _

private lemma noT_ctrlReflG :
    (LFree.ctrlReflG (h := h) (j := j) (CW := CW) (CD := CD) (Lw := Lw)).c.NoT := by
  unfold LFree.ctrlReflG
  have hX := noT_ofGatesX (Lw := Lw)
    (gs := [Gate.x (kPG (h := h) (j := j) (CW := CW) (CD := CD))])
    fun g hg => by rw [List.mem_singleton.1 hg]; trivial
  exact noT_weaken (noT_congrM (noT_seq (noT_seq hX (noT_refl _)) hX) _) _ _ _

end NodePieces

section Timestamp

variable {t : ℕ} {W D : Type} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

private lemma noT_xorCtl (wa : Lw) (κA : Bool → Bits (Fin t)) :
    (LFree.xorCtl (W := W) (D := D) wa κA).c.NoT := by
  unfold LFree.xorCtl
  refine noT_weaken (noT_congrM (noT_condT _ _ _ _ ?_) _) _ _ _
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
  exact ⟨trivial, rfl⟩

private lemma noT_tsMid (wa we : Lw) (P : Bool → Bool → Bool) (κA : Bool → Bits (Fin t)) :
    (LFree.tsMid (W := W) (D := D) wa we P κA).c.NoT := by
  unfold LFree.tsMid
  exact noT_weaken (noT_congrM (noT_computedR _ _ _ (noT_xorCtl _ _) _) _) _ _ _

private lemma noT_tsSwapG (wa we : Lw) (P : Bool → Bool → Bool) (κA : Bool → Bits (Fin t))
    (hκ : ∀ b, κA b ≠ zb) : (LFree.tsSwapG (W := W) (D := D) wa we P κA hκ).c.NoT := by
  unfold LFree.tsSwapG
  exact noT_weaken (noT_congrM (noT_computedR _ _ _ (noT_tsMid _ _ _ _) _) _) _ _ _

end Timestamp

end FixedPieces

/-- The same circuit template works on every admissible input u. Its auxiliary wires,
fixed gates and routing are independent of u, even when its selector circuits differ. -/
structure WCons {h : ℕ} {SelW : Type} {Tsel : Sec2.Col h → Type} {P : Type}
    (sel : P → Selectors SelW Tsel)
    (Lw X : Type) [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
    (M : P → Bits Lw → Op X) (n : Sec2.Col h → ℕ) : Type 1 where
  T : Type
  fT : Fintype T
  dT : DecidableEq T
  c : Selectors SelW Tsel → Circ ((Lw ⊕ X) ⊕ T)
  tr : ∀ u, Transfers (c (sel u)) (cleanEmb (Lw ⊕ X) T) (cleanEmb (Lw ⊕ X) T) (selOpG (M u))
  built : UniformBuilt c n

attribute [instance] WCons.fT WCons.dT

namespace WCons

variable {h : ℕ} {SelW : Type} {Tsel : Sec2.Col h → Type}
  {P : Type} {cSel : P → Selectors SelW Tsel}

/-- Fixed local operations do not depend on the selectors. A local circuit without `T` gates is
used in its elementary form. -/
noncomputable def ofLFree {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
    {M : Bits Lw → Op X} {tc wc sc : ℝ} {f : LFree Lw X M tc wc sc} (hf : f.c.NoT) :
    WCons cSel Lw X (fun _ => M) (fun _ => 0) :=
  ⟨f.T, f.fT, f.dT, fun _ => f.c.legal, fun _ => transfers_legal f.tr,
    .fixed _ (Circ.elem_legal hf)⟩

/-- Replace the logical operator by an equal one. -/
noncomputable def congrM {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
    {M M' : P → Bits Lw → Op X} {n : Sec2.Col h → ℕ}
    (w : WCons cSel Lw X M n) (heq : ∀ u x, M u x = M' u x) : WCons cSel Lw X M' n :=
  (funext fun u => funext (heq u) : M = M') ▸ w

/-- Replace the call-count function by a pointwise equal one. -/
noncomputable def congrN {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
    {M : P → Bits Lw → Op X} {n n' : Sec2.Col h → ℕ}
    (w : WCons cSel Lw X M n) (heq : ∀ t, n t = n' t) : WCons cSel Lw X M n' :=
  ⟨w.T, w.fT, w.dT, w.c, w.tr, w.built.congr heq⟩

private lemma wireCompat_sumInl {P T₁ T₂ : Type} :
    WireCompat (Sum.map id (Sum.inl : T₁ → T₁ ⊕ T₂) : P ⊕ T₁ → P ⊕ (T₁ ⊕ T₂))
      Sum.inl Sum.inl id :=
  { inj_f := Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩
    inj_i₁ := Sum.inl_injective
    inj_i₂ := Sum.inl_injective
    inj_h := Function.injective_id
    comm := fun _ => rfl
    temp := by
      rintro (p | t) ha
      · exact absurd ⟨p, rfl⟩ ha
      · rintro ⟨q, hq⟩; cases hq }

private lemma wireCompat_sumInr {P T₁ T₂ : Type} :
    WireCompat (Sum.map id (Sum.inr : T₂ → T₁ ⊕ T₂) : P ⊕ T₂ → P ⊕ (T₁ ⊕ T₂))
      Sum.inl Sum.inl id :=
  { inj_f := Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩
    inj_i₁ := Sum.inl_injective
    inj_i₂ := Sum.inl_injective
    inj_h := Function.injective_id
    comm := fun _ => rfl
    temp := by
      rintro (p | t) ha
      · exact absurd ⟨p, rfl⟩ ha
      · rintro ⟨q, hq⟩; cases hq }

/-- Sequential composition of two `WCons` consumers (adds call counts). -/
noncomputable def seq {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
    {M₁ M₂ : P → Bits Lw → Op X} {n₁ n₂ : Sec2.Col h → ℕ}
    (w₁ : WCons cSel Lw X M₁ n₁) (w₂ : WCons cSel Lw X M₂ n₂) :
    WCons cSel Lw X (fun u x => M₂ u x * M₁ u x) (fun t => n₁ t + n₂ t) := by
  refine ⟨w₁.T ⊕ w₂.T, inferInstance, inferInstance,
    fun s => ((w₁.c s).map (Sum.map id Sum.inl)).seq ((w₂.c s).map (Sum.map id Sum.inr)),
    ?_,
    UniformBuilt.seq
      (UniformBuilt.map _ (Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩) w₁.built)
      (UniformBuilt.map _ (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩) w₂.built)⟩
  intro u
  have h1 : Transfers ((w₁.c (cSel u)).map (Sum.map id Sum.inl))
      (cleanEmb (Lw ⊕ X) (w₁.T ⊕ w₂.T)) (cleanEmb (Lw ⊕ X) (w₁.T ⊕ w₂.T)) (selOpG (M₁ u)) := by
    rw [← implements_iff_transfers, cleanEmb_eq]
    have ht := w₁.tr u
    rw [← implements_iff_transfers, cleanEmb_eq] at ht
    simpa [liftOp_id] using ht.map wireCompat_sumInl
  have h2 : Transfers ((w₂.c (cSel u)).map (Sum.map id Sum.inr))
      (cleanEmb (Lw ⊕ X) (w₁.T ⊕ w₂.T)) (cleanEmb (Lw ⊕ X) (w₁.T ⊕ w₂.T)) (selOpG (M₂ u)) := by
    rw [← implements_iff_transfers, cleanEmb_eq]
    have ht := w₂.tr u
    rw [← implements_iff_transfers, cleanEmb_eq] at ht
    simpa [liftOp_id] using ht.map wireCompat_sumInr
  have hseq := Transfers.seq h1 h2
  rw [selOpG_mul] at hseq
  exact hseq

/-- Pre-compose with an `LFree` step (preserves call count). -/
noncomputable def pre {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
    {M₀ : Bits Lw → Op X} {M : P → Bits Lw → Op X} {tc wc sc : ℝ} {n : Sec2.Col h → ℕ}
    {f : LFree Lw X M₀ tc wc sc} (hf : f.c.NoT) (w : WCons cSel Lw X M n) :
    WCons cSel Lw X (fun u x => M u x * M₀ x) n :=
  ((ofLFree hf).seq w).congrN fun _ => Nat.zero_add _

/-- Post-compose with an `LFree` step (preserves call count). -/
noncomputable def post {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
    {M : P → Bits Lw → Op X} {M₁ : Bits Lw → Op X} {tc wc sc : ℝ} {n : Sec2.Col h → ℕ}
    (w : WCons cSel Lw X M n) {f : LFree Lw X M₁ tc wc sc} (hf : f.c.NoT) :
    WCons cSel Lw X (fun u x => M₁ x * M u x) n :=
  (w.seq (ofLFree hf)).congrN fun _ => Nat.add_zero _

/-- Lift along an injective map on the persistent wires `X → X'` (preserves call count). -/
noncomputable def mapX {Lw X X' : Type} [Fintype Lw] [DecidableEq Lw]
    [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    {M : P → Bits Lw → Op X} {n : Sec2.Col h → ℕ}
    (g : X → X') (hg : Function.Injective g) (w : WCons cSel Lw X M n) :
    WCons cSel Lw X' (fun u x => liftOp g (M u x)) n := by
  have hw : WireCompat (Sum.map (Sum.map id g) (id : w.T → w.T))
      (Sum.inl : Lw ⊕ X → (Lw ⊕ X) ⊕ w.T)
      (Sum.inl : Lw ⊕ X' → (Lw ⊕ X') ⊕ w.T) (Sum.map id g) :=
    { inj_f := Sum.map_injective.2 ⟨Sum.map_injective.2 ⟨Function.injective_id, hg⟩,
        Function.injective_id⟩
      inj_i₁ := Sum.inl_injective
      inj_i₂ := Sum.inl_injective
      inj_h := Sum.map_injective.2 ⟨Function.injective_id, hg⟩
      comm := fun _ => rfl
      temp := by
        rintro (p | t) ha
        · exact absurd ⟨p, rfl⟩ ha
        · rintro ⟨q, hq⟩; cases hq }
  refine ⟨w.T, w.fT, w.dT, fun s => (w.c s).map (Sum.map (Sum.map id g) id), ?_,
    UniformBuilt.map _ hw.inj_f w.built⟩
  intro u
  have ht := w.tr u
  rw [← implements_iff_transfers, cleanEmb_eq] at ht
  have ht' := ht.map hw
  rw [liftOp_sumMap_selOpG hg, ← cleanEmb_eq, implements_iff_transfers] at ht'
  exact ht'

/-- Move a label part `S` into the persistent wires `X` (preserves call count). -/
noncomputable def unlabel {Lw S X : Type} [Fintype Lw] [DecidableEq Lw]
    [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
    {M : P → Bits (Lw ⊕ S) → Op X} {n : Sec2.Col h → ℕ}
    (w : WCons cSel (Lw ⊕ S) X M n) :
    WCons cSel Lw (S ⊕ X) (fun u x => selOpG fun s => M u (Sum.elim x s)) n := by
  have hw : WireCompat (Sum.map (Equiv.sumAssoc Lw S X) (id : w.T → w.T))
      (Sum.inl : (Lw ⊕ S) ⊕ X → ((Lw ⊕ S) ⊕ X) ⊕ w.T)
      (Sum.inl : Lw ⊕ (S ⊕ X) → (Lw ⊕ (S ⊕ X)) ⊕ w.T) (Equiv.sumAssoc Lw S X) :=
    { inj_f := Sum.map_injective.2 ⟨(Equiv.sumAssoc Lw S X).injective, Function.injective_id⟩
      inj_i₁ := Sum.inl_injective
      inj_i₂ := Sum.inl_injective
      inj_h := (Equiv.sumAssoc Lw S X).injective
      comm := fun _ => rfl
      temp := by
        rintro (p | t) ha
        · exact absurd ⟨p, rfl⟩ ha
        · rintro ⟨q, hq⟩; cases hq }
  refine ⟨w.T, w.fT, w.dT, fun s => (w.c s).map (Sum.map (Equiv.sumAssoc Lw S X) id), ?_,
    UniformBuilt.map _ hw.inj_f w.built⟩
  intro u
  have ht := w.tr u
  rw [← implements_iff_transfers, cleanEmb_eq] at ht
  have ht' := ht.map hw
  rw [liftOp_sumAssoc_selOpG, ← cleanEmb_eq, implements_iff_transfers] at ht'
  exact ht'

/-- Computed temporary wires joining the persistent wires `X` (preserves call count). -/
noncomputable def computedR {Lw X K S : Type} [Fintype Lw] [DecidableEq Lw]
    [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    (comp : List (Gate ((Lw ⊕ X) ⊕ (K ⊕ S))))
    (hcl : ∀ g ∈ comp, Circ.Classical g) (g : Bits Lw → Bits X → Bits K)
    (hK : ∀ y : Bits (Lw ⊕ X), Circ.listFn comp (Sum.elim y fun _ => false) =
      Sum.elim y (Sum.elim (g (y ∘ Sum.inl) (y ∘ Sum.inr)) fun _ => false))
    {W : P → Bits Lw → Bits K → Op X} {n : Sec2.Col h → ℕ}
    (w : WCons cSel Lw (K ⊕ X) (fun u x => selOpG (W u x)) n)
    (hW : ∀ u x k r r', W u x k r r' ≠ 0 → g x r = g x r') :
    WCons cSel Lw X (fun u x => Matrix.of fun r r' => W u x (g x r) r r') n := by
  refine ⟨(K ⊕ S) ⊕ w.T, inferInstance, inferInstance, fun s =>
    (Circ.ofList (comp.map (Gate.map (psiW (T := w.T))))).legal.seq
      (((w.c s).map (phiR (S := S))).seq
        (Circ.ofList (comp.reverse.map (Gate.map (psiW (T := w.T))))).legal), ?_, ?_⟩
  rotate_left
  · have hcl' : ∀ g ∈ comp.reverse, Circ.Classical g := fun g hg => hcl g (List.mem_reverse.1 hg)
    exact (UniformBuilt.seq (UniformBuilt.fixed _ (Circ.elem_legal (noT_ofClassical hcl _)))
      (UniformBuilt.seq (UniformBuilt.map _ (phiR_injective (S := S)) w.built)
        (UniformBuilt.fixed _ (Circ.elem_legal (noT_ofClassical hcl' _))))).congr
          fun t => by omega
  intro u
  let g' : Bits (Lw ⊕ X) → Bits K := fun y => g (y ∘ Sum.inl) (y ∘ Sum.inr)
  have hA : Transfers (Circ.ofList (comp.map (Gate.map (psiW (T := w.T)))))
      (cleanEmb (Lw ⊕ X) ((K ⊕ S) ⊕ w.T))
      (bemb (zeroExt (phiR (S := S) (T := w.T))) * cleanEmb (Lw ⊕ (K ⊕ X)) w.T *
        bemb (loadR g)) 1 := by
    apply transfers_ofList
    rw [Matrix.mul_one, phiR_clean_load g]
    exact comp_mul_clean comp hcl g' hK
  have hB := TransfersW.mul_right (Transfers.map (phiR_injective (S := S)) (w.tr u))
    (N := bemb (loadR g)) (N' := bemb (loadR g))
    (Y := selOpG fun x => Matrix.of fun r r' => W u x (g x r) r r') (compatR g (W u) (hW u))
  have hC : Transfers (Circ.ofList (comp.reverse.map (Gate.map (psiW (T := w.T)))))
      (bemb (zeroExt (phiR (S := S) (T := w.T))) * cleanEmb (Lw ⊕ (K ⊕ X)) w.T * bemb (loadR g))
      (cleanEmb (Lw ⊕ X) ((K ⊕ S) ⊕ w.T)) 1 := by
    apply transfers_ofList
    rw [Matrix.mul_one, phiR_clean_load g]
    exact uncomp_mul_loaded comp hcl g' hK
  have hAll := Transfers.seq (transfers_legal hA) (Transfers.seq hB (transfers_legal hC))
  rw [Matrix.one_mul, Matrix.mul_one] at hAll
  exact hAll

/-- Sequence a finite family of `k` `WCons` steps (summing call counts over `Fin k`). -/
noncomputable def ofFn {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X] :
    ∀ (k : ℕ) (M : Fin k → P → Bits Lw → Op X) (n : Fin k → Sec2.Col h → ℕ),
      (∀ i : Fin k, WCons cSel Lw X (M i) (n i)) →
      WCons cSel Lw X (fun u x => tprod k (fun i => M i u x)) (fun t => ∑ i : Fin k, n i t)
  | 0, _, _, _ =>
      (ofLFree (noT_ofGatesX (Lw := Lw) (X := X) (gs := []) (by simp))).congrN fun _ => by simp
  | k + 1, M, n, f => by
      have ih := ofFn k (fun i => M i.succ) (fun i => n i.succ) (fun i => f i.succ)
      have hstep := (f 0).seq ih
      refine (hstep.congrM fun u x => ?_).congrN fun t => ?_
      · rw [tprod_succ]
      · rw [Fin.sum_univ_succ]

end WCons

/-! ### Wrapping one coherent selection circuit `cSel t` into `sCoreG` (1 call to colour `t`) -/

/-- Persistent interface of one binary selector, including the two mode bits. -/
abbrev SelPort (h j : ℕ) (CW CD : Type) := Fin 2 ⊕ (Fin (h + 2 * j) ⊕ (CW ⊕ CD))

/-- Exactly the child array and the common-register selection hypothesis. -/
structure SelectionInput {h : ℕ} (j : ℕ) (CW CD : Type) [Fintype CW] [DecidableEq CW]
    [Fintype CD] [DecidableEq CD] (Tsel : Sec2.Col h → Type)
    [∀ t, Fintype (Tsel t)] [∀ t, DecidableEq (Tsel t)] where
  V : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)
  hV : ∀ p r, V p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ
  calls : Selectors (SelPort h j CW CD) Tsel
  spec : ∀ t, Implements (calls t) (cleanEmb (SelPort h j CW CD) (Tsel t))
    (modeSelect (colourProgs V t))

section NodeCircuit

variable {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]
variable {Tsel : Sec2.Col h → Type} [∀ t, Fintype (Tsel t)] [∀ t, DecidableEq (Tsel t)]

/-- Embed the wires `Fin 2 ⊕ (Fin (h + 2 * j) ⊕ (CW ⊕ CD))` of `cSel t` into `Fin 2 ⊕ XSG h j CW CD`
(where `r`'s `Fin h` group bits and the `(en, grade)` bits of `PSG` are spectators). -/
private def sCoreWire (h j : ℕ) (CW CD : Type) :
    Fin 2 ⊕ (Fin (h + 2 * j) ⊕ (CW ⊕ CD)) → Fin 2 ⊕ XSG h j CW CD
  | .inl b => .inl b
  | .inr (.inl k) =>
      match altWireEquiv h j k with
      | .inl p => .inr (.inl (.inr (.inr (.inl p))))
      | .inr u => .inr (.inl (.inr (.inr (.inr (.inr u)))))
  | .inr (.inr w) => .inr (.inr w)

private lemma sCoreWire_inj : Function.Injective (sCoreWire h j CW CD) := by
  intro x y hxy
  rcases x with b | (k | w) <;> rcases y with b' | (k' | w')
  · simp [sCoreWire] at hxy; rw [hxy]
  · simp [sCoreWire] at hxy; split at hxy <;> simp at hxy
  · simp [sCoreWire] at hxy
  · simp [sCoreWire] at hxy; split at hxy <;> simp at hxy
  · simp only [sCoreWire] at hxy
    cases hk : altWireEquiv h j k <;> cases hk' : altWireEquiv h j k' <;>
      rw [hk, hk'] at hxy <;> simp at hxy
    · exact congrArg (Sum.inr ∘ Sum.inl) ((altWireEquiv h j).injective (by rw [hk, hk', hxy]))
    · exact congrArg (Sum.inr ∘ Sum.inl) ((altWireEquiv h j).injective (by rw [hk, hk', hxy]))
  · simp [sCoreWire] at hxy; split at hxy <;> simp at hxy
  · simp [sCoreWire] at hxy
  · simp [sCoreWire] at hxy; split at hxy <;> simp at hxy
  · simp [sCoreWire] at hxy; rw [hxy]

/-- Compute the two `modeSelect` bits `(en && g, en && !g)` from `(en, g)` on `Lw ⊕ XSG`. -/
private def sCoreModeInp (Lw : Type) : Fin 2 → Lw ⊕ XSG h j CW CD
  | 0 => .inr (.inl (.inl 0))
  | 1 => .inr (.inl (.inr (.inl ())))

private def sCoreModeFn (b : Fin 2) (v : Bits (Fin 2)) : Bool :=
  match b with
  | 0 => v 0 && v 1
  | 1 => v 0 && !v 1

/-- Forward, adjoint and disabled modes all preserve the binary program label. -/
theorem modeOp_selectOp_apply {k : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (U : Bits (Fin k) → Op B) (μ : Bits (Fin 2)) (z z' : Bits (Fin k ⊕ B)) :
    modeOp (selectOp U) μ z z' =
      if z ∘ Sum.inl = z' ∘ Sum.inl then modeOp (U (z ∘ Sum.inl)) μ (z ∘ Sum.inr) (z' ∘ Sum.inr)
      else 0 := by
  unfold modeOp
  by_cases h1 : μ 0 = true ∧ μ 1 = false
  · rw [if_pos h1, if_pos h1]; simp [selectOp]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : μ 0 = false ∧ μ 1 = true
    · rw [if_pos h2, if_pos h2]
      simp only [Matrix.conjTranspose_apply, selectOp, Matrix.of_apply]
      by_cases ha : z ∘ Sum.inl = z' ∘ Sum.inl
      · rw [if_pos ha, if_pos ha.symm, ha]
      · rw [if_neg ha, if_neg (Ne.symm ha), star_zero]
    · rw [if_neg h2, if_neg h2]
      by_cases ha : z ∘ Sum.inl = z' ∘ Sum.inl
      · rw [if_pos ha]
        by_cases hb : z ∘ Sum.inr = z' ∘ Sum.inr
        · have hzz : z = z' := by
            funext x; cases x with
            | inl a => exact congrFun ha a
            | inr b => exact congrFun hb b
          rw [hzz, Matrix.one_apply_eq, Matrix.one_apply_eq]
        · have hzz : z ≠ z' := fun h => hb (by rw [h])
          rw [Matrix.one_apply_ne hzz, Matrix.one_apply_ne hb]
      · rw [if_neg ha]
        have hzz : z ≠ z' := fun h => ha (by rw [h])
        rw [Matrix.one_apply_ne hzz]

private lemma modeSelect_apply {k : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (U : Bits (Fin k) → Op B) (z z' : Bits (Fin 2 ⊕ (Fin k ⊕ B))) :
    modeSelect U z z' =
      if z ∘ Sum.inl = z' ∘ Sum.inl then
        if (z ∘ Sum.inr) ∘ Sum.inl = (z' ∘ Sum.inr) ∘ Sum.inl then
          modeOp (U ((z ∘ Sum.inr) ∘ Sum.inl)) (z ∘ Sum.inl)
            ((z ∘ Sum.inr) ∘ Sum.inr) ((z' ∘ Sum.inr) ∘ Sum.inr)
        else 0
      else 0 := by
  unfold modeSelect
  rw [selectOp, Matrix.of_apply]
  by_cases h1 : z ∘ Sum.inl = z' ∘ Sum.inl
  · rw [if_pos h1, if_pos h1]
    exact modeOp_selectOp_apply U (z ∘ Sum.inl) (z ∘ Sum.inr) (z' ∘ Sum.inr)
  · rw [if_neg h1, if_neg h1]

@[irreducible] private noncomputable def sCoreW (Lw : Type) [Fintype Lw] [DecidableEq Lw]
    (t : Sec2.Col h) :
    WCons (SelectionInput.calls (j := j) (CW := CW) (CD := CD) (Tsel := Tsel)) Lw (XSG h j CW CD)
      (fun u _ => sCoreG (fun (p : Bits (FW h j) × Bits (FW h j)) => u.V p.1 p.2)
        (altsG (fun p r => (p, r)) t))
      (fun t' => if t' = t then 1 else 0) := by
  -- Step 1: lift `cSel t` onto `(Lw ⊕ (Fin 2 ⊕ XSG)) ⊕ Tsel t`
  let fPers : Fin 2 ⊕ (Fin (h + 2 * j) ⊕ (CW ⊕ CD)) → Lw ⊕ (Fin 2 ⊕ XSG h j CW CD) :=
    Sum.inr ∘ sCoreWire h j CW CD
  have hfPers : Function.Injective fPers := Sum.inr_injective.comp sCoreWire_inj
  have hw : WireCompat (Sum.map fPers (id : Tsel t → Tsel t))
      (Sum.inl : (Fin 2 ⊕ (Fin (h + 2 * j) ⊕ (CW ⊕ CD))) → _)
      (Sum.inl : (Lw ⊕ (Fin 2 ⊕ XSG h j CW CD)) → _) fPers :=
    { inj_f := Sum.map_injective.2 ⟨hfPers, Function.injective_id⟩
      inj_i₁ := Sum.inl_injective
      inj_i₂ := Sum.inl_injective
      inj_h := hfPers
      comm := fun _ => rfl
      temp := by
        rintro (p | s) ha
        · exact absurd ⟨p, rfl⟩ ha
        · rintro ⟨q, hq⟩; cases hq }
  -- Identify `liftOp fPers (modeSelect (colourProgs V t))` as `selOpG (fun _ => selOpG (W))`
  let W : SelectionInput j CW CD Tsel → Bits (Fin 2) → Op (XSG h j CW CD) := fun u μ =>
    selOpG fun y : Bits (PSG h j) =>
      modeOp (u.V (lp (y ∘ Sum.inr)) (nbr t (lp (y ∘ Sum.inr)) (lr (y ∘ Sum.inr) ∘ Sum.inr))) μ
  let wBase : WCons (SelectionInput.calls (j := j) (CW := CW) (CD := CD) (Tsel := Tsel)) Lw (Fin 2 ⊕ XSG h j CW CD) (fun u _ => selOpG (W u))
      (fun t' => if t' = t then 1 else 0) := by
    refine ⟨Tsel t, inferInstance, inferInstance, fun s => (s t).map (Sum.map fPers id), ?_,
      UniformBuilt.map _ hw.inj_f (UniformBuilt.call t)⟩
    intro u
    have h0 := u.spec t
    rw [cleanEmb_eq] at h0
    have h1 := h0.map hw
    rw [← cleanEmb_eq, implements_iff_transfers] at h1
    have hLift : liftOp fPers (modeSelect (colourProgs u.V t)) =
        selOpG (fun (_ : Bits Lw) => selOpG (W u)) := by
      ext z z'
      rw [liftOp_apply hfPers]
      simp only [selOpG, Matrix.of_apply, W]
      have hag_iff : AgreeOff fPers z z' ↔
          (z ∘ Sum.inl = z' ∘ Sum.inl ∧
           (z ∘ Sum.inr) ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl = (z' ∘ Sum.inr) ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl ∧
           (z ∘ Sum.inr) ∘ Sum.inr ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl =
             (z' ∘ Sum.inr) ∘ Sum.inr ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl ∧
           (z ∘ Sum.inr) ∘ Sum.inr ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl =
             (z' ∘ Sum.inr) ∘ Sum.inr ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) := by
        constructor
        · intro hag
          refine ⟨funext fun l => hag (.inl l) (by rintro ⟨a, ha⟩; cases ha),
            funext fun u => hag (.inr (.inr (.inl (.inl u)))) (by
              rintro ⟨a, ha⟩; rcases a with b | (k | w) <;> simp [fPers, sCoreWire] at ha
              split at ha <;> simp at ha),
            funext fun u => hag (.inr (.inr (.inl (.inr (.inl u))))) (by
              rintro ⟨a, ha⟩; rcases a with b | (k | w) <;> simp [fPers, sCoreWire] at ha
              split at ha <;> simp at ha),
            funext fun u => hag (.inr (.inr (.inl (.inr (.inr (.inr (.inl u))))))) (by
              rintro ⟨a, ha⟩; rcases a with b | (k | w) <;> simp [fPers, sCoreWire] at ha
              split at ha <;> simp at ha)⟩
        · rintro ⟨hL, h0, h1, h2⟩ v hv
          rcases v with l | (b | ((e | (g | (p | (rg | ru)))) | w))
          · exact congrFun hL l
          · exact absurd ⟨.inl b, rfl⟩ hv
          · exact congrFun h0 e
          · exact congrFun h1 g
          · exact absurd ⟨.inr (.inl ((altWireEquiv h j).symm (.inl p))), by
              simp [fPers, sCoreWire]⟩ hv
          · exact congrFun h2 rg
          · exact absurd ⟨.inr (.inl ((altWireEquiv h j).symm (.inr ru))), by
              simp [fPers, sCoreWire]⟩ hv
          · exact absurd ⟨.inr (.inr w), rfl⟩ hv
      by_cases hL : z ∘ Sum.inl = z' ∘ Sum.inl
      · rw [if_pos hL]
        by_cases hμ : (z ∘ Sum.inr) ∘ Sum.inl = (z' ∘ Sum.inr) ∘ Sum.inl
        · rw [if_pos hμ]
          by_cases hP : ((z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl = ((z' ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl
          · rw [if_pos hP]
            have hag : AgreeOff fPers z z' := hag_iff.2 ⟨hL,
              funext fun u => congrFun hP (.inl u),
              funext fun u => congrFun hP (.inr (.inl u)),
              funext fun u => congrFun hP (.inr (.inr (.inr (.inl u))))⟩
            have hμ' : (z ∘ fPers) ∘ Sum.inl = (z' ∘ fPers) ∘ Sum.inl := hμ
            have ha' : ((z ∘ fPers) ∘ Sum.inr) ∘ Sum.inl = ((z' ∘ fPers) ∘ Sum.inr) ∘ Sum.inl := by
              funext k
              simp only [Function.comp_apply, fPers, sCoreWire]
              cases hk : altWireEquiv h j k with
              | inl p => exact congrFun hP (.inr (.inr (.inl p)))
              | inr u => exact congrFun hP (.inr (.inr (.inr (.inr u))))
            rw [if_pos hag, modeSelect_apply, if_pos hμ', if_pos ha']
            have hp_eq : (fun x => (z ∘ fPers) (.inr (.inl ((altWireEquiv h j).symm (.inl x))))) =
                lp ((((z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) := by
              funext x; simp [fPers, sCoreWire, lp]
            have hu_eq : (fun x => (z ∘ fPers) (.inr (.inl ((altWireEquiv h j).symm (.inr x))))) =
                lr ((((z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr := by
              funext x; simp [fPers, sCoreWire, lr]
            have hprog : colourProgs u.V t (((z ∘ fPers) ∘ Sum.inr) ∘ Sum.inl) =
                u.V (lp ((((z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                  (nbr t (lp ((((z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr))
                    (lr ((((z ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)) := by
              unfold colourProgs
              simp only [Function.comp_apply] at hp_eq hu_eq ⊢
              rw [hp_eq, hu_eq]
            rw [hprog]
            rfl
          · rw [if_neg hP]
            by_cases hag : AgreeOff fPers z z'
            · have hμ' : (z ∘ fPers) ∘ Sum.inl = (z' ∘ fPers) ∘ Sum.inl := hμ
              rw [if_pos hag, modeSelect_apply, if_pos hμ']
              obtain ⟨-, h0, h1, h2⟩ := hag_iff.1 hag
              have hna : ((z ∘ fPers) ∘ Sum.inr) ∘ Sum.inl ≠ ((z' ∘ fPers) ∘ Sum.inr) ∘ Sum.inl := by
                intro ha; apply hP; funext v
                rcases v with e | (g | (p | (rg | ru)))
                · exact congrFun h0 e
                · exact congrFun h1 g
                · have := congrFun ha ((altWireEquiv h j).symm (.inl p))
                  simpa [fPers, sCoreWire] using this
                · exact congrFun h2 rg
                · have := congrFun ha ((altWireEquiv h j).symm (.inr ru))
                  simpa [fPers, sCoreWire] using this
              rw [if_neg hna]
            · rw [if_neg hag]
        · rw [if_neg hμ]
          by_cases hag : AgreeOff fPers z z'
          · have hμ' : (z ∘ fPers) ∘ Sum.inl ≠ (z' ∘ fPers) ∘ Sum.inl := hμ
            rw [if_pos hag, modeSelect_apply, if_neg hμ']
          · rw [if_neg hag]
      · rw [if_neg hL, if_neg (fun hag => hL (hag_iff.1 hag).1)]
    rw [hLift] at h1
    exact h1
  -- Step 2: compute the 2 mode bits `(en && g, en && !g)` using `mloadI` and `WCons.computedR`
  have hComp := WCons.computedR
    (mloadI (sCoreModeInp (h := h) (j := j) (CW := CW) (CD := CD) Lw) sCoreModeFn)
    (fun g hg => mload_classical _ _ g hg)
    (fun _ r b => sCoreModeFn b (fun i => match i with | 0 => r (.inl (.inl 0)) | 1 => r (.inl (.inr (.inl ())))))
    (fun y => by
      rw [mloadI_clean]
      funext v
      rcases v with yv | (b | t) <;> rfl)
    wBase
    (fun _ _ μ r r' hne => by
      simp only [W, selOpG, Matrix.of_apply] at hne
      split_ifs at hne with hl
      · funext b
        have he : r (.inl (.inl 0)) = r' (.inl (.inl 0)) := congrFun hl (.inl 0)
        have hg : r (.inl (.inr (.inl ()))) = r' (.inl (.inr (.inl ()))) := congrFun hl (.inr (.inl ()))
        cases b using Fin.cases with
        | zero => simp [sCoreModeFn, he, hg]
        | succ b' => fin_cases b'; simp [sCoreModeFn, he, hg]
      · exact absurd rfl hne)
  refine hComp.congrM fun u _ => ?_
  ext r r'
  simp only [W, sCoreG, selOpG, Matrix.of_apply, altsG, altG, Function.comp_apply]
  split_ifs with hl
  · have hm : modeOp (u.V (lp ((r ∘ Sum.inl) ∘ Sum.inr))
        (nbr t (lp ((r ∘ Sum.inl) ∘ Sum.inr)) (lr ((r ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)))
        (fun b => sCoreModeFn b fun i => match i with | 0 => r (.inl (.inl 0)) | 1 => r (.inl (.inr (.inl ())))) =
      execOp (u.V (lp ((r ∘ Sum.inl) ∘ Sum.inr))
        (nbr t (lp ((r ∘ Sum.inl) ∘ Sum.inr)) (lr ((r ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr)))
        (!lg ((r ∘ Sum.inl) ∘ Sum.inr)) (r (.inl (.inl 0))) := by
      cases r (.inl (.inl 0)) <;> cases hg : r (.inl (.inr (.inl ()))) <;>
        simp [modeOp, sCoreModeFn, execOp, lg, hg]
    exact congrFun (congrFun hm (r ∘ Sum.inr)) (r' ∘ Sum.inr)
  · rfl

/-! ### Four-scale piece, time slot, and node built from `sCoreW` (3 calls per colour) -/

@[irreducible] private noncomputable def qLevelW (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw)
    (t : Sec2.Col h) :
    WCons (SelectionInput.calls (j := j) (CW := CW) (CD := CD) (Tsel := Tsel)) Lw (XBG h j CW CD)
      (fun u _ => qCtlG u.V t)
      (fun t' => if t' = t then 1 else 0) := by
  have hA := noT_mapX ιQG_injective
    (noT_prepTG (j := j) (CW := CW) (CD := CD) (Lw := Lw) wa (fun _ => t))
  have hD := noT_mapX ιQG_injective
    (noT_prepTGAdj (j := j) (CW := CW) (CD := CD) (Lw := Lw) wa (fun _ => t))
  have hS := ((sCoreW (j := j) (CW := CW) (CD := CD) (Tsel := Tsel) Lw t).mapX ιSG ιSG_injective).congrM
    (fun u _ => liftOp_ιSG_sCoreG (fun p : Bits (FW h j) × Bits (FW h j) => u.V p.1 p.2) _)
  have hF := noT_maskT (Lw := Lw) (X := XBG h j CW CD) (K := Fin 1) flipTm_nodup
    (by simp [flipTm, Gate.NoT, Gate.isH])
  have hSF := (hS.post hF).congrM
    (M' := fun u _ => selOpG fun k : Bits (Fin 1) =>
      if k 0 then liftOp ιQG (liftOp eQ (flipAll * selOpG (coreE
        (fun p : Bits (FW h j) × Bits (FW h j) => u.V p.1 p.2)
        (altsG (fun p r => (p, r)) t)))) else 1)
    fun u _ => by
      rw [selOpG_mul]
      refine congrArg selOpG (funext fun k => ?_)
      rw [maskT_flipTm]
      by_cases hk : k 0
      · rw [if_pos hk, if_pos hk, if_pos hk, gateX_ιQG_gW, ← liftOp_mul ιQG_injective,
          ← liftOp_mul eQ.injective]
      · rw [if_neg hk, if_neg hk, if_neg hk, Matrix.mul_one]
  have hinj := (inpSG_injective (h := h) (j := j) (CW := CW) (CD := CD) wa).comp (eIC h).symm.injective
  have hB := WCons.computedR
    (bloadI (inpSG (j := j) (CW := CW) (CD := CD) wa ∘ (eIC h).symm) (colP h (fun _ => t)))
    (bloadI_classical _ _)
    (fun x r i => fsSG (fun _ => t) i (Sum.elim x r ∘ inpSG wa))
    (fun y => by
      rw [bloadI_clean hinj]
      simp only [Sum.elim_comp_inl_inr]
      congr 2; funext i; exact colP_fsSG (fun _ => t) (y ∘ inpSG wa) i)
    hSF
    (fun u x k r r' hne => by
      funext i
      show kQG (fun _ => t) (x wa) r = kQG (fun _ => t) (x wa) r'
      by_cases hk : k 0
      · rw [if_pos hk] at hne; exact pres_kQG (fun _ => t) (x wa) _ r r' hne
      · rw [if_neg hk] at hne
        have : r = r' := by by_contra hrr; exact hne (Matrix.one_apply_ne hrr)
        rw [this])
  have hB' := hB.congrM (M' := fun u _ => condOp ctlPG (liftOp ιQG (selT u.V t))) fun u x => by
    show gsub (fun r => fun _ : Fin 1 => kQG (fun _ => t) (x wa) r) (fun k : Bits (Fin 1) =>
      if k 0 then liftOp ιQG (liftOp eQ (flipAll * selOpG (coreE
        (fun p : Bits (FW h j) × Bits (FW h j) => u.V p.1 p.2)
        (altsG (fun p r => (p, r)) t)))) else 1) = _
    rw [gsub_ite]
    exact condOp_kQG (fun p r => (p, r)) (fun p => u.V p.1 p.2) (fun _ => t) (x wa)
  exact ((hB'.pre hA).post hD).congrM fun u _ => by rw [qCtlG_eq, Matrix.mul_assoc]

@[irreducible] private noncomputable def qLevel4W (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw)
    (t : Sec2.Col h) (Ls : Type) [Fintype Ls] [DecidableEq Ls] (sel : Ls → Lw)
    (σf : Bits Ls → Fin 4) :
    WCons (SelectionInput.calls (j := j) (CW := CW) (CD := CD) (Tsel := Tsel)) Lw (XBG h j CW CD)
      (fun u x => qCtl4 u.V t (σf (x ∘ sel)))
      (fun t' => if t' = t then 1 else 0) := by
  have hQ := (qLevelW (j := j) (CW := CW) (CD := CD) (Tsel := Tsel) Lw wa t).mapX φq φq_injective
  simp only [liftOp_φq_qCtlG] at hQ
  have hC := WCons.computedR
    (mloadI (inpQ4 (h := h) (j := j) (CW := CW) (CD := CD) sel) (fsQ4 σf))
    (fun g hg => mload_classical _ _ g hg)
    (fun x r k => fsQ4 σf k (Sum.elim x r ∘ inpQ4 sel))
    (fun y => by rw [mloadI_clean]; simp only [Sum.elim_comp_inl_inr])
    hQ
    (fun u x k r r' hne => by
      funext o
      have hp : Pres (condOp (fun r : Bits (XBG h j CW CD) =>
          r (.inl (.inl 0)) && r (.inl (.inr 0)) && !(k 0)) (liftOp ιQG (QT u.V t)))
          (fun r : Bits (XBG h j CW CD) => r ∘ Sum.inl) :=
        Pres.condOp (pres_liftOp_ιQG _ fun r => r)
      have e := hp r r' hne
      have hlab : ∀ r : Bits (XBG h j CW CD),
          (Sum.elim x r ∘ inpQ4 (h := h) (j := j) (CW := CW) (CD := CD) sel) ∘ Sum.inr =
            x ∘ sel := fun _ => rfl
      have hcoin : ∀ r : Bits (XBG h j CW CD),
          (Sum.elim x r ∘ inpQ4 (h := h) (j := j) (CW := CW) (CD := CD) sel) (Sum.inl 0) =
            r (.inl (.inr 1)) := fun _ => rfl
      simp only [fsQ4, hlab, hcoin]
      rw [show r (.inl (.inr 1)) = r' (.inl (.inr 1)) from congrFun e (.inr 1)])
  refine hC.congrM fun u x => ?_
  ext r r'
  simp only [Matrix.of_apply, qCtl4, fsQ4, Function.comp_apply, inpQ4, Sum.elim_inl, Sum.elim_inr]
  rw [condOp_apply, condOp_apply, qEn_eq (σf (x ∘ sel)) _ (r (.inl (.inr 0)))
    (r (.inl (.inr 1))) _ rfl rfl]
  rfl

@[irreducible] private noncomputable def brLevel4W (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw)
    (t : Sec2.Col h) (mA : Bool → Bool) (Ls : Type) [Fintype Ls] [DecidableEq Ls]
    (sel : Ls → Lw) (σf : Bits Ls → Fin 4) :
    WCons (SelectionInput.calls (j := j) (CW := CW) (CD := CD) (Tsel := Tsel)) Lw (XBG h j CW CD)
      (fun u x => brTG4 u.V t (σf (x ∘ sel)) (mA (x wa)))
      (fun t' => if t' = t then 1 else 0) := by
  have hQ := qLevel4W (j := j) (CW := CW) (CD := CD) (Tsel := Tsel) Lw wa t Ls sel σf
  have hPre := noT_condT (Lw := Lw) (X := XBG h j CW CD) (K := Fin 1)
    (inpB4 wa sel) (fsPre4 mA σf) tmPre4_nodup (fun x => tmPre4_pres wa sel mA σf x)
    (by simp [tmPre4, Gate.NoT, Gate.isH])
  have hPost := noT_condT (Lw := Lw) (X := XBG h j CW CD) (K := Fin 5)
    (inpB4 wa sel) (fsPost4 mA σf) tmPost4_nodup (fun x => tmPost4_pres wa sel mA σf x)
    (by simp [tmPost4, Gate.NoT, Gate.isH])
  refine ((hQ.pre hPre).post hPost).congrM fun u x => ?_
  rw [gsub_maskT _ tmPost4 (tmPost4_pres wa sel mA σf x),
    gsub_maskT _ tmPre4 (tmPre4_pres wa sel mA σf x)]
  simp only [tmPost4, tmPre4, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [brTG4_factor u.hV]
  have hpf := pf_eq4 (h := h) (j := j) (CW := CW) (CD := CD) wa sel mA σf x
  have hz : ∀ c : Bool, condOp (fun r : Bits (XBG h j CW CD) =>
      c && zEn (σf (x ∘ sel)) (r (Sum.inl (Sum.inl 0))) (r ∘ Sum.inl ∘ Sum.inr))
      (Gate.z (zWG (h := h) (j := j) (CW := CW) (CD := CD))).op =
      if c then zCtl4 (σf (x ∘ sel)) else 1 := by
    intro c; cases c
    · simp only [Bool.false_and]; exact condOp_false _
    · simp only [Bool.true_and, if_true]; rw [op_z_zWG]; rfl
  have h0 : condOp (fun r => fsPost4 mA σf 0 (Sum.elim x r ∘ inpB4 (h := h) (j := j) (CW := CW)
      (CD := CD) wa sel)) (Gate.z zWG).op = if !mA (x wa) then zCtl4 (σf (x ∘ sel)) else 1 :=
    hz (!mA (x wa))
  have h0' : condOp (fun r => fsPre4 mA σf 0 (Sum.elim x r ∘ inpB4 (h := h) (j := j) (CW := CW)
      (CD := CD) wa sel)) (Gate.z zWG).op = if mA (x wa) then zCtl4 (σf (x ∘ sel)) else 1 :=
    hz (mA (x wa))
  rw [h0, h0', ← hpf]
  cases mA (x wa)
  · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, Matrix.mul_one, Matrix.mul_assoc]
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, Matrix.mul_one, Matrix.mul_assoc]

@[irreducible] private noncomputable def lamLevel4W (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw)
    (t : Sec2.Col h) (mA : Bool → Bool) (Ls : Type) [Fintype Ls] [DecidableEq Ls]
    (sel : Ls → Lw) (σf : Bits Ls → Fin 4) :
    WCons (SelectionInput.calls (j := j) (CW := CW) (CD := CD) (Tsel := Tsel)) Lw (XLG h j CW CD)
      (fun u x => selOpG fun k : Bits (Fin 1) =>
        execOp (avgOp4 (QT u.V t) ZQ (σf (x ∘ sel))) (mA (x wa)) (k 0))
      (fun t' => if t' = t then 1 else 0) := by
  have hB := (brLevel4W (j := j) (CW := CW) (CD := CD) (Tsel := Tsel) Lw wa t mA Ls sel σf).mapX
    (Equiv.sumAssoc (Fin 1) (Fin 2) (Unit ⊕ XQ h j CW CD)) (Equiv.injective _)
  have hH := noT_ofGatesX (Lw := Lw) (gs := (Circ.hLayer (coinW 2 (Unit ⊕ XQ h j CW CD))).map
    (Gate.map (Sum.inr : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) → XLG h j CW CD))) fun g hg => by
      obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
      exact (noT_hLayer _ g₀ hg₀).map _
  refine ((hB.post hH).pre hH).congrM fun u x => ?_
  rw [Circ.listOp_map Sum.inr_injective]
  unfold brTG4
  rw [liftOp_sumAssoc_selOpG, ← selOpG_const, selOpG_mul, selOpG_mul]
  refine congrArg selOpG (funext fun k => ?_)
  rw [execOp_avgOp4, selectOp_eq_selOpG]
  rfl

@[irreducible] private noncomputable def pieceLevel4W (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw)
    (t : Sec2.Col h) (Ls : Type) [Fintype Ls] [DecidableEq Ls] (sel : Ls → Lw)
    (σf : Bits Ls → Fin 4) :
    WCons (SelectionInput.calls (j := j) (CW := CW) (CD := CD) (Tsel := Tsel)) Lw (XPG h j CW CD)
      (fun u x => selOpG fun k : Bits (Fin 1) =>
        execOp (pieceW4 u.V t (σf (x ∘ sel))) (x wa) (k 0))
      (fun t' => if t' = t then 3 else 0) := by
  let Q' : SelectionInput j CW CD Tsel → Bits Lw → Op (Fin 2 ⊕ (Unit ⊕ XQ h j CW CD)) := fun u x =>
    avgOp4 (QT u.V t) ZQ (σf (x ∘ sel))
  set Rsel : Op (XPG h j CW CD) := selOpG fun k : Bits (Fin 1) =>
    if k 0 then cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1 with hRsel
  have hL : ∀ i : Fin 3, WCons (SelectionInput.calls (j := j) (CW := CW) (CD := CD) (Tsel := Tsel)) Lw (XPG h j CW CD)
      (fun u x => liftOp (Sum.map id eP) (selOpG fun k : Bits (Fin 1) =>
        execOp (Q' u x) (mjG i (x wa)) (k 0)))
      (fun t' => if t' = t then 1 else 0) := fun i =>
    (lamLevel4W (j := j) (CW := CW) (CD := CD) (Tsel := Tsel) Lw wa t (mjG i) Ls sel σf).mapX _ eP_injective'
  have hR := noT_ctrlReflG (h := h) (j := j) (CW := CW) (CD := CD) (Lw := Lw)
  have hsteps : ∀ i : Fin 3, WCons (SelectionInput.calls (j := j) (CW := CW) (CD := CD) (Tsel := Tsel)) Lw (XPG h j CW CD)
      (fun u x => liftOp (Sum.map id eP) (selOpG fun k : Bits (Fin 1) =>
        execOp (Q' u x) (mjG i (x wa)) (k 0)) * (if i = 0 then 1 else Rsel))
      (fun t' => if t' = t then 1 else 0) := by
    intro i
    by_cases hi : i = 0
    · exact (hL i).congrM fun u x => by rw [if_pos hi, Matrix.mul_one]
    · exact ((hL i).pre hR).congrM fun u x => by rw [if_neg hi]
  have hT := WCons.ofFn 3 _ _ hsteps
  have hZ := noT_ofGatesX (Lw := Lw)
    (gs := [Gate.z (kPG (h := h) (j := j) (CW := CW) (CD := CD))]) (by simp [Gate.NoT])
  refine ((hT.post hZ).congrM fun u x => ?_).congrN fun t' => ?_
  · rw [tprod_succ, tprod_succ, tprod_succ, Node.tprod_zero]
    simp only [Circ.listOp, Matrix.one_mul, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (1 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 0 from by decide,
      if_true, if_false, Matrix.mul_one]
    rw [sign_eqG, hRsel]
    simp only [liftOp_sumMap_selOpG (Equiv.injective (eP (h := h) (j := j) (CW := CW) (CD := CD))),
      selOpG_mul]
    refine congrArg selOpG (funext fun k => ?_)
    rw [show pieceW4 u.V t (σf (x ∘ sel)) =
      liftOp eP (ampWord (Q' u x) (avgEmb (Jw (WQ h j CW) (DQ h j CD)))) from rfl,
      execOp_liftOp (Equiv.injective _), piece_prodG]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  · simp only [Fin.sum_univ_three]
    split_ifs <;> omega

@[irreducible] private noncomputable def stepLevel4W (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa we : Lw)
    (t : Sec2.Col h) (Ls : Type) [Fintype Ls] [DecidableEq Ls] (sel : Ls → Lw)
    (σf : Bits Ls → Fin 4) :
    WCons (SelectionInput.calls (j := j) (CW := CW) (CD := CD) (Tsel := Tsel)) Lw (ZNG h j CW CD)
      (fun u x => stepEG (kap t) (pieceW4 u.V t (σf (x ∘ sel))) (x wa) (x we))
      (fun t' => if t' = t then 3 else 0) := by
  have hP := (pieceLevel4W (j := j) (CW := CW) (CD := CD) (Tsel := Tsel) Lw wa t Ls sel σf).mapX
    (Sum.map id (Sum.inr : WN h j CW ⊕ DQ h j CD → ZNG h j CW CD))
    (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩)
  have hP' := hP.congrM (fun u _ => liftOp_sumMap_selOpG Sum.inr_injective _)
  have hEn := (WCons.computedR
    (mloadI (fun _ : Fin 1 => (Sum.inl we : Lw ⊕ ZNG h j CW CD)) (fun (_ : Fin 1) v => v 0))
    (fun g hg => mload_classical _ _ g hg)
    (fun x _ _ => x we)
    (fun y => by rw [mloadI_clean]; rfl) hP'
    (fun u _ _ _ _ _ => rfl)).congrM
    (M' := fun u x => onSys (execOp (pieceW4 u.V t (σf (x ∘ sel))) (x wa) (x we)))
    fun u x => by
      rw [onSys_eq]; rfl
  have hPre := noT_tsSwapG (t := h + 1) (W := WN h j CW) (D := DQ h j CD) wa we
    (fun a e => e && a) (fun _ => kap t) (fun _ => kap_ne_zb t)
  have hPost := noT_tsSwapG (t := h + 1) (W := WN h j CW) (D := DQ h j CD) wa we
    (fun a e => e && !a) (fun _ => kap t) (fun _ => kap_ne_zb t)
  exact ((hEn.post hPost).pre hPre).congrM fun u _ => by
    unfold stepEG
    simp only [Matrix.mul_assoc]

private lemma x_listOp_mul_self {W : Type} [Fintype W] [DecidableEq W] (w : W) :
    Circ.listOp [Gate.x w] * Circ.listOp [Gate.x w] = 1 := by
  simp only [Circ.listOp, Matrix.one_mul]
  have h := Gate.op_conjTranspose_mul_self (Gate.x w)
  have hH : (Gate.x w).opᴴ = (Gate.x w).op := by
    rw [Node.op_x']
    exact Node.mono_invol_conjTranspose (Node.xFun_xFun w)
  rwa [hH] at h

set_option maxHeartbeats 400000 in
/-- Choose all wiring, local circuits and three slots per colour before receiving any
child unitaries or implementations of the selector operations. The local circuits consist of
elementary gates, so `build s` is elementary for every elementary choice `s` of the selectors. -/
theorem uniform_recursive_node :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T)
      (build : Selectors (SelPort h j CW CD) Tsel → Circ (NW4 h j CW CD ⊕ T)),
      UniformBuilt build (fun _ => 3) ∧
      (∀ s : Selectors (SelPort h j CW CD) Tsel, (∀ t, (s t).Elem) → (build s).Elem) ∧
      ∀ u : SelectionInput j CW CD Tsel,
        Implements (build u.calls) (cleanEmb (NW4 h j CW CD) T) (nodeG4 u.V 1 1) := by
  let cs := (Sec2.colList h).reverse
  -- Label wires `Fin 2 ⊕ Fin 4`: `Fin 2` holds `(a, e)` (fixed to `(false, true)` at the end),
  -- `Fin 4` holds the four-scale selector qubits.
  let wa : Fin 2 ⊕ Fin 4 := .inl 0
  let we : Fin 2 ⊕ Fin 4 := .inl 1
  -- Build the timestamped product over all `s = 2^h` colours in `cs`
  have hTs := WCons.ofFn cs.length
    (fun i (u : SelectionInput j CW CD Tsel) x => stepEG (kap (cs.get i)) (pieceW4 u.V (cs.get i) (σOf (x ∘ Sum.inr))) (x wa) (x we))
    (fun i t' => if t' = cs.get i then 3 else 0)
    (fun i => stepLevel4W (j := j) (CW := CW) (CD := CD) (Tsel := Tsel) (Fin 2 ⊕ Fin 4) wa we (cs.get i) (Fin 4) Sum.inr σOf)
  -- Each colour occurs exactly once in `cs = (Sec2.colList h).reverse`, so total calls = 3!
  have hCall3 : ∀ t' : Sec2.Col h, (∑ i : Fin cs.length, if t' = cs.get i then 3 else 0) = 3 := by
    intro t'
    have hmem : t' ∈ cs := List.mem_reverse.2 (Sec2.mem_colList h t')
    have hnd : cs.Nodup := List.nodup_reverse.2 (Sec2.colList_nodup h)
    obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.1 hmem
    rw [Finset.sum_eq_single i₀]
    · rw [if_pos hi₀.symm]
    · intro i _ hne
      rw [if_neg]
      intro heq
      apply hne
      exact (hnd.get_inj_iff.1 (hi₀.trans heq)).symm
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  have hTs' := (hTs.congrN hCall3).mapX eNG eNG.injective
  -- Pre/post outer grade flip `XG` and grade-0 phase `PhG` (at `vw = [], ww = []`)
  have hPre := noT_mapX (dqX_injective (CW := CW)) (noT_ofGatesX (Lw := Fin 2 ⊕ Fin 4)
    (X := DQ h j CD) (gs := [Gate.x (Sum.inl ())]) (by simp [Gate.NoT]))
  have hPost := noT_mapX (dqX_injective (CW := CW)) (noT_ofGatesX (Lw := Fin 2 ⊕ Fin 4)
    (X := DQ h j CD) (gs := phGates (h := h) (j := j) (CD := CD)) (by simp [phGates, Gate.NoT]))
  have hCore := (hTs'.pre hPre).post hPost
  -- Move `Fin 4` from label to persistent wires (`unlabel`), add `tmN4` and `HcG 4`
  have hUnlab := (hCore.unlabel).mapX
    (Sum.map id (Sum.inr : XNG h j CW CD → Unit ⊕ XNG h j CW CD))
    (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩)
  have hTm := noT_condT (Lw := Fin 2) (X := XN4 h j CW CD) (K := Fin 2)
    (inpN4 (1 : Fin 2)) fsN4 tmN4_nodup (fun x => tmN4_pres (1 : Fin 2) x)
    (by simp [tmN4, Gate.NoT, Gate.isH])
  have hH := noT_ofGatesX (Lw := Fin 2) (noT_hLayer (coinW 4 (Unit ⊕ XNG h j CW CD)))
  have hNode := ((hUnlab.pre hH).post hTm).post hH
  -- Now move `Fin 2` into temporaries (prepare `xFT` via `Gate.x` on wire `1`, run `hNode`, uncompute)
  -- and transport `XN4` back to `NW4` via `e4.symm`!
  let Tfin := Fin 2 ⊕ hNode.T
  let eAll : ((Fin 2 ⊕ XN4 h j CW CD) ⊕ hNode.T) ≃ (NW4 h j CW CD ⊕ Tfin) :=
    { toFun := fun
        | .inl (.inl i) => .inr (.inl i)
        | .inl (.inr x) => .inl (e4.symm x)
        | .inr t => .inr (.inr t)
      invFun := fun
        | .inl x => .inl (.inr (e4 x))
        | .inr (.inl i) => .inl (.inl i)
        | .inr (.inr t) => .inr t
      left_inv := fun a => by rcases a with (i | x) | t <;> simp
      right_inv := fun a => by rcases a with x | (i | t) <;> simp }
  let x1 : Gate (NW4 h j CW CD ⊕ Tfin) := Gate.x (.inr (.inl 1))
  let cFinal : Selectors (SelPort h j CW CD) Tsel → Circ (NW4 h j CW CD ⊕ Tfin) := fun s =>
    (Circ.ofList [x1]).seq (((hNode.c s).map eAll).seq (Circ.ofList [x1]))
  have hx1 : (Circ.ofList [x1]).Elem := ⟨trivial, trivial⟩
  have hbuilt : UniformBuilt cFinal (fun _ => 3) :=
    (UniformBuilt.seq (UniformBuilt.fixed _ hx1)
      (UniformBuilt.seq (UniformBuilt.map _ eAll.injective hNode.built)
        (UniformBuilt.fixed _ hx1))).congr fun _ => by omega
  refine ⟨Tfin, inferInstance, inferInstance, cFinal, hbuilt, hbuilt.elem, ?_⟩
  · intro u
    -- Identify the `x = (false, true)` slice of `hNode` with `liftOp e4 (nodeG4 u.V 1 1)`
    let xFT : Bits (Fin 2) := fun i => decide (i = 1)
    have hSlice : (Circ.listOp (Circ.hLayer (coinW 4 (Unit ⊕ XNG h j CW CD))) *
        (gsub (fun r => fun κ => fsN4 κ (Sum.elim xFT r ∘ inpN4 (1 : Fin 2))) (maskT tmN4) *
          (liftOp (Sum.map id Sum.inr)
            (selOpG fun s : Bits (Fin 4) =>
              liftOp (dqX (CW := CW)) (Circ.listOp (phGates (h := h) (j := j) (CD := CD))) *
              (liftOp eNG (tprod cs.length fun i =>
                stepEG (kap (cs.get i)) (pieceW4 u.V (cs.get i) (σOf s)) false true) *
              liftOp (dqX (CW := CW)) (Circ.listOp [Gate.x (Sum.inl ())]))))) *
        Circ.listOp (Circ.hLayer (coinW 4 (Unit ⊕ XNG h j CW CD)))) =
        liftOp e4 (nodeG4 u.V 1 1) := by
      have hprod : ∀ s : Bits (Fin 4),
          liftOp (dqX (CW := CW)) (Circ.listOp (phGates (h := h) (j := j) (CD := CD))) *
            (liftOp eNG (tprod cs.length fun i =>
              stepEG (kap (cs.get i)) (pieceW4 u.V (cs.get i) (σOf s)) false true) *
            liftOp (dqX (CW := CW)) (Circ.listOp [Gate.x (Sum.inl ())])) =
          execOp (gnodeSem4 cs (fun p : Bits (FW h j) × Bits (FW h j) => u.V p.1 p.2) (σOf s)
            ⟨fun p r => (p, r), [], [], le_rfl, le_rfl⟩) false true := by
        intro s
        unfold gnodeSem4
        rw [execOp_liftOp eNG.injective, execOp_nodeOpG4, liftOp_mul eNG.injective,
          liftOp_mul eNG.injective, execOp_tsListG4_eq]
        have hcol : ∀ i : Fin cs.length, colAtG cs i false = cs.get i := fun _ => rfl
        simp only [hcol, preW, postW, if_true, Bool.false_eq_true, if_false, List.map_nil,
          List.nil_append, S1.adjL, List.reverse_nil, List.append_nil, dqX,
          ← liftOp_comp eNG.injective dqN_injective, Matrix.mul_assoc]
      simp_rw [hprod]
      rw [gsub_maskT _ tmN4 (tmN4_pres (1 : Fin 2) xFT)]
      simp only [tmN4, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, Matrix.mul_one]
      rw [tmN4_eq, liftOp_sumMap_selOpG Sum.inr_injective, selOpG_mul]
      have hG4 := execOp_gnodeSemN4 cs (fun p : Bits (FW h j) × Bits (FW h j) => u.V p.1 p.2)
        ⟨fun p r => (p, r), [], [], le_rfl, le_rfl⟩ false true
      rw [execOp_fwd] at hG4
      have hSem : gnodeSemN4 cs (fun p : Bits (FW h j) × Bits (FW h j) => u.V p.1 p.2)
          ⟨fun p r => (p, r), [], [], le_rfl, le_rfl⟩ = liftOp e4 (nodeG4 u.V 1 1) := by
        unfold gnodeSemN4
        rw [Circ.listOp, nodeG4'_colList]
      rw [← hSem, hG4]
      simp only [HcG, Matrix.mul_assoc, xFT, decide_true]
      congr 2
      refine congrArg selOpG (funext fun b => ?_)
      rw [Matrix.smul_mul]
    let embM : (Fin 2 ⊕ XN4 h j CW CD) → (NW4 h j CW CD ⊕ Tfin) := fun
      | .inl i => .inr (.inl i)
      | .inr x => .inl (e4.symm x)
    have hw : WireCompat eAll Sum.inl embM (Equiv.refl _) :=
      { inj_f := eAll.injective
        inj_i₁ := Sum.inl_injective
        inj_i₂ := by
          rintro (i | x) (i' | x') he
          · cases he; rfl
          · cases he
          · cases he
          · simp [embM] at he; rw [he]
        inj_h := Function.injective_id
        comm := fun a => by cases a <;> rfl
        temp := by
          rintro (p | t) ha
          · exact absurd ⟨p, rfl⟩ ha
          · rintro ⟨q, hq⟩; cases q <;> simp [eAll, embM] at hq }
    have htr := hNode.tr u
    rw [← implements_iff_transfers, cleanEmb_eq] at htr
    have hmap := htr.map hw
    simp only [Equiv.coe_refl, liftOp_id] at hmap
    let fM : Bits (NW4 h j CW CD) → Bits (Fin 2 ⊕ XN4 h j CW CD) :=
      fun z => Sum.elim xFT (z ∘ e4.symm)
    have hPrep : Circ.listOp [x1] * cleanEmb (NW4 h j CW CD) Tfin =
        bemb (zeroExt embM) * bemb fM := by
      rw [cleanEmb_eq, bemb_mul_bemb]
      have hcl : ∀ g ∈ ([x1] : List (Gate (NW4 h j CW CD ⊕ Tfin))), Circ.Classical g := by
        intro g hg; rw [List.mem_singleton] at hg; subst hg; trivial
      rw [Circ.listOp_classical _ hcl, bemb, bemb, mono_mul_mono]
      congr 1
      · have hEmbInj : Function.Injective embM := hw.inj_i₂
        funext k w
        simp only [Function.comp_apply, id_eq, Circ.listFn, Gate.fn, x1, xFun, Function.update_apply]
        rcases w with x | (i | kt)
        · have hne : (Sum.inl x : NW4 h j CW CD ⊕ Tfin) ≠ .inr (.inl 1) := by simp
          rw [if_neg hne, zeroExt_apply_image Sum.inl_injective]
          have hxm : (Sum.inl x : NW4 h j CW CD ⊕ Tfin) = embM (.inr (e4 x)) := by simp [embM]
          rw [hxm, show zeroExt embM (fM k) (embM (.inr (e4 x))) = fM k (.inr (e4 x)) from
            zeroExt_apply_image hEmbInj (fM k) (.inr (e4 x))]
          simp [fM]
        · change (if (Sum.inr (.inl i) : NW4 h j CW CD ⊕ Tfin) = .inr (.inl 1) then _ else _) =
            zeroExt embM (fM k) (embM (.inl i))
          rw [show zeroExt embM (fM k) (embM (.inl i)) = fM k (.inl i) from
            zeroExt_apply_image hEmbInj (fM k) (.inl i)]
          have hzi : zeroExt (Sum.inl : NW4 h j CW CD → NW4 h j CW CD ⊕ Tfin) k (.inr (.inl i)) =
              false := zeroExt_apply_of_not_mem _ _ (by rintro ⟨p, hp⟩; cases hp)
          by_cases hi : i = 1
          · subst hi
            rw [if_pos rfl, hzi]; rfl
          · have hne : (Sum.inr (.inl i) : NW4 h j CW CD ⊕ Tfin) ≠ .inr (.inl 1) := by
              intro h; apply hi; cases h; rfl
            rw [if_neg hne, hzi]
            simp [fM, xFT, hi]
        · have hne : (Sum.inr (.inr kt) : NW4 h j CW CD ⊕ Tfin) ≠ .inr (.inl 1) := by simp
          rw [if_neg hne]
          have hz1 : zeroExt (Sum.inl : NW4 h j CW CD → NW4 h j CW CD ⊕ Tfin) k (.inr (.inr kt)) =
              false := zeroExt_apply_of_not_mem _ _ (by rintro ⟨p, hp⟩; cases hp)
          have hz2 : zeroExt embM (fM k) (.inr (.inr kt)) = false :=
            zeroExt_apply_of_not_mem _ _ (by rintro ⟨q, hq⟩; cases q <;> simp [embM] at hq)
          rw [hz1, hz2]
      · funext k; simp
    have hInv : Circ.listOp [x1] * Circ.listOp [x1] = 1 :=
      x_listOp_mul_self (W := NW4 h j CW CD ⊕ Tfin) (.inr (.inl 1))
    have hInter : selOpG (fun x : Bits (Fin 2) =>
        Circ.listOp (Circ.hLayer (coinW 4 (Unit ⊕ XNG h j CW CD))) *
          ((gsub (fun r => fun κ => fsN4 κ (Sum.elim x r ∘ inpN4 (1 : Fin 2))) (maskT tmN4)) *
            ((liftOp (Sum.map id Sum.inr)
              (selOpG fun s : Bits (Fin 4) =>
                liftOp (dqX (CW := CW)) (Circ.listOp (phGates (h := h) (j := j) (CD := CD))) *
                (liftOp eNG (tprod cs.length fun i =>
                  stepEG (kap (cs.get i)) (pieceW4 u.V (cs.get i) (σOf ((Sum.elim x s) ∘ Sum.inr)))
                    ((Sum.elim x s) wa) ((Sum.elim x s) we)) *
                liftOp (dqX (CW := CW)) (Circ.listOp [Gate.x (Sum.inl ())])))) *
            Circ.listOp (Circ.hLayer (coinW 4 (Unit ⊕ XNG h j CW CD)))))) * bemb fM =
        bemb fM * nodeG4 u.V 1 1 := by
      ext q r
      rw [mul_bemb_apply, bemb_mul_apply]
      have hRHS : (∑ r' : Bits (NW4 h j CW CD), if q = fM r' then nodeG4 u.V 1 1 r' r else 0) =
          if q ∘ Sum.inl = xFT then nodeG4 u.V 1 1 (q ∘ Sum.inr ∘ e4) r else 0 := by
        by_cases hq : q ∘ Sum.inl = xFT
        · rw [if_pos hq, Finset.sum_eq_single (q ∘ Sum.inr ∘ e4)]
          · have hqeq : q = fM (q ∘ Sum.inr ∘ e4) := by
              funext v; rcases v with i | x
              · exact congrFun hq i
              · simp [fM]
            rw [if_pos hqeq]
          · intro r' _ hr'
            rw [if_neg]
            intro heq; apply hr'; funext x
            have := congrFun heq (.inr (e4 x))
            simpa [fM] using this.symm
          · simp
        · rw [if_neg hq]
          refine Finset.sum_eq_zero fun r' _ => ?_
          rw [if_neg]
          intro heq; apply hq; funext i
          exact congrFun heq (.inl i)
      rw [hRHS, selOpG, Matrix.of_apply]
      simp only [fM, Sum.elim_comp_inl, Sum.elim_comp_inr]
      by_cases hq : q ∘ Sum.inl = xFT
      · rw [if_pos hq, if_pos hq, hq]
        have hS' : Circ.listOp (Circ.hLayer (coinW 4 (Unit ⊕ XNG h j CW CD))) *
            ((gsub (fun r => fun κ => fsN4 κ (Sum.elim xFT r ∘ inpN4 (1 : Fin 2))) (maskT tmN4)) *
              ((liftOp (Sum.map id Sum.inr)
                (selOpG fun s : Bits (Fin 4) =>
                  liftOp (dqX (CW := CW)) (Circ.listOp (phGates (h := h) (j := j) (CD := CD))) *
                  (liftOp eNG (tprod cs.length fun i =>
                    stepEG (kap (cs.get i)) (pieceW4 u.V (cs.get i) (σOf s))
                      ((Sum.elim xFT s) wa) ((Sum.elim xFT s) we)) *
                  liftOp (dqX (CW := CW)) (Circ.listOp [Gate.x (Sum.inl ())])))) *
              Circ.listOp (Circ.hLayer (coinW 4 (Unit ⊕ XNG h j CW CD))))) =
            liftOp e4 (nodeG4 u.V 1 1) := by
          have h2 : ∀ s : Bits (Fin 4), (Sum.elim xFT s) wa = false := fun _ => rfl
          have h3 : ∀ s : Bits (Fin 4), (Sum.elim xFT s) we = true := fun _ => rfl
          simp only [h2, h3]
          rw [← Matrix.mul_assoc (gsub _ _), ← Matrix.mul_assoc]
          exact hSlice
        rw [congrFun (congrFun hS' (q ∘ Sum.inr)) (r ∘ e4.symm), liftOp_apply e4.injective]
        have hag : AgreeOff e4 (q ∘ Sum.inr) (r ∘ e4.symm) :=
          fun w hw => absurd ⟨e4.symm w, e4.apply_symm_apply w⟩ hw
        rw [if_pos hag]
        have eR : (r ∘ e4.symm) ∘ e4 = r := by funext x; simp
        rw [eR]
        rfl
      · rw [if_neg hq, if_neg hq]
    have hA : Transfers (Circ.ofList [x1]) (cleanEmb (NW4 h j CW CD) Tfin)
        (bemb (zeroExt embM) * bemb fM) 1 := by
      apply transfers_ofList; rw [Matrix.mul_one]; exact hPrep
    have hB : Transfers ((hNode.c u.calls).map eAll) (bemb (zeroExt embM) * bemb fM)
        (bemb (zeroExt embM) * bemb fM) (nodeG4 u.V 1 1) := by
      have hB' := TransfersW.mul_right (implements_iff_transfers.1 hmap)
        (N := bemb fM) (N' := bemb fM) (Y := nodeG4 u.V 1 1) hInter
      exact hB'
    have hC : Transfers (Circ.ofList [x1]) (bemb (zeroExt embM) * bemb fM)
        (cleanEmb (NW4 h j CW CD) Tfin) 1 := by
      apply transfers_ofList
      rw [Matrix.mul_one, ← hPrep, ← Matrix.mul_assoc, hInv, Matrix.one_mul]
    have hAll := Transfers.seq hA (Transfers.seq hB hC)
    rw [Matrix.one_mul, Matrix.mul_one] at hAll
    exact implements_iff_transfers.2 hAll

end NodeCircuit

section ConcreteNode

variable {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]
variable (V : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
variable (hV : ∀ p r, V p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
variable {Tsel : Sec2.Col h → Type} [∀ t, Fintype (Tsel t)] [∀ t, DecidableEq (Tsel t)]
variable (cSel : ∀ t : Sec2.Col h, Circ ((Fin 2 ⊕ (Fin (h + 2 * j) ⊕ (CW ⊕ CD))) ⊕ Tsel t))
variable (hcSel : ∀ t : Sec2.Col h,
  Implements (cSel t)
    (cleanEmb (Fin 2 ⊕ (Fin (h + 2 * j) ⊕ (CW ⊕ CD))) (Tsel t))
    (modeSelect (colourProgs V t)))

include hV hcSel in
/-- **Full four-scale recursive block-encoding circuit** for arbitrary `(h, j, CW, CD)`,
implementing `Prog.nodeG4 V 1 1` and using **exactly three** coherent selections from each
colour set `t : Sec2.Col h`. All other gates are elementary, so the circuit is elementary if the
selection circuits are. -/
theorem exists_recursive_node_circuit :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T)
      (c : Circ (NW4 h j CW CD ⊕ T)),
      Implements c (cleanEmb (NW4 h j CW CD) T) (nodeG4 V 1 1) ∧
      BuiltFrom cSel c (fun _ => 3) ∧
      ((∀ t, (cSel t).Elem) → c.Elem) := by
  obtain ⟨T, fT, dT, build, hb, hel, himp⟩ :=
    uniform_recursive_node (j := j) (CW := CW) (CD := CD) (Tsel := Tsel)
  exact ⟨T, fT, dT, build cSel, himp ⟨V, hV, cSel, hcSel⟩, hb.plug cSel, hel cSel⟩

end ConcreteNode

/-! ### Clean block identity (Lemma 4.2) and fifth-order remainder bound (Lemma 4.1) -/

/-- One-level `Sec5.Shape` for arbitrary power-of-two `(D = 2^{h+j}, b = 2^{bexp})`. -/
def oneStepShape (bexp h j : ℕ) : Sec5.Shape where
  b := 2 ^ bexp
  hb := Nat.two_pow_pos bexp
  R _ := 2 ^ (h + j)
  H _ := h
  hR _ := Nat.two_pow_pos (h + j)

/-- Standard bijection `Bits (Fin bexp) ≃ Fin (2^bexp)`. -/
def stdEnc0 (bexp h j : ℕ) : Bits (Fin bexp) ≃ Fin (oneStepShape bexp h j).b :=
  Rk.eqvOfCard (by rw [Rk.card_eq_fintypeCard]; simp [oneStepShape])

/-- Standard bijection `Bits (FW h j) ≃ Fin (2^{h+j})`. -/
def stdEncB (bexp h j : ℕ) : ∀ k, Bits (FW h j) ≃ Fin ((oneStepShape bexp h j).R k) :=
  fun _ => Rk.eqvOfCard (by
    rw [Rk.card_eq_fintypeCard]
    simp [oneStepShape, FW, Fintype.card_sum, pow_add])

/-- This result holds under the hypotheses of `Graded.RecursiveBlock.lemma32_exact_recursive`. **Lemma 4.2 (`lem:exact-recursive`)**: for arbitrary power-of-two parameters
`D = 2^{h+j}`, `b = 2^{bexp}`, `s = 2^h` (`s ≤ D`), any common work register `CW`, any
`D × D` array of unitary child programs `V_{p,r}` on `CW ⊕ Fin bexp` with clean blocks
`C_{p,r}`, and any family of per-colour coherent-selection circuits `cSel t` (selecting among
the `D² / s` programs of colour `t`, their adjoints, and the identity):

1. the `D²` cells partition into `s = 2^h` disjoint colour sets of size `D² / s` each;
2. there exists a circuit `c` implementing a unitary `U_node = nodeG4 V 1 1` using **exactly
   three** coherent selections from each colour set (`BuiltFrom cSel c (fun _ => 3)`), and `c`
   consists of elementary gates if every selection circuit does;
3. **with NO small-norm hypothesis**, the transported clean block `K` of `U_node` equals
   `Sec2.Gmap (Sec2.nodeCol grp) (2 • Â)`, where `Â = (s / (4 D)) • C_arr` and `2 • Â = C_arr / (2 κ)`. -/
theorem lemma32_exact_recursive {h j bexp : ℕ} {CW : Type} [Fintype CW] [DecidableEq CW]
    (V : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ Fin bexp))
    (hV : ∀ p r, V p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ Fin bexp)) ℂ)
    {Tsel : Sec2.Col h → Type} [∀ t, Fintype (Tsel t)] [∀ t, DecidableEq (Tsel t)]
    (cSel : ∀ t : Sec2.Col h, Circ ((Fin 2 ⊕ (Fin (h + 2 * j) ⊕ (CW ⊕ Fin bexp))) ⊕ Tsel t))
    (hcSel : ∀ t : Sec2.Col h,
      Implements (cSel t)
        (cleanEmb (Fin 2 ⊕ (Fin (h + 2 * j) ⊕ (CW ⊕ Fin bexp))) (Tsel t))
        (modeSelect (colourProgs V t))) :
    let sh := oneStepShape bexp h j
    let enc0 := stdEnc0 bexp h j
    let encB := stdEncB bexp h j
    let grp : Fin (sh.R 0) → Sec2.Col h := fun i => grpB ((encB 0).symm i)
    let C : Sec5.Cell sh 0 → Sec5.Mat sh 0 := fun pr =>
      toIx enc0 encB 0 (Cb V ((encB 0).symm pr.1) ((encB 0).symm pr.2))
    let Ahat : Sec5.Mat sh 1 := ((((2 : ℝ) ^ h / (4 * (2 : ℝ) ^ (h + j)) : ℝ) : ℂ)) • Sec5.asm C
    (∀ t₁ t₂ : Sec2.Col h, t₁ ≠ t₂ → Disjoint (colourSet h j t₁) (colourSet h j t₂)) ∧
    Finset.univ.biUnion (colourSet h j) = Finset.univ ∧
    (∀ t : Sec2.Col h, (colourSet h j t).card = 2 ^ (h + 2 * j)) ∧
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T)
      (c : Circ (NW4 h j CW (Fin bexp) ⊕ T)),
      Implements c (cleanEmb (NW4 h j CW (Fin bexp)) T) (nodeG4 V 1 1) ∧
      BuiltFrom cSel c (fun _ => 3) ∧
      ((∀ t, (cSel t).Elem) → c.Elem) ∧
      toIx enc0 encB 1 ((J4 : Matrix (Bits (NW4 h j CW (Fin bexp)))
        (Bits (DW bexp (fun _ => h) (fun _ => j) 1)) ℂ)ᴴ * nodeG4 V 1 1 * J4) =
        Sec2.Gmap (Sec2.nodeCol grp) ((2 : ℂ) • Ahat) := by
  dsimp only
  refine ⟨fun _ _ hne => colourSet_disjoint h j hne, colourSet_biUnion h j, colourSet_card h j, ?_⟩
  obtain ⟨T, fT, dT, c, himp, hbuilt, helem⟩ := exists_recursive_node_circuit V hV cSel hcSel
  refine ⟨T, fT, dT, c, himp, hbuilt, helem, ?_⟩
  let sh := oneStepShape bexp h j
  let enc0 := stdEnc0 bexp h j
  let encB := stdEncB bexp h j
  let grp : Fin (sh.R 0) → Sec2.Col h := fun i => grpB ((encB 0).symm i)
  let C : Sec5.Cell sh 0 → Sec5.Mat sh 0 := fun pr =>
    toIx enc0 encB 0 (Cb V ((encB 0).symm pr.1) ((encB 0).symm pr.2))
  have hgrp : ∀ p, grp (encB 0 p) = grpB p := fun p => by simp [grp]
  have hC : ∀ p r, toIx enc0 encB 0 (Cb V p r) = C (encB 0 p, encB 0 r) := fun p r => by simp [C]
  have hbr := node_bridgeG (bexp := bexp) (hc := fun _ => h) (jc := fun _ => j) (sh := sh)
    enc0 encB 0 hV grp hgrp C hC 1 1
  simp only [map_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hbr
  rw [hbr]
  congr 1
  rw [smul_smul]
  congr 1
  have hreal : (1 / 2 : ℝ) ^ (j + 1) = 2 * ((2 : ℝ) ^ h / (4 * (2 : ℝ) ^ (h + j))) := by
    have h2h : (2 : ℝ) ^ h ≠ 0 := by positivity
    have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
    have hcancel : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by
      rw [← mul_pow]; norm_num
    rw [pow_succ, pow_add]
    calc (1 / 2 : ℝ) ^ j * (1 / 2)
        = ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j) * (2 : ℝ) ^ h / (2 * ((2 : ℝ) ^ h * (2 : ℝ) ^ j)) := by
          field_simp
      _ = (2 : ℝ) ^ h / (2 * ((2 : ℝ) ^ h * (2 : ℝ) ^ j)) := by rw [hcancel, one_mul]
      _ = 2 * ((2 : ℝ) ^ h / (4 * ((2 : ℝ) ^ h * (2 : ℝ) ^ j))) := by ring
  exact_mod_cast hreal

/-- This result holds under the hypotheses of `Graded.RecursiveBlock.lemma31_recursive_block_encoding`. **Lemma 4.1 (`lem:remainder`)**: for arbitrary power-of-two `(D = 2^{h+j}, b = 2^{bexp},
s = 2^h)` (`s ≤ D`), partitions the `D²` programs into `s` colour sets of `D² / s` programs
each, constructs a circuit using **exactly three** coherent selections from each colour set
(`BuiltFrom cSel c (fun _ => 3)`) and elementary gates, so that it is elementary if every
selection circuit is, and proves that its clean block `K` satisfies
`‖K - Â‖ ≤ (256 / 105) r_s⁴ (2 ‖Â‖)⁵` with `r_s = 1 + h = 1 + log₂ s` provided
`4 r_s ‖Â‖ ≤ 1 / 2`. -/
theorem lemma31_recursive_block_encoding {h j bexp : ℕ} {CW : Type} [Fintype CW] [DecidableEq CW]
    (V : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ Fin bexp))
    (hV : ∀ p r, V p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ Fin bexp)) ℂ)
    {Tsel : Sec2.Col h → Type} [∀ t, Fintype (Tsel t)] [∀ t, DecidableEq (Tsel t)]
    (cSel : ∀ t : Sec2.Col h, Circ ((Fin 2 ⊕ (Fin (h + 2 * j) ⊕ (CW ⊕ Fin bexp))) ⊕ Tsel t))
    (hcSel : ∀ t : Sec2.Col h,
      Implements (cSel t)
        (cleanEmb (Fin 2 ⊕ (Fin (h + 2 * j) ⊕ (CW ⊕ Fin bexp))) (Tsel t))
        (modeSelect (colourProgs V t)))
    (hSmall :
      let sh := oneStepShape bexp h j
      let enc0 := stdEnc0 bexp h j
      let encB := stdEncB bexp h j
      let C : Sec5.Cell sh 0 → Sec5.Mat sh 0 := fun pr =>
        toIx enc0 encB 0 (Cb V ((encB 0).symm pr.1) ((encB 0).symm pr.2))
      let Ahat : Sec5.Mat sh 1 := ((((2 : ℝ) ^ h / (4 * (2 : ℝ) ^ (h + j)) : ℝ) : ℂ)) • Sec5.asm C
      4 * ((h : ℝ) + 1) * ‖Ahat‖ ≤ 1 / 2) :
    let sh := oneStepShape bexp h j
    let enc0 := stdEnc0 bexp h j
    let encB := stdEncB bexp h j
    let C : Sec5.Cell sh 0 → Sec5.Mat sh 0 := fun pr =>
      toIx enc0 encB 0 (Cb V ((encB 0).symm pr.1) ((encB 0).symm pr.2))
    let Ahat : Sec5.Mat sh 1 := ((((2 : ℝ) ^ h / (4 * (2 : ℝ) ^ (h + j)) : ℝ) : ℂ)) • Sec5.asm C
    (∀ t₁ t₂ : Sec2.Col h, t₁ ≠ t₂ → Disjoint (colourSet h j t₁) (colourSet h j t₂)) ∧
    Finset.univ.biUnion (colourSet h j) = Finset.univ ∧
    (∀ t : Sec2.Col h, (colourSet h j t).card = 2 ^ (h + 2 * j)) ∧
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T)
      (c : Circ (NW4 h j CW (Fin bexp) ⊕ T)),
      Implements c (cleanEmb (NW4 h j CW (Fin bexp)) T) (nodeG4 V 1 1) ∧
      BuiltFrom cSel c (fun _ => 3) ∧
      ((∀ t, (cSel t).Elem) → c.Elem) ∧
      ‖toIx enc0 encB 1 ((J4 : Matrix (Bits (NW4 h j CW (Fin bexp)))
        (Bits (DW bexp (fun _ => h) (fun _ => j) 1)) ℂ)ᴴ * nodeG4 V 1 1 * J4) - Ahat‖ ≤
        256 / 105 * ((h : ℝ) + 1) ^ 4 * (2 * ‖Ahat‖) ^ 5 := by
  obtain ⟨hdisj, hcov, hcard, T, fT, dT, c, himp, hbuilt, helem, hK⟩ :=
    lemma32_exact_recursive V hV cSel hcSel
  refine ⟨hdisj, hcov, hcard, T, fT, dT, c, himp, hbuilt, helem, ?_⟩
  rw [hK]
  let sh := oneStepShape bexp h j
  let enc0 := stdEnc0 bexp h j
  let encB := stdEncB bexp h j
  let grp : Fin (sh.R 0) → Sec2.Col h := fun i => grpB ((encB 0).symm i)
  let C : Sec5.Cell sh 0 → Sec5.Mat sh 0 := fun pr =>
    toIx enc0 encB 0 (Cb V ((encB 0).symm pr.1) ((encB 0).symm pr.2))
  let Ahat : Sec5.Mat sh 1 := ((((2 : ℝ) ^ h / (4 * (2 : ℝ) ^ (h + j)) : ℝ) : ℂ)) • Sec5.asm C
  have hnorm2 : ‖(2 : ℂ) • Ahat‖ = 2 * ‖Ahat‖ := by
    rw [norm_smul]; norm_num
  have hB : 2 * ((h : ℝ) + 1) * ‖(2 : ℂ) • Ahat‖ ≤ 1 / 2 := by
    rw [hnorm2]; linarith
  have hRem := Sec2.norm_Gmap_sub_le (Sec2.nodeCol grp) ((2 : ℂ) • Ahat) hB
  have hhalf : (1 / 2 : ℂ) • ((2 : ℂ) • Ahat) = Ahat := by
    rw [smul_smul]; norm_num
  rw [hhalf, hnorm2] at hRem
  exact hRem

end RecursiveBlock

end Graded
