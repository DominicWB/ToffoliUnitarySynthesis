import GradedSynthesis.Closures.PaperForms.SingleProgramSums
import GradedSynthesis.Closures.PaperForms.ControlledPrograms
import GradedSynthesis.Closures.Elementary.ScheduleAndCoherence

/-!
# Cost of a single program (Lemma 7.4)

`single_program` states Lemma 7.4 with all its clauses for one application of a fixed program of
dimension `d = 2^l`, `l ≥ 4095`, with one constant for all `l`. All temporary qubits start in
`|0⟩`. The bounds on the sums over the calls are tied to the circuit:

* it sets the three indicators of the empty label (`rootIndicators`), and Hadamard gates and the
  controlled-`Z` gates of the phase operations at the root (`rootHadamards`, `rootPhases`) prepare
  the product of the `3 L_0` phase states of the program (`listOp_root`);
* the rest, apart from resetting the three indicators, is the circuit of Lemma 7.1. One
  decomposition of it (`Splits`) gives its ordered list of widths, its calls, the bits that its
  linear maps read, the qubits from which they read them and its operations apart from these maps.
  Every call in it, at every depth, applies its selected program on every record (`IsCall`).
  The circuit is the recursive circuit of the construction itself (`IsConstructedTop`), and the
  bounds are proved for it.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded.Paper.SingleProgram

open Level Level.Controls Level.Pub Prog Round Depth Supply Bank Colour ControlledPrograms

/-! ### The phase states at the root -/

section Layers

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma listOp_flatMap_reverse {α : Type} (f : α → List (Gate ι)) : ∀ L : List α,
    Circ.listOp (L.reverse.flatMap f) = (L.map fun a => Circ.listOp (f a)).prod
  | [] => by simp [Circ.listOp]
  | a :: L => by
    rw [List.reverse_cons, List.flatMap_append, Circ.listOp_append, listOp_flatMap_reverse f L,
      List.map_cons, List.prod_cons]
    simp

/-- Two layers of gate lists, where each list of the first layer commutes with the lists of the
second layer at the other positions. -/
lemma listOp_layers {α : Type} (H Z : α → List (Gate ι))
    (hc : ∀ a b, a ≠ b → Commute (Circ.listOp (H a)) (Circ.listOp (Z b))) :
    ∀ L : List α, L.Nodup → Circ.listOp (L.reverse.flatMap H ++ L.reverse.flatMap Z) =
      (L.map fun a => Circ.listOp (Z a) * Circ.listOp (H a)).prod
  | [], _ => by simp [Circ.listOp]
  | a :: L, hL => by
    obtain ⟨ha, hL⟩ := List.nodup_cons.1 hL
    have ih := listOp_layers H Z hc L hL
    rw [Circ.listOp_append, listOp_flatMap_reverse, listOp_flatMap_reverse] at ih ⊢
    have hcomm : Commute (Circ.listOp (H a)) (L.map fun b => Circ.listOp (Z b)).prod :=
      Commute.list_prod_right _ _ fun X hX => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hX
        exact hc a b fun e => ha (e ▸ hb)
    simp only [List.map_cons, List.prod_cons]
    rw [← ih, mul_assoc, ← mul_assoc _ (Circ.listOp (H a)), ← hcomm.eq]
    simp only [mul_assoc]

lemma frame_czReg {w : ℕ} (M : Matrix (Fin w) (Fin w) (ZMod 2)) (r : Fin (w + w) → ι) :
    Circ.Frame (Circ.czReg M (r ∘ Fin.castAdd w) (r ∘ Fin.natAdd w)) fun v => ∃ i, r i = v := by
  intro g hg v hv
  simp only [Circ.czReg, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨i, _, j, _, rfl⟩ := hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, Function.comp_apply] at hv
  rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩

end Layers

section Root

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- **The Hadamard gates of the root phase states**: they put the `2w` qubits of each of the `3L`
states into the uniform superposition. -/
noncomputable def rootHadamards : List (Gate (IW P h 0 0 0 Scc)) :=
  (lI (l := l) h).reverse.flatMap fun cd => Circ.hReg ((ulay P h 0 0 0 Scc).W.yW cd.1 cd.2)

/-- **The phase operations at the root** for the program `p`: a controlled-`Z` gate for every
nonzero entry of its `3L` coefficient matrices. -/
noncomputable def rootPhases (p : FDesc F (h + 1)) : List (Gate (IW P h 0 0 0 Scc)) :=
  (lI (l := l) h).reverse.flatMap fun cd =>
    Circ.czReg (gslI P hl h 0 0 0 (fun _ _ _ _ => p) cd.1 fun _ => false)
      ((ulay P h 0 0 0 Scc).W.yW cd.1 cd.2 ∘ Fin.castAdd _)
      ((ulay P h 0 0 0 Scc).W.yW cd.1 cd.2 ∘ Fin.natAdd _)

/-- **The root phase states**: the Hadamard gates and the phase operations prepare the product of
the `3 L_0` phase states of the program, in the order of the forward circuit. -/
theorem listOp_root (p : FDesc F (h + 1)) :
    Circ.listOp (rootHadamards P h Scc ++ rootPhases P hl h Scc p) =
      fwdPendI P hl h 0 0 0 Scc fun _ _ _ _ => p := by
  have hy : ∀ c y, gslI P hl h 0 0 0 (fun _ _ _ _ => p) c y =
      gslI P hl h 0 0 0 (fun _ _ _ _ => p) c fun _ => false := fun _ _ => rfl
  unfold rootHadamards rootPhases fwdPendI
  refine (listOp_layers (fun cd => Circ.hReg ((ulay P h 0 0 0 Scc).W.yW cd.1 cd.2))
    (fun cd => Circ.czReg (gslI P hl h 0 0 0 (fun _ _ _ _ => p) cd.1 fun _ => false)
      ((ulay P h 0 0 0 Scc).W.yW cd.1 cd.2 ∘ Fin.castAdd _)
      ((ulay P h 0 0 0 Scc).W.yW cd.1 cd.2 ∘ Fin.natAdd _)) ?_ _ (lI_nodup h)).trans ?_
  · intro cd cd' hne
    refine Parity.listOp_comm_of_disjoint (Parity.frame_hReg _) (frame_czReg _ _) ?_
    rintro v ⟨β, rfl⟩ ⟨β', e⟩
    have := RRev.ySl_yW_injective (ulay P h 0 0 0 Scc).W
      (a₁ := (cd'.1, cd'.2, β')) (a₂ := (cd.1, cd.2, β)) e
    simp only [Prod.mk.injEq] at this
    exact hne (Prod.ext this.1.symm this.2.1.symm)
  · refine congrArg List.prod (List.map_congr_left fun cd _ => ?_)
    have e := listOp_phasePrep (chLab P h 0 0 0 Scc) ((ulay P h 0 0 0 Scc).W.yW cd.1 cd.2)
      (gslI P hl h 0 0 0 (fun _ _ _ _ => p) cd.1 fun _ => false)
    rw [Circ.phasePrep, Circ.listOp_append] at e
    rw [Wires.pendC, e]
    simp only [hy cd.1]

lemma length_rootHadamards :
    (rootHadamards P h Scc).length = 6 * Hn l h * P.wid h := by
  have e : ∀ L : List (Fin (Hn l h) × Fin 3),
      (L.flatMap fun cd => Circ.hReg ((ulay P h 0 0 0 Scc).W.yW cd.1 cd.2)).length =
        L.length * (P.wid h + P.wid h) := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.flatMap_cons, List.length_append, ih, XorLk.length_hReg, List.length_cons]
      ring
  have hL : (lI (l := l) h).length = Hn l h * 3 := by
    rw [(lI_perm h).length_eq, Wires.allSlots, List.length_product, List.length_finRange,
      List.length_finRange]
  unfold rootHadamards
  rw [e, List.length_reverse, hL]
  ring

lemma mem_rootHadamards {g : Gate (IW P h 0 0 0 Scc)} (hg : g ∈ rootHadamards P h Scc) :
    ∃ a, g = .h a := by
  simp only [rootHadamards, List.mem_flatMap, Circ.hReg, Circ.hLayer, List.mem_map] at hg
  obtain ⟨_, _, a, _, rfl⟩ := hg
  exact ⟨a, rfl⟩

lemma mem_rootPhases {p : FDesc F (h + 1)} {g : Gate (IW P h 0 0 0 Scc)}
    (hg : g ∈ rootPhases P hl h Scc p) : ∃ a b, g = .cz a b := by
  simp only [rootPhases, List.mem_flatMap, Circ.czReg, List.mem_map] at hg
  obtain ⟨_, _, i, _, j, _, rfl⟩ := hg
  exact ⟨_, _, rfl⟩

end Root

/-! ### The indicators of the empty label -/

section Indicators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A layer of `X` gates changes no other qubit. -/
lemma listFn_xLayer_of_notMem : ∀ (L : List ι) (z : Bits ι) {v : ι}, v ∉ L →
    Circ.listFn (L.map Gate.x) z v = z v
  | [], _, _, _ => rfl
  | t :: L, z, v, hv => by
    rw [List.map_cons, Circ.listFn_cons, Function.comp_apply,
      listFn_xLayer_of_notMem L _ fun h => hv (List.mem_cons_of_mem _ h)]
    exact Function.update_of_ne (fun e : v = t => hv (List.mem_cons.2 (.inl e))) _ _

/-- A layer of `X` gates on distinct qubits flips each of them. -/
lemma listFn_xLayer_of_mem : ∀ (L : List ι), L.Nodup → ∀ (z : Bits ι) {v : ι}, v ∈ L →
    Circ.listFn (L.map Gate.x) z v = !z v
  | t :: L, hL, z, v, hv => by
    obtain ⟨ht, hL⟩ := List.nodup_cons.1 hL
    rw [List.map_cons, Circ.listFn_cons, Function.comp_apply]
    rcases List.mem_cons.1 hv with rfl | hv
    · rw [listFn_xLayer_of_notMem L _ ht]
      exact Function.update_self ..
    · rw [listFn_xLayer_of_mem L hL _ hv]
      exact congrArg _ (Function.update_of_ne (fun e : v = t => ht (e ▸ hv)) _ _)

variable {l : ℕ} (P : Plan l) (h : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- **The temporary qubits are zero**: every qubit other than the data and persistent work qubits
and the two control qubits is in state `|0⟩`. -/
def TempsZero (z : Bits (IW P h 0 0 0 Scc)) : Prop :=
  ∀ v, (∀ x, v ≠ CallW.per x) → (∀ i, v ≠ CallW.md i) → z v = false

/-- A fixed program has an empty label. Its indicators are three qubits in state `|1⟩`: one for the
rows, one for the columns and one for the rows with the internal label. -/
def rootFlags : List (IW P h 0 0 0 Scc) :=
  [CallW.ro (RoC.iR default), CallW.ro (RoC.iC default), CallW.ro (RoC.iG default)]

/-- **The indicators of the empty label**: three `X` gates, which set them and reset them. -/
def rootIndicators : List (Gate (IW P h 0 0 0 Scc)) := (rootFlags P h Scc).map Gate.x

lemma rootFlags_nodup : (rootFlags P h Scc).Nodup := by
  simp [rootFlags, CallW.ro, RoC.iR, RoC.iC, RoC.iG]

lemma mem_rootIndicators {g : Gate (IW P h 0 0 0 Scc)} (hg : g ∈ rootIndicators P h Scc) :
    ∃ a, g = .x a := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hg
  exact ⟨a, rfl⟩

lemma length_rootIndicators : (rootIndicators P h Scc).length = 3 := rfl

lemma rootIndicators_op : Circ.listOp (rootIndicators P h Scc) =
    mono (Circ.listFn (rootIndicators P h Scc)) fun _ => 1 :=
  Circ.listOp_classical _ fun g hg => by
    obtain ⟨a, rfl⟩ := mem_rootIndicators P h Scc hg
    trivial

/-- From zero temporary qubits the three gates prepare the indicators of the empty label. -/
lemma rootIndicators_support {Kc : Type} (E : Matrix (Bits (IW P h 0 0 0 Scc)) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → TempsZero P h Scc z) :
    ∀ z k, (Circ.listOp (rootIndicators P h Scc) * E) z k ≠ 0 →
      RoC.Good (z ∘ CallW.ro) ∧ (∀ b i, z (CallW.res b i) = false) ∧
        ∀ s, z (CallW.sc s) = false := by
  intro z k hz
  rw [rootIndicators_op, mono_mul_apply] at hz
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  split_ifs at hy with e
  swap
  · exact absurd rfl hy
  have h0 := hE y k (right_ne_zero_of_mul hy)
  have hr : ∀ r, y (CallW.ro r) = false := fun r =>
    h0 _ (fun x e => by simp [CallW.ro, CallW.per] at e) fun x e => by
      simp [CallW.ro, CallW.md] at e
  have h1 : ∀ v ∈ rootFlags P h Scc, z v = !y v := fun v hv => by
    rw [e]
    exact listFn_xLayer_of_mem _ (rootFlags_nodup P h Scc) y hv
  have h2 : ∀ v, v ∉ rootFlags P h Scc → z v = y v := fun v hv => by
    rw [e]
    exact listFn_xLayer_of_notMem _ y hv
  have hd : ∀ a b : Bits (Fin 0), decide (a = b) = true := fun a b =>
    decide_eq_true (Subsingleton.elim a b)
  refine ⟨⟨fun a => ?_, fun a => ?_, fun a b => ?_, fun q => ?_, fun q => ?_, ?_⟩, fun b i => ?_,
    fun s => ?_⟩
  · rw [hd, Subsingleton.elim a default, Function.comp_apply, h1 _ List.mem_cons_self, hr]
    rfl
  · rw [hd, Subsingleton.elim a default, Function.comp_apply,
      h1 _ (List.mem_cons_of_mem _ List.mem_cons_self), hr]
    rfl
  · rw [hd, hd, show (a, b) = default from Subsingleton.elim _ _, Function.comp_apply,
      h1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), hr]
    rfl
  · rw [Function.comp_apply, h2 _ (by
      simp [rootFlags, CallW.ro, RoC.wd, RoC.iR, RoC.iC, RoC.iG]), hr]
  · rw [Function.comp_apply, h2 _ (by
      simp [rootFlags, CallW.ro, RoC.tw, RoC.iR, RoC.iC, RoC.iG]), hr]
  · rw [Function.comp_apply, h2 _ (by
      simp [rootFlags, CallW.ro, RoC.ax, RoC.iR, RoC.iC, RoC.iG]), hr]
  · rw [h2 _ (by simp [rootFlags, CallW.ro, CallW.res])]
    exact h0 _ (fun x e => by simp [CallW.res, CallW.per] at e) fun x e => by
      simp [CallW.res, CallW.md] at e
  · rw [h2 _ (by simp [rootFlags, CallW.ro, CallW.sc])]
    exact h0 _ (fun x e => by simp [CallW.sc, CallW.per] at e) fun x e => by
      simp [CallW.sc, CallW.md] at e

/-- Setting the indicators before a program and resetting them after it leaves its action
unchanged. -/
lemma rootIndicators_conj (U : Op (CXh l (h + 1))) {Kc : Type}
    (E : Matrix (Bits (IW P h 0 0 0 Scc)) Kc ℂ) :
    Circ.listOp (rootIndicators P h Scc) * ((callOp fun _ => U : Op (IW P h 0 0 0 Scc)) *
      (Circ.listOp (rootIndicators P h Scc) * E)) =
        (callOp fun _ => U : Op (IW P h 0 0 0 Scc)) * E := by
  have hoff : OffQ (CallW.per : CXh l (h + 1) → IW P h 0 0 0 Scc)
      (Circ.listFn (rootIndicators P h Scc)) := offQ_listFn _ fun g hg w hw => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    simp only [Gate.wires, List.mem_singleton] at hw
    subst hw
    rintro ⟨x, rfl⟩
    simp [rootFlags, CallW.ro, CallW.per] at ha
  have hmd : ∀ z : Bits (IW P h 0 0 0 Scc),
      Circ.listFn (rootIndicators P h Scc) z ∘ CallW.md = z ∘ CallW.md := fun z =>
    funext fun i => listFn_xLayer_of_notMem _ z (by simp [rootFlags, CallW.ro, CallW.md])
  have hinv : Circ.listFn (rootIndicators P h Scc) ∘ Circ.listFn (rootIndicators P h Scc) = id :=
    funext fun z => funext fun v => by
      rw [Function.comp_apply, rootIndicators]
      by_cases hv : v ∈ rootFlags P h Scc
      · rw [listFn_xLayer_of_mem _ (rootFlags_nodup P h Scc) _ hv,
          listFn_xLayer_of_mem _ (rootFlags_nodup P h Scc) _ hv, Bool.not_not]
        rfl
      · rw [listFn_xLayer_of_notMem _ _ hv, listFn_xLayer_of_notMem _ _ hv]
        rfl
  have hcomm := blk_mul_mono (CallW.per_injective : Function.Injective
    (CallW.per : CXh l (h + 1) → IW P h 0 0 0 Scc)) hoff (readsOff_const 1)
      fun z => modeOp U (z ∘ CallW.md)
  simp only [hmd] at hcomm
  unfold callOp
  rw [rootIndicators_op, ← Matrix.mul_assoc (blk _ _), hcomm, Matrix.mul_assoc, ← Matrix.mul_assoc,
    mono_mul_mono, hinv]
  simp only [mul_one]
  rw [mono_id_one, Matrix.one_mul]

/-- A program changes no temporary qubit. -/
lemma tempsZero_callOp (U : Op (CXh l (h + 1))) {Kc : Type}
    (E : Matrix (Bits (IW P h 0 0 0 Scc)) Kc ℂ) (hE : ∀ z k, E z k ≠ 0 → TempsZero P h Scc z) :
    ∀ z k, ((callOp fun _ => U : Op (IW P h 0 0 0 Scc)) * E) z k ≠ 0 → TempsZero P h Scc z :=
  supp_mul_of_pres (P := TempsZero P h Scc)
    (X := (callOp fun _ => U : Op (IW P h 0 0 0 Scc)))
    (U := fun v => ∃ x, (CallW.per x : IW P h 0 0 0 Scc) = v) (pres_blk CallW.per _)
    (fun z z' hz => propext (forall_congr' fun v => imp_congr_right fun hv => by
      rw [hz v fun ⟨x, hx⟩ => hv x hx.symm])) hE

end Indicators

/-! ### Lemma 7.4 -/

/-- The Toffoli gates of the circuit of Lemma 7.1, in the recursion of `Tn`. -/
lemma tofCount_directInvC_le_Tn {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h Lr Lc Li : ℕ)
    (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc] (hh : h ≤ P.top) (hk : h ≤ kk l)
    (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (hT : ∀ i, (cs i).tofCount ≤ Tn P h Lr Lc (Lch P h Li)) :
    (directInvC P hl h Lr Lc Li Scc hh desc cs hcs (wordI P hl h hk Lr Lc Li Scc desc 0)
      (wordI P hl h hk Lr Lc Li Scc desc 1)).tofCount ≤ Tn P (h + 1) Lr Lc Li := by
  have h0 := tofCount_wordI_le P hl h hk Lr Lc Li Scc desc 0
  have h1 := tofCount_wordI_le P hl h hk Lr Lc Li Scc desc 1
  have h2 := tofCount_directInvC_le P hl h Lr Lc Li Scc hh desc cs hcs
    (wordI P hl h hk Lr Lc Li Scc desc 0) (wordI P hl h hk Lr Lc Li Scc desc 1) hT
  rw [Tn_succ]
  unfold wordT locT
  omega

/-- **Lemma 7.4 (Cost of a single program).** There is one constant `C` such that for every
`d = 2^l` with `l ≥ 4095`, with `k = kk l`, `s_ℓ = 2^{fc l ℓ}`, `L_ℓ = HH l ℓ`, `w_ℓ = ww l ℓ` and
`b = 2^{bexp l}`:

1. the numbers `E_ℓ = EE l ℓ` of calls satisfy `E_0 = 1` and `E_{ℓ+1} = 3 s_ℓ E_ℓ`;
2. Eq. (sumwidth): `Σ_{ℓ ≤ k} 3 E_ℓ L_ℓ w_ℓ ≤ C d`; this is the sum of the ordered list
   `widthsAt l 0` of the widths consumed by one application of the circuit;
3. Eq. (volume2): the number `Σ_e K_e = instructionBits l` of instruction bits read, including the
   routing settings and the repeated lookups that erase the bits, is at most `C d`;
4. Eq. (volume): the number `Σ_τ A_τ` of indicators of the calls at the depths `0, …, k` is at most
   `C d^{98/100} (l + 1)^4`. Here `A_τ = indicators l ℓ` is the number of indicators, padding
   included, that the decoder `prepI` of one call at depth `ℓ` computes (`callIndicators`,
   `prepI_computes`); for `ℓ ≥ 1` the instruction maps of this call read at most `A_τ` qubits
   (`mapInputs`);
5. Eq. (leaf-calls): `E_{k+1} ≤ (3 · 2^9)^{k+1} (d/b)^{9/14}`.

For one application of a fixed program `p`, with the controls of Lemma 7.1, there is a circuit on
at most `C d` qubits. It sets three indicators with `X` gates, prepares the phase states at the root
with Hadamard gates and controlled-`Z` gates, applies a circuit `c`, and resets the indicators. The
circuit `c` is the recursive circuit of the construction itself: `directInvC` with calls to the
circuits `invC` and, at the last depth, `leafC` (`IsConstructedTop`, `IsConstructed`). Its decoders
compute exactly `Σ_τ A_τ = Σ_{ℓ ≤ k} E_ℓ A_ℓ` indicators of the labels, padding included. The
circuit has the following properties, all of them proved for this construction.

6. Let all qubits other than the data and persistent work qubits and the two control qubits start
   in `|0⟩` (`TempsZero`). On every measurement record the whole circuit applies `V_p`, `V_p†` or
   the identity, as the two control qubits select (`modeOp_cases`), to arbitrary data and persistent
   work qubits, with the same factor, and all these other qubits are returned to `|0⟩`.
7. It consists of elementary gates, after a controlled-`Z` gate is written as `H`, CNOT, `H`, and
   it uses at most `C d` Toffoli gates.
8. It consumes phase states of the widths `widthsAt l 0`, in this order, and makes `3 s_0` calls,
   each of which makes `3 s_1` calls and so on down to the leaf calls. Every one of these calls
   applies the program selected for it, its adjoint or the identity on every record (`IsCall`,
   `SmallerCall`), when its temporary qubits are clean and the indicators of its label are present.
   That this holds whenever a call is made is part of the proof of 6 and is not stated separately.
9. Apart from the Clifford gates implementing the phase operations at the root (`rootPhases`) and
   the binary linear maps for reading and erasing instructions, it has at most `C d` elementary
   operations in total. The decomposition of `c` into its parts and calls (`Splits`) gives this
   number together with the list of widths and the calls. In the same decomposition the maps have
   exactly `instructionBits l` output bits altogether. The maps in the changes of basis at the root
   read from a set `I` of at most `A_0` qubits, which also contains the auxiliary qubit for the
   lookups of the calls, and `|I|` and the corresponding numbers for all other calls add up to at
   most `Σ_τ A_τ`.

The linear maps read and write only temporary qubits (`workQubits`), so every gate on a data or
persistent work qubit is counted as an operation. For a list of gates this is
`CostApart.outside_le`. A map is counted by its
output bits and not by its CNOT gates, of which it has at most `3 a b` in total for `a` input bits
and `b` output bits (`ReadsBits`, `CostApart.opCount_le`). Besides the indicators of the labels, the
preparation of the phase states of a call decodes two parts of the label separately; these further
indicators are at most half as many (`supply_decoders_le`), and their gates are counted among the
operations.

The count here is that of the Toffoli instructions; `single_program_cliffordT` gives the bounds for
the `T` count of the paper. -/
theorem single_program : ∃ C : ℕ, ∀ (l : ℕ) (hl : 4095 ≤ l),
    (EE l 0 = 1 ∧ ∀ ℓ, EE l (ℓ + 1) = 3 * 2 ^ fc l ℓ * EE l ℓ) ∧
    -- the widths of the phase states consumed
    ((widthsAt l 0).sum = ∑ ℓ ∈ Finset.range (kk l + 1), 3 * EE l ℓ * HH l ℓ * ww l ℓ ∧
      ∑ ℓ ∈ Finset.range (kk l + 1), 3 * EE l ℓ * HH l ℓ * ww l ℓ ≤ C * 2 ^ l) ∧
    -- the instruction bits
    instructionBits l ≤ C * 2 ^ l ∧
    -- the indicators
    ((∑ ℓ ∈ Finset.range (kk l + 1), EE l ℓ * indicators l ℓ : ℕ) : ℝ) ≤
      C * (((2 : ℝ) ^ l) ^ ((98 : ℝ) / 100) * ((l : ℝ) + 1) ^ 4) ∧
    (∀ ℓ, ℓ ≤ kk l → ∀ (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc],
      (callIndicators (plan l) (kk l - ℓ) 0 0 (lab l ℓ) Scc).card = indicators l ℓ) ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ kk l → mapInputs (plan l) (kk l - ℓ) 0 (lab l ℓ) ≤ indicators l ℓ) ∧
    -- the leaf calls
    (EE l (kk l + 1) : ℝ) ≤
      (3 * 2 ^ 9 : ℝ) ^ (kk l + 1) * ((2 : ℝ) ^ l / 2 ^ bexp l) ^ ((9 : ℝ) / 14) ∧
    -- the circuit
    ∃ (Scc : Type) (_ : Fintype Scc) (_ : DecidableEq Scc) (_ : Rk Scc),
      Fintype.card (IW (plan l) (kk l) 0 0 0 Scc) ≤ C * 2 ^ l ∧
      ∀ p : FDesc (walshFam l) (kk l + 1),
        ∃ (cs : Fin (2 ^ hcL l (kk l)) →
            Circ ((plan l).CW (kk l) 0 0 (Lch (plan l) (kk l) 0) Scc))
          (c : Circ (IW (plan l) (kk l) 0 0 0 Scc)),
          let inds := rootIndicators (plan l) (kk l) Scc
          let hads := rootHadamards (plan l) (kk l) Scc
          let czs := rootPhases (plan l) hl (kk l) Scc p
          let whole := ((Circ.ofList (inds ++ hads ++ czs)).legal.seq c).seq (Circ.ofList inds)
          -- the recursive circuit of the construction, with the number of its indicators
          IsConstructedTop (plan l) hl (kk l) (fun _ _ _ _ => p) cs c
            (∑ ℓ ∈ Finset.range (kk l + 1), EE l ℓ * indicators l ℓ) ∧
          -- the map on every record, from zero temporary qubits to zero temporary qubits
          (∀ {Kc : Type} [Fintype Kc] [DecidableEq Kc]
            (E : Matrix (Bits (IW (plan l) (kk l) 0 0 0 Scc)) Kc ℂ),
            (∀ z κ, E z κ ≠ 0 → TempsZero (plan l) (kk l) Scc z) →
            RecordsAre whole E
              ((callOp fun _ => decU hl (kk l + 1) p : Op (IW (plan l) (kk l) 0 0 0 Scc)) * E)
              (1 : Matrix Kc Kc ℂ) (teleWeights (widthsAt l 0).sum) ∧
            ∀ z κ, ((callOp fun _ => decU hl (kk l + 1) p :
                Op (IW (plan l) (kk l) 0 0 0 Scc)) * E) z κ ≠ 0 →
              TempsZero (plan l) (kk l) Scc z) ∧
          -- elementary gates and Toffoli gates
          whole.Elem ∧ whole.tofCount ≤ C * 2 ^ l ∧
          -- the calls, each with its records and its smaller calls, and the widths
          (∀ i, IsCall (plan l) hl (kk l)
            (childDesc (plan l) hl (kk l) 0 0 0 (fun _ _ _ _ => p) i) (cs i)
            (3 * opsApart (plan l) (kk l) 0 0 (Lch (plan l) (kk l) 0)) (bitsRead (plan l) (kk l) 0)
            (indicatorSum (plan l) 0 (kk l) (Lch (plan l) (kk l) 0))) ∧
          Consumes (Placed cs (childWidthList (plan l) (kk l))) whole (widthsAt l 0)
            (3 * 2 ^ fc l 0) ∧
          -- the operations apart from the root phases and the linear maps
          (∀ g ∈ inds, ∃ a, g = .x a) ∧ (∀ g ∈ hads, ∃ a, g = .h a) ∧
          (∀ g ∈ czs, ∃ a b, g = .cz a b) ∧
          ∃ (I : Finset (IW (plan l) (kk l) 0 0 0 Scc)) (n a : ℕ),
            Splits (I : Set (IW (plan l) (kk l) 0 0 0 Scc)) (workQubits (plan l) (kk l + 1) 0 0 0 _)
              (SmallerCall (plan l) hl (kk l) (fun _ _ _ _ => p) I) c (widthsAt l 0)
              (3 * 2 ^ fc l 0) n (instructionBits l) a ∧
            CostApart (workQubits (plan l) (kk l + 1) 0 0 0 _)
              (workQubits (plan l) (kk l + 1) 0 0 0 _) c n (instructionBits l) ∧
            2 * inds.length + hads.length + n ≤ C * 2 ^ l ∧
            -- the qubits that the linear maps read
            (I : Set (IW (plan l) (kk l) 0 0 0 Scc)) ⊆ workQubits (plan l) (kk l + 1) 0 0 0 _ ∧
            I.card ≤ indicators l 0 ∧
            I.card + a ≤ ∑ ℓ ∈ Finset.range (kk l + 1), EE l ℓ * indicators l ℓ := by
  obtain ⟨C₁, h₁⟩ := SelectionCost.sum_phase_widths_le
  obtain ⟨C₂, h₂⟩ := instructionBits_le
  obtain ⟨C₃, h₃⟩ := SelectionCost.toffoli_root_le
  obtain ⟨C₄, h₄⟩ := SelectionCost.qubits_root_le
  obtain ⟨C₅, h₅⟩ := opsApart_root_le
  refine ⟨2 * C₁ + C₂ + 3 * C₃ + 3 * C₄ + 9 * C₅ + 14, fun l hl => ?_⟩
  set C := 2 * C₁ + C₂ + 3 * C₃ + 3 * C₄ + 9 * C₅ + 14 with hC
  have hd : ∀ {a c : ℕ}, a ≤ c * 2 ^ l → c ≤ C → a ≤ C * 2 ^ l := fun h hc =>
    h.trans (Nat.mul_le_mul_right _ hc)
  have e3 : ∀ c, c * ((1 + 2 ^ 0 + 2 ^ 0) * 2 ^ l) = 3 * c * 2 ^ l := fun c => by ring
  have hT := (h₃ l hl 0 0).trans (e3 _).le
  have hW := (h₄ l hl 0 0).trans (e3 _).le
  have hO := (h₅ l hl 0 0).trans (e3 _).le
  set P := plan l
  have htop : kk l ≤ P.top := (plan_top hl).ge
  have hHn : Hn l (kk l) = HH l 0 := by rw [plan_Hn le_rfl, Nat.sub_self]
  have hw : P.wid (kk l) = ww l 0 := by rw [plan_wid hl le_rfl, Nat.sub_self]
  refine ⟨⟨EE_zero l, fun ℓ => EE_succ l ℓ⟩, ⟨widthsAt_zero_sum hl, hd (h₁ l hl) (by omega)⟩,
    hd (h₂ l hl) (by omega), ?_, fun ℓ hℓ Scc _ _ _ => card_callIndicators_eq hl hℓ 0 Scc,
    fun ℓ => mapInputs_le_indicators hl, ?_, ?_⟩
  · refine (sum_indicators_le hl).trans ?_
    have h8 : (8 : ℝ) ≤ C := by
      have : 8 ≤ C := by omega
      exact_mod_cast this
    rw [mul_comm (((l : ℝ) + 1) ^ 4)]
    exact mul_le_mul_of_nonneg_right h8 (by positivity)
  · have h := EE_last_le_sharp hl
    rwa [pow_sub₀ (2 : ℝ) two_ne_zero (bexp_le_l hl), ← div_eq_mul_inv] at h
  obtain ⟨Scc, i1, i2, hcard, hScc⟩ :=
    exists_calls P hl htop (kk l) (by omega) 0 0 (Lch P (kk l) 0)
  letI : Rk Scc := Rk.ofEquiv (Fintype.equivFin Scc)
  refine ⟨Scc, i1, i2, inferInstance,
    hd ((card_CW_succ_le_Wn P (kk l) 0 0 0 Scc hcard).trans hW) (by omega), fun p => ?_⟩
  choose cs hcs using fun i => hScc (childDesc P hl (kk l) 0 0 0 (fun _ _ _ _ => p) i)
  have hR : ∀ i, P.CallRec hl (childDesc P hl (kk l) 0 0 0 (fun _ _ _ _ => p) i) (cs i)
      (teleWeights (P.A (kk l))) := fun i => (hcs i).2.1
  have hC' := fun i => (hcs i).2.2.2.2.1.legal
  have hcons := (consumes_directInvC P hl (kk l) 0 0 0 Scc htop le_rfl (fun _ _ _ _ => p) cs
    hR).legal (K' := Placed (fun i => (cs i).legal) (childWidthList P (kk l)))
      fun _ _ hd => hd.legal
  have hsplit := (splits_directInvC
    (K := SmallerCall P hl (kk l) (fun _ _ _ _ => p) (basisInputs P (kk l) 0 0 0 Scc))
    P hl (kk l) 0 0 0 Scc htop le_rfl (fun _ _ _ _ => p) cs hR fun i d =>
      ⟨rfl, i, Scc, i1, i2, cs i, _, placeCall_injective P (kk l) 0 0 0 Scc htop i d,
        placeCall_given P (kk l) 0 0 0 Scc htop i d,
        placeCall_work P (kk l) 0 0 0 Scc htop i d, rfl, (hcs i).2.2.2.2.1⟩).legal
      fun _ _ _ _ _ hd => hd.legal
  obtain ⟨hA, hA'⟩ := indicatorSum_le hl
  have hI : (basisInputs P (kk l) 0 0 0 Scc).card ≤ 2 ^ Lch P (kk l) 0 + 2 := by
    simpa using card_basisInputs_le P (kk l) 0 0 0 Scc
  have hcon := isConstructedTop_intro (Lr := 0) htop le_rfl hR fun i => (hcs i).2.2.2.2.2
  rw [indicatorCount_root hl] at hcon
  have htof := tofCount_directInvC_le_Tn P hl (kk l) 0 0 0 Scc htop le_rfl (fun _ _ _ _ => p) cs
    hR fun i => (hcs i).2.2.1
  have hnoT := noT_directInvC P hl (kk l) 0 0 0 Scc htop (fun _ _ _ _ => p) cs hR _ _
    (fun i => (hcs i).1) (noT_wordI P hl (kk l) le_rfl 0 0 0 Scc (fun _ _ _ _ => p) 0)
    (noT_wordI P hl (kk l) le_rfl 0 0 0 Scc (fun _ _ _ _ => p) 1)
  have hrec := fun {Kc : Type} [Fintype Kc] [DecidableEq Kc]
    (E : Matrix (Bits (IW P (kk l) 0 0 0 Scc)) Kc ℂ) hE =>
      records_directInvC P hl (kk l) 0 0 0 Scc htop le_rfl (fun _ _ _ _ => p) cs hR E hE
  have hgs : ∀ g ∈ rootIndicators P (kk l) Scc ++ rootHadamards P (kk l) Scc ++
      rootPhases P hl (kk l) Scc p, g.NoT ∧ g.tof = 0 := fun g hg => by
    rcases List.mem_append.1 hg with hg | hg
    · rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨a, rfl⟩ := mem_rootIndicators P (kk l) Scc hg
        exact ⟨trivial, rfl⟩
      · obtain ⟨a, rfl⟩ := mem_rootHadamards P (kk l) Scc hg
        exact ⟨trivial, rfl⟩
    · obtain ⟨a, b, rfl⟩ := mem_rootPhases P hl (kk l) Scc hg
      exact ⟨trivial, rfl⟩
  have hgs0 : (Circ.ofList (rootIndicators P (kk l) Scc ++ rootHadamards P (kk l) Scc ++
      rootPhases P hl (kk l) Scc p)).tofCount = 0 := by
    rw [Circ.tofCount_ofList]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      exact (hgs g hg).2
  refine ⟨fun i => (cs i).legal, (directInvC P hl (kk l) 0 0 0 Scc htop (fun _ _ _ _ => p) cs hR
      (wordI P hl (kk l) le_rfl 0 0 0 Scc (fun _ _ _ _ => p) 0)
      (wordI P hl (kk l) le_rfl 0 0 0 Scc (fun _ _ _ _ => p) 1)).legal,
    hcon, fun {Kc} _ _ E hE => ⟨?_, tempsZero_callOp P (kk l) Scc _ E hE⟩, ?_, ?_, hC', ?_,
    fun g hg => mem_rootIndicators P (kk l) Scc hg,
    fun g hg => mem_rootHadamards P (kk l) Scc hg, fun g hg => mem_rootPhases P hl (kk l) Scc hg,
    basisInputs P (kk l) 0 0 0 Scc, 3 * opsApart P (kk l + 1) 0 0 0, _, ?_, ?_, ?_,
    basisInputs_work P (kk l) 0 0 0 Scc, hI.trans hA, (Nat.add_le_add_right hI _).trans hA'⟩
  · rw [← rootIndicators_conj P (kk l) Scc _ E]
    refine Parity.RecordsAre.seq_ofList ?_
    rw [← Circ.legal_seq]
    refine RecordsAre.legal_iff.2 (RecordsAre.ofList_seq ?_)
    rw [List.append_assoc, Circ.listOp_append, listOp_root, Matrix.mul_assoc]
    exact hrec _ (rootIndicators_support P (kk l) Scc E hE)
  · refine ((Circ.elem_legal (Circ.noT_ofList fun g hg => (hgs g hg).1)).seq
      (Circ.elem_legal hnoT)).seq (Circ.elem_ofList fun g hg => ?_)
    obtain ⟨a, rfl⟩ := mem_rootIndicators P (kk l) Scc hg
    trivial
  · have h1 := Circ.tofCount_legal_le (Circ.ofList (rootIndicators P (kk l) Scc ++
      rootHadamards P (kk l) Scc ++ rootPhases P hl (kk l) Scc p))
    have h2 := (Circ.tofCount_legal_le _).trans (htof.trans hT)
    have h3 : (Circ.ofList (rootIndicators P (kk l) Scc)).tofCount = 0 := by
      rw [Circ.tofCount_ofList]
      rfl
    rw [hgs0] at h1
    rw [Circ.tofCount_seq, Circ.tofCount_seq, h3]
    refine hd (c := 3 * C₃) ?_ (by omega)
    omega
  · rw [← callCount_eq l 0 (Nat.zero_le _), Circ.legal_ofList]
    exact (Consumes.gates_seq _ hcons).seq_gates _
  · rw [← callCount_eq l 0 (Nat.zero_le _), ← bitsRead_root]
    exact hsplit
  · rw [← bitsRead_root]
    exact hsplit.costApart (basisInputs_work P (kk l) 0 0 0 Scc) subset_rfl
      fun _ _ _ _ _ hd => hd.costApart
  · have h0 : 3 * EE l 0 * HH l 0 * ww l 0 ≤ C₁ * 2 ^ l :=
      (Finset.single_le_sum (f := fun ℓ => 3 * EE l ℓ * HH l ℓ * ww l ℓ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.succ_pos _))).trans (h₁ l hl)
    rw [EE_zero, mul_one] at h0
    rw [length_rootIndicators, length_rootHadamards, hHn, hw]
    refine hd (c := 2 * C₁ + 9 * C₅ + 6) ?_ (by omega)
    calc 2 * 3 + 6 * HH l 0 * ww l 0 + 3 * opsApart P (kk l + 1) 0 0 0
        ≤ 6 * 2 ^ l + 2 * (C₁ * 2 ^ l) + 3 * (3 * C₅ * 2 ^ l) := by
          refine Nat.add_le_add (Nat.add_le_add ?_ (le_trans (le_of_eq ?_)
            (Nat.mul_le_mul_left 2 h0))) (Nat.mul_le_mul_left 3 hO)
          · exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l)
          · ring
      _ = (2 * C₁ + 9 * C₅ + 6) * 2 ^ l := by ring

end Graded.Paper.SingleProgram
