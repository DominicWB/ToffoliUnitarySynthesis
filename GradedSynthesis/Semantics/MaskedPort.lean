import GradedSynthesis.Parity.Frame
import GradedSynthesis.Parity.Code

/-!
# Masked ports and uniform records of feed sequences (Section 6.2, enable and sequence clauses)

* **Coherent enable by the masked port** (Section 6.2). For a selected module
  `D_{F_x}` on `2w` wires with ports `(a', b)` (the block matrix `Parity.blockQ (F x)`), compute
  `a' = e ∧ a` into a clean `w`-wire register with `w` Toffoli gates (`Circ.maskGates`), feed
  `(a', b)` through the ordinary resource with indicator-loaded corrections, and erase `a'` with
  the same Toffoli gates. Every one of the `2^{4w}` records has amplitude `2^{-2w}` and the
  logical map is `|e, a, b⟩ ↦ (-1)^{e aᵀ F_x b} |e, a, b⟩` (`RecordsAre.teleportMasked`, for
  wires with `SelTeleWires`, `e` and `a` off `a'`, `r` and `o`, clean resource wires and good
  indicators, `GoodInd`); the resource is consumed on both enable branches with the same records. The non-Clifford cost is
  `2w` (`tcount_masked`).
* **Composition rule for uniform records.** `RecordsAre.seq` composes records with explicit
  product weights; if every record of each step has the same amplitude, so has every record of
  the sequence (`RecordsAre.seq_uniform` for two steps, `RecordsAre.seqFn_uniform` for `n`), and
  a teleportation has uniform records of amplitude `2^{-m}` (`mem_teleWeights`). Hence, if each
  step of a chain has the record relation of a feed between consecutive states (possibly with
  measurement-free gate lists before or after, `RecordsAre.ofList_seq`,
  `Parity.RecordsAre.seq_ofList`, which keep the weights), every record of the chain has the
  positive amplitude `2^{-Σ m_e}` (`RecordsAre.feedSeq`; a rule over an abstract chain of states).
* **A sequence of selected feeds with all resources prepared in advance** (the sequence clause of
  Section 6.2). For a list of feeds `SelFeed` (modules `Q_e` on registers `p_e`, resources on
  `(r_e, o_e)`, resources pairwise disjoint and off every register), all resources prepared
  before the computation (`selResAll`) and consumed in the order of the list
  (`Circ.feedList`), each feed possibly preceded by a fixed measurement-free gate list, the same on
  every record (for example accumulator updates; the adaptive corrections are the feed's own),
  off the label, the indicators, the load wire and every
  resource wire: every record implements the sequence of gate lists and selected modules
  (`selModAll`) with the same positive amplitude `2^{-Σ_e m_e}`, independent of the label and of
  the input-reference state (`RecordsAre.feedSelSeq`, for `SelTeleWires` wires and an input with
  clean resource wires and good indicators, `GoodInd`). The only coefficient modules are the
  feeds' own, one per event.

The tower does not use the masked port: it passes the enable bit to the child call and, at the
large leaf, to the microleaf interpreter, with unconditional feeds (`Phys/LevelImpl.lean`). Nor
does it use `RecordsAre.feedSelSeq`: its consumers (`Node.LCons.seq`, `Node.LCons.ofFn`,
`Phys/Cons.lean`) consume resources prepared in advance in a prescribed order with nonnegative
weights of unit square sum, and a sequence has exactly the events of its steps.
-/

open Matrix

namespace Graded

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w L : ℕ}

namespace Circ

/-- The Toffoli triples `(en, a i, a' i)` of the mask `a' ⊕= en ∧ a`. -/
def maskTrips (en : ι) (a a' : Fin w → ι) : List (ι × ι × ι) :=
  (List.finRange w).map fun i => (en, a i, a' i)

/-- The masking gates `a'_i ⊕= en ∧ a_i`, one Toffoli gate for each `i`. -/
def maskGates (en : ι) (a a' : Fin w → ι) : List (Gate ι) :=
  (maskTrips en a a').map tofOf

lemma maskGates_classical (en : ι) (a a' : Fin w → ι) :
    ∀ g ∈ maskGates en a a', Classical g := xorLayer_classical _

omit [Fintype ι] [DecidableEq ι] in
lemma cost_maskGates (en : ι) (a a' : Fin w → ι) :
    ((maskGates en a a').map Gate.cost).sum = w := by
  simp [maskGates, maskTrips, List.map_map, Function.comp_def, tofOf, Gate.cost]

lemma listFn_maskGates {en : ι} {a a' : Fin w → ι} (ha' : Function.Injective a')
    (hen : ∀ i, en ≠ a' i) (haa : ∀ i j, a i ≠ a' j) (z : Bits ι) :
    listFn (maskGates en a a') z = regSet a' (fun i => xor (z (a' i)) (z en && z (a i))) z := by
  have hctrl : ∀ g ∈ maskTrips en a a', ∀ g' ∈ maskTrips en a a', g.1 ≠ g'.2.2 ∧ g.2.1 ≠ g'.2.2 := by
    intro g hg g' hg'
    simp only [maskTrips, List.mem_map, List.mem_finRange, true_and] at hg hg'
    obtain ⟨i, rfl⟩ := hg
    obtain ⟨j, rfl⟩ := hg'
    exact ⟨hen j, haa i j⟩
  funext v
  rw [maskGates, listFn_xorLayer _ hctrl]
  by_cases hv : ∃ i, a' i = v
  · obtain ⟨i, rfl⟩ := hv
    have hmem : (en, a i, a' i) ∈ maskTrips en a a' :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hnd : (maskTrips en a a').Nodup := by
      apply (List.nodup_finRange w).map
      intro i j h
      simp only [Prod.mk.injEq] at h
      exact ha' h.2.2
    have := xorVal_of_unique _ z (en, a i, a' i) hmem (by
      intro g' hg' h
      simp only [maskTrips, List.mem_map, List.mem_finRange, true_and] at hg'
      obtain ⟨j, rfl⟩ := hg'
      simp only at h
      rw [ha' h]) hnd
    simp only at this
    rw [this, regSet_apply_image ha']
  · rw [xorVal_of_not_target _ z v (by
      intro g hg h
      simp only [maskTrips, List.mem_map, List.mem_finRange, true_and] at hg
      obtain ⟨j, rfl⟩ := hg
      exact hv ⟨j, h⟩), Bool.xor_false, regSet_apply_of_not_mem _ _ _ hv]

end Circ

/-- A diagonal operator that the classical gate list `gs` does not change commutes with it. -/
lemma mono_id_comm_classical {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g)
    {θ : Bits ι → ℂ} (hθ : ∀ z, θ (Circ.listFn gs z) = θ z) :
    mono id θ * Circ.listOp gs = Circ.listOp gs * mono id θ := by
  rw [Circ.listOp_classical gs h, mono_mul_mono, mono_mul_mono]
  congr 1
  funext z
  simp [hθ z]

/-- Support of a classical gate list applied to `Y`. -/
lemma supp_classical_mul {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g) {K : Type*}
    {Y : Matrix (Bits ι) K ℂ} {y : Bits ι} {k : K} (hy : (Circ.listOp gs * Y) y k ≠ 0) :
    ∃ z, y = Circ.listFn gs z ∧ Y z k ≠ 0 := by
  rw [Circ.listOp_classical gs h, mono_mul_apply] at hy
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  split_ifs at hz with hyz
  · exact ⟨z, hyz, by simpa using hz⟩
  · exact absurd rfl hz

/-- **Section 6.2, coherent enable by the masked port**. The selected
module `D_{F_x}` has ports `a' = p ∘ castAdd` and `b = p ∘ natAdd` (`Parity.blockQ`). Computing
`a' = en ∧ a` into the clean register `a'`, teleporting `p` through the ordinary resource with
indicator-loaded corrections and erasing `a'` with the same Toffoli gates applies
`|en, a, b⟩ ↦ (-1)^{en · aᵀ F_x b} |en, a, b⟩`; all `2^{4w}` records have amplitude `2^{-2w}`,
on both enable branches. This needs `SelTeleWires p r o lab e t`, `en` and `a` off `a'`, `r`
and `o`, and an input `E` with clean resource wires (`zeroProj r o`), good indicators
(`GoodInd`) and a clean `a'`. -/
theorem RecordsAre.teleportMasked {p r o : Fin (w + w) → ι} {lab : Fin L → ι}
    {e : Bits (Fin L) → ι} {t en : ι} {a : Fin w → ι} (W : SelTeleWires p r o lab e t)
    (hen : ∀ i, en ≠ p (Fin.castAdd w i)) (haa : ∀ i j, a i ≠ p (Fin.castAdd w j))
    (henr : ∀ k, en ≠ r k) (heno : ∀ k, en ≠ o k) (har : ∀ i k, a i ≠ r k)
    (hao : ∀ i k, a i ≠ o k)
    (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) {K : Type*} [Fintype K] [DecidableEq K]
    {E : Matrix (Bits ι) K ℂ} (hE : zeroProj r o * E = E)
    (hgood : ∀ z k, E z k ≠ 0 → GoodInd lab e t z)
    (hclean : ∀ z k, E z k ≠ 0 → z ∘ (p ∘ Fin.castAdd w) = bzero) :
    RecordsAre
      ((Circ.ofList (Circ.maskGates en a (p ∘ Fin.castAdd w))).seq
        ((Circ.teleport p r o (Circ.selCorr e t o fun x => Parity.blockQ (F x))).seq
          (Circ.ofList (Circ.maskGates en a (p ∘ Fin.castAdd w)).reverse)))
      (selQ lab o (fun x => Parity.blockQ (F x)) *
        Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) * E)
      (mono id (fun z => sgn (bv (z en) *
        Circ.zbil (F (z ∘ lab)) (z ∘ a) (z ∘ (p ∘ Fin.natAdd w)))) * E) 1
      (teleWeights (w + w)) := by
  set a' : Fin w → ι := p ∘ Fin.castAdd w with ha'def
  set M := Circ.maskGates en a a' with hMdef
  set Q : Bits (Fin L) → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2) :=
    fun x => Parity.blockQ (F x) with hQ
  have hcl : ∀ g ∈ M, Circ.Classical g := Circ.maskGates_classical en a a'
  have ha' : Function.Injective a' := W.ha.comp (Fin.castAdd_injective w w)
  have hfn := Circ.listFn_maskGates ha' hen haa
  -- the mask writes only `a'`
  have hlab : ∀ z, Circ.listFn M z ∘ lab = z ∘ lab := fun z => by
    rw [hfn]; exact regSet_comp_lab_of_disjoint (fun i k => W.hla i (Fin.castAdd w k)) _ z
  have hreg : ∀ (z : Bits ι) {n : ℕ} (s : Fin n → ι), (∀ i k, p i ≠ s k) →
      Circ.listFn M z ∘ s = z ∘ s := fun z _ s hs => by
    rw [hfn]; exact regSet_comp_of_disjoint (fun i k => hs (Fin.castAdd w i) k) _ z
  -- commutations
  have hcS : selQ lab o Q * Circ.listOp M = Circ.listOp M * selQ lab o Q :=
    mono_id_comm_classical hcl fun z => by rw [hlab, hreg z o W.hao]
  have hcZ : zeroProj r o * Circ.listOp M = Circ.listOp M * zeroProj r o :=
    mono_id_comm_classical hcl fun z => by rw [hreg z o W.hao, hreg z r W.har]
  have hcP : Circ.listOp M * Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) =
      Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) * Circ.listOp M := by
    apply Parity.listOp_comm_of_disjoint (U := fun v => v = en ∨ (∃ i, a i = v) ∨ ∃ i, a' i = v)
      (V := fun v => (∃ i, r i = v) ∨ ∃ i, o i = v)
    · intro g hg v hv
      simp only [hMdef, Circ.maskGates, Circ.maskTrips, List.map_map, List.mem_map,
        List.mem_finRange, true_and] at hg
      obtain ⟨i, rfl⟩ := hg
      simp only [Function.comp_apply, Circ.tofOf, Gate.wires, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, rfl⟩)
    · exact (Parity.frame_hReg r).mono (fun v hv => Or.inl hv) |>.append
        (Parity.frame_cxReg r o)
    · rintro v (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨k, hk⟩ | ⟨k, hk⟩)
      · exact henr k hk.symm
      · exact heno k hk.symm
      · exact har i k hk.symm
      · exact hao i k hk.symm
      · exact W.har _ k hk.symm
      · exact W.hao _ k hk.symm
  -- the input after the mask
  have hE1 : zeroProj r o * (Circ.listOp M * E) = Circ.listOp M * E := by
    rw [← Matrix.mul_assoc, hcZ, Matrix.mul_assoc, hE]
  have hgood1 : ∀ y k, (Circ.listOp M * E) y k ≠ 0 → GoodInd lab e t y := by
    intro y k hy
    obtain ⟨z, rfl, hz⟩ := supp_classical_mul hcl hy
    obtain ⟨h1, h2⟩ := hgood z k hz
    have hv : ∀ v, (∀ i, a' i ≠ v) → Circ.listFn M z v = z v := fun v hv => by
      rw [hfn]; exact regSet_apply_of_not_mem _ _ _ (fun ⟨i, hi⟩ => hv i hi)
    refine ⟨fun x => ?_, ?_⟩
    · rw [hlab, hv _ (fun i h => W.hea x _ h.symm), h1]
    · rw [hv _ (fun i h => W.hta _ h.symm), h2]
  have h1 := RecordsAre.teleportSelected W Q hE1 hgood1
  have h2 := Parity.RecordsAre.seq_ofList (gs := M.reverse) h1
  apply RecordsAre.ofList_seq
  refine (h2.congr_in ?_).congr_out ?_
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (Circ.listOp M), ← hcP, Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcS, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
  · rw [Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    unfold selQ
    rw [Parity.listOp_conj_mono_id hcl]
    apply Circ.mono_id_mul_congr
    intro z k hz
    rw [hlab, hQ]
    simp only
    rw [Parity.zquad_blockQ]
    have hA : (Circ.listFn M z ∘ p) ∘ Fin.castAdd w = fun i => z en && z (a i) := by
      rw [Function.comp_assoc, ← ha'def, hMdef, hfn, regSet_comp ha']
      funext i
      have := congrFun (hclean z k hz) i
      simp only [Function.comp_apply, bzero] at this
      simp [this]
    have hB : (Circ.listFn M z ∘ p) ∘ Fin.natAdd w = z ∘ p ∘ Fin.natAdd w := by
      rw [Function.comp_assoc, hMdef, hfn]
      refine regSet_comp_of_disjoint (fun i j h => ?_) _ z
      have h' := congrArg Fin.val (W.ha h)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
      omega
    rw [hA, hB]
    cases z en
    · simp [Circ.zbil, bv]
    · simp only [Bool.true_and, bv, if_true, one_mul]
      rfl

/-- The masked port costs `2w` non-Clifford gates: `w` Toffoli gates on each side; the
indicator-loaded corrections are Clifford. -/
lemma tcount_masked (p r o : Fin (w + w) → ι) (e : Bits (Fin L) → ι) (t en : ι)
    (a : Fin w → ι) (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    ((Circ.ofList (Circ.maskGates en a (p ∘ Fin.castAdd w))).seq
      ((Circ.teleport p r o (Circ.selCorr e t o fun x => Parity.blockQ (F x))).seq
        (Circ.ofList (Circ.maskGates en a (p ∘ Fin.castAdd w)).reverse))).tcount = 2 * w := by
  rw [Circ.tcount_seq, Circ.tcount_seq, Circ.tcount_ofList, Circ.tcount_ofList,
    Parity.tcount_teleport _ _ _ _ (Circ.cost_selCorr e t o _), List.map_reverse,
    List.sum_reverse, Circ.cost_maskGates]
  ring

/-! ### Uniform records of sequences -/

/-- Every record of a teleportation of `m` wires has amplitude `2^{-m}`. -/
lemma mem_teleWeights {m : ℕ} {g : ℝ} (hg : g ∈ teleWeights m) : g = (1 / 2 : ℝ) ^ m := by
  unfold teleWeights at hg
  simp only [List.mem_flatMap, List.mem_singleton] at hg
  obtain ⟨_, _, _, _, rfl⟩ := hg
  rfl

/-- **Sequencing with uniform records.** If every record of `c` has amplitude `α` and every
record of `d` has amplitude `β`, every record of `c.seq d` has amplitude `β α`. -/
lemma RecordsAre.seq_uniform {K K' K'' : Type*} [Fintype K'] [Fintype K''] {c d : Circ ι}
    {E : Matrix (Bits ι) K ℂ} {E₂ : Matrix (Bits ι) K' ℂ} {E₃ : Matrix (Bits ι) K'' ℂ}
    {V : Matrix K' K ℂ} {W : Matrix K'' K' ℂ} {γ δ : List ℝ} {α β : ℝ}
    (hc : RecordsAre c E E₂ V γ) (hγ : ∀ g ∈ γ, g = α)
    (hd : RecordsAre d E₂ E₃ W δ) (hδ : ∀ g ∈ δ, g = β) :
    ∃ ε : List ℝ, RecordsAre (c.seq d) E E₃ (W * V) ε ∧ ∀ g ∈ ε, g = β * α := by
  refine ⟨_, hc.seq hd, fun g hg => ?_⟩
  simp only [List.mem_flatMap, List.mem_map] at hg
  obtain ⟨g₁, h₁, g₂, h₂, rfl⟩ := hg
  rw [hγ g₁ h₁, hδ g₂ h₂]

/-- The steps `cs 0, cs 1, …, cs (n-1)` in this order. -/
def Circ.seqFn : (n : ℕ) → (Fin n → Circ ι) → Circ ι
  | 0, _ => .stop
  | n + 1, cs => (cs 0).seq (Circ.seqFn n fun i => cs i.succ)

/-- **A sequence of steps with uniform records.** If step `i` maps `Es i` to `Es (i+1)` and every
one of its records has amplitude `α i`, every record of the sequence has amplitude `∏ α i`. -/
theorem RecordsAre.seqFn_uniform {K : Type*} [Fintype K] [DecidableEq K] :
    ∀ (n : ℕ) (cs : Fin n → Circ ι) (Es : Fin (n + 1) → Matrix (Bits ι) K ℂ)
      (γ : Fin n → List ℝ) (α : Fin n → ℝ),
      (∀ i, RecordsAre (cs i) (Es i.castSucc) (Es i.succ) 1 (γ i)) →
      (∀ i, ∀ g ∈ γ i, g = α i) →
      ∃ ε : List ℝ, RecordsAre (Circ.seqFn n cs) (Es 0) (Es (Fin.last n)) 1 ε ∧
        ∀ g ∈ ε, g = ∏ i, α i
  | 0, cs, Es, γ, α, _, _ =>
    ⟨[1], RecordsAre.stop_iff.2 (by simp), by simp⟩
  | n + 1, cs, Es, γ, α, hs, hα => by
    obtain ⟨ε, hε, hεg⟩ := RecordsAre.seqFn_uniform n (fun i => cs i.succ) (fun j => Es j.succ)
      (fun i => γ i.succ) (fun i => α i.succ)
      (fun i => by simpa only [Fin.succ_castSucc] using hs i.succ) (fun i => hα i.succ)
    obtain ⟨ε', hε', hε'g⟩ := RecordsAre.seq_uniform (hs 0) (hα 0) hε hεg
    refine ⟨ε', ?_, ?_⟩
    · simpa [Circ.seqFn, Fin.succ_last] using hε'
    · intro g hg
      rw [hε'g g hg, Fin.prod_univ_succ, mul_comm]

/-- **Section 6.2, positive records of a feed sequence.** If step `i` is a feed of `m i` wires (its
`2^{2 m_i}` records all of amplitude `2^{-m_i}`, `teleWeights`), possibly preceded or followed by
measurement-free gate lists, every record of the whole sequence has the positive amplitude
`2^{-Σ_i m_i}`, independent of the label and of the input. -/
theorem RecordsAre.feedSeq {K : Type*} [Fintype K] [DecidableEq K] (n : ℕ) (cs : Fin n → Circ ι)
    (Es : Fin (n + 1) → Matrix (Bits ι) K ℂ) (m : Fin n → ℕ)
    (hs : ∀ i, RecordsAre (cs i) (Es i.castSucc) (Es i.succ) 1 (teleWeights (m i))) :
    ∃ ε : List ℝ, RecordsAre (Circ.seqFn n cs) (Es 0) (Es (Fin.last n)) 1 ε ∧
      ∀ g ∈ ε, g = (1 / 2 : ℝ) ^ (∑ i, m i) ∧ 0 < g := by
  obtain ⟨ε, hε, hg⟩ := RecordsAre.seqFn_uniform n cs Es _ (fun i => (1 / 2 : ℝ) ^ m i) hs
    (fun i g h => mem_teleWeights h)
  refine ⟨ε, hε, fun g h => ?_⟩
  rw [hg g h, Finset.prod_pow_eq_pow_sum]
  exact ⟨rfl, by positivity⟩

/-! ### A sequence of selected feeds with all resources prepared in advance -/

/-- One feed of Section 6.2: a fixed measurement-free gate list `pre`, the same on every record
(for example accumulator updates; empty for a bare feed; the adaptive corrections are the feed's
own, `Circ.selCorr`), then the selected module `Σ_x |x⟩⟨x| ⊗ D_{Q_x}` on the
register `p` of `m` wires, fed through its resource on the registers `(r, o)`. -/
structure SelFeed (ι : Type*) (L : ℕ) where
  /-- The gates before the feed. -/
  pre : List (Gate ι)
  /-- The number of teleported wires. -/
  m : ℕ
  /-- The register the module acts on. -/
  p : Fin m → ι
  /-- The reference half of the resource. -/
  r : Fin m → ι
  /-- The output half of the resource. -/
  o : Fin m → ι
  /-- The module for each label. -/
  Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)

namespace SelFeed

variable {L : ℕ}

/-- The resource wires `r, o` of a feed. -/
def ResW (f : SelFeed ι L) (v : ι) : Prop := (∃ k, f.r k = v) ∨ ∃ k, f.o k = v

/-- Two feeds have disjoint resources, and neither register is a resource wire of the other. -/
def Disj (f g : SelFeed ι L) : Prop :=
  (∀ v, f.ResW v → ¬g.ResW v) ∧ (∀ k, ¬g.ResW (f.p k)) ∧ ∀ k, ¬f.ResW (g.p k)

/-- The prepared resource of a feed: Bell pairs on `(r, o)`, then the selected module on `o`. -/
noncomputable def res (lab : Fin L → ι) (f : SelFeed ι L) : Op ι :=
  selQ lab f.o f.Q * Circ.listOp (Circ.hReg f.r ++ Circ.cxReg f.r f.o)

/-- The feed: the gates `pre`, then teleport `p` through the resource with indicator-loaded
corrections. -/
noncomputable def circ (e : Bits (Fin L) → ι) (t : ι) (f : SelFeed ι L) : Circ ι :=
  (Circ.ofList f.pre).seq (Circ.teleport f.p f.r f.o (Circ.selCorr e t f.o f.Q))

/-- The wires of the gates `pre`. -/
def PreW (f : SelFeed ι L) (v : ι) : Prop := ∃ g ∈ f.pre, v ∈ g.wires

omit [Fintype ι] [DecidableEq ι] in
lemma frame_pre (f : SelFeed ι L) : Circ.Frame f.pre f.PreW := fun g hg _ hv => ⟨g, hg, hv⟩

end SelFeed

/-- All resources of a list of feeds, prepared in advance. -/
noncomputable def selResAll (lab : Fin L → ι) : List (SelFeed ι L) → Op ι
  | [] => 1
  | f :: fs => f.res lab * selResAll lab fs

/-- The sequence of gate lists and selected modules, the first feed's applied first. -/
noncomputable def selModAll (lab : Fin L → ι) : List (SelFeed ι L) → Op ι
  | [] => 1
  | f :: fs => selModAll lab fs * selQ lab f.p f.Q * Circ.listOp f.pre

/-- The feeds in the order of the list. -/
noncomputable def Circ.feedList (e : Bits (Fin L) → ι) (t : ι) : List (SelFeed ι L) → Circ ι
  | [] => .stop
  | f :: fs => (f.circ e t).seq (Circ.feedList e t fs)

/-- Diagonal operators commute. -/
lemma mono_id_comm_mono_id (θ φ : Bits ι → ℂ) :
    (mono id θ : Op ι) * mono id φ = mono id φ * mono id θ := by
  rw [mono_mul_mono, mono_mul_mono]
  congr 1
  funext z
  simp [mul_comm]

namespace SelFeed

variable {L : ℕ}

lemma frame_prep (f : SelFeed ι L) :
    Circ.Frame (Circ.hReg f.r ++ Circ.cxReg f.r f.o) f.ResW :=
  ((Parity.frame_hReg f.r).mono fun _ hv => Or.inl hv).append (Parity.frame_cxReg f.r f.o)

omit [Fintype ι] [DecidableEq ι] in
lemma not_resW {f : SelFeed ι L} {v : ι} (hr : ∀ k, v ≠ f.r k) (ho : ∀ k, v ≠ f.o k) :
    ¬f.ResW v := by
  rintro (⟨k, hk⟩ | ⟨k, hk⟩)
  exacts [hr k hk.symm, ho k hk.symm]

omit [Fintype ι] [DecidableEq ι] in
lemma indep_zeroProj {f g : SelFeed ι L} (h : f.Disj g) :
    Parity.Indep g.ResW fun z : Bits ι =>
      if z ∘ f.r = bzero ∧ z ∘ f.o = bzero then (1 : ℂ) else 0 := by
  intro z z' hz
  have h1 : z ∘ f.r = z' ∘ f.r := funext fun k => hz _ (h.1 _ (Or.inl ⟨k, rfl⟩))
  have h2 : z ∘ f.o = z' ∘ f.o := funext fun k => hz _ (h.1 _ (Or.inr ⟨k, rfl⟩))
  simp only [h1, h2]

omit [Fintype ι] [DecidableEq ι] in
lemma indep_selQ {f g : SelFeed ι L} {lab : Fin L → ι} (hlr : ∀ i k, lab i ≠ g.r k)
    (hlo : ∀ i k, lab i ≠ g.o k) (h : f.Disj g) :
    Parity.Indep g.ResW fun z : Bits ι => sgn (zquad (f.Q (z ∘ lab)) (z ∘ f.p)) := by
  intro z z' hz
  have h1 : z ∘ lab = z' ∘ lab :=
    funext fun i => hz _ (not_resW (hlr i) (hlo i))
  have h2 : z ∘ f.p = z' ∘ f.p := funext fun k => hz _ (h.2.1 k)
  simp only [h1, h2]

omit [Fintype ι] [DecidableEq ι] in
lemma indep_good {g : SelFeed ι L} {lab : Fin L → ι} {e : Bits (Fin L) → ι} {t : ι}
    (W : SelTeleWires g.p g.r g.o lab e t) : Parity.Indep g.ResW (GoodInd lab e t) := by
  intro z z' hz
  have h1 : z ∘ lab = z' ∘ lab := funext fun i => hz _ (not_resW (W.hlr i) (W.hlo i))
  have h2 : ∀ x, z (e x) = z' (e x) := fun x => hz _ (not_resW (W.her x) (W.heo x))
  have h3 : z t = z' t := hz _ (not_resW W.htr W.hto)
  simp only [GoodInd, h1, h2, h3]

end SelFeed

/-- A diagonal operator not reading the resource wires commutes with the prepared resources. -/
lemma mono_id_comm_selResAll (lab : Fin L → ι) {θ : Bits ι → ℂ} :
    ∀ fs : List (SelFeed ι L), (∀ f ∈ fs, Parity.Indep f.ResW θ) →
      mono id θ * selResAll lab fs = selResAll lab fs * mono id θ
  | [], _ => by simp [selResAll]
  | f :: fs, h => by
    have ih := mono_id_comm_selResAll lab fs fun g hg => h g (List.mem_cons_of_mem _ hg)
    have hP := Parity.mono_id_comm_listOp f.frame_prep (h f List.mem_cons_self)
    simp only [selResAll, SelFeed.res, selQ, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (mono id θ), mono_id_comm_mono_id, Matrix.mul_assoc,
      ← Matrix.mul_assoc (mono id θ), hP, Matrix.mul_assoc, ih]

/-- A gate list off the label and the resource wires commutes with the prepared resources. -/
lemma listOp_comm_selResAll (lab : Fin L → ι) {gs : List (Gate ι)} {U : ι → Prop}
    (hg : Circ.Frame gs U) (hl : ∀ i, ¬U (lab i)) :
    ∀ fs : List (SelFeed ι L), (∀ f ∈ fs, ∀ v, U v → ¬f.ResW v) →
      Circ.listOp gs * selResAll lab fs = selResAll lab fs * Circ.listOp gs
  | [], _ => by simp [selResAll]
  | f :: fs, h => by
    have ih := listOp_comm_selResAll lab hg hl fs fun g hg => h g (List.mem_cons_of_mem _ hg)
    have hf := h f List.mem_cons_self
    have hQ : selQ lab f.o f.Q * Circ.listOp gs = Circ.listOp gs * selQ lab f.o f.Q := by
      apply Parity.mono_id_comm_listOp hg
      intro z z' hz
      have h1 : z ∘ lab = z' ∘ lab := funext fun i => hz _ (hl i)
      have h2 : z ∘ f.o = z' ∘ f.o := funext fun k => hz _ fun hu => hf _ hu (Or.inr ⟨k, rfl⟩)
      simp only [h1, h2]
    have hP := Parity.listOp_comm_of_disjoint hg f.frame_prep hf
    simp only [selResAll, SelFeed.res, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Circ.listOp gs), ← hQ, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Circ.listOp gs), hP, Matrix.mul_assoc, ih]

/-- The prepared resources preserve every support property not reading the resource wires. -/
lemma supp_selResAll (lab : Fin L → ι) {P : Bits ι → Prop} {K : Type*} :
    ∀ fs : List (SelFeed ι L), (∀ f ∈ fs, Parity.Indep f.ResW P) →
      ∀ {Y : Matrix (Bits ι) K ℂ}, (∀ z k, Y z k ≠ 0 → P z) →
        ∀ z k, (selResAll lab fs * Y) z k ≠ 0 → P z
  | [], _, Y, hY => by simpa [selResAll] using hY
  | f :: fs, h, Y, hY => by
    have ih := supp_selResAll lab fs (fun g hg => h g (List.mem_cons_of_mem _ hg)) hY
    simp only [selResAll, SelFeed.res, selQ, Matrix.mul_assoc]
    exact Parity.supp_mono_id_mul (Parity.supp_listOp_mul f.frame_prep (h f List.mem_cons_self) ih)

/-- **Section 6.2, a sequence of feeds with resources prepared in advance.** Prepare the resources
of all feeds before the computation (`selResAll`) and consume them in the order of the list
(`Circ.feedList`), each feed possibly preceded by a fixed measurement-free gate list, the same on every
record (for example accumulator updates; the adaptive corrections are the feed's own), off the
label, the indicators, the load wire and every resource
wire. Every record of the whole sequence implements the sequence of gate lists and selected
modules (`selModAll`) with the same positive amplitude `2^{-Σ_e m_e}`, independent of the label
and of the input-reference state `E`; the later resources sit in the input of each feed as
references. This needs the wire conditions `SelTeleWires` for each feed, feeds pairwise
`SelFeed.Disj` (resources disjoint and off the other feeds' ports), and an input `E` with clean
resource wires (`zeroProj`) and good indicators (`GoodInd`). -/
theorem RecordsAre.feedSelSeq {lab : Fin L → ι} {e : Bits (Fin L) → ι} {t : ι}
    (fs : List (SelFeed ι L)) (hW : ∀ f ∈ fs, SelTeleWires f.p f.r f.o lab e t)
    (hD : fs.Pairwise SelFeed.Disj)
    (hG : ∀ f ∈ fs, ∀ v, f.PreW v →
      (∀ i, lab i ≠ v) ∧ (∀ x, e x ≠ v) ∧ t ≠ v ∧ ∀ f' ∈ fs, ¬f'.ResW v)
    {K : Type*} [Fintype K] [DecidableEq K]
    {E : Matrix (Bits ι) K ℂ} (hE : ∀ f ∈ fs, zeroProj f.r f.o * E = E)
    (hgood : ∀ z k, E z k ≠ 0 → GoodInd lab e t z) :
    ∃ ε : List ℝ, RecordsAre (Circ.feedList e t fs) (selResAll lab fs * E)
        (selModAll lab fs * E) 1 ε ∧
      ∀ g ∈ ε, g = (1 / 2 : ℝ) ^ (fs.map SelFeed.m).sum ∧ 0 < g := by
  induction fs generalizing E with
  | nil => exact ⟨[1], RecordsAre.stop_iff.2 (by simp [selResAll, selModAll]), by simp⟩
  | cons f fs ih =>
    have hWf := hW f List.mem_cons_self
    have hWs : ∀ g ∈ fs, SelTeleWires g.p g.r g.o lab e t :=
      fun g hg => hW g (List.mem_cons_of_mem _ hg)
    obtain ⟨hDf, hDs⟩ := List.pairwise_cons.1 hD
    have hGf := hG f List.mem_cons_self
    have hGs : ∀ g ∈ fs, ∀ v, g.PreW v →
        (∀ i, lab i ≠ v) ∧ (∀ x, e x ≠ v) ∧ t ≠ v ∧ ∀ f' ∈ fs, ¬f'.ResW v := by
      intro g hg v hv
      obtain ⟨h1, h2, h3, h4⟩ := hG g (List.mem_cons_of_mem _ hg) v hv
      exact ⟨h1, h2, h3, fun f' hf' => h4 f' (List.mem_cons_of_mem _ hf')⟩
    -- the gates before the feed
    set G := Circ.listOp f.pre with hGdef
    have hcG : G * selResAll lab (f :: fs) = selResAll lab (f :: fs) * G :=
      listOp_comm_selResAll lab f.frame_pre (fun i hu => (hGf _ hu).1 i rfl) (f :: fs)
        fun f' hf' v hv => (hGf v hv).2.2.2 f' hf'
    have hE0 : ∀ g ∈ f :: fs, zeroProj g.r g.o * (G * E) = G * E := by
      intro g hg
      have hc : zeroProj g.r g.o * G = G * zeroProj g.r g.o := by
        apply Parity.mono_id_comm_listOp f.frame_pre
        intro z z' hz
        have h1 : z ∘ g.r = z' ∘ g.r :=
          funext fun k => hz _ fun hu => (hGf _ hu).2.2.2 g hg (Or.inl ⟨k, rfl⟩)
        have h2 : z ∘ g.o = z' ∘ g.o :=
          funext fun k => hz _ fun hu => (hGf _ hu).2.2.2 g hg (Or.inr ⟨k, rfl⟩)
        simp only [h1, h2]
      rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, hE g hg]
    have hgood0 : ∀ z k, (G * E) z k ≠ 0 → GoodInd lab e t z := by
      refine Parity.supp_listOp_mul f.frame_pre ?_ hgood
      intro z z' hz
      have h1 : z ∘ lab = z' ∘ lab := funext fun i => hz _ fun hu => (hGf _ hu).1 i rfl
      have h2 : ∀ x, z (e x) = z' (e x) := fun x => hz _ fun hu => (hGf _ hu).2.1 x rfl
      have h3 : z t = z' t := hz _ fun hu => (hGf _ hu).2.2.1 rfl
      simp only [GoodInd, h1, h2, h3]
    -- the feed
    have hcZ : zeroProj f.r f.o * selResAll lab fs = selResAll lab fs * zeroProj f.r f.o :=
      mono_id_comm_selResAll lab fs fun g hg => SelFeed.indep_zeroProj (hDf g hg)
    have hE1 : zeroProj f.r f.o * (selResAll lab fs * (G * E)) = selResAll lab fs * (G * E) := by
      rw [← Matrix.mul_assoc, hcZ, Matrix.mul_assoc, hE0 f List.mem_cons_self]
    have hg1 : ∀ z k, (selResAll lab fs * (G * E)) z k ≠ 0 → GoodInd lab e t z :=
      supp_selResAll lab fs (fun g hg => SelFeed.indep_good (hWs g hg)) hgood0
    have h1 := RecordsAre.teleportSelected hWf f.Q hE1 hg1
    have hcQ : selQ lab f.p f.Q * selResAll lab fs = selResAll lab fs * selQ lab f.p f.Q :=
      mono_id_comm_selResAll lab fs fun g hg =>
        SelFeed.indep_selQ (hWs g hg).hlr (hWs g hg).hlo (hDf g hg)
    have hE' : ∀ g ∈ fs,
        zeroProj g.r g.o * (selQ lab f.p f.Q * (G * E)) = selQ lab f.p f.Q * (G * E) :=
      fun g hg => by
        rw [← Matrix.mul_assoc, zeroProj, selQ, mono_id_comm_mono_id, Matrix.mul_assoc, ← selQ,
          ← zeroProj, hE0 g (List.mem_cons_of_mem _ hg)]
    have hgood' : ∀ z k, (selQ lab f.p f.Q * (G * E)) z k ≠ 0 → GoodInd lab e t z :=
      Parity.supp_mono_id_mul hgood0
    obtain ⟨ε, hε, hεg⟩ := ih hWs hDs hGs hE' hgood'
    have h1' : RecordsAre (f.circ e t) (selResAll lab (f :: fs) * E)
        (selResAll lab fs * (selQ lab f.p f.Q * (G * E))) 1 (teleWeights f.m) := by
      apply RecordsAre.ofList_seq
      rw [← hGdef, ← Matrix.mul_assoc, hcG, Matrix.mul_assoc]
      refine (h1.congr_in ?_).congr_out ?_
      · simp only [selResAll, SelFeed.res, Matrix.mul_assoc]
      · rw [← Matrix.mul_assoc, hcQ]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    obtain ⟨ε', hε', hε'g⟩ := RecordsAre.seq_uniform h1' (fun g h => mem_teleWeights h) hε
      (fun g h => (hεg g h).1)
    refine ⟨ε', ?_, fun g hg => ?_⟩
    · have hM : selModAll lab fs * (selQ lab f.p f.Q * (G * E)) = selModAll lab (f :: fs) * E := by
        simp only [selModAll, hGdef, Matrix.mul_assoc]
      rw [Matrix.mul_one, hM] at hε'
      exact hε'
    · rw [hε'g g hg, List.map_cons, List.sum_cons, pow_add, mul_comm]
      exact ⟨rfl, by positivity⟩

end Graded
