import GradedSynthesis.Level.NodeWrap
import GradedSynthesis.Walsh.WordGates
import GradedSynthesis.Lookup.SelLeaf

/-!
# The basis words of a node with seeds loaded from a table

The basis words of a node are the seeded Walsh words of Lemma 5.2 (`Walsh.WG.fullW`, acting on
clean scratch as `modeSelect` of the seeded word family). A node applies its first word as `W`
forward and `V` in the adjoint, and its second word as `V†` forward and `W†` in the adjoint
(Section 7.2 and Appendix D). One word circuit serves both: load the seed of the direction from a
table into a clean seed register, copy the enable into one clean mode wire, run the word, and undo
the copy and the load.

* `msBlk_eq_blk`: the block-diagonal operator of the modes and seeds is register-local on the
  data with the modes and seed as controls;
* `blk_liftOp`: a register-local lifted operator is register-local on the composed register.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Level

open Prog Node Logical Colour

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The block-diagonal operator of modes and seeds is register-local on the data.** -/
lemma msBlk_eq_blk {r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (F : Bits (Fin 2) → Bits (Fin r) → Op D) :
    Walsh.msBlk F = blk (Sum.inr ∘ Sum.inr : D → Fin 2 ⊕ (Fin r ⊕ D))
      (fun y => F (y ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inl)) := by
  unfold Walsh.msBlk
  rw [selectOp_eq_selOpG, selOpG_eq_blk]
  simp_rw [selectOp_eq_selOpG]
  rw [blk_selOpG (q := (Sum.inr : Fin r ⊕ D → Fin 2 ⊕ (Fin r ⊕ D))) Sum.inr_injective]

/-- **A register-local lifted operator** is register-local on the composed register. -/
lemma blk_liftOp {R Q : Type*} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q]
    {r : R → ι} (hr : Function.Injective r) {s : Q → R} (hs : Function.Injective s)
    (A : Bits ι → Op Q) :
    blk r (fun z => liftOp s (A z)) = blk (r ∘ s) A := by
  have h1 : (fun z => liftOp s (A z)) = fun z => mono id (fun _ => (1 : ℂ)) * blk s (fun _ => A z) := by
    funext z
    rw [mono_id_one, Matrix.one_mul, liftOp_eq_blk hs]
  rw [h1, blk_nf (A := fun z _ => A z) hr hs (fun _ _ _ => rfl) (fun _ => readsOff_const _)
    (fun _ _ => rfl) (fun _ _ => rfl)]
  have h2 : nestP r (fun _ => (id : Bits R → Bits R)) = id := by
    funext z
    exact extend_comp_self hr z
  rw [h2, mono_id_one, Matrix.one_mul]

/-- **A register-local operator on an input** depends only on its controls on the rows of the
input. -/
lemma blk_mul_congr_rows {Q : Type*} [Fintype Q] [DecidableEq Q] {q : Q → ι} {A A' : Bits ι → Op Q}
    {Kc : Type*} {E : Matrix (Bits ι) Kc ℂ} (h : ∀ z k, E z k ≠ 0 → A z = A' z) :
    blk q A * E = blk q A' * E := by
  ext z' k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : E z k = 0
  · rw [hz, mul_zero, mul_zero]
  · rw [blk_apply, blk_apply, h z k hz]

/-! ### The word circuit -/

/-- The wires of a word circuit: its two mode wires, the seed register, the data, the scratch of
the word and the enable wire of the node. -/
structure WordLay (ι : Type) (u β t : ℕ) where
  μ : Fin 2 → ι
  sd : Fin (Walsh.WG.rW u β t) → ι
  dat : Fin u ⊕ Fin β → ι
  sc : Walsh.WG.Sw u β t → ι
  we : ι

namespace WordLay

variable {u β t : ℕ} (L : WordLay ι u β t)

/-- The placement of the word's wires. -/
def pl : Walsh.WG.Ww u β t → ι := Sum.elim (Sum.elim L.μ (Sum.elim L.sd L.dat)) L.sc

/-- The word's wires are distinct and differ from the enable wire. -/
structure OK : Prop where
  pl_inj : Function.Injective L.pl
  we_ne : ∀ x, L.pl x ≠ L.we

/-- **The word circuit**: load the seed, copy the enable into mode wire `i`, run the word, undo the
copy and the load. -/
noncomputable def wordG (hq : u + β ≠ 0) (i : Fin 2) (ld : List (Gate ι)) : List (Gate ι) :=
  ld ++ [Gate.cnot L.we (L.μ i)] ++ (Walsh.WG.fullW u β t hq).map (Gate.map L.pl) ++
    [Gate.cnot L.we (L.μ i)] ++ ld

/-- **A valid seed loader**: a classical gate list which, on every input satisfying `Good`,
XORs the table value `T z` into the seed register and changes nothing else; the table and the
condition do not read the word's wires. -/
structure LoadValid (ld : List (Gate ι)) (T : Bits ι → Bits (Fin (Walsh.WG.rW u β t)))
    (Good : Bits ι → Prop) : Prop where
  classical : ∀ g ∈ ld, Circ.Classical g
  fn : ∀ z, Good z → Circ.listFn ld z = Function.extend L.sd (fun k => xor (z (L.sd k)) (T z k)) z
  readsT : ReadsOff L.pl T
  readsG : ReadsOff L.pl Good


end WordLay

/-- Writing a register disjoint from `q` with values read off `q` commutes with rewrites of `q`. -/
lemma offQ_extend {Q R : Type*} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    {q : Q → ι} {r : R → ι} (hq : Function.Injective q) (hr : Function.Injective r)
    (hd : ∀ a b, r a ≠ q b) (F : Bits ι → Bits R) (hF : ReadsOff q F) :
    OffQ q (fun z => Function.extend r (F z) z) := by
  intro z v
  show Function.extend r (F (Function.extend q v z)) (Function.extend q v z) =
    Function.extend q v (Function.extend r (F z) z)
  rw [hF z v]
  funext x
  by_cases hx : ∃ a, r a = x
  · obtain ⟨a, rfl⟩ := hx
    rw [hr.extend_apply, Function.extend_apply' _ _ _ (fun ⟨b, hb⟩ => hd a b hb.symm),
      hr.extend_apply]
  · rw [Function.extend_apply' _ _ _ hx]
    by_cases hy : ∃ b, q b = x
    · obtain ⟨b, rfl⟩ := hy
      rw [hq.extend_apply, hq.extend_apply]
    · rw [Function.extend_apply' _ _ _ hy, Function.extend_apply' _ _ _ hy,
        Function.extend_apply' _ _ _ hx]

namespace WordLay

variable {u β t : ℕ} {L : WordLay ι u β t}

/-- The mode vector with mode wire `i` set to `e`. -/
def μv (i : Fin 2) (e : Bool) : Bits (Fin 2) := fun k => if k = i then e else false

/-- The loaded seed register. -/
noncomputable def ldF (L : WordLay ι u β t) (T : Bits ι → Bits (Fin (Walsh.WG.rW u β t))) (z : Bits ι) : Bits ι :=
  Function.extend L.sd (fun k => xor (z (L.sd k)) (T z k)) z

/-- **The word circuit on clean inputs**: the word of the loaded seed in the mode with mode wire
`i` set to the enable. -/
theorem wordG_mul (hL : L.OK) (hq : u + β ≠ 0) (i : Fin 2) {ld : List (Gate ι)}
    {T : Bits ι → Bits (Fin (Walsh.WG.rW u β t))} {Good : Bits ι → Prop}
    (hld : L.LoadValid ld T Good) {Kc : Type*} (E : Matrix (Bits ι) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → Good z ∧ (∀ k, z (L.μ k) = false) ∧ (∀ k, z (L.sd k) = false) ∧
      ∀ x, z (L.sc x) = false) :
    Circ.listOp (L.wordG hq i ld) * E =
      blk L.dat (fun z => modeOp (Walsh.walshUB u β hq t (T z)) (μv i (z L.we))) * E := by
  -- wires
  have hpl := hL.pl_inj
  have hsd : Function.Injective L.sd := fun a b h => by
    have := hpl (a₁ := Sum.inl (Sum.inr (Sum.inl a))) (a₂ := Sum.inl (Sum.inr (Sum.inl b))) h
    simpa using this
  have hdat : Function.Injective L.dat := fun a b h => by
    have := hpl (a₁ := Sum.inl (Sum.inr (Sum.inr a))) (a₂ := Sum.inl (Sum.inr (Sum.inr b))) h
    simpa using this
  have hsd_dat : ∀ a b, L.sd a ≠ L.dat b := fun a b h => by
    have := hpl (a₁ := Sum.inl (Sum.inr (Sum.inl a))) (a₂ := Sum.inl (Sum.inr (Sum.inr b))) h
    simp at this
  have hμ_dat : ∀ k b, L.μ k ≠ L.dat b := fun k b h => by
    have := hpl (a₁ := Sum.inl (Sum.inl k)) (a₂ := Sum.inl (Sum.inr (Sum.inr b))) h
    simp at this
  have hμ_sd : ∀ k a, L.μ k ≠ L.sd a := fun k a h => by
    have := hpl (a₁ := Sum.inl (Sum.inl k)) (a₂ := Sum.inl (Sum.inr (Sum.inl a))) h
    simp at this
  have hwe_μ : ∀ k, L.we ≠ L.μ k := fun k h => hL.we_ne (Sum.inl (Sum.inl k)) h.symm
  have hwe_sd : ∀ a, L.we ≠ L.sd a := fun a h => hL.we_ne (Sum.inl (Sum.inr (Sum.inl a))) h.symm
  have hwe_dat : ∀ b, L.we ≠ L.dat b := fun b h => hL.we_ne (Sum.inl (Sum.inr (Sum.inr b))) h.symm
  set W := Walsh.walshUB u β hq t with hWdef
  set cn : List (Gate ι) := [Gate.cnot L.we (L.μ i)] with hcn
  set fw := (Walsh.WG.fullW u β t hq).map (Gate.map L.pl) with hfw
  have hsplit : L.wordG hq i ld = (ld ++ cn) ++ fw ++ (cn ++ ld) := by
    unfold wordG; simp only [hcn, hfw, List.append_assoc]
  have hclC : ∀ g ∈ cn, Circ.Classical g := by
    intro g hg; simp only [hcn, List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; trivial
  have hcl1 : ∀ g ∈ ld ++ cn, Circ.Classical g := by
    intro g hg; rcases List.mem_append.1 hg with hg | hg
    exacts [hld.classical g hg, hclC g hg]
  have hcl2 : ∀ g ∈ cn ++ ld, Circ.Classical g := by
    intro g hg; rcases List.mem_append.1 hg with hg | hg
    exacts [hclC g hg, hld.classical g hg]
  set cF := cnotFun L.we (L.μ i) with hcF
  set lF := ldF L T with hlF
  have hcnF : Circ.listFn cn = cF := by
    funext z; simp only [hcn, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn]
    rfl
  -- the loader only changes the seed register
  have hlF_off : ∀ z v, (∀ a, L.sd a ≠ v) → lF z v = z v := fun z v hv =>
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hv a ha
  have hlF_sd : ∀ z a, lF z (L.sd a) = xor (z (L.sd a)) (T z a) := fun z a => hsd.extend_apply _ _ _
  have hlF_pl : ∀ z, ∃ v, lF z = Function.extend L.pl v z := fun z =>
    ⟨lF z ∘ L.pl, (eq_extend_iff hpl _ _ _).2 ⟨rfl, fun x hx =>
      hlF_off z x fun a ha => hx ⟨Sum.inl (Sum.inr (Sum.inl a)), ha⟩⟩⟩
  have hcF_off : ∀ z v, v ≠ L.μ i → cF z v = z v := fun z v hv => by
    rw [hcF, cnotFun, if_neg (hwe_μ i), Function.update_of_ne hv]
  have hcF_pl : ∀ z, ∃ v, cF z = Function.extend L.pl v z := fun z =>
    ⟨cF z ∘ L.pl, (eq_extend_iff hpl _ _ _).2 ⟨rfl, fun x hx =>
      hcF_off z x fun h => hx ⟨Sum.inl (Sum.inl i), h.symm⟩⟩⟩
  have hTl : ∀ z, T (lF z) = T z := fun z => by
    obtain ⟨v, hv⟩ := hlF_pl z; rw [hv, hld.readsT]
  have hGood : ∀ z v, Good (Function.extend L.pl v z) ↔ Good z := fun z v => by
    rw [hld.readsG]
  have hlF_invol : ∀ z, lF (lF z) = z := by
    intro z
    funext x
    by_cases hx : ∃ a, L.sd a = x
    · obtain ⟨a, rfl⟩ := hx
      rw [hlF_sd, hlF_sd, hTl, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [hlF_off _ _ (fun a ha => hx ⟨a, ha⟩), hlF_off _ _ (fun a ha => hx ⟨a, ha⟩)]
  have hπ : ∀ z, lF (cF (cF (lF z))) = z := fun z => by
    rw [hcF, cnotFun_involutive L.we (L.μ i) (lF z), hlF_invol]
  -- the step before the word
  have hpre : Circ.listOp (ld ++ cn) * E = mono (cF ∘ lF) (fun _ => 1) * E := by
    rw [Circ.listOp_classical _ hcl1]
    refine mono_mul_congr_rows fun z k hz => ⟨?_, rfl⟩
    rw [Circ.listFn_append, hcnF, Function.comp_apply, Function.comp_apply,
      hld.fn z (hE z k hz).1]
    rfl
  -- the word on clean scratch
  have hword : ∀ Y : Matrix (Bits ι) Kc ℂ, (∀ z k, Y z k ≠ 0 → ∀ x, z (L.sc x) = false) →
      Circ.listOp fw * Y = blk L.dat (fun z => modeOp (W (z ∘ L.sd)) (z ∘ L.μ)) * Y := by
    intro Y hY
    rw [hfw, Circ.listOp_map hpl, SelLeaf.liftOp_mul_of_cleanEmb hpl
      (Walsh.WG.listOp_fullW_mul u β t hq) Y (fun z k hz τ => hY z k hz τ),
      Walsh.modeSelect_eq_msBlk, msBlk_eq_blk, liftOp_blk (hpl.comp Sum.inl_injective)]
    rfl
  have hsc_μ : ∀ x k, L.sc x ≠ L.μ k := fun x k h => by
    have := hpl (a₁ := Sum.inr x) (a₂ := Sum.inl (Sum.inl k)) h
    simp at this
  have hsc_sd : ∀ x a, L.sc x ≠ L.sd a := fun x a h => by
    have := hpl (a₁ := Sum.inr x) (a₂ := Sum.inl (Sum.inr (Sum.inl a))) h
    simp at this
  -- the rows after the first step
  have hR1 : ∀ z k, (mono (cF ∘ lF) (fun _ => 1) * E) z k ≠ 0 →
      Good z ∧ ∀ x, z (L.sc x) = false := by
    intro z k hz
    obtain ⟨z₀, rfl, hz₀⟩ := support_mono_mul hz
    obtain ⟨hg, -, -, hs⟩ := hE z₀ k hz₀
    refine ⟨?_, fun x => ?_⟩
    · obtain ⟨v₁, h₁⟩ := hlF_pl z₀
      obtain ⟨v₂, h₂⟩ := hcF_pl (lF z₀)
      show Good (cF (lF z₀))
      rw [h₂, hGood, h₁, hGood]
      exact hg
    · show cF (lF z₀) (L.sc x) = false
      rw [hcF_off _ _ (hsc_μ x i), hlF_off _ _ (fun a h => hsc_sd x a h.symm)]
      exact hs x
  -- the data step keeps the rows' conditions
  have hR2 : ∀ z k, (blk L.dat (fun z => modeOp (W (z ∘ L.sd)) (z ∘ L.μ)) *
      (mono (cF ∘ lF) (fun _ => 1) * E)) z k ≠ 0 → Good z := by
    intro z k hz
    rw [Matrix.mul_apply] at hz
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have h1 := left_ne_zero_of_mul hy
    rw [blk_apply] at h1
    split_ifs at h1 with hag
    · have hzy : z = Function.extend L.pl (z ∘ L.pl) y := (agreeOff_iff_eq_extend hpl z y).1
          (fun v hv => hag v fun ⟨b, hb⟩ => hv ⟨Sum.inl (Sum.inr (Sum.inr b)), hb⟩)
      rw [hzy, hGood]
      exact (hR1 y k (right_ne_zero_of_mul hy)).1
    · exact absurd rfl h1
  -- the step after the word
  have hpost : ∀ Y : Matrix (Bits ι) Kc ℂ, (∀ z k, Y z k ≠ 0 → Good z) →
      Circ.listOp (cn ++ ld) * Y = mono (lF ∘ cF) (fun _ => 1) * Y := by
    intro Y hY
    rw [Circ.listOp_classical _ hcl2]
    refine mono_mul_congr_rows fun z k hz => ⟨?_, rfl⟩
    rw [Circ.listFn_append, hcnF, Function.comp_apply]
    have hg : Good (cF z) := by
      obtain ⟨v, hv⟩ := hcF_pl z
      rw [hv, hGood]
      exact hY z k hz
    rw [hld.fn _ hg]
    rfl
  -- the loader does not touch the data
  have hoff : OffQ L.dat (cF ∘ lF) := by
    refine OffQ.comp (offQ_fn (Gate.cnot L.we (L.μ i)) ?_) ?_
    · intro w hw
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact fun ⟨b, hb⟩ => hwe_dat b hb.symm
      · exact fun ⟨b, hb⟩ => hμ_dat i b hb.symm
    · refine offQ_extend hdat hsd hsd_dat _ ?_
      intro z v
      funext a
      have e1 : Function.extend L.dat v z (L.sd a) = z (L.sd a) :=
        Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => hsd_dat a b hb.symm
      have e2 : T (Function.extend L.dat v z) = T z := by
        have hag : AgreeOff L.pl (Function.extend L.dat v z) z := fun x hx =>
          Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => hx ⟨Sum.inl (Sum.inr (Sum.inr b)), hb⟩
        rw [(agreeOff_iff_eq_extend hpl _ _).1 hag, hld.readsT]
      simp only [e1, e2]
  have hsp : Circ.listOp ((ld ++ cn) ++ fw ++ (cn ++ ld)) =
      Circ.listOp (cn ++ ld) * (Circ.listOp fw * Circ.listOp (ld ++ cn)) := by
    rw [Circ.listOp_append (ld ++ cn ++ fw) (cn ++ ld), Circ.listOp_append (ld ++ cn) fw]
  rw [hsplit, hsp, Matrix.mul_assoc, Matrix.mul_assoc, hpre,
    hword _ (fun z k hz => (hR1 z k hz).2), hpost _ hR2, ← Matrix.mul_assoc (blk L.dat _),
    blk_mul_mono hdat hoff (readsOff_const _), Matrix.mul_assoc, ← Matrix.mul_assoc (mono _ _),
    mono_mul_mono]
  have hid : (mono ((lF ∘ cF) ∘ (cF ∘ lF)) fun z => (1 : ℂ) * 1 : Op ι) = 1 := by
    rw [← mono_id_one]
    exact mono_congr (fun z => mul_one 1) fun z _ => hπ z
  rw [hid, Matrix.one_mul]
  refine blk_mul_congr_rows fun z k hz => ?_
  obtain ⟨-, hμ0, hsd0, -⟩ := hE z k hz
  have e1 : (cF (lF z)) ∘ L.sd = T z := by
    funext a
    rw [Function.comp_apply, hcF_off _ _ (fun h => hμ_sd i a h.symm), hlF_sd, hsd0, Bool.false_xor]
  have e2 : (cF (lF z)) ∘ L.μ = μv i (z L.we) := by
    funext k
    have h1 : lF z (L.μ k) = false := by
      rw [hlF_off _ _ (fun a h => hμ_sd k a h.symm)]; exact hμ0 k
    have h2 : lF z L.we = z L.we := hlF_off _ _ (fun a h => hwe_sd a h.symm)
    simp only [Function.comp_apply, hcF, cnotFun, if_neg (hwe_μ i), Function.update_apply, μv]
    by_cases hk : k = i
    · subst hk; simp [h1, h2]
    · have : L.μ k ≠ L.μ i := fun h => hk (by
        have := hpl (a₁ := Sum.inl (Sum.inl k)) (a₂ := Sum.inl (Sum.inl i)) h
        simpa using this)
      simp [this, hk, h1]
  show modeOp (W ((cF (lF z)) ∘ L.sd)) ((cF (lF z)) ∘ L.μ) = _
  rw [e1, e2]

end WordLay

end Level

end Graded
