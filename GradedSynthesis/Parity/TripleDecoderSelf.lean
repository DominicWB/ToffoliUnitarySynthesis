import GradedSynthesis.Parity.TripleDecoder

/-!
# Eq. (171) (selected triple decoder): the decoder computes its own indicators

`tripleDecoder_records` (`Parity/TripleDecoder.lean`) gives the map (171) when the caller
supplies the one-hot indicators of the selection label and of both parts of the outer label
(`Clean`). This file gives the map when the decoder computes and erases these indicators itself,
by binary prefix trees (`Circ.decoder`, `2^k − 1` Toffoli gates for a `k`-bit label) and their
reverses.

* `tripleDecoderSel`: the selection indicators are computed and erased by the decoder; the
  outer-label indicators are supplied and retained by the caller (`CleanX`).
* `tripleDecoderSelf`: all indicators are computed and erased by the decoder; the only
  requirement on the input is that every gadget wire other than the two labels is zero (`Bare`).

The record theorems `tripleDecoderSel_records`, `tripleDecoderSelf_records` and
`tripleDecoderSelf_transfers`, and the helper lemmas `wrap_enc`, `wrap_dest`, `wrap_ops`,
`listFn_selInd_lab`, `clean_listFn_selInd`, `listFn_outInd_lab` and `cleanX_listFn_outInd`, also
assume that the wire map `f` is injective (`hf`).

Both have the same records and record weights as `tripleDecoder` (`decWeights q w`,
`decWeights_eq`). Costs: `tcount_tripleDecoderSel`, `tcount_tripleDecoderSelf`, and for fixed
matrices (`Lz = Lh = 0`) and any selection map with `2^Ls ≤ 4q²` (for instance the selector
`(i, j)` written in binary) `tcount_tripleDecoderSelf_fixed`. For `q ≥ 1`: the bit count of
the binary selector, `binSel_bits` (`2^{2⌈log₂ q⌉} ≤ 4q²`), and the count for a selection label
of that length, `tcount_tripleDecoderSelf_binary`. For one triple of width `w`
(`Lz = Lh = 0`, `2^Ls ≤ 4q²`): `tcount_tripleDecoderSelf_one` (at most `16 (q² + 2q)(w + 1)`).
-/

open Matrix

namespace Graded

namespace Parity

variable {Lz Lh Ls q H : ℕ} {w : Fin H → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Wire classes and support predicates -/

/-- The two labels: the outer label and the selection label. -/
def isLab : PW Lz Lh Ls q H w → Prop
  | .lx _ => True
  | .ls _ => True
  | _ => False

/-- The two labels and the one-hot indicators of both parts of the outer label. -/
def isLabX : PW Lz Lh Ls q H w → Prop
  | .lx _ => True
  | .ez _ => True
  | .ex _ => True
  | .ls _ => True
  | _ => False

section Preds

variable (f : PW Lz Lh Ls q H w → ι)

/-- The indicators of both parts of the outer label hold their one-hot encodings (the outer-label
part of `GoodLab`). -/
def GoodLabX (z : Bits ι) : Prop :=
  (∀ c, z (indZ f c) = decide (loB (z ∘ labX f) = c)) ∧
    ∀ a, z (indX f a) = decide (hiB (z ∘ labX f) = a)

/-- Input support of `tripleDecoderSel`: good outer-label indicators; the selection indicators
and every gadget wire other than the two labels and the outer-label indicators are zero. -/
def CleanX (z : Bits ι) : Prop := GoodLabX f z ∧ ∀ x, ¬isLabX x → z (f x) = false

/-- Input support of `tripleDecoderSelf`: every gadget wire other than the two labels is zero. -/
def Bare (z : Bits ι) : Prop := ∀ x, ¬isLab x → z (f x) = false

end Preds

/-! ### Indicator computation and the circuits -/

section Circuits

variable (f : PW Lz Lh Ls q H w → ι)

/-- One-hot indicators of the selection label (binary prefix tree). -/
def selInd : List (Gate ι) := Circ.decoder Ls (labS f) (indS f)

/-- One-hot indicators of the low and of the high part of the outer label, separately. -/
def outInd : List (Gate ι) :=
  Circ.decoder Lz (labX f ∘ Fin.castAdd Lh) (indZ f) ++
    Circ.decoder Lh (labX f ∘ Fin.natAdd Lz) (indX f)

/-- The decoder that computes and erases the selection indicators itself. -/
noncomputable def tripleDecoderSel (F : TData (Lz + Lh) q H w)
    (sel : Bits (Fin Ls) → Fin q × Fin q) : Circ ι :=
  (Circ.ofList (selInd f)).seq ((tripleDecoder f F sel).seq (Circ.ofList (selInd f).reverse))

/-- The decoder that computes and erases all its indicators itself. -/
noncomputable def tripleDecoderSelf (F : TData (Lz + Lh) q H w)
    (sel : Bits (Fin Ls) → Fin q × Fin q) : Circ ι :=
  (Circ.ofList (outInd f)).seq ((tripleDecoderSel f F sel).seq (Circ.ofList (outInd f).reverse))

end Circuits

/-! ### Records -/

section Records

variable {f : PW Lz Lh Ls q H w → ι}

/-! #### Generic tools for a compute / uncompute pair of classical gate lists -/

/-- A record identity of `c` on the computed input, wrapped by a gate list `gs` and
its reverse, when `gs` commutes with the input operator `A` and its reverse conjugates the output
operator `A'` back to itself. -/
private lemma records_wrap {gs : List (Gate ι)} {c : Circ ι} {K : Type*} [Fintype K]
    [DecidableEq K] {A A' : Op ι} {E₀ : Matrix (Bits ι) K ℂ} {γ : List ℝ}
    (hA : Circ.listOp gs * A = A * Circ.listOp gs)
    (hA' : Circ.listOp gs.reverse * A' * Circ.listOp gs = A')
    (h : RecordsAre c (A * (Circ.listOp gs * E₀)) (A' * (Circ.listOp gs * E₀)) 1 γ) :
    RecordsAre ((Circ.ofList gs).seq (c.seq (Circ.ofList gs.reverse))) (A * E₀) (A' * E₀) 1
      γ := by
  apply RecordsAre.ofList_seq
  refine ((RecordsAre.seq_ofList (gs := gs.reverse) h).congr_in ?_).congr_out ?_
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA]
  · rw [Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA']

/-- Support push-forward along a classical gate list. -/
private lemma supp_listOp_classical {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g)
    {K : Type*} {E : Matrix (Bits ι) K ℂ} {z : Bits ι} {k : K}
    (hz : (Circ.listOp gs * E) z k ≠ 0) : ∃ y, Circ.listFn gs y = z ∧ E y k ≠ 0 := by
  rw [Circ.listOp_classical gs h, Matrix.mul_apply] at hz
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  rw [mono_apply] at hy
  split_ifs at hy with hzy
  · exact ⟨y, hzy.symm, right_ne_zero_of_mul hy⟩
  · exact absurd (zero_mul _) hy

/-- A diagonal operator commutes with a classical gate list whose basis map does not change
the value of the diagonal. -/
private lemma wrap_enc_mono_comm {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g)
    {θ : Bits ι → ℂ} (hθ : ∀ z, θ (Circ.listFn gs z) = θ z) :
    mono id θ * Circ.listOp gs = Circ.listOp gs * mono id θ := by
  rw [Circ.listOp_classical gs h, mono_mul_mono, mono_mul_mono]
  apply mono_congr
  · intro z
    simp only [hθ, mul_one, one_mul]
  · intro z _
    rfl

/-- **Input side.** A classical gate list acting off the destination pairs and the encoded
resources, and fixing the two labels, commutes with the encoded resources (a diagonal operator
reading only the outer label and the encoded outputs) and with the Bell preparation `allBell`
of the encoded and destination pairs (disjoint frames). -/
private lemma wrap_enc (hf : Function.Injective f) {gs : List (Gate ι)}
    (hcl : ∀ g ∈ gs, Circ.Classical g)
    (hS : Circ.Frame gs (img f fun x => ¬isDest x ∧ ¬isAnyRes x))
    (hL : ∀ (z : Bits ι) (x : PW Lz Lh Ls q H w), isLab x → Circ.listFn gs z (f x) = z (f x))
    (F : TData (Lz + Lh) q H w) :
    Circ.listOp gs * (encMod f F * Circ.listOp (allBell f)) =
      encMod f F * Circ.listOp (allBell f) * Circ.listOp gs := by
  have hres : ∀ (z : Bits ι) (x : PW Lz Lh Ls q H w), isAnyRes x →
      Circ.listFn gs z (f x) = z (f x) := by
    intro z x hx
    apply Circ.listFn_apply_of_not_target
    intro g hg hv
    have := hS g hg _ (Gate.targets_sub_wires g _ hv)
    rw [img_apply hf] at this
    exact this.2 hx
  have h1 : ∀ z : Bits ι, Circ.listFn gs z ∘ labX f = z ∘ labX f := fun z =>
    funext fun i => hL z (PW.lx i) trivial
  have h2 : ∀ (z : Bits ι) c k, Circ.listFn gs z ∘ portA (rOut f c k) = z ∘ portA (rOut f c k) :=
    fun z c k => funext fun i => hres z _ trivial
  have h3 : ∀ (z : Bits ι) c k, Circ.listFn gs z ∘ portB (rOut f c k) = z ∘ portB (rOut f c k) :=
    fun z c k => funext fun i => hres z _ trivial
  have hE : Circ.listOp gs * encMod f F = encMod f F * Circ.listOp gs := by
    unfold encMod
    refine (wrap_enc_mono_comm hcl ?_).symm
    intro z
    simp only [h1, h2, h3]
  have hD : Circ.listOp gs * Circ.listOp (destBell f) =
      Circ.listOp (destBell f) * Circ.listOp gs :=
    listOp_comm_of_disjoint hS frame_destBell
      (img_disjoint hf fun x hx h => hx.1 h)
  have hR : Circ.listOp gs * Circ.listOp (bellL f (resList q H).reverse) =
      Circ.listOp (bellL f (resList q H).reverse) * Circ.listOp gs :=
    listOp_comm_of_disjoint hS
      ((frame_bellL (resList q H).reverse).mono (img_mono fun x hx => by
        cases x <;> trivial))
      (img_disjoint hf fun x hx h => hx.2 h)
  have hB : Circ.listOp gs * Circ.listOp (allBell f) =
      Circ.listOp (allBell f) * Circ.listOp gs := by
    rw [allBell, Circ.listOp_append, ← Matrix.mul_assoc, hR, Matrix.mul_assoc, hD,
      Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, hE, Matrix.mul_assoc, hB, Matrix.mul_assoc]

/-- **Output side.** For the same gate list, the reverse conjugates the destination Bell
preparation (disjoint frames) and the decoded resources (a diagonal operator reading only the
two labels and the destination outputs, `listOp_conj_mono_id`) back to themselves. -/
private lemma wrap_dest (hf : Function.Injective f) {gs : List (Gate ι)}
    (hcl : ∀ g ∈ gs, Circ.Classical g)
    (hS : Circ.Frame gs (img f fun x => ¬isDest x ∧ ¬isAnyRes x))
    (hL : ∀ (z : Bits ι) (x : PW Lz Lh Ls q H w), isLab x → Circ.listFn gs z (f x) = z (f x))
    (F : TData (Lz + Lh) q H w) (sel : Bits (Fin Ls) → Fin q × Fin q) :
    Circ.listOp gs.reverse * (destMod f F sel * Circ.listOp (destBell f)) * Circ.listOp gs =
      destMod f F sel * Circ.listOp (destBell f) := by
  have hcomm : Circ.listOp (destBell f) * Circ.listOp gs =
      Circ.listOp gs * Circ.listOp (destBell f) :=
    listOp_comm_of_disjoint frame_destBell hS
      (img_disjoint hf fun _ hx h => h.1 hx)
  have hD : ∀ (z : Bits ι) (c : Fin H) (d : Fin 3) (i : Fin (w c + w c)),
      Circ.listFn gs z (f (PW.dout c d i)) = z (f (PW.dout c d i)) := by
    intro z c d i
    apply Circ.listFn_apply_of_not_target
    intro g hg hv
    have := (img_apply hf _).1 (hS g hg _ (Gate.targets_sub_wires g _ hv))
    exact this.1 trivial
  have hX : ∀ z : Bits ι, Circ.listFn gs z ∘ labX f = z ∘ labX f := fun z =>
    funext fun i => hL z (PW.lx i) trivial
  have hS' : ∀ z : Bits ι, Circ.listFn gs z ∘ labS f = z ∘ labS f := fun z =>
    funext fun i => hL z (PW.ls i) trivial
  have hO : ∀ (z : Bits ι) (c : Fin H) (d : Fin 3),
      Circ.listFn gs z ∘ dOut f c d = z ∘ dOut f c d := fun z c d =>
    funext fun i => hD z c d i
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  unfold destMod
  rw [listOp_conj_mono_id hcl]
  congr 1
  funext z
  simp only [portA, portB, ← Function.comp_assoc, hX, hS', hO]

/-- **The operator facts for a compute / uncompute pair.** A classical gate list acting off the
destination pairs and the encoded resources, and fixing the two labels, commutes with the
encoded resources and their Bell preparation; its reverse conjugates the decoded resources and
the destination Bell preparation back to themselves. -/
private lemma wrap_ops (hf : Function.Injective f) {gs : List (Gate ι)}
    (hcl : ∀ g ∈ gs, Circ.Classical g)
    (hS : Circ.Frame gs (img f fun x => ¬isDest x ∧ ¬isAnyRes x))
    (hL : ∀ (z : Bits ι) (x : PW Lz Lh Ls q H w), isLab x → Circ.listFn gs z (f x) = z (f x))
    (F : TData (Lz + Lh) q H w) (sel : Bits (Fin Ls) → Fin q × Fin q) :
    Circ.listOp gs * (encMod f F * Circ.listOp (allBell f)) =
        encMod f F * Circ.listOp (allBell f) * Circ.listOp gs ∧
      Circ.listOp gs.reverse * (destMod f F sel * Circ.listOp (destBell f)) * Circ.listOp gs =
        destMod f F sel * Circ.listOp (destBell f) :=
  ⟨wrap_enc hf hcl hS hL F, wrap_dest hf hcl hS hL F sel⟩

/-! #### The selection indicators -/

private lemma selInd_classical : ∀ g ∈ selInd f, Circ.Classical g :=
  Circ.decoder_classical _ _ _

private lemma frame_selInd :
    Circ.Frame (selInd f) (img f fun x => ¬isDest x ∧ ¬isAnyRes x) := by
  refine (Circ.decoder_frame _ _ _).mono ?_
  rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩)
  · exact img_of _ (PW.ls i) (by simp [isDest, isAnyRes])
  · exact img_of _ (PW.es a) (by simp [isDest, isAnyRes])

/-- The selection-indicator computation does not change the labels. -/
private lemma listFn_selInd_lab (hf : Function.Injective f) (z : Bits ι)
    (x : PW Lz Lh Ls q H w) (hx : isLab x) : Circ.listFn (selInd f) z (f x) = z (f x) := by
  apply Circ.listFn_apply_of_not_target
  intro g hg hv
  obtain ⟨a, ha⟩ := Circ.decoder_targets _ _ _ g hg _ hv
  rw [← hf ha] at hx
  exact hx

/-- **Selection-indicator spec.** From an input with good outer-label indicators on which the
selection indicators and every gadget wire other than the two labels and the outer-label
indicators are zero (`CleanX`), the decoder of the selection label produces a clean input of
`tripleDecoder`. -/
private lemma clean_listFn_selInd (hf : Function.Injective f) {z : Bits ι} (hz : CleanX f z) :
    Clean f (Circ.listFn (selInd f) z) := by
  obtain ⟨h1, h2⟩ := Circ.listFn_decoder Ls (labS f) (indS f)
    (fun a b h => PW.es.inj (hf h)) (fun i a h => by cases hf h)
    z (fun a => hz.2 (PW.es a) (by simp [isLabX]))
  have hu : ∀ x : PW Lz Lh Ls q H w, (∀ a, PW.es a ≠ x) →
      Circ.listFn (selInd f) z (f x) = z (f x) :=
    fun x hx => h2 (f x) (fun a ha => hx a (hf ha))
  have hX : Circ.listFn (selInd f) z ∘ labX f = z ∘ labX f :=
    funext fun i => hu (PW.lx i) (fun a h => by cases h)
  have hS : Circ.listFn (selInd f) z ∘ labS f = z ∘ labS f :=
    funext fun i => hu (PW.ls i) (fun a h => by cases h)
  refine ⟨⟨⟨fun c => ?_, fun a => ?_⟩, fun a => ?_⟩, fun x hx => ?_⟩
  · rw [hX]
    exact (hu (PW.ez c) (fun a h => by cases h)).trans (hz.1.1 c)
  · rw [hX]
    exact (hu (PW.ex a) (fun b h => by cases h)).trans (hz.1.2 a)
  · rw [hS]
    exact h1 a
  · have hx' : ¬isLabX x := by cases x <;> simp_all [isTmp, isLabX]
    rw [hu x (fun a h => by subst h; exact hx), hz.2 x hx']

/-- **Eq. (171), selection indicators computed by the decoder.** Let `E₀` be supported on
inputs whose outer-label indicators are good and on which the selection indicators and every
gadget wire other than the two labels and the outer-label indicators are zero. Then every
record of `tripleDecoderSel` maps the encoded
resources and identity destination pairs to the same multiple of the decoded resources, with
the record weights `decWeights q w` of `tripleDecoder`; the selection indicators are erased. -/
theorem tripleDecoderSel_records (hf : Function.Injective f) (F : TData (Lz + Lh) q H w)
    (sel : Bits (Fin Ls) → Fin q × Fin q) {K : Type*} [Fintype K] [DecidableEq K]
    (E₀ : Matrix (Bits ι) K ℂ) (hE₀ : ∀ z j, E₀ z j ≠ 0 → CleanX f z) :
    RecordsAre (tripleDecoderSel f F sel)
      (encMod f F * Circ.listOp (allBell f) * E₀)
      (destMod f F sel * Circ.listOp (destBell f) * E₀) 1 (decWeights q w) := by
  obtain ⟨hA, hA'⟩ := wrap_ops hf selInd_classical frame_selInd (listFn_selInd_lab hf) F sel
  have hE₁ : ∀ z j, (Circ.listOp (selInd f) * E₀) z j ≠ 0 → Clean f z := by
    intro z j hz
    obtain ⟨y, rfl, hy⟩ := supp_listOp_classical selInd_classical hz
    exact clean_listFn_selInd hf (hE₀ y j hy)
  exact records_wrap hA hA' (tripleDecoder_records hf F sel _ hE₁)

/-! #### The outer-label indicators -/

private lemma outInd_classical : ∀ g ∈ outInd f, Circ.Classical g := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact Circ.decoder_classical _ _ _ g hg
  · exact Circ.decoder_classical _ _ _ g hg

private lemma frame_outInd :
    Circ.Frame (outInd f) (img f fun x => ¬isDest x ∧ ¬isAnyRes x) := by
  refine Circ.Frame.append ((Circ.decoder_frame _ _ _).mono ?_) ((Circ.decoder_frame _ _ _).mono ?_)
  · rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩)
    · exact img_of _ (PW.lx _) (by simp [isDest, isAnyRes])
    · exact img_of _ (PW.ez a) (by simp [isDest, isAnyRes])
  · rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩)
    · exact img_of _ (PW.lx _) (by simp [isDest, isAnyRes])
    · exact img_of _ (PW.ex a) (by simp [isDest, isAnyRes])

/-- The outer-label indicator computation does not change the labels. -/
private lemma listFn_outInd_lab (hf : Function.Injective f) (z : Bits ι)
    (x : PW Lz Lh Ls q H w) (hx : isLab x) : Circ.listFn (outInd f) z (f x) = z (f x) := by
  apply Circ.listFn_apply_of_not_target
  intro g hg hv
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨a, ha⟩ := Circ.decoder_targets _ _ _ g hg _ hv
    rw [← hf ha] at hx
    exact hx
  · obtain ⟨a, ha⟩ := Circ.decoder_targets _ _ _ g hg _ hv
    rw [← hf ha] at hx
    exact hx

/-- **Outer-label indicator spec.** From an input whose gadget wires other than the two labels
are zero, the decoders of the low and of the high part of the outer label produce an input of
`tripleDecoderSel`. -/
private lemma cleanX_listFn_outInd (hf : Function.Injective f) {z : Bits ι} (hz : Bare f z) :
    CleanX f (Circ.listFn (outInd f) z) := by
  have hZi : Function.Injective (indZ f) := fun a b h => PW.ez.inj (hf h)
  have hXi : Function.Injective (indX f) := fun a b h => PW.ex.inj (hf h)
  obtain ⟨h1, h2⟩ := Circ.listFn_decoder Lz (labX f ∘ Fin.castAdd Lh) (indZ f) hZi
    (fun i a h => by cases hf h) z (fun c => hz _ (by simp [isLab]))
  set z₁ := Circ.listFn (Circ.decoder Lz (labX f ∘ Fin.castAdd Lh) (indZ f)) z with hz₁
  have hz₁X : ∀ a, z₁ (indX f a) = false := fun a => by
    rw [h2 (indX f a) (fun c hc => by cases hf hc)]; exact hz _ (by simp [isLab])
  have hl₁ : z₁ ∘ labX f = z ∘ labX f := funext fun i =>
    h2 (labX f i) (fun c hc => by cases hf hc)
  obtain ⟨h3, h4⟩ := Circ.listFn_decoder Lh (labX f ∘ Fin.natAdd Lz) (indX f) hXi
    (fun i a h => by cases hf h) z₁ hz₁X
  set z₂ := Circ.listFn (Circ.decoder Lh (labX f ∘ Fin.natAdd Lz) (indX f)) z₁ with hz₂
  have hl : z₂ ∘ labX f = z ∘ labX f := funext fun i => by
    rw [Function.comp_apply, h4 (labX f i) (fun a ha => by cases hf ha)]
    exact congrFun hl₁ i
  have hout : Circ.listFn (outInd f) z = z₂ := by
    rw [outInd, Circ.listFn_append]; rfl
  rw [hout]
  refine ⟨⟨fun c => ?_, fun a => ?_⟩, fun x hx => ?_⟩
  · rw [h4 (indZ f c) (fun a ha => by cases hf ha), h1, hl]; rfl
  · rw [h3, hl, ← hl₁]; rfl
  · have hxX : ∀ a, indX f a ≠ f x := fun a ha => by
      have := hf ha; subst this; simp [isLabX] at hx
    have hxZ : ∀ c, indZ f c ≠ f x := fun c hc => by
      have := hf hc; subst this; simp [isLabX] at hx
    rw [h4 _ hxX, h2 _ hxZ]
    exact hz x (fun h => hx (by cases x <;> simp_all [isLab, isLabX]))

/-- **Eq. (171), all indicators computed by the decoder.** Let `E₀` be supported on inputs
whose gadget wires other than the two labels are zero. Then every record of `tripleDecoderSelf`
maps the encoded resources and identity destination pairs to the same multiple of the decoded
resources, with the record weights `decWeights q w` of `tripleDecoder`; all indicators are
erased. -/
theorem tripleDecoderSelf_records (hf : Function.Injective f) (F : TData (Lz + Lh) q H w)
    (sel : Bits (Fin Ls) → Fin q × Fin q) {K : Type*} [Fintype K] [DecidableEq K]
    (E₀ : Matrix (Bits ι) K ℂ) (hE₀ : ∀ z j, E₀ z j ≠ 0 → Bare f z) :
    RecordsAre (tripleDecoderSelf f F sel)
      (encMod f F * Circ.listOp (allBell f) * E₀)
      (destMod f F sel * Circ.listOp (destBell f) * E₀) 1 (decWeights q w) := by
  obtain ⟨hA, hA'⟩ := wrap_ops hf outInd_classical frame_outInd (listFn_outInd_lab hf) F sel
  have hE₁ : ∀ z j, (Circ.listOp (outInd f) * E₀) z j ≠ 0 → CleanX f z := by
    intro z j hz
    obtain ⟨y, rfl, hy⟩ := supp_listOp_classical outInd_classical hz
    exact cleanX_listFn_outInd hf (hE₀ y j hy)
  exact records_wrap hA hA' (tripleDecoderSel_records hf F sel _ hE₁)

/-- **Eq. (171), all indicators computed, weighted form**: for `E₀` supported on `Bare` inputs,
total weight one. -/
theorem tripleDecoderSelf_transfers (hf : Function.Injective f) (F : TData (Lz + Lh) q H w)
    (sel : Bits (Fin Ls) → Fin q × Fin q) {K : Type*} [Fintype K] [DecidableEq K]
    (E₀ : Matrix (Bits ι) K ℂ) (hE₀ : ∀ z j, E₀ z j ≠ 0 → Bare f z) :
    Transfers (tripleDecoderSelf f F sel)
      (encMod f F * Circ.listOp (allBell f) * E₀)
      (destMod f F sel * Circ.listOp (destBell f) * E₀) 1 :=
  (tripleDecoderSelf_records hf F sel E₀ hE₀).transfersW (decWeights_weights q w)

end Records

/-! ### Cost -/

section Cost

variable (f : PW Lz Lh Ls q H w → ι)

/-- **Cost of Eq. (171), selection indicators computed**: the bound of
`tcount_tripleDecoder` and `2 (2^{Ls} − 1)` Toffolis for the selection indicators and their
erasure. -/
theorem tcount_tripleDecoderSel (F : TData (Lz + Lh) q H w) (sel : Bits (Fin Ls) → Fin q × Fin q) :
    (tripleDecoderSel f F sel).tcount ≤
      (q * q + 2 * q) * ∑ c, (12 * w c + (w c + w c + 1) * (2 * 2 ^ Lz)) + 2 * (2 ^ Ls - 1) := by
  unfold tripleDecoderSel selInd
  rw [Circ.tcount_seq, Circ.tcount_seq, Circ.tcount_ofList, Circ.tcount_ofList, List.map_reverse,
    List.sum_reverse, Circ.cost_decoder]
  have := tcount_tripleDecoder (f := f) F sel
  omega

/-- **Cost of Eq. (171), all indicators computed**: the bound of `tcount_tripleDecoder`
and `2 ((2^{Ls} − 1) + (2^{Lz} − 1) + (2^{Lh} − 1))` Toffolis for the indicators and their
erasure. -/
theorem tcount_tripleDecoderSelf (F : TData (Lz + Lh) q H w)
    (sel : Bits (Fin Ls) → Fin q × Fin q) :
    (tripleDecoderSelf f F sel).tcount ≤
      (q * q + 2 * q) * ∑ c, (12 * w c + (w c + w c + 1) * (2 * 2 ^ Lz)) +
        2 * ((2 ^ Ls - 1) + (2 ^ Lz - 1) + (2 ^ Lh - 1)) := by
  unfold tripleDecoderSelf tripleDecoderSel selInd outInd
  simp only [Circ.tcount_seq, Circ.tcount_ofList, List.map_reverse, List.sum_reverse,
    List.map_append, List.sum_append, Circ.cost_decoder]
  have := tcount_tripleDecoder (f := f) F sel
  omega

end Cost

/-- **Eq. (171), fixed matrices**: with no outer label (`Lz = Lh = 0`) and any selection map
`sel` with `2^{Ls} ≤ 4q²` (for instance the selector `(i, j)` written in binary; bound:
`binSel_bits`), the decoder that computes all its indicators uses at most
`(q² + 2q) Σ_c (16 w_c + 2) + 8q²` non-Clifford gates. -/
theorem tcount_tripleDecoderSelf_fixed (f : PW 0 0 Ls q H w → ι) (F : TData (0 + 0) q H w)
    (sel : Bits (Fin Ls) → Fin q × Fin q) (hLs : 2 ^ Ls ≤ 4 * q * q) :
    (tripleDecoderSelf f F sel).tcount ≤ (q * q + 2 * q) * ∑ c, (16 * w c + 2) + 8 * q * q := by
  have h := tcount_tripleDecoderSelf f F sel
  have hs : ∑ c, (12 * w c + (w c + w c + 1) * (2 * 2 ^ 0)) = ∑ c, (16 * w c + 2) :=
    Finset.sum_congr rfl (fun c _ => by ring)
  rw [hs] at h
  simp only [pow_zero, Nat.sub_self, add_zero] at h
  have h4 : 4 * q * q = 4 * (q * q) := by ring
  have h8 : 8 * q * q = 8 * (q * q) := by ring
  omega

/-- **Eq. (171), the binary selector**: for `q ≥ 1`, write the selector `s = (i, j)` in binary
with `⌈log₂ q⌉ = Nat.clog 2 q` bits for each index. These bits suffice for an index
(`q ≤ 2^{⌈log₂ q⌉}`), and the selection label of `l_s = 2⌈log₂ q⌉` bits satisfies
`2^{l_s} ≤ 4q²`. -/
theorem binSel_bits (hq : 1 ≤ q) :
    q ≤ 2 ^ Nat.clog 2 q ∧ 2 ^ (2 * Nat.clog 2 q) ≤ 4 * q * q := by
  refine ⟨Nat.le_pow_clog (by norm_num) q, ?_⟩
  have h2 : 2 ^ Nat.clog 2 q ≤ 2 * q := by
    rcases Nat.lt_or_ge 1 q with h | h
    · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
      have hpos : 0 < Nat.clog 2 q := Nat.clog_pos (by norm_num) h
      calc 2 ^ Nat.clog 2 q = 2 * 2 ^ (Nat.clog 2 q).pred := by
            rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos]
        _ ≤ 2 * q := by omega
    · obtain rfl : q = 1 := by omega
      simp
  rw [pow_mul', sq]
  calc 2 ^ Nat.clog 2 q * 2 ^ Nat.clog 2 q ≤ (2 * q) * (2 * q) := Nat.mul_le_mul h2 h2
    _ = 4 * q * q := by ring

/-- **Eq. (171), fixed matrices and the binary selector**: for `q ≥ 1`, with no outer label
(`Lz = Lh = 0`) and the selection label of `2⌈log₂ q⌉` bits (`binSel_bits`), for any selection
map `sel` the decoder that computes all its indicators uses at most
`(q² + 2q) Σ_c (16 w_c + 2) + 8q²` non-Clifford gates. -/
theorem tcount_tripleDecoderSelf_binary (hq : 1 ≤ q) (f : PW 0 0 (2 * Nat.clog 2 q) q H w → ι)
    (F : TData (0 + 0) q H w) (sel : Bits (Fin (2 * Nat.clog 2 q)) → Fin q × Fin q) :
    (tripleDecoderSelf f F sel).tcount ≤ (q * q + 2 * q) * ∑ c, (16 * w c + 2) + 8 * q * q :=
  tcount_tripleDecoderSelf_fixed f F sel (binSel_bits hq).2

/-- **Eq. (171), one triple of width `w`**: with no outer label (`Lz = Lh = 0`), one triple
(`H = 1`) of padded width `w = w₁ 0`, and any selection map `sel` with `2^{Ls} ≤ 4q²`, the
decoder that computes all its indicators uses at most `16 (q² + 2q) (w + 1)` non-Clifford gates,
which is `O((q² + 2q)(w + 1))`. -/
theorem tcount_tripleDecoderSelf_one {w₁ : Fin 1 → ℕ} (f : PW 0 0 Ls q 1 w₁ → ι)
    (F : TData (0 + 0) q 1 w₁) (sel : Bits (Fin Ls) → Fin q × Fin q)
    (hLs : 2 ^ Ls ≤ 4 * q * q) :
    (tripleDecoderSelf f F sel).tcount ≤ 16 * (q * q + 2 * q) * (w₁ 0 + 1) := by
  have h := tcount_tripleDecoderSelf_fixed f F sel hLs
  rw [Fin.sum_univ_one] at h
  nlinarith

end Parity

end Graded
