import GradedSynthesis.Supply.Calls

/-!
# The entry indicators prepared and erased around the supply (Section 6.3)

The supply reads one-hot entry indicators; the calls read only the compact label. Here the
indicators are decoded from a binary entry index before the supply (`Circ.decoder`) and erased by
the reversed decoder right after it, before the three calls:

* `decoded_supply`: **the supply between the decoder and its reversal**, from inputs with clean
  indicators and the entry index in binary: the six compact pending states on those inputs, with
  the supply's records. The decoder commutes with the parent's pending state (it changes only the
  indicators, which the parent's phase does not read, and its wires avoid the parent register), and
  its reversal commutes with the six compact pending states (which read only the compact label and
  the slots).
* `decoded_three_calls`: the same followed by the three placed selected leaf calls
  (`Supply.placed_calls`), and `decoded_three_calls_legal`: the legalised elementary circuit, with
  the same records.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Supply

open Parity

section Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A classical gate list commutes with a diagonal phase it does not change. -/
lemma comm_mono_id_classical {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g)
    {θ : Bits ι → ℂ} (hθ : ∀ z, θ (Circ.listFn gs z) = θ z) :
    mono id θ * Circ.listOp gs = Circ.listOp gs * mono id θ := by
  rw [Circ.listOp_classical _ h, mono_mul_mono, mono_mul_mono]
  congr 1
  funext z
  simp [hθ]

/-- A classical gate list followed by its reversal is the identity. -/
lemma listOp_rev_mul_self {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g) :
    Circ.listOp gs.reverse * Circ.listOp gs = 1 := by
  have := listOp_conj_mono_id h (fun _ => 1)
  rw [mono_id_one, Matrix.mul_one] at this
  rw [this]

/-- The rows of a classical gate list applied to `E` are images of rows of `E`. -/
lemma supp_classical {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g) {K : Type*}
    {E : Matrix (Bits ι) K ℂ} {z : Bits ι} {k : K} (hz : (Circ.listOp gs * E) z k ≠ 0) :
    ∃ z₀, z = Circ.listFn gs z₀ ∧ E z₀ k ≠ 0 := by
  rw [Circ.listOp_classical _ h, mono_mul_apply] at hz
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  split_ifs at hb with hzb
  · exact ⟨b, hzb, right_ne_zero_of_mul hb⟩
  · exact absurd rfl hb

end Classical

section Decoded

open SelLeaf

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Ls q : ℕ}
variable {bexp m K L ah al : ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)}
  {Lk : Bits (Fin K) → Bits (Fin m) → Micro.LSt}

/-- The wires changed by the decoder are its indicator wires. -/
lemma listFn_decoder_of_not {k : ℕ} (x : Fin k → κ) (e : Bits (Fin k) → κ) (z : Bits κ) (v : κ)
    (hv : ∀ a, e a ≠ v) : Circ.listFn (Circ.decoder k x e) z v = z v :=
  Circ.listFn_apply_of_not_target z v fun g hg hvt => by
    obtain ⟨a, ha⟩ := Circ.decoder_targets k x e g hg v hvt
    exact hv a ha

lemma listFn_decoder_rev_of_not {k : ℕ} (x : Fin k → κ) (e : Bits (Fin k) → κ) (z : Bits κ)
    (v : κ) (hv : ∀ a, e a ≠ v) : Circ.listFn (Circ.decoder k x e).reverse z v = z v :=
  Circ.listFn_apply_of_not_target z v fun g hg hvt => by
    obtain ⟨a, ha⟩ := Circ.decoder_targets k x e g (List.mem_reverse.1 hg) v hvt
    exact hv a ha

/-- **The supply between the decoder and its reversal.** -/
theorem decoded_supply (W : Wires κ Ls q 2 (LeafCall.wd ah al K))
    (f : Bits (Fin Ls) → Fin q × Fin q →
      Matrix (Fin (LeafCall.wd ah al K)) (Fin (LeafCall.wd ah al K)) (ZMod 2))
    {A : ℕ} (g : Bits (Fin A) → Matrix (Fin (LeafCall.wd ah al K)) (Fin (LeafCall.wd ah al K)) (ZMod 2))
    (b : Fin A → κ) (hb : ∀ i c d β, b i ≠ W.yW c d β) (hbI : ∀ i p, b i ≠ W.pI p)
    {k : ℕ} (enc : Bits (Fin k) ≃ Fin q × Fin q) (x : Fin k → κ) (hxI : ∀ i p, x i ≠ W.pI p)
    (hxs : ∀ i c d β, x i ≠ W.yW c d β)
    {r : Fin (nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K)) → κ}
    (hxr : ∀ i j, x i ≠ r j)
    (hW : FeedWires r W.oS W.lab) (hr : W.Outside r)
    {corr : Bits (Fin (nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K))) →
      List (Gate κ)}
    {Gs : Bits κ → Prop} (hc : CorrValid corr W.lab W.oS (Wires.jointQ (twin f)) Gs)
    (hGs : Indep W.Own Gs)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E₀ : Matrix (Bits κ) Kc ℂ}
    (hE : ∀ z k, E₀ z k ≠ 0 →
      (W.Clean z ∧ ∀ p, z (W.pI p) = false) ∧ z ∘ r = bzero ∧ Gs z ∧
        f (z ∘ W.lab) (enc (z ∘ x)) = g (z ∘ b)) :
    RecordsAre ((Circ.ofList (Circ.decoder k x (W.pI ∘ enc))).seq
        (((Circ.ofList W.hY).seq (W.circ (Circ.feedWith r W.oS corr))).seq
        (Circ.ofList (Circ.decoder k x (W.pI ∘ enc)).reverse)))
      (selQ W.lab r (Wires.jointQ (twin f)) * Circ.listOp (Circ.hReg r) * E₀)
      (W.pendC g b (0, 0) * (W.pendC g b (1, 0) * (W.pendC g b (0, 1) * (W.pendC g b (1, 1) *
        (W.pendC g b (0, 2) * (W.pendC g b (1, 2) * E₀)))))) 1 (teleWeights (nS q 2
          (LeafCall.wd ah al K))) := by
  set dec := Circ.decoder k x (W.pI ∘ enc) with hdec
  have hcl : ∀ g ∈ dec, Circ.Classical g := Circ.decoder_classical k x _
  have hclr : ∀ g ∈ dec.reverse, Circ.Classical g := Circ.classical_reverse hcl
  have hpI : Function.Injective W.pI := fun p p' h => by
    have := W.inj h
    simpa using this
  -- the decoder changes only the indicators
  have hfr : ∀ z v, (∀ p, W.pI p ≠ v) → Circ.listFn dec z v = z v := fun z v hv =>
    listFn_decoder_of_not x _ z v fun a h => hv (enc a) h
  have hfrr : ∀ z v, (∀ p, W.pI p ≠ v) → Circ.listFn dec.reverse z v = z v := fun z v hv =>
    listFn_decoder_rev_of_not x _ z v fun a h => hv (enc a) h
  have hlabI : ∀ i p, W.lab i ≠ W.pI p := fun i p => W.ne_of (by simp)
  have hrI : ∀ j p, r j ≠ W.pI p := fun j p => hr j _
  have hslotI : ∀ c d β p, W.yW c d β ≠ W.pI p := fun c d β p => W.ne_of (by simp)
  -- the frame of the decoder
  have hframe : Circ.Frame dec (fun v => (∃ i, x i = v) ∨ ∃ p, W.pI p = v) := by
    intro g hg v hv
    rcases Circ.decoder_frame k x _ g hg v hv with h | ⟨a, ha⟩
    · exact Or.inl h
    · exact Or.inr ⟨enc a, ha⟩
  have hframer : Circ.Frame dec.reverse (fun v => (∃ i, x i = v) ∨ ∃ p, W.pI p = v) :=
    fun g hg => hframe g (List.mem_reverse.1 hg)
  -- the decoder commutes with the parent's pending state
  have hpar : Circ.listOp dec * (selQ W.lab r (Wires.jointQ (twin f)) * Circ.listOp (Circ.hReg r)) =
      selQ W.lab r (Wires.jointQ (twin f)) * Circ.listOp (Circ.hReg r) * Circ.listOp dec := by
    have h1 : selQ W.lab r (Wires.jointQ (twin f)) * Circ.listOp dec =
        Circ.listOp dec * selQ W.lab r (Wires.jointQ (twin f)) := by
      unfold selQ
      apply comm_mono_id_classical hcl
      intro z
      have e1 : Circ.listFn dec z ∘ W.lab = z ∘ W.lab :=
        funext fun i => hfr z _ fun p h => hlabI i p h.symm
      have e2 : Circ.listFn dec z ∘ r = z ∘ r := funext fun j => hfr z _ fun p h => hrI j p h.symm
      simp only [e1, e2]
    have h2 : Circ.listOp (Circ.hReg r) * Circ.listOp dec =
        Circ.listOp dec * Circ.listOp (Circ.hReg r) :=
      listOp_comm_of_disjoint (frame_hReg r) hframe fun v ⟨j, hj⟩ h => by
        rcases h with ⟨i, hi⟩ | ⟨p, hp⟩
        · exact hxr i j (hi.trans hj.symm)
        · exact hrI j p (hj.trans hp.symm)
    rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc]
  -- the reversed decoder commutes with a compact pending state
  have hpend : ∀ cd : Fin 2 × Fin 3, Circ.listOp dec.reverse * W.pendC g b cd =
      W.pendC g b cd * Circ.listOp dec.reverse := by
    intro cd
    unfold Wires.pendC
    have h1 : selQ b (W.yW cd.1 cd.2) (fun a => blockQ (g a)) * Circ.listOp dec.reverse =
        Circ.listOp dec.reverse * selQ b (W.yW cd.1 cd.2) (fun a => blockQ (g a)) := by
      unfold selQ
      apply comm_mono_id_classical hclr
      intro z
      have e1 : Circ.listFn dec.reverse z ∘ b = z ∘ b :=
        funext fun i => hfrr z _ fun p h => hbI i p h.symm
      have e2 : Circ.listFn dec.reverse z ∘ W.yW cd.1 cd.2 = z ∘ W.yW cd.1 cd.2 :=
        funext fun β => hfrr z _ fun p h => hslotI cd.1 cd.2 β p h.symm
      simp only [e1, e2]
    have h2 : Circ.listOp (Circ.hReg (W.yW cd.1 cd.2)) * Circ.listOp dec.reverse =
        Circ.listOp dec.reverse * Circ.listOp (Circ.hReg (W.yW cd.1 cd.2)) :=
      listOp_comm_of_disjoint (frame_hReg _) hframer fun v ⟨β, hβ⟩ h => by
        rcases h with ⟨i, hi⟩ | ⟨p, hp⟩
        · exact hxs i cd.1 cd.2 β (hi.trans hβ.symm)
        · exact hslotI cd.1 cd.2 β p (hβ.trans hp.symm)
    rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc]
  -- the decoded input
  set E := Circ.listOp dec * E₀ with hEdef
  have hE' : ∀ z k, E z k ≠ 0 →
      (W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) ∧ z ∘ r = bzero ∧ Gs z := by
    intro z k hz
    obtain ⟨z₀, rfl, hz₀⟩ := supp_classical hcl hz
    obtain ⟨⟨hC, hI⟩, hr0, hG, -⟩ := hE z₀ k hz₀
    obtain ⟨h1, -⟩ := decoder_onehot enc x W.pI hpI hxI z₀ hI
    refine ⟨⟨?_, enc (z₀ ∘ x), h1⟩, ?_, ?_⟩
    · obtain ⟨c1, c2, c3, c4, c5⟩ := hC
      refine ⟨fun a => ?_, fun b' => ?_, fun p => ?_, fun p => ?_, fun c k' β => ?_⟩
      · rw [hfr z₀ (W.rF a) fun p h => absurd (W.inj h) (by simp)]; exact c1 a
      · rw [hfr z₀ (W.cF b') fun p h => absurd (W.inj h) (by simp)]; exact c2 b'
      · rw [hfr z₀ (W.t1 p) fun p' h => absurd (W.inj h) (by simp)]; exact c3 p
      · rw [hfr z₀ (W.t2 p) fun p' h => absurd (W.inj h) (by simp)]; exact c4 p
      · rw [hfr z₀ (W.sW c k' β) fun p h => absurd (W.inj h) (by simp)]; exact c5 c k' β
    · funext j
      rw [Function.comp_apply, hfr z₀ _ fun p h => hrI j p h.symm]
      exact congrFun hr0 j
    · rw [hGs (Circ.listFn dec z₀) z₀ fun v hv => hfr z₀ v fun p h => hv ⟨_, h⟩]
      exact hG
  have hS : ∀ z k, E z k ≠ 0 → W.Supp f g b z := by
    intro z k hz
    obtain ⟨z₀, rfl, hz₀⟩ := supp_classical hcl hz
    obtain ⟨⟨-, hI⟩, -, -, hfg⟩ := hE z₀ k hz₀
    obtain ⟨h1, -⟩ := decoder_onehot enc x W.pI hpI hxI z₀ hI
    refine ⟨enc (z₀ ∘ x), h1, ?_⟩
    have e1 : Circ.listFn dec z₀ ∘ W.lab = z₀ ∘ W.lab :=
      funext fun i => hfr z₀ _ fun p h => hlabI i p h.symm
    have e2 : Circ.listFn dec z₀ ∘ b = z₀ ∘ b := funext fun i => hfr z₀ _ fun p h => hbI i p h.symm
    rw [e1, e2]
    exact hfg
  have hsup := W.records_twin_feed_compact f hW hr hc hGs g b hb hE' hS
  have h1 := RecordsAre.seq_ofList (gs := dec.reverse) hsup
  have hin : selQ W.lab r (Wires.jointQ (twin f)) * Circ.listOp (Circ.hReg r) * E =
      Circ.listOp dec * (selQ W.lab r (Wires.jointQ (twin f)) * Circ.listOp (Circ.hReg r) * E₀) := by
    rw [hEdef, ← Matrix.mul_assoc (Circ.listOp dec), hpar]
    simp only [Matrix.mul_assoc]
  have h2 := RecordsAre.ofList_seq (gs := dec) (h1.congr_in hin)
  refine h2.congr_out ?_
  have hstep : ∀ cd (Y : Matrix (Bits κ) Kc ℂ), Circ.listOp dec.reverse * (W.pendC g b cd * Y) =
      W.pendC g b cd * (Circ.listOp dec.reverse * Y) := by
    intro cd Y
    rw [← Matrix.mul_assoc, hpend, Matrix.mul_assoc]
  rw [Matrix.mul_one, Matrix.mul_one, hEdef, hstep, hstep, hstep, hstep, hstep, hstep,
    ← Matrix.mul_assoc (Circ.listOp dec.reverse), listOp_rev_mul_self hcl, Matrix.one_mul]


/-- **The decoded supply followed by the three placed selected leaf calls**: the indicators are
decoded from the binary entry index, the supply runs, the indicators are erased, and the three
calls consume their slots. On inputs with clean indicators, the parent's pending state and the
calls' good-input conditions, the circuit applies `S₂ S₁ S₀` with the records
`teleWeights (n_S + 6w)`. -/
theorem decoded_three_calls
    (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (W : Wires κ Ls q 2 (LeafCall.wd ah al K))
    (f : Bits (Fin Ls) → Fin q × Fin q →
      Matrix (Fin (LeafCall.wd ah al K)) (Fin (LeafCall.wd ah al K)) (ZMod 2))
    (tab : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) (b : Fin L → κ)
    (φ : Fin 3 → SW bexp m K L ah al C → κ) (hφ : ∀ d, Function.Injective (φ d))
    (hlab : ∀ d i, φ d (labW i) = b i)
    (hres₀ : ∀ d β, φ d ((SelLeaf.W false).res β) = W.yW 0 d β)
    (hres₁ : ∀ d β, φ d ((SelLeaf.W true).res β) = W.yW 1 d β)
    (hslot : ∀ d d', d ≠ d' → ∀ v c β, φ d v ≠ W.yW c d' β)
    (hdata : ∀ d d' x v, (∀ y, qW y ≠ v) → φ d' (qW x) ≠ φ d v)
    (hφI : ∀ d v p, φ d v ≠ W.pI p)
    {k : ℕ} (enc : Bits (Fin k) ≃ Fin q × Fin q) (x : Fin k → κ) (hxI : ∀ i p, x i ≠ W.pI p)
    (hxs : ∀ i c d β, x i ≠ W.yW c d β)
    {r : Fin (nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K)) → κ}
    (hxr : ∀ i j, x i ≠ r j)
    (hW : FeedWires r W.oS W.lab) (hr : W.Outside r)
    {corr : Bits (Fin (nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K))) →
      List (Gate κ)}
    {Gs : Bits κ → Prop} (hc : CorrValid corr W.lab W.oS (Wires.jointQ (twin f)) Gs)
    (hGs : Indep W.Own Gs)
    (corr₁ corr₂ : Fin 3 → Bits (Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)) →
      List (Gate (SW bexp m K L ah al C)))
    (G : Fin 3 → Bits (SW bexp m K L ah al C) → Prop)
    (hc₁ : ∀ d, CorrValid (corr₁ d) (SelLeaf.W false).lab (SelLeaf.W false).port
      (XorLk.Wires.lkQ tab) (G d))
    (hc₂ : ∀ d, CorrValid (corr₂ d) (SelLeaf.W true).lab (SelLeaf.W true).port
      (XorLk.Wires.lkQ tab) (G d))
    (hG : ∀ d, ReadsLC (G d))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E₀ : Matrix (Bits κ) Kc ℂ}
    (hE : ∀ z k, E₀ z k ≠ 0 →
      (W.Clean z ∧ ∀ p, z (W.pI p) = false) ∧ z ∘ r = bzero ∧ Gs z ∧
        f (z ∘ W.lab) (enc (z ∘ x)) = XorLk.Wires.lkF tab (z ∘ b))
    (hA : ∀ z k, E₀ z k ≠ 0 → ∀ d, Good (z ∘ φ d) ∧ G d (z ∘ φ d)) :
    RecordsAre
      (((((Circ.ofList (Circ.decoder k x (W.pI ∘ enc))).seq
        (((Circ.ofList W.hY).seq (W.circ (Circ.feedWith r W.oS corr))).seq
          (Circ.ofList (Circ.decoder k x (W.pI ∘ enc)).reverse))).seq
        ((call P (corr₁ 0) (corr₂ 0)).map (φ 0))).seq ((call P (corr₁ 1) (corr₂ 1)).map (φ 1))).seq
        ((call P (corr₁ 2) (corr₂ 2)).map (φ 2)))
      (selQ W.lab r (Wires.jointQ (twin f)) * Circ.listOp (Circ.hReg r) * E₀)
      (leafS φ tab Lk 2 * (leafS φ tab Lk 1 * (leafS φ tab Lk 0 * E₀)))
      ((1 : Matrix Kc Kc ℂ) * ((1 : Matrix Kc Kc ℂ) * ((1 : Matrix Kc Kc ℂ) * 1)))
      (teleWeights (nS q 2 (LeafCall.wd ah al K) + (LeafCall.wd ah al K + LeafCall.wd ah al K) +
        (LeafCall.wd ah al K + LeafCall.wd ah al K) +
        (LeafCall.wd ah al K + LeafCall.wd ah al K))) := by
  have hb := lab_ne_slot W b φ hφ hlab hres₀ hres₁
  have hbI : ∀ i p, b i ≠ W.pI p := fun i p h => hφI 0 (labW i) p ((hlab 0 i).trans h)
  have hs := decoded_supply W f (XorLk.Wires.lkF tab) b hb hbI enc x hxI hxs hxr hW hr hc hGs hE
  have h := placed_calls hP W tab b φ hφ hlab hres₀ hres₁ hslot hdata corr₁ corr₂ G hc₁ hc₂ hG
    hs hA
  rwa [teleWeights_seq, teleWeights_seq, teleWeights_seq] at h

/-- **The legalised elementary circuit** of `decoded_three_calls` has the same records. -/
theorem decoded_three_calls_legal
    (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (W : Wires κ Ls q 2 (LeafCall.wd ah al K))
    (f : Bits (Fin Ls) → Fin q × Fin q →
      Matrix (Fin (LeafCall.wd ah al K)) (Fin (LeafCall.wd ah al K)) (ZMod 2))
    (tab : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) (b : Fin L → κ)
    (φ : Fin 3 → SW bexp m K L ah al C → κ) (hφ : ∀ d, Function.Injective (φ d))
    (hlab : ∀ d i, φ d (labW i) = b i)
    (hres₀ : ∀ d β, φ d ((SelLeaf.W false).res β) = W.yW 0 d β)
    (hres₁ : ∀ d β, φ d ((SelLeaf.W true).res β) = W.yW 1 d β)
    (hslot : ∀ d d', d ≠ d' → ∀ v c β, φ d v ≠ W.yW c d' β)
    (hdata : ∀ d d' x v, (∀ y, qW y ≠ v) → φ d' (qW x) ≠ φ d v)
    (hφI : ∀ d v p, φ d v ≠ W.pI p)
    {k : ℕ} (enc : Bits (Fin k) ≃ Fin q × Fin q) (x : Fin k → κ) (hxI : ∀ i p, x i ≠ W.pI p)
    (hxs : ∀ i c d β, x i ≠ W.yW c d β)
    {r : Fin (nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K)) → κ}
    (hxr : ∀ i j, x i ≠ r j)
    (hW : FeedWires r W.oS W.lab) (hr : W.Outside r)
    {corr : Bits (Fin (nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K))) →
      List (Gate κ)}
    {Gs : Bits κ → Prop} (hc : CorrValid corr W.lab W.oS (Wires.jointQ (twin f)) Gs)
    (hGs : Indep W.Own Gs)
    (corr₁ corr₂ : Fin 3 → Bits (Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)) →
      List (Gate (SW bexp m K L ah al C)))
    (G : Fin 3 → Bits (SW bexp m K L ah al C) → Prop)
    (hc₁ : ∀ d, CorrValid (corr₁ d) (SelLeaf.W false).lab (SelLeaf.W false).port
      (XorLk.Wires.lkQ tab) (G d))
    (hc₂ : ∀ d, CorrValid (corr₂ d) (SelLeaf.W true).lab (SelLeaf.W true).port
      (XorLk.Wires.lkQ tab) (G d))
    (hG : ∀ d, ReadsLC (G d))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E₀ : Matrix (Bits κ) Kc ℂ}
    (hE : ∀ z k, E₀ z k ≠ 0 →
      (W.Clean z ∧ ∀ p, z (W.pI p) = false) ∧ z ∘ r = bzero ∧ Gs z ∧
        f (z ∘ W.lab) (enc (z ∘ x)) = XorLk.Wires.lkF tab (z ∘ b))
    (hA : ∀ z k, E₀ z k ≠ 0 → ∀ d, Good (z ∘ φ d) ∧ G d (z ∘ φ d)) :
    RecordsAre
      (Circ.legal (((((Circ.ofList (Circ.decoder k x (W.pI ∘ enc))).seq
        (((Circ.ofList W.hY).seq (W.circ (Circ.feedWith r W.oS corr))).seq
          (Circ.ofList (Circ.decoder k x (W.pI ∘ enc)).reverse))).seq
        ((call P (corr₁ 0) (corr₂ 0)).map (φ 0))).seq ((call P (corr₁ 1) (corr₂ 1)).map (φ 1))).seq
        ((call P (corr₁ 2) (corr₂ 2)).map (φ 2))))
      (selQ W.lab r (Wires.jointQ (twin f)) * Circ.listOp (Circ.hReg r) * E₀)
      (leafS φ tab Lk 2 * (leafS φ tab Lk 1 * (leafS φ tab Lk 0 * E₀)))
      ((1 : Matrix Kc Kc ℂ) * ((1 : Matrix Kc Kc ℂ) * ((1 : Matrix Kc Kc ℂ) * 1)))
      (teleWeights (nS q 2 (LeafCall.wd ah al K) + (LeafCall.wd ah al K + LeafCall.wd ah al K) +
        (LeafCall.wd ah al K + LeafCall.wd ah al K) +
        (LeafCall.wd ah al K + LeafCall.wd ah al K))) :=
  RecordsAre.legal_iff.2 (decoded_three_calls hP W f tab b φ hφ hlab hres₀ hres₁ hslot hdata hφI
    enc x hxI hxs hxr hW hr hc hGs corr₁ corr₂ G hc₁ hc₂ hG hE hA)

end Decoded

end Supply

end Graded
