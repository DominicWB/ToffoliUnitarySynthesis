import GradedSynthesis.Level.ELayer

/-!
# The combined indicators of an interval (Section 7.5)

For an interval of table reads under an external label split into a row `i` and a column `j`,
the row indicators `R a = [i = a]` are retained, the internal label `y` is decoded into its
one-hot indicators `e b = [y = b]`, and each internal indicator is combined with each row
indicator by one Toffoli gate:

`g (a, b) = R a ∧ e b = [i = a][y = b]`  (the bits `g_{ab}` of Eq. (221)).

* `Ext.gLayer`, `Ext.gPrep`: the Toffoli layer, and the decoder followed by it.
* `Ext.listFn_gPrep`: on clean internal and combined indicators the circuit writes `e` and `g`
  and changes nothing else; `Ext.listFn_gPrep_row`: with correct row indicators,
  `g (a, b) = [i = a][y = b]`.
* `Ext.gPrep_classical`, `Ext.elem_gPrep`, `Ext.tofCount_gPrep`, `Ext.opCount_gPrep`: classical
  and elementary, with `2^{L_i} − 1 + 2^{L_r} 2^{L_i}` Toffoli gates and
  `2^{L_i + 1} − 1 + 2^{L_r} 2^{L_i}` gates; `Ext.frame_gPrep`, `Ext.listFn_gPrep_reverse`: the
  wires it touches, and the erasure by the reversed list.
-/

open Matrix

namespace Graded

namespace Ext

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Lr Li : ℕ}

/-- The Toffoli gates forming the combined indicators `g (a, b) = R a ∧ e b`. -/
noncomputable def gLayer (R : Bits (Fin Lr) → ι) (e : Bits (Fin Li) → ι)
    (g : Bits (Fin Lr) × Bits (Fin Li) → ι) : List (Gate ι) :=
  tofList (univL (Bits (Fin Lr) × Bits (Fin Li))) (fun p => R p.1) (fun p => e p.2) g

/-- **Preparation of the combined indicators**: decode the internal label `yi` into the one-hot
indicators `e`, then form `g (a, b) = R a ∧ e b`. -/
noncomputable def gPrep (yi : Fin Li → ι) (R : Bits (Fin Lr) → ι) (e : Bits (Fin Li) → ι)
    (g : Bits (Fin Lr) × Bits (Fin Li) → ι) : List (Gate ι) :=
  Circ.decoder Li yi e ++ gLayer R e g

/-- Wire assumptions for `gPrep`: injective internal and combined indicators, disjoint from each
other, from the internal label and from the row indicators. -/
structure PrepOK (yi : Fin Li → ι) (R : Bits (Fin Lr) → ι) (e : Bits (Fin Li) → ι)
    (g : Bits (Fin Lr) × Bits (Fin Li) → ι) : Prop where
  e_inj : Function.Injective e
  g_inj : Function.Injective g
  yi_e : ∀ i b, yi i ≠ e b
  R_e : ∀ a b, R a ≠ e b
  R_g : ∀ a p, R a ≠ g p
  e_g : ∀ b p, e b ≠ g p

section Spec

variable {yi : Fin Li → ι} {R : Bits (Fin Lr) → ι} {e : Bits (Fin Li) → ι}
  {g : Bits (Fin Lr) × Bits (Fin Li) → ι}

/-- **The combined indicators.** On clean internal and combined indicators, `gPrep` writes
`e b = [y = b]` and `g (a, b) = R a ∧ [y = b]` for the internal label `y`, and changes no other
wire. -/
theorem listFn_gPrep (h : PrepOK yi R e g) (z : Bits ι) (he : ∀ b, z (e b) = false)
    (hg : ∀ p, z (g p) = false) :
    (∀ b, Circ.listFn (gPrep yi R e g) z (e b) = decide (z ∘ yi = b)) ∧
      (∀ a b, Circ.listFn (gPrep yi R e g) z (g (a, b)) = (z (R a) && decide (z ∘ yi = b))) ∧
      ∀ v, (∀ b, e b ≠ v) → (∀ p, g p ≠ v) → Circ.listFn (gPrep yi R e g) z v = z v := by
  obtain ⟨d1, d2⟩ := Circ.listFn_decoder Li yi e h.e_inj h.yi_e z he
  set z₁ := Circ.listFn (Circ.decoder Li yi e) z with hz₁
  have hc : ∀ p ∈ univL (Bits (Fin Lr) × Bits (Fin Li)),
      ∀ q ∈ univL (Bits (Fin Lr) × Bits (Fin Li)), R p.1 ≠ g q ∧ e p.2 ≠ g q :=
    fun p _ q _ => ⟨h.R_g _ _, h.e_g _ _⟩
  have hlay := listFn_tofList (univL (Bits (Fin Lr) × Bits (Fin Li))) (fun p => R p.1)
    (fun p => e p.2) g hc z₁
  have hoff : ∀ v, (∀ p, g p ≠ v) → Circ.listFn (gLayer R e g) z₁ v = z₁ v := fun v hv =>
    listFn_tofList_of_not _ _ _ _ hc z₁ v fun p _ => hv p
  have hfn : Circ.listFn (gPrep yi R e g) z = Circ.listFn (gLayer R e g) z₁ := by
    rw [gPrep, Circ.listFn_append]
    rfl
  refine ⟨fun b => ?_, fun a b => ?_, fun v hve hvg => ?_⟩
  · rw [hfn, hoff _ fun p hp => h.e_g b p hp.symm, d1]
  · rw [hfn]
    change Circ.listFn (tofList _ _ _ _) z₁ (g (a, b)) = _
    rw [hlay, lxor_single (nodup_univL _) (mem_univL (a, b))]
    · simp only [decide_true, Bool.true_and]
      rw [d2 _ fun b' hb' => h.e_g b' (a, b) hb', hg, Bool.false_xor, d1,
        d2 _ fun b' hb' => h.R_e a b' hb'.symm]
    · intro p _ hp
      simp [h.g_inj.ne hp]
  · rw [hfn, hoff v hvg, d2 v hve]

/-- **The combined indicators with correct row indicators**: if `R a = [i = a]` for the row bits
`yr`, then `gPrep` writes `g (a, b) = [i = a][y = b]`. -/
theorem listFn_gPrep_row (h : PrepOK yi R e g) {yr : Fin Lr → ι} (z : Bits ι)
    (he : ∀ b, z (e b) = false) (hg : ∀ p, z (g p) = false)
    (hR : ∀ a, z (R a) = decide (z ∘ yr = a)) (a : Bits (Fin Lr)) (b : Bits (Fin Li)) :
    Circ.listFn (gPrep yi R e g) z (g (a, b)) = (decide (z ∘ yr = a) && decide (z ∘ yi = b)) := by
  rw [(listFn_gPrep h z he hg).2.1 a b, hR a]

end Spec

/-! ### Resources -/

section Count

variable (yi : Fin Li → ι) (R : Bits (Fin Lr) → ι) (e : Bits (Fin Li) → ι)
  (g : Bits (Fin Lr) × Bits (Fin Li) → ι)

omit [Fintype ι] [DecidableEq ι] in
lemma card_pair : Fintype.card (Bits (Fin Lr) × Bits (Fin Li)) = 2 ^ Lr * 2 ^ Li := by
  simp [Fintype.card_prod]

lemma gPrep_classical : ∀ x ∈ gPrep yi R e g, Circ.Classical x := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact Circ.decoder_classical _ _ _ x hx
  · exact tofList_classical _ _ _ _ x hx

omit [Fintype ι] [DecidableEq ι] in
lemma elem_gPrep (h : PrepOK yi R e g) : (Circ.ofList (gPrep yi R e g)).Elem := by
  apply Circ.elem_ofList
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact elem_decoder Li yi e h.e_inj h.yi_e x hx
  · exact elem_tofList _ _ _ _ (fun p _ => ⟨h.R_e _ _, h.R_g _ _, h.e_g _ _⟩) x hx

lemma tofCount_gPrep :
    (Circ.ofList (gPrep yi R e g)).tofCount = (2 ^ Li - 1) + 2 ^ Lr * 2 ^ Li := by
  rw [Circ.tofCount_ofList, gPrep, List.map_append, List.sum_append, XorLk.tof_decoder, gLayer,
    tof_tofList, length_univL, card_pair]

lemma opCount_gPrep :
    (Circ.ofList (gPrep yi R e g)).opCount = (2 ^ (Li + 1) - 1) + 2 ^ Lr * 2 ^ Li := by
  rw [Circ.opCount_ofList, gPrep, List.length_append, XorLk.length_decoder, gLayer,
    length_tofList, length_univL, card_pair]

/-- The preparation acts only on the internal label, the row indicators, the internal indicators
and the combined indicators. -/
lemma frame_gPrep : Circ.Frame (gPrep yi R e g) fun v =>
    (∃ i, yi i = v) ∨ (∃ a, R a = v) ∨ (∃ b, e b = v) ∨ ∃ p, g p = v := by
  refine Circ.Frame.append ?_ ?_
  · exact (Circ.decoder_frame Li yi e).mono fun v hv => by
      rcases hv with hv | hv
      · exact Or.inl hv
      · exact Or.inr (Or.inr (Or.inl hv))
  · exact frame_tofList _ _ _ _ _ fun p _ =>
      ⟨Or.inr (Or.inl ⟨_, rfl⟩), Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))⟩

/-- The reversed preparation erases the indicators it wrote. -/
lemma listFn_gPrep_reverse (z : Bits ι) :
    Circ.listFn (gPrep yi R e g).reverse (Circ.listFn (gPrep yi R e g) z) = z :=
  Circ.listFn_reverse_apply _ z

end Count

end Ext

end Graded
