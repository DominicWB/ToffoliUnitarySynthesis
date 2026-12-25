import GradedSynthesis.Phys.Compose
import GradedSynthesis.Semantics.SelTeleport

/-!
# Label functions, resource-free steps and selection algebra

Levels that call a lower level (amplifiers, linear combinations) interleave the calls with
*resource-free steps*: signal reflections, Hadamards and phases that depend on the label. This
file provides

* algebra of selections `selOpG` on arbitrary label wires: diagonal selections
  (`selOpG_mono`), constant selections (`selOpG_const`), transport along maps of the selected
  wires (`liftOp_sumMap_selOpG`) and currying of a label `A ⊕ B` (`liftOp_sumAssoc_selOpG`);
* composition of a consumer with a resource-free step before it (`Transfers.pre_res`) or after
  it (`Transfers.post_res`), and gate lists acting on persistent wires only
  (`transfers_persistent`);
* **label gadgets**: for a Boolean function `f` of the label wires `lab`, the one-hot decoder of
  the label (`2^{|Lw|} - 1` Toffolis), a parity load of `f` into a clean wire `t`, a phase, and
  uncomputation. `phase_transfers`: the label phase `Σ_x (-1)^{f x} |x⟩⟨x| ⊗ 1`;
  `ctrl_transfers`: the label-controlled phase gate `Z`, `S` or `S†` on a persistent wire `w`
  (`t ∧ w` is computed into a second clean wire `q` by one Toffoli). Both act on clean ancillas
  `Tmp Lw = Bits (Fin |Lw|) ⊕ Fin 2` and cost at most `2·2^{|Lw|}` Toffolis.
-/

open Matrix

namespace Graded

/-! ### Agreement off sum maps -/

section Agree

variable {A B R : Type*}

lemma agreeOff_sumMap_iff {R' : Type*} {g : R → R'} (z z' : Bits (A ⊕ R')) :
    AgreeOff (Sum.map id g : A ⊕ R → A ⊕ R') z z' ↔ AgreeOff g (z ∘ Sum.inr) (z' ∘ Sum.inr) := by
  constructor
  · intro h r hr
    apply h (Sum.inr r)
    rintro ⟨q, hq⟩
    rcases q with a | q
    · cases hq
    · exact hr ⟨q, Sum.inr_injective hq⟩
  · intro h k hk
    rcases k with a | r
    · exact absurd ⟨Sum.inl a, rfl⟩ hk
    · exact h r (fun ⟨q, hq⟩ => hk ⟨Sum.inr q, by simp [hq]⟩)

lemma agreeOff_equiv {ι κ : Type*} (e : ι ≃ κ) (z z' : Bits κ) : AgreeOff e z z' :=
  fun k hk => absurd ⟨e.symm k, e.apply_symm_apply k⟩ hk

end Agree

/-! ### Selection algebra -/

section SelAlg

variable {Lw : Type*} [Fintype Lw] [DecidableEq Lw] {R : Type*} [Fintype R] [DecidableEq R]

/-- A selection of diagonal operators is diagonal. -/
lemma selOpG_mono (θ : Bits Lw → Bits R → ℂ) :
    selOpG (fun x => (mono id (θ x) : Op R)) =
      mono id (fun z => θ (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
  ext z z'
  simp only [selOpG, Matrix.of_apply, mono_apply, id_eq]
  by_cases h : z = z'
  · subst h; simp
  · rw [if_neg h]
    by_cases hl : z ∘ Sum.inl = z' ∘ Sum.inl
    · rw [if_pos hl, if_neg]
      intro hr; apply h; funext v; rcases v with a | b
      · exact congrFun hl a
      · exact congrFun hr b
    · rw [if_neg hl]

/-- A constant selection acts on the target wires only. -/
lemma selOpG_const (K : Op R) : selOpG (fun _ : Bits Lw => K) = liftOp Sum.inr K := by
  ext z z'
  rw [liftOp_apply Sum.inr_injective]
  simp only [selOpG, Matrix.of_apply]
  by_cases h : z ∘ Sum.inl = z' ∘ Sum.inl
  · rw [if_pos h, if_pos ((agreeOff_inr_iff z z').2 h)]
  · rw [if_neg h, if_neg (fun h' => h ((agreeOff_inr_iff z z').1 h'))]

/-- Transport of a selection along an injective map of its target wires. -/
lemma liftOp_sumMap_selOpG {R' : Type*} [Fintype R'] [DecidableEq R'] {g : R → R'}
    (hg : Function.Injective g) (N : Bits Lw → Op R) :
    liftOp (Sum.map id g) (selOpG N) = selOpG fun x => liftOp g (N x) := by
  have hF : Function.Injective (Sum.map id g : Lw ⊕ R → Lw ⊕ R') :=
    Sum.map_injective.2 ⟨Function.injective_id, hg⟩
  ext z z'
  rw [liftOp_apply hF]
  simp only [selOpG, Matrix.of_apply]
  rw [liftOp_apply hg]
  have e1 : ∀ y : Bits (Lw ⊕ R'), (y ∘ Sum.map id g) ∘ Sum.inl = y ∘ Sum.inl := fun y => rfl
  have e2 : ∀ y : Bits (Lw ⊕ R'), (y ∘ Sum.map id g) ∘ Sum.inr = (y ∘ Sum.inr) ∘ g :=
    fun y => rfl
  rw [e1, e1, e2, e2]
  by_cases ha : AgreeOff g (z ∘ Sum.inr) (z' ∘ Sum.inr)
  · rw [if_pos ((agreeOff_sumMap_iff z z').2 ha)]
    split_ifs <;> rfl
  · rw [if_neg (fun h => ha ((agreeOff_sumMap_iff z z').1 h))]
    split_ifs <;> rfl

/-- Currying a selection on the label `A ⊕ B`. -/
lemma liftOp_sumAssoc_selOpG {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (N : Bits (A ⊕ B) → Op R) :
    liftOp (Equiv.sumAssoc A B R) (selOpG N) =
      selOpG fun a => (selOpG fun b => N (Sum.elim a b) : Op (B ⊕ R)) := by
  ext z z'
  rw [liftOp_apply (Equiv.injective _), if_pos (agreeOff_equiv _ z z')]
  simp only [selOpG, Matrix.of_apply]
  have e1 : ∀ y : Bits (A ⊕ (B ⊕ R)), (y ∘ Equiv.sumAssoc A B R) ∘ Sum.inl =
      Sum.elim (y ∘ Sum.inl) ((y ∘ Sum.inr) ∘ Sum.inl) := by
    intro y; funext v; rcases v with a | b <;> rfl
  have e2 : ∀ y : Bits (A ⊕ (B ⊕ R)), (y ∘ Equiv.sumAssoc A B R) ∘ Sum.inr =
      (y ∘ Sum.inr) ∘ Sum.inr := fun y => rfl
  rw [e1, e1, e2, e2]
  by_cases h1 : z ∘ Sum.inl = z' ∘ Sum.inl
  · by_cases h2 : (z ∘ Sum.inr) ∘ Sum.inl = (z' ∘ Sum.inr) ∘ Sum.inl
    · rw [if_pos (by rw [h1, h2]), if_pos h1, if_pos h2]
    · rw [if_neg (fun h => h2 (by
        funext b; have := congrFun h (Sum.inr b); simpa using this)), if_pos h1, if_neg h2]
  · rw [if_neg (fun h => h1 (by
      funext a; have := congrFun h (Sum.inl a); simpa using this)), if_neg h1]

/-- A constant diagonal is a scalar. -/
lemma mono_id_const {ι : Type*} [DecidableEq ι] (c : ℂ) :
    (mono id (fun _ => c) : Matrix ι ι ℂ) = c • (1 : Matrix ι ι ℂ) := by
  ext a b
  simp only [mono_apply, id_eq, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

end SelAlg

/-! ### Resource-free steps -/

section Steps

variable {P : Type*} [Fintype P] [DecidableEq P] {Lw : Type*} [Fintype Lw] [DecidableEq Lw]
  {TA TB EvA EvB : Type*} [Fintype TA] [DecidableEq TA] [Fintype TB] [DecidableEq TB]
  [Fintype EvA] [DecidableEq EvA] [Fintype EvB] [DecidableEq EvB]
  {wA : EvA → ℕ} {wB : EvB → ℕ}

/-- A gate list on the persistent wires, with clean ancillas untouched. -/
lemma transfers_persistent {T : Type*} [Fintype T] [DecidableEq T] (gs : List (Gate P)) :
    Transfers (Circ.ofList (gs.map (Gate.map (Sum.inl : P → P ⊕ T)))) (cleanEmb P T)
      (cleanEmb P T) (Circ.listOp gs) := by
  apply transfers_ofList
  rw [Circ.listOp_map Sum.inl_injective, cleanEmb_eq, liftOp_mul_bemb_zeroExt Sum.inl_injective]

/-- **A resource-free step before a consumer.** -/
theorem Transfers.pre_res (lab : Lw → P) (layB : ResLayoutG TB EvB wB)
    (FB : Bits Lw → ∀ b, Matrix (Fin (wB b)) (Fin (wB b)) (ZMod 2))
    {cA : Circ (P ⊕ TA)} {cB : Circ (P ⊕ TB)} {VA VB : Op P}
    (hA : Transfers cA (cleanEmb P TA) (cleanEmb P TA) VA)
    (hVA : ∀ x, labP lab x * VA = VA * labP lab x)
    (hB : Transfers cB (layB.resEmb lab FB) (cleanEmb P TB) VB) :
    Transfers ((cA.map (Sum.map id Sum.inl)).seq (cB.map (Sum.map id Sum.inr)))
      ((layB.mapT (Sum.inr : TB → TA ⊕ TB) Sum.inr_injective).resEmb lab FB)
      (cleanEmb P (TA ⊕ TB)) (VB * VA) :=
  Transfers.seq (Transfers.frame_clean lab layB FB hA hVA) (Transfers.mapT_res lab layB FB hB)

/-- **A resource-free step after a consumer.** No frame is needed: after the consumer every
temporary is clean. -/
theorem Transfers.post_res (lab : Lw → P) (layA : ResLayoutG TA EvA wA)
    (FA : Bits Lw → ∀ a, Matrix (Fin (wA a)) (Fin (wA a)) (ZMod 2))
    {cA : Circ (P ⊕ TA)} {cB : Circ (P ⊕ TB)} {VA VB : Op P}
    (hA : Transfers cA (layA.resEmb lab FA) (cleanEmb P TA) VA)
    (hB : Transfers cB (cleanEmb P TB) (cleanEmb P TB) VB) :
    Transfers ((cA.map (Sum.map id Sum.inl)).seq (cB.map (Sum.map id Sum.inr)))
      ((layA.mapT (Sum.inl : TA → TA ⊕ TB) Sum.inl_injective).resEmb lab FA)
      (cleanEmb P (TA ⊕ TB)) (VB * VA) := by
  have h1 := Transfers.map
    (injective_mapInl : Function.Injective (Sum.map id Sum.inl : P ⊕ TA → P ⊕ (TA ⊕ TB))) hA
  rw [ResLayoutG.cleanEmb_map Sum.inl Sum.inl_injective,
    ← ResLayoutG.resEmb_mapT layA (Sum.inl : TA → TA ⊕ TB) Sum.inl_injective] at h1
  have h2 := Transfers.map
    (injective_mapInr : Function.Injective (Sum.map id Sum.inr : P ⊕ TB → P ⊕ (TA ⊕ TB))) hB
  rw [ResLayoutG.cleanEmb_map Sum.inr Sum.inr_injective] at h2
  exact Transfers.seq h1 h2

/-- Label preservation of products. -/
lemma labP_comm_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (lab : Lw → ι) {A B : Op ι}
    (hA : ∀ x, labP lab x * A = A * labP lab x) (hB : ∀ x, labP lab x * B = B * labP lab x)
    (x : Bits Lw) : labP lab x * (A * B) = (A * B) * labP lab x := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, Matrix.mul_assoc]

/-- Label preservation of diagonal operators. -/
lemma labP_comm_monoId {ι : Type*} [Fintype ι] [DecidableEq ι] (lab : Lw → ι)
    (θ : Bits ι → ℂ) (x : Bits Lw) : labP lab x * mono id θ = mono id θ * labP lab x :=
  labP_comm_mono lab x θ

end Steps

/-! ### Resource inputs that factor through a sub-label -/

/-- **Resource inputs depend only on the selected coefficients.** If the coefficient family read
through the label wires `lab₁` agrees with the one read through `lab₂` on every basis state, the
two resource inputs are equal (e.g. a family on a larger label that factors through a
sub-label). -/
lemma ResLayoutG.resEmb_factor {P T Ev : Type*} [Fintype P] [DecidableEq P] [Fintype T]
    [DecidableEq T] [Fintype Ev] [DecidableEq Ev] {w : Ev → ℕ} (lay : ResLayoutG T Ev w)
    {L₁ L₂ : Type*} (lab₁ : L₁ → P) (lab₂ : L₂ → P)
    (F₁ : Bits L₁ → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    (F₂ : Bits L₂ → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    (h : ∀ y : Bits P, F₁ (y ∘ lab₁) = F₂ (y ∘ lab₂)) :
    lay.resEmb lab₁ F₁ = lay.resEmb lab₂ F₂ := by
  have h' : ∀ z : Bits (P ⊕ T), F₁ (z ∘ Sum.inl ∘ lab₁) = F₂ (z ∘ Sum.inl ∘ lab₂) :=
    fun z => h (z ∘ Sum.inl)
  unfold ResLayoutG.resEmb ResLayoutG.selMod
  simp only [h']

/-! ### Label gadgets -/

namespace LabelFn

variable {P : Type*} [Fintype P] [DecidableEq P] {Lw : Type*} [Fintype Lw] [DecidableEq Lw]

/-- Clean ancillas of a label gadget: one-hot indicators of the label, the load wire `t` and the
product wire `q`. -/
abbrev Tmp (Lw : Type*) [Fintype Lw] := Bits (Fin (Fintype.card Lw)) ⊕ Fin 2

lemma card_Tmp (Lw : Type*) [Fintype Lw] : Fintype.card (Tmp Lw) = 2 ^ Fintype.card Lw + 2 := by
  simp [Tmp]

/-- An enumeration of the label wires. -/
noncomputable def σ (Lw : Type*) [Fintype Lw] [DecidableEq Lw] : Fin (Fintype.card Lw) ≃ Lw :=
  (Fintype.equivFin Lw).symm

/-- Address wires of the decoder. -/
noncomputable def addr (lab : Lw → P) (i : Fin (Fintype.card Lw)) : P ⊕ Tmp Lw :=
  Sum.inl (lab (σ Lw i))

/-- Indicator wires. -/
def ind (P : Type*) (Lw : Type*) [Fintype Lw] (a : Bits (Fin (Fintype.card Lw))) : P ⊕ Tmp Lw :=
  Sum.inr (Sum.inl a)

/-- The load wire. -/
def tW (P : Type*) (Lw : Type*) [Fintype Lw] : P ⊕ Tmp Lw := Sum.inr (Sum.inr 0)

/-- The product wire. -/
def qW (P : Type*) (Lw : Type*) [Fintype Lw] : P ⊕ Tmp Lw := Sum.inr (Sum.inr 1)

/-- The label function on decoder addresses. -/
noncomputable def fA (f : Bits Lw → Bool) (a : Bits (Fin (Fintype.card Lw))) : Bool :=
  f (a ∘ (σ Lw).symm)

lemma ind_injective : Function.Injective (ind P Lw) := by
  intro a b h; simpa [ind] using h

lemma addr_ne_ind (lab : Lw → P) (i : Fin (Fintype.card Lw)) (a : Bits (Fin (Fintype.card Lw))) :
    addr lab i ≠ ind P Lw a := by simp [addr, ind]

lemma ind_ne_tW (a : Bits (Fin (Fintype.card Lw))) : ind P Lw a ≠ tW P Lw := by simp [ind, tW]

lemma ind_ne_qW (a : Bits (Fin (Fintype.card Lw))) : ind P Lw a ≠ qW P Lw := by simp [ind, qW]

lemma tW_ne_qW : tW P Lw ≠ qW P Lw := by simp [tW, qW]

/-- Decoder and parity load of `f` into the load wire. -/
noncomputable def fwd0 (lab : Lw → P) (f : Bits Lw → Bool) : List (Gate (P ⊕ Tmp Lw)) :=
  Circ.decoder (Fintype.card Lw) (addr lab) (ind P Lw) ++
    Circ.parityLoad (ind P Lw) (fA f) (tW P Lw)

/-- `fwd0`, then `q ^= t ∧ w`. -/
noncomputable def fwdC (lab : Lw → P) (f : Bits Lw → Bool) (w : P) : List (Gate (P ⊕ Tmp Lw)) :=
  fwd0 lab f ++ [Gate.toffoli (tW P Lw) (Sum.inl w) (qW P Lw)]

/-- The phase gates available for label control. -/
inductive Kind
  | z
  | s
  | sdg

/-- The gate of a kind. -/
def Kind.gate {ι : Type*} : Kind → ι → Gate ι
  | .z => Gate.z
  | .s => Gate.s
  | .sdg => Gate.sdg

/-- The phase of a kind on `|1⟩`. -/
noncomputable def Kind.ω : Kind → ℂ
  | .z => -1
  | .s => Complex.I
  | .sdg => -Complex.I

/-- **The label phase gadget**: `(-1)^{f(x)}`. -/
noncomputable def phaseGates (lab : Lw → P) (f : Bits Lw → Bool) : List (Gate (P ⊕ Tmp Lw)) :=
  fwd0 lab f ++ [Gate.z (tW P Lw)] ++ (fwd0 lab f).reverse

/-- **The label-controlled phase gadget**: the phase gate of kind `k` on the persistent wire
`w`, applied iff `f(x)`. -/
noncomputable def ctrlGates (lab : Lw → P) (f : Bits Lw → Bool) (w : P) (k : Kind) :
    List (Gate (P ⊕ Tmp Lw)) :=
  fwdC lab f w ++ [k.gate (qW P Lw)] ++ (fwdC lab f w).reverse

/-- The logical label phase. -/
noncomputable def phaseOp (lab : Lw → P) (f : Bits Lw → Bool) : Op P :=
  mono id fun y => if f (y ∘ lab) then -1 else 1

/-- The logical label-controlled phase `ω` on the wire `w`. -/
noncomputable def ctrlOp (lab : Lw → P) (f : Bits Lw → Bool) (w : P) (ω : ℂ) : Op P :=
  mono id fun y => if (f (y ∘ lab) && y w) then ω else 1

/-! #### Classical and diagonal parts -/

lemma fwd0_classical (lab : Lw → P) (f : Bits Lw → Bool) :
    ∀ g ∈ fwd0 lab f, Circ.Classical g := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact Circ.decoder_classical _ _ _ g hg
  · exact Circ.parityLoad_classical _ _ _ g hg

lemma fwdC_classical (lab : Lw → P) (f : Bits Lw → Bool) (w : P) :
    ∀ g ∈ fwdC lab f w, Circ.Classical g := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact fwd0_classical lab f g hg
  · simp only [List.mem_singleton] at hg; subst hg; trivial

lemma diag_z (i : P ⊕ Tmp Lw) : Circ.Diag [Gate.z i] := by
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ⟨rfl, rfl⟩

lemma diag_kind (k : Kind) (i : P ⊕ Tmp Lw) : Circ.Diag [k.gate i] := by
  intro g hg; simp only [List.mem_singleton] at hg; subst hg
  cases k <;> exact ⟨rfl, rfl⟩

lemma listPh_kind (k : Kind) (i : P ⊕ Tmp Lw) (y : Bits (P ⊕ Tmp Lw)) :
    Circ.listPh [k.gate i] y = if y i then k.ω else 1 := by
  cases k <;> simp [Circ.listPh, Kind.gate, Kind.ω, Gate.ph, phaseOn]

/-! #### The computed values -/

/-- The clean input. -/
abbrev clean (y : Bits P) : Bits (P ⊕ Tmp Lw) := Sum.elim y fun _ => false

lemma addr_comp_symm (lab : Lw → P) (y : Bits P) :
    ((clean (Lw := Lw) y) ∘ addr lab) ∘ (σ Lw).symm = y ∘ lab := by
  funext l
  simp [addr, clean]

/-- After the decoder and the parity load: the load wire holds `f(x)`, the persistent wires and
the product wire are unchanged. -/
lemma fwd0_apply (lab : Lw → P) (f : Bits Lw → Bool) (y : Bits P) :
    Circ.listFn (fwd0 lab f) (clean y) (tW P Lw) = f (y ∘ lab) ∧
      Circ.listFn (fwd0 lab f) (clean y) (qW P Lw) = false ∧
      ∀ v : P, Circ.listFn (fwd0 lab f) (clean y) (Sum.inl v) = y v := by
  set z0 : Bits (P ⊕ Tmp Lw) := clean y with hz0
  obtain ⟨hd1, hd2⟩ := Circ.listFn_decoder (Fintype.card Lw) (addr lab) (ind P Lw) ind_injective
    (addr_ne_ind lab) z0 (fun a => rfl)
  set z1 := Circ.listFn (Circ.decoder (Fintype.card Lw) (addr lab) (ind P Lw)) z0 with hz1
  have hz1a : z1 ∘ addr lab = z0 ∘ addr lab := by
    funext i
    exact hd2 _ (fun a h => addr_ne_ind lab i a h.symm)
  have hgood : ∀ a, z1 (ind P Lw a) = decide (z1 ∘ addr lab = a) := by
    intro a; rw [hd1, hz1a]
  have hpl := Circ.listFn_parityLoad (addr lab) (ind P Lw) (fA f) (tW P Lw) ind_ne_tW z1 hgood
  have ht1 : z1 (tW P Lw) = false := by
    rw [hd2 _ (fun a => ind_ne_tW a)]; rfl
  have hq1 : z1 (qW P Lw) = false := by
    rw [hd2 _ (fun a => ind_ne_qW a)]; rfl
  have hv1 : ∀ v : P, z1 (Sum.inl v) = y v := by
    intro v; rw [hd2 _ (fun a h => by simp [ind] at h)]; rfl
  unfold fwd0
  rw [Circ.listFn_append, Function.comp_apply, ← hz1, hpl]
  refine ⟨?_, ?_, fun v => ?_⟩
  · rw [Function.update_self, ht1, Bool.false_xor, hz1a, fA, addr_comp_symm]
  · rw [Function.update_of_ne tW_ne_qW.symm, hq1]
  · rw [Function.update_of_ne (by simp [tW]), hv1]

lemma fwdC_apply_q (lab : Lw → P) (f : Bits Lw → Bool) (w : P) (y : Bits P) :
    Circ.listFn (fwdC lab f w) (clean y) (qW P Lw) = (f (y ∘ lab) && y w) := by
  obtain ⟨ht, hq, hv⟩ := fwd0_apply lab f y
  unfold fwdC
  rw [Circ.listFn_append, Function.comp_apply]
  set z2 := Circ.listFn (fwd0 lab f) (clean y)
  simp only [Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn, tofFun]
  rw [if_neg (by rintro (h | h); exact tW_ne_qW h; simp [qW] at h), Function.update_self, hq, ht,
    hv, Bool.false_xor]

/-! #### The gadgets -/

/-- **Label phase.** -/
theorem phase_transfers (lab : Lw → P) (f : Bits Lw → Bool) :
    Transfers (Circ.ofList (phaseGates lab f)) (cleanEmb P (Tmp Lw)) (cleanEmb P (Tmp Lw))
      (phaseOp lab f) := by
  apply transfers_ofList
  unfold phaseGates
  rw [Circ.listOp_compute_phase_uncompute _ _ (fwd0_classical lab f) (diag_z _)]
  unfold cleanEmb
  rw [mono_id_mul_bemb]
  congr 1
  unfold phaseOp
  congr 1
  funext y
  simp only [Function.comp_apply, Circ.listPh, Gate.ph, one_mul, phaseOn]
  rw [(fwd0_apply lab f y).1]

/-- **Label-controlled phase gate** of kind `k` on the persistent wire `w`. -/
theorem ctrl_transfers (lab : Lw → P) (f : Bits Lw → Bool) (w : P) (k : Kind) :
    Transfers (Circ.ofList (ctrlGates lab f w k)) (cleanEmb P (Tmp Lw)) (cleanEmb P (Tmp Lw))
      (ctrlOp lab f w k.ω) := by
  apply transfers_ofList
  unfold ctrlGates
  rw [Circ.listOp_compute_phase_uncompute _ _ (fwdC_classical lab f w) (diag_kind k _)]
  unfold cleanEmb
  rw [mono_id_mul_bemb]
  congr 1
  unfold ctrlOp
  congr 1
  funext y
  rw [Function.comp_apply, listPh_kind, fwdC_apply_q]

/-! #### Costs -/

lemma sum_cost_reverse {ι : Type*} (gs : List (Gate ι)) :
    (gs.reverse.map Gate.cost).sum = (gs.map Gate.cost).sum := by
  rw [List.map_reverse, List.sum_reverse]

lemma cost_fwd0 (lab : Lw → P) (f : Bits Lw → Bool) :
    ((fwd0 lab f).map Gate.cost).sum = 2 ^ Fintype.card Lw - 1 := by
  unfold fwd0
  rw [List.map_append, List.sum_append, Circ.cost_decoder, Circ.cost_parityLoad, add_zero]

lemma cost_fwdC (lab : Lw → P) (f : Bits Lw → Bool) (w : P) :
    ((fwdC lab f w).map Gate.cost).sum = 2 ^ Fintype.card Lw := by
  unfold fwdC
  rw [List.map_append, List.sum_append, cost_fwd0]
  have : 1 ≤ 2 ^ Fintype.card Lw := Nat.one_le_two_pow
  simp [Gate.cost]
  omega

lemma tcount_phase (lab : Lw → P) (f : Bits Lw → Bool) :
    (Circ.ofList (phaseGates lab f)).tcount ≤ 2 * 2 ^ Fintype.card Lw := by
  rw [Circ.tcount_ofList]
  unfold phaseGates
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, sum_cost_reverse,
    cost_fwd0]
  simp [Gate.cost]
  omega

lemma tcount_ctrl (lab : Lw → P) (f : Bits Lw → Bool) (w : P) (k : Kind) :
    (Circ.ofList (ctrlGates lab f w k)).tcount ≤ 2 * 2 ^ Fintype.card Lw := by
  rw [Circ.tcount_ofList]
  unfold ctrlGates
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, sum_cost_reverse,
    cost_fwdC]
  cases k <;> simp [Kind.gate, Gate.cost] <;> omega

/-! #### Label preservation and selection form -/

lemma phaseOp_labP {ι : Type*} [Fintype ι] [DecidableEq ι] (lab : Lw → ι) (f : Bits Lw → Bool)
    {Lw' : Type*} [Fintype Lw'] [DecidableEq Lw'] (lab' : Lw' → ι) (x : Bits Lw') :
    labP lab' x * phaseOp lab f = phaseOp lab f * labP lab' x :=
  labP_comm_mono lab' x _

lemma ctrlOp_labP {ι : Type*} [Fintype ι] [DecidableEq ι] (lab : Lw → ι) (f : Bits Lw → Bool)
    (w : ι) (ω : ℂ) {Lw' : Type*} [Fintype Lw'] [DecidableEq Lw'] (lab' : Lw' → ι)
    (x : Bits Lw') :
    labP lab' x * ctrlOp lab f w ω = ctrlOp lab f w ω * labP lab' x :=
  labP_comm_mono lab' x _

/-- The label phase as a selection (label wires first). -/
lemma phaseOp_inl {R : Type*} [Fintype R] [DecidableEq R] (f : Bits Lw → Bool) :
    phaseOp (Sum.inl : Lw → Lw ⊕ R) f =
      selOpG fun x => ((if f x then -1 else 1 : ℂ) • (1 : Op R)) := by
  have h : ∀ x : Bits Lw, ((if f x then -1 else 1 : ℂ) • (1 : Op R)) =
      mono id (fun _ => if f x then -1 else 1) := fun x => (mono_id_const _).symm
  simp only [h]
  rw [selOpG_mono]
  rfl

end LabelFn

end Graded
