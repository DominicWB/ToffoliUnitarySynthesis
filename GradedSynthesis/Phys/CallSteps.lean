import GradedSynthesis.Phys.CallCode

/-!
# The coded child call: gate lists and their specifications

Gate lists of the coded child call (all on `CodedCall.Wire`):

* `gInd` (classical): copy of the slot label `y` into the selection register `ycp`, one-hot
  decoders of the decoded part `(x, y)` (indicators `te`) and of the undecoded part `z`
  (indicators `tz`) of the joint label, one-hot decoder of `ycp` (indicators
  `ey`), parity loads of the group indicators `ind a = [group (alt y) = a]` from `ey`;
* `gCons`: Bell pairs of the child's resources (the decoder's destination pairs);
* `gEnc`: Bell pairs of the encoded resources of one group.

`sInd_spec`: on a clean input, `gInd` produces the indicator state `IndGood`. Supports of the
later stages (`PredY`, `PredZ`) and the two phase identities: the bank phase equals the
decoder's encoded-module phase (`selPhase_eq_encSum`), and the decoded destination phase equals
the child's selected resource phase (`destSum_eq_consPh`).
-/

open Matrix

namespace Graded

namespace Call

namespace CodedCall

variable {C : LevelImpl} {hT : C.Triple} (G : CodedCall C hT)

/-! ### Classes of registers -/

@[simp] lemma wcls_wB (b : G.BT) : G.wcls (G.wB b) = b.cls := rfl
@[simp] lemma wcls_wX (x : G.XT) : G.wcls (G.wX x) = x.cls := rfl
@[simp] lemma wcls_wC (t : G.Tc) : G.wcls (G.wC t) = .tc := rfl
@[simp] lemma wcls_inl (p : G.Pers) : G.wcls (.inl p) = .pers := rfl
@[simp] lemma wcls_labXY (i : Fin (G.nZ + G.nH)) : G.wcls (G.labXY i) = .pers := rfl
@[simp] lemma wcls_labY (i : Fin (Fintype.card G.Ly)) : G.wcls (G.labY i) = .pers := rfl
@[simp] lemma wcls_ycpR (i : Fin (Fintype.card G.Ly)) : G.wcls (G.ycpR i) = .ycp := rfl
@[simp] lemma wcls_teR (a : Bits (Fin G.nH)) : G.wcls (G.teR a) = .te := rfl
@[simp] lemma wcls_tzR (c : Bits (Fin G.nZ)) : G.wcls (G.tzR c) = .tz := rfl
@[simp] lemma wcls_scR : G.wcls G.scR = .sc := rfl
@[simp] lemma wcls_eyR (a : Bits (Fin (Fintype.card G.Ly))) : G.wcls (G.eyR a) = .ey := rfl
@[simp] lemma wcls_indR (a : Fin (nGrp G.M G.q)) : G.wcls (G.indR a) = .ind := rfl
@[simp] lemma wcls_ptW : G.wcls G.ptW = .pt := rfl
@[simp] lemma wcls_rP (i : Fin (G.R * G.qt + G.R * G.qt)) : G.wcls (G.rP i) = .pR := rfl
@[simp] lemma wcls_oP (i : Fin (G.R * G.qt + G.R * G.qt)) : G.wcls (G.oP i) = .pO := rfl

lemma ne_of_wcls {v v' : G.Wire} (h : G.wcls v ≠ G.wcls v') : v ≠ v' :=
  fun h' => h (congrArg G.wcls h')

lemma wcls_fB (b : Bank.BatchW (encH hT G.q) (encW hT G.q) (nGrp G.M G.q) G.R G.qt G.h
    (Nat.clog 2 G.R) G.ng) :
    G.wcls (G.fB b) = .ro ∨ G.wcls (G.fB b) = .ind ∨ G.wcls (G.fB b) = .bk := by
  cases b <;> simp [fB, BankTW.cls, XW.cls]

lemma wcls_bankReg (i : Fin (G.R * G.qt + G.R * G.qt)) :
    G.wcls (Bank.BatchW.bankReg G.fB i) = .bk := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Bank.BatchW.bankReg, Fin.append_left, Function.comp_apply, Bank.BatchW.bankL, fB,
      wcls_wB, BankTW.cls]
  · simp only [Bank.BatchW.bankReg, Fin.append_right, Function.comp_apply, Bank.BatchW.bankR, fB,
      wcls_wB, BankTW.cls]

lemma labXY_injective : Function.Injective G.labXY :=
  fun i j h => G.labP_injective (Sum.inl_injective h)
lemma labY_injective : Function.Injective G.labY := by
  intro i j h; simpa [labY] using h
lemma ycpR_injective : Function.Injective G.ycpR := by
  intro i j h; simpa [ycpR, wX] using h
lemma teR_injective : Function.Injective G.teR := by
  intro i j h; simpa [teR, wB] using h
lemma tzR_injective : Function.Injective G.tzR := by
  intro i j h; simpa [tzR, wB] using h
lemma eyR_injective : Function.Injective G.eyR := by
  intro i j h; simpa [eyR, wB] using h
lemma indR_injective : Function.Injective G.indR := by
  intro i j h; simpa [indR, wB] using h
lemma rP_injective : Function.Injective G.rP := by
  intro i j h; simpa [rP, wB] using h
lemma oP_injective : Function.Injective G.oP := by
  intro i j h; simpa [oP, wB] using h

/-! ### Gate lists -/

/-- Copy of the slot label into the selection register. -/
noncomputable def gCopy : List (Gate G.Wire) := Circ.cxReg G.labY G.ycpR

/-- One-hot indicators of the two parts of the joint label (the decoded part `(x, y)` and the
undecoded part `z`, separately). -/
noncomputable def gDecXY : List (Gate G.Wire) :=
  Circ.decoder _ (G.labXY ∘ Fin.natAdd G.nZ) G.teR ++
    Circ.decoder _ (G.labXY ∘ Fin.castAdd G.nH) G.tzR

/-- One-hot indicators of the selection register. -/
noncomputable def gDecY : List (Gate G.Wire) := Circ.decoder _ G.ycpR G.eyR

/-- Group indicators, loaded from the selection indicators. -/
noncomputable def gLoad : List (Gate G.Wire) :=
  (List.finRange (nGrp G.M G.q)).flatMap fun a =>
    Circ.parityLoad G.eyR (fun s => decide (grpOf G.hq (G.alt (G.decS s)) = a)) (G.indR a)

/-- All indicator computations (classical). -/
noncomputable def gInd : List (Gate G.Wire) := G.gCopy ++ G.gDecXY ++ G.gDecY ++ G.gLoad

/-- The embedding of the child's consumption wires. -/
abbrev cE : G.Pers ⊕ G.Tc → G.Wire := consEmb G.Pers G.Tc (G.BT ⊕ G.XT)

/-- Bell pairs of the child's resources (the decoder's destination pairs). -/
noncomputable def gCons : List (Gate G.Wire) :=
  (G.lay.bellGates (P := G.Pers)).map (Gate.map G.cE)

/-- Bell pairs of the encoded resources of one group. -/
noncomputable def gEnc : List (Gate G.Wire) :=
  Parity.bellL G.fD (Parity.resList G.q hT.T).reverse

/-- All gates before the parent bank event. -/
noncomputable def gZero : List (Gate G.Wire) := G.gInd ++ (G.gCons ++ G.gEnc)

lemma gInd_classical : ∀ g ∈ G.gInd, Circ.Classical g :=
  classical_append (classical_append (classical_append (Circ.cxReg_classical _ _)
    (classical_append (Circ.decoder_classical _ _ _) (Circ.decoder_classical _ _ _)))
    (Circ.decoder_classical _ _ _))
    (classical_flatMap _ _ fun _ _ => Circ.parityLoad_classical _ _ _)

/-! ### Targets and frames -/

lemma targets_cxReg {ι : Type*} {m : ℕ} (c t : Fin m → ι) :
    ∀ g ∈ Circ.cxReg c t, ∀ v ∈ g.targets, ∃ i, t i = v := by
  intro g hg v hv
  simp only [Circ.cxReg, List.mem_map, List.mem_finRange, true_and] at hg
  obtain ⟨p, ⟨i, rfl⟩, rfl⟩ := hg
  simp only [Circ.cnotOf, Gate.targets, List.mem_singleton] at hv
  exact ⟨i, hv.symm⟩

lemma gInd_targets : ∀ g ∈ G.gInd, ∀ v ∈ g.targets,
    G.wcls v = .ycp ∨ G.wcls v = .te ∨ G.wcls v = .tz ∨ G.wcls v = .ey ∨ G.wcls v = .ind := by
  intro g hg v hv
  simp only [gInd, gDecXY, List.mem_append] at hg
  rcases hg with (((hg | hg | hg) | hg) | hg)
  · obtain ⟨i, rfl⟩ := targets_cxReg _ _ g hg v hv; simp
  · obtain ⟨a, rfl⟩ := Circ.decoder_targets _ _ _ g hg v hv; simp
  · obtain ⟨a, rfl⟩ := Circ.decoder_targets _ _ _ g hg v hv; simp
  · obtain ⟨a, rfl⟩ := Circ.decoder_targets _ _ _ g hg v hv; simp
  · obtain ⟨a, rfl⟩ := targets_loads _ _ _ _ g hg v hv; simp

/-- Wires that are not indicator or copy wires are not changed by `gInd` (nor its reverse). -/
lemma listFn_gInd_other (z : Bits G.Wire) (v : G.Wire) (h1 : G.wcls v ≠ .ycp)
    (h2 : G.wcls v ≠ .te) (h2' : G.wcls v ≠ .tz) (h3 : G.wcls v ≠ .ey) (h4 : G.wcls v ≠ .ind) :
    Circ.listFn G.gInd z v = z v := by
  apply Circ.listFn_apply_of_not_target
  intro g hg hvt
  rcases G.gInd_targets g hg v hvt with h | h | h | h | h <;> contradiction

lemma listFn_gInd_rev_other (z : Bits G.Wire) (v : G.Wire) (h1 : G.wcls v ≠ .ycp)
    (h2 : G.wcls v ≠ .te) (h2' : G.wcls v ≠ .tz) (h3 : G.wcls v ≠ .ey) (h4 : G.wcls v ≠ .ind) :
    Circ.listFn G.gInd.reverse z v = z v := by
  apply Circ.listFn_apply_of_not_target
  intro g hg hvt
  rcases G.gInd_targets g (List.mem_reverse.1 hg) v hvt with h | h | h | h | h <;> contradiction

lemma frame_gInd : Circ.Frame G.gInd (fun v => G.wcls v = .pers ∨ G.wcls v = .ycp ∨
    G.wcls v = .te ∨ G.wcls v = .tz ∨ G.wcls v = .ey ∨ G.wcls v = .ind) := by
  refine Circ.Frame.append (Circ.Frame.append (Circ.Frame.append ?_
    (Circ.Frame.append ?_ ?_)) ?_) ?_
  · refine (Parity.frame_cxReg _ _).mono ?_
    rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> simp
  · refine (Circ.decoder_frame _ _ _).mono ?_
    rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩) <;> simp
  · refine (Circ.decoder_frame _ _ _).mono ?_
    rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩) <;> simp
  · refine (Circ.decoder_frame _ _ _).mono ?_
    rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩) <;> simp
  · refine (frame_loads _ _ _ _).mono ?_
    rintro v (⟨x, rfl⟩ | ⟨a, rfl⟩) <;> simp

lemma frame_bellGates {P T Ev : Type*} [Fintype P] [DecidableEq P] [Fintype T] [DecidableEq T]
    [Fintype Ev] {w : Ev → ℕ} (lay : ResLayoutG T Ev w) :
    Circ.Frame (lay.bellGates (P := P)) (fun v => ∃ t, Sum.inr t = v) := by
  apply Parity.frame_flatMap
  intro e _
  refine Circ.Frame.append ((Parity.frame_hReg _).mono ?_) ((Parity.frame_cxReg _ _).mono ?_)
  · rintro v ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact ⟨_, rfl⟩

lemma frame_gCons : Circ.Frame G.gCons (fun v => G.wcls v = .tc) := by
  refine (Circ.frame_map (frame_bellGates G.lay)).mono ?_
  rintro v ⟨x, ⟨t, rfl⟩, rfl⟩
  rfl

lemma frame_gEnc : Circ.Frame G.gEnc (fun v => G.wcls v = .rr ∨ G.wcls v = .ro) := by
  refine (Parity.frame_bellL _).mono ?_
  rintro v ⟨x, hx, rfl⟩
  cases x with
  | rr c k i => exact Or.inl rfl
  | ro c k i => exact Or.inr rfl
  | _ => exact hx.elim

lemma frame_gConsEnc : Circ.Frame (G.gCons ++ G.gEnc)
    (fun v => G.wcls v = .tc ∨ G.wcls v = .rr ∨ G.wcls v = .ro) :=
  Circ.Frame.append ((G.frame_gCons).mono fun _ h => Or.inl h)
    ((G.frame_gEnc).mono fun _ h => Or.inr h)

lemma frame_bellP : Circ.Frame (Circ.hReg G.rP ++ Circ.cxReg G.rP G.oP)
    (fun v => G.wcls v = .pR ∨ G.wcls v = .pO) := by
  refine Circ.Frame.append ((Parity.frame_hReg _).mono ?_) ((Parity.frame_cxReg _ _).mono ?_)
  · rintro v ⟨i, rfl⟩; simp
  · rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> simp


/-! ### Stages of the indicator computation -/

lemma copy_spec (z : Bits G.Wire) (hz : ∀ i, z (G.ycpR i) = false) :
    (∀ i, Circ.listFn G.gCopy z (G.ycpR i) = z (G.labY i)) ∧
      ∀ v, G.wcls v ≠ .ycp → Circ.listFn G.gCopy z v = z v := by
  have e1 := Circ.listFn_cxReg G.ycpR_injective
    (fun i j => G.ne_of_wcls (by simp) : ∀ i j, G.labY i ≠ G.ycpR j) z
  refine ⟨fun i => ?_, fun v hv => ?_⟩
  · rw [gCopy, e1, regSet_apply_image G.ycpR_injective]
    simp [bxor, hz]
  · rw [gCopy, e1, regSet_apply_of_not_mem]
    rintro ⟨i, rfl⟩
    exact hv rfl

lemma decXY_spec (z : Bits G.Wire) (hz : ∀ a, z (G.teR a) = false)
    (hz' : ∀ c, z (G.tzR c) = false) :
    (∀ a, Circ.listFn G.gDecXY z (G.teR a) = decide (hiB (z ∘ G.labXY) = a)) ∧
    (∀ c, Circ.listFn G.gDecXY z (G.tzR c) = decide (loB (z ∘ G.labXY) = c)) ∧
      ∀ v, G.wcls v ≠ .te → G.wcls v ≠ .tz → Circ.listFn G.gDecXY z v = z v := by
  obtain ⟨h1, h2⟩ := Circ.listFn_decoder _ (G.labXY ∘ Fin.natAdd G.nZ) G.teR G.teR_injective
    (fun i a => G.ne_of_wcls (by simp)) z hz
  set z₁ := Circ.listFn (Circ.decoder _ (G.labXY ∘ Fin.natAdd G.nZ) G.teR) z with hz₁
  have hz₁z : ∀ c, z₁ (G.tzR c) = false := fun c => by
    rw [h2 _ (fun a ha => absurd (congrArg G.wcls ha) (by simp))]; exact hz' c
  obtain ⟨h3, h4⟩ := Circ.listFn_decoder _ (G.labXY ∘ Fin.castAdd G.nH) G.tzR G.tzR_injective
    (fun i a => G.ne_of_wcls (by simp)) z₁ hz₁z
  have hl : z₁ ∘ G.labXY = z ∘ G.labXY :=
    funext fun i => h2 _ (fun a ha => absurd (congrArg G.wcls ha) (by simp))
  simp only [gDecXY, Circ.listFn_append, Function.comp_apply, ← hz₁]
  refine ⟨fun a => ?_, fun c => ?_, fun v hv hv' => ?_⟩
  · rw [h4 _ (fun c hc => absurd (congrArg G.wcls hc) (by simp)), h1]; rfl
  · rw [h3]
    congr 1
    rw [← Function.comp_assoc, hl]
    rfl
  · rw [h4 _ (fun c hc => hv' (by rw [← hc]; rfl)), h2 _ (fun a ha => hv (by rw [← ha]; rfl))]

lemma decY_spec (z : Bits G.Wire) (hz : ∀ a, z (G.eyR a) = false) :
    (∀ a, Circ.listFn G.gDecY z (G.eyR a) = decide (z ∘ G.ycpR = a)) ∧
      ∀ v, G.wcls v ≠ .ey → Circ.listFn G.gDecY z v = z v := by
  obtain ⟨h1, h2⟩ := Circ.listFn_decoder _ G.ycpR G.eyR G.eyR_injective
    (fun i a => G.ne_of_wcls (by simp)) z hz
  exact ⟨h1, fun v hv => h2 v (fun a ha => hv (by rw [← ha]; rfl))⟩

lemma load_spec (z : Bits G.Wire) (hz : ∀ x, z (G.eyR x) = decide (z ∘ G.ycpR = x)) :
    (∀ a, Circ.listFn G.gLoad z (G.indR a) =
      xor (z (G.indR a)) (decide (grpOf G.hq (G.alt (G.decS (z ∘ G.ycpR))) = a))) ∧
      ∀ v, G.wcls v ≠ .ind → Circ.listFn G.gLoad z v = z v := by
  obtain ⟨h1, h2⟩ := listFn_loads G.ycpR G.eyR G.indR
    (fun a s => decide (grpOf G.hq (G.alt (G.decS s)) = a)) G.indR_injective
    (fun x a => G.ne_of_wcls (by simp)) (fun i a => G.ne_of_wcls (by simp))
    (List.finRange _) (List.nodup_finRange _) z hz
  exact ⟨fun a => h1 a (List.mem_finRange a),
    fun v hv => h2 v (fun a _ ha => hv (by rw [← ha]; rfl))⟩

/-! ### The indicator state -/

/-- The indicator state: copy and indicators computed, all other temporaries clean. -/
structure IndGood (z : Bits G.Wire) : Prop where
  ycp : ∀ i, z (G.ycpR i) = z (G.labY i)
  te : ∀ a, z (G.teR a) = decide (hiB (z ∘ G.labXY) = a)
  tz : ∀ c, z (G.tzR c) = decide (loB (z ∘ G.labXY) = c)
  ey : ∀ a, z (G.eyR a) = decide (z ∘ G.ycpR = a)
  ind : ∀ a, z (G.indR a) =
    decide (a = grpOf G.hq (G.alt (z ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr)))
  zero : ∀ v, G.wcls v ≠ .pers → G.wcls v ≠ .ycp → G.wcls v ≠ .te → G.wcls v ≠ .tz →
    G.wcls v ≠ .ey → G.wcls v ≠ .ind → z v = false

/-- The clean input with persistent value `p`. -/
def zc (p : Bits G.Pers) : Bits G.Wire := Sum.elim p fun _ => false

/-- The state after the indicator computation. -/
noncomputable def sInd (p : Bits G.Pers) : Bits G.Wire := Circ.listFn G.gInd (G.zc p)

lemma sInd_eq (p : Bits G.Pers) : G.sInd p = Circ.listFn G.gLoad (Circ.listFn G.gDecY
    (Circ.listFn G.gDecXY (Circ.listFn G.gCopy (G.zc p)))) := by
  simp only [sInd, gInd, Circ.listFn_append, Function.comp_apply]

lemma zc_tmp (p : Bits G.Pers) (v : G.Wire) (hv : G.wcls v ≠ .pers) : G.zc p v = false := by
  rcases v with p' | t
  · exact absurd rfl hv
  · rfl

/-- **The indicator computation** on a clean input. -/
theorem sInd_spec (p : Bits G.Pers) : G.IndGood (G.sInd p) := by
  obtain ⟨z₁, hz₁⟩ : ∃ z, z = Circ.listFn G.gCopy (G.zc p) := ⟨_, rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z, z = Circ.listFn G.gDecXY z₁ := ⟨_, rfl⟩
  obtain ⟨z₃, hz₃⟩ : ∃ z, z = Circ.listFn G.gDecY z₂ := ⟨_, rfl⟩
  obtain ⟨z₄, hz₄⟩ : ∃ z, z = Circ.listFn G.gLoad z₃ := ⟨_, rfl⟩
  have hfin : G.sInd p = z₄ := by rw [G.sInd_eq, ← hz₁, ← hz₂, ← hz₃, ← hz₄]
  have hoth : ∀ v, G.wcls v ≠ .ycp → G.wcls v ≠ .te → G.wcls v ≠ .tz → G.wcls v ≠ .ey →
      G.wcls v ≠ .ind → z₄ v = G.zc p v := fun v h1 h2 h2' h3 h4 => by
    rw [← hfin]; exact G.listFn_gInd_other _ v h1 h2 h2' h3 h4
  rw [hfin]
  have c1 := G.copy_spec (G.zc p) (fun i => rfl)
  rw [← hz₁] at c1
  have c2 := G.decXY_spec z₁ (fun a => by rw [c1.2 _ (by simp)]; rfl)
    (fun a => by rw [c1.2 _ (by simp)]; rfl)
  rw [← hz₂] at c2
  have c3 := G.decY_spec z₂ (fun a => by rw [c2.2.2 _ (by simp) (by simp), c1.2 _ (by simp)]; rfl)
  rw [← hz₃] at c3
  have hy3 : z₃ ∘ G.ycpR = z₂ ∘ G.ycpR := funext fun i => c3.2 _ (by simp)
  have c4 := G.load_spec z₃ (fun x => by rw [c3.1 x, hy3])
  rw [← hz₄] at c4
  have hy4 : ∀ i, z₄ (G.ycpR i) = G.zc p (G.labY i) := fun i => by
    rw [c4.2 _ (by simp), c3.2 _ (by simp), c2.2.2 _ (by simp) (by simp), c1.1]
  have hlab : z₁ ∘ G.labXY = z₄ ∘ G.labXY := by
    funext i
    rw [Function.comp_apply, Function.comp_apply, c1.2 _ (by simp),
      hoth _ (by simp) (by simp) (by simp) (by simp) (by simp)]
  constructor
  · intro i
    rw [hy4, hoth _ (by simp) (by simp) (by simp) (by simp) (by simp)]
  · intro a
    rw [c4.2 _ (by simp), c3.2 _ (by simp), c2.1, hlab]
  · intro c
    rw [c4.2 _ (by simp), c3.2 _ (by simp), c2.2.1, hlab]
  · intro a
    rw [c4.2 _ (by simp), c3.1]
    congr 2
    funext i
    rw [Function.comp_apply, Function.comp_apply, c4.2 _ (by simp), c3.2 _ (by simp)]
  · intro a
    rw [c4.1, c3.2 _ (by simp), c2.2.2 _ (by simp) (by simp), c1.2 _ (by simp)]
    have h0 : G.zc p (G.indR a) = false := rfl
    have hdec : G.decS (z₃ ∘ G.ycpR) = z₄ ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr := by
      have h3 : z₃ ∘ G.ycpR = G.zc p ∘ G.labY := funext fun i => by
        rw [Function.comp_apply, c3.2 _ (by simp), c2.2.2 _ (by simp) (by simp), c1.1]; rfl
      rw [h3, G.decS_labY]
      funext y
      exact (hoth _ (by simp) (by simp) (by simp) (by simp) (by simp)).symm
    rw [h0, Bool.false_xor, hdec]
    exact decide_eq_decide.mpr eq_comm
  · intro v h0 h1 h2 h2' h3 h4
    rw [hoth v h1 h2 h2' h3 h4]
    exact G.zc_tmp p v h0

/-- The indicator computation as an operator on the clean embedding. -/
lemma listOp_gInd_cleanEmb :
    Circ.listOp G.gInd * cleanEmb G.Pers G.Tmp = bemb G.sInd := by
  rw [cleanEmb, listOp_classical_mul_bemb G.gInd_classical]
  rfl

lemma supp_E₁ {z : Bits G.Wire} {p : Bits G.Pers} (h : (bemb G.sInd : Matrix _ _ ℂ) z p ≠ 0) :
    G.IndGood z := by
  rw [bemb_apply] at h
  split_ifs at h with hz
  · rw [hz]; exact G.sInd_spec p
  · exact absurd rfl h

end CodedCall

end Call

end Graded
