import GradedSynthesis.Semantics.Module
import GradedSynthesis.Semantics.Decoder

/-!
# Teleportation through a coherently selected module resource (Section 6.2, selected form)

A preserved label register `lab` selects a binary quadratic module `D_{Q_x}`. With one-hot
indicators of the label available on wires `e`, every correction bit of the exact correction
`C_{Q_x}(u, v)` (Pauli exponents and the scalar sign) is a classical function of `x`; it is
loaded into a clean wire `t` by CNOT parities of the indicators, used as a control and
unloaded. All of this is Clifford. Every record has amplitude `2^{-m}`, independently of the
label: the label is neither revealed nor dephased.
-/

open Matrix

namespace Graded

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m L : ℕ}

/-! ### Teleportation through a general resource operator -/

/-- Teleportation through a resource prepared by any operator `V` commuting with the Bell
measurement records of `(a, r)`. -/
theorem RecordsAre.teleport' {a r o : Fin m → ι} (ha : Function.Injective a)
    (hr : Function.Injective r) (ho : Function.Injective o) (har : ∀ i j, a i ≠ r j)
    (hao : ∀ i j, a i ≠ o j) (hro : ∀ i j, r i ≠ o j)
    {corr : Bits (Fin m) → Bits (Fin m) → List (Gate ι)} {K : Type*} [Fintype K]
    [DecidableEq K] {E : Matrix (Bits ι) K ℂ} (V : Op ι) (hE : zeroProj r o * E = E)
    (hcomm : ∀ u v, bellOp a r u v * V = V * bellOp a r u v)
    (hcorr : ∀ u v, Circ.listOp (corr u v) * V * moveXZ a o u v * E =
      V * moveXZ a o bzero bzero * E) :
    RecordsAre (Circ.teleport a r o corr)
      (V * Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) * E)
      (Circ.listOp (Circ.moveReg o a) * V * moveXZ a o bzero bzero * E) 1
      (teleWeights m) := by
  unfold Circ.teleport Circ.bellMeasure teleWeights
  apply RecordsAre.ofList_seq
  apply RecordsAre.measRegReset ha
  intro v
  apply RecordsAre.measRegReset hr
  intro u
  rw [RecordsAre.ofList_iff]
  have hbell : ∀ X : Matrix (Bits ι) K ℂ, collapse r u * (collapse a v *
      (Circ.listOp (Circ.cxReg a r ++ Circ.hReg a) * X)) = bellOp a r u v * X := by
    intro X
    rw [← bell_record ha hr har u v]; simp only [Matrix.mul_assoc]
  have hcomm' : ∀ X : Matrix (Bits ι) K ℂ,
      bellOp a r u v * (V * X) = V * (bellOp a r u v * X) := by
    intro X; rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  have hprep : bellOp a r u v * (Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) * E) =
      (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) • (moveXZ a o u v * E) := by
    have h := congrArg (· * E) (bellOp_prep ha hr ho har hao hro u v)
    simp only [Matrix.mul_assoc, Matrix.smul_mul, hE] at h
    rw [h, invSqrt2_pow_sq]
  have hcorr' : Circ.listOp (corr u v) * (V * (moveXZ a o u v * E)) =
      V * (moveXZ a o bzero bzero * E) := by
    have h := hcorr u v
    simp only [Matrix.mul_assoc] at h
    exact h
  rw [Circ.listOp_append, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [hbell, hcomm', hprep, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, hcorr']

/-! ### Label projectors -/

/-- The projector onto label value `x`. -/
noncomputable def labProj (lab : Fin L → ι) (x : Bits (Fin L)) : Op ι :=
  mono id fun z => if z ∘ lab = x then 1 else 0

lemma sum_labProj (lab : Fin L → ι) : ∑ x, labProj lab x = 1 := by
  ext z z'
  simp only [Matrix.sum_apply, labProj, mono_apply, id, Matrix.one_apply]
  by_cases h : z' = z
  · subst h
    simp only [if_true]
    rw [Finset.sum_eq_single (z' ∘ lab)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · simp [Ne.symm h, h]

/-- A monomial operator not touching the label commutes with label projectors. -/
lemma labProj_comm_mono (lab : Fin L → ι) (x : Bits (Fin L)) (φ : Bits ι → Bits ι)
    (θ : Bits ι → ℂ) (hφ : ∀ z, φ z ∘ lab = z ∘ lab) :
    labProj lab x * mono φ θ = mono φ θ * labProj lab x := by
  unfold labProj
  rw [mono_mul_mono, mono_mul_mono]
  apply mono_congr
  · intro z; simp only [id, Function.comp_apply, hφ]; ring
  · intro _ _; rfl

/-! ### Parity loads -/

namespace Circ

/-- XOR the table bit `f(x)` into the wire `t`, by CNOTs from the indicators of `x`. -/
def parityLoad (e : Bits (Fin L) → ι) (f : Bits (Fin L) → Bool) (t : ι) : List (Gate ι) :=
  ((allBits L).filter f).map fun a => Gate.cnot (e a) t

lemma parityLoad_classical (e : Bits (Fin L) → ι) (f : Bits (Fin L) → Bool) (t : ι) :
    ∀ g ∈ parityLoad e f t, Classical g := by
  intro g hg
  simp only [parityLoad, List.mem_map] at hg
  obtain ⟨a, _, rfl⟩ := hg
  trivial

lemma cost_parityLoad (e : Bits (Fin L) → ι) (f : Bits (Fin L) → Bool) (t : ι) :
    ((parityLoad e f t).map Gate.cost).sum = 0 := by
  apply List.sum_eq_zero
  intro c hc
  simp only [parityLoad, List.map_map, List.mem_map] at hc
  obtain ⟨a, _, rfl⟩ := hc
  rfl

/-- XOR of the values of a list of wires. -/
def xorList (z : Bits ι) (cs : List ι) : Bool := cs.foldr (fun c acc => xor (z c) acc) false

lemma xorList_congr (z z' : Bits ι) (cs : List ι) (h : ∀ c ∈ cs, z c = z' c) :
    xorList z cs = xorList z' cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [xorList, List.foldr_cons] at ih ⊢
    rw [h c List.mem_cons_self, ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]

/-- CNOTs from wires `cs` (none equal to `t`) into `t`. -/
lemma listFn_cnots_into (cs : List ι) (t : ι) (hcs : ∀ c ∈ cs, c ≠ t) (z : Bits ι) :
    listFn (cs.map fun c => Gate.cnot c t) z = Function.update z t (xor (z t) (xorList z cs)) := by
  induction cs generalizing z with
  | nil => simp [xorList]
  | cons c cs ih =>
    simp only [List.map_cons, listFn_cons, Function.comp_apply]
    have hct : c ≠ t := hcs c List.mem_cons_self
    rw [ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))]
    simp only [Gate.fn, cnotFun, if_neg hct, Function.update_idem, Function.update_self]
    rw [xorList_congr _ z cs (fun c' hc' => Function.update_of_ne
      (hcs c' (List.mem_cons_of_mem _ hc')) _ _)]
    simp only [xorList, List.foldr_cons, Bool.xor_assoc]

lemma xorList_onehot (lab : Fin L → ι) (e : Bits (Fin L) → ι) (z : Bits ι)
    (hz : ∀ a, z (e a) = decide (z ∘ lab = a)) (l : List (Bits (Fin L))) (hl : l.Nodup) :
    xorList z (l.map e) = decide (z ∘ lab ∈ l) := by
  induction l with
  | nil => simp [xorList]
  | cons a l ih =>
    simp only [List.map_cons, xorList, List.foldr_cons] at ih ⊢
    rw [ih (List.nodup_cons.1 hl).2, hz a]
    by_cases h : z ∘ lab = a
    · subst h
      have : z ∘ lab ∉ l := (List.nodup_cons.1 hl).1
      simp [this]
    · simp [h, Ne.symm h]

/-- **Parity load.** With one-hot indicators, the load XORs `f(x)` into `t`. -/
lemma listFn_parityLoad (lab : Fin L → ι) (e : Bits (Fin L) → ι) (f : Bits (Fin L) → Bool)
    (t : ι) (het : ∀ a, e a ≠ t) (z : Bits ι) (hz : ∀ a, z (e a) = decide (z ∘ lab = a)) :
    listFn (parityLoad e f t) z = Function.update z t (xor (z t) (f (z ∘ lab))) := by
  unfold parityLoad
  rw [show (((allBits L).filter f).map fun a => Gate.cnot (e a) t) =
      ((((allBits L).filter f).map e).map fun c => Gate.cnot c t) by simp [List.map_map]]
  rw [listFn_cnots_into _ t (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨a, _, rfl⟩ := hc; exact het a)]
  rw [xorList_onehot lab e z hz _ ((nodup_allBits L).filter f)]
  congr 2
  simp [mem_allBits]

/-- A load–diagonal–unload block. -/
def loadBlock (e : Bits (Fin L) → ι) (f : Bits (Fin L) → Bool) (t : ι) (mid : List (Gate ι)) :
    List (Gate ι) :=
  parityLoad e f t ++ mid ++ (parityLoad e f t).reverse

lemma listOp_loadBlock (e : Bits (Fin L) → ι) (f : Bits (Fin L) → Bool) (t : ι)
    {mid : List (Gate ι)} (hmid : Diag mid) :
    listOp (loadBlock e f t mid) = mono id fun z => listPh mid (listFn (parityLoad e f t) z) :=
  listOp_compute_phase_uncompute _ _ (parityLoad_classical e f t) hmid

lemma listFn_loadBlock (e : Bits (Fin L) → ι) (f : Bits (Fin L) → Bool) (t : ι)
    {mid : List (Gate ι)} (hmid : Diag mid) : listFn (loadBlock e f t mid) = id := by
  unfold loadBlock
  rw [listFn_append, listFn_append, listFn_diag hmid, Function.id_comp, listFn_reverse_comp]

end Circ

/-! ### Good inputs: correct indicators and a clean load wire -/

/-- The indicators hold the one-hot encoding of the label and the load wire is clean. -/
def GoodInd (lab : Fin L → ι) (e : Bits (Fin L) → ι) (t : ι) (z : Bits ι) : Prop :=
  (∀ a, z (e a) = decide (z ∘ lab = a)) ∧ z t = false

open Classical in
/-- The projector onto good inputs. -/
noncomputable def goodProj (lab : Fin L → ι) (e : Bits (Fin L) → ι) (t : ι) : Op ι :=
  mono id fun z => if GoodInd lab e t z then 1 else 0

/-- The selected module `Σ_x |x⟩⟨x| ⊗ D_{Q_x}` on the register `o`. -/
noncomputable def selQ (lab : Fin L → ι) (o : Fin m → ι)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) : Op ι :=
  mono id fun z => sgn (zquad (Q (z ∘ lab)) (z ∘ o))

namespace Circ

/-- The exact correction for outcome `(u, v)` of a teleportation through the selected module:
loaded `Z^{(Q_x+Q_xᵀ)u}`, then `X^u`, `Z^v`, and the loaded scalar sign `(-1)^{uᵀQ_x u}`. -/
noncomputable def selCorr (e : Bits (Fin L) → ι) (t : ι) (o : Fin m → ι)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m)) :
    List (Gate ι) :=
  ((List.finRange m).flatMap fun k =>
      loadBlock e (fun x => matVecBits (Q x + (Q x)ᵀ) u k) t [Gate.cz t (o k)]) ++
    xReg o u ++ zReg o v ++ loadBlock e (fun x => decide (zquad (Q x) u = 1)) t [Gate.z t]

lemma cost_selCorr (e : Bits (Fin L) → ι) (t : ι) (o : Fin m → ι)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m)) :
    ((selCorr e t o Q u v).map Gate.cost).sum = 0 := by
  apply List.sum_eq_zero
  intro c hc
  simp only [List.mem_map] at hc
  obtain ⟨g, hg, rfl⟩ := hc
  simp only [selCorr, loadBlock, parityLoad, xReg, zReg, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (((⟨k, _, ((⟨a, _, rfl⟩ | rfl) | ⟨a, _, rfl⟩)⟩ | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩) |
    ((⟨a, _, rfl⟩ | rfl) | ⟨a, _, rfl⟩)) <;> rfl

end Circ

/-! ### The correction on good inputs -/

section Correction

variable {lab : Fin L → ι} {e : Bits (Fin L) → ι} {t : ι} {o : Fin m → ι}

/-- Monomial operators agreeing on the support of `E`. -/
lemma mono_mul_congr_supp {K : Type*} {φ φ' : Bits ι → Bits ι} {θ θ' : Bits ι → ℂ}
    (E : Matrix (Bits ι) K ℂ) (h : ∀ z k, E z k ≠ 0 → φ z = φ' z ∧ θ z = θ' z) :
    mono φ θ * E = mono φ' θ' * E := by
  ext z' k
  rw [mono_mul_apply, mono_mul_apply]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hE : E z k = 0
  · simp [hE]
  · obtain ⟨h1, h2⟩ := h z k hE
    rw [h1, h2]

lemma listFn_selCorr (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m))
    (ho : Function.Injective o) (z : Bits ι) :
    Circ.listFn (Circ.selCorr e t o Q u v) z = regSet o (bxor (z ∘ o) u) z := by
  have hdiag1 : ∀ k : Fin m, Circ.Diag [Gate.cz t (o k)] := fun k g hg => by
    simp at hg; subst hg; exact ⟨rfl, rfl⟩
  have hdiag2 : Circ.Diag [Gate.z t] := fun g hg => by simp at hg; subst hg; exact ⟨rfl, rfl⟩
  have hZ : ∀ (l : List (Fin m)), Circ.listFn (l.flatMap fun k =>
      Circ.loadBlock e (fun x => matVecBits (Q x + (Q x)ᵀ) u k) t [Gate.cz t (o k)]) = id := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.flatMap_cons, Circ.listFn_append, ih, Circ.listFn_loadBlock _ _ _ (hdiag1 k)]
      rfl
  unfold Circ.selCorr
  simp only [Circ.listFn_append, hZ, Circ.listFn_loadBlock _ _ _ hdiag2,
    Circ.listFn_diag (Circ.zReg_diag o v), Function.comp_apply, id]
  exact Circ.listFn_xReg ho u z

lemma listPh_zReg (r : Fin m → ι) (v : Bits (Fin m)) (z : Bits ι) :
    Circ.listPh (Circ.zReg r v) z = sgn (zdot v (z ∘ r)) := by
  have h := Circ.listOp_zReg r v
  rw [Circ.listOp_eq_mono _ (fun g hg => (Circ.zReg_diag r v g hg).1),
    Circ.listFn_diag (Circ.zReg_diag r v)] at h
  have := congrFun (congrFun h z) z
  simpa using this

lemma listPh_loadBlock_cz (f : Bits (Fin L) → Bool) (w : ι) (hwt : w ≠ t)
    (het : ∀ a, e a ≠ t) (z : Bits ι) (hz : GoodInd lab e t z) :
    Circ.listPh (Circ.loadBlock e f t [Gate.cz t w]) z = sgn (bv (f (z ∘ lab)) * bv (z w)) := by
  have hdiag : Circ.Diag [Gate.cz t w] := fun g hg => by
    simp at hg; subst hg; exact ⟨rfl, rfl⟩
  have h := Circ.listOp_loadBlock e f t hdiag
  rw [Circ.listOp_eq_mono _ (fun g hg => ?_), Circ.listFn_loadBlock _ _ _ hdiag] at h
  · have h' := congrFun (congrFun h z) z
    simp only [mono_apply, id, if_true] at h'
    rw [h', Circ.listFn_parityLoad lab e f t het z hz.1]
    simp only [Circ.listPh, Gate.fn, id, Gate.ph, mul_one, one_mul, Circ.czPhase_eq, Function.update_self,
      Function.update_of_ne hwt, hz.2, Bool.false_xor]
  · simp only [Circ.loadBlock, Circ.parityLoad, List.mem_append, List.mem_map, List.mem_reverse,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((⟨a, _, rfl⟩ | rfl) | ⟨a, _, rfl⟩) <;> rfl

lemma listPh_loadBlock_z (f : Bits (Fin L) → Bool) (het : ∀ a, e a ≠ t) (z : Bits ι)
    (hz : GoodInd lab e t z) :
    Circ.listPh (Circ.loadBlock e f t [Gate.z t]) z = sgn (bv (f (z ∘ lab))) := by
  have hdiag : Circ.Diag [Gate.z t] := fun g hg => by simp at hg; subst hg; exact ⟨rfl, rfl⟩
  have h := Circ.listOp_loadBlock e f t hdiag
  rw [Circ.listOp_eq_mono _ (fun g hg => ?_), Circ.listFn_loadBlock _ _ _ hdiag] at h
  · have h' := congrFun (congrFun h z) z
    simp only [mono_apply, id, if_true] at h'
    rw [h', Circ.listFn_parityLoad lab e f t het z hz.1]
    simp only [Circ.listPh, Gate.fn, id, Gate.ph, mul_one, one_mul, Circ.phaseOn_neg_one, Function.update_self,
      hz.2, Bool.false_xor]
  · simp only [Circ.loadBlock, Circ.parityLoad, List.mem_append, List.mem_map, List.mem_reverse,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((⟨a, _, rfl⟩ | rfl) | ⟨a, _, rfl⟩) <;> rfl

/-- The phase of the selected correction along a good input. -/
lemma listPh_selCorr (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m))
    (ho : Function.Injective o) (hot : ∀ k, o k ≠ t) (het : ∀ a, e a ≠ t)
    (hoe : ∀ k a, o k ≠ e a) (hol : ∀ k i, o k ≠ lab i) (z : Bits ι)
    (hz : GoodInd lab e t z) :
    Circ.listPh (Circ.selCorr e t o Q u v) z =
      sgn (zdot (matVecBits (Q (z ∘ lab) + (Q (z ∘ lab))ᵀ) u) (z ∘ o)) *
        sgn (zdot v (bxor (z ∘ o) u)) * sgn (zquad (Q (z ∘ lab)) u) := by
  have hdiag1 : ∀ k : Fin m, Circ.Diag [Gate.cz t (o k)] := fun k g hg => by
    simp at hg; subst hg; exact ⟨rfl, rfl⟩
  -- the loaded `Z` layer
  have hZ : ∀ (l : List (Fin m)) (y : Bits ι), GoodInd lab e t y →
      Circ.listPh (l.flatMap fun k =>
        Circ.loadBlock e (fun x => matVecBits (Q x + (Q x)ᵀ) u k) t [Gate.cz t (o k)]) y =
        sgn ((l.map fun k => bv (matVecBits (Q (y ∘ lab) + (Q (y ∘ lab))ᵀ) u k) *
          bv (y (o k))).sum) := by
    intro l y hy
    induction l with
    | nil => simp [Circ.listPh]
    | cons k l ih =>
      rw [List.flatMap_cons, Circ.listPh_append, Circ.listFn_loadBlock _ _ _ (hdiag1 k), id, ih,
        listPh_loadBlock_cz _ _ (hot k) het y hy, List.map_cons, List.sum_cons, sgn_add]
      ring
  have hZfn : ∀ (l : List (Fin m)), Circ.listFn (l.flatMap fun k =>
      Circ.loadBlock e (fun x => matVecBits (Q x + (Q x)ᵀ) u k) t [Gate.cz t (o k)]) = id := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.flatMap_cons, Circ.listFn_append, ih, Circ.listFn_loadBlock _ _ _ (hdiag1 k)]
      rfl
  set y := regSet o (bxor (z ∘ o) u) z with hy
  have hyl : y ∘ lab = z ∘ lab := by
    rw [hy]; funext i
    simp only [Function.comp_apply]
    exact regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact hol k i hk)
  have hygood : GoodInd lab e t y := by
    refine ⟨fun a => ?_, ?_⟩
    · rw [hy, regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact hoe k a hk), hz.1 a, ← hyl]
    · rw [hy, regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact hot k hk)]; exact hz.2
  have hyo : y ∘ o = bxor (z ∘ o) u := regSet_comp ho _ _
  unfold Circ.selCorr
  rw [Circ.listPh_append, Circ.listPh_append, Circ.listPh_append]
  simp only [Circ.listFn_append, hZfn, Function.comp_apply, id]
  rw [Circ.listFn_xReg ho u z, ← hy, Circ.listFn_diag (Circ.zReg_diag o v), id,
    listPh_loadBlock_z _ het y hygood, hyl, hZ _ z hz, listPh_zReg,
    Circ.listPh_classical _ (Circ.xReg_classical o u), hyo, bv_decide_eq_one]
  have hsum : ((List.finRange m).map fun k =>
      bv (matVecBits (Q (z ∘ lab) + (Q (z ∘ lab))ᵀ) u k) * bv (z (o k))).sum =
      zdot (matVecBits (Q (z ∘ lab) + (Q (z ∘ lab))ᵀ) u) (z ∘ o) := by
    unfold zdot
    rw [Fin.sum_univ_def]
    rfl
  rw [hsum]
  ring

end Correction


/-! ### Teleportation through the selected module -/

/-- Wire assumptions for a selected teleportation. -/
structure SelTeleWires (a r o : Fin m → ι) (lab : Fin L → ι) (e : Bits (Fin L) → ι) (t : ι) :
    Prop where
  ha : Function.Injective a
  hr : Function.Injective r
  ho : Function.Injective o
  har : ∀ i j, a i ≠ r j
  hao : ∀ i j, a i ≠ o j
  hro : ∀ i j, r i ≠ o j
  hla : ∀ i k, lab i ≠ a k
  hlr : ∀ i k, lab i ≠ r k
  hlo : ∀ i k, lab i ≠ o k
  hea : ∀ x k, e x ≠ a k
  her : ∀ x k, e x ≠ r k
  heo : ∀ x k, e x ≠ o k
  het : ∀ x, e x ≠ t
  hta : ∀ k, t ≠ a k
  htr : ∀ k, t ≠ r k
  hto : ∀ k, t ≠ o k

/-- The selected module on the register `a` (the logical effect of the teleportation). -/
noncomputable def selQon (lab : Fin L → ι) (a : Fin m → ι)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) : Op ι := selQ lab a Q

section Tele

variable {a r o : Fin m → ι} {lab : Fin L → ι} {e : Bits (Fin L) → ι} {t : ι}

lemma regSet_comp_lab_of_disjoint {n : ℕ} {s : Fin n → ι} (hs : ∀ i k, lab i ≠ s k)
    (y : Bits (Fin n)) (z : Bits ι) : regSet s y z ∘ lab = z ∘ lab := by
  funext i
  simp only [Function.comp_apply]
  exact regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact hs i k hk.symm)

lemma goodInd_regSet {n : ℕ} {s : Fin n → ι} (hls : ∀ i k, lab i ≠ s k)
    (hes : ∀ x k, e x ≠ s k) (hts : ∀ k, t ≠ s k) (y : Bits (Fin n)) (z : Bits ι)
    (hz : GoodInd lab e t z) : GoodInd lab e t (regSet s y z) := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact hes x k hk.symm), hz.1 x,
      regSet_comp_lab_of_disjoint hls]
  · rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact hts k hk.symm)]; exact hz.2

lemma selCorr_noH (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m)) :
    Circ.NoH (Circ.selCorr e t o Q u v) := by
  intro g hg
  simp only [Circ.selCorr, Circ.loadBlock, Circ.parityLoad, Circ.xReg, Circ.zReg,
    List.mem_append, List.mem_flatMap, List.mem_map, List.mem_reverse, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with (((⟨k, _, ((⟨x, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩)⟩ | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩) |
    ((⟨x, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩)) <;> rfl

/-- The exact selected correction. -/
lemma selCorr_exact (W : SelTeleWires a r o lab e t)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) {K : Type*}
    (E : Matrix (Bits ι) K ℂ) (hE : ∀ z k, E z k ≠ 0 → GoodInd lab e t z) (u v : Bits (Fin m)) :
    Circ.listOp (Circ.selCorr e t o Q u v) * selQ lab o Q * moveXZ a o u v * E =
      selQ lab o Q * moveXZ a o bzero bzero * E := by
  rw [Circ.listOp_eq_mono _ (selCorr_noH Q u v)]
  unfold selQ moveXZ
  rw [mono_mul_mono, mono_mul_mono, mono_mul_mono]
  apply mono_mul_congr_supp
  intro z k hzk
  have hz := hE z k hzk
  set y := regSet o (bxor (z ∘ a) u) (regSet a bzero z) with hy
  have hyl : y ∘ lab = z ∘ lab := by
    rw [hy, regSet_comp_lab_of_disjoint W.hlo, regSet_comp_lab_of_disjoint W.hla]
  have hyo : y ∘ o = bxor (z ∘ a) u := regSet_comp W.ho _ _
  have hyg : GoodInd lab e t y := goodInd_regSet W.hlo W.heo W.hto _ _
    (goodInd_regSet W.hla W.hea W.hta _ _ hz)
  constructor
  · simp only [Function.comp_apply, id]
    rw [listFn_selCorr Q u v W.ho, ← hy, hyo, bxor_bxor_cancel, hy, regSet_regSet,
      bxor_zero_right]
  · simp only [Function.comp_apply, id]
    rw [listPh_selCorr Q u v W.ho (fun k h => W.hto k h.symm) W.het
      (fun k x h => W.heo x k h.symm) (fun k i h => W.hlo i k h.symm) y hyg, hyl, hyo,
      bxor_bxor_cancel]
    set y0 := regSet o (bxor (z ∘ a) bzero) (regSet a bzero z) with hy0
    have hy0l : y0 ∘ lab = z ∘ lab := by
      rw [hy0, regSet_comp_lab_of_disjoint W.hlo, regSet_comp_lab_of_disjoint W.hla]
    have hy0o : y0 ∘ o = z ∘ a := by rw [hy0, regSet_comp W.ho, bxor_zero_right]
    rw [hy0l, hy0o, zdot_zero_left, sgn_zero, mul_one]
    have hp := zquad_bxor (Q (z ∘ lab)) (bxor (z ∘ a) u) u
    rw [bxor_bxor_cancel] at hp
    rw [hp, sgn_add, sgn_add]
    have h2 := sgn_mul_self (zdot v (z ∘ a))
    linear_combination (sgn (zquad (Q (z ∘ lab)) (bxor (z ∘ a) u)) * sgn (zquad (Q (z ∘ lab)) u) *
      sgn (zdot (matVecBits (Q (z ∘ lab) + (Q (z ∘ lab))ᵀ) u) (bxor (z ∘ a) u))) * h2

lemma bellOp_comm_selQ (W : SelTeleWires a r o lab e t)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m)) :
    bellOp a r u v * selQ lab o Q = selQ lab o Q * bellOp a r u v := by
  unfold bellOp selQ
  rw [mono_mul_mono, mono_mul_mono]
  apply mono_congr
  · intro z
    simp only [id, Function.comp_apply]
    rw [regSet_comp_lab_of_disjoint W.hlr, regSet_comp_lab_of_disjoint W.hla,
      regSet_comp_of_disjoint W.hro, regSet_comp_of_disjoint W.hao]
    ring
  · intro _ _; rfl

/-- The move back after a selected teleportation. -/
lemma move_selQ (W : SelTeleWires a r o lab e t)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) {K : Type*} (E : Matrix (Bits ι) K ℂ)
    (hE : zeroProj r o * E = E) :
    Circ.listOp (Circ.moveReg o a) * selQ lab o Q * moveXZ a o bzero bzero * E =
      selQ lab a Q * E := by
  have hoE : oZero o * E = E := by
    rw [← hE, ← Matrix.mul_assoc, oZero_mul_zeroProj]
  rw [listOp_moveReg W.ha W.ho W.hao, moveXZ_zero_eq]
  unfold selQ
  rw [mono_mul_mono, mono_mul_mono]
  conv_lhs => rw [← hoE]
  conv_rhs => rw [← hoE]
  unfold oZero
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mono_mul_mono, mono_mul_mono]
  congr 1
  apply mono_congr
  · intro z
    simp only [Function.comp_apply, id, mul_one]
    by_cases hz : z ∘ o = bzero
    · rw [if_pos hz, regSet_comp_lab_of_disjoint W.hlo, regSet_comp_lab_of_disjoint W.hla,
        regSet_comp W.ho]
      ring
    · rw [if_neg hz]; simp
  · intro z hz
    have hzo : z ∘ o = bzero := by
      by_contra h; simp [h] at hz
    simp only [Function.comp_apply, id]
    exact moveBack_apply W.ha W.ho W.hao z (z ∘ a) hzo |>.trans (regSet_self W.ha z)

/-- **Section 6.2 (selected form).** Teleporting the register `a` through the resource of the
selected module `Σ_x |x⟩⟨x| ⊗ D_{Q_x}`, with indicator-loaded exact corrections, applies the
selected module to `a`; all `2^{2m}` records have amplitude `2^{-m}`. -/
theorem RecordsAre.teleportSelected (W : SelTeleWires a r o lab e t)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) {K : Type*} [Fintype K] [DecidableEq K]
    {E : Matrix (Bits ι) K ℂ} (hE : zeroProj r o * E = E)
    (hgood : ∀ z k, E z k ≠ 0 → GoodInd lab e t z) :
    RecordsAre (Circ.teleport a r o (Circ.selCorr e t o Q))
      (selQ lab o Q * Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) * E)
      (selQ lab a Q * E) 1 (teleWeights m) := by
  have h := RecordsAre.teleport' W.ha W.hr W.ho W.har W.hao W.hro (corr := Circ.selCorr e t o Q)
    (selQ lab o Q) hE (fun u v => bellOp_comm_selQ W Q u v)
    (fun u v => selCorr_exact W Q E hgood u v)
  apply h.congr_out
  rw [Matrix.mul_one, Matrix.mul_one, move_selQ W Q E hE]

end Tele

end Graded
