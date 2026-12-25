import GradedSynthesis.Semantics.SelTeleport
import GradedSynthesis.Programs.Grid

/-!
# Locality tools for gate lists

* A gate list whose gates act inside a wire set `U` is a lifted operator along
  `Subtype.val : {v // U v} → ι` (`listOp_eq_liftOp_of_frame`). Hence gate lists acting on
  disjoint wire sets commute (`listOp_comm_of_disjoint`), and a diagonal operator that does not
  read `U` commutes with them (`mono_id_comm_listOp`).
* Support preservation (`supp_listOp_mul`, `supp_mono_id_mul`).
* A sequencing rule with a trailing measurement-free block (`RecordsAre.seq_ofList`), and
  compute–phase–uncompute around a diagonal operator (`listOp_conj_mono_id`).
* The non-Clifford count of a teleportation with Clifford corrections is zero.
-/

open Matrix

namespace Graded

namespace Parity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Pulling gates back to a wire subset -/

/-- A gate whose wires lie in `U`, as a gate on the subtype `{v // U v}`. -/
def pullGate (U : ι → Prop) : (g : Gate ι) → (∀ w ∈ g.wires, U w) → Gate {v // U v}
  | .h i, hw => .h ⟨i, hw i (by simp [Gate.wires])⟩
  | .x i, hw => .x ⟨i, hw i (by simp [Gate.wires])⟩
  | .z i, hw => .z ⟨i, hw i (by simp [Gate.wires])⟩
  | .s i, hw => .s ⟨i, hw i (by simp [Gate.wires])⟩
  | .sdg i, hw => .sdg ⟨i, hw i (by simp [Gate.wires])⟩
  | .cnot c t, hw => .cnot ⟨c, hw c (by simp [Gate.wires])⟩ ⟨t, hw t (by simp [Gate.wires])⟩
  | .cz a b, hw => .cz ⟨a, hw a (by simp [Gate.wires])⟩ ⟨b, hw b (by simp [Gate.wires])⟩
  | .t i, hw => .t ⟨i, hw i (by simp [Gate.wires])⟩
  | .tdg i, hw => .tdg ⟨i, hw i (by simp [Gate.wires])⟩
  | .toffoli a b t, hw => .toffoli ⟨a, hw a (by simp [Gate.wires])⟩ ⟨b, hw b (by simp [Gate.wires])⟩
      ⟨t, hw t (by simp [Gate.wires])⟩

omit [Fintype ι] [DecidableEq ι] in
lemma map_pullGate (U : ι → Prop) (g : Gate ι) (hw : ∀ w ∈ g.wires, U w) :
    (pullGate U g hw).map Subtype.val = g := by
  cases g <;> rfl

/-- A gate list inside `U`, as a gate list on `{v // U v}`. -/
def pullList (U : ι → Prop) : (gs : List (Gate ι)) → Circ.Frame gs U → List (Gate {v // U v})
  | [], _ => []
  | g :: gs, hw => pullGate U g hw.head :: pullList U gs hw.cons

lemma map_pullList (U : ι → Prop) : ∀ (gs : List (Gate ι)) (hw : Circ.Frame gs U),
    (pullList U gs hw).map (Gate.map Subtype.val) = gs
  | [], _ => rfl
  | g :: gs, hw => by
    simp only [pullList, List.map_cons, map_pullGate, map_pullList U gs hw.cons]

/-- A gate list acting inside `U` is the lift of an operator on the wires `U`. -/
lemma listOp_eq_liftOp_of_frame (U : ι → Prop) [DecidablePred U] (gs : List (Gate ι))
    (hw : Circ.Frame gs U) :
    Circ.listOp gs = liftOp (Subtype.val : {v // U v} → ι) (Circ.listOp (pullList U gs hw)) := by
  rw [← Circ.listOp_map Subtype.val_injective, map_pullList]

/-- Gate lists acting on disjoint wire sets commute. -/
theorem listOp_comm_of_disjoint {gs hs : List (Gate ι)} {U V : ι → Prop}
    (hg : Circ.Frame gs U) (hh : Circ.Frame hs V) (hUV : ∀ v, U v → ¬V v) :
    Circ.listOp gs * Circ.listOp hs = Circ.listOp hs * Circ.listOp gs := by
  classical
  rw [listOp_eq_liftOp_of_frame U gs hg, listOp_eq_liftOp_of_frame V hs hh]
  exact liftOp_comm Subtype.val_injective Subtype.val_injective
    (fun a b hab => hUV a.1 a.2 (by rw [hab]; exact b.2)) _ _

/-! ### Independence of a wire set -/

/-- `θ` does not read the wires in `U`. -/
def Indep (U : ι → Prop) {α : Sort*} (θ : Bits ι → α) : Prop :=
  ∀ z z', (∀ v, ¬U v → z v = z' v) → θ z = θ z'

omit [Fintype ι] [DecidableEq ι] in
lemma Indep.mono {U U' : ι → Prop} {α : Sort*} {θ : Bits ι → α} (h : Indep U' θ)
    (hU : ∀ v, U v → U' v) : Indep U θ :=
  fun z z' hz => h z z' fun v hv => hz v fun hu => hv (hU v hu)

omit [Fintype ι] [DecidableEq ι] in
lemma agreeOff_val_of {U : ι → Prop} {z z' : Bits ι} (h : ∀ v, ¬U v → z v = z' v) :
    AgreeOff (Subtype.val : {v // U v} → ι) z z' :=
  fun v hv => h v fun hu => hv ⟨⟨v, hu⟩, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
lemma of_agreeOff_val {U : ι → Prop} {z z' : Bits ι}
    (h : AgreeOff (Subtype.val : {v // U v} → ι) z z') : ∀ v, ¬U v → z v = z' v :=
  fun v hv => h v fun ⟨a, ha⟩ => hv (by rw [← ha]; exact a.2)

/-- A diagonal operator not reading `U` commutes with a gate list acting inside `U`. -/
theorem mono_id_comm_listOp {gs : List (Gate ι)} {U : ι → Prop} (hg : Circ.Frame gs U)
    {θ : Bits ι → ℂ} (hθ : Indep U θ) :
    mono id θ * Circ.listOp gs = Circ.listOp gs * mono id θ := by
  classical
  rw [listOp_eq_liftOp_of_frame U gs hg]
  ext z z'
  rw [mono_id_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    liftOp_apply Subtype.val_injective]
  split_ifs with h
  · rw [hθ z z' (of_agreeOff_val h)]; ring
  · simp

/-! ### Supports -/

/-- A gate list acting inside `U` preserves every support property not reading `U`. -/
theorem supp_listOp_mul {gs : List (Gate ι)} {U : ι → Prop} (hg : Circ.Frame gs U)
    {P : Bits ι → Prop} (hP : Indep U P) {K : Type*} {Y : Matrix (Bits ι) K ℂ}
    (hY : ∀ z k, Y z k ≠ 0 → P z) : ∀ z k, (Circ.listOp gs * Y) z k ≠ 0 → P z := by
  classical
  intro z k hz
  rw [listOp_eq_liftOp_of_frame U gs hg, Matrix.mul_apply] at hz
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  rw [liftOp_apply Subtype.val_injective] at hy
  split_ifs at hy with h
  · rw [hP z y (of_agreeOff_val h)]
    exact hY y k (right_ne_zero_of_mul hy)
  · exact absurd (zero_mul _) hy

lemma supp_mono_id_mul {θ : Bits ι → ℂ} {K : Type*} {Y : Matrix (Bits ι) K ℂ}
    {P : Bits ι → Prop} (hY : ∀ z k, Y z k ≠ 0 → P z) :
    ∀ z k, (mono id θ * Y) z k ≠ 0 → P z := by
  intro z k hz
  rw [mono_id_eq_diagonal, Matrix.diagonal_mul] at hz
  exact hY z k (right_ne_zero_of_mul hz)

/-- A diagonal projector-like operator equal to `1` on the support acts trivially. -/
lemma mono_id_mul_eq_self {θ : Bits ι → ℂ} {K : Type*} (Y : Matrix (Bits ι) K ℂ)
    (h : ∀ z k, Y z k ≠ 0 → θ z = 1) : mono id θ * Y = Y := by
  rw [Circ.mono_id_mul_congr (θ' := fun _ => 1) Y h, mono_id_one, Matrix.one_mul]

/-! ### Sequencing with a trailing gate list -/

lemma RecordsAre.seq_ofList {K K' : Type*} [Fintype K'] [DecidableEq K'] {c : Circ ι} {gs : List (Gate ι)}
    {E : Matrix (Bits ι) K ℂ} {E' : Matrix (Bits ι) K' ℂ} {V : Matrix K' K ℂ} {γ : List ℝ}
    (h : RecordsAre c E E' V γ) :
    RecordsAre (c.seq (Circ.ofList gs)) E (Circ.listOp gs * E') V γ := by
  have h2 : RecordsAre (Circ.ofList gs) E' (Circ.listOp gs * E') (1 : Matrix K' K' ℂ) [1] := by
    rw [RecordsAre.ofList_iff]; simp
  have := h.seq h2
  simpa using this

/-! ### Compute–phase–uncompute around a diagonal operator -/

lemma listOp_conj_mono_id {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g)
    (θ : Bits ι → ℂ) :
    Circ.listOp gs.reverse * mono id θ * Circ.listOp gs =
      mono id fun z => θ (Circ.listFn gs z) := by
  rw [Circ.listOp_classical _ (Circ.classical_reverse h), Circ.listOp_classical _ h,
    mono_mul_mono, mono_mul_mono]
  congr 1
  · funext z; simp [Circ.listFn_reverse_apply]
  · funext z; simp

/-! ### Frames of standard layers -/

omit [Fintype ι] [DecidableEq ι] in
lemma frame_hReg {m : ℕ} (r : Fin m → ι) : Circ.Frame (Circ.hReg r) (fun v => ∃ i, r i = v) := by
  intro g hg w hw
  simp only [Circ.hReg, Circ.hLayer, List.mem_map, List.mem_ofFn] at hg
  obtain ⟨v, ⟨i, rfl⟩, rfl⟩ := hg
  simp only [Gate.wires, List.mem_singleton] at hw
  exact ⟨i, hw.symm⟩

omit [Fintype ι] [DecidableEq ι] in
lemma frame_cxReg {m : ℕ} (c t : Fin m → ι) :
    Circ.Frame (Circ.cxReg c t) (fun v => (∃ i, c i = v) ∨ ∃ i, t i = v) := by
  intro g hg w hw
  simp only [Circ.cxReg, List.mem_map, List.mem_finRange, true_and] at hg
  obtain ⟨p, ⟨i, rfl⟩, rfl⟩ := hg
  simp only [Circ.cnotOf, Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
lemma frame_parityLoad {L : ℕ} (e : Bits (Fin L) → ι) (fn : Bits (Fin L) → Bool) (t : ι) :
    Circ.Frame (Circ.parityLoad e fn t) (fun v => (∃ a, e a = v) ∨ v = t) := by
  intro g hg w hw
  simp only [Circ.parityLoad, List.mem_map] at hg
  obtain ⟨a, -, rfl⟩ := hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr rfl

omit [Fintype ι] [DecidableEq ι] in
lemma frame_flatMap {α : Type*} (l : List α) (g : α → List (Gate ι)) (U : ι → Prop)
    (h : ∀ a ∈ l, Circ.Frame (g a) U) : Circ.Frame (l.flatMap g) U := by
  intro x hx w hw
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
  exact h a ha x hx w hw

/-! ### Costs of Clifford layers and of a teleportation -/

omit [Fintype ι] [DecidableEq ι] in
lemma cost_cxReg {m : ℕ} (c t : Fin m → ι) : ((Circ.cxReg c t).map Gate.cost).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  simp only [Circ.cxReg, List.map_map, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma cost_hReg {m : ℕ} (r : Fin m → ι) : ((Circ.hReg r).map Gate.cost).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  simp only [Circ.hReg, Circ.hLayer, List.map_map, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

/-- A teleportation whose corrections are Clifford has no non-Clifford gates. -/
lemma tcount_teleport {m : ℕ} (a r o : Fin m → ι)
    (corr : Bits (Fin m) → Bits (Fin m) → List (Gate ι))
    (hcorr : ∀ u v, ((corr u v).map Gate.cost).sum = 0) :
    (Circ.teleport a r o corr).tcount = 0 := by
  unfold Circ.teleport Circ.bellMeasure
  rw [Circ.tcount_seq, Circ.tcount_ofList, List.map_append, List.sum_append, cost_cxReg,
    cost_hReg]
  simp only [zero_add]
  apply Nat.eq_zero_of_le_zero
  apply Circ.tcount_measRegReset
  intro v
  apply Circ.tcount_measRegReset
  intro u
  simp [Circ.tcount_ofList, hcorr, Circ.moveReg, cost_cxReg]

/-- A teleportation whose corrections cost at most `B` costs at most `B` on every record. -/
lemma tcount_teleport_le {m : ℕ} (a r o : Fin m → ι)
    (corr : Bits (Fin m) → Bits (Fin m) → List (Gate ι)) (B : ℕ)
    (hcorr : ∀ u v, ((corr u v).map Gate.cost).sum ≤ B) :
    (Circ.teleport a r o corr).tcount ≤ B := by
  unfold Circ.teleport Circ.bellMeasure
  rw [Circ.tcount_seq, Circ.tcount_ofList, List.map_append, List.sum_append, cost_cxReg,
    cost_hReg]
  simp only [zero_add]
  apply Circ.tcount_measRegReset
  intro v
  apply Circ.tcount_measRegReset
  intro u
  have h1 : ((Circ.moveReg o a).map Gate.cost).sum = 0 := by
    simp [Circ.moveReg, cost_cxReg]
  simp only [Circ.tcount_ofList, List.map_append, List.sum_append, h1, add_zero]
  exact hcorr u v

end Parity

end Graded
