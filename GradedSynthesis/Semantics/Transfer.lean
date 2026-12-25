import GradedSynthesis.Semantics.Implements

/-!
# A weighted record calculus for adaptive circuits

`TransfersW c E E' V w` says that every record map `R` of `c` satisfies `R * E = γ • (E' * V)`
with `γ ≥ 0`, and the squared multipliers sum to `w`. Here `E` describes the input (an
isometry or, inside proofs, a partially processed input such as `proj * E`), `E'` the output
embedding and `V` the logical map.

* `Transfers c E E' V := TransfersW c E E' V 1` generalises `Implements` (`E = E'`), and allows
  the embedding to change, e.g. when prepared resources are consumed.
* The calculus has one rule per constructor (`stop`, `gate`, `meas`) and a sequencing rule. It
  computes the record relation of a decision-tree circuit branch by branch.
-/

open Matrix

namespace Graded

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {K K' K'' : Type*} [Fintype K'] [Fintype K'']

/-- The weighted record relation. -/
def TransfersW (c : Circ ι) (E : Matrix (Bits ι) K ℂ) (E' : Matrix (Bits ι) K' ℂ)
    (V : Matrix K' K ℂ) (w : ℝ) : Prop :=
  ∃ γ : List ℝ, (∀ g ∈ γ, 0 ≤ g) ∧ (γ.map (· ^ 2)).sum = w ∧
    List.Forall₂ (fun (R : Op ι) (g : ℝ) => R * E = (g : ℂ) • (E' * V)) c.recs γ

/-- Every record maps the input `E` to a nonnegative multiple of `E' * V`, with squared weights
summing to one. -/
def Transfers (c : Circ ι) (E : Matrix (Bits ι) K ℂ) (E' : Matrix (Bits ι) K' ℂ)
    (V : Matrix K' K ℂ) : Prop :=
  TransfersW c E E' V 1

lemma implements_iff_transfers [Fintype K] [DecidableEq K] {c : Circ ι} {E : Matrix (Bits ι) K ℂ}
    {V : Matrix K K ℂ} : Implements c E V ↔ Transfers c E E V := Iff.rfl

namespace TransfersW

variable {c d : Circ ι} {E : Matrix (Bits ι) K ℂ} {E' : Matrix (Bits ι) K' ℂ}
  {V : Matrix K' K ℂ} {w : ℝ}

lemma nonneg (h : TransfersW c E E' V w) : 0 ≤ w := by
  obtain ⟨γ, -, hγ1, -⟩ := h
  rw [← hγ1]
  exact List.sum_nonneg fun x hx => by
    simp only [List.mem_map] at hx
    obtain ⟨g, -, rfl⟩ := hx
    positivity

/-- The terminal circuit has one record, the identity. -/
lemma stop_iff : TransfersW (Circ.stop : Circ ι) E E' V w ↔
    ∃ g : ℝ, 0 ≤ g ∧ g ^ 2 = w ∧ E = (g : ℂ) • (E' * V) := by
  simp only [TransfersW, Circ.recs]
  constructor
  · rintro ⟨γ, hγ0, hγ1, hγ⟩
    rw [List.forall₂_cons_left_iff] at hγ
    obtain ⟨g, γ', hg, hrest, rfl⟩ := hγ
    rw [List.forall₂_nil_left_iff] at hrest
    subst hrest
    refine ⟨g, hγ0 g (by simp), by simpa using hγ1, ?_⟩
    simpa using hg
  · rintro ⟨g, hg0, hg1, hE⟩
    refine ⟨[g], by simpa using hg0, by simpa using hg1, ?_⟩
    simpa using hE

lemma stop (g : ℝ) (hg : 0 ≤ g) (hE : E = (g : ℂ) • (E' * V)) :
    TransfersW (Circ.stop : Circ ι) E E' V (g ^ 2) :=
  stop_iff.2 ⟨g, hg, rfl, hE⟩

/-- Exact terminal case. -/
lemma stop_one (hE : E = E' * V) : Transfers (Circ.stop : Circ ι) E E' V :=
  stop_iff.2 ⟨1, zero_le_one, one_pow 2, by simpa using hE⟩

/-- A gate acts on the input. -/
lemma gate {g : Gate ι} (h : TransfersW c (g.op * E) E' V w) :
    TransfersW (Circ.gate g c) E E' V w := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := h
  refine ⟨γ, hγ0, hγ1, ?_⟩
  simp only [Circ.recs]
  rw [List.forall₂_map_left_iff]
  refine hγ.imp ?_
  intro R x hR
  rw [Matrix.mul_assoc, hR]

/-- A measurement splits the input by the two projectors. -/
lemma meas {i : ι} {c₀ c₁ : Circ ι} {w₀ w₁ : ℝ}
    (h₀ : TransfersW c₀ (Circ.proj i false * E) E' V w₀)
    (h₁ : TransfersW c₁ (Circ.proj i true * E) E' V w₁) :
    TransfersW (Circ.meas i c₀ c₁) E E' V (w₀ + w₁) := by
  obtain ⟨γ₀, h0, h01, h0r⟩ := h₀
  obtain ⟨γ₁, h1, h11, h1r⟩ := h₁
  refine ⟨γ₀ ++ γ₁, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h0 x hx
    · exact h1 x hx
  · rw [List.map_append, List.sum_append, h01, h11]
  · simp only [Circ.recs]
    apply List.rel_append
    · rw [List.forall₂_map_left_iff]
      refine h0r.imp ?_
      intro R x hR
      rw [Matrix.mul_assoc, hR]
    · rw [List.forall₂_map_left_iff]
      refine h1r.imp ?_
      intro R x hR
      rw [Matrix.mul_assoc, hR]

/-- A branch that is never reached carries weight zero. -/
lemma of_eq_zero (hE : E = 0) : TransfersW c E E' V 0 := by
  refine ⟨c.recs.map fun _ => 0, by simp, by simp, ?_⟩
  rw [List.forall₂_map_right_iff]
  apply List.forall₂_same.2
  intro R _
  simp [hE]

lemma congr_in {E₁ : Matrix (Bits ι) K ℂ} (h : TransfersW c E E' V w) (hE : E = E₁) :
    TransfersW c E₁ E' V w := hE ▸ h

lemma congr_out {K₁ : Type*} [Fintype K₁] {E₁ : Matrix (Bits ι) K₁ ℂ} {V₁ : Matrix K₁ K ℂ}
    (h : TransfersW c E E' V w)
    (hE : E' * V = E₁ * V₁) : TransfersW c E E₁ V₁ w := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := h
  exact ⟨γ, hγ0, hγ1, hγ.imp fun R x hR => hR.trans (by rw [hE])⟩

lemma congr_w {w₁ : ℝ} (h : TransfersW c E E' V w) (hw : w = w₁) : TransfersW c E E' V w₁ :=
  hw ▸ h

/-- Scaling the input scales the weight. -/
lemma smul_in {a : ℝ} (ha : 0 ≤ a) (h : TransfersW c E E' V w) :
    TransfersW c ((a : ℂ) • E) E' V (a ^ 2 * w) := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := h
  refine ⟨γ.map (a * ·), ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact mul_nonneg ha (hγ0 g hg)
  · rw [List.map_map, ← hγ1]
    have : ((· ^ 2) ∘ (a * ·) : ℝ → ℝ) = fun g => a ^ 2 * g ^ 2 := by
      funext g; simp [mul_pow]
    rw [this, List.sum_map_mul_left]
  · rw [List.forall₂_map_right_iff]
    refine hγ.imp ?_
    intro R g hR
    rw [Matrix.mul_smul, hR, smul_smul]
    push_cast
    rfl

/-- Linear maps commute with the record calculus on the output side. -/
lemma mul_out {V' : Matrix K'' K' ℂ} {E'' : Matrix (Bits ι) K'' ℂ}
    (h : TransfersW c E E' V w) (hE : E' = E'' * V') :
    TransfersW c E E'' (V' * V) w := by
  apply h.congr_out
  rw [hE, Matrix.mul_assoc]

end TransfersW

/-! ### Sequencing -/

private lemma list_sum_flatMap' {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma forall₂_flatMap' {α β γ δ : Type*} {R : γ → δ → Prop} {l₁ : List α} {l₂ : List β}
    {f : α → List γ} {g : β → List δ}
    (h : List.Forall₂ (fun a b => List.Forall₂ R (f a) (g b)) l₁ l₂) :
    List.Forall₂ R (l₁.flatMap f) (l₂.flatMap g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    simp only [List.flatMap_cons]
    exact List.rel_append hab ih

/-- Sequential composition multiplies weights and logical maps. -/
lemma TransfersW.seq {c d : Circ ι} {E₁ : Matrix (Bits ι) K ℂ} {E₂ : Matrix (Bits ι) K' ℂ}
    {E₃ : Matrix (Bits ι) K'' ℂ} {V : Matrix K' K ℂ} {W : Matrix K'' K' ℂ} {w₁ w₂ : ℝ}
    (hc : TransfersW c E₁ E₂ V w₁) (hd : TransfersW d E₂ E₃ W w₂) :
    TransfersW (c.seq d) E₁ E₃ (W * V) (w₁ * w₂) := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := hc
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := hd
  refine ⟨γ.flatMap fun g => δ.map (· * g), ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨g, hg, h, hh, rfl⟩ := hx
    exact mul_nonneg (hδ0 h hh) (hγ0 g hg)
  · rw [List.map_flatMap, list_sum_flatMap']
    have : ∀ g : ℝ, ((δ.map (· * g)).map (· ^ 2)).sum = w₂ * g ^ 2 := by
      intro g
      rw [List.map_map]
      have h2 : ((· ^ 2) ∘ (· * g) : ℝ → ℝ) = fun h => h ^ 2 * g ^ 2 := by
        funext h; simp [mul_pow]
      rw [h2, List.sum_map_mul_right, hδ1]
    simp only [this]
    rw [List.sum_map_mul_left, hγ1, mul_comm]
  · rw [Circ.recs_seq]
    apply forall₂_flatMap'
    refine hγ.imp ?_
    intro R g hRg
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine hδ.imp ?_
    intro S h hSh
    rw [Matrix.mul_assoc, hRg, Matrix.mul_smul, ← Matrix.mul_assoc, hSh, Matrix.smul_mul,
      smul_smul, Matrix.mul_assoc]
    push_cast
    rw [mul_comm]

lemma Transfers.seq {c d : Circ ι} {E₁ : Matrix (Bits ι) K ℂ} {E₂ : Matrix (Bits ι) K' ℂ}
    {E₃ : Matrix (Bits ι) K'' ℂ} {V : Matrix K' K ℂ} {W : Matrix K'' K' ℂ}
    (hc : Transfers c E₁ E₂ V) (hd : Transfers d E₂ E₃ W) :
    Transfers (c.seq d) E₁ E₃ (W * V) := by
  have := TransfersW.seq hc hd
  rwa [one_mul] at this

/-! ### Measurement-free circuits -/

lemma transfersW_ofList_iff {gs : List (Gate ι)} {E : Matrix (Bits ι) K ℂ}
    {E' : Matrix (Bits ι) K' ℂ} {V : Matrix K' K ℂ} {w : ℝ} :
    TransfersW (Circ.ofList gs) E E' V w ↔
      ∃ g : ℝ, 0 ≤ g ∧ g ^ 2 = w ∧ Circ.listOp gs * E = (g : ℂ) • (E' * V) := by
  simp only [TransfersW, Circ.recs_ofList]
  constructor
  · rintro ⟨γ, hγ0, hγ1, hγ⟩
    rw [List.forall₂_cons_left_iff] at hγ
    obtain ⟨g, γ', hg, hrest, rfl⟩ := hγ
    rw [List.forall₂_nil_left_iff] at hrest
    subst hrest
    exact ⟨g, hγ0 g (by simp), by simpa using hγ1, hg⟩
  · rintro ⟨g, hg0, hg1, hE⟩
    exact ⟨[g], by simpa using hg0, by simpa using hg1, by simpa using hE⟩

lemma transfers_ofList {gs : List (Gate ι)} {E : Matrix (Bits ι) K ℂ}
    {E' : Matrix (Bits ι) K' ℂ} {V : Matrix K' K ℂ} (h : Circ.listOp gs * E = E' * V) :
    Transfers (Circ.ofList gs) E E' V :=
  transfersW_ofList_iff.2 ⟨1, zero_le_one, one_pow 2, by simpa using h⟩

/-- A measurement-free prefix acts on the input. -/
lemma TransfersW.ofList_seq {gs : List (Gate ι)} {c : Circ ι} {E : Matrix (Bits ι) K ℂ}
    {E' : Matrix (Bits ι) K' ℂ} {V : Matrix K' K ℂ} {w : ℝ}
    (h : TransfersW c (Circ.listOp gs * E) E' V w) :
    TransfersW ((Circ.ofList gs).seq c) E E' V w := by
  induction gs generalizing E with
  | nil => simpa [Circ.ofList, Circ.seq, Circ.listOp] using h
  | cons g gs ih =>
    simp only [Circ.ofList, Circ.seq]
    apply TransfersW.gate
    apply ih
    simpa [Circ.listOp, Matrix.mul_assoc] using h

/-! ### Explicit record weights

For coherent selection the record weights must not depend on the selected label. We therefore
also keep the weight list explicit. -/

/-- The record maps of `c` send `E` to the multiples `γ_r • (E' * V)`, in record order. -/
def RecordsAre (c : Circ ι) (E : Matrix (Bits ι) K ℂ) (E' : Matrix (Bits ι) K' ℂ)
    (V : Matrix K' K ℂ) (γ : List ℝ) : Prop :=
  List.Forall₂ (fun (R : Op ι) (g : ℝ) => R * E = (g : ℂ) • (E' * V)) c.recs γ

/-- Admissible weights: nonnegative with squares summing to `w`. -/
def Weights (γ : List ℝ) (w : ℝ) : Prop := (∀ g ∈ γ, 0 ≤ g) ∧ (γ.map (· ^ 2)).sum = w

lemma transfersW_iff {c : Circ ι} {E : Matrix (Bits ι) K ℂ} {E' : Matrix (Bits ι) K' ℂ}
    {V : Matrix K' K ℂ} {w : ℝ} :
    TransfersW c E E' V w ↔ ∃ γ, Weights γ w ∧ RecordsAre c E E' V γ := by
  constructor
  · rintro ⟨γ, h0, h1, h⟩; exact ⟨γ, ⟨h0, h1⟩, h⟩
  · rintro ⟨γ, ⟨h0, h1⟩, h⟩; exact ⟨γ, h0, h1, h⟩

namespace RecordsAre

variable {c d : Circ ι} {E : Matrix (Bits ι) K ℂ} {E' : Matrix (Bits ι) K' ℂ}
  {V : Matrix K' K ℂ} {γ : List ℝ}

lemma transfersW {w : ℝ} (h : RecordsAre c E E' V γ) (hw : Weights γ w) :
    TransfersW c E E' V w :=
  transfersW_iff.2 ⟨γ, hw, h⟩

lemma stop_iff {g : ℝ} : RecordsAre (Circ.stop : Circ ι) E E' V [g] ↔ E = (g : ℂ) • (E' * V) := by
  simp [RecordsAre, Circ.recs]

lemma gate_iff {g : Gate ι} : RecordsAre (Circ.gate g c) E E' V γ ↔ RecordsAre c (g.op * E) E' V γ := by
  simp only [RecordsAre, Circ.recs, List.forall₂_map_left_iff, Matrix.mul_assoc]

lemma meas {i : ι} {c₀ c₁ : Circ ι} {γ₀ γ₁ : List ℝ}
    (h₀ : RecordsAre c₀ (Circ.proj i false * E) E' V γ₀)
    (h₁ : RecordsAre c₁ (Circ.proj i true * E) E' V γ₁) :
    RecordsAre (Circ.meas i c₀ c₁) E E' V (γ₀ ++ γ₁) := by
  simp only [RecordsAre, Circ.recs]
  apply List.rel_append
  · rw [List.forall₂_map_left_iff]
    exact h₀.imp fun R x hR => by rw [Matrix.mul_assoc, hR]
  · rw [List.forall₂_map_left_iff]
    exact h₁.imp fun R x hR => by rw [Matrix.mul_assoc, hR]

lemma congr_in {E₁ : Matrix (Bits ι) K ℂ} (h : RecordsAre c E E' V γ) (hE : E = E₁) :
    RecordsAre c E₁ E' V γ := hE ▸ h

lemma congr_out {K₁ : Type*} [Fintype K₁] {E₁ : Matrix (Bits ι) K₁ ℂ} {V₁ : Matrix K₁ K ℂ}
    (h : RecordsAre c E E' V γ) (hE : E' * V = E₁ * V₁) : RecordsAre c E E₁ V₁ γ :=
  h.imp fun R x hR => hR.trans (by rw [hE])

/-- Inputs that vanish give zero weights. -/
lemma of_eq_zero (hE : E = 0) : RecordsAre c E E' V (c.recs.map fun _ => 0) := by
  simp only [RecordsAre, List.forall₂_map_right_iff]
  apply List.forall₂_same.2
  intro R _
  simp [hE]

/-- Sequential composition. -/
lemma seq {E₂ : Matrix (Bits ι) K' ℂ} {E₃ : Matrix (Bits ι) K'' ℂ} {W : Matrix K'' K' ℂ}
    {δ : List ℝ} (hc : RecordsAre c E E₂ V γ) (hd : RecordsAre d E₂ E₃ W δ) :
    RecordsAre (c.seq d) E E₃ (W * V) (γ.flatMap fun g => δ.map (· * g)) := by
  unfold RecordsAre
  rw [Circ.recs_seq]
  apply forall₂_flatMap'
  refine hc.imp ?_
  intro R g hRg
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine hd.imp ?_
  intro S h hSh
  rw [Matrix.mul_assoc, hRg, Matrix.mul_smul, ← Matrix.mul_assoc, hSh, Matrix.smul_mul,
    smul_smul, Matrix.mul_assoc]
  push_cast
  rw [mul_comm]

/-- Measurement-free circuits have one record. -/
lemma ofList_iff {gs : List (Gate ι)} {g : ℝ} :
    RecordsAre (Circ.ofList gs) E E' V [g] ↔ Circ.listOp gs * E = (g : ℂ) • (E' * V) := by
  simp [RecordsAre, Circ.recs_ofList]

/-- A measurement-free prefix acts on the input. -/
lemma ofList_seq {gs : List (Gate ι)} (h : RecordsAre c (Circ.listOp gs * E) E' V γ) :
    RecordsAre ((Circ.ofList gs).seq c) E E' V γ := by
  induction gs generalizing E with
  | nil => simpa [Circ.ofList, Circ.seq, Circ.listOp] using h
  | cons g gs ih =>
    simp only [Circ.ofList, Circ.seq]
    rw [gate_iff]
    apply ih
    simpa [Circ.listOp, Matrix.mul_assoc] using h

end RecordsAre

lemma Weights.flatMap {γ δ : List ℝ} {w₁ w₂ : ℝ} (hγ : Weights γ w₁) (hδ : Weights δ w₂) :
    Weights (γ.flatMap fun g => δ.map (· * g)) (w₁ * w₂) := by
  obtain ⟨hγ0, hγ1⟩ := hγ
  obtain ⟨hδ0, hδ1⟩ := hδ
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨g, hg, h, hh, rfl⟩ := hx
    exact mul_nonneg (hδ0 h hh) (hγ0 g hg)
  · rw [List.map_flatMap, list_sum_flatMap']
    have : ∀ g : ℝ, ((δ.map (· * g)).map (· ^ 2)).sum = w₂ * g ^ 2 := by
      intro g
      rw [List.map_map]
      have h2 : ((· ^ 2) ∘ (· * g) : ℝ → ℝ) = fun h => h ^ 2 * g ^ 2 := by
        funext h; simp [mul_pow]
      rw [h2, List.sum_map_mul_right, hδ1]
    simp only [this]
    rw [List.sum_map_mul_left, hγ1, mul_comm]

lemma Weights.append {γ δ : List ℝ} {w₁ w₂ : ℝ} (hγ : Weights γ w₁) (hδ : Weights δ w₂) :
    Weights (γ ++ δ) (w₁ + w₂) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact hγ.1 x hx
    · exact hδ.1 x hx
  · rw [List.map_append, List.sum_append, hγ.2, hδ.2]

lemma Weights.single {g : ℝ} (hg : 0 ≤ g) : Weights [g] (g ^ 2) := by
  refine ⟨by simpa using hg, by simp⟩

lemma Weights.replicate {n : ℕ} {g : ℝ} (hg : 0 ≤ g) : Weights (List.replicate n g) (n * g ^ 2) := by
  refine ⟨fun x hx => by rw [(List.mem_replicate.1 hx).2]; exact hg, ?_⟩
  simp [List.map_replicate, List.sum_replicate]

end Graded

namespace Graded

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {K K' : Type*} [Fintype K']

/-- Transport of the weighted record relation along an injective wire map, with the new wires
initialised to `0`. -/
lemma TransfersW.map {f : ι → κ} (hf : Function.Injective f) {c : Circ ι}
    {E : Matrix (Bits ι) K ℂ} {E' : Matrix (Bits ι) K' ℂ} {V : Matrix K' K ℂ} {w : ℝ}
    (h : TransfersW c E E' V w) :
    TransfersW (c.map f) (bemb (zeroExt f) * E) (bemb (zeroExt f) * E') V w := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := h
  refine ⟨γ, hγ0, hγ1, ?_⟩
  rw [Circ.recs_map hf, List.forall₂_map_left_iff]
  refine hγ.imp ?_
  intro R g hRg
  rw [← Matrix.mul_assoc, liftOp_mul_bemb_zeroExt hf, Matrix.mul_assoc, hRg, Matrix.mul_smul,
    Matrix.mul_assoc]

lemma Transfers.map {f : ι → κ} (hf : Function.Injective f) {c : Circ ι}
    {E : Matrix (Bits ι) K ℂ} {E' : Matrix (Bits ι) K' ℂ} {V : Matrix K' K ℂ}
    (h : Transfers c E E' V) :
    Transfers (c.map f) (bemb (zeroExt f) * E) (bemb (zeroExt f) * E') V :=
  TransfersW.map hf h

end Graded
