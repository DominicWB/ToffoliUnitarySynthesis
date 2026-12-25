import GradedSynthesis.Phys.OpAlg

/-!
# Words as fixed-length instruction strings

* `normG`: every gate is replaced by an equal gate list (of length `≤ 1`) whose gates have
  distinct wires (degenerate `CNOT a a`, `CZ a a`, Toffolis with repeated wires are rewritten).
* `libG`: the finite library of all three-qubit gates with distinct wires.
* `tmplL K₀`: the fixed template, `K₀` copies of the library. A word of length `≤ K₀` over the
  library is the masked product `maskR (tmplL K₀) bs` of the template for some mask `bs`
  (`exists_mask`).
* `execR`: the interpreter. Template gate `j` is executed controlled by instruction bit `j`
  (one clean ancilla); on the clean ancilla it acts as the selection
  `∑_b |b⟩⟨b| ⊗ maskR tm b` (`execR_intertwine`).
-/

open Matrix

namespace Graded

namespace S1

/-! ### Normalising degenerate gates -/

section Norm

variable {ι : Type*} [DecidableEq ι]

/-- Replace a gate by an equal list of gates with distinct wires. -/
def normG : Gate ι → List (Gate ι)
  | .cnot a b => if a = b then [] else [.cnot a b]
  | .cz a b => if a = b then [.z a] else [.cz a b]
  | .toffoli a b c => if a = c ∨ b = c then [] else if a = b then [.cnot a c] else [.toffoli a b c]
  | g => [g]

lemma length_normG (g : Gate ι) : (normG g).length ≤ 1 := by
  cases g <;> simp only [normG] <;> (try split_ifs) <;> simp

lemma nodup_normG (g : Gate ι) : ∀ g' ∈ normG g, g'.wires.Nodup := by
  cases g with
  | cnot a b =>
    simp only [normG]
    split_ifs with h
    · simp
    · simp [Gate.wires, h]
  | cz a b =>
    simp only [normG]
    split_ifs with h
    · simp [Gate.wires]
    · simp [Gate.wires, h]
  | toffoli a b c =>
    simp only [normG]
    split_ifs with h1 h2
    · simp
    · simp only [not_or] at h1
      simp [Gate.wires, h1.1]
    · simp only [not_or] at h1
      simp [Gate.wires, h1.1, h1.2, h2]
  | _ => simp [normG, Gate.wires]

variable [Fintype ι]

lemma listOp_single (g : Gate ι) : Circ.listOp [g] = g.op := by
  simp [Circ.listOp]

lemma listOp_normG (g : Gate ι) : Circ.listOp (normG g) = g.op := by
  cases g with
  | cnot a b =>
    simp only [normG]
    split_ifs with h
    · subst h
      rw [Gate.op_eq_mono _ rfl]
      have hf : (Gate.cnot a a).fn = id := by
        funext x; simp [Gate.fn, cnotFun]
      have hp : (Gate.cnot a a).ph = fun _ => (1 : ℂ) := rfl
      rw [hf, hp, mono_id_one]; rfl
    · exact listOp_single _
  | cz a b =>
    simp only [normG]
    split_ifs with h
    · subst h
      rw [listOp_single, Gate.op_eq_mono _ rfl, Gate.op_eq_mono _ rfl]
      congr 1
      funext x
      simp only [Gate.ph, phaseOn, czPhase, Bool.and_self]
    · exact listOp_single _
  | toffoli a b c =>
    simp only [normG]
    split_ifs with h1 h2
    · rw [Gate.op_eq_mono _ rfl]
      have hf : (Gate.toffoli a b c).fn = id := by
        funext x; simp [Gate.fn, tofFun, h1]
      have hp : (Gate.toffoli a b c).ph = fun _ => (1 : ℂ) := rfl
      rw [hf, hp, mono_id_one]; rfl
    · subst h2
      simp only [not_or] at h1
      rw [listOp_single, Gate.op_eq_mono _ rfl, Gate.op_eq_mono _ rfl]
      congr 1
      funext x
      simp [Gate.fn, tofFun, cnotFun, h1.1]
    · exact listOp_single _
  | _ => exact listOp_single _

/-- Normalised gate lists. -/
def normL (gs : List (Gate ι)) : List (Gate ι) := gs.flatMap normG

lemma listOp_normL (gs : List (Gate ι)) : Circ.listOp (normL gs) = Circ.listOp gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [normL, List.flatMap_cons, Circ.listOp_append, ← normL, ih, listOp_normG]
    rfl

lemma length_normL (gs : List (Gate ι)) : (normL gs).length ≤ gs.length := by
  induction gs with
  | nil => simp [normL]
  | cons g gs ih =>
    rw [normL, List.flatMap_cons, List.length_append, ← normL, List.length_cons]
    have := length_normG g
    omega

lemma nodup_normL (gs : List (Gate ι)) : ∀ g ∈ normL gs, g.wires.Nodup := by
  intro g hg
  simp only [normL, List.mem_flatMap] at hg
  obtain ⟨g₀, -, hg⟩ := hg
  exact nodup_normG g₀ g hg

end Norm

/-! ### The gate library on three wires -/

/-- All gates on three wires. -/
def allGates : List (Gate (Fin 3)) :=
  (List.finRange 3).map Gate.h ++ (List.finRange 3).map Gate.x ++
    (List.finRange 3).map Gate.z ++ (List.finRange 3).map Gate.s ++
    (List.finRange 3).map Gate.sdg ++ (List.finRange 3).map Gate.t ++
    (List.finRange 3).map Gate.tdg ++
    ((List.finRange 3).flatMap fun a => (List.finRange 3).map (Gate.cnot a)) ++
    ((List.finRange 3).flatMap fun a => (List.finRange 3).map (Gate.cz a)) ++
    ((List.finRange 3).flatMap fun a => (List.finRange 3).flatMap fun b =>
      (List.finRange 3).map (Gate.toffoli a b))

lemma mem_allGates (g : Gate (Fin 3)) : g ∈ allGates := by
  cases g <;> simp [allGates]

/-- The library: all three-wire gates with distinct wires. -/
def libG : List (Gate (Fin 3)) := allGates.filter fun g => decide g.wires.Nodup

lemma mem_libG {g : Gate (Fin 3)} (hg : g.wires.Nodup) : g ∈ libG := by
  simp [libG, mem_allGates, hg]

lemma nodup_of_mem_libG {g : Gate (Fin 3)} (hg : g ∈ libG) : g.wires.Nodup := by
  simp only [libG, List.mem_filter, decide_eq_true_eq] at hg
  exact hg.2

/-- The template: `K₀` copies of the library. -/
def tmplL (K₀ : ℕ) : List (Gate (Fin 3)) := (List.replicate K₀ libG).flatten

lemma tmplL_succ (K₀ : ℕ) : tmplL (K₀ + 1) = libG ++ tmplL K₀ := by
  simp [tmplL, List.replicate_succ]

lemma length_tmplL (K₀ : ℕ) : (tmplL K₀).length = K₀ * libG.length := by
  induction K₀ with
  | zero => simp [tmplL]
  | succ K₀ ih => rw [tmplL_succ, List.length_append, ih]; ring

lemma nodup_of_mem_tmplL {K₀ : ℕ} {g : Gate (Fin 3)} (hg : g ∈ tmplL K₀) : g.wires.Nodup := by
  simp only [tmplL, List.mem_flatten, List.mem_replicate] at hg
  obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hg
  exact nodup_of_mem_libG hl

/-! ### Masked products of the template -/

section Mask

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product of the template gates selected by a mask (applied left to right). -/
noncomputable def maskR : List (Gate ι) → List Bool → Op ι
  | g :: tm, b :: bs => maskR tm bs * (if b then g.op else 1)
  | _, _ => 1

@[simp] lemma maskR_nil_left (bs : List Bool) : maskR ([] : List (Gate ι)) bs = 1 := by
  cases bs <;> rfl

@[simp] lemma maskR_nil_right (tm : List (Gate ι)) : maskR tm [] = 1 := by
  cases tm <;> rfl

lemma maskR_cons (g : Gate ι) (tm : List (Gate ι)) (b : Bool) (bs : List Bool) :
    maskR (g :: tm) (b :: bs) = maskR tm bs * (if b then g.op else 1) := rfl

lemma maskR_append (tm₁ tm₂ : List (Gate ι)) (bs₁ bs₂ : List Bool)
    (h : bs₁.length = tm₁.length) :
    maskR (tm₁ ++ tm₂) (bs₁ ++ bs₂) = maskR tm₂ bs₂ * maskR tm₁ bs₁ := by
  induction tm₁ generalizing bs₁ with
  | nil =>
    have : bs₁ = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this; simp
  | cons g tm ih =>
    cases bs₁ with
    | nil => simp at h
    | cons b bs =>
      simp only [List.cons_append, maskR_cons]
      rw [ih bs (by simpa using h), Matrix.mul_assoc]

lemma maskR_replicate_false (tm : List (Gate ι)) (n : ℕ) :
    maskR tm (List.replicate n false) = 1 := by
  induction tm generalizing n with
  | nil => simp
  | cons g tm ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.replicate_succ, maskR_cons, ih]
      simp

lemma exists_mask_one {lib : List (Gate ι)} {g : Gate ι} (hg : g ∈ lib) :
    ∃ bs : List Bool, bs.length = lib.length ∧ maskR lib bs = g.op := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
  refine ⟨List.replicate s.length false ++ true :: List.replicate t.length false, ?_, ?_⟩
  · simp
  · rw [maskR_append _ _ _ _ (by simp), maskR_cons, maskR_replicate_false,
      maskR_replicate_false]
    simp

end Mask

/-- **Words as masks.** Every word of length `≤ K₀` over the library is a masked product of the
template. -/
theorem exists_mask (K₀ : ℕ) (gs : List (Gate (Fin 3))) (hgs : ∀ g ∈ gs, g ∈ libG)
    (hlen : gs.length ≤ K₀) :
    ∃ bs : List Bool, bs.length = (tmplL K₀).length ∧ maskR (tmplL K₀) bs = Circ.listOp gs := by
  induction K₀ generalizing gs with
  | zero =>
    have : gs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[], by simp [tmplL], by simp [Circ.listOp]⟩
  | succ K₀ ih =>
    cases gs with
    | nil =>
      refine ⟨List.replicate (tmplL (K₀ + 1)).length false, by simp, ?_⟩
      rw [maskR_replicate_false]; rfl
    | cons g gs =>
      obtain ⟨bs₁, h1, e1⟩ := exists_mask_one (hgs g List.mem_cons_self)
      obtain ⟨bs₂, h2, e2⟩ := ih gs (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
        (by simp at hlen; omega)
      refine ⟨bs₁ ++ bs₂, ?_, ?_⟩
      · rw [tmplL_succ, List.length_append, List.length_append, h1, h2]
      · rw [tmplL_succ, maskR_append _ _ _ _ h1, e1, e2]
        rfl

/-- Words from the scalar synthesis lemma, normalised, are masked products of the template. -/
theorem exists_mask_word (K₀ : ℕ) (gs : List (Gate (Fin 3))) (hlen : gs.length ≤ K₀) :
    ∃ bs : List Bool, bs.length = (tmplL K₀).length ∧
      maskR (tmplL K₀) bs = Circ.listOp gs := by
  obtain ⟨bs, h1, h2⟩ := exists_mask K₀ (normL gs) (fun g hg => mem_libG (nodup_normL gs g hg))
    ((length_normL gs).trans hlen)
  exact ⟨bs, h1, by rw [h2, listOp_normL]⟩

/-! ### The interpreter -/

/-- Wires of the interpreter: instruction bits, three signal wires, one clean ancilla. -/
abbrev EW (K : ℕ) := (Fin K ⊕ Fin 3) ⊕ Unit

/-- The signal wires. -/
def sigE {K : ℕ} (s : Fin 3) : EW K := .inl (.inr s)

/-- Template gate `j` controlled by instruction bit `cs[j]`. -/
def execR {K : ℕ} : List (Gate (Fin 3)) → List (Fin K) → List (Gate (EW K))
  | g :: tm, i :: cs => (g.map sigE).ctrl (.inl (.inl i)) (.inr ()) ++ execR tm cs
  | _, _ => []

lemma cost_execR {K : ℕ} (tm : List (Gate (Fin 3))) (cs : List (Fin K)) :
    ((execR tm cs).map Gate.cost).sum ≤ 3 * tm.length := by
  induction tm generalizing cs with
  | nil => cases cs <;> simp [execR]
  | cons g tm ih =>
    cases cs with
    | nil => simp [execR]
    | cons i cs =>
      simp only [execR, List.map_append, List.sum_append, List.length_cons]
      have h1 := Gate.ctrl_cost_le (ι := EW K) (.inl (.inl i)) (.inr ()) (g.map sigE)
      have h2 := ih cs
      omega

lemma sigE_injective {K : ℕ} : Function.Injective (sigE (K := K)) := by
  intro a b h; simpa [sigE] using h

/-- One controlled template gate. -/
lemma ctrl_one_intertwine {K : ℕ} (g : Gate (Fin 3)) (hg : g.wires.Nodup) (i : Fin K) :
    Circ.listOp ((g.map sigE).ctrl (.inl (.inl i)) (.inr ())) *
        (bemb (zeroExt (Sum.inl : Fin K ⊕ Fin 3 → EW K)) : Matrix _ _ ℂ) =
      bemb (zeroExt Sum.inl) * selOpG fun b => if b i then g.op else 1 := by
  have hq : ∀ p : Fin K ⊕ Fin 3, (Sum.inl p : EW K) ≠ .inr () := fun p h => by cases h
  have hcw : (.inl (.inl i) : EW K) ∉ (g.map sigE).wires := by
    rw [wires_map, List.mem_map]
    rintro ⟨s, -, hs⟩
    simp [sigE] at hs
  have hqw : (.inr () : EW K) ∉ (g.map sigE).wires := by
    rw [wires_map, List.mem_map]
    rintro ⟨s, -, hs⟩
    simp [sigE] at hs
  have hnd : (g.map (sigE (K := K))).wires.Nodup := by
    rw [wires_map]; exact hg.map sigE_injective
  have hsig : (sigE : Fin 3 → EW K) = Sum.inl ∘ Sum.inr := rfl
  rw [← proj_false_mul_bemb_zeroExt (.inr ()) hq, ← Matrix.mul_assoc,
    listOp_ctrl _ hcw hqw hnd (by simp), Matrix.mul_assoc, proj_false_mul_bemb_zeroExt _ hq,
    Gate.op_map sigE_injective, hsig, liftOp_comp Sum.inl_injective Sum.inr_injective,
    show (Sum.inl (Sum.inl i) : EW K) = Sum.inl (Sum.inl i : Fin K ⊕ Fin 3) from rfl,
    ← liftOp_ctrlOp Sum.inl_injective, liftOp_mul_bemb_zeroExt Sum.inl_injective,
    ctrlOp_inl_liftOp_inr]

/-- **The interpreter.** On a clean ancilla the controlled template is the selection of the
masked products. -/
theorem execR_intertwine {K : ℕ} (tm : List (Gate (Fin 3))) (htm : ∀ g ∈ tm, g.wires.Nodup)
    (cs : List (Fin K)) :
    Circ.listOp (execR tm cs) * (bemb (zeroExt (Sum.inl : Fin K ⊕ Fin 3 → EW K)) : Matrix _ _ ℂ) =
      bemb (zeroExt Sum.inl) * selOpG fun b => maskR tm (cs.map b) := by
  induction tm generalizing cs with
  | nil =>
    cases cs <;> simp [execR, Circ.listOp, selOpG_one]
  | cons g tm ih =>
    cases cs with
    | nil => simp [execR, Circ.listOp, selOpG_one]
    | cons i cs =>
      rw [execR, Circ.listOp_append, Matrix.mul_assoc,
        ctrl_one_intertwine g (htm g List.mem_cons_self) i, ← Matrix.mul_assoc,
        ih (fun g' hg' => htm g' (List.mem_cons_of_mem _ hg')) cs, Matrix.mul_assoc,
        selOpG_mul]
      rfl

end S1

end Graded
