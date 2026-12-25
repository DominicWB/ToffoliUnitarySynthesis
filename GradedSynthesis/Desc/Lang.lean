import GradedSynthesis.Semantics.Teleport
import GradedSynthesis.Semantics.Pauli

/-!
# Descriptions of adaptive circuits (Theorem 1.2: the returned description)

A circuit `Circ ι` of this project is a decision tree: it branches on every measurement outcome,
so writing it out costs a separate gate list for every measurement record. The compiler of
Theorem 1.2 returns instead a **description** (`Desc ι`): a straight-line program of

* gate lists (`Desc.gates`),
* teleportation steps with a **correction rule** (`Desc.tele m a r o cs`): the Bell measurement
  of the register `a` with the resource half `r` (outcome `v` on `a`, `u` on `r`, both reset),
  then the conditional gates `(f, g) ∈ cs`, where the gate `g` is applied if and only if the
  binary polynomial `f` of degree at most two (`Form`) takes the value one on the record
  `(u, v)`, and finally the move of the output half `o` back onto `a`;
* sequential composition (`Desc.seq`).

`Desc.circ` is the semantics: the decision tree of the description. A teleportation step is
exactly `Circ.teleport a r o corr` with `corr u v = selG cs (u, v)`, so its records are given by
the existing teleportation lemmas.

`Desc.size` counts gates, register wires, conditional gates and the monomials of their
polynomials; each is one symbol of `O(log |ι| + log m)` bits. The description contains the
correction rules, not their values on every record (manuscript, Section 12, "Writing the
description").

`Describes c s`: a description of size at most `s` whose semantics is the circuit `c` (data, so that the compiler's description is an explicit term). It is built by the circuit
combinators (`ofList`, `seq`, `map`, `teleport` with a correction rule given by binary
polynomials); statements use `Nonempty (Describes c s)`.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

/-! ### Binary polynomials of degree at most two in the record bits -/

/-- A binary polynomial of degree at most two in the bits `R`:
`const ⊕ (⊕_{i ∈ lin} r_i) ⊕ (⊕_{(i, j) ∈ quad} r_i r_j)`. -/
structure Form (R : Type*) where
  const : Bool
  lin : List R
  quad : List (R × R)

namespace Form

variable {R : Type*}

/-- The value in `ZMod 2`. -/
def val (f : Form R) (r : Bits R) : ZMod 2 :=
  bv f.const + (f.lin.map fun i => bv (r i)).sum + (f.quad.map fun p => bv (r p.1) * bv (r p.2)).sum

/-- The value as a bit. -/
def eval (f : Form R) (r : Bits R) : Bool := decide (f.val r = 1)

/-- The number of symbols: one for the constant and one per monomial. -/
def size (f : Form R) : ℕ := 1 + f.lin.length + f.quad.length

/-- The constant one. -/
def one : Form R := ⟨true, [], []⟩

/-- One record bit. -/
def bit (i : R) : Form R := ⟨false, [i], []⟩

/-- The sum of two polynomials. -/
def add (f g : Form R) : Form R := ⟨xor f.const g.const, f.lin ++ g.lin, f.quad ++ g.quad⟩

lemma decide_bv_eq_one (b : Bool) : decide (bv b = 1) = b := by cases b <;> decide

lemma bv_xor (a b : Bool) : bv (xor a b) = bv a + bv b := by
  cases a <;> cases b <;> decide

lemma decide_add_eq_one (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

@[simp] lemma eval_one (r : Bits R) : (one : Form R).eval r = true := by
  simp [eval, val, one]

@[simp] lemma eval_bit (i : R) (r : Bits R) : (bit i).eval r = r i := by
  simp only [eval, val, bit, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bv_false,
    add_zero, zero_add]
  exact decide_bv_eq_one _

lemma val_add (f g : Form R) (r : Bits R) : (add f g).val r = f.val r + g.val r := by
  simp only [val, add, bv_xor, List.map_append, List.sum_append]
  ring

@[simp] lemma eval_add (f g : Form R) (r : Bits R) :
    (add f g).eval r = xor (f.eval r) (g.eval r) := by
  simp only [eval, val_add, decide_add_eq_one]

@[simp] lemma size_one : (one : Form R).size = 1 := rfl

@[simp] lemma size_bit (i : R) : (bit i).size = 2 := rfl

lemma size_add (f g : Form R) : (add f g).size ≤ f.size + g.size := by
  simp only [size, add, List.length_append]
  omega

/-! #### Rows of binary matrices and quadratic forms -/

lemma sum_map_filter {α β : Type*} [AddCommMonoid β] (l : List α) (p : α → Bool) (g : α → β) :
    ((l.filter p).map g).sum = (l.map fun a => if p a then g a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [List.filter_cons, h, ih]

lemma ite_eq_mul (a b : ZMod 2) : (if a = 1 then b else 0) = a * b := by
  rcases zmod2_cases a with rfl | rfl <;> simp

lemma sum_finRange_filter {m : ℕ} (M : Fin m → ZMod 2) (g : Fin m → ZMod 2) :
    (((List.finRange m).filter fun j => M j = 1).map g).sum = ∑ j, M j * g j := by
  rw [sum_map_filter, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [decide_eq_true_eq]
  exact ite_eq_mul _ _

/-- Row `k` of the binary matrix `M`, as a linear form in the bits `emb j`. -/
def linRow {m : ℕ} (emb : Fin m → R) (M : Matrix (Fin m) (Fin m) (ZMod 2)) (k : Fin m) : Form R :=
  ⟨false, ((List.finRange m).filter fun j => M k j = 1).map emb, []⟩

lemma val_linRow {m : ℕ} (emb : Fin m → R) (M : Matrix (Fin m) (Fin m) (ZMod 2)) (k : Fin m)
    (r : Bits R) : (linRow emb M k).val r = ∑ j, M k j * bv (r (emb j)) := by
  simp only [val, linRow, List.map_nil, List.sum_nil, bv_false, zero_add, add_zero, List.map_map]
  exact sum_finRange_filter (M k) (fun j => bv (r (emb j)))

lemma size_linRow {m : ℕ} (emb : Fin m → R) (M : Matrix (Fin m) (Fin m) (ZMod 2)) (k : Fin m) :
    (linRow emb M k).size ≤ 1 + m := by
  simp only [size, linRow, List.length_map, List.length_nil, add_zero]
  have := List.length_filter_le (fun j => decide (M k j = 1)) (List.finRange m)
  rw [List.length_finRange] at this
  omega

/-- The quadratic form `xᵀ Q x` in the bits `x_i = emb i`. -/
def quadF {m : ℕ} (emb : Fin m → R) (Q : Matrix (Fin m) (Fin m) (ZMod 2)) : Form R :=
  ⟨false, [], (List.finRange m).flatMap fun i =>
    ((List.finRange m).filter fun j => Q i j = 1).map fun j => (emb i, emb j)⟩

lemma sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma val_quadF {m : ℕ} (emb : Fin m → R) (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (r : Bits R) :
    (quadF emb Q).val r = ∑ i, ∑ j, Q i j * bv (r (emb i)) * bv (r (emb j)) := by
  simp only [val, quadF, List.map_nil, List.sum_nil, bv_false, zero_add, List.map_flatMap]
  rw [sum_flatMap, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [List.map_map]
  have := sum_finRange_filter (Q i) (fun j => bv (r (emb i)) * bv (r (emb j)))
  simp only [Function.comp_def] at this ⊢
  rw [this]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma size_quadF {m : ℕ} (emb : Fin m → R) (Q : Matrix (Fin m) (Fin m) (ZMod 2)) :
    (quadF emb Q).size ≤ 1 + m * m := by
  simp only [size, quadF, List.length_nil, add_zero, List.length_flatMap, List.length_map]
  have h : ∀ i ∈ List.finRange m,
      ((List.finRange m).filter fun j => decide (Q i j = 1)).length ≤ m := by
    intro i _
    have := List.length_filter_le (fun j => decide (Q i j = 1)) (List.finRange m)
    rwa [List.length_finRange] at this
  have h2 := List.sum_le_card_nsmul ((List.finRange m).map fun i =>
    ((List.finRange m).filter fun j => decide (Q i j = 1)).length) m (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact h i hi)
  simp only [List.length_map, List.length_finRange, smul_eq_mul] at h2
  omega

end Form

/-! ### Teleportation records and the linear and quadratic forms of the corrections -/

/-- The record of one teleportation: bit `inl k` is the outcome `u k` on the resource half,
bit `inr k` the outcome `v k` on the teleported register. -/
def teleRec {m : ℕ} (u v : Bits (Fin m)) : Bits (Fin m ⊕ Fin m) := Sum.elim u v

@[simp] lemma teleRec_inl {m : ℕ} (u v : Bits (Fin m)) (k : Fin m) : teleRec u v (Sum.inl k) = u k :=
  rfl

@[simp] lemma teleRec_inr {m : ℕ} (u v : Bits (Fin m)) (k : Fin m) : teleRec u v (Sum.inr k) = v k :=
  rfl

/-- The record bit `u_k`. -/
def uBit {m : ℕ} (k : Fin m) : Form (Fin m ⊕ Fin m) := Form.bit (Sum.inl k)

/-- The record bit `v_k`. -/
def vBit {m : ℕ} (k : Fin m) : Form (Fin m ⊕ Fin m) := Form.bit (Sum.inr k)

/-- The bit `(M u)_k`, linear in the record. -/
def uRow {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) (k : Fin m) : Form (Fin m ⊕ Fin m) :=
  Form.linRow Sum.inl M k

/-- The bit `uᵀ Q u`, quadratic in the record. -/
def uQuad {m : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2)) : Form (Fin m ⊕ Fin m) :=
  Form.quadF Sum.inl Q

@[simp] lemma eval_uBit {m : ℕ} (k : Fin m) (u v : Bits (Fin m)) :
    (uBit k).eval (teleRec u v) = u k := by simp [uBit]

@[simp] lemma eval_vBit {m : ℕ} (k : Fin m) (u v : Bits (Fin m)) :
    (vBit k).eval (teleRec u v) = v k := by simp [vBit]

@[simp] lemma eval_uRow {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) (k : Fin m)
    (u v : Bits (Fin m)) : (uRow M k).eval (teleRec u v) = matVecBits M u k := by
  simp only [uRow, Form.eval, Form.val_linRow, teleRec_inl, matVecBits]

@[simp] lemma eval_uQuad {m : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m)) :
    (uQuad Q).eval (teleRec u v) = decide (zquad Q u = 1) := by
  unfold uQuad Form.eval
  rw [Form.val_quadF]
  rfl

lemma size_uRow {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) (k : Fin m) :
    (uRow M k).size ≤ 1 + m := Form.size_linRow _ _ _

lemma size_uQuad {m : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2)) : (uQuad Q).size ≤ 1 + m * m :=
  Form.size_quadF _ _

/-! ### Conditional gates -/

/-- A conditional gate: the gate is applied iff the polynomial takes the value one. -/
abbrev CGate (ι R : Type*) := Form R × Gate ι

variable {ι κ R : Type*}

/-- **The gates selected by a correction rule** on a record. -/
def selG (cs : List (CGate ι R)) (r : Bits R) : List (Gate ι) :=
  cs.flatMap fun c => if c.1.eval r then [c.2] else []

/-- The size of a correction rule: one symbol per gate and the symbols of its polynomial. -/
def csize (cs : List (CGate ι R)) : ℕ := (cs.map fun c => 1 + c.1.size).sum

/-- Unconditional gates. -/
def alwaysL (l : List (Gate ι)) : List (CGate ι R) := l.map fun g => (Form.one, g)

/-- Gates under one common condition. -/
def condL (f : Form R) (l : List (Gate ι)) : List (CGate ι R) := l.map fun g => (f, g)

@[simp] lemma selG_nil (r : Bits R) : selG ([] : List (CGate ι R)) r = [] := rfl

lemma selG_cons (c : CGate ι R) (cs : List (CGate ι R)) (r : Bits R) :
    selG (c :: cs) r = (if c.1.eval r then [c.2] else []) ++ selG cs r := rfl

@[simp] lemma selG_append (cs ds : List (CGate ι R)) (r : Bits R) :
    selG (cs ++ ds) r = selG cs r ++ selG ds r := by
  simp [selG, List.flatMap_append]

lemma selG_flatMap {α : Type*} (l : List α) (h : α → List (CGate ι R)) (r : Bits R) :
    selG (l.flatMap h) r = l.flatMap fun a => selG (h a) r := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

@[simp] lemma selG_reverse (cs : List (CGate ι R)) (r : Bits R) :
    selG cs.reverse r = (selG cs r).reverse := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.reverse_cons, selG_append, ih, selG_cons c cs, List.reverse_append]
    congr 1
    simp only [selG, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split_ifs <;> rfl

@[simp] lemma selG_alwaysL (l : List (Gate ι)) (r : Bits R) : selG (alwaysL l : List (CGate ι R)) r = l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [alwaysL, List.map_cons] at ih ⊢
    rw [selG_cons, ih]
    simp

@[simp] lemma selG_condL (f : Form R) (l : List (Gate ι)) (r : Bits R) :
    selG (condL f l) r = if f.eval r then l else [] := by
  induction l with
  | nil => simp [condL]
  | cons g l ih =>
    simp only [condL, List.map_cons] at ih ⊢
    rw [selG_cons, ih]
    split_ifs <;> simp

/-- A conditional gate for every element of a list: `(l.filter p).map g`. -/
lemma selG_map_cond {α : Type*} (l : List α) (F : α → Form R) (g : α → Gate ι) (r : Bits R) :
    selG (l.map fun a => (F a, g a)) r = (l.filter fun a => (F a).eval r).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, selG_cons, ih]
    by_cases h : (F a).eval r <;> simp [h]

lemma selG_map_gate (f : ι → κ) (cs : List (CGate ι R)) (r : Bits R) :
    selG (cs.map fun c => (c.1, c.2.map f)) r = (selG cs r).map (Gate.map f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, selG_cons, ih, selG_cons, List.map_append]
    split_ifs <;> rfl

@[simp] lemma csize_nil : csize ([] : List (CGate ι R)) = 0 := rfl

@[simp] lemma csize_cons (c : CGate ι R) (cs : List (CGate ι R)) :
    csize (c :: cs) = 1 + c.1.size + csize cs := by
  simp [csize]

@[simp] lemma csize_append (cs ds : List (CGate ι R)) : csize (cs ++ ds) = csize cs + csize ds := by
  simp [csize]

@[simp] lemma csize_reverse (cs : List (CGate ι R)) : csize cs.reverse = csize cs := by
  simp [csize, List.map_reverse, List.sum_reverse]

lemma csize_flatMap {α : Type*} (l : List α) (h : α → List (CGate ι R)) :
    csize (l.flatMap h) = (l.map fun a => csize (h a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

@[simp] lemma csize_alwaysL (l : List (Gate ι)) : csize (alwaysL l : List (CGate ι R)) = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [alwaysL, List.map_cons] at ih ⊢
    rw [csize_cons, ih]
    simp only [Form.size_one, List.length_cons]
    ring

@[simp] lemma csize_condL (f : Form R) (l : List (Gate ι)) :
    csize (condL f l) = l.length * (1 + f.size) := by
  induction l with
  | nil => simp [condL]
  | cons g l ih =>
    simp only [condL, List.map_cons] at ih ⊢
    rw [csize_cons, ih]
    simp only [List.length_cons]
    ring

lemma csize_map_gate (f : ι → κ) (cs : List (CGate ι R)) :
    csize (cs.map fun c => (c.1, c.2.map f)) = csize cs := by
  simp [csize, List.map_map, Function.comp_def]

/-- **A bound on the size of a correction rule** whose polynomials have at most `B` symbols. -/
lemma csize_le (cs : List (CGate ι R)) {B : ℕ} (h : ∀ c ∈ cs, c.1.size ≤ B) :
    csize cs ≤ cs.length * (1 + B) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [csize_cons, List.length_cons]
    have h1 := h c (List.mem_cons_self ..)
    have h2 := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    nlinarith

lemma csize_map_le {α : Type*} (l : List α) (F : α → Form R) (g : α → Gate ι) {B : ℕ}
    (h : ∀ a ∈ l, (F a).size ≤ B) : csize (l.map fun a => (F a, g a)) ≤ l.length * (1 + B) := by
  refine (csize_le _ ?_).trans (by rw [List.length_map])
  intro c hc
  simp only [List.mem_map] at hc
  obtain ⟨a, ha, rfl⟩ := hc
  exact h a ha

/-! ### Wire renaming of the register gates -/

namespace Circ

variable [DecidableEq ι] [DecidableEq κ]

lemma map_cxReg {m : ℕ} (f : ι → κ) (a b : Fin m → ι) :
    (Circ.cxReg a b).map (Gate.map f) = Circ.cxReg (f ∘ a) (f ∘ b) := by
  simp [Circ.cxReg, Circ.cnotOf, Gate.map, List.map_map, Function.comp_def]

lemma map_hReg {m : ℕ} (f : ι → κ) (a : Fin m → ι) :
    (Circ.hReg a).map (Gate.map f) = Circ.hReg (f ∘ a) := by
  simp [Circ.hReg, Circ.hLayer, Gate.map, List.map_ofFn, Function.comp_def]

lemma map_moveReg {m : ℕ} (f : ι → κ) (o a : Fin m → ι) :
    (Circ.moveReg o a).map (Gate.map f) = Circ.moveReg (f ∘ o) (f ∘ a) := by
  simp only [Circ.moveReg, List.map_append, map_cxReg]

lemma map_measRegReset (f : ι → κ) :
    ∀ (m : ℕ) (r : Fin m → ι) (k : Bits (Fin m) → Circ ι),
      (Circ.measRegReset m r k).map f = Circ.measRegReset m (f ∘ r) fun o => (k o).map f
  | 0, _, _ => rfl
  | m + 1, r, k => by
    simp only [Circ.measRegReset, Circ.map, Gate.map]
    rw [map_measRegReset f m, map_measRegReset f m]
    rfl

/-- **Wire renaming of a teleportation.** -/
lemma map_teleport {m : ℕ} (f : ι → κ) (a r o : Fin m → ι)
    (corr : Bits (Fin m) → Bits (Fin m) → List (Gate ι)) :
    (Circ.teleport a r o corr).map f =
      Circ.teleport (f ∘ a) (f ∘ r) (f ∘ o) fun u v => (corr u v).map (Gate.map f) := by
  unfold Circ.teleport Circ.bellMeasure
  rw [Circ.map_seq, Circ.map_ofList, map_measRegReset]
  simp only [List.map_append, map_cxReg, map_hReg]
  congr 1
  congr 1
  funext v
  rw [map_measRegReset]
  congr 1
  funext u
  rw [Circ.map_ofList, List.map_append, map_moveReg]

end Circ

/-! ### Descriptions -/

/-- **A description of an adaptive circuit**: gate lists, teleportations with correction rules
given by binary polynomials of degree at most two in their records, and sequencing. -/
inductive Desc (ι : Type*) where
  | gates (l : List (Gate ι)) : Desc ι
  | tele (m : ℕ) (a r o : Fin m → ι) (cs : List (CGate ι (Fin m ⊕ Fin m))) : Desc ι
  | seq (D₁ D₂ : Desc ι) : Desc ι

namespace Desc

variable [DecidableEq ι] [DecidableEq κ]

/-- **The semantics of a description**: its decision tree. -/
def circ : Desc ι → Circ ι
  | gates l => Circ.ofList l
  | tele _ a r o cs => Circ.teleport a r o fun u v => selG cs (teleRec u v)
  | seq D₁ D₂ => (circ D₁).seq (circ D₂)

/-- **The size of a description** (number of symbols). -/
def size : Desc ι → ℕ
  | gates l => l.length
  | tele m _ _ _ cs => 3 * m + csize cs
  | seq D₁ D₂ => size D₁ + size D₂

/-- Wire renaming. -/
def map (f : ι → κ) : Desc ι → Desc κ
  | gates l => gates (l.map (Gate.map f))
  | tele m a r o cs => tele m (f ∘ a) (f ∘ r) (f ∘ o) (cs.map fun c => (c.1, c.2.map f))
  | seq D₁ D₂ => seq (map f D₁) (map f D₂)

lemma circ_map (f : ι → κ) (D : Desc ι) : (D.map f).circ = D.circ.map f := by
  induction D with
  | gates l => simp [map, circ, Circ.map_ofList]
  | tele m a r o cs =>
    simp only [map, circ, Circ.map_teleport]
    congr 1
    funext u v
    rw [selG_map_gate]
  | seq D₁ D₂ ih₁ ih₂ => simp [map, circ, ih₁, ih₂, Circ.map_seq]

lemma size_map (f : ι → κ) (D : Desc ι) : (D.map f).size = D.size := by
  induction D with
  | gates l => simp [map, size]
  | tele m a r o cs => simp [map, size, csize_map_gate]
  | seq D₁ D₂ ih₁ ih₂ => simp [map, size, ih₁, ih₂]

end Desc

/-! ### Describable circuits -/

/-- **A description of the circuit `c` of size at most `s`** (carrying the
description `D` itself, whose semantics is `c`). Statements use `Nonempty (Describes c s)`. -/
structure Describes [DecidableEq ι] (c : Circ ι) (s : ℝ) where
  /-- The description. -/
  D : Desc ι
  circ_eq : D.circ = c
  size_le : (D.size : ℝ) ≤ s

namespace Describes

variable [DecidableEq ι] [DecidableEq κ]

lemma nonneg {c : Circ ι} {s : ℝ} (h : Describes c s) : 0 ≤ s :=
  (Nat.cast_nonneg _).trans h.size_le

def mono {c : Circ ι} {s t : ℝ} (h : Describes c s) (hst : s ≤ t) : Describes c t :=
  ⟨h.D, h.circ_eq, h.size_le.trans hst⟩

@[simp] lemma mono_D {c : Circ ι} {s t : ℝ} (h : Describes c s) (hst : s ≤ t) :
    (h.mono hst).D = h.D := rfl

def ofList (l : List (Gate ι)) : Describes (Circ.ofList l) l.length :=
  ⟨Desc.gates l, rfl, le_rfl⟩

def stop : Describes (Circ.stop : Circ ι) 0 :=
  ⟨Desc.gates [], rfl, by simp [Desc.size]⟩

def seq {c d : Circ ι} {s t : ℝ} (hc : Describes c s) (hd : Describes d t) :
    Describes (c.seq d) (s + t) :=
  ⟨Desc.seq hc.D hd.D, by rw [Desc.circ, hc.circ_eq, hd.circ_eq], by
    have h1 := hc.size_le
    have h2 := hd.size_le
    simp only [Desc.size, Nat.cast_add]
    linarith⟩

def map {c : Circ ι} {s : ℝ} (f : ι → κ) (hc : Describes c s) : Describes (c.map f) s :=
  ⟨hc.D.map f, by rw [Desc.circ_map, hc.circ_eq], by rw [Desc.size_map]; exact hc.size_le⟩

/-- **A teleportation whose correction rule is given by binary polynomials.** -/
def teleport {m : ℕ} (a r o : Fin m → ι) {corr : Bits (Fin m) → Bits (Fin m) → List (Gate ι)}
    (cs : List (CGate ι (Fin m ⊕ Fin m))) (h : ∀ u v, corr u v = selG cs (teleRec u v)) :
    Describes (Circ.teleport a r o corr) ((3 * m + csize cs : ℕ) : ℝ) := by
  refine ⟨Desc.tele m a r o cs, ?_, le_rfl⟩
  simp only [Desc.circ]
  congr 1
  funext u v
  exact (h u v).symm

def ofList_seq {d : Circ ι} {t : ℝ} (l : List (Gate ι)) (hd : Describes d t) :
    Describes ((Circ.ofList l).seq d) (l.length + t) := (ofList l).seq hd

end Describes

end Graded
