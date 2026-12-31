import GradedSynthesis.Walsh.Seed
import GradedSynthesis.Semantics.Decoder

/-!
# Reversible arithmetic in `GF(2^q)` and Horner evaluation (Lemma A.1)

Field elements are stored in the polynomial basis `1, α, …, α^{q-1}` of `Walsh.gfBasis`
(`gfPhi_eq`). All circuits here are lists of CNOT and Toffoli gates.

* `bv_listFn_xor`: a list of CNOT and Toffoli gates in which no control is a target XORs the
  control values into the targets.
* `mulAddL x y c h a` (**multiply-add**): Toffolis write the convolution
  `c_k = ⊕_{i+j=k} x_i y_j` into a clean register of `2q` wires, then CNOTs add the reduction
  `⊕_k R_{bk} c_k` (with the public columns `R_{bk} = [α^k]_b`) and the addend `a` into `h`:
  `h ↦ h + a + x y` in `GF(2^q)` (`gfPhi_mulAdd`). It uses `q²` Toffolis and at most `2q² + q`
  CNOTs (`length_mulAddL_le`).
* `HornerWires`, `evL` (**Horner evaluation**): fresh registers `h_j` (`j ≤ m`) and `c_j` (`j < m`);
  the steps `h_j = a_j + x h_{j+1}` from `j = m-1` down to `0`. On clean work
  `h_0 = Σ_j a_j x^j` (`gfPhi_evL`), so the bit `h_{0,0}` is `gfBit (polyEval a x)`
  (`bv_evL_bit`). Only the work registers are changed (`listFn_evL_of_not_work`).
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

/-! ### Lists of CNOT and Toffoli gates -/

section XorLin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A CNOT or a Toffoli gate whose controls differ from its target. -/
def XGate : Gate ι → Prop
  | .cnot c t => c ≠ t
  | .toffoli c₁ c₂ t => c₁ ≠ t ∧ c₂ ≠ t
  | _ => False

/-- The value XORed into the target. -/
def xval (g : Gate ι) (z : Bits ι) : ZMod 2 :=
  match g with
  | .cnot c _ => bv (z c)
  | .toffoli c₁ c₂ _ => bv (z c₁) * bv (z c₂)
  | _ => 0

/-- The controls. -/
def xctl : Gate ι → List ι
  | .cnot c _ => [c]
  | .toffoli c₁ c₂ _ => [c₁, c₂]
  | _ => []

lemma bv_fn_xgate {g : Gate ι} (hg : XGate g) (z : Bits ι) (v : ι) :
    bv (g.fn z v) = bv (z v) + if v ∈ g.targets then xval g z else 0 := by
  cases g with
  | cnot c t =>
    simp only [XGate] at hg
    simp only [Gate.fn, cnotFun, hg, if_false, Gate.targets, List.mem_singleton, xval]
    by_cases hv : v = t
    · subst hv; simp [bv_xor]
    · simp [hv]
  | toffoli c₁ c₂ t =>
    simp only [XGate] at hg
    simp only [Gate.fn, tofFun, hg.1, hg.2, or_self, if_false, Gate.targets, List.mem_singleton,
      xval]
    by_cases hv : v = t
    · subst hv; simp [bv_xor, bv_and]
    · simp [hv]
  | _ => exact hg.elim

lemma xval_fn {g g' : Gate ι} (h : ∀ c ∈ xctl g', c ∉ g.targets) (z : Bits ι) :
    xval g' (g.fn z) = xval g' z := by
  cases g' with
  | cnot c t =>
    simp only [xval]
    rw [gate_fn_apply_of_not_target g z c (h c (by simp [xctl]))]
  | toffoli c₁ c₂ t =>
    simp only [xval]
    rw [gate_fn_apply_of_not_target g z c₁ (h c₁ (by simp [xctl])),
      gate_fn_apply_of_not_target g z c₂ (h c₂ (by simp [xctl]))]
  | _ => rfl

/-- **Lists of CNOT and Toffoli gates** in which no control is a target XOR the control values
into the targets. -/
theorem bv_listFn_xor (gs : List (Gate ι)) (hx : ∀ g ∈ gs, XGate g)
    (hc : ∀ g ∈ gs, ∀ g' ∈ gs, ∀ c ∈ xctl g, c ∉ g'.targets) (z : Bits ι) (v : ι) :
    bv (Circ.listFn gs z v) =
      bv (z v) + (gs.map fun g => if v ∈ g.targets then xval g z else 0).sum := by
  induction gs generalizing z with
  | nil => simp
  | cons g gs ih =>
    simp only [Circ.listFn_cons, Function.comp_apply, List.map_cons, List.sum_cons]
    rw [ih (fun g' hg' => hx g' (List.mem_cons_of_mem _ hg'))
      (fun a ha b hb => hc a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)),
      bv_fn_xgate (hx g List.mem_cons_self)]
    have hrest : (gs.map fun g' => if v ∈ g'.targets then xval g' (g.fn z) else 0) =
        gs.map fun g' => if v ∈ g'.targets then xval g' z else 0 := by
      refine List.map_congr_left fun g' hg' => ?_
      rw [xval_fn (fun c hc' => hc g' (List.mem_cons_of_mem _ hg') g List.mem_cons_self c hc')]
    rw [hrest]
    ring

lemma xgate_classical {g : Gate ι} (hg : XGate g) : Circ.Classical g := by
  cases g <;> simp_all [XGate, Circ.Classical]

end XorLin

lemma sum_flatMap' {α M : Type*} [AddMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-! ### The field in coordinates -/

section Field

variable {q : ℕ} (hq : q ≠ 0)

lemma gfPhi_eq (b : Bits (Fin q)) :
    gfPhi q hq b = ∑ i, bv (b i) • (gfPB q).gen ^ (i : ℕ) := by
  show (gfBasis q hq).equivFun.symm (fun i => boolZ (b i)) = _
  rw [Module.Basis.equivFun_symm_apply]
  simp only [gfBasis_apply]
  rfl

lemma equivFun_gfPhi (b : Bits (Fin q)) :
    (gfBasis q hq).equivFun (gfPhi q hq b) = fun i => bv (b i) := by
  show (gfBasis q hq).equivFun ((gfBasis q hq).equivFun.symm (fun i => boolZ (b i))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

lemma gfPhi_zero : gfPhi q hq (fun _ => false) = 0 := by
  rw [gfPhi_eq]; simp

/-- The coordinates of a stored element are its bits. -/
lemma repr_gfPhi (b : Bits (Fin q)) (i : Fin q) :
    (gfBasis q hq).repr (gfPhi q hq b) i = bv (b i) := by
  rw [← Module.Basis.equivFun_apply, equivFun_gfPhi]

lemma gfBit_gfPhi (b : Bits (Fin q)) :
    gfBit q hq (gfPhi q hq b) = bv (b ⟨0, Nat.pos_of_ne_zero hq⟩) := by
  simp only [gfBit, LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, Module.Basis.equivFun_apply, LinearMap.coe_proj,
    Function.eval]
  exact repr_gfPhi hq b _

/-- The public reduction columns: `R b k = [α^k]_b`. -/
noncomputable def redCol (b : Fin q) (k : Fin (q + q)) : ZMod 2 :=
  (gfBasis q hq).repr ((gfPB q).gen ^ (k : ℕ)) b

lemma sum_redCol (k : Fin (q + q)) :
    ∑ b, redCol hq b k • (gfPB q).gen ^ (b : ℕ) = (gfPB q).gen ^ (k : ℕ) := by
  have := (gfBasis q hq).sum_repr ((gfPB q).gen ^ (k : ℕ))
  simp only [gfBasis_apply] at this
  exact this

/-- The index `i + j` of the convolution. -/
def kIdx' (i j : Fin q) : Fin (q + q) := ⟨(i : ℕ) + j, by omega⟩

/-- The convolution of two bit vectors. -/
def convVal (x y : Bits (Fin q)) (k : Fin (q + q)) : ZMod 2 :=
  ∑ i : Fin q, ∑ j : Fin q, if (i : ℕ) + j = k then bv (x i) * bv (y j) else 0

/-- **The product in coordinates**: `x y = Σ_k c_k α^k` for the convolution `c`. -/
lemma gfPhi_mul (x y : Bits (Fin q)) :
    gfPhi q hq x * gfPhi q hq y = ∑ k : Fin (q + q), convVal x y k • (gfPB q).gen ^ (k : ℕ) := by
  symm
  calc (∑ k : Fin (q + q), convVal x y k • (gfPB q).gen ^ (k : ℕ) : GF q)
      = ∑ k : Fin (q + q), ∑ i : Fin q, ∑ j : Fin q,
          (if (i : ℕ) + j = k then bv (x i) * bv (y j) else 0) • (gfPB q).gen ^ (k : ℕ) := by
        simp only [convVal, Finset.sum_smul]
    _ = ∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin (q + q),
          (if (i : ℕ) + j = k then bv (x i) * bv (y j) else 0) • (gfPB q).gen ^ (k : ℕ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin q, ∑ j : Fin q, (bv (x i) * bv (y j)) • (gfPB q).gen ^ ((i : ℕ) + j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single (kIdx' i j)]
        · simp [kIdx']
        · intro k _ hk
          rw [if_neg, zero_smul]
          intro h; exact hk (Fin.ext h.symm)
        · simp
    _ = gfPhi q hq x * gfPhi q hq y := by
        rw [gfPhi_eq, gfPhi_eq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_smul_comm, ← pow_add]

/-- **Multiply-add in coordinates**: if `h' = h + a + R c` with `c` the convolution of `x, y`,
then `h' = h + a + x y`. -/
lemma gfPhi_mulAdd (x y h a h' : Bits (Fin q))
    (hh : ∀ b, bv (h' b) = bv (h b) + bv (a b) + ∑ k, redCol hq b k * convVal x y k) :
    gfPhi q hq h' = gfPhi q hq h + gfPhi q hq a + gfPhi q hq x * gfPhi q hq y := by
  rw [gfPhi_mul, gfPhi_eq, gfPhi_eq, gfPhi_eq]
  simp only [hh, add_smul, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sum_redCol hq k, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_comm]

end Field

/-! ### Multiply-add -/

section MulAdd

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (hq : q ≠ 0)

/-- The convolution: `c_{i+j} ⊕= x_i y_j`. -/
def convL (x y : Fin q → ι) (c : Fin (q + q) → ι) : List (Gate ι) :=
  (List.finRange q).flatMap fun i => (List.finRange q).map fun j =>
    Gate.toffoli (x i) (y j) (c (kIdx' i j))

/-- The reduction `h_b ⊕= ⊕_k R_{bk} c_k`. -/
noncomputable def redL (c : Fin (q + q) → ι) (h : Fin q → ι) : List (Gate ι) :=
  (List.finRange (q + q)).flatMap fun k => (List.finRange q).flatMap fun b =>
    if redCol hq b k = 1 then [Gate.cnot (c k) (h b)] else []

/-- The addend: `h_b ⊕= a_b`. -/
def addL (a h : Fin q → ι) : List (Gate ι) :=
  (List.finRange q).map fun b => Gate.cnot (a b) (h b)

/-- **One multiply-add step** `h ⊕= a + x y` through the clean convolution register `c`. -/
noncomputable def mulAddL (x y : Fin q → ι) (c : Fin (q + q) → ι) (h a : Fin q → ι) :
    List (Gate ι) :=
  convL x y c ++ (redL hq c h ++ addL a h)

lemma mem_convL {x y : Fin q → ι} {c : Fin (q + q) → ι} {g : Gate ι} :
    g ∈ convL x y c ↔ ∃ i j, g = Gate.toffoli (x i) (y j) (c (kIdx' i j)) := by
  simp only [convL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨i, j, rfl⟩; exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩; exact ⟨i, j, rfl⟩

lemma mem_redL {c : Fin (q + q) → ι} {h : Fin q → ι} {g : Gate ι} :
    g ∈ redL hq c h ↔ ∃ k b, redCol hq b k = 1 ∧ g = Gate.cnot (c k) (h b) := by
  simp only [redL, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, b, hg⟩
    split_ifs at hg with hr
    · exact ⟨k, b, hr, List.mem_singleton.1 hg⟩
    · exact (List.not_mem_nil hg).elim
  · rintro ⟨k, b, hr, rfl⟩
    exact ⟨k, b, by simp [hr]⟩

lemma mem_addL {a h : Fin q → ι} {g : Gate ι} :
    g ∈ addL a h ↔ ∃ b, g = Gate.cnot (a b) (h b) := by
  simp only [addL, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩; exact ⟨b, rfl⟩

/-- Wire conditions of one multiply-add step. -/
structure MulAddOK (x y : Fin q → ι) (c : Fin (q + q) → ι) (h a : Fin q → ι) : Prop where
  c_inj : Function.Injective c
  h_inj : Function.Injective h
  x_c : ∀ i k, x i ≠ c k
  y_c : ∀ j k, y j ≠ c k
  c_h : ∀ k b, c k ≠ h b
  a_h : ∀ b b', a b ≠ h b'
  a_c : ∀ b k, a b ≠ c k

lemma classical_mulAddL (x y : Fin q → ι) (c : Fin (q + q) → ι) (h a : Fin q → ι) :
    ∀ g ∈ mulAddL hq x y c h a, Circ.Classical g := by
  intro g hg
  simp only [mulAddL, List.mem_append] at hg
  rcases hg with hg | hg | hg
  · obtain ⟨i, j, rfl⟩ := mem_convL.1 hg; trivial
  · obtain ⟨k, b, -, rfl⟩ := (mem_redL hq).1 hg; trivial
  · obtain ⟨b, rfl⟩ := mem_addL.1 hg; trivial

/-- The targets of a multiply-add step are the convolution and the output register. -/
lemma targets_mulAddL {x y : Fin q → ι} {c : Fin (q + q) → ι} {h a : Fin q → ι} {g : Gate ι}
    (hg : g ∈ mulAddL hq x y c h a) {v : ι} (hv : v ∈ g.targets) :
    (∃ k, c k = v) ∨ ∃ b, h b = v := by
  simp only [mulAddL, List.mem_append] at hg
  rcases hg with hg | hg | hg
  · obtain ⟨i, j, rfl⟩ := mem_convL.1 hg
    simp only [Gate.targets, List.mem_singleton] at hv
    exact Or.inl ⟨_, hv.symm⟩
  · obtain ⟨k, b, -, rfl⟩ := (mem_redL hq).1 hg
    simp only [Gate.targets, List.mem_singleton] at hv
    exact Or.inr ⟨_, hv.symm⟩
  · obtain ⟨b, rfl⟩ := mem_addL.1 hg
    simp only [Gate.targets, List.mem_singleton] at hv
    exact Or.inr ⟨_, hv.symm⟩

lemma listFn_mulAddL_of_not {x y : Fin q → ι} {c : Fin (q + q) → ι} {h a : Fin q → ι}
    (z : Bits ι) (v : ι) (hc : ∀ k, c k ≠ v) (hh : ∀ b, h b ≠ v) :
    Circ.listFn (mulAddL hq x y c h a) z v = z v := by
  apply Circ.listFn_apply_of_not_target
  intro g hg hv
  rcases targets_mulAddL hq hg hv with ⟨k, hk⟩ | ⟨b, hb⟩
  · exact hc k hk
  · exact hh b hb

/-- **The convolution** writes `c_k ⊕= ⊕_{i+j=k} x_i y_j`. -/
lemma bv_listFn_convL {x y : Fin q → ι} {c : Fin (q + q) → ι} (hci : Function.Injective c)
    (hxc : ∀ i k, x i ≠ c k) (hyc : ∀ j k, y j ≠ c k) (z : Bits ι) (k : Fin (q + q)) :
    bv (Circ.listFn (convL x y c) z (c k)) = bv (z (c k)) + convVal (z ∘ x) (z ∘ y) k := by
  rw [bv_listFn_xor]
  · congr 1
    unfold convL
    rw [List.map_flatMap, sum_flatMap', ← Fin.sum_univ_def]
    unfold convVal
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.map_map, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, Gate.targets, List.mem_singleton, xval]
    by_cases hk : (i : ℕ) + j = k
    · rw [if_pos (by rw [show kIdx' i j = k from Fin.ext hk]), if_pos hk]
    · rw [if_neg, if_neg hk]
      intro h
      exact hk (congrArg Fin.val (hci h.symm))
  · intro g hg
    obtain ⟨i, j, rfl⟩ := mem_convL.1 hg
    exact ⟨hxc i _, hyc j _⟩
  · intro g hg g' hg' v hv
    obtain ⟨i, j, rfl⟩ := mem_convL.1 hg
    obtain ⟨i', j', rfl⟩ := mem_convL.1 hg'
    simp only [xctl, List.mem_cons, List.not_mem_nil, or_false] at hv
    simp only [Gate.targets, List.mem_singleton]
    rcases hv with rfl | rfl
    · exact hxc i _
    · exact hyc j _

/-- **The reduction and the addend** write `h_b ⊕= a_b ⊕ ⊕_k R_{bk} c_k`. -/
lemma bv_listFn_redAdd {c : Fin (q + q) → ι} {h a : Fin q → ι} (hhi : Function.Injective h)
    (hch : ∀ k b, c k ≠ h b) (hah : ∀ b b', a b ≠ h b') (z : Bits ι) (b : Fin q) :
    bv (Circ.listFn (redL hq c h ++ addL a h) z (h b)) =
      bv (z (h b)) + bv (z (a b)) + ∑ k, redCol hq b k * bv (z (c k)) := by
  rw [bv_listFn_xor]
  · rw [List.map_append, List.sum_append, add_assoc, add_comm ((List.map _ (redL hq c h)).sum)]
    congr 2
    · unfold addL
      rw [List.map_map, ← Fin.sum_univ_def, Finset.sum_eq_single b]
      · simp [Gate.targets, xval]
      · intro b' _ hb'
        simp only [Function.comp_apply, Gate.targets, List.mem_singleton]
        rw [if_neg]
        intro h'
        exact hb' (hhi h').symm
      · simp
    · unfold redL
      rw [List.map_flatMap, sum_flatMap', ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [List.map_flatMap, sum_flatMap', ← Fin.sum_univ_def, Finset.sum_eq_single b]
      · by_cases hr : redCol hq b k = 1
        · simp [hr, Gate.targets, xval]
        · have h0 : redCol hq b k = 0 := by
            rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) (redCol hq b k) with h | h
            · exact h
            · exact absurd h hr
          simp [h0]
      · intro b' _ hb'
        split_ifs with hr
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Gate.targets, List.mem_singleton]
          rw [if_neg]
          intro h'
          exact hb' (hhi h').symm
        · simp
      · simp
  · intro g hg
    simp only [List.mem_append] at hg
    rcases hg with hg | hg
    · obtain ⟨k, b', -, rfl⟩ := (mem_redL hq).1 hg
      exact hch k b'
    · obtain ⟨b', rfl⟩ := mem_addL.1 hg
      exact hah b' b'
  · intro g hg g' hg' v hv
    simp only [List.mem_append] at hg hg'
    have ht : ∀ w ∈ g'.targets, ∃ b', h b' = w := by
      intro w hw
      rcases hg' with hg' | hg'
      · obtain ⟨k, b', -, rfl⟩ := (mem_redL hq).1 hg'
        simp only [Gate.targets, List.mem_singleton] at hw
        exact ⟨b', hw.symm⟩
      · obtain ⟨b', rfl⟩ := mem_addL.1 hg'
        simp only [Gate.targets, List.mem_singleton] at hw
        exact ⟨b', hw.symm⟩
    intro hvt
    obtain ⟨b', hb'⟩ := ht v hvt
    rcases hg with hg | hg
    · obtain ⟨k, b'', -, rfl⟩ := (mem_redL hq).1 hg
      simp only [xctl, List.mem_singleton] at hv
      subst hv
      exact hch k b' hb'.symm
    · obtain ⟨b'', rfl⟩ := mem_addL.1 hg
      simp only [xctl, List.mem_singleton] at hv
      subst hv
      exact hah b'' b' hb'.symm

/-- **One multiply-add step** on a clean convolution register: `h ↦ h + a + x y`. -/
theorem gfPhi_listFn_mulAddL {x y : Fin q → ι} {c : Fin (q + q) → ι} {h a : Fin q → ι}
    (hw : MulAddOK x y c h a) (z : Bits ι) (hc0 : ∀ k, z (c k) = false) :
    gfPhi q hq (Circ.listFn (mulAddL hq x y c h a) z ∘ h) =
      gfPhi q hq (z ∘ h) + gfPhi q hq (z ∘ a) + gfPhi q hq (z ∘ x) * gfPhi q hq (z ∘ y) := by
  apply gfPhi_mulAdd hq
  intro b
  set z₁ := Circ.listFn (convL x y c) z with hz₁
  have hmul : Circ.listFn (mulAddL hq x y c h a) z = Circ.listFn (redL hq c h ++ addL a h) z₁ := by
    simp only [mulAddL, Circ.listFn_append, Function.comp_apply, hz₁]
  have hconv : ∀ v, (∀ k, c k ≠ v) → z₁ v = z v := fun v hv =>
    Circ.listFn_apply_of_not_target z v fun g hg ht => by
      obtain ⟨i, j, rfl⟩ := mem_convL.1 hg
      simp only [Gate.targets, List.mem_singleton] at ht
      exact hv _ ht.symm
  simp only [Function.comp_apply, hmul]
  rw [bv_listFn_redAdd hq hw.h_inj hw.c_h hw.a_h z₁ b, hconv (h b) (fun k => hw.c_h k b),
    hconv (a b) (fun k hk => hw.a_c b k hk.symm)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hz₁, bv_listFn_convL hw.c_inj hw.x_c hw.y_c z k, hc0 k, bv_false, zero_add]

/-- Gate count of one multiply-add step. -/
lemma length_mulAddL_le (x y : Fin q → ι) (c : Fin (q + q) → ι) (h a : Fin q → ι) :
    (mulAddL hq x y c h a).length ≤ 3 * q * q + q := by
  have h1 : (convL x y c).length = q * q := by
    simp [convL, List.length_flatMap]
  have h2 : (redL hq c h).length ≤ (q + q) * q := by
    unfold redL
    rw [List.length_flatMap]
    have : ∀ k : Fin (q + q), ((List.finRange q).flatMap fun b =>
        if redCol hq b k = 1 then [Gate.cnot (c k) (h b)] else []).length ≤ q := by
      intro k
      rw [List.length_flatMap]
      calc ((List.finRange q).map fun b => (if redCol hq b k = 1 then [Gate.cnot (c k) (h b)]
            else []).length).sum ≤ ((List.finRange q).map fun _ => 1).sum := by
              apply List.sum_le_sum
              intro b _
              split_ifs <;> simp
        _ = q := by simp
    calc ((List.finRange (q + q)).map fun k => ((List.finRange q).flatMap fun b =>
          if redCol hq b k = 1 then [Gate.cnot (c k) (h b)] else []).length).sum
        ≤ ((List.finRange (q + q)).map fun _ => q).sum := List.sum_le_sum fun k _ => this k
      _ = (q + q) * q := by simp
  have h3 : (addL a h).length = q := by simp [addL]
  simp only [mulAddL, List.length_append, h1, h3]
  nlinarith

/-- Toffoli gates of one multiply-add step: exactly the `q²` of the convolution. -/
lemma tof_mulAddL (x y : Fin q → ι) (c : Fin (q + q) → ι) (h a : Fin q → ι) :
    ((mulAddL hq x y c h a).map Gate.tof).sum = q * q := by
  have h1 : ((convL x y c).map Gate.tof).sum = q * q := by
    have hall : (convL x y c).map Gate.tof = (convL x y c).map fun _ => 1 :=
      List.map_congr_left fun g hg => by obtain ⟨i, j, rfl⟩ := mem_convL.1 hg; rfl
    have hlen : (convL x y c).length = q * q := by simp [convL, List.length_flatMap]
    rw [hall, List.map_const', List.sum_replicate, smul_eq_mul, mul_one, hlen]
  have h2 : ((redL hq c h).map Gate.tof).sum = 0 := by
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
    obtain ⟨k, b, -, rfl⟩ := (mem_redL hq).1 hg
    rfl
  have h3 : ((addL a h).map Gate.tof).sum = 0 := by
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
    obtain ⟨b, rfl⟩ := mem_addL.1 hg
    rfl
  simp only [mulAddL, List.map_append, List.sum_append, h1, h2, h3, add_zero]

end MulAdd

/-! ### Horner evaluation -/

section Horner

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (hq : q ≠ 0)

/-- **Horner evaluation** with input register `x`, coefficient registers `A j`, value registers
`H i` (`H m` is the clean top) and convolution registers `C j`: the steps
`H j ⊕= A j + x · H (j+1)` for `j = m-1, …, 0`. -/
noncomputable def evL (x : Fin q → ι) : (m : ℕ) → (Fin m → Fin q → ι) →
    (Fin (m + 1) → Fin q → ι) → (Fin m → Fin (q + q) → ι) → List (Gate ι)
  | 0, _, _, _ => []
  | m + 1, A, H, C => evL x m (A ∘ Fin.succ) (H ∘ Fin.succ) (C ∘ Fin.succ) ++
      mulAddL hq x (H 1) (C 0) (H 0) (A 0)

/-- Wire conditions of Horner evaluation: the value and convolution registers are distinct
fresh wires, disjoint from the input and the coefficients. -/
structure HornerOK {m : ℕ} (x : Fin q → ι) (A : Fin m → Fin q → ι) (H : Fin (m + 1) → Fin q → ι)
    (C : Fin m → Fin (q + q) → ι) : Prop where
  H_inj : ∀ i b i' b', H i b = H i' b' → i = i' ∧ b = b'
  C_inj : ∀ j k j' k', C j k = C j' k' → j = j' ∧ k = k'
  H_C : ∀ i b j k, H i b ≠ C j k
  x_H : ∀ b i b', x b ≠ H i b'
  x_C : ∀ b j k, x b ≠ C j k
  A_H : ∀ j b i b', A j b ≠ H i b'
  A_C : ∀ j b i k, A j b ≠ C i k

namespace HornerOK

variable {m : ℕ} {x : Fin q → ι} {A : Fin (m + 1) → Fin q → ι} {H : Fin (m + 2) → Fin q → ι}
  {C : Fin (m + 1) → Fin (q + q) → ι}

lemma tail (hw : HornerOK x A H C) :
    HornerOK x (A ∘ Fin.succ) (H ∘ Fin.succ) (C ∘ Fin.succ) where
  H_inj i b i' b' h := by
    obtain ⟨h1, h2⟩ := hw.H_inj _ _ _ _ h
    exact ⟨Fin.succ_injective _ h1, h2⟩
  C_inj j k j' k' h := by
    obtain ⟨h1, h2⟩ := hw.C_inj _ _ _ _ h
    exact ⟨Fin.succ_injective _ h1, h2⟩
  H_C _ _ _ _ := hw.H_C _ _ _ _
  x_H _ _ _ := hw.x_H _ _ _
  x_C _ _ _ := hw.x_C _ _ _
  A_H _ _ _ _ := hw.A_H _ _ _ _
  A_C _ _ _ _ := hw.A_C _ _ _ _

lemma step (hw : HornerOK x A H C) : MulAddOK x (H 1) (C 0) (H 0) (A 0) where
  c_inj _ _ h := (hw.C_inj _ _ _ _ h).2
  h_inj _ _ h := (hw.H_inj _ _ _ _ h).2
  x_c _ _ := hw.x_C _ _ _
  y_c _ _ := hw.H_C _ _ _ _
  c_h _ _ h := hw.H_C _ _ _ _ h.symm
  a_h _ _ := hw.A_H _ _ _ _
  a_c _ _ := hw.A_C _ _ _ _

end HornerOK

lemma classical_evL (x : Fin q → ι) : ∀ (m : ℕ) (A : Fin m → Fin q → ι)
    (H : Fin (m + 1) → Fin q → ι) (C : Fin m → Fin (q + q) → ι),
    ∀ g ∈ evL hq x m A H C, Circ.Classical g
  | 0, _, _, _ => by simp [evL]
  | m + 1, A, H, C => by
    intro g hg
    simp only [evL, List.mem_append] at hg
    rcases hg with hg | hg
    · exact classical_evL x m _ _ _ g hg
    · simp only [mulAddL, List.mem_append] at hg
      rcases hg with hg | hg | hg
      · obtain ⟨i, j, rfl⟩ := mem_convL.1 hg; trivial
      · obtain ⟨k, b, -, rfl⟩ := (mem_redL hq).1 hg; trivial
      · obtain ⟨b, rfl⟩ := mem_addL.1 hg; trivial

/-- The targets of Horner evaluation are value and convolution registers. -/
lemma targets_evL (x : Fin q → ι) : ∀ (m : ℕ) (A : Fin m → Fin q → ι)
    (H : Fin (m + 1) → Fin q → ι) (C : Fin m → Fin (q + q) → ι) (g : Gate ι),
    g ∈ evL hq x m A H C → ∀ v ∈ g.targets, (∃ i b, H i b = v) ∨ ∃ j k, C j k = v
  | 0, _, _, _, g, hg => by simp [evL] at hg
  | m + 1, A, H, C, g, hg => by
    intro v hv
    simp only [evL, List.mem_append] at hg
    rcases hg with hg | hg
    · rcases targets_evL x m _ _ _ g hg v hv with ⟨i, b, h⟩ | ⟨j, k, h⟩
      · exact Or.inl ⟨_, b, h⟩
      · exact Or.inr ⟨_, k, h⟩
    · rcases targets_mulAddL hq hg hv with ⟨k, h⟩ | ⟨b, h⟩
      · exact Or.inr ⟨0, k, h⟩
      · exact Or.inl ⟨0, b, h⟩

/-- **Frame of Horner evaluation**: only value and convolution registers change. -/
lemma listFn_evL_of_not {x : Fin q → ι} {m : ℕ} {A : Fin m → Fin q → ι}
    {H : Fin (m + 1) → Fin q → ι} {C : Fin m → Fin (q + q) → ι} (z : Bits ι) (v : ι)
    (hH : ∀ i b, H i b ≠ v) (hC : ∀ j k, C j k ≠ v) :
    Circ.listFn (evL hq x m A H C) z v = z v := by
  apply Circ.listFn_apply_of_not_target
  intro g hg hv
  rcases targets_evL hq x m A H C g hg v hv with ⟨i, b, h⟩ | ⟨j, k, h⟩
  · exact hH i b h
  · exact hC j k h

/-- **Horner evaluation** on clean value and convolution registers:
`H 0 = Σ_j A_j x^j` in `GF(2^q)`. -/
theorem gfPhi_evL {x : Fin q → ι} : ∀ {m : ℕ} {A : Fin m → Fin q → ι}
    {H : Fin (m + 1) → Fin q → ι} {C : Fin m → Fin (q + q) → ι}, HornerOK x A H C →
    ∀ z : Bits ι, (∀ i b, z (H i b) = false) → (∀ j k, z (C j k) = false) →
    gfPhi q hq (Circ.listFn (evL hq x m A H C) z ∘ H 0) =
      polyEval (fun j => gfPhi q hq (z ∘ A j)) (gfPhi q hq (z ∘ x))
  | 0, A, H, C, _, z, hH, _ => by
    have : z ∘ H 0 = fun _ => false := funext fun b => hH 0 b
    simp only [evL, Circ.listFn_nil, id_eq]
    show gfPhi q hq (z ∘ H 0) = _
    rw [this, gfPhi_zero]
    simp [polyEval]
  | m + 1, A, H, C, hw, z, hH, hC => by
    rw [evL, Circ.listFn_append, Function.comp_apply]
    set z' := Circ.listFn (evL hq x m (A ∘ Fin.succ) (H ∘ Fin.succ) (C ∘ Fin.succ)) z with hz'
    have ih := gfPhi_evL hw.tail z (fun i b => hH _ b) (fun j k => hC _ k)
    rw [← hz'] at ih
    have hfr : ∀ v, (∀ i b, H (Fin.succ i) b ≠ v) → (∀ j k, C (Fin.succ j) k ≠ v) → z' v = z v :=
      fun v h1 h2 => listFn_evL_of_not hq z v h1 h2
    have hH0 : ∀ b, z' (H 0 b) = z (H 0 b) := fun b =>
      hfr _ (fun i b' h => Fin.succ_ne_zero i (hw.H_inj _ _ _ _ h).1) fun j k h => hw.H_C _ _ _ _ h.symm
    have hC0 : ∀ k, z' (C 0 k) = z (C 0 k) := fun k =>
      hfr _ (fun i b' h => hw.H_C _ _ _ _ h) fun j k' h => Fin.succ_ne_zero j (hw.C_inj _ _ _ _ h).1
    have hA0 : z' ∘ A 0 = z ∘ A 0 := funext fun b =>
      hfr _ (fun i b' h => hw.A_H _ _ _ _ h.symm) fun j k h => hw.A_C _ _ _ _ h.symm
    have hx : z' ∘ x = z ∘ x := funext fun b =>
      hfr _ (fun i b' h => hw.x_H _ _ _ h.symm) fun j k h => hw.x_C _ _ _ h.symm
    rw [gfPhi_listFn_mulAddL hq hw.step z' (fun k => (hC0 k).trans (hC 0 k))]
    have h0 : z' ∘ H 0 = fun _ => false := funext fun b => (hH0 b).trans (hH 0 b)
    have h1 : (H 1 : Fin q → ι) = (H ∘ Fin.succ) 0 := rfl
    rw [h0, gfPhi_zero, zero_add, hA0, hx, h1, ih]
    simp only [polyEval, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
      pow_succ, Function.comp_apply]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **The output bit of Horner evaluation**: bit `0` of `H 0` is `gfBit (Σ_j A_j x^j)`. -/
theorem bv_evL_bit {x : Fin q → ι} {m : ℕ} {A : Fin m → Fin q → ι}
    {H : Fin (m + 1) → Fin q → ι} {C : Fin m → Fin (q + q) → ι} (hw : HornerOK x A H C)
    (z : Bits ι) (hH : ∀ i b, z (H i b) = false) (hC : ∀ j k, z (C j k) = false) :
    bv (Circ.listFn (evL hq x m A H C) z (H 0 ⟨0, Nat.pos_of_ne_zero hq⟩)) =
      gfBit q hq (polyEval (fun j => gfPhi q hq (z ∘ A j)) (gfPhi q hq (z ∘ x))) := by
  rw [← gfPhi_evL hq hw z hH hC, gfBit_gfPhi]
  rfl

/-- Gate count of Horner evaluation. -/
lemma length_evL_le (x : Fin q → ι) : ∀ (m : ℕ) (A : Fin m → Fin q → ι)
    (H : Fin (m + 1) → Fin q → ι) (C : Fin m → Fin (q + q) → ι),
    (evL hq x m A H C).length ≤ m * (3 * q * q + q)
  | 0, _, _, _ => by simp [evL]
  | m + 1, A, H, C => by
    rw [evL, List.length_append]
    have := length_evL_le x m (A ∘ Fin.succ) (H ∘ Fin.succ) (C ∘ Fin.succ)
    have := length_mulAddL_le hq x (H 1) (C 0) (H 0) (A 0)
    nlinarith

/-- Toffoli count of Horner evaluation: `m q²`. -/
lemma tof_evL (x : Fin q → ι) : ∀ (m : ℕ) (A : Fin m → Fin q → ι)
    (H : Fin (m + 1) → Fin q → ι) (C : Fin m → Fin (q + q) → ι),
    ((evL hq x m A H C).map Gate.tof).sum = m * (q * q)
  | 0, _, _, _ => by simp [evL]
  | m + 1, A, H, C => by
    rw [evL, List.map_append, List.sum_append, tof_evL x m, tof_mulAddL hq]
    ring

end Horner

end Walsh

end Graded
