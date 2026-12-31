import GradedSynthesis.Parity.Wires
import GradedSynthesis.Semantics.Elementary

/-!
# Three phase states from one joint phase (Section 6.3, Eqs. (170) and (171))

There are `H` triples of common width `w`. The matrix of triple `c` at the outer label `x` and the
inner entry `p = (a, b)` is `F x p c`; the stored matrices of triple `c` are the `q² + 2q` encoded
values `A_{c,k}(x)` (`Parity.encVal`): the members, the row sums and the column sums. Given the
one-hot indicators `P_{ab} = [(a, b) = s]` of the selected entry `s = (i, j)`, the circuit

1. computes the row flags `R_a = Σ_b P_{ab}`, the column flags `C_b = Σ_a P_{ab}` and the entry
   flags `R_a ⊕ P_{ab}`, `C_b ⊕ P_{ab}` (`flagG`, `6q²` CNOT gates);
2. XORs into the clean stored register `r_{c,k}` (two halves of `w` qubits) the destination pair
   `y_{c,d}` of the recovery set `d` that uses `k` (`Parity.dest s k = some d`), by one Toffoli
   gate per flag (`copyG`);
3. applies the **joint phase** `(-1)^{Σ_{c,k} Q_{A_{c,k}(x)}(r_{c,k})}` (`jointPh`) once;
4. undoes the copies and the flags.

`sum_stored` is the parity recovery of Eq. (170). `conj_jointPh` gives the exact action: on every
input with clean routing work and stored registers and one-hot indicators, the circuit applies
`(-1)^{Σ_c Σ_d Q_{F_{x,s,c}}(y_{c,d})}` to the destination pairs (`destPh`), for arbitrary
coherent outer labels, entries, destination pairs and spectators, and restores everything else.
`records` accepts any measured implementation of the joint phase with record weights `γ`;
`records_fixed` uses controlled-`Z` gates for a fixed table. With Hadamards on the destination
pairs first (`records_states`), and if these pairs are zero before the Hadamards, the output
carries the phase state (158) of the selected matrix on each of the three pairs of every triple,
as in Eq. (171). `records_change` and
`records_states_change` allow the joint phase to change the rest of the input (one embedding
before and one after the phase), for instance by consuming a parent resource
(`Supply/Feed.lean`); `records` is the case of one embedding. `counts`, `counts_legal` and
`card_reg` count the gates and wires.
-/
open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Supply

open Parity

/-! ### Two evaluation lemmas -/

section Eval

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The XOR of one-hot values over a duplicate-free list. -/
lemma xorList_decide {α : Type*} (z : Bits ι) (e : α → ι) (P : α → Prop) [DecidablePred P] :
    ∀ (l : List α), l.Nodup → (∀ x ∈ l, z (e x) = decide (P x)) →
      (∀ x ∈ l, ∀ y ∈ l, P x → P y → x = y) →
      Circ.xorList z (l.map e) = decide (∃ x ∈ l, P x)
  | [], _, _, _ => by simp [Circ.xorList]
  | a :: l, hnd, hz, hu => by
    have ih := xorList_decide z e P l (List.nodup_cons.1 hnd).2
      (fun x hx => hz x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy => hu x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    show xor (z (e a)) (Circ.xorList z (l.map e)) = _
    rw [ih, hz a List.mem_cons_self]
    by_cases ha : P a
    · have : ¬∃ x ∈ l, P x := fun ⟨x, hx, hPx⟩ =>
        (List.nodup_cons.1 hnd).1
          ((hu a List.mem_cons_self x (List.mem_cons_of_mem _ hx) ha hPx) ▸ hx)
      simp [ha, this]
    · simp [ha]

/-- The XOR of the conjunctions of the control pairs `ps`. -/
def andXor (z : Bits ι) (ps : List (ι × ι)) : Bool :=
  ps.foldr (fun p acc => xor (z p.1 && z p.2) acc) false

lemma andXor_congr (z z' : Bits ι) (ps : List (ι × ι))
    (h : ∀ p ∈ ps, z p.1 = z' p.1 ∧ z p.2 = z' p.2) : andXor z ps = andXor z' ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show xor (z p.1 && z p.2) (andXor z ps) = xor (z' p.1 && z' p.2) (andXor z' ps)
    rw [(h p List.mem_cons_self).1, (h p List.mem_cons_self).2,
      ih (fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))]

/-- Toffoli gates into one target, with controls off the target. -/
lemma listFn_tofs_into (ps : List (ι × ι)) (t : ι) (hps : ∀ p ∈ ps, p.1 ≠ t ∧ p.2 ≠ t)
    (z : Bits ι) :
    Circ.listFn (ps.map fun p => Gate.toffoli p.1 p.2 t) z =
      Function.update z t (xor (z t) (andXor z ps)) := by
  induction ps generalizing z with
  | nil => simp [andXor]
  | cons p ps ih =>
    simp only [List.map_cons, Circ.listFn_cons, Function.comp_apply]
    have h1 := (hps p List.mem_cons_self).1
    have h2 := (hps p List.mem_cons_self).2
    rw [ih (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp'))]
    have hfn : (Gate.toffoli p.1 p.2 t).fn z =
        Function.update z t (xor (z t) (z p.1 && z p.2)) := by
      simp only [Gate.fn, tofFun]
      rw [if_neg (by rintro (h | h) <;> contradiction)]
    rw [hfn, Function.update_idem, Function.update_self,
      andXor_congr _ z ps (fun p' hp' =>
        ⟨Function.update_of_ne (hps p' (List.mem_cons_of_mem _ hp')).1 _ _,
          Function.update_of_ne (hps p' (List.mem_cons_of_mem _ hp')).2 _ _⟩)]
    congr 1
    show xor (xor (z t) (z p.1 && z p.2)) (andXor z ps) =
      xor (z t) (xor (z p.1 && z p.2) (andXor z ps))
    rw [Bool.xor_assoc]

/-- Gate lists with diagonal sign operators combine by adding exponents. -/
lemma listOp_flatMap_phOp {α : Type*} (l : List α) (f : α → List (Gate ι))
    (θ : α → Bits ι → ZMod 2) (h : ∀ a ∈ l, Circ.listOp (f a) = phOp (θ a)) :
    Circ.listOp (l.flatMap f) = phOp fun z => (l.map fun a => θ a z).sum := by
  induction l with
  | nil => simp [Circ.listOp, phOp_zero]
  | cons a l ih =>
    rw [List.flatMap_cons, Circ.listOp_append, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      h a List.mem_cons_self, ← phOp_add]
    congr 1
    funext z
    simp only [List.map_cons, List.sum_cons]
    ring

lemma length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (n : ℕ)
    (h : ∀ a ∈ l, (f a).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), List.length_cons]
    ring

lemma sum_map_eq_length {α : Type*} (l : List α) (f : α → ℕ) (h : ∀ a ∈ l, f a = 1) :
    (l.map f).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), List.length_cons, add_comm]

/-- Legalisation preserves the records. -/
lemma _root_.Graded.RecordsAre.legal_iff {c : Circ ι} {K K' : Type*} [Fintype K']
    [DecidableEq K'] {E : Matrix (Bits ι) K ℂ} {E' : Matrix (Bits ι) K' ℂ} {V : Matrix K' K ℂ}
    {γ : List ℝ} : RecordsAre (Circ.legal c) E E' V γ ↔ RecordsAre c E E' V γ := by
  unfold RecordsAre
  rw [Circ.recs_legal]

end Eval

/-- The registers: the outer label, the entry indicators, the row and column flags, the two entry
flag families, the three destination pairs of every triple and the stored registers. -/
abbrev Reg (L q H w : ℕ) : Type :=
  Fin L ⊕ (Fin q × Fin q) ⊕ Fin q ⊕ Fin q ⊕ (Fin q × Fin q) ⊕ (Fin q × Fin q) ⊕
    (Fin H × Fin 3 × Fin (w + w)) ⊕ (Fin H × Enc q × Fin (w + w))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L q H w : ℕ}

/-- The bit copied into a stored register: bit `d` of the destination pair of the recovery set
that uses the stored matrix, or zero if no set uses it. -/
def stored : Option (Fin 3) → (Fin 3 → Bool) → Bool
  | some d, y => y d
  | none, _ => false

/-- The matrices of the triples: `F x p c` is the matrix of triple `c` for the outer label `x`
and the inner entry `p`. -/
abbrev Data (L q H w : ℕ) : Type :=
  Bits (Fin L) → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2)

/-- **The parity recovery for one triple** (Eqs. (170), (171)): the phases of the stored matrices
on their copies add up to the phase of the selected matrix on each of the three pairs. -/
theorem sum_stored {w : ℕ} (g : Fin q × Fin q → Matrix (Fin w) (Fin w) (ZMod 2))
    (s : Fin q × Fin q) (y : Fin 3 → Bits (Fin (w + w))) :
    ∑ k : Enc q, zquad (blockQ (encVal g k)) (fun β => stored (dest s k) (fun d => y d β)) =
      ∑ d : Fin 3, zquad (blockQ (g s)) (y d) := by
  have h1 : ∀ k : Enc q,
      zquad (blockQ (encVal g k)) (fun β => stored (dest s k) (fun d => y d β)) =
        ∑ d : Fin 3, if dest s k = some d then
          encVal (fun p => Circ.zbil (g p) (y d ∘ Fin.castAdd w) (y d ∘ Fin.natAdd w)) k
          else 0 := by
    intro k
    rcases h : dest s k with _ | d₀
    · simp [stored, zquad_blockQ, Circ.zbil, bv]
    · simp only [stored, Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [zquad_blockQ, zbil_encVal]
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [recover zmod2_add_self, zquad_blockQ]

/-- An injective placement of the registers. -/
structure Wires (ι : Type*) (L q H w : ℕ) where
  /-- The placement. -/
  e : Reg L q H w → ι
  /-- Distinct registers use distinct wires. -/
  inj : Function.Injective e

namespace Wires

variable (W : Wires ι L q H w)

/-- The outer label. -/
def lab (i : Fin L) : ι := W.e (.inl i)
/-- The entry indicators `P_{ab}`. -/
def pI (p : Fin q × Fin q) : ι := W.e (.inr (.inl p))
/-- The row flags `R_a`. -/
def rF (a : Fin q) : ι := W.e (.inr (.inr (.inl a)))
/-- The column flags `C_b`. -/
def cF (b : Fin q) : ι := W.e (.inr (.inr (.inr (.inl b))))
/-- The entry flags `R_a ⊕ P_{ab}`. -/
def t1 (p : Fin q × Fin q) : ι := W.e (.inr (.inr (.inr (.inr (.inl p)))))
/-- The entry flags `C_b ⊕ P_{ab}`. -/
def t2 (p : Fin q × Fin q) : ι := W.e (.inr (.inr (.inr (.inr (.inr (.inl p))))))
/-- Bit `β` of the destination pair `d` of triple `c`. -/
def yW (c : Fin H) (d : Fin 3) (β : Fin (w + w)) : ι :=
  W.e (.inr (.inr (.inr (.inr (.inr (.inr (.inl (c, d, β))))))))
/-- Bit `β` of the stored register of matrix `k` of triple `c`. -/
def sW (c : Fin H) (k : Enc q) (β : Fin (w + w)) : ι :=
  W.e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (c, k, β))))))))

lemma ne_of {a b : Reg L q H w} (h : a ≠ b) : W.e a ≠ W.e b := fun h' => h (W.inj h')

/-- The flags of the stored matrix `k`: which destination it copies, on which flag wire. -/
def flags : Enc q → List (Fin 3 × ι)
  | .inl p => [(0, W.pI p), (1, W.t1 p), (2, W.t2 p)]
  | .inr (.inl a) => [(1, W.rF a)]
  | .inr (.inr b) => [(2, W.cF b)]

/-! ### The gates -/

/-- All row and column indices. -/
def rcIdx (q : ℕ) : List (Fin q ⊕ Fin q) :=
  (List.finRange q).map Sum.inl ++ (List.finRange q).map Sum.inr

/-- Row flag `a` or column flag `b`: XOR of the indicators of its row or column. -/
def rcBlk : Fin q ⊕ Fin q → List (Gate ι)
  | .inl a => (List.finRange q).map fun b => Gate.cnot (W.pI (a, b)) (W.rF a)
  | .inr b => (List.finRange q).map fun a => Gate.cnot (W.pI (a, b)) (W.cF b)

/-- All entries, twice. -/
def tIdx (q : ℕ) : List ((Fin q × Fin q) ⊕ (Fin q × Fin q)) :=
  ((List.finRange q ×ˢ List.finRange q).map Sum.inl) ++
    ((List.finRange q ×ˢ List.finRange q).map Sum.inr)

/-- The entry flags `R_a ⊕ P_{ab}` and `C_b ⊕ P_{ab}`. -/
def tBlk : (Fin q × Fin q) ⊕ (Fin q × Fin q) → List (Gate ι)
  | .inl p => [Gate.cnot (W.rF p.1) (W.t1 p), Gate.cnot (W.pI p) (W.t1 p)]
  | .inr p => [Gate.cnot (W.cF p.2) (W.t2 p), Gate.cnot (W.pI p) (W.t2 p)]

/-- The flag computation. -/
def flagG : List (Gate ι) := (rcIdx q).flatMap W.rcBlk ++ (tIdx q).flatMap W.tBlk

/-- All bits of all stored registers. -/
def cbIdx (q H w : ℕ) : List (Fin H × Enc q × Fin (w + w)) :=
  List.finRange H ×ˢ (encList q ×ˢ List.finRange (w + w))

/-- The controlled copies into bit `β` of the stored register `(c, k)`. -/
def copyBlk (x : Fin H × Enc q × Fin (w + w)) : List (Gate ι) :=
  (W.flags x.2.1).map fun f => Gate.toffoli f.2 (W.yW x.1 f.1 x.2.2) (W.sW x.1 x.2.1 x.2.2)

/-- The controlled copies. -/
def copyG : List (Gate ι) := (cbIdx q H w).flatMap W.copyBlk

/-- The forward part: flags, then copies. -/
def fwd : List (Gate ι) := W.flagG ++ W.copyG

/-- The forward part is classical. -/
lemma fwd_classical : ∀ g ∈ W.fwd, Circ.Classical g := by
  intro g hg
  simp only [fwd, flagG, copyG, List.mem_append, List.mem_flatMap] at hg
  rcases hg with (⟨i, -, hg⟩ | ⟨i, -, hg⟩) | ⟨i, -, hg⟩
  · rcases i with a | b <;> simp only [rcBlk, List.mem_map] at hg <;>
      (obtain ⟨_, -, rfl⟩ := hg; trivial)
  · rcases i with p | p <;> simp only [tBlk, List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      (rcases hg with rfl | rfl <;> trivial)
  · simp only [copyBlk, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg
    trivial

/-! ### Distinct wires -/

lemma pI_inj : Function.Injective W.pI := fun a b h => by simpa [pI] using W.inj h
lemma rF_inj : Function.Injective W.rF := fun a b h => by simpa [rF] using W.inj h
lemma cF_inj : Function.Injective W.cF := fun a b h => by simpa [cF] using W.inj h
lemma t1_inj : Function.Injective W.t1 := fun a b h => by simpa [t1] using W.inj h
lemma t2_inj : Function.Injective W.t2 := fun a b h => by simpa [t2] using W.inj h

lemma sW_inj {c c' : Fin H} {k k' : Enc q} {β β' : Fin (w + w)}
    (h : W.sW c k β = W.sW c' k' β') : c = c' ∧ k = k' ∧ β = β' := by
  have := W.inj h
  simp only [Sum.inr.injEq, Prod.mk.injEq] at this
  exact this

/-! ### The flags -/

/-- Clean routing work and stored registers. -/
def Clean (z : Bits ι) : Prop :=
  (∀ a, z (W.rF a) = false) ∧ (∀ b, z (W.cF b) = false) ∧ (∀ p, z (W.t1 p) = false) ∧
    (∀ p, z (W.t2 p) = false) ∧ ∀ c k β, z (W.sW c k β) = false

/-- The target of a row or column block. -/
def rcT : Fin q ⊕ Fin q → ι
  | .inl a => W.rF a
  | .inr b => W.cF b

/-- The target of an entry-flag block. -/
def tT : (Fin q × Fin q) ⊕ (Fin q × Fin q) → ι
  | .inl p => W.t1 p
  | .inr p => W.t2 p

lemma nodup_rcIdx : (rcIdx q).Nodup := by
  unfold rcIdx
  rw [List.nodup_append]
  refine ⟨(List.nodup_finRange q).map Sum.inl_injective,
    (List.nodup_finRange q).map Sum.inr_injective, ?_⟩
  intro x hx y hy hxy
  simp only [List.mem_map] at hx hy
  obtain ⟨a, -, rfl⟩ := hx
  obtain ⟨b, -, rfl⟩ := hy
  simp at hxy

lemma nodup_tIdx : (tIdx q).Nodup := by
  unfold tIdx
  have hp : (List.finRange q ×ˢ List.finRange q).Nodup :=
    (List.nodup_finRange q).product (List.nodup_finRange q)
  rw [List.nodup_append]
  refine ⟨hp.map Sum.inl_injective, hp.map Sum.inr_injective, ?_⟩
  intro x hx y hy hxy
  simp only [List.mem_map] at hx hy
  obtain ⟨a, -, rfl⟩ := hx
  obtain ⟨b, -, rfl⟩ := hy
  simp at hxy

lemma mem_rcIdx (i : Fin q ⊕ Fin q) : i ∈ rcIdx q := by
  rcases i with a | b <;> simp [rcIdx]

lemma mem_tIdx (i : (Fin q × Fin q) ⊕ (Fin q × Fin q)) : i ∈ tIdx q := by
  rcases i with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [tIdx, List.mem_product]

lemma rcT_inj : Function.Injective W.rcT := by
  rintro (a | b) (a' | b') h <;> simp only [rcT] at h
  · rw [W.rF_inj h]
  · exact absurd h (W.ne_of (by simp))
  · exact absurd h (W.ne_of (by simp))
  · rw [W.cF_inj h]

lemma tT_inj : Function.Injective W.tT := by
  rintro (a | b) (a' | b') h <;> simp only [tT] at h
  · rw [W.t1_inj h]
  · exact absurd h (W.ne_of (by simp))
  · exact absurd h (W.ne_of (by simp))
  · rw [W.t2_inj h]

lemma rcBlk_frame (i : Fin q ⊕ Fin q) :
    Circ.Frame (W.rcBlk i) (fun v => v = W.rcT i ∨ ∃ p, v = W.pI p) := by
  intro g hg v hv
  rcases i with a | b <;> simp only [rcBlk, List.mem_map] at hg <;>
    obtain ⟨x, -, rfl⟩ := hg <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv <;>
    rcases hv with rfl | rfl
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

lemma rcBlk_targets (i : Fin q ⊕ Fin q) : ∀ g ∈ W.rcBlk i, ∀ v ∈ g.targets, v = W.rcT i := by
  intro g hg v hv
  rcases i with a | b <;> simp only [rcBlk, List.mem_map] at hg <;>
    obtain ⟨x, -, rfl⟩ := hg <;>
    simpa [Gate.targets, rcT] using hv

lemma tBlk_frame (i : (Fin q × Fin q) ⊕ (Fin q × Fin q)) :
    Circ.Frame (W.tBlk i) (fun v => v = W.tT i ∨
      ((∃ a, v = W.rF a) ∨ (∃ b, v = W.cF b) ∨ ∃ p, v = W.pI p)) := by
  intro g hg v hv
  rcases i with p | p <;>
    simp only [tBlk, List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    rcases hg with rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv <;>
    rcases hv with rfl | rfl
  · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
  · exact Or.inl rfl

lemma tBlk_targets (i : (Fin q × Fin q) ⊕ (Fin q × Fin q)) :
    ∀ g ∈ W.tBlk i, ∀ v ∈ g.targets, v = W.tT i := by
  intro g hg v hv
  rcases i with p | p <;>
    simp only [tBlk, List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    rcases hg with rfl | rfl <;> simpa [Gate.targets, tT] using hv

/-- The row and column flags. -/
lemma rc_apply (z : Bits ι) :
    (∀ i, Circ.listFn ((rcIdx q).flatMap W.rcBlk) z (W.rcT i) =
      Circ.listFn (W.rcBlk i) z (W.rcT i)) ∧
    ∀ v, (∀ i, v ≠ W.rcT i) → Circ.listFn ((rcIdx q).flatMap W.rcBlk) z v = z v := by
  have D := Circ.listFn_flatMap_disjoint (rcIdx q) nodup_rcIdx W.rcBlk
    (fun i v => v = W.rcT i) (fun v => ∃ p, v = W.pI p)
    (fun i _ => W.rcBlk_frame i) (fun i _ => W.rcBlk_targets i)
    (fun i _ j _ hij v hi hj => hij (W.rcT_inj (hi.symm.trans hj)))
    (fun i _ v hv ⟨p, hp⟩ => by
      rcases i with a | b <;> exact W.ne_of (by simp) (hv.symm.trans hp)) z
  exact ⟨fun i => D.1 i (mem_rcIdx i) _ rfl, fun v hv => D.2 v (fun i _ h => hv i h)⟩

/-- The entry flags. -/
lemma t_apply (z : Bits ι) :
    (∀ i, Circ.listFn ((tIdx q).flatMap W.tBlk) z (W.tT i) =
      Circ.listFn (W.tBlk i) z (W.tT i)) ∧
    ∀ v, (∀ i, v ≠ W.tT i) → Circ.listFn ((tIdx q).flatMap W.tBlk) z v = z v := by
  have D := Circ.listFn_flatMap_disjoint (tIdx q) nodup_tIdx W.tBlk
    (fun i v => v = W.tT i)
    (fun v => (∃ a, v = W.rF a) ∨ (∃ b, v = W.cF b) ∨ ∃ p, v = W.pI p)
    (fun i _ => W.tBlk_frame i) (fun i _ => W.tBlk_targets i)
    (fun i _ j _ hij v hi hj => hij (W.tT_inj (hi.symm.trans hj)))
    (fun i _ v hv h => by
      rcases i with p | p <;>
        rcases h with ⟨a, ha⟩ | ⟨b, hb⟩ | ⟨p', hp'⟩ <;>
        first
        | exact W.ne_of (by simp) (hv.symm.trans ha)
        | exact W.ne_of (by simp) (hv.symm.trans hb)
        | exact W.ne_of (by simp) (hv.symm.trans hp')) z
  exact ⟨fun i => D.1 i (mem_tIdx i) _ rfl, fun v hv => D.2 v (fun i _ h => hv i h)⟩

/-- **The flags** on clean inputs with one-hot indicators of `s`. -/
lemma flagG_apply (s : Fin q × Fin q) (z : Bits ι) (hc : W.Clean z)
    (hs : ∀ p, z (W.pI p) = decide (p = s)) :
    (∀ a, Circ.listFn W.flagG z (W.rF a) = decide (a = s.1)) ∧
    (∀ b, Circ.listFn W.flagG z (W.cF b) = decide (b = s.2)) ∧
    (∀ p, Circ.listFn W.flagG z (W.t1 p) = xor (decide (p.1 = s.1)) (decide (p = s))) ∧
    (∀ p, Circ.listFn W.flagG z (W.t2 p) = xor (decide (p.2 = s.2)) (decide (p = s))) ∧
    ∀ v, (∀ i, v ≠ W.rcT i) → (∀ i, v ≠ W.tT i) → Circ.listFn W.flagG z v = z v := by
  obtain ⟨R1, R2⟩ := W.rc_apply z
  set z₁ := Circ.listFn ((rcIdx q).flatMap W.rcBlk) z with hz₁
  obtain ⟨T1, T2⟩ := W.t_apply z₁
  have hfl : Circ.listFn W.flagG z = Circ.listFn ((tIdx q).flatMap W.tBlk) z₁ := by
    rw [flagG, Circ.listFn_append]; rfl
  -- values of the row and column flags
  have hrow : ∀ a, z₁ (W.rF a) = decide (a = s.1) := by
    intro a
    have h := R1 (.inl a)
    simp only [rcT] at h
    rw [h]
    have e : W.rcBlk (.inl a) = (((List.finRange q).map fun b => W.pI (a, b)).map
        fun c => Gate.cnot c (W.rF a)) := by simp [rcBlk, List.map_map, Function.comp_def]
    rw [e, Circ.listFn_cnots_into _ _ (by
      intro c hc'; simp only [List.mem_map] at hc'; obtain ⟨b, -, rfl⟩ := hc'
      exact W.ne_of (by simp)), Function.update_self, hc.1 a,
      xorList_decide z (fun b => W.pI (a, b)) (fun b => (a, b) = s) _ (List.nodup_finRange q)
        (fun b _ => hs _) (fun b _ b' _ h h' => by
          have := h.trans h'.symm; simp only [Prod.mk.injEq] at this; exact this.2)]
    rw [Bool.false_xor]
    exact decide_eq_decide.2 ⟨fun ⟨b, _, hb⟩ => by rw [← hb], fun h =>
      ⟨s.2, List.mem_finRange _, Prod.ext h rfl⟩⟩
  have hcol : ∀ b, z₁ (W.cF b) = decide (b = s.2) := by
    intro b
    have h := R1 (.inr b)
    simp only [rcT] at h
    rw [h]
    have e : W.rcBlk (.inr b) = (((List.finRange q).map fun a => W.pI (a, b)).map
        fun c => Gate.cnot c (W.cF b)) := by simp [rcBlk, List.map_map, Function.comp_def]
    rw [e, Circ.listFn_cnots_into _ _ (by
      intro c hc'; simp only [List.mem_map] at hc'; obtain ⟨a, -, rfl⟩ := hc'
      exact W.ne_of (by simp)), Function.update_self, hc.2.1 b,
      xorList_decide z (fun a => W.pI (a, b)) (fun a => (a, b) = s) _ (List.nodup_finRange q)
        (fun a _ => hs _) (fun a _ a' _ h h' => by
          have := h.trans h'.symm; simp only [Prod.mk.injEq] at this; exact this.1)]
    rw [Bool.false_xor]
    exact decide_eq_decide.2 ⟨fun ⟨a, _, ha⟩ => by rw [← ha], fun h =>
      ⟨s.1, List.mem_finRange _, Prod.ext rfl h⟩⟩
  have hoff : ∀ v, (∀ i, v ≠ W.rcT i) → z₁ v = z v := fun v hv => R2 v hv
  have hpI : ∀ p, z₁ (W.pI p) = decide (p = s) := by
    intro p; rw [hoff _ (fun i => by rcases i with a | b <;> exact W.ne_of (by simp)), hs]
  refine ⟨fun a => ?_, fun b => ?_, fun p => ?_, fun p => ?_, fun v hv hv' => ?_⟩
  · rw [hfl, T2 _ (fun i => by rcases i with p | p <;> exact W.ne_of (by simp)), hrow]
  · rw [hfl, T2 _ (fun i => by rcases i with p | p <;> exact W.ne_of (by simp)), hcol]
  · have n1 : W.rF p.1 ≠ W.t1 p := W.ne_of (by simp)
    have n2 : W.pI p ≠ W.t1 p := W.ne_of (by simp)
    have h := T1 (.inl p)
    simp only [tT] at h
    rw [hfl, h]
    simp only [tBlk, Circ.listFn_cons, Function.comp_apply, Gate.fn, cnotFun, if_neg n1,
      if_neg n2, Circ.listFn, id, Function.update_self, Function.update_of_ne n2]
    rw [hoff _ (fun i => by rcases i with a | b <;> exact W.ne_of (by simp)), hc.2.2.1 p, hrow,
      hpI, Bool.false_xor]
  · have n1 : W.cF p.2 ≠ W.t2 p := W.ne_of (by simp)
    have n2 : W.pI p ≠ W.t2 p := W.ne_of (by simp)
    have h := T1 (.inr p)
    simp only [tT] at h
    rw [hfl, h]
    simp only [tBlk, Circ.listFn_cons, Function.comp_apply, Gate.fn, cnotFun, if_neg n1,
      if_neg n2, Circ.listFn, id, Function.update_self, Function.update_of_ne n2]
    rw [hoff _ (fun i => by rcases i with a | b <;> exact W.ne_of (by simp)), hc.2.2.2.1 p, hcol,
      hpI, Bool.false_xor]
  · rw [hfl, T2 v hv', hoff v hv]

/-! ### The copies -/

lemma flags_ne_sW (k : Enc q) (f : Fin 3 × ι) (hf : f ∈ W.flags k) (c : Fin H) (k' : Enc q)
    (β : Fin (w + w)) : f.2 ≠ W.sW c k' β := by
  rcases k with p | a | b
  · simp only [flags, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact W.ne_of (by simp)
  · simp only [flags, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact W.ne_of (by simp)
  · simp only [flags, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact W.ne_of (by simp)

lemma nodup_cbIdx : (cbIdx q H w).Nodup :=
  (List.nodup_finRange H).product ((nodup_encList q).product (List.nodup_finRange _))

lemma mem_cbIdx (x : Fin H × Enc q × Fin (w + w)) : x ∈ cbIdx q H w := by
  obtain ⟨c, k, β⟩ := x
  simp [cbIdx, List.mem_product, mem_encList]

/-- The controlled copies. -/
lemma copy_apply (z : Bits ι) :
    (∀ c k β, Circ.listFn W.copyG z (W.sW c k β) =
      xor (z (W.sW c k β)) (andXor z ((W.flags k).map fun f => (f.2, W.yW c f.1 β)))) ∧
    ∀ v, (∀ c k β, v ≠ W.sW c k β) → Circ.listFn W.copyG z v = z v := by
  have D := Circ.listFn_flatMap_disjoint (cbIdx q H w) nodup_cbIdx W.copyBlk
    (fun x v => v = W.sW x.1 x.2.1 x.2.2) (fun v => ∀ c k β, v ≠ W.sW c k β)
    (fun x _ g hg v hv => by
      simp only [copyBlk, List.mem_map] at hg
      obtain ⟨f, hf, rfl⟩ := hg
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inr fun c k β => W.flags_ne_sW _ f hf c k β
      · exact Or.inr fun c k β => W.ne_of (by simp)
      · exact Or.inl rfl)
    (fun x _ g hg v hv => by
      simp only [copyBlk, List.mem_map] at hg
      obtain ⟨f, hf, rfl⟩ := hg
      simpa [Gate.targets] using hv)
    (fun x _ x' _ hxx' v hv hv' => by
      obtain ⟨h1, h2, h3⟩ := W.sW_inj (hv.symm.trans hv')
      exact hxx' (Prod.ext h1 (Prod.ext h2 h3)))
    (fun x _ v hv h => h _ _ _ hv) z
  refine ⟨fun c k β => ?_, fun v hv => D.2 v (fun x _ h => hv _ _ _ h)⟩
  show Circ.listFn ((cbIdx q H w).flatMap W.copyBlk) z (W.sW c k β) = _
  rw [D.1 (c, k, β) (mem_cbIdx _) _ rfl]
  have e : W.copyBlk (c, k, β) = ((W.flags k).map fun f => (f.2, W.yW c f.1 β)).map
      fun p => Gate.toffoli p.1 p.2 (W.sW c k β) := by
    simp [copyBlk, List.map_map, Function.comp_def]
  rw [e, listFn_tofs_into _ _ (by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨f, hf, rfl⟩ := hp
    exact ⟨W.flags_ne_sW _ f hf c k β, W.ne_of (by simp)⟩), Function.update_self]

/-- Every gate of the forward part targets a flag or a stored register. -/
lemma fwd_targets : ∀ g ∈ W.fwd, ∀ v ∈ g.targets,
    (∃ i, v = W.rcT i) ∨ (∃ i, v = W.tT i) ∨ ∃ c k β, v = W.sW c k β := by
  intro g hg v hv
  simp only [fwd, flagG, copyG, List.mem_append, List.mem_flatMap] at hg
  rcases hg with (⟨i, -, hg⟩ | ⟨i, -, hg⟩) | ⟨x, -, hg⟩
  · exact Or.inl ⟨i, W.rcBlk_targets i g hg v hv⟩
  · exact Or.inr (Or.inl ⟨i, W.tBlk_targets i g hg v hv⟩)
  · simp only [copyBlk, List.mem_map] at hg
    obtain ⟨f, -, rfl⟩ := hg
    simp only [Gate.targets, List.mem_singleton] at hv
    exact Or.inr (Or.inr ⟨_, _, _, hv⟩)

/-- Wires off the flags and the stored registers are unchanged, in particular the outer label,
the indicators, the destination pairs and every spectator. -/
lemma fwd_off (z : Bits ι) (v : ι) (h1 : ∀ i, v ≠ W.rcT i) (h2 : ∀ i, v ≠ W.tT i)
    (h3 : ∀ c k β, v ≠ W.sW c k β) : Circ.listFn W.fwd z v = z v := by
  apply Circ.listFn_apply_of_not_target
  intro g hg hv
  rcases W.fwd_targets g hg v hv with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨c, k, β, h⟩
  · exact h1 i hi
  · exact h2 i hi
  · exact h3 c k β h

lemma fwd_lab (z : Bits ι) (i : Fin L) : Circ.listFn W.fwd z (W.lab i) = z (W.lab i) :=
  W.fwd_off z _ (fun j => by rcases j with a | b <;> exact W.ne_of (by simp))
    (fun j => by rcases j with p | p <;> exact W.ne_of (by simp)) (fun _ _ _ => W.ne_of (by simp))

/-- **The stored registers after the copies**: the destination pair of the recovery set using
the stored matrix, or zero. -/
theorem fwd_sW (s : Fin q × Fin q) (z : Bits ι) (hc : W.Clean z)
    (hs : ∀ p, z (W.pI p) = decide (p = s)) (c : Fin H) (k : Enc q) (β : Fin (w + w)) :
    Circ.listFn W.fwd z (W.sW c k β) = stored (dest s k) (fun d => z (W.yW c d β)) := by
  obtain ⟨F1, F2, F3, F4, F5⟩ := W.flagG_apply s z hc hs
  have hfwd : Circ.listFn W.fwd z = Circ.listFn W.copyG (Circ.listFn W.flagG z) := by
    rw [fwd, Circ.listFn_append]; rfl
  rw [hfwd, (W.copy_apply _).1]
  have hy : ∀ d, Circ.listFn W.flagG z (W.yW c d β) = z (W.yW c d β) := fun d =>
    F5 _ (fun i => by rcases i with a | b <;> exact W.ne_of (by simp))
      (fun i => by rcases i with p | p <;> exact W.ne_of (by simp))
  have hsw : Circ.listFn W.flagG z (W.sW c k β) = false := by
    rw [F5 _ (fun i => by rcases i with a | b <;> exact W.ne_of (by simp))
      (fun i => by rcases i with p | p <;> exact W.ne_of (by simp)), hc.2.2.2.2 c k β]
  have hp : ∀ p, Circ.listFn W.flagG z (W.pI p) = decide (p = s) := fun p => by
    rw [F5 _ (fun i => by rcases i with a | b <;> exact W.ne_of (by simp))
      (fun i => by rcases i with p | p <;> exact W.ne_of (by simp)), hs]
  rw [hsw, Bool.false_xor]
  rcases k with p | a | b
  · simp only [flags, List.map_cons, List.map_nil, andXor, List.foldr_cons, List.foldr_nil, hp,
      F3, F4, hy, Bool.xor_false]
    rw [dest_inl_eq]
    by_cases h1 : p = s
    · subst h1; simp [stored]
    · by_cases h2 : p.1 = s.1
      · have h3 : p.2 ≠ s.2 := fun h => h1 (Prod.ext h2 h)
        simp [stored, h1, h2, h3]
      · by_cases h3 : p.2 = s.2 <;> simp [stored, h1, h2, h3]
  · simp only [flags, List.map_cons, List.map_nil, andXor, List.foldr_cons, List.foldr_nil, F1,
      hy, Bool.xor_false]
    rw [dest_row_eq]
    by_cases h : a = s.1 <;> simp [stored, h]
  · simp only [flags, List.map_cons, List.map_nil, andXor, List.foldr_cons, List.foldr_nil, F2,
      hy, Bool.xor_false]
    rw [dest_col_eq]
    by_cases h : b = s.2 <;> simp [stored, h]

/-! ### The joint phase -/

/-- The joint phase of the stored registers, `Σ_{c,k} Q_{A_{c,k}(x)}(r_{c,k})`, where `A_{c,k}(x)`
is stored matrix `k` of triple `c` at the outer label `x` (`Parity.encVal`). -/
def jointPh (F : Data L q H w) (z : Bits ι) : ZMod 2 :=
  ∑ c, ∑ k, zquad (blockQ (encVal (fun p => F (z ∘ W.lab) p c) k)) (fun β => z (W.sW c k β))

/-- The phase on the destination pairs: `Σ_c Σ_d Q_{F_{x,s,c}}(y_{c,d})` for the entry `s` marked by
the indicators. -/
def destPh (F : Data L q H w) (z : Bits ι) : ZMod 2 :=
  ∑ c, ∑ d : Fin 3, ∑ p, bv (z (W.pI p)) *
    zquad (blockQ (F (z ∘ W.lab) p c)) (fun β => z (W.yW c d β))

/-- **The joint phase after the copies** is the phase on the destination pairs. -/
theorem jointPh_fwd (F : Data L q H w) (s : Fin q × Fin q) (z : Bits ι) (hc : W.Clean z)
    (hs : ∀ p, z (W.pI p) = decide (p = s)) :
    W.jointPh F (Circ.listFn W.fwd z) = W.destPh F z := by
  have hlab : Circ.listFn W.fwd z ∘ W.lab = z ∘ W.lab := funext fun i => W.fwd_lab z i
  unfold jointPh destPh
  rw [hlab]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp_rw [W.fwd_sW s z hc hs c]
  rw [sum_stored (fun p => F (z ∘ W.lab) p c) s (fun d β => z (W.yW c d β))]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp only [hs, bv, decide_eq_true_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- **The supply as an operator** (Eqs. (170), (171)). On inputs with clean routing work and
stored registers and one-hot indicators of an entry `s`, with arbitrary coherent outer labels,
entries, destination pairs and spectators, copying, applying the joint phase once and uncopying
applies the phase `Σ_c Σ_d Q_{F_{x,s,c}}(y_{c,d})` to the destination pairs and restores
everything else. -/
theorem conj_jointPh (F : Data L q H w) {K : Type*} (E : Matrix (Bits ι) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) :
    Circ.listOp W.fwd.reverse * phOp (W.jointPh F) * Circ.listOp W.fwd * E =
      phOp (W.destPh F) * E := by
  unfold phOp
  rw [Parity.listOp_conj_mono_id W.fwd_classical]
  apply Circ.mono_id_mul_congr
  intro z k hz
  obtain ⟨hc, s, hs⟩ := hE z k hz
  rw [W.jointPh_fwd F s z hc hs]

/-! ### The circuits -/

/-- The supply circuit around an implementation `ph` of the joint phase: the copies, `ph`, and
the copies undone. -/
def circ (ph : Circ ι) : Circ ι :=
  (Circ.ofList W.fwd).seq (ph.seq (Circ.ofList W.fwd.reverse))

/-- **The supply with a measured joint phase.** If `ph` applies the joint phase to the copied
input with record weights `γ`, the supply applies the destination phase with the same weights,
for arbitrary coherent outer labels, entries, destination pairs and spectators, and restores all
routing work and stored registers. -/
theorem records (F : Data L q H w) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 → W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s))
    {ph : Circ ι} {γ : List ℝ}
    (hph : RecordsAre ph (Circ.listOp W.fwd * E)
      (phOp (W.jointPh F) * (Circ.listOp W.fwd * E)) 1 γ) :
    RecordsAre (W.circ ph) E (phOp (W.destPh F) * E) 1 γ := by
  unfold circ
  apply RecordsAre.ofList_seq
  have h := Parity.RecordsAre.seq_ofList (gs := W.fwd.reverse) hph
  have e : Circ.listOp W.fwd.reverse * (phOp (W.jointPh F) * (Circ.listOp W.fwd * E)) =
      phOp (W.destPh F) * E := by
    rw [← W.conj_jointPh F E hE]; simp only [Matrix.mul_assoc]
  rwa [e] at h

/-- The joint phase for a fixed table: controlled-`Z` gates between the two halves of every
stored register. -/
def czJoint (M : Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2)) : List (Gate ι) :=
  (List.finRange H ×ˢ encList q).flatMap fun ck =>
    Circ.czReg (encVal (fun p => M p ck.1) ck.2) (fun i => W.sW ck.1 ck.2 (Fin.castAdd w i))
      (fun j => W.sW ck.1 ck.2 (Fin.natAdd w j))

lemma listOp_czJoint (M : Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2)) :
    Circ.listOp (W.czJoint M) = phOp (W.jointPh fun _ => M) := by
  unfold czJoint
  have hb : ∀ ck ∈ List.finRange H ×ˢ encList q,
      Circ.listOp (Circ.czReg (encVal (fun p => M p ck.1) ck.2)
        (fun i => W.sW ck.1 ck.2 (Fin.castAdd w i)) (fun j => W.sW ck.1 ck.2 (Fin.natAdd w j))) =
      phOp (fun z => Circ.zbil (encVal (fun p => M p ck.1) ck.2)
        (z ∘ fun i => W.sW ck.1 ck.2 (Fin.castAdd w i))
        (z ∘ fun j => W.sW ck.1 ck.2 (Fin.natAdd w j))) := by
    intro ck _
    rw [Circ.listOp_czReg]
    rfl
  rw [listOp_flatMap_phOp _ _ _ hb]
  congr 1
  funext z
  rw [sum_list_eq_univ _ ((List.nodup_finRange H).product (nodup_encList q))
    (fun x => by obtain ⟨c, k⟩ := x; simp [List.mem_product, mem_encList]), Fintype.sum_prod_type]
  unfold jointPh
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [zquad_blockQ]
  rfl

/-- **The supply for a fixed table**, measurement free: copies, controlled-`Z` gates and the
copies undone. -/
theorem records_fixed (M : Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 → W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) :
    RecordsAre (W.circ (Circ.ofList (W.czJoint M))) E (phOp (W.destPh fun _ => M) * E) 1 [1] :=
  W.records _ hE (by rw [RecordsAre.ofList_iff, W.listOp_czJoint]; simp)

/-- Hadamards on all destination pairs: the three uniform pairs of every triple. -/
def hY : List (Gate ι) :=
  (List.finRange H ×ˢ List.finRange 3).flatMap fun cd => Circ.hReg (W.yW cd.1 cd.2)

lemma frame_hY : Circ.Frame W.hY (fun v => ∃ c d β, W.yW c d β = v) := by
  intro g hg v hv
  simp only [hY, List.mem_flatMap] at hg
  obtain ⟨cd, -, hg⟩ := hg
  obtain ⟨β, hβ⟩ := Parity.frame_hReg _ g hg v hv
  exact ⟨_, _, β, hβ⟩

lemma indep_good : Parity.Indep (fun v => ∃ c d β, W.yW c d β = v)
    (fun z => W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) := by
  intro z z' hz
  have hr : ∀ a, z (W.rF a) = z' (W.rF a) := fun a =>
    hz _ (by rintro ⟨c, d, β, h⟩; exact W.ne_of (by simp) h)
  have hc : ∀ b, z (W.cF b) = z' (W.cF b) := fun b =>
    hz _ (by rintro ⟨c, d, β, h⟩; exact W.ne_of (by simp) h)
  have h1 : ∀ p, z (W.t1 p) = z' (W.t1 p) := fun p =>
    hz _ (by rintro ⟨c, d, β, h⟩; exact W.ne_of (by simp) h)
  have h2 : ∀ p, z (W.t2 p) = z' (W.t2 p) := fun p =>
    hz _ (by rintro ⟨c, d, β, h⟩; exact W.ne_of (by simp) h)
  have hs : ∀ c k β, z (W.sW c k β) = z' (W.sW c k β) := fun c k β =>
    hz _ (by rintro ⟨c', d, β', h⟩; exact W.ne_of (by simp) h)
  have hp : ∀ p, z (W.pI p) = z' (W.pI p) := fun p =>
    hz _ (by rintro ⟨c, d, β, h⟩; exact W.ne_of (by simp) h)
  simp only [Clean, hr, hc, h1, h2, hs, hp]

/-- **The three phase states** (Eq. (171)): Hadamards on the destination pairs, then the supply.
On inputs whose destination pairs are zero this prepares, for every coherent outer label `x` and
entry `s`, the phase state (158) of `F_{x,s,c}` on each of the three pairs of every triple `c`. -/
theorem records_states (F : Data L q H w) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 → W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s))
    {ph : Circ ι} {γ : List ℝ}
    (hph : RecordsAre ph (Circ.listOp W.fwd * (Circ.listOp W.hY * E))
      (phOp (W.jointPh F) * (Circ.listOp W.fwd * (Circ.listOp W.hY * E))) 1 γ) :
    RecordsAre ((Circ.ofList W.hY).seq (W.circ ph)) E
      (phOp (W.destPh F) * (Circ.listOp W.hY * E)) 1 γ := by
  apply RecordsAre.ofList_seq
  exact W.records F (Parity.supp_listOp_mul W.frame_hY W.indep_good hE) hph

/-- The fixed-table version of `records_states`, measurement free with a single record. -/
theorem records_states_fixed (M : Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 → W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) :
    RecordsAre ((Circ.ofList W.hY).seq (W.circ (Circ.ofList (W.czJoint M)))) E
      (phOp (W.destPh fun _ => M) * (Circ.listOp W.hY * E)) 1 [1] :=
  W.records_states _ hE (by rw [RecordsAre.ofList_iff, W.listOp_czJoint]; simp)

/-! ### A joint phase that consumes a resource -/

/-- **The supply with a joint phase that changes the rest of the input**, for instance by consuming
a pending parent phase state on a separate resource and resetting it. If `ph` takes the copied
input `R E_in` to `D_joint R E_out` with record weights `γ`, the supply takes `E_in` to
`D_dest E_out` with the same weights; only `E_out` needs clean routing work and one-hot
indicators. `records` is the case `E_in = E_out`. -/
theorem records_change (F : Data L q H w) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {Ein Eout : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, Eout z k ≠ 0 → W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s))
    {ph : Circ ι} {γ : List ℝ}
    (hph : RecordsAre ph (Circ.listOp W.fwd * Ein)
      (phOp (W.jointPh F) * (Circ.listOp W.fwd * Eout)) 1 γ) :
    RecordsAre (W.circ ph) Ein (phOp (W.destPh F) * Eout) 1 γ := by
  unfold circ
  apply RecordsAre.ofList_seq
  have h := Parity.RecordsAre.seq_ofList (gs := W.fwd.reverse) hph
  have e : Circ.listOp W.fwd.reverse * (phOp (W.jointPh F) * (Circ.listOp W.fwd * Eout)) =
      phOp (W.destPh F) * Eout := by
    rw [← W.conj_jointPh F Eout hE]
    simp only [Matrix.mul_assoc]
  rwa [e] at h

/-- **The three phase states with a joint phase that changes the rest of the input** (Eq. (171)):
Hadamards on the destination pairs, then the supply. `records_states` is the case
`E_in = E_out`. -/
theorem records_states_change (F : Data L q H w) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {Ein Eout : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, Eout z k ≠ 0 → W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s))
    {ph : Circ ι} {γ : List ℝ}
    (hph : RecordsAre ph (Circ.listOp W.fwd * (Circ.listOp W.hY * Ein))
      (phOp (W.jointPh F) * (Circ.listOp W.fwd * (Circ.listOp W.hY * Eout))) 1 γ) :
    RecordsAre ((Circ.ofList W.hY).seq (W.circ ph)) Ein
      (phOp (W.destPh F) * (Circ.listOp W.hY * Eout)) 1 γ := by
  apply RecordsAre.ofList_seq
  exact W.records_change F (Parity.supp_listOp_mul W.frame_hY W.indep_good hE) hph

/-- `records` is the case `E_in = E_out` of `records_change`. -/
example (F : Data L q H w) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 → W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s))
    {ph : Circ ι} {γ : List ℝ}
    (hph : RecordsAre ph (Circ.listOp W.fwd * E)
      (phOp (W.jointPh F) * (Circ.listOp W.fwd * E)) 1 γ) :
    RecordsAre (W.circ ph) E (phOp (W.destPh F) * E) 1 γ :=
  W.records_change F hE hph

/-! ### Counts and legalisation -/

lemma length_rcBlk (i : Fin q ⊕ Fin q) : (W.rcBlk i).length = q := by
  rcases i with a | b <;> simp [rcBlk]

lemma length_tBlk (i : (Fin q × Fin q) ⊕ (Fin q × Fin q)) : (W.tBlk i).length = 2 := by
  rcases i with p | p <;> rfl

/-- **The flag computation**: `6q²` CNOTs (`2q²` for the row and column flags, `4q²` for the entry
flags). -/
lemma length_flagG : W.flagG.length = 6 * (q * q) := by
  unfold flagG
  rw [List.length_append, length_flatMap_const _ _ q (fun i _ => W.length_rcBlk i),
    length_flatMap_const _ _ 2 (fun i _ => W.length_tBlk i)]
  simp only [rcIdx, tIdx, List.length_append, List.length_map, List.length_finRange,
    List.length_product]
  ring

lemma sum_length_flags : ∑ k : Enc q, (W.flags k).length = 3 * (q * q) + 2 * q := by
  simp only [Fintype.sum_sum_type, flags, List.length_cons, List.length_nil, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

/-- **The controlled copies**: one Toffoli gate per flag read, `3` for every member and `1` for every
row or column sum, on each of the `2w` bits of each triple: `2wH(3q² + 2q)` Toffoli gates. -/
lemma length_copyG : W.copyG.length = H * (w + w) * (3 * (q * q) + 2 * q) := by
  unfold copyG
  rw [List.length_flatMap]
  simp only [copyBlk, List.length_map]
  rw [sum_list_eq_univ _ nodup_cbIdx mem_cbIdx (fun x => (W.flags x.2.1).length),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  rw [← Finset.mul_sum, W.sum_length_flags]
  ring

lemma length_fwd : W.fwd.length = 6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q) := by
  rw [fwd, List.length_append, W.length_flagG, W.length_copyG]

lemma tof_flagG : (W.flagG.map Gate.tof).sum = 0 := by
  apply List.sum_eq_zero
  intro n hn
  simp only [List.mem_map, flagG, List.mem_append, List.mem_flatMap] at hn
  obtain ⟨g, hg, rfl⟩ := hn
  rcases hg with ⟨i, -, hg⟩ | ⟨i, -, hg⟩
  · rcases i with a | b <;> simp only [rcBlk, List.mem_map] at hg <;>
      (obtain ⟨_, -, rfl⟩ := hg; rfl)
  · rcases i with p | p <;> simp only [tBlk, List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      (rcases hg with rfl | rfl <;> rfl)

lemma tof_copyG : (W.copyG.map Gate.tof).sum = W.copyG.length := by
  apply sum_map_eq_length
  intro g hg
  simp only [copyG, List.mem_flatMap, copyBlk, List.mem_map] at hg
  obtain ⟨_, -, _, -, rfl⟩ := hg
  rfl

/-- The Toffoli gates of the forward part are the flag reads of the copies. -/
lemma tof_fwd : (W.fwd.map Gate.tof).sum = H * (w + w) * (3 * (q * q) + 2 * q) := by
  rw [fwd, List.map_append, List.sum_append, W.tof_flagG, W.tof_copyG, W.length_copyG, zero_add]

lemma fwd_elem : ∀ g ∈ W.fwd, g.Elem := by
  intro g hg
  simp only [fwd, flagG, copyG, List.mem_append, List.mem_flatMap] at hg
  rcases hg with (⟨i, -, hg⟩ | ⟨i, -, hg⟩) | ⟨x, -, hg⟩
  · rcases i with a | b <;> simp only [rcBlk, List.mem_map] at hg <;>
      (obtain ⟨_, -, rfl⟩ := hg; exact W.ne_of (by simp))
  · rcases i with p | p <;> simp only [tBlk, List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      (rcases hg with rfl | rfl <;> exact W.ne_of (by simp))
  · simp only [copyBlk, List.mem_map] at hg
    obtain ⟨f, hf, rfl⟩ := hg
    refine ⟨?_, W.flags_ne_sW _ f hf _ _ _, W.ne_of (by simp)⟩
    obtain ⟨c, k, β⟩ := x
    rcases k with p | a | b
    · simp only [flags, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> exact W.ne_of (by simp)
    · simp only [flags, List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf; exact W.ne_of (by simp)
    · simp only [flags, List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf; exact W.ne_of (by simp)

/-- **Counts of the supply circuit**, separately from the joint phase `ph`: the routing uses
`2·6q²` CNOT gates and `2·2wH(3q² + 2q)` Toffoli gates (the flag reads of the copies and of
their reversal), all elementary. -/
theorem counts (ph : Circ ι) :
    (W.circ ph).tofCount = 2 * (H * (w + w) * (3 * (q * q) + 2 * q)) + ph.tofCount ∧
      (W.circ ph).opCount =
        2 * (6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q)) + ph.opCount ∧
      (ph.Elem → (W.circ ph).Elem) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · simp only [circ, Circ.tofCount_seq, Circ.tofCount_ofList, List.map_reverse, List.sum_reverse,
      W.tof_fwd]
    ring
  · simp only [circ, Circ.opCount_seq, Circ.opCount_ofList, List.length_reverse, W.length_fwd]
    ring
  · exact (Circ.elem_ofList W.fwd_elem).seq (h.seq (Circ.elem_ofList fun g hg =>
      W.fwd_elem g (List.mem_reverse.1 hg)))

/-- The fixed-table joint phase: at most `2w²` controlled-`Z` gates per stored matrix, no
Toffoli gates. -/
lemma tof_czJoint (M : Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2)) :
    ((W.czJoint M).map Gate.tof).sum = 0 := by
  apply List.sum_eq_zero
  intro n hn
  simp only [List.mem_map, czJoint, List.mem_flatMap, Circ.czReg, List.mem_filter] at hn
  obtain ⟨g, ⟨_, -, _, -, _, -, rfl⟩, rfl⟩ := hn
  rfl

/-- **Legalisation preserves the records**: the elementary circuit `Circ.legal` of the supply has
the same records, so `records` holds for it verbatim; it is elementary when `ph` has no `T` gates,
with no more Toffoli gates and at most three operations per operation. -/
theorem records_legal (F : Data L q H w) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 → W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s))
    {ph : Circ ι} {γ : List ℝ}
    (hph : RecordsAre ph (Circ.listOp W.fwd * E)
      (phOp (W.jointPh F) * (Circ.listOp W.fwd * E)) 1 γ) :
    RecordsAre (Circ.legal (W.circ ph)) E (phOp (W.destPh F) * E) 1 γ :=
  RecordsAre.legal_iff.2 (W.records F hE hph)

theorem counts_legal (ph : Circ ι) (hN : ph.NoT) :
    (Circ.legal (W.circ ph)).Elem ∧
      (Circ.legal (W.circ ph)).tofCount ≤
        2 * (H * (w + w) * (3 * (q * q) + 2 * q)) + ph.tofCount ∧
      (Circ.legal (W.circ ph)).opCount ≤
        3 * (2 * (6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q)) + ph.opCount) := by
  have hN' : (W.circ ph).NoT :=
    (Circ.noT_ofList fun g hg => (W.fwd_elem g hg).noT).seq (hN.seq (Circ.noT_ofList
      fun g hg => (W.fwd_elem g (List.mem_reverse.1 hg)).noT))
  obtain ⟨ht, ho, -⟩ := W.counts ph
  refine ⟨Circ.elem_legal hN', ?_, ?_⟩
  · rw [← ht]; exact Circ.tofCount_legal_le _
  · rw [← ho]; exact Circ.opCount_legal_le _

/-- The wires of the supply: the outer label, `q²` indicators, `2q + 2q²` flags, the `3·2w` qubits of
the three pairs of each triple and the `(q² + 2q)·2w` qubits of its stored registers. -/
lemma card_reg : Fintype.card (Reg L q H w) =
    L + q * q + 2 * q + 2 * (q * q) + H * (3 * (w + w)) + H * ((q * q + 2 * q) * (w + w)) := by
  simp only [Reg, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

end Wires

end Supply

end Graded
