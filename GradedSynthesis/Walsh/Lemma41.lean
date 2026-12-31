import GradedSynthesis.Walsh.WordGates
import GradedSynthesis.Walsh.Balance
import GradedSynthesis.Precision.Batch
import GradedSynthesis.Round.Core

/-!
# Lemma 5.2: circuits and the balancing statement

* `WG.coherent_circuit`: **one elementary circuit** on the persistent wires
  `Fin 2 ⊕ (Fin r ⊕ (Fin u ⊕ Fin β))` (two mode bits, the seed, the data) and
  `(6t + 1)(u + β) + 2` temporaries implements `modeSelect (walshUB u β hq t)` (forward word,
  its adjoint and the identity on the two unused modes, coherently in the seed) under the clean
  embedding, with at most `3 · opW t (u + β)` operations.
* `WG.seed_circuit`: for each seed `ω`, preparing the forward mode and `ω` on clean temporaries
  and erasing them gives an elementary circuit on the data with `2 + r + (6t + 1)(u + β) + 2`
  temporaries implementing `walshUB u β hq t ω`, with at most
  `3 (opW t (u + β) + 2 (r + 1))` operations.
* `Round.balancingStatement`: **`BalancingStatement`** (Lemma 5.2) with `C = 4096`, `K = 4`.
* `Round.walsh_coherent_circuit`: the coherent circuit at `t = tW l` with bounds common to all
  eligible `u, β`.
* The consequences of Lemma 5.2 without its hypothesis: `Round.basesSupply`,
  `Round.exists_accepted_prog`, `Round.conc_exists_desc'`.
* `Round.walsh_desc`, `Round.walsh_generated`: finite and generated descriptors of the Walsh family.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Walsh

namespace WG

variable (u β t : ℕ)

/-! ### Gates and counts -/

lemma mem_hReg {ι : Type*} {m : ℕ} {r : Fin m → ι} {g : Gate ι} (hg : g ∈ Circ.hReg r) :
    ∃ i, g = Gate.h (r i) := by
  simp only [Circ.hReg, Circ.hLayer, List.mem_map, List.mem_ofFn] at hg
  obtain ⟨w, ⟨i, rfl⟩, rfl⟩ := hg
  exact ⟨i, rfl⟩

lemma length_hReg {ι : Type*} {m : ℕ} (r : Fin m → ι) : (Circ.hReg r).length = m := by
  simp [Circ.hReg, Circ.hLayer]

variable (hq : u + β ≠ 0)

lemma fullW_noT : ∀ g ∈ fullW u β t hq, g.NoT := by
  intro g hg
  simp only [fullW, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact (encW_classical u β t g hg).noT
  · rcases mem_zigC _ _ hg with hg | ⟨l, hl, hg⟩
    · obtain ⟨i, rfl⟩ := mem_hReg hg
      trivial
    · simp only [List.mem_map, List.mem_finRange, true_and] at hl
      obtain ⟨i, rfl⟩ := hl
      simp only [stepW, sgW, List.mem_append, List.mem_singleton, List.mem_reverse] at hg
      rcases hg with ((hg | hg) | hg) | ((hg | hg) | hg)
      · exact (classical_evW u β t hq _ g hg).noT
      · subst hg
        trivial
      · exact (classical_evW u β t hq _ g hg).noT
      · exact (classical_evW u β t hq _ g hg).noT
      · subst hg
        trivial
      · exact (classical_evW u β t hq _ g hg).noT
  · exact (encW_classical u β t g hg).noT

/-- The operation count of the coherent gate list. -/
def opW (t q : ℕ) : ℕ := 8 + (8 * t + 1) * (8 * t * (3 * q * q + q) + 2) + 8 * t * q

lemma length_stepW (i : Fin (8 * t + 1)) :
    (stepW u β t hq i).length ≤ 8 * t * (3 * (u + β) * (u + β) + (u + β)) + 2 := by
  have h1 := length_evL_le hq (dataW u β t) (2 * t) (seedW u β t i) (hW u β t) (cW u β t)
  have h2 := length_evL_le hq (dataW u β t) (2 * t) (seedW u β t (Fin.rev i)) (hW u β t)
    (cW u β t)
  simp only [stepW, sgW, evW, List.length_append, List.length_reverse, List.length_singleton]
  have e : 8 * t * (3 * (u + β) * (u + β) + (u + β)) =
      4 * (2 * t * (3 * (u + β) * (u + β) + (u + β))) := by ring
  omega

lemma length_fullW : (fullW u β t hq).length ≤ opW t (u + β) := by
  have hz := length_zigC_le (Circ.hReg (dataW u β t))
    (8 * t * (3 * (u + β) * (u + β) + (u + β)) + 2)
    ((List.finRange (8 * t + 1)).map (stepW u β t hq)) (by
      intro g hg
      simp only [List.mem_map, List.mem_finRange, true_and] at hg
      obtain ⟨i, rfl⟩ := hg
      exact length_stepW u β t hq i)
  simp only [List.length_map, List.length_finRange, length_hReg, Nat.add_sub_cancel] at hz
  simp only [fullW, bodyW, List.length_append, List.length_reverse, encW, List.length_cons,
    List.length_nil, opW]
  omega

lemma card_Sw : Fintype.card (Sw u β t) = (6 * t + 1) * (u + β) + 2 := by
  simp only [Sw, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-! ### The coherent circuit -/

/-- **Lemma 5.2, the coherent circuit.** One elementary circuit with two mode bits and the seed
among its persistent wires implements the forward word, its adjoint and the identity on the two
unused modes, coherently in the seed and the data, with every temporary restored. -/
theorem coherent_circuit :
    ∃ c : Circ ((Fin 2 ⊕ (Fin (seedLen (8 * t) (2 * t) (u + β)) ⊕ (Fin u ⊕ Fin β))) ⊕
        Fin ((6 * t + 1) * (u + β) + 2)),
      c.Elem ∧
      Implements c (cleanEmb (Fin 2 ⊕ (Fin (seedLen (8 * t) (2 * t) (u + β)) ⊕ (Fin u ⊕ Fin β)))
        (Fin ((6 * t + 1) * (u + β) + 2))) (modeSelect (walshUB u β hq t)) ∧
      c.opCount ≤ 3 * opW t (u + β) := by
  let e : Sw u β t ≃ Fin ((6 * t + 1) * (u + β) + 2) := Fintype.equivFinOfCardEq (card_Sw u β t)
  refine ⟨(Circ.legal (Circ.ofList (fullW u β t hq))).map (Sum.map id e), ?_, ?_, ?_⟩
  · exact (Circ.elem_legal (Circ.noT_ofList (fullW_noT u β t hq))).map
      (Sum.map_injective.2 ⟨Function.injective_id, e.injective⟩)
  · exact Batch.implements_mapT (Circ.implements_legal
      (implements_of_recs (Circ.recs_ofList _) (listOp_fullW_mul u β t hq))) e.injective
  · rw [Circ.opCount_map]
    refine (Circ.opCount_legal_le _).trans ?_
    rw [Circ.opCount_ofList]
    exact Nat.mul_le_mul_left 3 (length_fullW u β t hq)

/-! ### Fixing the mode and the seed -/

/-- The temporaries of the per-seed circuit: modes, seed and scratch. -/
abbrev Tw : Type := (Fin 2 ⊕ Fin (rW u β t)) ⊕ Sw u β t

/-- The wires of the per-seed circuit. -/
abbrev Vw : Type := Dw u β ⊕ Tw u β t

instance : DecidableEq (Tw u β t) := inferInstanceAs (DecidableEq ((Fin 2 ⊕ Fin _) ⊕ Sw u β t))
instance : DecidableEq (Vw u β t) := inferInstanceAs (DecidableEq (Dw u β ⊕ Tw u β t))
instance : Fintype (Tw u β t) := inferInstanceAs (Fintype ((Fin 2 ⊕ Fin _) ⊕ Sw u β t))
instance : Fintype (Vw u β t) := inferInstanceAs (Fintype (Dw u β ⊕ Tw u β t))

/-- Moving the modes and the seed among the temporaries. -/
def eW : Ww u β t ≃ Vw u β t where
  toFun
    | Sum.inl (Sum.inl k) => Sum.inr (Sum.inl (Sum.inl k))
    | Sum.inl (Sum.inr (Sum.inl s)) => Sum.inr (Sum.inl (Sum.inr s))
    | Sum.inl (Sum.inr (Sum.inr d)) => Sum.inl d
    | Sum.inr w => Sum.inr (Sum.inr w)
  invFun
    | Sum.inl d => Sum.inl (Sum.inr (Sum.inr d))
    | Sum.inr (Sum.inl (Sum.inl k)) => Sum.inl (Sum.inl k)
    | Sum.inr (Sum.inl (Sum.inr s)) => Sum.inl (Sum.inr (Sum.inl s))
    | Sum.inr (Sum.inr w) => Sum.inr w
  left_inv := by rintro ((k | s | d) | w) <;> rfl
  right_inv := by rintro (d | (k | s) | w) <;> rfl

/-- The forward mode `(1, 0)`. -/
def fwdμ : Bits (Fin 2) := fun k => decide (k = 0)

/-- The temporaries set by the preparation of the forward mode and the seed `ω`. -/
def prepWires (ω : Bits (Fin (rW u β t))) : List (Vw u β t) :=
  Sum.inr (Sum.inl (Sum.inl 0)) ::
    ((List.finRange (rW u β t)).filter fun s => ω s).map fun s => Sum.inr (Sum.inl (Sum.inr s))

/-- The preparation: `X` on the first mode wire and on the seed wires with `ω = 1`. -/
def prepL (ω : Bits (Fin (rW u β t))) : List (Gate (Vw u β t)) := (prepWires u β t ω).map Gate.x

/-- **The circuit of one seed**: prepare, run the coherent circuit, unprepare. -/
noncomputable def seedGates (ω : Bits (Fin (rW u β t))) : List (Gate (Vw u β t)) :=
  prepL u β t ω ++ (fullW u β t hq).map (Gate.map (eW u β t)) ++ (prepL u β t ω).reverse

lemma listFn_xs {ι : Type*} [Fintype ι] [DecidableEq ι] : ∀ (L : List ι), L.Nodup → ∀ (z : Bits ι) (v : ι),
    Circ.listFn (L.map Gate.x) z v = (z v ^^ decide (v ∈ L))
  | [], _, z, v => by simp
  | a :: L, hL, z, v => by
    rw [List.nodup_cons] at hL
    rw [List.map_cons, Circ.listFn_cons, Function.comp_apply, listFn_xs L hL.2]
    simp only [Gate.fn, xFun]
    by_cases hv : v = a
    · subst hv
      simp [hL.1]
    · rw [Function.update_of_ne hv]
      simp [hv]

lemma prepWires_nodup (ω : Bits (Fin (rW u β t))) : (prepWires u β t ω).Nodup := by
  rw [prepWires, List.nodup_cons]
  constructor
  · simp
  · refine List.Nodup.map (fun s s' h => by simpa using h) ?_
    exact (List.nodup_finRange _).filter _

lemma prepL_classical (ω : Bits (Fin (rW u β t))) : ∀ g ∈ prepL u β t ω, Circ.Classical g := by
  intro g hg
  simp only [prepL, List.mem_map] at hg
  obtain ⟨w, _, rfl⟩ := hg
  trivial

lemma length_prepL (ω : Bits (Fin (rW u β t))) : (prepL u β t ω).length ≤ rW u β t + 1 := by
  simp only [prepL, prepWires, List.length_map, List.length_cons]
  have := List.length_filter_le (fun s => ω s) (List.finRange (rW u β t))
  simp only [List.length_finRange] at this
  omega

/-- The state prepared on clean temporaries. -/
def prepState (ω : Bits (Fin (rW u β t))) (y : Bits (Dw u β)) : Bits (Vw u β t) :=
  (Sum.elim (Sum.elim (fwdμ) (Sum.elim ω y)) fun _ => false : Bits (Ww u β t)) ∘ (eW u β t).symm

lemma listFn_prepL (ω : Bits (Fin (rW u β t))) (y : Bits (Dw u β)) :
    Circ.listFn (prepL u β t ω) (Sum.elim y fun _ => false) = prepState u β t ω y := by
  funext v
  rw [prepL, listFn_xs _ (prepWires_nodup u β t ω)]
  rcases v with d | (k | s) | w
  · simp [prepWires, prepState, eW]
  · simp only [prepWires, prepState, eW, List.mem_cons, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and]
    simp [fwdμ]
  · simp only [prepWires, prepState, eW, List.mem_cons, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and]
    simp
  · simp [prepWires, prepState, eW]

lemma msBlk_mul_bemb_fix {r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (F : Bits (Fin 2) → Bits (Fin r) → Op D) (μ : Bits (Fin 2)) (ω : Bits (Fin r)) :
    msBlk F * bemb (fun y : Bits D => (Sum.elim μ (Sum.elim ω y) : Bits (Fin 2 ⊕ (Fin r ⊕ D)))) =
      bemb (fun y : Bits D => (Sum.elim μ (Sum.elim ω y) : Bits (Fin 2 ⊕ (Fin r ⊕ D)))) *
        F μ ω := by
  ext x y
  rw [mul_bemb_apply, msBlk_apply, bemb_mul_apply, Finset.sum_eq_single ((x ∘ Sum.inr) ∘ Sum.inr)]
  · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hiff : (x ∘ Sum.inl = μ ∧ (x ∘ Sum.inr) ∘ Sum.inl = ω) ↔
        x = Sum.elim μ (Sum.elim ω ((x ∘ Sum.inr) ∘ Sum.inr)) := by
      constructor
      · rintro ⟨h1, h2⟩
        funext v
        rcases v with k | s | d
        · exact congrFun h1 k
        · exact congrFun h2 s
        · rfl
      · intro h
        rw [h]
        exact ⟨rfl, rfl⟩
    by_cases h : x ∘ Sum.inl = μ ∧ (x ∘ Sum.inr) ∘ Sum.inl = ω
    · rw [if_pos h, if_pos (hiff.1 h), h.1, h.2]
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
  · intro b _ hb
    rw [if_neg]
    intro h
    apply hb
    rw [h]
    rfl
  · simp

lemma modeOp_fwd {R : Type*} [Fintype R] [DecidableEq R] (W : Op R) : modeOp W fwdμ = W := by
  simp [modeOp, fwdμ]

/-- **The circuit of one seed acts as the word of that seed.** -/
theorem listOp_seedGates_mul (ω : Bits (Fin (rW u β t))) :
    Circ.listOp (seedGates u β t hq ω) * cleanEmb (Dw u β) (Tw u β t) =
      cleanEmb (Dw u β) (Tw u β t) * walshUB u β hq t ω := by
  set G : Bits (Dw u β) → Bits (Ww u β t) :=
    fun y => Sum.elim (Sum.elim fwdμ (Sum.elim ω y)) fun _ => false with hG
  have hJ : Circ.listOp (fullW u β t hq) * bemb G = bemb G * walshUB u β hq t ω := by
    have e1 : bemb G = cleanEmb (Pw u β t) (Sw u β t) *
        bemb (fun y : Bits (Dw u β) => (Sum.elim fwdμ (Sum.elim ω y) : Bits (Pw u β t))) := by
      rw [cleanEmb, bemb_mul_bemb]
      rfl
    rw [e1, ← Matrix.mul_assoc, listOp_fullW_mul, Matrix.mul_assoc, modeSelect_eq_msBlk,
      msBlk_mul_bemb_fix, modeOp_fwd, ← Matrix.mul_assoc]
  have hR := listOp_map_equiv_mul_bemb (eW u β t) (fullW u β t hq) G _ hJ
  have hP : Circ.listOp (prepL u β t ω) * cleanEmb (Dw u β) (Tw u β t) =
      bemb fun y => G y ∘ (eW u β t).symm := by
    rw [Circ.listOp_classical _ (prepL_classical u β t ω), cleanEmb, mono_one_mul_bemb']
    congr 1
    funext y
    exact listFn_prepL u β t ω y
  rw [seedGates, Circ.listOp_append, Circ.listOp_append, Matrix.mul_assoc, Matrix.mul_assoc, hP,
    hR, ← Matrix.mul_assoc, ← hP, ← Matrix.mul_assoc,
    listOp_reverse_mul_self (prepL_classical u β t ω), Matrix.one_mul]

lemma seedGates_noT (ω : Bits (Fin (rW u β t))) : ∀ g ∈ seedGates u β t hq ω, g.NoT := by
  intro g hg
  simp only [seedGates, List.mem_append, List.mem_reverse, List.mem_map] at hg
  rcases hg with (hg | ⟨g', hg', rfl⟩) | hg
  · exact (prepL_classical u β t ω g hg).noT
  · exact (fullW_noT u β t hq g' hg').map _
  · exact (prepL_classical u β t ω g hg).noT

lemma card_Tw : Fintype.card (Tw u β t) = 2 + rW u β t + ((6 * t + 1) * (u + β) + 2) := by
  simp only [Tw, Sw, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Lemma 5.2, the circuit of one seed.** -/
theorem seed_circuit (ω : Bits (Fin (seedLen (8 * t) (2 * t) (u + β)))) :
    ∃ c : Circ ((Fin u ⊕ Fin β) ⊕
        Fin (2 + seedLen (8 * t) (2 * t) (u + β) + ((6 * t + 1) * (u + β) + 2))),
      c.Elem ∧
      Implements c (cleanEmb (Fin u ⊕ Fin β)
        (Fin (2 + seedLen (8 * t) (2 * t) (u + β) + ((6 * t + 1) * (u + β) + 2))))
        (walshUB u β hq t ω) ∧
      c.opCount ≤ 3 * (opW t (u + β) + 2 * (seedLen (8 * t) (2 * t) (u + β) + 1)) := by
  let e : Tw u β t ≃ Fin (2 + rW u β t + ((6 * t + 1) * (u + β) + 2)) :=
    Fintype.equivFinOfCardEq (card_Tw u β t)
  refine ⟨(Circ.legal (Circ.ofList (seedGates u β t hq ω))).map (Sum.map id e), ?_, ?_, ?_⟩
  · exact (Circ.elem_legal (Circ.noT_ofList (seedGates_noT u β t hq ω))).map
      (Sum.map_injective.2 ⟨Function.injective_id, e.injective⟩)
  · exact Batch.implements_mapT (Circ.implements_legal
      (implements_of_recs (Circ.recs_ofList _) (listOp_seedGates_mul u β t hq ω))) e.injective
  · rw [Circ.opCount_map]
    refine (Circ.opCount_legal_le _).trans ?_
    rw [Circ.opCount_ofList]
    apply Nat.mul_le_mul_left 3
    have h1 : (prepL u β t ω).length ≤ seedLen (8 * t) (2 * t) (u + β) + 1 := length_prepL u β t ω
    have h2 := length_fullW u β t hq
    simp only [seedGates, List.length_append, List.length_map, List.length_reverse]
    omega

end WG

end Walsh

/-! ### The balancing statement -/

namespace Round

open Prog Logical Sec5 Depth Precision Walsh

/-- The dimension condition of `Walsh.walshUB_cells_prob` at `t = tW l`. -/
lemma walsh_numeric_dim {l q : ℕ} (hl : 4095 ≤ l) (hq : l ≤ 2 * q) :
    (4 * ((tW l : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q := by
  set L := Nat.log 2 (l + 1) with hLdef
  have hL1 : 2 ^ L ≤ l + 1 := Nat.pow_log_le_self 2 (by omega)
  have hL2 : l + 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hL9 : 9 ≤ L := by
    by_contra hc
    push Not at hc
    have : 2 ^ (L + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have haux := two_pow_ge_aux L hL9
  have hnat : 2 ^ 32 * (l + 1) ^ 16 ≤ 2 ^ q := by
    have h1 : (l + 1) ^ 16 ≤ (2 ^ (L + 1)) ^ 16 := Nat.pow_le_pow_left hL2.le 16
    have h2 : 2 ^ 32 * (2 ^ (L + 1)) ^ 16 = 2 ^ (16 * L + 48) := by
      rw [← pow_mul, ← pow_add]
      ring_nf
    have h3 : 16 * L + 48 ≤ q := by omega
    calc 2 ^ 32 * (l + 1) ^ 16 ≤ 2 ^ 32 * (2 ^ (L + 1)) ^ 16 := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (16 * L + 48) := h2
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) h3
  have hreal : (4 * ((tW l : ℕ) : ℝ) ^ 2) ^ 8 = ((2 ^ 32 * (l + 1) ^ 16 : ℕ) : ℝ) := by
    simp only [tW]
    push_cast
    ring
  rw [hreal]
  exact_mod_cast hnat

/-- **`BalancingStatement` from per-seed circuits** for the words (A4) at `t = tW l`. -/
theorem balancing_of_walsh_circuits (C : ℝ) (K : ℕ) (hC : 68 ≤ C)
    (hcost : ∀ l u β : ℕ, 4095 ≤ l → (l + 1) ^ 5 ≤ 2 ^ β →
      l ≤ 2 * (u + β) → u + β ≤ l → ∀ hq : u + β ≠ 0,
      ∃ t : ℕ, t ≤ (l + 1) ^ K ∧
        ∀ ω, ∃ c : Circ ((Fin u ⊕ Fin β) ⊕ Fin t), c.Elem ∧
          Implements c (cleanEmb (Fin u ⊕ Fin β) (Fin t)) (walshUB u β hq (tW l) ω) ∧
          (c.opCount : ℝ) ≤ C * (l + 1) ^ 4) :
    BalancingStatement := by
  refine ⟨C, K, by linarith, ?_⟩
  intro l u β hl hb hlo hhi
  have hq : u + β ≠ 0 := by omega
  obtain ⟨t, ht, hc⟩ := hcost l u β hl hb hlo hhi hq
  refine ⟨_, t, walshUB u β hq (tW l), ?_, ht, ?_, hc, ?_⟩
  · have hr := seedLen_le (n := l + 1) (q := u + β) (by omega)
    have hc' : ((seedLen (8 * tW l) (2 * tW l) (u + β) : ℕ) : ℝ) ≤
        68 * ((l : ℝ) + 1) ^ 3 := by
      unfold tW
      exact_mod_cast hr
    exact hc'.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  · exact fun ω => ⟨walshUB_mem_unitary hq _ ω, walshUB_real hq _ ω, walshUB_isDyadic hq _ ω⟩
  · intro A
    have hb' : ((l + 1 : ℕ) : ℝ) ^ 5 ≤ (2 : ℝ) ^ β := by exact_mod_cast hb
    have hp := walshUB_cells_prob (u := u) (β := β) hq (n := l + 1)
      (by omega) (walsh_numeric_dim hl hlo) hb' (by omega) A
    have e : (1 + 1 / ((l : ℝ) + 1)) = 1 + 1 / ((l + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e]
    exact hp

/-- The operation bound of the circuit of one seed at `t = tW l`. -/
lemma seed_ops_le {n q : ℕ} (hn : 1 ≤ n) (hq : q ≤ n) :
    3 * (WG.opW (2 * n) q + 2 * (seedLen (8 * (2 * n)) (2 * (2 * n)) q + 1)) ≤ 4096 * n ^ 4 := by
  have hr := seedLen_le (n := n) hq
  have hq2 : q * q ≤ n * n := Nat.mul_le_mul hq hq
  have hn2 : n ≤ n * n := Nat.le_mul_of_pos_left n hn
  have hn3 : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ hn
  have hn4 : n * n * n ≤ n * n * n * n := Nat.le_mul_of_pos_right _ hn
  have h3 : 3 * q * q + q ≤ 4 * (n * n) := by nlinarith
  have h4 : 8 * (2 * n) * (3 * q * q + q) + 2 ≤ 66 * (n * n * n) := by nlinarith
  have h5 : 8 * (2 * n) + 1 ≤ 17 * n := by omega
  have h6 : (8 * (2 * n) + 1) * (8 * (2 * n) * (3 * q * q + q) + 2) ≤ 1122 * (n * n * n * n) := by
    calc (8 * (2 * n) + 1) * (8 * (2 * n) * (3 * q * q + q) + 2)
        ≤ (17 * n) * (66 * (n * n * n)) := Nat.mul_le_mul h5 h4
      _ = 1122 * (n * n * n * n) := by ring
  have h7 : 8 * (2 * n) * q ≤ 16 * (n * n * n * n) := by nlinarith
  have hr' : seedLen (8 * (2 * n)) (2 * (2 * n)) q ≤ 68 * (n * n * n) := by
    simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hr
  have e4 : n ^ 4 = n * n * n * n := by ring
  rw [e4]
  unfold WG.opW
  nlinarith

/-- **Lemma 5.2** (`BalancingStatement`), with `C = 4096` and `K = 4`. -/
theorem balancingStatement : BalancingStatement := by
  apply balancing_of_walsh_circuits 4096 4 (by norm_num)
  intro l u β hl hb hlo hhi hq
  refine ⟨2 + seedLen (8 * tW l) (2 * tW l) (u + β) + ((6 * tW l + 1) * (u + β) + 2), ?_, ?_⟩
  · have hr := seedLen_le (n := l + 1) (q := u + β) (by omega)
    unfold tW
    have hn : 4096 ≤ l + 1 := by omega
    have hq' : u + β ≤ l + 1 := by omega
    set n := l + 1
    have h1 : (6 * (2 * n) + 1) * (u + β) + 2 ≤ 13 * (n * n) := by nlinarith
    have hr' : seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β) ≤ 68 * (n * n * n) := by
      simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hr
    have e4 : n ^ 4 = n * n * n * n := by ring
    rw [e4]
    nlinarith
  · intro ω
    obtain ⟨c, hcE, hcI, hcO⟩ := WG.seed_circuit u β (tW l) hq ω
    refine ⟨c, hcE, hcI, ?_⟩
    have h := seed_ops_le (n := l + 1) (q := u + β) (by omega) (by omega)
    have h' : c.opCount ≤ 4096 * (l + 1) ^ 4 := by
      refine hcO.trans ?_
      unfold tW
      exact h
    exact_mod_cast h'

/-- The operation bound of the coherent circuit at `t = tW l`. -/
lemma coherent_ops_le {n q : ℕ} (hn : 1 ≤ n) (hq : q ≤ n) :
    3 * WG.opW (2 * n) q ≤ 4096 * n ^ 4 := by
  have h := seed_ops_le hn hq
  omega

/-- **The coherent circuit of Lemma 5.2 at `t = tW l`**, with bounds common to all eligible
`u, β`: at most `(l + 1)⁴` temporaries and `4096 (l + 1)⁴` operations. -/
theorem walsh_coherent_circuit {l u β : ℕ} (hl : 4095 ≤ l) (hzl : u + β ≤ l) (hq : u + β ≠ 0) :
    ∃ T : ℕ, T ≤ (l + 1) ^ 4 ∧
      ∃ c : Circ ((Fin 2 ⊕ (Fin (seedLen (8 * tW l) (2 * tW l) (u + β)) ⊕ (Fin u ⊕ Fin β))) ⊕
          Fin T),
        c.Elem ∧
        Implements c (cleanEmb (Fin 2 ⊕ (Fin (seedLen (8 * tW l) (2 * tW l) (u + β)) ⊕
          (Fin u ⊕ Fin β))) (Fin T)) (modeSelect (walshUB u β hq (tW l))) ∧
        c.opCount ≤ 4096 * (l + 1) ^ 4 := by
  obtain ⟨c, hcE, hcI, hcO⟩ := WG.coherent_circuit u β (tW l) hq
  refine ⟨_, ?_, c, hcE, hcI, hcO.trans ?_⟩
  · unfold tW
    set n := l + 1
    have hq' : u + β ≤ n := by omega
    have hn : 4096 ≤ n := by omega
    have h1 : (6 * (2 * n) + 1) * (u + β) + 2 ≤ 13 * (n * n) := by nlinarith
    have hnn : 13 ≤ n * n := by nlinarith
    have h2 : 13 * (n * n) ≤ n * n * (n * n) := Nat.mul_le_mul_right _ hnn
    have e4 : n ^ 4 = n * n * (n * n) := by ring
    rw [e4]
    omega
  · unfold tW
    exact coherent_ops_le (by omega) (by omega)

/-! ### Consequences of Lemma 5.2 -/

/-- **A supply of passing bases** at every layout `l ≥ 4095`. -/
theorem basesSupply {l : ℕ} (hl : 4095 ≤ l) : BasesSupply l :=
  supply_of_balancing balancingStatement hl

/-- **Every target with `‖A‖ ≤ c` has an accepted program**: some tree of passing bases and some
leaf draw give an actual program whose clean block is within `c/4` of `A`. -/
theorem exists_accepted_prog {l : ℕ} (hl : 4095 ≤ l)
    (A : Mat (shp l) (kk l + 1)) (hA : ‖A‖ ≤ 2⁻¹ ^ 10) :
    ∃ (B : Bases (shp l) (cbS l) (kk l + 1)) (ω : Om (shp l) (kk l + 1)),
      Uni (kk l + 1) B ∧
      ‖progBlock hl (gridExp l) ((1 / 2 : ℝ) ^ gridExp l) B A ω - A‖ ≤ 2⁻¹ ^ 10 / 4 :=
  exists_accepted_of_balancing balancingStatement hl A hA

/-- **`exists_desc` for the auxiliary denotation** `ConcDesc`, without hypotheses. -/
theorem conc_exists_desc' (D : Type) [Fintype D] [DecidableEq D]
    (hl : 4095 ≤ Fintype.card D) (A : Op D) (hA : ‖A‖ ≤ cRad) :
    ∃ x : ConcDesc D, ‖Precision.progBlock (concUnit x) - A‖ ≤ cRad / 4 :=
  conc_exists_desc balancingStatement D hl A hA

/-! ### The finite descriptors of the Walsh family -/

/-- **The finite descriptor endpoint at the Walsh family**: every target of norm at most `cRad`
has a finite descriptor of the Walsh seed family within `cRad / 4`. -/
theorem walsh_desc (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)
    (A : Op D) (hA : ‖A‖ ≤ cRad) :
    ∃ x : FDesc (walshFam (Fintype.card D)) (kk (Fintype.card D) + 1),
      ‖Precision.progBlock (finUnit walshFam x) - A‖ ≤ cRad / 4 :=
  fin_exists_desc walshFam D hl (absSupply_walshFam _ hl) A hA

/-- **Generated descriptors of the Walsh family** at the layout `l`. -/
theorem walsh_generated {l : ℕ} (hl : 4095 ≤ l)
    (A : Mat (shp l) (kk l + 1)) (hA : ‖A‖ ≤ 2⁻¹ ^ 10) :
    ∃ x : FDesc (walshFamily hl) (kk l + 1),
      Gen hl A x ∧ ‖decBlock hl x - A‖ ≤ 2⁻¹ ^ 10 / 4 :=
  exists_gen hl (absSupply_walsh hl) A hA

end Round

end Graded
