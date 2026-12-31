import GradedSynthesis.Semantics.Elementary
import GradedSynthesis.Semantics.PhaseFeed
import GradedSynthesis.Parity.Frame
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# DFS subset linear maps and bilinear phases (Section 7.6, Lemma 7.5)

For `M ∈ 𝔽₂^{b × a}` and clean ancilla `acc`:
* `dfsLinMap x y acc M` computes `y ← y ⊕ M x` on arbitrary input bit vectors `z` with
  `z acc = false`, using depth-first subset traversal on blocks of size `s = max 1 (⌊log₂ b⌋)`.
  When `a = 0 ∨ b = 0`, it returns `[]` (no stray gates).
  Every gate is a `Gate.cnot` on distinct wires, hence directly `Gate.Elem` with `0` Toffoli gates
  and total length at most `24 * (a * b / log₂(2 + b) + b)`.
* `dfsPhase u v acc F` sandwiches `dfsLinMap u v acc Fᵀ` between Hadamard layers on `v`,
  implementing the bilinear phase `(-1)^{uᵀ F v}` directly in `Gate.Elem` with `0` Toffoli gates
  for arbitrary inputs supported on `z acc = false`.
-/

open Matrix

namespace Graded.Prop21

section Helpers

lemma tof_sum_eq_zero {ι : Type*} {gs : List (Gate ι)} (h : ∀ g ∈ gs, g.tof = 0) :
    (gs.map Gate.tof).sum = 0 := by
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
  exact h g hg

lemma length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter fun x => !p x).length + (l.filter p).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

lemma frame_append {ι : Type*} {gs hs : List (Gate ι)} {U : ι → Prop}
    (h₁ : Circ.Frame gs U) (h₂ : Circ.Frame hs U) : Circ.Frame (gs ++ hs) U := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact h₁ g hg
  · exact h₂ g hg

lemma frame_reverse {ι : Type*} {gs : List (Gate ι)} {U : ι → Prop}
    (h : Circ.Frame gs U) : Circ.Frame gs.reverse U :=
  fun g hg => h g (List.mem_reverse.1 hg)

lemma frame_mono {ι : Type*} {gs : List (Gate ι)} {U U' : ι → Prop}
    (h : Circ.Frame gs U) (hU : ∀ w, U w → U' w) : Circ.Frame gs U' :=
  fun g hg w hw => hU w (h g hg w hw)

lemma listFn_cnot_single {ι : Type*} [Fintype ι] [DecidableEq ι] (c t : ι) (hct : c ≠ t)
    (z : Bits ι) :
    Circ.listFn [Gate.cnot c t] z = Function.update z t (xor (z t) (z c)) := by
  simp [Circ.listFn_cons, Circ.listFn_nil, Gate.fn, cnotFun, hct]

lemma listFn_cnot_fanout {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℕ} (acc : ι) (y : Fin b → ι)
    (hy : Function.Injective y) (hya : ∀ r, y r ≠ acc) (rows : List (Fin b)) (hnd : rows.Nodup)
    (z : Bits ι) :
    (∀ r ∈ rows, Circ.listFn (rows.map fun r => Gate.cnot acc (y r)) z (y r) =
      xor (z (y r)) (z acc)) ∧
    (∀ v, (∀ r ∈ rows, y r ≠ v) →
      Circ.listFn (rows.map fun r => Gate.cnot acc (y r)) z v = z v) := by
  induction rows generalizing z with
  | nil => simp
  | cons r₀ rs ih =>
    have hr₀ : r₀ ∉ rs := (List.nodup_cons.1 hnd).1
    have hrs : rs.Nodup := (List.nodup_cons.1 hnd).2
    have hacc : acc ≠ y r₀ := (hya r₀).symm
    have hstep : (Gate.cnot acc (y r₀)).fn z = Function.update z (y r₀) (xor (z (y r₀)) (z acc)) := by
      simp [Gate.fn, cnotFun, hacc]
    obtain ⟨ih1, ih2⟩ := ih hrs (Function.update z (y r₀) (xor (z (y r₀)) (z acc)))
    refine ⟨fun r hr => ?_, fun v hv => ?_⟩
    · simp only [List.map_cons, Circ.listFn_cons, Function.comp_apply, hstep]
      rcases List.mem_cons.1 hr with rfl | hr'
      · rw [ih2 (y r) (fun r' hr' h => hr₀ (hy h ▸ hr')), Function.update_self]
      · have hne : y r ≠ y r₀ := fun h => hr₀ (hy h ▸ hr')
        rw [ih1 r hr', Function.update_of_ne hne, Function.update_of_ne hacc]
    · simp only [List.map_cons, Circ.listFn_cons, Function.comp_apply, hstep]
      rw [ih2 v (fun r' hr' => hv r' (List.mem_cons_of_mem _ hr')),
        Function.update_of_ne (Ne.symm (hv r₀ List.mem_cons_self))]

end Helpers

/-! ### Depth-first subset traversal for a single input block -/

section Block

variable {ι : Type*}

/-- Depth-first subset traversal on `k` input wires `u` and active rows `rows`.
Toggles `acc` along the `2^k` subsets of `u`, copying `acc` into `y r` at the leaf matching
row `r` of `B`, and restores `acc` to its entry value. -/
def dfsBlock : (k : ℕ) → {b : ℕ} → (Fin k → ι) → (Fin b → ι) → ι →
    Matrix (Fin b) (Fin k) (ZMod 2) → List (Fin b) → List (Gate ι)
  | 0, _, _, y, acc, _, rows => rows.map fun r => Gate.cnot acc (y r)
  | k + 1, _, u, y, acc, B, rows =>
    let rows0 := rows.filter fun r => !decide (B r 0 = 1)
    let rows1 := rows.filter fun r => decide (B r 0 = 1)
    let u' : Fin k → ι := fun j => u j.succ
    let B' : Matrix (Fin _) (Fin k) (ZMod 2) := Matrix.of fun r j => B r j.succ
    dfsBlock k u' y acc B' rows0 ++
      [Gate.cnot (u 0) acc] ++
      dfsBlock k u' y acc B' rows1 ++
      [Gate.cnot (u 0) acc]

lemma dfsBlock_classical : ∀ (k : ℕ) {b : ℕ} (u : Fin k → ι) (y : Fin b → ι) (acc : ι)
    (B : Matrix (Fin b) (Fin k) (ZMod 2)) (rows : List (Fin b)),
    ∀ g ∈ dfsBlock k u y acc B rows, Circ.Classical g
  | 0, _, _, _, _, _, rows => by
    intro g hg
    simp only [dfsBlock, List.mem_map] at hg
    obtain ⟨_, _, rfl⟩ := hg
    trivial
  | k + 1, _, u, y, acc, B, rows => by
    intro g hg
    simp only [dfsBlock, List.mem_append, List.mem_singleton] at hg
    rcases hg with ((hg | rfl) | hg) | rfl
    · exact dfsBlock_classical k _ _ _ _ _ g hg
    · trivial
    · exact dfsBlock_classical k _ _ _ _ _ g hg
    · trivial

lemma dfsBlock_elem : ∀ (k : ℕ) {b : ℕ} (u : Fin k → ι) (y : Fin b → ι) (acc : ι)
    (B : Matrix (Fin b) (Fin k) (ZMod 2)) (rows : List (Fin b)),
    (∀ j, u j ≠ acc) → (∀ r, y r ≠ acc) →
    ∀ g ∈ dfsBlock k u y acc B rows, g.Elem
  | 0, _, _, y, acc, _, rows, _, hya => by
    intro g hg
    simp only [dfsBlock, List.mem_map] at hg
    obtain ⟨r, _, rfl⟩ := hg
    exact (hya r).symm
  | k + 1, _, u, y, acc, B, rows, hua, hya => by
    intro g hg
    simp only [dfsBlock, List.mem_append, List.mem_singleton] at hg
    rcases hg with ((hg | rfl) | hg) | rfl
    · exact dfsBlock_elem k _ _ _ _ _ (fun j => hua j.succ) hya g hg
    · exact hua 0
    · exact dfsBlock_elem k _ _ _ _ _ (fun j => hua j.succ) hya g hg
    · exact hua 0

lemma dfsBlock_tof_zero : ∀ (k : ℕ) {b : ℕ} (u : Fin k → ι) (y : Fin b → ι) (acc : ι)
    (B : Matrix (Fin b) (Fin k) (ZMod 2)) (rows : List (Fin b)),
    ∀ g ∈ dfsBlock k u y acc B rows, g.tof = 0
  | 0, _, _, _, _, _, rows => by
    intro g hg
    simp only [dfsBlock, List.mem_map] at hg
    obtain ⟨_, _, rfl⟩ := hg
    rfl
  | k + 1, _, u, y, acc, B, rows => by
    intro g hg
    simp only [dfsBlock, List.mem_append, List.mem_singleton] at hg
    rcases hg with ((hg | rfl) | hg) | rfl
    · exact dfsBlock_tof_zero k _ _ _ _ _ g hg
    · rfl
    · exact dfsBlock_tof_zero k _ _ _ _ _ g hg
    · rfl

lemma dfsBlock_frame : ∀ (k : ℕ) {b : ℕ} (u : Fin k → ι) (y : Fin b → ι) (acc : ι)
    (B : Matrix (Fin b) (Fin k) (ZMod 2)) (rows : List (Fin b)),
    Circ.Frame (dfsBlock k u y acc B rows)
      (fun w => (∃ j, u j = w) ∨ (∃ r, y r = w) ∨ w = acc)
  | 0, _, u, y, acc, _, rows => by
    intro g hg w hw
    simp only [dfsBlock, List.mem_map] at hg
    obtain ⟨r, _, rfl⟩ := hg
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl ⟨r, rfl⟩)
  | k + 1, _, u, y, acc, B, rows => by
    have h1 : Circ.Frame (dfsBlock k (fun j => u j.succ) y acc
        (Matrix.of fun r j => B r j.succ) (rows.filter fun r => !decide (B r 0 = 1)))
        (fun w => (∃ j, u j = w) ∨ (∃ r, y r = w) ∨ w = acc) :=
      frame_mono (dfsBlock_frame k (fun j => u j.succ) y acc
        (Matrix.of fun r j => B r j.succ) (rows.filter fun r => !decide (B r 0 = 1)))
        (by rintro w (⟨j, rfl⟩ | h); exact Or.inl ⟨j.succ, rfl⟩; exact Or.inr h)
    have h2 : Circ.Frame (dfsBlock k (fun j => u j.succ) y acc
        (Matrix.of fun r j => B r j.succ) (rows.filter fun r => decide (B r 0 = 1)))
        (fun w => (∃ j, u j = w) ∨ (∃ r, y r = w) ∨ w = acc) :=
      frame_mono (dfsBlock_frame k (fun j => u j.succ) y acc
        (Matrix.of fun r j => B r j.succ) (rows.filter fun r => decide (B r 0 = 1)))
        (by rintro w (⟨j, rfl⟩ | h); exact Or.inl ⟨j.succ, rfl⟩; exact Or.inr h)
    have h3 : Circ.Frame [Gate.cnot (u 0) acc]
        (fun w => (∃ j, u j = w) ∨ (∃ r, y r = w) ∨ w = acc) := by
      intro g hg w hw
      simp only [List.mem_singleton] at hg; subst hg
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr (Or.inr rfl)
    exact frame_append (frame_append (frame_append h1 h3) h2) h3

lemma length_dfsBlock : ∀ (k : ℕ) {b : ℕ} (u : Fin k → ι) (y : Fin b → ι) (acc : ι)
    (B : Matrix (Fin b) (Fin k) (ZMod 2)) (rows : List (Fin b)),
    (dfsBlock k u y acc B rows).length = 2 * (2 ^ k - 1) + rows.length
  | 0, _, _, _, _, _, rows => by simp [dfsBlock]
  | k + 1, _, u, y, acc, B, rows => by
    simp only [dfsBlock, List.length_append, List.length_singleton, length_dfsBlock k]
    have hpart := length_filter_add_not rows (fun r => decide (B r 0 = 1))
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

/-- Semantics of `dfsBlock` for an arbitrary initial state `z` (even when `z acc` is arbitrary). -/
lemma listFn_dfsBlock [Fintype ι] [DecidableEq ι] :
    ∀ (k : ℕ) {b : ℕ} (u : Fin k → ι) (y : Fin b → ι) (acc : ι)
      (B : Matrix (Fin b) (Fin k) (ZMod 2)) (rows : List (Fin b)),
      Function.Injective y → (∀ j r, u j ≠ y r) → (∀ j, u j ≠ acc) → (∀ r, y r ≠ acc) →
      rows.Nodup → ∀ z : Bits ι,
      (∀ r ∈ rows, Circ.listFn (dfsBlock k u y acc B rows) z (y r) =
        xor (z (y r)) (xor (z acc) (decide ((∑ j, B r j * bv (z (u j))) = 1)))) ∧
      (∀ v, (∀ r ∈ rows, y r ≠ v) → Circ.listFn (dfsBlock k u y acc B rows) z v = z v)
  | 0, _, u, y, acc, B, rows, hy, _, _, hya, hnd, z => by
    obtain ⟨h1, h2⟩ := listFn_cnot_fanout acc y hy hya rows hnd z
    refine ⟨fun r hr => ?_, h2⟩
    simpa [dfsBlock] using h1 r hr
  | k + 1, _, u, y, acc, B, rows, hy, huy, hua, hya, hnd, z => by
    set rows0 := rows.filter fun r => !decide (B r 0 = 1) with hrows0
    set rows1 := rows.filter fun r => decide (B r 0 = 1) with hrows1
    set u' : Fin k → ι := fun j => u j.succ with hu'
    set B' : Matrix (Fin _) (Fin k) (ZMod 2) := Matrix.of fun r j => B r j.succ with hB'
    have hnd0 : rows0.Nodup := hnd.filter _
    have hnd1 : rows1.Nodup := hnd.filter _
    have hdisj : ∀ r0 ∈ rows0, ∀ r1 ∈ rows1, r0 ≠ r1 := by
      intro r0 hr0 r1 hr1 heq
      subst heq
      simp only [hrows0, hrows1, List.mem_filter, Bool.not_eq_true'] at hr0 hr1
      rw [hr1.2] at hr0
      cases hr0.2
    -- Stage 1: dfsBlock on rows0
    set z1 := Circ.listFn (dfsBlock k u' y acc B' rows0) z with hz1
    obtain ⟨s1_in, s1_out⟩ := listFn_dfsBlock k u' y acc B' rows0 hy
      (fun j r => huy j.succ r) (fun j => hua j.succ) hya hnd0 z
    have hz1_acc : z1 acc = z acc := by rw [hz1]; exact s1_out acc (fun r _ => hya r)
    have hz1_u : ∀ j, z1 (u j) = z (u j) := fun j => by
      rw [hz1]; exact s1_out (u j) (fun r _ => (huy j r).symm)
    -- Stage 2: CNOT (u 0) acc
    set z2 := Circ.listFn [Gate.cnot (u 0) acc] z1 with hz2
    have hz2_eq : z2 = Function.update z1 acc (xor (z1 acc) (z1 (u 0))) :=
      listFn_cnot_single (u 0) acc (hua 0) z1
    have hz2_acc : z2 acc = xor (z acc) (z (u 0)) := by
      rw [hz2_eq, Function.update_self, hz1_acc, hz1_u 0]
    have hz2_ne : ∀ v, v ≠ acc → z2 v = z1 v := fun v hv => by
      rw [hz2_eq, Function.update_of_ne hv]
    -- Stage 3: dfsBlock on rows1
    set z3 := Circ.listFn (dfsBlock k u' y acc B' rows1) z2 with hz3
    obtain ⟨s3_in, s3_out⟩ := listFn_dfsBlock k u' y acc B' rows1 hy
      (fun j r => huy j.succ r) (fun j => hua j.succ) hya hnd1 z2
    have hz3_acc : z3 acc = xor (z acc) (z (u 0)) := by
      rw [hz3, s3_out acc (fun r _ => hya r), hz2_acc]
    have hz3_u0 : z3 (u 0) = z (u 0) := by
      rw [hz3, s3_out (u 0) (fun r _ => (huy 0 r).symm), hz2_ne (u 0) (hua 0), hz1_u 0]
    -- Stage 4: CNOT (u 0) acc
    set z4 := Circ.listFn [Gate.cnot (u 0) acc] z3 with hz4
    have hz4_eq : z4 = Function.update z3 acc (xor (z3 acc) (z3 (u 0))) :=
      listFn_cnot_single (u 0) acc (hua 0) z3
    have hfull : Circ.listFn (dfsBlock (k + 1) u y acc B rows) z = z4 := by
      simp only [dfsBlock, Circ.listFn_append, Function.comp_apply]
      rfl
    rw [hfull]
    refine ⟨fun r hr => ?_, fun v hv => ?_⟩
    · rw [hz4_eq, Function.update_of_ne (hya r)]
      by_cases hBr0 : B r 0 = 1
      · have hr1 : r ∈ rows1 := by simp [hrows1, hr, hBr0]
        rw [hz3, s3_in r hr1, hz2_ne (y r) (hya r), hz1,
          s1_out (y r) (fun r0 hr0 h => hdisj r0 hr0 r hr1 (hy h)), hz2_acc]
        have hz2u' : ∀ j : Fin k, z2 (u' j) = z (u j.succ) := fun j => by
          rw [hz2_ne _ (hua j.succ), hz1_u j.succ]
        simp only [hz2u', hB', Matrix.of_apply]
        congr 1
        apply bv_inj
        rw [bv_xor, bv_xor, bv_xor, bv_decide_eq_one, bv_decide_eq_one, Fin.sum_univ_succ, hBr0,
          one_mul]
        ring
      · have hBr0' : B r 0 = 0 := by
          rcases zmod2_cases (B r 0) with h | h
          · exact h
          · exact absurd h hBr0
        have hr0 : r ∈ rows0 := by simp [hrows0, hr, hBr0]
        rw [hz3, s3_out (y r) (fun r1 hr1 h => hdisj r hr0 r1 hr1 (hy h).symm),
          hz2_ne (y r) (hya r), hz1, s1_in r hr0]
        simp only [hu', hB', Matrix.of_apply]
        congr 2
        rw [Fin.sum_univ_succ, hBr0', zero_mul, zero_add]
    · by_cases hvac : v = acc
      · subst hvac
        rw [hz4_eq, Function.update_self, hz3_acc, hz3_u0]
        simp
      · rw [hz4_eq, Function.update_of_ne hvac, hz3,
          s3_out v (fun r hr => hv r (List.mem_filter.1 hr).1),
          hz2_ne v hvac, hz1,
          s1_out v (fun r hr => hv r (List.mem_filter.1 hr).1)]

end Block

/-! ### Partitioning `Fin a` into blocks of size `s` -/

section Blocks

variable {ι : Type*}

/-- Partition `Fin a` into blocks of size at most `s` (`1 ≤ s`) and run `dfsBlock` on each. -/
def dfsBlocks (s : ℕ) (hs : 1 ≤ s) {b : ℕ} (y : Fin b → ι) (acc : ι) :
    ∀ {a : ℕ}, (Fin a → ι) → Matrix (Fin b) (Fin a) (ZMod 2) → List (Gate ι)
  | 0, _, _ => []
  | a + 1, x, M =>
    if h : a + 1 ≤ s then
      dfsBlock (a + 1) x y acc M (List.finRange b)
    else
      let x1 : Fin s → ι := fun j => x ⟨j.1, by omega⟩
      let M1 : Matrix (Fin b) (Fin s) (ZMod 2) := Matrix.of fun r j => M r ⟨j.1, by omega⟩
      let x2 : Fin (a + 1 - s) → ι := fun j => x ⟨s + j.1, by omega⟩
      let M2 : Matrix (Fin b) (Fin (a + 1 - s)) (ZMod 2) :=
        Matrix.of fun r j => M r ⟨s + j.1, by omega⟩
      dfsBlock s x1 y acc M1 (List.finRange b) ++ dfsBlocks s hs y acc x2 M2
termination_by a => a
decreasing_by omega

lemma dfsBlocks_classical (s : ℕ) (hs : 1 ≤ s) {b : ℕ} (y : Fin b → ι) (acc : ι) :
    ∀ {a : ℕ} (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2)),
      ∀ g ∈ dfsBlocks s hs y acc x M, Circ.Classical g := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro x M g hg
    cases a with
    | zero => simp [dfsBlocks] at hg
    | succ a =>
      rw [dfsBlocks] at hg
      split_ifs at hg with hle
      · exact dfsBlock_classical _ _ _ _ _ _ g hg
      · rcases List.mem_append.1 hg with hg | hg
        · exact dfsBlock_classical _ _ _ _ _ _ g hg
        · exact ih (a + 1 - s) (by omega) _ _ g hg

lemma dfsBlocks_elem (s : ℕ) (hs : 1 ≤ s) {b : ℕ} (y : Fin b → ι) (acc : ι) :
    ∀ {a : ℕ} (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2)),
      (∀ j, x j ≠ acc) → (∀ r, y r ≠ acc) →
      ∀ g ∈ dfsBlocks s hs y acc x M, g.Elem := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro x M hxa hya g hg
    cases a with
    | zero => simp [dfsBlocks] at hg
    | succ a =>
      rw [dfsBlocks] at hg
      split_ifs at hg with hle
      · exact dfsBlock_elem _ _ _ _ _ _ hxa hya g hg
      · rcases List.mem_append.1 hg with hg | hg
        · exact dfsBlock_elem _ _ _ _ _ _ (fun j => hxa _) hya g hg
        · exact ih (a + 1 - s) (by omega) _ _ (fun j => hxa _) hya g hg

lemma dfsBlocks_tof_zero (s : ℕ) (hs : 1 ≤ s) {b : ℕ} (y : Fin b → ι) (acc : ι) :
    ∀ {a : ℕ} (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2)),
      ∀ g ∈ dfsBlocks s hs y acc x M, g.tof = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro x M g hg
    cases a with
    | zero => simp [dfsBlocks] at hg
    | succ a =>
      rw [dfsBlocks] at hg
      split_ifs at hg with hle
      · exact dfsBlock_tof_zero _ _ _ _ _ _ g hg
      · rcases List.mem_append.1 hg with hg | hg
        · exact dfsBlock_tof_zero _ _ _ _ _ _ g hg
        · exact ih (a + 1 - s) (by omega) _ _ g hg

lemma dfsBlocks_frame (s : ℕ) (hs : 1 ≤ s) {b : ℕ} (y : Fin b → ι) (acc : ι) :
    ∀ {a : ℕ} (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2)),
      Circ.Frame (dfsBlocks s hs y acc x M)
        (fun w => (∃ j, x j = w) ∨ (∃ r, y r = w) ∨ w = acc) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro x M
    cases a with
    | zero =>
      intro g hg
      simp [dfsBlocks] at hg
    | succ a =>
      rw [dfsBlocks]
      split_ifs with hle
      · exact dfsBlock_frame _ _ _ _ _ _
      · refine frame_append ?_ ?_
        · exact frame_mono (dfsBlock_frame _ _ _ _ _ _) (by
            rintro w (⟨j, rfl⟩ | h)
            · exact Or.inl ⟨⟨j.1, by omega⟩, rfl⟩
            · exact Or.inr h)
        · exact frame_mono (ih (a + 1 - s) (by omega) _ _) (by
            rintro w (⟨j, rfl⟩ | h)
            · exact Or.inl ⟨⟨s + j.1, by omega⟩, rfl⟩
            · exact Or.inr h)

lemma length_dfsBlocks_le (s : ℕ) (hs : 1 ≤ s) {b : ℕ} (y : Fin b → ι) (acc : ι) :
    ∀ {a : ℕ} (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2)),
      (dfsBlocks s hs y acc x M).length ≤ ((a + s - 1) / s) * (2 * (2 ^ s - 1) + b) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro x M
    cases a with
    | zero => simp [dfsBlocks]
    | succ a =>
      rw [dfsBlocks]
      split_ifs with hle
      · rw [length_dfsBlock, List.length_finRange]
        have h1 : 1 ≤ (a + 1 + s - 1) / s := by
          have : s ≤ a + 1 + s - 1 := by omega
          exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
        have h2 : 2 ^ (a + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hle
        have h3 : 2 * (2 ^ (a + 1) - 1) + b ≤ 2 * (2 ^ s - 1) + b := by omega
        calc 2 * (2 ^ (a + 1) - 1) + b
            ≤ 1 * (2 * (2 ^ s - 1) + b) := by omega
          _ ≤ ((a + 1 + s - 1) / s) * (2 * (2 ^ s - 1) + b) := Nat.mul_le_mul_right _ h1
      · rw [List.length_append, length_dfsBlock, List.length_finRange]
        have hrec := ih (a + 1 - s) (by omega)
          (fun j => x ⟨s + j.1, by omega⟩)
          (Matrix.of fun r j => M r ⟨s + j.1, by omega⟩)
        have hdiv : 1 + (a + 1 - s + s - 1) / s = (a + 1 + s - 1) / s := by
          have h1 : a + 1 - s + s - 1 = a := by omega
          have h2 : a + 1 + s - 1 = a + s := by omega
          rw [h1, h2, Nat.add_div_right a (by omega : 0 < s), Nat.add_comm]
        calc 2 * (2 ^ s - 1) + b + (dfsBlocks s hs y acc _ _).length
            ≤ (2 * (2 ^ s - 1) + b) + ((a + 1 - s + s - 1) / s) * (2 * (2 ^ s - 1) + b) :=
              Nat.add_le_add_left hrec _
          _ = (1 + (a + 1 - s + s - 1) / s) * (2 * (2 ^ s - 1) + b) := by ring
          _ = ((a + 1 + s - 1) / s) * (2 * (2 ^ s - 1) + b) := by rw [hdiv]

lemma sum_fin_split {M : Type*} [AddCommMonoid M] {a s : ℕ} (hs : s < a) (f : Fin a → M) :
    ∑ j : Fin a, f j =
      (∑ j : Fin s, f ⟨j.1, by omega⟩) + ∑ j : Fin (a - s), f ⟨s + j.1, by omega⟩ := by
  have heq : s + (a - s) = a := by omega
  let e : Fin (s + (a - s)) ≃ Fin a := finCongr heq
  rw [← e.sum_comp, Fin.sum_univ_add]
  rfl

lemma listFn_dfsBlocks [Fintype ι] [DecidableEq ι] (s : ℕ) (hs : 1 ≤ s) {b : ℕ} (y : Fin b → ι)
    (acc : ι) :
    ∀ {a : ℕ} (x : Fin a → ι) (M : Matrix (Fin b) (Fin a) (ZMod 2)),
      Function.Injective y → (∀ j r, x j ≠ y r) → (∀ j, x j ≠ acc) → (∀ r, y r ≠ acc) →
      ∀ z : Bits ι, z acc = false →
      (∀ r, Circ.listFn (dfsBlocks s hs y acc x M) z (y r) =
        xor (z (y r)) (decide ((∑ j, M r j * bv (z (x j))) = 1))) ∧
      (∀ v, (∀ r, y r ≠ v) → Circ.listFn (dfsBlocks s hs y acc x M) z v = z v) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro x M hy hxy hxa hya z hacc
    cases a with
    | zero =>
      simp [dfsBlocks]
    | succ a =>
      rw [dfsBlocks]
      split_ifs with hle
      · obtain ⟨h1, h2⟩ := listFn_dfsBlock (a + 1) x y acc M (List.finRange b) hy hxy hxa hya
          (List.nodup_finRange b) z
        refine ⟨fun r => ?_, fun v hv => h2 v (fun r _ => hv r)⟩
        simpa [hacc] using h1 r (List.mem_finRange r)
      · set x1 : Fin s → ι := fun j => x ⟨j.1, by omega⟩
        set M1 : Matrix (Fin b) (Fin s) (ZMod 2) := Matrix.of fun r j => M r ⟨j.1, by omega⟩
        set x2 : Fin (a + 1 - s) → ι := fun j => x ⟨s + j.1, by omega⟩
        set M2 : Matrix (Fin b) (Fin (a + 1 - s)) (ZMod 2) :=
          Matrix.of fun r j => M r ⟨s + j.1, by omega⟩
        obtain ⟨h1a, h1b⟩ := listFn_dfsBlock s x1 y acc M1 (List.finRange b) hy
          (fun j r => hxy _ r) (fun j => hxa _) hya (List.nodup_finRange b) z
        set z1 := Circ.listFn (dfsBlock s x1 y acc M1 (List.finRange b)) z with hz1
        have hz1_acc : z1 acc = false := by
          rw [h1b acc (fun r _ => hya r), hacc]
        obtain ⟨h2a, h2b⟩ := ih (a + 1 - s) (by omega) x2 M2 hy
          (fun j r => hxy _ r) (fun j => hxa _) hya z1 hz1_acc
        have hz1_x2 : ∀ j : Fin (a + 1 - s), z1 (x2 j) = z (x2 j) := fun j =>
          h1b (x2 j) (fun r _ => (hxy _ r).symm)
        refine ⟨fun r => ?_, fun v hv => ?_⟩
        · rw [Circ.listFn_append, Function.comp_apply, ← hz1, h2a r]
          have hr1 := h1a r (List.mem_finRange r)
          rw [hacc, Bool.false_xor] at hr1
          rw [hr1]
          simp only [hz1_x2]
          apply bv_inj
          rw [bv_xor, bv_xor, bv_xor, bv_decide_eq_one, bv_decide_eq_one, bv_decide_eq_one,
            sum_fin_split (show s < a + 1 by omega)]
          simp only [M1, M2, x1, x2, Matrix.of_apply]
          ring
        · rw [Circ.listFn_append, Function.comp_apply, ← hz1, h2b v hv,
            h1b v (fun r _ => hv r)]

end Blocks

/-! ### Top-level `dfsLinMap` -/

section DfsLinMap

variable {ι : Type*}

/-- **DFS subset linear map** (Section 7.6, Lemma 7.5): computes `y ← y ⊕ M x` using one clean
ancilla `acc` and `O(a b / log₂(2 + b) + b)` CNOT gates (all directly `Gate.Elem`, `0` Toffolis).
Returns `[]` immediately when `a = 0 ∨ b = 0`. -/
def dfsLinMap {a b : ℕ} (x : Fin a → ι) (y : Fin b → ι) (acc : ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) : List (Gate ι) :=
  if a = 0 ∨ b = 0 then []
  else dfsBlocks (max 1 (Nat.log 2 b)) (le_max_left 1 _) y acc x M

lemma dfsLinMap_classical {a b : ℕ} (x : Fin a → ι) (y : Fin b → ι) (acc : ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) :
    ∀ g ∈ dfsLinMap x y acc M, Circ.Classical g := by
  unfold dfsLinMap
  split_ifs
  · intro g hg; simp at hg
  · exact dfsBlocks_classical _ _ y acc x M

lemma dfsLinMap_elem {a b : ℕ} {x : Fin a → ι} {y : Fin b → ι} {acc : ι}
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) (hxa : ∀ j, x j ≠ acc) (hya : ∀ r, y r ≠ acc) :
    ∀ g ∈ dfsLinMap x y acc M, g.Elem := by
  unfold dfsLinMap
  split_ifs
  · intro g hg; simp at hg
  · exact dfsBlocks_elem _ _ y acc x M hxa hya

lemma dfsLinMap_tof_zero {a b : ℕ} (x : Fin a → ι) (y : Fin b → ι) (acc : ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) :
    ∀ g ∈ dfsLinMap x y acc M, g.tof = 0 := by
  unfold dfsLinMap
  split_ifs
  · intro g hg; simp at hg
  · exact dfsBlocks_tof_zero _ _ y acc x M

lemma tof_dfsLinMap {a b : ℕ} (x : Fin a → ι) (y : Fin b → ι) (acc : ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) :
    ((dfsLinMap x y acc M).map Gate.tof).sum = 0 :=
  tof_sum_eq_zero (dfsLinMap_tof_zero x y acc M)

lemma dfsLinMap_frame {a b : ℕ} (x : Fin a → ι) (y : Fin b → ι) (acc : ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) :
    Circ.Frame (dfsLinMap x y acc M)
      (fun w => (∃ j, x j = w) ∨ (∃ r, y r = w) ∨ w = acc) := by
  unfold dfsLinMap
  split_ifs
  · intro g hg; simp at hg
  · exact dfsBlocks_frame _ _ y acc x M

/-- This result holds under the hypotheses of `Graded.Prop21.listFn_dfsLinMap`. **Semantics of `dfsLinMap`** on an arbitrary input bit vector `z` with `z acc = false`. -/
theorem listFn_dfsLinMap [Fintype ι] [DecidableEq ι] {a b : ℕ} {x : Fin a → ι} {y : Fin b → ι}
    {acc : ι}
    (M : Matrix (Fin b) (Fin a) (ZMod 2))
    (hy : Function.Injective y) (hxy : ∀ j r, x j ≠ y r)
    (hxa : ∀ j, x j ≠ acc) (hya : ∀ r, y r ≠ acc)
    (z : Bits ι) (hacc : z acc = false) :
    (∀ r, Circ.listFn (dfsLinMap x y acc M) z (y r) =
      xor (z (y r)) (decide ((∑ j, M r j * bv (z (x j))) = 1))) ∧
    (∀ v, (∀ r, y r ≠ v) → Circ.listFn (dfsLinMap x y acc M) z v = z v) := by
  unfold dfsLinMap
  split_ifs with h0
  · rcases h0 with rfl | rfl
    · simp
    · exact ⟨fun r => r.elim0, fun v _ => rfl⟩
  · exact listFn_dfsBlocks _ _ y acc x M hy hxy hxa hya z hacc

/-- `regSet` form of `listFn_dfsLinMap`. -/
theorem listFn_dfsLinMap_eq [Fintype ι] [DecidableEq ι] {a b : ℕ} {x : Fin a → ι} {y : Fin b → ι}
    {acc : ι} (M : Matrix (Fin b) (Fin a) (ZMod 2))
    (hy : Function.Injective y) (hxy : ∀ j r, x j ≠ y r)
    (hxa : ∀ j, x j ≠ acc) (hya : ∀ r, y r ≠ acc)
    (z : Bits ι) (hacc : z acc = false) :
    Circ.listFn (dfsLinMap x y acc M) z =
      regSet y (fun r => xor (z (y r)) (decide ((∑ j, M r j * bv (z (x j))) = 1))) z := by
  obtain ⟨h1, h2⟩ := listFn_dfsLinMap M hy hxy hxa hya z hacc
  funext v
  by_cases hv : ∃ r, y r = v
  · obtain ⟨r, rfl⟩ := hv
    rw [h1 r, regSet_apply_image hy]
  · rw [h2 v (fun r h => hv ⟨r, h⟩), regSet_apply_of_not_mem _ _ _ hv]

private lemma two_pow_max_log_le {b : ℕ} (hb : 1 ≤ b) :
    2 ^ (max 1 (Nat.log 2 b)) ≤ 2 * b := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · simp
  · have hlog : 1 ≤ Nat.log 2 b :=
      Nat.le_log_of_pow_le (by norm_num) (by omega)
    rw [max_eq_right hlog]
    exact (Nat.pow_log_le_self 2 (by omega)).trans (by omega)

private lemma logb_two_add_le {b : ℕ} (hb : 1 ≤ b) :
    Real.logb 2 (2 + (b : ℝ)) ≤ 3 * ((max 1 (Nat.log 2 b) : ℕ) : ℝ) := by
  set s := max 1 (Nat.log 2 b) with hs
  have hs1 : 1 ≤ s := le_max_left 1 _
  have hpow : 2 + b ≤ 2 ^ (3 * s) := by
    rcases eq_or_lt_of_le hb with rfl | hb2
    · simp [hs]
    · have hlog : 1 ≤ Nat.log 2 b :=
        Nat.le_log_of_pow_le (by norm_num) (by omega)
      have hs_eq : s = Nat.log 2 b := max_eq_right hlog
      have hlt : b < 2 ^ (s + 1) := by
        rw [hs_eq]; exact Nat.lt_pow_succ_log_self (by norm_num) b
      have h4 : 2 ≤ 2 ^ (s + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 2 + b ≤ 2 ^ (s + 1) + 2 ^ (s + 1) := by omega
        _ = 2 ^ (s + 2) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (3 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcast : 3 * (s : ℝ) = ((3 * s : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  exact_mod_cast hpow

/-- This result holds under the hypotheses of `Graded.Prop21.length_dfsLinMap_le`. **Exact gate count bound for `dfsLinMap`**, valid for all `a, b : ℕ` (including `a = 0` or
`b = 0`). -/
theorem length_dfsLinMap_le {a b : ℕ} (x : Fin a → ι) (y : Fin b → ι) (acc : ι)
    (M : Matrix (Fin b) (Fin a) (ZMod 2)) :
    ((dfsLinMap x y acc M).length : ℝ) ≤
      24 * ((a : ℝ) * b / Real.logb 2 (2 + b) + b) := by
  have hlogpos : 0 < Real.logb 2 (2 + (b : ℝ)) :=
    Real.logb_pos (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) b])
  unfold dfsLinMap
  split_ifs with h0
  · simp only [List.length_nil, Nat.cast_zero]
    positivity
  · rw [not_or] at h0
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero h0.2
    set s := max 1 (Nat.log 2 b) with hs
    have hs1 : 1 ≤ s := le_max_left 1 _
    have hspos : (0 : ℝ) < s := by exact_mod_cast hs1
    have hlen := length_dfsBlocks_le s hs1 y acc x M
    have hpow : 2 ^ s ≤ 2 * b := two_pow_max_log_le hb1
    have hblk : 2 * (2 ^ s - 1) + b ≤ 5 * b := by omega
    have hnat : (dfsBlocks s hs1 y acc x M).length ≤ ((a + s - 1) / s) * (5 * b) :=
      hlen.trans (Nat.mul_le_mul_left _ hblk)
    have hdiv_le : (((a + s - 1) / s : ℕ) : ℝ) ≤ (a : ℝ) / s + 1 := by
      have hmul : ((a + s - 1) / s) * s ≤ a + s - 1 := Nat.div_mul_le_self _ s
      have hmul' : ((a + s - 1) / s) * s ≤ a + s := hmul.trans (Nat.sub_le _ _)
      have hmulR : (((a + s - 1) / s : ℕ) : ℝ) * s ≤ (a : ℝ) + s := by exact_mod_cast hmul'
      rw [show (a : ℝ) / s + 1 = ((a : ℝ) + s) / s by field_simp]
      exact (le_div_iff₀ hspos).2 hmulR
    have hlog := logb_two_add_le hb1
    have hinv : (a : ℝ) * b / s ≤ 3 * ((a : ℝ) * b / Real.logb 2 (2 + b)) := by
      have h1 : (a : ℝ) * b * Real.logb 2 (2 + b) ≤ (a : ℝ) * b * (3 * s) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      rw [mul_div_assoc', div_le_div_iff₀ hspos hlogpos]
      linarith
    have hcast : ((dfsBlocks s hs1 y acc x M).length : ℝ) ≤
        (((a + s - 1) / s : ℕ) : ℝ) * (5 * (b : ℝ)) := by
      exact_mod_cast hnat
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hstep : (((a + s - 1) / s : ℕ) : ℝ) * (5 * (b : ℝ)) ≤
        ((a : ℝ) / s + 1) * (5 * b) :=
      mul_le_mul_of_nonneg_right hdiv_le (by positivity)
    have hexpand : ((a : ℝ) / s + 1) * (5 * b) = 5 * ((a : ℝ) * b / s) + 5 * b := by ring
    linarith

end DfsLinMap

/-! ### Bilinear phase via `dfsLinMap` -/

section DfsPhase

variable {ι : Type*}

/-- **Bilinear phase** `(-1)^{uᵀ F v}` implemented directly in `Gate.Elem` via `H_v`,
`dfsLinMap u v acc Fᵀ`, `H_v` (or `[]` when `a = 0 ∨ b = 0`). -/
def dfsPhase {a b : ℕ} (u : Fin a → ι) (v : Fin b → ι) (acc : ι)
    (F : Matrix (Fin a) (Fin b) (ZMod 2)) : List (Gate ι) :=
  if a = 0 ∨ b = 0 then []
  else Circ.hReg v ++ dfsLinMap u v acc Fᵀ ++ Circ.hReg v

lemma dfsPhase_elem {a b : ℕ} {u : Fin a → ι} {v : Fin b → ι} {acc : ι}
    (F : Matrix (Fin a) (Fin b) (ZMod 2)) (hua : ∀ i, u i ≠ acc) (hva : ∀ j, v j ≠ acc) :
    ∀ g ∈ dfsPhase u v acc F, g.Elem := by
  unfold dfsPhase
  split_ifs
  · intro g hg; simp at hg
  · intro g hg
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · simp only [Circ.hReg, Circ.hLayer, List.mem_map] at hg
      obtain ⟨_, _, rfl⟩ := hg; trivial
    · exact dfsLinMap_elem Fᵀ hua hva g hg
    · simp only [Circ.hReg, Circ.hLayer, List.mem_map] at hg
      obtain ⟨_, _, rfl⟩ := hg; trivial

lemma dfsPhase_tof_zero {a b : ℕ} (u : Fin a → ι) (v : Fin b → ι) (acc : ι)
    (F : Matrix (Fin a) (Fin b) (ZMod 2)) :
    ∀ g ∈ dfsPhase u v acc F, g.tof = 0 := by
  unfold dfsPhase
  split_ifs
  · intro g hg; simp at hg
  · intro g hg
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · simp only [Circ.hReg, Circ.hLayer, List.mem_map] at hg
      obtain ⟨_, _, rfl⟩ := hg; rfl
    · exact dfsLinMap_tof_zero u v acc Fᵀ g hg
    · simp only [Circ.hReg, Circ.hLayer, List.mem_map] at hg
      obtain ⟨_, _, rfl⟩ := hg; rfl

lemma tof_dfsPhase {a b : ℕ} (u : Fin a → ι) (v : Fin b → ι) (acc : ι)
    (F : Matrix (Fin a) (Fin b) (ZMod 2)) :
    ((dfsPhase u v acc F).map Gate.tof).sum = 0 :=
  tof_sum_eq_zero (dfsPhase_tof_zero u v acc F)

lemma dfsPhase_frame {a b : ℕ} (u : Fin a → ι) (v : Fin b → ι) (acc : ι)
    (F : Matrix (Fin a) (Fin b) (ZMod 2)) :
    Circ.Frame (dfsPhase u v acc F)
      (fun w => (∃ i, u i = w) ∨ (∃ j, v j = w) ∨ w = acc) := by
  unfold dfsPhase
  split_ifs
  · intro g hg; simp at hg
  · have hh : Circ.Frame (Circ.hReg v)
        (fun w => (∃ i, u i = w) ∨ (∃ j, v j = w) ∨ w = acc) :=
      frame_mono (Parity.frame_hReg v) (fun _ h => Or.inr (Or.inl h))
    exact frame_append (frame_append hh (dfsLinMap_frame u v acc Fᵀ)) hh

lemma length_dfsPhase_le {a b : ℕ} (u : Fin a → ι) (v : Fin b → ι) (acc : ι)
    (F : Matrix (Fin a) (Fin b) (ZMod 2)) :
    (dfsPhase u v acc F).length ≤ 2 * b + (dfsLinMap u v acc Fᵀ).length := by
  unfold dfsPhase
  split_ifs
  · simp
  · simp only [List.length_append, Circ.hReg, Circ.hLayer, List.length_map, List.length_ofFn]
    omega

lemma length_dfsPhase_real_le {a b : ℕ} (u : Fin a → ι) (v : Fin b → ι) (acc : ι)
    (F : Matrix (Fin a) (Fin b) (ZMod 2)) :
    ((dfsPhase u v acc F).length : ℝ) ≤
      2 * b + 24 * ((a : ℝ) * b / Real.logb 2 (2 + b) + b) := by
  have h1 : ((dfsPhase u v acc F).length : ℝ) ≤
      2 * (b : ℝ) + ((dfsLinMap u v acc Fᵀ).length : ℝ) := by
    exact_mod_cast length_dfsPhase_le u v acc F
  have h2 := length_dfsLinMap_le u v acc Fᵀ
  linarith

private lemma invSqrt2_pow_mul_two_pow (b : ℕ) :
    (invSqrt2 ^ b * invSqrt2 ^ b) * (2 : ℂ) ^ b = 1 := by
  rw [← mul_pow, ← mul_pow, invSqrt2_mul_self]
  norm_num

/-- **Bilinear phase semantics:** on any input `E` supported on `z acc = false`, `dfsPhase u v acc F`
applies the diagonal bilinear phase `(-1)^{uᵀ F v}` (no one-hot assumption on `u` or `v`). -/
theorem listOp_dfsPhase_mul [Fintype ι] [DecidableEq ι] {a b : ℕ} {u : Fin a → ι} {v : Fin b → ι}
    {acc : ι} (F : Matrix (Fin a) (Fin b) (ZMod 2))
    (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j)
    (hua : ∀ i, u i ≠ acc) (hva : ∀ j, v j ≠ acc)
    {K : Type*} {E : Matrix (Bits ι) K ℂ} (hE : ∀ z k, E z k ≠ 0 → z acc = false) :
    Circ.listOp (dfsPhase u v acc F) * E =
      mono id (fun z => sgn (Circ.zbil F (z ∘ u) (z ∘ v))) * E := by
  unfold dfsPhase
  split_ifs with h0
  · rw [Circ.listOp, Matrix.one_mul]
    symm
    apply Parity.mono_id_mul_eq_self
    intro z _ _
    rcases h0 with rfl | rfl <;> simp [Circ.zbil]
  · rw [Circ.listOp_append, Circ.listOp_append,
      Circ.listOp_classical _ (dfsLinMap_classical u v acc Fᵀ), ← Matrix.mul_assoc]
    ext z' k
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hEz : E z k = 0
    · simp [hEz]
    · congr 1
      have hacc : z acc = false := hE z k hEz
      set φ : Bits (Fin b) :=
        fun r => decide ((∑ i : Fin a, Fᵀ r i * bv (z (u i))) = 1) with hφ
      rw [Matrix.mul_apply]
      -- Simplify the inner product `(H_v * mono L 1 * H_v) z' z`
      have hinner : ∀ y : Bits ι,
          (Circ.listOp (Circ.hReg v) * mono (Circ.listFn (dfsLinMap u v acc Fᵀ)) (fun _ => 1)) z' y
            * Circ.listOp (Circ.hReg v) y z =
          if (∀ w, (¬∃ j, v j = w) → y w = z w) then
            Circ.listOp (Circ.hReg v) z' (regSet v (bxor (y ∘ v) φ) z) *
              (invSqrt2 ^ b * sgn (zdot (y ∘ v) (z ∘ v)))
          else 0 := by
        intro y
        rw [mul_mono_apply, mul_one, Circ.listOp_hReg hv y z]
        split_ifs with hoff
        · have hy_eq : y = regSet v (y ∘ v) z := (regSet_eq_iff hv _ z y).2 ⟨rfl, hoff⟩
          have hy_acc : y acc = false := by
            rw [hoff acc (by rintro ⟨j, hj⟩; exact hva j hj), hacc]
          have hy_u : ∀ i, y (u i) = z (u i) := fun i =>
            hoff (u i) (by rintro ⟨j, hj⟩; exact huv i j hj.symm)
          have hfn : Circ.listFn (dfsLinMap u v acc Fᵀ) y =
              regSet v (bxor (y ∘ v) φ) z := by
            rw [listFn_dfsLinMap_eq Fᵀ hv huv hua hva y hy_acc]
            have hvec : (fun r => xor (y (v r)) (decide ((∑ i, Fᵀ r i * bv (y (u i))) = 1))) =
                bxor (y ∘ v) φ := by
              funext r
              have hsum : (∑ i : Fin a, Fᵀ r i * bv (y (u i))) =
                  ∑ i : Fin a, Fᵀ r i * bv (z (u i)) :=
                Finset.sum_congr rfl fun i _ => by rw [hy_u i]
              simp only [bxor, hφ, Function.comp_apply, hsum]
            rw [hvec]
            calc regSet v (bxor (y ∘ v) φ) y
                = regSet v (bxor (y ∘ v) φ) (regSet v (y ∘ v) z) := by rw [← hy_eq]
              _ = regSet v (bxor (y ∘ v) φ) z := regSet_regSet _ _ _
          rw [hfn]
        · ring
      simp_rw [hinner]
      classical
      rw [← Finset.sum_filter]
      have hsum_eq :
          (∑ y ∈ Finset.univ.filter (fun y : Bits ι => ∀ w, (¬∃ j, v j = w) → y w = z w),
              Circ.listOp (Circ.hReg v) z' (regSet v (bxor (y ∘ v) φ) z) *
                (invSqrt2 ^ b * sgn (zdot (y ∘ v) (z ∘ v)))) =
          ∑ t : Bits (Fin b),
            Circ.listOp (Circ.hReg v) z' (regSet v (bxor t φ) z) *
              (invSqrt2 ^ b * sgn (zdot t (z ∘ v))) := by
        symm
        apply Finset.sum_nbij (fun t => regSet v t z)
        · intro t _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun w hw => regSet_apply_of_not_mem _ _ _ hw
        · intro t₁ _ t₂ _ h
          have := congrArg (fun f => f ∘ v) h
          simpa [regSet_comp hv] using this
        · intro y hy
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact ⟨y ∘ v, by simp, ((regSet_eq_iff hv _ z y).2 ⟨rfl, hy⟩).symm⟩
        · intro t _
          rw [regSet_comp hv]
      rw [hsum_eq]
      by_cases hoff' : ∀ w, (¬∃ j, v j = w) → z' w = z w
      · have hterm : ∀ t : Bits (Fin b),
            Circ.listOp (Circ.hReg v) z' (regSet v (bxor t φ) z) *
              (invSqrt2 ^ b * sgn (zdot t (z ∘ v))) =
            (invSqrt2 ^ b * invSqrt2 ^ b * sgn (zdot (z' ∘ v) φ)) *
              sgn (zdot (bxor (z' ∘ v) (z ∘ v)) t) := by
          intro t
          rw [Circ.listOp_hReg hv]
          have hagree : ∀ w, (¬∃ j, v j = w) → z' w = regSet v (bxor t φ) z w := fun w hw => by
            rw [regSet_apply_of_not_mem _ _ _ hw, hoff' w hw]
          rw [if_pos hagree, regSet_comp hv, zdot_bxor_right, sgn_add,
            zdot_bxor_left, sgn_add, zdot_comm t (z ∘ v)]
          ring
        simp_rw [hterm, ← Finset.mul_sum, sum_sgn_zdot]
        rw [mono_apply, id]
        by_cases hzz : z' = z
        · subst hzz
          simp only [bxor_self, if_true]
          rw [mul_assoc, mul_comm (sgn _), ← mul_assoc, invSqrt2_pow_mul_two_pow, one_mul]
          congr 1
          unfold zdot Circ.zbil
          have h1 : ∀ r : Fin b,
              bv ((z' ∘ v) r) * bv (φ r) =
                ∑ i : Fin a, F i r * bv ((z' ∘ u) i) * bv ((z' ∘ v) r) := by
            intro r
            simp only [hφ, bv_decide_eq_one, Matrix.transpose_apply, Function.comp_apply,
              Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          simp_rw [h1]
          rw [Finset.sum_comm]
        · have hne : bxor (z' ∘ v) (z ∘ v) ≠ bzero := by
            intro hb
            apply hzz
            have hv_eq : z' ∘ v = z ∘ v := by
              funext j
              have := congrFun hb j
              simp only [bxor, bzero] at this
              cases h1 : z' (v j) <;> cases h2 : z (v j) <;> simp [h1, h2] at this ⊢
            exact ((regSet_eq_iff hv (z ∘ v) z z').2 ⟨hv_eq, hoff'⟩).trans (regSet_self hv z)
          simp [hne, hzz]
      · have hne : z' ≠ z := fun h => hoff' (fun w _ => by rw [h])
        rw [mono_apply, id, if_neg hne]
        apply Finset.sum_eq_zero
        intro t _
        rw [Circ.listOp_hReg hv, if_neg]
        · ring
        · intro hagree
          apply hoff'
          intro w hw
          rw [hagree w hw, regSet_apply_of_not_mem _ _ _ hw]

end DfsPhase

end Graded.Prop21

