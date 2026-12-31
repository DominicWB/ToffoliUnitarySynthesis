import GradedSynthesis.Closures.DynamicModel.LiveClifford

/-!
# Counts over the measurement outcomes that can occur

Section 2.1 takes the maximum of each count over all possible sequences of measurement outcomes.
`DynCircGen24.tofCount`, `tcount`, `opCount` and `peakG` take it over both branches of every
measurement, also when one of the outcomes has probability zero for every input. This file
defines the counts over the outcomes that can occur, and replaces the other branches.

* `States L`: a set of (unnormalised) states of the live qubits `L`. We start from all input
  states and follow every operation (`prepS`, `gateS`, `measS`, `resetS`, `discardS`). A
  measurement keeps the part of each state with the given outcome. A reset or a discard has a
  result that the program does not see, so both parts are kept.
* `Possible S`: the set contains a nonzero state. After a sequence of measurement outcomes this
  says that some input state gives the sequence nonzero probability: the probability is the sum
  of the squared norms of the states obtained from this input, one for each result of the resets
  and discards. The set does not record how often a state is obtained, so it determines which
  outcomes are possible, but not their probabilities.
* `tofPoss`, `tcountPoss`, `opPoss`, `peakPoss`: the recursions of `tofCount`, `tcount`,
  `opCount` and `peakG`, with the maximum at a measurement over the possible outcomes only. They
  are at most the counts over all branches (`tofPoss_le` and so on).
* `prune`: the program in which the branch of an impossible outcome is replaced by the branch of
  the other outcome. It implements the same channel on the inputs, and its counts over all
  branches are the counts of the original program over the possible outcomes
  (`PaperCircuitGen24.prune_channel`, `PaperCircuitGen24.prune_spec`).

`possible_iff_kraus` compares `Possible` with the Kraus operators, and
`PaperCircuitGen24.exists_tofPoss_lt` is a circuit for which the two conventions differ.
-/

open Matrix

namespace Graded.GenModel

open Lower

namespace DynCircGen24

open DynCircGen (Wr liveG prepBitsG discBitsG)

variable {n : ℕ} {L : Finset ℕ} {w : ℕ}

/-! ### The states after each operation -/

/-- A set of states of the live qubits `L`, not necessarily normalised. -/
abbrev States (L : Finset ℕ) : Type := Set (Bits (Wr L) → ℂ)

/-- The states after preparing the qubit `w` in `|0⟩`. -/
def prepS (L : Finset ℕ) (w : ℕ) (S : States L) : States (insert w L) :=
  (bemb (prepBitsG L w) *ᵥ ·) '' S

/-- The states after the gate `g`. -/
def gateS (L : Finset ℕ) (g : Gate24 ℕ) (S : States L) : States L :=
  match gateLive24 L g with
  | some g' => (g'.op *ᵥ ·) '' S
  | none => ∅

/-- The states after measuring the qubit `w` with outcome `b`: the projections of the states. The
outcome is possible exactly if one of the projections is nonzero. -/
def measS (L : Finset ℕ) (w : ℕ) (b : Bool) (S : States L) : States L :=
  match liveG L w with
  | some u => (Circ.proj u b *ᵥ ·) '' S
  | none => ∅

/-- The states after resetting the qubit `w`: it is measured and flipped after outcome one. The
program does not see this outcome. -/
def resetS (L : Finset ℕ) (w : ℕ) (S : States L) : States L :=
  match liveG L w with
  | some u => (Circ.proj u false *ᵥ ·) '' S ∪ (((Gate.x u).op * Circ.proj u true) *ᵥ ·) '' S
  | none => ∅

/-- The states after discarding the qubit `w`, one for each of its basis values. -/
def discardS (L : Finset ℕ) (w : ℕ) (S : States L) : States (L.erase w) :=
  ((bemb (discBitsG L w false))ᴴ *ᵥ ·) '' S ∪ ((bemb (discBitsG L w true))ᴴ *ᵥ ·) '' S

/-- The outcomes so far can occur: one of the states is nonzero. -/
def Possible (S : States L) : Prop := ∃ v ∈ S, v ≠ 0

/-! ### Counts over the possible outcomes -/

open Classical in
/-- The largest number of Toffoli gates over the possible measurement outcomes, when the live
qubits `L` can be in the states `S`. -/
noncomputable def tofPoss : (L : Finset ℕ) → States L → DynCircGen24 n → ℕ
  | _, _, stop _ => 0
  | L, S, prep w c => tofPoss (insert w L) (prepS L w S) c
  | L, S, gate g c => g.tof + tofPoss L (gateS L g S) c
  | L, S, meas w c₀ c₁ =>
    max (if Possible (measS L w false S) then tofPoss L (measS L w false S) c₀ else 0)
      (if Possible (measS L w true S) then tofPoss L (measS L w true S) c₁ else 0)
  | L, S, reset w c => tofPoss L (resetS L w S) c
  | L, S, discard w c => tofPoss (L.erase w) (discardS L w S) c

open Classical in
/-- The largest number of non-Clifford gates over the possible measurement outcomes. -/
noncomputable def tcountPoss : (L : Finset ℕ) → States L → DynCircGen24 n → ℕ
  | _, _, stop _ => 0
  | L, S, prep w c => tcountPoss (insert w L) (prepS L w S) c
  | L, S, gate g c => g.cost + tcountPoss L (gateS L g S) c
  | L, S, meas w c₀ c₁ =>
    max (if Possible (measS L w false S) then tcountPoss L (measS L w false S) c₀ else 0)
      (if Possible (measS L w true S) then tcountPoss L (measS L w true S) c₁ else 0)
  | L, S, reset w c => tcountPoss L (resetS L w S) c
  | L, S, discard w c => tcountPoss (L.erase w) (discardS L w S) c

open Classical in
/-- The largest number of operations over the possible measurement outcomes. Preparations, gates,
measurements and resets count once, and discards are free. -/
noncomputable def opPoss : (L : Finset ℕ) → States L → DynCircGen24 n → ℕ
  | _, _, stop _ => 0
  | L, S, prep w c => 1 + opPoss (insert w L) (prepS L w S) c
  | L, S, gate g c => 1 + opPoss L (gateS L g S) c
  | L, S, meas w c₀ c₁ =>
    1 + max (if Possible (measS L w false S) then opPoss L (measS L w false S) c₀ else 0)
      (if Possible (measS L w true S) then opPoss L (measS L w true S) c₁ else 0)
  | L, S, reset w c => 1 + opPoss L (resetS L w S) c
  | L, S, discard w c => opPoss (L.erase w) (discardS L w S) c

open Classical in
/-- The largest number of live qubits at any time over the possible measurement outcomes. -/
noncomputable def peakPoss : (L : Finset ℕ) → States L → DynCircGen24 n → ℕ
  | L, _, stop _ => L.card
  | L, S, prep w c => max L.card (peakPoss (insert w L) (prepS L w S) c)
  | L, S, gate g c => max L.card (peakPoss L (gateS L g S) c)
  | L, S, meas w c₀ c₁ => max L.card
      (max (if Possible (measS L w false S) then peakPoss L (measS L w false S) c₀ else 0)
        (if Possible (measS L w true S) then peakPoss L (measS L w true S) c₁ else 0))
  | L, S, reset w c => max L.card (peakPoss L (resetS L w S) c)
  | L, S, discard w c => max L.card (peakPoss (L.erase w) (discardS L w S) c)

private lemma ite_zero_le {p : Prop} {_ : Decidable p} {a b : ℕ} (h : a ≤ b) :
    (if p then a else 0) ≤ b := by
  split_ifs
  exacts [h, Nat.zero_le _]

/-- The Toffoli count over the possible outcomes is at most the count over all branches. -/
lemma tofPoss_le (c : DynCircGen24 n) : ∀ (L : Finset ℕ) (S : States L),
    tofPoss L S c ≤ c.tofCount := by
  induction c with
  | stop _ => intro L S; exact le_rfl
  | prep w c ih => intro L S; exact ih _ _
  | gate g c ih => intro L S; exact Nat.add_le_add_left (ih _ _) _
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L S
    exact max_le_max (ite_zero_le (ih₀ _ _)) (ite_zero_le (ih₁ _ _))
  | reset w c ih => intro L S; exact ih _ _
  | discard w c ih => intro L S; exact ih _ _

/-- The non-Clifford count over the possible outcomes is at most the count over all branches. -/
lemma tcountPoss_le (c : DynCircGen24 n) : ∀ (L : Finset ℕ) (S : States L),
    tcountPoss L S c ≤ c.tcount := by
  induction c with
  | stop _ => intro L S; exact le_rfl
  | prep w c ih => intro L S; exact ih _ _
  | gate g c ih => intro L S; exact Nat.add_le_add_left (ih _ _) _
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L S
    exact max_le_max (ite_zero_le (ih₀ _ _)) (ite_zero_le (ih₁ _ _))
  | reset w c ih => intro L S; exact ih _ _
  | discard w c ih => intro L S; exact ih _ _

/-- The number of operations over the possible outcomes is at most that over all branches. -/
lemma opPoss_le (c : DynCircGen24 n) : ∀ (L : Finset ℕ) (S : States L),
    opPoss L S c ≤ c.opCount := by
  induction c with
  | stop _ => intro L S; exact le_rfl
  | prep w c ih => intro L S; exact Nat.add_le_add_left (ih _ _) _
  | gate g c ih => intro L S; exact Nat.add_le_add_left (ih _ _) _
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L S
    exact Nat.add_le_add_left
      (max_le_max (ite_zero_le (ih₀ _ _)) (ite_zero_le (ih₁ _ _))) _
  | reset w c ih => intro L S; exact Nat.add_le_add_left (ih _ _) _
  | discard w c ih => intro L S; exact ih _ _

/-- The width over the possible outcomes is at most the width over all branches. -/
lemma peakPoss_le (c : DynCircGen24 n) : ∀ (L : Finset ℕ) (S : States L),
    peakPoss L S c ≤ peakG L c := by
  induction c with
  | stop _ => intro L S; exact le_rfl
  | prep w c ih => intro L S; exact max_le_max le_rfl (ih _ _)
  | gate g c ih => intro L S; exact max_le_max le_rfl (ih _ _)
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L S
    exact max_le_max le_rfl (max_le_max (ite_zero_le (ih₀ _ _)) (ite_zero_le (ih₁ _ _)))
  | reset w c ih => intro L S; exact max_le_max le_rfl (ih _ _)
  | discard w c ih => intro L S; exact max_le_max le_rfl (ih _ _)

/-! ### At least one outcome is possible -/

private lemma op24_left_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Gate24 ι) : g.opᴴ * g.op = 1 := by
  cases g with
  | base g => exact g.op_conjTranspose_mul_self
  | cliff1 i U hU => exact Matrix.mem_unitaryGroup_iff'.1 (oneQ_mem_unitaryGroup i hU.1)

/-- A matrix with a left inverse maps no nonzero vector to zero. -/
private lemma mulVec_ne_zero_of_left_inv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {M : Matrix α β ℂ} {M' : Matrix β α ℂ} (h : M' * M = 1) {v : β → ℂ} (hv : v ≠ 0) :
    M *ᵥ v ≠ 0 := fun h0 => hv <| by
  rw [← Matrix.one_mulVec v, ← h, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

private lemma prepBitsG_injective (hw : w ∉ L) : Function.Injective (prepBitsG L w) := by
  intro z z' h
  funext l
  have h1 := congrFun h ⟨l, Finset.mem_insert_of_mem l.2⟩
  have hl : (l : ℕ) ≠ w := fun h => hw (h ▸ l.2)
  simpa [prepBitsG, hl] using h1

lemma possible_prep {S : States L} (hw : w ∉ L) (h : Possible S) : Possible (prepS L w S) := by
  obtain ⟨v, hv, h0⟩ := h
  refine ⟨_, ⟨v, hv, rfl⟩, mulVec_ne_zero_of_left_inv
    (M' := (bemb (prepBitsG L w))ᴴ) ?_ h0⟩
  exact conjTranspose_bemb_mul_bemb (prepBitsG_injective hw)

lemma possible_gate {S : States L} {g : Gate24 ℕ} (hg : (gateLive24 L g).isSome)
    (h : Possible S) : Possible (gateS L g S) := by
  obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 hg
  obtain ⟨v, hv, h0⟩ := h
  simp only [gateS, hg']
  exact ⟨_, ⟨v, hv, rfl⟩, mulVec_ne_zero_of_left_inv (op24_left_inv g') h0⟩

/-- **At a measurement of a possible state at least one outcome is possible.** -/
lemma possible_meas {S : States L} (hw : (liveG L w).isSome) (h : Possible S) :
    Possible (measS L w false S) ∨ Possible (measS L w true S) := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨v, hv, h0⟩ := h
  simp only [measS, hu]
  by_contra hcon
  push Not at hcon
  have h1 : ∀ b, Circ.proj u b *ᵥ v = 0 := fun b => by
    by_contra hb
    cases b
    · exact hcon.1 ⟨_, ⟨v, hv, rfl⟩, hb⟩
    · exact hcon.2 ⟨_, ⟨v, hv, rfl⟩, hb⟩
  apply h0
  rw [← Matrix.one_mulVec v, ← Circ.proj_add u, Matrix.add_mulVec, h1, h1, add_zero]

lemma possible_reset {S : States L} (hw : (liveG L w).isSome) (h : Possible S) :
    Possible (resetS L w S) := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hw
  rcases possible_meas hw h with h | h <;> simp only [measS, hu] at h <;>
    obtain ⟨_, ⟨v, hv, rfl⟩, h0⟩ := h <;> simp only [resetS, hu]
  · exact ⟨_, Or.inl ⟨v, hv, rfl⟩, h0⟩
  · refine ⟨_, Or.inr ⟨v, hv, rfl⟩, ?_⟩
    simp only
    rw [← Matrix.mulVec_mulVec]
    exact mulVec_ne_zero_of_left_inv (Gate.x u).op_conjTranspose_mul_self h0

lemma possible_discard {S : States L} (hw : w ∈ L) (h : Possible S) :
    Possible (discardS L w S) := by
  obtain ⟨v, hv, h0⟩ := h
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  let z' : Bits (Wr (L.erase w)) := fun l => z ⟨l, Finset.mem_of_mem_erase l.2⟩
  have hz' : discBitsG L w (z ⟨w, hw⟩) z' = z := by
    funext l
    by_cases hl : (l : ℕ) = w
    · have : l = ⟨w, hw⟩ := Subtype.ext hl
      subst this
      simp [discBitsG]
    · simp [discBitsG, hl, z']
  have h1 : ((bemb (discBitsG L w (z ⟨w, hw⟩)))ᴴ *ᵥ v) z' = v z := by
    simp [Matrix.mulVec, dotProduct, hz']
  have h2 : (bemb (discBitsG L w (z ⟨w, hw⟩)))ᴴ *ᵥ v ≠ 0 := fun h => hz (by
    rw [← h1, h, Pi.zero_apply, Pi.zero_apply])
  cases hb : z ⟨w, hw⟩ <;> rw [hb] at h2
  · exact ⟨_, Or.inl ⟨v, hv, rfl⟩, h2⟩
  · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, h2⟩

/-! ### Possible outcomes and Kraus operators -/

private lemma exists_map {α β γ : Type*} [Fintype β] [Fintype γ] {l : List (Matrix α β ℂ)}
    {M : Matrix β γ ℂ} {S : Set (γ → ℂ)}
    (h : ∃ K ∈ l, ∃ v ∈ (M *ᵥ ·) '' S, K *ᵥ v ≠ 0) :
    ∃ K ∈ l.map (· * M), ∃ v ∈ S, K *ᵥ v ≠ 0 := by
  obtain ⟨K, hK, _, ⟨v, hv, rfl⟩, h0⟩ := h
  exact ⟨_, List.mem_map_of_mem hK, v, hv, by rwa [← Matrix.mulVec_mulVec]⟩

/-- **An outcome is possible exactly when one of its Kraus operators does not vanish.** If the
rest of the program after some measurement outcomes is `c` and `S` is the set of states, then
one of the states is nonzero exactly when some Kraus operator of `c` maps one of them to a
nonzero vector. This is the condition that the branch has nonzero probability for some input. -/
theorem possible_iff_kraus (c : DynCircGen24 n) : ∀ (L : Finset ℕ) (S : States L), WF L c →
    (Possible S ↔ ∃ K ∈ kraus L c, ∃ v ∈ S, K *ᵥ v ≠ 0) := by
  refine fun L S hc => ⟨fun h => ?_, fun ⟨K, _, v, hv, h0⟩ => ⟨v, hv, fun h => h0 ?_⟩⟩
  swap
  · rw [h, Matrix.mulVec_zero]
  induction c generalizing L with
  | stop out =>
    obtain ⟨v, hv, h0⟩ := h
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
    refine ⟨_, List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ
      fun r => z ⟨r.1, (Finset.mem_filter.1 r.2).1⟩)), v, hv, fun h => hz ?_⟩
    have h1 := congrFun h fun i => z ⟨out i, hc.2 i⟩
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z] at h1
    · simpa [DynCircGen.outG] using h1
    · intro z' _ hne
      rw [DynCircGen.outG, Matrix.of_apply, if_neg, zero_mul]
      rintro ⟨h2, h3⟩
      refine hne (funext fun l => ?_)
      by_cases hl : ∃ i, out i = l
      · obtain ⟨i, hi⟩ := hl
        have : l = ⟨out i, hc.2 i⟩ := Subtype.ext hi.symm
        rw [this]
        exact h2 i (hc.2 i)
      · exact h3 ⟨l, Finset.mem_filter.2 ⟨l.2, fun i hi => hl ⟨i, hi⟩⟩⟩
    · exact fun h => absurd (Finset.mem_univ _) h
  | prep w c ih => exact exists_map (ih _ _ hc.2 (possible_prep hc.1 h))
  | gate g c ih =>
    have h1 := ih _ _ hc.2 (possible_gate hc.1 h)
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 hc.1
    simp only [gateS, hg'] at h1
    simp only [kraus, hg']
    exact exists_map h1
  | meas w c₀ c₁ ih₀ ih₁ =>
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hc.1
    simp only [kraus, hu]
    rcases possible_meas hc.1 h with h | h
    · have h1 := ih₀ _ _ hc.2.1 h
      simp only [measS, hu] at h1
      obtain ⟨K, hK, h2⟩ := exists_map h1
      exact ⟨K, List.mem_append_left _ hK, h2⟩
    · have h1 := ih₁ _ _ hc.2.2 h
      simp only [measS, hu] at h1
      obtain ⟨K, hK, h2⟩ := exists_map h1
      exact ⟨K, List.mem_append_right _ hK, h2⟩
  | reset w c ih =>
    obtain ⟨K, hK, v, hv, h0⟩ := ih _ _ hc.2 (possible_reset hc.1 h)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hc.1
    simp only [resetS, hu] at hv
    simp only [kraus, hu]
    rcases hv with hv | hv
    · obtain ⟨K, hK, h2⟩ := exists_map ⟨K, hK, v, hv, h0⟩
      exact ⟨K, List.mem_append_left _ hK, h2⟩
    · obtain ⟨K, hK, h2⟩ := exists_map ⟨K, hK, v, hv, h0⟩
      exact ⟨K, List.mem_append_right _ hK, h2⟩
  | discard w c ih =>
    obtain ⟨K, hK, v, hv, h0⟩ := ih _ _ hc.2 (possible_discard hc.1 h)
    simp only [kraus]
    rcases hv with hv | hv
    · obtain ⟨K, hK, h2⟩ := exists_map ⟨K, hK, v, hv, h0⟩
      exact ⟨K, List.mem_append_left _ hK, h2⟩
    · obtain ⟨K, hK, h2⟩ := exists_map ⟨K, hK, v, hv, h0⟩
      exact ⟨K, List.mem_append_right _ hK, h2⟩

/-- Outcome one is impossible when a qubit is measured directly after its preparation. -/
lemma not_possible_meas_prep (L : Finset ℕ) (w : ℕ) (S : States L) :
    ¬ Possible (measS (insert w L) w true (prepS L w S)) := by
  have hu : liveG (insert w L) w = some ⟨w, Finset.mem_insert_self w L⟩ :=
    dif_pos (Finset.mem_insert_self w L)
  simp only [measS, hu, prepS]
  rintro ⟨_, ⟨_, ⟨v, -, rfl⟩, rfl⟩, h0⟩
  refine h0 ?_
  simp only [Matrix.mulVec_mulVec]
  have h1 : (Circ.proj ⟨w, Finset.mem_insert_self w L⟩ true : Op (Wr (insert w L))) *
      bemb (prepBitsG L w) = 0 := by
    ext a b
    rw [mul_bemb_apply]
    simp [Circ.proj, prepBitsG]
  rw [h1, Matrix.zero_mulVec]

/-! ### Replacing the impossible branches -/

open Classical in
/-- **The program with its impossible branches replaced**: at every measurement the branch of an
impossible outcome is replaced by the branch of the other outcome. The measurement itself is
kept. -/
noncomputable def prune : (L : Finset ℕ) → States L → DynCircGen24 n → DynCircGen24 n
  | _, _, stop out => stop out
  | L, S, prep w c => prep w (prune (insert w L) (prepS L w S) c)
  | L, S, gate g c => gate g (prune L (gateS L g S) c)
  | L, S, meas w c₀ c₁ =>
    if Possible (measS L w false S) then
      if Possible (measS L w true S) then
        meas w (prune L (measS L w false S) c₀) (prune L (measS L w true S) c₁)
      else meas w (prune L (measS L w false S) c₀) (prune L (measS L w false S) c₀)
    else meas w (prune L (measS L w true S) c₁) (prune L (measS L w true S) c₁)
  | L, S, reset w c => reset w (prune L (resetS L w S) c)
  | L, S, discard w c => discard w (prune (L.erase w) (discardS L w S) c)

/-- Pruning keeps every property that is checked gate by gate. -/
lemma prune_of_gates {Q : DynCircGen24 n → Prop} {G : Gate24 ℕ → Prop}
    (hstop : ∀ out, Q (stop out)) (hprep : ∀ w c, Q (prep w c) ↔ Q c)
    (hgate : ∀ g c, Q (gate g c) ↔ G g ∧ Q c)
    (hmeas : ∀ w c₀ c₁, Q (meas w c₀ c₁) ↔ Q c₀ ∧ Q c₁) (hreset : ∀ w c, Q (reset w c) ↔ Q c)
    (hdisc : ∀ w c, Q (discard w c) ↔ Q c) (c : DynCircGen24 n) :
    ∀ (L : Finset ℕ) (S : States L), Q c → Q (prune L S c) := by
  induction c with
  | stop out => intro L S _; exact hstop out
  | prep w c ih => intro L S h; exact (hprep _ _).2 (ih _ _ ((hprep _ _).1 h))
  | gate g c ih =>
    intro L S h
    exact (hgate _ _).2 ⟨((hgate _ _).1 h).1, ih _ _ ((hgate _ _).1 h).2⟩
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L S h
    obtain ⟨h₀, h₁⟩ := (hmeas _ _ _).1 h
    unfold prune
    split_ifs
    exacts [(hmeas _ _ _).2 ⟨ih₀ _ _ h₀, ih₁ _ _ h₁⟩, (hmeas _ _ _).2 ⟨ih₀ _ _ h₀, ih₀ _ _ h₀⟩,
      (hmeas _ _ _).2 ⟨ih₁ _ _ h₁, ih₁ _ _ h₁⟩]
  | reset w c ih => intro L S h; exact (hreset _ _).2 (ih _ _ ((hreset _ _).1 h))
  | discard w c ih => intro L S h; exact (hdisc _ _).2 (ih _ _ ((hdisc _ _).1 h))

lemma prune_elem (c : DynCircGen24 n) (L : Finset ℕ) (S : States L) (h : c.Elem) :
    (prune L S c).Elem :=
  prune_of_gates (fun _ => trivial) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) c L S h

lemma prune_noToffoli (c : DynCircGen24 n) (L : Finset ℕ) (S : States L) (h : c.NoToffoli) :
    (prune L S c).NoToffoli :=
  prune_of_gates (fun _ => trivial) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) c L S h

lemma prune_wf (c : DynCircGen24 n) : ∀ (L : Finset ℕ) (S : States L),
    WF L c → WF L (prune L S c) := by
  induction c with
  | stop _ => intro L S h; exact h
  | prep w c ih => intro L S h; exact ⟨h.1, ih _ _ h.2⟩
  | gate g c ih => intro L S h; exact ⟨h.1, ih _ _ h.2⟩
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L S h
    unfold prune
    split_ifs
    exacts [⟨h.1, ih₀ _ _ h.2.1, ih₁ _ _ h.2.2⟩, ⟨h.1, ih₀ _ _ h.2.1, ih₀ _ _ h.2.1⟩,
      ⟨h.1, ih₁ _ _ h.2.2, ih₁ _ _ h.2.2⟩]
  | reset w c ih => intro L S h; exact ⟨h.1, ih _ _ h.2⟩
  | discard w c ih => intro L S h; exact ⟨h.1, ih _ _ h.2⟩

/-- **The counts of the pruned program over all branches are the counts over the possible
outcomes.** -/
lemma prune_counts (c : DynCircGen24 n) : ∀ (L : Finset ℕ) (S : States L), WF L c → Possible S →
    (prune L S c).tofCount = tofPoss L S c ∧ (prune L S c).tcount = tcountPoss L S c ∧
    (prune L S c).opCount = opPoss L S c ∧ peakG L (prune L S c) = peakPoss L S c := by
  induction c with
  | stop _ => intro L S _ _; exact ⟨rfl, rfl, rfl, rfl⟩
  | prep w c ih =>
    intro L S h hS
    obtain ⟨h1, h2, h3, h4⟩ := ih _ _ h.2 (possible_prep h.1 hS)
    simp only [prune, tofCount, tcount, opCount, peakG, tofPoss, tcountPoss, opPoss, peakPoss,
      h1, h2, h3, h4, and_self]
  | gate g c ih =>
    intro L S h hS
    obtain ⟨h1, h2, h3, h4⟩ := ih _ _ h.2 (possible_gate h.1 hS)
    simp only [prune, tofCount, tcount, opCount, peakG, tofPoss, tcountPoss, opPoss, peakPoss,
      h1, h2, h3, h4, and_self]
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L S h hS
    have hor := possible_meas h.1 hS
    unfold prune tofPoss tcountPoss opPoss peakPoss
    by_cases hp₀ : Possible (measS L w false S) <;> by_cases hp₁ : Possible (measS L w true S)
    · obtain ⟨h1, h2, h3, h4⟩ := ih₀ _ _ h.2.1 hp₀
      obtain ⟨k1, k2, k3, k4⟩ := ih₁ _ _ h.2.2 hp₁
      simp only [if_pos hp₀, if_pos hp₁]
      rw [← h1, ← h2, ← h3, ← h4, ← k1, ← k2, ← k3, ← k4]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih₀ _ _ h.2.1 hp₀
      simp only [if_pos hp₀, if_neg hp₁, Nat.max_zero]
      rw [← h1, ← h2, ← h3, ← h4]
      exact ⟨max_self _, max_self _, congrArg _ (max_self _), congrArg _ (max_self _)⟩
    · obtain ⟨k1, k2, k3, k4⟩ := ih₁ _ _ h.2.2 hp₁
      simp only [if_neg hp₀, if_pos hp₁, Nat.zero_max]
      rw [← k1, ← k2, ← k3, ← k4]
      exact ⟨max_self _, max_self _, congrArg _ (max_self _), congrArg _ (max_self _)⟩
    · exact absurd hor (by simp only [hp₀, hp₁, or_self, not_false_eq_true])
  | reset w c ih =>
    intro L S h hS
    obtain ⟨h1, h2, h3, h4⟩ := ih _ _ h.2 (possible_reset h.1 hS)
    simp only [prune, tofCount, tcount, opCount, peakG, tofPoss, tcountPoss, opPoss, peakPoss,
      h1, h2, h3, h4, and_self]
  | discard w c ih =>
    intro L S h hS
    obtain ⟨h1, h2, h3, h4⟩ := ih _ _ h.2 (possible_discard h.1 hS)
    simp only [prune, tofCount, tcount, opCount, peakG, tofPoss, tcountPoss, opPoss, peakPoss,
      h1, h2, h3, h4, and_self]

/-! ### The channel is unchanged -/

section Channel

variable {β : Type*} [Fintype β] {α γ δ : Type*} [Fintype γ] [Fintype δ]

/-- The channel with Kraus operators `K A`, for `K` in the list. -/
private noncomputable def chan (k : ℕ) (l : List (Matrix α γ ℂ)) (A : Matrix γ β ℂ)
    (X : Matrix (β × Fin k) (β × Fin k) ℂ) : Matrix (α × Fin k) (α × Fin k) ℂ :=
  (l.map fun K => conjRef k (K * A) X).sum

private lemma chan_map (k : ℕ) (l : List (Matrix α γ ℂ)) (M : Matrix γ δ ℂ) (A : Matrix δ β ℂ)
    (X : Matrix (β × Fin k) (β × Fin k) ℂ) :
    chan k (l.map fun K : Matrix α γ ℂ => K * M) A X = chan k l (M * A) X := by
  simp only [chan, List.map_map, Function.comp_def, Matrix.mul_assoc]

private lemma chan_append (k : ℕ) (l l' : List (Matrix α γ ℂ)) (A : Matrix γ β ℂ)
    (X : Matrix (β × Fin k) (β × Fin k) ℂ) :
    chan k (l ++ l') A X = chan k l A X + chan k l' A X := by
  simp only [chan, List.map_append, List.sum_append]

private lemma chan_zero (k : ℕ) (l : List (Matrix α γ ℂ))
    (X : Matrix (β × Fin k) (β × Fin k) ℂ) : chan k l (0 : Matrix γ β ℂ) X = 0 := by
  simp only [chan, Matrix.mul_zero, conjRef_zero]
  exact List.sum_eq_zero fun x hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    rfl

/-- The states `A x` lie in `S`. -/
private def Into (A : Matrix (Bits (Wr L)) β ℂ) (S : States L) : Prop := ∀ x, A *ᵥ x ∈ S

private lemma Into.mul {L' : Finset ℕ} {A : Matrix (Bits (Wr L)) β ℂ} {S : States L}
    (h : Into A S) (M : Matrix (Bits (Wr L')) (Bits (Wr L)) ℂ) {S' : States L'}
    (hS : (M *ᵥ ·) '' S ⊆ S') : Into (M * A) S' := fun x =>
  hS ⟨A *ᵥ x, h x, by simp only [Matrix.mulVec_mulVec]⟩

/-- If no state of `S` is nonzero, an operator into `S` vanishes. -/
private lemma Into.eq_zero {A : Matrix (Bits (Wr L)) β ℂ} {S : States L} (h : Into A S)
    (hS : ¬ Possible S) : A = 0 := by
  classical
  refine Matrix.ext fun i j => ?_
  have h1 : A *ᵥ Pi.single j 1 = 0 := by
    by_contra h0
    exact hS ⟨_, h _, h0⟩
  have h2 := congrFun h1 i
  rwa [Matrix.mulVec_single_one] at h2

/-- **Pruning does not change the channel** on states that lie in `S`: the Kraus operators that
are replaced vanish before and after. -/
private lemma chan_prune (k : ℕ) (X : Matrix (β × Fin k) (β × Fin k) ℂ) (c : DynCircGen24 n) :
    ∀ (L : Finset ℕ) (S : States L) (A : Matrix (Bits (Wr L)) β ℂ), Into A S →
      chan k (kraus L (prune L S c)) A X = chan k (kraus L c) A X := by
  induction c with
  | stop _ => intro L S A _; rfl
  | prep w c ih =>
    intro L S A hA
    simp only [prune, kraus, chan_map]
    exact ih _ _ _ (hA.mul _ subset_rfl)
  | gate g c ih =>
    intro L S A hA
    cases hg : gateLive24 L g with
    | none => simp only [prune, kraus, hg]
    | some g' =>
      simp only [prune, kraus, hg, chan_map]
      exact ih _ _ _ (hA.mul _ (by simp only [gateS, hg]; exact subset_rfl))
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L S A hA
    cases hu : liveG L w with
    | none => unfold prune; split_ifs <;> simp only [kraus, hu]
    | some u =>
      have hI : ∀ b, Into (Circ.proj u b * A) (measS L w b S) := fun b =>
        hA.mul _ (by simp only [measS, hu]; exact subset_rfl)
      unfold prune
      split_ifs with h₀ h₁ <;> simp only [kraus, hu, chan_append, chan_map]
      · rw [ih₀ _ _ _ (hI false), ih₁ _ _ _ (hI true)]
      · rw [ih₀ _ _ _ (hI false), (hI true).eq_zero h₁, chan_zero, chan_zero]
      · rw [ih₁ _ _ _ (hI true), (hI false).eq_zero h₀, chan_zero, chan_zero]
  | reset w c ih =>
    intro L S A hA
    cases hu : liveG L w with
    | none => simp only [prune, kraus, hu]
    | some u =>
      simp only [prune, kraus, hu, chan_append, chan_map]
      rw [ih _ _ _ (hA.mul _ (by simp only [resetS, hu]; exact Set.subset_union_left)),
        ih _ _ _ (hA.mul _ (by simp only [resetS, hu]; exact Set.subset_union_right))]
  | discard w c ih =>
    intro L S A hA
    simp only [prune, kraus, chan_append, chan_map]
    rw [ih _ (discardS L w S) _ (hA.mul _ Set.subset_union_left),
      ih _ (discardS L w S) _ (hA.mul _ Set.subset_union_right)]

end Channel

end DynCircGen24

namespace PaperCircuitGen24

open DynCircGen24

variable {N : ℕ} (p : PaperCircuitGen24 N)

/-- All input states, written on the qubits `0, …, n - 1`. -/
def inputs : States (Finset.range p.n) := Set.range (p.inEmb *ᵥ ·)

/-- **The Toffoli count of Section 2.1**: the maximum over all possible sequences of measurement
outcomes, that is, over those with nonzero probability for some input state. -/
noncomputable def tofPoss : ℕ := DynCircGen24.tofPoss (Finset.range p.n) p.inputs p.prog

/-- The number of non-Clifford gates, maximised over the possible measurement outcomes. -/
noncomputable def tcountPoss : ℕ := DynCircGen24.tcountPoss (Finset.range p.n) p.inputs p.prog

/-- **The gate count of Section 2.1**: the preparations of the input qubits that do not carry the
input, and the largest number of operations over the possible measurement outcomes. -/
noncomputable def gatePoss : ℕ :=
  (p.n - Nat.clog 2 N) + DynCircGen24.opPoss (Finset.range p.n) p.inputs p.prog

/-- **The width of Section 2.1**: the largest number of qubits in use at any one time, over the
possible measurement outcomes. -/
noncomputable def peakPoss : ℕ := DynCircGen24.peakPoss (Finset.range p.n) p.inputs p.prog

/-- The circuit with its impossible branches replaced. -/
noncomputable def prune : PaperCircuitGen24 N where
  n := p.n
  prog := DynCircGen24.prune (Finset.range p.n) p.inputs p.prog
  dim_le := p.dim_le

/-- The counts over the possible outcomes are at most the counts over all branches. -/
theorem poss_le : p.tofPoss ≤ p.tofCount ∧ p.tcountPoss ≤ p.tcount ∧ p.gatePoss ≤ p.gateCount ∧
    p.peakPoss ≤ p.peakWidth :=
  ⟨tofPoss_le _ _ _, tcountPoss_le _ _ _, Nat.add_le_add_left (opPoss_le _ _ _) _,
    peakPoss_le _ _ _⟩

lemma possible_inputs (hN : 0 < N) : Possible p.inputs := by
  refine ⟨_, ⟨Pi.single ⟨0, hN⟩ 1, rfl⟩, fun h => ?_⟩
  have h1 := congrFun h fun w => Nat.testBit 0 w.1
  simp only [Matrix.mulVec_single_one] at h1
  simp [inEmb, Matrix.col] at h1

/-- **The circuit with its impossible branches replaced implements the same channel**, also on
inputs entangled with a reference of any dimension `k`. -/
theorem prune_channel (k : ℕ) (X : Matrix (Fin N × Fin k) (Fin N × Fin k) ℂ) :
    (p.prune.kraus.map fun K => conjRef k K X).sum =
      (p.kraus.map fun K => conjRef k K X).sum := by
  have h := chan_prune k X p.prog _ p.inputs p.inEmb fun x => ⟨x, rfl⟩
  simp only [kraus, List.map_map]
  exact h

/-- The two circuits approximate the same unitaries with the same errors. -/
theorem prune_approximates_iff (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    p.prune.Approximates U ε ↔ p.Approximates U ε := by
  refine forall₃_congr fun k X _ => ?_
  exact iff_of_eq (congrArg (fun Y => TraceNormLE (Y - _) ε) (p.prune_channel k X))

/-- The counts of the circuit with its impossible branches replaced. -/
theorem prune_counts (hN : 0 < N) (hp : p.WF) :
    p.prune.tofCount = p.tofPoss ∧ p.prune.tcount = p.tcountPoss ∧
    p.prune.gateCount = p.gatePoss ∧ p.prune.peakWidth = p.peakPoss := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    DynCircGen24.prune_counts p.prog _ p.inputs hp (p.possible_inputs hN)
  exact ⟨h1, h2, congrArg _ h3, h4⟩

/-- **Impossible branches can be replaced.** For every circuit that respects the live discipline
there is one with the same number of input qubits and the same channel (`prune_channel`), elementary
or without Toffoli gates if the given one is, whose counts over all branches are the counts of the
given circuit over the possible measurement outcomes. -/
theorem prune_spec (hN : 0 < N) (hp : p.WF) :
    p.prune.n = p.n ∧ p.prune.WF ∧ (p.Elem → p.prune.Elem) ∧ (p.NoToffoli → p.prune.NoToffoli) ∧
    (∀ U ε, p.prune.Approximates U ε ↔ p.Approximates U ε) ∧
    p.prune.tofCount = p.tofPoss ∧ p.prune.tcount = p.tcountPoss ∧
    p.prune.gateCount = p.gatePoss ∧ p.prune.peakWidth = p.peakPoss :=
  ⟨rfl, DynCircGen24.prune_wf _ _ _ hp, prune_elem _ _ _, prune_noToffoli _ _ _,
    p.prune_approximates_iff, p.prune_counts hN hp⟩

/-- **The two conventions differ.** The program prepares a second qubit, measures it and applies
a Toffoli gate after outcome one. Its count over all branches is one, and its count over the
possible outcomes is zero. -/
theorem exists_tofPoss_lt : ∃ p : PaperCircuitGen24 2, p.WF ∧ p.Elem ∧ p.tofCount = 1 ∧
    p.tofPoss = 0 := by
  refine ⟨⟨1, .prep 1 (.meas 1 (.stop fun _ => 0)
    (.prep 2 (.gate (.base (.toffoli 0 1 2)) (.stop fun _ => 0)))), le_rfl⟩, ?_, ?_, rfl, ?_⟩
  · refine ⟨by decide, by decide, ⟨fun i j _ => Subsingleton.elim i j, by decide⟩, by decide, ?_,
      ⟨fun i j _ => Subsingleton.elim i j, by decide⟩⟩
    simp [gateLive24, DynCircGen.gateLiveG, DynCircGen.liveG]
  · exact ⟨trivial, by simp [Gate24.Elem, Gate.Elem], trivial⟩
  · simp only [tofPoss, DynCircGen24.tofPoss, if_neg (not_possible_meas_prep _ _ _), ite_self,
      max_self]

end PaperCircuitGen24

end Graded.GenModel
