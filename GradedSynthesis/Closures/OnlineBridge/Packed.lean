import GradedSynthesis.Closures.OnlineBridge.Instruction

/-! A fixed packed matrix with both instruction words realized. The X-word proof
is adapted from the fixed-router construction in JointPrep to its abstract layout. -/
open Matrix
set_option synthInstance.maxSize 4096
namespace Graded.Supply.JointPrep.Instruction
open Parity Bank Circ
variable {Lξ M q L w R : ℕ} {CW CI : Type} [Fintype CW] [DecidableEq CW]
  [Fintype CI] [DecidableEq CI]
variable (hw : 0 < w) (grpOf : Bits (Fin Lξ) → Fin M)
  (posOf : Bits (Fin Lξ) → Fin q × Fin q) (m : Fin M → Fin (nEv q L) → Fin R × Fin R)

theorem parity_word :
    ∃ ld : List (Gate (JPWAbs Lξ q L w R CW CI)), ValidParLoaderAbs posOf ld := by
  let W := jpWAbs Lξ q L w R CW CI
  let lab := labAbs Lξ q L w R CW CI
  have hi : Function.Injective W.pI := by
    intro i j e
    simpa [W, jpWAbs, Wires.pI] using e
  have hd : ∀ i j, lab i ≠ W.pI j := by
    simp [lab, labAbs, W, jpWAbs, Wires.lab, Wires.pI]
  let f := fun (p : Fin q × Fin q) ξ => decide (p = posOf ξ)
  have hx : ∀ j, (∃ k, k ≠ j) ∨ ∃ b, ∀ ξ, f j ξ = b := by
    intro j
    by_cases h : ∃ k, k ≠ j
    · exact Or.inl h
    push Not at h
    exact Or.inr ⟨true, fun ξ => decide_eq_true (h (posOf ξ)).symm⟩
  obtain ⟨ld, h, e⟩ := word lab W.pI hi hd f hx
  exact ⟨ld, fun g hg => (h g hg).1, fun g hg => (h g hg).2.1,
    fun g hg => (h g hg).2.2.1, fun g hg => (h g hg).2.2.2, e⟩

noncomputable def fixedWord
    (G₀ : Fin M → Fin q × Fin q → Fin L → Matrix (Fin w) (Fin w) (ZMod 2))
    (m : Fin M → Fin (nEv q L) → Fin R × Fin R)
    (s : Bits (Fin (R * w + R * w))) : List (Gate (JPWAbs Lξ q L w R CW CI)) :=
  let Q₀ : Matrix (Fin (R * w + R * w)) (Fin (R * w + R * w)) (ZMod 2) :=
    blockQ (jpFhat hw (fun (_ : Bits (Fin 0)) => G₀) m Fin.elim0)
  let mask := matVecBits (Q₀ + Q₀ᵀ) s
  let bit := decide (zquad Q₀ s = 1)
  ((List.finRange (R * w + R * w)).filter fun i => mask i).map
      (fun i => Gate.x (cMaskAbs Lξ q L w R CW CI i)) ++
    if bit then [Gate.x (cBitAbs Lξ q L w R CW CI)] else []

lemma fixedWord_valid
    (G₀ : Fin M → Fin q × Fin q → Fin L → Matrix (Fin w) (Fin w) (ZMod 2)) :
    ValidCorrLoaderAbs (CopyWork := CW) (CopyInstr := CI) (Lξ := Lξ) (Lx := 0) hw (fun _ => Fin.elim0) (fun _ => G₀) m
      (fixedWord (Lξ := Lξ) (CW := CW) (CI := CI) hw G₀ m) := by
  set Q₀ := blockQ (jpFhat hw (fun (_ : Bits (Fin 0)) => G₀) m Fin.elim0) with hQ₀
  refine ⟨fun s g hg => ?_, fun s g hg => ?_, fun s g hg v hv => ?_, fun s z hM hB => ?_⟩
  · simp only [fixedWord, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨_, _, rfl⟩ | h2
    · trivial
    · split_ifs at h2 <;> simp at h2; subst h2; trivial
  · simp only [fixedWord, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨_, _, rfl⟩ | h2
    · trivial
    · split_ifs at h2 <;> simp at h2; subst h2; trivial
  · simp only [fixedWord, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨i, -, rfl⟩ | h2
    · simp only [Gate.targets, List.mem_singleton] at hv; exact Or.inl ⟨i, hv.symm⟩
    · split_ifs at h2
      · simp only [List.mem_singleton] at h2; subst h2
        simp only [Gate.targets, List.mem_singleton] at hv; exact Or.inr hv.symm
      · simp at h2
  · have hstep : ∀ (l : List (Fin (R * w + R * w))), l.Nodup →
        ∀ (y : Bits (JPWAbs Lξ q L w R CW CI)) (v : JPWAbs Lξ q L w R CW CI),
        listFn (l.map fun i => Gate.x (cMaskAbs Lξ q L w R CW CI i)) y v =
          if ∃ i ∈ l, cMaskAbs Lξ q L w R CW CI i = v then !y v else y v := by
      intro l
      induction l with
      | nil => intro _ y v; simp
      | cons i l ih =>
        intro hnd y v
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, listFn_cons, Function.comp_apply, ih hnd.2]
        have hxi : (Gate.x (cMaskAbs Lξ q L w R CW CI i)).fn y =
            Function.update y (cMaskAbs Lξ q L w R CW CI i) (!y (cMaskAbs Lξ q L w R CW CI i)) := rfl
        rw [hxi]
        by_cases hv : cMaskAbs Lξ q L w R CW CI i = v
        · subst hv
          have hnot : ¬∃ j ∈ l, cMaskAbs Lξ q L w R CW CI j = cMaskAbs Lξ q L w R CW CI i := by
            rintro ⟨j, hj, hji⟩
            have : j = i := by simpa [cMaskAbs] using hji
            exact hnd.1 (this ▸ hj)
          rw [if_neg hnot, Function.update_self, if_pos ⟨i, List.mem_cons_self, rfl⟩]
        · rw [Function.update_of_ne (Ne.symm hv)]
          congr 1
          apply propext
          constructor
          · rintro ⟨j, hj, hjv⟩; exact ⟨j, List.mem_cons_of_mem _ hj, hjv⟩
          · rintro ⟨j, hj, hjv⟩
            rcases List.mem_cons.1 hj with rfl | hj'
            · exact absurd hjv hv
            · exact ⟨j, hj', hjv⟩
    have hnd : ((List.finRange (R * w + R * w)).filter fun i => matVecBits (Q₀ + Q₀ᵀ) s i).Nodup :=
      (List.nodup_finRange _).filter _
    set z₁ := listFn (((List.finRange (R * w + R * w)).filter fun i => matVecBits (Q₀ + Q₀ᵀ) s i).map
        fun i => Gate.x (cMaskAbs Lξ q L w R CW CI i)) z with hz₁
    have hz₁_m : ∀ i, z₁ (cMaskAbs Lξ q L w R CW CI i) = matVecBits (Q₀ + Q₀ᵀ) s i := by
      intro i
      rw [hz₁, hstep _ hnd z]
      by_cases hm : matVecBits (Q₀ + Q₀ᵀ) s i = true
      · rw [if_pos ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, hm⟩, rfl⟩, hM i, hm]; rfl
      · have hnot : ¬∃ j ∈ (List.finRange (R * w + R * w)).filter (fun i => matVecBits (Q₀ + Q₀ᵀ) s i),
            cMaskAbs Lξ q L w R CW CI j = cMaskAbs Lξ q L w R CW CI i := by
          rintro ⟨j, hj, hji⟩
          have : j = i := by simpa [cMaskAbs] using hji
          subst this
          exact hm (List.mem_filter.1 hj).2
        rw [if_neg hnot, hM i]
        exact (Bool.eq_false_iff.2 hm).symm
    have hz₁_b : z₁ (cBitAbs Lξ q L w R CW CI) = false := by
      rw [hz₁, hstep _ hnd z, if_neg (by rintro ⟨_, _, h⟩; simp [cMaskAbs, cBitAbs] at h), hB]
    have hjpQ : ∀ ξ, jpQ hw (fun _ : Bits (Fin Lξ) => Fin.elim0) (fun _ => G₀) m ξ = Q₀ :=
      fun _ => rfl
    have hfc : fixedWord (Lξ := Lξ) (CW := CW) (CI := CI) hw G₀ m s =
        (((List.finRange (R * w + R * w)).filter fun i => matVecBits (Q₀ + Q₀ᵀ) s i).map
          fun i => Gate.x (cMaskAbs Lξ q L w R CW CI i)) ++
        if decide (zquad Q₀ s = 1) then [Gate.x (cBitAbs Lξ q L w R CW CI)] else [] := rfl
    constructor
    · funext i
      rw [hfc, listFn_append]
      dsimp only [Function.comp_apply]
      rw [← hz₁, corrMask, hjpQ]
      split_ifs with hb
      · simp only [listFn_cons, listFn_nil, Function.comp_apply, id, Gate.fn, xFun,
          Function.update_of_ne (show cMaskAbs Lξ q L w R CW CI i ≠ cBitAbs Lξ q L w R CW CI by
            simp [cMaskAbs, cBitAbs])]
        exact hz₁_m i
      · simp only [listFn_nil, id]
        exact hz₁_m i
    · rw [hfc, listFn_append]
      dsimp only [Function.comp_apply]
      rw [← hz₁, corrBit, hjpQ]
      split_ifs with hb
      · simp only [listFn_cons, listFn_nil, Function.comp_apply, id, Gate.fn, xFun,
          Function.update_self, hz₁_b, hb]; rfl
      · simp only [listFn_nil, id, hz₁_b]
        exact (Bool.eq_false_iff.2 hb).symm


set_option maxHeartbeats 900000 in
/-- **Proposition 6.3 for one packed matrix**, with the parity word and the correction word
constructed. The contract `spec` takes a copying and an erasing circuit without `T` and `T†` gates,
the copying circuit using only the wires `CopyWire`. Beyond this it asks only for their action on
clean basis states: their gates need not be classical, and they may contain measurements.

Every record applies the map of the proposition with an amplitude in `spec.weights (R*w)`: the
amplitude `2^{-R w}` of the consumption times the amplitude with which erasing after copying
returns its input. The squares of these amplitudes sum to one. If `spec.amps = [[1]]`, as for
measurement-free circuits that undo each other exactly, the amplitudes are `teleWeights (R*w)`,
that is `2^{-R w}` for every record. -/
theorem packed_fixed
    (G₀ : Fin M → Fin q × Fin q → Fin L → Matrix (Fin w) (Fin w) (ZMod 2))
    (hM : 0 < M) (hq : 0 < q) (hL : 0 < L) (hm : IsBank m)
    (spec : CopyEraseSpec (w := w) (CopyWork := CW) (CopyInstr := CI) grpOf m)
    {ct co ca ci : ℕ}
    (ht : spec.copyC.tofCount + spec.eraseC.tofCount ≤ 2 * (ct * (R*w)))
    (ho : spec.copyC.opCount + spec.eraseC.opCount ≤ 2 * (co * (R*w)))
    (ha : Fintype.card CW ≤ ca * (R*w))
    (hi : Fintype.card CI ≤ ci * (R*w)) :
    let Fhat := jpFhat hw (fun (_ : Bits (Fin 0)) => G₀) m Fin.elim0
    ∃ ld : List (Gate (JPWAbs Lξ q L w R CW CI)), ValidParLoaderAbs posOf ld ∧
      let c := Circ.legal (jpCircAbs spec ld (fixedWord hw G₀ m))
      c.Elem ∧
      c.tofCount ≤ (12 + 2*ct) * (R*w) +
        2 * ((ld.map Gate.tof).sum + (spec.ldCopy.map Gate.tof).sum) ∧
      c.opCount ≤ (135 + 6*co) * (R*w) + 6 * (ld.length + spec.ldCopy.length) ∧
      auxQubitsAbs q L w R CW CI ≤ (10 + ca + ci) * (R*w) ∧
      instrBitsAbs q w R CI ≤ (4 + ci) * (R*w) ∧
      (∀ γ ∈ teleWeights (R*w), γ = (1/2 : ℝ) ^ (R*w)) ∧
      (∀ γ ∈ spec.weights (R*w), ∃ g ∈ spec.amps.flatten, γ = g * (1/2 : ℝ) ^ (R*w)) ∧
      ((spec.weights (R*w)).map (· ^ 2)).sum = 1 ∧
      (spec.amps = [[1]] → spec.weights (R*w) = teleWeights (R*w)) ∧
      ∀ {K : Type} [Fintype K] [DecidableEq K]
        (E : Matrix (Bits (JPWAbs Lξ q L w R CW CI)) K ℂ),
        (∀ z k, E z k ≠ 0 → z ∘ parAbs Lξ q L w R CW CI = bzero ∧ CleanAuxAbs z) →
        let result := outPhaseStatesAbs (fun _ => Fin.elim0) grpOf posOf (fun _ => G₀) R CW CI * E
        RecordsAre c (selQ (labAbs Lξ q L w R CW CI) (parAbs Lξ q L w R CW CI)
          (fun _ => blockQ Fhat) * listOp (hReg (parAbs Lξ q L w R CW CI)) * E)
          result 1 (spec.weights (R*w)) ∧
        (∀ z k, result z k ≠ 0 → z ∘ parAbs Lξ q L w R CW CI = bzero ∧ CleanAuxAbs z) := by
  have h1R : 1 ≤ R := by
    have hhR : nEv q L ≤ R := h_le_R_of_isBank hm hM
    have : 1 ≤ nEv q L := by unfold nEv; nlinarith
    omega
  have h1_le_Rw : 1 ≤ R * w := le_trans h1R (Nat.le_mul_of_pos_right R hw)
  have hBc : ∀ s, (fixedWord (Lξ := Lξ) (CW := CW) (CI := CI) hw G₀ m s).length ≤ R * w + R * w + 1 := by
    intro s
    unfold fixedWord
    rw [List.length_append, List.length_map]
    have h1 := List.length_filter_le
      (fun i => matVecBits (blockQ (jpFhat hw (fun _ : Bits (Fin 0) => G₀) m Fin.elim0) +
        (blockQ (jpFhat hw (fun _ : Bits (Fin 0) => G₀) m Fin.elim0))ᵀ) s i)
      (List.finRange (R * w + R * w))
    rw [List.length_finRange] at h1
    split_ifs <;> simp <;> omega
  have hTc : ∀ s, ((fixedWord (Lξ := Lξ) (CW := CW) (CI := CI) hw G₀ m s).map Gate.tof).sum ≤ 0 := by
    intro s
    rw [Nat.le_zero]
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
    simp only [fixedWord, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨_, _, rfl⟩ | h2
    · rfl
    · split_ifs at h2 <;> simp at h2; subst h2; rfl

  obtain ⟨ld, hp⟩ := parity_word (L := L) (w := w) (R := R) (CW := CW) (CI := CI) posOf
  have valid := fixedWord_valid (Lξ := Lξ) (CW := CW) (CI := CI) hw m G₀
  let E₀ : Matrix (Bits (JPWAbs Lξ q L w R CW CI)) Unit ℂ := 0
  have h0 : ∀ z k, E₀ z k ≠ 0 → z ∘ parAbs Lξ q L w R CW CI = bzero ∧ CleanAuxAbs z := by
    simp [E₀]
  have res := prop53_joint_preparation_abstract hw (fun _ : Bits (Fin Lξ) => Fin.elim0)
    grpOf posOf (fun _ => G₀) m hM hq hL hm spec ht ho ha hi hp valid hBc hTc h0
  obtain ⟨_, _, _, hel, htof, hop, haux, hin⟩ := res
  refine ⟨ld, hp, hel, ?_, ?_, haux, hin, fun γ hγ => mem_teleWeights hγ,
    fun γ hγ => spec.mem_weights hγ, spec.sum_sq_weights _,
    fun h => spec.weights_eq_teleWeights h _, ?_⟩
  · simpa using htof
  · have heq : (135 + 6*co)*(R*w) = (117 + 6*co)*(R*w) + 18*(R*w) := by ring
    rw [heq]
    omega
  · intro K _ _ E hE
    have h := prop53_joint_preparation_abstract hw (fun _ : Bits (Fin Lξ) => Fin.elim0)
      grpOf posOf (fun _ => G₀) m hM hq hL hm spec ht ho ha hi hp valid hBc hTc hE
    exact ⟨h.2.1, h.2.2.1⟩

end Graded.Supply.JointPrep.Instruction
