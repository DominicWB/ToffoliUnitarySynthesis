import GradedSynthesis.Lower.TofLower

/-!
# The width lower bound `W² + W T ≥ c N² ℓ`

Relabel the wires of a circuit of width at most `W` into `Fin W` and cut each record into at most
`T / W + 1` segments with at most `W` Toffoli gates each (`exists_segments`). Applied to the Choi
input with all `W` wires as reference, each segment is a contraction of a path-sum state on at
most `2W + 7W` wires, so its operator is a scalar times the operator of a segment description
(`exists_segDesc`), and `|SegDesc W| ≤ 2^{415 W²}`. The scalars of the segments multiply, so a
compressed branch is a scalar times the value of a list of segment descriptions together with the
number of data wires and the refined outcome (`exists_wdesc`). The volume bound then gives
`N² ℓ / 2^{27} ≤ W² + W T` (`width_main`).
-/

open Finset

namespace Graded

namespace Lower

/-! ### Cutting a record into segments -/

/-- A prefix of prescribed weight, for weights at most one. -/
lemma exists_prefix_weight {α : Type*} (f : α → ℕ) (hf : ∀ a, f a ≤ 1) :
    ∀ (p : List α) (k : ℕ), k ≤ (p.map f).sum → ∃ i, ((p.take i).map f).sum = k := by
  intro p
  induction p with
  | nil =>
    intro k hk
    simp only [List.map_nil, List.sum_nil, Nat.le_zero] at hk
    exact ⟨0, by simp [hk]⟩
  | cons a p ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨0, by simp⟩
    simp only [List.map_cons, List.sum_cons] at hk
    rcases Nat.eq_zero_or_pos (f a) with ha | ha
    · obtain ⟨i, hi⟩ := ih k (by omega)
      refine ⟨i + 1, ?_⟩
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, ha, hi, zero_add]
    · have ha1 : f a = 1 := le_antisymm (hf a) ha
      obtain ⟨i, hi⟩ := ih (k - 1) (by omega)
      refine ⟨i + 1, ?_⟩
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, ha1, hi]
      omega

/-- **Segments of weight at most `W`**: at most `w / W + 1` of them for total weight `w`. -/
lemma exists_segments {α : Type*} (f : α → ℕ) (hf : ∀ a, f a ≤ 1) (W : ℕ) (hW : 1 ≤ W)
    (p : List α) : ∃ L : List (List α), L.flatten = p ∧ (∀ q ∈ L, (q.map f).sum ≤ W) ∧
      L.length ≤ (p.map f).sum / W + 1 := by
  suffices h : ∀ n (p : List α), (p.map f).sum = n → ∃ L : List (List α), L.flatten = p ∧
      (∀ q ∈ L, (q.map f).sum ≤ W) ∧ L.length ≤ n / W + 1 from h _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    by_cases hnW : n ≤ W
    · exact ⟨[p], by simp, fun q hq => by
        rw [List.mem_singleton] at hq; rw [hq, hp]; exact hnW, by simp⟩
    push Not at hnW
    obtain ⟨i, hi⟩ := exists_prefix_weight f hf p W (by omega)
    have hsplit : (p.map f).sum = ((p.take i).map f).sum + ((p.drop i).map f).sum := by
      rw [← List.sum_append, ← List.map_append, List.take_append_drop]
    obtain ⟨L, hL1, hL2, hL3⟩ := ih (n - W) (by omega) (p.drop i) (by omega)
    refine ⟨p.take i :: L, by rw [List.flatten_cons, hL1, List.take_append_drop], ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · omega
      · exact hL2 q hq
    · have e : (n - W) / W + 1 = n / W := by
        rw [← Nat.add_div_right _ (by omega : 0 < W), Nat.sub_add_cancel hnW.le]
      simp only [List.length_cons]
      omega

/-! ### Segment descriptions -/

/-- **Descriptions of one segment**: the number `t ≤ 7W` of copy wires, a code of a path-sum state
on `2W + t` wires, and the signs of the phases. -/
abbrev SegDesc (W : ℕ) := Σ t : Fin (7 * W + 1), Code (Fin W ⊕ (Fin W ⊕ Fin t)) × (Fin t → Bool)

instance (W : ℕ) : Fintype (SegDesc W) :=
  inferInstanceAs (Fintype (Σ t : Fin (7 * W + 1), Code (Fin W ⊕ (Fin W ⊕ Fin t)) ×
    (Fin t → Bool)))

/-- The operator of a segment description. -/
noncomputable def segMat {W : ℕ} (d : SegDesc W) : Op (Fin W) :=
  Matrix.of fun y y' => ∑ m : Bits (Fin d.1), zphase d.2.2 m *
    decode d.2.1 (Sum.elim y (Sum.elim y' m))

/-- The operator of a list of segment descriptions, the first segment rightmost. -/
noncomputable def listMat {W : ℕ} : List (SegDesc W) → Op (Fin W)
  | [] => 1
  | d :: ds => listMat ds * segMat d

lemma embK_self {W : ℕ} (r : Bits (Fin W)) : (embK r : Bits (Fin W)) = r := by
  funext w; simp [embK, w.2]

/-- **Every segment has a description**, up to a scalar. -/
theorem exists_segDesc {W : ℕ} (q : List (Step (Fin W))) (hq : ∀ s ∈ q, s.Elem)
    (htof : (q.map Step.tof).sum ≤ W) : ∃ (sd : SegDesc W) (c : ℂ), evalPath q = c • segMat sd := by
  obtain ⟨τ, _, _, σ, Ψ, hcard, hΨ, hrel⟩ := core_elem q hq (choiIn W W) (isPS_choiIn W W)
  obtain ⟨σ', Ψ', hΨ', htr⟩ := transport_fin (κ₁ := Fin W) (κ₂ := Fin W) Ψ hΨ σ
  obtain ⟨d, c, hd, -⟩ := hΨ'.exists_code
  have ht : Fintype.card τ < 7 * W + 1 := by omega
  refine ⟨⟨⟨Fintype.card τ, ht⟩, d, σ'⟩, c, ?_⟩
  ext y y'
  rw [Matrix.smul_apply, smul_eq_mul, segMat, Matrix.of_apply]
  have h1 : evalPath q y y' = actL (evalPath q) (choiIn W W) (Sum.elim y y') := by
    rw [actL_choiIn, embK_self]
  rw [h1, hrel]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [htr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hd]
  ring

/-- **Composition of segments.** -/
theorem exists_listMat {W : ℕ} : ∀ (L : List (List (Step (Fin W)))),
    (∀ q ∈ L, ∀ s ∈ q, s.Elem) → (∀ q ∈ L, (q.map Step.tof).sum ≤ W) →
    ∃ (ds : List (SegDesc W)) (c : ℂ), ds.length = L.length ∧
      evalPath L.flatten = c • listMat ds
  | [], _, _ => ⟨[], 1, rfl, by simp [evalPath, listMat]⟩
  | q :: L, h1, h2 => by
    obtain ⟨sd, c₁, hq⟩ := exists_segDesc q (h1 q List.mem_cons_self) (h2 q List.mem_cons_self)
    obtain ⟨ds, c₂, hlen, hL⟩ := exists_listMat L
      (fun q' hq' => h1 q' (List.mem_cons_of_mem _ hq'))
      (fun q' hq' => h2 q' (List.mem_cons_of_mem _ hq'))
    refine ⟨sd :: ds, c₂ * c₁, by simp [hlen], ?_⟩
    rw [List.flatten_cons, evalPath_append, hL, hq, listMat, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]

/-! ### Descriptions of compressed branches -/

/-- **Descriptions of compressed branches** of circuits on at most `W` wires with at most `T`
Toffoli gates per record: the number of data wires, the refined outcome on `Fin W`, and at most
`T / W + 1` segment descriptions. -/
abbrev WDesc (W T : ℕ) := Fin (W + 1) × (Fin W → Bool) × BList (SegDesc W) (T / W + 1)

/-- The compressed matrix of a description. -/
noncomputable def WDesc.eval (N : ℕ) {W T : ℕ} (d : WDesc W T) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun x j => listMat d.2.2.toList (outBits W d.1 d.2.1 x) (inBitsW W d.1 j)

/-- **Every compressed branch has a description**, up to a scalar. -/
theorem exists_wdesc {N : ℕ} (a : AdaptiveCircuit N) (hElem : a.circ.Elem) {W T : ℕ}
    (hW : Circuit.nW a ≤ W) (hW1 : 1 ≤ W) (hT : a.circ.tofCount ≤ T)
    (i : Fin a.circ.recs.length) (v : Bits (a.A ⊕ a.T)) :
    ∃ (d : WDesc W T) (c : ℂ), compressK (a.branch i v) = c • d.eval N := by
  set p := (Circuit.pathOf a i).map (Step.map (Circuit.wireEmb a W hW))
  have hp : ∀ s ∈ p, s.Elem := by
    intro s hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
    exact (elem_of_mem_cpaths hElem _ (Circuit.pathOf_mem a i) s₀ hs₀).map
      (Circuit.wireEmb_injective a W hW)
  have htof : (p.map Step.tof).sum ≤ T := by
    have : p.map Step.tof = (Circuit.pathOf a i).map Step.tof := by
      simp only [p, List.map_map]
      congr 1
      funext s
      exact Step.tof_map _ s
    rw [this]
    exact (tof_le_tofCount a.circ _ (Circuit.pathOf_mem a i)).trans hT
  have hf : ∀ s : Step (Fin W), s.tof ≤ 1 := by
    intro s
    cases s with
    | gate g => exact Gate.tof_le_one g
    | meas _ _ => exact Nat.zero_le 1
  obtain ⟨L, hflat, hseg, hlen⟩ := exists_segments Step.tof hf W hW1 p
  have hLe : ∀ q ∈ L, ∀ s ∈ q, s.Elem := fun q hq s hs =>
    hp s (by rw [← hflat]; exact List.mem_flatten.2 ⟨q, hq, hs⟩)
  obtain ⟨ds, c, hds, hev⟩ := exists_listMat L hLe hseg
  have hdlen : ds.length ≤ T / W + 1 := by
    rw [hds]
    exact hlen.trans (Nat.add_le_add_right (Nat.div_le_div_right htof) 1)
  obtain ⟨l, hl⟩ := BList.exists_of_length_le ds hdlen
  have hn : a.n < W + 1 := by unfold Circuit.nW at hW; omega
  refine ⟨(⟨a.n, hn⟩, Circuit.outV a W hW v, l), c, ?_⟩
  rw [Circuit.compressK_branch_eq a W hW i v]
  ext x j
  rw [evalD, Matrix.of_apply, Matrix.smul_apply, WDesc.eval, Matrix.of_apply, hl]
  show evalPath p _ _ = _
  rw [← hflat, hev, Matrix.smul_apply]

/-! ### Counting -/

theorem card_segDesc_le (W : ℕ) (hW : 1 ≤ W) : Fintype.card (SegDesc W) ≤ 2 ^ (415 * W ^ 2) := by
  rw [Fintype.card_sigma]
  have hterm : ∀ t : Fin (7 * W + 1), Fintype.card (Code (Fin W ⊕ (Fin W ⊕ Fin t)) ×
      (Fin t → Bool)) ≤ 2 ^ (4 * (9 * W + 1) ^ 2) * 2 ^ (7 * W) := by
    intro t
    have ht : (t : ℕ) ≤ 7 * W := by have := t.2; omega
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    refine Nat.mul_le_mul ((card_code_le _).trans (Nat.pow_le_pow_right (by norm_num) ?_))
      (Nat.pow_le_pow_right (by norm_num) ht)
    simp only [Fintype.card_sum, Fintype.card_fin]
    have : W + (W + (t : ℕ)) + 1 ≤ 9 * W + 1 := by omega
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left this 2)
  calc ∑ t : Fin (7 * W + 1), Fintype.card (Code (Fin W ⊕ (Fin W ⊕ Fin t)) × (Fin t → Bool))
      ≤ ∑ _t : Fin (7 * W + 1), 2 ^ (4 * (9 * W + 1) ^ 2) * 2 ^ (7 * W) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = (7 * W + 1) * (2 ^ (4 * (9 * W + 1) ^ 2) * 2 ^ (7 * W)) := by simp
    _ ≤ 2 ^ (7 * W + 1) * (2 ^ (4 * (9 * W + 1) ^ 2) * 2 ^ (7 * W)) :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
    _ = 2 ^ (4 * (9 * W + 1) ^ 2 + 14 * W + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ (415 * W ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

lemma card_wdesc_aux (W S T : ℕ) (hW : 1 ≤ W) (hWS : W * S ≤ T + W) (hST : S ≤ T + 1) :
    (W + 1) * 2 ^ W * Fintype.card (BList (SegDesc W) S) ≤ 2 ^ (418 * (W ^ 2 + W * T)) := by
  have hseg : 1 ≤ Fintype.card (SegDesc W) := Fintype.card_pos_iff.2
    ⟨⟨⟨0, by omega⟩, ⟨⟨0, by omega⟩, (fun _ => 0, fun _ _ => 0)⟩, fun i => i.elim0⟩⟩
  have hB := BList.card_le (α := SegDesc W) (G := S) hseg
  have h1 : W + 1 ≤ 2 ^ W := Nat.lt_two_pow_self
  have h2 : S + 1 ≤ 2 ^ S := Nat.lt_two_pow_self
  have h3 : Fintype.card (SegDesc W) ^ S ≤ 2 ^ (415 * W ^ 2 * S) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (card_segDesc_le W hW) S
  have hexp : W + W + S + 415 * W ^ 2 * S ≤ 418 * (W ^ 2 + W * T) := by
    have e1 : 415 * W ^ 2 * S = 415 * W * (W * S) := by ring
    have e2 : 415 * W * (W * S) ≤ 415 * W * (T + W) := Nat.mul_le_mul_left _ hWS
    have e4 : T ≤ W * T := Nat.le_mul_of_pos_left T hW
    have e5 : W ≤ W ^ 2 := by nlinarith
    nlinarith
  calc (W + 1) * 2 ^ W * Fintype.card (BList (SegDesc W) S)
      ≤ 2 ^ W * 2 ^ W * ((S + 1) * Fintype.card (SegDesc W) ^ S) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) hB
    _ ≤ 2 ^ W * 2 ^ W * (2 ^ S * 2 ^ (415 * W ^ 2 * S)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3)
    _ = 2 ^ (W + W + S + 415 * W ^ 2 * S) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (418 * (W ^ 2 + W * T)) := Nat.pow_le_pow_right (by norm_num) hexp

/-- **The number of descriptions**: at most `2^{418 (W² + W T)}`. -/
theorem card_wdesc_le (W T : ℕ) (hW : 1 ≤ W) :
    Fintype.card (WDesc W T) ≤ 2 ^ (418 * (W ^ 2 + W * T)) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← mul_assoc]
  refine card_wdesc_aux W (T / W + 1) T hW ?_ ?_
  · have := Nat.mul_div_le T W
    rw [mul_add, mul_one]
    omega
  · have := Nat.div_le_self T W
    omega

/-- **The width lower bound**: `N² ℓ / 2^{27} ≤ W² + W T`. -/
theorem width_main {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε) (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε)
    (W T : ℕ) (hW1 : 1 ≤ W) (hW : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, Circuit.nW (F U) ≤ W)
    (hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tofCount ≤ T) :
    (N : ℝ) ^ 2 * ell ε / 2 ^ 27 ≤ (W : ℝ) ^ 2 + W * T := by
  have hvol := volume_of_desc hN hε0 hε1 hL (WDesc.eval (W := W) (T := T) N) fun U hU => by
    obtain ⟨hElem, hApprox⟩ := hF U hU
    obtain ⟨i, v, hK0, hK⟩ := exists_serving_branch (by omega) (by linarith) (F U) hU hApprox
    obtain ⟨d, c, hd⟩ := exists_wdesc (F U) hElem (hW U hU) hW1 (hT U hU) i v
    have hc : c ≠ 0 := by
      intro h0; apply hK0; rw [hd, h0, zero_smul]
    refine ⟨d, fun h0 => hK0 (by rw [hd, h0, smul_zero]), ?_⟩
    have e : d.eval N = c⁻¹ • compressK ((F U).branch i v) := by
      rw [hd, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [e]
    exact serves_smul hK c⁻¹
  have hcard : (Fintype.card (WDesc W T) : ℝ) ≤ (2 : ℝ) ^ ((418 * (W ^ 2 + W * T) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast card_wdesc_le W T hW1
  have hexp := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 (hvol.trans hcard)
  push_cast at hexp
  rw [div_le_iff₀ (by norm_num)]
  have h0 : (0 : ℝ) ≤ (W : ℝ) ^ 2 + W * T := by positivity
  nlinarith

end Lower

end Graded
