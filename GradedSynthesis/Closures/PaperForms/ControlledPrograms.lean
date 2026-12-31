import GradedSynthesis.Closures.PaperForms.CallCosts

/-!
# Controlled operations and adjoints (Lemma 7.1)

Lemma 7.1 with all its clauses for one circuit. For `d = 2^l`, `l ≥ 4095`, and every depth
`ℓ ≤ k`:

* `widthsAt l ℓ`: the ordered list `𝓛_ℓ` of the widths of the phase states consumed, with the
  recursion of Appendix D (`widthsAt_last` for `ℓ = k`, `widthsAt_of_lt` for `ℓ < k`); its entries
  add up to `Σ_{j ≥ ℓ} 3 (E_j / E_ℓ) L_j w_j`, stated for `ℓ = 0` in `widthsAt_zero_sum`;
* `controlled_operations`: the circuit that uses the product of the `3 L_ℓ` phase states in the
  order of the forward circuit to implement `V_x`, `V_x†` or the identity, with the same factor
  `∏ 2^{-w'_j}` on every measurement record, the list `widthsAt l ℓ` determined by the circuit,
  `3 s_ℓ` placed calls, each of which satisfies the contract of a call together with all its
  smaller calls, clean temporary qubits, untouched states set aside for later calls, and the bounds
  on the controlled swaps and on the other local gates. The circuit is the recursive circuit of the
  construction itself (`IsConstructedTop`, `IsConstructed`), and the bounds are proved for it.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded.Paper.ControlledPrograms

open Level Level.Controls Level.Pub Prog Round Depth Supply Bank Colour SingleProgram

/-- **The ordered list `𝓛_ℓ`** of the widths of the phase states consumed by one call at depth `ℓ`
of the recursion for dimension `2^l`, including all its smaller calls. It depends only on `l` and
`ℓ`. -/
noncomputable def widthsAt (l ℓ : ℕ) : List ℕ := widthList (plan l) (kk l - ℓ)

/-- A call at depth `ℓ` makes `3 s_ℓ` smaller calls. -/
lemma callCount_eq (l ℓ : ℕ) (hℓ : ℓ ≤ kk l) : callCount l (kk l - ℓ) = 3 * 2 ^ fc l ℓ := by
  show 3 * 2 ^ fc l (kk l - (kk l - ℓ)) = _
  rw [Nat.sub_sub_self hℓ]

/-- **The list at depth `k`**: `𝓛_k = (w_k, w_k)^{× 3 s_k}`. -/
theorem widthsAt_last {l : ℕ} (hl : 4095 ≤ l) :
    widthsAt l (kk l) =
      (List.replicate (3 * 2 ^ fc l (kk l)) [ww l (kk l), ww l (kk l)]).flatten := by
  unfold widthsAt widthList
  rw [callCount_eq l _ le_rfl, Nat.sub_self, childWidthList, plan_wid hl (Nat.zero_le _),
    Nat.sub_zero]

/-- **The list at depth `ℓ < k`**: `𝓛_ℓ = (w_ℓ, 𝓛_{ℓ+1})^{× 3 s_ℓ}`. -/
theorem widthsAt_of_lt {l ℓ : ℕ} (hl : 4095 ≤ l) (hℓ : ℓ < kk l) :
    widthsAt l ℓ =
      (List.replicate (3 * 2 ^ fc l ℓ) (ww l ℓ :: widthsAt l (ℓ + 1))).flatten := by
  unfold widthsAt
  rw [widthList, callCount_eq l ℓ hℓ.le]
  have e : kk l - ℓ = kk l - (ℓ + 1) + 1 := by omega
  rw [e, childWidthList, plan_wid hl (by omega), ← e, Nat.sub_sub_self hℓ.le]
  rfl

/-- The entries of `𝓛_ℓ`, counted once for each of the `E_ℓ` calls at depth `ℓ`, add up to the
widths of the phase states at all depths from `ℓ` on. -/
theorem EE_mul_widthsAt_sum {l : ℕ} (hl : 4095 ≤ l) : ∀ a ℓ, ℓ + a = kk l →
    EE l ℓ * (widthsAt l ℓ).sum =
      ∑ j ∈ Finset.Ico ℓ (kk l + 1), 3 * EE l j * HH l j * ww l j
  | 0, ℓ, h => by
    obtain rfl : ℓ = kk l := h
    rw [widthsAt_last hl, sum_flatten_replicate, Nat.Ico_succ_singleton, Finset.sum_singleton]
    simp only [HH, lt_irrefl, if_false, List.sum_cons, List.sum_nil]
    ring
  | a + 1, ℓ, h => by
    have hℓ : ℓ < kk l := by omega
    have ih := EE_mul_widthsAt_sum hl a (ℓ + 1) (by omega)
    rw [widthsAt_of_lt hl hℓ, sum_flatten_replicate, List.sum_cons,
      Finset.sum_eq_sum_Ico_succ_bot (by omega), ← ih, EE_succ]
    simp only [HH, hℓ, if_true]
    ring

/-- **The sum of the widths of all phase states of one application of the circuit**:
the entries of `𝓛_0` add up to `Σ_{ℓ ≤ k} 3 E_ℓ L_ℓ w_ℓ`. -/
theorem widthsAt_zero_sum {l : ℕ} (hl : 4095 ≤ l) :
    (widthsAt l 0).sum = ∑ ℓ ∈ Finset.range (kk l + 1), 3 * EE l ℓ * HH l ℓ * ww l ℓ := by
  have h := EE_mul_widthsAt_sum hl (kk l) 0 (by omega)
  rwa [EE_zero, one_mul, ← Finset.range_eq_Ico] at h

/-- **Lemma 7.1 (Controlled operations and adjoints).** Let `d = 2^l` with `l ≥ 4095` and `ℓ ≤ k`.
The ordered list `widthsAt l ℓ = (w'_1, …, w'_r)` depends only on `d` and `ℓ`; it is
`(w_ℓ, 𝓛_{ℓ+1})^{× 3 s_ℓ}` for `ℓ < k` and `(w_k, w_k)^{× 3 s_k}` for `ℓ = k`. For labels of any
lengths there are temporary qubits `Scc` such that every selection `desc` of programs at depth `ℓ`
has circuits `cs` for its smaller programs and an elementary circuit `c` with the following
properties. The circuit `c` is the recursive circuit of the construction itself: it is `directInvC`
with calls to the circuits `cs i`, which are the circuits `invC` and, at the last depth, `leafC` of
the construction (`IsConstructedTop`, `IsConstructed`). All the statements below are proved for this
circuit.

1. Each `cs i` has the records of a call to the smaller program that colour `i` selects. The same
   holds for every call inside `cs i`, down to the leaf calls: each is a circuit with the records
   of a call to the program that is selected for it, and with the calls and widths of its depth
   (`IsCall`). These records give the action of a call as a whole when its temporary qubits are
   clean and the indicators of its label are present. That this holds whenever `c` makes a call is
   part of the proof of 3 and is not stated separately.
2. `c` consumes phase states of the widths `widthsAt l ℓ`, in this order, and is exhibited as a
   sequence of gates, consumed phase states and `3 s_ℓ` placed calls, each of them to one of the
   `cs i`; no other list of widths describes `c`.
3. Let the temporary qubits be clean and let the indicators of the label `x` be present
   (`RoC.Good`). Given the product `fwdPendI` of the `3 L_ℓ` phase states in the order of the
   forward circuit, `c` applies `Σ_x |x⟩⟨x| ⊗ V_x^sel` to arbitrary data and persistent work qubits
   on every measurement record; `V_x^sel` is `V_x`, `V_x†` or, for the disabled and the unused
   control setting, the identity (`modeOp_cases`). All temporary qubits are returned to `|0⟩`.
4. Every record has the factor `∏_j 2^{-w'_j}`.
5. The same holds when `c` acts on some of the qubits of a larger register, and the operator `Ψ`
   that prepares phase states set aside on the other qubits, possibly depending on the label, is
   left as it is.
6. The part `revG_I` of `directInvC` (`directInvC_parts`) reverses the order of the phase states.
   It consists of `revT P h ≤ 3 L_ℓ w_ℓ` controlled swaps. Besides the calls, `c` has the local
   Toffoli gates and operations of the indicators (`prepT`, `prepO`), the changes of basis
   (`wordI`), the timestamps and flags of the `s_ℓ` colours (`slotT`, `slotO`) and a constant number
   of gates.
7. The decoder `prepI` of `c` computes `2^{L'} + 2^{L_r} 2^{L'}` indicators, padding included, where
   `L'` is the length of the full label of the smaller calls (`callIndicators`, `prepI_computes`).
   With all its smaller calls `c` computes `indicatorCount P L_r (h + 1) L_i` indicators. -/
theorem controlled_operations {l : ℕ} (hl : 4095 ≤ l) (ℓ : ℕ) (hℓ : ℓ ≤ kk l) (Lr Lc Li : ℕ) :
    let P := plan l
    let h := kk l - ℓ
    (ℓ < kk l → widthsAt l ℓ =
      (List.replicate (3 * 2 ^ fc l ℓ) (ww l ℓ :: widthsAt l (ℓ + 1))).flatten) ∧
    (ℓ = kk l → widthsAt l ℓ = (List.replicate (3 * 2 ^ fc l ℓ) [ww l ℓ, ww l ℓ]).flatten) ∧
    ∃ (Scc : Type) (_ : Fintype Scc) (_ : DecidableEq Scc) (_ : Rk Scc),
      ∀ desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li,
        ∃ (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
          (c : Circ (IW P h Lr Lc Li Scc)),
          c.Elem ∧
          -- the recursive circuit of the construction, with the number of its indicators
          IsConstructedTop P hl h desc cs c (indicatorCount P Lr (h + 1) Li) ∧
          (callIndicators P h Lr Lc Li Scc).card = 2 ^ Lch P h Li + 2 ^ Lr * 2 ^ Lch P h Li ∧
          -- the smaller programs
          (∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)) ∧
            IsCall P hl h (childDesc P hl h Lr Lc Li desc i) (cs i)
              (3 * opsApart P h Lr Lc (Lch P h Li)) (bitsRead P h Lc)
              (indicatorSum P Lr h (Lch P h Li))) ∧
          -- the calls, and the ordered list of widths, which the circuit determines
          Consumes (Placed cs (childWidthList P h)) c (widthsAt l ℓ) (3 * 2 ^ fc l ℓ) ∧
          (∀ (K : Circ (IW P h Lr Lc Li Scc) → List ℕ → Prop) (ws : List ℕ) (n : ℕ),
            (∀ d vs, K d vs → Consumes NoCalls d vs 0) → Consumes K c ws n → ws = widthsAt l ℓ) ∧
          -- the corrected map on every record, with clean temporary qubits
          (∀ {Kc : Type} [Fintype Kc] [DecidableEq Kc]
            (E : Matrix (Bits (IW P h Lr Lc Li Scc)) Kc ℂ),
            (∀ z k, E z k ≠ 0 → RoC.Good (z ∘ CallW.ro) ∧ (∀ b i, z (CallW.res b i) = false) ∧
              ∀ s, z (CallW.sc s) = false) →
            RecordsAre c (fwdPendI P hl h Lr Lc Li Scc desc * E)
              ((callOp (P.callUd hl desc) : Op (IW P h Lr Lc Li Scc)) * E)
              (1 : Matrix Kc Kc ℂ) (teleWeights (widthsAt l ℓ).sum) ∧
            (∀ z k, ((callOp (P.callUd hl desc) : Op (IW P h Lr Lc Li Scc)) * E) z k ≠ 0 →
              ∀ s, z (CallW.sc s) = false)) ∧
          -- the factor of every record
          (∀ γ ∈ teleWeights (widthsAt l ℓ).sum,
            γ = ((widthsAt l ℓ).map fun w' => (1 / 2 : ℝ) ^ w').prod) ∧
          -- phase states set aside for later calls
          (∀ {κ : Type} [Fintype κ] [DecidableEq κ] (f : IW P h Lr Lc Li Scc → κ)
            (_ : Function.Injective f) {U : κ → Prop} (_ : ∀ x, ¬U (f x))
            (Ψ : Op κ) (_ : Supply.Pres Ψ U)
            {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits κ) Kc ℂ),
            (∀ z k, E z k ≠ 0 →
              RoC.Good (z ∘ f ∘ CallW.ro) ∧ (∀ b i, z (f (CallW.res b i)) = false) ∧
              ∀ s, z (f (CallW.sc s)) = false) →
            RecordsAre (c.map f)
              (liftOp f (fwdPendI P hl h Lr Lc Li Scc desc) * (Ψ * E))
              (liftOp f (callOp (P.callUd hl desc)) * (Ψ * E))
              1 (teleWeights (widthsAt l ℓ).sum)) ∧
          -- the additional cost
          (∃ pairs : List (IW P h Lr Lc Li Scc × IW P h Lr Lc Li Scc),
            revG_I P h Lr Lc Li Scc = Node.cswapL (waW P h Lr Lc Li Scc) pairs ∧
              pairs.length = revT P h) ∧
          revT P h ≤ 3 * HH l ℓ * ww l ℓ ∧
          c.tofCount ≤ 2 * prepT P h Lr Li + 3 * HH l ℓ * ww l ℓ + 21 +
            (wordI P hl h (Nat.sub_le _ _) Lr Lc Li Scc desc 0).tofCount +
            (wordI P hl h (Nat.sub_le _ _) Lr Lc Li Scc desc 1).tofCount +
            2 ^ fc l ℓ * (3 * Tn P h Lr Lc (Lch P h Li) + slotT l h) ∧
          c.opCount ≤ 3 * (4 + 2 * prepO P h Lr Li + 9 * HH l ℓ * ww l ℓ + 42 +
            (wordI P hl h (Nat.sub_le _ _) Lr Lc Li Scc desc 0).opCount +
            (wordI P hl h (Nat.sub_le _ _) Lr Lc Li Scc desc 1).opCount +
            2 ^ fc l ℓ * (3 * On P h Lr Lc (Lch P h Li) + slotO l h)) := by
  intro P h
  refine ⟨widthsAt_of_lt hl, ?_, ?_⟩
  · rintro rfl
    exact widthsAt_last hl
  have hhk : h ≤ kk l := Nat.sub_le _ _
  have hkt : kk l ≤ P.top := (plan_top hl).ge
  have htop : h ≤ P.top := hhk.trans hkt
  have hsub : kk l - h = ℓ := Nat.sub_sub_self hℓ
  have hHn : Hn l h = HH l ℓ := by rw [plan_Hn hhk, hsub]
  have hw : P.wid h = ww l ℓ := by rw [plan_wid hl hhk, hsub]
  have hfc : hcL l h = fc l ℓ := by show fc l (kk l - h) = _; rw [hsub]
  obtain ⟨Scc, i1, i2, _, hScc⟩ :=
    SingleProgram.exists_calls P hl hkt h (by omega) Lr Lc (Lch P h Li)
  letI : Rk Scc := Rk.ofEquiv (Fintype.equivFin Scc)
  refine ⟨Scc, i1, i2, inferInstance, fun desc => ?_⟩
  choose cs hcs using fun i => hScc (childDesc P hl h Lr Lc Li desc i)
  have hR : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)) :=
    fun i => (hcs i).2.1
  have hC := fun i => (hcs i).2.2.2.2.1.legal
  obtain ⟨-, hE, hrec, hsw, -, hT, hO⟩ := lemma61_controls_step P hl h Lr Lc Li Scc htop hhk desc cs
    hR (fun i => (hcs i).1) (fun i => (hcs i).2.2.1) (fun i => (hcs i).2.2.2.1)
  have hcons := (consumes_directInvC P hl h Lr Lc Li Scc htop hhk desc cs hR).legal
    (K' := Placed (fun i => (cs i).legal) (childWidthList P h)) fun _ _ hd => hd.legal
  rw [hHn, hw] at hsw hT hO
  rw [hfc] at hT hO
  refine ⟨fun i => (cs i).legal, _, hE,
    isConstructedTop_intro htop hhk hR fun i => (hcs i).2.2.2.2.2,
    card_callIndicators P h Lr Lc Li Scc, fun i => ⟨fun E hz => RecordsAre.legal_iff.2 (hR i E hz),
    hC i⟩, ?_, fun K ws n hK hws => ?_, hrec, teleWeights_widthList_prod P h,
    fun {κ} _ _ f hf {U} hU Ψ hΨ {Kc} _ _ E hz => ?_, revG_I_controlled_swaps P h Lr Lc Li Scc,
    hsw, (Circ.tofCount_legal_le _).trans hT,
    (Circ.opCount_legal_le _).trans (Nat.mul_le_mul_left 3 hO)⟩
  · rw [← callCount_eq l ℓ hℓ]
    exact hcons
  · exact hws.widths_unique hK (fun d vs hd => Placed.writeOut hC hd) hcons
  · rw [← Circ.legal_map hf]
    exact RecordsAre.legal_iff.2 (lemma61_controls_preserve P hl h Lr Lc Li Scc htop hhk desc cs hR
      f hf hU Ψ hΨ E hz)

end Graded.Paper.ControlledPrograms
