import GradedSynthesis.Closures.OnlineBridge.Stepper

/-!
# The circuit that is executed with the computed corrections

`Controls` states that the program `step` computes the corrections `correction fr i` from the
outcomes seen so far. Here we prove that these are the gates of the circuit itself. We take the
fixed gates and the measurements from the description, and after every measurement we apply the gates
that a function `ctrl` returns for the outcomes seen so far (`controlled`).

* `controlled_eq_circ`: if `ctrl` returns the corrections, the circuit that is executed is `D.circ`.
* `Controls.executes`: this holds for the gates that the program `step` writes.
-/

namespace Graded.CompileV3.Bridge

open BitWhile

section Controlled

variable {ι : Type*} [DecidableEq ι] (ctrl : List (List Bool) → List (Gate ι))

/-- The circuit from the outcomes `hist` onwards, followed by `k`, when `ctrl` supplies the gates
after every measurement. From the description it uses only the fixed gates and the qubits that are
measured, not the rules for the corrections. -/
noncomputable def controlledFrom :
    CircuitDesc ι → List (List Bool) → (List (List Bool) → Circ ι) → Circ ι
  | .gates l, hist, k => (Circ.ofList l).seq (k hist)
  | .feed m r o _, hist, k =>
      (Circ.ofList (Circ.cxReg o r)).seq
        (Circ.measRegReset m r fun s =>
          (Circ.ofList (ctrl (hist ++ [List.ofFn s]))).seq (k (hist ++ [List.ofFn s])))
  | .tele _ a r o _, hist, k =>
      Circ.bellMeasure a r fun u v =>
        (Circ.ofList (ctrl (hist ++ [List.ofFn u ++ List.ofFn v]) ++ Circ.moveReg o a)).seq
          (k (hist ++ [List.ofFn u ++ List.ofFn v]))
  | .seq D₁ D₂, hist, k => controlledFrom D₁ hist fun hist' => controlledFrom D₂ hist' k

/-- **The circuit that is executed** when, after every measurement, we apply the gates that `ctrl`
returns for the list of all outcomes seen so far. -/
noncomputable def controlled (D : CircuitDesc ι) : Circ ι :=
  controlledFrom ctrl D [] fun _ => Circ.stop

omit [DecidableEq ι] in
private lemma length_of_valid {D : CircuitDesc ι} {t : List (List Bool)}
    (h : t.map List.length = D.siteWidths) : t.length = D.numSites := by
  simpa [CircuitDesc.length_siteWidths] using congrArg List.length h

private lemma controlledFrom_eq (D : CircuitDesc ι) :
    ∀ (hist : List (List Bool)) (k k' : List (List Bool) → Circ ι),
      (∀ t : List (List Bool), t.map List.length = D.siteWidths →
        D.evalActionsAux (hist ++ t) hist.length =
          (List.range D.numSites).map fun i => ctrl ((hist ++ t).take (hist.length + i + 1))) →
      (∀ t : List (List Bool), t.map List.length = D.siteWidths →
        k (hist ++ t) = k' (hist ++ t)) →
      controlledFrom ctrl D hist k = D.circFrom hist k' := by
  induction D with
  | gates l =>
    intro hist k k' _ hk
    have h0 := hk [] rfl
    rw [List.append_nil] at h0
    simp only [controlledFrom, CircuitDesc.circFrom, h0]
  | feed m r o rule =>
    intro hist k k' h hk
    simp only [controlledFrom, CircuitDesc.circFrom]
    congr 2
    funext s
    have hv : [List.ofFn s].map List.length = (CircuitDesc.feed m r o rule).siteWidths := by
      simp [CircuitDesc.siteWidths]
    have h1 := h _ hv
    simp only [CircuitDesc.evalActionsAux, CircuitDesc.numSites, List.range_one, List.map_cons,
      List.map_nil, List.cons.injEq, and_true, List.take_left, Nat.add_zero] at h1
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero,
      bitsOfListD_ofFn, List.take_of_length_le (by simp)] at h1
    rw [← h1, hk _ hv]
  | tele m a r o cs =>
    intro hist k k' h hk
    simp only [controlledFrom, CircuitDesc.circFrom]
    congr 1
    funext u v
    have hv : [List.ofFn u ++ List.ofFn v].map List.length =
        (CircuitDesc.tele m a r o cs).siteWidths := by
      simp [CircuitDesc.siteWidths, two_mul]
    have h1 := h _ hv
    have hr : (fun x => (List.ofFn u ++ List.ofFn v).getD (sumFinIdx m x) false) =
        teleRec u v := by
      funext x
      rcases x with i | i
      · rw [sumFinIdx, List.getD_append _ _ _ _ (by simp)]
        simp [List.getD]
      · rw [sumFinIdx, List.getD_append_right _ _ _ _ (by simp)]
        simp [List.getD]
    simp only [CircuitDesc.evalActionsAux, CircuitDesc.numSites, List.range_one, List.map_cons,
      List.map_nil, List.cons.injEq, and_true, Nat.add_zero] at h1
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero, hr,
      List.take_of_length_le (by simp)] at h1
    rw [← h1, hk _ hv]
  | seq D₁ D₂ ih₁ ih₂ =>
    intro hist k k' h hk
    simp only [controlledFrom, CircuitDesc.circFrom]
    have hsplit : ∀ t₁ t₂ : List (List Bool), t₁.map List.length = D₁.siteWidths →
        t₂.map List.length = D₂.siteWidths →
        D₁.evalActionsAux (hist ++ (t₁ ++ t₂)) hist.length =
            ((List.range D₁.numSites).map fun i =>
              ctrl ((hist ++ (t₁ ++ t₂)).take (hist.length + i + 1))) ∧
          D₂.evalActionsAux (hist ++ (t₁ ++ t₂)) (hist.length + D₁.numSites) =
            ((List.range D₂.numSites).map fun i =>
              ctrl ((hist ++ (t₁ ++ t₂)).take (hist.length + (D₁.numSites + i) + 1))) := by
      intro t₁ t₂ h₁ h₂
      have h0 := h (t₁ ++ t₂) (by simp [CircuitDesc.siteWidths, h₁, h₂])
      simp only [CircuitDesc.evalActionsAux, CircuitDesc.numSites, List.range_add, List.map_append,
        List.map_map] at h0
      exact List.append_inj h0 (by simp [CircuitDesc.length_evalActionsAux])
    refine ih₁ hist _ _ (fun t₁ h₁ => ?_) fun t₁ h₁ => ih₂ (hist ++ t₁) k k' (fun t₂ h₂ => ?_)
      fun t₂ h₂ => ?_
    · have hl := length_of_valid h₁
      have h0 := (hsplit t₁ (D₂.siteWidths.map fun w => List.replicate w false) h₁
        (by simp [Function.comp_def])).1
      have hp := actions_prefix D₁ (hist ++ t₁)
        (hist ++ (t₁ ++ D₂.siteWidths.map fun w => List.replicate w false)) hist.length D₁.numSites
        le_rfl (by
          rw [← List.append_assoc, List.take_append_of_le_length (l₁ := hist ++ t₁) (by simp [hl])])
      rw [List.take_of_length_le (by rw [CircuitDesc.length_evalActionsAux]),
        List.take_of_length_le (by rw [CircuitDesc.length_evalActionsAux])] at hp
      rw [hp, h0]
      refine List.map_congr_left fun i hi => ?_
      have hi' := List.mem_range.1 hi
      rw [← List.append_assoc,
        List.take_append_of_le_length (l₁ := hist ++ t₁) (by simp only [List.length_append]; omega)]
    · have hl := length_of_valid h₁
      have h0 := (hsplit t₁ t₂ h₁ h₂).2
      rw [List.append_assoc, List.length_append, hl, h0]
      refine List.map_congr_left fun i _ => ?_
      rw [Nat.add_assoc hist.length D₁.numSites i]
    · rw [List.append_assoc]
      exact hk _ (by simp [CircuitDesc.siteWidths, h₁, h₂])

/-- **The corrections are the gates of the circuit.** If, for every sequence of outcomes, `ctrl`
returns the correction `correction fr i` for the outcomes of the measurements up to `i`, the circuit
that is executed is the circuit `D.circ` of the description. -/
theorem controlled_eq_circ {D : CircuitDesc ι}
    (h : ∀ (fr : FullRecord D) (i : Fin D.numSites),
      ctrl (fr.hist.take (i + 1)) = correction fr i) :
    controlled ctrl D = D.circ := by
  refine controlledFrom_eq ctrl D [] _ _ (fun t ht => ?_) fun _ _ => rfl
  let fr : FullRecord D := ⟨t, ht⟩
  refine List.ext_getElem (by simp [CircuitDesc.length_evalActionsAux]) fun i hi _ => ?_
  rw [CircuitDesc.length_evalActionsAux] at hi
  simpa [correction, FullRecord.allActions, fr] using (h fr ⟨i, hi⟩).symm

end Controlled

/-- A deterministic program has at most one output for each input. -/
lemma output_unique {P : DetProg} {v out out' : Val} {B B' : ℕ} (h : Runs P v out B)
    (h' : Runs P v out' B') : out = out' := by
  obtain ⟨n, hd, ho, -⟩ := h
  obtain ⟨n', hd', ho', -⟩ := h'
  have hfix : ∀ c : Cfg false, c.done → ∀ m, stepDet^[m] c = c := by
    intro c hc m
    refine Function.iterate_fixed ?_ m
    unfold Cfg.done at hc
    simp [stepDet, hc]
  rcases le_total n n' with hn | hn
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Function.iterate_add_apply, hfix _ hd] at ho'
    exact ho.symm.trans ho'
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Function.iterate_add_apply, hfix _ hd'] at ho
    exact ho.symm.trans ho'

variable {N : ℕ}

open Classical in
/-- The gates that the program `step` writes when it reads the description of the circuit and the
list `hist` of the outcomes seen so far. If it does not write a list of gates, this is the empty
list. -/
noncomputable def writtenGates (step : DetProg) (d : CompilerOutput N) (hist : List (List Bool)) :
    List (Gate (OutputWire d.n d.A_sz d.T_sz)) :=
  if h : ∃ gs B, Runs step (valOfPair (outputVal d) (valOfHist hist)) (gateListVal gs) B then
    h.choose else []

/-- **The circuit executed with the program `step` is the compiled circuit.** If the programs
satisfy `Controls` and, after every measurement, we apply the gates that `step` writes for the
outcomes seen so far, the circuit that is executed is `d.desc.circ`. The unitary, the error and the
gate counts of the compiled circuit are stated for `d.desc.circ`. -/
theorem Controls.executes {store step : DetProg} {d : CompilerOutput N} {R : ℕ}
    (h : Controls store step d R) : controlled (writtenGates step d) d.desc = d.desc.circ := by
  refine controlled_eq_circ _ fun fr i => ?_
  have h1 := h.corrects fr i
  have hex : ∃ gs B, Runs step (valOfPair (outputVal d) (valOfHist (fr.hist.take (i + 1))))
      (gateListVal gs) B := ⟨_, _, h1⟩
  rw [writtenGates, dif_pos hex]
  obtain ⟨B, hB⟩ := hex.choose_spec
  exact gateListVal_inj (output_unique hB h1)

end Graded.CompileV3.Bridge
