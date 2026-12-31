import GradedSynthesis.Algo.SuppliedX
import GradedSynthesis.Algo.AlignX

/-! Successful correction outputs are admissible inputs to the supplied-list compiler. -/

open Matrix
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536

namespace Graded.Algo.X.Bridge
open Round Sec5 Depth Rnd Upper Gen Gen.BinSel

variable {l : ℕ} {hl : 4095 ≤ l} {F : SeedFamily l} {O : XSearch hl F}

lemma stage_wf (G : XStage O) (m : ℕ) {A : Mat (shp l) (kk l + 1)}
    (hA : G.Q A) {x : FDesc F (kk l + 1)}
    (hx : Outs (stage hl F (tcO O) (acO G) m A) (some x)) :
    WFDesc (kk l + 1) x := by
  rw [stage, outs_bind] at hx
  obtain ⟨o, ho, h⟩ := hx
  cases o with
  | none => simp at h
  | some S =>
    have hτ := leafTau_of_outs (G.Q_env _ hA) ho
    simp only at h
    rw [outs_bind] at h
    obtain ⟨r, _, he⟩ := h
    cases r with
    | none => simp at he
    | some ω =>
      simp only [outs_ret, Option.some.injEq] at he
      subst he
      exact wfDesc_genD hl _ _ A (LeafTau.mono (tauS_zero_le hl) hτ) ω

lemma stages_wf (G : XStage O) (m : ℕ) : ∀ P (A : Mat (shp l) (kk l + 1))
    (xs : List (FDesc F (kk l + 1))), G.Q A →
    Outs (stages hl F (tcO O) (acO G) (rcO G) m P A) (some xs) →
    ∀ x ∈ xs, WFDesc (kk l + 1) x
  | 0, _, xs, _, h => by
    simp only [stages, outs_ret, Option.some.injEq] at h
    subst h
    simp
  | P+1, A, xs, hA, h => by
    simp only [stages] at h
    rw [outs_bind] at h
    obtain ⟨o, ho, h2⟩ := h
    cases o with
    | none => simp at h2
    | some x =>
      simp only [outs_tick] at h2
      rw [outs_bind] at h2
      obtain ⟨r, hr, he⟩ := h2
      rw [outs_ret] at he
      cases r with
      | none => simp at he
      | some ys =>
        simp only [Option.map_some, Option.some.injEq] at he
        subst he
        exact List.forall_mem_cons.mpr ⟨stage_wf G m hA ho,
          stages_wf G m P _ ys (G.Q_next _ _ m A x hA ho) hr⟩

lemma listX_wf (G : XStage O) (m P : ℕ) {X : O.T (kk l + 1)}
    {A : Mat (shp l) (kk l + 1)} (hX : O.rep _ X A) (hQ : G.Q A) {r : ℕ}
    {zs : List (FDesc F (kk l + 1) × G.BX × O.T (kk l + 1))}
    (h : Outs (listX G m P X r) (some zs)) :
    ∀ x ∈ zs.map Prod.fst, WFDesc (kk l + 1) x := by
  apply stages_wf G m P A _ hQ
  rw [← sim_stages G m P X A hX hQ, ← map_stagesXL]
  exact outs_map_of (f := Option.map (List.map Prod.fst)) (outs_lvTrunc _ _ _ _ h)

abbrev Entry (l : ℕ) := FDesc (walshFam l) (kk l + 1) × BXX l × TX l (kk l + 1)

theorem corrIn_admissible (hl : 4095 ≤ l) (M : InMat ((shp l).dim (kk l + 1)))
    (hM : ‖M.val‖ ≤ 2⁻¹ ^ 10) {P : ℕ} (hP : 1 ≤ P) (r : ℕ)
    (zs : List (Entry l)) (h : Outs (corrIn hl P M r) (some zs)) :
    zs.length = P ∧ CorrW hl (Er l 0 M.size) (tgtIn M) zs ∧
      ∀ x ∈ zs.map Prod.fst, WFDesc (kk l + 1) x := by
  obtain ⟨hlen, hc⟩ := (prop72X hl M hM hP r).1 zs h
  rw [corrIn, outs_tick] at h
  refine ⟨hlen, hc, ?_⟩
  have he : eB l (kk l + 1) ≤ Er l 0 M.size := le_max_right _ _
  exact listX_wf (stageOps (hl := hl) he) (capL l P) P (alignXC_rep hl M)
    (inv_tgtIn M hM) (zs := zs) (r := r) h

/-- A total view of a nonempty list. Every index used by the selector is in its prefix. -/
noncomputable def programs (N : ℕ) (zs : List (Entry (lN N))) : Out N :=
  fun j => (zs.map Prod.fst).getD j (zeroDesc (walshFam (lN N)) _)

set_option maxHeartbeats 1200000 in
theorem corrIn_supplied :
    ∃ C K : ℕ, ∀ (N k P r : ℕ) (M : InMat ((shp (lN N)).dim (kk (lN N) + 1)))
      (zs : List (Entry (lN N))) (μ : Fin P → Bits (Fin k) → Bits (Fin 2)),
      2 ≤ N → 1 ≤ P → ‖M.val‖ ≤ 2⁻¹ ^ 10 → Outs (corrIn (hlN N) P M r) (some zs) →
      let xs := programs N zs
      zs.length = P ∧ CorrW (hlN N) (Er (lN N) 0 M.size) (tgtIn M) zs ∧
      (∀ j : Fin P, WFDesc (kk (lN N) + 1) (xs j)) ∧
      (decVecC (lN N) (fun j : Fin P => xs j)).val = (fun j : Fin P => canonBX (hl := hlN N) (xs j)) ∧
      (∀ j : Fin P, RepX (eB (lN N) (kk (lN N) + 1)) ((decVecC (lN N) (fun i : Fin P => xs i)).val j)
        (decBlock (hlN N) (xs j))) ∧
      (decVecC (lN N) (fun j : Fin P => xs j)).cost ≤ P * ((2 ^ qOf N) ^ 296 + 1) ∧
      Prg.circ LRule.sem (genBinL N k P μ xs).val = (binCircL N k P μ xs).map (numL N k P) ∧
      Function.Injective (numL N k P) ∧ (binCircL N k P μ xs).Elem ∧
      Implements (binCircL N k P μ xs) (cleanEmb (Fin k ⊕ (Fin (Nat.clog 2 P) ⊕ RL N)) (TL N k P))
        (Precision.binSel (fun j : Fin P => Level.KX.unit (xs j)) μ) ∧
      (genBinL N k P μ xs).cost ≤ C * (2 ^ qOf N + P + 2 ^ k + 2) ^ K ∧
      Prg.size LRule.sem (genBinL N k P μ xs).val ≤ C * (2 ^ qOf N + P + 2 ^ k + 2) ^ K ∧
      ∀ ω : List Bool, (Prg.exec LRule.sem (wcBL N k P) (genBinL N k P μ xs).val ω).cost ≤
        C * (2 ^ qOf N + P + 2 ^ k + 2) ^ K := by
  obtain ⟨C, K, H⟩ := suppliedList_spec
  refine ⟨C, K, fun N k P r M zs μ hN hP hM h => ?_⟩
  obtain ⟨hlen, hc, hw⟩ := corrIn_admissible (hlN N) M hM hP r zs h
  have hv : ∀ j : Fin P, WFDesc (kk (lN N) + 1) (programs N zs j) := by
    intro j
    have hj : j.val < (zs.map Prod.fst).length := by simp [hlen]
    apply hw
    simp only [programs, List.getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem _
  exact ⟨hlen, hc, hv, H N k P (programs N zs) μ hN hv⟩

end Graded.Algo.X.Bridge
