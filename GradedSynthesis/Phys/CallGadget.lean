import GradedSynthesis.Phys.CallPhase

/-!
# The coded child-call gadget: one parent bank event → one selected child call

For a child `C` with triple template `hT`, a coded spec `S` (parity side `q`, tiling of the
encoded group template, bank of the `⌈M/q²⌉` groups, routing data), a parent label `x`
(wires `Lz ⊕ Lx`) and a slot label `y` (wires `Ly`) selecting the alternative `alt y` of the parent's
programs `progs x`, with adjoint and enable flags, the circuit (`CodedCall.circ`)

1. copies `ycp ← y` and computes the one-hot indicators for the joint label on `Lx ⊕ Ly`,
   the separate part on `Lz` and the copy `ycp`, then the group indicators (`gInd`);
2. prepares Bell pairs for the child's resources (the decoder's destination pairs) and for the
   encoded resources of one group;
3. runs one parent bank event (`Bank.BatchW.bankCirc`): preparation, teleportation of the banks
   through the parent's resource `D_{F̂(progs x)}`, unpreparation — this applies the encoded
   modules of the selected group to the encoded resources;
4. runs the selected triple decoder (Eq. (171)) with outer label `(x, y)` and selection
   `member (alt y)`: the child's resources now carry the modules of `progs x (alt y)`;
5. uncomputes the indicators;
6. runs the child's consumption circuit for the label family
   `(x, y) ↦ (progs x (alt y), adj y, en y)`.

`CodedCall.transfers`: the whole circuit transfers the parent resource (one event of width
`R qt`, matrix `S.Fhat (progs x)`) to the clean output, applying
`Σ_{x,y} |x,y⟩⟨x,y| ⊗ execOp (sem (progs x (alt y))) (adj y) (en y)`, with nonnegative,
label-independent record weights.

`codedCall` in `Phys/CallMain.lean` packages this construction with explicit bounds on the
non-Clifford count and width.
-/

open Matrix

namespace Graded

namespace Call

namespace CodedCall

variable {C : LevelImpl} {hT : C.Triple} (G : CodedCall C hT)

/-! ### The circuit -/

/-- The coded child-call circuit, given the child's consumption circuit `cC`. -/
noncomputable def circ (cC : Circ (G.Pers ⊕ G.Tc)) : Circ G.Wire :=
  (Circ.ofList G.gZero).seq
    ((Bank.BatchW.bankCirc G.τ G.m G.rt G.fB G.rP G.oP G.tzR G.teR G.scR G.ptW G.bankData).seq
      ((Parity.tripleDecoder G.fD G.decF G.decSel).seq
        ((Circ.ofList G.gInd.reverse).seq (cC.map G.cE))))

/-! ### Wire facts for the parent teleportation -/

lemma fB_ne {b : Bank.BatchW (encH hT G.q) (encW hT G.q) (nGrp G.M G.q) G.R G.qt G.h
    (Nat.clog 2 G.R) G.ng} {v : G.Wire} (hv : G.wcls v ≠ .ro ∧ G.wcls v ≠ .ind ∧ G.wcls v ≠ .bk) :
    G.fB b ≠ v := by
  apply G.ne_of_wcls
  rcases G.wcls_fB b with h | h | h <;> rw [h]
  · exact hv.1.symm
  · exact hv.2.1.symm
  · exact hv.2.2.symm

lemma bankReg_ne {i : Fin (G.R * G.qt + G.R * G.qt)} {v : G.Wire} (hv : G.wcls v ≠ .bk) :
    Bank.BatchW.bankReg G.fB i ≠ v := by
  apply G.ne_of_wcls
  rw [wcls_bankReg]
  exact hv.symm

/-- The wires of the parent teleportation are disjoint. -/
lemma selTeleWires :
    SelTeleWiresS (Bank.BatchW.bankReg G.fB) G.rP G.oP G.labXY G.tzR G.teR G.scR G.ptW where
  sl := {
    hst := G.ne_of_wcls (by simp)
    hzs := fun _ => G.ne_of_wcls (by simp)
    hzt := fun _ => G.ne_of_wcls (by simp)
    hhs := fun _ => G.ne_of_wcls (by simp)
    hht := fun _ => G.ne_of_wcls (by simp)
    hls := fun _ => G.ne_of_wcls (by simp)
    hlt := fun _ => G.ne_of_wcls (by simp) }
  ha := Bank.BatchW.bankReg_injective G.fB_injective
  hr := G.rP_injective
  ho := G.oP_injective
  har := fun i j => G.bankReg_ne (by simp)
  hao := fun i j => G.bankReg_ne (by simp)
  hro := fun i j => G.ne_of_wcls (by simp)
  hla := fun i k => (G.bankReg_ne (by simp)).symm
  hlr := fun i k => G.ne_of_wcls (by simp)
  hlo := fun i k => G.ne_of_wcls (by simp)
  hza := fun x k => (G.bankReg_ne (by simp)).symm
  hzr := fun x k => G.ne_of_wcls (by simp)
  hzo := fun x k => G.ne_of_wcls (by simp)
  hea := fun x k => (G.bankReg_ne (by simp)).symm
  her := fun x k => G.ne_of_wcls (by simp)
  heo := fun x k => G.ne_of_wcls (by simp)
  hsa := fun k => (G.bankReg_ne (by simp)).symm
  hsr := fun k => G.ne_of_wcls (by simp)
  hso := fun k => G.ne_of_wcls (by simp)
  hta := fun k => (G.bankReg_ne (by simp)).symm
  htr := fun k => G.ne_of_wcls (by simp)
  hto := fun k => G.ne_of_wcls (by simp)

/-! ### The parent resource and the first commutation -/

/-- The parent's module at a joint label value. -/
noncomputable abbrev Qpar (u : Bits (Fin (G.nZ + G.nH))) :
    Matrix (Fin (G.R * G.qt + G.R * G.qt)) (Fin (G.R * G.qt + G.R * G.qt)) (ZMod 2) :=
  Parity.blockQ (Bank.BatchW.Fhat G.τ G.m (G.bankData u))

/-- **The parent resource** of the call, as a selected module resource on `(rP, oP)`. -/
lemma parRes_eq : G.parLay.resEmb G.callLab (fun x _ => G.Fhat (G.progs x)) =
    selQ G.labXY G.oP G.Qpar * Circ.listOp (Circ.hReg G.rP ++ Circ.cxReg G.rP G.oP) *
      cleanEmb G.Pers G.Tmp := by
  unfold ResLayoutG.resEmb
  rw [ResLayoutG.bellGates_unit]
  congr 2
  unfold ResLayoutG.selMod selQ
  congr 1
  funext z
  simp only [Finset.univ_unique, Finset.sum_singleton, Qpar, Parity.zquad_blockQ, bankData,
    G.decZX_labXY]
  rfl

lemma frame_gZero : Circ.Frame G.gZero (fun v => G.wcls v ≠ .pR ∧ G.wcls v ≠ .pO) := by
  refine Circ.Frame.append ((G.frame_gInd).mono ?_) ((G.frame_gConsEnc).mono ?_)
  · rintro v (h | h | h | h | h | h) <;> rw [h] <;> simp
  · rintro v (h | h | h) <;> rw [h] <;> simp

/-- The gates before the bank event commute with the parent resource. -/
lemma step1_comm :
    Circ.listOp G.gZero * (selQ G.labXY G.oP G.Qpar *
        Circ.listOp (Circ.hReg G.rP ++ Circ.cxReg G.rP G.oP)) =
      selQ G.labXY G.oP G.Qpar * Circ.listOp (Circ.hReg G.rP ++ Circ.cxReg G.rP G.oP) *
        Circ.listOp G.gZero := by
  have hB : Circ.listOp G.gZero * Circ.listOp (Circ.hReg G.rP ++ Circ.cxReg G.rP G.oP) =
      Circ.listOp (Circ.hReg G.rP ++ Circ.cxReg G.rP G.oP) * Circ.listOp G.gZero :=
    Parity.listOp_comm_of_disjoint G.frame_gZero G.frame_bellP
      (fun v h1 h2 => by rcases h2 with h2 | h2 <;> [exact h1.1 h2; exact h1.2 h2])
  have hI : selQ G.labXY G.oP G.Qpar * Circ.listOp G.gInd =
      Circ.listOp G.gInd * selQ G.labXY G.oP G.Qpar := by
    unfold selQ
    apply mono_id_comm_classical G.gInd_classical
    intro z
    have e1 : Circ.listFn G.gInd z ∘ G.labXY = z ∘ G.labXY :=
      funext fun i => G.listFn_gInd_other z _ (by simp) (by simp) (by simp) (by simp) (by simp)
    have e2 : Circ.listFn G.gInd z ∘ G.oP = z ∘ G.oP :=
      funext fun i => G.listFn_gInd_other z _ (by simp) (by simp) (by simp) (by simp) (by simp)
    simp only [e1, e2]
  have hE : Circ.listOp (G.gCons ++ G.gEnc) * selQ G.labXY G.oP G.Qpar =
      selQ G.labXY G.oP G.Qpar * Circ.listOp (G.gCons ++ G.gEnc) := by
    unfold selQ
    refine (Parity.mono_id_comm_listOp G.frame_gConsEnc ?_).symm
    intro z z' hzz
    have key : ∀ v, G.wcls v ≠ .tc → G.wcls v ≠ .rr → G.wcls v ≠ .ro → z v = z' v :=
      fun v h1 h2 h3 => hzz v (by rintro (h | h | h) <;> contradiction)
    have e1 : z ∘ G.labXY = z' ∘ G.labXY := funext fun i => key _ (by simp) (by simp) (by simp)
    have e2 : z ∘ G.oP = z' ∘ G.oP := funext fun i => key _ (by simp) (by simp) (by simp)
    simp only [e1, e2]
  have hS : Circ.listOp G.gZero * selQ G.labXY G.oP G.Qpar =
      selQ G.labXY G.oP G.Qpar * Circ.listOp G.gZero := by
    rw [gZero, Circ.listOp_append, Matrix.mul_assoc, ← hI, ← Matrix.mul_assoc, hE,
      Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, hS, Matrix.mul_assoc, hB, ← Matrix.mul_assoc]

/-! ### The last commutation -/

/-- Undoing the indicators around a diagonal operator that reads only persistent and child
wires and the child's Bell pairs. -/
lemma step4 (θ : Bits G.Wire → ℂ) (hθ : ∀ z z', z ∘ G.cE = z' ∘ G.cE → θ z = θ z') :
    Circ.listOp G.gInd.reverse * (mono id θ * (Circ.listOp G.gCons *
        (Circ.listOp G.gInd * cleanEmb G.Pers G.Tmp))) =
      mono id θ * Circ.listOp G.gCons * cleanEmb G.Pers G.Tmp := by
  have h1 : Circ.listOp G.gInd.reverse * mono id θ = mono id θ * Circ.listOp G.gInd.reverse := by
    refine (mono_id_comm_classical (Circ.classical_reverse G.gInd_classical) ?_).symm
    intro z
    apply hθ
    funext v
    rcases v with p | t
    · exact G.listFn_gInd_rev_other z (Sum.inl p) (by simp) (by simp) (by simp) (by simp)
        (by simp)
    · exact G.listFn_gInd_rev_other z (G.wC t) (by simp) (by simp) (by simp) (by simp)
        (by simp)
  have h2 : Circ.listOp G.gInd.reverse * Circ.listOp G.gCons =
      Circ.listOp G.gCons * Circ.listOp G.gInd.reverse := by
    apply Parity.listOp_comm_of_disjoint (G.frame_gInd).reverse G.frame_gCons
    intro v h h'
    rw [h'] at h
    rcases h with h | h | h | h | h | h <;> exact absurd h (by decide)
  have h3 : Circ.listOp G.gInd.reverse * Circ.listOp G.gInd = 1 :=
    listOp_reverse_mul_classical G.gInd_classical
  rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← Matrix.mul_assoc (Circ.listOp G.gInd.reverse),
    h2, Matrix.mul_assoc, ← Matrix.mul_assoc (Circ.listOp G.gInd.reverse), h3, Matrix.one_mul,
    Matrix.mul_assoc]

/-! ### The main record identity -/

/-- **The coded child call**, record form: the circuit transfers the parent's resource to the
clean output and applies the selected child operations; all record weights are nonnegative and
independent of the labels. -/
theorem transfers (cC : Circ (G.Pers ⊕ G.Tc))
    (hc : Transfers cC (G.lay.resEmb Sum.inl fun x => C.coeff (G.tgt x).1)
      (cleanEmb G.Pers G.Tc)
      (selOpG fun x => execOp (C.sem (G.tgt x).1) (G.tgt x).2.1 (G.tgt x).2.2)) :
    Transfers (G.circ cC) (G.parLay.resEmb G.callLab fun x _ => G.Fhat (G.progs x))
      (cleanEmb G.Pers G.Tmp)
      (selOpG fun x => execOp (C.sem (G.tgt x).1) (G.tgt x).2.1 (G.tgt x).2.2) := by
  -- the states
  obtain ⟨E₁, hE₁⟩ : ∃ E, E = Circ.listOp G.gInd * cleanEmb G.Pers G.Tmp := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ E, E = Circ.listOp G.gCons * E₁ := ⟨_, rfl⟩
  obtain ⟨Y₀, hY₀⟩ : ∃ E, E = Circ.listOp G.gEnc * Z := ⟨_, rfl⟩
  have sE₁ : ∀ z p, E₁ z p ≠ 0 → G.IndGood z := fun z p h =>
    G.supp_E₁ (by rwa [hE₁, G.listOp_gInd_cleanEmb] at h)
  have sZ : ∀ z p, Z z p ≠ 0 → G.PredZ z := by
    rw [hZ]
    exact Parity.supp_listOp_mul G.frame_gCons G.indep_predZ
      (fun z p h => G.predZ_of_indGood (sE₁ z p h))
  have hY₀' : Y₀ = Circ.listOp (G.gCons ++ G.gEnc) * E₁ := by
    rw [hY₀, hZ, Circ.listOp_append, Matrix.mul_assoc]
  have sY : ∀ z p, Y₀ z p ≠ 0 → G.PredY z := by
    rw [hY₀']
    exact Parity.supp_listOp_mul G.frame_gConsEnc G.indep_predY
      (fun z p h => G.predY_of_indGood (sE₁ z p h))
  -- 1. indicators and Bell pairs
  have T1 : Transfers (Circ.ofList G.gZero)
      (G.parLay.resEmb G.callLab fun x _ => G.Fhat (G.progs x))
      (selQ G.labXY G.oP (fun u => Parity.blockQ (Bank.BatchW.Fhat G.τ G.m (G.bankData u))) *
        Circ.listOp (Circ.hReg G.rP ++ Circ.cxReg G.rP G.oP) * Y₀) 1 := by
    apply transfers_ofList
    rw [Matrix.mul_one, G.parRes_eq, ← Matrix.mul_assoc, G.step1_comm, Matrix.mul_assoc]
    congr 1
    rw [hY₀', hE₁, gZero, Circ.listOp_append, Matrix.mul_assoc]
  -- 2. the parent bank event
  have T2 := Bank.BatchW.bankTele_transfers G.τ G.m G.hm G.rt G.hrt
    G.hqt G.fB_injective G.selTeleWires (fun b i => G.fB_ne (by simp))
    (fun b i => G.fB_ne (by simp)) (fun b i => G.fB_ne (by simp)) (fun b x => G.fB_ne (by simp))
    (fun b x => G.fB_ne (by simp)) (fun b => G.fB_ne (by simp))
    (fun b => G.fB_ne (by simp)) G.bankData Y₀ (fun z p h => (sY z p h).1)
  -- 3. the triple decoder
  have R3 := Parity.run_records G.fD_injective G.decF G.decSel Z (fun z p h => (sZ z p h).1)
    (Parity.resList G.q hT.T) (Parity.nodup_resList _ _) (fun _ => 0) (fun _ _ _ => rfl)
  have T3 : Transfers (Parity.tripleDecoder G.fD G.decF G.decSel)
      (mono id (fun z => sgn (Bank.BatchW.selPhase (G.bankData (z ∘ G.labXY)) (z ∘ G.fB))) * Y₀)
      (liftOp G.cE (G.lay.selMod Sum.inl fun x => C.coeff (G.tgt x).1) * Z) 1 := by
    refine ((R3.transfersW (Parity.wts_weights _)).congr_in ?_).congr_out ?_
    · rw [Parity.phOp_zero, Matrix.mul_one, Matrix.mul_assoc]
      change _ * (Circ.listOp G.gEnc * Z) = _
      rw [← hY₀]
      unfold Parity.phOp
      refine Circ.mono_id_mul_congr Y₀ (fun z p h => ?_)
      rw [G.selPhase_eq_encSum z (sY z p h).2]
    · rw [Matrix.mul_one, Matrix.mul_one, ResLayoutG.selMod, liftOp_mono_id' consEmb_injective]
      unfold Parity.phOp
      refine Circ.mono_id_mul_congr Z (fun z p h => ?_)
      simp only [zero_add]
      rw [G.destSum_eq_consPh z (sZ z p h).2]
      rfl
  -- 4. uncompute the indicators
  have T4 : Transfers (Circ.ofList G.gInd.reverse)
      (liftOp G.cE (G.lay.selMod Sum.inl fun x => C.coeff (G.tgt x).1) * Z)
      (liftOp G.cE (G.lay.selMod Sum.inl fun x => C.coeff (G.tgt x).1) *
        Circ.listOp G.gCons * cleanEmb G.Pers G.Tmp) 1 := by
    apply transfers_ofList
    rw [Matrix.mul_one, ResLayoutG.selMod, liftOp_mono_id' consEmb_injective, hZ, hE₁]
    refine G.step4 _ (fun z z' h => ?_)
    simp only [h]
  -- 5. the child's consumption
  have T5 := consume_transfers (X := G.BT ⊕ G.XT) G.lay Sum.inl
    (fun x => C.coeff (G.tgt x).1) hc
  have T := Transfers.seq T1 (Transfers.seq T2 (Transfers.seq T3 (Transfers.seq T4 T5)))
  simp only [Matrix.mul_one] at T
  exact T

end CodedCall

end Call

end Graded
