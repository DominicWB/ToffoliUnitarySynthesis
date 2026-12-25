import GradedSynthesis.LeafCall.Interp
import GradedSynthesis.Parity.Frame
import GradedSynthesis.Desc.Corr
import GradedSynthesis.Phys.Gadgets

/-!
# Fed large-leaf calls V: the circuit, its record identity, costs and the call

One call (`circ`); no label is decoded:

1. `gA`: one-hot indicators of the two address parts, read directly from the address wires
   through `eAd`; the flags `fw = k ∧ g`, `bw = k ∧ ¬g` (one Toffoli); Hadamards on the
   `b`-half of the module register;
2. **load event**: teleportation of the module register `(e_high, pad | R, pad)` through the
   resource of event `0` (`D_{F_y}`, `F_y = tableMatI eAd (tabB y ∘ altOf)`), with the exact
   corrections loaded *bilinearly* from the fed indicator and mode wires (`Circ.bselCorr`,
   Semantics/BilinLoad.lean); with the Hadamards this is `R ^= F_yᵀ e_high` (`hconj`);
3. Hadamards, `gM` (copy `prog ^= [low = β] ∧ R_β`, the microleaf interpreter controlled by
   `fw`, its adjoint controlled by `bw`, uncopy), Hadamards;
4. **unload event**: teleportation through the resource of event `1` (same matrix);
5. Hadamards and `gA` reversed.

`transfers`: the record identity, valid for **every** value of the caller label (the module and
its corrections are bilinear in the fed wires; at one-hot indicators the table `tabB y` is the
programme table of the label). `callAt`: the call as a `CallAt` over the caller label (events
`Fin 2`, width `wd ah al K`, coefficient `tableMatI eAd (tab ∘ eA ∘ altOf)`), with explicit
non-Clifford count `tcB` and width `wcB`.
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace LeafCall

namespace LCallB

open Node

variable (G : LCallB)

/-! ### Operators of the circuit -/

/-- Hadamards on the `b`-half of the module register. -/
noncomputable def gHad : List (Gate G.Wire) := Circ.hReg G.bpart

/-- The module family of the bilinear selection: `blockQ` of the table matrix of `P c a mode`. -/
noncomputable def Qca (c : G.Cz) (a : G.Ch) (wv : Bool) :
    Matrix (Fin (G.w + G.w)) (Fin (G.w + G.w)) (ZMod 2) :=
  Parity.blockQ (tableMatI G.eAd (fun ad => G.P c a wv (altOf ad)))

/-- The selected module on the output register of resource event `e`. -/
noncomputable def S (e : Fin 2) : Op G.Wire := selQB G.bW (G.ores e) G.Qca

/-- The Bell-pair preparation of resource event `e`. -/
noncomputable def Bl (e : Fin 2) : Op G.Wire :=
  Circ.listOp (Circ.hReg (G.rres e) ++ Circ.cxReg (G.rres e) (G.ores e))

/-- The selected module on the module register. -/
noncomputable def Sa : Op G.Wire := selQB G.bW G.a0 G.Qca

/-- Teleportation of the module register through resource event `e`, with the corrections
loaded bilinearly from the fed indicator and mode wires. -/
noncomputable def tele (e : Fin 2) : Circ G.Wire :=
  Circ.teleport G.a0 (G.rres e) (G.ores e) (Circ.bselCorr G.bW (G.ores e) G.Qca)

/-- **The circuit of one call.** -/
noncomputable def circ : Circ G.Wire :=
  (Circ.ofList (G.gA ++ G.gHad)).seq ((G.tele 0).seq
    ((Circ.ofList (G.gHad ++ G.gM ++ G.gHad)).seq
      ((G.tele 1).seq (Circ.ofList (G.gHad ++ G.gA.reverse)))))

/-- The coefficient family of the resources (both events carry the table matrix). -/
noncomputable def coefF (y : Bits G.LC) (_ : Fin 2) : Matrix (Fin G.w) (Fin G.w) (ZMod 2) :=
  G.Fx y

/-- The caller-label wires among the persistent wires. -/
def lab (x : G.LC) : G.Pers := Sum.inl (Sum.inl x)

/-! ### The bilinear module is the table module of the label value -/

section BlockQ

variable {n : ℕ}

lemma blockQ_ll (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    Parity.blockQ M (Fin.castAdd n i) (Fin.castAdd n j) = 0 := by
  simp only [Parity.blockQ, Matrix.of_apply, Fin.addCases_left]

lemma blockQ_lr (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    Parity.blockQ M (Fin.castAdd n i) (Fin.natAdd n j) = M i j := by
  simp only [Parity.blockQ, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]

lemma blockQ_r (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i : Fin n) (j : Fin (n + n)) :
    Parity.blockQ M (Fin.natAdd n i) j = 0 := by
  simp only [Parity.blockQ, Matrix.of_apply, Fin.addCases_right]

end BlockQ

/-- **Linearity**: the bilinearly selected matrix is the block module of the table matrix of
the caller-label value read from the wires, for every value of the fed wires. -/
theorem bQ_eq (z : Bits G.Wire) : bQ G.bW G.Qca z = Parity.blockQ (G.Fx (G.labV z)) := by
  ext i j
  simp only [bQ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Qca, blockQ_ll, mul_zero, Finset.sum_const_zero]
    · simp only [Qca, blockQ_lr]
      by_cases hij : i.val < 2 ^ G.ah ∧ j.val < 2 ^ G.al * G.K
      · obtain ⟨ie, rfl⟩ : ∃ ie, i = hiIx G.ah G.al G.K ie := ⟨⟨i, hij.1⟩, Fin.ext rfl⟩
        obtain ⟨jr, rfl⟩ : ∃ jr, j = loIx G.ah G.al G.K jr := ⟨⟨j, hij.2⟩, Fin.ext rfl⟩
        simp only [tableMatI, Fx, tableMatF_hiIx_loIx, cs, tabB]
        rw [bv_decide_eq_one]
        rfl
      · simp only [tableMatI, Fx, tableMatF_eq_zero _ _ _ hij, mul_zero, Finset.sum_const_zero]
  · simp only [Qca, blockQ_r, mul_zero, Finset.sum_const_zero]

/-! ### Frames -/

lemma frame_res (e : Fin 2) :
    Circ.Frame (Circ.hReg (G.rres e) ++ Circ.cxReg (G.rres e) (G.ores e))
      (fun v => G.wcls v = .rR e ∨ G.wcls v = .rO e) := by
  refine Circ.Frame.append ((Parity.frame_hReg _).mono ?_) ((Parity.frame_cxReg _ _).mono ?_)
  · rintro v ⟨i, rfl⟩; simp
  · rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> simp

lemma frame_gHad : Circ.Frame G.gHad (fun v => G.wcls v = .padB ∨ G.wcls v = .reg) :=
  (Parity.frame_hReg _).mono fun _ hv => G.mem_bpart hv

/-- Wires touched by the middle block. -/
def MidW (v : G.Wire) : Prop :=
  G.wcls v = .el ∨ G.wcls v = .reg ∨ G.wcls v = .prog ∨ G.wcls v = .fw ∨ G.wcls v = .bw ∨
    G.wcls v = .cq ∨ ∃ x, G.ιI x = v

lemma frame_gM : Circ.Frame G.gM G.MidW := by
  have hcp : Circ.Frame G.gCp G.MidW := by
    intro g hg v hv
    simp only [gCp, cps, List.map_map, List.mem_map, Function.comp_apply] at hg
    obtain ⟨bk, -, rfl⟩ := hg
    simp only [Circ.tofOf, Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (Or.inl (by simp)))
  have hcf : Circ.Frame G.gCF G.MidW := by
    intro g hg v hv
    rcases wires_ctrlList _ _ _ g hg v hv with rfl | rfl | ⟨g₀, hg₀, hv₀⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (G.wires_gsF g₀ hg₀ v hv₀))))))
  have hcb : Circ.Frame G.gCB G.MidW := by
    intro g hg v hv
    rcases wires_ctrlList _ _ _ g hg v hv with rfl | rfl | ⟨g₀, hg₀, hv₀⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (G.wires_gsB g₀ hg₀ v hv₀))))))
  exact Circ.Frame.append (Circ.Frame.append (Circ.Frame.append hcp hcf) hcb) hcp.reverse

lemma wcls_ιI (x : Micro.IWm G.bexp G.m G.K) :
    G.wcls (G.ιI x) = .prog ∨ G.wcls (G.ιI x) = .work ∨ G.wcls (G.ιI x) = .data ∨
      G.wcls (G.ιI x) = .scr := by
  rcases x with j | (a | d) | s
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

lemma not_midW_labW (x : G.LC) : ¬ G.MidW (G.labW x) := by
  rintro (h | h | h | h | h | h | ⟨y, hy⟩) <;> try simp at h
  rcases G.wcls_ιI y with h | h | h | h <;> rw [hy] at h <;> simp at h

/-! ### Commutation with the resources -/

/-- `X` commutes with the module and the Bell preparation of event `e`. -/
def CommRes (e : Fin 2) (X : Op G.Wire) : Prop := X * G.S e = G.S e * X ∧ X * G.Bl e = G.Bl e * X

lemma commRes_mul {e : Fin 2} {X X' : Op G.Wire} (h : G.CommRes e X) (h' : G.CommRes e X') :
    G.CommRes e (X * X') := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, h'.1, ← Matrix.mul_assoc, h.1, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, h'.2, ← Matrix.mul_assoc, h.2, Matrix.mul_assoc]

lemma pull_res {e : Fin 2} {X : Op G.Wire} (h : G.CommRes e X) {κ : Type*} [Fintype κ]
    (Y : Matrix (Bits G.Wire) κ ℂ) : X * (G.S e * G.Bl e * Y) = G.S e * G.Bl e * (X * Y) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.1, Matrix.mul_assoc (G.S e), h.2]
  simp only [Matrix.mul_assoc]

/-- The selected module of event `e` as a phase of the label value and the output register. -/
lemma S_eq (e : Fin 2) : G.S e = mono id fun z =>
    sgn (zquad (Parity.blockQ (G.Fx (G.labV z))) (z ∘ G.ores e)) := by
  unfold S selQB
  congr 1
  funext z
  rw [G.bQ_eq]

/-- A gate list acting away from the label and the resources of event `e`. -/
lemma commRes_of_frame (e : Fin 2) {gs : List (Gate G.Wire)} {U : G.Wire → Prop}
    (hg : Circ.Frame gs U) (hl : ∀ x, ¬ U (G.labW x))
    (hr : ∀ v, (G.wcls v = .rR e ∨ G.wcls v = .rO e) → ¬ U v) :
    G.CommRes e (Circ.listOp gs) := by
  refine ⟨?_, ?_⟩
  · rw [G.S_eq]
    refine (Parity.mono_id_comm_listOp hg ?_).symm
    intro z z' hzz
    have e1 : G.labV z = G.labV z' := funext fun x => hzz _ (hl x)
    have e2 : z ∘ G.ores e = z' ∘ G.ores e :=
      funext fun i => hzz _ (hr _ (Or.inr (by simp)))
    simp only [e1, e2]
  · unfold Bl
    apply Parity.listOp_comm_of_disjoint hg (G.frame_res e)
    intro v hv hv'
    exact hr v hv' hv

lemma commRes_gA (e : Fin 2) : G.CommRes e (Circ.listOp G.gA) := by
  refine ⟨?_, ?_⟩
  · rw [G.S_eq]
    refine (mono_id_comm_classical G.gA_classical ?_).symm
    intro z
    have e1 : G.labV (Circ.listFn G.gA z) = G.labV z :=
      funext fun x => G.listFn_gA_other z _ rfl
    have e2 : Circ.listFn G.gA z ∘ G.ores e = z ∘ G.ores e :=
      funext fun i => G.listFn_gA_other z _ rfl
    simp only [e1, e2]
  · unfold Bl
    apply Parity.listOp_comm_of_disjoint G.frame_gA (G.frame_res e)
    intro v hv hv'
    rcases hv' with h | h <;> rw [h] at hv <;> simp [LCB.isGAw, LCB.isGA] at hv

lemma commRes_gHad (e : Fin 2) : G.CommRes e (Circ.listOp G.gHad) := by
  refine G.commRes_of_frame e G.frame_gHad (fun x => by simp) ?_
  intro v hv hu
  rcases hv with h | h <;> rcases hu with h' | h' <;> rw [h] at h' <;> simp at h'

lemma commRes_gM : G.CommRes 1 (Circ.listOp G.gM) := by
  refine G.commRes_of_frame 1 G.frame_gM G.not_midW_labW ?_
  intro v hv hu
  rcases hu with h | h | h | h | h | h | ⟨x, rfl⟩
  · rcases hv with h' | h' <;> rw [h] at h' <;> simp at h'
  · rcases hv with h' | h' <;> rw [h] at h' <;> simp at h'
  · rcases hv with h' | h' <;> rw [h] at h' <;> simp at h'
  · rcases hv with h' | h' <;> rw [h] at h' <;> simp at h'
  · rcases hv with h' | h' <;> rw [h] at h' <;> simp at h'
  · rcases hv with h' | h' <;> rw [h] at h' <;> simp at h'
  · rcases G.wcls_ιI x with h | h | h | h <;> rcases hv with h' | h' <;> rw [h] at h' <;>
      simp at h'

lemma not_rres_a0 (e : Fin 2) (i : Fin (G.w + G.w)) :
    ¬ (G.wcls (G.a0 i) = .rR e ∨ G.wcls (G.a0 i) = .rO e) := by
  rintro (h | h)
  · have := G.isA_a0 i; rw [h] at this; simp [LCB.isA] at this
  · have := G.isA_a0 i; rw [h] at this; simp [LCB.isA] at this

lemma Sa_eq : G.Sa = mono id fun z => sgn (Circ.zbil (G.Fx (G.labV z)) (z ∘ G.apart)
    (z ∘ G.bpart)) := by
  unfold Sa selQB
  congr 1
  funext z
  rw [G.bQ_eq, Parity.zquad_blockQ]
  have h1 : (z ∘ G.a0) ∘ Fin.castAdd G.w = z ∘ G.apart := by
    funext i; simp only [Function.comp_apply, G.a0_castAdd]
  have h2 : (z ∘ G.a0) ∘ Fin.natAdd G.w = z ∘ G.bpart := by
    funext i; simp only [Function.comp_apply, G.a0_natAdd]
  rw [h1, h2]

lemma commRes_Sa : G.CommRes 1 G.Sa := by
  refine ⟨?_, ?_⟩
  · rw [G.Sa_eq, G.S_eq]
    exact mono_id_comm _ _
  rw [G.Sa_eq]
  unfold Bl
  refine Parity.mono_id_comm_listOp (G.frame_res 1) ?_
  intro z z' hzz
  have e1 : G.labV z = G.labV z' := funext fun x => hzz _ (by simp)
  have e2 : z ∘ G.apart = z' ∘ G.apart := funext fun i => by
    have := hzz (G.a0 (Fin.castAdd G.w i)) (G.not_rres_a0 1 _)
    rwa [G.a0_castAdd] at this
  have e3 : z ∘ G.bpart = z' ∘ G.bpart := funext fun i => by
    have := hzz (G.a0 (Fin.natAdd G.w i)) (G.not_rres_a0 1 _)
    rwa [G.a0_natAdd] at this
  simp only [e1, e2, e3]

/-! ### The resource input -/

lemma S_mul_S : G.S 0 * G.S 1 = G.lay.selMod G.lab G.coefF := by
  rw [G.S_eq, G.S_eq]
  unfold ResLayoutG.selMod
  rw [mono_mul_mono]
  congr 1
  funext z
  simp only [id, Fin.sum_univ_two, sgn_add, Parity.zquad_blockQ, coefF]
  rfl

lemma bell_comm (a b : Fin 2) (hab : a ≠ b) :
    Circ.listOp (Circ.hReg (G.rres a) ++ Circ.cxReg (G.rres a) (G.ores a)) *
      Circ.listOp (Circ.hReg (G.rres b) ++ Circ.cxReg (G.rres b) (G.ores b)) =
    Circ.listOp (Circ.hReg (G.rres b) ++ Circ.cxReg (G.rres b) (G.ores b)) *
      Circ.listOp (Circ.hReg (G.rres a) ++ Circ.cxReg (G.rres a) (G.ores a)) := by
  apply Parity.listOp_comm_of_disjoint (G.frame_res a) (G.frame_res b)
  rintro v (h | h) (h' | h') <;> rw [h] at h' <;> simp at h' <;> exact hab h'

lemma listOp_bellGates : Circ.listOp (G.lay.bellGates (P := G.Pers)) =
    Circ.listOp (Circ.hReg (G.rres 1) ++ Circ.cxReg (G.rres 1) (G.ores 1)) *
      Circ.listOp (Circ.hReg (G.rres 0) ++ Circ.cxReg (G.rres 0) (G.ores 0)) := by
  have hp : ((Finset.univ : Finset (Fin 2)).toList).Perm [0, 1] := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)]
    intro a
    simp only [Finset.mem_toList, Finset.mem_univ, true_iff]
    fin_cases a <;> simp
  unfold ResLayoutG.bellGates
  show Circ.listOp (((Finset.univ : Finset (Fin 2)).toList).flatMap
    fun e => Circ.hReg (G.rres e) ++ Circ.cxReg (G.rres e) (G.ores e)) = _
  rw [listOp_flatMap_perm _ (fun a b hab => G.bell_comm a b hab) hp]
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Circ.listOp_append]

lemma S1_comm_Bl0 : G.S 1 * G.Bl 0 = G.Bl 0 * G.S 1 := by
  rw [G.S_eq]
  unfold Bl
  refine Parity.mono_id_comm_listOp (G.frame_res 0) ?_
  intro z z' hzz
  have e1 : G.labV z = G.labV z' := funext fun x => hzz _ (by simp)
  have e2 : z ∘ G.ores 1 = z' ∘ G.ores 1 := funext fun i => hzz _ (by simp)
  simp only [e1, e2]

lemma Bl1_comm_Bl0 : G.Bl 1 * G.Bl 0 = G.Bl 0 * G.Bl 1 := by
  unfold Bl
  exact G.bell_comm 1 0 (by decide)

/-- **The resource input**: event `0` on top of event `1`. -/
theorem resEmb_eq : G.lay.resEmb G.lab G.coefF =
    G.S 0 * G.Bl 0 * (G.S 1 * G.Bl 1 * bemb G.zc) := by
  unfold ResLayoutG.resEmb
  rw [← G.S_mul_S, G.listOp_bellGates, G.cleanEmb_eq]
  change G.S 0 * G.S 1 * (G.Bl 1 * G.Bl 0) * bemb G.zc = _
  have h : G.S 0 * G.S 1 * (G.Bl 1 * G.Bl 0) = G.S 0 * G.Bl 0 * (G.S 1 * G.Bl 1) := by
    rw [G.Bl1_comm_Bl0, ← Matrix.mul_assoc, Matrix.mul_assoc (G.S 0), G.S1_comm_Bl0]
    simp only [Matrix.mul_assoc]
  rw [h]
  simp only [Matrix.mul_assoc]

/-! ### The linear-map module -/

/-- **The load/unload event as a classical map** (`(I ⊗ H) D_F (I ⊗ H) = L_F`). -/
theorem hconj : Circ.listOp G.gHad * G.Sa * Circ.listOp G.gHad = G.Lmap := by
  rw [G.Sa_eq, gHad]
  rw [hReg_conj_bil G.bpart_injective G.apart_ne_bpart
    (fun z => G.Fx (G.labV z)) (fun z v => by rw [G.labV_regSet_bpart])]
  rfl

/-! ### Supports for the teleportations -/

/-- Support condition for the teleportation through event `e`: clean resource registers and
clean load wires. -/
def Pt (e : Fin 2) (z : Bits G.Wire) : Prop :=
  (z ∘ G.rres e = bzero ∧ z ∘ G.ores e = bzero) ∧ BClean G.bW z

lemma indep_Pt (e : Fin 2) {U : G.Wire → Prop}
    (hU : ∀ v, U v → G.wcls v ≠ .ls ∧ G.wcls v ≠ .ls2 ∧ G.wcls v ≠ .tl ∧ G.wcls v ≠ .rR e ∧
      G.wcls v ≠ .rO e) : Parity.Indep U (G.Pt e) := by
  intro z z' hzz
  have key : ∀ v, (G.wcls v = .ls ∨ G.wcls v = .ls2 ∨ G.wcls v = .tl ∨ G.wcls v = .rR e ∨
      G.wcls v = .rO e) → z v = z' v := by
    intro v hv
    apply hzz
    intro hu
    have := hU v hu
    rcases hv with h | h | h | h | h
    · exact this.1 h
    · exact this.2.1 h
    · exact this.2.2.1 h
    · exact this.2.2.2.1 h
    · exact this.2.2.2.2 h
  have e1 : z ∘ G.rres e = z' ∘ G.rres e := funext fun i => key _ (by simp)
  have e2 : z ∘ G.ores e = z' ∘ G.ores e := funext fun i => key _ (by simp)
  have e3 : z G.lsW = z' G.lsW := key _ (by simp)
  have e4 : z G.ls2W = z' G.ls2W := key _ (by simp)
  have e5 : z G.tlW = z' G.tlW := key _ (by simp)
  simp only [Pt, BClean, bW, e1, e2, e3, e4, e5]

lemma Pt_labSt (e : Fin 2) (τ : Bits G.Sel → Bits G.Tmp) (h1 : ∀ ℓ, τ ℓ .ls = false)
    (h2 : ∀ ℓ, τ ℓ .ls2 = false) (h3 : ∀ ℓ, τ ℓ .tl = false)
    (hr : ∀ ℓ i, τ ℓ (.rR e i) = false) (ho : ∀ ℓ i, τ ℓ (.rO e i) = false) (p : Bits G.Pers) :
    G.Pt e (labSt (Q := G.Q) τ p) := by
  refine ⟨⟨?_, ?_⟩, h1 _, h2 _, h3 _⟩
  · funext i; exact hr _ i
  · funext i; exact ho _ i

lemma Pt_s₁ (e : Fin 2) (p : Bits G.Pers) : G.Pt e (G.s₁ p) :=
  G.Pt_labSt e G.τ₁ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) p

lemma Pt_s₂ (e : Fin 2) (p : Bits G.Pers) : G.Pt e (G.s₂ p) :=
  G.Pt_labSt e G.τ₂ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) p

lemma supp_bemb {s : Bits G.Pers → Bits G.Wire} {P : Bits G.Wire → Prop} (h : ∀ p, P (s p)) :
    ∀ z p, (bemb s : Matrix (Bits G.Wire) (Bits G.Pers) ℂ) z p ≠ 0 → P z := by
  intro z p hz
  rw [bemb_apply] at hz
  split_ifs at hz with h'
  · rw [h']; exact h p
  · exact absurd rfl hz

lemma supp_gHad {e : Fin 2} {Y : Matrix (Bits G.Wire) (Bits G.Pers) ℂ}
    (hY : ∀ z p, Y z p ≠ 0 → G.Pt e z) :
    ∀ z p, (Circ.listOp G.gHad * Y) z p ≠ 0 → G.Pt e z :=
  Parity.supp_listOp_mul G.frame_gHad (G.indep_Pt e (fun v hv => by
    rcases hv with h | h <;> rw [h] <;> simp)) hY

lemma zeroProj_of_supp {e : Fin 2} {Y : Matrix (Bits G.Wire) (Bits G.Pers) ℂ}
    (hY : ∀ z p, Y z p ≠ 0 → G.Pt e z) : zeroProj (G.rres e) (G.ores e) * Y = Y := by
  unfold zeroProj
  apply Parity.mono_id_mul_eq_self
  intro z p hz
  rw [if_pos (hY z p hz).1]

/-- The wires of the bilinear teleportation through event `e`. -/
lemma btw (e : Fin 2) : BTeleWires G.a0 (G.rres e) (G.ores e) G.bW where
  ok := G.bW_ok
  ha := G.a0_injective
  hr := G.rres_injective e
  ho := G.ores_injective e
  har := fun i j => G.a0_ne (by simp [LCB.isA])
  hao := fun i j => G.a0_ne (by simp [LCB.isA])
  hro := fun i j => G.ne_of_wcls (by simp)
  hzi := fun c k => ⟨(G.a0_ne (by simp [bW, LCB.isA])).symm, G.ne_of_wcls (by simp [bW]),
    G.ne_of_wcls (by simp [bW])⟩
  hg := fun a k => ⟨(G.a0_ne (by simp [bW, LCB.isA])).symm, G.ne_of_wcls (by simp [bW]),
    G.ne_of_wcls (by simp [bW])⟩
  hwa := fun k => ⟨(G.a0_ne (by simp [bW, LCB.isA])).symm, G.ne_of_wcls (by simp [bW]),
    G.ne_of_wcls (by simp [bW])⟩
  hs := fun k => ⟨(G.a0_ne (by simp [bW, LCB.isA])).symm, G.ne_of_wcls (by simp [bW]),
    G.ne_of_wcls (by simp [bW])⟩
  hs2 := fun k => ⟨(G.a0_ne (by simp [bW, LCB.isA])).symm, G.ne_of_wcls (by simp [bW]),
    G.ne_of_wcls (by simp [bW])⟩
  ht := fun k => ⟨(G.a0_ne (by simp [bW, LCB.isA])).symm, G.ne_of_wcls (by simp [bW]),
    G.ne_of_wcls (by simp [bW])⟩

/-- One bilinear teleportation as a transfer, for an input `Y` supported on `Pt e`. -/
lemma tele_transfers (e : Fin 2) {Y : Matrix (Bits G.Wire) (Bits G.Pers) ℂ}
    (hY : ∀ z p, Y z p ≠ 0 → G.Pt e z) :
    Transfers (G.tele e) (G.S e * G.Bl e * Y) (G.Sa * Y) 1 :=
  (RecordsAre.teleportBilin (G.btw e) G.Qca (G.zeroProj_of_supp hY)
    (fun z p h => (hY z p h).2)).transfersW (teleWeights_weights _)

/-! ### The record identity -/

/-- The state between the two teleportations, before the second resource is consumed. -/
noncomputable def E1 : Matrix (Bits G.Wire) (Bits G.Pers) ℂ :=
  G.S 1 * G.Bl 1 * (Circ.listOp G.gHad * bemb G.s₁)

/-- The state before the unload event. -/
noncomputable def E3 : Matrix (Bits G.Wire) (Bits G.Pers) ℂ := Circ.listOp G.gHad * bemb G.s₂

lemma supp_E1 : ∀ z p, G.E1 z p ≠ 0 → G.Pt 0 z := by
  have h1 := G.supp_gHad (e := 0) (G.supp_bemb (G.Pt_s₁ 0))
  have h2 : ∀ z p, (G.Bl 1 * (Circ.listOp G.gHad * bemb G.s₁)) z p ≠ 0 → G.Pt 0 z :=
    Parity.supp_listOp_mul (G.frame_res 1) (G.indep_Pt 0 (fun v hv => by
      rcases hv with h | h <;> rw [h] <;> simp)) h1
  intro z p hz
  rw [E1, S_eq, Matrix.mul_assoc] at hz
  exact Parity.supp_mono_id_mul h2 z p hz

lemma supp_E3 : ∀ z p, G.E3 z p ≠ 0 → G.Pt 1 z :=
  G.supp_gHad (G.supp_bemb (G.Pt_s₂ 1))

lemma step1 : Transfers (Circ.ofList (G.gA ++ G.gHad))
    (G.lay.resEmb G.lab G.coefF) (G.S 0 * G.Bl 0 * G.E1) 1 := by
  apply transfers_ofList
  rw [Matrix.mul_one, G.resEmb_eq, Circ.listOp_append]
  have hc0 := G.commRes_mul (G.commRes_gHad 0) (G.commRes_gA 0)
  have hc1 := G.commRes_mul (G.commRes_gHad 1) (G.commRes_gA 1)
  rw [G.pull_res hc0, G.pull_res hc1, Matrix.mul_assoc (Circ.listOp G.gHad), G.listOp_gA_zc]
  rfl

lemma step3 : Transfers (Circ.ofList (G.gHad ++ G.gM ++ G.gHad)) (G.Sa * G.E1)
    (G.S 1 * G.Bl 1 * G.E3) G.V := by
  apply transfers_ofList
  have hX : G.CommRes 1 (Circ.listOp (G.gHad ++ G.gM ++ G.gHad) * G.Sa) := by
    rw [Circ.listOp_append, Circ.listOp_append]
    exact G.commRes_mul (G.commRes_mul (G.commRes_gHad 1)
      (G.commRes_mul G.commRes_gM (G.commRes_gHad 1))) G.commRes_Sa
  rw [← Matrix.mul_assoc, E1, G.pull_res hX]
  have hcore : Circ.listOp (G.gHad ++ G.gM ++ G.gHad) * G.Sa *
      (Circ.listOp G.gHad * bemb G.s₁) = G.E3 * G.V := by
    rw [Circ.listOp_append, Circ.listOp_append]
    calc Circ.listOp G.gHad * (Circ.listOp G.gM * Circ.listOp G.gHad) * G.Sa *
          (Circ.listOp G.gHad * bemb G.s₁)
        = Circ.listOp G.gHad * (Circ.listOp G.gM *
            ((Circ.listOp G.gHad * G.Sa * Circ.listOp G.gHad) * bemb G.s₁)) := by
          simp only [Matrix.mul_assoc]
      _ = Circ.listOp G.gHad * (Circ.listOp G.gM * bemb G.s₂) := by
          rw [G.hconj, G.Lmap_s₁]
      _ = G.E3 * G.V := by
          rw [G.listOp_gM_s₂, E3, Matrix.mul_assoc]
  rw [hcore]
  simp only [Matrix.mul_assoc]

lemma step5 : Transfers (Circ.ofList (G.gHad ++ G.gA.reverse)) (G.Sa * G.E3)
    (cleanEmb G.Pers G.Tmp) 1 := by
  apply transfers_ofList
  rw [Matrix.mul_one, Circ.listOp_append, E3, G.cleanEmb_eq]
  calc Circ.listOp G.gA.reverse * Circ.listOp G.gHad * (G.Sa * (Circ.listOp G.gHad * bemb G.s₂))
      = Circ.listOp G.gA.reverse * ((Circ.listOp G.gHad * G.Sa * Circ.listOp G.gHad) *
          bemb G.s₂) := by simp only [Matrix.mul_assoc]
    _ = bemb G.zc := by rw [G.hconj, G.Lmap_s₂, G.listOp_gA_rev_s₁]

/-- **The record identity of one fed large-leaf call.** On the selected resources of the two
events (both with the table matrix of the caller-label value) and clean temporaries, every record
maps the input to a nonnegative multiple of the clean output times the logical call operator
`V`, for every value of the caller label. -/
theorem transfers :
    Transfers G.circ (G.lay.resEmb G.lab G.coefF) (cleanEmb G.Pers G.Tmp) G.V := by
  have T := G.step1.seq ((G.tele_transfers 0 G.supp_E1).seq (G.step3.seq
    ((G.tele_transfers 1 G.supp_E3).seq G.step5)))
  simp only [Matrix.mul_one, Matrix.one_mul] at T
  exact T

/-! ### Cost -/

lemma cost_gFl : (G.gFl.map Gate.cost).sum = 1 := by
  simp [gFl, Gate.cost]

lemma cost_gA : (G.gA.map Gate.cost).sum = (2 ^ G.ah - 1) + (2 ^ G.al - 1) + 1 := by
  simp only [gA, gEH, gEL, List.map_append, List.sum_append, Circ.cost_decoder, G.cost_gFl]

lemma cost_gCp : (G.gCp.map Gate.cost).sum = 2 ^ G.al * G.K := by
  simp only [gCp, cps, List.map_map]
  have : (Gate.cost ∘ Circ.tofOf ∘ fun bk : Bits (Fin G.al) × Fin G.K =>
      (G.elW bk.1, G.regW bk.1 bk.2, G.progW bk.2)) = fun _ => 1 := by
    funext bk; rfl
  rw [this, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
  simp [Circ.regPairs, length_allBits]

lemma length_gsF : G.gsF.length ≤ G.ip.length := by
  have := S1.length_normL G.gsI
  rw [gsI, List.length_map] at this
  exact this

lemma length_gsB : G.gsB.length ≤ G.ip.length := by
  have := S1.length_normL (S1.adjL G.gsI)
  rw [S1.adjL, List.length_reverse, List.length_map, gsI, List.length_map] at this
  exact this

lemma cost_gM : (G.gM.map Gate.cost).sum ≤ 2 * (2 ^ G.al * G.K) + 6 * G.ip.length := by
  have h1 := cost_ctrlList_le G.fwW G.cqW G.gsF
  have h2 := cost_ctrlList_le G.bwW G.cqW G.gsB
  have h3 := G.length_gsF
  have h4 := G.length_gsB
  simp only [gM, gCF, gCB, List.map_append, List.sum_append, List.map_reverse,
    List.sum_reverse, G.cost_gCp]
  omega

/-- **Non-Clifford count bound of one call**: address indicators and flags (compute and
uncompute), copy and uncopy, the controlled interpreter forward and backward, and the bilinear
corrections of the two teleportations (`3 |Cz|` per loaded bit, `2w + 1` bits, load and
unload). -/
noncomputable def tcB : ℕ := 2 * (2 ^ G.ah + 2 ^ G.al) + 2 * (2 ^ G.al * G.K) + 6 * G.ip.length +
  2 * ((G.w + G.w + 1) * (2 * (3 * Fintype.card G.Cz)))

/-- **Temporary width of one call** besides the `8 w` resource wires. -/
def wcB : ℕ := 2 * 2 ^ G.ah + 2 ^ G.al + 2 * (2 ^ G.al * G.K) + G.K + Fintype.card G.Scr + 6

theorem tcount_circ : G.circ.tcount ≤ G.tcB := by
  have ht : ∀ e : Fin 2, (G.tele e).tcount ≤ (G.w + G.w + 1) * (2 * (3 * Fintype.card G.Cz)) :=
    fun e => Parity.tcount_teleport_le _ _ _ _ _ (fun u v => (cost_bselCorr _ u v).le)
  have hH : (G.gHad.map Gate.cost).sum = 0 := Parity.cost_hReg _
  unfold circ
  rw [Circ.tcount_seq, Circ.tcount_seq, Circ.tcount_seq, Circ.tcount_seq, Circ.tcount_ofList,
    Circ.tcount_ofList, Circ.tcount_ofList]
  simp only [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse, hH,
    G.cost_gA]
  have := G.cost_gM
  have h0 := ht 0
  have h1 := ht 1
  have h3 := Nat.one_le_two_pow (n := G.ah)
  have h4 := Nat.one_le_two_pow (n := G.al)
  unfold tcB
  omega

/-! ### The description of one call -/

lemma length_ctrlList_le {ι : Type*} [Fintype ι] [DecidableEq ι] (c q : ι) (gs : List (Gate ι)) :
    (ctrlList c q gs).length ≤ 11 * gs.length := by
  induction gs with
  | nil => simp [ctrlList]
  | cons g gs ih =>
    rw [ctrlList_cons, List.length_append, List.length_cons]
    have := Gate.length_ctrl_le c q g
    omega

lemma length_gA : G.gA.length = 2 ^ (G.ah + 1) - 1 + (2 ^ (G.al + 1) - 1) + 3 := by
  simp [gA, gEH, gEL, gFl, Circ.length_decoder]
  omega

lemma length_gHad : G.gHad.length = G.w := by
  simp [gHad, Circ.hReg, Circ.hLayer]

lemma length_gCp : G.gCp.length = 2 ^ G.al * G.K := by
  simp [gCp, cps, Circ.regPairs, List.length_flatMap, length_allBits, List.map_const',
    List.sum_replicate]

lemma length_gM_le : G.gM.length ≤ 2 * (2 ^ G.al * G.K) + 22 * G.ip.length := by
  have h1 := length_ctrlList_le G.fwW G.cqW G.gsF
  have h2 := length_ctrlList_le G.bwW G.cqW G.gsB
  have h3 := G.length_gsF
  have h4 := G.length_gsB
  simp only [gM, gCF, gCB, List.length_append, List.length_reverse, G.length_gCp]
  omega

/-- **The description size of one call**: the classical prefix and its reverse, the Hadamards,
the middle block and the two teleportations with their bilinear correction rules. -/
noncomputable def sB : ℕ :=
  2 * (2 ^ (G.ah + 1) + 2 ^ (G.al + 1) + 1) + 4 * G.w + (2 * (2 ^ G.al * G.K) + 22 * G.ip.length) +
    2 * (3 * (G.w + G.w) + 40 * (G.w + G.w + 1) ^ 3 * (Fintype.card G.Cz + 1) *
      (Fintype.card G.Ch + 1))

@[irreducible] noncomputable def describes_circ : Describes G.circ G.sB := by
  have ht : ∀ e : Fin 2, Describes (G.tele e) ((3 * (G.w + G.w) + 40 * (G.w + G.w + 1) ^ 3 *
      (Fintype.card G.Cz + 1) * (Fintype.card G.Ch + 1) : ℕ) : ℝ) := by
    intro e
    have := Describes.teleport_bselCorr G.a0 (G.rres e) (G.ores e) G.bW G.Qca
    refine this.mono (le_of_eq ?_)
    push_cast; ring
  have hd := (Describes.ofList (G.gA ++ G.gHad)).seq ((ht 0).seq
    ((Describes.ofList (G.gHad ++ G.gM ++ G.gHad)).seq
      ((ht 1).seq (Describes.ofList (G.gHad ++ G.gA.reverse)))))
  refine hd.mono ?_
  have hA := G.length_gA
  have hH := G.length_gHad
  have hM := G.length_gM_le
  have h1 : 2 ^ (G.ah + 1) - 1 + (2 ^ (G.al + 1) - 1) + 3 ≤ 2 ^ (G.ah + 1) + 2 ^ (G.al + 1) + 1 := by
    have := Nat.one_le_two_pow (n := G.ah + 1)
    have := Nat.one_le_two_pow (n := G.al + 1)
    omega
  have key : (G.gA ++ G.gHad).length + (G.gHad ++ G.gM ++ G.gHad).length +
      (G.gHad ++ G.gA.reverse).length ≤
      2 * (2 ^ (G.ah + 1) + 2 ^ (G.al + 1) + 1) + 4 * G.w +
        (2 * (2 ^ G.al * G.K) + 22 * G.ip.length) := by
    simp only [List.length_append, List.length_reverse, hA, hH]
    omega
  have key' : (((G.gA ++ G.gHad).length + (G.gHad ++ G.gM ++ G.gHad).length +
      (G.gHad ++ G.gA.reverse).length : ℕ) : ℝ) ≤
      ((2 * (2 ^ (G.ah + 1) + 2 ^ (G.al + 1) + 1) + 4 * G.w +
        (2 * (2 ^ G.al * G.K) + 22 * G.ip.length) : ℕ) : ℝ) := by exact_mod_cast key
  unfold sB
  push_cast at key' ⊢
  linarith

theorem card_tmp : Fintype.card G.Tmp = G.wcB + 8 * G.w := by
  show Fintype.card (LTB G.ah G.al G.K G.w G.Scr) = _
  rw [LTB.card_eq]
  unfold wcB
  ring

/-! ### The call -/

/-- **One fed large-leaf call as a child call over the caller label**: the selection core with
microleaf children over the bilinear table `tabB`, resources of two events (load, unload) with
the table matrix of the label value. Valid for every caller-label value. -/
@[irreducible] noncomputable def callAt {Mc : ℕ} (eA : AltG G.h G.j ≃ Fin Mc) :
    CallAt (Micro.csemL G.bexp G.m G.K) eA (fun _ : Fin 2 => G.w)
      (fun tab _ => tableMatI G.eAd (fun ad => tab (eA (altOf ad)))) G.LC G.tabB
      (G.tcB : ℝ) (G.wcB : ℝ) (G.sB : ℝ) := by
  have hT := Transfers.spectator_res (Equiv.sumAssoc G.LC (PSG G.h G.j) G.Q) (Equiv.injective _)
    G.lab G.lay G.coefF G.transfers
  have e1 : ((Equiv.sumAssoc G.LC (PSG G.h G.j) G.Q : G.Pers → G.LC ⊕ (PSG G.h G.j ⊕ G.Q)) ∘
      G.lab) = Sum.inl := rfl
  rw [e1] at hT
  unfold V at hT
  rw [liftOp_sumAssoc_selOpG] at hT
  have hF : (fun x : Bits G.LC => fun e : Fin 2 =>
      tableMatI G.eAd (fun ad => (G.tabB x ∘ eA.symm) (eA (altOf ad)))) = G.coefF := by
    funext x e
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rfl
  refine ⟨G.Tmp, inferInstance, inferInstance, G.lay,
    G.circ.map (Sum.map (Equiv.sumAssoc G.LC (PSG G.h G.j) G.Q) id), ?_, ?_, ?_,
    G.describes_circ.map _⟩
  · rw [hF]
    exact hT
  · rw [Circ.tcount_map]
    exact_mod_cast G.tcount_circ
  · rw [G.card_tmp, Fin.sum_univ_two]
    push_cast
    linarith

end LCallB

end LeafCall

end Graded
