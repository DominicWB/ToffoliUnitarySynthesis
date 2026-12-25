import GradedSynthesis.Parity.Wires

/-!
# One step of the selected triple decoder

For the encoded resource `(c, k)` the step

1. loads the three routing flags `[dest (sel s) k = some d]` from the selection indicators
   (CNOT parities, Clifford);
2. copies, controlled by the flags, the output half of the selected destination into the zero
   feed register (Toffolis; at most one flag is set);
3. teleports the feed register through the encoded resource, with the exact corrections of the
   selected module loaded by split loads from the outer-label indicators
   (`RecordsAre.teleportSelectedS`);
4. undoes 2 and 1.

`step_records`: on inputs `D_{Q_k} · Bell_k · Y` with `Y` supported on `StepClean`, every
record has amplitude `2^{-(2 w_c)}` and the output is `phOp (destPh …) · Y`: the module of the
resource is applied to the routed destination, or nothing (since `D_F |0,0⟩ = |0,0⟩`).
-/

open Matrix

namespace Graded

namespace Parity

variable {Lz Lh Ls q H : ℕ} {w : Fin H → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {f : PW Lz Lh Ls q H w → ι}

/-! ### Controlled CNOT layers -/

lemma listFn_ccxReg_tgt {m : ℕ} (ctl : ι) (src tgt : Fin m → ι) (htgt : Function.Injective tgt)
    (hct : ∀ i, ctl ≠ tgt i) (hst : ∀ i j, src i ≠ tgt j) (z : Bits ι) (i : Fin m) :
    Circ.listFn (ccxReg ctl src tgt) z (tgt i) = xor (z (tgt i)) (z ctl && z (src i)) := by
  unfold ccxReg
  have hctrl : ∀ g ∈ (List.finRange m).map (fun i => (ctl, src i, tgt i)),
      ∀ g' ∈ (List.finRange m).map (fun i => (ctl, src i, tgt i)),
        g.1 ≠ g'.2.2 ∧ g.2.1 ≠ g'.2.2 := by
    intro g hg g' hg'
    simp only [List.mem_map, List.mem_finRange, true_and] at hg hg'
    obtain ⟨a, rfl⟩ := hg
    obtain ⟨b, rfl⟩ := hg'
    exact ⟨hct b, hst a b⟩
  rw [Circ.listFn_xorLayer _ hctrl]
  congr 1
  have hmem : (ctl, src i, tgt i) ∈ (List.finRange m).map (fun i => (ctl, src i, tgt i)) :=
    List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
  have hnd : ((List.finRange m).map (fun i => (ctl, src i, tgt i))).Nodup :=
    (List.nodup_finRange m).map fun a b h => by
      simp only [Prod.mk.injEq] at h; exact htgt h.2.2
  exact Circ.xorVal_of_unique _ z (ctl, src i, tgt i) hmem (by
    intro g' hg' h
    simp only [List.mem_map, List.mem_finRange, true_and] at hg'
    obtain ⟨b, rfl⟩ := hg'
    simp only at h
    rw [htgt h]) hnd

omit [Fintype ι] [DecidableEq ι] in
lemma targets_ccxReg {m : ℕ} (ctl : ι) (src tgt : Fin m → ι) :
    ∀ g ∈ ccxReg ctl src tgt, ∀ v ∈ g.targets, ∃ i, tgt i = v := by
  intro g hg v hv
  simp only [ccxReg, List.map_map, List.mem_map, List.mem_finRange, true_and,
    Function.comp_apply] at hg
  obtain ⟨i, rfl⟩ := hg
  simp only [Circ.tofOf, Gate.targets, List.mem_singleton] at hv
  exact ⟨i, hv.symm⟩

lemma listFn_ccxReg_other {m : ℕ} (ctl : ι) (src tgt : Fin m → ι) (z : Bits ι) (v : ι)
    (hv : ∀ i, tgt i ≠ v) : Circ.listFn (ccxReg ctl src tgt) z v = z v := by
  apply Circ.listFn_apply_of_not_target
  intro g hg hvt
  obtain ⟨i, hi⟩ := targets_ccxReg ctl src tgt g hg v hvt
  exact hv i hi

omit [Fintype ι] [DecidableEq ι] in
lemma targets_parityLoad {L : ℕ} (e : Bits (Fin L) → ι) (fn : Bits (Fin L) → Bool) (t : ι) :
    ∀ g ∈ Circ.parityLoad e fn t, ∀ v ∈ g.targets, v = t := by
  intro g hg v hv
  simp only [Circ.parityLoad, List.mem_map] at hg
  obtain ⟨a, -, rfl⟩ := hg
  simpa [Gate.targets] using hv

/-! ### The routing -/

/-- The routed feed bit: the bit of the selected destination, or `0`. -/
def routedBit (o : Option (Fin 3)) (x : Fin 3 → Bool) : Bool :=
  match o with
  | none => false
  | some d => x d

omit [Fintype ι] [DecidableEq ι] in
lemma targets_routeGates (sel : Bits (Fin Ls) → Fin q × Fin q) (c : Fin H) (k : Enc q) :
    ∀ g ∈ routeGates f sel c k, ∀ v ∈ g.targets,
      (∃ d, flagW f d = v) ∨ ∃ i, feedR f c i = v := by
  intro g hg v hv
  simp only [routeGates, flagLoad, List.mem_append] at hg
  rcases hg with (((hg | hg) | hg) | ((hg | hg) | hg))
  · exact Or.inl ⟨0, (targets_parityLoad _ _ _ g hg v hv).symm⟩
  · exact Or.inl ⟨1, (targets_parityLoad _ _ _ g hg v hv).symm⟩
  · exact Or.inl ⟨2, (targets_parityLoad _ _ _ g hg v hv).symm⟩
  · exact Or.inr (targets_ccxReg _ _ _ g hg v hv)
  · exact Or.inr (targets_ccxReg _ _ _ g hg v hv)
  · exact Or.inr (targets_ccxReg _ _ _ g hg v hv)

lemma listFn_flagLoad (hf : Function.Injective f) (sel : Bits (Fin Ls) → Fin q × Fin q)
    (k : Enc q) (d : Fin 3) (z : Bits ι) (hz : ∀ a, z (indS f a) = decide (z ∘ labS f = a)) :
    Circ.listFn (flagLoad f sel k d) z = Function.update z (flagW f d)
      (xor (z (flagW f d)) (decide (dest (sel (z ∘ labS f)) k = some d))) :=
  Circ.listFn_parityLoad (labS f) (indS f) _ (flagW f d) (fun a h => by simpa using hf h) z hz

/-- **Routing.** On a clean input, the routing writes the bits of the destination selected for
the resource `k` (or zeros) into the feed register and leaves the outer label unchanged. -/
lemma listFn_route (hf : Function.Injective f) (sel : Bits (Fin Ls) → Fin q × Fin q)
    (c : Fin H) (k : Enc q) (z : Bits ι)
    (hind : ∀ a, z (indS f a) = decide (z ∘ labS f = a)) (hfl : ∀ d, z (flagW f d) = false)
    (hfd : ∀ i, z (feedR f c i) = false) :
    (∀ i, Circ.listFn (routeGates f sel c k) z (feedR f c i) =
      routedBit (dest (sel (z ∘ labS f)) k) (fun d => z (dOut f c d i))) ∧
    Circ.listFn (routeGates f sel c k) z ∘ labX f = z ∘ labX f := by
  constructor
  swap
  · funext i
    simp only [Function.comp_apply]
    apply Circ.listFn_apply_of_not_target
    intro g hg hv
    rcases targets_routeGates sel c k g hg _ hv with ⟨d, hd⟩ | ⟨j, hj⟩
    · have := hf hd; simp at this
    · have := hf hj; simp at this
  intro i
  -- distinctness facts
  have hflS : ∀ (d : Fin 3) (a : Bits (Fin Ls)), flagW f d ≠ indS f a :=
    fun d a h => by simpa using hf h
  have hflL : ∀ (d : Fin 3) (j : Fin Ls), flagW f d ≠ labS f j :=
    fun d j h => by simpa using hf h
  have hfl01 : flagW f 0 ≠ flagW f 1 := fun h => by simpa using hf h
  have hfl02 : flagW f 0 ≠ flagW f 2 := fun h => by simpa using hf h
  have hfl12 : flagW f 1 ≠ flagW f 2 := fun h => by simpa using hf h
  have hflF : ∀ (d : Fin 3) (j : Fin (w c + w c)), flagW f d ≠ feedR f c j :=
    fun d j h => by simpa using hf h
  have hflO : ∀ (d d' : Fin 3) (j : Fin (w c + w c)), flagW f d ≠ dOut f c d' j :=
    fun d d' j h => by simpa using hf h
  have hOF : ∀ (d : Fin 3) (j j' : Fin (w c + w c)), dOut f c d j ≠ feedR f c j' :=
    fun d j j' h => by simpa using hf h
  have hFinj : Function.Injective (feedR f c) := fun a b h => by simpa using hf h
  -- updates at flag wires keep the selection indicators good
  have hupdL : ∀ (y : Bits ι) (d : Fin 3) (b : Bool),
      Function.update y (flagW f d) b ∘ labS f = y ∘ labS f := by
    intro y d b; funext j
    simp only [Function.comp_apply]
    rw [Function.update_of_ne (Ne.symm (hflL d j))]
  have hupdG : ∀ (y : Bits ι) (d : Fin 3) (b : Bool),
      (∀ a, y (indS f a) = decide (y ∘ labS f = a)) →
        ∀ a, Function.update y (flagW f d) b (indS f a) =
          decide (Function.update y (flagW f d) b ∘ labS f = a) := by
    intro y d b hy a
    rw [Function.update_of_ne (Ne.symm (hflS d a)), hupdL]
    exact hy a
  -- the three flag loads
  set o := dest (sel (z ∘ labS f)) k with ho
  set y0 := Circ.listFn (flagLoad f sel k 0) z with hy0
  have e0 : y0 = Function.update z (flagW f 0) (decide (o = some 0)) := by
    rw [hy0, listFn_flagLoad hf sel k 0 z hind, hfl 0, Bool.false_xor]
  have hy0G : ∀ a, y0 (indS f a) = decide (y0 ∘ labS f = a) := by
    rw [e0]; exact hupdG z 0 _ hind
  have hy0L : y0 ∘ labS f = z ∘ labS f := by rw [e0, hupdL]
  set y1 := Circ.listFn (flagLoad f sel k 1) y0 with hy1
  have e1 : y1 = Function.update y0 (flagW f 1) (decide (o = some 1)) := by
    rw [hy1, listFn_flagLoad hf sel k 1 y0 hy0G, hy0L, e0,
      Function.update_of_ne (Ne.symm hfl01), hfl 1, Bool.false_xor]
  have hy1G : ∀ a, y1 (indS f a) = decide (y1 ∘ labS f = a) := by
    rw [e1]; exact hupdG y0 1 _ hy0G
  have hy1L : y1 ∘ labS f = z ∘ labS f := by rw [e1, hupdL, hy0L]
  set y2 := Circ.listFn (flagLoad f sel k 2) y1 with hy2
  have e2 : y2 = Function.update y1 (flagW f 2) (decide (o = some 2)) := by
    rw [hy2, listFn_flagLoad hf sel k 2 y1 hy1G, hy1L, e1, e0,
      Function.update_of_ne (Ne.symm hfl12), Function.update_of_ne (Ne.symm hfl02), hfl 2,
      Bool.false_xor]
  -- values after the flag loads
  have hz1fl0 : y2 (flagW f 0) = decide (o = some 0) := by
    rw [e2, e1, e0, Function.update_of_ne hfl02, Function.update_of_ne hfl01,
      Function.update_self]
  have hz1fl1 : y2 (flagW f 1) = decide (o = some 1) := by
    rw [e2, e1, Function.update_of_ne hfl12, Function.update_self]
  have hz1fl2 : y2 (flagW f 2) = decide (o = some 2) := by
    rw [e2, Function.update_self]
  have hz1fl : ∀ d, y2 (flagW f d) = decide (o = some d) := by
    intro d
    fin_cases d
    · exact hz1fl0
    · exact hz1fl1
    · exact hz1fl2
  have hz1oth : ∀ v, (∀ d, flagW f d ≠ v) → y2 v = z v := by
    intro v hv
    rw [e2, e1, e0, Function.update_of_ne (Ne.symm (hv 2)), Function.update_of_ne (Ne.symm (hv 1)),
      Function.update_of_ne (Ne.symm (hv 0))]
  -- the copies
  have hroute : Circ.listFn (routeGates f sel c k) z =
      Circ.listFn (ccxReg (flagW f 2) (dOut f c 2) (feedR f c))
        (Circ.listFn (ccxReg (flagW f 1) (dOut f c 1) (feedR f c))
          (Circ.listFn (ccxReg (flagW f 0) (dOut f c 0) (feedR f c)) y2)) := by
    simp only [routeGates, Circ.listFn_append, Function.comp_apply, hy0, hy1, hy2]
  rw [hroute]
  have hct : ∀ d j, flagW f d ≠ feedR f c j := hflF
  have hst : ∀ d j j', dOut f c d j ≠ feedR f c j' := hOF
  set u0 := Circ.listFn (ccxReg (flagW f 0) (dOut f c 0) (feedR f c)) y2 with hu0
  set u1 := Circ.listFn (ccxReg (flagW f 1) (dOut f c 1) (feedR f c)) u0 with hu1
  have hu0F : u0 (feedR f c i) = (decide (o = some 0) && z (dOut f c 0 i)) := by
    rw [hu0, listFn_ccxReg_tgt _ _ _ hFinj (hct 0) (hst 0), hz1fl 0,
      hz1oth _ (fun d h => hflF d i h), hfd i,
      hz1oth _ (fun d h => hflO d 0 i h), Bool.false_xor]
  have hu0O : ∀ (d : Fin 3), u0 (dOut f c d i) = z (dOut f c d i) := by
    intro d
    rw [hu0, listFn_ccxReg_other _ _ _ _ _ (fun j h => hOF d i j h.symm),
      hz1oth _ (fun d' h => hflO d' d i h)]
  have hu0fl : ∀ d, u0 (flagW f d) = decide (o = some d) := by
    intro d
    rw [hu0, listFn_ccxReg_other _ _ _ _ _ (fun j h => hflF d j h.symm), hz1fl d]
  have hu1F : u1 (feedR f c i) =
      xor (decide (o = some 0) && z (dOut f c 0 i)) (decide (o = some 1) && z (dOut f c 1 i)) := by
    rw [hu1, listFn_ccxReg_tgt _ _ _ hFinj (hct 1) (hst 1), hu0F, hu0fl 1, hu0O 1]
  have hu1O : ∀ (d : Fin 3), u1 (dOut f c d i) = z (dOut f c d i) := by
    intro d
    rw [hu1, listFn_ccxReg_other _ _ _ _ _ (fun j h => hOF d i j h.symm), hu0O d]
  have hu1fl : ∀ d, u1 (flagW f d) = decide (o = some d) := by
    intro d
    rw [hu1, listFn_ccxReg_other _ _ _ _ _ (fun j h => hflF d j h.symm), hu0fl d]
  rw [listFn_ccxReg_tgt _ _ _ hFinj (hct 2) (hst 2), hu1F, hu1fl 2, hu1O 2]
  -- case analysis on the destination
  rcases ho' : o with _ | d
  · simp [routedBit]
  · fin_cases d <;> simp [routedBit]

lemma zbil_false_left {m m' : ℕ} (M : Matrix (Fin m) (Fin m') (ZMod 2)) (y : Bits (Fin m')) :
    Circ.zbil M (fun _ => false) y = 0 := by
  simp [Circ.zbil]

/-- **Routed phase.** The selected module evaluated on the routed feed register is the
destination phase of the step. -/
lemma route_phase (hf : Function.Injective f) (F : TData (Lz + Lh) q H w)
    (sel : Bits (Fin Ls) → Fin q × Fin q) (c : Fin H) (k : Enc q) (z : Bits ι)
    (hz : StepClean f c k z) :
    zquad (encQ F c k (Circ.listFn (routeGates f sel c k) z ∘ labX f))
        (Circ.listFn (routeGates f sel c k) z ∘ feedR f c) = destPh f F sel c k z := by
  obtain ⟨-, hind, hfl, hfd, -, -⟩ := hz
  obtain ⟨hfeed, hlab⟩ := listFn_route hf sel c k z hind hfl hfd
  rw [hlab]
  unfold encQ destPh
  rw [zquad_blockQ]
  have hv : Circ.listFn (routeGates f sel c k) z ∘ feedR f c =
      fun i => routedBit (dest (sel (z ∘ labS f)) k) (fun d => z (dOut f c d i)) := funext hfeed
  rw [hv]
  rcases ho : dest (sel (z ∘ labS f)) k with _ | d₀
  · simp only [routedBit, reduceCtorEq, if_false, Finset.sum_const_zero]
    exact zbil_false_left _ _
  · rw [Finset.sum_eq_single d₀]
    · rw [if_pos rfl]; rfl
    · intro d _ hd
      rw [if_neg (fun h => hd (Option.some.inj h).symm)]
    · intro h; exact absurd (Finset.mem_univ d₀) h

/-! ### Wire facts -/

omit [Fintype ι] [DecidableEq ι] in
lemma selTeleWires (hf : Function.Injective f) (c : Fin H) (k : Enc q) :
    SelTeleWiresS (feedR f c) (rRef f c k) (rOut f c k) (labX f) (indZ f) (indX f) (scW f)
      (ldW f) where
  sl := {
    hst := fun h => by simpa using hf h
    hzs := fun _ h => by simpa using hf h
    hzt := fun _ h => by simpa using hf h
    hhs := fun _ h => by simpa using hf h
    hht := fun _ h => by simpa using hf h
    hls := fun _ h => by simpa using hf h
    hlt := fun _ h => by simpa using hf h }
  ha := fun i j h => by simpa using hf h
  hr := fun i j h => by simpa using hf h
  ho := fun i j h => by simpa using hf h
  har := fun i j h => by simpa using hf h
  hao := fun i j h => by simpa using hf h
  hro := fun i j h => by simpa using hf h
  hla := fun i j h => by simpa using hf h
  hlr := fun i j h => by simpa using hf h
  hlo := fun i j h => by simpa using hf h
  hza := fun i j h => by simpa using hf h
  hzr := fun i j h => by simpa using hf h
  hzo := fun i j h => by simpa using hf h
  hea := fun i j h => by simpa using hf h
  her := fun i j h => by simpa using hf h
  heo := fun i j h => by simpa using hf h
  hsa := fun i h => by simpa using hf h
  hsr := fun i h => by simpa using hf h
  hso := fun i h => by simpa using hf h
  hta := fun i h => by simpa using hf h
  htr := fun i h => by simpa using hf h
  hto := fun i h => by simpa using hf h

/-! ### The step -/

/-- **One decoder step.** -/
theorem step_records (hf : Function.Injective f) (F : TData (Lz + Lh) q H w)
    (sel : Bits (Fin Ls) → Fin q × Fin q) (c : Fin H) (k : Enc q)
    {K : Type*} [Fintype K] [DecidableEq K] (Y : Matrix (Bits ι) K ℂ)
    (hY : ∀ z j, Y z j ≠ 0 → StepClean f c k z) :
    RecordsAre (stepCirc f F sel c k)
      (selQ (labX f) (rOut f c k) (encQ F c k) * Circ.listOp (encBell f c k) * Y)
      (phOp (destPh f F sel c k) * Y) 1 (teleWeights (w c + w c)) := by
  unfold stepCirc
  apply RecordsAre.ofList_seq
  have hRF : Circ.Frame (routeGates f sel c k) (img f (isRoute c)) := frame_routeGates sel c k
  have hBF : Circ.Frame (encBell f c k) (img f (isRes c k)) := frame_encBell c k
  have hdisj : ∀ v, img f (isRoute c) v → ¬img f (isRes c k) v :=
    img_disjoint hf (fun x hx hx' => by cases x <;> simp_all [isRoute, isRes])
  have hθ : Indep (img f (isRoute c))
      (fun z => sgn (zquad (encQ F c k (z ∘ labX f)) (z ∘ rOut f c k))) := by
    intro z z' h
    have e1 : z ∘ labX f = z' ∘ labX f :=
      funext fun i => agree_of_img hf h (PW.lx i) (by simp [isRoute])
    have e2 : z ∘ rOut f c k = z' ∘ rOut f c k :=
      funext fun i => agree_of_img hf h (PW.ro c k i) (by simp [isRoute])
    simp only [e1, e2]
  have hc1 : Circ.listOp (routeGates f sel c k) * selQ (labX f) (rOut f c k) (encQ F c k) =
      selQ (labX f) (rOut f c k) (encQ F c k) * Circ.listOp (routeGates f sel c k) :=
    (mono_id_comm_listOp hRF hθ).symm
  have hc2 : Circ.listOp (routeGates f sel c k) * Circ.listOp (encBell f c k) =
      Circ.listOp (encBell f c k) * Circ.listOp (routeGates f sel c k) :=
    listOp_comm_of_disjoint hRF hBF hdisj
  have hcomm : Circ.listOp (routeGates f sel c k) *
      (selQ (labX f) (rOut f c k) (encQ F c k) * Circ.listOp (encBell f c k) * Y) =
      selQ (labX f) (rOut f c k) (encQ F c k) * Circ.listOp (encBell f c k) *
        (Circ.listOp (routeGates f sel c k) * Y) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc1,
      Matrix.mul_assoc (selQ (labX f) (rOut f c k) (encQ F c k)), hc2]
    simp only [Matrix.mul_assoc]
  -- support of the routed input
  have hsuppR : ∀ z j, (Circ.listOp (routeGates f sel c k) * Y) z j ≠ 0 →
      (z ∘ rRef f c k = bzero ∧ z ∘ rOut f c k = bzero) ∧
        GoodSp (labX f) (indZ f) (indX f) (scW f) (ldW f) z := by
    refine supp_listOp_mul hRF (P := fun z => (z ∘ rRef f c k = bzero ∧ z ∘ rOut f c k = bzero) ∧
      GoodSp (labX f) (indZ f) (indX f) (scW f) (ldW f) z) ?_ ?_
    · intro z z' h
      have e1 : z ∘ rRef f c k = z' ∘ rRef f c k :=
        funext fun i => agree_of_img hf h (PW.rr c k i) (by simp [isRoute])
      have e2 : z ∘ rOut f c k = z' ∘ rOut f c k :=
        funext fun i => agree_of_img hf h (PW.ro c k i) (by simp [isRoute])
      have e3 : ∀ a, z (indX f a) = z' (indX f a) :=
        fun a => agree_of_img hf h (PW.ex a) (by simp [isRoute])
      have e4 : z ∘ labX f = z' ∘ labX f :=
        funext fun i => agree_of_img hf h (PW.lx i) (by simp [isRoute])
      have e5 : z (ldW f) = z' (ldW f) := agree_of_img hf h PW.ld (by simp [isRoute])
      have e6 : ∀ c, z (indZ f c) = z' (indZ f c) :=
        fun c => agree_of_img hf h (PW.ez c) (by simp [isRoute])
      have e7 : z (scW f) = z' (scW f) := agree_of_img hf h PW.sc (by simp [isRoute])
      simp only [GoodSp, GoodLd, e1, e2, e3, e4, e5, e6, e7]
    · intro z j hzj
      obtain ⟨hg, -, -, -, hr, ho⟩ := hY z j hzj
      exact ⟨⟨funext hr, funext ho⟩, hg⟩
  have hE : zeroProj (rRef f c k) (rOut f c k) * (Circ.listOp (routeGates f sel c k) * Y) =
      Circ.listOp (routeGates f sel c k) * Y := by
    unfold zeroProj
    apply mono_id_mul_eq_self
    intro z j hzj
    rw [if_pos (hsuppR z j hzj).1]
  have T := RecordsAre.teleportSelectedS (selTeleWires hf c k) (encQ F c k) hE
    (fun z j h => (hsuppR z j h).2)
  have T2 := RecordsAre.seq_ofList (gs := (routeGates f sel c k).reverse) T
  rw [hcomm]
  refine T2.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  unfold selQ phOp
  rw [listOp_conj_mono_id (routeGates_classical sel c k)]
  apply Circ.mono_id_mul_congr
  intro z j hzj
  rw [route_phase hf F sel c k z (hY z j hzj)]

end Parity

end Graded
