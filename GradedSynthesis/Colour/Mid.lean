import GradedSynthesis.Colour.Branch

/-!
# The middle of one execution equals the logical middle

`mid_eq`: on inputs with clean computed registers and clean mode wires, the gates of the middle
before the call (`preMid`: branch controls, sector sign before the call, colour test, mode wires),
the selected leaf call and the gates after it (`postMid`: erasure of the mode wires, grade flip,
uncomputation of the colour test, sector sign after the call, flag flip, the two phases,
uncomputation of the branch controls) act as the logical middle `midT`: the selection over coins
and controls of the implemented branch operations `brImpl (selT …) ZQ σ m k b`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog Node Logical SelLeaf

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C] {n3 : ℕ}

lemma czA_noH : Circ.NoH (czA bexp m K L h j C n3) := by
  intro g hg
  simp only [czA, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg; rfl

lemma tailG_noH : Circ.NoH (tailG bexp m K L h j C n3) := by
  intro g hg
  simp only [tailG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> rfl

lemma outC_ne_gC (o : Fin 6) :
    outC bexp m K L h j C n3 o ≠ gC bexp m K L h j C 23 (2 * h) n3 := by
  simp [outC, l1C, gC, nodC]

lemma outC_ne_flagC (o : Fin 6) :
    outC bexp m K L h j C n3 o ≠ flagC bexp m K L h j C 23 (2 * h) n3 := by
  simp [outC, l1C, flagC, nodC]

lemma listFn_czA (y : Bits (CWr bexp m K L h j C 23 (2 * h) n3)) :
    Circ.listFn (czA bexp m K L h j C n3) y = y := rfl

lemma listPh_czA (y : Bits (CWr bexp m K L h j C 23 (2 * h) n3)) :
    Circ.listPh (czA bexp m K L h j C n3) y =
      if y (outC bexp m K L h j C n3 1) && y (gC bexp m K L h j C 23 (2 * h) n3) then -1 else 1 := by
  simp [czA, Circ.listPh, Gate.ph, czPhase]

lemma listFn_tailG (y : Bits (CWr bexp m K L h j C 23 (2 * h) n3)) :
    Circ.listFn (tailG bexp m K L h j C n3) y =
      condX (y (outC bexp m K L h j C n3 3)) (flagC bexp m K L h j C 23 (2 * h) n3) y := by
  simp only [tailG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn,
    cnotFun, if_neg (outC_ne_flagC 3)]
  cases hy : y (outC bexp m K L h j C n3 3)
  · simp [condX]
  · simp [condX, xFun]

lemma listPh_tailG (y : Bits (CWr bexp m K L h j C 23 (2 * h) n3)) :
    Circ.listPh (tailG bexp m K L h j C n3) y =
      (if y (outC bexp m K L h j C n3 5) then -1 else 1) *
        (if y (outC bexp m K L h j C n3 4) then Complex.I else 1) *
        (if y (outC bexp m K L h j C n3 2) && y (gC bexp m K L h j C 23 (2 * h) n3) then -1
          else 1) := by
  have h43 : outC bexp m K L h j C n3 4 ≠ flagC bexp m K L h j C 23 (2 * h) n3 := outC_ne_flagC 4
  have h53 : outC bexp m K L h j C n3 5 ≠ flagC bexp m K L h j C 23 (2 * h) n3 := outC_ne_flagC 5
  simp only [tailG, Circ.listPh, Gate.ph, Gate.fn, id, czPhase, phaseOn, cnotFun,
    if_neg (outC_ne_flagC 3)]
  rw [Function.update_of_ne h43, Function.update_of_ne h53]
  ring

lemma brSpec_1 (df a k : Bool) (b : Bits (Fin 2)) (s : Bits (Fin 4)) :
    brSpec df a k b s 1 = (zEn (σOf s) k b && xor a df) := rfl

lemma brSpec_2 (df a k : Bool) (b : Bits (Fin 2)) (s : Bits (Fin 4)) :
    brSpec df a k b s 2 = (zEn (σOf s) k b && !xor a df) := rfl

lemma brSpec_4 (df a k : Bool) (b : Bits (Fin 2)) (s : Bits (Fin 4)) :
    brSpec df a k b s 4 = (k && b 0 && (!b 1 || decide (σOf s = 1))) := rfl

lemma brSpec_5 (df a k : Bool) (b : Bits (Fin 2)) (s : Bits (Fin 4)) :
    brSpec df a k b s 5 = xor ((k && b 0 && (!b 1 || decide (σOf s = 1))) && xor a df)
      (k && b 0 && b 1 && decide (σOf s = 2)) := rfl

/-- The phase identity of one execution, in Boolean variables. -/
lemma phase_id (X Zb G Cc IB N2 : Bool) :
    (1 : ℂ) * ((((if xor (IB && X) N2 = true then -1 else 1) * (if IB = true then Complex.I else 1)) *
        (if (Zb && !X && xor Cc G) = true then -1 else 1)) *
      (1 * ((if (Zb && X && G) = true then -1 else 1) * 1))) =
    ((if IB = true then Complex.I else 1) * (if xor (IB && X) N2 = true then -1 else 1)) *
      (if X = true then (if (Zb && G) = true then -1 else 1)
        else (if (Zb && xor Cc G) = true then -1 else 1)) := by
  cases X <;> cases Zb <;> cases G <;> cases Cc <;> cases IB <;> cases N2 <;> simp

lemma πQ_apply_gW {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]
    (t : Fin h → Bool) (qb : Bool) (y : Bits (Unit ⊕ XQ h j CW CD)) :
    πQ t qb y (Sum.inr gW) = xor (qb && colY t y) (y (Sum.inr gW)) := by
  unfold πQ
  split_ifs with hc
  · rw [hc, xFun_self]; simp
  · simp only [Bool.not_eq_true] at hc
    rw [hc]; simp

/-- **The phase of the middle** from the values of the branch controls. -/
lemma tail_phase (df : Bool) (t : Fin h → Bool) (lz z : Bits (CWr bexp m K L h j C 23 (2 * h) n3))
    (hqe : lz (qeC bexp m K L h j C 23 n3) = qbV bexp m K L h j C 23 (2 * h) n3 z)
    (hy : yOf bexp m K L h j C 23 (2 * h) n3 lz = yOf bexp m K L h j C 23 (2 * h) n3 z)
    (h1 : lz (outC bexp m K L h j C n3 1) =
      (zbV bexp m K L h j C 23 (2 * h) n3 z && dirV bexp m K L h j C 23 (2 * h) n3 df z))
    (h2 : lz (outC bexp m K L h j C n3 2) =
      (zbV bexp m K L h j C 23 (2 * h) n3 z && !dirV bexp m K L h j C 23 (2 * h) n3 df z))
    (h4 : lz (outC bexp m K L h j C n3 4) =
      (enV bexp m K L h j C 23 (2 * h) n3 z && coinV bexp m K L h j C 23 (2 * h) n3 z 0 &&
        (!coinV bexp m K L h j C 23 (2 * h) n3 z 1 ||
          decide (sclV bexp m K L h j C 23 (2 * h) n3 z = 1))))
    (h5 : lz (outC bexp m K L h j C n3 5) =
      xor ((enV bexp m K L h j C 23 (2 * h) n3 z && coinV bexp m K L h j C 23 (2 * h) n3 z 0 &&
        (!coinV bexp m K L h j C 23 (2 * h) n3 z 1 ||
          decide (sclV bexp m K L h j C 23 (2 * h) n3 z = 1))) &&
            dirV bexp m K L h j C 23 (2 * h) n3 df z)
        (enV bexp m K L h j C 23 (2 * h) n3 z && coinV bexp m K L h j C 23 (2 * h) n3 z 0 &&
          coinV bexp m K L h j C 23 (2 * h) n3 z 1 &&
          decide (sclV bexp m K L h j C 23 (2 * h) n3 z = 2)))
    (hg : lz (gC bexp m K L h j C 23 (2 * h) n3) = z (gC bexp m K L h j C 23 (2 * h) n3)) :
    (1 : ℂ) * (Circ.listPh (tailG bexp m K L h j C n3)
        (togC bexp m K L h j C 23 n3 t (Circ.listFn (czA bexp m K L h j C n3) lz)) *
      (1 * (Circ.listPh (czA bexp m K L h j C n3) lz * 1))) =
      θT bexp m K L h j C 23 (2 * h) n3 df t z := by
  rw [listFn_czA, listPh_czA, listPh_tailG]
  unfold togC
  rw [hqe, hy]
  have e5 := condX_apply_ne (qbV bexp m K L h j C 23 (2 * h) n3 z &&
    colY t (yOf bexp m K L h j C 23 (2 * h) n3 z)) (outC_ne_gC (bexp := bexp) (m := m) (K := K)
      (L := L) (h := h) (j := j) (C := C) (n3 := n3) 5) lz
  have e4 := condX_apply_ne (qbV bexp m K L h j C 23 (2 * h) n3 z &&
    colY t (yOf bexp m K L h j C 23 (2 * h) n3 z)) (outC_ne_gC (bexp := bexp) (m := m) (K := K)
      (L := L) (h := h) (j := j) (C := C) (n3 := n3) 4) lz
  have e2 := condX_apply_ne (qbV bexp m K L h j C 23 (2 * h) n3 z &&
    colY t (yOf bexp m K L h j C 23 (2 * h) n3 z)) (outC_ne_gC (bexp := bexp) (m := m) (K := K)
      (L := L) (h := h) (j := j) (C := C) (n3 := n3) 2) lz
  have eg := condX_apply_self (qbV bexp m K L h j C 23 (2 * h) n3 z &&
    colY t (yOf bexp m K L h j C 23 (2 * h) n3 z)) (gC bexp m K L h j C 23 (2 * h) n3) lz
  have hyg : yOf bexp m K L h j C 23 (2 * h) n3 z (Sum.inr gW) =
      z (gC bexp m K L h j C 23 (2 * h) n3) := rfl
  simp only [e5, e4, e2, eg, h1, h2, h4, h5, hg]
  unfold θT θZ
  simp only [brPh_spec, πQ_apply_gW, hyg]
  exact phase_id _ _ _ _ _ _

/-! ### Frames off the child wires -/

lemma L1_frame_qL (df : Bool) :
    Circ.Frame (L1 bexp m K L h j C n3 df)
      (fun w => ¬∃ a, qL bexp m K L h j C 23 (2 * h) n3 a = w) := by
  refine (L1_frame_inp df).mono ?_
  rintro w ⟨u, rfl⟩ ⟨a, ha⟩
  rcases u with u | u
  · simp only [Sum.elim_inl, inpB, Function.comp_apply] at ha
    generalize eIB.symm u = x at ha
    rcases a with a | a <;> rcases x with x | (x | x) <;>
      simp [qL, cwC, cdC, nodC, mdC, coinC, selC] at ha
  · rcases a with a | a <;> rcases u with u | u <;> simp [qL, cwC, cdC, nodC, l1W, l1C] at ha

lemma czA_frame_qL : Circ.Frame (czA bexp m K L h j C n3)
    (fun w => ¬∃ a, qL bexp m K L h j C 23 (2 * h) n3 a = w) := by
  intro g hg w hw ⟨a, ha⟩
  simp only [czA, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> rcases a with a | a <;> simp [qL, cwC, cdC, nodC, outC, l1C, gC] at ha

lemma tailG_frame_qL : Circ.Frame (tailG bexp m K L h j C n3)
    (fun w => ¬∃ a, qL bexp m K L h j C 23 (2 * h) n3 a = w) := by
  intro g hg w hw ⟨a, ha⟩
  simp only [tailG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    rcases hw with rfl | rfl <;> rcases a with a | a <;>
    simp [qL, cwC, cdC, nodC, outC, l1C, gC, flagC] at ha

lemma flagC_not_L1 (df : Bool) :
    ¬∃ u, Sum.elim (inpB bexp m K L h j C n3) (l1W bexp m K L h j C n3 df) u =
      flagC bexp m K L h j C 23 (2 * h) n3 := by
  rintro ⟨u, hu⟩
  rcases u with u | u
  · simp only [Sum.elim_inl, inpB, Function.comp_apply] at hu
    generalize eIB.symm u = x at hu
    rcases x with x | (x | x) <;> simp [mdC, coinC, selC, flagC, nodC] at hu
  · simp [l1W, l1C, flagC, nodC] at hu

lemma gC_not_L1 (df : Bool) :
    ¬∃ u, Sum.elim (inpB bexp m K L h j C n3) (l1W bexp m K L h j C n3 df) u =
      gC bexp m K L h j C 23 (2 * h) n3 := by
  rintro ⟨u, hu⟩
  rcases u with u | u
  · simp only [Sum.elim_inl, inpB, Function.comp_apply] at hu
    generalize eIB.symm u = x at hu
    rcases x with x | (x | x) <;> simp [mdC, coinC, selC, gC, nodC] at hu
  · simp [l1W, l1C, gC, nodC] at hu

lemma offQ_togC (t : Fin h → Bool) :
    OffQ (qL bexp m K L h j C 23 (2 * h) n3) (togC bexp m K L h j C 23 n3 t) := by
  have hcond : ReadsOff (qL bexp m K L h j C 23 (2 * h) n3)
      (fun z => z (qeC bexp m K L h j C 23 n3) && colY t (yOf bexp m K L h j C 23 (2 * h) n3 z)) := by
    intro z v
    show (Function.extend _ v z _ && _) = _
    rw [yOf_extend_qL, colY_extend, extend_apply_off]
    rintro ⟨a, ha⟩
    rcases a with a | a <;> simp [qL, cwC, cdC, nodC, qeC, l1C] at ha
  have hgq : ¬∃ a, qL bexp m K L h j C 23 (2 * h) n3 a = gC bexp m K L h j C 23 (2 * h) n3 := by
    rintro ⟨a, ha⟩
    rcases a with a | a <;> simp [qL, cwC, cdC, nodC, gC] at ha
  exact offQ_condX hgq hcond

section ExtQL

variable (z : Bits (CWr bexp m K L h j C 23 (2 * h) n3)) (v : Bits (LW m ⊕ Fin bexp))

lemma extQ_selC (s : Fin 4) :
    Function.extend (qL bexp m K L h j C 23 (2 * h) n3) v z (selC bexp m K L h j C 23 (2 * h) n3 s) =
      z (selC bexp m K L h j C 23 (2 * h) n3 s) := by
  apply extend_apply_off; rintro ⟨a, ha⟩; rcases a with a | a <;> simp [qL, cwC, cdC, nodC, selC] at ha

lemma extQ_mdC (i : Fin 2) :
    Function.extend (qL bexp m K L h j C 23 (2 * h) n3) v z (mdC bexp m K L h j C 23 (2 * h) n3 i) =
      z (mdC bexp m K L h j C 23 (2 * h) n3 i) := by
  apply extend_apply_off; rintro ⟨a, ha⟩; rcases a with a | a <;> simp [qL, cwC, cdC, nodC, mdC] at ha

lemma extQ_coinC (c : Fin 2) :
    Function.extend (qL bexp m K L h j C 23 (2 * h) n3) v z (coinC bexp m K L h j C 23 (2 * h) n3 c) =
      z (coinC bexp m K L h j C 23 (2 * h) n3 c) := by
  apply extend_apply_off; rintro ⟨a, ha⟩; rcases a with a | a <;> simp [qL, cwC, cdC, nodC, coinC] at ha

lemma extQ_labC (i : Fin L) :
    Function.extend (qL bexp m K L h j C 23 (2 * h) n3) v z (labC bexp m K L h j C 23 (2 * h) n3 i) =
      z (labC bexp m K L h j C 23 (2 * h) n3 i) := by
  apply extend_apply_off; rintro ⟨a, ha⟩; rcases a with a | a <;> simp [qL, cwC, cdC, nodC, labC] at ha

end ExtQL

lemma readsOff_ctl {β : Type*} (F : Bits (Fin 4) → Bool → Bool → Bits (Fin 2) → β) :
    ReadsOff (qL bexp m K L h j C 23 (2 * h) n3)
      (fun z => F (selV bexp m K L h j C 23 (2 * h) n3 z) (z (mdC bexp m K L h j C 23 (2 * h) n3 0))
        (enV bexp m K L h j C 23 (2 * h) n3 z) (coinV bexp m K L h j C 23 (2 * h) n3 z)) := by
  intro z v
  have e1 : selV bexp m K L h j C 23 (2 * h) n3 (Function.extend (qL bexp m K L h j C 23 (2 * h) n3) v z) =
      selV bexp m K L h j C 23 (2 * h) n3 z := funext fun s => extQ_selC z v s
  have e2 : coinV bexp m K L h j C 23 (2 * h) n3 (Function.extend (qL bexp m K L h j C 23 (2 * h) n3) v z) =
      coinV bexp m K L h j C 23 (2 * h) n3 z := funext fun c => extQ_coinC z v c
  show F _ _ _ _ = F _ _ _ _
  rw [e1, e2, extQ_mdC, enV, enV, extQ_mdC]

lemma offQ_πT (t : Fin h → Bool) :
    OffQ (qL bexp m K L h j C 23 (2 * h) n3) (πT bexp m K L h j C 23 (2 * h) n3 t) := by
  have hfq : ¬∃ a, qL bexp m K L h j C 23 (2 * h) n3 a = flagC bexp m K L h j C 23 (2 * h) n3 := by
    rintro ⟨a, ha⟩
    rcases a with a | a <;> simp [qL, cwC, cdC, nodC, flagC] at ha
  have hgq : ¬∃ a, qL bexp m K L h j C 23 (2 * h) n3 a = gC bexp m K L h j C 23 (2 * h) n3 := by
    rintro ⟨a, ha⟩
    rcases a with a | a <;> simp [qL, cwC, cdC, nodC, gC] at ha
  refine offQ_condX2 hfq hgq ?_ ?_
  · exact readsOff_ctl (fun s _ k b => fEn (σOf s) k b)
  · intro z v
    have := readsOff_ctl (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C)
      (n3 := n3) (fun s _ k b => qEn (σOf s) k b) z v
    simp only at this
    show (qEn _ _ _ && colY t _) = (qEn _ _ _ && colY t _)
    rw [yOf_extend_qL, colY_extend]
    exact congrArg (· && colY t (yOf bexp m K L h j C 23 (2 * h) n3 z)) this

lemma readsOff_θT (df : Bool) (t : Fin h → Bool) :
    ReadsOff (qL bexp m K L h j C 23 (2 * h) n3) (θT bexp m K L h j C 23 (2 * h) n3 df t) := by
  intro z v
  have hc := readsOff_ctl (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C)
    (n3 := n3) (fun s a k b => (σOf s, xor a df, k, b, qEn (σOf s) k b, zEn (σOf s) k b)) z v
  simp only [Prod.mk.injEq] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  unfold θT dirV zbV qbV sclV
  rw [yOf_extend_qL, h5, h6, h1, h2, h3, h4]
  split_ifs
  · rw [readsOff_θZ]
  · rw [offQ_πQ, readsOff_θZ]

lemma labV_listFn_L1 (df : Bool) (z : Bits (CWr bexp m K L h j C 23 (2 * h) n3))
    (hz : ∀ v, z (l1C bexp m K L h j C 23 (2 * h) n3 v) = false) :
    labV bexp m K L h j C 23 (2 * h) n3 (Circ.listFn (L1 bexp m K L h j C n3 df) z) =
      labV bexp m K L h j C 23 (2 * h) n3 z := by
  funext i
  unfold labV
  exact listFn_L1_off df z hz _ (fun v => by simp [labC, l1C])

/-- **The middle of one execution is the logical middle**, on inputs with clean computed
registers and clean mode wires. -/
theorem mid_eq (df : Bool) (t : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) {Kc : Type*}
    (Y : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) n3)) Kc ℂ)
    (hY : ∀ z k, Y z k ≠ 0 → (∀ v, z (l1C bexp m K L h j C 23 (2 * h) n3 v) = false) ∧
      (∀ v, z (l2C bexp m K L h j C 23 (2 * h) n3 v) = false) ∧
      ∀ i, z (muC bexp m K L h j C 23 (2 * h) n3 i) = false) :
    Circ.listOp (postMid bexp m K L h j C n3 df t) *
        (blk (qL bexp m K L h j C 23 (2 * h) n3) (leafA bexp m K L h j C 23 n3 f V) *
          (Circ.listOp (preMid bexp m K L h j C n3 df t) * Y)) =
      midT bexp m K L h j C 23 (2 * h) n3 (famU bexp m K L h j f V) t df * Y := by
  have hq := qL_injective (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C)
    (n1 := 23) (n2 := 2 * h) (n3 := n3)
  have hL1 := L1_classical (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C)
    (n3 := n3) df
  have hL1r : ∀ g ∈ (L1 bexp m K L h j C n3 df).reverse, Circ.Classical g :=
    fun g hg => hL1 g (List.mem_reverse.1 hg)
  -- the inputs of the enabled child are clean on its registers
  have hX : ∀ z k, (Circ.listOp (czA bexp m K L h j C n3) *
      (Circ.listOp (L1 bexp m K L h j C n3 df) * Y)) z k ≠ 0 →
      (∀ v, z (l2C bexp m K L h j C 23 (2 * h) n3 v) = false) ∧
        ∀ i, z (muC bexp m K L h j C 23 (2 * h) n3 i) = false := by
    intro z k hz
    rw [Circ.listOp_eq_mono _ czA_noH] at hz
    obtain ⟨b, rfl, hb⟩ := support_mono_mul hz
    rw [Circ.listOp_classical _ hL1] at hb
    obtain ⟨c, rfl, hc⟩ := support_mono_mul hb
    obtain ⟨-, h2, h3⟩ := hY c k hc
    refine ⟨fun v => ?_, fun i => ?_⟩
    · rw [Circ.listFn_apply_of_frame (L1_frame_inp df) c _ (by
        rintro ⟨u, hu⟩
        rcases u with u | u
        · simp only [Sum.elim_inl, inpB, Function.comp_apply] at hu
          generalize eIB.symm u = x at hu
          rcases x with x | (x | x) <;> simp [mdC, coinC, selC, nodC, l2C] at hu
        · simp [l1W, l1C, l2C] at hu), h2]
    · rw [Circ.listFn_apply_of_frame (L1_frame_inp df) c _ (by
        rintro ⟨u, hu⟩
        rcases u with u | u
        · simp only [Sum.elim_inl, inpB, Function.comp_apply] at hu
          generalize eIB.symm u = x at hu
          rcases x with x | (x | x) <;> simp [mdC, coinC, selC, nodC, muC] at hu
        · simp [l1W, l1C, muC] at hu), h3]
  rw [postMid, preMid, Circ.listOp_append, Circ.listOp_append, Circ.listOp_append,
    Circ.listOp_append]
  simp only [Matrix.mul_assoc]
  rw [child_nf t f V _ hX, Circ.listOp_eq_mono _ czA_noH, Circ.listOp_eq_mono _ tailG_noH,
    Circ.listOp_classical _ hL1, Circ.listOp_classical _ hL1r,
    chain_nf hq _ Y (offQ_listFn _ (L1_frame_qL df)) (offQ_listFn _ czA_frame_qL)
      (readsOff_const _) (readsOff_listPh _ czA_frame_qL),
    midT_nf, Matrix.mul_assoc]
  refine nf_mul_eq hq ?_ (offQ_πT t) ?_ (readsOff_θT df t) Y _ hY ?_
  · exact (offQ_listFn _ (L1_frame_qL df).reverse).comp ((offQ_listFn _ tailG_frame_qL).comp
      ((offQ_togC t).comp ((offQ_listFn _ czA_frame_qL).comp (offQ_listFn _ (L1_frame_qL df)))))
  · have o0 := offQ_listFn _ (L1_frame_qL (bexp := bexp) (m := m) (K := K) (L := L) (h := h)
      (j := j) (C := C) (n3 := n3) df)
    have o1 := offQ_listFn _ (czA_frame_qL (bexp := bexp) (m := m) (K := K) (L := L) (h := h)
      (j := j) (C := C) (n3 := n3))
    have o2 := offQ_togC (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C)
      (n3 := n3) t
    have r1 := readsOff_listPh _ (czA_frame_qL (bexp := bexp) (m := m) (K := K) (L := L) (h := h)
      (j := j) (C := C) (n3 := n3))
    have r3 := readsOff_listPh _ (tailG_frame_qL (bexp := bexp) (m := m) (K := K) (L := L)
      (h := h) (j := j) (C := C) (n3 := n3))
    intro z v
    simp only [Function.comp_apply]
    rw [o0 z v, o1 _ v, o2 _ v, r3, r1]
  rintro z ⟨hl1, hl2, hmu⟩
  have hout := listFn_L1_out df z hl1
  have hoff := listFn_L1_off df z hl1
  have hy : yOf bexp m K L h j C 23 (2 * h) n3 (Circ.listFn (L1 bexp m K L h j C n3 df) z) =
      yOf bexp m K L h j C 23 (2 * h) n3 z :=
    funext fun w => hoff _ (by intro v; simp [l1C, nodC])
  have hqe : Circ.listFn (L1 bexp m K L h j C n3 df) z (qeC bexp m K L h j C 23 n3) =
      qbV bexp m K L h j C 23 (2 * h) n3 z := hout 0
  have hfe : Circ.listFn (L1 bexp m K L h j C n3 df) z (outC bexp m K L h j C n3 3) =
      fbV bexp m K L h j C 23 (2 * h) n3 z := hout 3
  refine ⟨?_, ?_, ?_⟩
  · -- the permutation
    simp only [Function.comp_apply]
    rw [listFn_czA]
    unfold togC
    rw [hqe, hy, listFn_tailG, condX_apply_ne _ (outC_ne_gC 3), hfe,
      listFn_condX_comm (L1_frame_inp df).reverse (flagC_not_L1 df),
      listFn_condX_comm (L1_frame_inp df).reverse (gC_not_L1 df), Circ.listFn_reverse_apply]
    rfl
  · -- the phase
    have hg : Circ.listFn (L1 bexp m K L h j C n3 df) z (gC bexp m K L h j C 23 (2 * h) n3) =
        z (gC bexp m K L h j C 23 (2 * h) n3) :=
      hoff (gC bexp m K L h j C 23 (2 * h) n3) (fun v => by simp [gC, l1C, nodC])
    simp only [Function.comp_apply]
    exact tail_phase df t _ z hqe hy (hout 1) (hout 2) (hout 4) (hout 5) hg
  · -- the child operator
    show achild bexp m K L h j C 23 n3 t f V (Circ.listFn (czA bexp m K L h j C n3)
      (Circ.listFn (L1 bexp m K L h j C n3 df) z)) = _
    rw [listFn_czA]
    unfold achild AT
    rw [labV_listFn_L1 df z hl1, hqe, hy]

end Colour

end Graded
