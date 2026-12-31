import GradedSynthesis.Precision.BinSelect
import GradedSynthesis.Closures.BitMachine.Select.ExtRead

/-!
# The mode lookup of the binary selection as a list of gates that a program can write

The selection of Eq. (41) looks up the mode for a label and a setting of the control register. The
circuit reads the lookup table with the external table read of Section 7.5. We describe this lookup
with lists of gates that our machine programs write: one decoder for the row of the label together
with the setting, then the table read for the column.

* `lookup`: the list of gates; `listFn_lookup`: it adds the mode to the two mode wires;
* `implements_around`: the lookup before and after a selection with modes gives the selection of
  Eq. (41);
* `tof_lookup_le`, `length_lookup_le`: the costs of the lookup.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 4096

namespace Graded.Paper.SuppliedListMachine

open Precision Precision.Bin

/-- **The wires of the selection of Eq. (41)**: first the control register, the label and the target
wires, then the two mode wires, the temporaries of the lookup and those of the selection. -/
abbrev SelWires (k L : ℕ) (R : Type) (t : ℕ) : Type := Precision.Bin.BW k L R t

variable {k L : ℕ} {R : Type} {t : ℕ}

/-- The row of the label together with the setting of the control register. -/
def keyB : Fin (rL L + k) → SelWires k L R t := Fin.append rowB setB

/-- The indicator for a row and a setting. -/
def keyW (a : Bits (Fin (rL L + k))) : SelWires k L R t :=
  cmbW (fun i => a (Fin.castAdd k i), fun j => a (Fin.natAdd (rL L) j))

/-- The table that we read: the mode for a row, a column and a setting. -/
def keyTab (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) (a : Bits (Fin (rL L + k)))
    (c : Bits (Fin (cL L))) (_ : Bits (Fin 0)) : Bits (Fin 2) :=
  tabRC tab (fun i => a (Fin.castAdd k i)) c fun j => a (Fin.natAdd (rL L) j)

/-- **The mode lookup**: we decode the row and the setting, read the table, and decode again. -/
def lookup (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) : List (Gate (SelWires k L R t)) :=
  Circ.decoder (rL L + k) keyB keyW ++
    Prop21.extRead (Lin := 0) (fun p => keyW p.1) colB colW wrdW auxW mdW (keyTab tab) ++
    (Circ.decoder (rL L + k) keyB keyW).reverse

lemma keyW_injective : Function.Injective (keyW (k := k) (L := L) (R := R) (t := t)) := by
  intro a b h
  have h1 := Prod.ext_iff.1 (cmbW_inj h)
  funext i
  refine Fin.addCases (fun i => congrFun h1.1 i) (fun j => congrFun h1.2 j) i

lemma keyB_ne_keyW (i : Fin (rL L + k)) (a : Bits (Fin (rL L + k))) :
    (keyB i : SelWires k L R t) ≠ keyW a := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [keyB, keyW, rowB, labB, cmbW, tmpW]
  · simp [keyB, keyW, setB, cmbW, tmpW]

/-- The wires of the table read are distinct. -/
lemma readWires : Prop21.ExtReadWires (Lin := 0)
    (fun p => (keyW p.1 : SelWires k L R t)) colB colW wrdW auxW mdW where
  hec := colW_inj
  hW := wrdW_inj
  hdst := mdW_inj
  hlc_ec i c := by simp [colB, labB, colW, tmpW]
  hg_ec p c := by simp [keyW, cmbW, colW, tmpW]
  hg_W p q := by simp [keyW, cmbW, wrdW, tmpW]
  hg_acc p := by simp [keyW, cmbW, auxW, tmpW]
  hg_dst p i := by simp [keyW, cmbW, mdW, tmpW]
  hlc_dst i j := by simp [colB, labB, mdW]
  hec_W c q := by simp [colW, wrdW, tmpW]
  hec_acc c := by simp [colW, auxW, tmpW]
  hec_dst c i := by simp [colW, mdW, tmpW]
  hW_acc q := by simp [wrdW, auxW, tmpW]
  hW_dst q i := by simp [wrdW, mdW, tmpW]
  hacc_dst i := by simp [auxW, mdW, tmpW]

lemma lookup_elem (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) :
    ∀ g ∈ (lookup tab : List (Gate (SelWires k L R t))), g.Elem := by
  intro g hg
  simp only [lookup, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact Prop21.decoder_elem _ _ _ keyW_injective keyB_ne_keyW g hg
  · exact Prop21.extRead_elem readWires _ g hg
  · exact Prop21.decoder_elem _ _ _ keyW_injective keyB_ne_keyW g hg

variable [Fintype R] [DecidableEq R]

lemma lookup_classical (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) :
    ∀ g ∈ (lookup tab : List (Gate (SelWires k L R t))), Circ.Classical g := by
  intro g hg
  simp only [lookup, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact Circ.decoder_classical _ _ _ g hg
  · exact Prop21.extRead_classical _ _ _ _ _ _ _ g hg
  · exact Circ.decoder_classical _ _ _ g hg

/-- **The mode lookup.** If its temporaries are clean, it adds the mode for the label and the
setting to the two mode wires and changes no other wire. -/
theorem listFn_lookup (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2))
    (z : Bits (SelWires k L R t)) (hz : ∀ u, z (tmpW u) = false) :
    Circ.listFn (lookup tab) z =
      regSet mdW (bxor (z ∘ mdW) (tab (z ∘ labB) (z ∘ setB))) z := by
  obtain ⟨d1, d2⟩ := Circ.listFn_decoder (rL L + k) keyB keyW keyW_injective keyB_ne_keyW z
    (fun a => hz _)
  set z₁ := Circ.listFn (Circ.decoder (rL L + k) keyB keyW) z with hz₁
  have hcol : ∀ i, z₁ (colB i) = z (colB i) := fun i =>
    d2 _ fun a => by simp [keyW, cmbW, tmpW, colB, labB]
  have hmd : ∀ i, z₁ (mdW i) = z (mdW i) := fun i => d2 _ fun a => by simp [keyW, cmbW, tmpW, mdW]
  obtain ⟨r1, r2⟩ := Prop21.listFn_extRead (Lin := 0) readWires (keyTab tab) (z ∘ keyB)
    (fun i => i.elim0) z₁
    (fun a b => (d1 a).trans (decide_eq_decide.2
      ⟨fun h => ⟨h.symm, Subsingleton.elim _ _⟩, fun h => h.1.symm⟩))
    (fun c => by rw [d2 _ fun a => by simp [keyW, cmbW, tmpW, colW]]; exact hz _)
    (fun c => by rw [d2 _ fun a => by simp [keyW, cmbW, tmpW, wrdW]]; exact hz _)
    (by rw [d2 _ fun a => by simp [keyW, cmbW, tmpW, auxW]]; exact hz _)
  have htab : ∀ i, keyTab tab (z ∘ keyB) (z₁ ∘ colB) (fun i => i.elim0) i =
      tab (z ∘ labB) (z ∘ setB) i := by
    intro i
    have h1 : z₁ ∘ colB = z ∘ colB := funext hcol
    have h2 : (fun i => (z ∘ keyB) (Fin.castAdd k i)) =
        z ∘ (rowB : Fin (rL L) → SelWires k L R t) := by
      funext i; simp [keyB]
    have h3 : (fun j => (z ∘ keyB) (Fin.natAdd (rL L) j)) =
        z ∘ (setB : Fin k → SelWires k L R t) := by
      funext j; simp [keyB]
    rw [keyTab, h1, h2, h3, tabRC, joinRC_split]
  have hread : Circ.listFn (Prop21.extRead (Lin := 0) (fun p => (keyW p.1 : SelWires k L R t)) colB
      colW wrdW auxW mdW (keyTab tab)) z₁ =
      regSet mdW (bxor (z ∘ mdW) (tab (z ∘ labB) (z ∘ setB))) z₁ := by
    funext v
    by_cases hv : ∃ i, mdW i = v
    · obtain ⟨i, rfl⟩ := hv
      rw [r1, regSet_apply_image mdW_inj, htab, hmd]
      rfl
    · rw [r2 v fun i hi => hv ⟨i, hi⟩, regSet_apply_of_not_mem _ _ _ hv]
  have hframe : Circ.Frame (Circ.decoder (rL L + k) (keyB : _ → SelWires k L R t) keyW)
      fun v => ∀ i, mdW i ≠ v := by
    refine (Circ.decoder_frame _ keyB keyW).mono ?_
    rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩) j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp [mdW, keyB, rowB, labB, setB]
    · simp [mdW, keyW, cmbW, tmpW]
  rw [lookup, Circ.listFn_append, Circ.listFn_append, Function.comp_apply, Function.comp_apply,
    ← hz₁, hread, listFn_regSet_of_frame hframe.reverse mdW (fun i h => h i rfl), hz₁,
    Circ.listFn_reverse_apply]

/-! ### The selection between two lookups -/

private lemma listFn_lookup_zeroExt (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2))
    (v : Bits (VW k L R)) :
    Circ.listFn (lookup tab) (zeroExt (iV (t := t)) v) = zeroExt iV (pf tab v) := by
  rw [listFn_lookup tab _ (fun u => zeroExt_iV_tmp v (.inl u))]
  have hlab : zeroExt (iV (t := t)) v ∘ labB = fun l => v (.inr (.inr (.inl l))) := by
    funext l; exact zeroExt_iV_inl v _
  have hset : zeroExt (iV (t := t)) v ∘ setB = fun j => v (.inr (.inl j)) := by
    funext j; exact zeroExt_iV_inl v _
  rw [hlab, hset]
  funext w
  rcases w with p | (i | u)
  · rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨i, hi⟩; simp [mdW] at hi), zeroExt_iV_inl,
      zeroExt_iV_inl]
    rfl
  · rw [show (Sum.inr (Sum.inl i) : SelWires k L R t) = mdW i from rfl, regSet_apply_image mdW_inj,
      show (mdW i : SelWires k L R t) = Sum.inr (Sum.inl i) from rfl, zeroExt_iV_md]
    simp only [bxor, Function.comp_apply]
    rw [show (mdW i : SelWires k L R t) = Sum.inr (Sum.inl i) from rfl, zeroExt_iV_md]
    rfl
  · rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨i, hi⟩; simp [mdW] at hi), zeroExt_iV_tmp,
      zeroExt_iV_tmp]

private lemma implements_lookup (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) :
    Implements (Circ.ofList (lookup (R := R) (t := t) tab)) (bemb (zeroExt (iV (t := t))))
      (bemb (pf tab)) := by
  apply implements_of_recs (Circ.recs_ofList _)
  rw [listOp_classical_mul_bemb (lookup_classical tab), bemb_mul_bemb]
  congr 1
  funext v
  exact listFn_lookup_zeroExt tab v

/-- **The selection with modes from a table.** If the circuit `cs` implements the selection with
modes on two mode wires, then the lookup, this circuit and the lookup again implement the
selection in which the control register sets the mode of every label. -/
theorem implements_around (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2))
    (Wy : Bits (Fin L) → Op R) {cs : Circ ((Fin 2 ⊕ (Fin L ⊕ R)) ⊕ Fin t)}
    (hcs : Implements cs (cleanEmb (Fin 2 ⊕ (Fin L ⊕ R)) (Fin t)) (modeSelect Wy)) :
    Implements ((Circ.ofList (lookup tab)).seq ((cs.map selMap).seq (Circ.ofList (lookup tab))))
      (cleanEmb (Fin k ⊕ (Fin L ⊕ R)) (Fin 2 ⊕ (LkT (rL L) (cL L) k ⊕ Fin t)))
      (ctlSel Wy tab) := by
  rw [cleanEmb_eq] at hcs
  have h1 := implements_lookup (R := R) (t := t) tab
  have h2 := Implements.map (wc_sel (k := k)) hcs
  have h3 := h1.seq (h2.seq h1)
  have key : bemb (pf tab) * liftOp (hV (k := k)) (modeSelect Wy) * bemb (pf tab) *
      bemb (e₂ (k := k) (L := L) (R := R)) = bemb e₂ * ctlSel Wy tab := by
    apply ext_ctlSec
    intro a y
    have s0 : bemb (e₂ (k := k) (L := L) (R := R)) * ctlSec a y = bemb (secV offMode a y) := by
      rw [ctlSec, bemb_mul_bemb]
      rfl
    have s1 : bemb (pf tab) * bemb (secV (R := R) offMode a y) = bemb (secV (tab y a) a y) := by
      rw [bemb_mul_bemb]
      congr 1
      funext r w
      rcases w with i | p
      · simp [pf, secV, offMode]
      · rfl
    have s2 : bemb (pf tab) * bemb (secV (R := R) (tab y a) a y) = bemb (secV offMode a y) := by
      rw [bemb_mul_bemb]
      congr 1
      funext r w
      rcases w with i | p
      · simp [pf, secV, offMode]
      · rfl
    calc bemb (pf tab) * liftOp hV (modeSelect Wy) * bemb (pf tab) * bemb e₂ * ctlSec a y
        = bemb (pf tab) * (liftOp hV (modeSelect Wy) *
            (bemb (pf tab) * (bemb e₂ * ctlSec a y))) := by
          simp only [Matrix.mul_assoc]
      _ = bemb (pf tab) * (bemb (secV (tab y a) a y) * modeOp (Wy y) (tab y a)) := by
          rw [s0, s1, liftOp_modeSelect_secV]
      _ = bemb (secV offMode a y) * modeOp (Wy y) (tab y a) := by
          rw [← Matrix.mul_assoc, s2]
      _ = bemb e₂ * ctlSel Wy tab * ctlSec a y := by
          rw [Matrix.mul_assoc, ctlSel, selOp2_mul_ctlSec, ← Matrix.mul_assoc, s0]
  refine (h3.cleanup key).congr_emb ?_
  rw [bemb_mul_bemb, cleanEmb]
  congr 1
  funext x w
  rcases w with p | (i | u)
  · exact zeroExt_iV_inl _ p
  · exact zeroExt_iV_md _ i
  · exact zeroExt_iV_tmp _ u

/-! ### The costs of the lookup -/

omit [Fintype R] [DecidableEq R] in
/-- The Toffoli gates of the lookup. -/
lemma tof_lookup_le (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) :
    ((lookup tab : List (Gate (SelWires k L R t))).map Gate.tof).sum ≤ 10 * (2 ^ k * 2 ^ rL L) := by
  have h1 := Prop21.tof_extRead_le (Lin := 0) (fun p => (keyW p.1 : SelWires k L R t)) colB colW
    wrdW auxW mdW (keyTab tab)
  have h2 : 2 ^ cL L ≤ 2 ^ rL L := Nat.pow_le_pow_right (by norm_num) (by simp only [rL, cL]; omega)
  have h3 : 2 ^ rL L ≤ 2 ^ k * 2 ^ rL L := Nat.le_mul_of_pos_left _ (by positivity)
  rw [lookup, List.map_append, List.map_append, List.sum_append, List.sum_append,
    List.map_reverse, List.sum_reverse, Prop21.tof_decoder, pow_add, Nat.mul_comm (2 ^ rL L)]
  omega

omit [Fintype R] [DecidableEq R] in
/-- The operations of the lookup. -/
lemma length_lookup_le (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2)) :
    ((lookup tab : List (Gate (SelWires k L R t))).length : ℝ) ≤ 130 * (2 ^ k * 2 ^ rL L) +
      192 * 2 ^ k * (2 ^ L / Real.logb 2 (2 + ((2 ^ cL L * 2 : ℕ) : ℝ))) := by
  have h1 := Prop21.length_extRead_le (Lin := 0) (fun p => (keyW p.1 : SelWires k L R t)) colB colW
    wrdW auxW mdW (keyTab tab)
  have h2 : (2 : ℝ) ^ cL L ≤ 2 ^ rL L :=
    pow_le_pow_right₀ (by norm_num) (by simp only [rL, cL]; omega)
  have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h3 : (2 : ℝ) ^ rL L ≤ 2 ^ k * 2 ^ rL L := le_mul_of_one_le_left (by positivity) hk
  have h4 : ((Circ.decoder (rL L + k) (keyB : _ → SelWires k L R t) keyW).length : ℝ) ≤
      2 * (2 ^ k * 2 ^ rL L) := by
    rw [Prop21.length_decoder]
    have : 2 * 2 ^ (rL L + k) - 1 ≤ 2 * (2 ^ k * 2 ^ rL L) := by
      rw [pow_add, Nat.mul_comm (2 ^ rL L)]; omega
    exact_mod_cast this
  -- the two logarithms differ by a factor of at most two
  set c : ℝ := 2 ^ cL L with hc
  have hc1 : 1 ≤ c := one_le_pow₀ (by norm_num)
  have h5 : 0 < Real.logb 2 (2 + c) := Real.logb_pos (by norm_num) (by linarith)
  have h6 : (((2 ^ cL L * 2 : ℕ)) : ℝ) = c * 2 := by rw [hc]; push_cast; ring
  have h7 : 0 < Real.logb 2 (2 + c * 2) := Real.logb_pos (by norm_num) (by linarith)
  have h8 : Real.logb 2 (2 + c * 2) ≤ 2 * Real.logb 2 (2 + c) := by
    have h9 : (2 : ℝ) + c * 2 ≤ (2 + c) ^ 2 := by nlinarith
    calc Real.logb 2 (2 + c * 2) ≤ Real.logb 2 ((2 + c) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h9
      _ = 2 * Real.logb 2 (2 + c) := by rw [Real.logb_pow]; norm_num
  have h9 : 2 ^ L / Real.logb 2 (2 + c) ≤ 2 * (2 ^ L / Real.logb 2 (2 + c * 2)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ h5 h7]
    have := mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ 2 ^ L)
    linarith
  have h10 : (2 : ℝ) ^ (rL L + k) * c / Real.logb 2 (2 + c) * (2 ^ 0 * ((2 : ℕ) : ℝ)) =
      2 * 2 ^ k * (2 ^ L / Real.logb 2 (2 + c)) := by
    rw [← two_pow_rL_mul_cL L, pow_add, ← hc]
    push_cast
    ring
  have h11 := mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℝ) ≤ 2 * 2 ^ k)
  rw [h10] at h1
  rw [h6, lookup, List.length_append, List.length_append, List.length_reverse]
  push_cast at h1 ⊢
  linarith

end Graded.Paper.SuppliedListMachine
