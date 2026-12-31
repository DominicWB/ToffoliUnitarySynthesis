import GradedSynthesis.Colour.Mid
import GradedSynthesis.Phys.LabelFn
import GradedSynthesis.GNode.Prep
import GradedSynthesis.Precision.Circuit
import GradedSynthesis.Bank.HTranspose

/-!
# One execution of the four-scale average on the colour wires

`exec_eq`: one execution of the scale-`σ` average in direction `a ⊕ df` with enable `k`
(`Logical.avgImpl (QT U t) ZQ σ (a ⊕ df) k`, selected over the label, the selector and the
modes) is the circuit: the coin Hadamards, the preparation of `Q_t`, the middle (`mid_eq`), the
preparation reversed and the coin Hadamards; one selected leaf call in the middle.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog Node Logical SelLeaf

/-! ### The preparation of `Q_t` outside the branch operations -/

section Logic

variable {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

lemma pres_prepT_gW (t : Fin h → Bool) :
    Pres (prepT t : Op (XQ h j CW CD)) (fun z => z gW) := by
  unfold prepT cswapOp
  refine Pres.mul (Pres_mono_perm _ _ fun z => ?_) (Pres.listOp _ _ fun z z' hz => hz _ ?_)
  · unfold cswapFn
    split_ifs with hg
    · rw [hg]; rfl
    · rfl
  · intro g hg hw
    simp only [prepGatesQ, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · simp only [Circ.cxReg, List.map_map, List.mem_map, List.mem_finRange, true_and] at hg
      obtain ⟨i, rfl⟩ := hg
      simp [Circ.cnotOf, Gate.wires, gW, pG, rG, pW, rW] at hw
    · simp only [Circ.xReg, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hg
      obtain ⟨i, -, rfl⟩ := hg
      simp [Gate.wires, gW, rG, rW] at hw
    · simp only [Circ.hReg, Circ.hLayer, List.mem_map, List.mem_ofFn] at hg
      obtain ⟨w, ⟨i, rfl⟩, rfl⟩ := hg
      simp [Gate.wires, gW, rI, rW] at hw

lemma comm_diag_of_pres {X : Type} [Fintype X] [DecidableEq X] {β : Type*} {A : Op X}
    {f : Bits X → β} (hA : Pres A f) (θ : β → ℂ) :
    Commute (Matrix.diagonal fun z => θ (f z)) A := by
  show Matrix.diagonal _ * A = A * Matrix.diagonal _
  ext r r'
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : A r r' = 0
  · rw [h, mul_zero, zero_mul]
  · rw [hA r r' h, mul_comm]

/-- **The sector sign commutes with the preparation of `Q_t`.** -/
lemma comm_ZQ_prepT (t : Fin h → Bool) : Commute (ZQ : Op (XQ h j CW CD)) (prepT t) :=
  comm_diag_of_pres (pres_prepT_gW t) (fun b => if b then -1 else 1)

lemma prepT_unitary (t : Fin h → Bool) :
    (prepT t : Op (XQ h j CW CD))ᴴ * prepT t = 1 := by
  have := prepT_mem_unitaryGroup (h := h) (j := j) (CW := CW) (CD := CD) t
  rw [Matrix.mem_unitaryGroup_iff'] at this
  rwa [star_eq_conjTranspose] at this

/-- **The branch operation of `Q_t` is that of `selT` conjugated by the preparation.** -/
lemma brImpl_QT (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool) (σ : Fin 4)
    (dm e : Bool) (b : Bits (Fin 2)) :
    brImpl (QT U t) ZQ σ dm e b =
      (liftOp Sum.inr (prepT t))ᴴ * brImpl (selT U t) ZQ σ dm e b * liftOp Sum.inr (prepT t) := by
  have hi : Function.Injective (Sum.inr : XQ h j CW CD → Unit ⊕ XQ h j CW CD) := Sum.inr_injective
  set P := (prepT t : Op (XQ h j CW CD)) with hP
  have hPP : (liftOp Sum.inr P)ᴴ * liftOp (Sum.inr : XQ h j CW CD → Unit ⊕ XQ h j CW CD) P = 1 := by
    rw [← liftOp_conjTranspose hi, ← liftOp_mul hi, prepT_unitary, liftOp_one hi]
  have hQ : liftOp (Sum.inr : XQ h j CW CD → Unit ⊕ XQ h j CW CD) (if qEn σ e b then QT U t else 1) =
      (liftOp Sum.inr P)ᴴ * liftOp Sum.inr (if qEn σ e b then selT U t else 1) *
        liftOp Sum.inr P := by
    split_ifs
    · unfold QT
      rw [liftOp_mul hi, liftOp_mul hi, liftOp_conjTranspose hi]
    · rw [liftOp_one hi, Matrix.mul_one, hPP]
  have hZ : Commute (liftOp (Sum.inr : XQ h j CW CD → Unit ⊕ XQ h j CW CD)
      (if zEn σ e b then ZQ else 1)) (liftOp Sum.inr P) := by
    split_ifs
    · show liftOp _ ZQ * liftOp _ P = liftOp _ P * liftOp _ ZQ
      rw [← liftOp_mul hi, ← liftOp_mul hi, (comm_ZQ_prepT t).eq]
    · rw [liftOp_one hi]; exact Commute.one_left _
  have hZ' : Commute (liftOp (Sum.inr : XQ h j CW CD → Unit ⊕ XQ h j CW CD)
      (if zEn σ e b then ZQ else 1)) (liftOp Sum.inr P)ᴴ := by
    rw [← liftOp_conjTranspose hi]
    split_ifs
    · show liftOp _ ZQ * liftOp _ Pᴴ = liftOp _ Pᴴ * liftOp _ ZQ
      have e := congrArg conjTranspose (comm_ZQ_prepT (h := h) (j := j) (CW := CW) (CD := CD) t).eq
      rw [conjTranspose_mul, conjTranspose_mul, ZQ_hermitian] at e
      rw [← liftOp_mul hi, ← liftOp_mul hi, hP, e]
    · rw [liftOp_one hi]; exact Commute.one_left _
  have hF : Commute (if fEn σ e b then flagFlip else (1 : Op (Unit ⊕ XQ h j CW CD)))
      (liftOp Sum.inr P) := by
    split_ifs
    · exact flagFlip_comm P
    · exact Commute.one_left _
  have hF' : Commute (if fEn σ e b then flagFlip else (1 : Op (Unit ⊕ XQ h j CW CD)))
      (liftOp Sum.inr P)ᴴ := by
    rw [← liftOp_conjTranspose hi]
    split_ifs
    · exact flagFlip_comm Pᴴ
    · exact Commute.one_left _
  unfold brImpl
  rw [hQ, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  set Pl := liftOp (Sum.inr : XQ h j CW CD → Unit ⊕ XQ h j CW CD) P
  set S := liftOp (Sum.inr : XQ h j CW CD → Unit ⊕ XQ h j CW CD) (if qEn σ e b then selT U t else 1)
  set Z := liftOp (Sum.inr : XQ h j CW CD → Unit ⊕ XQ h j CW CD) (if zEn σ e b then ZQ else 1)
  set F := (if fEn σ e b then flagFlip else (1 : Op (Unit ⊕ XQ h j CW CD)))
  split_ifs
  · -- adjoint: Q then Z after: F * (Plᴴ S Pl * Z)
    calc F * (Plᴴ * S * Pl * Z) = F * (Plᴴ * S * (Pl * Z)) := by simp only [Matrix.mul_assoc]
      _ = F * (Plᴴ * S * (Z * Pl)) := by rw [hZ.eq]
      _ = (F * Plᴴ) * (S * Z) * Pl := by simp only [Matrix.mul_assoc]
      _ = (Plᴴ * F) * (S * Z) * Pl := by rw [hF'.eq]
      _ = Plᴴ * (F * (S * Z)) * Pl := by simp only [Matrix.mul_assoc]
  · calc F * (Z * (Plᴴ * S * Pl)) = F * ((Z * Plᴴ) * S * Pl) := by simp only [Matrix.mul_assoc]
      _ = F * ((Plᴴ * Z) * S * Pl) := by rw [hZ'.eq]
      _ = (F * Plᴴ) * (Z * S) * Pl := by simp only [Matrix.mul_assoc]
      _ = (Plᴴ * F) * (Z * S) * Pl := by rw [hF'.eq]
      _ = Plᴴ * (F * (Z * S)) * Pl := by simp only [Matrix.mul_assoc]

end Logic

/-- A selection of conjugated operators is the conjugated selection. -/
lemma selOpG_conj {Lw R : Type} [Fintype Lw] [DecidableEq Lw] [Fintype R] [DecidableEq R]
    (A : Op R) (B : Bits Lw → Op R) :
    selOpG (fun b => Aᴴ * B b * A) = (liftOp Sum.inr A)ᴴ * selOpG B * liftOp Sum.inr A := by
  rw [← selOpG_mul, ← selOpG_mul, selOpG_const, liftOp_conjTranspose Sum.inr_injective,
    ← selOpG_const]

/-! ### The circuit of one execution -/

section Exec

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C] {n1 n2 n3 : ℕ}

section Defs

variable (bexp m K L h j C n1 n2 n3)

/-- The flag ⊕ coins ⊕ selected-child wires on the colour wires. -/
def gN : Fin 2 ⊕ (Unit ⊕ XQ h j (LW m) (Fin bexp)) → CWr bexp m K L h j C n1 n2 n3 :=
  fun v => nodC bexp m K L h j C n1 n2 n3 (eP v)

/-- The coin Hadamards. -/
def coinH : List (Gate (CWr bexp m K L h j C n1 n2 n3)) :=
  (Circ.hLayer (coinW 2 (Unit ⊕ XQ h j (LW m) (Fin bexp)))).map
    (Gate.map (gN bexp m K L h j C n1 n2 n3))

/-- The preparation of `Q_t`. -/
noncomputable def prepL (t : Fin h → Bool) : List (Gate (CWr bexp m K L h j C n1 n2 n3)) :=
  (prepGatesQ t ++ cswapG).map (Gate.map (qC (bexp := bexp) (m := m) (K := K) (L := L) (h := h)
    (j := j) (C := C) (n1 := n1) (n2 := n2) (n3 := n3)))

/-- **One execution of the scale-`σ` average**, logically, on the colour wires: the implemented
average in direction `a ⊕ df` with enable `k`, selected over the label, the selector and the
modes. -/
noncomputable def exT (Uf : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Op (LW m ⊕ Fin bexp))
    (t : Fin h → Bool) (df : Bool) : Op (CWr bexp m K L h j C n1 n2 n3) :=
  liftOp Sum.inl (selOpG fun c : Bits (Fin L ⊕ (Fin 4 ⊕ Fin 2)) =>
    liftOp (eP : Fin 2 ⊕ (Unit ⊕ XQ h j (LW m) (Fin bexp)) ≃ _)
      (avgImpl (QT (Uf (c ∘ Sum.inl)) t) ZQ (σOf (c ∘ Sum.inr ∘ Sum.inl))
        (xor (c (.inr (.inr 0))) df) (c (.inr (.inr 1)))))

end Defs

lemma gN_injective : Function.Injective (gN bexp m K L h j C n1 n2 n3) := by
  intro a b hab
  simp only [gN, nodC, Sum.inl.injEq, Sum.inr.injEq] at hab
  exact eP.injective hab

lemma listOp_coinH :
    Circ.listOp (coinH bexp m K L h j C n1 n2 n3) =
      liftOp (gN bexp m K L h j C n1 n2 n3) (HcG 2 (Unit ⊕ XQ h j (LW m) (Fin bexp))) := by
  rw [coinH, Circ.listOp_map gN_injective]
  rfl

lemma listOp_prepL (t : Fin h → Bool) :
    Circ.listOp (prepL bexp m K L h j C n1 n2 n3 t) =
      liftOp (qC (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C) (n1 := n1)
        (n2 := n2) (n3 := n3)) (prepT t) := by
  rw [prepL, Circ.listOp_map qC_injective, Circ.listOp_append, listOp_cswapG]
  rfl

lemma gN_eq : gN bexp m K L h j C n1 n2 n3 =
    (Sum.inl : PP bexp m L h j → CWr bexp m K L h j C n1 n2 n3) ∘
      ((Sum.inr : WN h j (LW m) ⊕ DQ h j (Fin bexp) → PP bexp m L h j) ∘
        ((eP : Fin 2 ⊕ (Unit ⊕ XQ h j (LW m) (Fin bexp)) ≃ _) : _ → _)) := rfl

lemma qC_eq : (qC (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C) (n1 := n1)
    (n2 := n2) (n3 := n3)) = gN bexp m K L h j C n1 n2 n3 ∘
      ((Sum.inr : Unit ⊕ XQ h j (LW m) (Fin bexp) → _) ∘ Sum.inr) := rfl

/-- **One execution, logically**: the coin Hadamards, the preparation, the logical middle, the
preparation reversed and the coin Hadamards. -/
theorem exT_eq (Uf : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Op (LW m ⊕ Fin bexp))
    (t : Fin h → Bool) (df : Bool) :
    exT bexp m K L h j C n1 n2 n3 Uf t df =
      Circ.listOp (coinH bexp m K L h j C n1 n2 n3) *
        (Circ.listOp (prepL bexp m K L h j C n1 n2 n3 t))ᴴ *
          midT bexp m K L h j C n1 n2 n3 Uf t df *
            Circ.listOp (prepL bexp m K L h j C n1 n2 n3 t) *
              Circ.listOp (coinH bexp m K L h j C n1 n2 n3) := by
  have hi2 : Function.Injective (Sum.inr ∘ Sum.inr :
      XQ h j (LW m) (Fin bexp) → Fin 2 ⊕ (Unit ⊕ XQ h j (LW m) (Fin bexp))) :=
    Sum.inr_injective.comp Sum.inr_injective
  have hl : Function.Injective ((Sum.inl : PP bexp m L h j → CWr bexp m K L h j C n1 n2 n3) ∘
      ((Sum.inr : WN h j (LW m) ⊕ DQ h j (Fin bexp) → PP bexp m L h j) ∘
        ((eP : Fin 2 ⊕ (Unit ⊕ XQ h j (LW m) (Fin bexp)) ≃ _) : _ → _))) := by
    rw [← gN_eq]; exact gN_injective
  unfold exT avgImpl midT
  simp only [brImpl_QT, selectOp_eq_selOpG, selOpG_conj]
  rw [listOp_coinH, listOp_prepL, qC_eq, liftOp_comp gN_injective hi2,
    liftOp_comp Sum.inr_injective Sum.inr_injective, gN_eq]
  simp only [liftOp_comp Sum.inl_injective (Sum.inr_injective.comp eP.injective),
    liftOp_comp Sum.inr_injective eP.injective, liftOp_mul eP.injective, ← selOpG_mul,
    selOpG_const, liftOp_mul Sum.inl_injective, ← liftOp_conjTranspose eP.injective,
    ← liftOp_conjTranspose Sum.inr_injective, ← liftOp_conjTranspose Sum.inl_injective,
    Matrix.mul_assoc]

lemma prep_isInvol (t : Fin h → Bool) :
    ∀ g ∈ (prepGatesQ t ++ cswapG : List (Gate (XQ h j (LW m) (Fin bexp)))), g.isInvol = true := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · simp only [prepGatesQ, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · simp only [Circ.cxReg, List.map_map, List.mem_map, List.mem_finRange, true_and] at hg
      obtain ⟨i, rfl⟩ := hg; rfl
    · simp only [Circ.xReg, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hg
      obtain ⟨i, -, rfl⟩ := hg; rfl
    · simp only [Circ.hReg, Circ.hLayer, List.mem_map, List.mem_ofFn] at hg
      obtain ⟨w, ⟨i, rfl⟩, rfl⟩ := hg; rfl
  · exact Gate.isInvol_of_classical (classical_cswapL _ _ g hg)

lemma listOp_prepL_rev (t : Fin h → Bool) :
    Circ.listOp (prepL bexp m K L h j C n1 n2 n3 t).reverse =
      (Circ.listOp (prepL bexp m K L h j C n1 n2 n3 t))ᴴ := by
  refine Amp.listOp_reverse_eq fun g hg => Gate.op_mul_self_of_isInvol g ?_
  simp only [prepL, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  rw [Gate.isInvol_map]
  exact prep_isInvol t g₀ hg₀

lemma support_liftOp_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {f : ι → κ} (hf : Function.Injective f) (M : Op ι) {Kc : Type*} {Y : Matrix (Bits κ) Kc ℂ}
    {z : Bits κ} {k : Kc} (h : (liftOp f M * Y) z k ≠ 0) :
    ∃ y, AgreeOff f z y ∧ Y y k ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [liftOp_apply hf] at hy
  by_cases hzy : AgreeOff f z y
  · exact ⟨y, hzy, fun h0 => hy (by rw [if_pos hzy, h0, mul_zero])⟩
  · rw [if_neg hzy, zero_mul] at hy
    exact absurd rfl hy

section Defs2

variable (bexp m K L h j C n3)

/-- **The gates of one execution before the call**: coin Hadamards, preparation, middle. -/
noncomputable def execPre (df : Bool) (t : Fin h → Bool) :
    List (Gate (CWr bexp m K L h j C 23 (2 * h) n3)) :=
  coinH bexp m K L h j C 23 (2 * h) n3 ++ prepL bexp m K L h j C 23 (2 * h) n3 t ++
    preMid bexp m K L h j C n3 df t

/-- **The gates of one execution after the call.** -/
noncomputable def execPost (df : Bool) (t : Fin h → Bool) :
    List (Gate (CWr bexp m K L h j C 23 (2 * h) n3)) :=
  postMid bexp m K L h j C n3 df t ++ (prepL bexp m K L h j C 23 (2 * h) n3 t).reverse ++
    coinH bexp m K L h j C 23 (2 * h) n3

end Defs2

/-- **One execution on the colour wires**: on inputs with clean computed registers and clean
mode wires, the gates before the call, the selected leaf call and the gates after it act as the
implemented average `exT`. -/
theorem exec_eq (df : Bool) (t : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) {Kc : Type*}
    (X : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) n3)) Kc ℂ)
    (hX : ∀ z k, X z k ≠ 0 → (∀ v, z (l1C bexp m K L h j C 23 (2 * h) n3 v) = false) ∧
      (∀ v, z (l2C bexp m K L h j C 23 (2 * h) n3 v) = false) ∧
      ∀ i, z (muC bexp m K L h j C 23 (2 * h) n3 i) = false) :
    Circ.listOp (execPost bexp m K L h j C n3 df t) *
        (blk (qL bexp m K L h j C 23 (2 * h) n3) (leafA bexp m K L h j C 23 n3 f V) *
          (Circ.listOp (execPre bexp m K L h j C n3 df t) * X)) =
      exT bexp m K L h j C 23 (2 * h) n3 (famU bexp m K L h j f V) t df * X := by
  have hY : ∀ z k, (Circ.listOp (prepL bexp m K L h j C 23 (2 * h) n3 t) *
      (Circ.listOp (coinH bexp m K L h j C 23 (2 * h) n3) * X)) z k ≠ 0 →
      (∀ v, z (l1C bexp m K L h j C 23 (2 * h) n3 v) = false) ∧
      (∀ v, z (l2C bexp m K L h j C 23 (2 * h) n3 v) = false) ∧
      ∀ i, z (muC bexp m K L h j C 23 (2 * h) n3 i) = false := by
    intro z k hz
    rw [listOp_prepL] at hz
    obtain ⟨y, hzy, hy⟩ := support_liftOp_mul qC_injective _ hz
    rw [listOp_coinH] at hy
    obtain ⟨x, hyx, hx⟩ := support_liftOp_mul gN_injective _ hy
    obtain ⟨h1, h2, h3⟩ := hX x k hx
    have hoff : ∀ w, (∀ a, qC (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C)
        (n1 := 23) (n2 := 2 * h) (n3 := n3) a ≠ w) →
        (∀ a, gN bexp m K L h j C 23 (2 * h) n3 a ≠ w) → z w = x w :=
      fun w h1' h2' => (hzy w (fun ⟨a, ha⟩ => h1' a ha)).trans (hyx w (fun ⟨a, ha⟩ => h2' a ha))
    refine ⟨fun v => ?_, fun v => ?_, fun i => ?_⟩
    · rw [hoff _ (fun a => by simp [qC, nodC, l1C]) (fun a => by simp [gN, nodC, l1C]), h1]
    · rw [hoff _ (fun a => by simp [qC, nodC, l2C]) (fun a => by simp [gN, nodC, l2C]), h2]
    · rw [hoff _ (fun a => by simp [qC, nodC, muC]) (fun a => by simp [gN, nodC, muC]), h3]
  rw [execPost, execPre, Circ.listOp_append, Circ.listOp_append, Circ.listOp_append,
    Circ.listOp_append]
  simp only [Matrix.mul_assoc]
  rw [mid_eq df t f V _ hY, exT_eq, listOp_prepL_rev]
  simp only [Matrix.mul_assoc]

end Exec

end Colour

end Graded
