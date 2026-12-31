import GradedSynthesis.Level.ERead

/-!
# The root phase states under an external label (Section 7.5, Eq. (220))

The external label is split into a row `i` (`L_r` bits) and a column `j` (`L_c` bits), with
retained one-hot row indicators `R a = [i = a]` and column indicators `C l = [j = l]`. For fixed
matrices `F a l ∈ 𝔽₂^{w×w}` the selected phase state `|φ_{F i j}⟩` (Eq. (158)) is prepared on a
clean resource register `res` of `2w` qubits:

1. Hadamards on `res = (α, β)`;
2. controlled copies `A (a, k) = R a ∧ α_k` and `B (l, k') = C l ∧ β_{k'}` into clean registers
   (`2^{L_r} w + 2^{L_c} w` Toffoli gates);
3. the phase `(-1)^{Σ_{a,l} A_aᵀ F a l B_l} = (-1)^{αᵀ F i j β}` (Eq. (220)), applied as
   Hadamards on `B`, the rectangular binary linear map `B ⊕= M A` with the block matrix `M` of the
   `F a l` (`Gray.xorMap`, one clean auxiliary wire), and Hadamards on `B`
   (`XorLk.hReg_conj_mask`);
4. the copies undone.

* `Ext.rootMat_phase`: the bilinear form of the block matrix on the copies of one-hot indicators
  is `αᵀ F i j β`.
* `Ext.listFn_rootCopies`: the copies.
* `Ext.rootPrep_mul`: on every input with correct row and column indicators and clean copy
  registers and auxiliary wire, the circuit acts as `D_{Q} H^{⊗ 2w}` with
  `Q = blockQ (F i j)` selected by the label `(yr, yc)` (`selQ`), i.e. it prepares the selected
  phase state from a clean resource.
-/

open Matrix

namespace Graded

namespace Ext

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Lr Lc w : ℕ}

/-! ### The block matrix -/

/-- The block matrix of the root map: entry `((l, k'), (a, k))` is entry `(k, k')` of `F a l`.
Rows are the bits `(l, k')` of the column copies, columns the bits `(a, k)` of the row copies
(both enumerated by `LeafCall.rIdx`). -/
noncomputable def rootMat (Fm : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    Fin (2 ^ Lc * w) → Fin (2 ^ Lr * w) → Bool := fun i j =>
  decide (Fm (LeafCall.rIdx Lr w j).1 (LeafCall.rIdx Lc w i).1 (LeafCall.rIdx Lr w j).2
    (LeafCall.rIdx Lc w i).2 = 1)

/-- **The block phase of one-hot copies** (Eq. (220)): for copies `A (a, k) = [r₀ = a] u_k` and
`B (l, k') = [c₀ = l] v_{k'}`, the bilinear form `Bᵀ M A` of the block matrix is `uᵀ F r₀ c₀ v`. -/
lemma rootMat_phase (Fm : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2))
    (r₀ : Bits (Fin Lr)) (c₀ : Bits (Fin Lc)) (u v : Fin w → Bool) :
    zdot (fun i => decide (c₀ = (LeafCall.rIdx Lc w i).1) && v (LeafCall.rIdx Lc w i).2)
        (Gray.matVec (rootMat Fm) fun j =>
          decide (r₀ = (LeafCall.rIdx Lr w j).1) && u (LeafCall.rIdx Lr w j).2) =
      Circ.zbil (Fm r₀ c₀) u v := by
  have hin : ∀ i : Fin (2 ^ Lc * w),
      bv (Gray.matVec (rootMat Fm) (fun j =>
        decide (r₀ = (LeafCall.rIdx Lr w j).1) && u (LeafCall.rIdx Lr w j).2) i) =
      ∑ k, Fm r₀ (LeafCall.rIdx Lc w i).1 k (LeafCall.rIdx Lc w i).2 * bv (u k) := by
    intro i
    rw [Gray.matVec, Gray.bv_dot, zdot,
      Fintype.sum_equiv (LeafCall.rIdx Lr w) _ (fun p => Fm p.1 (LeafCall.rIdx Lc w i).1 p.2
        (LeafCall.rIdx Lc w i).2 * (bv (decide (r₀ = p.1)) * bv (u p.2))) (fun j => by
          simp only [rootMat, bv_decide_eq_one, bv_and])]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r₀]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  unfold zdot
  simp only [bv_and, hin]
  rw [Fintype.sum_equiv (LeafCall.rIdx Lc w) _ (fun q => bv (decide (c₀ = q.1)) * bv (v q.2) *
      ∑ k, Fm r₀ q.1 k q.2 * bv (u k)) (fun i => rfl),
    Fintype.sum_prod_type, Finset.sum_eq_single c₀]
  · simp only [decide_true, bv_true, one_mul, Circ.zbil]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

/-! ### The circuit -/

/-- The controlled copies `A (a, k) = R a ∧ res k` of the first half of the resource. -/
noncomputable def copyA (R : Bits (Fin Lr) → ι) (res : Fin (w + w) → ι)
    (A : Bits (Fin Lr) × Fin w → ι) : List (Gate ι) :=
  tofList (univL (Bits (Fin Lr) × Fin w)) (fun p => R p.1) (fun p => res (Fin.castAdd w p.2)) A

/-- The controlled copies `B (l, k') = C l ∧ res (w + k')` of the second half of the
resource. -/
noncomputable def copyB (C : Bits (Fin Lc) → ι) (res : Fin (w + w) → ι)
    (B : Bits (Fin Lc) × Fin w → ι) : List (Gate ι) :=
  tofList (univL (Bits (Fin Lc) × Fin w)) (fun q => C q.1) (fun q => res (Fin.natAdd w q.2)) B

/-- Both controlled copies. -/
noncomputable def rootCopies (R : Bits (Fin Lr) → ι) (C : Bits (Fin Lc) → ι)
    (res : Fin (w + w) → ι) (A : Bits (Fin Lr) × Fin w → ι) (B : Bits (Fin Lc) × Fin w → ι) :
    List (Gate ι) :=
  copyA R res A ++ copyB C res B

/-- **The root linear map**: `B ⊕= M A` for the block matrix `M` of the `F a l`, with block length
`max 1 ⌊log₂ b⌋` for `b = 2^{L_c} w` outputs and one auxiliary wire. -/
noncomputable def rootMap (Fm : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2))
    (A : Bits (Fin Lr) × Fin w → ι) (B : Bits (Fin Lc) × Fin w → ι) (aux : ι) : List (Gate ι) :=
  Gray.xorMap (max 1 (Nat.log 2 (2 ^ Lc * w))) (rootMat Fm) (A ∘ LeafCall.rIdx Lr w)
    (B ∘ LeafCall.rIdx Lc w) aux

/-- **The root phase preparation** (Eq. (220)): Hadamards on the resource, the controlled copies,
the block phase as Hadamards on `B` around the linear map, and the copies undone. -/
noncomputable def rootPrep (Fm : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2))
    (R : Bits (Fin Lr) → ι) (C : Bits (Fin Lc) → ι) (res : Fin (w + w) → ι)
    (A : Bits (Fin Lr) × Fin w → ι) (B : Bits (Fin Lc) × Fin w → ι) (aux : ι) : List (Gate ι) :=
  Circ.hReg res ++ rootCopies R C res A B ++ Circ.hReg (B ∘ LeafCall.rIdx Lc w) ++
    rootMap Fm A B aux ++ Circ.hReg (B ∘ LeafCall.rIdx Lc w) ++ (rootCopies R C res A B).reverse

/-- Wire assumptions for the root preparation: injective copy registers; the label bits, the
indicators, the copies and the auxiliary wire off the resource; the indicators off the copies
they control; the two copy registers disjoint from each other and from the auxiliary wire. -/
structure RootOK (yr : Fin Lr → ι) (yc : Fin Lc → ι) (R : Bits (Fin Lr) → ι)
    (C : Bits (Fin Lc) → ι) (res : Fin (w + w) → ι) (A : Bits (Fin Lr) × Fin w → ι)
    (B : Bits (Fin Lc) × Fin w → ι) (aux : ι) : Prop where
  A_inj : Function.Injective A
  B_inj : Function.Injective B
  yr_res : ∀ i k, yr i ≠ res k
  yc_res : ∀ i k, yc i ≠ res k
  R_res : ∀ a k, R a ≠ res k
  C_res : ∀ l k, C l ≠ res k
  A_res : ∀ p k, A p ≠ res k
  B_res : ∀ q k, B q ≠ res k
  aux_res : ∀ k, aux ≠ res k
  R_A : ∀ a p, R a ≠ A p
  C_A : ∀ l p, C l ≠ A p
  C_B : ∀ l q, C l ≠ B q
  A_B : ∀ p q, A p ≠ B q
  A_aux : ∀ p, A p ≠ aux
  B_aux : ∀ q, B q ≠ aux

/-- The conditions on an input of the root preparation: correct row and column indicators for
the row bits `yr` and the column bits `yc`, clean copy registers and a clean auxiliary wire. -/
def RootGood (yr : Fin Lr → ι) (yc : Fin Lc → ι) (R : Bits (Fin Lr) → ι) (C : Bits (Fin Lc) → ι)
    (A : Bits (Fin Lr) × Fin w → ι) (B : Bits (Fin Lc) × Fin w → ι) (aux : ι) (z : Bits ι) :
    Prop :=
  (∀ a, z (R a) = decide (z ∘ yr = a)) ∧ (∀ l, z (C l) = decide (z ∘ yc = l)) ∧
    (∀ p, z (A p) = false) ∧ (∀ q, z (B q) = false) ∧ z aux = false

/-! ### The copies -/

section Copies

variable {yr : Fin Lr → ι} {yc : Fin Lc → ι} {R : Bits (Fin Lr) → ι} {C : Bits (Fin Lc) → ι}
  {res : Fin (w + w) → ι} {A : Bits (Fin Lr) × Fin w → ι} {B : Bits (Fin Lc) × Fin w → ι}
  {aux : ι}

/-- **The controlled copies.** On clean copy registers, `A (a, k) ← R a ∧ res k` and
`B (l, k') ← C l ∧ res (w + k')`; no other wire changes. -/
lemma listFn_rootCopies (h : RootOK yr yc R C res A B aux) (z : Bits ι)
    (hA : ∀ p, z (A p) = false) (hB : ∀ q, z (B q) = false) :
    (∀ p, Circ.listFn (rootCopies R C res A B) z (A p) =
        (z (R p.1) && z (res (Fin.castAdd w p.2)))) ∧
      (∀ q, Circ.listFn (rootCopies R C res A B) z (B q) =
        (z (C q.1) && z (res (Fin.natAdd w q.2)))) ∧
      ∀ v, (∀ p, A p ≠ v) → (∀ q, B q ≠ v) → Circ.listFn (rootCopies R C res A B) z v = z v := by
  have hcA : ∀ p ∈ univL (Bits (Fin Lr) × Fin w), ∀ p' ∈ univL (Bits (Fin Lr) × Fin w),
      R p.1 ≠ A p' ∧ res (Fin.castAdd w p.2) ≠ A p' :=
    fun p _ p' _ => ⟨h.R_A _ _, fun e => h.A_res _ _ e.symm⟩
  have hcB : ∀ q ∈ univL (Bits (Fin Lc) × Fin w), ∀ q' ∈ univL (Bits (Fin Lc) × Fin w),
      C q.1 ≠ B q' ∧ res (Fin.natAdd w q.2) ≠ B q' :=
    fun q _ q' _ => ⟨h.C_B _ _, fun e => h.B_res _ _ e.symm⟩
  set z₁ := Circ.listFn (copyA R res A) z with hz₁
  have hfn : Circ.listFn (rootCopies R C res A B) z = Circ.listFn (copyB C res B) z₁ := by
    rw [rootCopies, Circ.listFn_append]
    rfl
  have h1A : ∀ p, z₁ (A p) = (z (R p.1) && z (res (Fin.castAdd w p.2))) := by
    intro p
    rw [hz₁, copyA, listFn_tofList _ _ _ _ hcA, hA,
      lxor_single (nodup_univL _) (mem_univL p), Bool.false_xor]
    · simp
    · intro p' _ hp'
      simp [h.A_inj.ne hp']
  have h1o : ∀ v, (∀ p, A p ≠ v) → z₁ v = z v := fun v hv =>
    listFn_tofList_of_not _ _ _ _ hcA z v fun p _ => hv p
  have h2o : ∀ v, (∀ q, B q ≠ v) → Circ.listFn (copyB C res B) z₁ v = z₁ v := fun v hv =>
    listFn_tofList_of_not _ _ _ _ hcB z₁ v fun q _ => hv q
  refine ⟨fun p => ?_, fun q => ?_, fun v hvA hvB => ?_⟩
  · rw [hfn, h2o _ fun q e => h.A_B p q e.symm, h1A]
  · rw [hfn, copyB, listFn_tofList _ _ _ _ hcB, h1o _ fun p => h.A_B p q, hB,
      lxor_single (nodup_univL _) (mem_univL q), Bool.false_xor]
    · simp only [decide_true, Bool.true_and]
      rw [h1o _ fun p e => h.C_A q.1 p e.symm, h1o _ fun p e => h.A_res p _ e]
    · intro q' _ hq'
      simp [h.B_inj.ne hq']
  · rw [hfn, h2o v hvB, h1o v hvA]

omit [Fintype ι] [DecidableEq ι] in
lemma rootCopies_classical (R : Bits (Fin Lr) → ι) (C : Bits (Fin Lc) → ι)
    (res : Fin (w + w) → ι) (A : Bits (Fin Lr) × Fin w → ι) (B : Bits (Fin Lc) × Fin w → ι) :
    ∀ x ∈ rootCopies R C res A B, Circ.Classical x := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact tofList_classical _ _ _ _ x hx
  · exact tofList_classical _ _ _ _ x hx

end Copies

/-! ### The preparation -/

section Prep

variable {yr : Fin Lr → ι} {yc : Fin Lc → ι} {R : Bits (Fin Lr) → ι} {C : Bits (Fin Lc) → ι}
  {res : Fin (w + w) → ι} {A : Bits (Fin Lr) × Fin w → ι} {B : Bits (Fin Lc) × Fin w → ι}
  {aux : ι}

/-- The block phase `(-1)^{Bᵀ M A}` of the copy registers on a basis state. -/
noncomputable def rootPh (Fm : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2))
    (A : Bits (Fin Lr) × Fin w → ι) (B : Bits (Fin Lc) × Fin w → ι) (z : Bits ι) : ℂ :=
  sgn (zdot (z ∘ (B ∘ LeafCall.rIdx Lc w))
    (Gray.matVec (rootMat Fm) (z ∘ (A ∘ LeafCall.rIdx Lr w))))

/-- The selected matrices of the root phase states: `blockQ (F i j)` for the label `(i, j)` of
`L_r + L_c` bits. -/
def rootQ (Fm : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2))
    (y : Bits (Fin (Lr + Lc))) : Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2) :=
  Parity.blockQ (Fm (y ∘ Fin.castAdd Lc) (y ∘ Fin.natAdd Lr))

omit [DecidableEq ι] in
/-- The rows of a classical gate list applied to `M` are images of rows of `M`. -/
lemma supp_listOp_classical [DecidableEq ι] {gs : List (Gate ι)}
    (h : ∀ g ∈ gs, Circ.Classical g) {K : Type*} {M : Matrix (Bits ι) K ℂ} {z : Bits ι} {k : K}
    (hz : (Circ.listOp gs * M) z k ≠ 0) : ∃ z₀, z = Circ.listFn gs z₀ ∧ M z₀ k ≠ 0 := by
  rw [Circ.listOp_classical _ h, mono_mul_apply] at hz
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  split_ifs at hb with hzb
  · exact ⟨b, hzb, right_ne_zero_of_mul hb⟩
  · exact absurd rfl hb

omit [Fintype ι] [DecidableEq ι] in
/-- The input condition of the root preparation does not read the resource. -/
lemma rootGood_indep (h : RootOK yr yc R C res A B aux) :
    Parity.Indep (fun v => ∃ k, res k = v) (RootGood yr yc R C A B aux) := by
  intro z z' hzz
  have off : ∀ v, (∀ k, res k ≠ v) → z v = z' v := fun v hv => hzz v fun ⟨k, hk⟩ => hv k hk
  have e1 : z ∘ yr = z' ∘ yr := funext fun i => off _ fun k e => h.yr_res i k e.symm
  have e2 : z ∘ yc = z' ∘ yc := funext fun i => off _ fun k e => h.yc_res i k e.symm
  have e3 : ∀ a, z (R a) = z' (R a) := fun a => off _ fun k e => h.R_res a k e.symm
  have e4 : ∀ l, z (C l) = z' (C l) := fun l => off _ fun k e => h.C_res l k e.symm
  have e5 : ∀ p, z (A p) = z' (A p) := fun p => off _ fun k e => h.A_res p k e.symm
  have e6 : ∀ q, z (B q) = z' (B q) := fun q => off _ fun k e => h.B_res q k e.symm
  have e7 : z aux = z' aux := off _ fun k e => h.aux_res k e.symm
  simp only [RootGood, e1, e2, e3, e4, e5, e6, e7]

/-- **The block phase as Hadamards around the linear map.** On inputs with a clean auxiliary
wire, Hadamards on `B`, the root linear map and Hadamards on `B` apply the phase
`(-1)^{Bᵀ M A}` (`XorLk.hReg_conj_mask`). -/
lemma hMap_mul (h : RootOK yr yc R C res A B aux)
    (Fm : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2)) {K : Type*}
    (M : Matrix (Bits ι) K ℂ) (hM : ∀ z k, M z k ≠ 0 → z aux = false) :
    Circ.listOp (Circ.hReg (B ∘ LeafCall.rIdx Lc w)) * (Circ.listOp (rootMap Fm A B aux) *
        (Circ.listOp (Circ.hReg (B ∘ LeafCall.rIdx Lc w)) * M)) =
      mono id (rootPh Fm A B) * M := by
  have hBfi : Function.Injective (B ∘ LeafCall.rIdx Lc w) :=
    h.B_inj.comp (LeafCall.rIdx Lc w).injective
  have hr0 : 0 < max 1 (Nat.log 2 (2 ^ Lc * w)) :=
    Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hM' : ∀ z k, (Circ.listOp (Circ.hReg (B ∘ LeafCall.rIdx Lc w)) * M) z k ≠ 0 →
      z aux = false :=
    Parity.supp_listOp_mul (Parity.frame_hReg _) (fun z z' hzz => by
      rw [hzz aux fun ⟨i, hi⟩ => h.B_aux _ hi]) hM
  have hX : Circ.listOp (rootMap Fm A B aux) * (Circ.listOp (Circ.hReg (B ∘ LeafCall.rIdx Lc w)) * M) =
      mono (fun z => regSet (B ∘ LeafCall.rIdx Lc w) (bxor (z ∘ (B ∘ LeafCall.rIdx Lc w))
        (Gray.matVec (rootMat Fm) (z ∘ (A ∘ LeafCall.rIdx Lr w)))) z) (fun _ => 1) *
        (Circ.listOp (Circ.hReg (B ∘ LeafCall.rIdx Lc w)) * M) := by
    rw [rootMap, Gray.listOp_xorMap]
    apply mono_mul_congr_supp
    intro z k hz
    exact ⟨Gray.listFn_xorMap hr0 hBfi (fun _ _ => h.A_B _ _) (fun _ => h.A_aux _)
      (fun _ => h.B_aux _) z (hM' z k hz), rfl⟩
  have hconj : Circ.listOp (Circ.hReg (B ∘ LeafCall.rIdx Lc w)) * mono id (rootPh Fm A B) *
      Circ.listOp (Circ.hReg (B ∘ LeafCall.rIdx Lc w)) =
      mono (fun z => regSet (B ∘ LeafCall.rIdx Lc w) (bxor (z ∘ (B ∘ LeafCall.rIdx Lc w))
        (Gray.matVec (rootMat Fm) (z ∘ (A ∘ LeafCall.rIdx Lr w)))) z) (fun _ => 1) :=
    XorLk.hReg_conj_mask hBfi (fun z => Gray.matVec (rootMat Fm) (z ∘ (A ∘ LeafCall.rIdx Lr w)))
      (fun z v => by
        show Gray.matVec (rootMat Fm) (regSet (B ∘ LeafCall.rIdx Lc w) v z ∘ (A ∘ LeafCall.rIdx Lr w)) =
          Gray.matVec (rootMat Fm) (z ∘ (A ∘ LeafCall.rIdx Lr w))
        rw [regSet_comp_of_disjoint (r := B ∘ LeafCall.rIdx Lc w) (s := A ∘ LeafCall.rIdx Lr w)
          (fun _ _ => (h.A_B _ _).symm) v z])
  rw [hX, ← hconj]
  have hHH := hReg_mul_self hBfi
  set HB := Circ.listOp (Circ.hReg (B ∘ LeafCall.rIdx Lc w)) with hHB
  calc HB * (HB * mono id (rootPh Fm A B) * HB * (HB * M)) =
        (HB * HB) * mono id (rootPh Fm A B) * (HB * HB) * M := by
          simp only [Matrix.mul_assoc]
    _ = mono id (rootPh Fm A B) * M := by rw [hHH, Matrix.one_mul, Matrix.mul_one]

/-- **The root phase preparation** (Eq. (220)). On every input with correct row and column
indicators for the row bits `yr` and the column bits `yc`, clean copy registers and a clean
auxiliary wire, the circuit acts as the label-selected preparation `D_{Q_{(i,j)}} H^{⊗ 2w}` on the
resource, with `Q_{(i,j)} = blockQ (F i j)` read on the label wires `(yr, yc)`. On a clean
resource this prepares the selected phase state `|φ_{F i j}⟩` (Eq. (158)). -/
theorem rootPrep_mul (h : RootOK yr yc R C res A B aux)
    (Fm : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2))
    {K : Type*} (E : Matrix (Bits ι) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → RootGood yr yc R C A B aux z) :
    Circ.listOp (rootPrep Fm R C res A B aux) * E =
      selQ (Fin.append yr yc) res (rootQ Fm) * Circ.listOp (Circ.hReg res) * E := by
  have hcl := rootCopies_classical R C res A B
  have hE₁ : ∀ z k, (Circ.listOp (Circ.hReg res) * E) z k ≠ 0 →
      RootGood yr yc R C A B aux z :=
    Parity.supp_listOp_mul (Parity.frame_hReg res) (rootGood_indep h) hE
  have hE₂ : ∀ z k, (Circ.listOp (rootCopies R C res A B) *
      (Circ.listOp (Circ.hReg res) * E)) z k ≠ 0 → z aux = false := by
    intro z k hz
    obtain ⟨z₀, rfl, hz₀⟩ := supp_listOp_classical hcl hz
    obtain ⟨-, -, hA, hB, ha⟩ := hE₁ z₀ k hz₀
    rw [(listFn_rootCopies h z₀ hA hB).2.2 aux (fun p => h.A_aux p) (fun q => h.B_aux q), ha]
  have hprod : Circ.listOp (rootPrep Fm R C res A B aux) * E =
      Circ.listOp (rootCopies R C res A B).reverse *
        (Circ.listOp (Circ.hReg (B ∘ LeafCall.rIdx Lc w)) * (Circ.listOp (rootMap Fm A B aux) *
          (Circ.listOp (Circ.hReg (B ∘ LeafCall.rIdx Lc w)) *
            (Circ.listOp (rootCopies R C res A B) * (Circ.listOp (Circ.hReg res) * E))))) := by
    simp only [rootPrep, Circ.listOp_append, Matrix.mul_assoc]
  rw [hprod, hMap_mul h Fm _ hE₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Parity.listOp_conj_mono_id hcl, Matrix.mul_assoc _ (Circ.listOp (Circ.hReg res)) E]
  unfold selQ
  apply Circ.mono_id_mul_congr
  intro z k hz
  obtain ⟨hR, hC, hA, hB, -⟩ := hE₁ z k hz
  obtain ⟨c1, c2, -⟩ := listFn_rootCopies h z hA hB
  have eB : Circ.listFn (rootCopies R C res A B) z ∘ (B ∘ LeafCall.rIdx Lc w) =
      fun i => decide (z ∘ yc = (LeafCall.rIdx Lc w i).1) &&
        ((z ∘ res) ∘ Fin.natAdd w) (LeafCall.rIdx Lc w i).2 := by
    funext i
    simp only [Function.comp_apply, c2, hC]
  have eA : Circ.listFn (rootCopies R C res A B) z ∘ (A ∘ LeafCall.rIdx Lr w) =
      fun j => decide (z ∘ yr = (LeafCall.rIdx Lr w j).1) &&
        ((z ∘ res) ∘ Fin.castAdd w) (LeafCall.rIdx Lr w j).2 := by
    funext j
    simp only [Function.comp_apply, c1, hR]
  have e1 : (z ∘ Fin.append yr yc) ∘ Fin.castAdd Lc = z ∘ yr := funext fun i => by simp
  have e2 : (z ∘ Fin.append yr yc) ∘ Fin.natAdd Lr = z ∘ yc := funext fun i => by simp
  have key := rootMat_phase Fm (z ∘ yr) (z ∘ yc) ((z ∘ res) ∘ Fin.castAdd w)
    ((z ∘ res) ∘ Fin.natAdd w)
  show sgn (zdot _ _) = _
  rw [eB, eA, key, rootQ, e1, e2, Parity.zquad_blockQ]

end Prep

end Ext

end Graded
