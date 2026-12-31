import GradedSynthesis.Closures.BitMachine.Compiler.PolyWalsh
import GradedSynthesis.Walsh.FieldCirc
import GradedSynthesis.Walsh.WordCirc
import GradedSynthesis.Walsh.WordGates
import GradedSynthesis.Walsh.Lemma41
import GradedSynthesis.Closures.BitMachine.Select.WalshWrap
import GradedSynthesis.Closures.BitMachine.Select.BankChoice
import GradedSynthesis.Closures.BitMachine.Select.AreaBound
import GradedSynthesis.Closures.BitMachine.BankDet.DistGraphMath
import GradedSynthesis.Closures.BitMachine.BankDet.BinRouteCirc
import GradedSynthesis.Bank.Fallback

/-!
# Computable-field Walsh coherent seed family and deterministic Lemma 6.2 schedule banks

Bridges the computable algebraic and combinatorial constructions of Section 8 to the abstract
`Prop21.CoherentSeedFam` and `Prop21.ScheduleBanks` interfaces:

1. **Computable-field coherent Walsh gate lists (`polyRedL`, `polyMulAddL`, `polyEvL`,
   `polyFullW`, `polySwEquiv`, `polyFullWFin`) and `polyWalshCoherentSeedFam`:**
   Replaces the noncomputable reduction columns `Walsh.redCol` in `Walsh.FieldCirc` / `Walsh.WG`
   with the pure computable bitmask reduction columns `CompilerMath.kfRedCol` modulo
   `CompilerMath.minIrredMask`, proves `polyFullW_noT`, `length_polyFullW`, and
   `listOp_polyFullW_mul`, and instantiates `polyWalshCoherentSeedFam : Prop21.CoherentSeedFam`
   with explicit computable scratch wire equivalence `polySwEquiv` and `polyWalsh_absSupply`.
2. **Deterministic Lemma 6.2 schedule banks (`U0_det`, `detBankBundle`, `detScheduleBanks`):**
   Exports the non-existential explicit-parameter version of `BankDet.distBank_spec`, defines the
   pure computable cutoff `U0_det : ℕ` and pure computable `detBankBundle : Prop21.BankFamily`
   using `BankDet.distBank (1 / 1000 : ℚ)` + `BankDet.binRouterOf` for `U0_det ≤ Depth.uu l j`
   and `Bank.binBank` + `Bank.binRouter` (`Bank.fallback_bank`) below `U0_det`, and instantiates
   `detScheduleBanks : Prop21.ScheduleBanks` via `Prop21.area_bound_of_cutoff`.
-/

open Matrix Finset
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded.CompileV3

/-! ## Part 1: Computable-field Walsh arithmetic, coherent gate list, and `polyWalshCoherentSeedFam` -/

section PolyFieldArith

lemma kfPhi_zero {q : ℕ} (hq : q ≠ 0) :
    CompilerMath.kfPhi q hq (fun _ => false) = 0 := by
  rw [CompilerMath.kfPhi_eq]
  simp

/-- Product in `KF q hq = AdjoinRoot (irredPoly q)` expressed via the binary convolution. -/
lemma kfPhi_mul {q : ℕ} (hq : q ≠ 0) (x y : Bits (Fin q)) :
    CompilerMath.kfPhi q hq x * CompilerMath.kfPhi q hq y =
      ∑ k : Fin (q + q),
        Walsh.convVal x y k • (AdjoinRoot.root (CompilerMath.irredPoly q)) ^ (k : ℕ) := by
  symm
  calc (∑ k : Fin (q + q),
          Walsh.convVal x y k • (AdjoinRoot.root (CompilerMath.irredPoly q)) ^ (k : ℕ) :
          CompilerMath.KF q hq)
      = ∑ k : Fin (q + q), ∑ i : Fin q, ∑ j : Fin q,
          (if (i : ℕ) + j = k then bv (x i) * bv (y j) else 0) •
            (AdjoinRoot.root (CompilerMath.irredPoly q)) ^ (k : ℕ) := by
        simp only [Walsh.convVal, Finset.sum_smul]
    _ = ∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin (q + q),
          (if (i : ℕ) + j = k then bv (x i) * bv (y j) else 0) •
            (AdjoinRoot.root (CompilerMath.irredPoly q)) ^ (k : ℕ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin q, ∑ j : Fin q,
          (bv (x i) * bv (y j)) •
            (AdjoinRoot.root (CompilerMath.irredPoly q)) ^ ((i : ℕ) + j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single (Walsh.kIdx' i j)]
        · simp [Walsh.kIdx']
        · intro k _ hk
          rw [if_neg, zero_smul]
          intro h
          exact hk (Fin.ext h.symm)
        · simp
    _ = CompilerMath.kfPhi q hq x * CompilerMath.kfPhi q hq y := by
        rw [CompilerMath.kfPhi_eq, CompilerMath.kfPhi_eq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_smul_comm, ← pow_add]

/-- Multiply-add in coordinates of `KF q hq` using the computable reduction columns
`CompilerMath.kfRedCol`. -/
lemma kfPhi_mulAdd {q : ℕ} (hq : q ≠ 0) (x y h a h' : Bits (Fin q))
    (hh : ∀ b, bv (h' b) =
      bv (h b) + bv (a b) + ∑ k, bv (CompilerMath.kfRedCol q b k) * Walsh.convVal x y k) :
    CompilerMath.kfPhi q hq h' =
      CompilerMath.kfPhi q hq h + CompilerMath.kfPhi q hq a +
        CompilerMath.kfPhi q hq x * CompilerMath.kfPhi q hq y := by
  rw [kfPhi_mul, CompilerMath.kfPhi_eq, CompilerMath.kfPhi_eq, CompilerMath.kfPhi_eq]
  simp only [hh, add_smul, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← CompilerMath.sum_kfRedCol hq k, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_comm]

end PolyFieldArith

section PolyMulAdd

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}

/-- Pure computable reduction layer `h_b ⊕= ⊕_k R_{bk} c_k` using `CompilerMath.kfRedCol q`. -/
def polyRedL (c : Fin (q + q) → ι) (h : Fin q → ι) : List (Gate ι) :=
  (List.finRange (q + q)).flatMap fun k => (List.finRange q).flatMap fun b =>
    if CompilerMath.kfRedCol q b k then [Gate.cnot (c k) (h b)] else []

/-- Pure computable multiply-add step `h ⊕= a + x y` in `𝔽₂[X]/(minIrredMask q)` through clean
convolution register `c`. -/
def polyMulAddL (x y : Fin q → ι) (c : Fin (q + q) → ι) (h a : Fin q → ι) : List (Gate ι) :=
  Walsh.convL x y c ++ (polyRedL c h ++ Walsh.addL a h)

lemma mem_polyRedL {c : Fin (q + q) → ι} {h : Fin q → ι} {g : Gate ι} :
    g ∈ polyRedL c h ↔
      ∃ k b, CompilerMath.kfRedCol q b k = true ∧ g = Gate.cnot (c k) (h b) := by
  simp only [polyRedL, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, b, hg⟩
    split_ifs at hg with hr
    · exact ⟨k, b, hr, List.mem_singleton.1 hg⟩
    · exact (List.not_mem_nil hg).elim
  · rintro ⟨k, b, hr, rfl⟩
    exact ⟨k, b, by simp [hr]⟩

lemma classical_polyMulAddL (x y : Fin q → ι) (c : Fin (q + q) → ι) (h a : Fin q → ι) :
    ∀ g ∈ polyMulAddL x y c h a, Circ.Classical g := by
  intro g hg
  simp only [polyMulAddL, List.mem_append] at hg
  rcases hg with hg | hg | hg
  · obtain ⟨_, _, rfl⟩ := Walsh.mem_convL.1 hg; trivial
  · obtain ⟨_, _, -, rfl⟩ := mem_polyRedL.1 hg; trivial
  · obtain ⟨_, rfl⟩ := Walsh.mem_addL.1 hg; trivial

lemma targets_polyMulAddL {x y : Fin q → ι} {c : Fin (q + q) → ι} {h a : Fin q → ι} {g : Gate ι}
    (hg : g ∈ polyMulAddL x y c h a) {v : ι} (hv : v ∈ g.targets) :
    (∃ k, c k = v) ∨ ∃ b, h b = v := by
  simp only [polyMulAddL, List.mem_append] at hg
  rcases hg with hg | hg | hg
  · obtain ⟨_, _, rfl⟩ := Walsh.mem_convL.1 hg
    simp only [Gate.targets, List.mem_singleton] at hv
    exact Or.inl ⟨_, hv.symm⟩
  · obtain ⟨_, _, -, rfl⟩ := mem_polyRedL.1 hg
    simp only [Gate.targets, List.mem_singleton] at hv
    exact Or.inr ⟨_, hv.symm⟩
  · obtain ⟨_, rfl⟩ := Walsh.mem_addL.1 hg
    simp only [Gate.targets, List.mem_singleton] at hv
    exact Or.inr ⟨_, hv.symm⟩

lemma bv_listFn_polyRedAdd {c : Fin (q + q) → ι} {h a : Fin q → ι} (hhi : Function.Injective h)
    (hch : ∀ k b, c k ≠ h b) (hah : ∀ b b', a b ≠ h b') (z : Bits ι) (b : Fin q) :
    bv (Circ.listFn (polyRedL c h ++ Walsh.addL a h) z (h b)) =
      bv (z (h b)) + bv (z (a b)) + ∑ k, bv (CompilerMath.kfRedCol q b k) * bv (z (c k)) := by
  rw [Walsh.bv_listFn_xor]
  · rw [List.map_append, List.sum_append, add_assoc, add_comm ((List.map _ (polyRedL c h)).sum)]
    congr 2
    · unfold Walsh.addL
      rw [List.map_map, ← Fin.sum_univ_def, Finset.sum_eq_single b]
      · simp [Gate.targets, Walsh.xval]
      · intro b' _ hb'
        simp only [Function.comp_apply, Gate.targets, List.mem_singleton]
        rw [if_neg]
        intro h'
        exact hb' (hhi h').symm
      · simp
    · unfold polyRedL
      rw [List.map_flatMap, Walsh.sum_flatMap', ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [List.map_flatMap, Walsh.sum_flatMap', ← Fin.sum_univ_def, Finset.sum_eq_single b]
      · cases hr : CompilerMath.kfRedCol q b k
        · simp [Gate.targets, Walsh.xval]
        · simp [Gate.targets, Walsh.xval]
      · intro b' _ hb'
        split_ifs with hr
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Gate.targets, List.mem_singleton]
          rw [if_neg]
          intro h'
          exact hb' (hhi h').symm
        · simp
      · simp
  · intro g hg
    simp only [List.mem_append] at hg
    rcases hg with hg | hg
    · obtain ⟨k, b', -, rfl⟩ := mem_polyRedL.1 hg
      exact hch k b'
    · obtain ⟨b', rfl⟩ := Walsh.mem_addL.1 hg
      exact hah b' b'
  · intro g hg g' hg' v hv
    simp only [List.mem_append] at hg hg'
    have ht : ∀ w ∈ g'.targets, ∃ b', h b' = w := by
      intro w hw
      rcases hg' with hg' | hg'
      · obtain ⟨_, b', -, rfl⟩ := mem_polyRedL.1 hg'
        simp only [Gate.targets, List.mem_singleton] at hw
        exact ⟨b', hw.symm⟩
      · obtain ⟨b', rfl⟩ := Walsh.mem_addL.1 hg'
        simp only [Gate.targets, List.mem_singleton] at hw
        exact ⟨b', hw.symm⟩
    intro hvt
    obtain ⟨b', hb'⟩ := ht v hvt
    rcases hg with hg | hg
    · obtain ⟨k, _, -, rfl⟩ := mem_polyRedL.1 hg
      simp only [Walsh.xctl, List.mem_singleton] at hv
      subst hv
      exact hch k b' hb'.symm
    · obtain ⟨b'', rfl⟩ := Walsh.mem_addL.1 hg
      simp only [Walsh.xctl, List.mem_singleton] at hv
      subst hv
      exact hah b'' b' hb'.symm

/-- Action of one computable multiply-add step on a clean convolution register. -/
theorem kfPhi_listFn_polyMulAddL (hq : q ≠ 0) {x y : Fin q → ι} {c : Fin (q + q) → ι}
    {h a : Fin q → ι} (hw : Walsh.MulAddOK x y c h a) (z : Bits ι)
    (hc0 : ∀ k, z (c k) = false) :
    CompilerMath.kfPhi q hq (Circ.listFn (polyMulAddL x y c h a) z ∘ h) =
      CompilerMath.kfPhi q hq (z ∘ h) + CompilerMath.kfPhi q hq (z ∘ a) +
        CompilerMath.kfPhi q hq (z ∘ x) * CompilerMath.kfPhi q hq (z ∘ y) := by
  apply kfPhi_mulAdd hq
  intro b
  set z₁ := Circ.listFn (Walsh.convL x y c) z with hz₁
  have hmul : Circ.listFn (polyMulAddL x y c h a) z =
      Circ.listFn (polyRedL c h ++ Walsh.addL a h) z₁ := by
    simp only [polyMulAddL, Circ.listFn_append, Function.comp_apply, hz₁]
  have hconv : ∀ v, (∀ k, c k ≠ v) → z₁ v = z v := fun v hv =>
    Circ.listFn_apply_of_not_target z v fun g hg ht => by
      obtain ⟨_, _, rfl⟩ := Walsh.mem_convL.1 hg
      simp only [Gate.targets, List.mem_singleton] at ht
      exact hv _ ht.symm
  simp only [Function.comp_apply, hmul]
  rw [bv_listFn_polyRedAdd hw.h_inj hw.c_h hw.a_h z₁ b, hconv (h b) (fun k => hw.c_h k b),
    hconv (a b) (fun k hk => hw.a_c b k hk.symm)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hz₁, Walsh.bv_listFn_convL hw.c_inj hw.x_c hw.y_c z k, hc0 k, bv_false, zero_add]

lemma length_polyMulAddL_le (x y : Fin q → ι) (c : Fin (q + q) → ι) (h a : Fin q → ι) :
    (polyMulAddL x y c h a).length ≤ 3 * q * q + q := by
  have h1 : (Walsh.convL x y c).length = q * q := by
    simp [Walsh.convL, List.length_flatMap]
  have h2 : (polyRedL c h).length ≤ (q + q) * q := by
    unfold polyRedL
    rw [List.length_flatMap]
    have hrow : ∀ k : Fin (q + q), ((List.finRange q).flatMap fun b =>
        if CompilerMath.kfRedCol q b k then [Gate.cnot (c k) (h b)] else []).length ≤ q := by
      intro k
      rw [List.length_flatMap]
      calc ((List.finRange q).map fun b =>
            (if CompilerMath.kfRedCol q b k then [Gate.cnot (c k) (h b)] else []).length).sum
          ≤ ((List.finRange q).map fun _ => 1).sum := by
            apply List.sum_le_sum
            intro b _
            split_ifs <;> simp
        _ = q := by simp
    calc ((List.finRange (q + q)).map fun k => ((List.finRange q).flatMap fun b =>
          if CompilerMath.kfRedCol q b k then [Gate.cnot (c k) (h b)] else []).length).sum
        ≤ ((List.finRange (q + q)).map fun _ => q).sum := List.sum_le_sum fun k _ => hrow k
      _ = (q + q) * q := by simp
  have h3 : (Walsh.addL a h).length = q := by simp [Walsh.addL]
  simp only [polyMulAddL, List.length_append, h1, h3]
  nlinarith

lemma tof_polyMulAddL (x y : Fin q → ι) (c : Fin (q + q) → ι) (h a : Fin q → ι) :
    ((polyMulAddL x y c h a).map Gate.tof).sum = q * q := by
  have h1 : ((Walsh.convL x y c).map Gate.tof).sum = q * q := by
    have hall : (Walsh.convL x y c).map Gate.tof = (Walsh.convL x y c).map fun _ => 1 :=
      List.map_congr_left fun g hg => by obtain ⟨_, _, rfl⟩ := Walsh.mem_convL.1 hg; rfl
    have hlen : (Walsh.convL x y c).length = q * q := by simp [Walsh.convL, List.length_flatMap]
    rw [hall, List.map_const', List.sum_replicate, smul_eq_mul, mul_one, hlen]
  have h2 : ((polyRedL c h).map Gate.tof).sum = 0 := by
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
    obtain ⟨_, _, -, rfl⟩ := mem_polyRedL.1 hg
    rfl
  have h3 : ((Walsh.addL a h).map Gate.tof).sum = 0 := by
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
    obtain ⟨_, rfl⟩ := Walsh.mem_addL.1 hg
    rfl
  simp only [polyMulAddL, List.map_append, List.sum_append, h1, h2, h3, add_zero]

end PolyMulAdd

section PolyHorner

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}

/-- Pure computable Horner evaluation in `𝔽₂[X]/(minIrredMask q)`: computes
`H 0 ⊕= ∑_{j < m} A_j x^j` using value registers `H` and clean convolution registers `C`. -/
def polyEvL (x : Fin q → ι) : (m : ℕ) → (Fin m → Fin q → ι) →
    (Fin (m + 1) → Fin q → ι) → (Fin m → Fin (q + q) → ι) → List (Gate ι)
  | 0, _, _, _ => []
  | m + 1, A, H, C => polyEvL x m (A ∘ Fin.succ) (H ∘ Fin.succ) (C ∘ Fin.succ) ++
      polyMulAddL x (H 1) (C 0) (H 0) (A 0)

lemma classical_polyEvL (x : Fin q → ι) : ∀ (m : ℕ) (A : Fin m → Fin q → ι)
    (H : Fin (m + 1) → Fin q → ι) (C : Fin m → Fin (q + q) → ι),
    ∀ g ∈ polyEvL x m A H C, Circ.Classical g
  | 0, _, _, _ => by simp [polyEvL]
  | m + 1, A, H, C => by
    intro g hg
    simp only [polyEvL, List.mem_append] at hg
    rcases hg with hg | hg
    · exact classical_polyEvL x m _ _ _ g hg
    · exact classical_polyMulAddL x (H 1) (C 0) (H 0) (A 0) g hg

lemma targets_polyEvL (x : Fin q → ι) : ∀ (m : ℕ) (A : Fin m → Fin q → ι)
    (H : Fin (m + 1) → Fin q → ι) (C : Fin m → Fin (q + q) → ι) (g : Gate ι),
    g ∈ polyEvL x m A H C → ∀ v ∈ g.targets, (∃ i b, H i b = v) ∨ ∃ j k, C j k = v
  | 0, _, _, _, g, hg => by simp [polyEvL] at hg
  | m + 1, A, H, C, g, hg => by
    intro v hv
    simp only [polyEvL, List.mem_append] at hg
    rcases hg with hg | hg
    · rcases targets_polyEvL x m _ _ _ g hg v hv with ⟨i, b, h⟩ | ⟨j, k, h⟩
      · exact Or.inl ⟨_, b, h⟩
      · exact Or.inr ⟨_, k, h⟩
    · rcases targets_polyMulAddL hg hv with ⟨k, h⟩ | ⟨b, h⟩
      · exact Or.inr ⟨0, k, h⟩
      · exact Or.inl ⟨0, b, h⟩

lemma listFn_polyEvL_of_not {x : Fin q → ι} {m : ℕ} {A : Fin m → Fin q → ι}
    {H : Fin (m + 1) → Fin q → ι} {C : Fin m → Fin (q + q) → ι} (z : Bits ι) (v : ι)
    (hH : ∀ i b, H i b ≠ v) (hC : ∀ j k, C j k ≠ v) :
    Circ.listFn (polyEvL x m A H C) z v = z v := by
  apply Circ.listFn_apply_of_not_target
  intro g hg hv
  rcases targets_polyEvL x m A H C g hg v hv with ⟨i, b, h⟩ | ⟨j, k, h⟩
  · exact hH i b h
  · exact hC j k h

private theorem kfPhi_polyEvL_aux (hq : q ≠ 0) [Fact (Irreducible (CompilerMath.irredPoly q))]
    {x : Fin q → ι} {m : ℕ} {A : Fin m → Fin q → ι}
    {H : Fin (m + 1) → Fin q → ι} {C : Fin m → Fin (q + q) → ι} (hw : Walsh.HornerOK x A H C)
    (z : Bits ι) (hH : ∀ i b, z (H i b) = false) (hC : ∀ j k, z (C j k) = false) :
    CompilerMath.kfPhi q hq (Circ.listFn (polyEvL x m A H C) z ∘ H 0) =
      Walsh.polyEval (fun j => CompilerMath.kfPhi q hq (z ∘ A j))
        (CompilerMath.kfPhi q hq (z ∘ x)) := by
  induction m generalizing z with
  | zero =>
    have h0 : z ∘ H 0 = fun _ => false := funext fun b => hH 0 b
    simp only [polyEvL, Circ.listFn_nil, id_eq]
    show CompilerMath.kfPhi q hq (z ∘ H 0) = _
    rw [h0, kfPhi_zero]
    simp [Walsh.polyEval]
  | succ m ih =>
    rw [polyEvL, Circ.listFn_append, Function.comp_apply]
    set z' := Circ.listFn (polyEvL x m (A ∘ Fin.succ) (H ∘ Fin.succ) (C ∘ Fin.succ)) z with hz'
    have hih := ih hw.tail z (fun i b => hH _ b) (fun j k => hC _ k)
    rw [← hz'] at hih
    have hfr : ∀ v, (∀ i b, H (Fin.succ i) b ≠ v) → (∀ j k, C (Fin.succ j) k ≠ v) → z' v = z v :=
      fun v h1 h2 => listFn_polyEvL_of_not z v h1 h2
    have hH0 : ∀ b, z' (H 0 b) = z (H 0 b) := fun b =>
      hfr _ (fun i b' h => Fin.succ_ne_zero i (hw.H_inj _ _ _ _ h).1)
        fun j k h => hw.H_C _ _ _ _ h.symm
    have hC0 : ∀ k, z' (C 0 k) = z (C 0 k) := fun k =>
      hfr _ (fun i b' h => hw.H_C _ _ _ _ h)
        fun j k' h => Fin.succ_ne_zero j (hw.C_inj _ _ _ _ h).1
    have hA0 : z' ∘ A 0 = z ∘ A 0 := funext fun b =>
      hfr _ (fun i b' h => hw.A_H _ _ _ _ h.symm) fun j k h => hw.A_C _ _ _ _ h.symm
    have hx : z' ∘ x = z ∘ x := funext fun b =>
      hfr _ (fun i b' h => hw.x_H _ _ _ h.symm) fun j k h => hw.x_C _ _ _ h.symm
    rw [kfPhi_listFn_polyMulAddL hq hw.step z' (fun k => (hC0 k).trans (hC 0 k))]
    have h0 : z' ∘ H 0 = fun _ => false := funext fun b => (hH0 b).trans (hH 0 b)
    have h1 : (H 1 : Fin q → ι) = (H ∘ Fin.succ) 0 := rfl
    rw [h0, kfPhi_zero, zero_add, hA0, hx, h1, hih]
    simp only [Walsh.polyEval, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
      pow_succ, Function.comp_apply]
    rw [Finset.mul_sum]
    apply congrArg (CompilerMath.kfPhi q hq (z ∘ A 0) + ·)
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize CompilerMath.kfPhi q hq (z ∘ x) = X
    generalize CompilerMath.kfPhi q hq (z ∘ A j.succ) = Y
    ring

/-- Computable Horner evaluation computes `∑_j A_j x^j` in `KF q hq`. -/
theorem kfPhi_polyEvL (hq : q ≠ 0) {x : Fin q → ι} {m : ℕ} {A : Fin m → Fin q → ι}
    {H : Fin (m + 1) → Fin q → ι} {C : Fin m → Fin (q + q) → ι} (hw : Walsh.HornerOK x A H C)
    (z : Bits ι) (hH : ∀ i b, z (H i b) = false) (hC : ∀ j k, z (C j k) = false) :
    haveI : Fact (Irreducible (CompilerMath.irredPoly q)) := ⟨CompilerMath.irredPoly_irreducible hq⟩
    CompilerMath.kfPhi q hq (Circ.listFn (polyEvL x m A H C) z ∘ H 0) =
      Walsh.polyEval (fun j => CompilerMath.kfPhi q hq (z ∘ A j))
        (CompilerMath.kfPhi q hq (z ∘ x)) :=
  letI : Fact (Irreducible (CompilerMath.irredPoly q)) := ⟨CompilerMath.irredPoly_irreducible hq⟩
  kfPhi_polyEvL_aux hq hw z hH hC

/-- Output bit `0` of `H 0` after `polyEvL` equals `kfBit (polyEval a x)`. -/
theorem bv_polyEvL_bit (hq : q ≠ 0) {x : Fin q → ι} {m : ℕ} {A : Fin m → Fin q → ι}
    {H : Fin (m + 1) → Fin q → ι} {C : Fin m → Fin (q + q) → ι} (hw : Walsh.HornerOK x A H C)
    (z : Bits ι) (hH : ∀ i b, z (H i b) = false) (hC : ∀ j k, z (C j k) = false) :
    haveI : Fact (Irreducible (CompilerMath.irredPoly q)) := ⟨CompilerMath.irredPoly_irreducible hq⟩
    bv (Circ.listFn (polyEvL x m A H C) z (H 0 ⟨0, Nat.pos_of_ne_zero hq⟩)) =
      CompilerMath.kfBit q hq
        (Walsh.polyEval (fun j => CompilerMath.kfPhi q hq (z ∘ A j))
          (CompilerMath.kfPhi q hq (z ∘ x))) := by
  haveI : Fact (Irreducible (CompilerMath.irredPoly q)) := ⟨CompilerMath.irredPoly_irreducible hq⟩
  rw [← kfPhi_polyEvL hq hw z hH hC, CompilerMath.kfBit_kfPhi]
  rfl

lemma length_polyEvL_le (x : Fin q → ι) : ∀ (m : ℕ) (A : Fin m → Fin q → ι)
    (H : Fin (m + 1) → Fin q → ι) (C : Fin m → Fin (q + q) → ι),
    (polyEvL x m A H C).length ≤ m * (3 * q * q + q)
  | 0, _, _, _ => by simp [polyEvL]
  | m + 1, A, H, C => by
    rw [polyEvL, List.length_append]
    have h1 := length_polyEvL_le x m (A ∘ Fin.succ) (H ∘ Fin.succ) (C ∘ Fin.succ)
    have h2 := length_polyMulAddL_le x (H 1) (C 0) (H 0) (A 0)
    nlinarith

lemma tof_polyEvL (x : Fin q → ι) : ∀ (m : ℕ) (A : Fin m → Fin q → ι)
    (H : Fin (m + 1) → Fin q → ι) (C : Fin m → Fin (q + q) → ι),
    ((polyEvL x m A H C).map Gate.tof).sum = m * (q * q)
  | 0, _, _, _ => by simp [polyEvL]
  | m + 1, A, H, C => by
    rw [polyEvL, List.map_append, List.sum_append, tof_polyEvL x m, tof_polyMulAddL]
    ring

end PolyHorner

section PolyWordGates

open Walsh Walsh.WG

variable (u β t : ℕ)

/-- Pure computable Horner evaluation of layer `ℓ` at the data wires. -/
def polyEvW (ℓ : Fin (8 * t + 1)) : List (Gate (Ww u β t)) :=
  polyEvL (dataW u β t) (2 * t) (seedW u β t ℓ) (hW u β t) (cW u β t)

variable (hq : u + β ≠ 0)

/-- Pure computable controlled sign layer `ℓ` enabled by `enW k`. -/
def polySgW (ℓ : Fin (8 * t + 1)) (k : Fin 2) : List (Gate (Ww u β t)) :=
  polyEvW u β t ℓ ++ [Gate.cz (enW u β t k) (hW u β t 0 (bit0 u β hq))] ++
    (polyEvW u β t ℓ).reverse

/-- Pure computable step `i`: forward layer `i` and adjoint layer `N - i`. -/
def polyStepW (i : Fin (8 * t + 1)) : List (Gate (Ww u β t)) :=
  polySgW u β t hq i 0 ++ polySgW u β t hq (Fin.rev i) 1

/-- Pure computable alternating body of the coherent Walsh word circuit. -/
def polyBodyW : List (Gate (Ww u β t)) :=
  zigC (Circ.hReg (dataW u β t)) ((List.finRange (8 * t + 1)).map (polyStepW u β t hq))

/-- Pure computable coherent circuit of `CompilerMath.polyWalshUB u β hq t` on `Walsh.WG.Ww u β t`. -/
def polyFullW : List (Gate (Ww u β t)) :=
  encW u β t ++ polyBodyW u β t hq ++ (encW u β t).reverse

lemma classical_polyEvW (ℓ : Fin (8 * t + 1)) : ∀ g ∈ polyEvW u β t ℓ, Circ.Classical g :=
  classical_polyEvL _ _ _ _ _

/-- Every gate of `polyFullW` is `T`-free (`Gate.NoT`), hence legalizable via `Gate.legal`. -/
theorem polyFullW_noT : ∀ g ∈ polyFullW u β t hq, g.NoT := by
  intro g hg
  simp only [polyFullW, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact (encW_classical u β t g hg).noT
  · rcases mem_zigC _ _ hg with hg | ⟨l, hl, hg⟩
    · obtain ⟨_, rfl⟩ := mem_hReg hg
      trivial
    · simp only [List.mem_map, List.mem_finRange, true_and] at hl
      obtain ⟨i, rfl⟩ := hl
      simp only [polyStepW, polySgW, List.mem_append, List.mem_singleton, List.mem_reverse] at hg
      rcases hg with ((hg | hg) | hg) | ((hg | hg) | hg)
      · exact (classical_polyEvW u β t _ g hg).noT
      · subst hg; trivial
      · exact (classical_polyEvW u β t _ g hg).noT
      · exact (classical_polyEvW u β t _ g hg).noT
      · subst hg; trivial
      · exact (classical_polyEvW u β t _ g hg).noT
  · exact (encW_classical u β t g hg).noT

lemma length_polyStepW (i : Fin (8 * t + 1)) :
    (polyStepW u β t hq i).length ≤ 8 * t * (3 * (u + β) * (u + β) + (u + β)) + 2 := by
  have h1 := length_polyEvL_le (dataW u β t) (2 * t) (seedW u β t i) (hW u β t) (cW u β t)
  have h2 := length_polyEvL_le (dataW u β t) (2 * t) (seedW u β t (Fin.rev i)) (hW u β t)
    (cW u β t)
  simp only [polyStepW, polySgW, polyEvW, List.length_append, List.length_reverse,
    List.length_singleton]
  have e : 8 * t * (3 * (u + β) * (u + β) + (u + β)) =
      4 * (2 * t * (3 * (u + β) * (u + β) + (u + β))) := by ring
  omega

/-- Exact same gate-count bound as `Walsh.WG.length_fullW`. -/
theorem length_polyFullW : (polyFullW u β t hq).length ≤ opW t (u + β) := by
  have hz := length_zigC_le (Circ.hReg (dataW u β t))
    (8 * t * (3 * (u + β) * (u + β) + (u + β)) + 2)
    ((List.finRange (8 * t + 1)).map (polyStepW u β t hq)) (by
      intro g hg
      simp only [List.mem_map, List.mem_finRange, true_and] at hg
      obtain ⟨i, rfl⟩ := hg
      exact length_polyStepW u β t hq i)
  simp only [List.length_map, List.length_finRange, length_hReg, Nat.add_sub_cancel] at hz
  simp only [polyFullW, polyBodyW, List.length_append, List.length_reverse, encW, List.length_cons,
    List.length_nil, opW]
  omega

/-- Sign layer `ℓ` of the computable-field word on the data wires. -/
private noncomputable def polySx (ω : Bits (Fin (rW u β t))) (ℓ : Fin (8 * t + 1)) : Op (Dw u β) :=
  haveI : Fact (Irreducible (CompilerMath.irredPoly (u + β))) :=
    ⟨CompilerMath.irredPoly_irreducible hq⟩
  letI : Fintype (CompilerMath.KF (u + β) hq) := CompilerMath.kfFintype hq
  letI : DecidableEq (CompilerMath.KF (u + β) hq) := CompilerMath.kfDecidableEq hq
  reindex (wireBits u β).symm (wireBits u β).symm
    (signMat (CompilerMath.kfPhi (u + β) hq) (CompilerMath.kfBit (u + β) hq)
      (seedEquiv (CompilerMath.kfPhi (u + β) hq) (8 * t) (2 * t) ω ℓ))

private lemma polySx_eq (ω : Bits (Fin (rW u β t))) (ℓ : Fin (8 * t + 1)) :
    haveI : Fact (Irreducible (CompilerMath.irredPoly (u + β))) :=
      ⟨CompilerMath.irredPoly_irreducible hq⟩
    letI : Fintype (CompilerMath.KF (u + β) hq) := CompilerMath.kfFintype hq
    letI : DecidableEq (CompilerMath.KF (u + β) hq) := CompilerMath.kfDecidableEq hq
    polySx u β t hq ω ℓ = diagonal fun y => sgnL (CompilerMath.kfBit (u + β) hq)
      (seedEquiv (CompilerMath.kfPhi (u + β) hq) (8 * t) (2 * t) ω ℓ)
      (CompilerMath.kfPhi (u + β) hq (wireBits u β y)) := by
  haveI : Fact (Irreducible (CompilerMath.irredPoly (u + β))) :=
    ⟨CompilerMath.irredPoly_irreducible hq⟩
  letI : Fintype (CompilerMath.KF (u + β) hq) := CompilerMath.kfFintype hq
  letI : DecidableEq (CompilerMath.KF (u + β) hq) := CompilerMath.kfDecidableEq hq
  rw [polySx, reindex_apply, Equiv.symm_symm, signMat, submatrix_diagonal_equiv]
  rfl

private lemma listOp_polySgW (ℓ : Fin (8 * t + 1)) (k : Fin 2) :
    Circ.listOp (polySgW u β t hq ℓ k) = mono id fun z => czPhase (enW u β t k)
      (hW u β t 0 (bit0 u β hq)) (Circ.listFn (polyEvW u β t ℓ) z) := by
  have hcz : Circ.listOp [Gate.cz (enW u β t k) (hW u β t 0 (bit0 u β hq))] =
      mono id (czPhase (enW u β t k) (hW u β t 0 (bit0 u β hq))) := by
    simp only [Circ.listOp, Matrix.one_mul]
    rw [Gate.op_eq_mono _ rfl]
    rfl
  rw [polySgW, Circ.listOp_append, Circ.listOp_append, hcz, ← Matrix.mul_assoc,
    Parity.listOp_conj_mono_id (classical_polyEvW u β t ℓ)]

private lemma czPhase_polyEvW (ℓ : Fin (8 * t + 1)) (k : Fin 2) (x : Bits (Pw u β t)) :
    haveI : Fact (Irreducible (CompilerMath.irredPoly (u + β))) :=
      ⟨CompilerMath.irredPoly_irreducible hq⟩
    letI : Fintype (CompilerMath.KF (u + β) hq) := CompilerMath.kfFintype hq
    letI : DecidableEq (CompilerMath.KF (u + β) hq) := CompilerMath.kfDecidableEq hq
    czPhase (enW u β t k) (hW u β t 0 (bit0 u β hq))
        (Circ.listFn (polyEvW u β t ℓ) (Sum.elim x (bgS u β t (x ∘ Sum.inl)))) =
      if enV (x ∘ Sum.inl) k then
        sgnL (CompilerMath.kfBit (u + β) hq)
          (seedEquiv (CompilerMath.kfPhi (u + β) hq) (8 * t) (2 * t) ((x ∘ Sum.inr) ∘ Sum.inl) ℓ)
          (CompilerMath.kfPhi (u + β) hq (wireBits u β ((x ∘ Sum.inr) ∘ Sum.inr)))
      else 1 := by
  haveI : Fact (Irreducible (CompilerMath.irredPoly (u + β))) :=
    ⟨CompilerMath.irredPoly_irreducible hq⟩
  letI : Fintype (CompilerMath.KF (u + β) hq) := CompilerMath.kfFintype hq
  letI : DecidableEq (CompilerMath.KF (u + β) hq) := CompilerMath.kfDecidableEq hq
  set z : Bits (Ww u β t) := Sum.elim x (bgS u β t (x ∘ Sum.inl)) with hz
  have hen : Circ.listFn (polyEvW u β t ℓ) z (enW u β t k) = enV (x ∘ Sum.inl) k := by
    rw [polyEvW, listFn_polyEvL_of_not z _ (fun _ _ => by simp [hW, enW])
      (fun _ _ => by simp [cW, enW])]
    rfl
  have hbit := bv_polyEvL_bit hq (hornerOK u β t ℓ) z (fun _ _ => rfl) (fun _ _ => rfl)
  have hA : (fun j => CompilerMath.kfPhi (u + β) hq (z ∘ seedW u β t ℓ j)) =
      seedEquiv (CompilerMath.kfPhi (u + β) hq) (8 * t) (2 * t) ((x ∘ Sum.inr) ∘ Sum.inl) ℓ := rfl
  have hX : z ∘ dataW u β t = wireBits u β ((x ∘ Sum.inr) ∘ Sum.inr) := rfl
  rw [hA, hX] at hbit
  unfold czPhase
  rw [hen]
  unfold sgnL
  rw [← polyEvW] at hbit
  rw [← hbit, sgn_bv]
  cases enV (x ∘ Sum.inl) k
  · simp
  · simp only [Bool.true_and, if_true]
    rfl

private lemma listOp_polySgW_mul (ℓ : Fin (8 * t + 1)) (k : Fin 2) :
    Circ.listOp (polySgW u β t hq ℓ k) * E1 u β t =
      E1 u β t * msBlk fun μ ω => if enV μ k then polySx u β t hq ω ℓ else 1 := by
  haveI : Fact (Irreducible (CompilerMath.irredPoly (u + β))) :=
    ⟨CompilerMath.irredPoly_irreducible hq⟩
  letI : Fintype (CompilerMath.KF (u + β) hq) := CompilerMath.kfFintype hq
  letI : DecidableEq (CompilerMath.KF (u + β) hq) := CompilerMath.kfDecidableEq hq
  rw [listOp_polySgW, E1, Walsh.mono_id_mul_bemb]
  congr 1
  have hdiag : (fun μ ω => if enV μ k then polySx u β t hq ω ℓ else 1) = fun μ ω => diagonal fun y =>
      if enV μ k then sgnL (CompilerMath.kfBit (u + β) hq)
        (seedEquiv (CompilerMath.kfPhi (u + β) hq) (8 * t) (2 * t) ω ℓ)
        (CompilerMath.kfPhi (u + β) hq (wireBits u β y)) else 1 := by
    funext μ ω
    split_ifs
    · exact polySx_eq u β t hq ω ℓ
    · exact diagonal_one.symm
  rw [hdiag, msBlk_diagonal]
  congr 1
  funext x
  exact czPhase_polyEvW u β t hq ℓ k x

private noncomputable def polyStepF (i : Fin (8 * t + 1)) (μ : Bits (Fin 2))
    (ω : Bits (Fin (rW u β t))) : Op (Dw u β) :=
  (if enV μ 1 then polySx u β t hq ω (Fin.rev i) else 1) *
    (if enV μ 0 then polySx u β t hq ω i else 1)

private lemma listOp_polyStepW_mul (i : Fin (8 * t + 1)) :
    Circ.listOp (polyStepW u β t hq i) * E1 u β t =
      E1 u β t * msBlk (polyStepF u β t hq i) := by
  rw [polyStepW, Circ.listOp_append, Matrix.mul_assoc, listOp_polySgW_mul, ← Matrix.mul_assoc,
    listOp_polySgW_mul, Matrix.mul_assoc, msBlk_mul]
  rfl

private lemma listOp_polyBodyW_mul :
    Circ.listOp (polyBodyW u β t hq) * E1 u β t = E1 u β t * msBlk fun μ ω =>
      zig (Hx u β) ((List.finRange (8 * t + 1)).map fun i => polyStepF u β t hq i μ ω) := by
  rw [polyBodyW, listOp_zigC_mul (listOp_hReg_mul u β t) (polyStepW u β t hq)
    (fun i => msBlk (polyStepF u β t hq i)) (listOp_polyStepW_mul u β t hq)]
  rw [show (List.finRange (8 * t + 1)).map (fun i => msBlk (polyStepF u β t hq i)) =
    ((List.finRange (8 * t + 1)).map (polyStepF u β t hq)).map msBlk by rw [List.map_map]; rfl,
    zig_msBlk]
  simp only [List.map_map]
  rfl

private lemma polyWalshUB_eq_zig (ω : Bits (Fin (rW u β t))) :
    CompilerMath.polyWalshUB u β hq t ω = zig (Hx u β) (List.ofFn fun i => polySx u β t hq ω i) := by
  haveI : Fact (Irreducible (CompilerMath.irredPoly (u + β))) :=
    ⟨CompilerMath.irredPoly_irreducible hq⟩
  letI : Fintype (CompilerMath.KF (u + β) hq) := CompilerMath.kfFintype hq
  letI : DecidableEq (CompilerMath.KF (u + β) hq) := CompilerMath.kfDecidableEq hq
  rw [CompilerMath.polyWalshUB, CompilerMath.polyWalshWord, seedWord, word_eq_zig, reindexHom_zig,
    List.map_ofFn]
  rfl

private lemma polyWalshUB_conjTranspose_eq_zig (ω : Bits (Fin (rW u β t))) :
    (CompilerMath.polyWalshUB u β hq t ω)ᴴ =
      zig (Hx u β) (List.ofFn fun i => polySx u β t hq ω (Fin.rev i)) := by
  haveI : Fact (Irreducible (CompilerMath.irredPoly (u + β))) :=
    ⟨CompilerMath.irredPoly_irreducible hq⟩
  letI : Fintype (CompilerMath.KF (u + β) hq) := CompilerMath.kfFintype hq
  letI : DecidableEq (CompilerMath.KF (u + β) hq) := CompilerMath.kfDecidableEq hq
  rw [CompilerMath.polyWalshUB, conjTranspose_reindex, CompilerMath.polyWalshWord, seedWord,
    word_conjTranspose, reindexHom_zig, List.map_ofFn]
  rfl

private lemma zig_polyStepF (μ : Bits (Fin 2)) (ω : Bits (Fin (rW u β t))) :
    zig (Hx u β) ((List.finRange (8 * t + 1)).map fun i => polyStepF u β t hq i μ ω) =
      modeOp (CompilerMath.polyWalshUB u β hq t ω) μ := by
  rw [← List.ofFn_eq_map]
  unfold polyStepF modeOp
  by_cases hf : μ 0 = true ∧ μ 1 = false
  · have h0 : enV μ 0 = true := by simp [enV, hf.1, hf.2]
    have h1 : enV μ 1 = false := by simp [enV, hf.1, hf.2]
    rw [if_pos hf, polyWalshUB_eq_zig]
    simp only [h0, h1, if_true, Bool.false_eq_true, if_false, Matrix.one_mul]
  · by_cases ha : μ 0 = false ∧ μ 1 = true
    · have h0 : enV μ 0 = false := by simp [enV, ha.1, ha.2]
      have h1 : enV μ 1 = true := by simp [enV, ha.1, ha.2]
      rw [if_neg hf, if_pos ha, polyWalshUB_conjTranspose_eq_zig]
      simp only [h0, h1, if_true, Bool.false_eq_true, if_false, Matrix.mul_one]
    · have h0 : enV μ 0 = false := by
        simp only [enV, if_true]
        cases h0' : μ 0 <;> cases h1' : μ 1 <;> simp_all
      have h1 : enV μ 1 = false := by
        simp only [enV, show (1 : Fin 2) ≠ 0 by decide, if_false]
        cases h0' : μ 0 <;> cases h1' : μ 1 <;> simp_all
      rw [if_neg hf, if_neg ha]
      simp only [h0, h1, Bool.false_eq_true, if_false, Matrix.mul_one]
      rw [List.ofFn_const, zig_replicate_one, show 8 * t = 2 * (4 * t) by ring, Hx_pow_even]

/-- **Coherent matrix action of `polyFullW`** on clean scratch: implements
`modeSelect (CompilerMath.polyWalshUB u β hq t)` exactly with all scratch wires restored. -/
theorem listOp_polyFullW_mul :
    Circ.listOp (polyFullW u β t hq) * cleanEmb (Pw u β t) (Sw u β t) =
      cleanEmb (Pw u β t) (Sw u β t) * modeSelect (CompilerMath.polyWalshUB u β hq t) := by
  rw [polyFullW, Circ.listOp_append, Circ.listOp_append, Matrix.mul_assoc, Matrix.mul_assoc,
    listOp_encW_mul, listOp_polyBodyW_mul, ← Matrix.mul_assoc, listOp_encW_rev_mul,
    modeSelect_eq_msBlk]
  congr 2
  funext μ ω
  exact zig_polyStepF u β t hq μ ω

end PolyWordGates

/-! ### Explicit computable scratch-wire equivalence and `polyWalshCoherentSeedFam` -/

section CoherentSeedFamInst

/-- Explicit computable equivalence between `Walsh.WG.Sw u β t` and
`Fin ((6 * t + 1) * (u + β) + 2)`:
* `Sum.inl k` maps to `k.1` (`0` or `1`),
* `Sum.inr (Sum.inl (i, b))` maps to `2 + (i.1 * (u + β) + b.1)`,
* `Sum.inr (Sum.inr (j, k))` maps to
  `2 + ((2 * t + 1) * (u + β) + (j.1 * ((u + β) + (u + β)) + k.1))`. -/
def polySwEquiv (u β t : ℕ) : Walsh.WG.Sw u β t ≃ Fin ((6 * t + 1) * (u + β) + 2) :=
  let eH : Fin (2 * t + 1) × Fin (u + β) ≃ Fin ((2 * t + 1) * (u + β)) := finProdFinEquiv
  let eC : Fin (2 * t) × Fin ((u + β) + (u + β)) ≃ Fin ((2 * t) * ((u + β) + (u + β))) :=
    finProdFinEquiv
  let eHC := (Equiv.sumCongr eH eC).trans finSumFinEquiv
  let eAll := (Equiv.sumCongr (Equiv.refl (Fin 2)) eHC).trans finSumFinEquiv
  eAll.trans (finCongr (by ring))

@[simp] lemma polySwEquiv_en_val (u β t : ℕ) (k : Fin 2) :
    (polySwEquiv u β t (Sum.inl k)).1 = k.1 := by
  simp [polySwEquiv]

@[simp] lemma polySwEquiv_h_val (u β t : ℕ) (i : Fin (2 * t + 1)) (b : Fin (u + β)) :
    (polySwEquiv u β t (Sum.inr (Sum.inl (i, b)))).1 = 2 + (i.1 * (u + β) + b.1) := by
  simp [polySwEquiv, finProdFinEquiv_apply_val]; ring

@[simp] lemma polySwEquiv_c_val (u β t : ℕ) (j : Fin (2 * t)) (k : Fin ((u + β) + (u + β))) :
    (polySwEquiv u β t (Sum.inr (Sum.inr (j, k)))).1 =
      2 + ((2 * t + 1) * (u + β) + (j.1 * ((u + β) + (u + β)) + k.1)) := by
  simp [polySwEquiv, finProdFinEquiv_apply_val]; ring

/-- Pure computable elementary coherent gate list for `polyWalshUB` with `Fin`-indexed scratch
wires (`polySwEquiv`). -/
def polyFullWFin (u β t : ℕ) (hq : u + β ≠ 0) :
    List (Gate (Walsh.WG.Pw u β t ⊕ Fin ((6 * t + 1) * (u + β) + 2))) :=
  ((polyFullW u β t hq).map (Gate.map (Sum.map id (polySwEquiv u β t)))).flatMap Gate.legal

lemma polyFullWFin_elem (u β t : ℕ) (hq : u + β ≠ 0) :
    ∀ g ∈ polyFullWFin u β t hq, g.Elem := by
  intro g hg
  simp only [polyFullWFin, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨_, ⟨g₀, hg₀, rfl⟩, hmem⟩ := hg
  exact Gate.elem_of_mem_legal ((polyFullW_noT u β t hq g₀ hg₀).map _) hmem

lemma length_polyFullWFin_le (u β t : ℕ) (hq : u + β ≠ 0) :
    (polyFullWFin u β t hq).length ≤ 3 * Walsh.WG.opW t (u + β) := by
  refine (Prop21.length_flatMap_legal_le _).trans ?_
  rw [List.length_map]
  exact Nat.mul_le_mul_left 3 (length_polyFullW u β t hq)

lemma gate_legal_map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {f : ι → κ} (hf : Function.Injective f) (g : Gate ι) :
    (g.map f).legal = g.legal.map (Gate.map f) := by
  cases g <;> simp only [Gate.map, Gate.legal, hf.eq_iff] <;> (try split_ifs) <;> simp [Gate.map]

lemma flatMap_legal_map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {f : ι → κ} (hf : Function.Injective f) (gs : List (Gate ι)) :
    (gs.map (Gate.map f)).flatMap Gate.legal = (gs.flatMap Gate.legal).map (Gate.map f) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.flatMap_cons, gate_legal_map hf, List.map_append, ih]

private lemma gate_map_comp {α β γ : Type*} (f : β → γ) (g : α → β) (gt : Gate α) :
    (gt.map g).map f = gt.map (f ∘ g) := by
  cases gt <;> rfl

private lemma liftOp_sumMap_cleanEmb {P P' T T' : Type} [Fintype P] [DecidableEq P]
    [Fintype P'] [DecidableEq P'] [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
    (eP : P ≃ P') (eT : T ≃ T') {R : Op (P ⊕ T)} {V : Op P}
    (hR : R * cleanEmb P T = cleanEmb P T * V) :
    liftOp (Sum.map eP eT) R * cleanEmb P' T' = cleanEmb P' T' * liftOp eP V := by
  have hw : WireCompat (Sum.map eP eT) (Sum.inl : P → P ⊕ T) (Sum.inl : P' → P' ⊕ T') eP :=
    { inj_f := Sum.map_injective.2 ⟨eP.injective, eT.injective⟩
      inj_i₁ := Sum.inl_injective
      inj_i₂ := Sum.inl_injective
      inj_h := eP.injective
      comm := fun _ => rfl
      temp := by
        rintro (p | t) hp
        · exact absurd ⟨p, rfl⟩ hp
        · rintro ⟨p', hp'⟩; cases hp' }
  rw [cleanEmb_eq] at hR ⊢
  exact liftOp_mul_bemb_of_compat hw hR

private lemma liftOp_modeSelect_equiv {r r' : ℕ} {D D' : Type} [Fintype D] [DecidableEq D]
    [Fintype D'] [DecidableEq D'] (eR : Fin r ≃ Fin r') (eD : D ≃ D')
    (W : Bits (Fin r) → Op D) :
    liftOp (Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr eR eD)) (modeSelect W) =
      modeSelect (fun s : Bits (Fin r') => liftOp eD (W (s ∘ eR))) := by
  let e : (Fin 2 ⊕ (Fin r ⊕ D)) ≃ (Fin 2 ⊕ (Fin r' ⊕ D')) :=
    Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr eR eD)
  rw [Walsh.modeSelect_eq_msBlk, Walsh.modeSelect_eq_msBlk]
  ext z z'
  rw [liftOp_apply e.injective,
    if_pos (show AgreeOff e z z' from fun v hv => absurd ⟨e.symm v, e.apply_symm_apply v⟩ hv)]
  rw [Walsh.msBlk_apply, Walsh.msBlk_apply]
  have h1 : ((z ∘ e) ∘ Sum.inl = (z' ∘ e) ∘ Sum.inl) ↔ (z ∘ Sum.inl = z' ∘ Sum.inl) := Iff.rfl
  have h2 : (((z ∘ e) ∘ Sum.inr) ∘ Sum.inl = ((z' ∘ e) ∘ Sum.inr) ∘ Sum.inl) ↔
      ((z ∘ Sum.inr) ∘ Sum.inl = (z' ∘ Sum.inr) ∘ Sum.inl) := by
    constructor
    · intro h
      funext i
      have hi := congrFun h (eR.symm i)
      simpa [e] using hi
    · intro h
      funext i
      exact congrFun h (eR i)
  by_cases hc : z ∘ Sum.inl = z' ∘ Sum.inl ∧ (z ∘ Sum.inr) ∘ Sum.inl = (z' ∘ Sum.inr) ∘ Sum.inl
  · rw [if_pos ⟨h1.2 hc.1, h2.2 hc.2⟩, if_pos hc]
    show modeOp (W (((z ∘ e) ∘ Sum.inr) ∘ Sum.inl)) ((z ∘ e) ∘ Sum.inl)
        (((z ∘ e) ∘ Sum.inr) ∘ Sum.inr) (((z' ∘ e) ∘ Sum.inr) ∘ Sum.inr) =
      modeOp (liftOp eD (W (((z ∘ Sum.inr) ∘ Sum.inl) ∘ eR))) (z ∘ Sum.inl)
        ((z ∘ Sum.inr) ∘ Sum.inr) ((z' ∘ Sum.inr) ∘ Sum.inr)
    have hμ : (z ∘ e) ∘ Sum.inl = z ∘ Sum.inl := rfl
    have hs : ((z ∘ e) ∘ Sum.inr) ∘ Sum.inl = ((z ∘ Sum.inr) ∘ Sum.inl) ∘ eR := rfl
    have hd : ((z ∘ e) ∘ Sum.inr) ∘ Sum.inr = ((z ∘ Sum.inr) ∘ Sum.inr) ∘ eD := rfl
    have hd' : ((z' ∘ e) ∘ Sum.inr) ∘ Sum.inr = ((z' ∘ Sum.inr) ∘ Sum.inr) ∘ eD := rfl
    rw [hμ, hs, hd, hd']
    unfold modeOp
    split_ifs
    · rw [liftOp_apply eD.injective,
        if_pos (show AgreeOff eD _ _ from fun v hv => absurd ⟨eD.symm v, eD.apply_symm_apply v⟩ hv)]
    · rw [← liftOp_conjTranspose eD.injective, liftOp_apply eD.injective,
        if_pos (show AgreeOff eD _ _ from fun v hv => absurd ⟨eD.symm v, eD.apply_symm_apply v⟩ hv)]
    · rw [Matrix.one_apply, Matrix.one_apply]
      have hiff : ((z ∘ Sum.inr) ∘ Sum.inr) ∘ eD = ((z' ∘ Sum.inr) ∘ Sum.inr) ∘ eD ↔
          (z ∘ Sum.inr) ∘ Sum.inr = (z' ∘ Sum.inr) ∘ Sum.inr := by
        constructor
        · intro h; funext d; simpa using congrFun h (eD.symm d)
        · intro h; rw [h]
      simp only [hiff]
  · rw [if_neg (fun h => hc ⟨h1.1 h.1, h2.1 h.2⟩), if_neg hc]

private lemma polyWalshFam_V_eq {l : ℕ} (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1)
    (s : Bits (Fin ((CompilerMath.polyWalshFam l).r h))) :
    (CompilerMath.polyWalshFam l).V h s =
      liftOp (Round.eW hl hh.le)
        (CompilerMath.polyWalshUB (Round.uB l h) (Round.bB l h) (Round.qW_ne_zero hl hh)
          (Round.tW l)
          (s ∘ finCongr (congrArg (fun F : Round.SeedFamily l => F.r h)
            (CompilerMath.polyWalshFam_eq hl).symm))) := by
  have key : ∀ (F : Round.SeedFamily l) (hF : F = CompilerMath.polyWalshFamily hl)
      (s : Bits (Fin (F.r h))),
      F.V h s =
        liftOp (Round.eW hl hh.le)
          (CompilerMath.polyWalshUB (Round.uB l h) (Round.bB l h) (Round.qW_ne_zero hl hh)
            (Round.tW l)
            (s ∘ finCongr (congrArg (fun G : Round.SeedFamily l => G.r h) hF.symm))) := by
    intro F hF
    subst hF
    intro s
    simp only [CompilerMath.polyWalshFamily, dif_pos hh]
    rfl
  exact key (CompilerMath.polyWalshFam l) (CompilerMath.polyWalshFam_eq hl) s

/-- Matrix action of the pure computable `polyFullWFin` gate list. -/
theorem listOp_polyFullWFin_mul (u β t : ℕ) (hq : u + β ≠ 0) :
    Circ.listOp (polyFullWFin u β t hq) *
        cleanEmb (Walsh.WG.Pw u β t) (Fin ((6 * t + 1) * (u + β) + 2)) =
      cleanEmb (Walsh.WG.Pw u β t) (Fin ((6 * t + 1) * (u + β) + 2)) *
        modeSelect (CompilerMath.polyWalshUB u β hq t) := by
  unfold polyFullWFin
  rw [Prop21.listOp_flatMap_legal,
    Circ.listOp_map (Sum.map_injective.2 ⟨Function.injective_id, (polySwEquiv u β t).injective⟩)]
  have h := liftOp_sumMap_cleanEmb (Equiv.refl (Walsh.WG.Pw u β t)) (polySwEquiv u β t)
    (listOp_polyFullW_mul u β t hq)
  have hid : liftOp (Equiv.refl (Walsh.WG.Pw u β t))
      (modeSelect (CompilerMath.polyWalshUB u β hq t)) =
      modeSelect (CompilerMath.polyWalshUB u β hq t) := by
    ext z z'
    rw [liftOp_apply (Equiv.refl _).injective,
      if_pos (show AgreeOff (Equiv.refl (Walsh.WG.Pw u β t)) z z' from
        fun v hv => absurd ⟨v, rfl⟩ hv)]
    rfl
  rw [hid] at h
  exact h

/-- Direct `Prop21.CoherentSeedFam` instantiation for `CompilerMath.polyWalshFam` using the
pure computable `polyFullW` gate list and explicit computable scratch equivalence `polySwEquiv`. -/
noncomputable def polyWalshCoherentSeedFam : Prop21.CoherentSeedFam where
  fam := CompilerMath.polyWalshFam
  C_seed := 4096
  C_seed_pos := by norm_num
  r_le := fun {l} hl h hh => by
    rw [CompilerMath.polyWalshFam_eq hl]
    have hq : Round.uB l h + Round.bB l h ≤ l + 1 := by
      have := (Round.bal_conds hl hh).2.2; omega
    exact (Walsh.seedLen_le hq).trans (Nat.mul_le_mul_right _ (by norm_num))
  tSeed := fun {l} _ h _ => (6 * Round.tW l + 1) * (Round.uB l h + Round.bB l h) + 2
  gates := fun {l} hl h hh =>
    let eR : Fin (Walsh.WG.rW (Round.uB l h) (Round.bB l h) (Round.tW l)) ≃
        Fin ((CompilerMath.polyWalshFam l).r h) :=
      finCongr (congrArg (fun F : Round.SeedFamily l => F.r h)
        (CompilerMath.polyWalshFam_eq hl).symm)
    let eP : Walsh.WG.Pw (Round.uB l h) (Round.bB l h) (Round.tW l) ≃
        (Fin 2 ⊕ (Fin ((CompilerMath.polyWalshFam l).r h) ⊕
          Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) (h + 1))) :=
      Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr eR (Round.eW hl hh.le))
    let eS : Walsh.WG.Sw (Round.uB l h) (Round.bB l h) (Round.tW l) ≃
        Fin ((6 * Round.tW l + 1) * (Round.uB l h + Round.bB l h) + 2) :=
      polySwEquiv (Round.uB l h) (Round.bB l h) (Round.tW l)
    ((polyFullW (Round.uB l h) (Round.bB l h) (Round.tW l) (Round.qW_ne_zero hl hh)).map
      (Gate.map (Sum.map eP eS))).flatMap Gate.legal
  gates_elem := fun {l} hl h hh g hg => by
    simp only [List.mem_flatMap, List.mem_map] at hg
    obtain ⟨_, ⟨g₀, hg₀, rfl⟩, hmem⟩ := hg
    exact Gate.elem_of_mem_legal ((polyFullW_noT _ _ _ _ g₀ hg₀).map _) hmem
  tSeed_le := fun {l} hl h hh => by
    have hq : Round.uB l h + Round.bB l h ≤ l + 1 := by
      have := (Round.bal_conds hl hh).2.2; omega
    unfold Round.tW
    set n := l + 1
    have hn : 4096 ≤ n := by omega
    have h1 : (6 * (2 * n) + 1) * (Round.uB l h + Round.bB l h) + 2 ≤ 13 * (n * n) := by
      nlinarith
    have hnn : 1 ≤ n * n := by nlinarith
    have h2 : 13 * (n * n) ≤ 4096 * (n * n * (n * n)) := by
      calc 13 * (n * n) ≤ 4096 * (n * n) := by omega
        _ = 4096 * (n * n) * 1 := (mul_one _).symm
        _ ≤ 4096 * (n * n) * (n * n) := Nat.mul_le_mul_left _ hnn
        _ = 4096 * (n * n * (n * n)) := by ring
    have e4 : n ^ 4 = n * n * (n * n) := by ring
    rw [e4]
    omega
  gates_len_le := fun {l} hl h hh => by
    have hq : Round.uB l h + Round.bB l h ≤ l + 1 := by
      have := (Round.bal_conds hl hh).2.2; omega
    refine (Prop21.length_flatMap_legal_le _).trans ?_
    rw [List.length_map]
    refine (Nat.mul_le_mul_left 3 (length_polyFullW _ _ _ _)).trans ?_
    unfold Round.tW
    exact Round.coherent_ops_le (by omega) hq
  gates_spec := fun {l} hl h hh => by
    let eR : Fin (Walsh.WG.rW (Round.uB l h) (Round.bB l h) (Round.tW l)) ≃
        Fin ((CompilerMath.polyWalshFam l).r h) :=
      finCongr (congrArg (fun F : Round.SeedFamily l => F.r h)
        (CompilerMath.polyWalshFam_eq hl).symm)
    let eP : Walsh.WG.Pw (Round.uB l h) (Round.bB l h) (Round.tW l) ≃
        (Fin 2 ⊕ (Fin ((CompilerMath.polyWalshFam l).r h) ⊕
          Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) (h + 1))) :=
      Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr eR (Round.eW hl hh.le))
    let eS : Walsh.WG.Sw (Round.uB l h) (Round.bB l h) (Round.tW l) ≃
        Fin ((6 * Round.tW l + 1) * (Round.uB l h + Round.bB l h) + 2) :=
      polySwEquiv (Round.uB l h) (Round.bB l h) (Round.tW l)
    rw [Prop21.listOp_flatMap_legal,
      Circ.listOp_map (Sum.map_injective.2 ⟨eP.injective, eS.injective⟩),
      liftOp_sumMap_cleanEmb eP eS (listOp_polyFullW_mul _ _ _ _),
      liftOp_modeSelect_equiv eR (Round.eW hl hh.le)]
    congr 2
    funext s
    exact (polyWalshFam_V_eq hl hh s).symm

/-- This result holds under the hypotheses of `Graded.CompileV3.polyWalshCoherentSeedFam_gates_eq`. `polyWalshCoherentSeedFam.gates` is obtained from the pure computable gate list `polyFullWFin`
by mapping only the persistent wires along `eP` (leaving scratch indices unchanged). -/
theorem polyWalshCoherentSeedFam_gates_eq {l : ℕ} (hl : 4095 ≤ l) (h : ℕ)
    (hh : h < Depth.kk l + 1) :
    let eR : Fin (Walsh.WG.rW (Round.uB l h) (Round.bB l h) (Round.tW l)) ≃
        Fin ((CompilerMath.polyWalshFam l).r h) :=
      finCongr (congrArg (fun F : Round.SeedFamily l => F.r h)
        (CompilerMath.polyWalshFam_eq hl).symm)
    let eP : Walsh.WG.Pw (Round.uB l h) (Round.bB l h) (Round.tW l) ≃
        (Fin 2 ⊕ (Fin ((CompilerMath.polyWalshFam l).r h) ⊕
          Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) (h + 1))) :=
      Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr eR (Round.eW hl hh.le))
    polyWalshCoherentSeedFam.gates hl h hh =
      (polyFullWFin (Round.uB l h) (Round.bB l h) (Round.tW l) (Round.qW_ne_zero hl hh)).map
        (Gate.map (Sum.map eP id)) := by
  intro eR eP
  have hcomp : (Sum.map eP (polySwEquiv (Round.uB l h) (Round.bB l h) (Round.tW l))) =
      Sum.map eP id ∘ Sum.map id (polySwEquiv (Round.uB l h) (Round.bB l h) (Round.tW l)) := by
    funext x; cases x <;> rfl
  have hinj : Function.Injective (Sum.map eP (id : Fin ((6 * Round.tW l + 1) *
      (Round.uB l h + Round.bB l h) + 2) → _)) :=
    Sum.map_injective.2 ⟨eP.injective, Function.injective_id⟩
  show ((polyFullW (Round.uB l h) (Round.bB l h) (Round.tW l) (Round.qW_ne_zero hl hh)).map
      (Gate.map (Sum.map eP (polySwEquiv (Round.uB l h) (Round.bB l h) (Round.tW l))))).flatMap
      Gate.legal = _
  rw [polyFullWFin, hcomp, ← flatMap_legal_map hinj, List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  exact (gate_map_comp _ _ g).symm

/-- This result holds under the hypotheses of `Graded.CompileV3.polyWalsh_absSupply`. `AbsSupply` export for `polyWalshCoherentSeedFam`. -/
theorem polyWalsh_absSupply {l : ℕ} (hl : 4095 ≤ l) :
    Round.AbsSupply (polyWalshCoherentSeedFam.fam l) hl :=
  CompilerMath.absSupply_polyWalshFam l hl

end CoherentSeedFamInst

/-! ## Part 2: Deterministic Lemma 6.2 schedule banks (`U0_det`, `detBankBundle`, `detScheduleBanks`) -/

section DetBankExplicit

private lemma detDistBank_bad_le {C a R : ℕ} {Q γ : ℝ} (hC2 : 2 ≤ C) (hRCa : R ≤ C ^ a)
    (hCaCR : C ^ a < C * R) (hQ1 : 1 ≤ Q) (hR_le_2Q : (R : ℝ) ≤ 2 * Q)
    (h2γ_lt_b0 : 2 * γ < BankDet.beta0 C) (h12_neg : (12 : ℝ) * (C : ℝ) ^ 2 * Q ^ (-γ) ≤ 1) :
    (#((Finset.univ : Finset (Fin R × Fin R)).filter
        (fun p => !BankDet.distEdge C a (BankDet.ptOf C a p.1) (BankDet.ptOf C a p.2))) : ℝ) ≤
      Q ^ (2 - γ) := by
  have hQpos : 0 < Q := by linarith
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC2
  have h1 := BankDet.card_missing_edges_le hC2 hRCa
  have hb0_pos : 0 < BankDet.beta0 C := BankDet.beta0_pos hC2
  have hb0_lt1 : BankDet.beta0 C < 1 := BankDet.beta0_lt_one hC2
  have hCa_le : (C : ℝ) ^ a ≤ 2 * (C : ℝ) * Q := by
    have h1' : (C : ℝ) ^ a ≤ (C : ℝ) * (R : ℝ) := by
      have : ((C ^ a : ℕ) : ℝ) ≤ ((C * R : ℕ) : ℝ) := by exact_mod_cast hCaCR.le
      simpa using this
    nlinarith
  have hpow1 : ((C : ℝ) ^ a) ^ (2 - BankDet.beta0 C) ≤ (2 * (C : ℝ) * Q) ^ (2 - BankDet.beta0 C) :=
    Real.rpow_le_rpow (by positivity) hCa_le (by linarith)
  have hpow2 : (2 * (C : ℝ) * Q) ^ (2 - BankDet.beta0 C) =
      (2 * (C : ℝ)) ^ (2 - BankDet.beta0 C) * Q ^ (2 - BankDet.beta0 C) :=
    Real.mul_rpow (by positivity) hQpos.le
  have hpow3 : (2 * (C : ℝ)) ^ (2 - BankDet.beta0 C) ≤ (2 * (C : ℝ)) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hpow4 : Q ^ (2 - BankDet.beta0 C) ≤ Q ^ (2 - 2 * γ) :=
    Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hQsplit : Q ^ (2 - 2 * γ) = Q ^ (-γ) * Q ^ (2 - γ) := by
    rw [← Real.rpow_add hQpos]; congr 1; ring
  have h2Csq : (2 * (C : ℝ)) ^ (2 : ℝ) = 4 * (C : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  calc (#((Finset.univ : Finset (Fin R × Fin R)).filter
          (fun p => !BankDet.distEdge C a (BankDet.ptOf C a p.1) (BankDet.ptOf C a p.2))) : ℝ)
      ≤ 2 * ((C : ℝ) ^ a) ^ (2 - BankDet.beta0 C) := h1
    _ ≤ 2 * ((2 * (C : ℝ)) ^ (2 - BankDet.beta0 C) * Q ^ (2 - BankDet.beta0 C)) := by
        rw [← hpow2]; gcongr
    _ ≤ 2 * ((2 * (C : ℝ)) ^ (2 : ℝ) * Q ^ (2 - 2 * γ)) := by gcongr
    _ = 8 * (C : ℝ) ^ 2 * Q ^ (-γ) * Q ^ (2 - γ) := by rw [h2Csq, hQsplit]; ring
    _ ≤ 12 * (C : ℝ) ^ 2 * Q ^ (-γ) * Q ^ (2 - γ) := by
        have : 0 ≤ (C : ℝ) ^ 2 * Q ^ (-γ) * Q ^ (2 - γ) := by positivity
        linarith
    _ ≤ 1 * Q ^ (2 - γ) := mul_le_mul_of_nonneg_right h12_neg (by positivity)
    _ = Q ^ (2 - γ) := one_mul _

private lemma detDistBank_chunk_le {C a R k h : ℕ} {Q θ ξ γ : ℝ} (hC2 : 2 ≤ C)
    (hCaCR : C ^ a < C * R) (hQ1 : 1 ≤ Q) (hQR : Q ≤ (R : ℝ)) (hR_le_2Q : (R : ℝ) ≤ 2 * Q)
    (hhQ : (h : ℝ) ≤ Q ^ (1 - θ)) (hξpos : 0 < ξ) (hξq : ξ < 1 / 4) (h4ξ : θ = 4 * ξ)
    (h48 : (48 : ℝ) ≤ (C : ℝ) ^ ξ) (hk_lo : (R : ℝ) ^ (1 - ξ) ≤ (2 ^ k : ℝ))
    (h4γ_lt : 4 * γ < ξ) (h12_neg : (12 : ℝ) * (C : ℝ) ^ 2 * Q ^ (-γ) ≤ 1) :
    (((2 * C) ^ a * 24 ^ a * (2 * (R / 2 ^ k) + 1) * h : ℕ) : ℝ) ≤ Q ^ (2 - γ) := by
  have hQpos : 0 < Q := by linarith
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC2
  have hcls_le : (((2 * C) ^ a * 24 ^ a : ℕ) : ℝ) ≤ (C : ℝ) ^ (1 + ξ) * (R : ℝ) ^ (1 + ξ) := by
    have heq : (((2 * C) ^ a * 24 ^ a : ℕ) : ℝ) = (48 * (C : ℝ)) ^ a := by
      push_cast; rw [← mul_pow]; congr 1; ring
    rw [heq]
    have hbase : 48 * (C : ℝ) ≤ (C : ℝ) ^ (1 + ξ) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]
      nlinarith
    have hCa_le : (C : ℝ) ^ a ≤ (C : ℝ) * (R : ℝ) := by
      have : ((C ^ a : ℕ) : ℝ) ≤ ((C * R : ℕ) : ℝ) := by exact_mod_cast hCaCR.le
      simpa using this
    calc (48 * (C : ℝ)) ^ a ≤ ((C : ℝ) ^ (1 + ξ)) ^ a :=
          pow_le_pow_left₀ (by positivity) hbase a
      _ = ((C : ℝ) ^ a) ^ (1 + ξ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity), mul_comm]
      _ ≤ ((C : ℝ) * (R : ℝ)) ^ (1 + ξ) :=
          Real.rpow_le_rpow (by positivity) hCa_le (by positivity)
      _ = (C : ℝ) ^ (1 + ξ) * (R : ℝ) ^ (1 + ξ) :=
          Real.mul_rpow (by positivity) (by positivity)
  have hbc_le : ((2 * (R / 2 ^ k) + 1 : ℕ) : ℝ) ≤ 3 * (R : ℝ) ^ ξ := by
    have hdiv : ((R / 2 ^ k : ℕ) : ℝ) ≤ (R : ℝ) / (2 ^ k : ℝ) := by
      have := Nat.cast_div_le (α := ℝ) (m := R) (n := 2 ^ k)
      simpa using this
    have hRxi : (R : ℝ) / (2 ^ k : ℝ) ≤ (R : ℝ) ^ ξ := by
      rw [div_le_iff₀ (by positivity)]
      calc (R : ℝ) = (R : ℝ) ^ ξ * (R : ℝ) ^ (1 - ξ) := by
            rw [← Real.rpow_add (by linarith), show ξ + (1 - ξ) = 1 by ring, Real.rpow_one]
        _ ≤ (R : ℝ) ^ ξ * (2 ^ k : ℝ) := mul_le_mul_of_nonneg_left hk_lo (by positivity)
    have h1R : (1 : ℝ) ≤ (R : ℝ) ^ ξ := Real.one_le_rpow (by linarith) hξpos.le
    push_cast
    linarith
  have hC_sq : (C : ℝ) ^ (1 + ξ) ≤ (C : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  have hR_pow : (R : ℝ) ^ (1 + 2 * ξ) ≤ 4 * Q ^ (1 + 2 * ξ) := by
    calc (R : ℝ) ^ (1 + 2 * ξ) ≤ (2 * Q) ^ (1 + 2 * ξ) :=
          Real.rpow_le_rpow (by positivity) hR_le_2Q (by positivity)
      _ = (2 : ℝ) ^ (1 + 2 * ξ) * Q ^ (1 + 2 * ξ) := Real.mul_rpow (by norm_num) hQpos.le
      _ ≤ (2 : ℝ) ^ (2 : ℝ) * Q ^ (1 + 2 * ξ) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
      _ = 4 * Q ^ (1 + 2 * ξ) := by norm_num
  have hQexp : Q ^ (1 + 2 * ξ) * Q ^ (1 - θ) ≤ Q ^ (-γ) * Q ^ (2 - γ) := by
    rw [← Real.rpow_add hQpos, ← Real.rpow_add hQpos]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hRmul : (R : ℝ) ^ (1 + ξ) * (R : ℝ) ^ ξ = (R : ℝ) ^ (1 + 2 * ξ) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  calc (((2 * C) ^ a * 24 ^ a * (2 * (R / 2 ^ k) + 1) * h : ℕ) : ℝ)
      = (((2 * C) ^ a * 24 ^ a : ℕ) : ℝ) * ((2 * (R / 2 ^ k) + 1 : ℕ) : ℝ) * (h : ℝ) := by
        push_cast; ring
    _ ≤ ((C : ℝ) ^ (1 + ξ) * (R : ℝ) ^ (1 + ξ)) * (3 * (R : ℝ) ^ ξ) * Q ^ (1 - θ) := by
        gcongr
    _ = 3 * (C : ℝ) ^ (1 + ξ) * ((R : ℝ) ^ (1 + ξ) * (R : ℝ) ^ ξ) * Q ^ (1 - θ) := by ring
    _ = 3 * (C : ℝ) ^ (1 + ξ) * (R : ℝ) ^ (1 + 2 * ξ) * Q ^ (1 - θ) := by rw [hRmul]
    _ ≤ 3 * (C : ℝ) ^ 2 * (4 * Q ^ (1 + 2 * ξ)) * Q ^ (1 - θ) := by gcongr
    _ = 12 * (C : ℝ) ^ 2 * (Q ^ (1 + 2 * ξ) * Q ^ (1 - θ)) := by ring
    _ ≤ 12 * (C : ℝ) ^ 2 * (Q ^ (-γ) * Q ^ (2 - γ)) := by gcongr
    _ = 12 * (C : ℝ) ^ 2 * Q ^ (-γ) * Q ^ (2 - γ) := by ring
    _ ≤ 1 * Q ^ (2 - γ) := mul_le_mul_of_nonneg_right h12_neg (by positivity)
    _ = Q ^ (2 - γ) := one_mul _

/-- Non-existential explicit-parameter form of `BankDet.distBank_spec`, exposing the computable
parameters `BankDet.gammaDen θ` and `BankDet.distBankK θ` directly without `Classical.choice`. -/
theorem distBank_spec_explicit (θ : ℚ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (M h : ℕ) (hM : 0 < M) (hh : 0 < h)
    (hKQ : (BankDet.distBankK θ : ℝ) ≤ Real.sqrt ((M : ℝ) * h))
    (hhQ : (h : ℝ) ≤ Real.sqrt ((M : ℝ) * h) ^ (1 - (θ : ℝ))) :
    let Q := Real.sqrt ((M : ℝ) * h)
    let C := BankDet.baseC θ
    let R := BankDet.chooseR (BankDet.gammaDen θ) M h
    let a := BankDet.chooseA C R
    let k := BankDet.chooseK (BankDet.xiNum θ) (BankDet.xiDen θ) R
    Q ≤ (R : ℝ) ∧
    (R : ℝ) ≤ (1 + (BankDet.distBankK θ : ℝ) * Q ^ (-BankDet.gammaR θ)) * Q ∧
    h ≤ 2 ^ k ∧
    (k + 1) * 2 ^ k ≤ (8 + 4 * BankDet.xiDen θ / BankDet.xiNum θ) * R ∧
    M ≤ (BankDet.allBlocks C a R (2 ^ k) h).length ∧
    Bank.IsBank (BankDet.distBank θ M h) ∧
    (∀ x : Fin M, Function.Injective fun j => ((BankDet.distBank θ M h x j).1 : ℕ) % 2 ^ k) ∧
    (∀ x : Fin M, Function.Injective fun j => ((BankDet.distBank θ M h x j).2 : ℕ) % 2 ^ k) := by
  intro Q C R a k
  have hK4 : 4 ≤ BankDet.distBankK θ := BankDet.four_le_distBankK θ
  have hK12 : (12 * C ^ 2) ^ (BankDet.gammaDen θ) ≤ BankDet.distBankK θ :=
    BankDet.twelve_pow_le_distBankK θ
  have hQ4 : (4 : ℝ) ≤ Q := le_trans (by exact_mod_cast hK4) hKQ
  have hQpos : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hC2 : 2 ≤ C := BankDet.two_le_baseC θ
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) hC2
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC2
  have hqγ4 : 4 ≤ BankDet.gammaDen θ := BankDet.four_le_gammaDen θ
  have hqγpos : 0 < BankDet.gammaDen θ := lt_of_lt_of_le (by norm_num) hqγ4
  set γ := BankDet.gammaR θ with hγ_def
  set ξ := BankDet.xiR θ with hξ_def
  have hξpos : 0 < ξ := BankDet.xiR_pos hθ0
  have hξq : ξ < 1 / 4 := BankDet.xiR_lt_quarter hθ0 hθ1
  have h4ξ : (θ : ℝ) = 4 * ξ := by rw [hξ_def, BankDet.xiR_eq hθ0]; ring
  obtain ⟨hRlo, hRhi⟩ := BankDet.chooseR_bounds hqγ4 hQ4
  change (1 + Q ^ (-γ)) * Q ≤ (R : ℝ) at hRlo
  change (R : ℝ) ≤ (1 + 3 * Q ^ (-γ)) * Q at hRhi
  have hQR : Q ≤ (R : ℝ) := by
    have : 0 ≤ Q ^ (-γ) * Q := by positivity
    linarith
  have hR2 : 2 ≤ R := by
    have : (2 : ℝ) ≤ R := by linarith
    exact_mod_cast this
  have hQ12 : (12 : ℝ) * (C : ℝ) ^ 2 ≤ Q ^ γ := by
    have h1 : ((12 : ℝ) * (C : ℝ) ^ 2) ^ (BankDet.gammaDen θ) ≤ Q ^ (1 : ℕ) := by
      rw [pow_one]
      have : (((12 * C ^ 2) ^ (BankDet.gammaDen θ) : ℕ) : ℝ) ≤ Q :=
        le_trans (by exact_mod_cast hK12) hKQ
      simpa using this
    have h2 := BankDet.rpow_div_le_of_pow_le (a := (12 : ℝ) * (C : ℝ) ^ 2) (b := Q)
      (by positivity) hQpos.le hqγpos (p := 1) h1
    simpa [γ, BankDet.gammaR] using h2
  have h12_neg : (12 : ℝ) * (C : ℝ) ^ 2 * Q ^ (-γ) ≤ 1 := by
    have hmul : Q ^ γ * Q ^ (-γ) = 1 := by
      rw [← Real.rpow_add hQpos, add_neg_cancel, Real.rpow_zero]
    calc (12 : ℝ) * (C : ℝ) ^ 2 * Q ^ (-γ) ≤ Q ^ γ * Q ^ (-γ) :=
          mul_le_mul_of_nonneg_right hQ12 (by positivity)
      _ = 1 := hmul
  have hR_le_2Q : (R : ℝ) ≤ 2 * Q := by
    have h3 : (3 : ℝ) * Q ^ (-γ) ≤ 1 := by
      have h3le : (3 : ℝ) ≤ 12 * (C : ℝ) ^ 2 := by nlinarith
      nlinarith [Real.rpow_nonneg hQpos.le (-γ)]
    calc (R : ℝ) ≤ (1 + 3 * Q ^ (-γ)) * Q := hRhi
      _ ≤ (1 + 1) * Q := by gcongr
      _ = 2 * Q := by ring
  have hR_le_KQ : (R : ℝ) ≤ (1 + (BankDet.distBankK θ : ℝ) * Q ^ (-γ)) * Q := by
    have h3K : (3 : ℝ) ≤ BankDet.distBankK θ := by exact_mod_cast le_trans (by norm_num) hK4
    calc (R : ℝ) ≤ (1 + 3 * Q ^ (-γ)) * Q := hRhi
      _ ≤ (1 + (BankDet.distBankK θ : ℝ) * Q ^ (-γ)) * Q := by gcongr
  obtain ⟨_, hRCa, hCaCR⟩ := BankDet.chooseA_bounds hC2 hR2
  have hpξ : 0 < BankDet.xiNum θ := BankDet.xiNum_pos hθ0
  have hpqξ : BankDet.xiNum θ < BankDet.xiDen θ := by
    have := BankDet.xiNum_lt_den hθ0 hθ1
    unfold BankDet.xiDen; omega
  obtain ⟨hk_lo, _⟩ := BankDet.chooseK_bounds hpξ hpqξ hR2
  change (R : ℝ) ^ (1 - ξ) ≤ (2 ^ k : ℝ) at hk_lo
  have hh_le_2k : h ≤ 2 ^ k := by
    have hreal : (h : ℝ) ≤ (2 ^ k : ℝ) := by
      calc (h : ℝ) ≤ Q ^ (1 - (θ : ℝ)) := hhQ
        _ ≤ (R : ℝ) ^ (1 - (θ : ℝ)) :=
            Real.rpow_le_rpow hQpos.le hQR (by linarith)
        _ ≤ (R : ℝ) ^ (1 - ξ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (2 ^ k : ℝ) := hk_lo
    exact_mod_cast hreal
  have hk_cost : (k + 1) * 2 ^ k ≤ (8 + 4 * BankDet.xiDen θ / BankDet.xiNum θ) * R :=
    BankDet.chooseK_cost_le hpξ hpqξ hR2
  have hR2_sub : 2 * Q ^ (2 - γ) ≤ (R : ℝ) ^ 2 - (M : ℝ) * h := by
    have hMh : (M : ℝ) * h = Q ^ 2 := (Real.sq_sqrt (by positivity)).symm
    rw [hMh]
    have hQpow : Q ^ (-γ) * Q = Q ^ (1 - γ) := by
      calc Q ^ (-γ) * Q = Q ^ (-γ) * Q ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = Q ^ (-γ + 1) := (Real.rpow_add hQpos (-γ) 1).symm
        _ = Q ^ (1 - γ) := by congr 1; ring
    have hdiff : Q ^ (1 - γ) ≤ (R : ℝ) - Q := by
      have : (1 + Q ^ (-γ)) * Q = Q + Q ^ (1 - γ) := by rw [add_mul, one_mul, hQpow]
      linarith
    have hsum : 2 * Q ≤ (R : ℝ) + Q := by linarith
    have hQ2g : 2 * Q ^ (2 - γ) = Q ^ (1 - γ) * (2 * Q) := by
      have : Q ^ (1 - γ) * Q = Q ^ (2 - γ) := by
        calc Q ^ (1 - γ) * Q = Q ^ (1 - γ) * Q ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = Q ^ ((1 - γ) + 1) := (Real.rpow_add hQpos (1 - γ) 1).symm
          _ = Q ^ (2 - γ) := by congr 1; ring
      linarith
    rw [hQ2g]
    have hfact : (R : ℝ) ^ 2 - Q ^ 2 = ((R : ℝ) - Q) * ((R : ℝ) + Q) := by ring
    rw [hfact]
    exact mul_le_mul hdiff hsum (by positivity) (by linarith)
  have hbad_le := detDistBank_bad_le hC2 hRCa hCaCR hQ1 hR_le_2Q
    (BankDet.two_mul_gammaR_lt_beta0 θ) h12_neg
  have hchunk_le := detDistBank_chunk_le hC2 hCaCR hQ1 hQR hR_le_2Q hhQ hξpos hξq h4ξ
    (BankDet.fortyEight_le_baseC_rpow_xi hθ0) hk_lo (BankDet.four_mul_gammaR_lt_xiR hθ0) h12_neg
  have hM_le : M ≤ (BankDet.allBlocks C a R (2 ^ k) h).length := by
    have hall := BankDet.allBlocks_length_ge (h := h) hCpos hRCa (Nat.two_pow_pos k) hh
    have hall' : (R : ℝ) ^ 2 ≤ ((BankDet.allBlocks C a R (2 ^ k) h).length : ℝ) * (h : ℝ) +
        (((2 * C) ^ a * 24 ^ a * (2 * (R / 2 ^ k) + 1) * h : ℕ) : ℝ) +
        (#((Finset.univ : Finset (Fin R × Fin R)).filter
          (fun p => !BankDet.distEdge C a (BankDet.ptOf C a p.1) (BankDet.ptOf C a p.2))) : ℝ) := by
      exact_mod_cast hall
    have hMh_le : (M : ℝ) * (h : ℝ) ≤ ((BankDet.allBlocks C a R (2 ^ k) h).length : ℝ) * (h : ℝ) := by
      linarith
    have hle' : (M : ℝ) ≤ ((BankDet.allBlocks C a R (2 ^ k) h).length : ℝ) :=
      le_of_mul_le_mul_right hMh_le (by exact_mod_cast hh)
    exact_mod_cast hle'
  obtain ⟨hisBank, hinjL, hinjR⟩ := BankDet.distBank_isBank_and_binInj hh hCpos hRCa hM_le
  exact ⟨hQR, hR_le_KQ, hh_le_2k, hk_cost, hM_le, hisBank, hinjL, hinjR⟩

end DetBankExplicit

section DetSchedule

/-- Rational gap exponent `θ = 1 / 1000` matching `Depth.group_gap_clog`. -/
def thetaDet : ℚ := 1 / 1000

/-- Base-2 exponent of `BankDet.baseC thetaDet` (`baseC thetaDet = 2 ^ eC_det`). -/
def eC_det : ℕ := 6 * BankDet.xiDen thetaDet / BankDet.xiNum thetaDet + 1

/-- Denominator `q_γ` of the deterministic bank error exponent `γ_det = 1 / qγ_det`. -/
def qγ_det : ℕ := BankDet.gammaDen thetaDet

/-- Explicit constant `K_det = BankDet.distBankK (1 / 1000 : ℚ)`. -/
def K_det : ℕ := BankDet.distBankK thetaDet

/-- Symbolic base-2 exponent upper bound for `K_det` (`K_det ≤ 2 ^ E_det`). -/
def E_det : ℕ := (2 * eC_det + 4) * qγ_det

/-- Deterministic bank error exponent `γ_det = 1 / qγ_det`. -/
noncomputable def γ_det : ℝ := BankDet.gammaR thetaDet

/-- Explicit computable depth-width cutoff `U0_det : ℕ` above which `BankDet.distBank (1 / 1000 : ℚ)`
and `BankDet.binRouterOf` satisfy `K_det ≤ 2^(u/2)` and `K_det * (2^(u/2))^{-γ_det} ≤ 1 / u^2`. -/
def U0_det : ℕ :=
  max 65536 (max (4 * qγ_det * E_det + 2) (3072 * qγ_det ^ 3 + 2))

lemma thetaDet_pos : (0 : ℚ) < thetaDet := by norm_num [thetaDet]
lemma thetaDet_lt_one : thetaDet < (1 : ℚ) := by norm_num [thetaDet]

lemma xiNum_and_xiDen_thetaDet :
    BankDet.xiNum thetaDet = 1 ∧ BankDet.xiDen thetaDet = 4000 := by
  have hnd : (thetaDet.num : ℚ) / (thetaDet.den : ℚ) = 1 / 1000 := by
    simpa [thetaDet] using Rat.num_div_den thetaDet
  have hpos : 0 < thetaDet.num := Rat.num_pos.mpr thetaDet_pos
  have hdpos : (0 : ℚ) < thetaDet.den := by exact_mod_cast thetaDet.den_pos
  have hmul : (thetaDet.num : ℚ) * 1000 = (thetaDet.den : ℚ) := by
    field_simp [hdpos.ne'] at hnd
    linarith
  have hmulZ : thetaDet.num * 1000 = (thetaDet.den : ℤ) :=
    Int.cast_injective (α := ℚ) (by push_cast; exact hmul)
  have hmulN : thetaDet.num.natAbs * 1000 = thetaDet.den := by
    apply Int.ofNat.inj
    change ((thetaDet.num.natAbs * 1000 : ℕ) : ℤ) = (thetaDet.den : ℤ)
    rw [Nat.cast_mul, Nat.cast_ofNat, Int.natAbs_of_nonneg hpos.le]
    exact hmulZ
  have hdvd : thetaDet.num.natAbs ∣ thetaDet.den := ⟨1000, hmulN.symm⟩
  have h1 : thetaDet.num.natAbs = 1 :=
    Nat.eq_one_of_dvd_one (thetaDet.reduced.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
  have hd : thetaDet.den = 1000 := by rw [← hmulN, h1, one_mul]
  exact ⟨h1, by unfold BankDet.xiDen; rw [hd]⟩

lemma xiNum_thetaDet : BankDet.xiNum thetaDet = 1 := xiNum_and_xiDen_thetaDet.1
lemma xiDen_thetaDet : BankDet.xiDen thetaDet = 4000 := xiNum_and_xiDen_thetaDet.2

lemma U0_det_ge_65536 : 65536 ≤ U0_det := le_max_left _ _

lemma four_le_qγ_det : 4 ≤ qγ_det := BankDet.four_le_gammaDen thetaDet

lemma K_det_le_two_pow_E_det : K_det ≤ 2 ^ E_det := by
  have hq4 : 4 ≤ qγ_det := four_le_qγ_det
  have hE16 : 16 ≤ E_det := by
    unfold E_det; nlinarith
  unfold K_det BankDet.distBankK
  apply max_le
  · apply max_le
    · calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ E_det := Nat.pow_le_pow_right (by norm_num) (by omega)
    · have h16008 : 8 + 4 * BankDet.xiDen thetaDet / BankDet.xiNum thetaDet = 16008 := by
        rw [xiNum_thetaDet, xiDen_thetaDet]
      rw [h16008]
      calc 16008 ≤ 2 ^ 16 := by norm_num
        _ ≤ 2 ^ E_det := Nat.pow_le_pow_right (by norm_num) hE16
  · have hC : BankDet.baseC thetaDet = 2 ^ eC_det := rfl
    change (12 * (BankDet.baseC thetaDet) ^ 2) ^ qγ_det ≤ 2 ^ E_det
    rw [hC]
    have hbase : 12 * (2 ^ eC_det) ^ 2 ≤ 2 ^ (2 * eC_det + 4) := by
      calc 12 * (2 ^ eC_det) ^ 2 ≤ 16 * (2 ^ eC_det) ^ 2 := by omega
        _ = 2 ^ 4 * 2 ^ (2 * eC_det) := by rw [← pow_mul, mul_comm eC_det 2]; norm_num
        _ = 2 ^ (2 * eC_det + 4) := by rw [← pow_add, add_comm]
    calc (12 * (2 ^ eC_det) ^ 2) ^ qγ_det
        ≤ (2 ^ (2 * eC_det + 4)) ^ qγ_det := Nat.pow_le_pow_left hbase qγ_det
      _ = 2 ^ E_det := by rw [← pow_mul]; rfl

lemma K_det_le_pow_half {u : ℕ} (hu : U0_det ≤ u) : (K_det : ℝ) ≤ (2 : ℝ) ^ (u / 2) := by
  have hu1 : 4 * qγ_det * E_det + 2 ≤ u :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hu
  have hq4 : 4 ≤ qγ_det := four_le_qγ_det
  have h2E : 2 * E_det ≤ u := by nlinarith
  have hEu : E_det ≤ u / 2 := by omega
  have hnat : K_det ≤ 2 ^ (u / 2) :=
    K_det_le_two_pow_E_det.trans (Nat.pow_le_pow_right (by norm_num) hEu)
  exact_mod_cast hnat

lemma K_det_mul_rpow_le_inv_sq {u : ℕ} (hu : U0_det ≤ u) :
    (K_det : ℝ) * ((2 : ℝ) ^ (u / 2)) ^ (-γ_det) ≤ 1 / (u : ℝ) ^ 2 := by
  have hu1 : 4 * qγ_det * E_det + 2 ≤ u :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hu
  have hu2 : 3072 * qγ_det ^ 3 + 2 ≤ u :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hu
  have hq4 : 4 ≤ qγ_det := four_le_qγ_det
  have hq_pos : (0 : ℝ) < qγ_det := by exact_mod_cast (show 0 < qγ_det by omega)
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  -- Split `(u / 2) / qγ_det ≥ E_det + u / (4 * qγ_det)`.
  have hsplit_nat : u + 4 * qγ_det * E_det ≤ 4 * (u / 2) := by omega
  have hsplit_real : (E_det : ℝ) + (u : ℝ) / (4 * (qγ_det : ℝ)) ≤
      ((u / 2 : ℕ) : ℝ) / (qγ_det : ℝ) := by
    have hcast : (u : ℝ) + 4 * (qγ_det : ℝ) * (E_det : ℝ) ≤ 4 * ((u / 2 : ℕ) : ℝ) := by
      exact_mod_cast hsplit_nat
    have h4q : (0 : ℝ) < 4 * (qγ_det : ℝ) := by positivity
    have hlhs : ((E_det : ℝ) + (u : ℝ) / (4 * (qγ_det : ℝ))) =
        ((u : ℝ) + 4 * (qγ_det : ℝ) * (E_det : ℝ)) / (4 * (qγ_det : ℝ)) := by field_simp; ring
    have hrhs : ((u / 2 : ℕ) : ℝ) / (qγ_det : ℝ) =
        (4 * ((u / 2 : ℕ) : ℝ)) / (4 * (qγ_det : ℝ)) := by field_simp
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right hcast h4q.le
  -- Bound `u^2 ≤ 2^(u / (4 * qγ_det))` via `x^3 / 6 ≤ exp(x)` and `1/2 < log 2`.
  set x : ℝ := (u : ℝ) / (8 * (qγ_det : ℝ)) with hx_def
  have hx0 : 0 ≤ x := by positivity
  have hx_le : x ≤ Real.log 2 * ((u : ℝ) / (4 * (qγ_det : ℝ))) := by
    have hlog2 := BankDet.half_lt_log_two
    have hu4q : 0 ≤ (u : ℝ) / (4 * (qγ_det : ℝ)) := by positivity
    calc x = (1 / 2 : ℝ) * ((u : ℝ) / (4 * (qγ_det : ℝ))) := by rw [hx_def]; ring
      _ ≤ Real.log 2 * ((u : ℝ) / (4 * (qγ_det : ℝ))) :=
          mul_le_mul_of_nonneg_right hlog2.le hu4q
  have hexp1 : x ^ 3 / 6 ≤ Real.exp x := by
    have h := Real.pow_div_factorial_le_exp x hx0 3
    norm_num [Nat.factorial] at h
    exact h
  have hexp2 : Real.exp x ≤ (2 : ℝ) ^ ((u : ℝ) / (4 * (qγ_det : ℝ))) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_le_exp.2 hx_le
  have hu_sq_le_x3 : (u : ℝ) ^ 2 ≤ x ^ 3 / 6 := by
    have hu3072 : (3072 : ℝ) * (qγ_det : ℝ) ^ 3 ≤ (u : ℝ) := by
      exact_mod_cast (show 3072 * qγ_det ^ 3 ≤ u by omega)
    have hxeq : x ^ 3 / 6 = (u : ℝ) ^ 3 / (3072 * (qγ_det : ℝ) ^ 3) := by
      rw [hx_def]; ring
    rw [hxeq, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (u : ℝ)]
  have hu_sq_le_pow : (u : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((u : ℝ) / (4 * (qγ_det : ℝ))) :=
    hu_sq_le_x3.trans (hexp1.trans hexp2)
  have hK_le_pow : (K_det : ℝ) ≤ (2 : ℝ) ^ (E_det : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast K_det_le_two_pow_E_det
  have hpow_eq : ((2 : ℝ) ^ (u / 2)) ^ γ_det = (2 : ℝ) ^ (((u / 2 : ℕ) : ℝ) / (qγ_det : ℝ)) := by
    change ((2 : ℝ) ^ (u / 2)) ^ (1 / (qγ_det : ℝ)) = _
    rw [← Real.rpow_natCast (2 : ℝ) (u / 2), ← Real.rpow_mul (by norm_num), mul_one_div]
  have hmain : (K_det : ℝ) * (u : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (u / 2)) ^ γ_det := by
    calc (K_det : ℝ) * (u : ℝ) ^ 2
        ≤ (2 : ℝ) ^ (E_det : ℝ) * (2 : ℝ) ^ ((u : ℝ) / (4 * (qγ_det : ℝ))) :=
          mul_le_mul hK_le_pow hu_sq_le_pow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((E_det : ℝ) + (u : ℝ) / (4 * (qγ_det : ℝ))) :=
          (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (((u / 2 : ℕ) : ℝ) / (qγ_det : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hsplit_real
      _ = ((2 : ℝ) ^ (u / 2)) ^ γ_det := hpow_eq.symm
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma detDistBank_at {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : U0_det ≤ Depth.uu l j) :
    let M := Prop21.Mgrp l j
    let h := Prop21.hEv l j
    let Q := Real.sqrt ((M : ℝ) * h)
    let C := BankDet.baseC thetaDet
    let R := BankDet.chooseR qγ_det M h
    let a := BankDet.chooseA C R
    let k := BankDet.chooseK (BankDet.xiNum thetaDet) (BankDet.xiDen thetaDet) R
    Q ≤ (R : ℝ) ∧
    (R : ℝ) ≤ (1 + (K_det : ℝ) * Q ^ (-γ_det)) * Q ∧
    h ≤ 2 ^ k ∧
    (k + 1) * 2 ^ k ≤ (8 + 4 * BankDet.xiDen thetaDet / BankDet.xiNum thetaDet) * R ∧
    M ≤ (BankDet.allBlocks C a R (2 ^ k) h).length ∧
    Bank.IsBank (BankDet.distBank thetaDet M h) ∧
    (∀ x : Fin M, Function.Injective fun e => ((BankDet.distBank thetaDet M h x e).1 : ℕ) % 2 ^ k) ∧
    (∀ x : Fin M, Function.Injective fun e => ((BankDet.distBank thetaDet M h x e).2 : ℕ) % 2 ^ k) := by
  have hu6 : 65536 ≤ Depth.uu l j := U0_det_ge_65536.trans hu
  have hpowQ := Prop21.pow_half_le_Q hl hj hu6
  have hKQ : (K_det : ℝ) ≤ Real.sqrt ((Prop21.Mgrp l j : ℝ) * (Prop21.hEv l j : ℝ)) :=
    (K_det_le_pow_half hu).trans hpowQ
  have hhQ : (Prop21.hEv l j : ℝ) ≤
      Real.sqrt ((Prop21.Mgrp l j : ℝ) * (Prop21.hEv l j : ℝ)) ^ (1 - (thetaDet : ℝ)) := by
    have h := Prop21.hEv_le_Q_rpow hl hj hu6
    have hth : (thetaDet : ℝ) = (1 / 1000 : ℝ) := by unfold thetaDet; norm_num
    rwa [hth]
  exact distBank_spec_explicit thetaDet thetaDet_pos thetaDet_lt_one
    (Prop21.Mgrp l j) (Prop21.hEv l j) (Prop21.Mgrp_pos l j) (Prop21.hEv_pos l j) hKQ hhQ

/-- Pure computable deterministic routed bank bundle at depth `j < kk l` whenever
`U0_det ≤ Depth.uu l j`, built directly from `BankDet.distBank (1 / 1000 : ℚ)` and
`BankDet.binRouterOf`. -/
def detRoutedBundle {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : U0_det ≤ Depth.uu l j) : Prop21.BankBundle (Prop21.Mgrp l j) (Prop21.hEv l j) :=
  let M := Prop21.Mgrp l j
  let h := Prop21.hEv l j
  let R := BankDet.chooseR qγ_det M h
  let k := BankDet.chooseK (BankDet.xiNum thetaDet) (BankDet.xiDen thetaDet) R
  Prop21.BankBundle.ofBank (Prop21.Mgrp_pos l j) (Prop21.hEv_pos l j)
    (BankDet.distBank thetaDet M h)
    (detDistBank_at hl j hj hu).2.2.2.2.2.1
    (BankDet.binRouterOf R h k (detDistBank_at hl j hj hu).2.2.1)
    (BankDet.binRouterOf_tests (detDistBank_at hl j hj hu).2.2.1
      (detDistBank_at hl j hj hu).2.2.2.2.2.2.1
      (detDistBank_at hl j hj hu).2.2.2.2.2.2.2)

/-- Computable fallback bin-side `s = 2^⌈g_j / 2⌉` for depths with `Depth.uu l j < U0_det`. -/
def detFallbackS (l j : ℕ) : ℕ := 2 ^ ((Prop21.gExp l j + 1) / 2)

lemma Mgrp_le_detFallbackS_sq (l j : ℕ) :
    Prop21.Mgrp l j ≤ detFallbackS l j * detFallbackS l j := by
  unfold Prop21.Mgrp detFallbackS
  rw [← pow_add, ← two_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Pure computable fallback bank bundle below `U0_det` from `Bank.binBank` and `Bank.binRouter`. -/
def detFallbackBundle (l j : ℕ) : Prop21.BankBundle (Prop21.Mgrp l j) (Prop21.hEv l j) :=
  Prop21.BankBundle.ofBank (Prop21.Mgrp_pos l j) (Prop21.hEv_pos l j)
    (Bank.binBank (Prop21.Mgrp l j) (Prop21.hEv l j) (detFallbackS l j)
      (Mgrp_le_detFallbackS_sq l j))
    (Bank.binBank_isBank _ _ _ _)
    (Bank.binRouter (detFallbackS l j * Prop21.hEv l j) (Prop21.hEv l j) (Prop21.hEv_pos l j))
    (Bank.binRouter_tests _ _ _ _ _)

/-- Pure computable deterministic `Prop21.BankFamily`: `BankDet.distBank (1 / 1000 : ℚ)` +
`BankDet.binRouterOf` for `U0_det ≤ Depth.uu l j`, and `Bank.fallback_bank` below `U0_det`. -/
def detBankBundle : Prop21.BankFamily := fun {l} hl j hj =>
  if hu : U0_det ≤ Depth.uu l j then detRoutedBundle hl j hj hu else detFallbackBundle l j

/-- Fallback bank-size factor `F0_det = 2^(3 * U0_det + 2)` for depths with `u_j < U0_det`. -/
noncomputable def F0_det : ℝ := (2 : ℝ) ^ (3 * U0_det + 2)

/-- Uniform computable ancilla constant `C_anc_det = 20 * U0_det + 20`. -/
def C_anc_det : ℕ := 20 * U0_det + 20

/-- Uniform bank-size constant `C_rb_det = max 3 F0_det`. -/
noncomputable def C_rb_det : ℝ := max 3 F0_det

/-- Uniform Lemma 7.3 coefficient-area constant `C_A_det = 2016 * (F0_det ^ 2) ^ U0_det`. -/
noncomputable def C_A_det : ℝ := 2016 * (F0_det ^ 2) ^ U0_det

lemma one_le_F0_det : 1 ≤ F0_det := one_le_pow₀ (by norm_num)

lemma C_anc_det_pos : 0 < C_anc_det := by unfold C_anc_det; omega

lemma one_le_C_rb_det : 1 ≤ C_rb_det := le_trans (by norm_num) (le_max_left _ _)

lemma one_le_C_A_det : 1 ≤ C_A_det := by
  unfold C_A_det
  have h1 : 1 ≤ (F0_det ^ 2) ^ U0_det := one_le_pow₀ (one_le_pow₀ one_le_F0_det)
  linarith

private lemma det_hEv_le_of_uu_lt {l j : ℕ} (hl : 4095 ≤ l) (hj : j < Depth.kk l)
    (hu : Depth.uu l j < U0_det) : Prop21.hEv l j ≤ 2 ^ (5 * U0_det + 2) := by
  have h1 := Prop21.hEv_le_pow hl hj.le
  have ha : 2 * Prop21.aExp l j ≤ 2 * Depth.uu l j := by
    have := Depth.entry_bits_clog ((Depth.ratios hl).le j hj.le)
    unfold Prop21.aExp; omega
  have hv1 := (Depth.ratios hl).hi j hj
  have hv2 : Depth.ff (Depth.uu l (j + 1)) ≤ Depth.uu l (j + 1) :=
    Depth.ff_le ((Depth.ratios hl).le (j + 1) hj)
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem detBankBundle_routed_Rb {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : U0_det ≤ Depth.uu l j) :
    ((detBankBundle hl j hj).Rb : ℝ) ≤
      (1 + 2 / (Prop21.qSz l j : ℝ)) *
        Real.sqrt ((Prop21.Mgrp l j : ℝ) * (Prop21.hEv l j : ℝ)) := by
  simp only [detBankBundle, dif_pos hu, detRoutedBundle, Prop21.BankBundle.ofBank]
  have hu6 : 65536 ≤ Depth.uu l j := U0_det_ge_65536.trans hu
  have hpowQ := Prop21.pow_half_le_Q hl hj hu6
  have hR := (detDistBank_at hl j hj hu).2.1
  have hγpos : 0 < γ_det := BankDet.gammaR_pos thetaDet
  have hrpow : Real.sqrt ((Prop21.Mgrp l j : ℝ) * (Prop21.hEv l j : ℝ)) ^ (-γ_det) ≤
      ((2 : ℝ) ^ (Depth.uu l j / 2)) ^ (-γ_det) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hpowQ (by linarith)
  have hcoeff : (K_det : ℝ) * Real.sqrt ((Prop21.Mgrp l j : ℝ) * (Prop21.hEv l j : ℝ)) ^ (-γ_det) ≤
      2 / (Prop21.qSz l j : ℝ) := by
    calc (K_det : ℝ) * Real.sqrt ((Prop21.Mgrp l j : ℝ) * (Prop21.hEv l j : ℝ)) ^ (-γ_det)
        ≤ (K_det : ℝ) * ((2 : ℝ) ^ (Depth.uu l j / 2)) ^ (-γ_det) :=
          mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _)
      _ ≤ 1 / (Depth.uu l j : ℝ) ^ 2 := K_det_mul_rpow_le_inv_sq hu
      _ ≤ 2 / (Prop21.qSz l j : ℝ) := Prop21.one_div_uu_sq_le_two_div_qSz hl hj.le
  exact hR.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

theorem detBankBundle_fallback_Rb {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : Depth.uu l j < U0_det) :
    ((detBankBundle hl j hj).Rb : ℝ) ≤
      F0_det * Real.sqrt ((Prop21.Mgrp l j : ℝ) * (Prop21.hEv l j : ℝ)) := by
  simp only [detBankBundle, dif_neg (not_le.2 hu), detFallbackBundle, Prop21.BankBundle.ofBank]
  have hs_sq : detFallbackS l j * detFallbackS l j ≤ 2 * Prop21.Mgrp l j := by
    unfold detFallbackS Prop21.Mgrp
    rw [← pow_add, ← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hh : Prop21.hEv l j ≤ 2 ^ (5 * U0_det + 2) := det_hEv_le_of_uu_lt hl hj hu
  have h2h : 2 * Prop21.hEv l j ≤ (2 ^ (3 * U0_det + 2)) ^ 2 := by
    calc 2 * Prop21.hEv l j ≤ 2 * 2 ^ (5 * U0_det + 2) := Nat.mul_le_mul_left 2 hh
      _ = 2 ^ (5 * U0_det + 3) := by
          rw [show 5 * U0_det + 3 = (5 * U0_det + 2) + 1 by omega]
          exact (pow_succ' 2 (5 * U0_det + 2)).symm
      _ ≤ 2 ^ (2 * (3 * U0_det + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ (3 * U0_det + 2)) ^ 2 := by rw [← pow_mul, mul_comm]
  have hsq_nat : (detFallbackS l j * Prop21.hEv l j) ^ 2 ≤
      (2 ^ (3 * U0_det + 2)) ^ 2 * (Prop21.Mgrp l j * Prop21.hEv l j) := by
    calc (detFallbackS l j * Prop21.hEv l j) ^ 2
        = (detFallbackS l j * detFallbackS l j) * (Prop21.hEv l j * Prop21.hEv l j) := by ring
      _ ≤ (2 * Prop21.Mgrp l j) * (Prop21.hEv l j * Prop21.hEv l j) :=
          Nat.mul_le_mul_right _ hs_sq
      _ = (2 * Prop21.hEv l j) * (Prop21.Mgrp l j * Prop21.hEv l j) := by ring
      _ ≤ (2 ^ (3 * U0_det + 2)) ^ 2 * (Prop21.Mgrp l j * Prop21.hEv l j) :=
          Nat.mul_le_mul_right _ h2h
  have hsq_real : ((detFallbackS l j * Prop21.hEv l j : ℕ) : ℝ) ^ 2 ≤
      (F0_det * Real.sqrt ((Prop21.Mgrp l j : ℝ) * (Prop21.hEv l j : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Nat.cast_mul]
    unfold F0_det
    have h : (((detFallbackS l j * Prop21.hEv l j) ^ 2 : ℕ) : ℝ) ≤
        (((2 ^ (3 * U0_det + 2)) ^ 2 * (Prop21.Mgrp l j * Prop21.hEv l j) : ℕ) : ℝ) :=
      Nat.cast_le.2 hsq_nat
    push_cast at h
    exact h
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _)
    (mul_nonneg (zero_le_one.trans one_le_F0_det) (Real.sqrt_nonneg _)) two_ne_zero).1 hsq_real

theorem detBankBundle_Rb_le {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l) :
    ((detBankBundle hl j hj).Rb : ℝ) ≤
      C_rb_det * Real.sqrt ((Prop21.Mgrp l j : ℝ) * (Prop21.hEv l j : ℝ)) := by
  by_cases hu : U0_det ≤ Depth.uu l j
  · refine (detBankBundle_routed_Rb hl j hj hu).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have hq1 : (1 : ℝ) ≤ Prop21.qSz l j := by exact_mod_cast Prop21.qSz_pos l j
    have hdiv : (2 : ℝ) / (Prop21.qSz l j : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h3 : (3 : ℝ) ≤ C_rb_det := le_max_left _ _
    linarith
  · exact (detBankBundle_fallback_Rb hl j hj (lt_of_not_ge hu)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

theorem detBankBundle_anc_le {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l) :
    Bank.BatchW.ancN (detBankBundle hl j hj).rt.k (detBankBundle hl j hj).Rb ≤
      C_anc_det * (detBankBundle hl j hj).Rb := by
  by_cases hu : U0_det ≤ Depth.uu l j
  · have hdef : detBankBundle hl j hj = detRoutedBundle hl j hj hu := by
      simp only [detBankBundle, dif_pos hu]
    rw [hdef]
    simp only [detRoutedBundle, Prop21.BankBundle.ofBank, BankDet.binRouterOf]
    set R := BankDet.chooseR qγ_det (Prop21.Mgrp l j) (Prop21.hEv l j)
    set k := BankDet.chooseK (BankDet.xiNum thetaDet) (BankDet.xiDen thetaDet) R
    have hkcost : (k + 1) * 2 ^ k ≤
        (8 + 4 * BankDet.xiDen thetaDet / BankDet.xiNum thetaDet) * R :=
      (detDistBank_at hl j hj hu).2.2.2.1
    have h16008 : 8 + 4 * BankDet.xiDen thetaDet / BankDet.xiNum thetaDet = 16008 := by
      rw [xiNum_thetaDet, xiDen_thetaDet]
    rw [h16008] at hkcost
    have h2k : 2 ^ k ≤ 16008 * R :=
      le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hkcost
    have hk2k : k * 2 ^ k ≤ 16008 * R :=
      le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hkcost
    have hU : 65536 ≤ U0_det := U0_det_ge_65536
    show 2 ^ k + 2 * (k * 2 ^ k + 3 * R) ≤ C_anc_det * R
    unfold C_anc_det
    nlinarith
  · have hlt : Depth.uu l j < U0_det := lt_of_not_ge hu
    have hdef : detBankBundle hl j hj = detFallbackBundle l j := by
      simp only [detBankBundle, dif_neg hu]
    rw [hdef]
    simp only [detFallbackBundle, Prop21.BankBundle.ofBank]
    have hfb := (Bank.fallback_bank (Prop21.Mgrp l j) (Prop21.hEv l j) (detFallbackS l j)
      (Mgrp_le_detFallbackS_sq l j) (Prop21.hEv_pos l j)).2.2.2
    have hh : Prop21.hEv l j ≤ 2 ^ (5 * U0_det + 2) := det_hEv_le_of_uu_lt hl hj hlt
    have hk : (Bank.binRouter (detFallbackS l j * Prop21.hEv l j) (Prop21.hEv l j)
        (Prop21.hEv_pos l j)).k ≤ 5 * U0_det + 3 := by
      show Nat.log 2 (Prop21.hEv l j) + 1 ≤ 5 * U0_det + 3
      have hlog : Nat.log 2 (Prop21.hEv l j) ≤ 5 * U0_det + 2 := by
        calc Nat.log 2 (Prop21.hEv l j) ≤ Nat.log 2 (2 ^ (5 * U0_det + 2)) :=
              Nat.log_mono_right hh
          _ = 5 * U0_det + 2 := Nat.log_pow (by norm_num) _
      omega
    have hRb_ge : Prop21.hEv l j ≤ detFallbackS l j * Prop21.hEv l j :=
      Nat.le_mul_of_pos_left _ (by unfold detFallbackS; positivity)
    set R := detFallbackS l j * Prop21.hEv l j
    have hstep : 2 * Prop21.hEv l j +
        2 * ((Bank.binRouter R (Prop21.hEv l j) (Prop21.hEv_pos l j)).k * (2 * Prop21.hEv l j) +
          3 * R) ≤ C_anc_det * R := by
      have hm1 : (Bank.binRouter R (Prop21.hEv l j) (Prop21.hEv_pos l j)).k *
          (2 * Prop21.hEv l j) ≤ (5 * U0_det + 3) * (2 * R) :=
        Nat.mul_le_mul hk (Nat.mul_le_mul_left 2 hRb_ge)
      unfold C_anc_det
      nlinarith
    exact hfb.trans hstep

/-- This result holds under the hypotheses of `Graded.CompileV3.detBankBundle_area_bound`. Lemma 7.3 coefficient area bound for `detBankBundle`, via `Prop21.area_bound_of_cutoff`. -/
theorem detBankBundle_area_bound {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j ≤ Depth.kk l) :
    Prop21.areaBits detBankBundle hl j ≤ C_A_det * ((2 : ℝ) ^ Depth.zexp l j) ^ 2 :=
  Prop21.area_bound_of_cutoff detBankBundle U0_det F0_det one_le_F0_det
    (fun hl' i hi hu => detBankBundle_routed_Rb hl' i hi hu)
    (fun hl' i hi hu => detBankBundle_fallback_Rb hl' i hi hu)
    hl hj

/-- **Deterministic Lemma 6.2 `Prop21.ScheduleBanks` instance** built from
`BankDet.distBank (1 / 1000 : ℚ)` + `BankDet.binRouterOf` above `U0_det` and `Bank.fallback_bank`
below `U0_det`. -/
noncomputable def detScheduleBanks : Prop21.ScheduleBanks where
  bank := detBankBundle
  C_anc := C_anc_det
  C_anc_pos := C_anc_det_pos
  anc_le := fun hl j hj => detBankBundle_anc_le hl j hj
  C_rb := C_rb_det
  one_le_C_rb := one_le_C_rb_det
  Rb_le := fun hl j hj => detBankBundle_Rb_le hl j hj
  C_A := C_A_det
  one_le_C_A := one_le_C_A_det
  area_le := fun hl j hj => detBankBundle_area_bound hl j hj

/-! ### Exact depth-wise bank identification exports for downstream emission -/

@[simp] lemma detScheduleBanks_bank_eq {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l) :
    detScheduleBanks.bank hl j hj = detBankBundle hl j hj := rfl

lemma detScheduleBanks_bank_of_ge {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : U0_det ≤ Depth.uu l j) :
    detScheduleBanks.bank hl j hj = detRoutedBundle hl j hj hu := by
  simp only [detScheduleBanks, detBankBundle, dif_pos hu]

lemma detScheduleBanks_bank_of_lt {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : Depth.uu l j < U0_det) :
    detScheduleBanks.bank hl j hj = detFallbackBundle l j := by
  simp only [detScheduleBanks, detBankBundle, dif_neg (not_le.2 hu)]

lemma detScheduleBanks_Rb_of_ge {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : U0_det ≤ Depth.uu l j) :
    (detScheduleBanks.bank hl j hj).Rb =
      BankDet.chooseR (BankDet.gammaDen (1 / 1000 : ℚ)) (Prop21.Mgrp l j) (Prop21.hEv l j) := by
  rw [detScheduleBanks_bank_of_ge hl j hj hu]
  rfl

lemma detRoutedBundle_m {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : U0_det ≤ Depth.uu l j) :
    (detRoutedBundle hl j hj hu).m =
      BankDet.distBank (1 / 1000 : ℚ) (Prop21.Mgrp l j) (Prop21.hEv l j) := rfl

lemma detScheduleBanks_m_heq_of_ge {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : U0_det ≤ Depth.uu l j) :
    HEq (detScheduleBanks.bank hl j hj).m
      (BankDet.distBank (1 / 1000 : ℚ) (Prop21.Mgrp l j) (Prop21.hEv l j)) := by
  rw [detScheduleBanks_bank_of_ge hl j hj hu]
  exact HEq.rfl

lemma detScheduleBanks_m_fst_val_of_ge {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : U0_det ≤ Depth.uu l j) (a : Fin (Prop21.Mgrp l j)) (e : Fin (Prop21.hEv l j)) :
    ((detScheduleBanks.bank hl j hj).m a e).1.1 =
      ((BankDet.distBank (1 / 1000 : ℚ) (Prop21.Mgrp l j) (Prop21.hEv l j) a e).1 : ℕ) := by
  rw [detScheduleBanks_bank_of_ge hl j hj hu]
  rfl

lemma detScheduleBanks_m_snd_val_of_ge {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : U0_det ≤ Depth.uu l j) (a : Fin (Prop21.Mgrp l j)) (e : Fin (Prop21.hEv l j)) :
    ((detScheduleBanks.bank hl j hj).m a e).2.1 =
      ((BankDet.distBank (1 / 1000 : ℚ) (Prop21.Mgrp l j) (Prop21.hEv l j) a e).2 : ℕ) := by
  rw [detScheduleBanks_bank_of_ge hl j hj hu]
  rfl

lemma detScheduleBanks_rt_k_of_ge {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : U0_det ≤ Depth.uu l j) :
    (detScheduleBanks.bank hl j hj).rt.k =
      BankDet.chooseK (BankDet.xiNum (1 / 1000 : ℚ)) (BankDet.xiDen (1 / 1000 : ℚ))
        (BankDet.chooseR (BankDet.gammaDen (1 / 1000 : ℚ)) (Prop21.Mgrp l j) (Prop21.hEv l j)) := by
  rw [detScheduleBanks_bank_of_ge hl j hj hu]
  rfl

lemma detRoutedBundle_rt {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : U0_det ≤ Depth.uu l j) :
    (detRoutedBundle hl j hj hu).rt =
      BankDet.binRouterOf
        (BankDet.chooseR (BankDet.gammaDen (1 / 1000 : ℚ)) (Prop21.Mgrp l j) (Prop21.hEv l j))
        (Prop21.hEv l j)
        (BankDet.chooseK (BankDet.xiNum (1 / 1000 : ℚ)) (BankDet.xiDen (1 / 1000 : ℚ))
          (BankDet.chooseR (BankDet.gammaDen (1 / 1000 : ℚ)) (Prop21.Mgrp l j) (Prop21.hEv l j)))
        (detDistBank_at hl j hj hu).2.2.1 := rfl

lemma detScheduleBanks_Rb_of_lt {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : Depth.uu l j < U0_det) :
    (detScheduleBanks.bank hl j hj).Rb = detFallbackS l j * Prop21.hEv l j := by
  rw [detScheduleBanks_bank_of_lt hl j hj hu]
  rfl

lemma detFallbackBundle_m (l j : ℕ) :
    (detFallbackBundle l j).m =
      Bank.binBank (Prop21.Mgrp l j) (Prop21.hEv l j) (detFallbackS l j)
        (Mgrp_le_detFallbackS_sq l j) := rfl

/-- This result holds under the hypotheses of `Graded.CompileV3.detScheduleBanks_packed_routed_of_ge`. Above `U0_det`, `BankDet.mkPackedBank` on `BankDet.distBank (1 / 1000 : ℚ)` satisfies the
full routing specification `PackedBank.Routed w (37 * 16008 + 8)` for every word width `w > 0`. -/
theorem detScheduleBanks_packed_routed_of_ge {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j < Depth.kk l)
    (hu : U0_det ≤ Depth.uu l j) (w : ℕ) (hw : 0 < w) :
    (BankDet.mkPackedBank (detDistBank_at hl j hj hu).2.2.1
      (BankDet.distBank (1 / 1000 : ℚ) (Prop21.Mgrp l j) (Prop21.hEv l j))).Routed
      w (37 * 16008 + 8) := by
  have hspec := detDistBank_at hl j hj hu
  have hkcost : (BankDet.chooseK (BankDet.xiNum thetaDet) (BankDet.xiDen thetaDet)
      (BankDet.chooseR qγ_det (Prop21.Mgrp l j) (Prop21.hEv l j)) + 1) *
      2 ^ (BankDet.chooseK (BankDet.xiNum thetaDet) (BankDet.xiDen thetaDet)
        (BankDet.chooseR qγ_det (Prop21.Mgrp l j) (Prop21.hEv l j))) ≤
      16008 * BankDet.chooseR qγ_det (Prop21.Mgrp l j) (Prop21.hEv l j) := by
    have h16008 : 8 + 4 * BankDet.xiDen thetaDet / BankDet.xiNum thetaDet = 16008 := by
      rw [xiNum_thetaDet, xiDen_thetaDet]
    simpa [h16008] using hspec.2.2.2.1
  exact BankDet.mkPackedBank_routed hspec.2.2.1 hspec.2.2.2.2.2.1 hkcost le_rfl
    hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2 w hw

end DetSchedule

end Graded.CompileV3
