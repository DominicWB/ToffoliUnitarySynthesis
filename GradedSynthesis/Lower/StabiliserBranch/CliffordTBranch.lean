import GradedSynthesis.Lower.StabiliserBranch.PhaseGateInjection
import GradedSynthesis.Lower.StabiliserBranch.BranchCut

/-!
# Stabiliser states of the branches of a Clifford and `T` circuit

Lemma 10.2 in Section 10.3 of the paper: one additional input qubit for each `T` or `T†` gate. For the
statement with given signs see `CliffordTSigns`.

* `PortionT a b`: a portion of a branch of a circuit without Toffoli gates, with `a` input and `b`
  output qubits.
* `branch_injection_cliffordT`: a nonzero unnormalised map `K` with `t` gates `T` or `T†` is
  `L (φ ⊗ τ_± ⊗ ⋯ ⊗ τ_±) = 2^{-t/2} K φ` for a linear map `L` from `a + t` to `b` qubits, chosen
  before the input, whose Choi vector is proportional to a stabiliser state on `a + b + t` qubits.
* `branch_description_cliffordT`: up to its scale, `K` is given by `m (2m + 1) + t` bits with
  `m = a + b + t`, one bit for the sign of each gate.
* `exists_portionT_of_kraus`: for every Kraus operator of a circuit without Toffoli gates there is
  such a portion with `⌈log₂ N⌉` input and output qubits. Its map agrees with the Kraus operator
  on the encoded input columns and on the output rows whose further qubits are all zero.
* `exists_cutT`: cutting a portion into two.
-/

open Matrix Finset

namespace Graded.Paper.Branch

open Lower GenModel DynCircGen

/-! ### Portions of a branch without Toffoli gates -/

/-- **A portion of a branch of a Clifford and `T` circuit** with `a` input qubits and `b` output
qubits: the live qubits at the start in a stated order, the operations with their measurement
outcomes, the output qubits in a stated order, and the outcomes for the other live qubits, which
are discarded at the end. -/
structure PortionT (a b : ℕ) where
  /-- The live qubits at the start. -/
  live : Finset ℕ
  /-- Their order. -/
  inp : Fin a ≃ Wr live
  /-- The operations. -/
  ops : List BranchOp
  /-- The output qubits in order. -/
  out : Fin b → ℕ
  /-- The outcomes for the remaining live qubits, which are discarded. -/
  rest : Bits (Wr (restG (after live ops) out))
  /-- The operations are legal, and none is a Toffoli gate. -/
  valid : ValidOpsT live ops
  /-- The output qubits are distinct. -/
  out_injective : Function.Injective out
  /-- The output qubits are live. -/
  out_live : ∀ i, out i ∈ after live ops

namespace PortionT

variable {a b : ℕ}

/-- **The unnormalised linear map of a portion of a branch.** -/
noncomputable def map (p : PortionT a b) : Matrix (Bits (Fin b)) (Bits (Fin a)) ℂ :=
  Matrix.of fun x y =>
    (outG (after p.live p.ops) p.out p.rest * mapOn p.live p.ops) x (y ∘ p.inp.symm)

/-- The number of `T` and `T†` gates of a portion of a branch. -/
def tCount (p : PortionT a b) : ℕ := phaseCount p.ops

end PortionT

lemma validOpsT_append {L : Finset ℕ} {ops ops' : List BranchOp} :
    ValidOpsT L (ops ++ ops') ↔ ValidOpsT L ops ∧ ValidOpsT (after L ops) ops' := by
  induction ops generalizing L with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons o ops ih =>
    constructor
    · intro h; exact ⟨⟨h.1, (ih.1 h.2).1⟩, (ih.1 h.2).2⟩
    · intro h; exact ⟨h.1.1, ih.2 ⟨h.1.2, h.2⟩⟩

lemma phaseCount_append (ops ops' : List BranchOp) :
    phaseCount (ops ++ ops') = phaseCount ops + phaseCount ops' := by
  simp [phaseCount]

lemma validOpsT_prep {L : Finset ℕ} {ws : List ℕ} (h : ws.Nodup) (hL : ∀ w ∈ ws, w ∉ L) :
    ValidOpsT L (ws.map .prep) := by
  induction ws generalizing L with
  | nil => trivial
  | cons w ws ih =>
    have h1 := List.nodup_cons.1 h
    refine ⟨hL w List.mem_cons_self, ih h1.2 fun v hv => ?_⟩
    change v ∉ insert w L
    rw [Finset.mem_insert, not_or]
    exact ⟨fun h2 => h1.1 (h2 ▸ hv), hL v (List.mem_cons_of_mem _ hv)⟩

lemma phaseCount_prep (ws : List ℕ) : phaseCount (ws.map .prep) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.map_cons, phaseCount_cons, ih]; rfl

variable {n : ℕ}

/-- The operations of a branch of a circuit without Toffoli gates are legal, and its output qubits
are distinct and live. -/
theorem IsBranch.validT {L : Finset ℕ} {c : DynCircGen24 n} {ops : List BranchOp}
    {out : Fin n → ℕ} (h : IsBranch L c ops out) (hw : c.WF L) (hc : c.NoToffoli) :
    ValidOpsT L ops ∧ Function.Injective out ∧ ∀ i, out i ∈ after L ops := by
  induction h with
  | stop L out => exact ⟨trivial, hw⟩
  | prep _ ih => exact ⟨⟨hw.1, (ih hw.2 hc).1⟩, (ih hw.2 hc).2⟩
  | gate _ ih => exact ⟨⟨⟨hc.1, hw.1⟩, (ih hw.2 hc.2).1⟩, (ih hw.2 hc.2).2⟩
  | meas_false _ ih => exact ⟨⟨hw.1, (ih hw.2.1 hc.1).1⟩, (ih hw.2.1 hc.1).2⟩
  | meas_true _ ih => exact ⟨⟨hw.1, (ih hw.2.2 hc.2).1⟩, (ih hw.2.2 hc.2).2⟩
  | reset β _ ih => exact ⟨⟨hw.1, (ih hw.2 hc).1⟩, (ih hw.2 hc).2⟩
  | discard β _ ih => exact ⟨⟨hw.1, (ih hw.2 hc).1⟩, (ih hw.2 hc).2⟩

/-- A branch has at most `tcount` gates `T` and `T†`. -/
theorem IsBranch.phaseCount_le {L : Finset ℕ} {c : DynCircGen24 n} {ops : List BranchOp}
    {out : Fin n → ℕ} (h : IsBranch L c ops out) : phaseCount ops ≤ c.tcount := by
  induction h with
  | stop L out => exact le_rfl
  | prep _ ih => rw [phaseCount_cons]; exact (Nat.zero_add _).le.trans ih
  | gate _ ih => rw [phaseCount_cons]; exact Nat.add_le_add_left ih _
  | meas_false _ ih =>
    rw [phaseCount_cons]; exact ((Nat.zero_add _).le.trans ih).trans (le_max_left _ _)
  | meas_true _ ih =>
    rw [phaseCount_cons]; exact ((Nat.zero_add _).le.trans ih).trans (le_max_right _ _)
  | reset β _ ih => rw [phaseCount_cons]; exact (Nat.zero_add _).le.trans ih
  | discard β _ ih => rw [phaseCount_cons]; exact (Nat.zero_add _).le.trans ih

/-! ### The portion of an entire branch -/

section Whole

variable {k n : ℕ} {M : Finset ℕ} {ops : List BranchOp} {out : Fin n → ℕ}

/-- **The portion of an entire branch**: prepare the qubits after the first `k`, perform the
operations of the branch, and keep the first `k` output qubits. -/
def wholePortionT (hkn : k ≤ n)
    (hM : after (Finset.range k) ((extraQubits k n).map .prep) = M) (hv : ValidOpsT M ops)
    (hinj : Function.Injective out) (hout : ∀ i, out i ∈ after M ops)
    (u : Bits (Wr (restG (after M ops) out))) : PortionT k k where
  live := Finset.range k
  inp := rangeEquiv k
  ops := (extraQubits k n).map .prep ++ ops
  out := out ∘ Fin.castLE hkn
  rest := fun r => restB hkn u ⟨r.1, mem_restG_congr (by rw [after_append, hM]) r.2⟩
  valid := validOpsT_append.2 ⟨validOpsT_prep (extra_nodup k n) (extra_disjoint k n), by
    rw [hM]; exact hv⟩
  out_injective := hinj.comp (Fin.castLE_injective hkn)
  out_live := fun i => by rw [after_append, hM]; exact hout _

/-- The map of the portion: the map of the branch with zeros on the further qubits. -/
lemma wholePortionT_map (hkn : k ≤ n)
    (hM : after (Finset.range k) ((extraQubits k n).map .prep) = M) (hv : ValidOpsT M ops)
    (hinj : Function.Injective out) (hout : ∀ i, out i ∈ after M ops)
    (u : Bits (Wr (restG (after M ops) out))) (x y : Bits (Fin k)) :
    (wholePortionT hkn hM hv hinj hout u).map x y =
      (outG (after M ops) out u * mapOn M ops) (extB x)
        (fun v => if h : v.1 < k then y ⟨v.1, h⟩ else false) := by
  subst hM
  have hA := after_append (Finset.range k) ((extraQubits k n).map BranchOp.prep) ops
  change (outG (after (Finset.range k) ((extraQubits k n).map BranchOp.prep ++ ops))
    (out ∘ Fin.castLE hkn) _ * mapOn (Finset.range k)
      ((extraQubits k n).map BranchOp.prep ++ ops)) x (y ∘ (rangeEquiv k).symm) = _
  rw [Matrix.mul_apply, Matrix.mul_apply, ← sum_bits_congr hA]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mapOn_append, ← outG_castLE hkn hinj hout u]
  congr 1
  · exact outG_congr hA (restB hkn u) x z
  · rw [Matrix.mul_apply, Finset.sum_eq_single
      (fun v => if h : v.1 < k then y ⟨v.1, h⟩ else false)]
    · rw [mapOn_prep (extra_nodup k n) (extra_disjoint k n), if_pos, mul_one]
      funext v
      by_cases h : v.1 < k
      · rw [dif_pos h, dif_pos (Finset.mem_range.2 h)]; rfl
      · rw [dif_neg h, dif_neg (fun h' => h (Finset.mem_range.1 h'))]
    · intro m _ hm
      rw [mapOn_prep (extra_nodup k n) (extra_disjoint k n), if_neg, mul_zero]
      rintro rfl
      refine hm (funext fun v => ?_)
      by_cases h : v.1 < k
      · rw [dif_pos h, dif_pos (Finset.mem_range.2 h)]; rfl
      · rw [dif_neg h, dif_neg (fun h' => h (Finset.mem_range.1 h'))]
    · intro h; exact absurd (Finset.mem_univ _) h

end Whole

/-- **The map of an entire branch, with its output qubits.** The portion of
`exists_portionT_of_kraus` is `wholePortionT` for one branch of the circuit: its output qubits are the
first `⌈log₂ N⌉` output qubits of the circuit, and the outcomes for all other qubits are given. -/
theorem exists_wholePortionT_of_kraus {N : ℕ} (p : PaperCircuitGen24 N) (hw : p.WF)
    (hc : p.NoToffoli) {K : Matrix (Bits (Fin p.n)) (Fin N) ℂ} (hK : K ∈ p.kraus) :
    ∃ (P : PortionT (Nat.clog 2 N) (Nat.clog 2 N)) (ops : List BranchOp) (out : Fin p.n → ℕ)
      (hv : ValidOpsT (Finset.range p.n) ops) (hinj : Function.Injective out)
      (hout : ∀ i, out i ∈ after (Finset.range p.n) ops)
      (u : Bits (Wr (restG (after (Finset.range p.n) ops) out))),
      P.tCount ≤ p.tcount ∧ IsBranch (Finset.range p.n) p.prog ops out ∧
      P = wholePortionT (Nat.clog_le_of_le_pow p.dim_le)
        (after_extra (Nat.clog_le_of_le_pow p.dim_le)) hv hinj hout u ∧
      ∀ (x : Bits (Fin (Nat.clog 2 N))) (j : Fin N),
        P.map x (binEnc (Nat.clog 2 N) j) = K (extB x) j := by
  have hkn : Nat.clog 2 N ≤ p.n := Nat.clog_le_of_le_pow p.dim_le
  obtain ⟨K₀, hK₀, rfl⟩ := List.mem_map.1 hK
  obtain ⟨ops, out, u, hb, rfl⟩ := exists_branch_of_mem_kraus hw K₀ hK₀
  obtain ⟨hv, hinj, hout⟩ := hb.validT hw hc
  refine ⟨wholePortionT hkn (after_extra hkn) hv hinj hout u, ops, out, hv, hinj, hout, u, ?_, hb,
    rfl, fun x j => ?_⟩
  · change phaseCount ((extraQubits (Nat.clog 2 N) p.n).map .prep ++ ops) ≤ _
    rw [phaseCount_append, phaseCount_prep, zero_add]
    exact hb.phaseCount_le
  · rw [wholePortionT_map]
    refine Eq.trans (congrArg _ ?_) (mul_bemb_apply _ _ (extB x) j).symm
    funext v
    have hj : (j : ℕ) < 2 ^ Nat.clog 2 N := j.2.trans_le (Nat.le_pow_clog (by norm_num) N)
    by_cases h : v.1 < Nat.clog 2 N
    · rw [dif_pos h]; rfl
    · rw [dif_neg h]
      exact (Nat.testBit_lt_two_pow (hj.trans_le (Nat.pow_le_pow_right (by norm_num)
        (not_lt.1 h)))).symm

/-- **The map of an entire branch of a Clifford and `T` circuit.** For every Kraus operator `K` of
a circuit without Toffoli gates there is a portion of a branch with `k = ⌈log₂ N⌉` input and `k`
output qubits, with at most as many `T` and `T†` gates as the circuit, whose map has the matrix
elements `K (bin i) j`. -/
theorem exists_portionT_of_kraus {N : ℕ} (p : PaperCircuitGen24 N) (hw : p.WF)
    (hc : p.NoToffoli) {K : Matrix (Bits (Fin p.n)) (Fin N) ℂ} (hK : K ∈ p.kraus) :
    ∃ P : PortionT (Nat.clog 2 N) (Nat.clog 2 N), P.tCount ≤ p.tcount ∧
      (∃ (ops : List BranchOp) (out : Fin p.n → ℕ), IsBranch (Finset.range p.n) p.prog ops out ∧
        P.live = Finset.range (Nat.clog 2 N) ∧
        P.ops = (extraQubits (Nat.clog 2 N) p.n).map .prep ++ ops) ∧
      ∀ (x : Bits (Fin (Nat.clog 2 N))) (j : Fin N),
        P.map x (binEnc (Nat.clog 2 N) j) = K (extB x) j := by
  obtain ⟨P, ops, out, _, _, _, _, hP, hb, rfl, h⟩ := exists_wholePortionT_of_kraus p hw hc hK
  exact ⟨_, hP, ⟨ops, out, hb, rfl, rfl⟩, h⟩

end Graded.Paper.Branch

namespace Graded.Paper.Stabiliser

open Lower hiding Gate24
open GenModel DynCircGen Branch

section Main

variable {a b t : ℕ}

/-! ### The injection lemma with `T` gates -/

/-- The path-sum state of a portion of a branch with `t` gates `T` or `T†`. -/
lemma exists_pathSum_cliffordT (p : PortionT a b) (ht : p.tCount = t) :
    ∃ (σ : Fin t → Bool) (Ψ : Bits (Fin b ⊕ (Fin a ⊕ Fin t)) → ℂ), IsPS Ψ ∧ ∀ x y,
      ∑ m, Ψ (Sum.elim x (Sum.elim y m)) * tausT σ m =
        (((Real.sqrt 2)⁻¹ ^ t : ℝ) : ℂ) * p.map x y := by
  obtain ⟨J, i1, i2, σ, Ψ, hJ, hΨ, hrel⟩ :=
    contraction_cliffordT p.ops p.live p.valid (bellIn p.inp) (isPS_bellIn p.inp)
  have ht' : phaseCount p.ops = t := ht
  rw [ht'] at hJ hrel
  let e : J ≃ Fin t := Fintype.equivFinOfCardEq hJ
  have hΨ1 := isPS_actR_outG p.out_injective p.out_live p.rest hΨ
  let E : Fin b ⊕ (Fin a ⊕ Fin t) ≃ Fin b ⊕ (Fin a ⊕ J) :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) e.symm)
  refine ⟨σ ∘ e.symm, _, hΨ1.reindex E, fun x y => ?_⟩
  let F : Bits J ≃ Bits (Fin t) := Equiv.arrowCongr e (Equiv.refl _)
  have hF : ∀ m : Bits J, tausT (σ ∘ e.symm) (F m) = tausT σ m := by
    intro m
    refine (Fintype.prod_equiv e _ _ fun j => ?_).symm
    change _ = tauT (σ (e.symm (e j))) fun _ => m (e.symm (e j))
    rw [e.symm_apply_apply]
  rw [← Fintype.sum_equiv F (fun m => actR (outG (after p.live p.ops) p.out p.rest) Ψ
    (Sum.elim x (Sum.elim y m)) * tausT σ m) _ fun m => by
      rw [hF]
      refine congrArg (· * _) (congrArg _ (funext fun k => ?_))
      rcases k with k | k | j
      · rfl
      · rfl
      · change m j = m (e.symm (e j))
        rw [e.symm_apply_apply]]
  have h1 : ∀ m, actR (outG (after p.live p.ops) p.out p.rest) Ψ (Sum.elim x (Sum.elim y m)) =
      ∑ z, outG (after p.live p.ops) p.out p.rest x z * Ψ (Sum.elim z (Sum.elim y m)) := fun m => by
    simp only [actR, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h2 : ∀ z, ∑ m, outG (after p.live p.ops) p.out p.rest x z * Ψ (Sum.elim z (Sum.elim y m)) *
      tausT σ m = outG (after p.live p.ops) p.out p.rest x z *
        ((((Real.sqrt 2)⁻¹ ^ t : ℝ) : ℂ) * mapOn p.live p.ops z (y ∘ p.inp.symm)) := by
    intro z
    rw [← actR_bellIn p.inp (mapOn p.live p.ops) z y, ← hrel, Finset.mul_sum]
    exact sum_congr rfl fun m _ => by ring
  simp_rw [h2]
  change _ = _ * (outG (after p.live p.ops) p.out p.rest * mapOn p.live p.ops) x _
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact sum_congr rfl fun z _ => by ring

lemma sqrt_two_pow_ne_zero (t : ℕ) : (((Real.sqrt 2)⁻¹ ^ t : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (pow_ne_zero _ (by positivity))

/-- The path-sum state of a nonzero map is not zero. -/
lemma pathSum_ne_zero {p : PortionT a b} (hp : p.map ≠ 0) {σ : Fin t → Bool}
    {Ψ : Bits (Fin b ⊕ (Fin a ⊕ Fin t)) → ℂ}
    (hrel : ∀ x y, ∑ m, Ψ (Sum.elim x (Sum.elim y m)) * tausT σ m =
      (((Real.sqrt 2)⁻¹ ^ t : ℝ) : ℂ) * p.map x y) : Ψ ≠ 0 := by
  rintro rfl
  refine hp (Matrix.ext fun x y => ?_)
  have h := hrel x y
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (sqrt_two_pow_ne_zero t)

/-- The linear map and its Choi vector from a path-sum state. -/
lemma injection_of_pathSum {p : PortionT a b} (hp : p.map ≠ 0) {σ : Fin t → Bool}
    {Ψ : Bits (Fin b ⊕ (Fin a ⊕ Fin t)) → ℂ} (hΨ : IsPS Ψ)
    (hrel : ∀ x y, ∑ m, Ψ (Sum.elim x (Sum.elim y m)) * tausT σ m =
      (((Real.sqrt 2)⁻¹ ^ t : ℝ) : ℂ) * p.map x y) :
    ∃ L : Matrix (Bits (Fin b)) (Bits (Fin a ⊕ Fin t)) ℂ,
      (∀ φ : Bits (Fin a) → ℂ, L *ᵥ tensor φ (tausT σ) =
        (((Real.sqrt 2)⁻¹ ^ t : ℝ) : ℂ) • p.map *ᵥ φ) ∧
      ∃ s, IsStabiliserState s ∧ ∃ c : ℂ, c ≠ 0 ∧ choi L = c • s := by
  refine ⟨Matrix.of fun x q => Ψ (Sum.elim x q), fun φ => ?_, ?_⟩
  · funext x
    rw [Pi.smul_apply, smul_eq_mul]
    simp only [mulVec, dotProduct, of_apply, tensor]
    rw [sum_joint, Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, ← hrel, Finset.sum_mul]
    exact sum_congr rfl fun m _ => by
      rw [Sum.elim_comp_inl, Sum.elim_comp_inr]; ring
  · obtain ⟨s, hs, c, hc, hΨs⟩ := exists_stabiliser_of_isPS hΨ (pathSum_ne_zero hp hrel)
    refine ⟨s, hs, (((Real.sqrt (2 ^ Fintype.card (Fin a ⊕ Fin t)))⁻¹ : ℝ) : ℂ) * c,
      mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) hc, funext fun w => ?_⟩
    rw [choi, of_apply, Sum.elim_comp_inl_inr, hΨs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_assoc]

/-- **Stabiliser representation of a portion of a branch with `T` gates**
(Lemma 10.2). Consider a portion of a branch of a Clifford and `T` circuit with `a` input qubits,
`b` output qubits and `t` gates `T` or `T†`, whose unnormalised linear map `K` is not zero. There
are signs, one for each of these gates, and a linear map `L` from `q = a + t` qubits to `b` qubits,
chosen before the input, such that `L (|φ⟩ ⊗ |τ_±⟩ ⊗ ⋯ ⊗ |τ_±⟩) = 2^{-t/2} K |φ⟩` for every input
`|φ⟩`, and the Choi vector of `L` is proportional to a stabiliser state on `b + q` qubits. -/
theorem branch_injection_cliffordT (p : PortionT a b) (ht : p.tCount = t) (hp : p.map ≠ 0) :
    ∃ (σ : Fin t → Bool) (L : Matrix (Bits (Fin b)) (Bits (Fin a ⊕ Fin t)) ℂ),
      (∀ φ : Bits (Fin a) → ℂ, L *ᵥ tensor φ (tausT σ) =
        (((Real.sqrt 2)⁻¹ ^ t : ℝ) : ℂ) • p.map *ᵥ φ) ∧
      ∃ s, IsStabiliserState s ∧ ∃ c : ℂ, c ≠ 0 ∧ choi L = c • s := by
  obtain ⟨σ, Ψ, hΨ, hrel⟩ := exists_pathSum_cliffordT p ht
  exact ⟨σ, injection_of_pathSum hp hΨ hrel⟩

/-- **The description of a portion of a branch with `T` gates** (Lemma 10.2). For given `a`, `b`
and `t` there is one decoder such that the map `K ≠ 0` of every portion of a branch with `a` input
qubits, `b` output qubits and `t` gates `T` or `T†` is, up to its scale, the value of the decoder at
`m (2m + 1) + t` bits, `m = a + b + t`: the generators of a stabiliser state on `m` qubits and one
bit per gate for its sign. -/
theorem branch_description_cliffordT (a b t : ℕ) :
    ∃ dec : (Fin ((a + b + t) * (2 * (a + b + t) + 1) + t) → Bool) →
        Matrix (Bits (Fin b)) (Bits (Fin a)) ℂ,
      ∀ p : PortionT a b, p.tCount = t → p.map ≠ 0 →
        ∃ s, ∃ c : ℂ, c ≠ 0 ∧ dec s = c • p.map := by
  have hq : Fintype.card (Fin b ⊕ (Fin a ⊕ Fin t)) = a + b + t := by
    simp only [Fintype.card_sum, Fintype.card_fin]; ring
  have hcard : Fintype.card (Fin ((a + b + t) * (2 * (a + b + t) + 1) + t) → Bool) =
      Fintype.card ((Fin b ⊕ (Fin a ⊕ Fin t) → SignedPauli (Fin b ⊕ (Fin a ⊕ Fin t))) ×
        (Fin t → Bool)) := by
    rw [Fintype.card_prod, card_generators, hq, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, pow_add]
  let e := Fintype.equivOfCardEq hcard
  refine ⟨fun s => Matrix.of fun x y => ∑ m, decodeGenerators (e s).1 (Sum.elim x (Sum.elim y m)) *
    tausT (e s).2 m, fun p ht hp => ?_⟩
  obtain ⟨σ, Ψ, hΨ, hrel⟩ := exists_pathSum_cliffordT p ht
  obtain ⟨s, hs, c, hc, hΨs⟩ := exists_stabiliser_of_isPS hΨ (pathSum_ne_zero hp hrel)
  obtain ⟨g, d, hd, hg⟩ := hs.exists_decode
  refine ⟨e.symm (g, σ), d * c⁻¹ * (((Real.sqrt 2)⁻¹ ^ t : ℝ) : ℂ),
    mul_ne_zero (mul_ne_zero hd (inv_ne_zero hc)) (sqrt_two_pow_ne_zero t),
    Matrix.ext fun x y => ?_⟩
  change ∑ m, decodeGenerators (e (e.symm (g, σ))).1 (Sum.elim x (Sum.elim y m)) *
    tausT (e (e.symm (g, σ))).2 m = _
  rw [e.apply_symm_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← hrel, Finset.mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [hg, hΨs]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

end Main

/-! ### Cutting a portion -/

/-- **Cutting a portion of a branch with `T` gates** (Section 10.5). If the operations are `ops₁`
followed by `ops₂`, the map is the product of the maps of two portions. The outputs of the first
portion are all the qubits in use at the cut, in some order, and the inputs of the second portion
are the same qubits in the same order. -/
theorem exists_cutT {a b : ℕ} (P : PortionT a b) (ops₁ ops₂ : List BranchOp)
    (h : P.ops = ops₁ ++ ops₂) :
    ∃ (P₁ : PortionT a (after P.live ops₁).card) (P₂ : PortionT (after P.live ops₁).card b),
      P₁.ops = ops₁ ∧ P₂.ops = ops₂ ∧ P₂.live = after P.live ops₁ ∧
      (∀ i, P₁.out i = (P₂.inp i).1) ∧ P.map = P₂.map * P₁.map := by
  obtain ⟨L, inp, ops, out, rest, hv, hinj, hout⟩ := P
  change ops = ops₁ ++ ops₂ at h
  subst h
  have hA := after_append L ops₁ ops₂
  obtain ⟨hv₁, hv₂⟩ := validOpsT_append.1 hv
  let P₁ : PortionT a (after L ops₁).card :=
    { live := L, inp := inp, ops := ops₁, out := fun i => (cutOrder (after L ops₁) i).1,
      rest := fun _ => false, valid := hv₁,
      out_injective := fun i i' h' => (cutOrder _).injective (Subtype.ext h'),
      out_live := fun i => (cutOrder _ i).2 }
  let P₂ : PortionT (after L ops₁).card b :=
    { live := after L ops₁, inp := cutOrder _, ops := ops₂, out := out,
      rest := fun r => rest ⟨r.1, mem_restG_congr hA.symm r.2⟩, valid := hv₂,
      out_injective := hinj, out_live := fun i => by rw [← hA]; exact hout i }
  refine ⟨P₁, P₂, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  have h1 : ∀ x y, P₁.map x y = mapOn L ops₁ (x ∘ (cutOrder _).symm) (y ∘ inp.symm) := by
    intro x y
    change (outG (after L ops₁) (fun i => (cutOrder (after L ops₁) i).1) _ * mapOn L ops₁) x _ = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ (cutOrder _).symm)]
    · rw [outG_cutOrder, if_pos rfl, one_mul]
    · intro z _ hz
      rw [outG_cutOrder, if_neg hz, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  ext x y
  change (outG (after L (ops₁ ++ ops₂)) out rest * mapOn L (ops₁ ++ ops₂)) x (y ∘ inp.symm) = _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h2 : ∑ z, P₂.map x z * P₁.map z y =
      ∑ z : Bits (Wr (after L ops₁)), (outG (after (after L ops₁) ops₂) out P₂.rest *
        mapOn (after L ops₁) ops₂) x z * mapOn L ops₁ z (y ∘ inp.symm) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr (cutOrder _) (Equiv.refl Bool)) _ _ fun z => ?_
    rw [h1]
    rfl
  rw [h2]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← sum_bits_congr hA]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mapOn_append, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_assoc, ← outG_congr hA P₂.rest x z]

end Graded.Paper.Stabiliser
