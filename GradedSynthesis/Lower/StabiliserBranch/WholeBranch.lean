import GradedSynthesis.Lower.StabiliserBranch.GoodBranch

/-!
# The map of an entire branch on the data qubits

Section 10.3 of the paper: all the work qubits are discarded, so the map of an entire branch has
just `n` input and `n` output qubits. Here the circuit may return further qubits, which are zero
for the ideal output; `exists_portion_of_kraus` writes the compressed map of a branch as the map
of a portion `Portion k k`, `k = ⌈log₂ N⌉`. The portion first prepares the other qubits and at the
end discards every qubit outside the first `k` output qubits.
-/

open Matrix

namespace Graded.Paper.Branch

open Lower GenModel DynCircGen

/-! ### Preparation of a list of qubits -/

lemma mem_after_prep {L : Finset ℕ} {ws : List ℕ} {v : ℕ} :
    v ∈ after L (ws.map .prep) ↔ v ∈ L ∨ v ∈ ws := by
  induction ws generalizing L with
  | nil => simp [after]
  | cons w ws ih =>
    change v ∈ after (insert w L) (ws.map .prep) ↔ _
    rw [ih, Finset.mem_insert, List.mem_cons]
    tauto

lemma validOps_prep {L : Finset ℕ} {ws : List ℕ} (h : ws.Nodup) (hL : ∀ w ∈ ws, w ∉ L) :
    ValidOps L (ws.map .prep) := by
  induction ws generalizing L with
  | nil => trivial
  | cons w ws ih =>
    have h1 := List.nodup_cons.1 h
    refine ⟨hL w List.mem_cons_self, ih h1.2 fun v hv => ?_⟩
    change v ∉ insert w L
    rw [Finset.mem_insert, not_or]
    exact ⟨fun h2 => h1.1 (h2 ▸ hv), hL v (List.mem_cons_of_mem _ hv)⟩

lemma tofs_prep (ws : List ℕ) : tofs (ws.map .prep) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [tofs, BranchOp.tof] using ih

/-- The map of a list of preparations: the new qubits are zero. -/
lemma mapOn_prep {L : Finset ℕ} {ws : List ℕ} (h : ws.Nodup) (hL : ∀ w ∈ ws, w ∉ L)
    (x : Bits (Wr (after L (ws.map .prep)))) (y : Bits (Wr L)) :
    mapOn L (ws.map .prep) x y =
      if x = fun v => if hv : v.1 ∈ L then y ⟨v.1, hv⟩ else false then 1 else 0 := by
  induction ws generalizing L with
  | nil =>
    refine (Matrix.one_apply (i := (x : Bits (Wr L))) (j := y)).trans (if_congr ?_ rfl rfl)
    have : (fun v : Wr L => if hv : v.1 ∈ L then y ⟨v.1, hv⟩ else false) = y := by
      funext v
      rw [dif_pos v.2]
    exact (Eq.congr_right this).symm
  | cons w ws ih =>
    have h1 := List.nodup_cons.1 h
    have hw : w ∉ L := hL w List.mem_cons_self
    have hL' : ∀ v ∈ ws, v ∉ insert w L := fun v hv => by
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h2 => h1.1 (h2 ▸ hv), hL v (List.mem_cons_of_mem _ hv)⟩
    suffices key : ∀ x' : Bits (Wr (after (insert w L) (ws.map .prep))),
        (mapOn (insert w L) (ws.map .prep) * bemb (prepBitsG L w)) x' y =
          if x' = fun v => if hv : v.1 ∈ L then y ⟨v.1, hv⟩ else false then 1 else 0 from key x
    clear x
    intro x
    rw [Matrix.mul_apply, Finset.sum_eq_single (prepBitsG L w y)]
    · rw [bemb_apply, if_pos rfl, mul_one]
      refine (ih h1.2 hL' x (prepBitsG L w y)).trans (if_congr ?_ rfl rfl)
      have : (fun v : Wr (after (insert w L) (ws.map .prep)) =>
          if hv : v.1 ∈ insert w L then prepBitsG L w y ⟨v.1, hv⟩ else false) =
          fun v => if hv : v.1 ∈ L then y ⟨v.1, hv⟩ else false := by
        funext v
        by_cases hvw : v.1 = w
        · have h2 : v.1 ∉ L := by rw [hvw]; exact hw
          rw [dif_neg h2, dif_pos (Finset.mem_insert.2 (Or.inl hvw))]
          simp only [prepBitsG, hvw, dif_pos]
        · by_cases hv : v.1 ∈ L
          · rw [dif_pos hv, dif_pos (Finset.mem_insert_of_mem hv)]
            simp only [prepBitsG, hvw, dif_neg, not_false_eq_true]
          · rw [dif_neg hv, dif_neg]
            rw [Finset.mem_insert, not_or]
            exact ⟨hvw, hv⟩
      exact Eq.congr_right this
    · intro z _ hz
      rw [bemb_apply, if_neg hz, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'

/-! ### Fewer output qubits -/

/-- The value of `n` output qubits of which only the first `k` can be nonzero. -/
def extB {k n : ℕ} (x : Bits (Fin k)) : Bits (Fin n) :=
  fun i => if h : i.1 < k then x ⟨i, h⟩ else false

lemma extB_binEnc {k n i : ℕ} (hi : i < 2 ^ k) : extB (n := n) (binEnc k i) = binEnc n i := by
  funext l
  unfold extB binEnc
  split_ifs with h
  · rfl
  · exact (Nat.testBit_lt_two_pow (hi.trans_le (Nat.pow_le_pow_right (by norm_num)
      (not_lt.1 h)))).symm

/-- The outcomes when the output qubits after the first `k` are discarded with outcome zero. -/
def restB {k n : ℕ} (hkn : k ≤ n) {L : Finset ℕ} {out : Fin n → ℕ}
    (u : Bits (Wr (restG L out))) : Bits (Wr (restG L (out ∘ Fin.castLE hkn))) :=
  fun r => if h : r.1 ∈ restG L out then u ⟨r.1, h⟩ else false

lemma outG_castLE {k n : ℕ} (hkn : k ≤ n) {L : Finset ℕ} {out : Fin n → ℕ}
    (hinj : Function.Injective out) (hout : ∀ i, out i ∈ L) (u : Bits (Wr (restG L out)))
    (x : Bits (Fin k)) (z : Bits (Wr L)) :
    outG L (out ∘ Fin.castLE hkn) (restB hkn u) x z = outG L out u (extB x) z := by
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun i hi => ?_, fun r => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨fun i hi => ?_, fun r => ?_⟩⟩ rfl rfl
  · unfold extB
    split_ifs with h
    · exact h1 ⟨i, h⟩ hi
    · have hr : out i ∈ restG L (out ∘ Fin.castLE hkn) := by
        refine Finset.mem_filter.2 ⟨hout i, fun j hj => h ?_⟩
        have := congrArg Fin.val (hinj hj)
        simp only [Fin.val_castLE] at this
        omega
      have h3 := h2 ⟨out i, hr⟩
      rw [h3, restB, dif_neg]
      intro h4
      exact (Finset.mem_filter.1 h4).2 i rfl
  · have hr := Finset.mem_filter.1 r.2
    have hr' : r.1 ∈ restG L (out ∘ Fin.castLE hkn) :=
      Finset.mem_filter.2 ⟨hr.1, fun j => hr.2 _⟩
    have h3 := h2 ⟨r.1, hr'⟩
    rw [h3, restB, dif_pos r.2]
  · have h3 := h1 (Fin.castLE hkn i) hi
    refine h3.trans ?_
    unfold extB
    rw [dif_pos (show (Fin.castLE hkn i).1 < k from i.2)]
    rfl
  · have hr := Finset.mem_filter.1 r.2
    unfold restB
    split_ifs with h
    · exact h2 ⟨r.1, h⟩
    · have : ∃ i, out i = r.1 := by
        by_contra hcon
        push Not at hcon
        exact h (Finset.mem_filter.2 ⟨hr.1, hcon⟩)
      obtain ⟨i, hi⟩ := this
      have h4 : ∀ (q : ℕ) (hq : q ∈ L), out i = q → z ⟨q, hq⟩ = extB x i := by
        rintro q hq rfl
        exact h1 i hq
      rw [h4 r.1 hr.1 hi]
      unfold extB
      rw [dif_neg]
      intro h5
      exact hr.2 ⟨i, h5⟩ hi

/-! ### The portion of an entire branch -/

/-- The data qubits in order. -/
def rangeEquiv (k : ℕ) : Fin k ≃ Wr (Finset.range k) where
  toFun i := ⟨i, Finset.mem_range.2 i.2⟩
  invFun w := ⟨w.1, Finset.mem_range.1 w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The qubits outside the first `k` among `n`. -/
def extraQubits (k n : ℕ) : List ℕ := List.range' k (n - k)

lemma after_extra {k n : ℕ} (hkn : k ≤ n) :
    after (Finset.range k) ((extraQubits k n).map .prep) = Finset.range n := by
  ext v
  rw [mem_after_prep, extraQubits, List.mem_range'_1, Finset.mem_range, Finset.mem_range]
  omega

lemma extra_disjoint (k n : ℕ) : ∀ w ∈ extraQubits k n, w ∉ Finset.range k := by
  intro w hw
  rw [extraQubits, List.mem_range'_1] at hw
  rw [Finset.mem_range]
  omega

lemma extra_nodup (k n : ℕ) : (extraQubits k n).Nodup := List.nodup_range'

lemma mem_restG_congr {S S' : Finset ℕ} (h : S = S') {b : ℕ} {out : Fin b → ℕ} {r : ℕ}
    (hr : r ∈ restG S out) : r ∈ restG S' out := h ▸ hr

section Whole

variable {k n : ℕ} {M : Finset ℕ} {ops : List BranchOp} {out : Fin n → ℕ}

/-- **The portion of an entire branch**: prepare the qubits after the first `k`, perform the
operations of the branch, and keep the first `k` output qubits. -/
def wholePortion (hkn : k ≤ n)
    (hM : after (Finset.range k) ((extraQubits k n).map .prep) = M) (hv : ValidOps M ops)
    (hinj : Function.Injective out) (hout : ∀ i, out i ∈ after M ops)
    (u : Bits (Wr (restG (after M ops) out))) : Portion k k where
  live := Finset.range k
  inp := rangeEquiv k
  ops := (extraQubits k n).map .prep ++ ops
  out := out ∘ Fin.castLE hkn
  rest := fun r => restB hkn u ⟨r.1, mem_restG_congr (by rw [after_append, hM]) r.2⟩
  valid := validOps_append.2 ⟨validOps_prep (extra_nodup k n) (extra_disjoint k n), by
    rw [hM]; exact hv⟩
  out_injective := hinj.comp (Fin.castLE_injective hkn)
  out_live := fun i => by rw [after_append, hM]; exact hout _

lemma sum_bits_congr {S S' : Finset ℕ} (h : S = S') (f : Bits (Wr S') → ℂ) :
    ∑ z : Bits (Wr S), f (fun w => z ⟨w.1, by rw [h]; exact w.2⟩) = ∑ z, f z := by
  subst h
  rfl

lemma outG_congr {S S' : Finset ℕ} (h : S = S') {b : ℕ} {out : Fin b → ℕ}
    (u : Bits (Wr (restG S' out))) (x : Bits (Fin b)) (z : Bits (Wr S)) :
    outG S out (fun r => u ⟨r.1, mem_restG_congr h r.2⟩) x z =
      outG S' out u x (fun w => z ⟨w.1, by rw [h]; exact w.2⟩) := by
  subst h
  rfl

/-- The map of the portion: the map of the branch with zeros on the further qubits. -/
lemma wholePortion_map (hkn : k ≤ n)
    (hM : after (Finset.range k) ((extraQubits k n).map .prep) = M) (hv : ValidOps M ops)
    (hinj : Function.Injective out) (hout : ∀ i, out i ∈ after M ops)
    (u : Bits (Wr (restG (after M ops) out))) (x y : Bits (Fin k)) :
    (wholePortion hkn hM hv hinj hout u).map x y =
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

lemma mul_bemb_apply {α β γ : Type*} [Fintype α] [DecidableEq α] (A : Matrix γ (Bits α) ℂ)
    [Fintype (Bits α)] (f : β → Bits α) (x : γ) (j : β) : (A * bemb f) x j = A x (f j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f j)]
  · rw [bemb_apply, if_pos rfl, mul_one]
  · intro m _ hm
    rw [bemb_apply, if_neg hm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The map of an entire branch** (Section 10.3). For every Kraus operator `K` of a circuit of
Clifford and Toffoli gates there is a portion of a branch with `k = ⌈log₂ N⌉` input and `k` output
qubits, with at most as many Toffoli gates as the circuit, whose map has the matrix
elements `K (bin i) j`. -/
theorem exists_portion_of_kraus {N : ℕ} (p : PaperCircuitGen24 N) (hw : p.WF)
    (hc : CliffordToffoli p.prog) {K : Matrix (Bits (Fin p.n)) (Fin N) ℂ} (hK : K ∈ p.kraus) :
    ∃ P : Portion (Nat.clog 2 N) (Nat.clog 2 N), P.tofCount ≤ p.tofCount ∧
      (∃ (ops : List BranchOp) (out : Fin p.n → ℕ) (hv : ValidOps (Finset.range p.n) ops)
          (hinj : Function.Injective out) (hout : ∀ i, out i ∈ after (Finset.range p.n) ops)
          (u : Bits (Wr (restG (after (Finset.range p.n) ops) out))),
        IsBranch (Finset.range p.n) p.prog ops out ∧
        P = wholePortion (Nat.clog_le_of_le_pow p.dim_le)
          (after_extra (Nat.clog_le_of_le_pow p.dim_le)) hv hinj hout u) ∧
      ∀ (x : Bits (Fin (Nat.clog 2 N))) (j : Fin N),
        P.map x (binEnc (Nat.clog 2 N) j) = K (extB x) j := by
  have hkn : Nat.clog 2 N ≤ p.n := Nat.clog_le_of_le_pow p.dim_le
  obtain ⟨K₀, hK₀, rfl⟩ := List.mem_map.1 hK
  obtain ⟨ops, out, u, hb, rfl⟩ := exists_branch_of_mem_kraus hw K₀ hK₀
  obtain ⟨hv, hinj, hout⟩ := hb.valid hw hc
  refine ⟨wholePortion hkn (after_extra hkn) hv hinj hout u, ?_, ⟨ops, out, hv, hinj, hout, u, hb, rfl⟩,
    fun x j => ?_⟩
  · change tofs _ ≤ _
    rw [show (wholePortion hkn (after_extra hkn) hv hinj hout u).ops =
      (extraQubits (Nat.clog 2 N) p.n).map .prep ++ ops from rfl, tofs_append, tofs_prep, zero_add]
    exact hb.tof_le
  · rw [wholePortion_map]
    refine Eq.trans (congrArg _ ?_) (mul_bemb_apply _ _ (extB x) j).symm
    funext v
    have hj : (j : ℕ) < 2 ^ Nat.clog 2 N := j.2.trans_le (Nat.le_pow_clog (by norm_num) N)
    by_cases h : v.1 < Nat.clog 2 N
    · rw [dif_pos h]; rfl
    · rw [dif_neg h]
      exact (Nat.testBit_lt_two_pow (hj.trans_le (Nat.pow_le_pow_right (by norm_num)
        (not_lt.1 h)))).symm

end Graded.Paper.Branch
