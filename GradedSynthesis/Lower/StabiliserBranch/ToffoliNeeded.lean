import GradedSynthesis.Lower.StabiliserBranch.BranchStabiliser
import GradedSynthesis.Lower.StabiliserBranch.WholeBranch

/-!
# A unitary that needs a non-Clifford gate

For every `N ≥ 2` there is a unitary of dimension `N` that no Clifford circuit approximates to
diamond error `ε ≤ 1/2`. The circuit may use Clifford gates, preparations, measurements, resets,
discards and classical control, but no Toffoli, `T` or `T†` gates. This gives the lower bounds of
Theorem 2.1 for the values of `N` and `ε` for which `N² log (1/ε)` is bounded.

The unitary acts as `(1/9) [[7 - 4i, -4], [4, 7 + 4i]]` on the first two basis states and as the
identity on the others. For an input maximally entangled between these two states and a reference
qubit, the output of a branch without Toffoli gates has amplitudes that are a common factor times
elements of `{0, 1, i, -1, -i}`, since it comes from a stabiliser state (Lemma 10.2). The squared
overlap of such a vector with the ideal output is at most `121/162 < 3/4 ≤ 1 - ε/2`
(`table_bound`, a check of `5⁴` cases over the integers).
-/

open Matrix
open scoped Kronecker

namespace Graded.Paper.Stabiliser

open Lower hiding Gate24
open GenModel DynCircGen Branch

/-! ### The amplitudes of a branch without Toffoli gates -/

/-- The real parts of `0, 1, i, -1, -i`. -/
def reT : Fin 5 → ℤ := ![0, 1, 0, -1, 0]

/-- The imaginary parts of `0, 1, i, -1, -i`. -/
def imT : Fin 5 → ℤ := ![0, 0, 1, 0, -1]

/-- The numbers `0, 1, i, -1, -i`. -/
noncomputable def valT (g : Fin 5) : ℂ := (reT g : ℂ) + (imT g : ℂ) * Complex.I

lemma exists_valT (s : ZMod 4) : ∃ g, ipow s = valT g := by
  fin_cases s
  · exact ⟨1, (show ipow _ = ipow 0 from rfl).trans (ipow_zero.trans (by simp [valT, reT, imT]))⟩
  · exact ⟨2, by simp [ipow, valT, reT, imT, ZMod.val]⟩
  · exact ⟨3, by simp [ipow, valT, reT, imT, ZMod.val]⟩
  · refine ⟨4, ?_⟩
    have h : ipow 3 = -Complex.I := by
      rw [ipow, show (3 : ZMod 4).val = 3 from rfl]
      rw [pow_succ, Complex.I_sq]; ring
    refine (show ipow _ = ipow 3 from rfl).trans (h.trans ?_)
    simp [valT, reT, imT]

/-- **The map of a portion of a branch without Toffoli gates** has matrix elements that are a
common factor times elements of `{0, 1, i, -1, -i}`. -/
theorem exists_table {a b : ℕ} (P : Portion a b) (ht : P.tofCount = 0) :
    ∃ (c : ℂ) (g : Bits (Fin b) → Bits (Fin a) → Fin 5), ∀ x y, P.map x y = c * valT (g x y) := by
  classical
  obtain ⟨Ψ, hΨ, hrel⟩ := exists_pathSum P ht
  have hrel' : ∀ x y, P.map x y = Ψ (Sum.elim x (Sum.elim y fun _ => false)) := by
    intro x y
    have h := hrel x y
    rw [pow_zero, Complex.ofReal_one, one_mul, Fintype.sum_eq_single (fun _ => false)
      (fun m hm => absurd (Subsingleton.elim _ _) hm)] at h
    rw [← h, show taus (Fin 0) (fun _ => false) = 1 by simp [taus], mul_one]
  have h0 : valT 0 = 0 := by simp [valT, reT, imT]
  by_cases hΨ0 : Ψ = 0
  · exact ⟨0, fun _ _ => 0, fun x y => by rw [hrel', hΨ0, zero_mul]; rfl⟩
  obtain ⟨s, hs, c, hc, hΨs⟩ := exists_stabiliser_of_isPS hΨ hΨ0
  obtain ⟨u₀, hu₀⟩ : ∃ u, s u ≠ 0 := by
    by_contra h
    push Not at h
    exact hΨ0 (by rw [hΨs, show s = 0 from funext h, smul_zero])
  have hs1 : ∀ u, ∃ g : Fin 5, s u = s u₀ * valT g := by
    intro u
    by_cases hu : s u = 0
    · exact ⟨0, by rw [hu, h0, mul_zero]⟩
    · obtain ⟨k, hk⟩ := hs.amplitude hu hu₀
      obtain ⟨g, hg⟩ := exists_valT k
      exact ⟨g, by rw [hk, hg, mul_comm]⟩
  choose g hg using hs1
  refine ⟨c * s u₀, fun x y => g (Sum.elim x (Sum.elim y fun _ => false)), fun x y => ?_⟩
  rw [hrel', hΨs, Pi.smul_apply, smul_eq_mul, hg, mul_assoc]

/-! ### The unitary -/

/-- The unitary `(1/9) [[7 - 4i, -4], [4, 7 + 4i]]`. -/
noncomputable def tilt : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(7 - 4 * Complex.I) / 9, -4 / 9; 4 / 9, (7 + 4 * Complex.I) / 9]

lemma tilt_mem : tilt ∈ unitaryGroup (Fin 2) ℂ := by
  have h4 : (starRingEnd ℂ) 4 = 4 := map_ofNat _ 4
  have h7 : (starRingEnd ℂ) 7 = 7 := map_ofNat _ 7
  have h9 : (starRingEnd ℂ) 9 = 9 := map_ofNat _ 9
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [tilt, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply, of_apply, cons_val', cons_val_zero, cons_val_one, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, Complex.star_def, map_div₀, map_add, map_sub, map_mul, map_neg,
      Complex.conj_I, h4, h7, h9, one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, one_apply_ne, cons_val_fin_one] <;>
    first
      | linear_combination (-16 / 81 : ℂ) * Complex.I_sq
      | ring

/-- The unitary of dimension `2 + m` acting as `tilt` on the first two basis states. -/
noncomputable def tiltN (m : ℕ) : Matrix (Fin (2 + m)) (Fin (2 + m)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks tilt 0 0 1)

lemma tiltN_mem (m : ℕ) : tiltN m ∈ unitaryGroup (Fin (2 + m)) ℂ := by
  have h1 := (mem_unitaryGroup_iff).1 tilt_mem
  rw [star_eq_conjTranspose] at h1
  rw [mem_unitaryGroup_iff, tiltN, star_eq_conjTranspose, conjTranspose_reindex, reindex_apply,
    reindex_apply]
  refine (submatrix_mul_equiv _ _ _ _ _).trans ?_
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, h1]
  simp

lemma tiltN_castAdd (m : ℕ) (i j : Fin 2) :
    tiltN m (Fin.castAdd m i) (Fin.castAdd m j) = tilt i j := by
  simp [tiltN]

lemma tiltN_natAdd (m : ℕ) (i : Fin m) (j : Fin 2) :
    tiltN m (Fin.natAdd 2 i) (Fin.castAdd m j) = 0 := by
  simp [tiltN]

/-! ### The finite check -/

/-- The squared overlap of a table of four elements of `{0, 1, i, -1, -i}` with `9 · tilt` is at
most `121` times the number of nonzero elements. -/
lemma table_bound : ∀ a b c d : Fin 5,
    (7 * reT a - 4 * imT a - 4 * reT b + 4 * reT c + 7 * reT d + 4 * imT d) ^ 2 +
      (4 * reT a + 7 * imT a - 4 * imT b + 4 * imT c - 4 * reT d + 7 * imT d) ^ 2 ≤
    121 * (reT a ^ 2 + imT a ^ 2 + (reT b ^ 2 + imT b ^ 2) + (reT c ^ 2 + imT c ^ 2) +
      (reT d ^ 2 + imT d ^ 2)) := by
  decide +kernel

lemma norm_sq_valT (g : Fin 5) : ‖valT g‖ ^ 2 = ((reT g ^ 2 + imT g ^ 2 : ℤ) : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, valT, Complex.normSq_apply]
  simp
  ring

/-- The finite check for complex numbers. -/
lemma overlap_table (g : Fin 2 → Fin 2 → Fin 5) :
    ‖∑ i, ∑ j, star (tilt i j) * valT (g i j)‖ ^ 2 ≤
      121 / 81 * ∑ i, ∑ j, ‖valT (g i j)‖ ^ 2 := by
  have h4 : (starRingEnd ℂ) 4 = 4 := map_ofNat _ 4
  have h7 : (starRingEnd ℂ) 7 = 7 := map_ofNat _ 7
  have h9 : (starRingEnd ℂ) 9 = 9 := map_ofNat _ 9
  set a := g 0 0
  set b := g 0 1
  set c := g 1 0
  set d := g 1 1
  have h1 : ∑ i, ∑ j, star (tilt i j) * valT (g i j) =
      (((7 * reT a - 4 * imT a - 4 * reT b + 4 * reT c + 7 * reT d + 4 * imT d : ℤ) : ℝ) / 9 : ℝ) +
      (((4 * reT a + 7 * imT a - 4 * imT b + 4 * imT c - 4 * reT d + 7 * imT d : ℤ) : ℝ) / 9 : ℝ) *
        Complex.I := by
    simp only [Fin.sum_univ_two, tilt, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, Complex.star_def, map_div₀, map_add, map_sub, map_mul, map_neg,
      Complex.conj_I, h4, h7, h9, valT]
    push_cast
    linear_combination (4 / 9 * (imT a : ℂ) - 4 / 9 * (imT d : ℂ)) * Complex.I_sq
  rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  simp only [Fin.sum_univ_two, norm_sq_valT]
  have h2 := table_bound a b c d
  have h3 : ((((7 * reT a - 4 * imT a - 4 * reT b + 4 * reT c + 7 * reT d + 4 * imT d) ^ 2 +
      (4 * reT a + 7 * imT a - 4 * imT b + 4 * imT c - 4 * reT d + 7 * imT d) ^ 2 : ℤ)) : ℝ) ≤
      ((121 * (reT a ^ 2 + imT a ^ 2 + (reT b ^ 2 + imT b ^ 2) + (reT c ^ 2 + imT c ^ 2) +
      (reT d ^ 2 + imT d ^ 2)) : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at h3 ⊢
  linarith

/-! ### No Clifford circuit -/

/-- The unit input `(|0⟩|0⟩ + |1⟩|1⟩)/√2` on the first two basis states and a reference qubit. -/
noncomputable def pairIn (m : ℕ) : Fin (2 + m) × Fin 2 → ℂ :=
  fun q => if q.1 = Fin.castAdd m q.2 then ((Real.sqrt 2)⁻¹ : ℝ) else 0

lemma norm_sq_inv_sqrt_two : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num), one_div]

lemma nsq_pairIn (m : ℕ) : nsq (pairIn m) = 1 := by
  rw [nsq, Fintype.sum_prod_type_right]
  have h : ∀ l : Fin 2, ∑ j : Fin (2 + m), ‖pairIn m (j, l)‖ ^ 2 = 1 / 2 := by
    intro l
    rw [Finset.sum_eq_single (Fin.castAdd m l)]
    · rw [pairIn, if_pos rfl, norm_sq_inv_sqrt_two]
    · intro j _ hj
      rw [pairIn, if_neg hj, norm_zero]; norm_num
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [h, Fin.sum_univ_two]
  norm_num

lemma mulVec_pairIn {α : Type*} {m : ℕ} (A : Matrix α (Fin (2 + m)) ℂ) :
    (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ pairIn m =
      fun q => ((Real.sqrt 2)⁻¹ : ℝ) * A q.1 (Fin.castAdd m q.2) := by
  funext ⟨x, l⟩
  rw [mulVec, dotProduct, Fintype.sum_prod_type_right, Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single (Fin.castAdd m l)]
    · rw [kroneckerMap_apply, one_apply_eq, mul_one, pairIn, if_pos rfl, mul_comm]
    · intro j _ hj
      rw [pairIn, if_neg hj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l' _ hl
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [kroneckerMap_apply, one_apply_ne hl.symm, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **A Clifford circuit does not approximate `tiltN`** to diamond error at most `1/2`: a circuit of
Clifford and Toffoli gates that does so has at least one Toffoli gate. -/
theorem tilt_needs_toffoli {m : ℕ} {ε : ℝ} (hε1 : ε ≤ 1 / 2)
    (p : PaperCircuitGen24 (2 + m)) (hw : p.WF) (hc : CliffordToffoli p.prog)
    (ha : p.Approximates (tiltN m) ε) : 1 ≤ p.tofCount := by
  by_contra hcon
  have h0 : p.tofCount = 0 := by omega
  obtain ⟨K, hK, hK0, hgood⟩ := exists_good_branch_live p hw (tiltN_mem m) ha (pairIn m)
    (nsq_pairIn m)
  obtain ⟨P, hP, -, hPK⟩ := exists_portion_of_kraus p hw hc hK
  obtain ⟨c, g, hg⟩ := exists_table P (by omega)
  -- the four relevant matrix elements
  let g' : Fin 2 → Fin 2 → Fin 5 := fun i j => g (binEnc _ i) (binEnc _ j)
  have hNk : 2 + m ≤ 2 ^ Nat.clog 2 (2 + m) := Nat.le_pow_clog (by norm_num) _
  have hent : ∀ i j : Fin 2, K (binEnc p.n i) (Fin.castAdd m j) = c * valT (g' i j) := by
    intro i j
    have h1 := hPK (binEnc _ i) (Fin.castAdd m j)
    rw [extB_binEnc (by have := i.2; omega)] at h1
    rw [← h1, hg]
    rfl
  have hs2 : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := norm_sq_inv_sqrt_two
  have hs2' : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  -- the overlap
  have hover : ip (((Jn p.n (2 + m) * tiltN m) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ pairIn m)
      ((K ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ pairIn m) =
      1 / 2 * (c * ∑ i, ∑ j, star (tilt i j) * valT (g' i j)) := by
    rw [mulVec_pairIn, mulVec_pairIn, ip, Fintype.sum_prod_type_right]
    have h1 : ∀ l : Fin 2, ∑ x, star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (Jn p.n (2 + m) * tiltN m) x (Fin.castAdd m l)) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * K x (Fin.castAdd m l)) =
        1 / 2 * ∑ i, star (tilt i l) * (c * valT (g' i l)) := by
      intro l
      have h2 : ∀ x, (Jn p.n (2 + m) * tiltN m) x (Fin.castAdd m l) =
          ∑ i : Fin 2, if x = binEnc p.n i then tilt i l else 0 := by
        intro x
        rw [Matrix.mul_apply, Fin.sum_univ_add]
        have h3 : ∑ i : Fin m, Jn p.n (2 + m) x (Fin.natAdd 2 i) *
            tiltN m (Fin.natAdd 2 i) (Fin.castAdd m l) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [tiltN_natAdd, mul_zero]
        rw [h3, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tiltN_castAdd, Jn, bemb_apply, ite_mul, one_mul, zero_mul]
        rfl
      simp_rw [h2, star_mul', Complex.star_def, Complex.conj_ofReal, map_sum, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (binEnc p.n i)]
      · rw [if_pos rfl, hent]
        linear_combination ((starRingEnd ℂ) (tilt i l) * (c * valT (g' i l))) * hs2'
      · intro x _ hx
        rw [if_neg hx, map_zero, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- the norm of the output
  have hnorm : 1 / 2 * (‖c‖ ^ 2 * ∑ i, ∑ j, ‖valT (g' i j)‖ ^ 2) ≤
      nsq ((K ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ pairIn m) := by
    rw [mulVec_pairIn, nsq, Fintype.sum_prod_type_right]
    have h1 : ∀ l : Fin 2, 1 / 2 * ∑ i : Fin 2, ‖c * valT (g' i l)‖ ^ 2 ≤
        ∑ x, ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * K x (Fin.castAdd m l)‖ ^ 2 := by
      intro l
      have hinj : Function.Injective fun i : Fin 2 => binEnc p.n i := by
        intro i i' h
        have h2 := binEnc_injective' p.dim_le (a₁ := Fin.castAdd m i) (a₂ := Fin.castAdd m i') h
        exact Fin.castAdd_injective 2 m h2
      calc 1 / 2 * ∑ i : Fin 2, ‖c * valT (g' i l)‖ ^ 2
          = ∑ x ∈ Finset.univ.image fun i : Fin 2 => binEnc p.n i,
              ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * K x (Fin.castAdd m l)‖ ^ 2 := by
            rw [Finset.sum_image fun x _ x' _ h => hinj h, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by
              rw [hent, norm_mul (((Real.sqrt 2)⁻¹ : ℝ) : ℂ), mul_pow, hs2]
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun x => by positivity
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun l _ => h1 l)
    rw [← Finset.mul_sum, Finset.sum_comm (γ := Fin 2)]
    simp only [norm_mul, mul_pow, Finset.mul_sum]
  have hpos : 0 < nsq ((K ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ pairIn m) :=
    lt_of_le_of_ne (nsq_nonneg _) fun h => hK0 (nsq_eq_zero h.symm)
  have htab := overlap_table g'
  rw [hover, norm_mul, norm_mul, mul_pow, mul_pow,
    show ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 by norm_num] at hgood
  set S := ∑ i, ∑ j, ‖valT (g' i j)‖ ^ 2 with hS
  set Q := nsq ((K ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ pairIn m)
  set R := ‖∑ i, ∑ j, star (tilt i j) * valT (g' i j)‖ ^ 2
  have hc2 : 0 ≤ ‖c‖ ^ 2 := by positivity
  have h1 : ‖c‖ ^ 2 * R ≤ ‖c‖ ^ 2 * (121 / 81 * S) := mul_le_mul_of_nonneg_left htab hc2
  have h2 : 3 / 4 * Q ≤ (1 - ε / 2) * Q := mul_le_mul_of_nonneg_right (by linarith) hpos.le
  linarith

/-- **Some unitary needs a Toffoli gate.** For every `N ≥ 2` there is a unitary of dimension `N`
such that every circuit of Clifford and Toffoli gates approximating it to diamond error `ε ≤ 1/2`
has at least one Toffoli gate. -/
theorem toffoli_needed {N : ℕ} (hN : 2 ≤ N) :
    ∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ ε : ℝ, ε ≤ 1 / 2 → ∀ p : PaperCircuitGen24 N, p.WF →
      CliffordToffoli p.prog → p.Approximates U ε → 1 ≤ p.tofCount := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  exact ⟨tiltN m, tiltN_mem m, fun ε hε p hw hc ha => tilt_needs_toffoli hε p hw hc ha⟩

end Graded.Paper.Stabiliser
