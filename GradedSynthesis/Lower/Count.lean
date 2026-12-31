import GradedSynthesis.Lower.Columns

/-!
# Counting serving matrices against a family of unitaries

A nonzero matrix `K` of order `N` *serves* the unitary `U` at level `ε` if
`|⟨U, K⟩_F|² ≥ (1 − ε/2) N ‖K‖_F²`; the condition is invariant under nonzero scalings of `K`.
`ServesAll N ε S`: the finite set `S` contains a serving matrix for every unitary. The compressed
branch `K(bin i, j)` of a good branch serves its target (`servesAll_of_rays`), so the rays of
approximating circuits give such a set with at most as many elements.

* `one_le_card_mul_of_code`: for the sequential family of a code whose tubes at threshold
  `τ ≤ 1 − ε` contain at most the fraction `p_a ≤ K₀ r^{a+1}` (`0 ≤ r ≤ 1`), a matrix serves a
  member only if at least `k = ⌈N/2⌉` columns lie in the tubes around targets fixed by the matrix
  (the column condition), so `1 ≤ |S| · 2^N K₀^k r^{k(k+1)/2}` (`SeqCode.card_many_good`).
* `card_le_card_of_separated`: if the members are pairwise separated, `|tr (Uᴴ U')| < N (1 − ε)`,
  no matrix serves two of them (`trace_ge_of_common`), so the family has at most `|S|` members.
-/

open Matrix

namespace Graded

namespace Lower

/-- `S` contains, for every unitary of dimension `N`, a nonzero matrix serving it at level `ε`. -/
def ServesAll (N : ℕ) (ε : ℝ) (S : Finset (Matrix (Fin N) (Fin N) ℂ)) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ∃ K ∈ S, K ≠ 0 ∧
    (1 - ε / 2) * N * fnsq K ≤ ‖frobIP U K‖ ^ 2

/-! ### Embedding square matrices into qubit rows -/

lemma frobIP_Jn_Jn {n N : ℕ} (hN : N ≤ 2 ^ n) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobIP (Jn n N * A) (Jn n N * B) = frobIP A B := by
  rw [frobIP_eq_trace, frobIP_eq_trace, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Jn n N)ᴴ, Jn_isometry hN, Matrix.one_mul]

lemma fnsq_Jn {n N : ℕ} (hN : N ≤ 2 ^ n) (K : Matrix (Fin N) (Fin N) ℂ) :
    fnsq (Jn n N * K) = fnsq K := by
  have h1 := fnsq_eq_trace (Jn n N * K)
  have h2 := fnsq_eq_trace K
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Jn n N)ᴴ, Jn_isometry hN,
    Matrix.one_mul, ← h2] at h1
  exact_mod_cast h1

lemma Jn_mul_ne_zero {n N : ℕ} (hN : N ≤ 2 ^ n) {K : Matrix (Fin N) (Fin N) ℂ} (hK : K ≠ 0) :
    Jn n N * K ≠ 0 := by
  intro h
  have := fnsq_Jn hN K
  rw [h] at this
  have h0 : fnsq (0 : Matrix (Bits (Fin n)) (Fin N) ℂ) = 0 := by simp [fnsq]
  rw [h0] at this
  exact (fnsq_pos hK).ne' this.symm

lemma le_two_pow_self (N : ℕ) : N ≤ 2 ^ N := (Nat.lt_two_pow_self).le

/-- The column condition for a serving matrix. -/
lemma col_sum_ge_sq {N : ℕ} {K : Matrix (Fin N) (Fin N) ℂ} (hK : K ≠ 0)
    {U : Matrix (Fin N) (Fin N) ℂ} {c : ℝ} (h : c * fnsq K ≤ ‖frobIP U K‖ ^ 2) :
    c ≤ ∑ j, ‖colIP U j (colTarget (Jn N N * K) j)‖ ^ 2 := by
  refine col_sum_ge (Jn_mul_ne_zero (le_two_pow_self N) hK) ?_
  rw [fnsq_Jn (le_two_pow_self N), frobIP_Jn_Jn (le_two_pow_self N)]
  exact h

/-! ### Counting against the sequential family -/

/-- Nonempty codes have leaves. -/
lemma SeqCode.leaf_nonempty (C : SeqCode) (hne : ∀ a, Nonempty (C.idx a)) :
    ∀ d, Nonempty (C.Leaf d)
  | 0 => ⟨()⟩
  | d + 1 => by
    obtain ⟨c⟩ := hne d
    obtain ⟨l⟩ := SeqCode.leaf_nonempty C hne d
    exact ⟨((c, l) : C.idx d × C.Leaf d)⟩

/-- **Counting serving matrices against a sequential family.** -/
theorem one_le_card_mul_of_code (C : SeqCode) (hne : ∀ a, Nonempty (C.idx a)) {N : ℕ}
    {ε τ : ℝ} (hε : 0 < ε) (hτ : τ ≤ 1 - ε) {p : ℕ → ℝ} {K₀ r : ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hK0 : 0 ≤ K₀) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hpK : ∀ a, p a ≤ K₀ * r ^ (a + 1))
    (hp : ∀ a (w : Fin (a + 1) → ℂ), nsq w ≤ 1 →
      ((Finset.univ.filter fun c : C.idx a => τ ≤ ‖ip (C.vec a c) w‖ ^ 2).card : ℝ) ≤
        p a * Fintype.card (C.idx a))
    (S : Finset (Matrix (Fin N) (Fin N) ℂ)) (hS : ServesAll N ε S) :
    1 ≤ (S.card : ℝ) * (2 ^ N * (K₀ ^ ((N + 1) / 2) *
      r ^ ((N + 1) / 2 * ((N + 1) / 2 + 1) / 2))) := by
  classical
  set k := (N + 1) / 2 with hk
  have hg : ∀ l : C.Leaf N, ∃ K ∈ S, K ≠ 0 ∧
      (1 - ε / 2) * N * fnsq K ≤ ‖frobIP (C.U N l) K‖ ^ 2 :=
    fun l => hS _ (C.U_mem N l)
  choose g hgS hg0 hgs using hg
  set B : ℝ := 2 ^ N * (K₀ ^ k * r ^ (k * (k + 1) / 2)) * Fintype.card (C.Leaf N) with hB
  have hB0 : 0 ≤ B := by positivity
  have hfib : ∀ l₀, ((Finset.univ.filter fun l => g l = g l₀).card : ℝ) ≤ B := by
    intro l₀
    set w : Fin N → Fin N → ℂ := fun j => colTarget (Jn N N * g l₀) j
    have hw : ∀ j, nsq (w j) ≤ 1 := fun j => nsq_colTarget_le (le_two_pow_self N) _ j
    have hsub : (Finset.univ.filter fun l => g l = g l₀) ⊆
        Finset.univ.filter fun l : C.Leaf N =>
          k ≤ (Finset.univ.filter fun j => τ ≤ ‖colIP (C.U N l) j (w j)‖ ^ 2).card := by
      intro l hl
      have hl' := (Finset.mem_filter.1 hl).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hsc := hgs l
      rw [hl'] at hsc
      have hcols := col_sum_ge_sq (hg0 l₀) hsc
      have hle1 : ∀ j, ‖colIP (C.U N l) j (w j)‖ ^ 2 ≤ 1 := fun j =>
        norm_ip_sq_le_one (le_of_eq (nsq_col_unitary (C.U_mem N l) j)) (hw j)
      have hhalf := card_good_cols (fun j => ‖colIP (C.U N l) j (w j)‖ ^ 2) hle1 hε hcols
      have hmono : (Finset.univ.filter fun j => 1 - ε ≤ ‖colIP (C.U N l) j (w j)‖ ^ 2) ⊆
          Finset.univ.filter fun j => τ ≤ ‖colIP (C.U N l) j (w j)‖ ^ 2 := by
        intro j hj
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ.trans (Finset.mem_filter.1 hj).2⟩
      have := Finset.card_le_card hmono
      omega
    refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ?_
    exact C.card_many_good hp0 hK0 hr0 hr1 hpK hp N k w hw
  have hcount := card_le_of_fibers S g hgS hB0 hfib
  have hL : (0 : ℝ) < Fintype.card (C.Leaf N) := by
    have := C.leaf_nonempty hne N
    exact_mod_cast Fintype.card_pos
  rw [hB, ← mul_assoc, mul_comm _ (Fintype.card (C.Leaf N) : ℝ), ← mul_assoc] at hcount
  have := hcount
  rw [show (Fintype.card (C.Leaf N) : ℝ) = Fintype.card (C.Leaf N) * 1 by ring] at this
  nlinarith [mul_comm ((S.card : ℝ)) (Fintype.card (C.Leaf N) : ℝ)]

/-- **Counting serving matrices against a separated family.** If the members of a finite family
of unitaries are pairwise separated, `|tr (Uᴴ U')| < N (1 − ε)`, then `S` has at least as many
elements as the family. -/
theorem card_le_card_of_separated {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) {ι : Type*}
    [Fintype ι] (V : ι → Matrix (Fin N) (Fin N) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hsep : ∀ i j, i ≠ j → ‖((V i)ᴴ * V j).trace‖ < N * (1 - ε))
    (S : Finset (Matrix (Fin N) (Fin N) ℂ)) (hS : ServesAll N ε S) :
    Fintype.card ι ≤ S.card := by
  classical
  have hg : ∀ i, ∃ K ∈ S, K ≠ 0 ∧ (1 - ε / 2) * N * fnsq K ≤ ‖frobIP (V i) K‖ ^ 2 :=
    fun i => hS _ (hV i)
  choose g hgS hg0 hgs using hg
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hN2 := le_two_pow_self N
    have hK' := Jn_mul_ne_zero hN2 (hg0 i)
    have conv : ∀ l, (1 - ε / 2) * N * fnsq (g i) ≤ ‖frobIP (V l) (g i)‖ ^ 2 →
        (1 - ε / 2) * N * fnsq (Jn N N * g i) ≤
          ‖frobIP (Jn N N * V l) (Jn N N * g i)‖ ^ 2 := by
      intro l h
      rw [fnsq_Jn hN2, frobIP_Jn_Jn hN2]
      exact h
    have h1 := conv i (hgs i)
    have h2 := conv j (by rw [hij]; exact hgs j)
    have := trace_ge_of_common hN2 hN hK' (hV i) (hV j) hε h1 h2
    exact absurd (hsep i j hne) (not_lt.2 this)
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset ι)) (t := S) g
    (fun i _ => hgS i) (fun i _ j _ h => hinj h)
  simpa using this

/-! ### From rays to serving matrices -/

/-- A serving matrix read off a ray: a nonzero column of the ray, restricted to the binary images
of `Fin N` (zero if the ray vanishes). -/
noncomputable def compress {N : ℕ}
    (s : Σ n : ℕ, Matrix (Bits (Fin n) × Fin N) (Bits (Fin n) × Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ := by
  classical
  exact if h : ∃ q, s.2 q q ≠ 0 then
    Matrix.of fun i j => s.2 (binEnc s.1 i, j) (Classical.choose h) else 0

/-- The compressed branch `K (bin i, j)`. -/
def compressK {n N : ℕ} (K : Matrix (Bits (Fin n)) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => K (binEnc n i) j

lemma frobIP_Jn_eq_compress {n N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (K : Matrix (Bits (Fin n)) (Fin N) ℂ) : frobIP (Jn n N * U) K = frobIP U (compressK K) := by
  rw [frobIP_Jn_eq, frobIP, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [colIP, ip, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [compressK, Matrix.of_apply, entry_eq_colNorm_mul K j i]
  ring

lemma fnsq_compressK_le {n N : ℕ} (hN : N ≤ 2 ^ n) (K : Matrix (Bits (Fin n)) (Fin N) ℂ) :
    fnsq (compressK K) ≤ fnsq K := by
  unfold fnsq compressK
  simp only [Matrix.of_apply]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x j => ‖K x j‖ ^ 2)]
  exact Finset.sum_le_sum fun j _ =>
    sum_binEnc_le hN (fun x => ‖K x j‖ ^ 2) fun x => by positivity

/-- The compression of the ray of a nonzero `K` is a multiple of the compressed branch. -/
lemma compress_rayOf {n N : ℕ} {K : Matrix (Bits (Fin n)) (Fin N) ℂ} (hK : K ≠ 0) :
    ∃ c : ℂ, compress ⟨n, AdaptiveCircuit.rayOf K⟩ = c • compressK K ∧ c ≠ 0 := by
  classical
  have hf := fnsq_pos hK
  have hf' : ((∑ x, ∑ j, ‖K x j‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (∑ x, ∑ j, ‖K x j‖ ^ 2 : ℝ) = fnsq K := rfl
    rw [this]; exact_mod_cast hf.ne'
  have hex : ∃ q, AdaptiveCircuit.rayOf K q q ≠ 0 := by
    by_contra h
    push Not at h
    apply hK
    ext x j
    have := h (x, j)
    simp only [AdaptiveCircuit.rayOf, Matrix.of_apply] at this
    rw [div_eq_zero_iff, or_iff_left hf', Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow] at this
    have := Complex.ofReal_eq_zero.1 this
    simpa using this
  refine ⟨star (K (Classical.choose hex).1 (Classical.choose hex).2) /
    ((∑ x, ∑ j, ‖K x j‖ ^ 2 : ℝ) : ℂ), ?_, ?_⟩
  · unfold compress
    simp only [dif_pos hex]
    ext i j
    simp only [AdaptiveCircuit.rayOf, Matrix.of_apply, Matrix.smul_apply, compressK, smul_eq_mul]
    ring
  · have h := Classical.choose_spec hex
    simp only [AdaptiveCircuit.rayOf, Matrix.of_apply] at h
    intro h0
    apply h
    rw [mul_div_assoc]
    exact mul_eq_zero_of_right _ h0

/-- The serving condition is invariant under scaling. -/
lemma serves_smul {N : ℕ} {U K : Matrix (Fin N) (Fin N) ℂ} {c : ℝ}
    (h : c * fnsq K ≤ ‖frobIP U K‖ ^ 2) (a : ℂ) : c * fnsq (a • K) ≤ ‖frobIP U (a • K)‖ ^ 2 := by
  have h1 : fnsq (a • K) = ‖a‖ ^ 2 * fnsq K := by
    simp only [fnsq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  have h2 : frobIP U (a • K) = a * frobIP U K := by
    simp only [frobIP, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, norm_mul, mul_pow]
  nlinarith [sq_nonneg ‖a‖]

/-- **Rays give serving matrices.** If adaptive circuits approximate every unitary and `S`
contains all their rays, the compressions of the elements of `S` serve every unitary. -/
theorem servesAll_of_rays {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε2 : ε < 2)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).Approximates U ε)
    (S : Finset (Σ n : ℕ, Matrix (Bits (Fin n) × Fin N) (Bits (Fin n) × Fin N) ℂ))
    (hS : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).rays ⊆ ↑S) :
    ServesAll N ε (S.image compress) := by
  classical
  intro U hU
  obtain ⟨i, v, hK, hgood⟩ := exists_good_branch hN (F U) hU (hF U hU)
  have hdim : N ≤ 2 ^ (F U).n := (F U).dim_le
  rw [ideal_eq, frobIP_Jn_eq_compress] at hgood
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hc0 : 0 < (1 - ε / 2) * N := mul_pos (by linarith) hN'
  have hgood' : (1 - ε / 2) * N * fnsq (compressK ((F U).branch i v)) ≤
      ‖frobIP U (compressK ((F U).branch i v))‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (fnsq_compressK_le hdim _) hc0.le).trans hgood
  have hcK : compressK ((F U).branch i v) ≠ 0 := by
    intro h0
    rw [h0] at hgood
    have hfr : frobIP U (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [frobIP]
    rw [hfr, norm_zero] at hgood
    have := mul_pos hc0 (fnsq_pos hK)
    nlinarith
  obtain ⟨c, hc, hc0'⟩ := compress_rayOf hK
  refine ⟨c • compressK ((F U).branch i v), ?_, smul_ne_zero hc0' hcK, serves_smul hgood' c⟩
  rw [← hc]
  exact Finset.mem_image.2 ⟨_, hS U hU ⟨i, v, hK, rfl⟩, rfl⟩

lemma card_image_compress_le {N : ℕ}
    (S : Finset (Σ n : ℕ, Matrix (Bits (Fin n) × Fin N) (Bits (Fin n) × Fin N) ℂ)) :
    (S.image compress).card ≤ S.card := Finset.card_image_le

end Lower

end Graded
