import GradedSynthesis.Sec4.Discharge
import GradedSynthesis.Sec5.Cost
import GradedSynthesis.Sec11.Interface

/-!
# The accuracy of the compiled block

This module combines the graded map, the balancing lemma, the schedule and the fixed-error
proposition of the construction with a cubic amplification step (docs/CUBIC_CONSTRUCTION.md).
Its explicit schedule (`Sec4/Concrete.lean`) starts the prefix at a fixed lattice point
`e₀ ≥ 179` (`u₀ = e₀ ln 2`; the concrete programs use a sufficiently large `e₀`,
`Count/Start.lean`). Fix `k ≥ 12` with `600 (e₀ + 41) c ≤ 1` for the root amplitude
`c = cAmp k = 2 sin(π/(2·3^k))`. For all large `n` (`d = 2^{n−1}`), every hypothesis of the
fixed-error proposition then holds for the schedule (`hyp_eventually`). The constants are chosen
in the order of the description: `K₁, β, K_a`, then `σ_base = 2^{40}`, then `u₀`, then `c` (that
is, `k`), then `d₀`. The fixed-error proposition then gives the accuracy clause of the
fixed-accuracy proposition of that construction (as in Proposition 3.1(i)) for the actual block
(`compiled_block`).

**Theorem (`compiled_block`).** Let `e₀ ≥ 179`, `k ≥ 12` with `600 (e₀ + 41) cAmp k ≤ 1`, and
`c = cAmp k`. There is `n₀` such that for every `n ≥ n₀` and every contraction `X` on
`d = 2^{n−1}` dimensions, some realised program of positive weight has actual block `C`
(`Sec5.blk`) with `‖C − cX‖ ≤ c/4`. The actual block is the one the fixed-error analysis tracks:
the graded map of Section 4.2 at every node, the actual word matrices of the balancing lemma, and
the exactly realised rounded leaves. The tower identity identifies it with the clean block of the
circuit.

**Theorem (`compiled_block_sampler`).** With the same constants, for `n ≥ n₀` and every
contraction `X`, the program law of the sampler (with pilots at the late depths only)
satisfies: one draw misses `‖C − cX‖ ≤ c/4` with probability at most `e^{−n²}`; the expected work
of one draw is at most `4n ∑_h (d/z_h)² cw_h` for every nonnegative work profile `cw` (per trial of
a node of height `h`); and independent draws, stopped at the first one passing the test, cost at
most twice that in expectation, while `m` draws all fail with probability at most `2^{−m}`.

**Theorem (`compiled_block_roottest`).** The same with any test that a compiler can evaluate.
Let `accM` be a norm test with the gap `[7c/40, c/4]` on error matrices (`GapTest`): it accepts
only if `‖Y‖ ≤ c/4` and accepts whenever `‖Y‖ ≤ 7c/40`. An example is the exact trace-power
comparison `Tr ((ỸᴴỸ)^p) ≤ τ` (`gapTest_tpow`, `root_window`). Applied to the error `Y = C − cX`
of a sample it is sound (an accepted sample has `‖C − cX‖ ≤ c/4`) and complete at the margin of
the fixed-error proposition (a sample with `‖C − cX‖ ≤ 7c/40` is accepted). Hence a draw is
rejected with
probability at most `e^{−n²}`, and the retry bounds above hold for this test. The statement holds
for every choice `σf` of the public data, in particular for every choice of the thresholds of the
trace-power clipping rule inside the tree.
-/

open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec4

open Graded.Sec5

/-- `t_{J+1} ≤ β/(480 n)` once `n^{12}` exceeds a constant. -/
lemma tt_J_small (S : Sched) (hS : S.OK) {c : ℝ} (hc : 0 < c)
    (hn : (K₁ * c ^ 2) ^ 50 * 2 ^ (54 * S.e 0) * (480 / β) ^ 50 ≤ (S.n : ℝ) ^ 12) :
    S.tt c (S.J + 1) ≤ β / (480 * S.n) := by
  have h := Sched.tt_J_pow hS hc
  have hn0 : (0 : ℝ) < S.n := by have := hS.n_ge; positivity
  have hr : S.rr (S.J + 1) ≤ S.n := by
    have h1 := S.f_le_e hS (S.J + 1) hS.JL
    have h2 := S.e_le_n hS (j := S.J + 1) hS.JL
    have h3 := hS.n_ge
    unfold Sched.rr
    exact_mod_cast (by omega : S.f (S.J + 1) + 1 ≤ S.n)
  have hr0 := Sched.rr_pos (S := S) (S.J + 1)
  have ht := Sched.tt_pos (S := S) hc (S.J + 1)
  have hK := K₁_pos
  have hβ := β_pos
  have h2 : (K₁ * S.rr (S.J + 1) ^ 2 * c ^ 2) ^ 50 ≤ (K₁ * c ^ 2) ^ 50 * (S.n : ℝ) ^ 100 := by
    rw [show (K₁ * c ^ 2) ^ 50 * (S.n : ℝ) ^ 100 = (K₁ * (S.n : ℝ) ^ 2 * c ^ 2) ^ 50 by ring]
    apply pow_le_pow_left₀ (by positivity)
    have : S.rr (S.J + 1) ^ 2 ≤ (S.n : ℝ) ^ 2 := pow_le_pow_left₀ hr0.le hr 2
    have : 0 ≤ K₁ * c ^ 2 := by positivity
    nlinarith
  -- `t^{50} n^{62} ≤ (K₁ c²)^{50} 2^{54 e₀}`
  have h3 : S.tt c (S.J + 1) ^ 50 * (S.n : ℝ) ^ 62 ≤ (K₁ * c ^ 2) ^ 50 * 2 ^ (54 * S.e 0) := by
    have h4 : S.tt c (S.J + 1) ^ 50 * (S.n : ℝ) ^ 62 * (S.n : ℝ) ^ 100 ≤
        (K₁ * c ^ 2) ^ 50 * 2 ^ (54 * S.e 0) * (S.n : ℝ) ^ 100 := by
      calc S.tt c (S.J + 1) ^ 50 * (S.n : ℝ) ^ 62 * (S.n : ℝ) ^ 100
          = S.tt c (S.J + 1) ^ 50 * (S.n : ℝ) ^ 162 := by ring
        _ ≤ (K₁ * S.rr (S.J + 1) ^ 2 * c ^ 2) ^ 50 * 2 ^ (54 * S.e 0) := h
        _ ≤ (K₁ * c ^ 2) ^ 50 * (S.n : ℝ) ^ 100 * 2 ^ (54 * S.e 0) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (K₁ * c ^ 2) ^ 50 * 2 ^ (54 * S.e 0) * (S.n : ℝ) ^ 100 := by ring
    exact le_of_mul_le_mul_right h4 (by positivity)
  set x := 480 * S.n * S.tt c (S.J + 1) / β with hx
  have hx0 : 0 ≤ x := by positivity
  have hx50 : x ^ 50 * (S.n : ℝ) ^ 12 ≤ (S.n : ℝ) ^ 12 := by
    have e : x ^ 50 * (S.n : ℝ) ^ 12 =
        (480 / β) ^ 50 * (S.tt c (S.J + 1) ^ 50 * (S.n : ℝ) ^ 62) := by
      rw [hx]; field_simp
    rw [e]
    calc (480 / β) ^ 50 * (S.tt c (S.J + 1) ^ 50 * (S.n : ℝ) ^ 62)
        ≤ (480 / β) ^ 50 * ((K₁ * c ^ 2) ^ 50 * 2 ^ (54 * S.e 0)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (K₁ * c ^ 2) ^ 50 * 2 ^ (54 * S.e 0) * (480 / β) ^ 50 := by ring
      _ ≤ (S.n : ℝ) ^ 12 := hn
  have hx1 : x ^ 50 ≤ 1 := by
    have hp : (0 : ℝ) < (S.n : ℝ) ^ 12 := by positivity
    nlinarith
  have hxle : x ≤ 1 := (pow_le_one_iff_of_nonneg hx0 (by norm_num)).1 hx1
  rw [hx, div_le_one hβ] at hxle
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma cAmp_small {k : ℕ} (hk : 12 ≤ k) : cAmp k ≤ 1 / 10 ^ 5 := by
  refine (cAmp_le k).trans ?_
  have h3 : (531441 : ℝ) ≤ 3 ^ k := by
    calc (531441 : ℝ) = 3 ^ 12 := by norm_num
      _ ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_le_four]

/-- `r₀ = f₀ + 1 ≤ e₀ + 41` for the schedule started at `e₀`. -/
lemma rr0_sched_le (e₀ n : ℕ) : (sched e₀ n).rr 0 ≤ e₀ + 41 := by
  unfold Sched.rr
  show ((if 0 ≤ Jn e₀ n then pσ + (77 * eC e₀ n 0 + 99) / 100
    else pσ + (eC e₀ n 0 + 1) / 2 : ℕ) : ℝ) + 1 ≤ e₀ + 41
  rw [if_pos (Nat.zero_le _), eC_pre (Nat.zero_le _), pre_zero]
  have h : pσ + (77 * e₀ + 99) / 100 ≤ e₀ + 40 := by unfold pσ; omega
  have h' : ((pσ + (77 * e₀ + 99) / 100 : ℕ) : ℝ) ≤ e₀ + 40 := by exact_mod_cast h
  linarith

/-- With `600 (e₀ + 41) c ≤ 1`: `r₀ c ≤ 1/600`. -/
lemma rr0_mul_le {e₀ : ℕ} {c : ℝ} (hc : 0 < c) (hck : 600 * ((e₀ : ℝ) + 41) * c ≤ 1) (n : ℕ) :
    (sched e₀ n).rr 0 * c ≤ 1 / 600 := by
  have h1 : (sched e₀ n).rr 0 * c ≤ ((e₀ : ℝ) + 41) * c :=
    mul_le_mul_of_nonneg_right (rr0_sched_le e₀ n) hc.le
  linarith

/-- **All hypotheses of the fixed-error proposition hold for the schedule**, for every admissible
word choice (for `e₀ ≥ 179` and each `k ≥ 12` with `600 (e₀ + 41) cAmp k ≤ 1`, for all large `n`);
and the canonical words of the balancing lemma are admissible. -/
theorem hypW_eventually {e₀ k : ℕ} (he : 179 ≤ e₀) (hk : 12 ≤ k)
    (hck : 600 * ((e₀ : ℝ) + 41) * cAmp k ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      (∀ σf : (sched e₀ n).SigmaF,
        (sched e₀ n).WordsOK σf ((sched e₀ n).wc0 σf) (cAmp k)) ∧
      ∀ (σf : (sched e₀ n).SigmaF) (θ : (sched e₀ n).WC),
        (sched e₀ n).WordsOK σf θ (cAmp k) →
        Hyp ((sched e₀ n).dataW σf θ (cAmp k)) ((sched e₀ n).par (cAmp k)) := by
  set c := cAmp k with hcdef
  have hc := cAmp_pos k
  have hcs := cAmp_small hk
  have hβ : β = 1 / 256 := rfl
  have hK : K₁ = 108 := rfl
  have h31 := Sec3.two_sided_balancing_words (5 / 8) (by norm_num)
  have hC : (0 : ℝ) < (K₁ * c ^ 2) ^ 50 * 2 ^ (54 * e₀) * (480 / β) ^ 50 := by
    have := K₁_pos; have := β_pos; positivity
  filter_upwards [sched_OK e₀ he, eventually_ge_atTop (Sec3.nBal (5 / 8)),
    eventually_ge_atTop ⌈(K₁ * c ^ 2) ^ 50 * 2 ^ (54 * e₀) * (480 / β) ^ 50⌉₊,
    eventually_ge_atTop 1] with n hOK hn0 hnC hn1
  set S := sched e₀ n with hSdef
  have hS := hOK.1
  have hSn : S.n = n := rfl
  have hrc : S.rr 0 * c ≤ 1 / 600 := rr0_mul_le hc hck n
  have hrc0 : 0 ≤ S.rr 0 * c := mul_nonneg (Sched.rr_pos (S := S) 0).le hc.le
  have he0 : S.e 0 = e₀ := by
    show eC e₀ n 0 = e₀; rw [eC_pre (Nat.zero_le _), pre_zero]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10 := by
    rw [hK, hβ]
    have h2 : (S.rr 0 * c) ^ 2 ≤ (1 / 600) ^ 2 := pow_le_pow_left₀ hrc0 hrc 2
    nlinarith
  have hr0 : 3 * S.rr 0 * c ≤ 1 / 2 := by nlinarith
  have hJ : S.tt c (S.J + 1) ≤ β / (480 * S.n) := by
    apply tt_J_small S hS hc
    rw [he0, hSn]
    have h1 := Nat.le_ceil ((K₁ * c ^ 2) ^ 50 * 2 ^ (54 * e₀) * (480 / β) ^ 50)
    have h2 : (⌈(K₁ * c ^ 2) ^ 50 * 2 ^ (54 * e₀) * (480 / β) ^ 50⌉₊ : ℝ) ≤ n := by
      exact_mod_cast hnC
    have h3 : (n : ℝ) ≤ (n : ℝ) ^ 12 := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ 12 := pow_le_pow_right₀ hnR (by norm_num)
    linarith
  have hl : ∀ (q' D : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y]
      (σ : Bits (Fin (q' + 2)) ≃ Fin D × Y),
      5 / 8 * ((S.n : ℝ) - 1) ≤ (q' : ℝ) + 2 → q' + 2 ≤ S.n → (S.n : ℝ) ^ 5 ≤ Fintype.card Y →
      ∀ A : Matrix (Fin D × Y) (Fin D × Y) ℂ, Sched.GoodWL S.n σ A := by
    intro q' D Y _ _ σ h1 h2 h3 A
    obtain ⟨wV, wW, hlV, hlW, hb⟩ := h31 n hn0 q' D Y σ h1 h2 h3 A
    exact ⟨wV, wW, hlV, hlW, hb⟩
  exact ⟨fun σf => S.wordsOK_wc0 hS hc ht0 hl,
    fun σf θ hW => S.hypW hS hc (hcs.trans (by norm_num)) ht0 hr0 hJ hW⟩

/-- **All hypotheses of the fixed-error proposition hold for the schedule** with the canonical
words (for `e₀ ≥ 179` and each `k ≥ 12` with `600 (e₀ + 41) cAmp k ≤ 1`, for all large `n`). -/
theorem hyp_eventually {e₀ k : ℕ} (he : 179 ≤ e₀) (hk : 12 ≤ k)
    (hck : 600 * ((e₀ : ℝ) + 41) * cAmp k ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ σf : (sched e₀ n).SigmaF,
      Hyp ((sched e₀ n).data σf (cAmp k)) ((sched e₀ n).par (cAmp k)) := by
  filter_upwards [hypW_eventually he hk hck] with n hn σf
  exact hn.2 σf _ (hn.1 σf)

/-- **The compiled block is accurate** (the fixed-error and fixed-accuracy propositions, block
level). -/
theorem compiled_block {e₀ k : ℕ} (he : 179 ≤ e₀) (hk : 12 ≤ k)
    (hck : 600 * ((e₀ : ℝ) + 41) * cAmp k ≤ 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ σf : (sched e₀ n).SigmaF,
      ∀ X : Mat (sched e₀ n).shape (sched e₀ n).L, ‖X‖ ≤ 1 →
      ∃ ω : Samp (sched e₀ n).shape (sched e₀ n).L,
        (law ((sched e₀ n).data σf (cAmp k)) (sched e₀ n).L
          (((cAmp k : ℝ) : ℂ) • X)).w ω ≠ 0 ∧
        ‖blk ((sched e₀ n).data σf (cAmp k)) (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X) ω -
          ((cAmp k : ℝ) : ℂ) • X‖ ≤ cAmp k / 4 := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hyp_eventually he hk hck)
  exact ⟨n₀, fun n hn σf X hX => (centred_tree (hn₀ n hn σf)).2.2.2 X hX⟩

/-! ### The sampler for the schedule: success probability and numbers of trials -/

/-- Pilots are allowed at the `L − J − 1` late heights only: a node chain has at most
`2^{L−J−1}` expected trials. -/
lemma trialProd_le (S : Sched) : trialProd S.shape S.L ≤ 2 ^ (S.L - S.J - 1) := by
  classical
  unfold trialProd
  calc ∏ i ∈ range S.L, trials (S.shape.H i)
      ≤ ∏ i ∈ range S.L, (if i + 1 < S.L - S.J then (2 : ℝ) else 1) := by
        refine prod_le_prod (fun i _ => zero_le_one.trans (one_le_trials _)) fun i _ => ?_
        split_ifs with h
        · exact trials_le_two _
        · rw [S.H_prefix (by omega), trials_zero]
    _ = 2 ^ ((range S.L).filter (fun i => i + 1 < S.L - S.J)).card := by
        rw [prod_ite, prod_const_one, mul_one, prod_const]
    _ ≤ 2 ^ (S.L - S.J - 1) := by
        apply pow_le_pow_right₀ (by norm_num)
        calc ((range S.L).filter (fun i => i + 1 < S.L - S.J)).card
            ≤ (range (S.L - S.J - 1)).card := by
              apply card_le_card
              intro i hi
              simp only [mem_filter, mem_range] at hi ⊢
              omega
          _ = S.L - S.J - 1 := card_range _

/-- On every sample a node chain has at most `(3n² + 1)^{L−J−1}` trials. -/
lemma pilotProd_le (S : Sched) : pilotProd S.shape S.L ≤ (3 * (S.n : ℝ) ^ 2 + 1) ^ (S.L - S.J - 1) := by
  classical
  unfold pilotProd
  have h1 : (1 : ℝ) ≤ 3 * (S.n : ℝ) ^ 2 + 1 := by nlinarith [sq_nonneg (S.n : ℝ)]
  calc ∏ i ∈ range S.L, ((S.shape.H i : ℝ) + 1)
      = ∏ i ∈ range S.L, (if i + 1 < S.L - S.J then 3 * (S.n : ℝ) ^ 2 + 1 else 1) := by
        refine prod_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [S.H_late h]; push_cast; ring
        · rw [S.H_prefix (by omega)]; simp
    _ = (3 * (S.n : ℝ) ^ 2 + 1) ^ ((range S.L).filter (fun i => i + 1 < S.L - S.J)).card := by
        rw [prod_ite, prod_const_one, mul_one, prod_const]
    _ ≤ (3 * (S.n : ℝ) ^ 2 + 1) ^ (S.L - S.J - 1) := by
        apply pow_le_pow_right₀ h1
        calc ((range S.L).filter (fun i => i + 1 < S.L - S.J)).card
            ≤ (range (S.L - S.J - 1)).card := by
              apply card_le_card
              intro i hi
              simp only [mem_filter, mem_range] at hi ⊢
              omega
          _ = S.L - S.J - 1 := card_range _

/-- For the explicit schedule there are `2 + k` late heights with `(8/3)^k ≤ n`
(the dimension fit): a node chain has at most `4n` expected trials. -/
lemma trialProd_sched_le {e₀ n : ℕ}
    (hF : FitSpec n (Pn e₀ n) (xn e₀ n) (kt e₀ n).1 (kt e₀ n).2 8) :
    trialProd (sched e₀ n).shape (sched e₀ n).L ≤ 4 * n := by
  refine (trialProd_le _).trans ?_
  have hL : (sched e₀ n).L - (sched e₀ n).J - 1 = 2 + (kt e₀ n).1 := by
    show Jn e₀ n + 3 + (kt e₀ n).1 - Jn e₀ n - 1 = _
    omega
  rw [hL, pow_add]
  have h1 : (2 : ℝ) ^ (kt e₀ n).1 ≤ (8 / 3) ^ (kt e₀ n).1 :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 := hF.count_hi
  linarith

/-- **The number of trials on every outcome** (the compiler of the description, "Numbers of
trials"), for the explicit schedule with `k` extension levels: on every sample the work weighted
by `cw` is at most `(3n² + 1)^{k+2} ∑_h (d/z_h)² cw_h`. With `cw` the indicator of one height this
bounds the number of trials there. -/
theorem cost_sched_le {e₀ n : ℕ} {cw : ℕ → ℝ} (hcw : ∀ h, 0 ≤ cw h)
    (ω : Samp (sched e₀ n).shape (sched e₀ n).L) :
    cost cw (sched e₀ n).L ω ≤ (3 * (n : ℝ) ^ 2 + 1) ^ ((kt e₀ n).1 + 2) *
      ∑ h ∈ range ((sched e₀ n).L + 1),
        (mult (sched e₀ n).shape (sched e₀ n).L h : ℝ) ^ 2 * cw h := by
  have hL : (sched e₀ n).L - (sched e₀ n).J - 1 = (kt e₀ n).1 + 2 := by
    show Jn e₀ n + 3 + (kt e₀ n).1 - Jn e₀ n - 1 = _
    omega
  have hp : pilotProd (sched e₀ n).shape (sched e₀ n).L ≤
      (3 * (n : ℝ) ^ 2 + 1) ^ ((kt e₀ n).1 + 2) := by
    have h := pilotProd_le (sched e₀ n)
    rwa [hL] at h
  exact (cost_le hcw _ ω).trans ((wcost_le hcw _).trans
    (mul_le_mul_of_nonneg_right hp
      (Finset.sum_nonneg fun h _ => mul_nonneg (sq_nonneg _) (hcw h))))

/-- **The sampler compiles an accurate block with high probability and few trials** (the fixed-error
proposition for the schedule, in its algorithmic form). For large `n`, every word choice `θ` that is
admissible (`WordsOK`: every pair of basis words it assigns to a candidate near an admissible target
gives admissible child targets; the canonical words `wc0` and every table of accepted pairs are
admissible, `hypW_eventually`, `Sched.wordsOK_tab`) and every contraction `X`: (i) a program drawn
from the law of the root target `cX` misses `‖C − cX‖ ≤ c/4` with probability at most `e^{−n²}`;
(ii) the expected work of the draw is at most `4n ∑_h (d/z_h)² cw_h`; (iii) independent draws
stopped at the first one passing the test cost at most twice as much in expectation, and `m` draws
all fail with probability at most `2^{−m}`. -/
theorem compiled_block_sampler {e₀ k : ℕ} (he : 179 ≤ e₀) (hk : 12 ≤ k)
    (hck : 600 * ((e₀ : ℝ) + 41) * cAmp k ≤ 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ σf : (sched e₀ n).SigmaF, ∀ θ : (sched e₀ n).WC,
      (sched e₀ n).WordsOK σf θ (cAmp k) →
      ∀ X : Mat (sched e₀ n).shape (sched e₀ n).L, ‖X‖ ≤ 1 →
      (law ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X)).P
          {ω | cAmp k / 4 <
            ‖blk ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X) ω -
              ((cAmp k : ℝ) : ℂ) • X‖} ≤ Real.exp (-(n : ℝ) ^ 2) ∧
      ∀ cw : ℕ → ℝ, (∀ h, 0 ≤ cw h) →
        (law ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X)).E
            (cost cw (sched e₀ n).L) ≤
          4 * n * ∑ h ∈ range ((sched e₀ n).L + 1),
            (mult (sched e₀ n).shape (sched e₀ n).L h : ℝ) ^ 2 * cw h ∧
        ∀ m : ℕ,
          (attLaw (law ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L
              (((cAmp k : ℝ) : ℂ) • X)) m).E
            (retryCost (cost cw (sched e₀ n).L) (fun ω =>
              ‖blk ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X) ω -
                ((cAmp k : ℝ) : ℂ) • X‖ ≤ cAmp k / 4) m) ≤
            8 * n * ∑ h ∈ range ((sched e₀ n).L + 1),
              (mult (sched e₀ n).shape (sched e₀ n).L h : ℝ) ^ 2 * cw h ∧
          (attLaw (law ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L
              (((cAmp k : ℝ) : ℂ) • X)) m).P
            {x | allFail (fun ω =>
              ‖blk ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X) ω -
                ((cAmp k : ℝ) : ℂ) • X‖ ≤ cAmp k / 4) m x} ≤ (1 / 2) ^ m := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((hypW_eventually he hk hck).and (sched_OK e₀ he))
  refine ⟨n₀, fun n hn σf θ hθ X hX => ?_⟩
  obtain ⟨⟨-, hP'⟩, -, hF⟩ := hn₀ n hn
  have hP := hP' σf θ hθ
  refine ⟨root_fail hP X hX, fun cw hcw => ?_⟩
  have hsum : 0 ≤ ∑ h ∈ range ((sched e₀ n).L + 1),
      (mult (sched e₀ n).shape (sched e₀ n).L h : ℝ) ^ 2 * cw h :=
    sum_nonneg fun h _ => mul_nonneg (sq_nonneg _) (hcw h)
  have hE : ecost (sched e₀ n).shape cw (sched e₀ n).L ≤
      4 * n * ∑ h ∈ range ((sched e₀ n).L + 1),
        (mult (sched e₀ n).shape (sched e₀ n).L h : ℝ) ^ 2 * cw h :=
    (ecost_le hcw _).trans (mul_le_mul_of_nonneg_right (trialProd_sched_le hF) hsum)
  refine ⟨(E_cost_le _ cw _ _).trans hE, fun m => ?_⟩
  obtain ⟨h1, h2⟩ := retry_block hP X hX hcw m
  refine ⟨h1.trans ?_, h2⟩
  show 2 * ecost (sched e₀ n).shape cw (sched e₀ n).L ≤ _
  have := mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 2)
  linarith

/-- **The accuracy of the compiled block with a computable root test**, for every admissible word
choice `θ`. -/
theorem compiled_block_roottest {e₀ k : ℕ} (he : 179 ≤ e₀) (hk : 12 ≤ k)
    (hck : 600 * ((e₀ : ℝ) + 41) * cAmp k ≤ 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ σf : (sched e₀ n).SigmaF, ∀ θ : (sched e₀ n).WC,
      (sched e₀ n).WordsOK σf θ (cAmp k) →
      ∀ X : Mat (sched e₀ n).shape (sched e₀ n).L, ‖X‖ ≤ 1 →
      ∀ (accM : Mat (sched e₀ n).shape (sched e₀ n).L → Prop) [DecidablePred accM],
      GapTest (7 * cAmp k / 40) (cAmp k / 4) accM →
      (∀ ω, accM (blk ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L
            (((cAmp k : ℝ) : ℂ) • X) ω - ((cAmp k : ℝ) : ℂ) • X) →
          ‖blk ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X) ω -
            ((cAmp k : ℝ) : ℂ) • X‖ ≤ cAmp k / 4) ∧
      (∀ ω, ‖blk ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X) ω -
            ((cAmp k : ℝ) : ℂ) • X‖ ≤ 7 * cAmp k / 40 →
          accM (blk ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L
            (((cAmp k : ℝ) : ℂ) • X) ω - ((cAmp k : ℝ) : ℂ) • X)) ∧
      (law ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X)).P
          {ω | ¬ accM (blk ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L
            (((cAmp k : ℝ) : ℂ) • X) ω - ((cAmp k : ℝ) : ℂ) • X)} ≤
        Real.exp (-(n : ℝ) ^ 2) ∧
      ∀ cw : ℕ → ℝ, (∀ h, 0 ≤ cw h) → ∀ m : ℕ,
        (attLaw (law ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L
            (((cAmp k : ℝ) : ℂ) • X)) m).E
          (retryCost (cost cw (sched e₀ n).L) (fun ω =>
            accM (blk ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L
              (((cAmp k : ℝ) : ℂ) • X) ω - ((cAmp k : ℝ) : ℂ) • X)) m) ≤
          8 * n * ∑ h ∈ range ((sched e₀ n).L + 1),
            (mult (sched e₀ n).shape (sched e₀ n).L h : ℝ) ^ 2 * cw h ∧
        (attLaw (law ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L
            (((cAmp k : ℝ) : ℂ) • X)) m).P
          {x | allFail (fun ω =>
            accM (blk ((sched e₀ n).dataW σf θ (cAmp k)) (sched e₀ n).L
              (((cAmp k : ℝ) : ℂ) • X) ω - ((cAmp k : ℝ) : ℂ) • X)) m x} ≤ (1 / 2) ^ m := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((hypW_eventually he hk hck).and (sched_OK e₀ he))
  refine ⟨n₀, fun n hn σf θ hθ X hX accM _ hT => ?_⟩
  obtain ⟨⟨-, hP'⟩, -, hF⟩ := hn₀ n hn
  have hP := hP' σf θ hθ
  obtain ⟨h1, h2, h3, h4⟩ := retry_gaptest hP X hX accM hT
  refine ⟨h1, h2, h3, fun cw hcw m => ?_⟩
  have hsum : 0 ≤ ∑ h ∈ range ((sched e₀ n).L + 1),
      (mult (sched e₀ n).shape (sched e₀ n).L h : ℝ) ^ 2 * cw h :=
    sum_nonneg fun h _ => mul_nonneg (sq_nonneg _) (hcw h)
  have hE : ecost (sched e₀ n).shape cw (sched e₀ n).L ≤
      4 * n * ∑ h ∈ range ((sched e₀ n).L + 1),
        (mult (sched e₀ n).shape (sched e₀ n).L h : ℝ) ^ 2 * cw h :=
    (ecost_le hcw _).trans (mul_le_mul_of_nonneg_right (trialProd_sched_le hF) hsum)
  obtain ⟨h5, h6⟩ := h4 hcw m
  refine ⟨h5.trans ?_, h6⟩
  show 2 * ecost (sched e₀ n).shape cw (sched e₀ n).L ≤ _
  have := mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 2)
  linarith

end Graded.Sec4
