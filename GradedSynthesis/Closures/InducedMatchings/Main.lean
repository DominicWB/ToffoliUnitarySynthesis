import GradedSynthesis.Closures.InducedMatchings.Construct
import GradedSynthesis.Closures.InducedMatchings.Routing

/-!
# Construction and routing of induced matchings (Appendix C) and Lemma 6.2

* `construction_and_routing`: the lemma of Appendix C. For a fixed rational `0 < θ < 1` one
  deterministic program, with running time polynomial in `M h`, either reports failure or returns a
  bipartite graph with exactly `R = ⌈Q (1 + Q ^ (-γ))⌉` vertices on each side, where `Q = √(M h)`,
  `C = 2 ^ ⌈24 / θ⌉` and `γ = C ^ (-5)`, with `M` edge-disjoint induced matchings of size `h`, an
  ordering of each matching and the routing instructions. It succeeds for all sufficiently large
  `Q` with `h ≤ Q ^ (1 - θ)`. Every success comes with the coherent copies to the endpoints of the
  selected matching and their erasure after a diagonal phase.
* `packing_and_routing`: Lemma 6.2, proved from this construction.
* `packingStatement_of_construction`: the graph part of Lemma 6.2 in the form used by the
  package.
-/

namespace Graded.Paper.InducedMatchings

open Graded.BankDet Graded.BitWhile

section Sound

attribute [local irreducible] gridBase sideNat gridDim binExp switchConst

/-- Every success has the prescribed number of vertices, `M` edge-disjoint induced matchings of
size `h` whose endpoints lie in distinct bins on each side, and the routing to every matching. -/
theorem construct_sound {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {M h : ℕ} (hM : 0 < M) (hh : 0 < h)
    {b : PackedBank M h} (hb : construct θ M h = some b) :
    b.R = side θ M h ∧ Bank.IsBank b.m ∧
    (∀ a, Function.Injective fun j => (b.m a j).1.1 % 2 ^ b.k) ∧
    (∀ a, Function.Injective fun j => (b.m a j).2.1 % 2 ^ b.k) ∧
    ∀ w, 0 < w → Routes b w (37 * switchConst θ + 8) ∧ b.Routed w (37 * switchConst θ + 8) := by
  unfold construct at hb
  split_ifs at hb with hc
  obtain ⟨⟨hR0, hh2k⟩, hadm, hlen⟩ := hc
  obtain ⟨-, hRCa, -, -, -, hK⟩ := parameters_of_admissible hθ0 hθ1 hM hh hadm
  obtain ⟨hbank, hL, hR⟩ := bankOfBlocks_isBank_and_binInj hR0 hh (gridBase_pos θ) hRCa
    (Nat.two_pow_pos _) hlen
  obtain rfl := Option.some.inj hb
  exact ⟨sideNat_eq_side θ hM hh, hbank, hL, hR, fun w hw =>
    ⟨routes_mkDetPackedBank hh2k hbank hK le_rfl hL hR w hw,
      mkDetPackedBank_routed hh2k hbank hK le_rfl hL hR w hw⟩⟩

end Sound

/-- The procedure succeeds for all sufficiently large `Q = √(M h)` with `h ≤ Q ^ (1 - θ)`. -/
theorem construct_isSome (θ : ℚ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ Q₀ : ℝ, ∀ M h : ℕ, 0 < M → 0 < h → Q₀ ≤ Real.sqrt ((M : ℝ) * h) →
      (h : ℝ) ≤ Real.sqrt ((M : ℝ) * h) ^ (1 - (θ : ℝ)) → (construct θ M h).isSome := by
  obtain ⟨Q₀, hQ₀⟩ := enough_blocks θ hθ0 hθ1
  refine ⟨Q₀, fun M h hM hh hQ hhQ => ?_⟩
  obtain ⟨hadm, hlen⟩ := hQ₀ M h hM hh hQ hhQ
  obtain ⟨hR2, -, -, hh2k, -, -⟩ := parameters_of_admissible hθ0 hθ1 hM hh hadm
  unfold construct
  rw [dif_pos ⟨⟨by omega, hh2k⟩, hadm, hlen⟩]
  rfl

/-- **Construction and routing of induced matchings (the lemma of Appendix C).** Fix a rational
`0 < θ < 1`. One deterministic program, with bit cost at most `(M h + 2) ^ d`, reads positive
integers `M` and `h` and either reports failure (`none`) or returns a bank `b`:

* `b` has exactly `R = ⌈Q (1 + Q ^ (-γ))⌉` vertices on each side, where `Q = √(M h)` and
  `γ = C ^ (-5)` with `C = 2 ^ ⌈24 / θ⌉`;
* `b.m` lists `M` edge-disjoint induced matchings of size `h`, each in a fixed order;
* for every register width `w > 0` the control settings in `b` route `h` ordered pairs of
  `w`-qubit registers to the endpoints of the selected matching and erase the copies after a
  diagonal phase, with at most `K w R` elementary operations and qubits and at most `K R` control
  bits (`Routes`).

The program succeeds whenever `Q` is at least a threshold depending on `θ` only and
`h ≤ Q ^ (1 - θ)`. The constants `d`, `K` and `Q₀` do not depend on `M`, `h` or `w`. -/
theorem construction_and_routing (θ : ℚ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (prog : DetProg) (d K : ℕ) (Q₀ : ℝ), ∀ M h : ℕ, 0 < M → 0 < h →
      ∃ r : Option (PackedBank M h),
        Runs prog (pairVal M h) (outVal r) (polyBd d (M * h)) ∧
        (∀ b, r = some b →
          b.R = ⌈Real.sqrt (M * h) *
            (1 + Real.sqrt (M * h) ^ (-((2 : ℝ) ^ ⌈24 / θ⌉₊) ^ (-5 : ℤ)))⌉₊ ∧
          Bank.IsBank b.m ∧ ∀ w, 0 < w → Routes b w K) ∧
        (Q₀ ≤ Real.sqrt (M * h) → (h : ℝ) ≤ Real.sqrt (M * h) ^ (1 - (θ : ℝ)) → r.isSome) := by
  obtain ⟨d, hd⟩ := progConstruct_runs hθ0 hθ1
  obtain ⟨Q₀, hQ₀⟩ := construct_isSome θ hθ0 hθ1
  refine ⟨progConstruct θ, d, 37 * switchConst θ + 8, Q₀, fun M h hM hh =>
    ⟨construct θ M h, hd M h hM hh, fun b hb => ?_, hQ₀ M h hM hh⟩⟩
  obtain ⟨hR, hbank, -, -, hrt⟩ := construct_sound hθ0 hθ1 hM hh hb
  refine ⟨?_, hbank, fun w hw => (hrt w hw).1⟩
  rw [hR]
  unfold side lossExp gridBase gridExp
  push_cast
  rfl

/-- **Lemma 6.2 (packing and routing)**, by the construction of Appendix C. Fix a rational
`0 < θ < 1`. For all positive integers `M` and `h` with `Q = √(M h)` sufficiently large and
`h ≤ Q ^ (1 - θ)` there is a bipartite graph with `R` vertices on each side and `M` edge-disjoint
induced matchings of size `h`, where `Q ≤ R ≤ (1 + A Q ^ (-γ)) Q`; the registers for the selected
matching are copied and erased as in `Routes`; and the graph, the orderings and the control settings
are found by one deterministic program in time polynomial in `M h`. The constants, in particular
`γ > 0`, depend on `θ` only. -/
theorem packing_and_routing (θ : ℚ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (prog : DetProg) (d K : ℕ) (Q₀ γ A : ℝ), 0 < γ ∧ ∀ M h : ℕ, 0 < M → 0 < h →
      Q₀ ≤ Real.sqrt (M * h) → (h : ℝ) ≤ Real.sqrt (M * h) ^ (1 - (θ : ℝ)) →
      ∃ b : PackedBank M h,
        Real.sqrt (M * h) ≤ b.R ∧
        (b.R : ℝ) ≤ (1 + A * Real.sqrt (M * h) ^ (-γ)) * Real.sqrt (M * h) ∧
        Bank.IsBank b.m ∧ Nonempty (InducedMatchings b.R M h) ∧
        (∀ w, 0 < w → Routes b w K) ∧
        Runs prog (pairVal M h) (outVal (some b)) (polyBd d (M * h)) := by
  obtain ⟨d, hd⟩ := progConstruct_runs hθ0 hθ1
  obtain ⟨Q₀, hQ₀⟩ := construct_isSome θ hθ0 hθ1
  refine ⟨progConstruct θ, d, 37 * switchConst θ + 8, Q₀, lossExp θ, 2, lossExp_pos θ,
    fun M h hM hh hQ hhQ => ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hQ₀ M h hM hh hQ hhQ)
  obtain ⟨hR, hbank, -, -, hrt⟩ := construct_sound hθ0 hθ1 hM hh hb
  refine ⟨b, ?_, ?_, hbank, ⟨hbank.toInduced⟩, fun w hw => (hrt w hw).1, hb ▸ hd M h hM hh⟩
  · rw [hR]; exact sqrt_le_side θ hM hh
  · rw [hR]; exact side_le θ hM hh

/-- The graph part of Lemma 6.2 in the form used by the package, by the construction of
Appendix C, with `γ = C ^ (-5)` and `R ≤ (1 + 2 Q ^ (-γ)) Q`. -/
theorem packingStatement_of_construction : PackingStatement := by
  intro θ hθ0 hθ1
  obtain ⟨_, _, _, Q₀, γ, A, hγ, hspec⟩ := packing_and_routing θ hθ0 hθ1
  refine ⟨γ, A, max Q₀ 1, hγ, fun M h hQ hhQ => ?_⟩
  have hQ1 : 1 ≤ Real.sqrt ((M : ℝ) * h) := le_trans (le_max_right _ _) hQ
  have hMh : 0 < M * h := by
    by_contra h0
    have h1 : (M : ℝ) * h = 0 := by exact_mod_cast (show M * h = 0 by omega)
    rw [h1, Real.sqrt_zero] at hQ1
    linarith
  obtain ⟨b, h1, h2, -, h3, -, -⟩ := hspec M h (Nat.pos_of_mul_pos_right hMh)
    (Nat.pos_of_mul_pos_left hMh) (le_trans (le_max_left _ _) hQ) hhQ
  exact ⟨b.R, h1, h2, h3⟩

end Graded.Paper.InducedMatchings
