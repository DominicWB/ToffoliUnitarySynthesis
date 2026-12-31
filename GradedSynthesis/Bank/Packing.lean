import GradedSynthesis.Bank.Graph
import GradedSynthesis.Endpoint.Statements

/-!
# Lemma 6.2, the graph, from the bank of induced matchings

`Bank.packingStatement : PackingStatement` derives the graph of Lemma 6.2 (Eq. (175)) from
`Bank.exists_bank_sharp`. With `Q = √(M h)`, the hypothesis `h ≤ Q^{1-θ}` gives
`θ ln (M h) ≤ ln (M / h)`, the hypothesis of the bank theorem; a threshold `Q₀ ≥ 1` forces
`M, h ≥ 1`; and a bank (`Bank.IsBank`) is a family of edge-disjoint induced matchings
(`Bank.IsBank.toInduced`). The bounds on `R` are those of the bank theorem.
-/

namespace Graded.Bank

/-- A bank of `M` matchings with `h` edges on `R + R` vertices is a family of `M` edge-disjoint
induced matchings in the sense of Lemma 6.2. -/
def IsBank.toInduced {R M h : ℕ} {m : Fin M → Fin h → Fin R × Fin R} (hm : IsBank m) :
    InducedMatchings R M h where
  left a k := (m a k).1
  right a k := (m a k).2
  left_inj := hm.left_inj
  right_inj := hm.right_inj
  disjoint a b i j h1 h2 := by
    have hab : a = b := hm.disjoint a i b j (Prod.ext h1 h2)
    subst hab
    exact ⟨rfl, hm.left_inj a h1⟩
  induced a b i j k h1 h2 := by
    by_contra hij
    exact hm.induced a i j b k hij (Prod.ext h1 h2)

/-- `h ≤ Q^{1-θ}` with `Q = √(M h)` gives `θ ln (M h) ≤ ln (M / h)`. -/
lemma log_cond_of_le {M h : ℕ} (hM : 0 < M) (hh : 0 < h) {θ : ℝ}
    (hle : (h : ℝ) ≤ Real.sqrt ((M : ℝ) * h) ^ (1 - θ)) :
    θ * Real.log ((M : ℝ) * h) ≤ Real.log ((M : ℝ) / h) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hQ : 0 < Real.sqrt ((M : ℝ) * h) := Real.sqrt_pos.mpr (mul_pos hM' hh')
  have h1 : Real.log h ≤ (1 - θ) * Real.log (Real.sqrt ((M : ℝ) * h)) := by
    rw [← Real.log_rpow hQ]
    exact Real.log_le_log hh' hle
  have h2 : Real.log (Real.sqrt ((M : ℝ) * h)) = Real.log ((M : ℝ) * h) / 2 :=
    Real.log_sqrt (mul_pos hM' hh').le
  have h3 : Real.log ((M : ℝ) * h) = Real.log M + Real.log h :=
    Real.log_mul hM'.ne' hh'.ne'
  have h4 : Real.log ((M : ℝ) / h) = Real.log M - Real.log h :=
    Real.log_div hM'.ne' hh'.ne'
  rw [h2, h3] at h1
  rw [h3, h4]
  linarith

/-- **Lemma 6.2, the graph** (`PackingStatement`), from the bank theorem. -/
theorem packingStatement : PackingStatement := by
  intro θ hθ0 hθ1
  have hθ0' : (0 : ℝ) < θ := by exact_mod_cast hθ0
  have hθ1' : (θ : ℝ) < 1 := by exact_mod_cast hθ1
  obtain ⟨Q₀, γ, A, hγ, -, hb⟩ := exists_bank_sharp (θ : ℝ) hθ0' hθ1'
  refine ⟨γ, A, max Q₀ 1, hγ, fun M h hQ hh => ?_⟩
  have hQ1 : 1 ≤ Real.sqrt ((M : ℝ) * h) := le_trans (le_max_right _ _) hQ
  have hMh : (1 : ℝ) ≤ (M : ℝ) * h := by
    have := Real.sqrt_le_sqrt (le_of_lt (lt_of_lt_of_le zero_lt_one hQ1))
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (M : ℝ) * h by positivity),
      Real.sqrt_nonneg ((M : ℝ) * h)]
  have hM : 0 < M := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_mul] at hMh
    linarith
  have hh0 : 0 < h := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, mul_zero] at hMh
    linarith
  obtain ⟨R, h1, h2, -, m, hm⟩ :=
    hb M h hM hh0 (le_trans (le_max_left _ _) hQ) (log_cond_of_le hM hh0 hh)
  exact ⟨R, h1, h2, ⟨hm.toInduced⟩⟩

end Graded.Bank
