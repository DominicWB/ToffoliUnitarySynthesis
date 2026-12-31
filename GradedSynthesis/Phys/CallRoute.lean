import GradedSynthesis.Phys.CallMain

/-!
# Child calls with the routing scatter (Lemma 6.2)

* `exists_router`: routing data (`Bank.Router R h`, a three-neighbour graph with Hall's condition,
  `Bank/RouteGraph.lean`)
  exist for `2^k` intermediate positions whenever `30 R h ≤ 4^k` and `h ≤ 2^k`.
* `ancN_le`: the bank event's shared ancillas number `ancN k R ≤ 8R` when `2^k (k+1) ≤ R`; the
  constant `scC = 8` of the coded-level counts.
* `CodedSpec.ofRoute`: a coded spec from a tiling, a bank and routing data.
-/

namespace Graded

namespace Bank

/-- **Routing data exist** for `2^k` intermediate positions when `30 R h ≤ 4^k` and `h ≤ 2^k`:
a graph with Hall's condition up to `h`. -/
theorem exists_router (R h k : ℕ) (hk : 30 * R * h ≤ 4 ^ k) (hh : h ≤ 2 ^ k) :
    ∃ rt : Router R h, rt.k = k ∧ HallTo h rt.nbr := by
  have hc : Fintype.card (Fin k → Bool) ^ 2 = 4 ^ k := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm, pow_mul]
    norm_num
  obtain ⟨nbr, hn⟩ := exists_hallGraph (β := Fin k → Bool) (R := R) h (hc ▸ hk)
  exact ⟨⟨k, nbr, hh⟩, rfl, hn⟩

/-- The shared ancillas of a bank event number at most `8R` when `2^k (k+1) ≤ R`. -/
lemma ancN_le (k R : ℕ) (h : 2 ^ k * (k + 1) ≤ R) : BatchW.ancN k R ≤ 8 * R := by
  unfold BatchW.ancN
  have h1 : 2 ^ k + 2 * (k * 2 ^ k) ≤ 2 * (2 ^ k * (k + 1)) := by
    nlinarith [Nat.one_le_two_pow (n := k)]
  have h2 : 2 * (2 ^ k * (k + 1)) ≤ 2 * R := Nat.mul_le_mul_left 2 h
  calc 2 ^ k + 2 * (k * 2 ^ k + 3 * R) = (2 ^ k + 2 * (k * 2 ^ k)) + 6 * R := by ring
    _ ≤ 2 * R + 6 * R := Nat.add_le_add_right (h1.trans h2) _
    _ = 8 * R := by ring

end Bank

namespace Call

/-- The scatter constant of the coded-level counts: `ng ≤ scC · R`. -/
noncomputable def scC : ℝ := 8

lemma scC_pos : 0 < scC := by unfold scC; norm_num

variable {C : LevelImpl}

/-- A coded spec from a tiling, a bank and routing data that has passed the bank's tests. -/
noncomputable def CodedSpec.ofRoute (hT : C.Triple) (q qt M R h : ℕ) (hq : 0 < q) (hqt : 0 < qt)
    (τ : Fin h ≃ Bank.TileIdx (encW hT q) qt) (m : Fin (nGrp M q) → Fin h → Fin R × Fin R)
    (hm : Bank.IsBank m) (rt : Bank.Router R h) (hrt : Bank.BatchW.Tests m rt) :
    CodedSpec C hT where
  q := q
  qt := qt
  M := M
  R := R
  h := h
  hq := hq
  hqt := hqt
  τ := τ
  m := m
  hm := hm
  rt := rt
  hrt := hrt

end Call

end Graded
