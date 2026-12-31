import GradedSynthesis.Bank.Batch

/-!
# The router of residues (the elementary bank of Appendix C.2)

If the `h` tiles of every group of a bank occupy positions with distinct residues modulo `h` on
both sides, the tiles are routed by sending each tile to the intermediate position of its residue:

* `modRouter R h`: `k = ⌈log₂ h⌉` and every link of position `p` leads to the intermediate
  position `p mod h`;
* `tests_modRouter`: for such a bank the router passes the routing tests (`BatchW.Tests`), with
  link `0` on every list;
* `modRouter_cost`: `k 2^k ≤ 4 h (k + 1)`, so `k 2^k ≤ 120 R h` whenever `h ≤ R` and `h ≥ 1`.
-/

namespace Graded

namespace BankD

open Bank

/-- The exponent `⌈log₂ h⌉` of the router of residues. -/
def kMod (h : ℕ) : ℕ := Nat.clog 2 h

lemma le_two_pow_kMod (h : ℕ) : h ≤ 2 ^ kMod h := Nat.le_pow_clog (by norm_num) h

/-- **The router of residues**: every link of position `p` leads to the intermediate position
`p mod h`. -/
def modRouter (R h : ℕ) : Router R h where
  k := kMod h
  nbr p _ := (posIdx (kMod h)).symm ⟨p % h % 2 ^ kMod h, Nat.mod_lt _ (by positivity)⟩
  hh := le_two_pow_kMod h

/-- **The router of residues passes the tests** of a bank whose groups have tiles with distinct
residues modulo `h` on both sides. -/
theorem tests_modRouter {R M h : ℕ} (m : Fin M → Fin h → Fin R × Fin R)
    (hmod : ∀ x, Function.Injective (fun k => ((m x k).1 : ℕ) % h) ∧
      Function.Injective (fun k => ((m x k).2 : ℕ) % h)) :
    BatchW.Tests m (modRouter R h) := by
  intro a
  refine ⟨⟨fun _ => 0, fun j j' e => ?_⟩, ⟨fun _ => 0, fun j j' e => ?_⟩⟩
  · have := congrArg (posIdx (kMod h)) e
    simp only [modRouter, Equiv.apply_symm_apply, Fin.mk.injEq] at this
    have hpos : 0 < h := Nat.pos_of_ne_zero fun h0 => by subst h0; exact j.elim0
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ hpos) (le_two_pow_kMod h)),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ hpos) (le_two_pow_kMod h))] at this
    exact (hmod a).1 this
  · have := congrArg (posIdx (kMod h)) e
    simp only [modRouter, Equiv.apply_symm_apply, Fin.mk.injEq] at this
    have hpos : 0 < h := Nat.pos_of_ne_zero fun h0 => by subst h0; exact j.elim0
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ hpos) (le_two_pow_kMod h)),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ hpos) (le_two_pow_kMod h))] at this
    exact (hmod a).2 this

/-- `k 2^k ≤ 4 h (k + 1)` for the router of residues. -/
lemma modRouter_cost_le (R h : ℕ) :
    (modRouter R h).k * 2 ^ (modRouter R h).k ≤ 4 * h * (kMod h + 1) := by
  show kMod h * 2 ^ kMod h ≤ 4 * h * (kMod h + 1)
  rcases Nat.lt_or_ge h 2 with hh | hh
  · interval_cases h <;> simp [kMod]
  · have hpos : 0 < kMod h := Nat.clog_pos (by norm_num) hh
    have h1 : 2 ^ (kMod h - 1) < h := by
      have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hh
      simpa [kMod] using this
    have e : 2 ^ kMod h = 2 * 2 ^ (kMod h - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]
    nlinarith

/-- **The cost bound of the router of residues** in the form of the elementary data:
`k 2^k ≤ 120 R h` for `1 ≤ h ≤ R`. -/
lemma modRouter_cost (R h : ℕ) (hh : h ≤ R) :
    (modRouter R h).k * 2 ^ (modRouter R h).k ≤ 120 * R * h := by
  refine (modRouter_cost_le R h).trans ?_
  have hk : kMod h + 1 ≤ 2 * h + 1 := by
    have : kMod h ≤ h := by
      unfold kMod
      rcases Nat.lt_or_ge h 1 with h0 | h1
      · interval_cases h; simp
      · exact (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le).trans le_rfl
    omega
  have hhh : h ≤ h * h := Nat.le_mul_self h
  have hRh : h * h ≤ R * h := Nat.mul_le_mul_right _ hh
  calc 4 * h * (kMod h + 1) ≤ 4 * h * (2 * h + 1) := Nat.mul_le_mul_left _ hk
    _ = 8 * (h * h) + 4 * h := by ring
    _ ≤ 120 * R * h := by nlinarith

end BankD

end Graded
