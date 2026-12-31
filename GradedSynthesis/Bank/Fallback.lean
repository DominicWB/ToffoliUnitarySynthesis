import GradedSynthesis.Bank.Batch

/-!
# The bounded fallback bank and its router

`Bank.exists_routed_bank` gives a near-minimal bank (`R ≤ (1 + A Q^{-γ}) Q`, `Q = √(Mh)`) by a
counting argument, for large `Q` with `h ≤ Q^{1-θ}`. For the remaining (bounded) parameters an
explicit bank and router suffice, at a larger bank size:

* `Bank.binBank`: with `s` bins of `h` words on each side and `M ≤ s²` groups, group `a` gets the
  pair of bins `(⌊a/s⌋, a mod s)` (distinct for distinct groups) and puts its tile `t` in block
  `(⌊a/s⌋ h + t, (a mod s) h + t)`, so `R = s h`. A cross term of a group would need the same two
  bins and the same local position on both sides (`binBank_isBank`).
* `Bank.binRouter`: the neighbours of bank word `r` are the binary representation of its local
  position `r mod h`, for every link choice. Every list `t ↦ b h + t` of a group has distinct
  neighbours, so the routing tests pass (`binRouter_tests`). It uses `k = ⌊log₂ h⌋ + 1` routing
  bits, `h ≤ 2^k ≤ 2h` (`binRouter_pow_le`).

Both are given by explicit formulas, so they are generated deterministically, unlike the
near-minimal bank, whose existence alone is proved.
-/

namespace Graded.Bank

lemma bin_lt {b s h t : ℕ} (hb : b < s) (ht : t < h) : b * h + t < s * h := by
  have : (b + 1) * h ≤ s * h := Nat.mul_le_mul_right h hb
  rw [Nat.add_mul, one_mul] at this
  omega

lemma bin_eq {b b' h t t' : ℕ} (ht : t < h) (ht' : t' < h) (e : b * h + t = b' * h + t') :
    b = b' ∧ t = t' := by
  have h0 : 0 < h := by omega
  have e1 : (b * h + t) / h = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ h0, Nat.div_eq_of_lt ht, zero_add]
  have e2 : (b' * h + t') / h = b' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ h0, Nat.div_eq_of_lt ht', zero_add]
  have hb : b = b' := by rw [← e1, e, e2]
  subst hb
  exact ⟨rfl, by omega⟩

lemma pos_of_lt_mul {a s : ℕ} (ha : a < s * s) : 0 < s := by
  rcases Nat.eq_zero_or_pos s with rfl | h
  · simp at ha
  · exact h

lemma div_lt_of_lt_mul {a s : ℕ} (ha : a < s * s) : a / s < s :=
  (Nat.div_lt_iff_lt_mul (pos_of_lt_mul ha)).2 ha

lemma mod_lt_of_lt_mul {a s : ℕ} (ha : a < s * s) : a % s < s :=
  Nat.mod_lt a (pos_of_lt_mul ha)

/-- **The bounded fallback bank**: group `a` puts tile `t` in block `(⌊a/s⌋ h + t, (a mod s) h + t)`
of a bank of `R = s h` words per side. -/
def binBank (M h s : ℕ) (hM : M ≤ s * s) : Fin M → Fin h → Fin (s * h) × Fin (s * h) :=
  fun a t => (⟨(a / s) * h + t, bin_lt (div_lt_of_lt_mul (lt_of_lt_of_le a.2 hM)) t.2⟩,
    ⟨(a % s) * h + t, bin_lt (mod_lt_of_lt_mul (lt_of_lt_of_le a.2 hM)) t.2⟩)

/-- **The fallback bank is a bank**: the tiles of a group occupy distinct rows and columns, two
groups never share a block, and no group has a cross term in another group's block. -/
theorem binBank_isBank (M h s : ℕ) (hM : M ≤ s * s) : IsBank (binBank M h s hM) where
  left_inj a t t' e := by
    have := congrArg Fin.val e
    simp only [binBank] at this
    exact Fin.ext (by omega)
  right_inj a t t' e := by
    have := congrArg Fin.val e
    simp only [binBank] at this
    exact Fin.ext (by omega)
  disjoint a t a' t' e := by
    have e1 := congrArg (fun p => (p.1 : ℕ)) e
    have e2 := congrArg (fun p => (p.2 : ℕ)) e
    simp only [binBank] at e1 e2
    obtain ⟨h1, -⟩ := bin_eq t.2 t'.2 e1
    obtain ⟨h2, -⟩ := bin_eq t.2 t'.2 e2
    apply Fin.ext
    rw [← Nat.div_add_mod (a : ℕ) s, ← Nat.div_add_mod (a' : ℕ) s, h1, h2]
  induced a t t' a' t'' htt e := by
    have e1 := congrArg (fun p => (p.1 : ℕ)) e
    have e2 := congrArg (fun p => (p.2 : ℕ)) e
    simp only [binBank] at e1 e2
    obtain ⟨-, h1⟩ := bin_eq t''.2 t.2 e1
    obtain ⟨-, h2⟩ := bin_eq t''.2 t'.2 e2
    exact htt (Fin.ext (h1.symm.trans h2))

/-- **The fallback router** for a bank of `R` words in bins of `h`: every link of word `r` leads to
the binary representation of its local position `r mod h`, with `k = ⌊log₂ h⌋ + 1` bits. -/
def binRouter (R h : ℕ) (hh : 0 < h) : Router R h where
  k := Nat.log 2 h + 1
  nbr r _ := (posIdx (Nat.log 2 h + 1)).symm
    ⟨r % h, lt_trans (Nat.mod_lt _ hh) (Nat.lt_pow_succ_log_self (by norm_num) h)⟩
  hh := (Nat.lt_pow_succ_log_self (by norm_num) h).le

/-- The routing bits of the fallback router: `2^k ≤ 2h`. -/
lemma binRouter_pow_le (R h : ℕ) (hh : 0 < h) : 2 ^ (binRouter R h hh).k ≤ 2 * h := by
  show 2 ^ (Nat.log 2 h + 1) ≤ 2 * h
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hh.ne')

/-- **The fallback bank passes the routing tests of the fallback router.** -/
theorem binRouter_tests (M h s : ℕ) (hM : M ≤ s * s) (hh : 0 < h) :
    BatchW.Tests (binBank M h s hM) (binRouter (s * h) h hh) := by
  have key : ∀ (b : ℕ) (ℓ : Fin h → Fin (s * h)), (∀ t, (ℓ t : ℕ) = b * h + t) →
      (binRouter (s * h) h hh).Asg ℓ := by
    intro b ℓ hℓ
    refine ⟨fun _ => 0, fun t t' e => ?_⟩
    have e' := (posIdx (Nat.log 2 h + 1)).symm.injective e
    have e'' := congrArg Fin.val e'
    simp only [hℓ] at e''
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.2, Nat.add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t'.2] at e''
    exact Fin.ext e''
  intro a
  exact ⟨key (a / s) _ fun t => rfl, key (a % s) _ fun t => rfl⟩

/-- **The fallback, in one statement**: for `M ≤ s²` and `h > 0`, an explicit bank of `R = s h`
words per side and an explicit router that passes its tests, with `2^k ≤ 2h`, hence at most
`2h + 2(2kh + 3sh)` shared routing ancillas. -/
theorem fallback_bank (M h s : ℕ) (hM : M ≤ s * s) (hh : 0 < h) :
    IsBank (binBank M h s hM) ∧ BatchW.Tests (binBank M h s hM) (binRouter (s * h) h hh) ∧
      2 ^ (binRouter (s * h) h hh).k ≤ 2 * h ∧
      BatchW.ancN (binRouter (s * h) h hh).k (s * h) ≤
        2 * h + 2 * ((binRouter (s * h) h hh).k * (2 * h) + 3 * (s * h)) := by
  refine ⟨binBank_isBank M h s hM, binRouter_tests M h s hM hh, binRouter_pow_le _ h hh, ?_⟩
  have hp := binRouter_pow_le (s * h) h hh
  unfold BatchW.ancN
  have : (binRouter (s * h) h hh).k * 2 ^ (binRouter (s * h) h hh).k ≤
      (binRouter (s * h) h hh).k * (2 * h) := Nat.mul_le_mul_left _ hp
  omega

end Graded.Bank
